#[cfg(unix)]
#[global_allocator]
static GLOBAL: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

use clap::{Parser, Subcommand};
use leesh_rust::{
    engine,
    model::{Finding, relative_name},
    reporting, verify, workspace,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    process::ExitCode,
};
#[derive(Parser)]
#[command(
    name = "leesh",
    bin_name = "leesh",
    about = "Architecture rules for functional-core Python workspaces."
)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}
#[derive(Subcommand)]
enum Command {
    Check {
        paths: Vec<PathBuf>,
        #[arg(long)]
        root: Option<PathBuf>,
        #[arg(long,default_value="text",value_parser=["text","json","github"])]
        format: String,
        #[arg(long,value_parser=clap::value_parser!(u16).range(1..))]
        jobs: Option<u16>,
        #[arg(long)]
        no_baseline: bool,
        #[arg(long)]
        dead_code: bool,
        #[arg(long)]
        entrypoint: Vec<String>,
    },
    Report {
        paths: Vec<PathBuf>,
        #[arg(long)]
        root: Option<PathBuf>,
        #[arg(long,default_value="text",value_parser=["text","json"])]
        format: String,
        #[arg(long, default_value_t = 15)]
        top: usize,
        #[arg(long, default_value_t = 3)]
        depth: usize,
        #[arg(long)]
        rule: Vec<String>,
        #[arg(long,value_parser=clap::value_parser!(u16).range(1..))]
        jobs: Option<u16>,
        #[arg(long)]
        dead_code: bool,
        #[arg(long)]
        entrypoint: Vec<String>,
    },
    /// Inventory per-function branches, cyclomatic complexity and nesting (no manifest needed).
    #[command(after_help = "\
Ratchet: --max-complexity N fails functions above N; with --baseline FILE (a previous
complete --format json run from the same --root) only new functions above N, or existing
ones above N whose complexity grew, fail. --baseline alone uses N = 0.

Additional option in the Python package:
  leesh complexity --prove ...   Delegate proof-backed complexity checks (Python launcher)")]
    Complexity {
        paths: Vec<PathBuf>,
        #[arg(long)]
        root: Option<PathBuf>,
        #[arg(long,default_value="text",value_parser=["text","json"])]
        format: String,
        /// Functions shown in text output (0 = all); JSON always lists every function.
        #[arg(long, default_value_t = 15)]
        top: usize,
        #[arg(long,value_parser=clap::value_parser!(u16).range(1..))]
        jobs: Option<u16>,
        /// Previous complete `--format json` output; fail only new or worsened functions.
        #[arg(long, value_name = "FILE")]
        baseline: Option<PathBuf>,
        /// Complexity cap (absolute alone; with --baseline applies to new/worsened functions).
        #[arg(long, value_name = "N")]
        max_complexity: Option<usize>,
    },
    Baseline {
        #[arg(long)]
        root: Option<PathBuf>,
        #[arg(long)]
        prune: bool,
        #[arg(long,value_parser=clap::value_parser!(u16).range(1..))]
        jobs: Option<u16>,
        #[arg(long)]
        dead_code: bool,
        #[arg(long)]
        entrypoint: Vec<String>,
    },
    Classify {
        #[arg(required = true)]
        paths: Vec<PathBuf>,
        #[arg(long)]
        root: Option<PathBuf>,
    },
    Explain {
        code: String,
    },
    Rules {
        #[arg(long,default_value="text",value_parser=["text","markdown"])]
        format: String,
    },
    Init {
        #[arg(long, default_value = ".")]
        root: PathBuf,
        #[arg(long,default_value="server",value_parser=["server","client","library"])]
        kind: String,
        #[arg(long,default_value="domains",value_parser=["domains","hexagonal","flat","boundary","test-support"])]
        layout: String,
    },
    /// Formally verify pure Python modules via Dafny 4.11 (experimental).
    #[command(after_long_help = "\
Additional commands in the Python package (execute trusted Python):
  leesh verify diff MODULE --allow-exec      Differential checks against the generated Dafny model
  leesh verify state MODEL --infer          Inspect typed Python transition paths without execution
  leesh verify state MODEL --explore --allow-exec  Check repeatable finite actions to closure
  leesh verify state MODEL --allow-exec     Explore transition interleavings with TLA+ and TLC

Directives (`#@` comments):
  #@ verify              Opt-in selective mode: verify marked functions/methods (+ callees)
  #@ requires <expr>     Precondition (Dafny syntax; `self.` rewritten to `this.` on methods)
  #@ ensures <expr>      Postcondition (binds return value as `result`)
  #@ invariant <expr>    Loop invariant (before or at top of `for`/`while` body)
  #@ decreases <expr>    Termination metric for recursive functions or loops
  #@ assert <expr>       Inline proof hint / assertion
  #@ spec <dafny_decl>   Module-level ghost predicate/function/lemma/const (`ghost` auto-added)
  #@ assume_pure         Treat function/method as an uninterpreted `{:axiom}` leaf

Common prelude types & helpers:
  Option<T> (None | Some(value)), Result<T, E> (Ok(value) | Err(error)), Unit, UUID, Bytes
  Date, DateTime, TimeDelta (auto-scaled to seconds or microseconds), DateOf, Weekday, DATE_MAX
  Strip, Casefold, StripCasefold, Lower, CollapseWhitespace, StartsWith, EndsWith, JoinStr
  MinInt, MaxInt, MinReal, MaxReal, MathCeil, PowInt, PyFloorDiv, PyIntFromReal")]
    Verify {
        #[command(subcommand)]
        action: VerifyCommand,
    },
}
#[derive(Subcommand)]
enum VerifyCommand {
    /// Generate `.dfy.gen` files from Python modules without invoking Dafny.
    Gen {
        paths: Vec<PathBuf>,
        #[arg(long)]
        root: Option<PathBuf>,
        #[arg(long)]
        out: Option<PathBuf>,
        #[arg(long, value_parser = clap::value_parser!(u16).range(1..))]
        jobs: Option<u16>,
        /// Only generate for files changed in git (optionally relative to BASE ref).
        #[arg(long, num_args = 0..=1, value_name = "BASE")]
        changed: Option<Option<String>>,
    },
    /// Generate `.dfy.gen` files and verify them with `dafny verify` (source-mapped diagnostics).
    Check {
        paths: Vec<PathBuf>,
        /// Discover unmarked top-level core functions, or check an explicit Python file.
        #[arg(long, conflicts_with = "python_tests")]
        auto: bool,
        /// Prove top-level test_* assertions in Python test files. Typed arguments are symbolic.
        #[arg(long)]
        python_tests: bool,
        /// Limit --auto or --python-tests to a top-level function in one file. Repeatable.
        #[arg(long = "function")]
        functions: Vec<String>,
        /// Write Python verification results, assumptions and per-target diagnostics as JSON.
        #[arg(long)]
        report: Option<PathBuf>,
        #[arg(long)]
        root: Option<PathBuf>,
        #[arg(long)]
        out: Option<PathBuf>,
        #[arg(long)]
        dafny: Option<PathBuf>,
        #[arg(long, value_parser = clap::value_parser!(u16).range(1..))]
        jobs: Option<u16>,
        #[arg(long, value_parser = clap::value_parser!(u64).range(1..))]
        timeout: Option<u64>,
        #[arg(long)]
        forbid_auto_axioms: bool,
        /// Fail verification if any module relies on any trusted axiom (auto-axiom, `#@ assume_pure`, or generated axiom).
        #[arg(long)]
        forbid_all_axioms: bool,
        /// Only verify files changed in git (optionally relative to BASE ref).
        #[arg(long, num_args = 0..=1, value_name = "BASE")]
        changed: Option<Option<String>>,
        /// Automatically install pinned Dafny via `leesh verify setup` if missing.
        #[arg(long)]
        auto_setup: bool,
        /// Disable counterexample extraction on verification failure.
        #[arg(long)]
        no_counterexamples: bool,
        /// Print a per-module trust summary (verified callables, skipped, trusted axioms).
        #[arg(long)]
        summary: bool,
        /// Run Dafny proof analysis (`--analyze-proofs`) to warn on vacuous proofs and redundant preconditions.
        #[arg(long)]
        analyze_proofs: bool,
        /// Save Dafny timing and solver resource counts as CSV next to each generated file.
        #[arg(long)]
        proof_stats: bool,
    },
    /// Inspect every top-level function and class method independently (READY vs BLOCKED).
    Inspect {
        paths: Vec<PathBuf>,
        #[arg(long)]
        root: Option<PathBuf>,
    },
    /// Print a fast per-module trust summary (verified callables, sidecars, trusted axioms) without running Dafny.
    Summary {
        paths: Vec<PathBuf>,
        #[arg(long)]
        root: Option<PathBuf>,
        #[arg(long, value_parser = clap::value_parser!(u16).range(1..))]
        jobs: Option<u16>,
        /// Only summarize files changed in git (optionally relative to BASE ref).
        #[arg(long, num_args = 0..=1, value_name = "BASE")]
        changed: Option<Option<String>>,
        #[arg(long, default_value = "text", value_parser = ["text", "json"])]
        format: String,
    },
    /// Manage the deterministic verification trust ledger (`verify-trust.lock`).
    Trust {
        paths: Vec<PathBuf>,
        #[arg(long)]
        root: Option<PathBuf>,
        /// Write/update the trust lockfile (defaults to `verify-trust.lock`).
        #[arg(
            long,
            num_args = 0..=1,
            default_missing_value = verify::DEFAULT_TRUST_LOCKFILE,
            value_name = "PATH",
            conflicts_with = "check"
        )]
        write: Option<PathBuf>,
        /// Check live trust entries against the trust lockfile (defaults to `verify-trust.lock`).
        #[arg(
            long,
            num_args = 0..=1,
            default_missing_value = verify::DEFAULT_TRUST_LOCKFILE,
            value_name = "PATH",
            conflicts_with = "write"
        )]
        check: Option<PathBuf>,
        #[arg(long, value_parser = clap::value_parser!(u16).range(1..))]
        jobs: Option<u16>,
    },
    /// Mutate verified IR bodies and run Dafny to detect weak specifications (surviving mutants).
    Mutate {
        /// Check whether Python properties detect changes in their implementations.
        #[arg(long)]
        python_tests: bool,
        /// Limit --python-tests to one or more tests in a single file.
        #[arg(long = "function", requires = "python_tests")]
        functions: Vec<String>,
        paths: Vec<PathBuf>,
        #[arg(long)]
        root: Option<PathBuf>,
        #[arg(long)]
        dafny: Option<PathBuf>,
        #[arg(long, value_parser = clap::value_parser!(u16).range(1..))]
        jobs: Option<u16>,
        /// Maximum number of mutants to test per module.
        #[arg(
            long,
            default_value_t = verify::mutate::DEFAULT_MAX_MUTANTS as u32,
            value_parser = clap::value_parser!(u32).range(1..)
        )]
        max_mutants: u32,
        #[arg(long, value_parser = clap::value_parser!(u64).range(1..))]
        timeout: Option<u64>,
        /// Only mutate files changed in git (optionally relative to BASE ref).
        #[arg(long, num_args = 0..=1, value_name = "BASE")]
        changed: Option<Option<String>>,
        /// Exit non-zero if any mutant survives (for CI gating).
        #[arg(long)]
        fail_on_survivor: bool,
        /// Automatically install pinned Dafny via `leesh verify setup` if missing.
        #[arg(long)]
        auto_setup: bool,
    },
    /// Lint verification specs and `.verify.dfy` sidecars for orphan/stale files, proof escapes, and unused helpers.
    Lint {
        paths: Vec<PathBuf>,
        #[arg(long)]
        root: Option<PathBuf>,
        /// Only lint files changed in git (optionally relative to BASE ref).
        #[arg(long, num_args = 0..=1, value_name = "BASE")]
        changed: Option<Option<String>>,
        /// Treat warnings (such as unused sidecar helpers) as errors.
        #[arg(long)]
        strict: bool,
    },
    /// Print a typed Dafny sidecar stub (`.verify.dfy`) for Python modules without running Dafny.
    Stub {
        paths: Vec<PathBuf>,
        #[arg(long)]
        root: Option<PathBuf>,
    },
    /// Download and install pinned Dafny 4.11.0 into the managed cache (SHA-256 verified).
    Setup {
        #[arg(long)]
        force: bool,
    },
}
fn absolute(path: &Path) -> PathBuf {
    std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf())
}
fn load_with(
    root: Option<PathBuf>,
    format: &str,
    parse_files: bool,
    dead_code_override: Option<bool>,
    extra_entrypoints: &[String],
) -> Result<workspace::Workspace, ()> {
    let root = root.map_or_else(
        || workspace::find_root(&std::env::current_dir().unwrap()),
        |p| absolute(&p),
    );
    let loaded = if parse_files {
        workspace::load_with_options(&root, dead_code_override, extra_entrypoints)
    } else {
        workspace::load_metadata(&root)
    };
    match loaded {
        Ok(w) => Ok(w),
        Err(message) => {
            let p = Finding {
                filename: "leesh.toml".into(),
                line: 1,
                column: 0,
                code: "LIT003".into(),
                message,
                target: None,
                test_only: None,
                reason: None,
            };
            let output = reporting::report(&[p], None, format);
            if format == "text" {
                eprintln!("{output}")
            } else {
                println!("{output}")
            };
            Err(())
        }
    }
}
fn load(
    root: Option<PathBuf>,
    format: &str,
    dead_code: bool,
    extra_entrypoints: &[String],
) -> Result<workspace::Workspace, ()> {
    load_with(
        root,
        format,
        true,
        dead_code.then_some(true),
        extra_entrypoints,
    )
}
fn selected(paths: &[PathBuf], root: &Path) -> Result<Vec<PathBuf>, String> {
    paths
        .iter()
        .map(|p| {
            let p = absolute(p);
            if !p.exists() {
                return Err(format!("no such file or directory: {}", p.display()));
            }
            let p = p.canonicalize().map_err(|e| e.to_string())?;
            if !p.starts_with(root) {
                return Err(format!(
                    "{} is outside the workspace {}",
                    p.display(),
                    root.display()
                ));
            }
            Ok(p)
        })
        .collect()
}
fn set_jobs(jobs: Option<u16>) -> Result<(), String> {
    if let Some(n) = jobs {
        rayon::ThreadPoolBuilder::new()
            .num_threads(n as usize)
            .build_global()
            .map_err(|e| e.to_string())?;
    }
    Ok(())
}
fn execute(command: Command) -> Result<u8, String> {
    let _span = leesh_rust::profile::span("command");
    match command {
        Command::Check {
            paths,
            root,
            format,
            jobs,
            no_baseline,
            dead_code,
            entrypoint,
        } => {
            set_jobs(jobs)?;
            let Ok(mut w) = load(root, &format, dead_code, &entrypoint) else {
                return Ok(2);
            };
            let paths = selected(&paths, &w.root)?;
            let result = engine::run(&mut w, &paths, no_baseline);
            let totals = reporting::Summary {
                packages: w.packages.len(),
                files: w.sources.len() + w.parse_failures.len(),
                baselined: result.baselined.len(),
                ignored: result.ignored.len(),
            };
            let drop_span = leesh_rust::profile::span("workspace_drop");
            drop(w);
            drop(drop_span);
            let stdout = std::io::stdout();
            let writer = std::io::BufWriter::with_capacity(64 * 1024, stdout.lock());
            reporting::write_report(&result.findings, Some(&totals), &format, writer)
                .map_err(|e| e.to_string())?;
            let exit_code = u8::from(!result.findings.is_empty());
            Ok(exit_code)
        }
        Command::Report {
            paths,
            root,
            format,
            top,
            depth,
            rule,
            jobs,
            dead_code,
            entrypoint,
        } => {
            set_jobs(jobs)?;
            let Ok(mut w) = load(root, &format, dead_code, &entrypoint) else {
                return Ok(2);
            };
            let paths = selected(&paths, &w.root)?;
            let codes: Result<BTreeSet<_>, _> = rule
                .iter()
                .map(|n| {
                    reporting::rule(n)
                        .map(|r| r.code.clone())
                        .ok_or("unknown rule; run `leesh rules`".to_owned())
                })
                .collect();
            let codes = codes?;
            let mut result = engine::run(&mut w, &paths, false);
            if !codes.is_empty() {
                result.findings.retain(|f| codes.contains(&f.code));
                result.baselined.retain(|f| codes.contains(&f.code));
                result.ignored.retain(|f| codes.contains(&f.code));
            }
            println!(
                "{}",
                reporting::render_statistics(
                    &reporting::statistics(&result, &w, top, depth),
                    &format
                )
            );
            Ok(0)
        }
        Command::Complexity {
            paths,
            root,
            format,
            top,
            jobs,
            baseline,
            max_complexity,
        } => {
            set_jobs(jobs)?;
            let root = root.map_or_else(
                || workspace::find_root(&std::env::current_dir().unwrap()),
                |p| absolute(&p),
            );
            leesh_rust::complexity::run(
                &paths,
                &root,
                &format,
                top,
                baseline.as_deref(),
                max_complexity,
            )
        }
        Command::Baseline {
            root,
            prune,
            jobs,
            dead_code,
            entrypoint,
        } => {
            set_jobs(jobs)?;
            let Ok(mut w) = load(root, "text", dead_code, &entrypoint) else {
                return Ok(2);
            };
            let Some(path) = w.baseline_path.clone() else {
                return Err(
                    "set workspace.baseline in leesh.toml, e.g. baseline = \"leesh-baseline.json\""
                        .into(),
                );
            };
            let result = engine::run(&mut w, &[], true);
            let mut actual = BTreeMap::new();
            let mut problems = Vec::new();
            for f in result.findings {
                if ["LIT001", "LIT003"].contains(&f.code.as_str()) {
                    problems.push(f)
                } else {
                    *actual.entry(engine::key(&f)).or_insert(0usize) += 1;
                }
            }
            let counts = if prune {
                w.baseline
                    .iter()
                    .map(|(k, n)| (k.clone(), (*n).min(*actual.get(k).unwrap_or(&0))))
                    .collect()
            } else {
                actual
            };
            std::fs::write(&path, native_newlines(render_baseline(&counts)))
                .map_err(|e| e.to_string())?;
            let recorded: usize = counts.values().sum();
            let files = counts
                .iter()
                .filter(|(_, n)| **n > 0)
                .map(|((f, _, _), _)| f)
                .collect::<BTreeSet<_>>()
                .len();
            println!(
                "wrote {}: {recorded} findings in {files} files (was {})",
                relative_name(&path, &w.root),
                w.baseline.values().sum::<usize>()
            );
            if !problems.is_empty() {
                eprintln!("{}", reporting::report(&problems, None, "text"));
                Ok(1)
            } else {
                Ok(0)
            }
        }
        Command::Classify { paths, root } => {
            let Ok(w) = load_with(root, "text", false, None, &[]) else {
                return Ok(2);
            };
            let paths = selected(&paths, &w.root)?;
            let known: BTreeSet<_> = w
                .sources
                .iter()
                .map(|s| s.path.clone())
                .chain(w.parse_failures.iter().map(|(p, _)| p.clone()))
                .chain(paths.iter().filter(|p| p.is_file()).cloned())
                .collect();
            for path in known {
                if !paths.iter().any(|p| path.starts_with(p)) {
                    continue;
                }
                let name = relative_name(&path, &w.root);
                let package = w
                    .packages
                    .iter()
                    .filter(|p| path.starts_with(&p.root))
                    .max_by_key(|p| p.root.components().count());
                let Some(package) = package else {
                    println!("{name}: outside every package");
                    continue;
                };
                let Some(c) = w.classify(&path) else {
                    println!("{name}: unclassified ({} layout)", package.layout);
                    continue;
                };
                let origin = if c.origin == "override" {
                    "override".into()
                } else {
                    format!("{} layout", package.layout)
                };
                let layer = if c.layer == c.name {
                    c.name
                } else {
                    format!("{} (a {})", c.name, c.layer)
                };
                println!("{name}: {layer} ({origin}, {})", c.glob);
            }
            Ok(0)
        }
        Command::Explain { code } => {
            let r = reporting::rule(&code)
                .ok_or_else(|| format!("unknown rule {code}; run `leesh rules`"))?;
            println!("{} {}\n\n{}", r.code, r.name, r.documentation);
            Ok(0)
        }
        Command::Rules { format } => {
            if format == "markdown" {
                print!("{}", reporting::rule_reference());
            } else {
                for r in reporting::registry() {
                    println!(
                        "{}  {:<22}  {}",
                        r.code,
                        r.name,
                        r.documentation.lines().next().unwrap_or("")
                    );
                }
            }
            Ok(0)
        }
        Command::Init { root, kind, layout } => {
            use std::io::Write;
            let path: PathBuf = root
                .join("leesh.toml")
                .components()
                .filter(|c| !matches!(c, std::path::Component::CurDir))
                .collect();
            let mut file = std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&path)
                .map_err(|e| {
                    if e.kind() == std::io::ErrorKind::AlreadyExists {
                        format!("{} already exists", path.display())
                    } else {
                        e.to_string()
                    }
                })?;
            file.write_all(native_newlines(format!("# leesh manifest: https://github.com/denismaciel/leesh/blob/main/docs/configuration.md\n\n[workspace]\nkind = \"{kind}\"\nlayout = \"{layout}\"\n")).as_bytes()).map_err(|e|e.to_string())?;
            println!("wrote {}; run `leesh check` next", path.display());
            Ok(0)
        }
        Command::Verify { action } => match action {
            VerifyCommand::Gen {
                paths,
                root,
                out,
                jobs,
                changed,
            } => verify::run_gen(&verify::VerifyOptions {
                paths,
                root,
                out,
                dafny: None,
                jobs: jobs.map(usize::from),
                timeout_seconds: None,
                forbid_auto_axioms: false,
                forbid_all_axioms: false,
                changed,
                auto_setup: false,
                counterexamples: None,
                summary: false,
                analyze_proofs: false,
                proof_stats: false,
            }),
            VerifyCommand::Check {
                auto,
                python_tests,
                functions,
                report,
                paths,
                root,
                out,
                dafny,
                jobs,
                timeout,
                forbid_auto_axioms,
                forbid_all_axioms,
                changed,
                auto_setup,
                no_counterexamples,
                summary,
                analyze_proofs,
                proof_stats,
            } => verify::run_selected_check(
                &verify::VerifyOptions {
                    paths,
                    root,
                    out,
                    dafny,
                    jobs: jobs.map(usize::from),
                    timeout_seconds: timeout,
                    forbid_auto_axioms,
                    forbid_all_axioms,
                    changed,
                    auto_setup,
                    counterexamples: if no_counterexamples {
                        Some(false)
                    } else {
                        None
                    },
                    summary,
                    analyze_proofs,
                    proof_stats,
                },
                if python_tests {
                    verify::lower::Selection::PythonTests
                } else if auto {
                    verify::lower::Selection::Automatic
                } else {
                    verify::lower::Selection::Contracts
                },
                &functions,
                report.as_deref(),
            ),
            VerifyCommand::Inspect { paths, root } => {
                verify::run_inspect(&verify::InspectOptions { paths, root })
            }
            VerifyCommand::Summary {
                paths,
                root,
                jobs,
                changed,
                format,
            } => verify::run_summary(&verify::SummaryOptions {
                paths,
                root,
                jobs: jobs.map(usize::from),
                changed,
                format,
            }),
            VerifyCommand::Trust {
                paths,
                root,
                write,
                check,
                jobs,
            } => {
                let (mode, lockfile) = match (write, check) {
                    (Some(p), None) => (verify::TrustMode::Write, p),
                    (None, Some(p)) => (verify::TrustMode::Check, p),
                    (None, None) => {
                        return Err(
                            "specify either `--write [PATH]` or `--check [PATH]` for `leesh verify trust`"
                                .into(),
                        );
                    }
                    (Some(_), Some(_)) => unreachable!("clap conflicts_with prevents both"),
                };
                verify::run_trust(&verify::TrustOptions {
                    paths,
                    root,
                    lockfile,
                    mode,
                    jobs: jobs.map(usize::from),
                })
            }
            VerifyCommand::Mutate {
                python_tests,
                functions,
                paths,
                root,
                dafny,
                jobs,
                max_mutants,
                timeout,
                changed,
                fail_on_survivor,
                auto_setup,
            } => verify::run_mutate(&verify::MutateOptions {
                python_tests,
                functions,
                paths,
                root,
                dafny,
                jobs: jobs.map(usize::from),
                max_mutants: max_mutants as usize,
                timeout_seconds: timeout,
                changed,
                fail_on_survivor,
                auto_setup,
            }),
            VerifyCommand::Lint {
                paths,
                root,
                changed,
                strict,
            } => verify::run_lint(&verify::LintOptions {
                paths,
                root,
                changed,
                strict,
            }),
            VerifyCommand::Stub { paths, root } => {
                verify::run_stub(&verify::StubOptions { paths, root })
            }
            VerifyCommand::Setup { force } => verify::run_setup(force),
        },
    }
}
// Match Python's text-mode file writes on each platform.
fn native_newlines(text: String) -> String {
    if cfg!(windows) {
        text.replace('\n', "\r\n")
    } else {
        text
    }
}
fn render_baseline(counts: &BTreeMap<(String, String, String), usize>) -> String {
    let mut files: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for ((filename, code, message), count) in counts {
        if *count > 0 {
            files.entry(filename).or_default().push(format!(
                "{{\"code\": {}, \"message\": {}, \"count\": {count}}}",
                serde_json::to_string(code).unwrap(),
                serde_json::to_string(message).unwrap()
            ));
        }
    }
    let blocks: Vec<_> = files
        .iter()
        .map(|(filename, entries)| {
            format!(
                "    {}: [\n      {}\n    ]",
                serde_json::to_string(filename).unwrap(),
                entries.join(",\n      ")
            )
        })
        .collect();
    let body = if blocks.is_empty() {
        "{}".into()
    } else {
        format!("{{\n{}\n  }}", blocks.join(",\n"))
    };
    format!("{{\n  \"version\": 1,\n  \"findings\": {body}\n}}\n")
}
fn main() -> ExitCode {
    let result = execute(Cli::parse().command);
    leesh_rust::profile::print();
    match result {
        Ok(code) => ExitCode::from(code),
        Err(error) => {
            eprintln!("leesh: {error}");
            ExitCode::from(2)
        }
    }
}
