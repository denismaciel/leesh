//! Zero-dependency managed Dafny 4.11.0 installer (`leesh verify setup`) with pure-Rust FIPS 180-4 SHA-256.

use std::fs::File;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

pub const DAFNY_VERSION: &str = "4.11.0";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DafnyArtifact {
    pub url: &'static str,
    pub sha256: &'static str,
}

/// Return the pinned official Dafny 4.11.0 self-contained release archive for `(arch, os)`.
pub fn target_artifact(arch: &str, os: &str) -> Result<DafnyArtifact, String> {
    match (arch, os) {
        ("x86_64", "linux") => Ok(DafnyArtifact {
            url: "https://github.com/dafny-lang/dafny/releases/download/v4.11.0/dafny-4.11.0-x64-ubuntu-22.04.zip",
            sha256: "a46a9ff7cdd720f7955854c78e95df13f4cfe6b80691b05f8654fe19e8267179",
        }),
        ("aarch64", "macos") => Ok(DafnyArtifact {
            url: "https://github.com/dafny-lang/dafny/releases/download/v4.11.0/dafny-4.11.0-arm64-macos-13.zip",
            sha256: "c90c75e7d5db9c6ccbb7127840dfe43f0ac938b039a7ebed146d8ead383a572f",
        }),
        ("x86_64", "macos") => Ok(DafnyArtifact {
            url: "https://github.com/dafny-lang/dafny/releases/download/v4.11.0/dafny-4.11.0-x64-macos-13.zip",
            sha256: "5fc0de946c5b2fad33f16bd22a5b06f4fd0dfa7f6d770284237e3f1f3ca9f73d",
        }),
        ("x86_64", "windows") => Ok(DafnyArtifact {
            url: "https://github.com/dafny-lang/dafny/releases/download/v4.11.0/dafny-4.11.0-x64-windows-2022.zip",
            sha256: "3653f05a111ca21e234709ea7b25ce96083fd6c6f10484256ba54110dbc0654d",
        }),
        _ => Err(format!(
            "Dafny {DAFNY_VERSION} does not ship a prebuilt release zip for `{arch}-{os}`; \
             install Dafny via `nix shell nixpkgs#dafny` or `dotnet tool install -g dafny`, \
             or pass `--dafny <path>`"
        )),
    }
}

fn cache_base_dir_from(
    xdg_cache_home: Option<&str>,
    home: Option<&str>,
    local_app_data: Option<&str>,
    user_profile: Option<&str>,
    is_windows: bool,
) -> Option<PathBuf> {
    if is_windows {
        if let Some(dir) = local_app_data.map(str::trim).filter(|s| !s.is_empty()) {
            return Some(
                PathBuf::from(dir)
                    .join("leesh")
                    .join("dafny")
                    .join(DAFNY_VERSION),
            );
        }
        if let Some(dir) = user_profile.map(str::trim).filter(|s| !s.is_empty()) {
            return Some(
                PathBuf::from(dir)
                    .join(".cache")
                    .join("leesh")
                    .join("dafny")
                    .join(DAFNY_VERSION),
            );
        }
        None
    } else {
        if let Some(dir) = xdg_cache_home.map(str::trim).filter(|s| !s.is_empty()) {
            return Some(
                PathBuf::from(dir)
                    .join("leesh")
                    .join("dafny")
                    .join(DAFNY_VERSION),
            );
        }
        if let Some(dir) = home.map(str::trim).filter(|s| !s.is_empty()) {
            return Some(
                PathBuf::from(dir)
                    .join(".cache")
                    .join("leesh")
                    .join("dafny")
                    .join(DAFNY_VERSION),
            );
        }
        None
    }
}

/// Return the managed cache directory (`$XDG_CACHE_HOME/leesh/dafny/4.11.0`,
/// fallback `$HOME/.cache/leesh/dafny/4.11.0`, or `%LOCALAPPDATA%\leesh\dafny\4.11.0` on Windows).
pub fn managed_cache_dir() -> Option<PathBuf> {
    let xdg = std::env::var("XDG_CACHE_HOME").ok();
    let home = std::env::var("HOME").ok();
    let local_app_data = std::env::var("LOCALAPPDATA").ok();
    let user_profile = std::env::var("USERPROFILE").ok();
    cache_base_dir_from(
        xdg.as_deref(),
        home.as_deref(),
        local_app_data.as_deref(),
        user_profile.as_deref(),
        cfg!(windows),
    )
}

/// Return the path to the managed `dafny` executable inside the cache directory.
pub fn managed_dafny_path() -> Option<PathBuf> {
    let exe = if cfg!(windows) { "dafny.exe" } else { "dafny" };
    managed_cache_dir().map(|dir| dir.join("dafny").join(exe))
}

/// Download, SHA-256 verify, and install pinned Dafny 4.11.0 into the managed cache.
pub fn run_setup(force: bool) -> Result<u8, String> {
    let artifact = target_artifact(std::env::consts::ARCH, std::env::consts::OS)?;
    let cache_dir = managed_cache_dir().ok_or_else(|| {
        "cannot determine cache directory (set XDG_CACHE_HOME or HOME)".to_owned()
    })?;
    let exe = if cfg!(windows) { "dafny.exe" } else { "dafny" };
    let final_bin = cache_dir.join("dafny").join(exe);

    if !force && final_bin.is_file() {
        println!(
            "Dafny {DAFNY_VERSION} is already installed at {}",
            final_bin.display()
        );
        return Ok(0);
    }

    let parent_dir = cache_dir
        .parent()
        .ok_or_else(|| format!("invalid cache path: {}", cache_dir.display()))?;
    std::fs::create_dir_all(parent_dir).map_err(|e| {
        format!(
            "failed to create cache parent directory {}: {e}",
            parent_dir.display()
        )
    })?;

    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let pid = std::process::id();
    let tmp_zip = parent_dir.join(format!("dafny-{DAFNY_VERSION}-{pid}-{nonce}.zip.tmp"));
    let staging_dir = parent_dir.join(format!("dafny-{DAFNY_VERSION}-{pid}-{nonce}.staging"));

    eprintln!(
        "downloading Dafny {DAFNY_VERSION} from {} ...",
        artifact.url
    );
    let download_status = Command::new("curl")
        .args(["-fsSL", "-o"])
        .arg(&tmp_zip)
        .arg(artifact.url)
        .status()
        .map_err(|e| {
            let _ = std::fs::remove_file(&tmp_zip);
            format!("failed to invoke `curl`: {e}")
        })?;
    if !download_status.success() {
        let _ = std::fs::remove_file(&tmp_zip);
        return Err(format!(
            "curl failed with status {download_status} downloading {}",
            artifact.url
        ));
    }

    let actual_sha = match sha256_file(&tmp_zip) {
        Ok(h) => h,
        Err(e) => {
            let _ = std::fs::remove_file(&tmp_zip);
            return Err(e);
        }
    };
    if !actual_sha.eq_ignore_ascii_case(artifact.sha256) {
        let _ = std::fs::remove_file(&tmp_zip);
        return Err(format!(
            "SHA-256 verification failed for {}: expected {}, got {} (deleted corrupted download)",
            artifact.url, artifact.sha256, actual_sha
        ));
    }

    if let Err(e) = std::fs::create_dir_all(&staging_dir) {
        let _ = std::fs::remove_file(&tmp_zip);
        return Err(format!(
            "failed to create staging directory {}: {e}",
            staging_dir.display()
        ));
    }

    let extract_result = extract_zip(&tmp_zip, &staging_dir);
    let _ = std::fs::remove_file(&tmp_zip);
    if let Err(e) = extract_result {
        let _ = std::fs::remove_dir_all(&staging_dir);
        return Err(e);
    }

    let staged_bin = staging_dir.join("dafny").join(exe);
    if !staged_bin.is_file() {
        let _ = std::fs::remove_dir_all(&staging_dir);
        return Err(format!(
            "extracted Dafny archive did not contain expected binary {}",
            staged_bin.display()
        ));
    }

    #[cfg(unix)]
    if let Err(e) = ensure_unix_executables(&staging_dir) {
        let _ = std::fs::remove_dir_all(&staging_dir);
        return Err(e);
    }

    if let Err(e) = atomic_replace_dir(&staging_dir, &cache_dir, parent_dir, pid, nonce) {
        let _ = std::fs::remove_dir_all(&staging_dir);
        return Err(e);
    }

    println!("installed Dafny {DAFNY_VERSION} at {}", final_bin.display());
    Ok(0)
}

/// Install pinned Dafny if needed and return the resolved managed executable path.
pub fn install_dafny(force: bool) -> Result<PathBuf, String> {
    let _ = run_setup(force)?;
    managed_dafny_path()
        .filter(|p| p.is_file())
        .ok_or_else(|| format!("Dafny {DAFNY_VERSION} setup completed but binary was not found"))
}

fn extract_zip(zip_path: &Path, dest_dir: &Path) -> Result<(), String> {
    #[cfg(windows)]
    {
        let zip_esc = zip_path.display().to_string().replace('\'', "''");
        let dest_esc = dest_dir.display().to_string().replace('\'', "''");
        let cmd =
            format!("Expand-Archive -LiteralPath '{zip_esc}' -DestinationPath '{dest_esc}' -Force");
        let status = Command::new("powershell")
            .args(["-NoProfile", "-Command", &cmd])
            .status()
            .map_err(|e| format!("failed to invoke `powershell` for archive extraction: {e}"))?;
        if !status.success() {
            return Err(format!(
                "PowerShell Expand-Archive failed with status {status}"
            ));
        }
        Ok(())
    }
    #[cfg(not(windows))]
    {
        let status = Command::new("unzip")
            .arg("-q")
            .arg(zip_path)
            .arg("-d")
            .arg(dest_dir)
            .status()
            .map_err(|e| format!("failed to invoke `unzip`: {e}"))?;
        if !status.success() {
            return Err(format!("`unzip` failed with status {status}"));
        }
        Ok(())
    }
}

#[cfg(unix)]
fn ensure_unix_executables(staging_dir: &Path) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;

    for entry in walkdir::WalkDir::new(staging_dir)
        .into_iter()
        .filter_map(Result::ok)
    {
        if !entry.file_type().is_file() {
            continue;
        }
        let path = entry.path();
        let fname = path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or_default();
        let is_z3_bin_file = path
            .parent()
            .and_then(|p| p.file_name())
            .and_then(|s| s.to_str())
            == Some("bin")
            && path
                .parent()
                .and_then(|p| p.parent())
                .and_then(|p| p.file_name())
                .and_then(|s| s.to_str())
                == Some("z3");
        let is_target_bin = fname == "dafny"
            || is_z3_bin_file
            || (fname.starts_with("z3")
                && path.extension().is_none_or(|ext| {
                    !matches!(
                        ext.to_str(),
                        Some("dll" | "so" | "dylib" | "txt" | "xml" | "json" | "md")
                    )
                }));
        if is_target_bin {
            let meta = std::fs::metadata(path)
                .map_err(|e| format!("failed to stat {}: {e}", path.display()))?;
            let mut perms = meta.permissions();
            perms.set_mode(perms.mode() | 0o755);
            std::fs::set_permissions(path, perms)
                .map_err(|e| format!("failed to chmod {}: {e}", path.display()))?;
        }
    }
    Ok(())
}

fn atomic_replace_dir(
    staging_dir: &Path,
    cache_dir: &Path,
    parent_dir: &Path,
    pid: u32,
    nonce: u128,
) -> Result<(), String> {
    let backup_dir = parent_dir.join(format!("dafny-{DAFNY_VERSION}-{pid}-{nonce}.old"));
    let had_existing = cache_dir.exists();
    if had_existing {
        std::fs::rename(cache_dir, &backup_dir).map_err(|e| {
            format!(
                "failed to replace existing cache directory {}: {e}",
                cache_dir.display()
            )
        })?;
    }
    if let Err(e) = std::fs::rename(staging_dir, cache_dir) {
        if had_existing {
            let _ = std::fs::rename(&backup_dir, cache_dir);
        }
        return Err(format!(
            "failed to move staged Dafny installation into {}: {e}",
            cache_dir.display()
        ));
    }
    if had_existing {
        let _ = std::fs::remove_dir_all(&backup_dir);
    }
    Ok(())
}

// =============================================================================
// Pure-Rust FIPS 180-4 SHA-256
// =============================================================================

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

const SHA256_INIT: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

/// Streaming FIPS 180-4 SHA-256 hasher.
#[derive(Clone)]
pub struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_bits: u64,
}

impl Default for Sha256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha256 {
    pub fn new() -> Self {
        Self {
            state: SHA256_INIT,
            buf: [0u8; 64],
            buf_len: 0,
            total_bits: 0,
        }
    }

    pub fn update(&mut self, mut input: &[u8]) {
        self.total_bits = self.total_bits.wrapping_add((input.len() as u64) * 8);

        if self.buf_len > 0 {
            let need = 64 - self.buf_len;
            if input.len() < need {
                self.buf[self.buf_len..self.buf_len + input.len()].copy_from_slice(input);
                self.buf_len += input.len();
                return;
            }
            self.buf[self.buf_len..64].copy_from_slice(&input[..need]);
            let block = self.buf;
            self.compress(&block);
            self.buf_len = 0;
            input = &input[need..];
        }

        while input.len() >= 64 {
            let mut block = [0u8; 64];
            block.copy_from_slice(&input[..64]);
            self.compress(&block);
            input = &input[64..];
        }

        if !input.is_empty() {
            self.buf[..input.len()].copy_from_slice(input);
            self.buf_len = input.len();
        }
    }

    pub fn finalize(mut self) -> [u8; 32] {
        let bit_len = self.total_bits;
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;

        if self.buf_len > 56 {
            self.buf[self.buf_len..64].fill(0);
            let block = self.buf;
            self.compress(&block);
            self.buf_len = 0;
        }

        self.buf[self.buf_len..56].fill(0);
        self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let block = self.buf;
        self.compress(&block);

        let mut out = [0u8; 32];
        for (i, word) in self.state.iter().enumerate() {
            out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
        }
        out
    }

    fn compress(&mut self, block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[i * 4],
                block[i * 4 + 1],
                block[i * 4 + 2],
                block[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(SHA256_K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        self.state[0] = self.state[0].wrapping_add(a);
        self.state[1] = self.state[1].wrapping_add(b);
        self.state[2] = self.state[2].wrapping_add(c);
        self.state[3] = self.state[3].wrapping_add(d);
        self.state[4] = self.state[4].wrapping_add(e);
        self.state[5] = self.state[5].wrapping_add(f);
        self.state[6] = self.state[6].wrapping_add(g);
        self.state[7] = self.state[7].wrapping_add(h);
    }
}

pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update(data);
    hasher.finalize()
}

pub fn sha256_hex(data: &[u8]) -> String {
    bytes_to_hex(&sha256_bytes(data))
}

pub fn sha256_file(path: &Path) -> Result<String, String> {
    let mut file =
        File::open(path).map_err(|e| format!("failed to open {}: {e}", path.display()))?;
    let mut hasher = Sha256::new();
    let mut buf = [0u8; 64 * 1024];
    loop {
        let n = file
            .read(&mut buf)
            .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Ok(bytes_to_hex(&hasher.finalize()))
}

fn bytes_to_hex(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_matches_nist_fips_180_4_test_vectors() {
        // Empty message
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        // Single-block message: "abc"
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        // Multi-block message (448 bits -> forces extra padding block)
        assert_eq!(
            sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
        // Long multi-block message (896 bits)
        assert_eq!(
            sha256_hex(
                b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
            ),
            "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
        );
        // 1,000,000 'a's (NIST long vector) fed incrementally in irregular chunks
        let mut h = Sha256::new();
        let chunk = [b'a'; 137];
        let mut remaining = 1_000_000usize;
        while remaining > 0 {
            let take = remaining.min(chunk.len());
            h.update(&chunk[..take]);
            remaining -= take;
        }
        assert_eq!(
            bytes_to_hex(&h.finalize()),
            "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
        );
    }

    #[test]
    fn sha256_file_hashes_disk_contents() {
        let path =
            std::env::temp_dir().join(format!("leesh-sha256-test-{}.bin", std::process::id()));
        std::fs::write(&path, b"abc").unwrap();
        let digest = sha256_file(&path).unwrap();
        let _ = std::fs::remove_file(&path);
        assert_eq!(
            digest,
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn pinned_dafny_artifacts_cover_supported_platforms_and_reject_unsupported() {
        for (arch, os) in [
            ("x86_64", "linux"),
            ("aarch64", "macos"),
            ("x86_64", "macos"),
            ("x86_64", "windows"),
        ] {
            let art = target_artifact(arch, os).unwrap();
            assert!(art.url.contains("v4.11.0"));
            assert_eq!(art.sha256.len(), 64);
            assert!(art.sha256.bytes().all(|b| b.is_ascii_hexdigit()));
        }
        let err = target_artifact("aarch64", "linux").unwrap_err();
        assert!(err.contains("nix shell nixpkgs#dafny"));
        assert!(err.contains("dotnet tool install -g dafny"));
    }

    #[test]
    fn cache_dir_respects_xdg_home_and_windows_localappdata() {
        assert_eq!(
            cache_base_dir_from(Some("/tmp/xdg"), Some("/home/u"), None, None, false),
            Some(PathBuf::from("/tmp/xdg/leesh/dafny/4.11.0"))
        );
        assert_eq!(
            cache_base_dir_from(None, Some("/home/u"), None, None, false),
            Some(PathBuf::from("/home/u/.cache/leesh/dafny/4.11.0"))
        );
        assert_eq!(
            cache_base_dir_from(None, None, Some("C:\\LocalAppData"), None, true),
            Some(
                PathBuf::from("C:\\LocalAppData")
                    .join("leesh")
                    .join("dafny")
                    .join("4.11.0")
            )
        );
    }
}
