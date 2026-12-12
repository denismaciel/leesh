// Branch offsets count instructions after the current instruction. All jumps
// advance, including those for optional groups and ordered alternatives.
datatype Py'ReStep =
  Py'ReAtom(pat: PyPattern, lazy: bool)
  | Py'ReMark(open: bool)
  | Py'RePeek(pat: PyPattern, positive: bool)
  | Py'ReLiteral(text: string, ignoreCase: bool)
  | Py'ReFork(skip: nat)
  | Py'ReJump(skip: nat)
  | Py'ReAnchor(kind: int)

// IGNORECASE literal instructions contain only lowercased ASCII.
function Py'ReLower(c: char): int
{
  var n := c as int;
  if 65 <= n <= 90 then n + 32
  else if n == 0x130 || n == 0x131 then 105
  else if n == 0x17f then 115
  else if n == 0x212a then 107
  else n
}

predicate Py'ReLiteralAt(text: string, ignoreCase: bool, s: string, i: nat)
  requires i + |text| <= |s|
{
  if !ignoreCase then s[i..i+|text|] == text
  else forall k :: 0 <= k < |text| ==> Py'ReLower(s[i+k]) == text[k] as int
}

predicate Py'ReAnchorAt(kind: int, s: string, i: nat)
  requires i <= |s|
{
  if kind == 0 then i == 0
  else if kind == 1 then i == |s| || (i+1 == |s| && s[i] == '\n')
  else if kind == 2 then i == |s|
  else if kind == 5 then i == 0 || s[i-1] == '\n'
  else if kind == 6 then i == |s| || s[i] == '\n'
  else
    var left := i > 0 && (s[i-1] == '_' || IsAlnum([s[i-1]]));
    var right := i < |s| && (s[i] == '_' || IsAlnum([s[i]]));
    (left != right) == (kind == 3)
}

// Mandatory, non-nested captures are pairs of offsets on the successful
// path only. Backtracking discards the offsets of unsuccessful alternatives.
datatype Py'RePath = Py'RePath(end: int, marks: seq<nat>)

// Try the remaining pattern after each allowed prefix, in Python's order.
// -1 means failure. A successful result is the exclusive end position.
opaque function Py'ReTry(code: seq<Py'ReStep>, s: string, low: nat, high: int,
                         lazy: bool, full: bool): (path: Py'RePath)
  requires high <= |s|
  ensures path.end == -1 || low <= path.end <= |s|
  decreases |code|, 1, high - low
{
  if high < low then Py'RePath(-1, []) else
  var candidate := Py'RePathAt(code, s, if lazy then low else high, full);
  if candidate.end != -1 then candidate
  else if lazy then Py'ReTry(code, s, low+1, high, lazy, full)
  else Py'ReTry(code, s, low, high-1, lazy, full)
}

opaque function Py'RePathAt(code: seq<Py'ReStep>, s: string, i: nat, full: bool): (path: Py'RePath)
  requires i <= |s|
  ensures path.end == -1 || i <= path.end <= |s|
  decreases |code|, 0
{
  if |code| == 0 then Py'RePath(if !full || i == |s| then i else -1, []) else
  var rest := code[1..];
  match code[0]
  case Py'ReAtom(p, lazy) =>
    Py'ReTry(rest, s, i + p.least, i + PyRun(p, s[i..], p.most), lazy, full)
  case Py'ReMark(open) =>
    var tail := Py'RePathAt(rest, s, i, full);
    Py'RePath(tail.end, [i] + tail.marks)
  case Py'RePeek(p, positive) =>
    if (i < |s| && PyReChar(p, s[i])) == positive then Py'RePathAt(rest, s, i, full) else Py'RePath(-1, [])
  case Py'ReLiteral(text, ic) =>
    if i + |text| <= |s| && Py'ReLiteralAt(text, ic, s, i)
    then Py'RePathAt(rest, s, i + |text|, full) else Py'RePath(-1, [])
  case Py'ReAnchor(k) =>
    if Py'ReAnchorAt(k, s, i) then Py'RePathAt(rest, s, i, full) else Py'RePath(-1, [])
  case Py'ReJump(n) =>
    if n <= |rest| then Py'RePathAt(rest[n..], s, i, full) else Py'RePath(-1, [])
  case Py'ReFork(n) =>
    var first := Py'RePathAt(rest, s, i, full);
    if first.end != -1 || n > |rest| then first else Py'RePathAt(rest[n..], s, i, full)
}

function Py'ReMatch(code: seq<Py'ReStep>, s: string, i: nat, full: bool): (end: int)
  requires i <= |s|
  ensures end == -1 || i <= end <= |s|
{
  Py'RePathAt(code, s, i, full).end
}

predicate Py'ReTest(code: seq<Py'ReStep>, s: string, full: bool, search: bool)
{
  if search then exists i :: 0 <= i <= |s| && Py'ReMatch(code, s, i, false) != -1
  else Py'ReMatch(code, s, 0, full) != -1
}

// The frontend excludes nullable patterns for repeated operations. Keep
// original positions throughout the scan for anchors and word boundaries.
opaque function Py'ReCollect(code: seq<Py'ReStep>, s: string, split: bool, start: nat, i: nat): seq<string>
  requires start <= i <= |s|
  decreases |s| - i
{
  if i == |s| then (if split then [s[start..]] else []) else
  var end := Py'ReMatch(code, s, i, false);
  if end <= i then Py'ReCollect(code, s, split, start, i+1)
  else [if split then s[start..i] else s[i..end]] + Py'ReCollect(code, s, split, end, end)
}

opaque function Py'ReReplace(code: seq<Py'ReStep>, s: string, replacement: string, i: nat): string
  requires i <= |s|
  decreases |s| - i
{
  if i == |s| then "" else
  var end := Py'ReMatch(code, s, i, false);
  if end <= i then [s[i]] + Py'ReReplace(code, s, replacement, i+1)
  else replacement + Py'ReReplace(code, s, replacement, end)
}
