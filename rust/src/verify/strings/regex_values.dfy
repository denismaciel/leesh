datatype Py'ReHit = Py'ReHit(lo: nat, hi: nat, groups: seq<string>)

// The compiler only emits pairs of marks on mandatory paths. Missing
// groups in findall have Python's empty-string representation.
function Py'RePart(s: string, marks: seq<nat>, k: nat): string
{
  if 2*k+1 < |marks| && marks[2*k] <= marks[2*k+1] <= |s|
  then s[marks[2*k]..marks[2*k+1]] else ""
}

opaque function Py'ReFirst(code: seq<Py'ReStep>, s: string, n: nat, full: bool,
                            search: bool, pos: nat): (r: Option<Py'ReHit>)
  ensures r.Some? ==> pos <= r.value.lo <= r.value.hi <= |s| && |r.value.groups| == n+1
  decreases |s| - pos
{
  if pos > |s| then None else
  var path := Py'RePathAt(code, s, pos, full);
  if path.end >= 0 then
    var groups := seq(n, k requires 0 <= k < n => Py'RePart(s, path.marks, k));
    Some(Py'ReHit(pos, path.end, [s[pos..path.end]] + groups))
  else if search then Py'ReFirst(code, s, n, false, search, pos+1)
  else None
}

function Py'ReGroup(m: Py'ReHit, k: nat): string
  requires k < |m.groups|
{
  m.groups[k]
}

// Used only for patterns statically known to consume a character.
opaque function Py'ReHits(code: seq<Py'ReStep>, s: string, n: nat, pos: nat): (r: seq<Py'ReHit>)
  ensures forall i :: 0 <= i < |r| ==> |r[i].groups| == n+1
  decreases |s| - pos
{
  var m := Py'ReFirst(code, s, n, false, true, pos);
  if m.None? || m.value.hi <= pos then []
  else [m.value] + Py'ReHits(code, s, n, m.value.hi)
}

function Py'ReCaptured(code: seq<Py'ReStep>, s: string): seq<string>
{
  var ms := Py'ReHits(code, s, 1, 0);
  seq(|ms|, i requires 0 <= i < |ms| => ms[i].groups[1])
}

// Positional bounds are clamped relative to the original string. Truncating
// only its right end preserves the meaning of ^ and left word boundaries.
function Py'ReBound(n: nat, i: int): (r: nat)
  ensures r <= n
{
  if i < 0 then 0 else if i > n then n else i
}

function Py'ReLookup(code: seq<Py'ReStep>, s: string, n: nat, full: bool,
                     search: bool, pos: int, stop: Option<int>): (r: Option<Py'ReHit>)
  ensures r.Some? ==> r.value.lo <= r.value.hi <= |s| && |r.value.groups| == n+1
{
  var limit := if stop.None? then |s| else Py'ReBound(|s|, stop.value);
  Py'ReFirst(code, s[..limit], n, full, search, Py'ReBound(|s|, pos))
}

function Py'ReIter(code: seq<Py'ReStep>, s: string, n: nat, pos: int, stop: Option<int>): (r: seq<Py'ReHit>)
  ensures forall i :: 0 <= i < |r| ==> |r[i].groups| == n+1
{
  var limit := if stop.None? then |s| else Py'ReBound(|s|, stop.value);
  Py'ReHits(code, s[..limit], n, Py'ReBound(|s|, pos))
}
