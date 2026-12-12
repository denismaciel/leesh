// The table contains fully expanded scalars, except for Hangul syllables.
function PyExpansion(t: string, c: char, lo: nat, hi: nat, base: nat): (r: string)
  requires lo <= hi && 1 + 3 * hi <= base <= |t|
  ensures |r| > 0
  decreases hi - lo
{
  if lo == hi then [c] else
  var i := (lo + hi) / 2;
  var k := 1 + i * 3;
  if c < t[k] then PyExpansion(t, c, lo, i, base)
  else if c > t[k] then PyExpansion(t, c, i + 1, hi, base)
  else
    var a := base + (t[k+1] as int);
    var b := a + (t[k+2] as int);
    if a < b <= |t| then t[a..b] else [c]
}

function PyExpand(t: string, c: char): (r: string)
  ensures |r| > 0
{
  var j := (c as int) - 0xAC00;
  if 0 <= j < 11172 then
    [(0x1100 + j / 588) as char, (0x1161 + j / 28 % 21) as char]
      + (if j % 28 == 0 then "" else [(0x11A7 + j % 28) as char])
  else if t == "" then [c] else
    var n := t[0] as int;
    if 1 + 3*n > |t| then [c] else PyExpansion(t, c, 0, n, 1 + 3*n)
}

// Insert before equal classes when working from right to left.
function PyInsertMark(c: char, s: string): (r: string)
  ensures |r| == |s| + 1
  decreases |s|
{
  if s == "" || PyCombining(s[0]) == 0 || PyCombining(c) <= PyCombining(s[0])
  then [c] + s else [s[0]] + PyInsertMark(c, s[1..])
}

function PyOrderMarks(s: string, tail: string): (r: string)
  ensures |r| == |s| + |tail|
  decreases |s|
{
  if s == "" then tail else PyInsertMark(s[0], PyOrderMarks(s[1..], tail))
}

function PyDecompose(t: string, s: string): (r: string)
  ensures |r| >= |s|
  decreases |s|
{
  if s == "" then "" else PyOrderMarks(PyExpand(t, s[0]), PyDecompose(t, s[1..]))
}
