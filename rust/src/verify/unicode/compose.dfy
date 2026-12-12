function PyPair(t: string, a: char, b: char, lo: nat, hi: nat): (r: string)
  requires lo <= hi && 3 * hi <= |t|
  ensures |r| <= 1
  decreases hi - lo
{
  if lo == hi then "" else
  var i := (lo + hi) / 2;
  var k := 3 * i;
  if a < t[k] || (a == t[k] && b < t[k+1]) then PyPair(t, a, b, lo, i)
  else if a == t[k] && b == t[k+1] then [t[k+2]]
  else PyPair(t, a, b, i + 1, hi)
}

function PyComposite(a: char, b: char): (r: string)
  ensures |r| <= 1
{
  var x := a as int;
  var y := b as int;
  if 0x1100 <= x < 0x1113 && 0x1161 <= y < 0x1176 then
    [(0xAC00 + (x - 0x1100)*588 + (y - 0x1161)*28) as char]
  else if 0xAC00 <= x <= 0xD7A3 && (x - 0xAC00) % 28 == 0 && 0x11A7 < y < 0x11C3 then
    [(x + y - 0x11A7) as char]
  else
    var t := Ucd.Composition();
    PyPair(t, a, b, 0, |t| / 3)
}

// Retain the last unconsumed class when composition succeeds.
function PyCompose(s: string, starter: string, marks: string, last: nat): string
  decreases |s|
{
  if s == "" then starter + marks else
  var cc := PyCombining(s[0]);
  var pair := if starter != "" && (last == 0 || last < cc)
              then PyComposite(starter[0], s[0]) else "";
  if pair != "" then PyCompose(s[1..], pair, marks, last)
  else if cc == 0 then starter + marks + PyCompose(s[1..], [s[0]], "", 0)
  else PyCompose(s[1..], starter, marks + [s[0]], cc)
}

function Py'Compose(s: string): string
{
  if PyAscii(s) then s else PyCompose(s, "", "", 0)
}
