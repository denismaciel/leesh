// Records are inclusive scalar intervals followed by a class number.
function PyClass(t: string, c: char, lo: nat, hi: nat): nat
  requires lo <= hi && 3 * hi <= |t|
  decreases hi - lo
{
  if lo == hi then 0 else
  var i := (lo + hi) / 2;
  var k := i * 3;
  if c < t[k] then PyClass(t, c, lo, i)
  else if c > t[k+1] then PyClass(t, c, i + 1, hi)
  else t[k+2] as int
}
