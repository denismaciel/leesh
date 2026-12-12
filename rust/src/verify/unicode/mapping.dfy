// Fixed-width records contain the key and up to three output scalars.
function PyMapped(t: string, c: char, lo: nat, hi: nat): (r: string)
  requires lo <= hi && 4 * hi <= |t|
  ensures 1 <= |r| <= 3
  decreases hi - lo
{
  if lo == hi then [c] else
  var i := (lo + hi) / 2;
  var k := i * 4;
  if c < t[k] then PyMapped(t, c, lo, i)
  else if c > t[k] then PyMapped(t, c, i + 1, hi)
  else t[k+1..k + (if t[k+2] as int == 0 then 2 else if t[k+3] as int == 0 then 3 else 4)]
}

function PyCase(t: string, s: string): (r: string)
  ensures |s| <= |r| <= 3 * |s|
  decreases |s|
{
  if s == "" then ""
  else PyMapped(t, s[0], 0, |t| / 4) + PyCase(t, s[1..])
}

// Keep ASCII proofs independent of the hidden Unicode data.
function PyAsciiCase(s: string, upper: bool): (r: string)
  ensures |r| == |s|
{
  seq(|s|, i requires 0 <= i < |s| =>
    if upper && 'a' <= s[i] <= 'z' then (s[i] as int - 32) as char
    else if !upper && 'A' <= s[i] <= 'Z' then (s[i] as int + 32) as char
    else s[i])
}
