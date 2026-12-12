function PyFindAll(p: PyPattern, s: string): seq<string>
  decreases |s|
{
  if s == "" then [] else
  var n := PyMatchSize(p, s);
  if n == 0 then PyFindAll(p, s[1..])
  else [s[..n]] + PyFindAll(p, s[n..])
}
