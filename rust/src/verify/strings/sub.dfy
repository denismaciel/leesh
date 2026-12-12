function PySub(p: PyPattern, s: string, replacement: string): string
  decreases |s|
{
  if s == "" then "" else
  var n := PyMatchSize(p, s);
  if n == 0 then s[..1] + PySub(p, s[1..], replacement)
  else replacement + PySub(p, s[n..], replacement)
}
