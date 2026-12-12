function PyRun(p: PyPattern, s: string, limit: int): (n: nat)
  ensures n <= |s|
  decreases |s|
{
  if s == "" || limit == 0 || !PyReChar(p, s[0]) then 0
  else 1 + PyRun(p, s[1..], limit - 1)
}

function PyMatchSize(p: PyPattern, s: string): (n: nat)
  ensures n <= |s|
{
  if !PyReAt(p, s) then 0
  else |p.prefix| + PyRun(p, s[|p.prefix|..], p.most)
}
