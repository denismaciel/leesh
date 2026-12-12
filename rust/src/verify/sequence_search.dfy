function Py'Index<T(==, !new)>(xs: seq<T>, x: T): (i: int)
  requires x in xs
  ensures 0 <= i < |xs| && xs[i] == x
  decreases |xs|
{
  if xs[0] == x then 0 else
    assert xs == [xs[0]] + xs[1..];
    1 + Py'Index(xs[1..], x)
}

function Py'Count<T(==, !new)>(xs: seq<T>, x: T): (n: int)
  ensures 0 <= n <= |xs|
  ensures n > 0 <==> x in xs
  decreases |xs|
{
  if |xs| == 0 then 0 else
    assert xs == [xs[0]] + xs[1..];
    (if xs[0] == x then 1 else 0) + Py'Count(xs[1..], x)
}
