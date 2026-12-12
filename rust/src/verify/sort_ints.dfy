predicate PyOrdered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}

function PyInsert(n: int, xs: seq<int>): (r: seq<int>)
  requires PyOrdered(xs)
  ensures PyOrdered(r)
  ensures |r| == |xs| + 1
  ensures multiset(r) == multiset(xs) + multiset{n}
  decreases |xs|
{
  if |xs| == 0 || n <= xs[0] then [n] + xs
  else
    assert xs == [xs[0]] + xs[1..];
    var tail := PyInsert(n, xs[1..]);
    assert forall i :: 0 <= i < |tail| ==> tail[i] in multiset(xs[1..]) + multiset{n};
    assert forall i :: 0 <= i < |tail| ==> xs[0] <= tail[i];
    [xs[0]] + tail
}

function PySortInts(xs: seq<int>): (r: seq<int>)
  ensures PyOrdered(r)
  ensures |r| == |xs|
  ensures multiset(r) == multiset(xs)
  decreases |xs|
{
  if |xs| == 0 then []
  else
    assert xs == [xs[0]] + xs[1..];
    PyInsert(xs[0], PySortInts(xs[1..]))
}
