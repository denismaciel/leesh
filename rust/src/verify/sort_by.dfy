function Py'Values<T, K>(pairs: seq<(T, K)>): (r: seq<T>)
  ensures |r| == |pairs|
  ensures forall i :: 0 <= i < |r| ==> r[i] == pairs[i].0
  decreases |pairs|
{
  if |pairs| == 0 then []
  else
    var rest := Py'Values(pairs[1..]);
    assert forall i :: 1 <= i < |pairs| ==> rest[i-1] == pairs[i].0;
    [pairs[0].0] + rest
}

// Sort the tail first. Insert the earlier item before equal keys in either
// direction, preserving Python's stability even when reverse is true.
function Py'InsertBy<T, K>(x: (T, K), xs: seq<(T, K)>, lt: (K, K) -> bool, rev: bool): (r: seq<(T, K)>)
  ensures |r| == |xs| + 1
  ensures multiset(r) == multiset(xs) + multiset{x}
  ensures multiset(Py'Values(r)) == multiset(Py'Values(xs)) + multiset{x.0}
  decreases |xs|
{
  if |xs| == 0 || !(if rev then lt(x.1, xs[0].1) else lt(xs[0].1, x.1)) then [x] + xs
  else
    assert xs == [xs[0]] + xs[1..];
    [xs[0]] + Py'InsertBy(x, xs[1..], lt, rev)
}

function Py'SortBy<T, K>(xs: seq<(T, K)>, lt: (K, K) -> bool, rev: bool): (r: seq<(T, K)>)
  ensures |r| == |xs|
  ensures multiset(r) == multiset(xs)
  ensures multiset(Py'Values(r)) == multiset(Py'Values(xs))
  decreases |xs|
{
  if |xs| == 0 then []
  else
    assert xs == [xs[0]] + xs[1..];
    Py'InsertBy(xs[0], Py'SortBy(xs[1..], lt, rev), lt, rev)
}

lemma Py'Unique<T(!new)>(xs: seq<T>)
  requires forall i, j :: 0 <= i < j < |xs| ==> xs[i] != xs[j]
  ensures forall x :: x in xs ==> multiset(xs)[x] == 1
{
  if |xs| > 0 {
    assert xs == [xs[0]] + xs[1..];
    assert xs[0] !in xs[1..];
    Py'Unique(xs[1..]);
  }
}

lemma Py'PreserveUnique<T(!new)>(xs: seq<T>, ys: seq<T>)
  requires multiset(xs) == multiset(ys)
  requires forall i, j :: 0 <= i < j < |xs| ==> xs[i] != xs[j]
  ensures forall i, j :: 0 <= i < j < |ys| ==> ys[i] != ys[j]
{
  Py'Unique(xs);
  forall i, j | 0 <= i < j < |ys|
    ensures ys[i] != ys[j]
  {
    assert ys == ys[..i] + [ys[i]] + ys[i+1..j] + [ys[j]] + ys[j+1..];
    assert ys[i] in multiset(ys);
    assert ys[i] in multiset(xs);
    assert ys[i] in xs;
  }
}

lemma Py'Members<T(!new)>(xs: seq<T>, ys: seq<T>)
  requires multiset(xs) == multiset(ys)
  ensures forall x :: x in xs <==> x in ys
{
  forall x | x in xs || x in ys
    ensures x in xs <==> x in ys
  {
    assert x in xs <==> x in multiset(xs);
    assert x in ys <==> x in multiset(ys);
  }
}

function Py'SortValues<T(!new), K>(xs: seq<T>, keys: seq<K>, lt: (K, K) -> bool, rev: bool): (r: seq<T>)
  requires |keys| == |xs|
  ensures |r| == |xs|
  ensures multiset(r) == multiset(xs)
  ensures forall i :: 0 <= i < |r| ==> r[i] in xs
  ensures forall x :: x in xs <==> x in r
  ensures (forall i, j :: 0 <= i < j < |xs| ==> xs[i] != xs[j]) ==>
          (forall i, j :: 0 <= i < j < |r| ==> r[i] != r[j])
{
  var pairs := seq(|xs|, i requires 0 <= i < |xs| => (xs[i], keys[i]));
  var sorted := Py'SortBy(pairs, lt, rev);
  assert Py'Values(pairs) == xs;
  var values := Py'Values(sorted);
  Py'Members(xs,values);
  assert forall i :: 0 <= i < |values| ==> values[i] in multiset(xs);
  assert (forall i, j :: 0 <= i < j < |xs| ==> xs[i] != xs[j]) ==>
         (forall i, j :: 0 <= i < j < |values| ==> values[i] != values[j]) by {
    if (forall i, j :: 0 <= i < j < |xs| ==> xs[i] != xs[j]) {
      Py'PreserveUnique(xs, values);
    }
  }
  values
}
