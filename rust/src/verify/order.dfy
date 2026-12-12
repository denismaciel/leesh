// Callers see only the permutation contract. Each use can have a different
// order, so a proof must cover every possible insertion or iteration order.
method Py'Order<T(==, !new)>(s: set<T>) returns (r: seq<T>)
  ensures |r| == |s|
  ensures forall k :: k in r <==> k in s
  ensures forall i :: 0 <= i < |r| ==> r[i] in s
  ensures forall i, j :: 0 <= i < j < |r| ==> r[i] != r[j]
  decreases |s|
{
  if s == {} {
    return [];
  }
  var head :| head in s;
  var tail := Py'Order(s - {head});
  r := [head] + tail;
  assert s == {head} + (s - {head});
  forall i, j | 0 <= i < j < |r|
    ensures r[i] != r[j]
  {
    assert r[j] == tail[j - 1];
    if i > 0 {
      assert r[i] == tail[i - 1];
    }
  }
}
