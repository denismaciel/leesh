function Py'Find(s: string, sub: string, start: int, stop: int, reverse: bool): (idx: int)
  ensures idx >= 0 ==> ((start >= 0 ==> idx >= start) && (stop >= 0 ==> idx + |sub| <= stop))
  ensures idx == -1 || (0 <= idx <= |s| - |sub| && s[idx..idx + |sub|] == sub)
  ensures start == 0 && stop == |s| ==> (idx >= 0 <==> ContainsStr(s, sub))
{
  var lo := PyClamp(|s|, start);
  var hi := PyClamp(|s|, stop);
  if start > |s| || hi < lo then -1
  else if |sub| == 0 then (if reverse then hi else lo)
  else
    var part := s[lo..hi];
    assert start == 0 && stop == |s| ==> part == s;
    var pos := if reverse then RfindSubstr(part, sub) else FindSubstr(part, sub);
    if pos < 0 then -1 else
      assert part[pos..pos + |sub|] == s[lo + pos..lo + pos + |sub|] by {
        forall j {:trigger part[pos..pos + |sub|][j]} | 0 <= j < |sub|
          ensures part[pos..pos + |sub|][j] == s[lo + pos..lo + pos + |sub|][j]
        {
          assert part[pos + j] == s[lo + pos + j];
        }
      }
      lo + pos
}

function Py'Found(idx: int): int
  requires idx >= 0
{
  idx
}
