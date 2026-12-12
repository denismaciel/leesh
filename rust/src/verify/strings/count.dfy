function Py'Occurrences(s: string, sub: string): (n: int)
  ensures 0 <= n <= |s| + 1
  ensures n > 0 <==> ContainsStr(s, sub)
  decreases |s|
{
  if |sub| == 0 then |s| + 1
  else if |s| < |sub| then 0
  else if s[..|sub|] == sub then 1 + Py'Occurrences(s[|sub|..], sub)
  else Py'Occurrences(s[1..], sub)
}

function Py'StrCount(s: string, sub: string, start: int, stop: int): (n: int)
  ensures 0 <= n <= |s| + 1
  ensures start == 0 && stop == |s| ==> (n > 0 <==> ContainsStr(s, sub))
{
  var lo := PyClamp(|s|, start);
  var hi := PyClamp(|s|, stop);
  assert start == 0 && stop == |s| ==> s[lo..hi] == s;
  if start > |s| || hi < lo then 0 else Py'Occurrences(s[lo..hi], sub)
}
