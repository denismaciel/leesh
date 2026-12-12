function PySplit(s: string, sep: string): (parts: seq<string>)
  requires |sep| > 0
  ensures |parts| > 0
  decreases |s|
{
  var pos := FindSubstr(s, sep);
  if pos < 0 then [s]
  else [s[..pos]] + PySplit(s[pos + |sep|..], sep)
}

function PyPartition(s: string, sep: string): (string, string, string)
  requires |sep| > 0
{
  var pos := FindSubstr(s, sep);
  if pos < 0 then (s, "", "")
  else (s[..pos], sep, s[pos + |sep|..])
}
