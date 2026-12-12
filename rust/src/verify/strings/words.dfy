function PySplitWords(s: string): (parts: seq<string>)
  ensures s != "" && !PySpace(s[0]) ==> |parts| > 0
{
  var single := CollapseWhitespace(s);
  if single == "" then [] else PySplit(single, " ")
}
