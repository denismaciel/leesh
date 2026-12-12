function PySplitWords(s: string): seq<string>
{
  var single := CollapseWhitespace(s);
  if single == "" then [] else PySplit(single, " ")
}
