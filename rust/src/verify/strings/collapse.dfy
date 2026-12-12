function PyWords(s: string, seen: bool, gap: bool): (r: string)
  ensures !seen && !gap && r != "" ==> !PySpace(r[0])
  ensures s != "" && !PySpace(s[0]) ==> r != ""
  decreases |s|
{
  if s == "" then ""
  else if PySpace(s[0]) then PyWords(s[1..], seen, seen)
  else (if gap then " " else "") + s[..1] + PyWords(s[1..], true, false)
}

function CollapseWhitespace(s: string): string
{
  PyWords(s, false, false)
}
