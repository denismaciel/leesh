predicate PySpace(c: char)
{
  var n := c as int;
  9 <= n <= 13 || 28 <= n <= 32 || n in {133, 160, 5760, 8232, 8233, 8239, 8287, 12288} || 8192 <= n <= 8202
}

function PyTrim(s: string, left: bool): (r: string)
  ensures |r| <= |s|
  decreases |s|
{
  if s == "" then ""
  else if left && PySpace(s[0]) then PyTrim(s[1..], true)
  else if !left && PySpace(s[|s|-1]) then PyTrim(s[..|s|-1], false)
  else s
}
