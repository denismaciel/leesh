function Strip(s: string): (r: string)
  ensures |r| <= |s|
  ensures r == "" || (!PySpace(r[0]) && !PySpace(r[|r|-1]))
  decreases |s|
{
  if s == "" then ""
  else if PySpace(s[0]) then Strip(s[1..])
  else if PySpace(s[|s|-1]) then Strip(s[..|s|-1])
  else s
}
