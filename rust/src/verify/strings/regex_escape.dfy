function Py'ReEscape(s: string): (r: string)
  ensures |s| <= |r| <= 2 * |s|
  decreases |s|
{
  if s == "" then "" else
  var c := s[0];
  var special := 9 <= c as int <= 13 || c in " #$&()*+-.?[\\]^{|}~";
  (if special then "\\" else "") + [c] + Py'ReEscape(s[1..])
}
