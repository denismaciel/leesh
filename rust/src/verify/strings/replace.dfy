function ReplaceStr(s: string, old_s: string, new_s: string): string
  decreases |s|
{
  if old_s == "" then
    if s == "" then new_s else new_s + s[..1] + ReplaceStr(s[1..], old_s, new_s)
  else if |s| < |old_s| then s
  else if s[..|old_s|] == old_s then new_s + ReplaceStr(s[|old_s|..], old_s, new_s)
  else s[..1] + ReplaceStr(s[1..], old_s, new_s)
}
