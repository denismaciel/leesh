function PyLines(s: string, keep: bool, i: nat): seq<string>
  requires i <= |s|
  decreases |s| - i
{
  if i == |s| then (if i == 0 then [] else [s])
  else if s[i] as int in {10,11,12,13,28,29,30,133,8232,8233} then
    var end := if s[i] == '\r' && i+1 < |s| && s[i+1] == '\n' then i+2 else i+1;
    [s[..(if keep then end else i)]] + PyLines(s[end..], keep, 0)
  else PyLines(s, keep, i+1)
}
