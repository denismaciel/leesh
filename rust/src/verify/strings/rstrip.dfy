function Rstrip(s: string, chars: string): string
  decreases |s|
{
  if |s| > 0 && s[|s|-1] in chars then Rstrip(s[..|s|-1], chars) else s
}
