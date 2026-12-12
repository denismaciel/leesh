function Lstrip(s: string, chars: string): string
  decreases |s|
{
  if |s| > 0 && s[0] in chars then Lstrip(s[1..], chars) else s
}
