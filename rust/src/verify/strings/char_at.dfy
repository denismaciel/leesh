function Py'CharAt(s: string, i: int): (c: string)
  requires -|s| <= i < |s|
  ensures |c| == 1
{
  [s[if i < 0 then |s| + i else i]]
}
