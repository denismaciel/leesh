function PyOrd(s: string): nat
  requires |s| == 1
{
  s[0] as int
}
