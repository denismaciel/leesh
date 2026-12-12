predicate PyAscii(s: string)
{
  forall i :: 0 <= i < |s| ==> (s[i] as int) < 128
}

function PyCheckedAscii(s: string): string
  requires PyAscii(s)
{
  s
}
