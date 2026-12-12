function PyCombining(c: char): nat
{
  var t := Ucd.Combining();
  if (c as int) < 128 then 0 else PyClass(t, c, 0, |t| / 3)
}

function Py'Combining(s: string): nat
  requires |s| == 1
{
  PyCombining(s[0])
}
