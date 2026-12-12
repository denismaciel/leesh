predicate PyCasedNeighbor(s: string, before: bool)
  decreases |s|
{
  if s == "" then false else
  var c := if before then s[|s|-1] else s[0];
  var t := Ucd.Sigma();
  var kind := PyClass(t, c, 0, |t| / 3);
  if kind == 2 then PyCasedNeighbor(if before then s[..|s|-1] else s[1..], before)
  else kind == 1
}

function PyLowerAt(s: string, i: nat): (r: string)
  requires i <= |s|
  ensures |s| - i <= |r| <= 3 * (|s| - i)
  decreases |s| - i
{
  if i == |s| then "" else
  var t := Ucd.Lower();
  var mapped := PyMapped(t, s[i], 0, |t| / 4);
  var part := if s[i] == 'Σ' && PyCasedNeighbor(s[..i], true) && !PyCasedNeighbor(s[i+1..], false)
              then "ς" else mapped;
  part + PyLowerAt(s, i + 1)
}

function Lower(s: string): (r: string)
  ensures |s| <= |r| <= 3 * |s|
{
  if PyAscii(s) then PyAsciiCase(s, false) else PyLowerAt(s, 0)
}
