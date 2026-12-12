// One repeated character class. The parser encodes literal ranges as
// nonnegative pairs and the six Python character categories as negative tags.
datatype PyPattern = PyPattern(prefix: string, ranges: seq<(int, int)>, negate: bool, least: nat, most: int)

predicate PyReChar(p: PyPattern, c: char)
{
  var n := c as int;
  p.negate != (exists i ::
    0 <= i < |p.ranges| &&
    (var r := p.ranges[i];
     if r.0 == -1 then PySpace(c)
     else if r.0 == -2 then !PySpace(c)
     else if r.0 == -3 then PyIsDecimal([c])
     else if r.0 == -4 then !PyIsDecimal([c])
     else if r.0 == -5 then c == '_' || IsAlnum([c])
     else if r.0 == -6 then c != '_' && !IsAlnum([c])
     else r.0 <= n <= r.1))
}

predicate PyReAt(p: PyPattern, s: string)
{
  var start := |p.prefix|;
  start + p.least <= |s| && s[..start] == p.prefix &&
    forall i :: start <= i < start + p.least ==> PyReChar(p, s[i])
}
