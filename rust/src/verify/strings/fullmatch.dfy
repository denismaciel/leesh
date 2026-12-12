predicate PyFullMatch(p: PyPattern, s: string, suffix: string)
{
  var start := |p.prefix|;
  var end := |s| - |suffix|;
  start + p.least <= end && (p.most == -1 || end - start <= p.most) &&
    s[..start] == p.prefix && s[end..] == suffix &&
    forall i :: start <= i < end ==> PyReChar(p, s[i])
}
