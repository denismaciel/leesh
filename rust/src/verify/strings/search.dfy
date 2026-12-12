predicate PySearch(p: PyPattern, s: string)
{
  exists i :: 0 <= i <= |s| && PyReAt(p, s[i..])
}
