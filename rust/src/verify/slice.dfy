function PyClamp(n: int, index: int): (r: int)
  requires n >= 0
  ensures 0 <= r <= n
{
  if index < -n then 0 else if index < 0 then n + index
  else if index > n then n else index
}

function PySlice<T>(xs: seq<T>, start: int, stop: int): (r: seq<T>)
  ensures |r| <= |xs|
{
  var lo := PyClamp(|xs|, start);
  var hi := PyClamp(|xs|, stop);
  if hi <= lo then [] else xs[lo..hi]
}
