function PyRange(start: int, stop: int, step: int): (r: seq<int>)
  requires step != 0
  ensures step == 1 ==> |r| == (if start < stop then stop - start else 0)
  ensures forall i :: 0 <= i < |r| ==> r[i] == start + i * step
{
  var distance := if step > 0 then stop - start else start - stop;
  var stride := if step > 0 then step else -step;
  var count := if distance <= 0 then 0 else 1 + (distance - 1) / stride;
  seq(count, i => start + i * step)
}
