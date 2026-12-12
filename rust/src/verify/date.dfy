// Gregorian calendar with March as month zero. Days since 1970-01-01
// are shifted to 0000-03-01, placing leap days at the end of each year.
function FormatDateIso(d: Date): string
  ensures |FormatDateIso(d)| == 10
{
  var days := d + 719468;
  var cycle := days / 146097;
  var inCycle := days % 146097;
  // Account for leap days, non-leap centuries and the last day of the cycle.
  var year := (inCycle - inCycle / 1460 + inCycle / 36524 - inCycle / 146096) / 365;
  var inYear := inCycle - (365 * year + year / 4 - year / 100);
  var month := (5 * inYear + 2) / 153;
  var day := inYear - (153 * month + 2) / 5 + 1;
  var m := if month < 10 then month + 3 else month - 9;
  var y := cycle * 400 + year + (if month < 10 then 0 else 1);
  var digits := "0123456789";
  [digits[y / 1000 % 10], digits[y / 100 % 10], digits[y / 10 % 10], digits[y % 10],
   '-', digits[m / 10 % 10], digits[m % 10], '-', digits[day / 10 % 10], digits[day % 10]]
}
