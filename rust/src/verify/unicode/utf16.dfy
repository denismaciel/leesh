// Unicode scalar values take one or two 16-bit code units.
// The unqualified UTF-16 codec also writes a two-byte byte order mark.
function Py'Utf16Bytes(text: string): (n: nat)
  ensures 2 * |text| <= n <= 4 * |text|
  ensures n % 2 == 0
  decreases |text|
{
  if |text| == 0 then 0
  else (if (text[0] as int) < 65536 then 2 else 4) + Py'Utf16Bytes(text[1..])
}
