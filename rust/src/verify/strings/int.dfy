function PyDigits(n: nat): string
  decreases n
{
  var digit := "0123456789"[n % 10];
  if n < 10 then [digit] else PyDigits(n / 10) + [digit]
}

function IntToString(n: int): string
{
  if n < 0 then "-" + PyDigits(-n) else PyDigits(n)
}
