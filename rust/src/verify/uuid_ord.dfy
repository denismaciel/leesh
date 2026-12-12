function PyHexNumber(s: string): nat
  decreases |s|
{
  if s == "" then 0
  else
    var c := s[|s|-1] as int;
    var n := PyHexNumber(s[..|s|-1]);
    if c == 45 then n
    else if 48 <= c <= 57 then n * 16 + (c - 48)
    else if 97 <= c <= 102 then n * 16 + (c - 87)
    else 0
}

function UuidOrd(u: UUID): nat { PyHexNumber(u) }
function UuidLt(a: UUID, b: UUID): bool { UuidOrd(a) < UuidOrd(b) }
