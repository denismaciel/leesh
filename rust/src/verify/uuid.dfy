// CPython UUID.__str__ uses lowercase hexadecimal in 8-4-4-4-12 groups.
type UUID = s: string | |s| == 36 &&
  (forall i :: 0 <= i < 36 ==>
    (if i in {8, 13, 18, 23} then s[i] == '-' else '0' <= s[i] <= '9' || 'a' <= s[i] <= 'f'))
  witness "00000000-0000-0000-0000-000000000000"
