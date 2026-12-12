// CPython str.encode("utf-8") for Unicode scalar strings. Store each octet
// in a 32-bit word so assembling the big-endian message words is lossless.
opaque function Py'Utf8Char(c: char): seq<bv32>
{
  var n := c as bv32;
  if n < 128 then [n]
  else if n < 2048 then [192 | (n >> 6), 128 | (n & 63)]
  else if n < 65536 then [224 | (n >> 12), 128 | ((n >> 6) & 63), 128 | (n & 63)]
  else [240 | (n >> 18), 128 | ((n >> 12) & 63), 128 | ((n >> 6) & 63), 128 | (n & 63)]
}

opaque function Py'Utf8(s: string): seq<bv32>
  decreases |s|
{
  if |s| == 0 then []
  else if |s| == 1 then Py'Utf8Char(s[0])
  else Py'Utf8(s[..|s|/2]) + Py'Utf8(s[|s|/2..])
}

// SHA-256, FIPS 180-4, sections 4.2.2, 5.1.1, 5.3.3 and 6.2.
opaque function Py'ShaLength(bits: nat, count: nat): (r: seq<bv32>)
  ensures |r| == count
  decreases count
{
  if count == 0 then []
  else Py'ShaLength(bits / 256, count - 1) + [(bits % 256) as bv32]
}

opaque function Py'ShaPad(msg: seq<bv32>): (r: seq<bv32>)
  ensures |r| % 64 == 0
{
  var zeros := (55 - |msg|) % 64;
  msg + [128] + seq(zeros, i => 0 as bv32) + Py'ShaLength(8 * |msg|, 8)
}

opaque function Py'ShaK(): (r: seq<bv32>)
  ensures |r| == 64
{
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]
}

opaque function Py'ShaSchedule(w: seq<bv32>): (r: seq<bv32>)
  requires 16 <= |w| <= 64
  ensures |r| == 64
  decreases 64 - |w|
{
  var t := |w|;
  if t == 64 then w else
  var x := w[t-15];
  var y := w[t-2];
  var s0 := x.RotateRight(7) ^ x.RotateRight(18) ^ (x >> 3);
  var s1 := y.RotateRight(17) ^ y.RotateRight(19) ^ (y >> 10);
  Py'ShaSchedule(w + [s1 + w[t-7] + s0 + w[t-16]])
}

opaque function Py'ShaRounds(w: seq<bv32>, state: seq<bv32>, t: nat): (r: seq<bv32>)
  requires |w| == 64 && |state| == 8 && t <= 64
  ensures |r| == 8
  decreases 64 - t
{
  if t == 64 then state else
  var a, b, c, d := state[0], state[1], state[2], state[3];
  var e, f, g, h := state[4], state[5], state[6], state[7];
  var choose := (e & f) ^ ((!e) & g);
  var majority := (a & b) ^ (a & c) ^ (b & c);
  var sum1 := e.RotateRight(6) ^ e.RotateRight(11) ^ e.RotateRight(25);
  var sum0 := a.RotateRight(2) ^ a.RotateRight(13) ^ a.RotateRight(22);
  var t1 := h + sum1 + choose + Py'ShaK()[t] + w[t];
  var t2 := sum0 + majority;
  Py'ShaRounds(w, [t1+t2, a, b, c, d+t1, e, f, g], t+1)
}

opaque function Py'ShaWord(msg: seq<bv32>, i: nat): bv32
  requires i+3 < |msg|
{
  (msg[i] << 24) | (msg[i+1] << 16) | (msg[i+2] << 8) | msg[i+3]
}

opaque function Py'ShaBlocks(msg: seq<bv32>, state: seq<bv32>): (r: seq<bv32>)
  requires |msg| % 64 == 0 && |state| == 8
  ensures |r| == 8
  decreases |msg|
{
  if |msg| == 0 then state else
  var words := seq(16, i requires 0 <= i < 16 => Py'ShaWord(msg, 4*i));
  var next := Py'ShaRounds(Py'ShaSchedule(words), state, 0);
  Py'ShaBlocks(msg[64..], seq(8, i requires 0 <= i < 8 => state[i] + next[i]))
}

opaque function Py'ShaDigit(word: bv32, i: nat): (c: char)
  requires i < 8
  ensures 48 <= c as int <= 57 || 97 <= c as int <= 102
{
  var n := ((word >> (28 - 4*i)) as int) % 16;
  (if n < 10 then 48 + n else 97 + n - 10) as char
}

opaque function Py'Sha256Hex(s: string): (r: string)
  ensures |r| == 64
  ensures forall i :: 0 <= i < 64 ==> (48 <= r[i] as int <= 57 || 97 <= r[i] as int <= 102)
{
  var h := Py'ShaBlocks(Py'ShaPad(Py'Utf8(s)),
    [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
     0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]);
  seq(64, i requires 0 <= i < 64 => Py'ShaDigit(h[i/8], i % 8))
}
