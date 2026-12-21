/- AI wrote this Lean code for CODEX task883. Goldbach is open.
Legendre's counting recurrence for the small prime count blocks used with
Schoenfeld 1976 p. 340. https://doi.org/10.1090/S0025-5718-1976-0457374-X -/
import Init

namespace LeanLab.BS2022GRH.SchoenfeldCount883

def roughCount : List Nat → Nat → Nat
  | [], x => x
  | p :: ps, x =>
    if x = 0 then 0 else if x ≤ p then 1 else roughCount ps x - roughCount ps (x / p)

def primesThrough999 : List Nat :=
  [997, 991, 983, 977, 971, 967, 953, 947, 941, 937, 929, 919, 911, 907,
   887, 883, 881, 877, 863, 859, 857, 853, 839, 829, 827, 823, 821, 811,
   809, 797, 787, 773, 769, 761, 757, 751, 743, 739, 733, 727, 719, 709,
   701, 691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617,
   613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541, 523,
   521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439,
   433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353,
   349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269,
   263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191,
   181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109,
   107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47,
   43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem roughCount_999_certificate :
    roughCount primesThrough999 999999 + primesThrough999.length - 1 = 78498 := by
  decide +kernel

def primesThrough1414 : List Nat :=
  [1409, 1399, 1381, 1373, 1367, 1361, 1327, 1321, 1319, 1307, 1303, 1301, 1297, 1291,
   1289, 1283, 1279, 1277, 1259, 1249, 1237, 1231, 1229, 1223, 1217, 1213, 1201, 1193,
   1187, 1181, 1171, 1163, 1153, 1151, 1129, 1123, 1117, 1109, 1103, 1097, 1093, 1091,
   1087, 1069, 1063, 1061, 1051, 1049, 1039, 1033, 1031, 1021, 1019, 1013, 1009, 997,
   991, 983, 977, 971, 967, 953, 947, 941, 937, 929, 919, 911, 907, 887,
   883, 881, 877, 863, 859, 857, 853, 839, 829, 827, 823, 821, 811, 809,
   797, 787, 773, 769, 761, 757, 751, 743, 739, 733, 727, 719, 709, 701,
   691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617, 613,
   607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541, 523, 521,
   509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433,
   431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349,
   347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263,
   257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181,
   179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107,
   103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43,
   41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem roughCount_1414_certificate :
    roughCount primesThrough1414 1999999 + primesThrough1414.length - 1 = 148933 := by
  decide +kernel

def primesThrough1732 : List Nat :=
  [1723, 1721, 1709, 1699, 1697, 1693, 1669, 1667, 1663, 1657, 1637, 1627, 1621,
   1619, 1613, 1609, 1607, 1601, 1597, 1583, 1579, 1571, 1567, 1559, 1553, 1549,
   1543, 1531, 1523, 1511, 1499, 1493, 1489, 1487, 1483, 1481, 1471, 1459, 1453,
   1451, 1447, 1439, 1433, 1429, 1427, 1423] ++ primesThrough1414

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem roughCount_1732_certificate :
    roughCount primesThrough1732 2999999 + primesThrough1732.length - 1 = 216816 := by
  decide +kernel

def primesThrough1999 : List Nat :=
  [1999, 1997, 1993, 1987, 1979, 1973, 1951, 1949, 1933, 1931, 1913, 1907, 1901,
   1889, 1879, 1877, 1873, 1871, 1867, 1861, 1847, 1831, 1823, 1811, 1801, 1789,
   1787, 1783, 1777, 1759, 1753, 1747, 1741, 1733] ++ primesThrough1732

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem roughCount_1999_certificate :
    roughCount primesThrough1999 3999999 + primesThrough1999.length - 1 = 283146 := by
  decide +kernel

def primesThrough2236 : List Nat :=
  [2221, 2213, 2207, 2203, 2179, 2161, 2153, 2143, 2141, 2137, 2131, 2129, 2113,
   2111, 2099, 2089, 2087, 2083, 2081, 2069, 2063, 2053, 2039, 2029, 2027, 2017,
   2011, 2003] ++ primesThrough1999

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem roughCount_2236_certificate :
    roughCount primesThrough2236 4999999 + primesThrough2236.length - 1 = 348513 := by
  decide +kernel

#print axioms roughCount_999_certificate
#print axioms roughCount_1414_certificate

#print axioms roughCount_1732_certificate
#print axioms roughCount_1999_certificate
#print axioms roughCount_2236_certificate
end LeanLab.BS2022GRH.SchoenfeldCount883
