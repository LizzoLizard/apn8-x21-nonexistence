/-
  ChallengeDefs.lean — Zero-import textbook definitions for the Lean 4 Comparator
  specification of "Nonexistence of 8-Bit APN Permutations of the Form
  x^21 + Q_2(x) + L(x) over F_{2^8}".

  ZERO imports (pure Lean 4 Init only), ZERO lookup tables, ZERO Mathlib.
  Every algebraic object is defined directly from polynomial multiplication
  modulo x^8 + x^4 + x^3 + x^2 + 1 (0x11d) over F_2.
-/

namespace APN8X21Challenge

/-! ## 1. Finite field GF(2^8) = F_2[α] / (α^8 + α^4 + α^3 + α^2 + 1) -/

/-- Multiplication by α in GF(2^8) modulo 0x11d (x^8 + x^4 + x^3 + x^2 + 1). -/
def gfXtime (a : Nat) : Nat :=
  let a2 := (a <<< 1) &&& 0xff
  if a >= 128 then a2 ^^^ 0x1d else a2

/-- Textbook carryless polynomial multiplication in GF(2^8) modulo 0x11d. -/
def gfMul (a b : Nat) : Nat :=
  let a0 := a
  let a1 := gfXtime a0
  let a2 := gfXtime a1
  let a3 := gfXtime a2
  let a4 := gfXtime a3
  let a5 := gfXtime a4
  let a6 := gfXtime a5
  let a7 := gfXtime a6
  (if b.testBit 0 then a0 else 0) ^^^ (if b.testBit 1 then a1 else 0) ^^^
  (if b.testBit 2 then a2 else 0) ^^^ (if b.testBit 3 then a3 else 0) ^^^
  (if b.testBit 4 then a4 else 0) ^^^ (if b.testBit 5 then a5 else 0) ^^^
  (if b.testBit 6 then a6 else 0) ^^^ (if b.testBit 7 then a7 else 0)

/-- Repeated-multiplication exponentiation in GF(2^8). -/
def gfPow (x : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => gfMul x (gfPow x e)

/-- Primitive element α = 2 generates GF(2^8)^×; μ_85 = {α^(3k) : 0 ≤ k < 85}. -/
def mu85 (k : Nat) : Nat := gfPow 2 (3 * (k % 85))

/-- Subfield F_4 = {0, 1, ω, ω^2} with ω = α^85 = 214, ω^2 = α^170 = 215. -/
def OMEGA  : Nat := 214
def OMEGA2 : Nat := 215

/-- Membership in the subfield F_16 = {a ∈ GF(2^8) : a^16 = a}. -/
def isF16 (a : Nat) : Bool := a < 256 && (gfPow a 16 == a)

/-- Absolute trace Tr_{256/2}(a) = a + a^2 + a^4 + a^8 + a^16 + a^32 + a^64 + a^128 ∈ F_2. -/
def tr2 (a : Nat) : Bool :=
  let a2   := gfMul a a
  let a4   := gfMul a2 a2
  let a8   := gfMul a4 a4
  let a16  := gfMul a8 a8
  let a32  := gfMul a16 a16
  let a64  := gfMul a32 a32
  let a128 := gfMul a64 a64
  ((a ^^^ a2 ^^^ a4 ^^^ a8 ^^^ a16 ^^^ a32 ^^^ a64 ^^^ a128) &&& 1) == 1

/-- Relative trace Tr_{256/4}(a) = a + a^4 + a^16 + a^64 ∈ F_4. -/
def tr4 (a : Nat) : Nat :=
  a ^^^ gfPow a 4 ^^^ gfPow a 16 ^^^ gfPow a 64

/-- Finite sum over 0 ≤ i < n. -/
def sumFin : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

/-- Balanced finite sum over 0 ≤ b < 256. -/
def sum256 (f : Nat → Nat) : Nat := sumFin 256 f

/-- Finite XOR over 0 ≤ b < 256. -/
def xorFin : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => xorFin n f ^^^ f n

/-! ## 2. The 60-dimensional Hermitian core Q_H and P_H = x^21 + Q_H -/

/-- Explicit 8-block parameterization of the 60D Hermitian subspace Q_H (a_4 ∈ F_16). -/
def Q60 (a0 a1 a2 a3 a4 a5 a6 a7 u : Nat) : Nat :=
  (gfMul a0 (gfPow u 24) ^^^ gfMul (gfPow a0 4) (gfPow u 33)) ^^^
  (gfMul a1 (gfPow u 6)  ^^^ gfMul (gfPow a1 16) (gfPow u 36)) ^^^
  (gfMul a2 (gfPow u 48) ^^^ gfMul (gfPow a2 4) (gfPow u 129)) ^^^
  (gfMul a3 (gfPow u 96) ^^^ gfMul (gfPow a3 4) (gfPow u 66)) ^^^
  (gfMul a4 (gfPow u 72)) ^^^
  (gfMul a5 (gfPow u 9)  ^^^ gfMul (gfPow a5 64) (gfPow u 18)) ^^^
  (gfMul a6 (gfPow u 12) ^^^ gfMul (gfPow a6 16) (gfPow u 132)) ^^^
  (gfMul a7 (gfPow u 3)  ^^^ gfMul (gfPow a7 64) (gfPow u 144))

/-- The 60-bit core polynomial P_H(u) = u^21 + Q_H(u). -/
def PH60 (a0 a1 a2 a3 a4 a5 a6 a7 u : Nat) : Nat :=
  gfPow u 21 ^^^ Q60 a0 a1 a2 a3 a4 a5 a6 a7 u

/-- Governing 12-bit block Q_G(a3, a4, u) = a3 u^96 + a3^4 u^66 + a4 u^72. -/
def QG (a3 a4 u : Nat) : Nat :=
  gfMul a3 (gfPow u 96) ^^^ gfMul (gfPow a3 4) (gfPow u 66) ^^^ gfMul a4 (gfPow u 72)

/-- F_4-linear factor L_G satisfying Q_G(a3, a4, u) = u^64 * L_G(a3, a4, u)^2. -/
def LG (a3 a4 u : Nat) : Nat :=
  gfMul (gfPow a3 128) (gfPow u 16) ^^^ gfMul (gfPow a4 128) (gfPow u 4) ^^^ gfMul (gfPow a3 2) u

/-- Adjoint F_4-linear map L_G^*(a3, a4, b). -/
def LGStar (a3 a4 b : Nat) : Nat :=
  gfMul (gfPow b 16) (gfPow a3 8) ^^^ gfMul (gfPow b 64) (gfPow a4 32) ^^^ gfMul b (gfPow a3 2)

/-- Universal c_85 invariant c_85(a3, a4) = 1 + a3^34 + a3^136 + a4^10 ∈ F_4. -/
def c85G (a3 a4 : Nat) : Nat :=
  1 ^^^ gfPow a3 34 ^^^ gfPow a3 136 ^^^ gfPow a4 10

/-! ## 3. Weights on μ_85, Z_λ, bit-3, det_5, and the fourth-moment score -/

/-- μ_85-weight w_85(P_H, b) = |{u ∈ μ_85 : Tr_{256/2}(b * P_H(u)) = 1}|. -/
def wt85_PH (a0 a1 a2 a3 a4 a5 a6 a7 b : Nat) : Nat :=
  sumFin 85 (fun j => if tr2 (gfMul b (PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 j))) then 1 else 0)

/-- Bit-3 parity indicator b_3(P_H, b) = floor(w_85 / 8) mod 2. -/
def b3_PH (a0 a1 a2 a3 a4 a5 a6 a7 b : Nat) : Bool :=
  ((wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b >>> 3) &&& 1) == 1

/-- Canonical hyperplane weight wt_H(P_H, b) along H_{L_G^*(b)}. -/
def wtH_PH (a0 a1 a2 a3 a4 a5 a6 a7 b : Nat) : Nat :=
  sumFin 85 (fun j =>
    let u := mu85 j
    if (tr4 (gfMul (LGStar a3 a4 b) u) == 0) && tr2 (gfMul b (PH60 a0 a1 a2 a3 a4 a5 a6 a7 u))
    then 1 else 0)

/-- λ-degeneracy indicator on μ_85. -/
def isZlam (a0 a1 a2 a3 a4 a5 a6 a7 c k : Nat) : Bool :=
  let u := mu85 k
  PH60 a0 a1 a2 a3 a4 a5 a6 a7 u == gfMul c (LG a3 a4 u)

/-- Count |Z_λ(P_H)| across c ∈ F_4^× and u ∈ μ_85. -/
def zlamCount (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  sumFin 85 (fun k =>
    (if isZlam a0 a1 a2 a3 a4 a5 a6 a7 1 k then 1 else 0) +
    (if isZlam a0 a1 a2 a3 a4 a5 a6 a7 OMEGA k then 1 else 0) +
    (if isZlam a0 a1 a2 a3 a4 a5 a6 a7 OMEGA2 k then 1 else 0))

/-- Hermitian linear maps C_3(b), C_9(b) and residual zlamRes(c3, c9). -/
def C3 (a0 a1 a2 a3 _a5 a6 a7 b : Nat) : Nat :=
  gfMul a7 b ^^^
  gfMul (gfPow a2 8) (gfPow b 2) ^^^
  gfMul (gfPow a3 8) (gfPow b 8) ^^^
  gfMul (gfPow a2 16) (gfPow b 16) ^^^
  gfMul (gfPow a0 32) (gfPow b 32) ^^^
  gfMul (gfPow a6 64) (gfPow b 64) ^^^
  gfMul (gfPow a1 128) (gfPow b 128)

def C9 (a0 a1 a3 a4 a5 a6 a7 b : Nat) : Nat :=
  gfMul a5 b ^^^
  gfMul (gfPow a6 32) (gfPow b 2) ^^^
  gfMul (gfPow a3 16) (gfPow b 4) ^^^
  gfMul (gfPow a0 32) (gfPow b 8) ^^^
  gfMul (gfPow a7 4) (gfPow b 16) ^^^
  gfMul (gfPow a4 32) (gfPow b 32) ^^^
  gfMul (gfPow a1 4) (gfPow b 64) ^^^
  gfMul (gfPow a5 32) (gfPow b 128)

def zlamRes (c3 c9 : Nat) : Nat :=
  c3 ^^^ gfPow c3 128 ^^^ c9 ^^^ gfPow c9 32

/-- Mask b ∈ F_{2^8}^× factors uniquely as b = c * u^64 with c = b^85 ∈ F_4^× and u = (b c^2)^4 ∈ μ_85.
    It lies in Z_λ(P_H) iff P_H(u) = c * L_G(u). -/
def isZlamB (a0 a1 a2 a3 a4 a5 a6 a7 b : Nat) : Bool :=
  let c := gfPow b 85
  let u := gfPow (gfMul b (gfPow c 2)) 4
  PH60 a0 a1 a2 a3 a4 a5 a6 a7 u == gfMul c (LG a3 a4 u)

/-- Global weight w_85(c; c3, c9) of a 15D Hermitian form on μ_85. -/
def wt85_c3c9 (c c3 c9 : Nat) : Nat :=
  sumFin 85 (fun j =>
    let u := mu85 j
    if tr2 (gfMul c (gfPow u 21) ^^^ gfMul c3 (gfPow u 3) ^^^ gfMul c9 (gfPow u 9)) then 1 else 0)

/-- Hyperplane weight wt_H(c; c3, c9; a) restricted to H_a = {u ∈ μ_85 : Tr_{256/4}(a u) = 0}. -/
def wtH_c3c9 (c c3 c9 a : Nat) : Nat :=
  sumFin 85 (fun j =>
    let u := mu85 j
    if (tr4 (gfMul a u) == 0) &&
       tr2 (gfMul c (gfPow u 21) ^^^ gfMul c3 (gfPow u 3) ^^^ gfMul c9 (gfPow u 9))
    then 1 else 0)

/-- Exact 15D hyperplane compatibility predicate. -/
def hplaneOk (inZ : Bool) (w85 wh : Nat) : Bool :=
  if w85 == 24 then (wh == 0 || wh == 8)
  else if w85 == 32 then (wh == 0 || wh == 8)
  else if w85 == 40 then (if inZ then (wh == 0 || wh == 8 || wh == 16) else (wh == 8 || wh == 12))
  else if w85 == 48 then (wh == 8 || wh == 12 || wh == 16)
  else if w85 == 56 then (wh == 8 || wh == 16)
  else false

/-- Five-term determinant formula det_5(c3, c9) on Herm_4(F_4). -/
def det5 (c3 c9 : Nat) : Bool :=
  let tr4_2 (x : Nat) : Bool := ((x ^^^ gfMul x x) &&& 1) == 1
  let tr16_2 (x : Nat) : Bool :=
    let x2 := gfMul x x
    let x4 := gfMul x2 x2
    let x8 := gfMul x4 x4
    ((x ^^^ x2 ^^^ x4 ^^^ x8) &&& 1) == 1
  xor (tr4_2 (gfPow c3 85))
    (xor (tr4_2 (gfPow c9 85))
      (xor (tr16_2 (gfMul (gfPow c3 17) (gfPow c9 136)))
        (xor (tr2 (gfMul c3 (gfPow c9 28)))
          (tr2 (gfMul (gfPow c3 37) (gfPow c9 16))))))

/-- Stratum counts N_12, n_{-2}, z_0, and fourth-moment score = N_12 + n_{-2} + z_0. -/
def cntN12 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  sum256 (fun b => if b == 0 then 0 else if wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b == 48 then 1 else 0)

def cntNm2 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  sum256 (fun b => if b == 0 then 0 else if wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b == 56 then 1 else 0)

def cntZ0 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  sum256 (fun b =>
    if b == 0 then 0
    else if (wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b == 40) && isZlamB a0 a1 a2 a3 a4 a5 a6 a7 b then 1 else 0)

def scorePH (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  cntN12 a0 a1 a2 a3 a4 a5 a6 a7 + cntNm2 a0 a1 a2 a3 a4 a5 a6 a7 + cntZ0 a0 a1 a2 a3 a4 a5 a6 a7

/-- Count n_{40,nz}(P_H) = |{b ∉ Z_λ : w_85(P_H, b) = 40}|. -/
def cntN40nz (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  sum256 (fun b =>
    if b == 0 then 0
    else if (wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b == 40) && !isZlamB a0 a1 a2 a3 a4 a5 a6 a7 b then 1 else 0)

/-- Count M_0(P_H) = |{b ∈ F_{2^8}^× : wt_H(P_H, b) = 0}|. -/
def cntM0 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  sum256 (fun b =>
    if b == 0 then 0
    else if wtH_PH a0 a1 a2 a3 a4 a5 a6 a7 b == 0 then 1 else 0)

/-- Weight wt(b_3) = |{b ∈ F_{2^8}^× : b_3(P_H, b) = 1}|. -/
def cntWtB3 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  sum256 (fun b =>
    if b == 0 then 0
    else if b3_PH a0 a1 a2 a3 a4 a5 a6 a7 b then 1 else 0)

/-- Validity predicate for a 60-bit coefficient tuple in Q_H. -/
def Valid60 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Prop :=
  a0 < 256 ∧ a1 < 256 ∧ a2 < 256 ∧ a3 < 256 ∧
  isF16 a4 = true ∧ a5 < 256 ∧ a6 < 256 ∧ a7 < 256

end APN8X21Challenge
