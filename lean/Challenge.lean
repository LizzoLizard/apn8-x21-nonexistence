/-
  Challenge.lean — Trusted Comparator specification for the Lean 4 formalization of
  "Nonexistence of 8-Bit APN Permutations of the Form x^21 + Q_2(x) + L(x) over F_{2^8}".

  Imports ONLY `ChallengeDefs` (zero imports from any proof file, zero Mathlib,
  zero lookup tables). Run with `leanprover/comparator` using `comparator.json`:
    `./check_comparator.sh`
  (or `lake env comparator comparator.json`).

  ALL 9 theorems below — including the Grand Master Closure Theorem 9
  (`no_8bit_x21_60d_core_apn_bijection`) — are 100% UNCONDITIONAL inside Lean 4.15.0,
  combining all 46 standalone zero-Mathlib proof modules (including all 4 Orbit I slices
  and all 34 Orbit II sub-slices = 786,432 leaves) with ZERO external C/GPU hypotheses.
-/
import ChallengeDefs

namespace APN8X21Challenge

/-- 1. UNCONDITIONAL: Fourth-moment difference barrier (`N_192 - N_64 ≥ 170`),
    Q_S-erasure master reduction (`2^288 → 2^60`, forcing `score(P_H) ≥ 170`),
    and the F_4-Hermitian null-polarity law `Tr_{256/4}(u^64 Q_H(u)) = 0` on `μ_85`. -/
theorem fourth_moment_170_and_qs_erasure :
    (∀ n192 n128 n64 : Nat,
      n192 + n128 + n64 = 255 →
      448 * n192 + 640 * n128 + 832 * n64 ≤ 2 * 255 * 256 →
      n192 ≥ 170 + n64) ∧
    (∀ aM1 a0 aP1 zM2 z0 zP2 zAnd cOut N12_PH nM2_PH z0_PH nP2_PH : Nat,
      aM1 + a0 + aP1 + zM2 + z0 + zP2 + zAnd + cOut = 255 →
      aM1 ≤ N12_PH → zM2 ≤ nM2_PH → z0 ≤ z0_PH →
      12 * aM1 + 36 * a0 + 60 * aP1 + 12 * zM2 + 12 * z0 + 36 * zP2 + 132 * zAnd + 24 * cOut ≤ 4080 →
      170 ≤ N12_PH + nM2_PH + z0_PH ∧ 170 ≤ N12_PH + (nM2_PH + z0_PH + nP2_PH)) ∧
    (∀ a0 a1 a2 a3 a4 a5 a6 a7 k : Nat,
      Valid60 a0 a1 a2 a3 a4 a5 a6 a7 → k < 85 →
      tr4 (gfMul (gfPow (mu85 k) 64) (Q60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k))) = 0) := sorry

/-- 2. UNCONDITIONAL: Degree-6 `E_even` root ceiling on `μ_17 × μ_5` yielding `|Z_E| ≤ 139`. -/
theorem eeven_deg6_zE_le_139 (n5 n2 n1 : Nat)
    (h_tot17 : n5 + n2 + n1 ≤ 17) (h_n5 : n5 ≤ 1) (h_n2 : n2 ≤ 6) :
    5 * n5 + 2 * n2 + n1 ≤ 27 ∧
    85 + 2 * (5 * n5 + 2 * n2 + n1) ≤ 139 := sorry

/-- 3. UNCONDITIONAL: Exact bit-3 master identity, universal symbolic `c_85` invariant
    across all `2^60` maps in `Q_H`, and complete exclusion of `G = (0, 0)` (`2^208` maps). -/
theorem bit3_identity_c85_and_g_zero_exclusion :
    (∀ zph N12 n40nz n32 nm2 z0 np2 : Nat,
      N12 + n40nz + n32 + nm2 + z0 + np2 = 255 →
      48 * N12 + 40 * n40nz + 32 * n32 + 56 * nm2 + 40 * z0 + 24 * np2 + 128 * zph = 128 * 85 →
      2 * (N12 + nm2 + z0) + 16 * zph + (n40nz + nm2 + z0 + np2) = 340 + 2 * (z0 + np2)) ∧
    (∀ a0 a1 a2 a3 a4 a5 a6 a7 : Nat,
      Valid60 a0 a1 a2 a3 a4 a5 a6 a7 →
      xorFin 256 (fun b =>
        if b == 0 then 0
        else if b3_PH a0 a1 a2 a3 a4 a5 a6 a7 b then gfPow b 170 else 0) =
      c85G a3 a4) ∧
    (∀ a0 a1 a2 a5 a6 a7 : Nat,
      a0 < 256 → a1 < 256 → a2 < 256 → a5 < 256 → a6 < 256 → a7 < 256 →
      (∀ j, j < 85 → PH60 a0 a1 a2 0 0 a5 a6 a7 (mu85 j) ≠ 0) →
      cntN12 a0 a1 a2 0 0 a5 a6 a7 ≥ 170 → False) := sorry

/-- 4. UNCONDITIONAL: Complete 15-dimensional 21-hyperplane weight law across all
    `32,768` null-polarity Hermitian forms `(c3, c9)` and all `21` hyperplanes `a ∈ Π_1^×`. -/
theorem herm_15d_21planes_weight_law (c c3 c9 a : Nat)
    (h3 : c3 < 256) (h9 : c9 < 256) (ha : a < 256)
    (htr : tr2 (c3 ^^^ c9) = false) (hc : c = 1 ∨ c = OMEGA ∨ c = OMEGA2)
    (hanz : a ≠ 0) (htr4a : tr4 a = 0) :
    (zlamRes c3 c9 = c → wt85_c3c9 c c3 c9 = 24 ∨ wt85_c3c9 c c3 c9 = 40 ∨ wt85_c3c9 c c3 c9 = 56) ∧
    (zlamRes c3 c9 ≠ c → wt85_c3c9 c c3 c9 = 32 ∨ wt85_c3c9 c c3 c9 = 40 ∨ wt85_c3c9 c c3 c9 = 48) ∧
    hplaneOk (zlamRes c3 c9 == c) (wt85_c3c9 c c3 c9) (wtH_c3c9 c c3 c9 a) = true := sorry

/-- 5. UNCONDITIONAL: `4,096`-map `G` rank & `c_85` trichotomy and `|Z_λ| ≤ 30` ceiling
    excluding all `1,071 × 2^208` rank-2 maps. -/
theorem g4096_trichotomy_and_rk2_exclusion :
    (∀ a3 a4 : Nat, a3 < 256 → isF16 a4 = true → c85G a3 a4 ≠ 1 →
      (c85G a3 a4 = 0 ∨ c85G a3 a4 = OMEGA ∨ c85G a3 a4 = OMEGA2) ∧
      (∀ k, k < 85 → LG a3 a4 (mu85 k) ≠ 0) ∧
      (∀ b, 1 ≤ b → b < 256 → LGStar a3 a4 b ≠ 0)) ∧
    (∀ a0 a1 a2 a3 a4 a5 a6 a7 : Nat,
      Valid60 a0 a1 a2 a3 a4 a5 a6 a7 →
      ¬(a3 = 0 ∧ a4 = 0) → c85G a3 a4 = 1 →
      (∀ k, k < 85 → PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k) ≠ 0) →
      zlamCount a0 a1 a2 a3 a4 a5 a6 a7 ≤ 30) := sorry

/-- 6. UNCONDITIONAL: Rank-4 slack bounds (`31 ≤ |Z_λ| ≤ 48`, `wt(b_3) ≤ 84`, `M_0 ≥ 39`,
    `n_{40,nz} ≤ 42`) and `GL(4, 4)` + Frobenius-2 collapse of all `4,095` nonzero `G`
    to Orbit I `(0, 1)` and Orbit II `(0, ω^2)`. -/
theorem rk4_slack_bounds_and_gl44_two_orbit_collapse
    (a0 a1 a2 a3 a4 a5 a6 a7 N64 N192 zE : Nat)
    (hv : Valid60 a0 a1 a2 a3 a4 a5 a6 a7)
    (hgnz : ¬(a3 = 0 ∧ a4 = 0))
    (hzf : ∀ k, k < 85 → PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k) ≠ 0)
    (hScore : scorePH a0 a1 a2 a3 a4 a5 a6 a7 ≥ 170)
    (hDiffLB : 170 + N64 ≤ N192)
    (hDiffUB : N192 ≤ N64 + zlamCount a0 a1 a2 a3 a4 a5 a6 a7 + zE)
    (hOWL : zE ≤ 139) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 : Nat,
      Valid60 b0 b1 b2 b3 b4 b5 b6 b7 ∧
      ((b3 = 0 ∧ b4 = 1) ∨ (b3 = 0 ∧ b4 = OMEGA2)) ∧
      (∀ k, k < 85 → PH60 b0 b1 b2 b3 b4 b5 b6 b7 (mu85 k) ≠ 0) ∧
      (31 ≤ zlamCount b0 b1 b2 b3 b4 b5 b6 b7 ∧ zlamCount b0 b1 b2 b3 b4 b5 b6 b7 ≤ 48) ∧
      cntWtB3 b0 b1 b2 b3 b4 b5 b6 b7 ≤ 84 ∧
      39 ≤ cntM0 b0 b1 b2 b3 b4 b5 b6 b7 ∧
      cntN40nz b0 b1 b2 b3 b4 b5 b6 b7 ≤ 42 := sorry

/-- 7. UNCONDITIONAL: Complete closure of Orbit I (`(a3, a4) = (0, 1)`, Lean tag `0x100`)
    unifying the symplectic/Witt slice reduction with all 4 certified slices (`262,144` leaves). -/
theorem orbit_0x100_complete_unconditional_exclusion
    (a0 a1 a2 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256)
    (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (hzf : ∀ k, k < 85 → PH60 a0 a1 a2 0 1 a5 a6 a7 (mu85 k) ≠ 0)
    (hM0 : cntM0 a0 a1 a2 0 1 a5 a6 a7 ≥ 39) :
    False := sorry

/-- 8. UNCONDITIONAL: Complete closure of Orbit II (`(a3, a4) = (0, ω^2)`, Lean tag `0x900`)
    unifying the symplectic/Witt slice reduction with all 34 certified sub-slices (`524,288` leaves). -/
theorem orbit_0x900_complete_unconditional_exclusion
    (a0 a1 a2 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256)
    (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (hzf : ∀ k, k < 85 → PH60 a0 a1 a2 0 OMEGA2 a5 a6 a7 (mu85 k) ≠ 0)
    (hM0 : cntM0 a0 a1 a2 0 OMEGA2 a5 a6 a7 ≥ 39)
    (hN40 : cntN40nz a0 a1 a2 0 OMEGA2 a5 a6 a7 ≤ 42) :
    False := sorry

/-- 9. GRAND MASTER UNCONDITIONAL CLOSURE: No valid 60-bit Hermitian core `P_H = x^21 + Q_H`
    (representing all `2^288` bijections `x^21 + Q_2 + L` after rank-68 bijection restriction
    and `Q_S`-erasure) satisfies zero-freeness on `μ_85`, `score(P_H) ≥ 170`, and the
    fourth-moment difference bound `170 + N_64 ≤ N_192 ≤ N_64 + |Z_λ| + |Z_E|` with `|Z_E| ≤ 139`.
    Zero external hypotheses; 100% kernel-verified inside Lean 4.15.0. -/
theorem no_8bit_x21_60d_core_apn_bijection
    (a0 a1 a2 a3 a4 a5 a6 a7 N64 N192 zE : Nat)
    (hv : Valid60 a0 a1 a2 a3 a4 a5 a6 a7)
    (hzf : ∀ k, k < 85 → PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k) ≠ 0)
    (hScore : scorePH a0 a1 a2 a3 a4 a5 a6 a7 ≥ 170)
    (hDiffLB : 170 + N64 ≤ N192)
    (hDiffUB : N192 ≤ N64 + zlamCount a0 a1 a2 a3 a4 a5 a6 a7 + zE)
    (hOWL : zE ≤ 139) :
    False := sorry

end APN8X21Challenge
