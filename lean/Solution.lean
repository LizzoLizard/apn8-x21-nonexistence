/-
  Solution.lean — Complete, 100% unconditional, zero-`sorry`, zero-`native_decide`,
  zero-Mathlib proof of ALL 9 flagship theorems in `Challenge.lean`, unifying all
  46 standalone Pure-Init Lean 4.15.0 proof modules in `src/` (including all 4 Orbit I
  slices and all 34 Orbit II sub-slices = 786,432 leaves) inside the Lean 4 kernel.
-/
import ChallengeDefs
import APN8X21Full60DQHFrobeniusAndPow248OddKillTheorem
import APN8X21GZeroPow208KillAndHerm4DetFiveTermC85Theorem
import APN8X21Herm15DHyperplaneLaw21PlanesTheorem
import APN8X21LGWPhiZlam48AndGL44CollapseTheorem
import APN8X21Orbit0x100ReductionTheorem
import APN8X21Orbit0x100Slice0KillTheorem
import APN8X21Orbit0x100Slice1KillTheorem
import APN8X21Orbit0x100Slice2KillTheorem
import APN8X21Orbit0x100Slice3KillTheorem
import APN8X21Orbit0x900ReductionTheorem
import APN8X21Orbit0x900Slice0Q0KillTheorem
import APN8X21Orbit0x900Slice0Q1KillTheorem
import APN8X21Orbit0x900Slice0Q2KillTheorem
import APN8X21Orbit0x900Slice0Q3KillTheorem
import APN8X21Orbit0x900Slice1Q0KillTheorem
import APN8X21Orbit0x900Slice1Q1KillTheorem
import APN8X21Orbit0x900Slice1Q2KillTheorem
import APN8X21Orbit0x900Slice1Q3KillTheorem
import APN8X21Orbit0x900Slice2Q0KillTheorem
import APN8X21Orbit0x900Slice2Q1KillTheorem
import APN8X21Orbit0x900Slice2Q2KillTheorem
import APN8X21Orbit0x900Slice2Q3KillTheorem
import APN8X21Orbit0x900Slice3Q0KillTheorem
import APN8X21Orbit0x900Slice3Q1KillTheorem
import APN8X21Orbit0x900Slice3Q2KillTheorem
import APN8X21Orbit0x900Slice3Q3KillTheorem
import APN8X21Orbit0x900Slice4Q0KillTheorem
import APN8X21Orbit0x900Slice4Q1KillTheorem
import APN8X21Orbit0x900Slice4Q2KillTheorem
import APN8X21Orbit0x900Slice4Q3KillTheorem
import APN8X21Orbit0x900Slice5Q0KillTheorem
import APN8X21Orbit0x900Slice5Q1KillTheorem
import APN8X21Orbit0x900Slice5Q2KillTheorem
import APN8X21Orbit0x900Slice5Q3KillTheorem
import APN8X21Orbit0x900Slice6Q0KillTheorem
import APN8X21Orbit0x900Slice6Q1AKillTheorem
import APN8X21Orbit0x900Slice6Q1BKillTheorem
import APN8X21Orbit0x900Slice6Q2KillTheorem
import APN8X21Orbit0x900Slice6Q3AKillTheorem
import APN8X21Orbit0x900Slice6Q3BKillTheorem
import APN8X21Orbit0x900Slice7Q0KillTheorem
import APN8X21Orbit0x900Slice7Q1KillTheorem
import APN8X21Orbit0x900Slice7Q2KillTheorem
import APN8X21Orbit0x900Slice7Q3KillTheorem
import APN8X21QSErasureAndPow288To60DReductionTheorem
import APN8X21Rk2Pow218KillTheorem

namespace APN8X21Challenge

/-! ## Section 1: Pure-Textbook `ChallengeDefs` ↔ Fast-Table Equivalence Bridges -/

private theorem gfMul_eq_34C (a b : Nat) (ha : a < 256) (hb : b < 256) :
    gfMul a b = APN8X21LGWPhiAndGL44.mulFast a b := by
  rw [APN8X21LGWPhiAndGL44.mulFast_eq_gfMul a b ha hb]
  unfold APN8X21LGWPhiAndGL44.gfMul gfMul
  simp only [APN8X21LGWPhiAndGL44.strict_eq]
  rfl

private theorem gfPow_eq_34C (x : Nat) (hx : x < 256) :
    ∀ e : Nat, gfPow x e = APN8X21LGWPhiAndGL44.powFast x e
  | 0 => rfl
  | e + 1 => by
    simp only [gfPow]
    rw [gfPow_eq_34C x hx e, gfMul_eq_34C x _ hx (APN8X21LGWPhiAndGL44.powFast_lt256 x e)]
    have h1 := APN8X21LGWPhiAndGL44.powFast_one x hx
    have hadd := APN8X21LGWPhiAndGL44.powFast_add x 1 e hx
    rw [h1] at hadd
    have heq : 1 + e = e + 1 := Nat.add_comm 1 e
    rw [← hadd, heq]

private theorem tr2_eq_34C_tbl :
    APN8X21LGWPhiAndGL44.allPow2 8 0 (fun a => tr2 a == APN8X21LGWPhiAndGL44.tr2 a) = true := by
  decide

private theorem tr2_eq_34C (a : Nat) (ha : a < 256) :
    tr2 a = APN8X21LGWPhiAndGL44.tr2 a :=
  beq_iff_eq.mp (APN8X21LGWPhiAndGL44.all256_spec _ tr2_eq_34C_tbl a ha)

private theorem tr4_eq_34C (a : Nat) (ha : a < 256) :
    tr4 a = APN8X21LGWPhiAndGL44.tr4 a := by
  unfold tr4 APN8X21LGWPhiAndGL44.tr4
  rw [gfPow_eq_34C a ha 4, gfPow_eq_34C a ha 16, gfPow_eq_34C a ha 64]

private theorem isTr4Zero_eq_34C (a : Nat) (ha : a < 256) :
    (tr4 a == 0) = APN8X21LGWPhiAndGL44.isTr4Zero a := by
  have hs := APN8X21LGWPhiAndGL44.all256_spec _ APN8X21LGWPhiAndGL44.gf_tables_sound a ha
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rw [tr4_eq_34C a ha, hs.1.1.2]

private theorem isF16_eq_34C (a : Nat) :
    isF16 a = APN8X21LGWPhiAndGL44.isF16 a := by
  unfold isF16 APN8X21LGWPhiAndGL44.isF16
  by_cases ha : a < 256
  · simp [ha, gfPow_eq_34C a ha 16]
  · simp [ha]

private theorem mu85_eq_34C (k : Nat) :
    mu85 k = APN8X21LGWPhiAndGL44.mu85 k := by
  unfold mu85 APN8X21LGWPhiAndGL44.mu85 APN8X21LGWPhiAndGL44.expAt
  rw [gfPow_eq_34C 2 (by omega) (3 * (k % 85))]
  unfold APN8X21LGWPhiAndGL44.powFast APN8X21LGWPhiAndGL44.expAt
  have hlog2 : APN8X21LGWPhiAndGL44.logAt 2 = 1 := by decide
  have hmod : (3 * (k % 85)) % 255 = (3 * k) % 255 := by omega
  by_cases h0 : k % 85 = 0
  · have h30 : 3 * (k % 85) = 0 := by omega
    have h3k : (3 * k) % 255 = 0 := by omega
    simp [h30, h3k]; decide
  · have h3ne : (3 * (k % 85) == 0) = false := by
      cases h : (3 * (k % 85) == 0)
      · rfl
      · exfalso; simp [beq_iff_eq] at h; omega
    simp [h3ne, hlog2, hmod]

private theorem mu85_lt256 (k : Nat) : mu85 k < 256 := by
  rw [mu85_eq_34C]; exact APN8X21LGWPhiAndGL44.mu85_lt256 k

private theorem Q60_eq_34C (a0 a1 a2 a3 a4 a5 a6 a7 u : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256) (hu : u < 256) :
    Q60 a0 a1 a2 a3 a4 a5 a6 a7 u = APN8X21LGWPhiAndGL44.Q60 a0 a1 a2 a3 a4 a5 a6 a7 u := by
  unfold Q60 APN8X21LGWPhiAndGL44.Q60
  simp only [gfPow_eq_34C _ h0, gfPow_eq_34C _ h1, gfPow_eq_34C _ h2, gfPow_eq_34C _ h3,
             gfPow_eq_34C _ h5, gfPow_eq_34C _ h6, gfPow_eq_34C _ h7, gfPow_eq_34C _ hu]
  repeat first
    | (rw [gfMul_eq_34C _ _ (APN8X21LGWPhiAndGL44.powFast_lt256 _ _) (APN8X21LGWPhiAndGL44.powFast_lt256 _ _)])
    | (rw [gfMul_eq_34C _ _ h0 (APN8X21LGWPhiAndGL44.powFast_lt256 _ _)])
    | (rw [gfMul_eq_34C _ _ h1 (APN8X21LGWPhiAndGL44.powFast_lt256 _ _)])
    | (rw [gfMul_eq_34C _ _ h2 (APN8X21LGWPhiAndGL44.powFast_lt256 _ _)])
    | (rw [gfMul_eq_34C _ _ h3 (APN8X21LGWPhiAndGL44.powFast_lt256 _ _)])
    | (rw [gfMul_eq_34C _ _ h4 (APN8X21LGWPhiAndGL44.powFast_lt256 _ _)])
    | (rw [gfMul_eq_34C _ _ h5 (APN8X21LGWPhiAndGL44.powFast_lt256 _ _)])
    | (rw [gfMul_eq_34C _ _ h6 (APN8X21LGWPhiAndGL44.powFast_lt256 _ _)])
    | (rw [gfMul_eq_34C _ _ h7 (APN8X21LGWPhiAndGL44.powFast_lt256 _ _)])

private theorem PH60_eq_34C (a0 a1 a2 a3 a4 a5 a6 a7 u : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256) (hu : u < 256) :
    PH60 a0 a1 a2 a3 a4 a5 a6 a7 u = APN8X21LGWPhiAndGL44.PH60 a0 a1 a2 a3 a4 a5 a6 a7 u := by
  unfold PH60 APN8X21LGWPhiAndGL44.PH60
  rw [gfPow_eq_34C u hu 21, Q60_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 u h0 h1 h2 h3 h4 h5 h6 h7 hu]

private theorem LG_eq_34C (a3 a4 u : Nat) (h3 : a3 < 256) (h4 : a4 < 256) (hu : u < 256) :
    LG a3 a4 u = APN8X21LGWPhiAndGL44.LG a3 a4 u := by
  unfold LG APN8X21LGWPhiAndGL44.LG
  simp only [gfPow_eq_34C _ h3, gfPow_eq_34C _ h4, gfPow_eq_34C _ hu]
  rw [gfMul_eq_34C _ _ (APN8X21LGWPhiAndGL44.powFast_lt256 _ _) (APN8X21LGWPhiAndGL44.powFast_lt256 _ _),
      gfMul_eq_34C _ _ (APN8X21LGWPhiAndGL44.powFast_lt256 _ _) (APN8X21LGWPhiAndGL44.powFast_lt256 _ _),
      gfMul_eq_34C _ _ (APN8X21LGWPhiAndGL44.powFast_lt256 _ _) hu]

private theorem LGStar_eq_34C (a3 a4 b : Nat) (h3 : a3 < 256) (h4 : a4 < 256) (hb : b < 256) :
    LGStar a3 a4 b = APN8X21LGWPhiAndGL44.LGStar a3 a4 b := by
  unfold LGStar APN8X21LGWPhiAndGL44.LGStar
  simp only [gfPow_eq_34C _ h3, gfPow_eq_34C _ h4, gfPow_eq_34C _ hb]
  rw [gfMul_eq_34C _ _ (APN8X21LGWPhiAndGL44.powFast_lt256 _ _) (APN8X21LGWPhiAndGL44.powFast_lt256 _ _),
      gfMul_eq_34C _ _ (APN8X21LGWPhiAndGL44.powFast_lt256 _ _) (APN8X21LGWPhiAndGL44.powFast_lt256 _ _),
      gfMul_eq_34C _ _ hb (APN8X21LGWPhiAndGL44.powFast_lt256 _ _)]

private theorem c85G_eq_34C (a3 a4 : Nat) (h3 : a3 < 256) (h4 : a4 < 256) :
    c85G a3 a4 = APN8X21LGWPhiAndGL44.c85G a3 a4 := by
  unfold c85G APN8X21LGWPhiAndGL44.c85G
  rw [gfPow_eq_34C a3 h3 34, gfPow_eq_34C a3 h3 136, gfPow_eq_34C a4 h4 10]

private theorem zlamRes_eq_34C (c3 c9 : Nat) (h3 : c3 < 256) (h9 : c9 < 256) :
    zlamRes c3 c9 = APN8X21LGWPhiAndGL44.zlamRes c3 c9 := by
  unfold zlamRes APN8X21LGWPhiAndGL44.zlamRes
  rw [gfPow_eq_34C c3 h3 128, gfPow_eq_34C c9 h9 32]

private theorem sumFin_eq_34C : ∀ n (f g : Nat → Nat),
    (∀ j, j < n → f j = g j) → sumFin n f = APN8X21LGWPhiAndGL44.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [sumFin, APN8X21LGWPhiAndGL44.sumFin]
    rw [sumFin_eq_34C n f g (fun j hj => h j (by omega)), h n (by omega)]

private theorem sumFin_split (f : Nat → Nat) :
    ∀ k base, sumFin (base + (1 <<< k)) f = sumFin base f + APN8X21LGWPhiAndGL44.sumNatPow2 k base f
  | 0, base => by
    have h1 : (1 <<< 0) = 1 := rfl
    rw [h1]; rfl
  | k + 1, base => by
    have hsh : (1 <<< (k + 1)) = (1 <<< k) + (1 <<< k) := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    rw [hsh, ← Nat.add_assoc, sumFin_split f k (base + (1 <<< k)), sumFin_split f k base]
    simp only [APN8X21LGWPhiAndGL44.sumNatPow2]
    omega

private theorem sum256_eq_34C (f g : Nat → Nat) (h : ∀ b, b < 256 → f b = g b) :
    sum256 f = APN8X21LGWPhiAndGL44.sumNatPow2 8 0 g := by
  unfold sum256
  have h1 := sumFin_split f 8 0
  have h0 : sumFin 0 f = 0 := rfl
  have h256 : 0 + (1 <<< 8) = 256 := rfl
  rw [h256, h0, Nat.zero_add] at h1
  rw [h1]
  exact APN8X21LGWPhiAndGL44.sumNatPow2_congr 8 0 f g (fun b _ hb => h b (by simpa using hb))

private theorem xorFin_split (f : Nat → Nat) :
    ∀ k base, xorFin (base + (1 <<< k)) f = xorFin base f ^^^ APN8X21GZeroKill.xorPow2 k base f
  | 0, base => by
    have h1 : (1 <<< 0) = 1 := rfl
    rw [h1]; rfl
  | k + 1, base => by
    have hsh : (1 <<< (k + 1)) = (1 <<< k) + (1 <<< k) := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    rw [hsh, ← Nat.add_assoc, xorFin_split f k (base + (1 <<< k)), xorFin_split f k base]
    simp only [APN8X21GZeroKill.xorPow2]
    rw [Nat.xor_assoc]

private theorem xorFin256_eq_33 (f g : Nat → Nat) (h : ∀ b, b < 256 → f b = g b) :
    xorFin 256 f = APN8X21GZeroKill.xorPow2 8 0 g := by
  have h1 := xorFin_split f 8 0
  have h0 : xorFin 0 f = 0 := rfl
  have h256 : 0 + (1 <<< 8) = 256 := rfl
  rw [h256, h0, Nat.zero_xor] at h1
  rw [h1]
  have hcongr : ∀ k base, (∀ x, base ≤ x → x < base + (1 <<< k) → f x = g x) →
      APN8X21GZeroKill.xorPow2 k base f = APN8X21GZeroKill.xorPow2 k base g := by
    intro k; induction k with
    | zero => intro base hc; exact hc base (Nat.le_refl _) (by simp [Nat.shiftLeft_eq])
    | succ k ih =>
      intro base hc
      have hsh : (1 <<< (k + 1)) = (1 <<< k) + (1 <<< k) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      simp only [APN8X21GZeroKill.xorPow2]
      rw [ih base (fun x h1 h2 => hc x h1 (by omega)),
          ih (base + (1 <<< k)) (fun x h1 h2 => hc x (by omega) (by omega))]
  exact hcongr 8 0 (fun b _ hb => h b (by simpa using hb))

private theorem wt85_PH_eq_34C (a0 a1 a2 a3 a4 a5 a6 a7 b : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256) (hb : b < 256) :
    wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b = APN8X21LGWPhiAndGL44.wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b := by
  unfold wt85_PH APN8X21LGWPhiAndGL44.wt85_PH
  apply sumFin_eq_34C; intro j _
  rw [mu85_eq_34C j,
      PH60_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 _ h0 h1 h2 h3 h4 h5 h6 h7 (APN8X21LGWPhiAndGL44.mu85_lt256 j),
      gfMul_eq_34C b _ hb (APN8X21LGWPhiAndGL44.PH60_lt256 _ _ _ _ _ _ _ _ _),
      tr2_eq_34C _ (APN8X21LGWPhiAndGL44.mulFast_lt256 _ _)]

private theorem wtH_PH_eq_34C (a0 a1 a2 a3 a4 a5 a6 a7 b : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256) (hb : b < 256) :
    wtH_PH a0 a1 a2 a3 a4 a5 a6 a7 b = APN8X21LGWPhiAndGL44.wtH_PH a0 a1 a2 a3 a4 a5 a6 a7 b := by
  unfold wtH_PH APN8X21LGWPhiAndGL44.wtH_PH
  apply sumFin_eq_34C; intro j _
  dsimp only
  rw [mu85_eq_34C j,
      LGStar_eq_34C a3 a4 b h3 h4 hb,
      gfMul_eq_34C _ _ (APN8X21LGWPhiAndGL44.LGStar_lt256 _ _ _) (APN8X21LGWPhiAndGL44.mu85_lt256 j),
      isTr4Zero_eq_34C _ (APN8X21LGWPhiAndGL44.mulFast_lt256 _ _),
      PH60_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 _ h0 h1 h2 h3 h4 h5 h6 h7 (APN8X21LGWPhiAndGL44.mu85_lt256 j),
      gfMul_eq_34C b _ hb (APN8X21LGWPhiAndGL44.PH60_lt256 _ _ _ _ _ _ _ _ _),
      tr2_eq_34C _ (APN8X21LGWPhiAndGL44.mulFast_lt256 _ _)]

private theorem isZlam_eq_34C (a0 a1 a2 a3 a4 a5 a6 a7 c k : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256) (hc : c < 256) :
    isZlam a0 a1 a2 a3 a4 a5 a6 a7 c k = APN8X21LGWPhiAndGL44.isZlam a0 a1 a2 a3 a4 a5 a6 a7 c k := by
  unfold isZlam APN8X21LGWPhiAndGL44.isZlam
  dsimp only
  rw [mu85_eq_34C k,
      PH60_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 _ h0 h1 h2 h3 h4 h5 h6 h7 (APN8X21LGWPhiAndGL44.mu85_lt256 k),
      LG_eq_34C a3 a4 _ h3 h4 (APN8X21LGWPhiAndGL44.mu85_lt256 k),
      gfMul_eq_34C c _ hc (APN8X21LGWPhiAndGL44.LG_lt256 _ _ _)]

private theorem zlamCount_eq_34C (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256) :
    zlamCount a0 a1 a2 a3 a4 a5 a6 a7 = APN8X21LGWPhiAndGL44.zlamCount a0 a1 a2 a3 a4 a5 a6 a7 := by
  unfold zlamCount APN8X21LGWPhiAndGL44.zlamCount OMEGA OMEGA2
  apply sumFin_eq_34C; intro k _
  rw [isZlam_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 1 k h0 h1 h2 h3 h4 h5 h6 h7 (by omega),
      isZlam_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 214 k h0 h1 h2 h3 h4 h5 h6 h7 (by omega),
      isZlam_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 215 k h0 h1 h2 h3 h4 h5 h6 h7 (by omega)]

private theorem isZlamB_factor_ok :
    APN8X21LGWPhiAndGL44.allPow2 8 0 (fun b =>
      (b == 0) || (
        let c1 := APN8X21LGWPhiAndGL44.powFast b 85
        let u1 := APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.mulFast b (APN8X21LGWPhiAndGL44.powFast c1 2)) 4
        let k := (APN8X21LGWPhiAndGL44.logAt b * 58) % 85
        let u2 := APN8X21LGWPhiAndGL44.mu85 k
        let u64 := APN8X21LGWPhiAndGL44.powFast u2 64
        let c2 := if b == APN8X21LGWPhiAndGL44.mulFast 1 u64 then 1
                  else if b == APN8X21LGWPhiAndGL44.mulFast 214 u64 then 214 else 215
        (c1 == c2) && (u1 == u2))) = true := by
  decide

private theorem isZlamB_eq_34C (a0 a1 a2 a3 a4 a5 a6 a7 b : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (hb1 : 1 ≤ b) (hb2 : b < 256) :
    isZlamB a0 a1 a2 a3 a4 a5 a6 a7 b = APN8X21LGWPhiAndGL44.isZlamB a0 a1 a2 a3 a4 a5 a6 a7 b := by
  have hf := APN8X21LGWPhiAndGL44.all256_spec _ isZlamB_factor_ok b hb2
  have hbnz : (b == 0) = false := beq_false_of_ne (by omega)
  simp only [hbnz, Bool.false_or, Bool.and_eq_true] at hf
  have hfc := beq_iff_eq.mp hf.1
  have hfu := beq_iff_eq.mp hf.2
  unfold isZlamB APN8X21LGWPhiAndGL44.isZlamB APN8X21LGWPhiAndGL44.isZlam
  dsimp only
  have hc_eq : gfPow b 85 = APN8X21LGWPhiAndGL44.powFast b 85 := gfPow_eq_34C b hb2 85
  have hu_eq : gfPow (gfMul b (gfPow (gfPow b 85) 2)) 4 =
      APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.mulFast b (APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.powFast b 85) 2)) 4 := by
    rw [hc_eq, gfPow_eq_34C _ (APN8X21LGWPhiAndGL44.powFast_lt256 _ _) 2,
        gfMul_eq_34C b _ hb2 (APN8X21LGWPhiAndGL44.powFast_lt256 _ _),
        gfPow_eq_34C _ (APN8X21LGWPhiAndGL44.mulFast_lt256 _ _) 4]
  rw [hu_eq, hfu, hc_eq, hfc]
  have hclt2 : (if b == APN8X21LGWPhiAndGL44.mulFast 1 (APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.mu85 ((APN8X21LGWPhiAndGL44.logAt b * 58) % 85)) 64) then 1
                else if b == APN8X21LGWPhiAndGL44.mulFast 214 (APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.mu85 ((APN8X21LGWPhiAndGL44.logAt b * 58) % 85)) 64) then 214 else 215) < 256 := by
    split
    · omega
    · split <;> omega
  rw [PH60_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 _ h0 h1 h2 h3 h4 h5 h6 h7 (APN8X21LGWPhiAndGL44.mu85_lt256 _),
      LG_eq_34C a3 a4 _ h3 h4 (APN8X21LGWPhiAndGL44.mu85_lt256 _),
      gfMul_eq_34C _ _ hclt2 (APN8X21LGWPhiAndGL44.LG_lt256 _ _ _)]

private theorem cntN12_eq_34C (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256) :
    cntN12 a0 a1 a2 a3 a4 a5 a6 a7 = APN8X21LGWPhiAndGL44.cntN12 a0 a1 a2 a3 a4 a5 a6 a7 := by
  unfold cntN12 APN8X21LGWPhiAndGL44.cntN12
  apply sum256_eq_34C; intro b hb
  by_cases hbz : b = 0
  · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
  · have hbnz : (b == 0) = false := beq_false_of_ne hbz
    simp only [hbnz, Bool.false_eq_true, ↓reduceIte]
    rw [wt85_PH_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 b h0 h1 h2 h3 h4 h5 h6 h7 hb]

private theorem cntNm2_eq_34C (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256) :
    cntNm2 a0 a1 a2 a3 a4 a5 a6 a7 = APN8X21LGWPhiAndGL44.cntNm2 a0 a1 a2 a3 a4 a5 a6 a7 := by
  unfold cntNm2 APN8X21LGWPhiAndGL44.cntNm2
  apply sum256_eq_34C; intro b hb
  by_cases hbz : b = 0
  · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
  · have hbnz : (b == 0) = false := beq_false_of_ne hbz
    simp only [hbnz, Bool.false_eq_true, ↓reduceIte]
    rw [wt85_PH_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 b h0 h1 h2 h3 h4 h5 h6 h7 hb]

private theorem cntZ0_eq_34C (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256) :
    cntZ0 a0 a1 a2 a3 a4 a5 a6 a7 = APN8X21LGWPhiAndGL44.cntZ0 a0 a1 a2 a3 a4 a5 a6 a7 := by
  unfold cntZ0 APN8X21LGWPhiAndGL44.cntZ0
  apply sum256_eq_34C; intro b hb
  by_cases hbz : b = 0
  · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
  · have hbnz : (b == 0) = false := beq_false_of_ne hbz
    simp only [hbnz, Bool.false_eq_true, ↓reduceIte]
    rw [wt85_PH_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 b h0 h1 h2 h3 h4 h5 h6 h7 hb,
        isZlamB_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 b h0 h1 h2 h3 h4 h5 h6 h7 (by omega) hb]

private theorem scorePH_eq_34C (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256) :
    scorePH a0 a1 a2 a3 a4 a5 a6 a7 = APN8X21LGWPhiAndGL44.scorePH a0 a1 a2 a3 a4 a5 a6 a7 := by
  unfold scorePH APN8X21LGWPhiAndGL44.scorePH
  rw [cntN12_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7,
      cntNm2_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7,
      cntZ0_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7]

private theorem cntN40nz_eq_34C (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256) :
    cntN40nz a0 a1 a2 a3 a4 a5 a6 a7 = APN8X21LGWPhiAndGL44.cntN40nz a0 a1 a2 a3 a4 a5 a6 a7 := by
  unfold cntN40nz APN8X21LGWPhiAndGL44.cntN40nz
  apply sum256_eq_34C; intro b hb
  by_cases hbz : b = 0
  · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
  · have hbnz : (b == 0) = false := beq_false_of_ne hbz
    simp only [hbnz, Bool.false_eq_true, ↓reduceIte]
    rw [wt85_PH_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 b h0 h1 h2 h3 h4 h5 h6 h7 hb,
        isZlamB_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 b h0 h1 h2 h3 h4 h5 h6 h7 (by omega) hb]

private theorem cntM0_eq_34C (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256) :
    cntM0 a0 a1 a2 a3 a4 a5 a6 a7 = APN8X21LGWPhiAndGL44.cntM0 a0 a1 a2 a3 a4 a5 a6 a7 := by
  unfold cntM0 APN8X21LGWPhiAndGL44.cntM0
  apply sum256_eq_34C; intro b hb
  by_cases hbz : b = 0
  · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
  · have hbnz : (b == 0) = false := beq_false_of_ne hbz
    simp only [hbnz, Bool.false_eq_true, ↓reduceIte]
    rw [wtH_PH_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 b h0 h1 h2 h3 h4 h5 h6 h7 hb]

private theorem cntWtB3_eq_34C (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256) :
    cntWtB3 a0 a1 a2 a3 a4 a5 a6 a7 = APN8X21LGWPhiAndGL44.cntWtB3 a0 a1 a2 a3 a4 a5 a6 a7 := by
  unfold cntWtB3 b3_PH APN8X21LGWPhiAndGL44.cntWtB3
  apply sum256_eq_34C; intro b hb
  by_cases hbz : b = 0
  · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
  · have hbnz : (b == 0) = false := beq_false_of_ne hbz
    simp only [hbnz, Bool.false_eq_true, ↓reduceIte]
    rw [wt85_PH_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 b h0 h1 h2 h3 h4 h5 h6 h7 hb]

/-! ## Section 2: Cross-Module Recursive-Helper Bridges (`sumFin`, `sumNatPow2`, `evalListXor`) -/

private theorem sumFin_34C_33 : ∀ n f, APN8X21LGWPhiAndGL44.sumFin n f = APN8X21GZeroKill.sumFin n f
  | 0, _ => rfl
  | n + 1, f => by simp only [APN8X21LGWPhiAndGL44.sumFin, APN8X21GZeroKill.sumFin]; rw [sumFin_34C_33 n f]

private theorem sumNat_34C_33 : ∀ k base f, APN8X21LGWPhiAndGL44.sumNatPow2 k base f = APN8X21GZeroKill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21LGWPhiAndGL44.sumNatPow2, APN8X21GZeroKill.sumNatPow2]; rw [sumNat_34C_33 k base f, sumNat_34C_33 k (base + (1 <<< k)) f]

private theorem sumFin_34C_34A : ∀ n f, APN8X21LGWPhiAndGL44.sumFin n f = APN8X21Herm15DHyperplaneLaw21Planes.sumFin n f
  | 0, _ => rfl
  | n + 1, f => by simp only [APN8X21LGWPhiAndGL44.sumFin, APN8X21Herm15DHyperplaneLaw21Planes.sumFin]; rw [sumFin_34C_34A n f]

private theorem sumFin_34C_34B : ∀ n f, APN8X21LGWPhiAndGL44.sumFin n f = APN8X21Rk2Kill.sumFin n f
  | 0, _ => rfl
  | n + 1, f => by simp only [APN8X21LGWPhiAndGL44.sumFin, APN8X21Rk2Kill.sumFin]; rw [sumFin_34C_34B n f]

private theorem sumFin_34C_35M : ∀ n f, APN8X21LGWPhiAndGL44.sumFin n f = APN8X21Orbit0x100Reduction.sumFin n f
  | 0, _ => rfl
  | n + 1, f => by simp only [APN8X21LGWPhiAndGL44.sumFin, APN8X21Orbit0x100Reduction.sumFin]; rw [sumFin_34C_35M n f]

private theorem sumNat_34C_35M : ∀ k base f, APN8X21LGWPhiAndGL44.sumNatPow2 k base f = APN8X21Orbit0x100Reduction.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21LGWPhiAndGL44.sumNatPow2, APN8X21Orbit0x100Reduction.sumNatPow2]; rw [sumNat_34C_35M k base f, sumNat_34C_35M k (base + (1 <<< k)) f]

private theorem sumFin_34C_36M : ∀ n f, APN8X21LGWPhiAndGL44.sumFin n f = APN8X21Orbit0x900Reduction.sumFin n f
  | 0, _ => rfl
  | n + 1, f => by simp only [APN8X21LGWPhiAndGL44.sumFin, APN8X21Orbit0x900Reduction.sumFin]; rw [sumFin_34C_36M n f]

private theorem sumNat_34C_36M : ∀ k base f, APN8X21LGWPhiAndGL44.sumNatPow2 k base f = APN8X21Orbit0x900Reduction.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21LGWPhiAndGL44.sumNatPow2, APN8X21Orbit0x900Reduction.sumNatPow2]; rw [sumNat_34C_36M k base f, sumNat_34C_36M k (base + (1 <<< k)) f]

private theorem testBit_eq_shr_and1 (m a : Nat) : m.testBit a = (((m >>> a) &&& 1) == 1) := by
  unfold Nat.testBit
  rw [Nat.and_comm]
  have hlt : (m >>> a) &&& 1 < 2 := by
    rw [Nat.and_one_is_mod]
    exact Nat.mod_lt _ (by decide)
  cases h : ((m >>> a) &&& 1) with
  | zero => rfl
  | succ k => cases k with | zero => rfl | succ _ => omega

private theorem sumFin_35M_s100_0 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x100Reduction.sumFin n f = APN8X21Orbit0x100Slice0Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x100Reduction.sumFin, APN8X21Orbit0x100Slice0Kill.sumFin]; rw [sumFin_35M_s100_0 n f g h, h n]

private theorem sumNat_35M_s100_0 : ∀ k base f, APN8X21Orbit0x100Reduction.sumNatPow2 k base f = APN8X21Orbit0x100Slice0Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x100Reduction.sumNatPow2, APN8X21Orbit0x100Slice0Kill.sumNatPow2]; rw [sumNat_35M_s100_0 k base f, sumNat_35M_s100_0 k (base + (1 <<< k)) f]

private theorem evalList_35M_s100_0 : ∀ l idx acc, APN8X21Orbit0x100Reduction.evalListXor l idx acc = APN8X21Orbit0x100Slice0Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x100Reduction.evalListXor, APN8X21Orbit0x100Slice0Kill.evalListXor]
    split <;> exact evalList_35M_s100_0 rest idx _

private theorem sumFin_35M_s100_1 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x100Reduction.sumFin n f = APN8X21Orbit0x100Slice1Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x100Reduction.sumFin, APN8X21Orbit0x100Slice1Kill.sumFin]; rw [sumFin_35M_s100_1 n f g h, h n]

private theorem sumNat_35M_s100_1 : ∀ k base f, APN8X21Orbit0x100Reduction.sumNatPow2 k base f = APN8X21Orbit0x100Slice1Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x100Reduction.sumNatPow2, APN8X21Orbit0x100Slice1Kill.sumNatPow2]; rw [sumNat_35M_s100_1 k base f, sumNat_35M_s100_1 k (base + (1 <<< k)) f]

private theorem evalList_35M_s100_1 : ∀ l idx acc, APN8X21Orbit0x100Reduction.evalListXor l idx acc = APN8X21Orbit0x100Slice1Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x100Reduction.evalListXor, APN8X21Orbit0x100Slice1Kill.evalListXor]
    split <;> exact evalList_35M_s100_1 rest idx _

private theorem sumFin_35M_s100_2 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x100Reduction.sumFin n f = APN8X21Orbit0x100Slice2Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x100Reduction.sumFin, APN8X21Orbit0x100Slice2Kill.sumFin]; rw [sumFin_35M_s100_2 n f g h, h n]

private theorem sumNat_35M_s100_2 : ∀ k base f, APN8X21Orbit0x100Reduction.sumNatPow2 k base f = APN8X21Orbit0x100Slice2Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x100Reduction.sumNatPow2, APN8X21Orbit0x100Slice2Kill.sumNatPow2]; rw [sumNat_35M_s100_2 k base f, sumNat_35M_s100_2 k (base + (1 <<< k)) f]

private theorem evalList_35M_s100_2 : ∀ l idx acc, APN8X21Orbit0x100Reduction.evalListXor l idx acc = APN8X21Orbit0x100Slice2Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x100Reduction.evalListXor, APN8X21Orbit0x100Slice2Kill.evalListXor]
    split <;> exact evalList_35M_s100_2 rest idx _

private theorem sumFin_35M_s100_3 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x100Reduction.sumFin n f = APN8X21Orbit0x100Slice3Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x100Reduction.sumFin, APN8X21Orbit0x100Slice3Kill.sumFin]; rw [sumFin_35M_s100_3 n f g h, h n]

private theorem sumNat_35M_s100_3 : ∀ k base f, APN8X21Orbit0x100Reduction.sumNatPow2 k base f = APN8X21Orbit0x100Slice3Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x100Reduction.sumNatPow2, APN8X21Orbit0x100Slice3Kill.sumNatPow2]; rw [sumNat_35M_s100_3 k base f, sumNat_35M_s100_3 k (base + (1 <<< k)) f]

private theorem evalList_35M_s100_3 : ∀ l idx acc, APN8X21Orbit0x100Reduction.evalListXor l idx acc = APN8X21Orbit0x100Slice3Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x100Reduction.evalListXor, APN8X21Orbit0x100Slice3Kill.evalListXor]
    split <;> exact evalList_35M_s100_3 rest idx _

private theorem sumFin_36M_s900_0 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice0Q0Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice0Q0Kill.sumFin]; rw [sumFin_36M_s900_0 n f g h, h n]

private theorem sumNat_36M_s900_0 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice0Q0Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice0Q0Kill.sumNatPow2]; rw [sumNat_36M_s900_0 k base f, sumNat_36M_s900_0 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_0 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice0Q0Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice0Q0Kill.evalListXor]
    split <;> exact evalList_36M_s900_0 rest idx _

private theorem sumFin_36M_s900_1 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice0Q1Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice0Q1Kill.sumFin]; rw [sumFin_36M_s900_1 n f g h, h n]

private theorem sumNat_36M_s900_1 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice0Q1Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice0Q1Kill.sumNatPow2]; rw [sumNat_36M_s900_1 k base f, sumNat_36M_s900_1 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_1 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice0Q1Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice0Q1Kill.evalListXor]
    split <;> exact evalList_36M_s900_1 rest idx _

private theorem sumFin_36M_s900_2 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice0Q2Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice0Q2Kill.sumFin]; rw [sumFin_36M_s900_2 n f g h, h n]

private theorem sumNat_36M_s900_2 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice0Q2Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice0Q2Kill.sumNatPow2]; rw [sumNat_36M_s900_2 k base f, sumNat_36M_s900_2 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_2 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice0Q2Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice0Q2Kill.evalListXor]
    split <;> exact evalList_36M_s900_2 rest idx _

private theorem sumFin_36M_s900_3 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice0Q3Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice0Q3Kill.sumFin]; rw [sumFin_36M_s900_3 n f g h, h n]

private theorem sumNat_36M_s900_3 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice0Q3Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice0Q3Kill.sumNatPow2]; rw [sumNat_36M_s900_3 k base f, sumNat_36M_s900_3 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_3 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice0Q3Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice0Q3Kill.evalListXor]
    split <;> exact evalList_36M_s900_3 rest idx _

private theorem sumFin_36M_s900_4 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice1Q0Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice1Q0Kill.sumFin]; rw [sumFin_36M_s900_4 n f g h, h n]

private theorem sumNat_36M_s900_4 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice1Q0Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice1Q0Kill.sumNatPow2]; rw [sumNat_36M_s900_4 k base f, sumNat_36M_s900_4 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_4 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice1Q0Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice1Q0Kill.evalListXor]
    split <;> exact evalList_36M_s900_4 rest idx _

private theorem sumFin_36M_s900_5 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice1Q1Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice1Q1Kill.sumFin]; rw [sumFin_36M_s900_5 n f g h, h n]

private theorem sumNat_36M_s900_5 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice1Q1Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice1Q1Kill.sumNatPow2]; rw [sumNat_36M_s900_5 k base f, sumNat_36M_s900_5 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_5 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice1Q1Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice1Q1Kill.evalListXor]
    split <;> exact evalList_36M_s900_5 rest idx _

private theorem sumFin_36M_s900_6 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice1Q2Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice1Q2Kill.sumFin]; rw [sumFin_36M_s900_6 n f g h, h n]

private theorem sumNat_36M_s900_6 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice1Q2Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice1Q2Kill.sumNatPow2]; rw [sumNat_36M_s900_6 k base f, sumNat_36M_s900_6 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_6 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice1Q2Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice1Q2Kill.evalListXor]
    split <;> exact evalList_36M_s900_6 rest idx _

private theorem sumFin_36M_s900_7 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice1Q3Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice1Q3Kill.sumFin]; rw [sumFin_36M_s900_7 n f g h, h n]

private theorem sumNat_36M_s900_7 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice1Q3Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice1Q3Kill.sumNatPow2]; rw [sumNat_36M_s900_7 k base f, sumNat_36M_s900_7 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_7 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice1Q3Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice1Q3Kill.evalListXor]
    split <;> exact evalList_36M_s900_7 rest idx _

private theorem sumFin_36M_s900_8 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice2Q0Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice2Q0Kill.sumFin]; rw [sumFin_36M_s900_8 n f g h, h n]

private theorem sumNat_36M_s900_8 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice2Q0Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice2Q0Kill.sumNatPow2]; rw [sumNat_36M_s900_8 k base f, sumNat_36M_s900_8 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_8 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice2Q0Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice2Q0Kill.evalListXor]
    split <;> exact evalList_36M_s900_8 rest idx _

private theorem sumFin_36M_s900_9 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice2Q1Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice2Q1Kill.sumFin]; rw [sumFin_36M_s900_9 n f g h, h n]

private theorem sumNat_36M_s900_9 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice2Q1Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice2Q1Kill.sumNatPow2]; rw [sumNat_36M_s900_9 k base f, sumNat_36M_s900_9 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_9 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice2Q1Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice2Q1Kill.evalListXor]
    split <;> exact evalList_36M_s900_9 rest idx _

private theorem sumFin_36M_s900_10 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice2Q2Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice2Q2Kill.sumFin]; rw [sumFin_36M_s900_10 n f g h, h n]

private theorem sumNat_36M_s900_10 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice2Q2Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice2Q2Kill.sumNatPow2]; rw [sumNat_36M_s900_10 k base f, sumNat_36M_s900_10 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_10 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice2Q2Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice2Q2Kill.evalListXor]
    split <;> exact evalList_36M_s900_10 rest idx _

private theorem sumFin_36M_s900_11 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice2Q3Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice2Q3Kill.sumFin]; rw [sumFin_36M_s900_11 n f g h, h n]

private theorem sumNat_36M_s900_11 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice2Q3Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice2Q3Kill.sumNatPow2]; rw [sumNat_36M_s900_11 k base f, sumNat_36M_s900_11 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_11 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice2Q3Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice2Q3Kill.evalListXor]
    split <;> exact evalList_36M_s900_11 rest idx _

private theorem sumFin_36M_s900_12 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice3Q0Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice3Q0Kill.sumFin]; rw [sumFin_36M_s900_12 n f g h, h n]

private theorem sumNat_36M_s900_12 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice3Q0Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice3Q0Kill.sumNatPow2]; rw [sumNat_36M_s900_12 k base f, sumNat_36M_s900_12 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_12 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice3Q0Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice3Q0Kill.evalListXor]
    split <;> exact evalList_36M_s900_12 rest idx _

private theorem sumFin_36M_s900_13 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice3Q1Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice3Q1Kill.sumFin]; rw [sumFin_36M_s900_13 n f g h, h n]

private theorem sumNat_36M_s900_13 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice3Q1Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice3Q1Kill.sumNatPow2]; rw [sumNat_36M_s900_13 k base f, sumNat_36M_s900_13 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_13 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice3Q1Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice3Q1Kill.evalListXor]
    split <;> exact evalList_36M_s900_13 rest idx _

private theorem sumFin_36M_s900_14 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice3Q2Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice3Q2Kill.sumFin]; rw [sumFin_36M_s900_14 n f g h, h n]

private theorem sumNat_36M_s900_14 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice3Q2Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice3Q2Kill.sumNatPow2]; rw [sumNat_36M_s900_14 k base f, sumNat_36M_s900_14 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_14 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice3Q2Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice3Q2Kill.evalListXor]
    split <;> exact evalList_36M_s900_14 rest idx _

private theorem sumFin_36M_s900_15 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice3Q3Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice3Q3Kill.sumFin]; rw [sumFin_36M_s900_15 n f g h, h n]

private theorem sumNat_36M_s900_15 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice3Q3Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice3Q3Kill.sumNatPow2]; rw [sumNat_36M_s900_15 k base f, sumNat_36M_s900_15 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_15 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice3Q3Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice3Q3Kill.evalListXor]
    split <;> exact evalList_36M_s900_15 rest idx _

private theorem sumFin_36M_s900_16 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice4Q0Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice4Q0Kill.sumFin]; rw [sumFin_36M_s900_16 n f g h, h n]

private theorem sumNat_36M_s900_16 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice4Q0Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice4Q0Kill.sumNatPow2]; rw [sumNat_36M_s900_16 k base f, sumNat_36M_s900_16 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_16 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice4Q0Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice4Q0Kill.evalListXor]
    split <;> exact evalList_36M_s900_16 rest idx _

private theorem sumFin_36M_s900_17 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice4Q1Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice4Q1Kill.sumFin]; rw [sumFin_36M_s900_17 n f g h, h n]

private theorem sumNat_36M_s900_17 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice4Q1Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice4Q1Kill.sumNatPow2]; rw [sumNat_36M_s900_17 k base f, sumNat_36M_s900_17 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_17 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice4Q1Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice4Q1Kill.evalListXor]
    split <;> exact evalList_36M_s900_17 rest idx _

private theorem sumFin_36M_s900_18 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice4Q2Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice4Q2Kill.sumFin]; rw [sumFin_36M_s900_18 n f g h, h n]

private theorem sumNat_36M_s900_18 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice4Q2Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice4Q2Kill.sumNatPow2]; rw [sumNat_36M_s900_18 k base f, sumNat_36M_s900_18 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_18 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice4Q2Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice4Q2Kill.evalListXor]
    split <;> exact evalList_36M_s900_18 rest idx _

private theorem sumFin_36M_s900_19 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice4Q3Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice4Q3Kill.sumFin]; rw [sumFin_36M_s900_19 n f g h, h n]

private theorem sumNat_36M_s900_19 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice4Q3Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice4Q3Kill.sumNatPow2]; rw [sumNat_36M_s900_19 k base f, sumNat_36M_s900_19 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_19 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice4Q3Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice4Q3Kill.evalListXor]
    split <;> exact evalList_36M_s900_19 rest idx _

private theorem sumFin_36M_s900_20 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice5Q0Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice5Q0Kill.sumFin]; rw [sumFin_36M_s900_20 n f g h, h n]

private theorem sumNat_36M_s900_20 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice5Q0Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice5Q0Kill.sumNatPow2]; rw [sumNat_36M_s900_20 k base f, sumNat_36M_s900_20 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_20 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice5Q0Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice5Q0Kill.evalListXor]
    split <;> exact evalList_36M_s900_20 rest idx _

private theorem sumFin_36M_s900_21 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice5Q1Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice5Q1Kill.sumFin]; rw [sumFin_36M_s900_21 n f g h, h n]

private theorem sumNat_36M_s900_21 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice5Q1Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice5Q1Kill.sumNatPow2]; rw [sumNat_36M_s900_21 k base f, sumNat_36M_s900_21 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_21 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice5Q1Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice5Q1Kill.evalListXor]
    split <;> exact evalList_36M_s900_21 rest idx _

private theorem sumFin_36M_s900_22 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice5Q2Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice5Q2Kill.sumFin]; rw [sumFin_36M_s900_22 n f g h, h n]

private theorem sumNat_36M_s900_22 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice5Q2Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice5Q2Kill.sumNatPow2]; rw [sumNat_36M_s900_22 k base f, sumNat_36M_s900_22 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_22 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice5Q2Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice5Q2Kill.evalListXor]
    split <;> exact evalList_36M_s900_22 rest idx _

private theorem sumFin_36M_s900_23 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice5Q3Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice5Q3Kill.sumFin]; rw [sumFin_36M_s900_23 n f g h, h n]

private theorem sumNat_36M_s900_23 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice5Q3Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice5Q3Kill.sumNatPow2]; rw [sumNat_36M_s900_23 k base f, sumNat_36M_s900_23 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_23 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice5Q3Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice5Q3Kill.evalListXor]
    split <;> exact evalList_36M_s900_23 rest idx _

private theorem sumFin_36M_s900_24 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice6Q0Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice6Q0Kill.sumFin]; rw [sumFin_36M_s900_24 n f g h, h n]

private theorem sumNat_36M_s900_24 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice6Q0Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice6Q0Kill.sumNatPow2]; rw [sumNat_36M_s900_24 k base f, sumNat_36M_s900_24 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_24 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice6Q0Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice6Q0Kill.evalListXor]
    split <;> exact evalList_36M_s900_24 rest idx _

private theorem sumFin_36M_s900_25 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice6Q1AKill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice6Q1AKill.sumFin]; rw [sumFin_36M_s900_25 n f g h, h n]

private theorem sumNat_36M_s900_25 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice6Q1AKill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice6Q1AKill.sumNatPow2]; rw [sumNat_36M_s900_25 k base f, sumNat_36M_s900_25 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_25 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice6Q1AKill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice6Q1AKill.evalListXor]
    split <;> exact evalList_36M_s900_25 rest idx _

private theorem sumFin_36M_s900_26 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice6Q1BKill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice6Q1BKill.sumFin]; rw [sumFin_36M_s900_26 n f g h, h n]

private theorem sumNat_36M_s900_26 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice6Q1BKill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice6Q1BKill.sumNatPow2]; rw [sumNat_36M_s900_26 k base f, sumNat_36M_s900_26 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_26 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice6Q1BKill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice6Q1BKill.evalListXor]
    split <;> exact evalList_36M_s900_26 rest idx _

private theorem sumFin_36M_s900_27 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice6Q2Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice6Q2Kill.sumFin]; rw [sumFin_36M_s900_27 n f g h, h n]

private theorem sumNat_36M_s900_27 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice6Q2Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice6Q2Kill.sumNatPow2]; rw [sumNat_36M_s900_27 k base f, sumNat_36M_s900_27 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_27 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice6Q2Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice6Q2Kill.evalListXor]
    split <;> exact evalList_36M_s900_27 rest idx _

private theorem sumFin_36M_s900_28 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice6Q3AKill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice6Q3AKill.sumFin]; rw [sumFin_36M_s900_28 n f g h, h n]

private theorem sumNat_36M_s900_28 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice6Q3AKill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice6Q3AKill.sumNatPow2]; rw [sumNat_36M_s900_28 k base f, sumNat_36M_s900_28 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_28 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice6Q3AKill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice6Q3AKill.evalListXor]
    split <;> exact evalList_36M_s900_28 rest idx _

private theorem sumFin_36M_s900_29 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice6Q3BKill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice6Q3BKill.sumFin]; rw [sumFin_36M_s900_29 n f g h, h n]

private theorem sumNat_36M_s900_29 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice6Q3BKill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice6Q3BKill.sumNatPow2]; rw [sumNat_36M_s900_29 k base f, sumNat_36M_s900_29 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_29 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice6Q3BKill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice6Q3BKill.evalListXor]
    split <;> exact evalList_36M_s900_29 rest idx _

private theorem sumFin_36M_s900_30 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice7Q0Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice7Q0Kill.sumFin]; rw [sumFin_36M_s900_30 n f g h, h n]

private theorem sumNat_36M_s900_30 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice7Q0Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice7Q0Kill.sumNatPow2]; rw [sumNat_36M_s900_30 k base f, sumNat_36M_s900_30 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_30 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice7Q0Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice7Q0Kill.evalListXor]
    split <;> exact evalList_36M_s900_30 rest idx _

private theorem sumFin_36M_s900_31 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice7Q1Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice7Q1Kill.sumFin]; rw [sumFin_36M_s900_31 n f g h, h n]

private theorem sumNat_36M_s900_31 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice7Q1Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice7Q1Kill.sumNatPow2]; rw [sumNat_36M_s900_31 k base f, sumNat_36M_s900_31 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_31 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice7Q1Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice7Q1Kill.evalListXor]
    split <;> exact evalList_36M_s900_31 rest idx _

private theorem sumFin_36M_s900_32 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice7Q2Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice7Q2Kill.sumFin]; rw [sumFin_36M_s900_32 n f g h, h n]

private theorem sumNat_36M_s900_32 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice7Q2Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice7Q2Kill.sumNatPow2]; rw [sumNat_36M_s900_32 k base f, sumNat_36M_s900_32 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_32 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice7Q2Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice7Q2Kill.evalListXor]
    split <;> exact evalList_36M_s900_32 rest idx _

private theorem sumFin_36M_s900_33 : ∀ n (f g : Nat → Nat), (∀ j, f j = g j) → APN8X21Orbit0x900Reduction.sumFin n f = APN8X21Orbit0x900Slice7Q3Kill.sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by simp only [APN8X21Orbit0x900Reduction.sumFin, APN8X21Orbit0x900Slice7Q3Kill.sumFin]; rw [sumFin_36M_s900_33 n f g h, h n]

private theorem sumNat_36M_s900_33 : ∀ k base f, APN8X21Orbit0x900Reduction.sumNatPow2 k base f = APN8X21Orbit0x900Slice7Q3Kill.sumNatPow2 k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by simp only [APN8X21Orbit0x900Reduction.sumNatPow2, APN8X21Orbit0x900Slice7Q3Kill.sumNatPow2]; rw [sumNat_36M_s900_33 k base f, sumNat_36M_s900_33 k (base + (1 <<< k)) f]

private theorem evalList_36M_s900_33 : ∀ l idx acc, APN8X21Orbit0x900Reduction.evalListXor l idx acc = APN8X21Orbit0x900Slice7Q3Kill.evalListXor l idx acc
  | [], _, _ => rfl
  | b :: rest, idx, acc => by
    simp only [APN8X21Orbit0x900Reduction.evalListXor, APN8X21Orbit0x900Slice7Q3Kill.evalListXor]
    split <;> exact evalList_36M_s900_33 rest idx _
private theorem sumFin_34B_34A : ∀ n f, APN8X21Rk2Kill.sumFin n f = APN8X21Herm15DHyperplaneLaw21Planes.sumFin n f
  | 0, _ => rfl
  | n + 1, f => by simp only [APN8X21Rk2Kill.sumFin, APN8X21Herm15DHyperplaneLaw21Planes.sumFin]; rw [sumFin_34B_34A n f]

/-! ## Section 3: Discharging `#34B` and `#34C` Interfaces from `#34A` and `#34B` -/

private theorem hLaw21_proof : APN8X21LGWPhiAndGL44.Herm15DHyperplaneLaw21 := by
  intro c c3 c9 a h3 h9 ha htr hc hanz htr4a
  have h := APN8X21Herm15DHyperplaneLaw21Planes.x21_15d_wt85_and_wtH_21planes_exact_all_32768
    c c3 c9 a h3 h9 ha htr hc hanz htr4a
  have hw85 : APN8X21LGWPhiAndGL44.wt85_c3c9 c c3 c9 = APN8X21Herm15DHyperplaneLaw21Planes.wt85_c3c9 c c3 c9 :=
    sumFin_34C_34A 85 _
  have hwH : APN8X21LGWPhiAndGL44.wtH_c3c9 c c3 c9 a = APN8X21Herm15DHyperplaneLaw21Planes.wtH_c3c9 c c3 c9 a :=
    sumFin_34C_34A 85 _
  rw [hw85, hwH]
  exact h

private theorem hLaw21_34B_proof : APN8X21Rk2Kill.Herm15DHyperplaneLaw21 := by
  intro c c3 c9 a h3 h9 ha htr hc hanz htr4a
  have h := APN8X21Herm15DHyperplaneLaw21Planes.x21_15d_wt85_and_wtH_21planes_exact_all_32768
    c c3 c9 a h3 h9 ha htr hc hanz htr4a
  have hw85 : APN8X21Rk2Kill.wt85_c3c9 c c3 c9 = APN8X21Herm15DHyperplaneLaw21Planes.wt85_c3c9 c c3 c9 :=
    sumFin_34B_34A 85 _
  have hwH : APN8X21Rk2Kill.wtH_c3c9 c c3 c9 a = APN8X21Herm15DHyperplaneLaw21Planes.wtH_c3c9 c c3 c9 a :=
    sumFin_34B_34A 85 _
  rw [hw85, hwH]
  exact h

private theorem hG4096_proof : APN8X21LGWPhiAndGL44.G4096TrichotomyAndRk2Kill := by
  constructor
  · intro a3 a4 h3 h4 hne
    have ht := APN8X21Rk2Kill.x21_G4096_rank_and_c85_trichotomy a3 a4 h3 h4
    exact ht.2.2 hne
  · intro a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7 hgnz hc85 hzf
    have h := APN8X21Rk2Kill.x21_rk2_zlam_le_30_all_1071_times_pow48
      hLaw21_34B_proof a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7 hgnz hc85 hzf
    have hz : APN8X21LGWPhiAndGL44.zlamCount a0 a1 a2 a3 a4 a5 a6 a7 =
              APN8X21Rk2Kill.zlamCount a0 a1 a2 a3 a4 a5 a6 a7 :=
      sumFin_34C_34B 85 _
    rw [hz]; exact h

/-! ## Section 4: Proofs of All 9 Flagship Challenge Theorems -/

private theorem tr4_frob_tbl :
    APN8X21LGWPhiAndGL44.allPow2 8 0 (fun x =>
      (APN8X21LGWPhiAndGL44.tr4 (APN8X21LGWPhiAndGL44.powFast x 4) == APN8X21LGWPhiAndGL44.tr4 x) &&
      (APN8X21LGWPhiAndGL44.tr4 (APN8X21LGWPhiAndGL44.powFast x 16) == APN8X21LGWPhiAndGL44.tr4 x) &&
      (APN8X21LGWPhiAndGL44.tr4 (APN8X21LGWPhiAndGL44.powFast x 64) == APN8X21LGWPhiAndGL44.tr4 x) &&
      (!(APN8X21LGWPhiAndGL44.isF16 x) || (APN8X21LGWPhiAndGL44.tr4 x == 0))) = true := by
  decide

private theorem tr4_pow4 (x : Nat) (hx : x < 256) :
    APN8X21LGWPhiAndGL44.tr4 (APN8X21LGWPhiAndGL44.powFast x 4) = APN8X21LGWPhiAndGL44.tr4 x := by
  have h := APN8X21LGWPhiAndGL44.all256_spec _ tr4_frob_tbl x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1

private theorem tr4_pow16 (x : Nat) (hx : x < 256) :
    APN8X21LGWPhiAndGL44.tr4 (APN8X21LGWPhiAndGL44.powFast x 16) = APN8X21LGWPhiAndGL44.tr4 x := by
  have h := APN8X21LGWPhiAndGL44.all256_spec _ tr4_frob_tbl x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.2

private theorem tr4_pow64 (x : Nat) (hx : x < 256) :
    APN8X21LGWPhiAndGL44.tr4 (APN8X21LGWPhiAndGL44.powFast x 64) = APN8X21LGWPhiAndGL44.tr4 x := by
  have h := APN8X21LGWPhiAndGL44.all256_spec _ tr4_frob_tbl x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2

private theorem tr4_f16_zero (x : Nat) (hx : APN8X21LGWPhiAndGL44.isF16 x = true) :
    APN8X21LGWPhiAndGL44.tr4 x = 0 := by
  have h := APN8X21LGWPhiAndGL44.all256_spec _ tr4_frob_tbl x (APN8X21LGWPhiAndGL44.isF16_lt256 hx)
  simp only [Bool.and_eq_true, hx, Bool.not_true, Bool.false_or, beq_iff_eq] at h; exact h.2

private theorem tr4_xor_34C (x y : Nat) (hx : x < 256) (hy : y < 256) :
    APN8X21LGWPhiAndGL44.tr4 (x ^^^ y) = APN8X21LGWPhiAndGL44.tr4 x ^^^ APN8X21LGWPhiAndGL44.tr4 y := by
  have h4 : ∀ a b, a < 256 → b < 256 →
      APN8X21LGWPhiAndGL44.powFast (a ^^^ b) 4 =
      APN8X21LGWPhiAndGL44.powFast a 4 ^^^ APN8X21LGWPhiAndGL44.powFast b 4 := by
    intro a b ha hb
    have h2 : APN8X21LGWPhiAndGL44.powFast (a ^^^ b) 2 =
        APN8X21LGWPhiAndGL44.powFast a 2 ^^^ APN8X21LGWPhiAndGL44.powFast b 2 :=
      APN8X21LGWPhiAndGL44.powFast_sq_xor a b ha hb
    have hm : ∀ z, z < 256 → APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.powFast z 2) 2 =
        APN8X21LGWPhiAndGL44.powFast z 4 := fun z hz => APN8X21LGWPhiAndGL44.powFast_mul z 2 2 hz
    rw [← hm (a ^^^ b) (APN8X21LGWPhiAndGL44.xor_lt256 ha hb), h2,
        APN8X21LGWPhiAndGL44.powFast_sq_xor _ _ (APN8X21LGWPhiAndGL44.powFast_lt256 _ _) (APN8X21LGWPhiAndGL44.powFast_lt256 _ _),
        hm a ha, hm b hb]
  have h16 : ∀ a b, a < 256 → b < 256 →
      APN8X21LGWPhiAndGL44.powFast (a ^^^ b) 16 =
      APN8X21LGWPhiAndGL44.powFast a 16 ^^^ APN8X21LGWPhiAndGL44.powFast b 16 := by
    intro a b ha hb
    have hm : ∀ z, z < 256 → APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.powFast z 4) 4 =
        APN8X21LGWPhiAndGL44.powFast z 16 := fun z hz => APN8X21LGWPhiAndGL44.powFast_mul z 4 4 hz
    rw [← hm (a ^^^ b) (APN8X21LGWPhiAndGL44.xor_lt256 ha hb), h4 a b ha hb,
        h4 _ _ (APN8X21LGWPhiAndGL44.powFast_lt256 _ _) (APN8X21LGWPhiAndGL44.powFast_lt256 _ _),
        hm a ha, hm b hb]
  have h64 : APN8X21LGWPhiAndGL44.powFast (x ^^^ y) 64 =
      APN8X21LGWPhiAndGL44.powFast x 64 ^^^ APN8X21LGWPhiAndGL44.powFast y 64 := by
    have hm : ∀ z, z < 256 → APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.powFast z 16) 4 =
        APN8X21LGWPhiAndGL44.powFast z 64 := fun z hz => APN8X21LGWPhiAndGL44.powFast_mul z 16 4 hz
    rw [← hm (x ^^^ y) (APN8X21LGWPhiAndGL44.xor_lt256 hx hy), h16 x y hx hy,
        h4 _ _ (APN8X21LGWPhiAndGL44.powFast_lt256 _ _) (APN8X21LGWPhiAndGL44.powFast_lt256 _ _),
        hm x hx, hm y hy]
  unfold APN8X21LGWPhiAndGL44.tr4
  rw [h4 x y hx hy, h16 x y hx hy, h64]
  ac_rfl

private theorem mu85_pow_eq_tbl :
    APN8X21LGWPhiAndGL44.allPow2 7 0 (fun j =>
      (j >= 85) || (
        let u := APN8X21LGWPhiAndGL44.mu85 j
        let u64 := APN8X21LGWPhiAndGL44.powFast u 64
        (APN8X21LGWPhiAndGL44.mulFast u64 (APN8X21LGWPhiAndGL44.powFast u 33) == APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.mulFast u64 (APN8X21LGWPhiAndGL44.powFast u 24)) 4) &&
        (APN8X21LGWPhiAndGL44.mulFast u64 (APN8X21LGWPhiAndGL44.powFast u 36) == APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.mulFast u64 (APN8X21LGWPhiAndGL44.powFast u 6)) 16) &&
        (APN8X21LGWPhiAndGL44.mulFast u64 (APN8X21LGWPhiAndGL44.powFast u 129) == APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.mulFast u64 (APN8X21LGWPhiAndGL44.powFast u 48)) 4) &&
        (APN8X21LGWPhiAndGL44.mulFast u64 (APN8X21LGWPhiAndGL44.powFast u 66) == APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.mulFast u64 (APN8X21LGWPhiAndGL44.powFast u 96)) 4) &&
        (APN8X21LGWPhiAndGL44.isF16 (APN8X21LGWPhiAndGL44.mulFast u64 (APN8X21LGWPhiAndGL44.powFast u 72))) &&
        (APN8X21LGWPhiAndGL44.mulFast u64 (APN8X21LGWPhiAndGL44.powFast u 18) == APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.mulFast u64 (APN8X21LGWPhiAndGL44.powFast u 9)) 64) &&
        (APN8X21LGWPhiAndGL44.mulFast u64 (APN8X21LGWPhiAndGL44.powFast u 132) == APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.mulFast u64 (APN8X21LGWPhiAndGL44.powFast u 12)) 16) &&
        (APN8X21LGWPhiAndGL44.mulFast u64 (APN8X21LGWPhiAndGL44.powFast u 144) == APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.mulFast u64 (APN8X21LGWPhiAndGL44.powFast u 3)) 64))) = true := by
  decide

private theorem isF16_mul (a b : Nat) (ha : APN8X21LGWPhiAndGL44.isF16 a = true) (hb : APN8X21LGWPhiAndGL44.isF16 b = true) :
    APN8X21LGWPhiAndGL44.isF16 (APN8X21LGWPhiAndGL44.mulFast a b) = true := by
  have halt := APN8X21LGWPhiAndGL44.isF16_lt256 ha
  have hblt := APN8X21LGWPhiAndGL44.isF16_lt256 hb
  have ha16 := APN8X21LGWPhiAndGL44.isF16_pow16 ha
  have hb16 := APN8X21LGWPhiAndGL44.isF16_pow16 hb
  unfold APN8X21LGWPhiAndGL44.isF16
  rw [APN8X21LGWPhiAndGL44.powFast_mul_distrib a b 16 halt hblt, ha16, hb16]
  simp [APN8X21LGWPhiAndGL44.mulFast_lt256]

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
      tr4 (gfMul (gfPow (mu85 k) 64) (Q60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k))) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n192 n128 n64 htot hm4; omega
  · intro aM1 a0 aP1 zM2 z0 zP2 zAnd cOut N12_PH nM2_PH z0_PH nP2_PH hTot h1 h2 h3 hB
    have h := APN8X21QSErasure.x21_qs_erasure_master_reduction_all_2_288
      aM1 a0 aP1 zM2 z0 zP2 zAnd cOut N12_PH nM2_PH z0_PH nP2_PH hTot h1 h2 h3 hB
    exact ⟨h.2.1, h.2.2.1⟩
  · intro a0 a1 a2 a3 a4 a5 a6 a7 k hv hk
    rcases hv with ⟨h0, h1, h2, h3, h4f, h5, h6, h7⟩
    rw [isF16_eq_34C] at h4f
    have h4 := APN8X21LGWPhiAndGL44.isF16_lt256 h4f
    rw [mu85_eq_34C k,
        gfPow_eq_34C _ (APN8X21LGWPhiAndGL44.mu85_lt256 k) 64,
        Q60_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 _ h0 h1 h2 h3 h4 h5 h6 h7 (APN8X21LGWPhiAndGL44.mu85_lt256 k),
        gfMul_eq_34C _ _ (APN8X21LGWPhiAndGL44.powFast_lt256 _ _) (APN8X21LGWPhiAndGL44.Q60_lt256 _ _ _ _ _ _ _ _ _),
        tr4_eq_34C _ (APN8X21LGWPhiAndGL44.mulFast_lt256 _ _)]
    have hm := APN8X21LGWPhiAndGL44.allPow2_spec 7 0 _ mu85_pow_eq_tbl k (Nat.zero_le _) (by omega)
    have hklt : decide (k ≥ 85) = false := decide_eq_false (by omega)
    simp only [hklt, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hm
    have hpair_eq : ∀ (a u64 ue1 ue2 p : Nat), a < 256 → u64 < 256 → ue1 < 256 → ue2 < 256 →
        (p = 4 ∨ p = 16 ∨ p = 64) →
        APN8X21LGWPhiAndGL44.mulFast u64 ue2 = APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.mulFast u64 ue1) p →
        APN8X21LGWPhiAndGL44.tr4 (APN8X21LGWPhiAndGL44.mulFast u64 (APN8X21LGWPhiAndGL44.mulFast (APN8X21LGWPhiAndGL44.powFast a p) ue2)) =
        APN8X21LGWPhiAndGL44.tr4 (APN8X21LGWPhiAndGL44.mulFast u64 (APN8X21LGWPhiAndGL44.mulFast a ue1)) := by
      intro a u64 ue1 ue2 p ha hu64 hue1 hue2 hp heq
      have hL : APN8X21LGWPhiAndGL44.mulFast u64 (APN8X21LGWPhiAndGL44.mulFast a ue1) =
                APN8X21LGWPhiAndGL44.mulFast a (APN8X21LGWPhiAndGL44.mulFast u64 ue1) := by
        rw [← APN8X21LGWPhiAndGL44.mulFast_assoc u64 a ue1 hu64 ha hue1,
            APN8X21LGWPhiAndGL44.mulFast_comm u64 a,
            APN8X21LGWPhiAndGL44.mulFast_assoc a u64 ue1 ha hu64 hue1]
      have hR : APN8X21LGWPhiAndGL44.mulFast u64 (APN8X21LGWPhiAndGL44.mulFast (APN8X21LGWPhiAndGL44.powFast a p) ue2) =
                APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.mulFast a (APN8X21LGWPhiAndGL44.mulFast u64 ue1)) p := by
        rw [← APN8X21LGWPhiAndGL44.mulFast_assoc u64 (APN8X21LGWPhiAndGL44.powFast a p) ue2 hu64 (APN8X21LGWPhiAndGL44.powFast_lt256 _ _) hue2,
            APN8X21LGWPhiAndGL44.mulFast_comm u64 (APN8X21LGWPhiAndGL44.powFast a p),
            APN8X21LGWPhiAndGL44.mulFast_assoc (APN8X21LGWPhiAndGL44.powFast a p) u64 ue2 (APN8X21LGWPhiAndGL44.powFast_lt256 _ _) hu64 hue2,
            heq, ← APN8X21LGWPhiAndGL44.powFast_mul_distrib a (APN8X21LGWPhiAndGL44.mulFast u64 ue1) p ha (APN8X21LGWPhiAndGL44.mulFast_lt256 _ _)]
      rw [hL, hR]
      rcases hp with rfl | rfl | rfl
      · exact tr4_pow4 _ (APN8X21LGWPhiAndGL44.mulFast_lt256 _ _)
      · exact tr4_pow16 _ (APN8X21LGWPhiAndGL44.mulFast_lt256 _ _)
      · exact tr4_pow64 _ (APN8X21LGWPhiAndGL44.mulFast_lt256 _ _)
    have hblk4 : APN8X21LGWPhiAndGL44.tr4 (APN8X21LGWPhiAndGL44.mulFast (APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.mu85 k) 64)
        (APN8X21LGWPhiAndGL44.mulFast a4 (APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.mu85 k) 72))) = 0 := by
      have hcomm : APN8X21LGWPhiAndGL44.mulFast (APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.mu85 k) 64)
            (APN8X21LGWPhiAndGL44.mulFast a4 (APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.mu85 k) 72)) =
            APN8X21LGWPhiAndGL44.mulFast a4 (APN8X21LGWPhiAndGL44.mulFast (APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.mu85 k) 64)
              (APN8X21LGWPhiAndGL44.powFast (APN8X21LGWPhiAndGL44.mu85 k) 72)) := by
        rw [← APN8X21LGWPhiAndGL44.mulFast_assoc _ _ _ (APN8X21LGWPhiAndGL44.powFast_lt256 _ _) h4 (APN8X21LGWPhiAndGL44.powFast_lt256 _ _),
            APN8X21LGWPhiAndGL44.mulFast_comm _ a4,
            APN8X21LGWPhiAndGL44.mulFast_assoc _ _ _ h4 (APN8X21LGWPhiAndGL44.powFast_lt256 _ _) (APN8X21LGWPhiAndGL44.powFast_lt256 _ _)]
      rw [hcomm]
      exact tr4_f16_zero _ (isF16_mul _ _ h4f hm.1.1.1.2)
    unfold APN8X21LGWPhiAndGL44.Q60
    have hlt_b : ∀ x y, x < 256 → y < 256 → x ^^^ y < 256 := fun _ _ hx hy => APN8X21LGWPhiAndGL44.xor_lt256 hx hy
    have hlt_m := APN8X21LGWPhiAndGL44.mulFast_lt256
    have hlt_p := APN8X21LGWPhiAndGL44.powFast_lt256
    repeat (rw [APN8X21LGWPhiAndGL44.mulFast_xor_right _ _ _ (hlt_p _ _) (by repeat first | apply hlt_b | apply hlt_m) (by repeat first | apply hlt_b | apply hlt_m)])
    repeat (rw [tr4_xor_34C _ _ (by repeat first | apply hlt_b | apply hlt_m) (by repeat first | apply hlt_b | apply hlt_m)])
    rw [hpair_eq a0 _ _ _ 4 h0 (hlt_p _ _) (hlt_p _ _) (hlt_p _ _) (Or.inl rfl) hm.1.1.1.1.1.1.1,
        hpair_eq a1 _ _ _ 16 h1 (hlt_p _ _) (hlt_p _ _) (hlt_p _ _) (Or.inr (Or.inl rfl)) hm.1.1.1.1.1.1.2,
        hpair_eq a2 _ _ _ 4 h2 (hlt_p _ _) (hlt_p _ _) (hlt_p _ _) (Or.inl rfl) hm.1.1.1.1.1.2,
        hpair_eq a3 _ _ _ 4 h3 (hlt_p _ _) (hlt_p _ _) (hlt_p _ _) (Or.inl rfl) hm.1.1.1.1.2,
        hblk4,
        hpair_eq a5 _ _ _ 64 h5 (hlt_p _ _) (hlt_p _ _) (hlt_p _ _) (Or.inr (Or.inr rfl)) hm.1.1.2,
        hpair_eq a6 _ _ _ 16 h6 (hlt_p _ _) (hlt_p _ _) (hlt_p _ _) (Or.inr (Or.inl rfl)) hm.1.2,
        hpair_eq a7 _ _ _ 64 h7 (hlt_p _ _) (hlt_p _ _) (hlt_p _ _) (Or.inr (Or.inr rfl)) hm.2]
    have hxx : ∀ x y : Nat, (x ^^^ y) ^^^ y = x := fun x y => by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    simp only [Nat.xor_self, Nat.zero_xor, Nat.xor_zero, hxx]

theorem eeven_deg6_zE_le_139 (n5 n2 n1 : Nat)
    (h_tot17 : n5 + n2 + n1 ≤ 17) (h_n5 : n5 ≤ 1) (h_n2 : n2 ≤ 6) :
    5 * n5 + 2 * n2 + n1 ≤ 27 ∧
    85 + 2 * (5 * n5 + 2 * n2 + n1) ≤ 139 :=
  APN8X21Full60DKill.x21_eeven_owl_deg6_global_and_10coset_bounds n5 n2 n1 h_tot17 h_n5 h_n2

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
      cntN12 a0 a1 a2 0 0 a5 a6 a7 ≥ 170 → False) := by
  refine ⟨?_, ?_, ?_⟩
  · exact APN8X21GZeroKill.x21_60d_score_bit3_exact_identity
  · intro a0 a1 a2 a3 a4 a5 a6 a7 ⟨h0, h1, h2, h3, h4f, h5, h6, h7⟩
    rw [isF16_eq_34C] at h4f
    have h4 := APN8X21LGWPhiAndGL44.isF16_lt256 h4f
    rw [c85G_eq_34C a3 a4 h3 h4]
    have hx := APN8X21GZeroKill.x21_60d_c85_exact_formula_all_2_60 a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4f h5 h6 h7
    refine Eq.trans ?_ hx
    apply xorFin256_eq_33; intro b hb
    by_cases hbz : b = 0
    · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
    · have hw : wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b = APN8X21GZeroKill.wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b := by
        rw [wt85_PH_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 b h0 h1 h2 h3 h4 h5 h6 h7 hb]
        exact sumFin_34C_33 85 _
      have hb3 : b3_PH a0 a1 a2 a3 a4 a5 a6 a7 b = APN8X21GZeroKill.b3_PH a0 a1 a2 a3 a4 a5 a6 a7 b := by
        unfold b3_PH APN8X21GZeroKill.b3_PH; rw [hw]
      have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hb3, gfPow_eq_34C b hb 170]; rfl
  · intro a0 a1 a2 a5 a6 a7 h0 h1 h2 h5 h6 h7 hzf hN12
    have hzf' : ∀ j, j < 85 → APN8X21GZeroKill.PH60 a0 a1 a2 0 0 a5 a6 a7 (APN8X21GZeroKill.mu85 j) ≠ 0 := by
      intro j hj
      have h := hzf j hj
      rw [mu85_eq_34C j, PH60_eq_34C a0 a1 a2 0 0 a5 a6 a7 _ h0 h1 h2 (by omega) (by omega) h5 h6 h7 (APN8X21LGWPhiAndGL44.mu85_lt256 j)] at h
      exact h
    have hN12' : 170 ≤ APN8X21GZeroKill.sumNatPow2 8 0 (fun b => if b == 0 then 0 else if APN8X21GZeroKill.wt85_PH a0 a1 a2 0 0 a5 a6 a7 b == 48 then 1 else 0) := by
      rw [cntN12_eq_34C a0 a1 a2 0 0 a5 a6 a7 h0 h1 h2 (by omega) (by omega) h5 h6 h7] at hN12
      unfold APN8X21LGWPhiAndGL44.cntN12 at hN12
      have hcongr : APN8X21LGWPhiAndGL44.sumNatPow2 8 0 (fun b => if b == 0 then 0 else if APN8X21LGWPhiAndGL44.wt85_PH a0 a1 a2 0 0 a5 a6 a7 b == 48 then 1 else 0) =
                    APN8X21GZeroKill.sumNatPow2 8 0 (fun b => if b == 0 then 0 else if APN8X21GZeroKill.wt85_PH a0 a1 a2 0 0 a5 a6 a7 b == 48 then 1 else 0) := by
        rw [sumNat_34C_33]
        have hstep : ∀ b, (if b == 0 then 0 else if APN8X21LGWPhiAndGL44.wt85_PH a0 a1 a2 0 0 a5 a6 a7 b == 48 then 1 else 0) =
                          (if b == 0 then 0 else if APN8X21GZeroKill.wt85_PH a0 a1 a2 0 0 a5 a6 a7 b == 48 then 1 else 0) := by
          intro b; by_cases hbz : b = 0
          · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
          · have hw : APN8X21LGWPhiAndGL44.wt85_PH a0 a1 a2 0 0 a5 a6 a7 b = APN8X21GZeroKill.wt85_PH a0 a1 a2 0 0 a5 a6 a7 b := sumFin_34C_33 85 _
            have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
        have hfg : (fun b => if b == 0 then 0 else if APN8X21LGWPhiAndGL44.wt85_PH a0 a1 a2 0 0 a5 a6 a7 b == 48 then 1 else 0) =
                   (fun b => if b == 0 then 0 else if APN8X21GZeroKill.wt85_PH a0 a1 a2 0 0 a5 a6 a7 b == 48 then 1 else 0) := funext hstep
        rw [hfg]
      rw [← hcongr]; exact hN12
    exact APN8X21GZeroKill.x21_G_zero_all_2_208_unconditional_kill
      a0 a1 a2 a5 a6 a7 h0 h1 h2 h5 h6 h7 hzf' 170 0 0 85 (by omega) hN12' (by omega)

theorem herm_15d_21planes_weight_law (c c3 c9 a : Nat)
    (h3 : c3 < 256) (h9 : c9 < 256) (ha : a < 256)
    (htr : tr2 (c3 ^^^ c9) = false) (hc : c = 1 ∨ c = OMEGA ∨ c = OMEGA2)
    (hanz : a ≠ 0) (htr4a : tr4 a = 0) :
    (zlamRes c3 c9 = c → wt85_c3c9 c c3 c9 = 24 ∨ wt85_c3c9 c c3 c9 = 40 ∨ wt85_c3c9 c c3 c9 = 56) ∧
    (zlamRes c3 c9 ≠ c → wt85_c3c9 c c3 c9 = 32 ∨ wt85_c3c9 c c3 c9 = 40 ∨ wt85_c3c9 c c3 c9 = 48) ∧
    hplaneOk (zlamRes c3 c9 == c) (wt85_c3c9 c c3 c9) (wtH_c3c9 c c3 c9 a) = true := by
  have hclt : c < 256 := by unfold OMEGA OMEGA2 at hc; rcases hc with rfl | rfl | rfl <;> omega
  have htr' : APN8X21LGWPhiAndGL44.tr2 (c3 ^^^ c9) = false := by
    rw [← tr2_eq_34C _ (APN8X21LGWPhiAndGL44.xor_lt256 h3 h9)]; exact htr
  have htr4' : APN8X21LGWPhiAndGL44.tr4 a = 0 := by rw [← tr4_eq_34C a ha]; exact htr4a
  have hw85 : wt85_c3c9 c c3 c9 = APN8X21LGWPhiAndGL44.wt85_c3c9 c c3 c9 := by
    unfold wt85_c3c9 APN8X21LGWPhiAndGL44.wt85_c3c9
    apply sumFin_eq_34C; intro j _; dsimp only
    rw [mu85_eq_34C j,
        gfPow_eq_34C _ (APN8X21LGWPhiAndGL44.mu85_lt256 j) 21,
        gfPow_eq_34C _ (APN8X21LGWPhiAndGL44.mu85_lt256 j) 3,
        gfPow_eq_34C _ (APN8X21LGWPhiAndGL44.mu85_lt256 j) 9,
        gfMul_eq_34C c _ hclt (APN8X21LGWPhiAndGL44.powFast_lt256 _ _),
        gfMul_eq_34C c3 _ h3 (APN8X21LGWPhiAndGL44.powFast_lt256 _ _),
        gfMul_eq_34C c9 _ h9 (APN8X21LGWPhiAndGL44.powFast_lt256 _ _),
        tr2_eq_34C _ (APN8X21LGWPhiAndGL44.xor_lt256 (APN8X21LGWPhiAndGL44.xor_lt256 (APN8X21LGWPhiAndGL44.mulFast_lt256 _ _) (APN8X21LGWPhiAndGL44.mulFast_lt256 _ _)) (APN8X21LGWPhiAndGL44.mulFast_lt256 _ _))]
  have hwH : wtH_c3c9 c c3 c9 a = APN8X21LGWPhiAndGL44.wtH_c3c9 c c3 c9 a := by
    unfold wtH_c3c9 APN8X21LGWPhiAndGL44.wtH_c3c9
    apply sumFin_eq_34C; intro j _; dsimp only
    rw [mu85_eq_34C j,
        gfMul_eq_34C a _ ha (APN8X21LGWPhiAndGL44.mu85_lt256 j),
        isTr4Zero_eq_34C _ (APN8X21LGWPhiAndGL44.mulFast_lt256 _ _),
        gfPow_eq_34C _ (APN8X21LGWPhiAndGL44.mu85_lt256 j) 21,
        gfPow_eq_34C _ (APN8X21LGWPhiAndGL44.mu85_lt256 j) 3,
        gfPow_eq_34C _ (APN8X21LGWPhiAndGL44.mu85_lt256 j) 9,
        gfMul_eq_34C c _ hclt (APN8X21LGWPhiAndGL44.powFast_lt256 _ _),
        gfMul_eq_34C c3 _ h3 (APN8X21LGWPhiAndGL44.powFast_lt256 _ _),
        gfMul_eq_34C c9 _ h9 (APN8X21LGWPhiAndGL44.powFast_lt256 _ _),
        tr2_eq_34C _ (APN8X21LGWPhiAndGL44.xor_lt256 (APN8X21LGWPhiAndGL44.xor_lt256 (APN8X21LGWPhiAndGL44.mulFast_lt256 _ _) (APN8X21LGWPhiAndGL44.mulFast_lt256 _ _)) (APN8X21LGWPhiAndGL44.mulFast_lt256 _ _))]
  rw [zlamRes_eq_34C c3 c9 h3 h9, hw85, hwH]
  exact hLaw21_proof c c3 c9 a h3 h9 ha htr' hc hanz htr4'

theorem g4096_trichotomy_and_rk2_exclusion :
    (∀ a3 a4 : Nat, a3 < 256 → isF16 a4 = true → c85G a3 a4 ≠ 1 →
      (c85G a3 a4 = 0 ∨ c85G a3 a4 = OMEGA ∨ c85G a3 a4 = OMEGA2) ∧
      (∀ k, k < 85 → LG a3 a4 (mu85 k) ≠ 0) ∧
      (∀ b, 1 ≤ b → b < 256 → LGStar a3 a4 b ≠ 0)) ∧
    (∀ a0 a1 a2 a3 a4 a5 a6 a7 : Nat,
      Valid60 a0 a1 a2 a3 a4 a5 a6 a7 →
      ¬(a3 = 0 ∧ a4 = 0) → c85G a3 a4 = 1 →
      (∀ k, k < 85 → PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k) ≠ 0) →
      zlamCount a0 a1 a2 a3 a4 a5 a6 a7 ≤ 30) := by
  constructor
  · intro a3 a4 h3 h4f hne
    rw [isF16_eq_34C] at h4f
    have h4 := APN8X21LGWPhiAndGL44.isF16_lt256 h4f
    rw [c85G_eq_34C a3 a4 h3 h4] at hne ⊢
    have h := hG4096_proof.1 a3 a4 h3 h4f hne
    refine ⟨h.1, ?_, ?_⟩
    · intro k hk
      rw [mu85_eq_34C k, LG_eq_34C a3 a4 _ h3 h4 (APN8X21LGWPhiAndGL44.mu85_lt256 k)]
      exact h.2.1 k hk
    · intro b hb1 hb2
      rw [LGStar_eq_34C a3 a4 b h3 h4 hb2]
      exact h.2.2 b hb1 hb2
  · intro a0 a1 a2 a3 a4 a5 a6 a7 ⟨h0, h1, h2, h3, h4f, h5, h6, h7⟩ hgnz hc85 hzf
    rw [isF16_eq_34C] at h4f
    have h4 := APN8X21LGWPhiAndGL44.isF16_lt256 h4f
    rw [c85G_eq_34C a3 a4 h3 h4] at hc85
    rw [zlamCount_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7]
    apply hG4096_proof.2 a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4f h5 h6 h7 hgnz hc85
    intro k hk
    have h := hzf k hk
    rw [mu85_eq_34C k, PH60_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 _ h0 h1 h2 h3 h4 h5 h6 h7 (APN8X21LGWPhiAndGL44.mu85_lt256 k)] at h
    exact h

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
      cntN40nz b0 b1 b2 b3 b4 b5 b6 b7 ≤ 42 := by
  rcases hv with ⟨h0, h1, h2, h3, h4f, h5, h6, h7⟩
  rw [isF16_eq_34C] at h4f
  have h4 := APN8X21LGWPhiAndGL44.isF16_lt256 h4f
  let c : APN8X21LGWPhiAndGL44.Coeff60 := ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  have hcv : c.valid := ⟨h0, h1, h2, h3, h4f, h5, h6, h7⟩
  have hzf' : ∀ k, k < 85 → c.ph (APN8X21LGWPhiAndGL44.mu85 k) ≠ 0 := by
    intro k hk; have h := hzf k hk
    rw [mu85_eq_34C k, PH60_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 _ h0 h1 h2 h3 h4 h5 h6 h7 (APN8X21LGWPhiAndGL44.mu85_lt256 k)] at h
    exact h
  have hsc' : c.score ≥ 170 := by
    rw [scorePH_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7] at hScore; exact hScore
  have hdu' : N192 ≤ N64 + c.zlam + zE := by
    rw [zlamCount_eq_34C a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7] at hDiffUB; exact hDiffUB
  rcases APN8X21LGWPhiAndGL44.x21_boss2_final_two_G_reduction
      hLaw21_proof hG4096_proof c hcv hgnz hzf' hsc' N64 N192 zE hDiffLB hdu' hOWL with
    ⟨c', hc'v, hsame, horb, hzl, hwb, hm0, hn40⟩
  rcases hc'v with ⟨b0, b1, b2, b3, b4f, b5, b6, b7⟩
  have b4lt := APN8X21LGWPhiAndGL44.isF16_lt256 b4f
  have hzf2 : ∀ k, k < 85 → c'.ph (APN8X21LGWPhiAndGL44.mu85 k) ≠ 0 := hsame.1.mp hzf'
  refine ⟨c'.a0, c'.a1, c'.a2, c'.a3, c'.a4, c'.a5, c'.a6, c'.a7, ?_, horb, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨b0, b1, b2, b3, by rw [isF16_eq_34C]; exact b4f, b5, b6, b7⟩
  · intro k hk
    rw [mu85_eq_34C k, PH60_eq_34C _ _ _ _ _ _ _ _ _ b0 b1 b2 b3 b4lt b5 b6 b7 (APN8X21LGWPhiAndGL44.mu85_lt256 k)]
    exact hzf2 k hk
  · rw [zlamCount_eq_34C _ _ _ _ _ _ _ _ b0 b1 b2 b3 b4lt b5 b6 b7]; exact hzl
  · rw [cntWtB3_eq_34C _ _ _ _ _ _ _ _ b0 b1 b2 b3 b4lt b5 b6 b7]; exact hwb
  · rw [cntM0_eq_34C _ _ _ _ _ _ _ _ b0 b1 b2 b3 b4lt b5 b6 b7]; exact hm0
  · rw [cntN40nz_eq_34C _ _ _ _ _ _ _ _ b0 b1 b2 b3 b4lt b5 b6 b7]; exact hn40


private theorem kill_100_slice_0
    (hS : APN8X21Orbit0x100Reduction.SliceHit100 APN8X21Orbit0x100Reduction.evalSliceQ_0) : False := by
  rcases hS with ⟨idx, c_sc, α, hidx, hc, hα, hm0, hnz⟩
  have hev : APN8X21Orbit0x100Reduction.evalSliceQ_0 idx = APN8X21Orbit0x100Slice0Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x100Reduction.evalSliceQ_0 APN8X21Orbit0x100Slice0Kill.evalSliceQ
    dsimp only
    rw [evalList_35M_s100_0, evalList_35M_s100_0]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x100Reduction.M0_q40_100 q = APN8X21Orbit0x100Slice0Kill.M0_q40_100 q := by
    intro q
    unfold APN8X21Orbit0x100Reduction.M0_q40_100 APN8X21Orbit0x100Slice0Kill.M0_q40_100
    rw [sumNat_35M_s100_0]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x100Reduction.wtH_q40_100 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x100Slice0Kill.wtH_q40_100 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x100Reduction.wtH_q40_100 q b = APN8X21Orbit0x100Slice0Kill.wtH_q40_100 q b := by
          unfold APN8X21Orbit0x100Reduction.wtH_q40_100 APN8X21Orbit0x100Slice0Kill.wtH_q40_100
          apply sumFin_35M_s100_0; intro j
          have h1 : APN8X21Orbit0x100Reduction.isTr4Zero = APN8X21Orbit0x100Slice0Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x100Reduction.tr2 = APN8X21Orbit0x100Slice0Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x100Slice0Kill.M0_q40_100 (APN8X21Orbit0x100Slice0Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  rcases APN8X21Orbit0x100Slice0Kill.x21_orbit_0x100_slice0_unconditional_kill idx c_sc α hidx hc hα hm0' with ⟨k, hk, hzk⟩
  rw [← hev] at hzk
  exact hnz k hk hzk

private theorem kill_100_slice_1
    (hS : APN8X21Orbit0x100Reduction.SliceHit100 APN8X21Orbit0x100Reduction.evalSliceQ_1) : False := by
  rcases hS with ⟨idx, c_sc, α, hidx, hc, hα, hm0, hnz⟩
  have hev : APN8X21Orbit0x100Reduction.evalSliceQ_1 idx = APN8X21Orbit0x100Slice1Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x100Reduction.evalSliceQ_1 APN8X21Orbit0x100Slice1Kill.evalSliceQ
    dsimp only
    rw [evalList_35M_s100_1, evalList_35M_s100_1]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x100Reduction.M0_q40_100 q = APN8X21Orbit0x100Slice1Kill.M0_q40_100 q := by
    intro q
    unfold APN8X21Orbit0x100Reduction.M0_q40_100 APN8X21Orbit0x100Slice1Kill.M0_q40_100
    rw [sumNat_35M_s100_1]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x100Reduction.wtH_q40_100 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x100Slice1Kill.wtH_q40_100 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x100Reduction.wtH_q40_100 q b = APN8X21Orbit0x100Slice1Kill.wtH_q40_100 q b := by
          unfold APN8X21Orbit0x100Reduction.wtH_q40_100 APN8X21Orbit0x100Slice1Kill.wtH_q40_100
          apply sumFin_35M_s100_1; intro j
          have h1 : APN8X21Orbit0x100Reduction.isTr4Zero = APN8X21Orbit0x100Slice1Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x100Reduction.tr2 = APN8X21Orbit0x100Slice1Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x100Slice1Kill.M0_q40_100 (APN8X21Orbit0x100Slice1Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  rcases APN8X21Orbit0x100Slice1Kill.x21_orbit_0x100_slice1_unconditional_kill idx c_sc α hidx hc hα hm0' with ⟨k, hk, hzk⟩
  rw [← hev] at hzk
  exact hnz k hk hzk

private theorem kill_100_slice_2
    (hS : APN8X21Orbit0x100Reduction.SliceHit100 APN8X21Orbit0x100Reduction.evalSliceQ_2) : False := by
  rcases hS with ⟨idx, c_sc, α, hidx, hc, hα, hm0, hnz⟩
  have hev : APN8X21Orbit0x100Reduction.evalSliceQ_2 idx = APN8X21Orbit0x100Slice2Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x100Reduction.evalSliceQ_2 APN8X21Orbit0x100Slice2Kill.evalSliceQ
    dsimp only
    rw [evalList_35M_s100_2, evalList_35M_s100_2]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x100Reduction.M0_q40_100 q = APN8X21Orbit0x100Slice2Kill.M0_q40_100 q := by
    intro q
    unfold APN8X21Orbit0x100Reduction.M0_q40_100 APN8X21Orbit0x100Slice2Kill.M0_q40_100
    rw [sumNat_35M_s100_2]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x100Reduction.wtH_q40_100 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x100Slice2Kill.wtH_q40_100 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x100Reduction.wtH_q40_100 q b = APN8X21Orbit0x100Slice2Kill.wtH_q40_100 q b := by
          unfold APN8X21Orbit0x100Reduction.wtH_q40_100 APN8X21Orbit0x100Slice2Kill.wtH_q40_100
          apply sumFin_35M_s100_2; intro j
          have h1 : APN8X21Orbit0x100Reduction.isTr4Zero = APN8X21Orbit0x100Slice2Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x100Reduction.tr2 = APN8X21Orbit0x100Slice2Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x100Slice2Kill.M0_q40_100 (APN8X21Orbit0x100Slice2Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  rcases APN8X21Orbit0x100Slice2Kill.x21_orbit_0x100_slice2_unconditional_kill idx c_sc α hidx hc hα hm0' with ⟨k, hk, hzk⟩
  rw [← hev] at hzk
  exact hnz k hk hzk

private theorem kill_100_slice_3
    (hS : APN8X21Orbit0x100Reduction.SliceHit100 APN8X21Orbit0x100Reduction.evalSliceQ_3) : False := by
  rcases hS with ⟨idx, c_sc, α, hidx, hc, hα, hm0, hnz⟩
  have hev : APN8X21Orbit0x100Reduction.evalSliceQ_3 idx = APN8X21Orbit0x100Slice3Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x100Reduction.evalSliceQ_3 APN8X21Orbit0x100Slice3Kill.evalSliceQ
    dsimp only
    rw [evalList_35M_s100_3, evalList_35M_s100_3]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x100Reduction.M0_q40_100 q = APN8X21Orbit0x100Slice3Kill.M0_q40_100 q := by
    intro q
    unfold APN8X21Orbit0x100Reduction.M0_q40_100 APN8X21Orbit0x100Slice3Kill.M0_q40_100
    rw [sumNat_35M_s100_3]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x100Reduction.wtH_q40_100 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x100Slice3Kill.wtH_q40_100 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x100Reduction.wtH_q40_100 q b = APN8X21Orbit0x100Slice3Kill.wtH_q40_100 q b := by
          unfold APN8X21Orbit0x100Reduction.wtH_q40_100 APN8X21Orbit0x100Slice3Kill.wtH_q40_100
          apply sumFin_35M_s100_3; intro j
          have h1 : APN8X21Orbit0x100Reduction.isTr4Zero = APN8X21Orbit0x100Slice3Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x100Reduction.tr2 = APN8X21Orbit0x100Slice3Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x100Slice3Kill.M0_q40_100 (APN8X21Orbit0x100Slice3Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  rcases APN8X21Orbit0x100Slice3Kill.x21_orbit_0x100_slice3_unconditional_kill idx c_sc α hidx hc hα hm0' with ⟨k, hk, hzk⟩
  rw [← hev] at hzk
  exact hnz k hk hzk

theorem orbit_0x100_complete_unconditional_exclusion
    (a0 a1 a2 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256)
    (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (hzf : ∀ k, k < 85 → PH60 a0 a1 a2 0 1 a5 a6 a7 (mu85 k) ≠ 0)
    (hM0 : cntM0 a0 a1 a2 0 1 a5 a6 a7 ≥ 39) :
    False := by
  let c : APN8X21Orbit0x100Reduction.Coeff60 := ⟨a0, a1, a2, 0, 1, a5, a6, a7⟩
  have h1f : APN8X21Orbit0x100Reduction.isF16 1 = true := by decide
  have hcv : c.valid := ⟨h0, h1, h2, show 0 < 256 by omega, h1f, h5, h6, h7⟩
  have hzf' : ∀ k, k < 85 → c.ph (APN8X21Orbit0x100Reduction.mu85 k) ≠ 0 := by
    intro k hk; have h := hzf k hk
    rw [mu85_eq_34C k, PH60_eq_34C a0 a1 a2 0 1 a5 a6 a7 _ h0 h1 h2 (by omega) (by omega) h5 h6 h7 (APN8X21LGWPhiAndGL44.mu85_lt256 k)] at h
    exact h
  have hM0' : APN8X21Orbit0x100Reduction.cntM0 a0 a1 a2 0 1 a5 a6 a7 ≥ 39 := by
    rw [cntM0_eq_34C a0 a1 a2 0 1 a5 a6 a7 h0 h1 h2 (by omega) (by omega) h5 h6 h7] at hM0
    have hcongr : APN8X21LGWPhiAndGL44.cntM0 a0 a1 a2 0 1 a5 a6 a7 =
                  APN8X21Orbit0x100Reduction.cntM0 a0 a1 a2 0 1 a5 a6 a7 := by
      unfold APN8X21LGWPhiAndGL44.cntM0 APN8X21Orbit0x100Reduction.cntM0
      rw [sumNat_34C_35M]
      have hfn : ∀ b, (if b == 0 then 0 else if APN8X21LGWPhiAndGL44.wtH_PH a0 a1 a2 0 1 a5 a6 a7 b == 0 then 1 else 0) =
                      (if b == 0 then 0 else if APN8X21Orbit0x100Reduction.wtH_PH a0 a1 a2 0 1 a5 a6 a7 b == 0 then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21LGWPhiAndGL44.wtH_PH a0 a1 a2 0 1 a5 a6 a7 b = APN8X21Orbit0x100Reduction.wtH_PH a0 a1 a2 0 1 a5 a6 a7 b := by
            unfold APN8X21LGWPhiAndGL44.wtH_PH APN8X21Orbit0x100Reduction.wtH_PH
            exact sumFin_34C_35M 85 _
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
      rw [funext hfn]
    rw [← hcongr]; exact hM0
  rcases APN8X21Orbit0x100Reduction.x21_orbit_0x100_reduces_to_4_certified_slices c hcv ⟨rfl, rfl⟩ hzf' hM0' with
    hS0 | hS1 | hS2 | hS3
  · exact kill_100_slice_0 hS0
  · exact kill_100_slice_1 hS1
  · exact kill_100_slice_2 hS2
  · exact kill_100_slice_3 hS3

private theorem kill_900_sub_0
    (idx α : Nat) (useSig : Bool) (hlo : 0 ≤ idx) (hhi : idx < 16384) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_0 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_0 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_0 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_0 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_0 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_0 idx = APN8X21Orbit0x900Slice0Q0Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_0 APN8X21Orbit0x900Slice0Q0Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_0, evalList_36M_s900_0]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice0Q0Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice0Q0Kill.M0_q40_900
    rw [sumNat_36M_s900_0]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice0Q0Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice0Q0Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice0Q0Kill.wtH_q40_900
          apply sumFin_36M_s900_0; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice0Q0Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice0Q0Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice0Q0Kill.M0_q40_900 (APN8X21Orbit0x900Slice0Q0Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice0Q0Kill.x21_orbit_0x900_slice0_q0_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice0Q0Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice0Q0Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_0]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice0Q0Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice0Q0Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice0Q0Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice0Q0Kill.wt85_q40_900
            apply sumFin_36M_s900_0; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice0Q0Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_0 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_0 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_1
    (idx α : Nat) (useSig : Bool) (hlo : 16384 ≤ idx) (hhi : idx < 32768) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_0 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_0 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_0 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_0 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_0 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_0 idx = APN8X21Orbit0x900Slice0Q1Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_0 APN8X21Orbit0x900Slice0Q1Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_1, evalList_36M_s900_1]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice0Q1Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice0Q1Kill.M0_q40_900
    rw [sumNat_36M_s900_1]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice0Q1Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice0Q1Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice0Q1Kill.wtH_q40_900
          apply sumFin_36M_s900_1; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice0Q1Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice0Q1Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice0Q1Kill.M0_q40_900 (APN8X21Orbit0x900Slice0Q1Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice0Q1Kill.x21_orbit_0x900_slice0_q1_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice0Q1Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice0Q1Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_1]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice0Q1Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice0Q1Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice0Q1Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice0Q1Kill.wt85_q40_900
            apply sumFin_36M_s900_1; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice0Q1Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_0 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_0 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_2
    (idx α : Nat) (useSig : Bool) (hlo : 32768 ≤ idx) (hhi : idx < 49152) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_0 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_0 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_0 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_0 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_0 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_0 idx = APN8X21Orbit0x900Slice0Q2Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_0 APN8X21Orbit0x900Slice0Q2Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_2, evalList_36M_s900_2]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice0Q2Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice0Q2Kill.M0_q40_900
    rw [sumNat_36M_s900_2]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice0Q2Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice0Q2Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice0Q2Kill.wtH_q40_900
          apply sumFin_36M_s900_2; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice0Q2Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice0Q2Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice0Q2Kill.M0_q40_900 (APN8X21Orbit0x900Slice0Q2Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice0Q2Kill.x21_orbit_0x900_slice0_q2_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice0Q2Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice0Q2Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_2]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice0Q2Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice0Q2Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice0Q2Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice0Q2Kill.wt85_q40_900
            apply sumFin_36M_s900_2; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice0Q2Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_0 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_0 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_3
    (idx α : Nat) (useSig : Bool) (hlo : 49152 ≤ idx) (hhi : idx < 65536) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_0 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_0 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_0 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_0 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_0 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_0 idx = APN8X21Orbit0x900Slice0Q3Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_0 APN8X21Orbit0x900Slice0Q3Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_3, evalList_36M_s900_3]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice0Q3Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice0Q3Kill.M0_q40_900
    rw [sumNat_36M_s900_3]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice0Q3Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice0Q3Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice0Q3Kill.wtH_q40_900
          apply sumFin_36M_s900_3; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice0Q3Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice0Q3Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice0Q3Kill.M0_q40_900 (APN8X21Orbit0x900Slice0Q3Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice0Q3Kill.x21_orbit_0x900_slice0_q3_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice0Q3Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice0Q3Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_3]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice0Q3Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice0Q3Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice0Q3Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice0Q3Kill.wt85_q40_900
            apply sumFin_36M_s900_3; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice0Q3Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_0 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_0 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_4
    (idx α : Nat) (useSig : Bool) (hlo : 0 ≤ idx) (hhi : idx < 16384) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_1 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_1 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_1 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_1 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_1 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_1 idx = APN8X21Orbit0x900Slice1Q0Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_1 APN8X21Orbit0x900Slice1Q0Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_4, evalList_36M_s900_4]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice1Q0Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice1Q0Kill.M0_q40_900
    rw [sumNat_36M_s900_4]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice1Q0Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice1Q0Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice1Q0Kill.wtH_q40_900
          apply sumFin_36M_s900_4; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice1Q0Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice1Q0Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice1Q0Kill.M0_q40_900 (APN8X21Orbit0x900Slice1Q0Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice1Q0Kill.x21_orbit_0x900_slice1_q0_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice1Q0Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice1Q0Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_4]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice1Q0Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice1Q0Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice1Q0Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice1Q0Kill.wt85_q40_900
            apply sumFin_36M_s900_4; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice1Q0Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_1 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_1 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_5
    (idx α : Nat) (useSig : Bool) (hlo : 16384 ≤ idx) (hhi : idx < 32768) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_1 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_1 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_1 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_1 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_1 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_1 idx = APN8X21Orbit0x900Slice1Q1Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_1 APN8X21Orbit0x900Slice1Q1Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_5, evalList_36M_s900_5]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice1Q1Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice1Q1Kill.M0_q40_900
    rw [sumNat_36M_s900_5]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice1Q1Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice1Q1Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice1Q1Kill.wtH_q40_900
          apply sumFin_36M_s900_5; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice1Q1Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice1Q1Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice1Q1Kill.M0_q40_900 (APN8X21Orbit0x900Slice1Q1Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice1Q1Kill.x21_orbit_0x900_slice1_q1_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice1Q1Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice1Q1Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_5]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice1Q1Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice1Q1Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice1Q1Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice1Q1Kill.wt85_q40_900
            apply sumFin_36M_s900_5; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice1Q1Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_1 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_1 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_6
    (idx α : Nat) (useSig : Bool) (hlo : 32768 ≤ idx) (hhi : idx < 49152) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_1 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_1 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_1 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_1 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_1 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_1 idx = APN8X21Orbit0x900Slice1Q2Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_1 APN8X21Orbit0x900Slice1Q2Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_6, evalList_36M_s900_6]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice1Q2Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice1Q2Kill.M0_q40_900
    rw [sumNat_36M_s900_6]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice1Q2Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice1Q2Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice1Q2Kill.wtH_q40_900
          apply sumFin_36M_s900_6; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice1Q2Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice1Q2Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice1Q2Kill.M0_q40_900 (APN8X21Orbit0x900Slice1Q2Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice1Q2Kill.x21_orbit_0x900_slice1_q2_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice1Q2Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice1Q2Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_6]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice1Q2Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice1Q2Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice1Q2Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice1Q2Kill.wt85_q40_900
            apply sumFin_36M_s900_6; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice1Q2Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_1 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_1 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_7
    (idx α : Nat) (useSig : Bool) (hlo : 49152 ≤ idx) (hhi : idx < 65536) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_1 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_1 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_1 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_1 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_1 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_1 idx = APN8X21Orbit0x900Slice1Q3Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_1 APN8X21Orbit0x900Slice1Q3Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_7, evalList_36M_s900_7]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice1Q3Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice1Q3Kill.M0_q40_900
    rw [sumNat_36M_s900_7]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice1Q3Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice1Q3Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice1Q3Kill.wtH_q40_900
          apply sumFin_36M_s900_7; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice1Q3Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice1Q3Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice1Q3Kill.M0_q40_900 (APN8X21Orbit0x900Slice1Q3Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice1Q3Kill.x21_orbit_0x900_slice1_q3_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice1Q3Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice1Q3Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_7]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice1Q3Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice1Q3Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice1Q3Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice1Q3Kill.wt85_q40_900
            apply sumFin_36M_s900_7; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice1Q3Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_1 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_1 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_8
    (idx α : Nat) (useSig : Bool) (hlo : 0 ≤ idx) (hhi : idx < 16384) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_2 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_2 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_2 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_2 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_2 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_2 idx = APN8X21Orbit0x900Slice2Q0Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_2 APN8X21Orbit0x900Slice2Q0Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_8, evalList_36M_s900_8]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice2Q0Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice2Q0Kill.M0_q40_900
    rw [sumNat_36M_s900_8]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice2Q0Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice2Q0Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice2Q0Kill.wtH_q40_900
          apply sumFin_36M_s900_8; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice2Q0Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice2Q0Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice2Q0Kill.M0_q40_900 (APN8X21Orbit0x900Slice2Q0Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice2Q0Kill.x21_orbit_0x900_slice2_q0_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice2Q0Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice2Q0Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_8]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice2Q0Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice2Q0Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice2Q0Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice2Q0Kill.wt85_q40_900
            apply sumFin_36M_s900_8; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice2Q0Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_2 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_2 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_9
    (idx α : Nat) (useSig : Bool) (hlo : 16384 ≤ idx) (hhi : idx < 32768) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_2 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_2 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_2 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_2 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_2 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_2 idx = APN8X21Orbit0x900Slice2Q1Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_2 APN8X21Orbit0x900Slice2Q1Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_9, evalList_36M_s900_9]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice2Q1Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice2Q1Kill.M0_q40_900
    rw [sumNat_36M_s900_9]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice2Q1Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice2Q1Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice2Q1Kill.wtH_q40_900
          apply sumFin_36M_s900_9; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice2Q1Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice2Q1Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice2Q1Kill.M0_q40_900 (APN8X21Orbit0x900Slice2Q1Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice2Q1Kill.x21_orbit_0x900_slice2_q1_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice2Q1Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice2Q1Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_9]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice2Q1Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice2Q1Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice2Q1Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice2Q1Kill.wt85_q40_900
            apply sumFin_36M_s900_9; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice2Q1Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_2 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_2 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_10
    (idx α : Nat) (useSig : Bool) (hlo : 32768 ≤ idx) (hhi : idx < 49152) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_2 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_2 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_2 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_2 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_2 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_2 idx = APN8X21Orbit0x900Slice2Q2Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_2 APN8X21Orbit0x900Slice2Q2Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_10, evalList_36M_s900_10]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice2Q2Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice2Q2Kill.M0_q40_900
    rw [sumNat_36M_s900_10]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice2Q2Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice2Q2Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice2Q2Kill.wtH_q40_900
          apply sumFin_36M_s900_10; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice2Q2Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice2Q2Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice2Q2Kill.M0_q40_900 (APN8X21Orbit0x900Slice2Q2Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice2Q2Kill.x21_orbit_0x900_slice2_q2_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice2Q2Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice2Q2Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_10]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice2Q2Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice2Q2Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice2Q2Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice2Q2Kill.wt85_q40_900
            apply sumFin_36M_s900_10; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice2Q2Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_2 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_2 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_11
    (idx α : Nat) (useSig : Bool) (hlo : 49152 ≤ idx) (hhi : idx < 65536) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_2 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_2 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_2 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_2 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_2 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_2 idx = APN8X21Orbit0x900Slice2Q3Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_2 APN8X21Orbit0x900Slice2Q3Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_11, evalList_36M_s900_11]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice2Q3Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice2Q3Kill.M0_q40_900
    rw [sumNat_36M_s900_11]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice2Q3Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice2Q3Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice2Q3Kill.wtH_q40_900
          apply sumFin_36M_s900_11; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice2Q3Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice2Q3Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice2Q3Kill.M0_q40_900 (APN8X21Orbit0x900Slice2Q3Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice2Q3Kill.x21_orbit_0x900_slice2_q3_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice2Q3Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice2Q3Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_11]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice2Q3Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice2Q3Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice2Q3Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice2Q3Kill.wt85_q40_900
            apply sumFin_36M_s900_11; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice2Q3Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_2 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_2 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_12
    (idx α : Nat) (useSig : Bool) (hlo : 0 ≤ idx) (hhi : idx < 16384) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_3 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_3 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_3 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_3 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_3 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_3 idx = APN8X21Orbit0x900Slice3Q0Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_3 APN8X21Orbit0x900Slice3Q0Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_12, evalList_36M_s900_12]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice3Q0Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice3Q0Kill.M0_q40_900
    rw [sumNat_36M_s900_12]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice3Q0Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice3Q0Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice3Q0Kill.wtH_q40_900
          apply sumFin_36M_s900_12; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice3Q0Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice3Q0Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice3Q0Kill.M0_q40_900 (APN8X21Orbit0x900Slice3Q0Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice3Q0Kill.x21_orbit_0x900_slice3_q0_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice3Q0Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice3Q0Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_12]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice3Q0Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice3Q0Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice3Q0Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice3Q0Kill.wt85_q40_900
            apply sumFin_36M_s900_12; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice3Q0Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_3 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_3 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_13
    (idx α : Nat) (useSig : Bool) (hlo : 16384 ≤ idx) (hhi : idx < 32768) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_3 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_3 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_3 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_3 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_3 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_3 idx = APN8X21Orbit0x900Slice3Q1Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_3 APN8X21Orbit0x900Slice3Q1Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_13, evalList_36M_s900_13]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice3Q1Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice3Q1Kill.M0_q40_900
    rw [sumNat_36M_s900_13]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice3Q1Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice3Q1Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice3Q1Kill.wtH_q40_900
          apply sumFin_36M_s900_13; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice3Q1Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice3Q1Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice3Q1Kill.M0_q40_900 (APN8X21Orbit0x900Slice3Q1Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice3Q1Kill.x21_orbit_0x900_slice3_q1_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice3Q1Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice3Q1Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_13]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice3Q1Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice3Q1Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice3Q1Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice3Q1Kill.wt85_q40_900
            apply sumFin_36M_s900_13; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice3Q1Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_3 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_3 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_14
    (idx α : Nat) (useSig : Bool) (hlo : 32768 ≤ idx) (hhi : idx < 49152) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_3 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_3 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_3 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_3 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_3 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_3 idx = APN8X21Orbit0x900Slice3Q2Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_3 APN8X21Orbit0x900Slice3Q2Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_14, evalList_36M_s900_14]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice3Q2Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice3Q2Kill.M0_q40_900
    rw [sumNat_36M_s900_14]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice3Q2Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice3Q2Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice3Q2Kill.wtH_q40_900
          apply sumFin_36M_s900_14; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice3Q2Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice3Q2Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice3Q2Kill.M0_q40_900 (APN8X21Orbit0x900Slice3Q2Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice3Q2Kill.x21_orbit_0x900_slice3_q2_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice3Q2Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice3Q2Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_14]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice3Q2Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice3Q2Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice3Q2Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice3Q2Kill.wt85_q40_900
            apply sumFin_36M_s900_14; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice3Q2Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_3 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_3 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_15
    (idx α : Nat) (useSig : Bool) (hlo : 49152 ≤ idx) (hhi : idx < 65536) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_3 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_3 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_3 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_3 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_3 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_3 idx = APN8X21Orbit0x900Slice3Q3Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_3 APN8X21Orbit0x900Slice3Q3Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_15, evalList_36M_s900_15]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice3Q3Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice3Q3Kill.M0_q40_900
    rw [sumNat_36M_s900_15]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice3Q3Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice3Q3Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice3Q3Kill.wtH_q40_900
          apply sumFin_36M_s900_15; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice3Q3Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice3Q3Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice3Q3Kill.M0_q40_900 (APN8X21Orbit0x900Slice3Q3Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice3Q3Kill.x21_orbit_0x900_slice3_q3_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice3Q3Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice3Q3Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_15]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice3Q3Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice3Q3Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice3Q3Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice3Q3Kill.wt85_q40_900
            apply sumFin_36M_s900_15; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice3Q3Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_3 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_3 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_16
    (idx α : Nat) (useSig : Bool) (hlo : 0 ≤ idx) (hhi : idx < 16384) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_4 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_4 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_4 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_4 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_4 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_4 idx = APN8X21Orbit0x900Slice4Q0Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_4 APN8X21Orbit0x900Slice4Q0Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_16, evalList_36M_s900_16]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice4Q0Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice4Q0Kill.M0_q40_900
    rw [sumNat_36M_s900_16]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice4Q0Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice4Q0Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice4Q0Kill.wtH_q40_900
          apply sumFin_36M_s900_16; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice4Q0Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice4Q0Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice4Q0Kill.M0_q40_900 (APN8X21Orbit0x900Slice4Q0Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice4Q0Kill.x21_orbit_0x900_slice4_q0_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice4Q0Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice4Q0Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_16]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice4Q0Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice4Q0Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice4Q0Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice4Q0Kill.wt85_q40_900
            apply sumFin_36M_s900_16; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice4Q0Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_4 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_4 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_17
    (idx α : Nat) (useSig : Bool) (hlo : 16384 ≤ idx) (hhi : idx < 32768) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_4 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_4 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_4 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_4 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_4 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_4 idx = APN8X21Orbit0x900Slice4Q1Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_4 APN8X21Orbit0x900Slice4Q1Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_17, evalList_36M_s900_17]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice4Q1Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice4Q1Kill.M0_q40_900
    rw [sumNat_36M_s900_17]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice4Q1Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice4Q1Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice4Q1Kill.wtH_q40_900
          apply sumFin_36M_s900_17; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice4Q1Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice4Q1Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice4Q1Kill.M0_q40_900 (APN8X21Orbit0x900Slice4Q1Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice4Q1Kill.x21_orbit_0x900_slice4_q1_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice4Q1Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice4Q1Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_17]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice4Q1Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice4Q1Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice4Q1Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice4Q1Kill.wt85_q40_900
            apply sumFin_36M_s900_17; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice4Q1Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_4 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_4 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_18
    (idx α : Nat) (useSig : Bool) (hlo : 32768 ≤ idx) (hhi : idx < 49152) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_4 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_4 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_4 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_4 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_4 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_4 idx = APN8X21Orbit0x900Slice4Q2Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_4 APN8X21Orbit0x900Slice4Q2Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_18, evalList_36M_s900_18]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice4Q2Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice4Q2Kill.M0_q40_900
    rw [sumNat_36M_s900_18]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice4Q2Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice4Q2Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice4Q2Kill.wtH_q40_900
          apply sumFin_36M_s900_18; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice4Q2Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice4Q2Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice4Q2Kill.M0_q40_900 (APN8X21Orbit0x900Slice4Q2Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice4Q2Kill.x21_orbit_0x900_slice4_q2_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice4Q2Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice4Q2Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_18]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice4Q2Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice4Q2Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice4Q2Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice4Q2Kill.wt85_q40_900
            apply sumFin_36M_s900_18; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice4Q2Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_4 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_4 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_19
    (idx α : Nat) (useSig : Bool) (hlo : 49152 ≤ idx) (hhi : idx < 65536) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_4 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_4 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_4 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_4 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_4 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_4 idx = APN8X21Orbit0x900Slice4Q3Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_4 APN8X21Orbit0x900Slice4Q3Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_19, evalList_36M_s900_19]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice4Q3Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice4Q3Kill.M0_q40_900
    rw [sumNat_36M_s900_19]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice4Q3Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice4Q3Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice4Q3Kill.wtH_q40_900
          apply sumFin_36M_s900_19; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice4Q3Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice4Q3Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice4Q3Kill.M0_q40_900 (APN8X21Orbit0x900Slice4Q3Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice4Q3Kill.x21_orbit_0x900_slice4_q3_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice4Q3Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice4Q3Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_19]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice4Q3Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice4Q3Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice4Q3Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice4Q3Kill.wt85_q40_900
            apply sumFin_36M_s900_19; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice4Q3Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_4 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_4 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_20
    (idx α : Nat) (useSig : Bool) (hlo : 0 ≤ idx) (hhi : idx < 16384) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_5 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_5 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_5 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_5 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_5 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_5 idx = APN8X21Orbit0x900Slice5Q0Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_5 APN8X21Orbit0x900Slice5Q0Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_20, evalList_36M_s900_20]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice5Q0Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice5Q0Kill.M0_q40_900
    rw [sumNat_36M_s900_20]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice5Q0Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice5Q0Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice5Q0Kill.wtH_q40_900
          apply sumFin_36M_s900_20; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice5Q0Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice5Q0Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice5Q0Kill.M0_q40_900 (APN8X21Orbit0x900Slice5Q0Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice5Q0Kill.x21_orbit_0x900_slice5_q0_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice5Q0Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice5Q0Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_20]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice5Q0Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice5Q0Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice5Q0Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice5Q0Kill.wt85_q40_900
            apply sumFin_36M_s900_20; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice5Q0Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_5 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_5 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_21
    (idx α : Nat) (useSig : Bool) (hlo : 16384 ≤ idx) (hhi : idx < 32768) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_5 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_5 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_5 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_5 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_5 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_5 idx = APN8X21Orbit0x900Slice5Q1Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_5 APN8X21Orbit0x900Slice5Q1Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_21, evalList_36M_s900_21]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice5Q1Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice5Q1Kill.M0_q40_900
    rw [sumNat_36M_s900_21]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice5Q1Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice5Q1Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice5Q1Kill.wtH_q40_900
          apply sumFin_36M_s900_21; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice5Q1Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice5Q1Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice5Q1Kill.M0_q40_900 (APN8X21Orbit0x900Slice5Q1Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice5Q1Kill.x21_orbit_0x900_slice5_q1_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice5Q1Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice5Q1Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_21]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice5Q1Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice5Q1Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice5Q1Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice5Q1Kill.wt85_q40_900
            apply sumFin_36M_s900_21; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice5Q1Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_5 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_5 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_22
    (idx α : Nat) (useSig : Bool) (hlo : 32768 ≤ idx) (hhi : idx < 49152) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_5 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_5 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_5 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_5 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_5 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_5 idx = APN8X21Orbit0x900Slice5Q2Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_5 APN8X21Orbit0x900Slice5Q2Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_22, evalList_36M_s900_22]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice5Q2Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice5Q2Kill.M0_q40_900
    rw [sumNat_36M_s900_22]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice5Q2Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice5Q2Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice5Q2Kill.wtH_q40_900
          apply sumFin_36M_s900_22; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice5Q2Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice5Q2Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice5Q2Kill.M0_q40_900 (APN8X21Orbit0x900Slice5Q2Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice5Q2Kill.x21_orbit_0x900_slice5_q2_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice5Q2Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice5Q2Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_22]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice5Q2Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice5Q2Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice5Q2Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice5Q2Kill.wt85_q40_900
            apply sumFin_36M_s900_22; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice5Q2Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_5 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_5 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_23
    (idx α : Nat) (useSig : Bool) (hlo : 49152 ≤ idx) (hhi : idx < 65536) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_5 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_5 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_5 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_5 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_5 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_5 idx = APN8X21Orbit0x900Slice5Q3Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_5 APN8X21Orbit0x900Slice5Q3Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_23, evalList_36M_s900_23]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice5Q3Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice5Q3Kill.M0_q40_900
    rw [sumNat_36M_s900_23]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice5Q3Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice5Q3Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice5Q3Kill.wtH_q40_900
          apply sumFin_36M_s900_23; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice5Q3Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice5Q3Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice5Q3Kill.M0_q40_900 (APN8X21Orbit0x900Slice5Q3Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice5Q3Kill.x21_orbit_0x900_slice5_q3_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice5Q3Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice5Q3Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_23]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice5Q3Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice5Q3Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice5Q3Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice5Q3Kill.wt85_q40_900
            apply sumFin_36M_s900_23; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice5Q3Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_5 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_5 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_24
    (idx α : Nat) (useSig : Bool) (hlo : 0 ≤ idx) (hhi : idx < 16384) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_6 idx = APN8X21Orbit0x900Slice6Q0Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_6 APN8X21Orbit0x900Slice6Q0Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_24, evalList_36M_s900_24]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice6Q0Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice6Q0Kill.M0_q40_900
    rw [sumNat_36M_s900_24]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice6Q0Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice6Q0Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice6Q0Kill.wtH_q40_900
          apply sumFin_36M_s900_24; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice6Q0Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice6Q0Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice6Q0Kill.M0_q40_900 (APN8X21Orbit0x900Slice6Q0Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice6Q0Kill.x21_orbit_0x900_slice6_q0_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice6Q0Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice6Q0Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_24]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice6Q0Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice6Q0Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice6Q0Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice6Q0Kill.wt85_q40_900
            apply sumFin_36M_s900_24; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice6Q0Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_25
    (idx α : Nat) (useSig : Bool) (hlo : 16384 ≤ idx) (hhi : idx < 24576) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_6 idx = APN8X21Orbit0x900Slice6Q1AKill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_6 APN8X21Orbit0x900Slice6Q1AKill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_25, evalList_36M_s900_25]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice6Q1AKill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice6Q1AKill.M0_q40_900
    rw [sumNat_36M_s900_25]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice6Q1AKill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice6Q1AKill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice6Q1AKill.wtH_q40_900
          apply sumFin_36M_s900_25; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice6Q1AKill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice6Q1AKill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice6Q1AKill.M0_q40_900 (APN8X21Orbit0x900Slice6Q1AKill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice6Q1AKill.x21_orbit_0x900_slice6_q1a_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice6Q1AKill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice6Q1AKill.cntN40nz_q40_900
      rw [sumNat_36M_s900_25]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice6Q1AKill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice6Q1AKill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice6Q1AKill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice6Q1AKill.wt85_q40_900
            apply sumFin_36M_s900_25; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice6Q1AKill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_26
    (idx α : Nat) (useSig : Bool) (hlo : 24576 ≤ idx) (hhi : idx < 32768) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_6 idx = APN8X21Orbit0x900Slice6Q1BKill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_6 APN8X21Orbit0x900Slice6Q1BKill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_26, evalList_36M_s900_26]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice6Q1BKill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice6Q1BKill.M0_q40_900
    rw [sumNat_36M_s900_26]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice6Q1BKill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice6Q1BKill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice6Q1BKill.wtH_q40_900
          apply sumFin_36M_s900_26; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice6Q1BKill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice6Q1BKill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice6Q1BKill.M0_q40_900 (APN8X21Orbit0x900Slice6Q1BKill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice6Q1BKill.x21_orbit_0x900_slice6_q1b_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice6Q1BKill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice6Q1BKill.cntN40nz_q40_900
      rw [sumNat_36M_s900_26]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice6Q1BKill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice6Q1BKill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice6Q1BKill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice6Q1BKill.wt85_q40_900
            apply sumFin_36M_s900_26; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice6Q1BKill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_27
    (idx α : Nat) (useSig : Bool) (hlo : 32768 ≤ idx) (hhi : idx < 49152) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_6 idx = APN8X21Orbit0x900Slice6Q2Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_6 APN8X21Orbit0x900Slice6Q2Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_27, evalList_36M_s900_27]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice6Q2Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice6Q2Kill.M0_q40_900
    rw [sumNat_36M_s900_27]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice6Q2Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice6Q2Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice6Q2Kill.wtH_q40_900
          apply sumFin_36M_s900_27; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice6Q2Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice6Q2Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice6Q2Kill.M0_q40_900 (APN8X21Orbit0x900Slice6Q2Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice6Q2Kill.x21_orbit_0x900_slice6_q2_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice6Q2Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice6Q2Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_27]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice6Q2Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice6Q2Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice6Q2Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice6Q2Kill.wt85_q40_900
            apply sumFin_36M_s900_27; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice6Q2Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_28
    (idx α : Nat) (useSig : Bool) (hlo : 49152 ≤ idx) (hhi : idx < 57344) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_6 idx = APN8X21Orbit0x900Slice6Q3AKill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_6 APN8X21Orbit0x900Slice6Q3AKill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_28, evalList_36M_s900_28]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice6Q3AKill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice6Q3AKill.M0_q40_900
    rw [sumNat_36M_s900_28]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice6Q3AKill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice6Q3AKill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice6Q3AKill.wtH_q40_900
          apply sumFin_36M_s900_28; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice6Q3AKill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice6Q3AKill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice6Q3AKill.M0_q40_900 (APN8X21Orbit0x900Slice6Q3AKill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice6Q3AKill.x21_orbit_0x900_slice6_q3a_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice6Q3AKill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice6Q3AKill.cntN40nz_q40_900
      rw [sumNat_36M_s900_28]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice6Q3AKill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice6Q3AKill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice6Q3AKill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice6Q3AKill.wt85_q40_900
            apply sumFin_36M_s900_28; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice6Q3AKill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_29
    (idx α : Nat) (useSig : Bool) (hlo : 57344 ≤ idx) (hhi : idx < 65536) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_6 idx = APN8X21Orbit0x900Slice6Q3BKill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_6 APN8X21Orbit0x900Slice6Q3BKill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_29, evalList_36M_s900_29]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice6Q3BKill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice6Q3BKill.M0_q40_900
    rw [sumNat_36M_s900_29]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice6Q3BKill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice6Q3BKill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice6Q3BKill.wtH_q40_900
          apply sumFin_36M_s900_29; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice6Q3BKill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice6Q3BKill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice6Q3BKill.M0_q40_900 (APN8X21Orbit0x900Slice6Q3BKill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice6Q3BKill.x21_orbit_0x900_slice6_q3b_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice6Q3BKill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice6Q3BKill.cntN40nz_q40_900
      rw [sumNat_36M_s900_29]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice6Q3BKill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice6Q3BKill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice6Q3BKill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice6Q3BKill.wt85_q40_900
            apply sumFin_36M_s900_29; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice6Q3BKill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_6 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_6 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_30
    (idx α : Nat) (useSig : Bool) (hlo : 0 ≤ idx) (hhi : idx < 16384) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_7 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_7 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_7 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_7 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_7 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_7 idx = APN8X21Orbit0x900Slice7Q0Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_7 APN8X21Orbit0x900Slice7Q0Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_30, evalList_36M_s900_30]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice7Q0Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice7Q0Kill.M0_q40_900
    rw [sumNat_36M_s900_30]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice7Q0Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice7Q0Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice7Q0Kill.wtH_q40_900
          apply sumFin_36M_s900_30; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice7Q0Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice7Q0Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice7Q0Kill.M0_q40_900 (APN8X21Orbit0x900Slice7Q0Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice7Q0Kill.x21_orbit_0x900_slice7_q0_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice7Q0Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice7Q0Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_30]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice7Q0Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice7Q0Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice7Q0Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice7Q0Kill.wt85_q40_900
            apply sumFin_36M_s900_30; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice7Q0Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_7 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_7 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_31
    (idx α : Nat) (useSig : Bool) (hlo : 16384 ≤ idx) (hhi : idx < 32768) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_7 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_7 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_7 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_7 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_7 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_7 idx = APN8X21Orbit0x900Slice7Q1Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_7 APN8X21Orbit0x900Slice7Q1Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_31, evalList_36M_s900_31]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice7Q1Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice7Q1Kill.M0_q40_900
    rw [sumNat_36M_s900_31]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice7Q1Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice7Q1Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice7Q1Kill.wtH_q40_900
          apply sumFin_36M_s900_31; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice7Q1Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice7Q1Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice7Q1Kill.M0_q40_900 (APN8X21Orbit0x900Slice7Q1Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice7Q1Kill.x21_orbit_0x900_slice7_q1_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice7Q1Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice7Q1Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_31]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice7Q1Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice7Q1Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice7Q1Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice7Q1Kill.wt85_q40_900
            apply sumFin_36M_s900_31; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice7Q1Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_7 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_7 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_32
    (idx α : Nat) (useSig : Bool) (hlo : 32768 ≤ idx) (hhi : idx < 49152) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_7 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_7 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_7 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_7 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_7 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_7 idx = APN8X21Orbit0x900Slice7Q2Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_7 APN8X21Orbit0x900Slice7Q2Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_32, evalList_36M_s900_32]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice7Q2Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice7Q2Kill.M0_q40_900
    rw [sumNat_36M_s900_32]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice7Q2Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice7Q2Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice7Q2Kill.wtH_q40_900
          apply sumFin_36M_s900_32; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice7Q2Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice7Q2Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice7Q2Kill.M0_q40_900 (APN8X21Orbit0x900Slice7Q2Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice7Q2Kill.x21_orbit_0x900_slice7_q2_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice7Q2Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice7Q2Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_32]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice7Q2Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice7Q2Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice7Q2Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice7Q2Kill.wt85_q40_900
            apply sumFin_36M_s900_32; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice7Q2Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_7 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_7 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_sub_33
    (idx α : Nat) (useSig : Bool) (hlo : 49152 ≤ idx) (hhi : idx < 65536) (hα : α < 256)
    (hm0 : APN8X21Orbit0x900Reduction.M0_q40_900 (APN8X21Orbit0x900Reduction.evalSliceQ_7 idx) ≥ 39)
    (hnz : ∀ k, k < 85 → APN8X21Orbit0x900Reduction.PH60_from_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_7 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_7 idx) α (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0)
    (hn40 : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
      (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_7 idx)
       else APN8X21Orbit0x900Reduction.evalSliceQ_7 idx) α ≤ 42) : False := by
  have hev : APN8X21Orbit0x900Reduction.evalSliceQ_7 idx = APN8X21Orbit0x900Slice7Q3Kill.evalSliceQ idx := by
    unfold APN8X21Orbit0x900Reduction.evalSliceQ_7 APN8X21Orbit0x900Slice7Q3Kill.evalSliceQ
    dsimp only
    rw [evalList_36M_s900_33, evalList_36M_s900_33]; rfl
  have hcongr : ∀ q, APN8X21Orbit0x900Reduction.M0_q40_900 q = APN8X21Orbit0x900Slice7Q3Kill.M0_q40_900 q := by
    intro q
    unfold APN8X21Orbit0x900Reduction.M0_q40_900 APN8X21Orbit0x900Slice7Q3Kill.M0_q40_900
    rw [sumNat_36M_s900_33]
    have hfn : ∀ b, (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_q40_900 q b == 0 then 1 else 0) =
                    (if b == 0 then 0 else if APN8X21Orbit0x900Slice7Q3Kill.wtH_q40_900 q b == 0 then 1 else 0) := by
      intro b; by_cases hbz : b = 0
      · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
      · have hw : APN8X21Orbit0x900Reduction.wtH_q40_900 q b = APN8X21Orbit0x900Slice7Q3Kill.wtH_q40_900 q b := by
          unfold APN8X21Orbit0x900Reduction.wtH_q40_900 APN8X21Orbit0x900Slice7Q3Kill.wtH_q40_900
          apply sumFin_36M_s900_33; intro j
          have h1 : APN8X21Orbit0x900Reduction.isTr4Zero = APN8X21Orbit0x900Slice7Q3Kill.isTr4Zero := funext (testBit_eq_shr_and1 _)
          have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice7Q3Kill.tr2 := funext (testBit_eq_shr_and1 _)
          rw [h1, h2]; rfl
        have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
    rw [funext hfn]
  have hm0' : APN8X21Orbit0x900Slice7Q3Kill.M0_q40_900 (APN8X21Orbit0x900Slice7Q3Kill.evalSliceQ idx) ≥ 39 := by
    rw [← hev, ← hcongr]; exact hm0
  have hkill := APN8X21Orbit0x900Slice7Q3Kill.x21_orbit_0x900_slice7_q3_unconditional_kill idx α useSig hlo hhi hα hm0'
  dsimp only at hkill
  rcases hkill with ⟨k, hk, hzk⟩ | hge43
  · rw [← hev] at hzk; exact hnz k hk hzk
  · rw [← hev] at hge43
    have hcongrN : ∀ q α', APN8X21Orbit0x900Reduction.cntN40nz_q40_900 q α' = APN8X21Orbit0x900Slice7Q3Kill.cntN40nz_q40_900 q α' := by
      intro q α'
      unfold APN8X21Orbit0x900Reduction.cntN40nz_q40_900 APN8X21Orbit0x900Slice7Q3Kill.cntN40nz_q40_900
      rw [sumNat_36M_s900_33]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Reduction.isZlamB_q40_900 q α' b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Slice7Q3Kill.wt85_q40_900 q α' b == 40) && !APN8X21Orbit0x900Slice7Q3Kill.isZlamB_q40_900 q α' b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21Orbit0x900Reduction.wt85_q40_900 q α' b = APN8X21Orbit0x900Slice7Q3Kill.wt85_q40_900 q α' b := by
            unfold APN8X21Orbit0x900Reduction.wt85_q40_900 APN8X21Orbit0x900Slice7Q3Kill.wt85_q40_900
            apply sumFin_36M_s900_33; intro j
            have h2 : APN8X21Orbit0x900Reduction.tr2 = APN8X21Orbit0x900Slice7Q3Kill.tr2 := funext (testBit_eq_shr_and1 _)
            rw [h2]; rfl
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    have hge43' : APN8X21Orbit0x900Reduction.cntN40nz_q40_900
        (if useSig then APN8X21Orbit0x900Reduction.sig900Inv (APN8X21Orbit0x900Reduction.evalSliceQ_7 idx)
         else APN8X21Orbit0x900Reduction.evalSliceQ_7 idx) α ≥ 43 := by
      rw [hcongrN]; exact hge43
    omega

private theorem kill_900_slice_0
    (hS : APN8X21Orbit0x900Reduction.SliceHit900 APN8X21Orbit0x900Reduction.evalSliceQ_0) : False := by
  rcases hS with ⟨idx, α, useSig, hidx, hα, hm0, hnz, hn40⟩
  by_cases hcut_16384 : idx < 16384
  · exact kill_900_sub_0 idx α useSig (by omega) hcut_16384 hα hm0 hnz hn40
  ·
    by_cases hcut_32768 : idx < 32768
    · exact kill_900_sub_1 idx α useSig (by omega) hcut_32768 hα hm0 hnz hn40
    ·
      by_cases hcut_49152 : idx < 49152
      · exact kill_900_sub_2 idx α useSig (by omega) hcut_49152 hα hm0 hnz hn40
      ·
        exact kill_900_sub_3 idx α useSig (by omega) (by omega) hα hm0 hnz hn40

private theorem kill_900_slice_1
    (hS : APN8X21Orbit0x900Reduction.SliceHit900 APN8X21Orbit0x900Reduction.evalSliceQ_1) : False := by
  rcases hS with ⟨idx, α, useSig, hidx, hα, hm0, hnz, hn40⟩
  by_cases hcut_16384 : idx < 16384
  · exact kill_900_sub_4 idx α useSig (by omega) hcut_16384 hα hm0 hnz hn40
  ·
    by_cases hcut_32768 : idx < 32768
    · exact kill_900_sub_5 idx α useSig (by omega) hcut_32768 hα hm0 hnz hn40
    ·
      by_cases hcut_49152 : idx < 49152
      · exact kill_900_sub_6 idx α useSig (by omega) hcut_49152 hα hm0 hnz hn40
      ·
        exact kill_900_sub_7 idx α useSig (by omega) (by omega) hα hm0 hnz hn40

private theorem kill_900_slice_2
    (hS : APN8X21Orbit0x900Reduction.SliceHit900 APN8X21Orbit0x900Reduction.evalSliceQ_2) : False := by
  rcases hS with ⟨idx, α, useSig, hidx, hα, hm0, hnz, hn40⟩
  by_cases hcut_16384 : idx < 16384
  · exact kill_900_sub_8 idx α useSig (by omega) hcut_16384 hα hm0 hnz hn40
  ·
    by_cases hcut_32768 : idx < 32768
    · exact kill_900_sub_9 idx α useSig (by omega) hcut_32768 hα hm0 hnz hn40
    ·
      by_cases hcut_49152 : idx < 49152
      · exact kill_900_sub_10 idx α useSig (by omega) hcut_49152 hα hm0 hnz hn40
      ·
        exact kill_900_sub_11 idx α useSig (by omega) (by omega) hα hm0 hnz hn40

private theorem kill_900_slice_3
    (hS : APN8X21Orbit0x900Reduction.SliceHit900 APN8X21Orbit0x900Reduction.evalSliceQ_3) : False := by
  rcases hS with ⟨idx, α, useSig, hidx, hα, hm0, hnz, hn40⟩
  by_cases hcut_16384 : idx < 16384
  · exact kill_900_sub_12 idx α useSig (by omega) hcut_16384 hα hm0 hnz hn40
  ·
    by_cases hcut_32768 : idx < 32768
    · exact kill_900_sub_13 idx α useSig (by omega) hcut_32768 hα hm0 hnz hn40
    ·
      by_cases hcut_49152 : idx < 49152
      · exact kill_900_sub_14 idx α useSig (by omega) hcut_49152 hα hm0 hnz hn40
      ·
        exact kill_900_sub_15 idx α useSig (by omega) (by omega) hα hm0 hnz hn40

private theorem kill_900_slice_4
    (hS : APN8X21Orbit0x900Reduction.SliceHit900 APN8X21Orbit0x900Reduction.evalSliceQ_4) : False := by
  rcases hS with ⟨idx, α, useSig, hidx, hα, hm0, hnz, hn40⟩
  by_cases hcut_16384 : idx < 16384
  · exact kill_900_sub_16 idx α useSig (by omega) hcut_16384 hα hm0 hnz hn40
  ·
    by_cases hcut_32768 : idx < 32768
    · exact kill_900_sub_17 idx α useSig (by omega) hcut_32768 hα hm0 hnz hn40
    ·
      by_cases hcut_49152 : idx < 49152
      · exact kill_900_sub_18 idx α useSig (by omega) hcut_49152 hα hm0 hnz hn40
      ·
        exact kill_900_sub_19 idx α useSig (by omega) (by omega) hα hm0 hnz hn40

private theorem kill_900_slice_5
    (hS : APN8X21Orbit0x900Reduction.SliceHit900 APN8X21Orbit0x900Reduction.evalSliceQ_5) : False := by
  rcases hS with ⟨idx, α, useSig, hidx, hα, hm0, hnz, hn40⟩
  by_cases hcut_16384 : idx < 16384
  · exact kill_900_sub_20 idx α useSig (by omega) hcut_16384 hα hm0 hnz hn40
  ·
    by_cases hcut_32768 : idx < 32768
    · exact kill_900_sub_21 idx α useSig (by omega) hcut_32768 hα hm0 hnz hn40
    ·
      by_cases hcut_49152 : idx < 49152
      · exact kill_900_sub_22 idx α useSig (by omega) hcut_49152 hα hm0 hnz hn40
      ·
        exact kill_900_sub_23 idx α useSig (by omega) (by omega) hα hm0 hnz hn40

private theorem kill_900_slice_6
    (hS : APN8X21Orbit0x900Reduction.SliceHit900 APN8X21Orbit0x900Reduction.evalSliceQ_6) : False := by
  rcases hS with ⟨idx, α, useSig, hidx, hα, hm0, hnz, hn40⟩
  by_cases hcut_16384 : idx < 16384
  · exact kill_900_sub_24 idx α useSig (by omega) hcut_16384 hα hm0 hnz hn40
  ·
    by_cases hcut_24576 : idx < 24576
    · exact kill_900_sub_25 idx α useSig (by omega) hcut_24576 hα hm0 hnz hn40
    ·
      by_cases hcut_32768 : idx < 32768
      · exact kill_900_sub_26 idx α useSig (by omega) hcut_32768 hα hm0 hnz hn40
      ·
        by_cases hcut_49152 : idx < 49152
        · exact kill_900_sub_27 idx α useSig (by omega) hcut_49152 hα hm0 hnz hn40
        ·
          by_cases hcut_57344 : idx < 57344
          · exact kill_900_sub_28 idx α useSig (by omega) hcut_57344 hα hm0 hnz hn40
          ·
            exact kill_900_sub_29 idx α useSig (by omega) (by omega) hα hm0 hnz hn40

private theorem kill_900_slice_7
    (hS : APN8X21Orbit0x900Reduction.SliceHit900 APN8X21Orbit0x900Reduction.evalSliceQ_7) : False := by
  rcases hS with ⟨idx, α, useSig, hidx, hα, hm0, hnz, hn40⟩
  by_cases hcut_16384 : idx < 16384
  · exact kill_900_sub_30 idx α useSig (by omega) hcut_16384 hα hm0 hnz hn40
  ·
    by_cases hcut_32768 : idx < 32768
    · exact kill_900_sub_31 idx α useSig (by omega) hcut_32768 hα hm0 hnz hn40
    ·
      by_cases hcut_49152 : idx < 49152
      · exact kill_900_sub_32 idx α useSig (by omega) hcut_49152 hα hm0 hnz hn40
      ·
        exact kill_900_sub_33 idx α useSig (by omega) (by omega) hα hm0 hnz hn40

theorem orbit_0x900_complete_unconditional_exclusion
    (a0 a1 a2 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256)
    (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (hzf : ∀ k, k < 85 → PH60 a0 a1 a2 0 OMEGA2 a5 a6 a7 (mu85 k) ≠ 0)
    (hM0 : cntM0 a0 a1 a2 0 OMEGA2 a5 a6 a7 ≥ 39)
    (hN40 : cntN40nz a0 a1 a2 0 OMEGA2 a5 a6 a7 ≤ 42) :
    False := by
  unfold OMEGA2 at hzf hM0 hN40
  let c : APN8X21Orbit0x900Reduction.Coeff60 := ⟨a0, a1, a2, 0, 215, a5, a6, a7⟩
  have h215f : APN8X21Orbit0x900Reduction.isF16 215 = true := by decide
  have hcv : c.valid := ⟨h0, h1, h2, show 0 < 256 by omega, h215f, h5, h6, h7⟩
  have hzf' : ∀ k, k < 85 → c.ph (APN8X21Orbit0x900Reduction.mu85 k) ≠ 0 := by
    intro k hk; have h := hzf k hk
    rw [mu85_eq_34C k, PH60_eq_34C a0 a1 a2 0 215 a5 a6 a7 _ h0 h1 h2 (by omega) (by omega) h5 h6 h7 (APN8X21LGWPhiAndGL44.mu85_lt256 k)] at h
    exact h
  have hM0' : APN8X21Orbit0x900Reduction.cntM0 a0 a1 a2 0 215 a5 a6 a7 ≥ 39 := by
    rw [cntM0_eq_34C a0 a1 a2 0 215 a5 a6 a7 h0 h1 h2 (by omega) (by omega) h5 h6 h7] at hM0
    have hcongr : APN8X21LGWPhiAndGL44.cntM0 a0 a1 a2 0 215 a5 a6 a7 =
                  APN8X21Orbit0x900Reduction.cntM0 a0 a1 a2 0 215 a5 a6 a7 := by
      unfold APN8X21LGWPhiAndGL44.cntM0 APN8X21Orbit0x900Reduction.cntM0
      rw [sumNat_34C_36M]
      have hfn : ∀ b, (if b == 0 then 0 else if APN8X21LGWPhiAndGL44.wtH_PH a0 a1 a2 0 215 a5 a6 a7 b == 0 then 1 else 0) =
                      (if b == 0 then 0 else if APN8X21Orbit0x900Reduction.wtH_PH a0 a1 a2 0 215 a5 a6 a7 b == 0 then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21LGWPhiAndGL44.wtH_PH a0 a1 a2 0 215 a5 a6 a7 b = APN8X21Orbit0x900Reduction.wtH_PH a0 a1 a2 0 215 a5 a6 a7 b := by
            unfold APN8X21LGWPhiAndGL44.wtH_PH APN8X21Orbit0x900Reduction.wtH_PH
            exact sumFin_34C_36M 85 _
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]
      rw [funext hfn]
    rw [← hcongr]; exact hM0
  have hN40' : APN8X21Orbit0x900Reduction.cntN40nz a0 a1 a2 0 215 a5 a6 a7 ≤ 42 := by
    rw [cntN40nz_eq_34C a0 a1 a2 0 215 a5 a6 a7 h0 h1 h2 (by omega) (by omega) h5 h6 h7] at hN40
    have hcongr : APN8X21LGWPhiAndGL44.cntN40nz a0 a1 a2 0 215 a5 a6 a7 =
                  APN8X21Orbit0x900Reduction.cntN40nz a0 a1 a2 0 215 a5 a6 a7 := by
      unfold APN8X21LGWPhiAndGL44.cntN40nz APN8X21Orbit0x900Reduction.cntN40nz
      rw [sumNat_34C_36M]
      have hfn : ∀ b, (if b == 0 then 0 else if (APN8X21LGWPhiAndGL44.wt85_PH a0 a1 a2 0 215 a5 a6 a7 b == 40) && !APN8X21LGWPhiAndGL44.isZlamB a0 a1 a2 0 215 a5 a6 a7 b then 1 else 0) =
                      (if b == 0 then 0 else if (APN8X21Orbit0x900Reduction.wt85_PH a0 a1 a2 0 215 a5 a6 a7 b == 40) && !APN8X21Orbit0x900Reduction.isZlamB a0 a1 a2 0 215 a5 a6 a7 b then 1 else 0) := by
        intro b; by_cases hbz : b = 0
        · subst hbz; simp only [beq_self_eq_true, ↓reduceIte]
        · have hw : APN8X21LGWPhiAndGL44.wt85_PH a0 a1 a2 0 215 a5 a6 a7 b = APN8X21Orbit0x900Reduction.wt85_PH a0 a1 a2 0 215 a5 a6 a7 b := by
            unfold APN8X21LGWPhiAndGL44.wt85_PH APN8X21Orbit0x900Reduction.wt85_PH
            exact sumFin_34C_36M 85 _
          have hbnz : (b == 0) = false := beq_false_of_ne hbz; simp only [hbnz, Bool.false_eq_true, ↓reduceIte]; rw [hw]; rfl
      rw [funext hfn]
    rw [← hcongr]; exact hN40
  rcases APN8X21Orbit0x900Reduction.x21_orbit_0x900_reduces_to_8_certified_slices c hcv ⟨rfl, rfl⟩ hzf' hM0' hN40' with
    hS0 | hS1 | hS2 | hS3 | hS4 | hS5 | hS6 | hS7
  · exact kill_900_slice_0 hS0
  · exact kill_900_slice_1 hS1
  · exact kill_900_slice_2 hS2
  · exact kill_900_slice_3 hS3
  · exact kill_900_slice_4 hS4
  · exact kill_900_slice_5 hS5
  · exact kill_900_slice_6 hS6
  · exact kill_900_slice_7 hS7

theorem no_8bit_x21_60d_core_apn_bijection
    (a0 a1 a2 a3 a4 a5 a6 a7 N64 N192 zE : Nat)
    (hv : Valid60 a0 a1 a2 a3 a4 a5 a6 a7)
    (hzf : ∀ k, k < 85 → PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k) ≠ 0)
    (hScore : scorePH a0 a1 a2 a3 a4 a5 a6 a7 ≥ 170)
    (hDiffLB : 170 + N64 ≤ N192)
    (hDiffUB : N192 ≤ N64 + zlamCount a0 a1 a2 a3 a4 a5 a6 a7 + zE)
    (hOWL : zE ≤ 139) :
    False := by
  by_cases hg0 : a3 = 0 ∧ a4 = 0
  · rcases hg0 with ⟨rfl, rfl⟩
    rcases hv with ⟨h0, h1, h2, _, _, h5, h6, h7⟩
    -- When (a3, a4) = (0, 0), LG(0, 0, u) = 0, so zero-free PH60 forces zlamCount = 0!
    have hzl0 : zlamCount a0 a1 a2 0 0 a5 a6 a7 = 0 := by
      rw [zlamCount_eq_34C a0 a1 a2 0 0 a5 a6 a7 h0 h1 h2 (by omega) (by omega) h5 h6 h7]
      have hzero : ∀ n, (∀ k, k < n →
          (if APN8X21LGWPhiAndGL44.isZlam a0 a1 a2 0 0 a5 a6 a7 1 k then 1 else 0) +
          (if APN8X21LGWPhiAndGL44.isZlam a0 a1 a2 0 0 a5 a6 a7 214 k then 1 else 0) +
          (if APN8X21LGWPhiAndGL44.isZlam a0 a1 a2 0 0 a5 a6 a7 215 k then 1 else 0) = 0) →
          APN8X21LGWPhiAndGL44.sumFin n (fun k =>
            (if APN8X21LGWPhiAndGL44.isZlam a0 a1 a2 0 0 a5 a6 a7 1 k then 1 else 0) +
            (if APN8X21LGWPhiAndGL44.isZlam a0 a1 a2 0 0 a5 a6 a7 214 k then 1 else 0) +
            (if APN8X21LGWPhiAndGL44.isZlam a0 a1 a2 0 0 a5 a6 a7 215 k then 1 else 0)) = 0 := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro h; simp only [APN8X21LGWPhiAndGL44.sumFin]; rw [ih (fun k hk => h k (by omega)), h n (by omega)]
      apply hzero 85; intro k hk
      have hnz := hzf k hk
      rw [mu85_eq_34C k, PH60_eq_34C a0 a1 a2 0 0 a5 a6 a7 _ h0 h1 h2 (by omega) (by omega) h5 h6 h7 (APN8X21LGWPhiAndGL44.mu85_lt256 k)] at hnz
      have hlg0 : APN8X21LGWPhiAndGL44.LG 0 0 (APN8X21LGWPhiAndGL44.mu85 k) = 0 := by
        unfold APN8X21LGWPhiAndGL44.LG; simp [APN8X21LGWPhiAndGL44.powFast, APN8X21LGWPhiAndGL44.mulFast]
      have hz1 : APN8X21LGWPhiAndGL44.isZlam a0 a1 a2 0 0 a5 a6 a7 1 k = false := by
        unfold APN8X21LGWPhiAndGL44.isZlam; dsimp only; rw [hlg0]
        have hm0 : APN8X21LGWPhiAndGL44.mulFast 1 0 = 0 := rfl
        rw [hm0]; exact beq_false_of_ne hnz
      have hz2 : APN8X21LGWPhiAndGL44.isZlam a0 a1 a2 0 0 a5 a6 a7 214 k = false := by
        unfold APN8X21LGWPhiAndGL44.isZlam; dsimp only; rw [hlg0]
        have hm0 : APN8X21LGWPhiAndGL44.mulFast 214 0 = 0 := rfl
        rw [hm0]; exact beq_false_of_ne hnz
      have hz3 : APN8X21LGWPhiAndGL44.isZlam a0 a1 a2 0 0 a5 a6 a7 215 k = false := by
        unfold APN8X21LGWPhiAndGL44.isZlam; dsimp only; rw [hlg0]
        have hm0 : APN8X21LGWPhiAndGL44.mulFast 215 0 = 0 := rfl
        rw [hm0]; exact beq_false_of_ne hnz
      simp [hz1, hz2, hz3]
    -- Immediately contradicts 170 + N64 ≤ N192 ≤ N64 + 0 + 139!
    omega
  · rcases rk4_slack_bounds_and_gl44_two_orbit_collapse
        a0 a1 a2 a3 a4 a5 a6 a7 N64 N192 zE hv hg0 hzf hScore hDiffLB hDiffUB hOWL with
      ⟨b0, b1, b2, b3, b4, b5, b6, b7, ⟨hb0, hb1, hb2, _, _, hb5, hb6, hb7⟩, horb, hzf2, _, _, hm0, hn40⟩
    rcases horb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact orbit_0x100_complete_unconditional_exclusion b0 b1 b2 b5 b6 b7 hb0 hb1 hb2 hb5 hb6 hb7 hzf2 hm0
    · exact orbit_0x900_complete_unconditional_exclusion b0 b1 b2 b5 b6 b7 hb0 hb1 hb2 hb5 hb6 hb7 hzf2 hm0 hn40

end APN8X21Challenge

