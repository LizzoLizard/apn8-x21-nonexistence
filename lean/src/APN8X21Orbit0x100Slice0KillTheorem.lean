/-!
# 8-Bit Big APN (Boss #2): Unconditional Kill of `0x100` Canonical Slice #0
Triple `(1, 2, 9)`, dim `17`, half `0` (`16 × 4,096 = 65,536` leaves).

Standalone pure-`Init` Lean 4.15.0:
  ZERO Mathlib, ZERO imports, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
  ZERO `set_option`, ZERO custom axioms.
-/

namespace APN8X21Orbit0x100Slice0Kill


def strict {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

theorem strict_eq {α : Type} (x : Nat) (k : Nat → α) : strict x k = k x := by
  cases x <;> rfl

def allPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, base, f => f base
  | d + 1, base, f => allPow2 d base f && allPow2 d (base + (1 <<< d)) f

theorem allPow2_spec : ∀ d base f, allPow2 d base f = true →
    ∀ x, base ≤ x → x < base + (1 <<< d) → f x = true
  | 0, base, f, h, x, h1, h2 => by
    have : 1 <<< 0 = 1 := rfl
    have hx : x = base := by omega
    subst hx; exact h
  | d + 1, base, f, h, x, h1, h2 => by
    simp only [allPow2, Bool.and_eq_true] at h
    have hsh : 1 <<< (d + 1) = (1 <<< d) + (1 <<< d) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    by_cases hlt : x < base + (1 <<< d)
    · exact allPow2_spec d base f h.1 x h1 hlt
    · exact allPow2_spec d (base + (1 <<< d)) f h.2 x (by omega) (by omega)

theorem all256_spec (f : Nat → Bool) (h : allPow2 8 0 f = true) (x : Nat) (hx : x < 256) : f x = true :=
  allPow2_spec 8 0 f h x (Nat.zero_le _) (by simpa using hx)

def pop8 (b : Nat) : Nat :=
  (b &&& 1) + ((b >>> 1) &&& 1) + ((b >>> 2) &&& 1) + ((b >>> 3) &&& 1) +
  ((b >>> 4) &&& 1) + ((b >>> 5) &&& 1) + ((b >>> 6) &&& 1) + ((b >>> 7) &&& 1)

def repByte (byte : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => byte + 256 * repByte byte k

def popBytes : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => pop8 (m &&& 0xff) + popBytes k (m >>> 8)

def M1_256 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
def M2_256 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
def M4_256 : Nat := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def MUL_256 : Nat := 0x0101010101010101010101010101010101010101010101010101010101010101

theorem m1_eq : M1_256 = repByte 0x55 32 := by decide
theorem m2_eq : M2_256 = repByte 0x33 32 := by decide
theorem m4_eq : M4_256 = repByte 0x0f 32 := by decide
theorem mul_eq : MUL_256 = repByte 0x01 32 := by decide

@[inline] def pop255S (m : Nat) : Nat :=
  strict ((m &&& M1_256) + ((m >>> 1) &&& M1_256)) fun x1 =>
  strict ((x1 &&& M2_256) + ((x1 >>> 2) &&& M2_256)) fun x2 =>
  strict ((x2 + (x2 >>> 4)) &&& M4_256) fun x3 =>
  ((x3 * MUL_256) >>> 248) &&& 0xff

private theorem and_pow2_sub_one (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  cases decide (i < k) <;> simp

private theorem testBit_byte_cons (a hi i : Nat) (ha : a < 256) :
    (a + 256 * hi).testBit i = if i < 8 then a.testBit i else hi.testBit (i - 8) := by
  by_cases h8 : i < 8
  · simp only [h8, ↓reduceIte]
    have h2 : 256 = 2 ^ i * (2 * 2 ^ (7 - i)) := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]
      have : i.succ + (7 - i) = 8 := by omega
      rw [this]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : (a + 256 * hi) / 2 ^ i = a / 2 ^ i + 2 * (2 ^ (7 - i) * hi) := by
      have hre : a + 256 * hi = a + 2 ^ i * (2 * (2 ^ (7 - i) * hi)) := by rw [h2]; ac_rfl
      rw [hre, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    rw [hdiv, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
  · simp only [h8, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hi_eq : i = 8 + (i - 8) := by omega
    conv => lhs; rw [hi_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    rw [show (2 : Nat) ^ 8 = 256 from rfl, Nat.add_mul_div_left _ _ (by omega : 0 < 256), Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem and_byte_cons (a hi m0 mhi : Nat) (ha : a < 256) (hm0 : m0 < 256) :
    (a + 256 * hi) &&& (m0 + 256 * mhi) = (a &&& m0) + 256 * (hi &&& mhi) := by
  have hlt : a &&& m0 < 256 := Nat.lt_of_le_of_lt Nat.and_le_left ha
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, testBit_byte_cons a hi i ha, testBit_byte_cons m0 mhi i hm0, testBit_byte_cons _ _ i hlt]
  by_cases h8 : i < 8 <;> simp [h8, Nat.testBit_and]

private theorem shr_and_byte_cons (s a hi m0 mhi : Nat) (hs : s < 8) (ha : a < 256) (hm0 : m0 < 1 <<< (8 - s)) :
    ((a + 256 * hi) >>> s) &&& (m0 + 256 * mhi) = ((a >>> s) &&& m0) + 256 * ((hi >>> s) &&& mhi) := by
  have hm0_256 : m0 < 256 := by
    have h1 : 1 <<< (8 - s) = 2 ^ (8 - s) := by simp [Nat.shiftLeft_eq]
    have h2 : 2 ^ (8 - s) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (2 : Nat) ^ 8 = 256 := rfl; omega
  have hlt : (a >>> s) &&& m0 < 256 := Nat.lt_of_le_of_lt Nat.and_le_right hm0_256
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_byte_cons m0 mhi i hm0_256,
      testBit_byte_cons _ _ i hlt, testBit_byte_cons a hi (s + i) ha]
  by_cases h8 : i < 8
  · simp only [h8, ↓reduceIte, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hsi : s + i < 8
    · simp [hsi]
    · simp only [hsi, ↓reduceIte]
      have hm0_bit : m0.testBit i = false := by
        apply Nat.testBit_lt_two_pow
        have h1 : 1 <<< (8 - s) = 2 ^ (8 - s) := by simp [Nat.shiftLeft_eq]
        have h2 : 2 ^ (8 - s) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega
      simp [hm0_bit]
  · simp only [h8, ↓reduceIte, Nat.testBit_and, Nat.testBit_shiftRight]
    have hsi : ¬(s + i < 8) := by omega
    have hsub : s + i - 8 = s + (i - 8) := by omega
    simp [hsi, hsub]

private theorem add_shr4_and_byte_cons (a hi mhi : Nat) (ha : a ≤ 0x44) (hhi : hi % 16 ≤ 4) :
    ((a + 256 * hi) + ((a + 256 * hi) >>> 4)) &&& (0x0f + 256 * mhi) =
    ((a + (a >>> 4)) &&& 0x0f) + 256 * ((hi + (hi >>> 4)) &&& mhi) := by
  have hshr4 : (a + 256 * hi) >>> 4 = (a >>> 4) + 16 * (hi % 16) + 256 * (hi >>> 4) := by
    simp only [Nat.shiftRight_eq_div_pow]; rw [show (2 : Nat) ^ 4 = 16 from rfl]; omega
  have ha4 : a >>> 4 ≤ 4 := by simp only [Nat.shiftRight_eq_div_pow]; rw [show (2:Nat)^4 = 16 from rfl]; omega
  have hlo_lt : a + (a >>> 4) + 16 * (hi % 16) < 256 := by omega
  have hsum : (a + 256 * hi) + ((a + 256 * hi) >>> 4) =
      (a + (a >>> 4) + 16 * (hi % 16)) + 256 * (hi + (hi >>> 4)) := by rw [hshr4]; omega
  rw [hsum, and_byte_cons _ _ 0x0f mhi hlo_lt (by omega)]; congr 1
  have h15 : ∀ x, x &&& 0x0f = x % 16 := fun x => by rw [show (0x0f : Nat) = 2 ^ 4 - 1 from rfl, and_pow2_sub_one]
  rw [h15, h15]; omega

private theorem swar_byte_ok :
    allPow2 8 0 (fun b =>
      let x1 := (b &&& 0x55) + ((b >>> 1) &&& 0x55)
      let x2 := (x1 &&& 0x33) + ((x1 >>> 2) &&& 0x33)
      let x3 := (x2 + (x2 >>> 4)) &&& 0x0f
      (x1 < 256) && (x2 ≤ 0x44) && (x2 % 16 ≤ 4) && (x3 == pop8 b) && (pop8 b ≤ 8)) = true := by
  decide

private def packPopBytes : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => pop8 (m &&& 0xff) + 256 * packPopBytes k (m >>> 8)

private theorem swar_x3_bytes :
    ∀ k m, m < 256 ^ k →
      let x1 := (m &&& repByte 0x55 k) + ((m >>> 1) &&& repByte 0x55 k)
      let x2 := (x1 &&& repByte 0x33 k) + ((x1 >>> 2) &&& repByte 0x33 k)
      ((x2 + (x2 >>> 4)) &&& repByte 0x0f k) = packPopBytes k m ∧
      x2 % 16 ≤ 4 := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by simpa using hm
    subst hm0; simp [repByte, packPopBytes]
  | succ k ih =>
    intro m hm
    have hsplit : m = (m &&& 0xff) + 256 * (m >>> 8) := by
      rw [show (0xff : Nat) = 2 ^ 8 - 1 from rfl, and_pow2_sub_one, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 8 = 256 from rfl]
      exact (Nat.mod_add_div m 256).symm
    have hhi_lt : m >>> 8 < 256 ^ k := by
      rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 8 = 256 from rfl, Nat.div_lt_iff_lt_mul (by omega : 0 < 256)]
      rw [Nat.pow_succ] at hm; exact hm
    have ha : m &&& 0xff < 256 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hbyte := all256_spec _ swar_byte_ok (m &&& 0xff) ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbyte
    have hih := ih (m >>> 8) hhi_lt
    dsimp only at hih ⊢
    let a := m &&& 0xff
    let hi := m >>> 8
    have hx1 : (m &&& repByte 0x55 (k + 1)) + ((m >>> 1) &&& repByte 0x55 (k + 1)) =
               ((a &&& 0x55) + ((a >>> 1) &&& 0x55)) +
               256 * ((hi &&& repByte 0x55 k) + ((hi >>> 1) &&& repByte 0x55 k)) := by
      have hrep55 : repByte 0x55 (k + 1) = 0x55 + 256 * repByte 0x55 k := rfl
      rw [hrep55]
      have h1 := and_byte_cons a hi 0x55 (repByte 0x55 k) ha (by omega)
      have h2 := shr_and_byte_cons 1 a hi 0x55 (repByte 0x55 k) (by omega) ha (by decide)
      dsimp only [a, hi] at h1 h2 ⊢
      rw [← hsplit] at h1 h2
      rw [h1, h2]; omega
    have hx2 : let x1 := (m &&& repByte 0x55 (k + 1)) + ((m >>> 1) &&& repByte 0x55 (k + 1))
               (x1 &&& repByte 0x33 (k + 1)) + ((x1 >>> 2) &&& repByte 0x33 (k + 1)) =
               (((a &&& 0x55) + ((a >>> 1) &&& 0x55)) &&& 0x33) +
                 ((((a &&& 0x55) + ((a >>> 1) &&& 0x55)) >>> 2) &&& 0x33) +
               256 * ((((hi &&& repByte 0x55 k) + ((hi >>> 1) &&& repByte 0x55 k)) &&& repByte 0x33 k) +
                      ((((hi &&& repByte 0x55 k) + ((hi >>> 1) &&& repByte 0x55 k)) >>> 2) &&& repByte 0x33 k)) := by
      dsimp only; rw [hx1]
      have hrep33 : repByte 0x33 (k + 1) = 0x33 + 256 * repByte 0x33 k := rfl
      rw [hrep33]
      rw [and_byte_cons _ _ 0x33 (repByte 0x33 k) hbyte.1.1.1.1 (by omega),
          shr_and_byte_cons 2 _ _ 0x33 (repByte 0x33 k) (by omega) hbyte.1.1.1.1 (by decide)]
      dsimp only [a, hi]; omega
    dsimp only at hx2 ⊢
    rw [hx2]; constructor
    · have hrep0f : repByte 0x0f (k + 1) = 0x0f + 256 * repByte 0x0f k := rfl
      have hpk : packPopBytes (k + 1) m = pop8 a + 256 * packPopBytes k hi := rfl
      dsimp only [a, hi] at hpk ⊢
      rw [hrep0f, hpk, add_shr4_and_byte_cons _ _ _ hbyte.1.1.1.2 hih.2, hbyte.1.2, hih.1]
    · have hmod := hbyte.1.1.2; dsimp only [a, hi]; omega

private theorem popBytes_le : ∀ k m, popBytes k m ≤ 8 * k
  | 0, _ => by simp [popBytes]
  | k + 1, m => by
    unfold popBytes
    have ha : m &&& 0xff < 256 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hbyte := all256_spec _ swar_byte_ok (m &&& 0xff) ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbyte
    have ih := popBytes_le k (m >>> 8); omega

private theorem repByte1_add_pow (k : Nat) : repByte 1 (k + 1) = repByte 1 k + 256 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold repByte
    rw [ih, Nat.mul_add, Nat.pow_succ]
    have : 256 * 256 ^ k = 256 ^ k * 256 := Nat.mul_comm _ _
    rw [this]; omega

private theorem mul_255_repByte1 (k : Nat) : 255 * repByte 1 k + 1 = 256 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold repByte
    rw [Nat.pow_succ]; omega

private theorem packPop_mul_rep1 :
    ∀ k m, ∃ lo hi,
      lo ≤ popBytes (k + 1) m * repByte 1 k ∧
      packPopBytes (k + 1) m * repByte 1 (k + 1) =
        lo + 256 ^ k * (popBytes (k + 1) m + 256 * hi) := by
  intro k
  induction k with
  | zero =>
    intro m
    refine ⟨0, 0, by simp [repByte], ?_⟩
    simp [packPopBytes, popBytes, repByte]
  | succ k ih =>
    intro m
    rcases ih (m >>> 8) with ⟨loP, hiP, hloP, hmulP⟩
    have hrep : repByte 1 (k + 2) = repByte 1 (k + 1) + 256 ^ (k + 1) := repByte1_add_pow (k + 1)
    let p0 := pop8 (m &&& 0xff)
    let P := packPopBytes (k + 1) (m >>> 8)
    let SP := popBytes (k + 1) (m >>> 8)
    refine ⟨p0 * repByte 1 (k + 1) + 256 * loP, hiP + P, ?_, ?_⟩
    · have h1 : 256 * loP ≤ SP * (256 * repByte 1 k) := by
        have := Nat.mul_le_mul_left 256 hloP
        calc 256 * loP ≤ 256 * (SP * repByte 1 k) := this
          _ = SP * (256 * repByte 1 k) := by ac_rfl
      have h2 : 256 * repByte 1 k ≤ repByte 1 (k + 1) := by
        have hdef : repByte 1 (k + 1) = 1 + 256 * repByte 1 k := rfl; omega
      have h3 : 256 * loP ≤ SP * repByte 1 (k + 1) := Nat.le_trans h1 (Nat.mul_le_mul_left SP h2)
      have hsum : popBytes (k + 2) m = p0 + SP := rfl
      rw [hsum, Nat.add_mul]
      exact Nat.add_le_add_left h3 _
    · have hpk : packPopBytes (k + 2) m = p0 + 256 * P := rfl
      have hpb : popBytes (k + 2) m = p0 + SP := rfl
      rw [hpk, hpb, Nat.add_mul]
      have ht1 : p0 * repByte 1 (k + 2) = p0 * repByte 1 (k + 1) + 256 ^ (k + 1) * p0 := by
        rw [hrep, Nat.mul_add, Nat.mul_comm p0 (256 ^ (k + 1))]
      have ht2 : 256 * P * repByte 1 (k + 2) =
          256 * loP + 256 ^ (k + 1) * (SP + 256 * (hiP + P)) := by
        rw [hrep, Nat.mul_add, Nat.mul_assoc 256 P (repByte 1 (k + 1)), hmulP,
            Nat.mul_add, ← Nat.mul_assoc 256 (256 ^ k),
            show 256 * 256 ^ k = 256 ^ (k + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
        have h3 : 256 * P * 256 ^ (k + 1) = 256 ^ (k + 1) * (256 * P) := by ac_rfl
        rw [h3, Nat.add_assoc, ← Nat.mul_add, Nat.mul_add 256 hiP P, Nat.add_assoc]
      rw [ht1, ht2]
      calc p0 * repByte 1 (k + 1) + 256 ^ (k + 1) * p0 +
             (256 * loP + 256 ^ (k + 1) * (SP + 256 * (hiP + P)))
          = (p0 * repByte 1 (k + 1) + 256 * loP) +
            (256 ^ (k + 1) * p0 + 256 ^ (k + 1) * (SP + 256 * (hiP + P))) := by ac_rfl
        _ = (p0 * repByte 1 (k + 1) + 256 * loP) +
            256 ^ (k + 1) * (p0 + SP + 256 * (hiP + P)) := by
            rw [← Nat.mul_add, ← Nat.add_assoc p0 SP]

theorem pop255S_eq_popBytes32 (m : Nat) (hm : m < 1 <<< 255) :
    pop255S m = popBytes 32 m := by
  have hm256 : m < 256 ^ 32 := by
    have : (1 <<< 255) < 256 ^ 32 := by decide
    omega
  have hpop_lt : popBytes 32 m < 256 := by
    have hsplit : ∀ k x, popBytes (k + 1) x = popBytes k x + pop8 ((x >>> (8 * k)) &&& 0xff) := by
      intro k
      induction k with
      | zero => intro x; simp [popBytes]
      | succ k ih =>
        intro x; unfold popBytes; rw [ih (x >>> 8)]
        have hsh : (x >>> 8) >>> (8 * k) = x >>> (8 * (k + 1)) := by
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
              Nat.div_div_eq_div_mul, ← Nat.pow_add, show 8 + 8 * k = 8 * (k + 1) by omega]
        rw [hsh]; omega
    rw [hsplit 31 m]
    have h31 := popBytes_le 31 m
    have htop_lt : (m >>> (8 * 31)) &&& 0xff < 128 := by
      have h1 : m >>> 248 < 128 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 248)]
        rw [show 128 * 2 ^ 248 = 1 <<< 255 from by decide]; exact hm
      have h2 : (m >>> 248) &&& 0xff ≤ m >>> 248 := Nat.and_le_left
      rw [show (8 * 31 : Nat) = 248 from rfl]; omega
    have hpop7 : pop8 ((m >>> (8 * 31)) &&& 0xff) ≤ 7 := by
      have hd : allPow2 7 0 (fun b => pop8 b ≤ 7) = true := by decide
      exact of_decide_eq_true (allPow2_spec 7 0 _ hd _ (Nat.zero_le _) (by simpa using htop_lt))
    omega
  unfold pop255S; simp only [strict_eq]
  rw [m1_eq, m2_eq, m4_eq, mul_eq]
  have hx3 := (swar_x3_bytes 32 m hm256).1
  rw [hx3]
  rcases packPop_mul_rep1 31 m with ⟨lo, hi, hlo_le, hmul⟩
  have hlo_lt : lo < 256 ^ 31 := by
    have h255 := mul_255_repByte1 31
    have hle2 : popBytes 32 m * repByte 1 31 ≤ 255 * repByte 1 31 := Nat.mul_le_mul_right _ (by omega)
    have h32 : (31 + 1 : Nat) = 32 := rfl
    rw [h32] at hlo_le; omega
  have h248 : (2 : Nat) ^ 248 = 256 ^ 31 := by decide
  rw [show (0xff : Nat) = 2 ^ 8 - 1 from rfl, and_pow2_sub_one, Nat.shiftRight_eq_div_pow, h248,
      hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 256 ^ 31),
      Nat.div_eq_of_lt hlo_lt, Nat.zero_add, show (2 : Nat) ^ 8 = 256 from rfl,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpop_lt]


/-! ## Section 1: Exact `GF(2^8)` (`0x11d`) Arithmetic, `Q_rest`, `PH60_from_q40_100`, `wtH_q40_100`, `M0_q40_100` -/

def EXP_PACKED : Nat := 0x8e47add86c361b83cfe9fa7db0582c160b8bcbebfbf3f7f5f47a3d90482412098a45ac562b9bc3eff9f279b259a251a653a7dde070381c0e078dc86432198241ae57a5dc6e3795c46231964babdbe3fff1f67bb3d7e5fc7e3f91c663bfd1e673b7d5e472399249aa55a452299a4da8542a158442219e4fa9da6db85c2e1785cc663397c5ec763b93c7edf87c3e1f81ce67bdd068341a0d884422118643afd9e271b65ba3dfe1fe7fb1d66bbbd3e7fdf0783c1e0f89ca65bc5e2f99c261be5fa1de6fb9d269ba5da05028140a058c46239fc1ee77b5d46a35944a259c4e279dc06030180c06038fc9ea75b45a2d984c261387cde8743a1d8040201008040201
def LOG_PACKED : Nat := 0xaf5850a8eaf4d674e8ade7e6e9d5ae4fd72c757aeb16f50b51a0a99cb05f59cb5a3eccbbb18660fbaa559d29523ba16cf66f0c7fec4917c476a47bb7d8432d1fa2416d4753393c849e5d2a14abd356f261befcdcb2978790cdcfbc955bd13f372e892023d99244117cb4b8267799a5e318fec531edde4a670d63808cf7c0700757a7f373ace5d44e2b79150a9f9b5eca3dba85fa54283a6b6e7e48c3a3b6421e404638835c13d2f1bddb968fce94d03688229110b32598e2fd30dd66628bbf06a672e44d78099ac9b9f9276a7dc2b51d458212f0da8e9335210f24e12f658a05714c08c8f869c11c81ef8d340ee064044bc7681bee33df03c61a320219010000
def TR2_PACKED : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
def TR4_ZERO_PACKED : Nat := 0x3cc3c33c00000000c33c3cc3000000003cc3c33c00000000c33c3cc3

@[inline] def expAt (i : Nat) : Nat := (EXP_PACKED >>> (8 * (i % 255))) &&& 0xff
@[inline] def logAt (a : Nat) : Nat := (LOG_PACKED >>> (8 * a)) &&& 0xff
@[inline] def mulFast (a b : Nat) : Nat :=
  if a == 0 || b == 0 then 0 else expAt (logAt a + logAt b)
@[inline] def powFast (a e : Nat) : Nat :=
  if e == 0 then 1 else if a == 0 then 0 else expAt (logAt a * e)
@[inline] def sqFast (a : Nat) : Nat := mulFast a a
@[inline] def tr2 (a : Nat) : Bool := ((TR2_PACKED >>> a) &&& 1) == 1
@[inline] def isTr4Zero (a : Nat) : Bool := ((TR4_ZERO_PACKED >>> a) &&& 1) == 1
@[inline] def tr4 (a : Nat) : Nat := a ^^^ powFast a 4 ^^^ powFast a 16 ^^^ powFast a 64
@[inline] def mu85 (k : Nat) : Nat := expAt (3 * k)

def sumFin : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

def sumNatPow2 : Nat → Nat → (Nat → Nat) → Nat
  | 0, base, f => f base
  | d + 1, base, f => sumNatPow2 d base f + sumNatPow2 d (base + (1 <<< d)) f

private theorem sumFin_le (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => unfold sumFin; have h1 := ih (fun i hi => h i (by omega)); have h2 := h n (by omega); omega

private theorem sumFin_zero_of_all (n : Nat) (f : Nat → Nat) (h : sumFin n f = 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    unfold sumFin at h
    intro i hi
    by_cases hlt : i < n
    · exact ih (by omega) i hlt
    · have : i = n := by omega
      subst this; omega

private theorem sumNatPow2_add (d base : Nat) (f g : Nat → Nat) :
    sumNatPow2 d base (fun x => f x + g x) = sumNatPow2 d base f + sumNatPow2 d base g := by
  induction d generalizing base with
  | zero => rfl
  | succ d ih => unfold sumNatPow2; rw [ih, ih]; omega

private theorem sumNatPow2_le (d base : Nat) (f g : Nat → Nat)
    (h : ∀ x, base ≤ x → x < base + (1 <<< d) → f x ≤ g x) :
    sumNatPow2 d base f ≤ sumNatPow2 d base g := by
  induction d generalizing base with
  | zero => exact h base (Nat.le_refl _) (by have : 1 <<< 0 = 1 := rfl; omega)
  | succ d ih =>
    unfold sumNatPow2
    have hsh : 1 <<< (d + 1) = (1 <<< d) + (1 <<< d) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    have h1 := ih base (fun x a b => h x a (by omega))
    have h2 := ih (base + (1 <<< d)) (fun x a b => h x (by omega) (by omega))
    omega

private theorem sumNatPow2_congr (d base : Nat) (f g : Nat → Nat)
    (h : ∀ x, base ≤ x → x < base + (1 <<< d) → f x = g x) :
    sumNatPow2 d base f = sumNatPow2 d base g := by
  have h1 := sumNatPow2_le d base f g (fun x a b => by rw [h x a b]; exact Nat.le_refl _)
  have h2 := sumNatPow2_le d base g f (fun x a b => by rw [h x a b]; exact Nat.le_refl _)
  omega

private theorem eq_of_beq {a b : Nat} (h : (a == b) = true) : a = b := beq_iff_eq.mp h

private theorem xor_lt256 {a b : Nat} (ha : a < 256) (hb : b < 256) : a ^^^ b < 256 := by
  have hlt : ∀ x, x < 256 ↔ ∀ i, 8 ≤ i → x.testBit i = false := fun x => by
    constructor
    · intro hx i hi
      apply Nat.testBit_lt_two_pow
      have : 256 ≤ 2 ^ i := by
        calc (256 : Nat) = 2 ^ 8 := rfl
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
      omega
    · intro hall
      have hmod : x % 2 ^ 8 = x := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_mod_two_pow]
        by_cases h8 : i < 8
        · simp [h8]
        · simp [h8, hall i (by omega)]
      rw [← hmod]; exact Nat.mod_lt x (by decide : 0 < 2 ^ 8)
  rw [hlt] at ha hb ⊢; intro i hi; rw [Nat.testBit_xor, ha i hi, hb i hi]; rfl

private theorem expAt_lt256 (i : Nat) : expAt i < 256 := by
  unfold expAt; have h : 0xff = 2 ^ 8 - 1 := rfl; rw [h, and_pow2_sub_one]; exact Nat.mod_lt _ (by decide)

private theorem mulFast_lt256 (a b : Nat) : mulFast a b < 256 := by
  unfold mulFast; split; · omega
  · exact expAt_lt256 _

private theorem powFast_lt256 (a e : Nat) : powFast a e < 256 := by
  unfold powFast; split; · omega
  · split; · omega
    · exact expAt_lt256 _

private theorem mulFast_2_xor_bit_all :
    allPow2 3 0 (fun bit =>
      allPow2 8 0 (fun y => mulFast 2 (y ^^^ (1 <<< bit)) == (mulFast 2 y ^^^ mulFast 2 (1 <<< bit)))) = true := by
  decide

private theorem mulFast_2_xor (x y : Nat) (hx : x < 256) (hy : y < 256) :
    mulFast 2 (x ^^^ y) = mulFast 2 x ^^^ mulFast 2 y := by
  have hbit : ∀ bit y, bit < 8 → y < 256 → mulFast 2 (y ^^^ (1 <<< bit)) = mulFast 2 y ^^^ mulFast 2 (1 <<< bit) := by
    intro bit y hb hy'
    exact eq_of_beq (all256_spec _ (allPow2_spec 3 0 _ mulFast_2_xor_bit_all bit (Nat.zero_le _) (by omega)) y hy')
  have hstep : ∀ k x y, k ≤ 8 → x < 1 <<< k → y < 256 → mulFast 2 (x ^^^ y) = mulFast 2 x ^^^ mulFast 2 y := by
    intro k; induction k with
    | zero =>
      intro x y _ hx' _
      have hx0 : x = 0 := by have : 1 <<< 0 = 1 := rfl; omega
      subst hx0; simp [mulFast]
    | succ k ih =>
      intro x y hk hx' hy'
      have hsh : 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      by_cases hlt : x < 1 <<< k
      · exact ih x y (by omega) hlt hy'
      · have hlo : x - (1 <<< k) < 1 <<< k := by omega
        have hk_lt256 : 1 <<< k < 256 := by
          match k, hk with
          | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
          | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide
        have hlo_lt256 : x - (1 <<< k) < 256 := by omega
        have hx_eq : x = (x - (1 <<< k)) ^^^ (1 <<< k) := by
          have hchk : allPow2 8 0 (fun z => allPow2 3 0 (fun b =>
            (z >= 1 <<< b) || ((z + (1 <<< b)) == (z ^^^ (1 <<< b))))) = true := by decide
          have h1 := allPow2_spec 3 0 _ (all256_spec _ hchk (x - (1 <<< k)) hlo_lt256) k (Nat.zero_le _) (by omega)
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
          rcases h1 with hge | heq; · omega
          · rw [← heq]; omega
        rw [hx_eq, Nat.xor_assoc, hbit k (x - (1 <<< k)) (by omega) hlo_lt256]
        rw [ih (x - (1 <<< k)) ((1 <<< k) ^^^ y) (by omega) hlo (xor_lt256 hk_lt256 hy')]
        rw [Nat.xor_comm (1 <<< k) y, hbit k y (by omega) hy']
        ac_rfl
  exact hstep 8 x y (Nat.le_refl _) (by simpa using hx) hy

private theorem mulFast_xor_right (a x y : Nat) (ha : a < 256) (hx : x < 256) (hy : y < 256) :
    mulFast a (x ^^^ y) = mulFast a x ^^^ mulFast a y := by
  by_cases ha0 : a = 0
  · subst ha0; simp [mulFast]
  · have hexp_eq : a = expAt (logAt a) := by
      have hd : allPow2 8 0 (fun z => (z == 0) || (z == expAt (logAt z))) = true := by decide
      have h := all256_spec _ hd a ha
      simp only [beq_false_of_ne ha0, Bool.false_or, beq_iff_eq] at h; exact h
    have hlog_lt : logAt a < 255 := by
      have hd : allPow2 8 0 (fun z => (z == 0) || (logAt z < 255)) = true := by decide
      have h := all256_spec _ hd a ha
      simp only [beq_false_of_ne ha0, Bool.false_or, decide_eq_true_eq] at h; exact h
    have hstep_exp : ∀ i z, i < 255 → z < 256 → mulFast (expAt (i + 1)) z = mulFast 2 (mulFast (expAt i) z) := by
      intro i z hi hz
      have hlog_e : ∀ j, j < 255 → logAt (expAt j) = j ∧ expAt j ≠ 0 := by
        intro j hj
        have hd : allPow2 8 0 (fun k => (k >= 255) || ((logAt (expAt k) == k) && (expAt k != 0))) = true := by decide
        have h := all256_spec _ hd j (by omega)
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
        rcases h with hge | hp; · omega
        · exact hp
      have h1 : expAt (i + 1) = expAt ((i + 1) % 255) := by unfold expAt; rw [Nat.mod_mod]
      by_cases hz0 : z = 0
      · subst hz0; simp [mulFast]
      · have he1_nz : expAt (i + 1) ≠ 0 := by rw [h1]; exact (hlog_e ((i + 1) % 255) (Nat.mod_lt _ (by omega))).2
        have hei_nz : expAt i ≠ 0 := (hlog_e i hi).2
        have hmi_eq : mulFast (expAt i) z = expAt (i + logAt z) := by
          unfold mulFast
          simp only [beq_false_of_ne hei_nz, beq_false_of_ne hz0, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          rw [(hlog_e i hi).1]
        have hmi_nz : expAt (i + logAt z) ≠ 0 := by
          have h := (hlog_e ((i + logAt z) % 255) (Nat.mod_lt _ (by omega))).2
          unfold expAt at h ⊢; simpa [Nat.mod_mod] using h
        have h2nz : (2 : Nat) ≠ 0 := by decide
        have hlog2 : logAt 2 = 1 := by decide
        rw [hmi_eq]
        unfold mulFast
        simp only [beq_false_of_ne he1_nz, beq_false_of_ne hz0,
                   beq_false_of_ne h2nz, beq_false_of_ne hmi_nz, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        rw [h1, (hlog_e ((i + 1) % 255) (Nat.mod_lt _ (by omega))).1, hlog2]
        have hlm : logAt (expAt (i + logAt z)) = (i + logAt z) % 255 := by
          have h' := (hlog_e ((i + logAt z) % 255) (Nat.mod_lt _ (by omega))).1
          unfold expAt at h' ⊢; simpa [Nat.mod_mod] using h'
        rw [hlm]; unfold expAt
        have hmod1 : ((i + 1) % 255 + logAt z) % 255 = (i + 1 + logAt z) % 255 := by omega
        have hmod2 : (1 + (i + logAt z) % 255) % 255 = (1 + (i + logAt z)) % 255 := by omega
        rw [hmod1, hmod2, show i + 1 + logAt z = 1 + (i + logAt z) by omega]
    have hind : ∀ i, i < 255 → mulFast (expAt i) (x ^^^ y) = mulFast (expAt i) x ^^^ mulFast (expAt i) y := by
      intro i; induction i with
      | zero =>
        intro _
        have h1 : expAt 0 = 1 := by decide
        have hm1 : ∀ w, w < 256 → mulFast 1 w = w := fun w hw => by
          have hd : allPow2 8 0 (fun z => mulFast 1 z == z) = true := by decide
          exact eq_of_beq (all256_spec _ hd w hw)
        rw [h1, hm1 _ (xor_lt256 hx hy), hm1 _ hx, hm1 _ hy]
      | succ i ih =>
        intro hi
        rw [hstep_exp i (x ^^^ y) (by omega) (xor_lt256 hx hy),
            hstep_exp i x (by omega) hx, hstep_exp i y (by omega) hy,
            ih (by omega), mulFast_2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)]
    rw [hexp_eq]; exact hind (logAt a) hlog_lt

private theorem mulFast_xor_left (x y b : Nat) (hx : x < 256) (hy : y < 256) (hb : b < 256) :
    mulFast (x ^^^ y) b = mulFast x b ^^^ mulFast y b := by
  have hcomm : ∀ u v, u < 256 → v < 256 → mulFast u v = mulFast v u := fun u v _ _ => by
    unfold mulFast; by_cases hu : u = 0
    · subst hu; simp
    · by_cases hv : v = 0
      · subst hv; simp
      · simp [beq_false_of_ne hu, beq_false_of_ne hv, Nat.add_comm]
  rw [hcomm (x ^^^ y) b (xor_lt256 hx hy) hb, mulFast_xor_right b x y hb hx hy, hcomm b x hb hx, hcomm b y hb hy]

private theorem powFast_pow2_xor (e x y : Nat) (he : e = 4 ∨ e = 16 ∨ e = 64) (hx : x < 256) (hy : y < 256) :
    powFast (x ^^^ y) e = powFast x e ^^^ powFast y e := by
  have hbit : ∀ k bit z, (k = 4 ∨ k = 16 ∨ k = 64) → bit < 8 → z < 256 →
      powFast (z ^^^ (1 <<< bit)) k = powFast z k ^^^ powFast (1 <<< bit) k := by
    intro k bit z hk hb hz
    have hd : allPow2 3 0 (fun b => allPow2 8 0 (fun w =>
      (powFast (w ^^^ (1 <<< b)) 4 == (powFast w 4 ^^^ powFast (1 <<< b) 4)) &&
      (powFast (w ^^^ (1 <<< b)) 16 == (powFast w 16 ^^^ powFast (1 <<< b) 16)) &&
      (powFast (w ^^^ (1 <<< b)) 64 == (powFast w 64 ^^^ powFast (1 <<< b) 64)))) = true := by decide
    have h1 := all256_spec _ (allPow2_spec 3 0 _ hd bit (Nat.zero_le _) (by omega)) z hz
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    rcases hk with rfl | rfl | rfl; exact h1.1.1; exact h1.1.2; exact h1.2
  have hstep : ∀ k x y, k ≤ 8 → x < 1 <<< k → y < 256 → powFast (x ^^^ y) e = powFast x e ^^^ powFast y e := by
    intro k; induction k with
    | zero =>
      intro x y _ hx' _
      have hx0 : x = 0 := by have : 1 <<< 0 = 1 := rfl; omega
      subst hx0; rcases he with rfl | rfl | rfl <;> simp [powFast]
    | succ k ih =>
      intro x y hk hx' hy'
      have hsh : 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      by_cases hlt : x < 1 <<< k
      · exact ih x y (by omega) hlt hy'
      · have hlo : x - (1 <<< k) < 1 <<< k := by omega
        have hk_lt256 : 1 <<< k < 256 := by
          match k, hk with
          | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
          | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide
        have hlo_lt256 : x - (1 <<< k) < 256 := by omega
        have hx_eq : x = (x - (1 <<< k)) ^^^ (1 <<< k) := by
          have hchk : allPow2 8 0 (fun z => allPow2 3 0 (fun b =>
            (z >= 1 <<< b) || ((z + (1 <<< b)) == (z ^^^ (1 <<< b))))) = true := by decide
          have h1 := allPow2_spec 3 0 _ (all256_spec _ hchk (x - (1 <<< k)) hlo_lt256) k (Nat.zero_le _) (by omega)
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
          rcases h1 with hge | heq; · omega
          · rw [← heq]; omega
        rw [hx_eq, Nat.xor_assoc, hbit e k (x - (1 <<< k)) he (by omega) hlo_lt256]
        rw [ih (x - (1 <<< k)) ((1 <<< k) ^^^ y) (by omega) hlo (xor_lt256 hk_lt256 hy')]
        rw [Nat.xor_comm (1 <<< k) y, hbit e k y he (by omega) hy']
        ac_rfl
  exact hstep 8 x y (Nat.le_refl _) (by simpa using hx) hy

private theorem tr2_xor (x y : Nat) (hx : x < 256) (hy : y < 256) :
    tr2 (x ^^^ y) = xor (tr2 x) (tr2 y) := by
  have hd : allPow2 3 0 (fun b => allPow2 8 0 (fun w =>
    tr2 (w ^^^ (1 <<< b)) == xor (tr2 w) (tr2 (1 <<< b)))) = true := by decide
  have hbit : ∀ b w, b < 8 → w < 256 → tr2 (w ^^^ (1 <<< b)) = xor (tr2 w) (tr2 (1 <<< b)) := fun b w hb hw =>
    beq_iff_eq.mp (all256_spec _ (allPow2_spec 3 0 _ hd b (Nat.zero_le _) (by omega)) w hw)
  have hstep : ∀ k x y, k ≤ 8 → x < 1 <<< k → y < 256 → tr2 (x ^^^ y) = xor (tr2 x) (tr2 y) := by
    intro k; induction k with
    | zero =>
      intro x y _ hx' _
      have hx0 : x = 0 := by have : 1 <<< 0 = 1 := rfl; omega
      subst hx0; simp only [Nat.zero_xor, show tr2 0 = false from rfl, Bool.false_xor]
    | succ k ih =>
      intro x y hk hx' hy'
      have hsh : 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      by_cases hlt : x < 1 <<< k
      · exact ih x y (by omega) hlt hy'
      · have hlo : x - (1 <<< k) < 1 <<< k := by omega
        have hk_lt256 : 1 <<< k < 256 := by
          match k, hk with
          | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
          | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide
        have hlo_lt256 : x - (1 <<< k) < 256 := by omega
        have hx_eq : x = (x - (1 <<< k)) ^^^ (1 <<< k) := by
          have hchk : allPow2 8 0 (fun z => allPow2 3 0 (fun b =>
            (z >= 1 <<< b) || ((z + (1 <<< b)) == (z ^^^ (1 <<< b))))) = true := by decide
          have h1 := allPow2_spec 3 0 _ (all256_spec _ hchk (x - (1 <<< k)) hlo_lt256) k (Nat.zero_le _) (by omega)
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
          rcases h1 with hge | heq; · omega
          · rw [← heq]; omega
        rw [hx_eq, Nat.xor_assoc, hbit k (x - (1 <<< k)) (by omega) hlo_lt256]
        rw [ih (x - (1 <<< k)) ((1 <<< k) ^^^ y) (by omega) hlo (xor_lt256 hk_lt256 hy')]
        rw [Nat.xor_comm (1 <<< k) y, hbit k y (by omega) hy']
        cases tr2 (x - (1 <<< k)) <;> cases tr2 y <;> cases tr2 (1 <<< k) <;> rfl
  exact hstep 8 x y (Nat.le_refl _) (by simpa using hx) hy

@[inline] def byteAt (q40 i : Nat) : Nat := (q40 >>> (8 * i)) &&& 0xff

@[inline] def evalQrest (q40 u : Nat) : Nat :=
  let a0 := byteAt q40 0
  let q1 := byteAt q40 1
  let a2 := byteAt q40 2
  let a5 := byteAt q40 3
  let a7 := byteAt q40 4
  mulFast a0 (powFast u 24) ^^^ mulFast (powFast a0 4) (powFast u 33) ^^^
  mulFast q1 (powFast u 6)  ^^^ mulFast (powFast q1 16) (powFast u 36) ^^^
  mulFast a2 (powFast u 48) ^^^ mulFast (powFast a2 4) (powFast u 129) ^^^
  mulFast a5 (powFast u 9)  ^^^ mulFast (powFast a5 64) (powFast u 18) ^^^
  mulFast a7 (powFast u 3)  ^^^ mulFast (powFast a7 64) (powFast u 144)

@[inline] def PH60_from_q40_100 (q40 α u : Nat) : Nat :=
  powFast u 21 ^^^ evalQrest q40 u ^^^ powFast u 72 ^^^ mulFast (tr4 (mulFast α (sqFast u))) (powFast u 4)

def wtH_q40_100 (q40 b : Nat) : Nat :=
  sumFin 85 (fun j => if isTr4Zero (mulFast (powFast b 64) (mu85 j)) && tr2 (mulFast b (evalQrest q40 (mu85 j))) then 1 else 0)

def M0_q40_100 (q40 : Nat) : Nat :=
  sumNatPow2 8 0 (fun b => if b == 0 then 0 else if wtH_q40_100 q40 b == 0 then 1 else 0)

@[inline] def scaleQ40 (c q40 : Nat) : Nat :=
  mulFast c (byteAt q40 0) |||
  (mulFast c (byteAt q40 1) <<< 8) |||
  (mulFast c (byteAt q40 2) <<< 16) |||
  (mulFast c (byteAt q40 3) <<< 24) |||
  (mulFast c (byteAt q40 4) <<< 32)

private theorem byteAt_lt256 (q i : Nat) : byteAt q i < 256 := by
  unfold byteAt; rw [show (0xff : Nat) = 2 ^ 8 - 1 from rfl, and_pow2_sub_one]; exact Nat.mod_lt _ (by decide)

private theorem byteAt_xor (q1 q2 i : Nat) : byteAt (q1 ^^^ q2) i = byteAt q1 i ^^^ byteAt q2 i := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [byteAt, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight]
  cases (0xff : Nat).testBit j <;> simp

private theorem evalQrest_lt256 (q u : Nat) : evalQrest q u < 256 := by
  unfold evalQrest
  repeat apply xor_lt256
  all_goals exact mulFast_lt256 _ _

private theorem evalQrest_xor (q1 q2 u : Nat) :
    evalQrest (q1 ^^^ q2) u = evalQrest q1 u ^^^ evalQrest q2 u := by
  unfold evalQrest
  simp only [byteAt_xor]
  have hlt := fun q i => byteAt_lt256 q i
  have hpow := fun a e => powFast_lt256 a e
  rw [mulFast_xor_left _ _ _ (hlt q1 0) (hlt q2 0) (hpow u 24),
      powFast_pow2_xor 4 _ _ (Or.inl rfl) (hlt q1 0) (hlt q2 0),
      mulFast_xor_left _ _ _ (hpow _ 4) (hpow _ 4) (hpow u 33),
      mulFast_xor_left _ _ _ (hlt q1 1) (hlt q2 1) (hpow u 6),
      powFast_pow2_xor 16 _ _ (Or.inr (Or.inl rfl)) (hlt q1 1) (hlt q2 1),
      mulFast_xor_left _ _ _ (hpow _ 16) (hpow _ 16) (hpow u 36),
      mulFast_xor_left _ _ _ (hlt q1 2) (hlt q2 2) (hpow u 48),
      powFast_pow2_xor 4 _ _ (Or.inl rfl) (hlt q1 2) (hlt q2 2),
      mulFast_xor_left _ _ _ (hpow _ 4) (hpow _ 4) (hpow u 129),
      mulFast_xor_left _ _ _ (hlt q1 3) (hlt q2 3) (hpow u 9),
      powFast_pow2_xor 64 _ _ (Or.inr (Or.inr rfl)) (hlt q1 3) (hlt q2 3),
      mulFast_xor_left _ _ _ (hpow _ 64) (hpow _ 64) (hpow u 18),
      mulFast_xor_left _ _ _ (hlt q1 4) (hlt q2 4) (hpow u 3),
      powFast_pow2_xor 64 _ _ (Or.inr (Or.inr rfl)) (hlt q1 4) (hlt q2 4),
      mulFast_xor_left _ _ _ (hpow _ 64) (hpow _ 64) (hpow u 144)]
  ac_rfl

private theorem evalQrest_zero (u : Nat) : evalQrest 0 u = 0 := by
  unfold evalQrest byteAt
  simp only [Nat.zero_shiftRight, Nat.zero_and, show powFast 0 4 = 0 from rfl,
             show powFast 0 16 = 0 from rfl, show powFast 0 64 = 0 from rfl, mulFast,
             beq_self_eq_true, Bool.true_or, ↓reduceIte, Nat.xor_zero]

/-! ## Section 2: 8-Point Syndrome Soundness, `pop255S` Connection, & `checkChunk` Tree Spec -/

def PTS8_BLK_0 : Nat := 0x3120180c090403021b1615100e0b09071f1a18160e0a040013100d08070602001d19110d070302001a110e0b06050400191413120c0907051e15120f0a090802140f0e0d070402002d1d150c090601002e2c2b1c1b13070430170e0b080302012a29272617160e02292819181007040129252422211211090000000000000000
def PTS8_BLK_1 : Nat := 0x140f0e0d0704020016100b0a090503002216120c080705041b171512100e06021e1817110e0c0a021d15110b070604032a1c1b1918090800140f0e0d070402001f1b130f09050401242018140e0a09061e1a0e0804030100120d0c0b070502001e160d0a07020100201513100e0c04001d110e09080703011611100b09060402
def PTS8_BLK_2 : Nat := 0x242018140e0a0906221a16100c0b0908231c1613110f0703271f1b1511100e0d2f21201e1d0e0d052119150f0b0a08072d2b2a1b12090603191413120c090705271b17110d0c0a091d110e09080703012622211f1e0f0e06201c1715130b070128241e1a19171607150f0e0a08050301191413120c090705171612100d0b0901
def PTS8_BLK_3 : Nat := 0x231f130d090806051b1615100e0b09072c201c1612110f0e1211100c0a070503251f1b1a1817080729251d19130f0e0b242018140e0a0906221e1c19171509031d110e0908070301251a1815131109051b120f0c07060501282418120e0d0b0a130e0d0c08060301312723221f100f07211d1c1a190a09011b1615100e0b0907
def PTS8_BLK_4 : Nat := 0x1a110e0b06050400221e18141310010024201f1d1c0d0c04150f0e0a0805030129251d19130f0e0b29282625160d04011b191614120a06001e1a0e080403010025211716141304032f21201e1d0e0d051a110e0b060504001615110f0c0a0800282718170f060300201513100e0c0400282418120e0d0b0a241d191714121004
def PTS8_BLK_5 : Nat := 0x20110c0b0a060401271f1b1511100e0d1e1a0e0804030100291d171312100f001b19170f0b0501001f1a18160e0a0400130e0d0c08060301221c1817151405041f1a18160e0a040028272415140c03001312110d0b0806042c201c1612110f0e2622211f1e0f0e063219100d0a0504032d1d1c140b080500201513100e0c0400
def PTS8_BLK_6 : Nat := 0x2726242314130b02150f0e0a080503012f21201e1d0e0d051c1a18100c0602012c221e1d1a0b0a02130e0d0c080603012c201c1612110f0e231f1915141211022a29272617160e021a14130f0d0a08062d231f1e1c1b0c032a29272617160e021e1817110e0c0a0232282423212011081f191814120f0d0b1b171512100e0602
def PTS8_BLK_7 : Nat := 0x30170e0b08030201261e1a14100f0d0c2625232213120a011b171512100e060230170e0b0803020127231d19181506051a1614110f0d05011e1817110e0c0a02211b1816140c08022622211f1e0f0e06282418120e0d0b0a201a1615131203022c291a1911080502271f1b1511100e0d29251d19130f0e0b1c14100a06050302
def PTS8_BLK_8 : Nat := 0x312723221f100f072c221e1d1a0b0a0213100d080706020028272415140c03001b191614120a0600120d0c0b070502002c291a1911080502231c1613110f0703282718170f0603001e160d0a07020100211b1816140c0802201c1715130b07011211100c0a070503231f19151412110213100d08070602001b19170f0b050100
def PTS8_BLK_9 : Nat := 0x291d171312100f00120d0c0b070502001c14100a06050302251f1b1a1817080728241e1a191716072726242314130b021d19110d070302001615110f0c0a08001b120f0c07060501201a1615131203021e160d0a070201002d1d1c140b080500221e1814131001001d19110d070302001c1a18100c0602012119150f0b0a0807
def PTS8_BLK_10 : Nat := 0x32282423212011081d15110b07060403261e1a14100f0d0c2e2c2b1c1b1307042216120c080705041f191814120f0d0b2e2c2b1c1b13070427231d1918150605251f1b1a1817080729282625160d0401231c1613110f070320110c0b0a060401241d1917141210041b120f0c070605013219100d0a050403201c1715130b0701
def PTS8_BLK_11 : Nat := 0x1211100c0a0705031312110d0b080604312723221f100f07221c18171514050425211716141304032119150f0b0a080724201f1d1c0d0c0428241e1a191716072625232213120a012216120c080705041a1614110f0d05011d15110b0706040329281918100704011a14130f0d0a080629281918100704012d231f1e1c1b0c03
def PTS8_BLK_12 : Nat := 0x16100b0a090503002d1d150c0906010032282423212011081a1614110f0d05011f191814120f0d0b2625232213120a012a1c1b19180908002d1d150c09060100271b17110d0c0a09251a1815131109052d1d1c140b080500282718170f060300291d171312100f001b191614120a0600221a16100c0b0908221e1c1917150903
def PTS8_BLK_13 : Nat := 0x171612100d0b09012d2b2a1b12090603221e1814131001001615110f0c0a08001b19170f0b05010028272415140c0300211d1c1a190a0901231f130d09080605292524222112110929252422211211092d231f1e1c1b0c031a14130f0d0a0806261e1a14100f0d0c27231d191815060516100b0a090503002a1c1b1918090800
def PTS8_BLK_14 : Nat := 0x221a16100c0b09081f1b130f090504011c14100a0605030229282625160d04011312110d0b080604231f1915141211023120180c09040302211d1c1a190a0901231f130d090806053120180c090403022c221e1d1a0b0a02221c181715140504241d191714121004201a1615131203021611100b09060402271b17110d0c0a09
def PTS8_BLK_15 : Nat := 0x171612100d0b09011e15120f0a0908021c1a18100c060201252117161413040320110c0b0a0604012c291a19110805021f1b130f09050401221e1c19171509032d2b2a1b120906031e15120f0a0908022726242314130b0224201f1d1c0d0c043219100d0a050403211b1816140c08021611100b09060402251a181513110905
@[inline] def pts8Blk (hi : Nat) : Nat :=
  if hi < 8 then
    if hi < 4 then
      if hi < 2 then (if hi == 0 then PTS8_BLK_0 else PTS8_BLK_1)
      else (if hi == 2 then PTS8_BLK_2 else PTS8_BLK_3)
    else
      if hi < 6 then (if hi == 4 then PTS8_BLK_4 else PTS8_BLK_5)
      else (if hi == 6 then PTS8_BLK_6 else PTS8_BLK_7)
  else
    if hi < 12 then
      if hi < 10 then (if hi == 8 then PTS8_BLK_8 else PTS8_BLK_9)
      else (if hi == 10 then PTS8_BLK_10 else PTS8_BLK_11)
    else
      if hi < 14 then (if hi == 12 then PTS8_BLK_12 else PTS8_BLK_13)
      else (if hi == 14 then PTS8_BLK_14 else PTS8_BLK_15)

@[inline] def pt8 (b r : Nat) : Nat :=
  (pts8Blk (b >>> 4) >>> (8 * (8 * (b &&& 15) + r))) &&& 0xff

@[inline] def synBit100 (q40 b r : Nat) : Bool :=
  tr2 (mulFast b (evalQrest q40 (mu85 (pt8 b r))))

private theorem pts8_all_in_hyperplane :
    allPow2 8 0 (fun b =>
      (b == 0) || allPow2 3 0 (fun r =>
        let k := pt8 b r
        (k < 85) && isTr4Zero (mulFast (powFast b 64) (mu85 k)))) = true := by
  decide

private theorem synBit100_xor (q1 q2 b r : Nat) (hb : b < 256) :
    synBit100 (q1 ^^^ q2) b r = xor (synBit100 q1 b r) (synBit100 q2 b r) := by
  unfold synBit100
  rw [evalQrest_xor, mulFast_xor_right b _ _ hb (evalQrest_lt256 q1 _) (evalQrest_lt256 q2 _),
      tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)]

private theorem synBit100_zero (b r : Nat) : synBit100 0 b r = false := by
  unfold synBit100; rw [evalQrest_zero]; unfold mulFast; simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte]; rfl

def MASK255 : Nat := (1 <<< 255) - 1

@[inline] def fold8 (s : Nat) : Nat :=
  strict (s ||| (s >>> 1024)) fun a =>
  strict (a ||| (a >>> 512)) fun b =>
  (b ||| (b >>> 256)) &&& MASK255

@[inline] def m0Le38 (s : Nat) : Bool :=
  strict (s ||| (s >>> 1024)) fun a =>
  strict (a ||| (a >>> 512)) fun b =>
  strict ((b ||| (b >>> 256)) &&& MASK255) fun nz =>
  pop255S nz >= 217

private theorem fold8_lt255 (s : Nat) : fold8 s < 1 <<< 255 := by
  unfold fold8; simp only [strict_eq, MASK255]
  have h1 : 1 <<< 255 = 2 ^ 255 := by simp [Nat.shiftLeft_eq]
  rw [h1, and_pow2_sub_one]; exact Nat.mod_lt _ (Nat.two_pow_pos 255)

private theorem fold8_testBit (s i : Nat) (hi : i < 255) :
    (fold8 s).testBit i =
    (s.testBit i || s.testBit (i + 256) || s.testBit (i + 512) || s.testBit (i + 768) ||
     s.testBit (i + 1024) || s.testBit (i + 1280) || s.testBit (i + 1536) || s.testBit (i + 1792)) := by
  unfold fold8 MASK255; simp only [strict_eq]
  rw [show (1 <<< 255 : Nat) = 2 ^ 255 from by simp [Nat.shiftLeft_eq]]
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.and_true,
             Nat.testBit_or, Nat.testBit_shiftRight, ← Nat.add_assoc]
  rw [show 1024 + i = i + 1024 by omega, show 512 + i = i + 512 by omega,
      show 256 + i = i + 256 by omega, show 1024 + 512 + i = i + 1536 by omega,
      show 1024 + 256 + i = i + 1280 by omega, show 512 + 256 + i = i + 768 by omega,
      show 1024 + 512 + 256 + i = i + 1792 by omega]
  cases s.testBit i <;> cases s.testBit (i + 256) <;> cases s.testBit (i + 512) <;>
  cases s.testBit (i + 768) <;> cases s.testBit (i + 1024) <;> cases s.testBit (i + 1280) <;>
  cases s.testBit (i + 1536) <;> cases s.testBit (i + 1792) <;> rfl

private theorem popBytes_eq_sumNatPow2_8 (k : Nat) :
    ∀ m base, popBytes k (m >>> base) = sumFin (8 * k) (fun i => if m.testBit (base + i) then 1 else 0) := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro m base
    unfold popBytes
    have hsh : (m >>> base) >>> 8 = m >>> (base + 8) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← Nat.pow_add]
    rw [hsh, ih m (base + 8)]
    have hpop8 : pop8 ((m >>> base) &&& 0xff) = sumFin 8 (fun i => if m.testBit (base + i) then 1 else 0) := by
      unfold pop8
      have htb : ∀ j, j < 8 → (((m >>> base) &&& 0xff) >>> j) &&& 1 = if m.testBit (base + j) then 1 else 0 := by
        intro j hj
        have h1 : (((m >>> base) &&& 0xff) >>> j).testBit 0 = m.testBit (base + j) := by
          rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_zero]
          have hff : (0xff : Nat).testBit j = true := by
            match j, hj with
            | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
            | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
          rw [hff, Bool.and_true]
        have h2 : (((m >>> base) &&& 0xff) >>> j) &&& 1 = if (((m >>> base) &&& 0xff) >>> j).testBit 0 then 1 else 0 := by
          rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm 1]
          have hlt2 : (((m >>> base) &&& 0xff) >>> j) &&& 1 < 2 := by
            rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
          have hcases : (((m >>> base) &&& 0xff) >>> j) &&& 1 = 0 ∨ (((m >>> base) &&& 0xff) >>> j) &&& 1 = 1 := by omega
          rcases hcases with h0 | h1'
          · simp [h0]
          · simp [h1']
        rw [h2, h1]
      have h0 := htb 0 (by omega); have h1 := htb 1 (by omega); have h2 := htb 2 (by omega)
      have h3 := htb 3 (by omega); have h4 := htb 4 (by omega); have h5 := htb 5 (by omega)
      have h6 := htb 6 (by omega); have h7 := htb 7 (by omega)
      rw [Nat.shiftRight_zero] at h0
      simp only [sumFin]
      rw [h0, h1, h2, h3, h4, h5, h6, h7]; omega
    rw [hpop8]
    have hsplit : ∀ a b (g : Nat → Nat), sumFin (a + b) g = sumFin a g + sumFin b (fun i => g (a + i)) := by
      intro a b g; induction b with
      | zero => simp [sumFin]
      | succ b ihb =>
        have hadd : a + (b + 1) = (a + b) + 1 := by omega
        rw [hadd]; simp only [sumFin]; rw [ihb]; omega
    have h8k : 8 * (k + 1) = 8 + 8 * k := by omega
    rw [h8k, hsplit 8 (8 * k)]
    congr 1; clear hpop8 hsplit hsh h8k
    have hcongr : ∀ n (f1 f2 : Nat → Nat), (∀ i, i < n → f1 i = f2 i) → sumFin n f1 = sumFin n f2 := by
      intro n f1 f2 h; induction n with
      | zero => rfl
      | succ n ihn => unfold sumFin; rw [ihn (fun i hi => h i (by omega)), h n (by omega)]
    apply hcongr; intro i _
    have ha : base + 8 + i = base + (8 + i) := by omega
    rw [ha]

private theorem sumFin256_eq_sumNatPow2_8 (f : Nat → Nat) :
    sumFin 256 f = sumNatPow2 8 0 f := by
  have hgen : ∀ d base, sumFin (1 <<< d) (fun i => f (base + i)) = sumNatPow2 d base f := by
    intro d; induction d with
    | zero => intro base; simp [sumFin, sumNatPow2]
    | succ d ih =>
      intro base
      have hsh : 1 <<< (d + 1) = (1 <<< d) + (1 <<< d) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      have hsplit : ∀ a b (g : Nat → Nat), sumFin (a + b) g = sumFin a g + sumFin b (fun i => g (a + i)) := by
        intro a b g; induction b with
        | zero => simp [sumFin]
        | succ b ihb =>
          have hadd : a + (b + 1) = (a + b) + 1 := by omega
          rw [hadd]; simp only [sumFin]; rw [ihb]; omega
      rw [hsh, hsplit, ih base]
      have h2 : sumFin (1 <<< d) (fun i => f (base + ((1 <<< d) + i))) = sumFin (1 <<< d) (fun i => f ((base + (1 <<< d)) + i)) := by
        have hcongr : ∀ n (f1 f2 : Nat → Nat), (∀ i, i < n → f1 i = f2 i) → sumFin n f1 = sumFin n f2 := by
          intro n f1 f2 h; induction n with | zero => rfl | succ n ihn => unfold sumFin; rw [ihn (fun i hi => h i (by omega)), h n (by omega)]
        apply hcongr; intro i _; congr 1; omega
      rw [h2, ih (base + (1 <<< d))]; rfl
  have h := hgen 8 0
  have hcongr : ∀ n (f1 f2 : Nat → Nat), (∀ i, i < n → f1 i = f2 i) → sumFin n f1 = sumFin n f2 := by
    intro n f1 f2 h; induction n with | zero => rfl | succ n ihn => unfold sumFin; rw [ihn (fun i hi => h i (by omega)), h n (by omega)]
  rw [← h]; apply hcongr; intro i _; simp

private theorem m0_add_pop255S_le_255 (q40 s : Nat)
    (hmatch : ∀ b r, 1 ≤ b → b < 256 → r < 8 → s.testBit ((b - 1) + 256 * r) = synBit100 q40 b r) :
    M0_q40_100 q40 + pop255S (fold8 s) ≤ 255 := by
  have hflt := fold8_lt255 s
  rw [pop255S_eq_popBytes32 (fold8 s) hflt]
  have hpb : popBytes 32 (fold8 s) = sumNatPow2 8 0 (fun b => if b == 0 then 0 else if (fold8 s).testBit (b - 1) then 1 else 0) := by
    have h1 := popBytes_eq_sumNatPow2_8 32 (fold8 s) 0
    rw [Nat.shiftRight_zero] at h1
    have h2 : sumFin 256 (fun i => if (fold8 s).testBit (0 + i) then 1 else 0) =
              sumFin 255 (fun i => if (fold8 s).testBit i then 1 else 0) := by
      unfold sumFin
      have h255f : (fold8 s).testBit 255 = false := by
        apply Nat.testBit_lt_two_pow; simpa [Nat.shiftLeft_eq] using hflt
      simp only [Nat.zero_add, h255f, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hcongr : ∀ n (f1 f2 : Nat → Nat), (∀ i, i < n → f1 i = f2 i) → sumFin n f1 = sumFin n f2 := by
        intro n f1 f2 h; induction n with | zero => rfl | succ n ihn => unfold sumFin; rw [ihn (fun i hi => h i (by omega)), h n (by omega)]
      apply hcongr; intro i _; simp
    rw [h1, show (8 * 32 : Nat) = 256 from rfl, h2]
    have hshift : sumFin 255 (fun i => if (fold8 s).testBit i then 1 else 0) =
                  sumFin 256 (fun b => if b == 0 then 0 else if (fold8 s).testBit (b - 1) then 1 else 0) := by
      have hgo : ∀ n (g : Nat → Nat), sumFin n g = sumFin (n + 1) (fun b => if b == 0 then 0 else g (b - 1)) := by
        intro n g; induction n with
        | zero => rfl
        | succ n ih => unfold sumFin; rw [ih]; simp
      exact hgo 255 (fun i => if (fold8 s).testBit i then 1 else 0)
    rw [hshift, sumFin256_eq_sumNatPow2_8]
  rw [hpb]; unfold M0_q40_100; rw [← sumNatPow2_add]
  have h255 : sumNatPow2 8 0 (fun b => if b == 0 then 0 else 1) = 255 := by decide
  rw [← h255]; apply sumNatPow2_le; intro b _ hb
  have hblt : b < 256 := by simpa using hb
  by_cases hb0 : b = 0
  · subst hb0; simp
  · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte]
    by_cases hw0 : wtH_q40_100 q40 b = 0
    · simp only [hw0, beq_self_eq_true, ↓reduceIte]
      have hall_r : ∀ r, r < 8 → s.testBit ((b - 1) + 256 * r) = false := by
        intro r hr
        rw [hmatch b r (by omega) hblt hr]
        have hpt := all256_spec _ pts8_all_in_hyperplane b hblt
        simp only [beq_false_of_ne hb0, Bool.false_or] at hpt
        have hptr := allPow2_spec 3 0 _ hpt r (Nat.zero_le _) (by omega)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hptr
        have hterm := sumFin_zero_of_all 85 _ hw0 (pt8 b r) hptr.1
        rw [hptr.2, Bool.true_and] at hterm
        cases hsb : synBit100 q40 b r
        · rfl
        · unfold synBit100 at hsb; rw [hsb] at hterm; simp at hterm
      have htb_f : (fold8 s).testBit (b - 1) = false := by
        rw [fold8_testBit s (b - 1) (by omega)]
        have h0 := hall_r 0 (by omega); have h1 := hall_r 1 (by omega); have h2 := hall_r 2 (by omega)
        have h3 := hall_r 3 (by omega); have h4 := hall_r 4 (by omega); have h5 := hall_r 5 (by omega)
        have h6 := hall_r 6 (by omega); have h7 := hall_r 7 (by omega)
        simp only [Nat.mul_zero, Nat.add_zero] at h0
        rw [h0, h1, h2, h3, h4, h5, h6, h7]; rfl
      simp [htb_f]
    · simp only [beq_false_of_ne hw0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      split <;> omega

def checkChunk (hits : List Nat) : List Nat → Nat → Nat → Bool
  | [], idx, s => m0Le38 s || hits.contains idx
  | b :: rest, idx, s =>
    checkChunk hits rest (idx <<< 1) s &&
    strict (s ^^^ b) fun s' => checkChunk hits rest ((idx <<< 1) ||| 1) s'

def evalListXor : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | b :: rest, idx, acc =>
    let d := rest.length
    if idx.testBit d then evalListXor rest idx (acc ^^^ b) else evalListXor rest idx acc

private theorem checkChunk_spec (hits : List Nat) :
    ∀ (bs : List Nat) (prefixIdx acc : Nat),
    checkChunk hits bs prefixIdx acc = true →
    ∀ (subIdx : Nat), subIdx < 1 <<< bs.length →
    let fullIdx := (prefixIdx <<< bs.length) ||| subIdx
    let s := evalListXor bs subIdx acc
    pop255S (fold8 s) ≥ 217 ∨ hits.contains fullIdx = true
  | [], prefixIdx, acc, h, subIdx, hsub => by
    have hs0 : subIdx = 0 := by have : 1 <<< 0 = 1 := rfl; simp only [List.length_nil] at hsub; omega
    subst hs0
    simp only [List.length_nil, Nat.shiftLeft_zero, Nat.or_zero, evalListXor]
    unfold checkChunk m0Le38 at h
    simp only [Bool.or_eq_true, strict_eq, decide_eq_true_eq] at h
    rcases h with hpop | hhit
    · left; unfold fold8; simp only [strict_eq]; exact hpop
    · right; exact hhit
  | b :: rest, prefixIdx, acc, h, subIdx, hsub => by
    simp only [checkChunk, strict_eq, Bool.and_eq_true] at h
    have hlen : (b :: rest).length = rest.length + 1 := rfl
    have hsh : 1 <<< (rest.length + 1) = (1 <<< rest.length) + (1 <<< rest.length) := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    have hsub_lt : subIdx < (1 <<< rest.length) + (1 <<< rest.length) := by rw [← hsh, ← hlen]; exact hsub
    by_cases hbit : subIdx.testBit rest.length = false
    · have hlow : subIdx < 1 <<< rest.length := by
        have hlt2 : ∀ x d, x < (1 <<< d) + (1 <<< d) → x.testBit d = false → x < 1 <<< d := by
          intro x d hxd htb
          rw [Nat.shiftLeft_eq, Nat.one_mul] at hxd ⊢
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at htb
          have hdiv : x / 2 ^ d < 2 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)]; omega
          have hdiv0 : x / 2 ^ d = 0 := by
            rcases Nat.eq_zero_or_pos (x / 2 ^ d) with h0 | hpos
            · exact h0
            · have h1 : x / 2 ^ d = 1 := by omega
              rw [h1] at htb; simp at htb
          have hdm := Nat.div_add_mod x (2 ^ d)
          rw [hdiv0, Nat.mul_zero, Nat.zero_add] at hdm
          have hltm := Nat.mod_lt x (Nat.two_pow_pos d)
          omega
        exact hlt2 subIdx rest.length hsub_lt hbit
      have hrec := checkChunk_spec hits rest (prefixIdx <<< 1) acc h.1 subIdx hlow
      have hev : evalListXor (b :: rest) subIdx acc = evalListXor rest subIdx acc := by
        dsimp only [evalListXor]; simp [hbit]
      have hidx : ((prefixIdx <<< 1) <<< rest.length) ||| subIdx = (prefixIdx <<< (b :: rest).length) ||| subIdx := by
        have hs1 : (prefixIdx <<< 1) <<< rest.length = prefixIdx <<< (b :: rest).length := by
          simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        rw [hs1]
      dsimp only at hrec ⊢; rwa [hev, ← hidx]
    · have hbit_t : subIdx.testBit rest.length = true := by cases h' : subIdx.testBit rest.length; exact absurd h' hbit; rfl
      have hge : 1 <<< rest.length ≤ subIdx := by
        rcases Nat.lt_or_ge subIdx (1 <<< rest.length) with hlt | hge'
        · have hlt' : subIdx < 2 ^ rest.length := by simpa [Nat.shiftLeft_eq] using hlt
          have hf := Nat.testBit_lt_two_pow hlt'
          rw [hf] at hbit_t; cases hbit_t
        · exact hge'
      let sub' := subIdx - (1 <<< rest.length)
      have hsub'_lt : sub' < 1 <<< rest.length := by omega
      have hsub_eq : subIdx = (1 <<< rest.length) ||| sub' := by
        have hsub'_lt2 : sub' < 2 ^ rest.length := by simpa [Nat.shiftLeft_eq] using hsub'_lt
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hlt : i < rest.length
        · have hf : ¬(rest.length ≤ i) := by omega
          simp only [hf, decide_false, Bool.false_and, Bool.false_or]
          have hadd : subIdx = sub' + 2 ^ rest.length := by
            have h1 := (Nat.sub_add_cancel hge).symm
            simpa [sub', Nat.shiftLeft_eq] using h1
          rw [hadd, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have hdiv : (sub' + 2 ^ rest.length) / 2 ^ i = sub' / 2 ^ i + 2 * 2 ^ (rest.length - 1 - i) := by
            have hp : 2 ^ rest.length = 2 ^ i * (2 * 2 ^ (rest.length - 1 - i)) := by
              rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]
              have : i + 1 + (rest.length - 1 - i) = rest.length := by omega
              rw [this]
            rw [hp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
          rw [hdiv, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
        · by_cases heq : i = rest.length
          · subst heq; simp [hbit_t]
          · have hgt : rest.length < i := by omega
            have h1 : subIdx.testBit i = false := by
              apply Nat.testBit_lt_two_pow
              have h2 : 2 ^ (rest.length + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
              have h3 : (1 <<< rest.length) + (1 <<< rest.length) = 2 ^ (rest.length + 1) := by
                simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
              omega
            have h2 : sub'.testBit i = false := by
              apply Nat.testBit_lt_two_pow
              have : 2 ^ rest.length ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega
            have h3 : (1 : Nat).testBit (i - rest.length) = false := by
              apply Nat.testBit_lt_two_pow
              have : 2 ^ 1 ≤ 2 ^ (i - rest.length) := Nat.pow_le_pow_right (by omega) (by omega); omega
            simp [h1, h2, h3]
      have hrec := checkChunk_spec hits rest ((prefixIdx <<< 1) ||| 1) (acc ^^^ b) h.2 sub' hsub'_lt
      have hev_eq : evalListXor (b :: rest) subIdx acc = evalListXor rest sub' (acc ^^^ b) := by
        dsimp only [evalListXor]; simp only [hbit_t, ↓reduceIte]
        have hcongr_sub : ∀ (ls : List Nat) (x y a : Nat), (∀ i, i < ls.length → x.testBit i = y.testBit i) →
            evalListXor ls x a = evalListXor ls y a := by
          intro ls; induction ls with
          | nil => intro _ _ _ _; rfl
          | cons c cs ih =>
            intro x y a htb
            dsimp only [evalListXor]
            rw [htb cs.length (by simp)]
            split <;> exact ih x y _ (fun i hi => htb i (by simp; omega))
        exact hcongr_sub rest subIdx sub' (acc ^^^ b) (fun i hi => by
          rw [hsub_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
          have hf : ¬(rest.length ≤ i) := by omega
          simp [hf])
      have hidx : (((prefixIdx <<< 1) ||| 1) <<< rest.length) ||| sub' = (prefixIdx <<< (b :: rest).length) ||| subIdx := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [hsub_eq]
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases h1 : i < rest.length
        · have hf1 : ¬(rest.length ≤ i) := by omega
          have hf2 : ¬(rest.length + 1 ≤ i) := by omega
          simp [List.length_cons, hf1, hf2]
        · by_cases h2 : i = rest.length
          · subst h2; simp [List.length_cons]
          · have hgt : rest.length < i := by omega
            have hge1 : rest.length ≤ i := by omega
            have hge2 : rest.length + 1 ≤ i := by omega
            have h1f : (1 : Nat).testBit (i - rest.length) = false := by
              apply Nat.testBit_lt_two_pow
              have : 2 ^ 1 ≤ 2 ^ (i - rest.length) := Nat.pow_le_pow_right (by omega) (by omega); omega
            have hge_sub : 1 ≤ i - rest.length := by omega
            have hsub_eq2 : i - rest.length - 1 = i - (rest.length + 1) := by omega
            simp [List.length_cons, hge1, hge2, h1f, hge_sub, hsub_eq2]
      dsimp only at hrec ⊢; rwa [hev_eq, ← hidx]

/-! ## Section 3: Compact `ALPHA_MASK` Witness Soundness (`0x100` Zero-Free Contradiction) -/
def TR4_PACKED : Nat := 0xd6d6d7d7d7d7d6d6d7d7d6d6d6d6d7d7d7d7d6d6d6d6d7d7d6d6d7d7d7d7d6d60101000000000101000001010101000000000101010100000101000000000101d7d7d6d6d6d6d7d7d6d6d7d7d7d7d6d6d6d6d7d7d7d7d6d6d7d7d6d6d6d6d7d70000010101010000010100000000010101010000000001010000010101010000d6d6d7d7d7d7d6d6d7d7d6d6d6d6d7d7d7d7d6d6d6d6d7d7d6d6d7d7d7d7d6d60101000000000101000001010101000000000101010100000101000000000101d7d7d6d6d6d6d7d7d6d6d7d7d7d7d6d6d6d6d7d7d7d7d6d6d7d7d6d6d6d6d7d70000010101010000010100000000010101010000000001010000010101010000
@[inline] def tr4Fast (a : Nat) : Nat := (TR4_PACKED >>> (8 * a)) &&& 0xff

private theorem tr4Fast_eq_tr4 : allPow2 8 0 (fun a => tr4Fast a == tr4 a) = true := by decide

def ALPHA_M0 : List Nat := [0x3cc3c33c00000000c33c3cc3000000003cc3c33c00000000c33c3cc3, 0xa5a5005a00005a005a5a00a50000a500a5a5005a00005a005a5a00a50000a5, 0xaa005500aa00550000aa005500aa0055aa005500aa00550000aa005500aa0055, 0xa50000a5a50000a5005a5a00005a5a00005a5a00005a5a00a50000a5a50000a5, 0x6666666600000000000000006666666699999999000000000000000099999999, 0x1482148241284128284128418214821441284128148214828214821428412841, 0x1188224444228811881144222244118888114422224411881188224444228811, 0x96009669006900960096000069006900960096690069009600960000690069, 0x5a5a5a5a000000005a5a5a5a0000000000000000a5a5a5a500000000a5a5a5a5, 0x3300cc0000cc0033cc003300003300cccc003300003300cc3300cc0000cc0033, 0x609609009069060906009066090060906096090090690609060090660900609, 0xaa55000055aa55aa0000aa550000aa55000055aa0000000055aa0000aa55, 0x2882288241144114411441142882288214411441822882288228822814411441, 0x1428824128144182281441821428824114288241281441822814418214288241, 0xa55a5aa55aa5a55a00000000000000005aa5a55aa55a5aa5, 0x2288441144112288114488228822114488221144114488224411228822884411, 0x4444888811112222444488881111222288884444222211118888444422221111, 0x33cc33cc0000000033cc33cc0000cc3300000000cc33cc3300000000cc33, 0xc3c3c3c3c3c3c3c300000000000000000000000000000000c3c3c3c3c3c3c3c3, 0x9009066090090660099060060990600660060990600609900660900906609009, 0x4848212112128484848412122121484821214848848412121212848448482121, 0x8228411482284114144128821441288241148228411482282882144128821441, 0x8822882288228822441144114411441188228822882288224411441144114411, 0x5050a0a005050a0a0a0a0505a0a0505005050a0a5050a0a0a0a050500a0a0505, 0x2814824114284182824128144182142841821428824128141428418228148241, 0x4444111122228888111144448888222288882222111144442222888844441111, 0x8118188181181881422424424224244242242442422424428118188181181881, 0x990066060069009066009909009600606600990900960060990066060069009, 0x99666699669999666699996699666699, 0x4848848421211212212112124848848412122121848448488484484812122121, 0x4242424218181818242424248181818142424242181818182424242481818181, 0x505005050a0aa0a00a0aa0a050500505505005050a0aa0a00a0aa0a050500505, 0xa00aa00aa00aa00aa00aa00aa00aa00a50055005500550055005500550055005, 0x3c00003c00c3c3003c00003c00c3c300003c3c00c30000c3003c3c00c30000c3, 0xc030c0330c030c0c030c030030c030c030c030cc030c03030c030c00c030c03, 0x1881811842242442188181184224244224424224811818812442422481181881, 0xc0c00c0cc0c00c0cc0c00c0cc0c00c0c30300303303003033030030330300303, 0x33003300cc00cc33003300cc00cc00cc00cc003300330000cc00cc00330033, 0x1221488421128448488412218448211221128448122148848448211248841221, 0x4242424224242424818181811818181824242424424242421818181881818181, 0x1824241824181824182424182418182442818142814242814281814281424281, 0x3c3c0000c3c300c30000c33c00003c00c3c300003c3c003c00003cc30000c3, 0x4141141414144141141441414141141414144141414114144141141414144141, 0x906090606090609609060909060906060906090906090600906090606090609, 0x9006900690069006096009600960096006900690069006906009600960096009, 0x1122112222112211884488444488448888448844448844881122112222112211, 0x9900009999000099990000999900009999000099990000999900009999000099, 0xff00ff00000f00f00000000f00f00000ff00ff00000f00f00000000f00f, 0xa0050a50a0050a50500a05a0500a05a005a0500a05a0500a0a50a0050a50a005, 0x2418182418242418428181428142428124181824182424184281814281424281, 0x50a050a0a050a05050a050a0a050a05050a050a0a050a05050a050a0a050a05, 0xf0f00000f0f000000f0f00000f0f00000000f0f00000f0f000000f0f00000f0f, 0x2481812442181842812424811842421842181842248181241842421881242481, 0x8412841284128412128412841284128421482148214821484821482148214821, 0x1284482148211284482112841284482112844821482112844821128412844821, 0xaa0500550050aa0a00a05500550a00a0550a00aa00a055050050aa00aa05005, 0x2112211212211221122112212112211212211221211221122112211212211221, 0x9600690096006900690096006900960000690096006900960096006900960069, 0x8214412882144128821441288214412814822841148228411482284114822841, 0xc0c03030c0c030303030c0c03030c0c003030c0c03030c0c0c0c03030c0c0303, 0x4141282828284141414128282828414141412828282841414141282828284141, 0xffff0000ffff0000000000ff0000ff0000000000000000ff0000ff, 0x2211448811228844221144881122884488441122448822118844112244882211, 0xc3003c003c00c3003c00c300c3003c0300cc003c003300cc003300c300cc003, 0x8811224488112244224488112244881188112244881122442244881122448811, 0xaa00aa5500550000aa00aa55005500aa00aa0000550055aa00aa0000550055, 0x300c03c003c0300c0c30c003c0030c3003c0300c300c03c0c0030c300c30c003, 0x8421124884211248842112488421124812488421124884211248842112488421, 0x30cc03030c00c0330c00c03030cc03030c00c03030cc030030cc03030c00c03, 0x99990066000066660000660099990099000099006666000066660099000099, 0x8124248181242481248181242481812424818124248181248124248181242481, 0x966900006996000096690000699600006996000096690000699600009669, 0x330c00c0cc030030330c00c0cc030030330c00c0cc030030330c00c0cc03003, 0xf000f00f000f0000f000f00f000f000f000f0000f000f00f000f0000f000f, 0x300330030cc00cc00cc00cc030033003300330030cc00cc00cc00cc030033003, 0x5555000000005555aaaa00000000aaaaaaaa00000000aaaa5555000000005555, 0x6060909009090606909060600606090960609090090906069090606006060909, 0x5a00a50500aa005500aa00505a00a50500aa00505a00a5005a00a50500aa005, 0x6060090906069090606009090606909006069090606009090606909060600909, 0xcccc0000cccc00000000333300003333cccc0000cccc00000000333300003333, 0xa0550a0050aa050050aa0500a0550a050a00a05a050050aa050050a50a00a05, 0x2184124848128421218412484812842121841248481284212184124848128421, 0xf00f00000f0000f000f00f0f0000f00000f00f0f0000f000f00f00000f0000f, 0x6969000000006969000096969696000000009696969600006969000000006969, 0x690600960090690069060096009069060090690069060096009069006906009]
def ALPHA_M1 : List Nat := [0xc33c3cc3000000003cc3c33c00000000c33c3cc3000000003cc3c33c, 0x5a5a00a50000a500a5a5005a00005a005a5a00a50000a500a5a5005a00005a, 0x5500aa005500aa00005500aa005500aa5500aa005500aa00005500aa005500aa, 0x5a5a00005a5a00a50000a5a50000a5a50000a5a50000a5005a5a00005a5a00, 0x9999999900000000000000009999999966666666000000000000000066666666, 0x4128412814821482821482142841284114821482412841282841284182148214, 0x4422881111882244224411888811442222441188881144224422881111882244, 0x9600960000690069009600966900690096009600006900690096009669006900, 0xa5a5a5a500000000a5a5a5a500000000000000005a5a5a5a000000005a5a5a5a, 0xcc00333300cc00003300cccc003300003300cccc00330000cc00333300cc00, 0x6090060990600906090690600609609060900609906009060906906006096090, 0xaa55000055aa0000000055aa0000aa550000aa55000055aa55aa0000aa550000, 0x8228822814411441144114418228822841144114288228822882288241144114, 0x8241142841822814418228148241142882411428418228144182281482411428, 0xa55a5aa55aa5a55a00000000000000005aa5a55aa55a5aa50000000000000000, 0x1144882288221144228844114411228844112288228844118822114411448822, 0x8888444422221111888844442222111144448888111122224444888811112222, 0xcc33cc3300000000cc33cc33000033cc0000000033cc33cc0000000033cc, 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c0000000000000000, 0x660900906609009600609906006099009906006099060069009066090090660, 0x2121484884841212121284844848212148482121121284848484121221214848, 0x2882144128821441411482284114822814412882144128828228411482284114, 0x1144114411441144228822882288228811441144114411442288228822882288, 0x5050a0a5050a0a0a0a050500a0a05055050a0a005050a0a0a0a0505a0a05050, 0x8241281441821428281482411428418214284182281482414182142882412814, 0x8888222211114444222288884444111144441111222288881111444488882222, 0x2442422424424224188181181881811818818118188181182442422424424224, 0x9009600606600990600690090990066060069009099006609009600606600990, 0x6699996699666699996666996699996600000000000000000000000000000000, 0x2121121248488484484884842121121284844848121221211212212184844848, 0x8181818124242424181818184242424281818181242424241818181842424242, 0xa0aa0a050500505505005050a0aa0a00a0aa0a050500505505005050a0aa0a0, 0x50055005500550055005500550055005a00aa00aa00aa00aa00aa00aa00aa00a, 0xc30000c3003c3c00c30000c3003c3c0000c3c3003c00003c00c3c3003c00003c, 0xc030c030030c030c0c030c0330c030c030c030c00c030c03030c030cc030c030, 0x2442422481181881244242248118188118818118422424421881811842242442, 0x30300303303003033030030330300303c0c00c0cc0c00c0cc0c00c0cc0c00c0c, 0xcc00cc00330033cc00cc003300330033003300cc00cc000033003300cc00cc, 0x8448211248841221211284481221488448841221844821121221488421128448, 0x2424242442424242181818188181818142424242242424248181818118181818, 0x4281814281424281428181428142428118242418241818241824241824181824, 0xc3c300003c3c003c00003cc30000c3003c3c0000c3c300c30000c33c00003c, 0x1414414141411414414114141414414141411414141441411414414141411414, 0x609060909060906906090606090609090609060609060900609060909060906, 0x690069006900690600960096009600990069006900690060960096009600960, 0x4488448888448844221122111122112222112211112211224488448888448844, 0x99990000999900009999000099990000999900009999000099990000999900, 0xff0000000000ff00000f00ff00f00000ff0000000000ff00000f00ff00f0000, 0xa50a0050a50a00505a0500a05a0500a500a05a0500a05a0a0050a50a0050a50, 0x4281814281424281241818241824241842818142814242812418182418242418, 0xa050a05050a050a0a050a05050a050a0a050a05050a050a0a050a05050a050a, 0xf0f00000f0f0000f0f00000f0f00f0f00000f0f0000f0f00000f0f00000, 0x4218184224818124184242188124248124818124421818428124248118424218, 0x2148214821482148482148214821482184128412841284121284128412841284, 0x4821128412844821128448214821128448211284128448211284482148211284, 0x550a00aa00a055050050aa00aa050050aa0500550050aa0a00a05500550a00a, 0x8448844848844884488448848448844848844884844884488448844848844884, 0x96006900960069006900960069009669009600690096009600690096006900, 0x1482284114822841148228411482284182144128821441288214412882144128, 0x3030c0c03030c0c0c0c03030c0c030300c0c03030c0c030303030c0c03030c0c, 0x8282141414148282828214141414828282821414141482828282141414148282, 0xff0000ff0000000000000000ff0000ff0000000000ffff0000ffff0000000000, 0x8844112244882211884411224488221122114488112288442211448811228844, 0x3c00c300c3003c00c3003c003c00c30c003300c300cc003300cc003c003300c, 0x4422118844221188118844221188442244221188442211881188442211884422, 0x5500550000aa00aa5500550000aa00aa00550055aa00aa0000550055aa00aa00, 0x3c0300c300c03c0c0030c300c30c003300c03c003c0300c0c30c003c0030c30, 0x2184481221844812218448122184481248122184481221844812218448122184, 0xc030030c0c0330c00c0330c0c030030c0c0330c0c030030cc030030c0c0330c0, 0x6600006600999900009999006600006600666600990000999900009900666600, 0x4218184242181842184242181842421818424218184242184218184242181842, 0x6996000096690000699600009669000096690000699600009669000069960000, 0x30030cc0c00c033030030cc0c00c033030030cc0c00c033030030cc0c00c0330, 0xf000f0000f000f00f000f0000f000f000f000f00f000f0000f000f00f000f000, 0x3300330c00cc00cc00cc00c0330033003300330c00cc00cc00cc00c03300330, 0x5555555500000000aaaaaaaa00000000aaaaaaaa00000000555555550000, 0x909060660609090060609099090606009090606606090900606090990906060, 0xa005500a0a5005a00a5005a0a005500a0a5005a0a005500aa005500a0a5005a0, 0x909606090900606090960609090060690900606090960609090060609096060, 0xcccc0000cccc33330000333300000000cccc0000cccc3333000033330000, 0xa050050a50a00a0550a00a05a050050a050aa0500a0550a00a0550a0050aa050, 0x4812842121841248481284212184124848128421218412484812842121841248, 0xf0000f00000f00f000f0000f0f00f00000f0000f0f00f000f0000f00000f00f0, 0x696969690000969600000000969696960000000096960000696969690000, 0x6009069006906009600906900690600906906009600906900690600960090690]
def ALPHA_M214 : List Nat := [0xc33c3cc3000000003cc3c33c00000000c33c3cc3000000003cc3c33c00000000, 0xa50000a5005a5a005a00005a00a5a500a50000a5005a5a005a00005a00a5a500, 0x5500aa005500aa5500aa005500aa00005500aa005500aa5500aa005500aa00, 0xa5a50000a5a5005a00005a5a00005a5a00005a5a00005a00a5a50000a5a500, 0x66666666666666660000000000000000999999999999999900000000, 0x2841284182148214148214824128412882148214284128414128412814821482, 0x2244118888114422442288111188224444228811118822442244118888114422, 0x6900690000960096006900699600960069006900009600960069006996009600, 0x5a5a5a5a000000005a5a5a5aa5a5a5a500000000a5a5a5a500000000, 0x3300cccc00330000cc00333300cc0000cc00333300cc00003300cccc003300, 0x9060090660900609060960900906906090600906609006090609609009069060, 0x55aa0000aa55aa55000055aa000055aa0000aa5500000000aa55000055aa, 0x4114411428822882288228824114411482288228144114411441144182288228, 0x2814418214288241142882412814418228144182142882411428824128144182, 0x5aa5a55aa55a5aa50000000000000000a55a5aa55aa5a55a, 0x8822114411448822441122882288441122884411441122881144882288221144, 0x1111222244448888111122224444888822221111888844442222111188884444, 0xcc3300000000cc33cc3300000000cc33000033cc33cc0000000033cc33cc0000, 0x3c3c3c3c3c3c3c3c000000000000000000000000000000003c3c3c3c3c3c3c3c, 0x990600609906006900906609009066006609009066090096006099060060990, 0x8484121221214848484821211212848412128484484821212121484884841212, 0x4114822841148228288214412882144182284114822841141441288214412882, 0x2288228822882288114411441144114422882288228822881144114411441144, 0xa0a0505a0a050505050a0a005050a0aa0a050500a0a050505050a0a5050a0a0, 0x1428418228148241418214288241281482412814418214282814824114284182, 0x2222888844441111888822221111444411114444888822224444111122228888, 0x1881811818818118244242242442422424424224244242241881811818818118, 0x6006900909900660900960060660099090096006066009906006900909900660, 0x9966669966999966669999669966669900000000000000000000000000000000, 0x1212212184844848848448481212212148488484212112122121121248488484, 0x1818181842424242818181812424242418181818424242428181818124242424, 0x5055050a0a00a0aa0a00a0a0505505005055050a0a00a0aa0a00a0a05055050, 0x55005500550055005500550055005500aa00aa00aa00aa00aa00aa00aa00aa0, 0xc3c3003c00003c00c3c3003c00003cc30000c3003c3c00c30000c3003c3c00, 0x30c030c00c030c03030c030cc030c030c030c030030c030c0c030c0330c030c0, 0x8118188124424224811818812442422442242442188181184224244218818118, 0x30330300303303003033030030330300c0cc0c00c0cc0c00c0cc0c00c0cc0c0, 0x33003300cc00cc000033003300cc00cc00cc00cc00330033cc00cc0033003300, 0x2112844812214884844821124884122112214884211284484884122184482112, 0x1818181881818181242424244242424281818181181818184242424224242424, 0x8142428142818142814242814281814224181824182424182418182418242418, 0x3c00003cc30000c300c3c300003c3c00c30000c33c00003c003c3c0000c3c300, 0x2828828282822828828228282828828282822828282882822828828282822828, 0x6090609090609060090609060609060909060906060906096090609090609060, 0x6009600960096009069006900690069009600960096009609006900690069006, 0x8844884444884488112211222211221111221122221122118844884444884488, 0x6600006666000066660000666600006666000066660000666600006666000066, 0xf00ff00f00000ff0000000000ff00000f00ff00f00000ff0000000000ff0, 0x5a0500a05a0500a0a50a0050a50a005a0050a50a0050a50500a05a0500a05a0, 0x8142428142818142182424182418182481424281428181421824241824181824, 0x50a050a0a050a05050a050a0a050a05050a050a0a050a05050a050a0a050a050, 0xf0f00000f0f0000f0f00000f0f0000000000f0f00000f0f0000f0f00000f0f0, 0x1842421881242481421818422481812481242481184242182481812442181842, 0x1284128412841284841284128412841248214821482148212148214821482148, 0x2148841284122148841221482148841221488412841221488412214821488412, 0xa00a05500550a00a0aa0500550050aa050050aa00aa050050550a00aa00a0550, 0x1221122121122112211221121221122121122112122112211221122121122112, 0x6900960069009600960069009600690000960069009600690069009600690096, 0x4128821441288214412882144128821428411482284114822841148228411482, 0xc0c03030c0c030303030c0c03030c0c3030c0c03030c0c0c0c03030c0c03030, 0x2828414141412828282841414141282828284141414128282828414141412828, 0xffff00000000000000000000ffff0000000000ff0000ffff0000ff00000000, 0x1122884422114488112288442211448844882211884411224488221188441122, 0x300cc003c003300cc003300c300cc0030c3003c003c00c3003c00c300c3003c0, 0x2244881122448811881122448811224422448811224488118811224488112244, 0x550055aa00aa0000550055aa00aa005500550000aa00aa5500550000aa00aa, 0xc30c003c0030c30300c03c003c0300cc0030c300c30c00303c0300c300c03c0, 0x4812218448122184481221844812218421844812218448122184481221844812, 0x30c00c03030cc030030cc03030c00c03030cc03030c00c0330c00c03030cc030, 0x66660099000099990000990066660066000066009999000099990066000066, 0x1842421818424218421818424218184242181842421818421842421818424218, 0x9669000069960000966900006996000069960000966900006996000096690000, 0xc00c033030030cc0c00c033030030cc0c00c033030030cc0c00c033030030cc0, 0xf000f0000f000f00f000f0000f000f000f000f00f000f0000f000f00f000f0, 0xc00cc00c0330033003300330c00cc00cc00cc00c0330033003300330c00cc00c, 0xaaaaaaaa0000000055555555000000005555555500000000aaaaaaaa0000, 0x606090990906060090906066060909006060909909060600909060660609090, 0x500aa00505a00a5005a00a50500aa00505a00a50500aa005500aa00505a00a50, 0x9090060609096060909006060909606009096060909006060909606090900606, 0x333300003333cccc0000cccc00000000333300003333cccc0000cccc0000, 0x50aa0500a0550a00a0550a0050aa050a050050a50a00a0550a00a05a050050a, 0x1248218484214812124821848421481212482184842148121248218484214812, 0xf0000f0f00f000f0000f00000f00f0f0000f00000f00f000f0000f0f00f000, 0x969696960000696900000000696969690000000069690000969696960000, 0x960900690060960096090069006096090060960096090069006096009609006]
def ALPHA_M215 : List Nat := [0x3cc3c33c00000000c33c3cc3000000003cc3c33c00000000c33c3cc300000000, 0x5a00005a00a5a500a50000a5005a5a005a00005a00a5a500a50000a5005a5a00, 0xaa005500aa0055aa005500aa00550000aa005500aa0055aa005500aa005500, 0x5a00005a5a00005a00a5a50000a5a50000a5a50000a5a5005a00005a5a00005a, 0x99999999999999990000000000000000666666666666666600000000, 0x8214821428412841412841281482148228412841821482141482148241284128, 0x8811442222441188118822444422881111882244442288118811442222441188, 0x69006996009600690069000096009600690069960096006900690000960096, 0xa5a5a5a500000000a5a5a5a55a5a5a5a000000005a5a5a5a00000000, 0xcc003300003300cc3300cc0000cc00333300cc0000cc0033cc003300003300cc, 0x906906006096090609006099060090609069060060960906090060990600906, 0x55aa0000aa5500000000aa55000055aa000055aa0000aa55aa55000055aa0000, 0x1441144182288228822882281441144128822882411441144114411428822882, 0x4182281482411428824114284182281441822814824114288241142841822814, 0x5aa5a55aa55a5aa50000000000000000a55a5aa55aa5a55a0000000000000000, 0x4411228822884411882211441144882211448822882211442288441144112288, 0x2222111188884444222211118888444411112222444488881111222244448888, 0x33cc0000000033cc33cc0000000033cc0000cc33cc3300000000cc33cc330000, 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c30000000000000000, 0x6006099060060990066090090660900990090660900906600990600609906006, 0x1212848448482121212148488484121284841212212148484848212112128484, 0x1441288214412882822841148228411428821441288214414114822841148228, 0x4411441144114411882288228822882244114411441144118822882288228822, 0xa0a050500a0a050505050a0a5050a0a00a0a0505a0a050505050a0a005050a0a, 0x4182142882412814142841822814824128148241142841828241281441821428, 0x1111444488882222444411112222888822228888444411118888222211114444, 0x4224244242242442811818818118188181181881811818814224244242242442, 0x660099090096006099006606006900909900660600690090660099090096006, 0x66999966996666999966669966999966, 0x8484484812122121121221218484484821211212484884844848848421211212, 0x2424242481818181424242421818181824242424818181814242424218181818, 0xa0a00a0a0505505005055050a0a00a0aa0a00a0a0505505005055050a0a00a0a, 0xaa00aa00aa00aa00aa00aa00aa00aa005500550055005500550055005500550, 0x3c3c00c30000c3003c3c00c30000c33c00003c00c3c3003c00003c00c3c300, 0x30c030cc030c03030c030c00c030c030c030c0330c030c0c030c030030c030c, 0x4224244218818118422424421881811881181881244242248118188124424224, 0xc0cc0c00c0cc0c00c0cc0c00c0cc0c003033030030330300303303003033030, 0xcc00cc003300330000cc00cc003300330033003300cc00cc33003300cc00cc00, 0x4884122184482112122148842112844884482112488412212112844812214884, 0x8181818118181818424242422424242418181818818181812424242442424242, 0x2418182418242418241818241824241881424281428181428142428142818142, 0xc30000c33c00003c003c3c0000c3c3003c00003cc30000c300c3c300003c3c00, 0x8282282828288282282882828282282828288282828228288282282828288282, 0x9060906060906090060906090906090606090609090609069060906060906090, 0x960096009600960900690069006900660096009600960090690069006900690, 0x2211221111221122448844888844884444884488884488442211221111221122, 0x66660000666600006666000066660000666600006666000066660000666600, 0xf00f00000000f00f00000ff00ff00000f00f00000000f00f00000ff00ff00000, 0x500a05a0500a05a0a0050a50a0050a500a50a0050a50a00505a0500a05a0500a, 0x1824241824181824814242814281814218242418241818248142428142818142, 0xa050a05050a050a0a050a05050a050a0a050a05050a050a0a050a05050a050a0, 0xf0f00000f0f000000f0f00000f0ff0f00000f0f000000f0f00000f0f0000, 0x8124248118424218248181244218184218424218812424814218184224818124, 0x4821482148214821214821482148214812841284128412848412841284128412, 0x8412214821488412214884128412214884122148214884122148841284122148, 0x50050aa00aa050050550a00aa00a0550a00a05500550a00a0aa0500550050aa0, 0x4884488484488448844884484884488484488448488448844884488484488448, 0x69009600690096009600690096006996006900960069006900960069009600, 0x2841148228411482284114822841148241288214412882144128821441288214, 0x3030c0c03030c0c0c0c03030c0c0303c0c03030c0c030303030c0c03030c0c0, 0x1414828282821414141482828282141414148282828214141414828282821414, 0xff0000ffff0000ff0000000000ffff00000000000000000000ffff00, 0x4488221188441122448822118844112211228844221144881122884422114488, 0xc003300c300cc003300cc003c003300c03c00c300c3003c00c3003c003c00c30, 0x1188442211884422442211884422118811884422118844224422118844221188, 0xaa00aa0000550055aa00aa000055005500aa00aa5500550000aa00aa55005500, 0xc0030c300c30c00303c0300c300c03c00c30c003c0030c30300c03c003c0300c, 0x1248842112488421124884211248842184211248842112488421124884211248, 0xc0330c0c030030cc030030c0c0330c0c030030c0c0330c00c0330c0c030030c, 0x9900009900666600006666009900009900999900660000666600006600999900, 0x2481812424818124812424818124248181242481812424812481812424818124, 0x699600009669000069960000966900009669000069960000966900006996, 0xcc030030330c00c0cc030030330c00c0cc030030330c00c0cc030030330c00c, 0xf000f00f000f0000f000f00f000f000f000f0000f000f00f000f0000f000f00, 0xcc00cc030033003300330030cc00cc00cc00cc030033003300330030cc00cc0, 0xaaaa00000000aaaa55550000000055555555000000005555aaaa00000000aaaa, 0x9090606006060909606090900909060690906060060609096060909009090606, 0xa5005a0a005500aa005500a0a5005a0a005500a0a5005a00a5005a0a005500a, 0x606909060600909060690906060090960600909060690906060090906069090, 0x33330000333300000000cccc0000cccc33330000333300000000cccc0000cccc, 0x50a00a05a050050aa050050a50a00a050a0550a0050aa050050aa0500a0550a0, 0x8421481212482184842148121248218484214812124821848421481212482184, 0xf00f0f0000f000f00f00000f0000f0f00f00000f0000f000f00f0f0000f00, 0x9696000000009696000069696969000000006969696900009696000000009696, 0x9006096009609006900609600960900609609006900609600960900690060960]

def alphaMask (k f : Nat) : Nat :=
  if f == 0 then ALPHA_M0.getD k 0
  else if f == 1 then ALPHA_M1.getD k 0
  else if f == 214 then ALPHA_M214.getD k 0
  else if f == 215 then ALPHA_M215.getD k 0
  else 0

def checkAlphaMaskK (k : Nat) : Bool :=
  strict (ALPHA_M0.getD k 0) fun m0 =>
  strict (ALPHA_M1.getD k 0) fun m1 =>
  strict (ALPHA_M214.getD k 0) fun m2 =>
  strict (ALPHA_M215.getD k 0) fun m3 =>
  strict (sqFast (mu85 k)) fun u2 =>
  allPow2 8 0 (fun α =>
    let t := tr4Fast (mulFast α u2)
    (m0.testBit α == (t == 0)) &&
    (m1.testBit α == (t == 1)) &&
    (m2.testBit α == (t == 214)) &&
    (m3.testBit α == (t == 215)))

private theorem alphaMask_blk0 : allPow2 5 0 (fun k => (k >= 17) || checkAlphaMaskK k) = true := by decide
private theorem alphaMask_blk1 : allPow2 5 17 (fun k => (k >= 34) || checkAlphaMaskK k) = true := by decide
private theorem alphaMask_blk2 : allPow2 5 34 (fun k => (k >= 51) || checkAlphaMaskK k) = true := by decide
private theorem alphaMask_blk3 : allPow2 5 51 (fun k => (k >= 68) || checkAlphaMaskK k) = true := by decide
private theorem alphaMask_blk4 : allPow2 5 68 (fun k => (k >= 85) || checkAlphaMaskK k) = true := by decide
private theorem alphaMask_sound (k f α : Nat) (hk : k < 85) (hα : α < 256)
    (hf : f = 0 ∨ f = 1 ∨ f = 214 ∨ f = 215)
    (htb : (alphaMask k f).testBit α = true) :
    tr4 (mulFast α (sqFast (mu85 k))) = f := by
  have hall : checkAlphaMaskK k = true := by
    by_cases h0 : k < 17
    · have h := allPow2_spec 5 0 _ alphaMask_blk0 k (Nat.zero_le _) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with hge | hok
      · omega
      · exact hok
    by_cases h1 : k < 34
    · have h := allPow2_spec 5 17 _ alphaMask_blk1 k (by omega) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with hge | hok
      · omega
      · exact hok
    by_cases h2 : k < 51
    · have h := allPow2_spec 5 34 _ alphaMask_blk2 k (by omega) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with hge | hok
      · omega
      · exact hok
    by_cases h3 : k < 68
    · have h := allPow2_spec 5 51 _ alphaMask_blk3 k (by omega) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with hge | hok
      · omega
      · exact hok
    · have h := allPow2_spec 5 68 _ alphaMask_blk4 k (by omega) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with hge | hok
      · omega
      · exact hok
  have hα' := all256_spec _ (by unfold checkAlphaMaskK at hall; simp only [strict_eq] at hall; exact hall) α hα
  have htr_eq : tr4Fast (mulFast α (sqFast (mu85 k))) = tr4 (mulFast α (sqFast (mu85 k))) :=
    eq_of_beq (all256_spec _ tr4Fast_eq_tr4 _ (mulFast_lt256 _ _))
  rw [htr_eq] at hα'
  simp only [Bool.and_eq_true, beq_iff_eq] at hα'
  unfold alphaMask at htb
  rcases hf with rfl | rfl | rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte] at htb; exact eq_of_beq (hα'.1.1.1.symm.trans htb)
  · simp only [show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at htb; exact eq_of_beq (hα'.1.1.2.symm.trans htb)
  · simp only [show (214 == 0) = false from rfl, show (214 == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at htb; exact eq_of_beq (hα'.1.2.symm.trans htb)
  · simp only [show (215 == 0) = false from rfl, show (215 == 1) = false from rfl, show (215 == 214) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at htb; exact eq_of_beq (hα'.2.symm.trans htb)

private theorem mulFast_u251_u4_inv (k ph : Nat) (hk : k < 85) (hph : ph < 256) :
    mulFast (mulFast (powFast (mu85 k) 251) ph) (powFast (mu85 k) 4) = ph := by
  by_cases h0 : ph = 0
  · subst h0; simp [mulFast]
  · have hk_ok : powFast (mu85 k) 251 ≠ 0 ∧ powFast (mu85 k) 4 ≠ 0 ∧
                 (logAt (powFast (mu85 k) 251) + logAt (powFast (mu85 k) 4)) % 255 = 0 := by
      have hd : allPow2 7 0 (fun j => (j >= 85) ||
        ((powFast (mu85 j) 251 != 0) && (powFast (mu85 j) 4 != 0) &&
         ((logAt (powFast (mu85 j) 251) + logAt (powFast (mu85 j) 4)) % 255 == 0))) = true := by decide
      have h1 := allPow2_spec 7 0 _ hd k (Nat.zero_le _) (by omega)
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at h1
      rcases h1 with hge | ⟨⟨hnz1, hnz2⟩, hmod⟩
      · omega
      · exact ⟨hnz1, hnz2, hmod⟩
    have hlog_e : ∀ j, j < 255 → logAt (expAt j) = j ∧ expAt j ≠ 0 := by
      intro j hj
      have hd : allPow2 8 0 (fun i => (i >= 255) || ((logAt (expAt i) == i) && (expAt i != 0))) = true := by decide
      have h := all256_spec _ hd j (by omega)
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
      rcases h with hge | hp
      · omega
      · exact hp
    have hexp_ph : expAt (logAt ph) = ph := by
      have hd : allPow2 8 0 (fun z => (z == 0) || (expAt (logAt z) == z)) = true := by decide
      have h := all256_spec _ hd ph hph
      simp only [beq_false_of_ne h0, Bool.false_or, beq_iff_eq] at h; exact h
    have hinner : mulFast (powFast (mu85 k) 251) ph = expAt (logAt (powFast (mu85 k) 251) + logAt ph) := by
      unfold mulFast; simp [beq_false_of_ne hk_ok.1, beq_false_of_ne h0]
    have hinner_nz : expAt (logAt (powFast (mu85 k) 251) + logAt ph) ≠ 0 := by
      have h := (hlog_e ((logAt (powFast (mu85 k) 251) + logAt ph) % 255) (Nat.mod_lt _ (by omega))).2
      unfold expAt at h ⊢; simpa [Nat.mod_mod] using h
    have hinner_log : logAt (expAt (logAt (powFast (mu85 k) 251) + logAt ph)) = (logAt (powFast (mu85 k) 251) + logAt ph) % 255 := by
      have h := (hlog_e ((logAt (powFast (mu85 k) 251) + logAt ph) % 255) (Nat.mod_lt _ (by omega))).1
      unfold expAt at h ⊢; simpa [Nat.mod_mod] using h
    rw [hinner]; unfold mulFast
    simp only [beq_false_of_ne hinner_nz, beq_false_of_ne hk_ok.2.1, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rw [hinner_log]
    have hmod_eq : ((logAt (powFast (mu85 k) 251) + logAt ph) % 255 + logAt (powFast (mu85 k) 4)) % 255 = logAt ph % 255 := by
      have hsum : (logAt (powFast (mu85 k) 251) + logAt (powFast (mu85 k) 4)) % 255 = 0 := hk_ok.2.2
      omega
    have hexp_mod : expAt ((logAt (powFast (mu85 k) 251) + logAt ph) % 255 + logAt (powFast (mu85 k) 4)) = expAt (logAt ph) := by
      unfold expAt; rw [hmod_eq]
    rw [hexp_mod, hexp_ph]

def MASK256 : Nat := (1 <<< 256) - 1

def coverMask100 (q40 : Nat) : List Nat → Nat
  | [] => 0
  | k :: rest =>
    if k < 85 then
      let u := mu85 k
      let ph := powFast u 21 ^^^ evalQrest q40 u ^^^ powFast u 72
      let f := mulFast (powFast u 251) ph
      if f == 0 || f == 1 || f == 214 || f == 215 then
        alphaMask k f ||| coverMask100 q40 rest
      else coverMask100 q40 rest
    else coverMask100 q40 rest

def checkWit100 (q40 : Nat) (ws : List Nat) : Bool :=
  coverMask100 q40 ws == MASK256

private theorem checkWit100_sound (q40 : Nat) (ws : List Nat) (h : checkWit100 q40 ws = true) :
    ∀ α, α < 256 → ∃ k, k < 85 ∧ PH60_from_q40_100 q40 α (mu85 k) = 0 := by
  intro α hα
  have hcov : (coverMask100 q40 ws).testBit α = true := by
    have heq := eq_of_beq h
    rw [heq]; unfold MASK256
    rw [show (1 <<< 256 : Nat) = 2 ^ 256 from by simp [Nat.shiftLeft_eq], Nat.testBit_two_pow_sub_one]
    simp [hα]
  have hgo : ∀ ls, (coverMask100 q40 ls).testBit α = true → ∃ k, k < 85 ∧ PH60_from_q40_100 q40 α (mu85 k) = 0 := by
    intro ls; induction ls with
    | nil => intro h0; simp [coverMask100] at h0
    | cons k rest ih =>
      intro htb
      unfold coverMask100 at htb
      split at htb
      · rename_i hk
        dsimp only at htb
        split at htb
        · rename_i hf
          rw [Nat.testBit_or, Bool.or_eq_true] at htb
          rcases htb with hhead | htail
          · refine ⟨k, hk, ?_⟩
            have hfc : mulFast (powFast (mu85 k) 251) (powFast (mu85 k) 21 ^^^ evalQrest q40 (mu85 k) ^^^ powFast (mu85 k) 72) = 0 ∨
                       mulFast (powFast (mu85 k) 251) (powFast (mu85 k) 21 ^^^ evalQrest q40 (mu85 k) ^^^ powFast (mu85 k) 72) = 1 ∨
                       mulFast (powFast (mu85 k) 251) (powFast (mu85 k) 21 ^^^ evalQrest q40 (mu85 k) ^^^ powFast (mu85 k) 72) = 214 ∨
                       mulFast (powFast (mu85 k) 251) (powFast (mu85 k) 21 ^^^ evalQrest q40 (mu85 k) ^^^ powFast (mu85 k) 72) = 215 := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hf
              rcases hf with ((h | h) | h) | h <;> simp [h]
            have htr := alphaMask_sound k _ α hk hα hfc hhead
            unfold PH60_from_q40_100
            rw [htr]
            have hphlt : powFast (mu85 k) 21 ^^^ evalQrest q40 (mu85 k) ^^^ powFast (mu85 k) 72 < 256 :=
              xor_lt256 (xor_lt256 (powFast_lt256 _ _) (evalQrest_lt256 _ _)) (powFast_lt256 _ _)
            rw [mulFast_u251_u4_inv k _ hk hphlt, Nat.xor_self]
          · exact ih htail
        · exact ih htb
      · exact ih htb
  exact hgo ws hcov

/-! ## Section 4: Exact Slice Basis, `syn2048` Linearity Certificate, & Exhaustive 65,536-Leaf Check -/
def B_INNER : List Nat := [0x5a1ac10001, 0xc90f930002, 0x4ded40004, 0x469bd40008, 0xd792100010, 0x2d69b20020, 0xca9b830040, 0xc705950080, 0xdecac30100, 0x9f67f50200, 0x4ebfe50400, 0x593ff20800]
def B_OUTER : List Nat := [0x9d7a731000, 0xf43f902000, 0xc83c614000, 0x1895508000, 0xcf94c80000]
def S_INNER : List Nat := [0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c, 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088, 0x6e9e9fd54cfbd6959d72334fb661be472fed385abffd0f1f3d6fee8d1713c2b8525a688c8590a07112d08550c2cc245199153c4c28c43b0ce63a5f1cdd603870131023c5e51743aa5f85c201d02df1febafbc74f0b8fb562e0281dc58904f820553abf8a469aa209716a4d6bed12c1924a1dea1abfe684144839ba9f039e62ec50248c82a1729c46d2a048a950a5a448c52095515514641c1ae6058d911100941a980191dff35ac7b218c293466aacb3147e08c50713f8d8610ea816c636dc6c357f14072c0dc8d67eb706877c93ae206248460145e950f01c5204604150146878072f34218e0220c105a7879040011c7815acf90114166141a545939a408098, 0x2f19dce8c1e10025c2480ecca9b156bf9a4fd8853d9c9f6a90c6d2f3fe70e4d067430599d48e8a5cf62a24de74402c0af5f580c800ad2d67fdc3d7af454a40c069baa66ed5133c563eed66700665847b9b20085409419227c4bf14992c0458240525a709ba02b210603a2e2ff18871b897c7b6af0de02e8089721d60013c5cbc37c3afef2568050e65a88e9f41af5c3c020632f014a73eec42f6189d038508d4297c8e268f751e43c36006743bba291a6545851e145381413ae9738924ff704457afea90860d85c058ba4101907ad228254c8d8345e912a329fde685b21b9cb85ad6fa1aa19616007c2dc5069640c01a7a1d2c0d21120600e8ad2a468e40201c, 0x5051235fce65437cf7784ab2aa9e2ae358ac87b0ec47770e7b2bd58a46440080ca81528400e8a4825f0b19a06e5084a0488e9b0b2ecac9b03c89878df2022d870ea8c12f100db500fa89470c795358931dc401eabd5016825ad0e102a2424040526ac46346c067a10d7a8453f009a6165caf01156356ba040020b50460416d06ed2160c66629c467b08af3b795277e507406492042652c484c00252111102884504474f49f26222e3f5869d39bb20e641308d4901c9599524a562166078f0682747031380ec4c5e300a3dfae6c91488474c7c81831a820e54060506784858c022959526201814217aaa2ad00e00c186023880d6008204208288259114008094, 0x2dbbc9bcc89fc6d05f373d7e15a07cc817ebf05da36109954fbd669d8b508e281f597db1971820e967d0858ae094063bd7f5fdec28680b0c0b788f3410a038506ebaefd7b484c9fe77afe6a11c48877eab28c77f684aa422a7972d99ac6cf0207855becbfa17b4977375a164dc8221067f9d6e0fb1afb550d02baadf735226d47ed2128447100a4133baeabbb97af269d64e5de30137565496c43dd5100100941a9282be548f604ef46f27fd49d81cdc700f4dc554f7ea985233885a84867c7c357f3a462e0cccd46ff7ef3ea8b0aaa93cc0ce920e93c0f14c1c04642f93986870f02b0b019a0620978d2ac39c60c10e50a6e87821821261482d45938460c018, 0x98f754d6d699b16182f85313d193f5f15243d968f78967deecfb1bfae0646183da9bbd9947a8a15c26a9d1cf8601432abf93c00b089b3e1ff713a7a472e6840191fbed4f76338c56add2943c82d140312d8c70286e99342c93c238dac2080000d74e189d997a4335e7dbf42641fafeb1f956fc4e92e0c3e6c1a1ddda182eeec5bb7abf7a3fbe4de0e98613f6bf7fe7f4326133b41856c381ee2198f8101009c3ef1c868f67dc746d9b7f42b872cd9df157a0b8f3e07dd55533472028692d44c45dfebb0ed8b6d71ce776ffecc2404e810d846828e83f95cc81c02060f06902005c06808a1ee0c61d385e8e90c01c0882500283321821c204b251ca902210018, 0x32c3e63c7b1f4969e2c08b56828ae013bf86582997ede8071c1fdcffc571eecc102f26772afb358a6d5567670fbfcaf91ba055b4a0c5a7f21a12db8d33787a907be7c92b967eef7eb0b0656deb80352532d84d7b66fda44faa02a99da64c04300ed1177890f01351a98034fab27524e87e1d0a96a10d5fd4354829b757b8a00024eec21ed88ff1b0096fc622178fb1a63e6ecb1951060690dad03be58a840a4c5385bec6a693d1bdc9f00c0db79d8760971842d67af8b30919456bc98413843c0230057cf17f49b1eebd65efa3ef377d6c580a325242cbff65a5e7c7890400b005c0a84060e60660f972bf879621e19a0dcfecfcc0961601a8581a5682012008, 0x8fe514a7118b3f3d7501189176198d0a3201876f5a56187497f9cc58c236e941159ed1f167280f06780009286090c51c8793414108c2f74981833480d904a68747023d5a3e380687827268117cd72768053936167bfa00a82380495a34cdc0470183c04c9e2a2cd6aa8e9494b9223051e15ae1ec182d614c009a28715ce28cc51e531e18593fac160904b899020a1c8d02e0f5951100c141ac03b97811102887a7bf3d73914f96716506357440b9fb1b41bc695072fb088571a8854e67e7478559fd08f6d6f49f7a707c6471a113b25634c06134df141f80850076051d810285a257e65a1600661c107e5879260000c52bd68bf0110124143a501129260409c, 0x7d9d2027508bc602000247009b52610a92acbd86f40ab970c4d28830591662d071edf2427cf02772db581f4da936a6d7e5d1ac14c2c1809d834270cb1b178a20145acfbd9671d4a9e155919d31c877063357d84b27e3272d009791400100ac30569d037a4deebd8bcd28d587a7e4d756c1c20d755040a0609143ae2c42b2bc1c191961e1cf128919b8aa0912178b5062c300a0b830b0184040d018609294084c246bc17996154cd4f8b864e9c85a18d02633065305127a944afab99f40952c2c70a8fe871cfb7c966930a56fdd00581b06580b23d7e3a18979f3e0a5ca4284582807473ce1861a20d055ffaf8620e00600ca4015e1940e6062f567ff9a20a080, 0x135ffbfd1017f2827e37a0738e4b4de2b7e1b5622771f077da6dabbf5704244c4ae91ef8cd6483907f103c9e6a3534c6d33cd948fa41ab9fd4d24fd31a2dcab87c3d563c07e83785e2b7161bed90f772b9f7c94a02a8914fcf9398998d20fc000448c87f6e6fdc8f36c7d8783c75657f1bd5bbdd9df474eaf97812bbc12afa70495971e95f0a8b792ad06790ba506207800015e321353ccc5e761fff12940854676fbf3e5d1d7c1f3cdd1bf7b0dcc60d925e06f6680494440f6df3954687a8247280eac914fabad47f3d9c960748b5973cd05c269c1873f2b1abe0c5c34284d82003c77cc1820a212bf550ea8a20200220f94006e1001e00a15d4a7e9800a080, 0x23492136c867e516130f93ae37fafa640806f074592847171b4c4dc7ce1388f42d7f8bc6108c24dfc59a0741f95b986f6558c8045068a30090b9a3e5565bf0500edd71ebe4946dfe2f8ac9661c5d070ca10a5b2fc91ea6078ba92e99af6c00045fe1e4d8158829f4c3b5238d758b182ece15b6edb1bafc5ab148afe9d7bc889036820204e0f97f975d30a92dfc78cf9d5008b9e330a61e7056d03bf593940acc5893b9402d6193fba6055168c9af4a56b009c3c4787ced9048476bdbe46bd074253d157ff90e10e5edb59ad11b264ff7095415b3596049ddf1e7e5a7d84c18702fd57d6640e2164003d247469821209c0fd56c28e016166028d83fd79401a09c]
def S_INNER_10 : List Nat := [0x6e9e9fd54cfbd6959d72334fb661be472fed385abffd0f1f3d6fee8d1713c2b8525a688c8590a07112d08550c2cc245199153c4c28c43b0ce63a5f1cdd603870131023c5e51743aa5f85c201d02df1febafbc74f0b8fb562e0281dc58904f820553abf8a469aa209716a4d6bed12c1924a1dea1abfe684144839ba9f039e62ec50248c82a1729c46d2a048a950a5a448c52095515514641c1ae6058d911100941a980191dff35ac7b218c293466aacb3147e08c50713f8d8610ea816c636dc6c357f14072c0dc8d67eb706877c93ae206248460145e950f01c5204604150146878072f34218e0220c105a7879040011c7815acf90114166141a545939a408098, 0x2f19dce8c1e10025c2480ecca9b156bf9a4fd8853d9c9f6a90c6d2f3fe70e4d067430599d48e8a5cf62a24de74402c0af5f580c800ad2d67fdc3d7af454a40c069baa66ed5133c563eed66700665847b9b20085409419227c4bf14992c0458240525a709ba02b210603a2e2ff18871b897c7b6af0de02e8089721d60013c5cbc37c3afef2568050e65a88e9f41af5c3c020632f014a73eec42f6189d038508d4297c8e268f751e43c36006743bba291a6545851e145381413ae9738924ff704457afea90860d85c058ba4101907ad228254c8d8345e912a329fde685b21b9cb85ad6fa1aa19616007c2dc5069640c01a7a1d2c0d21120600e8ad2a468e40201c, 0x5051235fce65437cf7784ab2aa9e2ae358ac87b0ec47770e7b2bd58a46440080ca81528400e8a4825f0b19a06e5084a0488e9b0b2ecac9b03c89878df2022d870ea8c12f100db500fa89470c795358931dc401eabd5016825ad0e102a2424040526ac46346c067a10d7a8453f009a6165caf01156356ba040020b50460416d06ed2160c66629c467b08af3b795277e507406492042652c484c00252111102884504474f49f26222e3f5869d39bb20e641308d4901c9599524a562166078f0682747031380ec4c5e300a3dfae6c91488474c7c81831a820e54060506784858c022959526201814217aaa2ad00e00c186023880d6008204208288259114008094, 0x2dbbc9bcc89fc6d05f373d7e15a07cc817ebf05da36109954fbd669d8b508e281f597db1971820e967d0858ae094063bd7f5fdec28680b0c0b788f3410a038506ebaefd7b484c9fe77afe6a11c48877eab28c77f684aa422a7972d99ac6cf0207855becbfa17b4977375a164dc8221067f9d6e0fb1afb550d02baadf735226d47ed2128447100a4133baeabbb97af269d64e5de30137565496c43dd5100100941a9282be548f604ef46f27fd49d81cdc700f4dc554f7ea985233885a84867c7c357f3a462e0cccd46ff7ef3ea8b0aaa93cc0ce920e93c0f14c1c04642f93986870f02b0b019a0620978d2ac39c60c10e50a6e87821821261482d45938460c018, 0x98f754d6d699b16182f85313d193f5f15243d968f78967deecfb1bfae0646183da9bbd9947a8a15c26a9d1cf8601432abf93c00b089b3e1ff713a7a472e6840191fbed4f76338c56add2943c82d140312d8c70286e99342c93c238dac2080000d74e189d997a4335e7dbf42641fafeb1f956fc4e92e0c3e6c1a1ddda182eeec5bb7abf7a3fbe4de0e98613f6bf7fe7f4326133b41856c381ee2198f8101009c3ef1c868f67dc746d9b7f42b872cd9df157a0b8f3e07dd55533472028692d44c45dfebb0ed8b6d71ce776ffecc2404e810d846828e83f95cc81c02060f06902005c06808a1ee0c61d385e8e90c01c0882500283321821c204b251ca902210018, 0x32c3e63c7b1f4969e2c08b56828ae013bf86582997ede8071c1fdcffc571eecc102f26772afb358a6d5567670fbfcaf91ba055b4a0c5a7f21a12db8d33787a907be7c92b967eef7eb0b0656deb80352532d84d7b66fda44faa02a99da64c04300ed1177890f01351a98034fab27524e87e1d0a96a10d5fd4354829b757b8a00024eec21ed88ff1b0096fc622178fb1a63e6ecb1951060690dad03be58a840a4c5385bec6a693d1bdc9f00c0db79d8760971842d67af8b30919456bc98413843c0230057cf17f49b1eebd65efa3ef377d6c580a325242cbff65a5e7c7890400b005c0a84060e60660f972bf879621e19a0dcfecfcc0961601a8581a5682012008, 0x8fe514a7118b3f3d7501189176198d0a3201876f5a56187497f9cc58c236e941159ed1f167280f06780009286090c51c8793414108c2f74981833480d904a68747023d5a3e380687827268117cd72768053936167bfa00a82380495a34cdc0470183c04c9e2a2cd6aa8e9494b9223051e15ae1ec182d614c009a28715ce28cc51e531e18593fac160904b899020a1c8d02e0f5951100c141ac03b97811102887a7bf3d73914f96716506357440b9fb1b41bc695072fb088571a8854e67e7478559fd08f6d6f49f7a707c6471a113b25634c06134df141f80850076051d810285a257e65a1600661c107e5879260000c52bd68bf0110124143a501129260409c, 0x7d9d2027508bc602000247009b52610a92acbd86f40ab970c4d28830591662d071edf2427cf02772db581f4da936a6d7e5d1ac14c2c1809d834270cb1b178a20145acfbd9671d4a9e155919d31c877063357d84b27e3272d009791400100ac30569d037a4deebd8bcd28d587a7e4d756c1c20d755040a0609143ae2c42b2bc1c191961e1cf128919b8aa0912178b5062c300a0b830b0184040d018609294084c246bc17996154cd4f8b864e9c85a18d02633065305127a944afab99f40952c2c70a8fe871cfb7c966930a56fdd00581b06580b23d7e3a18979f3e0a5ca4284582807473ce1861a20d055ffaf8620e00600ca4015e1940e6062f567ff9a20a080, 0x135ffbfd1017f2827e37a0738e4b4de2b7e1b5622771f077da6dabbf5704244c4ae91ef8cd6483907f103c9e6a3534c6d33cd948fa41ab9fd4d24fd31a2dcab87c3d563c07e83785e2b7161bed90f772b9f7c94a02a8914fcf9398998d20fc000448c87f6e6fdc8f36c7d8783c75657f1bd5bbdd9df474eaf97812bbc12afa70495971e95f0a8b792ad06790ba506207800015e321353ccc5e761fff12940854676fbf3e5d1d7c1f3cdd1bf7b0dcc60d925e06f6680494440f6df3954687a8247280eac914fabad47f3d9c960748b5973cd05c269c1873f2b1abe0c5c34284d82003c77cc1820a212bf550ea8a20200220f94006e1001e00a15d4a7e9800a080, 0x23492136c867e516130f93ae37fafa640806f074592847171b4c4dc7ce1388f42d7f8bc6108c24dfc59a0741f95b986f6558c8045068a30090b9a3e5565bf0500edd71ebe4946dfe2f8ac9661c5d070ca10a5b2fc91ea6078ba92e99af6c00045fe1e4d8158829f4c3b5238d758b182ece15b6edb1bafc5ab148afe9d7bc889036820204e0f97f975d30a92dfc78cf9d5008b9e330a61e7056d03bf593940acc5893b9402d6193fba6055168c9af4a56b009c3c4787ced9048476bdbe46bd074253d157ff90e10e5edb59ad11b264ff7095415b3596049ddf1e7e5a7d84c18702fd57d6640e2164003d247469821209c0fd56c28e016166028d83fd79401a09c]
def S_OUTER : List Nat := [0x38768155abf00e2c7187fa70bf8a0f54bda4bd262f5bd7f2830798fb0a31e018697ecca5d1831762298fca6ff74fd8e51241b9346aa185655c4afb0a67eff010622015bb409e34abcbb2bdf4061d4004010cce038111b307c5ab32810a2480002fa1c551e1913964c6a7d7f3371e0e1aa3c5c7a17d7f67120c113b18e5d65030356d3571f0fd6fae5c7d6a36efdbbff3ec46d0b265b776588e6606dd9901001076e14a17bbf8b7e8fe670d2401aae8be44460a1753dda0447121b8188436000070fac6c47b8fb02792c25b109fb3d0aa5ac8910199383101844c04002591086878f42b03e07c084056d880680e40e01878782ca4e0060c000ad808280640c008, 0x4fd83910389e6a9071051d3a9e2128e89fad0870a779e06f5f9e8c95b424620c52f33f4a647c8a0072f2b19a9cb5267682156448e0c8ab9e77da5a081bd9f2d07a784ebc03ed8d4436b707700ff8315aa0580b4caea9902fe1163fc9ac247c102854a5021866fc3e4aadbf5a108e4f500fdfd21ed9fe4cf01c1a1b97214854ac19f73bfd179beba0acda26bfabd3fa73c00083596014649c16261bbd10110088756dff5fab16b9d9ecf70f9431900fb4b45d0eff5707db5442a98016c412744867dfc7f9ede7d7a7804a3b788a7ba1ff4e081a268e939b8e0814064244d01ca050f3ac77a16c0640faa5a8438c60c09a78b36cb101860220ca2d1c839e404098, 0x205c5a08961f457a4cbd7ba61b8114808d8108ba3363706dae3c7da51d312e8c3716d41eeb9bb626305de6ffa50ff26041fce068b8a12f1f6651bb7cbdd60ae87872b4c215919b0509eac535d3fdf0a189d10728a3db964a813aab8da66024147a9a690e1b74757ff7fd6dcb59a26a403fd5cf59e39fef9288398ad7a55870a81a760a0c06168a00303f271bbdf3b3e9be68c7f151b446fc964207a50900009c5a90767f8f8500f5c5ff87f641ca4f95f359cdf5039cdb9106278016a6daf87c057d2f1aa068430e6a781bd5a282359d234c30a54940122e84040242378ad4c022a61159209e04007aa825540e20c1942a9bc47520160020838845910800c014, 0x42f86d6c801f6ac23927af2400ca44a93fa75045b349889853d475bb82460e8c12eea3d0fb96049b009036c56ba682300dbc4cd8b8299986b1a8aa5696e440e8115280021419a0411880485c202550808053407a63c08002a72ca1c5216808302e9e23fd25884100964d64d7b760a2c9964d93ea738c1cb40402091671c09e8800a4c81ad80280388a5a250b2dd7b2211328186051050e94064424e791000294178c7421cf034c18e0bf6e31becb162cc634406653249384041d30408486dc543715287aa0998e1a4a780d93c16bf5dc4a506335c9400a02100a01402782d8c82074c34b00960421baaad5d50e00e014085a04a7a01004008a8851000620c010, 0x61a4a057c01ef823a87ab05d01ea20229600308ec7d5019a4414f4d37d36a26c11bc2342397e0cc61170b3010d12f8135ac84c24ba2ca50a76818bd5529450b81e4fd12bb2efacaf0652510c3260a20c1a575c4f2ae2b107ca1084c92d00201077b8d0371e184394964a30b03cf5d64e260577d04d259ff6bd70b03ca174ca2c00025a1c1883e3b1ca780d028702d0220340e60000016eb8caf6048d02950840150775a16014b18a4ea24dc0f58cc308a6650a7c7d97e95c0f432983c4b3040802722d7df19bc3e395cf8100e56c936c0a58460498995bd6b9bfe283c6c68cb005f3ec7f60681640f970f0039601e188256ca87dc0061621ea7836c79e016088]

def evalSliceQ (idx : Nat) : Nat :=
  let outer := (0 <<< 4) ||| (idx >>> 12)
  let baseQ := evalListXor B_OUTER.reverse outer 0
  evalListXor B_INNER (idx &&& 0xfff) baseQ

def evalSliceS (idx : Nat) : Nat :=
  let outer := (0 <<< 4) ||| (idx >>> 12)
  let baseS := evalListXor S_OUTER.reverse outer 0
  evalListXor S_INNER (idx &&& 0xfff) baseS

def packQrest85 : Nat → Nat → Nat
  | _, 0 => 0
  | q, n + 1 => packQrest85 q n ||| (evalQrest q (mu85 n) <<< (8 * n))

private theorem packQrest85_byte (q : Nat) :
    ∀ n k, k < n → ((packQrest85 q n >>> (8 * k)) &&& 0xff) = evalQrest q (mu85 k)
  | 0, _, hk => by omega
  | n + 1, k, hk => by
    unfold packQrest85
    have hlt : ∀ m, packQrest85 q m < 1 <<< (8 * m) := by
      intro m; induction m with
      | zero => unfold packQrest85; decide
      | succ m ihm =>
        unfold packQrest85
        have hev : evalQrest q (mu85 m) < 256 := evalQrest_lt256 _ _
        have h1 : packQrest85 q m < 2 ^ (8 * (m + 1)) := by
          have : 1 <<< (8 * m) = 2 ^ (8 * m) := by simp [Nat.shiftLeft_eq]
          have : 2 ^ (8 * m) ≤ 2 ^ (8 * (m + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have h2 : evalQrest q (mu85 m) <<< (8 * m) < 2 ^ (8 * (m + 1)) := by
          rw [Nat.shiftLeft_eq, show 8 * (m + 1) = 8 + 8 * m by omega, Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_right hev (Nat.two_pow_pos _)
        have hlt_or : ∀ a b e, a < 2 ^ e → b < 2 ^ e → (a ||| b) < 2 ^ e := fun a b e ha hb => by
          have hmod : (a ||| b) % 2 ^ e = a ||| b := by
            apply Nat.eq_of_testBit_eq; intro i
            rw [Nat.testBit_mod_two_pow]
            by_cases hi : i < e
            · simp [hi]
            · have hge : e ≤ i := by omega
              have hle : 2 ^ e ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
              simp [hi, Nat.testBit_or, Nat.testBit_lt_two_pow (by omega : a < 2 ^ i), Nat.testBit_lt_two_pow (by omega : b < 2 ^ i)]
          rw [← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos e)
        simpa [Nat.shiftLeft_eq] using hlt_or _ _ (8 * (m + 1)) h1 h2
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hj : j < 8
    · have hff : (0xff : Nat).testBit j = true := by
        match j, hj with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
        | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
      simp only [hff, Bool.and_true]
      by_cases hkn : k < n
      · have hnf : ¬(8 * n ≤ 8 * k + j) := by omega
        simp only [hnf, decide_false, Bool.false_and, Bool.or_false]
        have ih := packQrest85_byte q n k hkn
        have htb := congrArg (fun x => x.testBit j) ih
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, hff, Bool.and_true] at htb
        exact htb
      · have hkeq : k = n := by omega
        subst hkeq
        have hge : 8 * k ≤ 8 * k + j := by omega
        have hsub : 8 * k + j - 8 * k = j := by omega
        have hpf : (packQrest85 q k).testBit (8 * k + j) = false := by
          apply Nat.testBit_lt_two_pow
          have h1 : packQrest85 q k < 2 ^ (8 * k) := by simpa [Nat.shiftLeft_eq] using hlt k
          have h2 : 2 ^ (8 * k) ≤ 2 ^ (8 * k + j) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hge, hsub, hpf]
    · have hff : (0xff : Nat).testBit j = false := by
        apply Nat.testBit_lt_two_pow
        have : 256 ≤ 2 ^ j := by calc (256 : Nat) = 2 ^ 8 := rfl
                                    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hevf : (evalQrest q (mu85 k)).testBit j = false := by
        apply Nat.testBit_lt_two_pow
        have h1 := evalQrest_lt256 q (mu85 k)
        have : 256 ≤ 2 ^ j := by calc (256 : Nat) = 2 ^ 8 := rfl
                                    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hff, hevf]

def checkBasisSyn (q s : Nat) : Bool :=
  strict (packQrest85 q 85) fun tbl =>
  allPow2 8 0 (fun b =>
    (b == 0) || allPow2 3 0 (fun r =>
      let k := pt8 b r
      let v := (tbl >>> (8 * k)) &&& 0xff
      s.testBit ((b - 1) + 256 * r) == tr2 (mulFast b v)))

private theorem checkBasisSyn_spec (q s : Nat) (h : checkBasisSyn q s = true)
    (b r : Nat) (hb1 : 1 ≤ b) (hb2 : b < 256) (hr : r < 8) :
    s.testBit ((b - 1) + 256 * r) = synBit100 q b r := by
  unfold checkBasisSyn at h; rw [strict_eq] at h
  have hb0 := all256_spec _ h b hb2
  simp only [beq_false_of_ne (by omega : b ≠ 0), Bool.false_or] at hb0
  have hr0 := beq_iff_eq.mp (allPow2_spec 3 0 _ hb0 r (Nat.zero_le _) (by omega))
  have hpt := all256_spec _ pts8_all_in_hyperplane b hb2
  simp only [beq_false_of_ne (by omega : b ≠ 0), Bool.false_or] at hpt
  have hptr := allPow2_spec 3 0 _ hpt r (Nat.zero_le _) (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hptr
  rw [packQrest85_byte q 85 (pt8 b r) hptr.1] at hr0
  exact hr0

private theorem basis_syn_0 : checkBasisSyn 0x5a1ac10001 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c = true := by decide
private theorem basis_syn_1 : checkBasisSyn 0xc90f930002 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 = true := by decide
private theorem basis_syn_2 : checkBasisSyn 0x4ded40004 0x6e9e9fd54cfbd6959d72334fb661be472fed385abffd0f1f3d6fee8d1713c2b8525a688c8590a07112d08550c2cc245199153c4c28c43b0ce63a5f1cdd603870131023c5e51743aa5f85c201d02df1febafbc74f0b8fb562e0281dc58904f820553abf8a469aa209716a4d6bed12c1924a1dea1abfe684144839ba9f039e62ec50248c82a1729c46d2a048a950a5a448c52095515514641c1ae6058d911100941a980191dff35ac7b218c293466aacb3147e08c50713f8d8610ea816c636dc6c357f14072c0dc8d67eb706877c93ae206248460145e950f01c5204604150146878072f34218e0220c105a7879040011c7815acf90114166141a545939a408098 = true := by decide
private theorem basis_syn_3 : checkBasisSyn 0x469bd40008 0x2f19dce8c1e10025c2480ecca9b156bf9a4fd8853d9c9f6a90c6d2f3fe70e4d067430599d48e8a5cf62a24de74402c0af5f580c800ad2d67fdc3d7af454a40c069baa66ed5133c563eed66700665847b9b20085409419227c4bf14992c0458240525a709ba02b210603a2e2ff18871b897c7b6af0de02e8089721d60013c5cbc37c3afef2568050e65a88e9f41af5c3c020632f014a73eec42f6189d038508d4297c8e268f751e43c36006743bba291a6545851e145381413ae9738924ff704457afea90860d85c058ba4101907ad228254c8d8345e912a329fde685b21b9cb85ad6fa1aa19616007c2dc5069640c01a7a1d2c0d21120600e8ad2a468e40201c = true := by decide
private theorem basis_syn_4 : checkBasisSyn 0xd792100010 0x5051235fce65437cf7784ab2aa9e2ae358ac87b0ec47770e7b2bd58a46440080ca81528400e8a4825f0b19a06e5084a0488e9b0b2ecac9b03c89878df2022d870ea8c12f100db500fa89470c795358931dc401eabd5016825ad0e102a2424040526ac46346c067a10d7a8453f009a6165caf01156356ba040020b50460416d06ed2160c66629c467b08af3b795277e507406492042652c484c00252111102884504474f49f26222e3f5869d39bb20e641308d4901c9599524a562166078f0682747031380ec4c5e300a3dfae6c91488474c7c81831a820e54060506784858c022959526201814217aaa2ad00e00c186023880d6008204208288259114008094 = true := by decide
private theorem basis_syn_5 : checkBasisSyn 0x2d69b20020 0x2dbbc9bcc89fc6d05f373d7e15a07cc817ebf05da36109954fbd669d8b508e281f597db1971820e967d0858ae094063bd7f5fdec28680b0c0b788f3410a038506ebaefd7b484c9fe77afe6a11c48877eab28c77f684aa422a7972d99ac6cf0207855becbfa17b4977375a164dc8221067f9d6e0fb1afb550d02baadf735226d47ed2128447100a4133baeabbb97af269d64e5de30137565496c43dd5100100941a9282be548f604ef46f27fd49d81cdc700f4dc554f7ea985233885a84867c7c357f3a462e0cccd46ff7ef3ea8b0aaa93cc0ce920e93c0f14c1c04642f93986870f02b0b019a0620978d2ac39c60c10e50a6e87821821261482d45938460c018 = true := by decide
private theorem basis_syn_6 : checkBasisSyn 0xca9b830040 0x98f754d6d699b16182f85313d193f5f15243d968f78967deecfb1bfae0646183da9bbd9947a8a15c26a9d1cf8601432abf93c00b089b3e1ff713a7a472e6840191fbed4f76338c56add2943c82d140312d8c70286e99342c93c238dac2080000d74e189d997a4335e7dbf42641fafeb1f956fc4e92e0c3e6c1a1ddda182eeec5bb7abf7a3fbe4de0e98613f6bf7fe7f4326133b41856c381ee2198f8101009c3ef1c868f67dc746d9b7f42b872cd9df157a0b8f3e07dd55533472028692d44c45dfebb0ed8b6d71ce776ffecc2404e810d846828e83f95cc81c02060f06902005c06808a1ee0c61d385e8e90c01c0882500283321821c204b251ca902210018 = true := by decide
private theorem basis_syn_7 : checkBasisSyn 0xc705950080 0x32c3e63c7b1f4969e2c08b56828ae013bf86582997ede8071c1fdcffc571eecc102f26772afb358a6d5567670fbfcaf91ba055b4a0c5a7f21a12db8d33787a907be7c92b967eef7eb0b0656deb80352532d84d7b66fda44faa02a99da64c04300ed1177890f01351a98034fab27524e87e1d0a96a10d5fd4354829b757b8a00024eec21ed88ff1b0096fc622178fb1a63e6ecb1951060690dad03be58a840a4c5385bec6a693d1bdc9f00c0db79d8760971842d67af8b30919456bc98413843c0230057cf17f49b1eebd65efa3ef377d6c580a325242cbff65a5e7c7890400b005c0a84060e60660f972bf879621e19a0dcfecfcc0961601a8581a5682012008 = true := by decide
private theorem basis_syn_8 : checkBasisSyn 0xdecac30100 0x8fe514a7118b3f3d7501189176198d0a3201876f5a56187497f9cc58c236e941159ed1f167280f06780009286090c51c8793414108c2f74981833480d904a68747023d5a3e380687827268117cd72768053936167bfa00a82380495a34cdc0470183c04c9e2a2cd6aa8e9494b9223051e15ae1ec182d614c009a28715ce28cc51e531e18593fac160904b899020a1c8d02e0f5951100c141ac03b97811102887a7bf3d73914f96716506357440b9fb1b41bc695072fb088571a8854e67e7478559fd08f6d6f49f7a707c6471a113b25634c06134df141f80850076051d810285a257e65a1600661c107e5879260000c52bd68bf0110124143a501129260409c = true := by decide
private theorem basis_syn_9 : checkBasisSyn 0x9f67f50200 0x7d9d2027508bc602000247009b52610a92acbd86f40ab970c4d28830591662d071edf2427cf02772db581f4da936a6d7e5d1ac14c2c1809d834270cb1b178a20145acfbd9671d4a9e155919d31c877063357d84b27e3272d009791400100ac30569d037a4deebd8bcd28d587a7e4d756c1c20d755040a0609143ae2c42b2bc1c191961e1cf128919b8aa0912178b5062c300a0b830b0184040d018609294084c246bc17996154cd4f8b864e9c85a18d02633065305127a944afab99f40952c2c70a8fe871cfb7c966930a56fdd00581b06580b23d7e3a18979f3e0a5ca4284582807473ce1861a20d055ffaf8620e00600ca4015e1940e6062f567ff9a20a080 = true := by decide
private theorem basis_syn_10 : checkBasisSyn 0x4ebfe50400 0x135ffbfd1017f2827e37a0738e4b4de2b7e1b5622771f077da6dabbf5704244c4ae91ef8cd6483907f103c9e6a3534c6d33cd948fa41ab9fd4d24fd31a2dcab87c3d563c07e83785e2b7161bed90f772b9f7c94a02a8914fcf9398998d20fc000448c87f6e6fdc8f36c7d8783c75657f1bd5bbdd9df474eaf97812bbc12afa70495971e95f0a8b792ad06790ba506207800015e321353ccc5e761fff12940854676fbf3e5d1d7c1f3cdd1bf7b0dcc60d925e06f6680494440f6df3954687a8247280eac914fabad47f3d9c960748b5973cd05c269c1873f2b1abe0c5c34284d82003c77cc1820a212bf550ea8a20200220f94006e1001e00a15d4a7e9800a080 = true := by decide
private theorem basis_syn_11 : checkBasisSyn 0x593ff20800 0x23492136c867e516130f93ae37fafa640806f074592847171b4c4dc7ce1388f42d7f8bc6108c24dfc59a0741f95b986f6558c8045068a30090b9a3e5565bf0500edd71ebe4946dfe2f8ac9661c5d070ca10a5b2fc91ea6078ba92e99af6c00045fe1e4d8158829f4c3b5238d758b182ece15b6edb1bafc5ab148afe9d7bc889036820204e0f97f975d30a92dfc78cf9d5008b9e330a61e7056d03bf593940acc5893b9402d6193fba6055168c9af4a56b009c3c4787ced9048476bdbe46bd074253d157ff90e10e5edb59ad11b264ff7095415b3596049ddf1e7e5a7d84c18702fd57d6640e2164003d247469821209c0fd56c28e016166028d83fd79401a09c = true := by decide
private theorem basis_syn_12 : checkBasisSyn 0x9d7a731000 0x38768155abf00e2c7187fa70bf8a0f54bda4bd262f5bd7f2830798fb0a31e018697ecca5d1831762298fca6ff74fd8e51241b9346aa185655c4afb0a67eff010622015bb409e34abcbb2bdf4061d4004010cce038111b307c5ab32810a2480002fa1c551e1913964c6a7d7f3371e0e1aa3c5c7a17d7f67120c113b18e5d65030356d3571f0fd6fae5c7d6a36efdbbff3ec46d0b265b776588e6606dd9901001076e14a17bbf8b7e8fe670d2401aae8be44460a1753dda0447121b8188436000070fac6c47b8fb02792c25b109fb3d0aa5ac8910199383101844c04002591086878f42b03e07c084056d880680e40e01878782ca4e0060c000ad808280640c008 = true := by decide
private theorem basis_syn_13 : checkBasisSyn 0xf43f902000 0x4fd83910389e6a9071051d3a9e2128e89fad0870a779e06f5f9e8c95b424620c52f33f4a647c8a0072f2b19a9cb5267682156448e0c8ab9e77da5a081bd9f2d07a784ebc03ed8d4436b707700ff8315aa0580b4caea9902fe1163fc9ac247c102854a5021866fc3e4aadbf5a108e4f500fdfd21ed9fe4cf01c1a1b97214854ac19f73bfd179beba0acda26bfabd3fa73c00083596014649c16261bbd10110088756dff5fab16b9d9ecf70f9431900fb4b45d0eff5707db5442a98016c412744867dfc7f9ede7d7a7804a3b788a7ba1ff4e081a268e939b8e0814064244d01ca050f3ac77a16c0640faa5a8438c60c09a78b36cb101860220ca2d1c839e404098 = true := by decide
private theorem basis_syn_14 : checkBasisSyn 0xc83c614000 0x205c5a08961f457a4cbd7ba61b8114808d8108ba3363706dae3c7da51d312e8c3716d41eeb9bb626305de6ffa50ff26041fce068b8a12f1f6651bb7cbdd60ae87872b4c215919b0509eac535d3fdf0a189d10728a3db964a813aab8da66024147a9a690e1b74757ff7fd6dcb59a26a403fd5cf59e39fef9288398ad7a55870a81a760a0c06168a00303f271bbdf3b3e9be68c7f151b446fc964207a50900009c5a90767f8f8500f5c5ff87f641ca4f95f359cdf5039cdb9106278016a6daf87c057d2f1aa068430e6a781bd5a282359d234c30a54940122e84040242378ad4c022a61159209e04007aa825540e20c1942a9bc47520160020838845910800c014 = true := by decide
private theorem basis_syn_15 : checkBasisSyn 0x1895508000 0x42f86d6c801f6ac23927af2400ca44a93fa75045b349889853d475bb82460e8c12eea3d0fb96049b009036c56ba682300dbc4cd8b8299986b1a8aa5696e440e8115280021419a0411880485c202550808053407a63c08002a72ca1c5216808302e9e23fd25884100964d64d7b760a2c9964d93ea738c1cb40402091671c09e8800a4c81ad80280388a5a250b2dd7b2211328186051050e94064424e791000294178c7421cf034c18e0bf6e31becb162cc634406653249384041d30408486dc543715287aa0998e1a4a780d93c16bf5dc4a506335c9400a02100a01402782d8c82074c34b00960421baaad5d50e00e014085a04a7a01004008a8851000620c010 = true := by decide
private theorem basis_syn_16 : checkBasisSyn 0xcf94c80000 0x61a4a057c01ef823a87ab05d01ea20229600308ec7d5019a4414f4d37d36a26c11bc2342397e0cc61170b3010d12f8135ac84c24ba2ca50a76818bd5529450b81e4fd12bb2efacaf0652510c3260a20c1a575c4f2ae2b107ca1084c92d00201077b8d0371e184394964a30b03cf5d64e260577d04d259ff6bd70b03ca174ca2c00025a1c1883e3b1ca780d028702d0220340e60000016eb8caf6048d02950840150775a16014b18a4ea24dc0f58cc308a6650a7c7d97e95c0f432983c4b3040802722d7df19bc3e395cf8100e56c936c0a58460498995bd6b9bfe283c6c68cb005f3ec7f60681640f970f0039601e188256ca87dc0061621ea7836c79e016088 = true := by decide

private theorem evalListXor_syn_match :
    ∀ (qs ss : List Nat) (idx accQ accS : Nat),
    qs.length = ss.length →
    (∀ i, i < qs.length → checkBasisSyn (qs.getD i 0) (ss.getD i 0) = true) →
    (∀ b r, 1 ≤ b → b < 256 → r < 8 → accS.testBit ((b - 1) + 256 * r) = synBit100 accQ b r) →
    ∀ b r, 1 ≤ b → b < 256 → r < 8 →
      (evalListXor ss idx accS).testBit ((b - 1) + 256 * r) = synBit100 (evalListXor qs idx accQ) b r
  | [], [], _, accQ, accS, _, _, hacc, b, r, hb1, hb2, hr => hacc b r hb1 hb2 hr
  | _ :: _, [], _, _, _, hlen, _, _, _, _, _, _, _ => by simp at hlen
  | [], _ :: _, _, _, _, hlen, _, _, _, _, _, _, _ => by simp at hlen
  | q :: qrest, s :: srest, idx, accQ, accS, hlen, hchk, hacc, b, r, hb1, hb2, hr => by
    have hlen' : qrest.length = srest.length := by simp at hlen; exact hlen
    dsimp only [evalListXor]; rw [hlen']
    split
    · apply evalListXor_syn_match qrest srest idx (accQ ^^^ q) (accS ^^^ s) hlen'
      · intro i hi; exact hchk (i + 1) (by simp; omega)
      · intro b' r' hb1' hb2' hr'
        rw [Nat.testBit_xor, synBit100_xor accQ q b' r' hb2', hacc b' r' hb1' hb2' hr']
        have h0 := hchk 0 (by simp)
        simp only [List.getD_cons_zero] at h0
        rw [checkBasisSyn_spec q s h0 b' r' hb1' hb2' hr']
      · exact hb1
      · exact hb2
      · exact hr
    · apply evalListXor_syn_match qrest srest idx accQ accS hlen'
      · intro i hi; exact hchk (i + 1) (by simp; omega)
      · exact hacc
      · exact hb1
      · exact hb2
      · exact hr

private theorem evalSlice_syn_match (idx : Nat) :
    ∀ b r, 1 ≤ b → b < 256 → r < 8 →
      (evalSliceS idx).testBit ((b - 1) + 256 * r) = synBit100 (evalSliceQ idx) b r := by
  unfold evalSliceQ evalSliceS
  apply evalListXor_syn_match B_INNER S_INNER (idx &&& 0xfff) _ _ rfl
  · intro i hi
    match i, hi with
    | 0, _ => exact basis_syn_0
    | 1, _ => exact basis_syn_1
    | 2, _ => exact basis_syn_2
    | 3, _ => exact basis_syn_3
    | 4, _ => exact basis_syn_4
    | 5, _ => exact basis_syn_5
    | 6, _ => exact basis_syn_6
    | 7, _ => exact basis_syn_7
    | 8, _ => exact basis_syn_8
    | 9, _ => exact basis_syn_9
    | 10, _ => exact basis_syn_10
    | 11, _ => exact basis_syn_11
  · apply evalListXor_syn_match B_OUTER.reverse S_OUTER.reverse _ 0 0 rfl
    · intro i hi
      match i, hi with
      | 0, _ => exact basis_syn_16
      | 1, _ => exact basis_syn_15
      | 2, _ => exact basis_syn_14
      | 3, _ => exact basis_syn_13
      | 4, _ => exact basis_syn_12
    · intro b r _ _ _; rw [synBit100_zero]; simp

private theorem baseQ_eq_0 : evalListXor B_OUTER.reverse 0 0 = 0x0 := by decide
private theorem baseS_eq_0 : evalListXor S_OUTER.reverse 0 0 = 0x0 := by decide
private theorem chunk_0_0 : checkChunk [0, 156, 200, 238, 520, 557, 589, 741, 846, 1160, 1441, 1588, 1704, 2119, 2178, 2217, 2408, 2735, 3245, 3253, 3512, 3544, 3623, 3672, 3766, 3771, 3785] S_INNER_10 0 0x0 = true := by decide
private theorem chunk_0_1 : checkChunk [0, 156, 200, 238, 520, 557, 589, 741, 846, 1160, 1441, 1588, 1704, 2119, 2178, 2217, 2408, 2735, 3245, 3253, 3512, 3544, 3623, 3672, 3766, 3771, 3785] S_INNER_10 1 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 = true := by decide
private theorem chunk_0_2 : checkChunk [0, 156, 200, 238, 520, 557, 589, 741, 846, 1160, 1441, 1588, 1704, 2119, 2178, 2217, 2408, 2735, 3245, 3253, 3512, 3544, 3623, 3672, 3766, 3771, 3785] S_INNER_10 2 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c = true := by decide
private theorem chunk_0_3 : checkChunk [0, 156, 200, 238, 520, 557, 589, 741, 846, 1160, 1441, 1588, 1704, 2119, 2178, 2217, 2408, 2735, 3245, 3253, 3512, 3544, 3623, 3672, 3766, 3771, 3785] S_INNER_10 3 0x69983077d86b60d662059ca82b7bf28ca480887cfe50ff6ac6d29c2a5814ead85df476483e72a673b750379f2be7f45be559a414b2a19097e76018eb9f2832b062fd3f7de76db43a183d15ac31e560a7030f582b6537350d69bd9450236c0c34529e56b80c6fe54ae9bdf89dc3e5c7588588a4f36a44e8b2a953be749438443c3e7458883fe97daea9e0af306e70c7cb95088aba513230d844f2222803840a4c5f9c4ede2dffbff389cd086e786f49f72761c5732e7a21cd0a6a99d5a25d2c1c12381616f5fd4765cebd287977dd489171cc07b5d7f3d27afdf3e7a1991c0c985f16921261e20440ebf7bd450861210477f1c0f1e1941041e3f54b440e412004 = true := by decide
theorem chunk_0 : checkChunk [0, 156, 200, 238, 520, 557, 589, 741, 846, 1160, 1441, 1588, 1704, 2119, 2178, 2217, 2408, 2735, 3245, 3253, 3512, 3544, 3623, 3672, 3766, 3771, 3785] S_INNER 0 0x0 = true := by
  have hx0 : (0x0 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c := by decide
  have hx1 : (0x0 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 := by decide
  have hx2 : (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x69983077d86b60d662059ca82b7bf28ca480887cfe50ff6ac6d29c2a5814ead85df476483e72a673b750379f2be7f45be559a414b2a19097e76018eb9f2832b062fd3f7de76db43a183d15ac31e560a7030f582b6537350d69bd9450236c0c34529e56b80c6fe54ae9bdf89dc3e5c7588588a4f36a44e8b2a953be749438443c3e7458883fe97daea9e0af306e70c7cb95088aba513230d844f2222803840a4c5f9c4ede2dffbff389cd086e786f49f72761c5732e7a21cd0a6a99d5a25d2c1c12381616f5fd4765cebd287977dd489171cc07b5d7f3d27afdf3e7a1991c0c985f16921261e20440ebf7bd450861210477f1c0f1e1941041e3f54b440e412004 := by decide
  have h01 : checkChunk [0, 156, 200, 238, 520, 557, 589, 741, 846, 1160, 1441, 1588, 1704, 2119, 2178, 2217, 2408, 2735, 3245, 3253, 3512, 3544, 3623, 3672, 3766, 3771, 3785] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x0 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_0_0, by rw [hx1]; exact chunk_0_1⟩
  have h23 : checkChunk [0, 156, 200, 238, 520, 557, 589, 741, 846, 1160, 1441, 1588, 1704, 2119, 2178, 2217, 2408, 2735, 3245, 3253, 3512, 3544, 3623, 3672, 3766, 3771, 3785] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_0_2, by rw [hx2]; exact chunk_0_3⟩
  change checkChunk [0, 156, 200, 238, 520, 557, 589, 741, 846, 1160, 1441, 1588, 1704, 2119, 2178, 2217, 2408, 2735, 3245, 3253, 3512, 3544, 3623, 3672, 3766, 3771, 3785] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x0 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_0_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (0, 0x0, [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50]),
  (156, 0x513ab30390, [0, 5, 8, 20, 29, 58, 9, 63, 12, 10, 43, 71, 51], [0, 5, 8, 20, 29, 58, 9, 63, 12, 10, 43, 71, 51], [0, 5, 8, 20, 29, 58, 9, 63, 12, 10, 43, 71, 51]),
  (200, 0x2431610130, [0, 1, 2, 31, 12, 16, 38, 17, 34, 51], [0, 1, 2, 31, 12, 16, 38, 17, 34, 51], [0, 1, 2, 31, 12, 16, 38, 17, 34, 51]),
  (238, 0x3f72f20770, [0, 2, 4, 9, 73, 5, 39, 8, 30, 18], [0, 2, 4, 9, 73, 5, 39, 8, 30, 18], [0, 2, 4, 9, 73, 5, 39, 8, 30, 18]),
  (520, 0xda14170104, [0, 1, 3, 28, 4, 14, 7, 67, 20, 16, 38, 74, 47, 50], [0, 1, 3, 28, 4, 49, 7, 25, 67, 72, 14, 16, 74], [0, 1, 3, 28, 4, 40, 7, 72, 47, 74, 79]),
  (557, 0xd6d7930b44, [0, 1, 3, 5, 24, 78, 45, 64, 14, 68], [0, 1, 3, 5, 24, 78, 45, 64, 14, 68], [0, 1, 3, 5, 24, 78, 45, 64, 14, 68]),
  (589, 0x3125a20b24, [0, 2, 4, 9, 73, 5, 25, 39, 18, 41, 48], [0, 2, 4, 9, 73, 5, 25, 39, 18, 41, 48], [0, 2, 4, 9, 73, 5, 25, 39, 18, 41, 48]),
  (741, 0xf2e6f20a74, [0, 1, 7, 72, 79, 9, 20, 73, 35, 34, 17, 51, 18], [0, 1, 7, 72, 79, 9, 20, 73, 34, 51, 17, 32], [0, 1, 7, 72, 79, 9, 20, 73, 34, 51, 17, 32]),
  (846, 0x603e61072c, [0, 1, 2, 3, 18, 26, 70, 46], [0, 1, 2, 3, 18, 26, 70, 46], [0, 1, 2, 3, 18, 26, 70, 46]),
  (1160, 0xc057400112, [0, 3, 5, 81, 7, 20, 67, 37, 25, 36, 50, 14], [0, 3, 5, 81, 7, 14, 15, 28, 66, 37, 82, 36], [0, 3, 5, 81, 7, 14, 49, 36, 66, 25, 37, 67]),
  (1441, 0xcba226085a, [0, 7, 8, 16, 36, 78, 60], [0, 7, 8, 16, 36, 78, 60], [0, 7, 8, 16, 36, 78, 60]),
  (1588, 0x5f28a402c6, [0, 5, 7, 24, 58, 9, 14, 46, 43, 63, 31, 48, 18], [0, 5, 7, 24, 58, 9, 14, 63, 43, 82, 31, 12, 18], [0, 5, 7, 24, 58, 9, 14, 63, 64, 48, 82, 31, 65]),
  (1704, 0xe12170156, [0, 1, 2, 10, 5, 12, 14, 39, 50, 29, 63, 58, 59], [0, 1, 2, 10, 5, 9, 73, 59, 63], [0, 1, 2, 64, 5, 78, 63, 73, 9, 59]),
  (2119, 0xff94910e21, [0, 2, 4, 59, 10, 19, 36, 21, 28, 38, 40, 48, 49], [0, 2, 4, 59, 10, 18, 49, 28, 40, 14], [0, 2, 4, 59, 10, 19, 21, 28, 49, 14, 40, 18]),
  (2178, 0xc337340411, [0, 3, 5, 7, 23, 46, 17, 16, 47, 62, 18], [0, 3, 5, 7, 14, 23, 46, 17, 24, 16, 47, 62, 18], [0, 3, 5, 7, 23, 46, 17, 16, 47, 62, 18]),
  (2217, 0xc0e6630951, [0, 1, 2, 72, 3, 18, 15, 9, 28, 40, 49, 14], [0, 1, 2, 54, 3, 21, 68, 28, 58, 14, 49, 47, 18], [0, 1, 2, 54, 3, 9, 15, 21, 14, 28, 40, 82, 17]),
  (2408, 0x25b9e70169, [0, 4, 7, 20, 14, 16, 22, 82, 24, 36, 37, 66], [0, 4, 7, 20, 14, 16, 22, 82, 24, 36, 49, 44], [0, 4, 7, 20, 14, 16, 22, 82, 24, 36, 37, 66]),
  (2735, 0x15e0a70f55, [0, 3, 5, 9, 59, 16, 7, 20, 17, 24, 30, 77], [0, 3, 5, 9, 59, 16, 7, 20, 17, 54, 77, 30, 24], [0, 3, 5, 9, 59, 16, 7, 20, 17, 24, 30, 77]),
  (3245, 0x968e050b53, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (3253, 0x8f41530ad3, [0, 6, 7, 56, 9, 63, 30, 17, 24, 68, 51, 34], [0, 6, 7, 82, 36, 55, 13, 56, 9, 17, 34, 51, 68], [0, 6, 7, 56, 9, 63, 30, 68, 17, 51, 34]),
  (3512, 0xd1484301db, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (3544, 0x36ba7201bb, [0, 1, 2, 76, 4, 8, 42, 44, 17, 56, 51, 5, 25], [0, 1, 2, 22, 4, 6, 8, 50, 68, 14, 17, 39, 12], [0, 1, 2, 22, 4, 17, 51, 68, 34]),
  (3623, 0xd5b7e70e47, [0, 2, 3, 29, 40, 5, 41, 18, 14, 49, 28], [0, 2, 3, 29, 40, 5, 41, 18, 14, 49, 28], [0, 2, 3, 29, 40, 5, 41, 18, 14, 49, 28]),
  (3672, 0xa36d6201a7, [0, 1, 2, 22, 5, 41, 33, 18, 61], [0, 1, 2, 22, 5, 41, 33, 18, 61], [0, 1, 2, 64, 5, 41, 61, 18, 33]),
  (3766, 0x9c1f9006d7, [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71]),
  (3771, 0x848d540dd7, [0, 5, 8, 20, 29, 79, 83], [0, 5, 8, 20, 29, 79, 83], [0, 5, 8, 20, 29, 79, 83]),
  (3785, 0xeac5150937, [0, 1, 2, 31, 64, 76, 5, 14, 18, 28, 40], [0, 1, 2, 31, 64, 76, 5, 14, 18, 28, 40], [0, 1, 2, 31, 64, 76, 5, 14, 18, 28, 40]),
]
private theorem chunk_0_hits_killed :
    ([0, 156, 200, 238, 520, 557, 589, 741, 846, 1160, 1441, 1588, 1704, 2119, 2178, 2217, 2408, 2735, 3245, 3253, 3512, 3544, 3623, 3672, 3766, 3771, 3785]).all (fun idx12 =>
      chunk_0_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x0 == e.2.1) &&
        checkWit100 (scaleQ40 1 e.2.1) e.2.2.1 &&
        checkWit100 (scaleQ40 214 e.2.1) e.2.2.2.1 &&
        checkWit100 (scaleQ40 215 e.2.1) e.2.2.2.2)) = true := by
  decide

private theorem chunk_0_kill (idx12 c_sc α : Nat)
    (h12 : idx12 < 4096) (hc : c_sc = 1 ∨ c_sc = 214 ∨ c_sc = 215) (hα : α < 256)
    (hm0 : M0_q40_100 (evalSliceQ ((0 <<< 12) ||| idx12)) ≥ 39) :
    ∃ k, k < 85 ∧ PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ ((0 <<< 12) ||| idx12))) α (mu85 k) = 0 := by
  have hfull : ((0 <<< 12) ||| idx12) >>> 12 = 0 ∧ ((0 <<< 12) ||| idx12) &&& 0xfff = idx12 := by
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : 12 ≤ 12 + i := by omega
      have hsub : 12 + i - 12 = i := by omega
      have hlt : idx12.testBit (12 + i) = false := by
        apply Nat.testBit_lt_two_pow
        have : 4096 ≤ 2 ^ (12 + i) := by
          calc (4096 : Nat) = 2 ^ 12 := rfl
            _ ≤ 2 ^ (12 + i) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hge, hsub, hlt]
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h12i : i < 12
      · have hf : ¬(12 ≤ i) := by omega
        have hff : (0xfff : Nat).testBit i = true := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        simp [hf, hff]
      · have hff : (0xfff : Nat).testBit i = false := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        have hlt : idx12.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have : 4096 ≤ 2 ^ i := by
            calc (4096 : Nat) = 2 ^ 12 := rfl
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hff, hlt]
  have hqeq : evalSliceQ ((0 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x0 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 0 = 0 from rfl, baseQ_eq_0]
  have hseq : evalSliceS ((0 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x0 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 0 = 0 from rfl, baseS_eq_0]
  have hcc := checkChunk_spec [0, 156, 200, 238, 520, 557, 589, 741, 846, 1160, 1441, 1588, 1704, 2119, 2178, 2217, 2408, 2735, 3245, 3253, 3512, 3544, 3623, 3672, 3766, 3771, 3785] S_INNER 0 0x0 chunk_0 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((0 <<< 12) ||| idx12)) (evalSliceS ((0 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([0, 156, 200, 238, 520, 557, 589, 741, 846, 1160, 1441, 1588, 1704, 2119, 2178, 2217, 2408, 2735, 3245, 3253, 3512, 3544, 3623, 3672, 3766, 3771, 3785] : List Nat) := by
      have hgo : ∀ (l : List Nat), l.contains idx12 = true → idx12 ∈ l := by
        intro l; induction l with
        | nil => intro h; simp at h
        | cons x xs ih =>
          intro h
          by_cases hxeq : idx12 = x
          · subst hxeq; exact List.Mem.head _
          · simp only [List.contains, List.elem_cons, beq_false_of_ne hxeq] at h
            exact List.Mem.tail _ (ih h)
      exact hgo _ hhit
    have hrow := List.all_eq_true.mp chunk_0_hits_killed idx12 hmem
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
    rcases hrow with ⟨⟨eidx, eq40, w1, w214, w215⟩, _, ⟨⟨⟨⟨_, hqe⟩, hw1⟩, hw214⟩, hw215⟩⟩
    rw [hqeq, hqe]
    rcases hc with rfl | rfl | rfl
    · exact checkWit100_sound _ w1 hw1 α hα
    · exact checkWit100_sound _ w214 hw214 α hα
    · exact checkWit100_sound _ w215 hw215 α hα

private theorem baseQ_eq_1 : evalListXor B_OUTER.reverse 1 0 = 0x9d7a731000 := by decide
private theorem baseS_eq_1 : evalListXor S_OUTER.reverse 1 0 = 0x38768155abf00e2c7187fa70bf8a0f54bda4bd262f5bd7f2830798fb0a31e018697ecca5d1831762298fca6ff74fd8e51241b9346aa185655c4afb0a67eff010622015bb409e34abcbb2bdf4061d4004010cce038111b307c5ab32810a2480002fa1c551e1913964c6a7d7f3371e0e1aa3c5c7a17d7f67120c113b18e5d65030356d3571f0fd6fae5c7d6a36efdbbff3ec46d0b265b776588e6606dd9901001076e14a17bbf8b7e8fe670d2401aae8be44460a1753dda0447121b8188436000070fac6c47b8fb02792c25b109fb3d0aa5ac8910199383101844c04002591086878f42b03e07c084056d880680e40e01878782ca4e0060c000ad808280640c008 := by decide
private theorem chunk_1_0 : checkChunk [83, 118, 277, 477, 596, 638, 797, 824, 839, 937, 982, 1008, 1424, 1430, 1437, 1552, 1558, 1784, 1950, 2334, 2749, 2789, 2816, 2822, 2859, 2998, 3054, 3245, 3326, 3359, 3382, 3569, 3665, 3775, 3795] S_INNER_10 0 0x38768155abf00e2c7187fa70bf8a0f54bda4bd262f5bd7f2830798fb0a31e018697ecca5d1831762298fca6ff74fd8e51241b9346aa185655c4afb0a67eff010622015bb409e34abcbb2bdf4061d4004010cce038111b307c5ab32810a2480002fa1c551e1913964c6a7d7f3371e0e1aa3c5c7a17d7f67120c113b18e5d65030356d3571f0fd6fae5c7d6a36efdbbff3ec46d0b265b776588e6606dd9901001076e14a17bbf8b7e8fe670d2401aae8be44460a1753dda0447121b8188436000070fac6c47b8fb02792c25b109fb3d0aa5ac8910199383101844c04002591086878f42b03e07c084056d880680e40e01878782ca4e0060c000ad808280640c008 = true := by decide
private theorem chunk_1_1 : checkChunk [83, 118, 277, 477, 596, 638, 797, 824, 839, 937, 982, 1008, 1424, 1430, 1437, 1552, 1558, 1784, 1950, 2334, 2749, 2789, 2816, 2822, 2859, 2998, 3054, 3245, 3326, 3359, 3382, 3569, 3665, 3775, 3795] S_INNER_10 1 0x729daab337f4ac7e2398445821a2763c204768d3fc3bae0f7dca934c9b7548a463e5f2c58e6f35be5fcf53217f7afcb892dc64c890c096fcef99b54aaf2a1a100e92fa7e526d0ed4bd55a2451fe547fba0201d344d7b170d423cb45ca64c7c205ec647139d7e85dba908f6b3e9acd7568c121c2edac892721c1b9b899410ee2c099b3bf533ed6dbf9fe5818456a18dda7b2e3d7910812a381062393819100218397ff969e274bf34a980a8a2f03b528bb3694283153a4851529a3056c294043072b0f9897f6e042fa100e06d4d7c59152658eb3357d3912c981a05264257c4487547c77ce1641440c4574d150261208275e84025e19004604bf52c9118618080 = true := by decide
private theorem chunk_1_2 : checkChunk [83, 118, 277, 477, 596, 638, 797, 824, 839, 937, 982, 1008, 1424, 1430, 1437, 1552, 1558, 1784, 1950, 2334, 2749, 2789, 2816, 2822, 2859, 2998, 3054, 3245, 3326, 3359, 3382, 3569, 3665, 3775, 3795] S_INNER_10 2 0x1b059ac4ef9fcca8419dd8f00ad984b084c7e0af026b5165bb180f66c361a27c3e11848db01d93cde89f64be549d08e37785c0dc2261066b08f9ada1300228a06c6fc503b500baeea568b7e92e00275ca32f451f284c22002b81200c852070140c5811ab9111609140b50e2e2a49100e099ab8ddb08c7ac0b54825fd0028aa1037ef637d0c04101136052eb438d14a11ee26b7c341b31ae054901b101a94085466e3b7b7cf8b00c7204da0cc88541b7c940887f03b40699c58f0a98360c9282c6088ef9f8a93434a6fbdc8143aa111845794ec868020435665e9e287db4bc8d02a51556e808610002fa0f0500a000186021980d400041421a80067d51620a084 = true := by decide
private theorem chunk_1_3 : checkChunk [83, 118, 277, 477, 596, 638, 797, 824, 839, 937, 982, 1008, 1424, 1430, 1437, 1552, 1558, 1784, 1950, 2334, 2749, 2789, 2816, 2822, 2859, 2998, 3054, 3245, 3326, 3359, 3382, 3569, 3665, 3775, 3795] S_INNER_10 3 0x51eeb122739b6efa138266d894f1fdd81924355ad10b289845d504d152250ac0348abaedeff1b1119edffdf0dca82cbef7181d20d80015f2bb2ae3e1f8c7c2a000dd2ac6a7f38091d38fa85837f820a302039628e426860aac16a6d129488c347d3f93e9edfedc2e2f1a2f6ef4fbc942264d6352173b8fa0a542856c71ee140c0b196df9cf141200f59dc50681ab7838794e5a0834854680ca9424f59a850a5c297d04c99607081b77aa054a79c5a1496327cf647da781897b4b21cd266b2c1c62c2d0d28e72f7425c7f7369e86e983b2b0496b44ecbe37b79bfe3a1bc8d04f027e2b911819e0c00bd2f3d2d0621c11c0f89ec5501921c41e92d436c0801e00c = true := by decide
theorem chunk_1 : checkChunk [83, 118, 277, 477, 596, 638, 797, 824, 839, 937, 982, 1008, 1424, 1430, 1437, 1552, 1558, 1784, 1950, 2334, 2749, 2789, 2816, 2822, 2859, 2998, 3054, 3245, 3326, 3359, 3382, 3569, 3665, 3775, 3795] S_INNER 0 0x38768155abf00e2c7187fa70bf8a0f54bda4bd262f5bd7f2830798fb0a31e018697ecca5d1831762298fca6ff74fd8e51241b9346aa185655c4afb0a67eff010622015bb409e34abcbb2bdf4061d4004010cce038111b307c5ab32810a2480002fa1c551e1913964c6a7d7f3371e0e1aa3c5c7a17d7f67120c113b18e5d65030356d3571f0fd6fae5c7d6a36efdbbff3ec46d0b265b776588e6606dd9901001076e14a17bbf8b7e8fe670d2401aae8be44460a1753dda0447121b8188436000070fac6c47b8fb02792c25b109fb3d0aa5ac8910199383101844c04002591086878f42b03e07c084056d880680e40e01878782ca4e0060c000ad808280640c008 = true := by
  have hx0 : (0x38768155abf00e2c7187fa70bf8a0f54bda4bd262f5bd7f2830798fb0a31e018697ecca5d1831762298fca6ff74fd8e51241b9346aa185655c4afb0a67eff010622015bb409e34abcbb2bdf4061d4004010cce038111b307c5ab32810a2480002fa1c551e1913964c6a7d7f3371e0e1aa3c5c7a17d7f67120c113b18e5d65030356d3571f0fd6fae5c7d6a36efdbbff3ec46d0b265b776588e6606dd9901001076e14a17bbf8b7e8fe670d2401aae8be44460a1753dda0447121b8188436000070fac6c47b8fb02792c25b109fb3d0aa5ac8910199383101844c04002591086878f42b03e07c084056d880680e40e01878782ca4e0060c000ad808280640c008 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x1b059ac4ef9fcca8419dd8f00ad984b084c7e0af026b5165bb180f66c361a27c3e11848db01d93cde89f64be549d08e37785c0dc2261066b08f9ada1300228a06c6fc503b500baeea568b7e92e00275ca32f451f284c22002b81200c852070140c5811ab9111609140b50e2e2a49100e099ab8ddb08c7ac0b54825fd0028aa1037ef637d0c04101136052eb438d14a11ee26b7c341b31ae054901b101a94085466e3b7b7cf8b00c7204da0cc88541b7c940887f03b40699c58f0a98360c9282c6088ef9f8a93434a6fbdc8143aa111845794ec868020435665e9e287db4bc8d02a51556e808610002fa0f0500a000186021980d400041421a80067d51620a084 := by decide
  have hx1 : (0x38768155abf00e2c7187fa70bf8a0f54bda4bd262f5bd7f2830798fb0a31e018697ecca5d1831762298fca6ff74fd8e51241b9346aa185655c4afb0a67eff010622015bb409e34abcbb2bdf4061d4004010cce038111b307c5ab32810a2480002fa1c551e1913964c6a7d7f3371e0e1aa3c5c7a17d7f67120c113b18e5d65030356d3571f0fd6fae5c7d6a36efdbbff3ec46d0b265b776588e6606dd9901001076e14a17bbf8b7e8fe670d2401aae8be44460a1753dda0447121b8188436000070fac6c47b8fb02792c25b109fb3d0aa5ac8910199383101844c04002591086878f42b03e07c084056d880680e40e01878782ca4e0060c000ad808280640c008 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x729daab337f4ac7e2398445821a2763c204768d3fc3bae0f7dca934c9b7548a463e5f2c58e6f35be5fcf53217f7afcb892dc64c890c096fcef99b54aaf2a1a100e92fa7e526d0ed4bd55a2451fe547fba0201d344d7b170d423cb45ca64c7c205ec647139d7e85dba908f6b3e9acd7568c121c2edac892721c1b9b899410ee2c099b3bf533ed6dbf9fe5818456a18dda7b2e3d7910812a381062393819100218397ff969e274bf34a980a8a2f03b528bb3694283153a4851529a3056c294043072b0f9897f6e042fa100e06d4d7c59152658eb3357d3912c981a05264257c4487547c77ce1641440c4574d150261208275e84025e19004604bf52c9118618080 := by decide
  have hx2 : (0x1b059ac4ef9fcca8419dd8f00ad984b084c7e0af026b5165bb180f66c361a27c3e11848db01d93cde89f64be549d08e37785c0dc2261066b08f9ada1300228a06c6fc503b500baeea568b7e92e00275ca32f451f284c22002b81200c852070140c5811ab9111609140b50e2e2a49100e099ab8ddb08c7ac0b54825fd0028aa1037ef637d0c04101136052eb438d14a11ee26b7c341b31ae054901b101a94085466e3b7b7cf8b00c7204da0cc88541b7c940887f03b40699c58f0a98360c9282c6088ef9f8a93434a6fbdc8143aa111845794ec868020435665e9e287db4bc8d02a51556e808610002fa0f0500a000186021980d400041421a80067d51620a084 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x51eeb122739b6efa138266d894f1fdd81924355ad10b289845d504d152250ac0348abaedeff1b1119edffdf0dca82cbef7181d20d80015f2bb2ae3e1f8c7c2a000dd2ac6a7f38091d38fa85837f820a302039628e426860aac16a6d129488c347d3f93e9edfedc2e2f1a2f6ef4fbc942264d6352173b8fa0a542856c71ee140c0b196df9cf141200f59dc50681ab7838794e5a0834854680ca9424f59a850a5c297d04c99607081b77aa054a79c5a1496327cf647da781897b4b21cd266b2c1c62c2d0d28e72f7425c7f7369e86e983b2b0496b44ecbe37b79bfe3a1bc8d04f027e2b911819e0c00bd2f3d2d0621c11c0f89ec5501921c41e92d436c0801e00c := by decide
  have h01 : checkChunk [83, 118, 277, 477, 596, 638, 797, 824, 839, 937, 982, 1008, 1424, 1430, 1437, 1552, 1558, 1784, 1950, 2334, 2749, 2789, 2816, 2822, 2859, 2998, 3054, 3245, 3326, 3359, 3382, 3569, 3665, 3775, 3795] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x38768155abf00e2c7187fa70bf8a0f54bda4bd262f5bd7f2830798fb0a31e018697ecca5d1831762298fca6ff74fd8e51241b9346aa185655c4afb0a67eff010622015bb409e34abcbb2bdf4061d4004010cce038111b307c5ab32810a2480002fa1c551e1913964c6a7d7f3371e0e1aa3c5c7a17d7f67120c113b18e5d65030356d3571f0fd6fae5c7d6a36efdbbff3ec46d0b265b776588e6606dd9901001076e14a17bbf8b7e8fe670d2401aae8be44460a1753dda0447121b8188436000070fac6c47b8fb02792c25b109fb3d0aa5ac8910199383101844c04002591086878f42b03e07c084056d880680e40e01878782ca4e0060c000ad808280640c008 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_1_0, by rw [hx1]; exact chunk_1_1⟩
  have h23 : checkChunk [83, 118, 277, 477, 596, 638, 797, 824, 839, 937, 982, 1008, 1424, 1430, 1437, 1552, 1558, 1784, 1950, 2334, 2749, 2789, 2816, 2822, 2859, 2998, 3054, 3245, 3326, 3359, 3382, 3569, 3665, 3775, 3795] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x1b059ac4ef9fcca8419dd8f00ad984b084c7e0af026b5165bb180f66c361a27c3e11848db01d93cde89f64be549d08e37785c0dc2261066b08f9ada1300228a06c6fc503b500baeea568b7e92e00275ca32f451f284c22002b81200c852070140c5811ab9111609140b50e2e2a49100e099ab8ddb08c7ac0b54825fd0028aa1037ef637d0c04101136052eb438d14a11ee26b7c341b31ae054901b101a94085466e3b7b7cf8b00c7204da0cc88541b7c940887f03b40699c58f0a98360c9282c6088ef9f8a93434a6fbdc8143aa111845794ec868020435665e9e287db4bc8d02a51556e808610002fa0f0500a000186021980d400041421a80067d51620a084 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_1_2, by rw [hx2]; exact chunk_1_3⟩
  change checkChunk [83, 118, 277, 477, 596, 638, 797, 824, 839, 937, 982, 1008, 1424, 1430, 1437, 1552, 1558, 1784, 1950, 2334, 2749, 2789, 2816, 2822, 2859, 2998, 3054, 3245, 3326, 3359, 3382, 3569, 3665, 3775, 3795] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x38768155abf00e2c7187fa70bf8a0f54bda4bd262f5bd7f2830798fb0a31e018697ecca5d1831762298fca6ff74fd8e51241b9346aa185655c4afb0a67eff010622015bb409e34abcbb2bdf4061d4004010cce038111b307c5ab32810a2480002fa1c551e1913964c6a7d7f3371e0e1aa3c5c7a17d7f67120c113b18e5d65030356d3571f0fd6fae5c7d6a36efdbbff3ec46d0b265b776588e6606dd9901001076e14a17bbf8b7e8fe670d2401aae8be44460a1753dda0447121b8188436000070fac6c47b8fb02792c25b109fb3d0aa5ac8910199383101844c04002591086878f42b03e07c084056d880680e40e01878782ca4e0060c000ad808280640c008 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_1_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (83, 0x6096431ca0, [0, 1, 3, 26, 70, 49, 15, 21, 58, 54, 80, 68], [0, 1, 3, 18, 4, 15, 83, 48, 65, 54, 68, 80, 37], [0, 1, 3, 18, 4, 15, 66, 37, 58, 68, 54, 80]),
  (118, 0x6c55c716e0, [0, 1, 2, 54, 3, 71, 43, 28, 14, 49, 18, 40], [0, 1, 2, 54, 3, 71, 18, 69, 28, 43, 14, 49, 24], [0, 1, 2, 79, 47, 50, 3, 58, 18, 41, 14, 36, 49, 40]),
  (277, 0xdabc351a88, [0, 1, 3, 5, 25, 43, 66, 58], [0, 1, 3, 5, 25, 43, 66, 58], [0, 1, 3, 5, 25, 43, 66, 58]),
  (477, 0xfe8d541bb8, [0, 1, 7, 9, 67, 73, 33, 12, 69, 40, 60, 38, 16], [0, 1, 7, 9, 67, 73, 12, 69, 34, 38, 60, 48], [0, 1, 7, 9, 67, 73, 12, 69, 34, 38, 60, 48]),
  (596, 0xecaf7512a4, [0, 7, 9, 14, 59, 63, 73], [0, 7, 9, 14, 59, 63, 73], [0, 7, 9, 14, 59, 63, 73]),
  (638, 0xb641d017e4, [0, 1, 3, 28, 4, 14, 6, 73, 23, 58, 40, 54, 63], [0, 1, 3, 28, 4, 49, 6, 58, 68, 54, 80], [0, 1, 3, 28, 4, 40, 6, 23, 54, 68, 53, 50, 31]),
  (797, 0xa8221b8c, [0, 1, 3, 26, 70, 49, 7, 55, 72, 21, 38], [0, 1, 3, 18, 4, 7, 25, 13, 55, 72, 21, 38], [0, 1, 3, 18, 4, 7, 9, 25, 72, 21, 38, 55]),
  (824, 0xc6ba611cc, [0, 1, 2, 31, 3, 73, 9, 28, 16, 58, 40, 41], [0, 1, 2, 31, 3, 73, 9, 28, 16, 58, 40, 41], [0, 1, 2, 31, 3, 73, 9, 28, 16, 58, 40, 41]),
  (839, 0x7ab1231e2c, [0, 2, 4, 59, 9, 15, 5, 41, 61, 33, 18], [0, 2, 4, 59, 9, 7, 67, 5, 41, 61, 33, 18], [0, 2, 4, 59, 9, 15, 14, 67, 5, 41, 48, 33, 61]),
  (937, 0x45c3d1195c, [0, 1, 2, 10, 4, 5, 41, 61, 18, 33], [0, 1, 2, 72, 47, 31, 46, 10, 4, 12, 25, 41, 33, 5], [0, 1, 2, 10, 4, 5, 41, 61, 18, 33]),
  (982, 0x33195416bc, [0, 2, 4, 9, 73, 20, 67, 7, 14], [0, 2, 4, 9, 73, 20, 67, 7, 14], [0, 2, 4, 9, 73, 20, 67, 7, 14]),
  (1008, 0x285ac710fc, [0, 1, 2, 31, 54, 64, 14, 32, 34, 39, 45], [0, 1, 2, 31, 54, 64, 14, 39, 45, 34, 32], [0, 1, 2, 31, 54, 64, 14, 36, 34, 32, 39, 45]),
  (1424, 0x279b1109a, [0, 1, 2, 72, 47, 31, 5, 82, 39, 48, 56, 22, 14], [0, 1, 2, 22, 5, 39, 56, 73], [0, 1, 2, 22, 5, 39, 56, 73]),
  (1430, 0xd3a1a1169a, [0, 1, 2, 50, 22, 81, 4, 9, 20, 67, 14], [0, 1, 2, 50, 22, 81, 4, 9, 20, 67, 14], [0, 1, 2, 50, 22, 81, 4, 9, 20, 67, 14]),
  (1437, 0x1aeb751b9a, [0, 3, 5, 9, 63, 7, 67, 41, 46, 38, 23, 66], [0, 3, 5, 9, 63, 7, 67, 33, 38, 66, 23, 46], [0, 3, 5, 9, 63, 7, 67, 33, 38, 66, 23, 46]),
  (1552, 0x97aea11086, [0, 1, 2, 47, 22, 54, 5, 39, 56, 73], [0, 1, 2, 47, 22, 54, 5, 39, 56, 73], [0, 1, 2, 47, 5, 41, 19, 56, 17, 22, 39, 54]),
  (1558, 0x4676b11686, [0, 1, 2, 22, 14, 32, 28, 49, 18, 40], [0, 1, 2, 79, 14, 17, 21, 28, 40, 49, 18], [0, 1, 2, 22, 14, 18, 28, 40, 49]),
  (1784, 0x79044311f6, [0, 2, 3, 27, 29, 34, 40], [0, 2, 3, 27, 29, 34, 40], [0, 2, 3, 27, 29, 34, 40]),
  (1950, 0x9b5b6179e, [0, 1, 4, 33, 7, 20, 31, 50, 58, 80, 13, 68], [0, 1, 4, 33, 7, 17, 68, 58, 80, 54], [0, 1, 4, 61, 41, 7, 58, 65, 68, 80, 54]),
  (2334, 0x49ec201789, [0, 4, 12, 19, 17, 68, 54, 58, 80], [0, 4, 12, 25, 14, 17, 68, 58, 80, 54], [0, 4, 12, 19, 17, 68, 54, 58, 80]),
  (2749, 0x120a41bd5, [0, 5, 7, 33, 9, 14, 68, 23, 38, 46, 66], [0, 5, 7, 41, 42, 75, 9, 14, 23, 44, 66, 38], [0, 5, 7, 33, 9, 14, 68, 46, 22, 80, 38]),
  (2789, 0x3586401a75, [0, 1, 3, 6, 13, 25, 34, 84], [0, 1, 3, 6, 13, 25, 34, 84], [0, 1, 3, 6, 13, 25, 34, 84]),
  (2816, 0x8525b2100d, [0, 1, 2, 64, 4, 9, 51, 8, 30, 39, 18], [0, 1, 2, 64, 4, 9, 39, 18, 8, 30], [0, 1, 2, 79, 4, 9, 18, 39, 8, 30]),
  (2822, 0x54fda2160d, [0, 1, 2, 10, 9, 14, 20, 67, 7], [0, 1, 2, 74, 9, 14, 20, 67, 7], [0, 1, 2, 10, 7, 47, 50, 79, 9, 14, 20, 67]),
  (2859, 0x86f4e51d4d, [0, 5, 7, 33, 18, 14, 20, 64, 68, 78], [0, 5, 7, 33, 18, 14, 20, 64, 68, 78], [0, 5, 7, 33, 18, 14, 20, 64, 68, 78]),
  (2998, 0x8ef1a416dd, [0, 3, 13, 34, 14, 31, 65, 82, 48], [0, 3, 13, 34, 38, 48, 14, 31, 65, 82], [0, 3, 13, 34, 38, 48, 14, 31, 65, 82]),
  (3054, 0xba5740177d, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
  (3245, 0xbf4761b53, [0, 2, 4, 15, 5, 71, 39, 30, 48, 56, 25], [0, 2, 4, 15, 5, 71, 39, 30, 48, 56, 25], [0, 2, 4, 15, 5, 71, 39, 30, 48, 56, 25]),
  (3326, 0xf6184617f3, [0, 4, 6, 50, 68, 51, 58, 54, 80], [0, 4, 6, 50, 68, 51, 58, 54, 80], [0, 4, 6, 50, 68, 51, 58, 54, 80]),
  (3359, 0xd9dc411f8b, [0, 2, 3, 29, 40, 5, 41, 18, 33, 61], [0, 2, 3, 29, 40, 5, 41, 18, 33, 61], [0, 2, 3, 29, 40, 5, 41, 18, 33, 61]),
  (3382, 0x94b2f316cb, [0, 3, 4, 41, 5, 13, 34, 68, 64, 14, 78], [0, 3, 4, 61, 33, 5, 55, 64, 68, 78, 14], [0, 3, 4, 41, 5, 21, 55, 78, 68, 64, 14]),
  (3569, 0xe6aeb318fb, [0, 1, 2, 31, 5, 41, 18, 33, 61], [0, 1, 2, 31, 5, 41, 18, 33, 61], [0, 1, 2, 31, 5, 41, 18, 33, 61]),
  (3665, 0xb9e22018a7, [0, 2, 3, 34, 13, 40, 11, 73, 33, 61, 41, 18], [0, 2, 3, 34, 13, 40, 11, 73, 33, 61, 41, 18], [0, 2, 3, 34, 13, 40, 11, 73, 33, 61, 41, 18]),
  (3775, 0x8690d21fd7, [0, 1, 2, 47, 74, 14, 66, 37, 28, 69, 18, 41], [0, 1, 2, 47, 74, 14, 66, 37, 28, 69, 18, 41], [0, 1, 2, 47, 74, 14, 66, 37, 28, 69, 18, 41]),
  (3795, 0x20cfd51cb7, [0, 4, 7, 9, 8, 19, 25, 58, 80, 68, 54], [0, 4, 7, 9, 8, 10, 16, 19, 54, 59, 68, 80, 14], [0, 4, 7, 20, 14, 8, 58, 80, 68, 54]),
]
private theorem chunk_1_hits_killed :
    ([83, 118, 277, 477, 596, 638, 797, 824, 839, 937, 982, 1008, 1424, 1430, 1437, 1552, 1558, 1784, 1950, 2334, 2749, 2789, 2816, 2822, 2859, 2998, 3054, 3245, 3326, 3359, 3382, 3569, 3665, 3775, 3795]).all (fun idx12 =>
      chunk_1_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x9d7a731000 == e.2.1) &&
        checkWit100 (scaleQ40 1 e.2.1) e.2.2.1 &&
        checkWit100 (scaleQ40 214 e.2.1) e.2.2.2.1 &&
        checkWit100 (scaleQ40 215 e.2.1) e.2.2.2.2)) = true := by
  decide

private theorem chunk_1_kill (idx12 c_sc α : Nat)
    (h12 : idx12 < 4096) (hc : c_sc = 1 ∨ c_sc = 214 ∨ c_sc = 215) (hα : α < 256)
    (hm0 : M0_q40_100 (evalSliceQ ((1 <<< 12) ||| idx12)) ≥ 39) :
    ∃ k, k < 85 ∧ PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ ((1 <<< 12) ||| idx12))) α (mu85 k) = 0 := by
  have hfull : ((1 <<< 12) ||| idx12) >>> 12 = 1 ∧ ((1 <<< 12) ||| idx12) &&& 0xfff = idx12 := by
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : 12 ≤ 12 + i := by omega
      have hsub : 12 + i - 12 = i := by omega
      have hlt : idx12.testBit (12 + i) = false := by
        apply Nat.testBit_lt_two_pow
        have : 4096 ≤ 2 ^ (12 + i) := by
          calc (4096 : Nat) = 2 ^ 12 := rfl
            _ ≤ 2 ^ (12 + i) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hge, hsub, hlt]
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h12i : i < 12
      · have hf : ¬(12 ≤ i) := by omega
        have hff : (0xfff : Nat).testBit i = true := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        simp [hf, hff]
      · have hff : (0xfff : Nat).testBit i = false := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        have hlt : idx12.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have : 4096 ≤ 2 ^ i := by
            calc (4096 : Nat) = 2 ^ 12 := rfl
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hff, hlt]
  have hqeq : evalSliceQ ((1 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x9d7a731000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 1 = 1 from rfl, baseQ_eq_1]
  have hseq : evalSliceS ((1 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x38768155abf00e2c7187fa70bf8a0f54bda4bd262f5bd7f2830798fb0a31e018697ecca5d1831762298fca6ff74fd8e51241b9346aa185655c4afb0a67eff010622015bb409e34abcbb2bdf4061d4004010cce038111b307c5ab32810a2480002fa1c551e1913964c6a7d7f3371e0e1aa3c5c7a17d7f67120c113b18e5d65030356d3571f0fd6fae5c7d6a36efdbbff3ec46d0b265b776588e6606dd9901001076e14a17bbf8b7e8fe670d2401aae8be44460a1753dda0447121b8188436000070fac6c47b8fb02792c25b109fb3d0aa5ac8910199383101844c04002591086878f42b03e07c084056d880680e40e01878782ca4e0060c000ad808280640c008 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 1 = 1 from rfl, baseS_eq_1]
  have hcc := checkChunk_spec [83, 118, 277, 477, 596, 638, 797, 824, 839, 937, 982, 1008, 1424, 1430, 1437, 1552, 1558, 1784, 1950, 2334, 2749, 2789, 2816, 2822, 2859, 2998, 3054, 3245, 3326, 3359, 3382, 3569, 3665, 3775, 3795] S_INNER 0 0x38768155abf00e2c7187fa70bf8a0f54bda4bd262f5bd7f2830798fb0a31e018697ecca5d1831762298fca6ff74fd8e51241b9346aa185655c4afb0a67eff010622015bb409e34abcbb2bdf4061d4004010cce038111b307c5ab32810a2480002fa1c551e1913964c6a7d7f3371e0e1aa3c5c7a17d7f67120c113b18e5d65030356d3571f0fd6fae5c7d6a36efdbbff3ec46d0b265b776588e6606dd9901001076e14a17bbf8b7e8fe670d2401aae8be44460a1753dda0447121b8188436000070fac6c47b8fb02792c25b109fb3d0aa5ac8910199383101844c04002591086878f42b03e07c084056d880680e40e01878782ca4e0060c000ad808280640c008 chunk_1 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((1 <<< 12) ||| idx12)) (evalSliceS ((1 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([83, 118, 277, 477, 596, 638, 797, 824, 839, 937, 982, 1008, 1424, 1430, 1437, 1552, 1558, 1784, 1950, 2334, 2749, 2789, 2816, 2822, 2859, 2998, 3054, 3245, 3326, 3359, 3382, 3569, 3665, 3775, 3795] : List Nat) := by
      have hgo : ∀ (l : List Nat), l.contains idx12 = true → idx12 ∈ l := by
        intro l; induction l with
        | nil => intro h; simp at h
        | cons x xs ih =>
          intro h
          by_cases hxeq : idx12 = x
          · subst hxeq; exact List.Mem.head _
          · simp only [List.contains, List.elem_cons, beq_false_of_ne hxeq] at h
            exact List.Mem.tail _ (ih h)
      exact hgo _ hhit
    have hrow := List.all_eq_true.mp chunk_1_hits_killed idx12 hmem
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
    rcases hrow with ⟨⟨eidx, eq40, w1, w214, w215⟩, _, ⟨⟨⟨⟨_, hqe⟩, hw1⟩, hw214⟩, hw215⟩⟩
    rw [hqeq, hqe]
    rcases hc with rfl | rfl | rfl
    · exact checkWit100_sound _ w1 hw1 α hα
    · exact checkWit100_sound _ w214 hw214 α hα
    · exact checkWit100_sound _ w215 hw215 α hα

private theorem baseQ_eq_2 : evalListXor B_OUTER.reverse 2 0 = 0xf43f902000 := by decide
private theorem baseS_eq_2 : evalListXor S_OUTER.reverse 2 0 = 0x4fd83910389e6a9071051d3a9e2128e89fad0870a779e06f5f9e8c95b424620c52f33f4a647c8a0072f2b19a9cb5267682156448e0c8ab9e77da5a081bd9f2d07a784ebc03ed8d4436b707700ff8315aa0580b4caea9902fe1163fc9ac247c102854a5021866fc3e4aadbf5a108e4f500fdfd21ed9fe4cf01c1a1b97214854ac19f73bfd179beba0acda26bfabd3fa73c00083596014649c16261bbd10110088756dff5fab16b9d9ecf70f9431900fb4b45d0eff5707db5442a98016c412744867dfc7f9ede7d7a7804a3b788a7ba1ff4e081a268e939b8e0814064244d01ca050f3ac77a16c0640faa5a8438c60c09a78b36cb101860220ca2d1c839e404098 := by decide
private theorem chunk_2_0 : checkChunk [34, 550, 712, 1012, 1120, 1155, 1165, 1192, 1518, 1586, 1613, 1669, 1710, 1987, 2022, 2069, 2180, 2185, 2779, 3073, 3311, 3520, 3628] S_INNER_10 0 0x4fd83910389e6a9071051d3a9e2128e89fad0870a779e06f5f9e8c95b424620c52f33f4a647c8a0072f2b19a9cb5267682156448e0c8ab9e77da5a081bd9f2d07a784ebc03ed8d4436b707700ff8315aa0580b4caea9902fe1163fc9ac247c102854a5021866fc3e4aadbf5a108e4f500fdfd21ed9fe4cf01c1a1b97214854ac19f73bfd179beba0acda26bfabd3fa73c00083596014649c16261bbd10110088756dff5fab16b9d9ecf70f9431900fb4b45d0eff5707db5442a98016c412744867dfc7f9ede7d7a7804a3b788a7ba1ff4e081a268e939b8e0814064244d01ca050f3ac77a16c0640faa5a8438c60c09a78b36cb101860220ca2d1c839e404098 = true := by decide
private theorem chunk_2_1 : checkChunk [34, 550, 712, 1012, 1120, 1155, 1165, 1192, 1518, 1586, 1613, 1669, 1710, 1987, 2022, 2069, 2180, 2185, 2779, 3073, 3311, 3520, 3628] S_INNER_10 1 0x53312f6a49ac8c2231aa31200095180024edd8574199992a15387222560cab05868012a3b90a8dc04b228d41480022b0288b9b41aa9b807c4091448d31c18d016caa179111eb73b405018c1160036a50174d87b62c334256681b914004c8030593327406489408125029e1ace3c961c200809917e49b9900c10bb06508eeab025013579d48be9b16f42cd0d12a9c85a57686e92152238fc88222458900002803af34c21f29ab105bb10aa12c001b5814372466b11e033416112085882b070786595f8b4e90663afb388800558b428403298601440783ba3144207642316d0805d404008a0741a40682a653e804100007523003000100a408b00383a80610010 = true := by decide
private theorem chunk_2_2 : checkChunk [34, 550, 712, 1012, 1120, 1155, 1165, 1192, 1518, 1586, 1613, 1669, 1710, 1987, 2022, 2069, 2180, 2185, 2779, 3073, 3311, 3520, 3628] S_INNER_10 2 0x6cab22817cf1a814411f3fba2b72a30ca6ce55f98a4966f867811b087d742068059c776205e20eafb3e21f4b3f67f670e7d11da0a808289023690ca34c342a6074379e04f6730301586d0d6d27e55602027b805007f401280f3c2d4423208c040bad71f868e6a5cbccbf66870dd95144a580ad62140d5122a5430572c4b6ae8c1b756df1eb62941fc6a2623d7cd90f91c260e42844100824ccd00670938408cc656f02ffdf650ef632dda27cb86efc76641383183f9a128c6b78918d20ed5c6477adeea21cfb24ca7d35a87c2f6960d1435467a1978be9d9e9b1e0c5ba0adc180256d21ac1961e0083ddd87b8820210402d2c0c1e1841a0168f5737e8e202014 = true := by decide
private theorem chunk_2_3 : checkChunk [34, 550, 712, 1012, 1120, 1155, 1165, 1192, 1518, 1586, 1613, 1669, 1710, 1987, 2022, 2069, 2180, 2185, 2779, 3073, 3311, 3520, 3628] S_INNER_10 3 0x26400967e0f50a4613008192b55ada643b2d800c59291f05994c10bfec3088d40f0749025a0e2c73c5a28605b752d22d674cc05c52693b0990ba42e384f1c060188571c1e480397e2e8a12dc3e1d51fda3575367cb9ea52288abab998f4870247acaf3ba14091974a31047c7d36b88088a5776edb3baa442b549a5e3b5701090278363752872960e053a898fc5a33db8550809e33126544452d4399513950ac42af1b18186e9062a653a07fa49ff4643933ccb8c797dfa9948c319c3664f585475e7d1ef181a90c24ef71301fda6e96e3fc41d93596049f4f5e7e1e3ddcc10380fe53e65c08e0200115215068401e19e0f42ac40e012126129d857c79001609c = true := by decide
theorem chunk_2 : checkChunk [34, 550, 712, 1012, 1120, 1155, 1165, 1192, 1518, 1586, 1613, 1669, 1710, 1987, 2022, 2069, 2180, 2185, 2779, 3073, 3311, 3520, 3628] S_INNER 0 0x4fd83910389e6a9071051d3a9e2128e89fad0870a779e06f5f9e8c95b424620c52f33f4a647c8a0072f2b19a9cb5267682156448e0c8ab9e77da5a081bd9f2d07a784ebc03ed8d4436b707700ff8315aa0580b4caea9902fe1163fc9ac247c102854a5021866fc3e4aadbf5a108e4f500fdfd21ed9fe4cf01c1a1b97214854ac19f73bfd179beba0acda26bfabd3fa73c00083596014649c16261bbd10110088756dff5fab16b9d9ecf70f9431900fb4b45d0eff5707db5442a98016c412744867dfc7f9ede7d7a7804a3b788a7ba1ff4e081a268e939b8e0814064244d01ca050f3ac77a16c0640faa5a8438c60c09a78b36cb101860220ca2d1c839e404098 = true := by
  have hx0 : (0x4fd83910389e6a9071051d3a9e2128e89fad0870a779e06f5f9e8c95b424620c52f33f4a647c8a0072f2b19a9cb5267682156448e0c8ab9e77da5a081bd9f2d07a784ebc03ed8d4436b707700ff8315aa0580b4caea9902fe1163fc9ac247c102854a5021866fc3e4aadbf5a108e4f500fdfd21ed9fe4cf01c1a1b97214854ac19f73bfd179beba0acda26bfabd3fa73c00083596014649c16261bbd10110088756dff5fab16b9d9ecf70f9431900fb4b45d0eff5707db5442a98016c412744867dfc7f9ede7d7a7804a3b788a7ba1ff4e081a268e939b8e0814064244d01ca050f3ac77a16c0640faa5a8438c60c09a78b36cb101860220ca2d1c839e404098 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x6cab22817cf1a814411f3fba2b72a30ca6ce55f98a4966f867811b087d742068059c776205e20eafb3e21f4b3f67f670e7d11da0a808289023690ca34c342a6074379e04f6730301586d0d6d27e55602027b805007f401280f3c2d4423208c040bad71f868e6a5cbccbf66870dd95144a580ad62140d5122a5430572c4b6ae8c1b756df1eb62941fc6a2623d7cd90f91c260e42844100824ccd00670938408cc656f02ffdf650ef632dda27cb86efc76641383183f9a128c6b78918d20ed5c6477adeea21cfb24ca7d35a87c2f6960d1435467a1978be9d9e9b1e0c5ba0adc180256d21ac1961e0083ddd87b8820210402d2c0c1e1841a0168f5737e8e202014 := by decide
  have hx1 : (0x4fd83910389e6a9071051d3a9e2128e89fad0870a779e06f5f9e8c95b424620c52f33f4a647c8a0072f2b19a9cb5267682156448e0c8ab9e77da5a081bd9f2d07a784ebc03ed8d4436b707700ff8315aa0580b4caea9902fe1163fc9ac247c102854a5021866fc3e4aadbf5a108e4f500fdfd21ed9fe4cf01c1a1b97214854ac19f73bfd179beba0acda26bfabd3fa73c00083596014649c16261bbd10110088756dff5fab16b9d9ecf70f9431900fb4b45d0eff5707db5442a98016c412744867dfc7f9ede7d7a7804a3b788a7ba1ff4e081a268e939b8e0814064244d01ca050f3ac77a16c0640faa5a8438c60c09a78b36cb101860220ca2d1c839e404098 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x53312f6a49ac8c2231aa31200095180024edd8574199992a15387222560cab05868012a3b90a8dc04b228d41480022b0288b9b41aa9b807c4091448d31c18d016caa179111eb73b405018c1160036a50174d87b62c334256681b914004c8030593327406489408125029e1ace3c961c200809917e49b9900c10bb06508eeab025013579d48be9b16f42cd0d12a9c85a57686e92152238fc88222458900002803af34c21f29ab105bb10aa12c001b5814372466b11e033416112085882b070786595f8b4e90663afb388800558b428403298601440783ba3144207642316d0805d404008a0741a40682a653e804100007523003000100a408b00383a80610010 := by decide
  have hx2 : (0x6cab22817cf1a814411f3fba2b72a30ca6ce55f98a4966f867811b087d742068059c776205e20eafb3e21f4b3f67f670e7d11da0a808289023690ca34c342a6074379e04f6730301586d0d6d27e55602027b805007f401280f3c2d4423208c040bad71f868e6a5cbccbf66870dd95144a580ad62140d5122a5430572c4b6ae8c1b756df1eb62941fc6a2623d7cd90f91c260e42844100824ccd00670938408cc656f02ffdf650ef632dda27cb86efc76641383183f9a128c6b78918d20ed5c6477adeea21cfb24ca7d35a87c2f6960d1435467a1978be9d9e9b1e0c5ba0adc180256d21ac1961e0083ddd87b8820210402d2c0c1e1841a0168f5737e8e202014 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x26400967e0f50a4613008192b55ada643b2d800c59291f05994c10bfec3088d40f0749025a0e2c73c5a28605b752d22d674cc05c52693b0990ba42e384f1c060188571c1e480397e2e8a12dc3e1d51fda3575367cb9ea52288abab998f4870247acaf3ba14091974a31047c7d36b88088a5776edb3baa442b549a5e3b5701090278363752872960e053a898fc5a33db8550809e33126544452d4399513950ac42af1b18186e9062a653a07fa49ff4643933ccb8c797dfa9948c319c3664f585475e7d1ef181a90c24ef71301fda6e96e3fc41d93596049f4f5e7e1e3ddcc10380fe53e65c08e0200115215068401e19e0f42ac40e012126129d857c79001609c := by decide
  have h01 : checkChunk [34, 550, 712, 1012, 1120, 1155, 1165, 1192, 1518, 1586, 1613, 1669, 1710, 1987, 2022, 2069, 2180, 2185, 2779, 3073, 3311, 3520, 3628] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x4fd83910389e6a9071051d3a9e2128e89fad0870a779e06f5f9e8c95b424620c52f33f4a647c8a0072f2b19a9cb5267682156448e0c8ab9e77da5a081bd9f2d07a784ebc03ed8d4436b707700ff8315aa0580b4caea9902fe1163fc9ac247c102854a5021866fc3e4aadbf5a108e4f500fdfd21ed9fe4cf01c1a1b97214854ac19f73bfd179beba0acda26bfabd3fa73c00083596014649c16261bbd10110088756dff5fab16b9d9ecf70f9431900fb4b45d0eff5707db5442a98016c412744867dfc7f9ede7d7a7804a3b788a7ba1ff4e081a268e939b8e0814064244d01ca050f3ac77a16c0640faa5a8438c60c09a78b36cb101860220ca2d1c839e404098 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_2_0, by rw [hx1]; exact chunk_2_1⟩
  have h23 : checkChunk [34, 550, 712, 1012, 1120, 1155, 1165, 1192, 1518, 1586, 1613, 1669, 1710, 1987, 2022, 2069, 2180, 2185, 2779, 3073, 3311, 3520, 3628] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x6cab22817cf1a814411f3fba2b72a30ca6ce55f98a4966f867811b087d742068059c776205e20eafb3e21f4b3f67f670e7d11da0a808289023690ca34c342a6074379e04f6730301586d0d6d27e55602027b805007f401280f3c2d4423208c040bad71f868e6a5cbccbf66870dd95144a580ad62140d5122a5430572c4b6ae8c1b756df1eb62941fc6a2623d7cd90f91c260e42844100824ccd00670938408cc656f02ffdf650ef632dda27cb86efc76641383183f9a128c6b78918d20ed5c6477adeea21cfb24ca7d35a87c2f6960d1435467a1978be9d9e9b1e0c5ba0adc180256d21ac1961e0083ddd87b8820210402d2c0c1e1841a0168f5737e8e202014 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_2_2, by rw [hx2]; exact chunk_2_3⟩
  change checkChunk [34, 550, 712, 1012, 1120, 1155, 1165, 1192, 1518, 1586, 1613, 1669, 1710, 1987, 2022, 2069, 2180, 2185, 2779, 3073, 3311, 3520, 3628] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x4fd83910389e6a9071051d3a9e2128e89fad0870a779e06f5f9e8c95b424620c52f33f4a647c8a0072f2b19a9cb5267682156448e0c8ab9e77da5a081bd9f2d07a784ebc03ed8d4436b707700ff8315aa0580b4caea9902fe1163fc9ac247c102854a5021866fc3e4aadbf5a108e4f500fdfd21ed9fe4cf01c1a1b97214854ac19f73bfd179beba0acda26bfabd3fa73c00083596014649c16261bbd10110088756dff5fab16b9d9ecf70f9431900fb4b45d0eff5707db5442a98016c412744867dfc7f9ede7d7a7804a3b788a7ba1ff4e081a268e939b8e0814064244d01ca050f3ac77a16c0640faa5a8438c60c09a78b36cb101860220ca2d1c839e404098 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_2_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (34, 0x701bf62440, [0, 3, 4, 8, 39, 5, 22, 56, 73], [0, 3, 4, 8, 39, 5, 22, 56, 73], [0, 3, 4, 8, 39, 5, 22, 56, 73]),
  (550, 0xeba2d72644, [0, 3, 5, 9, 73, 16, 31, 58, 81, 19], [0, 3, 5, 9, 73, 16, 31, 58, 81, 19], [0, 3, 5, 9, 73, 16, 31, 58, 81, 19]),
  (712, 0xd4d0252134, [0, 1, 5, 23, 46, 6, 40, 14, 18, 28, 30], [0, 1, 5, 23, 46, 6, 40, 44, 18, 28, 14, 30], [0, 1, 5, 23, 46, 6, 40, 44, 28, 14, 18, 30]),
  (1012, 0xde78d122fc, [0, 1, 2, 31, 4, 62, 5, 71, 41, 42], [0, 1, 2, 31, 4, 62, 5, 71, 41, 42], [0, 1, 2, 31, 4, 62, 5, 71, 41, 42]),
  (1120, 0xdac2322062, [0, 1, 5, 25, 58, 7, 75, 44, 70, 48, 79], [0, 1, 5, 25, 58, 7, 75, 44, 70, 48, 79], [0, 1, 5, 25, 58, 7, 75, 44, 70, 48, 79]),
  (1155, 0xfd22042c12, [0, 3, 5, 9, 59, 16, 14, 17, 23, 33, 45, 54], [0, 3, 5, 9, 59, 16, 14, 33, 54, 45, 18], [0, 3, 5, 9, 59, 16, 14, 70, 23, 54, 45, 33]),
  (1165, 0xf230d72b12, [0, 1, 3, 41, 61, 7, 58, 25, 43, 66], [0, 1, 3, 18, 4, 7, 20, 47, 66, 25, 37, 43, 21], [0, 1, 3, 18, 4, 7, 67, 21, 25, 58, 66, 43]),
  (1192, 0xfef3532152, [0, 1, 3, 18, 41, 14, 28, 40, 49], [0, 1, 3, 18, 41, 14, 28, 40, 49], [0, 1, 3, 18, 41, 14, 28, 40, 49]),
  (1518, 0x44d925277a, [0, 1, 3, 28, 4, 14, 10, 57, 66, 42, 74, 15, 43], [0, 1, 3, 28, 4, 49, 10, 45, 78, 15, 74, 14], [0, 1, 3, 28, 4, 40, 10, 24, 78, 15, 74]),
  (1586, 0x7acf2424c6, [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71]),
  (1613, 0xc15a12b26, [0, 1, 2, 31, 5, 41, 18, 34, 66, 82, 25, 43], [0, 1, 2, 31, 5, 41, 18, 38, 66, 43, 58, 7], [0, 1, 2, 31, 5, 41, 18, 34, 20, 43, 27, 58, 80]),
  (1669, 0x2824c02a16, [0, 1, 2, 31, 54, 64, 3, 20, 9, 14, 67], [0, 1, 2, 31, 54, 64, 3, 20, 9, 14, 67], [0, 1, 2, 31, 54, 64, 3, 20, 9, 14, 67]),
  (1710, 0x2bf5972756, [0, 3, 5, 81, 12, 37, 44, 54, 71, 20], [0, 3, 5, 81, 12, 20, 37, 54, 71], [0, 3, 5, 81, 12, 20, 54, 37, 71]),
  (1987, 0x920eb62c3e, [0, 1, 3, 41, 61, 16, 65, 21, 78, 45, 63], [0, 1, 3, 18, 4, 16, 21, 78, 45, 63], [0, 1, 3, 18, 4, 16, 58, 45, 21, 78, 63]),
  (2022, 0x9ecd32267e, [0, 1, 3, 18, 41, 14, 28, 40, 49], [0, 1, 3, 18, 41, 14, 28, 40, 49], [0, 1, 3, 18, 41, 14, 28, 40, 49]),
  (2069, 0xaf78c32a81, [0, 1, 2, 10, 5, 41, 18, 14, 9, 67, 20, 7], [0, 1, 2, 72, 47, 31, 5, 41, 67, 20, 7, 9, 14], [0, 1, 2, 10, 5, 41, 18, 14, 48, 7, 35, 67, 9]),
  (2180, 0xe6d0b42211, [0, 1, 2, 31, 5, 41, 42, 71], [0, 1, 2, 31, 5, 41, 42, 71], [0, 1, 2, 31, 5, 41, 42, 71]),
  (2185, 0xfe42702911, [0, 3, 5, 9, 63, 14, 30, 48, 67, 52, 77, 79, 66], [0, 3, 5, 9, 63, 14, 25, 84, 77, 79, 52], [0, 3, 5, 9, 63, 14, 52, 79, 84, 77]),
  (2779, 0x5e4f662db5, [0, 5, 14, 64, 15, 72, 79, 19, 65, 82, 29, 18], [0, 5, 14, 64, 15, 72, 79, 19, 65, 82, 29, 18], [0, 5, 14, 64, 15, 72, 79, 19, 65, 82, 29, 18]),
  (3073, 0x3e15302803, [0, 1, 3, 18, 33, 14, 28, 40, 49], [0, 1, 3, 18, 33, 14, 28, 40, 49], [0, 1, 3, 18, 33, 14, 28, 40, 49]),
  (3311, 0x167c22f73, [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14]),
  (3520, 0xdb4ab4203b, [0, 4, 7, 9, 10, 37, 69, 47, 14, 58, 79, 44, 70, 40], [0, 4, 7, 9, 10, 48, 79, 70, 58, 44], [0, 4, 7, 15, 62, 60, 10, 58, 54, 48, 70, 37]),
  (3628, 0xe8c2a32347, [0, 1, 2, 72, 47, 31, 54, 49, 3, 55, 12, 25, 4], [0, 1, 2, 22, 3, 5, 56, 20, 25, 14, 12, 17, 4], [0, 1, 2, 22, 3, 17, 9, 12, 14, 20, 5, 65, 72]),
]
private theorem chunk_2_hits_killed :
    ([34, 550, 712, 1012, 1120, 1155, 1165, 1192, 1518, 1586, 1613, 1669, 1710, 1987, 2022, 2069, 2180, 2185, 2779, 3073, 3311, 3520, 3628]).all (fun idx12 =>
      chunk_2_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0xf43f902000 == e.2.1) &&
        checkWit100 (scaleQ40 1 e.2.1) e.2.2.1 &&
        checkWit100 (scaleQ40 214 e.2.1) e.2.2.2.1 &&
        checkWit100 (scaleQ40 215 e.2.1) e.2.2.2.2)) = true := by
  decide

private theorem chunk_2_kill (idx12 c_sc α : Nat)
    (h12 : idx12 < 4096) (hc : c_sc = 1 ∨ c_sc = 214 ∨ c_sc = 215) (hα : α < 256)
    (hm0 : M0_q40_100 (evalSliceQ ((2 <<< 12) ||| idx12)) ≥ 39) :
    ∃ k, k < 85 ∧ PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ ((2 <<< 12) ||| idx12))) α (mu85 k) = 0 := by
  have hfull : ((2 <<< 12) ||| idx12) >>> 12 = 2 ∧ ((2 <<< 12) ||| idx12) &&& 0xfff = idx12 := by
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : 12 ≤ 12 + i := by omega
      have hsub : 12 + i - 12 = i := by omega
      have hlt : idx12.testBit (12 + i) = false := by
        apply Nat.testBit_lt_two_pow
        have : 4096 ≤ 2 ^ (12 + i) := by
          calc (4096 : Nat) = 2 ^ 12 := rfl
            _ ≤ 2 ^ (12 + i) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hge, hsub, hlt]
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h12i : i < 12
      · have hf : ¬(12 ≤ i) := by omega
        have hff : (0xfff : Nat).testBit i = true := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        simp [hf, hff]
      · have hff : (0xfff : Nat).testBit i = false := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        have hlt : idx12.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have : 4096 ≤ 2 ^ i := by
            calc (4096 : Nat) = 2 ^ 12 := rfl
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hff, hlt]
  have hqeq : evalSliceQ ((2 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xf43f902000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 2 = 2 from rfl, baseQ_eq_2]
  have hseq : evalSliceS ((2 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x4fd83910389e6a9071051d3a9e2128e89fad0870a779e06f5f9e8c95b424620c52f33f4a647c8a0072f2b19a9cb5267682156448e0c8ab9e77da5a081bd9f2d07a784ebc03ed8d4436b707700ff8315aa0580b4caea9902fe1163fc9ac247c102854a5021866fc3e4aadbf5a108e4f500fdfd21ed9fe4cf01c1a1b97214854ac19f73bfd179beba0acda26bfabd3fa73c00083596014649c16261bbd10110088756dff5fab16b9d9ecf70f9431900fb4b45d0eff5707db5442a98016c412744867dfc7f9ede7d7a7804a3b788a7ba1ff4e081a268e939b8e0814064244d01ca050f3ac77a16c0640faa5a8438c60c09a78b36cb101860220ca2d1c839e404098 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 2 = 2 from rfl, baseS_eq_2]
  have hcc := checkChunk_spec [34, 550, 712, 1012, 1120, 1155, 1165, 1192, 1518, 1586, 1613, 1669, 1710, 1987, 2022, 2069, 2180, 2185, 2779, 3073, 3311, 3520, 3628] S_INNER 0 0x4fd83910389e6a9071051d3a9e2128e89fad0870a779e06f5f9e8c95b424620c52f33f4a647c8a0072f2b19a9cb5267682156448e0c8ab9e77da5a081bd9f2d07a784ebc03ed8d4436b707700ff8315aa0580b4caea9902fe1163fc9ac247c102854a5021866fc3e4aadbf5a108e4f500fdfd21ed9fe4cf01c1a1b97214854ac19f73bfd179beba0acda26bfabd3fa73c00083596014649c16261bbd10110088756dff5fab16b9d9ecf70f9431900fb4b45d0eff5707db5442a98016c412744867dfc7f9ede7d7a7804a3b788a7ba1ff4e081a268e939b8e0814064244d01ca050f3ac77a16c0640faa5a8438c60c09a78b36cb101860220ca2d1c839e404098 chunk_2 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((2 <<< 12) ||| idx12)) (evalSliceS ((2 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([34, 550, 712, 1012, 1120, 1155, 1165, 1192, 1518, 1586, 1613, 1669, 1710, 1987, 2022, 2069, 2180, 2185, 2779, 3073, 3311, 3520, 3628] : List Nat) := by
      have hgo : ∀ (l : List Nat), l.contains idx12 = true → idx12 ∈ l := by
        intro l; induction l with
        | nil => intro h; simp at h
        | cons x xs ih =>
          intro h
          by_cases hxeq : idx12 = x
          · subst hxeq; exact List.Mem.head _
          · simp only [List.contains, List.elem_cons, beq_false_of_ne hxeq] at h
            exact List.Mem.tail _ (ih h)
      exact hgo _ hhit
    have hrow := List.all_eq_true.mp chunk_2_hits_killed idx12 hmem
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
    rcases hrow with ⟨⟨eidx, eq40, w1, w214, w215⟩, _, ⟨⟨⟨⟨_, hqe⟩, hw1⟩, hw214⟩, hw215⟩⟩
    rw [hqeq, hqe]
    rcases hc with rfl | rfl | rfl
    · exact checkWit100_sound _ w1 hw1 α hα
    · exact checkWit100_sound _ w214 hw214 α hα
    · exact checkWit100_sound _ w215 hw215 α hα

private theorem baseQ_eq_3 : evalListXor B_OUTER.reverse 3 0 = 0x6945e33000 := by decide
private theorem baseS_eq_3 : evalListXor S_OUTER.reverse 3 0 = 0x77aeb845936e64bc0082e74a21ab27bc2209b5568822379ddc99146ebe1582143b8df3efb5ff9d625b7d7bf56bfafe939054dd7c8a692efb2b90a1027c3602c018585b074373b9effd05ba8409e5715ea154c54f2fb8232824bd0d48a600fc1007f56053f9f7c55a8c0a68a92790414aac1a15bfa4812be2100b208fc49e049c2c9a0e8ce766840ef0a74c89440845802c4653eb05a312c498401d6089100098038cb54810ee0e31129002b0303ae70af01b04e804da7b103388380e402474481725013d966867801288606815c8715514c08b2717abaa8f8c580242614114c82807877441100e00ac7d282b8220208200cb4015e1800e20c0f514ab98008090 := by decide
private theorem chunk_3_0 : checkChunk [283, 286, 364, 496, 787, 1246, 1397, 1432, 1469, 1508, 1880, 1936, 1988, 2460, 3004, 3011, 3348, 3510, 3897, 3915, 3924, 4055, 4092] S_INNER_10 0 0x77aeb845936e64bc0082e74a21ab27bc2209b5568822379ddc99146ebe1582143b8df3efb5ff9d625b7d7bf56bfafe939054dd7c8a692efb2b90a1027c3602c018585b074373b9effd05ba8409e5715ea154c54f2fb8232824bd0d48a600fc1007f56053f9f7c55a8c0a68a92790414aac1a15bfa4812be2100b208fc49e049c2c9a0e8ce766840ef0a74c89440845802c4653eb05a312c498401d6089100098038cb54810ee0e31129002b0303ae70af01b04e804da7b103388380e402474481725013d966867801288606815c8715514c08b2717abaa8f8c580242614114c82807877441100e00ac7d282b8220208200cb4015e1800e20c0f514ab98008090 = true := by decide
private theorem chunk_3_1 : checkChunk [283, 286, 364, 496, 787, 1246, 1397, 1432, 1469, 1508, 1880, 1936, 1988, 2460, 3004, 3011, 3348, 3510, 3897, 3915, 3924, 4055, 4092] S_INNER_10 1 0x3d4593a30f6ac6ee529d5962bf835ed4bfea60a35b424e6022541fd92f512aa83116cd8fea13bfbe2d3de2bbe3cfdace10c9008070083d629843ef42b4f3e8c074eab4c2518083908be2a535101d76a100781678e3d28722a32a8b950a6800307692e211851879e5e3a549e9f922980683cdce300336de820001801eb558ba80106c00082476861f333fa73bfd7277a9bb2ebe2070954ea406442285090102904c120636496206ed4577a736c1ab5d3f07344c7c423d93051033b04006867078156f3e709289d388214adb15c707f8ea6850f115d9400aa2900e03640687d8e825b46b0b400812003ef2e5568e01e0180d5b2c94e016064081d830128621c018 = true := by decide
private theorem chunk_3_2 : checkChunk [283, 286, 364, 496, 787, 1246, 1397, 1432, 1469, 1508, 1880, 1936, 1988, 2460, 3004, 3011, 3348, 3510, 3897, 3915, 3924, 4055, 4092] S_INNER_10 2 0x54dda3d4d701a6383098c5ca94f8ac581b6ae8dfa512b10ae48683f37745c0706ce2bbc7d46119cd9a6dd524c8282e95f590a494c2a9adf57f23f7a92bdbda7016178bbfb6ed37aa93dfb09921f8160603774e5386e5b22fca971fc529040c04240cb4a989779caf0a18b1743ac75f5e06456ac369723630a9523e6a2160febc2e1858801b9ffbb19adf080b9302b0622e26349a21a77e7c42b600ad0a8508dc138e48e8649db91eccbaaf58b9c414c82055890f6c47b2c81a592995a4db5c6407572866677494edeff7f36cb0dab07b199cf6a00eb3d8d86dfde4c59f9bd4707aa2f91921ea1640d50558138660c11c7aaaec6501821601622d7b568860e01c = true := by decide
private theorem chunk_3_3 : checkChunk [283, 286, 364, 496, 787, 1246, 1397, 1432, 1469, 1508, 1880, 1936, 1988, 2460, 3004, 3011, 3348, 3510, 3897, 3915, 3924, 4055, 4092] S_INNER_10 3 0x1e3688324b05046a62877be20ad0d53086893d2a7672c8f71a4b8844e60168cc667985a78b8d3b11ec2d4c6a401d0ac8750d796838c8be6cccf0b9e9e31e30707aa5647aa41e0dd5e538af28380011f9a25b9d644a8f16254d009918856cf024556b36ebf598201065b79034e47586122992b14ccec5c350b9589efb50a640a012ee5604d88ff9a05947e3b92a78824bb94ed9515491221cdcb23f488a940ad45c10fb963d11b1c29b5d0ade4855aefdd77ac19b2aa05add39e2a1dbe2795854051d172b639520e5dc354811621539c4650c8c92c05878f571abe5e3f85d18507711156620f20a40478a956e8a410186773a80e400141e6123005fef9641a094 = true := by decide
theorem chunk_3 : checkChunk [283, 286, 364, 496, 787, 1246, 1397, 1432, 1469, 1508, 1880, 1936, 1988, 2460, 3004, 3011, 3348, 3510, 3897, 3915, 3924, 4055, 4092] S_INNER 0 0x77aeb845936e64bc0082e74a21ab27bc2209b5568822379ddc99146ebe1582143b8df3efb5ff9d625b7d7bf56bfafe939054dd7c8a692efb2b90a1027c3602c018585b074373b9effd05ba8409e5715ea154c54f2fb8232824bd0d48a600fc1007f56053f9f7c55a8c0a68a92790414aac1a15bfa4812be2100b208fc49e049c2c9a0e8ce766840ef0a74c89440845802c4653eb05a312c498401d6089100098038cb54810ee0e31129002b0303ae70af01b04e804da7b103388380e402474481725013d966867801288606815c8715514c08b2717abaa8f8c580242614114c82807877441100e00ac7d282b8220208200cb4015e1800e20c0f514ab98008090 = true := by
  have hx0 : (0x77aeb845936e64bc0082e74a21ab27bc2209b5568822379ddc99146ebe1582143b8df3efb5ff9d625b7d7bf56bfafe939054dd7c8a692efb2b90a1027c3602c018585b074373b9effd05ba8409e5715ea154c54f2fb8232824bd0d48a600fc1007f56053f9f7c55a8c0a68a92790414aac1a15bfa4812be2100b208fc49e049c2c9a0e8ce766840ef0a74c89440845802c4653eb05a312c498401d6089100098038cb54810ee0e31129002b0303ae70af01b04e804da7b103388380e402474481725013d966867801288606815c8715514c08b2717abaa8f8c580242614114c82807877441100e00ac7d282b8220208200cb4015e1800e20c0f514ab98008090 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x54dda3d4d701a6383098c5ca94f8ac581b6ae8dfa512b10ae48683f37745c0706ce2bbc7d46119cd9a6dd524c8282e95f590a494c2a9adf57f23f7a92bdbda7016178bbfb6ed37aa93dfb09921f8160603774e5386e5b22fca971fc529040c04240cb4a989779caf0a18b1743ac75f5e06456ac369723630a9523e6a2160febc2e1858801b9ffbb19adf080b9302b0622e26349a21a77e7c42b600ad0a8508dc138e48e8649db91eccbaaf58b9c414c82055890f6c47b2c81a592995a4db5c6407572866677494edeff7f36cb0dab07b199cf6a00eb3d8d86dfde4c59f9bd4707aa2f91921ea1640d50558138660c11c7aaaec6501821601622d7b568860e01c := by decide
  have hx1 : (0x77aeb845936e64bc0082e74a21ab27bc2209b5568822379ddc99146ebe1582143b8df3efb5ff9d625b7d7bf56bfafe939054dd7c8a692efb2b90a1027c3602c018585b074373b9effd05ba8409e5715ea154c54f2fb8232824bd0d48a600fc1007f56053f9f7c55a8c0a68a92790414aac1a15bfa4812be2100b208fc49e049c2c9a0e8ce766840ef0a74c89440845802c4653eb05a312c498401d6089100098038cb54810ee0e31129002b0303ae70af01b04e804da7b103388380e402474481725013d966867801288606815c8715514c08b2717abaa8f8c580242614114c82807877441100e00ac7d282b8220208200cb4015e1800e20c0f514ab98008090 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x3d4593a30f6ac6ee529d5962bf835ed4bfea60a35b424e6022541fd92f512aa83116cd8fea13bfbe2d3de2bbe3cfdace10c9008070083d629843ef42b4f3e8c074eab4c2518083908be2a535101d76a100781678e3d28722a32a8b950a6800307692e211851879e5e3a549e9f922980683cdce300336de820001801eb558ba80106c00082476861f333fa73bfd7277a9bb2ebe2070954ea406442285090102904c120636496206ed4577a736c1ab5d3f07344c7c423d93051033b04006867078156f3e709289d388214adb15c707f8ea6850f115d9400aa2900e03640687d8e825b46b0b400812003ef2e5568e01e0180d5b2c94e016064081d830128621c018 := by decide
  have hx2 : (0x54dda3d4d701a6383098c5ca94f8ac581b6ae8dfa512b10ae48683f37745c0706ce2bbc7d46119cd9a6dd524c8282e95f590a494c2a9adf57f23f7a92bdbda7016178bbfb6ed37aa93dfb09921f8160603774e5386e5b22fca971fc529040c04240cb4a989779caf0a18b1743ac75f5e06456ac369723630a9523e6a2160febc2e1858801b9ffbb19adf080b9302b0622e26349a21a77e7c42b600ad0a8508dc138e48e8649db91eccbaaf58b9c414c82055890f6c47b2c81a592995a4db5c6407572866677494edeff7f36cb0dab07b199cf6a00eb3d8d86dfde4c59f9bd4707aa2f91921ea1640d50558138660c11c7aaaec6501821601622d7b568860e01c ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x1e3688324b05046a62877be20ad0d53086893d2a7672c8f71a4b8844e60168cc667985a78b8d3b11ec2d4c6a401d0ac8750d796838c8be6cccf0b9e9e31e30707aa5647aa41e0dd5e538af28380011f9a25b9d644a8f16254d009918856cf024556b36ebf598201065b79034e47586122992b14ccec5c350b9589efb50a640a012ee5604d88ff9a05947e3b92a78824bb94ed9515491221cdcb23f488a940ad45c10fb963d11b1c29b5d0ade4855aefdd77ac19b2aa05add39e2a1dbe2795854051d172b639520e5dc354811621539c4650c8c92c05878f571abe5e3f85d18507711156620f20a40478a956e8a410186773a80e400141e6123005fef9641a094 := by decide
  have h01 : checkChunk [283, 286, 364, 496, 787, 1246, 1397, 1432, 1469, 1508, 1880, 1936, 1988, 2460, 3004, 3011, 3348, 3510, 3897, 3915, 3924, 4055, 4092] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x77aeb845936e64bc0082e74a21ab27bc2209b5568822379ddc99146ebe1582143b8df3efb5ff9d625b7d7bf56bfafe939054dd7c8a692efb2b90a1027c3602c018585b074373b9effd05ba8409e5715ea154c54f2fb8232824bd0d48a600fc1007f56053f9f7c55a8c0a68a92790414aac1a15bfa4812be2100b208fc49e049c2c9a0e8ce766840ef0a74c89440845802c4653eb05a312c498401d6089100098038cb54810ee0e31129002b0303ae70af01b04e804da7b103388380e402474481725013d966867801288606815c8715514c08b2717abaa8f8c580242614114c82807877441100e00ac7d282b8220208200cb4015e1800e20c0f514ab98008090 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_3_0, by rw [hx1]; exact chunk_3_1⟩
  have h23 : checkChunk [283, 286, 364, 496, 787, 1246, 1397, 1432, 1469, 1508, 1880, 1936, 1988, 2460, 3004, 3011, 3348, 3510, 3897, 3915, 3924, 4055, 4092] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x54dda3d4d701a6383098c5ca94f8ac581b6ae8dfa512b10ae48683f37745c0706ce2bbc7d46119cd9a6dd524c8282e95f590a494c2a9adf57f23f7a92bdbda7016178bbfb6ed37aa93dfb09921f8160603774e5386e5b22fca971fc529040c04240cb4a989779caf0a18b1743ac75f5e06456ac369723630a9523e6a2160febc2e1858801b9ffbb19adf080b9302b0622e26349a21a77e7c42b600ad0a8508dc138e48e8649db91eccbaaf58b9c414c82055890f6c47b2c81a592995a4db5c6407572866677494edeff7f36cb0dab07b199cf6a00eb3d8d86dfde4c59f9bd4707aa2f91921ea1640d50558138660c11c7aaaec6501821601622d7b568860e01c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_3_2, by rw [hx2]; exact chunk_3_3⟩
  change checkChunk [283, 286, 364, 496, 787, 1246, 1397, 1432, 1469, 1508, 1880, 1936, 1988, 2460, 3004, 3011, 3348, 3510, 3897, 3915, 3924, 4055, 4092] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x77aeb845936e64bc0082e74a21ab27bc2209b5568822379ddc99146ebe1582143b8df3efb5ff9d625b7d7bf56bfafe939054dd7c8a692efb2b90a1027c3602c018585b074373b9effd05ba8409e5715ea154c54f2fb8232824bd0d48a600fc1007f56053f9f7c55a8c0a68a92790414aac1a15bfa4812be2100b208fc49e049c2c9a0e8ce766840ef0a74c89440845802c4653eb05a312c498401d6089100098038cb54810ee0e31129002b0303ae70af01b04e804da7b103388380e402474481725013d966867801288606815c8715514c08b2717abaa8f8c580242614114c82807877441100e00ac7d282b8220208200cb4015e1800e20c0f514ab98008090 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_3_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (283, 0x2191763d88, [0, 1, 4, 8, 30, 7, 10, 47, 20, 17, 24, 13, 22], [0, 1, 4, 8, 30, 7, 10, 47, 13, 31, 64, 22], [0, 1, 4, 8, 30, 7, 10, 47, 13, 31, 64, 22]),
  (286, 0xe7c9713788, [0, 3, 5, 9, 73, 16, 31, 58, 81, 19], [0, 3, 5, 9, 73, 16, 31, 58, 81, 19], [0, 3, 5, 9, 73, 16, 31, 58, 81, 19]),
  (364, 0x8981303368, [0, 5, 7, 24, 58, 8, 14, 29, 20, 59, 50, 25], [0, 5, 7, 24, 58, 8, 20, 29, 9, 59, 38, 50], [0, 5, 7, 24, 58, 8, 20, 29, 9, 59, 38, 50]),
  (496, 0xd8bb8330f8, [0, 1, 5, 25, 58, 8, 76, 56, 18, 39, 14, 49, 64], [0, 1, 5, 25, 58, 8, 76, 20, 29, 49, 14, 18, 40], [0, 1, 5, 25, 58, 8, 76, 20, 29, 49, 14, 18, 40]),
  (787, 0xfb85613c8c, [0, 1, 2, 47, 79, 10, 76, 7, 46], [0, 1, 2, 47, 79, 10, 76, 7, 46], [0, 1, 2, 47, 79, 10, 76, 7, 46]),
  (1246, 0x92a69437b2, [0, 1, 3, 18, 41, 14, 28, 40, 49], [0, 1, 3, 18, 41, 14, 28, 40, 49], [0, 1, 3, 18, 41, 14, 28, 40, 49]),
  (1397, 0x7e073aea, [0, 1, 2, 31, 54, 64, 5, 41, 24, 75, 52], [0, 1, 2, 31, 54, 64, 5, 41, 24, 75, 58], [0, 1, 2, 31, 54, 64, 5, 41, 24, 75, 58]),
  (1432, 0x288ce2319a, [0, 1, 3, 28, 4, 14, 6, 73, 23, 58, 40, 44, 66], [0, 1, 3, 28, 4, 49, 6, 58, 25, 66, 43], [0, 1, 3, 28, 4, 40, 6, 23, 25, 66, 42, 24, 9]),
  (1469, 0x244f663bda, [0, 1, 2, 31, 3, 73, 9, 24, 34, 82, 65, 66], [0, 1, 2, 31, 3, 73, 9, 24, 34, 65, 12, 14, 75], [0, 1, 2, 31, 3, 73, 9, 24, 65, 82, 48, 14]),
  (1508, 0x49d670327a, [0, 1, 2, 22, 5, 41, 18, 56, 14, 68, 64, 78], [0, 1, 2, 22, 5, 41, 18, 68, 56, 14, 17, 64, 20], [0, 1, 2, 64, 5, 14, 68, 78]),
  (1880, 0xd6a99431ae, [0, 1, 5, 25, 43, 66, 58], [0, 1, 5, 25, 43, 66, 58], [0, 1, 5, 25, 43, 66, 58]),
  (1936, 0xf298f5309e, [0, 1, 3, 18, 41, 14, 28, 40, 49], [0, 1, 3, 18, 41, 14, 28, 40, 49], [0, 1, 3, 18, 41, 14, 28, 40, 49]),
  (1988, 0x879327323e, [0, 5, 9, 59, 14, 64, 68, 78], [0, 5, 9, 59, 14, 64, 68, 78], [0, 5, 9, 59, 14, 64, 68, 78]),
  (2460, 0x24fe453399, [0, 3, 5, 14, 15, 78, 16, 36, 53, 70, 33, 50, 23], [0, 3, 5, 14, 15, 78, 32, 49, 58, 50, 84, 16, 33], [0, 3, 5, 14, 15, 78, 50, 48, 33, 16, 84, 67]),
  (3004, 0xeabb1233dd, [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50]),
  (3011, 0x9c61973c3d, [0, 2, 5, 41, 18, 24, 75, 7, 58], [0, 2, 5, 41, 18, 24, 75, 7, 58], [0, 2, 5, 41, 18, 24, 75, 7, 58]),
  (3348, 0xe4a905328b, [0, 1, 2, 10, 3, 11, 25, 34, 68, 78, 16, 58, 64], [0, 1, 2, 10, 3, 9, 63, 78, 27, 14, 64, 68, 5], [0, 1, 2, 64, 3, 5, 78, 14, 68]),
  (3510, 0xb71f7336db, [0, 4, 12, 25, 14, 15, 62, 22, 64, 69, 37, 75], [0, 4, 12, 25, 14, 15, 62, 22, 64, 69, 37, 75], [0, 4, 12, 25, 14, 15, 62, 22, 64, 69, 37, 75]),
  (3897, 0x327e9639cf, [0, 1, 3, 18, 26, 35, 40, 49, 28, 4], [0, 1, 3, 18, 26, 35, 40, 49, 28, 4], [0, 1, 3, 18, 26, 35, 40, 49, 28, 4]),
  (3915, 0x5c36d73d2f, [0, 5, 7, 24, 8, 20, 29, 67, 36, 31, 56, 13, 17], [0, 5, 7, 24, 8, 14, 82, 15, 13, 56, 36, 17, 20], [0, 5, 7, 75, 58, 8, 31, 20, 29, 13, 36, 56, 80]),
  (3924, 0xcd1e6332af, [0, 1, 5, 23, 66, 25, 6, 78, 9, 44, 64, 68], [0, 1, 5, 82, 6, 14, 64, 68, 78], [0, 1, 5, 23, 66, 25, 6, 9, 44, 14, 64, 7]),
  (4055, 0xd0c643ebf, [0, 4, 5, 51, 8, 18, 61, 49, 40, 28, 14], [0, 4, 5, 68, 14, 34, 8, 18, 40, 49, 28], [0, 4, 5, 51, 8, 18, 61, 40, 49, 14, 28]),
  (4092, 0xedd3333ff, [0, 6, 7, 36, 19, 70, 9, 20, 43, 26, 50, 25], [0, 6, 7, 36, 9, 20, 18, 26, 43, 83, 50, 68], [0, 6, 7, 36, 19, 70, 9, 18, 20, 83, 48, 50]),
]
private theorem chunk_3_hits_killed :
    ([283, 286, 364, 496, 787, 1246, 1397, 1432, 1469, 1508, 1880, 1936, 1988, 2460, 3004, 3011, 3348, 3510, 3897, 3915, 3924, 4055, 4092]).all (fun idx12 =>
      chunk_3_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x6945e33000 == e.2.1) &&
        checkWit100 (scaleQ40 1 e.2.1) e.2.2.1 &&
        checkWit100 (scaleQ40 214 e.2.1) e.2.2.2.1 &&
        checkWit100 (scaleQ40 215 e.2.1) e.2.2.2.2)) = true := by
  decide

private theorem chunk_3_kill (idx12 c_sc α : Nat)
    (h12 : idx12 < 4096) (hc : c_sc = 1 ∨ c_sc = 214 ∨ c_sc = 215) (hα : α < 256)
    (hm0 : M0_q40_100 (evalSliceQ ((3 <<< 12) ||| idx12)) ≥ 39) :
    ∃ k, k < 85 ∧ PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ ((3 <<< 12) ||| idx12))) α (mu85 k) = 0 := by
  have hfull : ((3 <<< 12) ||| idx12) >>> 12 = 3 ∧ ((3 <<< 12) ||| idx12) &&& 0xfff = idx12 := by
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : 12 ≤ 12 + i := by omega
      have hsub : 12 + i - 12 = i := by omega
      have hlt : idx12.testBit (12 + i) = false := by
        apply Nat.testBit_lt_two_pow
        have : 4096 ≤ 2 ^ (12 + i) := by
          calc (4096 : Nat) = 2 ^ 12 := rfl
            _ ≤ 2 ^ (12 + i) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hge, hsub, hlt]
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h12i : i < 12
      · have hf : ¬(12 ≤ i) := by omega
        have hff : (0xfff : Nat).testBit i = true := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        simp [hf, hff]
      · have hff : (0xfff : Nat).testBit i = false := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        have hlt : idx12.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have : 4096 ≤ 2 ^ i := by
            calc (4096 : Nat) = 2 ^ 12 := rfl
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hff, hlt]
  have hqeq : evalSliceQ ((3 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x6945e33000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 3 = 3 from rfl, baseQ_eq_3]
  have hseq : evalSliceS ((3 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x77aeb845936e64bc0082e74a21ab27bc2209b5568822379ddc99146ebe1582143b8df3efb5ff9d625b7d7bf56bfafe939054dd7c8a692efb2b90a1027c3602c018585b074373b9effd05ba8409e5715ea154c54f2fb8232824bd0d48a600fc1007f56053f9f7c55a8c0a68a92790414aac1a15bfa4812be2100b208fc49e049c2c9a0e8ce766840ef0a74c89440845802c4653eb05a312c498401d6089100098038cb54810ee0e31129002b0303ae70af01b04e804da7b103388380e402474481725013d966867801288606815c8715514c08b2717abaa8f8c580242614114c82807877441100e00ac7d282b8220208200cb4015e1800e20c0f514ab98008090 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 3 = 3 from rfl, baseS_eq_3]
  have hcc := checkChunk_spec [283, 286, 364, 496, 787, 1246, 1397, 1432, 1469, 1508, 1880, 1936, 1988, 2460, 3004, 3011, 3348, 3510, 3897, 3915, 3924, 4055, 4092] S_INNER 0 0x77aeb845936e64bc0082e74a21ab27bc2209b5568822379ddc99146ebe1582143b8df3efb5ff9d625b7d7bf56bfafe939054dd7c8a692efb2b90a1027c3602c018585b074373b9effd05ba8409e5715ea154c54f2fb8232824bd0d48a600fc1007f56053f9f7c55a8c0a68a92790414aac1a15bfa4812be2100b208fc49e049c2c9a0e8ce766840ef0a74c89440845802c4653eb05a312c498401d6089100098038cb54810ee0e31129002b0303ae70af01b04e804da7b103388380e402474481725013d966867801288606815c8715514c08b2717abaa8f8c580242614114c82807877441100e00ac7d282b8220208200cb4015e1800e20c0f514ab98008090 chunk_3 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((3 <<< 12) ||| idx12)) (evalSliceS ((3 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([283, 286, 364, 496, 787, 1246, 1397, 1432, 1469, 1508, 1880, 1936, 1988, 2460, 3004, 3011, 3348, 3510, 3897, 3915, 3924, 4055, 4092] : List Nat) := by
      have hgo : ∀ (l : List Nat), l.contains idx12 = true → idx12 ∈ l := by
        intro l; induction l with
        | nil => intro h; simp at h
        | cons x xs ih =>
          intro h
          by_cases hxeq : idx12 = x
          · subst hxeq; exact List.Mem.head _
          · simp only [List.contains, List.elem_cons, beq_false_of_ne hxeq] at h
            exact List.Mem.tail _ (ih h)
      exact hgo _ hhit
    have hrow := List.all_eq_true.mp chunk_3_hits_killed idx12 hmem
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
    rcases hrow with ⟨⟨eidx, eq40, w1, w214, w215⟩, _, ⟨⟨⟨⟨_, hqe⟩, hw1⟩, hw214⟩, hw215⟩⟩
    rw [hqeq, hqe]
    rcases hc with rfl | rfl | rfl
    · exact checkWit100_sound _ w1 hw1 α hα
    · exact checkWit100_sound _ w214 hw214 α hα
    · exact checkWit100_sound _ w215 hw215 α hα

private theorem baseQ_eq_4 : evalListXor B_OUTER.reverse 4 0 = 0xc83c614000 := by decide
private theorem baseS_eq_4 : evalListXor S_OUTER.reverse 4 0 = 0x205c5a08961f457a4cbd7ba61b8114808d8108ba3363706dae3c7da51d312e8c3716d41eeb9bb626305de6ffa50ff26041fce068b8a12f1f6651bb7cbdd60ae87872b4c215919b0509eac535d3fdf0a189d10728a3db964a813aab8da66024147a9a690e1b74757ff7fd6dcb59a26a403fd5cf59e39fef9288398ad7a55870a81a760a0c06168a00303f271bbdf3b3e9be68c7f151b446fc964207a50900009c5a90767f8f8500f5c5ff87f641ca4f95f359cdf5039cdb9106278016a6daf87c057d2f1aa068430e6a781bd5a282359d234c30a54940122e84040242378ad4c022a61159209e04007aa825540e20c1942a9bc47520160020838845910800c014 := by decide
private theorem chunk_4_0 : checkChunk [893, 1151, 1307, 1394, 1586, 1690, 1811, 1855, 1935, 1943, 2001, 2250, 2607, 2665, 2791, 2850, 2940, 2954, 3006, 4040, 4048] S_INNER_10 0 0x205c5a08961f457a4cbd7ba61b8114808d8108ba3363706dae3c7da51d312e8c3716d41eeb9bb626305de6ffa50ff26041fce068b8a12f1f6651bb7cbdd60ae87872b4c215919b0509eac535d3fdf0a189d10728a3db964a813aab8da66024147a9a690e1b74757ff7fd6dcb59a26a403fd5cf59e39fef9288398ad7a55870a81a760a0c06168a00303f271bbdf3b3e9be68c7f151b446fc964207a50900009c5a90767f8f8500f5c5ff87f641ca4f95f359cdf5039cdb9106278016a6daf87c057d2f1aa068430e6a781bd5a282359d234c30a54940122e84040242378ad4c022a61159209e04007aa825540e20c1942a9bc47520160020838845910800c014 = true := by decide
private theorem chunk_4_1 : checkChunk [893, 1151, 1307, 1394, 1586, 1690, 1811, 1855, 1935, 1943, 2001, 2250, 2607, 2665, 2791, 2850, 2940, 2954, 3006, 4040, 4048] S_INNER_10 1 0x6ab771ee0a1be7281ea2c58e85a96de81062dd4fe003099050f176128c7586303d8dea7eb47794fa461d7fb12d3ad63dc1613d9442c03c86d582f53c7513e0e814c05b070762a17a7f0dda84ca05f75e28fdd41f6fb1324006ad2d500a08d8340bfdeb4c679bc9c098524c8b8710b30c100214d644281af298332a46d49eceb426800488c5068811f3a7cca9048981c029002a3a24821a9c0846384089110294150ec501d609082992182270b05bf5a004768561457b3384259c0858e078fc4c07371057a489f70659baa0a8704dbc225fdc4a9787abb20398520364504c18e02f15fd2621861800e827e8290201010e270ba8f421800840c2a561281621809c = true := by decide
private theorem chunk_4_2 : checkChunk [893, 1151, 1307, 1394, 1586, 1690, 1811, 1855, 1935, 1943, 2001, 2250, 2607, 2665, 2791, 2850, 2940, 2954, 3006, 4040, 4048] S_INNER_10 2 0x32f4199d27087fe7ca75926aed29f64b4e255331e53f6fa9623ea38d4616ce860799c368a053289f14d482e06dd226624389980f061ac1132e2edd7ea3bd258763d647ae00f15406730cf28fbe097f92bf28c340a86074d6f10b9002964d4005963bdf46bf42c8a71efb41644f57454958ab0252e6cf2403160943240a68a8818f45c00faeff5bf5a4763996af9460bbc08a08075b02a444cb41a688a9508d84a928bdffbf6b7da1bd52a1ec834bc57231740126b0112492ff6918d4225d050150f06415174b063970788d10790f4b32e104d225058607965a1e4c5c950147870036f3440641c4003d0556c0a60200a50fa6805c014180121502a6c1860a098 = true := by decide
private theorem chunk_4_3 : checkChunk [893, 1151, 1307, 1394, 1586, 1690, 1811, 1855, 1935, 1943, 2001, 2250, 2607, 2665, 2791, 2850, 2940, 2954, 3006, 4040, 4048] S_INNER_10 3 0x49c46a7f4e7425ac2eb8e70e30fae60c290180c6cd338f0768eee18f4525c4546ae2a256d5e91055870dd1608ee8063ba4a5447c0a00bf888131a39722fe38581a8f8bbff2fc2f3f11d7d099e21890068ade5f03c6eca347e8873fdd850c282028043fb6171b90351e4095569a47ad18ba5d6baa89db0720216a34a3316034942402528439fff7ae99df882bd38374222b604d4b00867624d2b0258d0a840ad0050c38a1a27abf064c328f9839a50662d43808862de6fa5c0c4d19c30487d4601745390c5595046ba4c533acd55f7d0c528037109eb3c05479f7e5e3ae96d8587db0834b417c0040915f98110641e0905d6a0484c1821061607d0ed50641e010 = true := by decide
theorem chunk_4 : checkChunk [893, 1151, 1307, 1394, 1586, 1690, 1811, 1855, 1935, 1943, 2001, 2250, 2607, 2665, 2791, 2850, 2940, 2954, 3006, 4040, 4048] S_INNER 0 0x205c5a08961f457a4cbd7ba61b8114808d8108ba3363706dae3c7da51d312e8c3716d41eeb9bb626305de6ffa50ff26041fce068b8a12f1f6651bb7cbdd60ae87872b4c215919b0509eac535d3fdf0a189d10728a3db964a813aab8da66024147a9a690e1b74757ff7fd6dcb59a26a403fd5cf59e39fef9288398ad7a55870a81a760a0c06168a00303f271bbdf3b3e9be68c7f151b446fc964207a50900009c5a90767f8f8500f5c5ff87f641ca4f95f359cdf5039cdb9106278016a6daf87c057d2f1aa068430e6a781bd5a282359d234c30a54940122e84040242378ad4c022a61159209e04007aa825540e20c1942a9bc47520160020838845910800c014 = true := by
  have hx0 : (0x205c5a08961f457a4cbd7ba61b8114808d8108ba3363706dae3c7da51d312e8c3716d41eeb9bb626305de6ffa50ff26041fce068b8a12f1f6651bb7cbdd60ae87872b4c215919b0509eac535d3fdf0a189d10728a3db964a813aab8da66024147a9a690e1b74757ff7fd6dcb59a26a403fd5cf59e39fef9288398ad7a55870a81a760a0c06168a00303f271bbdf3b3e9be68c7f151b446fc964207a50900009c5a90767f8f8500f5c5ff87f641ca4f95f359cdf5039cdb9106278016a6daf87c057d2f1aa068430e6a781bd5a282359d234c30a54940122e84040242378ad4c022a61159209e04007aa825540e20c1942a9bc47520160020838845910800c014 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x32f4199d27087fe7ca75926aed29f64b4e255331e53f6fa9623ea38d4616ce860799c368a053289f14d482e06dd226624389980f061ac1132e2edd7ea3bd258763d647ae00f15406730cf28fbe097f92bf28c340a86074d6f10b9002964d4005963bdf46bf42c8a71efb41644f57454958ab0252e6cf2403160943240a68a8818f45c00faeff5bf5a4763996af9460bbc08a08075b02a444cb41a688a9508d84a928bdffbf6b7da1bd52a1ec834bc57231740126b0112492ff6918d4225d050150f06415174b063970788d10790f4b32e104d225058607965a1e4c5c950147870036f3440641c4003d0556c0a60200a50fa6805c014180121502a6c1860a098 := by decide
  have hx1 : (0x205c5a08961f457a4cbd7ba61b8114808d8108ba3363706dae3c7da51d312e8c3716d41eeb9bb626305de6ffa50ff26041fce068b8a12f1f6651bb7cbdd60ae87872b4c215919b0509eac535d3fdf0a189d10728a3db964a813aab8da66024147a9a690e1b74757ff7fd6dcb59a26a403fd5cf59e39fef9288398ad7a55870a81a760a0c06168a00303f271bbdf3b3e9be68c7f151b446fc964207a50900009c5a90767f8f8500f5c5ff87f641ca4f95f359cdf5039cdb9106278016a6daf87c057d2f1aa068430e6a781bd5a282359d234c30a54940122e84040242378ad4c022a61159209e04007aa825540e20c1942a9bc47520160020838845910800c014 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x6ab771ee0a1be7281ea2c58e85a96de81062dd4fe003099050f176128c7586303d8dea7eb47794fa461d7fb12d3ad63dc1613d9442c03c86d582f53c7513e0e814c05b070762a17a7f0dda84ca05f75e28fdd41f6fb1324006ad2d500a08d8340bfdeb4c679bc9c098524c8b8710b30c100214d644281af298332a46d49eceb426800488c5068811f3a7cca9048981c029002a3a24821a9c0846384089110294150ec501d609082992182270b05bf5a004768561457b3384259c0858e078fc4c07371057a489f70659baa0a8704dbc225fdc4a9787abb20398520364504c18e02f15fd2621861800e827e8290201010e270ba8f421800840c2a561281621809c := by decide
  have hx2 : (0x32f4199d27087fe7ca75926aed29f64b4e255331e53f6fa9623ea38d4616ce860799c368a053289f14d482e06dd226624389980f061ac1132e2edd7ea3bd258763d647ae00f15406730cf28fbe097f92bf28c340a86074d6f10b9002964d4005963bdf46bf42c8a71efb41644f57454958ab0252e6cf2403160943240a68a8818f45c00faeff5bf5a4763996af9460bbc08a08075b02a444cb41a688a9508d84a928bdffbf6b7da1bd52a1ec834bc57231740126b0112492ff6918d4225d050150f06415174b063970788d10790f4b32e104d225058607965a1e4c5c950147870036f3440641c4003d0556c0a60200a50fa6805c014180121502a6c1860a098 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x49c46a7f4e7425ac2eb8e70e30fae60c290180c6cd338f0768eee18f4525c4546ae2a256d5e91055870dd1608ee8063ba4a5447c0a00bf888131a39722fe38581a8f8bbff2fc2f3f11d7d099e21890068ade5f03c6eca347e8873fdd850c282028043fb6171b90351e4095569a47ad18ba5d6baa89db0720216a34a3316034942402528439fff7ae99df882bd38374222b604d4b00867624d2b0258d0a840ad0050c38a1a27abf064c328f9839a50662d43808862de6fa5c0c4d19c30487d4601745390c5595046ba4c533acd55f7d0c528037109eb3c05479f7e5e3ae96d8587db0834b417c0040915f98110641e0905d6a0484c1821061607d0ed50641e010 := by decide
  have h01 : checkChunk [893, 1151, 1307, 1394, 1586, 1690, 1811, 1855, 1935, 1943, 2001, 2250, 2607, 2665, 2791, 2850, 2940, 2954, 3006, 4040, 4048] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x205c5a08961f457a4cbd7ba61b8114808d8108ba3363706dae3c7da51d312e8c3716d41eeb9bb626305de6ffa50ff26041fce068b8a12f1f6651bb7cbdd60ae87872b4c215919b0509eac535d3fdf0a189d10728a3db964a813aab8da66024147a9a690e1b74757ff7fd6dcb59a26a403fd5cf59e39fef9288398ad7a55870a81a760a0c06168a00303f271bbdf3b3e9be68c7f151b446fc964207a50900009c5a90767f8f8500f5c5ff87f641ca4f95f359cdf5039cdb9106278016a6daf87c057d2f1aa068430e6a781bd5a282359d234c30a54940122e84040242378ad4c022a61159209e04007aa825540e20c1942a9bc47520160020838845910800c014 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_4_0, by rw [hx1]; exact chunk_4_1⟩
  have h23 : checkChunk [893, 1151, 1307, 1394, 1586, 1690, 1811, 1855, 1935, 1943, 2001, 2250, 2607, 2665, 2791, 2850, 2940, 2954, 3006, 4040, 4048] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x32f4199d27087fe7ca75926aed29f64b4e255331e53f6fa9623ea38d4616ce860799c368a053289f14d482e06dd226624389980f061ac1132e2edd7ea3bd258763d647ae00f15406730cf28fbe097f92bf28c340a86074d6f10b9002964d4005963bdf46bf42c8a71efb41644f57454958ab0252e6cf2403160943240a68a8818f45c00faeff5bf5a4763996af9460bbc08a08075b02a444cb41a688a9508d84a928bdffbf6b7da1bd52a1ec834bc57231740126b0112492ff6918d4225d050150f06415174b063970788d10790f4b32e104d225058607965a1e4c5c950147870036f3440641c4003d0556c0a60200a50fa6805c014180121502a6c1860a098 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_4_2, by rw [hx2]; exact chunk_4_3⟩
  change checkChunk [893, 1151, 1307, 1394, 1586, 1690, 1811, 1855, 1935, 1943, 2001, 2250, 2607, 2665, 2791, 2850, 2940, 2954, 3006, 4040, 4048] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x205c5a08961f457a4cbd7ba61b8114808d8108ba3363706dae3c7da51d312e8c3716d41eeb9bb626305de6ffa50ff26041fce068b8a12f1f6651bb7cbdd60ae87872b4c215919b0509eac535d3fdf0a189d10728a3db964a813aab8da66024147a9a690e1b74757ff7fd6dcb59a26a403fd5cf59e39fef9288398ad7a55870a81a760a0c06168a00303f271bbdf3b3e9be68c7f151b446fc964207a50900009c5a90767f8f8500f5c5ff87f641ca4f95f359cdf5039cdb9106278016a6daf87c057d2f1aa068430e6a781bd5a282359d234c30a54940122e84040242378ad4c022a61159209e04007aa825540e20c1942a9bc47520160020838845910800c014 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_4_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (893, 0xb21c014bec, [0, 5, 7, 24, 41, 75, 58], [0, 5, 7, 24, 41, 75, 58], [0, 5, 7, 24, 41, 75, 58]),
  (1151, 0x77e9774fe2, [0, 1, 7, 72, 79, 9, 20, 73, 34, 51, 17, 32], [0, 1, 7, 72, 79, 9, 20, 73, 34, 51, 17, 32], [0, 1, 7, 72, 79, 9, 20, 73, 35, 34, 17, 51, 18]),
  (1307, 0x49e7674d8a, [0, 4, 6, 58, 80, 7, 24, 41, 75], [0, 4, 6, 58, 80, 7, 24, 41, 75], [0, 4, 6, 58, 80, 7, 24, 41, 75]),
  (1394, 0x29e06744ea, [0, 3, 4, 8, 39, 5, 22, 51, 68, 17, 34], [0, 3, 4, 8, 39, 5, 22, 51, 68, 17, 34], [0, 3, 4, 8, 39, 5, 22, 51, 68, 17, 34]),
  (1586, 0x46ccd544c6, [0, 3, 7, 25, 34, 45, 51, 17, 68], [0, 3, 7, 25, 34, 45, 51, 17, 68], [0, 3, 7, 25, 34, 45, 51, 17, 68]),
  (1690, 0x850f854596, [0, 1, 7, 72, 79, 9, 20, 73, 34, 51, 17, 32], [0, 1, 7, 72, 79, 9, 20, 73, 35, 34, 17, 51, 18], [0, 1, 7, 72, 79, 9, 20, 73, 34, 51, 17, 32]),
  (1811, 0x93f3704c8e, [0, 4, 7, 9, 10, 47, 57, 28, 51, 71, 43], [0, 4, 7, 9, 10, 47, 57, 51, 28, 71, 43], [0, 4, 7, 15, 62, 13, 10, 28, 51, 71]),
  (1855, 0x18c5c54fce, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (1935, 0xc2c9c34f1e, [0, 9, 59, 10, 14, 67, 74, 79, 34, 68, 11, 18], [0, 9, 59, 10, 14, 67, 74, 79, 34, 68, 11, 18], [0, 9, 59, 10, 14, 67, 74, 79, 34, 68, 11, 18]),
  (1943, 0xdb06954e9e, [0, 2, 6, 82, 37, 14, 48, 63, 27, 68, 34, 69], [0, 2, 6, 82, 37, 14, 48, 63, 27, 68, 34, 69], [0, 2, 6, 82, 37, 14, 48, 63, 27, 68, 34, 69]),
  (2001, 0x27b73748be, [0, 4, 5, 54, 18, 30, 33, 74, 36, 82, 66, 37], [0, 4, 5, 54, 14, 68, 34, 18, 30, 36, 66, 37], [0, 4, 5, 64, 18, 30, 33, 82, 36, 37, 66]),
  (2250, 0xf8a8244531, [0, 2, 4, 62, 5, 42, 17, 51, 68, 34], [0, 2, 4, 62, 5, 42, 17, 51, 68, 34], [0, 2, 4, 62, 5, 42, 17, 51, 68, 34]),
  (2607, 0xa4ed64f45, [0, 3, 7, 34, 51, 68, 17], [0, 3, 7, 34, 51, 68, 17], [0, 3, 7, 34, 51, 68, 17]),
  (2665, 0xf6ff744965, [0, 1, 2, 10, 4, 82, 36, 37, 66], [0, 1, 2, 10, 4, 82, 36, 37, 66], [0, 1, 2, 74, 47, 31, 7, 10, 4, 5, 66, 37, 61]),
  (2791, 0x2e7fb74e75, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (2850, 0x5447c6444d, [0, 6, 8, 82, 66, 12, 14, 72, 17, 29, 68, 51], [0, 6, 8, 82, 66, 12, 14, 72, 17, 51, 68], [0, 6, 8, 82, 66, 12, 14, 72, 17, 51, 68]),
  (2940, 0xb1393243ed, [0, 3, 4, 61, 33, 5, 9, 73, 59, 63], [0, 3, 4, 61, 33, 5, 9, 73, 59, 63], [0, 3, 4, 61, 33, 5, 9, 73, 59, 63]),
  (2954, 0x978496451d, [0, 1, 6, 45, 11, 34, 68, 51, 17], [0, 1, 6, 45, 11, 26, 68, 51, 17, 34], [0, 1, 6, 48, 11, 19, 27, 51, 17, 34, 68]),
  (3006, 0x57d7547dd, [0, 1, 4, 8, 30, 12, 29, 80, 23, 31, 51], [0, 1, 4, 8, 30, 12, 29, 80, 23, 31, 51], [0, 1, 4, 8, 30, 12, 29, 80, 23, 31, 51]),
  (4040, 0x3d5d52413f, [0, 3, 7, 32, 9, 10, 74, 18, 13, 21, 28, 56, 36, 44], [0, 3, 7, 34, 13, 45, 32, 51, 9, 21, 36, 56, 80], [0, 3, 7, 32, 9, 10, 74, 24, 28, 51, 80, 13, 56, 14]),
  (4048, 0x24920440bf, [0, 1, 2, 47, 64, 81, 5, 34, 40, 66, 58, 16], [0, 1, 2, 47, 5, 34, 40, 58, 16, 73, 81], [0, 1, 2, 47, 64, 81, 5, 58, 16, 73, 40]),
]
private theorem chunk_4_hits_killed :
    ([893, 1151, 1307, 1394, 1586, 1690, 1811, 1855, 1935, 1943, 2001, 2250, 2607, 2665, 2791, 2850, 2940, 2954, 3006, 4040, 4048]).all (fun idx12 =>
      chunk_4_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0xc83c614000 == e.2.1) &&
        checkWit100 (scaleQ40 1 e.2.1) e.2.2.1 &&
        checkWit100 (scaleQ40 214 e.2.1) e.2.2.2.1 &&
        checkWit100 (scaleQ40 215 e.2.1) e.2.2.2.2)) = true := by
  decide

private theorem chunk_4_kill (idx12 c_sc α : Nat)
    (h12 : idx12 < 4096) (hc : c_sc = 1 ∨ c_sc = 214 ∨ c_sc = 215) (hα : α < 256)
    (hm0 : M0_q40_100 (evalSliceQ ((4 <<< 12) ||| idx12)) ≥ 39) :
    ∃ k, k < 85 ∧ PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ ((4 <<< 12) ||| idx12))) α (mu85 k) = 0 := by
  have hfull : ((4 <<< 12) ||| idx12) >>> 12 = 4 ∧ ((4 <<< 12) ||| idx12) &&& 0xfff = idx12 := by
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : 12 ≤ 12 + i := by omega
      have hsub : 12 + i - 12 = i := by omega
      have hlt : idx12.testBit (12 + i) = false := by
        apply Nat.testBit_lt_two_pow
        have : 4096 ≤ 2 ^ (12 + i) := by
          calc (4096 : Nat) = 2 ^ 12 := rfl
            _ ≤ 2 ^ (12 + i) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hge, hsub, hlt]
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h12i : i < 12
      · have hf : ¬(12 ≤ i) := by omega
        have hff : (0xfff : Nat).testBit i = true := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        simp [hf, hff]
      · have hff : (0xfff : Nat).testBit i = false := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        have hlt : idx12.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have : 4096 ≤ 2 ^ i := by
            calc (4096 : Nat) = 2 ^ 12 := rfl
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hff, hlt]
  have hqeq : evalSliceQ ((4 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xc83c614000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 4 = 4 from rfl, baseQ_eq_4]
  have hseq : evalSliceS ((4 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x205c5a08961f457a4cbd7ba61b8114808d8108ba3363706dae3c7da51d312e8c3716d41eeb9bb626305de6ffa50ff26041fce068b8a12f1f6651bb7cbdd60ae87872b4c215919b0509eac535d3fdf0a189d10728a3db964a813aab8da66024147a9a690e1b74757ff7fd6dcb59a26a403fd5cf59e39fef9288398ad7a55870a81a760a0c06168a00303f271bbdf3b3e9be68c7f151b446fc964207a50900009c5a90767f8f8500f5c5ff87f641ca4f95f359cdf5039cdb9106278016a6daf87c057d2f1aa068430e6a781bd5a282359d234c30a54940122e84040242378ad4c022a61159209e04007aa825540e20c1942a9bc47520160020838845910800c014 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 4 = 4 from rfl, baseS_eq_4]
  have hcc := checkChunk_spec [893, 1151, 1307, 1394, 1586, 1690, 1811, 1855, 1935, 1943, 2001, 2250, 2607, 2665, 2791, 2850, 2940, 2954, 3006, 4040, 4048] S_INNER 0 0x205c5a08961f457a4cbd7ba61b8114808d8108ba3363706dae3c7da51d312e8c3716d41eeb9bb626305de6ffa50ff26041fce068b8a12f1f6651bb7cbdd60ae87872b4c215919b0509eac535d3fdf0a189d10728a3db964a813aab8da66024147a9a690e1b74757ff7fd6dcb59a26a403fd5cf59e39fef9288398ad7a55870a81a760a0c06168a00303f271bbdf3b3e9be68c7f151b446fc964207a50900009c5a90767f8f8500f5c5ff87f641ca4f95f359cdf5039cdb9106278016a6daf87c057d2f1aa068430e6a781bd5a282359d234c30a54940122e84040242378ad4c022a61159209e04007aa825540e20c1942a9bc47520160020838845910800c014 chunk_4 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((4 <<< 12) ||| idx12)) (evalSliceS ((4 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([893, 1151, 1307, 1394, 1586, 1690, 1811, 1855, 1935, 1943, 2001, 2250, 2607, 2665, 2791, 2850, 2940, 2954, 3006, 4040, 4048] : List Nat) := by
      have hgo : ∀ (l : List Nat), l.contains idx12 = true → idx12 ∈ l := by
        intro l; induction l with
        | nil => intro h; simp at h
        | cons x xs ih =>
          intro h
          by_cases hxeq : idx12 = x
          · subst hxeq; exact List.Mem.head _
          · simp only [List.contains, List.elem_cons, beq_false_of_ne hxeq] at h
            exact List.Mem.tail _ (ih h)
      exact hgo _ hhit
    have hrow := List.all_eq_true.mp chunk_4_hits_killed idx12 hmem
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
    rcases hrow with ⟨⟨eidx, eq40, w1, w214, w215⟩, _, ⟨⟨⟨⟨_, hqe⟩, hw1⟩, hw214⟩, hw215⟩⟩
    rw [hqeq, hqe]
    rcases hc with rfl | rfl | rfl
    · exact checkWit100_sound _ w1 hw1 α hα
    · exact checkWit100_sound _ w214 hw214 α hα
    · exact checkWit100_sound _ w215 hw215 α hα

private theorem baseQ_eq_5 : evalListXor B_OUTER.reverse 5 0 = 0x5546125000 := by decide
private theorem baseS_eq_5 : evalListXor S_OUTER.reverse 5 0 = 0x182adb5d3def4b563d3a81d6a40b1bd43025b59c1c38a79f2d3be55e1700ce945e6818bb3a18a14419d22c9052402a8553bd595cd200aa7a3a1b4076da39faf81a52a179550fafaec25878c1d5e0b0a588ddc92b22ca254d4491990cac44a414553bac5ffae54c1b315aba386ebc645a9c1008f89ee088808428b1cf408e20982f1b3f7df6ebe5ae6c424d2d52280c1a522e1743340330a4182401789001008c2c713c68347db71d3b988ad24060a72bb71fc7e250417bd57706380e22ecf87c7587e9dedbe7f329f8ba40c53d31e5377984a1a4d078232f00480642121bdca85a523a5ac0e20c402c70a53c0060218c52e3e8d1c0100c2089504db90e40001c := by decide
private theorem chunk_5_0 : checkChunk [297, 367, 409, 455, 1126, 1389, 1610, 1893, 2344, 2496, 2526, 3209] S_INNER_10 0 0x182adb5d3def4b563d3a81d6a40b1bd43025b59c1c38a79f2d3be55e1700ce945e6818bb3a18a14419d22c9052402a8553bd595cd200aa7a3a1b4076da39faf81a52a179550fafaec25878c1d5e0b0a588ddc92b22ca254d4491990cac44a414553bac5ffae54c1b315aba386ebc645a9c1008f89ee088808428b1cf408e20982f1b3f7df6ebe5ae6c424d2d52280c1a522e1743340330a4182401789001008c2c713c68347db71d3b988ad24060a72bb71fc7e250417bd57706380e22ecf87c7587e9dedbe7f329f8ba40c53d31e5377984a1a4d078232f00480642121bdca85a523a5ac0e20c402c70a53c0060218c52e3e8d1c0100c2089504db90e40001c = true := by decide
private theorem chunk_5_1 : checkChunk [297, 367, 409, 455, 1126, 1389, 1610, 1893, 2344, 2496, 2526, 3209] S_INNER_10 1 0x52c1f0bba1ebe9046f253ffe3a2362bcadc66069cf58de62d3f6eee98644662854f326db65f483986f92b5deda750ed8d32084a02861b9e389c80e3612fc10f876e04ebc47fc95d1b4bf6770cc18b75a29f11a1ceea08147c3061fd1002c5834245c2e1d860af0a45ef59b78b00ebd16b3c7d37739577de09422115e31489e8413ed31f935fbe7bfafdaa69feb523e33c546fa8841356cc486203e9d1010028463ef8f166df1bfc16c7f2f54b1f11d1e40308f7616a693c054bdb040644efc4c77cdd693df064721cb78fbb8effe6c880514db961e9383021c1e076475dd108857e1d625c1fa1040beff68410c41e1165f738450c1860440c87d690010614094 = true := by decide
private theorem chunk_5_2 : checkChunk [297, 367, 409, 455, 1126, 1389, 1610, 1893, 2344, 2496, 2526, 3209] S_INNER_10 2 0x3b59c0cc798089d20d20a356115890300946e81531082108152472c3de508cf0090750935b8625ebd8c28241f192fa83367920b49ac029746ea816dd8dd42248141d71c1a09121ebac8272dcfdfdd7fd2afe42378b97b44aaabb8b812340540076c278a58a6515eeb74863e573eb7a4e364f7784531395523d71af2aa570dab82d9969710a129a11063a09af8522f9f8504e703210075c1cc2d21cb5139408c83c73c1c8400e0032e5b2273ac99e54e967514a0538dcb20d5ed72995c613d05065f5c0852afb004405c5d3c19823241974d8dc23c9605178e1ede0c5ecc11c1008f74437a01814005508d5040420c012288244a1201214012b8822441e206090 = true := by decide
private theorem chunk_5_3 : checkChunk [297, 367, 409, 455, 1126, 1389, 1610, 1893, 2344, 2496, 2526, 3209] S_INNER_10 3 0x71b2eb2ae5842b805f3f1d7e8f70e95894a53de0e26858f5ebe979744f14244c039c6ef3046a0737ae821b0f79a7dedeb6e4fd4860a13aeddd7b589d4511c84878af9e04b2621b94da656d6de405d0028bd2910047fd10402d2c0d5c8f28a82007a5fae7f68aa951d8e742a5ad59a3021998ac0bf4a460322d7b0fbbd4b664a4116f67f5c9029800c5a2e21d3c58cbd1c7269df96531007c5cd6235093850ac073ed72b6198208eeb25582bc380feedc907e02917e3b5a187d6ca1db80b1d46067bfffc82e1ab44c360768bc4aecada60848a611078bf155fdbbe1e38b07d0300544a848a1000800c7871879080100882512282021841c616aa506fd00012018 = true := by decide
theorem chunk_5 : checkChunk [297, 367, 409, 455, 1126, 1389, 1610, 1893, 2344, 2496, 2526, 3209] S_INNER 0 0x182adb5d3def4b563d3a81d6a40b1bd43025b59c1c38a79f2d3be55e1700ce945e6818bb3a18a14419d22c9052402a8553bd595cd200aa7a3a1b4076da39faf81a52a179550fafaec25878c1d5e0b0a588ddc92b22ca254d4491990cac44a414553bac5ffae54c1b315aba386ebc645a9c1008f89ee088808428b1cf408e20982f1b3f7df6ebe5ae6c424d2d52280c1a522e1743340330a4182401789001008c2c713c68347db71d3b988ad24060a72bb71fc7e250417bd57706380e22ecf87c7587e9dedbe7f329f8ba40c53d31e5377984a1a4d078232f00480642121bdca85a523a5ac0e20c402c70a53c0060218c52e3e8d1c0100c2089504db90e40001c = true := by
  have hx0 : (0x182adb5d3def4b563d3a81d6a40b1bd43025b59c1c38a79f2d3be55e1700ce945e6818bb3a18a14419d22c9052402a8553bd595cd200aa7a3a1b4076da39faf81a52a179550fafaec25878c1d5e0b0a588ddc92b22ca254d4491990cac44a414553bac5ffae54c1b315aba386ebc645a9c1008f89ee088808428b1cf408e20982f1b3f7df6ebe5ae6c424d2d52280c1a522e1743340330a4182401789001008c2c713c68347db71d3b988ad24060a72bb71fc7e250417bd57706380e22ecf87c7587e9dedbe7f329f8ba40c53d31e5377984a1a4d078232f00480642121bdca85a523a5ac0e20c402c70a53c0060218c52e3e8d1c0100c2089504db90e40001c ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x3b59c0cc798089d20d20a356115890300946e81531082108152472c3de508cf0090750935b8625ebd8c28241f192fa83367920b49ac029746ea816dd8dd42248141d71c1a09121ebac8272dcfdfdd7fd2afe42378b97b44aaabb8b812340540076c278a58a6515eeb74863e573eb7a4e364f7784531395523d71af2aa570dab82d9969710a129a11063a09af8522f9f8504e703210075c1cc2d21cb5139408c83c73c1c8400e0032e5b2273ac99e54e967514a0538dcb20d5ed72995c613d05065f5c0852afb004405c5d3c19823241974d8dc23c9605178e1ede0c5ecc11c1008f74437a01814005508d5040420c012288244a1201214012b8822441e206090 := by decide
  have hx1 : (0x182adb5d3def4b563d3a81d6a40b1bd43025b59c1c38a79f2d3be55e1700ce945e6818bb3a18a14419d22c9052402a8553bd595cd200aa7a3a1b4076da39faf81a52a179550fafaec25878c1d5e0b0a588ddc92b22ca254d4491990cac44a414553bac5ffae54c1b315aba386ebc645a9c1008f89ee088808428b1cf408e20982f1b3f7df6ebe5ae6c424d2d52280c1a522e1743340330a4182401789001008c2c713c68347db71d3b988ad24060a72bb71fc7e250417bd57706380e22ecf87c7587e9dedbe7f329f8ba40c53d31e5377984a1a4d078232f00480642121bdca85a523a5ac0e20c402c70a53c0060218c52e3e8d1c0100c2089504db90e40001c ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x52c1f0bba1ebe9046f253ffe3a2362bcadc66069cf58de62d3f6eee98644662854f326db65f483986f92b5deda750ed8d32084a02861b9e389c80e3612fc10f876e04ebc47fc95d1b4bf6770cc18b75a29f11a1ceea08147c3061fd1002c5834245c2e1d860af0a45ef59b78b00ebd16b3c7d37739577de09422115e31489e8413ed31f935fbe7bfafdaa69feb523e33c546fa8841356cc486203e9d1010028463ef8f166df1bfc16c7f2f54b1f11d1e40308f7616a693c054bdb040644efc4c77cdd693df064721cb78fbb8effe6c880514db961e9383021c1e076475dd108857e1d625c1fa1040beff68410c41e1165f738450c1860440c87d690010614094 := by decide
  have hx2 : (0x3b59c0cc798089d20d20a356115890300946e81531082108152472c3de508cf0090750935b8625ebd8c28241f192fa83367920b49ac029746ea816dd8dd42248141d71c1a09121ebac8272dcfdfdd7fd2afe42378b97b44aaabb8b812340540076c278a58a6515eeb74863e573eb7a4e364f7784531395523d71af2aa570dab82d9969710a129a11063a09af8522f9f8504e703210075c1cc2d21cb5139408c83c73c1c8400e0032e5b2273ac99e54e967514a0538dcb20d5ed72995c613d05065f5c0852afb004405c5d3c19823241974d8dc23c9605178e1ede0c5ecc11c1008f74437a01814005508d5040420c012288244a1201214012b8822441e206090 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x71b2eb2ae5842b805f3f1d7e8f70e95894a53de0e26858f5ebe979744f14244c039c6ef3046a0737ae821b0f79a7dedeb6e4fd4860a13aeddd7b589d4511c84878af9e04b2621b94da656d6de405d0028bd2910047fd10402d2c0d5c8f28a82007a5fae7f68aa951d8e742a5ad59a3021998ac0bf4a460322d7b0fbbd4b664a4116f67f5c9029800c5a2e21d3c58cbd1c7269df96531007c5cd6235093850ac073ed72b6198208eeb25582bc380feedc907e02917e3b5a187d6ca1db80b1d46067bfffc82e1ab44c360768bc4aecada60848a611078bf155fdbbe1e38b07d0300544a848a1000800c7871879080100882512282021841c616aa506fd00012018 := by decide
  have h01 : checkChunk [297, 367, 409, 455, 1126, 1389, 1610, 1893, 2344, 2496, 2526, 3209] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x182adb5d3def4b563d3a81d6a40b1bd43025b59c1c38a79f2d3be55e1700ce945e6818bb3a18a14419d22c9052402a8553bd595cd200aa7a3a1b4076da39faf81a52a179550fafaec25878c1d5e0b0a588ddc92b22ca254d4491990cac44a414553bac5ffae54c1b315aba386ebc645a9c1008f89ee088808428b1cf408e20982f1b3f7df6ebe5ae6c424d2d52280c1a522e1743340330a4182401789001008c2c713c68347db71d3b988ad24060a72bb71fc7e250417bd57706380e22ecf87c7587e9dedbe7f329f8ba40c53d31e5377984a1a4d078232f00480642121bdca85a523a5ac0e20c402c70a53c0060218c52e3e8d1c0100c2089504db90e40001c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_5_0, by rw [hx1]; exact chunk_5_1⟩
  have h23 : checkChunk [297, 367, 409, 455, 1126, 1389, 1610, 1893, 2344, 2496, 2526, 3209] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x3b59c0cc798089d20d20a356115890300946e81531082108152472c3de508cf0090750935b8625ebd8c28241f192fa83367920b49ac029746ea816dd8dd42248141d71c1a09121ebac8272dcfdfdd7fd2afe42378b97b44aaabb8b812340540076c278a58a6515eeb74863e573eb7a4e364f7784531395523d71af2aa570dab82d9969710a129a11063a09af8522f9f8504e703210075c1cc2d21cb5139408c83c73c1c8400e0032e5b2273ac99e54e967514a0538dcb20d5ed72995c613d05065f5c0852afb004405c5d3c19823241974d8dc23c9605178e1ede0c5ecc11c1008f74437a01814005508d5040420c012288244a1201214012b8822441e206090 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_5_2, by rw [hx2]; exact chunk_5_3⟩
  change checkChunk [297, 367, 409, 455, 1126, 1389, 1610, 1893, 2344, 2496, 2526, 3209] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x182adb5d3def4b563d3a81d6a40b1bd43025b59c1c38a79f2d3be55e1700ce945e6818bb3a18a14419d22c9052402a8553bd595cd200aa7a3a1b4076da39faf81a52a179550fafaec25878c1d5e0b0a588ddc92b22ca254d4491990cac44a414553bac5ffae54c1b315aba386ebc645a9c1008f89ee088808428b1cf408e20982f1b3f7df6ebe5ae6c424d2d52280c1a522e1743340330a4182401789001008c2c713c68347db71d3b988ad24060a72bb71fc7e250417bd57706380e22ecf87c7587e9dedbe7f329f8ba40c53d31e5377984a1a4d078232f00480642121bdca85a523a5ac0e20c402c70a53c0060218c52e3e8d1c0100c2089504db90e40001c = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_5_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (297, 0x5eb3745948, [0, 7, 8, 9, 14, 17, 81, 40, 12, 44, 50, 39], [0, 7, 8, 9, 14, 17, 81, 44, 12, 39, 50], [0, 7, 8, 9, 14, 17, 81, 39, 50, 12, 44]),
  (367, 0xa202d65f68, [0, 1, 2, 47, 6, 18, 52, 14, 40, 29, 27, 34], [0, 1, 2, 47, 10, 76, 6, 40, 29, 19, 14, 72], [0, 1, 2, 47, 10, 76, 6, 29, 27, 40, 34]),
  (409, 0x84bf725998, [0, 3, 13, 34, 14, 21, 41, 24, 58, 46, 19, 28, 43, 50], [0, 3, 13, 34, 38, 48, 14, 50, 24, 21, 22, 62], [0, 3, 13, 34, 38, 48, 14, 53, 28, 18, 36, 50]),
  (455, 0x61c1865e38, [0, 6, 7, 36, 8, 16, 9, 14, 12, 32, 39, 45, 22], [0, 6, 7, 36, 9, 14, 32, 39, 34, 45], [0, 6, 7, 36, 8, 16, 9, 14, 22, 39, 76, 45, 32]),
  (1126, 0xaa63a05662, [0, 7, 8, 16, 36, 82, 9, 32, 61, 72, 79, 74, 12], [0, 7, 8, 55, 9, 73, 11, 61, 72, 74, 79, 14], [0, 7, 8, 16, 36, 82, 9, 45, 73, 79, 48, 74]),
  (1389, 0x25b2a05b6a, [0, 4, 5, 78, 8, 23, 25, 74, 47, 72, 79], [0, 4, 5, 51, 68, 80, 8, 74, 42, 28, 16, 38, 47], [0, 4, 5, 51, 68, 80, 8, 38, 42, 72, 74, 47]),
  (1610, 0x258bc15526, [0, 3, 4, 18, 5, 13, 32, 73, 60, 38, 34, 28, 59], [0, 3, 4, 30, 39, 5, 56, 38, 48, 34, 60, 32], [0, 3, 4, 18, 5, 29, 55, 31, 32, 34, 60, 48, 13, 38]),
  (1893, 0xffa6b75a6e, [0, 4, 6, 58, 80, 15, 62, 16, 24, 28, 11, 40], [0, 4, 6, 58, 80, 15, 62, 16, 24, 28, 11, 40], [0, 4, 6, 58, 80, 15, 62, 16, 24, 28, 11, 40]),
  (2344, 0x5d96475149, [0, 2, 9, 59, 63, 73], [0, 2, 9, 59, 63, 73], [0, 2, 9, 59, 63, 73]),
  (2496, 0xb33ca55039, [0, 1, 2, 47, 79, 4, 9, 59, 63, 73], [0, 1, 2, 47, 79, 10, 4, 9, 59, 63, 73], [0, 1, 2, 47, 79, 10, 4, 9, 5, 78, 63, 59]),
  (2526, 0x7b2be357b9, [0, 11, 14, 34, 51, 18, 28, 33, 45, 62, 79], [0, 11, 14, 34, 51, 18, 28, 33, 45, 62, 79], [0, 11, 14, 34, 51, 18, 28, 33, 45, 62, 79]),
  (3209, 0x9634615913, [0, 9, 10, 19, 14, 67, 33, 50, 84, 16], [0, 9, 10, 16, 14, 67, 84, 33, 50], [0, 9, 10, 16, 14, 67, 84, 33, 50]),
]
private theorem chunk_5_hits_killed :
    ([297, 367, 409, 455, 1126, 1389, 1610, 1893, 2344, 2496, 2526, 3209]).all (fun idx12 =>
      chunk_5_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x5546125000 == e.2.1) &&
        checkWit100 (scaleQ40 1 e.2.1) e.2.2.1 &&
        checkWit100 (scaleQ40 214 e.2.1) e.2.2.2.1 &&
        checkWit100 (scaleQ40 215 e.2.1) e.2.2.2.2)) = true := by
  decide

private theorem chunk_5_kill (idx12 c_sc α : Nat)
    (h12 : idx12 < 4096) (hc : c_sc = 1 ∨ c_sc = 214 ∨ c_sc = 215) (hα : α < 256)
    (hm0 : M0_q40_100 (evalSliceQ ((5 <<< 12) ||| idx12)) ≥ 39) :
    ∃ k, k < 85 ∧ PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ ((5 <<< 12) ||| idx12))) α (mu85 k) = 0 := by
  have hfull : ((5 <<< 12) ||| idx12) >>> 12 = 5 ∧ ((5 <<< 12) ||| idx12) &&& 0xfff = idx12 := by
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : 12 ≤ 12 + i := by omega
      have hsub : 12 + i - 12 = i := by omega
      have hlt : idx12.testBit (12 + i) = false := by
        apply Nat.testBit_lt_two_pow
        have : 4096 ≤ 2 ^ (12 + i) := by
          calc (4096 : Nat) = 2 ^ 12 := rfl
            _ ≤ 2 ^ (12 + i) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hge, hsub, hlt]
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h12i : i < 12
      · have hf : ¬(12 ≤ i) := by omega
        have hff : (0xfff : Nat).testBit i = true := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        simp [hf, hff]
      · have hff : (0xfff : Nat).testBit i = false := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        have hlt : idx12.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have : 4096 ≤ 2 ^ i := by
            calc (4096 : Nat) = 2 ^ 12 := rfl
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hff, hlt]
  have hqeq : evalSliceQ ((5 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x5546125000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 5 = 5 from rfl, baseQ_eq_5]
  have hseq : evalSliceS ((5 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x182adb5d3def4b563d3a81d6a40b1bd43025b59c1c38a79f2d3be55e1700ce945e6818bb3a18a14419d22c9052402a8553bd595cd200aa7a3a1b4076da39faf81a52a179550fafaec25878c1d5e0b0a588ddc92b22ca254d4491990cac44a414553bac5ffae54c1b315aba386ebc645a9c1008f89ee088808428b1cf408e20982f1b3f7df6ebe5ae6c424d2d52280c1a522e1743340330a4182401789001008c2c713c68347db71d3b988ad24060a72bb71fc7e250417bd57706380e22ecf87c7587e9dedbe7f329f8ba40c53d31e5377984a1a4d078232f00480642121bdca85a523a5ac0e20c402c70a53c0060218c52e3e8d1c0100c2089504db90e40001c := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 5 = 5 from rfl, baseS_eq_5]
  have hcc := checkChunk_spec [297, 367, 409, 455, 1126, 1389, 1610, 1893, 2344, 2496, 2526, 3209] S_INNER 0 0x182adb5d3def4b563d3a81d6a40b1bd43025b59c1c38a79f2d3be55e1700ce945e6818bb3a18a14419d22c9052402a8553bd595cd200aa7a3a1b4076da39faf81a52a179550fafaec25878c1d5e0b0a588ddc92b22ca254d4491990cac44a414553bac5ffae54c1b315aba386ebc645a9c1008f89ee088808428b1cf408e20982f1b3f7df6ebe5ae6c424d2d52280c1a522e1743340330a4182401789001008c2c713c68347db71d3b988ad24060a72bb71fc7e250417bd57706380e22ecf87c7587e9dedbe7f329f8ba40c53d31e5377984a1a4d078232f00480642121bdca85a523a5ac0e20c402c70a53c0060218c52e3e8d1c0100c2089504db90e40001c chunk_5 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((5 <<< 12) ||| idx12)) (evalSliceS ((5 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([297, 367, 409, 455, 1126, 1389, 1610, 1893, 2344, 2496, 2526, 3209] : List Nat) := by
      have hgo : ∀ (l : List Nat), l.contains idx12 = true → idx12 ∈ l := by
        intro l; induction l with
        | nil => intro h; simp at h
        | cons x xs ih =>
          intro h
          by_cases hxeq : idx12 = x
          · subst hxeq; exact List.Mem.head _
          · simp only [List.contains, List.elem_cons, beq_false_of_ne hxeq] at h
            exact List.Mem.tail _ (ih h)
      exact hgo _ hhit
    have hrow := List.all_eq_true.mp chunk_5_hits_killed idx12 hmem
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
    rcases hrow with ⟨⟨eidx, eq40, w1, w214, w215⟩, _, ⟨⟨⟨⟨_, hqe⟩, hw1⟩, hw214⟩, hw215⟩⟩
    rw [hqeq, hqe]
    rcases hc with rfl | rfl | rfl
    · exact checkWit100_sound _ w1 hw1 α hα
    · exact checkWit100_sound _ w214 hw214 α hα
    · exact checkWit100_sound _ w215 hw215 α hα

private theorem baseQ_eq_6 : evalListXor B_OUTER.reverse 6 0 = 0x3c03f16000 := by decide
private theorem baseS_eq_6 : evalListXor S_OUTER.reverse 6 0 = 0x6f846318ae812fea3db8669c85a03c68122c00ca941a9002f1a2f130a9154c8065e5eb548fe73c2642af576539bad416c3e9842058698481118be174a60ff838020afa7e167c16413f5dc245dc05c1fb29890c640d720665602c94440a44580452cecc0c03128941bd50d291492c2510300a1d473a61a3629423914084102404038131f1118d61a09ce501a41620499a7e6844a831a0226080641c18191100142ffd89202493b92c29088862705a40214704c30a549b00c5448e000062c88c3462a2e8e34d8f94a9ea3220ad28f994626d442a83c7d389a08c100400735ac8607255bd2e81f20240800d8d178240010e5228a8c42190020049a559129640808c := by decide
private theorem chunk_6_0 : checkChunk [245, 765, 1301, 1360, 1821, 2461, 2771, 2878, 3024, 3197] S_INNER_10 0 0x6f846318ae812fea3db8669c85a03c68122c00ca941a9002f1a2f130a9154c8065e5eb548fe73c2642af576539bad416c3e9842058698481118be174a60ff838020afa7e167c16413f5dc245dc05c1fb29890c640d720665602c94440a44580452cecc0c03128941bd50d291492c2510300a1d473a61a3629423914084102404038131f1118d61a09ce501a41620499a7e6844a831a0226080641c18191100142ffd89202493b92c29088862705a40214704c30a549b00c5448e000062c88c3462a2e8e34d8f94a9ea3220ad28f994626d442a83c7d389a08c100400735ac8607255bd2e81f20240800d8d178240010e5228a8c42190020049a559129640808c = true := by decide
private theorem chunk_6_1 : checkChunk [245, 765, 1301, 1360, 1821, 2461, 2771, 2878, 3024, 3197] S_INNER_10 1 0x256f48fe32858db86fa7d8b41b8845008fcfd53f477ae9ff0f6ffa873851e43c6f7ed534d00b1efa34efce2bb18ff04b437459dca2089718a258af346eca12386eb815bb048f2c3e49baddf4c5fdc60488a5df53c118a26fe7bb1299a62ca42423a94e4e7ffd35fed2fff3d1979efc5c1fddc6c89dd65602842931d1f5d69a183f773f75d29d63b15f7dea16af5a7bb3e900a96344967e001e6023fd9900021c60633a5e7d1fb1f07eef2de481cbfa14b02b8b9e127ce8d06735884e246a880460e8d7ae496e20a1d9f09bd0fa361ddd11d450b10938298d90460526149c04407fe6515180ea1e401282406a8e61c1945fb8c44520060a6008887dab8861c004 = true := by decide
private theorem chunk_6_2 : checkChunk [245, 765, 1301, 1360, 1821, 2461, 2771, 2878, 3024, 3197] S_INNER_10 2 0x4cf77889eaeeed6e0da2441c30f3b78c2b4f5d43b92a1695c9bd66ad60450ee4328aa37cee79b88983bff9b49a680410a62dfdc810a9078f4538b7dff1e220880c452ac6e3e298045187c858f418a6a38baa8778a42f97628e0686c98540a810713718f67392d0b43b420b4c547b3b049a55623bf792beb02d7a8fa561eede24010367fded741e1ff69d4526c12abc787c0823d915a44ed85a9201d59a8408503fff748050e00e03f722258af9a4b3e3974a4eed3c06c91d6d5f119b8637a41872d0c1b8bc9367c4174db3a98deb554c60185704decbfbf76db5e2878d8008d820f0c343e1081a00f975fd2f8600e090284904b4c1921a21eb7d36ef8620e000 = true := by decide
private theorem chunk_6_3 : checkChunk [245, 765, 1301, 1360, 1821, 2461, 2771, 2878, 3024, 3197] S_INNER_10 3 0x61c536f76ea4f3c5fbdfa34aedbcee4b6ac88b66a4a6f6837706d1af101a65838119d1cb1959a55f5ff60fa125d204d26b02034eac81416f6ebf99f3927ca8860f7c503f111a27b2760d7e9ede0a15c2a86544f68453368099100142928543000509ab40f7d6c0b54ed2a0c8ac9e248b582b9b450254bd03d702f34102860383df569792e641c0e3505ae9478508e51eb60ce12609212b8c4963e301a950a587061c7fe096c06dfa0c5800c083509d6606506797ae121084ee499d5c095a028709afef5b872d3cc248f08d45f24dcf31c882d3610205bda71e3e3a1ea46c4f82d432f3ce01006006bfa30528a21200a25d96835c0041241aa5012569801a088 = true := by decide
theorem chunk_6 : checkChunk [245, 765, 1301, 1360, 1821, 2461, 2771, 2878, 3024, 3197] S_INNER 0 0x6f846318ae812fea3db8669c85a03c68122c00ca941a9002f1a2f130a9154c8065e5eb548fe73c2642af576539bad416c3e9842058698481118be174a60ff838020afa7e167c16413f5dc245dc05c1fb29890c640d720665602c94440a44580452cecc0c03128941bd50d291492c2510300a1d473a61a3629423914084102404038131f1118d61a09ce501a41620499a7e6844a831a0226080641c18191100142ffd89202493b92c29088862705a40214704c30a549b00c5448e000062c88c3462a2e8e34d8f94a9ea3220ad28f994626d442a83c7d389a08c100400735ac8607255bd2e81f20240800d8d178240010e5228a8c42190020049a559129640808c = true := by
  have hx0 : (0x6f846318ae812fea3db8669c85a03c68122c00ca941a9002f1a2f130a9154c8065e5eb548fe73c2642af576539bad416c3e9842058698481118be174a60ff838020afa7e167c16413f5dc245dc05c1fb29890c640d720665602c94440a44580452cecc0c03128941bd50d291492c2510300a1d473a61a3629423914084102404038131f1118d61a09ce501a41620499a7e6844a831a0226080641c18191100142ffd89202493b92c29088862705a40214704c30a549b00c5448e000062c88c3462a2e8e34d8f94a9ea3220ad28f994626d442a83c7d389a08c100400735ac8607255bd2e81f20240800d8d178240010e5228a8c42190020049a559129640808c ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x4cf77889eaeeed6e0da2441c30f3b78c2b4f5d43b92a1695c9bd66ad60450ee4328aa37cee79b88983bff9b49a680410a62dfdc810a9078f4538b7dff1e220880c452ac6e3e298045187c858f418a6a38baa8778a42f97628e0686c98540a810713718f67392d0b43b420b4c547b3b049a55623bf792beb02d7a8fa561eede24010367fded741e1ff69d4526c12abc787c0823d915a44ed85a9201d59a8408503fff748050e00e03f722258af9a4b3e3974a4eed3c06c91d6d5f119b8637a41872d0c1b8bc9367c4174db3a98deb554c60185704decbfbf76db5e2878d8008d820f0c343e1081a00f975fd2f8600e090284904b4c1921a21eb7d36ef8620e000 := by decide
  have hx1 : (0x6f846318ae812fea3db8669c85a03c68122c00ca941a9002f1a2f130a9154c8065e5eb548fe73c2642af576539bad416c3e9842058698481118be174a60ff838020afa7e167c16413f5dc245dc05c1fb29890c640d720665602c94440a44580452cecc0c03128941bd50d291492c2510300a1d473a61a3629423914084102404038131f1118d61a09ce501a41620499a7e6844a831a0226080641c18191100142ffd89202493b92c29088862705a40214704c30a549b00c5448e000062c88c3462a2e8e34d8f94a9ea3220ad28f994626d442a83c7d389a08c100400735ac8607255bd2e81f20240800d8d178240010e5228a8c42190020049a559129640808c ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x256f48fe32858db86fa7d8b41b8845008fcfd53f477ae9ff0f6ffa873851e43c6f7ed534d00b1efa34efce2bb18ff04b437459dca2089718a258af346eca12386eb815bb048f2c3e49baddf4c5fdc60488a5df53c118a26fe7bb1299a62ca42423a94e4e7ffd35fed2fff3d1979efc5c1fddc6c89dd65602842931d1f5d69a183f773f75d29d63b15f7dea16af5a7bb3e900a96344967e001e6023fd9900021c60633a5e7d1fb1f07eef2de481cbfa14b02b8b9e127ce8d06735884e246a880460e8d7ae496e20a1d9f09bd0fa361ddd11d450b10938298d90460526149c04407fe6515180ea1e401282406a8e61c1945fb8c44520060a6008887dab8861c004 := by decide
  have hx2 : (0x4cf77889eaeeed6e0da2441c30f3b78c2b4f5d43b92a1695c9bd66ad60450ee4328aa37cee79b88983bff9b49a680410a62dfdc810a9078f4538b7dff1e220880c452ac6e3e298045187c858f418a6a38baa8778a42f97628e0686c98540a810713718f67392d0b43b420b4c547b3b049a55623bf792beb02d7a8fa561eede24010367fded741e1ff69d4526c12abc787c0823d915a44ed85a9201d59a8408503fff748050e00e03f722258af9a4b3e3974a4eed3c06c91d6d5f119b8637a41872d0c1b8bc9367c4174db3a98deb554c60185704decbfbf76db5e2878d8008d820f0c343e1081a00f975fd2f8600e090284904b4c1921a21eb7d36ef8620e000 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x61c536f76ea4f3c5fbdfa34aedbcee4b6ac88b66a4a6f6837706d1af101a65838119d1cb1959a55f5ff60fa125d204d26b02034eac81416f6ebf99f3927ca8860f7c503f111a27b2760d7e9ede0a15c2a86544f68453368099100142928543000509ab40f7d6c0b54ed2a0c8ac9e248b582b9b450254bd03d702f34102860383df569792e641c0e3505ae9478508e51eb60ce12609212b8c4963e301a950a587061c7fe096c06dfa0c5800c083509d6606506797ae121084ee499d5c095a028709afef5b872d3cc248f08d45f24dcf31c882d3610205bda71e3e3a1ea46c4f82d432f3ce01006006bfa30528a21200a25d96835c0041241aa5012569801a088 := by decide
  have h01 : checkChunk [245, 765, 1301, 1360, 1821, 2461, 2771, 2878, 3024, 3197] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x6f846318ae812fea3db8669c85a03c68122c00ca941a9002f1a2f130a9154c8065e5eb548fe73c2642af576539bad416c3e9842058698481118be174a60ff838020afa7e167c16413f5dc245dc05c1fb29890c640d720665602c94440a44580452cecc0c03128941bd50d291492c2510300a1d473a61a3629423914084102404038131f1118d61a09ce501a41620499a7e6844a831a0226080641c18191100142ffd89202493b92c29088862705a40214704c30a549b00c5448e000062c88c3462a2e8e34d8f94a9ea3220ad28f994626d442a83c7d389a08c100400735ac8607255bd2e81f20240800d8d178240010e5228a8c42190020049a559129640808c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_6_0, by rw [hx1]; exact chunk_6_1⟩
  have h23 : checkChunk [245, 765, 1301, 1360, 1821, 2461, 2771, 2878, 3024, 3197] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x4cf77889eaeeed6e0da2441c30f3b78c2b4f5d43b92a1695c9bd66ad60450ee4328aa37cee79b88983bff9b49a680410a62dfdc810a9078f4538b7dff1e220880c452ac6e3e298045187c858f418a6a38baa8778a42f97628e0686c98540a810713718f67392d0b43b420b4c547b3b049a55623bf792beb02d7a8fa561eede24010367fded741e1ff69d4526c12abc787c0823d915a44ed85a9201d59a8408503fff748050e00e03f722258af9a4b3e3974a4eed3c06c91d6d5f119b8637a41872d0c1b8bc9367c4174db3a98deb554c60185704decbfbf76db5e2878d8008d820f0c343e1081a00f975fd2f8600e090284904b4c1921a21eb7d36ef8620e000 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_6_2, by rw [hx2]; exact chunk_6_3⟩
  change checkChunk [245, 765, 1301, 1360, 1821, 2461, 2771, 2878, 3024, 3197] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x6f846318ae812fea3db8669c85a03c68122c00ca941a9002f1a2f130a9154c8065e5eb548fe73c2642af576539bad416c3e9842058698481118be174a60ff838020afa7e167c16413f5dc245dc05c1fb29890c640d720665602c94440a44580452cecc0c03128941bd50d291492c2510300a1d473a61a3629423914084102404038131f1118d61a09ce501a41620499a7e6844a831a0226080641c18191100142ffd89202493b92c29088862705a40214704c30a549b00c5448e000062c88c3462a2e8e34d8f94a9ea3220ad28f994626d442a83c7d389a08c100400735ac8607255bd2e81f20240800d8d178240010e5228a8c42190020049a559129640808c = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_6_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (245, 0xd3e426af0, [0, 4, 10, 57, 45, 48, 19, 74, 28, 59, 50, 38], [0, 4, 10, 57, 45, 48, 19, 58, 28, 38, 50, 59], [0, 4, 10, 57, 45, 48, 19, 38, 59, 50, 28]),
  (765, 0xd72a556bf4, [0, 4, 6, 50, 68, 51, 58, 54, 80], [0, 4, 6, 50, 68, 51, 58, 54, 80], [0, 4, 6, 50, 68, 51, 58, 54, 80]),
  (1301, 0xb2ca246a8a, [0, 4, 7, 67, 14, 16, 33, 50, 84], [0, 4, 7, 67, 14, 16, 33, 50, 84], [0, 4, 7, 67, 14, 16, 33, 50, 84]),
  (1360, 0x59fb9160aa, [0, 3, 4, 8, 39, 5, 22, 68, 54, 80, 58], [0, 3, 4, 8, 39, 5, 22, 7, 54, 80, 19, 68, 34], [0, 3, 4, 8, 39, 5, 22, 7, 68, 80, 58, 54]),
  (1821, 0x68de336b8e, [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58]),
  (2461, 0x2887a56b99, [0, 1, 2, 54, 4, 58, 68, 80], [0, 1, 2, 54, 4, 58, 68, 80], [0, 1, 2, 81, 4, 5, 61, 41, 34, 42, 58, 68, 54, 80]),
  (2771, 0x48b9c46cb5, [0, 1, 2, 47, 79, 4, 9, 15, 62], [0, 1, 2, 47, 79, 10, 4, 9, 15, 62], [0, 1, 2, 47, 79, 10, 4, 9, 15, 62]),
  (2878, 0x26d0f567cd, [0, 2, 4, 62, 5, 42, 17, 82, 10, 84, 57], [0, 2, 4, 62, 5, 42, 40, 68, 10, 21, 84, 55, 33], [0, 2, 4, 62, 5, 42, 40, 37, 75, 82, 10, 17]),
  (3024, 0x19a20760bd, [0, 2, 4, 15, 5, 71, 38, 21, 49, 54, 27, 33, 80], [0, 2, 4, 15, 5, 71, 40, 37, 82, 54, 80, 33], [0, 2, 4, 15, 5, 71, 40, 68, 80, 30, 11, 27]),
  (3197, 0x9773c36be3, [0, 1, 2, 50, 4, 9, 55, 21, 54, 68, 6, 51], [0, 1, 2, 50, 4, 9, 36, 6, 73, 58, 84, 54], [0, 1, 2, 50, 4, 9, 36, 55, 21, 68, 14, 54]),
]
private theorem chunk_6_hits_killed :
    ([245, 765, 1301, 1360, 1821, 2461, 2771, 2878, 3024, 3197]).all (fun idx12 =>
      chunk_6_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x3c03f16000 == e.2.1) &&
        checkWit100 (scaleQ40 1 e.2.1) e.2.2.1 &&
        checkWit100 (scaleQ40 214 e.2.1) e.2.2.2.1 &&
        checkWit100 (scaleQ40 215 e.2.1) e.2.2.2.2)) = true := by
  decide

private theorem chunk_6_kill (idx12 c_sc α : Nat)
    (h12 : idx12 < 4096) (hc : c_sc = 1 ∨ c_sc = 214 ∨ c_sc = 215) (hα : α < 256)
    (hm0 : M0_q40_100 (evalSliceQ ((6 <<< 12) ||| idx12)) ≥ 39) :
    ∃ k, k < 85 ∧ PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ ((6 <<< 12) ||| idx12))) α (mu85 k) = 0 := by
  have hfull : ((6 <<< 12) ||| idx12) >>> 12 = 6 ∧ ((6 <<< 12) ||| idx12) &&& 0xfff = idx12 := by
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : 12 ≤ 12 + i := by omega
      have hsub : 12 + i - 12 = i := by omega
      have hlt : idx12.testBit (12 + i) = false := by
        apply Nat.testBit_lt_two_pow
        have : 4096 ≤ 2 ^ (12 + i) := by
          calc (4096 : Nat) = 2 ^ 12 := rfl
            _ ≤ 2 ^ (12 + i) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hge, hsub, hlt]
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h12i : i < 12
      · have hf : ¬(12 ≤ i) := by omega
        have hff : (0xfff : Nat).testBit i = true := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        simp [hf, hff]
      · have hff : (0xfff : Nat).testBit i = false := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        have hlt : idx12.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have : 4096 ≤ 2 ^ i := by
            calc (4096 : Nat) = 2 ^ 12 := rfl
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hff, hlt]
  have hqeq : evalSliceQ ((6 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x3c03f16000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 6 = 6 from rfl, baseQ_eq_6]
  have hseq : evalSliceS ((6 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x6f846318ae812fea3db8669c85a03c68122c00ca941a9002f1a2f130a9154c8065e5eb548fe73c2642af576539bad416c3e9842058698481118be174a60ff838020afa7e167c16413f5dc245dc05c1fb29890c640d720665602c94440a44580452cecc0c03128941bd50d291492c2510300a1d473a61a3629423914084102404038131f1118d61a09ce501a41620499a7e6844a831a0226080641c18191100142ffd89202493b92c29088862705a40214704c30a549b00c5448e000062c88c3462a2e8e34d8f94a9ea3220ad28f994626d442a83c7d389a08c100400735ac8607255bd2e81f20240800d8d178240010e5228a8c42190020049a559129640808c := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 6 = 6 from rfl, baseS_eq_6]
  have hcc := checkChunk_spec [245, 765, 1301, 1360, 1821, 2461, 2771, 2878, 3024, 3197] S_INNER 0 0x6f846318ae812fea3db8669c85a03c68122c00ca941a9002f1a2f130a9154c8065e5eb548fe73c2642af576539bad416c3e9842058698481118be174a60ff838020afa7e167c16413f5dc245dc05c1fb29890c640d720665602c94440a44580452cecc0c03128941bd50d291492c2510300a1d473a61a3629423914084102404038131f1118d61a09ce501a41620499a7e6844a831a0226080641c18191100142ffd89202493b92c29088862705a40214704c30a549b00c5448e000062c88c3462a2e8e34d8f94a9ea3220ad28f994626d442a83c7d389a08c100400735ac8607255bd2e81f20240800d8d178240010e5228a8c42190020049a559129640808c chunk_6 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((6 <<< 12) ||| idx12)) (evalSliceS ((6 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([245, 765, 1301, 1360, 1821, 2461, 2771, 2878, 3024, 3197] : List Nat) := by
      have hgo : ∀ (l : List Nat), l.contains idx12 = true → idx12 ∈ l := by
        intro l; induction l with
        | nil => intro h; simp at h
        | cons x xs ih =>
          intro h
          by_cases hxeq : idx12 = x
          · subst hxeq; exact List.Mem.head _
          · simp only [List.contains, List.elem_cons, beq_false_of_ne hxeq] at h
            exact List.Mem.tail _ (ih h)
      exact hgo _ hhit
    have hrow := List.all_eq_true.mp chunk_6_hits_killed idx12 hmem
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
    rcases hrow with ⟨⟨eidx, eq40, w1, w214, w215⟩, _, ⟨⟨⟨⟨_, hqe⟩, hw1⟩, hw214⟩, hw215⟩⟩
    rw [hqeq, hqe]
    rcases hc with rfl | rfl | rfl
    · exact checkWit100_sound _ w1 hw1 α hα
    · exact checkWit100_sound _ w214 hw214 α hα
    · exact checkWit100_sound _ w215 hw215 α hα

private theorem baseQ_eq_7 : evalListXor B_OUTER.reverse 7 0 = 0xa179827000 := by decide
private theorem baseS_eq_7 : evalListXor S_OUTER.reverse 7 0 = 0x57f2e24d057121c64c3f9cec3a2a333caf88bdecbb4147f072a569cba324ac980c9b27f15e642b446b209d0acef50cf3d1a83d1432c801e44dc11a7ec1e00828602aefc556e222eaf4ef7fb1da1881ff2885c2678c63b562a587a6c50060d8047d6f095de283b0257bf705627e322b0a93cfdae6471ec4709832aa5861c6743436ec0480e1700e0ec0986b92f9fbf669922e941a541754380e021ac580100004591cc3379f6b0ec4d76f854671f0a89f0342c91d0746a08135afb818e6fe8c3412582e273600248e78f07bbdb74a44c8378cbb825eebb8a1085c000056cbc0080aa1962d618e0a00d6d50d7f8c00e1162a508460c1960e00437d513a90004084 := by decide
private theorem chunk_7_0 : checkChunk [131, 651, 1024, 1544, 1917, 2539, 2725, 2859, 2947, 3587] S_INNER_10 0 0x57f2e24d057121c64c3f9cec3a2a333caf88bdecbb4147f072a569cba324ac980c9b27f15e642b446b209d0acef50cf3d1a83d1432c801e44dc11a7ec1e00828602aefc556e222eaf4ef7fb1da1881ff2885c2678c63b562a587a6c50060d8047d6f095de283b0257bf705627e322b0a93cfdae6471ec4709832aa5861c6743436ec0480e1700e0ec0986b92f9fbf669922e941a541754380e021ac580100004591cc3379f6b0ec4d76f854671f0a89f0342c91d0746a08135afb818e6fe8c3412582e273600248e78f07bbdb74a44c8378cbb825eebb8a1085c000056cbc0080aa1962d618e0a00d6d50d7f8c00e1162a508460c1960e00437d513a90004084 = true := by decide
private theorem chunk_7_1 : checkChunk [131, 651, 1024, 1544, 1917, 2539, 2725, 2859, 2947, 3587] S_INNER_10 1 0x1d19c9ab997583941e2022c4a4024a54326b681968213e0d8c68627c3260042406001991018809981d60044446c028ae5135e0e8c8a9127dfe12543e0925e2280c9800004411189582086000c3e0860089a911504009116822102018ac0824240c088b1f9e6c0c9a14582422a080f246bc180169e0a9311088380ac91000ca280a1a0a0422600c1f030080204081c440054679d121210858900625200001020c16827049c6e70618808820c0806112aaf46d818941a1489416143056a05c88041012116a32e190864b32c0c06585cd774b1cc1b09000188c140a0126310d0c2807127a5260961600445ac0028021218c27c0e8e1c0000660025075838e21000c = true := by decide
private theorem chunk_7_2 : checkChunk [131, 651, 1024, 1544, 1917, 2539, 2725, 2859, 2947, 3587] S_INNER_10 2 0x7481f9dc411ee3427c25be6c8f79b8d896ebe0659671c1674abafe566a74eefc5bf46fd93ffaafebaa3033db6d27dcf5b46c44fc7a0882ea19724cd5960dd0986e653f7da37cacaf9a3575acf205e6a78aa6497b253e24654badb4488f6428105e96dda79203e9d0fde5dcbf6365351e3990a59a8aedd9a2216bb4bd84388e14346e528c1d8971b1aae02f102ef1038b904ef36b70133880d4f4070803850840491e3e97eb18b9eb094528aef80e5b5dd30c44fa6fdb69591c7ea9830201a418022a077cc71cd7e3858fe8b9125885e63ad0c60547f3caf6e9f9e687a81100b05804e84001741240afad7d47884000885031281021941621e1a53ec780602008 = true := by decide
private theorem chunk_7_3 : checkChunk [131, 651, 1024, 1544, 1917, 2539, 2725, 2859, 2947, 3587] S_INNER_10 3 0x3e6ad23add1a41102e3a00441151c1b00b0835904511b89ab477f5e1fb304640516f51b960168d37dc70aa95e512f8a834f1990080699173aaa102955ec83a9802d7d0b8b18f96d0ecd26a1debfde1582b8a9a4ce954806fcc3a3295230cd4302ff15fe5eeec556f924afdffbdd7ec5216477e152d5a2cc23161142cf5fe300808985c08de9973a06978c4a2978b31a207261ea0052564e04af038ed83940a4806808de9b294b1375ea28d28099fe16824230c6e293c814c3fc521cd44a3a02800603831c3fd63ebb64d53c4c0970c594640bc3789186adbf5afe7a1cfd7cc9055b7043f006c0e403d22b03a8461c0125da1449120021e41a0881a7e9e416080 = true := by decide
theorem chunk_7 : checkChunk [131, 651, 1024, 1544, 1917, 2539, 2725, 2859, 2947, 3587] S_INNER 0 0x57f2e24d057121c64c3f9cec3a2a333caf88bdecbb4147f072a569cba324ac980c9b27f15e642b446b209d0acef50cf3d1a83d1432c801e44dc11a7ec1e00828602aefc556e222eaf4ef7fb1da1881ff2885c2678c63b562a587a6c50060d8047d6f095de283b0257bf705627e322b0a93cfdae6471ec4709832aa5861c6743436ec0480e1700e0ec0986b92f9fbf669922e941a541754380e021ac580100004591cc3379f6b0ec4d76f854671f0a89f0342c91d0746a08135afb818e6fe8c3412582e273600248e78f07bbdb74a44c8378cbb825eebb8a1085c000056cbc0080aa1962d618e0a00d6d50d7f8c00e1162a508460c1960e00437d513a90004084 = true := by
  have hx0 : (0x57f2e24d057121c64c3f9cec3a2a333caf88bdecbb4147f072a569cba324ac980c9b27f15e642b446b209d0acef50cf3d1a83d1432c801e44dc11a7ec1e00828602aefc556e222eaf4ef7fb1da1881ff2885c2678c63b562a587a6c50060d8047d6f095de283b0257bf705627e322b0a93cfdae6471ec4709832aa5861c6743436ec0480e1700e0ec0986b92f9fbf669922e941a541754380e021ac580100004591cc3379f6b0ec4d76f854671f0a89f0342c91d0746a08135afb818e6fe8c3412582e273600248e78f07bbdb74a44c8378cbb825eebb8a1085c000056cbc0080aa1962d618e0a00d6d50d7f8c00e1162a508460c1960e00437d513a90004084 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x7481f9dc411ee3427c25be6c8f79b8d896ebe0659671c1674abafe566a74eefc5bf46fd93ffaafebaa3033db6d27dcf5b46c44fc7a0882ea19724cd5960dd0986e653f7da37cacaf9a3575acf205e6a78aa6497b253e24654badb4488f6428105e96dda79203e9d0fde5dcbf6365351e3990a59a8aedd9a2216bb4bd84388e14346e528c1d8971b1aae02f102ef1038b904ef36b70133880d4f4070803850840491e3e97eb18b9eb094528aef80e5b5dd30c44fa6fdb69591c7ea9830201a418022a077cc71cd7e3858fe8b9125885e63ad0c60547f3caf6e9f9e687a81100b05804e84001741240afad7d47884000885031281021941621e1a53ec780602008 := by decide
  have hx1 : (0x57f2e24d057121c64c3f9cec3a2a333caf88bdecbb4147f072a569cba324ac980c9b27f15e642b446b209d0acef50cf3d1a83d1432c801e44dc11a7ec1e00828602aefc556e222eaf4ef7fb1da1881ff2885c2678c63b562a587a6c50060d8047d6f095de283b0257bf705627e322b0a93cfdae6471ec4709832aa5861c6743436ec0480e1700e0ec0986b92f9fbf669922e941a541754380e021ac580100004591cc3379f6b0ec4d76f854671f0a89f0342c91d0746a08135afb818e6fe8c3412582e273600248e78f07bbdb74a44c8378cbb825eebb8a1085c000056cbc0080aa1962d618e0a00d6d50d7f8c00e1162a508460c1960e00437d513a90004084 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x1d19c9ab997583941e2022c4a4024a54326b681968213e0d8c68627c3260042406001991018809981d60044446c028ae5135e0e8c8a9127dfe12543e0925e2280c9800004411189582086000c3e0860089a911504009116822102018ac0824240c088b1f9e6c0c9a14582422a080f246bc180169e0a9311088380ac91000ca280a1a0a0422600c1f030080204081c440054679d121210858900625200001020c16827049c6e70618808820c0806112aaf46d818941a1489416143056a05c88041012116a32e190864b32c0c06585cd774b1cc1b09000188c140a0126310d0c2807127a5260961600445ac0028021218c27c0e8e1c0000660025075838e21000c := by decide
  have hx2 : (0x7481f9dc411ee3427c25be6c8f79b8d896ebe0659671c1674abafe566a74eefc5bf46fd93ffaafebaa3033db6d27dcf5b46c44fc7a0882ea19724cd5960dd0986e653f7da37cacaf9a3575acf205e6a78aa6497b253e24654badb4488f6428105e96dda79203e9d0fde5dcbf6365351e3990a59a8aedd9a2216bb4bd84388e14346e528c1d8971b1aae02f102ef1038b904ef36b70133880d4f4070803850840491e3e97eb18b9eb094528aef80e5b5dd30c44fa6fdb69591c7ea9830201a418022a077cc71cd7e3858fe8b9125885e63ad0c60547f3caf6e9f9e687a81100b05804e84001741240afad7d47884000885031281021941621e1a53ec780602008 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x3e6ad23add1a41102e3a00441151c1b00b0835904511b89ab477f5e1fb304640516f51b960168d37dc70aa95e512f8a834f1990080699173aaa102955ec83a9802d7d0b8b18f96d0ecd26a1debfde1582b8a9a4ce954806fcc3a3295230cd4302ff15fe5eeec556f924afdffbdd7ec5216477e152d5a2cc23161142cf5fe300808985c08de9973a06978c4a2978b31a207261ea0052564e04af038ed83940a4806808de9b294b1375ea28d28099fe16824230c6e293c814c3fc521cd44a3a02800603831c3fd63ebb64d53c4c0970c594640bc3789186adbf5afe7a1cfd7cc9055b7043f006c0e403d22b03a8461c0125da1449120021e41a0881a7e9e416080 := by decide
  have h01 : checkChunk [131, 651, 1024, 1544, 1917, 2539, 2725, 2859, 2947, 3587] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x57f2e24d057121c64c3f9cec3a2a333caf88bdecbb4147f072a569cba324ac980c9b27f15e642b446b209d0acef50cf3d1a83d1432c801e44dc11a7ec1e00828602aefc556e222eaf4ef7fb1da1881ff2885c2678c63b562a587a6c50060d8047d6f095de283b0257bf705627e322b0a93cfdae6471ec4709832aa5861c6743436ec0480e1700e0ec0986b92f9fbf669922e941a541754380e021ac580100004591cc3379f6b0ec4d76f854671f0a89f0342c91d0746a08135afb818e6fe8c3412582e273600248e78f07bbdb74a44c8378cbb825eebb8a1085c000056cbc0080aa1962d618e0a00d6d50d7f8c00e1162a508460c1960e00437d513a90004084 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_7_0, by rw [hx1]; exact chunk_7_1⟩
  have h23 : checkChunk [131, 651, 1024, 1544, 1917, 2539, 2725, 2859, 2947, 3587] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x7481f9dc411ee3427c25be6c8f79b8d896ebe0659671c1674abafe566a74eefc5bf46fd93ffaafebaa3033db6d27dcf5b46c44fc7a0882ea19724cd5960dd0986e653f7da37cacaf9a3575acf205e6a78aa6497b253e24654badb4488f6428105e96dda79203e9d0fde5dcbf6365351e3990a59a8aedd9a2216bb4bd84388e14346e528c1d8971b1aae02f102ef1038b904ef36b70133880d4f4070803850840491e3e97eb18b9eb094528aef80e5b5dd30c44fa6fdb69591c7ea9830201a418022a077cc71cd7e3858fe8b9125885e63ad0c60547f3caf6e9f9e687a81100b05804e84001741240afad7d47884000885031281021941621e1a53ec780602008 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_7_2, by rw [hx2]; exact chunk_7_3⟩
  change checkChunk [131, 651, 1024, 1544, 1917, 2539, 2725, 2859, 2947, 3587] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x57f2e24d057121c64c3f9cec3a2a333caf88bdecbb4147f072a569cba324ac980c9b27f15e642b446b209d0acef50cf3d1a83d1432c801e44dc11a7ec1e00828602aefc556e222eaf4ef7fb1da1881ff2885c2678c63b562a587a6c50060d8047d6f095de283b0257bf705627e322b0a93cfdae6471ec4709832aa5861c6743436ec0480e1700e0ec0986b92f9fbf669922e941a541754380e021ac580100004591cc3379f6b0ec4d76f854671f0a89f0342c91d0746a08135afb818e6fe8c3412582e273600248e78f07bbdb74a44c8378cbb825eebb8a1085c000056cbc0080aa1962d618e0a00d6d50d7f8c00e1162a508460c1960e00437d513a90004084 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_7_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (131, 0x616b857c10, [0, 4, 6, 50, 68, 51, 58, 54, 80], [0, 4, 6, 50, 68, 51, 58, 54, 80], [0, 4, 6, 50, 68, 51, 58, 54, 80]),
  (651, 0xbb7f927d14, [0, 4, 7, 15, 62, 13, 16, 65, 39, 74, 53], [0, 4, 7, 9, 15, 62, 13, 16, 65, 39, 74, 53], [0, 4, 7, 9, 16, 24, 41, 18, 39, 45, 53, 15, 40, 28]),
  (1024, 0x6876117002, [0, 4, 7, 9, 10, 47, 82, 57, 84], [0, 4, 7, 9, 10, 47, 82, 57, 84], [0, 4, 7, 63, 73, 10, 19, 25, 84, 57, 82]),
  (1544, 0xb262067106, [0, 4, 5, 51, 7, 10, 47, 57, 41, 33, 24, 14, 12], [0, 4, 5, 68, 14, 34, 7, 32, 33, 41, 24, 58], [0, 4, 5, 51, 7, 10, 47, 57, 12, 32, 58, 24, 79]),
  (1917, 0x1256717bee, [0, 1, 2, 31, 4, 9, 15, 62], [0, 1, 2, 31, 4, 9, 15, 62], [0, 1, 2, 31, 4, 9, 15, 62]),
  (2539, 0x44d2627d79, [0, 1, 2, 50, 4, 9, 19, 36, 53, 70], [0, 1, 2, 50, 4, 9, 19, 36, 53, 70], [0, 1, 2, 50, 4, 9, 19, 36, 53, 70]),
  (2725, 0x24ec037a55, [0, 1, 2, 64, 4, 5, 44, 79, 48, 52, 14, 41], [0, 1, 2, 79, 47, 31, 64, 30, 4, 8, 44, 58, 29], [0, 1, 2, 64, 4, 5, 44, 58, 48, 70, 79]),
  (2859, 0xbaf7147d4d, [0, 1, 7, 31, 47, 76, 9, 18, 67, 11, 25, 53], [0, 1, 7, 50, 9, 67, 11, 66, 25, 35, 53, 18], [0, 1, 7, 31, 47, 76, 9, 33, 35, 48, 24, 53]),
  (2947, 0x7934447c1d, [0, 4, 7, 9, 15, 20, 8, 18, 66, 80, 10, 41, 14, 25], [0, 4, 7, 59, 8, 18, 25, 21, 54, 80, 58, 33], [0, 4, 7, 9, 15, 20, 8, 18, 58, 80, 14, 59]),
  (3587, 0x2132137c07, [0, 1, 4, 61, 41, 6, 25, 31, 77, 32, 80], [0, 1, 4, 61, 41, 6, 25, 31, 77, 32, 80], [0, 1, 4, 61, 41, 6, 25, 31, 77, 32, 80]),
]
private theorem chunk_7_hits_killed :
    ([131, 651, 1024, 1544, 1917, 2539, 2725, 2859, 2947, 3587]).all (fun idx12 =>
      chunk_7_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0xa179827000 == e.2.1) &&
        checkWit100 (scaleQ40 1 e.2.1) e.2.2.1 &&
        checkWit100 (scaleQ40 214 e.2.1) e.2.2.2.1 &&
        checkWit100 (scaleQ40 215 e.2.1) e.2.2.2.2)) = true := by
  decide

private theorem chunk_7_kill (idx12 c_sc α : Nat)
    (h12 : idx12 < 4096) (hc : c_sc = 1 ∨ c_sc = 214 ∨ c_sc = 215) (hα : α < 256)
    (hm0 : M0_q40_100 (evalSliceQ ((7 <<< 12) ||| idx12)) ≥ 39) :
    ∃ k, k < 85 ∧ PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ ((7 <<< 12) ||| idx12))) α (mu85 k) = 0 := by
  have hfull : ((7 <<< 12) ||| idx12) >>> 12 = 7 ∧ ((7 <<< 12) ||| idx12) &&& 0xfff = idx12 := by
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : 12 ≤ 12 + i := by omega
      have hsub : 12 + i - 12 = i := by omega
      have hlt : idx12.testBit (12 + i) = false := by
        apply Nat.testBit_lt_two_pow
        have : 4096 ≤ 2 ^ (12 + i) := by
          calc (4096 : Nat) = 2 ^ 12 := rfl
            _ ≤ 2 ^ (12 + i) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hge, hsub, hlt]
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h12i : i < 12
      · have hf : ¬(12 ≤ i) := by omega
        have hff : (0xfff : Nat).testBit i = true := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        simp [hf, hff]
      · have hff : (0xfff : Nat).testBit i = false := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        have hlt : idx12.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have : 4096 ≤ 2 ^ i := by
            calc (4096 : Nat) = 2 ^ 12 := rfl
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hff, hlt]
  have hqeq : evalSliceQ ((7 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xa179827000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 7 = 7 from rfl, baseQ_eq_7]
  have hseq : evalSliceS ((7 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x57f2e24d057121c64c3f9cec3a2a333caf88bdecbb4147f072a569cba324ac980c9b27f15e642b446b209d0acef50cf3d1a83d1432c801e44dc11a7ec1e00828602aefc556e222eaf4ef7fb1da1881ff2885c2678c63b562a587a6c50060d8047d6f095de283b0257bf705627e322b0a93cfdae6471ec4709832aa5861c6743436ec0480e1700e0ec0986b92f9fbf669922e941a541754380e021ac580100004591cc3379f6b0ec4d76f854671f0a89f0342c91d0746a08135afb818e6fe8c3412582e273600248e78f07bbdb74a44c8378cbb825eebb8a1085c000056cbc0080aa1962d618e0a00d6d50d7f8c00e1162a508460c1960e00437d513a90004084 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 7 = 7 from rfl, baseS_eq_7]
  have hcc := checkChunk_spec [131, 651, 1024, 1544, 1917, 2539, 2725, 2859, 2947, 3587] S_INNER 0 0x57f2e24d057121c64c3f9cec3a2a333caf88bdecbb4147f072a569cba324ac980c9b27f15e642b446b209d0acef50cf3d1a83d1432c801e44dc11a7ec1e00828602aefc556e222eaf4ef7fb1da1881ff2885c2678c63b562a587a6c50060d8047d6f095de283b0257bf705627e322b0a93cfdae6471ec4709832aa5861c6743436ec0480e1700e0ec0986b92f9fbf669922e941a541754380e021ac580100004591cc3379f6b0ec4d76f854671f0a89f0342c91d0746a08135afb818e6fe8c3412582e273600248e78f07bbdb74a44c8378cbb825eebb8a1085c000056cbc0080aa1962d618e0a00d6d50d7f8c00e1162a508460c1960e00437d513a90004084 chunk_7 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((7 <<< 12) ||| idx12)) (evalSliceS ((7 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([131, 651, 1024, 1544, 1917, 2539, 2725, 2859, 2947, 3587] : List Nat) := by
      have hgo : ∀ (l : List Nat), l.contains idx12 = true → idx12 ∈ l := by
        intro l; induction l with
        | nil => intro h; simp at h
        | cons x xs ih =>
          intro h
          by_cases hxeq : idx12 = x
          · subst hxeq; exact List.Mem.head _
          · simp only [List.contains, List.elem_cons, beq_false_of_ne hxeq] at h
            exact List.Mem.tail _ (ih h)
      exact hgo _ hhit
    have hrow := List.all_eq_true.mp chunk_7_hits_killed idx12 hmem
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
    rcases hrow with ⟨⟨eidx, eq40, w1, w214, w215⟩, _, ⟨⟨⟨⟨_, hqe⟩, hw1⟩, hw214⟩, hw215⟩⟩
    rw [hqeq, hqe]
    rcases hc with rfl | rfl | rfl
    · exact checkWit100_sound _ w1 hw1 α hα
    · exact checkWit100_sound _ w214 hw214 α hα
    · exact checkWit100_sound _ w215 hw215 α hα

private theorem baseQ_eq_8 : evalListXor B_OUTER.reverse 8 0 = 0x1895508000 := by decide
private theorem baseS_eq_8 : evalListXor S_OUTER.reverse 8 0 = 0x42f86d6c801f6ac23927af2400ca44a93fa75045b349889853d475bb82460e8c12eea3d0fb96049b009036c56ba682300dbc4cd8b8299986b1a8aa5696e440e8115280021419a0411880485c202550808053407a63c08002a72ca1c5216808302e9e23fd25884100964d64d7b760a2c9964d93ea738c1cb40402091671c09e8800a4c81ad80280388a5a250b2dd7b2211328186051050e94064424e791000294178c7421cf034c18e0bf6e31becb162cc634406653249384041d30408486dc543715287aa0998e1a4a780d93c16bf5dc4a506335c9400a02100a01402782d8c82074c34b00960421baaad5d50e00e014085a04a7a01004008a8851000620c010 := by decide
private theorem chunk_8_0 : checkChunk [88, 174, 300, 339, 418, 445, 450, 463, 484, 485, 666, 769, 969, 994, 1028, 1050, 1333, 1353, 1898, 1959, 2217, 2324, 2343, 2554, 2556, 2665, 2834, 3098, 3165, 3514, 3552, 3769, 3956, 3994, 4072] S_INNER_10 0 0x42f86d6c801f6ac23927af2400ca44a93fa75045b349889853d475bb82460e8c12eea3d0fb96049b009036c56ba682300dbc4cd8b8299986b1a8aa5696e440e8115280021419a0411880485c202550808053407a63c08002a72ca1c5216808302e9e23fd25884100964d64d7b760a2c9964d93ea738c1cb40402091671c09e8800a4c81ad80280388a5a250b2dd7b2211328186051050e94064424e791000294178c7421cf034c18e0bf6e31becb162cc634406653249384041d30408486dc543715287aa0998e1a4a780d93c16bf5dc4a506335c9400a02100a01402782d8c82074c34b00960421baaad5d50e00e014085a04a7a01004008a8851000620c010 = true := by decide
private theorem chunk_8_1 : checkChunk [88, 174, 300, 339, 418, 445, 450, 463, 484, 485, 666, 769, 969, 994, 1028, 1050, 1333, 1353, 1898, 1959, 2217, 2324, 2343, 2554, 2556, 2665, 2834, 3098, 3165, 3514, 3552, 3769, 3956, 3994, 4072] S_INNER_10 1 0x813468a1c1bc8906b38110c9ee23dc1a24485b06029f165ad197e0c1302a63018759db0a47a264776d0af8be393a66d8d21912442488a1f027be4165e21aae87de06fc706ea9a3e6e6757ed39dd577f217f934dafaa240820bb27188d00f4105ff9a1bf5967fdbff9e2459769d27b85b99a4865d43be9d41408a987000620943c52c69e1b12822949c2ceb994ad80088440f5ab243352f498401b021111009c5812c75f968f44c4b758cbb74f5aac19311b08f215c37b9127a6b80ec224d864355f1737a4783a1279bab6ee13a47c6336c0190707abaa2f0c5c0066404414e82dc72f34018e1821282518a80221208e05ca6826a1860c60cba575b918018098 = true := by decide
private theorem chunk_8_2 : checkChunk [88, 174, 300, 339, 418, 445, 450, 463, 484, 485, 666, 769, 969, 994, 1028, 1050, 1333, 1353, 1898, 1959, 2217, 2324, 2343, 2554, 2556, 2665, 2834, 3098, 3165, 3514, 3552, 3769, 3956, 3994, 4072] S_INNER_10 2 0x618b76fdc470a846093d8da4b599cf4d06c40dcc9e790e0f6bcbe2264b164ce84581ebf89a088034c1809814c874523668783530f0e91a88e51bfcfdc10998581f1d50bae1872e04765a4241083837d82270cb66ca9d11054906b348ae6cf8240d67f707550818f5105fbd0aaa37bcdd3c12ec96be7f0166bd5b17f3943e64a802269e1624fbff87e0226189fadd47c311487f117501622cdcb2392a12950ad0078e8981bb70fb373e95c3d93735e5ee167acd813bb95a5c2dcc21db6079f4782767012151857d77b7079e97647934f2470c1eb2d0587855f1afe7c7d958187072d1bd26606c1c61c3d2a5ed0a40018a723ba8d740121c2128503efd1640a09c = true := by decide
private theorem chunk_8_3 : checkChunk [88, 174, 300, 339, 418, 445, 450, 463, 484, 485, 666, 769, 969, 994, 1028, 1050, 1333, 1353, 1898, 1959, 2217, 2324, 2343, 2554, 2556, 2665, 2834, 3098, 3165, 3514, 3552, 3769, 3956, 3994, 4072] S_INNER_10 3 0x2b605d1b58740a145b22338c2bb1b6259b27d8394d1977f29506e991da52e4544f1ad598c5e4a2e8b7c0015a4041766be8e5e8cc0a88091156c8b2bd09cc725873afbf7ff374147b00bd5df011c03027835c185106f7b50fce913595020404047c00754529e7a44a7ff09c4a7485659113c5371919c8f406ad51b762e5f8dab43ed09092e7ebfd9623ba8a3b43a775ea862092da00373e4c42b606cf928408d848103affe2fcf3eb6972665fc6a45fdbe15585157d5eb2490e77a99526dbf048252d3e6c5564c97f84c525eab6b6bd4d3b9c64801eb3d878edf9e6e1be9ed4507f62515961740061515d68900661c1107fabc45641841441697d1a440861e014 = true := by decide
theorem chunk_8 : checkChunk [88, 174, 300, 339, 418, 445, 450, 463, 484, 485, 666, 769, 969, 994, 1028, 1050, 1333, 1353, 1898, 1959, 2217, 2324, 2343, 2554, 2556, 2665, 2834, 3098, 3165, 3514, 3552, 3769, 3956, 3994, 4072] S_INNER 0 0x42f86d6c801f6ac23927af2400ca44a93fa75045b349889853d475bb82460e8c12eea3d0fb96049b009036c56ba682300dbc4cd8b8299986b1a8aa5696e440e8115280021419a0411880485c202550808053407a63c08002a72ca1c5216808302e9e23fd25884100964d64d7b760a2c9964d93ea738c1cb40402091671c09e8800a4c81ad80280388a5a250b2dd7b2211328186051050e94064424e791000294178c7421cf034c18e0bf6e31becb162cc634406653249384041d30408486dc543715287aa0998e1a4a780d93c16bf5dc4a506335c9400a02100a01402782d8c82074c34b00960421baaad5d50e00e014085a04a7a01004008a8851000620c010 = true := by
  have hx0 : (0x42f86d6c801f6ac23927af2400ca44a93fa75045b349889853d475bb82460e8c12eea3d0fb96049b009036c56ba682300dbc4cd8b8299986b1a8aa5696e440e8115280021419a0411880485c202550808053407a63c08002a72ca1c5216808302e9e23fd25884100964d64d7b760a2c9964d93ea738c1cb40402091671c09e8800a4c81ad80280388a5a250b2dd7b2211328186051050e94064424e791000294178c7421cf034c18e0bf6e31becb162cc634406653249384041d30408486dc543715287aa0998e1a4a780d93c16bf5dc4a506335c9400a02100a01402782d8c82074c34b00960421baaad5d50e00e014085a04a7a01004008a8851000620c010 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x618b76fdc470a846093d8da4b599cf4d06c40dcc9e790e0f6bcbe2264b164ce84581ebf89a088034c1809814c874523668783530f0e91a88e51bfcfdc10998581f1d50bae1872e04765a4241083837d82270cb66ca9d11054906b348ae6cf8240d67f707550818f5105fbd0aaa37bcdd3c12ec96be7f0166bd5b17f3943e64a802269e1624fbff87e0226189fadd47c311487f117501622cdcb2392a12950ad0078e8981bb70fb373e95c3d93735e5ee167acd813bb95a5c2dcc21db6079f4782767012151857d77b7079e97647934f2470c1eb2d0587855f1afe7c7d958187072d1bd26606c1c61c3d2a5ed0a40018a723ba8d740121c2128503efd1640a09c := by decide
  have hx1 : (0x42f86d6c801f6ac23927af2400ca44a93fa75045b349889853d475bb82460e8c12eea3d0fb96049b009036c56ba682300dbc4cd8b8299986b1a8aa5696e440e8115280021419a0411880485c202550808053407a63c08002a72ca1c5216808302e9e23fd25884100964d64d7b760a2c9964d93ea738c1cb40402091671c09e8800a4c81ad80280388a5a250b2dd7b2211328186051050e94064424e791000294178c7421cf034c18e0bf6e31becb162cc634406653249384041d30408486dc543715287aa0998e1a4a780d93c16bf5dc4a506335c9400a02100a01402782d8c82074c34b00960421baaad5d50e00e014085a04a7a01004008a8851000620c010 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x813468a1c1bc8906b38110c9ee23dc1a24485b06029f165ad197e0c1302a63018759db0a47a264776d0af8be393a66d8d21912442488a1f027be4165e21aae87de06fc706ea9a3e6e6757ed39dd577f217f934dafaa240820bb27188d00f4105ff9a1bf5967fdbff9e2459769d27b85b99a4865d43be9d41408a987000620943c52c69e1b12822949c2ceb994ad80088440f5ab243352f498401b021111009c5812c75f968f44c4b758cbb74f5aac19311b08f215c37b9127a6b80ec224d864355f1737a4783a1279bab6ee13a47c6336c0190707abaa2f0c5c0066404414e82dc72f34018e1821282518a80221208e05ca6826a1860c60cba575b918018098 := by decide
  have hx2 : (0x618b76fdc470a846093d8da4b599cf4d06c40dcc9e790e0f6bcbe2264b164ce84581ebf89a088034c1809814c874523668783530f0e91a88e51bfcfdc10998581f1d50bae1872e04765a4241083837d82270cb66ca9d11054906b348ae6cf8240d67f707550818f5105fbd0aaa37bcdd3c12ec96be7f0166bd5b17f3943e64a802269e1624fbff87e0226189fadd47c311487f117501622cdcb2392a12950ad0078e8981bb70fb373e95c3d93735e5ee167acd813bb95a5c2dcc21db6079f4782767012151857d77b7079e97647934f2470c1eb2d0587855f1afe7c7d958187072d1bd26606c1c61c3d2a5ed0a40018a723ba8d740121c2128503efd1640a09c ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x2b605d1b58740a145b22338c2bb1b6259b27d8394d1977f29506e991da52e4544f1ad598c5e4a2e8b7c0015a4041766be8e5e8cc0a88091156c8b2bd09cc725873afbf7ff374147b00bd5df011c03027835c185106f7b50fce913595020404047c00754529e7a44a7ff09c4a7485659113c5371919c8f406ad51b762e5f8dab43ed09092e7ebfd9623ba8a3b43a775ea862092da00373e4c42b606cf928408d848103affe2fcf3eb6972665fc6a45fdbe15585157d5eb2490e77a99526dbf048252d3e6c5564c97f84c525eab6b6bd4d3b9c64801eb3d878edf9e6e1be9ed4507f62515961740061515d68900661c1107fabc45641841441697d1a440861e014 := by decide
  have h01 : checkChunk [88, 174, 300, 339, 418, 445, 450, 463, 484, 485, 666, 769, 969, 994, 1028, 1050, 1333, 1353, 1898, 1959, 2217, 2324, 2343, 2554, 2556, 2665, 2834, 3098, 3165, 3514, 3552, 3769, 3956, 3994, 4072] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x42f86d6c801f6ac23927af2400ca44a93fa75045b349889853d475bb82460e8c12eea3d0fb96049b009036c56ba682300dbc4cd8b8299986b1a8aa5696e440e8115280021419a0411880485c202550808053407a63c08002a72ca1c5216808302e9e23fd25884100964d64d7b760a2c9964d93ea738c1cb40402091671c09e8800a4c81ad80280388a5a250b2dd7b2211328186051050e94064424e791000294178c7421cf034c18e0bf6e31becb162cc634406653249384041d30408486dc543715287aa0998e1a4a780d93c16bf5dc4a506335c9400a02100a01402782d8c82074c34b00960421baaad5d50e00e014085a04a7a01004008a8851000620c010 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_8_0, by rw [hx1]; exact chunk_8_1⟩
  have h23 : checkChunk [88, 174, 300, 339, 418, 445, 450, 463, 484, 485, 666, 769, 969, 994, 1028, 1050, 1333, 1353, 1898, 1959, 2217, 2324, 2343, 2554, 2556, 2665, 2834, 3098, 3165, 3514, 3552, 3769, 3956, 3994, 4072] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x618b76fdc470a846093d8da4b599cf4d06c40dcc9e790e0f6bcbe2264b164ce84581ebf89a088034c1809814c874523668783530f0e91a88e51bfcfdc10998581f1d50bae1872e04765a4241083837d82270cb66ca9d11054906b348ae6cf8240d67f707550818f5105fbd0aaa37bcdd3c12ec96be7f0166bd5b17f3943e64a802269e1624fbff87e0226189fadd47c311487f117501622cdcb2392a12950ad0078e8981bb70fb373e95c3d93735e5ee167acd813bb95a5c2dcc21db6079f4782767012151857d77b7079e97647934f2470c1eb2d0587855f1afe7c7d958187072d1bd26606c1c61c3d2a5ed0a40018a723ba8d740121c2128503efd1640a09c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_8_2, by rw [hx2]; exact chunk_8_3⟩
  change checkChunk [88, 174, 300, 339, 418, 445, 450, 463, 484, 485, 666, 769, 969, 994, 1028, 1050, 1333, 1353, 1898, 1959, 2217, 2324, 2343, 2554, 2556, 2665, 2834, 3098, 3165, 3514, 3552, 3769, 3956, 3994, 4072] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x42f86d6c801f6ac23927af2400ca44a93fa75045b349889853d475bb82460e8c12eea3d0fb96049b009036c56ba682300dbc4cd8b8299986b1a8aa5696e440e8115280021419a0411880485c202550808053407a63c08002a72ca1c5216808302e9e23fd25884100964d64d7b760a2c9964d93ea738c1cb40402091671c09e8800a4c81ad80280388a5a250b2dd7b2211328186051050e94064424e791000294178c7421cf034c18e0bf6e31becb162cc634406653249384041d30408486dc543715287aa0998e1a4a780d93c16bf5dc4a506335c9400a02100a01402782d8c82074c34b00960421baaad5d50e00e014085a04a7a01004008a8851000620c010 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_8_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (88, 0x2c33b481a0, [0, 8, 11, 29, 79, 62, 74, 47, 72], [0, 8, 11, 29, 79, 62, 74, 47, 72], [0, 8, 11, 29, 79, 62, 74, 47, 72]),
  (174, 0xa8e108750, [0, 3, 7, 32, 9, 14, 73, 59, 63], [0, 3, 7, 25, 9, 14, 59, 63, 73], [0, 3, 7, 25, 9, 14, 59, 63, 73]),
  (300, 0xd538318348, [0, 2, 4, 9, 73, 20, 67, 7, 14], [0, 2, 4, 9, 73, 20, 67, 7, 14], [0, 2, 4, 9, 73, 20, 67, 7, 14]),
  (339, 0xa3e2b48ca8, [0, 2, 4, 20, 5, 41, 18, 47, 74, 79, 72], [0, 2, 4, 63, 9, 62, 14, 20, 5, 41, 74, 51, 18, 47], [0, 2, 4, 20, 5, 41, 18, 79, 74, 72, 47]),
  (418, 0xdb8f28458, [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14]),
  (445, 0x9c90468bd8, [0, 2, 4, 59, 9, 15, 5, 41, 37, 66, 82, 36], [0, 2, 4, 59, 9, 7, 67, 5, 41, 37, 66, 49], [0, 2, 4, 59, 9, 15, 14, 67, 5, 41, 37, 17, 18, 36]),
  (450, 0xea4ac38438, [0, 2, 4, 9, 73, 5, 22, 39, 56], [0, 2, 4, 9, 73, 5, 22, 39, 56], [0, 2, 4, 9, 73, 5, 22, 39, 56]),
  (463, 0xf2d8078f38, [0, 3, 5, 9, 63, 6, 48, 14, 68, 64, 78], [0, 3, 5, 9, 63, 6, 48, 14, 68, 64, 78], [0, 3, 5, 9, 63, 6, 48, 14, 68, 64, 78]),
  (484, 0xf109508278, [0, 2, 3, 25, 34, 29, 27, 40], [0, 2, 3, 25, 34, 29, 27, 40], [0, 2, 3, 25, 34, 29, 27, 40]),
  (485, 0xa836a28a78, [0, 1, 11, 36, 37, 66, 82], [0, 1, 11, 36, 37, 66, 82], [0, 1, 11, 36, 37, 66, 82]),
  (666, 0x9ca9278594, [0, 3, 4, 18, 5, 9, 13, 34, 20, 54, 58, 80, 38], [0, 3, 4, 46, 26, 5, 23, 84, 68, 58, 80, 54], [0, 3, 4, 18, 5, 9, 23, 46, 54, 68, 58, 34]),
  (769, 0x3efa2880c, [0, 4, 5, 68, 14, 34, 7, 20, 31, 82, 48, 65], [0, 4, 5, 68, 14, 34, 7, 20, 31, 82, 48, 65], [0, 4, 5, 68, 14, 34, 7, 20, 31, 82, 48, 65]),
  (969, 0x27dec3893c, [0, 3, 7, 25, 34, 84, 13], [0, 3, 7, 25, 34, 84, 13], [0, 3, 7, 25, 34, 84, 13]),
  (994, 0x240f94847c, [0, 3, 5, 81, 12, 37, 53, 68, 51, 14, 76, 78, 19], [0, 3, 5, 81, 12, 20, 54, 14, 68, 78, 21], [0, 3, 5, 81, 12, 20, 54, 21, 78, 68, 14]),
  (1028, 0x4efd368202, [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71]),
  (1050, 0x86ea708582, [0, 3, 9, 10, 13, 34, 44, 70, 61, 48, 18, 58, 17], [0, 3, 9, 58, 13, 34, 44, 48, 79, 70], [0, 3, 9, 10, 13, 34, 44, 61, 48, 70, 58, 79]),
  (1333, 0x5cc7068aca, [0, 5, 6, 14, 78, 7, 36, 37, 66, 82], [0, 5, 6, 14, 78, 7, 36, 37, 66, 82], [0, 5, 6, 14, 78, 7, 36, 37, 66, 82]),
  (1353, 0x3d9d94892a, [0, 3, 6, 23, 74, 24, 7, 13, 9, 25, 84, 34], [0, 3, 6, 47, 7, 14, 25, 84, 13, 34], [0, 3, 6, 23, 74, 24, 7, 9, 61, 25, 13, 84]),
  (1898, 0xe458d4856e, [0, 2, 3, 5, 9, 73, 16, 31, 58, 81, 19], [0, 2, 3, 5, 9, 73, 16, 31, 58, 81, 19], [0, 2, 3, 5, 9, 73, 16, 31, 58, 81, 19]),
  (1959, 0x631b28e5e, [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80]),
  (2217, 0xd873338951, [0, 1, 5, 37, 7, 9, 14, 77, 52, 84, 38], [0, 1, 5, 37, 7, 17, 56, 73, 52, 84, 79, 77], [0, 1, 5, 38, 66, 43, 7, 9, 14, 77, 84, 24]),
  (2324, 0x5c76258289, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
  (2343, 0x4668248e49, [0, 1, 4, 18, 6, 54, 68, 58, 80], [0, 1, 4, 18, 6, 25, 58, 68, 54, 80], [0, 1, 4, 61, 41, 6, 25, 58, 54, 68, 80]),
  (2554, 0x6304d785f9, [0, 2, 4, 9, 12, 36, 19, 28, 80, 58, 54, 33], [0, 2, 4, 9, 20, 67, 12, 37, 39, 54, 58, 19], [0, 2, 4, 9, 20, 67, 12, 80, 58, 38, 28, 59]),
  (2556, 0xb2dcc783f9, [0, 2, 6, 36, 52, 55, 7], [0, 2, 6, 36, 52, 55, 7], [0, 2, 6, 36, 52, 55, 7]),
  (2665, 0x2656458965, [0, 1, 4, 18, 7, 10, 57, 82, 84], [0, 1, 4, 18, 7, 10, 84, 82, 57], [0, 1, 4, 61, 41, 7, 24, 82, 10, 84, 57]),
  (2834, 0x8970e1848d, [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78]),
  (3098, 0xdcf0b18583, [0, 2, 4, 5, 12, 19, 14, 68, 54, 58, 80], [0, 2, 4, 5, 12, 31, 37, 36, 80, 68, 54, 58], [0, 2, 4, 5, 19, 22, 56, 82, 54, 68, 58, 80]),
  (3165, 0x797ee18ba3, [0, 7, 9, 59, 26, 43, 10, 36, 37, 66, 82], [0, 7, 9, 59, 10, 38, 24, 79, 47, 82, 66, 37, 36], [0, 7, 9, 59, 26, 43, 10, 51, 82, 57, 36, 37]),
  (3514, 0x8762f685db, [0, 5, 9, 59, 12, 23, 44, 50, 14, 58, 20, 38, 45], [0, 5, 9, 59, 12, 23, 44, 50, 58, 79, 45, 20], [0, 5, 9, 59, 12, 23, 44, 50, 14, 79, 45, 58]),
  (3552, 0xfd7bf7807b, [0, 3, 9, 73, 16, 58, 14, 20, 29, 79, 47, 33], [0, 3, 9, 73, 14, 20, 29, 79, 25, 72, 47], [0, 3, 9, 73, 16, 58, 11, 14, 20, 43, 72, 47, 21]),
  (3769, 0xd2a7e189d7, [0, 2, 3, 25, 34, 84, 13], [0, 2, 3, 25, 34, 84, 13], [0, 2, 3, 25, 34, 84, 13]),
  (3956, 0x76555382ef, [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71]),
  (3994, 0x4927a1859f, [0, 2, 5, 41, 18, 24, 75, 7, 58], [0, 2, 5, 41, 18, 24, 75, 7, 58], [0, 2, 5, 41, 18, 24, 75, 7, 58]),
  (4072, 0x276fe0817f, [0, 3, 5, 6, 14, 78, 74, 47, 79, 72], [0, 3, 5, 6, 14, 78, 74, 47, 79, 72], [0, 3, 5, 6, 14, 78, 74, 47, 79, 72]),
]
private theorem chunk_8_hits_killed :
    ([88, 174, 300, 339, 418, 445, 450, 463, 484, 485, 666, 769, 969, 994, 1028, 1050, 1333, 1353, 1898, 1959, 2217, 2324, 2343, 2554, 2556, 2665, 2834, 3098, 3165, 3514, 3552, 3769, 3956, 3994, 4072]).all (fun idx12 =>
      chunk_8_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x1895508000 == e.2.1) &&
        checkWit100 (scaleQ40 1 e.2.1) e.2.2.1 &&
        checkWit100 (scaleQ40 214 e.2.1) e.2.2.2.1 &&
        checkWit100 (scaleQ40 215 e.2.1) e.2.2.2.2)) = true := by
  decide

private theorem chunk_8_kill (idx12 c_sc α : Nat)
    (h12 : idx12 < 4096) (hc : c_sc = 1 ∨ c_sc = 214 ∨ c_sc = 215) (hα : α < 256)
    (hm0 : M0_q40_100 (evalSliceQ ((8 <<< 12) ||| idx12)) ≥ 39) :
    ∃ k, k < 85 ∧ PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ ((8 <<< 12) ||| idx12))) α (mu85 k) = 0 := by
  have hfull : ((8 <<< 12) ||| idx12) >>> 12 = 8 ∧ ((8 <<< 12) ||| idx12) &&& 0xfff = idx12 := by
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : 12 ≤ 12 + i := by omega
      have hsub : 12 + i - 12 = i := by omega
      have hlt : idx12.testBit (12 + i) = false := by
        apply Nat.testBit_lt_two_pow
        have : 4096 ≤ 2 ^ (12 + i) := by
          calc (4096 : Nat) = 2 ^ 12 := rfl
            _ ≤ 2 ^ (12 + i) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hge, hsub, hlt]
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h12i : i < 12
      · have hf : ¬(12 ≤ i) := by omega
        have hff : (0xfff : Nat).testBit i = true := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        simp [hf, hff]
      · have hff : (0xfff : Nat).testBit i = false := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        have hlt : idx12.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have : 4096 ≤ 2 ^ i := by
            calc (4096 : Nat) = 2 ^ 12 := rfl
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hff, hlt]
  have hqeq : evalSliceQ ((8 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x1895508000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 8 = 8 from rfl, baseQ_eq_8]
  have hseq : evalSliceS ((8 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x42f86d6c801f6ac23927af2400ca44a93fa75045b349889853d475bb82460e8c12eea3d0fb96049b009036c56ba682300dbc4cd8b8299986b1a8aa5696e440e8115280021419a0411880485c202550808053407a63c08002a72ca1c5216808302e9e23fd25884100964d64d7b760a2c9964d93ea738c1cb40402091671c09e8800a4c81ad80280388a5a250b2dd7b2211328186051050e94064424e791000294178c7421cf034c18e0bf6e31becb162cc634406653249384041d30408486dc543715287aa0998e1a4a780d93c16bf5dc4a506335c9400a02100a01402782d8c82074c34b00960421baaad5d50e00e014085a04a7a01004008a8851000620c010 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 8 = 8 from rfl, baseS_eq_8]
  have hcc := checkChunk_spec [88, 174, 300, 339, 418, 445, 450, 463, 484, 485, 666, 769, 969, 994, 1028, 1050, 1333, 1353, 1898, 1959, 2217, 2324, 2343, 2554, 2556, 2665, 2834, 3098, 3165, 3514, 3552, 3769, 3956, 3994, 4072] S_INNER 0 0x42f86d6c801f6ac23927af2400ca44a93fa75045b349889853d475bb82460e8c12eea3d0fb96049b009036c56ba682300dbc4cd8b8299986b1a8aa5696e440e8115280021419a0411880485c202550808053407a63c08002a72ca1c5216808302e9e23fd25884100964d64d7b760a2c9964d93ea738c1cb40402091671c09e8800a4c81ad80280388a5a250b2dd7b2211328186051050e94064424e791000294178c7421cf034c18e0bf6e31becb162cc634406653249384041d30408486dc543715287aa0998e1a4a780d93c16bf5dc4a506335c9400a02100a01402782d8c82074c34b00960421baaad5d50e00e014085a04a7a01004008a8851000620c010 chunk_8 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((8 <<< 12) ||| idx12)) (evalSliceS ((8 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([88, 174, 300, 339, 418, 445, 450, 463, 484, 485, 666, 769, 969, 994, 1028, 1050, 1333, 1353, 1898, 1959, 2217, 2324, 2343, 2554, 2556, 2665, 2834, 3098, 3165, 3514, 3552, 3769, 3956, 3994, 4072] : List Nat) := by
      have hgo : ∀ (l : List Nat), l.contains idx12 = true → idx12 ∈ l := by
        intro l; induction l with
        | nil => intro h; simp at h
        | cons x xs ih =>
          intro h
          by_cases hxeq : idx12 = x
          · subst hxeq; exact List.Mem.head _
          · simp only [List.contains, List.elem_cons, beq_false_of_ne hxeq] at h
            exact List.Mem.tail _ (ih h)
      exact hgo _ hhit
    have hrow := List.all_eq_true.mp chunk_8_hits_killed idx12 hmem
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
    rcases hrow with ⟨⟨eidx, eq40, w1, w214, w215⟩, _, ⟨⟨⟨⟨_, hqe⟩, hw1⟩, hw214⟩, hw215⟩⟩
    rw [hqeq, hqe]
    rcases hc with rfl | rfl | rfl
    · exact checkWit100_sound _ w1 hw1 α hα
    · exact checkWit100_sound _ w214 hw214 α hα
    · exact checkWit100_sound _ w215 hw215 α hα

private theorem baseQ_eq_9 : evalListXor B_OUTER.reverse 9 0 = 0x85ef239000 := by decide
private theorem baseS_eq_9 : evalListXor S_OUTER.reverse 9 0 = 0x7a8eec392bef64ee48a05554bf404bfd8203ed639c125f6ad0d3ed408877ee947b906f752a1513f9291ffcaa9ce95ad51ffdf5ecd2881ce3ede2515cf10bb0f8737295b9548794ead332f5a826381084815f8e79e2d13305628793442b4c8830013fe6acc419786450eab324807eacd33588544b0ef37ba60813320e9416ceb835c9fd6b28ffef96d6274f3dc20c0dd2ff6ec8d234b278cc8822223a08010284616d3e3674fbfbf01ed86315bf61fe9282724a7100f933c0753c885800b0dc5447efeebedb163e3dd8ba56835ed825761098f23450783b03944605400213d0a05880e848e0ea0c61ec7255bd0040000c70222803401608008050592800600018 := by decide
private theorem chunk_9_0 : checkChunk [57, 89, 165, 241, 332, 524, 532, 628, 732, 762, 945, 1106, 1210, 1766, 2635, 2643, 2749, 2840, 3220, 3316, 3769, 3837, 3868, 4012] S_INNER_10 0 0x7a8eec392bef64ee48a05554bf404bfd8203ed639c125f6ad0d3ed408877ee947b906f752a1513f9291ffcaa9ce95ad51ffdf5ecd2881ce3ede2515cf10bb0f8737295b9548794ead332f5a826381084815f8e79e2d13305628793442b4c8830013fe6acc419786450eab324807eacd33588544b0ef37ba60813320e9416ceb835c9fd6b28ffef96d6274f3dc20c0dd2ff6ec8d234b278cc8822223a08010284616d3e3674fbfbf01ed86315bf61fe9282724a7100f933c0753c885800b0dc5447efeebedb163e3dd8ba56835ed825761098f23450783b03944605400213d0a05880e848e0ea0c61ec7255bd0040000c70222803401608008050592800600018 = true := by decide
private theorem chunk_9_1 : checkChunk [57, 89, 165, 241, 332, 524, 532, 628, 732, 762, 945, 1106, 1210, 1766, 2635, 2643, 2749, 2840, 3220, 3316, 3769, 3837, 3868, 4012] S_INNER_10 1 0x3065c7dfb7ebc6bc1abfeb7c216832951fe038964f7226972e1ee6f719334628710b511575f931255f5f65e414dc7e889f60281028e90f7a5e311f1c39ce5af81fc07a7c4674ae95a5d5ea193fc0177b20735d4e2ebb970fe510159987247410705864eeb8f6c4db3f4592645ecc759f1a5f8fc4a9448ec61819929fe5d070a4093ff3efebefed8715bfa48f7b763ffb68062519418424ac16261ddf8810008c2ef38d482d77f32c493fc6934ef044a7755d02e5461edbd5568700164612d86445a5d1f3dff78a35eb78edfe8c17acc96c0888069e939b2e8810046665d51c8055330437e1f210617efd98c00c61c0967db2448241800060c17d7d911e414090 = true := by decide
private theorem chunk_9_2 : checkChunk [57, 89, 165, 241, 332, 524, 532, 628, 732, 762, 945, 1106, 1210, 1766, 2635, 2643, 2749, 2840, 3220, 3316, 3769, 3837, 3868, 4012] S_INNER_10 2 0x59fdf7a86f80a66a78ba77d40a13c019bb60b0eab122d9fde8cc7add4127acf02cff275d4b8b9756e80f527b3f3b8ad37a398c049a489fedb95107f7a6e668487d3d4501a1191aafbde8ffb50e2577dc237c05654b8ca2028cad81c9a448782422c63256b4992191d6f86af99d29b2c79fd72b37c3006674b14a2ceb71e83498374bab67d4069029bc5f0bbf1506f830fd0eafa310b6147452d43ff78b940ac0716fc39600884cdfc0f2cefd369f0d50523cc7966864fa185ced99c3e44ff478579dc7e52a0acd5025c5c587fbcae4581dc48fb34960495475e3e3c7fcc910180a25962580101421950a25850400e1920a438473a0141021228836d510006094 = true := by decide
private theorem chunk_9_3 : checkChunk [57, 89, 165, 241, 332, 524, 532, 628, 732, 762, 945, 1106, 1210, 1766, 2635, 2643, 2749, 2840, 3220, 3316, 3769, 3837, 3868, 4012] S_INNER_10 3 0x1316dc4ef38404382aa5c9fc943bb9712683651f6242a0001601716ad063044c2664193d1467b58a9e4fcb35b70eae8efaa451f860298c740a8249b76e238248118faac4b3ea20d0cb0fe00417dd70238250d65287e606080b3a07140820840453a1b014c8769d2eb9574bb9439b6b8bb000f0b864b79314a1408c7a002e8a840bbda5e3171692387fc7e00dac7cca196a66426865804814ccd000120b8508c83ef170e85904440397156b7bc70eb765a5138f022e83120d7f56118da2edf04855d7f8a82eeb795816077efa29056de76154f581878be97969b5e2e19b0fdc3807967a5a810808210785e8f80821210807d3e8f2a182184163a5126c0e21201c = true := by decide
theorem chunk_9 : checkChunk [57, 89, 165, 241, 332, 524, 532, 628, 732, 762, 945, 1106, 1210, 1766, 2635, 2643, 2749, 2840, 3220, 3316, 3769, 3837, 3868, 4012] S_INNER 0 0x7a8eec392bef64ee48a05554bf404bfd8203ed639c125f6ad0d3ed408877ee947b906f752a1513f9291ffcaa9ce95ad51ffdf5ecd2881ce3ede2515cf10bb0f8737295b9548794ead332f5a826381084815f8e79e2d13305628793442b4c8830013fe6acc419786450eab324807eacd33588544b0ef37ba60813320e9416ceb835c9fd6b28ffef96d6274f3dc20c0dd2ff6ec8d234b278cc8822223a08010284616d3e3674fbfbf01ed86315bf61fe9282724a7100f933c0753c885800b0dc5447efeebedb163e3dd8ba56835ed825761098f23450783b03944605400213d0a05880e848e0ea0c61ec7255bd0040000c70222803401608008050592800600018 = true := by
  have hx0 : (0x7a8eec392bef64ee48a05554bf404bfd8203ed639c125f6ad0d3ed408877ee947b906f752a1513f9291ffcaa9ce95ad51ffdf5ecd2881ce3ede2515cf10bb0f8737295b9548794ead332f5a826381084815f8e79e2d13305628793442b4c8830013fe6acc419786450eab324807eacd33588544b0ef37ba60813320e9416ceb835c9fd6b28ffef96d6274f3dc20c0dd2ff6ec8d234b278cc8822223a08010284616d3e3674fbfbf01ed86315bf61fe9282724a7100f933c0753c885800b0dc5447efeebedb163e3dd8ba56835ed825761098f23450783b03944605400213d0a05880e848e0ea0c61ec7255bd0040000c70222803401608008050592800600018 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x59fdf7a86f80a66a78ba77d40a13c019bb60b0eab122d9fde8cc7add4127acf02cff275d4b8b9756e80f527b3f3b8ad37a398c049a489fedb95107f7a6e668487d3d4501a1191aafbde8ffb50e2577dc237c05654b8ca2028cad81c9a448782422c63256b4992191d6f86af99d29b2c79fd72b37c3006674b14a2ceb71e83498374bab67d4069029bc5f0bbf1506f830fd0eafa310b6147452d43ff78b940ac0716fc39600884cdfc0f2cefd369f0d50523cc7966864fa185ced99c3e44ff478579dc7e52a0acd5025c5c587fbcae4581dc48fb34960495475e3e3c7fcc910180a25962580101421950a25850400e1920a438473a0141021228836d510006094 := by decide
  have hx1 : (0x7a8eec392bef64ee48a05554bf404bfd8203ed639c125f6ad0d3ed408877ee947b906f752a1513f9291ffcaa9ce95ad51ffdf5ecd2881ce3ede2515cf10bb0f8737295b9548794ead332f5a826381084815f8e79e2d13305628793442b4c8830013fe6acc419786450eab324807eacd33588544b0ef37ba60813320e9416ceb835c9fd6b28ffef96d6274f3dc20c0dd2ff6ec8d234b278cc8822223a08010284616d3e3674fbfbf01ed86315bf61fe9282724a7100f933c0753c885800b0dc5447efeebedb163e3dd8ba56835ed825761098f23450783b03944605400213d0a05880e848e0ea0c61ec7255bd0040000c70222803401608008050592800600018 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x3065c7dfb7ebc6bc1abfeb7c216832951fe038964f7226972e1ee6f719334628710b511575f931255f5f65e414dc7e889f60281028e90f7a5e311f1c39ce5af81fc07a7c4674ae95a5d5ea193fc0177b20735d4e2ebb970fe510159987247410705864eeb8f6c4db3f4592645ecc759f1a5f8fc4a9448ec61819929fe5d070a4093ff3efebefed8715bfa48f7b763ffb68062519418424ac16261ddf8810008c2ef38d482d77f32c493fc6934ef044a7755d02e5461edbd5568700164612d86445a5d1f3dff78a35eb78edfe8c17acc96c0888069e939b2e8810046665d51c8055330437e1f210617efd98c00c61c0967db2448241800060c17d7d911e414090 := by decide
  have hx2 : (0x59fdf7a86f80a66a78ba77d40a13c019bb60b0eab122d9fde8cc7add4127acf02cff275d4b8b9756e80f527b3f3b8ad37a398c049a489fedb95107f7a6e668487d3d4501a1191aafbde8ffb50e2577dc237c05654b8ca2028cad81c9a448782422c63256b4992191d6f86af99d29b2c79fd72b37c3006674b14a2ceb71e83498374bab67d4069029bc5f0bbf1506f830fd0eafa310b6147452d43ff78b940ac0716fc39600884cdfc0f2cefd369f0d50523cc7966864fa185ced99c3e44ff478579dc7e52a0acd5025c5c587fbcae4581dc48fb34960495475e3e3c7fcc910180a25962580101421950a25850400e1920a438473a0141021228836d510006094 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x1316dc4ef38404382aa5c9fc943bb9712683651f6242a0001601716ad063044c2664193d1467b58a9e4fcb35b70eae8efaa451f860298c740a8249b76e238248118faac4b3ea20d0cb0fe00417dd70238250d65287e606080b3a07140820840453a1b014c8769d2eb9574bb9439b6b8bb000f0b864b79314a1408c7a002e8a840bbda5e3171692387fc7e00dac7cca196a66426865804814ccd000120b8508c83ef170e85904440397156b7bc70eb765a5138f022e83120d7f56118da2edf04855d7f8a82eeb795816077efa29056de76154f581878be97969b5e2e19b0fdc3807967a5a810808210785e8f80821210807d3e8f2a182184163a5126c0e21201c := by decide
  have h01 : checkChunk [57, 89, 165, 241, 332, 524, 532, 628, 732, 762, 945, 1106, 1210, 1766, 2635, 2643, 2749, 2840, 3220, 3316, 3769, 3837, 3868, 4012] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x7a8eec392bef64ee48a05554bf404bfd8203ed639c125f6ad0d3ed408877ee947b906f752a1513f9291ffcaa9ce95ad51ffdf5ecd2881ce3ede2515cf10bb0f8737295b9548794ead332f5a826381084815f8e79e2d13305628793442b4c8830013fe6acc419786450eab324807eacd33588544b0ef37ba60813320e9416ceb835c9fd6b28ffef96d6274f3dc20c0dd2ff6ec8d234b278cc8822223a08010284616d3e3674fbfbf01ed86315bf61fe9282724a7100f933c0753c885800b0dc5447efeebedb163e3dd8ba56835ed825761098f23450783b03944605400213d0a05880e848e0ea0c61ec7255bd0040000c70222803401608008050592800600018 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_9_0, by rw [hx1]; exact chunk_9_1⟩
  have h23 : checkChunk [57, 89, 165, 241, 332, 524, 532, 628, 732, 762, 945, 1106, 1210, 1766, 2635, 2643, 2749, 2840, 3220, 3316, 3769, 3837, 3868, 4012] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x59fdf7a86f80a66a78ba77d40a13c019bb60b0eab122d9fde8cc7add4127acf02cff275d4b8b9756e80f527b3f3b8ad37a398c049a489fedb95107f7a6e668487d3d4501a1191aafbde8ffb50e2577dc237c05654b8ca2028cad81c9a448782422c63256b4992191d6f86af99d29b2c79fd72b37c3006674b14a2ceb71e83498374bab67d4069029bc5f0bbf1506f830fd0eafa310b6147452d43ff78b940ac0716fc39600884cdfc0f2cefd369f0d50523cc7966864fa185ced99c3e44ff478579dc7e52a0acd5025c5c587fbcae4581dc48fb34960495475e3e3c7fcc910180a25962580101421950a25850400e1920a438473a0141021228836d510006094 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_9_2, by rw [hx2]; exact chunk_9_3⟩
  change checkChunk [57, 89, 165, 241, 332, 524, 532, 628, 732, 762, 945, 1106, 1210, 1766, 2635, 2643, 2749, 2840, 3220, 3316, 3769, 3837, 3868, 4012] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x7a8eec392bef64ee48a05554bf404bfd8203ed639c125f6ad0d3ed408877ee947b906f752a1513f9291ffcaa9ce95ad51ffdf5ecd2881ce3ede2515cf10bb0f8737295b9548794ead332f5a826381084815f8e79e2d13305628793442b4c8830013fe6acc419786450eab324807eacd33588544b0ef37ba60813320e9416ceb835c9fd6b28ffef96d6274f3dc20c0dd2ff6ec8d234b278cc8822223a08010284616d3e3674fbfbf01ed86315bf61fe9282724a7100f933c0753c885800b0dc5447efeebedb163e3dd8ba56835ed825761098f23450783b03944605400213d0a05880e848e0ea0c61ec7255bd0040000c70222803401608008050592800600018 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_9_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (57, 0xf840499c0, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (89, 0xe8763599a0, [0, 2, 4, 9, 73, 5, 25, 39, 18, 41, 48], [0, 2, 4, 9, 73, 5, 25, 39, 18, 41, 48], [0, 2, 4, 9, 73, 5, 25, 39, 18, 41, 48]),
  (165, 0x5ebeb79a50, [0, 5, 12, 33, 14, 43, 36, 82, 22, 29, 21, 31, 46, 54], [0, 5, 12, 61, 18, 14, 15, 51, 22, 70, 21, 67], [0, 5, 12, 33, 14, 31, 46, 23, 51, 48, 21, 22, 32]),
  (241, 0x2bb56598f0, [0, 3, 7, 25, 34, 45, 51, 17, 68], [0, 3, 7, 25, 34, 45, 51, 17, 68], [0, 3, 7, 25, 34, 45, 51, 17, 68]),
  (332, 0xafb0739328, [0, 1, 4, 8, 30, 5, 17, 20, 68, 34, 51], [0, 1, 4, 8, 30, 5, 17, 20, 68, 34, 51], [0, 1, 4, 8, 30, 5, 17, 20, 68, 34, 51]),
  (524, 0xc09cc19304, [0, 11, 12, 18, 41, 24, 58, 14, 46, 28, 17, 34, 26], [0, 11, 12, 18, 41, 57, 14, 49, 37, 17, 51, 68, 34], [0, 11, 12, 18, 41, 57, 75, 24, 14, 36, 70, 68, 34, 46]),
  (532, 0xd953979284, [0, 2, 4, 9, 73, 5, 25, 39, 18, 41, 48], [0, 2, 4, 9, 73, 5, 25, 39, 18, 41, 48], [0, 2, 4, 9, 73, 5, 25, 39, 18, 41, 48]),
  (628, 0x3ea1a692e4, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (732, 0xfd62f693b4, [0, 2, 3, 17, 34, 68, 51], [0, 2, 3, 17, 34, 68, 51], [0, 2, 3, 17, 34, 68, 51]),
  (762, 0xe6216595f4, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
  (945, 0x4499d798dc, [0, 3, 6, 23, 74, 79, 11, 18, 33, 17, 21, 26, 45, 51], [0, 3, 6, 15, 11, 18, 33, 76, 68, 51, 17, 34], [0, 3, 6, 15, 11, 26, 68, 51, 17, 34]),
  (1106, 0xe8337294a2, [0, 2, 3, 5, 9, 59, 73, 63], [0, 2, 3, 5, 9, 59, 73, 63], [0, 2, 3, 5, 9, 59, 73, 63]),
  (1210, 0x6999095d2, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
  (1766, 0xa986559676, [0, 9, 14, 20, 43, 60, 22, 47, 29, 48, 33, 55], [0, 9, 14, 20, 22, 30, 74, 29, 55, 64, 43], [0, 9, 14, 20, 43, 60, 22, 47, 30, 64, 55, 29]),
  (2635, 0x3f08509d25, [0, 3, 13, 34, 32, 45, 14, 18, 49, 70, 57, 19], [0, 3, 13, 34, 32, 45, 14, 64, 57, 59, 70], [0, 3, 13, 34, 14, 22, 66, 64, 70, 57, 18]),
  (2643, 0x26c7069ca5, [0, 2, 4, 20, 8, 79, 12, 33, 48, 31, 65, 14], [0, 2, 4, 20, 8, 79, 33, 65, 48, 14, 12, 31], [0, 2, 4, 63, 8, 34, 40, 31, 47, 14, 64, 65]),
  (2749, 0x19b5f49bd5, [0, 2, 4, 59, 8, 25, 40, 34, 78, 12, 19, 36], [0, 2, 4, 59, 8, 25, 19, 12, 72, 14], [0, 2, 4, 59, 8, 25, 72, 12, 19, 14]),
  (2840, 0x847fb4918d, [0, 3, 13, 34, 27, 29, 14, 15, 21, 24, 54, 40], [0, 3, 13, 34, 14, 36, 28, 16, 78, 15, 24, 59], [0, 3, 13, 34, 27, 29, 14, 78, 15, 24, 74]),
  (3220, 0x990a019293, [0, 1, 4, 8, 30, 5, 17, 57, 10, 51, 34, 68], [0, 1, 4, 8, 30, 5, 17, 57, 10, 51, 34, 68], [0, 1, 4, 8, 30, 5, 17, 57, 10, 51, 34, 68]),
  (3316, 0x7ef83092f3, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (3769, 0x4fdd9299d7, [0, 1, 4, 61, 41, 5, 42, 80, 68, 54, 58], [0, 1, 4, 61, 41, 5, 42, 80, 68, 54, 58], [0, 1, 4, 61, 41, 5, 42, 80, 68, 54, 58]),
  (3837, 0xfdd3d59bf7, [0, 3, 5, 9, 59, 16, 12, 14, 25, 72], [0, 3, 5, 9, 59, 16, 12, 14, 25, 72], [0, 3, 5, 9, 59, 16, 12, 14, 25, 72]),
  (3868, 0xd217d2938f, [0, 8, 9, 73, 10, 83, 16, 79, 51, 23, 17, 34], [0, 8, 9, 73, 10, 83, 16, 17, 34, 51, 68], [0, 8, 9, 73, 10, 83, 79, 34, 51, 17, 68]),
  (4012, 0x81bd4935f, [0, 3, 4, 61, 33, 5, 38, 66, 82, 68, 17, 34], [0, 3, 4, 61, 33, 5, 38, 66, 82, 68, 17, 34], [0, 3, 4, 61, 33, 5, 38, 66, 82, 68, 17, 34]),
]
private theorem chunk_9_hits_killed :
    ([57, 89, 165, 241, 332, 524, 532, 628, 732, 762, 945, 1106, 1210, 1766, 2635, 2643, 2749, 2840, 3220, 3316, 3769, 3837, 3868, 4012]).all (fun idx12 =>
      chunk_9_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x85ef239000 == e.2.1) &&
        checkWit100 (scaleQ40 1 e.2.1) e.2.2.1 &&
        checkWit100 (scaleQ40 214 e.2.1) e.2.2.2.1 &&
        checkWit100 (scaleQ40 215 e.2.1) e.2.2.2.2)) = true := by
  decide

private theorem chunk_9_kill (idx12 c_sc α : Nat)
    (h12 : idx12 < 4096) (hc : c_sc = 1 ∨ c_sc = 214 ∨ c_sc = 215) (hα : α < 256)
    (hm0 : M0_q40_100 (evalSliceQ ((9 <<< 12) ||| idx12)) ≥ 39) :
    ∃ k, k < 85 ∧ PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ ((9 <<< 12) ||| idx12))) α (mu85 k) = 0 := by
  have hfull : ((9 <<< 12) ||| idx12) >>> 12 = 9 ∧ ((9 <<< 12) ||| idx12) &&& 0xfff = idx12 := by
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : 12 ≤ 12 + i := by omega
      have hsub : 12 + i - 12 = i := by omega
      have hlt : idx12.testBit (12 + i) = false := by
        apply Nat.testBit_lt_two_pow
        have : 4096 ≤ 2 ^ (12 + i) := by
          calc (4096 : Nat) = 2 ^ 12 := rfl
            _ ≤ 2 ^ (12 + i) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hge, hsub, hlt]
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h12i : i < 12
      · have hf : ¬(12 ≤ i) := by omega
        have hff : (0xfff : Nat).testBit i = true := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        simp [hf, hff]
      · have hff : (0xfff : Nat).testBit i = false := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        have hlt : idx12.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have : 4096 ≤ 2 ^ i := by
            calc (4096 : Nat) = 2 ^ 12 := rfl
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hff, hlt]
  have hqeq : evalSliceQ ((9 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x85ef239000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 9 = 9 from rfl, baseQ_eq_9]
  have hseq : evalSliceS ((9 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x7a8eec392bef64ee48a05554bf404bfd8203ed639c125f6ad0d3ed408877ee947b906f752a1513f9291ffcaa9ce95ad51ffdf5ecd2881ce3ede2515cf10bb0f8737295b9548794ead332f5a826381084815f8e79e2d13305628793442b4c8830013fe6acc419786450eab324807eacd33588544b0ef37ba60813320e9416ceb835c9fd6b28ffef96d6274f3dc20c0dd2ff6ec8d234b278cc8822223a08010284616d3e3674fbfbf01ed86315bf61fe9282724a7100f933c0753c885800b0dc5447efeebedb163e3dd8ba56835ed825761098f23450783b03944605400213d0a05880e848e0ea0c61ec7255bd0040000c70222803401608008050592800600018 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 9 = 9 from rfl, baseS_eq_9]
  have hcc := checkChunk_spec [57, 89, 165, 241, 332, 524, 532, 628, 732, 762, 945, 1106, 1210, 1766, 2635, 2643, 2749, 2840, 3220, 3316, 3769, 3837, 3868, 4012] S_INNER 0 0x7a8eec392bef64ee48a05554bf404bfd8203ed639c125f6ad0d3ed408877ee947b906f752a1513f9291ffcaa9ce95ad51ffdf5ecd2881ce3ede2515cf10bb0f8737295b9548794ead332f5a826381084815f8e79e2d13305628793442b4c8830013fe6acc419786450eab324807eacd33588544b0ef37ba60813320e9416ceb835c9fd6b28ffef96d6274f3dc20c0dd2ff6ec8d234b278cc8822223a08010284616d3e3674fbfbf01ed86315bf61fe9282724a7100f933c0753c885800b0dc5447efeebedb163e3dd8ba56835ed825761098f23450783b03944605400213d0a05880e848e0ea0c61ec7255bd0040000c70222803401608008050592800600018 chunk_9 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((9 <<< 12) ||| idx12)) (evalSliceS ((9 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([57, 89, 165, 241, 332, 524, 532, 628, 732, 762, 945, 1106, 1210, 1766, 2635, 2643, 2749, 2840, 3220, 3316, 3769, 3837, 3868, 4012] : List Nat) := by
      have hgo : ∀ (l : List Nat), l.contains idx12 = true → idx12 ∈ l := by
        intro l; induction l with
        | nil => intro h; simp at h
        | cons x xs ih =>
          intro h
          by_cases hxeq : idx12 = x
          · subst hxeq; exact List.Mem.head _
          · simp only [List.contains, List.elem_cons, beq_false_of_ne hxeq] at h
            exact List.Mem.tail _ (ih h)
      exact hgo _ hhit
    have hrow := List.all_eq_true.mp chunk_9_hits_killed idx12 hmem
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
    rcases hrow with ⟨⟨eidx, eq40, w1, w214, w215⟩, _, ⟨⟨⟨⟨_, hqe⟩, hw1⟩, hw214⟩, hw215⟩⟩
    rw [hqeq, hqe]
    rcases hc with rfl | rfl | rfl
    · exact checkWit100_sound _ w1 hw1 α hα
    · exact checkWit100_sound _ w214 hw214 α hα
    · exact checkWit100_sound _ w215 hw215 α hα

private theorem baseQ_eq_10 : evalListXor B_OUTER.reverse 10 0 = 0xecaac0a000 := by decide
private theorem baseS_eq_10 : evalListXor S_OUTER.reverse 10 0 = 0xd20547cb88100524822b21e9eeb6c41a00a5835143068f70c4af92e36626c80401d9c9a9fea8e9b7262875ff713a4468fa9289058e13218c672f05e8d3db2386b2acebe17f42d052e374f2c2fdd61da200b4b36cd69102d463a9e0c8d4c742006ca86ff3deebd3edce0db8da7eeed99999241f4aa725044181812815088ca241953f3e7cf996b98268003b486044852d3289b3931116a0810623f5a8111021c62e18b7e6415f5c10c4861a58f5b199872694e99042348d046b4b0564094a81c50caef834d7e59bdca3236eb4b1054230458791347d3918c181e07026352c46870876f3ca1fa0261400f7d968260208e70e96816a196062040a54d8398608088 := by decide
private theorem chunk_10_0 : checkChunk [290, 452, 480, 566, 1356, 1412, 1889, 1961, 2032, 2045, 2361, 2374, 2522, 3405, 3471, 3739, 3777, 3853, 3954, 4078] S_INNER_10 0 0xd20547cb88100524822b21e9eeb6c41a00a5835143068f70c4af92e36626c80401d9c9a9fea8e9b7262875ff713a4468fa9289058e13218c672f05e8d3db2386b2acebe17f42d052e374f2c2fdd61da200b4b36cd69102d463a9e0c8d4c742006ca86ff3deebd3edce0db8da7eeed99999241f4aa725044181812815088ca241953f3e7cf996b98268003b486044852d3289b3931116a0810623f5a8111021c62e18b7e6415f5c10c4861a58f5b199872694e99042348d046b4b0564094a81c50caef834d7e59bdca3236eb4b1054230458791347d3918c181e07026352c46870876f3ca1fa0261400f7d968260208e70e96816a196062040a54d8398608088 = true := by decide
private theorem chunk_10_1 : checkChunk [290, 452, 480, 566, 1356, 1412, 1889, 1961, 2032, 2045, 2361, 2374, 2522, 3405, 3471, 3739, 3777, 3853, 3954, 4078] S_INNER_10 1 0x47cb7f9a2485a2001a3d0c3600c315293de98dc0c750110af287f299a726c43c4a86a2fac006ac4704221e117f26801b0f34f56ca280218175a1be1e45f858380798217b0507177a58d0509d36256625812798010103b427c1ad18d12124880077ad04bd41010181b34ffacd795c34d5b6459a7b0dc5a5240812b210214e743825a5fd630c896989e518e8063f7e7a7b444076f2442736688e6600bf010000142d7f38003d99fd1d5bafc4237ecaa3ad8546060d42c4a0c5650f38180636ac2c5280d0ce499fedb5f9f08d9699dfdd9c78c80321893831a104480624049408487d348343a0e21e61d280b0eb8e41e0147d790497a0000e400188693a8641c000 = true := by decide
private theorem chunk_10_2 : checkChunk [290, 452, 480, 566, 1356, 1412, 1889, 1961, 2032, 2045, 2361, 2374, 2522, 3405, 3471, 3739, 3777, 3853, 3954, 4078] S_INNER_10 2 0x2e534fedfceec2d67838909e2bb8e7a5996905bc3900ee6034556eb3ff322ee41772d4b2fe740a34b372298e54c17440ea6d51781021b11692c1a6f5dad06a8865651e06e26aa34040ed453107c006828228c02a6434812aa8108c8102488434253352054d6ee4cb5af20250bab9f38d33cd3e8867814d96a1410c64b57630041bd1a5eb336014274cf84736510ebdb0d148fc48151506b0ca94229702840a5872e376de106642eed262cc4d06a5ea5aa227c37e6cbe81086f65a1cda46b803040b8c6d8bc62aad0374da5efee02950d090404945ecbe3dbf9bbe1859d8804d022221151c1001a2139770dae8620c1100a88c46641941e01e27d227e8800e004 = true := by decide
private theorem chunk_10_3 : checkChunk [290, 452, 480, 566, 1356, 1412, 1889, 1961, 2032, 2045, 2361, 2374, 2522, 3405, 3471, 3739, 3777, 3853, 3954, 4078] S_INNER_10 3 0x64b8640b60ea60842a272eb6b5909ecd048ad049ea60979dca9865046e7686581de9ead2a19828e8c532b0c0dcf4501d6af08c84ea40a28f2112e8b51215808809d7f1c3f099993f360a5a801e38017d2304131da85e25202f870a5cae2078145454d04731815874355d2310640b2ac11c1ae507c036b8f6b14bacf5c4b08e182727ab6ff07016368f60ac84e8748f994620118360235ad054901d72829508503d7dc5a049ea4a32858569cbf734506f55088bea2a59691d4cde2983e2c9840042f2f995b8831ed8048f1e923ccd1cb275947ea6902043f6e5ede0a3fa4ec8f02f91fd2ec0180621abf8c0d38a01018a0718a8e740021661a35006c79621a08c = true := by decide
theorem chunk_10 : checkChunk [290, 452, 480, 566, 1356, 1412, 1889, 1961, 2032, 2045, 2361, 2374, 2522, 3405, 3471, 3739, 3777, 3853, 3954, 4078] S_INNER 0 0xd20547cb88100524822b21e9eeb6c41a00a5835143068f70c4af92e36626c80401d9c9a9fea8e9b7262875ff713a4468fa9289058e13218c672f05e8d3db2386b2acebe17f42d052e374f2c2fdd61da200b4b36cd69102d463a9e0c8d4c742006ca86ff3deebd3edce0db8da7eeed99999241f4aa725044181812815088ca241953f3e7cf996b98268003b486044852d3289b3931116a0810623f5a8111021c62e18b7e6415f5c10c4861a58f5b199872694e99042348d046b4b0564094a81c50caef834d7e59bdca3236eb4b1054230458791347d3918c181e07026352c46870876f3ca1fa0261400f7d968260208e70e96816a196062040a54d8398608088 = true := by
  have hx0 : (0xd20547cb88100524822b21e9eeb6c41a00a5835143068f70c4af92e36626c80401d9c9a9fea8e9b7262875ff713a4468fa9289058e13218c672f05e8d3db2386b2acebe17f42d052e374f2c2fdd61da200b4b36cd69102d463a9e0c8d4c742006ca86ff3deebd3edce0db8da7eeed99999241f4aa725044181812815088ca241953f3e7cf996b98268003b486044852d3289b3931116a0810623f5a8111021c62e18b7e6415f5c10c4861a58f5b199872694e99042348d046b4b0564094a81c50caef834d7e59bdca3236eb4b1054230458791347d3918c181e07026352c46870876f3ca1fa0261400f7d968260208e70e96816a196062040a54d8398608088 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x2e534fedfceec2d67838909e2bb8e7a5996905bc3900ee6034556eb3ff322ee41772d4b2fe740a34b372298e54c17440ea6d51781021b11692c1a6f5dad06a8865651e06e26aa34040ed453107c006828228c02a6434812aa8108c8102488434253352054d6ee4cb5af20250bab9f38d33cd3e8867814d96a1410c64b57630041bd1a5eb336014274cf84736510ebdb0d148fc48151506b0ca94229702840a5872e376de106642eed262cc4d06a5ea5aa227c37e6cbe81086f65a1cda46b803040b8c6d8bc62aad0374da5efee02950d090404945ecbe3dbf9bbe1859d8804d022221151c1001a2139770dae8620c1100a88c46641941e01e27d227e8800e004 := by decide
  have hx1 : (0xd20547cb88100524822b21e9eeb6c41a00a5835143068f70c4af92e36626c80401d9c9a9fea8e9b7262875ff713a4468fa9289058e13218c672f05e8d3db2386b2acebe17f42d052e374f2c2fdd61da200b4b36cd69102d463a9e0c8d4c742006ca86ff3deebd3edce0db8da7eeed99999241f4aa725044181812815088ca241953f3e7cf996b98268003b486044852d3289b3931116a0810623f5a8111021c62e18b7e6415f5c10c4861a58f5b199872694e99042348d046b4b0564094a81c50caef834d7e59bdca3236eb4b1054230458791347d3918c181e07026352c46870876f3ca1fa0261400f7d968260208e70e96816a196062040a54d8398608088 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x47cb7f9a2485a2001a3d0c3600c315293de98dc0c750110af287f299a726c43c4a86a2fac006ac4704221e117f26801b0f34f56ca280218175a1be1e45f858380798217b0507177a58d0509d36256625812798010103b427c1ad18d12124880077ad04bd41010181b34ffacd795c34d5b6459a7b0dc5a5240812b210214e743825a5fd630c896989e518e8063f7e7a7b444076f2442736688e6600bf010000142d7f38003d99fd1d5bafc4237ecaa3ad8546060d42c4a0c5650f38180636ac2c5280d0ce499fedb5f9f08d9699dfdd9c78c80321893831a104480624049408487d348343a0e21e61d280b0eb8e41e0147d790497a0000e400188693a8641c000 := by decide
  have hx2 : (0x2e534fedfceec2d67838909e2bb8e7a5996905bc3900ee6034556eb3ff322ee41772d4b2fe740a34b372298e54c17440ea6d51781021b11692c1a6f5dad06a8865651e06e26aa34040ed453107c006828228c02a6434812aa8108c8102488434253352054d6ee4cb5af20250bab9f38d33cd3e8867814d96a1410c64b57630041bd1a5eb336014274cf84736510ebdb0d148fc48151506b0ca94229702840a5872e376de106642eed262cc4d06a5ea5aa227c37e6cbe81086f65a1cda46b803040b8c6d8bc62aad0374da5efee02950d090404945ecbe3dbf9bbe1859d8804d022221151c1001a2139770dae8620c1100a88c46641941e01e27d227e8800e004 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x64b8640b60ea60842a272eb6b5909ecd048ad049ea60979dca9865046e7686581de9ead2a19828e8c532b0c0dcf4501d6af08c84ea40a28f2112e8b51215808809d7f1c3f099993f360a5a801e38017d2304131da85e25202f870a5cae2078145454d04731815874355d2310640b2ac11c1ae507c036b8f6b14bacf5c4b08e182727ab6ff07016368f60ac84e8748f994620118360235ad054901d72829508503d7dc5a049ea4a32858569cbf734506f55088bea2a59691d4cde2983e2c9840042f2f995b8831ed8048f1e923ccd1cb275947ea6902043f6e5ede0a3fa4ec8f02f91fd2ec0180621abf8c0d38a01018a0718a8e740021661a35006c79621a08c := by decide
  have h01 : checkChunk [290, 452, 480, 566, 1356, 1412, 1889, 1961, 2032, 2045, 2361, 2374, 2522, 3405, 3471, 3739, 3777, 3853, 3954, 4078] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0xd20547cb88100524822b21e9eeb6c41a00a5835143068f70c4af92e36626c80401d9c9a9fea8e9b7262875ff713a4468fa9289058e13218c672f05e8d3db2386b2acebe17f42d052e374f2c2fdd61da200b4b36cd69102d463a9e0c8d4c742006ca86ff3deebd3edce0db8da7eeed99999241f4aa725044181812815088ca241953f3e7cf996b98268003b486044852d3289b3931116a0810623f5a8111021c62e18b7e6415f5c10c4861a58f5b199872694e99042348d046b4b0564094a81c50caef834d7e59bdca3236eb4b1054230458791347d3918c181e07026352c46870876f3ca1fa0261400f7d968260208e70e96816a196062040a54d8398608088 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_10_0, by rw [hx1]; exact chunk_10_1⟩
  have h23 : checkChunk [290, 452, 480, 566, 1356, 1412, 1889, 1961, 2032, 2045, 2361, 2374, 2522, 3405, 3471, 3739, 3777, 3853, 3954, 4078] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x2e534fedfceec2d67838909e2bb8e7a5996905bc3900ee6034556eb3ff322ee41772d4b2fe740a34b372298e54c17440ea6d51781021b11692c1a6f5dad06a8865651e06e26aa34040ed453107c006828228c02a6434812aa8108c8102488434253352054d6ee4cb5af20250bab9f38d33cd3e8867814d96a1410c64b57630041bd1a5eb336014274cf84736510ebdb0d148fc48151506b0ca94229702840a5872e376de106642eed262cc4d06a5ea5aa227c37e6cbe81086f65a1cda46b803040b8c6d8bc62aad0374da5efee02950d090404945ecbe3dbf9bbe1859d8804d022221151c1001a2139770dae8620c1100a88c46641941e01e27d227e8800e004 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_10_2, by rw [hx2]; exact chunk_10_3⟩
  change checkChunk [290, 452, 480, 566, 1356, 1412, 1889, 1961, 2032, 2045, 2361, 2374, 2522, 3405, 3471, 3739, 3777, 3853, 3954, 4078] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0xd20547cb88100524822b21e9eeb6c41a00a5835143068f70c4af92e36626c80401d9c9a9fea8e9b7262875ff713a4468fa9289058e13218c672f05e8d3db2386b2acebe17f42d052e374f2c2fdd61da200b4b36cd69102d463a9e0c8d4c742006ca86ff3deebd3edce0db8da7eeed99999241f4aa725044181812815088ca241953f3e7cf996b98268003b486044852d3289b3931116a0810623f5a8111021c62e18b7e6415f5c10c4861a58f5b199872694e99042348d046b4b0564094a81c50caef834d7e59bdca3236eb4b1054230458791347d3918c181e07026352c46870876f3ca1fa0261400f7d968260208e70e96816a196062040a54d8398608088 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_10_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (290, 0x2e1572a448, [0, 4, 7, 9, 16, 52, 55, 17, 68, 29, 64, 33, 13], [0, 4, 7, 15, 62, 13, 16, 17, 51, 55, 64, 29, 21], [0, 4, 7, 9, 15, 62, 13, 16, 17, 68, 29, 64, 33, 55]),
  (452, 0xcfad43a238, [0, 3, 5, 81, 7, 14, 20, 71, 42, 13, 19, 25, 72], [0, 3, 5, 81, 7, 25, 13, 71, 42, 14, 19, 72], [0, 3, 5, 81, 7, 25, 13, 42, 71, 19, 72, 14]),
  (480, 0x9a5135a078, [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14]),
  (566, 0x343212a6c4, [0, 2, 4, 15, 5, 41, 42, 71], [0, 2, 4, 15, 5, 41, 42, 71], [0, 2, 4, 15, 5, 41, 42, 71]),
  (1356, 0xffa03a32a, [0, 3, 5, 9, 73, 16, 31, 58, 81, 19], [0, 3, 5, 9, 73, 16, 31, 58, 81, 19], [0, 3, 5, 9, 73, 16, 31, 58, 81, 19]),
  (1412, 0x2bcb62a21a, [0, 4, 7, 20, 14, 8, 19, 72, 12, 25], [0, 4, 7, 20, 14, 8, 32, 48, 19, 12, 25, 72], [0, 4, 7, 20, 14, 8, 31, 12, 19, 72, 25]),
  (1889, 0xd92d90a86e, [0, 2, 3, 25, 84, 7, 5, 41, 14, 79, 70, 44], [0, 2, 3, 25, 84, 7, 5, 41, 79, 44, 58, 70], [0, 2, 3, 25, 84, 7, 5, 41, 79, 33, 44, 58, 14]),
  (1961, 0xfd1cf1a95e, [0, 2, 4, 9, 73, 20, 67, 7, 14], [0, 2, 4, 9, 73, 20, 67, 7, 14], [0, 2, 4, 9, 73, 20, 67, 7, 14]),
  (2032, 0x9085e7a0fe, [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71]),
  (2045, 0x881723abfe, [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78]),
  (2361, 0x7a40f2a9c9, [0, 2, 5, 41, 18, 9, 15, 70, 14, 49, 67, 20], [0, 2, 5, 41, 18, 9, 15, 14, 20, 67, 7], [0, 2, 5, 41, 18, 9, 15, 70, 20, 67, 7, 14]),
  (2374, 0xc9a77a629, [0, 2, 3, 29, 40, 5, 41, 42, 71], [0, 2, 3, 29, 40, 5, 41, 42, 71], [0, 2, 3, 29, 40, 5, 41, 42, 71]),
  (2522, 0x5da0c4a5b9, [0, 5, 6, 14, 78, 9, 20, 63, 30, 71, 48], [0, 5, 6, 14, 78, 9, 20, 63, 30, 71, 48], [0, 5, 6, 14, 78, 9, 20, 63, 30, 71, 48]),
  (3405, 0xcdf30ab2b, [0, 2, 4, 62, 23, 43, 5, 42, 64, 68, 78], [0, 2, 4, 62, 23, 43, 5, 42, 64, 68, 78], [0, 2, 4, 62, 23, 43, 5, 42, 64, 68, 78]),
  (3471, 0xb89b77af1b, [0, 1, 4, 8, 30, 10, 57, 17, 32, 59, 19, 14, 23], [0, 1, 4, 8, 30, 10, 57, 17, 32, 58, 12, 64, 18], [0, 1, 4, 8, 30, 10, 57, 17, 32, 59, 25, 73]),
  (3739, 0xa2bc17ad97, [0, 3, 4, 8, 39, 5, 22, 68, 14, 47, 79, 20, 77], [0, 3, 4, 8, 39, 5, 22, 7, 23, 75, 10, 77, 79, 51], [0, 3, 4, 8, 39, 5, 22, 7, 68, 14, 47, 54, 77, 20]),
  (3777, 0xd8a516a837, [0, 1, 4, 8, 30, 6, 48, 58, 44, 79, 70], [0, 1, 4, 8, 30, 6, 48, 67, 58, 44, 70, 79], [0, 1, 4, 8, 30, 6, 48, 58, 44, 79, 70]),
  (3853, 0x256856ab0f, [0, 5, 7, 33, 9, 14, 68, 64, 78], [0, 5, 7, 33, 9, 14, 68, 64, 78], [0, 5, 7, 41, 42, 75, 9, 14, 37, 64, 78]),
  (3954, 0x53b2d3a4ef, [0, 5, 7, 41, 9, 63, 67, 44, 46, 10, 17, 29, 21], [0, 5, 7, 42, 71, 13, 9, 23, 46, 51, 80, 29], [0, 5, 7, 41, 9, 63, 67, 44, 80, 29, 12, 46]),
  (4078, 0x28860a77f, [0, 2, 4, 63, 9, 15, 5, 48, 82, 19, 65, 14, 29], [0, 2, 4, 63, 9, 15, 5, 48, 31, 82, 14, 65], [0, 2, 4, 63, 9, 14, 67, 5, 19, 68, 48, 65, 58]),
]
private theorem chunk_10_hits_killed :
    ([290, 452, 480, 566, 1356, 1412, 1889, 1961, 2032, 2045, 2361, 2374, 2522, 3405, 3471, 3739, 3777, 3853, 3954, 4078]).all (fun idx12 =>
      chunk_10_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0xecaac0a000 == e.2.1) &&
        checkWit100 (scaleQ40 1 e.2.1) e.2.2.1 &&
        checkWit100 (scaleQ40 214 e.2.1) e.2.2.2.1 &&
        checkWit100 (scaleQ40 215 e.2.1) e.2.2.2.2)) = true := by
  decide

private theorem chunk_10_kill (idx12 c_sc α : Nat)
    (h12 : idx12 < 4096) (hc : c_sc = 1 ∨ c_sc = 214 ∨ c_sc = 215) (hα : α < 256)
    (hm0 : M0_q40_100 (evalSliceQ ((10 <<< 12) ||| idx12)) ≥ 39) :
    ∃ k, k < 85 ∧ PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ ((10 <<< 12) ||| idx12))) α (mu85 k) = 0 := by
  have hfull : ((10 <<< 12) ||| idx12) >>> 12 = 10 ∧ ((10 <<< 12) ||| idx12) &&& 0xfff = idx12 := by
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : 12 ≤ 12 + i := by omega
      have hsub : 12 + i - 12 = i := by omega
      have hlt : idx12.testBit (12 + i) = false := by
        apply Nat.testBit_lt_two_pow
        have : 4096 ≤ 2 ^ (12 + i) := by
          calc (4096 : Nat) = 2 ^ 12 := rfl
            _ ≤ 2 ^ (12 + i) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hge, hsub, hlt]
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h12i : i < 12
      · have hf : ¬(12 ≤ i) := by omega
        have hff : (0xfff : Nat).testBit i = true := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        simp [hf, hff]
      · have hff : (0xfff : Nat).testBit i = false := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        have hlt : idx12.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have : 4096 ≤ 2 ^ i := by
            calc (4096 : Nat) = 2 ^ 12 := rfl
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hff, hlt]
  have hqeq : evalSliceQ ((10 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xecaac0a000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 10 = 10 from rfl, baseQ_eq_10]
  have hseq : evalSliceS ((10 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0xd20547cb88100524822b21e9eeb6c41a00a5835143068f70c4af92e36626c80401d9c9a9fea8e9b7262875ff713a4468fa9289058e13218c672f05e8d3db2386b2acebe17f42d052e374f2c2fdd61da200b4b36cd69102d463a9e0c8d4c742006ca86ff3deebd3edce0db8da7eeed99999241f4aa725044181812815088ca241953f3e7cf996b98268003b486044852d3289b3931116a0810623f5a8111021c62e18b7e6415f5c10c4861a58f5b199872694e99042348d046b4b0564094a81c50caef834d7e59bdca3236eb4b1054230458791347d3918c181e07026352c46870876f3ca1fa0261400f7d968260208e70e96816a196062040a54d8398608088 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 10 = 10 from rfl, baseS_eq_10]
  have hcc := checkChunk_spec [290, 452, 480, 566, 1356, 1412, 1889, 1961, 2032, 2045, 2361, 2374, 2522, 3405, 3471, 3739, 3777, 3853, 3954, 4078] S_INNER 0 0xd20547cb88100524822b21e9eeb6c41a00a5835143068f70c4af92e36626c80401d9c9a9fea8e9b7262875ff713a4468fa9289058e13218c672f05e8d3db2386b2acebe17f42d052e374f2c2fdd61da200b4b36cd69102d463a9e0c8d4c742006ca86ff3deebd3edce0db8da7eeed99999241f4aa725044181812815088ca241953f3e7cf996b98268003b486044852d3289b3931116a0810623f5a8111021c62e18b7e6415f5c10c4861a58f5b199872694e99042348d046b4b0564094a81c50caef834d7e59bdca3236eb4b1054230458791347d3918c181e07026352c46870876f3ca1fa0261400f7d968260208e70e96816a196062040a54d8398608088 chunk_10 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((10 <<< 12) ||| idx12)) (evalSliceS ((10 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([290, 452, 480, 566, 1356, 1412, 1889, 1961, 2032, 2045, 2361, 2374, 2522, 3405, 3471, 3739, 3777, 3853, 3954, 4078] : List Nat) := by
      have hgo : ∀ (l : List Nat), l.contains idx12 = true → idx12 ∈ l := by
        intro l; induction l with
        | nil => intro h; simp at h
        | cons x xs ih =>
          intro h
          by_cases hxeq : idx12 = x
          · subst hxeq; exact List.Mem.head _
          · simp only [List.contains, List.elem_cons, beq_false_of_ne hxeq] at h
            exact List.Mem.tail _ (ih h)
      exact hgo _ hhit
    have hrow := List.all_eq_true.mp chunk_10_hits_killed idx12 hmem
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
    rcases hrow with ⟨⟨eidx, eq40, w1, w214, w215⟩, _, ⟨⟨⟨⟨_, hqe⟩, hw1⟩, hw214⟩, hw215⟩⟩
    rw [hqeq, hqe]
    rcases hc with rfl | rfl | rfl
    · exact checkWit100_sound _ w1 hw1 α hα
    · exact checkWit100_sound _ w214 hw214 α hα
    · exact checkWit100_sound _ w215 hw215 α hα

private theorem baseQ_eq_11 : evalListXor B_OUTER.reverse 11 0 = 0x71d0b3b000 := by decide
private theorem baseS_eq_11 : evalListXor S_OUTER.reverse 11 0 = 0x3556d52913710e7e39a5486e216163151daee5133b6bbf058f4d61d53c538c982963503f4e6999f95bed4d30005c7ca39de891a43240b77d9a380b54ead24228090adb05576a19aee585f2d829c021de210785354c78a32a8391ac8d8768f420296b43aedc7f845a1a470c7e90f0e3833a578655d70d375614092999b55e9a142c3ec6963f6404367afd698269dff7a13f6e4b8b54a61c509e0439871810020c1400c169dfed4229f22f6c818ef1f126362f448e57fee8943795084ec4a2a81c2030294736f1e99a58f06dfbd4a384895e90e812deeba08d9c52030246c3cc000873443f41860a2116d7fdfe8c20c096089144b241900a204a7d45ab9e204080 := by decide
private theorem chunk_11_0 : checkChunk [209, 575, 621, 1062, 1113, 1169, 1652, 1724, 2426, 2686, 2799, 2903, 3286, 3291, 3405, 3739, 3830] S_INNER_10 0 0x3556d52913710e7e39a5486e216163151daee5133b6bbf058f4d61d53c538c982963503f4e6999f95bed4d30005c7ca39de891a43240b77d9a380b54ead24228090adb05576a19aee585f2d829c021de210785354c78a32a8391ac8d8768f420296b43aedc7f845a1a470c7e90f0e3833a578655d70d375614092999b55e9a142c3ec6963f6404367afd698269dff7a13f6e4b8b54a61c509e0439871810020c1400c169dfed4229f22f6c818ef1f126362f448e57fee8943795084ec4a2a81c2030294736f1e99a58f06dfbd4a384895e90e812deeba08d9c52030246c3cc000873443f41860a2116d7fdfe8c20c096089144b241900a204a7d45ab9e204080 = true := by decide
private theorem chunk_11_1 : checkChunk [209, 575, 621, 1062, 1113, 1169, 1652, 1724, 2426, 2686, 2799, 2903, 3286, 3291, 3405, 3739, 3830] S_INNER_10 1 0x7fbdfecf8f75ac2c6bbaf646bf491a7d804d30e6e80bc6f871806a62ad17242423f86e5f1185bb252dadd47e886958fe1d754c58c821a4e429eb45142217a82865b834c0459923d19362ed6930382621802b56028012072004062a502b000800580cc1eca09038e575e82d3e4e423acf15805dda70bac23604038908c498240810c8c812fc740627b9658230d0a5c588a806a6402190403000000662980100045b9e721786614af5a5c8c9077f604b13c1000c1a11190081142e80008200ac2c227a160a32105d926b32d686066c0d3622009220100000a0800402242105002005c0a840409e1621845830838001000c05012833400602400b50611280010008 = true := by decide
private theorem chunk_11_2 : checkChunk [209, 575, 621, 1062, 1113, 1169, 1652, 1724, 2426, 2686, 2799, 2903, 3286, 3291, 3405, 3739, 3830] S_INNER_10 2 0x1625ceb8571eccfa09bf6aee9432e8f124cdb89a165b3992b752f648f503cefc7e0c18172ff71d569afde3e1a38eaca5f82ce84c7a803473ce8b5dffbd3f9a9807450bbda2f497eb8b5ff8c501dd468683240e29e525322d6dbbbe00086c04340a929754acffddaf9c55d5a38da7fd979008f9291afe2a84ad50377c50a060342ebc909ac39d7b8910852d00bed502433d0e2cfa70a270e844f2244a9b850a4804023cc9ab9ef5062c05c169070f02e4e661c9693f63214c1e4419d5205d80303042001cc7ed1af7a58ffeff71b145a753cc9595c7f3d2da7df7e585b8190cb85ad63a52217c12616faf8dc68860210872f0e8c2a1921201e8a52a568e40200c = true := by decide
private theorem chunk_11_3 : checkChunk [209, 575, 621, 1062, 1113, 1169, 1652, 1724, 2426, 2686, 2799, 2903, 3286, 3291, 3405, 3739, 3830] S_INNER_10 3 0x5ccee55ecb1a6ea85ba0d4c60a1a9199b92e6d6fc53b406f499ffdff6447664074972677701b3f8aecbd7aaf2bbb88f878b135b080e127ea7d5813bf75fa70986bf7e478b007ad94fdb8e774182541792208dd1e294f9627ea2c38dda404f8147bf51516d0106110f3faf4e3531524dbbfdf22a6bd49dfe4bd5a97ed2166de28124a9e1e008d7998d31dc6b207af306aaa66c13105942c88daf61baf1b9408404b9c8fb7f212fdda7be264eff69eb8d1114e81fd7984c9593dff919b66ff840032083f51c30caeff964d4582a37ecc182f5cefa7091872f761a1e4a3dfdfc0985765d62d20640e61fd2040bb8441e1927f608443a0041a61a9880eef90616084 = true := by decide
theorem chunk_11 : checkChunk [209, 575, 621, 1062, 1113, 1169, 1652, 1724, 2426, 2686, 2799, 2903, 3286, 3291, 3405, 3739, 3830] S_INNER 0 0x3556d52913710e7e39a5486e216163151daee5133b6bbf058f4d61d53c538c982963503f4e6999f95bed4d30005c7ca39de891a43240b77d9a380b54ead24228090adb05576a19aee585f2d829c021de210785354c78a32a8391ac8d8768f420296b43aedc7f845a1a470c7e90f0e3833a578655d70d375614092999b55e9a142c3ec6963f6404367afd698269dff7a13f6e4b8b54a61c509e0439871810020c1400c169dfed4229f22f6c818ef1f126362f448e57fee8943795084ec4a2a81c2030294736f1e99a58f06dfbd4a384895e90e812deeba08d9c52030246c3cc000873443f41860a2116d7fdfe8c20c096089144b241900a204a7d45ab9e204080 = true := by
  have hx0 : (0x3556d52913710e7e39a5486e216163151daee5133b6bbf058f4d61d53c538c982963503f4e6999f95bed4d30005c7ca39de891a43240b77d9a380b54ead24228090adb05576a19aee585f2d829c021de210785354c78a32a8391ac8d8768f420296b43aedc7f845a1a470c7e90f0e3833a578655d70d375614092999b55e9a142c3ec6963f6404367afd698269dff7a13f6e4b8b54a61c509e0439871810020c1400c169dfed4229f22f6c818ef1f126362f448e57fee8943795084ec4a2a81c2030294736f1e99a58f06dfbd4a384895e90e812deeba08d9c52030246c3cc000873443f41860a2116d7fdfe8c20c096089144b241900a204a7d45ab9e204080 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x1625ceb8571eccfa09bf6aee9432e8f124cdb89a165b3992b752f648f503cefc7e0c18172ff71d569afde3e1a38eaca5f82ce84c7a803473ce8b5dffbd3f9a9807450bbda2f497eb8b5ff8c501dd468683240e29e525322d6dbbbe00086c04340a929754acffddaf9c55d5a38da7fd979008f9291afe2a84ad50377c50a060342ebc909ac39d7b8910852d00bed502433d0e2cfa70a270e844f2244a9b850a4804023cc9ab9ef5062c05c169070f02e4e661c9693f63214c1e4419d5205d80303042001cc7ed1af7a58ffeff71b145a753cc9595c7f3d2da7df7e585b8190cb85ad63a52217c12616faf8dc68860210872f0e8c2a1921201e8a52a568e40200c := by decide
  have hx1 : (0x3556d52913710e7e39a5486e216163151daee5133b6bbf058f4d61d53c538c982963503f4e6999f95bed4d30005c7ca39de891a43240b77d9a380b54ead24228090adb05576a19aee585f2d829c021de210785354c78a32a8391ac8d8768f420296b43aedc7f845a1a470c7e90f0e3833a578655d70d375614092999b55e9a142c3ec6963f6404367afd698269dff7a13f6e4b8b54a61c509e0439871810020c1400c169dfed4229f22f6c818ef1f126362f448e57fee8943795084ec4a2a81c2030294736f1e99a58f06dfbd4a384895e90e812deeba08d9c52030246c3cc000873443f41860a2116d7fdfe8c20c096089144b241900a204a7d45ab9e204080 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x7fbdfecf8f75ac2c6bbaf646bf491a7d804d30e6e80bc6f871806a62ad17242423f86e5f1185bb252dadd47e886958fe1d754c58c821a4e429eb45142217a82865b834c0459923d19362ed6930382621802b56028012072004062a502b000800580cc1eca09038e575e82d3e4e423acf15805dda70bac23604038908c498240810c8c812fc740627b9658230d0a5c588a806a6402190403000000662980100045b9e721786614af5a5c8c9077f604b13c1000c1a11190081142e80008200ac2c227a160a32105d926b32d686066c0d3622009220100000a0800402242105002005c0a840409e1621845830838001000c05012833400602400b50611280010008 := by decide
  have hx2 : (0x1625ceb8571eccfa09bf6aee9432e8f124cdb89a165b3992b752f648f503cefc7e0c18172ff71d569afde3e1a38eaca5f82ce84c7a803473ce8b5dffbd3f9a9807450bbda2f497eb8b5ff8c501dd468683240e29e525322d6dbbbe00086c04340a929754acffddaf9c55d5a38da7fd979008f9291afe2a84ad50377c50a060342ebc909ac39d7b8910852d00bed502433d0e2cfa70a270e844f2244a9b850a4804023cc9ab9ef5062c05c169070f02e4e661c9693f63214c1e4419d5205d80303042001cc7ed1af7a58ffeff71b145a753cc9595c7f3d2da7df7e585b8190cb85ad63a52217c12616faf8dc68860210872f0e8c2a1921201e8a52a568e40200c ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x5ccee55ecb1a6ea85ba0d4c60a1a9199b92e6d6fc53b406f499ffdff6447664074972677701b3f8aecbd7aaf2bbb88f878b135b080e127ea7d5813bf75fa70986bf7e478b007ad94fdb8e774182541792208dd1e294f9627ea2c38dda404f8147bf51516d0106110f3faf4e3531524dbbfdf22a6bd49dfe4bd5a97ed2166de28124a9e1e008d7998d31dc6b207af306aaa66c13105942c88daf61baf1b9408404b9c8fb7f212fdda7be264eff69eb8d1114e81fd7984c9593dff919b66ff840032083f51c30caeff964d4582a37ecc182f5cefa7091872f761a1e4a3dfdfc0985765d62d20640e61fd2040bb8441e1927f608443a0041a61a9880eef90616084 := by decide
  have h01 : checkChunk [209, 575, 621, 1062, 1113, 1169, 1652, 1724, 2426, 2686, 2799, 2903, 3286, 3291, 3405, 3739, 3830] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x3556d52913710e7e39a5486e216163151daee5133b6bbf058f4d61d53c538c982963503f4e6999f95bed4d30005c7ca39de891a43240b77d9a380b54ead24228090adb05576a19aee585f2d829c021de210785354c78a32a8391ac8d8768f420296b43aedc7f845a1a470c7e90f0e3833a578655d70d375614092999b55e9a142c3ec6963f6404367afd698269dff7a13f6e4b8b54a61c509e0439871810020c1400c169dfed4229f22f6c818ef1f126362f448e57fee8943795084ec4a2a81c2030294736f1e99a58f06dfbd4a384895e90e812deeba08d9c52030246c3cc000873443f41860a2116d7fdfe8c20c096089144b241900a204a7d45ab9e204080 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_11_0, by rw [hx1]; exact chunk_11_1⟩
  have h23 : checkChunk [209, 575, 621, 1062, 1113, 1169, 1652, 1724, 2426, 2686, 2799, 2903, 3286, 3291, 3405, 3739, 3830] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x1625ceb8571eccfa09bf6aee9432e8f124cdb89a165b3992b752f648f503cefc7e0c18172ff71d569afde3e1a38eaca5f82ce84c7a803473ce8b5dffbd3f9a9807450bbda2f497eb8b5ff8c501dd468683240e29e525322d6dbbbe00086c04340a929754acffddaf9c55d5a38da7fd979008f9291afe2a84ad50377c50a060342ebc909ac39d7b8910852d00bed502433d0e2cfa70a270e844f2244a9b850a4804023cc9ab9ef5062c05c169070f02e4e661c9693f63214c1e4419d5205d80303042001cc7ed1af7a58ffeff71b145a753cc9595c7f3d2da7df7e585b8190cb85ad63a52217c12616faf8dc68860210872f0e8c2a1921201e8a52a568e40200c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_11_2, by rw [hx2]; exact chunk_11_3⟩
  change checkChunk [209, 575, 621, 1062, 1113, 1169, 1652, 1724, 2426, 2686, 2799, 2903, 3286, 3291, 3405, 3739, 3830] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x3556d52913710e7e39a5486e216163151daee5133b6bbf058f4d61d53c538c982963503f4e6999f95bed4d30005c7ca39de891a43240b77d9a380b54ead24228090adb05576a19aee585f2d829c021de210785354c78a32a8391ac8d8768f420296b43aedc7f845a1a470c7e90f0e3833a578655d70d375614092999b55e9a142c3ec6963f6404367afd698269dff7a13f6e4b8b54a61c509e0439871810020c1400c169dfed4229f22f6c818ef1f126362f448e57fee8943795084ec4a2a81c2030294736f1e99a58f06dfbd4a384895e90e812deeba08d9c52030246c3cc000873443f41860a2116d7fdfe8c20c096089144b241900a204a7d45ab9e204080 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_11_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (209, 0x151176b8b0, [0, 3, 5, 9, 59, 16, 6, 7, 14, 25, 72, 12], [0, 3, 5, 9, 59, 16, 6, 7, 14, 25, 72, 12], [0, 3, 5, 9, 59, 16, 6, 7, 14, 25, 72, 12]),
  (575, 0x2ebd50bfc4, [0, 2, 4, 9, 73, 20, 67, 7, 14], [0, 2, 4, 9, 73, 20, 67, 7, 14], [0, 2, 4, 9, 73, 20, 67, 7, 14]),
  (621, 0x8a6e92bb64, [0, 5, 7, 24, 58, 14, 29, 82, 66, 46, 23, 38], [0, 5, 7, 24, 58, 14, 22, 25, 28, 23, 38, 46, 48], [0, 5, 7, 24, 58, 14, 23, 66, 38, 46]),
  (1062, 0xa39cb3b642, [0, 2, 5, 41, 18, 14, 49, 51, 68, 78], [0, 2, 5, 41, 18, 75, 14, 47, 19, 53, 64, 78], [0, 2, 5, 41, 18, 75, 7, 14, 49, 68, 78, 23]),
  (1113, 0xd54636b9a2, [0, 2, 3, 17, 68, 48, 5, 41, 14, 24, 75, 18], [0, 2, 3, 17, 68, 48, 5, 41, 18, 24, 75, 58], [0, 2, 3, 17, 68, 48, 5, 41, 18, 24, 75, 58]),
  (1169, 0xf17757b892, [0, 2, 4, 9, 73, 12, 40, 16, 25, 72, 14, 19], [0, 2, 4, 9, 73, 12, 40, 16, 25, 72, 14, 19], [0, 2, 4, 9, 73, 12, 40, 16, 25, 72, 14, 19]),
  (1652, 0x391a5b2e6, [0, 3, 5, 9, 73, 16, 31, 58, 81, 19], [0, 3, 5, 9, 73, 16, 31, 58, 81, 19], [0, 3, 5, 9, 73, 16, 31, 58, 81, 19]),
  (1724, 0x27a0c4b3d6, [0, 4, 7, 67, 14, 16, 84, 82, 31, 65, 17], [0, 4, 7, 67, 14, 16, 84, 82, 30, 31, 65, 17], [0, 4, 7, 67, 14, 16, 84, 82, 31, 65, 17]),
  (2426, 0xddd324b5e9, [0, 1, 4, 61, 41, 7, 24, 12, 10, 27, 44, 78], [0, 1, 4, 61, 41, 7, 24, 10, 27, 78, 44], [0, 1, 4, 61, 41, 7, 24, 10, 27, 78, 44]),
  (2686, 0xf1d1b7e5, [0, 2, 3, 29, 40, 5, 41, 18, 36, 53, 70, 19], [0, 2, 3, 29, 40, 5, 41, 18, 24, 31, 70, 36, 53], [0, 2, 3, 29, 40, 5, 41, 18, 24, 53, 36, 56, 22]),
  (2799, 0x4959a6bf75, [0, 2, 5, 41, 18, 24, 75, 7, 58], [0, 2, 5, 41, 18, 24, 75, 7, 58], [0, 2, 5, 41, 18, 24, 75, 7, 58]),
  (2903, 0xb04b7bead, [0, 1, 4, 8, 30, 7, 24, 75, 51, 36, 55, 60, 58], [0, 1, 4, 8, 30, 7, 24, 75, 51, 36, 55, 60, 66], [0, 1, 4, 8, 30, 7, 24, 75, 51, 36, 55, 60, 66]),
  (3286, 0xee3c6b6b3, [0, 2, 4, 20, 5, 29, 83, 68, 64, 78, 14], [0, 2, 4, 20, 5, 31, 14, 68, 64, 78], [0, 2, 4, 59, 9, 62, 5, 28, 78, 11, 68, 14, 20]),
  (3291, 0x167102bdb3, [0, 3, 5, 9, 63, 7, 14, 68, 64, 78], [0, 3, 5, 9, 63, 7, 14, 68, 64, 78], [0, 3, 5, 9, 63, 7, 14, 68, 64, 78]),
  (3405, 0x91a543bb2b, [0, 1, 4, 18, 5, 23, 38, 66, 46], [0, 1, 4, 39, 30, 5, 56, 7, 23, 38, 66, 46], [0, 1, 4, 18, 5, 23, 38, 66, 46]),
  (3739, 0x3fc664bd97, [0, 2, 4, 15, 44, 77, 5, 64, 68, 78], [0, 2, 4, 15, 44, 77, 5, 64, 68, 78], [0, 2, 4, 15, 44, 77, 5, 64, 68, 78]),
  (3830, 0xc0a691b6f7, [0, 3, 5, 6, 14, 64, 68, 78], [0, 3, 5, 6, 14, 64, 68, 78], [0, 3, 5, 6, 14, 64, 68, 78]),
]
private theorem chunk_11_hits_killed :
    ([209, 575, 621, 1062, 1113, 1169, 1652, 1724, 2426, 2686, 2799, 2903, 3286, 3291, 3405, 3739, 3830]).all (fun idx12 =>
      chunk_11_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x71d0b3b000 == e.2.1) &&
        checkWit100 (scaleQ40 1 e.2.1) e.2.2.1 &&
        checkWit100 (scaleQ40 214 e.2.1) e.2.2.2.1 &&
        checkWit100 (scaleQ40 215 e.2.1) e.2.2.2.2)) = true := by
  decide

private theorem chunk_11_kill (idx12 c_sc α : Nat)
    (h12 : idx12 < 4096) (hc : c_sc = 1 ∨ c_sc = 214 ∨ c_sc = 215) (hα : α < 256)
    (hm0 : M0_q40_100 (evalSliceQ ((11 <<< 12) ||| idx12)) ≥ 39) :
    ∃ k, k < 85 ∧ PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ ((11 <<< 12) ||| idx12))) α (mu85 k) = 0 := by
  have hfull : ((11 <<< 12) ||| idx12) >>> 12 = 11 ∧ ((11 <<< 12) ||| idx12) &&& 0xfff = idx12 := by
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : 12 ≤ 12 + i := by omega
      have hsub : 12 + i - 12 = i := by omega
      have hlt : idx12.testBit (12 + i) = false := by
        apply Nat.testBit_lt_two_pow
        have : 4096 ≤ 2 ^ (12 + i) := by
          calc (4096 : Nat) = 2 ^ 12 := rfl
            _ ≤ 2 ^ (12 + i) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hge, hsub, hlt]
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h12i : i < 12
      · have hf : ¬(12 ≤ i) := by omega
        have hff : (0xfff : Nat).testBit i = true := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        simp [hf, hff]
      · have hff : (0xfff : Nat).testBit i = false := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        have hlt : idx12.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have : 4096 ≤ 2 ^ i := by
            calc (4096 : Nat) = 2 ^ 12 := rfl
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hff, hlt]
  have hqeq : evalSliceQ ((11 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x71d0b3b000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 11 = 11 from rfl, baseQ_eq_11]
  have hseq : evalSliceS ((11 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x3556d52913710e7e39a5486e216163151daee5133b6bbf058f4d61d53c538c982963503f4e6999f95bed4d30005c7ca39de891a43240b77d9a380b54ead24228090adb05576a19aee585f2d829c021de210785354c78a32a8391ac8d8768f420296b43aedc7f845a1a470c7e90f0e3833a578655d70d375614092999b55e9a142c3ec6963f6404367afd698269dff7a13f6e4b8b54a61c509e0439871810020c1400c169dfed4229f22f6c818ef1f126362f448e57fee8943795084ec4a2a81c2030294736f1e99a58f06dfbd4a384895e90e812deeba08d9c52030246c3cc000873443f41860a2116d7fdfe8c20c096089144b241900a204a7d45ab9e204080 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 11 = 11 from rfl, baseS_eq_11]
  have hcc := checkChunk_spec [209, 575, 621, 1062, 1113, 1169, 1652, 1724, 2426, 2686, 2799, 2903, 3286, 3291, 3405, 3739, 3830] S_INNER 0 0x3556d52913710e7e39a5486e216163151daee5133b6bbf058f4d61d53c538c982963503f4e6999f95bed4d30005c7ca39de891a43240b77d9a380b54ead24228090adb05576a19aee585f2d829c021de210785354c78a32a8391ac8d8768f420296b43aedc7f845a1a470c7e90f0e3833a578655d70d375614092999b55e9a142c3ec6963f6404367afd698269dff7a13f6e4b8b54a61c509e0439871810020c1400c169dfed4229f22f6c818ef1f126362f448e57fee8943795084ec4a2a81c2030294736f1e99a58f06dfbd4a384895e90e812deeba08d9c52030246c3cc000873443f41860a2116d7fdfe8c20c096089144b241900a204a7d45ab9e204080 chunk_11 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((11 <<< 12) ||| idx12)) (evalSliceS ((11 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([209, 575, 621, 1062, 1113, 1169, 1652, 1724, 2426, 2686, 2799, 2903, 3286, 3291, 3405, 3739, 3830] : List Nat) := by
      have hgo : ∀ (l : List Nat), l.contains idx12 = true → idx12 ∈ l := by
        intro l; induction l with
        | nil => intro h; simp at h
        | cons x xs ih =>
          intro h
          by_cases hxeq : idx12 = x
          · subst hxeq; exact List.Mem.head _
          · simp only [List.contains, List.elem_cons, beq_false_of_ne hxeq] at h
            exact List.Mem.tail _ (ih h)
      exact hgo _ hhit
    have hrow := List.all_eq_true.mp chunk_11_hits_killed idx12 hmem
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
    rcases hrow with ⟨⟨eidx, eq40, w1, w214, w215⟩, _, ⟨⟨⟨⟨_, hqe⟩, hw1⟩, hw214⟩, hw215⟩⟩
    rw [hqeq, hqe]
    rcases hc with rfl | rfl | rfl
    · exact checkWit100_sound _ w1 hw1 α hα
    · exact checkWit100_sound _ w214 hw214 α hα
    · exact checkWit100_sound _ w215 hw215 α hα

private theorem baseQ_eq_12 : evalListXor B_OUTER.reverse 12 0 = 0xd0a931c000 := by decide
private theorem baseS_eq_12 : evalListXor S_OUTER.reverse 12 0 = 0x62a4376416002fb8759ad4821b4b5029b22658ff802af8f5fde8081e9f77200025f877ce100db2bd30cdd03acea970504c40acb00088b699d7f9112a2b324a00692034c001883b44116a8d69f3d8a02109824752c01b164826160a4887082c2454044af33efc347f61b0091ceec2c889a9985cb39013f3268c3b83c1d498ee201ad2c216de140a38ba650210902401c8ad40df9100b1486890062342980002084d1c025e40864ced2540e9c7ff0159b9356d8d9350b84815023ab056225c24283268076000f1cd142000164663e9c041691c53908000182c940e030210080c0802d2d21220080021c002f0810020218022c1c0d280060420090014910e200004 := by decide
private theorem chunk_12_0 : checkChunk [700, 805, 917, 1079, 1588, 1651, 1913, 2534, 2671, 2689, 2956, 3019, 3026, 3028, 3450, 3637] S_INNER_10 0 0x62a4376416002fb8759ad4821b4b5029b22658ff802af8f5fde8081e9f77200025f877ce100db2bd30cdd03acea970504c40acb00088b699d7f9112a2b324a00692034c001883b44116a8d69f3d8a02109824752c01b164826160a4887082c2454044af33efc347f61b0091ceec2c889a9985cb39013f3268c3b83c1d498ee201ad2c216de140a38ba650210902401c8ad40df9100b1486890062342980002084d1c025e40864ced2540e9c7ff0159b9356d8d9350b84815023ab056225c24283268076000f1cd142000164663e9c041691c53908000182c940e030210080c0802d2d21220080021c002f0810020218022c1c0d280060420090014910e200004 = true := by decide
private theorem chunk_12_1 : checkChunk [700, 805, 917, 1079, 1588, 1651, 1913, 2534, 2671, 2689, 2956, 3019, 3026, 3028, 3450, 3637] S_INNER_10 1 0x284f1c828a048dea27856aaa856329412fc58d0a534a8108032503a90e3388bc2f6349ae4fe19061468d4974469c540dccdd714cfae9a500642a5f6ae3f7a0000592db05137b013b678d92d8ea20a7dea8ae94650c71b242a1818c952b60d0042563c8b1421388c00e1f285c307011c5864f873c37a406469c312350a55e503c2624cc921d04082979fde9a2295e33e13a28325a758714080e021ca7181100000282b120190a443172a74c410e90e38cc242c507165fa0002181381864fe20183022382d0410791c13c2ad3bb12649fe158c29a24eebb8018858022477cec0280f613e6d21101c21528d3dfc0c01e11a2f51ac5381900c40482d30281001408c = true := by decide
private theorem chunk_12_2 : checkChunk [700, 805, 917, 1079, 1588, 1651, 1913, 2534, 2671, 2689, 2956, 3019, 3026, 3028, 3450, 3637] S_INNER_10 2 0x41d72cf5526fed3c4580f602ae18dbcd8b450576ad1a7e62c5f79f835627626472973fe671933612f1dd7eeb6d7ba0562984d55848483597834a47817cdf92b0676fe478f416b5017fb08774dbc5c779aba1cc4e6946874fc83c18c5080cdc3077fd9e094e7c6d8ae7a2d0c1f395d69d03c723cf5de0eef435629d24316614001850941a22ed7587d01d4692472ef42aaf20b8e024b524d04af03e8f1b950a4c5d1efffe34f5fbc2fb6a442f76ffaa7be5230074382581cd2beba1cdc6a30c04221a2e3bf1ed3e79dd7f8542c6fb016f64402e1799186a7b75abe585eed2ccb05077ac7f40f21861b97a80b90460c01e58a06ca260041c01abd87b6c1e406088 = true := by decide
private theorem chunk_12_3 : checkChunk [700, 805, 917, 1079, 1588, 1651, 1913, 2534, 2671, 2689, 2956, 3019, 3026, 3028, 3450, 3637] S_INNER_10 3 0xb3c0713ce6b4f6e179f482a3030a2a516a6d0837e7a079f3b3a9434c763cad8780c01862e7f14ce879de7a5e54e840ba91908a4b229260e309909c1b41a78b00bdd0bbde6e58f7e095798c5c23dc0860a8d1f79a52c23454fab9e18a4642010069a1c4b3293d135880df1812d270fd12c10f840fa571b9425683db540a0aa1c24a69a9ee1fd77961385ad20fe54c6033848552b518378b0d4f4016a9b84084412804c806d79f31eac8de1a9876e104e120c48e07ec269d8085029838001083420501176f50c8a71eebd3e3f143488d018d0542557f3ca5669fde4a3891400905dc4400041ea04612bf54dc4084100845530002361921461eaf55fd500612000 = true := by decide
theorem chunk_12 : checkChunk [700, 805, 917, 1079, 1588, 1651, 1913, 2534, 2671, 2689, 2956, 3019, 3026, 3028, 3450, 3637] S_INNER 0 0x62a4376416002fb8759ad4821b4b5029b22658ff802af8f5fde8081e9f77200025f877ce100db2bd30cdd03acea970504c40acb00088b699d7f9112a2b324a00692034c001883b44116a8d69f3d8a02109824752c01b164826160a4887082c2454044af33efc347f61b0091ceec2c889a9985cb39013f3268c3b83c1d498ee201ad2c216de140a38ba650210902401c8ad40df9100b1486890062342980002084d1c025e40864ced2540e9c7ff0159b9356d8d9350b84815023ab056225c24283268076000f1cd142000164663e9c041691c53908000182c940e030210080c0802d2d21220080021c002f0810020218022c1c0d280060420090014910e200004 = true := by
  have hx0 : (0x62a4376416002fb8759ad4821b4b5029b22658ff802af8f5fde8081e9f77200025f877ce100db2bd30cdd03acea970504c40acb00088b699d7f9112a2b324a00692034c001883b44116a8d69f3d8a02109824752c01b164826160a4887082c2454044af33efc347f61b0091ceec2c889a9985cb39013f3268c3b83c1d498ee201ad2c216de140a38ba650210902401c8ad40df9100b1486890062342980002084d1c025e40864ced2540e9c7ff0159b9356d8d9350b84815023ab056225c24283268076000f1cd142000164663e9c041691c53908000182c940e030210080c0802d2d21220080021c002f0810020218022c1c0d280060420090014910e200004 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x41d72cf5526fed3c4580f602ae18dbcd8b450576ad1a7e62c5f79f835627626472973fe671933612f1dd7eeb6d7ba0562984d55848483597834a47817cdf92b0676fe478f416b5017fb08774dbc5c779aba1cc4e6946874fc83c18c5080cdc3077fd9e094e7c6d8ae7a2d0c1f395d69d03c723cf5de0eef435629d24316614001850941a22ed7587d01d4692472ef42aaf20b8e024b524d04af03e8f1b950a4c5d1efffe34f5fbc2fb6a442f76ffaa7be5230074382581cd2beba1cdc6a30c04221a2e3bf1ed3e79dd7f8542c6fb016f64402e1799186a7b75abe585eed2ccb05077ac7f40f21861b97a80b90460c01e58a06ca260041c01abd87b6c1e406088 := by decide
  have hx1 : (0x62a4376416002fb8759ad4821b4b5029b22658ff802af8f5fde8081e9f77200025f877ce100db2bd30cdd03acea970504c40acb00088b699d7f9112a2b324a00692034c001883b44116a8d69f3d8a02109824752c01b164826160a4887082c2454044af33efc347f61b0091ceec2c889a9985cb39013f3268c3b83c1d498ee201ad2c216de140a38ba650210902401c8ad40df9100b1486890062342980002084d1c025e40864ced2540e9c7ff0159b9356d8d9350b84815023ab056225c24283268076000f1cd142000164663e9c041691c53908000182c940e030210080c0802d2d21220080021c002f0810020218022c1c0d280060420090014910e200004 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x284f1c828a048dea27856aaa856329412fc58d0a534a8108032503a90e3388bc2f6349ae4fe19061468d4974469c540dccdd714cfae9a500642a5f6ae3f7a0000592db05137b013b678d92d8ea20a7dea8ae94650c71b242a1818c952b60d0042563c8b1421388c00e1f285c307011c5864f873c37a406469c312350a55e503c2624cc921d04082979fde9a2295e33e13a28325a758714080e021ca7181100000282b120190a443172a74c410e90e38cc242c507165fa0002181381864fe20183022382d0410791c13c2ad3bb12649fe158c29a24eebb8018858022477cec0280f613e6d21101c21528d3dfc0c01e11a2f51ac5381900c40482d30281001408c := by decide
  have hx2 : (0x41d72cf5526fed3c4580f602ae18dbcd8b450576ad1a7e62c5f79f835627626472973fe671933612f1dd7eeb6d7ba0562984d55848483597834a47817cdf92b0676fe478f416b5017fb08774dbc5c779aba1cc4e6946874fc83c18c5080cdc3077fd9e094e7c6d8ae7a2d0c1f395d69d03c723cf5de0eef435629d24316614001850941a22ed7587d01d4692472ef42aaf20b8e024b524d04af03e8f1b950a4c5d1efffe34f5fbc2fb6a442f76ffaa7be5230074382581cd2beba1cdc6a30c04221a2e3bf1ed3e79dd7f8542c6fb016f64402e1799186a7b75abe585eed2ccb05077ac7f40f21861b97a80b90460c01e58a06ca260041c01abd87b6c1e406088 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0xb3c0713ce6b4f6e179f482a3030a2a516a6d0837e7a079f3b3a9434c763cad8780c01862e7f14ce879de7a5e54e840ba91908a4b229260e309909c1b41a78b00bdd0bbde6e58f7e095798c5c23dc0860a8d1f79a52c23454fab9e18a4642010069a1c4b3293d135880df1812d270fd12c10f840fa571b9425683db540a0aa1c24a69a9ee1fd77961385ad20fe54c6033848552b518378b0d4f4016a9b84084412804c806d79f31eac8de1a9876e104e120c48e07ec269d8085029838001083420501176f50c8a71eebd3e3f143488d018d0542557f3ca5669fde4a3891400905dc4400041ea04612bf54dc4084100845530002361921461eaf55fd500612000 := by decide
  have h01 : checkChunk [700, 805, 917, 1079, 1588, 1651, 1913, 2534, 2671, 2689, 2956, 3019, 3026, 3028, 3450, 3637] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x62a4376416002fb8759ad4821b4b5029b22658ff802af8f5fde8081e9f77200025f877ce100db2bd30cdd03acea970504c40acb00088b699d7f9112a2b324a00692034c001883b44116a8d69f3d8a02109824752c01b164826160a4887082c2454044af33efc347f61b0091ceec2c889a9985cb39013f3268c3b83c1d498ee201ad2c216de140a38ba650210902401c8ad40df9100b1486890062342980002084d1c025e40864ced2540e9c7ff0159b9356d8d9350b84815023ab056225c24283268076000f1cd142000164663e9c041691c53908000182c940e030210080c0802d2d21220080021c002f0810020218022c1c0d280060420090014910e200004 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_12_0, by rw [hx1]; exact chunk_12_1⟩
  have h23 : checkChunk [700, 805, 917, 1079, 1588, 1651, 1913, 2534, 2671, 2689, 2956, 3019, 3026, 3028, 3450, 3637] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x41d72cf5526fed3c4580f602ae18dbcd8b450576ad1a7e62c5f79f835627626472973fe671933612f1dd7eeb6d7ba0562984d55848483597834a47817cdf92b0676fe478f416b5017fb08774dbc5c779aba1cc4e6946874fc83c18c5080cdc3077fd9e094e7c6d8ae7a2d0c1f395d69d03c723cf5de0eef435629d24316614001850941a22ed7587d01d4692472ef42aaf20b8e024b524d04af03e8f1b950a4c5d1efffe34f5fbc2fb6a442f76ffaa7be5230074382581cd2beba1cdc6a30c04221a2e3bf1ed3e79dd7f8542c6fb016f64402e1799186a7b75abe585eed2ccb05077ac7f40f21861b97a80b90460c01e58a06ca260041c01abd87b6c1e406088 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_12_2, by rw [hx2]; exact chunk_12_3⟩
  change checkChunk [700, 805, 917, 1079, 1588, 1651, 1913, 2534, 2671, 2689, 2956, 3019, 3026, 3028, 3450, 3637] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x62a4376416002fb8759ad4821b4b5029b22658ff802af8f5fde8081e9f77200025f877ce100db2bd30cdd03acea970504c40acb00088b699d7f9112a2b324a00692034c001883b44116a8d69f3d8a02109824752c01b164826160a4887082c2454044af33efc347f61b0091ceec2c889a9985cb39013f3268c3b83c1d498ee201ad2c216de140a38ba650210902401c8ad40df9100b1486890062342980002084d1c025e40864ced2540e9c7ff0159b9356d8d9350b84815023ab056225c24283268076000f1cd142000164663e9c041691c53908000182c940e030210080c0802d2d21220080021c002f0810020218022c1c0d280060420090014910e200004 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_12_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (700, 0x4fd6d5c3d4, [0, 1, 4, 8, 30, 6, 48, 25, 58, 43, 66], [0, 1, 4, 8, 30, 6, 48, 25, 58, 43, 66], [0, 1, 4, 8, 30, 6, 48, 25, 58, 43, 66]),
  (805, 0x9e2fb5ca4c, [0, 1, 12, 63, 14, 34, 31, 82, 75, 49, 53, 84], [0, 1, 12, 63, 14, 37, 18, 49, 82, 84, 53, 75], [0, 1, 12, 63, 14, 33, 17, 50, 84, 53, 75, 49]),
  (917, 0x4423b3ca9c, [0, 2, 9, 62, 10, 17, 46, 19, 24, 53, 70, 18], [0, 2, 9, 62, 14, 67, 10, 19, 53, 36, 70], [0, 2, 9, 62, 14, 67, 10, 32, 70, 53, 19, 36]),
  (1079, 0x9cdf56cec2, [0, 1, 4, 18, 33, 61, 41], [0, 1, 4, 18, 33, 61, 41], [0, 1, 4, 18, 33, 61, 41]),
  (1588, 0x8f8195c2c6, [0, 7, 9, 73, 23, 35, 10, 41, 33, 82, 37, 81], [0, 7, 9, 73, 23, 35, 10, 24, 83, 66, 72, 37], [0, 7, 9, 73, 10, 83, 24, 82, 37, 66, 36]),
  (1651, 0x2a0fc5cce6, [0, 2, 4, 62, 5, 42, 27, 40, 29, 34], [0, 2, 4, 62, 5, 42, 27, 40, 29, 34], [0, 2, 4, 62, 5, 42, 27, 40, 29, 34]),
  (1913, 0xfce137c9ee, [0, 1, 4, 18, 33, 61, 41], [0, 1, 4, 18, 33, 61, 41], [0, 1, 4, 18, 33, 61, 41]),
  (2534, 0x2d9015c679, [0, 2, 3, 27, 34, 13, 38, 69, 48, 7], [0, 2, 3, 27, 34, 13, 38, 69, 48, 7], [0, 2, 3, 27, 34, 13, 38, 69, 48, 7]),
  (2671, 0x3fb234cf65, [0, 1, 7, 74, 79, 9, 14, 63, 18, 41, 33, 61], [0, 1, 7, 74, 79, 9, 14, 63, 18, 41, 33, 61], [0, 1, 7, 74, 79, 9, 14, 45, 18, 41, 61, 33]),
  (2689, 0xc0c6c815, [0, 3, 7, 34, 13, 17, 9, 14, 21, 35, 65, 41, 83], [0, 3, 7, 34, 13, 17, 9, 14, 21, 35, 65, 41, 83], [0, 3, 7, 34, 13, 17, 9, 14, 21, 35, 65, 41, 83]),
  (2956, 0x5ec9d6c31d, [0, 1, 14, 18, 35, 49, 15, 32, 66, 83], [0, 1, 14, 18, 35, 49, 15, 32, 66, 83], [0, 1, 14, 18, 35, 49, 15, 32, 66, 83]),
  (3019, 0xfb4786cd3d, [0, 3, 4, 8, 39, 5, 22, 7, 32, 34, 45], [0, 3, 4, 8, 39, 5, 22, 7, 32, 34, 45], [0, 3, 4, 8, 39, 5, 22, 7, 32, 34, 45]),
  (3026, 0xbbb722c4bd, [0, 2, 3, 25, 9, 59, 63, 73], [0, 2, 3, 25, 9, 59, 63, 73], [0, 2, 3, 27, 9, 59, 63, 73]),
  (3028, 0x6a6f32c2bd, [0, 2, 4, 9, 73, 5, 36, 70, 37, 82, 66], [0, 2, 4, 9, 73, 67, 5, 16, 81, 36, 37, 66], [0, 2, 4, 9, 73, 67, 5, 82, 16, 81, 37, 66]),
  (3450, 0xb5a535c5eb, [0, 2, 4, 9, 59, 63, 73], [0, 2, 4, 9, 59, 63, 73], [0, 2, 4, 9, 59, 63, 73]),
  (3637, 0x8ca4a6cac7, [0, 1, 3, 9, 12, 13, 34, 23, 20, 55, 81, 53, 8], [0, 1, 3, 9, 17, 20, 14, 37, 38, 53, 81], [0, 1, 3, 9, 12, 13, 34, 48, 38, 17, 20, 81, 53]),
]
private theorem chunk_12_hits_killed :
    ([700, 805, 917, 1079, 1588, 1651, 1913, 2534, 2671, 2689, 2956, 3019, 3026, 3028, 3450, 3637]).all (fun idx12 =>
      chunk_12_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0xd0a931c000 == e.2.1) &&
        checkWit100 (scaleQ40 1 e.2.1) e.2.2.1 &&
        checkWit100 (scaleQ40 214 e.2.1) e.2.2.2.1 &&
        checkWit100 (scaleQ40 215 e.2.1) e.2.2.2.2)) = true := by
  decide

private theorem chunk_12_kill (idx12 c_sc α : Nat)
    (h12 : idx12 < 4096) (hc : c_sc = 1 ∨ c_sc = 214 ∨ c_sc = 215) (hα : α < 256)
    (hm0 : M0_q40_100 (evalSliceQ ((12 <<< 12) ||| idx12)) ≥ 39) :
    ∃ k, k < 85 ∧ PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ ((12 <<< 12) ||| idx12))) α (mu85 k) = 0 := by
  have hfull : ((12 <<< 12) ||| idx12) >>> 12 = 12 ∧ ((12 <<< 12) ||| idx12) &&& 0xfff = idx12 := by
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : 12 ≤ 12 + i := by omega
      have hsub : 12 + i - 12 = i := by omega
      have hlt : idx12.testBit (12 + i) = false := by
        apply Nat.testBit_lt_two_pow
        have : 4096 ≤ 2 ^ (12 + i) := by
          calc (4096 : Nat) = 2 ^ 12 := rfl
            _ ≤ 2 ^ (12 + i) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hge, hsub, hlt]
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h12i : i < 12
      · have hf : ¬(12 ≤ i) := by omega
        have hff : (0xfff : Nat).testBit i = true := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        simp [hf, hff]
      · have hff : (0xfff : Nat).testBit i = false := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        have hlt : idx12.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have : 4096 ≤ 2 ^ i := by
            calc (4096 : Nat) = 2 ^ 12 := rfl
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hff, hlt]
  have hqeq : evalSliceQ ((12 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xd0a931c000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 12 = 12 from rfl, baseQ_eq_12]
  have hseq : evalSliceS ((12 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x62a4376416002fb8759ad4821b4b5029b22658ff802af8f5fde8081e9f77200025f877ce100db2bd30cdd03acea970504c40acb00088b699d7f9112a2b324a00692034c001883b44116a8d69f3d8a02109824752c01b164826160a4887082c2454044af33efc347f61b0091ceec2c889a9985cb39013f3268c3b83c1d498ee201ad2c216de140a38ba650210902401c8ad40df9100b1486890062342980002084d1c025e40864ced2540e9c7ff0159b9356d8d9350b84815023ab056225c24283268076000f1cd142000164663e9c041691c53908000182c940e030210080c0802d2d21220080021c002f0810020218022c1c0d280060420090014910e200004 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 12 = 12 from rfl, baseS_eq_12]
  have hcc := checkChunk_spec [700, 805, 917, 1079, 1588, 1651, 1913, 2534, 2671, 2689, 2956, 3019, 3026, 3028, 3450, 3637] S_INNER 0 0x62a4376416002fb8759ad4821b4b5029b22658ff802af8f5fde8081e9f77200025f877ce100db2bd30cdd03acea970504c40acb00088b699d7f9112a2b324a00692034c001883b44116a8d69f3d8a02109824752c01b164826160a4887082c2454044af33efc347f61b0091ceec2c889a9985cb39013f3268c3b83c1d498ee201ad2c216de140a38ba650210902401c8ad40df9100b1486890062342980002084d1c025e40864ced2540e9c7ff0159b9356d8d9350b84815023ab056225c24283268076000f1cd142000164663e9c041691c53908000182c940e030210080c0802d2d21220080021c002f0810020218022c1c0d280060420090014910e200004 chunk_12 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((12 <<< 12) ||| idx12)) (evalSliceS ((12 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([700, 805, 917, 1079, 1588, 1651, 1913, 2534, 2671, 2689, 2956, 3019, 3026, 3028, 3450, 3637] : List Nat) := by
      have hgo : ∀ (l : List Nat), l.contains idx12 = true → idx12 ∈ l := by
        intro l; induction l with
        | nil => intro h; simp at h
        | cons x xs ih =>
          intro h
          by_cases hxeq : idx12 = x
          · subst hxeq; exact List.Mem.head _
          · simp only [List.contains, List.elem_cons, beq_false_of_ne hxeq] at h
            exact List.Mem.tail _ (ih h)
      exact hgo _ hhit
    have hrow := List.all_eq_true.mp chunk_12_hits_killed idx12 hmem
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
    rcases hrow with ⟨⟨eidx, eq40, w1, w214, w215⟩, _, ⟨⟨⟨⟨_, hqe⟩, hw1⟩, hw214⟩, hw215⟩⟩
    rw [hqeq, hqe]
    rcases hc with rfl | rfl | rfl
    · exact checkWit100_sound _ w1 hw1 α hα
    · exact checkWit100_sound _ w214 hw214 α hα
    · exact checkWit100_sound _ w215 hw215 α hα

private theorem baseQ_eq_13 : evalListXor B_OUTER.reverse 13 0 = 0x4dd342d000 := by decide
private theorem baseS_eq_13 : evalListXor S_OUTER.reverse 13 0 = 0x5ad2b631bdf02194041d2ef2a4c15f7d0f82e5d9af712f077eef90e59546c0184c86bb6bc18ea5df19421a5539e6a8b55e0115846a2933fc8bb3ea204cddba100b00217b41160fefdad8309df5c5e025088e8951410aa54fe3bd38c98d2cac247ba58fa2df6d0d1ba717deefd9dcc6930a5d9b12ed6c9434802ab8d9314ebe102fbff7672ee96596e61868267fffbe3b41060f2365063e301e60259f010102183bfd4849fb7efb05db27e4e3feabb107712b87840365e851731b084ea66a24284292c1a47b7e7d33b2c24d56fc5a10eb33d4c2911938292d10420702359904607a26f911c074086196da70e90e60c1985ab9ec766000082003d81cb90860c00c := by decide
private theorem chunk_13_0 : checkChunk [311, 361, 369, 937, 1086, 1124, 1232, 1331, 1355, 1411, 1731, 1834, 2107, 2195, 2438, 2951, 3482, 3524, 3650] S_INNER_10 0 0x5ad2b631bdf02194041d2ef2a4c15f7d0f82e5d9af712f077eef90e59546c0184c86bb6bc18ea5df19421a5539e6a8b55e0115846a2933fc8bb3ea204cddba100b00217b41160fefdad8309df5c5e025088e8951410aa54fe3bd38c98d2cac247ba58fa2df6d0d1ba717deefd9dcc6930a5d9b12ed6c9434802ab8d9314ebe102fbff7672ee96596e61868267fffbe3b41060f2365063e301e60259f010102183bfd4849fb7efb05db27e4e3feabb107712b87840365e851731b084ea66a24284292c1a47b7e7d33b2c24d56fc5a10eb33d4c2911938292d10420702359904607a26f911c074086196da70e90e60c1985ab9ec766000082003d81cb90860c00c = true := by decide
private theorem chunk_13_1 : checkChunk [311, 361, 369, 937, 1086, 1124, 1232, 1331, 1355, 1411, 1731, 1834, 2107, 2195, 2438, 2951, 3482, 3524, 3650] S_INNER_10 1 0x10399dd721f483c6560290da3ae926159261302c7c1156fa80229b52040268a4461d850b9e6287036f02831bb1d38ce8de9cc878904820653860a4608418501067b2cebe53e53590ac3f2f2cec3de7daa9a25a668d600145642abe14214450040ac20de0a382b1a4c8b8ffaf076e1fdf258a409d4adb6154902018484088000c1349f9e3edf9678725808394c6858c12d66ee2e81030625080641a7a811000107463fb37a2f2f3d98cc041650f3a0b328604cf104582004450a08000e0c8201840d8fee97f9fc93b8100f62b2e9599544f44b8a3d7d389000c140624525fc8407795156ec16c14610455bd9402410102572980f76196004042f5380016418084 = true := by decide
private theorem chunk_13_2 : checkChunk [311, 361, 369, 937, 1086, 1124, 1232, 1331, 1355, 1411, 1731, 1834, 2107, 2195, 2438, 2951, 3482, 3524, 3650] S_INNER_10 2 0x79a1ada0f99fe31034070c721192d49936e1b8508241a99046f007785c16827c1be9f343a0102170d852b4849a3478b33bc56c6c22e9b0f2df00bc8b1b3062a0054ff1c3b48881aab4023a80ddd8877daaad024de85734480d972a4402285c30585c5b58afed54ee21050732c48bd887a002e46e209f89e63973a63cd4b044302d3da16bd2101a298c602ca4a8f54bd94366685241025288c496385282940a5c2bffb5e98f0d4c2a050d490b775542c5a1650a636bf821895aca19d542950c0452e0e8ff8a628e5e4fbdde525948d1c53e88bf1600205b7af1e7e185cb43c4d82883877ca08e1021efa200d10a20200620d8400680021001a10073441800a080 = true := by decide
private theorem chunk_13_3 : checkChunk [311, 361, 369, 937, 1086, 1124, 1232, 1331, 1355, 1411, 1731, 1834, 2107, 2195, 2438, 2951, 3482, 3524, 3650] S_INNER_10 3 0x334a8646659b41426618b25a8fbaadf1ab026da55121d06db83d0ccfcd522ac01172cd23fffc03acae122dca12015ceebb58b190d888a36b6cd3f2cbd3f588a069fd1e06a67bbbd5c2e52531c42080820b81d17a243d90428a00ac99ae40a010293bd91ad302e8514eaa26721a3901cb8fd53fe187287c86297906ada576fa2c11cbafef110018384ff8c716118f79f0d40e859934340ee85a9207b70285085464610697d68144f652eaec8d86c4f8f0564a42f72d1fc99c7971919b0437083450aad7b28e833a567c7f652f8b87587a4218c524cecbfb57edb1e0a3ac8508f825306b03a1960c217d2dcdac0601e09c2d482c8781941861e02d57fd0621e008 = true := by decide
theorem chunk_13 : checkChunk [311, 361, 369, 937, 1086, 1124, 1232, 1331, 1355, 1411, 1731, 1834, 2107, 2195, 2438, 2951, 3482, 3524, 3650] S_INNER 0 0x5ad2b631bdf02194041d2ef2a4c15f7d0f82e5d9af712f077eef90e59546c0184c86bb6bc18ea5df19421a5539e6a8b55e0115846a2933fc8bb3ea204cddba100b00217b41160fefdad8309df5c5e025088e8951410aa54fe3bd38c98d2cac247ba58fa2df6d0d1ba717deefd9dcc6930a5d9b12ed6c9434802ab8d9314ebe102fbff7672ee96596e61868267fffbe3b41060f2365063e301e60259f010102183bfd4849fb7efb05db27e4e3feabb107712b87840365e851731b084ea66a24284292c1a47b7e7d33b2c24d56fc5a10eb33d4c2911938292d10420702359904607a26f911c074086196da70e90e60c1985ab9ec766000082003d81cb90860c00c = true := by
  have hx0 : (0x5ad2b631bdf02194041d2ef2a4c15f7d0f82e5d9af712f077eef90e59546c0184c86bb6bc18ea5df19421a5539e6a8b55e0115846a2933fc8bb3ea204cddba100b00217b41160fefdad8309df5c5e025088e8951410aa54fe3bd38c98d2cac247ba58fa2df6d0d1ba717deefd9dcc6930a5d9b12ed6c9434802ab8d9314ebe102fbff7672ee96596e61868267fffbe3b41060f2365063e301e60259f010102183bfd4849fb7efb05db27e4e3feabb107712b87840365e851731b084ea66a24284292c1a47b7e7d33b2c24d56fc5a10eb33d4c2911938292d10420702359904607a26f911c074086196da70e90e60c1985ab9ec766000082003d81cb90860c00c ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x79a1ada0f99fe31034070c721192d49936e1b8508241a99046f007785c16827c1be9f343a0102170d852b4849a3478b33bc56c6c22e9b0f2df00bc8b1b3062a0054ff1c3b48881aab4023a80ddd8877daaad024de85734480d972a4402285c30585c5b58afed54ee21050732c48bd887a002e46e209f89e63973a63cd4b044302d3da16bd2101a298c602ca4a8f54bd94366685241025288c496385282940a5c2bffb5e98f0d4c2a050d490b775542c5a1650a636bf821895aca19d542950c0452e0e8ff8a628e5e4fbdde525948d1c53e88bf1600205b7af1e7e185cb43c4d82883877ca08e1021efa200d10a20200620d8400680021001a10073441800a080 := by decide
  have hx1 : (0x5ad2b631bdf02194041d2ef2a4c15f7d0f82e5d9af712f077eef90e59546c0184c86bb6bc18ea5df19421a5539e6a8b55e0115846a2933fc8bb3ea204cddba100b00217b41160fefdad8309df5c5e025088e8951410aa54fe3bd38c98d2cac247ba58fa2df6d0d1ba717deefd9dcc6930a5d9b12ed6c9434802ab8d9314ebe102fbff7672ee96596e61868267fffbe3b41060f2365063e301e60259f010102183bfd4849fb7efb05db27e4e3feabb107712b87840365e851731b084ea66a24284292c1a47b7e7d33b2c24d56fc5a10eb33d4c2911938292d10420702359904607a26f911c074086196da70e90e60c1985ab9ec766000082003d81cb90860c00c ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x10399dd721f483c6560290da3ae926159261302c7c1156fa80229b52040268a4461d850b9e6287036f02831bb1d38ce8de9cc878904820653860a4608418501067b2cebe53e53590ac3f2f2cec3de7daa9a25a668d600145642abe14214450040ac20de0a382b1a4c8b8ffaf076e1fdf258a409d4adb6154902018484088000c1349f9e3edf9678725808394c6858c12d66ee2e81030625080641a7a811000107463fb37a2f2f3d98cc041650f3a0b328604cf104582004450a08000e0c8201840d8fee97f9fc93b8100f62b2e9599544f44b8a3d7d389000c140624525fc8407795156ec16c14610455bd9402410102572980f76196004042f5380016418084 := by decide
  have hx2 : (0x79a1ada0f99fe31034070c721192d49936e1b8508241a99046f007785c16827c1be9f343a0102170d852b4849a3478b33bc56c6c22e9b0f2df00bc8b1b3062a0054ff1c3b48881aab4023a80ddd8877daaad024de85734480d972a4402285c30585c5b58afed54ee21050732c48bd887a002e46e209f89e63973a63cd4b044302d3da16bd2101a298c602ca4a8f54bd94366685241025288c496385282940a5c2bffb5e98f0d4c2a050d490b775542c5a1650a636bf821895aca19d542950c0452e0e8ff8a628e5e4fbdde525948d1c53e88bf1600205b7af1e7e185cb43c4d82883877ca08e1021efa200d10a20200620d8400680021001a10073441800a080 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x334a8646659b41426618b25a8fbaadf1ab026da55121d06db83d0ccfcd522ac01172cd23fffc03acae122dca12015ceebb58b190d888a36b6cd3f2cbd3f588a069fd1e06a67bbbd5c2e52531c42080820b81d17a243d90428a00ac99ae40a010293bd91ad302e8514eaa26721a3901cb8fd53fe187287c86297906ada576fa2c11cbafef110018384ff8c716118f79f0d40e859934340ee85a9207b70285085464610697d68144f652eaec8d86c4f8f0564a42f72d1fc99c7971919b0437083450aad7b28e833a567c7f652f8b87587a4218c524cecbfb57edb1e0a3ac8508f825306b03a1960c217d2dcdac0601e09c2d482c8781941861e02d57fd0621e008 := by decide
  have h01 : checkChunk [311, 361, 369, 937, 1086, 1124, 1232, 1331, 1355, 1411, 1731, 1834, 2107, 2195, 2438, 2951, 3482, 3524, 3650] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x5ad2b631bdf02194041d2ef2a4c15f7d0f82e5d9af712f077eef90e59546c0184c86bb6bc18ea5df19421a5539e6a8b55e0115846a2933fc8bb3ea204cddba100b00217b41160fefdad8309df5c5e025088e8951410aa54fe3bd38c98d2cac247ba58fa2df6d0d1ba717deefd9dcc6930a5d9b12ed6c9434802ab8d9314ebe102fbff7672ee96596e61868267fffbe3b41060f2365063e301e60259f010102183bfd4849fb7efb05db27e4e3feabb107712b87840365e851731b084ea66a24284292c1a47b7e7d33b2c24d56fc5a10eb33d4c2911938292d10420702359904607a26f911c074086196da70e90e60c1985ab9ec766000082003d81cb90860c00c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_13_0, by rw [hx1]; exact chunk_13_1⟩
  have h23 : checkChunk [311, 361, 369, 937, 1086, 1124, 1232, 1331, 1355, 1411, 1731, 1834, 2107, 2195, 2438, 2951, 3482, 3524, 3650] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x79a1ada0f99fe31034070c721192d49936e1b8508241a99046f007785c16827c1be9f343a0102170d852b4849a3478b33bc56c6c22e9b0f2df00bc8b1b3062a0054ff1c3b48881aab4023a80ddd8877daaad024de85734480d972a4402285c30585c5b58afed54ee21050732c48bd887a002e46e209f89e63973a63cd4b044302d3da16bd2101a298c602ca4a8f54bd94366685241025288c496385282940a5c2bffb5e98f0d4c2a050d490b775542c5a1650a636bf821895aca19d542950c0452e0e8ff8a628e5e4fbdde525948d1c53e88bf1600205b7af1e7e185cb43c4d82883877ca08e1021efa200d10a20200620d8400680021001a10073441800a080 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_13_2, by rw [hx2]; exact chunk_13_3⟩
  change checkChunk [311, 361, 369, 937, 1086, 1124, 1232, 1331, 1355, 1411, 1731, 1834, 2107, 2195, 2438, 2951, 3482, 3524, 3650] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x5ad2b631bdf02194041d2ef2a4c15f7d0f82e5d9af712f077eef90e59546c0184c86bb6bc18ea5df19421a5539e6a8b55e0115846a2933fc8bb3ea204cddba100b00217b41160fefdad8309df5c5e025088e8951410aa54fe3bd38c98d2cac247ba58fa2df6d0d1ba717deefd9dcc6930a5d9b12ed6c9434802ab8d9314ebe102fbff7672ee96596e61868267fffbe3b41060f2365063e301e60259f010102183bfd4849fb7efb05db27e4e3feabb107712b87840365e851731b084ea66a24284292c1a47b7e7d33b2c24d56fc5a10eb33d4c2911938292d10420702359904607a26f911c074086196da70e90e60c1985ab9ec766000082003d81cb90860c00c = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_13_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (311, 0x8e3162dec8, [0, 3, 13, 34, 27, 29, 14, 22, 82, 65, 52, 54], [0, 3, 13, 34, 14, 22, 66, 52, 54, 65, 27], [0, 3, 13, 34, 27, 29, 14, 78, 52, 54, 22, 75]),
  (361, 0x6b4f96d968, [0, 1, 5, 25, 43, 66, 58], [0, 1, 5, 25, 43, 66, 58], [0, 1, 5, 25, 43, 66, 58]),
  (369, 0x7280c0d8e8, [0, 8, 12, 15, 51, 31, 14, 72, 29, 46, 24, 33], [0, 8, 12, 68, 14, 64, 72, 44, 46, 80, 29, 58], [0, 8, 12, 15, 51, 31, 14, 64, 46, 41, 80, 29, 27]),
  (937, 0x956ae0d95c, [0, 1, 4, 33, 7, 9, 58, 25, 66, 43], [0, 1, 4, 33, 7, 9, 83, 66, 25, 82, 15, 43], [0, 1, 4, 61, 41, 7, 58, 25, 66, 43]),
  (1086, 0x865014d7c2, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (1124, 0xfc4915d262, [0, 1, 4, 8, 30, 19, 48, 63, 44, 58, 59, 28, 33], [0, 1, 4, 8, 30, 19, 21, 48, 63, 24, 44, 79, 28], [0, 1, 4, 8, 30, 19, 38, 72, 79, 40, 58, 28, 44, 14]),
  (1232, 0xb922e6d0b2, [0, 1, 3, 18, 33, 41, 61], [0, 1, 3, 18, 33, 41, 61], [0, 1, 3, 18, 33, 41, 61]),
  (1331, 0xd85904dcca, [0, 1, 9, 63, 78, 14, 20, 56, 57, 17], [0, 1, 9, 63, 78, 14, 20, 56, 57, 17], [0, 1, 9, 63, 78, 14, 20, 56, 57, 17]),
  (1355, 0x266463dd2a, [0, 2, 4, 15, 5, 71, 29, 40, 27, 34], [0, 2, 4, 15, 5, 71, 29, 40, 27, 34], [0, 2, 4, 15, 5, 71, 29, 40, 27, 34]),
  (1411, 0x25502dc1a, [0, 2, 3, 17, 34, 68, 51], [0, 2, 3, 17, 34, 68, 51], [0, 2, 3, 17, 34, 68, 51]),
  (1731, 0x6d79b0dc36, [0, 3, 7, 25, 34, 45, 51, 17, 68], [0, 3, 7, 25, 34, 45, 51, 17, 68], [0, 3, 7, 25, 34, 45, 51, 17, 68]),
  (1834, 0x9c7774d54e, [0, 1, 4, 8, 30, 7, 55, 21, 78, 67, 13, 22, 51], [0, 1, 4, 8, 30, 7, 55, 21, 78, 67, 13, 22, 51], [0, 1, 4, 8, 30, 7, 55, 21, 78, 67, 13, 22, 51]),
  (2107, 0xd31d41ddc1, [0, 6, 7, 36, 82, 9, 11, 14, 48, 63, 54], [0, 6, 7, 36, 82, 9, 11, 14, 48, 63, 54], [0, 6, 7, 36, 82, 9, 11, 14, 48, 63, 54]),
  (2195, 0x10de11dc91, [0, 2, 4, 63, 9, 15, 5, 68, 17, 51, 34], [0, 2, 4, 63, 9, 15, 7, 67, 5, 36, 79, 17, 48, 68], [0, 2, 4, 63, 9, 7, 14, 15, 5, 53, 17, 33, 51, 48]),
  (2438, 0x571857d619, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (2951, 0xaf971de1d, [0, 4, 10, 57, 29, 48, 12, 15, 51, 52], [0, 4, 10, 57, 29, 48, 12, 15, 51, 52], [0, 4, 10, 57, 29, 48, 12, 15, 51, 52]),
  (3482, 0x18bf67d59b, [0, 1, 7, 47, 9, 18, 45, 14, 49, 60, 22, 54], [0, 1, 7, 47, 9, 17, 49, 55, 22, 54, 60], [0, 1, 7, 47, 9, 17, 43, 60, 22, 49, 54]),
  (3524, 0xfdc193d23b, [0, 2, 5, 24, 14, 22, 82, 48, 70, 51, 18, 44, 38], [0, 2, 5, 24, 14, 22, 82, 48, 58, 41, 28, 44, 64], [0, 2, 5, 33, 14, 40, 34, 80, 70, 18, 22, 58, 44, 36]),
  (3650, 0xb9ce93d427, [0, 2, 4, 9, 73, 6, 36, 40, 27, 58, 81, 16], [0, 2, 4, 9, 73, 67, 6, 55, 81, 11, 56, 58, 25], [0, 2, 4, 9, 73, 67, 6, 19, 69, 66, 81, 40, 56]),
]
private theorem chunk_13_hits_killed :
    ([311, 361, 369, 937, 1086, 1124, 1232, 1331, 1355, 1411, 1731, 1834, 2107, 2195, 2438, 2951, 3482, 3524, 3650]).all (fun idx12 =>
      chunk_13_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x4dd342d000 == e.2.1) &&
        checkWit100 (scaleQ40 1 e.2.1) e.2.2.1 &&
        checkWit100 (scaleQ40 214 e.2.1) e.2.2.2.1 &&
        checkWit100 (scaleQ40 215 e.2.1) e.2.2.2.2)) = true := by
  decide

private theorem chunk_13_kill (idx12 c_sc α : Nat)
    (h12 : idx12 < 4096) (hc : c_sc = 1 ∨ c_sc = 214 ∨ c_sc = 215) (hα : α < 256)
    (hm0 : M0_q40_100 (evalSliceQ ((13 <<< 12) ||| idx12)) ≥ 39) :
    ∃ k, k < 85 ∧ PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ ((13 <<< 12) ||| idx12))) α (mu85 k) = 0 := by
  have hfull : ((13 <<< 12) ||| idx12) >>> 12 = 13 ∧ ((13 <<< 12) ||| idx12) &&& 0xfff = idx12 := by
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : 12 ≤ 12 + i := by omega
      have hsub : 12 + i - 12 = i := by omega
      have hlt : idx12.testBit (12 + i) = false := by
        apply Nat.testBit_lt_two_pow
        have : 4096 ≤ 2 ^ (12 + i) := by
          calc (4096 : Nat) = 2 ^ 12 := rfl
            _ ≤ 2 ^ (12 + i) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hge, hsub, hlt]
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h12i : i < 12
      · have hf : ¬(12 ≤ i) := by omega
        have hff : (0xfff : Nat).testBit i = true := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        simp [hf, hff]
      · have hff : (0xfff : Nat).testBit i = false := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        have hlt : idx12.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have : 4096 ≤ 2 ^ i := by
            calc (4096 : Nat) = 2 ^ 12 := rfl
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hff, hlt]
  have hqeq : evalSliceQ ((13 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x4dd342d000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 13 = 13 from rfl, baseQ_eq_13]
  have hseq : evalSliceS ((13 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x5ad2b631bdf02194041d2ef2a4c15f7d0f82e5d9af712f077eef90e59546c0184c86bb6bc18ea5df19421a5539e6a8b55e0115846a2933fc8bb3ea204cddba100b00217b41160fefdad8309df5c5e025088e8951410aa54fe3bd38c98d2cac247ba58fa2df6d0d1ba717deefd9dcc6930a5d9b12ed6c9434802ab8d9314ebe102fbff7672ee96596e61868267fffbe3b41060f2365063e301e60259f010102183bfd4849fb7efb05db27e4e3feabb107712b87840365e851731b084ea66a24284292c1a47b7e7d33b2c24d56fc5a10eb33d4c2911938292d10420702359904607a26f911c074086196da70e90e60c1985ab9ec766000082003d81cb90860c00c := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 13 = 13 from rfl, baseS_eq_13]
  have hcc := checkChunk_spec [311, 361, 369, 937, 1086, 1124, 1232, 1331, 1355, 1411, 1731, 1834, 2107, 2195, 2438, 2951, 3482, 3524, 3650] S_INNER 0 0x5ad2b631bdf02194041d2ef2a4c15f7d0f82e5d9af712f077eef90e59546c0184c86bb6bc18ea5df19421a5539e6a8b55e0115846a2933fc8bb3ea204cddba100b00217b41160fefdad8309df5c5e025088e8951410aa54fe3bd38c98d2cac247ba58fa2df6d0d1ba717deefd9dcc6930a5d9b12ed6c9434802ab8d9314ebe102fbff7672ee96596e61868267fffbe3b41060f2365063e301e60259f010102183bfd4849fb7efb05db27e4e3feabb107712b87840365e851731b084ea66a24284292c1a47b7e7d33b2c24d56fc5a10eb33d4c2911938292d10420702359904607a26f911c074086196da70e90e60c1985ab9ec766000082003d81cb90860c00c chunk_13 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((13 <<< 12) ||| idx12)) (evalSliceS ((13 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([311, 361, 369, 937, 1086, 1124, 1232, 1331, 1355, 1411, 1731, 1834, 2107, 2195, 2438, 2951, 3482, 3524, 3650] : List Nat) := by
      have hgo : ∀ (l : List Nat), l.contains idx12 = true → idx12 ∈ l := by
        intro l; induction l with
        | nil => intro h; simp at h
        | cons x xs ih =>
          intro h
          by_cases hxeq : idx12 = x
          · subst hxeq; exact List.Mem.head _
          · simp only [List.contains, List.elem_cons, beq_false_of_ne hxeq] at h
            exact List.Mem.tail _ (ih h)
      exact hgo _ hhit
    have hrow := List.all_eq_true.mp chunk_13_hits_killed idx12 hmem
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
    rcases hrow with ⟨⟨eidx, eq40, w1, w214, w215⟩, _, ⟨⟨⟨⟨_, hqe⟩, hw1⟩, hw214⟩, hw215⟩⟩
    rw [hqeq, hqe]
    rcases hc with rfl | rfl | rfl
    · exact checkWit100_sound _ w1 hw1 α hα
    · exact checkWit100_sound _ w214 hw214 α hα
    · exact checkWit100_sound _ w215 hw215 α hα

private theorem baseQ_eq_14 : evalListXor B_OUTER.reverse 14 0 = 0x2496a1e000 := by decide
private theorem baseS_eq_14 : evalListXor S_OUTER.reverse 14 0 = 0x2d7c0e742e9e4528049fc9b8856a78c12d8b508f2753189aa276848b2b53420c770b4884747138bd423f61a0521c5626ce55c8f8e0401d07a0234b2230ebb8d013587a7c0265b60027dd8a19fc20917ba9da4c1e6eb28667c70035812b2c50347c50eff1269ac8412b1db646fe4c87d9a6478ead49edbfd690219856f5d0ba8c0325f9ebc98fe19816bf24af3bf7fbbb6d405cc860a52cf4862038ff881102803871fd01eb90f534c9b7e653ce91560d8130836c07bf934140933040e64e506055b7c099ed161ab3a04a2d3ee99261be271449b60e9383a29c1a054054d810a852217e65816406613aa758c28c40e11a5a72ac6381800600c32d08129060409c := by decide
private theorem chunk_14_0 : checkChunk [186, 1012, 1415, 1585, 2716, 2823, 3034, 3049, 3642] S_INNER_10 0 0x2d7c0e742e9e4528049fc9b8856a78c12d8b508f2753189aa276848b2b53420c770b4884747138bd423f61a0521c5626ce55c8f8e0401d07a0234b2230ebb8d013587a7c0265b60027dd8a19fc20917ba9da4c1e6eb28667c70035812b2c50347c50eff1269ac8412b1db646fe4c87d9a6478ead49edbfd690219856f5d0ba8c0325f9ebc98fe19816bf24af3bf7fbbb6d405cc860a52cf4862038ff881102803871fd01eb90f534c9b7e653ce91560d8130836c07bf934140933040e64e506055b7c099ed161ab3a04a2d3ee99261be271449b60e9383a29c1a054054d810a852217e65816406613aa758c28c40e11a5a72ac6381800600c32d08129060409c = true := by decide
private theorem chunk_14_1 : checkChunk [186, 1012, 1415, 1585, 2716, 2823, 3034, 3049, 3642] S_INNER_10 1 0x67972592b29ae77a568077901b4201a9b068857af43361675cbb8f3cba17eab07d9076e42b9d1a61347ff8eeda29727b4ec815041a210e9e13f00562f82e52d07fea95b910968c7f513a95a8e5d8968408f69f29a2d8226d4097b35c8744ac140d376db35a7574fe44b2970620fe5e9589905522ee5a4ab6802b38c7841604903fd3f76f0a9fe389d527cf1d828dc992fa28b103159370941824071a0800008877ef4e7fb21cfde89e5043d53f00ec38761fcbf841587b546328b80ea0ec545057fdffd4e9f7aebb938896433b5de8015b843384c078238f804c0466331edc885f92921a807c1a61a82895bf8061218057e2c0e280160e6082002cab8e410014 = true := by decide
private theorem chunk_14_2 : checkChunk [186, 1012, 1415, 1585, 2716, 2823, 3034, 3049, 3642] S_INNER_10 2 0xe0f15e56af187ac3485eb383039f32514e80d060a639e0d9a691316e2030068206400ac15efbc12832fcf71f1ce8620ab91b110a8809e09f4901d89670660601d17aac4f7fb384549078004d43df6230bf9c702c7ef1760292a270ca428a0205fa93b0b561a91b4ad0f6f9be31b99cd0c18f1d1841ea204297886b3102e40ac01a7afe735769e277cc7602decfd0e596f203bb944a1404c5cd625320b840ac4287300a19fe3421b179d4bbb476fa5cf517e0e8b6f225a99694221db02b1784c45c5e9c21c0ae9de5d35be3a4c80a0902a483431178bf1f57dbfe3c7aa02d01000840008e19e1e2143df28fa880000842013001361821e2161f567ef80002010 = true := by decide
private theorem chunk_14_3 : checkChunk [186, 1012, 1415, 1585, 2716, 2823, 3034, 3049, 3642] S_INNER_10 3 0x44e43e03f6f525fe669a5510ae118a4d890bd8f3d903e7f064a418a17347a8d42aff3ecc4a039ecef56f563f79fba27d2b0c6cec52e18d90474353c9afc38a6071a54501e508023a3fe09fb5cdc5f1dcaad514350b85b36aaebda1d108405c002eceb9492af52d0bc2a04edb3da9408123cf2a5e23a957643972262261e8feb03d51a163f6669c36bf5f8b9f55873c70f848d67231971c2cc2d21ad78b9508cc67edb3dfc66f4ac7407aee3db6fe1ffaa651461f29c5b28c4af9a99544137c7c478fd68f18eb5dd66ef705479e4f292f56d84e03d96051d861e9e2e1cdc41c300d37ec77e0860221d150e5878421c01e2d836c926014164120d843569e216098 = true := by decide
theorem chunk_14 : checkChunk [186, 1012, 1415, 1585, 2716, 2823, 3034, 3049, 3642] S_INNER 0 0x2d7c0e742e9e4528049fc9b8856a78c12d8b508f2753189aa276848b2b53420c770b4884747138bd423f61a0521c5626ce55c8f8e0401d07a0234b2230ebb8d013587a7c0265b60027dd8a19fc20917ba9da4c1e6eb28667c70035812b2c50347c50eff1269ac8412b1db646fe4c87d9a6478ead49edbfd690219856f5d0ba8c0325f9ebc98fe19816bf24af3bf7fbbb6d405cc860a52cf4862038ff881102803871fd01eb90f534c9b7e653ce91560d8130836c07bf934140933040e64e506055b7c099ed161ab3a04a2d3ee99261be271449b60e9383a29c1a054054d810a852217e65816406613aa758c28c40e11a5a72ac6381800600c32d08129060409c = true := by
  have hx0 : (0x2d7c0e742e9e4528049fc9b8856a78c12d8b508f2753189aa276848b2b53420c770b4884747138bd423f61a0521c5626ce55c8f8e0401d07a0234b2230ebb8d013587a7c0265b60027dd8a19fc20917ba9da4c1e6eb28667c70035812b2c50347c50eff1269ac8412b1db646fe4c87d9a6478ead49edbfd690219856f5d0ba8c0325f9ebc98fe19816bf24af3bf7fbbb6d405cc860a52cf4862038ff881102803871fd01eb90f534c9b7e653ce91560d8130836c07bf934140933040e64e506055b7c099ed161ab3a04a2d3ee99261be271449b60e9383a29c1a054054d810a852217e65816406613aa758c28c40e11a5a72ac6381800600c32d08129060409c ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0xe0f15e56af187ac3485eb383039f32514e80d060a639e0d9a691316e2030068206400ac15efbc12832fcf71f1ce8620ab91b110a8809e09f4901d89670660601d17aac4f7fb384549078004d43df6230bf9c702c7ef1760292a270ca428a0205fa93b0b561a91b4ad0f6f9be31b99cd0c18f1d1841ea204297886b3102e40ac01a7afe735769e277cc7602decfd0e596f203bb944a1404c5cd625320b840ac4287300a19fe3421b179d4bbb476fa5cf517e0e8b6f225a99694221db02b1784c45c5e9c21c0ae9de5d35be3a4c80a0902a483431178bf1f57dbfe3c7aa02d01000840008e19e1e2143df28fa880000842013001361821e2161f567ef80002010 := by decide
  have hx1 : (0x2d7c0e742e9e4528049fc9b8856a78c12d8b508f2753189aa276848b2b53420c770b4884747138bd423f61a0521c5626ce55c8f8e0401d07a0234b2230ebb8d013587a7c0265b60027dd8a19fc20917ba9da4c1e6eb28667c70035812b2c50347c50eff1269ac8412b1db646fe4c87d9a6478ead49edbfd690219856f5d0ba8c0325f9ebc98fe19816bf24af3bf7fbbb6d405cc860a52cf4862038ff881102803871fd01eb90f534c9b7e653ce91560d8130836c07bf934140933040e64e506055b7c099ed161ab3a04a2d3ee99261be271449b60e9383a29c1a054054d810a852217e65816406613aa758c28c40e11a5a72ac6381800600c32d08129060409c ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x67972592b29ae77a568077901b4201a9b068857af43361675cbb8f3cba17eab07d9076e42b9d1a61347ff8eeda29727b4ec815041a210e9e13f00562f82e52d07fea95b910968c7f513a95a8e5d8968408f69f29a2d8226d4097b35c8744ac140d376db35a7574fe44b2970620fe5e9589905522ee5a4ab6802b38c7841604903fd3f76f0a9fe389d527cf1d828dc992fa28b103159370941824071a0800008877ef4e7fb21cfde89e5043d53f00ec38761fcbf841587b546328b80ea0ec545057fdffd4e9f7aebb938896433b5de8015b843384c078238f804c0466331edc885f92921a807c1a61a82895bf8061218057e2c0e280160e6082002cab8e410014 := by decide
  have hx2 : (0xe0f15e56af187ac3485eb383039f32514e80d060a639e0d9a691316e2030068206400ac15efbc12832fcf71f1ce8620ab91b110a8809e09f4901d89670660601d17aac4f7fb384549078004d43df6230bf9c702c7ef1760292a270ca428a0205fa93b0b561a91b4ad0f6f9be31b99cd0c18f1d1841ea204297886b3102e40ac01a7afe735769e277cc7602decfd0e596f203bb944a1404c5cd625320b840ac4287300a19fe3421b179d4bbb476fa5cf517e0e8b6f225a99694221db02b1784c45c5e9c21c0ae9de5d35be3a4c80a0902a483431178bf1f57dbfe3c7aa02d01000840008e19e1e2143df28fa880000842013001361821e2161f567ef80002010 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x44e43e03f6f525fe669a5510ae118a4d890bd8f3d903e7f064a418a17347a8d42aff3ecc4a039ecef56f563f79fba27d2b0c6cec52e18d90474353c9afc38a6071a54501e508023a3fe09fb5cdc5f1dcaad514350b85b36aaebda1d108405c002eceb9492af52d0bc2a04edb3da9408123cf2a5e23a957643972262261e8feb03d51a163f6669c36bf5f8b9f55873c70f848d67231971c2cc2d21ad78b9508cc67edb3dfc66f4ac7407aee3db6fe1ffaa651461f29c5b28c4af9a99544137c7c478fd68f18eb5dd66ef705479e4f292f56d84e03d96051d861e9e2e1cdc41c300d37ec77e0860221d150e5878421c01e2d836c926014164120d843569e216098 := by decide
  have h01 : checkChunk [186, 1012, 1415, 1585, 2716, 2823, 3034, 3049, 3642] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x2d7c0e742e9e4528049fc9b8856a78c12d8b508f2753189aa276848b2b53420c770b4884747138bd423f61a0521c5626ce55c8f8e0401d07a0234b2230ebb8d013587a7c0265b60027dd8a19fc20917ba9da4c1e6eb28667c70035812b2c50347c50eff1269ac8412b1db646fe4c87d9a6478ead49edbfd690219856f5d0ba8c0325f9ebc98fe19816bf24af3bf7fbbb6d405cc860a52cf4862038ff881102803871fd01eb90f534c9b7e653ce91560d8130836c07bf934140933040e64e506055b7c099ed161ab3a04a2d3ee99261be271449b60e9383a29c1a054054d810a852217e65816406613aa758c28c40e11a5a72ac6381800600c32d08129060409c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_14_0, by rw [hx1]; exact chunk_14_1⟩
  have h23 : checkChunk [186, 1012, 1415, 1585, 2716, 2823, 3034, 3049, 3642] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0xe0f15e56af187ac3485eb383039f32514e80d060a639e0d9a691316e2030068206400ac15efbc12832fcf71f1ce8620ab91b110a8809e09f4901d89670660601d17aac4f7fb384549078004d43df6230bf9c702c7ef1760292a270ca428a0205fa93b0b561a91b4ad0f6f9be31b99cd0c18f1d1841ea204297886b3102e40ac01a7afe735769e277cc7602decfd0e596f203bb944a1404c5cd625320b840ac4287300a19fe3421b179d4bbb476fa5cf517e0e8b6f225a99694221db02b1784c45c5e9c21c0ae9de5d35be3a4c80a0902a483431178bf1f57dbfe3c7aa02d01000840008e19e1e2143df28fa880000842013001361821e2161f567ef80002010 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_14_2, by rw [hx2]; exact chunk_14_3⟩
  change checkChunk [186, 1012, 1415, 1585, 2716, 2823, 3034, 3049, 3642] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x2d7c0e742e9e4528049fc9b8856a78c12d8b508f2753189aa276848b2b53420c770b4884747138bd423f61a0521c5626ce55c8f8e0401d07a0234b2230ebb8d013587a7c0265b60027dd8a19fc20917ba9da4c1e6eb28667c70035812b2c50347c50eff1269ac8412b1db646fe4c87d9a6478ead49edbfd690219856f5d0ba8c0325f9ebc98fe19816bf24af3bf7fbbb6d405cc860a52cf4862038ff881102803871fd01eb90f534c9b7e653ce91560d8130836c07bf934140933040e64e506055b7c099ed161ab3a04a2d3ee99261be271449b60e9383a29c1a054054d810a852217e65816406613aa758c28c40e11a5a72ac6381800600c32d08129060409c = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_14_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (186, 0x6eef81e5d0, [0, 1, 4, 61, 41, 7, 58, 21, 80, 68, 54], [0, 1, 4, 18, 7, 9, 10, 28, 68, 51, 80, 54, 21], [0, 1, 4, 18, 7, 21, 58, 68, 54, 80]),
  (1012, 0xed1e0e2fc, [0, 1, 4, 61, 41, 16, 72, 21, 38, 55], [0, 1, 4, 18, 16, 21, 72, 38, 55], [0, 1, 4, 18, 16, 22, 38, 21, 55, 72]),
  (1415, 0xf47714ee1a, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
  (1585, 0xbde602e8c6, [0, 1, 4, 8, 30, 5, 12, 66, 23, 25, 64, 14], [0, 1, 4, 8, 30, 5, 12, 66, 23, 25, 14, 13, 32], [0, 1, 4, 8, 30, 5, 12, 66, 23, 25, 14, 13, 32]),
  (2716, 0x2b6807e395, [0, 4, 5, 51, 10, 57, 23, 69, 73, 40, 58, 16, 21], [0, 4, 5, 68, 14, 34, 10, 38, 21, 37, 58, 73, 16, 70], [0, 4, 5, 51, 10, 57, 23, 29, 40, 58, 48, 16, 73]),
  (2823, 0xb42e82ee0d, [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58]),
  (3034, 0x914271e5bd, [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80]),
  (3049, 0x8b5c70e97d, [0, 1, 3, 18, 52, 39, 4, 8, 30], [0, 1, 3, 18, 52, 39, 4, 8, 30], [0, 1, 3, 18, 52, 39, 4, 8, 30]),
  (3642, 0x2eb617e5c7, [0, 4, 8, 12, 15, 48, 36, 58, 79, 54, 68, 80], [0, 4, 8, 12, 24, 25, 14, 68, 51, 54, 80, 58], [0, 4, 8, 12, 15, 25, 14, 29, 80, 54, 58, 31]),
]
private theorem chunk_14_hits_killed :
    ([186, 1012, 1415, 1585, 2716, 2823, 3034, 3049, 3642]).all (fun idx12 =>
      chunk_14_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x2496a1e000 == e.2.1) &&
        checkWit100 (scaleQ40 1 e.2.1) e.2.2.1 &&
        checkWit100 (scaleQ40 214 e.2.1) e.2.2.2.1 &&
        checkWit100 (scaleQ40 215 e.2.1) e.2.2.2.2)) = true := by
  decide

private theorem chunk_14_kill (idx12 c_sc α : Nat)
    (h12 : idx12 < 4096) (hc : c_sc = 1 ∨ c_sc = 214 ∨ c_sc = 215) (hα : α < 256)
    (hm0 : M0_q40_100 (evalSliceQ ((14 <<< 12) ||| idx12)) ≥ 39) :
    ∃ k, k < 85 ∧ PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ ((14 <<< 12) ||| idx12))) α (mu85 k) = 0 := by
  have hfull : ((14 <<< 12) ||| idx12) >>> 12 = 14 ∧ ((14 <<< 12) ||| idx12) &&& 0xfff = idx12 := by
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : 12 ≤ 12 + i := by omega
      have hsub : 12 + i - 12 = i := by omega
      have hlt : idx12.testBit (12 + i) = false := by
        apply Nat.testBit_lt_two_pow
        have : 4096 ≤ 2 ^ (12 + i) := by
          calc (4096 : Nat) = 2 ^ 12 := rfl
            _ ≤ 2 ^ (12 + i) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hge, hsub, hlt]
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h12i : i < 12
      · have hf : ¬(12 ≤ i) := by omega
        have hff : (0xfff : Nat).testBit i = true := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        simp [hf, hff]
      · have hff : (0xfff : Nat).testBit i = false := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        have hlt : idx12.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have : 4096 ≤ 2 ^ i := by
            calc (4096 : Nat) = 2 ^ 12 := rfl
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hff, hlt]
  have hqeq : evalSliceQ ((14 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x2496a1e000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 14 = 14 from rfl, baseQ_eq_14]
  have hseq : evalSliceS ((14 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x2d7c0e742e9e4528049fc9b8856a78c12d8b508f2753189aa276848b2b53420c770b4884747138bd423f61a0521c5626ce55c8f8e0401d07a0234b2230ebb8d013587a7c0265b60027dd8a19fc20917ba9da4c1e6eb28667c70035812b2c50347c50eff1269ac8412b1db646fe4c87d9a6478ead49edbfd690219856f5d0ba8c0325f9ebc98fe19816bf24af3bf7fbbb6d405cc860a52cf4862038ff881102803871fd01eb90f534c9b7e653ce91560d8130836c07bf934140933040e64e506055b7c099ed161ab3a04a2d3ee99261be271449b60e9383a29c1a054054d810a852217e65816406613aa758c28c40e11a5a72ac6381800600c32d08129060409c := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 14 = 14 from rfl, baseS_eq_14]
  have hcc := checkChunk_spec [186, 1012, 1415, 1585, 2716, 2823, 3034, 3049, 3642] S_INNER 0 0x2d7c0e742e9e4528049fc9b8856a78c12d8b508f2753189aa276848b2b53420c770b4884747138bd423f61a0521c5626ce55c8f8e0401d07a0234b2230ebb8d013587a7c0265b60027dd8a19fc20917ba9da4c1e6eb28667c70035812b2c50347c50eff1269ac8412b1db646fe4c87d9a6478ead49edbfd690219856f5d0ba8c0325f9ebc98fe19816bf24af3bf7fbbb6d405cc860a52cf4862038ff881102803871fd01eb90f534c9b7e653ce91560d8130836c07bf934140933040e64e506055b7c099ed161ab3a04a2d3ee99261be271449b60e9383a29c1a054054d810a852217e65816406613aa758c28c40e11a5a72ac6381800600c32d08129060409c chunk_14 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((14 <<< 12) ||| idx12)) (evalSliceS ((14 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([186, 1012, 1415, 1585, 2716, 2823, 3034, 3049, 3642] : List Nat) := by
      have hgo : ∀ (l : List Nat), l.contains idx12 = true → idx12 ∈ l := by
        intro l; induction l with
        | nil => intro h; simp at h
        | cons x xs ih =>
          intro h
          by_cases hxeq : idx12 = x
          · subst hxeq; exact List.Mem.head _
          · simp only [List.contains, List.elem_cons, beq_false_of_ne hxeq] at h
            exact List.Mem.tail _ (ih h)
      exact hgo _ hhit
    have hrow := List.all_eq_true.mp chunk_14_hits_killed idx12 hmem
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
    rcases hrow with ⟨⟨eidx, eq40, w1, w214, w215⟩, _, ⟨⟨⟨⟨_, hqe⟩, hw1⟩, hw214⟩, hw215⟩⟩
    rw [hqeq, hqe]
    rcases hc with rfl | rfl | rfl
    · exact checkWit100_sound _ w1 hw1 α hα
    · exact checkWit100_sound _ w214 hw214 α hα
    · exact checkWit100_sound _ w215 hw215 α hα

private theorem baseQ_eq_15 : evalListXor B_OUTER.reverse 15 0 = 0xb9ecd2f000 := by decide
private theorem baseS_eq_15 : evalListXor S_OUTER.reverse 15 0 = 0x150a8f21856e4b04751833c83ae07795902feda90808cf6821711c702162a2141e758421a5f22fdf6bb0abcfa5538ec3dc1471cc8ae19862fc69b028570448c071786fc742fb82abec6f37edfa3dd17fa8d6821defa3356002ab07002108d03453f12aa0c70bf125edba61b5c95289c30582490c3492d8c49c30a34e1006eabc3648cc9a39728e364ac24e99d42c444881068c7a05125aac08463e22111002904e90b716506842dc37d0eb77cf3bbeb3c576897b5462330531b2885862785060254d065d9699aa943288762e7621b1147ddcd8b797abb2a318560140714918c02ad5556661180e216c7fd8aa82000102220a80c761860a00c9f5003a96208094 := by decide
private theorem chunk_15_0 : checkChunk [233, 935, 1828, 1962, 2468, 3689] S_INNER_10 0 0x150a8f21856e4b04751833c83ae07795902feda90808cf6821711c702162a2141e758421a5f22fdf6bb0abcfa5538ec3dc1471cc8ae19862fc69b028570448c071786fc742fb82abec6f37edfa3dd17fa8d6821defa3356002ab07002108d03453f12aa0c70bf125edba61b5c95289c30582490c3492d8c49c30a34e1006eabc3648cc9a39728e364ac24e99d42c444881068c7a05125aac08463e22111002904e90b716506842dc37d0eb77cf3bbeb3c576897b5462330531b2885862785060254d065d9699aa943288762e7621b1147ddcd8b797abb2a318560140714918c02ad5556661180e216c7fd8aa82000102220a80c761860a00c9f5003a96208094 = true := by decide
private theorem chunk_15_1 : checkChunk [233, 935, 1828, 1962, 2468, 3689] S_INNER_10 1 0x5fe1a4c7196ae95627078de0a4c80efd0dcc385cdb68b695dfbc17c7b0260aa814eeba41fa1e0d031df032812d66aa9e5c89ac3070808bfb4fbafe689fc1a2c01dca80025008b8d49a88285ce3c5d68009fa512a23c9916a853c81dd8d602c142296a8e2bbe44d9a821540f517e0508f2a55928393252da48c3a03df61c054a00abec21efa628c27895aa52b6d567661166e61b1702406cc964201c791010098010e046809e44a0060374ef13eaa04863259c1ef1285db101209001624da54502707391092781e9c014acd53a4ee38ab014ca2855940128e04000066168fd4e02766b91960001221fef015d78e21c1982f9aec466010026088d824838801c01c = true := by decide
private theorem chunk_15_2 : checkChunk [233, 935, 1828, 1962, 2468, 3689] S_INNER_10 2 0x367994b0c1018980450211488fb3fc71a94cb020253849ff196e8bede832e070491acc09c46cab70aaa0051e06815ec5b9d00824c2211b6ca8dae68300e990707f37bf7fb7650cee82b53df0d220b6270af5090146fea467ec81158dae0c20207008fe5ab78ba8d06ba8b868d40597d7afdd3670f961c5162569bdabf5f8109c34ca9a96c58bf18920ba0a1b0326b1aa8366eb0b21163614d2b023ef92850ad45e924ab6241bf5f3e9fa469f46c54d711538049c3cfffadd186399c38687784c353f2f06678559f9cff7e52ad333703a7080a5308eb3c0f4f9f3e7c78f93d87878702b0b01e216611507a8928640e09c586b2cb7818412216b2d6fc78640e018 = true := by decide
private theorem chunk_15_3 : checkChunk [233, 935, 1828, 1962, 2468, 3689] S_INNER_10 3 0x7c92bf565d052bd2171daf60119b851934af65d5f6583002e7a3805a797648cc4381f2699b8089acdce09c508eb47a98394dd5d8384008f51b09a8c3c82c7a70138550baa5963691f4522241cbd8b1d8abd9da368a94006d6b1693500264dc00016f7c18cb64146f040799280ab74e9b800aedff5ed6307635631d3a843eae80083c9412069bf398e322e1a9ba5c8383140e06c054206a744cb41c0a129408dc110cf9c87d97fd2fbe1de319b754f744e2174c087a1812c83bd8118dc0257c7c3775104b6364edf1fc355e5701fcf9850c10df02405860d9e5a5e6e1e855145875c3c77400fa0a61878865ef8a61200655fb403680121a412a004b7e9861a090 = true := by decide
theorem chunk_15 : checkChunk [233, 935, 1828, 1962, 2468, 3689] S_INNER 0 0x150a8f21856e4b04751833c83ae07795902feda90808cf6821711c702162a2141e758421a5f22fdf6bb0abcfa5538ec3dc1471cc8ae19862fc69b028570448c071786fc742fb82abec6f37edfa3dd17fa8d6821defa3356002ab07002108d03453f12aa0c70bf125edba61b5c95289c30582490c3492d8c49c30a34e1006eabc3648cc9a39728e364ac24e99d42c444881068c7a05125aac08463e22111002904e90b716506842dc37d0eb77cf3bbeb3c576897b5462330531b2885862785060254d065d9699aa943288762e7621b1147ddcd8b797abb2a318560140714918c02ad5556661180e216c7fd8aa82000102220a80c761860a00c9f5003a96208094 = true := by
  have hx0 : (0x150a8f21856e4b04751833c83ae07795902feda90808cf6821711c702162a2141e758421a5f22fdf6bb0abcfa5538ec3dc1471cc8ae19862fc69b028570448c071786fc742fb82abec6f37edfa3dd17fa8d6821defa3356002ab07002108d03453f12aa0c70bf125edba61b5c95289c30582490c3492d8c49c30a34e1006eabc3648cc9a39728e364ac24e99d42c444881068c7a05125aac08463e22111002904e90b716506842dc37d0eb77cf3bbeb3c576897b5462330531b2885862785060254d065d9699aa943288762e7621b1147ddcd8b797abb2a318560140714918c02ad5556661180e216c7fd8aa82000102220a80c761860a00c9f5003a96208094 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x367994b0c1018980450211488fb3fc71a94cb020253849ff196e8bede832e070491acc09c46cab70aaa0051e06815ec5b9d00824c2211b6ca8dae68300e990707f37bf7fb7650cee82b53df0d220b6270af5090146fea467ec81158dae0c20207008fe5ab78ba8d06ba8b868d40597d7afdd3670f961c5162569bdabf5f8109c34ca9a96c58bf18920ba0a1b0326b1aa8366eb0b21163614d2b023ef92850ad45e924ab6241bf5f3e9fa469f46c54d711538049c3cfffadd186399c38687784c353f2f06678559f9cff7e52ad333703a7080a5308eb3c0f4f9f3e7c78f93d87878702b0b01e216611507a8928640e09c586b2cb7818412216b2d6fc78640e018 := by decide
  have hx1 : (0x150a8f21856e4b04751833c83ae07795902feda90808cf6821711c702162a2141e758421a5f22fdf6bb0abcfa5538ec3dc1471cc8ae19862fc69b028570448c071786fc742fb82abec6f37edfa3dd17fa8d6821defa3356002ab07002108d03453f12aa0c70bf125edba61b5c95289c30582490c3492d8c49c30a34e1006eabc3648cc9a39728e364ac24e99d42c444881068c7a05125aac08463e22111002904e90b716506842dc37d0eb77cf3bbeb3c576897b5462330531b2885862785060254d065d9699aa943288762e7621b1147ddcd8b797abb2a318560140714918c02ad5556661180e216c7fd8aa82000102220a80c761860a00c9f5003a96208094 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x5fe1a4c7196ae95627078de0a4c80efd0dcc385cdb68b695dfbc17c7b0260aa814eeba41fa1e0d031df032812d66aa9e5c89ac3070808bfb4fbafe689fc1a2c01dca80025008b8d49a88285ce3c5d68009fa512a23c9916a853c81dd8d602c142296a8e2bbe44d9a821540f517e0508f2a55928393252da48c3a03df61c054a00abec21efa628c27895aa52b6d567661166e61b1702406cc964201c791010098010e046809e44a0060374ef13eaa04863259c1ef1285db101209001624da54502707391092781e9c014acd53a4ee38ab014ca2855940128e04000066168fd4e02766b91960001221fef015d78e21c1982f9aec466010026088d824838801c01c := by decide
  have hx2 : (0x367994b0c1018980450211488fb3fc71a94cb020253849ff196e8bede832e070491acc09c46cab70aaa0051e06815ec5b9d00824c2211b6ca8dae68300e990707f37bf7fb7650cee82b53df0d220b6270af5090146fea467ec81158dae0c20207008fe5ab78ba8d06ba8b868d40597d7afdd3670f961c5162569bdabf5f8109c34ca9a96c58bf18920ba0a1b0326b1aa8366eb0b21163614d2b023ef92850ad45e924ab6241bf5f3e9fa469f46c54d711538049c3cfffadd186399c38687784c353f2f06678559f9cff7e52ad333703a7080a5308eb3c0f4f9f3e7c78f93d87878702b0b01e216611507a8928640e09c586b2cb7818412216b2d6fc78640e018 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x7c92bf565d052bd2171daf60119b851934af65d5f6583002e7a3805a797648cc4381f2699b8089acdce09c508eb47a98394dd5d8384008f51b09a8c3c82c7a70138550baa5963691f4522241cbd8b1d8abd9da368a94006d6b1693500264dc00016f7c18cb64146f040799280ab74e9b800aedff5ed6307635631d3a843eae80083c9412069bf398e322e1a9ba5c8383140e06c054206a744cb41c0a129408dc110cf9c87d97fd2fbe1de319b754f744e2174c087a1812c83bd8118dc0257c7c3775104b6364edf1fc355e5701fcf9850c10df02405860d9e5a5e6e1e855145875c3c77400fa0a61878865ef8a61200655fb403680121a412a004b7e9861a090 := by decide
  have h01 : checkChunk [233, 935, 1828, 1962, 2468, 3689] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x150a8f21856e4b04751833c83ae07795902feda90808cf6821711c702162a2141e758421a5f22fdf6bb0abcfa5538ec3dc1471cc8ae19862fc69b028570448c071786fc742fb82abec6f37edfa3dd17fa8d6821defa3356002ab07002108d03453f12aa0c70bf125edba61b5c95289c30582490c3492d8c49c30a34e1006eabc3648cc9a39728e364ac24e99d42c444881068c7a05125aac08463e22111002904e90b716506842dc37d0eb77cf3bbeb3c576897b5462330531b2885862785060254d065d9699aa943288762e7621b1147ddcd8b797abb2a318560140714918c02ad5556661180e216c7fd8aa82000102220a80c761860a00c9f5003a96208094 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_15_0, by rw [hx1]; exact chunk_15_1⟩
  have h23 : checkChunk [233, 935, 1828, 1962, 2468, 3689] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x367994b0c1018980450211488fb3fc71a94cb020253849ff196e8bede832e070491acc09c46cab70aaa0051e06815ec5b9d00824c2211b6ca8dae68300e990707f37bf7fb7650cee82b53df0d220b6270af5090146fea467ec81158dae0c20207008fe5ab78ba8d06ba8b868d40597d7afdd3670f961c5162569bdabf5f8109c34ca9a96c58bf18920ba0a1b0326b1aa8366eb0b21163614d2b023ef92850ad45e924ab6241bf5f3e9fa469f46c54d711538049c3cfffadd186399c38687784c353f2f06678559f9cff7e52ad333703a7080a5308eb3c0f4f9f3e7c78f93d87878702b0b01e216611507a8928640e09c586b2cb7818412216b2d6fc78640e018 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_15_2, by rw [hx2]; exact chunk_15_3⟩
  change checkChunk [233, 935, 1828, 1962, 2468, 3689] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x150a8f21856e4b04751833c83ae07795902feda90808cf6821711c702162a2141e758421a5f22fdf6bb0abcfa5538ec3dc1471cc8ae19862fc69b028570448c071786fc742fb82abec6f37edfa3dd17fa8d6821defa3356002ab07002108d03453f12aa0c70bf125edba61b5c95289c30582490c3492d8c49c30a34e1006eabc3648cc9a39728e364ac24e99d42c444881068c7a05125aac08463e22111002904e90b716506842dc37d0eb77cf3bbeb3c576897b5462330531b2885862785060254d065d9699aa943288762e7621b1147ddcd8b797abb2a318560140714918c02ad5556661180e216c7fd8aa82000102220a80c761860a00c9f5003a96208094 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_15_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (233, 0xe79c2f970, [0, 1, 4, 8, 18, 39, 30], [0, 1, 4, 8, 18, 39, 30], [0, 1, 4, 8, 18, 39, 30]),
  (935, 0x6e47a3fe5c, [0, 1, 4, 8, 18, 39, 30], [0, 1, 4, 8, 18, 39, 30], [0, 1, 4, 8, 18, 39, 30]),
  (1828, 0x675a37f24e, [0, 1, 4, 61, 41, 5, 42, 7, 75, 24, 58], [0, 1, 4, 61, 41, 5, 42, 7, 75, 24, 58], [0, 1, 4, 61, 41, 5, 42, 7, 75, 24, 58]),
  (1962, 0xbfdaf4f55e, [0, 4, 5, 17, 7, 10, 57, 46, 38, 20, 21, 72, 16], [0, 4, 5, 17, 7, 9, 59, 16, 10, 21, 38, 72], [0, 4, 5, 64, 7, 9, 59, 62, 68, 10, 16, 72, 21]),
  (2468, 0x2703a1f259, [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58]),
  (3689, 0x4e2054f967, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
]
private theorem chunk_15_hits_killed :
    ([233, 935, 1828, 1962, 2468, 3689]).all (fun idx12 =>
      chunk_15_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0xb9ecd2f000 == e.2.1) &&
        checkWit100 (scaleQ40 1 e.2.1) e.2.2.1 &&
        checkWit100 (scaleQ40 214 e.2.1) e.2.2.2.1 &&
        checkWit100 (scaleQ40 215 e.2.1) e.2.2.2.2)) = true := by
  decide

private theorem chunk_15_kill (idx12 c_sc α : Nat)
    (h12 : idx12 < 4096) (hc : c_sc = 1 ∨ c_sc = 214 ∨ c_sc = 215) (hα : α < 256)
    (hm0 : M0_q40_100 (evalSliceQ ((15 <<< 12) ||| idx12)) ≥ 39) :
    ∃ k, k < 85 ∧ PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ ((15 <<< 12) ||| idx12))) α (mu85 k) = 0 := by
  have hfull : ((15 <<< 12) ||| idx12) >>> 12 = 15 ∧ ((15 <<< 12) ||| idx12) &&& 0xfff = idx12 := by
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : 12 ≤ 12 + i := by omega
      have hsub : 12 + i - 12 = i := by omega
      have hlt : idx12.testBit (12 + i) = false := by
        apply Nat.testBit_lt_two_pow
        have : 4096 ≤ 2 ^ (12 + i) := by
          calc (4096 : Nat) = 2 ^ 12 := rfl
            _ ≤ 2 ^ (12 + i) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hge, hsub, hlt]
    · apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h12i : i < 12
      · have hf : ¬(12 ≤ i) := by omega
        have hff : (0xfff : Nat).testBit i = true := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        simp [hf, hff]
      · have hff : (0xfff : Nat).testBit i = false := by
          rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12i]
        have hlt : idx12.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have : 4096 ≤ 2 ^ i := by
            calc (4096 : Nat) = 2 ^ 12 := rfl
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hff, hlt]
  have hqeq : evalSliceQ ((15 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xb9ecd2f000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 15 = 15 from rfl, baseQ_eq_15]
  have hseq : evalSliceS ((15 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x150a8f21856e4b04751833c83ae07795902feda90808cf6821711c702162a2141e758421a5f22fdf6bb0abcfa5538ec3dc1471cc8ae19862fc69b028570448c071786fc742fb82abec6f37edfa3dd17fa8d6821defa3356002ab07002108d03453f12aa0c70bf125edba61b5c95289c30582490c3492d8c49c30a34e1006eabc3648cc9a39728e364ac24e99d42c444881068c7a05125aac08463e22111002904e90b716506842dc37d0eb77cf3bbeb3c576897b5462330531b2885862785060254d065d9699aa943288762e7621b1147ddcd8b797abb2a318560140714918c02ad5556661180e216c7fd8aa82000102220a80c761860a00c9f5003a96208094 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 15 = 15 from rfl, baseS_eq_15]
  have hcc := checkChunk_spec [233, 935, 1828, 1962, 2468, 3689] S_INNER 0 0x150a8f21856e4b04751833c83ae07795902feda90808cf6821711c702162a2141e758421a5f22fdf6bb0abcfa5538ec3dc1471cc8ae19862fc69b028570448c071786fc742fb82abec6f37edfa3dd17fa8d6821defa3356002ab07002108d03453f12aa0c70bf125edba61b5c95289c30582490c3492d8c49c30a34e1006eabc3648cc9a39728e364ac24e99d42c444881068c7a05125aac08463e22111002904e90b716506842dc37d0eb77cf3bbeb3c576897b5462330531b2885862785060254d065d9699aa943288762e7621b1147ddcd8b797abb2a318560140714918c02ad5556661180e216c7fd8aa82000102220a80c761860a00c9f5003a96208094 chunk_15 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((15 <<< 12) ||| idx12)) (evalSliceS ((15 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([233, 935, 1828, 1962, 2468, 3689] : List Nat) := by
      have hgo : ∀ (l : List Nat), l.contains idx12 = true → idx12 ∈ l := by
        intro l; induction l with
        | nil => intro h; simp at h
        | cons x xs ih =>
          intro h
          by_cases hxeq : idx12 = x
          · subst hxeq; exact List.Mem.head _
          · simp only [List.contains, List.elem_cons, beq_false_of_ne hxeq] at h
            exact List.Mem.tail _ (ih h)
      exact hgo _ hhit
    have hrow := List.all_eq_true.mp chunk_15_hits_killed idx12 hmem
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
    rcases hrow with ⟨⟨eidx, eq40, w1, w214, w215⟩, _, ⟨⟨⟨⟨_, hqe⟩, hw1⟩, hw214⟩, hw215⟩⟩
    rw [hqeq, hqe]
    rcases hc with rfl | rfl | rfl
    · exact checkWit100_sound _ w1 hw1 α hα
    · exact checkWit100_sound _ w214 hw214 α hα
    · exact checkWit100_sound _ w215 hw215 α hα

/-- UNCONDITIONAL KILL OF ALL `65,536` LEAVES IN `0x100` CANONICAL SLICE #0
    (Triple `(1, 2, 9)`, dim `17`, half `0`):
    For EVERY `idx < 65536`, EVERY `c_sc ∈ {1, 214, 215}`, EVERY `α < 256`,
    if `M0_q40_100 (evalSliceQ idx) ≥ 39`, then `PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ idx)) α` HAS A ZERO ON `μ_85`! -/
theorem x21_orbit_0x100_slice0_unconditional_kill (idx c_sc α : Nat)
    (hidx : idx < 65536) (hc : c_sc = 1 ∨ c_sc = 214 ∨ c_sc = 215) (hα : α < 256)
    (hm0 : M0_q40_100 (evalSliceQ idx) ≥ 39) :
    ∃ k, k < 85 ∧ PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ idx)) α (mu85 k) = 0 := by
  have hdecomp : idx = ((idx >>> 12) <<< 12) ||| (idx &&& 0xfff) := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and]
    by_cases h12 : i < 12
    · have hf : ¬(12 ≤ i) := by omega
      have hff : (0xfff : Nat).testBit i = true := by
        rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12]
      simp [hf, hff]
    · have hge : 12 ≤ i := by omega
      have hff : (0xfff : Nat).testBit i = false := by
        rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [h12]
      have hadd : 12 + (i - 12) = i := by omega
      simp [hge, hff, hadd]
  have hhi_lt : idx >>> 12 < 16 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 12)]; omega
  have hlo_lt : idx &&& 0xfff < 4096 := by
    rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, and_pow2_sub_one]; exact Nat.mod_lt _ (by decide)
  rw [hdecomp] at hm0 ⊢
  generalize hhi_eq : idx >>> 12 = hi at hhi_lt hm0 ⊢
  have hcases : hi = 0 ∨ hi = 1 ∨ hi = 2 ∨ hi = 3 ∨ hi = 4 ∨ hi = 5 ∨ hi = 6 ∨ hi = 7 ∨
                hi = 8 ∨ hi = 9 ∨ hi = 10 ∨ hi = 11 ∨ hi = 12 ∨ hi = 13 ∨ hi = 14 ∨ hi = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chunk_0_kill (idx &&& 0xfff) c_sc α hlo_lt hc hα hm0
  · exact chunk_1_kill (idx &&& 0xfff) c_sc α hlo_lt hc hα hm0
  · exact chunk_2_kill (idx &&& 0xfff) c_sc α hlo_lt hc hα hm0
  · exact chunk_3_kill (idx &&& 0xfff) c_sc α hlo_lt hc hα hm0
  · exact chunk_4_kill (idx &&& 0xfff) c_sc α hlo_lt hc hα hm0
  · exact chunk_5_kill (idx &&& 0xfff) c_sc α hlo_lt hc hα hm0
  · exact chunk_6_kill (idx &&& 0xfff) c_sc α hlo_lt hc hα hm0
  · exact chunk_7_kill (idx &&& 0xfff) c_sc α hlo_lt hc hα hm0
  · exact chunk_8_kill (idx &&& 0xfff) c_sc α hlo_lt hc hα hm0
  · exact chunk_9_kill (idx &&& 0xfff) c_sc α hlo_lt hc hα hm0
  · exact chunk_10_kill (idx &&& 0xfff) c_sc α hlo_lt hc hα hm0
  · exact chunk_11_kill (idx &&& 0xfff) c_sc α hlo_lt hc hα hm0
  · exact chunk_12_kill (idx &&& 0xfff) c_sc α hlo_lt hc hα hm0
  · exact chunk_13_kill (idx &&& 0xfff) c_sc α hlo_lt hc hα hm0
  · exact chunk_14_kill (idx &&& 0xfff) c_sc α hlo_lt hc hα hm0
  · exact chunk_15_kill (idx &&& 0xfff) c_sc α hlo_lt hc hα hm0

end APN8X21Orbit0x100Slice0Kill

#print axioms APN8X21Orbit0x100Slice0Kill.x21_orbit_0x100_slice0_unconditional_kill
