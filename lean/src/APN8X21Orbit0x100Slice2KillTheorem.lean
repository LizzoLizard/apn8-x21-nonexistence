/-!
# 8-Bit Big APN (Boss #2): Unconditional Kill of `0x100` Canonical Slice #2
Triple `(1, 2, 5)`, dim `16`, half `0` (`16 × 4,096 = 65,536` leaves).

Standalone pure-`Init` Lean 4.15.0:
  ZERO Mathlib, ZERO imports, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
  ZERO `set_option`, ZERO custom axioms.
-/

namespace APN8X21Orbit0x100Slice2Kill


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
def B_INNER : List Nat := [0x8a4a400001, 0x4db22c1002, 0x59fcac0804, 0x807b300808, 0x5aeb2c0010, 0xeb323c1820, 0xda98cc1040, 0xd530ac1080, 0x3f3e40900, 0x44ce441a00, 0xc5e6e00c00, 0x2d10f82000]
def B_OUTER : List Nat := [0x17108c4000, 0xd87df48000, 0x1fc4490000, 0x8618da0000]
def S_INNER : List Nat := [0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088, 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c, 0x29c38de252791e1e74827f59a1f3f327b1651dd4de2baf1d44b997befe53b3c45750a5ec5d1f9c41a067cd3ffa6ab21bbb4fbfc9b88b2a9866e4f7e121a0064069603643c49ba856c2ef84b4c5f8040751a29100b41402c8909097282f85ac682691ef9b59e021744a38267ae4a858d905e75681217020864fd2265485fb50e853ca8ef7b5f41e662477ef14c0ff2df9681030ac156552cf0194c493cec2fe0c2b9d3647b6754a6955c84fbf37736adfeb470f1fc11ca28162e829b81616298c52e8034e4d66c8bfcebd3d6b0958912d0e2838806f42d7dfc22ded1f693065e87087ab70a19e16617baf2d968260a08e70cb6917a19a16008187e1068840a088, 0xff2cacbe28a694a0ef73d7005c029e9f2cb77ccf544019a16b1a69aebc6bfa83fd138f317953cc8447d79e95a969012daef3ddd1b22080e3bc48ff078b65d880302df42900ceaeb21cf328f302000528726304964427f32e310003521eb714877b048269c0825095d7532206e40360af5af1dec7884f1ee9fd2c06c93406a201b816ffb0f040200364d6d922b521a696eaf7eca1784ca9c4782fe081c0230007ee1c4004096104468257fda471279d544405f5910a0046476b621c50214a00070c8c2802e930180068d69bdbeb046a9040bc9dac766d3d2f7e7ea10a99108e878f46b03a11816007faddf469c60c10a7084e868019216008b8520428660c008, 0x29be3a223778ba7c25c81409346342d969b35af66e75eea221bf91cb1b304e2c3f3216ca167aa00c138a80badea57e02cc55364ca1d097fc45591a2a077a1a20731d17d403e6aa284cfd0b89efddd15aecd3b705feb9fcd8ac3e0680934efda0005c4e327e7eb47749b0db54c0cffd488b8d48a800960607ac3a12559d026d241a1252961b7a882e0c824094d2006dda0599395e13ccacbb00262034010102081b0d3a4910f63c741cd0a0c63f055a91b8775383ad2b5ab08238105202100420020a022a2676a40e260f326d50ccc174022bb3f866f7ff5a9c560500010540200d80e84021001800ed275d3d0001000c25222920019a1820c1253db900210008, 0x34873dc1de727f0e30d8bd8bb3a8bb8464ff5f431d0d270768939e6df5534de4221dca454d1a296e483a2ba41b6c28c1c48cb4dd18e3399a4c11f4c1d1223ee01e82a3abf584cd6c7585a9593180f7aeed798f1dabd63dbf54808f2fa6d7af44513a250bf7f80075a1226b9f0b2aea814e500e1ffe82a400c7ffab8116bbf8c45182d6fdb1e29d7715206924c4f60df1872f8fc116f51a7d139edd0fd2d0ef0c3598f17034f07ae5f418c6daf8612bef52be70c99438f846304a8df07e940b8872a03c2575f4e9add800ef6d55a39948613a200bf6fea8a85c6be72d3ae2e94c2870470fe1940e4152df6fbe8200a0102a6915b6c1940a405b57d4ae9400e100, 0x1d42dc0f0d077b718317efe39c59907cf4b9123dc092d85dabc505d71b63a824674d749e138db733dd9f6653d76fba9f71655ac8c9140de3e5aa4322f89ba0a878c830a9451b7d16e23a0b4ee678b0d4cedbfe1a5294ddf58504199c1f6ed9a427afc6ac72142f5ac1bd1ba0accec6d8521710dcc2f2068b8c333fc09f52c5281a1ada1c2e1e9f18256fe4a62f7e5bb3adb99e4533d8e41f14623d340810000c1619ff7914812ef8d8f5df5480384b16a87bdf52c1387e348488b85e60cc200410682c4d309e35064ab03b79e59201be0f7718faf256b5098400060053da80a852213e6d408a080012d01f6c0c40e11a7a62ad61c09c0c2002500ca91040408c, 0x3b62bec2e48412d22657c06b1239312a616347384746c19236318a898010082c2e4502490a14854add48ab19ab2392cb380d5a4cb260118a4fc60f6004220080088d35b9a580877cb8883964d01df1257ca43a01a5027247cd688f3f446223405291492aa20001a4a8b5c9fb0d631ac503855056691684962864ad70911882241389a5691c100130232acd12adacf200402f2c2e07c400926696588e47b22f0c36f6f5614410104985bda0a1c5577a2003d4e5067d3032f770760debd0caaa0040b0fbe73880a0124f0d52d2b8799de06e3658c3b1a47e7fabe5e12bc35a89e47ad5bd2ec0841821297210680e40418e500bb8e660021860cad2f16d1460a18c, 0x6d569883608a4192264df07012da29a8f25d057ef57e410a467d8a982d53b7a83b3068641d951c75947fc9c11abb905bb6cfb3ed1b02a284b3a38e4a322654080a02db83918cc03fd3971b8ce47080778fa692496449b3e2f1d680f96d38d8480694c8d44e8811842ca53f3420aeb605e42f536b78b761421ae53624c392062011097de1d5040a28be6dc986ab011a522bc0e2de17a4f663e6ba667bdab13f0062eb4120d2163cd03d2d6900084379a067e30e599091a0c326dc39b15c84ac0070e2eca70413250c038232b9e62746f0600373304756bd20b1a3eb19e346c56825472f3c81181c01800f8f7d1c01411c0d24adca01940c001a87f16c1a21a088, 0x589ac90d5d8f7293f71febe7850ba17671b7459925daa93f6737c41e4484d20c72a95078011591ed6ddf5d18aac450851937fd784954a07c76ff48cefaabf32016b81439e49fed0265d24640c5b8e3dcbed9ea1eeb8dc95f77821bf190adf4ec213a4efb72e01e2c022fc4718f4e1818d9a814fd1fd75037017d7325cad2c90819413f61fe1e9f39b97d6bb6a953f27368c0a57036adfce8c7e0fef89c02330c6061b846961336d0742dada0846b7a8e90829ec710146872e0341997a05aac0460f0d78c0a6e100c5cbdbbf9ae225d9f015fb37b4b5ec35ea3a9ed329089444022665151a08a1000ffa25f550e20c1902aa8c4452094106088806cc10820c004, 0x6d8967cb0387e2f85db0af92000a9094b9e82299d630882701fea67587b07dc4482aa3b243711491329764a566768c1203334535ab1bbfe2803e24133edc15e01e756104627dcbed4dc216541a15b678c975b41deea6f1a00a281ace945adbac72d92ad1571ea1aa7e6810488a09afd6da62037861d1f64172aad1395a6b13c850d1b308608e96499ad52284027e203129e99dea004de485c03a26c54fd2de0041fb792e70113ec158982f3171771a3e10326ad6b82690b080de146f7c828b840248fda351022031853d998277335f696521595039316b7733de093f9272a12458c42c0c400a08603bf202281260a19e5aedfdcde00618609af2d96d10602108, 0x6571b5440ef7dd1c168f426f3ae29a8ba39820b4a91346d52226598f8ab0e4402d4defe010e22626551826e35f97827f1d40c900c218010e0113a32d502bb9e8770868fb27776dd2f1f8dbcf36400655905fce4a03bf8627f5822dd19320f8805ba8287f751c19c3839d8be545c620ceea0f0aaf298ac55d5c19f3694f23e1ec4299e71a4cea9957b41a80a27d24ff8a0000d15234ad36f846301add42c0ce0458fb8a08346348ac11e5908dcf132068354307d4448eee51a4ce08339402a1ac0010d4e47313783dedbda6bf82134ce34c10a9835bc3fb52799e012dc8b16d2050b72833408208602d72bffc0c60401a78826cb140961860c0f29cfd0e406088]
def S_INNER_10 : List Nat := [0x29c38de252791e1e74827f59a1f3f327b1651dd4de2baf1d44b997befe53b3c45750a5ec5d1f9c41a067cd3ffa6ab21bbb4fbfc9b88b2a9866e4f7e121a0064069603643c49ba856c2ef84b4c5f8040751a29100b41402c8909097282f85ac682691ef9b59e021744a38267ae4a858d905e75681217020864fd2265485fb50e853ca8ef7b5f41e662477ef14c0ff2df9681030ac156552cf0194c493cec2fe0c2b9d3647b6754a6955c84fbf37736adfeb470f1fc11ca28162e829b81616298c52e8034e4d66c8bfcebd3d6b0958912d0e2838806f42d7dfc22ded1f693065e87087ab70a19e16617baf2d968260a08e70cb6917a19a16008187e1068840a088, 0xff2cacbe28a694a0ef73d7005c029e9f2cb77ccf544019a16b1a69aebc6bfa83fd138f317953cc8447d79e95a969012daef3ddd1b22080e3bc48ff078b65d880302df42900ceaeb21cf328f302000528726304964427f32e310003521eb714877b048269c0825095d7532206e40360af5af1dec7884f1ee9fd2c06c93406a201b816ffb0f040200364d6d922b521a696eaf7eca1784ca9c4782fe081c0230007ee1c4004096104468257fda471279d544405f5910a0046476b621c50214a00070c8c2802e930180068d69bdbeb046a9040bc9dac766d3d2f7e7ea10a99108e878f46b03a11816007faddf469c60c10a7084e868019216008b8520428660c008, 0x29be3a223778ba7c25c81409346342d969b35af66e75eea221bf91cb1b304e2c3f3216ca167aa00c138a80badea57e02cc55364ca1d097fc45591a2a077a1a20731d17d403e6aa284cfd0b89efddd15aecd3b705feb9fcd8ac3e0680934efda0005c4e327e7eb47749b0db54c0cffd488b8d48a800960607ac3a12559d026d241a1252961b7a882e0c824094d2006dda0599395e13ccacbb00262034010102081b0d3a4910f63c741cd0a0c63f055a91b8775383ad2b5ab08238105202100420020a022a2676a40e260f326d50ccc174022bb3f866f7ff5a9c560500010540200d80e84021001800ed275d3d0001000c25222920019a1820c1253db900210008, 0x34873dc1de727f0e30d8bd8bb3a8bb8464ff5f431d0d270768939e6df5534de4221dca454d1a296e483a2ba41b6c28c1c48cb4dd18e3399a4c11f4c1d1223ee01e82a3abf584cd6c7585a9593180f7aeed798f1dabd63dbf54808f2fa6d7af44513a250bf7f80075a1226b9f0b2aea814e500e1ffe82a400c7ffab8116bbf8c45182d6fdb1e29d7715206924c4f60df1872f8fc116f51a7d139edd0fd2d0ef0c3598f17034f07ae5f418c6daf8612bef52be70c99438f846304a8df07e940b8872a03c2575f4e9add800ef6d55a39948613a200bf6fea8a85c6be72d3ae2e94c2870470fe1940e4152df6fbe8200a0102a6915b6c1940a405b57d4ae9400e100, 0x1d42dc0f0d077b718317efe39c59907cf4b9123dc092d85dabc505d71b63a824674d749e138db733dd9f6653d76fba9f71655ac8c9140de3e5aa4322f89ba0a878c830a9451b7d16e23a0b4ee678b0d4cedbfe1a5294ddf58504199c1f6ed9a427afc6ac72142f5ac1bd1ba0accec6d8521710dcc2f2068b8c333fc09f52c5281a1ada1c2e1e9f18256fe4a62f7e5bb3adb99e4533d8e41f14623d340810000c1619ff7914812ef8d8f5df5480384b16a87bdf52c1387e348488b85e60cc200410682c4d309e35064ab03b79e59201be0f7718faf256b5098400060053da80a852213e6d408a080012d01f6c0c40e11a7a62ad61c09c0c2002500ca91040408c, 0x3b62bec2e48412d22657c06b1239312a616347384746c19236318a898010082c2e4502490a14854add48ab19ab2392cb380d5a4cb260118a4fc60f6004220080088d35b9a580877cb8883964d01df1257ca43a01a5027247cd688f3f446223405291492aa20001a4a8b5c9fb0d631ac503855056691684962864ad70911882241389a5691c100130232acd12adacf200402f2c2e07c400926696588e47b22f0c36f6f5614410104985bda0a1c5577a2003d4e5067d3032f770760debd0caaa0040b0fbe73880a0124f0d52d2b8799de06e3658c3b1a47e7fabe5e12bc35a89e47ad5bd2ec0841821297210680e40418e500bb8e660021860cad2f16d1460a18c, 0x6d569883608a4192264df07012da29a8f25d057ef57e410a467d8a982d53b7a83b3068641d951c75947fc9c11abb905bb6cfb3ed1b02a284b3a38e4a322654080a02db83918cc03fd3971b8ce47080778fa692496449b3e2f1d680f96d38d8480694c8d44e8811842ca53f3420aeb605e42f536b78b761421ae53624c392062011097de1d5040a28be6dc986ab011a522bc0e2de17a4f663e6ba667bdab13f0062eb4120d2163cd03d2d6900084379a067e30e599091a0c326dc39b15c84ac0070e2eca70413250c038232b9e62746f0600373304756bd20b1a3eb19e346c56825472f3c81181c01800f8f7d1c01411c0d24adca01940c001a87f16c1a21a088, 0x589ac90d5d8f7293f71febe7850ba17671b7459925daa93f6737c41e4484d20c72a95078011591ed6ddf5d18aac450851937fd784954a07c76ff48cefaabf32016b81439e49fed0265d24640c5b8e3dcbed9ea1eeb8dc95f77821bf190adf4ec213a4efb72e01e2c022fc4718f4e1818d9a814fd1fd75037017d7325cad2c90819413f61fe1e9f39b97d6bb6a953f27368c0a57036adfce8c7e0fef89c02330c6061b846961336d0742dada0846b7a8e90829ec710146872e0341997a05aac0460f0d78c0a6e100c5cbdbbf9ae225d9f015fb37b4b5ec35ea3a9ed329089444022665151a08a1000ffa25f550e20c1902aa8c4452094106088806cc10820c004, 0x6d8967cb0387e2f85db0af92000a9094b9e82299d630882701fea67587b07dc4482aa3b243711491329764a566768c1203334535ab1bbfe2803e24133edc15e01e756104627dcbed4dc216541a15b678c975b41deea6f1a00a281ace945adbac72d92ad1571ea1aa7e6810488a09afd6da62037861d1f64172aad1395a6b13c850d1b308608e96499ad52284027e203129e99dea004de485c03a26c54fd2de0041fb792e70113ec158982f3171771a3e10326ad6b82690b080de146f7c828b840248fda351022031853d998277335f696521595039316b7733de093f9272a12458c42c0c400a08603bf202281260a19e5aedfdcde00618609af2d96d10602108, 0x6571b5440ef7dd1c168f426f3ae29a8ba39820b4a91346d52226598f8ab0e4402d4defe010e22626551826e35f97827f1d40c900c218010e0113a32d502bb9e8770868fb27776dd2f1f8dbcf36400655905fce4a03bf8627f5822dd19320f8805ba8287f751c19c3839d8be545c620ceea0f0aaf298ac55d5c19f3694f23e1ec4299e71a4cea9957b41a80a27d24ff8a0000d15234ad36f846301add42c0ce0458fb8a08346348ac11e5908dcf132068354307d4448eee51a4ce08339402a1ac0010d4e47313783dedbda6bf82134ce34c10a9835bc3fb52799e012dc8b16d2050b72833408208602d72bffc0c60401a78826cb140961860c0f29cfd0e406088]
def S_OUTER : List Nat := [0x6ce2b14303e98d8fdcaf1260b152239be18c17c8cde88fb50e7bb187bed7fa681998b2854c0b38d5a3655da8523c363cfdcb3ea0501423e88b656a5bac8989401d6adec41119a0569a57ad33d445028315d21200f3db1d72d3aaa34f3f7a2ba87c03eaf3850a9e79116f2f6de5e6590807f70cc2bf2fb4efd414c4a4cd6979cc58cb25964fee824fa4cfcf1269097fca6e7f32973709183ad61a21dc5fd2df001fe80d27a2f14c6d212d79c07e4379a8eb89f41f45080657f0fe342f58ceaf8c3200ebe97f8079a392b0e6bdbd8104c74a068219d7eeac85bfca0b1ba36bad8c0a16565e41121e40845f7def8c20618020c3d0f1c1980e2050d7f86f9c202104, 0x2f116accf1f514a46e68cb1f23bb0a98fcdd288cbd3f2e28187cef59b235a1a466ee3bfc5cf9b896a52d56d8ef0c685ba725e37d80ba8f7ca14795342f6a0e08142d0f13a2f98bfa8d4fc67bebed267f45f061072bb0e46a5aec9db372047ee000540f36106424dff37aa49f83e1c256b7d20c31cc41773922c03de80c0835081bdb6be51f7e82273855a290c4d3c5e1a94050a502f876f6f2b0430c4fb22c00746f793e82714865c5803fba09141af56329af19388e6ce584fc8da5d2c8a60c40d8fa8726f64c8015bd8d8462795d2864268bc1ac0d47f263b5e42dea5b896472d1bd2e811e0600bfad30838240810e5009b8f5210212408b278dc69460a18c, 0x2157ecebe41cb693c75d0dfd89a2792aaf7767bbf0fd5968ebef56c093957bcc5a8efeb700ff32fe3685db4a73992e3716ae716dd0261a0dfddbee45a8d1cd486067e517b26810e80672e621cc7084dd59a034551870ef50af5034b4ca76796c2853af36ab928ed983a582ee88c553d719bd5c40e37d30f07aef7a8d15f9a2e459c28c658e840a5026ff6f923dfebbe36a7fbda3354026a4b4ac41928860f108269b7647600648e5c1edafbd88563ae4bdcdd6952d3e22a7763809dca85a2da840b0160e5987f837a70d7d7fbc1199ae473c5a48fbe3f35b4871ec34593828e07a153962e0041861fbf0bded0e40c10e520ba8d6609c1840d2f061380660808c, 0x44e2bce1ac8f4593ef759b7c1c3979609fcd0f3091ecd9edab2b7656d542fae87e53fe2a00668260f59aad1290056a157f8e77fc51a43a0330983dfd99dbe8c06c6aa19133f1706e6228cf01d868c2d548a88749417b39724552145bceebdb287042aa416b143ecf52fdcb758b8a509d68325ac48b67c114c129aee55663a0cc5ad1bd0856980871a41a6ba6a976fbf146c9ef1734c1c006f746bbeb0070d200417b8b2e308568f4d56de654fc5b399cb50fffd704aca2d1629e0c57c4deaf8c1258fc8f490bf9a581b0afbd9e969e9e047d0abb6bf2a5802dc80b30827eac0c5f16165e200a1a41d282afef9e41c0165d2e141f00940a604080696b9e610104]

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

private theorem basis_syn_0 : checkBasisSyn 0x8a4a400001 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 = true := by decide
private theorem basis_syn_1 : checkBasisSyn 0x4db22c1002 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c = true := by decide
private theorem basis_syn_2 : checkBasisSyn 0x59fcac0804 0x29c38de252791e1e74827f59a1f3f327b1651dd4de2baf1d44b997befe53b3c45750a5ec5d1f9c41a067cd3ffa6ab21bbb4fbfc9b88b2a9866e4f7e121a0064069603643c49ba856c2ef84b4c5f8040751a29100b41402c8909097282f85ac682691ef9b59e021744a38267ae4a858d905e75681217020864fd2265485fb50e853ca8ef7b5f41e662477ef14c0ff2df9681030ac156552cf0194c493cec2fe0c2b9d3647b6754a6955c84fbf37736adfeb470f1fc11ca28162e829b81616298c52e8034e4d66c8bfcebd3d6b0958912d0e2838806f42d7dfc22ded1f693065e87087ab70a19e16617baf2d968260a08e70cb6917a19a16008187e1068840a088 = true := by decide
private theorem basis_syn_3 : checkBasisSyn 0x807b300808 0xff2cacbe28a694a0ef73d7005c029e9f2cb77ccf544019a16b1a69aebc6bfa83fd138f317953cc8447d79e95a969012daef3ddd1b22080e3bc48ff078b65d880302df42900ceaeb21cf328f302000528726304964427f32e310003521eb714877b048269c0825095d7532206e40360af5af1dec7884f1ee9fd2c06c93406a201b816ffb0f040200364d6d922b521a696eaf7eca1784ca9c4782fe081c0230007ee1c4004096104468257fda471279d544405f5910a0046476b621c50214a00070c8c2802e930180068d69bdbeb046a9040bc9dac766d3d2f7e7ea10a99108e878f46b03a11816007faddf469c60c10a7084e868019216008b8520428660c008 = true := by decide
private theorem basis_syn_4 : checkBasisSyn 0x5aeb2c0010 0x29be3a223778ba7c25c81409346342d969b35af66e75eea221bf91cb1b304e2c3f3216ca167aa00c138a80badea57e02cc55364ca1d097fc45591a2a077a1a20731d17d403e6aa284cfd0b89efddd15aecd3b705feb9fcd8ac3e0680934efda0005c4e327e7eb47749b0db54c0cffd488b8d48a800960607ac3a12559d026d241a1252961b7a882e0c824094d2006dda0599395e13ccacbb00262034010102081b0d3a4910f63c741cd0a0c63f055a91b8775383ad2b5ab08238105202100420020a022a2676a40e260f326d50ccc174022bb3f866f7ff5a9c560500010540200d80e84021001800ed275d3d0001000c25222920019a1820c1253db900210008 = true := by decide
private theorem basis_syn_5 : checkBasisSyn 0xeb323c1820 0x34873dc1de727f0e30d8bd8bb3a8bb8464ff5f431d0d270768939e6df5534de4221dca454d1a296e483a2ba41b6c28c1c48cb4dd18e3399a4c11f4c1d1223ee01e82a3abf584cd6c7585a9593180f7aeed798f1dabd63dbf54808f2fa6d7af44513a250bf7f80075a1226b9f0b2aea814e500e1ffe82a400c7ffab8116bbf8c45182d6fdb1e29d7715206924c4f60df1872f8fc116f51a7d139edd0fd2d0ef0c3598f17034f07ae5f418c6daf8612bef52be70c99438f846304a8df07e940b8872a03c2575f4e9add800ef6d55a39948613a200bf6fea8a85c6be72d3ae2e94c2870470fe1940e4152df6fbe8200a0102a6915b6c1940a405b57d4ae9400e100 = true := by decide
private theorem basis_syn_6 : checkBasisSyn 0xda98cc1040 0x1d42dc0f0d077b718317efe39c59907cf4b9123dc092d85dabc505d71b63a824674d749e138db733dd9f6653d76fba9f71655ac8c9140de3e5aa4322f89ba0a878c830a9451b7d16e23a0b4ee678b0d4cedbfe1a5294ddf58504199c1f6ed9a427afc6ac72142f5ac1bd1ba0accec6d8521710dcc2f2068b8c333fc09f52c5281a1ada1c2e1e9f18256fe4a62f7e5bb3adb99e4533d8e41f14623d340810000c1619ff7914812ef8d8f5df5480384b16a87bdf52c1387e348488b85e60cc200410682c4d309e35064ab03b79e59201be0f7718faf256b5098400060053da80a852213e6d408a080012d01f6c0c40e11a7a62ad61c09c0c2002500ca91040408c = true := by decide
private theorem basis_syn_7 : checkBasisSyn 0xd530ac1080 0x3b62bec2e48412d22657c06b1239312a616347384746c19236318a898010082c2e4502490a14854add48ab19ab2392cb380d5a4cb260118a4fc60f6004220080088d35b9a580877cb8883964d01df1257ca43a01a5027247cd688f3f446223405291492aa20001a4a8b5c9fb0d631ac503855056691684962864ad70911882241389a5691c100130232acd12adacf200402f2c2e07c400926696588e47b22f0c36f6f5614410104985bda0a1c5577a2003d4e5067d3032f770760debd0caaa0040b0fbe73880a0124f0d52d2b8799de06e3658c3b1a47e7fabe5e12bc35a89e47ad5bd2ec0841821297210680e40418e500bb8e660021860cad2f16d1460a18c = true := by decide
private theorem basis_syn_8 : checkBasisSyn 0x3f3e40900 0x6d569883608a4192264df07012da29a8f25d057ef57e410a467d8a982d53b7a83b3068641d951c75947fc9c11abb905bb6cfb3ed1b02a284b3a38e4a322654080a02db83918cc03fd3971b8ce47080778fa692496449b3e2f1d680f96d38d8480694c8d44e8811842ca53f3420aeb605e42f536b78b761421ae53624c392062011097de1d5040a28be6dc986ab011a522bc0e2de17a4f663e6ba667bdab13f0062eb4120d2163cd03d2d6900084379a067e30e599091a0c326dc39b15c84ac0070e2eca70413250c038232b9e62746f0600373304756bd20b1a3eb19e346c56825472f3c81181c01800f8f7d1c01411c0d24adca01940c001a87f16c1a21a088 = true := by decide
private theorem basis_syn_9 : checkBasisSyn 0x44ce441a00 0x589ac90d5d8f7293f71febe7850ba17671b7459925daa93f6737c41e4484d20c72a95078011591ed6ddf5d18aac450851937fd784954a07c76ff48cefaabf32016b81439e49fed0265d24640c5b8e3dcbed9ea1eeb8dc95f77821bf190adf4ec213a4efb72e01e2c022fc4718f4e1818d9a814fd1fd75037017d7325cad2c90819413f61fe1e9f39b97d6bb6a953f27368c0a57036adfce8c7e0fef89c02330c6061b846961336d0742dada0846b7a8e90829ec710146872e0341997a05aac0460f0d78c0a6e100c5cbdbbf9ae225d9f015fb37b4b5ec35ea3a9ed329089444022665151a08a1000ffa25f550e20c1902aa8c4452094106088806cc10820c004 = true := by decide
private theorem basis_syn_10 : checkBasisSyn 0xc5e6e00c00 0x6d8967cb0387e2f85db0af92000a9094b9e82299d630882701fea67587b07dc4482aa3b243711491329764a566768c1203334535ab1bbfe2803e24133edc15e01e756104627dcbed4dc216541a15b678c975b41deea6f1a00a281ace945adbac72d92ad1571ea1aa7e6810488a09afd6da62037861d1f64172aad1395a6b13c850d1b308608e96499ad52284027e203129e99dea004de485c03a26c54fd2de0041fb792e70113ec158982f3171771a3e10326ad6b82690b080de146f7c828b840248fda351022031853d998277335f696521595039316b7733de093f9272a12458c42c0c400a08603bf202281260a19e5aedfdcde00618609af2d96d10602108 = true := by decide
private theorem basis_syn_11 : checkBasisSyn 0x2d10f82000 0x6571b5440ef7dd1c168f426f3ae29a8ba39820b4a91346d52226598f8ab0e4402d4defe010e22626551826e35f97827f1d40c900c218010e0113a32d502bb9e8770868fb27776dd2f1f8dbcf36400655905fce4a03bf8627f5822dd19320f8805ba8287f751c19c3839d8be545c620ceea0f0aaf298ac55d5c19f3694f23e1ec4299e71a4cea9957b41a80a27d24ff8a0000d15234ad36f846301add42c0ce0458fb8a08346348ac11e5908dcf132068354307d4448eee51a4ce08339402a1ac0010d4e47313783dedbda6bf82134ce34c10a9835bc3fb52799e012dc8b16d2050b72833408208602d72bffc0c60401a78826cb140961860c0f29cfd0e406088 = true := by decide
private theorem basis_syn_12 : checkBasisSyn 0x17108c4000 0x6ce2b14303e98d8fdcaf1260b152239be18c17c8cde88fb50e7bb187bed7fa681998b2854c0b38d5a3655da8523c363cfdcb3ea0501423e88b656a5bac8989401d6adec41119a0569a57ad33d445028315d21200f3db1d72d3aaa34f3f7a2ba87c03eaf3850a9e79116f2f6de5e6590807f70cc2bf2fb4efd414c4a4cd6979cc58cb25964fee824fa4cfcf1269097fca6e7f32973709183ad61a21dc5fd2df001fe80d27a2f14c6d212d79c07e4379a8eb89f41f45080657f0fe342f58ceaf8c3200ebe97f8079a392b0e6bdbd8104c74a068219d7eeac85bfca0b1ba36bad8c0a16565e41121e40845f7def8c20618020c3d0f1c1980e2050d7f86f9c202104 = true := by decide
private theorem basis_syn_13 : checkBasisSyn 0xd87df48000 0x2f116accf1f514a46e68cb1f23bb0a98fcdd288cbd3f2e28187cef59b235a1a466ee3bfc5cf9b896a52d56d8ef0c685ba725e37d80ba8f7ca14795342f6a0e08142d0f13a2f98bfa8d4fc67bebed267f45f061072bb0e46a5aec9db372047ee000540f36106424dff37aa49f83e1c256b7d20c31cc41773922c03de80c0835081bdb6be51f7e82273855a290c4d3c5e1a94050a502f876f6f2b0430c4fb22c00746f793e82714865c5803fba09141af56329af19388e6ce584fc8da5d2c8a60c40d8fa8726f64c8015bd8d8462795d2864268bc1ac0d47f263b5e42dea5b896472d1bd2e811e0600bfad30838240810e5009b8f5210212408b278dc69460a18c = true := by decide
private theorem basis_syn_14 : checkBasisSyn 0x1fc4490000 0x2157ecebe41cb693c75d0dfd89a2792aaf7767bbf0fd5968ebef56c093957bcc5a8efeb700ff32fe3685db4a73992e3716ae716dd0261a0dfddbee45a8d1cd486067e517b26810e80672e621cc7084dd59a034551870ef50af5034b4ca76796c2853af36ab928ed983a582ee88c553d719bd5c40e37d30f07aef7a8d15f9a2e459c28c658e840a5026ff6f923dfebbe36a7fbda3354026a4b4ac41928860f108269b7647600648e5c1edafbd88563ae4bdcdd6952d3e22a7763809dca85a2da840b0160e5987f837a70d7d7fbc1199ae473c5a48fbe3f35b4871ec34593828e07a153962e0041861fbf0bded0e40c10e520ba8d6609c1840d2f061380660808c = true := by decide
private theorem basis_syn_15 : checkBasisSyn 0x8618da0000 0x44e2bce1ac8f4593ef759b7c1c3979609fcd0f3091ecd9edab2b7656d542fae87e53fe2a00668260f59aad1290056a157f8e77fc51a43a0330983dfd99dbe8c06c6aa19133f1706e6228cf01d868c2d548a88749417b39724552145bceebdb287042aa416b143ecf52fdcb758b8a509d68325ac48b67c114c129aee55663a0cc5ad1bd0856980871a41a6ba6a976fbf146c9ef1734c1c006f746bbeb0070d200417b8b2e308568f4d56de654fc5b399cb50fffd704aca2d1629e0c57c4deaf8c1258fc8f490bf9a581b0afbd9e969e9e047d0abb6bf2a5802dc80b30827eac0c5f16165e200a1a41d282afef9e41c0165d2e141f00940a604080696b9e610104 = true := by decide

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
      | 0, _ => exact basis_syn_15
      | 1, _ => exact basis_syn_14
      | 2, _ => exact basis_syn_13
      | 3, _ => exact basis_syn_12
    · intro b r _ _ _; rw [synBit100_zero]; simp

private theorem baseQ_eq_0 : evalListXor B_OUTER.reverse 0 0 = 0x0 := by decide
private theorem baseS_eq_0 : evalListXor S_OUTER.reverse 0 0 = 0x0 := by decide
private theorem chunk_0_0 : checkChunk [0, 264, 650, 658, 791, 906, 922, 1104, 1170, 1368, 1560, 1588, 1730, 1746, 1852, 2185, 2428, 2852, 3054, 3155, 3305, 3388, 3521, 3566, 3908] S_INNER_10 0 0x0 = true := by decide
private theorem chunk_0_1 : checkChunk [0, 264, 650, 658, 791, 906, 922, 1104, 1170, 1368, 1560, 1588, 1730, 1746, 1852, 2185, 2428, 2852, 3054, 3155, 3305, 3388, 3521, 3566, 3908] S_INNER_10 1 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c = true := by decide
private theorem chunk_0_2 : checkChunk [0, 264, 650, 658, 791, 906, 922, 1104, 1170, 1368, 1560, 1588, 1730, 1746, 1852, 2185, 2428, 2852, 3054, 3155, 3305, 3388, 3521, 3566, 3908] S_INNER_10 2 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 = true := by decide
private theorem chunk_0_3 : checkChunk [0, 264, 650, 658, 791, 906, 922, 1104, 1170, 1368, 1560, 1588, 1730, 1746, 1852, 2185, 2428, 2852, 3054, 3155, 3305, 3388, 3521, 3566, 3908] S_INNER_10 3 0x565d766a101ae9a04c60e0169b0b5882df1c3262e63f7060dc3ee93ab261fa0474062f9e05819f023b7d62dfe5abb4f88eb22284a849169f56564036f0fe5a8876fab7ac350ef7fb812f4ded3b984782b4501a4933d2aa3d200238c2a25627087fe24d5e00e2914196f269c7210243daddba0fa8f6dac286041c93ddd6c0620412c8c498c51e8b09b3d5861004a461c06a191b650680249a102c07619c13130c54947f674412047c20c829a54d437ba05c8cf5d9552d801664b634524cdcaa0030022a413ef5a1965c8f92c61a69d7114a0ed1a99dac66da8a440f1462cb808c0ae5962d61940e206d7f822a92200000208c50ac610a1e20dad5482b92204184 = true := by decide
theorem chunk_0 : checkChunk [0, 264, 650, 658, 791, 906, 922, 1104, 1170, 1368, 1560, 1588, 1730, 1746, 1852, 2185, 2428, 2852, 3054, 3155, 3305, 3388, 3521, 3566, 3908] S_INNER 0 0x0 = true := by
  have hx0 : (0x0 ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 := by decide
  have hx1 : (0x0 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c := by decide
  have hx2 : (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x565d766a101ae9a04c60e0169b0b5882df1c3262e63f7060dc3ee93ab261fa0474062f9e05819f023b7d62dfe5abb4f88eb22284a849169f56564036f0fe5a8876fab7ac350ef7fb812f4ded3b984782b4501a4933d2aa3d200238c2a25627087fe24d5e00e2914196f269c7210243daddba0fa8f6dac286041c93ddd6c0620412c8c498c51e8b09b3d5861004a461c06a191b650680249a102c07619c13130c54947f674412047c20c829a54d437ba05c8cf5d9552d801664b634524cdcaa0030022a413ef5a1965c8f92c61a69d7114a0ed1a99dac66da8a440f1462cb808c0ae5962d61940e206d7f822a92200000208c50ac610a1e20dad5482b92204184 := by decide
  have h01 : checkChunk [0, 264, 650, 658, 791, 906, 922, 1104, 1170, 1368, 1560, 1588, 1730, 1746, 1852, 2185, 2428, 2852, 3054, 3155, 3305, 3388, 3521, 3566, 3908] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x0 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_0_0, by rw [hx1]; exact chunk_0_1⟩
  have h23 : checkChunk [0, 264, 650, 658, 791, 906, 922, 1104, 1170, 1368, 1560, 1588, 1730, 1746, 1852, 2185, 2428, 2852, 3054, 3155, 3305, 3388, 3521, 3566, 3908] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_0_2, by rw [hx2]; exact chunk_0_3⟩
  change checkChunk [0, 264, 650, 658, 791, 906, 922, 1104, 1170, 1368, 1560, 1588, 1730, 1746, 1852, 2185, 2428, 2852, 3054, 3155, 3305, 3388, 3521, 3566, 3908] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x0 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_0_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (0, 0x0, [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50]),
  (264, 0x8388d40108, [0, 5, 9, 59, 63, 73], [0, 5, 9, 59, 63, 73], [0, 5, 9, 59, 63, 73]),
  (650, 0xc502840d14, [0, 2, 9, 59, 62, 10, 37, 36, 64, 70, 49], [0, 2, 9, 59, 62, 10, 37, 36, 64, 70, 49], [0, 2, 9, 59, 62, 10, 37, 36, 64, 70, 49]),
  (658, 0x13c1cc1494, [0, 4, 9, 15, 73, 10, 57, 82, 84], [0, 4, 9, 15, 73, 10, 57, 82, 84], [0, 4, 9, 15, 73, 10, 57, 82, 84]),
  (791, 0xa08f6c268c, [0, 4, 5, 51, 7, 10, 38, 72, 42, 16, 33, 40, 58], [0, 4, 5, 17, 7, 10, 42, 40, 44, 16, 81, 33, 46], [0, 4, 5, 17, 7, 10, 36, 52, 40, 58, 81, 33, 16]),
  (906, 0x4579b4051c, [0, 4, 8, 18, 10, 82, 24, 29, 20, 83, 73], [0, 4, 8, 18, 40, 49, 10, 25, 83, 66, 20, 43], [0, 4, 8, 18, 40, 49, 10, 20, 29, 75, 13, 28]),
  (922, 0x904918159c, [0, 1, 9, 73, 10, 83, 40, 66, 36, 37, 82], [0, 1, 9, 73, 10, 83, 40, 17, 57, 82, 36, 35], [0, 1, 9, 73, 10, 83, 34, 17, 66, 82, 36, 37]),
  (1104, 0x73b0bc18a2, [0, 7, 10, 72, 47, 76, 81, 64, 12, 16, 32, 41, 18, 15], [0, 7, 10, 64, 12, 16, 13, 47, 72, 25, 18, 33, 43], [0, 7, 10, 64, 12, 16, 25, 41, 33, 61, 18]),
  (1170, 0x78f4c0c92, [0, 1, 7, 10, 47, 50, 72, 74, 79], [0, 1, 7, 10, 47, 50, 72, 74, 79], [0, 1, 7, 10, 47, 50, 72, 74, 79]),
  (1368, 0xf0386819aa, [0, 1, 4, 8, 18, 33, 41, 61], [0, 1, 4, 8, 18, 33, 41, 61], [0, 1, 4, 8, 18, 33, 41, 61]),
  (1560, 0xc28dc80186, [0, 5, 8, 47, 72, 79, 74], [0, 5, 8, 47, 72, 79, 74], [0, 5, 8, 47, 72, 79, 74]),
  (1588, 0x5f28a402c6, [0, 5, 7, 24, 58, 9, 14, 46, 43, 63, 31, 48, 18], [0, 5, 7, 24, 58, 9, 14, 63, 43, 82, 31, 12, 18], [0, 5, 7, 24, 58, 9, 14, 63, 64, 48, 82, 31, 65]),
  (1730, 0x6071700c36, [0, 1, 10, 47, 72, 79, 74], [0, 1, 10, 47, 72, 79, 74], [0, 1, 10, 47, 72, 79, 74]),
  (1746, 0xb541dc1cb6, [0, 4, 7, 59, 8, 18, 25, 21, 54, 80, 58, 33], [0, 4, 7, 9, 15, 20, 8, 18, 58, 80, 14, 59], [0, 4, 7, 9, 15, 20, 8, 18, 66, 80, 10, 41, 14, 25]),
  (1852, 0xdca07003ce, [0, 1, 2, 10, 4, 9, 84, 57, 82], [0, 1, 2, 54, 4, 9, 58, 82, 84, 57, 10], [0, 1, 2, 10, 4, 9, 84, 57, 82]),
  (2185, 0xfe42702911, [0, 3, 5, 9, 63, 14, 30, 48, 67, 52, 77, 79, 66], [0, 3, 5, 9, 63, 14, 25, 84, 77, 79, 52], [0, 3, 5, 9, 63, 14, 52, 79, 84, 77]),
  (2428, 0xa9968c03e9, [0, 3, 4, 18, 30, 70, 6, 38, 57, 59, 10, 50], [0, 3, 4, 18, 30, 70, 6, 10, 84, 57, 82], [0, 3, 4, 41, 6, 48, 57, 82, 84, 10]),
  (2852, 0xcd9b540a4d, [0, 5, 6, 17, 34, 68, 51], [0, 5, 6, 17, 34, 68, 51], [0, 5, 6, 17, 34, 68, 51]),
  (3054, 0xba5740177d, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
  (3155, 0x110ce434a3, [0, 3, 4, 18, 39, 5, 22, 56, 73], [0, 3, 4, 18, 39, 41, 46, 61, 5, 22, 56, 73], [0, 3, 4, 18, 39, 61, 41, 70, 5, 10, 56, 73, 22]),
  (3305, 0x825aac3173, [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50]),
  (3388, 0xf169c0bcb, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (3521, 0xdb4ab4203b, [0, 4, 7, 9, 10, 37, 69, 47, 14, 58, 79, 44, 70, 40], [0, 4, 7, 9, 10, 48, 79, 70, 58, 44], [0, 4, 7, 15, 62, 60, 10, 58, 54, 48, 70, 37]),
  (3566, 0xae19c00f7b, [0, 9, 10, 16, 12, 30, 19, 24, 17, 77], [0, 9, 10, 19, 73, 59, 16, 58, 12, 30, 23, 77, 17, 24], [0, 9, 10, 16, 12, 30, 35, 23, 24, 77, 19, 17]),
  (3908, 0xb18388122f, [0, 1, 2, 47, 79, 10, 4, 9, 5, 78, 63, 59], [0, 1, 2, 47, 79, 4, 9, 59, 63, 73], [0, 1, 2, 47, 79, 10, 4, 9, 59, 63, 73]),
]
private theorem chunk_0_hits_killed :
    ([0, 264, 650, 658, 791, 906, 922, 1104, 1170, 1368, 1560, 1588, 1730, 1746, 1852, 2185, 2428, 2852, 3054, 3155, 3305, 3388, 3521, 3566, 3908]).all (fun idx12 =>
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
  have hcc := checkChunk_spec [0, 264, 650, 658, 791, 906, 922, 1104, 1170, 1368, 1560, 1588, 1730, 1746, 1852, 2185, 2428, 2852, 3054, 3155, 3305, 3388, 3521, 3566, 3908] S_INNER 0 0x0 chunk_0 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((0 <<< 12) ||| idx12)) (evalSliceS ((0 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([0, 264, 650, 658, 791, 906, 922, 1104, 1170, 1368, 1560, 1588, 1730, 1746, 1852, 2185, 2428, 2852, 3054, 3155, 3305, 3388, 3521, 3566, 3908] : List Nat) := by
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

private theorem baseQ_eq_1 : evalListXor B_OUTER.reverse 1 0 = 0x17108c4000 := by decide
private theorem baseS_eq_1 : evalListXor S_OUTER.reverse 1 0 = 0x6ce2b14303e98d8fdcaf1260b152239be18c17c8cde88fb50e7bb187bed7fa681998b2854c0b38d5a3655da8523c363cfdcb3ea0501423e88b656a5bac8989401d6adec41119a0569a57ad33d445028315d21200f3db1d72d3aaa34f3f7a2ba87c03eaf3850a9e79116f2f6de5e6590807f70cc2bf2fb4efd414c4a4cd6979cc58cb25964fee824fa4cfcf1269097fca6e7f32973709183ad61a21dc5fd2df001fe80d27a2f14c6d212d79c07e4379a8eb89f41f45080657f0fe342f58ceaf8c3200ebe97f8079a392b0e6bdbd8104c74a068219d7eeac85bfca0b1ba36bad8c0a16565e41121e40845f7def8c20618020c3d0f1c1980e2050d7f86f9c202104 := by decide
private theorem chunk_1_0 : checkChunk [43, 68, 1001, 1665, 1678, 1810, 1876, 2064, 2298, 2328, 2546, 2664, 2672, 2771, 2912, 3192, 3424, 3592, 3624, 3840] S_INNER_10 0 0x6ce2b14303e98d8fdcaf1260b152239be18c17c8cde88fb50e7bb187bed7fa681998b2854c0b38d5a3655da8523c363cfdcb3ea0501423e88b656a5bac8989401d6adec41119a0569a57ad33d445028315d21200f3db1d72d3aaa34f3f7a2ba87c03eaf3850a9e79116f2f6de5e6590807f70cc2bf2fb4efd414c4a4cd6979cc58cb25964fee824fa4cfcf1269097fca6e7f32973709183ad61a21dc5fd2df001fe80d27a2f14c6d212d79c07e4379a8eb89f41f45080657f0fe342f58ceaf8c3200ebe97f8079a392b0e6bdbd8104c74a068219d7eeac85bfca0b1ba36bad8c0a16565e41121e40845f7def8c20618020c3d0f1c1980e2050d7f86f9c202104 = true := by decide
private theorem chunk_1_1 : checkChunk [43, 68, 1001, 1665, 1678, 1810, 1876, 2064, 2298, 2328, 2546, 2664, 2672, 2771, 2912, 3192, 3424, 3592, 3624, 3840] S_INNER_10 1 0x593f9004739ee81bcff26d561742a9f53e842f1631cf21b045a16d332b459ba871c308c611951d407efdf9ed6ace84e65adb5885da97097e02da1956f1df96881bf78decd10e65af75825dee39d004884056eb4f5bc6781f78c2397df55ea5c87ff30c5640e29b8014602d296d83815f4faa57862a5ec4bdaece832d4ada89201141617be00e9f1891e56f10005b80296f39152020cc1804629a7e6fcaa13d0068e28c069282065150801ff0c72408267ce350c828118462c4e231b99c04040050b2d3801875108c01821b005b87183a4030327b3020108525e5ec3fa08449e82db06b03c010060192d8c2138201a0980d492c86e00a0640105288468601e008 = true := by decide
private theorem chunk_1_2 : checkChunk [43, 68, 1001, 1665, 1678, 1810, 1876, 2064, 2298, 2328, 2546, 2664, 2672, 2771, 2912, 3192, 3424, 3592, 3624, 3840] S_INNER_10 2 0xf62e66e638401bb83928d408c49f177e1981d74d7f051d0999f8409992461ac05c527581414824245809b328f65301ed4697a0172de1fe1548c59600121cc006d0d3a40e4009254f4ad10030248430af406f1066814d22258c001bf570882c00011410840000ac1829244ee4c81c2859210582edc84063baad210f09c1aeb240389a5e3251014112230e90004ffe1e905200e45264c3c9e72b6790e56b22e0c3c76f361d690022d704836558a677386206fa5117d3c0474a05405ebd0d8ae0060b0f9c12680b11a5d0d89c641eecf2b0a3ee3d2ad8c765fafa1e32bc24fc9642755fd2ea1840821ffa740391021a0982dc57c2a81001860ca87c06d1421a18c = true := by decide
private theorem chunk_1_3 : checkChunk [43, 68, 1001, 1665, 1678, 1810, 1876, 2064, 2298, 2328, 2546, 2664, 2672, 2771, 2912, 3192, 3424, 3592, 3624, 3840] S_INNER_10 3 0x3abfc72913f3642f90cff2762a597b193e9025aa2bd7ffd5d24558bd0cb6006c6d9e9d1b498aa7d798183f77b79782c473791c24f85d3577dd332a6d5c77d3c86b906968241757ad1b78e0deefdd4501a1820849c009b74ff3a89b8d9d2c0ca003e1a7ad85e80f38879d46aac4e41ad2da4d036a49f57669d00857791ba91bc84a03e10e8af00946171a49026dad1e0a046629f231893ca0c63626bdc3c1cc0c4b7c7240e6e3481101e5506533000208b70501c6102586419448007d1412058c0202c1a84175d835ce3f747ba7e8d3d6000853b04a42ca5f358e040fc1a02d0000f3c07320861060e920ffc51e006180004f805da09210008a02b0440e006080 = true := by decide
theorem chunk_1 : checkChunk [43, 68, 1001, 1665, 1678, 1810, 1876, 2064, 2298, 2328, 2546, 2664, 2672, 2771, 2912, 3192, 3424, 3592, 3624, 3840] S_INNER 0 0x6ce2b14303e98d8fdcaf1260b152239be18c17c8cde88fb50e7bb187bed7fa681998b2854c0b38d5a3655da8523c363cfdcb3ea0501423e88b656a5bac8989401d6adec41119a0569a57ad33d445028315d21200f3db1d72d3aaa34f3f7a2ba87c03eaf3850a9e79116f2f6de5e6590807f70cc2bf2fb4efd414c4a4cd6979cc58cb25964fee824fa4cfcf1269097fca6e7f32973709183ad61a21dc5fd2df001fe80d27a2f14c6d212d79c07e4379a8eb89f41f45080657f0fe342f58ceaf8c3200ebe97f8079a392b0e6bdbd8104c74a068219d7eeac85bfca0b1ba36bad8c0a16565e41121e40845f7def8c20618020c3d0f1c1980e2050d7f86f9c202104 = true := by
  have hx0 : (0x6ce2b14303e98d8fdcaf1260b152239be18c17c8cde88fb50e7bb187bed7fa681998b2854c0b38d5a3655da8523c363cfdcb3ea0501423e88b656a5bac8989401d6adec41119a0569a57ad33d445028315d21200f3db1d72d3aaa34f3f7a2ba87c03eaf3850a9e79116f2f6de5e6590807f70cc2bf2fb4efd414c4a4cd6979cc58cb25964fee824fa4cfcf1269097fca6e7f32973709183ad61a21dc5fd2df001fe80d27a2f14c6d212d79c07e4379a8eb89f41f45080657f0fe342f58ceaf8c3200ebe97f8079a392b0e6bdbd8104c74a068219d7eeac85bfca0b1ba36bad8c0a16565e41121e40845f7def8c20618020c3d0f1c1980e2050d7f86f9c202104 ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0xf62e66e638401bb83928d408c49f177e1981d74d7f051d0999f8409992461ac05c527581414824245809b328f65301ed4697a0172de1fe1548c59600121cc006d0d3a40e4009254f4ad10030248430af406f1066814d22258c001bf570882c00011410840000ac1829244ee4c81c2859210582edc84063baad210f09c1aeb240389a5e3251014112230e90004ffe1e905200e45264c3c9e72b6790e56b22e0c3c76f361d690022d704836558a677386206fa5117d3c0474a05405ebd0d8ae0060b0f9c12680b11a5d0d89c641eecf2b0a3ee3d2ad8c765fafa1e32bc24fc9642755fd2ea1840821ffa740391021a0982dc57c2a81001860ca87c06d1421a18c := by decide
  have hx1 : (0x6ce2b14303e98d8fdcaf1260b152239be18c17c8cde88fb50e7bb187bed7fa681998b2854c0b38d5a3655da8523c363cfdcb3ea0501423e88b656a5bac8989401d6adec41119a0569a57ad33d445028315d21200f3db1d72d3aaa34f3f7a2ba87c03eaf3850a9e79116f2f6de5e6590807f70cc2bf2fb4efd414c4a4cd6979cc58cb25964fee824fa4cfcf1269097fca6e7f32973709183ad61a21dc5fd2df001fe80d27a2f14c6d212d79c07e4379a8eb89f41f45080657f0fe342f58ceaf8c3200ebe97f8079a392b0e6bdbd8104c74a068219d7eeac85bfca0b1ba36bad8c0a16565e41121e40845f7def8c20618020c3d0f1c1980e2050d7f86f9c202104 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x593f9004739ee81bcff26d561742a9f53e842f1631cf21b045a16d332b459ba871c308c611951d407efdf9ed6ace84e65adb5885da97097e02da1956f1df96881bf78decd10e65af75825dee39d004884056eb4f5bc6781f78c2397df55ea5c87ff30c5640e29b8014602d296d83815f4faa57862a5ec4bdaece832d4ada89201141617be00e9f1891e56f10005b80296f39152020cc1804629a7e6fcaa13d0068e28c069282065150801ff0c72408267ce350c828118462c4e231b99c04040050b2d3801875108c01821b005b87183a4030327b3020108525e5ec3fa08449e82db06b03c010060192d8c2138201a0980d492c86e00a0640105288468601e008 := by decide
  have hx2 : (0xf62e66e638401bb83928d408c49f177e1981d74d7f051d0999f8409992461ac05c527581414824245809b328f65301ed4697a0172de1fe1548c59600121cc006d0d3a40e4009254f4ad10030248430af406f1066814d22258c001bf570882c00011410840000ac1829244ee4c81c2859210582edc84063baad210f09c1aeb240389a5e3251014112230e90004ffe1e905200e45264c3c9e72b6790e56b22e0c3c76f361d690022d704836558a677386206fa5117d3c0474a05405ebd0d8ae0060b0f9c12680b11a5d0d89c641eecf2b0a3ee3d2ad8c765fafa1e32bc24fc9642755fd2ea1840821ffa740391021a0982dc57c2a81001860ca87c06d1421a18c ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x3abfc72913f3642f90cff2762a597b193e9025aa2bd7ffd5d24558bd0cb6006c6d9e9d1b498aa7d798183f77b79782c473791c24f85d3577dd332a6d5c77d3c86b906968241757ad1b78e0deefdd4501a1820849c009b74ff3a89b8d9d2c0ca003e1a7ad85e80f38879d46aac4e41ad2da4d036a49f57669d00857791ba91bc84a03e10e8af00946171a49026dad1e0a046629f231893ca0c63626bdc3c1cc0c4b7c7240e6e3481101e5506533000208b70501c6102586419448007d1412058c0202c1a84175d835ce3f747ba7e8d3d6000853b04a42ca5f358e040fc1a02d0000f3c07320861060e920ffc51e006180004f805da09210008a02b0440e006080 := by decide
  have h01 : checkChunk [43, 68, 1001, 1665, 1678, 1810, 1876, 2064, 2298, 2328, 2546, 2664, 2672, 2771, 2912, 3192, 3424, 3592, 3624, 3840] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x6ce2b14303e98d8fdcaf1260b152239be18c17c8cde88fb50e7bb187bed7fa681998b2854c0b38d5a3655da8523c363cfdcb3ea0501423e88b656a5bac8989401d6adec41119a0569a57ad33d445028315d21200f3db1d72d3aaa34f3f7a2ba87c03eaf3850a9e79116f2f6de5e6590807f70cc2bf2fb4efd414c4a4cd6979cc58cb25964fee824fa4cfcf1269097fca6e7f32973709183ad61a21dc5fd2df001fe80d27a2f14c6d212d79c07e4379a8eb89f41f45080657f0fe342f58ceaf8c3200ebe97f8079a392b0e6bdbd8104c74a068219d7eeac85bfca0b1ba36bad8c0a16565e41121e40845f7def8c20618020c3d0f1c1980e2050d7f86f9c202104 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_1_0, by rw [hx1]; exact chunk_1_1⟩
  have h23 : checkChunk [43, 68, 1001, 1665, 1678, 1810, 1876, 2064, 2298, 2328, 2546, 2664, 2672, 2771, 2912, 3192, 3424, 3592, 3624, 3840] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0xf62e66e638401bb83928d408c49f177e1981d74d7f051d0999f8409992461ac05c527581414824245809b328f65301ed4697a0172de1fe1548c59600121cc006d0d3a40e4009254f4ad10030248430af406f1066814d22258c001bf570882c00011410840000ac1829244ee4c81c2859210582edc84063baad210f09c1aeb240389a5e3251014112230e90004ffe1e905200e45264c3c9e72b6790e56b22e0c3c76f361d690022d704836558a677386206fa5117d3c0474a05405ebd0d8ae0060b0f9c12680b11a5d0d89c641eecf2b0a3ee3d2ad8c765fafa1e32bc24fc9642755fd2ea1840821ffa740391021a0982dc57c2a81001860ca87c06d1421a18c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_1_2, by rw [hx2]; exact chunk_1_3⟩
  change checkChunk [43, 68, 1001, 1665, 1678, 1810, 1876, 2064, 2298, 2328, 2546, 2664, 2672, 2771, 2912, 3192, 3424, 3592, 3624, 3840] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x6ce2b14303e98d8fdcaf1260b152239be18c17c8cde88fb50e7bb187bed7fa681998b2854c0b38d5a3655da8523c363cfdcb3ea0501423e88b656a5bac8989401d6adec41119a0569a57ad33d445028315d21200f3db1d72d3aaa34f3f7a2ba87c03eaf3850a9e79116f2f6de5e6590807f70cc2bf2fb4efd414c4a4cd6979cc58cb25964fee824fa4cfcf1269097fca6e7f32973709183ad61a21dc5fd2df001fe80d27a2f14c6d212d79c07e4379a8eb89f41f45080657f0fe342f58ceaf8c3200ebe97f8079a392b0e6bdbd8104c74a068219d7eeac85bfca0b1ba36bad8c0a16565e41121e40845f7def8c20618020c3d0f1c1980e2050d7f86f9c202104 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_1_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (43, 0x268dbc7540, [0, 3, 4, 18, 39, 61, 41, 70, 5, 10, 56, 73, 22], [0, 3, 4, 18, 39, 5, 22, 56, 73], [0, 3, 4, 18, 39, 41, 46, 61, 5, 22, 56, 73]),
  (68, 0xb8ecf44220, [0, 1, 2, 10, 3, 9, 73, 59, 63], [0, 1, 2, 72, 47, 31, 46, 10, 3, 16, 59, 9, 51], [0, 1, 2, 10, 3, 17, 51, 43, 73, 59, 16, 37]),
  (1001, 0x8b35d0617c, [0, 1, 2, 31, 54, 76, 4, 66, 71, 63, 6, 48], [0, 1, 2, 31, 54, 76, 4, 77, 71, 48, 6, 63], [0, 1, 2, 31, 54, 76, 4, 48, 63, 6, 21]),
  (1665, 0x74a5d87816, [0, 1, 2, 10, 3, 11, 29, 45, 19, 66, 27, 44, 38, 9, 23], [0, 1, 2, 10, 3, 9, 63, 45, 23, 8, 46, 11, 38, 19], [0, 1, 2, 74, 47, 31, 3, 11, 38, 5, 66, 46, 10]),
  (1678, 0xdb6e604716, [0, 4, 7, 9, 10, 18, 17, 36, 35, 13, 23, 44], [0, 4, 7, 9, 10, 24, 13, 23, 44, 35], [0, 4, 7, 9, 10, 18, 30, 35, 44, 13, 23]),
  (1810, 0x93f3704c8e, [0, 4, 7, 9, 10, 47, 57, 28, 51, 71, 43], [0, 4, 7, 9, 10, 47, 57, 51, 28, 71, 43], [0, 4, 7, 15, 62, 13, 10, 28, 51, 71]),
  (1876, 0xf9e9e842ae, [0, 3, 4, 61, 33, 5, 9, 15, 59, 73, 56], [0, 3, 4, 61, 33, 5, 9, 15, 59, 73, 56], [0, 3, 4, 61, 33, 5, 9, 15, 59, 73, 56]),
  (2064, 0x486a605081, [0, 4, 5, 68, 6, 9, 59, 63, 73], [0, 4, 5, 78, 14, 9, 20, 63, 73, 59], [0, 4, 5, 68, 6, 9, 59, 63, 73]),
  (2298, 0xe53eb85df1, [0, 4, 9, 15, 59, 44, 10, 17, 47, 82, 54, 36, 11], [0, 4, 9, 15, 59, 10, 49, 66, 82, 36], [0, 4, 9, 15, 59, 44, 10, 42, 25, 66, 68, 36]),
  (2328, 0xcbe2b45189, [0, 3, 5, 9, 59, 73, 63], [0, 3, 5, 9, 59, 73, 63], [0, 3, 5, 9, 59, 73, 63]),
  (2546, 0x66b66c5cf9, [0, 1, 9, 59, 10, 27, 61, 33, 36, 82, 26, 51], [0, 1, 9, 59, 10, 27, 61, 33, 36, 82, 26, 51], [0, 1, 9, 59, 10, 27, 61, 33, 36, 82, 26, 51]),
  (2664, 0xf6ff744965, [0, 1, 2, 10, 4, 82, 36, 37, 66], [0, 1, 2, 10, 4, 82, 36, 37, 66], [0, 1, 2, 74, 47, 31, 7, 10, 4, 5, 66, 37, 61]),
  (2672, 0x203c3c50e5, [0, 6, 7, 37, 36, 55, 60, 16, 9, 10, 59, 17, 63], [0, 6, 7, 16, 9, 59, 63, 73], [0, 6, 7, 16, 9, 59, 63, 73]),
  (2771, 0x48b9c46cb5, [0, 1, 2, 47, 79, 4, 9, 15, 62], [0, 1, 2, 47, 79, 10, 4, 9, 15, 62], [0, 1, 2, 47, 79, 10, 4, 9, 15, 62]),
  (2912, 0x7577a0486d, [0, 5, 9, 63, 17, 51, 36, 82, 37, 66], [0, 5, 9, 63, 17, 51, 36, 82, 37, 66], [0, 5, 9, 63, 17, 51, 36, 82, 37, 66]),
  (3192, 0x37815841e3, [0, 3, 4, 18, 39, 41, 46, 61, 5, 22, 56, 73], [0, 3, 4, 18, 39, 61, 41, 70, 5, 10, 56, 73, 22], [0, 3, 4, 18, 39, 5, 22, 56, 73]),
  (3424, 0x613920506b, [0, 1, 4, 18, 33, 69, 9, 58, 59, 63, 73], [0, 1, 4, 39, 9, 59, 63, 73], [0, 1, 4, 18, 33, 69, 9, 59, 63, 73]),
  (3592, 0x8ae7a85107, [0, 3, 5, 9, 59, 73, 63], [0, 3, 5, 9, 59, 73, 63], [0, 3, 5, 9, 59, 73, 63]),
  (3624, 0x507f644147, [0, 3, 4, 9, 15, 74, 48, 76, 33, 56], [0, 3, 4, 9, 15, 74, 48, 76, 33, 56], [0, 3, 4, 9, 15, 74, 48, 76, 33, 56]),
  (3840, 0x96f7c500f, [0, 1, 2, 31, 5, 71, 23, 59, 46, 63, 9, 73], [0, 1, 2, 31, 5, 71, 23, 59, 46, 63, 9, 73], [0, 1, 2, 31, 5, 71, 23, 59, 46, 63, 9, 73]),
]
private theorem chunk_1_hits_killed :
    ([43, 68, 1001, 1665, 1678, 1810, 1876, 2064, 2298, 2328, 2546, 2664, 2672, 2771, 2912, 3192, 3424, 3592, 3624, 3840]).all (fun idx12 =>
      chunk_1_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x17108c4000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((1 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x17108c4000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 1 = 1 from rfl, baseQ_eq_1]
  have hseq : evalSliceS ((1 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x6ce2b14303e98d8fdcaf1260b152239be18c17c8cde88fb50e7bb187bed7fa681998b2854c0b38d5a3655da8523c363cfdcb3ea0501423e88b656a5bac8989401d6adec41119a0569a57ad33d445028315d21200f3db1d72d3aaa34f3f7a2ba87c03eaf3850a9e79116f2f6de5e6590807f70cc2bf2fb4efd414c4a4cd6979cc58cb25964fee824fa4cfcf1269097fca6e7f32973709183ad61a21dc5fd2df001fe80d27a2f14c6d212d79c07e4379a8eb89f41f45080657f0fe342f58ceaf8c3200ebe97f8079a392b0e6bdbd8104c74a068219d7eeac85bfca0b1ba36bad8c0a16565e41121e40845f7def8c20618020c3d0f1c1980e2050d7f86f9c202104 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 1 = 1 from rfl, baseS_eq_1]
  have hcc := checkChunk_spec [43, 68, 1001, 1665, 1678, 1810, 1876, 2064, 2298, 2328, 2546, 2664, 2672, 2771, 2912, 3192, 3424, 3592, 3624, 3840] S_INNER 0 0x6ce2b14303e98d8fdcaf1260b152239be18c17c8cde88fb50e7bb187bed7fa681998b2854c0b38d5a3655da8523c363cfdcb3ea0501423e88b656a5bac8989401d6adec41119a0569a57ad33d445028315d21200f3db1d72d3aaa34f3f7a2ba87c03eaf3850a9e79116f2f6de5e6590807f70cc2bf2fb4efd414c4a4cd6979cc58cb25964fee824fa4cfcf1269097fca6e7f32973709183ad61a21dc5fd2df001fe80d27a2f14c6d212d79c07e4379a8eb89f41f45080657f0fe342f58ceaf8c3200ebe97f8079a392b0e6bdbd8104c74a068219d7eeac85bfca0b1ba36bad8c0a16565e41121e40845f7def8c20618020c3d0f1c1980e2050d7f86f9c202104 chunk_1 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((1 <<< 12) ||| idx12)) (evalSliceS ((1 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([43, 68, 1001, 1665, 1678, 1810, 1876, 2064, 2298, 2328, 2546, 2664, 2672, 2771, 2912, 3192, 3424, 3592, 3624, 3840] : List Nat) := by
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

private theorem baseQ_eq_2 : evalListXor B_OUTER.reverse 2 0 = 0xd87df48000 := by decide
private theorem baseS_eq_2 : evalListXor S_OUTER.reverse 2 0 = 0x2f116accf1f514a46e68cb1f23bb0a98fcdd288cbd3f2e28187cef59b235a1a466ee3bfc5cf9b896a52d56d8ef0c685ba725e37d80ba8f7ca14795342f6a0e08142d0f13a2f98bfa8d4fc67bebed267f45f061072bb0e46a5aec9db372047ee000540f36106424dff37aa49f83e1c256b7d20c31cc41773922c03de80c0835081bdb6be51f7e82273855a290c4d3c5e1a94050a502f876f6f2b0430c4fb22c00746f793e82714865c5803fba09141af56329af19388e6ce584fc8da5d2c8a60c40d8fa8726f64c8015bd8d8462795d2864268bc1ac0d47f263b5e42dea5b896472d1bd2e811e0600bfad30838240810e5009b8f5210212408b278dc69460a18c := by decide
private theorem chunk_2_0 : checkChunk [66, 293, 338, 400, 723, 770, 968, 984, 1050, 1210, 1306, 1472, 1680, 1715, 1866, 1874, 1920, 2427, 2523, 2650, 2678, 2748, 2898, 2942, 2979, 3182, 3430, 3479, 4079] S_INNER_10 0 0x2f116accf1f514a46e68cb1f23bb0a98fcdd288cbd3f2e28187cef59b235a1a466ee3bfc5cf9b896a52d56d8ef0c685ba725e37d80ba8f7ca14795342f6a0e08142d0f13a2f98bfa8d4fc67bebed267f45f061072bb0e46a5aec9db372047ee000540f36106424dff37aa49f83e1c256b7d20c31cc41773922c03de80c0835081bdb6be51f7e82273855a290c4d3c5e1a94050a502f876f6f2b0430c4fb22c00746f793e82714865c5803fba09141af56329af19388e6ce584fc8da5d2c8a60c40d8fa8726f64c8015bd8d8462795d2864268bc1ac0d47f263b5e42dea5b896472d1bd2e811e0600bfad30838240810e5009b8f5210212408b278dc69460a18c = true := by decide
private theorem chunk_2_1 : checkChunk [66, 293, 338, 400, 723, 770, 968, 984, 1050, 1210, 1306, 1472, 1680, 1715, 1866, 1874, 1920, 2427, 2523, 2650, 2678, 2748, 2898, 2942, 2979, 3182, 3430, 3479, 4079] S_INNER_10 1 0x1acc4b8b818271307d35b42985ab80f623d510524118802d53a633ed27a7c0640eb581bf01679d0378b5f29dd7feda81003585580a39a5ea28f8e639723c11c012b05c3b62ee4e03629a36a6067820741074984883ad8107f1840781b820f08003a4e993d58c2126f675a6db0b841a01ff8f57755930076b581a7a618bbbc5e452512f08b09e9f700d7f0292ad813a02a8067712153d76c846301cbfdac1ce000365f81fb2020259b42d598ab0736b7bf4430bce5597eed0b0e0883316020d80226ac2ee410325af868f7039847f41d56e103ba34bc3fbf2f99a0309e9b46d0055778073001c1e41a92a8f7f8c6140167d83448200901a20cba2fdef8e416080 = true := by decide
private theorem chunk_2_2 : checkChunk [66, 293, 338, 400, 723, 770, 968, 984, 1050, 1210, 1306, 1472, 1680, 1715, 1866, 1874, 1920, 2427, 2523, 2650, 2678, 2748, 2898, 2942, 2979, 3182, 3430, 3479, 4079] S_INNER_10 2 0x4c913de1919898903155543f1ea0d874fcc92230a727f04d8f98dad795c63a607ab3ae2104e6020143c8904232556e798e87a7dca270b3757eaea60f82c24b48644aeb9757e0b9f8e3b57b4b3de067f6a4248201b07f2b3ad1863f431a76d7887c46a4cdd56eb0676087cf1c2a8659db223558ddafeac5ed5c06e9bc5d7ba7e04099eb9075801479beaa8482a9255bc2c21f6c7713bd5252561c1bde46d2dd0c57f18778f610062594e5702ffd3010dba8cffe1700ba6ec6d456bc615adea7801268e8af7ff68439da00e2ff9e1696c4241eea0ad66f9d2873de0c1d8b7fed8c5f92165e61881061c4550d551e4140165d0f142e619a04001177b5c41c612104 = true := by decide
private theorem chunk_2_3 : checkChunk [66, 293, 338, 400, 723, 770, 968, 984, 1050, 1210, 1306, 1472, 1680, 1715, 1866, 1874, 1920, 2427, 2523, 2650, 2678, 2748, 2898, 2942, 2979, 3182, 3430, 3479, 4079] S_INNER_10 3 0x794c1ca6e1effd0422082b09b8b0521a23c11aee5b005e48c442066300545ba012e81462597827949e5034070aa7dca32997c1f928f399e3f711d502df94548062d7b8bf97f77c010c608b96d07561fdf1a07b4e18624e577aeea571d05259e87fb642681086b59e6588cd58a2e3818c6a6803993a9bb5bf26dcae35dac8570c0913af7dda60092e8b802480c077a421c3594bc00478526ce29c446dd3a13f0c20fb0659c6634c19e548161f445761553fa55ac06da3ecf3e04ab9f79e140c0c70dad0c61803ed1649321f4278108a392e285a6831a12128e9f1eb39889009e878342b03e08a0820d2d2b2a91060810e7085e85940080c6051f2c5ed0640e008 = true := by decide
theorem chunk_2 : checkChunk [66, 293, 338, 400, 723, 770, 968, 984, 1050, 1210, 1306, 1472, 1680, 1715, 1866, 1874, 1920, 2427, 2523, 2650, 2678, 2748, 2898, 2942, 2979, 3182, 3430, 3479, 4079] S_INNER 0 0x2f116accf1f514a46e68cb1f23bb0a98fcdd288cbd3f2e28187cef59b235a1a466ee3bfc5cf9b896a52d56d8ef0c685ba725e37d80ba8f7ca14795342f6a0e08142d0f13a2f98bfa8d4fc67bebed267f45f061072bb0e46a5aec9db372047ee000540f36106424dff37aa49f83e1c256b7d20c31cc41773922c03de80c0835081bdb6be51f7e82273855a290c4d3c5e1a94050a502f876f6f2b0430c4fb22c00746f793e82714865c5803fba09141af56329af19388e6ce584fc8da5d2c8a60c40d8fa8726f64c8015bd8d8462795d2864268bc1ac0d47f263b5e42dea5b896472d1bd2e811e0600bfad30838240810e5009b8f5210212408b278dc69460a18c = true := by
  have hx0 : (0x2f116accf1f514a46e68cb1f23bb0a98fcdd288cbd3f2e28187cef59b235a1a466ee3bfc5cf9b896a52d56d8ef0c685ba725e37d80ba8f7ca14795342f6a0e08142d0f13a2f98bfa8d4fc67bebed267f45f061072bb0e46a5aec9db372047ee000540f36106424dff37aa49f83e1c256b7d20c31cc41773922c03de80c0835081bdb6be51f7e82273855a290c4d3c5e1a94050a502f876f6f2b0430c4fb22c00746f793e82714865c5803fba09141af56329af19388e6ce584fc8da5d2c8a60c40d8fa8726f64c8015bd8d8462795d2864268bc1ac0d47f263b5e42dea5b896472d1bd2e811e0600bfad30838240810e5009b8f5210212408b278dc69460a18c ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x4c913de1919898903155543f1ea0d874fcc92230a727f04d8f98dad795c63a607ab3ae2104e6020143c8904232556e798e87a7dca270b3757eaea60f82c24b48644aeb9757e0b9f8e3b57b4b3de067f6a4248201b07f2b3ad1863f431a76d7887c46a4cdd56eb0676087cf1c2a8659db223558ddafeac5ed5c06e9bc5d7ba7e04099eb9075801479beaa8482a9255bc2c21f6c7713bd5252561c1bde46d2dd0c57f18778f610062594e5702ffd3010dba8cffe1700ba6ec6d456bc615adea7801268e8af7ff68439da00e2ff9e1696c4241eea0ad66f9d2873de0c1d8b7fed8c5f92165e61881061c4550d551e4140165d0f142e619a04001177b5c41c612104 := by decide
  have hx1 : (0x2f116accf1f514a46e68cb1f23bb0a98fcdd288cbd3f2e28187cef59b235a1a466ee3bfc5cf9b896a52d56d8ef0c685ba725e37d80ba8f7ca14795342f6a0e08142d0f13a2f98bfa8d4fc67bebed267f45f061072bb0e46a5aec9db372047ee000540f36106424dff37aa49f83e1c256b7d20c31cc41773922c03de80c0835081bdb6be51f7e82273855a290c4d3c5e1a94050a502f876f6f2b0430c4fb22c00746f793e82714865c5803fba09141af56329af19388e6ce584fc8da5d2c8a60c40d8fa8726f64c8015bd8d8462795d2864268bc1ac0d47f263b5e42dea5b896472d1bd2e811e0600bfad30838240810e5009b8f5210212408b278dc69460a18c ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x1acc4b8b818271307d35b42985ab80f623d510524118802d53a633ed27a7c0640eb581bf01679d0378b5f29dd7feda81003585580a39a5ea28f8e639723c11c012b05c3b62ee4e03629a36a6067820741074984883ad8107f1840781b820f08003a4e993d58c2126f675a6db0b841a01ff8f57755930076b581a7a618bbbc5e452512f08b09e9f700d7f0292ad813a02a8067712153d76c846301cbfdac1ce000365f81fb2020259b42d598ab0736b7bf4430bce5597eed0b0e0883316020d80226ac2ee410325af868f7039847f41d56e103ba34bc3fbf2f99a0309e9b46d0055778073001c1e41a92a8f7f8c6140167d83448200901a20cba2fdef8e416080 := by decide
  have hx2 : (0x4c913de1919898903155543f1ea0d874fcc92230a727f04d8f98dad795c63a607ab3ae2104e6020143c8904232556e798e87a7dca270b3757eaea60f82c24b48644aeb9757e0b9f8e3b57b4b3de067f6a4248201b07f2b3ad1863f431a76d7887c46a4cdd56eb0676087cf1c2a8659db223558ddafeac5ed5c06e9bc5d7ba7e04099eb9075801479beaa8482a9255bc2c21f6c7713bd5252561c1bde46d2dd0c57f18778f610062594e5702ffd3010dba8cffe1700ba6ec6d456bc615adea7801268e8af7ff68439da00e2ff9e1696c4241eea0ad66f9d2873de0c1d8b7fed8c5f92165e61881061c4550d551e4140165d0f142e619a04001177b5c41c612104 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x794c1ca6e1effd0422082b09b8b0521a23c11aee5b005e48c442066300545ba012e81462597827949e5034070aa7dca32997c1f928f399e3f711d502df94548062d7b8bf97f77c010c608b96d07561fdf1a07b4e18624e577aeea571d05259e87fb642681086b59e6588cd58a2e3818c6a6803993a9bb5bf26dcae35dac8570c0913af7dda60092e8b802480c077a421c3594bc00478526ce29c446dd3a13f0c20fb0659c6634c19e548161f445761553fa55ac06da3ecf3e04ab9f79e140c0c70dad0c61803ed1649321f4278108a392e285a6831a12128e9f1eb39889009e878342b03e08a0820d2d2b2a91060810e7085e85940080c6051f2c5ed0640e008 := by decide
  have h01 : checkChunk [66, 293, 338, 400, 723, 770, 968, 984, 1050, 1210, 1306, 1472, 1680, 1715, 1866, 1874, 1920, 2427, 2523, 2650, 2678, 2748, 2898, 2942, 2979, 3182, 3430, 3479, 4079] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x2f116accf1f514a46e68cb1f23bb0a98fcdd288cbd3f2e28187cef59b235a1a466ee3bfc5cf9b896a52d56d8ef0c685ba725e37d80ba8f7ca14795342f6a0e08142d0f13a2f98bfa8d4fc67bebed267f45f061072bb0e46a5aec9db372047ee000540f36106424dff37aa49f83e1c256b7d20c31cc41773922c03de80c0835081bdb6be51f7e82273855a290c4d3c5e1a94050a502f876f6f2b0430c4fb22c00746f793e82714865c5803fba09141af56329af19388e6ce584fc8da5d2c8a60c40d8fa8726f64c8015bd8d8462795d2864268bc1ac0d47f263b5e42dea5b896472d1bd2e811e0600bfad30838240810e5009b8f5210212408b278dc69460a18c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_2_0, by rw [hx1]; exact chunk_2_1⟩
  have h23 : checkChunk [66, 293, 338, 400, 723, 770, 968, 984, 1050, 1210, 1306, 1472, 1680, 1715, 1866, 1874, 1920, 2427, 2523, 2650, 2678, 2748, 2898, 2942, 2979, 3182, 3430, 3479, 4079] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x4c913de1919898903155543f1ea0d874fcc92230a727f04d8f98dad795c63a607ab3ae2104e6020143c8904232556e798e87a7dca270b3757eaea60f82c24b48644aeb9757e0b9f8e3b57b4b3de067f6a4248201b07f2b3ad1863f431a76d7887c46a4cdd56eb0676087cf1c2a8659db223558ddafeac5ed5c06e9bc5d7ba7e04099eb9075801479beaa8482a9255bc2c21f6c7713bd5252561c1bde46d2dd0c57f18778f610062594e5702ffd3010dba8cffe1700ba6ec6d456bc615adea7801268e8af7ff68439da00e2ff9e1696c4241eea0ad66f9d2873de0c1d8b7fed8c5f92165e61881061c4550d551e4140165d0f142e619a04001177b5c41c612104 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_2_2, by rw [hx2]; exact chunk_2_3⟩
  change checkChunk [66, 293, 338, 400, 723, 770, 968, 984, 1050, 1210, 1306, 1472, 1680, 1715, 1866, 1874, 1920, 2427, 2523, 2650, 2678, 2748, 2898, 2942, 2979, 3182, 3430, 3479, 4079] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x2f116accf1f514a46e68cb1f23bb0a98fcdd288cbd3f2e28187cef59b235a1a466ee3bfc5cf9b896a52d56d8ef0c685ba725e37d80ba8f7ca14795342f6a0e08142d0f13a2f98bfa8d4fc67bebed267f45f061072bb0e46a5aec9db372047ee000540f36106424dff37aa49f83e1c256b7d20c31cc41773922c03de80c0835081bdb6be51f7e82273855a290c4d3c5e1a94050a502f876f6f2b0430c4fb22c00746f793e82714865c5803fba09141af56329af19388e6ce584fc8da5d2c8a60c40d8fa8726f64c8015bd8d8462795d2864268bc1ac0d47f263b5e42dea5b896472d1bd2e811e0600bfad30838240810e5009b8f5210212408b278dc69460a18c = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_2_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (66, 0xf6a9289420, [0, 1, 6, 9, 63, 73, 59], [0, 1, 6, 9, 63, 73, 59], [0, 1, 6, 9, 63, 73, 59]),
  (293, 0xeb40b4a248, [0, 1, 4, 39, 7, 10, 47, 50, 41, 75, 19, 83, 43], [0, 1, 4, 8, 18, 69, 7, 10, 47, 50, 19, 58], [0, 1, 4, 8, 18, 69, 7, 75, 19, 37, 48, 83, 10]),
  (338, 0xa3e2b48ca8, [0, 2, 4, 20, 5, 41, 18, 47, 74, 79, 72], [0, 2, 4, 63, 9, 62, 14, 20, 5, 41, 74, 51, 18, 47], [0, 2, 4, 20, 5, 41, 18, 79, 74, 72, 47]),
  (400, 0xd7dd449898, [0, 4, 7, 63, 73, 10, 34, 45, 51, 68, 17], [0, 4, 7, 63, 73, 10, 37, 17, 68, 34, 51], [0, 4, 7, 63, 73, 10, 17, 68, 51, 34]),
  (723, 0xd9efcacb4, [0, 4, 5, 51, 7, 9, 20, 67, 14], [0, 4, 5, 68, 14, 34, 7, 9, 20, 67], [0, 4, 5, 51, 7, 10, 46, 82, 32, 14, 31, 20, 68]),
  (770, 0xc41c888c0c, [0, 4, 10, 37, 82, 26, 45, 12, 20, 50, 71, 74, 79], [0, 4, 10, 37, 82, 84, 81, 45, 12, 20, 54, 72, 74, 16], [0, 4, 10, 37, 82, 84, 12, 44, 19, 72, 38, 79, 74]),
  (968, 0xb3d09c913c, [0, 7, 10, 47, 49, 54, 15, 32, 66, 83], [0, 7, 10, 47, 15, 32, 66, 83, 49], [0, 7, 10, 47, 49, 54, 15, 32, 66, 83]),
  (984, 0x66e03081bc, [0, 1, 2, 47, 72, 74, 79], [0, 1, 2, 47, 72, 74, 79], [0, 1, 2, 47, 72, 74, 79]),
  (1050, 0x86ea708582, [0, 3, 9, 10, 13, 34, 44, 70, 61, 48, 18, 58, 17], [0, 3, 9, 58, 13, 34, 44, 48, 79, 70], [0, 3, 9, 10, 13, 34, 44, 61, 48, 70, 58, 79]),
  (1210, 0x6999095d2, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
  (1306, 0x691408d8a, [0, 1, 6, 73, 59, 7, 36, 58, 10, 47, 50, 72, 13], [0, 1, 6, 73, 59, 7, 36, 66, 47, 74, 72, 79], [0, 1, 6, 73, 59, 7, 36, 66, 47, 74, 72, 79]),
  (1472, 0xa46df8803a, [0, 7, 9, 20, 73, 10, 46, 47, 76], [0, 7, 9, 20, 73, 10, 46, 47, 76], [0, 7, 9, 20, 73, 10, 46, 47, 76]),
  (1680, 0x43e8f48896, [0, 9, 10, 19, 73, 40, 58, 13, 32, 17, 44, 70, 48], [0, 9, 10, 19, 73, 59, 13, 44, 48, 24, 50, 58, 40], [0, 9, 10, 19, 73, 59, 13, 44, 32, 70, 48, 17, 18]),
  (1715, 0x718620b4d6, [0, 1, 5, 23, 66, 25, 37, 43, 58], [0, 1, 5, 23, 66, 25, 37, 43, 58], [0, 1, 5, 23, 66, 25, 37, 43, 58]),
  (1866, 0x616f7c8d2e, [0, 1, 5, 23, 8, 9, 63, 45, 79, 72, 47, 28], [0, 1, 5, 43, 8, 13, 29, 79, 72, 74, 47], [0, 1, 5, 23, 8, 13, 36, 28, 60, 47, 54, 72, 61]),
  (1874, 0xb7ac3494ae, [0, 9, 59, 63, 73], [0, 9, 59, 63, 73], [0, 9, 59, 63, 73]),
  (1920, 0x16a368901e, [0, 4, 7, 9, 20, 67, 14], [0, 4, 7, 9, 20, 67, 14], [0, 4, 7, 9, 20, 67, 14]),
  (2427, 0xddd324b5e9, [0, 1, 4, 61, 41, 7, 24, 12, 10, 27, 44, 78], [0, 1, 4, 61, 41, 7, 24, 10, 27, 78, 44], [0, 1, 4, 61, 41, 7, 24, 10, 27, 78, 44]),
  (2523, 0x5da0c4a5b9, [0, 5, 6, 14, 78, 9, 20, 63, 30, 71, 48], [0, 5, 6, 14, 78, 9, 20, 63, 30, 71, 48], [0, 5, 6, 14, 78, 9, 20, 63, 30, 71, 48]),
  (2650, 0xf3dc8c85a5, [0, 1, 5, 25, 43, 66, 58], [0, 1, 5, 25, 43, 66, 58], [0, 1, 5, 25, 43, 66, 58]),
  (2678, 0x6e79e086e5, [0, 3, 5, 9, 59, 73, 63], [0, 3, 5, 9, 59, 73, 63], [0, 3, 5, 9, 59, 73, 63]),
  (2748, 0x19b5f49bd5, [0, 2, 4, 59, 8, 25, 40, 34, 78, 12, 19, 36], [0, 2, 4, 59, 8, 25, 19, 12, 72, 14], [0, 2, 4, 59, 8, 25, 72, 12, 19, 14]),
  (2898, 0x70545884ad, [0, 4, 5, 6, 8, 23, 31, 57, 46, 38, 66], [0, 4, 5, 6, 8, 23, 31, 46, 66, 38], [0, 4, 5, 6, 8, 27, 10, 44, 30, 66, 23, 46, 31]),
  (2942, 0xedf13487ed, [0, 2, 5, 24, 7, 9, 59, 63, 73], [0, 2, 5, 24, 9, 59, 63, 73], [0, 2, 5, 61, 41, 42, 7, 24, 9, 36, 17, 63, 73]),
  (2979, 0xe335d0bc5d, [0, 1, 3, 26, 46, 5, 66, 7, 47, 10, 76], [0, 1, 3, 26, 46, 5, 66, 7, 47, 10, 76], [0, 1, 3, 26, 46, 5, 66, 7, 47, 10, 76]),
  (3182, 0xacf4288763, [0, 4, 5, 54, 8, 10, 73, 19, 59, 9, 63], [0, 4, 5, 51, 68, 64, 8, 31, 25, 59, 63, 43], [0, 4, 5, 51, 68, 64, 8, 31, 43, 73, 9, 63]),
  (3430, 0x2f7cfc866b, [0, 1, 3, 52, 5, 79, 47, 59, 9, 73, 63], [0, 1, 3, 18, 33, 70, 5, 34, 17, 9, 38, 57, 25, 48], [0, 1, 3, 18, 33, 70, 5, 79, 9, 17, 59, 34, 38]),
  (3479, 0xbc1d74be9b, [0, 4, 5, 17, 51, 53, 7, 9, 43, 10, 60, 77], [0, 4, 5, 17, 51, 53, 7, 9, 43, 10, 46, 60], [0, 4, 5, 17, 51, 53, 7, 9, 43, 10, 60, 77]),
  (4079, 0x28860a77f, [0, 2, 4, 63, 9, 15, 5, 48, 82, 19, 65, 14, 29], [0, 2, 4, 63, 9, 15, 5, 48, 31, 82, 14, 65], [0, 2, 4, 63, 9, 14, 67, 5, 19, 68, 48, 65, 58]),
]
private theorem chunk_2_hits_killed :
    ([66, 293, 338, 400, 723, 770, 968, 984, 1050, 1210, 1306, 1472, 1680, 1715, 1866, 1874, 1920, 2427, 2523, 2650, 2678, 2748, 2898, 2942, 2979, 3182, 3430, 3479, 4079]).all (fun idx12 =>
      chunk_2_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0xd87df48000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((2 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xd87df48000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 2 = 2 from rfl, baseQ_eq_2]
  have hseq : evalSliceS ((2 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x2f116accf1f514a46e68cb1f23bb0a98fcdd288cbd3f2e28187cef59b235a1a466ee3bfc5cf9b896a52d56d8ef0c685ba725e37d80ba8f7ca14795342f6a0e08142d0f13a2f98bfa8d4fc67bebed267f45f061072bb0e46a5aec9db372047ee000540f36106424dff37aa49f83e1c256b7d20c31cc41773922c03de80c0835081bdb6be51f7e82273855a290c4d3c5e1a94050a502f876f6f2b0430c4fb22c00746f793e82714865c5803fba09141af56329af19388e6ce584fc8da5d2c8a60c40d8fa8726f64c8015bd8d8462795d2864268bc1ac0d47f263b5e42dea5b896472d1bd2e811e0600bfad30838240810e5009b8f5210212408b278dc69460a18c := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 2 = 2 from rfl, baseS_eq_2]
  have hcc := checkChunk_spec [66, 293, 338, 400, 723, 770, 968, 984, 1050, 1210, 1306, 1472, 1680, 1715, 1866, 1874, 1920, 2427, 2523, 2650, 2678, 2748, 2898, 2942, 2979, 3182, 3430, 3479, 4079] S_INNER 0 0x2f116accf1f514a46e68cb1f23bb0a98fcdd288cbd3f2e28187cef59b235a1a466ee3bfc5cf9b896a52d56d8ef0c685ba725e37d80ba8f7ca14795342f6a0e08142d0f13a2f98bfa8d4fc67bebed267f45f061072bb0e46a5aec9db372047ee000540f36106424dff37aa49f83e1c256b7d20c31cc41773922c03de80c0835081bdb6be51f7e82273855a290c4d3c5e1a94050a502f876f6f2b0430c4fb22c00746f793e82714865c5803fba09141af56329af19388e6ce584fc8da5d2c8a60c40d8fa8726f64c8015bd8d8462795d2864268bc1ac0d47f263b5e42dea5b896472d1bd2e811e0600bfad30838240810e5009b8f5210212408b278dc69460a18c chunk_2 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((2 <<< 12) ||| idx12)) (evalSliceS ((2 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([66, 293, 338, 400, 723, 770, 968, 984, 1050, 1210, 1306, 1472, 1680, 1715, 1866, 1874, 1920, 2427, 2523, 2650, 2678, 2748, 2898, 2942, 2979, 3182, 3430, 3479, 4079] : List Nat) := by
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

private theorem baseQ_eq_3 : evalListXor B_OUTER.reverse 3 0 = 0xcf6d78c000 := by decide
private theorem baseS_eq_3 : evalListXor S_OUTER.reverse 3 0 = 0x43f3db8ff21c992bb2c7d97f92e929031d513f4470d7a19d16075ede0ce25bcc7f76897910f2804306480b70bd305e675aeeddddd0aeac942a22ff6f83e387480947d1d7b3e02bac17186b483fa824fc50227307d86bf91889463efc4d7e55487c57e5c5956ebaa6e2158bf266079b5eb02500f3736ec3d6f6d4f94cc1614cc443104e73509000689c9a6d82addaba2bc73f623235f16ecc24aa62d01060f3006b87741920800408e4ad467a7757635d88a05b067d866ab27402b98a8a06098072d8116e59763523870d6b39dff859ef2e2009d87be3eb77dc7fef36493024e878c7eb70c00c18403bf24d6c0e60e08e70ca6804e09a1c60dbf075a908408088 := by decide
private theorem chunk_3_0 : checkChunk [30, 278, 459, 699, 846, 936, 1415, 1783, 2235, 2610, 3362, 3421, 3539, 3568, 3658, 3689] S_INNER_10 0 0x43f3db8ff21c992bb2c7d97f92e929031d513f4470d7a19d16075ede0ce25bcc7f76897910f2804306480b70bd305e675aeeddddd0aeac942a22ff6f83e387480947d1d7b3e02bac17186b483fa824fc50227307d86bf91889463efc4d7e55487c57e5c5956ebaa6e2158bf266079b5eb02500f3736ec3d6f6d4f94cc1614cc443104e73509000689c9a6d82addaba2bc73f623235f16ecc24aa62d01060f3006b87741920800408e4ad467a7757635d88a05b067d866ab27402b98a8a06098072d8116e59763523870d6b39dff859ef2e2009d87be3eb77dc7fef36493024e878c7eb70c00c18403bf24d6c0e60e08e70ca6804e09a1c60dbf075a908408088 = true := by decide
private theorem chunk_3_1 : checkChunk [30, 278, 459, 699, 846, 936, 1415, 1783, 2235, 2610, 3362, 3421, 3539, 3568, 3658, 3689] S_INNER_10 1 0x762efac8826bfcbfa19aa64934f9a36dc259079a8cf00f985ddd826a99703a0c172d333a4d6ca5d6dbd0af3585c2ecbdfdfebbf85a2d8602a39d8c62deb598800fda82ff73f7ee55f8cd9b95d23d22f705a68a4870769c75222ea4ce875adb287fa703605086bf5fe71a89b6ee624309f8785bb7e61fb3848c0ebec546d2bc280a9a0a9eff701d3fa9b0cd80c48845c8c679458522346ef2902a3d63851311001c8df53810f34e349500204ace3012d31fcaffd1109fe887401ebc1c4ecca20c106a29073e835c0c143f968439fe45122416b9ba9c2d5777465008124adfc08c5f61d62d410e00012d75f290004121965d409473c10814009b75058012614184 = true := by decide
private theorem chunk_3_2 : checkChunk [30, 278, 459, 699, 846, 936, 1415, 1783, 2235, 2610, 3362, 3421, 3539, 3568, 3658, 3689] S_INNER_10 2 0x20738ca29271151fedfa465faff2fbef1d4535f86acf7ff881e36b502b11c008632b1ca448ed3ad4e0adcdea60695845734c997cf264909df5cbcc542e4bc2087920355346f919ae79e2d678e9a56575b1f6900143a43648022c9c0c250cfc2000454e3e50642e1e71e8e071cf6000d325c2541f10c5710288122d189012de2c1852ce063a6e96361a654b90c02c2408ac605ee024b44a6880063a021900020c48198a5f54e14a48b5c809ef8373697343460a0845b2689124a8884e0210080c206803460076fd9a48b00442239792036e186813018131adcc1407062814400055844000209a0e21400a70ba926121967dccc4dfa0020a2041a04dab80410000 = true := by decide
private theorem chunk_3_3 : checkChunk [30, 278, 459, 699, 846, 936, 1415, 1783, 2235, 2610, 3362, 3421, 3539, 3568, 3658, 3689] S_INNER_10 3 0x15aeade5e206708bfea7396909e27181c24d0d2696e8d1fdca39b7e4be83a1c80b70a6e715731f413d3569af589bea9fd45cff5978e7ba0b7c74bf59731dddc07fbd667b86eedc57963726a50430637ee472694eebb95325a944063eef28724003b5a89b958c2be774e7e2354705d8846d9f0f5b85b40150f2c86a9117a12ec051d88aeb958e8b612f4feb92a97edbebad26795733714a56348665b18c73e00c3f130b7e64920074c4656fdf3a1418fdd42caedf28abeaa410b48dd8c6daa38042da3b2f678394b5db82f9ffc5918efe642ed871e64f8dad563be0222bfba46472227d5da1981660568dcf469c40e08e504638a88190024001253d829a60c10c = true := by decide
theorem chunk_3 : checkChunk [30, 278, 459, 699, 846, 936, 1415, 1783, 2235, 2610, 3362, 3421, 3539, 3568, 3658, 3689] S_INNER 0 0x43f3db8ff21c992bb2c7d97f92e929031d513f4470d7a19d16075ede0ce25bcc7f76897910f2804306480b70bd305e675aeeddddd0aeac942a22ff6f83e387480947d1d7b3e02bac17186b483fa824fc50227307d86bf91889463efc4d7e55487c57e5c5956ebaa6e2158bf266079b5eb02500f3736ec3d6f6d4f94cc1614cc443104e73509000689c9a6d82addaba2bc73f623235f16ecc24aa62d01060f3006b87741920800408e4ad467a7757635d88a05b067d866ab27402b98a8a06098072d8116e59763523870d6b39dff859ef2e2009d87be3eb77dc7fef36493024e878c7eb70c00c18403bf24d6c0e60e08e70ca6804e09a1c60dbf075a908408088 = true := by
  have hx0 : (0x43f3db8ff21c992bb2c7d97f92e929031d513f4470d7a19d16075ede0ce25bcc7f76897910f2804306480b70bd305e675aeeddddd0aeac942a22ff6f83e387480947d1d7b3e02bac17186b483fa824fc50227307d86bf91889463efc4d7e55487c57e5c5956ebaa6e2158bf266079b5eb02500f3736ec3d6f6d4f94cc1614cc443104e73509000689c9a6d82addaba2bc73f623235f16ecc24aa62d01060f3006b87741920800408e4ad467a7757635d88a05b067d866ab27402b98a8a06098072d8116e59763523870d6b39dff859ef2e2009d87be3eb77dc7fef36493024e878c7eb70c00c18403bf24d6c0e60e08e70ca6804e09a1c60dbf075a908408088 ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x20738ca29271151fedfa465faff2fbef1d4535f86acf7ff881e36b502b11c008632b1ca448ed3ad4e0adcdea60695845734c997cf264909df5cbcc542e4bc2087920355346f919ae79e2d678e9a56575b1f6900143a43648022c9c0c250cfc2000454e3e50642e1e71e8e071cf6000d325c2541f10c5710288122d189012de2c1852ce063a6e96361a654b90c02c2408ac605ee024b44a6880063a021900020c48198a5f54e14a48b5c809ef8373697343460a0845b2689124a8884e0210080c206803460076fd9a48b00442239792036e186813018131adcc1407062814400055844000209a0e21400a70ba926121967dccc4dfa0020a2041a04dab80410000 := by decide
  have hx1 : (0x43f3db8ff21c992bb2c7d97f92e929031d513f4470d7a19d16075ede0ce25bcc7f76897910f2804306480b70bd305e675aeeddddd0aeac942a22ff6f83e387480947d1d7b3e02bac17186b483fa824fc50227307d86bf91889463efc4d7e55487c57e5c5956ebaa6e2158bf266079b5eb02500f3736ec3d6f6d4f94cc1614cc443104e73509000689c9a6d82addaba2bc73f623235f16ecc24aa62d01060f3006b87741920800408e4ad467a7757635d88a05b067d866ab27402b98a8a06098072d8116e59763523870d6b39dff859ef2e2009d87be3eb77dc7fef36493024e878c7eb70c00c18403bf24d6c0e60e08e70ca6804e09a1c60dbf075a908408088 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x762efac8826bfcbfa19aa64934f9a36dc259079a8cf00f985ddd826a99703a0c172d333a4d6ca5d6dbd0af3585c2ecbdfdfebbf85a2d8602a39d8c62deb598800fda82ff73f7ee55f8cd9b95d23d22f705a68a4870769c75222ea4ce875adb287fa703605086bf5fe71a89b6ee624309f8785bb7e61fb3848c0ebec546d2bc280a9a0a9eff701d3fa9b0cd80c48845c8c679458522346ef2902a3d63851311001c8df53810f34e349500204ace3012d31fcaffd1109fe887401ebc1c4ecca20c106a29073e835c0c143f968439fe45122416b9ba9c2d5777465008124adfc08c5f61d62d410e00012d75f290004121965d409473c10814009b75058012614184 := by decide
  have hx2 : (0x20738ca29271151fedfa465faff2fbef1d4535f86acf7ff881e36b502b11c008632b1ca448ed3ad4e0adcdea60695845734c997cf264909df5cbcc542e4bc2087920355346f919ae79e2d678e9a56575b1f6900143a43648022c9c0c250cfc2000454e3e50642e1e71e8e071cf6000d325c2541f10c5710288122d189012de2c1852ce063a6e96361a654b90c02c2408ac605ee024b44a6880063a021900020c48198a5f54e14a48b5c809ef8373697343460a0845b2689124a8884e0210080c206803460076fd9a48b00442239792036e186813018131adcc1407062814400055844000209a0e21400a70ba926121967dccc4dfa0020a2041a04dab80410000 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x15aeade5e206708bfea7396909e27181c24d0d2696e8d1fdca39b7e4be83a1c80b70a6e715731f413d3569af589bea9fd45cff5978e7ba0b7c74bf59731dddc07fbd667b86eedc57963726a50430637ee472694eebb95325a944063eef28724003b5a89b958c2be774e7e2354705d8846d9f0f5b85b40150f2c86a9117a12ec051d88aeb958e8b612f4feb92a97edbebad26795733714a56348665b18c73e00c3f130b7e64920074c4656fdf3a1418fdd42caedf28abeaa410b48dd8c6daa38042da3b2f678394b5db82f9ffc5918efe642ed871e64f8dad563be0222bfba46472227d5da1981660568dcf469c40e08e504638a88190024001253d829a60c10c := by decide
  have h01 : checkChunk [30, 278, 459, 699, 846, 936, 1415, 1783, 2235, 2610, 3362, 3421, 3539, 3568, 3658, 3689] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x43f3db8ff21c992bb2c7d97f92e929031d513f4470d7a19d16075ede0ce25bcc7f76897910f2804306480b70bd305e675aeeddddd0aeac942a22ff6f83e387480947d1d7b3e02bac17186b483fa824fc50227307d86bf91889463efc4d7e55487c57e5c5956ebaa6e2158bf266079b5eb02500f3736ec3d6f6d4f94cc1614cc443104e73509000689c9a6d82addaba2bc73f623235f16ecc24aa62d01060f3006b87741920800408e4ad467a7757635d88a05b067d866ab27402b98a8a06098072d8116e59763523870d6b39dff859ef2e2009d87be3eb77dc7fef36493024e878c7eb70c00c18403bf24d6c0e60e08e70ca6804e09a1c60dbf075a908408088 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_3_0, by rw [hx1]; exact chunk_3_1⟩
  have h23 : checkChunk [30, 278, 459, 699, 846, 936, 1415, 1783, 2235, 2610, 3362, 3421, 3539, 3568, 3658, 3689] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x20738ca29271151fedfa465faff2fbef1d4535f86acf7ff881e36b502b11c008632b1ca448ed3ad4e0adcdea60695845734c997cf264909df5cbcc542e4bc2087920355346f919ae79e2d678e9a56575b1f6900143a43648022c9c0c250cfc2000454e3e50642e1e71e8e071cf6000d325c2541f10c5710288122d189012de2c1852ce063a6e96361a654b90c02c2408ac605ee024b44a6880063a021900020c48198a5f54e14a48b5c809ef8373697343460a0845b2689124a8884e0210080c206803460076fd9a48b00442239792036e186813018131adcc1407062814400055844000209a0e21400a70ba926121967dccc4dfa0020a2041a04dab80410000 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_3_2, by rw [hx2]; exact chunk_3_3⟩
  change checkChunk [30, 278, 459, 699, 846, 936, 1415, 1783, 2235, 2610, 3362, 3421, 3539, 3568, 3658, 3689] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x43f3db8ff21c992bb2c7d97f92e929031d513f4470d7a19d16075ede0ce25bcc7f76897910f2804306480b70bd305e675aeeddddd0aeac942a22ff6f83e387480947d1d7b3e02bac17186b483fa824fc50227307d86bf91889463efc4d7e55487c57e5c5956ebaa6e2158bf266079b5eb02500f3736ec3d6f6d4f94cc1614cc443104e73509000689c9a6d82addaba2bc73f623235f16ecc24aa62d01060f3006b87741920800408e4ad467a7757635d88a05b067d866ab27402b98a8a06098072d8116e59763523870d6b39dff859ef2e2009d87be3eb77dc7fef36493024e878c7eb70c00c18403bf24d6c0e60e08e70ca6804e09a1c60dbf075a908408088 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_3_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (30, 0x988694cf80, [0, 5, 9, 63, 12, 80, 36, 13, 37, 44, 24], [0, 5, 9, 63, 12, 80, 36, 13, 37, 44, 24], [0, 5, 9, 63, 12, 80, 36, 13, 37, 44, 24]),
  (278, 0x1b0e40ce88, [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71]),
  (459, 0x15caa4f538, [0, 1, 5, 23, 6, 9, 63, 21, 78, 45], [0, 1, 5, 66, 36, 46, 6, 52, 21, 45, 63, 78], [0, 1, 5, 23, 6, 14, 78, 63, 21, 45]),
  (699, 0x28d764edd4, [0, 2, 3, 84, 13, 4, 9, 10, 57, 82], [0, 2, 3, 84, 13, 4, 9, 10, 57, 82], [0, 2, 3, 84, 13, 4, 9, 10, 57, 82]),
  (846, 0x7f0398c72c, [0, 3, 6, 65, 7, 25, 84, 34, 13], [0, 3, 6, 47, 7, 14, 56, 13, 30, 84, 34, 25], [0, 3, 6, 47, 7, 14, 25, 84, 13, 34]),
  (936, 0x956ae0d95c, [0, 1, 4, 33, 7, 9, 58, 25, 66, 43], [0, 1, 4, 33, 7, 9, 83, 66, 25, 82, 15, 43], [0, 1, 4, 61, 41, 7, 58, 25, 66, 43]),
  (1415, 0xf47714ee1a, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
  (1783, 0xc96ad4f6f6, [0, 1, 5, 43, 8, 10, 51, 17, 75, 31, 23], [0, 1, 5, 23, 66, 37, 8, 31, 51, 75], [0, 1, 5, 23, 66, 37, 8, 22, 75, 9, 10, 82]),
  (2235, 0xfb6188e5d1, [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58]),
  (2610, 0xd69514c4c5, [0, 3, 5, 9, 59, 73, 63], [0, 3, 5, 9, 59, 73, 63], [0, 3, 5, 9, 59, 73, 63]),
  (3362, 0x979008c44b, [0, 1, 3, 18, 46, 61, 5, 66, 45, 21, 17, 73, 16], [0, 1, 3, 18, 46, 61, 5, 66, 45, 21, 17, 73, 16], [0, 1, 3, 18, 46, 61, 5, 66, 45, 21, 17, 73, 16]),
  (3421, 0xdcc1ece3ab, [0, 4, 7, 10, 12, 11, 27, 45, 34, 58, 40, 16, 28, 30], [0, 4, 7, 10, 18, 30, 37, 53, 58, 81, 16, 40], [0, 4, 7, 10, 27, 30, 18, 40, 28, 81, 16, 12, 43]),
  (3539, 0x4f180fcbb, [0, 5, 7, 75, 58, 8, 23, 31, 51], [0, 5, 7, 75, 58, 8, 23, 31, 51], [0, 5, 7, 75, 58, 8, 23, 31, 51]),
  (3568, 0x369f54c0fb, [0, 7, 9, 15, 10, 24, 37, 33, 43, 60, 26, 77], [0, 7, 9, 15, 10, 32, 48, 61, 77, 43, 26, 36], [0, 7, 9, 15, 10, 12, 26, 60, 77, 43]),
  (3658, 0x7c4e80c527, [0, 4, 7, 9, 15, 20, 63, 59, 73], [0, 4, 7, 9, 15, 20, 63, 59, 73], [0, 4, 7, 9, 15, 20, 63, 59, 73]),
  (3689, 0x4e2054f967, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
]
private theorem chunk_3_hits_killed :
    ([30, 278, 459, 699, 846, 936, 1415, 1783, 2235, 2610, 3362, 3421, 3539, 3568, 3658, 3689]).all (fun idx12 =>
      chunk_3_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0xcf6d78c000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((3 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xcf6d78c000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 3 = 3 from rfl, baseQ_eq_3]
  have hseq : evalSliceS ((3 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x43f3db8ff21c992bb2c7d97f92e929031d513f4470d7a19d16075ede0ce25bcc7f76897910f2804306480b70bd305e675aeeddddd0aeac942a22ff6f83e387480947d1d7b3e02bac17186b483fa824fc50227307d86bf91889463efc4d7e55487c57e5c5956ebaa6e2158bf266079b5eb02500f3736ec3d6f6d4f94cc1614cc443104e73509000689c9a6d82addaba2bc73f623235f16ecc24aa62d01060f3006b87741920800408e4ad467a7757635d88a05b067d866ab27402b98a8a06098072d8116e59763523870d6b39dff859ef2e2009d87be3eb77dc7fef36493024e878c7eb70c00c18403bf24d6c0e60e08e70ca6804e09a1c60dbf075a908408088 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 3 = 3 from rfl, baseS_eq_3]
  have hcc := checkChunk_spec [30, 278, 459, 699, 846, 936, 1415, 1783, 2235, 2610, 3362, 3421, 3539, 3568, 3658, 3689] S_INNER 0 0x43f3db8ff21c992bb2c7d97f92e929031d513f4470d7a19d16075ede0ce25bcc7f76897910f2804306480b70bd305e675aeeddddd0aeac942a22ff6f83e387480947d1d7b3e02bac17186b483fa824fc50227307d86bf91889463efc4d7e55487c57e5c5956ebaa6e2158bf266079b5eb02500f3736ec3d6f6d4f94cc1614cc443104e73509000689c9a6d82addaba2bc73f623235f16ecc24aa62d01060f3006b87741920800408e4ad467a7757635d88a05b067d866ab27402b98a8a06098072d8116e59763523870d6b39dff859ef2e2009d87be3eb77dc7fef36493024e878c7eb70c00c18403bf24d6c0e60e08e70ca6804e09a1c60dbf075a908408088 chunk_3 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((3 <<< 12) ||| idx12)) (evalSliceS ((3 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([30, 278, 459, 699, 846, 936, 1415, 1783, 2235, 2610, 3362, 3421, 3539, 3568, 3658, 3689] : List Nat) := by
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

private theorem baseQ_eq_4 : evalListXor B_OUTER.reverse 4 0 = 0x1fc4490000 := by decide
private theorem baseS_eq_4 : evalListXor S_OUTER.reverse 4 0 = 0x2157ecebe41cb693c75d0dfd89a2792aaf7767bbf0fd5968ebef56c093957bcc5a8efeb700ff32fe3685db4a73992e3716ae716dd0261a0dfddbee45a8d1cd486067e517b26810e80672e621cc7084dd59a034551870ef50af5034b4ca76796c2853af36ab928ed983a582ee88c553d719bd5c40e37d30f07aef7a8d15f9a2e459c28c658e840a5026ff6f923dfebbe36a7fbda3354026a4b4ac41928860f108269b7647600648e5c1edafbd88563ae4bdcdd6952d3e22a7763809dca85a2da840b0160e5987f837a70d7d7fbc1199ae473c5a48fbe3f35b4871ec34593828e07a153962e0041861fbf0bded0e40c10e520ba8d6609c1840d2f061380660808c := by decide
private theorem chunk_4_0 : checkChunk [41, 244, 488, 508, 672, 787, 857, 890, 936, 1172, 1389, 1402, 1436, 1464, 1565, 1711, 1834, 2118, 2173, 2436, 2764, 3036, 3349, 3732, 3794] S_INNER_10 0 0x2157ecebe41cb693c75d0dfd89a2792aaf7767bbf0fd5968ebef56c093957bcc5a8efeb700ff32fe3685db4a73992e3716ae716dd0261a0dfddbee45a8d1cd486067e517b26810e80672e621cc7084dd59a034551870ef50af5034b4ca76796c2853af36ab928ed983a582ee88c553d719bd5c40e37d30f07aef7a8d15f9a2e459c28c658e840a5026ff6f923dfebbe36a7fbda3354026a4b4ac41928860f108269b7647600648e5c1edafbd88563ae4bdcdd6952d3e22a7763809dca85a2da840b0160e5987f837a70d7d7fbc1199ae473c5a48fbe3f35b4871ec34593828e07a153962e0041861fbf0bded0e40c10e520ba8d6609c1840d2f061380660808c = true := by decide
private theorem chunk_4_1 : checkChunk [41, 244, 488, 508, 672, 787, 857, 890, 936, 1172, 1389, 1402, 1436, 1464, 1565, 1711, 1834, 2118, 2173, 2436, 2764, 3036, 3349, 3732, 3794] S_INNER_10 1 0x148acdac946bd307d40072cb2fb2f344707f5f650cdaf76da0358a7406071a0c32d544f45d61176beb1d7f0f4b6b9cedb1be17485aa5309b74649d48f587d28066fab63f727fd511e9a716fc21e582d60c24cd1ab06d8a3d0438ae860052f70c2ba349936e7a8b2086aa80aa00a08b8051e00704760c40a200353d04924a52081048c8882164170713d5cf9054ac44006b399a142285269a002c1e211d1313085191f766507502d9b040c98d31314b6a2aa772424027a09242240c4a6c90862422022e673e729118343f80c25a1785534d0aea2a1c2d4f5bd25e0b105ad7cc845db3043f61060020ed770211006100167f8154a1410e1020927511111c414180 = true := by decide
private theorem chunk_4_2 : checkChunk [41, 244, 488, 508, 672, 787, 857, 890, 936, 1172, 1389, 1402, 1436, 1464, 1565, 1711, 1834, 2118, 2173, 2436, 2764, 3036, 3349, 3732, 3794] S_INNER_10 2 0x42d7bbc684713aa7986092ddb4b9abc6af636d07eae5870d7c0b634eb466e00846d36b6a58e08869d0601dd0aec028153f0c35ccf2ec26042232dd7e0579880810000193477122ea68885b111a7dc554b874d75383bf2000243a9644a204d004544104cd6e981a611058e96d21a2c85a8c5a08ac80d682240429aed9448a300c02800c10e47a9c0ea0004980500825c00120817124050200100019408100000405058801146706a59088e0287c7230ca762b879b150a208426923818204c2c24120004260087308e68b01204407e524207043b8381812981581a0404381c4c085756921200920e008008803b924100165f0d040d20040e0048a0593a8e610004 = true := by decide
private theorem chunk_4_3 : checkChunk [41, 244, 488, 508, 672, 787, 857, 890, 936, 1172, 1389, 1402, 1436, 1464, 1565, 1711, 1834, 2118, 2173, 2436, 2764, 3036, 3349, 3732, 3794] S_INNER_10 3 0x770a9a81f4065f338b3dedeb12a921a8706b55d916c2290837d1bffa21f481c82e88d129057eadfc0df8b99596329acf981c53e9786f0c92ab8dae73582f97c0169d52bb8766e713875dabccf7e8c35fedf02e1c2ba2456d8f520c7668205e6457b1e268ab701f981557eb29a9c7100dc40753e815a7f2767ef3e950c339c0e04b0a48fd4b9a8159952ae982395ada230066a6c633c0023ea48046f31473e204720f092024144c99e1258618c5154144e141234c7813a2b1128e3d8ee48687a870b23c4f677259a1fb82efb9a6784ebf0d328be1664f9581c235e3203bf3a86c70f0af4f81901641968f3fc79c60c10e7287f87a01960660082529139440c108 = true := by decide
theorem chunk_4 : checkChunk [41, 244, 488, 508, 672, 787, 857, 890, 936, 1172, 1389, 1402, 1436, 1464, 1565, 1711, 1834, 2118, 2173, 2436, 2764, 3036, 3349, 3732, 3794] S_INNER 0 0x2157ecebe41cb693c75d0dfd89a2792aaf7767bbf0fd5968ebef56c093957bcc5a8efeb700ff32fe3685db4a73992e3716ae716dd0261a0dfddbee45a8d1cd486067e517b26810e80672e621cc7084dd59a034551870ef50af5034b4ca76796c2853af36ab928ed983a582ee88c553d719bd5c40e37d30f07aef7a8d15f9a2e459c28c658e840a5026ff6f923dfebbe36a7fbda3354026a4b4ac41928860f108269b7647600648e5c1edafbd88563ae4bdcdd6952d3e22a7763809dca85a2da840b0160e5987f837a70d7d7fbc1199ae473c5a48fbe3f35b4871ec34593828e07a153962e0041861fbf0bded0e40c10e520ba8d6609c1840d2f061380660808c = true := by
  have hx0 : (0x2157ecebe41cb693c75d0dfd89a2792aaf7767bbf0fd5968ebef56c093957bcc5a8efeb700ff32fe3685db4a73992e3716ae716dd0261a0dfddbee45a8d1cd486067e517b26810e80672e621cc7084dd59a034551870ef50af5034b4ca76796c2853af36ab928ed983a582ee88c553d719bd5c40e37d30f07aef7a8d15f9a2e459c28c658e840a5026ff6f923dfebbe36a7fbda3354026a4b4ac41928860f108269b7647600648e5c1edafbd88563ae4bdcdd6952d3e22a7763809dca85a2da840b0160e5987f837a70d7d7fbc1199ae473c5a48fbe3f35b4871ec34593828e07a153962e0041861fbf0bded0e40c10e520ba8d6609c1840d2f061380660808c ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x42d7bbc684713aa7986092ddb4b9abc6af636d07eae5870d7c0b634eb466e00846d36b6a58e08869d0601dd0aec028153f0c35ccf2ec26042232dd7e0579880810000193477122ea68885b111a7dc554b874d75383bf2000243a9644a204d004544104cd6e981a611058e96d21a2c85a8c5a08ac80d682240429aed9448a300c02800c10e47a9c0ea0004980500825c00120817124050200100019408100000405058801146706a59088e0287c7230ca762b879b150a208426923818204c2c24120004260087308e68b01204407e524207043b8381812981581a0404381c4c085756921200920e008008803b924100165f0d040d20040e0048a0593a8e610004 := by decide
  have hx1 : (0x2157ecebe41cb693c75d0dfd89a2792aaf7767bbf0fd5968ebef56c093957bcc5a8efeb700ff32fe3685db4a73992e3716ae716dd0261a0dfddbee45a8d1cd486067e517b26810e80672e621cc7084dd59a034551870ef50af5034b4ca76796c2853af36ab928ed983a582ee88c553d719bd5c40e37d30f07aef7a8d15f9a2e459c28c658e840a5026ff6f923dfebbe36a7fbda3354026a4b4ac41928860f108269b7647600648e5c1edafbd88563ae4bdcdd6952d3e22a7763809dca85a2da840b0160e5987f837a70d7d7fbc1199ae473c5a48fbe3f35b4871ec34593828e07a153962e0041861fbf0bded0e40c10e520ba8d6609c1840d2f061380660808c ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x148acdac946bd307d40072cb2fb2f344707f5f650cdaf76da0358a7406071a0c32d544f45d61176beb1d7f0f4b6b9cedb1be17485aa5309b74649d48f587d28066fab63f727fd511e9a716fc21e582d60c24cd1ab06d8a3d0438ae860052f70c2ba349936e7a8b2086aa80aa00a08b8051e00704760c40a200353d04924a52081048c8882164170713d5cf9054ac44006b399a142285269a002c1e211d1313085191f766507502d9b040c98d31314b6a2aa772424027a09242240c4a6c90862422022e673e729118343f80c25a1785534d0aea2a1c2d4f5bd25e0b105ad7cc845db3043f61060020ed770211006100167f8154a1410e1020927511111c414180 := by decide
  have hx2 : (0x42d7bbc684713aa7986092ddb4b9abc6af636d07eae5870d7c0b634eb466e00846d36b6a58e08869d0601dd0aec028153f0c35ccf2ec26042232dd7e0579880810000193477122ea68885b111a7dc554b874d75383bf2000243a9644a204d004544104cd6e981a611058e96d21a2c85a8c5a08ac80d682240429aed9448a300c02800c10e47a9c0ea0004980500825c00120817124050200100019408100000405058801146706a59088e0287c7230ca762b879b150a208426923818204c2c24120004260087308e68b01204407e524207043b8381812981581a0404381c4c085756921200920e008008803b924100165f0d040d20040e0048a0593a8e610004 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x770a9a81f4065f338b3dedeb12a921a8706b55d916c2290837d1bffa21f481c82e88d129057eadfc0df8b99596329acf981c53e9786f0c92ab8dae73582f97c0169d52bb8766e713875dabccf7e8c35fedf02e1c2ba2456d8f520c7668205e6457b1e268ab701f981557eb29a9c7100dc40753e815a7f2767ef3e950c339c0e04b0a48fd4b9a8159952ae982395ada230066a6c633c0023ea48046f31473e204720f092024144c99e1258618c5154144e141234c7813a2b1128e3d8ee48687a870b23c4f677259a1fb82efb9a6784ebf0d328be1664f9581c235e3203bf3a86c70f0af4f81901641968f3fc79c60c10e7287f87a01960660082529139440c108 := by decide
  have h01 : checkChunk [41, 244, 488, 508, 672, 787, 857, 890, 936, 1172, 1389, 1402, 1436, 1464, 1565, 1711, 1834, 2118, 2173, 2436, 2764, 3036, 3349, 3732, 3794] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x2157ecebe41cb693c75d0dfd89a2792aaf7767bbf0fd5968ebef56c093957bcc5a8efeb700ff32fe3685db4a73992e3716ae716dd0261a0dfddbee45a8d1cd486067e517b26810e80672e621cc7084dd59a034551870ef50af5034b4ca76796c2853af36ab928ed983a582ee88c553d719bd5c40e37d30f07aef7a8d15f9a2e459c28c658e840a5026ff6f923dfebbe36a7fbda3354026a4b4ac41928860f108269b7647600648e5c1edafbd88563ae4bdcdd6952d3e22a7763809dca85a2da840b0160e5987f837a70d7d7fbc1199ae473c5a48fbe3f35b4871ec34593828e07a153962e0041861fbf0bded0e40c10e520ba8d6609c1840d2f061380660808c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_4_0, by rw [hx1]; exact chunk_4_1⟩
  have h23 : checkChunk [41, 244, 488, 508, 672, 787, 857, 890, 936, 1172, 1389, 1402, 1436, 1464, 1565, 1711, 1834, 2118, 2173, 2436, 2764, 3036, 3349, 3732, 3794] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x42d7bbc684713aa7986092ddb4b9abc6af636d07eae5870d7c0b634eb466e00846d36b6a58e08869d0601dd0aec028153f0c35ccf2ec26042232dd7e0579880810000193477122ea68885b111a7dc554b874d75383bf2000243a9644a204d004544104cd6e981a611058e96d21a2c85a8c5a08ac80d682240429aed9448a300c02800c10e47a9c0ea0004980500825c00120817124050200100019408100000405058801146706a59088e0287c7230ca762b879b150a208426923818204c2c24120004260087308e68b01204407e524207043b8381812981581a0404381c4c085756921200920e008008803b924100165f0d040d20040e0048a0593a8e610004 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_4_2, by rw [hx2]; exact chunk_4_3⟩
  change checkChunk [41, 244, 488, 508, 672, 787, 857, 890, 936, 1172, 1389, 1402, 1436, 1464, 1565, 1711, 1834, 2118, 2173, 2436, 2764, 3036, 3349, 3732, 3794] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x2157ecebe41cb693c75d0dfd89a2792aaf7767bbf0fd5968ebef56c093957bcc5a8efeb700ff32fe3685db4a73992e3716ae716dd0261a0dfddbee45a8d1cd486067e517b26810e80672e621cc7084dd59a034551870ef50af5034b4ca76796c2853af36ab928ed983a582ee88c553d719bd5c40e37d30f07aef7a8d15f9a2e459c28c658e840a5026ff6f923dfebbe36a7fbda3354026a4b4ac41928860f108269b7647600648e5c1edafbd88563ae4bdcdd6952d3e22a7763809dca85a2da840b0160e5987f837a70d7d7fbc1199ae473c5a48fbe3f35b4871ec34593828e07a153962e0041861fbf0bded0e40c10e520ba8d6609c1840d2f061380660808c = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_4_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (41, 0xebbf993940, [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14]),
  (244, 0xe57b7d02f0, [0, 5, 6, 7, 9, 63, 30, 28, 77, 20, 80, 31, 24], [0, 5, 6, 7, 20, 25, 61, 37, 77, 9, 41, 31, 24], [0, 5, 6, 7, 24, 20, 30, 63, 31, 59, 61, 80, 38]),
  (488, 0xf70d410978, [0, 7, 9, 20, 26, 43, 10, 28, 51, 71], [0, 7, 9, 20, 10, 47, 71, 28, 51, 43], [0, 7, 9, 20, 26, 43, 10, 28, 51, 71]),
  (508, 0x66f3a903f8, [0, 1, 2, 10, 5, 23, 38, 78, 61, 44, 27], [0, 1, 2, 10, 5, 9, 44, 23, 61, 49, 38], [0, 1, 2, 64, 5, 78, 63, 61, 44, 27, 10]),
  (672, 0xc64b051854, [0, 5, 6, 34, 51, 9, 63, 18, 61, 33, 41], [0, 5, 6, 34, 51, 9, 63, 18, 61, 33, 41], [0, 5, 6, 34, 51, 9, 63, 18, 61, 33, 41]),
  (787, 0xfb85613c8c, [0, 1, 2, 47, 79, 10, 76, 7, 46], [0, 1, 2, 47, 79, 10, 76, 7, 46], [0, 1, 2, 47, 79, 10, 76, 7, 46]),
  (857, 0xd6a25921ac, [0, 3, 5, 9, 63, 12, 29, 37, 26, 43, 17, 51, 28, 71], [0, 3, 5, 9, 63, 12, 29, 37, 26, 43, 17, 51, 28, 71], [0, 3, 5, 9, 63, 12, 29, 37, 26, 43, 82, 71, 28, 39]),
  (890, 0xe4cc8d1dec, [0, 9, 10, 19, 73, 40, 58, 12, 30, 25, 17, 27, 78], [0, 9, 10, 19, 73, 59, 81, 40, 12, 30, 77, 44, 78, 42], [0, 9, 10, 19, 73, 59, 12, 47, 44, 27, 61, 78]),
  (936, 0x45c3d1195c, [0, 1, 2, 10, 4, 5, 41, 61, 18, 33], [0, 1, 2, 72, 47, 31, 46, 10, 4, 12, 25, 41, 33, 5], [0, 1, 2, 10, 4, 5, 41, 61, 18, 33]),
  (1172, 0x9963a11a92, [0, 1, 2, 31, 4, 5, 71, 63, 25, 21, 69, 43, 33], [0, 1, 2, 31, 4, 5, 71, 56, 39, 10, 25, 33, 18, 43], [0, 1, 2, 31, 4, 39, 48, 41, 43, 66, 25, 58]),
  (1389, 0x898afd236a, [0, 1, 2, 10, 4, 84, 58, 80, 63, 45, 12, 28, 29], [0, 1, 2, 10, 4, 84, 58, 80, 9, 12, 63, 46, 29], [0, 1, 2, 74, 47, 31, 4, 82, 5, 9, 63, 46, 12, 29]),
  (1402, 0xf0820d05ea, [0, 4, 7, 9, 20, 67, 14], [0, 4, 7, 9, 20, 67, 14], [0, 4, 7, 9, 20, 67, 14]),
  (1436, 0x1aeb751b9a, [0, 3, 5, 9, 63, 7, 67, 41, 46, 38, 23, 66], [0, 3, 5, 9, 63, 7, 67, 33, 38, 66, 23, 46], [0, 3, 5, 9, 63, 7, 67, 33, 38, 66, 23, 46]),
  (1464, 0x84bdfd11da, [0, 4, 5, 17, 7, 10, 42, 40, 44, 16, 81, 33, 46], [0, 4, 5, 17, 7, 10, 36, 52, 40, 58, 81, 33, 16], [0, 4, 5, 51, 7, 10, 38, 72, 42, 16, 33, 40, 58]),
  (1565, 0xb4973d3b86, [0, 5, 7, 24, 58, 9, 14, 47, 49, 82, 26, 65, 22], [0, 5, 7, 24, 58, 9, 14, 49, 40, 47, 65, 10, 26, 63], [0, 5, 7, 24, 58, 9, 14, 49, 40, 64, 65, 82, 48]),
  (1711, 0x2432913756, [0, 4, 5, 17, 7, 10, 36, 52, 40, 58, 81, 33, 16], [0, 4, 5, 51, 7, 10, 38, 72, 42, 16, 33, 40, 58], [0, 4, 5, 17, 7, 10, 42, 40, 44, 16, 81, 33, 46]),
  (1834, 0x977c31054e, [0, 4, 10, 36, 12, 28, 13, 47, 53, 81, 20, 61], [0, 4, 10, 36, 12, 13, 28, 74, 20, 38, 81, 53], [0, 4, 10, 36, 12, 13, 28, 74, 38, 53, 20, 81]),
  (2118, 0xff94910e21, [0, 2, 4, 59, 10, 19, 36, 21, 28, 38, 40, 48, 49], [0, 2, 4, 59, 10, 18, 49, 28, 40, 14], [0, 2, 4, 59, 10, 19, 21, 28, 49, 14, 40, 18]),
  (2173, 0x1b390d2be1, [0, 1, 2, 31, 5, 71, 35, 32, 52, 77, 67], [0, 1, 2, 31, 5, 71, 35, 32, 52, 77, 67], [0, 1, 2, 31, 5, 71, 35, 32, 52, 77, 67]),
  (2436, 0xbd0511219, [0, 1, 2, 10, 5, 19, 73, 39, 59, 63, 9], [0, 1, 2, 10, 5, 6, 9, 73, 59, 63], [0, 1, 2, 74, 47, 31, 7, 10, 5, 9, 59, 51, 63]),
  (2764, 0x3a96150335, [0, 2, 3, 9, 62, 26, 43, 10, 28, 51, 71], [0, 2, 3, 9, 62, 26, 43, 18, 71, 75, 10, 51], [0, 2, 3, 9, 62, 18, 49, 28, 71, 10, 33, 43]),
  (3036, 0x6fdd891bbd, [0, 6, 7, 16, 9, 33, 67, 57, 14, 60, 41, 38, 69], [0, 6, 7, 16, 9, 33, 67, 14, 48, 10, 69, 38, 41, 18], [0, 6, 7, 37, 9, 10, 18, 14, 48, 16, 38, 60, 49, 33]),
  (3349, 0xe4a905328b, [0, 1, 2, 10, 3, 11, 25, 34, 68, 78, 16, 58, 64], [0, 1, 2, 10, 3, 9, 63, 78, 27, 14, 64, 68, 5], [0, 1, 2, 64, 3, 5, 78, 14, 68]),
  (3732, 0x4ad54d1297, [0, 4, 5, 80, 9, 59, 63, 73], [0, 4, 5, 17, 68, 78, 9, 59, 63, 73], [0, 4, 5, 17, 68, 78, 9, 10, 59, 63, 73]),
  (3794, 0x20cfd51cb7, [0, 4, 7, 9, 8, 19, 25, 58, 80, 68, 54], [0, 4, 7, 9, 8, 10, 16, 19, 54, 59, 68, 80, 14], [0, 4, 7, 20, 14, 8, 58, 80, 68, 54]),
]
private theorem chunk_4_hits_killed :
    ([41, 244, 488, 508, 672, 787, 857, 890, 936, 1172, 1389, 1402, 1436, 1464, 1565, 1711, 1834, 2118, 2173, 2436, 2764, 3036, 3349, 3732, 3794]).all (fun idx12 =>
      chunk_4_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x1fc4490000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((4 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x1fc4490000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 4 = 4 from rfl, baseQ_eq_4]
  have hseq : evalSliceS ((4 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x2157ecebe41cb693c75d0dfd89a2792aaf7767bbf0fd5968ebef56c093957bcc5a8efeb700ff32fe3685db4a73992e3716ae716dd0261a0dfddbee45a8d1cd486067e517b26810e80672e621cc7084dd59a034551870ef50af5034b4ca76796c2853af36ab928ed983a582ee88c553d719bd5c40e37d30f07aef7a8d15f9a2e459c28c658e840a5026ff6f923dfebbe36a7fbda3354026a4b4ac41928860f108269b7647600648e5c1edafbd88563ae4bdcdd6952d3e22a7763809dca85a2da840b0160e5987f837a70d7d7fbc1199ae473c5a48fbe3f35b4871ec34593828e07a153962e0041861fbf0bded0e40c10e520ba8d6609c1840d2f061380660808c := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 4 = 4 from rfl, baseS_eq_4]
  have hcc := checkChunk_spec [41, 244, 488, 508, 672, 787, 857, 890, 936, 1172, 1389, 1402, 1436, 1464, 1565, 1711, 1834, 2118, 2173, 2436, 2764, 3036, 3349, 3732, 3794] S_INNER 0 0x2157ecebe41cb693c75d0dfd89a2792aaf7767bbf0fd5968ebef56c093957bcc5a8efeb700ff32fe3685db4a73992e3716ae716dd0261a0dfddbee45a8d1cd486067e517b26810e80672e621cc7084dd59a034551870ef50af5034b4ca76796c2853af36ab928ed983a582ee88c553d719bd5c40e37d30f07aef7a8d15f9a2e459c28c658e840a5026ff6f923dfebbe36a7fbda3354026a4b4ac41928860f108269b7647600648e5c1edafbd88563ae4bdcdd6952d3e22a7763809dca85a2da840b0160e5987f837a70d7d7fbc1199ae473c5a48fbe3f35b4871ec34593828e07a153962e0041861fbf0bded0e40c10e520ba8d6609c1840d2f061380660808c chunk_4 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((4 <<< 12) ||| idx12)) (evalSliceS ((4 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([41, 244, 488, 508, 672, 787, 857, 890, 936, 1172, 1389, 1402, 1436, 1464, 1565, 1711, 1834, 2118, 2173, 2436, 2764, 3036, 3349, 3732, 3794] : List Nat) := by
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

private theorem baseQ_eq_5 : evalListXor B_OUTER.reverse 5 0 = 0x8d4c54000 := by decide
private theorem baseS_eq_5 : evalListXor S_OUTER.reverse 5 0 = 0x4db55da8e7f53b1c1bf21f9d38f05ab14efb70733d15d6dde594e7472d4281a443164c324cf40a2b95e086e221a5180beb654fcd803239e576be841e045844087d0d3bd3a371b0be9c254b121835865e4c722655ebabf2227cfa97fbf50c52c4545045c52e9810a092caad836d230adf1e4a50825c52841faefbbe29d890db280109a9f3c16a881f8230a08054f7c42904008f3402493e9e62b6604ed7b22e0839737b60c2f70488e0c0d67df615434c5644228a683624f086c63df3f094822472b0fde72607819435bd9bc201909d690d3ad8512c0d5fdef7bbe72ffa53856c70036f3ca11606217fafc0028260a08e72c87827a1041660822799579a40a188 := by decide
private theorem chunk_5_0 : checkChunk [358, 428, 550, 797, 1004, 1012, 1025, 1252, 1268, 1524, 1668, 1917, 1918, 2074, 2105, 2496, 2625, 2696, 2716, 2964, 3208, 3453, 3845] S_INNER_10 0 0x4db55da8e7f53b1c1bf21f9d38f05ab14efb70733d15d6dde594e7472d4281a443164c324cf40a2b95e086e221a5180beb654fcd803239e576be841e045844087d0d3bd3a371b0be9c254b121835865e4c722655ebabf2227cfa97fbf50c52c4545045c52e9810a092caad836d230adf1e4a50825c52841faefbbe29d890db280109a9f3c16a881f8230a08054f7c42904008f3402493e9e62b6604ed7b22e0839737b60c2f70488e0c0d67df615434c5644228a683624f086c63df3f094822472b0fde72607819435bd9bc201909d690d3ad8512c0d5fdef7bbe72ffa53856c70036f3ca11606217fafc0028260a08e72c87827a1041660822799579a40a188 = true := by decide
private theorem chunk_5_1 : checkChunk [358, 428, 550, 797, 1004, 1012, 1025, 1252, 1268, 1524, 1668, 1917, 1918, 2074, 2105, 2496, 2625, 2696, 2716, 2964, 3208, 3453, 3845] S_INNER_10 1 0x78687cef97825e8808af60ab9ee0d0df91f348adc13278d8ae4e3bf3b8d0e0642b4df671116a2fbe487822a71957aad14c7529e80ab11373ff01f713590e5bc07b9068fb6366754773f0bbcff5a0805519f6df1a43b6974fd7920dc93f28dca457a0a360eb70155997c5afc7e546d28856170bc6c923f44dd421f9a05f232bc44883ed1e6e8a9548b71a00823da53bca0546a883158c3ea0d6363ffd42c1cc084e79fa41f2844eb4916db04d4f7232c2c12e865d052fa6c5b2da3865345e29a81002c58e41f2e8bba68f667fe7968194070c6833cbc3e3de6d94000bf9bc610857a5526120141e6069287ffe8c4161965f42845080961e00c2a2e97e80616084 = true := by decide
private theorem chunk_5_2 : checkChunk [358, 428, 550, 797, 1004, 1012, 1025, 1252, 1268, 1524, 1668, 1917, 1918, 2074, 2105, 2496, 2625, 2696, 2716, 2964, 3208, 3453, 3845] S_INNER_10 2 0x2e350a858798b72844cf80bd05eb885d4eef7acf270d08b87270d2c90ab11a605f4bd9ef14ebb0bc73054078fcfc1e29c2c70b6ca2f805eca957b725a9f001480d6adf57566882bcf2dff622ce38c7d7ada6c55370643d72f790350b9d7efbac2842ee3eeb9284180137c600c44491528bad046e3ff936cbd03d6a7d89e349c05a4b2986ab941e4104cf869239015a0a6f5fb3e6130c1a3ac61a389cded2df041aed8526b6964ac8b1a599e8023149629da27384500226d3d66c0c37788283a82000efcf7f07492dfa00f4b9fdff56854d02b99a566f8504e7d00f1f9b77e1845d40c44c418010400457fdd41e6161967fced4fce19c00201877a15512412100 = true := by decide
private theorem chunk_5_3 : checkChunk [358, 428, 550, 797, 1004, 1012, 1025, 1252, 1268, 1524, 1668, 1917, 1918, 2074, 2105, 2496, 2625, 2696, 2716, 2964, 3208, 3453, 3845] S_INNER_10 3 0x1be82bc2f7efd2bc5792ff8ba3fb023391e74211db2aa6bd39aa0e7d9f237ba0371063ac49759529ae9de43dc40eacf365d76d49287b2f7a20e8c428f4a61e800bf78c7f967f47451d0a06ff23adc1dcf8223c1cd879581f5cf8af39575a75cc2bb2089b2e7a81e10438c4444c214905c3f05f2aaa884699aae72df40e50b92c13c16d6b0474031631e526905053a5e96e19945104c91a04729a672f4ba13d046de7040786e500f4c008ffd8bb5638ec0ac8d7533d1ba4e6e27009a1bc48282442b2d7a618f22002693209041bf94a78473409f8b1a139047dffe83b989805e07ae6f911c082080112d042281040a08e5244288bc00e084058f2d17c0860e00c = true := by decide
theorem chunk_5 : checkChunk [358, 428, 550, 797, 1004, 1012, 1025, 1252, 1268, 1524, 1668, 1917, 1918, 2074, 2105, 2496, 2625, 2696, 2716, 2964, 3208, 3453, 3845] S_INNER 0 0x4db55da8e7f53b1c1bf21f9d38f05ab14efb70733d15d6dde594e7472d4281a443164c324cf40a2b95e086e221a5180beb654fcd803239e576be841e045844087d0d3bd3a371b0be9c254b121835865e4c722655ebabf2227cfa97fbf50c52c4545045c52e9810a092caad836d230adf1e4a50825c52841faefbbe29d890db280109a9f3c16a881f8230a08054f7c42904008f3402493e9e62b6604ed7b22e0839737b60c2f70488e0c0d67df615434c5644228a683624f086c63df3f094822472b0fde72607819435bd9bc201909d690d3ad8512c0d5fdef7bbe72ffa53856c70036f3ca11606217fafc0028260a08e72c87827a1041660822799579a40a188 = true := by
  have hx0 : (0x4db55da8e7f53b1c1bf21f9d38f05ab14efb70733d15d6dde594e7472d4281a443164c324cf40a2b95e086e221a5180beb654fcd803239e576be841e045844087d0d3bd3a371b0be9c254b121835865e4c722655ebabf2227cfa97fbf50c52c4545045c52e9810a092caad836d230adf1e4a50825c52841faefbbe29d890db280109a9f3c16a881f8230a08054f7c42904008f3402493e9e62b6604ed7b22e0839737b60c2f70488e0c0d67df615434c5644228a683624f086c63df3f094822472b0fde72607819435bd9bc201909d690d3ad8512c0d5fdef7bbe72ffa53856c70036f3ca11606217fafc0028260a08e72c87827a1041660822799579a40a188 ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x2e350a858798b72844cf80bd05eb885d4eef7acf270d08b87270d2c90ab11a605f4bd9ef14ebb0bc73054078fcfc1e29c2c70b6ca2f805eca957b725a9f001480d6adf57566882bcf2dff622ce38c7d7ada6c55370643d72f790350b9d7efbac2842ee3eeb9284180137c600c44491528bad046e3ff936cbd03d6a7d89e349c05a4b2986ab941e4104cf869239015a0a6f5fb3e6130c1a3ac61a389cded2df041aed8526b6964ac8b1a599e8023149629da27384500226d3d66c0c37788283a82000efcf7f07492dfa00f4b9fdff56854d02b99a566f8504e7d00f1f9b77e1845d40c44c418010400457fdd41e6161967fced4fce19c00201877a15512412100 := by decide
  have hx1 : (0x4db55da8e7f53b1c1bf21f9d38f05ab14efb70733d15d6dde594e7472d4281a443164c324cf40a2b95e086e221a5180beb654fcd803239e576be841e045844087d0d3bd3a371b0be9c254b121835865e4c722655ebabf2227cfa97fbf50c52c4545045c52e9810a092caad836d230adf1e4a50825c52841faefbbe29d890db280109a9f3c16a881f8230a08054f7c42904008f3402493e9e62b6604ed7b22e0839737b60c2f70488e0c0d67df615434c5644228a683624f086c63df3f094822472b0fde72607819435bd9bc201909d690d3ad8512c0d5fdef7bbe72ffa53856c70036f3ca11606217fafc0028260a08e72c87827a1041660822799579a40a188 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x78687cef97825e8808af60ab9ee0d0df91f348adc13278d8ae4e3bf3b8d0e0642b4df671116a2fbe487822a71957aad14c7529e80ab11373ff01f713590e5bc07b9068fb6366754773f0bbcff5a0805519f6df1a43b6974fd7920dc93f28dca457a0a360eb70155997c5afc7e546d28856170bc6c923f44dd421f9a05f232bc44883ed1e6e8a9548b71a00823da53bca0546a883158c3ea0d6363ffd42c1cc084e79fa41f2844eb4916db04d4f7232c2c12e865d052fa6c5b2da3865345e29a81002c58e41f2e8bba68f667fe7968194070c6833cbc3e3de6d94000bf9bc610857a5526120141e6069287ffe8c4161965f42845080961e00c2a2e97e80616084 := by decide
  have hx2 : (0x2e350a858798b72844cf80bd05eb885d4eef7acf270d08b87270d2c90ab11a605f4bd9ef14ebb0bc73054078fcfc1e29c2c70b6ca2f805eca957b725a9f001480d6adf57566882bcf2dff622ce38c7d7ada6c55370643d72f790350b9d7efbac2842ee3eeb9284180137c600c44491528bad046e3ff936cbd03d6a7d89e349c05a4b2986ab941e4104cf869239015a0a6f5fb3e6130c1a3ac61a389cded2df041aed8526b6964ac8b1a599e8023149629da27384500226d3d66c0c37788283a82000efcf7f07492dfa00f4b9fdff56854d02b99a566f8504e7d00f1f9b77e1845d40c44c418010400457fdd41e6161967fced4fce19c00201877a15512412100 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x1be82bc2f7efd2bc5792ff8ba3fb023391e74211db2aa6bd39aa0e7d9f237ba0371063ac49759529ae9de43dc40eacf365d76d49287b2f7a20e8c428f4a61e800bf78c7f967f47451d0a06ff23adc1dcf8223c1cd879581f5cf8af39575a75cc2bb2089b2e7a81e10438c4444c214905c3f05f2aaa884699aae72df40e50b92c13c16d6b0474031631e526905053a5e96e19945104c91a04729a672f4ba13d046de7040786e500f4c008ffd8bb5638ec0ac8d7533d1ba4e6e27009a1bc48282442b2d7a618f22002693209041bf94a78473409f8b1a139047dffe83b989805e07ae6f911c082080112d042281040a08e5244288bc00e084058f2d17c0860e00c := by decide
  have h01 : checkChunk [358, 428, 550, 797, 1004, 1012, 1025, 1252, 1268, 1524, 1668, 1917, 1918, 2074, 2105, 2496, 2625, 2696, 2716, 2964, 3208, 3453, 3845] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x4db55da8e7f53b1c1bf21f9d38f05ab14efb70733d15d6dde594e7472d4281a443164c324cf40a2b95e086e221a5180beb654fcd803239e576be841e045844087d0d3bd3a371b0be9c254b121835865e4c722655ebabf2227cfa97fbf50c52c4545045c52e9810a092caad836d230adf1e4a50825c52841faefbbe29d890db280109a9f3c16a881f8230a08054f7c42904008f3402493e9e62b6604ed7b22e0839737b60c2f70488e0c0d67df615434c5644228a683624f086c63df3f094822472b0fde72607819435bd9bc201909d690d3ad8512c0d5fdef7bbe72ffa53856c70036f3ca11606217fafc0028260a08e72c87827a1041660822799579a40a188 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_5_0, by rw [hx1]; exact chunk_5_1⟩
  have h23 : checkChunk [358, 428, 550, 797, 1004, 1012, 1025, 1252, 1268, 1524, 1668, 1917, 1918, 2074, 2105, 2496, 2625, 2696, 2716, 2964, 3208, 3453, 3845] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x2e350a858798b72844cf80bd05eb885d4eef7acf270d08b87270d2c90ab11a605f4bd9ef14ebb0bc73054078fcfc1e29c2c70b6ca2f805eca957b725a9f001480d6adf57566882bcf2dff622ce38c7d7ada6c55370643d72f790350b9d7efbac2842ee3eeb9284180137c600c44491528bad046e3ff936cbd03d6a7d89e349c05a4b2986ab941e4104cf869239015a0a6f5fb3e6130c1a3ac61a389cded2df041aed8526b6964ac8b1a599e8023149629da27384500226d3d66c0c37788283a82000efcf7f07492dfa00f4b9fdff56854d02b99a566f8504e7d00f1f9b77e1845d40c44c418010400457fdd41e6161967fced4fce19c00201877a15512412100 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_5_2, by rw [hx2]; exact chunk_5_3⟩
  change checkChunk [358, 428, 550, 797, 1004, 1012, 1025, 1252, 1268, 1524, 1668, 1917, 1918, 2074, 2105, 2496, 2625, 2696, 2716, 2964, 3208, 3453, 3845] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x4db55da8e7f53b1c1bf21f9d38f05ab14efb70733d15d6dde594e7472d4281a443164c324cf40a2b95e086e221a5180beb654fcd803239e576be841e045844087d0d3bd3a371b0be9c254b121835865e4c722655ebabf2227cfa97fbf50c52c4545045c52e9810a092caad836d230adf1e4a50825c52841faefbbe29d890db280109a9f3c16a881f8230a08054f7c42904008f3402493e9e62b6604ed7b22e0839737b60c2f70488e0c0d67df615434c5644228a683624f086c63df3f094822472b0fde72607819435bd9bc201909d690d3ad8512c0d5fdef7bbe72ffa53856c70036f3ca11606217fafc0028260a08e72c87827a1041660822799579a40a188 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_5_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (358, 0x382da15668, [0, 2, 4, 73, 9, 62, 26, 77, 8, 36, 74, 33, 47, 10], [0, 2, 4, 73, 9, 26, 60, 62, 8, 36, 74, 79, 10], [0, 2, 4, 73, 9, 62, 8, 36, 74, 79, 47, 72]),
  (428, 0x4fe1b54b58, [0, 6, 7, 36, 8, 16, 9, 20, 24, 58, 37, 60], [0, 6, 7, 36, 9, 20, 24, 58, 41, 75], [0, 6, 7, 36, 8, 16, 9, 20, 68, 24, 10, 49, 75]),
  (550, 0xa98014e44, [0, 1, 8, 41, 61, 10, 44, 53, 17, 34, 68, 51], [0, 1, 8, 41, 61, 10, 44, 17, 34, 51, 68], [0, 1, 8, 41, 61, 10, 44, 17, 34, 51, 68]),
  (797, 0x6e4ead638c, [0, 3, 5, 9, 63, 6, 30, 66, 23, 38, 46], [0, 3, 5, 9, 63, 6, 30, 66, 23, 38, 46], [0, 3, 5, 9, 63, 6, 30, 66, 23, 38, 46]),
  (1004, 0xfd2f255b7c, [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50]),
  (1012, 0x2bec6d42fc, [0, 3, 4, 18, 41, 46, 6, 36, 55, 73, 59, 13], [0, 3, 4, 18, 41, 46, 6, 63, 59, 9, 73], [0, 3, 4, 30, 6, 63, 73, 9, 59]),
  (1025, 0x6876117002, [0, 4, 7, 9, 10, 47, 82, 57, 84], [0, 4, 7, 9, 10, 47, 82, 57, 84], [0, 4, 7, 63, 73, 10, 19, 25, 84, 57, 82]),
  (1252, 0x6ae9714272, [0, 1, 3, 33, 61, 9, 59, 63, 73], [0, 1, 3, 33, 61, 9, 59, 63, 73], [0, 1, 3, 33, 61, 9, 59, 63, 73]),
  (1268, 0xbfd9dd52f2, [0, 5, 6, 26, 50, 68, 83], [0, 5, 6, 26, 50, 68, 83], [0, 5, 6, 26, 50, 68, 83]),
  (1524, 0x3fa2ed5afa, [0, 5, 9, 63, 13, 44, 37, 50, 47, 52, 49, 17], [0, 5, 9, 63, 13, 44, 37, 50, 47, 52, 49, 17], [0, 5, 9, 63, 13, 44, 37, 50, 47, 52, 49, 17]),
  (1668, 0x2bf2d4216, [0, 1, 2, 47, 79, 10, 4, 9, 59, 63, 73], [0, 1, 2, 47, 79, 10, 4, 9, 5, 78, 63, 59], [0, 1, 2, 47, 79, 4, 9, 59, 63, 73]),
  (1917, 0x1256717bee, [0, 1, 2, 31, 4, 9, 15, 62], [0, 1, 2, 31, 4, 9, 15, 62], [0, 1, 2, 31, 4, 9, 15, 62]),
  (1918, 0xfaa06957ee, [0, 1, 7, 10, 47, 50, 72, 74, 79], [0, 1, 7, 10, 47, 50, 72, 74, 79], [0, 1, 7, 10, 47, 50, 72, 74, 79]),
  (2074, 0x91bb2d5581, [0, 4, 9, 43, 60, 77, 26], [0, 4, 9, 43, 60, 77, 26], [0, 4, 9, 43, 60, 77, 26]),
  (2105, 0xa3d5f969c1, [0, 1, 2, 10, 4, 9, 57, 44, 63, 23, 13, 35], [0, 1, 2, 54, 4, 9, 58, 23, 63, 5, 6, 13, 44], [0, 1, 2, 10, 4, 9, 57, 63, 23, 44, 13, 35]),
  (2496, 0xb33ca55039, [0, 1, 2, 47, 79, 4, 9, 59, 63, 73], [0, 1, 2, 47, 79, 10, 4, 9, 59, 63, 73], [0, 1, 2, 47, 79, 10, 4, 9, 5, 78, 63, 59]),
  (2625, 0x1d40ed7025, [0, 3, 4, 8, 39, 5, 22, 68, 14, 82, 24, 57, 9, 10], [0, 3, 4, 8, 39, 5, 22, 7, 15, 24, 82, 57, 21], [0, 3, 4, 8, 39, 5, 22, 7, 68, 14, 10, 57, 78, 84]),
  (2696, 0x827ae14115, [0, 2, 3, 27, 34, 84, 4, 26, 18, 42, 30, 56, 8], [0, 2, 3, 25, 4, 30, 37, 54, 56, 26, 75, 18, 10], [0, 2, 3, 25, 4, 6, 10, 56, 27, 75, 26, 72]),
  (2716, 0x1384094b95, [0, 5, 7, 24, 41, 75, 58], [0, 5, 7, 24, 41, 75, 58], [0, 5, 7, 24, 41, 75, 58]),
  (2964, 0x900cdd4a9d, [0, 1, 2, 31, 3, 11, 77, 16, 71, 42, 27, 63], [0, 1, 2, 31, 3, 11, 16, 19, 41, 71, 42], [0, 1, 2, 31, 3, 11, 77, 41, 42, 5, 71]),
  (3208, 0x9634615913, [0, 9, 10, 19, 14, 67, 33, 50, 84, 16], [0, 9, 10, 16, 14, 67, 84, 33, 50], [0, 9, 10, 16, 14, 67, 84, 33, 50]),
  (3453, 0xc1e09d73eb, [0, 4, 5, 80, 58, 8, 30, 10, 57, 82, 84], [0, 4, 5, 80, 58, 8, 30, 10, 57, 82, 84], [0, 4, 5, 80, 58, 8, 30, 10, 57, 82, 84]),
  (3845, 0x7f75896a0f, [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50]),
]
private theorem chunk_5_hits_killed :
    ([358, 428, 550, 797, 1004, 1012, 1025, 1252, 1268, 1524, 1668, 1917, 1918, 2074, 2105, 2496, 2625, 2696, 2716, 2964, 3208, 3453, 3845]).all (fun idx12 =>
      chunk_5_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x8d4c54000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((5 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x8d4c54000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 5 = 5 from rfl, baseQ_eq_5]
  have hseq : evalSliceS ((5 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x4db55da8e7f53b1c1bf21f9d38f05ab14efb70733d15d6dde594e7472d4281a443164c324cf40a2b95e086e221a5180beb654fcd803239e576be841e045844087d0d3bd3a371b0be9c254b121835865e4c722655ebabf2227cfa97fbf50c52c4545045c52e9810a092caad836d230adf1e4a50825c52841faefbbe29d890db280109a9f3c16a881f8230a08054f7c42904008f3402493e9e62b6604ed7b22e0839737b60c2f70488e0c0d67df615434c5644228a683624f086c63df3f094822472b0fde72607819435bd9bc201909d690d3ad8512c0d5fdef7bbe72ffa53856c70036f3ca11606217fafc0028260a08e72c87827a1041660822799579a40a188 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 5 = 5 from rfl, baseS_eq_5]
  have hcc := checkChunk_spec [358, 428, 550, 797, 1004, 1012, 1025, 1252, 1268, 1524, 1668, 1917, 1918, 2074, 2105, 2496, 2625, 2696, 2716, 2964, 3208, 3453, 3845] S_INNER 0 0x4db55da8e7f53b1c1bf21f9d38f05ab14efb70733d15d6dde594e7472d4281a443164c324cf40a2b95e086e221a5180beb654fcd803239e576be841e045844087d0d3bd3a371b0be9c254b121835865e4c722655ebabf2227cfa97fbf50c52c4545045c52e9810a092caad836d230adf1e4a50825c52841faefbbe29d890db280109a9f3c16a881f8230a08054f7c42904008f3402493e9e62b6604ed7b22e0839737b60c2f70488e0c0d67df615434c5644228a683624f086c63df3f094822472b0fde72607819435bd9bc201909d690d3ad8512c0d5fdef7bbe72ffa53856c70036f3ca11606217fafc0028260a08e72c87827a1041660822799579a40a188 chunk_5 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((5 <<< 12) ||| idx12)) (evalSliceS ((5 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([358, 428, 550, 797, 1004, 1012, 1025, 1252, 1268, 1524, 1668, 1917, 1918, 2074, 2105, 2496, 2625, 2696, 2716, 2964, 3208, 3453, 3845] : List Nat) := by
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

private theorem baseQ_eq_6 : evalListXor B_OUTER.reverse 6 0 = 0xc7b9bd8000 := by decide
private theorem baseS_eq_6 : evalListXor S_OUTER.reverse 6 0 = 0xe46862715e9a237a935c6e2aa1973b253aa4f374dc27740f393b99921a0da683c60c54b5c068a6893a88d929c95466cb18b9210509c95715c9c7b7187bbc340744aea0410919b128b3d205a279da2a21c50555233c00b3af5bca907b872078c2807a000bbf6aa0670df26710b249181ae6f50712f3c47c9582f476519f197ec4219e78091fa88771eaacd02f92d7e02c33fed0637b85052461c029ec7d2dd0852f40f79e2770080046d900781422011dee4798c15b04e42f2c484797a928ba40068ec897f71b4b7b2b0f0fbde68c486231ad18957eeb4a92bc40819b363a18408c4844c611a1e61445d8d6e8c00400002021023419e0a0059d7ecfe92002100 := by decide
private theorem chunk_6_0 : checkChunk [120, 186, 551, 746, 762, 1064, 1514, 1722, 1871, 1961, 2052, 2254, 2298, 2324, 2502, 2546, 2664, 2690, 2734, 2954, 2974, 2982, 3164, 3254, 3412, 3518, 3790, 3798, 4038] S_INNER_10 0 0xe46862715e9a237a935c6e2aa1973b253aa4f374dc27740f393b99921a0da683c60c54b5c068a6893a88d929c95466cb18b9210509c95715c9c7b7187bbc340744aea0410919b128b3d205a279da2a21c50555233c00b3af5bca907b872078c2807a000bbf6aa0670df26710b249181ae6f50712f3c47c9582f476519f197ec4219e78091fa88771eaacd02f92d7e02c33fed0637b85052461c029ec7d2dd0852f40f79e2770080046d900781422011dee4798c15b04e42f2c484797a928ba40068ec897f71b4b7b2b0f0fbde68c486231ad18957eeb4a92bc40819b363a18408c4844c611a1e61445d8d6e8c00400002021023419e0a0059d7ecfe92002100 = true := by decide
private theorem chunk_6_1 : checkChunk [120, 186, 551, 746, 762, 1064, 1514, 1722, 1871, 1961, 2052, 2254, 2298, 2324, 2502, 2546, 2664, 2690, 2734, 2954, 2974, 2982, 3164, 3254, 3412, 3518, 3790, 3798, 4038] S_INNER_10 1 0x3b9ba760659ec7a3ba68b9d40c09f9dc8ca277e9b1e5d945b849652db432bba8543b7f080198affd4e3029d7a467f4b6169bf435da1fbfe7d523087cdaeddc8872d7b92cd0865eeb64e8d087ca08a4a949d4ac1d9bdd6e575ed43335725689ec2bf746a57e1eafff75d02435834149d6e6320b35ba4d379b22f500ec9e4267000b93a36d3e1a95202b806d00907f81e1c279cab1207d506cf29c5d2d52a13f0825fe8e58d2044abc75c0f6373825519f498edd5b78a9cc77c6d881efbe58202862dad4e01884dd9821820d46386ed87b292c61ebb02008a9b1ebef3db08c45e02f62b911e018062052da3292822181182f88ec54600c026019529cd78821e00c = true := by decide
private theorem chunk_6_2 : checkChunk [120, 186, 551, 746, 762, 1064, 1514, 1722, 1871, 1961, 2052, 2254, 2298, 2324, 2502, 2546, 2664, 2690, 2734, 2954, 2974, 2982, 3164, 3254, 3412, 3518, 3790, 3798, 4038] S_INNER_10 2 0x6dc6d10a75842e03f60859c29702a15e53be458b57daa92564778c17065341ac203d5096041930ff754d4b0841cc404e9829d6b17256a9788375484a2a138600042d0e80e588a910e5c79d6af190e32bfd84b654a80fc46a7ed60bf7d000aee454150bfb7efc3ebee3224df2a2430a0c3b88049d4c97f51d26e9933148820504195b67f5fb041e299855eb1094dbe021a860d1d426fd74f6e2b05a4cceb22c04716af13f96164ec05508df9275662a3f150228822d844c61a26eb5bdf2848a2852d8fea126717c0e7d0d9f8022070f6a6322b0422d8c6e733bafe029d247c56c25872f3c818c08003fa5b0b8100181180f04bcf801061c40c387d4fc1a01a188 = true := by decide
private theorem chunk_6_3 : checkChunk [120, 186, 551, 746, 762, 1064, 1514, 1722, 1871, 1961, 2052, 2254, 2298, 2324, 2502, 2546, 2664, 2690, 2734, 2954, 2974, 2982, 3164, 3254, 3412, 3518, 3790, 3798, 4038] S_INNER_10 3 0x581bf04d05f34b97e55526f431122b308cb67d55abfd07202fad50a393c1206c4866ead55987156aa8d5ef4d793ef2943f39b094f8d583ee0aca3b47774599c802b05da8259f6ce90a126db71c05e520a8004f1b0012a107d5be91c51a24208457e5ed5ebb143b47e62d4fb62a26d25b73d55fd9d9e6854f5c33d4b8cf31f5e850d1231854e4037ead7f4b12fd891fc2a926f663313874c8563005ff5bc1ce040660701ea66504fc24a5b9a2cc015bb182688c55409dce549672b02b364e21a4306ac6c841841521ee3f623dc401139769140020ca42d273a180070dd1a8210802211261008e104129220f441e204000228e408f209414208302a4d500206084 = true := by decide
theorem chunk_6 : checkChunk [120, 186, 551, 746, 762, 1064, 1514, 1722, 1871, 1961, 2052, 2254, 2298, 2324, 2502, 2546, 2664, 2690, 2734, 2954, 2974, 2982, 3164, 3254, 3412, 3518, 3790, 3798, 4038] S_INNER 0 0xe46862715e9a237a935c6e2aa1973b253aa4f374dc27740f393b99921a0da683c60c54b5c068a6893a88d929c95466cb18b9210509c95715c9c7b7187bbc340744aea0410919b128b3d205a279da2a21c50555233c00b3af5bca907b872078c2807a000bbf6aa0670df26710b249181ae6f50712f3c47c9582f476519f197ec4219e78091fa88771eaacd02f92d7e02c33fed0637b85052461c029ec7d2dd0852f40f79e2770080046d900781422011dee4798c15b04e42f2c484797a928ba40068ec897f71b4b7b2b0f0fbde68c486231ad18957eeb4a92bc40819b363a18408c4844c611a1e61445d8d6e8c00400002021023419e0a0059d7ecfe92002100 = true := by
  have hx0 : (0xe46862715e9a237a935c6e2aa1973b253aa4f374dc27740f393b99921a0da683c60c54b5c068a6893a88d929c95466cb18b9210509c95715c9c7b7187bbc340744aea0410919b128b3d205a279da2a21c50555233c00b3af5bca907b872078c2807a000bbf6aa0670df26710b249181ae6f50712f3c47c9582f476519f197ec4219e78091fa88771eaacd02f92d7e02c33fed0637b85052461c029ec7d2dd0852f40f79e2770080046d900781422011dee4798c15b04e42f2c484797a928ba40068ec897f71b4b7b2b0f0fbde68c486231ad18957eeb4a92bc40819b363a18408c4844c611a1e61445d8d6e8c00400002021023419e0a0059d7ecfe92002100 ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x6dc6d10a75842e03f60859c29702a15e53be458b57daa92564778c17065341ac203d5096041930ff754d4b0841cc404e9829d6b17256a9788375484a2a138600042d0e80e588a910e5c79d6af190e32bfd84b654a80fc46a7ed60bf7d000aee454150bfb7efc3ebee3224df2a2430a0c3b88049d4c97f51d26e9933148820504195b67f5fb041e299855eb1094dbe021a860d1d426fd74f6e2b05a4cceb22c04716af13f96164ec05508df9275662a3f150228822d844c61a26eb5bdf2848a2852d8fea126717c0e7d0d9f8022070f6a6322b0422d8c6e733bafe029d247c56c25872f3c818c08003fa5b0b8100181180f04bcf801061c40c387d4fc1a01a188 := by decide
  have hx1 : (0xe46862715e9a237a935c6e2aa1973b253aa4f374dc27740f393b99921a0da683c60c54b5c068a6893a88d929c95466cb18b9210509c95715c9c7b7187bbc340744aea0410919b128b3d205a279da2a21c50555233c00b3af5bca907b872078c2807a000bbf6aa0670df26710b249181ae6f50712f3c47c9582f476519f197ec4219e78091fa88771eaacd02f92d7e02c33fed0637b85052461c029ec7d2dd0852f40f79e2770080046d900781422011dee4798c15b04e42f2c484797a928ba40068ec897f71b4b7b2b0f0fbde68c486231ad18957eeb4a92bc40819b363a18408c4844c611a1e61445d8d6e8c00400002021023419e0a0059d7ecfe92002100 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x3b9ba760659ec7a3ba68b9d40c09f9dc8ca277e9b1e5d945b849652db432bba8543b7f080198affd4e3029d7a467f4b6169bf435da1fbfe7d523087cdaeddc8872d7b92cd0865eeb64e8d087ca08a4a949d4ac1d9bdd6e575ed43335725689ec2bf746a57e1eafff75d02435834149d6e6320b35ba4d379b22f500ec9e4267000b93a36d3e1a95202b806d00907f81e1c279cab1207d506cf29c5d2d52a13f0825fe8e58d2044abc75c0f6373825519f498edd5b78a9cc77c6d881efbe58202862dad4e01884dd9821820d46386ed87b292c61ebb02008a9b1ebef3db08c45e02f62b911e018062052da3292822181182f88ec54600c026019529cd78821e00c := by decide
  have hx2 : (0x6dc6d10a75842e03f60859c29702a15e53be458b57daa92564778c17065341ac203d5096041930ff754d4b0841cc404e9829d6b17256a9788375484a2a138600042d0e80e588a910e5c79d6af190e32bfd84b654a80fc46a7ed60bf7d000aee454150bfb7efc3ebee3224df2a2430a0c3b88049d4c97f51d26e9933148820504195b67f5fb041e299855eb1094dbe021a860d1d426fd74f6e2b05a4cceb22c04716af13f96164ec05508df9275662a3f150228822d844c61a26eb5bdf2848a2852d8fea126717c0e7d0d9f8022070f6a6322b0422d8c6e733bafe029d247c56c25872f3c818c08003fa5b0b8100181180f04bcf801061c40c387d4fc1a01a188 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x581bf04d05f34b97e55526f431122b308cb67d55abfd07202fad50a393c1206c4866ead55987156aa8d5ef4d793ef2943f39b094f8d583ee0aca3b47774599c802b05da8259f6ce90a126db71c05e520a8004f1b0012a107d5be91c51a24208457e5ed5ebb143b47e62d4fb62a26d25b73d55fd9d9e6854f5c33d4b8cf31f5e850d1231854e4037ead7f4b12fd891fc2a926f663313874c8563005ff5bc1ce040660701ea66504fc24a5b9a2cc015bb182688c55409dce549672b02b364e21a4306ac6c841841521ee3f623dc401139769140020ca42d273a180070dd1a8210802211261008e104129220f441e204000228e408f209414208302a4d500206084 := by decide
  have h01 : checkChunk [120, 186, 551, 746, 762, 1064, 1514, 1722, 1871, 1961, 2052, 2254, 2298, 2324, 2502, 2546, 2664, 2690, 2734, 2954, 2974, 2982, 3164, 3254, 3412, 3518, 3790, 3798, 4038] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0xe46862715e9a237a935c6e2aa1973b253aa4f374dc27740f393b99921a0da683c60c54b5c068a6893a88d929c95466cb18b9210509c95715c9c7b7187bbc340744aea0410919b128b3d205a279da2a21c50555233c00b3af5bca907b872078c2807a000bbf6aa0670df26710b249181ae6f50712f3c47c9582f476519f197ec4219e78091fa88771eaacd02f92d7e02c33fed0637b85052461c029ec7d2dd0852f40f79e2770080046d900781422011dee4798c15b04e42f2c484797a928ba40068ec897f71b4b7b2b0f0fbde68c486231ad18957eeb4a92bc40819b363a18408c4844c611a1e61445d8d6e8c00400002021023419e0a0059d7ecfe92002100 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_6_0, by rw [hx1]; exact chunk_6_1⟩
  have h23 : checkChunk [120, 186, 551, 746, 762, 1064, 1514, 1722, 1871, 1961, 2052, 2254, 2298, 2324, 2502, 2546, 2664, 2690, 2734, 2954, 2974, 2982, 3164, 3254, 3412, 3518, 3790, 3798, 4038] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x6dc6d10a75842e03f60859c29702a15e53be458b57daa92564778c17065341ac203d5096041930ff754d4b0841cc404e9829d6b17256a9788375484a2a138600042d0e80e588a910e5c79d6af190e32bfd84b654a80fc46a7ed60bf7d000aee454150bfb7efc3ebee3224df2a2430a0c3b88049d4c97f51d26e9933148820504195b67f5fb041e299855eb1094dbe021a860d1d426fd74f6e2b05a4cceb22c04716af13f96164ec05508df9275662a3f150228822d844c61a26eb5bdf2848a2852d8fea126717c0e7d0d9f8022070f6a6322b0422d8c6e733bafe029d247c56c25872f3c818c08003fa5b0b8100181180f04bcf801061c40c387d4fc1a01a188 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_6_2, by rw [hx2]; exact chunk_6_3⟩
  change checkChunk [120, 186, 551, 746, 762, 1064, 1514, 1722, 1871, 1961, 2052, 2254, 2298, 2324, 2502, 2546, 2664, 2690, 2734, 2954, 2974, 2982, 3164, 3254, 3412, 3518, 3790, 3798, 4038] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0xe46862715e9a237a935c6e2aa1973b253aa4f374dc27740f393b99921a0da683c60c54b5c068a6893a88d929c95466cb18b9210509c95715c9c7b7187bbc340744aea0410919b128b3d205a279da2a21c50555233c00b3af5bca907b872078c2807a000bbf6aa0670df26710b249181ae6f50712f3c47c9582f476519f197ec4219e78091fa88771eaacd02f92d7e02c33fed0637b85052461c029ec7d2dd0852f40f79e2770080046d900781422011dee4798c15b04e42f2c484797a928ba40068ec897f71b4b7b2b0f0fbde68c486231ad18957eeb4a92bc40819b363a18408c4844c611a1e61445d8d6e8c00400002021023419e0a0059d7ecfe92002100 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_6_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (120, 0x20d00591e0, [0, 7, 10, 64, 12, 19, 15, 51, 81, 52], [0, 7, 10, 72, 12, 19, 52, 15, 51, 81], [0, 7, 10, 64, 12, 15, 51, 52, 81]),
  (186, 0x54eff585d0, [0, 3, 6, 23, 74, 24, 7, 10, 58, 35, 32, 72], [0, 3, 6, 47, 7, 10, 36, 58, 75, 41, 24], [0, 3, 6, 23, 74, 24, 7, 36, 51, 75, 58]),
  (551, 0xe8e581ae44, [0, 1, 5, 25, 43, 66, 58], [0, 1, 5, 25, 43, 66, 58], [0, 1, 5, 25, 43, 66, 58]),
  (746, 0x3311c98574, [0, 3, 10, 73, 13, 17, 18, 28, 40, 81, 58, 16], [0, 3, 10, 73, 13, 27, 36, 28, 16, 58, 81, 40], [0, 3, 10, 73, 13, 17, 46, 16, 58, 40, 81]),
  (762, 0xe6216595f4, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
  (1064, 0x5360b98942, [0, 4, 7, 59, 10, 47, 82, 57, 84], [0, 4, 7, 9, 15, 20, 10, 19, 84, 38, 28, 59], [0, 4, 7, 9, 15, 20, 10, 47, 17, 57, 84]),
  (1514, 0xa72479957a, [0, 5, 9, 59, 63, 73], [0, 5, 9, 59, 63, 73], [0, 5, 9, 59, 63, 73]),
  (1722, 0x40a1759dd6, [0, 4, 9, 15, 13, 44, 10, 57, 82, 84], [0, 4, 9, 15, 10, 57, 82, 84], [0, 4, 9, 15, 13, 44, 10, 57, 82, 84]),
  (1871, 0x177589b72e, [0, 1, 5, 23, 46, 7, 10, 75, 84, 53, 63, 12], [0, 1, 5, 23, 46, 7, 10, 75, 84, 53, 63, 12], [0, 1, 5, 23, 46, 7, 10, 75, 84, 53, 63, 12]),
  (1961, 0xfd1cf1a95e, [0, 2, 4, 9, 73, 20, 67, 7, 14], [0, 2, 4, 9, 73, 20, 67, 7, 14], [0, 2, 4, 9, 73, 20, 67, 7, 14]),
  (2052, 0x93db99a01, [0, 9, 10, 19, 73, 40, 58, 17, 47, 76, 44, 21, 23], [0, 9, 10, 19, 73, 59, 17, 77, 54, 37, 21, 40, 27], [0, 9, 10, 19, 73, 59, 17, 77, 76, 21, 37, 40]),
  (2254, 0x7ef1ad8731, [0, 4, 7, 9, 59, 63, 73], [0, 4, 7, 9, 59, 63, 73], [0, 4, 7, 9, 59, 63, 73]),
  (2298, 0x3597899df1, [0, 3, 4, 18, 26, 33, 5, 43, 62, 84, 29, 57, 16], [0, 3, 4, 18, 26, 33, 5, 62, 9, 57, 84, 39, 53], [0, 3, 4, 18, 26, 33, 5, 62, 9, 57, 84, 39, 53]),
  (2324, 0x5c76258289, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
  (2502, 0xfd79798639, [0, 1, 3, 41, 61, 6, 22, 27, 9, 73, 12, 57, 19], [0, 1, 3, 41, 61, 6, 22, 63, 9, 73, 59], [0, 1, 3, 41, 61, 6, 22, 27, 63, 9, 59, 73]),
  (2546, 0xb61f5d9cf9, [0, 1, 5, 23, 6, 9, 63, 48, 14, 20, 25, 65, 10], [0, 1, 5, 23, 6, 9, 63, 48, 82, 65, 31, 14], [0, 1, 5, 38, 66, 82, 6, 22, 65, 14, 9, 10]),
  (2664, 0x2656458965, [0, 1, 4, 18, 7, 10, 57, 82, 84], [0, 1, 4, 18, 7, 10, 84, 82, 57], [0, 1, 4, 61, 41, 7, 24, 82, 10, 84, 57]),
  (2690, 0x8b029d8415, [0, 2, 4, 9, 63, 44, 5, 41, 42, 71], [0, 2, 4, 9, 63, 44, 5, 41, 42, 71], [0, 2, 4, 9, 63, 5, 41, 42, 71]),
  (2734, 0x16a7f18755, [0, 5, 8, 20, 83, 9, 59, 63, 73], [0, 5, 8, 20, 83, 9, 59, 63, 73], [0, 5, 8, 20, 83, 9, 59, 63, 73]),
  (2954, 0x88a49851d, [0, 5, 7, 24, 41, 75, 58], [0, 5, 7, 24, 41, 75, 58], [0, 5, 7, 24, 41, 75, 58]),
  (2974, 0x9974a18f9d, [0, 2, 6, 9, 62, 61, 64, 69, 37, 75], [0, 2, 6, 9, 62, 61, 64, 69, 37, 75], [0, 2, 6, 9, 62, 61, 64, 69, 37, 75]),
  (2982, 0x952f25865d, [0, 1, 5, 25, 58, 6, 22, 73, 9, 63, 59], [0, 1, 5, 25, 58, 6, 22, 73, 9, 63, 59], [0, 1, 5, 25, 58, 6, 22, 73, 9, 63, 59]),
  (3164, 0x797ee18ba3, [0, 7, 9, 59, 26, 43, 10, 36, 37, 66, 82], [0, 7, 9, 59, 10, 38, 24, 79, 47, 82, 66, 37, 36], [0, 7, 9, 59, 26, 43, 10, 51, 82, 57, 36, 37]),
  (3254, 0xd42a3986d3, [0, 5, 8, 29, 83, 9, 59, 63, 73], [0, 5, 8, 29, 83, 9, 59, 63, 73], [0, 5, 8, 29, 83, 9, 59, 63, 73]),
  (3412, 0xfaf6358aab, [0, 1, 4, 18, 30, 35, 9, 15, 37, 36, 66, 82], [0, 1, 4, 18, 30, 35, 9, 15, 37, 36, 66, 82], [0, 1, 4, 18, 30, 35, 9, 15, 37, 36, 66, 82]),
  (3518, 0x57a2ed87db, [0, 2, 4, 9, 59, 63, 73], [0, 2, 4, 9, 59, 63, 73], [0, 2, 4, 9, 59, 63, 73]),
  (3790, 0x6abf2d9f37, [0, 1, 5, 23, 38, 66, 46], [0, 1, 5, 23, 38, 66, 46], [0, 1, 5, 23, 38, 66, 46]),
  (3798, 0xbc7c6586b7, [0, 3, 9, 59, 63, 73], [0, 3, 9, 59, 63, 73], [0, 3, 9, 59, 63, 73]),
  (4038, 0xe937f99e3f, [0, 4, 5, 68, 14, 34, 9, 15, 37, 63, 66, 36, 82], [0, 4, 5, 68, 14, 34, 9, 15, 37, 63, 66, 36, 82], [0, 4, 5, 68, 14, 34, 9, 15, 37, 63, 66, 36, 82]),
]
private theorem chunk_6_hits_killed :
    ([120, 186, 551, 746, 762, 1064, 1514, 1722, 1871, 1961, 2052, 2254, 2298, 2324, 2502, 2546, 2664, 2690, 2734, 2954, 2974, 2982, 3164, 3254, 3412, 3518, 3790, 3798, 4038]).all (fun idx12 =>
      chunk_6_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0xc7b9bd8000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((6 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xc7b9bd8000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 6 = 6 from rfl, baseQ_eq_6]
  have hseq : evalSliceS ((6 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0xe46862715e9a237a935c6e2aa1973b253aa4f374dc27740f393b99921a0da683c60c54b5c068a6893a88d929c95466cb18b9210509c95715c9c7b7187bbc340744aea0410919b128b3d205a279da2a21c50555233c00b3af5bca907b872078c2807a000bbf6aa0670df26710b249181ae6f50712f3c47c9582f476519f197ec4219e78091fa88771eaacd02f92d7e02c33fed0637b85052461c029ec7d2dd0852f40f79e2770080046d900781422011dee4798c15b04e42f2c484797a928ba40068ec897f71b4b7b2b0f0fbde68c486231ad18957eeb4a92bc40819b363a18408c4844c611a1e61445d8d6e8c00400002021023419e0a0059d7ecfe92002100 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 6 = 6 from rfl, baseS_eq_6]
  have hcc := checkChunk_spec [120, 186, 551, 746, 762, 1064, 1514, 1722, 1871, 1961, 2052, 2254, 2298, 2324, 2502, 2546, 2664, 2690, 2734, 2954, 2974, 2982, 3164, 3254, 3412, 3518, 3790, 3798, 4038] S_INNER 0 0xe46862715e9a237a935c6e2aa1973b253aa4f374dc27740f393b99921a0da683c60c54b5c068a6893a88d929c95466cb18b9210509c95715c9c7b7187bbc340744aea0410919b128b3d205a279da2a21c50555233c00b3af5bca907b872078c2807a000bbf6aa0670df26710b249181ae6f50712f3c47c9582f476519f197ec4219e78091fa88771eaacd02f92d7e02c33fed0637b85052461c029ec7d2dd0852f40f79e2770080046d900781422011dee4798c15b04e42f2c484797a928ba40068ec897f71b4b7b2b0f0fbde68c486231ad18957eeb4a92bc40819b363a18408c4844c611a1e61445d8d6e8c00400002021023419e0a0059d7ecfe92002100 chunk_6 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((6 <<< 12) ||| idx12)) (evalSliceS ((6 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([120, 186, 551, 746, 762, 1064, 1514, 1722, 1871, 1961, 2052, 2254, 2298, 2324, 2502, 2546, 2664, 2690, 2734, 2954, 2974, 2982, 3164, 3254, 3412, 3518, 3790, 3798, 4038] : List Nat) := by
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

private theorem baseQ_eq_7 : evalListXor B_OUTER.reverse 7 0 = 0xd0a931c000 := by decide
private theorem baseS_eq_7 : evalListXor S_OUTER.reverse 7 0 = 0x62a4376416002fb8759ad4821b4b5029b22658ff802af8f5fde8081e9f77200025f877ce100db2bd30cdd03acea970504c40acb00088b699d7f9112a2b324a00692034c001883b44116a8d69f3d8a02109824752c01b164826160a4887082c2454044af33efc347f61b0091ceec2c889a9985cb39013f3268c3b83c1d498ee201ad2c216de140a38ba650210902401c8ad40df9100b1486890062342980002084d1c025e40864ced2540e9c7ff0159b9356d8d9350b84815023ab056225c24283268076000f1cd142000164663e9c041691c53908000182c940e030210080c0802d2d21220080021c002f0810020218022c1c0d280060420090014910e200004 := by decide
private theorem chunk_7_0 : checkChunk [52, 187, 234, 254, 482, 494, 612, 702, 868, 950, 1190, 1206, 1454, 1580, 1588, 1852, 1953, 2127, 2194, 3034, 3119, 3450, 3722] S_INNER_10 0 0x62a4376416002fb8759ad4821b4b5029b22658ff802af8f5fde8081e9f77200025f877ce100db2bd30cdd03acea970504c40acb00088b699d7f9112a2b324a00692034c001883b44116a8d69f3d8a02109824752c01b164826160a4887082c2454044af33efc347f61b0091ceec2c889a9985cb39013f3268c3b83c1d498ee201ad2c216de140a38ba650210902401c8ad40df9100b1486890062342980002084d1c025e40864ced2540e9c7ff0159b9356d8d9350b84815023ab056225c24283268076000f1cd142000164663e9c041691c53908000182c940e030210080c0802d2d21220080021c002f0810020218022c1c0d280060420090014910e200004 = true := by decide
private theorem chunk_7_1 : checkChunk [52, 187, 234, 254, 482, 494, 612, 702, 868, 950, 1190, 1206, 1454, 1580, 1588, 1852, 1953, 2127, 2194, 3034, 3119, 3450, 3722] S_INNER_10 1 0x5779162366774a2c66c7abb4bd5bda476d2e60217c0d56f0b632d4aa0ae541c04da3cd8d4d939728ed55747ff65bc28aeb50ca958a0b9c0f5e466227766455c86fbd67e8c19ffebdfebf7db41e4da62a5c06be1d680673258d7e907a4d2ca24457f4ac56fb14318664bf0b5866a710dee1c507f705628374f6e1c448532b1ecc535886fb71f4176f8f4fa212f976fe2bac06f8261774485624867cf10d73e0083a16837f70f506d154ed8ff746662837a20729443da1ca203626b5c0e6968fa450da3f096704a43bb332ebfb85efdcbc632ae3f267cea42c0e21e42613e7e86c2574ef4fa10a1860d6854f7d0e01e0980f4b3ca5a1940c40498564b81401c108 = true := by decide
private theorem chunk_7_2 : checkChunk [52, 187, 234, 254, 482, 494, 612, 702, 868, 950, 1190, 1206, 1454, 1580, 1588, 1852, 1953, 2127, 2194, 3034, 3119, 3450, 3722] S_INNER_10 2 0x1246049766da38c2aa74ba2265082c5b23252439a3226906a0c3d90b884bbc439a5e2134812082ad62816a013f0767265e2e81122428a9008102211869a0f401947d044f49109467f90305925d5e1a8e856a4545bd4d918ad7ca8b8ef7a854c2816e108fbf6a0c7f24d629f47a553043c7f085ff3b841f2f2fd579585eb7cc841904263b4ea9c663c9a2402fdd29febc61fe34311f46ccc34aa7b909160f3046e82fc1834e702ad7425a6520b255397fe8bdc9d688c4a3652908192aa4a25a460d8154859f105adefbd793d9f860bad2924325bfa62c2f68465eb32712c68e02f917962c09e1640bbfacd579c21e0982fc76c09c09e126093502c938621808c = true := by decide
private theorem chunk_7_3 : checkChunk [52, 187, 234, 254, 482, 494, 612, 702, 868, 950, 1190, 1206, 1454, 1580, 1588, 1852, 1953, 2127, 2194, 3034, 3119, 3450, 3722] S_INNER_10 3 0x34f9410e061ac61839fa3494804008ab6d3a6a9d6615889521d6e1242d16da0451fe5850158c2dbf0bb0b2e52b02c4a8c2f28e34a8c1a00681af511cdbcc10881fda836c3486ccbf9045c084c840e7a3bdd25d1bf3c9bc750614328a255e0b2c2be607ad3e1ea53ef74260dbcfc08b537422531b66c931a08827101c02588c24081a068e1b0a813109b0840094806008c759c4f406316cf2802a24230413110419887d39049448910588c062b242221969e1784a0595c803668c84046e808e28026a2d213e046c827c8f848079801750231282391dac7ef61e4a0c1672c38c840837443f419c0e01ad7d72ab92002180024d907ee10c1a00d3d55cba9c004180 = true := by decide
theorem chunk_7 : checkChunk [52, 187, 234, 254, 482, 494, 612, 702, 868, 950, 1190, 1206, 1454, 1580, 1588, 1852, 1953, 2127, 2194, 3034, 3119, 3450, 3722] S_INNER 0 0x62a4376416002fb8759ad4821b4b5029b22658ff802af8f5fde8081e9f77200025f877ce100db2bd30cdd03acea970504c40acb00088b699d7f9112a2b324a00692034c001883b44116a8d69f3d8a02109824752c01b164826160a4887082c2454044af33efc347f61b0091ceec2c889a9985cb39013f3268c3b83c1d498ee201ad2c216de140a38ba650210902401c8ad40df9100b1486890062342980002084d1c025e40864ced2540e9c7ff0159b9356d8d9350b84815023ab056225c24283268076000f1cd142000164663e9c041691c53908000182c940e030210080c0802d2d21220080021c002f0810020218022c1c0d280060420090014910e200004 = true := by
  have hx0 : (0x62a4376416002fb8759ad4821b4b5029b22658ff802af8f5fde8081e9f77200025f877ce100db2bd30cdd03acea970504c40acb00088b699d7f9112a2b324a00692034c001883b44116a8d69f3d8a02109824752c01b164826160a4887082c2454044af33efc347f61b0091ceec2c889a9985cb39013f3268c3b83c1d498ee201ad2c216de140a38ba650210902401c8ad40df9100b1486890062342980002084d1c025e40864ced2540e9c7ff0159b9356d8d9350b84815023ab056225c24283268076000f1cd142000164663e9c041691c53908000182c940e030210080c0802d2d21220080021c002f0810020218022c1c0d280060420090014910e200004 ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x1246049766da38c2aa74ba2265082c5b23252439a3226906a0c3d90b884bbc439a5e2134812082ad62816a013f0767265e2e81122428a9008102211869a0f401947d044f49109467f90305925d5e1a8e856a4545bd4d918ad7ca8b8ef7a854c2816e108fbf6a0c7f24d629f47a553043c7f085ff3b841f2f2fd579585eb7cc841904263b4ea9c663c9a2402fdd29febc61fe34311f46ccc34aa7b909160f3046e82fc1834e702ad7425a6520b255397fe8bdc9d688c4a3652908192aa4a25a460d8154859f105adefbd793d9f860bad2924325bfa62c2f68465eb32712c68e02f917962c09e1640bbfacd579c21e0982fc76c09c09e126093502c938621808c := by decide
  have hx1 : (0x62a4376416002fb8759ad4821b4b5029b22658ff802af8f5fde8081e9f77200025f877ce100db2bd30cdd03acea970504c40acb00088b699d7f9112a2b324a00692034c001883b44116a8d69f3d8a02109824752c01b164826160a4887082c2454044af33efc347f61b0091ceec2c889a9985cb39013f3268c3b83c1d498ee201ad2c216de140a38ba650210902401c8ad40df9100b1486890062342980002084d1c025e40864ced2540e9c7ff0159b9356d8d9350b84815023ab056225c24283268076000f1cd142000164663e9c041691c53908000182c940e030210080c0802d2d21220080021c002f0810020218022c1c0d280060420090014910e200004 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x5779162366774a2c66c7abb4bd5bda476d2e60217c0d56f0b632d4aa0ae541c04da3cd8d4d939728ed55747ff65bc28aeb50ca958a0b9c0f5e466227766455c86fbd67e8c19ffebdfebf7db41e4da62a5c06be1d680673258d7e907a4d2ca24457f4ac56fb14318664bf0b5866a710dee1c507f705628374f6e1c448532b1ecc535886fb71f4176f8f4fa212f976fe2bac06f8261774485624867cf10d73e0083a16837f70f506d154ed8ff746662837a20729443da1ca203626b5c0e6968fa450da3f096704a43bb332ebfb85efdcbc632ae3f267cea42c0e21e42613e7e86c2574ef4fa10a1860d6854f7d0e01e0980f4b3ca5a1940c40498564b81401c108 := by decide
  have hx2 : (0x1246049766da38c2aa74ba2265082c5b23252439a3226906a0c3d90b884bbc439a5e2134812082ad62816a013f0767265e2e81122428a9008102211869a0f401947d044f49109467f90305925d5e1a8e856a4545bd4d918ad7ca8b8ef7a854c2816e108fbf6a0c7f24d629f47a553043c7f085ff3b841f2f2fd579585eb7cc841904263b4ea9c663c9a2402fdd29febc61fe34311f46ccc34aa7b909160f3046e82fc1834e702ad7425a6520b255397fe8bdc9d688c4a3652908192aa4a25a460d8154859f105adefbd793d9f860bad2924325bfa62c2f68465eb32712c68e02f917962c09e1640bbfacd579c21e0982fc76c09c09e126093502c938621808c ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x34f9410e061ac61839fa3494804008ab6d3a6a9d6615889521d6e1242d16da0451fe5850158c2dbf0bb0b2e52b02c4a8c2f28e34a8c1a00681af511cdbcc10881fda836c3486ccbf9045c084c840e7a3bdd25d1bf3c9bc750614328a255e0b2c2be607ad3e1ea53ef74260dbcfc08b537422531b66c931a08827101c02588c24081a068e1b0a813109b0840094806008c759c4f406316cf2802a24230413110419887d39049448910588c062b242221969e1784a0595c803668c84046e808e28026a2d213e046c827c8f848079801750231282391dac7ef61e4a0c1672c38c840837443f419c0e01ad7d72ab92002180024d907ee10c1a00d3d55cba9c004180 := by decide
  have h01 : checkChunk [52, 187, 234, 254, 482, 494, 612, 702, 868, 950, 1190, 1206, 1454, 1580, 1588, 1852, 1953, 2127, 2194, 3034, 3119, 3450, 3722] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x62a4376416002fb8759ad4821b4b5029b22658ff802af8f5fde8081e9f77200025f877ce100db2bd30cdd03acea970504c40acb00088b699d7f9112a2b324a00692034c001883b44116a8d69f3d8a02109824752c01b164826160a4887082c2454044af33efc347f61b0091ceec2c889a9985cb39013f3268c3b83c1d498ee201ad2c216de140a38ba650210902401c8ad40df9100b1486890062342980002084d1c025e40864ced2540e9c7ff0159b9356d8d9350b84815023ab056225c24283268076000f1cd142000164663e9c041691c53908000182c940e030210080c0802d2d21220080021c002f0810020218022c1c0d280060420090014910e200004 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_7_0, by rw [hx1]; exact chunk_7_1⟩
  have h23 : checkChunk [52, 187, 234, 254, 482, 494, 612, 702, 868, 950, 1190, 1206, 1454, 1580, 1588, 1852, 1953, 2127, 2194, 3034, 3119, 3450, 3722] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x1246049766da38c2aa74ba2265082c5b23252439a3226906a0c3d90b884bbc439a5e2134812082ad62816a013f0767265e2e81122428a9008102211869a0f401947d044f49109467f90305925d5e1a8e856a4545bd4d918ad7ca8b8ef7a854c2816e108fbf6a0c7f24d629f47a553043c7f085ff3b841f2f2fd579585eb7cc841904263b4ea9c663c9a2402fdd29febc61fe34311f46ccc34aa7b909160f3046e82fc1834e702ad7425a6520b255397fe8bdc9d688c4a3652908192aa4a25a460d8154859f105adefbd793d9f860bad2924325bfa62c2f68465eb32712c68e02f917962c09e1640bbfacd579c21e0982fc76c09c09e126093502c938621808c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_7_2, by rw [hx2]; exact chunk_7_3⟩
  change checkChunk [52, 187, 234, 254, 482, 494, 612, 702, 868, 950, 1190, 1206, 1454, 1580, 1588, 1852, 1953, 2127, 2194, 3034, 3119, 3450, 3722] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x62a4376416002fb8759ad4821b4b5029b22658ff802af8f5fde8081e9f77200025f877ce100db2bd30cdd03acea970504c40acb00088b699d7f9112a2b324a00692034c001883b44116a8d69f3d8a02109824752c01b164826160a4887082c2454044af33efc347f61b0091ceec2c889a9985cb39013f3268c3b83c1d498ee201ad2c216de140a38ba650210902401c8ad40df9100b1486890062342980002084d1c025e40864ced2540e9c7ff0159b9356d8d9350b84815023ab056225c24283268076000f1cd142000164663e9c041691c53908000182c940e030210080c0802d2d21220080021c002f0810020218022c1c0d280060420090014910e200004 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_7_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (52, 0x9bcf15dac0, [0, 1, 2, 47, 72, 74, 79], [0, 1, 2, 47, 72, 74, 79], [0, 1, 2, 47, 72, 74, 79]),
  (187, 0x6eef81e5d0, [0, 1, 4, 61, 41, 7, 58, 21, 80, 68, 54], [0, 1, 4, 18, 7, 9, 10, 28, 68, 51, 80, 54, 21], [0, 1, 4, 18, 7, 21, 58, 68, 54, 80]),
  (234, 0x7dfde9cd70, [0, 2, 4, 63, 9, 62, 5, 61, 31, 80, 32, 77], [0, 2, 4, 63, 9, 62, 5, 61, 80, 32, 31, 73], [0, 2, 4, 63, 9, 26, 77, 5, 27, 61, 80, 32]),
  (254, 0xec0301c7f0, [0, 3, 7, 27, 8, 20, 54, 71, 37], [0, 3, 7, 27, 8, 9, 20, 71, 37, 54], [0, 3, 7, 27, 8, 9, 20, 71, 54, 37]),
  (482, 0xfe753dcc78, [0, 3, 5, 9, 63, 6, 48, 14, 7, 78, 24, 27, 44, 37], [0, 3, 5, 9, 63, 6, 48, 14, 7, 31, 27, 37, 55, 20, 24], [0, 3, 5, 9, 63, 6, 48, 14, 20, 27, 24, 78, 44, 61]),
  (494, 0xb9489ddf78, [0, 4, 6, 34, 9, 15, 13, 44, 16, 58, 37, 48, 70], [0, 4, 6, 50, 68, 58, 9, 15, 37, 48, 16, 70], [0, 4, 6, 34, 9, 15, 13, 44, 48, 69, 70, 10, 25]),
  (612, 0xfc3129da64, [0, 1, 4, 33, 41, 7, 75, 83, 63, 49, 10, 25, 74, 34, 66], [0, 1, 4, 33, 41, 7, 75, 63, 47, 49, 10, 58, 74], [0, 1, 4, 33, 41, 7, 75, 63, 47, 49, 10, 74, 25, 66]),
  (702, 0x5ecd91d7d4, [0, 2, 5, 41, 18, 33, 61], [0, 2, 5, 41, 18, 33, 61], [0, 2, 5, 41, 18, 33, 61]),
  (868, 0x7c4a19d26c, [0, 9, 10, 12, 13, 35, 44, 23], [0, 9, 10, 12, 13, 35, 44, 23], [0, 9, 10, 12, 13, 35, 44, 23]),
  (950, 0xdd4545d6dc, [0, 5, 6, 17, 34, 68, 51], [0, 5, 6, 17, 34, 68, 51], [0, 5, 6, 17, 34, 68, 51]),
  (1190, 0x9c4059d652, [0, 1, 5, 37, 66, 82, 36], [0, 1, 5, 37, 66, 82, 36], [0, 1, 5, 37, 66, 82, 36]),
  (1206, 0x4970f5c6d2, [0, 4, 6, 54, 68, 83, 7, 29, 10, 47, 82, 69], [0, 4, 6, 51, 7, 36, 70, 19, 24, 83, 69, 73, 10], [0, 4, 6, 51, 7, 36, 10, 43, 19, 70, 69, 21, 22]),
  (1454, 0x1fc88dd75a, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (1580, 0x5942dddb46, [0, 7, 8, 36, 37, 52, 9, 11, 20, 59, 54, 48], [0, 7, 8, 36, 37, 52, 9, 11, 20, 59, 54, 48], [0, 7, 8, 36, 37, 52, 9, 11, 20, 59, 54, 48]),
  (1588, 0x8f8195c2c6, [0, 7, 9, 73, 23, 35, 10, 41, 33, 82, 37, 81], [0, 7, 9, 73, 23, 35, 10, 24, 83, 66, 72, 37], [0, 7, 9, 73, 10, 83, 24, 82, 37, 66, 36]),
  (1852, 0xc0941c3ce, [0, 1, 4, 33, 41, 9, 15, 25, 48, 82, 24, 74], [0, 1, 4, 33, 41, 9, 15, 25, 48, 82, 24, 74], [0, 1, 4, 33, 41, 9, 15, 25, 48, 82, 24, 74]),
  (1953, 0xe9ff99e05e, [0, 1, 3, 4, 7, 27, 31, 55, 11, 73], [0, 1, 3, 4, 7, 10, 11, 31, 55, 73], [0, 1, 3, 4, 7, 11, 55, 31, 73]),
  (2127, 0x1e1af5e721, [0, 1, 5, 23, 38, 66, 46], [0, 1, 5, 23, 38, 66, 46], [0, 1, 5, 23, 38, 66, 46]),
  (2194, 0x10de11dc91, [0, 2, 4, 63, 9, 15, 5, 68, 17, 51, 34], [0, 2, 4, 63, 9, 15, 7, 67, 5, 36, 79, 17, 48, 68], [0, 2, 4, 63, 9, 7, 14, 15, 5, 53, 17, 33, 51, 48]),
  (3034, 0x219855cdbd, [0, 2, 4, 23, 8, 51, 16, 36, 35, 53, 32, 72], [0, 2, 4, 23, 8, 51, 16, 36, 53, 32, 71, 10], [0, 2, 4, 73, 8, 10, 69, 51, 71, 35, 23, 32, 9]),
  (3119, 0x620229ff43, [0, 4, 5, 8, 23, 31, 38, 49, 79, 30, 44, 70, 9], [0, 4, 5, 8, 10, 9, 63, 66, 23, 44, 31, 48, 70], [0, 4, 5, 8, 27, 9, 63, 69, 79, 70, 48, 11, 56]),
  (3450, 0xb5a535c5eb, [0, 2, 4, 9, 59, 63, 73], [0, 2, 4, 9, 59, 63, 73], [0, 2, 4, 9, 59, 63, 73]),
  (3722, 0xd253d9dd17, [0, 1, 5, 43, 9, 26, 63, 51, 34, 68, 17], [0, 1, 5, 23, 66, 37, 9, 26, 34, 47, 51, 12, 44], [0, 1, 5, 23, 66, 37, 9, 35, 68, 76, 17, 34]),
]
private theorem chunk_7_hits_killed :
    ([52, 187, 234, 254, 482, 494, 612, 702, 868, 950, 1190, 1206, 1454, 1580, 1588, 1852, 1953, 2127, 2194, 3034, 3119, 3450, 3722]).all (fun idx12 =>
      chunk_7_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0xd0a931c000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((7 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xd0a931c000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 7 = 7 from rfl, baseQ_eq_7]
  have hseq : evalSliceS ((7 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x62a4376416002fb8759ad4821b4b5029b22658ff802af8f5fde8081e9f77200025f877ce100db2bd30cdd03acea970504c40acb00088b699d7f9112a2b324a00692034c001883b44116a8d69f3d8a02109824752c01b164826160a4887082c2454044af33efc347f61b0091ceec2c889a9985cb39013f3268c3b83c1d498ee201ad2c216de140a38ba650210902401c8ad40df9100b1486890062342980002084d1c025e40864ced2540e9c7ff0159b9356d8d9350b84815023ab056225c24283268076000f1cd142000164663e9c041691c53908000182c940e030210080c0802d2d21220080021c002f0810020218022c1c0d280060420090014910e200004 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 7 = 7 from rfl, baseS_eq_7]
  have hcc := checkChunk_spec [52, 187, 234, 254, 482, 494, 612, 702, 868, 950, 1190, 1206, 1454, 1580, 1588, 1852, 1953, 2127, 2194, 3034, 3119, 3450, 3722] S_INNER 0 0x62a4376416002fb8759ad4821b4b5029b22658ff802af8f5fde8081e9f77200025f877ce100db2bd30cdd03acea970504c40acb00088b699d7f9112a2b324a00692034c001883b44116a8d69f3d8a02109824752c01b164826160a4887082c2454044af33efc347f61b0091ceec2c889a9985cb39013f3268c3b83c1d498ee201ad2c216de140a38ba650210902401c8ad40df9100b1486890062342980002084d1c025e40864ced2540e9c7ff0159b9356d8d9350b84815023ab056225c24283268076000f1cd142000164663e9c041691c53908000182c940e030210080c0802d2d21220080021c002f0810020218022c1c0d280060420090014910e200004 chunk_7 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((7 <<< 12) ||| idx12)) (evalSliceS ((7 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([52, 187, 234, 254, 482, 494, 612, 702, 868, 950, 1190, 1206, 1454, 1580, 1588, 1852, 1953, 2127, 2194, 3034, 3119, 3450, 3722] : List Nat) := by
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

private theorem baseQ_eq_8 : evalListXor B_OUTER.reverse 8 0 = 0x8618da0000 := by decide
private theorem baseS_eq_8 : evalListXor S_OUTER.reverse 8 0 = 0x44e2bce1ac8f4593ef759b7c1c3979609fcd0f3091ecd9edab2b7656d542fae87e53fe2a00668260f59aad1290056a157f8e77fc51a43a0330983dfd99dbe8c06c6aa19133f1706e6228cf01d868c2d548a88749417b39724552145bceebdb287042aa416b143ecf52fdcb758b8a509d68325ac48b67c114c129aee55663a0cc5ad1bd0856980871a41a6ba6a976fbf146c9ef1734c1c006f746bbeb0070d200417b8b2e308568f4d56de654fc5b399cb50fffd704aca2d1629e0c57c4deaf8c1258fc8f490bf9a581b0afbd9e969e9e047d0abb6bf2a5802dc80b30827eac0c5f16165e200a1a41d282afef9e41c0165d2e141f00940a604080696b9e610104 := by decide
private theorem chunk_8_0 : checkChunk [104, 332, 965, 1263, 1440, 1521, 1876, 1912, 2011, 2108, 2126, 2204, 2273, 2374, 2586, 2764, 2822, 2987, 3005, 3102, 3884, 3988] S_INNER_10 0 0x44e2bce1ac8f4593ef759b7c1c3979609fcd0f3091ecd9edab2b7656d542fae87e53fe2a00668260f59aad1290056a157f8e77fc51a43a0330983dfd99dbe8c06c6aa19133f1706e6228cf01d868c2d548a88749417b39724552145bceebdb287042aa416b143ecf52fdcb758b8a509d68325ac48b67c114c129aee55663a0cc5ad1bd0856980871a41a6ba6a976fbf146c9ef1734c1c006f746bbeb0070d200417b8b2e308568f4d56de654fc5b399cb50fffd704aca2d1629e0c57c4deaf8c1258fc8f490bf9a581b0afbd9e969e9e047d0abb6bf2a5802dc80b30827eac0c5f16165e200a1a41d282afef9e41c0165d2e141f00940a604080696b9e610104 = true := by decide
private theorem chunk_8_1 : checkChunk [104, 332, 965, 1263, 1440, 1521, 1876, 1912, 2011, 2108, 2126, 2204, 2273, 2374, 2586, 2764, 2822, 2987, 3005, 3102, 3884, 3988] S_INNER_10 1 0x713f9da6dcf82007fc28e44aba29f30e40c537ee6dcb77e8e0f1aae240d09b28160844695df8a7f528020957a8f7d8cfd89e11d9db271095b9274ef0c48df7086af7f2b9f3e6b5978dfd3fdc35fdc4de1d2c7e06e9665c1fee3a8e6904cf554873b24ce4aefc3b3657f2c93103ef88ca206f01801e16b146bbf3e96cd1d05020135bf9e5f97815269130cba4c0240412478fc8a02304c03843c6e4589503300036710a0f00f622c8a4c08064453c481222655b0069b520e4568209c10014040070eac4e62efe908a12825200789082630e4bbad98c3c1980b7e7ec148191486878b02b03a1080200c40510139060010e70a4e86821060200000519428440c008 = true := by decide
private theorem chunk_8_2 : checkChunk [104, 332, 965, 1263, 1440, 1521, 1876, 1912, 2011, 2108, 2126, 2204, 2273, 2374, 2586, 2764, 2822, 2987, 3005, 3102, 3884, 3988] S_INNER_10 2 0x2762ebcccce2c9a7b048045c2122ab8c9fd9058c8bf407883ccf43d8f2b1612c620e6bf7587938f7137f6b884d5c6c37562c335d736e060aef710ec63473ad801c0d4515c6e8426c0cd272310e65835ca97c644fdab4f622ce38b6aba69972400c5001baae1eaa77c100a0f622edcb10fdd50e28e8cc73c0bfef7ab10710322401933d7d3c669e2f22e54db4c48065d22d96d3c52584e4a253eae3390910230c62e5756844e426b48408a9c1087f33b27ee9aed93c98a0f232343d934cc8ae0040e8eea7100b311c4e0dc0c662f9557244456b7011907f5a3da3e300e35ac8e47255bd2ec09c0c20a97a92390240010e5028b8c4400c1c20dad051691660818c = true := by decide
private theorem chunk_8_3 : checkChunk [104, 332, 965, 1263, 1440, 1521, 1876, 1912, 2011, 2108, 2126, 2204, 2273, 2374, 2586, 2764, 2822, 2987, 3005, 3102, 3884, 3988] S_INNER_10 3 0x12bfca8bbc95ac33a3157b6a873221e240d13d5277d3a98d77159f6c672300ec0a55d1b405e71d62cee7cfcd75aedeedf13c5578f9ed2c9c66ce7dcb6925b2481a90163d06ff8795e30782ece3f08557fcf89d0072a9934f65502c996cbdfc200fa0e71f6bf6af8ec40fa2b2aa881347b588556c7dbd0392c5353d3880a3c2c8481979909386837817cfedb6add29a312cd0f4723241e49ce76abc8a9c63c10c15eff44974976c88f5a5cff1b118423ce9830a0e518122c7062838058802058c225ad6ce77fe5833dd3f3d7b84ff498f4e73db12f65ec35aa78c0424e0b52c8055f38073419e1461bffd2dc50c61c0167da244b3619e14409a5521400c414080 = true := by decide
theorem chunk_8 : checkChunk [104, 332, 965, 1263, 1440, 1521, 1876, 1912, 2011, 2108, 2126, 2204, 2273, 2374, 2586, 2764, 2822, 2987, 3005, 3102, 3884, 3988] S_INNER 0 0x44e2bce1ac8f4593ef759b7c1c3979609fcd0f3091ecd9edab2b7656d542fae87e53fe2a00668260f59aad1290056a157f8e77fc51a43a0330983dfd99dbe8c06c6aa19133f1706e6228cf01d868c2d548a88749417b39724552145bceebdb287042aa416b143ecf52fdcb758b8a509d68325ac48b67c114c129aee55663a0cc5ad1bd0856980871a41a6ba6a976fbf146c9ef1734c1c006f746bbeb0070d200417b8b2e308568f4d56de654fc5b399cb50fffd704aca2d1629e0c57c4deaf8c1258fc8f490bf9a581b0afbd9e969e9e047d0abb6bf2a5802dc80b30827eac0c5f16165e200a1a41d282afef9e41c0165d2e141f00940a604080696b9e610104 = true := by
  have hx0 : (0x44e2bce1ac8f4593ef759b7c1c3979609fcd0f3091ecd9edab2b7656d542fae87e53fe2a00668260f59aad1290056a157f8e77fc51a43a0330983dfd99dbe8c06c6aa19133f1706e6228cf01d868c2d548a88749417b39724552145bceebdb287042aa416b143ecf52fdcb758b8a509d68325ac48b67c114c129aee55663a0cc5ad1bd0856980871a41a6ba6a976fbf146c9ef1734c1c006f746bbeb0070d200417b8b2e308568f4d56de654fc5b399cb50fffd704aca2d1629e0c57c4deaf8c1258fc8f490bf9a581b0afbd9e969e9e047d0abb6bf2a5802dc80b30827eac0c5f16165e200a1a41d282afef9e41c0165d2e141f00940a604080696b9e610104 ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x2762ebcccce2c9a7b048045c2122ab8c9fd9058c8bf407883ccf43d8f2b1612c620e6bf7587938f7137f6b884d5c6c37562c335d736e060aef710ec63473ad801c0d4515c6e8426c0cd272310e65835ca97c644fdab4f622ce38b6aba69972400c5001baae1eaa77c100a0f622edcb10fdd50e28e8cc73c0bfef7ab10710322401933d7d3c669e2f22e54db4c48065d22d96d3c52584e4a253eae3390910230c62e5756844e426b48408a9c1087f33b27ee9aed93c98a0f232343d934cc8ae0040e8eea7100b311c4e0dc0c662f9557244456b7011907f5a3da3e300e35ac8e47255bd2ec09c0c20a97a92390240010e5028b8c4400c1c20dad051691660818c := by decide
  have hx1 : (0x44e2bce1ac8f4593ef759b7c1c3979609fcd0f3091ecd9edab2b7656d542fae87e53fe2a00668260f59aad1290056a157f8e77fc51a43a0330983dfd99dbe8c06c6aa19133f1706e6228cf01d868c2d548a88749417b39724552145bceebdb287042aa416b143ecf52fdcb758b8a509d68325ac48b67c114c129aee55663a0cc5ad1bd0856980871a41a6ba6a976fbf146c9ef1734c1c006f746bbeb0070d200417b8b2e308568f4d56de654fc5b399cb50fffd704aca2d1629e0c57c4deaf8c1258fc8f490bf9a581b0afbd9e969e9e047d0abb6bf2a5802dc80b30827eac0c5f16165e200a1a41d282afef9e41c0165d2e141f00940a604080696b9e610104 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x713f9da6dcf82007fc28e44aba29f30e40c537ee6dcb77e8e0f1aae240d09b28160844695df8a7f528020957a8f7d8cfd89e11d9db271095b9274ef0c48df7086af7f2b9f3e6b5978dfd3fdc35fdc4de1d2c7e06e9665c1fee3a8e6904cf554873b24ce4aefc3b3657f2c93103ef88ca206f01801e16b146bbf3e96cd1d05020135bf9e5f97815269130cba4c0240412478fc8a02304c03843c6e4589503300036710a0f00f622c8a4c08064453c481222655b0069b520e4568209c10014040070eac4e62efe908a12825200789082630e4bbad98c3c1980b7e7ec148191486878b02b03a1080200c40510139060010e70a4e86821060200000519428440c008 := by decide
  have hx2 : (0x2762ebcccce2c9a7b048045c2122ab8c9fd9058c8bf407883ccf43d8f2b1612c620e6bf7587938f7137f6b884d5c6c37562c335d736e060aef710ec63473ad801c0d4515c6e8426c0cd272310e65835ca97c644fdab4f622ce38b6aba69972400c5001baae1eaa77c100a0f622edcb10fdd50e28e8cc73c0bfef7ab10710322401933d7d3c669e2f22e54db4c48065d22d96d3c52584e4a253eae3390910230c62e5756844e426b48408a9c1087f33b27ee9aed93c98a0f232343d934cc8ae0040e8eea7100b311c4e0dc0c662f9557244456b7011907f5a3da3e300e35ac8e47255bd2ec09c0c20a97a92390240010e5028b8c4400c1c20dad051691660818c ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x12bfca8bbc95ac33a3157b6a873221e240d13d5277d3a98d77159f6c672300ec0a55d1b405e71d62cee7cfcd75aedeedf13c5578f9ed2c9c66ce7dcb6925b2481a90163d06ff8795e30782ece3f08557fcf89d0072a9934f65502c996cbdfc200fa0e71f6bf6af8ec40fa2b2aa881347b588556c7dbd0392c5353d3880a3c2c8481979909386837817cfedb6add29a312cd0f4723241e49ce76abc8a9c63c10c15eff44974976c88f5a5cff1b118423ce9830a0e518122c7062838058802058c225ad6ce77fe5833dd3f3d7b84ff498f4e73db12f65ec35aa78c0424e0b52c8055f38073419e1461bffd2dc50c61c0167da244b3619e14409a5521400c414080 := by decide
  have h01 : checkChunk [104, 332, 965, 1263, 1440, 1521, 1876, 1912, 2011, 2108, 2126, 2204, 2273, 2374, 2586, 2764, 2822, 2987, 3005, 3102, 3884, 3988] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x44e2bce1ac8f4593ef759b7c1c3979609fcd0f3091ecd9edab2b7656d542fae87e53fe2a00668260f59aad1290056a157f8e77fc51a43a0330983dfd99dbe8c06c6aa19133f1706e6228cf01d868c2d548a88749417b39724552145bceebdb287042aa416b143ecf52fdcb758b8a509d68325ac48b67c114c129aee55663a0cc5ad1bd0856980871a41a6ba6a976fbf146c9ef1734c1c006f746bbeb0070d200417b8b2e308568f4d56de654fc5b399cb50fffd704aca2d1629e0c57c4deaf8c1258fc8f490bf9a581b0afbd9e969e9e047d0abb6bf2a5802dc80b30827eac0c5f16165e200a1a41d282afef9e41c0165d2e141f00940a604080696b9e610104 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_8_0, by rw [hx1]; exact chunk_8_1⟩
  have h23 : checkChunk [104, 332, 965, 1263, 1440, 1521, 1876, 1912, 2011, 2108, 2126, 2204, 2273, 2374, 2586, 2764, 2822, 2987, 3005, 3102, 3884, 3988] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x2762ebcccce2c9a7b048045c2122ab8c9fd9058c8bf407883ccf43d8f2b1612c620e6bf7587938f7137f6b884d5c6c37562c335d736e060aef710ec63473ad801c0d4515c6e8426c0cd272310e65835ca97c644fdab4f622ce38b6aba69972400c5001baae1eaa77c100a0f622edcb10fdd50e28e8cc73c0bfef7ab10710322401933d7d3c669e2f22e54db4c48065d22d96d3c52584e4a253eae3390910230c62e5756844e426b48408a9c1087f33b27ee9aed93c98a0f232343d934cc8ae0040e8eea7100b311c4e0dc0c662f9557244456b7011907f5a3da3e300e35ac8e47255bd2ec09c0c20a97a92390240010e5028b8c4400c1c20dad051691660818c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_8_2, by rw [hx2]; exact chunk_8_3⟩
  change checkChunk [104, 332, 965, 1263, 1440, 1521, 1876, 1912, 2011, 2108, 2126, 2204, 2273, 2374, 2586, 2764, 2822, 2987, 3005, 3102, 3884, 3988] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x44e2bce1ac8f4593ef759b7c1c3979609fcd0f3091ecd9edab2b7656d542fae87e53fe2a00668260f59aad1290056a157f8e77fc51a43a0330983dfd99dbe8c06c6aa19133f1706e6228cf01d868c2d548a88749417b39724552145bceebdb287042aa416b143ecf52fdcb758b8a509d68325ac48b67c114c129aee55663a0cc5ad1bd0856980871a41a6ba6a976fbf146c9ef1734c1c006f746bbeb0070d200417b8b2e308568f4d56de654fc5b399cb50fffd704aca2d1629e0c57c4deaf8c1258fc8f490bf9a581b0afbd9e969e9e047d0abb6bf2a5802dc80b30827eac0c5f16165e200a1a41d282afef9e41c0165d2e141f00940a604080696b9e610104 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_8_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (104, 0xb441ce0160, [0, 1, 2, 10, 3, 4, 9, 20, 77, 42, 59, 5, 32], [0, 1, 2, 54, 3, 20, 67, 9, 4, 73, 16, 28], [0, 1, 2, 10, 3, 28, 43, 32, 59, 73, 9]),
  (332, 0xaa6c760328, [0, 5, 6, 14, 64, 80, 7, 9, 10, 47, 46], [0, 5, 6, 14, 64, 80, 7, 9, 10, 47, 46], [0, 5, 6, 14, 64, 80, 7, 9, 10, 47, 46]),
  (965, 0x8798ea223c, [0, 1, 2, 31, 5, 41, 42, 71], [0, 1, 2, 31, 5, 41, 42, 71], [0, 1, 2, 31, 5, 41, 42, 71]),
  (1263, 0xf20922772, [0, 1, 3, 4, 7, 10, 11, 31, 55, 73], [0, 1, 3, 4, 7, 11, 55, 31, 73], [0, 1, 3, 4, 7, 27, 31, 55, 11, 73]),
  (1440, 0xcba226085a, [0, 7, 8, 16, 36, 78, 60], [0, 7, 8, 16, 36, 78, 60], [0, 7, 8, 16, 36, 78, 60]),
  (1521, 0xd8b04e20fa, [0, 5, 9, 63, 55, 69, 12, 29, 33, 43, 48, 79, 70], [0, 5, 9, 63, 55, 69, 12, 29, 33, 70, 48, 79, 44], [0, 5, 9, 63, 55, 69, 12, 29, 33, 70, 48, 79, 44]),
  (1876, 0x68e1be02ae, [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50]),
  (1912, 0xf544d201ee, [0, 3, 5, 9, 59, 73, 63], [0, 3, 5, 9, 59, 73, 63], [0, 3, 5, 9, 59, 73, 63]),
  (2011, 0x9dc12a3dbe, [0, 1, 4, 69, 35, 7, 9, 20, 10, 23, 44, 13], [0, 1, 4, 69, 35, 7, 9, 20, 13, 23, 44], [0, 1, 4, 69, 35, 7, 9, 20, 13, 23, 44]),
  (2108, 0x44c75a13c1, [0, 5, 6, 14, 78, 7, 9, 20, 67], [0, 5, 6, 14, 78, 7, 9, 20, 67], [0, 5, 6, 14, 78, 7, 9, 20, 67]),
  (2126, 0x65bbe60721, [0, 2, 9, 62, 73, 43, 10, 66, 36, 61, 18, 81], [0, 2, 9, 62, 73, 43, 10, 25, 83, 41, 17, 18], [0, 2, 9, 62, 73, 10, 66, 36, 18, 61, 25, 78]),
  (2204, 0xc4b4ba0391, [0, 1, 3, 9, 10, 12, 13, 44, 17, 20, 27, 34, 8], [0, 1, 3, 9, 17, 56, 27, 72, 44, 78, 10, 61], [0, 1, 3, 9, 10, 12, 20, 78, 27, 44, 61]),
  (2273, 0x4a03be2871, [0, 3, 5, 9, 63, 6, 71, 20, 28, 51, 43, 10], [0, 3, 5, 9, 63, 6, 71, 20, 28, 51, 43, 10], [0, 3, 5, 9, 63, 6, 71, 20, 84, 28, 51, 22, 25]),
  (2374, 0xe633320629, [0, 6, 7, 36, 66, 9, 20, 65, 21, 61, 32, 34], [0, 6, 7, 36, 66, 9, 20, 65, 21, 61, 32, 34], [0, 6, 7, 36, 66, 9, 20, 65, 21, 61, 32, 34]),
  (2586, 0x468b9e1d85, [0, 2, 4, 62, 43, 67, 10, 27, 61, 78], [0, 2, 4, 62, 43, 67, 10, 27, 61, 78], [0, 2, 4, 62, 43, 67, 10, 27, 61, 78]),
  (2764, 0xa34a860335, [0, 1, 3, 18, 69, 10, 19, 73, 83], [0, 1, 3, 18, 69, 33, 41, 70, 10, 17, 36, 19, 83], [0, 1, 3, 18, 69, 26, 41, 33, 10, 19, 37, 75]),
  (2822, 0x54fda2160d, [0, 1, 2, 10, 9, 14, 20, 67, 7], [0, 1, 2, 74, 9, 14, 20, 67, 7], [0, 1, 2, 10, 7, 47, 50, 79, 9, 14, 20, 67]),
  (2987, 0xbea31a355d, [0, 1, 4, 8, 18, 69, 7, 10, 47, 50, 19, 58], [0, 1, 4, 8, 18, 69, 7, 75, 19, 37, 48, 83, 10], [0, 1, 4, 39, 7, 10, 47, 50, 41, 75, 19, 83, 43]),
  (3005, 0xeabb1233dd, [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50]),
  (3102, 0x160b5a1f83, [0, 6, 10, 18, 33, 61, 41], [0, 6, 10, 18, 33, 61, 41], [0, 6, 10, 18, 33, 61, 41]),
  (3884, 0x5c246134f, [0, 1, 2, 31, 4, 9, 15, 62], [0, 1, 2, 31, 4, 9, 15, 62], [0, 1, 2, 31, 4, 9, 15, 62]),
  (3988, 0x5372ee1a9f, [0, 1, 7, 74, 9, 20, 17, 43, 25, 58, 66], [0, 1, 7, 10, 47, 50, 9, 20, 21, 16, 29, 25, 58], [0, 1, 7, 10, 47, 50, 9, 20, 43, 26, 66, 25]),
]
private theorem chunk_8_hits_killed :
    ([104, 332, 965, 1263, 1440, 1521, 1876, 1912, 2011, 2108, 2126, 2204, 2273, 2374, 2586, 2764, 2822, 2987, 3005, 3102, 3884, 3988]).all (fun idx12 =>
      chunk_8_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x8618da0000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((8 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x8618da0000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 8 = 8 from rfl, baseQ_eq_8]
  have hseq : evalSliceS ((8 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x44e2bce1ac8f4593ef759b7c1c3979609fcd0f3091ecd9edab2b7656d542fae87e53fe2a00668260f59aad1290056a157f8e77fc51a43a0330983dfd99dbe8c06c6aa19133f1706e6228cf01d868c2d548a88749417b39724552145bceebdb287042aa416b143ecf52fdcb758b8a509d68325ac48b67c114c129aee55663a0cc5ad1bd0856980871a41a6ba6a976fbf146c9ef1734c1c006f746bbeb0070d200417b8b2e308568f4d56de654fc5b399cb50fffd704aca2d1629e0c57c4deaf8c1258fc8f490bf9a581b0afbd9e969e9e047d0abb6bf2a5802dc80b30827eac0c5f16165e200a1a41d282afef9e41c0165d2e141f00940a604080696b9e610104 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 8 = 8 from rfl, baseS_eq_8]
  have hcc := checkChunk_spec [104, 332, 965, 1263, 1440, 1521, 1876, 1912, 2011, 2108, 2126, 2204, 2273, 2374, 2586, 2764, 2822, 2987, 3005, 3102, 3884, 3988] S_INNER 0 0x44e2bce1ac8f4593ef759b7c1c3979609fcd0f3091ecd9edab2b7656d542fae87e53fe2a00668260f59aad1290056a157f8e77fc51a43a0330983dfd99dbe8c06c6aa19133f1706e6228cf01d868c2d548a88749417b39724552145bceebdb287042aa416b143ecf52fdcb758b8a509d68325ac48b67c114c129aee55663a0cc5ad1bd0856980871a41a6ba6a976fbf146c9ef1734c1c006f746bbeb0070d200417b8b2e308568f4d56de654fc5b399cb50fffd704aca2d1629e0c57c4deaf8c1258fc8f490bf9a581b0afbd9e969e9e047d0abb6bf2a5802dc80b30827eac0c5f16165e200a1a41d282afef9e41c0165d2e141f00940a604080696b9e610104 chunk_8 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((8 <<< 12) ||| idx12)) (evalSliceS ((8 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([104, 332, 965, 1263, 1440, 1521, 1876, 1912, 2011, 2108, 2126, 2204, 2273, 2374, 2586, 2764, 2822, 2987, 3005, 3102, 3884, 3988] : List Nat) := by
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

private theorem baseQ_eq_9 : evalListXor B_OUTER.reverse 9 0 = 0x9108564000 := by decide
private theorem baseS_eq_9 : evalListXor S_OUTER.reverse 9 0 = 0x28000da2af66c81c33da891cad6b5afb7e4118f85c045658a550c7d16b95008067cb4caf4c6dbab556fff0bac2395c298245495c01b019ebbbfd57a63552618071007f5522e8d038f87f62320c2dc0565d7a9549b2a0240096f8b714f191f0800c4140b2ee1ea0b64392e4186e6c09956fc55606344875fb153d6a419b0ad900021a989e19768a3e00d5a4b4c07f843b28b6dd8003c8d83c215c9a375fa20d005e93860992742499f4409f94821840345e860bc841a4a486926038789c10000020581766368b80061300490023179a594e7b88a2bc1c09059202002b21150180550040006118040156ddd2001261a1967dedc4eec10c04401057910402412000 := by decide
private theorem chunk_9_0 : checkChunk [44, 201, 366, 505, 677, 756, 1638, 1852, 2322, 2944, 3065, 3269, 3336, 3394, 4040, 4048] S_INNER_10 0 0x28000da2af66c81c33da891cad6b5afb7e4118f85c045658a550c7d16b95008067cb4caf4c6dbab556fff0bac2395c298245495c01b019ebbbfd57a63552618071007f5522e8d038f87f62320c2dc0565d7a9549b2a0240096f8b714f191f0800c4140b2ee1ea0b64392e4186e6c09956fc55606344875fb153d6a419b0ad900021a989e19768a3e00d5a4b4c07f843b28b6dd8003c8d83c215c9a375fa20d005e93860992742499f4409f94821840345e860bc841a4a486926038789c10000020581766368b80061300490023179a594e7b88a2bc1c09059202002b21150180550040006118040156ddd2001261a1967dedc4eec10c04401057910402412000 = true := by decide
private theorem chunk_9_1 : checkChunk [44, 201, 366, 505, 677, 756, 1638, 1852, 2322, 2944, 3065, 3269, 3336, 3394, 4040, 4048] S_INNER_10 1 0x1ddd2ce5df11ad882087f62a0b7bd095a1492026a023f85dee8a1b65fe0761400f90f6ec11f39f208b6754fffacbeef325552f798b33337d324224ab68047e48779d2c7de2ff15c117aa92efe1b8c65d08fe6c061abd416d3d902d263bb57ee00fb1a6172bf6a54f469de65ce609d1c227980d42a13905a96fe72dc81cb929ec4b90dc73b696976935ff04b6a92d7bd829f0fa37140dd80295dcc584cad1ef0029990728a2076ea585edf9a43b7f31bac9ecaf1f2cbd26b3a67c3dee58daab8c42ea2f0f517ee9298032b4bdc51186a4444d38c05bd2b505082de70f22fae5e472a67d5de01a1c40405a6dfc1c40608e50673899e09e0c2050d2e12d1860e10c = true := by decide
private theorem chunk_9_2 : checkChunk [44, 201, 366, 505, 677, 756, 1638, 1852, 2322, 2944, 3065, 3269, 3336, 3394, 4040, 4048] S_INNER_10 2 0x4b805a8fcf0b44286ce7163c907088177e551244461c883d32b4f25f4c669b447b96d97214720022b01a36201f605a0babe70dfd237a25e26414649d98fa24c001679bd1d7f1e23a9685df02da2081dfbcae764f296feb501d9215e499e359e87053eb492b14340ed06f8f9bc70b9218fa2202ea57e3c72f6bfbbe15ca794be8595818eb73881c60862a82a6ad891a1843e9e152128dfc9885f0c2e556c2fc0c7d0d784fe6156ad9a525d001763c4a1a95605ac67990a6a5c2ca09bc1406018c72e8054e6f8b48bfdcbd267bdf7851b50e43e969c67ed3df8269e81b403165687843eb70818e12602d25efd68e60608e70eb6835819412008a07a9068a40a088 = true := by decide
private theorem chunk_9_3 : checkChunk [44, 201, 366, 505, 677, 756, 1638, 1852, 2322, 2944, 3065, 3269, 3336, 3394, 4040, 4048] S_INNER_10 3 0x7e5d7bc8bf7c21bc7fba690a36600279a15d2a9aba3b2638796e2eebd9f4fa8413cd633149ec25b76d8292652792e8d10cf76bd8a9f90f74edab1790c5ac3b0807fac8f917e627c379502fdf37b587d4e92a8f0081728e3db6fa8fd653c7d78873a30deceefc31f7d5608ddf4f6e4a4fb27f59aec292b77d1121f99c4dcabb0410d25c06dc680137b30022a4c4dbe5fb42afc6e50548fca631709d56c3b11e0c0a07f96ed66620e5d488b631cf5b3b94020afe1114892490f6d60c2ad0ccaa00105a3d27087e21904f8fdbc6397e4d480475590b21b06fdf18460f3f43de810c5fe5d62d008c0a213ba2502a8041a1965d619442a0061a60ca82d92f90616184 = true := by decide
theorem chunk_9 : checkChunk [44, 201, 366, 505, 677, 756, 1638, 1852, 2322, 2944, 3065, 3269, 3336, 3394, 4040, 4048] S_INNER 0 0x28000da2af66c81c33da891cad6b5afb7e4118f85c045658a550c7d16b95008067cb4caf4c6dbab556fff0bac2395c298245495c01b019ebbbfd57a63552618071007f5522e8d038f87f62320c2dc0565d7a9549b2a0240096f8b714f191f0800c4140b2ee1ea0b64392e4186e6c09956fc55606344875fb153d6a419b0ad900021a989e19768a3e00d5a4b4c07f843b28b6dd8003c8d83c215c9a375fa20d005e93860992742499f4409f94821840345e860bc841a4a486926038789c10000020581766368b80061300490023179a594e7b88a2bc1c09059202002b21150180550040006118040156ddd2001261a1967dedc4eec10c04401057910402412000 = true := by
  have hx0 : (0x28000da2af66c81c33da891cad6b5afb7e4118f85c045658a550c7d16b95008067cb4caf4c6dbab556fff0bac2395c298245495c01b019ebbbfd57a63552618071007f5522e8d038f87f62320c2dc0565d7a9549b2a0240096f8b714f191f0800c4140b2ee1ea0b64392e4186e6c09956fc55606344875fb153d6a419b0ad900021a989e19768a3e00d5a4b4c07f843b28b6dd8003c8d83c215c9a375fa20d005e93860992742499f4409f94821840345e860bc841a4a486926038789c10000020581766368b80061300490023179a594e7b88a2bc1c09059202002b21150180550040006118040156ddd2001261a1967dedc4eec10c04401057910402412000 ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x4b805a8fcf0b44286ce7163c907088177e551244461c883d32b4f25f4c669b447b96d97214720022b01a36201f605a0babe70dfd237a25e26414649d98fa24c001679bd1d7f1e23a9685df02da2081dfbcae764f296feb501d9215e499e359e87053eb492b14340ed06f8f9bc70b9218fa2202ea57e3c72f6bfbbe15ca794be8595818eb73881c60862a82a6ad891a1843e9e152128dfc9885f0c2e556c2fc0c7d0d784fe6156ad9a525d001763c4a1a95605ac67990a6a5c2ca09bc1406018c72e8054e6f8b48bfdcbd267bdf7851b50e43e969c67ed3df8269e81b403165687843eb70818e12602d25efd68e60608e70eb6835819412008a07a9068a40a088 := by decide
  have hx1 : (0x28000da2af66c81c33da891cad6b5afb7e4118f85c045658a550c7d16b95008067cb4caf4c6dbab556fff0bac2395c298245495c01b019ebbbfd57a63552618071007f5522e8d038f87f62320c2dc0565d7a9549b2a0240096f8b714f191f0800c4140b2ee1ea0b64392e4186e6c09956fc55606344875fb153d6a419b0ad900021a989e19768a3e00d5a4b4c07f843b28b6dd8003c8d83c215c9a375fa20d005e93860992742499f4409f94821840345e860bc841a4a486926038789c10000020581766368b80061300490023179a594e7b88a2bc1c09059202002b21150180550040006118040156ddd2001261a1967dedc4eec10c04401057910402412000 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x1ddd2ce5df11ad882087f62a0b7bd095a1492026a023f85dee8a1b65fe0761400f90f6ec11f39f208b6754fffacbeef325552f798b33337d324224ab68047e48779d2c7de2ff15c117aa92efe1b8c65d08fe6c061abd416d3d902d263bb57ee00fb1a6172bf6a54f469de65ce609d1c227980d42a13905a96fe72dc81cb929ec4b90dc73b696976935ff04b6a92d7bd829f0fa37140dd80295dcc584cad1ef0029990728a2076ea585edf9a43b7f31bac9ecaf1f2cbd26b3a67c3dee58daab8c42ea2f0f517ee9298032b4bdc51186a4444d38c05bd2b505082de70f22fae5e472a67d5de01a1c40405a6dfc1c40608e50673899e09e0c2050d2e12d1860e10c := by decide
  have hx2 : (0x4b805a8fcf0b44286ce7163c907088177e551244461c883d32b4f25f4c669b447b96d97214720022b01a36201f605a0babe70dfd237a25e26414649d98fa24c001679bd1d7f1e23a9685df02da2081dfbcae764f296feb501d9215e499e359e87053eb492b14340ed06f8f9bc70b9218fa2202ea57e3c72f6bfbbe15ca794be8595818eb73881c60862a82a6ad891a1843e9e152128dfc9885f0c2e556c2fc0c7d0d784fe6156ad9a525d001763c4a1a95605ac67990a6a5c2ca09bc1406018c72e8054e6f8b48bfdcbd267bdf7851b50e43e969c67ed3df8269e81b403165687843eb70818e12602d25efd68e60608e70eb6835819412008a07a9068a40a088 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x7e5d7bc8bf7c21bc7fba690a36600279a15d2a9aba3b2638796e2eebd9f4fa8413cd633149ec25b76d8292652792e8d10cf76bd8a9f90f74edab1790c5ac3b0807fac8f917e627c379502fdf37b587d4e92a8f0081728e3db6fa8fd653c7d78873a30deceefc31f7d5608ddf4f6e4a4fb27f59aec292b77d1121f99c4dcabb0410d25c06dc680137b30022a4c4dbe5fb42afc6e50548fca631709d56c3b11e0c0a07f96ed66620e5d488b631cf5b3b94020afe1114892490f6d60c2ad0ccaa00105a3d27087e21904f8fdbc6397e4d480475590b21b06fdf18460f3f43de810c5fe5d62d008c0a213ba2502a8041a1965d619442a0061a60ca82d92f90616184 := by decide
  have h01 : checkChunk [44, 201, 366, 505, 677, 756, 1638, 1852, 2322, 2944, 3065, 3269, 3336, 3394, 4040, 4048] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x28000da2af66c81c33da891cad6b5afb7e4118f85c045658a550c7d16b95008067cb4caf4c6dbab556fff0bac2395c298245495c01b019ebbbfd57a63552618071007f5522e8d038f87f62320c2dc0565d7a9549b2a0240096f8b714f191f0800c4140b2ee1ea0b64392e4186e6c09956fc55606344875fb153d6a419b0ad900021a989e19768a3e00d5a4b4c07f843b28b6dd8003c8d83c215c9a375fa20d005e93860992742499f4409f94821840345e860bc841a4a486926038789c10000020581766368b80061300490023179a594e7b88a2bc1c09059202002b21150180550040006118040156ddd2001261a1967dedc4eec10c04401057910402412000 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_9_0, by rw [hx1]; exact chunk_9_1⟩
  have h23 : checkChunk [44, 201, 366, 505, 677, 756, 1638, 1852, 2322, 2944, 3065, 3269, 3336, 3394, 4040, 4048] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x4b805a8fcf0b44286ce7163c907088177e551244461c883d32b4f25f4c669b447b96d97214720022b01a36201f605a0babe70dfd237a25e26414649d98fa24c001679bd1d7f1e23a9685df02da2081dfbcae764f296feb501d9215e499e359e87053eb492b14340ed06f8f9bc70b9218fa2202ea57e3c72f6bfbbe15ca794be8595818eb73881c60862a82a6ad891a1843e9e152128dfc9885f0c2e556c2fc0c7d0d784fe6156ad9a525d001763c4a1a95605ac67990a6a5c2ca09bc1406018c72e8054e6f8b48bfdcbd267bdf7851b50e43e969c67ed3df8269e81b403165687843eb70818e12602d25efd68e60608e70eb6835819412008a07a9068a40a088 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_9_2, by rw [hx2]; exact chunk_9_3⟩
  change checkChunk [44, 201, 366, 505, 677, 756, 1638, 1852, 2322, 2944, 3065, 3269, 3336, 3394, 4040, 4048] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x28000da2af66c81c33da891cad6b5afb7e4118f85c045658a550c7d16b95008067cb4caf4c6dbab556fff0bac2395c298245495c01b019ebbbfd57a63552618071007f5522e8d038f87f62320c2dc0565d7a9549b2a0240096f8b714f191f0800c4140b2ee1ea0b64392e4186e6c09956fc55606344875fb153d6a419b0ad900021a989e19768a3e00d5a4b4c07f843b28b6dd8003c8d83c215c9a375fa20d005e93860992742499f4409f94821840345e860bc841a4a486926038789c10000020581766368b80061300490023179a594e7b88a2bc1c09059202002b21150180550040006118040156ddd2001261a1967dedc4eec10c04401057910402412000 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_9_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (44, 0xcad3a4340, [0, 1, 2, 31, 3, 73, 9, 59, 63], [0, 1, 2, 31, 3, 73, 9, 59, 63], [0, 1, 2, 31, 3, 73, 9, 59, 63]),
  (201, 0xe325a7130, [0, 2, 4, 62, 23, 43, 6, 41, 58, 24, 68], [0, 2, 4, 62, 23, 43, 6, 34, 75, 41, 24, 58], [0, 2, 4, 62, 23, 43, 6, 10, 75, 58, 24, 41]),
  (366, 0xa202d65f68, [0, 1, 2, 47, 6, 18, 52, 14, 40, 29, 27, 34], [0, 1, 2, 47, 10, 76, 6, 40, 29, 19, 14, 72], [0, 1, 2, 47, 10, 76, 6, 29, 27, 40, 34]),
  (505, 0x81e10a79f8, [0, 3, 4, 8, 5, 12, 9, 23, 44, 27, 61, 73], [0, 3, 4, 8, 5, 9, 63, 23, 78, 44, 10, 27, 17], [0, 3, 4, 18, 61, 70, 5, 17, 68, 78, 27, 22]),
  (677, 0x2159a66254, [0, 5, 6, 9, 63, 30, 23, 10, 33, 61, 32, 80, 58], [0, 5, 6, 9, 63, 30, 23, 38, 61, 77, 31, 32, 47], [0, 5, 6, 9, 63, 30, 47, 69, 77, 44, 80, 32, 13]),
  (756, 0x324bce4af4, [0, 1, 9, 21, 63, 73, 10, 69, 14, 67, 42, 16, 18], [0, 1, 9, 21, 63, 29, 80, 10, 14, 42, 67, 69], [0, 1, 9, 21, 63, 73, 10, 69, 42, 67, 74, 80]),
  (1638, 0x35c4824666, [0, 1, 9, 10, 23, 25, 66, 43, 58], [0, 1, 9, 10, 23, 25, 66, 43, 58], [0, 1, 9, 10, 23, 25, 66, 43, 58]),
  (1852, 0x4da82643ce, [0, 3, 4, 46, 26, 5, 23, 12, 29, 63, 80], [0, 3, 4, 46, 26, 5, 23, 12, 29, 63, 80], [0, 3, 4, 46, 26, 5, 23, 12, 29, 63, 80]),
  (2322, 0x8bef6a5489, [0, 1, 4, 18, 30, 33, 61, 69, 10, 58, 57, 81, 13, 17], [0, 1, 4, 18, 30, 10, 45, 59, 64, 81, 13, 47], [0, 1, 4, 18, 30, 52, 61, 33, 10, 64, 13, 47, 27]),
  (2944, 0x982ea6401d, [0, 4, 7, 10, 18, 30, 37, 53, 58, 81, 16, 40], [0, 4, 7, 10, 27, 30, 18, 40, 28, 81, 16, 12, 43], [0, 4, 7, 10, 12, 11, 27, 45, 34, 58, 40, 16, 28, 30]),
  (3065, 0x5257e671fd, [0, 1, 2, 10, 4, 5, 41, 39, 24, 75, 9, 18], [0, 1, 2, 72, 47, 31, 4, 83, 41, 18, 7, 24, 21, 39], [0, 1, 2, 10, 4, 5, 24, 20, 7, 11, 41, 75]),
  (3269, 0x8ef7967233, [0, 1, 2, 31, 4, 5, 71, 63, 45, 21, 78], [0, 1, 2, 31, 4, 5, 71, 17, 68, 78, 45, 61], [0, 1, 2, 31, 4, 51, 24, 15, 78, 8, 45, 63, 9]),
  (3336, 0xd578ee510b, [0, 1, 4, 69, 35, 7, 9, 67, 44, 63, 59, 43], [0, 1, 4, 69, 35, 7, 9, 67, 44, 63, 59, 43], [0, 1, 4, 69, 35, 7, 9, 67, 44, 63, 59, 43]),
  (3394, 0xf85fd64c2b, [0, 9, 10, 19, 73, 40, 58, 13, 44, 71, 28, 38], [0, 9, 10, 19, 73, 59, 81, 40, 13, 44, 71, 46, 43, 18], [0, 9, 10, 19, 73, 59, 13, 44, 71, 28, 51, 43]),
  (4040, 0x3d5d52413f, [0, 3, 7, 32, 9, 10, 74, 18, 13, 21, 28, 56, 36, 44], [0, 3, 7, 34, 13, 45, 32, 51, 9, 21, 36, 56, 80], [0, 3, 7, 32, 9, 10, 74, 24, 28, 51, 80, 13, 56, 14]),
  (4048, 0xeb9e1a58bf, [0, 1, 7, 10, 47, 76, 46], [0, 1, 7, 10, 47, 76, 46], [0, 1, 7, 10, 47, 76, 46]),
]
private theorem chunk_9_hits_killed :
    ([44, 201, 366, 505, 677, 756, 1638, 1852, 2322, 2944, 3065, 3269, 3336, 3394, 4040, 4048]).all (fun idx12 =>
      chunk_9_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x9108564000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((9 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x9108564000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 9 = 9 from rfl, baseQ_eq_9]
  have hseq : evalSliceS ((9 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x28000da2af66c81c33da891cad6b5afb7e4118f85c045658a550c7d16b95008067cb4caf4c6dbab556fff0bac2395c298245495c01b019ebbbfd57a63552618071007f5522e8d038f87f62320c2dc0565d7a9549b2a0240096f8b714f191f0800c4140b2ee1ea0b64392e4186e6c09956fc55606344875fb153d6a419b0ad900021a989e19768a3e00d5a4b4c07f843b28b6dd8003c8d83c215c9a375fa20d005e93860992742499f4409f94821840345e860bc841a4a486926038789c10000020581766368b80061300490023179a594e7b88a2bc1c09059202002b21150180550040006118040156ddd2001261a1967dedc4eec10c04401057910402412000 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 9 = 9 from rfl, baseS_eq_9]
  have hcc := checkChunk_spec [44, 201, 366, 505, 677, 756, 1638, 1852, 2322, 2944, 3065, 3269, 3336, 3394, 4040, 4048] S_INNER 0 0x28000da2af66c81c33da891cad6b5afb7e4118f85c045658a550c7d16b95008067cb4caf4c6dbab556fff0bac2395c298245495c01b019ebbbfd57a63552618071007f5522e8d038f87f62320c2dc0565d7a9549b2a0240096f8b714f191f0800c4140b2ee1ea0b64392e4186e6c09956fc55606344875fb153d6a419b0ad900021a989e19768a3e00d5a4b4c07f843b28b6dd8003c8d83c215c9a375fa20d005e93860992742499f4409f94821840345e860bc841a4a486926038789c10000020581766368b80061300490023179a594e7b88a2bc1c09059202002b21150180550040006118040156ddd2001261a1967dedc4eec10c04401057910402412000 chunk_9 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((9 <<< 12) ||| idx12)) (evalSliceS ((9 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([44, 201, 366, 505, 677, 756, 1638, 1852, 2322, 2944, 3065, 3269, 3336, 3394, 4040, 4048] : List Nat) := by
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

private theorem baseQ_eq_10 : evalListXor B_OUTER.reverse 10 0 = 0x5e652e8000 := by decide
private theorem baseS_eq_10 : evalListXor S_OUTER.reverse 10 0 = 0x6bf3d62d5d7a5137811d50633f8273f8631027bc2cd3f7c5b357990f67775b4c18bdc5d65c9f3af650b7fbca7f09024ed8ab9481d11eb57f91dfa8c9b6b1e6c87847ae829108fb94ef67097a3385e4aa0d58e64e6acbdd181fbe89e8bcefa5c87016a5777b701a10a1876fea086b92cbdfe056f54726b62de3e9930d5a6b95c4410ad6ed49e68a569c4fc9366da53e10ef89bfb23639b6f005f6f8e74fc2fe003514f210b2f4209110edd9eef54f2369d62650ce3c22ce34e66281f216160980528006086ffdb525940d2239fcefc3b6605b817ac7ffe2724e7def1d682525682dc7ab70a1141c416d2f9f6c1c0141180d27acea21961820cba7e4ad0a01a088 := by decide
private theorem chunk_10_0 : checkChunk [120, 487, 544, 699, 746, 754, 834, 865, 1080, 1106, 1757, 2308, 2590, 2610, 2702, 2799, 2966, 3114, 3164, 3206, 3291, 3342, 3744, 3868, 4054] S_INNER_10 0 0x6bf3d62d5d7a5137811d50633f8273f8631027bc2cd3f7c5b357990f67775b4c18bdc5d65c9f3af650b7fbca7f09024ed8ab9481d11eb57f91dfa8c9b6b1e6c87847ae829108fb94ef67097a3385e4aa0d58e64e6acbdd181fbe89e8bcefa5c87016a5777b701a10a1876fea086b92cbdfe056f54726b62de3e9930d5a6b95c4410ad6ed49e68a569c4fc9366da53e10ef89bfb23639b6f005f6f8e74fc2fe003514f210b2f4209110edd9eef54f2369d62650ce3c22ce34e66281f216160980528006086ffdb525940d2239fcefc3b6605b817ac7ffe2724e7def1d682525682dc7ab70a1141c416d2f9f6c1c0141180d27acea21961820cba7e4ad0a01a088 = true := by decide
private theorem chunk_10_1 : checkChunk [120, 487, 544, 699, 746, 754, 834, 865, 1080, 1106, 1757, 2308, 2590, 2610, 2702, 2799, 2966, 3114, 3164, 3206, 3291, 3342, 3744, 3868, 4054] S_INNER_10 1 0x5e2ef76a2d0d34a392402f559992f996bc181f62d0f459c0f88d45bbf2e53a8c70e67f9501011f638d2f5f8f47fbb0947fbbf2a45b9d9fe91860dbc4ebe7f9007edafdaa511f3e6d00b2f9a7de10e2a158dc1f01c2d6b875b4d613da76cb2ba873e643d2be981fe9a4886dae800e4a9c97bd0db1d257c67f9933d484ddd8652808809200e6069701a965693404f7c1f3eecf980521fcb6ceb176a754dab11c00421e733182876aad6140bfde4c2852e7414cf419513b4c01d27e8464d2dca20c30323e610808dc0a073fdf841ae9df4b6a6d311820315e72d45208396bcac10c0a61962d201604007ba820901220800020ad509d000410408b22948410206184 = true := by decide
private theorem chunk_10_2 : checkChunk [120, 487, 544, 699, 746, 754, 834, 865, 1080, 1106, 1757, 2308, 2590, 2610, 2702, 2799, 2966, 3114, 3164, 3206, 3291, 3342, 3744, 3868, 4054] S_INNER_10 2 0x87381003d17dd03de20cf430299a11463042d0036cb29a024b3ac814084c08804e0500b04808061b6523d50a250046cf109d020f3d489764e369bf21b19a38808204a066411c996819db44ae588a523ec8c0548f104124894d42b18d49d0ca00c040e8cbe7a8ea8327a0469a10c09464a070219248d04f99d2f47590b18072c1a48569823181c081ab0ef240053a03384d68360277c9254a15aa03546a20f0c168a0c56c6956ed14188967b016b29471dc001c00416cc17b6c8b0369e00080c0030142036fd7d9c5bb04d420080085a2063e0b1bd9d38a85e16072d090141800084000041820a2016d7a2ba8000800000210031610e0e6051f7dcaf82002000 = true := by decide
private theorem chunk_10_3 : checkChunk [120, 487, 544, 699, 746, 754, 834, 865, 1080, 1106, 1757, 2308, 2590, 2610, 2702, 2799, 2966, 3114, 3164, 3206, 3291, 3342, 3744, 3868, 4054] S_INNER_10 3 0x3daea0474d60b897cd7db075a4892b7abc0c15decaec87a56f697035d516a1486cbbea48591ea5f46bca99159aa2b6b65619b6057957a3e0c789e8ff464fbc400ebd192ea4060c6f6e484497081da328b908fc07591977253fbcb12a1eb982c00ff4e8297b928b513775062d2969d111025a595db1fc74abe7f500d08cabf7c053c212758cf8015f2f9a4f2669015fd08590a4d730b9926a15daff86d3d1ed0c61808d77f6e624ed3025f04bb80c58c98aaaa517690f4e2282d4b5a05acaa38062822c49510814b3c882b0ffe68614a72a5550d35a5384a8c439e0090aeea5e427223d5dc080126100501d468e2141182dabfc46409c06001172ac869821e10c = true := by decide
theorem chunk_10 : checkChunk [120, 487, 544, 699, 746, 754, 834, 865, 1080, 1106, 1757, 2308, 2590, 2610, 2702, 2799, 2966, 3114, 3164, 3206, 3291, 3342, 3744, 3868, 4054] S_INNER 0 0x6bf3d62d5d7a5137811d50633f8273f8631027bc2cd3f7c5b357990f67775b4c18bdc5d65c9f3af650b7fbca7f09024ed8ab9481d11eb57f91dfa8c9b6b1e6c87847ae829108fb94ef67097a3385e4aa0d58e64e6acbdd181fbe89e8bcefa5c87016a5777b701a10a1876fea086b92cbdfe056f54726b62de3e9930d5a6b95c4410ad6ed49e68a569c4fc9366da53e10ef89bfb23639b6f005f6f8e74fc2fe003514f210b2f4209110edd9eef54f2369d62650ce3c22ce34e66281f216160980528006086ffdb525940d2239fcefc3b6605b817ac7ffe2724e7def1d682525682dc7ab70a1141c416d2f9f6c1c0141180d27acea21961820cba7e4ad0a01a088 = true := by
  have hx0 : (0x6bf3d62d5d7a5137811d50633f8273f8631027bc2cd3f7c5b357990f67775b4c18bdc5d65c9f3af650b7fbca7f09024ed8ab9481d11eb57f91dfa8c9b6b1e6c87847ae829108fb94ef67097a3385e4aa0d58e64e6acbdd181fbe89e8bcefa5c87016a5777b701a10a1876fea086b92cbdfe056f54726b62de3e9930d5a6b95c4410ad6ed49e68a569c4fc9366da53e10ef89bfb23639b6f005f6f8e74fc2fe003514f210b2f4209110edd9eef54f2369d62650ce3c22ce34e66281f216160980528006086ffdb525940d2239fcefc3b6605b817ac7ffe2724e7def1d682525682dc7ab70a1141c416d2f9f6c1c0141180d27acea21961820cba7e4ad0a01a088 ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x87381003d17dd03de20cf430299a11463042d0036cb29a024b3ac814084c08804e0500b04808061b6523d50a250046cf109d020f3d489764e369bf21b19a38808204a066411c996819db44ae588a523ec8c0548f104124894d42b18d49d0ca00c040e8cbe7a8ea8327a0469a10c09464a070219248d04f99d2f47590b18072c1a48569823181c081ab0ef240053a03384d68360277c9254a15aa03546a20f0c168a0c56c6956ed14188967b016b29471dc001c00416cc17b6c8b0369e00080c0030142036fd7d9c5bb04d420080085a2063e0b1bd9d38a85e16072d090141800084000041820a2016d7a2ba8000800000210031610e0e6051f7dcaf82002000 := by decide
  have hx1 : (0x6bf3d62d5d7a5137811d50633f8273f8631027bc2cd3f7c5b357990f67775b4c18bdc5d65c9f3af650b7fbca7f09024ed8ab9481d11eb57f91dfa8c9b6b1e6c87847ae829108fb94ef67097a3385e4aa0d58e64e6acbdd181fbe89e8bcefa5c87016a5777b701a10a1876fea086b92cbdfe056f54726b62de3e9930d5a6b95c4410ad6ed49e68a569c4fc9366da53e10ef89bfb23639b6f005f6f8e74fc2fe003514f210b2f4209110edd9eef54f2369d62650ce3c22ce34e66281f216160980528006086ffdb525940d2239fcefc3b6605b817ac7ffe2724e7def1d682525682dc7ab70a1141c416d2f9f6c1c0141180d27acea21961820cba7e4ad0a01a088 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x5e2ef76a2d0d34a392402f559992f996bc181f62d0f459c0f88d45bbf2e53a8c70e67f9501011f638d2f5f8f47fbb0947fbbf2a45b9d9fe91860dbc4ebe7f9007edafdaa511f3e6d00b2f9a7de10e2a158dc1f01c2d6b875b4d613da76cb2ba873e643d2be981fe9a4886dae800e4a9c97bd0db1d257c67f9933d484ddd8652808809200e6069701a965693404f7c1f3eecf980521fcb6ceb176a754dab11c00421e733182876aad6140bfde4c2852e7414cf419513b4c01d27e8464d2dca20c30323e610808dc0a073fdf841ae9df4b6a6d311820315e72d45208396bcac10c0a61962d201604007ba820901220800020ad509d000410408b22948410206184 := by decide
  have hx2 : (0x87381003d17dd03de20cf430299a11463042d0036cb29a024b3ac814084c08804e0500b04808061b6523d50a250046cf109d020f3d489764e369bf21b19a38808204a066411c996819db44ae588a523ec8c0548f104124894d42b18d49d0ca00c040e8cbe7a8ea8327a0469a10c09464a070219248d04f99d2f47590b18072c1a48569823181c081ab0ef240053a03384d68360277c9254a15aa03546a20f0c168a0c56c6956ed14188967b016b29471dc001c00416cc17b6c8b0369e00080c0030142036fd7d9c5bb04d420080085a2063e0b1bd9d38a85e16072d090141800084000041820a2016d7a2ba8000800000210031610e0e6051f7dcaf82002000 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x3daea0474d60b897cd7db075a4892b7abc0c15decaec87a56f697035d516a1486cbbea48591ea5f46bca99159aa2b6b65619b6057957a3e0c789e8ff464fbc400ebd192ea4060c6f6e484497081da328b908fc07591977253fbcb12a1eb982c00ff4e8297b928b513775062d2969d111025a595db1fc74abe7f500d08cabf7c053c212758cf8015f2f9a4f2669015fd08590a4d730b9926a15daff86d3d1ed0c61808d77f6e624ed3025f04bb80c58c98aaaa517690f4e2282d4b5a05acaa38062822c49510814b3c882b0ffe68614a72a5550d35a5384a8c439e0090aeea5e427223d5dc080126100501d468e2141182dabfc46409c06001172ac869821e10c := by decide
  have h01 : checkChunk [120, 487, 544, 699, 746, 754, 834, 865, 1080, 1106, 1757, 2308, 2590, 2610, 2702, 2799, 2966, 3114, 3164, 3206, 3291, 3342, 3744, 3868, 4054] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x6bf3d62d5d7a5137811d50633f8273f8631027bc2cd3f7c5b357990f67775b4c18bdc5d65c9f3af650b7fbca7f09024ed8ab9481d11eb57f91dfa8c9b6b1e6c87847ae829108fb94ef67097a3385e4aa0d58e64e6acbdd181fbe89e8bcefa5c87016a5777b701a10a1876fea086b92cbdfe056f54726b62de3e9930d5a6b95c4410ad6ed49e68a569c4fc9366da53e10ef89bfb23639b6f005f6f8e74fc2fe003514f210b2f4209110edd9eef54f2369d62650ce3c22ce34e66281f216160980528006086ffdb525940d2239fcefc3b6605b817ac7ffe2724e7def1d682525682dc7ab70a1141c416d2f9f6c1c0141180d27acea21961820cba7e4ad0a01a088 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_10_0, by rw [hx1]; exact chunk_10_1⟩
  have h23 : checkChunk [120, 487, 544, 699, 746, 754, 834, 865, 1080, 1106, 1757, 2308, 2590, 2610, 2702, 2799, 2966, 3114, 3164, 3206, 3291, 3342, 3744, 3868, 4054] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x87381003d17dd03de20cf430299a11463042d0036cb29a024b3ac814084c08804e0500b04808061b6523d50a250046cf109d020f3d489764e369bf21b19a38808204a066411c996819db44ae588a523ec8c0548f104124894d42b18d49d0ca00c040e8cbe7a8ea8327a0469a10c09464a070219248d04f99d2f47590b18072c1a48569823181c081ab0ef240053a03384d68360277c9254a15aa03546a20f0c168a0c56c6956ed14188967b016b29471dc001c00416cc17b6c8b0369e00080c0030142036fd7d9c5bb04d420080085a2063e0b1bd9d38a85e16072d090141800084000041820a2016d7a2ba8000800000210031610e0e6051f7dcaf82002000 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_10_2, by rw [hx2]; exact chunk_10_3⟩
  change checkChunk [120, 487, 544, 699, 746, 754, 834, 865, 1080, 1106, 1757, 2308, 2590, 2610, 2702, 2799, 2966, 3114, 3164, 3206, 3291, 3342, 3744, 3868, 4054] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x6bf3d62d5d7a5137811d50633f8273f8631027bc2cd3f7c5b357990f67775b4c18bdc5d65c9f3af650b7fbca7f09024ed8ab9481d11eb57f91dfa8c9b6b1e6c87847ae829108fb94ef67097a3385e4aa0d58e64e6acbdd181fbe89e8bcefa5c87016a5777b701a10a1876fea086b92cbdfe056f54726b62de3e9930d5a6b95c4410ad6ed49e68a569c4fc9366da53e10ef89bfb23639b6f005f6f8e74fc2fe003514f210b2f4209110edd9eef54f2369d62650ce3c22ce34e66281f216160980528006086ffdb525940d2239fcefc3b6605b817ac7ffe2724e7def1d682525682dc7ab70a1141c416d2f9f6c1c0141180d27acea21961820cba7e4ad0a01a088 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_10_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (120, 0xb90c9691e0, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
  (487, 0x19679eb678, [0, 1, 5, 25, 58, 6, 61, 18, 64, 63, 20, 53], [0, 1, 5, 25, 58, 6, 61, 18, 64, 63, 20, 53], [0, 1, 5, 25, 58, 6, 61, 18, 64, 63, 20, 53]),
  (544, 0xdd014e9844, [0, 6, 7, 8, 9, 59, 76, 51, 17, 34, 68], [0, 6, 7, 8, 9, 59, 76, 68, 11, 51, 17, 34], [0, 6, 7, 66, 36, 52, 60, 8, 9, 11, 68, 17, 51]),
  (699, 0xb9df32add4, [0, 4, 5, 80, 58, 9, 62, 63, 52, 61, 44, 13], [0, 4, 5, 80, 58, 9, 62, 63, 52, 61, 44, 13], [0, 4, 5, 80, 58, 9, 62, 63, 52, 61, 44, 13]),
  (746, 0xaacd5a8574, [0, 3, 4, 8, 18, 46, 9, 15, 36, 58, 10, 42, 26, 54], [0, 3, 4, 8, 18, 46, 9, 15, 36, 80, 42, 58], [0, 3, 4, 61, 9, 15, 74, 80, 42, 54, 58, 36]),
  (754, 0x7c0e129cf4, [0, 1, 2, 10, 9, 62, 23, 35, 65, 16, 17, 19], [0, 1, 2, 10, 9, 62, 33, 16, 46, 65, 17], [0, 1, 2, 72, 9, 62, 17, 65, 16, 46]),
  (834, 0xa9366e942c, [0, 3, 4, 5, 9, 59, 73, 63], [0, 3, 4, 5, 9, 59, 73, 63], [0, 3, 4, 5, 9, 59, 73, 63]),
  (865, 0x9b58baa86c, [0, 4, 7, 9, 20, 35, 13, 23, 44], [0, 4, 7, 9, 20, 35, 13, 23, 44], [0, 4, 7, 9, 20, 35, 13, 23, 44]),
  (1080, 0x1f8c8699c2, [0, 4, 8, 18, 33, 9, 15, 22, 59, 76, 71], [0, 4, 8, 18, 33, 9, 15, 22, 59, 76, 71], [0, 4, 8, 18, 33, 9, 15, 22, 59, 76, 71]),
  (1106, 0xe8337294a2, [0, 2, 3, 5, 9, 59, 73, 63], [0, 2, 3, 5, 9, 59, 73, 63], [0, 2, 3, 5, 9, 59, 73, 63]),
  (1757, 0x44ef4aa3b6, [0, 4, 7, 10, 27, 30, 18, 40, 28, 81, 16, 12, 43], [0, 4, 7, 10, 12, 11, 27, 45, 34, 58, 40, 16, 28, 30], [0, 4, 7, 10, 18, 30, 37, 53, 58, 81, 16, 40]),
  (2308, 0x109a1a9209, [0, 4, 6, 34, 51, 68, 17], [0, 4, 6, 34, 51, 68, 17], [0, 4, 6, 34, 51, 68, 17]),
  (2590, 0xda382e8785, [0, 3, 5, 9, 59, 73, 63], [0, 3, 5, 9, 59, 73, 63], [0, 3, 5, 9, 59, 73, 63]),
  (2610, 0x479d4284c5, [0, 1, 5, 25, 7, 10, 8, 17, 34, 84, 24, 77, 9], [0, 1, 5, 25, 7, 9, 63, 77, 24, 70, 79, 84], [0, 1, 5, 32, 7, 17, 34, 31, 25, 84, 43, 79, 8]),
  (2702, 0x55e3ae9715, [0, 1, 4, 8, 18, 69, 7, 75, 19, 37, 48, 83, 10], [0, 1, 4, 39, 7, 10, 47, 50, 41, 75, 19, 83, 43], [0, 1, 4, 8, 18, 69, 7, 10, 47, 50, 19, 58]),
  (2799, 0x4959a6bf75, [0, 2, 5, 41, 18, 24, 75, 7, 58], [0, 2, 5, 41, 18, 24, 75, 7, 58], [0, 2, 5, 41, 18, 24, 75, 7, 58]),
  (2966, 0x35bd6869d, [0, 2, 3, 68, 51, 4, 9, 15, 62], [0, 2, 3, 68, 51, 4, 9, 15, 62], [0, 2, 3, 68, 51, 4, 9, 15, 62]),
  (3114, 0x85108a8543, [0, 2, 5, 12, 8, 15, 52, 76, 46, 48, 50, 44, 58], [0, 2, 5, 12, 8, 23, 31, 38, 79, 44, 71, 58, 9], [0, 2, 5, 65, 8, 17, 34, 48, 31, 79, 28, 38, 58]),
  (3164, 0xe0a2728ba3, [0, 4, 6, 58, 7, 36, 66, 37, 82], [0, 4, 6, 68, 17, 26, 7, 36, 81, 82, 37], [0, 4, 6, 58, 7, 36, 66, 37, 82]),
  (3206, 0x425eca8613, [0, 3, 7, 34, 13, 17, 9, 14, 20, 67], [0, 3, 7, 34, 13, 17, 9, 14, 20, 67], [0, 3, 7, 34, 13, 17, 9, 14, 20, 67]),
  (3291, 0x167102bdb3, [0, 3, 5, 9, 63, 7, 14, 68, 64, 78], [0, 3, 5, 9, 63, 7, 14, 68, 64, 78], [0, 3, 5, 9, 63, 7, 14, 68, 64, 78]),
  (3342, 0x9b3d32870b, [0, 1, 3, 52, 69, 5, 84, 25, 9, 78, 10, 57], [0, 1, 3, 52, 69, 5, 84, 25, 9, 78, 10, 57], [0, 1, 3, 52, 69, 5, 84, 25, 9, 78, 10, 57]),
  (3744, 0x40120e8857, [0, 1, 2, 47, 79, 4, 62, 43, 58, 48, 70, 19], [0, 1, 2, 47, 79, 10, 4, 44, 48, 58, 70], [0, 1, 2, 47, 79, 10, 4, 62, 58, 68, 44, 48]),
  (3868, 0xd217d2938f, [0, 8, 9, 73, 10, 83, 16, 79, 51, 23, 17, 34], [0, 8, 9, 73, 10, 83, 16, 17, 34, 51, 68], [0, 8, 9, 73, 10, 83, 79, 34, 51, 17, 68]),
  (4054, 0xa5dbc68ebf, [0, 1, 4, 8, 18, 69, 9, 15, 16, 58, 21, 54, 13], [0, 1, 4, 61, 9, 15, 66, 32, 58, 80, 54], [0, 1, 4, 8, 18, 69, 9, 15, 10, 29, 80, 54, 24]),
]
private theorem chunk_10_hits_killed :
    ([120, 487, 544, 699, 746, 754, 834, 865, 1080, 1106, 1757, 2308, 2590, 2610, 2702, 2799, 2966, 3114, 3164, 3206, 3291, 3342, 3744, 3868, 4054]).all (fun idx12 =>
      chunk_10_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x5e652e8000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((10 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x5e652e8000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 10 = 10 from rfl, baseQ_eq_10]
  have hseq : evalSliceS ((10 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x6bf3d62d5d7a5137811d50633f8273f8631027bc2cd3f7c5b357990f67775b4c18bdc5d65c9f3af650b7fbca7f09024ed8ab9481d11eb57f91dfa8c9b6b1e6c87847ae829108fb94ef67097a3385e4aa0d58e64e6acbdd181fbe89e8bcefa5c87016a5777b701a10a1876fea086b92cbdfe056f54726b62de3e9930d5a6b95c4410ad6ed49e68a569c4fc9366da53e10ef89bfb23639b6f005f6f8e74fc2fe003514f210b2f4209110edd9eef54f2369d62650ce3c22ce34e66281f216160980528006086ffdb525940d2239fcefc3b6605b817ac7ffe2724e7def1d682525682dc7ab70a1141c416d2f9f6c1c0141180d27acea21961820cba7e4ad0a01a088 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 10 = 10 from rfl, baseS_eq_10]
  have hcc := checkChunk_spec [120, 487, 544, 699, 746, 754, 834, 865, 1080, 1106, 1757, 2308, 2590, 2610, 2702, 2799, 2966, 3114, 3164, 3206, 3291, 3342, 3744, 3868, 4054] S_INNER 0 0x6bf3d62d5d7a5137811d50633f8273f8631027bc2cd3f7c5b357990f67775b4c18bdc5d65c9f3af650b7fbca7f09024ed8ab9481d11eb57f91dfa8c9b6b1e6c87847ae829108fb94ef67097a3385e4aa0d58e64e6acbdd181fbe89e8bcefa5c87016a5777b701a10a1876fea086b92cbdfe056f54726b62de3e9930d5a6b95c4410ad6ed49e68a569c4fc9366da53e10ef89bfb23639b6f005f6f8e74fc2fe003514f210b2f4209110edd9eef54f2369d62650ce3c22ce34e66281f216160980528006086ffdb525940d2239fcefc3b6605b817ac7ffe2724e7def1d682525682dc7ab70a1141c416d2f9f6c1c0141180d27acea21961820cba7e4ad0a01a088 chunk_10 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((10 <<< 12) ||| idx12)) (evalSliceS ((10 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([120, 487, 544, 699, 746, 754, 834, 865, 1080, 1106, 1757, 2308, 2590, 2610, 2702, 2799, 2966, 3114, 3164, 3206, 3291, 3342, 3744, 3868, 4054] : List Nat) := by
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

private theorem baseQ_eq_11 : evalListXor B_OUTER.reverse 11 0 = 0x4975a2c000 := by decide
private theorem baseS_eq_11 : evalListXor S_OUTER.reverse 11 0 = 0x711676e5e93dcb85db242038ed05063829c3074e13b7870bd2c2888d9a0a1240125775310940223f3d2a6622d3534722560aa21810a96971abac2921a386f88652d704680115bc27530a449e7c0e629188af44e9910c06acc142aa783958e600c154f84fe7a8469b0e84087ed8dcbc3d8175a37f80902c237fd57a99702ec0819c1f37b060808193880062404ac41da81f68d250130aecad3ecd93b101021002afcff3710056cfc31c0a02e8b0c5ac13dafa4d1792ac863169cb5dd4ed8a60c6080ede1107dcc8606bdc484416ec7712a5d036310114ef7f1b7e406cb4e88e427d1fd2ee0060201e970e283902120982de47c1be00e16009b701cc29621818c := by decide
private theorem chunk_11_0 : checkChunk [300, 694, 723, 1139, 1470, 1505, 1519, 2128, 2178, 2392, 2482, 2551, 2568, 2576, 2650, 2731, 3026, 3266, 3282, 3402, 3648] S_INNER_10 0 0x711676e5e93dcb85db242038ed05063829c3074e13b7870bd2c2888d9a0a1240125775310940223f3d2a6622d3534722560aa21810a96971abac2921a386f88652d704680115bc27530a449e7c0e629188af44e9910c06acc142aa783958e600c154f84fe7a8469b0e84087ed8dcbc3d8175a37f80902c237fd57a99702ec0819c1f37b060808193880062404ac41da81f68d250130aecad3ecd93b101021002afcff3710056cfc31c0a02e8b0c5ac13dafa4d1792ac863169cb5dd4ed8a60c6080ede1107dcc8606bdc484416ec7712a5d036310114ef7f1b7e406cb4e88e427d1fd2ee0060201e970e283902120982de47c1be00e16009b701cc29621818c = true := by decide
private theorem chunk_11_1 : checkChunk [300, 694, 723, 1139, 1470, 1505, 1519, 2128, 2178, 2392, 2482, 2551, 2568, 2576, 2650, 2731, 3026, 3266, 3282, 3402, 3648] S_INNER_10 1 0x32cc46292ee4b92c4eef3d3528c0da0d5d9408aa1d1cd675f6f6f43c4c32c0e4697ecd104d0a27b62e4a022715c786a88270cc040b89bc019305b19f476e704063b0236e40069e3b9ae554940a55e0224d0e0d01310da507677cb09549b100000fe5a9213b928190b5e742c365e81394904a01736d7872904d27102010b11ce4504bb796a9e8154e0daaa6266dfebe3980b0aa9216f5aef4676c86888563c3005df67e16207626c0406dc61e326b2b4faac5000614334a562280b04b8a120d800232d5887788a5a9958f3939a768db8c206bb301f7dff2f76b980322c8a16c800077c07361041a40fff75d7f9e00e180006e806cc19c1e60dbf56ceb8c004080 = true := by decide
private theorem chunk_11_2 : checkChunk [300, 694, 723, 1139, 1470, 1505, 1519, 2128, 2178, 2392, 2482, 2551, 2568, 2576, 2650, 2731, 3026, 3266, 3282, 3402, 3648] S_INNER_10 2 0x649130433efe508c028fdd23b3cb828f82883ac8fb23a6152ac81d06fe533ae01d78e28e488bb8b4153760f8f06c32500cc2ee80a3c0aa9ec553f1a9b7902ac8154a94c2750869c01bca197931cda7a0f95e174802df0f3a477e8857ebe727087007e47f3b7010d123152b0444ea504e4df00edb9ba2b016493b83fdc6717ee04283730e6cf69e47be7f2036695adff9eaa9b1f710758a6e774081e91970d00c09620171646422bc60a5efbb7f2850eff649f5df411eca4046368419c6cea7803230ffc9497d043fc900abffbd010c9d6a6562a86a73942de1dc0c36aa6aec0c0a92565e009014609288df550c20e18020e2d0c0a0960040012024c01e200104 = true := by decide
private theorem chunk_11_3 : checkChunk [300, 694, 723, 1139, 1470, 1505, 1519, 2128, 2178, 2392, 2482, 2551, 2568, 2576, 2650, 2731, 3026, 3266, 3282, 3402, 3648] S_INNER_10 3 0x514c11044e89351811d2a21515db08e15d800216070408106112c1b26bc15b20752358cd15159d21c8afc4bdc89e808aabd288a5294380084cec82a4eac6350013d7c7eab51fac39f41fe9a4dc58a1abacdaee07aac26a57ec16126521c3a96873f702dafe981528261a2940cc8f881905ad559f0ed3c04433e1c47441c28e0c0b0937e3c31683108b5580340008201aebef964007b08a50c3c0de5a8c03320c7e688050541768801108898bc64f2161612351082c074875722a818f02040c0c5082c7a02e886d105a3256425b0710606053d2ca8dbd282d7bf3eb12a98508682d346b0381920c21840f60a9020120980d682cb78104082041a554e90401c008 = true := by decide
theorem chunk_11 : checkChunk [300, 694, 723, 1139, 1470, 1505, 1519, 2128, 2178, 2392, 2482, 2551, 2568, 2576, 2650, 2731, 3026, 3266, 3282, 3402, 3648] S_INNER 0 0x711676e5e93dcb85db242038ed05063829c3074e13b7870bd2c2888d9a0a1240125775310940223f3d2a6622d3534722560aa21810a96971abac2921a386f88652d704680115bc27530a449e7c0e629188af44e9910c06acc142aa783958e600c154f84fe7a8469b0e84087ed8dcbc3d8175a37f80902c237fd57a99702ec0819c1f37b060808193880062404ac41da81f68d250130aecad3ecd93b101021002afcff3710056cfc31c0a02e8b0c5ac13dafa4d1792ac863169cb5dd4ed8a60c6080ede1107dcc8606bdc484416ec7712a5d036310114ef7f1b7e406cb4e88e427d1fd2ee0060201e970e283902120982de47c1be00e16009b701cc29621818c = true := by
  have hx0 : (0x711676e5e93dcb85db242038ed05063829c3074e13b7870bd2c2888d9a0a1240125775310940223f3d2a6622d3534722560aa21810a96971abac2921a386f88652d704680115bc27530a449e7c0e629188af44e9910c06acc142aa783958e600c154f84fe7a8469b0e84087ed8dcbc3d8175a37f80902c237fd57a99702ec0819c1f37b060808193880062404ac41da81f68d250130aecad3ecd93b101021002afcff3710056cfc31c0a02e8b0c5ac13dafa4d1792ac863169cb5dd4ed8a60c6080ede1107dcc8606bdc484416ec7712a5d036310114ef7f1b7e406cb4e88e427d1fd2ee0060201e970e283902120982de47c1be00e16009b701cc29621818c ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x649130433efe508c028fdd23b3cb828f82883ac8fb23a6152ac81d06fe533ae01d78e28e488bb8b4153760f8f06c32500cc2ee80a3c0aa9ec553f1a9b7902ac8154a94c2750869c01bca197931cda7a0f95e174802df0f3a477e8857ebe727087007e47f3b7010d123152b0444ea504e4df00edb9ba2b016493b83fdc6717ee04283730e6cf69e47be7f2036695adff9eaa9b1f710758a6e774081e91970d00c09620171646422bc60a5efbb7f2850eff649f5df411eca4046368419c6cea7803230ffc9497d043fc900abffbd010c9d6a6562a86a73942de1dc0c36aa6aec0c0a92565e009014609288df550c20e18020e2d0c0a0960040012024c01e200104 := by decide
  have hx1 : (0x711676e5e93dcb85db242038ed05063829c3074e13b7870bd2c2888d9a0a1240125775310940223f3d2a6622d3534722560aa21810a96971abac2921a386f88652d704680115bc27530a449e7c0e629188af44e9910c06acc142aa783958e600c154f84fe7a8469b0e84087ed8dcbc3d8175a37f80902c237fd57a99702ec0819c1f37b060808193880062404ac41da81f68d250130aecad3ecd93b101021002afcff3710056cfc31c0a02e8b0c5ac13dafa4d1792ac863169cb5dd4ed8a60c6080ede1107dcc8606bdc484416ec7712a5d036310114ef7f1b7e406cb4e88e427d1fd2ee0060201e970e283902120982de47c1be00e16009b701cc29621818c ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x32cc46292ee4b92c4eef3d3528c0da0d5d9408aa1d1cd675f6f6f43c4c32c0e4697ecd104d0a27b62e4a022715c786a88270cc040b89bc019305b19f476e704063b0236e40069e3b9ae554940a55e0224d0e0d01310da507677cb09549b100000fe5a9213b928190b5e742c365e81394904a01736d7872904d27102010b11ce4504bb796a9e8154e0daaa6266dfebe3980b0aa9216f5aef4676c86888563c3005df67e16207626c0406dc61e326b2b4faac5000614334a562280b04b8a120d800232d5887788a5a9958f3939a768db8c206bb301f7dff2f76b980322c8a16c800077c07361041a40fff75d7f9e00e180006e806cc19c1e60dbf56ceb8c004080 := by decide
  have hx2 : (0x649130433efe508c028fdd23b3cb828f82883ac8fb23a6152ac81d06fe533ae01d78e28e488bb8b4153760f8f06c32500cc2ee80a3c0aa9ec553f1a9b7902ac8154a94c2750869c01bca197931cda7a0f95e174802df0f3a477e8857ebe727087007e47f3b7010d123152b0444ea504e4df00edb9ba2b016493b83fdc6717ee04283730e6cf69e47be7f2036695adff9eaa9b1f710758a6e774081e91970d00c09620171646422bc60a5efbb7f2850eff649f5df411eca4046368419c6cea7803230ffc9497d043fc900abffbd010c9d6a6562a86a73942de1dc0c36aa6aec0c0a92565e009014609288df550c20e18020e2d0c0a0960040012024c01e200104 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x514c11044e89351811d2a21515db08e15d800216070408106112c1b26bc15b20752358cd15159d21c8afc4bdc89e808aabd288a5294380084cec82a4eac6350013d7c7eab51fac39f41fe9a4dc58a1abacdaee07aac26a57ec16126521c3a96873f702dafe981528261a2940cc8f881905ad559f0ed3c04433e1c47441c28e0c0b0937e3c31683108b5580340008201aebef964007b08a50c3c0de5a8c03320c7e688050541768801108898bc64f2161612351082c074875722a818f02040c0c5082c7a02e886d105a3256425b0710606053d2ca8dbd282d7bf3eb12a98508682d346b0381920c21840f60a9020120980d682cb78104082041a554e90401c008 := by decide
  have h01 : checkChunk [300, 694, 723, 1139, 1470, 1505, 1519, 2128, 2178, 2392, 2482, 2551, 2568, 2576, 2650, 2731, 3026, 3266, 3282, 3402, 3648] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x711676e5e93dcb85db242038ed05063829c3074e13b7870bd2c2888d9a0a1240125775310940223f3d2a6622d3534722560aa21810a96971abac2921a386f88652d704680115bc27530a449e7c0e629188af44e9910c06acc142aa783958e600c154f84fe7a8469b0e84087ed8dcbc3d8175a37f80902c237fd57a99702ec0819c1f37b060808193880062404ac41da81f68d250130aecad3ecd93b101021002afcff3710056cfc31c0a02e8b0c5ac13dafa4d1792ac863169cb5dd4ed8a60c6080ede1107dcc8606bdc484416ec7712a5d036310114ef7f1b7e406cb4e88e427d1fd2ee0060201e970e283902120982de47c1be00e16009b701cc29621818c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_11_0, by rw [hx1]; exact chunk_11_1⟩
  have h23 : checkChunk [300, 694, 723, 1139, 1470, 1505, 1519, 2128, 2178, 2392, 2482, 2551, 2568, 2576, 2650, 2731, 3026, 3266, 3282, 3402, 3648] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x649130433efe508c028fdd23b3cb828f82883ac8fb23a6152ac81d06fe533ae01d78e28e488bb8b4153760f8f06c32500cc2ee80a3c0aa9ec553f1a9b7902ac8154a94c2750869c01bca197931cda7a0f95e174802df0f3a477e8857ebe727087007e47f3b7010d123152b0444ea504e4df00edb9ba2b016493b83fdc6717ee04283730e6cf69e47be7f2036695adff9eaa9b1f710758a6e774081e91970d00c09620171646422bc60a5efbb7f2850eff649f5df411eca4046368419c6cea7803230ffc9497d043fc900abffbd010c9d6a6562a86a73942de1dc0c36aa6aec0c0a92565e009014609288df550c20e18020e2d0c0a0960040012024c01e200104 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_11_2, by rw [hx2]; exact chunk_11_3⟩
  change checkChunk [300, 694, 723, 1139, 1470, 1505, 1519, 2128, 2178, 2392, 2482, 2551, 2568, 2576, 2650, 2731, 3026, 3266, 3282, 3402, 3648] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x711676e5e93dcb85db242038ed05063829c3074e13b7870bd2c2888d9a0a1240125775310940223f3d2a6622d3534722560aa21810a96971abac2921a386f88652d704680115bc27530a449e7c0e629188af44e9910c06acc142aa783958e600c154f84fe7a8469b0e84087ed8dcbc3d8175a37f80902c237fd57a99702ec0819c1f37b060808193880062404ac41da81f68d250130aecad3ecd93b101021002afcff3710056cfc31c0a02e8b0c5ac13dafa4d1792ac863169cb5dd4ed8a60c6080ede1107dcc8606bdc484416ec7712a5d036310114ef7f1b7e406cb4e88e427d1fd2ee0060201e970e283902120982de47c1be00e16009b701cc29621818c = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_11_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (300, 0x54abfecb48, [0, 1, 6, 9, 10, 17, 57, 40, 74, 23], [0, 1, 6, 9, 10, 23, 57, 40, 74], [0, 1, 6, 29, 10, 23, 57, 40, 74]),
  (694, 0xc4e2e6ded4, [0, 1, 2, 47, 4, 37, 23, 9, 35, 52, 69, 18], [0, 1, 2, 47, 10, 76, 4, 18, 69, 52, 35], [0, 1, 2, 47, 10, 76, 4, 35, 18, 52, 69]),
  (723, 0x9c96aaecb4, [0, 2, 3, 34, 13, 40, 4, 6, 9, 42, 71, 5, 41], [0, 2, 3, 34, 13, 40, 68, 4, 6, 71, 41, 42], [0, 2, 3, 34, 13, 40, 4, 6, 9, 42, 71, 5, 41]),
  (1139, 0x8abcae4e2, [0, 1, 2, 47, 79, 10, 76, 7, 46], [0, 1, 2, 47, 79, 10, 76, 7, 46], [0, 1, 2, 47, 79, 10, 76, 7, 46]),
  (1470, 0x5324b2c7da, [0, 1, 3, 4, 9, 15, 78, 24, 74], [0, 1, 3, 4, 9, 15, 78, 24, 74], [0, 1, 3, 4, 9, 15, 78, 24, 74]),
  (1505, 0xc2ed9af07a, [0, 4, 6, 51, 7, 36, 10, 43, 19, 70, 69, 21, 22], [0, 4, 6, 54, 68, 83, 7, 29, 10, 47, 82, 69], [0, 4, 6, 51, 7, 36, 70, 19, 24, 83, 69, 73, 10]),
  (1519, 0x4036daef7a, [0, 2, 4, 9, 63, 23, 44, 13, 35], [0, 2, 4, 9, 63, 23, 44, 13, 35], [0, 2, 4, 9, 63, 23, 44, 13, 35]),
  (2128, 0xfd3d72c8a1, [0, 6, 7, 36, 82, 9, 11, 20, 12, 61, 10, 47], [0, 6, 7, 36, 82, 9, 11, 20, 12, 61, 10, 47], [0, 6, 7, 36, 82, 9, 11, 20, 12, 61, 10, 47]),
  (2178, 0x5c322ecc11, [0, 4, 9, 15, 13, 44, 10, 27, 61, 78], [0, 4, 9, 15, 10, 82, 78, 27, 61, 44], [0, 4, 9, 15, 13, 44, 10, 27, 61, 78]),
  (2392, 0x7eb5a6c9a9, [0, 2, 4, 44, 9, 13, 59, 10, 21, 61, 41, 33], [0, 2, 4, 44, 10, 61, 18, 33, 41], [0, 2, 4, 59, 9, 62, 35, 44, 10, 21, 41, 28, 33, 32]),
  (2482, 0xd3e17ec4d9, [0, 4, 7, 9, 59, 63, 73], [0, 4, 7, 9, 59, 63, 73], [0, 4, 7, 9, 59, 63, 73]),
  (2551, 0x510dfee6f9, [0, 5, 6, 14, 78, 7, 10, 44, 48, 30, 71, 63], [0, 5, 6, 14, 78, 7, 23, 31, 48, 30, 71, 44], [0, 5, 6, 14, 78, 7, 46, 38, 63, 30, 71, 48]),
  (2568, 0x9930aac105, [0, 6, 7, 28, 9, 41, 13, 23, 35, 44], [0, 6, 7, 37, 9, 23, 35, 44, 13], [0, 6, 7, 28, 9, 10, 51, 23, 44, 35, 13]),
  (2576, 0x4ff3e2d885, [0, 2, 4, 20, 10, 82, 45, 42, 46, 47, 76, 7], [0, 2, 4, 59, 10, 82, 47, 46, 76, 7], [0, 2, 4, 20, 7, 9, 15, 73, 10, 19, 46, 76, 41]),
  (2650, 0x62d4dac5a5, [0, 3, 5, 9, 59, 73, 63], [0, 3, 5, 9, 59, 73, 63], [0, 3, 5, 9, 59, 73, 63]),
  (2731, 0xf1b552fd55, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
  (3026, 0xbbb722c4bd, [0, 2, 3, 25, 9, 59, 63, 73], [0, 2, 3, 25, 9, 59, 63, 73], [0, 2, 3, 27, 9, 59, 63, 73]),
  (3266, 0xfab23ec433, [0, 3, 4, 41, 33, 7, 58, 68, 9, 20, 22, 24, 63], [0, 3, 4, 41, 33, 7, 58, 68, 9, 20, 22, 63, 73], [0, 3, 4, 41, 33, 7, 58, 57, 68, 22, 73, 9, 63, 17]),
  (3282, 0x2f8292d4b3, [0, 10, 12, 15, 51, 52, 81], [0, 10, 12, 15, 51, 52, 81], [0, 10, 12, 15, 51, 52, 81]),
  (3402, 0x23d1c6c52b, [0, 1, 3, 5, 9, 59, 73, 63], [0, 1, 3, 5, 9, 59, 73, 63], [0, 1, 3, 5, 9, 59, 73, 63]),
  (3648, 0x3c435ec027, [0, 7, 10, 74, 15, 78, 71, 45, 63, 81, 30, 26, 28], [0, 7, 10, 30, 15, 19, 17, 26, 42, 81, 59, 45], [0, 7, 10, 30, 15, 17, 19, 59, 42, 45, 26, 81]),
]
private theorem chunk_11_hits_killed :
    ([300, 694, 723, 1139, 1470, 1505, 1519, 2128, 2178, 2392, 2482, 2551, 2568, 2576, 2650, 2731, 3026, 3266, 3282, 3402, 3648]).all (fun idx12 =>
      chunk_11_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x4975a2c000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((11 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x4975a2c000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 11 = 11 from rfl, baseQ_eq_11]
  have hseq : evalSliceS ((11 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x711676e5e93dcb85db242038ed05063829c3074e13b7870bd2c2888d9a0a1240125775310940223f3d2a6622d3534722560aa21810a96971abac2921a386f88652d704680115bc27530a449e7c0e629188af44e9910c06acc142aa783958e600c154f84fe7a8469b0e84087ed8dcbc3d8175a37f80902c237fd57a99702ec0819c1f37b060808193880062404ac41da81f68d250130aecad3ecd93b101021002afcff3710056cfc31c0a02e8b0c5ac13dafa4d1792ac863169cb5dd4ed8a60c6080ede1107dcc8606bdc484416ec7712a5d036310114ef7f1b7e406cb4e88e427d1fd2ee0060201e970e283902120982de47c1be00e16009b701cc29621818c := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 11 = 11 from rfl, baseS_eq_11]
  have hcc := checkChunk_spec [300, 694, 723, 1139, 1470, 1505, 1519, 2128, 2178, 2392, 2482, 2551, 2568, 2576, 2650, 2731, 3026, 3266, 3282, 3402, 3648] S_INNER 0 0x711676e5e93dcb85db242038ed05063829c3074e13b7870bd2c2888d9a0a1240125775310940223f3d2a6622d3534722560aa21810a96971abac2921a386f88652d704680115bc27530a449e7c0e629188af44e9910c06acc142aa783958e600c154f84fe7a8469b0e84087ed8dcbc3d8175a37f80902c237fd57a99702ec0819c1f37b060808193880062404ac41da81f68d250130aecad3ecd93b101021002afcff3710056cfc31c0a02e8b0c5ac13dafa4d1792ac863169cb5dd4ed8a60c6080ede1107dcc8606bdc484416ec7712a5d036310114ef7f1b7e406cb4e88e427d1fd2ee0060201e970e283902120982de47c1be00e16009b701cc29621818c chunk_11 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((11 <<< 12) ||| idx12)) (evalSliceS ((11 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([300, 694, 723, 1139, 1470, 1505, 1519, 2128, 2178, 2392, 2482, 2551, 2568, 2576, 2650, 2731, 3026, 3266, 3282, 3402, 3648] : List Nat) := by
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

private theorem baseQ_eq_12 : evalListXor B_OUTER.reverse 12 0 = 0x99dc930000 := by decide
private theorem baseS_eq_12 : evalListXor S_OUTER.reverse 12 0 = 0x65b5500a4893f30028289681959b004a30ba688b6111808540c4209646d7812424dd009d0099b09ec31f7658e39c4422692006918182200ecd43d3b8310a25880c0d448681996086645a2920141846081108b31c590bd622ea0220ef049da24458110577c086b016d158499b034f034a718f0684681af1e4bbc6d468439a02280313316dd81c022182e50434948840122cb652b40181e6a243eafa798810230867e0fd6950832011148049e9740d037808c229422992807614a6058b6c84822452e8ea81108c019226bdd2c222870730434150f3901156db65b9e704db4684ec25032f3cc00e022029721202900101180f25bcc9600812209270085398018188 := by decide
private theorem chunk_12_0 : checkChunk [156, 343, 357, 440, 642, 1224, 1668, 1704, 1873, 2069, 2313, 2412, 2625, 2798, 3000, 3046, 3132, 3488, 3708] S_INNER_10 0 0x65b5500a4893f30028289681959b004a30ba688b6111808540c4209646d7812424dd009d0099b09ec31f7658e39c4422692006918182200ecd43d3b8310a25880c0d448681996086645a2920141846081108b31c590bd622ea0220ef049da24458110577c086b016d158499b034f034a718f0684681af1e4bbc6d468439a02280313316dd81c022182e50434948840122cb652b40181e6a243eafa798810230867e0fd6950832011148049e9740d037808c229422992807614a6058b6c84822452e8ea81108c019226bdd2c222870730434150f3901156db65b9e704db4684ec25032f3cc00e022029721202900101180f25bcc9600812209270085398018188 = true := by decide
private theorem chunk_12_1 : checkChunk [156, 343, 357, 440, 642, 1224, 1668, 1704, 1873, 2069, 2313, 2412, 2625, 2798, 3000, 3046, 3132, 3488, 3708] S_INNER_10 1 0x5068714d38e496943b75e9b7338b8a24efb250559d362e800b1efc22d345e0e44c86bade5d07950b1e87d21ddb6ef6f8ce3060b40b010a9844fca0b56c5c3a400a9017ae418ea57f8b8fd9fdf98d4003448c4a53f116b34f416abaddceb92c245be1e3d2056eb5efd4574bdf8b2adb1d39d25dc0fd6b81b6c11c93e1c429f2c44a99758077fc1f76b7cfa436fddabff12df075031644e69cf76aa5ca1d63c10810ea7c4860f06a2d652d2fd9cd6a72f69fa88d95448b024320ba001da84e29a8305ad2e8777968bdb58f2f7fc4811bcd4977e09177dfeadbff960020d8a9608802a51261410c1a613ff5adfe9e20c00022af40be419a1a40d2f5787a82204084 = true := by decide
private theorem chunk_12_2 : checkChunk [156, 343, 357, 440, 642, 1224, 1668, 1704, 1873, 2069, 2313, 2412, 2625, 2798, 3000, 3046, 3132, 3488, 3708] S_INNER_10 2 0x635072728fe7f34771509a1a880d2a630ae62377b095ee0d720151861241ae03880954058860a0925fab0c23ec5420040824230a3481c0712aae0839ca260c87c6aa002748052840aa09410c2150781f0dc501ac2c419726168821f6cef0b2c2403ae8c058c24ae42a52218aa2898c7e46852680bb14330c500003c12e990c05851b118b2e2947f041a2226f97ede3147e96e6610c4c206e746a2ab8170d204447e032f24e26e5145e5067c80290956c324784c11a68255440c344fe49283a80058f8a9498cc92be900bdb9dee8ccdc03793138ea738c0175d20f34ba62e0040840844c20981441528a2fd40c00c00002231012209004600820305110000100 = true := by decide
private theorem chunk_12_3 : checkChunk [156, 343, 357, 440, 642, 1224, 1668, 1704, 1873, 2069, 2313, 2412, 2625, 2798, 3000, 3046, 3132, 3488, 3708] S_INNER_10 3 0x33e8266058891aa0644876970e9058c8efa65ae9872ef0e59cfac9acf4b67b2050db2f0305182f9cf86214870637f0dae792241529cb36919b15938ec1f47f007af7f32ab497977de57564cd2f80018aa558a9556ad97c1fca00182da6cb854c27f34829c064215747aa205c224d4090ac35092c9ec03362bfda47b5955a602c11dbf5f51d02892831308224902c21d246af49d10701c23853c6fd18140330043374820e1491246d3448604c394e78d8544edc9b7cbf0060701031d92058282462eac0c02e79a0047a32400438eed021094f815a0dbd3001effde810b98d04602fe6b911a19a0c00440d9028022101182fa9ec6501020c0048a540780a21c00c = true := by decide
theorem chunk_12 : checkChunk [156, 343, 357, 440, 642, 1224, 1668, 1704, 1873, 2069, 2313, 2412, 2625, 2798, 3000, 3046, 3132, 3488, 3708] S_INNER 0 0x65b5500a4893f30028289681959b004a30ba688b6111808540c4209646d7812424dd009d0099b09ec31f7658e39c4422692006918182200ecd43d3b8310a25880c0d448681996086645a2920141846081108b31c590bd622ea0220ef049da24458110577c086b016d158499b034f034a718f0684681af1e4bbc6d468439a02280313316dd81c022182e50434948840122cb652b40181e6a243eafa798810230867e0fd6950832011148049e9740d037808c229422992807614a6058b6c84822452e8ea81108c019226bdd2c222870730434150f3901156db65b9e704db4684ec25032f3cc00e022029721202900101180f25bcc9600812209270085398018188 = true := by
  have hx0 : (0x65b5500a4893f30028289681959b004a30ba688b6111808540c4209646d7812424dd009d0099b09ec31f7658e39c4422692006918182200ecd43d3b8310a25880c0d448681996086645a2920141846081108b31c590bd622ea0220ef049da24458110577c086b016d158499b034f034a718f0684681af1e4bbc6d468439a02280313316dd81c022182e50434948840122cb652b40181e6a243eafa798810230867e0fd6950832011148049e9740d037808c229422992807614a6058b6c84822452e8ea81108c019226bdd2c222870730434150f3901156db65b9e704db4684ec25032f3cc00e022029721202900101180f25bcc9600812209270085398018188 ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x635072728fe7f34771509a1a880d2a630ae62377b095ee0d720151861241ae03880954058860a0925fab0c23ec5420040824230a3481c0712aae0839ca260c87c6aa002748052840aa09410c2150781f0dc501ac2c419726168821f6cef0b2c2403ae8c058c24ae42a52218aa2898c7e46852680bb14330c500003c12e990c05851b118b2e2947f041a2226f97ede3147e96e6610c4c206e746a2ab8170d204447e032f24e26e5145e5067c80290956c324784c11a68255440c344fe49283a80058f8a9498cc92be900bdb9dee8ccdc03793138ea738c0175d20f34ba62e0040840844c20981441528a2fd40c00c00002231012209004600820305110000100 := by decide
  have hx1 : (0x65b5500a4893f30028289681959b004a30ba688b6111808540c4209646d7812424dd009d0099b09ec31f7658e39c4422692006918182200ecd43d3b8310a25880c0d448681996086645a2920141846081108b31c590bd622ea0220ef049da24458110577c086b016d158499b034f034a718f0684681af1e4bbc6d468439a02280313316dd81c022182e50434948840122cb652b40181e6a243eafa798810230867e0fd6950832011148049e9740d037808c229422992807614a6058b6c84822452e8ea81108c019226bdd2c222870730434150f3901156db65b9e704db4684ec25032f3cc00e022029721202900101180f25bcc9600812209270085398018188 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x5068714d38e496943b75e9b7338b8a24efb250559d362e800b1efc22d345e0e44c86bade5d07950b1e87d21ddb6ef6f8ce3060b40b010a9844fca0b56c5c3a400a9017ae418ea57f8b8fd9fdf98d4003448c4a53f116b34f416abaddceb92c245be1e3d2056eb5efd4574bdf8b2adb1d39d25dc0fd6b81b6c11c93e1c429f2c44a99758077fc1f76b7cfa436fddabff12df075031644e69cf76aa5ca1d63c10810ea7c4860f06a2d652d2fd9cd6a72f69fa88d95448b024320ba001da84e29a8305ad2e8777968bdb58f2f7fc4811bcd4977e09177dfeadbff960020d8a9608802a51261410c1a613ff5adfe9e20c00022af40be419a1a40d2f5787a82204084 := by decide
  have hx2 : (0x635072728fe7f34771509a1a880d2a630ae62377b095ee0d720151861241ae03880954058860a0925fab0c23ec5420040824230a3481c0712aae0839ca260c87c6aa002748052840aa09410c2150781f0dc501ac2c419726168821f6cef0b2c2403ae8c058c24ae42a52218aa2898c7e46852680bb14330c500003c12e990c05851b118b2e2947f041a2226f97ede3147e96e6610c4c206e746a2ab8170d204447e032f24e26e5145e5067c80290956c324784c11a68255440c344fe49283a80058f8a9498cc92be900bdb9dee8ccdc03793138ea738c0175d20f34ba62e0040840844c20981441528a2fd40c00c00002231012209004600820305110000100 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x33e8266058891aa0644876970e9058c8efa65ae9872ef0e59cfac9acf4b67b2050db2f0305182f9cf86214870637f0dae792241529cb36919b15938ec1f47f007af7f32ab497977de57564cd2f80018aa558a9556ad97c1fca00182da6cb854c27f34829c064215747aa205c224d4090ac35092c9ec03362bfda47b5955a602c11dbf5f51d02892831308224902c21d246af49d10701c23853c6fd18140330043374820e1491246d3448604c394e78d8544edc9b7cbf0060701031d92058282462eac0c02e79a0047a32400438eed021094f815a0dbd3001effde810b98d04602fe6b911a19a0c00440d9028022101182fa9ec6501020c0048a540780a21c00c := by decide
  have h01 : checkChunk [156, 343, 357, 440, 642, 1224, 1668, 1704, 1873, 2069, 2313, 2412, 2625, 2798, 3000, 3046, 3132, 3488, 3708] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x65b5500a4893f30028289681959b004a30ba688b6111808540c4209646d7812424dd009d0099b09ec31f7658e39c4422692006918182200ecd43d3b8310a25880c0d448681996086645a2920141846081108b31c590bd622ea0220ef049da24458110577c086b016d158499b034f034a718f0684681af1e4bbc6d468439a02280313316dd81c022182e50434948840122cb652b40181e6a243eafa798810230867e0fd6950832011148049e9740d037808c229422992807614a6058b6c84822452e8ea81108c019226bdd2c222870730434150f3901156db65b9e704db4684ec25032f3cc00e022029721202900101180f25bcc9600812209270085398018188 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_12_0, by rw [hx1]; exact chunk_12_1⟩
  have h23 : checkChunk [156, 343, 357, 440, 642, 1224, 1668, 1704, 1873, 2069, 2313, 2412, 2625, 2798, 3000, 3046, 3132, 3488, 3708] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x635072728fe7f34771509a1a880d2a630ae62377b095ee0d720151861241ae03880954058860a0925fab0c23ec5420040824230a3481c0712aae0839ca260c87c6aa002748052840aa09410c2150781f0dc501ac2c419726168821f6cef0b2c2403ae8c058c24ae42a52218aa2898c7e46852680bb14330c500003c12e990c05851b118b2e2947f041a2226f97ede3147e96e6610c4c206e746a2ab8170d204447e032f24e26e5145e5067c80290956c324784c11a68255440c344fe49283a80058f8a9498cc92be900bdb9dee8ccdc03793138ea738c0175d20f34ba62e0040840844c20981441528a2fd40c00c00002231012209004600820305110000100 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_12_2, by rw [hx2]; exact chunk_12_3⟩
  change checkChunk [156, 343, 357, 440, 642, 1224, 1668, 1704, 1873, 2069, 2313, 2412, 2625, 2798, 3000, 3046, 3132, 3488, 3708] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x65b5500a4893f30028289681959b004a30ba688b6111808540c4209646d7812424dd009d0099b09ec31f7658e39c4422692006918182200ecd43d3b8310a25880c0d448681996086645a2920141846081108b31c590bd622ea0220ef049da24458110577c086b016d158499b034f034a718f0684681af1e4bbc6d468439a02280313316dd81c022182e50434948840122cb652b40181e6a243eafa798810230867e0fd6950832011148049e9740d037808c229422992807614a6058b6c84822452e8ea81108c019226bdd2c222870730434150f3901156db65b9e704db4684ec25032f3cc00e022029721202900101180f25bcc9600812209270085398018188 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_12_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (156, 0x513ab30390, [0, 5, 8, 20, 29, 58, 9, 63, 12, 10, 43, 71, 51], [0, 5, 8, 20, 29, 58, 9, 63, 12, 10, 43, 71, 51], [0, 5, 8, 20, 29, 58, 9, 63, 12, 10, 43, 71, 51]),
  (343, 0x8b9d6f36a8, [0, 4, 6, 51, 7, 36, 70, 19, 24, 83, 69, 73, 10], [0, 4, 6, 51, 7, 36, 10, 43, 19, 70, 69, 21, 22], [0, 4, 6, 54, 68, 83, 7, 29, 10, 47, 82, 69]),
  (357, 0x41d3ef3a68, [0, 5, 6, 14, 64, 53, 7, 9, 24, 41, 43], [0, 5, 6, 14, 64, 53, 7, 9, 24, 41, 75], [0, 5, 6, 14, 64, 53, 7, 9, 24, 41, 75]),
  (440, 0x4f170b01d8, [0, 4, 5, 6, 7, 9, 63, 59, 73], [0, 4, 5, 6, 7, 9, 59, 63, 73], [0, 4, 5, 6, 7, 8, 24, 40, 57, 63, 45, 73, 19]),
  (642, 0x5f2df30414, [0, 1, 2, 47, 4, 9, 15, 62], [0, 1, 2, 47, 10, 76, 4, 9, 15, 62], [0, 1, 2, 47, 10, 76, 4, 9, 15, 62]),
  (1224, 0x66444b0132, [0, 1, 3, 4, 7, 9, 20, 15, 63, 59, 73], [0, 1, 3, 4, 7, 15, 9, 63, 59, 73], [0, 1, 3, 4, 7, 9, 15, 63, 20, 57, 28, 75]),
  (1668, 0x93b77b0216, [0, 4, 5, 54, 8, 10, 75, 23, 31, 51], [0, 4, 5, 51, 68, 64, 8, 23, 31, 75], [0, 4, 5, 51, 68, 64, 8, 23, 31, 75]),
  (1704, 0xe12170156, [0, 1, 2, 10, 5, 12, 14, 39, 50, 29, 63, 58, 59], [0, 1, 2, 10, 5, 9, 73, 59, 63], [0, 1, 2, 64, 5, 78, 63, 73, 9, 59]),
  (1873, 0x1efb4b38ae, [0, 1, 2, 31, 64, 76, 5, 14, 65, 26, 9, 77, 43], [0, 1, 2, 31, 64, 76, 5, 14, 65, 26, 9, 77, 43], [0, 1, 2, 31, 64, 76, 5, 14, 65, 26, 9, 77, 43]),
  (2069, 0xaf78c32a81, [0, 1, 2, 10, 5, 41, 18, 14, 9, 67, 20, 7], [0, 1, 2, 72, 47, 31, 5, 41, 67, 20, 7, 9, 14], [0, 1, 2, 10, 5, 41, 18, 14, 48, 7, 35, 67, 9]),
  (2313, 0xbd0eff2109, [0, 2, 4, 15, 20, 44, 10, 28, 51, 71], [0, 2, 4, 15, 20, 44, 10, 28, 51, 71], [0, 2, 4, 15, 20, 44, 10, 28, 51, 71]),
  (2412, 0xe57ab31369, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
  (2625, 0x8c48bb3025, [0, 1, 2, 10, 4, 84, 34, 25, 51, 63, 6, 49], [0, 1, 2, 10, 4, 84, 33, 41, 43, 34, 49, 6, 27, 9], [0, 1, 2, 64, 4, 5, 78, 25, 26, 75, 63, 49, 84]),
  (2798, 0xa3f0e31f75, [0, 7, 9, 20, 59, 43, 10, 33, 18, 41, 61], [0, 7, 9, 20, 59, 10, 47, 18, 61, 33, 41], [0, 7, 9, 20, 59, 43, 10, 47, 61, 27, 33, 18]),
  (3000, 0x9ca1e709dd, [0, 1, 2, 31, 54, 64, 3, 55, 15, 43, 28, 71, 51], [0, 1, 2, 31, 54, 64, 3, 55, 15, 43, 28, 71, 51], [0, 1, 2, 31, 54, 64, 3, 55, 15, 43, 28, 71, 51]),
  (3046, 0x2078371e7d, [0, 2, 6, 66, 37, 9, 59, 18, 41, 33, 61], [0, 2, 6, 66, 37, 9, 59, 18, 41, 33, 61], [0, 2, 6, 66, 37, 9, 59, 18, 41, 33, 61]),
  (3132, 0x16b13f03c3, [0, 1, 3, 18, 46, 7, 10, 47, 76], [0, 1, 3, 18, 46, 33, 35, 41, 7, 10, 23, 66], [0, 1, 3, 18, 46, 41, 33, 52, 7, 10, 47, 76]),
  (3488, 0x5e2c2f085b, [0, 5, 7, 75, 58, 8, 23, 31, 51], [0, 5, 7, 75, 58, 8, 23, 31, 51], [0, 5, 7, 75, 58, 8, 23, 31, 51]),
  (3708, 0xa47faf13e7, [0, 7, 9, 14, 20, 67], [0, 7, 9, 14, 20, 67], [0, 7, 9, 14, 20, 67]),
]
private theorem chunk_12_hits_killed :
    ([156, 343, 357, 440, 642, 1224, 1668, 1704, 1873, 2069, 2313, 2412, 2625, 2798, 3000, 3046, 3132, 3488, 3708]).all (fun idx12 =>
      chunk_12_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x99dc930000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((12 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x99dc930000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 12 = 12 from rfl, baseQ_eq_12]
  have hseq : evalSliceS ((12 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x65b5500a4893f30028289681959b004a30ba688b6111808540c4209646d7812424dd009d0099b09ec31f7658e39c4422692006918182200ecd43d3b8310a25880c0d448681996086645a2920141846081108b31c590bd622ea0220ef049da24458110577c086b016d158499b034f034a718f0684681af1e4bbc6d468439a02280313316dd81c022182e50434948840122cb652b40181e6a243eafa798810230867e0fd6950832011148049e9740d037808c229422992807614a6058b6c84822452e8ea81108c019226bdd2c222870730434150f3901156db65b9e704db4684ec25032f3cc00e022029721202900101180f25bcc9600812209270085398018188 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 12 = 12 from rfl, baseS_eq_12]
  have hcc := checkChunk_spec [156, 343, 357, 440, 642, 1224, 1668, 1704, 1873, 2069, 2313, 2412, 2625, 2798, 3000, 3046, 3132, 3488, 3708] S_INNER 0 0x65b5500a4893f30028289681959b004a30ba688b6111808540c4209646d7812424dd009d0099b09ec31f7658e39c4422692006918182200ecd43d3b8310a25880c0d448681996086645a2920141846081108b31c590bd622ea0220ef049da24458110577c086b016d158499b034f034a718f0684681af1e4bbc6d468439a02280313316dd81c022182e50434948840122cb652b40181e6a243eafa798810230867e0fd6950832011148049e9740d037808c229422992807614a6058b6c84822452e8ea81108c019226bdd2c222870730434150f3901156db65b9e704db4684ec25032f3cc00e022029721202900101180f25bcc9600812209270085398018188 chunk_12 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((12 <<< 12) ||| idx12)) (evalSliceS ((12 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([156, 343, 357, 440, 642, 1224, 1668, 1704, 1873, 2069, 2313, 2412, 2625, 2798, 3000, 3046, 3132, 3488, 3708] : List Nat) := by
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

private theorem baseQ_eq_13 : evalListXor B_OUTER.reverse 13 0 = 0x8ecc1f4000 := by decide
private theorem baseS_eq_13 : evalListXor S_OUTER.reverse 13 0 = 0x957e1494b7a7e8ff48784e124c923d1d1367f43acf90f304ebf9111f8007b4c3d45b2184c92884b607a2bf0b1a0721e94eb3831d19603e64626b9e39d83acc811679a429080c0d0fe0d8413c05d448b04daa11caad0cb5039a883a03be789ec2412ef84458c2e6fc03766f6e6a95a4276780a46d735450b6fd210cc8ef37be45bd814fb97f2806e262acb26fd813fd842c960233688fe9895f0dba5d7c2fc087808f04ef2726c7c35ad30290a4e7ad0e34bdd5d6c9a8621e45831a4344a2da860e801686f0c7831b40d347f9f0603f70947d2ea47fffa5eda73ec1f782d29602f157962811c1c60ad2d6fed1c2160982fe66c38a1901c00c2a7f03c0421a08c := by decide
private theorem chunk_13_0 : checkChunk [5, 380, 406, 532, 593, 672, 796, 986, 1036, 1208, 1222, 1284, 1934, 2129, 2282, 2298, 2344, 2664, 2738, 2912, 3192, 3242, 3506, 3611, 3640, 3949, 4066] S_INNER_10 0 0x957e1494b7a7e8ff48784e124c923d1d1367f43acf90f304ebf9111f8007b4c3d45b2184c92884b607a2bf0b1a0721e94eb3831d19603e64626b9e39d83acc811679a429080c0d0fe0d8413c05d448b04daa11caad0cb5039a883a03be789ec2412ef84458c2e6fc03766f6e6a95a4276780a46d735450b6fd210cc8ef37be45bd814fb97f2806e262acb26fd813fd842c960233688fe9895f0dba5d7c2fc087808f04ef2726c7c35ad30290a4e7ad0e34bdd5d6c9a8621e45831a4344a2da860e801686f0c7831b40d347f9f0603f70947d2ea47fffa5eda73ec1f782d29602f157962811c1c60ad2d6fed1c2160982fe66c38a1901c00c2a7f03c0421a08c = true := by decide
private theorem chunk_13_1 : checkChunk [5, 380, 406, 532, 593, 672, 796, 986, 1036, 1208, 1222, 1284, 1934, 2129, 2282, 2298, 2344, 2664, 2738, 2912, 3192, 3242, 3506, 3611, 3640, 3949, 4066] S_INNER_10 1 0x3c8ac00e3b0d1b1be7dafbd782d9a9bf0e3e479d50dea13505654da56d921a8c551e085b110caddebde28fb58952c0c433fb5e145b152970cf99caeec0d5b30017fac96a5097052911d874ce2dc84280515e585302cdae3d92c01992f1c3078c27e2092180642b96c53864b26ecc82153e255102424435591508574509408b081252501638129d3913006b2494d3c03b438f4794214dfea62170841642b11e080f02716fc201264044005619b3290b5e7421798a01830414d0443432f0808624025a390108f9111e273fc9c279001f0a03716288a031465e405c0b3b7bc2cd0408b3443f001e0421bbaad0111200a180026c904f80021460822280151e006180 = true := by decide
private theorem chunk_13_2 : checkChunk [5, 380, 406, 532, 593, 672, 796, 986, 1036, 1208, 1222, 1284, 1934, 2129, 2282, 2298, 2344, 2664, 2738, 2912, 3192, 3242, 3506, 3611, 3640, 3949, 4066] S_INNER_10 2 0x6ad7b6642b17f2bbabba1bc119d2f13dd12275ffb6e1d155d95ba49fdff3e088211827c5148d32dc869fed6a6cf9743cbd497c90f35c3fef99cf8ad8302be98861007ec66599f2d290f7392316500502e50e421a311f0400b2c22150539520845800447f8086bad753ca0d754fcec1cfe39f5eaab49ef7df1114c498df80e90c009a948efd0c1630a0d5ed349077a1fb29965cf127cdda3c315c8377dea20d045b960e088613223c64c87fbcfe6a70fe28ad8c5354ae8402b4f20060bc5c2c2432581340360cb0887bb05b046369c81b497fb3213d9d2084ca18042f19094d880256d212618a0a01d6d5523b8020a18022e0c0e3e1080a4058f7c83e8c202004 = true := by decide
private theorem chunk_13_3 : checkChunk [5, 380, 406, 532, 593, 672, 796, 986, 1036, 1208, 1222, 1284, 1934, 2129, 2282, 2298, 2344, 2664, 2738, 2912, 3192, 3242, 3506, 3611, 3640, 3949, 4066] S_INNER_10 3 0x5f0a97235b60972fb8e764f7bfc27b530e2a4d214ac67f509281782b4a61814849439d86491317495b07492f540bc6e61a591ab579df15791070f9d56d7df640679d2deea58e372b7f22c9fefbc50309b08abb559902616d19aabb6299b1aee45bf0a2da456ebf2e56c50f31c7ab1998abc205ee21ef878d6bce8311583319e04910d06352ec0b6795ff4d36f9255e1828d07b463008da0285dcdcc44bd1ef042c9c8f29b66068001565198c470d0170bfc7288439b7063780ee05f6789687a850ea2b2951f9d9a7e882a6b9856fd4e643490343da539c845037e30b1ae6a9ec25f0ef4fe0881240c052edc78e0160980f6a3c94c09a02201872b8179601e108 = true := by decide
theorem chunk_13 : checkChunk [5, 380, 406, 532, 593, 672, 796, 986, 1036, 1208, 1222, 1284, 1934, 2129, 2282, 2298, 2344, 2664, 2738, 2912, 3192, 3242, 3506, 3611, 3640, 3949, 4066] S_INNER 0 0x957e1494b7a7e8ff48784e124c923d1d1367f43acf90f304ebf9111f8007b4c3d45b2184c92884b607a2bf0b1a0721e94eb3831d19603e64626b9e39d83acc811679a429080c0d0fe0d8413c05d448b04daa11caad0cb5039a883a03be789ec2412ef84458c2e6fc03766f6e6a95a4276780a46d735450b6fd210cc8ef37be45bd814fb97f2806e262acb26fd813fd842c960233688fe9895f0dba5d7c2fc087808f04ef2726c7c35ad30290a4e7ad0e34bdd5d6c9a8621e45831a4344a2da860e801686f0c7831b40d347f9f0603f70947d2ea47fffa5eda73ec1f782d29602f157962811c1c60ad2d6fed1c2160982fe66c38a1901c00c2a7f03c0421a08c = true := by
  have hx0 : (0x957e1494b7a7e8ff48784e124c923d1d1367f43acf90f304ebf9111f8007b4c3d45b2184c92884b607a2bf0b1a0721e94eb3831d19603e64626b9e39d83acc811679a429080c0d0fe0d8413c05d448b04daa11caad0cb5039a883a03be789ec2412ef84458c2e6fc03766f6e6a95a4276780a46d735450b6fd210cc8ef37be45bd814fb97f2806e262acb26fd813fd842c960233688fe9895f0dba5d7c2fc087808f04ef2726c7c35ad30290a4e7ad0e34bdd5d6c9a8621e45831a4344a2da860e801686f0c7831b40d347f9f0603f70947d2ea47fffa5eda73ec1f782d29602f157962811c1c60ad2d6fed1c2160982fe66c38a1901c00c2a7f03c0421a08c ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x6ad7b6642b17f2bbabba1bc119d2f13dd12275ffb6e1d155d95ba49fdff3e088211827c5148d32dc869fed6a6cf9743cbd497c90f35c3fef99cf8ad8302be98861007ec66599f2d290f7392316500502e50e421a311f0400b2c22150539520845800447f8086bad753ca0d754fcec1cfe39f5eaab49ef7df1114c498df80e90c009a948efd0c1630a0d5ed349077a1fb29965cf127cdda3c315c8377dea20d045b960e088613223c64c87fbcfe6a70fe28ad8c5354ae8402b4f20060bc5c2c2432581340360cb0887bb05b046369c81b497fb3213d9d2084ca18042f19094d880256d212618a0a01d6d5523b8020a18022e0c0e3e1080a4058f7c83e8c202004 := by decide
  have hx1 : (0x957e1494b7a7e8ff48784e124c923d1d1367f43acf90f304ebf9111f8007b4c3d45b2184c92884b607a2bf0b1a0721e94eb3831d19603e64626b9e39d83acc811679a429080c0d0fe0d8413c05d448b04daa11caad0cb5039a883a03be789ec2412ef84458c2e6fc03766f6e6a95a4276780a46d735450b6fd210cc8ef37be45bd814fb97f2806e262acb26fd813fd842c960233688fe9895f0dba5d7c2fc087808f04ef2726c7c35ad30290a4e7ad0e34bdd5d6c9a8621e45831a4344a2da860e801686f0c7831b40d347f9f0603f70947d2ea47fffa5eda73ec1f782d29602f157962811c1c60ad2d6fed1c2160982fe66c38a1901c00c2a7f03c0421a08c ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x3c8ac00e3b0d1b1be7dafbd782d9a9bf0e3e479d50dea13505654da56d921a8c551e085b110caddebde28fb58952c0c433fb5e145b152970cf99caeec0d5b30017fac96a5097052911d874ce2dc84280515e585302cdae3d92c01992f1c3078c27e2092180642b96c53864b26ecc82153e255102424435591508574509408b081252501638129d3913006b2494d3c03b438f4794214dfea62170841642b11e080f02716fc201264044005619b3290b5e7421798a01830414d0443432f0808624025a390108f9111e273fc9c279001f0a03716288a031465e405c0b3b7bc2cd0408b3443f001e0421bbaad0111200a180026c904f80021460822280151e006180 := by decide
  have hx2 : (0x6ad7b6642b17f2bbabba1bc119d2f13dd12275ffb6e1d155d95ba49fdff3e088211827c5148d32dc869fed6a6cf9743cbd497c90f35c3fef99cf8ad8302be98861007ec66599f2d290f7392316500502e50e421a311f0400b2c22150539520845800447f8086bad753ca0d754fcec1cfe39f5eaab49ef7df1114c498df80e90c009a948efd0c1630a0d5ed349077a1fb29965cf127cdda3c315c8377dea20d045b960e088613223c64c87fbcfe6a70fe28ad8c5354ae8402b4f20060bc5c2c2432581340360cb0887bb05b046369c81b497fb3213d9d2084ca18042f19094d880256d212618a0a01d6d5523b8020a18022e0c0e3e1080a4058f7c83e8c202004 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x5f0a97235b60972fb8e764f7bfc27b530e2a4d214ac67f509281782b4a61814849439d86491317495b07492f540bc6e61a591ab579df15791070f9d56d7df640679d2deea58e372b7f22c9fefbc50309b08abb559902616d19aabb6299b1aee45bf0a2da456ebf2e56c50f31c7ab1998abc205ee21ef878d6bce8311583319e04910d06352ec0b6795ff4d36f9255e1828d07b463008da0285dcdcc44bd1ef042c9c8f29b66068001565198c470d0170bfc7288439b7063780ee05f6789687a850ea2b2951f9d9a7e882a6b9856fd4e643490343da539c845037e30b1ae6a9ec25f0ef4fe0881240c052edc78e0160980f6a3c94c09a02201872b8179601e108 := by decide
  have h01 : checkChunk [5, 380, 406, 532, 593, 672, 796, 986, 1036, 1208, 1222, 1284, 1934, 2129, 2282, 2298, 2344, 2664, 2738, 2912, 3192, 3242, 3506, 3611, 3640, 3949, 4066] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x957e1494b7a7e8ff48784e124c923d1d1367f43acf90f304ebf9111f8007b4c3d45b2184c92884b607a2bf0b1a0721e94eb3831d19603e64626b9e39d83acc811679a429080c0d0fe0d8413c05d448b04daa11caad0cb5039a883a03be789ec2412ef84458c2e6fc03766f6e6a95a4276780a46d735450b6fd210cc8ef37be45bd814fb97f2806e262acb26fd813fd842c960233688fe9895f0dba5d7c2fc087808f04ef2726c7c35ad30290a4e7ad0e34bdd5d6c9a8621e45831a4344a2da860e801686f0c7831b40d347f9f0603f70947d2ea47fffa5eda73ec1f782d29602f157962811c1c60ad2d6fed1c2160982fe66c38a1901c00c2a7f03c0421a08c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_13_0, by rw [hx1]; exact chunk_13_1⟩
  have h23 : checkChunk [5, 380, 406, 532, 593, 672, 796, 986, 1036, 1208, 1222, 1284, 1934, 2129, 2282, 2298, 2344, 2664, 2738, 2912, 3192, 3242, 3506, 3611, 3640, 3949, 4066] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x6ad7b6642b17f2bbabba1bc119d2f13dd12275ffb6e1d155d95ba49fdff3e088211827c5148d32dc869fed6a6cf9743cbd497c90f35c3fef99cf8ad8302be98861007ec66599f2d290f7392316500502e50e421a311f0400b2c22150539520845800447f8086bad753ca0d754fcec1cfe39f5eaab49ef7df1114c498df80e90c009a948efd0c1630a0d5ed349077a1fb29965cf127cdda3c315c8377dea20d045b960e088613223c64c87fbcfe6a70fe28ad8c5354ae8402b4f20060bc5c2c2432581340360cb0887bb05b046369c81b497fb3213d9d2084ca18042f19094d880256d212618a0a01d6d5523b8020a18022e0c0e3e1080a4058f7c83e8c202004 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_13_2, by rw [hx2]; exact chunk_13_3⟩
  change checkChunk [5, 380, 406, 532, 593, 672, 796, 986, 1036, 1208, 1222, 1284, 1934, 2129, 2282, 2298, 2344, 2664, 2738, 2912, 3192, 3242, 3506, 3611, 3640, 3949, 4066] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x957e1494b7a7e8ff48784e124c923d1d1367f43acf90f304ebf9111f8007b4c3d45b2184c92884b607a2bf0b1a0721e94eb3831d19603e64626b9e39d83acc811679a429080c0d0fe0d8413c05d448b04daa11caad0cb5039a883a03be789ec2412ef84458c2e6fc03766f6e6a95a4276780a46d735450b6fd210cc8ef37be45bd814fb97f2806e262acb26fd813fd842c960233688fe9895f0dba5d7c2fc087808f04ef2726c7c35ad30290a4e7ad0e34bdd5d6c9a8621e45831a4344a2da860e801686f0c7831b40d347f9f0603f70947d2ea47fffa5eda73ec1f782d29602f157962811c1c60ad2d6fed1c2160982fe66c38a1901c00c2a7f03c0421a08c = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_13_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (5, 0xe712a37a00, [0, 5, 6, 14, 78, 8, 60, 20, 38, 9, 23, 13, 33], [0, 5, 6, 14, 78, 8, 60, 20, 38, 9, 23, 13, 33], [0, 5, 6, 14, 78, 8, 60, 20, 38, 9, 23, 13, 33]),
  (380, 0xad10d343e8, [0, 4, 7, 9, 59, 63, 73], [0, 4, 7, 9, 59, 63, 73], [0, 4, 7, 9, 59, 63, 73]),
  (406, 0x440b4e98, [0, 4, 6, 34, 51, 68, 17], [0, 4, 6, 34, 51, 68, 17], [0, 4, 6, 34, 51, 68, 17]),
  (532, 0x46ce5b4284, [0, 3, 8, 33, 61, 9, 59, 63, 73], [0, 3, 8, 33, 61, 9, 59, 63, 73], [0, 3, 8, 33, 61, 9, 59, 63, 73]),
  (593, 0xc422db60a4, [0, 4, 5, 17, 68, 54, 58, 80], [0, 4, 5, 17, 68, 54, 58, 80], [0, 4, 5, 17, 68, 54, 58, 80]),
  (672, 0x5743535854, [0, 3, 5, 9, 63, 7, 67, 44, 46, 70, 76, 22, 34], [0, 3, 5, 9, 63, 7, 67, 34, 76, 46, 47, 10], [0, 3, 5, 9, 63, 7, 67, 44, 76, 34, 47, 46, 10]),
  (796, 0xc5468f438c, [0, 9, 59, 63, 73], [0, 9, 59, 63, 73], [0, 9, 59, 63, 73]),
  (986, 0xf5b73b4dbc, [0, 2, 4, 15, 44, 77, 10, 58, 41, 24, 75], [0, 2, 4, 15, 44, 77, 10, 24, 75, 41, 58], [0, 2, 4, 15, 44, 77, 10, 36, 41, 58, 75, 24]),
  (1036, 0x8443934302, [0, 4, 7, 9, 59, 63, 73], [0, 4, 7, 9, 59, 63, 73], [0, 4, 7, 9, 59, 63, 73]),
  (1208, 0x95ce9b59d2, [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50]),
  (1222, 0xf38f875e32, [0, 8, 9, 25, 59, 54, 65, 10, 19, 45, 23, 33], [0, 8, 9, 25, 59, 73, 10, 19, 23, 35, 45, 16, 17], [0, 8, 9, 25, 59, 73, 10, 19, 45, 23, 33, 54]),
  (1284, 0x7cb47420a, [0, 3, 9, 59, 63, 73], [0, 3, 9, 59, 63, 73], [0, 3, 9, 59, 63, 73]),
  (1934, 0xc2c9c34f1e, [0, 9, 59, 10, 14, 67, 74, 79, 34, 68, 11, 18], [0, 9, 59, 10, 14, 67, 74, 79, 34, 68, 11, 18], [0, 9, 59, 10, 14, 67, 74, 79, 34, 68, 11, 18]),
  (2129, 0x17943768a1, [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50]),
  (2282, 0xa9d2874d71, [0, 1, 2, 10, 4, 82, 6, 59, 24, 58, 75, 7], [0, 1, 2, 74, 4, 17, 20, 32, 58, 7, 9, 75], [0, 1, 2, 10, 4, 82, 24, 29, 7, 47, 50, 20, 75]),
  (2298, 0x7ce22b5df1, [0, 10, 12, 15, 51, 34, 20, 37, 36, 33, 58, 40], [0, 10, 12, 15, 51, 34, 20, 36, 37, 66, 82], [0, 10, 12, 43, 20, 29, 27, 66, 36, 37, 82]),
  (2344, 0x5d96475149, [0, 2, 9, 59, 63, 73], [0, 2, 9, 59, 63, 73], [0, 2, 9, 59, 63, 73]),
  (2664, 0x6f23e74965, [0, 7, 10, 30, 13, 47, 74, 15, 53, 65, 37, 66, 27], [0, 7, 10, 74, 47, 46, 81, 30, 15, 37, 17, 36, 16], [0, 7, 10, 30, 15, 19, 17, 36, 53, 66, 37, 59]),
  (2738, 0xcddf5f44d5, [0, 6, 7, 37, 36, 52, 13, 28, 9, 18, 34, 17, 68], [0, 6, 7, 28, 9, 73, 10, 51, 83, 68, 17], [0, 6, 7, 28, 9, 73, 10, 51, 83, 68, 17]),
  (2912, 0xecab33486d, [0, 4, 10, 82, 36, 37, 66], [0, 4, 10, 82, 36, 37, 66], [0, 4, 10, 82, 36, 37, 66]),
  (3192, 0xae5dcb41e3, [0, 1, 3, 41, 7, 58, 66, 50, 56, 57, 20, 12], [0, 1, 3, 18, 35, 70, 7, 9, 20, 23, 56, 24], [0, 1, 3, 18, 35, 70, 7, 58, 56, 57, 17, 20]),
  (3242, 0xf52974553, [0, 4, 9, 15, 73, 10, 53, 82, 66, 83, 64], [0, 4, 9, 15, 73, 10, 53, 82, 66, 83, 64], [0, 4, 9, 15, 73, 10, 53, 82, 66, 83, 64]),
  (3506, 0x59eaef54db, [0, 1, 4, 6, 10, 82, 59, 13, 83, 21, 65], [0, 1, 4, 6, 10, 82, 59, 65, 21, 13, 83], [0, 1, 4, 6, 10, 82, 59, 58, 21, 65, 13, 83]),
  (3611, 0x2efd8f6d87, [0, 1, 4, 7, 9, 15, 60, 26, 43, 77], [0, 1, 4, 7, 9, 15, 60, 26, 43, 77], [0, 1, 4, 7, 9, 15, 60, 26, 43, 77]),
  (3640, 0x1c935b51c7, [0, 4, 7, 9, 15, 20, 63, 59, 73], [0, 4, 7, 9, 15, 20, 63, 59, 73], [0, 4, 7, 9, 15, 20, 63, 59, 73]),
  (3949, 0xcb34476b6f, [0, 1, 2, 10, 4, 9, 57, 68, 80, 58, 54], [0, 1, 2, 54, 4, 9, 80, 58, 68], [0, 1, 2, 10, 4, 9, 57, 63, 80, 68, 54, 58]),
  (4066, 0x3e14d3547f, [0, 1, 4, 8, 9, 17, 57, 13, 44, 35, 23], [0, 1, 4, 8, 9, 13, 23, 44, 35], [0, 1, 4, 18, 35, 39, 8, 61, 9, 13, 23, 44]),
]
private theorem chunk_13_hits_killed :
    ([5, 380, 406, 532, 593, 672, 796, 986, 1036, 1208, 1222, 1284, 1934, 2129, 2282, 2298, 2344, 2664, 2738, 2912, 3192, 3242, 3506, 3611, 3640, 3949, 4066]).all (fun idx12 =>
      chunk_13_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x8ecc1f4000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((13 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x8ecc1f4000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 13 = 13 from rfl, baseQ_eq_13]
  have hseq : evalSliceS ((13 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x957e1494b7a7e8ff48784e124c923d1d1367f43acf90f304ebf9111f8007b4c3d45b2184c92884b607a2bf0b1a0721e94eb3831d19603e64626b9e39d83acc811679a429080c0d0fe0d8413c05d448b04daa11caad0cb5039a883a03be789ec2412ef84458c2e6fc03766f6e6a95a4276780a46d735450b6fd210cc8ef37be45bd814fb97f2806e262acb26fd813fd842c960233688fe9895f0dba5d7c2fc087808f04ef2726c7c35ad30290a4e7ad0e34bdd5d6c9a8621e45831a4344a2da860e801686f0c7831b40d347f9f0603f70947d2ea47fffa5eda73ec1f782d29602f157962811c1c60ad2d6fed1c2160982fe66c38a1901c00c2a7f03c0421a08c := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 13 = 13 from rfl, baseS_eq_13]
  have hcc := checkChunk_spec [5, 380, 406, 532, 593, 672, 796, 986, 1036, 1208, 1222, 1284, 1934, 2129, 2282, 2298, 2344, 2664, 2738, 2912, 3192, 3242, 3506, 3611, 3640, 3949, 4066] S_INNER 0 0x957e1494b7a7e8ff48784e124c923d1d1367f43acf90f304ebf9111f8007b4c3d45b2184c92884b607a2bf0b1a0721e94eb3831d19603e64626b9e39d83acc811679a429080c0d0fe0d8413c05d448b04daa11caad0cb5039a883a03be789ec2412ef84458c2e6fc03766f6e6a95a4276780a46d735450b6fd210cc8ef37be45bd814fb97f2806e262acb26fd813fd842c960233688fe9895f0dba5d7c2fc087808f04ef2726c7c35ad30290a4e7ad0e34bdd5d6c9a8621e45831a4344a2da860e801686f0c7831b40d347f9f0603f70947d2ea47fffa5eda73ec1f782d29602f157962811c1c60ad2d6fed1c2160982fe66c38a1901c00c2a7f03c0421a08c chunk_13 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((13 <<< 12) ||| idx12)) (evalSliceS ((13 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([5, 380, 406, 532, 593, 672, 796, 986, 1036, 1208, 1222, 1284, 1934, 2129, 2282, 2298, 2344, 2664, 2738, 2912, 3192, 3242, 3506, 3611, 3640, 3949, 4066] : List Nat) := by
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

private theorem baseQ_eq_14 : evalListXor B_OUTER.reverse 14 0 = 0x41a1678000 := by decide
private theorem baseS_eq_14 : evalListXor S_OUTER.reverse 14 0 = 0x4aa43ac6b966e7a446405d9eb6200ad2cc674007dc2eaead58b8cfcff4e2208042333b615c600808663220800c902c79ce05e5ec0138af726c04468c1e602b8018204b952360eb7ce915ef5bfff5607754f8d21b72bb3248b0eebd5c7699dca458450a41d0e294c92222ed0480aec11cc65d0ab5a45b86dd9906e9804f92372018c85a88c7628006bab0a6a4505b85f385f6021103799054b15ab975c7a20f08138f8457d2f26874d10076537d19198d6beb865b111cec93905a882ebe4c242812301006367a4d1233005f4640fe5a182767db323c1c1129060c0329311d0d8857d292124110042096df2281124180165f2c043c410a0060195785950c612004 := by decide
private theorem chunk_14_0 : checkChunk [27, 114, 346, 462, 591, 2006, 2375, 2556, 2758, 2794, 3314, 3507, 3542, 3955] S_INNER_10 0 0x4aa43ac6b966e7a446405d9eb6200ad2cc674007dc2eaead58b8cfcff4e2208042333b615c600808663220800c902c79ce05e5ec0138af726c04468c1e602b8018204b952360eb7ce915ef5bfff5607754f8d21b72bb3248b0eebd5c7699dca458450a41d0e294c92222ed0480aec11cc65d0ab5a45b86dd9906e9804f92372018c85a88c7628006bab0a6a4505b85f385f6021103799054b15ab975c7a20f08138f8457d2f26874d10076537d19198d6beb865b111cec93905a882ebe4c242812301006367a4d1233005f4640fe5a182767db323c1c1129060c0329311d0d8857d292124110042096df2281124180165f2c043c410a0060195785950c612004 = true := by decide
private theorem chunk_14_1 : checkChunk [27, 114, 346, 462, 591, 2006, 2375, 2556, 2758, 2794, 3314, 3507, 3542, 3955] S_INNER_10 1 0x7f791b81c9118230551d22a8103080bc136f78d9200900a81362137b617041402a68812201fe2d9dbbaa84c534629ea3691583c98bbb85e4e5bb3581433634481ebd18bde3772e8506c01f861260667c017c2b54daa657251b86276ebcbd52c45bb5ece4150a9130272def4008cb194b8e0051f1312af68fe3dcae09c821c7cc51421e6568829d518f9a06a639097a1084b025a614bc906a05dae6c652d1ed0864850576e2812248a0ad1063c47e6803fc81228c7c056ea6a4468db87a868fa47082286f518f243da032a2fba6f846e52d516b50dbd2ad299c23e40d32f2e9ec7074af4fc0121c6180589d7d1c60410e72a6f84b6098080059d2f5bc1640e108 = true := by decide
private theorem chunk_14_2 : checkChunk [27, 114, 346, 462, 591, 2006, 2375, 2556, 2758, 2794, 3314, 3507, 3542, 3955] S_INNER_10 2 0x29246debd90b6b90197dc2be8b3bd83ecc734abbc63670c8cf5cfa41d311bb445e6eaebc047fb29f80d7e61ad1c92a5be7a7a14d23f2937bb3ed75b7b3c86ec06847af11d679d97e87ef526b29f821feb52c311de974fd183b841fac1eeb75cc2457a1ba15e80071b1df868729c95a9153ba5e59c7f03409e7c03dd41ee1a5c8438adafdad9c16583c4f80b63dad1bd0eea93ec3123cb4f015f6e1a7cec2fe0430117a11a6932634806539c6893d13a3a00dd7552928eeb0c0f0b9ea365a25a44080022e6f7a85abfcbd303dbc9191f4675fbaf9467ecbf31667eb19503969607a913962a1861241ed271f578e40410e522aa8e7019216208307bd978460a08c = true := by decide
private theorem chunk_14_3 : checkChunk [27, 114, 346, 462, 591, 2006, 2375, 2556, 2758, 2794, 3314, 3507, 3542, 3955] S_INNER_10 3 0x1cf94caca97c0e040a20bd882d2b5250137b72653a11decd848626f54683da84363514ff59e1970a5d4f425fe93b988140b7c768a971b9ed3a5206baee9e71086edafc39166e1c87683aa2b6c46d27f5e0a8c8524169987590ec859ed4cffbac27a7471fd0000588b4d084c3a1ac82c61be7051d5281445b9d1a7a5d995255240a009e10027c0b0f096520b454ffe433efef197405f9b4cea176be145bb11c04471bfb3096e06c08f1c85ff6305a622d3767738244316c85f4ecbc7cf2908e2822323a47088fec846f8fcd805a978d096d690a9ba1b077f38c480c3d53d68d045d37043f20840a00fba0a0ab806180167fa0549020001e40c382cdbe9e416180 = true := by decide
theorem chunk_14 : checkChunk [27, 114, 346, 462, 591, 2006, 2375, 2556, 2758, 2794, 3314, 3507, 3542, 3955] S_INNER 0 0x4aa43ac6b966e7a446405d9eb6200ad2cc674007dc2eaead58b8cfcff4e2208042333b615c600808663220800c902c79ce05e5ec0138af726c04468c1e602b8018204b952360eb7ce915ef5bfff5607754f8d21b72bb3248b0eebd5c7699dca458450a41d0e294c92222ed0480aec11cc65d0ab5a45b86dd9906e9804f92372018c85a88c7628006bab0a6a4505b85f385f6021103799054b15ab975c7a20f08138f8457d2f26874d10076537d19198d6beb865b111cec93905a882ebe4c242812301006367a4d1233005f4640fe5a182767db323c1c1129060c0329311d0d8857d292124110042096df2281124180165f2c043c410a0060195785950c612004 = true := by
  have hx0 : (0x4aa43ac6b966e7a446405d9eb6200ad2cc674007dc2eaead58b8cfcff4e2208042333b615c600808663220800c902c79ce05e5ec0138af726c04468c1e602b8018204b952360eb7ce915ef5bfff5607754f8d21b72bb3248b0eebd5c7699dca458450a41d0e294c92222ed0480aec11cc65d0ab5a45b86dd9906e9804f92372018c85a88c7628006bab0a6a4505b85f385f6021103799054b15ab975c7a20f08138f8457d2f26874d10076537d19198d6beb865b111cec93905a882ebe4c242812301006367a4d1233005f4640fe5a182767db323c1c1129060c0329311d0d8857d292124110042096df2281124180165f2c043c410a0060195785950c612004 ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x29246debd90b6b90197dc2be8b3bd83ecc734abbc63670c8cf5cfa41d311bb445e6eaebc047fb29f80d7e61ad1c92a5be7a7a14d23f2937bb3ed75b7b3c86ec06847af11d679d97e87ef526b29f821feb52c311de974fd183b841fac1eeb75cc2457a1ba15e80071b1df868729c95a9153ba5e59c7f03409e7c03dd41ee1a5c8438adafdad9c16583c4f80b63dad1bd0eea93ec3123cb4f015f6e1a7cec2fe0430117a11a6932634806539c6893d13a3a00dd7552928eeb0c0f0b9ea365a25a44080022e6f7a85abfcbd303dbc9191f4675fbaf9467ecbf31667eb19503969607a913962a1861241ed271f578e40410e522aa8e7019216208307bd978460a08c := by decide
  have hx1 : (0x4aa43ac6b966e7a446405d9eb6200ad2cc674007dc2eaead58b8cfcff4e2208042333b615c600808663220800c902c79ce05e5ec0138af726c04468c1e602b8018204b952360eb7ce915ef5bfff5607754f8d21b72bb3248b0eebd5c7699dca458450a41d0e294c92222ed0480aec11cc65d0ab5a45b86dd9906e9804f92372018c85a88c7628006bab0a6a4505b85f385f6021103799054b15ab975c7a20f08138f8457d2f26874d10076537d19198d6beb865b111cec93905a882ebe4c242812301006367a4d1233005f4640fe5a182767db323c1c1129060c0329311d0d8857d292124110042096df2281124180165f2c043c410a0060195785950c612004 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x7f791b81c9118230551d22a8103080bc136f78d9200900a81362137b617041402a68812201fe2d9dbbaa84c534629ea3691583c98bbb85e4e5bb3581433634481ebd18bde3772e8506c01f861260667c017c2b54daa657251b86276ebcbd52c45bb5ece4150a9130272def4008cb194b8e0051f1312af68fe3dcae09c821c7cc51421e6568829d518f9a06a639097a1084b025a614bc906a05dae6c652d1ed0864850576e2812248a0ad1063c47e6803fc81228c7c056ea6a4468db87a868fa47082286f518f243da032a2fba6f846e52d516b50dbd2ad299c23e40d32f2e9ec7074af4fc0121c6180589d7d1c60410e72a6f84b6098080059d2f5bc1640e108 := by decide
  have hx2 : (0x29246debd90b6b90197dc2be8b3bd83ecc734abbc63670c8cf5cfa41d311bb445e6eaebc047fb29f80d7e61ad1c92a5be7a7a14d23f2937bb3ed75b7b3c86ec06847af11d679d97e87ef526b29f821feb52c311de974fd183b841fac1eeb75cc2457a1ba15e80071b1df868729c95a9153ba5e59c7f03409e7c03dd41ee1a5c8438adafdad9c16583c4f80b63dad1bd0eea93ec3123cb4f015f6e1a7cec2fe0430117a11a6932634806539c6893d13a3a00dd7552928eeb0c0f0b9ea365a25a44080022e6f7a85abfcbd303dbc9191f4675fbaf9467ecbf31667eb19503969607a913962a1861241ed271f578e40410e522aa8e7019216208307bd978460a08c ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x1cf94caca97c0e040a20bd882d2b5250137b72653a11decd848626f54683da84363514ff59e1970a5d4f425fe93b988140b7c768a971b9ed3a5206baee9e71086edafc39166e1c87683aa2b6c46d27f5e0a8c8524169987590ec859ed4cffbac27a7471fd0000588b4d084c3a1ac82c61be7051d5281445b9d1a7a5d995255240a009e10027c0b0f096520b454ffe433efef197405f9b4cea176be145bb11c04471bfb3096e06c08f1c85ff6305a622d3767738244316c85f4ecbc7cf2908e2822323a47088fec846f8fcd805a978d096d690a9ba1b077f38c480c3d53d68d045d37043f20840a00fba0a0ab806180167fa0549020001e40c382cdbe9e416180 := by decide
  have h01 : checkChunk [27, 114, 346, 462, 591, 2006, 2375, 2556, 2758, 2794, 3314, 3507, 3542, 3955] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x4aa43ac6b966e7a446405d9eb6200ad2cc674007dc2eaead58b8cfcff4e2208042333b615c600808663220800c902c79ce05e5ec0138af726c04468c1e602b8018204b952360eb7ce915ef5bfff5607754f8d21b72bb3248b0eebd5c7699dca458450a41d0e294c92222ed0480aec11cc65d0ab5a45b86dd9906e9804f92372018c85a88c7628006bab0a6a4505b85f385f6021103799054b15ab975c7a20f08138f8457d2f26874d10076537d19198d6beb865b111cec93905a882ebe4c242812301006367a4d1233005f4640fe5a182767db323c1c1129060c0329311d0d8857d292124110042096df2281124180165f2c043c410a0060195785950c612004 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_14_0, by rw [hx1]; exact chunk_14_1⟩
  have h23 : checkChunk [27, 114, 346, 462, 591, 2006, 2375, 2556, 2758, 2794, 3314, 3507, 3542, 3955] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x29246debd90b6b90197dc2be8b3bd83ecc734abbc63670c8cf5cfa41d311bb445e6eaebc047fb29f80d7e61ad1c92a5be7a7a14d23f2937bb3ed75b7b3c86ec06847af11d679d97e87ef526b29f821feb52c311de974fd183b841fac1eeb75cc2457a1ba15e80071b1df868729c95a9153ba5e59c7f03409e7c03dd41ee1a5c8438adafdad9c16583c4f80b63dad1bd0eea93ec3123cb4f015f6e1a7cec2fe0430117a11a6932634806539c6893d13a3a00dd7552928eeb0c0f0b9ea365a25a44080022e6f7a85abfcbd303dbc9191f4675fbaf9467ecbf31667eb19503969607a913962a1861241ed271f578e40410e522aa8e7019216208307bd978460a08c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_14_2, by rw [hx2]; exact chunk_14_3⟩
  change checkChunk [27, 114, 346, 462, 591, 2006, 2375, 2556, 2758, 2794, 3314, 3507, 3542, 3955] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x4aa43ac6b966e7a446405d9eb6200ad2cc674007dc2eaead58b8cfcff4e2208042333b615c600808663220800c902c79ce05e5ec0138af726c04468c1e602b8018204b952360eb7ce915ef5bfff5607754f8d21b72bb3248b0eebd5c7699dca458450a41d0e294c92222ed0480aec11cc65d0ab5a45b86dd9906e9804f92372018c85a88c7628006bab0a6a4505b85f385f6021103799054b15ab975c7a20f08138f8457d2f26874d10076537d19198d6beb865b111cec93905a882ebe4c242812301006367a4d1233005f4640fe5a182767db323c1c1129060c0329311d0d8857d292124110042096df2281124180165f2c043c410a0060195785950c612004 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_14_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (27, 0x7f9437b580, [0, 1, 3, 33, 61, 5, 31, 50, 43, 78, 16, 27, 10], [0, 1, 3, 33, 61, 5, 31, 50, 43, 27, 10, 44, 47], [0, 1, 3, 33, 61, 5, 31, 50, 77, 78, 27, 60]),
  (114, 0x60dddb94e0, [0, 4, 7, 9, 15, 20, 63, 59, 73], [0, 4, 7, 9, 15, 20, 63, 59, 73], [0, 4, 7, 9, 15, 20, 63, 59, 73]),
  (346, 0x39cdc385a8, [0, 1, 2, 47, 3, 15, 25, 58, 66, 43], [0, 1, 2, 47, 10, 76, 3, 78, 58, 17, 43, 25, 9], [0, 1, 2, 47, 10, 76, 3, 25, 34, 29, 58, 15]),
  (462, 0xf2d8078f38, [0, 3, 5, 9, 63, 6, 48, 14, 68, 64, 78], [0, 3, 5, 9, 63, 6, 48, 14, 68, 64, 78], [0, 3, 5, 9, 63, 6, 48, 14, 68, 64, 78]),
  (591, 0x5ca44faf24, [0, 1, 5, 25, 9, 63, 61, 18, 77, 43, 80, 32, 12], [0, 1, 5, 25, 9, 63, 14, 77, 52, 17, 32, 10, 43, 18], [0, 1, 5, 32, 9, 63, 68, 78, 17, 31, 61, 80, 51]),
  (2006, 0x3055cf8ebe, [0, 4, 5, 51, 68, 64, 80, 54, 58], [0, 4, 5, 51, 68, 64, 80, 54, 58], [0, 4, 5, 51, 68, 64, 80, 54, 58]),
  (2375, 0xc9a77a629, [0, 2, 3, 29, 40, 5, 41, 42, 71], [0, 2, 3, 29, 40, 5, 41, 42, 71], [0, 2, 3, 29, 40, 5, 41, 42, 71]),
  (2556, 0xb2dcc783f9, [0, 2, 6, 36, 52, 55, 7], [0, 2, 6, 36, 52, 55, 7], [0, 2, 6, 36, 52, 55, 7]),
  (2758, 0xa2e63f8635, [0, 5, 7, 24, 58, 9, 14, 20, 67], [0, 5, 7, 24, 58, 9, 14, 20, 67], [0, 5, 7, 24, 58, 9, 14, 20, 67]),
  (2794, 0x3f43538575, [0, 2, 4, 9, 63, 23, 5, 8, 30, 58, 10, 32, 80], [0, 2, 4, 9, 63, 23, 5, 8, 30, 68, 50, 58], [0, 2, 4, 9, 63, 5, 8, 30, 58, 68, 50, 35]),
  (3314, 0xfdce9b84f3, [0, 1, 5, 25, 58, 7, 24, 50, 28, 14, 47, 78, 75], [0, 1, 5, 25, 58, 7, 24, 50, 28, 14, 68, 78, 27], [0, 1, 5, 25, 58, 7, 24, 50, 28, 14, 68, 78, 27]),
  (3507, 0xbb976fb4db, [0, 1, 2, 47, 79, 4, 15, 44, 58, 66, 25, 20], [0, 1, 2, 47, 79, 10, 4, 15, 29, 66, 25, 43], [0, 1, 2, 47, 79, 10, 4, 15, 29, 25, 58, 43]),
  (3542, 0xe3e32386bb, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
  (3955, 0x53b2d3a4ef, [0, 5, 7, 41, 9, 63, 67, 44, 46, 10, 17, 29, 21], [0, 5, 7, 42, 71, 13, 9, 23, 46, 51, 80, 29], [0, 5, 7, 41, 9, 63, 67, 44, 80, 29, 12, 46]),
]
private theorem chunk_14_hits_killed :
    ([27, 114, 346, 462, 591, 2006, 2375, 2556, 2758, 2794, 3314, 3507, 3542, 3955]).all (fun idx12 =>
      chunk_14_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x41a1678000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((14 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x41a1678000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 14 = 14 from rfl, baseQ_eq_14]
  have hseq : evalSliceS ((14 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x4aa43ac6b966e7a446405d9eb6200ad2cc674007dc2eaead58b8cfcff4e2208042333b615c600808663220800c902c79ce05e5ec0138af726c04468c1e602b8018204b952360eb7ce915ef5bfff5607754f8d21b72bb3248b0eebd5c7699dca458450a41d0e294c92222ed0480aec11cc65d0ab5a45b86dd9906e9804f92372018c85a88c7628006bab0a6a4505b85f385f6021103799054b15ab975c7a20f08138f8457d2f26874d10076537d19198d6beb865b111cec93905a882ebe4c242812301006367a4d1233005f4640fe5a182767db323c1c1129060c0329311d0d8857d292124110042096df2281124180165f2c043c410a0060195785950c612004 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 14 = 14 from rfl, baseS_eq_14]
  have hcc := checkChunk_spec [27, 114, 346, 462, 591, 2006, 2375, 2556, 2758, 2794, 3314, 3507, 3542, 3955] S_INNER 0 0x4aa43ac6b966e7a446405d9eb6200ad2cc674007dc2eaead58b8cfcff4e2208042333b615c600808663220800c902c79ce05e5ec0138af726c04468c1e602b8018204b952360eb7ce915ef5bfff5607754f8d21b72bb3248b0eebd5c7699dca458450a41d0e294c92222ed0480aec11cc65d0ab5a45b86dd9906e9804f92372018c85a88c7628006bab0a6a4505b85f385f6021103799054b15ab975c7a20f08138f8457d2f26874d10076537d19198d6beb865b111cec93905a882ebe4c242812301006367a4d1233005f4640fe5a182767db323c1c1129060c0329311d0d8857d292124110042096df2281124180165f2c043c410a0060195785950c612004 chunk_14 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((14 <<< 12) ||| idx12)) (evalSliceS ((14 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([27, 114, 346, 462, 591, 2006, 2375, 2556, 2758, 2794, 3314, 3507, 3542, 3955] : List Nat) := by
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

private theorem baseQ_eq_15 : evalListXor B_OUTER.reverse 15 0 = 0x56b1ebc000 := by decide
private theorem baseS_eq_15 : evalListXor S_OUTER.reverse 15 0 = 0x26468b85ba8f6a2b9aef4ffe077229492deb57cf11c6211856c37e484a35dae85bab89e4106b30ddc5577d285eac1a4533cedb4c512c8c9ae7612cd7b2e9a2c0054a955132794b2a734242682bb062f4412ac01b81602f3a63441e1349e3f70c2446e0b255e80ab0334dc26965489814c1aa06771b7432324d122d2482fb4eec40037f1e888c02491e7f69b63952fa39eb8930863470886e674098a99870d0080c67897070032419f02d0f93035a6025806272445414eac460a4bc01e6828ba42030fbef49fa34b1a1b0b9fbfd7f5edf6d61592bebf2bdacb9c608329276a0045dc4c44c00021a6012805f6e9e61e1967fefd4cd80920e4049807dfa90410100 := by decide
private theorem chunk_15_0 : checkChunk [115, 286, 846, 908, 916, 1871, 1888, 2146, 2216, 2307, 2410, 2526, 2721, 2800, 2850, 2903, 3064, 3386, 3568, 3706, 3954, 4008, 4038] S_INNER_10 0 0x26468b85ba8f6a2b9aef4ffe077229492deb57cf11c6211856c37e484a35dae85bab89e4106b30ddc5577d285eac1a4533cedb4c512c8c9ae7612cd7b2e9a2c0054a955132794b2a734242682bb062f4412ac01b81602f3a63441e1349e3f70c2446e0b255e80ab0334dc26965489814c1aa06771b7432324d122d2482fb4eec40037f1e888c02491e7f69b63952fa39eb8930863470886e674098a99870d0080c67897070032419f02d0f93035a6025806272445414eac460a4bc01e6828ba42030fbef49fa34b1a1b0b9fbfd7f5edf6d61592bebf2bdacb9c608329276a0045dc4c44c00021a6012805f6e9e61e1967fefd4cd80920e4049807dfa90410100 = true := by decide
private theorem chunk_15_1 : checkChunk [115, 286, 846, 908, 916, 1871, 1888, 2146, 2216, 2307, 2410, 2526, 2721, 2800, 2850, 2903, 3064, 3386, 3568, 3706, 3954, 4008, 4038] S_INNER_10 1 0x139baac2caf80fbf89b230c8a162a327f2e36f11ede18f1d1d19a2fcdfa7bb2833f033a74df5154818cfd96d665ea89f94debd69dbafa60c6ede5fdaefbfbd0803d7c679f26e8ed39c97b2b5c62564ff14ae3954297d4a57c82c842183c7796c27b6061790000f493642c02ded2d404389f75d338e05426037c86aad0548be0009893bf3276c1f1e2b55c9b4500005daeacf173123b58850d3c0c71a0d0332087b6d085140706e25818069a3ba3d11ab1708d693390d68f154b8b997224820284282c3862e0f5d9e328244461b7942226757e9490c3c01ac23e9ef16919944607a62f911810002210407e0929040208e526528baa100062009050dd38a60c00c = true := by decide
private theorem chunk_15_2 : checkChunk [115, 286, 846, 908, 916, 1871, 1888, 2146, 2216, 2307, 2410, 2526, 2721, 2800, 2850, 2903, 3064, 3386, 3568, 3706, 3954, 4008, 4038] S_INNER_10 2 0x45c6dca8dae2e61fc5d2d0de3a69fba52dff5d730bdeff7dc1274bc66dc6412c47f61c3948748a4a23b2bbb283f51c671a6c9fed73e6b09338881fec1f41e780752d71d5c76079281db8ff58fdbd237da0fe231d1aafe06ae82ebce321915e6458544b4990e29e08a0b0a9eacc2f0399544d529b78df80e633d4f970d388dc041b41ff6be272941798804fa454a4641a80d60c542535accac3ecc07b911021042ff9773604626a59a1484006f77e6a0b4b84234a6c20e8e7300e8dc56e948a287280e9c710fafc086e0dd680011095332d5938e091906776a9ade002f352c4ec70876f3ce0940c01697862b80260208e72e97816c00a1800d3d045f818408188 = true := by decide
private theorem chunk_15_3 : checkChunk [115, 286, 846, 908, 916, 1871, 1888, 2146, 2216, 2307, 2410, 2526, 2721, 2800, 2850, 2903, 3064, 3386, 3568, 3706, 3954, 4008, 4038] S_INNER_10 3 0x701bfdefaa95838bd68fafe89c7971cbf2f765adf7f951788afd9772f85420ec2fada67a15eaafdffe2a1ff7bb07aebdbd7cf9c8f9659a05b1376ce14217f84873b022fd0777bcd1f26d0f8510282576f57ada52b2b28507434626d1ebb5d0045ba4adec550a9bf1a5bfabae444adbce1c1009dfedaef0b4490ebef9543b2ce852cbbb864d928940adaaefa63df69bf981902be332f0acf4776c9fc80463c30458f3f61734112065d0e526364e191b85dcee879d01396ad204128853aa5e21a41032d1ae770f9527fd3f2b3de71689ce276f8882765edb7633820726f0bd208857215261619614407fffdd440c41e1965f638461e1981060935535d102614084 = true := by decide
theorem chunk_15 : checkChunk [115, 286, 846, 908, 916, 1871, 1888, 2146, 2216, 2307, 2410, 2526, 2721, 2800, 2850, 2903, 3064, 3386, 3568, 3706, 3954, 4008, 4038] S_INNER 0 0x26468b85ba8f6a2b9aef4ffe077229492deb57cf11c6211856c37e484a35dae85bab89e4106b30ddc5577d285eac1a4533cedb4c512c8c9ae7612cd7b2e9a2c0054a955132794b2a734242682bb062f4412ac01b81602f3a63441e1349e3f70c2446e0b255e80ab0334dc26965489814c1aa06771b7432324d122d2482fb4eec40037f1e888c02491e7f69b63952fa39eb8930863470886e674098a99870d0080c67897070032419f02d0f93035a6025806272445414eac460a4bc01e6828ba42030fbef49fa34b1a1b0b9fbfd7f5edf6d61592bebf2bdacb9c608329276a0045dc4c44c00021a6012805f6e9e61e1967fefd4cd80920e4049807dfa90410100 = true := by
  have hx0 : (0x26468b85ba8f6a2b9aef4ffe077229492deb57cf11c6211856c37e484a35dae85bab89e4106b30ddc5577d285eac1a4533cedb4c512c8c9ae7612cd7b2e9a2c0054a955132794b2a734242682bb062f4412ac01b81602f3a63441e1349e3f70c2446e0b255e80ab0334dc26965489814c1aa06771b7432324d122d2482fb4eec40037f1e888c02491e7f69b63952fa39eb8930863470886e674098a99870d0080c67897070032419f02d0f93035a6025806272445414eac460a4bc01e6828ba42030fbef49fa34b1a1b0b9fbfd7f5edf6d61592bebf2bdacb9c608329276a0045dc4c44c00021a6012805f6e9e61e1967fefd4cd80920e4049807dfa90410100 ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x45c6dca8dae2e61fc5d2d0de3a69fba52dff5d730bdeff7dc1274bc66dc6412c47f61c3948748a4a23b2bbb283f51c671a6c9fed73e6b09338881fec1f41e780752d71d5c76079281db8ff58fdbd237da0fe231d1aafe06ae82ebce321915e6458544b4990e29e08a0b0a9eacc2f0399544d529b78df80e633d4f970d388dc041b41ff6be272941798804fa454a4641a80d60c542535accac3ecc07b911021042ff9773604626a59a1484006f77e6a0b4b84234a6c20e8e7300e8dc56e948a287280e9c710fafc086e0dd680011095332d5938e091906776a9ade002f352c4ec70876f3ce0940c01697862b80260208e72e97816c00a1800d3d045f818408188 := by decide
  have hx1 : (0x26468b85ba8f6a2b9aef4ffe077229492deb57cf11c6211856c37e484a35dae85bab89e4106b30ddc5577d285eac1a4533cedb4c512c8c9ae7612cd7b2e9a2c0054a955132794b2a734242682bb062f4412ac01b81602f3a63441e1349e3f70c2446e0b255e80ab0334dc26965489814c1aa06771b7432324d122d2482fb4eec40037f1e888c02491e7f69b63952fa39eb8930863470886e674098a99870d0080c67897070032419f02d0f93035a6025806272445414eac460a4bc01e6828ba42030fbef49fa34b1a1b0b9fbfd7f5edf6d61592bebf2bdacb9c608329276a0045dc4c44c00021a6012805f6e9e61e1967fefd4cd80920e4049807dfa90410100 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x139baac2caf80fbf89b230c8a162a327f2e36f11ede18f1d1d19a2fcdfa7bb2833f033a74df5154818cfd96d665ea89f94debd69dbafa60c6ede5fdaefbfbd0803d7c679f26e8ed39c97b2b5c62564ff14ae3954297d4a57c82c842183c7796c27b6061790000f493642c02ded2d404389f75d338e05426037c86aad0548be0009893bf3276c1f1e2b55c9b4500005daeacf173123b58850d3c0c71a0d0332087b6d085140706e25818069a3ba3d11ab1708d693390d68f154b8b997224820284282c3862e0f5d9e328244461b7942226757e9490c3c01ac23e9ef16919944607a62f911810002210407e0929040208e526528baa100062009050dd38a60c00c := by decide
  have hx2 : (0x45c6dca8dae2e61fc5d2d0de3a69fba52dff5d730bdeff7dc1274bc66dc6412c47f61c3948748a4a23b2bbb283f51c671a6c9fed73e6b09338881fec1f41e780752d71d5c76079281db8ff58fdbd237da0fe231d1aafe06ae82ebce321915e6458544b4990e29e08a0b0a9eacc2f0399544d529b78df80e633d4f970d388dc041b41ff6be272941798804fa454a4641a80d60c542535accac3ecc07b911021042ff9773604626a59a1484006f77e6a0b4b84234a6c20e8e7300e8dc56e948a287280e9c710fafc086e0dd680011095332d5938e091906776a9ade002f352c4ec70876f3ce0940c01697862b80260208e72e97816c00a1800d3d045f818408188 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x701bfdefaa95838bd68fafe89c7971cbf2f765adf7f951788afd9772f85420ec2fada67a15eaafdffe2a1ff7bb07aebdbd7cf9c8f9659a05b1376ce14217f84873b022fd0777bcd1f26d0f8510282576f57ada52b2b28507434626d1ebb5d0045ba4adec550a9bf1a5bfabae444adbce1c1009dfedaef0b4490ebef9543b2ce852cbbb864d928940adaaefa63df69bf981902be332f0acf4776c9fc80463c30458f3f61734112065d0e526364e191b85dcee879d01396ad204128853aa5e21a41032d1ae770f9527fd3f2b3de71689ce276f8882765edb7633820726f0bd208857215261619614407fffdd440c41e1965f638461e1981060935535d102614084 := by decide
  have h01 : checkChunk [115, 286, 846, 908, 916, 1871, 1888, 2146, 2216, 2307, 2410, 2526, 2721, 2800, 2850, 2903, 3064, 3386, 3568, 3706, 3954, 4008, 4038] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x26468b85ba8f6a2b9aef4ffe077229492deb57cf11c6211856c37e484a35dae85bab89e4106b30ddc5577d285eac1a4533cedb4c512c8c9ae7612cd7b2e9a2c0054a955132794b2a734242682bb062f4412ac01b81602f3a63441e1349e3f70c2446e0b255e80ab0334dc26965489814c1aa06771b7432324d122d2482fb4eec40037f1e888c02491e7f69b63952fa39eb8930863470886e674098a99870d0080c67897070032419f02d0f93035a6025806272445414eac460a4bc01e6828ba42030fbef49fa34b1a1b0b9fbfd7f5edf6d61592bebf2bdacb9c608329276a0045dc4c44c00021a6012805f6e9e61e1967fefd4cd80920e4049807dfa90410100 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_15_0, by rw [hx1]; exact chunk_15_1⟩
  have h23 : checkChunk [115, 286, 846, 908, 916, 1871, 1888, 2146, 2216, 2307, 2410, 2526, 2721, 2800, 2850, 2903, 3064, 3386, 3568, 3706, 3954, 4008, 4038] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x45c6dca8dae2e61fc5d2d0de3a69fba52dff5d730bdeff7dc1274bc66dc6412c47f61c3948748a4a23b2bbb283f51c671a6c9fed73e6b09338881fec1f41e780752d71d5c76079281db8ff58fdbd237da0fe231d1aafe06ae82ebce321915e6458544b4990e29e08a0b0a9eacc2f0399544d529b78df80e633d4f970d388dc041b41ff6be272941798804fa454a4641a80d60c542535accac3ecc07b911021042ff9773604626a59a1484006f77e6a0b4b84234a6c20e8e7300e8dc56e948a287280e9c710fafc086e0dd680011095332d5938e091906776a9ade002f352c4ec70876f3ce0940c01697862b80260208e72e97816c00a1800d3d045f818408188 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_15_2, by rw [hx2]; exact chunk_15_3⟩
  change checkChunk [115, 286, 846, 908, 916, 1871, 1888, 2146, 2216, 2307, 2410, 2526, 2721, 2800, 2850, 2903, 3064, 3386, 3568, 3706, 3954, 4008, 4038] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x26468b85ba8f6a2b9aef4ffe077229492deb57cf11c6211856c37e484a35dae85bab89e4106b30ddc5577d285eac1a4533cedb4c512c8c9ae7612cd7b2e9a2c0054a955132794b2a734242682bb062f4412ac01b81602f3a63441e1349e3f70c2446e0b255e80ab0334dc26965489814c1aa06771b7432324d122d2482fb4eec40037f1e888c02491e7f69b63952fa39eb8930863470886e674098a99870d0080c67897070032419f02d0f93035a6025806272445414eac460a4bc01e6828ba42030fbef49fa34b1a1b0b9fbfd7f5edf6d61592bebf2bdacb9c608329276a0045dc4c44c00021a6012805f6e9e61e1967fefd4cd80920e4049807dfa90410100 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_15_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (115, 0x5addaff4e0, [0, 5, 6, 34, 51, 7, 45, 52, 24, 41, 33, 71], [0, 5, 6, 34, 51, 7, 45, 52, 24, 41, 33, 71], [0, 5, 6, 34, 51, 7, 45, 52, 24, 41, 33, 71]),
  (286, 0x812137c788, [0, 1, 2, 10, 3, 9, 62, 17, 21, 26, 43, 70, 46], [0, 1, 2, 10, 3, 17, 21, 46, 26, 62, 9, 18], [0, 1, 2, 72, 3, 18, 26, 70, 46]),
  (846, 0xe6df0bc72c, [0, 1, 3, 4, 7, 11, 55, 31, 73], [0, 1, 3, 4, 7, 27, 31, 55, 11, 73], [0, 1, 3, 4, 7, 10, 11, 31, 55, 73]),
  (908, 0x92e0fbd31c, [0, 4, 6, 51, 7, 10, 43, 38, 26, 60, 9, 77], [0, 4, 6, 34, 7, 38, 60, 26, 9, 77, 43], [0, 4, 6, 34, 7, 9, 18, 10, 43, 51, 60, 77, 8]),
  (916, 0x4423b3ca9c, [0, 2, 9, 62, 10, 17, 46, 19, 24, 53, 70, 18], [0, 2, 9, 62, 14, 67, 10, 19, 53, 36, 70], [0, 2, 9, 62, 14, 67, 10, 32, 70, 53, 19, 36]),
  (1871, 0x867ddff72e, [0, 3, 5, 9, 63, 8, 13, 84, 79, 52, 77], [0, 3, 5, 9, 63, 8, 13, 84, 79, 52, 77], [0, 3, 5, 9, 63, 8, 13, 84, 79, 52, 77]),
  (1888, 0xf32eabd86e, [0, 1, 2, 47, 79, 10, 76, 7, 46], [0, 1, 2, 47, 79, 10, 76, 7, 46], [0, 1, 2, 47, 79, 10, 76, 7, 46]),
  (2146, 0x28b7bbc461, [0, 3, 4, 18, 61, 70, 9, 58, 63, 59, 73], [0, 3, 4, 8, 9, 59, 63, 73], [0, 3, 4, 8, 9, 59, 63, 73]),
  (2216, 0x5f7bafd951, [0, 1, 6, 9, 8, 23, 25, 58, 43, 66], [0, 1, 6, 9, 8, 23, 65, 43, 26, 58, 13, 44], [0, 1, 6, 29, 8, 79, 10, 41, 43, 25, 58]),
  (2307, 0xb47683e409, [0, 2, 3, 4, 16, 20, 54, 47, 31, 46, 76, 39], [0, 2, 3, 4, 5, 41, 6, 31, 47, 55, 7, 76, 22], [0, 2, 3, 4, 6, 5, 41, 18, 46, 55, 7, 16, 76]),
  (2410, 0xab3f6fc569, [0, 9, 59, 63, 73], [0, 9, 59, 63, 73], [0, 9, 59, 63, 73]),
  (2526, 0xbab267dfb9, [0, 1, 5, 6, 7, 9, 63, 48, 35, 44, 47, 70, 10], [0, 1, 5, 6, 9, 63, 48, 34, 17, 35, 70, 39, 7, 56], [0, 1, 5, 6, 7, 17, 34, 44, 35, 70, 79, 48]),
  (2721, 0x28641ff855, [0, 4, 7, 9, 15, 60, 26, 43, 77], [0, 4, 7, 9, 15, 60, 26, 43, 77], [0, 4, 7, 9, 15, 60, 26, 43, 77]),
  (2800, 0x3b7677d0f5, [0, 2, 4, 73, 9, 62, 26, 77, 6, 42, 41, 33, 37], [0, 2, 4, 73, 9, 26, 60, 62, 6, 42, 61, 33, 34], [0, 2, 4, 73, 9, 62, 6, 42, 41, 61, 33]),
  (2850, 0x1a021bdc4d, [0, 7, 8, 66, 37, 10, 47, 79, 51, 34, 17, 68], [0, 7, 8, 66, 37, 10, 47, 79, 51, 34, 17, 68], [0, 7, 8, 66, 37, 10, 47, 79, 51, 34, 17, 68]),
  (2903, 0x9746fbfead, [0, 2, 5, 33, 41, 71, 6, 63, 8, 23, 31, 51, 10], [0, 2, 5, 33, 41, 71, 6, 63, 8, 23, 31, 75, 48], [0, 2, 5, 33, 41, 58, 75, 6, 63, 8, 31, 23, 51]),
  (3064, 0xb8fea3d1fd, [0, 7, 9, 20, 73, 10, 12, 47, 79, 83, 42], [0, 7, 9, 20, 73, 10, 12, 47, 79, 83, 42], [0, 7, 9, 20, 73, 10, 12, 47, 79, 83, 42]),
  (3386, 0xd88fd3ddcb, [0, 4, 8, 61, 18, 30, 70, 46, 10, 53, 20, 68, 34, 16], [0, 4, 8, 46, 10, 17, 51, 34, 68], [0, 4, 8, 46, 10, 17, 34, 51, 68]),
  (3568, 0xaf43c7c0fb, [0, 1, 6, 21, 63, 48, 7, 15, 83, 41, 26, 24], [0, 1, 6, 73, 7, 36, 47, 10, 50, 83, 26], [0, 1, 6, 21, 63, 48, 7, 36, 10, 50, 24, 26, 83]),
  (3706, 0xea3a73c5e7, [0, 8, 9, 59, 63, 73], [0, 8, 9, 59, 63, 73], [0, 8, 9, 59, 63, 73]),
  (3954, 0x69b2a7c4ef, [0, 3, 7, 25, 34, 51, 9, 58, 63, 59, 73], [0, 3, 7, 25, 34, 51, 9, 24, 63, 59, 73], [0, 3, 7, 32, 9, 59, 63, 73]),
  (4008, 0xcb4e1fc95f, [0, 4, 6, 51, 68, 58, 7, 30, 10, 18, 41, 33], [0, 4, 6, 51, 68, 58, 7, 30, 18, 41, 33], [0, 4, 6, 83, 7, 18, 30, 41, 33, 61]),
  (4038, 0x783fafde3f, [0, 2, 3, 17, 34, 84, 4, 10, 16, 26, 77, 52, 9], [0, 2, 3, 17, 34, 84, 4, 10, 11, 79, 63, 52, 31], [0, 2, 3, 29, 4, 5, 77, 79, 52, 84]),
]
private theorem chunk_15_hits_killed :
    ([115, 286, 846, 908, 916, 1871, 1888, 2146, 2216, 2307, 2410, 2526, 2721, 2800, 2850, 2903, 3064, 3386, 3568, 3706, 3954, 4008, 4038]).all (fun idx12 =>
      chunk_15_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x56b1ebc000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((15 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x56b1ebc000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 15 = 15 from rfl, baseQ_eq_15]
  have hseq : evalSliceS ((15 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x26468b85ba8f6a2b9aef4ffe077229492deb57cf11c6211856c37e484a35dae85bab89e4106b30ddc5577d285eac1a4533cedb4c512c8c9ae7612cd7b2e9a2c0054a955132794b2a734242682bb062f4412ac01b81602f3a63441e1349e3f70c2446e0b255e80ab0334dc26965489814c1aa06771b7432324d122d2482fb4eec40037f1e888c02491e7f69b63952fa39eb8930863470886e674098a99870d0080c67897070032419f02d0f93035a6025806272445414eac460a4bc01e6828ba42030fbef49fa34b1a1b0b9fbfd7f5edf6d61592bebf2bdacb9c608329276a0045dc4c44c00021a6012805f6e9e61e1967fefd4cd80920e4049807dfa90410100 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 15 = 15 from rfl, baseS_eq_15]
  have hcc := checkChunk_spec [115, 286, 846, 908, 916, 1871, 1888, 2146, 2216, 2307, 2410, 2526, 2721, 2800, 2850, 2903, 3064, 3386, 3568, 3706, 3954, 4008, 4038] S_INNER 0 0x26468b85ba8f6a2b9aef4ffe077229492deb57cf11c6211856c37e484a35dae85bab89e4106b30ddc5577d285eac1a4533cedb4c512c8c9ae7612cd7b2e9a2c0054a955132794b2a734242682bb062f4412ac01b81602f3a63441e1349e3f70c2446e0b255e80ab0334dc26965489814c1aa06771b7432324d122d2482fb4eec40037f1e888c02491e7f69b63952fa39eb8930863470886e674098a99870d0080c67897070032419f02d0f93035a6025806272445414eac460a4bc01e6828ba42030fbef49fa34b1a1b0b9fbfd7f5edf6d61592bebf2bdacb9c608329276a0045dc4c44c00021a6012805f6e9e61e1967fefd4cd80920e4049807dfa90410100 chunk_15 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((15 <<< 12) ||| idx12)) (evalSliceS ((15 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([115, 286, 846, 908, 916, 1871, 1888, 2146, 2216, 2307, 2410, 2526, 2721, 2800, 2850, 2903, 3064, 3386, 3568, 3706, 3954, 4008, 4038] : List Nat) := by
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

/-- UNCONDITIONAL KILL OF ALL `65,536` LEAVES IN `0x100` CANONICAL SLICE #2
    (Triple `(1, 2, 5)`, dim `16`, half `0`):
    For EVERY `idx < 65536`, EVERY `c_sc ∈ {1, 214, 215}`, EVERY `α < 256`,
    if `M0_q40_100 (evalSliceQ idx) ≥ 39`, then `PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ idx)) α` HAS A ZERO ON `μ_85`! -/
theorem x21_orbit_0x100_slice2_unconditional_kill (idx c_sc α : Nat)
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

end APN8X21Orbit0x100Slice2Kill

#print axioms APN8X21Orbit0x100Slice2Kill.x21_orbit_0x100_slice2_unconditional_kill
