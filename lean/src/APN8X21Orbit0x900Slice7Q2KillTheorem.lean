/-!
# 8-Bit Big APN (Boss #2): Unconditional Kill of `0x900` Canonical Slice #7
Triple `(1, 2, 35)`, dim `16`, half `0` (`4 × 4,096 = 16,384` leaves).

Standalone pure-`Init` Lean 4.15.0:
  ZERO Mathlib, ZERO imports, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
  ZERO `set_option`, ZERO custom axioms.
-/

namespace APN8X21Orbit0x900Slice7Q2Kill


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


/-! ## Section 2B: `0x900` Affine Definitions (`PH60_from_q40_900`, `wtH_q40_900`, `M0_q40_900`, `cntN40nz_q40_900`, `sig900Inv`) -/

@[inline] def PH60_from_q40_900 (q40 α u : Nat) : Nat :=
  powFast u 21 ^^^ evalQrest q40 u ^^^ mulFast 215 (powFast u 72) ^^^ mulFast (tr4 (mulFast α (sqFast u))) (powFast u 4)

def wtH_q40_900 (q40 b : Nat) : Nat :=
  sumFin 85 (fun j =>
    if isTr4Zero (mulFast (powFast b 64) (mu85 j)) &&
       tr2 (mulFast b (evalQrest q40 (mu85 j) ^^^ mulFast 214 (powFast (mu85 j) 72)))
    then 1 else 0)

def M0_q40_900 (q40 : Nat) : Nat :=
  sumNatPow2 8 0 (fun b => if b == 0 then 0 else if wtH_q40_900 q40 b == 0 then 1 else 0)

def wt85_q40_900 (q40 α b : Nat) : Nat :=
  sumFin 85 (fun j => if tr2 (mulFast b (PH60_from_q40_900 q40 α (mu85 j))) then 1 else 0)

def isZlamB_q40_900 (q40 α b : Nat) : Bool :=
  let k := (logAt b * 58) % 85
  let u := mu85 k
  let u64 := powFast u 64
  let c := if b == mulFast 1 u64 then 1 else if b == mulFast 214 u64 then 214 else 215
  PH60_from_q40_900 q40 α u == mulFast c (mulFast 214 (powFast u 4))

def cntN40nz_q40_900 (q40 α : Nat) : Nat :=
  sumNatPow2 8 0 (fun b => if b == 0 then 0 else if (wt85_q40_900 q40 α b == 40) && !(isZlamB_q40_900 q40 α b) then 1 else 0)

@[inline] def sig900Inv (q40 : Nat) : Nat :=
  powFast (mulFast 214 (byteAt q40 0)) 128 |||
  (powFast (mulFast 214 (byteAt q40 1)) 128 <<< 8) |||
  (powFast (mulFast 214 (byteAt q40 2)) 128 <<< 16) |||
  (powFast (mulFast 214 (byteAt q40 3)) 128 <<< 24) |||
  (powFast (mulFast 214 (byteAt q40 4)) 128 <<< 32)

@[inline] def synBit900 (q40 b r : Nat) : Bool :=
  let u := mu85 (pt8 b r)
  tr2 (mulFast b (evalQrest q40 u ^^^ mulFast 214 (powFast u 72)))

private theorem synBit900_xor (q1 q2 b r : Nat) (hb : b < 256) :
    synBit900 (q1 ^^^ q2) b r = xor (synBit900 q1 b r) (synBit100 q2 b r) := by
  unfold synBit900 synBit100; dsimp only
  rw [evalQrest_xor]
  have hr : (evalQrest q1 (mu85 (pt8 b r)) ^^^ evalQrest q2 (mu85 (pt8 b r))) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72) =
            (evalQrest q1 (mu85 (pt8 b r)) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72)) ^^^ evalQrest q2 (mu85 (pt8 b r)) := by ac_rfl
  rw [hr, mulFast_xor_right b _ _ hb (xor_lt256 (evalQrest_lt256 _ _) (mulFast_lt256 _ _)) (evalQrest_lt256 _ _),
      tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)]

private theorem m0_900_add_pop255S_le_255 (q40 s : Nat)
    (hmatch : ∀ b r, 1 ≤ b → b < 256 → r < 8 → s.testBit ((b - 1) + 256 * r) = synBit900 q40 b r) :
    M0_q40_900 q40 + pop255S (fold8 s) ≤ 255 := by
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
        intro n g; induction n with | zero => rfl | succ n ih => unfold sumFin; rw [ih]; simp
      exact hgo 255 (fun i => if (fold8 s).testBit i then 1 else 0)
    rw [hshift, sumFin256_eq_sumNatPow2_8]
  rw [hpb]; unfold M0_q40_900; rw [← sumNatPow2_add]
  have h255 : sumNatPow2 8 0 (fun b => if b == 0 then 0 else 1) = 255 := by decide
  rw [← h255]; apply sumNatPow2_le; intro b _ hb
  have hblt : b < 256 := by simpa using hb
  by_cases hb0 : b = 0
  · subst hb0; simp
  · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte]
    by_cases hw0 : wtH_q40_900 q40 b = 0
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
        cases hsb : synBit900 q40 b r
        · rfl
        · unfold synBit900 at hsb; rw [hsb] at hterm; simp at hterm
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

def coverMask900 (q40 : Nat) : List Nat → Nat
  | [] => 0
  | k :: rest =>
    if k < 85 then
      let u := mu85 k
      let ph := powFast u 21 ^^^ evalQrest q40 u ^^^ mulFast 215 (powFast u 72)
      let f := mulFast (powFast u 251) ph
      if f == 0 || f == 1 || f == 214 || f == 215 then
        alphaMask k f ||| coverMask900 q40 rest
      else coverMask900 q40 rest
    else coverMask900 q40 rest

private theorem coverMask900_bit_sound (q40 α : Nat) (hα : α < 256) :
    ∀ ls, (coverMask900 q40 ls).testBit α = true → ∃ k, k < 85 ∧ PH60_from_q40_900 q40 α (mu85 k) = 0
  | [], h0 => by simp [coverMask900] at h0
  | k :: rest, htb => by
    unfold coverMask900 at htb
    split at htb
    · rename_i hk
      dsimp only at htb
      split at htb
      · rename_i hf
        rw [Nat.testBit_or, Bool.or_eq_true] at htb
        rcases htb with hhead | htail
        · refine ⟨k, hk, ?_⟩
          have hfc : mulFast (powFast (mu85 k) 251) (powFast (mu85 k) 21 ^^^ evalQrest q40 (mu85 k) ^^^ mulFast 215 (powFast (mu85 k) 72)) = 0 ∨
                     mulFast (powFast (mu85 k) 251) (powFast (mu85 k) 21 ^^^ evalQrest q40 (mu85 k) ^^^ mulFast 215 (powFast (mu85 k) 72)) = 1 ∨
                     mulFast (powFast (mu85 k) 251) (powFast (mu85 k) 21 ^^^ evalQrest q40 (mu85 k) ^^^ mulFast 215 (powFast (mu85 k) 72)) = 214 ∨
                     mulFast (powFast (mu85 k) 251) (powFast (mu85 k) 21 ^^^ evalQrest q40 (mu85 k) ^^^ mulFast 215 (powFast (mu85 k) 72)) = 215 := by
            simp only [Bool.or_eq_true, beq_iff_eq] at hf
            rcases hf with ((h | h) | h) | h <;> simp [h]
          have htr := alphaMask_sound k _ α hk hα hfc hhead
          unfold PH60_from_q40_900
          rw [htr]
          have hphlt : powFast (mu85 k) 21 ^^^ evalQrest q40 (mu85 k) ^^^ mulFast 215 (powFast (mu85 k) 72) < 256 :=
            xor_lt256 (xor_lt256 (powFast_lt256 _ _) (evalQrest_lt256 _ _)) (mulFast_lt256 _ _)
          rw [mulFast_u251_u4_inv k _ hk hphlt, Nat.xor_self]
        · exact coverMask900_bit_sound q40 α hα rest htail
      · exact coverMask900_bit_sound q40 α hα rest htb
    · exact coverMask900_bit_sound q40 α hα rest htb

def packArr85 (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => packArr85 f m ||| (f m <<< (8 * m))

def packQrest85 (q : Nat) (n : Nat) : Nat := packArr85 (fun k => evalQrest q (mu85 k)) n
def packQrest85_900 (q : Nat) (n : Nat) : Nat := packArr85 (fun k => evalQrest q (mu85 k) ^^^ mulFast 214 (powFast (mu85 k) 72)) n
def packPH85_900 (q α : Nat) : Nat := packArr85 (fun k => PH60_from_q40_900 q α (mu85 k)) 85

private theorem packArr85_byte (f : Nat → Nat) (hflt : ∀ k, f k < 256) :
    ∀ n k, k < n → ((packArr85 f n >>> (8 * k)) &&& 0xff) = f k := by
  intro n
  have hlt_or : ∀ a b e, a < 2 ^ e → b < 2 ^ e → (a ||| b) < 2 ^ e := fun a b e ha hb => by
    have hmod : (a ||| b) % 2 ^ e = a ||| b := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases hi : i < e
      · simp [hi]
      · have hle : 2 ^ e ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        simp [hi, Nat.testBit_or, Nat.testBit_lt_two_pow (by omega : a < 2 ^ i), Nat.testBit_lt_two_pow (by omega : b < 2 ^ i)]
    rw [← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos e)
  have hlt : ∀ m, packArr85 f m < 2 ^ (8 * m) := by
    intro m; induction m with
    | zero => unfold packArr85; decide
    | succ m ihm =>
      unfold packArr85
      have h1 : packArr85 f m < 2 ^ (8 * (m + 1)) := by
        have : 2 ^ (8 * m) ≤ 2 ^ (8 * (m + 1)) := Nat.pow_le_pow_right (by omega) (by omega); omega
      have h2 : f m <<< (8 * m) < 2 ^ (8 * (m + 1)) := by
        rw [Nat.shiftLeft_eq, show 8 * (m + 1) = 8 + 8 * m by omega, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right (hflt m) (Nat.two_pow_pos _)
      exact hlt_or _ _ (8 * (m + 1)) h1 h2
  induction n with
  | zero => intro _ hk; omega
  | succ n ih =>
    intro k hk
    unfold packArr85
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
        have htb := congrArg (fun x => x.testBit j) (ih k hkn)
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, hff, Bool.and_true] at htb
        exact htb
      · have hkeq : k = n := by omega
        subst hkeq
        have hge : 8 * k ≤ 8 * k + j := by omega
        have hsub : 8 * k + j - 8 * k = j := by omega
        have hpf : (packArr85 f k).testBit (8 * k + j) = false := by
          apply Nat.testBit_lt_two_pow
          have h1 := hlt k
          have h2 : 2 ^ (8 * k) ≤ 2 ^ (8 * k + j) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hge, hsub, hpf]
    · have hff : (0xff : Nat).testBit j = false := by
        apply Nat.testBit_lt_two_pow
        have : 256 ≤ 2 ^ j := by calc (256 : Nat) = 2 ^ 8 := rfl
                                    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hevf : (f k).testBit j = false := by
        apply Nat.testBit_lt_two_pow
        have h1 := hflt k
        have : 256 ≤ 2 ^ j := by calc (256 : Nat) = 2 ^ 8 := rfl
                                    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hff, hevf]

def wt85FromPacked (b tbl : Nat) : Nat :=
  sumFin 85 (fun j => if tr2 (mulFast b ((tbl >>> (8 * j)) &&& 0xff)) then 1 else 0)

private theorem wt85FromPacked_eq_wt85 (q40 α b : Nat) :
    wt85FromPacked b (packPH85_900 q40 α) = wt85_q40_900 q40 α b := by
  unfold wt85FromPacked wt85_q40_900 packPH85_900
  have hcongr : ∀ n (f1 f2 : Nat → Nat), (∀ i, i < n → f1 i = f2 i) → sumFin n f1 = sumFin n f2 := by
    intro n f1 f2 h; induction n with | zero => rfl | succ n ihn => unfold sumFin; rw [ihn (fun i hi => h i (by omega)), h n (by omega)]
  apply hcongr; intro j hj
  have hphlt : ∀ k, PH60_from_q40_900 q40 α (mu85 k) < 256 := fun k => by
    unfold PH60_from_q40_900
    exact xor_lt256 (xor_lt256 (xor_lt256 (powFast_lt256 _ _) (evalQrest_lt256 _ _)) (mulFast_lt256 _ _)) (mulFast_lt256 _ _)
  rw [packArr85_byte (fun k => PH60_from_q40_900 q40 α (mu85 k)) hphlt 85 j hj]

def checkStrictlyIncInRange (lo : Nat) : List Nat → Bool
  | [] => true
  | b :: rest => (lo < b) && (b < 256) && checkStrictlyIncInRange b rest

private theorem sumNatPow2_ge_strictlyInc (f : Nat → Nat) :
    ∀ (bs : List Nat) (lo : Nat),
    checkStrictlyIncInRange lo bs = true →
    (∀ b, b ∈ bs → 1 ≤ f b) →
    sumNatPow2 8 0 (fun x => if x > lo then f x else 0) ≥ bs.length
  | [], _, _, _ => Nat.zero_le _
  | b :: rest, lo, hinc, hall => by
    unfold checkStrictlyIncInRange at hinc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hinc
    rcases hinc with ⟨⟨hlob, hb256⟩, hrest⟩
    have hrec := sumNatPow2_ge_strictlyInc f rest b hrest (fun x hx => hall x (List.Mem.tail _ hx))
    have hfb : 1 ≤ f b := hall b (List.Mem.head _)
    have hsingle : sumNatPow2 8 0 (fun x => if x == b then f x else 0) = f b := by
      have hgen : ∀ d base, base ≤ b → b < base + (1 <<< d) →
          sumNatPow2 d base (fun x => if x == b then f x else 0) = f b := by
        intro d; induction d with
        | zero =>
          intro base h1 h2
          have hxb : base = b := by have : 1 <<< 0 = 1 := rfl; omega
          subst hxb; simp [sumNatPow2]
        | succ d ih =>
          intro base h1 h2
          unfold sumNatPow2
          have hsh : 1 <<< (d + 1) = (1 <<< d) + (1 <<< d) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
          have hzero : ∀ d' base', (∀ x, base' ≤ x → x < base' + (1 <<< d') → x ≠ b) →
              sumNatPow2 d' base' (fun x => if x == b then f x else 0) = 0 := by
            intro d'; induction d' with
            | zero =>
              intro base' hne; unfold sumNatPow2
              have hne' := hne base' (Nat.le_refl _) (by have : 1 <<< 0 = 1 := rfl; omega)
              simp [beq_false_of_ne hne']
            | succ d' ih' =>
              intro base' hne; unfold sumNatPow2
              have hsh' : 1 <<< (d' + 1) = (1 <<< d') + (1 <<< d') := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
              rw [ih' base' (fun x a c => hne x a (by omega)), ih' (base' + (1 <<< d')) (fun x a c => hne x (by omega) (by omega))]
          by_cases hlt : b < base + (1 <<< d)
          · rw [ih base h1 hlt, hzero d (base + (1 <<< d)) (fun x a _ => by omega), Nat.add_zero]
          · rw [hzero d base (fun x _ c => by omega), ih (base + (1 <<< d)) (by omega) (by omega), Nat.zero_add]
      exact hgen 8 0 (Nat.zero_le _) (by simpa using hb256)
    have hle : sumNatPow2 8 0 (fun x => if x == b then f x else 0) +
               sumNatPow2 8 0 (fun x => if x > b then f x else 0) ≤
               sumNatPow2 8 0 (fun x => if x > lo then f x else 0) := by
      rw [← sumNatPow2_add]
      apply sumNatPow2_le; intro x _ _
      by_cases hxb : x = b
      · subst hxb; simp [hlob]
      · by_cases hgt : x > b
        · have hgt' : x > lo := by omega
          simp [beq_false_of_ne hxb, hgt, hgt']
        · simp [beq_false_of_ne hxb, hgt]
    rw [hsingle] at hle
    simp only [List.length_cons]; omega

def checkWit900 (q40 : Nat) (isZ1 : Bool) (alphaStar : Nat) (ws bs43 : List Nat) : Bool :=
  if !isZ1 then
    coverMask900 q40 ws == MASK256
  else
    (alphaStar < 256) &&
    (coverMask900 q40 ws == (MASK256 ^^^ (1 <<< alphaStar))) &&
    (bs43.length == 43) &&
    checkStrictlyIncInRange 0 bs43 &&
    strict (packPH85_900 q40 alphaStar) fun phs =>
    bs43.all (fun b => (wt85FromPacked b phs == 40) && !(isZlamB_q40_900 q40 alphaStar b))

private theorem checkWit900_sound (q40 : Nat) (isZ1 : Bool) (alphaStar : Nat) (ws bs43 : List Nat)
    (h : checkWit900 q40 isZ1 alphaStar ws bs43 = true) :
    ∀ α, α < 256 → (∃ k, k < 85 ∧ PH60_from_q40_900 q40 α (mu85 k) = 0) ∨ cntN40nz_q40_900 q40 α ≥ 43 := by
  intro α hα
  unfold checkWit900 at h
  cases isZ1
  · simp only [Bool.not_false, ↓reduceIte] at h
    left; apply coverMask900_bit_sound q40 α hα ws
    rw [eq_of_beq h]; unfold MASK256
    rw [show (1 <<< 256 : Nat) = 2 ^ 256 from by simp [Nat.shiftLeft_eq], Nat.testBit_two_pow_sub_one]; simp [hα]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, strict_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨_, hcov⟩, hlen⟩, hinc⟩, hall⟩
    by_cases hαeq : α = alphaStar
    · subst hαeq; right
      have hge := sumNatPow2_ge_strictlyInc
        (fun b => if (wt85_q40_900 q40 α b == 40) && !(isZlamB_q40_900 q40 α b) then 1 else 0)
        bs43 0 hinc (fun b hb => by
          have hb' := List.all_eq_true.mp hall b hb
          simp only [Bool.and_eq_true, beq_iff_eq] at hb'
          rw [wt85FromPacked_eq_wt85] at hb'
          have hw : wt85_q40_900 q40 α b = 40 := hb'.1
          simp [hw, hb'.2])
      rw [hlen] at hge; dsimp only at hge
      have heq : sumNatPow2 8 0 (fun x => if x > 0 then (if (wt85_q40_900 q40 α x == 40) && !(isZlamB_q40_900 q40 α x) then 1 else 0) else 0) =
                 cntN40nz_q40_900 q40 α := by
        unfold cntN40nz_q40_900; apply sumNatPow2_congr; intro x _ _
        by_cases hx0 : x = 0; · subst hx0; simp
        · have hxgt : x > 0 := by omega
          simp [beq_false_of_ne hx0, hxgt]
      rw [heq] at hge; exact hge
    · left; apply coverMask900_bit_sound q40 α hα ws
      rw [hcov, Nat.testBit_xor]; unfold MASK256
      rw [show (1 <<< 256 : Nat) = 2 ^ 256 from by simp [Nat.shiftLeft_eq], Nat.testBit_two_pow_sub_one,
          Nat.testBit_shiftLeft]
      have h1 : (1 : Nat).testBit (α - alphaStar) = false ∨ ¬(alphaStar ≤ α) := by
        by_cases hle : alphaStar ≤ α
        · left; apply Nat.testBit_lt_two_pow
          have hgt : 1 ≤ α - alphaStar := by omega
          have : 2 ^ 1 ≤ 2 ^ (α - alphaStar) := Nat.pow_le_pow_right (by omega) hgt; omega
        · right; exact hle
      rcases h1 with hf | hle
      · simp [hα, hf]
      · simp [hα, hle]

/-! ## Section 4: Exact `0x900` Slice Basis, Affine `syn2048` Certificate, & Exhaustive 65,536-Leaf Check -/

def PART_900 : Nat := 0x45c14b0000
def PART_SYN_900 : Nat := 0x308ca6b3c987fbb1a928b1d98339e81955f260de53a00028450e3ef2d075ddd048dc5a2e19e3b12f8ad55754a58c3ec1779ac7813b671e607729479bf49064300dda983d966866c65d501b22026de3fcad2d9a2cc86d8587b0ec97a9645cd04c212e55e94207a622f140f0fe00e6ffbb442f869b52c22a2acfa52e1ae37e846448908c125a14197951ef20a207d47007bb8822f6173194672288646359353544030441b81d0b0411ba221a70bb12651c66e3c0409413a70a2880da307cfd0014322a2815820525844af2aa29f57e2010359f883043e7b4a0885c0ed877df81185fe5962d20961e0146889f2e844161125f538542a0920a017aa2a22a92414084
def B_INNER : List Nat := [0x9f06000001, 0x5eb7670402, 0x832fe10004, 0xa12470408, 0x4a53090010, 0xbdcac80020, 0x5c13050040, 0x914dce0080, 0xca6f6c0100, 0xd51c070200, 0x1e26630800, 0x1600ca1000]
def B_OUTER : List Nat := [0x6a09692000, 0x5021644000, 0xe06898000, 0x1fec300000]
def S_INNER : List Nat := [0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118, 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084, 0x4024415a48012bb3b440cf881bfb0da90bb6ef1bd0fe88c244fe18a8758059846463785bac17be39d16f4c9d2816f250a52aa03112c7b608cfe09ae2a3f62d7809c85ed28090c885b11d31e7d05051a3e68f1650250a8cd0940195ea25d32374729b6bb7b41847852d32e157c3ee503655a73d4f17d782da1fc7dd6ab3442ab03e2c02921f8560a8fb0705348088e05eec4f2a6853f32ec1c1a8d880180021100b02b43060819546a71210a17b104f8827d1752f9262161354a2d7cba8b6664c37152b204d0163719378520728a42361252a5e8f644d3a27b5bfe242978698ec25f06b0b21661c60e825f72d1021018a0786f95821120820982530690601c118, 0x212ad6a92e03497be3d08f501609654712d65d5d85ac08a8258f9b525970c8404924f018bef2842a26d22f7195e6ee53dff830b091d48e82661e35c9d7883880073a82bd537d26025c850e6ffe3d13deb0a88f7c1c6b9bd7207e90b3f044daf077f616014d1ef703c808afb4ba3a43d9bc0828aa73d38b9d8d0fa9013866af2c0850c89a331805314eca67a60555d85112d84d5a110d8c05aa4640b25536255003884daed2174a16b2b29a50feb8809eded6f0e584a0379a8b0b2c62d0ff02143218393f861d8ec002f0be2da512c874045ddd2c46c298841a0a04aa67db81bc52217e6d21120601468dcd868440619e5842bd4381980661620f9b039240418c, 0x4a4713e62908aaa1da0cd929f5a55e093be750a572b10e0c5eca93ac5e038a4000053138894223991c288ec2484424d2aaaa4a0f3493e01deec40d844b1c930084aacf9b5813dd4d9123283da0581746a87fe62845bc6e734be8a8b2754d20c717d1df8fe181ce53968a942407e184e95aafce31103c28c4d67ec1a5447ae6c58ad27104a0163d0520aa59f81f871dbd6ce2a3875709cc58a8802c05546d5d44b7234b05d96c166b6a01330f500afa406c2601596286e2a7ba28de838b757d83705eba408055d404b084e05aaa363426139474060c01a271e27eeda5322b5dc20c3433820e41400eaa0f585140041900a1695d920120001f802b6800a008190, 0x2254595e9267ccec7fb2490aacb097e92213e727fb327758dd3a31021db050e00f087073da9e0269a4d00ce0bea130346de66b7ce1303e953ba8c039901dcb1011efb92a1100f5a9d49aa413cff8d0a8c9d0d97faec53a5f3c41af1370838f880c5349c0e2612c317ef26e1e3eb5c84bd47a9baa8799621fec715cf8ea2ef9747f6f2977527a937645182a0241f9dc4353c706ff614eaa8efb6283d340351458637809669b6b484592b21370be8cc994e27bb1453e459410d98925abd4fb021c429af8a908685908167f5c44db224a4730fd318828a85e7ba9e1eab8e74ac9542a51556ea01604016ba862901420601028d5541aa0001460e80a9a4114008184, 0x7f1827121e81076b9dfa0f1295921d60892acfac7094681071f630caefb1698461031bc4b6e73d9cd9af6c69ec3bda87afd98821d2ce3c9690c9d3dae5e7e798005afeab1679af41fbd79a2607ddd1f7a80c9a002161842d82a919c02842d53023a3db3c52600f8035e861478dde90dd0587b5cf13f3524e1be67e029157823819ac86e90b940b18d26f21bf01fc7013ab493e7075b4366488201ab25955c5d46316b1907d014452b3b09b31bd10ef24e1f3401c1231368b2da099f8502355cc67a7120f476059f5cf371e03e37b3b376410de23444050f18025e2e82171313050c0ac4481961661878d35879660611e58deecdfa11212412807a30290400018, 0x36d21661f392424a6292ad8a16fbc07b193c002c3129691818cf08bafe90cd84254e05a8131c89d2bf3aa23ee13176c828481f019b6b22f6a1d083e050e60fa069a55c86a5082357d2b81d41cdf8d1213987a2281514c36a8a100dbb8fd186642178c2384e6ee0d3ee924dd18dcff1ec29977bc2843231c633fe4de3b556680427ffa96f1810102041f2cf140405219611987fad50868e8a53ccc511000121042162360e9604402693d20824361c471039bf61e82efdda2302a047c12c24021052aac28010688bc05dcf362d6404a32125411cc55acac6f2b9a3e240948408ec25306b03c080120029705d869021010a2786f84860981200d05024c28401c108, 0x41f02957f215aeb815c717aa9c3038edcfa3e270f40578d0cfb690c075a0e194061eee60409f1a2a92e547eabdd53e3b6984ed798232341d13ca62a2e4c057187b8afc95d09c91965f2890582b9dd0ad4c54d7666bd88b98e1a92cea1ebba7e42d73db074376a0d6e297d3c3b712476681dd1023ff3b4a5797f76fea8d525110263644162097ec8895ffa012affafbe5fe410021477b14c9ddcce38819112100439273b830938720fdf50ce536b8e6be459e311d825f33dbe521ff9be8920214223a3b37db79a03597bf1b128e93e9e9656a9999380d6a77a5b9e062f3d38c2450332c3f607608607ff880680c60c09e7a827d8060001c61927811691e404188, 0x30800ae1e11591e38c2de2b1195ac0bae641b80594c381404632a70afc92f0a02f2d314077040fc6ca680681bb12e6b5e746444c48acbc6057831dfac723c9600c084bada413aeeeef8d081d345d428f93238855a817230503bb23082f2488145fabbd395882bfe1d07f778e20d04d0fa460bcac36bcb340d140ec4a049f38dc5bac46e18f9011497ca209092e8b4ba0040042f2748518240c841c12d154c4cc218e81e0bf950c67fb0546707910ad386507851a069a22092b0a39a870e9358462a8390555159169d9b0b17d15ddea8a45043f8256eb800d0c7de6ea32fee5507fa2d51dc1960441905ddd551841a0825757008be1920441607782001a41c004, 0x601af819bd7766566d720b52b91107bbef275ffc385d667a297521009cf3bce06f46033d9e64869aa398ae91972ba405f3fefbdc52f838fea98c59799143abb8117a83ed37f3cd6a54ddb4a7d7e8d1ae38ddab4dafebfbdd02409ac050d7ad80568a1c2ed2e6a9a7fada4ff96ff6e915f030fe63a6469119c074fce21aae6b4c43f52feb99728166c698632bc551fc4bc30f4e1f65bc2ccf796a8113c43705dc2aea01fedf6158079630d2d1430aa5b426bb515186a7fc3afd0aa9e3dca5100c509af8a51e6d79d85fbf4e46ec036a426040e5c91d896efa2bb5e6e8c343c5582087473cc1820a212ff5f2ba94004110281585db41021e61f0f796eb9a008080, 0x72dace5dc3f19f1e6ca05c41af502a5bb1a5181dbf0b174298f5ad502817bc940bd4797654f91ff3ab27d7611b1ecef8f9fe1548b3f818658126515ae518007809bfc23c926a9e16dc1596b4105561fa7007e936296bd3870a3c20cb1550d2885fbe29a558878592b062d2fb21dd35e5907064328718d865fc078490388a97e0587e82969f6c017ea7c7cb8d46846c16fe882a13405984851ace03a28d1211804006391e50fd545318824a50c61e8b2824cfe41caa224ba2c702f640485a765c050510139c09cd4011f834283eddd91074fd5f61372b922206580a30445c18447f15952661061001e875b88102410106550b91d64180044090f52d8016418194]
def S_INNER_10 : List Nat := [0x4024415a48012bb3b440cf881bfb0da90bb6ef1bd0fe88c244fe18a8758059846463785bac17be39d16f4c9d2816f250a52aa03112c7b608cfe09ae2a3f62d7809c85ed28090c885b11d31e7d05051a3e68f1650250a8cd0940195ea25d32374729b6bb7b41847852d32e157c3ee503655a73d4f17d782da1fc7dd6ab3442ab03e2c02921f8560a8fb0705348088e05eec4f2a6853f32ec1c1a8d880180021100b02b43060819546a71210a17b104f8827d1752f9262161354a2d7cba8b6664c37152b204d0163719378520728a42361252a5e8f644d3a27b5bfe242978698ec25f06b0b21661c60e825f72d1021018a0786f95821120820982530690601c118, 0x212ad6a92e03497be3d08f501609654712d65d5d85ac08a8258f9b525970c8404924f018bef2842a26d22f7195e6ee53dff830b091d48e82661e35c9d7883880073a82bd537d26025c850e6ffe3d13deb0a88f7c1c6b9bd7207e90b3f044daf077f616014d1ef703c808afb4ba3a43d9bc0828aa73d38b9d8d0fa9013866af2c0850c89a331805314eca67a60555d85112d84d5a110d8c05aa4640b25536255003884daed2174a16b2b29a50feb8809eded6f0e584a0379a8b0b2c62d0ff02143218393f861d8ec002f0be2da512c874045ddd2c46c298841a0a04aa67db81bc52217e6d21120601468dcd868440619e5842bd4381980661620f9b039240418c, 0x4a4713e62908aaa1da0cd929f5a55e093be750a572b10e0c5eca93ac5e038a4000053138894223991c288ec2484424d2aaaa4a0f3493e01deec40d844b1c930084aacf9b5813dd4d9123283da0581746a87fe62845bc6e734be8a8b2754d20c717d1df8fe181ce53968a942407e184e95aafce31103c28c4d67ec1a5447ae6c58ad27104a0163d0520aa59f81f871dbd6ce2a3875709cc58a8802c05546d5d44b7234b05d96c166b6a01330f500afa406c2601596286e2a7ba28de838b757d83705eba408055d404b084e05aaa363426139474060c01a271e27eeda5322b5dc20c3433820e41400eaa0f585140041900a1695d920120001f802b6800a008190, 0x2254595e9267ccec7fb2490aacb097e92213e727fb327758dd3a31021db050e00f087073da9e0269a4d00ce0bea130346de66b7ce1303e953ba8c039901dcb1011efb92a1100f5a9d49aa413cff8d0a8c9d0d97faec53a5f3c41af1370838f880c5349c0e2612c317ef26e1e3eb5c84bd47a9baa8799621fec715cf8ea2ef9747f6f2977527a937645182a0241f9dc4353c706ff614eaa8efb6283d340351458637809669b6b484592b21370be8cc994e27bb1453e459410d98925abd4fb021c429af8a908685908167f5c44db224a4730fd318828a85e7ba9e1eab8e74ac9542a51556ea01604016ba862901420601028d5541aa0001460e80a9a4114008184, 0x7f1827121e81076b9dfa0f1295921d60892acfac7094681071f630caefb1698461031bc4b6e73d9cd9af6c69ec3bda87afd98821d2ce3c9690c9d3dae5e7e798005afeab1679af41fbd79a2607ddd1f7a80c9a002161842d82a919c02842d53023a3db3c52600f8035e861478dde90dd0587b5cf13f3524e1be67e029157823819ac86e90b940b18d26f21bf01fc7013ab493e7075b4366488201ab25955c5d46316b1907d014452b3b09b31bd10ef24e1f3401c1231368b2da099f8502355cc67a7120f476059f5cf371e03e37b3b376410de23444050f18025e2e82171313050c0ac4481961661878d35879660611e58deecdfa11212412807a30290400018, 0x36d21661f392424a6292ad8a16fbc07b193c002c3129691818cf08bafe90cd84254e05a8131c89d2bf3aa23ee13176c828481f019b6b22f6a1d083e050e60fa069a55c86a5082357d2b81d41cdf8d1213987a2281514c36a8a100dbb8fd186642178c2384e6ee0d3ee924dd18dcff1ec29977bc2843231c633fe4de3b556680427ffa96f1810102041f2cf140405219611987fad50868e8a53ccc511000121042162360e9604402693d20824361c471039bf61e82efdda2302a047c12c24021052aac28010688bc05dcf362d6404a32125411cc55acac6f2b9a3e240948408ec25306b03c080120029705d869021010a2786f84860981200d05024c28401c108, 0x41f02957f215aeb815c717aa9c3038edcfa3e270f40578d0cfb690c075a0e194061eee60409f1a2a92e547eabdd53e3b6984ed798232341d13ca62a2e4c057187b8afc95d09c91965f2890582b9dd0ad4c54d7666bd88b98e1a92cea1ebba7e42d73db074376a0d6e297d3c3b712476681dd1023ff3b4a5797f76fea8d525110263644162097ec8895ffa012affafbe5fe410021477b14c9ddcce38819112100439273b830938720fdf50ce536b8e6be459e311d825f33dbe521ff9be8920214223a3b37db79a03597bf1b128e93e9e9656a9999380d6a77a5b9e062f3d38c2450332c3f607608607ff880680c60c09e7a827d8060001c61927811691e404188, 0x30800ae1e11591e38c2de2b1195ac0bae641b80594c381404632a70afc92f0a02f2d314077040fc6ca680681bb12e6b5e746444c48acbc6057831dfac723c9600c084bada413aeeeef8d081d345d428f93238855a817230503bb23082f2488145fabbd395882bfe1d07f778e20d04d0fa460bcac36bcb340d140ec4a049f38dc5bac46e18f9011497ca209092e8b4ba0040042f2748518240c841c12d154c4cc218e81e0bf950c67fb0546707910ad386507851a069a22092b0a39a870e9358462a8390555159169d9b0b17d15ddea8a45043f8256eb800d0c7de6ea32fee5507fa2d51dc1960441905ddd551841a0825757008be1920441607782001a41c004, 0x601af819bd7766566d720b52b91107bbef275ffc385d667a297521009cf3bce06f46033d9e64869aa398ae91972ba405f3fefbdc52f838fea98c59799143abb8117a83ed37f3cd6a54ddb4a7d7e8d1ae38ddab4dafebfbdd02409ac050d7ad80568a1c2ed2e6a9a7fada4ff96ff6e915f030fe63a6469119c074fce21aae6b4c43f52feb99728166c698632bc551fc4bc30f4e1f65bc2ccf796a8113c43705dc2aea01fedf6158079630d2d1430aa5b426bb515186a7fc3afd0aa9e3dca5100c509af8a51e6d79d85fbf4e46ec036a426040e5c91d896efa2bb5e6e8c343c5582087473cc1820a212ff5f2ba94004110281585db41021e61f0f796eb9a008080, 0x72dace5dc3f19f1e6ca05c41af502a5bb1a5181dbf0b174298f5ad502817bc940bd4797654f91ff3ab27d7611b1ecef8f9fe1548b3f818658126515ae518007809bfc23c926a9e16dc1596b4105561fa7007e936296bd3870a3c20cb1550d2885fbe29a558878592b062d2fb21dd35e5907064328718d865fc078490388a97e0587e82969f6c017ea7c7cb8d46846c16fe882a13405984851ace03a28d1211804006391e50fd545318824a50c61e8b2824cfe41caa224ba2c702f640485a765c050510139c09cd4011f834283eddd91074fd5f61372b922206580a30445c18447f15952661061001e875b88102410106550b91d64180044090f52d8016418194]
def S_OUTER : List Nat := [0x26226c6b7be75e5c68f2da93b409675444b98f3cc86667b8101f3548d850d0546f74671b9e0a8463331a8f3331e7be158be6fad8c0889af0382659b19733e20068af9afdf410cd468aafa60efdf5d0f709883e28654adbfd7c6b99886c9b550452c3d089b2729990baf2e7915fbbd1f5d42a42213e76a81e2d25a0628231023037eecaf5356167a62fb24aa4440dcc5c930726ae61b70447698aa03b1563c1142a8232b6c663835021d0133445b6cf8aa3f19541ba55fffb1183ca0baccc61d475b7393e947011005fb7722875366956250459f91f2adc75a3cc0262d3beb0085fe51269c1e2140101550a00004121965f428542e182106118dd35c100414094, 0x30decdcefc76e7f7f01a425820329222ff636ab6fbc3771aec031292a6126d80466a21907ef62d4ca970a049423392b9f63c5c4933fea49f76c51e68134866a00cb57601a6f270d487cd959c3db0832ef82d714e093f548acc04b50b3e5227985adcd13b22e123c461b0247f1d61229e55d570c8c8fc8243f2a0a4daaf88954077c9ede999e970f71902cb39c0a5258080891451045f80a1128a011884121084217249b6a66891630402c0c1f8846c188208e158a84a6a68a0238c0048c812004288ea8d557024f1cd4d90020102220530b514c1340162f282180850464a88442211156ec1e40e602975122a9020201008c75508c1001a01927d0caa94008184, 0x169ae4cdfce7cc55a41f88e8ba689a8e6c5c9af92da8f67aba399ba08bc1895061274bd60a6313a75a1d468cdbe946c55570fc8541af8a9575755609f75bef600c152dade6e09c6ebf50808109bd928cde2b4a1f7825332fefef9509cdff0d04056ebd89366fda87808707be3c2791b4399f080faef25100aef962a1112ceeb401bdab71347c1d377e874039eca70e66ad997d5163f1986c778ebb284d2704cc63fe88f8c6fb1a1546158650b9a600aa1e7cc4e32ea3324808a9ebf138ed704c5787faa40265d60c5fb7b37c67c988db51b7f036238fd8583fbfe4a8930bdd180296d21a808610001500e8500820a10022c3c0d0808a144170aaba400e000014, 0x3e3849496e935fab9595c5399629354c56b9b54da7a380aa3bae9912d9b0d8304745e559bcea85225a928f7b0de6b6d88bff205cb15c0684394e60ead00879406e1fbfd4d6e460fe60bfa34fee30d3d22d88a7798461fb72391796a934e5d8d807e76c08cb17b337ca15e5886a3fd97a75ba68c483526b1f2d6749f8ba0aadb403b769f521080619009aa1bfad7bd27f178e6c99530c8c805f86dbb00403319c6a788a68969f5e17d4f795058434c0b642fe51473ea75f3293a873cb8092505c459ffab09414cc584afadf57f7b79ad9549b3cea5ce51a0baff1ec30a716d0005d404008e19214207afd67d41e61e1125dcfc4dcc1100460c8753cc100410010]

def evalSliceQ (idx : Nat) : Nat :=
  let outer := (0 <<< 4) ||| (idx >>> 12)
  let baseQ := evalListXor B_OUTER.reverse outer PART_900
  evalListXor B_INNER (idx &&& 0xfff) baseQ

def evalSliceS (idx : Nat) : Nat :=
  let outer := (0 <<< 4) ||| (idx >>> 12)
  let baseS := evalListXor S_OUTER.reverse outer PART_SYN_900
  evalListXor S_INNER (idx &&& 0xfff) baseS

def checkBasisSyn (q s : Nat) : Bool :=
  strict (packQrest85 q 85) fun tbl =>
  allPow2 8 0 (fun b =>
    (b == 0) || allPow2 3 0 (fun r =>
      let k := pt8 b r
      let v := (tbl >>> (8 * k)) &&& 0xff
      s.testBit ((b - 1) + 256 * r) == tr2 (mulFast b v)))

def checkPartSyn900 (q s : Nat) : Bool :=
  strict (packQrest85_900 q 85) fun tbl =>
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
  unfold packQrest85 at hr0
  rw [packArr85_byte (fun k => evalQrest q (mu85 k)) (fun _ => evalQrest_lt256 _ _) 85 (pt8 b r) hptr.1] at hr0
  exact hr0

private theorem checkPartSyn900_spec (q s : Nat) (h : checkPartSyn900 q s = true)
    (b r : Nat) (hb1 : 1 ≤ b) (hb2 : b < 256) (hr : r < 8) :
    s.testBit ((b - 1) + 256 * r) = synBit900 q b r := by
  unfold checkPartSyn900 at h; rw [strict_eq] at h
  have hb0 := all256_spec _ h b hb2
  simp only [beq_false_of_ne (by omega : b ≠ 0), Bool.false_or] at hb0
  have hr0 := beq_iff_eq.mp (allPow2_spec 3 0 _ hb0 r (Nat.zero_le _) (by omega))
  have hpt := all256_spec _ pts8_all_in_hyperplane b hb2
  simp only [beq_false_of_ne (by omega : b ≠ 0), Bool.false_or] at hpt
  have hptr := allPow2_spec 3 0 _ hpt r (Nat.zero_le _) (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hptr
  unfold packQrest85_900 at hr0
  rw [packArr85_byte (fun k => evalQrest q (mu85 k) ^^^ mulFast 214 (powFast (mu85 k) 72))
        (fun _ => xor_lt256 (evalQrest_lt256 _ _) (mulFast_lt256 _ _)) 85 (pt8 b r) hptr.1] at hr0
  exact hr0

private theorem part900_syn : checkPartSyn900 PART_900 PART_SYN_900 = true := by decide
private theorem basis_syn_0 : checkBasisSyn 0x9f06000001 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 = true := by decide
private theorem basis_syn_1 : checkBasisSyn 0x5eb7670402 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 = true := by decide
private theorem basis_syn_2 : checkBasisSyn 0x832fe10004 0x4024415a48012bb3b440cf881bfb0da90bb6ef1bd0fe88c244fe18a8758059846463785bac17be39d16f4c9d2816f250a52aa03112c7b608cfe09ae2a3f62d7809c85ed28090c885b11d31e7d05051a3e68f1650250a8cd0940195ea25d32374729b6bb7b41847852d32e157c3ee503655a73d4f17d782da1fc7dd6ab3442ab03e2c02921f8560a8fb0705348088e05eec4f2a6853f32ec1c1a8d880180021100b02b43060819546a71210a17b104f8827d1752f9262161354a2d7cba8b6664c37152b204d0163719378520728a42361252a5e8f644d3a27b5bfe242978698ec25f06b0b21661c60e825f72d1021018a0786f95821120820982530690601c118 = true := by decide
private theorem basis_syn_3 : checkBasisSyn 0xa12470408 0x212ad6a92e03497be3d08f501609654712d65d5d85ac08a8258f9b525970c8404924f018bef2842a26d22f7195e6ee53dff830b091d48e82661e35c9d7883880073a82bd537d26025c850e6ffe3d13deb0a88f7c1c6b9bd7207e90b3f044daf077f616014d1ef703c808afb4ba3a43d9bc0828aa73d38b9d8d0fa9013866af2c0850c89a331805314eca67a60555d85112d84d5a110d8c05aa4640b25536255003884daed2174a16b2b29a50feb8809eded6f0e584a0379a8b0b2c62d0ff02143218393f861d8ec002f0be2da512c874045ddd2c46c298841a0a04aa67db81bc52217e6d21120601468dcd868440619e5842bd4381980661620f9b039240418c = true := by decide
private theorem basis_syn_4 : checkBasisSyn 0x4a53090010 0x4a4713e62908aaa1da0cd929f5a55e093be750a572b10e0c5eca93ac5e038a4000053138894223991c288ec2484424d2aaaa4a0f3493e01deec40d844b1c930084aacf9b5813dd4d9123283da0581746a87fe62845bc6e734be8a8b2754d20c717d1df8fe181ce53968a942407e184e95aafce31103c28c4d67ec1a5447ae6c58ad27104a0163d0520aa59f81f871dbd6ce2a3875709cc58a8802c05546d5d44b7234b05d96c166b6a01330f500afa406c2601596286e2a7ba28de838b757d83705eba408055d404b084e05aaa363426139474060c01a271e27eeda5322b5dc20c3433820e41400eaa0f585140041900a1695d920120001f802b6800a008190 = true := by decide
private theorem basis_syn_5 : checkBasisSyn 0xbdcac80020 0x2254595e9267ccec7fb2490aacb097e92213e727fb327758dd3a31021db050e00f087073da9e0269a4d00ce0bea130346de66b7ce1303e953ba8c039901dcb1011efb92a1100f5a9d49aa413cff8d0a8c9d0d97faec53a5f3c41af1370838f880c5349c0e2612c317ef26e1e3eb5c84bd47a9baa8799621fec715cf8ea2ef9747f6f2977527a937645182a0241f9dc4353c706ff614eaa8efb6283d340351458637809669b6b484592b21370be8cc994e27bb1453e459410d98925abd4fb021c429af8a908685908167f5c44db224a4730fd318828a85e7ba9e1eab8e74ac9542a51556ea01604016ba862901420601028d5541aa0001460e80a9a4114008184 = true := by decide
private theorem basis_syn_6 : checkBasisSyn 0x5c13050040 0x7f1827121e81076b9dfa0f1295921d60892acfac7094681071f630caefb1698461031bc4b6e73d9cd9af6c69ec3bda87afd98821d2ce3c9690c9d3dae5e7e798005afeab1679af41fbd79a2607ddd1f7a80c9a002161842d82a919c02842d53023a3db3c52600f8035e861478dde90dd0587b5cf13f3524e1be67e029157823819ac86e90b940b18d26f21bf01fc7013ab493e7075b4366488201ab25955c5d46316b1907d014452b3b09b31bd10ef24e1f3401c1231368b2da099f8502355cc67a7120f476059f5cf371e03e37b3b376410de23444050f18025e2e82171313050c0ac4481961661878d35879660611e58deecdfa11212412807a30290400018 = true := by decide
private theorem basis_syn_7 : checkBasisSyn 0x914dce0080 0x36d21661f392424a6292ad8a16fbc07b193c002c3129691818cf08bafe90cd84254e05a8131c89d2bf3aa23ee13176c828481f019b6b22f6a1d083e050e60fa069a55c86a5082357d2b81d41cdf8d1213987a2281514c36a8a100dbb8fd186642178c2384e6ee0d3ee924dd18dcff1ec29977bc2843231c633fe4de3b556680427ffa96f1810102041f2cf140405219611987fad50868e8a53ccc511000121042162360e9604402693d20824361c471039bf61e82efdda2302a047c12c24021052aac28010688bc05dcf362d6404a32125411cc55acac6f2b9a3e240948408ec25306b03c080120029705d869021010a2786f84860981200d05024c28401c108 = true := by decide
private theorem basis_syn_8 : checkBasisSyn 0xca6f6c0100 0x41f02957f215aeb815c717aa9c3038edcfa3e270f40578d0cfb690c075a0e194061eee60409f1a2a92e547eabdd53e3b6984ed798232341d13ca62a2e4c057187b8afc95d09c91965f2890582b9dd0ad4c54d7666bd88b98e1a92cea1ebba7e42d73db074376a0d6e297d3c3b712476681dd1023ff3b4a5797f76fea8d525110263644162097ec8895ffa012affafbe5fe410021477b14c9ddcce38819112100439273b830938720fdf50ce536b8e6be459e311d825f33dbe521ff9be8920214223a3b37db79a03597bf1b128e93e9e9656a9999380d6a77a5b9e062f3d38c2450332c3f607608607ff880680c60c09e7a827d8060001c61927811691e404188 = true := by decide
private theorem basis_syn_9 : checkBasisSyn 0xd51c070200 0x30800ae1e11591e38c2de2b1195ac0bae641b80594c381404632a70afc92f0a02f2d314077040fc6ca680681bb12e6b5e746444c48acbc6057831dfac723c9600c084bada413aeeeef8d081d345d428f93238855a817230503bb23082f2488145fabbd395882bfe1d07f778e20d04d0fa460bcac36bcb340d140ec4a049f38dc5bac46e18f9011497ca209092e8b4ba0040042f2748518240c841c12d154c4cc218e81e0bf950c67fb0546707910ad386507851a069a22092b0a39a870e9358462a8390555159169d9b0b17d15ddea8a45043f8256eb800d0c7de6ea32fee5507fa2d51dc1960441905ddd551841a0825757008be1920441607782001a41c004 = true := by decide
private theorem basis_syn_10 : checkBasisSyn 0x1e26630800 0x601af819bd7766566d720b52b91107bbef275ffc385d667a297521009cf3bce06f46033d9e64869aa398ae91972ba405f3fefbdc52f838fea98c59799143abb8117a83ed37f3cd6a54ddb4a7d7e8d1ae38ddab4dafebfbdd02409ac050d7ad80568a1c2ed2e6a9a7fada4ff96ff6e915f030fe63a6469119c074fce21aae6b4c43f52feb99728166c698632bc551fc4bc30f4e1f65bc2ccf796a8113c43705dc2aea01fedf6158079630d2d1430aa5b426bb515186a7fc3afd0aa9e3dca5100c509af8a51e6d79d85fbf4e46ec036a426040e5c91d896efa2bb5e6e8c343c5582087473cc1820a212ff5f2ba94004110281585db41021e61f0f796eb9a008080 = true := by decide
private theorem basis_syn_11 : checkBasisSyn 0x1600ca1000 0x72dace5dc3f19f1e6ca05c41af502a5bb1a5181dbf0b174298f5ad502817bc940bd4797654f91ff3ab27d7611b1ecef8f9fe1548b3f818658126515ae518007809bfc23c926a9e16dc1596b4105561fa7007e936296bd3870a3c20cb1550d2885fbe29a558878592b062d2fb21dd35e5907064328718d865fc078490388a97e0587e82969f6c017ea7c7cb8d46846c16fe882a13405984851ace03a28d1211804006391e50fd545318824a50c61e8b2824cfe41caa224ba2c702f640485a765c050510139c09cd4011f834283eddd91074fd5f61372b922206580a30445c18447f15952661061001e875b88102410106550b91d64180044090f52d8016418194 = true := by decide
private theorem basis_syn_12 : checkBasisSyn 0x6a09692000 0x26226c6b7be75e5c68f2da93b409675444b98f3cc86667b8101f3548d850d0546f74671b9e0a8463331a8f3331e7be158be6fad8c0889af0382659b19733e20068af9afdf410cd468aafa60efdf5d0f709883e28654adbfd7c6b99886c9b550452c3d089b2729990baf2e7915fbbd1f5d42a42213e76a81e2d25a0628231023037eecaf5356167a62fb24aa4440dcc5c930726ae61b70447698aa03b1563c1142a8232b6c663835021d0133445b6cf8aa3f19541ba55fffb1183ca0baccc61d475b7393e947011005fb7722875366956250459f91f2adc75a3cc0262d3beb0085fe51269c1e2140101550a00004121965f428542e182106118dd35c100414094 = true := by decide
private theorem basis_syn_13 : checkBasisSyn 0x5021644000 0x30decdcefc76e7f7f01a425820329222ff636ab6fbc3771aec031292a6126d80466a21907ef62d4ca970a049423392b9f63c5c4933fea49f76c51e68134866a00cb57601a6f270d487cd959c3db0832ef82d714e093f548acc04b50b3e5227985adcd13b22e123c461b0247f1d61229e55d570c8c8fc8243f2a0a4daaf88954077c9ede999e970f71902cb39c0a5258080891451045f80a1128a011884121084217249b6a66891630402c0c1f8846c188208e158a84a6a68a0238c0048c812004288ea8d557024f1cd4d90020102220530b514c1340162f282180850464a88442211156ec1e40e602975122a9020201008c75508c1001a01927d0caa94008184 = true := by decide
private theorem basis_syn_14 : checkBasisSyn 0xe06898000 0x169ae4cdfce7cc55a41f88e8ba689a8e6c5c9af92da8f67aba399ba08bc1895061274bd60a6313a75a1d468cdbe946c55570fc8541af8a9575755609f75bef600c152dade6e09c6ebf50808109bd928cde2b4a1f7825332fefef9509cdff0d04056ebd89366fda87808707be3c2791b4399f080faef25100aef962a1112ceeb401bdab71347c1d377e874039eca70e66ad997d5163f1986c778ebb284d2704cc63fe88f8c6fb1a1546158650b9a600aa1e7cc4e32ea3324808a9ebf138ed704c5787faa40265d60c5fb7b37c67c988db51b7f036238fd8583fbfe4a8930bdd180296d21a808610001500e8500820a10022c3c0d0808a144170aaba400e000014 = true := by decide
private theorem basis_syn_15 : checkBasisSyn 0x1fec300000 0x3e3849496e935fab9595c5399629354c56b9b54da7a380aa3bae9912d9b0d8304745e559bcea85225a928f7b0de6b6d88bff205cb15c0684394e60ead00879406e1fbfd4d6e460fe60bfa34fee30d3d22d88a7798461fb72391796a934e5d8d807e76c08cb17b337ca15e5886a3fd97a75ba68c483526b1f2d6749f8ba0aadb403b769f521080619009aa1bfad7bd27f178e6c99530c8c805f86dbb00403319c6a788a68969f5e17d4f795058434c0b642fe51473ea75f3293a873cb8092505c459ffab09414cc584afadf57f7b79ad9549b3cea5ce51a0baff1ec30a716d0005d404008e19214207afd67d41e61e1125dcfc4dcc1100460c8753cc100410010 = true := by decide

private theorem evalListXor_syn900_match :
    ∀ (qs ss : List Nat) (idx accQ accS : Nat),
    qs.length = ss.length →
    (∀ i, i < qs.length → checkBasisSyn (qs.getD i 0) (ss.getD i 0) = true) →
    (∀ b r, 1 ≤ b → b < 256 → r < 8 → accS.testBit ((b - 1) + 256 * r) = synBit900 accQ b r) →
    ∀ b r, 1 ≤ b → b < 256 → r < 8 →
      (evalListXor ss idx accS).testBit ((b - 1) + 256 * r) = synBit900 (evalListXor qs idx accQ) b r
  | [], [], _, accQ, accS, _, _, hacc, b, r, hb1, hb2, hr => hacc b r hb1 hb2 hr
  | _ :: _, [], _, _, _, hlen, _, _, _, _, _, _, _ => by simp at hlen
  | [], _ :: _, _, _, _, hlen, _, _, _, _, _, _, _ => by simp at hlen
  | q :: qrest, s :: srest, idx, accQ, accS, hlen, hchk, hacc, b, r, hb1, hb2, hr => by
    have hlen' : qrest.length = srest.length := by simp at hlen; exact hlen
    dsimp only [evalListXor]; rw [hlen']
    split
    · apply evalListXor_syn900_match qrest srest idx (accQ ^^^ q) (accS ^^^ s) hlen'
      · intro i hi; exact hchk (i + 1) (by simp; omega)
      · intro b' r' hb1' hb2' hr'
        rw [Nat.testBit_xor, synBit900_xor accQ q b' r' hb2', hacc b' r' hb1' hb2' hr']
        have h0 := hchk 0 (by simp)
        simp only [List.getD_cons_zero] at h0
        rw [checkBasisSyn_spec q s h0 b' r' hb1' hb2' hr']
      · exact hb1
      · exact hb2
      · exact hr
    · apply evalListXor_syn900_match qrest srest idx accQ accS hlen'
      · intro i hi; exact hchk (i + 1) (by simp; omega)
      · exact hacc
      · exact hb1
      · exact hb2
      · exact hr

private theorem evalSlice_syn_match (idx : Nat) :
    ∀ b r, 1 ≤ b → b < 256 → r < 8 →
      (evalSliceS idx).testBit ((b - 1) + 256 * r) = synBit900 (evalSliceQ idx) b r := by
  unfold evalSliceQ evalSliceS
  apply evalListXor_syn900_match B_INNER S_INNER (idx &&& 0xfff) _ _ rfl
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
  · apply evalListXor_syn900_match B_OUTER.reverse S_OUTER.reverse _ PART_900 PART_SYN_900 rfl
    · intro i hi
      match i, hi with
      | 0, _ => exact basis_syn_15
      | 1, _ => exact basis_syn_14
      | 2, _ => exact basis_syn_13
      | 3, _ => exact basis_syn_12
    · intro b r hb1 hb2 hr
      exact checkPartSyn900_spec PART_900 PART_SYN_900 part900_syn b r hb1 hb2 hr

private theorem baseQ_eq_8 : evalListXor B_OUTER.reverse 8 PART_900 = 0x5a2d7b0000 := by decide
private theorem baseS_eq_8 : evalListXor S_OUTER.reverse 8 PART_SYN_900 = 0xeb4effaa714a41a3cbd74e01510dd55034bd593f40380827ea0a7e009c505e00f99bf77a509340dd047d82fa86a8819fc65e7dd8a3b18e44e67277124981d7063c527e9408c06383defb86dec5d302e80a53d554c0c7ef589fb010050b9089426c939e1891015153b5515766ad926c13195ee5fd1904135e2c267e2597429d04b27e5e77b1c1f605175811daaafa278ac064e6f443d18e77d0ebfd35d3604d8697ccbd08b945a066ed58f753f26a5aa241d9107aab4f838bb28a9fbfc6f504877b5d2a51611e9dc0008757e02c9bac96104b4da1f02aeab27ade2e8d0c9511802a5d625c1040a213c75f8fa9a208000029c419e61820e61b2d79eeb92004094 := by decide
private theorem chunk_8_0 : checkChunk [38, 304, 651, 1507, 2227, 2480] S_INNER_10 0 0xeb4effaa714a41a3cbd74e01510dd55034bd593f40380827ea0a7e009c505e00f99bf77a509340dd047d82fa86a8819fc65e7dd8a3b18e44e67277124981d7063c527e9408c06383defb86dec5d302e80a53d554c0c7ef589fb010050b9089426c939e1891015153b5515766ad926c13195ee5fd1904135e2c267e2597429d04b27e5e77b1c1f605175811daaafa278ac064e6f443d18e77d0ebfd35d3604d8697ccbd08b945a066ed58f753f26a5aa241d9107aab4f838bb28a9fbfc6f504877b5d2a51611e9dc0008757e02c9bac96104b4da1f02aeab27ade2e8d0c9511802a5d625c1040a213c75f8fa9a208000029c419e61820e61b2d79eeb92004094 = true := by decide
private theorem chunk_8_1 : checkChunk [38, 304, 651, 1507, 2227, 2480] S_INNER_10 1 0x62c6161797e1aa7e25d7fd2abe3b17daecb24f3659267670f7f91d20bb34aca02d9e54abff0a8ebb92eabeb7f737a464adc01f10c9b116fb9b3a5168c55bc2f87042e29415819b42083d281603cda0a3dc517102b3c9499a432caf41b0662d900fae3d9f966fad36e2bdbf973fac7fc18c4062387b8812fd1c3b0e432800d7ac3f93a3fd13fbe8b68698650feff79e33069f357622cb800b0640048b1101009c20f84ee8e6e9c942ede794a58c8a0c1c3f41519c8447ccf9940920128492544c659ff882556d7cf5ccf76d7a9480688a30fb47c93fa7f4f81c5a04600602908008040008e1e61e61d3d5a8eb8c00c0042000011361881e6142fd2dab82000010 = true := by decide
private theorem chunk_8_2 : checkChunk [38, 304, 651, 1507, 2227, 2480] S_INNER_10 2 0x4e62a2a4ec018dd067508a5812f9650ad44afd5811541980bd371e18606470f04ce9c728821a8868f5e23d1234300045378b919051e88883031ebda3872db8886aeac0ab909cde85f8aa8f63de15b1f4b9aacc02b45a9af7507b17fbe700da6050530b655f1858f52e3223369a4818164c32891fafd4a8785d2db7cb76222a74536f237d5c896be8af586aaf81d8d99186902deb7135ae4532a659f8453725d823ea8b767985cd7414729b3478900c2c98deb5bc862d35520e8b9c7ad0cb32044292e89dd1009aa593723c6da085b036640558ae5aca90a91e0a00c8474e897427117d6ec066164002d05f868601410a0518b9c460980220605aaa039401818c = true := by decide
private theorem chunk_8_3 : checkChunk [38, 304, 651, 1507, 2227, 2480] S_INNER_10 3 0x22105b49dcf483b47e3a0392b9d2af853bb367fdbc71ef72346ea4d8d295d9b06eee2cf4d81932deb74f5b8a6b6d2c38662e695d1262869cd643cbba66ee6700796d05d6c59143ffcd781f1831852179e55e80554b9fad989aacb9ba07dfff6479340f1b4067e0d6f7da89d7cf3d4116f1e7057805ccfbb0a3d4de6a0756d40827db6567346e9c3e78b58ebdc480e5da2c0956f217c336a949e8e2a00900219c6a6e0e4e14f85e30974080e4cb3ca59a83827527a8de019321aa1593a836360050b8c2ba927c0f8c5f8d246936cc627535faabbd7a6fcafa25fde640918548ec2db0ab43e0840200ed700f979021010e2784f94960921220907019438401c108 = true := by decide
theorem chunk_8 : checkChunk [38, 304, 651, 1507, 2227, 2480] S_INNER 0 0xeb4effaa714a41a3cbd74e01510dd55034bd593f40380827ea0a7e009c505e00f99bf77a509340dd047d82fa86a8819fc65e7dd8a3b18e44e67277124981d7063c527e9408c06383defb86dec5d302e80a53d554c0c7ef589fb010050b9089426c939e1891015153b5515766ad926c13195ee5fd1904135e2c267e2597429d04b27e5e77b1c1f605175811daaafa278ac064e6f443d18e77d0ebfd35d3604d8697ccbd08b945a066ed58f753f26a5aa241d9107aab4f838bb28a9fbfc6f504877b5d2a51611e9dc0008757e02c9bac96104b4da1f02aeab27ade2e8d0c9511802a5d625c1040a213c75f8fa9a208000029c419e61820e61b2d79eeb92004094 = true := by
  have hx0 : (0xeb4effaa714a41a3cbd74e01510dd55034bd593f40380827ea0a7e009c505e00f99bf77a509340dd047d82fa86a8819fc65e7dd8a3b18e44e67277124981d7063c527e9408c06383defb86dec5d302e80a53d554c0c7ef589fb010050b9089426c939e1891015153b5515766ad926c13195ee5fd1904135e2c267e2597429d04b27e5e77b1c1f605175811daaafa278ac064e6f443d18e77d0ebfd35d3604d8697ccbd08b945a066ed58f753f26a5aa241d9107aab4f838bb28a9fbfc6f504877b5d2a51611e9dc0008757e02c9bac96104b4da1f02aeab27ade2e8d0c9511802a5d625c1040a213c75f8fa9a208000029c419e61820e61b2d79eeb92004094 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x4e62a2a4ec018dd067508a5812f9650ad44afd5811541980bd371e18606470f04ce9c728821a8868f5e23d1234300045378b919051e88883031ebda3872db8886aeac0ab909cde85f8aa8f63de15b1f4b9aacc02b45a9af7507b17fbe700da6050530b655f1858f52e3223369a4818164c32891fafd4a8785d2db7cb76222a74536f237d5c896be8af586aaf81d8d99186902deb7135ae4532a659f8453725d823ea8b767985cd7414729b3478900c2c98deb5bc862d35520e8b9c7ad0cb32044292e89dd1009aa593723c6da085b036640558ae5aca90a91e0a00c8474e897427117d6ec066164002d05f868601410a0518b9c460980220605aaa039401818c := by decide
  have hx1 : (0xeb4effaa714a41a3cbd74e01510dd55034bd593f40380827ea0a7e009c505e00f99bf77a509340dd047d82fa86a8819fc65e7dd8a3b18e44e67277124981d7063c527e9408c06383defb86dec5d302e80a53d554c0c7ef589fb010050b9089426c939e1891015153b5515766ad926c13195ee5fd1904135e2c267e2597429d04b27e5e77b1c1f605175811daaafa278ac064e6f443d18e77d0ebfd35d3604d8697ccbd08b945a066ed58f753f26a5aa241d9107aab4f838bb28a9fbfc6f504877b5d2a51611e9dc0008757e02c9bac96104b4da1f02aeab27ade2e8d0c9511802a5d625c1040a213c75f8fa9a208000029c419e61820e61b2d79eeb92004094 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x62c6161797e1aa7e25d7fd2abe3b17daecb24f3659267670f7f91d20bb34aca02d9e54abff0a8ebb92eabeb7f737a464adc01f10c9b116fb9b3a5168c55bc2f87042e29415819b42083d281603cda0a3dc517102b3c9499a432caf41b0662d900fae3d9f966fad36e2bdbf973fac7fc18c4062387b8812fd1c3b0e432800d7ac3f93a3fd13fbe8b68698650feff79e33069f357622cb800b0640048b1101009c20f84ee8e6e9c942ede794a58c8a0c1c3f41519c8447ccf9940920128492544c659ff882556d7cf5ccf76d7a9480688a30fb47c93fa7f4f81c5a04600602908008040008e1e61e61d3d5a8eb8c00c0042000011361881e6142fd2dab82000010 := by decide
  have hx2 : (0x4e62a2a4ec018dd067508a5812f9650ad44afd5811541980bd371e18606470f04ce9c728821a8868f5e23d1234300045378b919051e88883031ebda3872db8886aeac0ab909cde85f8aa8f63de15b1f4b9aacc02b45a9af7507b17fbe700da6050530b655f1858f52e3223369a4818164c32891fafd4a8785d2db7cb76222a74536f237d5c896be8af586aaf81d8d99186902deb7135ae4532a659f8453725d823ea8b767985cd7414729b3478900c2c98deb5bc862d35520e8b9c7ad0cb32044292e89dd1009aa593723c6da085b036640558ae5aca90a91e0a00c8474e897427117d6ec066164002d05f868601410a0518b9c460980220605aaa039401818c ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x22105b49dcf483b47e3a0392b9d2af853bb367fdbc71ef72346ea4d8d295d9b06eee2cf4d81932deb74f5b8a6b6d2c38662e695d1262869cd643cbba66ee6700796d05d6c59143ffcd781f1831852179e55e80554b9fad989aacb9ba07dfff6479340f1b4067e0d6f7da89d7cf3d4116f1e7057805ccfbb0a3d4de6a0756d40827db6567346e9c3e78b58ebdc480e5da2c0956f217c336a949e8e2a00900219c6a6e0e4e14f85e30974080e4cb3ca59a83827527a8de019321aa1593a836360050b8c2ba927c0f8c5f8d246936cc627535faabbd7a6fcafa25fde640918548ec2db0ab43e0840200ed700f979021010e2784f94960921220907019438401c108 := by decide
  have h01 : checkChunk [38, 304, 651, 1507, 2227, 2480] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0xeb4effaa714a41a3cbd74e01510dd55034bd593f40380827ea0a7e009c505e00f99bf77a509340dd047d82fa86a8819fc65e7dd8a3b18e44e67277124981d7063c527e9408c06383defb86dec5d302e80a53d554c0c7ef589fb010050b9089426c939e1891015153b5515766ad926c13195ee5fd1904135e2c267e2597429d04b27e5e77b1c1f605175811daaafa278ac064e6f443d18e77d0ebfd35d3604d8697ccbd08b945a066ed58f753f26a5aa241d9107aab4f838bb28a9fbfc6f504877b5d2a51611e9dc0008757e02c9bac96104b4da1f02aeab27ade2e8d0c9511802a5d625c1040a213c75f8fa9a208000029c419e61820e61b2d79eeb92004094 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_8_0, by rw [hx1]; exact chunk_8_1⟩
  have h23 : checkChunk [38, 304, 651, 1507, 2227, 2480] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x4e62a2a4ec018dd067508a5812f9650ad44afd5811541980bd371e18606470f04ce9c728821a8868f5e23d1234300045378b919051e88883031ebda3872db8886aeac0ab909cde85f8aa8f63de15b1f4b9aacc02b45a9af7507b17fbe700da6050530b655f1858f52e3223369a4818164c32891fafd4a8785d2db7cb76222a74536f237d5c896be8af586aaf81d8d99186902deb7135ae4532a659f8453725d823ea8b767985cd7414729b3478900c2c98deb5bc862d35520e8b9c7ad0cb32044292e89dd1009aa593723c6da085b036640558ae5aca90a91e0a00c8474e897427117d6ec066164002d05f868601410a0518b9c460980220605aaa039401818c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_8_2, by rw [hx2]; exact chunk_8_3⟩
  change checkChunk [38, 304, 651, 1507, 2227, 2480] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0xeb4effaa714a41a3cbd74e01510dd55034bd593f40380827ea0a7e009c505e00f99bf77a509340dd047d82fa86a8819fc65e7dd8a3b18e44e67277124981d7063c527e9408c06383defb86dec5d302e80a53d554c0c7ef589fb010050b9089426c939e1891015153b5515766ad926c13195ee5fd1904135e2c267e2597429d04b27e5e77b1c1f605175811daaafa278ac064e6f443d18e77d0ebfd35d3604d8697ccbd08b945a066ed58f753f26a5aa241d9107aab4f838bb28a9fbfc6f504877b5d2a51611e9dc0008757e02c9bac96104b4da1f02aeab27ade2e8d0c9511802a5d625c1040a213c75f8fa9a208000029c419e61820e61b2d79eeb92004094 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_8_hit_0_q : evalListXor B_INNER 38 0x5a2d7b0000 = 0xcd041a0a40 := by decide
private theorem chunk_8_hit_0_a : checkWit900 0xcd041a0a40 true 2 [0, 2, 4, 59, 6, 25, 36, 14, 75, 83, 66, 7, 19, 32, 48, 58] [4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18, 19, 25, 26, 27, 32, 34, 36, 39, 41, 45, 46, 49, 52, 54, 56, 63, 71, 78, 84, 85, 86, 92, 93, 94, 95, 100, 102, 109, 111, 113, 115, 119] = true := by decide
private theorem chunk_8_hit_0_b : checkWit900 (sig900Inv 0xcd041a0a40) true 238 [0, 1, 2, 72, 3, 16, 52, 34, 67, 7, 41, 80, 17, 24, 46] [1, 2, 5, 15, 19, 23, 24, 25, 32, 35, 36, 40, 43, 44, 46, 53, 54, 56, 58, 61, 62, 66, 73, 76, 79, 83, 86, 87, 93, 96, 100, 106, 111, 112, 117, 120, 123, 128, 129, 130, 137, 138, 142] = true := by decide
private theorem chunk_8_hit_1_q : evalListXor B_INNER 304 0x5a2d7b0000 = 0x9d61f704c8 := by decide
private theorem chunk_8_hit_1_a : checkWit900 0x9d61f704c8 true 58 [0, 5, 6, 14, 64, 80, 18, 28, 22, 82, 31, 52, 36] [4, 5, 9, 11, 12, 16, 19, 21, 25, 26, 31, 38, 39, 40, 42, 43, 46, 48, 52, 53, 54, 58, 60, 64, 65, 70, 71, 73, 78, 80, 87, 90, 93, 98, 99, 100, 101, 103, 107, 115, 121, 122, 123] = true := by decide
private theorem chunk_8_hit_1_b : checkWit900 (sig900Inv 0x9d61f704c8) true 144 [0, 3, 7, 32, 45, 40, 9, 14, 28, 11, 18, 26, 41] [3, 4, 8, 12, 18, 20, 21, 22, 24, 25, 30, 31, 33, 40, 41, 42, 46, 47, 50, 63, 65, 67, 69, 72, 73, 78, 82, 83, 89, 99, 101, 104, 110, 112, 116, 117, 118, 126, 127, 128, 132, 133, 138] = true := by decide
private theorem chunk_8_hit_2_q : evalListXor B_INNER 651 0x5a2d7b0000 = 0x5118561914 := by decide
private theorem chunk_8_hit_2_a : checkWit900 0x5118561914 true 90 [0, 1, 4, 18, 5, 13, 6, 23, 68, 44, 40, 46, 14, 42, 48] [5, 8, 9, 12, 14, 17, 22, 27, 28, 39, 40, 41, 43, 44, 46, 49, 50, 54, 56, 59, 60, 61, 63, 64, 68, 70, 73, 75, 77, 83, 89, 98, 100, 102, 103, 105, 107, 112, 114, 115, 118, 121, 124] = true := by decide
private theorem chunk_8_hit_2_b : checkWit900 (sig900Inv 0x5118561914) true 86 [0, 2, 3, 29, 8, 9, 20, 54, 21, 49, 23, 84, 7, 24] [1, 3, 5, 8, 10, 14, 21, 22, 26, 28, 30, 32, 34, 38, 43, 45, 47, 50, 52, 55, 56, 61, 62, 74, 82, 88, 95, 97, 98, 101, 102, 105, 110, 113, 118, 122, 125, 131, 132, 144, 151, 155, 156] = true := by decide
private theorem chunk_8_hit_3_q : evalListXor B_INNER 1507 0x5a2d7b0000 = 0xad2436187a := by decide
private theorem chunk_8_hit_3_a : checkWit900 0xad2436187a false 0 [0, 6, 9, 59, 63, 73] [] = true := by decide
private theorem chunk_8_hit_3_b : checkWit900 (sig900Inv 0xad2436187a) false 0 [0, 3, 8, 18, 15, 24, 74, 78] [] = true := by decide
private theorem chunk_8_hit_4_q : evalListXor B_INNER 2227 0x5a2d7b0000 = 0x4a001018d1 := by decide
private theorem chunk_8_hit_4_a : checkWit900 0x4a001018d1 true 240 [0, 5, 6, 14, 7, 16, 30, 23, 44, 70, 41, 12, 32, 18, 46, 47] [12, 13, 24, 45, 48, 52, 55, 68, 69, 70, 71, 73, 80, 82, 83, 84, 101, 102, 104, 106, 110, 115, 120, 123, 124, 134, 142, 143, 146, 147, 154, 155, 156, 159, 160, 163, 166, 169, 170, 179, 180, 183, 186] = true := by decide
private theorem chunk_8_hit_4_b : checkWit900 (sig900Inv 0x4a001018d1) true 70 [0, 3, 6, 23, 7, 8, 9, 49, 22, 72, 83, 75, 20, 24, 26] [1, 10, 11, 13, 14, 17, 18, 20, 21, 30, 34, 37, 40, 42, 45, 46, 49, 50, 53, 58, 61, 65, 67, 70, 77, 85, 91, 98, 100, 106, 108, 114, 116, 120, 122, 124, 127, 133, 137, 141, 142, 149, 157] = true := by decide
private theorem chunk_8_hit_5_q : evalListXor B_INNER 2480 0x5a2d7b0000 = 0x4834fe04d9 := by decide
private theorem chunk_8_hit_5_a : checkWit900 0x4834fe04d9 false 0 [0, 1, 3, 41, 6, 15, 74, 24, 78] [] = true := by decide
private theorem chunk_8_hit_5_b : checkWit900 (sig900Inv 0x4834fe04d9) false 0 [0, 3, 12, 37, 44, 50, 39] [] = true := by decide
private theorem chunk_8_kill (idx12 α : Nat) (useSig : Bool)
    (h12 : idx12 < 4096) (hα : α < 256)
    (hm0 : M0_q40_900 (evalSliceQ ((8 <<< 12) ||| idx12)) ≥ 39) :
    let q' := if useSig then sig900Inv (evalSliceQ ((8 <<< 12) ||| idx12)) else evalSliceQ ((8 <<< 12) ||| idx12)
    (∃ k, k < 85 ∧ PH60_from_q40_900 q' α (mu85 k) = 0) ∨ cntN40nz_q40_900 q' α ≥ 43 := by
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
  have hqeq : evalSliceQ ((8 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x5a2d7b0000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 8 = 8 from rfl, baseQ_eq_8]
  have hseq : evalSliceS ((8 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0xeb4effaa714a41a3cbd74e01510dd55034bd593f40380827ea0a7e009c505e00f99bf77a509340dd047d82fa86a8819fc65e7dd8a3b18e44e67277124981d7063c527e9408c06383defb86dec5d302e80a53d554c0c7ef589fb010050b9089426c939e1891015153b5515766ad926c13195ee5fd1904135e2c267e2597429d04b27e5e77b1c1f605175811daaafa278ac064e6f443d18e77d0ebfd35d3604d8697ccbd08b945a066ed58f753f26a5aa241d9107aab4f838bb28a9fbfc6f504877b5d2a51611e9dc0008757e02c9bac96104b4da1f02aeab27ade2e8d0c9511802a5d625c1040a213c75f8fa9a208000029c419e61820e61b2d79eeb92004094 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 8 = 8 from rfl, baseS_eq_8]
  have hcc := checkChunk_spec [38, 304, 651, 1507, 2227, 2480] S_INNER 0 0xeb4effaa714a41a3cbd74e01510dd55034bd593f40380827ea0a7e009c505e00f99bf77a509340dd047d82fa86a8819fc65e7dd8a3b18e44e67277124981d7063c527e9408c06383defb86dec5d302e80a53d554c0c7ef589fb010050b9089426c939e1891015153b5515766ad926c13195ee5fd1904135e2c267e2597429d04b27e5e77b1c1f605175811daaafa278ac064e6f443d18e77d0ebfd35d3604d8697ccbd08b945a066ed58f753f26a5aa241d9107aab4f838bb28a9fbfc6f504877b5d2a51611e9dc0008757e02c9bac96104b4da1f02aeab27ade2e8d0c9511802a5d625c1040a213c75f8fa9a208000029c419e61820e61b2d79eeb92004094 chunk_8 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((8 <<< 12) ||| idx12)) (evalSliceS ((8 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([38, 304, 651, 1507, 2227, 2480] : List Nat) := by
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
    dsimp only
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqeq, chunk_8_hit_0_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_8_hit_0_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_8_hit_0_b α hα
    · rw [hqeq, chunk_8_hit_1_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_8_hit_1_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_8_hit_1_b α hα
    · rw [hqeq, chunk_8_hit_2_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_8_hit_2_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_8_hit_2_b α hα
    · rw [hqeq, chunk_8_hit_3_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_8_hit_3_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_8_hit_3_b α hα
    · rw [hqeq, chunk_8_hit_4_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_8_hit_4_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_8_hit_4_b α hα
    · rw [hqeq, chunk_8_hit_5_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_8_hit_5_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_8_hit_5_b α hα

private theorem baseQ_eq_9 : evalListXor B_OUTER.reverse 9 PART_900 = 0x3024122000 := by decide
private theorem baseS_eq_9 : evalListXor S_OUTER.reverse 9 PART_SYN_900 = 0x28968391dcf3fa46544fae73a119ba0147f25aaf3c65e73a6ebf92a8d195d5b460edd86c3b03b06ee35d571c998d360c77831d054ab3821476417ec0b3abff700b6abd14b49ccb7eb7401e6311a8e0d9892d037d2946a508f59098883c225d90740ae9683b628c8581a7f2e73562f734e5bfac7eefe6e92bcfe7c780db452be07cc92f124e7d78c67ec7cbb9eea26e243f0168c1258a1ca014841fe84855c5cc43fef9664df7d9564f059c417a906a2087ec044610e107c3aaab63f050a3319c0202eb9b8261f8dc5fbf075677ffd39f4400ed23002872de8461e08a0377e1105d40c44c00e61e203d20f2fa9a61a1965ddec4dc80001e00aa0aab2a92410000 := by decide
private theorem chunk_9_0 : checkChunk [871, 2022, 2742, 3550, 3681, 3685] S_INNER_10 0 0x28968391dcf3fa46544fae73a119ba0147f25aaf3c65e73a6ebf92a8d195d5b460edd86c3b03b06ee35d571c998d360c77831d054ab3821476417ec0b3abff700b6abd14b49ccb7eb7401e6311a8e0d9892d037d2946a508f59098883c225d90740ae9683b628c8581a7f2e73562f734e5bfac7eefe6e92bcfe7c780db452be07cc92f124e7d78c67ec7cbb9eea26e243f0168c1258a1ca014841fe84855c5cc43fef9664df7d9564f059c417a906a2087ec044610e107c3aaab63f050a3319c0202eb9b8261f8dc5fbf075677ffd39f4400ed23002872de8461e08a0377e1105d40c44c00e61e203d20f2fa9a61a1965ddec4dc80001e00aa0aab2a92410000 = true := by decide
private theorem chunk_9_1 : checkChunk [871, 2022, 2742, 3550, 3681, 3685] S_INNER_10 1 0x44e47a7cec06f4224d2527b90a32708ea80bc00a914011c8e7e6286863647cf442ea33b061000ad8a1f03184c6d01a712626e5c809398c0ba31c08d9526820f818ed7869e191560482928e18fe387054d5d94f2ad68392673f4736c9dcfd78945d6ded16241d34a6584f58066017ae34586a201945febae3311eae21aa31d59c087d6908269a8f10a92a2fababfa526f959813d8437c844c6fcaa4b00462c1880a7a7c5e208a4a12cc378791c93cc3969cb0c4dd3e123302858aea19285e35981028c1bcc11d6df593401f52e1b601dc15ff1e30208d288dbf960602d5bc208857e1126120040a60d280a2eb8c41e1927f428451800a0e005a20186a82414084 = true := by decide
private theorem chunk_9_2 : checkChunk [871, 2022, 2742, 3550, 3681, 3685] S_INNER_10 2 0x6840cecf97e6d38c0fa250cba6f0025e90f37264d9327e38ad282b50b834a0a4239da0331c100c0bc6f8b22105d7be50bc6d6b48916012733b38e412101e5a8802455a56648c13c37205296d23e06103b022f22ad110410a2c108e738b9b8f640290dbeced6ac16594c0c4a7c5f3c9e39818cb3e91a20066700817a9f41328446481e98869e80c4e80ea200bc5d515cd15970b451082aa025b2cf9c35054e4cc0968b9c0bfe64e2435a288003d26c3a63b2f20fd3c78caa91f0856717c0753d03725d1a345708ba5ccc54e45d5b3d9604101015745e04cdcbdc602aa94f0397c78f46f0701840241038555868640609c5a5a3c86811a124178879fc29440c118 = true := by decide
private theorem chunk_9_3 : checkChunk [871, 2022, 2742, 3550, 3681, 3685] S_INNER_10 3 0x4323722a713dde816c8d9010ddbc8d17f0ae8c1741788ca247191900ac509e4019a4bef4613b6bd8455d4b95a8a922dedc89385d2ea1c6cee65920bf1dd850011c29f2b31818eb947d7b916cc70f18eecd6be7d2ed57665e6c720326b44aa602bf7df92f21579464d286e46908690e325cd47593bba53ae8ef17e088567d6381035af92010ffb985707c419808d2986bf0e705c767432ee2062429b1c63e08840ec3cf8d29bdd60b69093d08e8a6a102073e066128bfe683029df9804fa57d4250ffb84060c1e8c003a564143fa0b2310fef2446545168f8631e422423bf8e47255b92a21661601ec2505979060209878c67c0b8110024188ad2c828440819c = true := by decide
theorem chunk_9 : checkChunk [871, 2022, 2742, 3550, 3681, 3685] S_INNER 0 0x28968391dcf3fa46544fae73a119ba0147f25aaf3c65e73a6ebf92a8d195d5b460edd86c3b03b06ee35d571c998d360c77831d054ab3821476417ec0b3abff700b6abd14b49ccb7eb7401e6311a8e0d9892d037d2946a508f59098883c225d90740ae9683b628c8581a7f2e73562f734e5bfac7eefe6e92bcfe7c780db452be07cc92f124e7d78c67ec7cbb9eea26e243f0168c1258a1ca014841fe84855c5cc43fef9664df7d9564f059c417a906a2087ec044610e107c3aaab63f050a3319c0202eb9b8261f8dc5fbf075677ffd39f4400ed23002872de8461e08a0377e1105d40c44c00e61e203d20f2fa9a61a1965ddec4dc80001e00aa0aab2a92410000 = true := by
  have hx0 : (0x28968391dcf3fa46544fae73a119ba0147f25aaf3c65e73a6ebf92a8d195d5b460edd86c3b03b06ee35d571c998d360c77831d054ab3821476417ec0b3abff700b6abd14b49ccb7eb7401e6311a8e0d9892d037d2946a508f59098883c225d90740ae9683b628c8581a7f2e73562f734e5bfac7eefe6e92bcfe7c780db452be07cc92f124e7d78c67ec7cbb9eea26e243f0168c1258a1ca014841fe84855c5cc43fef9664df7d9564f059c417a906a2087ec044610e107c3aaab63f050a3319c0202eb9b8261f8dc5fbf075677ffd39f4400ed23002872de8461e08a0377e1105d40c44c00e61e203d20f2fa9a61a1965ddec4dc80001e00aa0aab2a92410000 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x6840cecf97e6d38c0fa250cba6f0025e90f37264d9327e38ad282b50b834a0a4239da0331c100c0bc6f8b22105d7be50bc6d6b48916012733b38e412101e5a8802455a56648c13c37205296d23e06103b022f22ad110410a2c108e738b9b8f640290dbeced6ac16594c0c4a7c5f3c9e39818cb3e91a20066700817a9f41328446481e98869e80c4e80ea200bc5d515cd15970b451082aa025b2cf9c35054e4cc0968b9c0bfe64e2435a288003d26c3a63b2f20fd3c78caa91f0856717c0753d03725d1a345708ba5ccc54e45d5b3d9604101015745e04cdcbdc602aa94f0397c78f46f0701840241038555868640609c5a5a3c86811a124178879fc29440c118 := by decide
  have hx1 : (0x28968391dcf3fa46544fae73a119ba0147f25aaf3c65e73a6ebf92a8d195d5b460edd86c3b03b06ee35d571c998d360c77831d054ab3821476417ec0b3abff700b6abd14b49ccb7eb7401e6311a8e0d9892d037d2946a508f59098883c225d90740ae9683b628c8581a7f2e73562f734e5bfac7eefe6e92bcfe7c780db452be07cc92f124e7d78c67ec7cbb9eea26e243f0168c1258a1ca014841fe84855c5cc43fef9664df7d9564f059c417a906a2087ec044610e107c3aaab63f050a3319c0202eb9b8261f8dc5fbf075677ffd39f4400ed23002872de8461e08a0377e1105d40c44c00e61e203d20f2fa9a61a1965ddec4dc80001e00aa0aab2a92410000 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x44e47a7cec06f4224d2527b90a32708ea80bc00a914011c8e7e6286863647cf442ea33b061000ad8a1f03184c6d01a712626e5c809398c0ba31c08d9526820f818ed7869e191560482928e18fe387054d5d94f2ad68392673f4736c9dcfd78945d6ded16241d34a6584f58066017ae34586a201945febae3311eae21aa31d59c087d6908269a8f10a92a2fababfa526f959813d8437c844c6fcaa4b00462c1880a7a7c5e208a4a12cc378791c93cc3969cb0c4dd3e123302858aea19285e35981028c1bcc11d6df593401f52e1b601dc15ff1e30208d288dbf960602d5bc208857e1126120040a60d280a2eb8c41e1927f428451800a0e005a20186a82414084 := by decide
  have hx2 : (0x6840cecf97e6d38c0fa250cba6f0025e90f37264d9327e38ad282b50b834a0a4239da0331c100c0bc6f8b22105d7be50bc6d6b48916012733b38e412101e5a8802455a56648c13c37205296d23e06103b022f22ad110410a2c108e738b9b8f640290dbeced6ac16594c0c4a7c5f3c9e39818cb3e91a20066700817a9f41328446481e98869e80c4e80ea200bc5d515cd15970b451082aa025b2cf9c35054e4cc0968b9c0bfe64e2435a288003d26c3a63b2f20fd3c78caa91f0856717c0753d03725d1a345708ba5ccc54e45d5b3d9604101015745e04cdcbdc602aa94f0397c78f46f0701840241038555868640609c5a5a3c86811a124178879fc29440c118 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x4323722a713dde816c8d9010ddbc8d17f0ae8c1741788ca247191900ac509e4019a4bef4613b6bd8455d4b95a8a922dedc89385d2ea1c6cee65920bf1dd850011c29f2b31818eb947d7b916cc70f18eecd6be7d2ed57665e6c720326b44aa602bf7df92f21579464d286e46908690e325cd47593bba53ae8ef17e088567d6381035af92010ffb985707c419808d2986bf0e705c767432ee2062429b1c63e08840ec3cf8d29bdd60b69093d08e8a6a102073e066128bfe683029df9804fa57d4250ffb84060c1e8c003a564143fa0b2310fef2446545168f8631e422423bf8e47255b92a21661601ec2505979060209878c67c0b8110024188ad2c828440819c := by decide
  have h01 : checkChunk [871, 2022, 2742, 3550, 3681, 3685] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x28968391dcf3fa46544fae73a119ba0147f25aaf3c65e73a6ebf92a8d195d5b460edd86c3b03b06ee35d571c998d360c77831d054ab3821476417ec0b3abff700b6abd14b49ccb7eb7401e6311a8e0d9892d037d2946a508f59098883c225d90740ae9683b628c8581a7f2e73562f734e5bfac7eefe6e92bcfe7c780db452be07cc92f124e7d78c67ec7cbb9eea26e243f0168c1258a1ca014841fe84855c5cc43fef9664df7d9564f059c417a906a2087ec044610e107c3aaab63f050a3319c0202eb9b8261f8dc5fbf075677ffd39f4400ed23002872de8461e08a0377e1105d40c44c00e61e203d20f2fa9a61a1965ddec4dc80001e00aa0aab2a92410000 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_9_0, by rw [hx1]; exact chunk_9_1⟩
  have h23 : checkChunk [871, 2022, 2742, 3550, 3681, 3685] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x6840cecf97e6d38c0fa250cba6f0025e90f37264d9327e38ad282b50b834a0a4239da0331c100c0bc6f8b22105d7be50bc6d6b48916012733b38e412101e5a8802455a56648c13c37205296d23e06103b022f22ad110410a2c108e738b9b8f640290dbeced6ac16594c0c4a7c5f3c9e39818cb3e91a20066700817a9f41328446481e98869e80c4e80ea200bc5d515cd15970b451082aa025b2cf9c35054e4cc0968b9c0bfe64e2435a288003d26c3a63b2f20fd3c78caa91f0856717c0753d03725d1a345708ba5ccc54e45d5b3d9604101015745e04cdcbdc602aa94f0397c78f46f0701840241038555868640609c5a5a3c86811a124178879fc29440c118 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_9_2, by rw [hx2]; exact chunk_9_3⟩
  change checkChunk [871, 2022, 2742, 3550, 3681, 3685] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x28968391dcf3fa46544fae73a119ba0147f25aaf3c65e73a6ebf92a8d195d5b460edd86c3b03b06ee35d571c998d360c77831d054ab3821476417ec0b3abff700b6abd14b49ccb7eb7401e6311a8e0d9892d037d2946a508f59098883c225d90740ae9683b628c8581a7f2e73562f734e5bfac7eefe6e92bcfe7c780db452be07cc92f124e7d78c67ec7cbb9eea26e243f0168c1258a1ca014841fe84855c5cc43fef9664df7d9564f059c417a906a2087ec044610e107c3aaab63f050a3319c0202eb9b8261f8dc5fbf075677ffd39f4400ed23002872de8461e08a0377e1105d40c44c00e61e203d20f2fa9a61a1965ddec4dc80001e00aa0aab2a92410000 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_9_hit_0_q : evalListXor B_INNER 871 0x3024122000 = 0x85fad73e6c := by decide
private theorem chunk_9_hit_0_a : checkWit900 0x85fad73e6c false 0 [0, 3, 5, 31, 55, 73, 11] [] = true := by decide
private theorem chunk_9_hit_0_b : checkWit900 (sig900Inv 0x85fad73e6c) false 0 [0, 3, 4, 18, 6, 29, 34, 63, 12, 46, 80] [] = true := by decide
private theorem chunk_9_hit_1_q : evalListXor B_INNER 2022 0x3024122000 = 0x871e732a7e := by decide
private theorem chunk_9_hit_1_a : checkWit900 0x871e732a7e true 12 [0, 5, 6, 14, 7, 52, 42, 19, 18, 35, 84, 40, 41, 58, 71] [4, 6, 7, 8, 11, 14, 20, 21, 22, 28, 31, 39, 41, 42, 44, 48, 51, 53, 57, 67, 69, 70, 75, 81, 84, 87, 88, 91, 93, 96, 98, 99, 105, 110, 112, 121, 122, 132, 137, 151, 152, 155, 158] = true := by decide
private theorem chunk_9_hit_1_b : checkWit900 (sig900Inv 0x871e732a7e) true 5 [0, 3, 7, 45, 8, 9, 63, 22, 20, 29, 37, 67, 21, 78] [1, 6, 11, 17, 19, 23, 24, 31, 41, 46, 48, 50, 55, 56, 59, 60, 62, 67, 70, 76, 79, 82, 87, 90, 94, 97, 99, 103, 107, 110, 111, 117, 118, 119, 121, 122, 127, 133, 135, 137, 138, 140, 144] = true := by decide
private theorem chunk_9_hit_2_q : evalListXor B_INNER 2742 0x3024122000 = 0x603a552ad5 := by decide
private theorem chunk_9_hit_2_a : checkWit900 0x603a552ad5 true 92 [0, 3, 4, 61, 6, 16, 74, 76, 9, 15, 48, 40, 35, 72] [3, 6, 7, 8, 11, 14, 20, 28, 30, 31, 36, 37, 40, 41, 42, 44, 51, 53, 57, 63, 66, 67, 70, 71, 75, 80, 81, 83, 87, 91, 93, 96, 97, 101, 105, 112, 122, 129, 132, 139, 144, 145, 152] = true := by decide
private theorem chunk_9_hit_2_b : checkWit900 (sig900Inv 0x603a552ad5) true 136 [0, 2, 3, 25, 8, 36, 53, 22, 50, 59, 27, 20, 24, 29, 37, 47] [6, 12, 17, 19, 23, 24, 41, 46, 48, 50, 51, 55, 56, 57, 59, 60, 67, 70, 71, 72, 76, 77, 79, 81, 82, 83, 87, 90, 94, 103, 107, 110, 111, 114, 118, 119, 121, 129, 132, 133, 135, 136, 138] = true := by decide
private theorem chunk_9_hit_3_q : evalListXor B_INNER 3550 0x3024122000 = 0x9c06352bbb := by decide
private theorem chunk_9_hit_3_a : checkWit900 0x9c06352bbb true 166 [0, 1, 2, 31, 64, 5, 14, 33, 41, 18, 28, 75, 69] [4, 6, 9, 11, 15, 20, 21, 23, 29, 31, 36, 38, 40, 42, 43, 45, 48, 49, 50, 52, 56, 58, 59, 65, 67, 68, 70, 74, 80, 82, 87, 88, 90, 91, 93, 97, 99, 100, 102, 103, 104, 111, 123] = true := by decide
private theorem chunk_9_hit_3_b : checkWit900 (sig900Inv 0x9c06352bbb) true 21 [0, 1, 3, 33, 41, 7, 58, 12, 57, 19, 20, 45, 63] [1, 6, 12, 16, 20, 22, 24, 31, 33, 39, 40, 42, 43, 44, 47, 49, 50, 54, 58, 61, 69, 70, 77, 79, 83, 87, 88, 92, 95, 96, 99, 102, 104, 107, 113, 117, 120, 122, 126, 132, 135, 137, 138] = true := by decide
private theorem chunk_9_hit_4_q : evalListXor B_INNER 3681 0x3024122000 = 0x8563933467 := by decide
private theorem chunk_9_hit_4_a : checkWit900 0x8563933467 true 41 [0, 3, 6, 24, 78, 7, 41, 50, 59, 26, 9, 18, 55] [9, 13, 19, 20, 21, 23, 24, 25, 26, 29, 30, 31, 39, 40, 41, 43, 46, 47, 51, 57, 66, 71, 76, 77, 78, 86, 92, 93, 95, 96, 97, 104, 108, 109, 110, 112, 114, 115, 118, 120, 121, 122, 124] = true := by decide
private theorem chunk_9_hit_4_b : checkWit900 (sig900Inv 0x8563933467) true 241 [0, 3, 7, 25, 13, 8, 59, 12, 72, 30, 18, 71, 9, 63] [6, 10, 16, 17, 19, 20, 22, 24, 31, 34, 38, 39, 47, 49, 50, 51, 52, 53, 58, 64, 66, 75, 80, 84, 85, 87, 88, 89, 92, 97, 103, 114, 116, 121, 124, 125, 127, 128, 130, 131, 134, 139, 141] = true := by decide
private theorem chunk_9_hit_5_q : evalListXor B_INNER 3685 0x3024122000 = 0x507f943667 := by decide
private theorem chunk_9_hit_5_a : checkWit900 0x507f943667 true 198 [0, 4, 5, 51, 18, 47, 49, 64, 65, 14, 48, 79, 30, 63] [6, 8, 9, 14, 15, 16, 17, 19, 22, 23, 25, 26, 27, 28, 29, 30, 36, 40, 41, 43, 44, 45, 61, 67, 70, 71, 74, 75, 81, 82, 83, 88, 89, 97, 100, 101, 103, 104, 105, 108, 114, 118, 124] = true := by decide
private theorem chunk_9_hit_5_b : checkWit900 (sig900Inv 0x507f943667) true 211 [0, 2, 3, 27, 29, 69, 9, 41, 66, 72, 15, 24, 37, 42, 62] [4, 5, 13, 14, 15, 18, 22, 23, 26, 27, 37, 38, 39, 44, 45, 46, 47, 49, 50, 51, 55, 58, 62, 67, 68, 72, 73, 78, 79, 80, 87, 91, 92, 107, 112, 115, 119, 128, 130, 131, 132, 133, 135] = true := by decide
private theorem chunk_9_kill (idx12 α : Nat) (useSig : Bool)
    (h12 : idx12 < 4096) (hα : α < 256)
    (hm0 : M0_q40_900 (evalSliceQ ((9 <<< 12) ||| idx12)) ≥ 39) :
    let q' := if useSig then sig900Inv (evalSliceQ ((9 <<< 12) ||| idx12)) else evalSliceQ ((9 <<< 12) ||| idx12)
    (∃ k, k < 85 ∧ PH60_from_q40_900 q' α (mu85 k) = 0) ∨ cntN40nz_q40_900 q' α ≥ 43 := by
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
  have hqeq : evalSliceQ ((9 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x3024122000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 9 = 9 from rfl, baseQ_eq_9]
  have hseq : evalSliceS ((9 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x28968391dcf3fa46544fae73a119ba0147f25aaf3c65e73a6ebf92a8d195d5b460edd86c3b03b06ee35d571c998d360c77831d054ab3821476417ec0b3abff700b6abd14b49ccb7eb7401e6311a8e0d9892d037d2946a508f59098883c225d90740ae9683b628c8581a7f2e73562f734e5bfac7eefe6e92bcfe7c780db452be07cc92f124e7d78c67ec7cbb9eea26e243f0168c1258a1ca014841fe84855c5cc43fef9664df7d9564f059c417a906a2087ec044610e107c3aaab63f050a3319c0202eb9b8261f8dc5fbf075677ffd39f4400ed23002872de8461e08a0377e1105d40c44c00e61e203d20f2fa9a61a1965ddec4dc80001e00aa0aab2a92410000 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 9 = 9 from rfl, baseS_eq_9]
  have hcc := checkChunk_spec [871, 2022, 2742, 3550, 3681, 3685] S_INNER 0 0x28968391dcf3fa46544fae73a119ba0147f25aaf3c65e73a6ebf92a8d195d5b460edd86c3b03b06ee35d571c998d360c77831d054ab3821476417ec0b3abff700b6abd14b49ccb7eb7401e6311a8e0d9892d037d2946a508f59098883c225d90740ae9683b628c8581a7f2e73562f734e5bfac7eefe6e92bcfe7c780db452be07cc92f124e7d78c67ec7cbb9eea26e243f0168c1258a1ca014841fe84855c5cc43fef9664df7d9564f059c417a906a2087ec044610e107c3aaab63f050a3319c0202eb9b8261f8dc5fbf075677ffd39f4400ed23002872de8461e08a0377e1105d40c44c00e61e203d20f2fa9a61a1965ddec4dc80001e00aa0aab2a92410000 chunk_9 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((9 <<< 12) ||| idx12)) (evalSliceS ((9 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([871, 2022, 2742, 3550, 3681, 3685] : List Nat) := by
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
    dsimp only
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqeq, chunk_9_hit_0_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_9_hit_0_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_9_hit_0_b α hα
    · rw [hqeq, chunk_9_hit_1_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_9_hit_1_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_9_hit_1_b α hα
    · rw [hqeq, chunk_9_hit_2_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_9_hit_2_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_9_hit_2_b α hα
    · rw [hqeq, chunk_9_hit_3_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_9_hit_3_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_9_hit_3_b α hα
    · rw [hqeq, chunk_9_hit_4_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_9_hit_4_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_9_hit_4_b α hα
    · rw [hqeq, chunk_9_hit_5_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_9_hit_5_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_9_hit_5_b α hα

private theorem baseQ_eq_10 : evalListXor B_OUTER.reverse 10 PART_900 = 0xa0c1f4000 := by decide
private theorem baseS_eq_10 : evalListXor S_OUTER.reverse 10 PART_SYN_900 = 0x3e6a22345b6243edcca736b835224f77fc28bf250fc0f79892a3b572afd7686049f39ee7dbff194179377866ea591aa00a59bb94b9c5bc7b38a2391937d07bd06f7051e8e67e76ecba222df1d1edb30078884c1b45332a7f45ffb40b6eeb2f0c7c15e8daabf136d15ae5310977b8045f64409e97196cc3761062c338f6fcbc903cee080ee2f56f9748774a246a0a87f82c8f5a3e406298466f84becbd924145c480e82662dfccb656ad74fb4c7a2c9b2a615705f02fe92501b0b25fbb4a74248353d38284361cd2dcd45e57c03cb98cc51b1a01b2b03cc59a5b5eab89683d95c20b4c34b00e004411500ead00a00a0100a5b1496a082146020aa92410600c110 := by decide
private theorem chunk_10_0 : checkChunk [682, 1654, 2337, 2908, 3439, 4063] S_INNER_10 0 0x3e6a22345b6243edcca736b835224f77fc28bf250fc0f79892a3b572afd7686049f39ee7dbff194179377866ea591aa00a59bb94b9c5bc7b38a2391937d07bd06f7051e8e67e76ecba222df1d1edb30078884c1b45332a7f45ffb40b6eeb2f0c7c15e8daabf136d15ae5310977b8045f64409e97196cc3761062c338f6fcbc903cee080ee2f56f9748774a246a0a87f82c8f5a3e406298466f84becbd924145c480e82662dfccb656ad74fb4c7a2c9b2a615705f02fe92501b0b25fbb4a74248353d38284361cd2dcd45e57c03cb98cc51b1a01b2b03cc59a5b5eab89683d95c20b4c34b00e004411500ead00a00a0100a5b1496a082146020aa92410600c110 = true := by decide
private theorem chunk_10_1 : checkChunk [682, 1654, 2337, 2908, 3439, 4063] S_INNER_10 1 0x5218dbd96b974d89d5cdbf729e0985f813d12580a2e5016a1bfa0fb21d26c1206bf4753b81fca3f73b9a1efeb50436dd5bfc4359fa4fb264edff4f00d613a4587cf79495b373eb968ff0bd8a3e7d238d247c004cbaf61d108f281a4a8e340a085572eca4b48e8ef2830d9be822cd5d5fd99512f0b37490beee9baa99878842ec485a4e148a1298419f9aae362f52bbb386162127269400aa14ca059395131018018a075e40815821e9e55464740e6004bd49b0c42c0da691342aac12cc5a464c2717120f001d580401bafd7895824a8f004e53080ba6960a9e420c30404818c42a15156620021001faa0bac11c20e01428c7541ba0880460d080210116008194 = true := by decide
private theorem chunk_10_2 : checkChunk [682, 1654, 2337, 2908, 3439, 4063] S_INNER_10 2 0x7ebc6f6a10776a27974ac80032cbf7282b2997eeea976e9a51340c8ac6761d700a83e6b8fceca5245c929d5b760392fcc1b7cdd962162c1c75dba3cb9465de28665fb6aa366eae517f671affe3a532da4187bd4cbd65ce7d9c7fa2f0d952fdf80a8fda5e7df97b314f82074987293a8819e7f9d767282a3baf8d1311d9aabf3424a6ce94c5601b1fb65aa196417dfc11061939ba756a2ee4202c58e0c125355c0298c2c0dfed5c1710705bf5801460341ad654e42e675f3aaea8107a98032004001a02108470be545e3fac6fa187923354b04c6f6ecbf25b9c1208980104013005006800018218202ba54dac1621611a0ddfeccca1981821f227a6a900010008 = true := by decide
private theorem chunk_10_3 : checkChunk [682, 1654, 2337, 2908, 3439, 4063] S_INNER_10 3 0x12ce9687208264438e2041ca99e03da7c4d00d4b47b29868d86db64a7487b43028840d64a6ef1f921e3ffbc3295ebe8190123514219c2203a086d5d275a601a075d873d76363332b4ab58a840c35a2571d73f11b42a0f91256a80cb1398dd8fc23e8de206286c312966aada8d25c6388a43275b0cd3079f351747ab0a8de41485012888ead87ecc961b745840425c05aac8042a3139cb6085b62e3b88d1231184b1c47f8b290cf539342402533b8c982018a947f00946bfb81899993e0fe240012302837c70c2b7d92c0b46b37ce4070054fbf7c4e6ea808a7e5ee10d7cfc0a80fa1be2d21600c60c4051dbd0001211e2f43ac41a1920821020d15e91001408c = true := by decide
theorem chunk_10 : checkChunk [682, 1654, 2337, 2908, 3439, 4063] S_INNER 0 0x3e6a22345b6243edcca736b835224f77fc28bf250fc0f79892a3b572afd7686049f39ee7dbff194179377866ea591aa00a59bb94b9c5bc7b38a2391937d07bd06f7051e8e67e76ecba222df1d1edb30078884c1b45332a7f45ffb40b6eeb2f0c7c15e8daabf136d15ae5310977b8045f64409e97196cc3761062c338f6fcbc903cee080ee2f56f9748774a246a0a87f82c8f5a3e406298466f84becbd924145c480e82662dfccb656ad74fb4c7a2c9b2a615705f02fe92501b0b25fbb4a74248353d38284361cd2dcd45e57c03cb98cc51b1a01b2b03cc59a5b5eab89683d95c20b4c34b00e004411500ead00a00a0100a5b1496a082146020aa92410600c110 = true := by
  have hx0 : (0x3e6a22345b6243edcca736b835224f77fc28bf250fc0f79892a3b572afd7686049f39ee7dbff194179377866ea591aa00a59bb94b9c5bc7b38a2391937d07bd06f7051e8e67e76ecba222df1d1edb30078884c1b45332a7f45ffb40b6eeb2f0c7c15e8daabf136d15ae5310977b8045f64409e97196cc3761062c338f6fcbc903cee080ee2f56f9748774a246a0a87f82c8f5a3e406298466f84becbd924145c480e82662dfccb656ad74fb4c7a2c9b2a615705f02fe92501b0b25fbb4a74248353d38284361cd2dcd45e57c03cb98cc51b1a01b2b03cc59a5b5eab89683d95c20b4c34b00e004411500ead00a00a0100a5b1496a082146020aa92410600c110 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x7ebc6f6a10776a27974ac80032cbf7282b2997eeea976e9a51340c8ac6761d700a83e6b8fceca5245c929d5b760392fcc1b7cdd962162c1c75dba3cb9465de28665fb6aa366eae517f671affe3a532da4187bd4cbd65ce7d9c7fa2f0d952fdf80a8fda5e7df97b314f82074987293a8819e7f9d767282a3baf8d1311d9aabf3424a6ce94c5601b1fb65aa196417dfc11061939ba756a2ee4202c58e0c125355c0298c2c0dfed5c1710705bf5801460341ad654e42e675f3aaea8107a98032004001a02108470be545e3fac6fa187923354b04c6f6ecbf25b9c1208980104013005006800018218202ba54dac1621611a0ddfeccca1981821f227a6a900010008 := by decide
  have hx1 : (0x3e6a22345b6243edcca736b835224f77fc28bf250fc0f79892a3b572afd7686049f39ee7dbff194179377866ea591aa00a59bb94b9c5bc7b38a2391937d07bd06f7051e8e67e76ecba222df1d1edb30078884c1b45332a7f45ffb40b6eeb2f0c7c15e8daabf136d15ae5310977b8045f64409e97196cc3761062c338f6fcbc903cee080ee2f56f9748774a246a0a87f82c8f5a3e406298466f84becbd924145c480e82662dfccb656ad74fb4c7a2c9b2a615705f02fe92501b0b25fbb4a74248353d38284361cd2dcd45e57c03cb98cc51b1a01b2b03cc59a5b5eab89683d95c20b4c34b00e004411500ead00a00a0100a5b1496a082146020aa92410600c110 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x5218dbd96b974d89d5cdbf729e0985f813d12580a2e5016a1bfa0fb21d26c1206bf4753b81fca3f73b9a1efeb50436dd5bfc4359fa4fb264edff4f00d613a4587cf79495b373eb968ff0bd8a3e7d238d247c004cbaf61d108f281a4a8e340a085572eca4b48e8ef2830d9be822cd5d5fd99512f0b37490beee9baa99878842ec485a4e148a1298419f9aae362f52bbb386162127269400aa14ca059395131018018a075e40815821e9e55464740e6004bd49b0c42c0da691342aac12cc5a464c2717120f001d580401bafd7895824a8f004e53080ba6960a9e420c30404818c42a15156620021001faa0bac11c20e01428c7541ba0880460d080210116008194 := by decide
  have hx2 : (0x7ebc6f6a10776a27974ac80032cbf7282b2997eeea976e9a51340c8ac6761d700a83e6b8fceca5245c929d5b760392fcc1b7cdd962162c1c75dba3cb9465de28665fb6aa366eae517f671affe3a532da4187bd4cbd65ce7d9c7fa2f0d952fdf80a8fda5e7df97b314f82074987293a8819e7f9d767282a3baf8d1311d9aabf3424a6ce94c5601b1fb65aa196417dfc11061939ba756a2ee4202c58e0c125355c0298c2c0dfed5c1710705bf5801460341ad654e42e675f3aaea8107a98032004001a02108470be545e3fac6fa187923354b04c6f6ecbf25b9c1208980104013005006800018218202ba54dac1621611a0ddfeccca1981821f227a6a900010008 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x12ce9687208264438e2041ca99e03da7c4d00d4b47b29868d86db64a7487b43028840d64a6ef1f921e3ffbc3295ebe8190123514219c2203a086d5d275a601a075d873d76363332b4ab58a840c35a2571d73f11b42a0f91256a80cb1398dd8fc23e8de206286c312966aada8d25c6388a43275b0cd3079f351747ab0a8de41485012888ead87ecc961b745840425c05aac8042a3139cb6085b62e3b88d1231184b1c47f8b290cf539342402533b8c982018a947f00946bfb81899993e0fe240012302837c70c2b7d92c0b46b37ce4070054fbf7c4e6ea808a7e5ee10d7cfc0a80fa1be2d21600c60c4051dbd0001211e2f43ac41a1920821020d15e91001408c := by decide
  have h01 : checkChunk [682, 1654, 2337, 2908, 3439, 4063] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x3e6a22345b6243edcca736b835224f77fc28bf250fc0f79892a3b572afd7686049f39ee7dbff194179377866ea591aa00a59bb94b9c5bc7b38a2391937d07bd06f7051e8e67e76ecba222df1d1edb30078884c1b45332a7f45ffb40b6eeb2f0c7c15e8daabf136d15ae5310977b8045f64409e97196cc3761062c338f6fcbc903cee080ee2f56f9748774a246a0a87f82c8f5a3e406298466f84becbd924145c480e82662dfccb656ad74fb4c7a2c9b2a615705f02fe92501b0b25fbb4a74248353d38284361cd2dcd45e57c03cb98cc51b1a01b2b03cc59a5b5eab89683d95c20b4c34b00e004411500ead00a00a0100a5b1496a082146020aa92410600c110 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_10_0, by rw [hx1]; exact chunk_10_1⟩
  have h23 : checkChunk [682, 1654, 2337, 2908, 3439, 4063] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x7ebc6f6a10776a27974ac80032cbf7282b2997eeea976e9a51340c8ac6761d700a83e6b8fceca5245c929d5b760392fcc1b7cdd962162c1c75dba3cb9465de28665fb6aa366eae517f671affe3a532da4187bd4cbd65ce7d9c7fa2f0d952fdf80a8fda5e7df97b314f82074987293a8819e7f9d767282a3baf8d1311d9aabf3424a6ce94c5601b1fb65aa196417dfc11061939ba756a2ee4202c58e0c125355c0298c2c0dfed5c1710705bf5801460341ad654e42e675f3aaea8107a98032004001a02108470be545e3fac6fa187923354b04c6f6ecbf25b9c1208980104013005006800018218202ba54dac1621611a0ddfeccca1981821f227a6a900010008 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_10_2, by rw [hx2]; exact chunk_10_3⟩
  change checkChunk [682, 1654, 2337, 2908, 3439, 4063] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x3e6a22345b6243edcca736b835224f77fc28bf250fc0f79892a3b572afd7686049f39ee7dbff194179377866ea591aa00a59bb94b9c5bc7b38a2391937d07bd06f7051e8e67e76ecba222df1d1edb30078884c1b45332a7f45ffb40b6eeb2f0c7c15e8daabf136d15ae5310977b8045f64409e97196cc3761062c338f6fcbc903cee080ee2f56f9748774a246a0a87f82c8f5a3e406298466f84becbd924145c480e82662dfccb656ad74fb4c7a2c9b2a615705f02fe92501b0b25fbb4a74248353d38284361cd2dcd45e57c03cb98cc51b1a01b2b03cc59a5b5eab89683d95c20b4c34b00e004411500ead00a00a0100a5b1496a082146020aa92410600c110 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_10_hit_0_q : evalListXor B_INNER 682 0xa0c1f4000 = 0x4b2afd4954 := by decide
private theorem chunk_10_hit_0_a : checkWit900 0x4b2afd4954 true 34 [0, 5, 6, 14, 7, 23, 22, 33, 24, 53, 40, 59, 35, 68] [8, 11, 15, 16, 17, 21, 22, 23, 28, 29, 31, 34, 36, 40, 43, 48, 50, 64, 80, 81, 82, 83, 84, 85, 88, 89, 90, 91, 101, 102, 107, 108, 111, 113, 114, 117, 119, 120, 123, 134, 135, 136, 137] = true := by decide
private theorem chunk_10_hit_0_b : checkWit900 (sig900Inv 0x4b2afd4954) true 121 [0, 3, 7, 25, 8, 11, 20, 12, 68, 46, 29, 26, 10, 14, 34, 45] [1, 4, 6, 8, 12, 13, 15, 16, 23, 26, 31, 35, 37, 38, 40, 44, 47, 53, 62, 65, 67, 68, 72, 73, 74, 77, 80, 88, 96, 99, 100, 105, 106, 109, 111, 113, 116, 122, 126, 130, 133, 134, 136] = true := by decide
private theorem chunk_10_hit_1_q : evalListXor B_INNER 1654 0xa0c1f4000 = 0x6c3afe4ee6 := by decide
private theorem chunk_10_hit_1_a : checkWit900 0x6c3afe4ee6 false 0 [0, 6, 7, 28, 11, 18, 49, 40, 14] [] = true := by decide
private theorem chunk_10_hit_1_b : checkWit900 (sig900Inv 0x6c3afe4ee6) false 0 [0, 3, 6, 65, 7, 36, 52, 55] [] = true := by decide
private theorem chunk_10_hit_2_q : evalListXor B_INNER 2337 0xa0c1f4000 = 0xd50b975449 := by decide
private theorem chunk_10_hit_2_a : checkWit900 0xd50b975449 true 146 [0, 5, 6, 14, 12, 22, 41, 16, 30, 79, 82, 32, 58, 31, 68] [15, 21, 22, 25, 27, 28, 31, 34, 36, 40, 41, 42, 43, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 68, 71, 77, 78, 80, 83, 89, 90, 92, 94, 107, 115, 121, 126, 127, 133, 135, 136, 139] = true := by decide
private theorem chunk_10_hit_2_b : checkWit900 (sig900Inv 0xd50b975449) true 173 [0, 3, 6, 23, 7, 8, 11, 41, 29, 79, 40, 73, 34, 48, 63] [7, 8, 10, 17, 18, 20, 25, 34, 35, 40, 41, 44, 45, 46, 47, 52, 53, 56, 62, 67, 70, 72, 78, 84, 89, 91, 98, 99, 100, 111, 112, 113, 122, 124, 125, 126, 127, 131, 141, 142, 145, 149, 166] = true := by decide
private theorem chunk_10_hit_3_q : evalListXor B_INNER 2908 0xa0c1f4000 = 0x2fc3d447ad := by decide
private theorem chunk_10_hit_3_a : checkWit900 0x2fc3d447ad true 38 [0, 3, 6, 15, 24, 80, 7, 32, 22, 56, 36, 82, 41] [4, 10, 13, 15, 18, 20, 22, 25, 26, 27, 31, 41, 44, 45, 47, 49, 50, 51, 55, 58, 60, 62, 63, 73, 87, 88, 89, 91, 92, 94, 95, 97, 108, 116, 124, 125, 127, 129, 134, 136, 137, 138, 141] = true := by decide
private theorem chunk_10_hit_3_b : checkWit900 (sig900Inv 0x2fc3d447ad) true 224 [0, 3, 11, 63, 12, 41, 46, 20, 50, 44, 18, 49, 28] [2, 13, 16, 17, 18, 20, 21, 27, 32, 39, 51, 52, 56, 58, 59, 60, 61, 63, 64, 67, 68, 70, 74, 79, 84, 92, 93, 98, 102, 103, 108, 109, 110, 113, 116, 117, 122, 129, 131, 145, 149, 151, 153] = true := by decide
private theorem chunk_10_hit_4_q : evalListXor B_INNER 3439 0xa0c1f4000 = 0x3723305b6b := by decide
private theorem chunk_10_hit_4_a : checkWit900 0x3723305b6b true 219 [0, 4, 6, 50, 8, 9, 16, 28, 43, 58, 30, 26, 63, 79, 72] [4, 5, 7, 20, 21, 26, 33, 38, 41, 43, 50, 52, 54, 57, 58, 60, 62, 67, 69, 84, 85, 86, 87, 96, 100, 102, 104, 107, 110, 112, 114, 118, 120, 122, 126, 128, 129, 136, 137, 144, 145, 147, 149] = true := by decide
private theorem chunk_10_hit_4_b : checkWit900 (sig900Inv 0x3723305b6b) true 159 [0, 2, 3, 17, 4, 8, 5, 79, 19, 64, 15, 31, 80, 29] [1, 2, 6, 7, 9, 10, 14, 19, 27, 36, 38, 43, 47, 49, 51, 60, 63, 68, 71, 74, 76, 80, 83, 84, 88, 91, 92, 93, 100, 104, 113, 114, 117, 124, 126, 135, 136, 138, 139, 140, 146, 150, 162] = true := by decide
private theorem chunk_10_hit_5_q : evalListXor B_INNER 4063 0xa0c1f4000 = 0x3301135bbf := by decide
private theorem chunk_10_hit_5_a : checkWit900 0x3301135bbf true 225 [0, 6, 9, 30, 10, 19, 37, 23, 68, 75, 40, 27, 60, 28, 38, 44] [4, 5, 6, 7, 20, 21, 25, 26, 27, 33, 38, 43, 50, 57, 58, 60, 62, 64, 65, 66, 67, 79, 82, 83, 87, 89, 100, 102, 104, 108, 110, 112, 114, 122, 126, 129, 136, 137, 144, 148, 149, 153, 154] = true := by decide
private theorem chunk_10_hit_5_b : checkWit900 (sig900Inv 0x3301135bbf) true 188 [0, 3, 5, 19, 12, 13, 54, 15, 30, 33, 22, 61, 20, 24, 29, 34] [1, 2, 6, 7, 8, 11, 15, 19, 26, 33, 36, 45, 47, 49, 53, 54, 56, 60, 63, 66, 70, 74, 76, 79, 83, 84, 88, 90, 91, 93, 100, 104, 106, 113, 114, 117, 120, 123, 124, 137, 138, 140, 141] = true := by decide
private theorem chunk_10_kill (idx12 α : Nat) (useSig : Bool)
    (h12 : idx12 < 4096) (hα : α < 256)
    (hm0 : M0_q40_900 (evalSliceQ ((10 <<< 12) ||| idx12)) ≥ 39) :
    let q' := if useSig then sig900Inv (evalSliceQ ((10 <<< 12) ||| idx12)) else evalSliceQ ((10 <<< 12) ||| idx12)
    (∃ k, k < 85 ∧ PH60_from_q40_900 q' α (mu85 k) = 0) ∨ cntN40nz_q40_900 q' α ≥ 43 := by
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
  have hqeq : evalSliceQ ((10 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xa0c1f4000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 10 = 10 from rfl, baseQ_eq_10]
  have hseq : evalSliceS ((10 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x3e6a22345b6243edcca736b835224f77fc28bf250fc0f79892a3b572afd7686049f39ee7dbff194179377866ea591aa00a59bb94b9c5bc7b38a2391937d07bd06f7051e8e67e76ecba222df1d1edb30078884c1b45332a7f45ffb40b6eeb2f0c7c15e8daabf136d15ae5310977b8045f64409e97196cc3761062c338f6fcbc903cee080ee2f56f9748774a246a0a87f82c8f5a3e406298466f84becbd924145c480e82662dfccb656ad74fb4c7a2c9b2a615705f02fe92501b0b25fbb4a74248353d38284361cd2dcd45e57c03cb98cc51b1a01b2b03cc59a5b5eab89683d95c20b4c34b00e004411500ead00a00a0100a5b1496a082146020aa92410600c110 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 10 = 10 from rfl, baseS_eq_10]
  have hcc := checkChunk_spec [682, 1654, 2337, 2908, 3439, 4063] S_INNER 0 0x3e6a22345b6243edcca736b835224f77fc28bf250fc0f79892a3b572afd7686049f39ee7dbff194179377866ea591aa00a59bb94b9c5bc7b38a2391937d07bd06f7051e8e67e76ecba222df1d1edb30078884c1b45332a7f45ffb40b6eeb2f0c7c15e8daabf136d15ae5310977b8045f64409e97196cc3761062c338f6fcbc903cee080ee2f56f9748774a246a0a87f82c8f5a3e406298466f84becbd924145c480e82662dfccb656ad74fb4c7a2c9b2a615705f02fe92501b0b25fbb4a74248353d38284361cd2dcd45e57c03cb98cc51b1a01b2b03cc59a5b5eab89683d95c20b4c34b00e004411500ead00a00a0100a5b1496a082146020aa92410600c110 chunk_10 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((10 <<< 12) ||| idx12)) (evalSliceS ((10 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([682, 1654, 2337, 2908, 3439, 4063] : List Nat) := by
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
    dsimp only
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqeq, chunk_10_hit_0_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_10_hit_0_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_10_hit_0_b α hα
    · rw [hqeq, chunk_10_hit_1_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_10_hit_1_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_10_hit_1_b α hα
    · rw [hqeq, chunk_10_hit_2_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_10_hit_2_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_10_hit_2_b α hα
    · rw [hqeq, chunk_10_hit_3_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_10_hit_3_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_10_hit_3_b α hα
    · rw [hqeq, chunk_10_hit_4_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_10_hit_4_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_10_hit_4_b α hα
    · rw [hqeq, chunk_10_hit_5_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_10_hit_5_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_10_hit_5_b α hα

private theorem baseQ_eq_11 : evalListXor B_OUTER.reverse 11 PART_900 = 0x6005766000 := by decide
private theorem baseS_eq_11 : evalListXor S_OUTER.reverse 11 PART_SYN_900 = 0x18484e5f20851db1a455ec2b812b2823b8913019c7a6902082bc803a7787b8342687f9fc45f59d224a2df755dbbea4b581bf414c794d268b008460a8a0e399d007dfcb15126ebbaa308d8bff2c1863f7710072332079f18239942d8302707a082ed638531983af41e017d6982803d5aab06adcb6271a6b683d47635a74cdbea00b00c2fbd794083167c500802e074ba4bf887c9021d59c01060e1ef0cc47d548628cb0d0eb9f48354b075c808214063805e4e51eb8ab6dab0a88eff0186b239c408a0116d711dc2d92f2975476fdf19a74b5f9e23429102c0679e8da453d69547f51d122c10210401455e0d00a418186551991d4410004013877a78006418184 := by decide
private theorem chunk_11_0 : checkChunk [1652, 2533, 3393, 3583, 3873] S_INNER_10 0 0x18484e5f20851db1a455ec2b812b2823b8913019c7a6902082bc803a7787b8342687f9fc45f59d224a2df755dbbea4b581bf414c794d268b008460a8a0e399d007dfcb15126ebbaa308d8bff2c1863f7710072332079f18239942d8302707a082ed638531983af41e017d6982803d5aab06adcb6271a6b683d47635a74cdbea00b00c2fbd794083167c500802e074ba4bf887c9021d59c01060e1ef0cc47d548628cb0d0eb9f48354b075c808214063805e4e51eb8ab6dab0a88eff0186b239c408a0116d711dc2d92f2975476fdf19a74b5f9e23429102c0679e8da453d69547f51d122c10210401455e0d00a418186551991d4410004013877a78006418184 = true := by decide
private theorem chunk_11_1 : checkChunk [1652, 2533, 3393, 3583, 3873] S_INNER_10 1 0x743ab7b2107013d5bd3f65e12a00e2ac5768aabc6a8366d20be53afac5761174048012201ff62794088091cd84e388c8d01ab9813ac72894d5d916b14120465814580e68476326d0055f1b84c388f37a2df43e64dfbcc6edf34383c2e2af5f0c07b13c2d06fc176239ff7c797d768caa0dbf50d18d0238a0c3be0afb05b940dc7fb484e1bf73ffe7b028e4926b5f77ef15110789472304ed7d40a5a88070d10c2b0835e886e2db71c835475031b8af8e1eb825859658596a25a966196096279852a02b31946d49045e0d8f50e0b423d9254a0af1148c4a7f3d8e0e5293f6a8cc75f0070fe1e00400fbf5b0c11c61c1827785d159410a1401c85d14c01641c100 = true := by decide
private theorem chunk_11_2 : checkChunk [1652, 2533, 3393, 3583, 3873] S_INNER_10 2 0x589e03016b90347bffb8129386c2907c6f9018d222f10922412b39c21e26cd2465f781a362e621476f88126847e42ce94a513701a29eb6ec4dfdfa7a03563c280ef02c57c27e6317f5c8bcf11e50e22d480f8364d82f1580e0143b78b5c9a8fc584c0ad7cf8be2a1f570e0d8d892eb7dcdcdbbf6595e822582a8b3735b9bbd0413480461f0017cb999e8eb320570304d951e1f1414dd2aa349a6f8dbd446f448281af076198edf4731a048c1c5a2afbeb927c1a59432a0c1bf2bda7134cf41d075ad3b2e1000af540188de47d4b1fb6571b4159671e12e2e3fde0afad2bab1385ae57a69c0600c212af047ac1660408c529d698e401a0840eafa93680040409c = true := by decide
private theorem chunk_11_3 : checkChunk [1652, 2533, 3393, 3583, 3873] S_INNER_10 3 0x34ecfaec5b653a1fe6d29b592de95af3806982778fd4ffd0c8728302acd7646447f06a7f38e59bf12d2574f018b900941bf4cfcce114b8f398a08c63e295e3a01d77e92a9773fe6dc01a2c8af1c072a014fbcf3327ea22ef2ac3953955168df8712b0ea9d0f45a822c984a398de7b27d70183791f346d1ed7c51dad22aef437867fc427b98e68b6f4e050f2040280c063f87640d722bb24f32e843839871f00c619e754e74f34c03b2925311760e0608a27b013ebac19400900a53984c3245d467871109537c3a7dcd77c64342f82926204be6855144747d0429ec72047170a05044ac44e0821861c55017bd0040008870012903401018401ad0202810400018 = true := by decide
theorem chunk_11 : checkChunk [1652, 2533, 3393, 3583, 3873] S_INNER 0 0x18484e5f20851db1a455ec2b812b2823b8913019c7a6902082bc803a7787b8342687f9fc45f59d224a2df755dbbea4b581bf414c794d268b008460a8a0e399d007dfcb15126ebbaa308d8bff2c1863f7710072332079f18239942d8302707a082ed638531983af41e017d6982803d5aab06adcb6271a6b683d47635a74cdbea00b00c2fbd794083167c500802e074ba4bf887c9021d59c01060e1ef0cc47d548628cb0d0eb9f48354b075c808214063805e4e51eb8ab6dab0a88eff0186b239c408a0116d711dc2d92f2975476fdf19a74b5f9e23429102c0679e8da453d69547f51d122c10210401455e0d00a418186551991d4410004013877a78006418184 = true := by
  have hx0 : (0x18484e5f20851db1a455ec2b812b2823b8913019c7a6902082bc803a7787b8342687f9fc45f59d224a2df755dbbea4b581bf414c794d268b008460a8a0e399d007dfcb15126ebbaa308d8bff2c1863f7710072332079f18239942d8302707a082ed638531983af41e017d6982803d5aab06adcb6271a6b683d47635a74cdbea00b00c2fbd794083167c500802e074ba4bf887c9021d59c01060e1ef0cc47d548628cb0d0eb9f48354b075c808214063805e4e51eb8ab6dab0a88eff0186b239c408a0116d711dc2d92f2975476fdf19a74b5f9e23429102c0679e8da453d69547f51d122c10210401455e0d00a418186551991d4410004013877a78006418184 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x589e03016b90347bffb8129386c2907c6f9018d222f10922412b39c21e26cd2465f781a362e621476f88126847e42ce94a513701a29eb6ec4dfdfa7a03563c280ef02c57c27e6317f5c8bcf11e50e22d480f8364d82f1580e0143b78b5c9a8fc584c0ad7cf8be2a1f570e0d8d892eb7dcdcdbbf6595e822582a8b3735b9bbd0413480461f0017cb999e8eb320570304d951e1f1414dd2aa349a6f8dbd446f448281af076198edf4731a048c1c5a2afbeb927c1a59432a0c1bf2bda7134cf41d075ad3b2e1000af540188de47d4b1fb6571b4159671e12e2e3fde0afad2bab1385ae57a69c0600c212af047ac1660408c529d698e401a0840eafa93680040409c := by decide
  have hx1 : (0x18484e5f20851db1a455ec2b812b2823b8913019c7a6902082bc803a7787b8342687f9fc45f59d224a2df755dbbea4b581bf414c794d268b008460a8a0e399d007dfcb15126ebbaa308d8bff2c1863f7710072332079f18239942d8302707a082ed638531983af41e017d6982803d5aab06adcb6271a6b683d47635a74cdbea00b00c2fbd794083167c500802e074ba4bf887c9021d59c01060e1ef0cc47d548628cb0d0eb9f48354b075c808214063805e4e51eb8ab6dab0a88eff0186b239c408a0116d711dc2d92f2975476fdf19a74b5f9e23429102c0679e8da453d69547f51d122c10210401455e0d00a418186551991d4410004013877a78006418184 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x743ab7b2107013d5bd3f65e12a00e2ac5768aabc6a8366d20be53afac5761174048012201ff62794088091cd84e388c8d01ab9813ac72894d5d916b14120465814580e68476326d0055f1b84c388f37a2df43e64dfbcc6edf34383c2e2af5f0c07b13c2d06fc176239ff7c797d768caa0dbf50d18d0238a0c3be0afb05b940dc7fb484e1bf73ffe7b028e4926b5f77ef15110789472304ed7d40a5a88070d10c2b0835e886e2db71c835475031b8af8e1eb825859658596a25a966196096279852a02b31946d49045e0d8f50e0b423d9254a0af1148c4a7f3d8e0e5293f6a8cc75f0070fe1e00400fbf5b0c11c61c1827785d159410a1401c85d14c01641c100 := by decide
  have hx2 : (0x589e03016b90347bffb8129386c2907c6f9018d222f10922412b39c21e26cd2465f781a362e621476f88126847e42ce94a513701a29eb6ec4dfdfa7a03563c280ef02c57c27e6317f5c8bcf11e50e22d480f8364d82f1580e0143b78b5c9a8fc584c0ad7cf8be2a1f570e0d8d892eb7dcdcdbbf6595e822582a8b3735b9bbd0413480461f0017cb999e8eb320570304d951e1f1414dd2aa349a6f8dbd446f448281af076198edf4731a048c1c5a2afbeb927c1a59432a0c1bf2bda7134cf41d075ad3b2e1000af540188de47d4b1fb6571b4159671e12e2e3fde0afad2bab1385ae57a69c0600c212af047ac1660408c529d698e401a0840eafa93680040409c ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x34ecfaec5b653a1fe6d29b592de95af3806982778fd4ffd0c8728302acd7646447f06a7f38e59bf12d2574f018b900941bf4cfcce114b8f398a08c63e295e3a01d77e92a9773fe6dc01a2c8af1c072a014fbcf3327ea22ef2ac3953955168df8712b0ea9d0f45a822c984a398de7b27d70183791f346d1ed7c51dad22aef437867fc427b98e68b6f4e050f2040280c063f87640d722bb24f32e843839871f00c619e754e74f34c03b2925311760e0608a27b013ebac19400900a53984c3245d467871109537c3a7dcd77c64342f82926204be6855144747d0429ec72047170a05044ac44e0821861c55017bd0040008870012903401018401ad0202810400018 := by decide
  have h01 : checkChunk [1652, 2533, 3393, 3583, 3873] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x18484e5f20851db1a455ec2b812b2823b8913019c7a6902082bc803a7787b8342687f9fc45f59d224a2df755dbbea4b581bf414c794d268b008460a8a0e399d007dfcb15126ebbaa308d8bff2c1863f7710072332079f18239942d8302707a082ed638531983af41e017d6982803d5aab06adcb6271a6b683d47635a74cdbea00b00c2fbd794083167c500802e074ba4bf887c9021d59c01060e1ef0cc47d548628cb0d0eb9f48354b075c808214063805e4e51eb8ab6dab0a88eff0186b239c408a0116d711dc2d92f2975476fdf19a74b5f9e23429102c0679e8da453d69547f51d122c10210401455e0d00a418186551991d4410004013877a78006418184 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_11_0, by rw [hx1]; exact chunk_11_1⟩
  have h23 : checkChunk [1652, 2533, 3393, 3583, 3873] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x589e03016b90347bffb8129386c2907c6f9018d222f10922412b39c21e26cd2465f781a362e621476f88126847e42ce94a513701a29eb6ec4dfdfa7a03563c280ef02c57c27e6317f5c8bcf11e50e22d480f8364d82f1580e0143b78b5c9a8fc584c0ad7cf8be2a1f570e0d8d892eb7dcdcdbbf6595e822582a8b3735b9bbd0413480461f0017cb999e8eb320570304d951e1f1414dd2aa349a6f8dbd446f448281af076198edf4731a048c1c5a2afbeb927c1a59432a0c1bf2bda7134cf41d075ad3b2e1000af540188de47d4b1fb6571b4159671e12e2e3fde0afad2bab1385ae57a69c0600c212af047ac1660408c529d698e401a0840eafa93680040409c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_11_2, by rw [hx2]; exact chunk_11_3⟩
  change checkChunk [1652, 2533, 3393, 3583, 3873] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x18484e5f20851db1a455ec2b812b2823b8913019c7a6902082bc803a7787b8342687f9fc45f59d224a2df755dbbea4b581bf414c794d268b008460a8a0e399d007dfcb15126ebbaa308d8bff2c1863f7710072332079f18239942d8302707a082ed638531983af41e017d6982803d5aab06adcb6271a6b683d47635a74cdbea00b00c2fbd794083167c500802e074ba4bf887c9021d59c01060e1ef0cc47d548628cb0d0eb9f48354b075c808214063805e4e51eb8ab6dab0a88eff0186b239c408a0116d711dc2d92f2975476fdf19a74b5f9e23429102c0679e8da453d69547f51d122c10210401455e0d00a418186551991d4410004013877a78006418184 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_11_hit_0_q : evalListXor B_INNER 1652 0x6005766000 = 0x1815f466e6 := by decide
private theorem chunk_11_hit_0_a : checkWit900 0x1815f466e6 true 110 [0, 4, 5, 68, 6, 16, 71, 63, 41, 82, 38, 35, 22, 24, 50, 59] [6, 20, 25, 30, 34, 40, 41, 42, 43, 45, 59, 73, 92, 98, 108, 111, 112, 113, 114, 120, 122, 123, 126, 129, 130, 131, 136, 137, 139, 147, 148, 149, 150, 151, 152, 153, 154, 155, 158, 164, 166, 167, 168] = true := by decide
private theorem chunk_11_hit_0_b : checkWit900 (sig900Inv 0x1815f466e6) true 238 [0, 2, 3, 17, 8, 11, 73, 19, 12, 13, 28, 25, 59, 63] [6, 18, 25, 30, 35, 46, 47, 51, 52, 53, 58, 67, 70, 71, 76, 77, 79, 80, 84, 85, 86, 87, 88, 89, 91, 92, 93, 97, 101, 103, 107, 110, 112, 113, 117, 124, 125, 135, 148, 163, 166, 167, 170] = true := by decide
private theorem chunk_11_hit_1_q : evalListXor B_INNER 2533 0x6005766000 = 0x9d87387679 := by decide
private theorem chunk_11_hit_1_a : checkWit900 0x9d87387679 true 23 [0, 3, 6, 74, 9, 11, 18, 65, 31, 73, 43, 77, 58, 53, 59] [3, 4, 14, 16, 21, 24, 25, 30, 31, 38, 44, 48, 49, 52, 54, 55, 56, 68, 71, 76, 77, 80, 86, 87, 90, 91, 95, 99, 101, 105, 108, 109, 111, 113, 114, 115, 119, 126, 127, 134, 136, 144, 146] = true := by decide
private theorem chunk_11_hit_1_b : checkWit900 (sig900Inv 0x9d87387679) true 224 [0, 3, 7, 34, 9, 10, 21, 20, 33, 76, 29, 27, 40, 41, 61, 81] [2, 4, 5, 10, 19, 20, 31, 35, 40, 48, 50, 51, 61, 66, 68, 70, 73, 74, 75, 80, 82, 83, 88, 90, 92, 96, 100, 101, 102, 107, 109, 115, 117, 118, 119, 124, 125, 132, 133, 134, 138, 141, 142] = true := by decide
private theorem chunk_11_hit_2_q : evalListXor B_INNER 3393 0x6005766000 = 0x6c54702b := by decide
private theorem chunk_11_hit_2_a : checkWit900 0x6c54702b true 0 [0, 3, 4, 6, 7, 68, 80, 83, 17, 50, 59, 8, 25, 42] [3, 8, 10, 12, 22, 32, 34, 37, 39, 43, 53, 56, 63, 64, 66, 75, 77, 78, 79, 80, 81, 83, 85, 90, 95, 97, 99, 102, 104, 113, 114, 115, 120, 121, 123, 124, 125, 128, 132, 139, 142, 145, 147] = true := by decide
private theorem chunk_11_hit_2_b : checkWit900 (sig900Inv 0x6c54702b) true 76 [0, 2, 3, 25, 4, 15, 44, 70, 40, 34, 36, 6, 19, 52, 74] [1, 11, 12, 17, 18, 21, 27, 28, 35, 41, 43, 46, 49, 51, 52, 53, 54, 61, 64, 66, 68, 74, 82, 87, 90, 92, 94, 96, 98, 99, 101, 102, 106, 108, 118, 122, 127, 129, 132, 135, 136, 146, 151] = true := by decide
private theorem chunk_11_hit_3_q : evalListXor B_INNER 3583 0x6005766000 = 0x86349e7bfb := by decide
private theorem chunk_11_hit_3_a : checkWit900 0x86349e7bfb true 222 [0, 2, 4, 62, 23, 5, 40, 30, 16, 17, 34, 24, 22, 39] [6, 8, 11, 16, 20, 30, 34, 40, 43, 45, 50, 52, 55, 61, 62, 73, 77, 78, 85, 98, 112, 119, 122, 129, 130, 133, 134, 136, 138, 139, 140, 143, 144, 146, 147, 148, 151, 154, 157, 161, 166, 171, 172] = true := by decide
private theorem chunk_11_hit_3_b : checkWit900 (sig900Inv 0x86349e7bfb) true 58 [0, 1, 2, 31, 54, 3, 23, 29, 26, 63, 15, 40, 8, 11, 12] [1, 4, 15, 16, 28, 30, 34, 40, 47, 58, 62, 67, 68, 73, 78, 81, 82, 85, 86, 90, 93, 96, 98, 101, 103, 104, 105, 106, 109, 110, 113, 115, 116, 118, 119, 120, 127, 130, 133, 135, 152, 163, 164] = true := by decide
private theorem chunk_11_hit_4_q : evalListXor B_INNER 3873 0x6005766000 = 0x629a78704f := by decide
private theorem chunk_11_hit_4_a : checkWit900 0x629a78704f true 214 [0, 1, 2, 4, 33, 61, 25, 66, 62, 13, 15, 17, 56] [3, 4, 8, 10, 13, 15, 16, 26, 28, 32, 34, 39, 43, 44, 46, 53, 56, 57, 63, 67, 77, 78, 79, 80, 89, 90, 91, 102, 104, 106, 113, 114, 115, 120, 121, 123, 125, 128, 130, 132, 136, 139, 142] = true := by decide
private theorem chunk_11_hit_4_b : checkWit900 (sig900Inv 0x629a78704f) true 154 [0, 1, 2, 3, 18, 24, 25, 42, 59, 41, 16, 33, 55, 50, 73] [1, 11, 12, 25, 26, 28, 30, 32, 35, 38, 41, 46, 49, 51, 52, 53, 54, 61, 65, 66, 68, 75, 81, 82, 87, 92, 94, 96, 99, 102, 105, 106, 108, 110, 118, 123, 127, 131, 132, 137, 138, 140, 146] = true := by decide
private theorem chunk_11_kill (idx12 α : Nat) (useSig : Bool)
    (h12 : idx12 < 4096) (hα : α < 256)
    (hm0 : M0_q40_900 (evalSliceQ ((11 <<< 12) ||| idx12)) ≥ 39) :
    let q' := if useSig then sig900Inv (evalSliceQ ((11 <<< 12) ||| idx12)) else evalSliceQ ((11 <<< 12) ||| idx12)
    (∃ k, k < 85 ∧ PH60_from_q40_900 q' α (mu85 k) = 0) ∨ cntN40nz_q40_900 q' α ≥ 43 := by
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
  have hqeq : evalSliceQ ((11 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x6005766000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 11 = 11 from rfl, baseQ_eq_11]
  have hseq : evalSliceS ((11 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x18484e5f20851db1a455ec2b812b2823b8913019c7a6902082bc803a7787b8342687f9fc45f59d224a2df755dbbea4b581bf414c794d268b008460a8a0e399d007dfcb15126ebbaa308d8bff2c1863f7710072332079f18239942d8302707a082ed638531983af41e017d6982803d5aab06adcb6271a6b683d47635a74cdbea00b00c2fbd794083167c500802e074ba4bf887c9021d59c01060e1ef0cc47d548628cb0d0eb9f48354b075c808214063805e4e51eb8ab6dab0a88eff0186b239c408a0116d711dc2d92f2975476fdf19a74b5f9e23429102c0679e8da453d69547f51d122c10210401455e0d00a418186551991d4410004013877a78006418184 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 11 = 11 from rfl, baseS_eq_11]
  have hcc := checkChunk_spec [1652, 2533, 3393, 3583, 3873] S_INNER 0 0x18484e5f20851db1a455ec2b812b2823b8913019c7a6902082bc803a7787b8342687f9fc45f59d224a2df755dbbea4b581bf414c794d268b008460a8a0e399d007dfcb15126ebbaa308d8bff2c1863f7710072332079f18239942d8302707a082ed638531983af41e017d6982803d5aab06adcb6271a6b683d47635a74cdbea00b00c2fbd794083167c500802e074ba4bf887c9021d59c01060e1ef0cc47d548628cb0d0eb9f48354b075c808214063805e4e51eb8ab6dab0a88eff0186b239c408a0116d711dc2d92f2975476fdf19a74b5f9e23429102c0679e8da453d69547f51d122c10210401455e0d00a418186551991d4410004013877a78006418184 chunk_11 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((11 <<< 12) ||| idx12)) (evalSliceS ((11 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([1652, 2533, 3393, 3583, 3873] : List Nat) := by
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
    dsimp only
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · rw [hqeq, chunk_11_hit_0_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_11_hit_0_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_11_hit_0_b α hα
    · rw [hqeq, chunk_11_hit_1_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_11_hit_1_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_11_hit_1_b α hα
    · rw [hqeq, chunk_11_hit_2_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_11_hit_2_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_11_hit_2_b α hα
    · rw [hqeq, chunk_11_hit_3_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_11_hit_3_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_11_hit_3_b α hα
    · rw [hqeq, chunk_11_hit_4_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_11_hit_4_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_11_hit_4_b α hα

/-- UNCONDITIONAL KILL OF ALL `16,384` LEAVES IN `0x900` CANONICAL SLICE #7 QUARTER 2
    (Triple `(1, 2, 35)`, dim `16`, half `0`, `idx ∈ [32768, 49152)`):
    For EVERY `idx ∈ [32768, 49152)`, EVERY `useSig : Bool`, EVERY `α < 256`,
    if `M0_q40_900 (evalSliceQ idx) ≥ 39`, then EITHER `PH60_from_q40_900 q' α` has a zero on `μ_85`
    OR `cntN40nz_q40_900 q' α ≥ 43` (contradicting File #34's `cntN40nz ≤ 42`)! -/
theorem x21_orbit_0x900_slice7_q2_unconditional_kill (idx α : Nat) (useSig : Bool)
    (hlo : 32768 ≤ idx) (hhi : idx < 49152) (hα : α < 256)
    (hm0 : M0_q40_900 (evalSliceQ idx) ≥ 39) :
    let q' := if useSig then sig900Inv (evalSliceQ idx) else evalSliceQ idx
    (∃ k, k < 85 ∧ PH60_from_q40_900 q' α (mu85 k) = 0) ∨ cntN40nz_q40_900 q' α ≥ 43 := by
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
  have hhi_lo : 8 ≤ idx >>> 12 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 12)]; omega
  have hhi_lt : idx >>> 12 < 12 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 12)]; omega
  have hlo_lt : idx &&& 0xfff < 4096 := by
    rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, and_pow2_sub_one]; exact Nat.mod_lt _ (by decide)
  dsimp only
  rw [hdecomp] at hm0 ⊢
  generalize hhi_eq : idx >>> 12 = hi at hhi_lo hhi_lt hm0 ⊢
  have hcases : hi = 8 ∨ hi = 9 ∨ hi = 10 ∨ hi = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact chunk_8_kill (idx &&& 0xfff) α useSig hlo_lt hα hm0
  · exact chunk_9_kill (idx &&& 0xfff) α useSig hlo_lt hα hm0
  · exact chunk_10_kill (idx &&& 0xfff) α useSig hlo_lt hα hm0
  · exact chunk_11_kill (idx &&& 0xfff) α useSig hlo_lt hα hm0

end APN8X21Orbit0x900Slice7Q2Kill

#print axioms APN8X21Orbit0x900Slice7Q2Kill.x21_orbit_0x900_slice7_q2_unconditional_kill
