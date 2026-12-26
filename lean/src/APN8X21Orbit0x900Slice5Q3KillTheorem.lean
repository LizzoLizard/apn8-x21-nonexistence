/-!
# 8-Bit Big APN (Boss #2): Unconditional Kill of `0x900` Canonical Slice #5
Triple `(1, 2, 4)`, dim `16`, half `0` (`4 × 4,096 = 16,384` leaves).

Standalone pure-`Init` Lean 4.15.0:
  ZERO Mathlib, ZERO imports, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
  ZERO `set_option`, ZERO custom axioms.
-/

namespace APN8X21Orbit0x900Slice5Q3Kill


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

def PART_900 : Nat := 0x1b8c1c8000
def PART_SYN_900 : Nat := 0x4410d53c1e7243be7afd297ea330d787cf2c9594282d2e2f2618682ffd2725604daa8416f9693c05b675f8afa4faa460326002318b03b796226361fd3af836f07be56c7c63eced44d4fa573613a85059d45def4e3eb74cbd3915bc5c2620d4307e8c33a059f281dc1977f872ea77e7ddf7c8e4ea75cbc7e87bc48e6216e61ef053efbf6fbc7e9f66ebc527b9faf4278b29f04c7e474488b3cc5406a69a940bd07af34f8759663272bfd5f926423fbc274ff6175cbba814ab2b7221d5422374606585c2a3206ba4ce33082a384237e0d146636fe8231ebf8221a1e1c1e1d45c905577443780140e01aaaada7b886100165db045a220880e01ab801b7e9e616090
def B_INNER : List Nat := [0x8d1b598001, 0x1d42980002, 0x9132b88004, 0x5e26fd8008, 0x9405018010, 0xa226f80020, 0x846ef18040, 0x9353c10080, 0xddae298100, 0xc465b40200, 0x32e7d0400, 0xcf9f0d0800]
def B_OUTER : List Nat := [0x888d409000, 0xf56d0ca000, 0xdeafb84000, 0x4fa7ee0000]
def S_INNER : List Nat := [0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014, 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000, 0xdddaae077a521c4eea0cc9a8615a994c73fa926c051e55a8b6b7a52a01c210732ec8be28728eae243a82b5712ad0295c74af6883d199ed1103771893de406001b5380103e89293045015a4d84045ade7a7702e3d23c8d0ce97b490110629b47ede7e0329005104be405aada5bd04723217c1499ac9f507a003aa8ca958879024400002046808162f70820dd6200c56d4d1d0fd13fb94f79844030c10010280531d08b649f44889ad828af9fe1fc0e82b0d9669f8d56879c38eea1220d8f47027273d442a0eae9c22ca04830bfd8e006d7fea4d694427a6c40805261f9fd4407766911920000a20ec2205bf90412082575501a8a01c0e6188800cbb8841c014, 0x728e1426cb7183dfa9a7692cb6f05e705c265a36d98bce301353689a361349a06866bda7930d391b9aad462a619936d565189d21d9fea86888fef356ab77b42076907cafa586ec0140a06b42040083f46f5bdb02f6900607f5d41741f3fff1a0040f47caff0fcefebfc72d9ea41259dc6d8d11c11e4369dbdaf82703df0fcd646d12826552e6897fc99765b9fcfd87816cdffbaa23ee9a5caf98a6581ee6cad472130628b6ef44a936c552fd8913c5645c4242aa54ee6f50db6439de88b1d1e465952e54eb073fb5ff35eeba1ab724837cbb88142baff1f1de77e7c16bb7bc905df7403ba0961e60478acaea886100127d8344a0208e1e2078a026bf8e416090, 0x52cdd94fba75084fd698f8daad7a9666c695b8c64dabbe68d02e9089a08268542a15c530bb760fa6ec2aa62b81e6d2ac33bc656cd8ec0b9320c3734149afbba07a77b56853e61dfd6662052f2da83529f75bdc67ceecab9fbe11afff0ddd86742bf8df707dfd0b2fac001ca2c8690c63938ddf7c11a93c8a2401440af1e6281000d05a18e87a9706c00a8736d7a3147c12680cca23c04cb5835cfcf7929428501b10bfae9b7f221c7ffa771d317c56e20316781fe82297990a7046466cb30e3422402a73a27cb098267d01069417e15b7deaab3a20356af2d05604c55fd7cc945db3443f200e0a21fd20503b8461c0165fb255a200021a21b0205b3f9c616180, 0x1c6c1017fcf49347ea278c333a99a2a574aa526a5c91f7f2e694a810c40088d0484d952a6674874bfe42839bb34786ece6194b20506c381102e6a0d34015b2507ff006fec7e49557b425075c21c8037ae4587e062aa4c12d055639ba446657500bb425c829769f06b4e78b96548a1131a1c0f36e04cb0900c1161500502454c07cd840827372956f45828bbdec820e3c44496a663242260ea4e45863443625c40900830e0df41652464586753ab80922a085e00200e2cb224a21566054695240070502199c7c95505c8583132c95d09e64660d62744d447006100688405c19547711156641841021115505440a418102751a90c661101000207fa68014418194, 0x50094ddeef7413cff392c40db62917f875f7e720cdab4638698adf935d84c82007ed2038ea1e850a7c823ab10337b2dc08fc6b5c5274b3ea318e46eeca8de9901477f1b8b48024bb76985c5dec30f788edfcfb070ad16047d84584735a46abd023f7d40a42042b5fc692c5d80e3f528bb255b9fedfb22577392643ea9d5fb7300277ed0c14ea893fea3a832fc52fb5f202096ed5774c40927a9059be16e7e9d41779c8aeff700c377630a48bb404f5d182daef052abf5a6ea95c145d82ebf3c0277fe88861961575da8a93878102661f003655e2e84d1703e39006c5cb2ab8542211116a00881061382005041420e01008d7542a80100001a3202ec40420a194, 0x34d1427f86e810ae6ff544a13883f207df8ae260f936d76fa7aa257644b166a45c0bf53f0811b3e87cc5c13e14dd18b84c282700912936052a4aa0faa0d00950756074aa40027e9034aa262bfa70e6f9dfd07f669e874ff73705b3152022590478577871b79844a139d7735418f22c5f758a6a9e07dabbde9973d84ce2d56eb40b405a63fee6972f66258f906a2aae60fcb7c4de1255aa8b0e2018e3c845c440201ab69760e27e9ecbc7b54f4fa0d2cbef419537c593852959bf91a8b66ba59040b21758c9110e7b954ff7bf1d820f9d2b2776ee62ffd677dc7fe0ae7c2869d02a91516280100461b928dfd51820a0902ae4450a809e1041e12a820006208084, 0x102a466e4971ab07811da42ca1ea5e315cb02884d9b18ea0439f4498f08641a06c87ed30990d19a64aaff60221b4369c09381311d9de02e20099f2ece1e7bda07f90786ea406c6d5b2f84241d05003d167db7902f69bcad7e712978dbf2c58a0752bc7382d8ffa73ce17208aeafcd9d37c0d5f461e70f9775fcfd14b8fdda164679a907f88e6815741b7c1ad7cae87ba29b067be23cea6a30ea03e2bd855c5d46e198308246f683d63cd4427c642c5117fe113aad4dfcbf78b0e21aad621dde465bf0073c1871b39fa3ab5be422024da18b332feab9f9f039833e6c8216071100044040480961461b8289ad1080080040023010220880420e9a2f79112000010, 0x68ad86319607f0b820ca94551c4b516b5e149d7e042cf8f0a09ad05adfb6440045be818a7c1ea60712123e394593fe01df596c1010e8be1311e131a41b7c53b00f9576c5208eb245901f489efbd0272675830448211a0dd83c07916a0791067056dd53b121f7f1dee7b205b7e7ede39da1c8b1f26450ebfef142e86084901c5477bfe5ef9908026189f2041494ad81dac500d080465308a54108c222801120006df34db98b9b40f28408fb587e5678f8a221b363bfdd271c6032ad8fc8d80e2442baff9d9ef20e4a353f94006eb5581476aebfadbd8c4377eda9e026ca5fc8c47755556ee1060001ed75509102410182551a91c641041461dad5485114618184, 0x520dd44aaa6362afc3c754eab3f0a3a428a25f2649b6cf1557c81dced82385400d7385363c7f15d9ecd76da336dfa8e5b178a911d1ee860282acf2e37bf9bca07ab542eb43ee6d46342d07c50e10655ea15b1f2c1fb40897bbc0ac7f672653742ff806c011910b5d0a976b21f73b62c9d40d9cbf749a72c033823f4067e42a0426e6968ce56e9d0eef550fa4f8060ff838b100ea6522bad12e645a72dc3626405a85cf27496b2634e6c76c2701bdb0a3ce043743af4c680029113c3472a126342000390d340f901e36fd1316125fc89f57c17bab1cb843560a4405ae77d6cd945db3c47f41120421b97fc251086180925fb055a2610a1440e35f8e901e614180, 0x4ab1d6cb31009053c412d14980fa943d6dc6d0b8f19a60b854340360c58104946c1e30358e04248ab248a205937fce35fc292d14535530fe3b94c4ea8c4bcb8019e06b5761028a6cd84d3f6df1ed95f76ff69501f287a54a567bb6c9d59df4805e821d53fefabfa9e1909aee7eb0adb5b80058622b48f9c5913cff43489aeb142eecca8ae71a9c18a7a2278006f6286dc596459262dbee082b38a2eac7a30f1049973c975084061dd91804cafff186ffbbb30f8547d37bdbd343fa361a122c00026a007e9e76100e010249047fdf735f6e3bebb034a509205e5e054d081541805d80c040610c0001d6d740111261a1167dcfc4cec10a0421517fdd8500412000]
def S_INNER_10 : List Nat := [0xdddaae077a521c4eea0cc9a8615a994c73fa926c051e55a8b6b7a52a01c210732ec8be28728eae243a82b5712ad0295c74af6883d199ed1103771893de406001b5380103e89293045015a4d84045ade7a7702e3d23c8d0ce97b490110629b47ede7e0329005104be405aada5bd04723217c1499ac9f507a003aa8ca958879024400002046808162f70820dd6200c56d4d1d0fd13fb94f79844030c10010280531d08b649f44889ad828af9fe1fc0e82b0d9669f8d56879c38eea1220d8f47027273d442a0eae9c22ca04830bfd8e006d7fea4d694427a6c40805261f9fd4407766911920000a20ec2205bf90412082575501a8a01c0e6188800cbb8841c014, 0x728e1426cb7183dfa9a7692cb6f05e705c265a36d98bce301353689a361349a06866bda7930d391b9aad462a619936d565189d21d9fea86888fef356ab77b42076907cafa586ec0140a06b42040083f46f5bdb02f6900607f5d41741f3fff1a0040f47caff0fcefebfc72d9ea41259dc6d8d11c11e4369dbdaf82703df0fcd646d12826552e6897fc99765b9fcfd87816cdffbaa23ee9a5caf98a6581ee6cad472130628b6ef44a936c552fd8913c5645c4242aa54ee6f50db6439de88b1d1e465952e54eb073fb5ff35eeba1ab724837cbb88142baff1f1de77e7c16bb7bc905df7403ba0961e60478acaea886100127d8344a0208e1e2078a026bf8e416090, 0x52cdd94fba75084fd698f8daad7a9666c695b8c64dabbe68d02e9089a08268542a15c530bb760fa6ec2aa62b81e6d2ac33bc656cd8ec0b9320c3734149afbba07a77b56853e61dfd6662052f2da83529f75bdc67ceecab9fbe11afff0ddd86742bf8df707dfd0b2fac001ca2c8690c63938ddf7c11a93c8a2401440af1e6281000d05a18e87a9706c00a8736d7a3147c12680cca23c04cb5835cfcf7929428501b10bfae9b7f221c7ffa771d317c56e20316781fe82297990a7046466cb30e3422402a73a27cb098267d01069417e15b7deaab3a20356af2d05604c55fd7cc945db3443f200e0a21fd20503b8461c0165fb255a200021a21b0205b3f9c616180, 0x1c6c1017fcf49347ea278c333a99a2a574aa526a5c91f7f2e694a810c40088d0484d952a6674874bfe42839bb34786ece6194b20506c381102e6a0d34015b2507ff006fec7e49557b425075c21c8037ae4587e062aa4c12d055639ba446657500bb425c829769f06b4e78b96548a1131a1c0f36e04cb0900c1161500502454c07cd840827372956f45828bbdec820e3c44496a663242260ea4e45863443625c40900830e0df41652464586753ab80922a085e00200e2cb224a21566054695240070502199c7c95505c8583132c95d09e64660d62744d447006100688405c19547711156641841021115505440a418102751a90c661101000207fa68014418194, 0x50094ddeef7413cff392c40db62917f875f7e720cdab4638698adf935d84c82007ed2038ea1e850a7c823ab10337b2dc08fc6b5c5274b3ea318e46eeca8de9901477f1b8b48024bb76985c5dec30f788edfcfb070ad16047d84584735a46abd023f7d40a42042b5fc692c5d80e3f528bb255b9fedfb22577392643ea9d5fb7300277ed0c14ea893fea3a832fc52fb5f202096ed5774c40927a9059be16e7e9d41779c8aeff700c377630a48bb404f5d182daef052abf5a6ea95c145d82ebf3c0277fe88861961575da8a93878102661f003655e2e84d1703e39006c5cb2ab8542211116a00881061382005041420e01008d7542a80100001a3202ec40420a194, 0x34d1427f86e810ae6ff544a13883f207df8ae260f936d76fa7aa257644b166a45c0bf53f0811b3e87cc5c13e14dd18b84c282700912936052a4aa0faa0d00950756074aa40027e9034aa262bfa70e6f9dfd07f669e874ff73705b3152022590478577871b79844a139d7735418f22c5f758a6a9e07dabbde9973d84ce2d56eb40b405a63fee6972f66258f906a2aae60fcb7c4de1255aa8b0e2018e3c845c440201ab69760e27e9ecbc7b54f4fa0d2cbef419537c593852959bf91a8b66ba59040b21758c9110e7b954ff7bf1d820f9d2b2776ee62ffd677dc7fe0ae7c2869d02a91516280100461b928dfd51820a0902ae4450a809e1041e12a820006208084, 0x102a466e4971ab07811da42ca1ea5e315cb02884d9b18ea0439f4498f08641a06c87ed30990d19a64aaff60221b4369c09381311d9de02e20099f2ece1e7bda07f90786ea406c6d5b2f84241d05003d167db7902f69bcad7e712978dbf2c58a0752bc7382d8ffa73ce17208aeafcd9d37c0d5f461e70f9775fcfd14b8fdda164679a907f88e6815741b7c1ad7cae87ba29b067be23cea6a30ea03e2bd855c5d46e198308246f683d63cd4427c642c5117fe113aad4dfcbf78b0e21aad621dde465bf0073c1871b39fa3ab5be422024da18b332feab9f9f039833e6c8216071100044040480961461b8289ad1080080040023010220880420e9a2f79112000010, 0x68ad86319607f0b820ca94551c4b516b5e149d7e042cf8f0a09ad05adfb6440045be818a7c1ea60712123e394593fe01df596c1010e8be1311e131a41b7c53b00f9576c5208eb245901f489efbd0272675830448211a0dd83c07916a0791067056dd53b121f7f1dee7b205b7e7ede39da1c8b1f26450ebfef142e86084901c5477bfe5ef9908026189f2041494ad81dac500d080465308a54108c222801120006df34db98b9b40f28408fb587e5678f8a221b363bfdd271c6032ad8fc8d80e2442baff9d9ef20e4a353f94006eb5581476aebfadbd8c4377eda9e026ca5fc8c47755556ee1060001ed75509102410182551a91c641041461dad5485114618184, 0x520dd44aaa6362afc3c754eab3f0a3a428a25f2649b6cf1557c81dced82385400d7385363c7f15d9ecd76da336dfa8e5b178a911d1ee860282acf2e37bf9bca07ab542eb43ee6d46342d07c50e10655ea15b1f2c1fb40897bbc0ac7f672653742ff806c011910b5d0a976b21f73b62c9d40d9cbf749a72c033823f4067e42a0426e6968ce56e9d0eef550fa4f8060ff838b100ea6522bad12e645a72dc3626405a85cf27496b2634e6c76c2701bdb0a3ce043743af4c680029113c3472a126342000390d340f901e36fd1316125fc89f57c17bab1cb843560a4405ae77d6cd945db3c47f41120421b97fc251086180925fb055a2610a1440e35f8e901e614180, 0x4ab1d6cb31009053c412d14980fa943d6dc6d0b8f19a60b854340360c58104946c1e30358e04248ab248a205937fce35fc292d14535530fe3b94c4ea8c4bcb8019e06b5761028a6cd84d3f6df1ed95f76ff69501f287a54a567bb6c9d59df4805e821d53fefabfa9e1909aee7eb0adb5b80058622b48f9c5913cff43489aeb142eecca8ae71a9c18a7a2278006f6286dc596459262dbee082b38a2eac7a30f1049973c975084061dd91804cafff186ffbbb30f8547d37bdbd343fa361a122c00026a007e9e76100e010249047fdf735f6e3bebb034a509205e5e054d081541805d80c040610c0001d6d740111261a1167dcfc4cec10a0421517fdd8500412000]
def S_OUTER : List Nat := [0x74c01fd0ef61b04fbaf26819b3a3179211cf47689dae4637600aaebd7f1348f06769248caf0999085e2d4cb6e0bd26dd8bcc2e6c5a75bbe00016c6f1ea27a8507487e3afb5824e39a6bd11e9e818f3afb8fc2e050bd06af7e8429555fad301900162a019161bfa5d74d27d591d37c7b16e0fad1c7ff305c5392c23631f29a9a4020bf78411f6893789878520c22525c6ab69dd64259d4a17ebcc9cae1c62c11416f1c611af7b70bf2d50c235848ea49857f45badfdaa7af7a181ca57080205842048c4e6759bbaffda3096066120b2523ad036ef95993da03b9a0040e1a06c8000774033419a0e61805dc2bb92002104007f816ee1040a205afd15eb8e004080, 0x4a60df88ff02c9b878e78970195990135f450838142c68fd3a5ab6d6388545e44ba3d41c4c1b9eb0f035703bb09bea24ba652a7d42a28e72a05436197f41b7e0632567e8858ee6287cb71db4ddad202ad5afaf4d280f624daf6eb062e12486605bfc274965783d1c70e72f7ac627e2985ddd069ee5cbb2647ed9ce81432bd4e459428cff53941b708c4f2232b9f73a6ba94081f73655400eb48059d10d72e2042c94f336b61200c9d465af37c6073a9d566aa8cd7c0082b42032859646ca07a040c82e6355e534bdf8002b3be06a11cb28362242f7cebca01a2be50022eae4442266951dc19c0e6092df8f7f8e20c114288bd44461940a204bd5113b9a20c104, 0x743ed3a9eae7e3edd1855c6aa123caa7de7ac206ad820e8f47d193be14b6a95044df3c181a6ea11a6ad096b6154036951930503541273c0ca28c4723dc69a5606535196de768a72aae3a0de8fa6532add7a90d4db83e2567c9f99f414af72120516af77a0893eef8e1370ea2d2e5593d900754bc3ee1a22622c2e160c5b400941b6f6967ea68170fc4e242297c830fae00d9a2c06340d004e788986ad52706c42ee28aa6867d56f863556f9746a759132b1149707e1b7a5d0a935ba71ab1546465effdc402941b187fb7a53a0420489a38aba3a6a38fc074abb1e7aa8303d11000440008a08e1021d50218d10800808000020002008c106179aaaed100200010, 0x5c3ede0b45812bf1e25fd5760c48905ca03bdafef18658d7e281546f7f23a9d0231470b756031baf3c2f660cd7796abc9b751969409725e719711085e93bc4e014356638c580771256456fdaf648f2fb8ad398040a9e01675f012855bb66d1a05d2bb7c8e68d4e4ea2a5eababc8950a8ffc202ba0aa9d7dd37ff8b215ebed9941975f1f9f31e9d31c437e69dbcfc8b95286f7f4060880838c6d4025d8a850bc470710caf140972619715f003c4bf1927759742b83fbfdedb98f363df86a1546445b7eaa2341f9b1e6cb7ec3a2737d2c376d02b041f93c97139b3e781a216d09055444008c196142083dfcad11a6121167defc4ecc180142169fd3fd502612010]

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
private theorem basis_syn_0 : checkBasisSyn 0x8d1b598001 0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014 = true := by decide
private theorem basis_syn_1 : checkBasisSyn 0x1d42980002 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 = true := by decide
private theorem basis_syn_2 : checkBasisSyn 0x9132b88004 0xdddaae077a521c4eea0cc9a8615a994c73fa926c051e55a8b6b7a52a01c210732ec8be28728eae243a82b5712ad0295c74af6883d199ed1103771893de406001b5380103e89293045015a4d84045ade7a7702e3d23c8d0ce97b490110629b47ede7e0329005104be405aada5bd04723217c1499ac9f507a003aa8ca958879024400002046808162f70820dd6200c56d4d1d0fd13fb94f79844030c10010280531d08b649f44889ad828af9fe1fc0e82b0d9669f8d56879c38eea1220d8f47027273d442a0eae9c22ca04830bfd8e006d7fea4d694427a6c40805261f9fd4407766911920000a20ec2205bf90412082575501a8a01c0e6188800cbb8841c014 = true := by decide
private theorem basis_syn_3 : checkBasisSyn 0x5e26fd8008 0x728e1426cb7183dfa9a7692cb6f05e705c265a36d98bce301353689a361349a06866bda7930d391b9aad462a619936d565189d21d9fea86888fef356ab77b42076907cafa586ec0140a06b42040083f46f5bdb02f6900607f5d41741f3fff1a0040f47caff0fcefebfc72d9ea41259dc6d8d11c11e4369dbdaf82703df0fcd646d12826552e6897fc99765b9fcfd87816cdffbaa23ee9a5caf98a6581ee6cad472130628b6ef44a936c552fd8913c5645c4242aa54ee6f50db6439de88b1d1e465952e54eb073fb5ff35eeba1ab724837cbb88142baff1f1de77e7c16bb7bc905df7403ba0961e60478acaea886100127d8344a0208e1e2078a026bf8e416090 = true := by decide
private theorem basis_syn_4 : checkBasisSyn 0x9405018010 0x52cdd94fba75084fd698f8daad7a9666c695b8c64dabbe68d02e9089a08268542a15c530bb760fa6ec2aa62b81e6d2ac33bc656cd8ec0b9320c3734149afbba07a77b56853e61dfd6662052f2da83529f75bdc67ceecab9fbe11afff0ddd86742bf8df707dfd0b2fac001ca2c8690c63938ddf7c11a93c8a2401440af1e6281000d05a18e87a9706c00a8736d7a3147c12680cca23c04cb5835cfcf7929428501b10bfae9b7f221c7ffa771d317c56e20316781fe82297990a7046466cb30e3422402a73a27cb098267d01069417e15b7deaab3a20356af2d05604c55fd7cc945db3443f200e0a21fd20503b8461c0165fb255a200021a21b0205b3f9c616180 = true := by decide
private theorem basis_syn_5 : checkBasisSyn 0xa226f80020 0x1c6c1017fcf49347ea278c333a99a2a574aa526a5c91f7f2e694a810c40088d0484d952a6674874bfe42839bb34786ece6194b20506c381102e6a0d34015b2507ff006fec7e49557b425075c21c8037ae4587e062aa4c12d055639ba446657500bb425c829769f06b4e78b96548a1131a1c0f36e04cb0900c1161500502454c07cd840827372956f45828bbdec820e3c44496a663242260ea4e45863443625c40900830e0df41652464586753ab80922a085e00200e2cb224a21566054695240070502199c7c95505c8583132c95d09e64660d62744d447006100688405c19547711156641841021115505440a418102751a90c661101000207fa68014418194 = true := by decide
private theorem basis_syn_6 : checkBasisSyn 0x846ef18040 0x50094ddeef7413cff392c40db62917f875f7e720cdab4638698adf935d84c82007ed2038ea1e850a7c823ab10337b2dc08fc6b5c5274b3ea318e46eeca8de9901477f1b8b48024bb76985c5dec30f788edfcfb070ad16047d84584735a46abd023f7d40a42042b5fc692c5d80e3f528bb255b9fedfb22577392643ea9d5fb7300277ed0c14ea893fea3a832fc52fb5f202096ed5774c40927a9059be16e7e9d41779c8aeff700c377630a48bb404f5d182daef052abf5a6ea95c145d82ebf3c0277fe88861961575da8a93878102661f003655e2e84d1703e39006c5cb2ab8542211116a00881061382005041420e01008d7542a80100001a3202ec40420a194 = true := by decide
private theorem basis_syn_7 : checkBasisSyn 0x9353c10080 0x34d1427f86e810ae6ff544a13883f207df8ae260f936d76fa7aa257644b166a45c0bf53f0811b3e87cc5c13e14dd18b84c282700912936052a4aa0faa0d00950756074aa40027e9034aa262bfa70e6f9dfd07f669e874ff73705b3152022590478577871b79844a139d7735418f22c5f758a6a9e07dabbde9973d84ce2d56eb40b405a63fee6972f66258f906a2aae60fcb7c4de1255aa8b0e2018e3c845c440201ab69760e27e9ecbc7b54f4fa0d2cbef419537c593852959bf91a8b66ba59040b21758c9110e7b954ff7bf1d820f9d2b2776ee62ffd677dc7fe0ae7c2869d02a91516280100461b928dfd51820a0902ae4450a809e1041e12a820006208084 = true := by decide
private theorem basis_syn_8 : checkBasisSyn 0xddae298100 0x102a466e4971ab07811da42ca1ea5e315cb02884d9b18ea0439f4498f08641a06c87ed30990d19a64aaff60221b4369c09381311d9de02e20099f2ece1e7bda07f90786ea406c6d5b2f84241d05003d167db7902f69bcad7e712978dbf2c58a0752bc7382d8ffa73ce17208aeafcd9d37c0d5f461e70f9775fcfd14b8fdda164679a907f88e6815741b7c1ad7cae87ba29b067be23cea6a30ea03e2bd855c5d46e198308246f683d63cd4427c642c5117fe113aad4dfcbf78b0e21aad621dde465bf0073c1871b39fa3ab5be422024da18b332feab9f9f039833e6c8216071100044040480961461b8289ad1080080040023010220880420e9a2f79112000010 = true := by decide
private theorem basis_syn_9 : checkBasisSyn 0xc465b40200 0x68ad86319607f0b820ca94551c4b516b5e149d7e042cf8f0a09ad05adfb6440045be818a7c1ea60712123e394593fe01df596c1010e8be1311e131a41b7c53b00f9576c5208eb245901f489efbd0272675830448211a0dd83c07916a0791067056dd53b121f7f1dee7b205b7e7ede39da1c8b1f26450ebfef142e86084901c5477bfe5ef9908026189f2041494ad81dac500d080465308a54108c222801120006df34db98b9b40f28408fb587e5678f8a221b363bfdd271c6032ad8fc8d80e2442baff9d9ef20e4a353f94006eb5581476aebfadbd8c4377eda9e026ca5fc8c47755556ee1060001ed75509102410182551a91c641041461dad5485114618184 = true := by decide
private theorem basis_syn_10 : checkBasisSyn 0x32e7d0400 0x520dd44aaa6362afc3c754eab3f0a3a428a25f2649b6cf1557c81dced82385400d7385363c7f15d9ecd76da336dfa8e5b178a911d1ee860282acf2e37bf9bca07ab542eb43ee6d46342d07c50e10655ea15b1f2c1fb40897bbc0ac7f672653742ff806c011910b5d0a976b21f73b62c9d40d9cbf749a72c033823f4067e42a0426e6968ce56e9d0eef550fa4f8060ff838b100ea6522bad12e645a72dc3626405a85cf27496b2634e6c76c2701bdb0a3ce043743af4c680029113c3472a126342000390d340f901e36fd1316125fc89f57c17bab1cb843560a4405ae77d6cd945db3c47f41120421b97fc251086180925fb055a2610a1440e35f8e901e614180 = true := by decide
private theorem basis_syn_11 : checkBasisSyn 0xcf9f0d0800 0x4ab1d6cb31009053c412d14980fa943d6dc6d0b8f19a60b854340360c58104946c1e30358e04248ab248a205937fce35fc292d14535530fe3b94c4ea8c4bcb8019e06b5761028a6cd84d3f6df1ed95f76ff69501f287a54a567bb6c9d59df4805e821d53fefabfa9e1909aee7eb0adb5b80058622b48f9c5913cff43489aeb142eecca8ae71a9c18a7a2278006f6286dc596459262dbee082b38a2eac7a30f1049973c975084061dd91804cafff186ffbbb30f8547d37bdbd343fa361a122c00026a007e9e76100e010249047fdf735f6e3bebb034a509205e5e054d081541805d80c040610c0001d6d740111261a1167dcfc4cec10a0421517fdd8500412000 = true := by decide
private theorem basis_syn_12 : checkBasisSyn 0x888d409000 0x74c01fd0ef61b04fbaf26819b3a3179211cf47689dae4637600aaebd7f1348f06769248caf0999085e2d4cb6e0bd26dd8bcc2e6c5a75bbe00016c6f1ea27a8507487e3afb5824e39a6bd11e9e818f3afb8fc2e050bd06af7e8429555fad301900162a019161bfa5d74d27d591d37c7b16e0fad1c7ff305c5392c23631f29a9a4020bf78411f6893789878520c22525c6ab69dd64259d4a17ebcc9cae1c62c11416f1c611af7b70bf2d50c235848ea49857f45badfdaa7af7a181ca57080205842048c4e6759bbaffda3096066120b2523ad036ef95993da03b9a0040e1a06c8000774033419a0e61805dc2bb92002104007f816ee1040a205afd15eb8e004080 = true := by decide
private theorem basis_syn_13 : checkBasisSyn 0xf56d0ca000 0x4a60df88ff02c9b878e78970195990135f450838142c68fd3a5ab6d6388545e44ba3d41c4c1b9eb0f035703bb09bea24ba652a7d42a28e72a05436197f41b7e0632567e8858ee6287cb71db4ddad202ad5afaf4d280f624daf6eb062e12486605bfc274965783d1c70e72f7ac627e2985ddd069ee5cbb2647ed9ce81432bd4e459428cff53941b708c4f2232b9f73a6ba94081f73655400eb48059d10d72e2042c94f336b61200c9d465af37c6073a9d566aa8cd7c0082b42032859646ca07a040c82e6355e534bdf8002b3be06a11cb28362242f7cebca01a2be50022eae4442266951dc19c0e6092df8f7f8e20c114288bd44461940a204bd5113b9a20c104 = true := by decide
private theorem basis_syn_14 : checkBasisSyn 0xdeafb84000 0x743ed3a9eae7e3edd1855c6aa123caa7de7ac206ad820e8f47d193be14b6a95044df3c181a6ea11a6ad096b6154036951930503541273c0ca28c4723dc69a5606535196de768a72aae3a0de8fa6532add7a90d4db83e2567c9f99f414af72120516af77a0893eef8e1370ea2d2e5593d900754bc3ee1a22622c2e160c5b400941b6f6967ea68170fc4e242297c830fae00d9a2c06340d004e788986ad52706c42ee28aa6867d56f863556f9746a759132b1149707e1b7a5d0a935ba71ab1546465effdc402941b187fb7a53a0420489a38aba3a6a38fc074abb1e7aa8303d11000440008a08e1021d50218d10800808000020002008c106179aaaed100200010 = true := by decide
private theorem basis_syn_15 : checkBasisSyn 0x4fa7ee0000 0x5c3ede0b45812bf1e25fd5760c48905ca03bdafef18658d7e281546f7f23a9d0231470b756031baf3c2f660cd7796abc9b751969409725e719711085e93bc4e014356638c580771256456fdaf648f2fb8ad398040a9e01675f012855bb66d1a05d2bb7c8e68d4e4ea2a5eababc8950a8ffc202ba0aa9d7dd37ff8b215ebed9941975f1f9f31e9d31c437e69dbcfc8b95286f7f4060880838c6d4025d8a850bc470710caf140972619715f003c4bf1927759742b83fbfdedb98f363df86a1546445b7eaa2341f9b1e6cb7ec3a2737d2c376d02b041f93c97139b3e781a216d09055444008c196142083dfcad11a6121167defc4ecc180142169fd3fd502612010 = true := by decide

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

private theorem baseQ_eq_12 : evalListXor B_OUTER.reverse 12 PART_900 = 0x8a844ac000 := by decide
private theorem baseS_eq_12 : evalListXor S_OUTER.reverse 12 PART_SYN_900 = 0x6c10d89eb1148ba24927a0620e5b8d7cb16d8d6c742978778348affe96b225e02a61c8b9b50486b0e08a081566c3f849b0254b6d8ab3ae7d999e365b0faa57700ae5132941043d7c2c8535041f85900f89277a078c1768bdafed0b48d7b124b072cd7312b7ec216a5ae51c6a841bee48980db2ec4183b2136ef9e4238decc7f051f527f1a5081558eb10830d3a8ba3b0014691fe448c508fed089c91c53606d02460c98ecb1216eb4b9566b2c027fc1311701c94fa0cb02db91219adde33746045ddd5c516e024c82008633861207a880818e74a9f02b687b3a3e1eac0c15d1000770437e10c0a00fc77087b9a00a180205d814ce1840a41bbd78a7a9c204090 := by decide
private theorem chunk_12_0 : checkChunk [755, 853, 2108, 2561, 3653, 3948, 4067] S_INNER_10 0 0x6c10d89eb1148ba24927a0620e5b8d7cb16d8d6c742978778348affe96b225e02a61c8b9b50486b0e08a081566c3f849b0254b6d8ab3ae7d999e365b0faa57700ae5132941043d7c2c8535041f85900f89277a078c1768bdafed0b48d7b124b072cd7312b7ec216a5ae51c6a841bee48980db2ec4183b2136ef9e4238decc7f051f527f1a5081558eb10830d3a8ba3b0014691fe448c508fed089c91c53606d02460c98ecb1216eb4b9566b2c027fc1311701c94fa0cb02db91219adde33746045ddd5c516e024c82008633861207a880818e74a9f02b687b3a3e1eac0c15d1000770437e10c0a00fc77087b9a00a180205d814ce1840a41bbd78a7a9c204090 = true := by decide
private theorem chunk_12_1 : checkChunk [755, 853, 2108, 2561, 3653, 3948, 4067] S_INNER_10 1 0x21c8cc5dff74add8ee07c5238531a188377da56a89fbe6db0e432aece06ad7443bd6d8a1b6a82bbc612b63e518004153bdce059daffb077b170169397b1eee06cd2acbd96683d46e8a2124bf1e543d421afcc4a046a834db62b999c9542d5a0700b3a98747bfa11d842c7e892a833f8098d48856740b0bd0fcfbd21197eabb001afff7d0460031f6fe804bf552fbc7402293b88742c6c5040f41c80039509c431f4f780d66b640dd2e8fd0df4da33f0b2c74cf75231240aa8735bc9c0337c6447ffd3cd2278bb987cb78507847f890f5cd8ea06415870d571a3e2a3c8d55c905577c477a08a1a20d50045bf8461c0925da144a000101a412a88627e9c616090 = true := by decide
private theorem chunk_12_2 : checkChunk [755, 853, 2108, 2561, 3653, 3948, 4067] S_INNER_10 2 0x6c3f0e34b57adbc7e8609d9bba28621321a9b02e2d8577e2ac97b90ba092cb647e5c000316720a42307a2300a3a5526c82953279c07611ff0a0441739c379f900bb792b8126cbfd75c8d264925dd05dbb100ed2e6c68c8bf2cfb3cc954ddfc8408125422fcfc7a0bdcf091d012d984db821a29aab2d92c836ed243ecb8a6697453d1e3fb9970096ec14aef8647543451134e08ef318c5c1bfb4ca136d536044036e935ae10765c563ba2e8ab029edaf5a16fdb69bc22032d9b9d11f57af9841060c8f999b6fe9a5c02c07cafe035dd16454cbffcd7c39504fbb3e4aedf5fc9d07755556ee1080021c6d55d9506414182770a81e66190004179ff824014618084 = true := by decide
private theorem chunk_12_3 : checkChunk [755, 853, 2108, 2561, 3653, 3948, 4067] S_INNER_10 3 0x2335a6fdb991ab82fa741ab8c20f57713b3e714f133b1f89f3b245bf82643f01780a530b81c0e4916e29d2b94e6ae30096c994d903a0ff522ea61bb042c26006d802d2cc500bfed98aa0106cbbdd60019885b63e415234f353dae1d162e0d940ad41da83f6ba1705e574a52046a596b139ad3c3941a2e2d0fe41aee2c340534038b3b7738181f2945b2683428f02b951021a299012c60c456b0212713950b54237d0ba00d0f2eb0a2df73143663151602d88b0a141f970a8afc539164f98c1462eaff918266050c5e7f9a90056a2e91118cb2b00999535639b3e7e7d74bc8502255952ea08e1001efa21051182020900af6440a80041041e8a06a441420a084 = true := by decide
theorem chunk_12 : checkChunk [755, 853, 2108, 2561, 3653, 3948, 4067] S_INNER 0 0x6c10d89eb1148ba24927a0620e5b8d7cb16d8d6c742978778348affe96b225e02a61c8b9b50486b0e08a081566c3f849b0254b6d8ab3ae7d999e365b0faa57700ae5132941043d7c2c8535041f85900f89277a078c1768bdafed0b48d7b124b072cd7312b7ec216a5ae51c6a841bee48980db2ec4183b2136ef9e4238decc7f051f527f1a5081558eb10830d3a8ba3b0014691fe448c508fed089c91c53606d02460c98ecb1216eb4b9566b2c027fc1311701c94fa0cb02db91219adde33746045ddd5c516e024c82008633861207a880818e74a9f02b687b3a3e1eac0c15d1000770437e10c0a00fc77087b9a00a180205d814ce1840a41bbd78a7a9c204090 = true := by
  have hx0 : (0x6c10d89eb1148ba24927a0620e5b8d7cb16d8d6c742978778348affe96b225e02a61c8b9b50486b0e08a081566c3f849b0254b6d8ab3ae7d999e365b0faa57700ae5132941043d7c2c8535041f85900f89277a078c1768bdafed0b48d7b124b072cd7312b7ec216a5ae51c6a841bee48980db2ec4183b2136ef9e4238decc7f051f527f1a5081558eb10830d3a8ba3b0014691fe448c508fed089c91c53606d02460c98ecb1216eb4b9566b2c027fc1311701c94fa0cb02db91219adde33746045ddd5c516e024c82008633861207a880818e74a9f02b687b3a3e1eac0c15d1000770437e10c0a00fc77087b9a00a180205d814ce1840a41bbd78a7a9c204090 ^^^ 0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014) = 0x6c3f0e34b57adbc7e8609d9bba28621321a9b02e2d8577e2ac97b90ba092cb647e5c000316720a42307a2300a3a5526c82953279c07611ff0a0441739c379f900bb792b8126cbfd75c8d264925dd05dbb100ed2e6c68c8bf2cfb3cc954ddfc8408125422fcfc7a0bdcf091d012d984db821a29aab2d92c836ed243ecb8a6697453d1e3fb9970096ec14aef8647543451134e08ef318c5c1bfb4ca136d536044036e935ae10765c563ba2e8ab029edaf5a16fdb69bc22032d9b9d11f57af9841060c8f999b6fe9a5c02c07cafe035dd16454cbffcd7c39504fbb3e4aedf5fc9d07755556ee1080021c6d55d9506414182770a81e66190004179ff824014618084 := by decide
  have hx1 : (0x6c10d89eb1148ba24927a0620e5b8d7cb16d8d6c742978778348affe96b225e02a61c8b9b50486b0e08a081566c3f849b0254b6d8ab3ae7d999e365b0faa57700ae5132941043d7c2c8535041f85900f89277a078c1768bdafed0b48d7b124b072cd7312b7ec216a5ae51c6a841bee48980db2ec4183b2136ef9e4238decc7f051f527f1a5081558eb10830d3a8ba3b0014691fe448c508fed089c91c53606d02460c98ecb1216eb4b9566b2c027fc1311701c94fa0cb02db91219adde33746045ddd5c516e024c82008633861207a880818e74a9f02b687b3a3e1eac0c15d1000770437e10c0a00fc77087b9a00a180205d814ce1840a41bbd78a7a9c204090 ^^^ 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000) = 0x21c8cc5dff74add8ee07c5238531a188377da56a89fbe6db0e432aece06ad7443bd6d8a1b6a82bbc612b63e518004153bdce059daffb077b170169397b1eee06cd2acbd96683d46e8a2124bf1e543d421afcc4a046a834db62b999c9542d5a0700b3a98747bfa11d842c7e892a833f8098d48856740b0bd0fcfbd21197eabb001afff7d0460031f6fe804bf552fbc7402293b88742c6c5040f41c80039509c431f4f780d66b640dd2e8fd0df4da33f0b2c74cf75231240aa8735bc9c0337c6447ffd3cd2278bb987cb78507847f890f5cd8ea06415870d571a3e2a3c8d55c905577c477a08a1a20d50045bf8461c0925da144a000101a412a88627e9c616090 := by decide
  have hx2 : (0x6c3f0e34b57adbc7e8609d9bba28621321a9b02e2d8577e2ac97b90ba092cb647e5c000316720a42307a2300a3a5526c82953279c07611ff0a0441739c379f900bb792b8126cbfd75c8d264925dd05dbb100ed2e6c68c8bf2cfb3cc954ddfc8408125422fcfc7a0bdcf091d012d984db821a29aab2d92c836ed243ecb8a6697453d1e3fb9970096ec14aef8647543451134e08ef318c5c1bfb4ca136d536044036e935ae10765c563ba2e8ab029edaf5a16fdb69bc22032d9b9d11f57af9841060c8f999b6fe9a5c02c07cafe035dd16454cbffcd7c39504fbb3e4aedf5fc9d07755556ee1080021c6d55d9506414182770a81e66190004179ff824014618084 ^^^ 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000) = 0x2335a6fdb991ab82fa741ab8c20f57713b3e714f133b1f89f3b245bf82643f01780a530b81c0e4916e29d2b94e6ae30096c994d903a0ff522ea61bb042c26006d802d2cc500bfed98aa0106cbbdd60019885b63e415234f353dae1d162e0d940ad41da83f6ba1705e574a52046a596b139ad3c3941a2e2d0fe41aee2c340534038b3b7738181f2945b2683428f02b951021a299012c60c456b0212713950b54237d0ba00d0f2eb0a2df73143663151602d88b0a141f970a8afc539164f98c1462eaff918266050c5e7f9a90056a2e91118cb2b00999535639b3e7e7d74bc8502255952ea08e1001efa21051182020900af6440a80041041e8a06a441420a084 := by decide
  have h01 : checkChunk [755, 853, 2108, 2561, 3653, 3948, 4067] (0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 0 0x6c10d89eb1148ba24927a0620e5b8d7cb16d8d6c742978778348affe96b225e02a61c8b9b50486b0e08a081566c3f849b0254b6d8ab3ae7d999e365b0faa57700ae5132941043d7c2c8535041f85900f89277a078c1768bdafed0b48d7b124b072cd7312b7ec216a5ae51c6a841bee48980db2ec4183b2136ef9e4238decc7f051f527f1a5081558eb10830d3a8ba3b0014691fe448c508fed089c91c53606d02460c98ecb1216eb4b9566b2c027fc1311701c94fa0cb02db91219adde33746045ddd5c516e024c82008633861207a880818e74a9f02b687b3a3e1eac0c15d1000770437e10c0a00fc77087b9a00a180205d814ce1840a41bbd78a7a9c204090 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_12_0, by rw [hx1]; exact chunk_12_1⟩
  have h23 : checkChunk [755, 853, 2108, 2561, 3653, 3948, 4067] (0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 1 0x6c3f0e34b57adbc7e8609d9bba28621321a9b02e2d8577e2ac97b90ba092cb647e5c000316720a42307a2300a3a5526c82953279c07611ff0a0441739c379f900bb792b8126cbfd75c8d264925dd05dbb100ed2e6c68c8bf2cfb3cc954ddfc8408125422fcfc7a0bdcf091d012d984db821a29aab2d92c836ed243ecb8a6697453d1e3fb9970096ec14aef8647543451134e08ef318c5c1bfb4ca136d536044036e935ae10765c563ba2e8ab029edaf5a16fdb69bc22032d9b9d11f57af9841060c8f999b6fe9a5c02c07cafe035dd16454cbffcd7c39504fbb3e4aedf5fc9d07755556ee1080021c6d55d9506414182770a81e66190004179ff824014618084 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_12_2, by rw [hx2]; exact chunk_12_3⟩
  change checkChunk [755, 853, 2108, 2561, 3653, 3948, 4067] (0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014 :: 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 0 0x6c10d89eb1148ba24927a0620e5b8d7cb16d8d6c742978778348affe96b225e02a61c8b9b50486b0e08a081566c3f849b0254b6d8ab3ae7d999e365b0faa57700ae5132941043d7c2c8535041f85900f89277a078c1768bdafed0b48d7b124b072cd7312b7ec216a5ae51c6a841bee48980db2ec4183b2136ef9e4238decc7f051f527f1a5081558eb10830d3a8ba3b0014691fe448c508fed089c91c53606d02460c98ecb1216eb4b9566b2c027fc1311701c94fa0cb02db91219adde33746045ddd5c516e024c82008633861207a880818e74a9f02b687b3a3e1eac0c15d1000770437e10c0a00fc77087b9a00a180205d814ce1840a41bbd78a7a9c204090 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_12_hit_0_q : evalListXor B_INNER 755 0x8a844ac000 = 0xf6194b4cf4 := by decide
private theorem chunk_12_hit_0_a : checkWit900 0xf6194b4cf4 true 186 [0, 3, 4, 8, 9, 22, 68, 24, 29, 55, 26, 18, 33, 41, 70] [12, 18, 21, 26, 28, 29, 31, 35, 46, 52, 53, 54, 61, 64, 66, 69, 72, 74, 75, 81, 82, 83, 91, 92, 94, 98, 99, 106, 108, 114, 116, 118, 119, 121, 122, 123, 127, 132, 133, 135, 136, 138, 140] = true := by decide
private theorem chunk_12_hit_0_b : checkWit900 (sig900Inv 0xf6194b4cf4) true 23 [0, 2, 4, 59, 5, 24, 28, 57, 82, 70, 63, 9, 11, 35] [2, 3, 6, 7, 8, 12, 13, 17, 21, 24, 25, 39, 40, 41, 45, 51, 58, 59, 62, 65, 67, 68, 73, 75, 76, 80, 86, 87, 94, 98, 101, 104, 111, 116, 117, 123, 124, 134, 137, 140, 141, 146, 150] = true := by decide
private theorem chunk_12_hit_1_q : evalListXor B_INNER 853 0x8a844ac000 = 0x7f1f8fcaac := by decide
private theorem chunk_12_hit_1_a : checkWit900 0x7f1f8fcaac false 0 [0, 5, 7, 24, 41, 75, 58] [] = true := by decide
private theorem chunk_12_hit_1_b : checkWit900 (sig900Inv 0x7f1f8fcaac) false 0 [0, 4, 7, 63, 10, 57, 82, 84] [] = true := by decide
private theorem chunk_12_hit_2_q : evalListXor B_INNER 2108 0x8a844ac000 = 0x969be43c1 := by decide
private theorem chunk_12_hit_2_a : checkWit900 0x969be43c1 true 35 [0, 1, 2, 50, 10, 5, 71, 19, 70, 11, 6, 21, 25] [9, 11, 15, 17, 21, 23, 27, 29, 31, 33, 34, 35, 39, 44, 47, 51, 54, 60, 64, 71, 76, 77, 83, 84, 89, 94, 96, 99, 100, 102, 103, 104, 118, 130, 133, 136, 143, 145, 150, 156, 157, 162, 164] = true := by decide
private theorem chunk_12_hit_2_b : checkWit900 (sig900Inv 0x969be43c1) true 55 [0, 1, 3, 5, 22, 39, 62, 25, 43, 84, 35, 52, 53] [1, 3, 5, 7, 8, 14, 29, 32, 34, 38, 43, 45, 47, 49, 51, 53, 57, 59, 63, 64, 66, 68, 75, 76, 82, 85, 95, 99, 100, 104, 106, 109, 111, 112, 118, 122, 124, 132, 142, 145, 147, 149, 154] = true := by decide
private theorem chunk_12_hit_3_q : evalListXor B_INNER 2561 0x8a844ac000 = 0x5932a6c805 := by decide
private theorem chunk_12_hit_3_a : checkWit900 0x5932a6c805 false 0 [0, 5, 8, 79, 14, 64, 68, 78] [] = true := by decide
private theorem chunk_12_hit_3_b : checkWit900 (sig900Inv 0x5932a6c805) false 0 [0, 4, 7, 23, 8, 32, 34, 45, 39] [] = true := by decide
private theorem chunk_12_hit_4_q : evalListXor B_INNER 3653 0x8a844ac000 = 0x223372ca27 := by decide
private theorem chunk_12_hit_4_a : checkWit900 0x223372ca27 false 0 [0, 7, 8, 82, 9, 24, 35, 22, 29] [] = true := by decide
private theorem chunk_12_hit_4_b : checkWit900 (sig900Inv 0x223372ca27) false 0 [0, 4, 5, 54, 68, 80, 58] [] = true := by decide
private theorem chunk_12_hit_5_q : evalListXor B_INNER 3948 0x8a844ac000 = 0xea4a5a436f := by decide
private theorem chunk_12_hit_5_a : checkWit900 0xea4a5a436f false 0 [0, 1, 11, 36, 13, 28, 56, 80] [] = true := by decide
private theorem chunk_12_hit_5_b : checkWit900 (sig900Inv 0xea4a5a436f) false 0 [0, 13, 14, 77, 15, 18, 28, 40, 49] [] = true := by decide
private theorem chunk_12_hit_6_q : evalListXor B_INNER 4067 0x8a844ac000 = 0xab35b64c7f := by decide
private theorem chunk_12_hit_6_a : checkWit900 0xab35b64c7f true 22 [0, 2, 5, 21, 8, 9, 29, 16, 36, 58, 75, 40, 17, 51] [11, 12, 21, 26, 27, 28, 31, 35, 41, 49, 52, 53, 61, 64, 66, 68, 74, 75, 78, 82, 83, 87, 90, 92, 94, 96, 98, 99, 100, 101, 102, 106, 108, 114, 116, 118, 119, 129, 132, 133, 136, 139, 140] = true := by decide
private theorem chunk_12_hit_6_b : checkWit900 (sig900Inv 0xab35b64c7f) true 20 [0, 1, 4, 8, 18, 11, 29, 20, 75, 51, 35, 12, 41] [7, 8, 17, 20, 21, 25, 40, 41, 43, 45, 51, 53, 54, 55, 56, 58, 59, 62, 65, 67, 68, 69, 72, 73, 75, 76, 78, 79, 80, 82, 83, 86, 94, 98, 111, 119, 124, 128, 132, 133, 134, 137, 138] = true := by decide
private theorem chunk_12_kill (idx12 α : Nat) (useSig : Bool)
    (h12 : idx12 < 4096) (hα : α < 256)
    (hm0 : M0_q40_900 (evalSliceQ ((12 <<< 12) ||| idx12)) ≥ 39) :
    let q' := if useSig then sig900Inv (evalSliceQ ((12 <<< 12) ||| idx12)) else evalSliceQ ((12 <<< 12) ||| idx12)
    (∃ k, k < 85 ∧ PH60_from_q40_900 q' α (mu85 k) = 0) ∨ cntN40nz_q40_900 q' α ≥ 43 := by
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
  have hqeq : evalSliceQ ((12 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x8a844ac000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 12 = 12 from rfl, baseQ_eq_12]
  have hseq : evalSliceS ((12 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x6c10d89eb1148ba24927a0620e5b8d7cb16d8d6c742978778348affe96b225e02a61c8b9b50486b0e08a081566c3f849b0254b6d8ab3ae7d999e365b0faa57700ae5132941043d7c2c8535041f85900f89277a078c1768bdafed0b48d7b124b072cd7312b7ec216a5ae51c6a841bee48980db2ec4183b2136ef9e4238decc7f051f527f1a5081558eb10830d3a8ba3b0014691fe448c508fed089c91c53606d02460c98ecb1216eb4b9566b2c027fc1311701c94fa0cb02db91219adde33746045ddd5c516e024c82008633861207a880818e74a9f02b687b3a3e1eac0c15d1000770437e10c0a00fc77087b9a00a180205d814ce1840a41bbd78a7a9c204090 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 12 = 12 from rfl, baseS_eq_12]
  have hcc := checkChunk_spec [755, 853, 2108, 2561, 3653, 3948, 4067] S_INNER 0 0x6c10d89eb1148ba24927a0620e5b8d7cb16d8d6c742978778348affe96b225e02a61c8b9b50486b0e08a081566c3f849b0254b6d8ab3ae7d999e365b0faa57700ae5132941043d7c2c8535041f85900f89277a078c1768bdafed0b48d7b124b072cd7312b7ec216a5ae51c6a841bee48980db2ec4183b2136ef9e4238decc7f051f527f1a5081558eb10830d3a8ba3b0014691fe448c508fed089c91c53606d02460c98ecb1216eb4b9566b2c027fc1311701c94fa0cb02db91219adde33746045ddd5c516e024c82008633861207a880818e74a9f02b687b3a3e1eac0c15d1000770437e10c0a00fc77087b9a00a180205d814ce1840a41bbd78a7a9c204090 chunk_12 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((12 <<< 12) ||| idx12)) (evalSliceS ((12 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([755, 853, 2108, 2561, 3653, 3948, 4067] : List Nat) := by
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
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqeq, chunk_12_hit_0_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_12_hit_0_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_12_hit_0_b α hα
    · rw [hqeq, chunk_12_hit_1_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_12_hit_1_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_12_hit_1_b α hα
    · rw [hqeq, chunk_12_hit_2_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_12_hit_2_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_12_hit_2_b α hα
    · rw [hqeq, chunk_12_hit_3_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_12_hit_3_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_12_hit_3_b α hα
    · rw [hqeq, chunk_12_hit_4_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_12_hit_4_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_12_hit_4_b α hα
    · rw [hqeq, chunk_12_hit_5_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_12_hit_5_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_12_hit_5_b α hα
    · rw [hqeq, chunk_12_hit_6_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_12_hit_6_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_12_hit_6_b α hα

private theorem baseQ_eq_13 : evalListXor B_OUTER.reverse 13 PART_900 = 0x2090a5000 := by decide
private theorem baseS_eq_13 : evalListXor S_OUTER.reverse 13 PART_SYN_900 = 0x18d0c74e5e753bedf3d5c87bbdf89aeea0a2ca04e9873e40e3420143e9a16d104d08ec351a0d1fb8bea744a3867ede943be96501d0c6159d9988f0aae58dff207e62f086f48673458a3824edf79d63a031db540287c7024a47af9e1d2d62252073afd30ba1f7db372e376133992c29f9f6021ff03e70b7d657d5c74092c56e5453fed075b4fe9c6f6297062df8ae8676aa2f4c9a61111a9806c4003fd954c7c432910f9f6469665466c5a48744a9588b4684473907a6cada1893d3fad63171e465951123637b9e37fa38f53e0000c8da32c8d1a50a9b8b278839e1aa2161319000004404a09604617c2acac0080080842022002200800061e12a9f9112200010 := by decide
private theorem chunk_13_0 : checkChunk [1638, 1912] S_INNER_10 0 0x18d0c74e5e753bedf3d5c87bbdf89aeea0a2ca04e9873e40e3420143e9a16d104d08ec351a0d1fb8bea744a3867ede943be96501d0c6159d9988f0aae58dff207e62f086f48673458a3824edf79d63a031db540287c7024a47af9e1d2d62252073afd30ba1f7db372e376133992c29f9f6021ff03e70b7d657d5c74092c56e5453fed075b4fe9c6f6297062df8ae8676aa2f4c9a61111a9806c4003fd954c7c432910f9f6469665466c5a48744a9588b4684473907a6cada1893d3fad63171e465951123637b9e37fa38f53e0000c8da32c8d1a50a9b8b278839e1aa2161319000004404a09604617c2acac0080080842022002200800061e12a9f9112200010 = true := by decide
private theorem chunk_13_1 : checkChunk [1638, 1912] S_INNER_10 1 0x76dc93153096fa923412144b8bf00d8a92b89d3e3531f85ad0ee9c13b115e58424d44906b4631bb3983ffa88b13d22c8b010ce35808a0b97b166d0627d9646b018554f1223ea737f4e1f03a219fdb07b9953e24f0fbae9ba5e690cc96f91d43071699a816260004cac90bab18f9ff4496782e59918b3b57836e39e420657021403a408f915968a28e66f819f970a99b2a940e6ec51b12647ab38802e1ff7c8d027053191791014b2ffb83f3870549768e533175aaf9b5efd09f2919ec83179e067b7172b57e30167a6871301e55f3b5d6608dce9d4c14d754a39e2e32975301055008444e1101441555d87041661e1965ddec5cee11410617075779512612010 = true := by decide
private theorem chunk_13_2 : checkChunk [1638, 1912] S_INNER_10 2 0x18ff11e45a1b6b885292f582098b75813066f746b02b31d5cc9d17b6df8183941935248fb97b934a6e576fb6431874b109591c159a03aa1f0a128782761037c07f307117a7eef1eefa3037a0cdc5f67409fcc32b67b8a248c4b9a99cae0efd140970f43beae78056a822ec890fee436aec1584b6cd2a294657fe608fa78fc0d051da147f8886805948cd6aa685711197b827d58b1411160c10803d98c954c5542018f3bfbf0d2ce916f22a9e86107e6df69b80c4418879da3a1cdba272fb819440803d7fc36520a3d8f0eaa981156f447f9c8913425aa8a4c029e4ee3effa5507722155da0920e4046889f2e944160867775008880940a61230297ab9a61c004 = true := by decide
private theorem chunk_13_3 : checkChunk [1638, 1912] S_INNER_10 3 0x76f345bf34f8aaf7955529b23f83e2e5027ca07c6c9df7cfff318ae687350b0070e981bc1715974148cfd19d745b88ed82a0b721ca4fb41522fca74aee0b8e501907ce837082f1d43e1710ef23a525afa1747566efc549b8dd7f3b48ecfd0c040bb6bdb129705b2d2a85370b195d9eda7d957edfebe92be836c8398d331dac900180ccf329ee961ecc35ed14ead50e53bb487ffd24b12ad3bd7cbd890ff7ca40358ccdb1a2745e0f8f8fb121b2edb18e552cd0a7e9b5edfd2b7d99c66cfb899042a23b77f7fdbff3844f0c96644a9cc32b5c845f9c006ef60229e7a736eba4d02222d51de1141e606fffd2ea8a2001940a89c56461001a61b25d7faf9a20e004 = true := by decide
theorem chunk_13 : checkChunk [1638, 1912] S_INNER 0 0x18d0c74e5e753bedf3d5c87bbdf89aeea0a2ca04e9873e40e3420143e9a16d104d08ec351a0d1fb8bea744a3867ede943be96501d0c6159d9988f0aae58dff207e62f086f48673458a3824edf79d63a031db540287c7024a47af9e1d2d62252073afd30ba1f7db372e376133992c29f9f6021ff03e70b7d657d5c74092c56e5453fed075b4fe9c6f6297062df8ae8676aa2f4c9a61111a9806c4003fd954c7c432910f9f6469665466c5a48744a9588b4684473907a6cada1893d3fad63171e465951123637b9e37fa38f53e0000c8da32c8d1a50a9b8b278839e1aa2161319000004404a09604617c2acac0080080842022002200800061e12a9f9112200010 = true := by
  have hx0 : (0x18d0c74e5e753bedf3d5c87bbdf89aeea0a2ca04e9873e40e3420143e9a16d104d08ec351a0d1fb8bea744a3867ede943be96501d0c6159d9988f0aae58dff207e62f086f48673458a3824edf79d63a031db540287c7024a47af9e1d2d62252073afd30ba1f7db372e376133992c29f9f6021ff03e70b7d657d5c74092c56e5453fed075b4fe9c6f6297062df8ae8676aa2f4c9a61111a9806c4003fd954c7c432910f9f6469665466c5a48744a9588b4684473907a6cada1893d3fad63171e465951123637b9e37fa38f53e0000c8da32c8d1a50a9b8b278839e1aa2161319000004404a09604617c2acac0080080842022002200800061e12a9f9112200010 ^^^ 0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014) = 0x18ff11e45a1b6b885292f582098b75813066f746b02b31d5cc9d17b6df8183941935248fb97b934a6e576fb6431874b109591c159a03aa1f0a128782761037c07f307117a7eef1eefa3037a0cdc5f67409fcc32b67b8a248c4b9a99cae0efd140970f43beae78056a822ec890fee436aec1584b6cd2a294657fe608fa78fc0d051da147f8886805948cd6aa685711197b827d58b1411160c10803d98c954c5542018f3bfbf0d2ce916f22a9e86107e6df69b80c4418879da3a1cdba272fb819440803d7fc36520a3d8f0eaa981156f447f9c8913425aa8a4c029e4ee3effa5507722155da0920e4046889f2e944160867775008880940a61230297ab9a61c004 := by decide
  have hx1 : (0x18d0c74e5e753bedf3d5c87bbdf89aeea0a2ca04e9873e40e3420143e9a16d104d08ec351a0d1fb8bea744a3867ede943be96501d0c6159d9988f0aae58dff207e62f086f48673458a3824edf79d63a031db540287c7024a47af9e1d2d62252073afd30ba1f7db372e376133992c29f9f6021ff03e70b7d657d5c74092c56e5453fed075b4fe9c6f6297062df8ae8676aa2f4c9a61111a9806c4003fd954c7c432910f9f6469665466c5a48744a9588b4684473907a6cada1893d3fad63171e465951123637b9e37fa38f53e0000c8da32c8d1a50a9b8b278839e1aa2161319000004404a09604617c2acac0080080842022002200800061e12a9f9112200010 ^^^ 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000) = 0x76dc93153096fa923412144b8bf00d8a92b89d3e3531f85ad0ee9c13b115e58424d44906b4631bb3983ffa88b13d22c8b010ce35808a0b97b166d0627d9646b018554f1223ea737f4e1f03a219fdb07b9953e24f0fbae9ba5e690cc96f91d43071699a816260004cac90bab18f9ff4496782e59918b3b57836e39e420657021403a408f915968a28e66f819f970a99b2a940e6ec51b12647ab38802e1ff7c8d027053191791014b2ffb83f3870549768e533175aaf9b5efd09f2919ec83179e067b7172b57e30167a6871301e55f3b5d6608dce9d4c14d754a39e2e32975301055008444e1101441555d87041661e1965ddec5cee11410617075779512612010 := by decide
  have hx2 : (0x18ff11e45a1b6b885292f582098b75813066f746b02b31d5cc9d17b6df8183941935248fb97b934a6e576fb6431874b109591c159a03aa1f0a128782761037c07f307117a7eef1eefa3037a0cdc5f67409fcc32b67b8a248c4b9a99cae0efd140970f43beae78056a822ec890fee436aec1584b6cd2a294657fe608fa78fc0d051da147f8886805948cd6aa685711197b827d58b1411160c10803d98c954c5542018f3bfbf0d2ce916f22a9e86107e6df69b80c4418879da3a1cdba272fb819440803d7fc36520a3d8f0eaa981156f447f9c8913425aa8a4c029e4ee3effa5507722155da0920e4046889f2e944160867775008880940a61230297ab9a61c004 ^^^ 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000) = 0x76f345bf34f8aaf7955529b23f83e2e5027ca07c6c9df7cfff318ae687350b0070e981bc1715974148cfd19d745b88ed82a0b721ca4fb41522fca74aee0b8e501907ce837082f1d43e1710ef23a525afa1747566efc549b8dd7f3b48ecfd0c040bb6bdb129705b2d2a85370b195d9eda7d957edfebe92be836c8398d331dac900180ccf329ee961ecc35ed14ead50e53bb487ffd24b12ad3bd7cbd890ff7ca40358ccdb1a2745e0f8f8fb121b2edb18e552cd0a7e9b5edfd2b7d99c66cfb899042a23b77f7fdbff3844f0c96644a9cc32b5c845f9c006ef60229e7a736eba4d02222d51de1141e606fffd2ea8a2001940a89c56461001a61b25d7faf9a20e004 := by decide
  have h01 : checkChunk [1638, 1912] (0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 0 0x18d0c74e5e753bedf3d5c87bbdf89aeea0a2ca04e9873e40e3420143e9a16d104d08ec351a0d1fb8bea744a3867ede943be96501d0c6159d9988f0aae58dff207e62f086f48673458a3824edf79d63a031db540287c7024a47af9e1d2d62252073afd30ba1f7db372e376133992c29f9f6021ff03e70b7d657d5c74092c56e5453fed075b4fe9c6f6297062df8ae8676aa2f4c9a61111a9806c4003fd954c7c432910f9f6469665466c5a48744a9588b4684473907a6cada1893d3fad63171e465951123637b9e37fa38f53e0000c8da32c8d1a50a9b8b278839e1aa2161319000004404a09604617c2acac0080080842022002200800061e12a9f9112200010 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_13_0, by rw [hx1]; exact chunk_13_1⟩
  have h23 : checkChunk [1638, 1912] (0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 1 0x18ff11e45a1b6b885292f582098b75813066f746b02b31d5cc9d17b6df8183941935248fb97b934a6e576fb6431874b109591c159a03aa1f0a128782761037c07f307117a7eef1eefa3037a0cdc5f67409fcc32b67b8a248c4b9a99cae0efd140970f43beae78056a822ec890fee436aec1584b6cd2a294657fe608fa78fc0d051da147f8886805948cd6aa685711197b827d58b1411160c10803d98c954c5542018f3bfbf0d2ce916f22a9e86107e6df69b80c4418879da3a1cdba272fb819440803d7fc36520a3d8f0eaa981156f447f9c8913425aa8a4c029e4ee3effa5507722155da0920e4046889f2e944160867775008880940a61230297ab9a61c004 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_13_2, by rw [hx2]; exact chunk_13_3⟩
  change checkChunk [1638, 1912] (0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014 :: 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 0 0x18d0c74e5e753bedf3d5c87bbdf89aeea0a2ca04e9873e40e3420143e9a16d104d08ec351a0d1fb8bea744a3867ede943be96501d0c6159d9988f0aae58dff207e62f086f48673458a3824edf79d63a031db540287c7024a47af9e1d2d62252073afd30ba1f7db372e376133992c29f9f6021ff03e70b7d657d5c74092c56e5453fed075b4fe9c6f6297062df8ae8676aa2f4c9a61111a9806c4003fd954c7c432910f9f6469665466c5a48744a9588b4684473907a6cada1893d3fad63171e465951123637b9e37fa38f53e0000c8da32c8d1a50a9b8b278839e1aa2161319000004404a09604617c2acac0080080842022002200800061e12a9f9112200010 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_13_hit_0_q : evalListXor B_INNER 1638 0x2090a5000 = 0x6f7aea5666 := by decide
private theorem chunk_13_hit_0_a : checkWit900 0x6f7aea5666 true 184 [0, 4, 7, 15, 10, 18, 37, 49, 48, 36, 39, 13, 33, 44, 55] [6, 14, 33, 35, 38, 59, 63, 64, 65, 66, 67, 68, 69, 72, 73, 74, 75, 76, 77, 82, 83, 84, 85, 86, 87, 91, 92, 94, 95, 99, 100, 102, 106, 109, 111, 112, 121, 123, 124, 138, 141, 142, 143] = true := by decide
private theorem chunk_13_hit_0_b : checkWit900 (sig900Inv 0x6f7aea5666) true 130 [0, 2, 5, 24, 9, 16, 53, 28, 7, 64, 40, 46, 47, 33, 62] [1, 2, 6, 8, 10, 11, 15, 17, 21, 22, 24, 29, 33, 34, 36, 45, 50, 61, 62, 64, 73, 80, 83, 85, 89, 90, 91, 98, 101, 102, 107, 108, 111, 113, 114, 117, 120, 123, 124, 135, 137, 140, 141] = true := by decide
private theorem chunk_13_hit_1_q : evalListXor B_INNER 1912 0x2090a5000 = 0xb8ea3651ee := by decide
private theorem chunk_13_hit_1_a : checkWit900 0xb8ea3651ee true 203 [0, 1, 2, 10, 5, 14, 33, 29, 48, 27, 56, 63, 73, 17, 31] [8, 9, 11, 12, 13, 18, 19, 21, 22, 23, 27, 29, 31, 44, 46, 51, 55, 56, 58, 61, 62, 64, 65, 68, 69, 70, 71, 85, 96, 98, 100, 110, 112, 122, 126, 132, 136, 137, 138, 139, 142, 143, 161] = true := by decide
private theorem chunk_13_hit_1_b : checkWit900 (sig900Inv 0xb8ea3651ee) true 125 [0, 1, 5, 32, 7, 17, 22, 24, 58, 67, 57, 43, 74, 29, 40, 51] [1, 3, 6, 8, 15, 16, 20, 21, 23, 29, 31, 33, 43, 48, 50, 55, 57, 59, 61, 66, 69, 71, 75, 76, 78, 86, 87, 94, 97, 99, 104, 106, 112, 115, 116, 118, 122, 125, 127, 128, 129, 131, 132] = true := by decide
private theorem chunk_13_kill (idx12 α : Nat) (useSig : Bool)
    (h12 : idx12 < 4096) (hα : α < 256)
    (hm0 : M0_q40_900 (evalSliceQ ((13 <<< 12) ||| idx12)) ≥ 39) :
    let q' := if useSig then sig900Inv (evalSliceQ ((13 <<< 12) ||| idx12)) else evalSliceQ ((13 <<< 12) ||| idx12)
    (∃ k, k < 85 ∧ PH60_from_q40_900 q' α (mu85 k) = 0) ∨ cntN40nz_q40_900 q' α ≥ 43 := by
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
  have hqeq : evalSliceQ ((13 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x2090a5000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 13 = 13 from rfl, baseQ_eq_13]
  have hseq : evalSliceS ((13 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x18d0c74e5e753bedf3d5c87bbdf89aeea0a2ca04e9873e40e3420143e9a16d104d08ec351a0d1fb8bea744a3867ede943be96501d0c6159d9988f0aae58dff207e62f086f48673458a3824edf79d63a031db540287c7024a47af9e1d2d62252073afd30ba1f7db372e376133992c29f9f6021ff03e70b7d657d5c74092c56e5453fed075b4fe9c6f6297062df8ae8676aa2f4c9a61111a9806c4003fd954c7c432910f9f6469665466c5a48744a9588b4684473907a6cada1893d3fad63171e465951123637b9e37fa38f53e0000c8da32c8d1a50a9b8b278839e1aa2161319000004404a09604617c2acac0080080842022002200800061e12a9f9112200010 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 13 = 13 from rfl, baseS_eq_13]
  have hcc := checkChunk_spec [1638, 1912] S_INNER 0 0x18d0c74e5e753bedf3d5c87bbdf89aeea0a2ca04e9873e40e3420143e9a16d104d08ec351a0d1fb8bea744a3867ede943be96501d0c6159d9988f0aae58dff207e62f086f48673458a3824edf79d63a031db540287c7024a47af9e1d2d62252073afd30ba1f7db372e376133992c29f9f6021ff03e70b7d657d5c74092c56e5453fed075b4fe9c6f6297062df8ae8676aa2f4c9a61111a9806c4003fd954c7c432910f9f6469665466c5a48744a9588b4684473907a6cada1893d3fad63171e465951123637b9e37fa38f53e0000c8da32c8d1a50a9b8b278839e1aa2161319000004404a09604617c2acac0080080842022002200800061e12a9f9112200010 chunk_13 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((13 <<< 12) ||| idx12)) (evalSliceS ((13 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([1638, 1912] : List Nat) := by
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
    rcases hmem with rfl | rfl
    · rw [hqeq, chunk_13_hit_0_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_13_hit_0_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_13_hit_0_b α hα
    · rw [hqeq, chunk_13_hit_1_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_13_hit_1_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_13_hit_1_b α hα

private theorem baseQ_eq_14 : evalListXor B_OUTER.reverse 14 PART_900 = 0x7fe9466000 := by decide
private theorem baseS_eq_14 : evalListXor S_OUTER.reverse 14 PART_SYN_900 = 0x267007164e16421a31c0291217021d6fee2885546005108ab9121928ae37600461c21ca5f91f180010bf782ed658126d0a406110c811200f39ca004270ebe09069c074c1c48adb54503228b0c228b0255c88d54aa4180af00083bb2a3695a2d02931545bd2941c762a023310423c0cd0c5d0b472a448007710202aa2cec7131408b7ab0ef69c0e28675fa13f837c99dba806100972d910815988c540c844e4d408f43ab87d0016229ff0c9850620c68e471ab459860c329999209c3b98f973c00515fba643051075d8084803814a6b43202ec50868cc0a27a98804eae22bb9542211912a209004606ea887041420609408d6550880100061f0029b4106008194 := by decide
private theorem chunk_14_0 : checkChunk [458, 711, 892, 2002, 3778, 4025] S_INNER_10 0 0x267007164e16421a31c0291217021d6fee2885546005108ab9121928ae37600461c21ca5f91f180010bf782ed658126d0a406110c811200f39ca004270ebe09069c074c1c48adb54503228b0c228b0255c88d54aa4180af00083bb2a3695a2d02931545bd2941c762a023310423c0cd0c5d0b472a448007710202aa2cec7131408b7ab0ef69c0e28675fa13f837c99dba806100972d910815988c540c844e4d408f43ab87d0016229ff0c9850620c68e471ab459860c329999209c3b98f973c00515fba643051075d8084803814a6b43202ec50868cc0a27a98804eae22bb9542211912a209004606ea887041420609408d6550880100061f0029b4106008194 = true := by decide
private theorem chunk_14_1 : checkChunk [458, 711, 892, 2002, 3778, 4025] S_INNER_10 1 0x487c534d20f58365f607f522210a8a0bdc32d26ebcb3d6908abe8478f683e890081eb99657711c0b3627c605e11bee3181b9ca24985d3e051124208ae8f059000ff7cb5513e6db6e94150fff2c4863fef40063072c65e100194529fe746653c02bf71dd11103c70da8a5e892548fd16054504e1b828b02d9711673a05a557f5458ed738257f4186fe3a7268decd8861fab69ba7f42792c5ef47445510ee7ebc01d6004b6607964c4068d523a32dd096de4ade43a2e31a6be8841de5f86f97bc40737fdae779d8f2584b7ae3c641598c474eec844b696cc756b8807a3ea3fb8d47711516a6116144047dfcac00a410186752a90e461841061615d73450641a194 = true := by decide
private theorem chunk_14_2 : checkChunk [458, 711, 892, 2002, 3778, 4025] S_INNER_10 2 0x265fd1bc4a78127f908714eba371f2007eecb81639a91f1f96cd0fdd98178e8035ffd41f5a6994f2c04f533b133eb84838f0180482d49f8daa50776ae37628706892f55097e259ff203a3bfdf87025f164af42634467aaf283958cabb5f97ae453ee736b99844717ac17beaad4fe6643dfc72f3457129ee7100b8d6dfb8dbd900a936f04cae4121e4d05cdb4fea30e3aba0e891807d91c154fccf8e7d844e6441a7dc698a6645c9fefc7479cc499e068f70573a4c0228199bbaf94633c3383b02000d7fae31baee1fac05794005fccdd6d7a9dbe200d29a4e19801aefdb52d945533c07320940e41540ad2ea886180965f8155a200040a61322a937b8e414180 = true := by decide
private theorem chunk_14_3 : checkChunk [458, 711, 892, 2002, 3778, 4025] S_INNER_10 3 0x485385e7249bd3005740c8db957965644cf6ef2ce51fd905a561928dc0a306145c23712cf40790f9e6d7ed10247d4414b309b330d298818782be57a27b6d91e00ea54ac4408e59c5e41d1cb21610f62acc27f42ecc1a41029a531e7ff70a8bf451283ae15a139c6c2eb06528c24dbbf34e47d55d71d19c49713dd46f6f1fd1d05ac9b7886b8c0459c9fd4a06910711feb961236e377920cae23078f61ee7e9500fe9f896bb1d2e7976badc23f0642f8b54b223c7681f15beaaced60722338bb42222d1f2d78331b1a67fb1abe5003f5a39ba90f2fe57eff6239802e7f5a12c140033003361121e617d7d9f2e9600e184227d904ee1901a61a3757b7f8e006180 = true := by decide
theorem chunk_14 : checkChunk [458, 711, 892, 2002, 3778, 4025] S_INNER 0 0x267007164e16421a31c0291217021d6fee2885546005108ab9121928ae37600461c21ca5f91f180010bf782ed658126d0a406110c811200f39ca004270ebe09069c074c1c48adb54503228b0c228b0255c88d54aa4180af00083bb2a3695a2d02931545bd2941c762a023310423c0cd0c5d0b472a448007710202aa2cec7131408b7ab0ef69c0e28675fa13f837c99dba806100972d910815988c540c844e4d408f43ab87d0016229ff0c9850620c68e471ab459860c329999209c3b98f973c00515fba643051075d8084803814a6b43202ec50868cc0a27a98804eae22bb9542211912a209004606ea887041420609408d6550880100061f0029b4106008194 = true := by
  have hx0 : (0x267007164e16421a31c0291217021d6fee2885546005108ab9121928ae37600461c21ca5f91f180010bf782ed658126d0a406110c811200f39ca004270ebe09069c074c1c48adb54503228b0c228b0255c88d54aa4180af00083bb2a3695a2d02931545bd2941c762a023310423c0cd0c5d0b472a448007710202aa2cec7131408b7ab0ef69c0e28675fa13f837c99dba806100972d910815988c540c844e4d408f43ab87d0016229ff0c9850620c68e471ab459860c329999209c3b98f973c00515fba643051075d8084803814a6b43202ec50868cc0a27a98804eae22bb9542211912a209004606ea887041420609408d6550880100061f0029b4106008194 ^^^ 0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014) = 0x265fd1bc4a78127f908714eba371f2007eecb81639a91f1f96cd0fdd98178e8035ffd41f5a6994f2c04f533b133eb84838f0180482d49f8daa50776ae37628706892f55097e259ff203a3bfdf87025f164af42634467aaf283958cabb5f97ae453ee736b99844717ac17beaad4fe6643dfc72f3457129ee7100b8d6dfb8dbd900a936f04cae4121e4d05cdb4fea30e3aba0e891807d91c154fccf8e7d844e6441a7dc698a6645c9fefc7479cc499e068f70573a4c0228199bbaf94633c3383b02000d7fae31baee1fac05794005fccdd6d7a9dbe200d29a4e19801aefdb52d945533c07320940e41540ad2ea886180965f8155a200040a61322a937b8e414180 := by decide
  have hx1 : (0x267007164e16421a31c0291217021d6fee2885546005108ab9121928ae37600461c21ca5f91f180010bf782ed658126d0a406110c811200f39ca004270ebe09069c074c1c48adb54503228b0c228b0255c88d54aa4180af00083bb2a3695a2d02931545bd2941c762a023310423c0cd0c5d0b472a448007710202aa2cec7131408b7ab0ef69c0e28675fa13f837c99dba806100972d910815988c540c844e4d408f43ab87d0016229ff0c9850620c68e471ab459860c329999209c3b98f973c00515fba643051075d8084803814a6b43202ec50868cc0a27a98804eae22bb9542211912a209004606ea887041420609408d6550880100061f0029b4106008194 ^^^ 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000) = 0x487c534d20f58365f607f522210a8a0bdc32d26ebcb3d6908abe8478f683e890081eb99657711c0b3627c605e11bee3181b9ca24985d3e051124208ae8f059000ff7cb5513e6db6e94150fff2c4863fef40063072c65e100194529fe746653c02bf71dd11103c70da8a5e892548fd16054504e1b828b02d9711673a05a557f5458ed738257f4186fe3a7268decd8861fab69ba7f42792c5ef47445510ee7ebc01d6004b6607964c4068d523a32dd096de4ade43a2e31a6be8841de5f86f97bc40737fdae779d8f2584b7ae3c641598c474eec844b696cc756b8807a3ea3fb8d47711516a6116144047dfcac00a410186752a90e461841061615d73450641a194 := by decide
  have hx2 : (0x265fd1bc4a78127f908714eba371f2007eecb81639a91f1f96cd0fdd98178e8035ffd41f5a6994f2c04f533b133eb84838f0180482d49f8daa50776ae37628706892f55097e259ff203a3bfdf87025f164af42634467aaf283958cabb5f97ae453ee736b99844717ac17beaad4fe6643dfc72f3457129ee7100b8d6dfb8dbd900a936f04cae4121e4d05cdb4fea30e3aba0e891807d91c154fccf8e7d844e6441a7dc698a6645c9fefc7479cc499e068f70573a4c0228199bbaf94633c3383b02000d7fae31baee1fac05794005fccdd6d7a9dbe200d29a4e19801aefdb52d945533c07320940e41540ad2ea886180965f8155a200040a61322a937b8e414180 ^^^ 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000) = 0x485385e7249bd3005740c8db957965644cf6ef2ce51fd905a561928dc0a306145c23712cf40790f9e6d7ed10247d4414b309b330d298818782be57a27b6d91e00ea54ac4408e59c5e41d1cb21610f62acc27f42ecc1a41029a531e7ff70a8bf451283ae15a139c6c2eb06528c24dbbf34e47d55d71d19c49713dd46f6f1fd1d05ac9b7886b8c0459c9fd4a06910711feb961236e377920cae23078f61ee7e9500fe9f896bb1d2e7976badc23f0642f8b54b223c7681f15beaaced60722338bb42222d1f2d78331b1a67fb1abe5003f5a39ba90f2fe57eff6239802e7f5a12c140033003361121e617d7d9f2e9600e184227d904ee1901a61a3757b7f8e006180 := by decide
  have h01 : checkChunk [458, 711, 892, 2002, 3778, 4025] (0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 0 0x267007164e16421a31c0291217021d6fee2885546005108ab9121928ae37600461c21ca5f91f180010bf782ed658126d0a406110c811200f39ca004270ebe09069c074c1c48adb54503228b0c228b0255c88d54aa4180af00083bb2a3695a2d02931545bd2941c762a023310423c0cd0c5d0b472a448007710202aa2cec7131408b7ab0ef69c0e28675fa13f837c99dba806100972d910815988c540c844e4d408f43ab87d0016229ff0c9850620c68e471ab459860c329999209c3b98f973c00515fba643051075d8084803814a6b43202ec50868cc0a27a98804eae22bb9542211912a209004606ea887041420609408d6550880100061f0029b4106008194 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_14_0, by rw [hx1]; exact chunk_14_1⟩
  have h23 : checkChunk [458, 711, 892, 2002, 3778, 4025] (0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 1 0x265fd1bc4a78127f908714eba371f2007eecb81639a91f1f96cd0fdd98178e8035ffd41f5a6994f2c04f533b133eb84838f0180482d49f8daa50776ae37628706892f55097e259ff203a3bfdf87025f164af42634467aaf283958cabb5f97ae453ee736b99844717ac17beaad4fe6643dfc72f3457129ee7100b8d6dfb8dbd900a936f04cae4121e4d05cdb4fea30e3aba0e891807d91c154fccf8e7d844e6441a7dc698a6645c9fefc7479cc499e068f70573a4c0228199bbaf94633c3383b02000d7fae31baee1fac05794005fccdd6d7a9dbe200d29a4e19801aefdb52d945533c07320940e41540ad2ea886180965f8155a200040a61322a937b8e414180 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_14_2, by rw [hx2]; exact chunk_14_3⟩
  change checkChunk [458, 711, 892, 2002, 3778, 4025] (0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014 :: 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 0 0x267007164e16421a31c0291217021d6fee2885546005108ab9121928ae37600461c21ca5f91f180010bf782ed658126d0a406110c811200f39ca004270ebe09069c074c1c48adb54503228b0c228b0255c88d54aa4180af00083bb2a3695a2d02931545bd2941c762a023310423c0cd0c5d0b472a448007710202aa2cec7131408b7ab0ef69c0e28675fa13f837c99dba806100972d910815988c540c844e4d408f43ab87d0016229ff0c9850620c68e471ab459860c329999209c3b98f973c00515fba643051075d8084803814a6b43202ec50868cc0a27a98804eae22bb9542211912a209004606ea887041420609408d6550880100061f0029b4106008194 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_14_hit_0_q : evalListXor B_INNER 458 0x7fe9466000 = 0xc96c16e538 := by decide
private theorem chunk_14_hit_0_a : checkWit900 0xc96c16e538 true 79 [0, 1, 4, 52, 5, 7, 10, 68, 17, 78, 54, 56, 21, 27, 49] [8, 18, 20, 22, 27, 32, 39, 45, 51, 56, 58, 61, 63, 64, 69, 74, 76, 78, 79, 80, 81, 82, 84, 93, 95, 100, 102, 103, 110, 116, 117, 119, 121, 122, 123, 124, 126, 129, 131, 140, 142, 145, 148] = true := by decide
private theorem chunk_14_hit_0_b : checkWit900 (sig900Inv 0xc96c16e538) true 199 [0, 2, 5, 22, 45, 26, 34, 51, 27, 39, 74, 11, 36, 42] [1, 2, 6, 8, 13, 14, 18, 24, 32, 33, 43, 46, 48, 55, 58, 61, 65, 66, 68, 73, 76, 83, 87, 89, 93, 97, 101, 102, 108, 112, 115, 117, 121, 122, 127, 129, 132, 135, 141, 142, 146, 151, 153] = true := by decide
private theorem chunk_14_hit_1_q : evalListXor B_INNER 711 0x7fe9466000 = 0xd02cc36e34 := by decide
private theorem chunk_14_hit_1_a : checkWit900 0xd02cc36e34 true 99 [0, 1, 7, 31, 11, 12, 51, 15, 75, 41, 45, 23, 33, 46, 60] [7, 10, 11, 15, 22, 25, 33, 34, 35, 39, 42, 44, 46, 47, 48, 49, 50, 52, 58, 59, 66, 68, 69, 70, 74, 77, 81, 84, 85, 87, 89, 98, 105, 113, 124, 129, 130, 131, 135, 138, 139, 140, 142] = true := by decide
private theorem chunk_14_hit_1_b : checkWit900 (sig900Inv 0xd02cc36e34) true 138 [0, 6, 15, 24, 16, 17, 46, 38, 23, 80, 54, 19, 34, 68] [6, 11, 18, 25, 26, 27, 28, 30, 40, 42, 43, 47, 48, 55, 59, 60, 62, 63, 69, 71, 73, 76, 77, 79, 85, 88, 89, 90, 93, 96, 98, 99, 104, 105, 108, 116, 127, 131, 134, 141, 142, 143, 145] = true := by decide
private theorem chunk_14_hit_2_q : evalListXor B_INNER 892 0x7fe9466000 = 0x1c2d5663ec := by decide
private theorem chunk_14_hit_2_a : checkWit900 0x1c2d5663ec true 106 [0, 1, 2, 31, 54, 76, 3, 25, 21, 63, 37, 66, 65] [5, 21, 22, 23, 28, 32, 39, 51, 52, 56, 60, 61, 63, 66, 69, 73, 75, 81, 85, 86, 87, 88, 90, 91, 94, 96, 97, 99, 106, 107, 111, 112, 114, 115, 123, 126, 127, 130, 135, 137, 143, 147, 156] = true := by decide
private theorem chunk_14_hit_2_b : checkWit900 (sig900Inv 0x1c2d5663ec) true 57 [0, 1, 15, 58, 43, 17, 24, 53, 34, 33, 56, 20, 41, 61, 75] [2, 3, 7, 15, 17, 18, 20, 26, 27, 30, 40, 46, 49, 55, 59, 61, 62, 63, 66, 69, 73, 74, 76, 77, 81, 90, 92, 96, 104, 105, 108, 110, 111, 112, 113, 117, 127, 135, 138, 141, 146, 148, 154] = true := by decide
private theorem chunk_14_hit_3_q : evalListXor B_INNER 2002 0x7fe9466000 = 0xbe1dee4be := by decide
private theorem chunk_14_hit_3_a : checkWit900 0xbe1dee4be true 146 [0, 2, 3, 17, 68, 5, 31, 46, 58, 52, 30, 63, 65, 14, 32, 64] [9, 18, 20, 23, 26, 33, 38, 43, 44, 50, 53, 57, 58, 61, 62, 65, 69, 75, 77, 78, 79, 80, 81, 83, 85, 93, 94, 108, 109, 111, 118, 121, 125, 129, 130, 140, 143, 144, 148, 156, 159, 160, 162] = true := by decide
private theorem chunk_14_hit_3_b : checkWit900 (sig900Inv 0xbe1dee4be) true 136 [0, 1, 5, 23, 6, 7, 8, 16, 36, 82, 26, 29, 40] [1, 3, 6, 9, 13, 15, 18, 24, 35, 39, 45, 47, 50, 51, 52, 54, 57, 59, 60, 62, 64, 66, 68, 73, 77, 82, 87, 88, 93, 96, 98, 102, 104, 109, 111, 114, 118, 119, 120, 124, 126, 129, 133] = true := by decide
private theorem chunk_14_hit_4_q : evalListXor B_INNER 3778 0x7fe9466000 = 0x4b8fbbe437 := by decide
private theorem chunk_14_hit_4_a : checkWit900 0x4b8fbbe437 true 135 [0, 2, 8, 16, 60, 11, 12, 49, 54, 17, 42, 51, 63] [3, 18, 22, 23, 26, 33, 38, 50, 53, 57, 58, 59, 60, 61, 62, 65, 68, 69, 71, 73, 75, 78, 79, 81, 85, 90, 93, 101, 105, 108, 109, 118, 120, 121, 125, 130, 140, 144, 150, 156, 159, 160, 162] = true := by decide
private theorem chunk_14_hit_4_b : checkWit900 (sig900Inv 0x4b8fbbe437) true 151 [0, 1, 4, 8, 30, 6, 48, 23, 51, 67, 68, 26, 34] [8, 9, 10, 13, 14, 15, 18, 20, 24, 35, 47, 50, 51, 52, 53, 54, 60, 62, 63, 64, 66, 68, 73, 77, 79, 81, 82, 83, 88, 104, 105, 107, 109, 110, 111, 114, 116, 118, 119, 120, 126, 129, 132] = true := by decide
private theorem chunk_14_hit_5_q : evalListXor B_INNER 4025 0x7fe9466000 = 0xb1add769df := by decide
private theorem chunk_14_hit_5_a : checkWit900 0xb1add769df true 205 [0, 1, 4, 18, 10, 11, 25, 42, 47, 67, 54, 61, 65, 81, 51] [6, 17, 18, 21, 23, 26, 31, 33, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 63, 75, 79, 81, 83, 86, 100, 101, 104, 105, 106, 107, 110, 111, 120, 121, 124, 128, 132, 141, 147, 153, 156, 158, 170] = true := by decide
private theorem chunk_14_hit_5_b : checkWit900 (sig900Inv 0xb1add769df) true 237 [0, 2, 4, 43, 5, 21, 40, 33, 38, 77, 41, 11, 68, 9, 29, 66] [5, 8, 11, 13, 15, 28, 31, 36, 40, 46, 47, 48, 52, 53, 54, 55, 58, 64, 72, 74, 77, 78, 80, 83, 84, 94, 97, 106, 107, 108, 109, 110, 111, 120, 121, 122, 123, 129, 130, 133, 135, 136, 139] = true := by decide
private theorem chunk_14_kill (idx12 α : Nat) (useSig : Bool)
    (h12 : idx12 < 4096) (hα : α < 256)
    (hm0 : M0_q40_900 (evalSliceQ ((14 <<< 12) ||| idx12)) ≥ 39) :
    let q' := if useSig then sig900Inv (evalSliceQ ((14 <<< 12) ||| idx12)) else evalSliceQ ((14 <<< 12) ||| idx12)
    (∃ k, k < 85 ∧ PH60_from_q40_900 q' α (mu85 k) = 0) ∨ cntN40nz_q40_900 q' α ≥ 43 := by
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
  have hqeq : evalSliceQ ((14 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x7fe9466000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 14 = 14 from rfl, baseQ_eq_14]
  have hseq : evalSliceS ((14 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x267007164e16421a31c0291217021d6fee2885546005108ab9121928ae37600461c21ca5f91f180010bf782ed658126d0a406110c811200f39ca004270ebe09069c074c1c48adb54503228b0c228b0255c88d54aa4180af00083bb2a3695a2d02931545bd2941c762a023310423c0cd0c5d0b472a448007710202aa2cec7131408b7ab0ef69c0e28675fa13f837c99dba806100972d910815988c540c844e4d408f43ab87d0016229ff0c9850620c68e471ab459860c329999209c3b98f973c00515fba643051075d8084803814a6b43202ec50868cc0a27a98804eae22bb9542211912a209004606ea887041420609408d6550880100061f0029b4106008194 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 14 = 14 from rfl, baseS_eq_14]
  have hcc := checkChunk_spec [458, 711, 892, 2002, 3778, 4025] S_INNER 0 0x267007164e16421a31c0291217021d6fee2885546005108ab9121928ae37600461c21ca5f91f180010bf782ed658126d0a406110c811200f39ca004270ebe09069c074c1c48adb54503228b0c228b0255c88d54aa4180af00083bb2a3695a2d02931545bd2941c762a023310423c0cd0c5d0b472a448007710202aa2cec7131408b7ab0ef69c0e28675fa13f837c99dba806100972d910815988c540c844e4d408f43ab87d0016229ff0c9850620c68e471ab459860c329999209c3b98f973c00515fba643051075d8084803814a6b43202ec50868cc0a27a98804eae22bb9542211912a209004606ea887041420609408d6550880100061f0029b4106008194 chunk_14 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((14 <<< 12) ||| idx12)) (evalSliceS ((14 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([458, 711, 892, 2002, 3778, 4025] : List Nat) := by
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
    · rw [hqeq, chunk_14_hit_0_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_14_hit_0_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_14_hit_0_b α hα
    · rw [hqeq, chunk_14_hit_1_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_14_hit_1_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_14_hit_1_b α hα
    · rw [hqeq, chunk_14_hit_2_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_14_hit_2_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_14_hit_2_b α hα
    · rw [hqeq, chunk_14_hit_3_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_14_hit_3_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_14_hit_3_b α hα
    · rw [hqeq, chunk_14_hit_4_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_14_hit_4_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_14_hit_4_b α hα
    · rw [hqeq, chunk_14_hit_5_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_14_hit_5_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_14_hit_5_b α hα

private theorem baseQ_eq_15 : evalListXor B_OUTER.reverse 15 PART_900 = 0xf76406f000 := by decide
private theorem baseS_eq_15 : evalListXor S_OUTER.reverse 15 PART_SYN_900 = 0x52b018c6a177f2558b32410ba4a10afdffe7c23cfdab56bdd918b795d12428f406ab3829561681084e92349836e534b0818c4f7c92649bef39dcc6b39acc48c01d47976e7108956df68f39592a30438ae474fb4fafc86007e8c12e7fcc46a3402853f442c48fe62b5ed04e495f0bcb61abdf196edbbb05b2290c09c1d1eebab00abc5c8ae76a871feed8241f4159bc1d036fcd6d57445a96b24459eed42625c01e05fca9d27b669db2a00bb082ae621610eeeff47ba6486e38a1566c90fb7644255d3f40369eaa8a0238de05e06ad9111afef3e7fd553787921204aa038bd5d42266d119610a0a01eef545bf8620419008a9d46661140a41aaff8eaa8800c114 := by decide
private theorem chunk_15_0 : checkChunk [32, 2198, 2558, 3109, 3486, 3726] S_INNER_10 0 0x52b018c6a177f2558b32410ba4a10afdffe7c23cfdab56bdd918b795d12428f406ab3829561681084e92349836e534b0818c4f7c92649bef39dcc6b39acc48c01d47976e7108956df68f39592a30438ae474fb4fafc86007e8c12e7fcc46a3402853f442c48fe62b5ed04e495f0bcb61abdf196edbbb05b2290c09c1d1eebab00abc5c8ae76a871feed8241f4159bc1d036fcd6d57445a96b24459eed42625c01e05fca9d27b669db2a00bb082ae621610eeeff47ba6486e38a1566c90fb7644255d3f40369eaa8a0238de05e06ad9111afef3e7fd553787921204aa038bd5d42266d119610a0a01eef545bf8620419008a9d46661140a41aaff8eaa8800c114 = true := by decide
private theorem chunk_15_1 : checkChunk [32, 2198, 2558, 3109, 3486, 3726] S_INNER_10 1 0x3cbc4c9dcf94332a4cf59d3b92a99d99cdfd9506211d90a7eab42ac58990a0606f779d1af8788503680a8ab301a6c8ec0a75e448c22885e51132e67b02d7f1507b7028faa664955732a81e16c45090514cfc4d0227b58bf7f107bcab8eb552502a95bdc807183d50dc7795cb49b816d13a5fe307fd78071c483a50c3457cd6f05ae68406460291586a20a3ad2efda3d90000671b67e466491fb8d9ff12852ad40b91c2a7cf02147b2bdd900fb653adf5b359bf97d39bdc4929c014088efb7e40277f3948020635da5e87383a05352a964e3efeab230ff1d5501207e30b9fd45477661159208c1a21c782087b984120827555118a80801a413ba066ae8841e114 = true := by decide
private theorem chunk_15_2 : checkChunk [32, 2198, 2558, 3109, 3486, 3726] S_INNER_10 2 0x529fce6ca519a2302a757cf210d2e5926f23ff7ea4075928f6c7a160e704c6705296f093f5600dfa9e621f8df3839e95b33c3668d8a1246daa46b19b095180201c1516ff226017c686872a141068d65edc536c664fb7c0056bd719fe4f2a7b74528cd3728f9fbd4ad8c5c3f3c9c9a1f2b1c8822828e19b222927ae0ee4a4143408989880db129b29c48248943c862bfc1167547c22445602a4006449c42627500c8c0089091f2c20c29785a9401744f0a0f128093d88fb6e1a2e5e34343186340048131c9680141e20f0c192617f7e8f57aaab51b5941404da0201ee1c15411455448040610e0020d45710511a61a1925ffed4cce100004168d7869000410100 = true := by decide
private theorem chunk_15_3 : checkChunk [32, 2198, 2558, 3109, 3486, 3726] S_INNER_10 3 0x3c939a37cbfa634fedb2a0c226da72f65d39a84478b19f32c56b3c30bfb04ee43b4a55a05b0e09f1b8faa1a6c4c062c938c59d5c88ed3a6782a89153914a39b07a22a96bf50c17fc42a00d5bfe08058574dbda2bc7ca2bf572118b2a0dd98a64504a9af84c0866315a621871df7a7c42204878410e22998c4811f70c7036787458c2400c7a7a8d6e407acf26532234381208fe0a12e46add09fce4580285284419183e8714665ec65bea1e1674ea8b130346786a95b56f490b4f1c502a318e30026a1514a2188b4e7c4f27ad84208d08036aa61d6bced256180202a7140140940044400020881000fd205d950400c0802202112000941041f9886e9400002100 = true := by decide
theorem chunk_15 : checkChunk [32, 2198, 2558, 3109, 3486, 3726] S_INNER 0 0x52b018c6a177f2558b32410ba4a10afdffe7c23cfdab56bdd918b795d12428f406ab3829561681084e92349836e534b0818c4f7c92649bef39dcc6b39acc48c01d47976e7108956df68f39592a30438ae474fb4fafc86007e8c12e7fcc46a3402853f442c48fe62b5ed04e495f0bcb61abdf196edbbb05b2290c09c1d1eebab00abc5c8ae76a871feed8241f4159bc1d036fcd6d57445a96b24459eed42625c01e05fca9d27b669db2a00bb082ae621610eeeff47ba6486e38a1566c90fb7644255d3f40369eaa8a0238de05e06ad9111afef3e7fd553787921204aa038bd5d42266d119610a0a01eef545bf8620419008a9d46661140a41aaff8eaa8800c114 = true := by
  have hx0 : (0x52b018c6a177f2558b32410ba4a10afdffe7c23cfdab56bdd918b795d12428f406ab3829561681084e92349836e534b0818c4f7c92649bef39dcc6b39acc48c01d47976e7108956df68f39592a30438ae474fb4fafc86007e8c12e7fcc46a3402853f442c48fe62b5ed04e495f0bcb61abdf196edbbb05b2290c09c1d1eebab00abc5c8ae76a871feed8241f4159bc1d036fcd6d57445a96b24459eed42625c01e05fca9d27b669db2a00bb082ae621610eeeff47ba6486e38a1566c90fb7644255d3f40369eaa8a0238de05e06ad9111afef3e7fd553787921204aa038bd5d42266d119610a0a01eef545bf8620419008a9d46661140a41aaff8eaa8800c114 ^^^ 0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014) = 0x529fce6ca519a2302a757cf210d2e5926f23ff7ea4075928f6c7a160e704c6705296f093f5600dfa9e621f8df3839e95b33c3668d8a1246daa46b19b095180201c1516ff226017c686872a141068d65edc536c664fb7c0056bd719fe4f2a7b74528cd3728f9fbd4ad8c5c3f3c9c9a1f2b1c8822828e19b222927ae0ee4a4143408989880db129b29c48248943c862bfc1167547c22445602a4006449c42627500c8c0089091f2c20c29785a9401744f0a0f128093d88fb6e1a2e5e34343186340048131c9680141e20f0c192617f7e8f57aaab51b5941404da0201ee1c15411455448040610e0020d45710511a61a1925ffed4cce100004168d7869000410100 := by decide
  have hx1 : (0x52b018c6a177f2558b32410ba4a10afdffe7c23cfdab56bdd918b795d12428f406ab3829561681084e92349836e534b0818c4f7c92649bef39dcc6b39acc48c01d47976e7108956df68f39592a30438ae474fb4fafc86007e8c12e7fcc46a3402853f442c48fe62b5ed04e495f0bcb61abdf196edbbb05b2290c09c1d1eebab00abc5c8ae76a871feed8241f4159bc1d036fcd6d57445a96b24459eed42625c01e05fca9d27b669db2a00bb082ae621610eeeff47ba6486e38a1566c90fb7644255d3f40369eaa8a0238de05e06ad9111afef3e7fd553787921204aa038bd5d42266d119610a0a01eef545bf8620419008a9d46661140a41aaff8eaa8800c114 ^^^ 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000) = 0x3cbc4c9dcf94332a4cf59d3b92a99d99cdfd9506211d90a7eab42ac58990a0606f779d1af8788503680a8ab301a6c8ec0a75e448c22885e51132e67b02d7f1507b7028faa664955732a81e16c45090514cfc4d0227b58bf7f107bcab8eb552502a95bdc807183d50dc7795cb49b816d13a5fe307fd78071c483a50c3457cd6f05ae68406460291586a20a3ad2efda3d90000671b67e466491fb8d9ff12852ad40b91c2a7cf02147b2bdd900fb653adf5b359bf97d39bdc4929c014088efb7e40277f3948020635da5e87383a05352a964e3efeab230ff1d5501207e30b9fd45477661159208c1a21c782087b984120827555118a80801a413ba066ae8841e114 := by decide
  have hx2 : (0x529fce6ca519a2302a757cf210d2e5926f23ff7ea4075928f6c7a160e704c6705296f093f5600dfa9e621f8df3839e95b33c3668d8a1246daa46b19b095180201c1516ff226017c686872a141068d65edc536c664fb7c0056bd719fe4f2a7b74528cd3728f9fbd4ad8c5c3f3c9c9a1f2b1c8822828e19b222927ae0ee4a4143408989880db129b29c48248943c862bfc1167547c22445602a4006449c42627500c8c0089091f2c20c29785a9401744f0a0f128093d88fb6e1a2e5e34343186340048131c9680141e20f0c192617f7e8f57aaab51b5941404da0201ee1c15411455448040610e0020d45710511a61a1925ffed4cce100004168d7869000410100 ^^^ 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000) = 0x3c939a37cbfa634fedb2a0c226da72f65d39a84478b19f32c56b3c30bfb04ee43b4a55a05b0e09f1b8faa1a6c4c062c938c59d5c88ed3a6782a89153914a39b07a22a96bf50c17fc42a00d5bfe08058574dbda2bc7ca2bf572118b2a0dd98a64504a9af84c0866315a621871df7a7c42204878410e22998c4811f70c7036787458c2400c7a7a8d6e407acf26532234381208fe0a12e46add09fce4580285284419183e8714665ec65bea1e1674ea8b130346786a95b56f490b4f1c502a318e30026a1514a2188b4e7c4f27ad84208d08036aa61d6bced256180202a7140140940044400020881000fd205d950400c0802202112000941041f9886e9400002100 := by decide
  have h01 : checkChunk [32, 2198, 2558, 3109, 3486, 3726] (0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 0 0x52b018c6a177f2558b32410ba4a10afdffe7c23cfdab56bdd918b795d12428f406ab3829561681084e92349836e534b0818c4f7c92649bef39dcc6b39acc48c01d47976e7108956df68f39592a30438ae474fb4fafc86007e8c12e7fcc46a3402853f442c48fe62b5ed04e495f0bcb61abdf196edbbb05b2290c09c1d1eebab00abc5c8ae76a871feed8241f4159bc1d036fcd6d57445a96b24459eed42625c01e05fca9d27b669db2a00bb082ae621610eeeff47ba6486e38a1566c90fb7644255d3f40369eaa8a0238de05e06ad9111afef3e7fd553787921204aa038bd5d42266d119610a0a01eef545bf8620419008a9d46661140a41aaff8eaa8800c114 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_15_0, by rw [hx1]; exact chunk_15_1⟩
  have h23 : checkChunk [32, 2198, 2558, 3109, 3486, 3726] (0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 1 0x529fce6ca519a2302a757cf210d2e5926f23ff7ea4075928f6c7a160e704c6705296f093f5600dfa9e621f8df3839e95b33c3668d8a1246daa46b19b095180201c1516ff226017c686872a141068d65edc536c664fb7c0056bd719fe4f2a7b74528cd3728f9fbd4ad8c5c3f3c9c9a1f2b1c8822828e19b222927ae0ee4a4143408989880db129b29c48248943c862bfc1167547c22445602a4006449c42627500c8c0089091f2c20c29785a9401744f0a0f128093d88fb6e1a2e5e34343186340048131c9680141e20f0c192617f7e8f57aaab51b5941404da0201ee1c15411455448040610e0020d45710511a61a1925ffed4cce100004168d7869000410100 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_15_2, by rw [hx2]; exact chunk_15_3⟩
  change checkChunk [32, 2198, 2558, 3109, 3486, 3726] (0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014 :: 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 0 0x52b018c6a177f2558b32410ba4a10afdffe7c23cfdab56bdd918b795d12428f406ab3829561681084e92349836e534b0818c4f7c92649bef39dcc6b39acc48c01d47976e7108956df68f39592a30438ae474fb4fafc86007e8c12e7fcc46a3402853f442c48fe62b5ed04e495f0bcb61abdf196edbbb05b2290c09c1d1eebab00abc5c8ae76a871feed8241f4159bc1d036fcd6d57445a96b24459eed42625c01e05fca9d27b669db2a00bb082ae621610eeeff47ba6486e38a1566c90fb7644255d3f40369eaa8a0238de05e06ad9111afef3e7fd553787921204aa038bd5d42266d119610a0a01eef545bf8620419008a9d46661140a41aaff8eaa8800c114 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_15_hit_0_q : evalListXor B_INNER 32 0xf76406f000 = 0x730af77040 := by decide
private theorem chunk_15_hit_0_a : checkWit900 0x730af77040 true 176 [0, 4, 11, 51, 12, 24, 37, 38, 55, 29, 33, 61, 41, 53] [3, 8, 9, 12, 26, 32, 34, 35, 39, 50, 53, 56, 63, 67, 77, 78, 83, 89, 95, 101, 104, 114, 115, 119, 120, 121, 125, 128, 132, 136, 138, 139, 142, 146, 149, 152, 154, 158, 159, 161, 164, 165, 171] = true := by decide
private theorem chunk_15_hit_0_b : checkWit900 (sig900Inv 0x730af77040) true 105 [0, 2, 6, 19, 70, 80, 12, 57, 29, 25, 40, 63, 73, 59] [6, 10, 18, 21, 25, 26, 27, 28, 30, 41, 46, 49, 52, 53, 54, 56, 57, 58, 61, 64, 66, 75, 81, 82, 83, 87, 92, 94, 95, 96, 98, 99, 108, 116, 118, 119, 127, 128, 132, 133, 135, 136, 137] = true := by decide
private theorem chunk_15_hit_1_q : evalListXor B_INNER 2198 0xf76406f000 = 0xba6256f691 := by decide
private theorem chunk_15_hit_1_a : checkWit900 0xba6256f691 true 122 [0, 2, 5, 6, 14, 29, 31, 34, 56, 63, 28, 38, 8, 10, 42, 50] [9, 11, 13, 23, 29, 32, 35, 36, 39, 44, 50, 56, 63, 68, 71, 72, 76, 82, 86, 88, 92, 97, 98, 105, 108, 109, 112, 131, 133, 134, 135, 137, 141, 149, 150, 152, 153, 155, 157, 162, 163, 166, 168] = true := by decide
private theorem chunk_15_hit_1_b : checkWit900 (sig900Inv 0xba6256f691) true 194 [0, 1, 3, 28, 4, 14, 5, 82, 68, 78, 21, 77, 37, 40] [1, 3, 8, 16, 18, 20, 25, 29, 31, 34, 37, 39, 44, 46, 48, 50, 51, 52, 54, 57, 59, 61, 63, 66, 69, 72, 79, 86, 89, 95, 97, 99, 100, 101, 104, 108, 110, 116, 120, 125, 127, 128, 133] = true := by decide
private theorem chunk_15_hit_2_q : evalListXor B_INNER 2558 0xf76406f000 = 0x1fa28b77f9 := by decide
private theorem chunk_15_hit_2_a : checkWit900 0x1fa28b77f9 true 167 [0, 1, 3, 35, 52, 5, 79, 22, 65, 59, 48, 44, 50] [5, 15, 17, 24, 25, 27, 29, 31, 32, 39, 48, 49, 50, 53, 57, 68, 70, 77, 79, 83, 87, 88, 90, 91, 94, 96, 98, 100, 102, 103, 104, 108, 110, 112, 114, 118, 126, 130, 134, 137, 139, 145, 148] = true := by decide
private theorem chunk_15_hit_2_b : checkWit900 (sig900Inv 0x1fa28b77f9) true 18 [0, 11, 12, 33, 41, 60, 24, 75, 19, 29, 20, 26, 45, 64] [1, 3, 5, 10, 13, 19, 20, 34, 41, 42, 43, 45, 46, 49, 53, 55, 59, 60, 66, 68, 70, 74, 80, 83, 89, 90, 92, 97, 99, 106, 112, 114, 116, 120, 122, 123, 124, 128, 132, 134, 138, 143, 145] = true := by decide
private theorem chunk_15_hit_3_q : evalListXor B_INNER 3109 0xf76406f000 = 0xe8a98ffa43 := by decide
private theorem chunk_15_hit_3_a : checkWit900 0xe8a98ffa43 true 84 [0, 1, 2, 47, 81, 11, 12, 68, 80, 51, 13, 21, 28, 30, 36, 43, 66] [7, 12, 13, 14, 23, 25, 32, 36, 37, 38, 42, 44, 46, 47, 48, 49, 50, 52, 64, 73, 74, 75, 79, 83, 84, 90, 91, 93, 95, 98, 104, 112, 114, 115, 116, 117, 124, 128, 129, 131, 132, 134, 135] = true := by decide
private theorem chunk_15_hit_3_b : checkWit900 (sig900Inv 0xe8a98ffa43) true 116 [0, 1, 6, 21, 78, 14, 64, 43, 33, 15, 18, 35, 41] [8, 9, 11, 13, 14, 15, 18, 21, 24, 32, 33, 34, 46, 55, 61, 70, 72, 74, 75, 78, 84, 86, 90, 92, 94, 107, 109, 110, 111, 114, 116, 120, 126, 128, 130, 134, 136, 138, 140, 144, 156, 157, 158] = true := by decide
private theorem chunk_15_hit_4_q : evalListXor B_INNER 3486 0xf76406f000 = 0x24a81af79b := by decide
private theorem chunk_15_hit_4_a : checkWit900 0x24a81af79b true 93 [0, 1, 3, 18, 4, 6, 57, 31, 74, 48, 50, 79, 47, 14, 40] [5, 8, 9, 11, 28, 33, 34, 35, 36, 37, 38, 51, 52, 57, 62, 64, 70, 77, 83, 86, 92, 96, 97, 99, 108, 109, 110, 113, 116, 117, 123, 126, 127, 128, 132, 134, 135, 138, 141, 145, 148, 149, 151] = true := by decide
private theorem chunk_15_hit_4_b : checkWit900 (sig900Inv 0x24a81af79b) true 199 [0, 2, 3, 25, 13, 9, 37, 20, 24, 74, 14, 65, 39, 79] [2, 3, 6, 8, 9, 13, 17, 18, 25, 28, 29, 32, 33, 35, 47, 55, 56, 57, 60, 66, 72, 79, 81, 86, 89, 90, 94, 106, 109, 114, 117, 121, 126, 128, 135, 136, 139, 140, 143, 147, 148, 152, 159] = true := by decide
private theorem chunk_15_hit_5_q : evalListXor B_INNER 3726 0xf76406f000 = 0x78ef9ef717 := by decide
private theorem chunk_15_hit_5_a : checkWit900 0x78ef9ef717 true 167 [0, 1, 3, 4, 5, 24, 74, 43, 47, 31, 11, 25, 34, 51] [8, 11, 13, 22, 28, 33, 35, 36, 38, 42, 45, 51, 52, 57, 62, 68, 70, 72, 77, 83, 86, 89, 92, 97, 99, 100, 101, 102, 104, 113, 116, 117, 123, 126, 127, 130, 132, 134, 135, 136, 141, 149, 151] = true := by decide
private theorem chunk_15_hit_5_b : checkWit900 (sig900Inv 0x78ef9ef717) true 141 [0, 2, 4, 43, 5, 8, 72, 17, 68, 37, 44, 14, 46, 55] [1, 2, 9, 17, 18, 20, 25, 28, 31, 32, 33, 35, 37, 43, 47, 49, 58, 60, 66, 69, 72, 79, 86, 88, 94, 109, 113, 114, 117, 118, 121, 122, 126, 128, 132, 135, 136, 139, 140, 143, 147, 162, 169] = true := by decide
private theorem chunk_15_kill (idx12 α : Nat) (useSig : Bool)
    (h12 : idx12 < 4096) (hα : α < 256)
    (hm0 : M0_q40_900 (evalSliceQ ((15 <<< 12) ||| idx12)) ≥ 39) :
    let q' := if useSig then sig900Inv (evalSliceQ ((15 <<< 12) ||| idx12)) else evalSliceQ ((15 <<< 12) ||| idx12)
    (∃ k, k < 85 ∧ PH60_from_q40_900 q' α (mu85 k) = 0) ∨ cntN40nz_q40_900 q' α ≥ 43 := by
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
  have hqeq : evalSliceQ ((15 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xf76406f000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 15 = 15 from rfl, baseQ_eq_15]
  have hseq : evalSliceS ((15 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x52b018c6a177f2558b32410ba4a10afdffe7c23cfdab56bdd918b795d12428f406ab3829561681084e92349836e534b0818c4f7c92649bef39dcc6b39acc48c01d47976e7108956df68f39592a30438ae474fb4fafc86007e8c12e7fcc46a3402853f442c48fe62b5ed04e495f0bcb61abdf196edbbb05b2290c09c1d1eebab00abc5c8ae76a871feed8241f4159bc1d036fcd6d57445a96b24459eed42625c01e05fca9d27b669db2a00bb082ae621610eeeff47ba6486e38a1566c90fb7644255d3f40369eaa8a0238de05e06ad9111afef3e7fd553787921204aa038bd5d42266d119610a0a01eef545bf8620419008a9d46661140a41aaff8eaa8800c114 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 15 = 15 from rfl, baseS_eq_15]
  have hcc := checkChunk_spec [32, 2198, 2558, 3109, 3486, 3726] S_INNER 0 0x52b018c6a177f2558b32410ba4a10afdffe7c23cfdab56bdd918b795d12428f406ab3829561681084e92349836e534b0818c4f7c92649bef39dcc6b39acc48c01d47976e7108956df68f39592a30438ae474fb4fafc86007e8c12e7fcc46a3402853f442c48fe62b5ed04e495f0bcb61abdf196edbbb05b2290c09c1d1eebab00abc5c8ae76a871feed8241f4159bc1d036fcd6d57445a96b24459eed42625c01e05fca9d27b669db2a00bb082ae621610eeeff47ba6486e38a1566c90fb7644255d3f40369eaa8a0238de05e06ad9111afef3e7fd553787921204aa038bd5d42266d119610a0a01eef545bf8620419008a9d46661140a41aaff8eaa8800c114 chunk_15 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((15 <<< 12) ||| idx12)) (evalSliceS ((15 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([32, 2198, 2558, 3109, 3486, 3726] : List Nat) := by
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
    · rw [hqeq, chunk_15_hit_0_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_15_hit_0_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_15_hit_0_b α hα
    · rw [hqeq, chunk_15_hit_1_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_15_hit_1_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_15_hit_1_b α hα
    · rw [hqeq, chunk_15_hit_2_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_15_hit_2_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_15_hit_2_b α hα
    · rw [hqeq, chunk_15_hit_3_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_15_hit_3_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_15_hit_3_b α hα
    · rw [hqeq, chunk_15_hit_4_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_15_hit_4_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_15_hit_4_b α hα
    · rw [hqeq, chunk_15_hit_5_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_15_hit_5_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_15_hit_5_b α hα

/-- UNCONDITIONAL KILL OF ALL `16,384` LEAVES IN `0x900` CANONICAL SLICE #5 QUARTER 3
    (Triple `(1, 2, 4)`, dim `16`, half `0`, `idx ∈ [49152, 65536)`):
    For EVERY `idx ∈ [49152, 65536)`, EVERY `useSig : Bool`, EVERY `α < 256`,
    if `M0_q40_900 (evalSliceQ idx) ≥ 39`, then EITHER `PH60_from_q40_900 q' α` has a zero on `μ_85`
    OR `cntN40nz_q40_900 q' α ≥ 43` (contradicting File #34's `cntN40nz ≤ 42`)! -/
theorem x21_orbit_0x900_slice5_q3_unconditional_kill (idx α : Nat) (useSig : Bool)
    (hlo : 49152 ≤ idx) (hhi : idx < 65536) (hα : α < 256)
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
  have hhi_lo : 12 ≤ idx >>> 12 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 12)]; omega
  have hhi_lt : idx >>> 12 < 16 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 12)]; omega
  have hlo_lt : idx &&& 0xfff < 4096 := by
    rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, and_pow2_sub_one]; exact Nat.mod_lt _ (by decide)
  dsimp only
  rw [hdecomp] at hm0 ⊢
  generalize hhi_eq : idx >>> 12 = hi at hhi_lo hhi_lt hm0 ⊢
  have hcases : hi = 12 ∨ hi = 13 ∨ hi = 14 ∨ hi = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact chunk_12_kill (idx &&& 0xfff) α useSig hlo_lt hα hm0
  · exact chunk_13_kill (idx &&& 0xfff) α useSig hlo_lt hα hm0
  · exact chunk_14_kill (idx &&& 0xfff) α useSig hlo_lt hα hm0
  · exact chunk_15_kill (idx &&& 0xfff) α useSig hlo_lt hα hm0

end APN8X21Orbit0x900Slice5Q3Kill

#print axioms APN8X21Orbit0x900Slice5Q3Kill.x21_orbit_0x900_slice5_q3_unconditional_kill
