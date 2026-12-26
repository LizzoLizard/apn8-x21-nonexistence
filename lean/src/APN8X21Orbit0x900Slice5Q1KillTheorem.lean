/-!
# 8-Bit Big APN (Boss #2): Unconditional Kill of `0x900` Canonical Slice #5
Triple `(1, 2, 4)`, dim `16`, half `0` (`4 × 4,096 = 16,384` leaves).

Standalone pure-`Init` Lean 4.15.0:
  ZERO Mathlib, ZERO imports, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
  ZERO `set_option`, ZERO custom axioms.
-/

namespace APN8X21Orbit0x900Slice5Q1Kill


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

private theorem baseQ_eq_4 : evalListXor B_OUTER.reverse 4 PART_900 = 0xc523a4c000 := by decide
private theorem baseS_eq_4 : evalListXor S_OUTER.reverse 4 PART_SYN_900 = 0x302e0695f495a053ab78751402131d201156579285af20a061c9fb91e9918c300975b80ee3079d1fdca56e19b1ba92f52b505204ca248b9a80ef26dee69193901ed0751184844a6e7ac05adee9cd62f403f4e203868969daf0ec231d6cd7f5102fe6c4da51616f24f840f6d03892bee067cfb0564b2a65ce59066f02d3521e644880d608561688692f276590867728252929eebe240458b72bdc9ecc4fb30d145411c521df1b648adc8096b10498e53464e75e2cc5b36ef621e17a7258922004006a3f6722ffbfd64cbf8f024617a84b7ec8cc4e80917ff68a10066b62d78d805533443f209a1e207fa8c2aa806180965db245a020041e60d22ab5af9e416080 := by decide
private theorem chunk_4_0 : checkChunk [596, 1316, 2959, 3732] S_INNER_10 0 0x302e0695f495a053ab78751402131d201156579285af20a061c9fb91e9918c300975b80ee3079d1fdca56e19b1ba92f52b505204ca248b9a80ef26dee69193901ed0751184844a6e7ac05adee9cd62f403f4e203868969daf0ec231d6cd7f5102fe6c4da51616f24f840f6d03892bee067cfb0564b2a65ce59066f02d3521e644880d608561688692f276590867728252929eebe240458b72bdc9ecc4fb30d145411c521df1b648adc8096b10498e53464e75e2cc5b36ef621e17a7258922004006a3f6722ffbfd64cbf8f024617a84b7ec8cc4e80917ff68a10066b62d78d805533443f209a1e207fa8c2aa806180965db245a020041e60d22ab5af9e416080 = true := by decide
private theorem chunk_4_1 : checkChunk [596, 1316, 2959, 3732] S_INNER_10 1 0x5e2252ce9a76612c6cbfa924341b8a44234c00a85919e6ba526566c1b12504a460a91d3d4d699914fa3dd03286f96ea9a0a9f9309a689590a80106167e8a2a0078e7ca8553e84a54bee77d9107adb12fab7c544e0ef4822ae92ab1c92e2404002d208d5092f6b45f7ae72d522e216350f64f4a3f6de967603830360047c0722418da0e84f77e9e2eabdfe222e9d337e12a4644c814a4646886201edd891002004185fb2fc262166c45fd0d0e30652ad7c7500e4f6d8efad130803816469228000248396f166720861000693da3485bcc2a08c1025ecbb9a4481005226ac38c000033847f611c0e0056df8f6e9e00e184204e804cc1900e6043755dab9e004080 = true := by decide
private theorem chunk_4_2 : checkChunk [596, 1316, 2959, 3732] S_INNER_10 2 0x3001d03ff0fbf0360a3f48edb660f24f81926ad0dc032f354e16ed64dfb162b45d4870b4407111ed0c55450c74dc38d019e02b1080e13418137551f6750c5b701f82f480d7ecc8c50ac84993d395f7203bd3752a66f6c9d873fa149cefbb2d245539e3ea1a7134457e557b6aae50d4737dd82b10b870fb5e592dc8cde618b0e04aa412026a6e945f057d091bfba8bfc43b2177af510454233d98a36b5fb30f8446983901047f2e37acb718a8c621c3d2d4f899d1839dddf6036e722afc58d074257f133b82e101426e779095c7020fd5339c94f8c8505c75c200032f7d49194022111566209e1401450a97441c2060940ae5450aa01014601002bd951600a094 = true := by decide
private theorem chunk_4_3 : checkChunk [596, 1316, 2959, 3732] S_INNER_10 3 0x5e0d84649e183149cdf894dd8068652bb3883dea00b5e92f7dba70348705ea203494d587ee1f15e62acdfb27439fc48c92198024d0ad2a123b9b713eed17e2e079b54b140080c8ffceef6edc3df524fb935bc367ee8b22286a3c8648ad48dc3457ffaa60d9e6ef3efcf2a0e8b8e309c3ec58d1799eb3f9f0381b91cf728adca01afeca8ecb06821881858ea9940ca000384eddd961a468fc9064237a99100090530c070f19065cd135ca8317f2dc0c31774fc9b22ba049d1120f304ee258d870275d1533b6799e1232c876aa225dfc52675c99b4160a9a2700000066755d18c07711d526611804216c7dda8002410186771980e641840460815d559116418094 = true := by decide
theorem chunk_4 : checkChunk [596, 1316, 2959, 3732] S_INNER 0 0x302e0695f495a053ab78751402131d201156579285af20a061c9fb91e9918c300975b80ee3079d1fdca56e19b1ba92f52b505204ca248b9a80ef26dee69193901ed0751184844a6e7ac05adee9cd62f403f4e203868969daf0ec231d6cd7f5102fe6c4da51616f24f840f6d03892bee067cfb0564b2a65ce59066f02d3521e644880d608561688692f276590867728252929eebe240458b72bdc9ecc4fb30d145411c521df1b648adc8096b10498e53464e75e2cc5b36ef621e17a7258922004006a3f6722ffbfd64cbf8f024617a84b7ec8cc4e80917ff68a10066b62d78d805533443f209a1e207fa8c2aa806180965db245a020041e60d22ab5af9e416080 = true := by
  have hx0 : (0x302e0695f495a053ab78751402131d201156579285af20a061c9fb91e9918c300975b80ee3079d1fdca56e19b1ba92f52b505204ca248b9a80ef26dee69193901ed0751184844a6e7ac05adee9cd62f403f4e203868969daf0ec231d6cd7f5102fe6c4da51616f24f840f6d03892bee067cfb0564b2a65ce59066f02d3521e644880d608561688692f276590867728252929eebe240458b72bdc9ecc4fb30d145411c521df1b648adc8096b10498e53464e75e2cc5b36ef621e17a7258922004006a3f6722ffbfd64cbf8f024617a84b7ec8cc4e80917ff68a10066b62d78d805533443f209a1e207fa8c2aa806180965db245a020041e60d22ab5af9e416080 ^^^ 0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014) = 0x3001d03ff0fbf0360a3f48edb660f24f81926ad0dc032f354e16ed64dfb162b45d4870b4407111ed0c55450c74dc38d019e02b1080e13418137551f6750c5b701f82f480d7ecc8c50ac84993d395f7203bd3752a66f6c9d873fa149cefbb2d245539e3ea1a7134457e557b6aae50d4737dd82b10b870fb5e592dc8cde618b0e04aa412026a6e945f057d091bfba8bfc43b2177af510454233d98a36b5fb30f8446983901047f2e37acb718a8c621c3d2d4f899d1839dddf6036e722afc58d074257f133b82e101426e779095c7020fd5339c94f8c8505c75c200032f7d49194022111566209e1401450a97441c2060940ae5450aa01014601002bd951600a094 := by decide
  have hx1 : (0x302e0695f495a053ab78751402131d201156579285af20a061c9fb91e9918c300975b80ee3079d1fdca56e19b1ba92f52b505204ca248b9a80ef26dee69193901ed0751184844a6e7ac05adee9cd62f403f4e203868969daf0ec231d6cd7f5102fe6c4da51616f24f840f6d03892bee067cfb0564b2a65ce59066f02d3521e644880d608561688692f276590867728252929eebe240458b72bdc9ecc4fb30d145411c521df1b648adc8096b10498e53464e75e2cc5b36ef621e17a7258922004006a3f6722ffbfd64cbf8f024617a84b7ec8cc4e80917ff68a10066b62d78d805533443f209a1e207fa8c2aa806180965db245a020041e60d22ab5af9e416080 ^^^ 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000) = 0x5e2252ce9a76612c6cbfa924341b8a44234c00a85919e6ba526566c1b12504a460a91d3d4d699914fa3dd03286f96ea9a0a9f9309a689590a80106167e8a2a0078e7ca8553e84a54bee77d9107adb12fab7c544e0ef4822ae92ab1c92e2404002d208d5092f6b45f7ae72d522e216350f64f4a3f6de967603830360047c0722418da0e84f77e9e2eabdfe222e9d337e12a4644c814a4646886201edd891002004185fb2fc262166c45fd0d0e30652ad7c7500e4f6d8efad130803816469228000248396f166720861000693da3485bcc2a08c1025ecbb9a4481005226ac38c000033847f611c0e0056df8f6e9e00e184204e804cc1900e6043755dab9e004080 := by decide
  have hx2 : (0x3001d03ff0fbf0360a3f48edb660f24f81926ad0dc032f354e16ed64dfb162b45d4870b4407111ed0c55450c74dc38d019e02b1080e13418137551f6750c5b701f82f480d7ecc8c50ac84993d395f7203bd3752a66f6c9d873fa149cefbb2d245539e3ea1a7134457e557b6aae50d4737dd82b10b870fb5e592dc8cde618b0e04aa412026a6e945f057d091bfba8bfc43b2177af510454233d98a36b5fb30f8446983901047f2e37acb718a8c621c3d2d4f899d1839dddf6036e722afc58d074257f133b82e101426e779095c7020fd5339c94f8c8505c75c200032f7d49194022111566209e1401450a97441c2060940ae5450aa01014601002bd951600a094 ^^^ 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000) = 0x5e0d84649e183149cdf894dd8068652bb3883dea00b5e92f7dba70348705ea203494d587ee1f15e62acdfb27439fc48c92198024d0ad2a123b9b713eed17e2e079b54b140080c8ffceef6edc3df524fb935bc367ee8b22286a3c8648ad48dc3457ffaa60d9e6ef3efcf2a0e8b8e309c3ec58d1799eb3f9f0381b91cf728adca01afeca8ecb06821881858ea9940ca000384eddd961a468fc9064237a99100090530c070f19065cd135ca8317f2dc0c31774fc9b22ba049d1120f304ee258d870275d1533b6799e1232c876aa225dfc52675c99b4160a9a2700000066755d18c07711d526611804216c7dda8002410186771980e641840460815d559116418094 := by decide
  have h01 : checkChunk [596, 1316, 2959, 3732] (0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 0 0x302e0695f495a053ab78751402131d201156579285af20a061c9fb91e9918c300975b80ee3079d1fdca56e19b1ba92f52b505204ca248b9a80ef26dee69193901ed0751184844a6e7ac05adee9cd62f403f4e203868969daf0ec231d6cd7f5102fe6c4da51616f24f840f6d03892bee067cfb0564b2a65ce59066f02d3521e644880d608561688692f276590867728252929eebe240458b72bdc9ecc4fb30d145411c521df1b648adc8096b10498e53464e75e2cc5b36ef621e17a7258922004006a3f6722ffbfd64cbf8f024617a84b7ec8cc4e80917ff68a10066b62d78d805533443f209a1e207fa8c2aa806180965db245a020041e60d22ab5af9e416080 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_4_0, by rw [hx1]; exact chunk_4_1⟩
  have h23 : checkChunk [596, 1316, 2959, 3732] (0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 1 0x3001d03ff0fbf0360a3f48edb660f24f81926ad0dc032f354e16ed64dfb162b45d4870b4407111ed0c55450c74dc38d019e02b1080e13418137551f6750c5b701f82f480d7ecc8c50ac84993d395f7203bd3752a66f6c9d873fa149cefbb2d245539e3ea1a7134457e557b6aae50d4737dd82b10b870fb5e592dc8cde618b0e04aa412026a6e945f057d091bfba8bfc43b2177af510454233d98a36b5fb30f8446983901047f2e37acb718a8c621c3d2d4f899d1839dddf6036e722afc58d074257f133b82e101426e779095c7020fd5339c94f8c8505c75c200032f7d49194022111566209e1401450a97441c2060940ae5450aa01014601002bd951600a094 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_4_2, by rw [hx2]; exact chunk_4_3⟩
  change checkChunk [596, 1316, 2959, 3732] (0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014 :: 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 0 0x302e0695f495a053ab78751402131d201156579285af20a061c9fb91e9918c300975b80ee3079d1fdca56e19b1ba92f52b505204ca248b9a80ef26dee69193901ed0751184844a6e7ac05adee9cd62f403f4e203868969daf0ec231d6cd7f5102fe6c4da51616f24f840f6d03892bee067cfb0564b2a65ce59066f02d3521e644880d608561688692f276590867728252929eebe240458b72bdc9ecc4fb30d145411c521df1b648adc8096b10498e53464e75e2cc5b36ef621e17a7258922004006a3f6722ffbfd64cbf8f024617a84b7ec8cc4e80917ff68a10066b62d78d805533443f209a1e207fa8c2aa806180965db245a020041e60d22ab5af9e416080 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_4_hit_0_q : evalListXor B_INNER 596 0xc523a4c000 = 0xa1019142a4 := by decide
private theorem chunk_4_hit_0_a : checkWit900 0xa1019142a4 false 0 [0, 1, 2, 31, 47, 50] [] = true := by decide
private theorem chunk_4_hit_0_b : checkWit900 (sig900Inv 0xa1019142a4) false 0 [0, 1, 6, 29, 7, 18, 40, 64, 43, 33, 55] [] = true := by decide
private theorem chunk_4_hit_1_q : evalListXor B_INNER 1316 0xc523a4c000 = 0xc64c84c24a := by decide
private theorem chunk_4_hit_1_a : checkWit900 0xc64c84c24a true 73 [0, 1, 2, 10, 4, 6, 8, 26, 7, 43, 39, 29, 17, 31, 55] [6, 16, 33, 37, 41, 43, 45, 46, 48, 51, 53, 55, 56, 61, 63, 64, 65, 66, 69, 90, 91, 92, 93, 94, 95, 99, 100, 102, 110, 113, 115, 116, 121, 123, 124, 130, 131, 132, 133, 134, 135, 138, 139] = true := by decide
private theorem chunk_4_hit_1_b : checkWit900 (sig900Inv 0xc64c84c24a) true 209 [0, 1, 2, 10, 3, 4, 56, 29, 22, 46, 70, 37, 5, 13, 25] [1, 2, 4, 9, 10, 17, 24, 25, 32, 35, 36, 41, 42, 45, 47, 51, 58, 61, 62, 64, 68, 71, 72, 73, 76, 80, 83, 87, 88, 91, 94, 99, 101, 102, 108, 111, 112, 115, 117, 124, 126, 129, 130] = true := by decide
private theorem chunk_4_hit_2_q : evalListXor B_INNER 2959 0xc523a4c000 = 0xc653544f1d := by decide
private theorem chunk_4_hit_2_a : checkWit900 0xc653544f1d false 0 [0, 3, 7, 27, 10, 44, 61, 78] [] = true := by decide
private theorem chunk_4_hit_2_b : checkWit900 (sig900Inv 0xc653544f1d) false 0 [0, 5, 9, 59, 63, 73] [] = true := by decide
private theorem chunk_4_hit_3_q : evalListXor B_INNER 3732 0xc523a4c000 = 0x77ba94297 := by decide
private theorem chunk_4_hit_3_a : checkWit900 0x77ba94297 true 18 [0, 1, 2, 72, 3, 12, 78, 16, 37, 84, 58, 31, 63, 19, 46] [8, 9, 10, 11, 12, 18, 20, 21, 22, 23, 26, 28, 31, 43, 46, 52, 55, 56, 58, 61, 62, 74, 88, 89, 90, 91, 94, 95, 101, 102, 104, 118, 120, 123, 125, 144, 145, 148, 149, 150, 151, 155, 160] = true := by decide
private theorem chunk_4_hit_3_b : checkWit900 (sig900Inv 0x77ba94297) true 141 [0, 1, 5, 23, 6, 24, 22, 55, 64, 18, 37, 79, 44, 8, 39] [1, 2, 6, 7, 12, 17, 20, 23, 27, 32, 35, 37, 40, 43, 51, 54, 57, 61, 62, 66, 68, 69, 71, 87, 88, 93, 96, 98, 101, 102, 104, 113, 114, 117, 121, 122, 127, 128, 131, 133, 136, 139, 146] = true := by decide
private theorem chunk_4_kill (idx12 α : Nat) (useSig : Bool)
    (h12 : idx12 < 4096) (hα : α < 256)
    (hm0 : M0_q40_900 (evalSliceQ ((4 <<< 12) ||| idx12)) ≥ 39) :
    let q' := if useSig then sig900Inv (evalSliceQ ((4 <<< 12) ||| idx12)) else evalSliceQ ((4 <<< 12) ||| idx12)
    (∃ k, k < 85 ∧ PH60_from_q40_900 q' α (mu85 k) = 0) ∨ cntN40nz_q40_900 q' α ≥ 43 := by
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
  have hqeq : evalSliceQ ((4 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xc523a4c000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 4 = 4 from rfl, baseQ_eq_4]
  have hseq : evalSliceS ((4 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x302e0695f495a053ab78751402131d201156579285af20a061c9fb91e9918c300975b80ee3079d1fdca56e19b1ba92f52b505204ca248b9a80ef26dee69193901ed0751184844a6e7ac05adee9cd62f403f4e203868969daf0ec231d6cd7f5102fe6c4da51616f24f840f6d03892bee067cfb0564b2a65ce59066f02d3521e644880d608561688692f276590867728252929eebe240458b72bdc9ecc4fb30d145411c521df1b648adc8096b10498e53464e75e2cc5b36ef621e17a7258922004006a3f6722ffbfd64cbf8f024617a84b7ec8cc4e80917ff68a10066b62d78d805533443f209a1e207fa8c2aa806180965db245a020041e60d22ab5af9e416080 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 4 = 4 from rfl, baseS_eq_4]
  have hcc := checkChunk_spec [596, 1316, 2959, 3732] S_INNER 0 0x302e0695f495a053ab78751402131d201156579285af20a061c9fb91e9918c300975b80ee3079d1fdca56e19b1ba92f52b505204ca248b9a80ef26dee69193901ed0751184844a6e7ac05adee9cd62f403f4e203868969daf0ec231d6cd7f5102fe6c4da51616f24f840f6d03892bee067cfb0564b2a65ce59066f02d3521e644880d608561688692f276590867728252929eebe240458b72bdc9ecc4fb30d145411c521df1b648adc8096b10498e53464e75e2cc5b36ef621e17a7258922004006a3f6722ffbfd64cbf8f024617a84b7ec8cc4e80917ff68a10066b62d78d805533443f209a1e207fa8c2aa806180965db245a020041e60d22ab5af9e416080 chunk_4 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((4 <<< 12) ||| idx12)) (evalSliceS ((4 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([596, 1316, 2959, 3732] : List Nat) := by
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
    rcases hmem with rfl | rfl | rfl | rfl
    · rw [hqeq, chunk_4_hit_0_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_0_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_0_b α hα
    · rw [hqeq, chunk_4_hit_1_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_1_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_1_b α hα
    · rw [hqeq, chunk_4_hit_2_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_2_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_2_b α hα
    · rw [hqeq, chunk_4_hit_3_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_3_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_3_b α hα

private theorem baseQ_eq_5 : evalListXor B_OUTER.reverse 5 PART_900 = 0x4daee45000 := by decide
private theorem baseS_eq_5 : evalListXor S_OUTER.reverse 5 PART_SYN_900 = 0x44ee19451bf4101c118a1d0db1b00ab2009910fa1801669701c3552c9682c4c06e1c9c824c0e0417828822af5107b428a09c7c689051307a80f9e02f0cb63bc06a5796be31060457dc7d4b3701d5915bbb08cc068d59032d18aeb6489604f4802e8464c3477a95798c928b8925a5795109c01d4a34d9600b602a4c61cc7bb7c04a8b218c47e0015ea6a0e0b044520de3824033da019912a0c010026253d1cc0042e0033070601435f1d05484801641ac33130581381914018060b025509025802022fb8157640529968f190427371a194418faa115084256b18a062b8377e1005544040c61001041fff500111261a1925dcdc4cec100144088d7a04410412000 := by decide
private theorem chunk_5_0 : checkChunk [464, 2624] S_INNER_10 0 0x44ee19451bf4101c118a1d0db1b00ab2009910fa1801669701c3552c9682c4c06e1c9c824c0e0417828822af5107b428a09c7c689051307a80f9e02f0cb63bc06a5796be31060457dc7d4b3701d5915bbb08cc068d59032d18aeb6489604f4802e8464c3477a95798c928b8925a5795109c01d4a34d9600b602a4c61cc7bb7c04a8b218c47e0015ea6a0e0b044520de3824033da019912a0c010026253d1cc0042e0033070601435f1d05484801641ac33130581381914018060b025509025802022fb8157640529968f190427371a194418faa115084256b18a062b8377e1005544040c61001041fff500111261a1925dcdc4cec100144088d7a04410412000 = true := by decide
private theorem chunk_5_1 : checkChunk [464, 2624] S_INNER_10 1 0x2ae24d1e7517d163d64dc13d87b89dd6328347c0c4b7a08d326fc87cce364c5407c039b1e260001ca4109c84664448742b65d75cc01d2e70a817c0e794ad82500c60292ae66a046d185a6c78efb5428013807a4b0524e8dd0168249cd4f705902c422d4984ed4e020e35500b3316a4e19840e723121a62a5011c156358e9db801ad1f900e6881719225867022bf61227812f99ac31392e7f6dec82739572c31457743d3e6d1966d368adcf3bb4eb8e4f90a455e2902480269101f2414e902d842200fd8963fc9a79ca30ff3bc268e99e10d8f7edcb528404738a05628b63e0800044c44c20860061d6824dd50c00c08020310122209404401988484010000000 = true := by decide
private theorem chunk_5_2 : checkChunk [464, 2624] S_INNER_10 2 0x44c1cfef1f9a4079b0cd20f405c3e5dd905d2db841ad69022e1c43d9a0a22a443a215438ef7888e5527809ba94611e0d922c057cda948ff8136397079f2bf3206b05172f626e86fcac75587a3b8d048f832f5b2f6d26a32f9bb881c915682cb4545b43f30c6ace180a870633b36713c213d7860cc783fe9b6001ebaef931194448afe5867b981d688cfa8c3b398d9a029048aacb74991e34d6543fc543d1ce905069ff10ab045e8881e7da9d42af674a830cc27c7e37a701a2efb87df45ad5f00537d7ddf77abbbdb4470693a622bd87094ca2175dc961d5f99a036f9ce975c02266555561041a60c55755ff8e2041900a9ac46441141e404affa87e9800e014 = true := by decide
private theorem chunk_5_3 : checkChunk [464, 2624] S_INNER_10 3 0x2acd9bb471798106770afcc433cb72b9a2477a829d1baf181db0de89f816a2d053fdf10b41168cee74e0b791a322e25119d5ae488ad891f23b8db7cf07304ab00d32a8bbb50286c668527f35d5edd7542ba7ed62e55b48df827e131d579bdda4569d0a79cffd15638820ddb1a5d4ce7282577c65e140fc350137b2ac6da3750418f53d0adaf00b2f08020b89562985c6932700bd443922eb7ba8bfd48572c18445fdc11eb67d2c6e189a41227652a8a920bb921fd60a3326b38efa19ea5addf40715d1d5c3e224ede8f8e0ac437d4e005d8caf5b8393a7873b9a002694fd74407766951520820a40ec20183b9041208277660188a0800e40dba0407a9841c014 = true := by decide
theorem chunk_5 : checkChunk [464, 2624] S_INNER 0 0x44ee19451bf4101c118a1d0db1b00ab2009910fa1801669701c3552c9682c4c06e1c9c824c0e0417828822af5107b428a09c7c689051307a80f9e02f0cb63bc06a5796be31060457dc7d4b3701d5915bbb08cc068d59032d18aeb6489604f4802e8464c3477a95798c928b8925a5795109c01d4a34d9600b602a4c61cc7bb7c04a8b218c47e0015ea6a0e0b044520de3824033da019912a0c010026253d1cc0042e0033070601435f1d05484801641ac33130581381914018060b025509025802022fb8157640529968f190427371a194418faa115084256b18a062b8377e1005544040c61001041fff500111261a1925dcdc4cec100144088d7a04410412000 = true := by
  have hx0 : (0x44ee19451bf4101c118a1d0db1b00ab2009910fa1801669701c3552c9682c4c06e1c9c824c0e0417828822af5107b428a09c7c689051307a80f9e02f0cb63bc06a5796be31060457dc7d4b3701d5915bbb08cc068d59032d18aeb6489604f4802e8464c3477a95798c928b8925a5795109c01d4a34d9600b602a4c61cc7bb7c04a8b218c47e0015ea6a0e0b044520de3824033da019912a0c010026253d1cc0042e0033070601435f1d05484801641ac33130581381914018060b025509025802022fb8157640529968f190427371a194418faa115084256b18a062b8377e1005544040c61001041fff500111261a1925dcdc4cec100144088d7a04410412000 ^^^ 0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014) = 0x44c1cfef1f9a4079b0cd20f405c3e5dd905d2db841ad69022e1c43d9a0a22a443a215438ef7888e5527809ba94611e0d922c057cda948ff8136397079f2bf3206b05172f626e86fcac75587a3b8d048f832f5b2f6d26a32f9bb881c915682cb4545b43f30c6ace180a870633b36713c213d7860cc783fe9b6001ebaef931194448afe5867b981d688cfa8c3b398d9a029048aacb74991e34d6543fc543d1ce905069ff10ab045e8881e7da9d42af674a830cc27c7e37a701a2efb87df45ad5f00537d7ddf77abbbdb4470693a622bd87094ca2175dc961d5f99a036f9ce975c02266555561041a60c55755ff8e2041900a9ac46441141e404affa87e9800e014 := by decide
  have hx1 : (0x44ee19451bf4101c118a1d0db1b00ab2009910fa1801669701c3552c9682c4c06e1c9c824c0e0417828822af5107b428a09c7c689051307a80f9e02f0cb63bc06a5796be31060457dc7d4b3701d5915bbb08cc068d59032d18aeb6489604f4802e8464c3477a95798c928b8925a5795109c01d4a34d9600b602a4c61cc7bb7c04a8b218c47e0015ea6a0e0b044520de3824033da019912a0c010026253d1cc0042e0033070601435f1d05484801641ac33130581381914018060b025509025802022fb8157640529968f190427371a194418faa115084256b18a062b8377e1005544040c61001041fff500111261a1925dcdc4cec100144088d7a04410412000 ^^^ 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000) = 0x2ae24d1e7517d163d64dc13d87b89dd6328347c0c4b7a08d326fc87cce364c5407c039b1e260001ca4109c84664448742b65d75cc01d2e70a817c0e794ad82500c60292ae66a046d185a6c78efb5428013807a4b0524e8dd0168249cd4f705902c422d4984ed4e020e35500b3316a4e19840e723121a62a5011c156358e9db801ad1f900e6881719225867022bf61227812f99ac31392e7f6dec82739572c31457743d3e6d1966d368adcf3bb4eb8e4f90a455e2902480269101f2414e902d842200fd8963fc9a79ca30ff3bc268e99e10d8f7edcb528404738a05628b63e0800044c44c20860061d6824dd50c00c08020310122209404401988484010000000 := by decide
  have hx2 : (0x44c1cfef1f9a4079b0cd20f405c3e5dd905d2db841ad69022e1c43d9a0a22a443a215438ef7888e5527809ba94611e0d922c057cda948ff8136397079f2bf3206b05172f626e86fcac75587a3b8d048f832f5b2f6d26a32f9bb881c915682cb4545b43f30c6ace180a870633b36713c213d7860cc783fe9b6001ebaef931194448afe5867b981d688cfa8c3b398d9a029048aacb74991e34d6543fc543d1ce905069ff10ab045e8881e7da9d42af674a830cc27c7e37a701a2efb87df45ad5f00537d7ddf77abbbdb4470693a622bd87094ca2175dc961d5f99a036f9ce975c02266555561041a60c55755ff8e2041900a9ac46441141e404affa87e9800e014 ^^^ 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000) = 0x2acd9bb471798106770afcc433cb72b9a2477a829d1baf181db0de89f816a2d053fdf10b41168cee74e0b791a322e25119d5ae488ad891f23b8db7cf07304ab00d32a8bbb50286c668527f35d5edd7542ba7ed62e55b48df827e131d579bdda4569d0a79cffd15638820ddb1a5d4ce7282577c65e140fc350137b2ac6da3750418f53d0adaf00b2f08020b89562985c6932700bd443922eb7ba8bfd48572c18445fdc11eb67d2c6e189a41227652a8a920bb921fd60a3326b38efa19ea5addf40715d1d5c3e224ede8f8e0ac437d4e005d8caf5b8393a7873b9a002694fd74407766951520820a40ec20183b9041208277660188a0800e40dba0407a9841c014 := by decide
  have h01 : checkChunk [464, 2624] (0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 0 0x44ee19451bf4101c118a1d0db1b00ab2009910fa1801669701c3552c9682c4c06e1c9c824c0e0417828822af5107b428a09c7c689051307a80f9e02f0cb63bc06a5796be31060457dc7d4b3701d5915bbb08cc068d59032d18aeb6489604f4802e8464c3477a95798c928b8925a5795109c01d4a34d9600b602a4c61cc7bb7c04a8b218c47e0015ea6a0e0b044520de3824033da019912a0c010026253d1cc0042e0033070601435f1d05484801641ac33130581381914018060b025509025802022fb8157640529968f190427371a194418faa115084256b18a062b8377e1005544040c61001041fff500111261a1925dcdc4cec100144088d7a04410412000 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_5_0, by rw [hx1]; exact chunk_5_1⟩
  have h23 : checkChunk [464, 2624] (0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 1 0x44c1cfef1f9a4079b0cd20f405c3e5dd905d2db841ad69022e1c43d9a0a22a443a215438ef7888e5527809ba94611e0d922c057cda948ff8136397079f2bf3206b05172f626e86fcac75587a3b8d048f832f5b2f6d26a32f9bb881c915682cb4545b43f30c6ace180a870633b36713c213d7860cc783fe9b6001ebaef931194448afe5867b981d688cfa8c3b398d9a029048aacb74991e34d6543fc543d1ce905069ff10ab045e8881e7da9d42af674a830cc27c7e37a701a2efb87df45ad5f00537d7ddf77abbbdb4470693a622bd87094ca2175dc961d5f99a036f9ce975c02266555561041a60c55755ff8e2041900a9ac46441141e404affa87e9800e014 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_5_2, by rw [hx2]; exact chunk_5_3⟩
  change checkChunk [464, 2624] (0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014 :: 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 0 0x44ee19451bf4101c118a1d0db1b00ab2009910fa1801669701c3552c9682c4c06e1c9c824c0e0417828822af5107b428a09c7c689051307a80f9e02f0cb63bc06a5796be31060457dc7d4b3701d5915bbb08cc068d59032d18aeb6489604f4802e8464c3477a95798c928b8925a5795109c01d4a34d9600b602a4c61cc7bb7c04a8b218c47e0015ea6a0e0b044520de3824033da019912a0c010026253d1cc0042e0033070601435f1d05484801641ac33130581381914018060b025509025802022fb8157640529968f190427371a194418faa115084256b18a062b8377e1005544040c61001041fff500111261a1925dcdc4cec100144088d7a04410412000 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_5_hit_0_q : evalListXor B_INNER 464 0x4daee45000 = 0xb6f82150b8 := by decide
private theorem chunk_5_hit_0_a : checkWit900 0xb6f82150b8 true 250 [0, 1, 2, 31, 64, 5, 29, 27, 71, 40, 58, 14, 28, 30, 45] [9, 12, 15, 17, 18, 23, 26, 28, 31, 33, 36, 37, 39, 43, 47, 52, 54, 59, 65, 70, 75, 76, 82, 83, 88, 95, 110, 112, 120, 123, 124, 126, 127, 130, 131, 137, 142, 144, 151, 154, 157, 160, 163] = true := by decide
private theorem chunk_5_hit_0_b : checkWit900 (sig900Inv 0xb6f82150b8) true 199 [0, 1, 5, 23, 7, 14, 20, 29, 58, 24, 22, 15, 39, 56] [1, 2, 5, 15, 21, 27, 33, 34, 37, 38, 40, 43, 44, 47, 49, 50, 53, 55, 57, 63, 65, 66, 83, 85, 86, 88, 94, 98, 101, 102, 104, 109, 110, 113, 116, 119, 121, 122, 124, 129, 133, 136, 145] = true := by decide
private theorem chunk_5_hit_1_q : evalListXor B_INNER 2624 0x4daee45000 = 0xf3a1fd5025 := by decide
private theorem chunk_5_hit_1_a : checkWit900 0xf3a1fd5025 true 151 [0, 1, 3, 18, 6, 13, 48, 56, 31, 68, 65, 67, 63, 75] [10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 31, 33, 35, 36, 39, 43, 47, 52, 54, 75, 88, 89, 92, 93, 94, 95, 98, 100, 102, 105, 110, 112, 119, 120, 124, 144, 145, 146, 147, 150, 151, 154, 161] = true := by decide
private theorem chunk_5_hit_1_b : checkWit900 (sig900Inv 0xf3a1fd5025) true 122 [0, 3, 8, 49, 9, 11, 74, 80, 13, 17, 28, 40, 53, 24, 29] [1, 5, 7, 20, 21, 27, 30, 32, 34, 36, 40, 42, 44, 47, 48, 51, 53, 55, 56, 64, 66, 68, 79, 83, 85, 86, 87, 88, 97, 98, 103, 105, 109, 113, 116, 121, 123, 128, 129, 137, 145, 147, 149] = true := by decide
private theorem chunk_5_kill (idx12 α : Nat) (useSig : Bool)
    (h12 : idx12 < 4096) (hα : α < 256)
    (hm0 : M0_q40_900 (evalSliceQ ((5 <<< 12) ||| idx12)) ≥ 39) :
    let q' := if useSig then sig900Inv (evalSliceQ ((5 <<< 12) ||| idx12)) else evalSliceQ ((5 <<< 12) ||| idx12)
    (∃ k, k < 85 ∧ PH60_from_q40_900 q' α (mu85 k) = 0) ∨ cntN40nz_q40_900 q' α ≥ 43 := by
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
  have hqeq : evalSliceQ ((5 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x4daee45000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 5 = 5 from rfl, baseQ_eq_5]
  have hseq : evalSliceS ((5 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x44ee19451bf4101c118a1d0db1b00ab2009910fa1801669701c3552c9682c4c06e1c9c824c0e0417828822af5107b428a09c7c689051307a80f9e02f0cb63bc06a5796be31060457dc7d4b3701d5915bbb08cc068d59032d18aeb6489604f4802e8464c3477a95798c928b8925a5795109c01d4a34d9600b602a4c61cc7bb7c04a8b218c47e0015ea6a0e0b044520de3824033da019912a0c010026253d1cc0042e0033070601435f1d05484801641ac33130581381914018060b025509025802022fb8157640529968f190427371a194418faa115084256b18a062b8377e1005544040c61001041fff500111261a1925dcdc4cec100144088d7a04410412000 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 5 = 5 from rfl, baseS_eq_5]
  have hcc := checkChunk_spec [464, 2624] S_INNER 0 0x44ee19451bf4101c118a1d0db1b00ab2009910fa1801669701c3552c9682c4c06e1c9c824c0e0417828822af5107b428a09c7c689051307a80f9e02f0cb63bc06a5796be31060457dc7d4b3701d5915bbb08cc068d59032d18aeb6489604f4802e8464c3477a95798c928b8925a5795109c01d4a34d9600b602a4c61cc7bb7c04a8b218c47e0015ea6a0e0b044520de3824033da019912a0c010026253d1cc0042e0033070601435f1d05484801641ac33130581381914018060b025509025802022fb8157640529968f190427371a194418faa115084256b18a062b8377e1005544040c61001041fff500111261a1925dcdc4cec100144088d7a04410412000 chunk_5 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((5 <<< 12) ||| idx12)) (evalSliceS ((5 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([464, 2624] : List Nat) := by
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
    · rw [hqeq, chunk_5_hit_0_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_0_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_0_b α hα
    · rw [hqeq, chunk_5_hit_1_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_1_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_1_b α hα

private theorem baseQ_eq_6 : evalListXor B_OUTER.reverse 6 PART_900 = 0x304ea86000 := by decide
private theorem baseS_eq_6 : evalListXor S_OUTER.reverse 6 PART_SYN_900 = 0x7a4ed91d0b9769ebd39ffc641b4a8d334e135faa9183485d5b934d47d114c9d442d66c12af1c03af2c901e22012178d191357879888605e820bb10c799d024707df512f9010aac460677476a346042ded65b4d4eae860b975f82937f8df37370741ae3933419523888a7d9aafeb55c783a12b6c8aee1d7aa27dfa1839079ca8011c25af705829319a36847a23f80124e80696f49125118b99f5cc71d42c1ef10788536176909644308e53986c29fdfa9328df6e1b9b3ec4201d3ffe41e5827a440a21104771a8b6bb4bfa439a67db98056feee0c775fc356903be36b403d69c47755d122e1061040ed774dd50e414182753991e44190144099ffa4940461a184 := by decide
private theorem chunk_6_0 : checkChunk [802, 1565, 1694, 1870, 2444, 2675, 3064, 3268, 3384, 3532, 3631] S_INNER_10 0 0x7a4ed91d0b9769ebd39ffc641b4a8d334e135faa9183485d5b934d47d114c9d442d66c12af1c03af2c901e22012178d191357879888605e820bb10c799d024707df512f9010aac460677476a346042ded65b4d4eae860b975f82937f8df37370741ae3933419523888a7d9aafeb55c783a12b6c8aee1d7aa27dfa1839079ca8011c25af705829319a36847a23f80124e80696f49125118b99f5cc71d42c1ef10788536176909644308e53986c29fdfa9328df6e1b9b3ec4201d3ffe41e5827a440a21104771a8b6bb4bfa439a67db98056feee0c775fc356903be36b403d69c47755d122e1061040ed774dd50e414182753991e44190144099ffa4940461a184 = true := by decide
private theorem chunk_6_1 : checkChunk [802, 1565, 1694, 1870, 2444, 2675, 3064, 3268, 3384, 3532, 3631] S_INNER_10 1 0x14428d466574a894145820542d421a577c0908904d358e47683fd01789a041402b0ac921017207a40a08a0093662848d1accd34dd8ca1be20855300f01cb9de01bc2ad6dd666ac7cc2506025da0091057ed3fb0326fbe067464401abcf00826076dcaa19f78e89430a000228e80681c8ab924ca18822d50446e9f88104eba6c04198827ba4ea855e2790c01050240d8a8306c53f22f1246632a0470c8462e0046d110819747016a59198a239f662104a913aa682118e786510b2bd8000582fa04280170c4382143be800420643224a07023ee340a9050504523be0224829684422551162a0800060c40000111020209008c55408a004044008a04c9004208184 = true := by decide
private theorem chunk_6_2 : checkChunk [802, 1565, 1694, 1870, 2444, 2675, 3064, 3268, 3384, 3532, 3631] S_INNER_10 2 0x7a610fb70ff9398e72d8c19daf39625cded762e8c82f47c8744c5bb2e734275016eba4a80c6a8f5dfc603537c447d2f4a385016dc243ba6ab32167ef0a4dec907ca7936852622eed767f54270e38d70aee7cda674ef9ab95dc94a4fe0e9fab440ec5c4a37f0909590eb25410687736eb20052d8e5dbb493a27f4064ca533640413e69efd39fa8f2f89322b29425f85af9261f6586751142d8918faba52c1ed806a0cca37b26d2efe78d2b79f0026f94f8292311cff9d5f42235cf7bcba92d7d465b73d58d70435ff9677bbae27681e1e1baab6ba3f9ee0d5d82be62f5fa3fd040077807be1021a61d7d5183b9200a180226e914ec1841e405bd7acae8c206190 = true := by decide
private theorem chunk_6_3 : checkChunk [802, 1565, 1694, 1870, 2444, 2675, 3064, 3268, 3384, 3532, 3631] S_INNER_10 3 0x146d5bec611af8f1b51f1dad9931f538eccd35d2149981d247e0c6e2bf80afc47f37019ba2048b56daf88b1cf3042ea8287caa59920fa4609bcf4727925655001a902cfc850e2ed7b2587368e05804d146f46c2ac6844065c552362a4c6c5a540c038d29bc9ed2228c158f927ec4eb5bb185d7e77b784b9446c25f4e31a1084443bc4671989299680dcaac9b2dfb9a6b910e5c2e57f128f224e47aab9462e2947f98f439af145c18e1af2c2034db36ac2125617f57a0cb65323db5d8a492dfd067953b50e39caaafcac85d91c237ed994f6abbf6e1c426871a2be56657b7fc845577403ba0840a41fea255ff8c61c0925f9254a220100e40ca8844aa8c614190 = true := by decide
theorem chunk_6 : checkChunk [802, 1565, 1694, 1870, 2444, 2675, 3064, 3268, 3384, 3532, 3631] S_INNER 0 0x7a4ed91d0b9769ebd39ffc641b4a8d334e135faa9183485d5b934d47d114c9d442d66c12af1c03af2c901e22012178d191357879888605e820bb10c799d024707df512f9010aac460677476a346042ded65b4d4eae860b975f82937f8df37370741ae3933419523888a7d9aafeb55c783a12b6c8aee1d7aa27dfa1839079ca8011c25af705829319a36847a23f80124e80696f49125118b99f5cc71d42c1ef10788536176909644308e53986c29fdfa9328df6e1b9b3ec4201d3ffe41e5827a440a21104771a8b6bb4bfa439a67db98056feee0c775fc356903be36b403d69c47755d122e1061040ed774dd50e414182753991e44190144099ffa4940461a184 = true := by
  have hx0 : (0x7a4ed91d0b9769ebd39ffc641b4a8d334e135faa9183485d5b934d47d114c9d442d66c12af1c03af2c901e22012178d191357879888605e820bb10c799d024707df512f9010aac460677476a346042ded65b4d4eae860b975f82937f8df37370741ae3933419523888a7d9aafeb55c783a12b6c8aee1d7aa27dfa1839079ca8011c25af705829319a36847a23f80124e80696f49125118b99f5cc71d42c1ef10788536176909644308e53986c29fdfa9328df6e1b9b3ec4201d3ffe41e5827a440a21104771a8b6bb4bfa439a67db98056feee0c775fc356903be36b403d69c47755d122e1061040ed774dd50e414182753991e44190144099ffa4940461a184 ^^^ 0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014) = 0x7a610fb70ff9398e72d8c19daf39625cded762e8c82f47c8744c5bb2e734275016eba4a80c6a8f5dfc603537c447d2f4a385016dc243ba6ab32167ef0a4dec907ca7936852622eed767f54270e38d70aee7cda674ef9ab95dc94a4fe0e9fab440ec5c4a37f0909590eb25410687736eb20052d8e5dbb493a27f4064ca533640413e69efd39fa8f2f89322b29425f85af9261f6586751142d8918faba52c1ed806a0cca37b26d2efe78d2b79f0026f94f8292311cff9d5f42235cf7bcba92d7d465b73d58d70435ff9677bbae27681e1e1baab6ba3f9ee0d5d82be62f5fa3fd040077807be1021a61d7d5183b9200a180226e914ec1841e405bd7acae8c206190 := by decide
  have hx1 : (0x7a4ed91d0b9769ebd39ffc641b4a8d334e135faa9183485d5b934d47d114c9d442d66c12af1c03af2c901e22012178d191357879888605e820bb10c799d024707df512f9010aac460677476a346042ded65b4d4eae860b975f82937f8df37370741ae3933419523888a7d9aafeb55c783a12b6c8aee1d7aa27dfa1839079ca8011c25af705829319a36847a23f80124e80696f49125118b99f5cc71d42c1ef10788536176909644308e53986c29fdfa9328df6e1b9b3ec4201d3ffe41e5827a440a21104771a8b6bb4bfa439a67db98056feee0c775fc356903be36b403d69c47755d122e1061040ed774dd50e414182753991e44190144099ffa4940461a184 ^^^ 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000) = 0x14428d466574a894145820542d421a577c0908904d358e47683fd01789a041402b0ac921017207a40a08a0093662848d1accd34dd8ca1be20855300f01cb9de01bc2ad6dd666ac7cc2506025da0091057ed3fb0326fbe067464401abcf00826076dcaa19f78e89430a000228e80681c8ab924ca18822d50446e9f88104eba6c04198827ba4ea855e2790c01050240d8a8306c53f22f1246632a0470c8462e0046d110819747016a59198a239f662104a913aa682118e786510b2bd8000582fa04280170c4382143be800420643224a07023ee340a9050504523be0224829684422551162a0800060c40000111020209008c55408a004044008a04c9004208184 := by decide
  have hx2 : (0x7a610fb70ff9398e72d8c19daf39625cded762e8c82f47c8744c5bb2e734275016eba4a80c6a8f5dfc603537c447d2f4a385016dc243ba6ab32167ef0a4dec907ca7936852622eed767f54270e38d70aee7cda674ef9ab95dc94a4fe0e9fab440ec5c4a37f0909590eb25410687736eb20052d8e5dbb493a27f4064ca533640413e69efd39fa8f2f89322b29425f85af9261f6586751142d8918faba52c1ed806a0cca37b26d2efe78d2b79f0026f94f8292311cff9d5f42235cf7bcba92d7d465b73d58d70435ff9677bbae27681e1e1baab6ba3f9ee0d5d82be62f5fa3fd040077807be1021a61d7d5183b9200a180226e914ec1841e405bd7acae8c206190 ^^^ 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000) = 0x146d5bec611af8f1b51f1dad9931f538eccd35d2149981d247e0c6e2bf80afc47f37019ba2048b56daf88b1cf3042ea8287caa59920fa4609bcf4727925655001a902cfc850e2ed7b2587368e05804d146f46c2ac6844065c552362a4c6c5a540c038d29bc9ed2228c158f927ec4eb5bb185d7e77b784b9446c25f4e31a1084443bc4671989299680dcaac9b2dfb9a6b910e5c2e57f128f224e47aab9462e2947f98f439af145c18e1af2c2034db36ac2125617f57a0cb65323db5d8a492dfd067953b50e39caaafcac85d91c237ed994f6abbf6e1c426871a2be56657b7fc845577403ba0840a41fea255ff8c61c0925f9254a220100e40ca8844aa8c614190 := by decide
  have h01 : checkChunk [802, 1565, 1694, 1870, 2444, 2675, 3064, 3268, 3384, 3532, 3631] (0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 0 0x7a4ed91d0b9769ebd39ffc641b4a8d334e135faa9183485d5b934d47d114c9d442d66c12af1c03af2c901e22012178d191357879888605e820bb10c799d024707df512f9010aac460677476a346042ded65b4d4eae860b975f82937f8df37370741ae3933419523888a7d9aafeb55c783a12b6c8aee1d7aa27dfa1839079ca8011c25af705829319a36847a23f80124e80696f49125118b99f5cc71d42c1ef10788536176909644308e53986c29fdfa9328df6e1b9b3ec4201d3ffe41e5827a440a21104771a8b6bb4bfa439a67db98056feee0c775fc356903be36b403d69c47755d122e1061040ed774dd50e414182753991e44190144099ffa4940461a184 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_6_0, by rw [hx1]; exact chunk_6_1⟩
  have h23 : checkChunk [802, 1565, 1694, 1870, 2444, 2675, 3064, 3268, 3384, 3532, 3631] (0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 1 0x7a610fb70ff9398e72d8c19daf39625cded762e8c82f47c8744c5bb2e734275016eba4a80c6a8f5dfc603537c447d2f4a385016dc243ba6ab32167ef0a4dec907ca7936852622eed767f54270e38d70aee7cda674ef9ab95dc94a4fe0e9fab440ec5c4a37f0909590eb25410687736eb20052d8e5dbb493a27f4064ca533640413e69efd39fa8f2f89322b29425f85af9261f6586751142d8918faba52c1ed806a0cca37b26d2efe78d2b79f0026f94f8292311cff9d5f42235cf7bcba92d7d465b73d58d70435ff9677bbae27681e1e1baab6ba3f9ee0d5d82be62f5fa3fd040077807be1021a61d7d5183b9200a180226e914ec1841e405bd7acae8c206190 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_6_2, by rw [hx2]; exact chunk_6_3⟩
  change checkChunk [802, 1565, 1694, 1870, 2444, 2675, 3064, 3268, 3384, 3532, 3631] (0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014 :: 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 0 0x7a4ed91d0b9769ebd39ffc641b4a8d334e135faa9183485d5b934d47d114c9d442d66c12af1c03af2c901e22012178d191357879888605e820bb10c799d024707df512f9010aac460677476a346042ded65b4d4eae860b975f82937f8df37370741ae3933419523888a7d9aafeb55c783a12b6c8aee1d7aa27dfa1839079ca8011c25af705829319a36847a23f80124e80696f49125118b99f5cc71d42c1ef10788536176909644308e53986c29fdfa9328df6e1b9b3ec4201d3ffe41e5827a440a21104771a8b6bb4bfa439a67db98056feee0c775fc356903be36b403d69c47755d122e1061040ed774dd50e414182753991e44190144099ffa4940461a184 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_6_hit_0_q : evalListXor B_INNER 802 0x304ea86000 = 0x781a61e44c := by decide
private theorem chunk_6_hit_0_a : checkWit900 0x781a61e44c true 119 [0, 1, 11, 43, 58, 16, 73, 72, 71, 28, 50, 61, 63] [3, 11, 14, 15, 18, 19, 20, 26, 33, 38, 43, 44, 57, 60, 61, 62, 65, 71, 75, 79, 80, 81, 85, 87, 93, 101, 108, 109, 111, 112, 116, 117, 120, 121, 125, 129, 130, 139, 140, 144, 148, 149, 150] = true := by decide
private theorem chunk_6_hit_0_b : checkWit900 (sig900Inv 0x781a61e44c) true 68 [0, 8, 14, 33, 15, 17, 79, 29, 25, 41, 43, 35, 36, 64, 74] [6, 9, 13, 15, 18, 24, 40, 42, 43, 47, 49, 50, 51, 52, 53, 54, 59, 60, 62, 63, 64, 66, 68, 73, 76, 77, 78, 81, 82, 83, 87, 88, 89, 91, 93, 96, 109, 110, 111, 116, 118, 119, 126] = true := by decide
private theorem chunk_6_hit_1_q : evalListXor B_INNER 1565 0x304ea86000 = 0xf939d96b86 := by decide
private theorem chunk_6_hit_1_a : checkWit900 0xf939d96b86 true 188 [0, 3, 4, 41, 5, 31, 55, 38, 43, 58, 51, 68, 23, 34] [7, 8, 9, 11, 13, 21, 22, 23, 26, 27, 33, 41, 42, 43, 48, 50, 51, 63, 69, 79, 84, 85, 87, 91, 96, 106, 109, 120, 121, 122, 123, 125, 127, 128, 136, 137, 138, 139, 140, 146, 148, 149, 150] = true := by decide
private theorem chunk_6_hit_1_b : checkWit900 (sig900Inv 0xf939d96b86) true 1 [0, 2, 5, 41, 24, 8, 17, 28, 34, 27, 68, 54, 7, 52, 58] [2, 3, 6, 7, 10, 14, 15, 20, 26, 27, 38, 39, 42, 43, 47, 50, 54, 56, 57, 66, 69, 73, 74, 75, 78, 86, 87, 91, 92, 99, 100, 102, 106, 109, 116, 117, 121, 130, 131, 134, 135, 139, 142] = true := by decide
private theorem chunk_6_hit_2_q : evalListXor B_INNER 1694 0x304ea86000 = 0xa18da8e796 := by decide
private theorem chunk_6_hit_2_a : checkWit900 0xa18da8e796 true 200 [0, 1, 4, 18, 5, 17, 59, 48, 31, 27, 58, 30, 32, 47, 61] [8, 9, 11, 12, 13, 16, 17, 24, 44, 46, 48, 53, 57, 59, 63, 64, 65, 68, 69, 70, 71, 80, 82, 83, 86, 88, 89, 96, 98, 100, 110, 113, 120, 123, 125, 132, 133, 136, 137, 138, 139, 142, 143] = true := by decide
private theorem chunk_6_hit_2_b : checkWit900 (sig900Inv 0xa18da8e796) true 60 [0, 2, 5, 24, 7, 33, 9, 22, 26, 32, 40, 23, 66, 15, 16] [2, 3, 4, 5, 8, 9, 10, 12, 13, 18, 19, 21, 26, 27, 28, 29, 35, 38, 42, 45, 50, 53, 54, 57, 60, 74, 75, 81, 82, 83, 86, 88, 89, 94, 95, 98, 105, 109, 110, 117, 122, 132, 133] = true := by decide
private theorem chunk_6_hit_3_q : evalListXor B_INNER 1870 0x304ea86000 = 0x5adb6de72e := by decide
private theorem chunk_6_hit_3_a : checkWit900 0x5adb6de72e true 63 [0, 4, 5, 51, 10, 12, 37, 27, 14, 54, 31, 64, 72, 21, 48] [8, 9, 10, 11, 12, 16, 17, 24, 43, 46, 48, 50, 57, 60, 63, 64, 65, 72, 76, 77, 78, 88, 89, 90, 91, 94, 95, 96, 98, 100, 105, 118, 120, 123, 125, 132, 133, 136, 137, 144, 145, 148, 149] = true := by decide
private theorem chunk_6_hit_3_b : checkWit900 (sig900Inv 0x5adb6de72e) true 252 [0, 2, 5, 61, 6, 26, 27, 73, 16, 74, 24, 71, 78, 7, 36] [2, 3, 4, 5, 8, 9, 18, 19, 20, 21, 26, 27, 30, 31, 32, 38, 42, 48, 53, 54, 57, 60, 63, 74, 75, 81, 82, 83, 86, 87, 88, 89, 91, 94, 95, 105, 109, 112, 117, 122, 124, 132, 133] = true := by decide
private theorem chunk_6_hit_4_q : evalListXor B_INNER 2444 0x304ea86000 = 0x6ebd906319 := by decide
private theorem chunk_6_hit_4_a : checkWit900 0x6ebd906319 true 95 [0, 3, 11, 63, 12, 46, 18, 38, 23, 40, 73, 15, 75] [5, 12, 14, 15, 19, 20, 21, 28, 32, 39, 42, 45, 56, 58, 59, 60, 61, 63, 66, 72, 73, 75, 79, 85, 87, 88, 94, 96, 97, 99, 105, 106, 107, 118, 123, 126, 127, 130, 137, 138, 139, 143, 147] = true := by decide
private theorem chunk_6_hit_4_b : checkWit900 (sig900Inv 0x6ebd906319) true 231 [0, 6, 9, 48, 14, 23, 74, 44, 54, 19, 12, 63, 18, 80] [2, 3, 7, 11, 14, 15, 17, 18, 24, 27, 30, 35, 42, 43, 46, 55, 61, 62, 63, 66, 74, 75, 77, 78, 81, 87, 93, 107, 108, 110, 111, 112, 113, 114, 117, 120, 127, 128, 135, 138, 141, 148, 155] = true := by decide
private theorem chunk_6_hit_5_q : evalListXor B_INNER 2675 0x304ea86000 = 0x55cdf1ece5 := by decide
private theorem chunk_6_hit_5_a : checkWit900 0x55cdf1ece5 true 166 [0, 1, 4, 33, 5, 19, 51, 63, 10, 31, 82, 38, 23, 43, 47] [7, 8, 9, 10, 11, 14, 15, 26, 27, 38, 43, 45, 47, 51, 53, 54, 56, 67, 76, 77, 78, 80, 81, 82, 83, 84, 85, 93, 97, 100, 113, 114, 117, 119, 124, 129, 130, 131, 142, 143, 144, 145, 154] = true := by decide
private theorem chunk_6_hit_5_b : checkWit900 (sig900Inv 0x55cdf1ece5) true 111 [0, 2, 5, 57, 6, 29, 68, 19, 33, 66, 52, 39, 83, 7, 73] [13, 14, 15, 24, 25, 26, 27, 33, 39, 41, 43, 53, 55, 57, 58, 61, 63, 64, 65, 66, 76, 77, 82, 83, 88, 89, 92, 93, 94, 95, 104, 112, 122, 124, 127, 132, 133, 134, 135, 136, 137, 140, 141] = true := by decide
private theorem chunk_6_hit_6_q : evalListXor B_INNER 3064 0x304ea86000 = 0x8ef15461fd := by decide
private theorem chunk_6_hit_6_a : checkWit900 0x8ef15461fd true 202 [0, 1, 2, 10, 5, 71, 43, 6, 48, 36, 31, 47, 74] [12, 16, 17, 19, 22, 23, 24, 35, 36, 46, 48, 57, 58, 59, 63, 67, 70, 71, 72, 73, 78, 79, 81, 82, 83, 87, 90, 92, 100, 101, 103, 110, 111, 118, 122, 123, 127, 128, 134, 141, 142, 143, 146] = true := by decide
private theorem chunk_6_hit_6_b : checkWit900 (sig900Inv 0x8ef15461fd) true 16 [0, 1, 3, 18, 46, 41, 69, 33, 5, 23, 42, 64, 78] [2, 3, 4, 5, 13, 18, 19, 20, 24, 25, 30, 34, 35, 37, 42, 43, 44, 45, 60, 64, 65, 72, 76, 77, 81, 87, 91, 93, 96, 100, 102, 104, 105, 109, 115, 119, 125, 128, 132, 133, 138, 140, 142] = true := by decide
private theorem chunk_6_hit_7_q : evalListXor B_INNER 3268 0x304ea86000 = 0x5251246233 := by decide
private theorem chunk_6_hit_7_a : checkWit900 0x5251246233 true 78 [0, 1, 2, 10, 5, 37, 82, 84, 65, 14, 27, 69, 18, 52] [9, 19, 21, 23, 29, 33, 38, 43, 44, 50, 53, 57, 58, 61, 62, 66, 70, 72, 73, 74, 76, 82, 84, 86, 87, 89, 90, 97, 98, 110, 114, 115, 119, 131, 135, 136, 139, 147, 151, 153, 157, 161, 168] = true := by decide
private theorem chunk_6_hit_7_b : checkWit900 (sig900Inv 0x5251246233) true 156 [0, 1, 5, 32, 7, 39, 73, 42, 74, 53, 41, 9, 61] [1, 3, 7, 14, 16, 18, 20, 24, 26, 30, 37, 39, 41, 47, 48, 50, 52, 54, 57, 60, 66, 69, 73, 75, 76, 78, 97, 98, 99, 100, 101, 104, 106, 109, 115, 116, 126, 128, 133, 135, 138, 141, 154] = true := by decide
private theorem chunk_6_hit_8_q : evalListXor B_INNER 3384 0x304ea86000 = 0x34a28d61cb := by decide
private theorem chunk_6_hit_8_a : checkWit900 0x34a28d61cb true 248 [0, 1, 2, 31, 54, 64, 5, 23, 29, 80, 33, 61, 41] [11, 16, 17, 20, 22, 23, 24, 35, 36, 46, 48, 57, 60, 61, 63, 67, 69, 73, 76, 77, 79, 80, 81, 86, 87, 92, 94, 95, 100, 101, 103, 110, 118, 119, 122, 123, 127, 130, 131, 139, 141, 146, 150] = true := by decide
private theorem chunk_6_hit_8_b : checkWit900 (sig900Inv 0x34a28d61cb) true 221 [0, 1, 5, 23, 46, 16, 72, 78, 34, 39, 45, 54, 17, 40, 63] [2, 3, 4, 5, 6, 10, 13, 18, 19, 25, 30, 37, 42, 43, 44, 48, 49, 60, 64, 65, 69, 72, 73, 78, 81, 94, 95, 96, 100, 102, 104, 105, 109, 115, 119, 124, 125, 132, 133, 138, 140, 141, 146] = true := by decide
private theorem chunk_6_hit_9_q : evalListXor B_INNER 3532 0x304ea86000 = 0xd1d9f0633b := by decide
private theorem chunk_6_hit_9_a : checkWit900 0xd1d9f0633b true 86 [0, 3, 4, 18, 30, 61, 70, 5, 7, 10, 27, 54, 31] [8, 19, 21, 22, 28, 32, 39, 42, 52, 56, 58, 61, 63, 66, 71, 72, 73, 75, 77, 83, 85, 86, 87, 88, 90, 97, 99, 100, 101, 102, 106, 107, 111, 118, 123, 126, 127, 130, 135, 137, 139, 147, 150] = true := by decide
private theorem chunk_6_hit_9_b : checkWit900 (sig900Inv 0xd1d9f0633b) true 222 [0, 2, 5, 33, 6, 22, 72, 74, 40, 61, 27, 41, 71] [1, 2, 7, 15, 17, 18, 20, 24, 27, 30, 32, 35, 37, 40, 43, 45, 46, 61, 62, 66, 69, 73, 74, 77, 78, 96, 107, 108, 111, 112, 113, 114, 117, 118, 122, 124, 127, 128, 132, 135, 138, 141, 155] = true := by decide
private theorem chunk_6_hit_10_q : evalListXor B_INNER 3631 0x304ea86000 = 0x6031cd6f47 := by decide
private theorem chunk_6_hit_10_a : checkWit900 0x6031cd6f47 true 139 [0, 3, 6, 79, 11, 16, 48, 14, 42, 61, 36, 18, 80, 26, 40, 63] [7, 11, 14, 19, 21, 23, 25, 32, 36, 37, 38, 40, 41, 44, 45, 46, 47, 52, 53, 66, 71, 75, 88, 90, 96, 97, 99, 100, 101, 104, 105, 106, 107, 108, 109, 119, 122, 123, 125, 140, 143, 144, 148] = true := by decide
private theorem chunk_6_hit_10_b : checkWit900 (sig900Inv 0x6031cd6f47) true 27 [0, 3, 7, 34, 8, 9, 65, 41, 35, 74, 29, 13, 18, 22, 39] [2, 9, 14, 18, 20, 27, 31, 36, 41, 46, 47, 49, 50, 51, 54, 55, 58, 70, 73, 74, 77, 79, 83, 84, 87, 88, 103, 110, 111, 114, 115, 116, 117, 126, 127, 128, 130, 133, 134, 141, 142, 144, 147] = true := by decide
private theorem chunk_6_kill (idx12 α : Nat) (useSig : Bool)
    (h12 : idx12 < 4096) (hα : α < 256)
    (hm0 : M0_q40_900 (evalSliceQ ((6 <<< 12) ||| idx12)) ≥ 39) :
    let q' := if useSig then sig900Inv (evalSliceQ ((6 <<< 12) ||| idx12)) else evalSliceQ ((6 <<< 12) ||| idx12)
    (∃ k, k < 85 ∧ PH60_from_q40_900 q' α (mu85 k) = 0) ∨ cntN40nz_q40_900 q' α ≥ 43 := by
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
  have hqeq : evalSliceQ ((6 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x304ea86000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 6 = 6 from rfl, baseQ_eq_6]
  have hseq : evalSliceS ((6 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x7a4ed91d0b9769ebd39ffc641b4a8d334e135faa9183485d5b934d47d114c9d442d66c12af1c03af2c901e22012178d191357879888605e820bb10c799d024707df512f9010aac460677476a346042ded65b4d4eae860b975f82937f8df37370741ae3933419523888a7d9aafeb55c783a12b6c8aee1d7aa27dfa1839079ca8011c25af705829319a36847a23f80124e80696f49125118b99f5cc71d42c1ef10788536176909644308e53986c29fdfa9328df6e1b9b3ec4201d3ffe41e5827a440a21104771a8b6bb4bfa439a67db98056feee0c775fc356903be36b403d69c47755d122e1061040ed774dd50e414182753991e44190144099ffa4940461a184 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 6 = 6 from rfl, baseS_eq_6]
  have hcc := checkChunk_spec [802, 1565, 1694, 1870, 2444, 2675, 3064, 3268, 3384, 3532, 3631] S_INNER 0 0x7a4ed91d0b9769ebd39ffc641b4a8d334e135faa9183485d5b934d47d114c9d442d66c12af1c03af2c901e22012178d191357879888605e820bb10c799d024707df512f9010aac460677476a346042ded65b4d4eae860b975f82937f8df37370741ae3933419523888a7d9aafeb55c783a12b6c8aee1d7aa27dfa1839079ca8011c25af705829319a36847a23f80124e80696f49125118b99f5cc71d42c1ef10788536176909644308e53986c29fdfa9328df6e1b9b3ec4201d3ffe41e5827a440a21104771a8b6bb4bfa439a67db98056feee0c775fc356903be36b403d69c47755d122e1061040ed774dd50e414182753991e44190144099ffa4940461a184 chunk_6 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((6 <<< 12) ||| idx12)) (evalSliceS ((6 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([802, 1565, 1694, 1870, 2444, 2675, 3064, 3268, 3384, 3532, 3631] : List Nat) := by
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
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqeq, chunk_6_hit_0_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_0_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_0_b α hα
    · rw [hqeq, chunk_6_hit_1_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_1_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_1_b α hα
    · rw [hqeq, chunk_6_hit_2_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_2_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_2_b α hα
    · rw [hqeq, chunk_6_hit_3_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_3_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_3_b α hα
    · rw [hqeq, chunk_6_hit_4_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_4_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_4_b α hα
    · rw [hqeq, chunk_6_hit_5_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_5_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_5_b α hα
    · rw [hqeq, chunk_6_hit_6_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_6_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_6_b α hα
    · rw [hqeq, chunk_6_hit_7_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_7_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_7_b α hα
    · rw [hqeq, chunk_6_hit_8_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_8_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_8_b α hα
    · rw [hqeq, chunk_6_hit_9_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_9_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_9_b α hα
    · rw [hqeq, chunk_6_hit_10_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_10_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_6_hit_10_b α hα

private theorem baseQ_eq_7 : evalListXor B_OUTER.reverse 7 PART_900 = 0xb8c3e8f000 := by decide
private theorem baseS_eq_7 : evalListXor S_OUTER.reverse 7 PART_SYN_900 = 0xe8ec6cde4f6d9a4696d947da8e99aa15fdc18c20c2d0e6a3b99e3faae07812425bf489e00159aa772bd5294e19c5e0c1af95615d2f3be0820add63673f78c200972f156b488e27fa0ca5683dc78b1716ea7634ba5566160b7c0062a772072e07578438a2202a865fc75a4f3e3829bc9541d1bd4d112d26f1ef382e08f50632413c9ad7314741a2e2aefc282fda537882b00b22d37cc52ae74905bb35ea32e046e74f006c67214fc25b5fbb346117b316579ad4c441996b5a05235b3165a222060ead5e2028131946e8f323fc75d0bd26c2ed8e3e2c6fef6aba1e32ba19d054477229111a09c1e216d2a8f6e9c4160867546108aa0941e60c302b17f8a61e104 := by decide
private theorem chunk_7_0 : checkChunk [13, 205, 636, 648, 896, 918, 1212, 1335, 1902, 2058, 2393, 2522, 3520] S_INNER_10 0 0xe8ec6cde4f6d9a4696d947da8e99aa15fdc18c20c2d0e6a3b99e3faae07812425bf489e00159aa772bd5294e19c5e0c1af95615d2f3be0820add63673f78c200972f156b488e27fa0ca5683dc78b1716ea7634ba5566160b7c0062a772072e07578438a2202a865fc75a4f3e3829bc9541d1bd4d112d26f1ef382e08f50632413c9ad7314741a2e2aefc282fda537882b00b22d37cc52ae74905bb35ea32e046e74f006c67214fc25b5fbb346117b316579ad4c441996b5a05235b3165a222060ead5e2028131946e8f323fc75d0bd26c2ed8e3e2c6fef6aba1e32ba19d054477229111a09c1e216d2a8f6e9c4160867546108aa0941e60c302b17f8a61e104 = true := by decide
private theorem chunk_7_1 : checkChunk [13, 205, 636, 648, 896, 918, 1212, 1335, 1902, 2058, 2393, 2522, 3520] S_INNER_10 1 0x608292968a1518dbaeaa484d9ee10dc56dc64ff8d09bc87008357eaaf6b309b04c63edadae7b9eac5425ecbfd6dfa2509100fd2182bfa0020843f6feebec35b06f454ec263e4e24564ed71cc321862aac62fd5062d2b8a90ae0694fe35d383f077be0a00e195731e7ed27f71f5314679c59de1bdf7d1d0c17fc5dbe21bc20f64439375ffb51c0c69ae1745309201284c286f185b076c6e71d96cdba2980021107be0ce08db0b661abcc8600c72ecb4d2c6cefd2fec240292b13377d7085a2a2462c8d3ea3619aec43230d4002202f85538eed5af3c9c38a469a1e062a98904c422225151e11a0e01445dc2aa8220019408bad56641000e60525d597b8a20c104 = true := by decide
private theorem chunk_7_2 : checkChunk [13, 205, 636, 648, 896, 918, 1212, 1335, 1902, 2058, 2393, 2522, 3520] S_INNER_10 2 0xea11067e09889c1c82aa9841c9a75cecf182580558101ff1446f50f98276fa071828024a3631655a24d798124faf42928492f019836018ab337a11ee06a44c0082070c7e7e060d4d0c245cee62024a55680f4624529c16234d631abf44caad40fa764ba6912f3047a6029497540f15a4e0a809222484cff1ed8252fba1acda011ed6979280c061800b5ae09807aa06939082b3c42cc5e3a62d466144ea32c947cfd0c261d165e41558275aa84a85dd7d5666ab1023725b582dd3debb290d25045fff9bea29f8f004c472da84648ac4c217a8055aa07dd75e3b1e66fbe0391840000c048a09814005788da80000080842211102020801460012ab94502202110 = true := by decide
private theorem chunk_7_3 : checkChunk [13, 205, 636, 648, 896, 918, 1212, 1335, 1902, 2058, 2393, 2522, 3520] S_INNER_10 3 0x60ad443c8e7b48be0fed75b42a92e2aafd0272ba8937c7e527ea685fc093e734185e25170d0d125e84d5c7aa13b90875a3b08435c87a1f809bd981d67871fd506e17cf53308c60ee14e562810840f77efe08422fcd542a922d10a37fb6bf5bc40d612d30aa85287ff8c7f2cb63f32ceadf8a7afb048b4e517fee7c2d2e88a1e041b7b1f58964105f844d29bbefdebfad3a67814a726c62e5cf28e6058800238069693228006f2ca7ccffee15b055923476d13ad2aa0ab19293bc7f8fac90da5447ddffb69607105010f8cb97a3175fcb75ba8d19745d1b2721b1e526b617900455000008e11e04207eff97441e61e1965fedd5ccc11404609075514102610110 = true := by decide
theorem chunk_7 : checkChunk [13, 205, 636, 648, 896, 918, 1212, 1335, 1902, 2058, 2393, 2522, 3520] S_INNER 0 0xe8ec6cde4f6d9a4696d947da8e99aa15fdc18c20c2d0e6a3b99e3faae07812425bf489e00159aa772bd5294e19c5e0c1af95615d2f3be0820add63673f78c200972f156b488e27fa0ca5683dc78b1716ea7634ba5566160b7c0062a772072e07578438a2202a865fc75a4f3e3829bc9541d1bd4d112d26f1ef382e08f50632413c9ad7314741a2e2aefc282fda537882b00b22d37cc52ae74905bb35ea32e046e74f006c67214fc25b5fbb346117b316579ad4c441996b5a05235b3165a222060ead5e2028131946e8f323fc75d0bd26c2ed8e3e2c6fef6aba1e32ba19d054477229111a09c1e216d2a8f6e9c4160867546108aa0941e60c302b17f8a61e104 = true := by
  have hx0 : (0xe8ec6cde4f6d9a4696d947da8e99aa15fdc18c20c2d0e6a3b99e3faae07812425bf489e00159aa772bd5294e19c5e0c1af95615d2f3be0820add63673f78c200972f156b488e27fa0ca5683dc78b1716ea7634ba5566160b7c0062a772072e07578438a2202a865fc75a4f3e3829bc9541d1bd4d112d26f1ef382e08f50632413c9ad7314741a2e2aefc282fda537882b00b22d37cc52ae74905bb35ea32e046e74f006c67214fc25b5fbb346117b316579ad4c441996b5a05235b3165a222060ead5e2028131946e8f323fc75d0bd26c2ed8e3e2c6fef6aba1e32ba19d054477229111a09c1e216d2a8f6e9c4160867546108aa0941e60c302b17f8a61e104 ^^^ 0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014) = 0xea11067e09889c1c82aa9841c9a75cecf182580558101ff1446f50f98276fa071828024a3631655a24d798124faf42928492f019836018ab337a11ee06a44c0082070c7e7e060d4d0c245cee62024a55680f4624529c16234d631abf44caad40fa764ba6912f3047a6029497540f15a4e0a809222484cff1ed8252fba1acda011ed6979280c061800b5ae09807aa06939082b3c42cc5e3a62d466144ea32c947cfd0c261d165e41558275aa84a85dd7d5666ab1023725b582dd3debb290d25045fff9bea29f8f004c472da84648ac4c217a8055aa07dd75e3b1e66fbe0391840000c048a09814005788da80000080842211102020801460012ab94502202110 := by decide
  have hx1 : (0xe8ec6cde4f6d9a4696d947da8e99aa15fdc18c20c2d0e6a3b99e3faae07812425bf489e00159aa772bd5294e19c5e0c1af95615d2f3be0820add63673f78c200972f156b488e27fa0ca5683dc78b1716ea7634ba5566160b7c0062a772072e07578438a2202a865fc75a4f3e3829bc9541d1bd4d112d26f1ef382e08f50632413c9ad7314741a2e2aefc282fda537882b00b22d37cc52ae74905bb35ea32e046e74f006c67214fc25b5fbb346117b316579ad4c441996b5a05235b3165a222060ead5e2028131946e8f323fc75d0bd26c2ed8e3e2c6fef6aba1e32ba19d054477229111a09c1e216d2a8f6e9c4160867546108aa0941e60c302b17f8a61e104 ^^^ 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000) = 0x608292968a1518dbaeaa484d9ee10dc56dc64ff8d09bc87008357eaaf6b309b04c63edadae7b9eac5425ecbfd6dfa2509100fd2182bfa0020843f6feebec35b06f454ec263e4e24564ed71cc321862aac62fd5062d2b8a90ae0694fe35d383f077be0a00e195731e7ed27f71f5314679c59de1bdf7d1d0c17fc5dbe21bc20f64439375ffb51c0c69ae1745309201284c286f185b076c6e71d96cdba2980021107be0ce08db0b661abcc8600c72ecb4d2c6cefd2fec240292b13377d7085a2a2462c8d3ea3619aec43230d4002202f85538eed5af3c9c38a469a1e062a98904c422225151e11a0e01445dc2aa8220019408bad56641000e60525d597b8a20c104 := by decide
  have hx2 : (0xea11067e09889c1c82aa9841c9a75cecf182580558101ff1446f50f98276fa071828024a3631655a24d798124faf42928492f019836018ab337a11ee06a44c0082070c7e7e060d4d0c245cee62024a55680f4624529c16234d631abf44caad40fa764ba6912f3047a6029497540f15a4e0a809222484cff1ed8252fba1acda011ed6979280c061800b5ae09807aa06939082b3c42cc5e3a62d466144ea32c947cfd0c261d165e41558275aa84a85dd7d5666ab1023725b582dd3debb290d25045fff9bea29f8f004c472da84648ac4c217a8055aa07dd75e3b1e66fbe0391840000c048a09814005788da80000080842211102020801460012ab94502202110 ^^^ 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000) = 0x60ad443c8e7b48be0fed75b42a92e2aafd0272ba8937c7e527ea685fc093e734185e25170d0d125e84d5c7aa13b90875a3b08435c87a1f809bd981d67871fd506e17cf53308c60ee14e562810840f77efe08422fcd542a922d10a37fb6bf5bc40d612d30aa85287ff8c7f2cb63f32ceadf8a7afb048b4e517fee7c2d2e88a1e041b7b1f58964105f844d29bbefdebfad3a67814a726c62e5cf28e6058800238069693228006f2ca7ccffee15b055923476d13ad2aa0ab19293bc7f8fac90da5447ddffb69607105010f8cb97a3175fcb75ba8d19745d1b2721b1e526b617900455000008e11e04207eff97441e61e1965fedd5ccc11404609075514102610110 := by decide
  have h01 : checkChunk [13, 205, 636, 648, 896, 918, 1212, 1335, 1902, 2058, 2393, 2522, 3520] (0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 0 0xe8ec6cde4f6d9a4696d947da8e99aa15fdc18c20c2d0e6a3b99e3faae07812425bf489e00159aa772bd5294e19c5e0c1af95615d2f3be0820add63673f78c200972f156b488e27fa0ca5683dc78b1716ea7634ba5566160b7c0062a772072e07578438a2202a865fc75a4f3e3829bc9541d1bd4d112d26f1ef382e08f50632413c9ad7314741a2e2aefc282fda537882b00b22d37cc52ae74905bb35ea32e046e74f006c67214fc25b5fbb346117b316579ad4c441996b5a05235b3165a222060ead5e2028131946e8f323fc75d0bd26c2ed8e3e2c6fef6aba1e32ba19d054477229111a09c1e216d2a8f6e9c4160867546108aa0941e60c302b17f8a61e104 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_7_0, by rw [hx1]; exact chunk_7_1⟩
  have h23 : checkChunk [13, 205, 636, 648, 896, 918, 1212, 1335, 1902, 2058, 2393, 2522, 3520] (0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 1 0xea11067e09889c1c82aa9841c9a75cecf182580558101ff1446f50f98276fa071828024a3631655a24d798124faf42928492f019836018ab337a11ee06a44c0082070c7e7e060d4d0c245cee62024a55680f4624529c16234d631abf44caad40fa764ba6912f3047a6029497540f15a4e0a809222484cff1ed8252fba1acda011ed6979280c061800b5ae09807aa06939082b3c42cc5e3a62d466144ea32c947cfd0c261d165e41558275aa84a85dd7d5666ab1023725b582dd3debb290d25045fff9bea29f8f004c472da84648ac4c217a8055aa07dd75e3b1e66fbe0391840000c048a09814005788da80000080842211102020801460012ab94502202110 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_7_2, by rw [hx2]; exact chunk_7_3⟩
  change checkChunk [13, 205, 636, 648, 896, 918, 1212, 1335, 1902, 2058, 2393, 2522, 3520] (0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014 :: 0x6e0c545b6ee3c17fc7c7dc3036089764321a573adcb6c61a33ac9d5058b4889469dca533ae6e040b2698be2b3743fc5c8bf9ab34504c1e0a28ee20c8981bb9906637bf94d76c003ac427274fee60d3dba888b64d887debf019c692d442f3f11002c6498ac397db7b82a7db8216b3ddb09180fa6926c302ae6136590294926c40505ad88ca168164784f887b26fa41fc4036faa7630a03cdfadfc8011c6a30f1415943e0e1d7972e6997d9bbf34fdcfe3a3b75063a83d9427116142641e0008040222060834989f505cbfe63fe55ff38754c00d4cde5ac652c2000349081401805500c0404186102029774dc41e6161127dfcc5ece1941000915fe80400412000 :: S_INNER_10) 0 0xe8ec6cde4f6d9a4696d947da8e99aa15fdc18c20c2d0e6a3b99e3faae07812425bf489e00159aa772bd5294e19c5e0c1af95615d2f3be0820add63673f78c200972f156b488e27fa0ca5683dc78b1716ea7634ba5566160b7c0062a772072e07578438a2202a865fc75a4f3e3829bc9541d1bd4d112d26f1ef382e08f50632413c9ad7314741a2e2aefc282fda537882b00b22d37cc52ae74905bb35ea32e046e74f006c67214fc25b5fbb346117b316579ad4c441996b5a05235b3165a222060ead5e2028131946e8f323fc75d0bd26c2ed8e3e2c6fef6aba1e32ba19d054477229111a09c1e216d2a8f6e9c4160867546108aa0941e60c302b17f8a61e104 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_7_hit_0_q : evalListXor B_INNER 13 0xb8c3e8f000 = 0x6e97787b00 := by decide
private theorem chunk_7_hit_0_a : checkWit900 0x6e97787b00 true 40 [0, 5, 8, 72, 12, 23, 26, 41, 81, 76, 31, 11, 42, 68, 73] [6, 16, 18, 21, 22, 28, 31, 32, 34, 35, 40, 41, 42, 43, 45, 50, 51, 52, 54, 55, 60, 61, 62, 73, 77, 78, 85, 87, 98, 112, 113, 114, 115, 118, 119, 120, 121, 122, 123, 129, 130, 134, 140] = true := by decide
private theorem chunk_7_hit_0_b : checkWit900 (sig900Inv 0x6e97787b00) true 45 [0, 4, 6, 34, 7, 24, 29, 79, 38, 45, 13, 41, 55, 82, 26] [2, 4, 7, 10, 12, 15, 17, 26, 28, 30, 34, 40, 41, 46, 47, 58, 59, 62, 63, 73, 77, 80, 85, 86, 88, 93, 94, 103, 104, 105, 106, 108, 109, 115, 116, 117, 120, 131, 135, 136, 142, 149, 152] = true := by decide
private theorem chunk_7_hit_1_q : evalListXor B_INNER 205 0xb8c3e8f000 = 0x58b481fb30 := by decide
private theorem chunk_7_hit_1_a : checkWit900 0x58b481fb30 true 188 [0, 3, 4, 61, 11, 16, 29, 20, 32, 21, 34, 33, 45, 48, 79] [7, 12, 15, 18, 20, 22, 25, 33, 39, 42, 43, 48, 49, 50, 51, 54, 55, 60, 61, 65, 69, 85, 93, 94, 96, 97, 99, 100, 101, 110, 112, 113, 122, 123, 125, 128, 130, 134, 137, 139, 147, 150, 162] = true := by decide
private theorem chunk_7_hit_1_b : checkWit900 (sig900Inv 0x58b481fb30) true 229 [0, 2, 8, 19, 10, 29, 24, 38, 61, 74, 17, 42, 48, 16, 41, 58] [2, 6, 9, 12, 15, 18, 21, 24, 27, 35, 36, 42, 43, 46, 47, 54, 55, 62, 63, 69, 71, 74, 76, 83, 85, 86, 88, 92, 96, 97, 103, 104, 105, 106, 112, 113, 116, 117, 121, 126, 127, 131, 133] = true := by decide
private theorem chunk_7_hit_2_q : evalListXor B_INNER 636 0xb8c3e8f000 = 0x85210573e4 := by decide
private theorem chunk_7_hit_2_a : checkWit900 0x85210573e4 true 16 [0, 1, 2, 74, 5, 23, 59, 53, 25, 28, 36, 7, 10, 6, 61] [14, 15, 18, 20, 21, 22, 23, 24, 33, 37, 39, 41, 45, 52, 55, 70, 71, 74, 75, 84, 85, 88, 89, 90, 91, 94, 95, 96, 98, 100, 104, 119, 120, 123, 125, 142, 143, 144, 145, 148, 149, 150, 151] = true := by decide
private theorem chunk_7_hit_2_b : checkWit900 (sig900Inv 0x85210573e4) true 151 [0, 1, 3, 33, 5, 12, 34, 23, 74, 40, 43, 68, 18, 4, 25] [2, 3, 7, 8, 9, 14, 15, 18, 19, 38, 43, 45, 47, 51, 53, 54, 56, 68, 74, 75, 78, 79, 81, 82, 83, 84, 85, 90, 99, 104, 110, 114, 117, 123, 126, 128, 129, 132, 133, 142, 143, 144, 145] = true := by decide
private theorem chunk_7_hit_3_q : evalListXor B_INNER 648 0xb8c3e8f000 = 0x605a787114 := by decide
private theorem chunk_7_hit_3_a : checkWit900 0x605a787114 true 190 [0, 4, 5, 6, 7, 36, 66, 28, 56, 69, 41, 22, 71] [8, 10, 12, 22, 27, 33, 35, 36, 38, 42, 45, 51, 52, 57, 62, 65, 67, 76, 78, 80, 82, 91, 94, 100, 102, 103, 105, 106, 107, 112, 121, 122, 123, 124, 126, 128, 129, 131, 133, 138, 143, 144, 146] = true := by decide
private theorem chunk_7_hit_3_b : checkWit900 (sig900Inv 0x605a787114) true 148 [0, 2, 3, 29, 5, 22, 21, 74, 72, 70, 57, 12, 14, 38, 46, 55] [1, 2, 6, 12, 18, 21, 25, 26, 29, 33, 34, 40, 43, 44, 47, 48, 55, 60, 63, 65, 66, 72, 75, 83, 87, 92, 95, 97, 101, 102, 107, 109, 110, 112, 113, 117, 122, 125, 126, 132, 135, 137, 140] = true := by decide
private theorem chunk_7_hit_4_q : evalListXor B_INNER 896 0xb8c3e8f000 = 0xe3d2ac701c := by decide
private theorem chunk_7_hit_4_a : checkWit900 0xe3d2ac701c true 166 [0, 1, 2, 50, 10, 3, 23, 59, 38, 66, 16, 33, 36] [9, 10, 12, 23, 26, 32, 35, 36, 39, 43, 53, 56, 63, 64, 67, 77, 78, 80, 83, 91, 95, 104, 113, 114, 115, 121, 125, 128, 129, 130, 132, 138, 142, 145, 146, 154, 156, 158, 159, 167, 168, 171, 172] = true := by decide
private theorem chunk_7_hit_4_b : checkWit900 (sig900Inv 0xe3d2ac701c) true 214 [0, 1, 4, 8, 18, 33, 69, 5, 7, 11, 19, 25, 29] [1, 3, 6, 12, 18, 21, 25, 27, 28, 35, 39, 41, 46, 49, 51, 52, 54, 57, 61, 64, 66, 72, 74, 82, 87, 92, 94, 98, 99, 102, 104, 106, 108, 114, 118, 119, 127, 133, 135, 136, 140, 146, 150] = true := by decide
private theorem chunk_7_hit_5_q : evalListXor B_INNER 918 0xb8c3e8f000 = 0xb7caa4769c := by decide
private theorem chunk_7_hit_5_a : checkWit900 0xb7caa4769c true 205 [0, 1, 9, 59, 48, 10, 16, 23, 77, 13, 26, 24, 27, 41, 75] [3, 14, 16, 24, 25, 27, 29, 31, 33, 51, 52, 54, 55, 56, 63, 65, 68, 69, 71, 77, 79, 83, 87, 91, 95, 98, 99, 102, 105, 109, 111, 113, 115, 119, 124, 130, 134, 136, 138, 139, 142, 144, 148] = true := by decide
private theorem chunk_7_hit_5_b : checkWit900 (sig900Inv 0xb7caa4769c) true 107 [0, 5, 8, 29, 12, 27, 54, 72, 81, 28, 14, 25, 40, 47, 49] [1, 3, 4, 6, 10, 19, 30, 33, 35, 40, 45, 47, 48, 50, 53, 55, 56, 58, 61, 64, 66, 71, 75, 79, 80, 82, 86, 88, 90, 96, 100, 101, 105, 107, 115, 116, 118, 121, 124, 132, 134, 138, 142] = true := by decide
private theorem chunk_7_hit_6_q : evalListXor B_INNER 1212 0xb8c3e8f000 = 0x3f72dc73d2 := by decide
private theorem chunk_7_hit_6_a : checkWit900 0x3f72dc73d2 true 34 [0, 1, 2, 10, 5, 8, 75, 38, 63, 24, 29, 33, 82, 41, 45, 47] [14, 15, 18, 19, 21, 22, 23, 24, 33, 34, 39, 41, 42, 51, 55, 64, 65, 68, 69, 70, 71, 74, 75, 84, 85, 94, 95, 96, 98, 100, 111, 112, 120, 123, 125, 129, 130, 131, 135, 136, 137, 138, 139] = true := by decide
private theorem chunk_7_hit_6_b : checkWit900 (sig900Inv 0x3f72dc73d2) true 90 [0, 1, 4, 33, 5, 12, 17, 43, 19, 38, 41, 42, 74, 14, 24] [2, 3, 6, 7, 11, 14, 15, 18, 19, 26, 27, 33, 38, 43, 47, 53, 54, 56, 63, 68, 69, 76, 77, 81, 82, 83, 84, 85, 88, 89, 92, 93, 97, 104, 113, 117, 123, 124, 126, 129, 132, 133, 142] = true := by decide
private theorem chunk_7_hit_7_q : evalListXor B_INNER 1335 0xb8c3e8f000 = 0xe44e79feca := by decide
private theorem chunk_7_hit_7_a : checkWit900 0xe44e79feca true 78 [0, 1, 3, 18, 4, 5, 68, 58, 51, 56, 14, 57, 8, 17, 23, 39] [7, 8, 9, 10, 12, 18, 22, 23, 28, 29, 33, 41, 44, 45, 48, 52, 53, 63, 68, 74, 75, 79, 87, 90, 96, 97, 98, 100, 101, 103, 114, 117, 120, 128, 132, 133, 138, 139, 141, 142, 143, 144, 145] = true := by decide
private theorem chunk_7_hit_7_b : checkWit900 (sig900Inv 0xe44e79feca) true 37 [0, 2, 4, 62, 23, 43, 5, 40, 8, 54, 18, 28, 33, 41, 64] [8, 9, 11, 16, 17, 20, 33, 37, 41, 42, 43, 47, 52, 53, 54, 55, 56, 57, 58, 66, 69, 72, 79, 88, 89, 90, 93, 94, 95, 109, 112, 117, 119, 128, 129, 130, 131, 132, 133, 134, 135, 138, 146] = true := by decide
private theorem chunk_7_hit_8_q : evalListXor B_INNER 1902 0xb8c3e8f000 = 0x5638dcf76e := by decide
private theorem chunk_7_hit_8_a : checkWit900 0x5638dcf76e true 104 [0, 3, 8, 41, 11, 20, 54, 29, 81, 53, 52, 59, 51, 68] [5, 10, 11, 13, 16, 17, 18, 28, 33, 34, 35, 38, 42, 45, 57, 62, 64, 68, 69, 70, 72, 77, 83, 91, 92, 96, 97, 99, 104, 116, 117, 119, 123, 126, 127, 132, 134, 141, 145, 151, 152, 153, 154] = true := by decide
private theorem chunk_7_hit_8_b : checkWit900 (sig900Inv 0x5638dcf76e) true 25 [0, 4, 6, 58, 68, 10, 57, 27, 44, 17, 79, 56, 40] [2, 3, 8, 11, 12, 17, 18, 20, 25, 28, 31, 32, 33, 41, 47, 49, 55, 58, 60, 66, 69, 72, 79, 81, 86, 88, 89, 94, 95, 96, 109, 117, 122, 123, 126, 135, 136, 137, 142, 143, 147, 148, 153] = true := by decide
private theorem chunk_7_hit_9_q : evalListXor B_INNER 2058 0xb8c3e8f000 = 0xeb58e5f501 := by decide
private theorem chunk_7_hit_9_a : checkWit900 0xeb58e5f501 true 215 [0, 4, 5, 51, 8, 10, 71, 41, 84, 30, 68, 48, 58] [8, 9, 10, 14, 15, 21, 24, 33, 36, 37, 39, 41, 55, 58, 61, 66, 68, 73, 79, 82, 83, 88, 89, 93, 100, 101, 103, 104, 105, 112, 122, 123, 127, 128, 129, 134, 135, 138, 140, 144, 145, 147, 152] = true := by decide
private theorem chunk_7_hit_9_b : checkWit900 (sig900Inv 0xeb58e5f501) true 182 [0, 2, 4, 63, 5, 42, 68, 78, 45, 24, 34, 80, 29] [2, 3, 6, 11, 14, 15, 18, 19, 24, 26, 27, 31, 34, 37, 47, 49, 56, 57, 62, 64, 65, 69, 72, 73, 79, 81, 84, 85, 88, 89, 92, 100, 102, 110, 111, 114, 115, 119, 122, 123, 126, 132, 133] = true := by decide
private theorem chunk_7_hit_10_q : evalListXor B_INNER 2393 0xb8c3e8f000 = 0x48ba5179a9 := by decide
private theorem chunk_7_hit_10_a : checkWit900 0x48ba5179a9 true 84 [0, 4, 5, 51, 8, 10, 73, 40, 53, 65, 30, 41, 23, 14, 58, 68] [7, 8, 9, 12, 13, 14, 15, 28, 29, 38, 42, 44, 47, 50, 52, 54, 56, 66, 72, 73, 74, 75, 76, 77, 82, 83, 86, 92, 99, 105, 106, 109, 111, 121, 123, 130, 131, 132, 133, 134, 135, 136, 137] = true := by decide
private theorem chunk_7_hit_10_b : checkWit900 (sig900Inv 0x48ba5179a9) true 75 [0, 2, 3, 29, 4, 20, 64, 58, 5, 7, 82, 34, 74, 84, 63] [2, 3, 8, 9, 14, 15, 21, 24, 25, 28, 29, 30, 38, 43, 45, 50, 52, 57, 61, 66, 68, 74, 75, 78, 79, 94, 95, 99, 104, 106, 110, 116, 121, 122, 127, 134, 135, 138, 139, 140, 141, 144, 145] = true := by decide
private theorem chunk_7_hit_11_q : evalListXor B_INNER 2522 0xb8c3e8f000 = 0x100e20f5b9 := by decide
private theorem chunk_7_hit_11_a : checkWit900 0x100e20f5b9 true 32 [0, 1, 4, 33, 5, 10, 82, 59, 14, 31, 78, 66, 21, 37] [8, 9, 13, 14, 15, 18, 24, 33, 34, 35, 39, 41, 55, 58, 61, 64, 65, 66, 76, 77, 81, 87, 91, 93, 100, 101, 103, 104, 112, 113, 122, 123, 127, 128, 130, 131, 134, 136, 137, 140, 147, 149, 152] = true := by decide
private theorem chunk_7_hit_11_b : checkWit900 (sig900Inv 0x100e20f5b9) true 118 [0, 2, 3, 17, 5, 41, 24, 23, 22, 40, 43, 29, 33, 61] [2, 3, 8, 9, 12, 18, 19, 20, 24, 25, 28, 29, 34, 37, 47, 49, 56, 57, 62, 63, 64, 65, 73, 74, 75, 79, 81, 84, 85, 87, 90, 92, 96, 97, 100, 102, 111, 119, 122, 123, 126, 128, 132] = true := by decide
private theorem chunk_7_hit_12_q : evalListXor B_INNER 3520 0xb8c3e8f000 = 0x409f2d703b := by decide
private theorem chunk_7_hit_12_a : checkWit900 0x409f2d703b true 64 [0, 1, 6, 48, 63, 8, 17, 81, 55, 62, 25, 16, 36, 45, 73] [3, 10, 12, 13, 16, 17, 21, 26, 32, 34, 35, 36, 37, 39, 43, 44, 56, 63, 67, 68, 77, 80, 83, 89, 90, 91, 95, 101, 106, 107, 110, 113, 114, 115, 120, 121, 125, 128, 129, 132, 134, 136, 142] = true := by decide
private theorem chunk_7_hit_12_b : checkWit900 (sig900Inv 0x409f2d703b) true 186 [0, 3, 4, 8, 9, 22, 68, 24, 29, 55, 26, 18, 33, 41, 70] [12, 18, 21, 26, 28, 29, 31, 35, 46, 52, 53, 54, 61, 64, 66, 69, 72, 74, 75, 81, 82, 83, 91, 92, 94, 98, 99, 106, 108, 114, 116, 118, 119, 121, 122, 123, 127, 132, 133, 135, 136, 138, 140] = true := by decide
private theorem chunk_7_kill (idx12 α : Nat) (useSig : Bool)
    (h12 : idx12 < 4096) (hα : α < 256)
    (hm0 : M0_q40_900 (evalSliceQ ((7 <<< 12) ||| idx12)) ≥ 39) :
    let q' := if useSig then sig900Inv (evalSliceQ ((7 <<< 12) ||| idx12)) else evalSliceQ ((7 <<< 12) ||| idx12)
    (∃ k, k < 85 ∧ PH60_from_q40_900 q' α (mu85 k) = 0) ∨ cntN40nz_q40_900 q' α ≥ 43 := by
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
  have hqeq : evalSliceQ ((7 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xb8c3e8f000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 7 = 7 from rfl, baseQ_eq_7]
  have hseq : evalSliceS ((7 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0xe8ec6cde4f6d9a4696d947da8e99aa15fdc18c20c2d0e6a3b99e3faae07812425bf489e00159aa772bd5294e19c5e0c1af95615d2f3be0820add63673f78c200972f156b488e27fa0ca5683dc78b1716ea7634ba5566160b7c0062a772072e07578438a2202a865fc75a4f3e3829bc9541d1bd4d112d26f1ef382e08f50632413c9ad7314741a2e2aefc282fda537882b00b22d37cc52ae74905bb35ea32e046e74f006c67214fc25b5fbb346117b316579ad4c441996b5a05235b3165a222060ead5e2028131946e8f323fc75d0bd26c2ed8e3e2c6fef6aba1e32ba19d054477229111a09c1e216d2a8f6e9c4160867546108aa0941e60c302b17f8a61e104 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 7 = 7 from rfl, baseS_eq_7]
  have hcc := checkChunk_spec [13, 205, 636, 648, 896, 918, 1212, 1335, 1902, 2058, 2393, 2522, 3520] S_INNER 0 0xe8ec6cde4f6d9a4696d947da8e99aa15fdc18c20c2d0e6a3b99e3faae07812425bf489e00159aa772bd5294e19c5e0c1af95615d2f3be0820add63673f78c200972f156b488e27fa0ca5683dc78b1716ea7634ba5566160b7c0062a772072e07578438a2202a865fc75a4f3e3829bc9541d1bd4d112d26f1ef382e08f50632413c9ad7314741a2e2aefc282fda537882b00b22d37cc52ae74905bb35ea32e046e74f006c67214fc25b5fbb346117b316579ad4c441996b5a05235b3165a222060ead5e2028131946e8f323fc75d0bd26c2ed8e3e2c6fef6aba1e32ba19d054477229111a09c1e216d2a8f6e9c4160867546108aa0941e60c302b17f8a61e104 chunk_7 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((7 <<< 12) ||| idx12)) (evalSliceS ((7 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([13, 205, 636, 648, 896, 918, 1212, 1335, 1902, 2058, 2393, 2522, 3520] : List Nat) := by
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
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqeq, chunk_7_hit_0_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_0_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_0_b α hα
    · rw [hqeq, chunk_7_hit_1_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_1_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_1_b α hα
    · rw [hqeq, chunk_7_hit_2_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_2_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_2_b α hα
    · rw [hqeq, chunk_7_hit_3_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_3_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_3_b α hα
    · rw [hqeq, chunk_7_hit_4_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_4_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_4_b α hα
    · rw [hqeq, chunk_7_hit_5_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_5_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_5_b α hα
    · rw [hqeq, chunk_7_hit_6_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_6_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_6_b α hα
    · rw [hqeq, chunk_7_hit_7_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_7_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_7_b α hα
    · rw [hqeq, chunk_7_hit_8_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_8_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_8_b α hα
    · rw [hqeq, chunk_7_hit_9_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_9_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_9_b α hα
    · rw [hqeq, chunk_7_hit_10_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_10_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_10_b α hα
    · rw [hqeq, chunk_7_hit_11_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_11_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_11_b α hα
    · rw [hqeq, chunk_7_hit_12_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_12_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_7_hit_12_b α hα

/-- UNCONDITIONAL KILL OF ALL `16,384` LEAVES IN `0x900` CANONICAL SLICE #5 QUARTER 1
    (Triple `(1, 2, 4)`, dim `16`, half `0`, `idx ∈ [16384, 32768)`):
    For EVERY `idx ∈ [16384, 32768)`, EVERY `useSig : Bool`, EVERY `α < 256`,
    if `M0_q40_900 (evalSliceQ idx) ≥ 39`, then EITHER `PH60_from_q40_900 q' α` has a zero on `μ_85`
    OR `cntN40nz_q40_900 q' α ≥ 43` (contradicting File #34's `cntN40nz ≤ 42`)! -/
theorem x21_orbit_0x900_slice5_q1_unconditional_kill (idx α : Nat) (useSig : Bool)
    (hlo : 16384 ≤ idx) (hhi : idx < 32768) (hα : α < 256)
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
  have hhi_lo : 4 ≤ idx >>> 12 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 12)]; omega
  have hhi_lt : idx >>> 12 < 8 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 12)]; omega
  have hlo_lt : idx &&& 0xfff < 4096 := by
    rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, and_pow2_sub_one]; exact Nat.mod_lt _ (by decide)
  dsimp only
  rw [hdecomp] at hm0 ⊢
  generalize hhi_eq : idx >>> 12 = hi at hhi_lo hhi_lt hm0 ⊢
  have hcases : hi = 4 ∨ hi = 5 ∨ hi = 6 ∨ hi = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact chunk_4_kill (idx &&& 0xfff) α useSig hlo_lt hα hm0
  · exact chunk_5_kill (idx &&& 0xfff) α useSig hlo_lt hα hm0
  · exact chunk_6_kill (idx &&& 0xfff) α useSig hlo_lt hα hm0
  · exact chunk_7_kill (idx &&& 0xfff) α useSig hlo_lt hα hm0

end APN8X21Orbit0x900Slice5Q1Kill

#print axioms APN8X21Orbit0x900Slice5Q1Kill.x21_orbit_0x900_slice5_q1_unconditional_kill
