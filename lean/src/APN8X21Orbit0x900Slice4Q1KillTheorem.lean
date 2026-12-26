/-!
# 8-Bit Big APN (Boss #2): Unconditional Kill of `0x900` Canonical Slice #4
Triple `(1, 2, 5)`, dim `16`, half `0` (`4 × 4,096 = 16,384` leaves).

Standalone pure-`Init` Lean 4.15.0:
  ZERO Mathlib, ZERO imports, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
  ZERO `set_option`, ZERO custom axioms.
-/

namespace APN8X21Orbit0x900Slice4Q1Kill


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

def PART_900 : Nat := 0x5abe681000
def PART_SYN_900 : Nat := 0x280ca806181d9d93cd250f6d00e22929e1150732d5e9e9220fb8e4ab28553ea877842e0700053cc221ed7f07033b82145d5742c8c04513920b9c8a74a03fb280773d487a201fa401462ae604d59093d8aedade067e821e5fcb041507a97edf2852878e30c2700b009dfda4e4c04320590e3711888bf6d4e4b43e88c50112ce0c1240041a080e8311026f2fa22d5b7229ec3f014d36900a9a160a23be0c0313005d080e17d2915858d0fd2d44fe553804d89af19e7d111256709e840a085e8a0c1222106828e47c8a043fffb99ab61ede0e1e78b8c2e6eed30e400d30201c4c8c5f52525220120e017baa7dfe9e41c0127d0e143f00981a60d800582b8c610104
def B_INNER : List Nat := [0x8a4a400001, 0x4db22c1002, 0x59fcac0804, 0x807b300808, 0x5aeb2c0010, 0xeb323c1820, 0xda98cc1040, 0xd530ac1080, 0x3f3e40900, 0x44ce441a00, 0xc5e6e00c00, 0x2d10f82000]
def B_OUTER : List Nat := [0x17108c4000, 0xd87df48000, 0x1fc4490000, 0x8618da0000]
def S_INNER : List Nat := [0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088, 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c, 0x29c38de252791e1e74827f59a1f3f327b1651dd4de2baf1d44b997befe53b3c45750a5ec5d1f9c41a067cd3ffa6ab21bbb4fbfc9b88b2a9866e4f7e121a0064069603643c49ba856c2ef84b4c5f8040751a29100b41402c8909097282f85ac682691ef9b59e021744a38267ae4a858d905e75681217020864fd2265485fb50e853ca8ef7b5f41e662477ef14c0ff2df9681030ac156552cf0194c493cec2fe0c2b9d3647b6754a6955c84fbf37736adfeb470f1fc11ca28162e829b81616298c52e8034e4d66c8bfcebd3d6b0958912d0e2838806f42d7dfc22ded1f693065e87087ab70a19e16617baf2d968260a08e70cb6917a19a16008187e1068840a088, 0xff2cacbe28a694a0ef73d7005c029e9f2cb77ccf544019a16b1a69aebc6bfa83fd138f317953cc8447d79e95a969012daef3ddd1b22080e3bc48ff078b65d880302df42900ceaeb21cf328f302000528726304964427f32e310003521eb714877b048269c0825095d7532206e40360af5af1dec7884f1ee9fd2c06c93406a201b816ffb0f040200364d6d922b521a696eaf7eca1784ca9c4782fe081c0230007ee1c4004096104468257fda471279d544405f5910a0046476b621c50214a00070c8c2802e930180068d69bdbeb046a9040bc9dac766d3d2f7e7ea10a99108e878f46b03a11816007faddf469c60c10a7084e868019216008b8520428660c008, 0x29be3a223778ba7c25c81409346342d969b35af66e75eea221bf91cb1b304e2c3f3216ca167aa00c138a80badea57e02cc55364ca1d097fc45591a2a077a1a20731d17d403e6aa284cfd0b89efddd15aecd3b705feb9fcd8ac3e0680934efda0005c4e327e7eb47749b0db54c0cffd488b8d48a800960607ac3a12559d026d241a1252961b7a882e0c824094d2006dda0599395e13ccacbb00262034010102081b0d3a4910f63c741cd0a0c63f055a91b8775383ad2b5ab08238105202100420020a022a2676a40e260f326d50ccc174022bb3f866f7ff5a9c560500010540200d80e84021001800ed275d3d0001000c25222920019a1820c1253db900210008, 0x34873dc1de727f0e30d8bd8bb3a8bb8464ff5f431d0d270768939e6df5534de4221dca454d1a296e483a2ba41b6c28c1c48cb4dd18e3399a4c11f4c1d1223ee01e82a3abf584cd6c7585a9593180f7aeed798f1dabd63dbf54808f2fa6d7af44513a250bf7f80075a1226b9f0b2aea814e500e1ffe82a400c7ffab8116bbf8c45182d6fdb1e29d7715206924c4f60df1872f8fc116f51a7d139edd0fd2d0ef0c3598f17034f07ae5f418c6daf8612bef52be70c99438f846304a8df07e940b8872a03c2575f4e9add800ef6d55a39948613a200bf6fea8a85c6be72d3ae2e94c2870470fe1940e4152df6fbe8200a0102a6915b6c1940a405b57d4ae9400e100, 0x1d42dc0f0d077b718317efe39c59907cf4b9123dc092d85dabc505d71b63a824674d749e138db733dd9f6653d76fba9f71655ac8c9140de3e5aa4322f89ba0a878c830a9451b7d16e23a0b4ee678b0d4cedbfe1a5294ddf58504199c1f6ed9a427afc6ac72142f5ac1bd1ba0accec6d8521710dcc2f2068b8c333fc09f52c5281a1ada1c2e1e9f18256fe4a62f7e5bb3adb99e4533d8e41f14623d340810000c1619ff7914812ef8d8f5df5480384b16a87bdf52c1387e348488b85e60cc200410682c4d309e35064ab03b79e59201be0f7718faf256b5098400060053da80a852213e6d408a080012d01f6c0c40e11a7a62ad61c09c0c2002500ca91040408c, 0x3b62bec2e48412d22657c06b1239312a616347384746c19236318a898010082c2e4502490a14854add48ab19ab2392cb380d5a4cb260118a4fc60f6004220080088d35b9a580877cb8883964d01df1257ca43a01a5027247cd688f3f446223405291492aa20001a4a8b5c9fb0d631ac503855056691684962864ad70911882241389a5691c100130232acd12adacf200402f2c2e07c400926696588e47b22f0c36f6f5614410104985bda0a1c5577a2003d4e5067d3032f770760debd0caaa0040b0fbe73880a0124f0d52d2b8799de06e3658c3b1a47e7fabe5e12bc35a89e47ad5bd2ec0841821297210680e40418e500bb8e660021860cad2f16d1460a18c, 0x6d569883608a4192264df07012da29a8f25d057ef57e410a467d8a982d53b7a83b3068641d951c75947fc9c11abb905bb6cfb3ed1b02a284b3a38e4a322654080a02db83918cc03fd3971b8ce47080778fa692496449b3e2f1d680f96d38d8480694c8d44e8811842ca53f3420aeb605e42f536b78b761421ae53624c392062011097de1d5040a28be6dc986ab011a522bc0e2de17a4f663e6ba667bdab13f0062eb4120d2163cd03d2d6900084379a067e30e599091a0c326dc39b15c84ac0070e2eca70413250c038232b9e62746f0600373304756bd20b1a3eb19e346c56825472f3c81181c01800f8f7d1c01411c0d24adca01940c001a87f16c1a21a088, 0x589ac90d5d8f7293f71febe7850ba17671b7459925daa93f6737c41e4484d20c72a95078011591ed6ddf5d18aac450851937fd784954a07c76ff48cefaabf32016b81439e49fed0265d24640c5b8e3dcbed9ea1eeb8dc95f77821bf190adf4ec213a4efb72e01e2c022fc4718f4e1818d9a814fd1fd75037017d7325cad2c90819413f61fe1e9f39b97d6bb6a953f27368c0a57036adfce8c7e0fef89c02330c6061b846961336d0742dada0846b7a8e90829ec710146872e0341997a05aac0460f0d78c0a6e100c5cbdbbf9ae225d9f015fb37b4b5ec35ea3a9ed329089444022665151a08a1000ffa25f550e20c1902aa8c4452094106088806cc10820c004, 0x6d8967cb0387e2f85db0af92000a9094b9e82299d630882701fea67587b07dc4482aa3b243711491329764a566768c1203334535ab1bbfe2803e24133edc15e01e756104627dcbed4dc216541a15b678c975b41deea6f1a00a281ace945adbac72d92ad1571ea1aa7e6810488a09afd6da62037861d1f64172aad1395a6b13c850d1b308608e96499ad52284027e203129e99dea004de485c03a26c54fd2de0041fb792e70113ec158982f3171771a3e10326ad6b82690b080de146f7c828b840248fda351022031853d998277335f696521595039316b7733de093f9272a12458c42c0c400a08603bf202281260a19e5aedfdcde00618609af2d96d10602108, 0x6571b5440ef7dd1c168f426f3ae29a8ba39820b4a91346d52226598f8ab0e4402d4defe010e22626551826e35f97827f1d40c900c218010e0113a32d502bb9e8770868fb27776dd2f1f8dbcf36400655905fce4a03bf8627f5822dd19320f8805ba8287f751c19c3839d8be545c620ceea0f0aaf298ac55d5c19f3694f23e1ec4299e71a4cea9957b41a80a27d24ff8a0000d15234ad36f846301add42c0ce0458fb8a08346348ac11e5908dcf132068354307d4448eee51a4ce08339402a1ac0010d4e47313783dedbda6bf82134ce34c10a9835bc3fb52799e012dc8b16d2050b72833408208602d72bffc0c60401a78826cb140961860c0f29cfd0e406088]
def S_INNER_10 : List Nat := [0x29c38de252791e1e74827f59a1f3f327b1651dd4de2baf1d44b997befe53b3c45750a5ec5d1f9c41a067cd3ffa6ab21bbb4fbfc9b88b2a9866e4f7e121a0064069603643c49ba856c2ef84b4c5f8040751a29100b41402c8909097282f85ac682691ef9b59e021744a38267ae4a858d905e75681217020864fd2265485fb50e853ca8ef7b5f41e662477ef14c0ff2df9681030ac156552cf0194c493cec2fe0c2b9d3647b6754a6955c84fbf37736adfeb470f1fc11ca28162e829b81616298c52e8034e4d66c8bfcebd3d6b0958912d0e2838806f42d7dfc22ded1f693065e87087ab70a19e16617baf2d968260a08e70cb6917a19a16008187e1068840a088, 0xff2cacbe28a694a0ef73d7005c029e9f2cb77ccf544019a16b1a69aebc6bfa83fd138f317953cc8447d79e95a969012daef3ddd1b22080e3bc48ff078b65d880302df42900ceaeb21cf328f302000528726304964427f32e310003521eb714877b048269c0825095d7532206e40360af5af1dec7884f1ee9fd2c06c93406a201b816ffb0f040200364d6d922b521a696eaf7eca1784ca9c4782fe081c0230007ee1c4004096104468257fda471279d544405f5910a0046476b621c50214a00070c8c2802e930180068d69bdbeb046a9040bc9dac766d3d2f7e7ea10a99108e878f46b03a11816007faddf469c60c10a7084e868019216008b8520428660c008, 0x29be3a223778ba7c25c81409346342d969b35af66e75eea221bf91cb1b304e2c3f3216ca167aa00c138a80badea57e02cc55364ca1d097fc45591a2a077a1a20731d17d403e6aa284cfd0b89efddd15aecd3b705feb9fcd8ac3e0680934efda0005c4e327e7eb47749b0db54c0cffd488b8d48a800960607ac3a12559d026d241a1252961b7a882e0c824094d2006dda0599395e13ccacbb00262034010102081b0d3a4910f63c741cd0a0c63f055a91b8775383ad2b5ab08238105202100420020a022a2676a40e260f326d50ccc174022bb3f866f7ff5a9c560500010540200d80e84021001800ed275d3d0001000c25222920019a1820c1253db900210008, 0x34873dc1de727f0e30d8bd8bb3a8bb8464ff5f431d0d270768939e6df5534de4221dca454d1a296e483a2ba41b6c28c1c48cb4dd18e3399a4c11f4c1d1223ee01e82a3abf584cd6c7585a9593180f7aeed798f1dabd63dbf54808f2fa6d7af44513a250bf7f80075a1226b9f0b2aea814e500e1ffe82a400c7ffab8116bbf8c45182d6fdb1e29d7715206924c4f60df1872f8fc116f51a7d139edd0fd2d0ef0c3598f17034f07ae5f418c6daf8612bef52be70c99438f846304a8df07e940b8872a03c2575f4e9add800ef6d55a39948613a200bf6fea8a85c6be72d3ae2e94c2870470fe1940e4152df6fbe8200a0102a6915b6c1940a405b57d4ae9400e100, 0x1d42dc0f0d077b718317efe39c59907cf4b9123dc092d85dabc505d71b63a824674d749e138db733dd9f6653d76fba9f71655ac8c9140de3e5aa4322f89ba0a878c830a9451b7d16e23a0b4ee678b0d4cedbfe1a5294ddf58504199c1f6ed9a427afc6ac72142f5ac1bd1ba0accec6d8521710dcc2f2068b8c333fc09f52c5281a1ada1c2e1e9f18256fe4a62f7e5bb3adb99e4533d8e41f14623d340810000c1619ff7914812ef8d8f5df5480384b16a87bdf52c1387e348488b85e60cc200410682c4d309e35064ab03b79e59201be0f7718faf256b5098400060053da80a852213e6d408a080012d01f6c0c40e11a7a62ad61c09c0c2002500ca91040408c, 0x3b62bec2e48412d22657c06b1239312a616347384746c19236318a898010082c2e4502490a14854add48ab19ab2392cb380d5a4cb260118a4fc60f6004220080088d35b9a580877cb8883964d01df1257ca43a01a5027247cd688f3f446223405291492aa20001a4a8b5c9fb0d631ac503855056691684962864ad70911882241389a5691c100130232acd12adacf200402f2c2e07c400926696588e47b22f0c36f6f5614410104985bda0a1c5577a2003d4e5067d3032f770760debd0caaa0040b0fbe73880a0124f0d52d2b8799de06e3658c3b1a47e7fabe5e12bc35a89e47ad5bd2ec0841821297210680e40418e500bb8e660021860cad2f16d1460a18c, 0x6d569883608a4192264df07012da29a8f25d057ef57e410a467d8a982d53b7a83b3068641d951c75947fc9c11abb905bb6cfb3ed1b02a284b3a38e4a322654080a02db83918cc03fd3971b8ce47080778fa692496449b3e2f1d680f96d38d8480694c8d44e8811842ca53f3420aeb605e42f536b78b761421ae53624c392062011097de1d5040a28be6dc986ab011a522bc0e2de17a4f663e6ba667bdab13f0062eb4120d2163cd03d2d6900084379a067e30e599091a0c326dc39b15c84ac0070e2eca70413250c038232b9e62746f0600373304756bd20b1a3eb19e346c56825472f3c81181c01800f8f7d1c01411c0d24adca01940c001a87f16c1a21a088, 0x589ac90d5d8f7293f71febe7850ba17671b7459925daa93f6737c41e4484d20c72a95078011591ed6ddf5d18aac450851937fd784954a07c76ff48cefaabf32016b81439e49fed0265d24640c5b8e3dcbed9ea1eeb8dc95f77821bf190adf4ec213a4efb72e01e2c022fc4718f4e1818d9a814fd1fd75037017d7325cad2c90819413f61fe1e9f39b97d6bb6a953f27368c0a57036adfce8c7e0fef89c02330c6061b846961336d0742dada0846b7a8e90829ec710146872e0341997a05aac0460f0d78c0a6e100c5cbdbbf9ae225d9f015fb37b4b5ec35ea3a9ed329089444022665151a08a1000ffa25f550e20c1902aa8c4452094106088806cc10820c004, 0x6d8967cb0387e2f85db0af92000a9094b9e82299d630882701fea67587b07dc4482aa3b243711491329764a566768c1203334535ab1bbfe2803e24133edc15e01e756104627dcbed4dc216541a15b678c975b41deea6f1a00a281ace945adbac72d92ad1571ea1aa7e6810488a09afd6da62037861d1f64172aad1395a6b13c850d1b308608e96499ad52284027e203129e99dea004de485c03a26c54fd2de0041fb792e70113ec158982f3171771a3e10326ad6b82690b080de146f7c828b840248fda351022031853d998277335f696521595039316b7733de093f9272a12458c42c0c400a08603bf202281260a19e5aedfdcde00618609af2d96d10602108, 0x6571b5440ef7dd1c168f426f3ae29a8ba39820b4a91346d52226598f8ab0e4402d4defe010e22626551826e35f97827f1d40c900c218010e0113a32d502bb9e8770868fb27776dd2f1f8dbcf36400655905fce4a03bf8627f5822dd19320f8805ba8287f751c19c3839d8be545c620ceea0f0aaf298ac55d5c19f3694f23e1ec4299e71a4cea9957b41a80a27d24ff8a0000d15234ad36f846301add42c0ce0458fb8a08346348ac11e5908dcf132068354307d4448eee51a4ce08339402a1ac0010d4e47313783dedbda6bf82134ce34c10a9835bc3fb52799e012dc8b16d2050b72833408208602d72bffc0c60401a78826cb140961860c0f29cfd0e406088]
def S_OUTER : List Nat := [0x6ce2b14303e98d8fdcaf1260b152239be18c17c8cde88fb50e7bb187bed7fa681998b2854c0b38d5a3655da8523c363cfdcb3ea0501423e88b656a5bac8989401d6adec41119a0569a57ad33d445028315d21200f3db1d72d3aaa34f3f7a2ba87c03eaf3850a9e79116f2f6de5e6590807f70cc2bf2fb4efd414c4a4cd6979cc58cb25964fee824fa4cfcf1269097fca6e7f32973709183ad61a21dc5fd2df001fe80d27a2f14c6d212d79c07e4379a8eb89f41f45080657f0fe342f58ceaf8c3200ebe97f8079a392b0e6bdbd8104c74a068219d7eeac85bfca0b1ba36bad8c0a16565e41121e40845f7def8c20618020c3d0f1c1980e2050d7f86f9c202104, 0x2f116accf1f514a46e68cb1f23bb0a98fcdd288cbd3f2e28187cef59b235a1a466ee3bfc5cf9b896a52d56d8ef0c685ba725e37d80ba8f7ca14795342f6a0e08142d0f13a2f98bfa8d4fc67bebed267f45f061072bb0e46a5aec9db372047ee000540f36106424dff37aa49f83e1c256b7d20c31cc41773922c03de80c0835081bdb6be51f7e82273855a290c4d3c5e1a94050a502f876f6f2b0430c4fb22c00746f793e82714865c5803fba09141af56329af19388e6ce584fc8da5d2c8a60c40d8fa8726f64c8015bd8d8462795d2864268bc1ac0d47f263b5e42dea5b896472d1bd2e811e0600bfad30838240810e5009b8f5210212408b278dc69460a18c, 0x2157ecebe41cb693c75d0dfd89a2792aaf7767bbf0fd5968ebef56c093957bcc5a8efeb700ff32fe3685db4a73992e3716ae716dd0261a0dfddbee45a8d1cd486067e517b26810e80672e621cc7084dd59a034551870ef50af5034b4ca76796c2853af36ab928ed983a582ee88c553d719bd5c40e37d30f07aef7a8d15f9a2e459c28c658e840a5026ff6f923dfebbe36a7fbda3354026a4b4ac41928860f108269b7647600648e5c1edafbd88563ae4bdcdd6952d3e22a7763809dca85a2da840b0160e5987f837a70d7d7fbc1199ae473c5a48fbe3f35b4871ec34593828e07a153962e0041861fbf0bded0e40c10e520ba8d6609c1840d2f061380660808c, 0x44e2bce1ac8f4593ef759b7c1c3979609fcd0f3091ecd9edab2b7656d542fae87e53fe2a00668260f59aad1290056a157f8e77fc51a43a0330983dfd99dbe8c06c6aa19133f1706e6228cf01d868c2d548a88749417b39724552145bceebdb287042aa416b143ecf52fdcb758b8a509d68325ac48b67c114c129aee55663a0cc5ad1bd0856980871a41a6ba6a976fbf146c9ef1734c1c006f746bbeb0070d200417b8b2e308568f4d56de654fc5b399cb50fffd704aca2d1629e0c57c4deaf8c1258fc8f490bf9a581b0afbd9e969e9e047d0abb6bf2a5802dc80b30827eac0c5f16165e200a1a41d282afef9e41c0165d2e141f00940a604080696b9e610104]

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

private theorem baseQ_eq_4 : evalListXor B_OUTER.reverse 4 PART_900 = 0x457a211000 := by decide
private theorem baseS_eq_4 : evalListXor S_OUTER.reverse 4 PART_SYN_900 = 0x95b44edfc012b000a780290894050034e6260892514b04ae457b26bbbc045642d0ad0b000fa0e3c1768a44d70a2ac234bf933a51063099ff647643108ee7fc8175aad6d9277b4e94058002519e01705f77aea5366f2f10f645421b36308a6447ad4210669e285d91e58260a4886738e178a4dc8688be414ced1f24814eb6ce84b82887f868a89412490403010a5c9ca8640bcee03d02c3ea2a6622c8463e2087b937850b29710bd111082f9760302e06557270b502f30f106a68dd6a004a7a452920666716384bda33282c626a78770492222f039051d884631e1047924646c25476b30c0161660805ac0139001011c2f05bce9600402200af039138a018188 := by decide
private theorem chunk_4_0 : checkChunk [1126, 1468, 1590, 1873, 2069] S_INNER_10 0 0x95b44edfc012b000a780290894050034e6260892514b04ae457b26bbbc045642d0ad0b000fa0e3c1768a44d70a2ac234bf933a51063099ff647643108ee7fc8175aad6d9277b4e94058002519e01705f77aea5366f2f10f645421b36308a6447ad4210669e285d91e58260a4886738e178a4dc8688be414ced1f24814eb6ce84b82887f868a89412490403010a5c9ca8640bcee03d02c3ea2a6622c8463e2087b937850b29710bd111082f9760302e06557270b502f30f106a68dd6a004a7a452920666716384bda33282c626a78770492222f039051d884631e1047924646c25476b30c0161660805ac0139001011c2f05bce9600402200af039138a018188 = true := by decide
private theorem chunk_4_1 : checkChunk [1126, 1468, 1590, 1873, 2069] S_INNER_10 1 0x3c8665aa8c764e9419257da62f50da6d916a5857d9331e4faf8d6edf2e5224a445516af35d642ba9caf0000848501ef9ece955809ae023097ff8173c55b8600011c7fe4552607110af8df0f8f475110ea2fe131cceef9462cf3cbb81a92c28247924c7a3ac0a80201b57244ec0e3abd95fd7168cfdfa9446b40bb5c193589c040208cc92296a941611bae03279f7362987069b5914152c0016263d9f111000080c99f97182e45a8160bde4c9cf64736ef23d83dc3d36b2c432ba884064ce0c2830203e0f1696ed9230007f7bc0a19b8d43149292decba188dc1e06207acb800802e1566d41140e2196dd7fef9e20c004028f409e41960a404a75493a90204084 = true := by decide
private theorem chunk_4_2 : checkChunk [1126, 1468, 1590, 1873, 2069] S_INNER_10 2 0x6adb13c09c6ca73455459db0b45b82ef4e766a353f0c6e2f73b387e59c33dea03157456d58e5b4abf18d62d7adfbaa01625b770432a9359629ae570aa5463a88673d49e9676e86eb2ea2bd15cfed568c16ae0955fd3d3e5fef3e83430b7a0f2c06c68afdace811618da54d89e1e1e803826d19240b2056c0b017261c4598fe0010c0080aec741f1fa26f66227d5357e9ed1f803c1295089a060a3afe8d031304580d8616c6f65efd4075cd6c822708ceaeb17605681b32d2560cbc122812a6280022144e28634c046c8fedbddac84c9c091a433b4367c752565a0934180000840804c04020800001fba2fdc50c00c00422031032209c146090a0011102000100 = true := by decide
private theorem chunk_4_3 : checkChunk [1126, 1468, 1590, 1873, 2069] S_INNER_10 3 0x5f063287ec1bc2a04618e286124b0881917e52ebc32bc02a38695b5109a1bf60590cff2e057b913e2c15c692950918dbc54b1121b82a1f00a0112407f810254061a01ac1a7794312c1774dc822785087432af01a55205b3244561971c15e814c05366c586900149888aa4fcd69843054ca3042609e512692cacd6195c22b0eec594a4ce7439402489745c6201401a80aec59a78b055008a4b28a654d1870f1042f070737f68514c131d8ab5c3b40794039dbd2d20502b0e76210b984ecd80da462902c274f96252bffbd10003cce5061032cf359a4a97b52cc75ee101befe4e02fa2fd1da1821840ed2542390221011c0f89ec45010e1c00d02571381821c00c = true := by decide
theorem chunk_4 : checkChunk [1126, 1468, 1590, 1873, 2069] S_INNER 0 0x95b44edfc012b000a780290894050034e6260892514b04ae457b26bbbc045642d0ad0b000fa0e3c1768a44d70a2ac234bf933a51063099ff647643108ee7fc8175aad6d9277b4e94058002519e01705f77aea5366f2f10f645421b36308a6447ad4210669e285d91e58260a4886738e178a4dc8688be414ced1f24814eb6ce84b82887f868a89412490403010a5c9ca8640bcee03d02c3ea2a6622c8463e2087b937850b29710bd111082f9760302e06557270b502f30f106a68dd6a004a7a452920666716384bda33282c626a78770492222f039051d884631e1047924646c25476b30c0161660805ac0139001011c2f05bce9600402200af039138a018188 = true := by
  have hx0 : (0x95b44edfc012b000a780290894050034e6260892514b04ae457b26bbbc045642d0ad0b000fa0e3c1768a44d70a2ac234bf933a51063099ff647643108ee7fc8175aad6d9277b4e94058002519e01705f77aea5366f2f10f645421b36308a6447ad4210669e285d91e58260a4886738e178a4dc8688be414ced1f24814eb6ce84b82887f868a89412490403010a5c9ca8640bcee03d02c3ea2a6622c8463e2087b937850b29710bd111082f9760302e06557270b502f30f106a68dd6a004a7a452920666716384bda33282c626a78770492222f039051d884631e1047924646c25476b30c0161660805ac0139001011c2f05bce9600402200af039138a018188 ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x6adb13c09c6ca73455459db0b45b82ef4e766a353f0c6e2f73b387e59c33dea03157456d58e5b4abf18d62d7adfbaa01625b770432a9359629ae570aa5463a88673d49e9676e86eb2ea2bd15cfed568c16ae0955fd3d3e5fef3e83430b7a0f2c06c68afdace811618da54d89e1e1e803826d19240b2056c0b017261c4598fe0010c0080aec741f1fa26f66227d5357e9ed1f803c1295089a060a3afe8d031304580d8616c6f65efd4075cd6c822708ceaeb17605681b32d2560cbc122812a6280022144e28634c046c8fedbddac84c9c091a433b4367c752565a0934180000840804c04020800001fba2fdc50c00c00422031032209c146090a0011102000100 := by decide
  have hx1 : (0x95b44edfc012b000a780290894050034e6260892514b04ae457b26bbbc045642d0ad0b000fa0e3c1768a44d70a2ac234bf933a51063099ff647643108ee7fc8175aad6d9277b4e94058002519e01705f77aea5366f2f10f645421b36308a6447ad4210669e285d91e58260a4886738e178a4dc8688be414ced1f24814eb6ce84b82887f868a89412490403010a5c9ca8640bcee03d02c3ea2a6622c8463e2087b937850b29710bd111082f9760302e06557270b502f30f106a68dd6a004a7a452920666716384bda33282c626a78770492222f039051d884631e1047924646c25476b30c0161660805ac0139001011c2f05bce9600402200af039138a018188 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x3c8665aa8c764e9419257da62f50da6d916a5857d9331e4faf8d6edf2e5224a445516af35d642ba9caf0000848501ef9ece955809ae023097ff8173c55b8600011c7fe4552607110af8df0f8f475110ea2fe131cceef9462cf3cbb81a92c28247924c7a3ac0a80201b57244ec0e3abd95fd7168cfdfa9446b40bb5c193589c040208cc92296a941611bae03279f7362987069b5914152c0016263d9f111000080c99f97182e45a8160bde4c9cf64736ef23d83dc3d36b2c432ba884064ce0c2830203e0f1696ed9230007f7bc0a19b8d43149292decba188dc1e06207acb800802e1566d41140e2196dd7fef9e20c004028f409e41960a404a75493a90204084 := by decide
  have hx2 : (0x6adb13c09c6ca73455459db0b45b82ef4e766a353f0c6e2f73b387e59c33dea03157456d58e5b4abf18d62d7adfbaa01625b770432a9359629ae570aa5463a88673d49e9676e86eb2ea2bd15cfed568c16ae0955fd3d3e5fef3e83430b7a0f2c06c68afdace811618da54d89e1e1e803826d19240b2056c0b017261c4598fe0010c0080aec741f1fa26f66227d5357e9ed1f803c1295089a060a3afe8d031304580d8616c6f65efd4075cd6c822708ceaeb17605681b32d2560cbc122812a6280022144e28634c046c8fedbddac84c9c091a433b4367c752565a0934180000840804c04020800001fba2fdc50c00c00422031032209c146090a0011102000100 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x5f063287ec1bc2a04618e286124b0881917e52ebc32bc02a38695b5109a1bf60590cff2e057b913e2c15c692950918dbc54b1121b82a1f00a0112407f810254061a01ac1a7794312c1774dc822785087432af01a55205b3244561971c15e814c05366c586900149888aa4fcd69843054ca3042609e512692cacd6195c22b0eec594a4ce7439402489745c6201401a80aec59a78b055008a4b28a654d1870f1042f070737f68514c131d8ab5c3b40794039dbd2d20502b0e76210b984ecd80da462902c274f96252bffbd10003cce5061032cf359a4a97b52cc75ee101befe4e02fa2fd1da1821840ed2542390221011c0f89ec45010e1c00d02571381821c00c := by decide
  have h01 : checkChunk [1126, 1468, 1590, 1873, 2069] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x95b44edfc012b000a780290894050034e6260892514b04ae457b26bbbc045642d0ad0b000fa0e3c1768a44d70a2ac234bf933a51063099ff647643108ee7fc8175aad6d9277b4e94058002519e01705f77aea5366f2f10f645421b36308a6447ad4210669e285d91e58260a4886738e178a4dc8688be414ced1f24814eb6ce84b82887f868a89412490403010a5c9ca8640bcee03d02c3ea2a6622c8463e2087b937850b29710bd111082f9760302e06557270b502f30f106a68dd6a004a7a452920666716384bda33282c626a78770492222f039051d884631e1047924646c25476b30c0161660805ac0139001011c2f05bce9600402200af039138a018188 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_4_0, by rw [hx1]; exact chunk_4_1⟩
  have h23 : checkChunk [1126, 1468, 1590, 1873, 2069] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x6adb13c09c6ca73455459db0b45b82ef4e766a353f0c6e2f73b387e59c33dea03157456d58e5b4abf18d62d7adfbaa01625b770432a9359629ae570aa5463a88673d49e9676e86eb2ea2bd15cfed568c16ae0955fd3d3e5fef3e83430b7a0f2c06c68afdace811618da54d89e1e1e803826d19240b2056c0b017261c4598fe0010c0080aec741f1fa26f66227d5357e9ed1f803c1295089a060a3afe8d031304580d8616c6f65efd4075cd6c822708ceaeb17605681b32d2560cbc122812a6280022144e28634c046c8fedbddac84c9c091a433b4367c752565a0934180000840804c04020800001fba2fdc50c00c00422031032209c146090a0011102000100 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_4_2, by rw [hx2]; exact chunk_4_3⟩
  change checkChunk [1126, 1468, 1590, 1873, 2069] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x95b44edfc012b000a780290894050034e6260892514b04ae457b26bbbc045642d0ad0b000fa0e3c1768a44d70a2ac234bf933a51063099ff647643108ee7fc8175aad6d9277b4e94058002519e01705f77aea5366f2f10f645421b36308a6447ad4210669e285d91e58260a4886738e178a4dc8688be414ced1f24814eb6ce84b82887f868a89412490403010a5c9ca8640bcee03d02c3ea2a6622c8463e2087b937850b29710bd111082f9760302e06557270b502f30f106a68dd6a004a7a452920666716384bda33282c626a78770492222f039051d884631e1047924646c25476b30c0161660805ac0139001011c2f05bce9600402200af039138a018188 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_4_hit_0_q : evalListXor B_INNER 1126 0x457a211000 = 0xb84a591e62 := by decide
private theorem chunk_4_hit_0_a : checkWit900 0xb84a591e62 false 0 [0, 1, 3, 4, 9, 13, 17, 57, 20, 56] [] = true := by decide
private theorem chunk_4_hit_0_b : checkWit900 (sig900Inv 0xb84a591e62) false 0 [0, 2, 5, 18, 33, 61, 41] [] = true := by decide
private theorem chunk_4_hit_1_q : evalListXor B_INNER 1468 0x457a211000 = 0x9acdd11bda := by decide
private theorem chunk_4_hit_1_a : checkWit900 0x9acdd11bda true 74 [0, 4, 6, 34, 7, 9, 25, 84, 82, 77, 52, 68, 15, 43] [6, 8, 9, 10, 13, 15, 30, 35, 36, 38, 39, 49, 50, 51, 52, 53, 54, 59, 60, 62, 63, 64, 65, 66, 68, 77, 79, 82, 87, 88, 89, 91, 93, 96, 109, 110, 111, 114, 118, 119, 120, 129, 132] = true := by decide
private theorem chunk_4_hit_1_b : checkWit900 (sig900Inv 0x9acdd11bda) true 90 [0, 2, 3, 29, 5, 18, 26, 47, 50, 33, 40, 14, 41, 31] [4, 5, 6, 8, 10, 11, 20, 21, 22, 24, 27, 28, 33, 38, 40, 41, 50, 53, 56, 63, 66, 70, 78, 79, 81, 86, 92, 93, 94, 96, 97, 98, 108, 109, 111, 113, 114, 115, 123, 128, 135, 137, 141] = true := by decide
private theorem chunk_4_hit_2_q : evalListXor B_INNER 1590 0x457a211000 = 0xdfb4651ec6 := by decide
private theorem chunk_4_hit_2_a : checkWit900 0xdfb4651ec6 false 0 [0, 1, 3, 4, 5, 13, 17, 51, 68, 34] [] = true := by decide
private theorem chunk_4_hit_2_b : checkWit900 (sig900Inv 0xdfb4651ec6) false 0 [0, 2, 5, 18, 33, 61, 41] [] = true := by decide
private theorem chunk_4_hit_3_q : evalListXor B_INNER 1873 0x457a211000 = 0xc25df928ae := by decide
private theorem chunk_4_hit_3_a : checkWit900 0xc25df928ae true 33 [0, 1, 2, 10, 5, 29, 37, 78, 32, 39, 77, 41, 68, 58, 73] [7, 16, 17, 18, 19, 22, 23, 28, 29, 32, 40, 42, 44, 49, 50, 52, 62, 70, 71, 72, 76, 77, 82, 83, 84, 85, 86, 87, 88, 89, 99, 113, 115, 116, 119, 121, 123, 130, 131, 135, 141, 147, 152] = true := by decide
private theorem chunk_4_hit_3_b : checkWit900 (sig900Inv 0xc25df928ae) true 57 [0, 1, 5, 38, 6, 34, 61, 82, 16, 43, 29, 73, 84, 33] [2, 3, 4, 5, 14, 15, 26, 27, 30, 31, 32, 38, 40, 43, 46, 52, 57, 59, 63, 66, 72, 73, 76, 77, 79, 84, 85, 88, 89, 94, 95, 104, 108, 113, 116, 122, 124, 129, 134, 135, 136, 137, 138] = true := by decide
private theorem chunk_4_hit_4_q : evalListXor B_INNER 2069 0x457a211000 = 0x73de713a81 := by decide
private theorem chunk_4_hit_4_a : checkWit900 0x73de713a81 true 201 [0, 1, 2, 10, 3, 17, 18, 70, 24, 19, 69, 41, 42, 61] [7, 8, 9, 11, 19, 21, 22, 23, 26, 27, 39, 44, 45, 46, 52, 53, 55, 57, 67, 68, 69, 70, 71, 73, 74, 75, 81, 88, 89, 90, 91, 93, 96, 115, 116, 120, 121, 122, 123, 125, 127, 132, 133] = true := by decide
private theorem chunk_4_hit_4_b : checkWit900 (sig900Inv 0x73de713a81) true 115 [0, 1, 5, 23, 8, 18, 79, 21, 37, 77, 9, 12, 29, 35, 52, 63] [2, 3, 6, 10, 13, 22, 23, 24, 26, 27, 31, 32, 38, 39, 40, 54, 59, 60, 66, 70, 71, 74, 75, 87, 91, 94, 95, 100, 102, 104, 105, 113, 116, 117, 122, 123, 126, 128, 134, 135, 140, 142, 143] = true := by decide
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
  have hqeq : evalSliceQ ((4 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x457a211000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 4 = 4 from rfl, baseQ_eq_4]
  have hseq : evalSliceS ((4 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x95b44edfc012b000a780290894050034e6260892514b04ae457b26bbbc045642d0ad0b000fa0e3c1768a44d70a2ac234bf933a51063099ff647643108ee7fc8175aad6d9277b4e94058002519e01705f77aea5366f2f10f645421b36308a6447ad4210669e285d91e58260a4886738e178a4dc8688be414ced1f24814eb6ce84b82887f868a89412490403010a5c9ca8640bcee03d02c3ea2a6622c8463e2087b937850b29710bd111082f9760302e06557270b502f30f106a68dd6a004a7a452920666716384bda33282c626a78770492222f039051d884631e1047924646c25476b30c0161660805ac0139001011c2f05bce9600402200af039138a018188 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 4 = 4 from rfl, baseS_eq_4]
  have hcc := checkChunk_spec [1126, 1468, 1590, 1873, 2069] S_INNER 0 0x95b44edfc012b000a780290894050034e6260892514b04ae457b26bbbc045642d0ad0b000fa0e3c1768a44d70a2ac234bf933a51063099ff647643108ee7fc8175aad6d9277b4e94058002519e01705f77aea5366f2f10f645421b36308a6447ad4210669e285d91e58260a4886738e178a4dc8688be414ced1f24814eb6ce84b82887f868a89412490403010a5c9ca8640bcee03d02c3ea2a6622c8463e2087b937850b29710bd111082f9760302e06557270b502f30f106a68dd6a004a7a452920666716384bda33282c626a78770492222f039051d884631e1047924646c25476b30c0161660805ac0139001011c2f05bce9600402200af039138a018188 chunk_4 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((4 <<< 12) ||| idx12)) (evalSliceS ((4 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([1126, 1468, 1590, 1873, 2069] : List Nat) := by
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
    · rw [hqeq, chunk_4_hit_4_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_4_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_4_b α hα

private theorem baseQ_eq_5 : evalListXor B_OUTER.reverse 5 PART_900 = 0x526aad5000 := by decide
private theorem baseS_eq_5 : evalListXor S_OUTER.reverse 5 PART_SYN_900 = 0x65b9f5aeffe8a68fd6d710f038127398afee7741e8fc3fffea2c03ec0517bf0c349262354cf136e9b40df9e5229e9a1fb6320d0540772a777d220e6aa467f6880a3073a9836e14bfda0fad16cda51586e2a8f8539529ec7db7fe82fc5c728dec06d7cbf5ece81ba00f370967ad602a86107d410ad7a450fb1ac536ecd98215241349ade9c9640b0e805f8f2279acb600e83f8e7934d9340474bc43f0dbb13d08647b757710665cd0303dfb3908407b488eded314152736a6f658b9f9f8ca08286092ed8f0ee3fd1e3182647b9b2683b70324a0e9eeebb10df9fbea1fda4fc9e02f513d6e810408200405bdfc1c21609c0fc66c18a19c0c005a27c17c1621a08c := by decide
private theorem chunk_5_0 : checkChunk [464, 637, 711, 1565, 2110, 2393, 3385, 3732] S_INNER_10 0 0x65b9f5aeffe8a68fd6d710f038127398afee7741e8fc3fffea2c03ec0517bf0c349262354cf136e9b40df9e5229e9a1fb6320d0540772a777d220e6aa467f6880a3073a9836e14bfda0fad16cda51586e2a8f8539529ec7db7fe82fc5c728dec06d7cbf5ece81ba00f370967ad602a86107d410ad7a450fb1ac536ecd98215241349ade9c9640b0e805f8f2279acb600e83f8e7934d9340474bc43f0dbb13d08647b757710665cd0303dfb3908407b488eded314152736a6f658b9f9f8ca08286092ed8f0ee3fd1e3182647b9b2683b70324a0e9eeebb10df9fbea1fda4fc9e02f513d6e810408200405bdfc1c21609c0fc66c18a19c0c005a27c17c1621a08c = true := by decide
private theorem chunk_5_1 : checkChunk [464, 637, 711, 1565, 2110, 2393, 3385, 3732] S_INNER_10 1 0x5064d4e98f9fc31bc58a6fc69e02f9f670e64f9f14db91faa1f6df589085decc5cc9d876116f137c69955da01a6c28c511226b20caf400e1f49d7d67f931e9400cad20814379d14635da5dcb2030138db72c011c3d3489101c9618ce9656038c05272d5029001e590a380b232505f2d158201a4e42d520a9601f71655e31e5c85ac3e90466841659b5752f2010fe49e3e979a9ce231c343ac03c1c434ec2df081371f456201516ec41909d09b1270ac619b477c3783eb493c244bc6f3c00a3a40220d5e669169431a2b099c67d209f4a0912108b09250d0d63d40d3bd9a02d8408f7003300061061128202001200a184224c906f800e04601aa2b1550c006180 = true := by decide
private theorem chunk_5_2 : checkChunk [464, 637, 711, 1565, 2110, 2393, 3385, 3732] S_INNER_10 2 0x639a2839f852abb89ea8fd00509a174affa7dfdf2e4e19a7dc8366222e424c828cff7e814ee8c7e52e83f7fffc79c3d9f9049a462bd167ea2cb3d5109cfb3c87a57972d767726bdb4f510261ba8540f037c1b550ee6232d3c94200c340024847ac5600e29e28f189cca62e40407b10b859a15e6b40fe22f6403e2b888f187cc480b2d9ca39a9d5006a0a930145a28238360b2ab259c10a0d0101b22d2d1cc0447e58b31640712906158b4acfc6471664538821a2d133485a6f2883d70dc09a43222ffa757e335a7fe3f0b006749485b431cc12294896bd7e990022fbb6bad080212961e61921e417ffd802a8020a18402c0c0c3e1041a40c077f97e9e202004 = true := by decide
private theorem chunk_5_3 : checkChunk [464, 637, 711, 1565, 2110, 2393, 3385, 3732] S_INNER_10 3 0x33e483c4eff24f2f9ab7f0e6a3192b1a70f245230ec34f9f3612ead6b776450840944dab4970a9eb8f709b3ac7352ee738802f81e83e3ce82b744e5c5499ac007ccac405b660e3445b20e0fbf63d520456f8e21aa6fb464097fcba3efe24aae4793586abec0a8ae199c560a08c62695ccdc74ea2217e927d1ed9a5310f427720018169710c7a8007338a09327d08d7c08226951c3259109e6490449147a22e0430ef0a10547458ac10f5d29c450300e8d25226cd400ab6b092ee8dabb416a2285090c7ce30165c886d0df6bd814f54a6492a71407347d7d773bfe50bb884496c25b4ab43e0900600697a3fd68e01609c2f4a3cb4c096122080f289578401e108 = true := by decide
theorem chunk_5 : checkChunk [464, 637, 711, 1565, 2110, 2393, 3385, 3732] S_INNER 0 0x65b9f5aeffe8a68fd6d710f038127398afee7741e8fc3fffea2c03ec0517bf0c349262354cf136e9b40df9e5229e9a1fb6320d0540772a777d220e6aa467f6880a3073a9836e14bfda0fad16cda51586e2a8f8539529ec7db7fe82fc5c728dec06d7cbf5ece81ba00f370967ad602a86107d410ad7a450fb1ac536ecd98215241349ade9c9640b0e805f8f2279acb600e83f8e7934d9340474bc43f0dbb13d08647b757710665cd0303dfb3908407b488eded314152736a6f658b9f9f8ca08286092ed8f0ee3fd1e3182647b9b2683b70324a0e9eeebb10df9fbea1fda4fc9e02f513d6e810408200405bdfc1c21609c0fc66c18a19c0c005a27c17c1621a08c = true := by
  have hx0 : (0x65b9f5aeffe8a68fd6d710f038127398afee7741e8fc3fffea2c03ec0517bf0c349262354cf136e9b40df9e5229e9a1fb6320d0540772a777d220e6aa467f6880a3073a9836e14bfda0fad16cda51586e2a8f8539529ec7db7fe82fc5c728dec06d7cbf5ece81ba00f370967ad602a86107d410ad7a450fb1ac536ecd98215241349ade9c9640b0e805f8f2279acb600e83f8e7934d9340474bc43f0dbb13d08647b757710665cd0303dfb3908407b488eded314152736a6f658b9f9f8ca08286092ed8f0ee3fd1e3182647b9b2683b70324a0e9eeebb10df9fbea1fda4fc9e02f513d6e810408200405bdfc1c21609c0fc66c18a19c0c005a27c17c1621a08c ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x639a2839f852abb89ea8fd00509a174affa7dfdf2e4e19a7dc8366222e424c828cff7e814ee8c7e52e83f7fffc79c3d9f9049a462bd167ea2cb3d5109cfb3c87a57972d767726bdb4f510261ba8540f037c1b550ee6232d3c94200c340024847ac5600e29e28f189cca62e40407b10b859a15e6b40fe22f6403e2b888f187cc480b2d9ca39a9d5006a0a930145a28238360b2ab259c10a0d0101b22d2d1cc0447e58b31640712906158b4acfc6471664538821a2d133485a6f2883d70dc09a43222ffa757e335a7fe3f0b006749485b431cc12294896bd7e990022fbb6bad080212961e61921e417ffd802a8020a18402c0c0c3e1041a40c077f97e9e202004 := by decide
  have hx1 : (0x65b9f5aeffe8a68fd6d710f038127398afee7741e8fc3fffea2c03ec0517bf0c349262354cf136e9b40df9e5229e9a1fb6320d0540772a777d220e6aa467f6880a3073a9836e14bfda0fad16cda51586e2a8f8539529ec7db7fe82fc5c728dec06d7cbf5ece81ba00f370967ad602a86107d410ad7a450fb1ac536ecd98215241349ade9c9640b0e805f8f2279acb600e83f8e7934d9340474bc43f0dbb13d08647b757710665cd0303dfb3908407b488eded314152736a6f658b9f9f8ca08286092ed8f0ee3fd1e3182647b9b2683b70324a0e9eeebb10df9fbea1fda4fc9e02f513d6e810408200405bdfc1c21609c0fc66c18a19c0c005a27c17c1621a08c ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x5064d4e98f9fc31bc58a6fc69e02f9f670e64f9f14db91faa1f6df589085decc5cc9d876116f137c69955da01a6c28c511226b20caf400e1f49d7d67f931e9400cad20814379d14635da5dcb2030138db72c011c3d3489101c9618ce9656038c05272d5029001e590a380b232505f2d158201a4e42d520a9601f71655e31e5c85ac3e90466841659b5752f2010fe49e3e979a9ce231c343ac03c1c434ec2df081371f456201516ec41909d09b1270ac619b477c3783eb493c244bc6f3c00a3a40220d5e669169431a2b099c67d209f4a0912108b09250d0d63d40d3bd9a02d8408f7003300061061128202001200a184224c906f800e04601aa2b1550c006180 := by decide
  have hx2 : (0x639a2839f852abb89ea8fd00509a174affa7dfdf2e4e19a7dc8366222e424c828cff7e814ee8c7e52e83f7fffc79c3d9f9049a462bd167ea2cb3d5109cfb3c87a57972d767726bdb4f510261ba8540f037c1b550ee6232d3c94200c340024847ac5600e29e28f189cca62e40407b10b859a15e6b40fe22f6403e2b888f187cc480b2d9ca39a9d5006a0a930145a28238360b2ab259c10a0d0101b22d2d1cc0447e58b31640712906158b4acfc6471664538821a2d133485a6f2883d70dc09a43222ffa757e335a7fe3f0b006749485b431cc12294896bd7e990022fbb6bad080212961e61921e417ffd802a8020a18402c0c0c3e1041a40c077f97e9e202004 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x33e483c4eff24f2f9ab7f0e6a3192b1a70f245230ec34f9f3612ead6b776450840944dab4970a9eb8f709b3ac7352ee738802f81e83e3ce82b744e5c5499ac007ccac405b660e3445b20e0fbf63d520456f8e21aa6fb464097fcba3efe24aae4793586abec0a8ae199c560a08c62695ccdc74ea2217e927d1ed9a5310f427720018169710c7a8007338a09327d08d7c08226951c3259109e6490449147a22e0430ef0a10547458ac10f5d29c450300e8d25226cd400ab6b092ee8dabb416a2285090c7ce30165c886d0df6bd814f54a6492a71407347d7d773bfe50bb884496c25b4ab43e0900600697a3fd68e01609c2f4a3cb4c096122080f289578401e108 := by decide
  have h01 : checkChunk [464, 637, 711, 1565, 2110, 2393, 3385, 3732] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x65b9f5aeffe8a68fd6d710f038127398afee7741e8fc3fffea2c03ec0517bf0c349262354cf136e9b40df9e5229e9a1fb6320d0540772a777d220e6aa467f6880a3073a9836e14bfda0fad16cda51586e2a8f8539529ec7db7fe82fc5c728dec06d7cbf5ece81ba00f370967ad602a86107d410ad7a450fb1ac536ecd98215241349ade9c9640b0e805f8f2279acb600e83f8e7934d9340474bc43f0dbb13d08647b757710665cd0303dfb3908407b488eded314152736a6f658b9f9f8ca08286092ed8f0ee3fd1e3182647b9b2683b70324a0e9eeebb10df9fbea1fda4fc9e02f513d6e810408200405bdfc1c21609c0fc66c18a19c0c005a27c17c1621a08c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_5_0, by rw [hx1]; exact chunk_5_1⟩
  have h23 : checkChunk [464, 637, 711, 1565, 2110, 2393, 3385, 3732] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x639a2839f852abb89ea8fd00509a174affa7dfdf2e4e19a7dc8366222e424c828cff7e814ee8c7e52e83f7fffc79c3d9f9049a462bd167ea2cb3d5109cfb3c87a57972d767726bdb4f510261ba8540f037c1b550ee6232d3c94200c340024847ac5600e29e28f189cca62e40407b10b859a15e6b40fe22f6403e2b888f187cc480b2d9ca39a9d5006a0a930145a28238360b2ab259c10a0d0101b22d2d1cc0447e58b31640712906158b4acfc6471664538821a2d133485a6f2883d70dc09a43222ffa757e335a7fe3f0b006749485b431cc12294896bd7e990022fbb6bad080212961e61921e417ffd802a8020a18402c0c0c3e1041a40c077f97e9e202004 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_5_2, by rw [hx2]; exact chunk_5_3⟩
  change checkChunk [464, 637, 711, 1565, 2110, 2393, 3385, 3732] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x65b9f5aeffe8a68fd6d710f038127398afee7741e8fc3fffea2c03ec0517bf0c349262354cf136e9b40df9e5229e9a1fb6320d0540772a777d220e6aa467f6880a3073a9836e14bfda0fad16cda51586e2a8f8539529ec7db7fe82fc5c728dec06d7cbf5ece81ba00f370967ad602a86107d410ad7a450fb1ac536ecd98215241349ade9c9640b0e805f8f2279acb600e83f8e7934d9340474bc43f0dbb13d08647b757710665cd0303dfb3908407b488eded314152736a6f658b9f9f8ca08286092ed8f0ee3fd1e3182647b9b2683b70324a0e9eeebb10df9fbea1fda4fc9e02f513d6e810408200405bdfc1c21609c0fc66c18a19c0c005a27c17c1621a08c = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_5_hit_0_q : evalListXor B_INNER 464 0x526aad5000 = 0xb6f82150b8 := by decide
private theorem chunk_5_hit_0_a : checkWit900 0xb6f82150b8 true 250 [0, 1, 2, 31, 64, 5, 29, 27, 71, 40, 58, 14, 28, 30, 45] [9, 12, 15, 17, 18, 23, 26, 28, 31, 33, 36, 37, 39, 43, 47, 52, 54, 59, 65, 70, 75, 76, 82, 83, 88, 95, 110, 112, 120, 123, 124, 126, 127, 130, 131, 137, 142, 144, 151, 154, 157, 160, 163] = true := by decide
private theorem chunk_5_hit_0_b : checkWit900 (sig900Inv 0xb6f82150b8) true 199 [0, 1, 5, 23, 7, 14, 20, 29, 58, 24, 22, 15, 39, 56] [1, 2, 5, 15, 21, 27, 33, 34, 37, 38, 40, 43, 44, 47, 49, 50, 53, 55, 57, 63, 65, 66, 83, 85, 86, 88, 94, 98, 101, 102, 104, 109, 110, 113, 116, 119, 121, 122, 124, 129, 133, 136, 145] = true := by decide
private theorem chunk_5_hit_1_q : evalListXor B_INNER 637 0x526aad5000 = 0x85210573e4 := by decide
private theorem chunk_5_hit_1_a : checkWit900 0x85210573e4 true 16 [0, 1, 2, 74, 5, 23, 59, 53, 25, 28, 36, 7, 10, 6, 61] [14, 15, 18, 20, 21, 22, 23, 24, 33, 37, 39, 41, 45, 52, 55, 70, 71, 74, 75, 84, 85, 88, 89, 90, 91, 94, 95, 96, 98, 100, 104, 119, 120, 123, 125, 142, 143, 144, 145, 148, 149, 150, 151] = true := by decide
private theorem chunk_5_hit_1_b : checkWit900 (sig900Inv 0x85210573e4) true 151 [0, 1, 3, 33, 5, 12, 34, 23, 74, 40, 43, 68, 18, 4, 25] [2, 3, 7, 8, 9, 14, 15, 18, 19, 38, 43, 45, 47, 51, 53, 54, 56, 68, 74, 75, 78, 79, 81, 82, 83, 84, 85, 90, 99, 104, 110, 114, 117, 123, 126, 128, 129, 132, 133, 142, 143, 144, 145] = true := by decide
private theorem chunk_5_hit_2_q : evalListXor B_INNER 711 0x526aad5000 = 0x16774d7634 := by decide
private theorem chunk_5_hit_2_a : checkWit900 0x16774d7634 true 38 [0, 3, 5, 9, 59, 10, 13, 23, 26, 77, 46, 76, 47] [4, 14, 16, 24, 25, 26, 28, 31, 33, 51, 52, 54, 55, 56, 63, 68, 71, 76, 79, 82, 87, 89, 90, 91, 95, 99, 105, 108, 111, 113, 114, 119, 124, 125, 126, 131, 134, 136, 139, 144, 148, 149, 150] = true := by decide
private theorem chunk_5_hit_2_b : checkWit900 (sig900Inv 0x16774d7634) true 141 [0, 5, 13, 21, 20, 22, 29, 42, 41, 33, 83, 66, 35, 54] [1, 2, 4, 10, 13, 19, 20, 32, 35, 38, 40, 47, 48, 51, 55, 56, 61, 63, 66, 68, 71, 75, 80, 82, 88, 90, 92, 96, 101, 102, 105, 110, 115, 117, 118, 119, 121, 128, 133, 134, 138, 142, 144] = true := by decide
private theorem chunk_5_hit_3_q : evalListXor B_INNER 1565 0x526aad5000 = 0xf939d96b86 := by decide
private theorem chunk_5_hit_3_a : checkWit900 0xf939d96b86 true 188 [0, 3, 4, 41, 5, 31, 55, 38, 43, 58, 51, 68, 23, 34] [7, 8, 9, 11, 13, 21, 22, 23, 26, 27, 33, 41, 42, 43, 48, 50, 51, 63, 69, 79, 84, 85, 87, 91, 96, 106, 109, 120, 121, 122, 123, 125, 127, 128, 136, 137, 138, 139, 140, 146, 148, 149, 150] = true := by decide
private theorem chunk_5_hit_3_b : checkWit900 (sig900Inv 0xf939d96b86) true 1 [0, 2, 5, 41, 24, 8, 17, 28, 34, 27, 68, 54, 7, 52, 58] [2, 3, 6, 7, 10, 14, 15, 20, 26, 27, 38, 39, 42, 43, 47, 50, 54, 56, 57, 66, 69, 73, 74, 75, 78, 86, 87, 91, 92, 99, 100, 102, 106, 109, 116, 117, 121, 130, 131, 134, 135, 139, 142] = true := by decide
private theorem chunk_5_hit_4_q : evalListXor B_INNER 2110 0x526aad5000 = 0x5553cd4fc1 := by decide
private theorem chunk_5_hit_4_a : checkWit900 0x5553cd4fc1 false 0 [0, 3, 5, 56, 7, 24, 41, 75, 58] [] = true := by decide
private theorem chunk_5_hit_4_b : checkWit900 (sig900Inv 0x5553cd4fc1) false 0 [0, 5, 9, 59, 63, 73] [] = true := by decide
private theorem chunk_5_hit_5_q : evalListXor B_INNER 2393 0x526aad5000 = 0x48ba5179a9 := by decide
private theorem chunk_5_hit_5_a : checkWit900 0x48ba5179a9 true 84 [0, 4, 5, 51, 8, 10, 73, 40, 53, 65, 30, 41, 23, 14, 58, 68] [7, 8, 9, 12, 13, 14, 15, 28, 29, 38, 42, 44, 47, 50, 52, 54, 56, 66, 72, 73, 74, 75, 76, 77, 82, 83, 86, 92, 99, 105, 106, 109, 111, 121, 123, 130, 131, 132, 133, 134, 135, 136, 137] = true := by decide
private theorem chunk_5_hit_5_b : checkWit900 (sig900Inv 0x48ba5179a9) true 75 [0, 2, 3, 29, 4, 20, 64, 58, 5, 7, 82, 34, 74, 84, 63] [2, 3, 8, 9, 14, 15, 21, 24, 25, 28, 29, 30, 38, 43, 45, 50, 52, 57, 61, 66, 68, 74, 75, 78, 79, 94, 95, 99, 104, 106, 110, 116, 121, 122, 127, 134, 135, 138, 139, 140, 141, 144, 145] = true := by decide
private theorem chunk_5_hit_6_q : evalListXor B_INNER 3385 0x526aad5000 = 0x34a28d61cb := by decide
private theorem chunk_5_hit_6_a : checkWit900 0x34a28d61cb true 248 [0, 1, 2, 31, 54, 64, 5, 23, 29, 80, 33, 61, 41] [11, 16, 17, 20, 22, 23, 24, 35, 36, 46, 48, 57, 60, 61, 63, 67, 69, 73, 76, 77, 79, 80, 81, 86, 87, 92, 94, 95, 100, 101, 103, 110, 118, 119, 122, 123, 127, 130, 131, 139, 141, 146, 150] = true := by decide
private theorem chunk_5_hit_6_b : checkWit900 (sig900Inv 0x34a28d61cb) true 221 [0, 1, 5, 23, 46, 16, 72, 78, 34, 39, 45, 54, 17, 40, 63] [2, 3, 4, 5, 6, 10, 13, 18, 19, 25, 30, 37, 42, 43, 44, 48, 49, 60, 64, 65, 69, 72, 73, 78, 81, 94, 95, 96, 100, 102, 104, 105, 109, 115, 119, 124, 125, 132, 133, 138, 140, 141, 146] = true := by decide
private theorem chunk_5_hit_7_q : evalListXor B_INNER 3732 0x526aad5000 = 0x77ba94297 := by decide
private theorem chunk_5_hit_7_a : checkWit900 0x77ba94297 true 18 [0, 1, 2, 72, 3, 12, 78, 16, 37, 84, 58, 31, 63, 19, 46] [8, 9, 10, 11, 12, 18, 20, 21, 22, 23, 26, 28, 31, 43, 46, 52, 55, 56, 58, 61, 62, 74, 88, 89, 90, 91, 94, 95, 101, 102, 104, 118, 120, 123, 125, 144, 145, 148, 149, 150, 151, 155, 160] = true := by decide
private theorem chunk_5_hit_7_b : checkWit900 (sig900Inv 0x77ba94297) true 141 [0, 1, 5, 23, 6, 24, 22, 55, 64, 18, 37, 79, 44, 8, 39] [1, 2, 6, 7, 12, 17, 20, 23, 27, 32, 35, 37, 40, 43, 51, 54, 57, 61, 62, 66, 68, 69, 71, 87, 88, 93, 96, 98, 101, 102, 104, 113, 114, 117, 121, 122, 127, 128, 131, 133, 136, 139, 146] = true := by decide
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
  have hqeq : evalSliceQ ((5 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x526aad5000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 5 = 5 from rfl, baseQ_eq_5]
  have hseq : evalSliceS ((5 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x65b9f5aeffe8a68fd6d710f038127398afee7741e8fc3fffea2c03ec0517bf0c349262354cf136e9b40df9e5229e9a1fb6320d0540772a777d220e6aa467f6880a3073a9836e14bfda0fad16cda51586e2a8f8539529ec7db7fe82fc5c728dec06d7cbf5ece81ba00f370967ad602a86107d410ad7a450fb1ac536ecd98215241349ade9c9640b0e805f8f2279acb600e83f8e7934d9340474bc43f0dbb13d08647b757710665cd0303dfb3908407b488eded314152736a6f658b9f9f8ca08286092ed8f0ee3fd1e3182647b9b2683b70324a0e9eeebb10df9fbea1fda4fc9e02f513d6e810408200405bdfc1c21609c0fc66c18a19c0c005a27c17c1621a08c := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 5 = 5 from rfl, baseS_eq_5]
  have hcc := checkChunk_spec [464, 637, 711, 1565, 2110, 2393, 3385, 3732] S_INNER 0 0x65b9f5aeffe8a68fd6d710f038127398afee7741e8fc3fffea2c03ec0517bf0c349262354cf136e9b40df9e5229e9a1fb6320d0540772a777d220e6aa467f6880a3073a9836e14bfda0fad16cda51586e2a8f8539529ec7db7fe82fc5c728dec06d7cbf5ece81ba00f370967ad602a86107d410ad7a450fb1ac536ecd98215241349ade9c9640b0e805f8f2279acb600e83f8e7934d9340474bc43f0dbb13d08647b757710665cd0303dfb3908407b488eded314152736a6f658b9f9f8ca08286092ed8f0ee3fd1e3182647b9b2683b70324a0e9eeebb10df9fbea1fda4fc9e02f513d6e810408200405bdfc1c21609c0fc66c18a19c0c005a27c17c1621a08c chunk_5 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((5 <<< 12) ||| idx12)) (evalSliceS ((5 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([464, 637, 711, 1565, 2110, 2393, 3385, 3732] : List Nat) := by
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
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hqeq, chunk_5_hit_0_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_0_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_0_b α hα
    · rw [hqeq, chunk_5_hit_1_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_1_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_1_b α hα
    · rw [hqeq, chunk_5_hit_2_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_2_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_2_b α hα
    · rw [hqeq, chunk_5_hit_3_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_3_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_3_b α hα
    · rw [hqeq, chunk_5_hit_4_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_4_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_4_b α hα
    · rw [hqeq, chunk_5_hit_5_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_5_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_5_b α hα
    · rw [hqeq, chunk_5_hit_6_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_6_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_6_b α hα
    · rw [hqeq, chunk_5_hit_7_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_7_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_5_hit_7_b α hα

private theorem baseQ_eq_6 : evalListXor B_OUTER.reverse 6 PART_900 = 0x9d07d59000 := by decide
private theorem baseS_eq_6 : evalListXor S_OUTER.reverse 6 PART_SYN_900 = 0x264a2e210df43fa46410c98faafb5a9bb2bf4805982b9e62fc2b5d3209f5e4c04be4eb4c5c03b6aab245f2959faec478ecdcd0d890d986e35700f105278471c00377a27e308e3f13cd17c65ef20d317ab28a8b544d4215653eb8bc00110cd8a47a802e307986a106ed228295cb67b1d8a05841f9a4ca932dec11cfa018e359e05059e39a99f40b661cc5e2a0d4760c2b2f00ec4b01285ac850162120cbd1ce080ffc016e30e658d8d490bd437f171815067e881268a15c14825a007372cc01a8124afce15795c83db68f0f4244deda582d04a93195085a7a25840529937fed085796d61e410810603ff7f090124180127f0c041c4106106081d7b4d51e612004 := by decide
private theorem chunk_6_0 : checkChunk [124, 875, 3119] S_INNER_10 0 0x264a2e210df43fa46410c98faafb5a9bb2bf4805982b9e62fc2b5d3209f5e4c04be4eb4c5c03b6aab245f2959faec478ecdcd0d890d986e35700f105278471c00377a27e308e3f13cd17c65ef20d317ab28a8b544d4215653eb8bc00110cd8a47a802e307986a106ed228295cb67b1d8a05841f9a4ca932dec11cfa018e359e05059e39a99f40b661cc5e2a0d4760c2b2f00ec4b01285ac850162120cbd1ce080ffc016e30e658d8d490bd437f171815067e881268a15c14825a007372cc01a8124afce15795c83db68f0f4244deda582d04a93195085a7a25840529937fed085796d61e410810603ff7f090124180127f0c041c4106106081d7b4d51e612004 = true := by decide
private theorem chunk_6_1 : checkChunk [124, 875, 3119] S_INNER_10 1 0x13970f667d835a30774db6b90cebd0f56db770db640c3067b7f181869c67850023bf510f019d933f6fdd56d0a75c76a24bccb6fd1a5aac75debf82087ad26e0805eaf156f099faea22c236831f983771e70e721be55f700895d02632db2856c47970c895bc6ea4ffe82d80d14302698fe8051abd31bbe37f96cb88299f50a90c19d3a7773614163129ef42a2bd24f3c82e46cbfc16ed5af6e4967e935ea22c0878f6804f009512e4a53ddb73c670699b91142cc505b8de21b64605e5b606aa2470f8c4883060a11225bdf2ffa2d8c6a52732195372c6e67abfabe20d9090096c7030eb43c00a082129704f6c1c60410a5286f86b60941800c152c4fc0440e108 = true := by decide
private theorem chunk_6_2 : checkChunk [124, 875, 3119] S_INNER_10 2 0x45ca790c6d99b3903b2d56af97e08877b2ab42b9823340076bcf68bc2e067f0457b97e91041c0c3d54a0340f42f7c25ac57e9479b213baea88e9c23e8a2c3480731046fac5970d11a3ed7b6e240070f3535e6852d68dda35b5d21ef0797e71cc069285cbbc8c35be7edfe91662002a5535bf1515c76121f992d71bf44990cb080b1b63eff30a9d389a3ac4b2b9809208445fd099106d7e6cf4ba79f2c2b13f042c62ff284487169885f5f2d68b33123bcd98d91c50955e37d2f031b7fada002440faeec90e95008479326039b8b111b46d3cc8faef6a80a035efed19f25b89e07ad57d6ea19e0601440fcd468e40410a720aa8c7019e06201b878cd79660a08c = true := by decide
private theorem chunk_6_3 : checkChunk [124, 875, 3119] S_INNER_10 3 0x7017584b1deed6042870299931f002196da37a677e14ee022015b408bb941ec43fe2c4d2598229a88938904a7a057080626ef25c3890907c0156b133d77a2b48758d15d20580c8e84c388bb3c99576f806da911d7e90bf581eba84c2b35affac0562636e796430477bd0eb52ea65f2027de24e51521051abe80d5c7dce233be4429127025cea806faf1064b0d0d26deb4519f72e07a87e52403a264157c2dd045b687e0974f45ca4f45894e6325463b55af27dcb3d8cdc02e6ec34213e10aba82248d6a0696069abea009d845eb70d49670a789808a43ca0afc00a3df1b46d845d734033209c1e40528872ba806180125f8054b0200c0e405b02fcfe8c416180 = true := by decide
theorem chunk_6 : checkChunk [124, 875, 3119] S_INNER 0 0x264a2e210df43fa46410c98faafb5a9bb2bf4805982b9e62fc2b5d3209f5e4c04be4eb4c5c03b6aab245f2959faec478ecdcd0d890d986e35700f105278471c00377a27e308e3f13cd17c65ef20d317ab28a8b544d4215653eb8bc00110cd8a47a802e307986a106ed228295cb67b1d8a05841f9a4ca932dec11cfa018e359e05059e39a99f40b661cc5e2a0d4760c2b2f00ec4b01285ac850162120cbd1ce080ffc016e30e658d8d490bd437f171815067e881268a15c14825a007372cc01a8124afce15795c83db68f0f4244deda582d04a93195085a7a25840529937fed085796d61e410810603ff7f090124180127f0c041c4106106081d7b4d51e612004 = true := by
  have hx0 : (0x264a2e210df43fa46410c98faafb5a9bb2bf4805982b9e62fc2b5d3209f5e4c04be4eb4c5c03b6aab245f2959faec478ecdcd0d890d986e35700f105278471c00377a27e308e3f13cd17c65ef20d317ab28a8b544d4215653eb8bc00110cd8a47a802e307986a106ed228295cb67b1d8a05841f9a4ca932dec11cfa018e359e05059e39a99f40b661cc5e2a0d4760c2b2f00ec4b01285ac850162120cbd1ce080ffc016e30e658d8d490bd437f171815067e881268a15c14825a007372cc01a8124afce15795c83db68f0f4244deda582d04a93195085a7a25840529937fed085796d61e410810603ff7f090124180127f0c041c4106106081d7b4d51e612004 ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x45ca790c6d99b3903b2d56af97e08877b2ab42b9823340076bcf68bc2e067f0457b97e91041c0c3d54a0340f42f7c25ac57e9479b213baea88e9c23e8a2c3480731046fac5970d11a3ed7b6e240070f3535e6852d68dda35b5d21ef0797e71cc069285cbbc8c35be7edfe91662002a5535bf1515c76121f992d71bf44990cb080b1b63eff30a9d389a3ac4b2b9809208445fd099106d7e6cf4ba79f2c2b13f042c62ff284487169885f5f2d68b33123bcd98d91c50955e37d2f031b7fada002440faeec90e95008479326039b8b111b46d3cc8faef6a80a035efed19f25b89e07ad57d6ea19e0601440fcd468e40410a720aa8c7019e06201b878cd79660a08c := by decide
  have hx1 : (0x264a2e210df43fa46410c98faafb5a9bb2bf4805982b9e62fc2b5d3209f5e4c04be4eb4c5c03b6aab245f2959faec478ecdcd0d890d986e35700f105278471c00377a27e308e3f13cd17c65ef20d317ab28a8b544d4215653eb8bc00110cd8a47a802e307986a106ed228295cb67b1d8a05841f9a4ca932dec11cfa018e359e05059e39a99f40b661cc5e2a0d4760c2b2f00ec4b01285ac850162120cbd1ce080ffc016e30e658d8d490bd437f171815067e881268a15c14825a007372cc01a8124afce15795c83db68f0f4244deda582d04a93195085a7a25840529937fed085796d61e410810603ff7f090124180127f0c041c4106106081d7b4d51e612004 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x13970f667d835a30774db6b90cebd0f56db770db640c3067b7f181869c67850023bf510f019d933f6fdd56d0a75c76a24bccb6fd1a5aac75debf82087ad26e0805eaf156f099faea22c236831f983771e70e721be55f700895d02632db2856c47970c895bc6ea4ffe82d80d14302698fe8051abd31bbe37f96cb88299f50a90c19d3a7773614163129ef42a2bd24f3c82e46cbfc16ed5af6e4967e935ea22c0878f6804f009512e4a53ddb73c670699b91142cc505b8de21b64605e5b606aa2470f8c4883060a11225bdf2ffa2d8c6a52732195372c6e67abfabe20d9090096c7030eb43c00a082129704f6c1c60410a5286f86b60941800c152c4fc0440e108 := by decide
  have hx2 : (0x45ca790c6d99b3903b2d56af97e08877b2ab42b9823340076bcf68bc2e067f0457b97e91041c0c3d54a0340f42f7c25ac57e9479b213baea88e9c23e8a2c3480731046fac5970d11a3ed7b6e240070f3535e6852d68dda35b5d21ef0797e71cc069285cbbc8c35be7edfe91662002a5535bf1515c76121f992d71bf44990cb080b1b63eff30a9d389a3ac4b2b9809208445fd099106d7e6cf4ba79f2c2b13f042c62ff284487169885f5f2d68b33123bcd98d91c50955e37d2f031b7fada002440faeec90e95008479326039b8b111b46d3cc8faef6a80a035efed19f25b89e07ad57d6ea19e0601440fcd468e40410a720aa8c7019e06201b878cd79660a08c ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x7017584b1deed6042870299931f002196da37a677e14ee022015b408bb941ec43fe2c4d2598229a88938904a7a057080626ef25c3890907c0156b133d77a2b48758d15d20580c8e84c388bb3c99576f806da911d7e90bf581eba84c2b35affac0562636e796430477bd0eb52ea65f2027de24e51521051abe80d5c7dce233be4429127025cea806faf1064b0d0d26deb4519f72e07a87e52403a264157c2dd045b687e0974f45ca4f45894e6325463b55af27dcb3d8cdc02e6ec34213e10aba82248d6a0696069abea009d845eb70d49670a789808a43ca0afc00a3df1b46d845d734033209c1e40528872ba806180125f8054b0200c0e405b02fcfe8c416180 := by decide
  have h01 : checkChunk [124, 875, 3119] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x264a2e210df43fa46410c98faafb5a9bb2bf4805982b9e62fc2b5d3209f5e4c04be4eb4c5c03b6aab245f2959faec478ecdcd0d890d986e35700f105278471c00377a27e308e3f13cd17c65ef20d317ab28a8b544d4215653eb8bc00110cd8a47a802e307986a106ed228295cb67b1d8a05841f9a4ca932dec11cfa018e359e05059e39a99f40b661cc5e2a0d4760c2b2f00ec4b01285ac850162120cbd1ce080ffc016e30e658d8d490bd437f171815067e881268a15c14825a007372cc01a8124afce15795c83db68f0f4244deda582d04a93195085a7a25840529937fed085796d61e410810603ff7f090124180127f0c041c4106106081d7b4d51e612004 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_6_0, by rw [hx1]; exact chunk_6_1⟩
  have h23 : checkChunk [124, 875, 3119] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x45ca790c6d99b3903b2d56af97e08877b2ab42b9823340076bcf68bc2e067f0457b97e91041c0c3d54a0340f42f7c25ac57e9479b213baea88e9c23e8a2c3480731046fac5970d11a3ed7b6e240070f3535e6852d68dda35b5d21ef0797e71cc069285cbbc8c35be7edfe91662002a5535bf1515c76121f992d71bf44990cb080b1b63eff30a9d389a3ac4b2b9809208445fd099106d7e6cf4ba79f2c2b13f042c62ff284487169885f5f2d68b33123bcd98d91c50955e37d2f031b7fada002440faeec90e95008479326039b8b111b46d3cc8faef6a80a035efed19f25b89e07ad57d6ea19e0601440fcd468e40410a720aa8c7019e06201b878cd79660a08c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_6_2, by rw [hx2]; exact chunk_6_3⟩
  change checkChunk [124, 875, 3119] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x264a2e210df43fa46410c98faafb5a9bb2bf4805982b9e62fc2b5d3209f5e4c04be4eb4c5c03b6aab245f2959faec478ecdcd0d890d986e35700f105278471c00377a27e308e3f13cd17c65ef20d317ab28a8b544d4215653eb8bc00110cd8a47a802e307986a106ed228295cb67b1d8a05841f9a4ca932dec11cfa018e359e05059e39a99f40b661cc5e2a0d4760c2b2f00ec4b01285ac850162120cbd1ce080ffc016e30e658d8d490bd437f171815067e881268a15c14825a007372cc01a8124afce15795c83db68f0f4244deda582d04a93195085a7a25840529937fed085796d61e410810603ff7f090124180127f0c041c4106106081d7b4d51e612004 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_6_hit_0_q : evalListXor B_INNER 124 0x9d07d59000 = 0x3ea0299be0 := by decide
private theorem chunk_6_hit_0_a : checkWit900 0x3ea0299be0 true 202 [0, 3, 5, 9, 7, 28, 34, 84, 10, 12, 39, 17, 45, 51, 57] [11, 12, 21, 26, 27, 29, 31, 34, 40, 44, 45, 48, 60, 65, 66, 68, 74, 75, 78, 82, 83, 87, 90, 92, 95, 97, 100, 101, 103, 107, 109, 112, 113, 115, 117, 124, 125, 129, 132, 133, 137, 139, 140] = true := by decide
private theorem chunk_6_hit_0_b : checkWit900 (sig900Inv 0x3ea0299be0) true 90 [0, 5, 6, 26, 68, 10, 47, 49, 48, 79, 62, 14, 17, 28, 51, 71] [7, 9, 16, 20, 21, 25, 34, 35, 40, 41, 42, 44, 50, 52, 54, 55, 57, 58, 59, 63, 64, 67, 68, 69, 72, 73, 74, 77, 78, 79, 80, 82, 83, 86, 95, 99, 110, 114, 115, 116, 117, 118, 125] = true := by decide
private theorem chunk_6_hit_1_q : evalListXor B_INNER 875 0x9d07d59000 = 0x9e2f45bd6c := by decide
private theorem chunk_6_hit_1_a : checkWit900 0x9e2f45bd6c true 22 [0, 2, 5, 61, 6, 17, 19, 47, 10, 52, 44, 75, 22, 51] [7, 16, 17, 20, 21, 22, 23, 26, 27, 32, 40, 43, 45, 49, 51, 53, 62, 64, 65, 74, 75, 76, 77, 78, 79, 80, 82, 83, 94, 95, 97, 100, 105, 107, 108, 111, 124, 128, 129, 130, 131, 132, 133] = true := by decide
private theorem chunk_6_hit_1_b : checkWit900 (sig900Inv 0x9e2f45bd6c) true 16 [0, 1, 3, 26, 5, 22, 24, 21, 41, 35, 68, 18, 74, 83, 66] [4, 5, 7, 8, 9, 12, 13, 14, 15, 28, 29, 39, 43, 45, 46, 51, 53, 55, 57, 64, 65, 66, 72, 73, 74, 75, 82, 83, 84, 85, 86, 92, 94, 95, 98, 104, 107, 108, 110, 120, 122, 132, 133] = true := by decide
private theorem chunk_6_hit_2_q : evalListXor B_INNER 3119 0x9d07d59000 = 0x2faccdaf43 := by decide
private theorem chunk_6_hit_2_a : checkWit900 0x2faccdaf43 true 254 [0, 2, 3, 27, 40, 5, 41, 47, 50, 33, 61, 44, 56] [7, 8, 9, 12, 18, 20, 22, 23, 28, 29, 39, 42, 43, 46, 50, 51, 55, 57, 64, 65, 66, 68, 69, 73, 81, 84, 85, 90, 91, 92, 94, 95, 96, 97, 98, 100, 101, 103, 107, 108, 120, 134, 139] = true := by decide
private theorem chunk_6_hit_2_b : checkWit900 (sig900Inv 0x2faccdaf43) true 90 [0, 1, 5, 25, 66, 8, 59, 29, 20, 16, 24, 38, 36, 46] [6, 8, 9, 11, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 30, 37, 51, 52, 53, 54, 55, 60, 66, 68, 69, 70, 71, 87, 88, 89, 90, 98, 104, 105, 107, 117, 119, 120, 122, 123, 126, 128, 132] = true := by decide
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
  have hqeq : evalSliceQ ((6 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x9d07d59000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 6 = 6 from rfl, baseQ_eq_6]
  have hseq : evalSliceS ((6 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x264a2e210df43fa46410c98faafb5a9bb2bf4805982b9e62fc2b5d3209f5e4c04be4eb4c5c03b6aab245f2959faec478ecdcd0d890d986e35700f105278471c00377a27e308e3f13cd17c65ef20d317ab28a8b544d4215653eb8bc00110cd8a47a802e307986a106ed228295cb67b1d8a05841f9a4ca932dec11cfa018e359e05059e39a99f40b661cc5e2a0d4760c2b2f00ec4b01285ac850162120cbd1ce080ffc016e30e658d8d490bd437f171815067e881268a15c14825a007372cc01a8124afce15795c83db68f0f4244deda582d04a93195085a7a25840529937fed085796d61e410810603ff7f090124180127f0c041c4106106081d7b4d51e612004 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 6 = 6 from rfl, baseS_eq_6]
  have hcc := checkChunk_spec [124, 875, 3119] S_INNER 0 0x264a2e210df43fa46410c98faafb5a9bb2bf4805982b9e62fc2b5d3209f5e4c04be4eb4c5c03b6aab245f2959faec478ecdcd0d890d986e35700f105278471c00377a27e308e3f13cd17c65ef20d317ab28a8b544d4215653eb8bc00110cd8a47a802e307986a106ed228295cb67b1d8a05841f9a4ca932dec11cfa018e359e05059e39a99f40b661cc5e2a0d4760c2b2f00ec4b01285ac850162120cbd1ce080ffc016e30e658d8d490bd437f171815067e881268a15c14825a007372cc01a8124afce15795c83db68f0f4244deda582d04a93195085a7a25840529937fed085796d61e410810603ff7f090124180127f0c041c4106106081d7b4d51e612004 chunk_6 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((6 <<< 12) ||| idx12)) (evalSliceS ((6 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([124, 875, 3119] : List Nat) := by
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
    rcases hmem with rfl | rfl | rfl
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

private theorem baseQ_eq_7 : evalListXor B_OUTER.reverse 7 PART_900 = 0x8a1759d000 := by decide
private theorem baseS_eq_7 : evalListXor S_OUTER.reverse 7 PART_SYN_900 = 0x4aa89f620e1db22bb8bfdbef1ba9790053335fcd55c311d7f250ecb5b7221ea8527c59c910088e7f1120af3dcd92f2441117ee78c0cda50bdc659b5e8b0df8801e1d7cba21979f4557406b6d264833f9a7589954be990817ed121f4f2e76f30c0683c4c3fc8c3f7ffc4dadf82e81e8d0a7af4d3b1be527c238050b04d58a202c0892c60cd61a8929b80a2db2bd7f73e1417fdedc362142f2860c00fc9403110810140c49921714b5f5bdc483015461bdedf77c0d2da95a4372a4345c2a02ae24204a17082815b19e243fe9fff95fde9f67022b2842e6f6ff9a4e0e32301440845d808040001a0e20bba88d7f9e61e1925fcfd4ed809e1e40d1004cba82410100 := by decide
private theorem chunk_7_0 : checkChunk [1335, 1871, 2059, 2404, 2675, 2945, 3062, 3825] S_INNER_10 0 0x4aa89f620e1db22bb8bfdbef1ba9790053335fcd55c311d7f250ecb5b7221ea8527c59c910088e7f1120af3dcd92f2441117ee78c0cda50bdc659b5e8b0df8801e1d7cba21979f4557406b6d264833f9a7589954be990817ed121f4f2e76f30c0683c4c3fc8c3f7ffc4dadf82e81e8d0a7af4d3b1be527c238050b04d58a202c0892c60cd61a8929b80a2db2bd7f73e1417fdedc362142f2860c00fc9403110810140c49921714b5f5bdc483015461bdedf77c0d2da95a4372a4345c2a02ae24204a17082815b19e243fe9fff95fde9f67022b2842e6f6ff9a4e0e32301440845d808040001a0e20bba88d7f9e61e1925fcfd4ed809e1e40d1004cba82410100 = true := by decide
private theorem chunk_7_1 : checkChunk [1335, 1871, 2059, 2404, 2675, 2945, 3062, 3825] S_INNER_10 1 0x7f75be257e6ad7bfabe2a4d9bdb9f36e8c3b6713a9e4bfd2b98a300122b07f683a27e38a4d96abeaccb80b78f560409eb607885d4a4e8f9d55dae853d65be74818802f92e1805abcb8959bb0cbdd35f2f2dc601b16846d7a467a857de4527d6c0573226639643a86f942afbca6e43087eff2167f8e94579042df4c8d5239d0c0411882e179fa947e8d208db0d42d8c024039f96b21e442cc328c5f4f0170f308671e8d68a2645e898410a2b3b83310337a9dd8da40b0d87646b831caeec805a842f82f614fe0d8b1b70d14421f59c2626d349b4aa5284aff0061e91633fba4e07a26bd1d81181661ad2f32839040208a7245289aa10c162091853c939860c00c = true := by decide
private theorem chunk_7_2 : checkChunk [1335, 1871, 2059, 2404, 2675, 2945, 3062, 3825] S_INNER_10 2 0x2928c84f6e703e1fe78244cf26b2abec532755714fdbcfb265b4d93b90d1856c4e21cc14481734e8f7c569a710cbf46638b5aad9e2079902038ca86526a5bdc06e7a983ed48ead4739bad65df0457270468c7a522556c7476678bdbf46045a647a916f383986abc76fb0c67b87e6735d324819d7784e951646c3df5084f9b2c453d04679bce41f773ef50ba0d089edc22a20e20e2764665622a0582e9d63e004338af20fe6765af5a4d88b16f5706b9326112d03159d5860220e0598a214afa872fa052071157927eb82868405301573273a4ae338842c258a25e6025130246c70c32b30e08c1841c050b0a90260208a52c97836c00608004b5074b80a408188 = true := by decide
private theorem chunk_7_3 : checkChunk [1335, 1871, 2059, 2404, 2675, 2945, 3062, 3825] S_INNER_10 3 0x1cf5e9081e075b8bf4df3bf980a221828c2f6dafb3fc61b72e6e058f0543e4ac267a76571589117d2a5dcde2283946bc9fa5ccfc6884b3948a33db687bf3a20868e7cb16149968bed66f26801dd0747b1308831d8d4ba22acd10278d8c20d4047961899dfc6eae3e6abfc43f0f83ab0a7a154293ed3fe5443c1998d9034a42281a5a0294130402200bdfaba2b9db12212b66c5b930a166689620079d081002044480732ed60510c9d575ed264c171a1db17b89d47884da551612000e66de042410483d4916e0100878b07b39e336098e2d0cfa81df4a9025100a012652dfc0085765166d618e0000d6d70f550c41e1927f438441e19400600bd5049110614084 = true := by decide
theorem chunk_7 : checkChunk [1335, 1871, 2059, 2404, 2675, 2945, 3062, 3825] S_INNER 0 0x4aa89f620e1db22bb8bfdbef1ba9790053335fcd55c311d7f250ecb5b7221ea8527c59c910088e7f1120af3dcd92f2441117ee78c0cda50bdc659b5e8b0df8801e1d7cba21979f4557406b6d264833f9a7589954be990817ed121f4f2e76f30c0683c4c3fc8c3f7ffc4dadf82e81e8d0a7af4d3b1be527c238050b04d58a202c0892c60cd61a8929b80a2db2bd7f73e1417fdedc362142f2860c00fc9403110810140c49921714b5f5bdc483015461bdedf77c0d2da95a4372a4345c2a02ae24204a17082815b19e243fe9fff95fde9f67022b2842e6f6ff9a4e0e32301440845d808040001a0e20bba88d7f9e61e1925fcfd4ed809e1e40d1004cba82410100 = true := by
  have hx0 : (0x4aa89f620e1db22bb8bfdbef1ba9790053335fcd55c311d7f250ecb5b7221ea8527c59c910088e7f1120af3dcd92f2441117ee78c0cda50bdc659b5e8b0df8801e1d7cba21979f4557406b6d264833f9a7589954be990817ed121f4f2e76f30c0683c4c3fc8c3f7ffc4dadf82e81e8d0a7af4d3b1be527c238050b04d58a202c0892c60cd61a8929b80a2db2bd7f73e1417fdedc362142f2860c00fc9403110810140c49921714b5f5bdc483015461bdedf77c0d2da95a4372a4345c2a02ae24204a17082815b19e243fe9fff95fde9f67022b2842e6f6ff9a4e0e32301440845d808040001a0e20bba88d7f9e61e1925fcfd4ed809e1e40d1004cba82410100 ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x2928c84f6e703e1fe78244cf26b2abec532755714fdbcfb265b4d93b90d1856c4e21cc14481734e8f7c569a710cbf46638b5aad9e2079902038ca86526a5bdc06e7a983ed48ead4739bad65df0457270468c7a522556c7476678bdbf46045a647a916f383986abc76fb0c67b87e6735d324819d7784e951646c3df5084f9b2c453d04679bce41f773ef50ba0d089edc22a20e20e2764665622a0582e9d63e004338af20fe6765af5a4d88b16f5706b9326112d03159d5860220e0598a214afa872fa052071157927eb82868405301573273a4ae338842c258a25e6025130246c70c32b30e08c1841c050b0a90260208a52c97836c00608004b5074b80a408188 := by decide
  have hx1 : (0x4aa89f620e1db22bb8bfdbef1ba9790053335fcd55c311d7f250ecb5b7221ea8527c59c910088e7f1120af3dcd92f2441117ee78c0cda50bdc659b5e8b0df8801e1d7cba21979f4557406b6d264833f9a7589954be990817ed121f4f2e76f30c0683c4c3fc8c3f7ffc4dadf82e81e8d0a7af4d3b1be527c238050b04d58a202c0892c60cd61a8929b80a2db2bd7f73e1417fdedc362142f2860c00fc9403110810140c49921714b5f5bdc483015461bdedf77c0d2da95a4372a4345c2a02ae24204a17082815b19e243fe9fff95fde9f67022b2842e6f6ff9a4e0e32301440845d808040001a0e20bba88d7f9e61e1925fcfd4ed809e1e40d1004cba82410100 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x7f75be257e6ad7bfabe2a4d9bdb9f36e8c3b6713a9e4bfd2b98a300122b07f683a27e38a4d96abeaccb80b78f560409eb607885d4a4e8f9d55dae853d65be74818802f92e1805abcb8959bb0cbdd35f2f2dc601b16846d7a467a857de4527d6c0573226639643a86f942afbca6e43087eff2167f8e94579042df4c8d5239d0c0411882e179fa947e8d208db0d42d8c024039f96b21e442cc328c5f4f0170f308671e8d68a2645e898410a2b3b83310337a9dd8da40b0d87646b831caeec805a842f82f614fe0d8b1b70d14421f59c2626d349b4aa5284aff0061e91633fba4e07a26bd1d81181661ad2f32839040208a7245289aa10c162091853c939860c00c := by decide
  have hx2 : (0x2928c84f6e703e1fe78244cf26b2abec532755714fdbcfb265b4d93b90d1856c4e21cc14481734e8f7c569a710cbf46638b5aad9e2079902038ca86526a5bdc06e7a983ed48ead4739bad65df0457270468c7a522556c7476678bdbf46045a647a916f383986abc76fb0c67b87e6735d324819d7784e951646c3df5084f9b2c453d04679bce41f773ef50ba0d089edc22a20e20e2764665622a0582e9d63e004338af20fe6765af5a4d88b16f5706b9326112d03159d5860220e0598a214afa872fa052071157927eb82868405301573273a4ae338842c258a25e6025130246c70c32b30e08c1841c050b0a90260208a52c97836c00608004b5074b80a408188 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x1cf5e9081e075b8bf4df3bf980a221828c2f6dafb3fc61b72e6e058f0543e4ac267a76571589117d2a5dcde2283946bc9fa5ccfc6884b3948a33db687bf3a20868e7cb16149968bed66f26801dd0747b1308831d8d4ba22acd10278d8c20d4047961899dfc6eae3e6abfc43f0f83ab0a7a154293ed3fe5443c1998d9034a42281a5a0294130402200bdfaba2b9db12212b66c5b930a166689620079d081002044480732ed60510c9d575ed264c171a1db17b89d47884da551612000e66de042410483d4916e0100878b07b39e336098e2d0cfa81df4a9025100a012652dfc0085765166d618e0000d6d70f550c41e1927f438441e19400600bd5049110614084 := by decide
  have h01 : checkChunk [1335, 1871, 2059, 2404, 2675, 2945, 3062, 3825] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x4aa89f620e1db22bb8bfdbef1ba9790053335fcd55c311d7f250ecb5b7221ea8527c59c910088e7f1120af3dcd92f2441117ee78c0cda50bdc659b5e8b0df8801e1d7cba21979f4557406b6d264833f9a7589954be990817ed121f4f2e76f30c0683c4c3fc8c3f7ffc4dadf82e81e8d0a7af4d3b1be527c238050b04d58a202c0892c60cd61a8929b80a2db2bd7f73e1417fdedc362142f2860c00fc9403110810140c49921714b5f5bdc483015461bdedf77c0d2da95a4372a4345c2a02ae24204a17082815b19e243fe9fff95fde9f67022b2842e6f6ff9a4e0e32301440845d808040001a0e20bba88d7f9e61e1925fcfd4ed809e1e40d1004cba82410100 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_7_0, by rw [hx1]; exact chunk_7_1⟩
  have h23 : checkChunk [1335, 1871, 2059, 2404, 2675, 2945, 3062, 3825] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x2928c84f6e703e1fe78244cf26b2abec532755714fdbcfb265b4d93b90d1856c4e21cc14481734e8f7c569a710cbf46638b5aad9e2079902038ca86526a5bdc06e7a983ed48ead4739bad65df0457270468c7a522556c7476678bdbf46045a647a916f383986abc76fb0c67b87e6735d324819d7784e951646c3df5084f9b2c453d04679bce41f773ef50ba0d089edc22a20e20e2764665622a0582e9d63e004338af20fe6765af5a4d88b16f5706b9326112d03159d5860220e0598a214afa872fa052071157927eb82868405301573273a4ae338842c258a25e6025130246c70c32b30e08c1841c050b0a90260208a52c97836c00608004b5074b80a408188 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_7_2, by rw [hx2]; exact chunk_7_3⟩
  change checkChunk [1335, 1871, 2059, 2404, 2675, 2945, 3062, 3825] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x4aa89f620e1db22bb8bfdbef1ba9790053335fcd55c311d7f250ecb5b7221ea8527c59c910088e7f1120af3dcd92f2441117ee78c0cda50bdc659b5e8b0df8801e1d7cba21979f4557406b6d264833f9a7589954be990817ed121f4f2e76f30c0683c4c3fc8c3f7ffc4dadf82e81e8d0a7af4d3b1be527c238050b04d58a202c0892c60cd61a8929b80a2db2bd7f73e1417fdedc362142f2860c00fc9403110810140c49921714b5f5bdc483015461bdedf77c0d2da95a4372a4345c2a02ae24204a17082815b19e243fe9fff95fde9f67022b2842e6f6ff9a4e0e32301440845d808040001a0e20bba88d7f9e61e1925fcfd4ed809e1e40d1004cba82410100 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_7_hit_0_q : evalListXor B_INNER 1335 0x8a1759d000 = 0xe44e79feca := by decide
private theorem chunk_7_hit_0_a : checkWit900 0xe44e79feca true 78 [0, 1, 3, 18, 4, 5, 68, 58, 51, 56, 14, 57, 8, 17, 23, 39] [7, 8, 9, 10, 12, 18, 22, 23, 28, 29, 33, 41, 44, 45, 48, 52, 53, 63, 68, 74, 75, 79, 87, 90, 96, 97, 98, 100, 101, 103, 114, 117, 120, 128, 132, 133, 138, 139, 141, 142, 143, 144, 145] = true := by decide
private theorem chunk_7_hit_0_b : checkWit900 (sig900Inv 0xe44e79feca) true 37 [0, 2, 4, 62, 23, 43, 5, 40, 8, 54, 18, 28, 33, 41, 64] [8, 9, 11, 16, 17, 20, 33, 37, 41, 42, 43, 47, 52, 53, 54, 55, 56, 57, 58, 66, 69, 72, 79, 88, 89, 90, 93, 94, 95, 109, 112, 117, 119, 128, 129, 130, 131, 132, 133, 134, 135, 138, 146] = true := by decide
private theorem chunk_7_hit_1_q : evalListXor B_INNER 1871 0x8a1759d000 = 0x5adb6de72e := by decide
private theorem chunk_7_hit_1_a : checkWit900 0x5adb6de72e true 63 [0, 4, 5, 51, 10, 12, 37, 27, 14, 54, 31, 64, 72, 21, 48] [8, 9, 10, 11, 12, 16, 17, 24, 43, 46, 48, 50, 57, 60, 63, 64, 65, 72, 76, 77, 78, 88, 89, 90, 91, 94, 95, 96, 98, 100, 105, 118, 120, 123, 125, 132, 133, 136, 137, 144, 145, 148, 149] = true := by decide
private theorem chunk_7_hit_1_b : checkWit900 (sig900Inv 0x5adb6de72e) true 252 [0, 2, 5, 61, 6, 26, 27, 73, 16, 74, 24, 71, 78, 7, 36] [2, 3, 4, 5, 8, 9, 18, 19, 20, 21, 26, 27, 30, 31, 32, 38, 42, 48, 53, 54, 57, 60, 63, 74, 75, 81, 82, 83, 86, 87, 88, 89, 91, 94, 95, 105, 109, 112, 117, 122, 124, 132, 133] = true := by decide
private theorem chunk_7_hit_2_q : evalListXor B_INNER 2059 0x8a1759d000 = 0xeb58e5f501 := by decide
private theorem chunk_7_hit_2_a : checkWit900 0xeb58e5f501 true 215 [0, 4, 5, 51, 8, 10, 71, 41, 84, 30, 68, 48, 58] [8, 9, 10, 14, 15, 21, 24, 33, 36, 37, 39, 41, 55, 58, 61, 66, 68, 73, 79, 82, 83, 88, 89, 93, 100, 101, 103, 104, 105, 112, 122, 123, 127, 128, 129, 134, 135, 138, 140, 144, 145, 147, 152] = true := by decide
private theorem chunk_7_hit_2_b : checkWit900 (sig900Inv 0xeb58e5f501) true 182 [0, 2, 4, 63, 5, 42, 68, 78, 45, 24, 34, 80, 29] [2, 3, 6, 11, 14, 15, 18, 19, 24, 26, 27, 31, 34, 37, 47, 49, 56, 57, 62, 64, 65, 69, 72, 73, 79, 81, 84, 85, 88, 89, 92, 100, 102, 110, 111, 114, 115, 119, 122, 123, 126, 132, 133] = true := by decide
private theorem chunk_7_hit_3_q : evalListXor B_INNER 2404 0x8a1759d000 = 0xf5429dca69 := by decide
private theorem chunk_7_hit_3_a : checkWit900 0xf5429dca69 true 122 [0, 3, 4, 18, 46, 5, 38, 78, 64, 39, 56, 61, 33] [11, 18, 21, 26, 27, 29, 31, 36, 46, 50, 51, 54, 58, 67, 68, 70, 73, 76, 77, 80, 84, 85, 88, 90, 93, 97, 100, 101, 103, 107, 109, 110, 111, 115, 117, 124, 125, 130, 131, 134, 139, 141, 142] = true := by decide
private theorem chunk_7_hit_3_b : checkWit900 (sig900Inv 0xf5429dca69) true 37 [0, 2, 5, 9, 23, 44, 37, 39, 48, 70, 19, 32, 36, 66] [14, 16, 20, 24, 25, 27, 28, 30, 31, 33, 44, 52, 54, 55, 63, 64, 67, 69, 72, 80, 82, 83, 88, 104, 106, 107, 110, 112, 116, 117, 118, 120, 121, 123, 125, 128, 129, 132, 133, 134, 140, 141, 143] = true := by decide
private theorem chunk_7_hit_4_q : evalListXor B_INNER 2675 0x8a1759d000 = 0x55cdf1ece5 := by decide
private theorem chunk_7_hit_4_a : checkWit900 0x55cdf1ece5 true 166 [0, 1, 4, 33, 5, 19, 51, 63, 10, 31, 82, 38, 23, 43, 47] [7, 8, 9, 10, 11, 14, 15, 26, 27, 38, 43, 45, 47, 51, 53, 54, 56, 67, 76, 77, 78, 80, 81, 82, 83, 84, 85, 93, 97, 100, 113, 114, 117, 119, 124, 129, 130, 131, 142, 143, 144, 145, 154] = true := by decide
private theorem chunk_7_hit_4_b : checkWit900 (sig900Inv 0x55cdf1ece5) true 111 [0, 2, 5, 57, 6, 29, 68, 19, 33, 66, 52, 39, 83, 7, 73] [13, 14, 15, 24, 25, 26, 27, 33, 39, 41, 43, 53, 55, 57, 58, 61, 63, 64, 65, 66, 76, 77, 82, 83, 88, 89, 92, 93, 94, 95, 104, 112, 122, 124, 127, 132, 133, 134, 135, 136, 137, 140, 141] = true := by decide
private theorem chunk_7_hit_5_q : evalListXor B_INNER 2945 0x8a1759d000 = 0xae2151f01d := by decide
private theorem chunk_7_hit_5_a : checkWit900 0xae2151f01d true 198 [0, 4, 7, 59, 8, 10, 58, 79, 49, 12, 84, 18, 47, 70, 22, 24] [14, 16, 24, 27, 28, 30, 33, 43, 44, 45, 46, 47, 54, 55, 56, 58, 59, 67, 79, 80, 88, 90, 92, 100, 101, 104, 105, 106, 107, 110, 111, 112, 118, 122, 123, 134, 138, 140, 143, 147, 153, 160, 166] = true := by decide
private theorem chunk_7_hit_5_b : checkWit900 (sig900Inv 0xae2151f01d) true 126 [0, 2, 4, 23, 5, 12, 30, 9, 68, 69, 6, 14, 18, 27, 29] [3, 4, 6, 11, 12, 14, 17, 19, 20, 25, 27, 28, 34, 35, 36, 46, 47, 49, 59, 60, 61, 65, 67, 70, 73, 75, 78, 83, 91, 97, 102, 106, 107, 114, 115, 133, 140, 144, 148, 151, 157, 164, 165] = true := by decide
private theorem chunk_7_hit_6_q : evalListXor B_INNER 3062 0x8a1759d000 = 0xe68351defd := by decide
private theorem chunk_7_hit_6_a : checkWit900 0xe68351defd true 186 [0, 4, 7, 9, 8, 21, 27, 66, 75, 41, 23, 18, 13, 30, 43, 47] [6, 17, 19, 20, 22, 23, 30, 35, 36, 48, 55, 56, 57, 59, 60, 62, 63, 64, 65, 66, 69, 72, 74, 80, 85, 88, 89, 90, 93, 96, 104, 105, 108, 112, 113, 115, 120, 131, 134, 139, 141, 142, 143] = true := by decide
private theorem chunk_7_hit_6_b : checkWit900 (sig900Inv 0xe68351defd) true 132 [0, 2, 4, 23, 5, 22, 54, 80, 84, 19, 9, 10, 63, 66] [5, 6, 7, 9, 12, 13, 15, 20, 26, 30, 31, 32, 34, 35, 38, 42, 44, 48, 49, 51, 53, 60, 61, 66, 68, 70, 71, 72, 77, 81, 85, 90, 91, 99, 105, 112, 120, 121, 124, 126, 127, 128, 129] = true := by decide
private theorem chunk_7_hit_7_q : evalListXor B_INNER 3825 0x8a1759d000 = 0x877211f0f7 := by decide
private theorem chunk_7_hit_7_a : checkWit900 0x877211f0f7 true 248 [0, 4, 7, 59, 10, 12, 24, 34, 25, 29, 49, 32, 53, 11, 66] [14, 16, 24, 27, 28, 30, 33, 42, 43, 44, 46, 47, 54, 55, 56, 60, 61, 64, 67, 69, 72, 87, 92, 100, 101, 104, 110, 112, 113, 116, 117, 118, 119, 122, 123, 129, 140, 147, 149, 151, 158, 160, 161] = true := by decide
private theorem chunk_7_hit_7_b : checkWit900 (sig900Inv 0x877211f0f7) true 238 [0, 2, 5, 33, 6, 19, 17, 48, 60, 57, 29, 36, 42, 16, 27] [3, 4, 8, 17, 19, 25, 31, 32, 33, 34, 36, 46, 47, 48, 49, 58, 59, 60, 61, 65, 67, 69, 70, 73, 77, 83, 87, 88, 93, 95, 96, 97, 102, 106, 114, 128, 133, 137, 140, 142, 144, 146, 148] = true := by decide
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
  have hqeq : evalSliceQ ((7 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x8a1759d000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 7 = 7 from rfl, baseQ_eq_7]
  have hseq : evalSliceS ((7 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x4aa89f620e1db22bb8bfdbef1ba9790053335fcd55c311d7f250ecb5b7221ea8527c59c910088e7f1120af3dcd92f2441117ee78c0cda50bdc659b5e8b0df8801e1d7cba21979f4557406b6d264833f9a7589954be990817ed121f4f2e76f30c0683c4c3fc8c3f7ffc4dadf82e81e8d0a7af4d3b1be527c238050b04d58a202c0892c60cd61a8929b80a2db2bd7f73e1417fdedc362142f2860c00fc9403110810140c49921714b5f5bdc483015461bdedf77c0d2da95a4372a4345c2a02ae24204a17082815b19e243fe9fff95fde9f67022b2842e6f6ff9a4e0e32301440845d808040001a0e20bba88d7f9e61e1925fcfd4ed809e1e40d1004cba82410100 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 7 = 7 from rfl, baseS_eq_7]
  have hcc := checkChunk_spec [1335, 1871, 2059, 2404, 2675, 2945, 3062, 3825] S_INNER 0 0x4aa89f620e1db22bb8bfdbef1ba9790053335fcd55c311d7f250ecb5b7221ea8527c59c910088e7f1120af3dcd92f2441117ee78c0cda50bdc659b5e8b0df8801e1d7cba21979f4557406b6d264833f9a7589954be990817ed121f4f2e76f30c0683c4c3fc8c3f7ffc4dadf82e81e8d0a7af4d3b1be527c238050b04d58a202c0892c60cd61a8929b80a2db2bd7f73e1417fdedc362142f2860c00fc9403110810140c49921714b5f5bdc483015461bdedf77c0d2da95a4372a4345c2a02ae24204a17082815b19e243fe9fff95fde9f67022b2842e6f6ff9a4e0e32301440845d808040001a0e20bba88d7f9e61e1925fcfd4ed809e1e40d1004cba82410100 chunk_7 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((7 <<< 12) ||| idx12)) (evalSliceS ((7 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([1335, 1871, 2059, 2404, 2675, 2945, 3062, 3825] : List Nat) := by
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
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

/-- UNCONDITIONAL KILL OF ALL `16,384` LEAVES IN `0x900` CANONICAL SLICE #4 QUARTER 1
    (Triple `(1, 2, 5)`, dim `16`, half `0`, `idx ∈ [16384, 32768)`):
    For EVERY `idx ∈ [16384, 32768)`, EVERY `useSig : Bool`, EVERY `α < 256`,
    if `M0_q40_900 (evalSliceQ idx) ≥ 39`, then EITHER `PH60_from_q40_900 q' α` has a zero on `μ_85`
    OR `cntN40nz_q40_900 q' α ≥ 43` (contradicting File #34's `cntN40nz ≤ 42`)! -/
theorem x21_orbit_0x900_slice4_q1_unconditional_kill (idx α : Nat) (useSig : Bool)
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

end APN8X21Orbit0x900Slice4Q1Kill

#print axioms APN8X21Orbit0x900Slice4Q1Kill.x21_orbit_0x900_slice4_q1_unconditional_kill
