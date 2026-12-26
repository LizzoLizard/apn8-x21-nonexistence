/-!
# 8-Bit Big APN (Boss #2): Unconditional Kill of `0x900` Canonical Slice #3
Triple `(1, 34, 37)`, dim `17`, half `1` (`4 × 4,096 = 16,384` leaves).

Standalone pure-`Init` Lean 4.15.0:
  ZERO Mathlib, ZERO imports, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
  ZERO `set_option`, ZERO custom axioms.
-/

namespace APN8X21Orbit0x900Slice3Q1Kill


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

def PART_900 : Nat := 0x165bcc0000
def PART_SYN_900 : Nat := 0x46bde4cb9708beb3815088538698b57288e827b370b468ac75141ecccde02b907d228351ac7e040181cec9212c17ca64b2700487c26eb67c7eaae7e0cee3c70218526a1a026981e4055fb02c23e4159ab1341c146de4b1298134f9c8244a3d202fb703c38dfd2b9a4a9ba02ba9bc80f63407704817c82bc017d45c4c61c9440a02b7ed94c501f380b85225cd09ee0217430f46ea74812698083620e0d249cbd8147a0469000c891ba0beada00051b11822b5451443851306739c63ac0087f9c2350fe8d0acf0b542114a40d1cd10941b9e800cb1d848028b102bf3844626b5e831030bb84064060038e605260a21600a64cb6225a1100c00a411c00c88608092
def B_INNER : List Nat := [0xdf9c0c0001, 0x9cbdf80002, 0x5119d40004, 0x4fc1940008, 0x4d46cc0010, 0xe2bcf40020, 0x145d910040, 0x1e2afd0080, 0x94aebc0100, 0xd2de150200, 0x381110400, 0xdea7310800]
def B_OUTER : List Nat := [0xdc18dd1000, 0x69f3582000, 0x55c44c4000, 0x82f16c8000, 0xb444e0000]
def S_INNER : List Nat := [0x6ad3f70d53728637915d23602ed33fdc0bb08fdcb8d5b64c9b5f190d01775d9048ebbb1f911a9615d283b9b114fe8479782314838b8e95ffb93fb94883705e8a0a886817e11cda146652b8ed33b0748d4606c04ef913910824c733c8efdfa5105a9685f7f16797730000fe6b095c3ff05e3a6a5cd37c8e64d2c8bd81761bac504936ce6d6ae006568de0c10d43b56fb6c09f2d135651fe3039eabde514fac4d83515c078b66b0237f9b669caf438b04f191aca86063ab10575d6cbc03ecfd1c27be12014fdfe0461c87979f4ad5e041015f71c33b485c34a4a39f48d5cbca20a5729d625c18e14400b5556040841e1125f418460c19800007777200010616084, 0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e, 0x1d8c3900140ca49a1195c4b81f2b3dce231f75f3856a68412fc68ca859a05b04374cff2ba8e0e73819ccebd7b7c364dec25f675ad5190b12cf0828e068bb83aa78933be147e14c9c9a6ea1cbeb894035d791a0f1d1e2cefe281cc6891c6c1cb635ed861cdd6a0caca1bc5f41fb204e66e239ee2ac0a4298b8b47c1cc8a57a52e3e096308271de69065a995cba239386c9e9e46e5b3dac407165121254358cbde0b7b7e718f96cb5e5fc9937ef0ff4bc74fc87f01f5d0eda39609ebac26a57fd21b61e0f2907f3d4a4b096d6001a451d3af732ff92584dfeb5c23f7807930e7ea644f0fb401f802008b1b86f70660a00e13d87305e0980c006fccdd8c9a018182, 0x73bf9b641f6e992410101651b2535aba0a05106b2d08768bf49d8c2198538f001f368d2d64e5a183994462f6a19920cff25457cb425b957f6fb66120a24dae8a60dd62d107f3d25386af3139e9b8658e328e627eed20deda2e4203c5d9dd2490004284ffa1e13825cdb8c9a1595378004a4a995802325651beda2c457a85f92836ad7d98cd7d6296e90dc022c522d4283c2ead2e750f4c8b2b1ea2648ee7ca4c4a750b4009fbb1d4c66ae5e580d5b81890447f80ae616820bdd509c0e825ebd0195bcc8d0076901006f673e6a2dc863f959018f91490b5980e29e58517e22a5a3438e3cb416a1a203063560e1420c10263b4db4920941000f01c6ea48461e10a, 0x260506a0278b31c2400c20ab11a3e59f88d9ad2a10304e09701213482d90eac65b0a4128e3029ca733218db130e709008148811f1e9a23e82133974145e8152617e2028e40878ba282961c182064b6111a350ea820cc2021f3355d04b84030b621ac93b21e9de08642ab278a82c683962e4ce4116c62591140a9582d09e9155a747dfb02ad889741251803c2ad859a029328c122403e62e04031060cc2d0ce1040e348beab0e22c3853da1a00263181235314eb802c411c9825480219090eddc0959f492d113666195848299d3060e81908806044f7a019031c2012dc038ab626e1d1da6210c0640e033b9631c60601c19f56619e004184182c6c94c9621a086, 0x3669aa44e4933cba209751eb13a32526a81bf57d0113d8bcbe5c08e5acd6a05043d6566ad07dad3b0964df173be38ac955d429ee00313d89f6a0834960d049227c5789abf6e897fe173288bf2030f62d9b514f1f2be1b427f8111c891c0020b427b892bb0e194595a18043bdad471016825dfe72a9f36e29ac3178a80969fb342da648753e07e7b1364fa10284401a63ae4024f1511b6e9cd2a603ad48cdc01c768303d0498e8317c554fbfe893610eb055c0e3f2a41b74d8a54a8214602e1ce49c31835a693e2480786b3f42387de717490fd258500b938758e10258b676332058c68088168180024a5f43c1e21a11a2ddfecfca1921c418585b26802212008, 0x65f99846349c5062001dd671111b252d010f5f69e50b7082aec094c9bad38a407734e4af8ae7acbe907a8b53c1cbe837725c67f850908d15df853269f3b7cb08755f01f167791c4b0eaa216fe999f69d099071170de95efeea5ef04578f715902fe7845d9f6c3903cd9cfde97b295430861ffd78ab793e09e86765e4596c2d6a669056026495e6c1e84d01cf2619707c2e6fbc9d358f48a7f71e81ec4f2b0bdc0a850368ab97b3974b59fb5502e7309ec7dc7f4dbc617de3b6956be968a3be020c4e243fd577947982b3d9ce21fcd6d6010037e917925d493fabf584f1d4df02557fc073417a1460a37fcc551641a104577d914dc1140400fcddf5c40e614190, 0x186a6a684d76fee5854ad4032649527083b370ed99874ebd61a709e5fbe568806f91f6dd5e6599ac4abff01ecc9d6ef084f5f8fc82150d626cdb22a8788a31a87697ef6cb2e40fe877ffb9d2d238022a02df887dcbebb247be96bb85994880a07d2d9a05fd8af6ac60b00045e73d4b769bcdd2275179d679754bc14939d315407f801ef983fe834711af603fc178b45ffe6e991205bf54f48ac63a85d855c4c07e13cb9139e620c834e29314491ea8bc16064bfd6971860cff22e3ecd40351d865ff16616f8be62b834af828ab87da616e40b9978712ab23142fe0a80565713005842c04810808402ea5a8381621611a0dfeecfc81860c41a2879a2812010018, 0x53245e4822029353805d9721074b25652ba3d5df90b400a45ad009c49245099026b7a49eba85a59d480cdb7343ee6cd6802402dac6148380c4a721602a5390026b4d02004195c244f6ee1840101080298806a3fc2c1a5c906ec7814c5fd18892508581d163833a4ce9380c4a0a3342e0521b760ef9b2d8212a7291c06e9b473c12adb102e10566808aa50109819d63a47c28944d618d70bb396f9bcd9cfbc4d056edc301d28babeb75e60105423c881e834e7b04ef19c965c1ca438c7c0753d2356fc4d9a88a9452027a3b3aaadc8227bfc05cca9692b7a30e29f08915e038483430a7c7416e0a202a610a0a1820c10263a5db6900840000f61604a09441e11a, 0x2c25cfebcb01826bb0c57c628e52fd79a06f45c2448e80c842c08a20b31224140e790891a3055a98d125ed2c428022603525205c88258c6aa9c244600e0c20a801043579808907697eca2103d875242c00ab180589042165272e2a042920a010484c9016a080522c261fa03d5391eac0958a793e4438da9a60020c40a09c244c4381b96b948973e0687e3532a9769269a5269202811400840cc01e208910001a6b74fdf13493e19fc6a77f9b3b9ad3c5a423053b4914270815b78804c2a4a00c52b0fef9d7094f7bde7d5dd2c7c85dfdae40bda709186afa440402244f57c4c86187a7fc80e20e603fb4a0da0e61e00214eb4a15c106104183c918209a20808a, 0x73510626c8195932651678bb08e1750ba2835550744396729d6291490771f396167504cea593a31a79d02f52cf9c09a7878a2a9d5b22bd0f831a886872b1bcac7ba7eb6bb08e172e33af1c2bea183407d6df7c43d7d97cd53c962f4c8f0c2014297c8d462c1838e5c91000975f0118a48a3aa87681bc0ec8769c28c544546c446741f1fb5197e3e0d9652729a5e401ed2ab0b75d3246da8f10d63dc40a0d0f90297386062d16b1a6c7793b953bdd1190999cbbd7a85b7da30e954a00107e9e0652eac4bec31e9579cd8f31afb014c6e7846fbfdb7677efd21056170c008148d83cb063c3e1ec1a60ede34d5f1020c10661b4db48009e1000843e77a48461c10a, 0x676ffc6d0171ce3de0d07c5ab5324273a82d009b8dcf16a3dc9f9528931378146e7bf29569fe5020e05b844c72b8221b333e304e99559ce14ec468287ee618020b7155b8236e9d7deed8a4d21805b508fc0048373d29a12739fc9ccd5cf18880657491719f8c469b0c359b3b297c54f491fad53cb1e4c2cb1c6725c0f8c99f243edbb316de6561b6ae4bf61f6ac61c57dcbebe7b93df9c043f089fc095fac5c242eab4bf59f6f9c928937e3b8316dbe98edac5756562160ad3fee3c43acbf1de2901f6ec0a014f1a034964a62e955deccf37e9873595fac25e3ff2ad5d29eac2369d75e641641a201dc1f4de06000102433b8ad4209e044175b630209661a08e]
def S_INNER_10 : List Nat := [0x1d8c3900140ca49a1195c4b81f2b3dce231f75f3856a68412fc68ca859a05b04374cff2ba8e0e73819ccebd7b7c364dec25f675ad5190b12cf0828e068bb83aa78933be147e14c9c9a6ea1cbeb894035d791a0f1d1e2cefe281cc6891c6c1cb635ed861cdd6a0caca1bc5f41fb204e66e239ee2ac0a4298b8b47c1cc8a57a52e3e096308271de69065a995cba239386c9e9e46e5b3dac407165121254358cbde0b7b7e718f96cb5e5fc9937ef0ff4bc74fc87f01f5d0eda39609ebac26a57fd21b61e0f2907f3d4a4b096d6001a451d3af732ff92584dfeb5c23f7807930e7ea644f0fb401f802008b1b86f70660a00e13d87305e0980c006fccdd8c9a018182, 0x73bf9b641f6e992410101651b2535aba0a05106b2d08768bf49d8c2198538f001f368d2d64e5a183994462f6a19920cff25457cb425b957f6fb66120a24dae8a60dd62d107f3d25386af3139e9b8658e328e627eed20deda2e4203c5d9dd2490004284ffa1e13825cdb8c9a1595378004a4a995802325651beda2c457a85f92836ad7d98cd7d6296e90dc022c522d4283c2ead2e750f4c8b2b1ea2648ee7ca4c4a750b4009fbb1d4c66ae5e580d5b81890447f80ae616820bdd509c0e825ebd0195bcc8d0076901006f673e6a2dc863f959018f91490b5980e29e58517e22a5a3438e3cb416a1a203063560e1420c10263b4db4920941000f01c6ea48461e10a, 0x260506a0278b31c2400c20ab11a3e59f88d9ad2a10304e09701213482d90eac65b0a4128e3029ca733218db130e709008148811f1e9a23e82133974145e8152617e2028e40878ba282961c182064b6111a350ea820cc2021f3355d04b84030b621ac93b21e9de08642ab278a82c683962e4ce4116c62591140a9582d09e9155a747dfb02ad889741251803c2ad859a029328c122403e62e04031060cc2d0ce1040e348beab0e22c3853da1a00263181235314eb802c411c9825480219090eddc0959f492d113666195848299d3060e81908806044f7a019031c2012dc038ab626e1d1da6210c0640e033b9631c60601c19f56619e004184182c6c94c9621a086, 0x3669aa44e4933cba209751eb13a32526a81bf57d0113d8bcbe5c08e5acd6a05043d6566ad07dad3b0964df173be38ac955d429ee00313d89f6a0834960d049227c5789abf6e897fe173288bf2030f62d9b514f1f2be1b427f8111c891c0020b427b892bb0e194595a18043bdad471016825dfe72a9f36e29ac3178a80969fb342da648753e07e7b1364fa10284401a63ae4024f1511b6e9cd2a603ad48cdc01c768303d0498e8317c554fbfe893610eb055c0e3f2a41b74d8a54a8214602e1ce49c31835a693e2480786b3f42387de717490fd258500b938758e10258b676332058c68088168180024a5f43c1e21a11a2ddfecfca1921c418585b26802212008, 0x65f99846349c5062001dd671111b252d010f5f69e50b7082aec094c9bad38a407734e4af8ae7acbe907a8b53c1cbe837725c67f850908d15df853269f3b7cb08755f01f167791c4b0eaa216fe999f69d099071170de95efeea5ef04578f715902fe7845d9f6c3903cd9cfde97b295430861ffd78ab793e09e86765e4596c2d6a669056026495e6c1e84d01cf2619707c2e6fbc9d358f48a7f71e81ec4f2b0bdc0a850368ab97b3974b59fb5502e7309ec7dc7f4dbc617de3b6956be968a3be020c4e243fd577947982b3d9ce21fcd6d6010037e917925d493fabf584f1d4df02557fc073417a1460a37fcc551641a104577d914dc1140400fcddf5c40e614190, 0x186a6a684d76fee5854ad4032649527083b370ed99874ebd61a709e5fbe568806f91f6dd5e6599ac4abff01ecc9d6ef084f5f8fc82150d626cdb22a8788a31a87697ef6cb2e40fe877ffb9d2d238022a02df887dcbebb247be96bb85994880a07d2d9a05fd8af6ac60b00045e73d4b769bcdd2275179d679754bc14939d315407f801ef983fe834711af603fc178b45ffe6e991205bf54f48ac63a85d855c4c07e13cb9139e620c834e29314491ea8bc16064bfd6971860cff22e3ecd40351d865ff16616f8be62b834af828ab87da616e40b9978712ab23142fe0a80565713005842c04810808402ea5a8381621611a0dfeecfc81860c41a2879a2812010018, 0x53245e4822029353805d9721074b25652ba3d5df90b400a45ad009c49245099026b7a49eba85a59d480cdb7343ee6cd6802402dac6148380c4a721602a5390026b4d02004195c244f6ee1840101080298806a3fc2c1a5c906ec7814c5fd18892508581d163833a4ce9380c4a0a3342e0521b760ef9b2d8212a7291c06e9b473c12adb102e10566808aa50109819d63a47c28944d618d70bb396f9bcd9cfbc4d056edc301d28babeb75e60105423c881e834e7b04ef19c965c1ca438c7c0753d2356fc4d9a88a9452027a3b3aaadc8227bfc05cca9692b7a30e29f08915e038483430a7c7416e0a202a610a0a1820c10263a5db6900840000f61604a09441e11a, 0x2c25cfebcb01826bb0c57c628e52fd79a06f45c2448e80c842c08a20b31224140e790891a3055a98d125ed2c428022603525205c88258c6aa9c244600e0c20a801043579808907697eca2103d875242c00ab180589042165272e2a042920a010484c9016a080522c261fa03d5391eac0958a793e4438da9a60020c40a09c244c4381b96b948973e0687e3532a9769269a5269202811400840cc01e208910001a6b74fdf13493e19fc6a77f9b3b9ad3c5a423053b4914270815b78804c2a4a00c52b0fef9d7094f7bde7d5dd2c7c85dfdae40bda709186afa440402244f57c4c86187a7fc80e20e603fb4a0da0e61e00214eb4a15c106104183c918209a20808a, 0x73510626c8195932651678bb08e1750ba2835550744396729d6291490771f396167504cea593a31a79d02f52cf9c09a7878a2a9d5b22bd0f831a886872b1bcac7ba7eb6bb08e172e33af1c2bea183407d6df7c43d7d97cd53c962f4c8f0c2014297c8d462c1838e5c91000975f0118a48a3aa87681bc0ec8769c28c544546c446741f1fb5197e3e0d9652729a5e401ed2ab0b75d3246da8f10d63dc40a0d0f90297386062d16b1a6c7793b953bdd1190999cbbd7a85b7da30e954a00107e9e0652eac4bec31e9579cd8f31afb014c6e7846fbfdb7677efd21056170c008148d83cb063c3e1ec1a60ede34d5f1020c10661b4db48009e1000843e77a48461c10a, 0x676ffc6d0171ce3de0d07c5ab5324273a82d009b8dcf16a3dc9f9528931378146e7bf29569fe5020e05b844c72b8221b333e304e99559ce14ec468287ee618020b7155b8236e9d7deed8a4d21805b508fc0048373d29a12739fc9ccd5cf18880657491719f8c469b0c359b3b297c54f491fad53cb1e4c2cb1c6725c0f8c99f243edbb316de6561b6ae4bf61f6ac61c57dcbebe7b93df9c043f089fc095fac5c242eab4bf59f6f9c928937e3b8316dbe98edac5756562160ad3fee3c43acbf1de2901f6ec0a014f1a034964a62e955deccf37e9873595fac25e3ff2ad5d29eac2369d75e641641a201dc1f4de06000102433b8ad4209e044175b630209661a08e]
def S_OUTER : List Nat := [0xdef3a44db7b5c1460080c9baaa112b3899bca7f9d7176e3cc918d689207b2903eea228e38e5968e225b14fd70bf2a7bc717966f05f393f146c1da2837723e221bf7660fa765d376069e8cc92994c51dff1968be78f168bbaba3ec0d1e0e1d9608c8852902e0904100995ed6006d550063be1a01a1bd71f1f4a231c41f90a95a43c175739de5e3f62d2fc6f64eb3bf923af1faf706edfa6392f523858a0d0e0460fd0526a273b9a4090c65618b4f312ccf0c3f54bcb9ea21a8bc0840f496aa165cf6e68d577f813184be38b7327f860c417b90d875f48712084c170c705596da7dcfc370e17e10605e5fd3001c4101105f2695c9618e10004cd766840a618190, 0x686f1d044bf200747410619034000afd0111101e0903968cc06f054d0697c9542aac9d877f7c7013300b92aa61f80a0dca15924bca0ab5e1b9e62109a237fd2a6b315680e36f5017d6253c183020b48a0a0d642e4939cc9238c681c94ed98814401e98e583917c51c52819d1196814e063ca51133220c7769af06020d6b4dc28196fede7ff640436e86bf23f4754b595580e7c36e4a15c5b63c8a664d42604ca74ed33e6106b4a702af0686e87bc7a7f4252fe22b2ba5aac7cbf43e1dae9b6186cfcf2873e9a5e0004bc6ce5aa7d1d1254d48a7dd441971a63bde0ace85d9b5277d9d122c11a10008edd738106414106750a91f561821041397fa7c004618194, 0x4b56ff8d427f37afd1dab6d33c4bbf4281636f022c951e5099c7930071a1ee0032104a5de99a9e3f22af6d798c9a6227d7a55a5dccd60507886f17c8c98b9d800268ee8db51d13a25b16a4911a4901953362eb8a871feb91a45aeac07bf399a67df392f9ec0dfafb4a0e2dedafeef9c637dcaa02962aab41d197f08c5d5a794a6577a56d4dfb73c6b07a43d6652d7792410f6c9d748b6cab35f9856557a20f1c217b08cfbf7e893f31ad094b79592079e3abfe38d3feebabf26a286c1e482e0c62e8d2dedb0a7273dd8d627fcd310ab65ec48e6d5a4be75b521e01292899056072e27951c0f81c60ad7a7d6d1c40600e70573999c0921c419972edac0840e10c, 0x59e6eb8870fd7e979450035325c3b761a0f537be1c8d6e8d446796a4400463d412a18658f48ef51148577d5fba0782a6dba5d44dc2578012a2f0a7c9f28586a86d89b60bb0984ba53de598b509e9d39e2b678824cb0fa609dc9c6bccb52a1db03fee0af47fe80b3407a66621b9c88a625dc7bd477f08682787fc802dcbf6770635033fffcd761107ff7371dde0714e155d2185b0a52e16d844d43ac893950bd276f8f200cbf468c636dd086f46cd6a45b0b584d424573346eee96b81226b38146ca6ce98ace8bc501203ac336a8691a701444413ccd9e0407db3e1819b8e1672272a3d5d81000c2023a713e80a2101182fbaec6421840c00e32d426c1801e01c, 0x5120764b0084f69980c0f68902aa002a02b2ea545196888e00c808adf30484c424f502d0399d4d9a593cd245e916e2ce4c20422248859108a18492a11b278022080c584301984ad77198880df02840241081326040184bd29245844d669fa134469d075210002bdce410788ee0276486760759061103d5f6f1161868c729e4504283fb044090005098469400868cc18a7061d224b084629be32cbee41c63c10a5c67b541300170bdac0008e08c1043300286bb4ec98b6a264082280dc84a43d0295bccc17996bd2385b626600f5983326e1408fa9011a5392390060082fa26e2722ab919400e0c40207006ac1040200a706739a8e0941c00907004e80840c10c]

def evalSliceQ (idx : Nat) : Nat :=
  let outer := (1 <<< 4) ||| (idx >>> 12)
  let baseQ := evalListXor B_OUTER.reverse outer PART_900
  evalListXor B_INNER (idx &&& 0xfff) baseQ

def evalSliceS (idx : Nat) : Nat :=
  let outer := (1 <<< 4) ||| (idx >>> 12)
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
private theorem basis_syn_0 : checkBasisSyn 0xdf9c0c0001 0x6ad3f70d53728637915d23602ed33fdc0bb08fdcb8d5b64c9b5f190d01775d9048ebbb1f911a9615d283b9b114fe8479782314838b8e95ffb93fb94883705e8a0a886817e11cda146652b8ed33b0748d4606c04ef913910824c733c8efdfa5105a9685f7f16797730000fe6b095c3ff05e3a6a5cd37c8e64d2c8bd81761bac504936ce6d6ae006568de0c10d43b56fb6c09f2d135651fe3039eabde514fac4d83515c078b66b0237f9b669caf438b04f191aca86063ab10575d6cbc03ecfd1c27be12014fdfe0461c87979f4ad5e041015f71c33b485c34a4a39f48d5cbca20a5729d625c18e14400b5556040841e1125f418460c19800007777200010616084 = true := by decide
private theorem basis_syn_1 : checkBasisSyn 0x9cbdf80002 0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e = true := by decide
private theorem basis_syn_2 : checkBasisSyn 0x5119d40004 0x1d8c3900140ca49a1195c4b81f2b3dce231f75f3856a68412fc68ca859a05b04374cff2ba8e0e73819ccebd7b7c364dec25f675ad5190b12cf0828e068bb83aa78933be147e14c9c9a6ea1cbeb894035d791a0f1d1e2cefe281cc6891c6c1cb635ed861cdd6a0caca1bc5f41fb204e66e239ee2ac0a4298b8b47c1cc8a57a52e3e096308271de69065a995cba239386c9e9e46e5b3dac407165121254358cbde0b7b7e718f96cb5e5fc9937ef0ff4bc74fc87f01f5d0eda39609ebac26a57fd21b61e0f2907f3d4a4b096d6001a451d3af732ff92584dfeb5c23f7807930e7ea644f0fb401f802008b1b86f70660a00e13d87305e0980c006fccdd8c9a018182 = true := by decide
private theorem basis_syn_3 : checkBasisSyn 0x4fc1940008 0x73bf9b641f6e992410101651b2535aba0a05106b2d08768bf49d8c2198538f001f368d2d64e5a183994462f6a19920cff25457cb425b957f6fb66120a24dae8a60dd62d107f3d25386af3139e9b8658e328e627eed20deda2e4203c5d9dd2490004284ffa1e13825cdb8c9a1595378004a4a995802325651beda2c457a85f92836ad7d98cd7d6296e90dc022c522d4283c2ead2e750f4c8b2b1ea2648ee7ca4c4a750b4009fbb1d4c66ae5e580d5b81890447f80ae616820bdd509c0e825ebd0195bcc8d0076901006f673e6a2dc863f959018f91490b5980e29e58517e22a5a3438e3cb416a1a203063560e1420c10263b4db4920941000f01c6ea48461e10a = true := by decide
private theorem basis_syn_4 : checkBasisSyn 0x4d46cc0010 0x260506a0278b31c2400c20ab11a3e59f88d9ad2a10304e09701213482d90eac65b0a4128e3029ca733218db130e709008148811f1e9a23e82133974145e8152617e2028e40878ba282961c182064b6111a350ea820cc2021f3355d04b84030b621ac93b21e9de08642ab278a82c683962e4ce4116c62591140a9582d09e9155a747dfb02ad889741251803c2ad859a029328c122403e62e04031060cc2d0ce1040e348beab0e22c3853da1a00263181235314eb802c411c9825480219090eddc0959f492d113666195848299d3060e81908806044f7a019031c2012dc038ab626e1d1da6210c0640e033b9631c60601c19f56619e004184182c6c94c9621a086 = true := by decide
private theorem basis_syn_5 : checkBasisSyn 0xe2bcf40020 0x3669aa44e4933cba209751eb13a32526a81bf57d0113d8bcbe5c08e5acd6a05043d6566ad07dad3b0964df173be38ac955d429ee00313d89f6a0834960d049227c5789abf6e897fe173288bf2030f62d9b514f1f2be1b427f8111c891c0020b427b892bb0e194595a18043bdad471016825dfe72a9f36e29ac3178a80969fb342da648753e07e7b1364fa10284401a63ae4024f1511b6e9cd2a603ad48cdc01c768303d0498e8317c554fbfe893610eb055c0e3f2a41b74d8a54a8214602e1ce49c31835a693e2480786b3f42387de717490fd258500b938758e10258b676332058c68088168180024a5f43c1e21a11a2ddfecfca1921c418585b26802212008 = true := by decide
private theorem basis_syn_6 : checkBasisSyn 0x145d910040 0x65f99846349c5062001dd671111b252d010f5f69e50b7082aec094c9bad38a407734e4af8ae7acbe907a8b53c1cbe837725c67f850908d15df853269f3b7cb08755f01f167791c4b0eaa216fe999f69d099071170de95efeea5ef04578f715902fe7845d9f6c3903cd9cfde97b295430861ffd78ab793e09e86765e4596c2d6a669056026495e6c1e84d01cf2619707c2e6fbc9d358f48a7f71e81ec4f2b0bdc0a850368ab97b3974b59fb5502e7309ec7dc7f4dbc617de3b6956be968a3be020c4e243fd577947982b3d9ce21fcd6d6010037e917925d493fabf584f1d4df02557fc073417a1460a37fcc551641a104577d914dc1140400fcddf5c40e614190 = true := by decide
private theorem basis_syn_7 : checkBasisSyn 0x1e2afd0080 0x186a6a684d76fee5854ad4032649527083b370ed99874ebd61a709e5fbe568806f91f6dd5e6599ac4abff01ecc9d6ef084f5f8fc82150d626cdb22a8788a31a87697ef6cb2e40fe877ffb9d2d238022a02df887dcbebb247be96bb85994880a07d2d9a05fd8af6ac60b00045e73d4b769bcdd2275179d679754bc14939d315407f801ef983fe834711af603fc178b45ffe6e991205bf54f48ac63a85d855c4c07e13cb9139e620c834e29314491ea8bc16064bfd6971860cff22e3ecd40351d865ff16616f8be62b834af828ab87da616e40b9978712ab23142fe0a80565713005842c04810808402ea5a8381621611a0dfeecfc81860c41a2879a2812010018 = true := by decide
private theorem basis_syn_8 : checkBasisSyn 0x94aebc0100 0x53245e4822029353805d9721074b25652ba3d5df90b400a45ad009c49245099026b7a49eba85a59d480cdb7343ee6cd6802402dac6148380c4a721602a5390026b4d02004195c244f6ee1840101080298806a3fc2c1a5c906ec7814c5fd18892508581d163833a4ce9380c4a0a3342e0521b760ef9b2d8212a7291c06e9b473c12adb102e10566808aa50109819d63a47c28944d618d70bb396f9bcd9cfbc4d056edc301d28babeb75e60105423c881e834e7b04ef19c965c1ca438c7c0753d2356fc4d9a88a9452027a3b3aaadc8227bfc05cca9692b7a30e29f08915e038483430a7c7416e0a202a610a0a1820c10263a5db6900840000f61604a09441e11a = true := by decide
private theorem basis_syn_9 : checkBasisSyn 0xd2de150200 0x2c25cfebcb01826bb0c57c628e52fd79a06f45c2448e80c842c08a20b31224140e790891a3055a98d125ed2c428022603525205c88258c6aa9c244600e0c20a801043579808907697eca2103d875242c00ab180589042165272e2a042920a010484c9016a080522c261fa03d5391eac0958a793e4438da9a60020c40a09c244c4381b96b948973e0687e3532a9769269a5269202811400840cc01e208910001a6b74fdf13493e19fc6a77f9b3b9ad3c5a423053b4914270815b78804c2a4a00c52b0fef9d7094f7bde7d5dd2c7c85dfdae40bda709186afa440402244f57c4c86187a7fc80e20e603fb4a0da0e61e00214eb4a15c106104183c918209a20808a = true := by decide
private theorem basis_syn_10 : checkBasisSyn 0x381110400 0x73510626c8195932651678bb08e1750ba2835550744396729d6291490771f396167504cea593a31a79d02f52cf9c09a7878a2a9d5b22bd0f831a886872b1bcac7ba7eb6bb08e172e33af1c2bea183407d6df7c43d7d97cd53c962f4c8f0c2014297c8d462c1838e5c91000975f0118a48a3aa87681bc0ec8769c28c544546c446741f1fb5197e3e0d9652729a5e401ed2ab0b75d3246da8f10d63dc40a0d0f90297386062d16b1a6c7793b953bdd1190999cbbd7a85b7da30e954a00107e9e0652eac4bec31e9579cd8f31afb014c6e7846fbfdb7677efd21056170c008148d83cb063c3e1ec1a60ede34d5f1020c10661b4db48009e1000843e77a48461c10a = true := by decide
private theorem basis_syn_11 : checkBasisSyn 0xdea7310800 0x676ffc6d0171ce3de0d07c5ab5324273a82d009b8dcf16a3dc9f9528931378146e7bf29569fe5020e05b844c72b8221b333e304e99559ce14ec468287ee618020b7155b8236e9d7deed8a4d21805b508fc0048373d29a12739fc9ccd5cf18880657491719f8c469b0c359b3b297c54f491fad53cb1e4c2cb1c6725c0f8c99f243edbb316de6561b6ae4bf61f6ac61c57dcbebe7b93df9c043f089fc095fac5c242eab4bf59f6f9c928937e3b8316dbe98edac5756562160ad3fee3c43acbf1de2901f6ec0a014f1a034964a62e955deccf37e9873595fac25e3ff2ad5d29eac2369d75e641641a201dc1f4de06000102433b8ad4209e044175b630209661a08e = true := by decide
private theorem basis_syn_12 : checkBasisSyn 0xdc18dd1000 0xdef3a44db7b5c1460080c9baaa112b3899bca7f9d7176e3cc918d689207b2903eea228e38e5968e225b14fd70bf2a7bc717966f05f393f146c1da2837723e221bf7660fa765d376069e8cc92994c51dff1968be78f168bbaba3ec0d1e0e1d9608c8852902e0904100995ed6006d550063be1a01a1bd71f1f4a231c41f90a95a43c175739de5e3f62d2fc6f64eb3bf923af1faf706edfa6392f523858a0d0e0460fd0526a273b9a4090c65618b4f312ccf0c3f54bcb9ea21a8bc0840f496aa165cf6e68d577f813184be38b7327f860c417b90d875f48712084c170c705596da7dcfc370e17e10605e5fd3001c4101105f2695c9618e10004cd766840a618190 = true := by decide
private theorem basis_syn_13 : checkBasisSyn 0x69f3582000 0x686f1d044bf200747410619034000afd0111101e0903968cc06f054d0697c9542aac9d877f7c7013300b92aa61f80a0dca15924bca0ab5e1b9e62109a237fd2a6b315680e36f5017d6253c183020b48a0a0d642e4939cc9238c681c94ed98814401e98e583917c51c52819d1196814e063ca51133220c7769af06020d6b4dc28196fede7ff640436e86bf23f4754b595580e7c36e4a15c5b63c8a664d42604ca74ed33e6106b4a702af0686e87bc7a7f4252fe22b2ba5aac7cbf43e1dae9b6186cfcf2873e9a5e0004bc6ce5aa7d1d1254d48a7dd441971a63bde0ace85d9b5277d9d122c11a10008edd738106414106750a91f561821041397fa7c004618194 = true := by decide
private theorem basis_syn_14 : checkBasisSyn 0x55c44c4000 0x4b56ff8d427f37afd1dab6d33c4bbf4281636f022c951e5099c7930071a1ee0032104a5de99a9e3f22af6d798c9a6227d7a55a5dccd60507886f17c8c98b9d800268ee8db51d13a25b16a4911a4901953362eb8a871feb91a45aeac07bf399a67df392f9ec0dfafb4a0e2dedafeef9c637dcaa02962aab41d197f08c5d5a794a6577a56d4dfb73c6b07a43d6652d7792410f6c9d748b6cab35f9856557a20f1c217b08cfbf7e893f31ad094b79592079e3abfe38d3feebabf26a286c1e482e0c62e8d2dedb0a7273dd8d627fcd310ab65ec48e6d5a4be75b521e01292899056072e27951c0f81c60ad7a7d6d1c40600e70573999c0921c419972edac0840e10c = true := by decide
private theorem basis_syn_15 : checkBasisSyn 0x82f16c8000 0x59e6eb8870fd7e979450035325c3b761a0f537be1c8d6e8d446796a4400463d412a18658f48ef51148577d5fba0782a6dba5d44dc2578012a2f0a7c9f28586a86d89b60bb0984ba53de598b509e9d39e2b678824cb0fa609dc9c6bccb52a1db03fee0af47fe80b3407a66621b9c88a625dc7bd477f08682787fc802dcbf6770635033fffcd761107ff7371dde0714e155d2185b0a52e16d844d43ac893950bd276f8f200cbf468c636dd086f46cd6a45b0b584d424573346eee96b81226b38146ca6ce98ace8bc501203ac336a8691a701444413ccd9e0407db3e1819b8e1672272a3d5d81000c2023a713e80a2101182fbaec6421840c00e32d426c1801e01c = true := by decide
private theorem basis_syn_16 : checkBasisSyn 0xb444e0000 0x5120764b0084f69980c0f68902aa002a02b2ea545196888e00c808adf30484c424f502d0399d4d9a593cd245e916e2ce4c20422248859108a18492a11b278022080c584301984ad77198880df02840241081326040184bd29245844d669fa134469d075210002bdce410788ee0276486760759061103d5f6f1161868c729e4504283fb044090005098469400868cc18a7061d224b084629be32cbee41c63c10a5c67b541300170bdac0008e08c1043300286bb4ec98b6a264082280dc84a43d0295bccc17996bd2385b626600f5983326e1408fa9011a5392390060082fa26e2722ab919400e0c40207006ac1040200a706739a8e0941c00907004e80840c10c = true := by decide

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
      | 0, _ => exact basis_syn_16
      | 1, _ => exact basis_syn_15
      | 2, _ => exact basis_syn_14
      | 3, _ => exact basis_syn_13
      | 4, _ => exact basis_syn_12
    · intro b r hb1 hb2 hr
      exact checkPartSyn900_spec PART_900 PART_SYN_900 part900_syn b r hb1 hb2 hr

private theorem baseQ_eq_4 : evalListXor B_OUTER.reverse 20 PART_900 = 0x48dbce4000 := by decide
private theorem baseS_eq_4 : evalListXor S_OUTER.reverse 20 PART_SYN_900 = 0x5ccb6d0dd5f37f85d04ac809b8790a1a0b39a2e50db7fe72ec1b85614f4541546bc7cbdc7c79d7a4fa5d761d499b4a8d29f51cf8463d2273574162891c4fdaa01236dcd4b6ecd8912fd19cb0c985542b92d7c5feaae3116ab72b9745392605b214d9966871f0fabde485f548e6751db675dc834c90e155773755b4a8fbbad9102543b3fdc86a8016906ef21bea4fb40f7261f853b08e28a8dee31b61998805ce6966b9e78f7370993d13ac0bf518d251c398006259f0928bc17463cdd685941e7ebcf6cf0e6c7a12497104ce0f781d9fae508a26121240e961a5f4adec45966a31cbcbf0c0921620b5ec7ee70621200e64fb621481160c41ad1329488860a092 := by decide
private theorem chunk_4_0 : checkChunk [511, 991, 1279, 1759, 2479, 2551, 2959, 3031, 3247, 3727] S_INNER_10 0 0x5ccb6d0dd5f37f85d04ac809b8790a1a0b39a2e50db7fe72ec1b85614f4541546bc7cbdc7c79d7a4fa5d761d499b4a8d29f51cf8463d2273574162891c4fdaa01236dcd4b6ecd8912fd19cb0c985542b92d7c5feaae3116ab72b9745392605b214d9966871f0fabde485f548e6751db675dc834c90e155773755b4a8fbbad9102543b3fdc86a8016906ef21bea4fb40f7261f853b08e28a8dee31b61998805ce6966b9e78f7370993d13ac0bf518d251c398006259f0928bc17463cdd685941e7ebcf6cf0e6c7a12497104ce0f781d9fae508a26121240e961a5f4adec45966a31cbcbf0c0921620b5ec7ee70621200e64fb621481160c41ad1329488860a092 = true := by decide
private theorem chunk_4_1 : checkChunk [511, 991, 1279, 1759, 2479, 2551, 2959, 3031, 3247, 3727] S_INNER_10 1 0x53f9a2005a1eb5a0411aecc1051900e0218670c1306b28bc1d801125142197943420560c69ffe12fa8cec0feb61ce682f4924e028d41a61c66fb0b288e06322272f6de11b6644a83487c851513ad45a46459269816f94e9891ae8040a224a436421f17eb107755da2d35f2e69c6f64664df65d0883068652fa0f0ccdd70436645b772b654f93e0c0ef86323d2fc8a9b7a2900d3dd2d19033149105c00b1c0f86346633bf7009c16ccae920e409c15a085acab5a4db2a6aae08b7ca4cd0eabe0a4090fac367e46e2381b027a9816e0fa13aa7c2cce647b421001c152c624f887027d1bd2e81760c40848f3fed1021e01c0dc67d38a19a08410c2f47ac1421818c = true := by decide
private theorem chunk_4_2 : checkChunk [511, 991, 1279, 1759, 2479, 2551, 2959, 3031, 3247, 3727] S_INNER_10 2 0x36189a008681f9b24117eb6996aa35c600892d39b562483e77449c6c4e321cc4232c70c3ed6341b128decfac5d65cef451d6087bcdb3b78cee7edbc19f3f842a18beb4c357f002854983245dfa3520a6d4d105b053f0806293eca48dd6f9a0a24e4f139f80976dcee4850b23ef2922462be6e910439ddb13e59d09298da175406c757d90a28a86401d8e3316a9fadbb9b2fed540e6dfd698e709a6848d72c1165c73799f391872aec4a5c5c10120621eda82cae45fca238eb4a2a80de84a45dc055dd6dbf3927e7381087d3aa226198fbba79615a69783a32b9c0020b0f9346066e21dd5011c0260beb928e30e60c11c3bbae674408e0c41da6409489801c016 = true := by decide
private theorem chunk_4_3 : checkChunk [511, 991, 1279, 1759, 2479, 2551, 2959, 3031, 3247, 3727] S_INNER_10 3 0x392a550d096c3397d047cfa12bca3f3c2a36ff1d88be9ef086df08281556ca047ccbed13f8e5773a7a4d794fa2e262fb8cb15a8106cf33e3dfc4b2600d766ca8787eb606577890972e2e3df8201d3129225fe6d6efeadf90b569b3884dfb01261889921ce110c2a92d350c8d95335b9613cc3754507a083628c7b14ca11f9a341241e5082573e6966266f3306c7dc601620f202e84806e032d7bb8251fe6cb5e0173f3c7c662c35b335f492efdf9ea4743d07f22dd10dbab7d61018cee256fc83b71dad79a1a6a4249c95e5d2c300bb12f50deff52c2776b4a25e1a13ef32a7a70f86b0b40f818008fda69e91860010e5287f958600208417b5867ac0440e108 = true := by decide
theorem chunk_4 : checkChunk [511, 991, 1279, 1759, 2479, 2551, 2959, 3031, 3247, 3727] S_INNER 0 0x5ccb6d0dd5f37f85d04ac809b8790a1a0b39a2e50db7fe72ec1b85614f4541546bc7cbdc7c79d7a4fa5d761d499b4a8d29f51cf8463d2273574162891c4fdaa01236dcd4b6ecd8912fd19cb0c985542b92d7c5feaae3116ab72b9745392605b214d9966871f0fabde485f548e6751db675dc834c90e155773755b4a8fbbad9102543b3fdc86a8016906ef21bea4fb40f7261f853b08e28a8dee31b61998805ce6966b9e78f7370993d13ac0bf518d251c398006259f0928bc17463cdd685941e7ebcf6cf0e6c7a12497104ce0f781d9fae508a26121240e961a5f4adec45966a31cbcbf0c0921620b5ec7ee70621200e64fb621481160c41ad1329488860a092 = true := by
  have hx0 : (0x5ccb6d0dd5f37f85d04ac809b8790a1a0b39a2e50db7fe72ec1b85614f4541546bc7cbdc7c79d7a4fa5d761d499b4a8d29f51cf8463d2273574162891c4fdaa01236dcd4b6ecd8912fd19cb0c985542b92d7c5feaae3116ab72b9745392605b214d9966871f0fabde485f548e6751db675dc834c90e155773755b4a8fbbad9102543b3fdc86a8016906ef21bea4fb40f7261f853b08e28a8dee31b61998805ce6966b9e78f7370993d13ac0bf518d251c398006259f0928bc17463cdd685941e7ebcf6cf0e6c7a12497104ce0f781d9fae508a26121240e961a5f4adec45966a31cbcbf0c0921620b5ec7ee70621200e64fb621481160c41ad1329488860a092 ^^^ 0x6ad3f70d53728637915d23602ed33fdc0bb08fdcb8d5b64c9b5f190d01775d9048ebbb1f911a9615d283b9b114fe8479782314838b8e95ffb93fb94883705e8a0a886817e11cda146652b8ed33b0748d4606c04ef913910824c733c8efdfa5105a9685f7f16797730000fe6b095c3ff05e3a6a5cd37c8e64d2c8bd81761bac504936ce6d6ae006568de0c10d43b56fb6c09f2d135651fe3039eabde514fac4d83515c078b66b0237f9b669caf438b04f191aca86063ab10575d6cbc03ecfd1c27be12014fdfe0461c87979f4ad5e041015f71c33b485c34a4a39f48d5cbca20a5729d625c18e14400b5556040841e1125f418460c19800007777200010616084) = 0x36189a008681f9b24117eb6996aa35c600892d39b562483e77449c6c4e321cc4232c70c3ed6341b128decfac5d65cef451d6087bcdb3b78cee7edbc19f3f842a18beb4c357f002854983245dfa3520a6d4d105b053f0806293eca48dd6f9a0a24e4f139f80976dcee4850b23ef2922462be6e910439ddb13e59d09298da175406c757d90a28a86401d8e3316a9fadbb9b2fed540e6dfd698e709a6848d72c1165c73799f391872aec4a5c5c10120621eda82cae45fca238eb4a2a80de84a45dc055dd6dbf3927e7381087d3aa226198fbba79615a69783a32b9c0020b0f9346066e21dd5011c0260beb928e30e60c11c3bbae674408e0c41da6409489801c016 := by decide
  have hx1 : (0x5ccb6d0dd5f37f85d04ac809b8790a1a0b39a2e50db7fe72ec1b85614f4541546bc7cbdc7c79d7a4fa5d761d499b4a8d29f51cf8463d2273574162891c4fdaa01236dcd4b6ecd8912fd19cb0c985542b92d7c5feaae3116ab72b9745392605b214d9966871f0fabde485f548e6751db675dc834c90e155773755b4a8fbbad9102543b3fdc86a8016906ef21bea4fb40f7261f853b08e28a8dee31b61998805ce6966b9e78f7370993d13ac0bf518d251c398006259f0928bc17463cdd685941e7ebcf6cf0e6c7a12497104ce0f781d9fae508a26121240e961a5f4adec45966a31cbcbf0c0921620b5ec7ee70621200e64fb621481160c41ad1329488860a092 ^^^ 0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e) = 0x53f9a2005a1eb5a0411aecc1051900e0218670c1306b28bc1d801125142197943420560c69ffe12fa8cec0feb61ce682f4924e028d41a61c66fb0b288e06322272f6de11b6644a83487c851513ad45a46459269816f94e9891ae8040a224a436421f17eb107755da2d35f2e69c6f64664df65d0883068652fa0f0ccdd70436645b772b654f93e0c0ef86323d2fc8a9b7a2900d3dd2d19033149105c00b1c0f86346633bf7009c16ccae920e409c15a085acab5a4db2a6aae08b7ca4cd0eabe0a4090fac367e46e2381b027a9816e0fa13aa7c2cce647b421001c152c624f887027d1bd2e81760c40848f3fed1021e01c0dc67d38a19a08410c2f47ac1421818c := by decide
  have hx2 : (0x36189a008681f9b24117eb6996aa35c600892d39b562483e77449c6c4e321cc4232c70c3ed6341b128decfac5d65cef451d6087bcdb3b78cee7edbc19f3f842a18beb4c357f002854983245dfa3520a6d4d105b053f0806293eca48dd6f9a0a24e4f139f80976dcee4850b23ef2922462be6e910439ddb13e59d09298da175406c757d90a28a86401d8e3316a9fadbb9b2fed540e6dfd698e709a6848d72c1165c73799f391872aec4a5c5c10120621eda82cae45fca238eb4a2a80de84a45dc055dd6dbf3927e7381087d3aa226198fbba79615a69783a32b9c0020b0f9346066e21dd5011c0260beb928e30e60c11c3bbae674408e0c41da6409489801c016 ^^^ 0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e) = 0x392a550d096c3397d047cfa12bca3f3c2a36ff1d88be9ef086df08281556ca047ccbed13f8e5773a7a4d794fa2e262fb8cb15a8106cf33e3dfc4b2600d766ca8787eb606577890972e2e3df8201d3129225fe6d6efeadf90b569b3884dfb01261889921ce110c2a92d350c8d95335b9613cc3754507a083628c7b14ca11f9a341241e5082573e6966266f3306c7dc601620f202e84806e032d7bb8251fe6cb5e0173f3c7c662c35b335f492efdf9ea4743d07f22dd10dbab7d61018cee256fc83b71dad79a1a6a4249c95e5d2c300bb12f50deff52c2776b4a25e1a13ef32a7a70f86b0b40f818008fda69e91860010e5287f958600208417b5867ac0440e108 := by decide
  have h01 : checkChunk [511, 991, 1279, 1759, 2479, 2551, 2959, 3031, 3247, 3727] (0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e :: S_INNER_10) 0 0x5ccb6d0dd5f37f85d04ac809b8790a1a0b39a2e50db7fe72ec1b85614f4541546bc7cbdc7c79d7a4fa5d761d499b4a8d29f51cf8463d2273574162891c4fdaa01236dcd4b6ecd8912fd19cb0c985542b92d7c5feaae3116ab72b9745392605b214d9966871f0fabde485f548e6751db675dc834c90e155773755b4a8fbbad9102543b3fdc86a8016906ef21bea4fb40f7261f853b08e28a8dee31b61998805ce6966b9e78f7370993d13ac0bf518d251c398006259f0928bc17463cdd685941e7ebcf6cf0e6c7a12497104ce0f781d9fae508a26121240e961a5f4adec45966a31cbcbf0c0921620b5ec7ee70621200e64fb621481160c41ad1329488860a092 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_4_0, by rw [hx1]; exact chunk_4_1⟩
  have h23 : checkChunk [511, 991, 1279, 1759, 2479, 2551, 2959, 3031, 3247, 3727] (0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e :: S_INNER_10) 1 0x36189a008681f9b24117eb6996aa35c600892d39b562483e77449c6c4e321cc4232c70c3ed6341b128decfac5d65cef451d6087bcdb3b78cee7edbc19f3f842a18beb4c357f002854983245dfa3520a6d4d105b053f0806293eca48dd6f9a0a24e4f139f80976dcee4850b23ef2922462be6e910439ddb13e59d09298da175406c757d90a28a86401d8e3316a9fadbb9b2fed540e6dfd698e709a6848d72c1165c73799f391872aec4a5c5c10120621eda82cae45fca238eb4a2a80de84a45dc055dd6dbf3927e7381087d3aa226198fbba79615a69783a32b9c0020b0f9346066e21dd5011c0260beb928e30e60c11c3bbae674408e0c41da6409489801c016 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_4_2, by rw [hx2]; exact chunk_4_3⟩
  change checkChunk [511, 991, 1279, 1759, 2479, 2551, 2959, 3031, 3247, 3727] (0x6ad3f70d53728637915d23602ed33fdc0bb08fdcb8d5b64c9b5f190d01775d9048ebbb1f911a9615d283b9b114fe8479782314838b8e95ffb93fb94883705e8a0a886817e11cda146652b8ed33b0748d4606c04ef913910824c733c8efdfa5105a9685f7f16797730000fe6b095c3ff05e3a6a5cd37c8e64d2c8bd81761bac504936ce6d6ae006568de0c10d43b56fb6c09f2d135651fe3039eabde514fac4d83515c078b66b0237f9b669caf438b04f191aca86063ab10575d6cbc03ecfd1c27be12014fdfe0461c87979f4ad5e041015f71c33b485c34a4a39f48d5cbca20a5729d625c18e14400b5556040841e1125f418460c19800007777200010616084 :: 0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e :: S_INNER_10) 0 0x5ccb6d0dd5f37f85d04ac809b8790a1a0b39a2e50db7fe72ec1b85614f4541546bc7cbdc7c79d7a4fa5d761d499b4a8d29f51cf8463d2273574162891c4fdaa01236dcd4b6ecd8912fd19cb0c985542b92d7c5feaae3116ab72b9745392605b214d9966871f0fabde485f548e6751db675dc834c90e155773755b4a8fbbad9102543b3fdc86a8016906ef21bea4fb40f7261f853b08e28a8dee31b61998805ce6966b9e78f7370993d13ac0bf518d251c398006259f0928bc17463cdd685941e7ebcf6cf0e6c7a12497104ce0f781d9fae508a26121240e961a5f4adec45966a31cbcbf0c0921620b5ec7ee70621200e64fb621481160c41ad1329488860a092 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_4_hit_0_q : evalListXor B_INNER 511 0x48dbce4000 = 0x39c1874ff8 := by decide
private theorem chunk_4_hit_0_a : checkWit900 0x39c1874ff8 false 0 [0, 3, 7, 27, 10, 44, 61, 78] [] = true := by decide
private theorem chunk_4_hit_0_b : checkWit900 (sig900Inv 0x39c1874ff8) false 0 [0, 5, 7, 24, 9, 35, 39, 56, 22, 73] [] = true := by decide
private theorem chunk_4_hit_1_q : evalListXor B_INNER 991 0x48dbce4000 = 0x7c85c24fbc := by decide
private theorem chunk_4_hit_1_a : checkWit900 0x7c85c24fbc true 30 [0, 3, 5, 56, 7, 24, 27, 30, 47, 18, 37, 39, 66, 33, 44, 64] [4, 5, 14, 21, 22, 23, 24, 25, 33, 39, 51, 52, 55, 60, 63, 67, 76, 77, 78, 79, 80, 81, 82, 83, 87, 97, 99, 101, 102, 105, 113, 114, 122, 124, 126, 129, 130, 136, 137, 138, 139, 145, 149] = true := by decide
private theorem chunk_4_hit_1_b : checkWit900 (sig900Inv 0x7c85c24fbc) true 90 [0, 5, 9, 16, 12, 13, 29, 28, 33, 15, 82, 81, 39, 61, 62] [1, 2, 6, 18, 19, 28, 31, 32, 35, 37, 40, 45, 47, 48, 52, 55, 56, 64, 74, 77, 78, 79, 86, 89, 90, 93, 97, 99, 100, 105, 107, 108, 111, 113, 114, 125, 127, 128, 130, 133, 137, 138, 141] = true := by decide
private theorem chunk_4_hit_2_q : evalListXor B_INNER 1279 0x48dbce4000 = 0xeabdeb4ff2 := by decide
private theorem chunk_4_hit_2_a : checkWit900 0xeabdeb4ff2 false 0 [0, 3, 7, 34, 10, 15, 24, 78, 74] [] = true := by decide
private theorem chunk_4_hit_2_b : checkWit900 (sig900Inv 0xeabdeb4ff2) false 0 [0, 5, 9, 22, 39, 56, 73] [] = true := by decide
private theorem chunk_4_hit_3_q : evalListXor B_INNER 1759 0x48dbce4000 = 0xaff9ae4fb6 := by decide
private theorem chunk_4_hit_3_a : checkWit900 0xaff9ae4fb6 false 0 [0, 3, 6, 15, 7, 25, 33, 56, 76, 48] [] = true := by decide
private theorem chunk_4_hit_3_b : checkWit900 (sig900Inv 0xaff9ae4fb6) false 0 [0, 3, 5, 9, 7, 24, 28, 50, 38, 59] [] = true := by decide
private theorem chunk_4_hit_4_q : evalListXor B_INNER 2479 0x48dbce4000 = 0x1acb824f59 := by decide
private theorem chunk_4_hit_4_a : checkWit900 0x1acb824f59 false 0 [0, 3, 6, 15, 24, 74, 78] [] = true := by decide
private theorem chunk_4_hit_4_b : checkWit900 (sig900Inv 0x1acb824f59) false 0 [0, 3, 5, 9, 59, 73, 63] [] = true := by decide
private theorem chunk_4_hit_5_q : evalListXor B_INNER 2551 0x48dbce4000 = 0x72f3374ef9 := by decide
private theorem chunk_4_hit_5_a : checkWit900 0x72f3374ef9 true 204 [0, 1, 3, 26, 70, 7, 12, 78, 24, 58, 20, 71, 43] [2, 5, 8, 16, 17, 22, 25, 26, 29, 42, 45, 48, 49, 54, 55, 57, 62, 64, 70, 74, 75, 76, 79, 83, 84, 85, 87, 88, 94, 103, 104, 108, 110, 112, 115, 118, 127, 129, 133, 136, 142, 144, 150] = true := by decide
private theorem chunk_4_hit_5_b : checkWit900 (sig900Inv 0x72f3374ef9) true 232 [0, 5, 6, 50, 10, 33, 74, 12, 13, 67, 56, 64, 15, 24, 38, 53] [1, 5, 8, 15, 16, 18, 23, 27, 32, 39, 42, 45, 51, 52, 56, 58, 60, 62, 70, 76, 78, 82, 84, 93, 95, 98, 100, 103, 104, 109, 110, 113, 117, 119, 121, 123, 124, 138, 143, 144, 150, 153, 154] = true := by decide
private theorem chunk_4_hit_6_q : evalListXor B_INNER 2959 0x48dbce4000 = 0x5f8fc74f1d := by decide
private theorem chunk_4_hit_6_a : checkWit900 0x5f8fc74f1d false 0 [0, 3, 4, 18, 41, 61, 33] [] = true := by decide
private theorem chunk_4_hit_6_b : checkWit900 (sig900Inv 0x5f8fc74f1d) false 0 [0, 2, 5, 12, 9, 59, 63, 73] [] = true := by decide
private theorem chunk_4_hit_7_q : evalListXor B_INNER 3031 0x48dbce4000 = 0x37b7724ebd := by decide
private theorem chunk_4_hit_7_a : checkWit900 0x37b7724ebd true 131 [0, 3, 7, 27, 8, 10, 42, 55, 31, 76, 44, 26, 75] [2, 8, 15, 17, 22, 24, 26, 27, 29, 39, 42, 48, 53, 54, 57, 64, 65, 70, 74, 76, 79, 83, 85, 86, 88, 94, 95, 98, 103, 108, 110, 114, 115, 118, 123, 126, 127, 128, 131, 133, 142, 144, 153] = true := by decide
private theorem chunk_4_hit_7_b : checkWit900 (sig900Inv 0x37b7724ebd) true 227 [0, 4, 5, 51, 8, 39, 12, 79, 38, 83, 21, 23, 50, 13, 29] [1, 2, 5, 8, 15, 16, 19, 23, 27, 33, 39, 42, 45, 51, 53, 56, 59, 60, 63, 64, 70, 74, 78, 82, 84, 92, 95, 98, 101, 102, 104, 108, 110, 112, 116, 119, 121, 122, 124, 139, 143, 150, 153] = true := by decide
private theorem chunk_4_hit_8_q : evalListXor B_INNER 3247 0x48dbce4000 = 0xc9b7ee4f53 := by decide
private theorem chunk_4_hit_8_a : checkWit900 0xc9b7ee4f53 false 0 [0, 3, 7, 48, 9, 10, 15, 24, 12, 74, 26] [] = true := by decide
private theorem chunk_4_hit_8_b : checkWit900 (sig900Inv 0xc9b7ee4f53) false 0 [0, 5, 6, 7, 24, 28, 59, 38, 50] [] = true := by decide
private theorem chunk_4_hit_9_q : evalListXor B_INNER 3727 0x48dbce4000 = 0x8cf3ab4f17 := by decide
private theorem chunk_4_hit_9_a : checkWit900 0x8cf3ab4f17 true 93 [0, 3, 5, 55, 7, 24, 44, 70, 10, 38, 56, 52, 15, 26, 42, 59] [4, 14, 15, 20, 21, 22, 23, 24, 33, 45, 49, 51, 52, 55, 63, 73, 76, 77, 78, 79, 80, 82, 83, 86, 87, 99, 101, 102, 105, 107, 113, 114, 121, 122, 124, 128, 129, 130, 131, 134, 143, 145, 152] = true := by decide
private theorem chunk_4_hit_9_b : checkWit900 (sig900Inv 0x8cf3ab4f17) true 12 [0, 5, 9, 22, 12, 13, 29, 21, 19, 24, 45, 83, 38, 28, 32, 70] [1, 2, 13, 19, 25, 28, 31, 35, 37, 40, 43, 45, 47, 48, 55, 56, 63, 64, 75, 76, 78, 79, 89, 91, 92, 93, 97, 103, 105, 107, 111, 114, 117, 121, 122, 125, 127, 130, 133, 137, 138, 139, 141] = true := by decide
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
  have hqeq : evalSliceQ ((4 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x48dbce4000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 4 = 20 from rfl, baseQ_eq_4]
  have hseq : evalSliceS ((4 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x5ccb6d0dd5f37f85d04ac809b8790a1a0b39a2e50db7fe72ec1b85614f4541546bc7cbdc7c79d7a4fa5d761d499b4a8d29f51cf8463d2273574162891c4fdaa01236dcd4b6ecd8912fd19cb0c985542b92d7c5feaae3116ab72b9745392605b214d9966871f0fabde485f548e6751db675dc834c90e155773755b4a8fbbad9102543b3fdc86a8016906ef21bea4fb40f7261f853b08e28a8dee31b61998805ce6966b9e78f7370993d13ac0bf518d251c398006259f0928bc17463cdd685941e7ebcf6cf0e6c7a12497104ce0f781d9fae508a26121240e961a5f4adec45966a31cbcbf0c0921620b5ec7ee70621200e64fb621481160c41ad1329488860a092 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 4 = 20 from rfl, baseS_eq_4]
  have hcc := checkChunk_spec [511, 991, 1279, 1759, 2479, 2551, 2959, 3031, 3247, 3727] S_INNER 0 0x5ccb6d0dd5f37f85d04ac809b8790a1a0b39a2e50db7fe72ec1b85614f4541546bc7cbdc7c79d7a4fa5d761d499b4a8d29f51cf8463d2273574162891c4fdaa01236dcd4b6ecd8912fd19cb0c985542b92d7c5feaae3116ab72b9745392605b214d9966871f0fabde485f548e6751db675dc834c90e155773755b4a8fbbad9102543b3fdc86a8016906ef21bea4fb40f7261f853b08e28a8dee31b61998805ce6966b9e78f7370993d13ac0bf518d251c398006259f0928bc17463cdd685941e7ebcf6cf0e6c7a12497104ce0f781d9fae508a26121240e961a5f4adec45966a31cbcbf0c0921620b5ec7ee70621200e64fb621481160c41ad1329488860a092 chunk_4 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((4 <<< 12) ||| idx12)) (evalSliceS ((4 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([511, 991, 1279, 1759, 2479, 2551, 2959, 3031, 3247, 3727] : List Nat) := by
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
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · rw [hqeq, chunk_4_hit_5_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_5_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_5_b α hα
    · rw [hqeq, chunk_4_hit_6_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_6_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_6_b α hα
    · rw [hqeq, chunk_4_hit_7_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_7_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_7_b α hα
    · rw [hqeq, chunk_4_hit_8_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_8_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_8_b α hα
    · rw [hqeq, chunk_4_hit_9_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_9_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_4_hit_9_b α hα

private theorem baseQ_eq_5 : evalListXor B_OUTER.reverse 21 PART_900 = 0x94c3135000 := by decide
private theorem baseS_eq_5 : evalListXor S_OUTER.reverse 21 PART_SYN_900 = 0x512457490e882391b042c49212d818a982a2689a90c68891208a0809dd42f3c4552de952449c412ad80662e0392460f6eee28a9743ceb1821180b8a12b3de48209c1badb11890be7294f1079e01191366dcead40d21279d11c887b48272818241c11134173106afce41cab9ee61848b61662994d315c2486c3f7856ce42a704a6682c68e558f63e0bd4134eda4fc0b9d489002a4b663d2cb4c1638e413850bca099bbcc12d00c93d341fc96a7e57e37d0c943f36e54978aa69c86b8d22133e08224a10425913fb23cdcf3c793d079b93ef2b1afe67e6c7fb69e9e3a19c1000b04c04088021ec0640ebb3ade71a60211e3bddf7dde0981c41e1c44fcc82012102 := by decide
private theorem chunk_5_0 : checkChunk [616, 1686, 2385, 2797, 3656] S_INNER_10 0 0x512457490e882391b042c49212d818a982a2689a90c68891208a0809dd42f3c4552de952449c412ad80662e0392460f6eee28a9743ceb1821180b8a12b3de48209c1badb11890be7294f1079e01191366dcead40d21279d11c887b48272818241c11134173106afce41cab9ee61848b61662994d315c2486c3f7856ce42a704a6682c68e558f63e0bd4134eda4fc0b9d489002a4b663d2cb4c1638e413850bca099bbcc12d00c93d341fc96a7e57e37d0c943f36e54978aa69c86b8d22133e08224a10425913fb23cdcf3c793d079b93ef2b1afe67e6c7fb69e9e3a19c1000b04c04088021ec0640ebb3ade71a60211e3bddf7dde0981c41e1c44fcc82012102 = true := by decide
private theorem chunk_5_1 : checkChunk [616, 1686, 2385, 2797, 3656] S_INNER_10 1 0x5e1698448165e9b42112e05aafb81253a81dbabead1a5e5fd1119c4d862625040aca7482511a77a18a95d403c6a3ccf93385d86d88b235ed203ad100b9740c006901b81e110199f54ee209dc3a3980b99b404e266e0826233a0d6c4dbc2ab9a04ad792c21297c59b2dacac309c0231662e48470922bbf7a30ead3d09c8949f3e18b65e16d2760336c2a9f4cb617b16259861f7cad43c6a508664264581110182549b3699d27a78c8c3e54585828e6b2495c68af06793808fa00bc20c247c141c1c661c4e309bef12050e1f1eb31189ad7bdc521493b3333308500220121a1eaa5a1e7e5e60081c20dad0eced0c60e10c52e0e8f1c014184140f821281e40001c = true := by decide
private theorem chunk_5_2 : checkChunk [616, 1686, 2385, 2797, 3656] S_INNER_10 2 0x3bf7a0445dfaa5a6211fe7f23c0b27758912e74628133eddbbd51104dc35ae541dc6524dd586d73f0a85db512ddae48f96c19e14c840247da8bf01e9a84dba080349d2ccf095d1f34f1da894d3a1e5bb2bc86d0e2b01e8d9384f4880c8f7bd34468796b68277fd8fe41c55f5ef4477464858f311e220aae2113f38ed9231dc1a2fb408e33f6f65b630a1f5e0e749642b880f2fb7e0322cfb75fc8501077fcf123c8e7cb99b6bcb0acda9a0a08a6f5332158ef5b0e373c9af1c1ea04d1cdcefca59ab3056a4edff4205b6458d90599f83fadc06cdd36304b123d0172cc0aca2ba1b2ddea5e0621200e0e6fbe31221c00c649c73bd21001c4196b36fcc92604186 = true := by decide
private theorem chunk_5_3 : checkChunk [616, 1686, 2385, 2797, 3656] S_INNER_10 3 0x34c56f49d2176f83b04fc33a816b2d8fa3ad356215cfe8134a4e8540875178944221cf9dc000e1b458166db2d25d48804ba6ccee033ca012990568483a04528a6389d009f01d43e128b0b1310989f434dd468e68971bb72b1eca5f8553f51cb010411735e3f052e82dac525b955e0e9670722d55f1c779c7dc658088be8f336e5180907bb89605604f4935c622ce799358fedad9826d9460bf8e9ba095ebc55a618ef6e164117aff3a532c4f76b6db6b8cdc407661a9318ad5dd09cc1ab3c5de67873c5acd65eb73cd7766ea1e4f8dbd6e2b4e272736f0794269f6ad4ea6bca00d37a87ba1860860d185bae90421001e0da16c91018c1841378f01280e216098 = true := by decide
theorem chunk_5 : checkChunk [616, 1686, 2385, 2797, 3656] S_INNER 0 0x512457490e882391b042c49212d818a982a2689a90c68891208a0809dd42f3c4552de952449c412ad80662e0392460f6eee28a9743ceb1821180b8a12b3de48209c1badb11890be7294f1079e01191366dcead40d21279d11c887b48272818241c11134173106afce41cab9ee61848b61662994d315c2486c3f7856ce42a704a6682c68e558f63e0bd4134eda4fc0b9d489002a4b663d2cb4c1638e413850bca099bbcc12d00c93d341fc96a7e57e37d0c943f36e54978aa69c86b8d22133e08224a10425913fb23cdcf3c793d079b93ef2b1afe67e6c7fb69e9e3a19c1000b04c04088021ec0640ebb3ade71a60211e3bddf7dde0981c41e1c44fcc82012102 = true := by
  have hx0 : (0x512457490e882391b042c49212d818a982a2689a90c68891208a0809dd42f3c4552de952449c412ad80662e0392460f6eee28a9743ceb1821180b8a12b3de48209c1badb11890be7294f1079e01191366dcead40d21279d11c887b48272818241c11134173106afce41cab9ee61848b61662994d315c2486c3f7856ce42a704a6682c68e558f63e0bd4134eda4fc0b9d489002a4b663d2cb4c1638e413850bca099bbcc12d00c93d341fc96a7e57e37d0c943f36e54978aa69c86b8d22133e08224a10425913fb23cdcf3c793d079b93ef2b1afe67e6c7fb69e9e3a19c1000b04c04088021ec0640ebb3ade71a60211e3bddf7dde0981c41e1c44fcc82012102 ^^^ 0x6ad3f70d53728637915d23602ed33fdc0bb08fdcb8d5b64c9b5f190d01775d9048ebbb1f911a9615d283b9b114fe8479782314838b8e95ffb93fb94883705e8a0a886817e11cda146652b8ed33b0748d4606c04ef913910824c733c8efdfa5105a9685f7f16797730000fe6b095c3ff05e3a6a5cd37c8e64d2c8bd81761bac504936ce6d6ae006568de0c10d43b56fb6c09f2d135651fe3039eabde514fac4d83515c078b66b0237f9b669caf438b04f191aca86063ab10575d6cbc03ecfd1c27be12014fdfe0461c87979f4ad5e041015f71c33b485c34a4a39f48d5cbca20a5729d625c18e14400b5556040841e1125f418460c19800007777200010616084) = 0x3bf7a0445dfaa5a6211fe7f23c0b27758912e74628133eddbbd51104dc35ae541dc6524dd586d73f0a85db512ddae48f96c19e14c840247da8bf01e9a84dba080349d2ccf095d1f34f1da894d3a1e5bb2bc86d0e2b01e8d9384f4880c8f7bd34468796b68277fd8fe41c55f5ef4477464858f311e220aae2113f38ed9231dc1a2fb408e33f6f65b630a1f5e0e749642b880f2fb7e0322cfb75fc8501077fcf123c8e7cb99b6bcb0acda9a0a08a6f5332158ef5b0e373c9af1c1ea04d1cdcefca59ab3056a4edff4205b6458d90599f83fadc06cdd36304b123d0172cc0aca2ba1b2ddea5e0621200e0e6fbe31221c00c649c73bd21001c4196b36fcc92604186 := by decide
  have hx1 : (0x512457490e882391b042c49212d818a982a2689a90c68891208a0809dd42f3c4552de952449c412ad80662e0392460f6eee28a9743ceb1821180b8a12b3de48209c1badb11890be7294f1079e01191366dcead40d21279d11c887b48272818241c11134173106afce41cab9ee61848b61662994d315c2486c3f7856ce42a704a6682c68e558f63e0bd4134eda4fc0b9d489002a4b663d2cb4c1638e413850bca099bbcc12d00c93d341fc96a7e57e37d0c943f36e54978aa69c86b8d22133e08224a10425913fb23cdcf3c793d079b93ef2b1afe67e6c7fb69e9e3a19c1000b04c04088021ec0640ebb3ade71a60211e3bddf7dde0981c41e1c44fcc82012102 ^^^ 0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e) = 0x5e1698448165e9b42112e05aafb81253a81dbabead1a5e5fd1119c4d862625040aca7482511a77a18a95d403c6a3ccf93385d86d88b235ed203ad100b9740c006901b81e110199f54ee209dc3a3980b99b404e266e0826233a0d6c4dbc2ab9a04ad792c21297c59b2dacac309c0231662e48470922bbf7a30ead3d09c8949f3e18b65e16d2760336c2a9f4cb617b16259861f7cad43c6a508664264581110182549b3699d27a78c8c3e54585828e6b2495c68af06793808fa00bc20c247c141c1c661c4e309bef12050e1f1eb31189ad7bdc521493b3333308500220121a1eaa5a1e7e5e60081c20dad0eced0c60e10c52e0e8f1c014184140f821281e40001c := by decide
  have hx2 : (0x3bf7a0445dfaa5a6211fe7f23c0b27758912e74628133eddbbd51104dc35ae541dc6524dd586d73f0a85db512ddae48f96c19e14c840247da8bf01e9a84dba080349d2ccf095d1f34f1da894d3a1e5bb2bc86d0e2b01e8d9384f4880c8f7bd34468796b68277fd8fe41c55f5ef4477464858f311e220aae2113f38ed9231dc1a2fb408e33f6f65b630a1f5e0e749642b880f2fb7e0322cfb75fc8501077fcf123c8e7cb99b6bcb0acda9a0a08a6f5332158ef5b0e373c9af1c1ea04d1cdcefca59ab3056a4edff4205b6458d90599f83fadc06cdd36304b123d0172cc0aca2ba1b2ddea5e0621200e0e6fbe31221c00c649c73bd21001c4196b36fcc92604186 ^^^ 0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e) = 0x34c56f49d2176f83b04fc33a816b2d8fa3ad356215cfe8134a4e8540875178944221cf9dc000e1b458166db2d25d48804ba6ccee033ca012990568483a04528a6389d009f01d43e128b0b1310989f434dd468e68971bb72b1eca5f8553f51cb010411735e3f052e82dac525b955e0e9670722d55f1c779c7dc658088be8f336e5180907bb89605604f4935c622ce799358fedad9826d9460bf8e9ba095ebc55a618ef6e164117aff3a532c4f76b6db6b8cdc407661a9318ad5dd09cc1ab3c5de67873c5acd65eb73cd7766ea1e4f8dbd6e2b4e272736f0794269f6ad4ea6bca00d37a87ba1860860d185bae90421001e0da16c91018c1841378f01280e216098 := by decide
  have h01 : checkChunk [616, 1686, 2385, 2797, 3656] (0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e :: S_INNER_10) 0 0x512457490e882391b042c49212d818a982a2689a90c68891208a0809dd42f3c4552de952449c412ad80662e0392460f6eee28a9743ceb1821180b8a12b3de48209c1badb11890be7294f1079e01191366dcead40d21279d11c887b48272818241c11134173106afce41cab9ee61848b61662994d315c2486c3f7856ce42a704a6682c68e558f63e0bd4134eda4fc0b9d489002a4b663d2cb4c1638e413850bca099bbcc12d00c93d341fc96a7e57e37d0c943f36e54978aa69c86b8d22133e08224a10425913fb23cdcf3c793d079b93ef2b1afe67e6c7fb69e9e3a19c1000b04c04088021ec0640ebb3ade71a60211e3bddf7dde0981c41e1c44fcc82012102 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_5_0, by rw [hx1]; exact chunk_5_1⟩
  have h23 : checkChunk [616, 1686, 2385, 2797, 3656] (0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e :: S_INNER_10) 1 0x3bf7a0445dfaa5a6211fe7f23c0b27758912e74628133eddbbd51104dc35ae541dc6524dd586d73f0a85db512ddae48f96c19e14c840247da8bf01e9a84dba080349d2ccf095d1f34f1da894d3a1e5bb2bc86d0e2b01e8d9384f4880c8f7bd34468796b68277fd8fe41c55f5ef4477464858f311e220aae2113f38ed9231dc1a2fb408e33f6f65b630a1f5e0e749642b880f2fb7e0322cfb75fc8501077fcf123c8e7cb99b6bcb0acda9a0a08a6f5332158ef5b0e373c9af1c1ea04d1cdcefca59ab3056a4edff4205b6458d90599f83fadc06cdd36304b123d0172cc0aca2ba1b2ddea5e0621200e0e6fbe31221c00c649c73bd21001c4196b36fcc92604186 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_5_2, by rw [hx2]; exact chunk_5_3⟩
  change checkChunk [616, 1686, 2385, 2797, 3656] (0x6ad3f70d53728637915d23602ed33fdc0bb08fdcb8d5b64c9b5f190d01775d9048ebbb1f911a9615d283b9b114fe8479782314838b8e95ffb93fb94883705e8a0a886817e11cda146652b8ed33b0748d4606c04ef913910824c733c8efdfa5105a9685f7f16797730000fe6b095c3ff05e3a6a5cd37c8e64d2c8bd81761bac504936ce6d6ae006568de0c10d43b56fb6c09f2d135651fe3039eabde514fac4d83515c078b66b0237f9b669caf438b04f191aca86063ab10575d6cbc03ecfd1c27be12014fdfe0461c87979f4ad5e041015f71c33b485c34a4a39f48d5cbca20a5729d625c18e14400b5556040841e1125f418460c19800007777200010616084 :: 0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e :: S_INNER_10) 0 0x512457490e882391b042c49212d818a982a2689a90c68891208a0809dd42f3c4552de952449c412ad80662e0392460f6eee28a9743ceb1821180b8a12b3de48209c1badb11890be7294f1079e01191366dcead40d21279d11c887b48272818241c11134173106afce41cab9ee61848b61662994d315c2486c3f7856ce42a704a6682c68e558f63e0bd4134eda4fc0b9d489002a4b663d2cb4c1638e413850bca099bbcc12d00c93d341fc96a7e57e37d0c943f36e54978aa69c86b8d22133e08224a10425913fb23cdcf3c793d079b93ef2b1afe67e6c7fb69e9e3a19c1000b04c04088021ec0640ebb3ade71a60211e3bddf7dde0981c41e1c44fcc82012102 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_5_hit_0_q : evalListXor B_INNER 616 0x94c3135000 = 0xa7951e5164 := by decide
private theorem chunk_5_hit_0_a : checkWit900 0xa7951e5164 true 120 [0, 2, 5, 18, 8, 10, 27, 51, 77, 31, 33, 40, 30, 11, 60] [2, 8, 9, 12, 13, 18, 22, 26, 27, 28, 29, 30, 31, 39, 44, 51, 52, 55, 56, 58, 62, 71, 72, 73, 76, 77, 79, 92, 98, 103, 105, 109, 121, 122, 126, 132, 136, 137, 138, 142, 143, 153, 156] = true := by decide
private theorem chunk_5_hit_0_b : checkWit900 (sig900Inv 0xa7951e5164) true 248 [0, 1, 4, 39, 5, 7, 17, 14, 21, 20, 70, 15, 30, 48, 24, 38] [1, 3, 6, 9, 11, 14, 16, 20, 21, 23, 24, 28, 36, 38, 43, 52, 57, 59, 61, 66, 67, 71, 75, 77, 79, 86, 94, 97, 99, 106, 110, 112, 115, 125, 127, 129, 131, 133, 142, 148, 149, 151, 152] = true := by decide
private theorem chunk_5_hit_1_q : evalListXor B_INNER 1686 0x94c3135000 = 0xdb540a5696 := by decide
private theorem chunk_5_hit_1_a : checkWit900 0xdb540a5696 true 229 [0, 1, 10, 76, 14, 28, 32, 56, 37, 41, 60, 43, 47, 65, 69] [6, 7, 8, 9, 12, 13, 14, 21, 29, 35, 38, 44, 47, 56, 59, 61, 63, 64, 65, 66, 68, 69, 74, 75, 82, 83, 85, 86, 96, 99, 100, 106, 111, 112, 123, 128, 138, 139, 142, 143, 145, 146, 147] = true := by decide
private theorem chunk_5_hit_1_b : checkWit900 (sig900Inv 0xdb540a5696) true 133 [0, 5, 7, 24, 9, 16, 30, 18, 20, 37, 49, 81, 39, 66, 71] [1, 2, 6, 8, 10, 11, 15, 16, 23, 28, 31, 33, 34, 36, 45, 48, 52, 55, 57, 64, 73, 80, 81, 83, 84, 89, 90, 93, 98, 101, 102, 107, 108, 111, 113, 114, 119, 120, 123, 134, 135, 137, 138] = true := by decide
private theorem chunk_5_hit_2_q : evalListXor B_INNER 2385 0x94c3135000 = 0x26afb358a9 := by decide
private theorem chunk_5_hit_2_a : checkWit900 0x26afb358a9 true 93 [0, 2, 5, 33, 8, 20, 29, 34, 64, 53, 57, 11, 41] [6, 11, 17, 20, 23, 24, 41, 46, 48, 52, 53, 55, 56, 57, 59, 60, 69, 70, 73, 76, 77, 79, 80, 82, 83, 87, 92, 94, 95, 97, 109, 110, 111, 116, 118, 119, 127, 128, 132, 133, 135, 136, 137] = true := by decide
private theorem chunk_5_hit_2_b : checkWit900 (sig900Inv 0x26afb358a9) true 100 [0, 1, 4, 18, 10, 57, 17, 32, 59, 21, 30, 38, 34] [5, 8, 9, 19, 28, 32, 39, 42, 45, 56, 60, 61, 63, 73, 75, 85, 88, 91, 94, 101, 106, 107, 111, 112, 125, 126, 127, 130, 135, 137, 138, 141, 143, 146, 147, 152, 153, 156, 159, 164, 165, 166, 168] = true := by decide
private theorem chunk_5_hit_3_q : evalListXor B_INNER 2797 0x94c3135000 = 0x3936fa5b75 := by decide
private theorem chunk_5_hit_3_a : checkWit900 0x3936fa5b75 true 124 [0, 1, 4, 8, 39, 5, 22, 7, 32, 16, 29, 20, 64] [3, 4, 14, 17, 20, 22, 26, 27, 29, 38, 43, 50, 53, 57, 58, 60, 62, 64, 65, 67, 70, 74, 76, 82, 83, 84, 86, 89, 95, 96, 98, 100, 104, 107, 110, 114, 119, 122, 126, 128, 130, 137, 143] = true := by decide
private theorem chunk_5_hit_3_b : checkWit900 (sig900Inv 0x3936fa5b75) true 210 [0, 2, 4, 62, 43, 8, 39, 24, 53, 76, 10, 57, 11] [1, 2, 6, 8, 14, 23, 26, 33, 36, 38, 42, 45, 46, 49, 50, 53, 56, 60, 63, 64, 71, 74, 77, 83, 84, 88, 91, 92, 95, 98, 101, 104, 111, 112, 115, 116, 119, 123, 124, 137, 139, 140, 150] = true := by decide
private theorem chunk_5_hit_4_q : evalListXor B_INNER 3656 0x94c3135000 = 0xf0e97b5127 := by decide
private theorem chunk_5_hit_4_a : checkWit900 0xf0e97b5127 true 146 [0, 2, 4, 43, 5, 28, 33, 68, 24, 29, 38, 42, 30, 48, 58] [4, 12, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 33, 44, 46, 49, 51, 55, 56, 58, 62, 64, 65, 68, 70, 71, 73, 76, 77, 78, 79, 98, 100, 105, 107, 121, 122, 132, 143, 146, 156] = true := by decide
private theorem chunk_5_hit_4_b : checkWit900 (sig900Inv 0xf0e97b5127) true 201 [0, 1, 2, 22, 5, 9, 20, 78, 24, 32, 19, 29, 7, 17, 33, 41] [1, 2, 8, 11, 14, 16, 21, 22, 25, 28, 31, 33, 38, 50, 52, 59, 61, 66, 67, 69, 71, 74, 77, 86, 87, 94, 97, 103, 104, 106, 109, 110, 112, 115, 118, 121, 122, 125, 127, 128, 129, 131, 132] = true := by decide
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
  have hqeq : evalSliceQ ((5 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x94c3135000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 5 = 21 from rfl, baseQ_eq_5]
  have hseq : evalSliceS ((5 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x512457490e882391b042c49212d818a982a2689a90c68891208a0809dd42f3c4552de952449c412ad80662e0392460f6eee28a9743ceb1821180b8a12b3de48209c1badb11890be7294f1079e01191366dcead40d21279d11c887b48272818241c11134173106afce41cab9ee61848b61662994d315c2486c3f7856ce42a704a6682c68e558f63e0bd4134eda4fc0b9d489002a4b663d2cb4c1638e413850bca099bbcc12d00c93d341fc96a7e57e37d0c943f36e54978aa69c86b8d22133e08224a10425913fb23cdcf3c793d079b93ef2b1afe67e6c7fb69e9e3a19c1000b04c04088021ec0640ebb3ade71a60211e3bddf7dde0981c41e1c44fcc82012102 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 5 = 21 from rfl, baseS_eq_5]
  have hcc := checkChunk_spec [616, 1686, 2385, 2797, 3656] S_INNER 0 0x512457490e882391b042c49212d818a982a2689a90c68891208a0809dd42f3c4552de952449c412ad80662e0392460f6eee28a9743ceb1821180b8a12b3de48209c1badb11890be7294f1079e01191366dcead40d21279d11c887b48272818241c11134173106afce41cab9ee61848b61662994d315c2486c3f7856ce42a704a6682c68e558f63e0bd4134eda4fc0b9d489002a4b663d2cb4c1638e413850bca099bbcc12d00c93d341fc96a7e57e37d0c943f36e54978aa69c86b8d22133e08224a10425913fb23cdcf3c793d079b93ef2b1afe67e6c7fb69e9e3a19c1000b04c04088021ec0640ebb3ade71a60211e3bddf7dde0981c41e1c44fcc82012102 chunk_5 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((5 <<< 12) ||| idx12)) (evalSliceS ((5 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([616, 1686, 2385, 2797, 3656] : List Nat) := by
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

private theorem baseQ_eq_6 : evalListXor B_OUTER.reverse 22 PART_900 = 0x2128966000 := by decide
private theorem baseS_eq_6 : evalListXor S_OUTER.reverse 22 PART_SYN_900 = 0x34a470099e017ff1a45aa9998c7900e70a28b2fb04b468fe2c74802c49d28800416b565b0305a7b7ca56e4b728634080e3e08eb38c379792eea74380be78278a79078a5455838886f9f4a0a8f9a5e0a198daa1d0e3daddf88fed168c77ff8da654c70e8df26186ec21adec99ff1d09561616d25fa2c19201ada5d4882d0e05383c2c5e1a370e842078050024ad1b019a2a6f8465542f74f3bd2bbd054dae01041d8b8a019f183ae917e3c46572a4a82e81cafe40eb4ac827bdcb202c0c6c22061240044830f624124dcd682ba505008dfa84005bc653d7f30218140104180d3846121ad2018806203b310d660060610811f1f3e1e0941c00946c8e888c012106 := by decide
private theorem chunk_6_0 : checkChunk [68, 284, 948, 1191, 2136, 2612, 3080, 3580, 3641] S_INNER_10 0 0x34a470099e017ff1a45aa9998c7900e70a28b2fb04b468fe2c74802c49d28800416b565b0305a7b7ca56e4b728634080e3e08eb38c379792eea74380be78278a79078a5455838886f9f4a0a8f9a5e0a198daa1d0e3daddf88fed168c77ff8da654c70e8df26186ec21adec99ff1d09561616d25fa2c19201ada5d4882d0e05383c2c5e1a370e842078050024ad1b019a2a6f8465542f74f3bd2bbd054dae01041d8b8a019f183ae917e3c46572a4a82e81cafe40eb4ac827bdcb202c0c6c22061240044830f624124dcd682ba505008dfa84005bc653d7f30218140104180d3846121ad2018806203b310d660060610811f1f3e1e0941c00946c8e888c012106 = true := by decide
private theorem chunk_6_1 : checkChunk [68, 284, 948, 1191, 2136, 2612, 3080, 3580, 3641] S_INNER_10 1 0x3b96bf0411ecb5d4350a8d5131190a1d209760df3968be30ddef146812b65ec01e8ccb8b1683913c98c55254d7e4ec8f3e87dc49474b13fddf1d2a212c31cf0819c78891550b1a949e59b90d238df12e6e5442b65fc0820aa9680189ecfd2c2202018f0e93e6298be81deb37850770862e3c0c1bb126412460ff6ced01b0ea4c4218c682b0f7e4f607edc002689c1c22fa9e710b3670cc687759a3a4df3a0b4c408b005960628b1ce019488a8e7d207718984b8669903002740889ad0a0308122c6c0844597e3023850c4b4c2b1312b36e7348b13206233b63a1f5808a12132250086c0c406c1c400a524c6c1660a11a78cceccdc01818003550e06c10400018 = true := by decide
private theorem chunk_6_2 : checkChunk [68, 284, 948, 1191, 2136, 2612, 3080, 3580, 3641] S_INNER_10 2 0x5e778704cd73f9c635078af9a2aa3f3b01983d27bc61deb2b72b992148a5d5900980ed44921f31a218d55d063c9dc4f99bc39a3007b9026d5798fac83d087900738fe243b49f52929fa61845ca15942cdedc619e1ac94cf0ab2a2544982028b60e518b7a0306119f21ad12f2f64136a6482cb80371bd1c657f6d69095b15a968751a90775dee8276f5e5c129eeae6e2ceaf0a976027e8ac384c100e05954c5dc289e4a79297338deee55adaf869c186198d034c6ed707922c81debec32a3f3c469a1245ccd08207385b411df085b049def731c6872d614b94821e08c58a4af32113bccf7c006126030645b620821801a4eb07781210c1c00e31bae889c604182 = true := by decide
private theorem chunk_6_3 : checkChunk [68, 284, 948, 1191, 2136, 2612, 3080, 3580, 3641] S_INNER_10 3 0x51454809429e33e3a457ae311fca35c12b27ef0381bd087c46b00d6513c1035056677094879907294a46ebe5c31a68f646a4c8caccc5860266229369af419182134fe086b417c080f80b01e0103d85a3285282f8a6d313028daf32410322893258970af96281bef8e81d155c8c5b4f7670066647625acf40b237d16c77ab461c0b2e08efda17e2a08a0d010f2b2973943a015c18602132584eb31e41cbc0cf94759ec021d609892b19af21407a459038018281006faa810701de426d34ccd9d0578d2850a48034424d7532b8864d16a37b8454828683e0712998010dd6aeb1280721ba2981e2080001071a681e214008278d68ad018018004227c06c0021609c = true := by decide
theorem chunk_6 : checkChunk [68, 284, 948, 1191, 2136, 2612, 3080, 3580, 3641] S_INNER 0 0x34a470099e017ff1a45aa9998c7900e70a28b2fb04b468fe2c74802c49d28800416b565b0305a7b7ca56e4b728634080e3e08eb38c379792eea74380be78278a79078a5455838886f9f4a0a8f9a5e0a198daa1d0e3daddf88fed168c77ff8da654c70e8df26186ec21adec99ff1d09561616d25fa2c19201ada5d4882d0e05383c2c5e1a370e842078050024ad1b019a2a6f8465542f74f3bd2bbd054dae01041d8b8a019f183ae917e3c46572a4a82e81cafe40eb4ac827bdcb202c0c6c22061240044830f624124dcd682ba505008dfa84005bc653d7f30218140104180d3846121ad2018806203b310d660060610811f1f3e1e0941c00946c8e888c012106 = true := by
  have hx0 : (0x34a470099e017ff1a45aa9998c7900e70a28b2fb04b468fe2c74802c49d28800416b565b0305a7b7ca56e4b728634080e3e08eb38c379792eea74380be78278a79078a5455838886f9f4a0a8f9a5e0a198daa1d0e3daddf88fed168c77ff8da654c70e8df26186ec21adec99ff1d09561616d25fa2c19201ada5d4882d0e05383c2c5e1a370e842078050024ad1b019a2a6f8465542f74f3bd2bbd054dae01041d8b8a019f183ae917e3c46572a4a82e81cafe40eb4ac827bdcb202c0c6c22061240044830f624124dcd682ba505008dfa84005bc653d7f30218140104180d3846121ad2018806203b310d660060610811f1f3e1e0941c00946c8e888c012106 ^^^ 0x6ad3f70d53728637915d23602ed33fdc0bb08fdcb8d5b64c9b5f190d01775d9048ebbb1f911a9615d283b9b114fe8479782314838b8e95ffb93fb94883705e8a0a886817e11cda146652b8ed33b0748d4606c04ef913910824c733c8efdfa5105a9685f7f16797730000fe6b095c3ff05e3a6a5cd37c8e64d2c8bd81761bac504936ce6d6ae006568de0c10d43b56fb6c09f2d135651fe3039eabde514fac4d83515c078b66b0237f9b669caf438b04f191aca86063ab10575d6cbc03ecfd1c27be12014fdfe0461c87979f4ad5e041015f71c33b485c34a4a39f48d5cbca20a5729d625c18e14400b5556040841e1125f418460c19800007777200010616084) = 0x5e778704cd73f9c635078af9a2aa3f3b01983d27bc61deb2b72b992148a5d5900980ed44921f31a218d55d063c9dc4f99bc39a3007b9026d5798fac83d087900738fe243b49f52929fa61845ca15942cdedc619e1ac94cf0ab2a2544982028b60e518b7a0306119f21ad12f2f64136a6482cb80371bd1c657f6d69095b15a968751a90775dee8276f5e5c129eeae6e2ceaf0a976027e8ac384c100e05954c5dc289e4a79297338deee55adaf869c186198d034c6ed707922c81debec32a3f3c469a1245ccd08207385b411df085b049def731c6872d614b94821e08c58a4af32113bccf7c006126030645b620821801a4eb07781210c1c00e31bae889c604182 := by decide
  have hx1 : (0x34a470099e017ff1a45aa9998c7900e70a28b2fb04b468fe2c74802c49d28800416b565b0305a7b7ca56e4b728634080e3e08eb38c379792eea74380be78278a79078a5455838886f9f4a0a8f9a5e0a198daa1d0e3daddf88fed168c77ff8da654c70e8df26186ec21adec99ff1d09561616d25fa2c19201ada5d4882d0e05383c2c5e1a370e842078050024ad1b019a2a6f8465542f74f3bd2bbd054dae01041d8b8a019f183ae917e3c46572a4a82e81cafe40eb4ac827bdcb202c0c6c22061240044830f624124dcd682ba505008dfa84005bc653d7f30218140104180d3846121ad2018806203b310d660060610811f1f3e1e0941c00946c8e888c012106 ^^^ 0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e) = 0x3b96bf0411ecb5d4350a8d5131190a1d209760df3968be30ddef146812b65ec01e8ccb8b1683913c98c55254d7e4ec8f3e87dc49474b13fddf1d2a212c31cf0819c78891550b1a949e59b90d238df12e6e5442b65fc0820aa9680189ecfd2c2202018f0e93e6298be81deb37850770862e3c0c1bb126412460ff6ced01b0ea4c4218c682b0f7e4f607edc002689c1c22fa9e710b3670cc687759a3a4df3a0b4c408b005960628b1ce019488a8e7d207718984b8669903002740889ad0a0308122c6c0844597e3023850c4b4c2b1312b36e7348b13206233b63a1f5808a12132250086c0c406c1c400a524c6c1660a11a78cceccdc01818003550e06c10400018 := by decide
  have hx2 : (0x5e778704cd73f9c635078af9a2aa3f3b01983d27bc61deb2b72b992148a5d5900980ed44921f31a218d55d063c9dc4f99bc39a3007b9026d5798fac83d087900738fe243b49f52929fa61845ca15942cdedc619e1ac94cf0ab2a2544982028b60e518b7a0306119f21ad12f2f64136a6482cb80371bd1c657f6d69095b15a968751a90775dee8276f5e5c129eeae6e2ceaf0a976027e8ac384c100e05954c5dc289e4a79297338deee55adaf869c186198d034c6ed707922c81debec32a3f3c469a1245ccd08207385b411df085b049def731c6872d614b94821e08c58a4af32113bccf7c006126030645b620821801a4eb07781210c1c00e31bae889c604182 ^^^ 0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e) = 0x51454809429e33e3a457ae311fca35c12b27ef0381bd087c46b00d6513c1035056677094879907294a46ebe5c31a68f646a4c8caccc5860266229369af419182134fe086b417c080f80b01e0103d85a3285282f8a6d313028daf32410322893258970af96281bef8e81d155c8c5b4f7670066647625acf40b237d16c77ab461c0b2e08efda17e2a08a0d010f2b2973943a015c18602132584eb31e41cbc0cf94759ec021d609892b19af21407a459038018281006faa810701de426d34ccd9d0578d2850a48034424d7532b8864d16a37b8454828683e0712998010dd6aeb1280721ba2981e2080001071a681e214008278d68ad018018004227c06c0021609c := by decide
  have h01 : checkChunk [68, 284, 948, 1191, 2136, 2612, 3080, 3580, 3641] (0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e :: S_INNER_10) 0 0x34a470099e017ff1a45aa9998c7900e70a28b2fb04b468fe2c74802c49d28800416b565b0305a7b7ca56e4b728634080e3e08eb38c379792eea74380be78278a79078a5455838886f9f4a0a8f9a5e0a198daa1d0e3daddf88fed168c77ff8da654c70e8df26186ec21adec99ff1d09561616d25fa2c19201ada5d4882d0e05383c2c5e1a370e842078050024ad1b019a2a6f8465542f74f3bd2bbd054dae01041d8b8a019f183ae917e3c46572a4a82e81cafe40eb4ac827bdcb202c0c6c22061240044830f624124dcd682ba505008dfa84005bc653d7f30218140104180d3846121ad2018806203b310d660060610811f1f3e1e0941c00946c8e888c012106 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_6_0, by rw [hx1]; exact chunk_6_1⟩
  have h23 : checkChunk [68, 284, 948, 1191, 2136, 2612, 3080, 3580, 3641] (0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e :: S_INNER_10) 1 0x5e778704cd73f9c635078af9a2aa3f3b01983d27bc61deb2b72b992148a5d5900980ed44921f31a218d55d063c9dc4f99bc39a3007b9026d5798fac83d087900738fe243b49f52929fa61845ca15942cdedc619e1ac94cf0ab2a2544982028b60e518b7a0306119f21ad12f2f64136a6482cb80371bd1c657f6d69095b15a968751a90775dee8276f5e5c129eeae6e2ceaf0a976027e8ac384c100e05954c5dc289e4a79297338deee55adaf869c186198d034c6ed707922c81debec32a3f3c469a1245ccd08207385b411df085b049def731c6872d614b94821e08c58a4af32113bccf7c006126030645b620821801a4eb07781210c1c00e31bae889c604182 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_6_2, by rw [hx2]; exact chunk_6_3⟩
  change checkChunk [68, 284, 948, 1191, 2136, 2612, 3080, 3580, 3641] (0x6ad3f70d53728637915d23602ed33fdc0bb08fdcb8d5b64c9b5f190d01775d9048ebbb1f911a9615d283b9b114fe8479782314838b8e95ffb93fb94883705e8a0a886817e11cda146652b8ed33b0748d4606c04ef913910824c733c8efdfa5105a9685f7f16797730000fe6b095c3ff05e3a6a5cd37c8e64d2c8bd81761bac504936ce6d6ae006568de0c10d43b56fb6c09f2d135651fe3039eabde514fac4d83515c078b66b0237f9b669caf438b04f191aca86063ab10575d6cbc03ecfd1c27be12014fdfe0461c87979f4ad5e041015f71c33b485c34a4a39f48d5cbca20a5729d625c18e14400b5556040841e1125f418460c19800007777200010616084 :: 0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e :: S_INNER_10) 0 0x34a470099e017ff1a45aa9998c7900e70a28b2fb04b468fe2c74802c49d28800416b565b0305a7b7ca56e4b728634080e3e08eb38c379792eea74380be78278a79078a5455838886f9f4a0a8f9a5e0a198daa1d0e3daddf88fed168c77ff8da654c70e8df26186ec21adec99ff1d09561616d25fa2c19201ada5d4882d0e05383c2c5e1a370e842078050024ad1b019a2a6f8465542f74f3bd2bbd054dae01041d8b8a019f183ae917e3c46572a4a82e81cafe40eb4ac827bdcb202c0c6c22061240044830f624124dcd682ba505008dfa84005bc653d7f30218140104180d3846121ad2018806203b310d660060610811f1f3e1e0941c00946c8e888c012106 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_6_hit_0_q : evalListXor B_INNER 68 0x2128966000 = 0x114a776220 := by decide
private theorem chunk_6_hit_0_a : checkWit900 0x114a776220 true 219 [0, 1, 3, 18, 26, 41, 52, 6, 27, 21, 23, 72, 50] [16, 18, 19, 20, 21, 22, 26, 29, 33, 38, 43, 53, 57, 58, 62, 66, 72, 74, 76, 83, 84, 87, 89, 91, 95, 96, 97, 98, 100, 104, 107, 110, 111, 115, 119, 134, 136, 138, 142, 145, 147, 151, 153] = true := by decide
private theorem chunk_6_hit_0_b : checkWit900 (sig900Inv 0x114a776220) true 28 [0, 3, 5, 9, 63, 12, 46, 53, 84, 19, 25, 43, 44] [1, 3, 7, 12, 14, 16, 18, 24, 26, 36, 38, 39, 41, 45, 47, 51, 56, 58, 60, 66, 69, 75, 76, 78, 81, 91, 96, 98, 100, 101, 106, 109, 115, 116, 121, 123, 126, 128, 138, 141, 148, 154, 157] = true := by decide
private theorem chunk_6_hit_1_q : evalListXor B_INNER 284 0x2128966000 = 0x36b3566388 := by decide
private theorem chunk_6_hit_1_a : checkWit900 0x36b3566388 true 57 [0, 1, 3, 18, 41, 13, 65, 48, 82, 35, 66, 44, 34] [2, 5, 16, 19, 20, 21, 26, 28, 32, 42, 51, 52, 55, 56, 59, 60, 61, 63, 66, 72, 75, 76, 83, 85, 87, 90, 91, 94, 99, 101, 106, 107, 111, 114, 118, 125, 126, 135, 137, 138, 143, 145, 146] = true := by decide
private theorem chunk_6_hit_1_b : checkWit900 (sig900Inv 0x36b3566388) true 20 [0, 9, 63, 10, 11, 12, 53, 23, 35, 29, 51, 24, 33, 41, 68] [1, 3, 7, 10, 15, 17, 20, 24, 26, 32, 37, 40, 45, 46, 51, 59, 61, 62, 63, 66, 69, 74, 77, 78, 81, 92, 96, 105, 107, 108, 110, 112, 114, 117, 119, 123, 127, 128, 138, 141, 147, 155, 156] = true := by decide
private theorem chunk_6_hit_2_q : evalListXor B_INNER 948 0x2128966000 = 0xaa1f6362dc := by decide
private theorem chunk_6_hit_2_a : checkWit900 0xaa1f6362dc false 0 [0, 2, 4, 23, 6, 19, 70, 36, 53] [] = true := by decide
private theorem chunk_6_hit_2_b : checkWit900 (sig900Inv 0xaa1f6362dc) false 0 [0, 1, 2, 22, 3, 29, 34, 27, 40] [] = true := by decide
private theorem chunk_6_hit_3_q : evalListXor B_INNER 1191 0x2128966000 = 0xeb76066e52 := by decide
private theorem chunk_6_hit_3_a : checkWit900 0xeb76066e52 true 227 [0, 1, 2, 76, 4, 11, 53, 33, 37, 36, 40, 16, 48, 60] [7, 8, 11, 19, 22, 25, 28, 33, 35, 39, 42, 44, 46, 48, 49, 52, 58, 59, 62, 66, 68, 70, 77, 83, 89, 98, 100, 101, 102, 105, 107, 113, 118, 123, 124, 129, 130, 135, 136, 139, 140, 141, 142] = true := by decide
private theorem chunk_6_hit_3_b : checkWit900 (sig900Inv 0xeb76066e52) true 21 [0, 1, 2, 76, 6, 8, 18, 24, 30, 17, 48, 68, 20] [1, 18, 21, 25, 26, 28, 30, 32, 37, 38, 40, 42, 43, 45, 47, 48, 55, 59, 67, 69, 71, 73, 76, 79, 85, 88, 93, 98, 102, 105, 113, 114, 116, 118, 121, 122, 127, 128, 131, 132, 134, 139, 141] = true := by decide
private theorem chunk_6_hit_4_q : evalListXor B_INNER 2136 0x2128966000 = 0x968c2f61a1 := by decide
private theorem chunk_6_hit_4_a : checkWit900 0x968c2f61a1 true 107 [0, 3, 5, 22, 56, 69, 13, 47, 15, 51, 34, 60, 48] [11, 16, 17, 19, 20, 21, 24, 25, 35, 36, 46, 48, 56, 57, 62, 63, 67, 69, 73, 76, 77, 79, 81, 82, 83, 87, 94, 95, 100, 101, 103, 110, 118, 120, 121, 122, 127, 130, 131, 134, 142, 143, 146] = true := by decide
private theorem chunk_6_hit_4_b : checkWit900 (sig900Inv 0x968c2f61a1) true 153 [0, 8, 9, 24, 11, 26, 29, 82, 17, 30, 66, 39, 42, 45] [4, 5, 6, 10, 13, 19, 30, 31, 37, 42, 44, 45, 60, 64, 65, 66, 67, 69, 76, 77, 78, 84, 85, 87, 91, 96, 100, 101, 102, 105, 109, 115, 116, 117, 119, 124, 125, 128, 132, 133, 138, 139, 140] = true := by decide
private theorem chunk_6_hit_5_q : evalListXor B_INNER 2612 0x2128966000 = 0x77043762c5 := by decide
private theorem chunk_6_hit_5_a : checkWit900 0x77043762c5 true 83 [0, 2, 3, 17, 51, 8, 75, 10, 43, 7, 24, 46, 26] [18, 21, 22, 29, 33, 38, 43, 50, 53, 56, 57, 58, 59, 60, 62, 64, 66, 67, 71, 72, 73, 74, 76, 83, 84, 87, 89, 91, 95, 96, 98, 100, 110, 115, 119, 131, 135, 136, 139, 147, 152, 161, 165] = true := by decide
private theorem chunk_6_hit_5_b : checkWit900 (sig900Inv 0x77043762c5) true 109 [0, 1, 4, 8, 39, 5, 73, 9, 16, 81, 12, 23, 51] [1, 3, 7, 10, 12, 14, 16, 24, 26, 30, 36, 38, 41, 43, 45, 47, 56, 58, 60, 66, 69, 75, 77, 81, 84, 86, 97, 98, 99, 100, 101, 106, 109, 115, 116, 118, 126, 138, 141, 152, 154, 157, 159] = true := by decide
private theorem chunk_6_hit_6_q : evalListXor B_INNER 3080 0x2128966000 = 0xf6a7de6103 := by decide
private theorem chunk_6_hit_6_a : checkWit900 0xf6a7de6103 true 229 [0, 3, 10, 11, 31, 13, 84, 15, 78, 33, 57, 41, 61] [12, 16, 17, 18, 19, 20, 24, 25, 35, 36, 46, 48, 56, 57, 62, 63, 70, 71, 73, 76, 77, 79, 81, 82, 83, 87, 90, 92, 96, 97, 101, 103, 110, 118, 122, 123, 127, 128, 130, 131, 139, 141, 150] = true := by decide
private theorem chunk_6_hit_6_b : checkWit900 (sig900Inv 0xf6a7de6103) true 44 [0, 5, 8, 20, 16, 17, 18, 50, 39, 41, 24, 58, 33, 30, 37, 44] [2, 3, 4, 5, 6, 12, 13, 19, 20, 25, 30, 37, 42, 44, 45, 54, 55, 60, 66, 67, 69, 72, 76, 77, 84, 85, 93, 96, 100, 102, 105, 109, 115, 118, 119, 124, 125, 128, 138, 142, 143, 144, 145] = true := by decide
private theorem chunk_6_hit_7_q : evalListXor B_INNER 3580 0x2128966000 = 0xce350b63fb := by decide
private theorem chunk_6_hit_7_a : checkWit900 0xce350b63fb true 246 [0, 6, 9, 12, 15, 37, 39, 34, 32, 53, 65, 38, 23, 46, 51] [5, 19, 21, 28, 31, 32, 42, 52, 56, 58, 59, 60, 61, 66, 75, 76, 77, 85, 86, 87, 88, 90, 91, 92, 94, 99, 101, 105, 106, 107, 111, 114, 115, 123, 125, 126, 127, 130, 137, 138, 143, 146, 147] = true := by decide
private theorem chunk_6_hit_7_b : checkWit900 (sig900Inv 0xce350b63fb) true 128 [0, 3, 6, 23, 40, 16, 58, 50, 62, 17, 67, 51, 33, 75] [2, 3, 7, 10, 14, 15, 16, 17, 20, 27, 35, 37, 40, 46, 59, 61, 62, 63, 66, 69, 73, 74, 77, 78, 81, 87, 92, 96, 107, 110, 111, 112, 113, 117, 120, 124, 125, 128, 134, 138, 141, 147, 152] = true := by decide
private theorem chunk_6_hit_8_q : evalListXor B_INNER 3641 0x2128966000 = 0x736e5769c7 := by decide
private theorem chunk_6_hit_8_a : checkWit900 0x736e5769c7 true 229 [0, 3, 10, 58, 12, 15, 51, 28, 34, 60, 57, 36, 50] [2, 5, 6, 12, 15, 17, 18, 23, 26, 31, 33, 43, 46, 47, 50, 52, 55, 58, 63, 65, 75, 76, 81, 85, 86, 88, 95, 100, 105, 110, 114, 120, 121, 124, 127, 132, 139, 140, 141, 145, 146, 149, 152] = true := by decide
private theorem chunk_6_hit_8_b : checkWit900 (sig900Inv 0x736e5769c7) true 194 [0, 5, 6, 14, 68, 17, 50, 8, 10, 18, 25, 60, 30] [1, 3, 5, 10, 13, 25, 30, 33, 35, 36, 39, 40, 47, 48, 51, 52, 53, 55, 59, 65, 69, 72, 74, 77, 78, 85, 91, 93, 94, 97, 99, 103, 106, 108, 111, 112, 119, 120, 123, 129, 130, 135, 137] = true := by decide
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
  have hqeq : evalSliceQ ((6 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x2128966000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 6 = 22 from rfl, baseQ_eq_6]
  have hseq : evalSliceS ((6 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x34a470099e017ff1a45aa9998c7900e70a28b2fb04b468fe2c74802c49d28800416b565b0305a7b7ca56e4b728634080e3e08eb38c379792eea74380be78278a79078a5455838886f9f4a0a8f9a5e0a198daa1d0e3daddf88fed168c77ff8da654c70e8df26186ec21adec99ff1d09561616d25fa2c19201ada5d4882d0e05383c2c5e1a370e842078050024ad1b019a2a6f8465542f74f3bd2bbd054dae01041d8b8a019f183ae917e3c46572a4a82e81cafe40eb4ac827bdcb202c0c6c22061240044830f624124dcd682ba505008dfa84005bc653d7f30218140104180d3846121ad2018806203b310d660060610811f1f3e1e0941c00946c8e888c012106 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 6 = 22 from rfl, baseS_eq_6]
  have hcc := checkChunk_spec [68, 284, 948, 1191, 2136, 2612, 3080, 3580, 3641] S_INNER 0 0x34a470099e017ff1a45aa9998c7900e70a28b2fb04b468fe2c74802c49d28800416b565b0305a7b7ca56e4b728634080e3e08eb38c379792eea74380be78278a79078a5455838886f9f4a0a8f9a5e0a198daa1d0e3daddf88fed168c77ff8da654c70e8df26186ec21adec99ff1d09561616d25fa2c19201ada5d4882d0e05383c2c5e1a370e842078050024ad1b019a2a6f8465542f74f3bd2bbd054dae01041d8b8a019f183ae917e3c46572a4a82e81cafe40eb4ac827bdcb202c0c6c22061240044830f624124dcd682ba505008dfa84005bc653d7f30218140104180d3846121ad2018806203b310d660060610811f1f3e1e0941c00946c8e888c012106 chunk_6 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((6 <<< 12) ||| idx12)) (evalSliceS ((6 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([68, 284, 948, 1191, 2136, 2612, 3080, 3580, 3641] : List Nat) := by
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
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private theorem baseQ_eq_7 : evalListXor B_OUTER.reverse 23 PART_900 = 0xfd304b7000 := by decide
private theorem baseS_eq_7 : evalListXor S_OUTER.reverse 23 PART_SYN_900 = 0x394b4a4d457a23e5c452a50226d8125483b3788499c51e1de0e50d44dbd53a907f8174d53be03139e80df04a58dc6afb24f718dc89c40463a86699a8890a19a862f0ec5bf2e65bf0ff6a2c61d03125bc67c3c96e9b2bb543244efa8169f190305c0f8ba4f08116ad2134b24fff705c5675a8c85e037ce3f05907e54c329eac627fed2b69aaeb67d6552ac6d2e3a8be08109e7e9252c28e902fde9e80c7a30f007d768f273d6b834d1eefa104f9eb99024ec6c11457f322061577286cf8fa88104eb6e2c56789a523c973509c977a8681bbff9083b3a750e10a54030d744d9be23bddd9a2e0f61640656ede661c2160184ed76628811a0c00d8bbe80c8660a096 := by decide
private theorem chunk_7_0 : checkChunk [309, 398, 1120, 2982, 3733, 3838] S_INNER_10 0 0x394b4a4d457a23e5c452a50226d8125483b3788499c51e1de0e50d44dbd53a907f8174d53be03139e80df04a58dc6afb24f718dc89c40463a86699a8890a19a862f0ec5bf2e65bf0ff6a2c61d03125bc67c3c96e9b2bb543244efa8169f190305c0f8ba4f08116ad2134b24fff705c5675a8c85e037ce3f05907e54c329eac627fed2b69aaeb67d6552ac6d2e3a8be08109e7e9252c28e902fde9e80c7a30f007d768f273d6b834d1eefa104f9eb99024ec6c11457f322061577286cf8fa88104eb6e2c56789a523c973509c977a8681bbff9083b3a750e10a54030d744d9be23bddd9a2e0f61640656ede661c2160184ed76628811a0c00d8bbe80c8660a096 = true := by decide
private theorem chunk_7_1 : checkChunk [309, 398, 1120, 2982, 3733, 3838] S_INNER_10 1 0x36798540ca97e9c0550281ca9bb818aea90caaa0a419c8d3117e990080b1ec502066e9052e6607b2ba9e46a9a75bc6f4f9904a2642b8800c99dcf0091b43f12a0230ee9ef26ec9e298c735c40a193433914d2a082731eab102cbed84f2f331b40ac90a279106b9cae884b5e1856a25864d82161a109b30d5945d5d291e20431601d9b3f12d1207002ac206f4262fa3b0c06f8bfc309d360be5ac8021553705482076057fc21132b8e9152deb0532115bd79474d2d529da23dcb481edfe95a204709aeec90e01b11201b273fb196c94bf2f08d86947f2a4296bede28cfa4785f82dc7af7ca1120c20540d9f6c0a21a00a27ea7904a1960800798786e81a218188 = true := by decide
private theorem chunk_7_2 : checkChunk [309, 398, 1120, 2982, 3733, 3838] S_INNER_10 2 0x5398bd401608a5d2550f8662080b2d888803f7582110a8517bba1449daa26700376acfcaaafaa72c3a8e49fb4c22ee825cd40c5f024a919c115920e00a7a47226878844c13fa81e49938948ce381513121c509206238244b0089c949862e352006990e5301e681de21344c24f62c63a62b92a202d0006d948bcf58cd4485003236dbe504c00b6180d8ca07dfa01dd1bed0015381049370a016342365d359cbd848634f5f8b00817ae759c8ce0dd3294d57dc0b9251c9930360a1e3acc63559d23557c2d19a77a142010a29683a248291ae088cb0072293ab406df78028f139e86cf40f87217802006e3b88621460810a1196e24840820c00afccc80c9601c012 = true := by decide
private theorem chunk_7_3 : checkChunk [309, 398, 1120, 2982, 3733, 3838] S_INNER_10 3 0x5caa724d99e56ff7c45fa2aab56b2772a2bc257c1ccc7e9f8a21800d81c6b1c0688d521abf7c91a7681dff18b3a5428d81b35ea5c93615f320e349419833afa008b88689137213f6fe958d2939a940bed74bea46de227bb9260cde4c1d2c94a4505f8fd060612eb9e8844b8a8c361a7613b87c46c3e7beb14695e0a8683bef4648ef7d9c47f20156a722c7f9659acc0600f0a6ef66ccc83bdc463dc441cdc1901563c507747a308f10a34421f10aa114ce8ebe54d3136b26a9624a2dc05a73c60b7bceddf3ffb573c9cb0a0fb43290af3affc45af377676321d41601a6fb27f27aee7959609c18605f58c9680260411878abfd64600e08000ef0a6e80a40e10c = true := by decide
theorem chunk_7 : checkChunk [309, 398, 1120, 2982, 3733, 3838] S_INNER 0 0x394b4a4d457a23e5c452a50226d8125483b3788499c51e1de0e50d44dbd53a907f8174d53be03139e80df04a58dc6afb24f718dc89c40463a86699a8890a19a862f0ec5bf2e65bf0ff6a2c61d03125bc67c3c96e9b2bb543244efa8169f190305c0f8ba4f08116ad2134b24fff705c5675a8c85e037ce3f05907e54c329eac627fed2b69aaeb67d6552ac6d2e3a8be08109e7e9252c28e902fde9e80c7a30f007d768f273d6b834d1eefa104f9eb99024ec6c11457f322061577286cf8fa88104eb6e2c56789a523c973509c977a8681bbff9083b3a750e10a54030d744d9be23bddd9a2e0f61640656ede661c2160184ed76628811a0c00d8bbe80c8660a096 = true := by
  have hx0 : (0x394b4a4d457a23e5c452a50226d8125483b3788499c51e1de0e50d44dbd53a907f8174d53be03139e80df04a58dc6afb24f718dc89c40463a86699a8890a19a862f0ec5bf2e65bf0ff6a2c61d03125bc67c3c96e9b2bb543244efa8169f190305c0f8ba4f08116ad2134b24fff705c5675a8c85e037ce3f05907e54c329eac627fed2b69aaeb67d6552ac6d2e3a8be08109e7e9252c28e902fde9e80c7a30f007d768f273d6b834d1eefa104f9eb99024ec6c11457f322061577286cf8fa88104eb6e2c56789a523c973509c977a8681bbff9083b3a750e10a54030d744d9be23bddd9a2e0f61640656ede661c2160184ed76628811a0c00d8bbe80c8660a096 ^^^ 0x6ad3f70d53728637915d23602ed33fdc0bb08fdcb8d5b64c9b5f190d01775d9048ebbb1f911a9615d283b9b114fe8479782314838b8e95ffb93fb94883705e8a0a886817e11cda146652b8ed33b0748d4606c04ef913910824c733c8efdfa5105a9685f7f16797730000fe6b095c3ff05e3a6a5cd37c8e64d2c8bd81761bac504936ce6d6ae006568de0c10d43b56fb6c09f2d135651fe3039eabde514fac4d83515c078b66b0237f9b669caf438b04f191aca86063ab10575d6cbc03ecfd1c27be12014fdfe0461c87979f4ad5e041015f71c33b485c34a4a39f48d5cbca20a5729d625c18e14400b5556040841e1125f418460c19800007777200010616084) = 0x5398bd401608a5d2550f8662080b2d888803f7582110a8517bba1449daa26700376acfcaaafaa72c3a8e49fb4c22ee825cd40c5f024a919c115920e00a7a47226878844c13fa81e49938948ce381513121c509206238244b0089c949862e352006990e5301e681de21344c24f62c63a62b92a202d0006d948bcf58cd4485003236dbe504c00b6180d8ca07dfa01dd1bed0015381049370a016342365d359cbd848634f5f8b00817ae759c8ce0dd3294d57dc0b9251c9930360a1e3acc63559d23557c2d19a77a142010a29683a248291ae088cb0072293ab406df78028f139e86cf40f87217802006e3b88621460810a1196e24840820c00afccc80c9601c012 := by decide
  have hx1 : (0x394b4a4d457a23e5c452a50226d8125483b3788499c51e1de0e50d44dbd53a907f8174d53be03139e80df04a58dc6afb24f718dc89c40463a86699a8890a19a862f0ec5bf2e65bf0ff6a2c61d03125bc67c3c96e9b2bb543244efa8169f190305c0f8ba4f08116ad2134b24fff705c5675a8c85e037ce3f05907e54c329eac627fed2b69aaeb67d6552ac6d2e3a8be08109e7e9252c28e902fde9e80c7a30f007d768f273d6b834d1eefa104f9eb99024ec6c11457f322061577286cf8fa88104eb6e2c56789a523c973509c977a8681bbff9083b3a750e10a54030d744d9be23bddd9a2e0f61640656ede661c2160184ed76628811a0c00d8bbe80c8660a096 ^^^ 0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e) = 0x36798540ca97e9c0550281ca9bb818aea90caaa0a419c8d3117e990080b1ec502066e9052e6607b2ba9e46a9a75bc6f4f9904a2642b8800c99dcf0091b43f12a0230ee9ef26ec9e298c735c40a193433914d2a082731eab102cbed84f2f331b40ac90a279106b9cae884b5e1856a25864d82161a109b30d5945d5d291e20431601d9b3f12d1207002ac206f4262fa3b0c06f8bfc309d360be5ac8021553705482076057fc21132b8e9152deb0532115bd79474d2d529da23dcb481edfe95a204709aeec90e01b11201b273fb196c94bf2f08d86947f2a4296bede28cfa4785f82dc7af7ca1120c20540d9f6c0a21a00a27ea7904a1960800798786e81a218188 := by decide
  have hx2 : (0x5398bd401608a5d2550f8662080b2d888803f7582110a8517bba1449daa26700376acfcaaafaa72c3a8e49fb4c22ee825cd40c5f024a919c115920e00a7a47226878844c13fa81e49938948ce381513121c509206238244b0089c949862e352006990e5301e681de21344c24f62c63a62b92a202d0006d948bcf58cd4485003236dbe504c00b6180d8ca07dfa01dd1bed0015381049370a016342365d359cbd848634f5f8b00817ae759c8ce0dd3294d57dc0b9251c9930360a1e3acc63559d23557c2d19a77a142010a29683a248291ae088cb0072293ab406df78028f139e86cf40f87217802006e3b88621460810a1196e24840820c00afccc80c9601c012 ^^^ 0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e) = 0x5caa724d99e56ff7c45fa2aab56b2772a2bc257c1ccc7e9f8a21800d81c6b1c0688d521abf7c91a7681dff18b3a5428d81b35ea5c93615f320e349419833afa008b88689137213f6fe958d2939a940bed74bea46de227bb9260cde4c1d2c94a4505f8fd060612eb9e8844b8a8c361a7613b87c46c3e7beb14695e0a8683bef4648ef7d9c47f20156a722c7f9659acc0600f0a6ef66ccc83bdc463dc441cdc1901563c507747a308f10a34421f10aa114ce8ebe54d3136b26a9624a2dc05a73c60b7bceddf3ffb573c9cb0a0fb43290af3affc45af377676321d41601a6fb27f27aee7959609c18605f58c9680260411878abfd64600e08000ef0a6e80a40e10c := by decide
  have h01 : checkChunk [309, 398, 1120, 2982, 3733, 3838] (0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e :: S_INNER_10) 0 0x394b4a4d457a23e5c452a50226d8125483b3788499c51e1de0e50d44dbd53a907f8174d53be03139e80df04a58dc6afb24f718dc89c40463a86699a8890a19a862f0ec5bf2e65bf0ff6a2c61d03125bc67c3c96e9b2bb543244efa8169f190305c0f8ba4f08116ad2134b24fff705c5675a8c85e037ce3f05907e54c329eac627fed2b69aaeb67d6552ac6d2e3a8be08109e7e9252c28e902fde9e80c7a30f007d768f273d6b834d1eefa104f9eb99024ec6c11457f322061577286cf8fa88104eb6e2c56789a523c973509c977a8681bbff9083b3a750e10a54030d744d9be23bddd9a2e0f61640656ede661c2160184ed76628811a0c00d8bbe80c8660a096 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_7_0, by rw [hx1]; exact chunk_7_1⟩
  have h23 : checkChunk [309, 398, 1120, 2982, 3733, 3838] (0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e :: S_INNER_10) 1 0x5398bd401608a5d2550f8662080b2d888803f7582110a8517bba1449daa26700376acfcaaafaa72c3a8e49fb4c22ee825cd40c5f024a919c115920e00a7a47226878844c13fa81e49938948ce381513121c509206238244b0089c949862e352006990e5301e681de21344c24f62c63a62b92a202d0006d948bcf58cd4485003236dbe504c00b6180d8ca07dfa01dd1bed0015381049370a016342365d359cbd848634f5f8b00817ae759c8ce0dd3294d57dc0b9251c9930360a1e3acc63559d23557c2d19a77a142010a29683a248291ae088cb0072293ab406df78028f139e86cf40f87217802006e3b88621460810a1196e24840820c00afccc80c9601c012 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_7_2, by rw [hx2]; exact chunk_7_3⟩
  change checkChunk [309, 398, 1120, 2982, 3733, 3838] (0x6ad3f70d53728637915d23602ed33fdc0bb08fdcb8d5b64c9b5f190d01775d9048ebbb1f911a9615d283b9b114fe8479782314838b8e95ffb93fb94883705e8a0a886817e11cda146652b8ed33b0748d4606c04ef913910824c733c8efdfa5105a9685f7f16797730000fe6b095c3ff05e3a6a5cd37c8e64d2c8bd81761bac504936ce6d6ae006568de0c10d43b56fb6c09f2d135651fe3039eabde514fac4d83515c078b66b0237f9b669caf438b04f191aca86063ab10575d6cbc03ecfd1c27be12014fdfe0461c87979f4ad5e041015f71c33b485c34a4a39f48d5cbca20a5729d625c18e14400b5556040841e1125f418460c19800007777200010616084 :: 0xf32cf0d8fedca25915024c8bd600afa2abfd2243ddcd6cef19b94445b64d6c05fe79dd01586368b5293b6e3ff87ac0fdd6752facb7c846f31ba69a19249e88260c002c50088921267ad19a5da28118ff68ee366bc1a5ff2268517059b02a18456c681836187af67c9b007ae7a1a79d0382ade4413e7d325cd5ab8652cbeef747e34989887f960d67fe8c026c5871db8d0f1f56e625fb89bca721ea192940a485d008a58ff7ab1f5f7fa8ceffcd988599952b5c682daf825c9c3a981066f2a143e2c0c0c69881431c8c123678e16123e94f748eaf455f4c861b9e1818e0a1e1a161a76de41e41a603163410a1600c012693d1f2c208c0400a13c6ee49c41211e :: S_INNER_10) 0 0x394b4a4d457a23e5c452a50226d8125483b3788499c51e1de0e50d44dbd53a907f8174d53be03139e80df04a58dc6afb24f718dc89c40463a86699a8890a19a862f0ec5bf2e65bf0ff6a2c61d03125bc67c3c96e9b2bb543244efa8169f190305c0f8ba4f08116ad2134b24fff705c5675a8c85e037ce3f05907e54c329eac627fed2b69aaeb67d6552ac6d2e3a8be08109e7e9252c28e902fde9e80c7a30f007d768f273d6b834d1eefa104f9eb99024ec6c11457f322061577286cf8fa88104eb6e2c56789a523c973509c977a8681bbff9083b3a750e10a54030d744d9be23bddd9a2e0f61640656ede661c2160184ed76628811a0c00d8bbe80c8660a096 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_7_hit_0_q : evalListXor B_INNER 309 0xfd304b7000 = 0xb4ff977ac8 := by decide
private theorem chunk_7_hit_0_a : checkWit900 0xb4ff977ac8 true 120 [0, 1, 2, 54, 5, 42, 40, 68, 80, 14, 31, 34, 24, 47] [4, 6, 9, 10, 11, 17, 21, 23, 29, 31, 33, 39, 42, 47, 51, 53, 61, 63, 71, 72, 73, 74, 79, 83, 84, 97, 99, 100, 102, 103, 113, 118, 123, 129, 131, 134, 137, 139, 140, 142, 146, 148, 149] = true := by decide
private theorem chunk_7_hit_0_b : checkWit900 (sig900Inv 0xb4ff977ac8) true 119 [0, 1, 7, 64, 8, 9, 67, 73, 58, 22, 77, 82, 24] [1, 5, 7, 11, 13, 14, 16, 24, 28, 30, 35, 39, 41, 43, 45, 47, 48, 54, 57, 58, 73, 78, 83, 84, 90, 93, 102, 107, 108, 111, 114, 117, 121, 122, 123, 124, 125, 128, 130, 132, 135, 146, 149] = true := by decide
private theorem chunk_7_hit_1_q : evalListXor B_INNER 398 0xfd304b7000 = 0xba46ab7718 := by decide
private theorem chunk_7_hit_1_a : checkWit900 0xba46ab7718 true 38 [0, 1, 7, 10, 15, 26, 32, 66, 58, 37, 28, 44, 61] [2, 15, 17, 22, 24, 27, 29, 30, 32, 39, 42, 48, 50, 53, 57, 65, 68, 70, 74, 76, 79, 83, 86, 91, 94, 98, 103, 104, 110, 112, 114, 118, 119, 123, 125, 126, 127, 130, 134, 135, 137, 138, 139] = true := by decide
private theorem chunk_7_hit_1_b : checkWit900 (sig900Inv 0xba46ab7718) true 90 [0, 5, 12, 33, 61, 65, 14, 39, 50, 29, 16, 22, 38, 43] [1, 2, 5, 6, 10, 19, 30, 33, 34, 41, 42, 45, 46, 49, 53, 54, 56, 59, 60, 68, 71, 73, 74, 80, 83, 86, 88, 92, 95, 97, 98, 108, 111, 112, 115, 116, 120, 122, 123, 128, 133, 140, 143] = true := by decide
private theorem chunk_7_hit_2_q : evalListXor B_INNER 1120 0xfd304b7000 = 0x976cd67062 := by decide
private theorem chunk_7_hit_2_a : checkWit900 0x976cd67062 true 44 [0, 5, 12, 33, 61, 65, 14, 46, 44, 81, 27, 39, 53, 56, 73] [9, 10, 12, 15, 26, 29, 32, 35, 39, 43, 53, 56, 63, 67, 77, 78, 81, 89, 90, 95, 104, 107, 115, 120, 121, 123, 125, 128, 131, 132, 136, 139, 142, 145, 146, 151, 154, 156, 159, 161, 165, 166, 167] = true := by decide
private theorem chunk_7_hit_2_b : checkWit900 (sig900Inv 0x976cd67062) true 208 [0, 6, 7, 8, 12, 29, 23, 39, 28, 50, 59, 79, 25, 26, 37, 69] [1, 18, 21, 25, 26, 28, 30, 34, 41, 46, 49, 51, 52, 53, 54, 57, 58, 61, 63, 65, 66, 75, 81, 82, 87, 90, 92, 94, 98, 102, 106, 108, 118, 119, 121, 122, 127, 133, 137, 140, 146, 148, 150] = true := by decide
private theorem chunk_7_hit_3_q : evalListXor B_INNER 2982 0xfd304b7000 = 0xb4305e765d := by decide
private theorem chunk_7_hit_3_a : checkWit900 0xb4305e765d true 244 [0, 4, 7, 9, 10, 24, 28, 17, 37, 50, 12, 25, 43, 51, 59, 66] [3, 4, 14, 16, 22, 25, 27, 28, 30, 49, 51, 52, 54, 55, 56, 65, 68, 71, 75, 76, 78, 83, 84, 86, 89, 91, 95, 99, 102, 105, 108, 109, 111, 113, 114, 115, 119, 124, 126, 134, 139, 148, 158] = true := by decide
private theorem chunk_7_hit_3_b : checkWit900 (sig900Inv 0xb4305e765d) true 232 [0, 2, 5, 12, 6, 14, 20, 52, 61, 33, 25, 7, 79, 68, 72] [1, 2, 4, 10, 23, 33, 35, 38, 40, 45, 46, 48, 50, 51, 53, 55, 56, 61, 62, 66, 68, 70, 73, 74, 79, 80, 82, 86, 89, 90, 92, 96, 101, 102, 109, 115, 117, 118, 121, 132, 142, 144, 148] = true := by decide
private theorem chunk_7_hit_4_q : evalListXor B_INNER 3733 0xfd304b7000 = 0xb01d7e7a97 := by decide
private theorem chunk_7_hit_4_a : checkWit900 0xb01d7e7a97 true 213 [0, 1, 3, 35, 8, 49, 10, 20, 50, 47, 42, 15, 17, 25, 34, 60] [2, 5, 6, 11, 15, 17, 21, 23, 29, 31, 33, 44, 46, 47, 51, 53, 55, 61, 63, 64, 71, 73, 74, 78, 83, 84, 89, 96, 97, 99, 103, 109, 113, 118, 123, 128, 129, 131, 135, 137, 138, 141, 146] = true := by decide
private theorem chunk_7_hit_4_b : checkWit900 (sig900Inv 0xb01d7e7a97) true 163 [0, 4, 5, 17, 51, 10, 28, 21, 67, 24, 18, 25, 30] [1, 5, 7, 13, 14, 16, 21, 28, 30, 35, 38, 39, 41, 45, 47, 48, 52, 59, 68, 78, 83, 85, 86, 89, 90, 93, 100, 102, 107, 108, 111, 114, 117, 121, 123, 124, 125, 130, 133, 135, 140, 149, 152] = true := by decide
private theorem chunk_7_hit_5_q : evalListXor B_INNER 3838 0xfd304b7000 = 0xf748777f7 := by decide
private theorem chunk_7_hit_5_a : checkWit900 0xf748777f7 true 42 [0, 2, 8, 9, 10, 42, 44, 12, 38, 59, 61, 33, 20, 48, 74] [2, 5, 17, 22, 25, 30, 32, 42, 45, 48, 49, 50, 53, 55, 56, 57, 62, 64, 68, 70, 75, 76, 79, 83, 84, 87, 88, 91, 94, 98, 103, 104, 110, 112, 118, 125, 127, 135, 139, 148, 159, 160, 164] = true := by decide
private theorem chunk_7_hit_5_b : checkWit900 (sig900Inv 0xf748777f7) true 7 [0, 1, 4, 8, 39, 5, 73, 6, 12, 37, 76, 10, 38] [1, 3, 5, 10, 13, 25, 30, 34, 41, 42, 43, 45, 46, 49, 54, 56, 60, 62, 66, 68, 71, 75, 80, 83, 84, 86, 88, 90, 97, 99, 103, 112, 113, 114, 116, 120, 123, 133, 138, 140, 143, 144, 148] = true := by decide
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
  have hqeq : evalSliceQ ((7 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xfd304b7000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 7 = 23 from rfl, baseQ_eq_7]
  have hseq : evalSliceS ((7 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x394b4a4d457a23e5c452a50226d8125483b3788499c51e1de0e50d44dbd53a907f8174d53be03139e80df04a58dc6afb24f718dc89c40463a86699a8890a19a862f0ec5bf2e65bf0ff6a2c61d03125bc67c3c96e9b2bb543244efa8169f190305c0f8ba4f08116ad2134b24fff705c5675a8c85e037ce3f05907e54c329eac627fed2b69aaeb67d6552ac6d2e3a8be08109e7e9252c28e902fde9e80c7a30f007d768f273d6b834d1eefa104f9eb99024ec6c11457f322061577286cf8fa88104eb6e2c56789a523c973509c977a8681bbff9083b3a750e10a54030d744d9be23bddd9a2e0f61640656ede661c2160184ed76628811a0c00d8bbe80c8660a096 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 7 = 23 from rfl, baseS_eq_7]
  have hcc := checkChunk_spec [309, 398, 1120, 2982, 3733, 3838] S_INNER 0 0x394b4a4d457a23e5c452a50226d8125483b3788499c51e1de0e50d44dbd53a907f8174d53be03139e80df04a58dc6afb24f718dc89c40463a86699a8890a19a862f0ec5bf2e65bf0ff6a2c61d03125bc67c3c96e9b2bb543244efa8169f190305c0f8ba4f08116ad2134b24fff705c5675a8c85e037ce3f05907e54c329eac627fed2b69aaeb67d6552ac6d2e3a8be08109e7e9252c28e902fde9e80c7a30f007d768f273d6b834d1eefa104f9eb99024ec6c11457f322061577286cf8fa88104eb6e2c56789a523c973509c977a8681bbff9083b3a750e10a54030d744d9be23bddd9a2e0f61640656ede661c2160184ed76628811a0c00d8bbe80c8660a096 chunk_7 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((7 <<< 12) ||| idx12)) (evalSliceS ((7 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([309, 398, 1120, 2982, 3733, 3838] : List Nat) := by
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

/-- UNCONDITIONAL KILL OF ALL `16,384` LEAVES IN `0x900` CANONICAL SLICE #3 QUARTER 1
    (Triple `(1, 34, 37)`, dim `17`, half `1`, `idx ∈ [16384, 32768)`):
    For EVERY `idx ∈ [16384, 32768)`, EVERY `useSig : Bool`, EVERY `α < 256`,
    if `M0_q40_900 (evalSliceQ idx) ≥ 39`, then EITHER `PH60_from_q40_900 q' α` has a zero on `μ_85`
    OR `cntN40nz_q40_900 q' α ≥ 43` (contradicting File #34's `cntN40nz ≤ 42`)! -/
theorem x21_orbit_0x900_slice3_q1_unconditional_kill (idx α : Nat) (useSig : Bool)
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

end APN8X21Orbit0x900Slice3Q1Kill

#print axioms APN8X21Orbit0x900Slice3Q1Kill.x21_orbit_0x900_slice3_q1_unconditional_kill
