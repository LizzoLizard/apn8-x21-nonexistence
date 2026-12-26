/-!
# 8-Bit Big APN (Boss #2): Unconditional Kill of `0x100` Canonical Slice #3
Triple `(1, 2, 35)`, dim `16`, half `0` (`16 × 4,096 = 65,536` leaves).

Standalone pure-`Init` Lean 4.15.0:
  ZERO Mathlib, ZERO imports, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
  ZERO `set_option`, ZERO custom axioms.
-/

namespace APN8X21Orbit0x100Slice3Kill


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
def B_INNER : List Nat := [0x9f06000001, 0x5eb7670402, 0x832fe10004, 0xa12470408, 0x4a53090010, 0xbdcac80020, 0x5c13050040, 0x914dce0080, 0xca6f6c0100, 0xd51c070200, 0x1e26630800, 0x1600ca1000]
def B_OUTER : List Nat := [0x6a09692000, 0x5021644000, 0xe06898000, 0x1fec300000]
def S_INNER : List Nat := [0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118, 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084, 0x4024415a48012bb3b440cf881bfb0da90bb6ef1bd0fe88c244fe18a8758059846463785bac17be39d16f4c9d2816f250a52aa03112c7b608cfe09ae2a3f62d7809c85ed28090c885b11d31e7d05051a3e68f1650250a8cd0940195ea25d32374729b6bb7b41847852d32e157c3ee503655a73d4f17d782da1fc7dd6ab3442ab03e2c02921f8560a8fb0705348088e05eec4f2a6853f32ec1c1a8d880180021100b02b43060819546a71210a17b104f8827d1752f9262161354a2d7cba8b6664c37152b204d0163719378520728a42361252a5e8f644d3a27b5bfe242978698ec25f06b0b21661c60e825f72d1021018a0786f95821120820982530690601c118, 0x212ad6a92e03497be3d08f501609654712d65d5d85ac08a8258f9b525970c8404924f018bef2842a26d22f7195e6ee53dff830b091d48e82661e35c9d7883880073a82bd537d26025c850e6ffe3d13deb0a88f7c1c6b9bd7207e90b3f044daf077f616014d1ef703c808afb4ba3a43d9bc0828aa73d38b9d8d0fa9013866af2c0850c89a331805314eca67a60555d85112d84d5a110d8c05aa4640b25536255003884daed2174a16b2b29a50feb8809eded6f0e584a0379a8b0b2c62d0ff02143218393f861d8ec002f0be2da512c874045ddd2c46c298841a0a04aa67db81bc52217e6d21120601468dcd868440619e5842bd4381980661620f9b039240418c, 0x4a4713e62908aaa1da0cd929f5a55e093be750a572b10e0c5eca93ac5e038a4000053138894223991c288ec2484424d2aaaa4a0f3493e01deec40d844b1c930084aacf9b5813dd4d9123283da0581746a87fe62845bc6e734be8a8b2754d20c717d1df8fe181ce53968a942407e184e95aafce31103c28c4d67ec1a5447ae6c58ad27104a0163d0520aa59f81f871dbd6ce2a3875709cc58a8802c05546d5d44b7234b05d96c166b6a01330f500afa406c2601596286e2a7ba28de838b757d83705eba408055d404b084e05aaa363426139474060c01a271e27eeda5322b5dc20c3433820e41400eaa0f585140041900a1695d920120001f802b6800a008190, 0x2254595e9267ccec7fb2490aacb097e92213e727fb327758dd3a31021db050e00f087073da9e0269a4d00ce0bea130346de66b7ce1303e953ba8c039901dcb1011efb92a1100f5a9d49aa413cff8d0a8c9d0d97faec53a5f3c41af1370838f880c5349c0e2612c317ef26e1e3eb5c84bd47a9baa8799621fec715cf8ea2ef9747f6f2977527a937645182a0241f9dc4353c706ff614eaa8efb6283d340351458637809669b6b484592b21370be8cc994e27bb1453e459410d98925abd4fb021c429af8a908685908167f5c44db224a4730fd318828a85e7ba9e1eab8e74ac9542a51556ea01604016ba862901420601028d5541aa0001460e80a9a4114008184, 0x7f1827121e81076b9dfa0f1295921d60892acfac7094681071f630caefb1698461031bc4b6e73d9cd9af6c69ec3bda87afd98821d2ce3c9690c9d3dae5e7e798005afeab1679af41fbd79a2607ddd1f7a80c9a002161842d82a919c02842d53023a3db3c52600f8035e861478dde90dd0587b5cf13f3524e1be67e029157823819ac86e90b940b18d26f21bf01fc7013ab493e7075b4366488201ab25955c5d46316b1907d014452b3b09b31bd10ef24e1f3401c1231368b2da099f8502355cc67a7120f476059f5cf371e03e37b3b376410de23444050f18025e2e82171313050c0ac4481961661878d35879660611e58deecdfa11212412807a30290400018, 0x36d21661f392424a6292ad8a16fbc07b193c002c3129691818cf08bafe90cd84254e05a8131c89d2bf3aa23ee13176c828481f019b6b22f6a1d083e050e60fa069a55c86a5082357d2b81d41cdf8d1213987a2281514c36a8a100dbb8fd186642178c2384e6ee0d3ee924dd18dcff1ec29977bc2843231c633fe4de3b556680427ffa96f1810102041f2cf140405219611987fad50868e8a53ccc511000121042162360e9604402693d20824361c471039bf61e82efdda2302a047c12c24021052aac28010688bc05dcf362d6404a32125411cc55acac6f2b9a3e240948408ec25306b03c080120029705d869021010a2786f84860981200d05024c28401c108, 0x41f02957f215aeb815c717aa9c3038edcfa3e270f40578d0cfb690c075a0e194061eee60409f1a2a92e547eabdd53e3b6984ed798232341d13ca62a2e4c057187b8afc95d09c91965f2890582b9dd0ad4c54d7666bd88b98e1a92cea1ebba7e42d73db074376a0d6e297d3c3b712476681dd1023ff3b4a5797f76fea8d525110263644162097ec8895ffa012affafbe5fe410021477b14c9ddcce38819112100439273b830938720fdf50ce536b8e6be459e311d825f33dbe521ff9be8920214223a3b37db79a03597bf1b128e93e9e9656a9999380d6a77a5b9e062f3d38c2450332c3f607608607ff880680c60c09e7a827d8060001c61927811691e404188, 0x30800ae1e11591e38c2de2b1195ac0bae641b80594c381404632a70afc92f0a02f2d314077040fc6ca680681bb12e6b5e746444c48acbc6057831dfac723c9600c084bada413aeeeef8d081d345d428f93238855a817230503bb23082f2488145fabbd395882bfe1d07f778e20d04d0fa460bcac36bcb340d140ec4a049f38dc5bac46e18f9011497ca209092e8b4ba0040042f2748518240c841c12d154c4cc218e81e0bf950c67fb0546707910ad386507851a069a22092b0a39a870e9358462a8390555159169d9b0b17d15ddea8a45043f8256eb800d0c7de6ea32fee5507fa2d51dc1960441905ddd551841a0825757008be1920441607782001a41c004, 0x601af819bd7766566d720b52b91107bbef275ffc385d667a297521009cf3bce06f46033d9e64869aa398ae91972ba405f3fefbdc52f838fea98c59799143abb8117a83ed37f3cd6a54ddb4a7d7e8d1ae38ddab4dafebfbdd02409ac050d7ad80568a1c2ed2e6a9a7fada4ff96ff6e915f030fe63a6469119c074fce21aae6b4c43f52feb99728166c698632bc551fc4bc30f4e1f65bc2ccf796a8113c43705dc2aea01fedf6158079630d2d1430aa5b426bb515186a7fc3afd0aa9e3dca5100c509af8a51e6d79d85fbf4e46ec036a426040e5c91d896efa2bb5e6e8c343c5582087473cc1820a212ff5f2ba94004110281585db41021e61f0f796eb9a008080, 0x72dace5dc3f19f1e6ca05c41af502a5bb1a5181dbf0b174298f5ad502817bc940bd4797654f91ff3ab27d7611b1ecef8f9fe1548b3f818658126515ae518007809bfc23c926a9e16dc1596b4105561fa7007e936296bd3870a3c20cb1550d2885fbe29a558878592b062d2fb21dd35e5907064328718d865fc078490388a97e0587e82969f6c017ea7c7cb8d46846c16fe882a13405984851ace03a28d1211804006391e50fd545318824a50c61e8b2824cfe41caa224ba2c702f640485a765c050510139c09cd4011f834283eddd91074fd5f61372b922206580a30445c18447f15952661061001e875b88102410106550b91d64180044090f52d8016418194]
def S_INNER_10 : List Nat := [0x4024415a48012bb3b440cf881bfb0da90bb6ef1bd0fe88c244fe18a8758059846463785bac17be39d16f4c9d2816f250a52aa03112c7b608cfe09ae2a3f62d7809c85ed28090c885b11d31e7d05051a3e68f1650250a8cd0940195ea25d32374729b6bb7b41847852d32e157c3ee503655a73d4f17d782da1fc7dd6ab3442ab03e2c02921f8560a8fb0705348088e05eec4f2a6853f32ec1c1a8d880180021100b02b43060819546a71210a17b104f8827d1752f9262161354a2d7cba8b6664c37152b204d0163719378520728a42361252a5e8f644d3a27b5bfe242978698ec25f06b0b21661c60e825f72d1021018a0786f95821120820982530690601c118, 0x212ad6a92e03497be3d08f501609654712d65d5d85ac08a8258f9b525970c8404924f018bef2842a26d22f7195e6ee53dff830b091d48e82661e35c9d7883880073a82bd537d26025c850e6ffe3d13deb0a88f7c1c6b9bd7207e90b3f044daf077f616014d1ef703c808afb4ba3a43d9bc0828aa73d38b9d8d0fa9013866af2c0850c89a331805314eca67a60555d85112d84d5a110d8c05aa4640b25536255003884daed2174a16b2b29a50feb8809eded6f0e584a0379a8b0b2c62d0ff02143218393f861d8ec002f0be2da512c874045ddd2c46c298841a0a04aa67db81bc52217e6d21120601468dcd868440619e5842bd4381980661620f9b039240418c, 0x4a4713e62908aaa1da0cd929f5a55e093be750a572b10e0c5eca93ac5e038a4000053138894223991c288ec2484424d2aaaa4a0f3493e01deec40d844b1c930084aacf9b5813dd4d9123283da0581746a87fe62845bc6e734be8a8b2754d20c717d1df8fe181ce53968a942407e184e95aafce31103c28c4d67ec1a5447ae6c58ad27104a0163d0520aa59f81f871dbd6ce2a3875709cc58a8802c05546d5d44b7234b05d96c166b6a01330f500afa406c2601596286e2a7ba28de838b757d83705eba408055d404b084e05aaa363426139474060c01a271e27eeda5322b5dc20c3433820e41400eaa0f585140041900a1695d920120001f802b6800a008190, 0x2254595e9267ccec7fb2490aacb097e92213e727fb327758dd3a31021db050e00f087073da9e0269a4d00ce0bea130346de66b7ce1303e953ba8c039901dcb1011efb92a1100f5a9d49aa413cff8d0a8c9d0d97faec53a5f3c41af1370838f880c5349c0e2612c317ef26e1e3eb5c84bd47a9baa8799621fec715cf8ea2ef9747f6f2977527a937645182a0241f9dc4353c706ff614eaa8efb6283d340351458637809669b6b484592b21370be8cc994e27bb1453e459410d98925abd4fb021c429af8a908685908167f5c44db224a4730fd318828a85e7ba9e1eab8e74ac9542a51556ea01604016ba862901420601028d5541aa0001460e80a9a4114008184, 0x7f1827121e81076b9dfa0f1295921d60892acfac7094681071f630caefb1698461031bc4b6e73d9cd9af6c69ec3bda87afd98821d2ce3c9690c9d3dae5e7e798005afeab1679af41fbd79a2607ddd1f7a80c9a002161842d82a919c02842d53023a3db3c52600f8035e861478dde90dd0587b5cf13f3524e1be67e029157823819ac86e90b940b18d26f21bf01fc7013ab493e7075b4366488201ab25955c5d46316b1907d014452b3b09b31bd10ef24e1f3401c1231368b2da099f8502355cc67a7120f476059f5cf371e03e37b3b376410de23444050f18025e2e82171313050c0ac4481961661878d35879660611e58deecdfa11212412807a30290400018, 0x36d21661f392424a6292ad8a16fbc07b193c002c3129691818cf08bafe90cd84254e05a8131c89d2bf3aa23ee13176c828481f019b6b22f6a1d083e050e60fa069a55c86a5082357d2b81d41cdf8d1213987a2281514c36a8a100dbb8fd186642178c2384e6ee0d3ee924dd18dcff1ec29977bc2843231c633fe4de3b556680427ffa96f1810102041f2cf140405219611987fad50868e8a53ccc511000121042162360e9604402693d20824361c471039bf61e82efdda2302a047c12c24021052aac28010688bc05dcf362d6404a32125411cc55acac6f2b9a3e240948408ec25306b03c080120029705d869021010a2786f84860981200d05024c28401c108, 0x41f02957f215aeb815c717aa9c3038edcfa3e270f40578d0cfb690c075a0e194061eee60409f1a2a92e547eabdd53e3b6984ed798232341d13ca62a2e4c057187b8afc95d09c91965f2890582b9dd0ad4c54d7666bd88b98e1a92cea1ebba7e42d73db074376a0d6e297d3c3b712476681dd1023ff3b4a5797f76fea8d525110263644162097ec8895ffa012affafbe5fe410021477b14c9ddcce38819112100439273b830938720fdf50ce536b8e6be459e311d825f33dbe521ff9be8920214223a3b37db79a03597bf1b128e93e9e9656a9999380d6a77a5b9e062f3d38c2450332c3f607608607ff880680c60c09e7a827d8060001c61927811691e404188, 0x30800ae1e11591e38c2de2b1195ac0bae641b80594c381404632a70afc92f0a02f2d314077040fc6ca680681bb12e6b5e746444c48acbc6057831dfac723c9600c084bada413aeeeef8d081d345d428f93238855a817230503bb23082f2488145fabbd395882bfe1d07f778e20d04d0fa460bcac36bcb340d140ec4a049f38dc5bac46e18f9011497ca209092e8b4ba0040042f2748518240c841c12d154c4cc218e81e0bf950c67fb0546707910ad386507851a069a22092b0a39a870e9358462a8390555159169d9b0b17d15ddea8a45043f8256eb800d0c7de6ea32fee5507fa2d51dc1960441905ddd551841a0825757008be1920441607782001a41c004, 0x601af819bd7766566d720b52b91107bbef275ffc385d667a297521009cf3bce06f46033d9e64869aa398ae91972ba405f3fefbdc52f838fea98c59799143abb8117a83ed37f3cd6a54ddb4a7d7e8d1ae38ddab4dafebfbdd02409ac050d7ad80568a1c2ed2e6a9a7fada4ff96ff6e915f030fe63a6469119c074fce21aae6b4c43f52feb99728166c698632bc551fc4bc30f4e1f65bc2ccf796a8113c43705dc2aea01fedf6158079630d2d1430aa5b426bb515186a7fc3afd0aa9e3dca5100c509af8a51e6d79d85fbf4e46ec036a426040e5c91d896efa2bb5e6e8c343c5582087473cc1820a212ff5f2ba94004110281585db41021e61f0f796eb9a008080, 0x72dace5dc3f19f1e6ca05c41af502a5bb1a5181dbf0b174298f5ad502817bc940bd4797654f91ff3ab27d7611b1ecef8f9fe1548b3f818658126515ae518007809bfc23c926a9e16dc1596b4105561fa7007e936296bd3870a3c20cb1550d2885fbe29a558878592b062d2fb21dd35e5907064328718d865fc078490388a97e0587e82969f6c017ea7c7cb8d46846c16fe882a13405984851ace03a28d1211804006391e50fd545318824a50c61e8b2824cfe41caa224ba2c702f640485a765c050510139c09cd4011f834283eddd91074fd5f61372b922206580a30445c18447f15952661061001e875b88102410106550b91d64180044090f52d8016418194]
def S_OUTER : List Nat := [0x26226c6b7be75e5c68f2da93b409675444b98f3cc86667b8101f3548d850d0546f74671b9e0a8463331a8f3331e7be158be6fad8c0889af0382659b19733e20068af9afdf410cd468aafa60efdf5d0f709883e28654adbfd7c6b99886c9b550452c3d089b2729990baf2e7915fbbd1f5d42a42213e76a81e2d25a0628231023037eecaf5356167a62fb24aa4440dcc5c930726ae61b70447698aa03b1563c1142a8232b6c663835021d0133445b6cf8aa3f19541ba55fffb1183ca0baccc61d475b7393e947011005fb7722875366956250459f91f2adc75a3cc0262d3beb0085fe51269c1e2140101550a00004121965f428542e182106118dd35c100414094, 0x30decdcefc76e7f7f01a425820329222ff636ab6fbc3771aec031292a6126d80466a21907ef62d4ca970a049423392b9f63c5c4933fea49f76c51e68134866a00cb57601a6f270d487cd959c3db0832ef82d714e093f548acc04b50b3e5227985adcd13b22e123c461b0247f1d61229e55d570c8c8fc8243f2a0a4daaf88954077c9ede999e970f71902cb39c0a5258080891451045f80a1128a011884121084217249b6a66891630402c0c1f8846c188208e158a84a6a68a0238c0048c812004288ea8d557024f1cd4d90020102220530b514c1340162f282180850464a88442211156ec1e40e602975122a9020201008c75508c1001a01927d0caa94008184, 0x169ae4cdfce7cc55a41f88e8ba689a8e6c5c9af92da8f67aba399ba08bc1895061274bd60a6313a75a1d468cdbe946c55570fc8541af8a9575755609f75bef600c152dade6e09c6ebf50808109bd928cde2b4a1f7825332fefef9509cdff0d04056ebd89366fda87808707be3c2791b4399f080faef25100aef962a1112ceeb401bdab71347c1d377e874039eca70e66ad997d5163f1986c778ebb284d2704cc63fe88f8c6fb1a1546158650b9a600aa1e7cc4e32ea3324808a9ebf138ed704c5787faa40265d60c5fb7b37c67c988db51b7f036238fd8583fbfe4a8930bdd180296d21a808610001500e8500820a10022c3c0d0808a144170aaba400e000014, 0x3e3849496e935fab9595c5399629354c56b9b54da7a380aa3bae9912d9b0d8304745e559bcea85225a928f7b0de6b6d88bff205cb15c0684394e60ead00879406e1fbfd4d6e460fe60bfa34fee30d3d22d88a7798461fb72391796a934e5d8d807e76c08cb17b337ca15e5886a3fd97a75ba68c483526b1f2d6749f8ba0aadb403b769f521080619009aa1bfad7bd27f178e6c99530c8c805f86dbb00403319c6a788a68969f5e17d4f795058434c0b642fe51473ea75f3293a873cb8092505c459ffab09414cc584afadf57f7b79ad9549b3cea5ce51a0baff1ec30a716d0005d404008e19214207afd67d41e61e1125dcfc4dcc1100460c8753cc100410010]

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
private theorem chunk_0_0 : checkChunk [0, 637, 1070, 1776, 2173, 2616, 3048, 3155, 3334, 3352, 3622, 3989] S_INNER_10 0 0x0 = true := by decide
private theorem chunk_0_1 : checkChunk [0, 637, 1070, 1776, 2173, 2616, 3048, 3155, 3334, 3352, 3622, 3989] S_INNER_10 1 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 = true := by decide
private theorem chunk_0_2 : checkChunk [0, 637, 1070, 1776, 2173, 2616, 3048, 3155, 3334, 3352, 3622, 3989] S_INNER_10 2 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 = true := by decide
private theorem chunk_0_3 : checkChunk [0, 637, 1070, 1776, 2173, 2616, 3048, 3155, 3334, 3352, 3622, 3989] S_INNER_10 3 0x2ca4b4b37be027ae42877772acc272d038f8b26e48726ff04ace0338db50dc50617793837d1006d3670883a5c307a4219a4b8e8098599e789824eccb42767a701aa8223f851d45c7f097a775ddd8115765fbbd000793d36d1357b8ba5766f7f05ffd36fac977f5c3cc8f9ca1a5e467d7c072eb27d45cba854116b9885e22fdd86cfc80804f72835e29c00fa06e2f47a2800f189d53fe2e4e34e65d73543625440312c59e9f6c0436f9950f91f41a0030a79fe420026af9ab9a82bc6854596648270d101f846de6505f8551173405d8bc54fe1f67656d6451025004a8414c19f42f157d6621800821d105f76d0a01810e2518b8d701101c4122a787a81601819c = true := by decide
theorem chunk_0 : checkChunk [0, 637, 1070, 1776, 2173, 2616, 3048, 3155, 3334, 3352, 3622, 3989] S_INNER 0 0x0 = true := by
  have hx0 : (0x0 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 := by decide
  have hx1 : (0x0 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 := by decide
  have hx2 : (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x2ca4b4b37be027ae42877772acc272d038f8b26e48726ff04ace0338db50dc50617793837d1006d3670883a5c307a4219a4b8e8098599e789824eccb42767a701aa8223f851d45c7f097a775ddd8115765fbbd000793d36d1357b8ba5766f7f05ffd36fac977f5c3cc8f9ca1a5e467d7c072eb27d45cba854116b9885e22fdd86cfc80804f72835e29c00fa06e2f47a2800f189d53fe2e4e34e65d73543625440312c59e9f6c0436f9950f91f41a0030a79fe420026af9ab9a82bc6854596648270d101f846de6505f8551173405d8bc54fe1f67656d6451025004a8414c19f42f157d6621800821d105f76d0a01810e2518b8d701101c4122a787a81601819c := by decide
  have h01 : checkChunk [0, 637, 1070, 1776, 2173, 2616, 3048, 3155, 3334, 3352, 3622, 3989] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x0 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_0_0, by rw [hx1]; exact chunk_0_1⟩
  have h23 : checkChunk [0, 637, 1070, 1776, 2173, 2616, 3048, 3155, 3334, 3352, 3622, 3989] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_0_2, by rw [hx2]; exact chunk_0_3⟩
  change checkChunk [0, 637, 1070, 1776, 2173, 2616, 3048, 3155, 3334, 3352, 3622, 3989] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x0 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_0_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (0, 0x0, [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50]),
  (637, 0xfac84313e4, [0, 1, 6, 9, 63, 73, 59], [0, 1, 6, 9, 63, 73, 59], [0, 1, 6, 9, 63, 73, 59]),
  (1070, 0x3f16a0f42, [0, 6, 7, 36, 28, 56, 23, 58, 48, 33, 30, 54], [0, 6, 7, 36, 28, 56, 23, 32, 71, 51, 30, 31], [0, 6, 7, 36, 23, 74, 48, 71, 30, 63]),
  (1776, 0xe75f8c04f6, [0, 3, 5, 22, 39, 6, 25, 61, 62], [0, 3, 5, 22, 39, 6, 25, 61, 62], [0, 3, 5, 22, 39, 6, 25, 61, 62]),
  (2173, 0xe6e1a213e1, [0, 1, 6, 9, 63, 73, 59], [0, 1, 6, 9, 63, 73, 59], [0, 1, 6, 9, 63, 73, 59]),
  (2616, 0x1b184601c5, [0, 5, 6, 14, 78, 8, 60, 31, 65, 18, 35, 61, 41], [0, 5, 6, 14, 78, 8, 60, 31, 65, 18, 35, 61, 41], [0, 5, 6, 14, 78, 8, 60, 31, 65, 18, 23, 41, 64]),
  (3048, 0x77de0e057d, [0, 5, 6, 14, 78, 7, 9, 20, 67], [0, 5, 6, 14, 78, 7, 9, 20, 67], [0, 5, 6, 14, 78, 7, 9, 20, 67]),
  (3155, 0xe510c81ca3, [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80]),
  (3334, 0x99440a0b, [0, 1, 3, 41, 61, 6, 27, 44, 34, 51, 68, 17], [0, 1, 3, 41, 61, 6, 16, 60, 36, 17, 34, 51], [0, 1, 3, 41, 61, 6, 11, 16, 34, 17, 51, 68]),
  (3352, 0x908182018b, [0, 1, 5, 25, 6, 62, 14, 72, 74, 47, 79], [0, 1, 5, 25, 6, 62, 21, 24, 79, 74, 72], [0, 1, 5, 32, 6, 7, 56, 24, 72, 79, 47, 74]),
  (3622, 0xd5b7e70e47, [0, 2, 3, 29, 40, 5, 41, 18, 14, 49, 28], [0, 2, 3, 29, 40, 5, 41, 18, 14, 49, 28], [0, 2, 3, 29, 40, 5, 41, 18, 14, 49, 28]),
  (3989, 0x508ecb129f, [0, 2, 4, 9, 59, 63, 73], [0, 2, 4, 9, 59, 63, 73], [0, 2, 4, 9, 59, 63, 73]),
]
private theorem chunk_0_hits_killed :
    ([0, 637, 1070, 1776, 2173, 2616, 3048, 3155, 3334, 3352, 3622, 3989]).all (fun idx12 =>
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
  have hcc := checkChunk_spec [0, 637, 1070, 1776, 2173, 2616, 3048, 3155, 3334, 3352, 3622, 3989] S_INNER 0 0x0 chunk_0 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((0 <<< 12) ||| idx12)) (evalSliceS ((0 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([0, 637, 1070, 1776, 2173, 2616, 3048, 3155, 3334, 3352, 3622, 3989] : List Nat) := by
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

private theorem baseQ_eq_1 : evalListXor B_OUTER.reverse 1 0 = 0x6a09692000 := by decide
private theorem baseS_eq_1 : evalListXor S_OUTER.reverse 1 0 = 0x26226c6b7be75e5c68f2da93b409675444b98f3cc86667b8101f3548d850d0546f74671b9e0a8463331a8f3331e7be158be6fad8c0889af0382659b19733e20068af9afdf410cd468aafa60efdf5d0f709883e28654adbfd7c6b99886c9b550452c3d089b2729990baf2e7915fbbd1f5d42a42213e76a81e2d25a0628231023037eecaf5356167a62fb24aa4440dcc5c930726ae61b70447698aa03b1563c1142a8232b6c663835021d0133445b6cf8aa3f19541ba55fffb1183ca0baccc61d475b7393e947011005fb7722875366956250459f91f2adc75a3cc0262d3beb0085fe51269c1e2140101550a00004121965f428542e182106118dd35c100414094 := by decide
private theorem chunk_1_0 : checkChunk [46, 595, 712, 1022, 1246, 1294, 1565, 1584, 1750, 2070, 2336, 2843, 2950, 3022, 3179, 3310, 3814, 3925] S_INNER_10 0 0x26226c6b7be75e5c68f2da93b409675444b98f3cc86667b8101f3548d850d0546f74671b9e0a8463331a8f3331e7be158be6fad8c0889af0382659b19733e20068af9afdf410cd468aafa60efdf5d0f709883e28654adbfd7c6b99886c9b550452c3d089b2729990baf2e7915fbbd1f5d42a42213e76a81e2d25a0628231023037eecaf5356167a62fb24aa4440dcc5c930726ae61b70447698aa03b1563c1142a8232b6c663835021d0133445b6cf8aa3f19541ba55fffb1183ca0baccc61d475b7393e947011005fb7722875366956250459f91f2adc75a3cc0262d3beb0085fe51269c1e2140101550a00004121965f428542e182106118dd35c100414094 = true := by decide
private theorem chunk_1_1 : checkChunk [46, 595, 712, 1022, 1246, 1294, 1565, 1584, 1750, 2070, 2336, 2843, 2950, 3022, 3179, 3310, 3814, 3925] S_INNER_10 1 0x4a5095864b125038719853591f22addbab4015996543914a99468f886aa179144d738cc7c4093ed571b7e9ab6eba9268da430215830294efed7b2fa876f03d887b285f80a11d503cbf7d36751265407a557c727f9a8fec92b6bc37c98c4470007ba4d4f7ad0d21b3631a4d700ace88f569ffce46946efbd6d3dcc9c3f345fc4c435a8cef5d869070f85faeb60155f017399e5db707419cab12c41b635954c5506306b78eab1e1014a2e208e4f61a663cb8ad55da94a6cb3a3ea243e2d43165d0679d1319d70c842993486a2ce37fbb1574fbaaea3f8f8626983be4ea057571905544c444e1000041eef55a11166161927ddec5cfe1880061e8f7868110410010 = true := by decide
private theorem chunk_1_2 : checkChunk [46, 595, 712, 1022, 1246, 1294, 1565, 1584, 1750, 2070, 2336, 2843, 2950, 3022, 3179, 3310, 3814, 3925] S_INNER_10 2 0x66f4213530f27796331f242bb3e0df0b93b8a7f72d31febad3888cb0b1f1a5442c041f44b919380616bf6a0eadbd364940088c951b5b0a97755fc363348647f861807dbf240015fb4fea9100cfbd512d3087cf7f9d1c3fffa5eb8f73db2287f02459e20d647ad470af95d1d1af2aef22a98d25614032415392ca704bad6701942fa60c6f12f4132ed19fa1166f7ab7b5b991452a54bfb2e5262246100d62e01460147210347214225b7707750200660c1f32b1fa96cc3291a420ff8a806803984090030653616279cccd3b3bd77a63a92005b58d5ae2e2779a6be042443968647a51b922c08008603ff0ad7c1c60e09c58c67d18e0981c20ca5001290640818c = true := by decide
private theorem chunk_1_3 : checkChunk [46, 595, 712, 1022, 1246, 1294, 1565, 1584, 1750, 2070, 2336, 2843, 2950, 3022, 3179, 3310, 3814, 3925] S_INNER_10 3 0xa86d8d8000779f22a75ade118cb15847c413d52801408485ad1367003000c040e03f498e31a82b054120c96f2e01a3411ad745858d10488a002b57ad54598707207b8c2710d88817a38017b202dc1a06c73832862d908906f3c21323bfda2f40d3ee6737b056c53767d7b30fa5fb6221458a906ea2a129b6c3319eadc13ffe85b124a757a13e4f8067245042a228bfe13083e3332492a095d6cfd484155e4502990f728590f8766d8451ca5b1accfba046e7161b83f06508b017663f895079c52ba2921101df7500032233f4133b1ea71fa469e7a47b824a19c06ca92f2a9fc70f06f0fe0621c20d050fd6d0a40a0987a5a3d95e0920c203a7ab2691640c108 = true := by decide
theorem chunk_1 : checkChunk [46, 595, 712, 1022, 1246, 1294, 1565, 1584, 1750, 2070, 2336, 2843, 2950, 3022, 3179, 3310, 3814, 3925] S_INNER 0 0x26226c6b7be75e5c68f2da93b409675444b98f3cc86667b8101f3548d850d0546f74671b9e0a8463331a8f3331e7be158be6fad8c0889af0382659b19733e20068af9afdf410cd468aafa60efdf5d0f709883e28654adbfd7c6b99886c9b550452c3d089b2729990baf2e7915fbbd1f5d42a42213e76a81e2d25a0628231023037eecaf5356167a62fb24aa4440dcc5c930726ae61b70447698aa03b1563c1142a8232b6c663835021d0133445b6cf8aa3f19541ba55fffb1183ca0baccc61d475b7393e947011005fb7722875366956250459f91f2adc75a3cc0262d3beb0085fe51269c1e2140101550a00004121965f428542e182106118dd35c100414094 = true := by
  have hx0 : (0x26226c6b7be75e5c68f2da93b409675444b98f3cc86667b8101f3548d850d0546f74671b9e0a8463331a8f3331e7be158be6fad8c0889af0382659b19733e20068af9afdf410cd468aafa60efdf5d0f709883e28654adbfd7c6b99886c9b550452c3d089b2729990baf2e7915fbbd1f5d42a42213e76a81e2d25a0628231023037eecaf5356167a62fb24aa4440dcc5c930726ae61b70447698aa03b1563c1142a8232b6c663835021d0133445b6cf8aa3f19541ba55fffb1183ca0baccc61d475b7393e947011005fb7722875366956250459f91f2adc75a3cc0262d3beb0085fe51269c1e2140101550a00004121965f428542e182106118dd35c100414094 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x66f4213530f27796331f242bb3e0df0b93b8a7f72d31febad3888cb0b1f1a5442c041f44b919380616bf6a0eadbd364940088c951b5b0a97755fc363348647f861807dbf240015fb4fea9100cfbd512d3087cf7f9d1c3fffa5eb8f73db2287f02459e20d647ad470af95d1d1af2aef22a98d25614032415392ca704bad6701942fa60c6f12f4132ed19fa1166f7ab7b5b991452a54bfb2e5262246100d62e01460147210347214225b7707750200660c1f32b1fa96cc3291a420ff8a806803984090030653616279cccd3b3bd77a63a92005b58d5ae2e2779a6be042443968647a51b922c08008603ff0ad7c1c60e09c58c67d18e0981c20ca5001290640818c := by decide
  have hx1 : (0x26226c6b7be75e5c68f2da93b409675444b98f3cc86667b8101f3548d850d0546f74671b9e0a8463331a8f3331e7be158be6fad8c0889af0382659b19733e20068af9afdf410cd468aafa60efdf5d0f709883e28654adbfd7c6b99886c9b550452c3d089b2729990baf2e7915fbbd1f5d42a42213e76a81e2d25a0628231023037eecaf5356167a62fb24aa4440dcc5c930726ae61b70447698aa03b1563c1142a8232b6c663835021d0133445b6cf8aa3f19541ba55fffb1183ca0baccc61d475b7393e947011005fb7722875366956250459f91f2adc75a3cc0262d3beb0085fe51269c1e2140101550a00004121965f428542e182106118dd35c100414094 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x4a5095864b125038719853591f22addbab4015996543914a99468f886aa179144d738cc7c4093ed571b7e9ab6eba9268da430215830294efed7b2fa876f03d887b285f80a11d503cbf7d36751265407a557c727f9a8fec92b6bc37c98c4470007ba4d4f7ad0d21b3631a4d700ace88f569ffce46946efbd6d3dcc9c3f345fc4c435a8cef5d869070f85faeb60155f017399e5db707419cab12c41b635954c5506306b78eab1e1014a2e208e4f61a663cb8ad55da94a6cb3a3ea243e2d43165d0679d1319d70c842993486a2ce37fbb1574fbaaea3f8f8626983be4ea057571905544c444e1000041eef55a11166161927ddec5cfe1880061e8f7868110410010 := by decide
  have hx2 : (0x66f4213530f27796331f242bb3e0df0b93b8a7f72d31febad3888cb0b1f1a5442c041f44b919380616bf6a0eadbd364940088c951b5b0a97755fc363348647f861807dbf240015fb4fea9100cfbd512d3087cf7f9d1c3fffa5eb8f73db2287f02459e20d647ad470af95d1d1af2aef22a98d25614032415392ca704bad6701942fa60c6f12f4132ed19fa1166f7ab7b5b991452a54bfb2e5262246100d62e01460147210347214225b7707750200660c1f32b1fa96cc3291a420ff8a806803984090030653616279cccd3b3bd77a63a92005b58d5ae2e2779a6be042443968647a51b922c08008603ff0ad7c1c60e09c58c67d18e0981c20ca5001290640818c ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0xa86d8d8000779f22a75ade118cb15847c413d52801408485ad1367003000c040e03f498e31a82b054120c96f2e01a3411ad745858d10488a002b57ad54598707207b8c2710d88817a38017b202dc1a06c73832862d908906f3c21323bfda2f40d3ee6737b056c53767d7b30fa5fb6221458a906ea2a129b6c3319eadc13ffe85b124a757a13e4f8067245042a228bfe13083e3332492a095d6cfd484155e4502990f728590f8766d8451ca5b1accfba046e7161b83f06508b017663f895079c52ba2921101df7500032233f4133b1ea71fa469e7a47b824a19c06ca92f2a9fc70f06f0fe0621c20d050fd6d0a40a0987a5a3d95e0920c203a7ab2691640c108 := by decide
  have h01 : checkChunk [46, 595, 712, 1022, 1246, 1294, 1565, 1584, 1750, 2070, 2336, 2843, 2950, 3022, 3179, 3310, 3814, 3925] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x26226c6b7be75e5c68f2da93b409675444b98f3cc86667b8101f3548d850d0546f74671b9e0a8463331a8f3331e7be158be6fad8c0889af0382659b19733e20068af9afdf410cd468aafa60efdf5d0f709883e28654adbfd7c6b99886c9b550452c3d089b2729990baf2e7915fbbd1f5d42a42213e76a81e2d25a0628231023037eecaf5356167a62fb24aa4440dcc5c930726ae61b70447698aa03b1563c1142a8232b6c663835021d0133445b6cf8aa3f19541ba55fffb1183ca0baccc61d475b7393e947011005fb7722875366956250459f91f2adc75a3cc0262d3beb0085fe51269c1e2140101550a00004121965f428542e182106118dd35c100414094 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_1_0, by rw [hx1]; exact chunk_1_1⟩
  have h23 : checkChunk [46, 595, 712, 1022, 1246, 1294, 1565, 1584, 1750, 2070, 2336, 2843, 2950, 3022, 3179, 3310, 3814, 3925] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x66f4213530f27796331f242bb3e0df0b93b8a7f72d31febad3888cb0b1f1a5442c041f44b919380616bf6a0eadbd364940088c951b5b0a97755fc363348647f861807dbf240015fb4fea9100cfbd512d3087cf7f9d1c3fffa5eb8f73db2287f02459e20d647ad470af95d1d1af2aef22a98d25614032415392ca704bad6701942fa60c6f12f4132ed19fa1166f7ab7b5b991452a54bfb2e5262246100d62e01460147210347214225b7707750200660c1f32b1fa96cc3291a420ff8a806803984090030653616279cccd3b3bd77a63a92005b58d5ae2e2779a6be042443968647a51b922c08008603ff0ad7c1c60e09c58c67d18e0981c20ca5001290640818c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_1_2, by rw [hx2]; exact chunk_1_3⟩
  change checkChunk [46, 595, 712, 1022, 1246, 1294, 1565, 1584, 1750, 2070, 2336, 2843, 2950, 3022, 3179, 3310, 3814, 3925] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x26226c6b7be75e5c68f2da93b409675444b98f3cc86667b8101f3548d850d0546f74671b9e0a8463331a8f3331e7be158be6fad8c0889af0382659b19733e20068af9afdf410cd468aafa60efdf5d0f709883e28654adbfd7c6b99886c9b550452c3d089b2729990baf2e7915fbbd1f5d42a42213e76a81e2d25a0628231023037eecaf5356167a62fb24aa4440dcc5c930726ae61b70447698aa03b1563c1142a8232b6c663835021d0133445b6cf8aa3f19541ba55fffb1183ca0baccc61d475b7393e947011005fb7722875366956250459f91f2adc75a3cc0262d3beb0085fe51269c1e2140101550a00004121965f428542e182106118dd35c100414094 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_1_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (46, 0x374f642b40, [0, 1, 4, 8, 18, 69, 6, 25, 43, 21, 13, 41], [0, 1, 4, 8, 18, 69, 6, 24, 58, 43, 20, 48], [0, 1, 4, 61, 6, 25, 58, 43, 66]),
  (595, 0xcd872738a4, [0, 1, 6, 21, 63, 48, 7, 36, 10, 50, 24, 26, 83], [0, 1, 6, 21, 63, 48, 7, 15, 83, 41, 26, 24], [0, 1, 6, 73, 7, 36, 47, 10, 50, 83, 26]),
  (712, 0xd4d0252134, [0, 1, 5, 23, 46, 6, 40, 14, 18, 28, 30], [0, 1, 5, 23, 46, 6, 40, 44, 18, 28, 14, 30], [0, 1, 5, 23, 46, 6, 40, 44, 28, 14, 18, 30]),
  (1022, 0xd8a6cd2ffc, [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14]),
  (1246, 0x533f092fb2, [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78]),
  (1294, 0x3ff9412b0a, [0, 1, 5, 25, 43, 66, 58], [0, 1, 5, 25, 43, 66, 58], [0, 1, 5, 25, 43, 66, 58]),
  (1565, 0x2faf803786, [0, 2, 3, 25, 34, 29, 27, 40], [0, 2, 3, 25, 34, 29, 27, 40], [0, 2, 3, 25, 34, 29, 27, 40]),
  (1584, 0x7acf2424c6, [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71]),
  (1750, 0x1a7f842eb6, [0, 1, 3, 18, 33, 35, 52, 69], [0, 1, 3, 18, 33, 35, 52, 69], [0, 1, 3, 18, 33, 35, 52, 69]),
  (2070, 0xaf78c32a81, [0, 1, 2, 10, 5, 41, 18, 14, 9, 67, 20, 7], [0, 1, 2, 72, 47, 31, 5, 41, 67, 20, 7, 9, 14], [0, 1, 2, 10, 5, 41, 18, 14, 48, 7, 35, 67, 9]),
  (2336, 0xa30e2b2449, [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78]),
  (2843, 0x2f36c43d8d, [0, 3, 4, 70, 26, 6, 13, 25, 34, 84], [0, 3, 4, 70, 26, 6, 16, 32, 71, 13, 34, 84], [0, 3, 4, 70, 26, 6, 34, 13, 25, 84]),
  (2950, 0xfd5ba22e1d, [0, 6, 7, 66, 11, 30, 76, 35, 68, 53], [0, 6, 7, 66, 11, 30, 68, 35, 76, 53], [0, 6, 7, 66, 11, 30, 61, 47, 81, 76, 53, 35]),
  (3022, 0x8afe062f3d, [0, 1, 2, 64, 5, 14, 68, 78], [0, 1, 2, 74, 5, 42, 78, 14, 68, 64], [0, 1, 2, 64, 5, 14, 68, 78]),
  (3179, 0x8828063d63, [0, 4, 5, 17, 51, 50, 7, 9, 44, 13, 23], [0, 4, 5, 17, 51, 50, 7, 9, 44, 13, 23], [0, 4, 5, 17, 51, 50, 7, 9, 44, 13, 23]),
  (3310, 0x167c22f73, [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14]),
  (3814, 0x48274f2e77, [0, 5, 6, 14, 78, 7, 10, 27, 30, 72, 16, 35, 38, 61], [0, 5, 6, 14, 78, 7, 47, 71, 41, 33, 16, 35, 37], [0, 5, 6, 14, 78, 7, 25, 72, 47, 71, 16, 32, 35]),
  (3925, 0xcd1e6332af, [0, 1, 5, 23, 66, 25, 6, 78, 9, 44, 64, 68], [0, 1, 5, 82, 6, 14, 64, 68, 78], [0, 1, 5, 23, 66, 25, 6, 9, 44, 14, 64, 7]),
]
private theorem chunk_1_hits_killed :
    ([46, 595, 712, 1022, 1246, 1294, 1565, 1584, 1750, 2070, 2336, 2843, 2950, 3022, 3179, 3310, 3814, 3925]).all (fun idx12 =>
      chunk_1_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x6a09692000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((1 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x6a09692000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 1 = 1 from rfl, baseQ_eq_1]
  have hseq : evalSliceS ((1 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x26226c6b7be75e5c68f2da93b409675444b98f3cc86667b8101f3548d850d0546f74671b9e0a8463331a8f3331e7be158be6fad8c0889af0382659b19733e20068af9afdf410cd468aafa60efdf5d0f709883e28654adbfd7c6b99886c9b550452c3d089b2729990baf2e7915fbbd1f5d42a42213e76a81e2d25a0628231023037eecaf5356167a62fb24aa4440dcc5c930726ae61b70447698aa03b1563c1142a8232b6c663835021d0133445b6cf8aa3f19541ba55fffb1183ca0baccc61d475b7393e947011005fb7722875366956250459f91f2adc75a3cc0262d3beb0085fe51269c1e2140101550a00004121965f428542e182106118dd35c100414094 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 1 = 1 from rfl, baseS_eq_1]
  have hcc := checkChunk_spec [46, 595, 712, 1022, 1246, 1294, 1565, 1584, 1750, 2070, 2336, 2843, 2950, 3022, 3179, 3310, 3814, 3925] S_INNER 0 0x26226c6b7be75e5c68f2da93b409675444b98f3cc86667b8101f3548d850d0546f74671b9e0a8463331a8f3331e7be158be6fad8c0889af0382659b19733e20068af9afdf410cd468aafa60efdf5d0f709883e28654adbfd7c6b99886c9b550452c3d089b2729990baf2e7915fbbd1f5d42a42213e76a81e2d25a0628231023037eecaf5356167a62fb24aa4440dcc5c930726ae61b70447698aa03b1563c1142a8232b6c663835021d0133445b6cf8aa3f19541ba55fffb1183ca0baccc61d475b7393e947011005fb7722875366956250459f91f2adc75a3cc0262d3beb0085fe51269c1e2140101550a00004121965f428542e182106118dd35c100414094 chunk_1 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((1 <<< 12) ||| idx12)) (evalSliceS ((1 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([46, 595, 712, 1022, 1246, 1294, 1565, 1584, 1750, 2070, 2336, 2843, 2950, 3022, 3179, 3310, 3814, 3925] : List Nat) := by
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

private theorem baseQ_eq_2 : evalListXor B_OUTER.reverse 2 0 = 0x5021644000 := by decide
private theorem baseS_eq_2 : evalListXor S_OUTER.reverse 2 0 = 0x30decdcefc76e7f7f01a425820329222ff636ab6fbc3771aec031292a6126d80466a21907ef62d4ca970a049423392b9f63c5c4933fea49f76c51e68134866a00cb57601a6f270d487cd959c3db0832ef82d714e093f548acc04b50b3e5227985adcd13b22e123c461b0247f1d61229e55d570c8c8fc8243f2a0a4daaf88954077c9ede999e970f71902cb39c0a5258080891451045f80a1128a011884121084217249b6a66891630402c0c1f8846c188208e158a84a6a68a0238c0048c812004288ea8d557024f1cd4d90020102220530b514c1340162f282180850464a88442211156ec1e40e602975122a9020201008c75508c1001a01927d0caa94008184 := by decide
private theorem chunk_2_0 : checkChunk [66, 402, 529, 799, 1052, 1072, 1599, 1924, 2065, 2330, 2668, 2986, 3180, 3460, 3591, 3650, 4089] S_INNER_10 0 0x30decdcefc76e7f7f01a425820329222ff636ab6fbc3771aec031292a6126d80466a21907ef62d4ca970a049423392b9f63c5c4933fea49f76c51e68134866a00cb57601a6f270d487cd959c3db0832ef82d714e093f548acc04b50b3e5227985adcd13b22e123c461b0247f1d61229e55d570c8c8fc8243f2a0a4daaf88954077c9ede999e970f71902cb39c0a5258080891451045f80a1128a011884121084217249b6a66891630402c0c1f8846c188208e158a84a6a68a0238c0048c812004288ea8d557024f1cd4d90020102220530b514c1340162f282180850464a88442211156ec1e40e602975122a9020201008c75508c1001a01927d0caa94008184 = true := by decide
private theorem chunk_2_1 : checkChunk [66, 402, 529, 799, 1052, 1072, 1599, 1924, 2065, 2330, 2668, 2986, 3180, 3460, 3591, 3650, 4089] S_INNER_10 1 0x5cac3423cc83e993e970cb928b1958ad109af01356e681e8655aa85214e3c4c0646dca4c24f597faebddc6d11d6ebec4a799a4847074aa80a3986871f28bb9281f32b37cf3ffedaeb21f05e7d22013a3a4d93d19f6fa63e506d31b4ade8d029c73bbd5453d9e9be7b8588e9e48147b9ee800fcaf62e4d18b0c59cd7bdefc6b3c037dabf3f10e8721ceef2f2b85fd19cb2a106f4862a9184d69c4ba40c82514c068f6cc8ecb1502278730db114b28c5ae995421c386b95ea98f0205e93035160450a2c0aa160cb1d801b28806974bf046614ae7d214a438a1b9efeed8908149dc28b0c343e1061a20c6d5423b860060142a5b1585c10a0a016257bfea8400c100 = true := by decide
private theorem chunk_2_2 : checkChunk [66, 402, 529, 799, 1052, 1072, 1599, 1924, 2065, 2330, 2668, 2986, 3180, 3460, 3591, 3650, 4089] S_INNER_10 2 0x70088090b763ce3dabf7bce027db2a7d2862427d1e94ee182f94ab6acfb31890051a59cf59e591298cd54574de691ae53dd22a04e82d34f83bbc84bab0fdc358059a914376e2a8694288a2920ff802f4c1228019f169b0881584a3f089ebf56c2c46e3bff4e96e2474d7123fedf01c4928721788b6b86b0e4d4f74f380de96e46f812b73be7c047fe72f208bebd25e69aa1f77d5315736035d22e7339c1331846be40910547906117ea5d480bf32c59e3ecbc5e384d3a7021580b981646c704c77afd0b5926157885e37d911a34e28fa35b4f8b571c95cf0bbbfea70d1cd502807a5be25c086120117d0b5568c01e11a0f43ad52c01a164040f038429201409c = true := by decide
private theorem chunk_2_3 : checkChunk [66, 402, 529, 799, 1052, 1072, 1599, 1924, 2065, 2330, 2668, 2986, 3180, 3460, 3591, 3650, 4089] S_INNER_10 3 0x1c7a797d8796c059b29d352a8cf0e0f2c79bd8d8b3b118eaa6cd11aa7d42b1d0271db21303e62b9fce7823ec813436986c77d2c9aba73ae7eee1f2a3513e1cd0161d543e23ef3513775a32e9e06892799dd6cc4e0eac87e7df530db16934d0680521e7c1eb96d607ad3fb8deb885454995a79bef1ca038c6b3b61d52f1aa68981b356d69d69bf3a930c2c499ae8a622200860ccc57a1aeef266c5c6bd02435c022608c2839049555fd97cf500c9e6c2825970578aa2093c33aa130681c9174486585fa92d11dc2a192c8c1153507fab9644b0ba6516c06a380480cf8070691b00d046808e0640641f870e5479a21a11e2ddfeddfc0100640b0da8b0282010018 = true := by decide
theorem chunk_2 : checkChunk [66, 402, 529, 799, 1052, 1072, 1599, 1924, 2065, 2330, 2668, 2986, 3180, 3460, 3591, 3650, 4089] S_INNER 0 0x30decdcefc76e7f7f01a425820329222ff636ab6fbc3771aec031292a6126d80466a21907ef62d4ca970a049423392b9f63c5c4933fea49f76c51e68134866a00cb57601a6f270d487cd959c3db0832ef82d714e093f548acc04b50b3e5227985adcd13b22e123c461b0247f1d61229e55d570c8c8fc8243f2a0a4daaf88954077c9ede999e970f71902cb39c0a5258080891451045f80a1128a011884121084217249b6a66891630402c0c1f8846c188208e158a84a6a68a0238c0048c812004288ea8d557024f1cd4d90020102220530b514c1340162f282180850464a88442211156ec1e40e602975122a9020201008c75508c1001a01927d0caa94008184 = true := by
  have hx0 : (0x30decdcefc76e7f7f01a425820329222ff636ab6fbc3771aec031292a6126d80466a21907ef62d4ca970a049423392b9f63c5c4933fea49f76c51e68134866a00cb57601a6f270d487cd959c3db0832ef82d714e093f548acc04b50b3e5227985adcd13b22e123c461b0247f1d61229e55d570c8c8fc8243f2a0a4daaf88954077c9ede999e970f71902cb39c0a5258080891451045f80a1128a011884121084217249b6a66891630402c0c1f8846c188208e158a84a6a68a0238c0048c812004288ea8d557024f1cd4d90020102220530b514c1340162f282180850464a88442211156ec1e40e602975122a9020201008c75508c1001a01927d0caa94008184 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x70088090b763ce3dabf7bce027db2a7d2862427d1e94ee182f94ab6acfb31890051a59cf59e591298cd54574de691ae53dd22a04e82d34f83bbc84bab0fdc358059a914376e2a8694288a2920ff802f4c1228019f169b0881584a3f089ebf56c2c46e3bff4e96e2474d7123fedf01c4928721788b6b86b0e4d4f74f380de96e46f812b73be7c047fe72f208bebd25e69aa1f77d5315736035d22e7339c1331846be40910547906117ea5d480bf32c59e3ecbc5e384d3a7021580b981646c704c77afd0b5926157885e37d911a34e28fa35b4f8b571c95cf0bbbfea70d1cd502807a5be25c086120117d0b5568c01e11a0f43ad52c01a164040f038429201409c := by decide
  have hx1 : (0x30decdcefc76e7f7f01a425820329222ff636ab6fbc3771aec031292a6126d80466a21907ef62d4ca970a049423392b9f63c5c4933fea49f76c51e68134866a00cb57601a6f270d487cd959c3db0832ef82d714e093f548acc04b50b3e5227985adcd13b22e123c461b0247f1d61229e55d570c8c8fc8243f2a0a4daaf88954077c9ede999e970f71902cb39c0a5258080891451045f80a1128a011884121084217249b6a66891630402c0c1f8846c188208e158a84a6a68a0238c0048c812004288ea8d557024f1cd4d90020102220530b514c1340162f282180850464a88442211156ec1e40e602975122a9020201008c75508c1001a01927d0caa94008184 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x5cac3423cc83e993e970cb928b1958ad109af01356e681e8655aa85214e3c4c0646dca4c24f597faebddc6d11d6ebec4a799a4847074aa80a3986871f28bb9281f32b37cf3ffedaeb21f05e7d22013a3a4d93d19f6fa63e506d31b4ade8d029c73bbd5453d9e9be7b8588e9e48147b9ee800fcaf62e4d18b0c59cd7bdefc6b3c037dabf3f10e8721ceef2f2b85fd19cb2a106f4862a9184d69c4ba40c82514c068f6cc8ecb1502278730db114b28c5ae995421c386b95ea98f0205e93035160450a2c0aa160cb1d801b28806974bf046614ae7d214a438a1b9efeed8908149dc28b0c343e1061a20c6d5423b860060142a5b1585c10a0a016257bfea8400c100 := by decide
  have hx2 : (0x70088090b763ce3dabf7bce027db2a7d2862427d1e94ee182f94ab6acfb31890051a59cf59e591298cd54574de691ae53dd22a04e82d34f83bbc84bab0fdc358059a914376e2a8694288a2920ff802f4c1228019f169b0881584a3f089ebf56c2c46e3bff4e96e2474d7123fedf01c4928721788b6b86b0e4d4f74f380de96e46f812b73be7c047fe72f208bebd25e69aa1f77d5315736035d22e7339c1331846be40910547906117ea5d480bf32c59e3ecbc5e384d3a7021580b981646c704c77afd0b5926157885e37d911a34e28fa35b4f8b571c95cf0bbbfea70d1cd502807a5be25c086120117d0b5568c01e11a0f43ad52c01a164040f038429201409c ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x1c7a797d8796c059b29d352a8cf0e0f2c79bd8d8b3b118eaa6cd11aa7d42b1d0271db21303e62b9fce7823ec813436986c77d2c9aba73ae7eee1f2a3513e1cd0161d543e23ef3513775a32e9e06892799dd6cc4e0eac87e7df530db16934d0680521e7c1eb96d607ad3fb8deb885454995a79bef1ca038c6b3b61d52f1aa68981b356d69d69bf3a930c2c499ae8a622200860ccc57a1aeef266c5c6bd02435c022608c2839049555fd97cf500c9e6c2825970578aa2093c33aa130681c9174486585fa92d11dc2a192c8c1153507fab9644b0ba6516c06a380480cf8070691b00d046808e0640641f870e5479a21a11e2ddfeddfc0100640b0da8b0282010018 := by decide
  have h01 : checkChunk [66, 402, 529, 799, 1052, 1072, 1599, 1924, 2065, 2330, 2668, 2986, 3180, 3460, 3591, 3650, 4089] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x30decdcefc76e7f7f01a425820329222ff636ab6fbc3771aec031292a6126d80466a21907ef62d4ca970a049423392b9f63c5c4933fea49f76c51e68134866a00cb57601a6f270d487cd959c3db0832ef82d714e093f548acc04b50b3e5227985adcd13b22e123c461b0247f1d61229e55d570c8c8fc8243f2a0a4daaf88954077c9ede999e970f71902cb39c0a5258080891451045f80a1128a011884121084217249b6a66891630402c0c1f8846c188208e158a84a6a68a0238c0048c812004288ea8d557024f1cd4d90020102220530b514c1340162f282180850464a88442211156ec1e40e602975122a9020201008c75508c1001a01927d0caa94008184 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_2_0, by rw [hx1]; exact chunk_2_1⟩
  have h23 : checkChunk [66, 402, 529, 799, 1052, 1072, 1599, 1924, 2065, 2330, 2668, 2986, 3180, 3460, 3591, 3650, 4089] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x70088090b763ce3dabf7bce027db2a7d2862427d1e94ee182f94ab6acfb31890051a59cf59e591298cd54574de691ae53dd22a04e82d34f83bbc84bab0fdc358059a914376e2a8694288a2920ff802f4c1228019f169b0881584a3f089ebf56c2c46e3bff4e96e2474d7123fedf01c4928721788b6b86b0e4d4f74f380de96e46f812b73be7c047fe72f208bebd25e69aa1f77d5315736035d22e7339c1331846be40910547906117ea5d480bf32c59e3ecbc5e384d3a7021580b981646c704c77afd0b5926157885e37d911a34e28fa35b4f8b571c95cf0bbbfea70d1cd502807a5be25c086120117d0b5568c01e11a0f43ad52c01a164040f038429201409c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_2_2, by rw [hx2]; exact chunk_2_3⟩
  change checkChunk [66, 402, 529, 799, 1052, 1072, 1599, 1924, 2065, 2330, 2668, 2986, 3180, 3460, 3591, 3650, 4089] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x30decdcefc76e7f7f01a425820329222ff636ab6fbc3771aec031292a6126d80466a21907ef62d4ca970a049423392b9f63c5c4933fea49f76c51e68134866a00cb57601a6f270d487cd959c3db0832ef82d714e093f548acc04b50b3e5227985adcd13b22e123c461b0247f1d61229e55d570c8c8fc8243f2a0a4daaf88954077c9ede999e970f71902cb39c0a5258080891451045f80a1128a011884121084217249b6a66891630402c0c1f8846c188208e158a84a6a68a0238c0048c812004288ea8d557024f1cd4d90020102220530b514c1340162f282180850464a88442211156ec1e40e602975122a9020201008c75508c1001a01927d0caa94008184 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_2_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (66, 0xf3cdcf4820, [0, 1, 5, 37, 66, 82, 36], [0, 1, 5, 37, 66, 82, 36], [0, 1, 5, 37, 66, 82, 36]),
  (402, 0x9f0b874c98, [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71]),
  (529, 0x5443815084, [0, 4, 6, 51, 68, 58, 7, 41, 9, 67, 63, 59], [0, 4, 6, 51, 68, 58, 7, 41, 13, 37, 31, 59, 73], [0, 4, 6, 83, 7, 9, 59, 63, 73]),
  (799, 0x5f04ce5f8c, [0, 1, 4, 5, 17, 51, 50, 23, 24, 22, 29, 82], [0, 1, 4, 5, 17, 51, 50, 72, 24, 82, 29, 22], [0, 1, 4, 5, 17, 51, 50, 22, 82, 29, 21]),
  (1052, 0x80a8a64782, [0, 1, 3, 18, 4, 6, 23, 57, 74, 40], [0, 1, 3, 18, 4, 6, 23, 57, 74, 40], [0, 1, 3, 26, 70, 30, 6, 23, 57, 74]),
  (1072, 0xc3c8c844c2, [0, 2, 5, 61, 41, 7, 75, 6, 51, 17, 68, 34], [0, 2, 5, 61, 41, 71, 58, 75, 6, 34, 17, 68, 51], [0, 2, 5, 61, 41, 71, 6, 40, 43, 34, 51, 17]),
  (1599, 0x57b2eb5fc6, [0, 1, 6, 63, 7, 31, 17, 12, 29, 80, 46], [0, 1, 6, 63, 7, 25, 47, 46, 58, 80, 29, 12], [0, 1, 6, 63, 7, 56, 29, 12, 46, 80]),
  (1924, 0x18e4ab421e, [0, 1, 3, 18, 4, 5, 9, 73, 59, 63], [0, 1, 3, 26, 46, 5, 23, 9, 73, 59, 63], [0, 1, 3, 18, 4, 5, 68, 6, 23, 9, 73, 59, 15]),
  (2065, 0x486a605081, [0, 4, 5, 68, 6, 9, 59, 63, 73], [0, 4, 5, 78, 14, 9, 20, 63, 73, 59], [0, 4, 5, 68, 6, 9, 59, 63, 73]),
  (2330, 0x8031e24d89, [0, 1, 2, 50, 22, 81, 3, 24, 58, 25, 34, 75], [0, 1, 2, 50, 22, 81, 3, 24, 58, 25, 75, 41], [0, 1, 2, 50, 22, 81, 3, 6, 58, 75, 41, 24]),
  (2668, 0xb2a2234365, [0, 6, 9, 59, 63, 73], [0, 6, 9, 59, 63, 73], [0, 6, 9, 59, 63, 73]),
  (2986, 0x8413c14d5d, [0, 5, 6, 14, 78, 7, 36, 67, 48, 75, 32, 24, 16], [0, 5, 6, 14, 78, 7, 36, 67, 75, 41, 16, 11, 17], [0, 5, 6, 14, 78, 7, 36, 67, 75, 41, 24, 58]),
  (3180, 0x6f3aa54763, [0, 2, 5, 42, 6, 9, 73, 15, 35, 44, 23, 13], [0, 2, 5, 42, 6, 9, 73, 15, 35, 44, 23, 13], [0, 2, 5, 42, 6, 9, 73, 15, 35, 44, 23, 13]),
  (3460, 0x4cd4a421b, [0, 1, 4, 33, 41, 6, 7, 36, 66, 63, 48, 59, 9], [0, 1, 4, 33, 41, 6, 7, 36, 66, 63, 48, 59, 9], [0, 1, 4, 33, 41, 6, 7, 36, 66, 56, 59, 9, 79]),
  (3591, 0xcf854c5e07, [0, 1, 2, 47, 74, 22, 5, 35, 18, 78, 27, 45], [0, 1, 2, 47, 74, 5, 35, 18, 45, 78, 21, 63], [0, 1, 2, 47, 74, 22, 5, 24, 71, 63, 57, 45]),
  (3650, 0xb153494c27, [0, 1, 4, 18, 30, 33, 61, 69, 6, 25, 56, 48, 71], [0, 1, 4, 18, 30, 6, 48, 63, 71], [0, 1, 4, 18, 30, 52, 61, 33, 6, 25, 48, 71, 17]),
  (4089, 0xfe050951ff, [0, 1, 6, 9, 63, 73, 59], [0, 1, 6, 9, 63, 73, 59], [0, 1, 6, 9, 63, 73, 59]),
]
private theorem chunk_2_hits_killed :
    ([66, 402, 529, 799, 1052, 1072, 1599, 1924, 2065, 2330, 2668, 2986, 3180, 3460, 3591, 3650, 4089]).all (fun idx12 =>
      chunk_2_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x5021644000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((2 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x5021644000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 2 = 2 from rfl, baseQ_eq_2]
  have hseq : evalSliceS ((2 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x30decdcefc76e7f7f01a425820329222ff636ab6fbc3771aec031292a6126d80466a21907ef62d4ca970a049423392b9f63c5c4933fea49f76c51e68134866a00cb57601a6f270d487cd959c3db0832ef82d714e093f548acc04b50b3e5227985adcd13b22e123c461b0247f1d61229e55d570c8c8fc8243f2a0a4daaf88954077c9ede999e970f71902cb39c0a5258080891451045f80a1128a011884121084217249b6a66891630402c0c1f8846c188208e158a84a6a68a0238c0048c812004288ea8d557024f1cd4d90020102220530b514c1340162f282180850464a88442211156ec1e40e602975122a9020201008c75508c1001a01927d0caa94008184 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 2 = 2 from rfl, baseS_eq_2]
  have hcc := checkChunk_spec [66, 402, 529, 799, 1052, 1072, 1599, 1924, 2065, 2330, 2668, 2986, 3180, 3460, 3591, 3650, 4089] S_INNER 0 0x30decdcefc76e7f7f01a425820329222ff636ab6fbc3771aec031292a6126d80466a21907ef62d4ca970a049423392b9f63c5c4933fea49f76c51e68134866a00cb57601a6f270d487cd959c3db0832ef82d714e093f548acc04b50b3e5227985adcd13b22e123c461b0247f1d61229e55d570c8c8fc8243f2a0a4daaf88954077c9ede999e970f71902cb39c0a5258080891451045f80a1128a011884121084217249b6a66891630402c0c1f8846c188208e158a84a6a68a0238c0048c812004288ea8d557024f1cd4d90020102220530b514c1340162f282180850464a88442211156ec1e40e602975122a9020201008c75508c1001a01927d0caa94008184 chunk_2 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((2 <<< 12) ||| idx12)) (evalSliceS ((2 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([66, 402, 529, 799, 1052, 1072, 1599, 1924, 2065, 2330, 2668, 2986, 3180, 3460, 3591, 3650, 4089] : List Nat) := by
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

private theorem baseQ_eq_3 : evalListXor B_OUTER.reverse 3 0 = 0x3a280d6000 := by decide
private theorem baseS_eq_3 : evalListXor S_OUTER.reverse 3 0 = 0x16fca1a58791b9ab98e898cb943bf576bbdae58a33a510a2fc1c27da7e42bdd4291e468be0fca92f9a6a2f7a73d42cac7ddaa691f3763e6f4ee347d9847b84a0641aecfc52e2bd920d623392c04553d9f1a54f666c758f77b06f2c8352c9729c081f01b29093ba54db42c3ee42daf36b81ff32e9f68a2a5ddf8504b82db997704027271cac88175136b0819d84a8e9dc138e32ff65e884e67b00a1239171d1900bf07b00600b123325d2d3f5bd32a39221f97419121f9593b1a0460be40473d4373fd3b3c10035f192fae22a74344b5315b14d382b2bbe8721d40a3295f4384c7df4070700061a612820182a906101865785d04a20820a608aa0396b9441c110 := by decide
private theorem chunk_3_0 : checkChunk [7, 338, 513, 1356, 1954, 2623, 3279, 3498, 3748, 3847, 3956, 4022, 4055] S_INNER_10 0 0x16fca1a58791b9ab98e898cb943bf576bbdae58a33a510a2fc1c27da7e42bdd4291e468be0fca92f9a6a2f7a73d42cac7ddaa691f3763e6f4ee347d9847b84a0641aecfc52e2bd920d623392c04553d9f1a54f666c758f77b06f2c8352c9729c081f01b29093ba54db42c3ee42daf36b81ff32e9f68a2a5ddf8504b82db997704027271cac88175136b0819d84a8e9dc138e32ff65e884e67b00a1239171d1900bf07b00600b123325d2d3f5bd32a39221f97419121f9593b1a0460be40473d4373fd3b3c10035f192fae22a74344b5315b14d382b2bbe8721d40a3295f4384c7df4070700061a612820182a906101865785d04a20820a608aa0396b9441c110 = true := by decide
private theorem chunk_3_1 : checkChunk [7, 338, 513, 1356, 1954, 2623, 3279, 3498, 3748, 3847, 3956, 4022, 4055] S_INNER_10 1 0x7a8e5848b764b7cf818211013f103ff954237f2f9e80e65075459d1accb314940b19ad57baff1399d8c749e22c8900d12c7f5e5cb0fc30709bbe31c065b85b28779d298107ef20e838b0a3e92fd5c354ad51033193b0b8187ab882c2b2165798217805cc8fec027702aa690f17afaa6b3c2abe8e5c927995217c6d195ccd690c34936106c46fe087e15d658fc1f0d597b91749e6031e1c0a004e1a7bdd46d5d44274fe380d768177a6e0c8250e9e0a243aa5b4823ceca1529e81cfe29cf977d02515f994827ca0d85e05fa2ee27d9910444ebe2b0b8ee4d41a23ecba433ff9d47755d12a20e40e21c780483b86414182751990c720881a607a8a8a2b84418194 = true := by decide
private theorem chunk_3_2 : checkChunk [7, 338, 513, 1356, 1954, 2623, 3279, 3498, 3748, 3847, 3956, 4022, 4055] S_INNER_10 2 0x562aecfbcc849061c305667393d24d296cdbcd41d6f289a03f8b9e2217e3c8c46a6e3ed4c7ef154abfcfca47ef8ea4f0b634d0dc28a5ae08039add0b27ce21586d350bbe82f2652fc827049cf20dd203c8aabe3194236b7569ef3a78e570a0687e853336469bf7b4ce25f5aeb24bcdbcfc5855a988cec310606ad49102ef94d4586fe1868b1d63d9c89d6a2fafdf92353918517b50e0324434a847088970f09041663ba6921a85415f75c7b4fa840a149d3a50a23e8658f90403738ac8a011980218e98b061146880180ab39d67841ac10b0a14c6ee380851873e8120273e0205840ac4c016406001685bf568c40c08c5001281021980621582d0d8392400008 = true := by decide
private theorem chunk_3_3 : checkChunk [7, 338, 513, 1356, 1954, 2623, 3279, 3498, 3748, 3847, 3956, 4022, 4055] S_INNER_10 3 0x3a581516fc719e05da6fefb938f987a6832257e47bd77f52b6d224e2a51261844869d5089decaffcfd62acdfb0d3888de79128116b2fa017d6c7ab12c60dfed07eb2cec3d7fff855fdf594e71d9d428e945ef2666be65c1aa338943905af856c57e2374859e44f9717cd5f4fe73e94bc418dd9ce22d690d89e93bd30739b6aa82cdba79ce3fa940f1f708e3dea87ae7e93812a623616aaa84fe6fc50c547f4d408e2be9eff671605dc47dc644928a3a28666903910756c382b22fa63b05d159c1032c3ac456dd3a1cd7fb33d403193ef414f525f4e46dad623840e9ad4b821b852e17a6121861240f925ef479a608088729d689d21921621a807bec38240408c = true := by decide
theorem chunk_3 : checkChunk [7, 338, 513, 1356, 1954, 2623, 3279, 3498, 3748, 3847, 3956, 4022, 4055] S_INNER 0 0x16fca1a58791b9ab98e898cb943bf576bbdae58a33a510a2fc1c27da7e42bdd4291e468be0fca92f9a6a2f7a73d42cac7ddaa691f3763e6f4ee347d9847b84a0641aecfc52e2bd920d623392c04553d9f1a54f666c758f77b06f2c8352c9729c081f01b29093ba54db42c3ee42daf36b81ff32e9f68a2a5ddf8504b82db997704027271cac88175136b0819d84a8e9dc138e32ff65e884e67b00a1239171d1900bf07b00600b123325d2d3f5bd32a39221f97419121f9593b1a0460be40473d4373fd3b3c10035f192fae22a74344b5315b14d382b2bbe8721d40a3295f4384c7df4070700061a612820182a906101865785d04a20820a608aa0396b9441c110 = true := by
  have hx0 : (0x16fca1a58791b9ab98e898cb943bf576bbdae58a33a510a2fc1c27da7e42bdd4291e468be0fca92f9a6a2f7a73d42cac7ddaa691f3763e6f4ee347d9847b84a0641aecfc52e2bd920d623392c04553d9f1a54f666c758f77b06f2c8352c9729c081f01b29093ba54db42c3ee42daf36b81ff32e9f68a2a5ddf8504b82db997704027271cac88175136b0819d84a8e9dc138e32ff65e884e67b00a1239171d1900bf07b00600b123325d2d3f5bd32a39221f97419121f9593b1a0460be40473d4373fd3b3c10035f192fae22a74344b5315b14d382b2bbe8721d40a3295f4384c7df4070700061a612820182a906101865785d04a20820a608aa0396b9441c110 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x562aecfbcc849061c305667393d24d296cdbcd41d6f289a03f8b9e2217e3c8c46a6e3ed4c7ef154abfcfca47ef8ea4f0b634d0dc28a5ae08039add0b27ce21586d350bbe82f2652fc827049cf20dd203c8aabe3194236b7569ef3a78e570a0687e853336469bf7b4ce25f5aeb24bcdbcfc5855a988cec310606ad49102ef94d4586fe1868b1d63d9c89d6a2fafdf92353918517b50e0324434a847088970f09041663ba6921a85415f75c7b4fa840a149d3a50a23e8658f90403738ac8a011980218e98b061146880180ab39d67841ac10b0a14c6ee380851873e8120273e0205840ac4c016406001685bf568c40c08c5001281021980621582d0d8392400008 := by decide
  have hx1 : (0x16fca1a58791b9ab98e898cb943bf576bbdae58a33a510a2fc1c27da7e42bdd4291e468be0fca92f9a6a2f7a73d42cac7ddaa691f3763e6f4ee347d9847b84a0641aecfc52e2bd920d623392c04553d9f1a54f666c758f77b06f2c8352c9729c081f01b29093ba54db42c3ee42daf36b81ff32e9f68a2a5ddf8504b82db997704027271cac88175136b0819d84a8e9dc138e32ff65e884e67b00a1239171d1900bf07b00600b123325d2d3f5bd32a39221f97419121f9593b1a0460be40473d4373fd3b3c10035f192fae22a74344b5315b14d382b2bbe8721d40a3295f4384c7df4070700061a612820182a906101865785d04a20820a608aa0396b9441c110 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x7a8e5848b764b7cf818211013f103ff954237f2f9e80e65075459d1accb314940b19ad57baff1399d8c749e22c8900d12c7f5e5cb0fc30709bbe31c065b85b28779d298107ef20e838b0a3e92fd5c354ad51033193b0b8187ab882c2b2165798217805cc8fec027702aa690f17afaa6b3c2abe8e5c927995217c6d195ccd690c34936106c46fe087e15d658fc1f0d597b91749e6031e1c0a004e1a7bdd46d5d44274fe380d768177a6e0c8250e9e0a243aa5b4823ceca1529e81cfe29cf977d02515f994827ca0d85e05fa2ee27d9910444ebe2b0b8ee4d41a23ecba433ff9d47755d12a20e40e21c780483b86414182751990c720881a607a8a8a2b84418194 := by decide
  have hx2 : (0x562aecfbcc849061c305667393d24d296cdbcd41d6f289a03f8b9e2217e3c8c46a6e3ed4c7ef154abfcfca47ef8ea4f0b634d0dc28a5ae08039add0b27ce21586d350bbe82f2652fc827049cf20dd203c8aabe3194236b7569ef3a78e570a0687e853336469bf7b4ce25f5aeb24bcdbcfc5855a988cec310606ad49102ef94d4586fe1868b1d63d9c89d6a2fafdf92353918517b50e0324434a847088970f09041663ba6921a85415f75c7b4fa840a149d3a50a23e8658f90403738ac8a011980218e98b061146880180ab39d67841ac10b0a14c6ee380851873e8120273e0205840ac4c016406001685bf568c40c08c5001281021980621582d0d8392400008 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x3a581516fc719e05da6fefb938f987a6832257e47bd77f52b6d224e2a51261844869d5089decaffcfd62acdfb0d3888de79128116b2fa017d6c7ab12c60dfed07eb2cec3d7fff855fdf594e71d9d428e945ef2666be65c1aa338943905af856c57e2374859e44f9717cd5f4fe73e94bc418dd9ce22d690d89e93bd30739b6aa82cdba79ce3fa940f1f708e3dea87ae7e93812a623616aaa84fe6fc50c547f4d408e2be9eff671605dc47dc644928a3a28666903910756c382b22fa63b05d159c1032c3ac456dd3a1cd7fb33d403193ef414f525f4e46dad623840e9ad4b821b852e17a6121861240f925ef479a608088729d689d21921621a807bec38240408c := by decide
  have h01 : checkChunk [7, 338, 513, 1356, 1954, 2623, 3279, 3498, 3748, 3847, 3956, 4022, 4055] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x16fca1a58791b9ab98e898cb943bf576bbdae58a33a510a2fc1c27da7e42bdd4291e468be0fca92f9a6a2f7a73d42cac7ddaa691f3763e6f4ee347d9847b84a0641aecfc52e2bd920d623392c04553d9f1a54f666c758f77b06f2c8352c9729c081f01b29093ba54db42c3ee42daf36b81ff32e9f68a2a5ddf8504b82db997704027271cac88175136b0819d84a8e9dc138e32ff65e884e67b00a1239171d1900bf07b00600b123325d2d3f5bd32a39221f97419121f9593b1a0460be40473d4373fd3b3c10035f192fae22a74344b5315b14d382b2bbe8721d40a3295f4384c7df4070700061a612820182a906101865785d04a20820a608aa0396b9441c110 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_3_0, by rw [hx1]; exact chunk_3_1⟩
  have h23 : checkChunk [7, 338, 513, 1356, 1954, 2623, 3279, 3498, 3748, 3847, 3956, 4022, 4055] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x562aecfbcc849061c305667393d24d296cdbcd41d6f289a03f8b9e2217e3c8c46a6e3ed4c7ef154abfcfca47ef8ea4f0b634d0dc28a5ae08039add0b27ce21586d350bbe82f2652fc827049cf20dd203c8aabe3194236b7569ef3a78e570a0687e853336469bf7b4ce25f5aeb24bcdbcfc5855a988cec310606ad49102ef94d4586fe1868b1d63d9c89d6a2fafdf92353918517b50e0324434a847088970f09041663ba6921a85415f75c7b4fa840a149d3a50a23e8658f90403738ac8a011980218e98b061146880180ab39d67841ac10b0a14c6ee380851873e8120273e0205840ac4c016406001685bf568c40c08c5001281021980621582d0d8392400008 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_3_2, by rw [hx2]; exact chunk_3_3⟩
  change checkChunk [7, 338, 513, 1356, 1954, 2623, 3279, 3498, 3748, 3847, 3956, 4022, 4055] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x16fca1a58791b9ab98e898cb943bf576bbdae58a33a510a2fc1c27da7e42bdd4291e468be0fca92f9a6a2f7a73d42cac7ddaa691f3763e6f4ee347d9847b84a0641aecfc52e2bd920d623392c04553d9f1a54f666c758f77b06f2c8352c9729c081f01b29093ba54db42c3ee42daf36b81ff32e9f68a2a5ddf8504b82db997704027271cac88175136b0819d84a8e9dc138e32ff65e884e67b00a1239171d1900bf07b00600b123325d2d3f5bd32a39221f97419121f9593b1a0460be40473d4373fd3b3c10035f192fae22a74344b5315b14d382b2bbe8721d40a3295f4384c7df4070700061a612820182a906101865785d04a20820a608aa0396b9441c110 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_3_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (7, 0xe712a37a00, [0, 5, 6, 14, 78, 8, 60, 20, 38, 9, 23, 13, 33], [0, 5, 6, 14, 78, 8, 60, 20, 38, 9, 23, 13, 33], [0, 5, 6, 14, 78, 8, 60, 20, 38, 9, 23, 13, 33]),
  (338, 0x29b2f6ca8, [0, 1, 3, 18, 5, 6, 22, 24, 74, 78, 15], [0, 1, 3, 35, 69, 5, 22, 24, 74, 78, 15], [0, 1, 3, 18, 5, 6, 15, 74, 24, 78]),
  (513, 0xaf07267004, [0, 3, 6, 23, 57, 74, 40], [0, 3, 6, 23, 57, 74, 40], [0, 3, 6, 23, 57, 74, 40]),
  (1356, 0xcc348e632a, [0, 1, 5, 23, 38, 66, 46], [0, 1, 5, 23, 38, 66, 46], [0, 1, 5, 23, 38, 66, 46]),
  (1954, 0xe5c4a3685e, [0, 2, 3, 84, 13, 5, 41, 42, 71], [0, 2, 3, 25, 5, 41, 42, 71], [0, 2, 3, 25, 5, 41, 42, 71]),
  (2623, 0xfc0ae57bc5, [0, 5, 6, 14, 78, 8, 60, 31, 62, 22, 25, 61], [0, 5, 6, 14, 78, 8, 60, 31, 62, 22, 25, 61], [0, 5, 6, 14, 78, 8, 60, 31, 62, 22, 25, 61]),
  (3279, 0x1b55697f33, [0, 1, 5, 25, 58, 6, 22, 61, 62], [0, 1, 5, 25, 58, 6, 22, 61, 62], [0, 1, 5, 25, 58, 6, 22, 61, 62]),
  (3498, 0x33822e695b, [0, 1, 4, 6, 10, 82, 59, 58, 21, 65, 13, 83], [0, 1, 4, 6, 10, 82, 59, 13, 83, 21, 65], [0, 1, 4, 6, 10, 82, 59, 65, 21, 13, 83]),
  (3748, 0xbbea806657, [0, 5, 6, 14, 78, 7, 10, 27, 23, 73, 11, 81, 16, 35], [0, 5, 6, 14, 78, 7, 49, 40, 23, 16, 81, 17, 11], [0, 5, 6, 14, 78, 7, 40, 49, 23, 32, 11, 73, 81, 16]),
  (3847, 0xaf9e627a0f, [0, 2, 3, 25, 84, 7, 4, 57, 15, 58, 79, 44, 24], [0, 2, 3, 25, 84, 7, 4, 57, 58, 70, 44, 79], [0, 2, 3, 25, 84, 7, 4, 57, 58, 70, 44, 79]),
  (3956, 0xd72cc862ef, [0, 3, 4, 8, 30, 40, 5, 24, 16, 32, 72, 71], [0, 3, 4, 8, 30, 40, 5, 38, 71, 72, 16, 32], [0, 3, 4, 8, 30, 40, 5, 38, 71, 72, 16, 32]),
  (4022, 0x3e936a6adf, [0, 6, 7, 36, 19, 70, 9, 18, 20, 83, 48, 50], [0, 6, 7, 36, 19, 70, 9, 20, 43, 26, 50, 25], [0, 6, 7, 36, 9, 20, 18, 26, 43, 83, 50, 68]),
  (4055, 0xc94a6d7abf, [0, 1, 6, 21, 63, 48, 7, 36, 19, 70, 44, 58], [0, 1, 6, 21, 63, 48, 7, 15, 58, 41, 66, 44], [0, 1, 6, 45, 7, 36, 51, 65, 70, 58, 44, 48]),
]
private theorem chunk_3_hits_killed :
    ([7, 338, 513, 1356, 1954, 2623, 3279, 3498, 3748, 3847, 3956, 4022, 4055]).all (fun idx12 =>
      chunk_3_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x3a280d6000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((3 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x3a280d6000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 3 = 3 from rfl, baseQ_eq_3]
  have hseq : evalSliceS ((3 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x16fca1a58791b9ab98e898cb943bf576bbdae58a33a510a2fc1c27da7e42bdd4291e468be0fca92f9a6a2f7a73d42cac7ddaa691f3763e6f4ee347d9847b84a0641aecfc52e2bd920d623392c04553d9f1a54f666c758f77b06f2c8352c9729c081f01b29093ba54db42c3ee42daf36b81ff32e9f68a2a5ddf8504b82db997704027271cac88175136b0819d84a8e9dc138e32ff65e884e67b00a1239171d1900bf07b00600b123325d2d3f5bd32a39221f97419121f9593b1a0460be40473d4373fd3b3c10035f192fae22a74344b5315b14d382b2bbe8721d40a3295f4384c7df4070700061a612820182a906101865785d04a20820a608aa0396b9441c110 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 3 = 3 from rfl, baseS_eq_3]
  have hcc := checkChunk_spec [7, 338, 513, 1356, 1954, 2623, 3279, 3498, 3748, 3847, 3956, 4022, 4055] S_INNER 0 0x16fca1a58791b9ab98e898cb943bf576bbdae58a33a510a2fc1c27da7e42bdd4291e468be0fca92f9a6a2f7a73d42cac7ddaa691f3763e6f4ee347d9847b84a0641aecfc52e2bd920d623392c04553d9f1a54f666c758f77b06f2c8352c9729c081f01b29093ba54db42c3ee42daf36b81ff32e9f68a2a5ddf8504b82db997704027271cac88175136b0819d84a8e9dc138e32ff65e884e67b00a1239171d1900bf07b00600b123325d2d3f5bd32a39221f97419121f9593b1a0460be40473d4373fd3b3c10035f192fae22a74344b5315b14d382b2bbe8721d40a3295f4384c7df4070700061a612820182a906101865785d04a20820a608aa0396b9441c110 chunk_3 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((3 <<< 12) ||| idx12)) (evalSliceS ((3 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([7, 338, 513, 1356, 1954, 2623, 3279, 3498, 3748, 3847, 3956, 4022, 4055] : List Nat) := by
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

private theorem baseQ_eq_4 : evalListXor B_OUTER.reverse 4 0 = 0xe06898000 := by decide
private theorem baseS_eq_4 : evalListXor S_OUTER.reverse 4 0 = 0x169ae4cdfce7cc55a41f88e8ba689a8e6c5c9af92da8f67aba399ba08bc1895061274bd60a6313a75a1d468cdbe946c55570fc8541af8a9575755609f75bef600c152dade6e09c6ebf50808109bd928cde2b4a1f7825332fefef9509cdff0d04056ebd89366fda87808707be3c2791b4399f080faef25100aef962a1112ceeb401bdab71347c1d377e874039eca70e66ad997d5163f1986c778ebb284d2704cc63fe88f8c6fb1a1546158650b9a600aa1e7cc4e32ea3324808a9ebf138ed704c5787faa40265d60c5fb7b37c67c988db51b7f036238fd8583fbfe4a8930bdd180296d21a808610001500e8500820a10022c3c0d0808a144170aaba400e000014 := by decide
private theorem chunk_4_0 : checkChunk [21, 232, 462, 629, 752, 1024, 1157, 1222, 1334, 1509, 1944, 2197, 2328, 2832, 3259, 3347, 3429, 3640, 3806, 4072] S_INNER_10 0 0x169ae4cdfce7cc55a41f88e8ba689a8e6c5c9af92da8f67aba399ba08bc1895061274bd60a6313a75a1d468cdbe946c55570fc8541af8a9575755609f75bef600c152dade6e09c6ebf50808109bd928cde2b4a1f7825332fefef9509cdff0d04056ebd89366fda87808707be3c2791b4399f080faef25100aef962a1112ceeb401bdab71347c1d377e874039eca70e66ad997d5163f1986c778ebb284d2704cc63fe88f8c6fb1a1546158650b9a600aa1e7cc4e32ea3324808a9ebf138ed704c5787faa40265d60c5fb7b37c67c988db51b7f036238fd8583fbfe4a8930bdd180296d21a808610001500e8500820a10022c3c0d0808a144170aaba400e000014 = true := by decide
private theorem chunk_4_1 : checkChunk [21, 232, 462, 629, 752, 1024, 1157, 1222, 1334, 1509, 1944, 2197, 2328, 2832, 3259, 3347, 3429, 3640, 3806, 4072] S_INNER_10 1 0x7ae81d20cc12c231bd7501221143500183a5005c808d008833602160393020104320a00a5060a91118b0201484b46ab804d504480225848aa0282010169830e81f92e8d0b3ed01148a8210fae62d020182df064887e0044025383b482d2028002c09b9f7291062a4596fad5f6952c8b4844a846804ea02c850000b00605810c87509ed6b5c9beae1a96aa42ba9ff322d07000648050700800cc00070011000882a7a0dc0ab868951c5279d800a0aa91c0520047800500689278862184010744845add083411943259348ab78f1805a9800480325032a820b0448022045c01c8008370437a0640440faa0b8411e00e104005f805d80800441808009001e004090 = true := by decide
private theorem chunk_4_2 : checkChunk [21, 232, 462, 629, 752, 1024, 1157, 1222, 1334, 1509, 1944, 2197, 2328, 2832, 3259, 3347, 3429, 3640, 3806, 4072] S_INNER_10 2 0x564ca993b7f2e59ffff27650bd8122d1bb5db232c8ff6f7879ae2258e260fc40225733892d70afc27fb8a3b147b3ce999e9e8ac89a7c1af2380cccdb54ee4a98053acaef36f044d37a15b78f3bf51356e724bb488073d72d366f83f27a46dff073f48f0de067976795e031feccb6af6344386f4fd0b6b84d1116b2883e7aed1019f56deb13e969bf80aaab8bc7d0758f870f1ed556f92ece38265d03552625cc2968c85e34ea8d673cb29211fe10a92ca2bfe058023aff22bd0ade701449120062a0c09cc574a575cccdfa6fc585822454b61c426647e65a06180688048c05742722795181e40c612ba54f2c1401600a2547388a81901800a2278ea80801c10c = true := by decide
private theorem chunk_4_3 : checkChunk [21, 232, 462, 629, 752, 1024, 1157, 1222, 1334, 1509, 1944, 2197, 2328, 2832, 3259, 3347, 3429, 3640, 3806, 4072] S_INNER_10 3 0x3a3e507e8707ebfbe698ff9a16aae85e54a4289765da998af0f79898509155000050d855777315743d15c52918eee2e4cf3b7205d9f614eded51bac2b52d951016bd0f9263fdd9a94fc727f4d46583dbbbd0f71f7fb6e042fcb82db39a99faf45a938b73ff182f444c089b1f99c3f663f9ede3287aaeeb85efefdb294f0e136c6d412bf17b0e9e6957474f99828849c42d9665cc300fb6224368e65b1911218860ec4d6659971e23bf8089c14dbc009ab9e320c32cc9cbe3922b57996cb41604708aeabb8608305c0032e26b53cc50670549ef5146e2bc093defe000d247c4ec2d83af7ca1061821c4051f3d0221200e07db7807819a0800520d3de818018188 = true := by decide
theorem chunk_4 : checkChunk [21, 232, 462, 629, 752, 1024, 1157, 1222, 1334, 1509, 1944, 2197, 2328, 2832, 3259, 3347, 3429, 3640, 3806, 4072] S_INNER 0 0x169ae4cdfce7cc55a41f88e8ba689a8e6c5c9af92da8f67aba399ba08bc1895061274bd60a6313a75a1d468cdbe946c55570fc8541af8a9575755609f75bef600c152dade6e09c6ebf50808109bd928cde2b4a1f7825332fefef9509cdff0d04056ebd89366fda87808707be3c2791b4399f080faef25100aef962a1112ceeb401bdab71347c1d377e874039eca70e66ad997d5163f1986c778ebb284d2704cc63fe88f8c6fb1a1546158650b9a600aa1e7cc4e32ea3324808a9ebf138ed704c5787faa40265d60c5fb7b37c67c988db51b7f036238fd8583fbfe4a8930bdd180296d21a808610001500e8500820a10022c3c0d0808a144170aaba400e000014 = true := by
  have hx0 : (0x169ae4cdfce7cc55a41f88e8ba689a8e6c5c9af92da8f67aba399ba08bc1895061274bd60a6313a75a1d468cdbe946c55570fc8541af8a9575755609f75bef600c152dade6e09c6ebf50808109bd928cde2b4a1f7825332fefef9509cdff0d04056ebd89366fda87808707be3c2791b4399f080faef25100aef962a1112ceeb401bdab71347c1d377e874039eca70e66ad997d5163f1986c778ebb284d2704cc63fe88f8c6fb1a1546158650b9a600aa1e7cc4e32ea3324808a9ebf138ed704c5787faa40265d60c5fb7b37c67c988db51b7f036238fd8583fbfe4a8930bdd180296d21a808610001500e8500820a10022c3c0d0808a144170aaba400e000014 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x564ca993b7f2e59ffff27650bd8122d1bb5db232c8ff6f7879ae2258e260fc40225733892d70afc27fb8a3b147b3ce999e9e8ac89a7c1af2380cccdb54ee4a98053acaef36f044d37a15b78f3bf51356e724bb488073d72d366f83f27a46dff073f48f0de067976795e031feccb6af6344386f4fd0b6b84d1116b2883e7aed1019f56deb13e969bf80aaab8bc7d0758f870f1ed556f92ece38265d03552625cc2968c85e34ea8d673cb29211fe10a92ca2bfe058023aff22bd0ade701449120062a0c09cc574a575cccdfa6fc585822454b61c426647e65a06180688048c05742722795181e40c612ba54f2c1401600a2547388a81901800a2278ea80801c10c := by decide
  have hx1 : (0x169ae4cdfce7cc55a41f88e8ba689a8e6c5c9af92da8f67aba399ba08bc1895061274bd60a6313a75a1d468cdbe946c55570fc8541af8a9575755609f75bef600c152dade6e09c6ebf50808109bd928cde2b4a1f7825332fefef9509cdff0d04056ebd89366fda87808707be3c2791b4399f080faef25100aef962a1112ceeb401bdab71347c1d377e874039eca70e66ad997d5163f1986c778ebb284d2704cc63fe88f8c6fb1a1546158650b9a600aa1e7cc4e32ea3324808a9ebf138ed704c5787faa40265d60c5fb7b37c67c988db51b7f036238fd8583fbfe4a8930bdd180296d21a808610001500e8500820a10022c3c0d0808a144170aaba400e000014 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x7ae81d20cc12c231bd7501221143500183a5005c808d008833602160393020104320a00a5060a91118b0201484b46ab804d504480225848aa0282010169830e81f92e8d0b3ed01148a8210fae62d020182df064887e0044025383b482d2028002c09b9f7291062a4596fad5f6952c8b4844a846804ea02c850000b00605810c87509ed6b5c9beae1a96aa42ba9ff322d07000648050700800cc00070011000882a7a0dc0ab868951c5279d800a0aa91c0520047800500689278862184010744845add083411943259348ab78f1805a9800480325032a820b0448022045c01c8008370437a0640440faa0b8411e00e104005f805d80800441808009001e004090 := by decide
  have hx2 : (0x564ca993b7f2e59ffff27650bd8122d1bb5db232c8ff6f7879ae2258e260fc40225733892d70afc27fb8a3b147b3ce999e9e8ac89a7c1af2380cccdb54ee4a98053acaef36f044d37a15b78f3bf51356e724bb488073d72d366f83f27a46dff073f48f0de067976795e031feccb6af6344386f4fd0b6b84d1116b2883e7aed1019f56deb13e969bf80aaab8bc7d0758f870f1ed556f92ece38265d03552625cc2968c85e34ea8d673cb29211fe10a92ca2bfe058023aff22bd0ade701449120062a0c09cc574a575cccdfa6fc585822454b61c426647e65a06180688048c05742722795181e40c612ba54f2c1401600a2547388a81901800a2278ea80801c10c ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x3a3e507e8707ebfbe698ff9a16aae85e54a4289765da998af0f79898509155000050d855777315743d15c52918eee2e4cf3b7205d9f614eded51bac2b52d951016bd0f9263fdd9a94fc727f4d46583dbbbd0f71f7fb6e042fcb82db39a99faf45a938b73ff182f444c089b1f99c3f663f9ede3287aaeeb85efefdb294f0e136c6d412bf17b0e9e6957474f99828849c42d9665cc300fb6224368e65b1911218860ec4d6659971e23bf8089c14dbc009ab9e320c32cc9cbe3922b57996cb41604708aeabb8608305c0032e26b53cc50670549ef5146e2bc093defe000d247c4ec2d83af7ca1061821c4051f3d0221200e07db7807819a0800520d3de818018188 := by decide
  have h01 : checkChunk [21, 232, 462, 629, 752, 1024, 1157, 1222, 1334, 1509, 1944, 2197, 2328, 2832, 3259, 3347, 3429, 3640, 3806, 4072] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x169ae4cdfce7cc55a41f88e8ba689a8e6c5c9af92da8f67aba399ba08bc1895061274bd60a6313a75a1d468cdbe946c55570fc8541af8a9575755609f75bef600c152dade6e09c6ebf50808109bd928cde2b4a1f7825332fefef9509cdff0d04056ebd89366fda87808707be3c2791b4399f080faef25100aef962a1112ceeb401bdab71347c1d377e874039eca70e66ad997d5163f1986c778ebb284d2704cc63fe88f8c6fb1a1546158650b9a600aa1e7cc4e32ea3324808a9ebf138ed704c5787faa40265d60c5fb7b37c67c988db51b7f036238fd8583fbfe4a8930bdd180296d21a808610001500e8500820a10022c3c0d0808a144170aaba400e000014 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_4_0, by rw [hx1]; exact chunk_4_1⟩
  have h23 : checkChunk [21, 232, 462, 629, 752, 1024, 1157, 1222, 1334, 1509, 1944, 2197, 2328, 2832, 3259, 3347, 3429, 3640, 3806, 4072] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x564ca993b7f2e59ffff27650bd8122d1bb5db232c8ff6f7879ae2258e260fc40225733892d70afc27fb8a3b147b3ce999e9e8ac89a7c1af2380cccdb54ee4a98053acaef36f044d37a15b78f3bf51356e724bb488073d72d366f83f27a46dff073f48f0de067976795e031feccb6af6344386f4fd0b6b84d1116b2883e7aed1019f56deb13e969bf80aaab8bc7d0758f870f1ed556f92ece38265d03552625cc2968c85e34ea8d673cb29211fe10a92ca2bfe058023aff22bd0ade701449120062a0c09cc574a575cccdfa6fc585822454b61c426647e65a06180688048c05742722795181e40c612ba54f2c1401600a2547388a81901800a2278ea80801c10c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_4_2, by rw [hx2]; exact chunk_4_3⟩
  change checkChunk [21, 232, 462, 629, 752, 1024, 1157, 1222, 1334, 1509, 1944, 2197, 2328, 2832, 3259, 3347, 3429, 3640, 3806, 4072] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x169ae4cdfce7cc55a41f88e8ba689a8e6c5c9af92da8f67aba399ba08bc1895061274bd60a6313a75a1d468cdbe946c55570fc8541af8a9575755609f75bef600c152dade6e09c6ebf50808109bd928cde2b4a1f7825332fefef9509cdff0d04056ebd89366fda87808707be3c2791b4399f080faef25100aef962a1112ceeb401bdab71347c1d377e874039eca70e66ad997d5163f1986c778ebb284d2704cc63fe88f8c6fb1a1546158650b9a600aa1e7cc4e32ea3324808a9ebf138ed704c5787faa40265d60c5fb7b37c67c988db51b7f036238fd8583fbfe4a8930bdd180296d21a808610001500e8500820a10022c3c0d0808a144170aaba400e000014 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_4_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (21, 0x5c578a9280, [0, 4, 6, 34, 51, 68, 17], [0, 4, 6, 34, 51, 68, 17], [0, 4, 6, 34, 51, 68, 17]),
  (232, 0x6fe3218170, [0, 6, 7, 28, 13, 36, 82, 17, 29, 22, 59, 72, 79], [0, 6, 7, 82, 36, 52, 80, 28, 17, 22, 65, 47, 72, 29], [0, 6, 7, 28, 17, 68, 62, 46, 79, 47, 72]),
  (462, 0xf2d8078f38, [0, 3, 5, 9, 63, 6, 48, 14, 68, 64, 78], [0, 3, 5, 9, 63, 6, 48, 14, 68, 64, 78], [0, 3, 5, 9, 63, 6, 48, 14, 68, 64, 78]),
  (629, 0x3ea1a692e4, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (752, 0xb7ee6280f4, [0, 4, 5, 68, 6, 9, 44, 27, 67, 72, 79, 47, 38], [0, 4, 5, 68, 6, 9, 23, 38, 74, 79, 47, 72], [0, 4, 5, 78, 14, 9, 25, 72, 47, 74, 79]),
  (1024, 0x50b1ee8402, [0, 1, 5, 25, 6, 62, 14, 72, 64, 40, 78, 68], [0, 1, 5, 25, 6, 62, 31, 68, 81, 64, 14], [0, 1, 5, 32, 6, 14, 68, 64, 78]),
  (1157, 0xd9fe2a9612, [0, 1, 5, 23, 6, 7, 52, 55, 36], [0, 1, 5, 66, 36, 46, 6, 7, 52, 55], [0, 1, 5, 23, 6, 13, 25, 52, 7, 36, 55]),
  (1222, 0x6c124b8e32, [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80]),
  (1334, 0x5cc7068aca, [0, 5, 6, 14, 78, 7, 36, 37, 66, 82], [0, 5, 6, 14, 78, 7, 36, 37, 66, 82], [0, 5, 6, 14, 78, 7, 36, 37, 66, 82]),
  (1509, 0x3235a0927a, [0, 1, 4, 33, 41, 6, 58, 66, 37, 54, 80, 68], [0, 1, 4, 33, 41, 6, 58, 66, 37, 54, 80, 68], [0, 1, 4, 33, 41, 6, 58, 66, 37, 54, 80, 68]),
  (1944, 0xc8fde3819e, [0, 1, 6, 73, 59, 7, 36, 66, 47, 74, 72, 79], [0, 1, 6, 73, 59, 7, 36, 58, 10, 47, 50, 72, 13], [0, 1, 6, 73, 59, 7, 36, 66, 47, 74, 72, 79]),
  (2197, 0x8902839291, [0, 4, 6, 34, 51, 68, 17], [0, 4, 6, 34, 51, 68, 17], [0, 4, 6, 34, 51, 68, 17]),
  (2328, 0xc0306c8589, [0, 1, 2, 47, 72, 64, 3, 25, 58, 43, 66], [0, 1, 2, 47, 72, 64, 3, 20, 37, 66, 58, 9], [0, 1, 2, 47, 72, 3, 25, 58, 66, 43]),
  (2832, 0x8970e1848d, [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78]),
  (3259, 0x8af3e99dd3, [0, 3, 6, 23, 57, 74, 40], [0, 3, 6, 23, 57, 74, 40], [0, 3, 6, 23, 57, 74, 40]),
  (3347, 0x5ccece988b, [0, 2, 5, 61, 41, 71, 6, 40, 43, 34, 51, 17], [0, 2, 5, 61, 41, 7, 75, 6, 51, 17, 68, 34], [0, 2, 5, 61, 41, 71, 58, 75, 6, 34, 17, 68, 51]),
  (3429, 0xe760a9926b, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (3640, 0x4ba9a885c7, [0, 5, 6, 14, 78, 10, 27, 82, 29, 40, 16, 58, 32], [0, 5, 6, 14, 78, 10, 27, 52, 57, 73, 16, 58, 31, 32], [0, 5, 6, 14, 78, 10, 27, 29, 40, 52, 73, 22, 58, 18]),
  (3806, 0x2b19088fb7, [0, 1, 5, 25, 58, 6, 61, 18, 64, 68, 14, 78], [0, 1, 5, 25, 58, 6, 61, 18, 64, 68, 14, 78], [0, 1, 5, 25, 58, 6, 61, 18, 64, 68, 14, 78]),
  (4072, 0x276fe0817f, [0, 3, 5, 6, 14, 78, 74, 47, 79, 72], [0, 3, 5, 6, 14, 78, 74, 47, 79, 72], [0, 3, 5, 6, 14, 78, 74, 47, 79, 72]),
]
private theorem chunk_4_hits_killed :
    ([21, 232, 462, 629, 752, 1024, 1157, 1222, 1334, 1509, 1944, 2197, 2328, 2832, 3259, 3347, 3429, 3640, 3806, 4072]).all (fun idx12 =>
      chunk_4_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0xe06898000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((4 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xe06898000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 4 = 4 from rfl, baseQ_eq_4]
  have hseq : evalSliceS ((4 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x169ae4cdfce7cc55a41f88e8ba689a8e6c5c9af92da8f67aba399ba08bc1895061274bd60a6313a75a1d468cdbe946c55570fc8541af8a9575755609f75bef600c152dade6e09c6ebf50808109bd928cde2b4a1f7825332fefef9509cdff0d04056ebd89366fda87808707be3c2791b4399f080faef25100aef962a1112ceeb401bdab71347c1d377e874039eca70e66ad997d5163f1986c778ebb284d2704cc63fe88f8c6fb1a1546158650b9a600aa1e7cc4e32ea3324808a9ebf138ed704c5787faa40265d60c5fb7b37c67c988db51b7f036238fd8583fbfe4a8930bdd180296d21a808610001500e8500820a10022c3c0d0808a144170aaba400e000014 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 4 = 4 from rfl, baseS_eq_4]
  have hcc := checkChunk_spec [21, 232, 462, 629, 752, 1024, 1157, 1222, 1334, 1509, 1944, 2197, 2328, 2832, 3259, 3347, 3429, 3640, 3806, 4072] S_INNER 0 0x169ae4cdfce7cc55a41f88e8ba689a8e6c5c9af92da8f67aba399ba08bc1895061274bd60a6313a75a1d468cdbe946c55570fc8541af8a9575755609f75bef600c152dade6e09c6ebf50808109bd928cde2b4a1f7825332fefef9509cdff0d04056ebd89366fda87808707be3c2791b4399f080faef25100aef962a1112ceeb401bdab71347c1d377e874039eca70e66ad997d5163f1986c778ebb284d2704cc63fe88f8c6fb1a1546158650b9a600aa1e7cc4e32ea3324808a9ebf138ed704c5787faa40265d60c5fb7b37c67c988db51b7f036238fd8583fbfe4a8930bdd180296d21a808610001500e8500820a10022c3c0d0808a144170aaba400e000014 chunk_4 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((4 <<< 12) ||| idx12)) (evalSliceS ((4 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([21, 232, 462, 629, 752, 1024, 1157, 1222, 1334, 1509, 1944, 2197, 2328, 2832, 3259, 3347, 3429, 3640, 3806, 4072] : List Nat) := by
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

private theorem baseQ_eq_5 : evalListXor B_OUTER.reverse 5 0 = 0x640fe0a000 := by decide
private theorem baseS_eq_5 : evalListXor S_OUTER.reverse 5 0 = 0x30b888a687009209cced527b0e61fdda28e515c5e5ce91c2aa26aee8539159040e532ccd946997c46907c9bfea0ef8d0de96065d812710654d530fb860680d6064bab75012f0512835ff268ff448427bd7a374371d6fe8d293840c81a164580057ad6d00841d43173a75e02f639c4041edb54a2e9084f91e83dcc2c3931dec8436536184011d7a9151350a9da8aac23a3e9e5bff02469c2b1e041b135844c5d8497cba4e0098994567c59564fc10cf20bd8d51a294f6cdb3192a21fa942111982230c39a9615c70c0000c15412ffe18d74b3a9cf3ca5042d9c73e6ca40b56d105d73c073416404011455e250086180967d8145926108042068778f810e414080 := by decide
private theorem chunk_5_0 : checkChunk [222, 270, 395, 726, 1483, 1544, 1915, 1974, 2046, 2286, 2520, 2790, 2830, 3094, 3739, 4046] S_INNER_10 0 0x30b888a687009209cced527b0e61fdda28e515c5e5ce91c2aa26aee8539159040e532ccd946997c46907c9bfea0ef8d0de96065d812710654d530fb860680d6064bab75012f0512835ff268ff448427bd7a374371d6fe8d293840c81a164580057ad6d00841d43173a75e02f639c4041edb54a2e9084f91e83dcc2c3931dec8436536184011d7a9151350a9da8aac23a3e9e5bff02469c2b1e041b135844c5d8497cba4e0098994567c59564fc10cf20bd8d51a294f6cdb3192a21fa942111982230c39a9615c70c0000c15412ffe18d74b3a9cf3ca5042d9c73e6ca40b56d105d73c073416404011455e250086180967d8145926108042068778f810e414080 = true := by decide
private theorem chunk_5_1 : checkChunk [222, 270, 395, 726, 1483, 1544, 1915, 1974, 2046, 2286, 2520, 2790, 2830, 3094, 3739, 4046] S_INNER_10 1 0x5cca714bb7f59c6dd587dbb1a54a3755c71c8f6048eb6730237f1428e160f0442c54c711ce6a2d722baaaf27b553d4ad8f33fe90c2ad1e7a980e79a181abd2e8773d722d47fdcc52002db6f41bd8d2f68b573860e2aadfbd5953a2c041bb7d047eca697e9b62fb34e39d4ace36e919415060c6493a9caad67d25ab62e26912f842e7279e69fa8d4786d8ee8fedf2fe71940720e664b004c7654aa04b1473c19c00f83f766de50a01e4f78eb44fbc6696a6d19139ba05f972360ba813ecdc159c301ae9bdd5695225ccffd95084b633ce254c5adc1c005e7ea7840042967eac8857d2165e61861041fbf5b2411e41c0925f1d051f61021420985d3cc11e410004 = true := by decide
private theorem chunk_5_2 : checkChunk [222, 270, 395, 726, 1483, 1544, 1915, 1974, 2046, 2286, 2520, 2790, 2830, 3094, 3739, 4046] S_INNER_10 2 0x706ec5f8cc15bbc39700acc309884585ffe43d0e009908c069b117103a302c144d235492b37a2ba14ca22c827654708c157870105af48002002a956ac3dda8986d955012c2e08995f0ba1181c600c3a1eeac8560e5390cd04a041a7a16dd8af421375f8452150ef72f12d66f930d7e9690122d6eeec010533c3312eabc4bef202e1ba71e26880e19af18e12f83ddb9d31408387b374e2a8951acfd384045e4d803eafae8f2890e371d628125bba666a6014e7519b86f00d9ac89147bb88573d41717f9a25104b475937a8847b0b3eb7271b245bb796d3a2fa5d404ead732b57c78c76b38400618602af0452c1440419c7a05bdc860120861bafabb6908408198 = true := by decide
private theorem chunk_5_3 : checkChunk [222, 270, 395, 726, 1483, 1544, 1915, 1974, 2046, 2286, 2520, 2790, 2830, 3094, 3739, 4046] S_INNER_10 3 0x1c1c3c15fce0b5a78e6a2509a2a38f0a101da7abadbcfe32e0e8add088c185546f24bf4ee97991170e0f4a1a29095cf144dd88dd197e8e1dd577e373221e77107e12956f97ed14efc56881fa2990532cb258c9371afc3bbf80d3b43bf602aff008505bfa4d6ab6d4f6fa7c8ec67827962dc7a10944d8439bc2ca7b4bcd3f115c5aafe1044e6ff9cf78f5053dc6858598be91436251b8b2652ae246600c72e09c4a6e7fd09ff49d739e509af5080acf101a12b582969c341883a89d92c07877d0053dd3851278215c5f85904326fa3931204db6a859c8607c9e23e26201f974e47266bd1560e40c20c550153d026001985899fd45601818614ad008291840c11c = true := by decide
theorem chunk_5 : checkChunk [222, 270, 395, 726, 1483, 1544, 1915, 1974, 2046, 2286, 2520, 2790, 2830, 3094, 3739, 4046] S_INNER 0 0x30b888a687009209cced527b0e61fdda28e515c5e5ce91c2aa26aee8539159040e532ccd946997c46907c9bfea0ef8d0de96065d812710654d530fb860680d6064bab75012f0512835ff268ff448427bd7a374371d6fe8d293840c81a164580057ad6d00841d43173a75e02f639c4041edb54a2e9084f91e83dcc2c3931dec8436536184011d7a9151350a9da8aac23a3e9e5bff02469c2b1e041b135844c5d8497cba4e0098994567c59564fc10cf20bd8d51a294f6cdb3192a21fa942111982230c39a9615c70c0000c15412ffe18d74b3a9cf3ca5042d9c73e6ca40b56d105d73c073416404011455e250086180967d8145926108042068778f810e414080 = true := by
  have hx0 : (0x30b888a687009209cced527b0e61fdda28e515c5e5ce91c2aa26aee8539159040e532ccd946997c46907c9bfea0ef8d0de96065d812710654d530fb860680d6064bab75012f0512835ff268ff448427bd7a374371d6fe8d293840c81a164580057ad6d00841d43173a75e02f639c4041edb54a2e9084f91e83dcc2c3931dec8436536184011d7a9151350a9da8aac23a3e9e5bff02469c2b1e041b135844c5d8497cba4e0098994567c59564fc10cf20bd8d51a294f6cdb3192a21fa942111982230c39a9615c70c0000c15412ffe18d74b3a9cf3ca5042d9c73e6ca40b56d105d73c073416404011455e250086180967d8145926108042068778f810e414080 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x706ec5f8cc15bbc39700acc309884585ffe43d0e009908c069b117103a302c144d235492b37a2ba14ca22c827654708c157870105af48002002a956ac3dda8986d955012c2e08995f0ba1181c600c3a1eeac8560e5390cd04a041a7a16dd8af421375f8452150ef72f12d66f930d7e9690122d6eeec010533c3312eabc4bef202e1ba71e26880e19af18e12f83ddb9d31408387b374e2a8951acfd384045e4d803eafae8f2890e371d628125bba666a6014e7519b86f00d9ac89147bb88573d41717f9a25104b475937a8847b0b3eb7271b245bb796d3a2fa5d404ead732b57c78c76b38400618602af0452c1440419c7a05bdc860120861bafabb6908408198 := by decide
  have hx1 : (0x30b888a687009209cced527b0e61fdda28e515c5e5ce91c2aa26aee8539159040e532ccd946997c46907c9bfea0ef8d0de96065d812710654d530fb860680d6064bab75012f0512835ff268ff448427bd7a374371d6fe8d293840c81a164580057ad6d00841d43173a75e02f639c4041edb54a2e9084f91e83dcc2c3931dec8436536184011d7a9151350a9da8aac23a3e9e5bff02469c2b1e041b135844c5d8497cba4e0098994567c59564fc10cf20bd8d51a294f6cdb3192a21fa942111982230c39a9615c70c0000c15412ffe18d74b3a9cf3ca5042d9c73e6ca40b56d105d73c073416404011455e250086180967d8145926108042068778f810e414080 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x5cca714bb7f59c6dd587dbb1a54a3755c71c8f6048eb6730237f1428e160f0442c54c711ce6a2d722baaaf27b553d4ad8f33fe90c2ad1e7a980e79a181abd2e8773d722d47fdcc52002db6f41bd8d2f68b573860e2aadfbd5953a2c041bb7d047eca697e9b62fb34e39d4ace36e919415060c6493a9caad67d25ab62e26912f842e7279e69fa8d4786d8ee8fedf2fe71940720e664b004c7654aa04b1473c19c00f83f766de50a01e4f78eb44fbc6696a6d19139ba05f972360ba813ecdc159c301ae9bdd5695225ccffd95084b633ce254c5adc1c005e7ea7840042967eac8857d2165e61861041fbf5b2411e41c0925f1d051f61021420985d3cc11e410004 := by decide
  have hx2 : (0x706ec5f8cc15bbc39700acc309884585ffe43d0e009908c069b117103a302c144d235492b37a2ba14ca22c827654708c157870105af48002002a956ac3dda8986d955012c2e08995f0ba1181c600c3a1eeac8560e5390cd04a041a7a16dd8af421375f8452150ef72f12d66f930d7e9690122d6eeec010533c3312eabc4bef202e1ba71e26880e19af18e12f83ddb9d31408387b374e2a8951acfd384045e4d803eafae8f2890e371d628125bba666a6014e7519b86f00d9ac89147bb88573d41717f9a25104b475937a8847b0b3eb7271b245bb796d3a2fa5d404ead732b57c78c76b38400618602af0452c1440419c7a05bdc860120861bafabb6908408198 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x1c1c3c15fce0b5a78e6a2509a2a38f0a101da7abadbcfe32e0e8add088c185546f24bf4ee97991170e0f4a1a29095cf144dd88dd197e8e1dd577e373221e77107e12956f97ed14efc56881fa2990532cb258c9371afc3bbf80d3b43bf602aff008505bfa4d6ab6d4f6fa7c8ec67827962dc7a10944d8439bc2ca7b4bcd3f115c5aafe1044e6ff9cf78f5053dc6858598be91436251b8b2652ae246600c72e09c4a6e7fd09ff49d739e509af5080acf101a12b582969c341883a89d92c07877d0053dd3851278215c5f85904326fa3931204db6a859c8607c9e23e26201f974e47266bd1560e40c20c550153d026001985899fd45601818614ad008291840c11c := by decide
  have h01 : checkChunk [222, 270, 395, 726, 1483, 1544, 1915, 1974, 2046, 2286, 2520, 2790, 2830, 3094, 3739, 4046] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x30b888a687009209cced527b0e61fdda28e515c5e5ce91c2aa26aee8539159040e532ccd946997c46907c9bfea0ef8d0de96065d812710654d530fb860680d6064bab75012f0512835ff268ff448427bd7a374371d6fe8d293840c81a164580057ad6d00841d43173a75e02f639c4041edb54a2e9084f91e83dcc2c3931dec8436536184011d7a9151350a9da8aac23a3e9e5bff02469c2b1e041b135844c5d8497cba4e0098994567c59564fc10cf20bd8d51a294f6cdb3192a21fa942111982230c39a9615c70c0000c15412ffe18d74b3a9cf3ca5042d9c73e6ca40b56d105d73c073416404011455e250086180967d8145926108042068778f810e414080 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_5_0, by rw [hx1]; exact chunk_5_1⟩
  have h23 : checkChunk [222, 270, 395, 726, 1483, 1544, 1915, 1974, 2046, 2286, 2520, 2790, 2830, 3094, 3739, 4046] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x706ec5f8cc15bbc39700acc309884585ffe43d0e009908c069b117103a302c144d235492b37a2ba14ca22c827654708c157870105af48002002a956ac3dda8986d955012c2e08995f0ba1181c600c3a1eeac8560e5390cd04a041a7a16dd8af421375f8452150ef72f12d66f930d7e9690122d6eeec010533c3312eabc4bef202e1ba71e26880e19af18e12f83ddb9d31408387b374e2a8951acfd384045e4d803eafae8f2890e371d628125bba666a6014e7519b86f00d9ac89147bb88573d41717f9a25104b475937a8847b0b3eb7271b245bb796d3a2fa5d404ead732b57c78c76b38400618602af0452c1440419c7a05bdc860120861bafabb6908408198 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_5_2, by rw [hx2]; exact chunk_5_3⟩
  change checkChunk [222, 270, 395, 726, 1483, 1544, 1915, 1974, 2046, 2286, 2520, 2790, 2830, 3094, 3739, 4046] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x30b888a687009209cced527b0e61fdda28e515c5e5ce91c2aa26aee8539159040e532ccd946997c46907c9bfea0ef8d0de96065d812710654d530fb860680d6064bab75012f0512835ff268ff448427bd7a374371d6fe8d293840c81a164580057ad6d00841d43173a75e02f639c4041edb54a2e9084f91e83dcc2c3931dec8436536184011d7a9151350a9da8aac23a3e9e5bff02469c2b1e041b135844c5d8497cba4e0098994567c59564fc10cf20bd8d51a294f6cdb3192a21fa942111982230c39a9615c70c0000c15412ffe18d74b3a9cf3ca5042d9c73e6ca40b56d105d73c073416404011455e250086180967d8145926108042068778f810e414080 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_5_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (222, 0x38ee7abb0, [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78]),
  (270, 0x6f48afaf08, [0, 1, 2, 72, 47, 50, 22, 60, 4, 21, 14, 32, 17, 62], [0, 1, 2, 22, 4, 62, 16, 17, 51, 32, 71, 5], [0, 1, 2, 22, 4, 62, 16, 17, 51, 72, 32, 35]),
  (395, 0xe6076bbd18, [0, 1, 3, 18, 4, 5, 25, 78, 64, 68, 14], [0, 1, 3, 26, 46, 5, 66, 7, 22, 34, 76, 64, 82, 39], [0, 1, 3, 18, 4, 5, 25, 68, 64, 78, 14]),
  (726, 0x4ace6aaab4, [0, 1, 2, 74, 47, 31, 64, 13, 5, 42, 6, 24, 40, 18], [0, 1, 2, 64, 5, 42, 23, 66, 37, 74, 6, 57], [0, 1, 2, 64, 5, 42, 21, 75, 40, 23, 6, 74]),
  (1483, 0x57ac4b93a, [0, 1, 2, 10, 4, 82, 24, 29, 7, 47, 50, 20, 75], [0, 1, 2, 10, 4, 82, 6, 59, 24, 58, 75, 7], [0, 1, 2, 74, 4, 17, 20, 32, 58, 7, 9, 75]),
  (1544, 0x73f80aa506, [0, 1, 6, 45, 63, 71, 30, 48], [0, 1, 6, 45, 63, 71, 30, 48], [0, 1, 6, 45, 63, 71, 30, 48]),
  (1915, 0x158e7b9ee, [0, 3, 5, 9, 59, 10, 6, 7, 41, 24, 75], [0, 3, 5, 9, 59, 10, 6, 7, 41, 24, 75], [0, 3, 5, 9, 59, 10, 6, 7, 41, 24, 75]),
  (1974, 0xffb287aade, [0, 1, 6, 29, 13, 18, 69, 26, 43, 50, 83, 32], [0, 1, 6, 9, 13, 44, 32, 50, 82, 83, 26], [0, 1, 6, 9, 13, 44, 26, 43, 83, 50, 68]),
  (2046, 0x881723abfe, [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78]),
  (2286, 0x51d62cab71, [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78]),
  (2520, 0x5da0c4a5b9, [0, 5, 6, 14, 78, 9, 20, 63, 30, 71, 48], [0, 5, 6, 14, 78, 9, 20, 63, 30, 71, 48], [0, 5, 6, 14, 78, 9, 20, 63, 30, 71, 48]),
  (2790, 0x1896a1aa75, [0, 5, 6, 14, 78, 8, 60, 20, 29, 13, 25, 61, 16], [0, 5, 6, 14, 78, 8, 60, 20, 29, 13, 25, 61, 22], [0, 5, 6, 14, 78, 8, 60, 20, 29, 9, 22, 25, 16]),
  (2830, 0x73614eaf0d, [0, 1, 2, 50, 22, 81, 4, 62, 6, 45, 34, 32, 25], [0, 1, 2, 50, 22, 81, 4, 62, 25, 32, 34, 45, 39], [0, 1, 2, 50, 22, 81, 4, 62, 25, 32, 34, 45, 39]),
  (3094, 0xffc92dae83, [0, 1, 5, 25, 43, 66, 58], [0, 1, 5, 25, 43, 66, 58], [0, 1, 5, 25, 43, 66, 58]),
  (3739, 0x3fc664bd97, [0, 2, 4, 15, 44, 77, 5, 64, 68, 78], [0, 2, 4, 15, 44, 77, 5, 64, 68, 78], [0, 2, 4, 15, 44, 77, 5, 64, 68, 78]),
  (4046, 0xda4fe8ab3f, [0, 1, 3, 35, 69, 5, 74, 47, 24, 15, 78], [0, 1, 3, 35, 69, 5, 74, 47, 24, 15, 78], [0, 1, 3, 35, 69, 5, 74, 47, 24, 15, 78]),
]
private theorem chunk_5_hits_killed :
    ([222, 270, 395, 726, 1483, 1544, 1915, 1974, 2046, 2286, 2520, 2790, 2830, 3094, 3739, 4046]).all (fun idx12 =>
      chunk_5_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x640fe0a000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((5 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x640fe0a000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 5 = 5 from rfl, baseQ_eq_5]
  have hseq : evalSliceS ((5 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x30b888a687009209cced527b0e61fdda28e515c5e5ce91c2aa26aee8539159040e532ccd946997c46907c9bfea0ef8d0de96065d812710654d530fb860680d6064bab75012f0512835ff268ff448427bd7a374371d6fe8d293840c81a164580057ad6d00841d43173a75e02f639c4041edb54a2e9084f91e83dcc2c3931dec8436536184011d7a9151350a9da8aac23a3e9e5bff02469c2b1e041b135844c5d8497cba4e0098994567c59564fc10cf20bd8d51a294f6cdb3192a21fa942111982230c39a9615c70c0000c15412ffe18d74b3a9cf3ca5042d9c73e6ca40b56d105d73c073416404011455e250086180967d8145926108042068778f810e414080 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 5 = 5 from rfl, baseS_eq_5]
  have hcc := checkChunk_spec [222, 270, 395, 726, 1483, 1544, 1915, 1974, 2046, 2286, 2520, 2790, 2830, 3094, 3739, 4046] S_INNER 0 0x30b888a687009209cced527b0e61fdda28e515c5e5ce91c2aa26aee8539159040e532ccd946997c46907c9bfea0ef8d0de96065d812710654d530fb860680d6064bab75012f0512835ff268ff448427bd7a374371d6fe8d293840c81a164580057ad6d00841d43173a75e02f639c4041edb54a2e9084f91e83dcc2c3931dec8436536184011d7a9151350a9da8aac23a3e9e5bff02469c2b1e041b135844c5d8497cba4e0098994567c59564fc10cf20bd8d51a294f6cdb3192a21fa942111982230c39a9615c70c0000c15412ffe18d74b3a9cf3ca5042d9c73e6ca40b56d105d73c073416404011455e250086180967d8145926108042068778f810e414080 chunk_5 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((5 <<< 12) ||| idx12)) (evalSliceS ((5 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([222, 270, 395, 726, 1483, 1544, 1915, 1974, 2046, 2286, 2520, 2790, 2830, 3094, 3739, 4046] : List Nat) := by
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

private theorem baseQ_eq_6 : evalListXor B_OUTER.reverse 6 0 = 0x5e27edc000 := by decide
private theorem baseS_eq_6 : evalListXor S_OUTER.reverse 6 0 = 0x2644290300912ba25405cab09a5a08ac933ff04fd66b8160563a89322dd3e4d0274d6a4674953eebf36de6c599dad47ca34ca0cc72512e0a03b04861e41389c000a05bac4012ecba389d151d340d11a226063b51711a67a523eb2002f3ad2a9c5fb26cb2148ef943e13723c12146b32a6c4a78c7660ed3435c59c67bbea47bf476744698ad956dc067858b002c022be62d10690067ae18cd6504ba30c9351448428cc14e60938b764217469141226cb29c7425bb86e95820a88a67f17025624c150f10295715f2fd92fa237e66cbaade6102e4f7178ebaaabda7ecf8d541555c2087c77441621e603c75fa7a980081102a0495d8418a0e40e2d7b6ea9a008190 := by decide
private theorem chunk_6_0 : checkChunk [217, 761, 1033, 1223, 1396, 1577, 1751, 2145, 2319, 2339, 2527, 2588, 2692, 2785, 3568, 3706, 3740, 3754] S_INNER_10 0 0x2644290300912ba25405cab09a5a08ac933ff04fd66b8160563a89322dd3e4d0274d6a4674953eebf36de6c599dad47ca34ca0cc72512e0a03b04861e41389c000a05bac4012ecba389d151d340d11a226063b51711a67a523eb2002f3ad2a9c5fb26cb2148ef943e13723c12146b32a6c4a78c7660ed3435c59c67bbea47bf476744698ad956dc067858b002c022be62d10690067ae18cd6504ba30c9351448428cc14e60938b764217469141226cb29c7425bb86e95820a88a67f17025624c150f10295715f2fd92fa237e66cbaade6102e4f7178ebaaabda7ecf8d541555c2087c77441621e603c75fa7a980081102a0495d8418a0e40e2d7b6ea9a008190 = true := by decide
private theorem chunk_6_1 : checkChunk [217, 761, 1033, 1223, 1396, 1577, 1751, 2145, 2319, 2339, 2527, 2588, 2692, 2785, 3568, 3706, 3740, 3754] S_INNER_10 1 0x4a36d0ee306425c64d6f437a3171c2237cc66aea7b4e7792df6333f29f224d90054a819a2e96845db1c0805dc687f801f2e9580131db2015d6ed3e7805d0564813279ed1151f71c00d4f8566db9d812f7af277068edf50cae93c8e4313720f9876d568cc0bf1416038df89207433ea2ad19ff4a0cc16808ba2a0afdacfd0858802c00082c5729a16b0686f12695a17ad87891219015880211e4a01688502100c0b0844760dee1832c1255d41f28ec5048728e520a81a6ce187abee1808d8664807253a0e146967d45e053b7af082789d30fd17e4372be0f986500a70038a94c42a26115961800a20d3d5aa6b8e20c1140898d55541801e4012fd05aa8a00c114 = true := by decide
private theorem chunk_6_2 : checkChunk [217, 761, 1033, 1223, 1396, 1577, 1751, 2145, 2319, 2339, 2527, 2588, 2692, 2785, 3568, 3706, 3740, 3754] S_INNER_10 2 0x6692645d4b8402680fe834089db3b0f3443ed884333c186295ad30ca447291c0643d12195386828ed6c803f805805c2068a2d681a982be6d4ec9d2b347a62c38098fbcee90023407fdd82213064590781f09ca06894c83a7fa6b36f94414f86829285e36c286b4a3f4501581d1d78dfd11ed1f87184a3a0ee3b6165291f278506e3c80028a00194899a860b20775500f07860a8452a6ae6f2aac5c1bd1343548081a81e892821c0438b052d00694c53420b70100aa70954a1d2952705c81000020282a119004818401806a6dc487a02164030883524684a884000ed842c68d3005336c3f4000020102d05d068421401a2d806d8240900201305a82029c014088 = true := by decide
private theorem chunk_6_3 : checkChunk [217, 761, 1033, 1223, 1396, 1577, 1751, 2145, 2319, 2339, 2527, 2588, 2692, 2785, 3568, 3706, 3740, 3754] S_INNER_10 3 0xae09db07b710c0c1682bdc236987a7cabc742219e19ee901cf48a0af6833880463af9c509853838946565605add705d39072e4cea08b0729b94a4aaa665f3b01a087993c50fa97dc80ab268e9d500f543fd86517689b4c830bc98b8a4cbdd6c004f5a48ddf90c802db8bf6084a2d4fdac3893e0b25269c61d4f7ff3e086862c1a88c618e2e7ee9e4e4584a0422d6c44ad1f719d3450368351e2e7439d03310c419e04d0ffff8f40bb824900b5386c823bebc19b8483a18b3208db99247c040432020036d37814adcd7f726952ce726235fcfb9072e3defbbff7e850940d4ca80f92ba1260e21641ed700d179201001e0f1c2d0f409a1201c07031428c01000c = true := by decide
theorem chunk_6 : checkChunk [217, 761, 1033, 1223, 1396, 1577, 1751, 2145, 2319, 2339, 2527, 2588, 2692, 2785, 3568, 3706, 3740, 3754] S_INNER 0 0x2644290300912ba25405cab09a5a08ac933ff04fd66b8160563a89322dd3e4d0274d6a4674953eebf36de6c599dad47ca34ca0cc72512e0a03b04861e41389c000a05bac4012ecba389d151d340d11a226063b51711a67a523eb2002f3ad2a9c5fb26cb2148ef943e13723c12146b32a6c4a78c7660ed3435c59c67bbea47bf476744698ad956dc067858b002c022be62d10690067ae18cd6504ba30c9351448428cc14e60938b764217469141226cb29c7425bb86e95820a88a67f17025624c150f10295715f2fd92fa237e66cbaade6102e4f7178ebaaabda7ecf8d541555c2087c77441621e603c75fa7a980081102a0495d8418a0e40e2d7b6ea9a008190 = true := by
  have hx0 : (0x2644290300912ba25405cab09a5a08ac933ff04fd66b8160563a89322dd3e4d0274d6a4674953eebf36de6c599dad47ca34ca0cc72512e0a03b04861e41389c000a05bac4012ecba389d151d340d11a226063b51711a67a523eb2002f3ad2a9c5fb26cb2148ef943e13723c12146b32a6c4a78c7660ed3435c59c67bbea47bf476744698ad956dc067858b002c022be62d10690067ae18cd6504ba30c9351448428cc14e60938b764217469141226cb29c7425bb86e95820a88a67f17025624c150f10295715f2fd92fa237e66cbaade6102e4f7178ebaaabda7ecf8d541555c2087c77441621e603c75fa7a980081102a0495d8418a0e40e2d7b6ea9a008190 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x6692645d4b8402680fe834089db3b0f3443ed884333c186295ad30ca447291c0643d12195386828ed6c803f805805c2068a2d681a982be6d4ec9d2b347a62c38098fbcee90023407fdd82213064590781f09ca06894c83a7fa6b36f94414f86829285e36c286b4a3f4501581d1d78dfd11ed1f87184a3a0ee3b6165291f278506e3c80028a00194899a860b20775500f07860a8452a6ae6f2aac5c1bd1343548081a81e892821c0438b052d00694c53420b70100aa70954a1d2952705c81000020282a119004818401806a6dc487a02164030883524684a884000ed842c68d3005336c3f4000020102d05d068421401a2d806d8240900201305a82029c014088 := by decide
  have hx1 : (0x2644290300912ba25405cab09a5a08ac933ff04fd66b8160563a89322dd3e4d0274d6a4674953eebf36de6c599dad47ca34ca0cc72512e0a03b04861e41389c000a05bac4012ecba389d151d340d11a226063b51711a67a523eb2002f3ad2a9c5fb26cb2148ef943e13723c12146b32a6c4a78c7660ed3435c59c67bbea47bf476744698ad956dc067858b002c022be62d10690067ae18cd6504ba30c9351448428cc14e60938b764217469141226cb29c7425bb86e95820a88a67f17025624c150f10295715f2fd92fa237e66cbaade6102e4f7178ebaaabda7ecf8d541555c2087c77441621e603c75fa7a980081102a0495d8418a0e40e2d7b6ea9a008190 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x4a36d0ee306425c64d6f437a3171c2237cc66aea7b4e7792df6333f29f224d90054a819a2e96845db1c0805dc687f801f2e9580131db2015d6ed3e7805d0564813279ed1151f71c00d4f8566db9d812f7af277068edf50cae93c8e4313720f9876d568cc0bf1416038df89207433ea2ad19ff4a0cc16808ba2a0afdacfd0858802c00082c5729a16b0686f12695a17ad87891219015880211e4a01688502100c0b0844760dee1832c1255d41f28ec5048728e520a81a6ce187abee1808d8664807253a0e146967d45e053b7af082789d30fd17e4372be0f986500a70038a94c42a26115961800a20d3d5aa6b8e20c1140898d55541801e4012fd05aa8a00c114 := by decide
  have hx2 : (0x6692645d4b8402680fe834089db3b0f3443ed884333c186295ad30ca447291c0643d12195386828ed6c803f805805c2068a2d681a982be6d4ec9d2b347a62c38098fbcee90023407fdd82213064590781f09ca06894c83a7fa6b36f94414f86829285e36c286b4a3f4501581d1d78dfd11ed1f87184a3a0ee3b6165291f278506e3c80028a00194899a860b20775500f07860a8452a6ae6f2aac5c1bd1343548081a81e892821c0438b052d00694c53420b70100aa70954a1d2952705c81000020282a119004818401806a6dc487a02164030883524684a884000ed842c68d3005336c3f4000020102d05d068421401a2d806d8240900201305a82029c014088 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0xae09db07b710c0c1682bdc236987a7cabc742219e19ee901cf48a0af6833880463af9c509853838946565605add705d39072e4cea08b0729b94a4aaa665f3b01a087993c50fa97dc80ab268e9d500f543fd86517689b4c830bc98b8a4cbdd6c004f5a48ddf90c802db8bf6084a2d4fdac3893e0b25269c61d4f7ff3e086862c1a88c618e2e7ee9e4e4584a0422d6c44ad1f719d3450368351e2e7439d03310c419e04d0ffff8f40bb824900b5386c823bebc19b8483a18b3208db99247c040432020036d37814adcd7f726952ce726235fcfb9072e3defbbff7e850940d4ca80f92ba1260e21641ed700d179201001e0f1c2d0f409a1201c07031428c01000c := by decide
  have h01 : checkChunk [217, 761, 1033, 1223, 1396, 1577, 1751, 2145, 2319, 2339, 2527, 2588, 2692, 2785, 3568, 3706, 3740, 3754] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x2644290300912ba25405cab09a5a08ac933ff04fd66b8160563a89322dd3e4d0274d6a4674953eebf36de6c599dad47ca34ca0cc72512e0a03b04861e41389c000a05bac4012ecba389d151d340d11a226063b51711a67a523eb2002f3ad2a9c5fb26cb2148ef943e13723c12146b32a6c4a78c7660ed3435c59c67bbea47bf476744698ad956dc067858b002c022be62d10690067ae18cd6504ba30c9351448428cc14e60938b764217469141226cb29c7425bb86e95820a88a67f17025624c150f10295715f2fd92fa237e66cbaade6102e4f7178ebaaabda7ecf8d541555c2087c77441621e603c75fa7a980081102a0495d8418a0e40e2d7b6ea9a008190 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_6_0, by rw [hx1]; exact chunk_6_1⟩
  have h23 : checkChunk [217, 761, 1033, 1223, 1396, 1577, 1751, 2145, 2319, 2339, 2527, 2588, 2692, 2785, 3568, 3706, 3740, 3754] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x6692645d4b8402680fe834089db3b0f3443ed884333c186295ad30ca447291c0643d12195386828ed6c803f805805c2068a2d681a982be6d4ec9d2b347a62c38098fbcee90023407fdd82213064590781f09ca06894c83a7fa6b36f94414f86829285e36c286b4a3f4501581d1d78dfd11ed1f87184a3a0ee3b6165291f278506e3c80028a00194899a860b20775500f07860a8452a6ae6f2aac5c1bd1343548081a81e892821c0438b052d00694c53420b70100aa70954a1d2952705c81000020282a119004818401806a6dc487a02164030883524684a884000ed842c68d3005336c3f4000020102d05d068421401a2d806d8240900201305a82029c014088 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_6_2, by rw [hx2]; exact chunk_6_3⟩
  change checkChunk [217, 761, 1033, 1223, 1396, 1577, 1751, 2145, 2319, 2339, 2527, 2588, 2692, 2785, 3568, 3706, 3740, 3754] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x2644290300912ba25405cab09a5a08ac933ff04fd66b8160563a89322dd3e4d0274d6a4674953eebf36de6c599dad47ca34ca0cc72512e0a03b04861e41389c000a05bac4012ecba389d151d340d11a226063b51711a67a523eb2002f3ad2a9c5fb26cb2148ef943e13723c12146b32a6c4a78c7660ed3435c59c67bbea47bf476744698ad956dc067858b002c022be62d10690067ae18cd6504ba30c9351448428cc14e60938b764217469141226cb29c7425bb86e95820a88a67f17025624c150f10295715f2fd92fa237e66cbaade6102e4f7178ebaaabda7ecf8d541555c2087c77441621e603c75fa7a980081102a0495d8418a0e40e2d7b6ea9a008190 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_6_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (217, 0xe49c44d1b0, [0, 1, 3, 18, 33, 41, 61], [0, 1, 3, 18, 33, 41, 61], [0, 1, 3, 18, 33, 41, 61]),
  (761, 0x3ba0a0d1f4, [0, 6, 7, 36, 66, 12, 32, 34, 68, 83, 42], [0, 6, 7, 36, 66, 12, 32, 34, 68, 83, 42], [0, 6, 7, 36, 66, 12, 32, 34, 68, 83, 42]),
  (1033, 0xdcff2cd502, [0, 2, 4, 62, 6, 22, 25, 61], [0, 2, 4, 62, 6, 22, 25, 61], [0, 2, 4, 62, 6, 22, 25, 61]),
  (1223, 0x2a33e5de32, [0, 1, 2, 47, 79, 5, 41, 77, 84, 52], [0, 1, 2, 47, 79, 5, 41, 77, 84, 52], [0, 1, 2, 47, 79, 5, 41, 77, 84, 52]),
  (1396, 0xaf0ac9c2ea, [0, 2, 4, 15, 5, 42, 37, 66, 82, 36], [0, 2, 4, 15, 5, 42, 37, 66, 82, 36], [0, 2, 4, 15, 5, 42, 37, 66, 82, 36]),
  (1577, 0x3c3c8d546, [0, 3, 5, 22, 56, 73, 39], [0, 3, 5, 22, 56, 73, 39], [0, 3, 5, 22, 56, 73, 39]),
  (1751, 0x3851cadeb6, [0, 2, 4, 63, 6, 71, 32, 72, 34, 55, 7, 52], [0, 2, 4, 63, 6, 71, 36, 52, 55, 7], [0, 2, 4, 63, 6, 71, 55, 52, 36, 7]),
  (2145, 0x36f8ead061, [0, 1, 4, 8, 18, 33, 41, 61], [0, 1, 4, 8, 18, 33, 41, 61], [0, 1, 4, 8, 18, 33, 41, 61]),
  (2319, 0xdc6668df09, [0, 6, 7, 70, 17, 68, 54, 58, 41, 44, 23, 27], [0, 6, 7, 16, 13, 70, 17, 43, 29, 44, 55, 27, 79], [0, 6, 7, 16, 17, 62, 68, 52, 41, 58, 79, 84, 70]),
  (2339, 0x9f0606dc49, [0, 2, 5, 61, 41, 71, 58, 75, 6, 34, 17, 68, 51], [0, 2, 5, 61, 41, 71, 6, 40, 43, 34, 51, 17], [0, 2, 5, 61, 41, 7, 75, 6, 51, 17, 68, 34]),
  (2527, 0xbab267dfb9, [0, 1, 5, 6, 7, 9, 63, 48, 35, 44, 47, 70, 10], [0, 1, 5, 6, 9, 63, 48, 34, 17, 35, 70, 39, 7, 56], [0, 1, 5, 6, 7, 17, 34, 44, 35, 70, 79, 48]),
  (2588, 0xcc30a9c385, [0, 1, 6, 73, 59, 7, 36, 66, 37, 82], [0, 1, 6, 73, 59, 7, 36, 66, 37, 82], [0, 1, 6, 73, 59, 7, 36, 66, 37, 82]),
  (2692, 0xdd4102c215, [0, 4, 6, 51, 68, 58, 8, 22, 67, 37, 82, 29], [0, 4, 6, 51, 68, 58, 8, 66, 22, 67, 36, 37], [0, 4, 6, 83, 8, 23, 22, 82, 37, 66, 36]),
  (2785, 0xff8402d075, [0, 2, 4, 62, 5, 41, 18, 33, 61], [0, 2, 4, 62, 5, 41, 18, 33, 61], [0, 2, 4, 62, 5, 41, 18, 33, 61]),
  (3568, 0xaf43c7c0fb, [0, 1, 6, 21, 63, 48, 7, 15, 83, 41, 26, 24], [0, 1, 6, 73, 7, 36, 47, 10, 50, 83, 26], [0, 1, 6, 21, 63, 48, 7, 36, 10, 50, 24, 26, 83]),
  (3706, 0xb86467cde7, [0, 4, 5, 17, 51, 50, 10, 71, 32, 72, 16], [0, 4, 5, 17, 51, 50, 10, 71, 32, 72, 16], [0, 4, 5, 17, 51, 50, 10, 71, 32, 72, 16]),
  (3740, 0xd8d4c7c797, [0, 1, 3, 35, 69, 5, 7, 48, 24, 65, 78, 74], [0, 1, 3, 35, 69, 5, 7, 23, 38, 24, 74, 30, 65], [0, 1, 3, 35, 69, 5, 7, 23, 38, 24, 74, 48]),
  (3754, 0xdeb068cd57, [0, 6, 9, 12, 13, 23, 31, 51, 52, 80, 32, 61], [0, 6, 9, 48, 13, 23, 36, 77, 80, 42, 32, 37], [0, 6, 9, 12, 13, 23, 31, 51, 52, 32, 77, 26]),
]
private theorem chunk_6_hits_killed :
    ([217, 761, 1033, 1223, 1396, 1577, 1751, 2145, 2319, 2339, 2527, 2588, 2692, 2785, 3568, 3706, 3740, 3754]).all (fun idx12 =>
      chunk_6_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x5e27edc000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((6 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x5e27edc000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 6 = 6 from rfl, baseQ_eq_6]
  have hseq : evalSliceS ((6 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x2644290300912ba25405cab09a5a08ac933ff04fd66b8160563a89322dd3e4d0274d6a4674953eebf36de6c599dad47ca34ca0cc72512e0a03b04861e41389c000a05bac4012ecba389d151d340d11a226063b51711a67a523eb2002f3ad2a9c5fb26cb2148ef943e13723c12146b32a6c4a78c7660ed3435c59c67bbea47bf476744698ad956dc067858b002c022be62d10690067ae18cd6504ba30c9351448428cc14e60938b764217469141226cb29c7425bb86e95820a88a67f17025624c150f10295715f2fd92fa237e66cbaade6102e4f7178ebaaabda7ecf8d541555c2087c77441621e603c75fa7a980081102a0495d8418a0e40e2d7b6ea9a008190 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 6 = 6 from rfl, baseS_eq_6]
  have hcc := checkChunk_spec [217, 761, 1033, 1223, 1396, 1577, 1751, 2145, 2319, 2339, 2527, 2588, 2692, 2785, 3568, 3706, 3740, 3754] S_INNER 0 0x2644290300912ba25405cab09a5a08ac933ff04fd66b8160563a89322dd3e4d0274d6a4674953eebf36de6c599dad47ca34ca0cc72512e0a03b04861e41389c000a05bac4012ecba389d151d340d11a226063b51711a67a523eb2002f3ad2a9c5fb26cb2148ef943e13723c12146b32a6c4a78c7660ed3435c59c67bbea47bf476744698ad956dc067858b002c022be62d10690067ae18cd6504ba30c9351448428cc14e60938b764217469141226cb29c7425bb86e95820a88a67f17025624c150f10295715f2fd92fa237e66cbaade6102e4f7178ebaaabda7ecf8d541555c2087c77441621e603c75fa7a980081102a0495d8418a0e40e2d7b6ea9a008190 chunk_6 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((6 <<< 12) ||| idx12)) (evalSliceS ((6 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([217, 761, 1033, 1223, 1396, 1577, 1751, 2145, 2319, 2339, 2527, 2588, 2692, 2785, 3568, 3706, 3740, 3754] : List Nat) := by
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

private theorem baseQ_eq_7 : evalListXor B_OUTER.reverse 7 0 = 0x342e84e000 := by decide
private theorem baseS_eq_7 : evalListXor S_OUTER.reverse 7 0 = 0x6645687b7675fe3cf710232e536ff8d7867f731e0de6d84625bc7af583348448390d5dea9fba88c07769f6a83d6a6928aa5a14b2d9b4fa3b9611d073206bc0680fc151b40221fcb232b313c9f8c1552f8e05791450bc585f80b98a9f367f980d71bc3ba6fc60d35bc5c4507efd62dfb8603ae658787b5d717c66193c9579c4419a8c6d98f40a664837c1a4680fe7babe174fae06191c8a0c8e1a0bdc56d55c680ef3f8a6f0082663c755a50494a3383f85b0fa3cbca7dbb909adfadce9039860b82917c365e3fdcd4d515613fdc3884406bd0e08a466df1e6bee9a06ffe5547f62d51d80800a613d20f07a9841a0867546109aa0081e21fa0a832b9a41c104 := by decide
private theorem chunk_7_0 : checkChunk [156, 457, 529, 532, 759, 1654, 2122, 2127, 2610, 3281, 3770, 3849, 3858, 4003] S_INNER_10 0 0x6645687b7675fe3cf710232e536ff8d7867f731e0de6d84625bc7af583348448390d5dea9fba88c07769f6a83d6a6928aa5a14b2d9b4fa3b9611d073206bc0680fc151b40221fcb232b313c9f8c1552f8e05791450bc585f80b98a9f367f980d71bc3ba6fc60d35bc5c4507efd62dfb8603ae658787b5d717c66193c9579c4419a8c6d98f40a664837c1a4680fe7babe174fae06191c8a0c8e1a0bdc56d55c680ef3f8a6f0082663c755a50494a3383f85b0fa3cbca7dbb909adfadce9039860b82917c365e3fdcd4d515613fdc3884406bd0e08a466df1e6bee9a06ffe5547f62d51d80800a613d20f07a9841a0867546109aa0081e21fa0a832b9a41c104 = true := by decide
private theorem chunk_7_1 : checkChunk [156, 457, 529, 532, 759, 1654, 2122, 2127, 2610, 3281, 3770, 3849, 3858, 4003] S_INNER_10 1 0x6c14bc854b837b9a259d99e98578a577387fe5d6b328102acf7c06ba47729dc46a3ee681b09c003e82da0f6ef7604614790fa2d9f153bae5eecb67c992e3b4487b88042ce10fbc8687e02368266851d8737a492eeb958b37955717cb7fe95a9c2416b845b983d8f0822d6eb12b883bdf05b5b681f26028958f850fb84de187b8352eca77f013fdb09fda25b62d57dbf1148e34b760ef846677c0a1539061d118218a76c0cb8d9b62e0f54e75b7380a8e24d97061124f931a96282413a414079c72920330801976d401b2495285b411cb15f94e1d28013c8c259c0812d03424cc75c30330a0621e21d280a06b8e61e08257da5017a0020e210a20306b8a418180 = true := by decide
private theorem chunk_7_2 : checkChunk [156, 457, 529, 532, 759, 1654, 2122, 2127, 2610, 3281, 3770, 3849, 3858, 4003] S_INNER_10 2 0x40b0083630635c34671aee9b29bad7a7008757b8fb5a7fda85b205829c2241940b497502cd8c06ede5d28ccb3467e235e3442c59690a249d76ef8b02d095ce38612026136412f9417777841dfbb0408f1681f42eec06585a8600af71288fad6c7beb8ebf70f42d334ea2f2108e6c5c08c5c75da6263c9210ce93b63013c37a6059d24af7bf617eeeb61a2a1643789c5394812c2a3311aa284326fc20c457f45c2298b35e54e19f54196041e443220abe8346944110256ab10caa987bf04d61d4559f132f047490845e371845b1b1c9774107517a4d6c58dd27cc0cba91783d385ad67e5681e21600038557068460618c72c2e8c0a11212602887b7c39c40001c = true := by decide
private theorem chunk_7_3 : checkChunk [156, 457, 529, 532, 759, 1654, 2122, 2127, 2610, 3281, 3770, 3849, 3858, 4003] S_INNER_10 3 0x2cc2f1db009652507e70675182911d28ef7ecd1d567f89280cebbf422ed3e8d4294e9ede978fbc5ba77fea536b3ace48b2e1d4942a802a82a3b2fd1b315611b072a7e36e311f643b42a514661420d0024a75b87913c36f354cd70130c8508868528c8ac16f8b9510974a58f1db1905087812d1c18c24c1d8306adf9162b7841c2d660cedd786893861f7ce040620a0183e18573355e732c4386847788860f0186b1c3666399c0c109a525a34f08ea308981a54da3ed65e70238b119288b065d047b53908470805ad92c8004127f81b3410f8a2696dc9028e1c3bea3247b3fca05077a87ba1000240ec25071792402188505ea84da1180260d8ad04838c404098 = true := by decide
theorem chunk_7 : checkChunk [156, 457, 529, 532, 759, 1654, 2122, 2127, 2610, 3281, 3770, 3849, 3858, 4003] S_INNER 0 0x6645687b7675fe3cf710232e536ff8d7867f731e0de6d84625bc7af583348448390d5dea9fba88c07769f6a83d6a6928aa5a14b2d9b4fa3b9611d073206bc0680fc151b40221fcb232b313c9f8c1552f8e05791450bc585f80b98a9f367f980d71bc3ba6fc60d35bc5c4507efd62dfb8603ae658787b5d717c66193c9579c4419a8c6d98f40a664837c1a4680fe7babe174fae06191c8a0c8e1a0bdc56d55c680ef3f8a6f0082663c755a50494a3383f85b0fa3cbca7dbb909adfadce9039860b82917c365e3fdcd4d515613fdc3884406bd0e08a466df1e6bee9a06ffe5547f62d51d80800a613d20f07a9841a0867546109aa0081e21fa0a832b9a41c104 = true := by
  have hx0 : (0x6645687b7675fe3cf710232e536ff8d7867f731e0de6d84625bc7af583348448390d5dea9fba88c07769f6a83d6a6928aa5a14b2d9b4fa3b9611d073206bc0680fc151b40221fcb232b313c9f8c1552f8e05791450bc585f80b98a9f367f980d71bc3ba6fc60d35bc5c4507efd62dfb8603ae658787b5d717c66193c9579c4419a8c6d98f40a664837c1a4680fe7babe174fae06191c8a0c8e1a0bdc56d55c680ef3f8a6f0082663c755a50494a3383f85b0fa3cbca7dbb909adfadce9039860b82917c365e3fdcd4d515613fdc3884406bd0e08a466df1e6bee9a06ffe5547f62d51d80800a613d20f07a9841a0867546109aa0081e21fa0a832b9a41c104 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x40b0083630635c34671aee9b29bad7a7008757b8fb5a7fda85b205829c2241940b497502cd8c06ede5d28ccb3467e235e3442c59690a249d76ef8b02d095ce38612026136412f9417777841dfbb0408f1681f42eec06585a8600af71288fad6c7beb8ebf70f42d334ea2f2108e6c5c08c5c75da6263c9210ce93b63013c37a6059d24af7bf617eeeb61a2a1643789c5394812c2a3311aa284326fc20c457f45c2298b35e54e19f54196041e443220abe8346944110256ab10caa987bf04d61d4559f132f047490845e371845b1b1c9774107517a4d6c58dd27cc0cba91783d385ad67e5681e21600038557068460618c72c2e8c0a11212602887b7c39c40001c := by decide
  have hx1 : (0x6645687b7675fe3cf710232e536ff8d7867f731e0de6d84625bc7af583348448390d5dea9fba88c07769f6a83d6a6928aa5a14b2d9b4fa3b9611d073206bc0680fc151b40221fcb232b313c9f8c1552f8e05791450bc585f80b98a9f367f980d71bc3ba6fc60d35bc5c4507efd62dfb8603ae658787b5d717c66193c9579c4419a8c6d98f40a664837c1a4680fe7babe174fae06191c8a0c8e1a0bdc56d55c680ef3f8a6f0082663c755a50494a3383f85b0fa3cbca7dbb909adfadce9039860b82917c365e3fdcd4d515613fdc3884406bd0e08a466df1e6bee9a06ffe5547f62d51d80800a613d20f07a9841a0867546109aa0081e21fa0a832b9a41c104 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x6c14bc854b837b9a259d99e98578a577387fe5d6b328102acf7c06ba47729dc46a3ee681b09c003e82da0f6ef7604614790fa2d9f153bae5eecb67c992e3b4487b88042ce10fbc8687e02368266851d8737a492eeb958b37955717cb7fe95a9c2416b845b983d8f0822d6eb12b883bdf05b5b681f26028958f850fb84de187b8352eca77f013fdb09fda25b62d57dbf1148e34b760ef846677c0a1539061d118218a76c0cb8d9b62e0f54e75b7380a8e24d97061124f931a96282413a414079c72920330801976d401b2495285b411cb15f94e1d28013c8c259c0812d03424cc75c30330a0621e21d280a06b8e61e08257da5017a0020e210a20306b8a418180 := by decide
  have hx2 : (0x40b0083630635c34671aee9b29bad7a7008757b8fb5a7fda85b205829c2241940b497502cd8c06ede5d28ccb3467e235e3442c59690a249d76ef8b02d095ce38612026136412f9417777841dfbb0408f1681f42eec06585a8600af71288fad6c7beb8ebf70f42d334ea2f2108e6c5c08c5c75da6263c9210ce93b63013c37a6059d24af7bf617eeeb61a2a1643789c5394812c2a3311aa284326fc20c457f45c2298b35e54e19f54196041e443220abe8346944110256ab10caa987bf04d61d4559f132f047490845e371845b1b1c9774107517a4d6c58dd27cc0cba91783d385ad67e5681e21600038557068460618c72c2e8c0a11212602887b7c39c40001c ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x2cc2f1db009652507e70675182911d28ef7ecd1d567f89280cebbf422ed3e8d4294e9ede978fbc5ba77fea536b3ace48b2e1d4942a802a82a3b2fd1b315611b072a7e36e311f643b42a514661420d0024a75b87913c36f354cd70130c8508868528c8ac16f8b9510974a58f1db1905087812d1c18c24c1d8306adf9162b7841c2d660cedd786893861f7ce040620a0183e18573355e732c4386847788860f0186b1c3666399c0c109a525a34f08ea308981a54da3ed65e70238b119288b065d047b53908470805ad92c8004127f81b3410f8a2696dc9028e1c3bea3247b3fca05077a87ba1000240ec25071792402188505ea84da1180260d8ad04838c404098 := by decide
  have h01 : checkChunk [156, 457, 529, 532, 759, 1654, 2122, 2127, 2610, 3281, 3770, 3849, 3858, 4003] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x6645687b7675fe3cf710232e536ff8d7867f731e0de6d84625bc7af583348448390d5dea9fba88c07769f6a83d6a6928aa5a14b2d9b4fa3b9611d073206bc0680fc151b40221fcb232b313c9f8c1552f8e05791450bc585f80b98a9f367f980d71bc3ba6fc60d35bc5c4507efd62dfb8603ae658787b5d717c66193c9579c4419a8c6d98f40a664837c1a4680fe7babe174fae06191c8a0c8e1a0bdc56d55c680ef3f8a6f0082663c755a50494a3383f85b0fa3cbca7dbb909adfadce9039860b82917c365e3fdcd4d515613fdc3884406bd0e08a466df1e6bee9a06ffe5547f62d51d80800a613d20f07a9841a0867546109aa0081e21fa0a832b9a41c104 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_7_0, by rw [hx1]; exact chunk_7_1⟩
  have h23 : checkChunk [156, 457, 529, 532, 759, 1654, 2122, 2127, 2610, 3281, 3770, 3849, 3858, 4003] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x40b0083630635c34671aee9b29bad7a7008757b8fb5a7fda85b205829c2241940b497502cd8c06ede5d28ccb3467e235e3442c59690a249d76ef8b02d095ce38612026136412f9417777841dfbb0408f1681f42eec06585a8600af71288fad6c7beb8ebf70f42d334ea2f2108e6c5c08c5c75da6263c9210ce93b63013c37a6059d24af7bf617eeeb61a2a1643789c5394812c2a3311aa284326fc20c457f45c2298b35e54e19f54196041e443220abe8346944110256ab10caa987bf04d61d4559f132f047490845e371845b1b1c9774107517a4d6c58dd27cc0cba91783d385ad67e5681e21600038557068460618c72c2e8c0a11212602887b7c39c40001c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_7_2, by rw [hx2]; exact chunk_7_3⟩
  change checkChunk [156, 457, 529, 532, 759, 1654, 2122, 2127, 2610, 3281, 3770, 3849, 3858, 4003] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x6645687b7675fe3cf710232e536ff8d7867f731e0de6d84625bc7af583348448390d5dea9fba88c07769f6a83d6a6928aa5a14b2d9b4fa3b9611d073206bc0680fc151b40221fcb232b313c9f8c1552f8e05791450bc585f80b98a9f367f980d71bc3ba6fc60d35bc5c4507efd62dfb8603ae658787b5d717c66193c9579c4419a8c6d98f40a664837c1a4680fe7babe174fae06191c8a0c8e1a0bdc56d55c680ef3f8a6f0082663c755a50494a3383f85b0fa3cbca7dbb909adfadce9039860b82917c365e3fdcd4d515613fdc3884406bd0e08a466df1e6bee9a06ffe5547f62d51d80800a613d20f07a9841a0867546109aa0081e21fa0a832b9a41c104 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_7_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (156, 0xf04328e390, [0, 2, 3, 27, 40, 5, 71, 28, 14, 56, 63, 72, 19], [0, 2, 3, 27, 40, 5, 71, 28, 14, 56, 63, 72, 19], [0, 2, 3, 27, 40, 5, 71, 28, 14, 56, 63, 72, 19]),
  (457, 0x15caa4f538, [0, 1, 5, 23, 6, 9, 63, 21, 78, 45], [0, 1, 5, 66, 36, 46, 6, 52, 21, 45, 63, 78], [0, 1, 5, 23, 6, 14, 78, 63, 21, 45]),
  (529, 0x304c61f084, [0, 1, 4, 18, 39, 52, 35, 69], [0, 1, 4, 18, 39, 52, 35, 69], [0, 1, 4, 18, 39, 52, 35, 69]),
  (532, 0xf350ace284, [0, 1, 2, 50, 22, 81, 6, 25, 36, 52, 55], [0, 1, 2, 50, 22, 81, 6, 25, 36, 52, 55], [0, 1, 2, 50, 22, 81, 6, 25, 34, 55, 52, 36]),
  (759, 0x50fcc1faf4, [0, 2, 5, 41, 18, 6, 14, 28, 79, 38, 44, 52, 84], [0, 2, 5, 41, 18, 24, 6, 23, 74, 79, 84, 9], [0, 2, 5, 41, 18, 24, 6, 52, 84, 73, 44, 27]),
  (1654, 0x521865eee6, [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58]),
  (2122, 0xc2ab43e921, [0, 1, 3, 35, 69, 5, 34, 12, 65, 48, 63, 71, 30], [0, 1, 3, 35, 69, 5, 34, 12, 65, 48, 63, 71, 30], [0, 1, 3, 35, 69, 5, 34, 12, 65, 25, 71, 30, 43, 48, 51]),
  (2127, 0x1b78efb21, [0, 1, 4, 8, 18, 69, 6, 25, 29, 20, 16, 54], [0, 1, 4, 8, 18, 69, 6, 54, 68, 83, 29, 20], [0, 1, 4, 52, 6, 16, 54, 65, 17, 20, 29, 83, 75]),
  (2610, 0xfb7fcde8c5, [0, 1, 6, 29, 8, 79, 10, 41, 43, 25, 58], [0, 1, 6, 9, 8, 23, 25, 58, 43, 66], [0, 1, 6, 9, 8, 23, 65, 43, 26, 58, 13, 44]),
  (3281, 0x854b26f4b3, [0, 1, 2, 74, 47, 50, 5, 41, 24, 28, 75, 6, 17], [0, 1, 2, 74, 47, 7, 76, 5, 28, 24, 41, 75], [0, 1, 2, 74, 47, 50, 5, 41, 40, 75, 58, 7, 24]),
  (3770, 0x25f4cfedd7, [0, 2, 3, 34, 13, 40, 5, 42, 36, 74, 6, 57, 14], [0, 2, 3, 25, 5, 42, 28, 35, 40, 57, 23, 74], [0, 2, 3, 25, 5, 42, 66, 80, 74, 23, 40, 57, 6]),
  (3849, 0xa0cde3f10f, [0, 1, 2, 22, 5, 39, 56, 73], [0, 1, 2, 22, 5, 39, 56, 73], [0, 1, 2, 72, 5, 71, 56, 39, 73, 22]),
  (3858, 0xf3c9e8e88f, [0, 1, 4, 39, 30, 6, 27, 66, 58, 43, 25], [0, 1, 4, 8, 6, 7, 25, 66, 43, 58], [0, 1, 4, 8, 6, 7, 25, 58, 43, 66]),
  (4003, 0x62c4e0f85f, [0, 1, 6, 73, 7, 36, 47, 10, 50, 83, 26], [0, 1, 6, 21, 63, 48, 7, 36, 10, 50, 24, 26, 83], [0, 1, 6, 21, 63, 48, 7, 15, 83, 41, 26, 24]),
]
private theorem chunk_7_hits_killed :
    ([156, 457, 529, 532, 759, 1654, 2122, 2127, 2610, 3281, 3770, 3849, 3858, 4003]).all (fun idx12 =>
      chunk_7_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x342e84e000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((7 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x342e84e000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 7 = 7 from rfl, baseQ_eq_7]
  have hseq : evalSliceS ((7 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x6645687b7675fe3cf710232e536ff8d7867f731e0de6d84625bc7af583348448390d5dea9fba88c07769f6a83d6a6928aa5a14b2d9b4fa3b9611d073206bc0680fc151b40221fcb232b313c9f8c1552f8e05791450bc585f80b98a9f367f980d71bc3ba6fc60d35bc5c4507efd62dfb8603ae658787b5d717c66193c9579c4419a8c6d98f40a664837c1a4680fe7babe174fae06191c8a0c8e1a0bdc56d55c680ef3f8a6f0082663c755a50494a3383f85b0fa3cbca7dbb909adfadce9039860b82917c365e3fdcd4d515613fdc3884406bd0e08a466df1e6bee9a06ffe5547f62d51d80800a613d20f07a9841a0867546109aa0081e21fa0a832b9a41c104 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 7 = 7 from rfl, baseS_eq_7]
  have hcc := checkChunk_spec [156, 457, 529, 532, 759, 1654, 2122, 2127, 2610, 3281, 3770, 3849, 3858, 4003] S_INNER 0 0x6645687b7675fe3cf710232e536ff8d7867f731e0de6d84625bc7af583348448390d5dea9fba88c07769f6a83d6a6928aa5a14b2d9b4fa3b9611d073206bc0680fc151b40221fcb232b313c9f8c1552f8e05791450bc585f80b98a9f367f980d71bc3ba6fc60d35bc5c4507efd62dfb8603ae658787b5d717c66193c9579c4419a8c6d98f40a664837c1a4680fe7babe174fae06191c8a0c8e1a0bdc56d55c680ef3f8a6f0082663c755a50494a3383f85b0fa3cbca7dbb909adfadce9039860b82917c365e3fdcd4d515613fdc3884406bd0e08a466df1e6bee9a06ffe5547f62d51d80800a613d20f07a9841a0867546109aa0081e21fa0a832b9a41c104 chunk_7 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((7 <<< 12) ||| idx12)) (evalSliceS ((7 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([156, 457, 529, 532, 759, 1654, 2122, 2127, 2610, 3281, 3770, 3849, 3858, 4003] : List Nat) := by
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

private theorem baseQ_eq_8 : evalListXor B_OUTER.reverse 8 0 = 0x1fec300000 := by decide
private theorem baseS_eq_8 : evalListXor S_OUTER.reverse 8 0 = 0x3e3849496e935fab9595c5399629354c56b9b54da7a380aa3bae9912d9b0d8304745e559bcea85225a928f7b0de6b6d88bff205cb15c0684394e60ead00879406e1fbfd4d6e460fe60bfa34fee30d3d22d88a7798461fb72391796a934e5d8d807e76c08cb17b337ca15e5886a3fd97a75ba68c483526b1f2d6749f8ba0aadb403b769f521080619009aa1bfad7bd27f178e6c99530c8c805f86dbb00403319c6a788a68969f5e17d4f795058434c0b642fe51473ea75f3293a873cb8092505c459ffab09414cc584afadf57f7b79ad9549b3cea5ce51a0baff1ec30a716d0005d404008e19214207afd67d41e61e1125dcfc4dcc1100460c8753cc100410010 := by decide
private theorem chunk_8_0 : checkChunk [256, 315, 446, 712, 981, 1326, 1870, 1960, 1995, 2109, 2142, 2429, 3269, 3411, 3502, 3571, 3627, 3992, 4046, 4051] S_INNER_10 0 0x3e3849496e935fab9595c5399629354c56b9b54da7a380aa3bae9912d9b0d8304745e559bcea85225a928f7b0de6b6d88bff205cb15c0684394e60ead00879406e1fbfd4d6e460fe60bfa34fee30d3d22d88a7798461fb72391796a934e5d8d807e76c08cb17b337ca15e5886a3fd97a75ba68c483526b1f2d6749f8ba0aadb403b769f521080619009aa1bfad7bd27f178e6c99530c8c805f86dbb00403319c6a788a68969f5e17d4f795058434c0b642fe51473ea75f3293a873cb8092505c459ffab09414cc584afadf57f7b79ad9549b3cea5ce51a0baff1ec30a716d0005d404008e19214207afd67d41e61e1125dcfc4dcc1100460c8753cc100410010 = true := by decide
private theorem chunk_8_1 : checkChunk [256, 315, 446, 712, 981, 1326, 1870, 1960, 1995, 2109, 2142, 2429, 3269, 3411, 3502, 3571, 3627, 3992, 4046, 4051] S_INNER_10 1 0x524ab0a45e6651cf8cff4cf33d02ffc3b9402fe80a867658b2f723d26b41717065420e85e6e93f94183fe9e352bb9aa5da5ad891f2d6089bec1316f331cba6c87d987aa983e9fd84556d333401a0435f717ceb2e7ba4cc1df3c038e8d43afddc2e806876d4680b1413fd4f693f4a807ac86fe4a3294a38d7d39e2059cb7e53c877032fef49eff1cfd77745ade823ee34bd17178035fa146c24c860e8483435d823fc0f50fbe2cd5357c58ed53798690059a291dc10546bf3bc89fa22f86f545857b5d097d76859718605c75361fe489a0564cff97c40405894060ab871dd119857e19625c1700060955d37c50841a1167f538451c11a1460385f8f8110414094 = true := by decide
private theorem chunk_8_2 : checkChunk [256, 315, 446, 712, 981, 1326, 1870, 1960, 1995, 2109, 2142, 2429, 3269, 3411, 3502, 3571, 3627, 3992, 4046, 4051] S_INNER_10 2 0x7eee041725867661ce783b8191c08d1381b89d8642f419a8f83920eab011ad2004359d069bf939477f376a4691bc3e84401156116a8f96e37437fa3873bddcb86730589606f4b843a5fa9441dc7852081487562e7c371f70e0978052835c0a2c717d5e8c1d1ffed7df72d3c89aaee7ad081d0f84fd168252928899d1955cae101bffaf6f069d7291feb74a0d860ca9963d180f1d66043a22102e3d9b1c02109c20eecace648ec965ae508144c3826930fe3d75fc123e9258260b464aac36321070b8c0885305bf21d980964455fb9026519ad09e192d240996560e103091086c78f4eb43e0f008414458c0a8024020185a4b3c86c00a08211af808290640c108 = true := by decide
private theorem chunk_8_3 : checkChunk [256, 315, 446, 712, 981, 1326, 1870, 1960, 1995, 2109, 2142, 2429, 3269, 3411, 3502, 3571, 3627, 3992, 4046, 4051] S_INNER_10 3 0x129cfdfa15737805d712b24b3aeb479c6e410723efd1ef5a71609a2a02e00460263276dac1fa83f13d9a0cdecee112f911b4aedc290598fca16a8c21927e033074b79deb53f925399028043a33e8c28548731a7983f2281f2a402e1363832f28581a5af2026046f4069a7929cfdbbeadb5c883e3570ed19a6c71f070e428506c6f4be9756e7a8547295aae1fc35495dd9781740400f2a2ce6b6086c3503514d8696a4ff609f35a212d629a94702ec086e561b5673ccda699092acfa3d4cb36146292eaaf10792a08157f8e40c3b242650065238d39887e5aada1e898e65ac9f472553d6ec0121c01abf890b91460601c78d77c0bc0001821ead2bb691640818c = true := by decide
theorem chunk_8 : checkChunk [256, 315, 446, 712, 981, 1326, 1870, 1960, 1995, 2109, 2142, 2429, 3269, 3411, 3502, 3571, 3627, 3992, 4046, 4051] S_INNER 0 0x3e3849496e935fab9595c5399629354c56b9b54da7a380aa3bae9912d9b0d8304745e559bcea85225a928f7b0de6b6d88bff205cb15c0684394e60ead00879406e1fbfd4d6e460fe60bfa34fee30d3d22d88a7798461fb72391796a934e5d8d807e76c08cb17b337ca15e5886a3fd97a75ba68c483526b1f2d6749f8ba0aadb403b769f521080619009aa1bfad7bd27f178e6c99530c8c805f86dbb00403319c6a788a68969f5e17d4f795058434c0b642fe51473ea75f3293a873cb8092505c459ffab09414cc584afadf57f7b79ad9549b3cea5ce51a0baff1ec30a716d0005d404008e19214207afd67d41e61e1125dcfc4dcc1100460c8753cc100410010 = true := by
  have hx0 : (0x3e3849496e935fab9595c5399629354c56b9b54da7a380aa3bae9912d9b0d8304745e559bcea85225a928f7b0de6b6d88bff205cb15c0684394e60ead00879406e1fbfd4d6e460fe60bfa34fee30d3d22d88a7798461fb72391796a934e5d8d807e76c08cb17b337ca15e5886a3fd97a75ba68c483526b1f2d6749f8ba0aadb403b769f521080619009aa1bfad7bd27f178e6c99530c8c805f86dbb00403319c6a788a68969f5e17d4f795058434c0b642fe51473ea75f3293a873cb8092505c459ffab09414cc584afadf57f7b79ad9549b3cea5ce51a0baff1ec30a716d0005d404008e19214207afd67d41e61e1125dcfc4dcc1100460c8753cc100410010 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x7eee041725867661ce783b8191c08d1381b89d8642f419a8f83920eab011ad2004359d069bf939477f376a4691bc3e84401156116a8f96e37437fa3873bddcb86730589606f4b843a5fa9441dc7852081487562e7c371f70e0978052835c0a2c717d5e8c1d1ffed7df72d3c89aaee7ad081d0f84fd168252928899d1955cae101bffaf6f069d7291feb74a0d860ca9963d180f1d66043a22102e3d9b1c02109c20eecace648ec965ae508144c3826930fe3d75fc123e9258260b464aac36321070b8c0885305bf21d980964455fb9026519ad09e192d240996560e103091086c78f4eb43e0f008414458c0a8024020185a4b3c86c00a08211af808290640c108 := by decide
  have hx1 : (0x3e3849496e935fab9595c5399629354c56b9b54da7a380aa3bae9912d9b0d8304745e559bcea85225a928f7b0de6b6d88bff205cb15c0684394e60ead00879406e1fbfd4d6e460fe60bfa34fee30d3d22d88a7798461fb72391796a934e5d8d807e76c08cb17b337ca15e5886a3fd97a75ba68c483526b1f2d6749f8ba0aadb403b769f521080619009aa1bfad7bd27f178e6c99530c8c805f86dbb00403319c6a788a68969f5e17d4f795058434c0b642fe51473ea75f3293a873cb8092505c459ffab09414cc584afadf57f7b79ad9549b3cea5ce51a0baff1ec30a716d0005d404008e19214207afd67d41e61e1125dcfc4dcc1100460c8753cc100410010 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x524ab0a45e6651cf8cff4cf33d02ffc3b9402fe80a867658b2f723d26b41717065420e85e6e93f94183fe9e352bb9aa5da5ad891f2d6089bec1316f331cba6c87d987aa983e9fd84556d333401a0435f717ceb2e7ba4cc1df3c038e8d43afddc2e806876d4680b1413fd4f693f4a807ac86fe4a3294a38d7d39e2059cb7e53c877032fef49eff1cfd77745ade823ee34bd17178035fa146c24c860e8483435d823fc0f50fbe2cd5357c58ed53798690059a291dc10546bf3bc89fa22f86f545857b5d097d76859718605c75361fe489a0564cff97c40405894060ab871dd119857e19625c1700060955d37c50841a1167f538451c11a1460385f8f8110414094 := by decide
  have hx2 : (0x7eee041725867661ce783b8191c08d1381b89d8642f419a8f83920eab011ad2004359d069bf939477f376a4691bc3e84401156116a8f96e37437fa3873bddcb86730589606f4b843a5fa9441dc7852081487562e7c371f70e0978052835c0a2c717d5e8c1d1ffed7df72d3c89aaee7ad081d0f84fd168252928899d1955cae101bffaf6f069d7291feb74a0d860ca9963d180f1d66043a22102e3d9b1c02109c20eecace648ec965ae508144c3826930fe3d75fc123e9258260b464aac36321070b8c0885305bf21d980964455fb9026519ad09e192d240996560e103091086c78f4eb43e0f008414458c0a8024020185a4b3c86c00a08211af808290640c108 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x129cfdfa15737805d712b24b3aeb479c6e410723efd1ef5a71609a2a02e00460263276dac1fa83f13d9a0cdecee112f911b4aedc290598fca16a8c21927e033074b79deb53f925399028043a33e8c28548731a7983f2281f2a402e1363832f28581a5af2026046f4069a7929cfdbbeadb5c883e3570ed19a6c71f070e428506c6f4be9756e7a8547295aae1fc35495dd9781740400f2a2ce6b6086c3503514d8696a4ff609f35a212d629a94702ec086e561b5673ccda699092acfa3d4cb36146292eaaf10792a08157f8e40c3b242650065238d39887e5aada1e898e65ac9f472553d6ec0121c01abf890b91460601c78d77c0bc0001821ead2bb691640818c := by decide
  have h01 : checkChunk [256, 315, 446, 712, 981, 1326, 1870, 1960, 1995, 2109, 2142, 2429, 3269, 3411, 3502, 3571, 3627, 3992, 4046, 4051] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x3e3849496e935fab9595c5399629354c56b9b54da7a380aa3bae9912d9b0d8304745e559bcea85225a928f7b0de6b6d88bff205cb15c0684394e60ead00879406e1fbfd4d6e460fe60bfa34fee30d3d22d88a7798461fb72391796a934e5d8d807e76c08cb17b337ca15e5886a3fd97a75ba68c483526b1f2d6749f8ba0aadb403b769f521080619009aa1bfad7bd27f178e6c99530c8c805f86dbb00403319c6a788a68969f5e17d4f795058434c0b642fe51473ea75f3293a873cb8092505c459ffab09414cc584afadf57f7b79ad9549b3cea5ce51a0baff1ec30a716d0005d404008e19214207afd67d41e61e1125dcfc4dcc1100460c8753cc100410010 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_8_0, by rw [hx1]; exact chunk_8_1⟩
  have h23 : checkChunk [256, 315, 446, 712, 981, 1326, 1870, 1960, 1995, 2109, 2142, 2429, 3269, 3411, 3502, 3571, 3627, 3992, 4046, 4051] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x7eee041725867661ce783b8191c08d1381b89d8642f419a8f83920eab011ad2004359d069bf939477f376a4691bc3e84401156116a8f96e37437fa3873bddcb86730589606f4b843a5fa9441dc7852081487562e7c371f70e0978052835c0a2c717d5e8c1d1ffed7df72d3c89aaee7ad081d0f84fd168252928899d1955cae101bffaf6f069d7291feb74a0d860ca9963d180f1d66043a22102e3d9b1c02109c20eecace648ec965ae508144c3826930fe3d75fc123e9258260b464aac36321070b8c0885305bf21d980964455fb9026519ad09e192d240996560e103091086c78f4eb43e0f008414458c0a8024020185a4b3c86c00a08211af808290640c108 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_8_2, by rw [hx2]; exact chunk_8_3⟩
  change checkChunk [256, 315, 446, 712, 981, 1326, 1870, 1960, 1995, 2109, 2142, 2429, 3269, 3411, 3502, 3571, 3627, 3992, 4046, 4051] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x3e3849496e935fab9595c5399629354c56b9b54da7a380aa3bae9912d9b0d8304745e559bcea85225a928f7b0de6b6d88bff205cb15c0684394e60ead00879406e1fbfd4d6e460fe60bfa34fee30d3d22d88a7798461fb72391796a934e5d8d807e76c08cb17b337ca15e5886a3fd97a75ba68c483526b1f2d6749f8ba0aadb403b769f521080619009aa1bfad7bd27f178e6c99530c8c805f86dbb00403319c6a788a68969f5e17d4f795058434c0b642fe51473ea75f3293a873cb8092505c459ffab09414cc584afadf57f7b79ad9549b3cea5ce51a0baff1ec30a716d0005d404008e19214207afd67d41e61e1125dcfc4dcc1100460c8753cc100410010 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_8_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (256, 0x15fe770408, [0, 6, 12, 29, 63, 30, 13, 26, 25, 34, 72, 62], [0, 6, 12, 29, 63, 30, 13, 47, 27, 22, 62, 54], [0, 6, 12, 73, 13, 22, 25, 61, 62]),
  (315, 0x1ae9791dc8, [0, 3, 5, 22, 39, 6, 61, 41, 15, 68, 53, 38], [0, 3, 5, 22, 39, 6, 61, 41, 15, 68, 53, 38], [0, 3, 5, 22, 39, 6, 61, 41, 15, 68, 53, 38]),
  (446, 0x93a6bd0fd8, [0, 2, 5, 71, 6, 30, 48, 63], [0, 2, 5, 71, 6, 30, 48, 63], [0, 2, 5, 71, 6, 30, 48, 63]),
  (712, 0xa1357c0134, [0, 1, 6, 29, 7, 32, 34, 51, 17, 68], [0, 1, 6, 29, 7, 35, 68, 34, 17, 51], [0, 1, 6, 29, 7, 16, 43, 25, 34, 32, 51, 58]),
  (981, 0x33195416bc, [0, 2, 4, 9, 73, 20, 67, 7, 14], [0, 2, 4, 9, 73, 20, 67, 7, 14], [0, 2, 4, 9, 73, 20, 67, 7, 14]),
  (1326, 0x160f1d0b4a, [0, 4, 6, 34, 51, 68, 17], [0, 4, 6, 34, 51, 68, 17], [0, 4, 6, 34, 51, 68, 17]),
  (1870, 0x74f9310b2e, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (1960, 0x144991015e, [0, 1, 3, 35, 69, 5, 7, 73, 9, 63, 12], [0, 1, 3, 35, 69, 5, 7, 73, 9, 63, 12], [0, 1, 3, 35, 69, 5, 7, 73, 9, 63, 12]),
  (1995, 0xfdb6f5193e, [0, 3, 4, 18, 41, 61, 33], [0, 3, 4, 18, 41, 61, 33], [0, 3, 4, 18, 41, 61, 33]),
  (2109, 0x44c75a13c1, [0, 5, 6, 14, 78, 7, 9, 20, 67], [0, 5, 6, 14, 78, 7, 9, 20, 67], [0, 5, 6, 14, 78, 7, 9, 20, 67]),
  (2142, 0xad383e0ba1, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (2429, 0xf31fd517e9, [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58]),
  (3269, 0xead85b1633, [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14]),
  (3411, 0xf0eebf18ab, [0, 6, 7, 37, 36, 55, 80, 56, 9, 18, 23, 61, 41, 17], [0, 6, 7, 37, 36, 13, 56, 9, 18, 33, 61, 20], [0, 6, 7, 37, 36, 55, 9, 63, 18, 33, 41, 61]),
  (3502, 0xc35a140b5b, [0, 4, 6, 34, 51, 68, 17], [0, 4, 6, 34, 51, 68, 17], [0, 4, 6, 34, 51, 68, 17]),
  (3571, 0xe6aeb318fb, [0, 1, 2, 31, 5, 41, 18, 33, 61], [0, 1, 2, 31, 5, 41, 18, 33, 61], [0, 1, 2, 31, 5, 41, 18, 33, 61]),
  (3627, 0xc328761d47, [0, 1, 2, 50, 5, 71, 16, 35, 52, 84, 80], [0, 1, 2, 50, 5, 71, 16, 35, 52, 84, 80], [0, 1, 2, 50, 5, 71, 16, 35, 52, 84, 80]),
  (3992, 0x46115a019f, [0, 2, 5, 42, 6, 10, 32, 36, 64, 82, 66], [0, 2, 5, 42, 6, 10, 32, 36, 66, 82], [0, 2, 5, 42, 6, 10, 32, 36, 66, 82]),
  (4046, 0xa1ac380b3f, [0, 1, 2, 50, 4, 62, 38, 24, 6, 26, 30, 16], [0, 1, 2, 50, 4, 62, 38, 24, 6, 26, 30, 16], [0, 1, 2, 50, 4, 62, 38, 24, 6, 26, 30, 16]),
  (4051, 0x39925718bf, [0, 6, 10, 18, 33, 61, 41], [0, 6, 10, 18, 33, 61, 41], [0, 6, 10, 18, 33, 61, 41]),
]
private theorem chunk_8_hits_killed :
    ([256, 315, 446, 712, 981, 1326, 1870, 1960, 1995, 2109, 2142, 2429, 3269, 3411, 3502, 3571, 3627, 3992, 4046, 4051]).all (fun idx12 =>
      chunk_8_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x1fec300000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((8 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x1fec300000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 8 = 8 from rfl, baseQ_eq_8]
  have hseq : evalSliceS ((8 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x3e3849496e935fab9595c5399629354c56b9b54da7a380aa3bae9912d9b0d8304745e559bcea85225a928f7b0de6b6d88bff205cb15c0684394e60ead00879406e1fbfd4d6e460fe60bfa34fee30d3d22d88a7798461fb72391796a934e5d8d807e76c08cb17b337ca15e5886a3fd97a75ba68c483526b1f2d6749f8ba0aadb403b769f521080619009aa1bfad7bd27f178e6c99530c8c805f86dbb00403319c6a788a68969f5e17d4f795058434c0b642fe51473ea75f3293a873cb8092505c459ffab09414cc584afadf57f7b79ad9549b3cea5ce51a0baff1ec30a716d0005d404008e19214207afd67d41e61e1125dcfc4dcc1100460c8753cc100410010 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 8 = 8 from rfl, baseS_eq_8]
  have hcc := checkChunk_spec [256, 315, 446, 712, 981, 1326, 1870, 1960, 1995, 2109, 2142, 2429, 3269, 3411, 3502, 3571, 3627, 3992, 4046, 4051] S_INNER 0 0x3e3849496e935fab9595c5399629354c56b9b54da7a380aa3bae9912d9b0d8304745e559bcea85225a928f7b0de6b6d88bff205cb15c0684394e60ead00879406e1fbfd4d6e460fe60bfa34fee30d3d22d88a7798461fb72391796a934e5d8d807e76c08cb17b337ca15e5886a3fd97a75ba68c483526b1f2d6749f8ba0aadb403b769f521080619009aa1bfad7bd27f178e6c99530c8c805f86dbb00403319c6a788a68969f5e17d4f795058434c0b642fe51473ea75f3293a873cb8092505c459ffab09414cc584afadf57f7b79ad9549b3cea5ce51a0baff1ec30a716d0005d404008e19214207afd67d41e61e1125dcfc4dcc1100460c8753cc100410010 chunk_8 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((8 <<< 12) ||| idx12)) (evalSliceS ((8 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([256, 315, 446, 712, 981, 1326, 1870, 1960, 1995, 2109, 2142, 2429, 3269, 3411, 3502, 3571, 3627, 3992, 4046, 4051] : List Nat) := by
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

private theorem baseQ_eq_9 : evalListXor B_OUTER.reverse 9 0 = 0x75e5592000 := by decide
private theorem baseS_eq_9 : evalListXor S_OUTER.reverse 9 0 = 0x181a2522157401f7fd671faa2220521812003a716fc5e7122bb1ac5a01e008642831824222e00141698800483c0108cd0019da8471d49c740168395b473b9b4006b0252922f4adb8ea10054113c5032524009951e12b208f457c0f21587e8ddc5524bc8179652aa770e702193584088fa1902ae5bd24c3010042e99a383baf843459a300146961bf2f28eb1be9761e2384894a3732bb88c7360c7b8b1160f08840fab8de50fcdd47f5278631c1820f3ce10fc40684f2a0c9822bb9c02c5e31883028c38e0064dd58154dad7f8281f38f719f651343cfc67e0c3dee5274a8600802a55261207000217ba86dd41e20c084028d419e20921401d0a8090000004084 := by decide
private theorem chunk_9_0 : checkChunk [43, 285, 382, 886, 1110, 1237, 1509, 2515, 2805, 2853, 3011, 3408, 3456, 3694, 3899, 4093] S_INNER_10 0 0x181a2522157401f7fd671faa2220521812003a716fc5e7122bb1ac5a01e008642831824222e00141698800483c0108cd0019da8471d49c740168395b473b9b4006b0252922f4adb8ea10054113c5032524009951e12b208f457c0f21587e8ddc5524bc8179652aa770e702193584088fa1902ae5bd24c3010042e99a383baf843459a300146961bf2f28eb1be9761e2384894a3732bb88c7360c7b8b1160f08840fab8de50fcdd47f5278631c1820f3ce10fc40684f2a0c9822bb9c02c5e31883028c38e0064dd58154dad7f8281f38f719f651343cfc67e0c3dee5274a8600802a55261207000217ba86dd41e20c084028d419e20921401d0a8090000004084 = true := by decide
private theorem chunk_9_1 : checkChunk [43, 285, 382, 886, 1110, 1237, 1509, 2515, 2805, 2853, 3011, 3408, 3456, 3694, 3899, 4093] S_INNER_10 1 0x7468dccf25810f93e40d9660890b9897fdf9a0d4c2e011e0a2e8169ab311a1240a36699e78e3bbf72b2566d0635c24b051bc2249325e926bd4354f42a6f844c81537e05477f930c2dfc2953afc5593a878f4d5061eee17e08faba160b8a1a8d87c43b8ff661a9284a90fa8f860f1518f1c45a682173c90c9febb803b494f51f840ede51a7c8e9669f8c50f09ac2e22682e10312e544d102b4d42c0d35d57f4cc097e3de63d814e0376159de1722ea68afa53049daa019408ad0a302954a3358c2202e9a943184871d9b2b57b14c821cc20609600636a9c2d37ca08daa263a1900804844c0092146194083dc50800808020110113209804012082ba4010000000 = true := by decide
private theorem chunk_9_2 : checkChunk [43, 285, 382, 886, 1110, 1237, 1509, 2515, 2805, 2853, 3011, 3408, 3456, 3694, 3899, 4093] S_INNER_10 2 0x58cc687c5e61283da68ae11225c9ea47c50112ba8a927e10e82615a268417d746b41fa1d05f3bd244c2de575a05b8091cbf7acc9aa070c134c11a389e48e3eb80f9fc26bf2e475052f55324f218d82ff1d0f6806197dc48d9cfc19daefc75f2823be8e05af6d674765803459c5153658dc374da5c3602a4cbfad39b3176dac202c11659a33fc1537d10500a9c20165caae1f29b307b33e6579a49da00961d1880a6cf878a2ed4a358f8092708634a6ba5dcce0bda86b6da337888c4100fa53c4050ff9b6c775ae218637e46c20cdf970749e89670607f87c359a0c72e32fb8642711f92a21121c40450dcaa80201018e0509b9c42188184002253de80601819c = true := by decide
private theorem chunk_9_3 : checkChunk [43, 285, 382, 886, 1110, 1237, 1509, 2515, 2805, 2853, 3011, 3408, 3456, 3694, 3899, 4093] S_INNER_10 3 0x34be91916e942659bfe068d88ee220c82af8881f27b788e2617faf62dab0d434494611c15ff007920e8083edff06acec9a525404e98d020c994cd590054de1301c180716a7e9e87f1a87a234ce1d127241fb2451e6b8f3e2562bb79b0f187a2c0ad98a7bb012df64bc689eb890606f5861e2c1c269787984415450126619525c58a523805b1be2e106e8e4bb87595981048652aa6145a68902ea26f84556d5cc43e87d40cf90d9710cb289a035980f0c469020268698596218a905a8780757c01725d39184093b084ac8fc68b6842b3325617a7426a2a22f0e6deafa35e479fc2db02f0701f00800aaad9ab91421418a2795f94921820840f20f8ea81601c118 = true := by decide
theorem chunk_9 : checkChunk [43, 285, 382, 886, 1110, 1237, 1509, 2515, 2805, 2853, 3011, 3408, 3456, 3694, 3899, 4093] S_INNER 0 0x181a2522157401f7fd671faa2220521812003a716fc5e7122bb1ac5a01e008642831824222e00141698800483c0108cd0019da8471d49c740168395b473b9b4006b0252922f4adb8ea10054113c5032524009951e12b208f457c0f21587e8ddc5524bc8179652aa770e702193584088fa1902ae5bd24c3010042e99a383baf843459a300146961bf2f28eb1be9761e2384894a3732bb88c7360c7b8b1160f08840fab8de50fcdd47f5278631c1820f3ce10fc40684f2a0c9822bb9c02c5e31883028c38e0064dd58154dad7f8281f38f719f651343cfc67e0c3dee5274a8600802a55261207000217ba86dd41e20c084028d419e20921401d0a8090000004084 = true := by
  have hx0 : (0x181a2522157401f7fd671faa2220521812003a716fc5e7122bb1ac5a01e008642831824222e00141698800483c0108cd0019da8471d49c740168395b473b9b4006b0252922f4adb8ea10054113c5032524009951e12b208f457c0f21587e8ddc5524bc8179652aa770e702193584088fa1902ae5bd24c3010042e99a383baf843459a300146961bf2f28eb1be9761e2384894a3732bb88c7360c7b8b1160f08840fab8de50fcdd47f5278631c1820f3ce10fc40684f2a0c9822bb9c02c5e31883028c38e0064dd58154dad7f8281f38f719f651343cfc67e0c3dee5274a8600802a55261207000217ba86dd41e20c084028d419e20921401d0a8090000004084 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x58cc687c5e61283da68ae11225c9ea47c50112ba8a927e10e82615a268417d746b41fa1d05f3bd244c2de575a05b8091cbf7acc9aa070c134c11a389e48e3eb80f9fc26bf2e475052f55324f218d82ff1d0f6806197dc48d9cfc19daefc75f2823be8e05af6d674765803459c5153658dc374da5c3602a4cbfad39b3176dac202c11659a33fc1537d10500a9c20165caae1f29b307b33e6579a49da00961d1880a6cf878a2ed4a358f8092708634a6ba5dcce0bda86b6da337888c4100fa53c4050ff9b6c775ae218637e46c20cdf970749e89670607f87c359a0c72e32fb8642711f92a21121c40450dcaa80201018e0509b9c42188184002253de80601819c := by decide
  have hx1 : (0x181a2522157401f7fd671faa2220521812003a716fc5e7122bb1ac5a01e008642831824222e00141698800483c0108cd0019da8471d49c740168395b473b9b4006b0252922f4adb8ea10054113c5032524009951e12b208f457c0f21587e8ddc5524bc8179652aa770e702193584088fa1902ae5bd24c3010042e99a383baf843459a300146961bf2f28eb1be9761e2384894a3732bb88c7360c7b8b1160f08840fab8de50fcdd47f5278631c1820f3ce10fc40684f2a0c9822bb9c02c5e31883028c38e0064dd58154dad7f8281f38f719f651343cfc67e0c3dee5274a8600802a55261207000217ba86dd41e20c084028d419e20921401d0a8090000004084 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x7468dccf25810f93e40d9660890b9897fdf9a0d4c2e011e0a2e8169ab311a1240a36699e78e3bbf72b2566d0635c24b051bc2249325e926bd4354f42a6f844c81537e05477f930c2dfc2953afc5593a878f4d5061eee17e08faba160b8a1a8d87c43b8ff661a9284a90fa8f860f1518f1c45a682173c90c9febb803b494f51f840ede51a7c8e9669f8c50f09ac2e22682e10312e544d102b4d42c0d35d57f4cc097e3de63d814e0376159de1722ea68afa53049daa019408ad0a302954a3358c2202e9a943184871d9b2b57b14c821cc20609600636a9c2d37ca08daa263a1900804844c0092146194083dc50800808020110113209804012082ba4010000000 := by decide
  have hx2 : (0x58cc687c5e61283da68ae11225c9ea47c50112ba8a927e10e82615a268417d746b41fa1d05f3bd244c2de575a05b8091cbf7acc9aa070c134c11a389e48e3eb80f9fc26bf2e475052f55324f218d82ff1d0f6806197dc48d9cfc19daefc75f2823be8e05af6d674765803459c5153658dc374da5c3602a4cbfad39b3176dac202c11659a33fc1537d10500a9c20165caae1f29b307b33e6579a49da00961d1880a6cf878a2ed4a358f8092708634a6ba5dcce0bda86b6da337888c4100fa53c4050ff9b6c775ae218637e46c20cdf970749e89670607f87c359a0c72e32fb8642711f92a21121c40450dcaa80201018e0509b9c42188184002253de80601819c ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x34be91916e942659bfe068d88ee220c82af8881f27b788e2617faf62dab0d434494611c15ff007920e8083edff06acec9a525404e98d020c994cd590054de1301c180716a7e9e87f1a87a234ce1d127241fb2451e6b8f3e2562bb79b0f187a2c0ad98a7bb012df64bc689eb890606f5861e2c1c269787984415450126619525c58a523805b1be2e106e8e4bb87595981048652aa6145a68902ea26f84556d5cc43e87d40cf90d9710cb289a035980f0c469020268698596218a905a8780757c01725d39184093b084ac8fc68b6842b3325617a7426a2a22f0e6deafa35e479fc2db02f0701f00800aaad9ab91421418a2795f94921820840f20f8ea81601c118 := by decide
  have h01 : checkChunk [43, 285, 382, 886, 1110, 1237, 1509, 2515, 2805, 2853, 3011, 3408, 3456, 3694, 3899, 4093] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x181a2522157401f7fd671faa2220521812003a716fc5e7122bb1ac5a01e008642831824222e00141698800483c0108cd0019da8471d49c740168395b473b9b4006b0252922f4adb8ea10054113c5032524009951e12b208f457c0f21587e8ddc5524bc8179652aa770e702193584088fa1902ae5bd24c3010042e99a383baf843459a300146961bf2f28eb1be9761e2384894a3732bb88c7360c7b8b1160f08840fab8de50fcdd47f5278631c1820f3ce10fc40684f2a0c9822bb9c02c5e31883028c38e0064dd58154dad7f8281f38f719f651343cfc67e0c3dee5274a8600802a55261207000217ba86dd41e20c084028d419e20921401d0a8090000004084 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_9_0, by rw [hx1]; exact chunk_9_1⟩
  have h23 : checkChunk [43, 285, 382, 886, 1110, 1237, 1509, 2515, 2805, 2853, 3011, 3408, 3456, 3694, 3899, 4093] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x58cc687c5e61283da68ae11225c9ea47c50112ba8a927e10e82615a268417d746b41fa1d05f3bd244c2de575a05b8091cbf7acc9aa070c134c11a389e48e3eb80f9fc26bf2e475052f55324f218d82ff1d0f6806197dc48d9cfc19daefc75f2823be8e05af6d674765803459c5153658dc374da5c3602a4cbfad39b3176dac202c11659a33fc1537d10500a9c20165caae1f29b307b33e6579a49da00961d1880a6cf878a2ed4a358f8092708634a6ba5dcce0bda86b6da337888c4100fa53c4050ff9b6c775ae218637e46c20cdf970749e89670607f87c359a0c72e32fb8642711f92a21121c40450dcaa80201018e0509b9c42188184002253de80601819c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_9_2, by rw [hx2]; exact chunk_9_3⟩
  change checkChunk [43, 285, 382, 886, 1110, 1237, 1509, 2515, 2805, 2853, 3011, 3408, 3456, 3694, 3899, 4093] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x181a2522157401f7fd671faa2220521812003a716fc5e7122bb1ac5a01e008642831824222e00141698800483c0108cd0019da8471d49c740168395b473b9b4006b0252922f4adb8ea10054113c5032524009951e12b208f457c0f21587e8ddc5524bc8179652aa770e702193584088fa1902ae5bd24c3010042e99a383baf843459a300146961bf2f28eb1be9761e2384894a3732bb88c7360c7b8b1160f08840fab8de50fcdd47f5278631c1820f3ce10fc40684f2a0c9822bb9c02c5e31883028c38e0064dd58154dad7f8281f38f719f651343cfc67e0c3dee5274a8600802a55261207000217ba86dd41e20c084028d419e20921401d0a8090000004084 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_9_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (43, 0xebbf993940, [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14]),
  (285, 0xe7c9713788, [0, 3, 5, 9, 73, 16, 31, 58, 81, 19], [0, 3, 5, 9, 73, 16, 31, 58, 81, 19], [0, 3, 5, 9, 73, 16, 31, 58, 81, 19]),
  (382, 0xe36152fe8, [0, 1, 3, 35, 69, 5, 37, 64, 68, 78, 14], [0, 1, 3, 35, 69, 5, 37, 64, 68, 78, 14], [0, 1, 3, 35, 69, 5, 37, 64, 68, 78, 14]),
  (886, 0x4776982eec, [0, 5, 6, 14, 78, 21, 45, 40, 62, 82, 24, 30, 35, 22], [0, 5, 6, 14, 78, 21, 45, 79, 22, 70, 24, 35, 75], [0, 5, 6, 14, 78, 21, 45, 22, 62, 24, 58, 82, 35, 28]),
  (1110, 0xccef5c2ea2, [0, 2, 5, 42, 12, 75, 6, 23, 9, 35, 44], [0, 2, 5, 42, 12, 75, 6, 23, 9, 35, 44], [0, 2, 5, 42, 12, 75, 6, 23, 9, 25, 35, 44]),
  (1237, 0x8e9afc36b2, [0, 4, 6, 34, 68, 54, 7, 22, 29, 60, 33, 69, 24], [0, 4, 6, 50, 7, 16, 84, 24, 38, 60, 69, 48, 33], [0, 4, 6, 34, 68, 54, 7, 45, 38, 69, 16, 66]),
  (1509, 0x49d670327a, [0, 1, 2, 22, 5, 41, 18, 56, 14, 68, 64, 78], [0, 1, 2, 22, 5, 41, 18, 68, 56, 14, 17, 64, 20], [0, 1, 2, 64, 5, 14, 68, 78]),
  (2515, 0x8e03b83cb9, [0, 2, 6, 36, 52, 55, 7], [0, 2, 6, 36, 52, 55, 7], [0, 2, 6, 36, 52, 55, 7]),
  (2805, 0x90177f32f5, [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78]),
  (2853, 0xfcd137364d, [0, 1, 4, 8, 18, 33, 69, 35, 52], [0, 1, 4, 8, 18, 33, 69, 35, 52], [0, 1, 4, 8, 18, 33, 69, 35, 52]),
  (3011, 0x9c61973c3d, [0, 2, 5, 41, 18, 24, 75, 7, 58], [0, 2, 5, 41, 18, 24, 75, 7, 58], [0, 2, 5, 41, 18, 24, 75, 7, 58]),
  (3408, 0x92c17f20ab, [0, 5, 6, 14, 78, 15, 74, 23, 70, 11, 48, 79, 24, 17], [0, 5, 6, 14, 78, 15, 74, 23, 70, 11, 48, 79, 44, 17], [0, 5, 6, 14, 78, 15, 74, 23, 70, 11, 48, 66, 44, 24]),
  (3456, 0xf41570201b, [0, 4, 6, 34, 9, 15, 13, 44, 48, 69, 70, 10, 25], [0, 4, 6, 34, 9, 15, 13, 44, 16, 58, 37, 48, 70], [0, 4, 6, 50, 68, 58, 9, 15, 37, 48, 16, 70]),
  (3694, 0xd7f71a2f67, [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78]),
  (3899, 0x327e9639cf, [0, 1, 3, 18, 26, 35, 40, 49, 28, 4], [0, 1, 3, 18, 26, 35, 40, 49, 28, 4], [0, 1, 3, 18, 26, 35, 40, 49, 28, 4]),
  (4093, 0xedd3333ff, [0, 6, 7, 36, 19, 70, 9, 20, 43, 26, 50, 25], [0, 6, 7, 36, 9, 20, 18, 26, 43, 83, 50, 68], [0, 6, 7, 36, 19, 70, 9, 18, 20, 83, 48, 50]),
]
private theorem chunk_9_hits_killed :
    ([43, 285, 382, 886, 1110, 1237, 1509, 2515, 2805, 2853, 3011, 3408, 3456, 3694, 3899, 4093]).all (fun idx12 =>
      chunk_9_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x75e5592000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((9 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x75e5592000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 9 = 9 from rfl, baseQ_eq_9]
  have hseq : evalSliceS ((9 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x181a2522157401f7fd671faa2220521812003a716fc5e7122bb1ac5a01e008642831824222e00141698800483c0108cd0019da8471d49c740168395b473b9b4006b0252922f4adb8ea10054113c5032524009951e12b208f457c0f21587e8ddc5524bc8179652aa770e702193584088fa1902ae5bd24c3010042e99a383baf843459a300146961bf2f28eb1be9761e2384894a3732bb88c7360c7b8b1160f08840fab8de50fcdd47f5278631c1820f3ce10fc40684f2a0c9822bb9c02c5e31883028c38e0064dd58154dad7f8281f38f719f651343cfc67e0c3dee5274a8600802a55261207000217ba86dd41e20c084028d419e20921401d0a8090000004084 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 9 = 9 from rfl, baseS_eq_9]
  have hcc := checkChunk_spec [43, 285, 382, 886, 1110, 1237, 1509, 2515, 2805, 2853, 3011, 3408, 3456, 3694, 3899, 4093] S_INNER 0 0x181a2522157401f7fd671faa2220521812003a716fc5e7122bb1ac5a01e008642831824222e00141698800483c0108cd0019da8471d49c740168395b473b9b4006b0252922f4adb8ea10054113c5032524009951e12b208f457c0f21587e8ddc5524bc8179652aa770e702193584088fa1902ae5bd24c3010042e99a383baf843459a300146961bf2f28eb1be9761e2384894a3732bb88c7360c7b8b1160f08840fab8de50fcdd47f5278631c1820f3ce10fc40684f2a0c9822bb9c02c5e31883028c38e0064dd58154dad7f8281f38f719f651343cfc67e0c3dee5274a8600802a55261207000217ba86dd41e20c084028d419e20921401d0a8090000004084 chunk_9 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((9 <<< 12) ||| idx12)) (evalSliceS ((9 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([43, 285, 382, 886, 1110, 1237, 1509, 2515, 2805, 2853, 3011, 3408, 3456, 3694, 3899, 4093] : List Nat) := by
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

private theorem baseQ_eq_10 : evalListXor B_OUTER.reverse 10 0 = 0x4fcd544000 := by decide
private theorem baseS_eq_10 : evalListXor S_OUTER.reverse 10 0 = 0xee6848792e5b85c658f8761b61ba76ea9dadffb5c60f7b0d7ad8b807fa2b5b0012fc4c9c21ca86ef3e22f324fd524617dc37c1582a2a21b4f8b7e82c3401fe062aac9d57016102ae77236d3d38050fcd5a5d6378d5eaff8f51323a20ab7ff405d3bbd33e9f690f3aba5c1f7775efbe4206f180c4baee95cdfc7ed22158238f4747e841cb8e176ee19986a866ddef7ff970778c857530c214d0cdaa8801121184b0ac3de30f7cf74d0f555c47cb0acaec0f6b01f96ed355a338bffcbc85a425c0717103dc164e8a987b74f55f6b5b8dc642e282b68e478f92de9e460e15c58447f51556620761a40538875fe8e41c102550891d400101e615a08306b94418194 := by decide
private theorem chunk_10_0 : checkChunk [42, 44, 75, 79, 599, 785, 1012, 1105, 1176, 1748, 1855, 2462, 2924, 3026, 3415, 3689, 3906, 4025, 4058] S_INNER_10 0 0xee6848792e5b85c658f8761b61ba76ea9dadffb5c60f7b0d7ad8b807fa2b5b0012fc4c9c21ca86ef3e22f324fd524617dc37c1582a2a21b4f8b7e82c3401fe062aac9d57016102ae77236d3d38050fcd5a5d6378d5eaff8f51323a20ab7ff405d3bbd33e9f690f3aba5c1f7775efbe4206f180c4baee95cdfc7ed22158238f4747e841cb8e176ee19986a866ddef7ff970778c857530c214d0cdaa8801121184b0ac3de30f7cf74d0f555c47cb0acaec0f6b01f96ed355a338bffcbc85a425c0717103dc164e8a987b74f55f6b5b8dc642e282b68e478f92de9e460e15c58447f51556620761a40538875fe8e41c102550891d400101e615a08306b94418194 = true := by decide
private theorem chunk_10_1 : checkChunk [42, 44, 75, 79, 599, 785, 1012, 1105, 1176, 1748, 1855, 2462, 2924, 3026, 3415, 3689, 3906, 4025, 4058] S_INNER_10 1 0x62947d6aa210b6387ce50eab1d306de14623455ef14501425ef43140cd531cf023282f15981f12d8b14f49aa1088081c2c6684d8c128ac049ad6089b2283c068712d0ca8251b8d50d2a0a6a83c10c07189519a60729b98973fc48de3ea68da44745cb94df68928d0724d6b16222ba2e49dba946be1b6ba94213e848364f6c68800cac206d0068138ce758e942886cbb43d9e03d131a594cd364261f0cc26255c028e46e65d8a5c3053c74e14cf1c0518dbaa7084b81e019b1caa7622b0a74658153d3a1a82187d804b48575160fc6a9f35d1db38484122aa161e02e8379799dc75f0834b00940e00bc2825ef986181067794d159001a0e61aa22832b8441c110 = true := by decide
private theorem chunk_10_2 : checkChunk [42, 44, 75, 79, 599, 785, 1012, 1105, 1176, 1748, 1855, 2462, 2924, 3026, 3415, 3689, 3906, 4025, 4058] S_INNER_10 2 0x4e30c9d9d9f091963e6279d9b1f21f317edbf730b9376eb2143a32781603c0a0425fbc96e50f140bd647ca0fd38fac3db62d0a585971327c02f2e45060f5ba186b852e97a006c897223701dde1c8d126ecaa276075084bfa2c933559bd0e2db42ba18fb73ffedd13bec2f7b787cfc5335dc87f4c35ea001160283d0b3ad43b506c3642869f740266e7b5813446a98c16bd911b4c625bba8302a43c8398100018019c8378c2e65806aa5241853b0605287c3594a4ba74f8308628ca4ae4fe201032302a0506759bd014cd064654f9b223612fc45f2d2c46fb144e064076db80285ae5fe2d211406216d2dd28292600008528c698e010a1220888504839240408c = true := by decide
private theorem chunk_10_3 : checkChunk [42, 44, 75, 79, 599, 785, 1012, 1105, 1176, 1748, 1855, 2462, 2924, 3026, 3415, 3689, 3906, 4025, 4058] S_INNER_10 3 0x22423034e9059ff22708f0131ad9d5be91226d95141298409d6388b8a4f269e06058574abf0caebd94eaac978cd28040e788f2951afb3c63d7af9249813665907802ebeaf50b55ed17e591a60e5841abb05e6b378acd7c95e6449b185dd108b002c68bc920816530672a5d56d2ba9c33e01df32b9ff253d99ed154aa4ba0c52c1882049cf793f5b03058652603f1b05d1708605504ad226f79ea87dbd427045c48180640af9bcb4229605a5588aaac9e6769543f9487ccf1a90943a39c032414201a002245090ef9d8321e42c2b0606030d0374c0d891ca82fb9e0c8a01041b05044280001f61261828d82938440400c701029030100022078afb7c382400008 = true := by decide
theorem chunk_10 : checkChunk [42, 44, 75, 79, 599, 785, 1012, 1105, 1176, 1748, 1855, 2462, 2924, 3026, 3415, 3689, 3906, 4025, 4058] S_INNER 0 0xee6848792e5b85c658f8761b61ba76ea9dadffb5c60f7b0d7ad8b807fa2b5b0012fc4c9c21ca86ef3e22f324fd524617dc37c1582a2a21b4f8b7e82c3401fe062aac9d57016102ae77236d3d38050fcd5a5d6378d5eaff8f51323a20ab7ff405d3bbd33e9f690f3aba5c1f7775efbe4206f180c4baee95cdfc7ed22158238f4747e841cb8e176ee19986a866ddef7ff970778c857530c214d0cdaa8801121184b0ac3de30f7cf74d0f555c47cb0acaec0f6b01f96ed355a338bffcbc85a425c0717103dc164e8a987b74f55f6b5b8dc642e282b68e478f92de9e460e15c58447f51556620761a40538875fe8e41c102550891d400101e615a08306b94418194 = true := by
  have hx0 : (0xee6848792e5b85c658f8761b61ba76ea9dadffb5c60f7b0d7ad8b807fa2b5b0012fc4c9c21ca86ef3e22f324fd524617dc37c1582a2a21b4f8b7e82c3401fe062aac9d57016102ae77236d3d38050fcd5a5d6378d5eaff8f51323a20ab7ff405d3bbd33e9f690f3aba5c1f7775efbe4206f180c4baee95cdfc7ed22158238f4747e841cb8e176ee19986a866ddef7ff970778c857530c214d0cdaa8801121184b0ac3de30f7cf74d0f555c47cb0acaec0f6b01f96ed355a338bffcbc85a425c0717103dc164e8a987b74f55f6b5b8dc642e282b68e478f92de9e460e15c58447f51556620761a40538875fe8e41c102550891d400101e615a08306b94418194 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x4e30c9d9d9f091963e6279d9b1f21f317edbf730b9376eb2143a32781603c0a0425fbc96e50f140bd647ca0fd38fac3db62d0a585971327c02f2e45060f5ba186b852e97a006c897223701dde1c8d126ecaa276075084bfa2c933559bd0e2db42ba18fb73ffedd13bec2f7b787cfc5335dc87f4c35ea001160283d0b3ad43b506c3642869f740266e7b5813446a98c16bd911b4c625bba8302a43c8398100018019c8378c2e65806aa5241853b0605287c3594a4ba74f8308628ca4ae4fe201032302a0506759bd014cd064654f9b223612fc45f2d2c46fb144e064076db80285ae5fe2d211406216d2dd28292600008528c698e010a1220888504839240408c := by decide
  have hx1 : (0xee6848792e5b85c658f8761b61ba76ea9dadffb5c60f7b0d7ad8b807fa2b5b0012fc4c9c21ca86ef3e22f324fd524617dc37c1582a2a21b4f8b7e82c3401fe062aac9d57016102ae77236d3d38050fcd5a5d6378d5eaff8f51323a20ab7ff405d3bbd33e9f690f3aba5c1f7775efbe4206f180c4baee95cdfc7ed22158238f4747e841cb8e176ee19986a866ddef7ff970778c857530c214d0cdaa8801121184b0ac3de30f7cf74d0f555c47cb0acaec0f6b01f96ed355a338bffcbc85a425c0717103dc164e8a987b74f55f6b5b8dc642e282b68e478f92de9e460e15c58447f51556620761a40538875fe8e41c102550891d400101e615a08306b94418194 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x62947d6aa210b6387ce50eab1d306de14623455ef14501425ef43140cd531cf023282f15981f12d8b14f49aa1088081c2c6684d8c128ac049ad6089b2283c068712d0ca8251b8d50d2a0a6a83c10c07189519a60729b98973fc48de3ea68da44745cb94df68928d0724d6b16222ba2e49dba946be1b6ba94213e848364f6c68800cac206d0068138ce758e942886cbb43d9e03d131a594cd364261f0cc26255c028e46e65d8a5c3053c74e14cf1c0518dbaa7084b81e019b1caa7622b0a74658153d3a1a82187d804b48575160fc6a9f35d1db38484122aa161e02e8379799dc75f0834b00940e00bc2825ef986181067794d159001a0e61aa22832b8441c110 := by decide
  have hx2 : (0x4e30c9d9d9f091963e6279d9b1f21f317edbf730b9376eb2143a32781603c0a0425fbc96e50f140bd647ca0fd38fac3db62d0a585971327c02f2e45060f5ba186b852e97a006c897223701dde1c8d126ecaa276075084bfa2c933559bd0e2db42ba18fb73ffedd13bec2f7b787cfc5335dc87f4c35ea001160283d0b3ad43b506c3642869f740266e7b5813446a98c16bd911b4c625bba8302a43c8398100018019c8378c2e65806aa5241853b0605287c3594a4ba74f8308628ca4ae4fe201032302a0506759bd014cd064654f9b223612fc45f2d2c46fb144e064076db80285ae5fe2d211406216d2dd28292600008528c698e010a1220888504839240408c ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x22423034e9059ff22708f0131ad9d5be91226d95141298409d6388b8a4f269e06058574abf0caebd94eaac978cd28040e788f2951afb3c63d7af9249813665907802ebeaf50b55ed17e591a60e5841abb05e6b378acd7c95e6449b185dd108b002c68bc920816530672a5d56d2ba9c33e01df32b9ff253d99ed154aa4ba0c52c1882049cf793f5b03058652603f1b05d1708605504ad226f79ea87dbd427045c48180640af9bcb4229605a5588aaac9e6769543f9487ccf1a90943a39c032414201a002245090ef9d8321e42c2b0606030d0374c0d891ca82fb9e0c8a01041b05044280001f61261828d82938440400c701029030100022078afb7c382400008 := by decide
  have h01 : checkChunk [42, 44, 75, 79, 599, 785, 1012, 1105, 1176, 1748, 1855, 2462, 2924, 3026, 3415, 3689, 3906, 4025, 4058] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0xee6848792e5b85c658f8761b61ba76ea9dadffb5c60f7b0d7ad8b807fa2b5b0012fc4c9c21ca86ef3e22f324fd524617dc37c1582a2a21b4f8b7e82c3401fe062aac9d57016102ae77236d3d38050fcd5a5d6378d5eaff8f51323a20ab7ff405d3bbd33e9f690f3aba5c1f7775efbe4206f180c4baee95cdfc7ed22158238f4747e841cb8e176ee19986a866ddef7ff970778c857530c214d0cdaa8801121184b0ac3de30f7cf74d0f555c47cb0acaec0f6b01f96ed355a338bffcbc85a425c0717103dc164e8a987b74f55f6b5b8dc642e282b68e478f92de9e460e15c58447f51556620761a40538875fe8e41c102550891d400101e615a08306b94418194 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_10_0, by rw [hx1]; exact chunk_10_1⟩
  have h23 : checkChunk [42, 44, 75, 79, 599, 785, 1012, 1105, 1176, 1748, 1855, 2462, 2924, 3026, 3415, 3689, 3906, 4025, 4058] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x4e30c9d9d9f091963e6279d9b1f21f317edbf730b9376eb2143a32781603c0a0425fbc96e50f140bd647ca0fd38fac3db62d0a585971327c02f2e45060f5ba186b852e97a006c897223701dde1c8d126ecaa276075084bfa2c933559bd0e2db42ba18fb73ffedd13bec2f7b787cfc5335dc87f4c35ea001160283d0b3ad43b506c3642869f740266e7b5813446a98c16bd911b4c625bba8302a43c8398100018019c8378c2e65806aa5241853b0605287c3594a4ba74f8308628ca4ae4fe201032302a0506759bd014cd064654f9b223612fc45f2d2c46fb144e064076db80285ae5fe2d211406216d2dd28292600008528c698e010a1220888504839240408c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_10_2, by rw [hx2]; exact chunk_10_3⟩
  change checkChunk [42, 44, 75, 79, 599, 785, 1012, 1105, 1176, 1748, 1855, 2462, 2924, 3026, 3415, 3689, 3906, 4025, 4058] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0xee6848792e5b85c658f8761b61ba76ea9dadffb5c60f7b0d7ad8b807fa2b5b0012fc4c9c21ca86ef3e22f324fd524617dc37c1582a2a21b4f8b7e82c3401fe062aac9d57016102ae77236d3d38050fcd5a5d6378d5eaff8f51323a20ab7ff405d3bbd33e9f690f3aba5c1f7775efbe4206f180c4baee95cdfc7ed22158238f4747e841cb8e176ee19986a866ddef7ff970778c857530c214d0cdaa8801121184b0ac3de30f7cf74d0f555c47cb0acaec0f6b01f96ed355a338bffcbc85a425c0717103dc164e8a987b74f55f6b5b8dc642e282b68e478f92de9e460e15c58447f51556620761a40538875fe8e41c102550891d400101e615a08306b94418194 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_10_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (42, 0xc7975e4940, [0, 4, 6, 58, 7, 36, 66, 37, 82], [0, 4, 6, 58, 7, 36, 66, 37, 82], [0, 4, 6, 68, 17, 26, 7, 36, 81, 82, 37]),
  (44, 0xcad3a4340, [0, 1, 2, 31, 3, 73, 9, 59, 63], [0, 1, 2, 31, 3, 73, 9, 59, 63], [0, 1, 2, 31, 3, 73, 9, 59, 63]),
  (75, 0x304e595920, [0, 6, 7, 36, 9, 20, 18, 26, 43, 83, 50, 68], [0, 6, 7, 36, 19, 70, 9, 18, 20, 83, 48, 50], [0, 6, 7, 36, 19, 70, 9, 20, 43, 26, 50, 25]),
  (79, 0xe5525e5b20, [0, 3, 4, 8, 39, 5, 56, 72, 79, 47, 74], [0, 3, 4, 8, 39, 5, 56, 72, 79, 47, 74], [0, 3, 4, 8, 39, 5, 56, 72, 79, 47, 74]),
  (599, 0x3d5f1d5aa4, [0, 6, 8, 82, 66, 15, 83, 20, 29, 79], [0, 6, 8, 82, 66, 15, 83, 20, 29, 79], [0, 6, 8, 82, 66, 15, 83, 20, 29, 79]),
  (785, 0x41bdf6548c, [0, 6, 13, 28, 36, 56, 80], [0, 6, 13, 28, 36, 56, 80], [0, 6, 13, 28, 36, 56, 80]),
  (1012, 0x292bff46fc, [0, 1, 2, 50, 5, 42, 40, 17, 43, 21, 25, 12, 35], [0, 1, 2, 50, 5, 42, 12, 37, 66, 23, 25, 43], [0, 1, 2, 50, 5, 42, 40, 12, 37, 66, 43, 17]),
  (1105, 0x2bfdff54a2, [0, 4, 5, 17, 51, 50, 8, 23, 9, 13, 44], [0, 4, 5, 17, 51, 50, 8, 23, 9, 13, 44], [0, 4, 5, 17, 51, 50, 8, 23, 9, 13, 16]),
  (1176, 0xb984592, [0, 1, 3, 41, 61, 6, 11, 16, 34, 17, 51, 68], [0, 1, 3, 41, 61, 6, 27, 44, 34, 51, 68, 17], [0, 1, 3, 41, 61, 6, 16, 60, 36, 17, 34, 51]),
  (1748, 0x219dda46b6, [0, 1, 2, 50, 6, 24, 38, 17, 43, 52, 58, 19, 23], [0, 1, 2, 50, 6, 24, 38, 36, 66, 70, 43, 17], [0, 1, 2, 50, 6, 17, 57, 43, 66, 58, 25]),
  (1855, 0x424c9c5bce, [0, 4, 6, 51, 68, 58, 9, 62, 32, 48, 47, 72, 79], [0, 4, 6, 51, 68, 58, 9, 62, 79, 28, 74, 47], [0, 4, 6, 83, 9, 62, 63, 79, 28, 72, 47, 36]),
  (2462, 0x92dc4f99, [0, 1, 3, 41, 61, 6, 16, 60, 36, 17, 34, 51], [0, 1, 3, 41, 61, 6, 11, 16, 34, 17, 51, 68], [0, 1, 3, 41, 61, 6, 27, 44, 34, 51, 68, 17]),
  (2924, 0xa75c54476d, [0, 4, 6, 34, 7, 32, 36, 57, 23, 74, 40], [0, 4, 6, 50, 68, 58, 7, 32, 23, 36, 22, 40, 24], [0, 4, 6, 34, 7, 32, 36, 22, 23, 40, 57, 29]),
  (3026, 0x21049e4cbd, [0, 1, 4, 39, 30, 6, 48, 63, 71], [0, 1, 4, 39, 30, 6, 48, 63, 71], [0, 1, 4, 39, 30, 6, 48, 63, 71]),
  (3415, 0x75d3dc5aab, [0, 5, 6, 14, 78, 12, 72, 56, 27, 47, 79, 44], [0, 5, 6, 14, 78, 12, 72, 56, 27, 47, 79, 44], [0, 5, 6, 14, 78, 12, 72, 56, 27, 47, 79, 44]),
  (3689, 0x30e5b95567, [0, 1, 3, 18, 5, 6, 13, 74, 78, 36, 60, 14, 16], [0, 1, 3, 33, 61, 5, 66, 58, 40, 78, 16, 36, 60, 6], [0, 1, 3, 18, 5, 6, 45, 78, 33, 60, 16, 36, 8]),
  (3906, 0xa4ad3e482f, [0, 6, 7, 36, 52, 55], [0, 6, 7, 36, 52, 55], [0, 6, 7, 36, 52, 55]),
  (4025, 0x5c23f151df, [0, 2, 5, 71, 6, 63, 9, 59, 73], [0, 2, 5, 71, 6, 63, 9, 59, 73], [0, 2, 5, 71, 6, 63, 9, 59, 73]),
  (4058, 0xb5dc9549bf, [0, 4, 5, 78, 14, 10, 27, 82, 37, 66, 36], [0, 4, 5, 68, 6, 10, 82, 36, 66, 37], [0, 4, 5, 68, 6, 10, 82, 36, 66, 37]),
]
private theorem chunk_10_hits_killed :
    ([42, 44, 75, 79, 599, 785, 1012, 1105, 1176, 1748, 1855, 2462, 2924, 3026, 3415, 3689, 3906, 4025, 4058]).all (fun idx12 =>
      chunk_10_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x4fcd544000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((10 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x4fcd544000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 10 = 10 from rfl, baseQ_eq_10]
  have hseq : evalSliceS ((10 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0xee6848792e5b85c658f8761b61ba76ea9dadffb5c60f7b0d7ad8b807fa2b5b0012fc4c9c21ca86ef3e22f324fd524617dc37c1582a2a21b4f8b7e82c3401fe062aac9d57016102ae77236d3d38050fcd5a5d6378d5eaff8f51323a20ab7ff405d3bbd33e9f690f3aba5c1f7775efbe4206f180c4baee95cdfc7ed22158238f4747e841cb8e176ee19986a866ddef7ff970778c857530c214d0cdaa8801121184b0ac3de30f7cf74d0f555c47cb0acaec0f6b01f96ed355a338bffcbc85a425c0717103dc164e8a987b74f55f6b5b8dc642e282b68e478f92de9e460e15c58447f51556620761a40538875fe8e41c102550891d400101e615a08306b94418194 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 10 = 10 from rfl, baseS_eq_10]
  have hcc := checkChunk_spec [42, 44, 75, 79, 599, 785, 1012, 1105, 1176, 1748, 1855, 2462, 2924, 3026, 3415, 3689, 3906, 4025, 4058] S_INNER 0 0xee6848792e5b85c658f8761b61ba76ea9dadffb5c60f7b0d7ad8b807fa2b5b0012fc4c9c21ca86ef3e22f324fd524617dc37c1582a2a21b4f8b7e82c3401fe062aac9d57016102ae77236d3d38050fcd5a5d6378d5eaff8f51323a20ab7ff405d3bbd33e9f690f3aba5c1f7775efbe4206f180c4baee95cdfc7ed22158238f4747e841cb8e176ee19986a866ddef7ff970778c857530c214d0cdaa8801121184b0ac3de30f7cf74d0f555c47cb0acaec0f6b01f96ed355a338bffcbc85a425c0717103dc164e8a987b74f55f6b5b8dc642e282b68e478f92de9e460e15c58447f51556620761a40538875fe8e41c102550891d400101e615a08306b94418194 chunk_10 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((10 <<< 12) ||| idx12)) (evalSliceS ((10 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([42, 44, 75, 79, 599, 785, 1012, 1105, 1176, 1748, 1855, 2462, 2924, 3026, 3415, 3689, 3906, 4025, 4058] : List Nat) := by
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

private theorem baseQ_eq_11 : evalListXor B_OUTER.reverse 11 0 = 0x25c43d6000 := by decide
private theorem baseS_eq_11 : evalListXor S_OUTER.reverse 11 0 = 0x28c4e8ece902e6000d7d5df20212c03aed6350c794069008c7b2bec8a7f265e46e5ba3d25c162c0dc0f8a0017e329a74f62586cd422a38eb77ad27335473fde00a0553288406dd6c6ddd90dd2e75800bdc2de81fe81474058978ba2a662caa440ff86dba5b8409631157266628e52a11f4455a2d75d84142f2e24d4097b33ac443904ee98d801148362a202229d33ba304005e6636e4086624867a939572e00c6188f168f6944c24f12546f0390663246307255e2cb8caa1220835c06496238872a029035514f9a9d8003d7d8383d18a412a71d277cea48c8e25e60232e2e84c20b4470fe1940e4152dd7ffe8e00e0940a4a1496e1920e0042d505aa9400c100 := by decide
private theorem chunk_11_0 : checkChunk [4, 105, 201, 316, 633, 1689, 1786, 2106, 2919, 2945, 3441, 3535, 3870] S_INNER_10 0 0x28c4e8ece902e6000d7d5df20212c03aed6350c794069008c7b2bec8a7f265e46e5ba3d25c162c0dc0f8a0017e329a74f62586cd422a38eb77ad27335473fde00a0553288406dd6c6ddd90dd2e75800bdc2de81fe81474058978ba2a662caa440ff86dba5b8409631157266628e52a11f4455a2d75d84142f2e24d4097b33ac443904ee98d801148362a202229d33ba304005e6636e4086624867a939572e00c6188f168f6944c24f12546f0390663246307255e2cb8caa1220835c06496238872a029035514f9a9d8003d7d8383d18a412a71d277cea48c8e25e60232e2e84c20b4470fe1940e4152dd7ffe8e00e0940a4a1496e1920e0042d505aa9400c100 = true := by decide
private theorem chunk_11_1 : checkChunk [4, 105, 201, 316, 633, 1689, 1786, 2106, 2919, 2945, 3441, 3535, 3870] S_INNER_10 1 0x44b61101d9f7e8641417d438a9390ab5029aca62392366fa4eeb04081503cca44c5c480e061596bb8255c699216fb609a7807e0001a036f4a2f0512ab5b0226819829655d10b4016580f00a6c1e5108680d9a44817d1436a43af146b86f38f40269f69c444fbb140c8bf8c877d9073114990d64adfc0128a0c1b24e1e6c7c4b8372408f3e567e69ee1c7c4306c8b07e8ae99257f5012908a5fc8c1cbd945e448280c74509be9df6072175d208aaaca92785be5c5024bfe600d29bc291c6b278c608a032416686c8014ff257915ca03c910d582c1576bfedfb5d2008ae42929d42a159122c1761a01bd7d2fef9820a09028d6541be1981e00b2ffb6ea84008184 = true := by decide
private theorem chunk_11_2 : checkChunk [4, 105, 201, 316, 633, 1689, 1786, 2106, 2919, 2945, 3441, 3535, 3870] S_INNER_10 2 0x6812a5b2a217cfca5690a34a05fb78653a62780c7151090a04250730ce5310f42d2bdb8d7b059068e55d453ce26812283dcbf08099f9a88c3ad4bde1f7c65818032ab46a541605d1a898a7d31c3d01d1e52219481042900750f8acd1d19578b079625f3e8d8c448304301026d87414c689e23d6d0b9ca80f4d0d9d69b8e539605bd88873aa1565c0c807cb9002a4404a2e963de203ecbec46b2e9cb88d73c10c2b1eb1ce0485db568b8252b17eb0caa2dfc401e5002107cb97ab0041483241c44787133b92058ad04b7a746e21cfdb75442b9da632069a8eb7820422a56530200500ec44e0f612206c78d8829221219e0dceeccce08802419058314292010018 = true := by decide
private theorem chunk_11_3 : checkChunk [4, 105, 201, 316, 633, 1689, 1786, 2106, 2919, 2945, 3441, 3535, 3870] S_INNER_10 3 0x4605c5f92e2c1ae4ffa2a80aed0b2ead59be2a9dc74fff88d7cbdf07ca2b9b40f2c305121062adea7f023a4bd353e556c6e084dda73a693ef89cbf81605879010ad7117011b98ab9d4a37a8f3ad915cb9d6551fef87a7689a2f0290314a5db450055b4092f3fca0ddd8bac78d014dc63437b10aa184fbc7b3f4f4c8c991c71c2f6cce69c2f292161fea2f8247fc7c01840f46fb651a2628106027e0c144c548629a34f669f8481208b04961cd1c6314c498c17e2ed2330ab88a89a830cf45c055ad391cd1791ff987856c6ab786093615d46eb512a3c0dd8c75e2aa73aef1b80fa13a69c014066083d888938401619a2f52ac41e0821241607282028201409c = true := by decide
theorem chunk_11 : checkChunk [4, 105, 201, 316, 633, 1689, 1786, 2106, 2919, 2945, 3441, 3535, 3870] S_INNER 0 0x28c4e8ece902e6000d7d5df20212c03aed6350c794069008c7b2bec8a7f265e46e5ba3d25c162c0dc0f8a0017e329a74f62586cd422a38eb77ad27335473fde00a0553288406dd6c6ddd90dd2e75800bdc2de81fe81474058978ba2a662caa440ff86dba5b8409631157266628e52a11f4455a2d75d84142f2e24d4097b33ac443904ee98d801148362a202229d33ba304005e6636e4086624867a939572e00c6188f168f6944c24f12546f0390663246307255e2cb8caa1220835c06496238872a029035514f9a9d8003d7d8383d18a412a71d277cea48c8e25e60232e2e84c20b4470fe1940e4152dd7ffe8e00e0940a4a1496e1920e0042d505aa9400c100 = true := by
  have hx0 : (0x28c4e8ece902e6000d7d5df20212c03aed6350c794069008c7b2bec8a7f265e46e5ba3d25c162c0dc0f8a0017e329a74f62586cd422a38eb77ad27335473fde00a0553288406dd6c6ddd90dd2e75800bdc2de81fe81474058978ba2a662caa440ff86dba5b8409631157266628e52a11f4455a2d75d84142f2e24d4097b33ac443904ee98d801148362a202229d33ba304005e6636e4086624867a939572e00c6188f168f6944c24f12546f0390663246307255e2cb8caa1220835c06496238872a029035514f9a9d8003d7d8383d18a412a71d277cea48c8e25e60232e2e84c20b4470fe1940e4152dd7ffe8e00e0940a4a1496e1920e0042d505aa9400c100 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x6812a5b2a217cfca5690a34a05fb78653a62780c7151090a04250730ce5310f42d2bdb8d7b059068e55d453ce26812283dcbf08099f9a88c3ad4bde1f7c65818032ab46a541605d1a898a7d31c3d01d1e52219481042900750f8acd1d19578b079625f3e8d8c448304301026d87414c689e23d6d0b9ca80f4d0d9d69b8e539605bd88873aa1565c0c807cb9002a4404a2e963de203ecbec46b2e9cb88d73c10c2b1eb1ce0485db568b8252b17eb0caa2dfc401e5002107cb97ab0041483241c44787133b92058ad04b7a746e21cfdb75442b9da632069a8eb7820422a56530200500ec44e0f612206c78d8829221219e0dceeccce08802419058314292010018 := by decide
  have hx1 : (0x28c4e8ece902e6000d7d5df20212c03aed6350c794069008c7b2bec8a7f265e46e5ba3d25c162c0dc0f8a0017e329a74f62586cd422a38eb77ad27335473fde00a0553288406dd6c6ddd90dd2e75800bdc2de81fe81474058978ba2a662caa440ff86dba5b8409631157266628e52a11f4455a2d75d84142f2e24d4097b33ac443904ee98d801148362a202229d33ba304005e6636e4086624867a939572e00c6188f168f6944c24f12546f0390663246307255e2cb8caa1220835c06496238872a029035514f9a9d8003d7d8383d18a412a71d277cea48c8e25e60232e2e84c20b4470fe1940e4152dd7ffe8e00e0940a4a1496e1920e0042d505aa9400c100 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x44b61101d9f7e8641417d438a9390ab5029aca62392366fa4eeb04081503cca44c5c480e061596bb8255c699216fb609a7807e0001a036f4a2f0512ab5b0226819829655d10b4016580f00a6c1e5108680d9a44817d1436a43af146b86f38f40269f69c444fbb140c8bf8c877d9073114990d64adfc0128a0c1b24e1e6c7c4b8372408f3e567e69ee1c7c4306c8b07e8ae99257f5012908a5fc8c1cbd945e448280c74509be9df6072175d208aaaca92785be5c5024bfe600d29bc291c6b278c608a032416686c8014ff257915ca03c910d582c1576bfedfb5d2008ae42929d42a159122c1761a01bd7d2fef9820a09028d6541be1981e00b2ffb6ea84008184 := by decide
  have hx2 : (0x6812a5b2a217cfca5690a34a05fb78653a62780c7151090a04250730ce5310f42d2bdb8d7b059068e55d453ce26812283dcbf08099f9a88c3ad4bde1f7c65818032ab46a541605d1a898a7d31c3d01d1e52219481042900750f8acd1d19578b079625f3e8d8c448304301026d87414c689e23d6d0b9ca80f4d0d9d69b8e539605bd88873aa1565c0c807cb9002a4404a2e963de203ecbec46b2e9cb88d73c10c2b1eb1ce0485db568b8252b17eb0caa2dfc401e5002107cb97ab0041483241c44787133b92058ad04b7a746e21cfdb75442b9da632069a8eb7820422a56530200500ec44e0f612206c78d8829221219e0dceeccce08802419058314292010018 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x4605c5f92e2c1ae4ffa2a80aed0b2ead59be2a9dc74fff88d7cbdf07ca2b9b40f2c305121062adea7f023a4bd353e556c6e084dda73a693ef89cbf81605879010ad7117011b98ab9d4a37a8f3ad915cb9d6551fef87a7689a2f0290314a5db450055b4092f3fca0ddd8bac78d014dc63437b10aa184fbc7b3f4f4c8c991c71c2f6cce69c2f292161fea2f8247fc7c01840f46fb651a2628106027e0c144c548629a34f669f8481208b04961cd1c6314c498c17e2ed2330ab88a89a830cf45c055ad391cd1791ff987856c6ab786093615d46eb512a3c0dd8c75e2aa73aef1b80fa13a69c014066083d888938401619a2f52ac41e0821241607282028201409c := by decide
  have h01 : checkChunk [4, 105, 201, 316, 633, 1689, 1786, 2106, 2919, 2945, 3441, 3535, 3870] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x28c4e8ece902e6000d7d5df20212c03aed6350c794069008c7b2bec8a7f265e46e5ba3d25c162c0dc0f8a0017e329a74f62586cd422a38eb77ad27335473fde00a0553288406dd6c6ddd90dd2e75800bdc2de81fe81474058978ba2a662caa440ff86dba5b8409631157266628e52a11f4455a2d75d84142f2e24d4097b33ac443904ee98d801148362a202229d33ba304005e6636e4086624867a939572e00c6188f168f6944c24f12546f0390663246307255e2cb8caa1220835c06496238872a029035514f9a9d8003d7d8383d18a412a71d277cea48c8e25e60232e2e84c20b4470fe1940e4152dd7ffe8e00e0940a4a1496e1920e0042d505aa9400c100 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_11_0, by rw [hx1]; exact chunk_11_1⟩
  have h23 : checkChunk [4, 105, 201, 316, 633, 1689, 1786, 2106, 2919, 2945, 3441, 3535, 3870] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x6812a5b2a217cfca5690a34a05fb78653a62780c7151090a04250730ce5310f42d2bdb8d7b059068e55d453ce26812283dcbf08099f9a88c3ad4bde1f7c65818032ab46a541605d1a898a7d31c3d01d1e52219481042900750f8acd1d19578b079625f3e8d8c448304301026d87414c689e23d6d0b9ca80f4d0d9d69b8e539605bd88873aa1565c0c807cb9002a4404a2e963de203ecbec46b2e9cb88d73c10c2b1eb1ce0485db568b8252b17eb0caa2dfc401e5002107cb97ab0041483241c44787133b92058ad04b7a746e21cfdb75442b9da632069a8eb7820422a56530200500ec44e0f612206c78d8829221219e0dceeccce08802419058314292010018 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_11_2, by rw [hx2]; exact chunk_11_3⟩
  change checkChunk [4, 105, 201, 316, 633, 1689, 1786, 2106, 2919, 2945, 3441, 3535, 3870] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x28c4e8ece902e6000d7d5df20212c03aed6350c794069008c7b2bec8a7f265e46e5ba3d25c162c0dc0f8a0017e329a74f62586cd422a38eb77ad27335473fde00a0553288406dd6c6ddd90dd2e75800bdc2de81fe81474058978ba2a662caa440ff86dba5b8409631157266628e52a11f4455a2d75d84142f2e24d4097b33ac443904ee98d801148362a202229d33ba304005e6636e4086624867a939572e00c6188f168f6944c24f12546f0390663246307255e2cb8caa1220835c06496238872a029035514f9a9d8003d7d8383d18a412a71d277cea48c8e25e60232e2e84c20b4470fe1940e4152dd7ffe8e00e0940a4a1496e1920e0042d505aa9400c100 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_11_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (4, 0xf0d83a6200, [0, 4, 6, 51, 8, 18, 75, 49, 15, 32, 66, 58], [0, 4, 6, 54, 68, 83, 8, 18, 13, 32, 15, 17, 48], [0, 4, 6, 51, 8, 18, 75, 44, 49, 24, 83, 32, 15]),
  (105, 0x1872567160, [0, 3, 5, 22, 39, 6, 61, 41, 15, 7, 21, 67], [0, 3, 5, 22, 39, 6, 61, 41, 15, 7, 21, 67], [0, 3, 5, 22, 39, 6, 61, 41, 15, 7, 21, 67]),
  (201, 0xe325a7130, [0, 2, 4, 62, 23, 43, 6, 41, 58, 24, 68], [0, 2, 4, 62, 23, 43, 6, 34, 75, 41, 24, 58], [0, 2, 4, 62, 23, 43, 6, 10, 75, 58, 24, 41]),
  (316, 0xfdfbda67c8, [0, 1, 5, 23, 38, 49, 6, 74, 78, 61, 10, 44], [0, 1, 5, 23, 38, 49, 6, 74, 72, 78, 44, 10, 14], [0, 1, 5, 23, 38, 49, 6, 74, 78, 61, 10, 44]),
  (633, 0xa107971e4, [0, 6, 7, 36, 8, 16, 9, 20, 68, 24, 10, 49, 75], [0, 6, 7, 36, 8, 16, 9, 20, 24, 58, 37, 60], [0, 6, 7, 36, 9, 20, 24, 58, 41, 75]),
  (1689, 0xff2dda7596, [0, 3, 5, 9, 73, 22, 39, 56], [0, 3, 5, 9, 73, 22, 39, 56], [0, 3, 5, 9, 73, 22, 39, 56]),
  (1786, 0x16d2be6df6, [0, 1, 3, 35, 69, 5, 22, 56, 17, 43, 66, 24], [0, 1, 3, 35, 69, 5, 22, 56, 17, 43, 66, 25], [0, 1, 3, 35, 69, 5, 22, 56, 17, 43, 66, 25]),
  (2106, 0xa3d5f969c1, [0, 1, 2, 10, 4, 9, 57, 44, 63, 23, 13, 35], [0, 1, 2, 54, 4, 9, 58, 23, 63, 5, 6, 13, 44], [0, 1, 2, 10, 4, 9, 57, 63, 23, 44, 13, 35]),
  (2919, 0xf1cf87e6d, [0, 1, 5, 25, 6, 45, 78, 14, 52, 79, 77, 84], [0, 1, 5, 66, 36, 46, 6, 52, 63, 77, 79, 72], [0, 1, 5, 25, 6, 14, 78, 45, 65, 79, 29, 16, 77, 12]),
  (2945, 0x6fac58741d, [0, 5, 6, 14, 78, 7, 36, 52, 55], [0, 5, 6, 14, 78, 7, 36, 52, 55], [0, 5, 6, 14, 78, 7, 36, 52, 55]),
  (3441, 0x88f3d470eb, [0, 5, 6, 14, 78, 7, 23, 57, 74, 40], [0, 5, 6, 14, 78, 7, 47, 74, 23, 40, 57], [0, 5, 6, 14, 78, 7, 21, 39, 45, 57, 23, 40, 22]),
  (3535, 0xeab1e7b3b, [0, 6, 7, 52, 12, 27, 54, 24, 41, 61, 62, 22], [0, 6, 7, 52, 12, 22, 61, 25, 62], [0, 6, 7, 52, 12, 25, 62, 22, 61]),
  (3870, 0xfd503a6b8f, [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80]),
]
private theorem chunk_11_hits_killed :
    ([4, 105, 201, 316, 633, 1689, 1786, 2106, 2919, 2945, 3441, 3535, 3870]).all (fun idx12 =>
      chunk_11_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x25c43d6000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((11 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x25c43d6000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 11 = 11 from rfl, baseQ_eq_11]
  have hseq : evalSliceS ((11 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x28c4e8ece902e6000d7d5df20212c03aed6350c794069008c7b2bec8a7f265e46e5ba3d25c162c0dc0f8a0017e329a74f62586cd422a38eb77ad27335473fde00a0553288406dd6c6ddd90dd2e75800bdc2de81fe81474058978ba2a662caa440ff86dba5b8409631157266628e52a11f4455a2d75d84142f2e24d4097b33ac443904ee98d801148362a202229d33ba304005e6636e4086624867a939572e00c6188f168f6944c24f12546f0390663246307255e2cb8caa1220835c06496238872a029035514f9a9d8003d7d8383d18a412a71d277cea48c8e25e60232e2e84c20b4470fe1940e4152dd7ffe8e00e0940a4a1496e1920e0042d505aa9400c100 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 11 = 11 from rfl, baseS_eq_11]
  have hcc := checkChunk_spec [4, 105, 201, 316, 633, 1689, 1786, 2106, 2919, 2945, 3441, 3535, 3870] S_INNER 0 0x28c4e8ece902e6000d7d5df20212c03aed6350c794069008c7b2bec8a7f265e46e5ba3d25c162c0dc0f8a0017e329a74f62586cd422a38eb77ad27335473fde00a0553288406dd6c6ddd90dd2e75800bdc2de81fe81474058978ba2a662caa440ff86dba5b8409631157266628e52a11f4455a2d75d84142f2e24d4097b33ac443904ee98d801148362a202229d33ba304005e6636e4086624867a939572e00c6188f168f6944c24f12546f0390663246307255e2cb8caa1220835c06496238872a029035514f9a9d8003d7d8383d18a412a71d277cea48c8e25e60232e2e84c20b4470fe1940e4152dd7ffe8e00e0940a4a1496e1920e0042d505aa9400c100 chunk_11 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((11 <<< 12) ||| idx12)) (evalSliceS ((11 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([4, 105, 201, 316, 633, 1689, 1786, 2106, 2919, 2945, 3441, 3535, 3870] : List Nat) := by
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

private theorem baseQ_eq_12 : evalListXor B_OUTER.reverse 12 0 = 0x11eab98000 := by decide
private theorem baseS_eq_12 : evalListXor S_OUTER.reverse 12 0 = 0x28a2ad84927493fe318a4dd12c41afc23ae52fb48a0b76d0819702b2527151602662ae8fb6899685008fc9f7d60ff01dde8fdcd9f0f38c114c3b36e327539620620a92793004fc90dfef23cee78d415ef3a3ed66fc44c85dd6f803a0f91ad5dc0289d181fd7869b04a92e236561848ce4c2560cb2da03a1f839e2b59ab264300020ac28415741b2e7e1de18641dcdc19ba1711c830fd14ec2808609849243550098602905064440292e213553d92c01c5c8295a410046d7a9b01983ab87f20101218001496711a54154d6c2b907e1202052cccdc7f6ac253904e0898341d0d185fd69212611404206ffd8f84164140127f0c040c419a1021b8df86810e410004 := by decide
private theorem chunk_12_0 : checkChunk [416, 488, 733, 813, 971, 1134, 1160, 1339, 1478, 1664, 2123, 2448, 2453, 2547, 2603, 2614, 2734, 3256, 3515, 3760, 4059] S_INNER_10 0 0x28a2ad84927493fe318a4dd12c41afc23ae52fb48a0b76d0819702b2527151602662ae8fb6899685008fc9f7d60ff01dde8fdcd9f0f38c114c3b36e327539620620a92793004fc90dfef23cee78d415ef3a3ed66fc44c85dd6f803a0f91ad5dc0289d181fd7869b04a92e236561848ce4c2560cb2da03a1f839e2b59ab264300020ac28415741b2e7e1de18641dcdc19ba1711c830fd14ec2808609849243550098602905064440292e213553d92c01c5c8295a410046d7a9b01983ab87f20101218001496711a54154d6c2b907e1202052cccdc7f6ac253904e0898341d0d185fd69212611404206ffd8f84164140127f0c040c419a1021b8df86810e410004 = true := by decide
private theorem chunk_12_1 : checkChunk [416, 488, 733, 813, 971, 1134, 1160, 1339, 1478, 1664, 2123, 2448, 2453, 2547, 2603, 2614, 2734, 3256, 3515, 3760, 4059] S_INNER_10 1 0x44d05469a2819d9a28e0c41b876a654dd51cb511272e802208ceb872e080f82004654553ec8a2c334222af6f8952dc608f2a2414b379820e996640fac69049a8718d5704650961eaea3db3b5081dd1d3af57a1310381ff321c2fade119c5f0d82beed5ffe207d193937a48d7036d11cef1f0ecac87b869d77d6742f8da52bd7c76be849e7d93ecf8a9f005940484e052108e6ad1560b8c005346dbc005133114400287a83d19d74611d008858e3e69aa47de553f3ef759bbb42011d3c082241400322a33d50d8f7dd9b2742f0637c04154d33fcf5fcf9800abb9ee10e2d6cc805577443f41f61060805ddf95006100165d9044814190002148f535c11e414080 = true := by decide
private theorem chunk_12_2 : checkChunk [416, 488, 733, 813, 971, 1134, 1160, 1339, 1478, 1664, 2123, 2448, 2453, 2547, 2603, 2614, 2734, 3256, 3515, 3760, 4059] S_INNER_10 2 0x6874e0dad961ba346a67b3692ba8179dede4077f6f5cefd24200bb4a3bd024706512d6d0919a2ae0252a2cca4a5578411561aa942b201c760142ac3184e633d86b25753be014242d1aaa14c0d5c5c084caac1c3104122c5f0f78155b4ea307287413e3052b7024505ff5d476a68976193182078b53e4d3523c71fb70847040a41a42041e32e16fa680300a346aaba7f09081724c05f5a24e67a086b35125145043104236a275d370e84507147a24699ae041b11f3c9da0102ea2adbb94db425c273f3a2c5160692d86372538323218fd002d20a83aa2fc51a9e9eab8a39ad5747a62395960761841515828f80a6081187888fc5640801c606a52b2690840c11c = true := by decide
private theorem chunk_12_3 : checkChunk [416, 488, 733, 813, 971, 1134, 1160, 1339, 1478, 1664, 2123, 2448, 2453, 2547, 2603, 2614, 2734, 3256, 3515, 3760, 4059] S_INNER_10 3 0x4061937e994b450730d3aa38083dd12021d9ddac2791920cb59018a89218d3047153d0ccb99905667874a521508543c44c4525968aa1269d41fda286525ec5078a2b046b519b9572f7884bb3a55500996585066fbd71b30c5afbb1aae7c222c5d74e77b340f9c73861d7e97f3fc2f198c578becf9fc809ac28892d1f504bed86ef642045a06987057ddee262ff39bbb3a18095563033aa21cee3deb1d1210140a94c70ecf0840346b771cc4c988c02cfb1d7184126e94d101832452ec2646583515100b121cfc044ac83d3ca47bcabe51d2d3bb1a07a602921e0c30755114ec70c3ef7440940c01bef878e91c40c11c5a14bcdb408a0c609a78012918408198 = true := by decide
theorem chunk_12 : checkChunk [416, 488, 733, 813, 971, 1134, 1160, 1339, 1478, 1664, 2123, 2448, 2453, 2547, 2603, 2614, 2734, 3256, 3515, 3760, 4059] S_INNER 0 0x28a2ad84927493fe318a4dd12c41afc23ae52fb48a0b76d0819702b2527151602662ae8fb6899685008fc9f7d60ff01dde8fdcd9f0f38c114c3b36e327539620620a92793004fc90dfef23cee78d415ef3a3ed66fc44c85dd6f803a0f91ad5dc0289d181fd7869b04a92e236561848ce4c2560cb2da03a1f839e2b59ab264300020ac28415741b2e7e1de18641dcdc19ba1711c830fd14ec2808609849243550098602905064440292e213553d92c01c5c8295a410046d7a9b01983ab87f20101218001496711a54154d6c2b907e1202052cccdc7f6ac253904e0898341d0d185fd69212611404206ffd8f84164140127f0c040c419a1021b8df86810e410004 = true := by
  have hx0 : (0x28a2ad84927493fe318a4dd12c41afc23ae52fb48a0b76d0819702b2527151602662ae8fb6899685008fc9f7d60ff01dde8fdcd9f0f38c114c3b36e327539620620a92793004fc90dfef23cee78d415ef3a3ed66fc44c85dd6f803a0f91ad5dc0289d181fd7869b04a92e236561848ce4c2560cb2da03a1f839e2b59ab264300020ac28415741b2e7e1de18641dcdc19ba1711c830fd14ec2808609849243550098602905064440292e213553d92c01c5c8295a410046d7a9b01983ab87f20101218001496711a54154d6c2b907e1202052cccdc7f6ac253904e0898341d0d185fd69212611404206ffd8f84164140127f0c040c419a1021b8df86810e410004 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x6874e0dad961ba346a67b3692ba8179dede4077f6f5cefd24200bb4a3bd024706512d6d0919a2ae0252a2cca4a5578411561aa942b201c760142ac3184e633d86b25753be014242d1aaa14c0d5c5c084caac1c3104122c5f0f78155b4ea307287413e3052b7024505ff5d476a68976193182078b53e4d3523c71fb70847040a41a42041e32e16fa680300a346aaba7f09081724c05f5a24e67a086b35125145043104236a275d370e84507147a24699ae041b11f3c9da0102ea2adbb94db425c273f3a2c5160692d86372538323218fd002d20a83aa2fc51a9e9eab8a39ad5747a62395960761841515828f80a6081187888fc5640801c606a52b2690840c11c := by decide
  have hx1 : (0x28a2ad84927493fe318a4dd12c41afc23ae52fb48a0b76d0819702b2527151602662ae8fb6899685008fc9f7d60ff01dde8fdcd9f0f38c114c3b36e327539620620a92793004fc90dfef23cee78d415ef3a3ed66fc44c85dd6f803a0f91ad5dc0289d181fd7869b04a92e236561848ce4c2560cb2da03a1f839e2b59ab264300020ac28415741b2e7e1de18641dcdc19ba1711c830fd14ec2808609849243550098602905064440292e213553d92c01c5c8295a410046d7a9b01983ab87f20101218001496711a54154d6c2b907e1202052cccdc7f6ac253904e0898341d0d185fd69212611404206ffd8f84164140127f0c040c419a1021b8df86810e410004 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x44d05469a2819d9a28e0c41b876a654dd51cb511272e802208ceb872e080f82004654553ec8a2c334222af6f8952dc608f2a2414b379820e996640fac69049a8718d5704650961eaea3db3b5081dd1d3af57a1310381ff321c2fade119c5f0d82beed5ffe207d193937a48d7036d11cef1f0ecac87b869d77d6742f8da52bd7c76be849e7d93ecf8a9f005940484e052108e6ad1560b8c005346dbc005133114400287a83d19d74611d008858e3e69aa47de553f3ef759bbb42011d3c082241400322a33d50d8f7dd9b2742f0637c04154d33fcf5fcf9800abb9ee10e2d6cc805577443f41f61060805ddf95006100165d9044814190002148f535c11e414080 := by decide
  have hx2 : (0x6874e0dad961ba346a67b3692ba8179dede4077f6f5cefd24200bb4a3bd024706512d6d0919a2ae0252a2cca4a5578411561aa942b201c760142ac3184e633d86b25753be014242d1aaa14c0d5c5c084caac1c3104122c5f0f78155b4ea307287413e3052b7024505ff5d476a68976193182078b53e4d3523c71fb70847040a41a42041e32e16fa680300a346aaba7f09081724c05f5a24e67a086b35125145043104236a275d370e84507147a24699ae041b11f3c9da0102ea2adbb94db425c273f3a2c5160692d86372538323218fd002d20a83aa2fc51a9e9eab8a39ad5747a62395960761841515828f80a6081187888fc5640801c606a52b2690840c11c ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x4061937e994b450730d3aa38083dd12021d9ddac2791920cb59018a89218d3047153d0ccb99905667874a521508543c44c4525968aa1269d41fda286525ec5078a2b046b519b9572f7884bb3a55500996585066fbd71b30c5afbb1aae7c222c5d74e77b340f9c73861d7e97f3fc2f198c578becf9fc809ac28892d1f504bed86ef642045a06987057ddee262ff39bbb3a18095563033aa21cee3deb1d1210140a94c70ecf0840346b771cc4c988c02cfb1d7184126e94d101832452ec2646583515100b121cfc044ac83d3ca47bcabe51d2d3bb1a07a602921e0c30755114ec70c3ef7440940c01bef878e91c40c11c5a14bcdb408a0c609a78012918408198 := by decide
  have h01 : checkChunk [416, 488, 733, 813, 971, 1134, 1160, 1339, 1478, 1664, 2123, 2448, 2453, 2547, 2603, 2614, 2734, 3256, 3515, 3760, 4059] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x28a2ad84927493fe318a4dd12c41afc23ae52fb48a0b76d0819702b2527151602662ae8fb6899685008fc9f7d60ff01dde8fdcd9f0f38c114c3b36e327539620620a92793004fc90dfef23cee78d415ef3a3ed66fc44c85dd6f803a0f91ad5dc0289d181fd7869b04a92e236561848ce4c2560cb2da03a1f839e2b59ab264300020ac28415741b2e7e1de18641dcdc19ba1711c830fd14ec2808609849243550098602905064440292e213553d92c01c5c8295a410046d7a9b01983ab87f20101218001496711a54154d6c2b907e1202052cccdc7f6ac253904e0898341d0d185fd69212611404206ffd8f84164140127f0c040c419a1021b8df86810e410004 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_12_0, by rw [hx1]; exact chunk_12_1⟩
  have h23 : checkChunk [416, 488, 733, 813, 971, 1134, 1160, 1339, 1478, 1664, 2123, 2448, 2453, 2547, 2603, 2614, 2734, 3256, 3515, 3760, 4059] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x6874e0dad961ba346a67b3692ba8179dede4077f6f5cefd24200bb4a3bd024706512d6d0919a2ae0252a2cca4a5578411561aa942b201c760142ac3184e633d86b25753be014242d1aaa14c0d5c5c084caac1c3104122c5f0f78155b4ea307287413e3052b7024505ff5d476a68976193182078b53e4d3523c71fb70847040a41a42041e32e16fa680300a346aaba7f09081724c05f5a24e67a086b35125145043104236a275d370e84507147a24699ae041b11f3c9da0102ea2adbb94db425c273f3a2c5160692d86372538323218fd002d20a83aa2fc51a9e9eab8a39ad5747a62395960761841515828f80a6081187888fc5640801c606a52b2690840c11c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_12_2, by rw [hx2]; exact chunk_12_3⟩
  change checkChunk [416, 488, 733, 813, 971, 1134, 1160, 1339, 1478, 1664, 2123, 2448, 2453, 2547, 2603, 2614, 2734, 3256, 3515, 3760, 4059] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x28a2ad84927493fe318a4dd12c41afc23ae52fb48a0b76d0819702b2527151602662ae8fb6899685008fc9f7d60ff01dde8fdcd9f0f38c114c3b36e327539620620a92793004fc90dfef23cee78d415ef3a3ed66fc44c85dd6f803a0f91ad5dc0289d181fd7869b04a92e236561848ce4c2560cb2da03a1f839e2b59ab264300020ac28415741b2e7e1de18641dcdc19ba1711c830fd14ec2808609849243550098602905064440292e213553d92c01c5c8295a410046d7a9b01983ab87f20101218001496711a54154d6c2b907e1202052cccdc7f6ac253904e0898341d0d185fd69212611404206ffd8f84164140127f0c040c419a1021b8df86810e410004 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_12_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (416, 0xdb8f28458, [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14]),
  (488, 0x7a1d568578, [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80]),
  (733, 0xfd62f693b4, [0, 2, 3, 17, 34, 68, 51], [0, 2, 3, 17, 34, 68, 51], [0, 2, 3, 17, 34, 68, 51]),
  (813, 0xcdb7bb974c, [0, 1, 5, 25, 58, 6, 61, 18, 55, 72, 12, 14, 19], [0, 1, 5, 25, 58, 6, 61, 18, 55, 72, 12, 14, 19], [0, 1, 5, 25, 58, 6, 61, 18, 55, 72, 12, 14, 19]),
  (971, 0xad071b9d3c, [0, 5, 6, 14, 78, 15, 74, 40, 57, 23], [0, 5, 6, 14, 78, 15, 74, 40, 57, 23], [0, 5, 6, 14, 78, 15, 74, 40, 57, 23]),
  (1134, 0xafd11b8f62, [0, 1, 5, 82, 6, 14, 64, 68, 78], [0, 1, 5, 23, 66, 25, 6, 9, 44, 14, 64, 7], [0, 1, 5, 23, 66, 25, 6, 78, 9, 44, 64, 68]),
  (1160, 0xcf61bb8512, [0, 5, 6, 14, 78, 8, 60, 18, 47, 48, 37, 44, 58, 30], [0, 5, 6, 14, 78, 8, 60, 22, 29, 79, 44, 58, 13], [0, 5, 6, 14, 78, 8, 60, 29, 79, 18, 48, 56, 58, 28]),
  (1339, 0x4a589799ca, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (1478, 0x79ec3c8a3a, [0, 6, 12, 46, 63, 73, 16, 23, 50, 66, 37, 82], [0, 6, 12, 30, 16, 17, 77, 68, 37, 58, 54, 82, 36], [0, 6, 12, 30, 16, 33, 61, 50, 37, 62, 82, 66, 36]),
  (1664, 0x8621368416, [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71]),
  (2123, 0xf16fb49921, [0, 4, 6, 34, 51, 68, 17], [0, 4, 6, 34, 51, 68, 17], [0, 4, 6, 34, 51, 68, 17]),
  (2448, 0x5fe0398499, [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78]),
  (2453, 0x9cfcf49699, [0, 6, 7, 36, 52, 55], [0, 6, 7, 36, 52, 55], [0, 6, 7, 36, 52, 55]),
  (2547, 0xb61f5d9cf9, [0, 1, 5, 23, 6, 9, 63, 48, 14, 20, 25, 65, 10], [0, 1, 5, 23, 6, 9, 63, 48, 82, 65, 31, 14], [0, 1, 5, 38, 66, 82, 6, 22, 65, 14, 9, 10]),
  (2603, 0x9399989945, [0, 1, 4, 5, 17, 51, 68, 34], [0, 1, 4, 5, 17, 51, 68, 34], [0, 1, 4, 5, 17, 51, 68, 34]),
  (2614, 0xba7f78ac5, [0, 6, 7, 36, 37, 66, 82], [0, 6, 7, 36, 37, 66, 82], [0, 6, 7, 36, 37, 66, 82]),
  (2734, 0x1ad65c8b55, [0, 1, 4, 8, 30, 5, 66, 11, 36, 37, 82], [0, 1, 4, 8, 30, 5, 66, 11, 36, 37, 82], [0, 1, 4, 8, 30, 5, 66, 11, 36, 37, 82]),
  (3256, 0x9d397085d3, [0, 5, 6, 14, 78, 7, 9, 32, 41, 13, 29, 58, 12], [0, 5, 6, 14, 78, 7, 9, 32, 41, 13, 29, 58, 12], [0, 5, 6, 14, 78, 7, 9, 32, 41, 13, 72, 58, 19]),
  (3515, 0x9f0d9e99db, [0, 4, 6, 34, 51, 68, 17], [0, 4, 6, 34, 51, 68, 17], [0, 4, 6, 34, 51, 68, 17]),
  (3760, 0xd479fd84d7, [0, 1, 3, 18, 4, 5, 9, 78, 64, 68, 14], [0, 1, 3, 26, 70, 30, 5, 48, 68, 78, 64], [0, 1, 3, 18, 4, 5, 9, 68, 64, 78, 14]),
  (4059, 0xfdfbb299bf, [0, 3, 4, 70, 26, 6, 50, 68, 83], [0, 3, 4, 70, 26, 6, 50, 68, 83], [0, 3, 4, 70, 26, 6, 50, 68, 83]),
]
private theorem chunk_12_hits_killed :
    ([416, 488, 733, 813, 971, 1134, 1160, 1339, 1478, 1664, 2123, 2448, 2453, 2547, 2603, 2614, 2734, 3256, 3515, 3760, 4059]).all (fun idx12 =>
      chunk_12_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x11eab98000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((12 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x11eab98000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 12 = 12 from rfl, baseQ_eq_12]
  have hseq : evalSliceS ((12 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x28a2ad84927493fe318a4dd12c41afc23ae52fb48a0b76d0819702b2527151602662ae8fb6899685008fc9f7d60ff01dde8fdcd9f0f38c114c3b36e327539620620a92793004fc90dfef23cee78d415ef3a3ed66fc44c85dd6f803a0f91ad5dc0289d181fd7869b04a92e236561848ce4c2560cb2da03a1f839e2b59ab264300020ac28415741b2e7e1de18641dcdc19ba1711c830fd14ec2808609849243550098602905064440292e213553d92c01c5c8295a410046d7a9b01983ab87f20101218001496711a54154d6c2b907e1202052cccdc7f6ac253904e0898341d0d185fd69212611404206ffd8f84164140127f0c040c419a1021b8df86810e410004 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 12 = 12 from rfl, baseS_eq_12]
  have hcc := checkChunk_spec [416, 488, 733, 813, 971, 1134, 1160, 1339, 1478, 1664, 2123, 2448, 2453, 2547, 2603, 2614, 2734, 3256, 3515, 3760, 4059] S_INNER 0 0x28a2ad84927493fe318a4dd12c41afc23ae52fb48a0b76d0819702b2527151602662ae8fb6899685008fc9f7d60ff01dde8fdcd9f0f38c114c3b36e327539620620a92793004fc90dfef23cee78d415ef3a3ed66fc44c85dd6f803a0f91ad5dc0289d181fd7869b04a92e236561848ce4c2560cb2da03a1f839e2b59ab264300020ac28415741b2e7e1de18641dcdc19ba1711c830fd14ec2808609849243550098602905064440292e213553d92c01c5c8295a410046d7a9b01983ab87f20101218001496711a54154d6c2b907e1202052cccdc7f6ac253904e0898341d0d185fd69212611404206ffd8f84164140127f0c040c419a1021b8df86810e410004 chunk_12 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((12 <<< 12) ||| idx12)) (evalSliceS ((12 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([416, 488, 733, 813, 971, 1134, 1160, 1339, 1478, 1664, 2123, 2448, 2453, 2547, 2603, 2614, 2734, 3256, 3515, 3760, 4059] : List Nat) := by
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

private theorem baseQ_eq_13 : evalListXor B_OUTER.reverse 13 0 = 0x7be3d0a000 := by decide
private theorem baseS_eq_13 : evalListXor S_OUTER.reverse 13 0 = 0xe80c1efe993cda2597897429848c8967e5ca088426d1168918837fa8a2181344916c994288312e6339546c4e7e84e0855692601307b16e1741d6f52b06074200aa50884c41431d6554085c01a7891a9fa2bd34e990e13a0aa939a28958180d8504a01084f0af020f06005a709a3993b980f22ea13d69201aebb8b3b2917413035e4087120157c8851afab2205d1104529103766514a10ab4182c0a35c47f444230430269607c752b332006178240f96ff7300e5aa5192818a82523114b341c467af392a02010b544afa1e03e5487b542028952560401e2633820afae7a3bd100033807ba0f610216ea8858416006184204e814ea0180040a002b3400e004090 := by decide
private theorem chunk_13_0 : checkChunk [176, 211, 485, 606, 1216, 1309, 1600, 2149, 2150, 2502, 2584, 2875, 3406, 3829, 3877, 3910, 4000] S_INNER_10 0 0xe80c1efe993cda2597897429848c8967e5ca088426d1168918837fa8a2181344916c994288312e6339546c4e7e84e0855692601307b16e1741d6f52b06074200aa50884c41431d6554085c01a7891a9fa2bd34e990e13a0aa939a28958180d8504a01084f0af020f06005a709a3993b980f22ea13d69201aebb8b3b2917413035e4087120157c8851afab2205d1104529103766514a10ab4182c0a35c47f444230430269607c752b332006178240f96ff7300e5aa5192818a82523114b341c467af392a02010b544afa1e03e5487b542028952560401e2633820afae7a3bd100033807ba0f610216ea8858416006184204e814ea0180040a002b3400e004090 = true := by decide
private theorem chunk_13_1 : checkChunk [176, 211, 485, 606, 1216, 1309, 1600, 2149, 2150, 2502, 2584, 2875, 3406, 3829, 3877, 3910, 4000] S_INNER_10 1 0x62f23802d966c3c640121e883363021991a53a2def48e79a18d18d3a38d028746b1122487280a8507138205cb8b5627504ccdecc73f118fea140194b51a3aba81922cdf99119acac609215bbf5e80124a6df9f1966cb24cf60443469755ea5dc792d0576507548032988af465cd6c03b25daae8db9cec1c95042e29a5863bf4c41504e6b48f28b5e86424f3040892c0e83894c7f37bc88473acc7bfb1070f0006a80b51efb7a541630001bb1cb88a620e42fc07e84a2a640a5a3dbd86c4e45c07585130d417d9e7d860506077301a91771d7663640e544750875ec7231687c880a925656801404618108d5950020218002d2c1c3a0121040502800001e000014 = true := by decide
private theorem chunk_13_2 : checkChunk [176, 211, 485, 606, 1216, 1309, 1600, 2149, 2150, 2502, 2584, 2875, 3406, 3829, 3877, 3910, 4000] S_INNER_10 2 0x4e568cb1a286e468029569fa9fa170c9a95d8843a73a886a521f8e02e380f4240a66b1cb0f90ae831630a3f97bb2c6549e87504ceba886863964f58013d5d1d8038aefc61404e96b9005b2ce28301073c32422196158f7a273138cd32238522c26d0338c9902bdc0e50733e7f932a7ece5a845aa6d927b4c11545b12064142942dacceeb07800800af8240902ea66bac038654e26442a6090e2a26884446d5446992708064165020c99514203f92a61043b0245e86c85feb3f2167b03817238852880312c510782dd9805710470471ab25297951258820240a25e8da7024657c25872b30a1940c40500d22f80a21a08e27ca7914a1020c01728f87a808018188 = true := by decide
private theorem chunk_13_3 : checkChunk [176, 211, 485, 606, 1216, 1309, 1600, 2149, 2150, 2502, 2584, 2875, 3406, 3829, 3877, 3910, 4000] S_INNER_10 3 0x2224755c9273ea0c1bffe030348aba4646a412e60a1f7e98db4634c251715d6428615a1755931435549dc56124efea29cf22a881a8228899ec398399f2160e50100d2abb41097411a5d722b5c7a080fe9fd06e4e9e9dc0cdb9c42292c2e777280fb737f2867d05e33cef9906ac47feec587dc9cdc78a2884efad32b37735bce8591888f16f67ffd6786fa4826bfe57e7a91f2ffb02b43ee575649dd00871d1002016f5b8096bc3644aa70ff08c3e0fa658ece4c5a83b6b2a1000ee5940ea278c40a22935866ced04157f4f14d14da3e874d68a42052d7a7731d20e52a6efa4e42f26fd1d81761800bfad72e91c01e08a05563999a1081c0182a534e81801c10c = true := by decide
theorem chunk_13 : checkChunk [176, 211, 485, 606, 1216, 1309, 1600, 2149, 2150, 2502, 2584, 2875, 3406, 3829, 3877, 3910, 4000] S_INNER 0 0xe80c1efe993cda2597897429848c8967e5ca088426d1168918837fa8a2181344916c994288312e6339546c4e7e84e0855692601307b16e1741d6f52b06074200aa50884c41431d6554085c01a7891a9fa2bd34e990e13a0aa939a28958180d8504a01084f0af020f06005a709a3993b980f22ea13d69201aebb8b3b2917413035e4087120157c8851afab2205d1104529103766514a10ab4182c0a35c47f444230430269607c752b332006178240f96ff7300e5aa5192818a82523114b341c467af392a02010b544afa1e03e5487b542028952560401e2633820afae7a3bd100033807ba0f610216ea8858416006184204e814ea0180040a002b3400e004090 = true := by
  have hx0 : (0xe80c1efe993cda2597897429848c8967e5ca088426d1168918837fa8a2181344916c994288312e6339546c4e7e84e0855692601307b16e1741d6f52b06074200aa50884c41431d6554085c01a7891a9fa2bd34e990e13a0aa939a28958180d8504a01084f0af020f06005a709a3993b980f22ea13d69201aebb8b3b2917413035e4087120157c8851afab2205d1104529103766514a10ab4182c0a35c47f444230430269607c752b332006178240f96ff7300e5aa5192818a82523114b341c467af392a02010b544afa1e03e5487b542028952560401e2633820afae7a3bd100033807ba0f610216ea8858416006184204e814ea0180040a002b3400e004090 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x4e568cb1a286e468029569fa9fa170c9a95d8843a73a886a521f8e02e380f4240a66b1cb0f90ae831630a3f97bb2c6549e87504ceba886863964f58013d5d1d8038aefc61404e96b9005b2ce28301073c32422196158f7a273138cd32238522c26d0338c9902bdc0e50733e7f932a7ece5a845aa6d927b4c11545b12064142942dacceeb07800800af8240902ea66bac038654e26442a6090e2a26884446d5446992708064165020c99514203f92a61043b0245e86c85feb3f2167b03817238852880312c510782dd9805710470471ab25297951258820240a25e8da7024657c25872b30a1940c40500d22f80a21a08e27ca7914a1020c01728f87a808018188 := by decide
  have hx1 : (0xe80c1efe993cda2597897429848c8967e5ca088426d1168918837fa8a2181344916c994288312e6339546c4e7e84e0855692601307b16e1741d6f52b06074200aa50884c41431d6554085c01a7891a9fa2bd34e990e13a0aa939a28958180d8504a01084f0af020f06005a709a3993b980f22ea13d69201aebb8b3b2917413035e4087120157c8851afab2205d1104529103766514a10ab4182c0a35c47f444230430269607c752b332006178240f96ff7300e5aa5192818a82523114b341c467af392a02010b544afa1e03e5487b542028952560401e2633820afae7a3bd100033807ba0f610216ea8858416006184204e814ea0180040a002b3400e004090 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x62f23802d966c3c640121e883363021991a53a2def48e79a18d18d3a38d028746b1122487280a8507138205cb8b5627504ccdecc73f118fea140194b51a3aba81922cdf99119acac609215bbf5e80124a6df9f1966cb24cf60443469755ea5dc792d0576507548032988af465cd6c03b25daae8db9cec1c95042e29a5863bf4c41504e6b48f28b5e86424f3040892c0e83894c7f37bc88473acc7bfb1070f0006a80b51efb7a541630001bb1cb88a620e42fc07e84a2a640a5a3dbd86c4e45c07585130d417d9e7d860506077301a91771d7663640e544750875ec7231687c880a925656801404618108d5950020218002d2c1c3a0121040502800001e000014 := by decide
  have hx2 : (0x4e568cb1a286e468029569fa9fa170c9a95d8843a73a886a521f8e02e380f4240a66b1cb0f90ae831630a3f97bb2c6549e87504ceba886863964f58013d5d1d8038aefc61404e96b9005b2ce28301073c32422196158f7a273138cd32238522c26d0338c9902bdc0e50733e7f932a7ece5a845aa6d927b4c11545b12064142942dacceeb07800800af8240902ea66bac038654e26442a6090e2a26884446d5446992708064165020c99514203f92a61043b0245e86c85feb3f2167b03817238852880312c510782dd9805710470471ab25297951258820240a25e8da7024657c25872b30a1940c40500d22f80a21a08e27ca7914a1020c01728f87a808018188 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x2224755c9273ea0c1bffe030348aba4646a412e60a1f7e98db4634c251715d6428615a1755931435549dc56124efea29cf22a881a8228899ec398399f2160e50100d2abb41097411a5d722b5c7a080fe9fd06e4e9e9dc0cdb9c42292c2e777280fb737f2867d05e33cef9906ac47feec587dc9cdc78a2884efad32b37735bce8591888f16f67ffd6786fa4826bfe57e7a91f2ffb02b43ee575649dd00871d1002016f5b8096bc3644aa70ff08c3e0fa658ece4c5a83b6b2a1000ee5940ea278c40a22935866ced04157f4f14d14da3e874d68a42052d7a7731d20e52a6efa4e42f26fd1d81761800bfad72e91c01e08a05563999a1081c0182a534e81801c10c := by decide
  have h01 : checkChunk [176, 211, 485, 606, 1216, 1309, 1600, 2149, 2150, 2502, 2584, 2875, 3406, 3829, 3877, 3910, 4000] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0xe80c1efe993cda2597897429848c8967e5ca088426d1168918837fa8a2181344916c994288312e6339546c4e7e84e0855692601307b16e1741d6f52b06074200aa50884c41431d6554085c01a7891a9fa2bd34e990e13a0aa939a28958180d8504a01084f0af020f06005a709a3993b980f22ea13d69201aebb8b3b2917413035e4087120157c8851afab2205d1104529103766514a10ab4182c0a35c47f444230430269607c752b332006178240f96ff7300e5aa5192818a82523114b341c467af392a02010b544afa1e03e5487b542028952560401e2633820afae7a3bd100033807ba0f610216ea8858416006184204e814ea0180040a002b3400e004090 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_13_0, by rw [hx1]; exact chunk_13_1⟩
  have h23 : checkChunk [176, 211, 485, 606, 1216, 1309, 1600, 2149, 2150, 2502, 2584, 2875, 3406, 3829, 3877, 3910, 4000] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x4e568cb1a286e468029569fa9fa170c9a95d8843a73a886a521f8e02e380f4240a66b1cb0f90ae831630a3f97bb2c6549e87504ceba886863964f58013d5d1d8038aefc61404e96b9005b2ce28301073c32422196158f7a273138cd32238522c26d0338c9902bdc0e50733e7f932a7ece5a845aa6d927b4c11545b12064142942dacceeb07800800af8240902ea66bac038654e26442a6090e2a26884446d5446992708064165020c99514203f92a61043b0245e86c85feb3f2167b03817238852880312c510782dd9805710470471ab25297951258820240a25e8da7024657c25872b30a1940c40500d22f80a21a08e27ca7914a1020c01728f87a808018188 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_13_2, by rw [hx2]; exact chunk_13_3⟩
  change checkChunk [176, 211, 485, 606, 1216, 1309, 1600, 2149, 2150, 2502, 2584, 2875, 3406, 3829, 3877, 3910, 4000] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0xe80c1efe993cda2597897429848c8967e5ca088426d1168918837fa8a2181344916c994288312e6339546c4e7e84e0855692601307b16e1741d6f52b06074200aa50884c41431d6554085c01a7891a9fa2bd34e990e13a0aa939a28958180d8504a01084f0af020f06005a709a3993b980f22ea13d69201aebb8b3b2917413035e4087120157c8851afab2205d1104529103766514a10ab4182c0a35c47f444230430269607c752b332006178240f96ff7300e5aa5192818a82523114b341c467af392a02010b544afa1e03e5487b542028952560401e2633820afae7a3bd100033807ba0f610216ea8858416006184204e814ea0180040a002b3400e004090 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_13_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (176, 0xfcee12a0d0, [0, 2, 3, 68, 51, 5, 14, 64, 78], [0, 2, 3, 68, 51, 5, 14, 64, 78], [0, 2, 3, 68, 51, 5, 14, 64, 78]),
  (211, 0x151176b8b0, [0, 3, 5, 9, 59, 16, 6, 7, 14, 25, 72, 12], [0, 3, 5, 9, 59, 16, 6, 7, 14, 25, 72, 12], [0, 3, 5, 9, 59, 16, 6, 7, 14, 25, 72, 12]),
  (485, 0x19679eb678, [0, 1, 5, 25, 58, 6, 61, 18, 64, 63, 20, 53], [0, 1, 5, 25, 58, 6, 61, 18, 64, 63, 20, 53], [0, 1, 5, 25, 58, 6, 61, 18, 64, 63, 20, 53]),
  (606, 0xd51e3faba4, [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14]),
  (1216, 0xd2cd76a432, [0, 1, 2, 50, 3, 18, 29, 34, 27, 40], [0, 1, 2, 50, 3, 25, 34, 29, 27, 40], [0, 1, 2, 50, 3, 6, 34, 25, 29, 40, 27]),
  (1309, 0xb7789fb38a, [0, 5, 6, 14, 78, 7, 36, 67, 41, 48, 31, 82, 18], [0, 5, 6, 14, 78, 7, 36, 67, 31, 48, 82, 65], [0, 5, 6, 14, 78, 7, 36, 67, 31, 48, 82, 65]),
  (1600, 0x1bb19ea426, [0, 3, 4, 18, 5, 17, 51, 22, 39, 24, 82, 29, 35], [0, 3, 4, 30, 39, 5, 22, 44, 6, 24, 29, 51], [0, 3, 4, 18, 5, 22, 29, 82, 24, 35]),
  (2149, 0xc620d0b261, [0, 4, 6, 34, 7, 32, 36, 16, 33, 40, 49, 81, 8], [0, 4, 6, 34, 7, 32, 36, 16, 65, 37, 58, 81, 8], [0, 4, 6, 50, 68, 58, 7, 32, 81, 40, 16, 73]),
  (2150, 0xce0679aa61, [0, 1, 3, 18, 5, 6, 24, 63, 48, 30, 71], [0, 1, 3, 33, 41, 14, 5, 71, 6, 48, 63], [0, 1, 3, 18, 5, 6, 24, 71, 37, 48, 15, 46]),
  (2502, 0xd25432ae39, [0, 1, 3, 41, 61, 6, 22, 25, 62], [0, 1, 3, 41, 61, 6, 22, 25, 62], [0, 1, 3, 41, 61, 6, 22, 25, 62]),
  (2584, 0x3ce893a185, [0, 5, 6, 26, 50, 68, 83], [0, 5, 6, 26, 50, 68, 83], [0, 5, 6, 26, 50, 68, 83]),
  (2875, 0x62cf78bdcd, [0, 1, 5, 23, 66, 25, 6, 9, 44, 14, 64, 7], [0, 1, 5, 23, 66, 25, 6, 78, 9, 44, 64, 68], [0, 1, 5, 82, 6, 14, 64, 68, 78]),
  (3406, 0xcdf30ab2b, [0, 2, 4, 62, 23, 43, 5, 42, 64, 68, 78], [0, 2, 4, 62, 23, 43, 5, 42, 64, 68, 78], [0, 2, 4, 62, 23, 43, 5, 42, 64, 68, 78]),
  (3829, 0xc0a691b6f7, [0, 3, 5, 6, 14, 64, 68, 78], [0, 3, 5, 6, 14, 64, 68, 78], [0, 3, 5, 6, 14, 64, 68, 78]),
  (3877, 0xac60d9b24f, [0, 1, 2, 76, 5, 71, 34, 40, 73, 56, 63, 81], [0, 1, 2, 76, 5, 71, 57, 65, 73, 81, 16, 40], [0, 1, 2, 81, 5, 71, 34, 40, 16, 14, 11, 41]),
  (3910, 0x459fbdaa2f, [0, 5, 6, 14, 78, 7, 9, 32, 39, 36, 13, 19], [0, 5, 6, 14, 78, 7, 9, 32, 39, 36, 13, 19], [0, 5, 6, 14, 78, 7, 9, 32, 39, 36, 13, 19]),
  (4000, 0x252f1da05f, [0, 1, 5, 23, 38, 66, 46], [0, 1, 5, 23, 38, 66, 46], [0, 1, 5, 23, 38, 66, 46]),
]
private theorem chunk_13_hits_killed :
    ([176, 211, 485, 606, 1216, 1309, 1600, 2149, 2150, 2502, 2584, 2875, 3406, 3829, 3877, 3910, 4000]).all (fun idx12 =>
      chunk_13_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x7be3d0a000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((13 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x7be3d0a000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 13 = 13 from rfl, baseQ_eq_13]
  have hseq : evalSliceS ((13 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0xe80c1efe993cda2597897429848c8967e5ca088426d1168918837fa8a2181344916c994288312e6339546c4e7e84e0855692601307b16e1741d6f52b06074200aa50884c41431d6554085c01a7891a9fa2bd34e990e13a0aa939a28958180d8504a01084f0af020f06005a709a3993b980f22ea13d69201aebb8b3b2917413035e4087120157c8851afab2205d1104529103766514a10ab4182c0a35c47f444230430269607c752b332006178240f96ff7300e5aa5192818a82523114b341c467af392a02010b544afa1e03e5487b542028952560401e2633820afae7a3bd100033807ba0f610216ea8858416006184204e814ea0180040a002b3400e004090 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 13 = 13 from rfl, baseS_eq_13]
  have hcc := checkChunk_spec [176, 211, 485, 606, 1216, 1309, 1600, 2149, 2150, 2502, 2584, 2875, 3406, 3829, 3877, 3910, 4000] S_INNER 0 0xe80c1efe993cda2597897429848c8967e5ca088426d1168918837fa8a2181344916c994288312e6339546c4e7e84e0855692601307b16e1741d6f52b06074200aa50884c41431d6554085c01a7891a9fa2bd34e990e13a0aa939a28958180d8504a01084f0af020f06005a709a3993b980f22ea13d69201aebb8b3b2917413035e4087120157c8851afab2205d1104529103766514a10ab4182c0a35c47f444230430269607c752b332006178240f96ff7300e5aa5192818a82523114b341c467af392a02010b544afa1e03e5487b542028952560401e2633820afae7a3bd100033807ba0f610216ea8858416006184204e814ea0180040a002b3400e004090 chunk_13 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((13 <<< 12) ||| idx12)) (evalSliceS ((13 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([176, 211, 485, 606, 1216, 1309, 1600, 2149, 2150, 2502, 2584, 2875, 3406, 3829, 3877, 3910, 4000] : List Nat) := by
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

private theorem baseQ_eq_14 : evalListXor B_OUTER.reverse 14 0 = 0x41cbddc000 := by decide
private theorem baseS_eq_14 : evalListXor S_OUTER.reverse 14 0 = 0x187c604a6e027409c1900f890c733de0c586450271c801ca6d941020f4633ce060088f1fc87fbbc9a9ff69be943c62a428b38090c30d288e3afe288b341bf0806ebfe47896f68c445822b652da3dc2700b8e9c28f57b9cd71afcb6abc748f244585500badf994a742b22c6494b796a5019f01003e55cb85c713e8f8304aed64075c32f6d8c9d6bd9671f2abf8179f9993a9e059934a2944d3a826180cd3625d428f44b26f60cd56196e0d394c516ac04de8a74fcb84e07123b22143af0b732105090ea99c3013ea5d800fc29917c30073599d81d4b6ba0a1125600c87257855c7dc7877ca0f00a4046889dae8661600277cb5104809a0a202aa28a2b9a418180 := by decide
private theorem chunk_14_0 : checkChunk [385, 482, 703, 1017, 1487, 1729, 1810, 1970, 2007, 2356, 2796, 2948, 3015, 3370, 3416, 4007, 4010] S_INNER_10 0 0x187c604a6e027409c1900f890c733de0c586450271c801ca6d941020f4633ce060088f1fc87fbbc9a9ff69be943c62a428b38090c30d288e3afe288b341bf0806ebfe47896f68c445822b652da3dc2700b8e9c28f57b9cd71afcb6abc748f244585500badf994a742b22c6494b796a5019f01003e55cb85c713e8f8304aed64075c32f6d8c9d6bd9671f2abf8179f9993a9e059934a2944d3a826180cd3625d428f44b26f60cd56196e0d394c516ac04de8a74fcb84e07123b22143af0b732105090ea99c3013ea5d800fc29917c30073599d81d4b6ba0a1125600c87257855c7dc7877ca0f00a4046889dae8661600277cb5104809a0a202aa28a2b9a418180 = true := by decide
private theorem chunk_14_1 : checkChunk [385, 482, 703, 1017, 1487, 1729, 1810, 1970, 2007, 2356, 2796, 2948, 3015, 3370, 3416, 4007, 4010] S_INNER_10 1 0x740e99a75ef77a6dd8fa8643a758f76f2a7fdfa7dcedf738e4cdaae0469295a0420f64c3927c017feb520f26cb614ed97916785d80872691efa35e92d5d82f087d382105c3fb113e6df0262935ad52fd577ad07f0abeabb8d02b18ea2797d740713204c4c0e6f257f2ca6ca81e0c3350a4259c644f44eb948fc7e62275da283c01776977e47a9c0fb0f2ceadc421c5d290077e8052540ca141ccdad8810121906170ce1e9b71462515d2c84476ba05b2c5d6b46796bd33d314039dd3884a361442bac0be807dab8c14ffe42d0735e24464662b0e6bcefaf229a1e640a49c44c47766515180121e00a928cdbf904120065557118980901a20da88396b8a41c104 = true := by decide
private theorem chunk_14_2 : checkChunk [385, 482, 703, 1017, 1487, 1729, 1810, 1970, 2007, 2356, 2796, 2948, 3015, 3370, 3416, 4007, 4010] S_INNER_10 2 0x58aa2d1425175dc39a7df1310b9a85bf12876dc9949f98c8ae03a9d89dc249f02378f740ef6c07ac8c5a8c830866eaf8e35df6dd18deb8e97787b25997ae55786790033a46e654f99d67815ce87543aa32816d7f0d2d78d5c37ca05070f120b02ecf323e099107943e45f009bbe85487645777439b185111ced15faa2bf8d5e46d8be9f7ab081f519932c10daa0e82701008661d01aa22ef752a87abd53704d462620b80041d4213ec47c7d582a005826249504794d7ca788e8121bbdc13505c65b7d0a104104ddc4b7ab53a33303af8309834690ea39ea32bf1e2e8e5d05d3058732c37a1921621782d3ad29a40a108704fa95e81800661f82fbec39c404098 = true := by decide
private theorem chunk_14_3 : checkChunk [385, 482, 703, 1017, 1487, 1729, 1810, 1970, 2007, 2356, 2796, 2948, 3015, 3370, 3416, 4007, 4010] S_INNER_10 3 0x34d8d4f915e253a7831778fba0b14f30fd7ef76c39ba6e3a275a13182f33e0b0017f1c9cb56fbd1acef7ea1b573bc685b2f80e105b54b6f6a2dac440766d8af07417c64713ebc983a8b5112707e5d3276e752128f2e84fba09ab0e11902e05b407a8364016eebfb7e7ad5ae8ee9d0d87d982fb24310002d93028360b5a8c2b98193fafedc3efe8874edf251fef56be3bba911d04675cba030e643cf3990000902be68eb86960d1576f75dc05310cac34791590dcba24feb9a1a0a852a4ee5458779dfa86476cd8f58785ad3ea579e8bb6167c77a2e06c4f010060460331b9ca852d2fa1a81700261978d6ac38c60e10c52d3e9d3818a166108050d838c40001c = true := by decide
theorem chunk_14 : checkChunk [385, 482, 703, 1017, 1487, 1729, 1810, 1970, 2007, 2356, 2796, 2948, 3015, 3370, 3416, 4007, 4010] S_INNER 0 0x187c604a6e027409c1900f890c733de0c586450271c801ca6d941020f4633ce060088f1fc87fbbc9a9ff69be943c62a428b38090c30d288e3afe288b341bf0806ebfe47896f68c445822b652da3dc2700b8e9c28f57b9cd71afcb6abc748f244585500badf994a742b22c6494b796a5019f01003e55cb85c713e8f8304aed64075c32f6d8c9d6bd9671f2abf8179f9993a9e059934a2944d3a826180cd3625d428f44b26f60cd56196e0d394c516ac04de8a74fcb84e07123b22143af0b732105090ea99c3013ea5d800fc29917c30073599d81d4b6ba0a1125600c87257855c7dc7877ca0f00a4046889dae8661600277cb5104809a0a202aa28a2b9a418180 = true := by
  have hx0 : (0x187c604a6e027409c1900f890c733de0c586450271c801ca6d941020f4633ce060088f1fc87fbbc9a9ff69be943c62a428b38090c30d288e3afe288b341bf0806ebfe47896f68c445822b652da3dc2700b8e9c28f57b9cd71afcb6abc748f244585500badf994a742b22c6494b796a5019f01003e55cb85c713e8f8304aed64075c32f6d8c9d6bd9671f2abf8179f9993a9e059934a2944d3a826180cd3625d428f44b26f60cd56196e0d394c516ac04de8a74fcb84e07123b22143af0b732105090ea99c3013ea5d800fc29917c30073599d81d4b6ba0a1125600c87257855c7dc7877ca0f00a4046889dae8661600277cb5104809a0a202aa28a2b9a418180 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x58aa2d1425175dc39a7df1310b9a85bf12876dc9949f98c8ae03a9d89dc249f02378f740ef6c07ac8c5a8c830866eaf8e35df6dd18deb8e97787b25997ae55786790033a46e654f99d67815ce87543aa32816d7f0d2d78d5c37ca05070f120b02ecf323e099107943e45f009bbe85487645777439b185111ced15faa2bf8d5e46d8be9f7ab081f519932c10daa0e82701008661d01aa22ef752a87abd53704d462620b80041d4213ec47c7d582a005826249504794d7ca788e8121bbdc13505c65b7d0a104104ddc4b7ab53a33303af8309834690ea39ea32bf1e2e8e5d05d3058732c37a1921621782d3ad29a40a108704fa95e81800661f82fbec39c404098 := by decide
  have hx1 : (0x187c604a6e027409c1900f890c733de0c586450271c801ca6d941020f4633ce060088f1fc87fbbc9a9ff69be943c62a428b38090c30d288e3afe288b341bf0806ebfe47896f68c445822b652da3dc2700b8e9c28f57b9cd71afcb6abc748f244585500badf994a742b22c6494b796a5019f01003e55cb85c713e8f8304aed64075c32f6d8c9d6bd9671f2abf8179f9993a9e059934a2944d3a826180cd3625d428f44b26f60cd56196e0d394c516ac04de8a74fcb84e07123b22143af0b732105090ea99c3013ea5d800fc29917c30073599d81d4b6ba0a1125600c87257855c7dc7877ca0f00a4046889dae8661600277cb5104809a0a202aa28a2b9a418180 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x740e99a75ef77a6dd8fa8643a758f76f2a7fdfa7dcedf738e4cdaae0469295a0420f64c3927c017feb520f26cb614ed97916785d80872691efa35e92d5d82f087d382105c3fb113e6df0262935ad52fd577ad07f0abeabb8d02b18ea2797d740713204c4c0e6f257f2ca6ca81e0c3350a4259c644f44eb948fc7e62275da283c01776977e47a9c0fb0f2ceadc421c5d290077e8052540ca141ccdad8810121906170ce1e9b71462515d2c84476ba05b2c5d6b46796bd33d314039dd3884a361442bac0be807dab8c14ffe42d0735e24464662b0e6bcefaf229a1e640a49c44c47766515180121e00a928cdbf904120065557118980901a20da88396b8a41c104 := by decide
  have hx2 : (0x58aa2d1425175dc39a7df1310b9a85bf12876dc9949f98c8ae03a9d89dc249f02378f740ef6c07ac8c5a8c830866eaf8e35df6dd18deb8e97787b25997ae55786790033a46e654f99d67815ce87543aa32816d7f0d2d78d5c37ca05070f120b02ecf323e099107943e45f009bbe85487645777439b185111ced15faa2bf8d5e46d8be9f7ab081f519932c10daa0e82701008661d01aa22ef752a87abd53704d462620b80041d4213ec47c7d582a005826249504794d7ca788e8121bbdc13505c65b7d0a104104ddc4b7ab53a33303af8309834690ea39ea32bf1e2e8e5d05d3058732c37a1921621782d3ad29a40a108704fa95e81800661f82fbec39c404098 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x34d8d4f915e253a7831778fba0b14f30fd7ef76c39ba6e3a275a13182f33e0b0017f1c9cb56fbd1acef7ea1b573bc685b2f80e105b54b6f6a2dac440766d8af07417c64713ebc983a8b5112707e5d3276e752128f2e84fba09ab0e11902e05b407a8364016eebfb7e7ad5ae8ee9d0d87d982fb24310002d93028360b5a8c2b98193fafedc3efe8874edf251fef56be3bba911d04675cba030e643cf3990000902be68eb86960d1576f75dc05310cac34791590dcba24feb9a1a0a852a4ee5458779dfa86476cd8f58785ad3ea579e8bb6167c77a2e06c4f010060460331b9ca852d2fa1a81700261978d6ac38c60e10c52d3e9d3818a166108050d838c40001c := by decide
  have h01 : checkChunk [385, 482, 703, 1017, 1487, 1729, 1810, 1970, 2007, 2356, 2796, 2948, 3015, 3370, 3416, 4007, 4010] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x187c604a6e027409c1900f890c733de0c586450271c801ca6d941020f4633ce060088f1fc87fbbc9a9ff69be943c62a428b38090c30d288e3afe288b341bf0806ebfe47896f68c445822b652da3dc2700b8e9c28f57b9cd71afcb6abc748f244585500badf994a742b22c6494b796a5019f01003e55cb85c713e8f8304aed64075c32f6d8c9d6bd9671f2abf8179f9993a9e059934a2944d3a826180cd3625d428f44b26f60cd56196e0d394c516ac04de8a74fcb84e07123b22143af0b732105090ea99c3013ea5d800fc29917c30073599d81d4b6ba0a1125600c87257855c7dc7877ca0f00a4046889dae8661600277cb5104809a0a202aa28a2b9a418180 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_14_0, by rw [hx1]; exact chunk_14_1⟩
  have h23 : checkChunk [385, 482, 703, 1017, 1487, 1729, 1810, 1970, 2007, 2356, 2796, 2948, 3015, 3370, 3416, 4007, 4010] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x58aa2d1425175dc39a7df1310b9a85bf12876dc9949f98c8ae03a9d89dc249f02378f740ef6c07ac8c5a8c830866eaf8e35df6dd18deb8e97787b25997ae55786790033a46e654f99d67815ce87543aa32816d7f0d2d78d5c37ca05070f120b02ecf323e099107943e45f009bbe85487645777439b185111ced15faa2bf8d5e46d8be9f7ab081f519932c10daa0e82701008661d01aa22ef752a87abd53704d462620b80041d4213ec47c7d582a005826249504794d7ca788e8121bbdc13505c65b7d0a104104ddc4b7ab53a33303af8309834690ea39ea32bf1e2e8e5d05d3058732c37a1921621782d3ad29a40a108704fa95e81800661f82fbec39c404098 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_14_2, by rw [hx2]; exact chunk_14_3⟩
  change checkChunk [385, 482, 703, 1017, 1487, 1729, 1810, 1970, 2007, 2356, 2796, 2948, 3015, 3370, 3416, 4007, 4010] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x187c604a6e027409c1900f890c733de0c586450271c801ca6d941020f4633ce060088f1fc87fbbc9a9ff69be943c62a428b38090c30d288e3afe288b341bf0806ebfe47896f68c445822b652da3dc2700b8e9c28f57b9cd71afcb6abc748f244585500badf994a742b22c6494b796a5019f01003e55cb85c713e8f8304aed64075c32f6d8c9d6bd9671f2abf8179f9993a9e059934a2944d3a826180cd3625d428f44b26f60cd56196e0d394c516ac04de8a74fcb84e07123b22143af0b732105090ea99c3013ea5d800fc29917c30073599d81d4b6ba0a1125600c87257855c7dc7877ca0f00a4046889dae8661600277cb5104809a0a202aa28a2b9a418180 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_14_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (385, 0x178a59d418, [0, 3, 5, 22, 73, 11, 40, 81, 16, 58], [0, 3, 5, 22, 73, 11, 40, 81, 16, 58], [0, 3, 5, 22, 73, 11, 40, 81, 16, 58]),
  (482, 0xfe753dcc78, [0, 3, 5, 9, 63, 6, 48, 14, 7, 78, 24, 27, 44, 37], [0, 3, 5, 9, 63, 6, 48, 14, 7, 31, 27, 37, 55, 20, 24], [0, 3, 5, 9, 63, 6, 48, 14, 20, 27, 24, 78, 44, 61]),
  (703, 0x52bc3cdbd4, [0, 4, 5, 78, 14, 12, 72, 29, 79, 47, 74], [0, 4, 5, 68, 6, 12, 57, 74, 72, 47, 79], [0, 4, 5, 68, 6, 12, 41, 24, 29, 72, 79, 47, 74]),
  (1017, 0x2e5ed7d5fc, [0, 4, 6, 34, 9, 62, 61, 22, 25], [0, 4, 6, 50, 68, 58, 9, 37, 12, 25, 55, 22], [0, 4, 6, 34, 9, 62, 61, 22, 25]),
  (1487, 0xf5a2fedb3a, [0, 4, 6, 58, 9, 15, 73, 37, 47, 72, 74, 16], [0, 4, 6, 58, 9, 15, 73, 74, 24, 72, 47, 21], [0, 4, 6, 68, 17, 26, 9, 15, 47, 41, 19, 72, 62]),
  (1729, 0x7dca50d436, [0, 3, 6, 7, 22, 32, 39, 73, 63, 58, 16, 81, 40], [0, 3, 6, 7, 16, 32, 71, 54, 73, 34, 40, 81, 49], [0, 3, 6, 7, 16, 25, 84, 58, 73, 81, 40]),
  (1810, 0x192ab1c88e, [0, 2, 3, 5, 41, 42, 71], [0, 2, 3, 5, 41, 42, 71], [0, 2, 3, 5, 41, 42, 71]),
  (1970, 0xf6abdc8de, [0, 6, 7, 36, 66, 9, 20, 65, 21, 61, 32, 34], [0, 6, 7, 36, 66, 9, 20, 65, 21, 61, 32, 34], [0, 6, 7, 36, 66, 9, 20, 65, 21, 61, 32, 34]),
  (2007, 0x2dafbddabe, [0, 6, 18, 61, 62, 23, 40, 57, 74], [0, 6, 18, 61, 62, 23, 40, 57, 74], [0, 6, 18, 61, 62, 23, 40, 57, 74]),
  (2356, 0xcc9d56c6c9, [0, 1, 2, 50, 3, 15, 78, 63, 18, 69, 26, 41], [0, 1, 2, 50, 3, 15, 78, 63, 18, 68, 30, 69], [0, 1, 2, 50, 3, 15, 78, 63, 18, 69, 26, 41]),
  (2796, 0xe91b93c375, [0, 1, 2, 31, 5, 42, 52, 35, 23, 37, 45, 78], [0, 1, 2, 31, 5, 42, 52, 35, 23, 37, 45, 78], [0, 1, 2, 31, 5, 42, 52, 35, 23, 37, 45, 78]),
  (2948, 0xc8bf75c61d, [0, 6, 7, 82, 9, 67, 74, 69, 42, 80], [0, 6, 7, 28, 9, 67, 17, 36, 80, 42, 69, 55], [0, 6, 7, 28, 9, 67, 69, 74, 42, 80]),
  (3015, 0x7d5314de3d, [0, 2, 3, 17, 68, 48, 4, 62, 16, 9, 6, 55, 52], [0, 2, 3, 17, 68, 48, 4, 62, 16, 52, 6, 55, 36], [0, 2, 3, 17, 68, 48, 4, 62, 16, 52, 6, 55, 36]),
  (3370, 0x232f7c94b, [0, 1, 4, 18, 33, 61, 41], [0, 1, 4, 18, 33, 61, 41], [0, 1, 4, 18, 33, 61, 41]),
  (3416, 0x6c8097c1ab, [0, 6, 7, 66, 11, 30, 61, 47, 81, 76, 53, 35], [0, 6, 7, 66, 11, 30, 76, 35, 68, 53], [0, 6, 7, 66, 11, 30, 68, 35, 76, 53]),
  (4007, 0xc23dbeda5f, [0, 3, 5, 6, 14, 78, 15, 24, 74], [0, 3, 5, 6, 14, 78, 15, 24, 74], [0, 3, 5, 6, 14, 78, 15, 24, 74]),
  (4010, 0xcb4e1fc95f, [0, 4, 6, 51, 68, 58, 7, 30, 10, 18, 41, 33], [0, 4, 6, 51, 68, 58, 7, 30, 18, 41, 33], [0, 4, 6, 83, 7, 18, 30, 41, 33, 61]),
]
private theorem chunk_14_hits_killed :
    ([385, 482, 703, 1017, 1487, 1729, 1810, 1970, 2007, 2356, 2796, 2948, 3015, 3370, 3416, 4007, 4010]).all (fun idx12 =>
      chunk_14_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x41cbddc000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((14 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x41cbddc000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 14 = 14 from rfl, baseQ_eq_14]
  have hseq : evalSliceS ((14 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x187c604a6e027409c1900f890c733de0c586450271c801ca6d941020f4633ce060088f1fc87fbbc9a9ff69be943c62a428b38090c30d288e3afe288b341bf0806ebfe47896f68c445822b652da3dc2700b8e9c28f57b9cd71afcb6abc748f244585500badf994a742b22c6494b796a5019f01003e55cb85c713e8f8304aed64075c32f6d8c9d6bd9671f2abf8179f9993a9e059934a2944d3a826180cd3625d428f44b26f60cd56196e0d394c516ac04de8a74fcb84e07123b22143af0b732105090ea99c3013ea5d800fc29917c30073599d81d4b6ba0a1125600c87257855c7dc7877ca0f00a4046889dae8661600277cb5104809a0a202aa28a2b9a418180 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 14 = 14 from rfl, baseS_eq_14]
  have hcc := checkChunk_spec [385, 482, 703, 1017, 1487, 1729, 1810, 1970, 2007, 2356, 2796, 2948, 3015, 3370, 3416, 4007, 4010] S_INNER 0 0x187c604a6e027409c1900f890c733de0c586450271c801ca6d941020f4633ce060088f1fc87fbbc9a9ff69be943c62a428b38090c30d288e3afe288b341bf0806ebfe47896f68c445822b652da3dc2700b8e9c28f57b9cd71afcb6abc748f244585500badf994a742b22c6494b796a5019f01003e55cb85c713e8f8304aed64075c32f6d8c9d6bd9671f2abf8179f9993a9e059934a2944d3a826180cd3625d428f44b26f60cd56196e0d394c516ac04de8a74fcb84e07123b22143af0b732105090ea99c3013ea5d800fc29917c30073599d81d4b6ba0a1125600c87257855c7dc7877ca0f00a4046889dae8661600277cb5104809a0a202aa28a2b9a418180 chunk_14 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((14 <<< 12) ||| idx12)) (evalSliceS ((14 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([385, 482, 703, 1017, 1487, 1729, 1810, 1970, 2007, 2356, 2796, 2948, 3015, 3370, 3416, 4007, 4010] : List Nat) := by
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

private theorem baseQ_eq_15 : evalListXor B_OUTER.reverse 15 0 = 0x2bc2b4e000 := by decide
private theorem baseS_eq_15 : evalListXor S_OUTER.reverse 15 0 = 0x3e5e0c2115e52a55a962d51ab87a5ab4813fca3eb9ae66727d8b25682c33ecb40f7ce80456753faa9ae5e68da5dbdcb1a3557a480385b27e02d8713aa328128006107e8562e64102d28d105c27c812870206a2009031472a66972f23abd3a7400a96d0336debd3e491d021d814c2bba5cdda5222db2a10425c1b2fe1869fd470422de598b9fc0c7f48ad601bc57435c5a99923375515900a5308c1bbd855e4c002767990306f5631b730c0a080a0638e7d7be1bd021bf8e92aa1de315c7b53c42527d3a757712fa587b78e01e44a5951109d81e454417cd4b19a02aaa1e935542222951561121e4147dd97ae862041942889d44661181a41327fbfea9a00c114 := by decide
private theorem chunk_15_0 : checkChunk [220, 290, 972, 1167, 1375, 1505, 1758, 1948, 2548, 3032, 3546, 3767, 3844, 3851, 4066] S_INNER_10 0 0x3e5e0c2115e52a55a962d51ab87a5ab4813fca3eb9ae66727d8b25682c33ecb40f7ce80456753faa9ae5e68da5dbdcb1a3557a480385b27e02d8713aa328128006107e8562e64102d28d105c27c812870206a2009031472a66972f23abd3a7400a96d0336debd3e491d021d814c2bba5cdda5222db2a10425c1b2fe1869fd470422de598b9fc0c7f48ad601bc57435c5a99923375515900a5308c1bbd855e4c002767990306f5631b730c0a080a0638e7d7be1bd021bf8e92aa1de315c7b53c42527d3a757712fa587b78e01e44a5951109d81e454417cd4b19a02aaa1e935542222951561121e4147dd97ae862041942889d44661181a41327fbfea9a00c114 = true := by decide
private theorem chunk_15_1 : checkChunk [220, 290, 972, 1167, 1375, 1505, 1758, 1948, 2548, 3032, 3546, 3767, 3844, 3851, 4066] S_INNER_10 1 0x522cf5cc25102431b0085cd01351903b6ec6509b148b9080f4d29fa89ec245f42d7b03d80c76851cd8488015fa86f0ccf2f08285400fbc61d785072342ebcd081597bbf837ebdc78e75f8027c858820a5ef2ee576ff47045ac4081624b0c824423f1d44d72946bc748388b3941b7e2a5700fde457132438aa2e24640f7eb2a0c3699a382d11bfba99f408409802c098e0300582e33e308e628467ae39462e0844bf2fca85d12c5753402db70330cca38662721262ce8cc28058057d8248657c0370df980140dba8c4b48960572038b12416272f774e426878a6de4227722f4cc2883433841f00a01a87dc7bf900001900a1594cb61120a41c2550caa8a008190 = true := by decide
private theorem chunk_15_2 : checkChunk [220, 290, 972, 1167, 1375, 1505, 1758, 1948, 2548, 3032, 3546, 3767, 3844, 3851, 4066] S_INNER_10 2 0x7e88417f5ef0039ff28f2ba2bf93e2eb563ee2f55cf9ff70be1c9c90459299a44c0c905b716683cfbf4003b0398154ed68bb0c05d85622194fa1ebe8009db7780f3f99c7b2f699bf17c827521580935d3b0953576867a328bf1739d81c6a75b47c0ce2b7bbe39e0484b71798e4538572b07d3562a56ef90fe3f4ffc8a9c9d7d45a6523029e6978f7b6808ba9ee034e2c830f40b3601d26a81ca02790c054c5c048e03936c27ec143cd97d4e1c716ca08c1b8c5062e8235839f02ebb070df31881000e99f90605cdc14cdc712460653ae159c6d90118942d6883de08a366eed3807963e5e60700220797830d29a01809e2f0d2c1c60021600e0f28b029c01000c = true := by decide
private theorem chunk_15_3 : checkChunk [220, 290, 972, 1167, 1375, 1505, 1758, 1948, 2548, 3032, 3546, 3767, 3844, 3851, 4066] S_INNER_10 3 0x12fab8926e050dfbebe5a26814b82864b9c77850f1dc098237452650f76330e46e0b7b872b653979fded652866dc7890391ef4c89bdc2c069afc9df1e15e68f01cb85cbae7fb04c5221ab729fa1003d067fd1f0097a2944775c09799fcb550b0556be6c9a49c26275d5fbd79b126dc720da8b9050f76aac71d0d9669d8bd29a82ed16518f68e8f21616d6fbbab5b726729963baa06ebbe4467ee9cc88c63c1840164bc0eaf0352074ea5cf3174ba63bedae4059d00710142b02362590822358c022ac3b8d31cc9f5d832df16d04f81ed44639e83312c1885b3ca0602e0a52ca00d37e8734092166096d860c38c21c09a0d916c916008060010d838428c014088 = true := by decide
theorem chunk_15 : checkChunk [220, 290, 972, 1167, 1375, 1505, 1758, 1948, 2548, 3032, 3546, 3767, 3844, 3851, 4066] S_INNER 0 0x3e5e0c2115e52a55a962d51ab87a5ab4813fca3eb9ae66727d8b25682c33ecb40f7ce80456753faa9ae5e68da5dbdcb1a3557a480385b27e02d8713aa328128006107e8562e64102d28d105c27c812870206a2009031472a66972f23abd3a7400a96d0336debd3e491d021d814c2bba5cdda5222db2a10425c1b2fe1869fd470422de598b9fc0c7f48ad601bc57435c5a99923375515900a5308c1bbd855e4c002767990306f5631b730c0a080a0638e7d7be1bd021bf8e92aa1de315c7b53c42527d3a757712fa587b78e01e44a5951109d81e454417cd4b19a02aaa1e935542222951561121e4147dd97ae862041942889d44661181a41327fbfea9a00c114 = true := by
  have hx0 : (0x3e5e0c2115e52a55a962d51ab87a5ab4813fca3eb9ae66727d8b25682c33ecb40f7ce80456753faa9ae5e68da5dbdcb1a3557a480385b27e02d8713aa328128006107e8562e64102d28d105c27c812870206a2009031472a66972f23abd3a7400a96d0336debd3e491d021d814c2bba5cdda5222db2a10425c1b2fe1869fd470422de598b9fc0c7f48ad601bc57435c5a99923375515900a5308c1bbd855e4c002767990306f5631b730c0a080a0638e7d7be1bd021bf8e92aa1de315c7b53c42527d3a757712fa587b78e01e44a5951109d81e454417cd4b19a02aaa1e935542222951561121e4147dd97ae862041942889d44661181a41327fbfea9a00c114 ^^^ 0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118) = 0x7e88417f5ef0039ff28f2ba2bf93e2eb563ee2f55cf9ff70be1c9c90459299a44c0c905b716683cfbf4003b0398154ed68bb0c05d85622194fa1ebe8009db7780f3f99c7b2f699bf17c827521580935d3b0953576867a328bf1739d81c6a75b47c0ce2b7bbe39e0484b71798e4538572b07d3562a56ef90fe3f4ffc8a9c9d7d45a6523029e6978f7b6808ba9ee034e2c830f40b3601d26a81ca02790c054c5c048e03936c27ec143cd97d4e1c716ca08c1b8c5062e8235839f02ebb070df31881000e99f90605cdc14cdc712460653ae159c6d90118942d6883de08a366eed3807963e5e60700220797830d29a01809e2f0d2c1c60021600e0f28b029c01000c := by decide
  have hx1 : (0x3e5e0c2115e52a55a962d51ab87a5ab4813fca3eb9ae66727d8b25682c33ecb40f7ce80456753faa9ae5e68da5dbdcb1a3557a480385b27e02d8713aa328128006107e8562e64102d28d105c27c812870206a2009031472a66972f23abd3a7400a96d0336debd3e491d021d814c2bba5cdda5222db2a10425c1b2fe1869fd470422de598b9fc0c7f48ad601bc57435c5a99923375515900a5308c1bbd855e4c002767990306f5631b730c0a080a0638e7d7be1bd021bf8e92aa1de315c7b53c42527d3a757712fa587b78e01e44a5951109d81e454417cd4b19a02aaa1e935542222951561121e4147dd97ae862041942889d44661181a41327fbfea9a00c114 ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x522cf5cc25102431b0085cd01351903b6ec6509b148b9080f4d29fa89ec245f42d7b03d80c76851cd8488015fa86f0ccf2f08285400fbc61d785072342ebcd081597bbf837ebdc78e75f8027c858820a5ef2ee576ff47045ac4081624b0c824423f1d44d72946bc748388b3941b7e2a5700fde457132438aa2e24640f7eb2a0c3699a382d11bfba99f408409802c098e0300582e33e308e628467ae39462e0844bf2fca85d12c5753402db70330cca38662721262ce8cc28058057d8248657c0370df980140dba8c4b48960572038b12416272f774e426878a6de4227722f4cc2883433841f00a01a87dc7bf900001900a1594cb61120a41c2550caa8a008190 := by decide
  have hx2 : (0x7e88417f5ef0039ff28f2ba2bf93e2eb563ee2f55cf9ff70be1c9c90459299a44c0c905b716683cfbf4003b0398154ed68bb0c05d85622194fa1ebe8009db7780f3f99c7b2f699bf17c827521580935d3b0953576867a328bf1739d81c6a75b47c0ce2b7bbe39e0484b71798e4538572b07d3562a56ef90fe3f4ffc8a9c9d7d45a6523029e6978f7b6808ba9ee034e2c830f40b3601d26a81ca02790c054c5c048e03936c27ec143cd97d4e1c716ca08c1b8c5062e8235839f02ebb070df31881000e99f90605cdc14cdc712460653ae159c6d90118942d6883de08a366eed3807963e5e60700220797830d29a01809e2f0d2c1c60021600e0f28b029c01000c ^^^ 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084) = 0x12fab8926e050dfbebe5a26814b82864b9c77850f1dc098237452650f76330e46e0b7b872b653979fded652866dc7890391ef4c89bdc2c069afc9df1e15e68f01cb85cbae7fb04c5221ab729fa1003d067fd1f0097a2944775c09799fcb550b0556be6c9a49c26275d5fbd79b126dc720da8b9050f76aac71d0d9669d8bd29a82ed16518f68e8f21616d6fbbab5b726729963baa06ebbe4467ee9cc88c63c1840164bc0eaf0352074ea5cf3174ba63bedae4059d00710142b02362590822358c022ac3b8d31cc9f5d832df16d04f81ed44639e83312c1885b3ca0602e0a52ca00d37e8734092166096d860c38c21c09a0d916c916008060010d838428c014088 := by decide
  have h01 : checkChunk [220, 290, 972, 1167, 1375, 1505, 1758, 1948, 2548, 3032, 3546, 3767, 3844, 3851, 4066] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x3e5e0c2115e52a55a962d51ab87a5ab4813fca3eb9ae66727d8b25682c33ecb40f7ce80456753faa9ae5e68da5dbdcb1a3557a480385b27e02d8713aa328128006107e8562e64102d28d105c27c812870206a2009031472a66972f23abd3a7400a96d0336debd3e491d021d814c2bba5cdda5222db2a10425c1b2fe1869fd470422de598b9fc0c7f48ad601bc57435c5a99923375515900a5308c1bbd855e4c002767990306f5631b730c0a080a0638e7d7be1bd021bf8e92aa1de315c7b53c42527d3a757712fa587b78e01e44a5951109d81e454417cd4b19a02aaa1e935542222951561121e4147dd97ae862041942889d44661181a41327fbfea9a00c114 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_15_0, by rw [hx1]; exact chunk_15_1⟩
  have h23 : checkChunk [220, 290, 972, 1167, 1375, 1505, 1758, 1948, 2548, 3032, 3546, 3767, 3844, 3851, 4066] (0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 1 0x7e88417f5ef0039ff28f2ba2bf93e2eb563ee2f55cf9ff70be1c9c90459299a44c0c905b716683cfbf4003b0398154ed68bb0c05d85622194fa1ebe8009db7780f3f99c7b2f699bf17c827521580935d3b0953576867a328bf1739d81c6a75b47c0ce2b7bbe39e0484b71798e4538572b07d3562a56ef90fe3f4ffc8a9c9d7d45a6523029e6978f7b6808ba9ee034e2c830f40b3601d26a81ca02790c054c5c048e03936c27ec143cd97d4e1c716ca08c1b8c5062e8235839f02ebb070df31881000e99f90605cdc14cdc712460653ae159c6d90118942d6883de08a366eed3807963e5e60700220797830d29a01809e2f0d2c1c60021600e0f28b029c01000c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_15_2, by rw [hx2]; exact chunk_15_3⟩
  change checkChunk [220, 290, 972, 1167, 1375, 1505, 1758, 1948, 2548, 3032, 3546, 3767, 3844, 3851, 4066] (0x40d64d5e4b1529ca5bedfeb807e9b85fd70128cbe5579902c397b9f869a175104370785f2713bc6525a5e53d9c5a885ccbee764ddbd390674d799ad2a3b5a5f8092fe742d010d8bdc545370e324881da390ff157f856e402d98016fbb7b9d2f4769a3284d6084de015673640f0913ed77da767407e44e94dbfefd0292f5603a41848c69a27957488fe2debb22b777be92a9663843508b6a24fa8e62b180121004a9640a6f21197727aa7144147b6a986bcc324bb2c99cd6ab5a335812ca4624c35273a38c7117379937a4913a24c0aff0501ec7445c83e0239a7e2209787d86c25b4ab4b01621c613ea5a77c1c21c10a0784f85a011a0c41d28d34e80601c118 :: 0x6c72f9ed30f50e64196a89caab2bca8feff99aa5ad25f6f28959bac0b2f1a9402207ebdc5a03bab642ad66985f5d2c7d51a5f8cd438a0e1fd55d7619e1c3df881387c57d550d9d7a35d2907bef90908d5cf44c57ffc5376fcad7ae41e0df25042967047e1f7fb823d9e8aae155755900bdd58c67aa1853c8fef969a17174fe7c74b4461a68e7f7d6d7ede41245583c4baa997b1966f698ec7b4ebb584c370444498485386d7d934483321bd0b3aca9b61b5cc09b2ef334c12f2189e978fd0404122a2a27437c9529ccff18049649d24351fff31320a55a533bf7e688d6cbc1980aa1d62d20e21440efa0501116204004229c408d000a1000f02ab34010004084 :: S_INNER_10) 0 0x3e5e0c2115e52a55a962d51ab87a5ab4813fca3eb9ae66727d8b25682c33ecb40f7ce80456753faa9ae5e68da5dbdcb1a3557a480385b27e02d8713aa328128006107e8562e64102d28d105c27c812870206a2009031472a66972f23abd3a7400a96d0336debd3e491d021d814c2bba5cdda5222db2a10425c1b2fe1869fd470422de598b9fc0c7f48ad601bc57435c5a99923375515900a5308c1bbd855e4c002767990306f5631b730c0a080a0638e7d7be1bd021bf8e92aa1de315c7b53c42527d3a757712fa587b78e01e44a5951109d81e454417cd4b19a02aaa1e935542222951561121e4147dd97ae862041942889d44661181a41327fbfea9a00c114 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_15_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (220, 0x5265d0e3b0, [0, 1, 3, 26, 70, 30, 6, 16, 58, 73, 81], [0, 1, 3, 18, 4, 6, 21, 16, 73, 81, 13, 51, 7], [0, 1, 3, 18, 4, 6, 21, 16, 58, 81, 38, 45, 7]),
  (290, 0x63e595ec48, [0, 1, 2, 5, 41, 42, 71], [0, 1, 2, 5, 41, 42, 71], [0, 1, 2, 5, 41, 42, 71]),
  (972, 0x4a15b8e73c, [0, 5, 6, 14, 78, 15, 74, 32, 66, 23, 46], [0, 5, 6, 14, 78, 15, 74, 32, 66, 23, 46], [0, 5, 6, 14, 78, 15, 74, 32, 66, 23, 46]),
  (1167, 0x287318ff12, [0, 5, 6, 14, 78, 8, 60, 25, 71, 79, 11, 70, 44, 16], [0, 5, 6, 14, 78, 8, 60, 41, 48, 65, 44, 70, 35], [0, 5, 6, 14, 78, 8, 60, 12, 72, 13, 44, 35, 70, 33, 42]),
  (1375, 0x44b550fbaa, [0, 4, 5, 17, 51, 50, 7, 24, 22, 29, 82], [0, 4, 5, 17, 51, 50, 7, 16, 22, 29, 82, 24], [0, 4, 5, 17, 51, 50, 7, 24, 22, 9, 29, 67]),
  (1505, 0xc2ed9af07a, [0, 4, 6, 51, 7, 36, 10, 43, 19, 70, 69, 21, 22], [0, 4, 6, 54, 68, 83, 7, 29, 10, 47, 82, 69], [0, 4, 6, 51, 7, 36, 70, 19, 24, 83, 69, 73, 10]),
  (1758, 0x91db35efb6, [0, 6, 7, 66, 11, 30, 68, 35, 76, 53], [0, 6, 7, 66, 11, 30, 61, 47, 81, 76, 53, 35], [0, 6, 7, 66, 11, 30, 76, 35, 68, 53]),
  (1948, 0x3825d9e39e, [0, 3, 6, 24, 13, 16, 61, 25, 40, 81, 73, 21], [0, 3, 6, 15, 13, 16, 18, 49, 40, 58, 73, 34], [0, 3, 6, 15, 13, 49, 66, 58, 25, 16, 81, 29, 51]),
  (2548, 0x510dfee6f9, [0, 5, 6, 14, 78, 7, 10, 44, 48, 30, 71, 63], [0, 5, 6, 14, 78, 7, 23, 31, 48, 30, 71, 44], [0, 5, 6, 14, 78, 7, 46, 38, 63, 30, 71, 48]),
  (3032, 0x914271e5bd, [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80]),
  (3546, 0x52fc94e9bb, [0, 1, 2, 50, 3, 23, 80, 41, 63, 71, 6, 30], [0, 1, 2, 50, 3, 23, 80, 41, 63, 71, 6, 30], [0, 1, 2, 50, 3, 23, 80, 41, 58, 6, 71, 30, 63]),
  (3767, 0x336b5efed7, [0, 2, 5, 71, 24, 65, 6, 63, 73, 8, 16, 78, 36], [0, 2, 5, 71, 24, 65, 6, 63, 9, 78, 16, 8, 14], [0, 2, 5, 71, 24, 65, 6, 63, 73, 8, 16, 78, 36]),
  (3844, 0xb65272e20f, [0, 2, 5, 41, 18, 6, 14, 55, 28, 36, 7, 52], [0, 2, 5, 41, 18, 6, 14, 55, 28, 36, 7, 52], [0, 2, 5, 41, 18, 6, 14, 55, 28, 36, 7, 52]),
  (3851, 0xa107b0f90f, [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58]),
  (4066, 0xd6e2d2e87f, [0, 1, 3, 18, 35, 52, 69], [0, 1, 3, 18, 35, 52, 69], [0, 1, 3, 18, 35, 52, 69]),
]
private theorem chunk_15_hits_killed :
    ([220, 290, 972, 1167, 1375, 1505, 1758, 1948, 2548, 3032, 3546, 3767, 3844, 3851, 4066]).all (fun idx12 =>
      chunk_15_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x2bc2b4e000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((15 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x2bc2b4e000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 15 = 15 from rfl, baseQ_eq_15]
  have hseq : evalSliceS ((15 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x3e5e0c2115e52a55a962d51ab87a5ab4813fca3eb9ae66727d8b25682c33ecb40f7ce80456753faa9ae5e68da5dbdcb1a3557a480385b27e02d8713aa328128006107e8562e64102d28d105c27c812870206a2009031472a66972f23abd3a7400a96d0336debd3e491d021d814c2bba5cdda5222db2a10425c1b2fe1869fd470422de598b9fc0c7f48ad601bc57435c5a99923375515900a5308c1bbd855e4c002767990306f5631b730c0a080a0638e7d7be1bd021bf8e92aa1de315c7b53c42527d3a757712fa587b78e01e44a5951109d81e454417cd4b19a02aaa1e935542222951561121e4147dd97ae862041942889d44661181a41327fbfea9a00c114 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 15 = 15 from rfl, baseS_eq_15]
  have hcc := checkChunk_spec [220, 290, 972, 1167, 1375, 1505, 1758, 1948, 2548, 3032, 3546, 3767, 3844, 3851, 4066] S_INNER 0 0x3e5e0c2115e52a55a962d51ab87a5ab4813fca3eb9ae66727d8b25682c33ecb40f7ce80456753faa9ae5e68da5dbdcb1a3557a480385b27e02d8713aa328128006107e8562e64102d28d105c27c812870206a2009031472a66972f23abd3a7400a96d0336debd3e491d021d814c2bba5cdda5222db2a10425c1b2fe1869fd470422de598b9fc0c7f48ad601bc57435c5a99923375515900a5308c1bbd855e4c002767990306f5631b730c0a080a0638e7d7be1bd021bf8e92aa1de315c7b53c42527d3a757712fa587b78e01e44a5951109d81e454417cd4b19a02aaa1e935542222951561121e4147dd97ae862041942889d44661181a41327fbfea9a00c114 chunk_15 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((15 <<< 12) ||| idx12)) (evalSliceS ((15 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([220, 290, 972, 1167, 1375, 1505, 1758, 1948, 2548, 3032, 3546, 3767, 3844, 3851, 4066] : List Nat) := by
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

/-- UNCONDITIONAL KILL OF ALL `65,536` LEAVES IN `0x100` CANONICAL SLICE #3
    (Triple `(1, 2, 35)`, dim `16`, half `0`):
    For EVERY `idx < 65536`, EVERY `c_sc ∈ {1, 214, 215}`, EVERY `α < 256`,
    if `M0_q40_100 (evalSliceQ idx) ≥ 39`, then `PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ idx)) α` HAS A ZERO ON `μ_85`! -/
theorem x21_orbit_0x100_slice3_unconditional_kill (idx c_sc α : Nat)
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

end APN8X21Orbit0x100Slice3Kill

#print axioms APN8X21Orbit0x100Slice3Kill.x21_orbit_0x100_slice3_unconditional_kill
