/-!
# 8-Bit Big APN (Boss #2): Unconditional Kill of `0x900` Canonical Slice #6
Triple `(1, 2, 34)`, dim `16`, half `0` (`4 × 4,096 = 16,384` leaves).

Standalone pure-`Init` Lean 4.15.0:
  ZERO Mathlib, ZERO imports, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
  ZERO `set_option`, ZERO custom axioms.
-/

namespace APN8X21Orbit0x900Slice6Q0Kill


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

def PART_900 : Nat := 0xd2a0220000
def PART_SYN_900 : Nat := 0x2c439682121adf79eaba5c419a1100a8726a4a9552a3a075088d3ff4261393985c1c14ce129f9a8ea735c2fecb084c60300b98213287261001d35638b1141620622d04c421040a0340ea94a01588448003259178001b9228ca02319082028500581a11205066d6d2947049b24c5101b429b5d1018b49b3802e8e84d5351200203e5292141a14022000a546191484418c3c415f93112644e0984201b8080003880e0206cf198020701042410c400f894014ca09ee29f800ce01264240001294380060120200e9430227cd20e910800c10024802a4c372d25a444003240d00008008040000200c0000e922bd050000000400300010009010418080011002000000
def B_INNER : List Nat := [0x87005a0001, 0x8769eb0002, 0x9397c40004, 0x5415870008, 0x45071c0010, 0xba20a20020, 0xcb726c0040, 0x1e2afd0080, 0xdad7490100, 0xc24e480200, 0xd9de8c0400, 0x96ab3a0800]
def B_OUTER : List Nat := [0xe06901000, 0x62b7162000, 0xdf46574000, 0xe06898000]
def S_INNER : List Nat := [0x72a101662e6cb1adffa76aa92e73c2e56a1672414cfa1efaf77cb9a19ab29e5c1d6fc5ca611687bafdc022b7df72e2c520c2ce10cb4d8783f6882a39ce5de9e079eac851709098c77db81c1f3a6df5adac5fd056eedf828097e806fc477e817c53fb2e70778d2b6ffe75c298d6d47a42a267993f728497581871f64c75bffaa436f56f0afc7bfcb6ff3a2222fd5adfab42a9f85e6626bc5b2c687c649160f20818e1fa4e5978d3fd77f7d40dc3a9aa76e153c700d6fe3681618709dca86ca5a83038d4ce3a1e781420c00dd688315fbf79d7c3b2188535295837ed347cb9202852e17a614070182096da70e91e60c00c729f69bc400608405a7829380040408c, 0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080, 0x6d3e0a461de91b658c281613b0c21a90f1bbc0e7e9a07680a0ad2059ab502f0c5b513d8232f93c0c532744cbd237ce1f43d532dd405e1ff55455c010e03dfe68729fe5ff36f75f7924f208ede588018d60db5f375fe8b6ef0c8119e191c90cd803ba387d347eef175dea9341435fb5304b80890406424651fe9a23257a01e9f87c9377144efe8b56a58fe03fd370fc5f3f18390e354f1ebf4b06fa744c47f6cc5b7dbac92de168540d62a357b115babd996446b9a9612289ad384a71921135b4021ac2ae63729a3ffe7f2e6fd2cb81574638aa37627adf5a37ce0998c5a16d1008b3c07320821060efa25f950420401628b245a1009a1001a102bb500c204080, 0x1f6f66486bfc8b2fa58ff6b8337b3f9c5f3ac7c39b83069d1bb1081cd0a49a843cffab39ed78858fdb8a1bb905f2e6daea3b7b14390c8ce0297920e88e6e212800506face2f2867b2bdd217e2675b4828f0b0f51642130a7776d8421c97e095c029f8db4a317831e8e1705da06fec3a0b9fa273cffb23bfc952a45f53009961403b6ccf53d6965b63a92e53decfda657418f4bdf568480b77e9e7db913e5fad83498fc69c26acb1b241f32518461b3a6f23dc585d7a797447dfc424dacdff9c875973a78bc94cd5a10ca5ed35835dfd55b9f75b2dced0e0b29d00fb5f6bef0985f611269e17400206aff35d41a610000578f41bc41100040fa755a4400616094, 0x1786736b59ebe5d7b05dd130a24a77953f0aefbbc9d66e081a1108d9c280961c7877f393aa90252e49180fc1d343c8da47aa1610108c91787c177ac0d77263601d02a800d502cad62c42a8c601ed0288c15b107c7ad807aa95299029a7ab257807bb223ab569074083a53edcaaf02432fe37206c83c46d18815d5bad2708c09019a53b633a728e370c18e12b7f7bbfa5121755c740c0203b5fa0fb84050233947175b02186696263c82735c3bb319a27fa8902c4938c0582119063998282547c4795f89ab26268566cf5ed3aa77b5bad56b08f123a12e55133a7e930a613902050c0a848c0920c2097da3ae91e60e11e78ededfcc08a1c400950017800600018, 0x2e1b5c2f998d0b204e6d18221303d81fc9bd08e0f53c700ad27fa8493713639c165228bf2071bc9426274411f06fec750d35f37d40f22ff5b91710382dfdfe480f3529ed6764d52d0cd82c4d29ed770d71085f073c2da7af4b3e29bdb4a104d82ed5393c88f3f9895ff57f4e72cf55a47e000d11080b7715668833650acdadc05265e912a89c1d514495422d3aafaa7e2c76f1bc616c2cf7c724c22ccd57f6cc5b7739e6a69d52dd4b154639bea70ad2fd1503b9fa8530c99e056a3dd0a195a4021aecef61739e3def3fc7d606e885de18b022a429004f5b6780099cab62e1100044c44c00961460b92ad2d10800800400010120200c1401a88abb5012000000, 0x63d71723c51c23a3de68e28a8cbaf5d1aeb2e5e77197c84d3c7531cc19d727cc75c35524bd9b163df44ff9c382bfa826e848d781db2e04e6e633c279a06395886fad6252a115c384e66d15a41038768b06049154e9179382f847bff9ce1c807c5a979ff540017f7050d8d80bc1696ed2681de255ca78cbe4facdd4cd473b067c6f6e98ef4b9410418325470412ac41982c80431573a3e6e332ea7f690860f3186e10f6e7798a603319d0c04d460d037893da89b2afda914f040601882cccc1e055ed2818c58c3f73a20894c30685173753c754b7c4d5360b4c39ef145baeb0a807213a69810c0860282717ac1221000807bd698d01100801d22500380001409c, 0x186a6a684d76fee5854ad4032649527083b370ed99874ebd61a709e5fbe568806f91f6dd5e6599ac4abff01ecc9d6ef084f5f8fc82150d626cdb22a8788a31a87697ef6cb2e40fe877ffb9d2d238022a02df887dcbebb247be96bb85994880a07d2d9a05fd8af6ac60b00045e73d4b769bcdd2275179d679754bc14939d315407f801ef983fe834711af603fc178b45ffe6e991205bf54f48ac63a85d855c4c07e13cb9139e620c834e29314491ea8bc16064bfd6971860cff22e3ecd40351d865ff16616f8be62b834af828ab87da616e40b9978712ab23142fe0a80565713005842c04810808402ea5a8381621611a0dfeecfc81860c41a2879a2812010018, 0x6cea624ba7fd9e6e2dafce3137092fd435aecd8ccd5b86922be5a831ab70971c392cabb9de71981f10ad4fbc47f402748f7b7f95d0ab9de0887f3850a70b840800dd47b866fb066acac7a9521e458083ca009e01113ab1a77929a0e1aaa188485c5288cdc3100844924fa1d537a3a2609ffaa468eeae8edc76aa91a5441792586489319071ec0776cb774519fc02e7e42d16134721c724b75762c17c4d56f6dc13ed7d417df37a325785bf13fcbd138bfb2b028bb95c07411cbb6221d23551ec1735d2b9f50a597bfab8677a74fc4bdf06786d213e3a8f0a27c80bb8a1f479d87d70874761920460787f28d01861810255b6c17941880440ab5f9a501461c010, 0x11d5448cbf1766f9859a6a020dd09875f7e2783ea3937850ad2406b008e1b55409452c551305330ecad746260ffd06bb616a4ea1bbf704fd4e89970939082f286985604764101996a220b949e790b504adaf474a401d84caec4429ad5f1c2ce80c0c9e0fb276c2cb81a014c8ec1b35e6103d9e5ca8bb62c1bae47d982d39af203419f302240d749023a7842d0625219ca8e6a6d7121bae23ba6c7f190871f18449febf99cf03ebed88d2a0cfb33e9b4bc4dc0470f959b24a951ceb844e14f1c41727c4cd127daf124df75687327887250e5bd81651747450406dee142cf138e878f4ef4760f218204558c5ac1060010a50b7e94840161c0119d028281660c018, 0xf90cbcccb8ad64a3da54deb9763a55390799f292672502a97eeaab9a1626a045e295018c618a83152f0a93404b1466794ad86e8f3a193efa2285e705fa9b8a813cacac5b0845b40ff0d9999fa75500e17ffc21ecade86e0b57d3ea06b7ea94c7d7c8cb67c0eac7f53f7613470c29b70764fec47447fed401853b87417467e343f9b6fef1f0a90207b9a012ba900538c07c968862722ec4be4bc7a2443a13e986a69f8495996587e96bd408b4bc12a51e077cf58d5ef338026cb6be53a683c0840cad0de9616dc5212021656e2b699970b07d6b21c8d15087db7ed39b99d054077e25151c1181420845f72c10e6141147f9ac554410204405b7fe9440841e004, 0x42ed816108791d35bb7523f33610da469e06c0fa9efd468d5f58b914b3252a983cc3a88429f22819d4eab440f449607c3f908420ea44060ae638283004cfa0e81092a0c0567bc15129d8986a2e3da500bb5d0760e3fc170041b9aa50826c2014285934ef0b906a6055ff133d497ece60e810c13dfc9f63ac0c381fd576c842bc36805818f87a9c269748a42f7b7a1fbf53485fe330a770c89c263f789101028c4d94cce14d752271e8a71ca83c23895e166cc9b805eb04cc4704425820d8d47c274f38020895d306787a1bd1fe4adc9b030c53b7c1f9120b485807241e8a94c02a269119208a0000faa2b7450e20c1142ab9c45520100041c2a009100a00c014]
def S_INNER_10 : List Nat := [0x6d3e0a461de91b658c281613b0c21a90f1bbc0e7e9a07680a0ad2059ab502f0c5b513d8232f93c0c532744cbd237ce1f43d532dd405e1ff55455c010e03dfe68729fe5ff36f75f7924f208ede588018d60db5f375fe8b6ef0c8119e191c90cd803ba387d347eef175dea9341435fb5304b80890406424651fe9a23257a01e9f87c9377144efe8b56a58fe03fd370fc5f3f18390e354f1ebf4b06fa744c47f6cc5b7dbac92de168540d62a357b115babd996446b9a9612289ad384a71921135b4021ac2ae63729a3ffe7f2e6fd2cb81574638aa37627adf5a37ce0998c5a16d1008b3c07320821060efa25f950420401628b245a1009a1001a102bb500c204080, 0x1f6f66486bfc8b2fa58ff6b8337b3f9c5f3ac7c39b83069d1bb1081cd0a49a843cffab39ed78858fdb8a1bb905f2e6daea3b7b14390c8ce0297920e88e6e212800506face2f2867b2bdd217e2675b4828f0b0f51642130a7776d8421c97e095c029f8db4a317831e8e1705da06fec3a0b9fa273cffb23bfc952a45f53009961403b6ccf53d6965b63a92e53decfda657418f4bdf568480b77e9e7db913e5fad83498fc69c26acb1b241f32518461b3a6f23dc585d7a797447dfc424dacdff9c875973a78bc94cd5a10ca5ed35835dfd55b9f75b2dced0e0b29d00fb5f6bef0985f611269e17400206aff35d41a610000578f41bc41100040fa755a4400616094, 0x1786736b59ebe5d7b05dd130a24a77953f0aefbbc9d66e081a1108d9c280961c7877f393aa90252e49180fc1d343c8da47aa1610108c91787c177ac0d77263601d02a800d502cad62c42a8c601ed0288c15b107c7ad807aa95299029a7ab257807bb223ab569074083a53edcaaf02432fe37206c83c46d18815d5bad2708c09019a53b633a728e370c18e12b7f7bbfa5121755c740c0203b5fa0fb84050233947175b02186696263c82735c3bb319a27fa8902c4938c0582119063998282547c4795f89ab26268566cf5ed3aa77b5bad56b08f123a12e55133a7e930a613902050c0a848c0920c2097da3ae91e60e11e78ededfcc08a1c400950017800600018, 0x2e1b5c2f998d0b204e6d18221303d81fc9bd08e0f53c700ad27fa8493713639c165228bf2071bc9426274411f06fec750d35f37d40f22ff5b91710382dfdfe480f3529ed6764d52d0cd82c4d29ed770d71085f073c2da7af4b3e29bdb4a104d82ed5393c88f3f9895ff57f4e72cf55a47e000d11080b7715668833650acdadc05265e912a89c1d514495422d3aafaa7e2c76f1bc616c2cf7c724c22ccd57f6cc5b7739e6a69d52dd4b154639bea70ad2fd1503b9fa8530c99e056a3dd0a195a4021aecef61739e3def3fc7d606e885de18b022a429004f5b6780099cab62e1100044c44c00961460b92ad2d10800800400010120200c1401a88abb5012000000, 0x63d71723c51c23a3de68e28a8cbaf5d1aeb2e5e77197c84d3c7531cc19d727cc75c35524bd9b163df44ff9c382bfa826e848d781db2e04e6e633c279a06395886fad6252a115c384e66d15a41038768b06049154e9179382f847bff9ce1c807c5a979ff540017f7050d8d80bc1696ed2681de255ca78cbe4facdd4cd473b067c6f6e98ef4b9410418325470412ac41982c80431573a3e6e332ea7f690860f3186e10f6e7798a603319d0c04d460d037893da89b2afda914f040601882cccc1e055ed2818c58c3f73a20894c30685173753c754b7c4d5360b4c39ef145baeb0a807213a69810c0860282717ac1221000807bd698d01100801d22500380001409c, 0x186a6a684d76fee5854ad4032649527083b370ed99874ebd61a709e5fbe568806f91f6dd5e6599ac4abff01ecc9d6ef084f5f8fc82150d626cdb22a8788a31a87697ef6cb2e40fe877ffb9d2d238022a02df887dcbebb247be96bb85994880a07d2d9a05fd8af6ac60b00045e73d4b769bcdd2275179d679754bc14939d315407f801ef983fe834711af603fc178b45ffe6e991205bf54f48ac63a85d855c4c07e13cb9139e620c834e29314491ea8bc16064bfd6971860cff22e3ecd40351d865ff16616f8be62b834af828ab87da616e40b9978712ab23142fe0a80565713005842c04810808402ea5a8381621611a0dfeecfc81860c41a2879a2812010018, 0x6cea624ba7fd9e6e2dafce3137092fd435aecd8ccd5b86922be5a831ab70971c392cabb9de71981f10ad4fbc47f402748f7b7f95d0ab9de0887f3850a70b840800dd47b866fb066acac7a9521e458083ca009e01113ab1a77929a0e1aaa188485c5288cdc3100844924fa1d537a3a2609ffaa468eeae8edc76aa91a5441792586489319071ec0776cb774519fc02e7e42d16134721c724b75762c17c4d56f6dc13ed7d417df37a325785bf13fcbd138bfb2b028bb95c07411cbb6221d23551ec1735d2b9f50a597bfab8677a74fc4bdf06786d213e3a8f0a27c80bb8a1f479d87d70874761920460787f28d01861810255b6c17941880440ab5f9a501461c010, 0x11d5448cbf1766f9859a6a020dd09875f7e2783ea3937850ad2406b008e1b55409452c551305330ecad746260ffd06bb616a4ea1bbf704fd4e89970939082f286985604764101996a220b949e790b504adaf474a401d84caec4429ad5f1c2ce80c0c9e0fb276c2cb81a014c8ec1b35e6103d9e5ca8bb62c1bae47d982d39af203419f302240d749023a7842d0625219ca8e6a6d7121bae23ba6c7f190871f18449febf99cf03ebed88d2a0cfb33e9b4bc4dc0470f959b24a951ceb844e14f1c41727c4cd127daf124df75687327887250e5bd81651747450406dee142cf138e878f4ef4760f218204558c5ac1060010a50b7e94840161c0119d028281660c018, 0xf90cbcccb8ad64a3da54deb9763a55390799f292672502a97eeaab9a1626a045e295018c618a83152f0a93404b1466794ad86e8f3a193efa2285e705fa9b8a813cacac5b0845b40ff0d9999fa75500e17ffc21ecade86e0b57d3ea06b7ea94c7d7c8cb67c0eac7f53f7613470c29b70764fec47447fed401853b87417467e343f9b6fef1f0a90207b9a012ba900538c07c968862722ec4be4bc7a2443a13e986a69f8495996587e96bd408b4bc12a51e077cf58d5ef338026cb6be53a683c0840cad0de9616dc5212021656e2b699970b07d6b21c8d15087db7ed39b99d054077e25151c1181420845f72c10e6141147f9ac554410204405b7fe9440841e004, 0x42ed816108791d35bb7523f33610da469e06c0fa9efd468d5f58b914b3252a983cc3a88429f22819d4eab440f449607c3f908420ea44060ae638283004cfa0e81092a0c0567bc15129d8986a2e3da500bb5d0760e3fc170041b9aa50826c2014285934ef0b906a6055ff133d497ece60e810c13dfc9f63ac0c381fd576c842bc36805818f87a9c269748a42f7b7a1fbf53485fe330a770c89c263f789101028c4d94cce14d752271e8a71ca83c23895e166cc9b805eb04cc4704425820d8d47c274f38020895d306787a1bd1fe4adc9b030c53b7c1f9120b485807241e8a94c02a269119208a0000faa2b7450e20c1142ab9c45520100041c2a009100a00c014]
def S_OUTER : List Nat := [0x40ad8265a6880779c8eac85086ca50e10cb2429716a690baac1ead09db0457d855cbc4e312fc242c734210eb5836a46112d2ad15a3660f813ad7e1b188f04c60797aed2f32eade6c64e8bda51870158de557c8373fe2b505445430cce59781007adf3551f902e31d5b702623079871704fb09a4d8bd8a6705b99a2f562636ee076c32b0644828940a6d0021d90a9c85496b7b1c913778e7c790e99ed0473c288127183f6fb9410dc15d28a1c420188d8795f07a75045b0491326ca1dcc92b1b8001afee56106c62da24270ed14a08c50082b70a76a66990967c80524af62e0000840440c20141440400a6f140000000020100030009c00411800305010000000, 0x394f6b4f4b76f6edf4d0971936aa0ad703a3fa4a58951e02c0a70de0f5934d900e599f5746e13d89693740ef88eee8c38635d069828f24e91862b3a8b9107d08633d0ec3e2f71ac0a7bdb415c008f4ae1a8c564e09218740aa8305842846292006839fb79391578d2138615ff94f706615cd0815232312806be67848119d38785bec16e3bff40466702d663fc1d8741f286fae1254253ec080e41880c845c5c0288a86a7206a3acd86f0608e0bac394f40d4456c7b31308a3c3d6bec12a3f5c845a73e46470ce323810a4a85a5249e203ac0828744503223402de6ac6aa7bdb005f3683b81141c40aead752d1601610c056da85d81160c41a90fa3280c214098, 0x1e66b1c742925b5817c23bd11080002965ec1a77536d50bf956b13cda367c8840cb5d2e5338f3d325cf5f2696f9f8a815a81bbb42a808b0bbbcebf203b2458a81387c5ebb11e5c6b228a310f22705025c3755b1bd7c025a7f882033528cb215c06898906910535bbef9269eb77939804e78fd92d1db765fcb4152870230de8042fb65a7f0207e390495f641205d8b0496f7ff2ee51665adfcb80fe8c5c46f5407e03b429098af18da3325bf1878683b4adb1cb4defc636475da1282db0ef41c875dd3e6c2a93491a13c85e07ce815b457bb4b193e9d90f232f940ab8d7abf19802a55269806c14202ea0e7941620400022bf41bc201e0440e0aab24002004094, 0x169ae4cdfce7cc55a41f88e8ba689a8e6c5c9af92da8f67aba399ba08bc1895061274bd60a6313a75a1d468cdbe946c55570fc8541af8a9575755609f75bef600c152dade6e09c6ebf50808109bd928cde2b4a1f7825332fefef9509cdff0d04056ebd89366fda87808707be3c2791b4399f080faef25100aef962a1112ceeb401bdab71347c1d377e874039eca70e66ad997d5163f1986c778ebb284d2704cc63fe88f8c6fb1a1546158650b9a600aa1e7cc4e32ea3324808a9ebf138ed704c5787faa40265d60c5fb7b37c67c988db51b7f036238fd8583fbfe4a8930bdd180296d21a808610001500e8500820a10022c3c0d0808a144170aaba400e000014]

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
private theorem basis_syn_0 : checkBasisSyn 0x87005a0001 0x72a101662e6cb1adffa76aa92e73c2e56a1672414cfa1efaf77cb9a19ab29e5c1d6fc5ca611687bafdc022b7df72e2c520c2ce10cb4d8783f6882a39ce5de9e079eac851709098c77db81c1f3a6df5adac5fd056eedf828097e806fc477e817c53fb2e70778d2b6ffe75c298d6d47a42a267993f728497581871f64c75bffaa436f56f0afc7bfcb6ff3a2222fd5adfab42a9f85e6626bc5b2c687c649160f20818e1fa4e5978d3fd77f7d40dc3a9aa76e153c700d6fe3681618709dca86ca5a83038d4ce3a1e781420c00dd688315fbf79d7c3b2188535295837ed347cb9202852e17a614070182096da70e91e60c00c729f69bc400608405a7829380040408c = true := by decide
private theorem basis_syn_1 : checkBasisSyn 0x8769eb0002 0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080 = true := by decide
private theorem basis_syn_2 : checkBasisSyn 0x9397c40004 0x6d3e0a461de91b658c281613b0c21a90f1bbc0e7e9a07680a0ad2059ab502f0c5b513d8232f93c0c532744cbd237ce1f43d532dd405e1ff55455c010e03dfe68729fe5ff36f75f7924f208ede588018d60db5f375fe8b6ef0c8119e191c90cd803ba387d347eef175dea9341435fb5304b80890406424651fe9a23257a01e9f87c9377144efe8b56a58fe03fd370fc5f3f18390e354f1ebf4b06fa744c47f6cc5b7dbac92de168540d62a357b115babd996446b9a9612289ad384a71921135b4021ac2ae63729a3ffe7f2e6fd2cb81574638aa37627adf5a37ce0998c5a16d1008b3c07320821060efa25f950420401628b245a1009a1001a102bb500c204080 = true := by decide
private theorem basis_syn_3 : checkBasisSyn 0x5415870008 0x1f6f66486bfc8b2fa58ff6b8337b3f9c5f3ac7c39b83069d1bb1081cd0a49a843cffab39ed78858fdb8a1bb905f2e6daea3b7b14390c8ce0297920e88e6e212800506face2f2867b2bdd217e2675b4828f0b0f51642130a7776d8421c97e095c029f8db4a317831e8e1705da06fec3a0b9fa273cffb23bfc952a45f53009961403b6ccf53d6965b63a92e53decfda657418f4bdf568480b77e9e7db913e5fad83498fc69c26acb1b241f32518461b3a6f23dc585d7a797447dfc424dacdff9c875973a78bc94cd5a10ca5ed35835dfd55b9f75b2dced0e0b29d00fb5f6bef0985f611269e17400206aff35d41a610000578f41bc41100040fa755a4400616094 = true := by decide
private theorem basis_syn_4 : checkBasisSyn 0x45071c0010 0x1786736b59ebe5d7b05dd130a24a77953f0aefbbc9d66e081a1108d9c280961c7877f393aa90252e49180fc1d343c8da47aa1610108c91787c177ac0d77263601d02a800d502cad62c42a8c601ed0288c15b107c7ad807aa95299029a7ab257807bb223ab569074083a53edcaaf02432fe37206c83c46d18815d5bad2708c09019a53b633a728e370c18e12b7f7bbfa5121755c740c0203b5fa0fb84050233947175b02186696263c82735c3bb319a27fa8902c4938c0582119063998282547c4795f89ab26268566cf5ed3aa77b5bad56b08f123a12e55133a7e930a613902050c0a848c0920c2097da3ae91e60e11e78ededfcc08a1c400950017800600018 = true := by decide
private theorem basis_syn_5 : checkBasisSyn 0xba20a20020 0x2e1b5c2f998d0b204e6d18221303d81fc9bd08e0f53c700ad27fa8493713639c165228bf2071bc9426274411f06fec750d35f37d40f22ff5b91710382dfdfe480f3529ed6764d52d0cd82c4d29ed770d71085f073c2da7af4b3e29bdb4a104d82ed5393c88f3f9895ff57f4e72cf55a47e000d11080b7715668833650acdadc05265e912a89c1d514495422d3aafaa7e2c76f1bc616c2cf7c724c22ccd57f6cc5b7739e6a69d52dd4b154639bea70ad2fd1503b9fa8530c99e056a3dd0a195a4021aecef61739e3def3fc7d606e885de18b022a429004f5b6780099cab62e1100044c44c00961460b92ad2d10800800400010120200c1401a88abb5012000000 = true := by decide
private theorem basis_syn_6 : checkBasisSyn 0xcb726c0040 0x63d71723c51c23a3de68e28a8cbaf5d1aeb2e5e77197c84d3c7531cc19d727cc75c35524bd9b163df44ff9c382bfa826e848d781db2e04e6e633c279a06395886fad6252a115c384e66d15a41038768b06049154e9179382f847bff9ce1c807c5a979ff540017f7050d8d80bc1696ed2681de255ca78cbe4facdd4cd473b067c6f6e98ef4b9410418325470412ac41982c80431573a3e6e332ea7f690860f3186e10f6e7798a603319d0c04d460d037893da89b2afda914f040601882cccc1e055ed2818c58c3f73a20894c30685173753c754b7c4d5360b4c39ef145baeb0a807213a69810c0860282717ac1221000807bd698d01100801d22500380001409c = true := by decide
private theorem basis_syn_7 : checkBasisSyn 0x1e2afd0080 0x186a6a684d76fee5854ad4032649527083b370ed99874ebd61a709e5fbe568806f91f6dd5e6599ac4abff01ecc9d6ef084f5f8fc82150d626cdb22a8788a31a87697ef6cb2e40fe877ffb9d2d238022a02df887dcbebb247be96bb85994880a07d2d9a05fd8af6ac60b00045e73d4b769bcdd2275179d679754bc14939d315407f801ef983fe834711af603fc178b45ffe6e991205bf54f48ac63a85d855c4c07e13cb9139e620c834e29314491ea8bc16064bfd6971860cff22e3ecd40351d865ff16616f8be62b834af828ab87da616e40b9978712ab23142fe0a80565713005842c04810808402ea5a8381621611a0dfeecfc81860c41a2879a2812010018 = true := by decide
private theorem basis_syn_8 : checkBasisSyn 0xdad7490100 0x6cea624ba7fd9e6e2dafce3137092fd435aecd8ccd5b86922be5a831ab70971c392cabb9de71981f10ad4fbc47f402748f7b7f95d0ab9de0887f3850a70b840800dd47b866fb066acac7a9521e458083ca009e01113ab1a77929a0e1aaa188485c5288cdc3100844924fa1d537a3a2609ffaa468eeae8edc76aa91a5441792586489319071ec0776cb774519fc02e7e42d16134721c724b75762c17c4d56f6dc13ed7d417df37a325785bf13fcbd138bfb2b028bb95c07411cbb6221d23551ec1735d2b9f50a597bfab8677a74fc4bdf06786d213e3a8f0a27c80bb8a1f479d87d70874761920460787f28d01861810255b6c17941880440ab5f9a501461c010 = true := by decide
private theorem basis_syn_9 : checkBasisSyn 0xc24e480200 0x11d5448cbf1766f9859a6a020dd09875f7e2783ea3937850ad2406b008e1b55409452c551305330ecad746260ffd06bb616a4ea1bbf704fd4e89970939082f286985604764101996a220b949e790b504adaf474a401d84caec4429ad5f1c2ce80c0c9e0fb276c2cb81a014c8ec1b35e6103d9e5ca8bb62c1bae47d982d39af203419f302240d749023a7842d0625219ca8e6a6d7121bae23ba6c7f190871f18449febf99cf03ebed88d2a0cfb33e9b4bc4dc0470f959b24a951ceb844e14f1c41727c4cd127daf124df75687327887250e5bd81651747450406dee142cf138e878f4ef4760f218204558c5ac1060010a50b7e94840161c0119d028281660c018 = true := by decide
private theorem basis_syn_10 : checkBasisSyn 0xd9de8c0400 0xf90cbcccb8ad64a3da54deb9763a55390799f292672502a97eeaab9a1626a045e295018c618a83152f0a93404b1466794ad86e8f3a193efa2285e705fa9b8a813cacac5b0845b40ff0d9999fa75500e17ffc21ecade86e0b57d3ea06b7ea94c7d7c8cb67c0eac7f53f7613470c29b70764fec47447fed401853b87417467e343f9b6fef1f0a90207b9a012ba900538c07c968862722ec4be4bc7a2443a13e986a69f8495996587e96bd408b4bc12a51e077cf58d5ef338026cb6be53a683c0840cad0de9616dc5212021656e2b699970b07d6b21c8d15087db7ed39b99d054077e25151c1181420845f72c10e6141147f9ac554410204405b7fe9440841e004 = true := by decide
private theorem basis_syn_11 : checkBasisSyn 0x96ab3a0800 0x42ed816108791d35bb7523f33610da469e06c0fa9efd468d5f58b914b3252a983cc3a88429f22819d4eab440f449607c3f908420ea44060ae638283004cfa0e81092a0c0567bc15129d8986a2e3da500bb5d0760e3fc170041b9aa50826c2014285934ef0b906a6055ff133d497ece60e810c13dfc9f63ac0c381fd576c842bc36805818f87a9c269748a42f7b7a1fbf53485fe330a770c89c263f789101028c4d94cce14d752271e8a71ca83c23895e166cc9b805eb04cc4704425820d8d47c274f38020895d306787a1bd1fe4adc9b030c53b7c1f9120b485807241e8a94c02a269119208a0000faa2b7450e20c1142ab9c45520100041c2a009100a00c014 = true := by decide
private theorem basis_syn_12 : checkBasisSyn 0xe06901000 0x40ad8265a6880779c8eac85086ca50e10cb2429716a690baac1ead09db0457d855cbc4e312fc242c734210eb5836a46112d2ad15a3660f813ad7e1b188f04c60797aed2f32eade6c64e8bda51870158de557c8373fe2b505445430cce59781007adf3551f902e31d5b702623079871704fb09a4d8bd8a6705b99a2f562636ee076c32b0644828940a6d0021d90a9c85496b7b1c913778e7c790e99ed0473c288127183f6fb9410dc15d28a1c420188d8795f07a75045b0491326ca1dcc92b1b8001afee56106c62da24270ed14a08c50082b70a76a66990967c80524af62e0000840440c20141440400a6f140000000020100030009c00411800305010000000 = true := by decide
private theorem basis_syn_13 : checkBasisSyn 0x62b7162000 0x394f6b4f4b76f6edf4d0971936aa0ad703a3fa4a58951e02c0a70de0f5934d900e599f5746e13d89693740ef88eee8c38635d069828f24e91862b3a8b9107d08633d0ec3e2f71ac0a7bdb415c008f4ae1a8c564e09218740aa8305842846292006839fb79391578d2138615ff94f706615cd0815232312806be67848119d38785bec16e3bff40466702d663fc1d8741f286fae1254253ec080e41880c845c5c0288a86a7206a3acd86f0608e0bac394f40d4456c7b31308a3c3d6bec12a3f5c845a73e46470ce323810a4a85a5249e203ac0828744503223402de6ac6aa7bdb005f3683b81141c40aead752d1601610c056da85d81160c41a90fa3280c214098 = true := by decide
private theorem basis_syn_14 : checkBasisSyn 0xdf46574000 0x1e66b1c742925b5817c23bd11080002965ec1a77536d50bf956b13cda367c8840cb5d2e5338f3d325cf5f2696f9f8a815a81bbb42a808b0bbbcebf203b2458a81387c5ebb11e5c6b228a310f22705025c3755b1bd7c025a7f882033528cb215c06898906910535bbef9269eb77939804e78fd92d1db765fcb4152870230de8042fb65a7f0207e390495f641205d8b0496f7ff2ee51665adfcb80fe8c5c46f5407e03b429098af18da3325bf1878683b4adb1cb4defc636475da1282db0ef41c875dd3e6c2a93491a13c85e07ce815b457bb4b193e9d90f232f940ab8d7abf19802a55269806c14202ea0e7941620400022bf41bc201e0440e0aab24002004094 = true := by decide
private theorem basis_syn_15 : checkBasisSyn 0xe06898000 0x169ae4cdfce7cc55a41f88e8ba689a8e6c5c9af92da8f67aba399ba08bc1895061274bd60a6313a75a1d468cdbe946c55570fc8541af8a9575755609f75bef600c152dade6e09c6ebf50808109bd928cde2b4a1f7825332fefef9509cdff0d04056ebd89366fda87808707be3c2791b4399f080faef25100aef962a1112ceeb401bdab71347c1d377e874039eca70e66ad997d5163f1986c778ebb284d2704cc63fe88f8c6fb1a1546158650b9a600aa1e7cc4e32ea3324808a9ebf138ed704c5787faa40265d60c5fb7b37c67c988db51b7f036238fd8583fbfe4a8930bdd180296d21a808610001500e8500820a10022c3c0d0808a144170aaba400e000014 = true := by decide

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

private theorem baseQ_eq_0 : evalListXor B_OUTER.reverse 0 PART_900 = 0xd2a0220000 := by decide
private theorem baseS_eq_0 : evalListXor S_OUTER.reverse 0 PART_SYN_900 = 0x2c439682121adf79eaba5c419a1100a8726a4a9552a3a075088d3ff4261393985c1c14ce129f9a8ea735c2fecb084c60300b98213287261001d35638b1141620622d04c421040a0340ea94a01588448003259178001b9228ca02319082028500581a11205066d6d2947049b24c5101b429b5d1018b49b3802e8e84d5351200203e5292141a14022000a546191484418c3c415f93112644e0984201b8080003880e0206cf198020701042410c400f894014ca09ee29f800ce01264240001294380060120200e9430227cd20e910800c10024802a4c372d25a444003240d00008008040000200c0000e922bd050000000400300010009010418080011002000000 := by decide
private theorem chunk_0_0 : checkChunk [2482] S_INNER_10 0 0x2c439682121adf79eaba5c419a1100a8726a4a9552a3a075088d3ff4261393985c1c14ce129f9a8ea735c2fecb084c60300b98213287261001d35638b1141620622d04c421040a0340ea94a01588448003259178001b9228ca02319082028500581a11205066d6d2947049b24c5101b429b5d1018b49b3802e8e84d5351200203e5292141a14022000a546191484418c3c415f93112644e0984201b8080003880e0206cf198020701042410c400f894014ca09ee29f800ce01264240001294380060120200e9430227cd20e910800c10024802a4c372d25a444003240d00008008040000200c0000e922bd050000000400300010009010418080011002000000 = true := by decide
private theorem chunk_0_1 : checkChunk [2482] S_INNER_10 1 0x4fa1a4a3e9650757ce759860a6596f740dea4f19d9f406ad163a2f8d358050dc2032af0a8e848809b7680d5290e4267af503e60482acbbe076a67e510f7e710062600b7cc48dcc398a359d42006d8403482e1f31350023a7b5a8a17109a309480c0199e83317c28e1e6f826769e6c3c4e22fb121652e0d08c824550053208068757dbbe16df965d6acd2a320f8dc2e4b91114c0c50f2304707b0c0c4079639542def7bbe2d6beb4a05cd1a57b8620aa7efe1062dd2e4078f08cca04c4287ac345280e8fbd5830a79f9302ebb647f47c458b02705ff5a9d01020008956256c4587547877cc1f6006082dd9fd5184101145d3685c9419804012bd55b141a41a080 = true := by decide
private theorem chunk_0_2 : checkChunk [2482] S_INNER_10 2 0x5ee297e43c766ed4151d36e8b462c24d187c38d41e59be8ffff18655bca10dc44173d10473891d345af5e049147aaea510c95631f9caa193f75b7c017f49ffc01bc7cc95519492c43d5288bf2fe5b12daf7a412eeec410a85dea376cc57c047c0be13f5027ebfdbd6a058b2a9a857bf68bd2483ef9cd24d836ff729940adfa8408a7fd1ee66ffe96ff9f643be9de9e277ee8a7cd7700f8bbb42a7ddc9960f18016e3fc8140f8f38d67b5950183a62336f599ceeeff06364f60a14b9ca87e31903058c6cc3af73b16070d2d3f98b153af7b9fc116dbf7e7731c77ee1071b920a85ae57a61607c18207ff8cdec1e60c00872af69ac40961801daf828280240408c = true := by decide
private theorem chunk_0_3 : checkChunk [2482] S_INNER_10 3 0x3d00a5c5c709b6fa31d2f2c9882aad9167fc3d58950e1857e146962caf32ce803d5d6ac0ef920fb34aa82fe54f96c4bfd5c1281449e13c63802e5468c12398e01b8ac32db41d54fef78d815d3a0071aee471cf67dbdfa1272240a78d4edd88345ffab798449ae9e1e01a40ffbf32b9864048281e17aa9a50d055a34c269f7acc4388d4eb9182996053e881020586f1e0d3b8b45236d48c1c2bd8bca096f6cb5c350e81f0741338b7723ace5a7bcba0d10eb2c12d041a310e694ba990eaeb099c62b83c35ef9d726dd9f0236dec4e187b2167e4b7e7dfa8285a37e5a11eefe47027a6fd1d818618401407ef3c0621c1182fa9ec75019e0c4171ad722c1a01e00c = true := by decide
theorem chunk_0 : checkChunk [2482] S_INNER 0 0x2c439682121adf79eaba5c419a1100a8726a4a9552a3a075088d3ff4261393985c1c14ce129f9a8ea735c2fecb084c60300b98213287261001d35638b1141620622d04c421040a0340ea94a01588448003259178001b9228ca02319082028500581a11205066d6d2947049b24c5101b429b5d1018b49b3802e8e84d5351200203e5292141a14022000a546191484418c3c415f93112644e0984201b8080003880e0206cf198020701042410c400f894014ca09ee29f800ce01264240001294380060120200e9430227cd20e910800c10024802a4c372d25a444003240d00008008040000200c0000e922bd050000000400300010009010418080011002000000 = true := by
  have hx0 : (0x2c439682121adf79eaba5c419a1100a8726a4a9552a3a075088d3ff4261393985c1c14ce129f9a8ea735c2fecb084c60300b98213287261001d35638b1141620622d04c421040a0340ea94a01588448003259178001b9228ca02319082028500581a11205066d6d2947049b24c5101b429b5d1018b49b3802e8e84d5351200203e5292141a14022000a546191484418c3c415f93112644e0984201b8080003880e0206cf198020701042410c400f894014ca09ee29f800ce01264240001294380060120200e9430227cd20e910800c10024802a4c372d25a444003240d00008008040000200c0000e922bd050000000400300010009010418080011002000000 ^^^ 0x72a101662e6cb1adffa76aa92e73c2e56a1672414cfa1efaf77cb9a19ab29e5c1d6fc5ca611687bafdc022b7df72e2c520c2ce10cb4d8783f6882a39ce5de9e079eac851709098c77db81c1f3a6df5adac5fd056eedf828097e806fc477e817c53fb2e70778d2b6ffe75c298d6d47a42a267993f728497581871f64c75bffaa436f56f0afc7bfcb6ff3a2222fd5adfab42a9f85e6626bc5b2c687c649160f20818e1fa4e5978d3fd77f7d40dc3a9aa76e153c700d6fe3681618709dca86ca5a83038d4ce3a1e781420c00dd688315fbf79d7c3b2188535295837ed347cb9202852e17a614070182096da70e91e60c00c729f69bc400608405a7829380040408c) = 0x5ee297e43c766ed4151d36e8b462c24d187c38d41e59be8ffff18655bca10dc44173d10473891d345af5e049147aaea510c95631f9caa193f75b7c017f49ffc01bc7cc95519492c43d5288bf2fe5b12daf7a412eeec410a85dea376cc57c047c0be13f5027ebfdbd6a058b2a9a857bf68bd2483ef9cd24d836ff729940adfa8408a7fd1ee66ffe96ff9f643be9de9e277ee8a7cd7700f8bbb42a7ddc9960f18016e3fc8140f8f38d67b5950183a62336f599ceeeff06364f60a14b9ca87e31903058c6cc3af73b16070d2d3f98b153af7b9fc116dbf7e7731c77ee1071b920a85ae57a61607c18207ff8cdec1e60c00872af69ac40961801daf828280240408c := by decide
  have hx1 : (0x2c439682121adf79eaba5c419a1100a8726a4a9552a3a075088d3ff4261393985c1c14ce129f9a8ea735c2fecb084c60300b98213287261001d35638b1141620622d04c421040a0340ea94a01588448003259178001b9228ca02319082028500581a11205066d6d2947049b24c5101b429b5d1018b49b3802e8e84d5351200203e5292141a14022000a546191484418c3c415f93112644e0984201b8080003880e0206cf198020701042410c400f894014ca09ee29f800ce01264240001294380060120200e9430227cd20e910800c10024802a4c372d25a444003240d00008008040000200c0000e922bd050000000400300010009010418080011002000000 ^^^ 0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080) = 0x4fa1a4a3e9650757ce759860a6596f740dea4f19d9f406ad163a2f8d358050dc2032af0a8e848809b7680d5290e4267af503e60482acbbe076a67e510f7e710062600b7cc48dcc398a359d42006d8403482e1f31350023a7b5a8a17109a309480c0199e83317c28e1e6f826769e6c3c4e22fb121652e0d08c824550053208068757dbbe16df965d6acd2a320f8dc2e4b91114c0c50f2304707b0c0c4079639542def7bbe2d6beb4a05cd1a57b8620aa7efe1062dd2e4078f08cca04c4287ac345280e8fbd5830a79f9302ebb647f47c458b02705ff5a9d01020008956256c4587547877cc1f6006082dd9fd5184101145d3685c9419804012bd55b141a41a080 := by decide
  have hx2 : (0x5ee297e43c766ed4151d36e8b462c24d187c38d41e59be8ffff18655bca10dc44173d10473891d345af5e049147aaea510c95631f9caa193f75b7c017f49ffc01bc7cc95519492c43d5288bf2fe5b12daf7a412eeec410a85dea376cc57c047c0be13f5027ebfdbd6a058b2a9a857bf68bd2483ef9cd24d836ff729940adfa8408a7fd1ee66ffe96ff9f643be9de9e277ee8a7cd7700f8bbb42a7ddc9960f18016e3fc8140f8f38d67b5950183a62336f599ceeeff06364f60a14b9ca87e31903058c6cc3af73b16070d2d3f98b153af7b9fc116dbf7e7731c77ee1071b920a85ae57a61607c18207ff8cdec1e60c00872af69ac40961801daf828280240408c ^^^ 0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080) = 0x3d00a5c5c709b6fa31d2f2c9882aad9167fc3d58950e1857e146962caf32ce803d5d6ac0ef920fb34aa82fe54f96c4bfd5c1281449e13c63802e5468c12398e01b8ac32db41d54fef78d815d3a0071aee471cf67dbdfa1272240a78d4edd88345ffab798449ae9e1e01a40ffbf32b9864048281e17aa9a50d055a34c269f7acc4388d4eb9182996053e881020586f1e0d3b8b45236d48c1c2bd8bca096f6cb5c350e81f0741338b7723ace5a7bcba0d10eb2c12d041a310e694ba990eaeb099c62b83c35ef9d726dd9f0236dec4e187b2167e4b7e7dfa8285a37e5a11eefe47027a6fd1d818618401407ef3c0621c1182fa9ec75019e0c4171ad722c1a01e00c := by decide
  have h01 : checkChunk [2482] (0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080 :: S_INNER_10) 0 0x2c439682121adf79eaba5c419a1100a8726a4a9552a3a075088d3ff4261393985c1c14ce129f9a8ea735c2fecb084c60300b98213287261001d35638b1141620622d04c421040a0340ea94a01588448003259178001b9228ca02319082028500581a11205066d6d2947049b24c5101b429b5d1018b49b3802e8e84d5351200203e5292141a14022000a546191484418c3c415f93112644e0984201b8080003880e0206cf198020701042410c400f894014ca09ee29f800ce01264240001294380060120200e9430227cd20e910800c10024802a4c372d25a444003240d00008008040000200c0000e922bd050000000400300010009010418080011002000000 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_0_0, by rw [hx1]; exact chunk_0_1⟩
  have h23 : checkChunk [2482] (0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080 :: S_INNER_10) 1 0x5ee297e43c766ed4151d36e8b462c24d187c38d41e59be8ffff18655bca10dc44173d10473891d345af5e049147aaea510c95631f9caa193f75b7c017f49ffc01bc7cc95519492c43d5288bf2fe5b12daf7a412eeec410a85dea376cc57c047c0be13f5027ebfdbd6a058b2a9a857bf68bd2483ef9cd24d836ff729940adfa8408a7fd1ee66ffe96ff9f643be9de9e277ee8a7cd7700f8bbb42a7ddc9960f18016e3fc8140f8f38d67b5950183a62336f599ceeeff06364f60a14b9ca87e31903058c6cc3af73b16070d2d3f98b153af7b9fc116dbf7e7731c77ee1071b920a85ae57a61607c18207ff8cdec1e60c00872af69ac40961801daf828280240408c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_0_2, by rw [hx2]; exact chunk_0_3⟩
  change checkChunk [2482] (0x72a101662e6cb1adffa76aa92e73c2e56a1672414cfa1efaf77cb9a19ab29e5c1d6fc5ca611687bafdc022b7df72e2c520c2ce10cb4d8783f6882a39ce5de9e079eac851709098c77db81c1f3a6df5adac5fd056eedf828097e806fc477e817c53fb2e70778d2b6ffe75c298d6d47a42a267993f728497581871f64c75bffaa436f56f0afc7bfcb6ff3a2222fd5adfab42a9f85e6626bc5b2c687c649160f20818e1fa4e5978d3fd77f7d40dc3a9aa76e153c700d6fe3681618709dca86ca5a83038d4ce3a1e781420c00dd688315fbf79d7c3b2188535295837ed347cb9202852e17a614070182096da70e91e60c00c729f69bc400608405a7829380040408c :: 0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080 :: S_INNER_10) 0 0x2c439682121adf79eaba5c419a1100a8726a4a9552a3a075088d3ff4261393985c1c14ce129f9a8ea735c2fecb084c60300b98213287261001d35638b1141620622d04c421040a0340ea94a01588448003259178001b9228ca02319082028500581a11205066d6d2947049b24c5101b429b5d1018b49b3802e8e84d5351200203e5292141a14022000a546191484418c3c415f93112644e0984201b8080003880e0206cf198020701042410c400f894014ca09ee29f800ce01264240001294380060120200e9430227cd20e910800c10024802a4c372d25a444003240d00008008040000200c0000e922bd050000000400300010009010418080011002000000 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_0_hit_0_q : evalListXor B_INNER 2482 0xd2a0220000 = 0x4834fe04d9 := by decide
private theorem chunk_0_hit_0_a : checkWit900 0x4834fe04d9 false 0 [0, 1, 3, 41, 6, 15, 74, 24, 78] [] = true := by decide
private theorem chunk_0_hit_0_b : checkWit900 (sig900Inv 0x4834fe04d9) false 0 [0, 3, 12, 37, 44, 50, 39] [] = true := by decide
private theorem chunk_0_kill (idx12 α : Nat) (useSig : Bool)
    (h12 : idx12 < 4096) (hα : α < 256)
    (hm0 : M0_q40_900 (evalSliceQ ((0 <<< 12) ||| idx12)) ≥ 39) :
    let q' := if useSig then sig900Inv (evalSliceQ ((0 <<< 12) ||| idx12)) else evalSliceQ ((0 <<< 12) ||| idx12)
    (∃ k, k < 85 ∧ PH60_from_q40_900 q' α (mu85 k) = 0) ∨ cntN40nz_q40_900 q' α ≥ 43 := by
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
  have hqeq : evalSliceQ ((0 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xd2a0220000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 0 = 0 from rfl, baseQ_eq_0]
  have hseq : evalSliceS ((0 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x2c439682121adf79eaba5c419a1100a8726a4a9552a3a075088d3ff4261393985c1c14ce129f9a8ea735c2fecb084c60300b98213287261001d35638b1141620622d04c421040a0340ea94a01588448003259178001b9228ca02319082028500581a11205066d6d2947049b24c5101b429b5d1018b49b3802e8e84d5351200203e5292141a14022000a546191484418c3c415f93112644e0984201b8080003880e0206cf198020701042410c400f894014ca09ee29f800ce01264240001294380060120200e9430227cd20e910800c10024802a4c372d25a444003240d00008008040000200c0000e922bd050000000400300010009010418080011002000000 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 0 = 0 from rfl, baseS_eq_0]
  have hcc := checkChunk_spec [2482] S_INNER 0 0x2c439682121adf79eaba5c419a1100a8726a4a9552a3a075088d3ff4261393985c1c14ce129f9a8ea735c2fecb084c60300b98213287261001d35638b1141620622d04c421040a0340ea94a01588448003259178001b9228ca02319082028500581a11205066d6d2947049b24c5101b429b5d1018b49b3802e8e84d5351200203e5292141a14022000a546191484418c3c415f93112644e0984201b8080003880e0206cf198020701042410c400f894014ca09ee29f800ce01264240001294380060120200e9430227cd20e910800c10024802a4c372d25a444003240d00008008040000200c0000e922bd050000000400300010009010418080011002000000 chunk_0 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((0 <<< 12) ||| idx12)) (evalSliceS ((0 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([2482] : List Nat) := by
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
    subst hmem
    rw [hqeq, chunk_0_hit_0_q]
    cases useSig
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_0_hit_0_a α hα
    · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_0_hit_0_b α hα

private theorem baseQ_eq_1 : evalListXor B_OUTER.reverse 1 PART_900 = 0xdca6b21000 := by decide
private theorem baseS_eq_1 : evalListXor S_OUTER.reverse 1 PART_SYN_900 = 0x6cee14e7b492d800225094111cdb50497ed80802440530cfa49392fdfd17c44009d7d02d0063bea2d477d215933ee80122d9353491e129913b04b78939e45a401b57e9eb13eed46f240229050df8510de672594f3ff9272d8e56015c6795040022c52471a96435cfcf006f914bc970c466054b4c009115f07517262057716ec04891b9125e968b60a6754404842d89d8aaf6ee5a0251ca9ce14c98550c73c1001c738539e21430ac0590cb10020e01986d950e4979bdb0871200885dcc802580007aece761ef852f858f5004042080400a637203a9144b5323880600a262e0800044440c00181440a928d2110000000420200020000c10009880314012000000 := by decide
private theorem chunk_1_0 : checkChunk [65, 986, 1280, 1383, 1505, 3065, 3421] S_INNER_10 0 0x6cee14e7b492d800225094111cdb50497ed80802440530cfa49392fdfd17c44009d7d02d0063bea2d477d215933ee80122d9353491e129913b04b78939e45a401b57e9eb13eed46f240229050df8510de672594f3ff9272d8e56015c6795040022c52471a96435cfcf006f914bc970c466054b4c009115f07517262057716ec04891b9125e968b60a6754404842d89d8aaf6ee5a0251ca9ce14c98550c73c1001c738539e21430ac0590cb10020e01986d950e4979bdb0871200885dcc802580007aece761ef852f858f5004042080400a637203a9144b5323880600a262e0800044440c00181440a928d2110000000420200020000c10009880314012000000 = true := by decide
private theorem chunk_1_1 : checkChunk [65, 986, 1280, 1383, 1505, 3065, 3421] S_INNER_10 1 0xf0c26c64fed002e069f503020933f9501580d8ecf529617ba248284ee84070475f96be99c78ac25c42a1db9c8d2821be7d14b1121cab4614c719fe0878e3d601b1ae653f6671255eedd20e7181d918ead79d7060ae296a2f1fc91bdec34884876deacb9ca152193451fa4446e7eb2b4ad9f2b6ceef6ab7893bdf7f53143ee8803be90e7297bec960a02a13d6875e61f07a6fdc54385be3b7ebe592903e5fbdc3f9ef848d6fffb96101f904bfa63827f96be018a82a1b7c61bea6a518e151d8c529a161eb485cc545b725e5670dfcb94509b57a2953c040865c80db1cd3424587d07c370e1e21420c2d7f0c1184101147d2685f94104044033d56b440a41a080 = true := by decide
private theorem chunk_1_2 : checkChunk [65, 986, 1280, 1383, 1505, 3065, 3421] S_INNER_10 2 0x1e4f15819afe69adddf7feb832a892ac14ce7a4308ff2e3553ef2b5c67a55a1c14b815e76175391829b7f0a24c4c0ac4021bfb245aacae12cd8c9db0f7b9b3a062bd21ba637e4ca859ba351a3795a4a04a2d8919d126a5ad19be07a020eb857c713e0a01dee91ea03175ad099d1d0a86c462d273721582a86d66d06c22ce94647e64d618a2ed77d6594f662679775673e85f1604647776c7cd24e4319d13330804927f77bb6ce35172671f1dc1a7abee8cc6c949af4386067387818164ec8028304238295bf1fd3ba54f5dd28c11dfff73b4b1b1b1917e7a7bbfeb34dedbc0a852a53e6d40680c603ff2a2f81e60c00852bf699c400a1840c2f818781240408c = true := by decide
private theorem chunk_1_3 : checkChunk [65, 986, 1280, 1383, 1505, 3065, 3421] S_INNER_10 3 0x7dad27a06181b183f9383a990ee0fd706b4e7fcf83a888ed4d583b25743699586896ae23fd6e2b9f39ea3f0e17a060dec7138501ea8733e2baf9b5d949d3d48062f02e0286f78a9293653cf82270642301260750e43d142266149741ab4a0934252582c9bd980afcbb6a66dcb8aac8f60ff8b2539c723c208bcc01b944fc142c354bffedd5001020f538831f952f39b4450f059b25a3026052d6254d928509d4277f02068f87286b67e8444639ca280977edc68a545f81477a6d638d2679b82462a2c2d08e9bb4407bb25380f8ee942b294c94108db931213dffe085b18d04702fe6b911a1920c00540d80280621c1180fb9ec4501020c0069ad427c0a01e00c = true := by decide
theorem chunk_1 : checkChunk [65, 986, 1280, 1383, 1505, 3065, 3421] S_INNER 0 0x6cee14e7b492d800225094111cdb50497ed80802440530cfa49392fdfd17c44009d7d02d0063bea2d477d215933ee80122d9353491e129913b04b78939e45a401b57e9eb13eed46f240229050df8510de672594f3ff9272d8e56015c6795040022c52471a96435cfcf006f914bc970c466054b4c009115f07517262057716ec04891b9125e968b60a6754404842d89d8aaf6ee5a0251ca9ce14c98550c73c1001c738539e21430ac0590cb10020e01986d950e4979bdb0871200885dcc802580007aece761ef852f858f5004042080400a637203a9144b5323880600a262e0800044440c00181440a928d2110000000420200020000c10009880314012000000 = true := by
  have hx0 : (0x6cee14e7b492d800225094111cdb50497ed80802440530cfa49392fdfd17c44009d7d02d0063bea2d477d215933ee80122d9353491e129913b04b78939e45a401b57e9eb13eed46f240229050df8510de672594f3ff9272d8e56015c6795040022c52471a96435cfcf006f914bc970c466054b4c009115f07517262057716ec04891b9125e968b60a6754404842d89d8aaf6ee5a0251ca9ce14c98550c73c1001c738539e21430ac0590cb10020e01986d950e4979bdb0871200885dcc802580007aece761ef852f858f5004042080400a637203a9144b5323880600a262e0800044440c00181440a928d2110000000420200020000c10009880314012000000 ^^^ 0x72a101662e6cb1adffa76aa92e73c2e56a1672414cfa1efaf77cb9a19ab29e5c1d6fc5ca611687bafdc022b7df72e2c520c2ce10cb4d8783f6882a39ce5de9e079eac851709098c77db81c1f3a6df5adac5fd056eedf828097e806fc477e817c53fb2e70778d2b6ffe75c298d6d47a42a267993f728497581871f64c75bffaa436f56f0afc7bfcb6ff3a2222fd5adfab42a9f85e6626bc5b2c687c649160f20818e1fa4e5978d3fd77f7d40dc3a9aa76e153c700d6fe3681618709dca86ca5a83038d4ce3a1e781420c00dd688315fbf79d7c3b2188535295837ed347cb9202852e17a614070182096da70e91e60c00c729f69bc400608405a7829380040408c) = 0x1e4f15819afe69adddf7feb832a892ac14ce7a4308ff2e3553ef2b5c67a55a1c14b815e76175391829b7f0a24c4c0ac4021bfb245aacae12cd8c9db0f7b9b3a062bd21ba637e4ca859ba351a3795a4a04a2d8919d126a5ad19be07a020eb857c713e0a01dee91ea03175ad099d1d0a86c462d273721582a86d66d06c22ce94647e64d618a2ed77d6594f662679775673e85f1604647776c7cd24e4319d13330804927f77bb6ce35172671f1dc1a7abee8cc6c949af4386067387818164ec8028304238295bf1fd3ba54f5dd28c11dfff73b4b1b1b1917e7a7bbfeb34dedbc0a852a53e6d40680c603ff2a2f81e60c00852bf699c400a1840c2f818781240408c := by decide
  have hx1 : (0x6cee14e7b492d800225094111cdb50497ed80802440530cfa49392fdfd17c44009d7d02d0063bea2d477d215933ee80122d9353491e129913b04b78939e45a401b57e9eb13eed46f240229050df8510de672594f3ff9272d8e56015c6795040022c52471a96435cfcf006f914bc970c466054b4c009115f07517262057716ec04891b9125e968b60a6754404842d89d8aaf6ee5a0251ca9ce14c98550c73c1001c738539e21430ac0590cb10020e01986d950e4979bdb0871200885dcc802580007aece761ef852f858f5004042080400a637203a9144b5323880600a262e0800044440c00181440a928d2110000000420200020000c10009880314012000000 ^^^ 0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080) = 0xf0c26c64fed002e069f503020933f9501580d8ecf529617ba248284ee84070475f96be99c78ac25c42a1db9c8d2821be7d14b1121cab4614c719fe0878e3d601b1ae653f6671255eedd20e7181d918ead79d7060ae296a2f1fc91bdec34884876deacb9ca152193451fa4446e7eb2b4ad9f2b6ceef6ab7893bdf7f53143ee8803be90e7297bec960a02a13d6875e61f07a6fdc54385be3b7ebe592903e5fbdc3f9ef848d6fffb96101f904bfa63827f96be018a82a1b7c61bea6a518e151d8c529a161eb485cc545b725e5670dfcb94509b57a2953c040865c80db1cd3424587d07c370e1e21420c2d7f0c1184101147d2685f94104044033d56b440a41a080 := by decide
  have hx2 : (0x1e4f15819afe69adddf7feb832a892ac14ce7a4308ff2e3553ef2b5c67a55a1c14b815e76175391829b7f0a24c4c0ac4021bfb245aacae12cd8c9db0f7b9b3a062bd21ba637e4ca859ba351a3795a4a04a2d8919d126a5ad19be07a020eb857c713e0a01dee91ea03175ad099d1d0a86c462d273721582a86d66d06c22ce94647e64d618a2ed77d6594f662679775673e85f1604647776c7cd24e4319d13330804927f77bb6ce35172671f1dc1a7abee8cc6c949af4386067387818164ec8028304238295bf1fd3ba54f5dd28c11dfff73b4b1b1b1917e7a7bbfeb34dedbc0a852a53e6d40680c603ff2a2f81e60c00852bf699c400a1840c2f818781240408c ^^^ 0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080) = 0x7dad27a06181b183f9383a990ee0fd706b4e7fcf83a888ed4d583b25743699586896ae23fd6e2b9f39ea3f0e17a060dec7138501ea8733e2baf9b5d949d3d48062f02e0286f78a9293653cf82270642301260750e43d142266149741ab4a0934252582c9bd980afcbb6a66dcb8aac8f60ff8b2539c723c208bcc01b944fc142c354bffedd5001020f538831f952f39b4450f059b25a3026052d6254d928509d4277f02068f87286b67e8444639ca280977edc68a545f81477a6d638d2679b82462a2c2d08e9bb4407bb25380f8ee942b294c94108db931213dffe085b18d04702fe6b911a1920c00540d80280621c1180fb9ec4501020c0069ad427c0a01e00c := by decide
  have h01 : checkChunk [65, 986, 1280, 1383, 1505, 3065, 3421] (0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080 :: S_INNER_10) 0 0x6cee14e7b492d800225094111cdb50497ed80802440530cfa49392fdfd17c44009d7d02d0063bea2d477d215933ee80122d9353491e129913b04b78939e45a401b57e9eb13eed46f240229050df8510de672594f3ff9272d8e56015c6795040022c52471a96435cfcf006f914bc970c466054b4c009115f07517262057716ec04891b9125e968b60a6754404842d89d8aaf6ee5a0251ca9ce14c98550c73c1001c738539e21430ac0590cb10020e01986d950e4979bdb0871200885dcc802580007aece761ef852f858f5004042080400a637203a9144b5323880600a262e0800044440c00181440a928d2110000000420200020000c10009880314012000000 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_1_0, by rw [hx1]; exact chunk_1_1⟩
  have h23 : checkChunk [65, 986, 1280, 1383, 1505, 3065, 3421] (0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080 :: S_INNER_10) 1 0x1e4f15819afe69adddf7feb832a892ac14ce7a4308ff2e3553ef2b5c67a55a1c14b815e76175391829b7f0a24c4c0ac4021bfb245aacae12cd8c9db0f7b9b3a062bd21ba637e4ca859ba351a3795a4a04a2d8919d126a5ad19be07a020eb857c713e0a01dee91ea03175ad099d1d0a86c462d273721582a86d66d06c22ce94647e64d618a2ed77d6594f662679775673e85f1604647776c7cd24e4319d13330804927f77bb6ce35172671f1dc1a7abee8cc6c949af4386067387818164ec8028304238295bf1fd3ba54f5dd28c11dfff73b4b1b1b1917e7a7bbfeb34dedbc0a852a53e6d40680c603ff2a2f81e60c00852bf699c400a1840c2f818781240408c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_1_2, by rw [hx2]; exact chunk_1_3⟩
  change checkChunk [65, 986, 1280, 1383, 1505, 3065, 3421] (0x72a101662e6cb1adffa76aa92e73c2e56a1672414cfa1efaf77cb9a19ab29e5c1d6fc5ca611687bafdc022b7df72e2c520c2ce10cb4d8783f6882a39ce5de9e079eac851709098c77db81c1f3a6df5adac5fd056eedf828097e806fc477e817c53fb2e70778d2b6ffe75c298d6d47a42a267993f728497581871f64c75bffaa436f56f0afc7bfcb6ff3a2222fd5adfab42a9f85e6626bc5b2c687c649160f20818e1fa4e5978d3fd77f7d40dc3a9aa76e153c700d6fe3681618709dca86ca5a83038d4ce3a1e781420c00dd688315fbf79d7c3b2188535295837ed347cb9202852e17a614070182096da70e91e60c00c729f69bc400608405a7829380040408c :: 0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080 :: S_INNER_10) 0 0x6cee14e7b492d800225094111cdb50497ed80802440530cfa49392fdfd17c44009d7d02d0063bea2d477d215933ee80122d9353491e129913b04b78939e45a401b57e9eb13eed46f240229050df8510de672594f3ff9272d8e56015c6795040022c52471a96435cfcf006f914bc970c466054b4c009115f07517262057716ec04891b9125e968b60a6754404842d89d8aaf6ee5a0251ca9ce14c98550c73c1001c738539e21430ac0590cb10020e01986d950e4979bdb0871200885dcc802580007aece761ef852f858f5004042080400a637203a9144b5323880600a262e0800044440c00181440a928d2110000000420200020000c10009880314012000000 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_1_hit_0_q : evalListXor B_INNER 65 0xdca6b21000 = 0xf02d2a1820 := by decide
private theorem chunk_1_hit_0_a : checkWit900 0xf02d2a1820 false 0 [0, 1, 6, 63, 13, 16, 35, 23, 44, 9] [] = true := by decide
private theorem chunk_1_hit_0_b : checkWit900 (sig900Inv 0xf02d2a1820) false 0 [0, 3, 8, 35, 12, 16, 36, 78, 60] [] = true := by decide
private theorem chunk_1_hit_1_q : evalListXor B_INNER 986 0xdca6b21000 = 0xf9207715bc := by decide
private theorem chunk_1_hit_1_a : checkWit900 0xf9207715bc true 142 [0, 1, 2, 22, 4, 5, 78, 48, 69, 49, 58, 15, 17, 21, 52] [6, 7, 8, 9, 11, 27, 32, 35, 41, 42, 44, 46, 50, 52, 55, 57, 59, 61, 62, 68, 69, 70, 71, 74, 75, 80, 82, 83, 85, 89, 90, 92, 93, 96, 98, 101, 102, 108, 111, 112, 127, 134, 136] = true := by decide
private theorem chunk_1_hit_1_b : checkWit900 (sig900Inv 0xf9207715bc) true 170 [0, 1, 2, 76, 11, 18, 27, 45, 26, 37, 70, 24, 28, 43] [1, 13, 15, 22, 24, 25, 26, 28, 34, 37, 38, 40, 45, 46, 48, 51, 56, 59, 60, 69, 73, 75, 78, 80, 81, 84, 91, 101, 103, 109, 111, 112, 114, 116, 120, 122, 127, 133, 134, 135, 137, 141, 143] = true := by decide
private theorem chunk_1_hit_2_q : evalListXor B_INNER 1280 0xdca6b21000 = 0xfdade100a := by decide
private theorem chunk_1_hit_2_a : checkWit900 0xfdade100a true 78 [0, 1, 7, 10, 76, 49, 9, 14, 40, 18, 21, 35, 41] [5, 7, 9, 12, 18, 20, 22, 23, 24, 28, 29, 30, 37, 40, 42, 43, 49, 56, 57, 59, 67, 68, 72, 74, 76, 77, 78, 87, 93, 106, 109, 110, 111, 112, 113, 115, 116, 121, 122, 123, 124, 125, 126] = true := by decide
private theorem chunk_1_hit_2_b : checkWit900 (sig900Inv 0xfdade100a) true 167 [0, 5, 7, 61, 9, 20, 29, 39, 32, 46, 47, 53, 51, 63] [3, 6, 7, 10, 16, 21, 22, 28, 30, 31, 32, 34, 35, 38, 43, 45, 46, 47, 50, 52, 54, 55, 60, 61, 77, 78, 85, 87, 88, 89, 92, 98, 102, 103, 105, 112, 125, 129, 130, 134, 135, 138, 140] = true := by decide
private theorem chunk_1_hit_3_q : evalListXor B_INNER 1383 0xdca6b21000 = 0xf3b3ee1e6a := by decide
private theorem chunk_1_hit_3_a : checkWit900 0xf3b3ee1e6a true 203 [0, 1, 3, 4, 5, 13, 43, 39, 10, 45, 23, 78, 8, 17, 37] [4, 5, 8, 9, 11, 16, 24, 25, 32, 35, 41, 42, 45, 47, 52, 55, 58, 61, 62, 68, 69, 70, 71, 72, 73, 80, 83, 88, 89, 90, 94, 97, 99, 101, 102, 108, 111, 119, 122, 124, 126, 128, 129] = true := by decide
private theorem chunk_1_hit_3_b : checkWit900 (sig900Inv 0xf3b3ee1e6a) true 118 [0, 2, 4, 43, 5, 10, 49, 17, 14, 21, 22, 39, 65, 27, 33, 62] [1, 2, 4, 9, 12, 18, 19, 20, 22, 27, 28, 30, 31, 37, 46, 51, 52, 55, 56, 58, 62, 64, 69, 70, 72, 77, 78, 85, 98, 100, 105, 110, 115, 121, 126, 133, 136, 143, 146, 152, 156, 159, 161] = true := by decide
private theorem chunk_1_hit_4_q : evalListXor B_INNER 1505 0xdca6b21000 = 0xad2436187a := by decide
private theorem chunk_1_hit_4_a : checkWit900 0xad2436187a false 0 [0, 6, 9, 59, 63, 73] [] = true := by decide
private theorem chunk_1_hit_4_b : checkWit900 (sig900Inv 0xad2436187a) false 0 [0, 3, 8, 18, 15, 24, 74, 78] [] = true := by decide
private theorem chunk_1_hit_5_q : evalListXor B_INNER 3065 0xdca6b21000 = 0xfa27f719fd := by decide
private theorem chunk_1_hit_5_a : checkWit900 0xfa27f719fd false 0 [0, 1, 2, 31, 47, 50] [] = true := by decide
private theorem chunk_1_hit_5_b : checkWit900 (sig900Inv 0xfa27f719fd) false 0 [0, 1, 2, 22, 8, 25, 58, 43, 66] [] = true := by decide
private theorem chunk_1_hit_6_q : evalListXor B_INNER 3421 0xdca6b21000 = 0xa2e2e01bab := by decide
private theorem chunk_1_hit_6_a : checkWit900 0xa2e2e01bab true 68 [0, 8, 14, 33, 15, 17, 79, 29, 25, 41, 43, 35, 36, 64, 74] [6, 9, 13, 15, 18, 24, 40, 42, 43, 47, 49, 50, 51, 52, 53, 54, 59, 60, 62, 63, 64, 66, 68, 73, 76, 77, 78, 81, 82, 83, 87, 88, 89, 91, 93, 96, 109, 110, 111, 116, 118, 119, 126] = true := by decide
private theorem chunk_1_hit_6_b : checkWit900 (sig900Inv 0xa2e2e01bab) true 112 [0, 4, 7, 59, 8, 16, 34, 64, 55, 33, 32, 18, 39, 37, 50] [8, 10, 12, 13, 19, 20, 21, 22, 24, 27, 28, 30, 38, 40, 41, 45, 46, 47, 50, 63, 70, 78, 86, 87, 88, 89, 92, 93, 94, 98, 100, 105, 108, 109, 111, 123, 125, 135, 137, 140, 141, 142, 143] = true := by decide
private theorem chunk_1_kill (idx12 α : Nat) (useSig : Bool)
    (h12 : idx12 < 4096) (hα : α < 256)
    (hm0 : M0_q40_900 (evalSliceQ ((1 <<< 12) ||| idx12)) ≥ 39) :
    let q' := if useSig then sig900Inv (evalSliceQ ((1 <<< 12) ||| idx12)) else evalSliceQ ((1 <<< 12) ||| idx12)
    (∃ k, k < 85 ∧ PH60_from_q40_900 q' α (mu85 k) = 0) ∨ cntN40nz_q40_900 q' α ≥ 43 := by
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
  have hqeq : evalSliceQ ((1 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xdca6b21000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 1 = 1 from rfl, baseQ_eq_1]
  have hseq : evalSliceS ((1 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x6cee14e7b492d800225094111cdb50497ed80802440530cfa49392fdfd17c44009d7d02d0063bea2d477d215933ee80122d9353491e129913b04b78939e45a401b57e9eb13eed46f240229050df8510de672594f3ff9272d8e56015c6795040022c52471a96435cfcf006f914bc970c466054b4c009115f07517262057716ec04891b9125e968b60a6754404842d89d8aaf6ee5a0251ca9ce14c98550c73c1001c738539e21430ac0590cb10020e01986d950e4979bdb0871200885dcc802580007aece761ef852f858f5004042080400a637203a9144b5323880600a262e0800044440c00181440a928d2110000000420200020000c10009880314012000000 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 1 = 1 from rfl, baseS_eq_1]
  have hcc := checkChunk_spec [65, 986, 1280, 1383, 1505, 3065, 3421] S_INNER 0 0x6cee14e7b492d800225094111cdb50497ed80802440530cfa49392fdfd17c44009d7d02d0063bea2d477d215933ee80122d9353491e129913b04b78939e45a401b57e9eb13eed46f240229050df8510de672594f3ff9272d8e56015c6795040022c52471a96435cfcf006f914bc970c466054b4c009115f07517262057716ec04891b9125e968b60a6754404842d89d8aaf6ee5a0251ca9ce14c98550c73c1001c738539e21430ac0590cb10020e01986d950e4979bdb0871200885dcc802580007aece761ef852f858f5004042080400a637203a9144b5323880600a262e0800044440c00181440a928d2110000000420200020000c10009880314012000000 chunk_1 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((1 <<< 12) ||| idx12)) (evalSliceS ((1 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([65, 986, 1280, 1383, 1505, 3065, 3421] : List Nat) := by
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
    · rw [hqeq, chunk_1_hit_0_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_0_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_0_b α hα
    · rw [hqeq, chunk_1_hit_1_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_1_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_1_b α hα
    · rw [hqeq, chunk_1_hit_2_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_2_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_2_b α hα
    · rw [hqeq, chunk_1_hit_3_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_3_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_3_b α hα
    · rw [hqeq, chunk_1_hit_4_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_4_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_4_b α hα
    · rw [hqeq, chunk_1_hit_5_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_5_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_5_b α hα
    · rw [hqeq, chunk_1_hit_6_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_6_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_6_b α hα

private theorem baseQ_eq_2 : evalListXor B_OUTER.reverse 2 PART_900 = 0xb017342000 := by decide
private theorem baseS_eq_2 : evalListXor S_OUTER.reverse 2 PART_SYN_900 = 0x150cfdcd596c29941e6acb58acbb0a7f71c9b0df0a36be77c82a3214d380de0852458b99547ea707ce02821143e6a4a3b63e4848b00802f919b1e59008046b2801100a07c3f310c3e75720b5d580b02e19a9c736093a156860813414aa44ac205e998e97c3f7815fb54828edb51e71d23c78d914a86aa1004568fc9d248f385865be84f7a5e0064670882026d55c3593142ef18145037a2018a61938c045c6482688806839ea1abd96b221824ba3b00f541e4c8252c930443d1b29ac12b161f045c72c4447e5a021a6c76a6cb5a49230388880238722e079046de58867a7bd300df7683ba1181c40478fc82816016108055da84d81861c00298fa2380e214098 := by decide
private theorem chunk_2_0 : checkChunk [1873, 2245, 2357, 2741, 3852, 3861] S_INNER_10 0 0x150cfdcd596c29941e6acb58acbb0a7f71c9b0df0a36be77c82a3214d380de0852458b99547ea707ce02821143e6a4a3b63e4848b00802f919b1e59008046b2801100a07c3f310c3e75720b5d580b02e19a9c736093a156860813414aa44ac205e998e97c3f7815fb54828edb51e71d23c78d914a86aa1004568fc9d248f385865be84f7a5e0064670882026d55c3593142ef18145037a2018a61938c045c6482688806839ea1abd96b221824ba3b00f541e4c8252c930443d1b29ac12b161f045c72c4447e5a021a6c76a6cb5a49230388880238722e079046de58867a7bd300df7683ba1181c40478fc82816016108055da84d81861c00298fa2380e214098 = true := by decide
private theorem chunk_2_1 : checkChunk [1873, 2245, 2357, 2741, 3852, 3861] S_INNER_10 1 0x76eecfeca213f1ba3aa50f7990f365a30e49b553816118afd69d226dc0131d4c2e6b305dc865b580de5f4dbd180aceb97336366d00239f096ec4cdf9b66e0c08015d05bf267ad6f92d882957c06570ad52a2497f3c21a4e71f2ba4f521e520680a82065fa08695033f57e33890a9b3a2f7e2b934460d1f88a3c22d4842bdb8102e91ad02d20d61b0dcffc51f39045a54b97ee21e04d70e878754d844cfd3fc940565fd190d01d187833d7ad9b3ce33e8af354341a9d5370534f1cba0502459fc1727d6bd928fe95a783a643ec15bd9e46270a582bb0aaf22422dee3908f179e870b4ef4740e21c202c70eaf80e406018585b2d94c08e084082daf83c1660e018 = true := by decide
private theorem chunk_2_2 : checkChunk [1873, 2245, 2357, 2741, 3852, 3861] S_INNER_10 2 0x67adfcab77009839e1cda1f182c8c89a1bdfc29e46cca08d3f568bb5493240544f2a4e53356820bd33c2a0a69c94466696fc86587b45857aef39cfa9c65982c878fac256b36388049aef3caaefed4583b5f61760e7e597e8f76932e8ed3a2d5c0d62a0e7b47aaa304b3dea7563ca0b909e1f402bdaee36585d190ad15130c2fc534bebfd599bfaf08fb202042806ea38568709df2325c67b34ce655c512534403e697a266092c940e145f58f880a1a79b54d8b82843706c55c9c2070baddc45875fff88a7dfbd835860767ba3d95cd8f415f43919fa7d5505c5a08bc1b1e9d185f16125ae1680460d155b8c10861a10477c2c1f1c180144073f78b000e610014 = true := by decide
private theorem chunk_2_3 : checkChunk [1873, 2245, 2357, 2741, 3852, 3861] S_INNER_10 3 0x44fce8a8c7f4017c50265d0be80a746645fc712cd9b065521e19bcc5aa183103304f597a973323a239f6f0ac7782c7c53f4f87dcb6e188a984ce7c07833e5e878b7cdee56ea4e3e50303548fa088500fefd9929d2fe266788c3a209669ba1145979282fd70bbe6cc12221a0467dc9e05585200b348988d0bbb3db04370242b41864c2082e769d0623c5e73dc45e85fffbd71a4062f1b2dcab3ca4205eb30e9c1d8407575479027af4caaed47067999e4e6684417f2b01845576c27cf848fc54271f0273a891914e58fa69e8496a865b1ba76630a38f9a0b1a1a030d744859c02255952600920400baaa9a111020a0142ac4442880880000d8a2d1041620a094 = true := by decide
theorem chunk_2 : checkChunk [1873, 2245, 2357, 2741, 3852, 3861] S_INNER 0 0x150cfdcd596c29941e6acb58acbb0a7f71c9b0df0a36be77c82a3214d380de0852458b99547ea707ce02821143e6a4a3b63e4848b00802f919b1e59008046b2801100a07c3f310c3e75720b5d580b02e19a9c736093a156860813414aa44ac205e998e97c3f7815fb54828edb51e71d23c78d914a86aa1004568fc9d248f385865be84f7a5e0064670882026d55c3593142ef18145037a2018a61938c045c6482688806839ea1abd96b221824ba3b00f541e4c8252c930443d1b29ac12b161f045c72c4447e5a021a6c76a6cb5a49230388880238722e079046de58867a7bd300df7683ba1181c40478fc82816016108055da84d81861c00298fa2380e214098 = true := by
  have hx0 : (0x150cfdcd596c29941e6acb58acbb0a7f71c9b0df0a36be77c82a3214d380de0852458b99547ea707ce02821143e6a4a3b63e4848b00802f919b1e59008046b2801100a07c3f310c3e75720b5d580b02e19a9c736093a156860813414aa44ac205e998e97c3f7815fb54828edb51e71d23c78d914a86aa1004568fc9d248f385865be84f7a5e0064670882026d55c3593142ef18145037a2018a61938c045c6482688806839ea1abd96b221824ba3b00f541e4c8252c930443d1b29ac12b161f045c72c4447e5a021a6c76a6cb5a49230388880238722e079046de58867a7bd300df7683ba1181c40478fc82816016108055da84d81861c00298fa2380e214098 ^^^ 0x72a101662e6cb1adffa76aa92e73c2e56a1672414cfa1efaf77cb9a19ab29e5c1d6fc5ca611687bafdc022b7df72e2c520c2ce10cb4d8783f6882a39ce5de9e079eac851709098c77db81c1f3a6df5adac5fd056eedf828097e806fc477e817c53fb2e70778d2b6ffe75c298d6d47a42a267993f728497581871f64c75bffaa436f56f0afc7bfcb6ff3a2222fd5adfab42a9f85e6626bc5b2c687c649160f20818e1fa4e5978d3fd77f7d40dc3a9aa76e153c700d6fe3681618709dca86ca5a83038d4ce3a1e781420c00dd688315fbf79d7c3b2188535295837ed347cb9202852e17a614070182096da70e91e60c00c729f69bc400608405a7829380040408c) = 0x67adfcab77009839e1cda1f182c8c89a1bdfc29e46cca08d3f568bb5493240544f2a4e53356820bd33c2a0a69c94466696fc86587b45857aef39cfa9c65982c878fac256b36388049aef3caaefed4583b5f61760e7e597e8f76932e8ed3a2d5c0d62a0e7b47aaa304b3dea7563ca0b909e1f402bdaee36585d190ad15130c2fc534bebfd599bfaf08fb202042806ea38568709df2325c67b34ce655c512534403e697a266092c940e145f58f880a1a79b54d8b82843706c55c9c2070baddc45875fff88a7dfbd835860767ba3d95cd8f415f43919fa7d5505c5a08bc1b1e9d185f16125ae1680460d155b8c10861a10477c2c1f1c180144073f78b000e610014 := by decide
  have hx1 : (0x150cfdcd596c29941e6acb58acbb0a7f71c9b0df0a36be77c82a3214d380de0852458b99547ea707ce02821143e6a4a3b63e4848b00802f919b1e59008046b2801100a07c3f310c3e75720b5d580b02e19a9c736093a156860813414aa44ac205e998e97c3f7815fb54828edb51e71d23c78d914a86aa1004568fc9d248f385865be84f7a5e0064670882026d55c3593142ef18145037a2018a61938c045c6482688806839ea1abd96b221824ba3b00f541e4c8252c930443d1b29ac12b161f045c72c4447e5a021a6c76a6cb5a49230388880238722e079046de58867a7bd300df7683ba1181c40478fc82816016108055da84d81861c00298fa2380e214098 ^^^ 0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080) = 0x76eecfeca213f1ba3aa50f7990f365a30e49b553816118afd69d226dc0131d4c2e6b305dc865b580de5f4dbd180aceb97336366d00239f096ec4cdf9b66e0c08015d05bf267ad6f92d882957c06570ad52a2497f3c21a4e71f2ba4f521e520680a82065fa08695033f57e33890a9b3a2f7e2b934460d1f88a3c22d4842bdb8102e91ad02d20d61b0dcffc51f39045a54b97ee21e04d70e878754d844cfd3fc940565fd190d01d187833d7ad9b3ce33e8af354341a9d5370534f1cba0502459fc1727d6bd928fe95a783a643ec15bd9e46270a582bb0aaf22422dee3908f179e870b4ef4740e21c202c70eaf80e406018585b2d94c08e084082daf83c1660e018 := by decide
  have hx2 : (0x67adfcab77009839e1cda1f182c8c89a1bdfc29e46cca08d3f568bb5493240544f2a4e53356820bd33c2a0a69c94466696fc86587b45857aef39cfa9c65982c878fac256b36388049aef3caaefed4583b5f61760e7e597e8f76932e8ed3a2d5c0d62a0e7b47aaa304b3dea7563ca0b909e1f402bdaee36585d190ad15130c2fc534bebfd599bfaf08fb202042806ea38568709df2325c67b34ce655c512534403e697a266092c940e145f58f880a1a79b54d8b82843706c55c9c2070baddc45875fff88a7dfbd835860767ba3d95cd8f415f43919fa7d5505c5a08bc1b1e9d185f16125ae1680460d155b8c10861a10477c2c1f1c180144073f78b000e610014 ^^^ 0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080) = 0x44fce8a8c7f4017c50265d0be80a746645fc712cd9b065521e19bcc5aa183103304f597a973323a239f6f0ac7782c7c53f4f87dcb6e188a984ce7c07833e5e878b7cdee56ea4e3e50303548fa088500fefd9929d2fe266788c3a209669ba1145979282fd70bbe6cc12221a0467dc9e05585200b348988d0bbb3db04370242b41864c2082e769d0623c5e73dc45e85fffbd71a4062f1b2dcab3ca4205eb30e9c1d8407575479027af4caaed47067999e4e6684417f2b01845576c27cf848fc54271f0273a891914e58fa69e8496a865b1ba76630a38f9a0b1a1a030d744859c02255952600920400baaa9a111020a0142ac4442880880000d8a2d1041620a094 := by decide
  have h01 : checkChunk [1873, 2245, 2357, 2741, 3852, 3861] (0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080 :: S_INNER_10) 0 0x150cfdcd596c29941e6acb58acbb0a7f71c9b0df0a36be77c82a3214d380de0852458b99547ea707ce02821143e6a4a3b63e4848b00802f919b1e59008046b2801100a07c3f310c3e75720b5d580b02e19a9c736093a156860813414aa44ac205e998e97c3f7815fb54828edb51e71d23c78d914a86aa1004568fc9d248f385865be84f7a5e0064670882026d55c3593142ef18145037a2018a61938c045c6482688806839ea1abd96b221824ba3b00f541e4c8252c930443d1b29ac12b161f045c72c4447e5a021a6c76a6cb5a49230388880238722e079046de58867a7bd300df7683ba1181c40478fc82816016108055da84d81861c00298fa2380e214098 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_2_0, by rw [hx1]; exact chunk_2_1⟩
  have h23 : checkChunk [1873, 2245, 2357, 2741, 3852, 3861] (0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080 :: S_INNER_10) 1 0x67adfcab77009839e1cda1f182c8c89a1bdfc29e46cca08d3f568bb5493240544f2a4e53356820bd33c2a0a69c94466696fc86587b45857aef39cfa9c65982c878fac256b36388049aef3caaefed4583b5f61760e7e597e8f76932e8ed3a2d5c0d62a0e7b47aaa304b3dea7563ca0b909e1f402bdaee36585d190ad15130c2fc534bebfd599bfaf08fb202042806ea38568709df2325c67b34ce655c512534403e697a266092c940e145f58f880a1a79b54d8b82843706c55c9c2070baddc45875fff88a7dfbd835860767ba3d95cd8f415f43919fa7d5505c5a08bc1b1e9d185f16125ae1680460d155b8c10861a10477c2c1f1c180144073f78b000e610014 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_2_2, by rw [hx2]; exact chunk_2_3⟩
  change checkChunk [1873, 2245, 2357, 2741, 3852, 3861] (0x72a101662e6cb1adffa76aa92e73c2e56a1672414cfa1efaf77cb9a19ab29e5c1d6fc5ca611687bafdc022b7df72e2c520c2ce10cb4d8783f6882a39ce5de9e079eac851709098c77db81c1f3a6df5adac5fd056eedf828097e806fc477e817c53fb2e70778d2b6ffe75c298d6d47a42a267993f728497581871f64c75bffaa436f56f0afc7bfcb6ff3a2222fd5adfab42a9f85e6626bc5b2c687c649160f20818e1fa4e5978d3fd77f7d40dc3a9aa76e153c700d6fe3681618709dca86ca5a83038d4ce3a1e781420c00dd688315fbf79d7c3b2188535295837ed347cb9202852e17a614070182096da70e91e60c00c729f69bc400608405a7829380040408c :: 0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080 :: S_INNER_10) 0 0x150cfdcd596c29941e6acb58acbb0a7f71c9b0df0a36be77c82a3214d380de0852458b99547ea707ce02821143e6a4a3b63e4848b00802f919b1e59008046b2801100a07c3f310c3e75720b5d580b02e19a9c736093a156860813414aa44ac205e998e97c3f7815fb54828edb51e71d23c78d914a86aa1004568fc9d248f385865be84f7a5e0064670882026d55c3593142ef18145037a2018a61938c045c6482688806839ea1abd96b221824ba3b00f541e4c8252c930443d1b29ac12b161f045c72c4447e5a021a6c76a6cb5a49230388880238722e079046de58867a7bd300df7683ba1181c40478fc82816016108055da84d81861c00298fa2380e214098 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_2_hit_0_q : evalListXor B_INNER 1873 0xb017342000 = 0xc25df928ae := by decide
private theorem chunk_2_hit_0_a : checkWit900 0xc25df928ae true 33 [0, 1, 2, 10, 5, 29, 37, 78, 32, 39, 77, 41, 68, 58, 73] [7, 16, 17, 18, 19, 22, 23, 28, 29, 32, 40, 42, 44, 49, 50, 52, 62, 70, 71, 72, 76, 77, 82, 83, 84, 85, 86, 87, 88, 89, 99, 113, 115, 116, 119, 121, 123, 130, 131, 135, 141, 147, 152] = true := by decide
private theorem chunk_2_hit_0_b : checkWit900 (sig900Inv 0xc25df928ae) true 57 [0, 1, 5, 38, 6, 34, 61, 82, 16, 43, 29, 73, 84, 33] [2, 3, 4, 5, 14, 15, 26, 27, 30, 31, 32, 38, 40, 43, 46, 52, 57, 59, 63, 66, 72, 73, 76, 77, 79, 84, 85, 88, 89, 94, 95, 104, 108, 113, 116, 122, 124, 129, 134, 135, 136, 137, 138] = true := by decide
private theorem chunk_2_hit_1_q : evalListXor B_INNER 2245 0xb017342000 = 0x9cd5a22a31 := by decide
private theorem chunk_2_hit_1_a : checkWit900 0x9cd5a22a31 true 187 [0, 2, 4, 23, 5, 22, 16, 40, 67, 33, 45, 18, 8, 14, 39] [6, 10, 14, 21, 22, 30, 33, 36, 39, 40, 41, 42, 44, 48, 51, 53, 56, 57, 59, 64, 67, 68, 69, 71, 75, 76, 80, 83, 84, 87, 88, 91, 92, 93, 95, 98, 105, 110, 122, 132, 152, 156, 159] = true := by decide
private theorem chunk_2_hit_1_b : checkWit900 (sig900Inv 0x9cd5a22a31) true 51 [0, 1, 2, 54, 4, 8, 39, 29, 7, 76, 19, 34, 59, 65] [1, 11, 12, 16, 22, 24, 31, 41, 48, 56, 57, 59, 60, 62, 67, 69, 70, 77, 79, 81, 82, 84, 87, 94, 97, 99, 101, 103, 107, 110, 112, 114, 116, 118, 119, 121, 127, 133, 135, 136, 138, 140, 144] = true := by decide
private theorem chunk_2_hit_2_q : evalListXor B_INNER 2357 0xb017342000 = 0xe2bf0a2ac9 := by decide
private theorem chunk_2_hit_2_a : checkWit900 0xe2bf0a2ac9 true 255 [0, 2, 3, 25, 84, 4, 5, 12, 14, 43, 58, 27, 10, 44, 52] [5, 6, 10, 14, 20, 23, 28, 31, 33, 39, 40, 41, 42, 44, 49, 50, 51, 53, 57, 58, 67, 68, 69, 71, 75, 76, 81, 85, 86, 87, 89, 90, 93, 94, 97, 98, 105, 110, 122, 132, 151, 152, 156] = true := by decide
private theorem chunk_2_hit_2_b : checkWit900 (sig900Inv 0xe2bf0a2ac9) true 118 [0, 1, 2, 22, 5, 39, 19, 6, 7, 29, 34, 44, 61] [1, 6, 11, 17, 20, 22, 24, 35, 41, 48, 52, 56, 57, 59, 60, 69, 70, 73, 77, 79, 82, 87, 90, 94, 97, 100, 103, 104, 107, 109, 111, 116, 118, 119, 120, 122, 127, 133, 135, 137, 138, 140, 144] = true := by decide
private theorem chunk_2_hit_3_q : evalListXor B_INNER 2741 0xb017342000 = 0x603a552ad5 := by decide
private theorem chunk_2_hit_3_a : checkWit900 0x603a552ad5 true 92 [0, 3, 4, 61, 6, 16, 74, 76, 9, 15, 48, 40, 35, 72] [3, 6, 7, 8, 11, 14, 20, 28, 30, 31, 36, 37, 40, 41, 42, 44, 51, 53, 57, 63, 66, 67, 70, 71, 75, 80, 81, 83, 87, 91, 93, 96, 97, 101, 105, 112, 122, 129, 132, 139, 144, 145, 152] = true := by decide
private theorem chunk_2_hit_3_b : checkWit900 (sig900Inv 0x603a552ad5) true 136 [0, 2, 3, 25, 8, 36, 53, 22, 50, 59, 27, 20, 24, 29, 37, 47] [6, 12, 17, 19, 23, 24, 41, 46, 48, 50, 51, 55, 56, 57, 59, 60, 67, 70, 71, 72, 76, 77, 79, 81, 82, 83, 87, 90, 94, 103, 107, 110, 111, 114, 118, 119, 121, 129, 132, 133, 135, 136, 138] = true := by decide
private theorem chunk_2_hit_4_q : evalListXor B_INNER 3852 0xb017342000 = 0x6f65c7230f := by decide
private theorem chunk_2_hit_4_a : checkWit900 0x6f65c7230f true 43 [0, 3, 5, 56, 8, 13, 15, 38, 41, 67, 83, 16, 73, 33, 66] [13, 22, 23, 24, 25, 26, 27, 28, 29, 32, 38, 40, 42, 52, 54, 56, 59, 60, 62, 66, 70, 71, 76, 77, 82, 83, 88, 89, 92, 93, 94, 95, 105, 113, 123, 125, 126, 132, 133, 134, 135, 136, 137] = true := by decide
private theorem chunk_2_hit_4_b : checkWit900 (sig900Inv 0x6f65c7230f) true 238 [0, 4, 8, 33, 12, 17, 25, 29, 44, 82, 28, 37, 84, 19, 63] [8, 9, 16, 17, 19, 20, 21, 24, 35, 45, 46, 48, 52, 57, 63, 66, 67, 70, 71, 73, 79, 84, 85, 88, 89, 94, 95, 99, 101, 103, 110, 113, 122, 124, 127, 130, 131, 140, 141, 142, 143, 144, 145] = true := by decide
private theorem chunk_2_hit_5_q : evalListXor B_INNER 3861 0xb017342000 = 0x3d33492a8f := by decide
private theorem chunk_2_hit_5_a : checkWit900 0x3d33492a8f true 172 [0, 1, 6, 9, 73, 8, 10, 51, 23, 34, 24, 40, 16, 27] [3, 5, 7, 8, 11, 14, 20, 28, 30, 31, 37, 39, 40, 41, 42, 44, 51, 53, 57, 63, 64, 66, 68, 70, 75, 80, 81, 83, 87, 91, 93, 96, 98, 102, 105, 112, 122, 130, 132, 136, 142, 152, 153] = true := by decide
private theorem chunk_2_hit_5_b : checkWit900 (sig900Inv 0x3d33492a8f) true 91 [0, 3, 4, 8, 30, 5, 12, 24, 78, 36, 68, 17, 20] [1, 6, 12, 17, 19, 23, 24, 28, 41, 48, 50, 55, 56, 57, 59, 60, 69, 71, 76, 79, 81, 82, 87, 90, 94, 97, 100, 103, 107, 110, 111, 113, 116, 118, 121, 122, 127, 129, 132, 136, 138, 144, 147] = true := by decide
private theorem chunk_2_kill (idx12 α : Nat) (useSig : Bool)
    (h12 : idx12 < 4096) (hα : α < 256)
    (hm0 : M0_q40_900 (evalSliceQ ((2 <<< 12) ||| idx12)) ≥ 39) :
    let q' := if useSig then sig900Inv (evalSliceQ ((2 <<< 12) ||| idx12)) else evalSliceQ ((2 <<< 12) ||| idx12)
    (∃ k, k < 85 ∧ PH60_from_q40_900 q' α (mu85 k) = 0) ∨ cntN40nz_q40_900 q' α ≥ 43 := by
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
  have hqeq : evalSliceQ ((2 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xb017342000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 2 = 2 from rfl, baseQ_eq_2]
  have hseq : evalSliceS ((2 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x150cfdcd596c29941e6acb58acbb0a7f71c9b0df0a36be77c82a3214d380de0852458b99547ea707ce02821143e6a4a3b63e4848b00802f919b1e59008046b2801100a07c3f310c3e75720b5d580b02e19a9c736093a156860813414aa44ac205e998e97c3f7815fb54828edb51e71d23c78d914a86aa1004568fc9d248f385865be84f7a5e0064670882026d55c3593142ef18145037a2018a61938c045c6482688806839ea1abd96b221824ba3b00f541e4c8252c930443d1b29ac12b161f045c72c4447e5a021a6c76a6cb5a49230388880238722e079046de58867a7bd300df7683ba1181c40478fc82816016108055da84d81861c00298fa2380e214098 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 2 = 2 from rfl, baseS_eq_2]
  have hcc := checkChunk_spec [1873, 2245, 2357, 2741, 3852, 3861] S_INNER 0 0x150cfdcd596c29941e6acb58acbb0a7f71c9b0df0a36be77c82a3214d380de0852458b99547ea707ce02821143e6a4a3b63e4848b00802f919b1e59008046b2801100a07c3f310c3e75720b5d580b02e19a9c736093a156860813414aa44ac205e998e97c3f7815fb54828edb51e71d23c78d914a86aa1004568fc9d248f385865be84f7a5e0064670882026d55c3593142ef18145037a2018a61938c045c6482688806839ea1abd96b221824ba3b00f541e4c8252c930443d1b29ac12b161f045c72c4447e5a021a6c76a6cb5a49230388880238722e079046de58867a7bd300df7683ba1181c40478fc82816016108055da84d81861c00298fa2380e214098 chunk_2 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((2 <<< 12) ||| idx12)) (evalSliceS ((2 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([1873, 2245, 2357, 2741, 3852, 3861] : List Nat) := by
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
    · rw [hqeq, chunk_2_hit_0_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_2_hit_0_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_2_hit_0_b α hα
    · rw [hqeq, chunk_2_hit_1_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_2_hit_1_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_2_hit_1_b α hα
    · rw [hqeq, chunk_2_hit_2_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_2_hit_2_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_2_hit_2_b α hα
    · rw [hqeq, chunk_2_hit_3_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_2_hit_3_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_2_hit_3_b α hα
    · rw [hqeq, chunk_2_hit_4_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_2_hit_4_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_2_hit_4_b α hα
    · rw [hqeq, chunk_2_hit_5_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_2_hit_5_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_2_hit_5_b α hα

private theorem baseQ_eq_3 : evalListXor B_OUTER.reverse 3 PART_900 = 0xbe11a43000 := by decide
private theorem baseS_eq_3 : evalListXor S_OUTER.reverse 3 PART_SYN_900 = 0x55a17fa8ffe42eedd68003082a715a9e7d7bf2481c902ecd64349f1d088489d0078e4f7a4682832bbd4092fa1bd000c2a4ece55d136e0d782366042180f42748786ae728f119ceaf83bf9d10cdf0a5a3fcfe0f0136d8a06d24d504d84fd32d202446bbc63af56242ee380eceb28600a273c8435923b207701ef15e6846ec56b8137daff1e1628f06d658223b45f5fdc7829940485674f45c61a880d5c43604c034f9039ec27e0a618360ab9e09a238d72d414b25028c800d2e3de3b1de23d04845ddd2a126e3660c04851a81a1041e6030a3f084ed44797063a5e0acc8c55d3005b72c37810c08000785a73c16016108254da87d811a1c41318f92681e214098 := by decide
private theorem chunk_3_0 : checkChunk [570, 871, 1399, 1523, 1599, 2069, 2835, 2874, 3682, 3752] S_INNER_10 0 0x55a17fa8ffe42eedd68003082a715a9e7d7bf2481c902ecd64349f1d088489d0078e4f7a4682832bbd4092fa1bd000c2a4ece55d136e0d782366042180f42748786ae728f119ceaf83bf9d10cdf0a5a3fcfe0f0136d8a06d24d504d84fd32d202446bbc63af56242ee380eceb28600a273c8435923b207701ef15e6846ec56b8137daff1e1628f06d658223b45f5fdc7829940485674f45c61a880d5c43604c034f9039ec27e0a618360ab9e09a238d72d414b25028c800d2e3de3b1de23d04845ddd2a126e3660c04851a81a1041e6030a3f084ed44797063a5e0acc8c55d3005b72c37810c08000785a73c16016108254da87d811a1c41318f92681e214098 = true := by decide
private theorem chunk_3_1 : checkChunk [570, 871, 1399, 1523, 1599, 2069, 2835, 2874, 3682, 3752] S_INNER_10 1 0x36434d89049bf6c3f24fc7291639354202fbf7c497c788157a838f641b174a947ba0f4beda9991acad1d5d56403c6ad861e49b78a345908854132c483e9e40687827e89014900895496094f2d8156520b7f5814803c311e25b7f9439c472a168705d330e5984761e6427c51b9731c2d2b8522379cdd5b9f8f85b8fbd20ded6f058528604968fe8f07a2fc702a9ad92002fc953d717a080fbfe5a41a9cba03e1c17147eeff695c15b96eff0c5f1cfbb30d66a44e6f990874c27d701bd9cb6e844173d2858f3892f77da7814d3d5fb55b46a5bd525d16c362b25e5eb1da79399e878f4ab4b60f608606c7a85ec0e406018784b2da4c01208019adac86c0660e018 = true := by decide
private theorem chunk_3_2 : checkChunk [570, 871, 1399, 1523, 1599, 2069, 2835, 2874, 3682, 3752] S_INNER_10 2 0x27007eced1889f40292769a10402987b176d8009506a3037934826bc9236178c1ae18ab0279404914080b04dc4a2e207842e2b4dd8238afbd5ee2e184ea9cea801802f7981895668fe07810ff79d500e50a1df57d80722edb33d022408adac5c77bd95b64d78492d104dcc5664527ae0d1afda66513690280680a8243353ac1c2588c0fb1d1973b029620019b8af226cc030b816305248074dc0fcb15556f6c82c18f9d09b06d99cf4977f93ca0b92a1cc128c25d472b68c4fbaea6d764f75e075e5066f1cfd1e1824451757293541df49743336f5c14c593b920d98b47c7d1857565656c17c1020915fd7d50861a10457d2c1c1c11c14016bf7bb501e610014 = true := by decide
private theorem chunk_3_3 : checkChunk [570, 871, 1399, 1523, 1599, 2069, 2835, 2874, 3682, 3752] S_INNER_10 3 0x44e24cef2af7476e0de8ad80384af7a768ed8585db3d96ef8dff36c581a5d4c866cf3174bb8f161650dd7fe19f4e881d412655686808170ba29b0671f0c3a98801cd20c16400905234d888ede278908d1baa511eed1c9362cc9792c5830c201423a61d7e2e095d719a52078341e5b8901a35ba46bf512ea0e02a79f155612c546ea7e90e6af414468515e52054f74dab6d60ab8971863ca0d2323dcd5ac0cc140ff584a1afed12a6e11824c832661146373983e62f6eb1cd4650086134da4dec2705fc96c9975763fab819055dca0a0b138c1697c9e903027dd20629db2ab9c02a15d12a20861040faa0f5051020a0140ad4441880140041c0a2e1540620a094 = true := by decide
theorem chunk_3 : checkChunk [570, 871, 1399, 1523, 1599, 2069, 2835, 2874, 3682, 3752] S_INNER 0 0x55a17fa8ffe42eedd68003082a715a9e7d7bf2481c902ecd64349f1d088489d0078e4f7a4682832bbd4092fa1bd000c2a4ece55d136e0d782366042180f42748786ae728f119ceaf83bf9d10cdf0a5a3fcfe0f0136d8a06d24d504d84fd32d202446bbc63af56242ee380eceb28600a273c8435923b207701ef15e6846ec56b8137daff1e1628f06d658223b45f5fdc7829940485674f45c61a880d5c43604c034f9039ec27e0a618360ab9e09a238d72d414b25028c800d2e3de3b1de23d04845ddd2a126e3660c04851a81a1041e6030a3f084ed44797063a5e0acc8c55d3005b72c37810c08000785a73c16016108254da87d811a1c41318f92681e214098 = true := by
  have hx0 : (0x55a17fa8ffe42eedd68003082a715a9e7d7bf2481c902ecd64349f1d088489d0078e4f7a4682832bbd4092fa1bd000c2a4ece55d136e0d782366042180f42748786ae728f119ceaf83bf9d10cdf0a5a3fcfe0f0136d8a06d24d504d84fd32d202446bbc63af56242ee380eceb28600a273c8435923b207701ef15e6846ec56b8137daff1e1628f06d658223b45f5fdc7829940485674f45c61a880d5c43604c034f9039ec27e0a618360ab9e09a238d72d414b25028c800d2e3de3b1de23d04845ddd2a126e3660c04851a81a1041e6030a3f084ed44797063a5e0acc8c55d3005b72c37810c08000785a73c16016108254da87d811a1c41318f92681e214098 ^^^ 0x72a101662e6cb1adffa76aa92e73c2e56a1672414cfa1efaf77cb9a19ab29e5c1d6fc5ca611687bafdc022b7df72e2c520c2ce10cb4d8783f6882a39ce5de9e079eac851709098c77db81c1f3a6df5adac5fd056eedf828097e806fc477e817c53fb2e70778d2b6ffe75c298d6d47a42a267993f728497581871f64c75bffaa436f56f0afc7bfcb6ff3a2222fd5adfab42a9f85e6626bc5b2c687c649160f20818e1fa4e5978d3fd77f7d40dc3a9aa76e153c700d6fe3681618709dca86ca5a83038d4ce3a1e781420c00dd688315fbf79d7c3b2188535295837ed347cb9202852e17a614070182096da70e91e60c00c729f69bc400608405a7829380040408c) = 0x27007eced1889f40292769a10402987b176d8009506a3037934826bc9236178c1ae18ab0279404914080b04dc4a2e207842e2b4dd8238afbd5ee2e184ea9cea801802f7981895668fe07810ff79d500e50a1df57d80722edb33d022408adac5c77bd95b64d78492d104dcc5664527ae0d1afda66513690280680a8243353ac1c2588c0fb1d1973b029620019b8af226cc030b816305248074dc0fcb15556f6c82c18f9d09b06d99cf4977f93ca0b92a1cc128c25d472b68c4fbaea6d764f75e075e5066f1cfd1e1824451757293541df49743336f5c14c593b920d98b47c7d1857565656c17c1020915fd7d50861a10457d2c1c1c11c14016bf7bb501e610014 := by decide
  have hx1 : (0x55a17fa8ffe42eedd68003082a715a9e7d7bf2481c902ecd64349f1d088489d0078e4f7a4682832bbd4092fa1bd000c2a4ece55d136e0d782366042180f42748786ae728f119ceaf83bf9d10cdf0a5a3fcfe0f0136d8a06d24d504d84fd32d202446bbc63af56242ee380eceb28600a273c8435923b207701ef15e6846ec56b8137daff1e1628f06d658223b45f5fdc7829940485674f45c61a880d5c43604c034f9039ec27e0a618360ab9e09a238d72d414b25028c800d2e3de3b1de23d04845ddd2a126e3660c04851a81a1041e6030a3f084ed44797063a5e0acc8c55d3005b72c37810c08000785a73c16016108254da87d811a1c41318f92681e214098 ^^^ 0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080) = 0x36434d89049bf6c3f24fc7291639354202fbf7c497c788157a838f641b174a947ba0f4beda9991acad1d5d56403c6ad861e49b78a345908854132c483e9e40687827e89014900895496094f2d8156520b7f5814803c311e25b7f9439c472a168705d330e5984761e6427c51b9731c2d2b8522379cdd5b9f8f85b8fbd20ded6f058528604968fe8f07a2fc702a9ad92002fc953d717a080fbfe5a41a9cba03e1c17147eeff695c15b96eff0c5f1cfbb30d66a44e6f990874c27d701bd9cb6e844173d2858f3892f77da7814d3d5fb55b46a5bd525d16c362b25e5eb1da79399e878f4ab4b60f608606c7a85ec0e406018784b2da4c01208019adac86c0660e018 := by decide
  have hx2 : (0x27007eced1889f40292769a10402987b176d8009506a3037934826bc9236178c1ae18ab0279404914080b04dc4a2e207842e2b4dd8238afbd5ee2e184ea9cea801802f7981895668fe07810ff79d500e50a1df57d80722edb33d022408adac5c77bd95b64d78492d104dcc5664527ae0d1afda66513690280680a8243353ac1c2588c0fb1d1973b029620019b8af226cc030b816305248074dc0fcb15556f6c82c18f9d09b06d99cf4977f93ca0b92a1cc128c25d472b68c4fbaea6d764f75e075e5066f1cfd1e1824451757293541df49743336f5c14c593b920d98b47c7d1857565656c17c1020915fd7d50861a10457d2c1c1c11c14016bf7bb501e610014 ^^^ 0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080) = 0x44e24cef2af7476e0de8ad80384af7a768ed8585db3d96ef8dff36c581a5d4c866cf3174bb8f161650dd7fe19f4e881d412655686808170ba29b0671f0c3a98801cd20c16400905234d888ede278908d1baa511eed1c9362cc9792c5830c201423a61d7e2e095d719a52078341e5b8901a35ba46bf512ea0e02a79f155612c546ea7e90e6af414468515e52054f74dab6d60ab8971863ca0d2323dcd5ac0cc140ff584a1afed12a6e11824c832661146373983e62f6eb1cd4650086134da4dec2705fc96c9975763fab819055dca0a0b138c1697c9e903027dd20629db2ab9c02a15d12a20861040faa0f5051020a0140ad4441880140041c0a2e1540620a094 := by decide
  have h01 : checkChunk [570, 871, 1399, 1523, 1599, 2069, 2835, 2874, 3682, 3752] (0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080 :: S_INNER_10) 0 0x55a17fa8ffe42eedd68003082a715a9e7d7bf2481c902ecd64349f1d088489d0078e4f7a4682832bbd4092fa1bd000c2a4ece55d136e0d782366042180f42748786ae728f119ceaf83bf9d10cdf0a5a3fcfe0f0136d8a06d24d504d84fd32d202446bbc63af56242ee380eceb28600a273c8435923b207701ef15e6846ec56b8137daff1e1628f06d658223b45f5fdc7829940485674f45c61a880d5c43604c034f9039ec27e0a618360ab9e09a238d72d414b25028c800d2e3de3b1de23d04845ddd2a126e3660c04851a81a1041e6030a3f084ed44797063a5e0acc8c55d3005b72c37810c08000785a73c16016108254da87d811a1c41318f92681e214098 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_3_0, by rw [hx1]; exact chunk_3_1⟩
  have h23 : checkChunk [570, 871, 1399, 1523, 1599, 2069, 2835, 2874, 3682, 3752] (0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080 :: S_INNER_10) 1 0x27007eced1889f40292769a10402987b176d8009506a3037934826bc9236178c1ae18ab0279404914080b04dc4a2e207842e2b4dd8238afbd5ee2e184ea9cea801802f7981895668fe07810ff79d500e50a1df57d80722edb33d022408adac5c77bd95b64d78492d104dcc5664527ae0d1afda66513690280680a8243353ac1c2588c0fb1d1973b029620019b8af226cc030b816305248074dc0fcb15556f6c82c18f9d09b06d99cf4977f93ca0b92a1cc128c25d472b68c4fbaea6d764f75e075e5066f1cfd1e1824451757293541df49743336f5c14c593b920d98b47c7d1857565656c17c1020915fd7d50861a10457d2c1c1c11c14016bf7bb501e610014 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_3_2, by rw [hx2]; exact chunk_3_3⟩
  change checkChunk [570, 871, 1399, 1523, 1599, 2069, 2835, 2874, 3682, 3752] (0x72a101662e6cb1adffa76aa92e73c2e56a1672414cfa1efaf77cb9a19ab29e5c1d6fc5ca611687bafdc022b7df72e2c520c2ce10cb4d8783f6882a39ce5de9e079eac851709098c77db81c1f3a6df5adac5fd056eedf828097e806fc477e817c53fb2e70778d2b6ffe75c298d6d47a42a267993f728497581871f64c75bffaa436f56f0afc7bfcb6ff3a2222fd5adfab42a9f85e6626bc5b2c687c649160f20818e1fa4e5978d3fd77f7d40dc3a9aa76e153c700d6fe3681618709dca86ca5a83038d4ce3a1e781420c00dd688315fbf79d7c3b2188535295837ed347cb9202852e17a614070182096da70e91e60c00c729f69bc400608405a7829380040408c :: 0x63e23221fb7fd82e24cfc4213c486fdc7f80058c8b57a6d81eb710791393c3447c2ebbc49c1b1287105dcfac5bec6a1ac5087e25b02b9df077752869be6a6720004d0fb8e589c63acadf09e215e5c0834b0b8e49351bb18f7faa90e18ba18c48541b88c86371145c8a1fcbd525b7c270cb9a6020ee67be88e6aad1d5663280484b2f29f577ed67f6ac77e539ec586fc7ad50139f41d474a79ff2c17c0f963adc23ed7d7134ebcb3a158f5b5bf86d83e7fb2b0fc3fb1c074109eae20c4295380c52e0faf9d56a497bdefd0e5274ff4bd45af825a13c284f5b46400bb16f56c4d87d43877ce1fa00606bff22d0184101105d0685d941081440ab555a041841a080 :: S_INNER_10) 0 0x55a17fa8ffe42eedd68003082a715a9e7d7bf2481c902ecd64349f1d088489d0078e4f7a4682832bbd4092fa1bd000c2a4ece55d136e0d782366042180f42748786ae728f119ceaf83bf9d10cdf0a5a3fcfe0f0136d8a06d24d504d84fd32d202446bbc63af56242ee380eceb28600a273c8435923b207701ef15e6846ec56b8137daff1e1628f06d658223b45f5fdc7829940485674f45c61a880d5c43604c034f9039ec27e0a618360ab9e09a238d72d414b25028c800d2e3de3b1de23d04845ddd2a126e3660c04851a81a1041e6030a3f084ed44797063a5e0acc8c55d3005b72c37810c08000785a73c16016108254da87d811a1c41318f92681e214098 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_3_hit_0_q : evalListXor B_INNER 570 0xbe11a43000 = 0xfbd73435c4 := by decide
private theorem chunk_3_hit_0_a : checkWit900 0xfbd73435c4 true 222 [0, 3, 5, 9, 59, 16, 13, 23, 26, 50, 46, 65, 38] [8, 11, 13, 19, 21, 22, 24, 25, 27, 28, 31, 38, 40, 41, 50, 53, 56, 63, 66, 70, 76, 78, 82, 86, 88, 92, 93, 94, 105, 108, 111, 113, 114, 119, 120, 123, 125, 131, 135, 137, 141, 145, 146] = true := by decide
private theorem chunk_3_hit_0_b : checkWit900 (sig900Inv 0xfbd73435c4) true 230 [0, 8, 9, 59, 27, 11, 13, 26, 47, 19, 23, 25, 72] [1, 17, 19, 20, 23, 24, 31, 35, 37, 41, 48, 56, 57, 59, 63, 65, 66, 68, 72, 74, 78, 80, 84, 89, 96, 99, 101, 102, 104, 105, 106, 108, 110, 112, 115, 120, 126, 128, 131, 133, 134, 139, 141] = true := by decide
private theorem chunk_3_hit_1_q : evalListXor B_INNER 871 0xbe11a43000 = 0x85fad73e6c := by decide
private theorem chunk_3_hit_1_a : checkWit900 0x85fad73e6c false 0 [0, 3, 5, 31, 55, 73, 11] [] = true := by decide
private theorem chunk_3_hit_1_b : checkWit900 (sig900Inv 0x85fad73e6c) false 0 [0, 3, 4, 18, 6, 29, 34, 63, 12, 46, 80] [] = true := by decide
private theorem chunk_3_hit_2_q : evalListXor B_INNER 1399 0xbe11a43000 = 0x8f2e053eea := by decide
private theorem chunk_3_hit_2_a : checkWit900 0x8f2e053eea true 223 [0, 1, 2, 72, 47, 50, 22, 49, 5, 34, 17, 32, 39] [7, 8, 11, 17, 18, 19, 23, 25, 29, 40, 41, 44, 50, 52, 55, 56, 61, 62, 70, 72, 76, 78, 80, 83, 84, 86, 87, 89, 90, 92, 99, 108, 111, 112, 119, 122, 125, 131, 137, 145, 146, 147, 149] = true := by decide
private theorem chunk_3_hit_2_b : checkWit900 (sig900Inv 0x8f2e053eea) true 127 [0, 1, 10, 54, 11, 28, 62, 51, 17, 57, 41, 67] [1, 5, 14, 18, 20, 23, 25, 26, 31, 34, 37, 40, 48, 52, 54, 56, 57, 59, 61, 67, 68, 73, 78, 89, 91, 95, 96, 98, 99, 101, 103, 104, 106, 109, 110, 117, 123, 129, 133, 134, 136, 138, 141] = true := by decide
private theorem chunk_3_hit_3_q : evalListXor B_INNER 1523 0xbe11a43000 = 0x867513cfa := by decide
private theorem chunk_3_hit_3_a : checkWit900 0x867513cfa true 78 [0, 1, 4, 33, 5, 12, 17, 16, 13, 48, 60, 34, 14, 46, 66] [10, 12, 14, 15, 28, 29, 30, 31, 32, 33, 35, 40, 44, 46, 51, 56, 57, 58, 59, 60, 69, 74, 75, 76, 77, 78, 87, 88, 89, 90, 92, 93, 94, 95, 104, 105, 107, 110, 115, 128, 141, 144, 145] = true := by decide
private theorem chunk_3_hit_3_b : checkWit900 (sig900Inv 0x867513cfa) true 59 [0, 2, 6, 19, 53, 17, 30, 23, 33, 40, 18, 28, 49] [11, 16, 17, 20, 22, 23, 24, 34, 35, 46, 48, 57, 59, 60, 63, 68, 72, 78, 80, 81, 84, 85, 86, 87, 88, 89, 91, 93, 96, 98, 99, 105, 112, 113, 120, 124, 125, 138, 144, 145, 147, 149, 153] = true := by decide
private theorem chunk_3_hit_4_q : evalListXor B_INNER 1599 0xbe11a43000 = 0x285bad3fc6 := by decide
private theorem chunk_3_hit_4_a : checkWit900 0x285bad3fc6 true 35 [0, 1, 6, 45, 78, 11, 81, 14, 44, 27, 64, 79, 37, 47] [7, 9, 16, 18, 19, 25, 36, 37, 40, 41, 43, 45, 51, 53, 54, 55, 57, 60, 61, 63, 71, 72, 76, 77, 78, 80, 81, 82, 85, 86, 87, 88, 90, 91, 92, 98, 106, 107, 108, 109, 110, 118, 124] = true := by decide
private theorem chunk_3_hit_4_b : checkWit900 (sig900Inv 0x285bad3fc6) true 38 [0, 3, 6, 15, 24, 80, 7, 32, 22, 56, 36, 82, 41] [4, 10, 13, 15, 18, 20, 22, 25, 26, 27, 31, 41, 44, 45, 47, 49, 50, 51, 55, 58, 60, 62, 63, 73, 87, 88, 89, 91, 92, 94, 95, 97, 108, 116, 124, 125, 127, 129, 134, 136, 137, 138, 141] = true := by decide
private theorem chunk_3_hit_5_q : evalListXor B_INNER 2069 0xbe11a43000 = 0x73de713a81 := by decide
private theorem chunk_3_hit_5_a : checkWit900 0x73de713a81 true 201 [0, 1, 2, 10, 3, 17, 18, 70, 24, 19, 69, 41, 42, 61] [7, 8, 9, 11, 19, 21, 22, 23, 26, 27, 39, 44, 45, 46, 52, 53, 55, 57, 67, 68, 69, 70, 71, 73, 74, 75, 81, 88, 89, 90, 91, 93, 96, 115, 116, 120, 121, 122, 123, 125, 127, 132, 133] = true := by decide
private theorem chunk_3_hit_5_b : checkWit900 (sig900Inv 0x73de713a81) true 115 [0, 1, 5, 23, 8, 18, 79, 21, 37, 77, 9, 12, 29, 35, 52, 63] [2, 3, 6, 10, 13, 22, 23, 24, 26, 27, 31, 32, 38, 39, 40, 54, 59, 60, 66, 70, 71, 74, 75, 87, 91, 94, 95, 100, 102, 104, 105, 113, 116, 117, 122, 123, 126, 128, 134, 135, 140, 142, 143] = true := by decide
private theorem chunk_3_hit_6_q : evalListXor B_INNER 2835 0xbe11a43000 = 0xafccf63c8d := by decide
private theorem chunk_3_hit_6_a : checkWit900 0xafccf63c8d true 1 [0, 2, 4, 15, 44, 77, 5, 24, 18, 41, 17, 30, 42, 27] [10, 14, 15, 21, 22, 23, 32, 33, 35, 40, 44, 45, 46, 48, 49, 50, 51, 57, 60, 69, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 93, 105, 107, 110, 115, 138, 141, 144, 145] = true := by decide
private theorem chunk_3_hit_6_b : checkWit900 (sig900Inv 0xafccf63c8d) true 48 [0, 1, 2, 50, 22, 81, 9, 15, 34, 39, 40, 67, 51] [6, 11, 12, 22, 23, 24, 31, 46, 48, 57, 59, 60, 62, 63, 64, 65, 68, 72, 73, 74, 75, 78, 80, 88, 89, 90, 91, 96, 98, 104, 105, 108, 109, 113, 120, 124, 125, 136, 137, 138, 144, 145, 147] = true := by decide
private theorem chunk_3_hit_7_q : evalListXor B_INNER 2874 0xbe11a43000 = 0x28c2e935cd := by decide
private theorem chunk_3_hit_7_a : checkWit900 0x28c2e935cd false 0 [0, 1, 5, 25, 43, 66, 58] [] = true := by decide
private theorem chunk_3_hit_7_b : checkWit900 (sig900Inv 0x28c2e935cd) false 0 [0, 3, 5, 31, 14, 48, 65, 82] [] = true := by decide
private theorem chunk_3_hit_8_q : evalListXor B_INNER 3682 0xbe11a43000 = 0x8563933467 := by decide
private theorem chunk_3_hit_8_a : checkWit900 0x8563933467 true 41 [0, 3, 6, 24, 78, 7, 41, 50, 59, 26, 9, 18, 55] [9, 13, 19, 20, 21, 23, 24, 25, 26, 29, 30, 31, 39, 40, 41, 43, 46, 47, 51, 57, 66, 71, 76, 77, 78, 86, 92, 93, 95, 96, 97, 104, 108, 109, 110, 112, 114, 115, 118, 120, 121, 122, 124] = true := by decide
private theorem chunk_3_hit_8_b : checkWit900 (sig900Inv 0x8563933467) true 241 [0, 3, 7, 25, 13, 8, 59, 12, 72, 30, 18, 71, 9, 63] [6, 10, 16, 17, 19, 20, 22, 24, 31, 34, 38, 39, 47, 49, 50, 51, 52, 53, 58, 64, 66, 75, 80, 84, 85, 87, 88, 89, 92, 97, 103, 114, 116, 121, 124, 125, 127, 128, 130, 131, 134, 139, 141] = true := by decide
private theorem chunk_3_hit_9_q : evalListXor B_INNER 3752 0xbe11a43000 = 0x794de83157 := by decide
private theorem chunk_3_hit_9_a : checkWit900 0x794de83157 true 140 [0, 1, 5, 43, 66, 9, 60, 57, 12, 36, 16, 23, 46] [4, 5, 6, 8, 9, 11, 12, 24, 28, 29, 31, 47, 49, 56, 58, 61, 62, 63, 68, 69, 70, 71, 72, 80, 81, 82, 83, 86, 91, 94, 95, 97, 98, 99, 104, 112, 113, 114, 115, 121, 124, 129, 130] = true := by decide
private theorem chunk_3_hit_9_b : checkWit900 (sig900Inv 0x794de83157) true 175 [0, 6, 8, 37, 12, 29, 40, 23, 30, 47, 18, 20, 61, 33, 54, 71] [2, 3, 10, 12, 19, 21, 22, 23, 30, 31, 34, 38, 39, 43, 49, 52, 55, 58, 59, 61, 62, 63, 64, 65, 67, 70, 71, 72, 81, 90, 91, 92, 104, 105, 108, 111, 116, 134, 136, 137, 139, 142, 143] = true := by decide
private theorem chunk_3_kill (idx12 α : Nat) (useSig : Bool)
    (h12 : idx12 < 4096) (hα : α < 256)
    (hm0 : M0_q40_900 (evalSliceQ ((3 <<< 12) ||| idx12)) ≥ 39) :
    let q' := if useSig then sig900Inv (evalSliceQ ((3 <<< 12) ||| idx12)) else evalSliceQ ((3 <<< 12) ||| idx12)
    (∃ k, k < 85 ∧ PH60_from_q40_900 q' α (mu85 k) = 0) ∨ cntN40nz_q40_900 q' α ≥ 43 := by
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
  have hqeq : evalSliceQ ((3 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xbe11a43000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 3 = 3 from rfl, baseQ_eq_3]
  have hseq : evalSliceS ((3 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x55a17fa8ffe42eedd68003082a715a9e7d7bf2481c902ecd64349f1d088489d0078e4f7a4682832bbd4092fa1bd000c2a4ece55d136e0d782366042180f42748786ae728f119ceaf83bf9d10cdf0a5a3fcfe0f0136d8a06d24d504d84fd32d202446bbc63af56242ee380eceb28600a273c8435923b207701ef15e6846ec56b8137daff1e1628f06d658223b45f5fdc7829940485674f45c61a880d5c43604c034f9039ec27e0a618360ab9e09a238d72d414b25028c800d2e3de3b1de23d04845ddd2a126e3660c04851a81a1041e6030a3f084ed44797063a5e0acc8c55d3005b72c37810c08000785a73c16016108254da87d811a1c41318f92681e214098 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 3 = 3 from rfl, baseS_eq_3]
  have hcc := checkChunk_spec [570, 871, 1399, 1523, 1599, 2069, 2835, 2874, 3682, 3752] S_INNER 0 0x55a17fa8ffe42eedd68003082a715a9e7d7bf2481c902ecd64349f1d088489d0078e4f7a4682832bbd4092fa1bd000c2a4ece55d136e0d782366042180f42748786ae728f119ceaf83bf9d10cdf0a5a3fcfe0f0136d8a06d24d504d84fd32d202446bbc63af56242ee380eceb28600a273c8435923b207701ef15e6846ec56b8137daff1e1628f06d658223b45f5fdc7829940485674f45c61a880d5c43604c034f9039ec27e0a618360ab9e09a238d72d414b25028c800d2e3de3b1de23d04845ddd2a126e3660c04851a81a1041e6030a3f084ed44797063a5e0acc8c55d3005b72c37810c08000785a73c16016108254da87d811a1c41318f92681e214098 chunk_3 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((3 <<< 12) ||| idx12)) (evalSliceS ((3 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([570, 871, 1399, 1523, 1599, 2069, 2835, 2874, 3682, 3752] : List Nat) := by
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
    · rw [hqeq, chunk_3_hit_0_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_0_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_0_b α hα
    · rw [hqeq, chunk_3_hit_1_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_1_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_1_b α hα
    · rw [hqeq, chunk_3_hit_2_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_2_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_2_b α hα
    · rw [hqeq, chunk_3_hit_3_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_3_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_3_b α hα
    · rw [hqeq, chunk_3_hit_4_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_4_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_4_b α hα
    · rw [hqeq, chunk_3_hit_5_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_5_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_5_b α hα
    · rw [hqeq, chunk_3_hit_6_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_6_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_6_b α hα
    · rw [hqeq, chunk_3_hit_7_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_7_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_7_b α hα
    · rw [hqeq, chunk_3_hit_8_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_8_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_8_b α hα
    · rw [hqeq, chunk_3_hit_9_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_9_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_3_hit_9_b α hα

/-- UNCONDITIONAL KILL OF ALL `16,384` LEAVES IN `0x900` CANONICAL SLICE #6 QUARTER 0
    (Triple `(1, 2, 34)`, dim `16`, half `0`, `idx ∈ [0, 16384)`):
    For EVERY `idx ∈ [0, 16384)`, EVERY `useSig : Bool`, EVERY `α < 256`,
    if `M0_q40_900 (evalSliceQ idx) ≥ 39`, then EITHER `PH60_from_q40_900 q' α` has a zero on `μ_85`
    OR `cntN40nz_q40_900 q' α ≥ 43` (contradicting File #34's `cntN40nz ≤ 42`)! -/
theorem x21_orbit_0x900_slice6_q0_unconditional_kill (idx α : Nat) (useSig : Bool)
    (hlo : 0 ≤ idx) (hhi : idx < 16384) (hα : α < 256)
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
  have hhi_lo : 0 ≤ idx >>> 12 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 12)]; omega
  have hhi_lt : idx >>> 12 < 4 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 12)]; omega
  have hlo_lt : idx &&& 0xfff < 4096 := by
    rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, and_pow2_sub_one]; exact Nat.mod_lt _ (by decide)
  dsimp only
  rw [hdecomp] at hm0 ⊢
  generalize hhi_eq : idx >>> 12 = hi at hhi_lo hhi_lt hm0 ⊢
  have hcases : hi = 0 ∨ hi = 1 ∨ hi = 2 ∨ hi = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact chunk_0_kill (idx &&& 0xfff) α useSig hlo_lt hα hm0
  · exact chunk_1_kill (idx &&& 0xfff) α useSig hlo_lt hα hm0
  · exact chunk_2_kill (idx &&& 0xfff) α useSig hlo_lt hα hm0
  · exact chunk_3_kill (idx &&& 0xfff) α useSig hlo_lt hα hm0

end APN8X21Orbit0x900Slice6Q0Kill

#print axioms APN8X21Orbit0x900Slice6Q0Kill.x21_orbit_0x900_slice6_q0_unconditional_kill
