/-!
# 8-Bit Big APN (Boss #2): Unconditional Kill of `0x900` Canonical Slice #4
Triple `(1, 2, 5)`, dim `16`, half `0` (`4 × 4,096 = 16,384` leaves).

Standalone pure-`Init` Lean 4.15.0:
  ZERO Mathlib, ZERO imports, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
  ZERO `set_option`, ZERO custom axioms.
-/

namespace APN8X21Orbit0x900Slice4Q0Kill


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

private theorem baseQ_eq_0 : evalListXor B_OUTER.reverse 0 PART_900 = 0x5abe681000 := by decide
private theorem baseS_eq_0 : evalListXor S_OUTER.reverse 0 PART_SYN_900 = 0x280ca806181d9d93cd250f6d00e22929e1150732d5e9e9220fb8e4ab28553ea877842e0700053cc221ed7f07033b82145d5742c8c04513920b9c8a74a03fb280773d487a201fa401462ae604d59093d8aedade067e821e5fcb041507a97edf2852878e30c2700b009dfda4e4c04320590e3711888bf6d4e4b43e88c50112ce0c1240041a080e8311026f2fa22d5b7229ec3f014d36900a9a160a23be0c0313005d080e17d2915858d0fd2d44fe553804d89af19e7d111256709e840a085e8a0c1222106828e47c8a043fffb99ab61ede0e1e78b8c2e6eed30e400d30201c4c8c5f52525220120e017baa7dfe9e41c0127d0e143f00981a60d800582b8c610104 := by decide
private theorem chunk_0_0 : checkChunk [198, 662, 1066, 3274, 3501, 3672, 3781] S_INNER_10 0 0x280ca806181d9d93cd250f6d00e22929e1150732d5e9e9220fb8e4ab28553ea877842e0700053cc221ed7f07033b82145d5742c8c04513920b9c8a74a03fb280773d487a201fa401462ae604d59093d8aedade067e821e5fcb041507a97edf2852878e30c2700b009dfda4e4c04320590e3711888bf6d4e4b43e88c50112ce0c1240041a080e8311026f2fa22d5b7229ec3f014d36900a9a160a23be0c0313005d080e17d2915858d0fd2d44fe553804d89af19e7d111256709e840a085e8a0c1222106828e47c8a043fffb99ab61ede0e1e78b8c2e6eed30e400d30201c4c8c5f52525220120e017baa7dfe9e41c0127d0e143f00981a60d800582b8c610104 = true := by decide
private theorem chunk_0_1 : checkChunk [198, 662, 1066, 3274, 3501, 3672, 3781] S_INNER_10 1 0x1dd18941686af807de78705ba6f2a3473e1d3fec29ce47274462381fbdc75f681fdf94445d9b1957fc75db423bc930cefa4724ed4ac639048223f979fd69ad4871a01b52e00861f8a9ff16d9380595d3fb5e2749d69f7b32606c8f35635a51485177689507980ef998f2a6a04826f80e466a4acc1e87a4b6cee4cf4c86a13ee05bca40f7a7ee9e4637458fa044098dcaed7926fa21550aa4a28a7c0d9970f1002a028f36e2e21264a1504b744732498a4ff05549100890634482819ccc942180709028014f1115a5970d02047cb002230428c8da252852d3946fea1423f3a8e878f46f0fa11016406d2dc2029060010a5084e848210a1200988528029640c008 = true := by decide
private theorem chunk_0_2 : checkChunk [198, 662, 1066, 3274, 3501, 3672, 3781] S_INNER_10 2 0x4b8cff2b787011a79218904d3df9fbc5e1010d8ecff13747985cd1250fa6a56c6bd9bbda581a8655c708b99dde62843674f50669e28f2f9bd475b94f0d97f7c0075aacfed506960328d05b34039dd2514f0e3d00e54dd10f406eb7f7c10c76402e9525cb077a9fb80e00cf676924bbd49bd04564e85d6630caf85c9150615ce44902846f62f0154f849009b040adec0a87603d9f27d52e3eb2a67b6c0563e20c7e96f051a6f01618819862d10a71322a137ca090452510752034b5ce80488b804092024071e4b433cb8290c266d9d5324e261973b88434091e2be500413828647211f922c0841860005240280240010a7008b8e440000c20425060290460818c = true := by decide
private theorem chunk_0_3 : checkChunk [198, 662, 1066, 3274, 3501, 3672, 3781] S_INNER_10 3 0x7e51de6c080774338145ef7b9be971ab3e09355033d69942d3860d919a34c4ac038201990584a3c01a901dd8e69036ecd3e5604c680c050d5dcaca4250c1e80801c7ffd6151153fac705abe9ee08d45a1a8ac44f4d50b462eb062dc50b28f8202d65c36ec2929a410b0fcd23e1416383d38d1e207d2c1662b0221b18d7d2ac080088c082cd100818b1baa9b229ff13e986261a2830102e00062624df9010000c099c717096835c24f03504e1b31643a484160447283c92401428b0584482200c22203a291611dd1c58b06d7f80dfc9cf4410a9115f4a88098404022442d7cc0055b7c47f4186002116d5ffd40c61c0125d8244936192044002d510001e414080 = true := by decide
theorem chunk_0 : checkChunk [198, 662, 1066, 3274, 3501, 3672, 3781] S_INNER 0 0x280ca806181d9d93cd250f6d00e22929e1150732d5e9e9220fb8e4ab28553ea877842e0700053cc221ed7f07033b82145d5742c8c04513920b9c8a74a03fb280773d487a201fa401462ae604d59093d8aedade067e821e5fcb041507a97edf2852878e30c2700b009dfda4e4c04320590e3711888bf6d4e4b43e88c50112ce0c1240041a080e8311026f2fa22d5b7229ec3f014d36900a9a160a23be0c0313005d080e17d2915858d0fd2d44fe553804d89af19e7d111256709e840a085e8a0c1222106828e47c8a043fffb99ab61ede0e1e78b8c2e6eed30e400d30201c4c8c5f52525220120e017baa7dfe9e41c0127d0e143f00981a60d800582b8c610104 = true := by
  have hx0 : (0x280ca806181d9d93cd250f6d00e22929e1150732d5e9e9220fb8e4ab28553ea877842e0700053cc221ed7f07033b82145d5742c8c04513920b9c8a74a03fb280773d487a201fa401462ae604d59093d8aedade067e821e5fcb041507a97edf2852878e30c2700b009dfda4e4c04320590e3711888bf6d4e4b43e88c50112ce0c1240041a080e8311026f2fa22d5b7229ec3f014d36900a9a160a23be0c0313005d080e17d2915858d0fd2d44fe553804d89af19e7d111256709e840a085e8a0c1222106828e47c8a043fffb99ab61ede0e1e78b8c2e6eed30e400d30201c4c8c5f52525220120e017baa7dfe9e41c0127d0e143f00981a60d800582b8c610104 ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x4b8cff2b787011a79218904d3df9fbc5e1010d8ecff13747985cd1250fa6a56c6bd9bbda581a8655c708b99dde62843674f50669e28f2f9bd475b94f0d97f7c0075aacfed506960328d05b34039dd2514f0e3d00e54dd10f406eb7f7c10c76402e9525cb077a9fb80e00cf676924bbd49bd04564e85d6630caf85c9150615ce44902846f62f0154f849009b040adec0a87603d9f27d52e3eb2a67b6c0563e20c7e96f051a6f01618819862d10a71322a137ca090452510752034b5ce80488b804092024071e4b433cb8290c266d9d5324e261973b88434091e2be500413828647211f922c0841860005240280240010a7008b8e440000c20425060290460818c := by decide
  have hx1 : (0x280ca806181d9d93cd250f6d00e22929e1150732d5e9e9220fb8e4ab28553ea877842e0700053cc221ed7f07033b82145d5742c8c04513920b9c8a74a03fb280773d487a201fa401462ae604d59093d8aedade067e821e5fcb041507a97edf2852878e30c2700b009dfda4e4c04320590e3711888bf6d4e4b43e88c50112ce0c1240041a080e8311026f2fa22d5b7229ec3f014d36900a9a160a23be0c0313005d080e17d2915858d0fd2d44fe553804d89af19e7d111256709e840a085e8a0c1222106828e47c8a043fffb99ab61ede0e1e78b8c2e6eed30e400d30201c4c8c5f52525220120e017baa7dfe9e41c0127d0e143f00981a60d800582b8c610104 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x1dd18941686af807de78705ba6f2a3473e1d3fec29ce47274462381fbdc75f681fdf94445d9b1957fc75db423bc930cefa4724ed4ac639048223f979fd69ad4871a01b52e00861f8a9ff16d9380595d3fb5e2749d69f7b32606c8f35635a51485177689507980ef998f2a6a04826f80e466a4acc1e87a4b6cee4cf4c86a13ee05bca40f7a7ee9e4637458fa044098dcaed7926fa21550aa4a28a7c0d9970f1002a028f36e2e21264a1504b744732498a4ff05549100890634482819ccc942180709028014f1115a5970d02047cb002230428c8da252852d3946fea1423f3a8e878f46f0fa11016406d2dc2029060010a5084e848210a1200988528029640c008 := by decide
  have hx2 : (0x4b8cff2b787011a79218904d3df9fbc5e1010d8ecff13747985cd1250fa6a56c6bd9bbda581a8655c708b99dde62843674f50669e28f2f9bd475b94f0d97f7c0075aacfed506960328d05b34039dd2514f0e3d00e54dd10f406eb7f7c10c76402e9525cb077a9fb80e00cf676924bbd49bd04564e85d6630caf85c9150615ce44902846f62f0154f849009b040adec0a87603d9f27d52e3eb2a67b6c0563e20c7e96f051a6f01618819862d10a71322a137ca090452510752034b5ce80488b804092024071e4b433cb8290c266d9d5324e261973b88434091e2be500413828647211f922c0841860005240280240010a7008b8e440000c20425060290460818c ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x7e51de6c080774338145ef7b9be971ab3e09355033d69942d3860d919a34c4ac038201990584a3c01a901dd8e69036ecd3e5604c680c050d5dcaca4250c1e80801c7ffd6151153fac705abe9ee08d45a1a8ac44f4d50b462eb062dc50b28f8202d65c36ec2929a410b0fcd23e1416383d38d1e207d2c1662b0221b18d7d2ac080088c082cd100818b1baa9b229ff13e986261a2830102e00062624df9010000c099c717096835c24f03504e1b31643a484160447283c92401428b0584482200c22203a291611dd1c58b06d7f80dfc9cf4410a9115f4a88098404022442d7cc0055b7c47f4186002116d5ffd40c61c0125d8244936192044002d510001e414080 := by decide
  have h01 : checkChunk [198, 662, 1066, 3274, 3501, 3672, 3781] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x280ca806181d9d93cd250f6d00e22929e1150732d5e9e9220fb8e4ab28553ea877842e0700053cc221ed7f07033b82145d5742c8c04513920b9c8a74a03fb280773d487a201fa401462ae604d59093d8aedade067e821e5fcb041507a97edf2852878e30c2700b009dfda4e4c04320590e3711888bf6d4e4b43e88c50112ce0c1240041a080e8311026f2fa22d5b7229ec3f014d36900a9a160a23be0c0313005d080e17d2915858d0fd2d44fe553804d89af19e7d111256709e840a085e8a0c1222106828e47c8a043fffb99ab61ede0e1e78b8c2e6eed30e400d30201c4c8c5f52525220120e017baa7dfe9e41c0127d0e143f00981a60d800582b8c610104 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_0_0, by rw [hx1]; exact chunk_0_1⟩
  have h23 : checkChunk [198, 662, 1066, 3274, 3501, 3672, 3781] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x4b8cff2b787011a79218904d3df9fbc5e1010d8ecff13747985cd1250fa6a56c6bd9bbda581a8655c708b99dde62843674f50669e28f2f9bd475b94f0d97f7c0075aacfed506960328d05b34039dd2514f0e3d00e54dd10f406eb7f7c10c76402e9525cb077a9fb80e00cf676924bbd49bd04564e85d6630caf85c9150615ce44902846f62f0154f849009b040adec0a87603d9f27d52e3eb2a67b6c0563e20c7e96f051a6f01618819862d10a71322a137ca090452510752034b5ce80488b804092024071e4b433cb8290c266d9d5324e261973b88434091e2be500413828647211f922c0841860005240280240010a7008b8e440000c20425060290460818c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_0_2, by rw [hx2]; exact chunk_0_3⟩
  change checkChunk [198, 662, 1066, 3274, 3501, 3672, 3781] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x280ca806181d9d93cd250f6d00e22929e1150732d5e9e9220fb8e4ab28553ea877842e0700053cc221ed7f07033b82145d5742c8c04513920b9c8a74a03fb280773d487a201fa401462ae604d59093d8aedade067e821e5fcb041507a97edf2852878e30c2700b009dfda4e4c04320590e3711888bf6d4e4b43e88c50112ce0c1240041a080e8311026f2fa22d5b7229ec3f014d36900a9a160a23be0c0313005d080e17d2915858d0fd2d44fe553804d89af19e7d111256709e840a085e8a0c1222106828e47c8a043fffb99ab61ede0e1e78b8c2e6eed30e400d30201c4c8c5f52525220120e017baa7dfe9e41c0127d0e143f00981a60d800582b8c610104 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_0_hit_0_q : evalListXor B_INNER 198 0x5abe681000 = 0x6a4fdc1e30 := by decide
private theorem chunk_0_hit_0_a : checkWit900 0x6a4fdc1e30 false 0 [0, 1, 2, 10, 3, 4, 34, 17, 51, 68] [] = true := by decide
private theorem chunk_0_hit_0_b : checkWit900 (sig900Inv 0x6a4fdc1e30) false 0 [0, 1, 2, 10, 5, 18, 33, 41, 61] [] = true := by decide
private theorem chunk_0_hit_1_q : evalListXor B_INNER 662 0x5abe681000 = 0xdb1e01e94 := by decide
private theorem chunk_0_hit_1_a : checkWit900 0xdb1e01e94 false 0 [0, 1, 3, 4, 10, 57, 82, 84] [] = true := by decide
private theorem chunk_0_hit_1_b : checkWit900 (sig900Inv 0xdb1e01e94) false 0 [0, 2, 5, 41, 42, 71] [] = true := by decide
private theorem chunk_0_hit_2_q : evalListXor B_INNER 1066 0x5abe681000 = 0xb818c1542 := by decide
private theorem chunk_0_hit_2_a : checkWit900 0xb818c1542 false 0 [0, 4, 7, 67, 10, 17, 49, 42, 55, 44] [] = true := by decide
private theorem chunk_0_hit_2_b : checkWit900 (sig900Inv 0xb818c1542) false 0 [0, 2, 5, 24, 17, 27, 29, 34, 40] [] = true := by decide
private theorem chunk_0_hit_3_q : evalListXor B_INNER 3274 0x5abe681000 = 0xea8a101d33 := by decide
private theorem chunk_0_hit_3_a : checkWit900 0xea8a101d33 false 0 [0, 2, 4, 43, 5, 41, 42, 71] [] = true := by decide
private theorem chunk_0_hit_3_b : checkWit900 (sig900Inv 0xea8a101d33) false 0 [0, 1, 2, 79, 5, 6, 48, 63, 71, 30] [] = true := by decide
private theorem chunk_0_hit_4_q : evalListXor B_INNER 3501 0x5abe681000 = 0xf7638c2b5b := by decide
private theorem chunk_0_hit_4_a : checkWit900 0xf7638c2b5b true 197 [0, 5, 6, 17, 7, 8, 10, 54, 25, 83, 73, 27, 41, 36, 68] [6, 9, 11, 12, 15, 29, 31, 36, 37, 38, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 56, 58, 59, 67, 73, 74, 80, 82, 87, 93, 96, 97, 99, 104, 105, 106, 107, 110, 111, 122, 123, 133, 134] = true := by decide
private theorem chunk_0_hit_4_b : checkWit900 (sig900Inv 0xf7638c2b5b) true 130 [0, 3, 4, 18, 5, 23, 48, 56, 11, 21, 33, 75, 63, 29, 79] [3, 8, 12, 14, 16, 22, 24, 29, 38, 39, 40, 42, 43, 44, 45, 49, 58, 60, 61, 71, 74, 76, 79, 80, 91, 93, 95, 96, 102, 106, 107, 116, 117, 120, 121, 126, 127, 135, 137, 138, 140, 145, 147] = true := by decide
private theorem chunk_0_hit_5_q : evalListXor B_INNER 3672 0x5abe681000 = 0xf94bdc09a7 := by decide
private theorem chunk_0_hit_5_a : checkWit900 0xf94bdc09a7 false 0 [0, 4, 6, 50, 9, 16, 84, 33, 67] [] = true := by decide
private theorem chunk_0_hit_5_b : checkWit900 (sig900Inv 0xf94bdc09a7) false 0 [0, 2, 3, 25, 5, 8, 76, 42, 59] [] = true := by decide
private theorem chunk_0_hit_6_q : evalListXor B_INNER 3781 0x5abe681000 = 0x1cbd042a37 := by decide
private theorem chunk_0_hit_6_a : checkWit900 0x1cbd042a37 true 38 [0, 3, 4, 61, 10, 19, 21, 55, 11, 29, 22, 51, 34, 37, 43] [3, 6, 8, 10, 11, 14, 20, 26, 27, 28, 31, 39, 40, 41, 44, 48, 49, 53, 57, 67, 68, 69, 75, 83, 86, 87, 90, 91, 93, 96, 97, 98, 101, 105, 110, 112, 119, 132, 139, 149, 152, 153, 156] = true := by decide
private theorem chunk_0_hit_6_b : checkWit900 (sig900Inv 0x1cbd042a37) true 93 [0, 2, 5, 33, 8, 20, 29, 34, 64, 53, 57, 11, 41] [6, 11, 17, 20, 23, 24, 41, 46, 48, 52, 53, 55, 56, 57, 59, 60, 69, 70, 73, 76, 77, 79, 80, 82, 83, 87, 92, 94, 95, 97, 109, 110, 111, 116, 118, 119, 127, 128, 132, 133, 135, 136, 137] = true := by decide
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
  have hqeq : evalSliceQ ((0 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x5abe681000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 0 = 0 from rfl, baseQ_eq_0]
  have hseq : evalSliceS ((0 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x280ca806181d9d93cd250f6d00e22929e1150732d5e9e9220fb8e4ab28553ea877842e0700053cc221ed7f07033b82145d5742c8c04513920b9c8a74a03fb280773d487a201fa401462ae604d59093d8aedade067e821e5fcb041507a97edf2852878e30c2700b009dfda4e4c04320590e3711888bf6d4e4b43e88c50112ce0c1240041a080e8311026f2fa22d5b7229ec3f014d36900a9a160a23be0c0313005d080e17d2915858d0fd2d44fe553804d89af19e7d111256709e840a085e8a0c1222106828e47c8a043fffb99ab61ede0e1e78b8c2e6eed30e400d30201c4c8c5f52525220120e017baa7dfe9e41c0127d0e143f00981a60d800582b8c610104 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 0 = 0 from rfl, baseS_eq_0]
  have hcc := checkChunk_spec [198, 662, 1066, 3274, 3501, 3672, 3781] S_INNER 0 0x280ca806181d9d93cd250f6d00e22929e1150732d5e9e9220fb8e4ab28553ea877842e0700053cc221ed7f07033b82145d5742c8c04513920b9c8a74a03fb280773d487a201fa401462ae604d59093d8aedade067e821e5fcb041507a97edf2852878e30c2700b009dfda4e4c04320590e3711888bf6d4e4b43e88c50112ce0c1240041a080e8311026f2fa22d5b7229ec3f014d36900a9a160a23be0c0313005d080e17d2915858d0fd2d44fe553804d89af19e7d111256709e840a085e8a0c1222106828e47c8a043fffb99ab61ede0e1e78b8c2e6eed30e400d30201c4c8c5f52525220120e017baa7dfe9e41c0127d0e143f00981a60d800582b8c610104 chunk_0 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((0 <<< 12) ||| idx12)) (evalSliceS ((0 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([198, 662, 1066, 3274, 3501, 3672, 3781] : List Nat) := by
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
    · rw [hqeq, chunk_0_hit_0_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_0_hit_0_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_0_hit_0_b α hα
    · rw [hqeq, chunk_0_hit_1_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_0_hit_1_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_0_hit_1_b α hα
    · rw [hqeq, chunk_0_hit_2_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_0_hit_2_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_0_hit_2_b α hα
    · rw [hqeq, chunk_0_hit_3_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_0_hit_3_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_0_hit_3_b α hα
    · rw [hqeq, chunk_0_hit_4_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_0_hit_4_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_0_hit_4_b α hα
    · rw [hqeq, chunk_0_hit_5_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_0_hit_5_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_0_hit_5_b α hα
    · rw [hqeq, chunk_0_hit_6_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_0_hit_6_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_0_hit_6_b α hα

private theorem baseQ_eq_1 : evalListXor B_OUTER.reverse 1 PART_900 = 0x4daee45000 := by decide
private theorem baseS_eq_1 : evalListXor S_OUTER.reverse 1 PART_SYN_900 = 0x44ee19451bf4101c118a1d0db1b00ab2009910fa1801669701c3552c9682c4c06e1c9c824c0e0417828822af5107b428a09c7c689051307a80f9e02f0cb63bc06a5796be31060457dc7d4b3701d5915bbb08cc068d59032d18aeb6489604f4802e8464c3477a95798c928b8925a5795109c01d4a34d9600b602a4c61cc7bb7c04a8b218c47e0015ea6a0e0b044520de3824033da019912a0c010026253d1cc0042e0033070601435f1d05484801641ac33130581381914018060b025509025802022fb8157640529968f190427371a194418faa115084256b18a062b8377e1005544040c61001041fff500111261a1925dcdc4cec100144088d7a04410412000 := by decide
private theorem chunk_1_0 : checkChunk [414, 649, 706, 897, 919, 933, 1213, 1367, 1847, 2013, 2958, 3065, 3269, 3533] S_INNER_10 0 0x44ee19451bf4101c118a1d0db1b00ab2009910fa1801669701c3552c9682c4c06e1c9c824c0e0417828822af5107b428a09c7c689051307a80f9e02f0cb63bc06a5796be31060457dc7d4b3701d5915bbb08cc068d59032d18aeb6489604f4802e8464c3477a95798c928b8925a5795109c01d4a34d9600b602a4c61cc7bb7c04a8b218c47e0015ea6a0e0b044520de3824033da019912a0c010026253d1cc0042e0033070601435f1d05484801641ac33130581381914018060b025509025802022fb8157640529968f190427371a194418faa115084256b18a062b8377e1005544040c61001041fff500111261a1925dcdc4cec100144088d7a04410412000 = true := by decide
private theorem chunk_1_1 : checkChunk [414, 649, 706, 897, 919, 933, 1213, 1367, 1847, 2013, 2958, 3065, 3269, 3533] S_INNER_10 1 0x713338026b83758802d7623b17a080dcdf912824e426c8924a1989980310a500064726c1119021825f1086ea69f506f2078c1a4d1ad21aec0946932251e024086ccac596f111c1ae33a8bbeaec409750ee8c354925446640b3c62c7a5c207ae02d74826682929080899d89cdadc0a106419d460ea1a810591af00be84bc8472c03016561e8001c09938a40b22d00f2008306146d165c129e74905dd1c6a22e0035ea821140135e09807d32b439713022a479a15655009634b47cb5b3945a8e0c4290c3e830916c0605bde4b9c13106e44e2e4ac3f2c6fe562ba5e10f8098056472e23951e0020800e972bfed1c40608a704738b9e0921c20c852d06d0a60e10c = true := by decide
private theorem chunk_1_2 : checkChunk [414, 649, 706, 897, 919, 933, 1213, 1367, 1847, 2013, 2958, 3065, 3269, 3533] S_INNER_10 2 0x276e4e687b999c284eb7822d8cabd85e008d1a460219b8f2962760a2b1715f047241095f1411be80646de4358c5eb20a893e38c9b29b0c735f10d314a11e7e801a30723ac41f3655b287f607d7d8d0d25adc2f001696cc7d93c414b8fe765de85296cf38827001c11f6fe00a8cc2e2dc9c2749a65772d2df1eec98359d08252811c9a1f92d1e9700205fc6a229a493c0e91f0f0810dc360464bc5ab05ab13d0c617efd7604015a75a0b51b1174324b82f8f5548f002d1622d0ca81e1d886240c7292e9a90e64cd905932767fdb58d1f504209b6a6f6a988ca1e1ee1be25385e87807af7c81960620840d3dc78e60608a50cb681581980200128798469840a088 = true := by decide
private theorem chunk_1_3 : checkChunk [414, 649, 706, 897, 919, 933, 1213, 1367, 1847, 2013, 2958, 3065, 3269, 3533] S_INNER_10 3 0x12b36f2f0beef9bc5deafd1b2abb5230df852298fe3e16f7ddfdbc1624e33ec41a1ab31c498f9b15b9f54070b4ac00d02e2e5eec381826e5d6afa019fc4861481cad21120408f3ac5d5206da3a4dd6d90f58d64fbe8ba91038ac8e8a3452d3885166299d479804381a60e24e04a73a8bd47a12e2c203a28d6436dfbc1abbd5c45843e51482fe8a57157566a040f66c23e85928bf0719363ad03c0503cfc2df0c16747c5734721049d1187d21cd553a0c6f9ff0586d349417e4d684771c4c8f801020d1c06991a4bfca008bc23d5ecd080e162b0888a4248c3bce093fe1bc618c5fa1922100941e61928a823b8041a1927d419462a00a0a605202e86f82616184 = true := by decide
theorem chunk_1 : checkChunk [414, 649, 706, 897, 919, 933, 1213, 1367, 1847, 2013, 2958, 3065, 3269, 3533] S_INNER 0 0x44ee19451bf4101c118a1d0db1b00ab2009910fa1801669701c3552c9682c4c06e1c9c824c0e0417828822af5107b428a09c7c689051307a80f9e02f0cb63bc06a5796be31060457dc7d4b3701d5915bbb08cc068d59032d18aeb6489604f4802e8464c3477a95798c928b8925a5795109c01d4a34d9600b602a4c61cc7bb7c04a8b218c47e0015ea6a0e0b044520de3824033da019912a0c010026253d1cc0042e0033070601435f1d05484801641ac33130581381914018060b025509025802022fb8157640529968f190427371a194418faa115084256b18a062b8377e1005544040c61001041fff500111261a1925dcdc4cec100144088d7a04410412000 = true := by
  have hx0 : (0x44ee19451bf4101c118a1d0db1b00ab2009910fa1801669701c3552c9682c4c06e1c9c824c0e0417828822af5107b428a09c7c689051307a80f9e02f0cb63bc06a5796be31060457dc7d4b3701d5915bbb08cc068d59032d18aeb6489604f4802e8464c3477a95798c928b8925a5795109c01d4a34d9600b602a4c61cc7bb7c04a8b218c47e0015ea6a0e0b044520de3824033da019912a0c010026253d1cc0042e0033070601435f1d05484801641ac33130581381914018060b025509025802022fb8157640529968f190427371a194418faa115084256b18a062b8377e1005544040c61001041fff500111261a1925dcdc4cec100144088d7a04410412000 ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x276e4e687b999c284eb7822d8cabd85e008d1a460219b8f2962760a2b1715f047241095f1411be80646de4358c5eb20a893e38c9b29b0c735f10d314a11e7e801a30723ac41f3655b287f607d7d8d0d25adc2f001696cc7d93c414b8fe765de85296cf38827001c11f6fe00a8cc2e2dc9c2749a65772d2df1eec98359d08252811c9a1f92d1e9700205fc6a229a493c0e91f0f0810dc360464bc5ab05ab13d0c617efd7604015a75a0b51b1174324b82f8f5548f002d1622d0ca81e1d886240c7292e9a90e64cd905932767fdb58d1f504209b6a6f6a988ca1e1ee1be25385e87807af7c81960620840d3dc78e60608a50cb681581980200128798469840a088 := by decide
  have hx1 : (0x44ee19451bf4101c118a1d0db1b00ab2009910fa1801669701c3552c9682c4c06e1c9c824c0e0417828822af5107b428a09c7c689051307a80f9e02f0cb63bc06a5796be31060457dc7d4b3701d5915bbb08cc068d59032d18aeb6489604f4802e8464c3477a95798c928b8925a5795109c01d4a34d9600b602a4c61cc7bb7c04a8b218c47e0015ea6a0e0b044520de3824033da019912a0c010026253d1cc0042e0033070601435f1d05484801641ac33130581381914018060b025509025802022fb8157640529968f190427371a194418faa115084256b18a062b8377e1005544040c61001041fff500111261a1925dcdc4cec100144088d7a04410412000 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x713338026b83758802d7623b17a080dcdf912824e426c8924a1989980310a500064726c1119021825f1086ea69f506f2078c1a4d1ad21aec0946932251e024086ccac596f111c1ae33a8bbeaec409750ee8c354925446640b3c62c7a5c207ae02d74826682929080899d89cdadc0a106419d460ea1a810591af00be84bc8472c03016561e8001c09938a40b22d00f2008306146d165c129e74905dd1c6a22e0035ea821140135e09807d32b439713022a479a15655009634b47cb5b3945a8e0c4290c3e830916c0605bde4b9c13106e44e2e4ac3f2c6fe562ba5e10f8098056472e23951e0020800e972bfed1c40608a704738b9e0921c20c852d06d0a60e10c := by decide
  have hx2 : (0x276e4e687b999c284eb7822d8cabd85e008d1a460219b8f2962760a2b1715f047241095f1411be80646de4358c5eb20a893e38c9b29b0c735f10d314a11e7e801a30723ac41f3655b287f607d7d8d0d25adc2f001696cc7d93c414b8fe765de85296cf38827001c11f6fe00a8cc2e2dc9c2749a65772d2df1eec98359d08252811c9a1f92d1e9700205fc6a229a493c0e91f0f0810dc360464bc5ab05ab13d0c617efd7604015a75a0b51b1174324b82f8f5548f002d1622d0ca81e1d886240c7292e9a90e64cd905932767fdb58d1f504209b6a6f6a988ca1e1ee1be25385e87807af7c81960620840d3dc78e60608a50cb681581980200128798469840a088 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x12b36f2f0beef9bc5deafd1b2abb5230df852298fe3e16f7ddfdbc1624e33ec41a1ab31c498f9b15b9f54070b4ac00d02e2e5eec381826e5d6afa019fc4861481cad21120408f3ac5d5206da3a4dd6d90f58d64fbe8ba91038ac8e8a3452d3885166299d479804381a60e24e04a73a8bd47a12e2c203a28d6436dfbc1abbd5c45843e51482fe8a57157566a040f66c23e85928bf0719363ad03c0503cfc2df0c16747c5734721049d1187d21cd553a0c6f9ff0586d349417e4d684771c4c8f801020d1c06991a4bfca008bc23d5ecd080e162b0888a4248c3bce093fe1bc618c5fa1922100941e61928a823b8041a1927d419462a00a0a605202e86f82616184 := by decide
  have h01 : checkChunk [414, 649, 706, 897, 919, 933, 1213, 1367, 1847, 2013, 2958, 3065, 3269, 3533] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x44ee19451bf4101c118a1d0db1b00ab2009910fa1801669701c3552c9682c4c06e1c9c824c0e0417828822af5107b428a09c7c689051307a80f9e02f0cb63bc06a5796be31060457dc7d4b3701d5915bbb08cc068d59032d18aeb6489604f4802e8464c3477a95798c928b8925a5795109c01d4a34d9600b602a4c61cc7bb7c04a8b218c47e0015ea6a0e0b044520de3824033da019912a0c010026253d1cc0042e0033070601435f1d05484801641ac33130581381914018060b025509025802022fb8157640529968f190427371a194418faa115084256b18a062b8377e1005544040c61001041fff500111261a1925dcdc4cec100144088d7a04410412000 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_1_0, by rw [hx1]; exact chunk_1_1⟩
  have h23 : checkChunk [414, 649, 706, 897, 919, 933, 1213, 1367, 1847, 2013, 2958, 3065, 3269, 3533] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x276e4e687b999c284eb7822d8cabd85e008d1a460219b8f2962760a2b1715f047241095f1411be80646de4358c5eb20a893e38c9b29b0c735f10d314a11e7e801a30723ac41f3655b287f607d7d8d0d25adc2f001696cc7d93c414b8fe765de85296cf38827001c11f6fe00a8cc2e2dc9c2749a65772d2df1eec98359d08252811c9a1f92d1e9700205fc6a229a493c0e91f0f0810dc360464bc5ab05ab13d0c617efd7604015a75a0b51b1174324b82f8f5548f002d1622d0ca81e1d886240c7292e9a90e64cd905932767fdb58d1f504209b6a6f6a988ca1e1ee1be25385e87807af7c81960620840d3dc78e60608a50cb681581980200128798469840a088 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_1_2, by rw [hx2]; exact chunk_1_3⟩
  change checkChunk [414, 649, 706, 897, 919, 933, 1213, 1367, 1847, 2013, 2958, 3065, 3269, 3533] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x44ee19451bf4101c118a1d0db1b00ab2009910fa1801669701c3552c9682c4c06e1c9c824c0e0417828822af5107b428a09c7c689051307a80f9e02f0cb63bc06a5796be31060457dc7d4b3701d5915bbb08cc068d59032d18aeb6489604f4802e8464c3477a95798c928b8925a5795109c01d4a34d9600b602a4c61cc7bb7c04a8b218c47e0015ea6a0e0b044520de3824033da019912a0c010026253d1cc0042e0033070601435f1d05484801641ac33130581381914018060b025509025802022fb8157640529968f190427371a194418faa115084256b18a062b8377e1005544040c61001041fff500111261a1925dcdc4cec100144088d7a04410412000 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_1_hit_0_q : evalListXor B_INNER 414 0x4daee45000 = 0xc0d5145798 := by decide
private theorem chunk_1_hit_0_a : checkWit900 0xc0d5145798 true 98 [0, 2, 3, 45, 4, 10, 23, 37, 39, 70, 43, 9, 18, 7, 19] [6, 16, 33, 34, 41, 42, 44, 46, 48, 50, 52, 55, 56, 58, 63, 66, 67, 68, 69, 70, 71, 88, 89, 90, 93, 97, 99, 100, 105, 107, 108, 118, 123, 124, 126, 128, 129, 130, 131, 132, 133, 136, 137] = true := by decide
private theorem chunk_1_hit_0_b : checkWit900 (sig900Inv 0xc0d5145798) true 222 [0, 1, 2, 10, 5, 18, 70, 21, 9, 13, 35, 46, 19, 22, 27, 47] [1, 4, 7, 10, 11, 20, 25, 26, 32, 40, 42, 44, 47, 48, 51, 55, 59, 61, 63, 71, 72, 75, 77, 80, 90, 91, 95, 96, 99, 102, 108, 110, 112, 117, 118, 125, 126, 130, 132, 135, 140, 141, 143] = true := by decide
private theorem chunk_1_hit_1_q : evalListXor B_INNER 649 0x4daee45000 = 0x605a787114 := by decide
private theorem chunk_1_hit_1_a : checkWit900 0x605a787114 true 190 [0, 4, 5, 6, 7, 36, 66, 28, 56, 69, 41, 22, 71] [8, 10, 12, 22, 27, 33, 35, 36, 38, 42, 45, 51, 52, 57, 62, 65, 67, 76, 78, 80, 82, 91, 94, 100, 102, 103, 105, 106, 107, 112, 121, 122, 123, 124, 126, 128, 129, 131, 133, 138, 143, 144, 146] = true := by decide
private theorem chunk_1_hit_1_b : checkWit900 (sig900Inv 0x605a787114) true 148 [0, 2, 3, 29, 5, 22, 21, 74, 72, 70, 57, 12, 14, 38, 46, 55] [1, 2, 6, 12, 18, 21, 25, 26, 29, 33, 34, 40, 43, 44, 47, 48, 55, 60, 63, 65, 66, 72, 75, 83, 87, 92, 95, 97, 101, 102, 107, 109, 110, 112, 113, 117, 122, 125, 126, 132, 135, 137, 140] = true := by decide
private theorem chunk_1_hit_2_q : evalListXor B_INNER 706 0x4daee45000 = 0x606db84c34 := by decide
private theorem chunk_1_hit_2_a : checkWit900 0x606db84c34 false 0 [0, 5, 7, 61, 9, 10, 30, 35, 66, 38, 46, 23] [] = true := by decide
private theorem chunk_1_hit_2_b : checkWit900 (sig900Inv 0x606db84c34) false 0 [0, 5, 7, 33, 10, 15, 48, 56, 76] [] = true := by decide
private theorem chunk_1_hit_3_q : evalListXor B_INNER 897 0x4daee45000 = 0xe3d2ac701c := by decide
private theorem chunk_1_hit_3_a : checkWit900 0xe3d2ac701c true 166 [0, 1, 2, 50, 10, 3, 23, 59, 38, 66, 16, 33, 36] [9, 10, 12, 23, 26, 32, 35, 36, 39, 43, 53, 56, 63, 64, 67, 77, 78, 80, 83, 91, 95, 104, 113, 114, 115, 121, 125, 128, 129, 130, 132, 138, 142, 145, 146, 154, 156, 158, 159, 167, 168, 171, 172] = true := by decide
private theorem chunk_1_hit_3_b : checkWit900 (sig900Inv 0xe3d2ac701c) true 214 [0, 1, 4, 8, 18, 33, 69, 5, 7, 11, 19, 25, 29] [1, 3, 6, 12, 18, 21, 25, 27, 28, 35, 39, 41, 46, 49, 51, 52, 54, 57, 61, 64, 66, 72, 74, 82, 87, 92, 94, 98, 99, 102, 104, 106, 108, 114, 118, 119, 127, 133, 135, 136, 140, 146, 150] = true := by decide
private theorem chunk_1_hit_4_q : evalListXor B_INNER 919 0x4daee45000 = 0xb7caa4769c := by decide
private theorem chunk_1_hit_4_a : checkWit900 0xb7caa4769c true 205 [0, 1, 9, 59, 48, 10, 16, 23, 77, 13, 26, 24, 27, 41, 75] [3, 14, 16, 24, 25, 27, 29, 31, 33, 51, 52, 54, 55, 56, 63, 65, 68, 69, 71, 77, 79, 83, 87, 91, 95, 98, 99, 102, 105, 109, 111, 113, 115, 119, 124, 130, 134, 136, 138, 139, 142, 144, 148] = true := by decide
private theorem chunk_1_hit_4_b : checkWit900 (sig900Inv 0xb7caa4769c) true 107 [0, 5, 8, 29, 12, 27, 54, 72, 81, 28, 14, 25, 40, 47, 49] [1, 3, 4, 6, 10, 19, 30, 33, 35, 40, 45, 47, 48, 50, 53, 55, 56, 58, 61, 64, 66, 71, 75, 79, 80, 82, 86, 88, 90, 96, 100, 101, 105, 107, 115, 116, 118, 121, 124, 132, 134, 138, 142] = true := by decide
private theorem chunk_1_hit_5_q : evalListXor B_INNER 933 0x4daee45000 = 0x7d84247a5c := by decide
private theorem chunk_1_hit_5_a : checkWit900 0x7d84247a5c true 176 [0, 4, 5, 51, 10, 21, 29, 32, 41, 16, 57, 68, 11, 22, 73] [6, 17, 18, 21, 23, 29, 31, 33, 42, 43, 44, 46, 47, 48, 49, 50, 51, 53, 63, 73, 76, 78, 84, 87, 96, 97, 99, 112, 113, 116, 117, 118, 119, 122, 123, 129, 131, 134, 140, 146, 152, 155, 160] = true := by decide
private theorem chunk_1_hit_5_b : checkWit900 (sig900Inv 0x7d84247a5c) true 240 [0, 2, 5, 33, 8, 19, 34, 14, 11, 59, 35, 29, 36, 45, 63] [3, 5, 7, 10, 12, 14, 16, 27, 29, 30, 35, 38, 39, 40, 41, 46, 47, 58, 59, 73, 76, 80, 84, 86, 89, 93, 95, 102, 107, 108, 109, 114, 116, 117, 121, 122, 123, 124, 125, 130, 135, 137, 143] = true := by decide
private theorem chunk_1_hit_6_q : evalListXor B_INNER 1213 0x4daee45000 = 0x3f72dc73d2 := by decide
private theorem chunk_1_hit_6_a : checkWit900 0x3f72dc73d2 true 34 [0, 1, 2, 10, 5, 8, 75, 38, 63, 24, 29, 33, 82, 41, 45, 47] [14, 15, 18, 19, 21, 22, 23, 24, 33, 34, 39, 41, 42, 51, 55, 64, 65, 68, 69, 70, 71, 74, 75, 84, 85, 94, 95, 96, 98, 100, 111, 112, 120, 123, 125, 129, 130, 131, 135, 136, 137, 138, 139] = true := by decide
private theorem chunk_1_hit_6_b : checkWit900 (sig900Inv 0x3f72dc73d2) true 90 [0, 1, 4, 33, 5, 12, 17, 43, 19, 38, 41, 42, 74, 14, 24] [2, 3, 6, 7, 11, 14, 15, 18, 19, 26, 27, 33, 38, 43, 47, 53, 54, 56, 63, 68, 69, 76, 77, 81, 82, 83, 84, 85, 88, 89, 92, 93, 97, 104, 113, 117, 123, 124, 126, 129, 132, 133, 142] = true := by decide
private theorem chunk_1_hit_7_q : evalListXor B_INNER 1367 0x4daee45000 = 0x125d3476aa := by decide
private theorem chunk_1_hit_7_a : checkWit900 0x125d3476aa true 200 [0, 10, 11, 63, 17, 53, 43, 22, 51, 47, 67, 25, 68, 42, 65] [3, 4, 12, 14, 16, 21, 24, 30, 33, 44, 48, 49, 51, 54, 55, 56, 68, 69, 71, 78, 79, 87, 88, 89, 95, 99, 101, 108, 109, 113, 114, 115, 119, 122, 124, 134, 135, 136, 142, 143, 144, 148, 149] = true := by decide
private theorem chunk_1_hit_7_b : checkWit900 (sig900Inv 0x125d3476aa) true 15 [0, 5, 9, 16, 14, 66, 38, 29, 34, 55, 21, 48, 11, 19, 68] [2, 3, 4, 10, 13, 19, 31, 35, 47, 50, 51, 55, 61, 67, 68, 70, 74, 75, 79, 82, 83, 86, 88, 90, 93, 98, 99, 100, 101, 107, 109, 115, 117, 118, 119, 121, 127, 128, 132, 133, 138, 140, 142] = true := by decide
private theorem chunk_1_hit_8_q : evalListXor B_INNER 1847 0x4daee45000 = 0x7a0b6876ce := by decide
private theorem chunk_1_hit_8_a : checkWit900 0x7a0b6876ce true 51 [0, 8, 10, 34, 11, 25, 29, 57, 41, 51, 70, 22, 24, 33, 58, 61] [3, 4, 11, 14, 16, 18, 24, 30, 33, 43, 48, 49, 52, 54, 55, 56, 64, 65, 71, 79, 86, 87, 90, 91, 95, 99, 101, 105, 108, 109, 111, 114, 115, 122, 124, 134, 136, 138, 139, 144, 150, 151, 158] = true := by decide
private theorem chunk_1_hit_8_b : checkWit900 (sig900Inv 0x7a0b6876ce) true 146 [0, 4, 5, 17, 12, 25, 14, 31, 48, 64, 41, 61, 33] [2, 3, 4, 6, 12, 19, 20, 25, 30, 32, 33, 40, 47, 48, 50, 51, 55, 58, 61, 67, 68, 70, 73, 75, 78, 82, 83, 86, 88, 89, 92, 96, 100, 101, 109, 117, 118, 119, 127, 132, 133, 138, 142] = true := by decide
private theorem chunk_1_hit_9_q : evalListXor B_INNER 2013 0x4daee45000 = 0xd75fb07bbe := by decide
private theorem chunk_1_hit_9_a : checkWit900 0xd75fb07bbe true 150 [0, 3, 6, 47, 7, 46, 18, 22, 55, 11, 28, 49, 41] [3, 6, 10, 16, 20, 21, 22, 26, 27, 28, 31, 32, 34, 35, 43, 46, 47, 50, 54, 55, 60, 61, 62, 68, 72, 73, 77, 85, 90, 96, 97, 98, 101, 105, 110, 112, 119, 130, 134, 135, 138, 139, 140] = true := by decide
private theorem chunk_1_hit_9_b : checkWit900 (sig900Inv 0xd75fb07bbe) true 34 [0, 3, 5, 9, 8, 18, 20, 67, 35, 12, 23, 29, 37, 39, 66] [4, 7, 13, 14, 15, 17, 20, 24, 28, 29, 30, 34, 46, 52, 53, 55, 60, 62, 63, 69, 73, 80, 82, 83, 85, 86, 90, 104, 105, 106, 109, 115, 116, 118, 119, 120, 127, 128, 131, 132, 133, 135, 140] = true := by decide
private theorem chunk_1_hit_10_q : evalListXor B_INNER 2958 0x4daee45000 = 0xc653544f1d := by decide
private theorem chunk_1_hit_10_a : checkWit900 0xc653544f1d false 0 [0, 3, 7, 27, 10, 44, 61, 78] [] = true := by decide
private theorem chunk_1_hit_10_b : checkWit900 (sig900Inv 0xc653544f1d) false 0 [0, 5, 9, 59, 63, 73] [] = true := by decide
private theorem chunk_1_hit_11_q : evalListXor B_INNER 3065 0x4daee45000 = 0x8ef15461fd := by decide
private theorem chunk_1_hit_11_a : checkWit900 0x8ef15461fd true 202 [0, 1, 2, 10, 5, 71, 43, 6, 48, 36, 31, 47, 74] [12, 16, 17, 19, 22, 23, 24, 35, 36, 46, 48, 57, 58, 59, 63, 67, 70, 71, 72, 73, 78, 79, 81, 82, 83, 87, 90, 92, 100, 101, 103, 110, 111, 118, 122, 123, 127, 128, 134, 141, 142, 143, 146] = true := by decide
private theorem chunk_1_hit_11_b : checkWit900 (sig900Inv 0x8ef15461fd) true 16 [0, 1, 3, 18, 46, 41, 69, 33, 5, 23, 42, 64, 78] [2, 3, 4, 5, 13, 18, 19, 20, 24, 25, 30, 34, 35, 37, 42, 43, 44, 45, 60, 64, 65, 72, 76, 77, 81, 87, 91, 93, 96, 100, 102, 104, 105, 109, 115, 119, 125, 128, 132, 133, 138, 140, 142] = true := by decide
private theorem chunk_1_hit_12_q : evalListXor B_INNER 3269 0x4daee45000 = 0x5251246233 := by decide
private theorem chunk_1_hit_12_a : checkWit900 0x5251246233 true 78 [0, 1, 2, 10, 5, 37, 82, 84, 65, 14, 27, 69, 18, 52] [9, 19, 21, 23, 29, 33, 38, 43, 44, 50, 53, 57, 58, 61, 62, 66, 70, 72, 73, 74, 76, 82, 84, 86, 87, 89, 90, 97, 98, 110, 114, 115, 119, 131, 135, 136, 139, 147, 151, 153, 157, 161, 168] = true := by decide
private theorem chunk_1_hit_12_b : checkWit900 (sig900Inv 0x5251246233) true 156 [0, 1, 5, 32, 7, 39, 73, 42, 74, 53, 41, 9, 61] [1, 3, 7, 14, 16, 18, 20, 24, 26, 30, 37, 39, 41, 47, 48, 50, 52, 54, 57, 60, 66, 69, 73, 75, 76, 78, 97, 98, 99, 100, 101, 104, 106, 109, 115, 116, 126, 128, 133, 135, 138, 141, 154] = true := by decide
private theorem chunk_1_hit_13_q : evalListXor B_INNER 3533 0x4daee45000 = 0xd1d9f0633b := by decide
private theorem chunk_1_hit_13_a : checkWit900 0xd1d9f0633b true 86 [0, 3, 4, 18, 30, 61, 70, 5, 7, 10, 27, 54, 31] [8, 19, 21, 22, 28, 32, 39, 42, 52, 56, 58, 61, 63, 66, 71, 72, 73, 75, 77, 83, 85, 86, 87, 88, 90, 97, 99, 100, 101, 102, 106, 107, 111, 118, 123, 126, 127, 130, 135, 137, 139, 147, 150] = true := by decide
private theorem chunk_1_hit_13_b : checkWit900 (sig900Inv 0xd1d9f0633b) true 222 [0, 2, 5, 33, 6, 22, 72, 74, 40, 61, 27, 41, 71] [1, 2, 7, 15, 17, 18, 20, 24, 27, 30, 32, 35, 37, 40, 43, 45, 46, 61, 62, 66, 69, 73, 74, 77, 78, 96, 107, 108, 111, 112, 113, 114, 117, 118, 122, 124, 127, 128, 132, 135, 138, 141, 155] = true := by decide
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
  have hqeq : evalSliceQ ((1 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x4daee45000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 1 = 1 from rfl, baseQ_eq_1]
  have hseq : evalSliceS ((1 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x44ee19451bf4101c118a1d0db1b00ab2009910fa1801669701c3552c9682c4c06e1c9c824c0e0417828822af5107b428a09c7c689051307a80f9e02f0cb63bc06a5796be31060457dc7d4b3701d5915bbb08cc068d59032d18aeb6489604f4802e8464c3477a95798c928b8925a5795109c01d4a34d9600b602a4c61cc7bb7c04a8b218c47e0015ea6a0e0b044520de3824033da019912a0c010026253d1cc0042e0033070601435f1d05484801641ac33130581381914018060b025509025802022fb8157640529968f190427371a194418faa115084256b18a062b8377e1005544040c61001041fff500111261a1925dcdc4cec100144088d7a04410412000 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 1 = 1 from rfl, baseS_eq_1]
  have hcc := checkChunk_spec [414, 649, 706, 897, 919, 933, 1213, 1367, 1847, 2013, 2958, 3065, 3269, 3533] S_INNER 0 0x44ee19451bf4101c118a1d0db1b00ab2009910fa1801669701c3552c9682c4c06e1c9c824c0e0417828822af5107b428a09c7c689051307a80f9e02f0cb63bc06a5796be31060457dc7d4b3701d5915bbb08cc068d59032d18aeb6489604f4802e8464c3477a95798c928b8925a5795109c01d4a34d9600b602a4c61cc7bb7c04a8b218c47e0015ea6a0e0b044520de3824033da019912a0c010026253d1cc0042e0033070601435f1d05484801641ac33130581381914018060b025509025802022fb8157640529968f190427371a194418faa115084256b18a062b8377e1005544040c61001041fff500111261a1925dcdc4cec100144088d7a04410412000 chunk_1 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((1 <<< 12) ||| idx12)) (evalSliceS ((1 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([414, 649, 706, 897, 919, 933, 1213, 1367, 1847, 2013, 2958, 3065, 3269, 3533] : List Nat) := by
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
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · rw [hqeq, chunk_1_hit_7_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_7_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_7_b α hα
    · rw [hqeq, chunk_1_hit_8_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_8_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_8_b α hα
    · rw [hqeq, chunk_1_hit_9_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_9_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_9_b α hα
    · rw [hqeq, chunk_1_hit_10_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_10_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_10_b α hα
    · rw [hqeq, chunk_1_hit_11_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_11_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_11_b α hα
    · rw [hqeq, chunk_1_hit_12_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_12_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_12_b α hα
    · rw [hqeq, chunk_1_hit_13_q]
      cases useSig
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_13_a α hα
      · simp only [↓reduceIte]; exact checkWit900_sound _ _ _ _ _ chunk_1_hit_13_b α hα

private theorem baseQ_eq_2 : evalListXor B_OUTER.reverse 2 PART_900 = 0x82c39c9000 := by decide
private theorem baseS_eq_2 : evalListXor S_OUTER.reverse 2 PART_SYN_900 = 0x71dc2cae9e88937a34dc472235923b11dc82fbe68d6c70a17c40bf29a609f0c116a15fb5cfc845484c029dfec37ea4ffa72a1b540ff9ceeaadb1f408f55bc886310476982e62ffbcb65207f3e7db5a7eb2abf015532fa3591e888b4db7aa1c852d38106d2142fdf6e87007b43a2e20fb9e51db947b7a3dd96feb52d0d1afb04099b6fff177001363a3a8d32e988b7c8457f51e834687c6ce4ba60b243b13f002967772950e0103d157d12fef74122f1bbb35e87459f7eb3f46209afda962c0052faeaef0e12300a1182723df8cf43f66a38f3796eeba9216df5e91dca47c5e82d83ef7ca10c0801c4074d7d1c01411c2d07acca219a08205327d5ed1801a088 := by decide
private theorem chunk_2_0 : checkChunk [144, 1398, 2610] S_INNER_10 0 0x71dc2cae9e88937a34dc472235923b11dc82fbe68d6c70a17c40bf29a609f0c116a15fb5cfc845484c029dfec37ea4ffa72a1b540ff9ceeaadb1f408f55bc886310476982e62ffbcb65207f3e7db5a7eb2abf015532fa3591e888b4db7aa1c852d38106d2142fdf6e87007b43a2e20fb9e51db947b7a3dd96feb52d0d1afb04099b6fff177001363a3a8d32e988b7c8457f51e834687c6ce4ba60b243b13f002967772950e0103d157d12fef74122f1bbb35e87459f7eb3f46209afda962c0052faeaef0e12300a1182723df8cf43f66a38f3796eeba9216df5e91dca47c5e82d83ef7ca10c0801c4074d7d1c01411c2d07acca219a08205327d5ed1801a088 = true := by decide
private theorem chunk_2_1 : checkChunk [144, 1398, 2610] S_INNER_10 1 0x32c0e38d999feca3b010bb448549a9dfc2c0176094f1690f5c1ed7460ff2fecc7931afb80162a1c159588d9ad4c558955d62c790ca7cb67823646c4dd203a340658d144142f1ea0224b0d0a2d3e8b3acbeae464efd2f9f583a801286115e2fa8512367a317fc2a266b88023fcbc73a58f1b846fdd2c6d38fec24f2a48aa90be840112b12b8901c610f102d3080da482b4439765f23ad7c52503a3f01d6c2dd005e6df60860935a0164d074ce4e26537f2cd9fa502886fc86c07e0c391e5c878c3048d28669e7592582b08f801ec95f0b600e431b89251521f7da0e39c9a8218c0a25d221200e1040d280f28112208004008d50bd0008004013a2a5c402206184 = true := by decide
private theorem chunk_2_2 : checkChunk [144, 1398, 2610] S_INNER_10 2 0x649d95e789850503fc705b521e42f15d1ddc250272ce196f80203e7cbd9304c80d37802604e33ec36225ef45316eec6dd3d0e5146235a0e775322c7b22fdf9c81377a3ed77ff1df9a59f9d4fe870f42e0afe5c07cefd35651a822a44b30808a02ec12afd171ebb67fd7a6bf8eac579822c024955241c1109e83861795c6969ec52d9ef8a7d8e9768bcc5ab20847e29eb2e206d3a252d58c8401638604ad1ce0c0af9896f24815e7d44185d6b036528df70550f897dab7c90a4c8386b52802d8c004af8c75712f8b3de3f1d4604a0881a2a0092b2148973fb7d9e012dab63a10000c0440c419a1e60bfff70ab800080042001001161021e60c977edef90002000 = true := by decide
private theorem chunk_2_3 : checkChunk [144, 1398, 2610] S_INNER_10 3 0x5140b4a0f9f26097ef2d2464b8527b33c2d41ddc8ee9b76acbfae2c828016508656c3a65597d1b56bfbd4b00099c5eb774c08331e8b68a71fc8d5f767fabe60015eaf0c5b7e8d8004a4a6d9205e5f2255f7aa54866e05008b1eab076792c86c02d31cc58d2f6be9ef87569bc62a0a1d5645f1211b16d615b92e226f0dbda99001b53ab67d26e8a3f89ef0b22ed2cd6082f664a8d32e858f6f49667d3dfa22c0c7df3084e14f2144135b53b5bba025951e73fab5e10b2fea590d43dfd964a860062f8c0ae30e7919c4d0de0fbe2a694e7203622d0f347cffbe7b1e609a88c456427667951c0980621a978cf578e21411c0d8bfc664090160089f29dc68a21e10c = true := by decide
theorem chunk_2 : checkChunk [144, 1398, 2610] S_INNER 0 0x71dc2cae9e88937a34dc472235923b11dc82fbe68d6c70a17c40bf29a609f0c116a15fb5cfc845484c029dfec37ea4ffa72a1b540ff9ceeaadb1f408f55bc886310476982e62ffbcb65207f3e7db5a7eb2abf015532fa3591e888b4db7aa1c852d38106d2142fdf6e87007b43a2e20fb9e51db947b7a3dd96feb52d0d1afb04099b6fff177001363a3a8d32e988b7c8457f51e834687c6ce4ba60b243b13f002967772950e0103d157d12fef74122f1bbb35e87459f7eb3f46209afda962c0052faeaef0e12300a1182723df8cf43f66a38f3796eeba9216df5e91dca47c5e82d83ef7ca10c0801c4074d7d1c01411c2d07acca219a08205327d5ed1801a088 = true := by
  have hx0 : (0x71dc2cae9e88937a34dc472235923b11dc82fbe68d6c70a17c40bf29a609f0c116a15fb5cfc845484c029dfec37ea4ffa72a1b540ff9ceeaadb1f408f55bc886310476982e62ffbcb65207f3e7db5a7eb2abf015532fa3591e888b4db7aa1c852d38106d2142fdf6e87007b43a2e20fb9e51db947b7a3dd96feb52d0d1afb04099b6fff177001363a3a8d32e988b7c8457f51e834687c6ce4ba60b243b13f002967772950e0103d157d12fef74122f1bbb35e87459f7eb3f46209afda962c0052faeaef0e12300a1182723df8cf43f66a38f3796eeba9216df5e91dca47c5e82d83ef7ca10c0801c4074d7d1c01411c2d07acca219a08205327d5ed1801a088 ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x649d95e789850503fc705b521e42f15d1ddc250272ce196f80203e7cbd9304c80d37802604e33ec36225ef45316eec6dd3d0e5146235a0e775322c7b22fdf9c81377a3ed77ff1df9a59f9d4fe870f42e0afe5c07cefd35651a822a44b30808a02ec12afd171ebb67fd7a6bf8eac579822c024955241c1109e83861795c6969ec52d9ef8a7d8e9768bcc5ab20847e29eb2e206d3a252d58c8401638604ad1ce0c0af9896f24815e7d44185d6b036528df70550f897dab7c90a4c8386b52802d8c004af8c75712f8b3de3f1d4604a0881a2a0092b2148973fb7d9e012dab63a10000c0440c419a1e60bfff70ab800080042001001161021e60c977edef90002000 := by decide
  have hx1 : (0x71dc2cae9e88937a34dc472235923b11dc82fbe68d6c70a17c40bf29a609f0c116a15fb5cfc845484c029dfec37ea4ffa72a1b540ff9ceeaadb1f408f55bc886310476982e62ffbcb65207f3e7db5a7eb2abf015532fa3591e888b4db7aa1c852d38106d2142fdf6e87007b43a2e20fb9e51db947b7a3dd96feb52d0d1afb04099b6fff177001363a3a8d32e988b7c8457f51e834687c6ce4ba60b243b13f002967772950e0103d157d12fef74122f1bbb35e87459f7eb3f46209afda962c0052faeaef0e12300a1182723df8cf43f66a38f3796eeba9216df5e91dca47c5e82d83ef7ca10c0801c4074d7d1c01411c2d07acca219a08205327d5ed1801a088 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x32c0e38d999feca3b010bb448549a9dfc2c0176094f1690f5c1ed7460ff2fecc7931afb80162a1c159588d9ad4c558955d62c790ca7cb67823646c4dd203a340658d144142f1ea0224b0d0a2d3e8b3acbeae464efd2f9f583a801286115e2fa8512367a317fc2a266b88023fcbc73a58f1b846fdd2c6d38fec24f2a48aa90be840112b12b8901c610f102d3080da482b4439765f23ad7c52503a3f01d6c2dd005e6df60860935a0164d074ce4e26537f2cd9fa502886fc86c07e0c391e5c878c3048d28669e7592582b08f801ec95f0b600e431b89251521f7da0e39c9a8218c0a25d221200e1040d280f28112208004008d50bd0008004013a2a5c402206184 := by decide
  have hx2 : (0x649d95e789850503fc705b521e42f15d1ddc250272ce196f80203e7cbd9304c80d37802604e33ec36225ef45316eec6dd3d0e5146235a0e775322c7b22fdf9c81377a3ed77ff1df9a59f9d4fe870f42e0afe5c07cefd35651a822a44b30808a02ec12afd171ebb67fd7a6bf8eac579822c024955241c1109e83861795c6969ec52d9ef8a7d8e9768bcc5ab20847e29eb2e206d3a252d58c8401638604ad1ce0c0af9896f24815e7d44185d6b036528df70550f897dab7c90a4c8386b52802d8c004af8c75712f8b3de3f1d4604a0881a2a0092b2148973fb7d9e012dab63a10000c0440c419a1e60bfff70ab800080042001001161021e60c977edef90002000 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x5140b4a0f9f26097ef2d2464b8527b33c2d41ddc8ee9b76acbfae2c828016508656c3a65597d1b56bfbd4b00099c5eb774c08331e8b68a71fc8d5f767fabe60015eaf0c5b7e8d8004a4a6d9205e5f2255f7aa54866e05008b1eab076792c86c02d31cc58d2f6be9ef87569bc62a0a1d5645f1211b16d615b92e226f0dbda99001b53ab67d26e8a3f89ef0b22ed2cd6082f664a8d32e858f6f49667d3dfa22c0c7df3084e14f2144135b53b5bba025951e73fab5e10b2fea590d43dfd964a860062f8c0ae30e7919c4d0de0fbe2a694e7203622d0f347cffbe7b1e609a88c456427667951c0980621a978cf578e21411c0d8bfc664090160089f29dc68a21e10c := by decide
  have h01 : checkChunk [144, 1398, 2610] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x71dc2cae9e88937a34dc472235923b11dc82fbe68d6c70a17c40bf29a609f0c116a15fb5cfc845484c029dfec37ea4ffa72a1b540ff9ceeaadb1f408f55bc886310476982e62ffbcb65207f3e7db5a7eb2abf015532fa3591e888b4db7aa1c852d38106d2142fdf6e87007b43a2e20fb9e51db947b7a3dd96feb52d0d1afb04099b6fff177001363a3a8d32e988b7c8457f51e834687c6ce4ba60b243b13f002967772950e0103d157d12fef74122f1bbb35e87459f7eb3f46209afda962c0052faeaef0e12300a1182723df8cf43f66a38f3796eeba9216df5e91dca47c5e82d83ef7ca10c0801c4074d7d1c01411c2d07acca219a08205327d5ed1801a088 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_2_0, by rw [hx1]; exact chunk_2_1⟩
  have h23 : checkChunk [144, 1398, 2610] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x649d95e789850503fc705b521e42f15d1ddc250272ce196f80203e7cbd9304c80d37802604e33ec36225ef45316eec6dd3d0e5146235a0e775322c7b22fdf9c81377a3ed77ff1df9a59f9d4fe870f42e0afe5c07cefd35651a822a44b30808a02ec12afd171ebb67fd7a6bf8eac579822c024955241c1109e83861795c6969ec52d9ef8a7d8e9768bcc5ab20847e29eb2e206d3a252d58c8401638604ad1ce0c0af9896f24815e7d44185d6b036528df70550f897dab7c90a4c8386b52802d8c004af8c75712f8b3de3f1d4604a0881a2a0092b2148973fb7d9e012dab63a10000c0440c419a1e60bfff70ab800080042001001161021e60c977edef90002000 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_2_2, by rw [hx2]; exact chunk_2_3⟩
  change checkChunk [144, 1398, 2610] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x71dc2cae9e88937a34dc472235923b11dc82fbe68d6c70a17c40bf29a609f0c116a15fb5cfc845484c029dfec37ea4ffa72a1b540ff9ceeaadb1f408f55bc886310476982e62ffbcb65207f3e7db5a7eb2abf015532fa3591e888b4db7aa1c852d38106d2142fdf6e87007b43a2e20fb9e51db947b7a3dd96feb52d0d1afb04099b6fff177001363a3a8d32e988b7c8457f51e834687c6ce4ba60b243b13f002967772950e0103d157d12fef74122f1bbb35e87459f7eb3f46209afda962c0052faeaef0e12300a1182723df8cf43f66a38f3796eeba9216df5e91dca47c5e82d83ef7ca10c0801c4074d7d1c01411c2d07acca219a08205327d5ed1801a088 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_2_hit_0_q : evalListXor B_INNER 144 0x82c39c9000 = 0xd181c8090 := by decide
private theorem chunk_2_hit_0_a : checkWit900 0xd181c8090 false 0 [0, 4, 7, 67, 8, 18, 30, 39] [] = true := by decide
private theorem chunk_2_hit_0_b : checkWit900 (sig900Inv 0xd181c8090) false 0 [0, 2, 4, 9, 15, 62] [] = true := by decide
private theorem chunk_2_hit_1_q : evalListXor B_INNER 1398 0x82c39c9000 = 0x2ab87886ea := by decide
private theorem chunk_2_hit_1_a : checkWit900 0x2ab87886ea true 167 [0, 1, 4, 8, 39, 5, 22, 54, 19, 23, 49, 29, 75] [8, 12, 14, 16, 18, 22, 27, 29, 31, 34, 40, 45, 49, 50, 57, 60, 61, 63, 64, 71, 74, 77, 82, 83, 89, 94, 96, 99, 100, 102, 103, 105, 107, 109, 115, 117, 119, 130, 131, 136, 143, 145, 150] = true := by decide
private theorem chunk_2_hit_1_b : checkWit900 (sig900Inv 0x2ab87886ea) true 22 [0, 2, 4, 62, 23, 5, 42, 27, 40, 11, 54, 12, 45] [1, 3, 4, 14, 21, 26, 33, 38, 43, 45, 50, 53, 57, 58, 60, 62, 64, 66, 82, 84, 86, 89, 95, 96, 98, 100, 104, 107, 110, 113, 115, 118, 122, 124, 126, 129, 132, 137, 144, 149, 154, 156, 160] = true := by decide
private theorem chunk_2_hit_2_q : evalListXor B_INNER 2610 0x82c39c9000 = 0x9b3bf094c5 := by decide
private theorem chunk_2_hit_2_a : checkWit900 0x9b3bf094c5 true 79 [0, 1, 4, 69, 5, 6, 10, 37, 7, 74, 31, 48, 58, 21, 75] [8, 9, 10, 11, 12, 18, 20, 21, 22, 23, 27, 29, 31, 32, 35, 36, 38, 41, 45, 48, 50, 75, 88, 89, 90, 91, 94, 95, 96, 98, 100, 105, 107, 109, 110, 112, 115, 117, 119, 122, 126, 144, 145] = true := by decide
private theorem chunk_2_hit_2_b : checkWit900 (sig900Inv 0x9b3bf094c5) true 92 [0, 2, 3, 29, 5, 20, 33, 38, 19, 26, 43, 28, 40, 36, 42, 74, 79] [1, 3, 6, 7, 12, 16, 20, 22, 26, 33, 34, 42, 44, 46, 48, 50, 55, 56, 58, 66, 68, 69, 70, 87, 89, 93, 97, 99, 105, 107, 108, 112, 116, 118, 123, 128, 130, 132, 137, 139, 146, 147, 149] = true := by decide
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
  have hqeq : evalSliceQ ((2 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x82c39c9000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 2 = 2 from rfl, baseQ_eq_2]
  have hseq : evalSliceS ((2 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x71dc2cae9e88937a34dc472235923b11dc82fbe68d6c70a17c40bf29a609f0c116a15fb5cfc845484c029dfec37ea4ffa72a1b540ff9ceeaadb1f408f55bc886310476982e62ffbcb65207f3e7db5a7eb2abf015532fa3591e888b4db7aa1c852d38106d2142fdf6e87007b43a2e20fb9e51db947b7a3dd96feb52d0d1afb04099b6fff177001363a3a8d32e988b7c8457f51e834687c6ce4ba60b243b13f002967772950e0103d157d12fef74122f1bbb35e87459f7eb3f46209afda962c0052faeaef0e12300a1182723df8cf43f66a38f3796eeba9216df5e91dca47c5e82d83ef7ca10c0801c4074d7d1c01411c2d07acca219a08205327d5ed1801a088 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 2 = 2 from rfl, baseS_eq_2]
  have hcc := checkChunk_spec [144, 1398, 2610] S_INNER 0 0x71dc2cae9e88937a34dc472235923b11dc82fbe68d6c70a17c40bf29a609f0c116a15fb5cfc845484c029dfec37ea4ffa72a1b540ff9ceeaadb1f408f55bc886310476982e62ffbcb65207f3e7db5a7eb2abf015532fa3591e888b4db7aa1c852d38106d2142fdf6e87007b43a2e20fb9e51db947b7a3dd96feb52d0d1afb04099b6fff177001363a3a8d32e988b7c8457f51e834687c6ce4ba60b243b13f002967772950e0103d157d12fef74122f1bbb35e87459f7eb3f46209afda962c0052faeaef0e12300a1182723df8cf43f66a38f3796eeba9216df5e91dca47c5e82d83ef7ca10c0801c4074d7d1c01411c2d07acca219a08205327d5ed1801a088 chunk_2 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((2 <<< 12) ||| idx12)) (evalSliceS ((2 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([144, 1398, 2610] : List Nat) := by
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

private theorem baseQ_eq_3 : evalListXor B_OUTER.reverse 3 PART_900 = 0x95d310d000 := by decide
private theorem baseS_eq_3 : evalListXor S_OUTER.reverse 3 PART_SYN_900 = 0x6bff7389ea0104b87fe2d612920b002afc443876a53e48bf19bfba7524b7656408f2a77e10f7bc8127a57477be0bdc7307b99f1510ebbf0621be751b23dc35c87e7a99ad93ff8fad51328d4cea38b724fef8ad01a6e9e74742422bfbe4008a602ed06bf5571eb1a67fe82f16a644bb07be12117bf898173242ea7189c07382c851504a69589e83799ef542208081c8022b00637f0361645632a0416e1c63e000368f7a0ef2115c5034506b3e89025b59503aaa98009778e4049c3d808258838c60fa0106719249a983329480454e4731203e7160b90505a4d23fe206692c68642795b922e01e1641405830929021209c0dc47c3be002060003f02d828421818c := by decide
private theorem chunk_3_0 : checkChunk [1316, 1695, 1794, 2523] S_INNER_10 0 0x6bff7389ea0104b87fe2d612920b002afc443876a53e48bf19bfba7524b7656408f2a77e10f7bc8127a57477be0bdc7307b99f1510ebbf0621be751b23dc35c87e7a99ad93ff8fad51328d4cea38b724fef8ad01a6e9e74742422bfbe4008a602ed06bf5571eb1a67fe82f16a644bb07be12117bf898173242ea7189c07382c851504a69589e83799ef542208081c8022b00637f0361645632a0416e1c63e000368f7a0ef2115c5034506b3e89025b59503aaa98009778e4049c3d808258838c60fa0106719249a983329480454e4731203e7160b90505a4d23fe206692c68642795b922e01e1641405830929021209c0dc47c3be002060003f02d828421818c = true := by decide
private theorem chunk_3_1 : checkChunk [1316, 1695, 1794, 2523] S_INNER_10 1 0x5e2252ce9a76612c6cbfa924341b8a44234c00a85919e6ba526566c1b12504a460a91d3d4d699914fa3dd03286f96ea9a0a9f9309a689590a80106167e8a2a0078e7ca8553e84a54bee77d9107adb12fab7c544e0ef4822ae92ab1c92e2404002d208d5092f6b45f7ae72d522e216350f64f4a3f6de967603830360047c0722418da0e84f77e9e2eabdfe222e9d337e12a4644c814a4646886201edd891002004185fb2fc262166c45fd0d0e30652ad7c7500e4f6d8efad130803816469228000248396f166720861000693da3485bcc2a08c1025ecbb9a4481005226ac38c000033847f611c0e0056df8f6e9e00e184204e804cc1900e6043755dab9e004080 = true := by decide
private theorem chunk_3_2 : checkChunk [1316, 1695, 1794, 2523] S_INNER_10 2 0x87f24a48a6c888c20df4932af10d2c6fc5032cabf2696da8e5b8ffb0344fea014af32a348e80616c140b2ed6352da512e1bdbb43221830ffe5746208e7470880e1d7d2966e6bdaf3fc8307c3c35f6ad1f2c4e073d262817c928890b8c72230852c2c00e9214251eec1544950f23208a2bf545979b33a5e63c2ca5dd910010200a12ca1c32601527180a6432ed775621405f5fad122440f2960c19bc1503110c1511844886701210653524ab7d2651779bdcfb9638a37ac754360c440a4e8200324a132e289281104c8ffbfbb9218cdd600610abc367df7ec2540a3608080c8c0ad61252008800203ba00d440c20e18400c2d0e0a09a104099a015800c200104 = true := by decide
private theorem chunk_3_3 : checkChunk [1316, 1695, 1794, 2523] S_INNER_10 3 0x3da205e3fa1bed1833823604090058a823580a14430138dfc581534f96d69f607cf488e0157623831cd816a85ba0688b890bbd91b8a2a99977e8352dd3226f4008802e01a6f17856d01dc0a1d1a0f0a64aa8b748953b4d7a624013394656ad68513226ab57fc20e7e91a46d18746f8dd63a81ed30e42d5b446f6e25416b3e0cc43988ef19d8008702d20c4308425a9c24119781a05e140cc228c460f8070f30c621b0569b603582c1498429bc44120f90cb65f4155baf8f2602a09d2ce84298c50f82b474f67e83fdfbd06465f2790206a30a0c924a9637e587bed120be7e8e82d702f0f818a18612d27b2b80201209c2d482c9781081820d92565a91601c008 = true := by decide
theorem chunk_3 : checkChunk [1316, 1695, 1794, 2523] S_INNER 0 0x6bff7389ea0104b87fe2d612920b002afc443876a53e48bf19bfba7524b7656408f2a77e10f7bc8127a57477be0bdc7307b99f1510ebbf0621be751b23dc35c87e7a99ad93ff8fad51328d4cea38b724fef8ad01a6e9e74742422bfbe4008a602ed06bf5571eb1a67fe82f16a644bb07be12117bf898173242ea7189c07382c851504a69589e83799ef542208081c8022b00637f0361645632a0416e1c63e000368f7a0ef2115c5034506b3e89025b59503aaa98009778e4049c3d808258838c60fa0106719249a983329480454e4731203e7160b90505a4d23fe206692c68642795b922e01e1641405830929021209c0dc47c3be002060003f02d828421818c = true := by
  have hx0 : (0x6bff7389ea0104b87fe2d612920b002afc443876a53e48bf19bfba7524b7656408f2a77e10f7bc8127a57477be0bdc7307b99f1510ebbf0621be751b23dc35c87e7a99ad93ff8fad51328d4cea38b724fef8ad01a6e9e74742422bfbe4008a602ed06bf5571eb1a67fe82f16a644bb07be12117bf898173242ea7189c07382c851504a69589e83799ef542208081c8022b00637f0361645632a0416e1c63e000368f7a0ef2115c5034506b3e89025b59503aaa98009778e4049c3d808258838c60fa0106719249a983329480454e4731203e7160b90505a4d23fe206692c68642795b922e01e1641405830929021209c0dc47c3be002060003f02d828421818c ^^^ 0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088) = 0x87f24a48a6c888c20df4932af10d2c6fc5032cabf2696da8e5b8ffb0344fea014af32a348e80616c140b2ed6352da512e1bdbb43221830ffe5746208e7470880e1d7d2966e6bdaf3fc8307c3c35f6ad1f2c4e073d262817c928890b8c72230852c2c00e9214251eec1544950f23208a2bf545979b33a5e63c2ca5dd910010200a12ca1c32601527180a6432ed775621405f5fad122440f2960c19bc1503110c1511844886701210653524ab7d2651779bdcfb9638a37ac754360c440a4e8200324a132e289281104c8ffbfbb9218cdd600610abc367df7ec2540a3608080c8c0ad61252008800203ba00d440c20e18400c2d0e0a09a104099a015800c200104 := by decide
  have hx1 : (0x6bff7389ea0104b87fe2d612920b002afc443876a53e48bf19bfba7524b7656408f2a77e10f7bc8127a57477be0bdc7307b99f1510ebbf0621be751b23dc35c87e7a99ad93ff8fad51328d4cea38b724fef8ad01a6e9e74742422bfbe4008a602ed06bf5571eb1a67fe82f16a644bb07be12117bf898173242ea7189c07382c851504a69589e83799ef542208081c8022b00637f0361645632a0416e1c63e000368f7a0ef2115c5034506b3e89025b59503aaa98009778e4049c3d808258838c60fa0106719249a983329480454e4731203e7160b90505a4d23fe206692c68642795b922e01e1641405830929021209c0dc47c3be002060003f02d828421818c ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x5e2252ce9a76612c6cbfa924341b8a44234c00a85919e6ba526566c1b12504a460a91d3d4d699914fa3dd03286f96ea9a0a9f9309a689590a80106167e8a2a0078e7ca8553e84a54bee77d9107adb12fab7c544e0ef4822ae92ab1c92e2404002d208d5092f6b45f7ae72d522e216350f64f4a3f6de967603830360047c0722418da0e84f77e9e2eabdfe222e9d337e12a4644c814a4646886201edd891002004185fb2fc262166c45fd0d0e30652ad7c7500e4f6d8efad130803816469228000248396f166720861000693da3485bcc2a08c1025ecbb9a4481005226ac38c000033847f611c0e0056df8f6e9e00e184204e804cc1900e6043755dab9e004080 := by decide
  have hx2 : (0x87f24a48a6c888c20df4932af10d2c6fc5032cabf2696da8e5b8ffb0344fea014af32a348e80616c140b2ed6352da512e1bdbb43221830ffe5746208e7470880e1d7d2966e6bdaf3fc8307c3c35f6ad1f2c4e073d262817c928890b8c72230852c2c00e9214251eec1544950f23208a2bf545979b33a5e63c2ca5dd910010200a12ca1c32601527180a6432ed775621405f5fad122440f2960c19bc1503110c1511844886701210653524ab7d2651779bdcfb9638a37ac754360c440a4e8200324a132e289281104c8ffbfbb9218cdd600610abc367df7ec2540a3608080c8c0ad61252008800203ba00d440c20e18400c2d0e0a09a104099a015800c200104 ^^^ 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c) = 0x3da205e3fa1bed1833823604090058a823580a14430138dfc581534f96d69f607cf488e0157623831cd816a85ba0688b890bbd91b8a2a99977e8352dd3226f4008802e01a6f17856d01dc0a1d1a0f0a64aa8b748953b4d7a624013394656ad68513226ab57fc20e7e91a46d18746f8dd63a81ed30e42d5b446f6e25416b3e0cc43988ef19d8008702d20c4308425a9c24119781a05e140cc228c460f8070f30c621b0569b603582c1498429bc44120f90cb65f4155baf8f2602a09d2ce84298c50f82b474f67e83fdfbd06465f2790206a30a0c924a9637e587bed120be7e8e82d702f0f818a18612d27b2b80201209c2d482c9781081820d92565a91601c008 := by decide
  have h01 : checkChunk [1316, 1695, 1794, 2523] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x6bff7389ea0104b87fe2d612920b002afc443876a53e48bf19bfba7524b7656408f2a77e10f7bc8127a57477be0bdc7307b99f1510ebbf0621be751b23dc35c87e7a99ad93ff8fad51328d4cea38b724fef8ad01a6e9e74742422bfbe4008a602ed06bf5571eb1a67fe82f16a644bb07be12117bf898173242ea7189c07382c851504a69589e83799ef542208081c8022b00637f0361645632a0416e1c63e000368f7a0ef2115c5034506b3e89025b59503aaa98009778e4049c3d808258838c60fa0106719249a983329480454e4731203e7160b90505a4d23fe206692c68642795b922e01e1641405830929021209c0dc47c3be002060003f02d828421818c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_3_0, by rw [hx1]; exact chunk_3_1⟩
  have h23 : checkChunk [1316, 1695, 1794, 2523] (0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 1 0x87f24a48a6c888c20df4932af10d2c6fc5032cabf2696da8e5b8ffb0344fea014af32a348e80616c140b2ed6352da512e1bdbb43221830ffe5746208e7470880e1d7d2966e6bdaf3fc8307c3c35f6ad1f2c4e073d262817c928890b8c72230852c2c00e9214251eec1544950f23208a2bf545979b33a5e63c2ca5dd910010200a12ca1c32601527180a6432ed775621405f5fad122440f2960c19bc1503110c1511844886701210653524ab7d2651779bdcfb9638a37ac754360c440a4e8200324a132e289281104c8ffbfbb9218cdd600610abc367df7ec2540a3608080c8c0ad61252008800203ba00d440c20e18400c2d0e0a09a104099a015800c200104 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_3_2, by rw [hx2]; exact chunk_3_3⟩
  change checkChunk [1316, 1695, 1794, 2523] (0x6380572d606d8c345f3d9f203d1bd2ec00140abc1a18de6597e4358e27f39bc41c5d95dd581fba97e6e5c69add59062229a244a122ca3c09dfe9333bada845407067e484f51932026efabd30d60d4189e1d4e3069bcfcf508b6aa2f06872a9687c12abfbc50a94b893fd6b83a9679b8d95e754ec63abb2d47ec6d454517392e85b4280756afe965e86ff26126df69e236b5f3cd2114524a4a4ac58d20960f10c239efe4674614e4051654f95f4240a2ecbe6510e3834022350aa31c48816018c52b012285900c8b9cfbd6f7bfc6fcbec403861cb7a62dada106be830612464e82d43ab70e09616617bf83dd69c01c1180d06acdb409816409a50380288018088 :: 0x35dd214770776594135d7f36a6108a6edf0838defc27ae054bdadcb4959261c0685bba435d9e2595dd98a44538f2b2daa71066258a832a9689bf730d5d561fc8069d5328c017c5f9efd5f0dded95060b5584f94fa81d656dab689a32ca248e6003f0e6a5c5e805f9050f02448865d857485d5b44957170527ada478987b3f0ec498a44edafe01d57352aa0026952ffe3014627b717c5003eb4805fb39573e200770a812130734a3c71ad6630b967718e976aa4d76d198235341c0596c4caab8c62b2386967f5692f9332fdbde6061cfd0a36b062e7cebc009a2fe72403efe46427a63d5d810218411687bffc0e21c1182d8afc7721920860408570291a21c10c :: S_INNER_10) 0 0x6bff7389ea0104b87fe2d612920b002afc443876a53e48bf19bfba7524b7656408f2a77e10f7bc8127a57477be0bdc7307b99f1510ebbf0621be751b23dc35c87e7a99ad93ff8fad51328d4cea38b724fef8ad01a6e9e74742422bfbe4008a602ed06bf5571eb1a67fe82f16a644bb07be12117bf898173242ea7189c07382c851504a69589e83799ef542208081c8022b00637f0361645632a0416e1c63e000368f7a0ef2115c5034506b3e89025b59503aaa98009778e4049c3d808258838c60fa0106719249a983329480454e4731203e7160b90505a4d23fe206692c68642795b922e01e1641405830929021209c0dc47c3be002060003f02d828421818c = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_3_hit_0_q : evalListXor B_INNER 1316 0x95d310d000 = 0xc64c84c24a := by decide
private theorem chunk_3_hit_0_a : checkWit900 0xc64c84c24a true 73 [0, 1, 2, 10, 4, 6, 8, 26, 7, 43, 39, 29, 17, 31, 55] [6, 16, 33, 37, 41, 43, 45, 46, 48, 51, 53, 55, 56, 61, 63, 64, 65, 66, 69, 90, 91, 92, 93, 94, 95, 99, 100, 102, 110, 113, 115, 116, 121, 123, 124, 130, 131, 132, 133, 134, 135, 138, 139] = true := by decide
private theorem chunk_3_hit_0_b : checkWit900 (sig900Inv 0xc64c84c24a) true 209 [0, 1, 2, 10, 3, 4, 56, 29, 22, 46, 70, 37, 5, 13, 25] [1, 2, 4, 9, 10, 17, 24, 25, 32, 35, 36, 41, 42, 45, 47, 51, 58, 61, 62, 64, 68, 71, 72, 73, 76, 80, 83, 87, 88, 91, 94, 99, 101, 102, 108, 111, 112, 115, 117, 124, 126, 129, 130] = true := by decide
private theorem chunk_3_hit_1_q : evalListXor B_INNER 1695 0x95d310d000 = 0xa18da8e796 := by decide
private theorem chunk_3_hit_1_a : checkWit900 0xa18da8e796 true 200 [0, 1, 4, 18, 5, 17, 59, 48, 31, 27, 58, 30, 32, 47, 61] [8, 9, 11, 12, 13, 16, 17, 24, 44, 46, 48, 53, 57, 59, 63, 64, 65, 68, 69, 70, 71, 80, 82, 83, 86, 88, 89, 96, 98, 100, 110, 113, 120, 123, 125, 132, 133, 136, 137, 138, 139, 142, 143] = true := by decide
private theorem chunk_3_hit_1_b : checkWit900 (sig900Inv 0xa18da8e796) true 60 [0, 2, 5, 24, 7, 33, 9, 22, 26, 32, 40, 23, 66, 15, 16] [2, 3, 4, 5, 8, 9, 10, 12, 13, 18, 19, 21, 26, 27, 28, 29, 35, 38, 42, 45, 50, 53, 54, 57, 60, 74, 75, 81, 82, 83, 86, 88, 89, 94, 95, 98, 105, 109, 110, 117, 122, 132, 133] = true := by decide
private theorem chunk_3_hit_2_q : evalListXor B_INNER 1794 0x95d310d000 = 0xc40040cc0e := by decide
private theorem chunk_3_hit_2_a : checkWit900 0xc40040cc0e false 0 [0, 7, 9, 44, 10, 30, 75, 19, 17, 24, 77] [] = true := by decide
private theorem chunk_3_hit_2_b : checkWit900 (sig900Inv 0xc40040cc0e) false 0 [0, 5, 8, 20, 10, 23, 51, 75, 31] [] = true := by decide
private theorem chunk_3_hit_3_q : evalListXor B_INNER 2523 0x95d310d000 = 0x100e20f5b9 := by decide
private theorem chunk_3_hit_3_a : checkWit900 0x100e20f5b9 true 32 [0, 1, 4, 33, 5, 10, 82, 59, 14, 31, 78, 66, 21, 37] [8, 9, 13, 14, 15, 18, 24, 33, 34, 35, 39, 41, 55, 58, 61, 64, 65, 66, 76, 77, 81, 87, 91, 93, 100, 101, 103, 104, 112, 113, 122, 123, 127, 128, 130, 131, 134, 136, 137, 140, 147, 149, 152] = true := by decide
private theorem chunk_3_hit_3_b : checkWit900 (sig900Inv 0x100e20f5b9) true 118 [0, 2, 3, 17, 5, 41, 24, 23, 22, 40, 43, 29, 33, 61] [2, 3, 8, 9, 12, 18, 19, 20, 24, 25, 28, 29, 34, 37, 47, 49, 56, 57, 62, 63, 64, 65, 73, 74, 75, 79, 81, 84, 85, 87, 90, 92, 96, 97, 100, 102, 111, 119, 122, 123, 126, 128, 132] = true := by decide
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
  have hqeq : evalSliceQ ((3 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x95d310d000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 3 = 3 from rfl, baseQ_eq_3]
  have hseq : evalSliceS ((3 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x6bff7389ea0104b87fe2d612920b002afc443876a53e48bf19bfba7524b7656408f2a77e10f7bc8127a57477be0bdc7307b99f1510ebbf0621be751b23dc35c87e7a99ad93ff8fad51328d4cea38b724fef8ad01a6e9e74742422bfbe4008a602ed06bf5571eb1a67fe82f16a644bb07be12117bf898173242ea7189c07382c851504a69589e83799ef542208081c8022b00637f0361645632a0416e1c63e000368f7a0ef2115c5034506b3e89025b59503aaa98009778e4049c3d808258838c60fa0106719249a983329480454e4731203e7160b90505a4d23fe206692c68642795b922e01e1641405830929021209c0dc47c3be002060003f02d828421818c := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 3 = 3 from rfl, baseS_eq_3]
  have hcc := checkChunk_spec [1316, 1695, 1794, 2523] S_INNER 0 0x6bff7389ea0104b87fe2d612920b002afc443876a53e48bf19bfba7524b7656408f2a77e10f7bc8127a57477be0bdc7307b99f1510ebbf0621be751b23dc35c87e7a99ad93ff8fad51328d4cea38b724fef8ad01a6e9e74742422bfbe4008a602ed06bf5571eb1a67fe82f16a644bb07be12117bf898173242ea7189c07382c851504a69589e83799ef542208081c8022b00637f0361645632a0416e1c63e000368f7a0ef2115c5034506b3e89025b59503aaa98009778e4049c3d808258838c60fa0106719249a983329480454e4731203e7160b90505a4d23fe206692c68642795b922e01e1641405830929021209c0dc47c3be002060003f02d828421818c chunk_3 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((3 <<< 12) ||| idx12)) (evalSliceS ((3 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([1316, 1695, 1794, 2523] : List Nat) := by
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

/-- UNCONDITIONAL KILL OF ALL `16,384` LEAVES IN `0x900` CANONICAL SLICE #4 QUARTER 0
    (Triple `(1, 2, 5)`, dim `16`, half `0`, `idx ∈ [0, 16384)`):
    For EVERY `idx ∈ [0, 16384)`, EVERY `useSig : Bool`, EVERY `α < 256`,
    if `M0_q40_900 (evalSliceQ idx) ≥ 39`, then EITHER `PH60_from_q40_900 q' α` has a zero on `μ_85`
    OR `cntN40nz_q40_900 q' α ≥ 43` (contradicting File #34's `cntN40nz ≤ 42`)! -/
theorem x21_orbit_0x900_slice4_q0_unconditional_kill (idx α : Nat) (useSig : Bool)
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

end APN8X21Orbit0x900Slice4Q0Kill

#print axioms APN8X21Orbit0x900Slice4Q0Kill.x21_orbit_0x900_slice4_q0_unconditional_kill
