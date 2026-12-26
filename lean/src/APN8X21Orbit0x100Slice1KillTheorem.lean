/-!
# 8-Bit Big APN (Boss #2): Unconditional Kill of `0x100` Canonical Slice #1
Triple `(1, 2, 9)`, dim `17`, half `1` (`16 × 4,096 = 65,536` leaves).

Standalone pure-`Init` Lean 4.15.0:
  ZERO Mathlib, ZERO imports, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
  ZERO `set_option`, ZERO custom axioms.
-/

namespace APN8X21Orbit0x100Slice1Kill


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
  let outer := (1 <<< 4) ||| (idx >>> 12)
  let baseQ := evalListXor B_OUTER.reverse outer 0
  evalListXor B_INNER (idx &&& 0xfff) baseQ

def evalSliceS (idx : Nat) : Nat :=
  let outer := (1 <<< 4) ||| (idx >>> 12)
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

private theorem baseQ_eq_0 : evalListXor B_OUTER.reverse 16 0 = 0xcf94c80000 := by decide
private theorem baseS_eq_0 : evalListXor S_OUTER.reverse 16 0 = 0x61a4a057c01ef823a87ab05d01ea20229600308ec7d5019a4414f4d37d36a26c11bc2342397e0cc61170b3010d12f8135ac84c24ba2ca50a76818bd5529450b81e4fd12bb2efacaf0652510c3260a20c1a575c4f2ae2b107ca1084c92d00201077b8d0371e184394964a30b03cf5d64e260577d04d259ff6bd70b03ca174ca2c00025a1c1883e3b1ca780d028702d0220340e60000016eb8caf6048d02950840150775a16014b18a4ea24dc0f58cc308a6650a7c7d97e95c0f432983c4b3040802722d7df19bc3e395cf8100e56c936c0a58460498995bd6b9bfe283c6c68cb005f3ec7f60681640f970f0039601e188256ca87dc0061621ea7836c79e016088 := by decide
private theorem chunk_0_0 : checkChunk [107, 611, 872, 957, 1378, 1402, 1428, 2204, 2511, 2664, 3050, 3112, 3144, 3270, 3365, 3389, 3489, 3539, 3976] S_INNER_10 0 0x61a4a057c01ef823a87ab05d01ea20229600308ec7d5019a4414f4d37d36a26c11bc2342397e0cc61170b3010d12f8135ac84c24ba2ca50a76818bd5529450b81e4fd12bb2efacaf0652510c3260a20c1a575c4f2ae2b107ca1084c92d00201077b8d0371e184394964a30b03cf5d64e260577d04d259ff6bd70b03ca174ca2c00025a1c1883e3b1ca780d028702d0220340e60000016eb8caf6048d02950840150775a16014b18a4ea24dc0f58cc308a6650a7c7d97e95c0f432983c4b3040802722d7df19bc3e395cf8100e56c936c0a58460498995bd6b9bfe283c6c68cb005f3ec7f60681640f970f0039601e188256ca87dc0061621ea7836c79e016088 = true := by decide
private theorem chunk_0_1 : checkChunk [107, 611, 872, 957, 1378, 1402, 1428, 2204, 2511, 2664, 3050, 3112, 3144, 3270, 3365, 3389, 3489, 3539, 3976] S_INNER_10 1 0x2b4f8bb15c1a5a71fa650e759fc2594a0be3e57b14b57867bad9ff64ec720ad01b271d2266922e1a67302a4f8527dc4eda5591d8404db693c552c5959a51bab872fd3eeea01c96d070b54ebd2b98a5f3bb7b8f78e688150d4d8702148168dc3006df527562f7ff2bf9e511f0e2470f0209d2ac5fea926a96ad7a10add0b274303cf45498db93e1a009e0e6b03e78e20b94280bcb753732d854f23b6882840a485a99c6df3998b9561945e846041d793d514a42e83b7001492cf8a1cd8211003800381230f57a77eba60d3a7d37a31ad376c83c365672fbfba5e9e3a5a10040900840000061700a406bff3d7e9a20211228fcc4fcc1901e41ab55127e80202000 = true := by decide
private theorem chunk_0_2 : checkChunk [107, 611, 872, 957, 1378, 1402, 1428, 2204, 2511, 2664, 3050, 3112, 3144, 3270, 3365, 3389, 3489, 3539, 3976] S_INNER_10 2 0x42d7bbc684713aa7986092ddb4b9abc6af636d07eae5870d7c0b634eb466e00846d36b6a58e08869d0601dd0aec028153f0c35ccf2ec26042232dd7e0579880810000193477122ea68885b111a7dc554b874d75383bf2000243a9644a204d004544104cd6e981a611058e96d21a2c85a8c5a08ac80d682240429aed9448a300c02800c10e47a9c0ea0004980500825c00120817124050200100019408100000405058801146706a59088e0287c7230ca762b879b150a208426923818204c2c24120004260087308e68b01204407e524207043b8381812981581a0404381c4c085756921200920e008008803b924100165f0d040d20040e0048a0593a8e610004 = true := by decide
private theorem chunk_0_3 : checkChunk [107, 611, 872, 957, 1378, 1402, 1428, 2204, 2511, 2664, 3050, 3112, 3144, 3270, 3365, 3389, 3489, 3539, 3976] S_INNER_10 3 0x83c9020187598f5ca7f2cf52a91d2ae3280b8f23985fef082c668f9252248b44c48550a070caab5a620849e26f50c48bf91e830088d359d91e1933ecdbc62087cb2ee56558218951e6f44a00385c2ab195804644fd5840aa3ad10990e6c2c242526868f1277a6de7ff7c82dff101116a38dd3232761774414230e48354c8e103e760294276a9e1f6398a232e97217e996486cba51335e608e0426a50111020c4a9b3b7f4deb0e79c76f45ae8de38aff8104cf0f53edc8910529b05666ee2814104a3b6b046684865b72a97992b1dbfd7b9441b14f6a89ac444c05225fda80285ae57e6d018a120012874d469e60c08c529d688c21920660098d7d839040408c = true := by decide
theorem chunk_0 : checkChunk [107, 611, 872, 957, 1378, 1402, 1428, 2204, 2511, 2664, 3050, 3112, 3144, 3270, 3365, 3389, 3489, 3539, 3976] S_INNER 0 0x61a4a057c01ef823a87ab05d01ea20229600308ec7d5019a4414f4d37d36a26c11bc2342397e0cc61170b3010d12f8135ac84c24ba2ca50a76818bd5529450b81e4fd12bb2efacaf0652510c3260a20c1a575c4f2ae2b107ca1084c92d00201077b8d0371e184394964a30b03cf5d64e260577d04d259ff6bd70b03ca174ca2c00025a1c1883e3b1ca780d028702d0220340e60000016eb8caf6048d02950840150775a16014b18a4ea24dc0f58cc308a6650a7c7d97e95c0f432983c4b3040802722d7df19bc3e395cf8100e56c936c0a58460498995bd6b9bfe283c6c68cb005f3ec7f60681640f970f0039601e188256ca87dc0061621ea7836c79e016088 = true := by
  have hx0 : (0x61a4a057c01ef823a87ab05d01ea20229600308ec7d5019a4414f4d37d36a26c11bc2342397e0cc61170b3010d12f8135ac84c24ba2ca50a76818bd5529450b81e4fd12bb2efacaf0652510c3260a20c1a575c4f2ae2b107ca1084c92d00201077b8d0371e184394964a30b03cf5d64e260577d04d259ff6bd70b03ca174ca2c00025a1c1883e3b1ca780d028702d0220340e60000016eb8caf6048d02950840150775a16014b18a4ea24dc0f58cc308a6650a7c7d97e95c0f432983c4b3040802722d7df19bc3e395cf8100e56c936c0a58460498995bd6b9bfe283c6c68cb005f3ec7f60681640f970f0039601e188256ca87dc0061621ea7836c79e016088 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x42d7bbc684713aa7986092ddb4b9abc6af636d07eae5870d7c0b634eb466e00846d36b6a58e08869d0601dd0aec028153f0c35ccf2ec26042232dd7e0579880810000193477122ea68885b111a7dc554b874d75383bf2000243a9644a204d004544104cd6e981a611058e96d21a2c85a8c5a08ac80d682240429aed9448a300c02800c10e47a9c0ea0004980500825c00120817124050200100019408100000405058801146706a59088e0287c7230ca762b879b150a208426923818204c2c24120004260087308e68b01204407e524207043b8381812981581a0404381c4c085756921200920e008008803b924100165f0d040d20040e0048a0593a8e610004 := by decide
  have hx1 : (0x61a4a057c01ef823a87ab05d01ea20229600308ec7d5019a4414f4d37d36a26c11bc2342397e0cc61170b3010d12f8135ac84c24ba2ca50a76818bd5529450b81e4fd12bb2efacaf0652510c3260a20c1a575c4f2ae2b107ca1084c92d00201077b8d0371e184394964a30b03cf5d64e260577d04d259ff6bd70b03ca174ca2c00025a1c1883e3b1ca780d028702d0220340e60000016eb8caf6048d02950840150775a16014b18a4ea24dc0f58cc308a6650a7c7d97e95c0f432983c4b3040802722d7df19bc3e395cf8100e56c936c0a58460498995bd6b9bfe283c6c68cb005f3ec7f60681640f970f0039601e188256ca87dc0061621ea7836c79e016088 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x2b4f8bb15c1a5a71fa650e759fc2594a0be3e57b14b57867bad9ff64ec720ad01b271d2266922e1a67302a4f8527dc4eda5591d8404db693c552c5959a51bab872fd3eeea01c96d070b54ebd2b98a5f3bb7b8f78e688150d4d8702148168dc3006df527562f7ff2bf9e511f0e2470f0209d2ac5fea926a96ad7a10add0b274303cf45498db93e1a009e0e6b03e78e20b94280bcb753732d854f23b6882840a485a99c6df3998b9561945e846041d793d514a42e83b7001492cf8a1cd8211003800381230f57a77eba60d3a7d37a31ad376c83c365672fbfba5e9e3a5a10040900840000061700a406bff3d7e9a20211228fcc4fcc1901e41ab55127e80202000 := by decide
  have hx2 : (0x42d7bbc684713aa7986092ddb4b9abc6af636d07eae5870d7c0b634eb466e00846d36b6a58e08869d0601dd0aec028153f0c35ccf2ec26042232dd7e0579880810000193477122ea68885b111a7dc554b874d75383bf2000243a9644a204d004544104cd6e981a611058e96d21a2c85a8c5a08ac80d682240429aed9448a300c02800c10e47a9c0ea0004980500825c00120817124050200100019408100000405058801146706a59088e0287c7230ca762b879b150a208426923818204c2c24120004260087308e68b01204407e524207043b8381812981581a0404381c4c085756921200920e008008803b924100165f0d040d20040e0048a0593a8e610004 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x83c9020187598f5ca7f2cf52a91d2ae3280b8f23985fef082c668f9252248b44c48550a070caab5a620849e26f50c48bf91e830088d359d91e1933ecdbc62087cb2ee56558218951e6f44a00385c2ab195804644fd5840aa3ad10990e6c2c242526868f1277a6de7ff7c82dff101116a38dd3232761774414230e48354c8e103e760294276a9e1f6398a232e97217e996486cba51335e608e0426a50111020c4a9b3b7f4deb0e79c76f45ae8de38aff8104cf0f53edc8910529b05666ee2814104a3b6b046684865b72a97992b1dbfd7b9441b14f6a89ac444c05225fda80285ae57e6d018a120012874d469e60c08c529d688c21920660098d7d839040408c := by decide
  have h01 : checkChunk [107, 611, 872, 957, 1378, 1402, 1428, 2204, 2511, 2664, 3050, 3112, 3144, 3270, 3365, 3389, 3489, 3539, 3976] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x61a4a057c01ef823a87ab05d01ea20229600308ec7d5019a4414f4d37d36a26c11bc2342397e0cc61170b3010d12f8135ac84c24ba2ca50a76818bd5529450b81e4fd12bb2efacaf0652510c3260a20c1a575c4f2ae2b107ca1084c92d00201077b8d0371e184394964a30b03cf5d64e260577d04d259ff6bd70b03ca174ca2c00025a1c1883e3b1ca780d028702d0220340e60000016eb8caf6048d02950840150775a16014b18a4ea24dc0f58cc308a6650a7c7d97e95c0f432983c4b3040802722d7df19bc3e395cf8100e56c936c0a58460498995bd6b9bfe283c6c68cb005f3ec7f60681640f970f0039601e188256ca87dc0061621ea7836c79e016088 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_0_0, by rw [hx1]; exact chunk_0_1⟩
  have h23 : checkChunk [107, 611, 872, 957, 1378, 1402, 1428, 2204, 2511, 2664, 3050, 3112, 3144, 3270, 3365, 3389, 3489, 3539, 3976] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x42d7bbc684713aa7986092ddb4b9abc6af636d07eae5870d7c0b634eb466e00846d36b6a58e08869d0601dd0aec028153f0c35ccf2ec26042232dd7e0579880810000193477122ea68885b111a7dc554b874d75383bf2000243a9644a204d004544104cd6e981a611058e96d21a2c85a8c5a08ac80d682240429aed9448a300c02800c10e47a9c0ea0004980500825c00120817124050200100019408100000405058801146706a59088e0287c7230ca762b879b150a208426923818204c2c24120004260087308e68b01204407e524207043b8381812981581a0404381c4c085756921200920e008008803b924100165f0d040d20040e0048a0593a8e610004 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_0_2, by rw [hx2]; exact chunk_0_3⟩
  change checkChunk [107, 611, 872, 957, 1378, 1402, 1428, 2204, 2511, 2664, 3050, 3112, 3144, 3270, 3365, 3389, 3489, 3539, 3976] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x61a4a057c01ef823a87ab05d01ea20229600308ec7d5019a4414f4d37d36a26c11bc2342397e0cc61170b3010d12f8135ac84c24ba2ca50a76818bd5529450b81e4fd12bb2efacaf0652510c3260a20c1a575c4f2ae2b107ca1084c92d00201077b8d0371e184394964a30b03cf5d64e260577d04d259ff6bd70b03ca174ca2c00025a1c1883e3b1ca780d028702d0220340e60000016eb8caf6048d02950840150775a16014b18a4ea24dc0f58cc308a6650a7c7d97e95c0f432983c4b3040802722d7df19bc3e395cf8100e56c936c0a58460498995bd6b9bfe283c6c68cb005f3ec7f60681640f970f0039601e188256ca87dc0061621ea7836c79e016088 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_0_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (107, 0xe12c2d0d60, [0, 4, 5, 68, 14, 34, 16, 48, 38, 82, 66, 75], [0, 4, 5, 68, 14, 34, 16, 48, 38, 82, 66, 75], [0, 4, 5, 68, 14, 34, 16, 48, 38, 82, 66, 75]),
  (611, 0x3b383a0c64, [0, 4, 8, 12, 19, 25, 72, 14], [0, 4, 8, 12, 19, 25, 72, 14], [0, 4, 8, 12, 19, 25, 72, 14]),
  (872, 0xb4e93a016c, [0, 5, 7, 24, 58, 8, 14, 46, 47, 74, 72, 79], [0, 5, 7, 24, 58, 8, 20, 79, 16, 53, 47, 31, 23], [0, 5, 7, 24, 58, 8, 20, 79, 47, 72, 74]),
  (957, 0x4f4f0a0bdc, [0, 2, 4, 62, 5, 42, 39, 30, 51, 64, 55, 38], [0, 2, 4, 62, 5, 42, 39, 30, 51, 64, 55, 38], [0, 2, 4, 62, 5, 42, 39, 30, 51, 64, 55, 38]),
  (1378, 0xe94d5b046a, [0, 12, 14, 27, 18, 49, 69, 52, 59, 75, 37, 62], [0, 12, 14, 27, 18, 49, 57, 73, 64, 69, 62, 75], [0, 12, 14, 74, 18, 49, 63, 64, 75, 58, 62, 29]),
  (1402, 0xf0820d05ea, [0, 4, 7, 9, 20, 67, 14], [0, 4, 7, 9, 20, 67, 14], [0, 4, 7, 9, 20, 67, 14]),
  (1428, 0xcff0ff029a, [0, 4, 7, 9, 14, 17, 31, 65, 48, 82], [0, 4, 7, 9, 14, 15, 62, 63, 17, 18, 19, 28, 31, 65], [0, 4, 7, 9, 14, 59, 62, 15, 17, 33, 48, 24, 31, 19]),
  (2204, 0xc4b4ba0391, [0, 1, 3, 9, 10, 12, 13, 44, 17, 20, 27, 34, 8], [0, 1, 3, 9, 17, 56, 27, 72, 44, 78, 10, 61], [0, 1, 3, 9, 10, 12, 20, 78, 27, 44, 61]),
  (2511, 0x7fc35e0f39, [0, 3, 7, 32, 9, 36, 13, 80, 14, 30, 81, 20], [0, 3, 7, 34, 13, 45, 32, 51, 9, 23, 30, 64], [0, 3, 7, 32, 9, 23, 36, 55, 13, 30, 64, 33, 68]),
  (2664, 0xa8682f0165, [0, 1, 2, 50, 4, 9, 59, 63, 73], [0, 1, 2, 50, 4, 9, 19, 8, 63, 44, 32, 31], [0, 1, 2, 50, 4, 9, 19, 59, 63, 73]),
  (3050, 0x77de0e057d, [0, 5, 6, 14, 78, 7, 9, 20, 67], [0, 5, 6, 14, 78, 7, 9, 20, 67], [0, 5, 6, 14, 78, 7, 9, 20, 67]),
  (3112, 0x48d0da0143, [0, 2, 3, 17, 34, 68, 51], [0, 2, 3, 17, 34, 68, 51], [0, 2, 3, 17, 34, 68, 51]),
  (3144, 0xaf22eb0123, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (3270, 0x77a2280633, [0, 1, 2, 47, 79, 4, 9, 24, 5, 42, 41, 66], [0, 1, 2, 47, 79, 4, 9, 24, 5, 42, 41, 66], [0, 1, 2, 47, 79, 4, 9, 24, 5, 42, 41, 66]),
  (3365, 0x16d9ca0a4b, [0, 1, 6, 73, 59, 14, 17, 57, 51, 68, 34], [0, 1, 6, 73, 59, 14, 17, 57, 51, 68, 34], [0, 1, 6, 73, 59, 14, 17, 57, 51, 68, 34]),
  (3389, 0xf169c0bcb, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (3489, 0x5e2c2f085b, [0, 5, 7, 75, 58, 8, 23, 31, 51], [0, 5, 7, 75, 58, 8, 23, 31, 51], [0, 5, 7, 75, 58, 8, 23, 31, 51]),
  (3539, 0x30646e0cbb, [0, 4, 5, 68, 14, 34, 8, 18, 19, 25, 12, 72], [0, 4, 5, 68, 14, 34, 8, 18, 19, 25, 12, 72], [0, 4, 5, 68, 14, 34, 8, 18, 19, 25, 12, 72]),
  (3976, 0x179c49011f, [0, 1, 2, 54, 4, 80, 16, 44, 61, 33, 18], [0, 1, 2, 54, 4, 80, 39, 18, 52, 61, 15, 58], [0, 1, 2, 81, 4, 12, 18, 61, 41, 33]),
]
private theorem chunk_0_hits_killed :
    ([107, 611, 872, 957, 1378, 1402, 1428, 2204, 2511, 2664, 3050, 3112, 3144, 3270, 3365, 3389, 3489, 3539, 3976]).all (fun idx12 =>
      chunk_0_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0xcf94c80000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((0 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xcf94c80000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 0 = 16 from rfl, baseQ_eq_0]
  have hseq : evalSliceS ((0 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x61a4a057c01ef823a87ab05d01ea20229600308ec7d5019a4414f4d37d36a26c11bc2342397e0cc61170b3010d12f8135ac84c24ba2ca50a76818bd5529450b81e4fd12bb2efacaf0652510c3260a20c1a575c4f2ae2b107ca1084c92d00201077b8d0371e184394964a30b03cf5d64e260577d04d259ff6bd70b03ca174ca2c00025a1c1883e3b1ca780d028702d0220340e60000016eb8caf6048d02950840150775a16014b18a4ea24dc0f58cc308a6650a7c7d97e95c0f432983c4b3040802722d7df19bc3e395cf8100e56c936c0a58460498995bd6b9bfe283c6c68cb005f3ec7f60681640f970f0039601e188256ca87dc0061621ea7836c79e016088 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 0 = 16 from rfl, baseS_eq_0]
  have hcc := checkChunk_spec [107, 611, 872, 957, 1378, 1402, 1428, 2204, 2511, 2664, 3050, 3112, 3144, 3270, 3365, 3389, 3489, 3539, 3976] S_INNER 0 0x61a4a057c01ef823a87ab05d01ea20229600308ec7d5019a4414f4d37d36a26c11bc2342397e0cc61170b3010d12f8135ac84c24ba2ca50a76818bd5529450b81e4fd12bb2efacaf0652510c3260a20c1a575c4f2ae2b107ca1084c92d00201077b8d0371e184394964a30b03cf5d64e260577d04d259ff6bd70b03ca174ca2c00025a1c1883e3b1ca780d028702d0220340e60000016eb8caf6048d02950840150775a16014b18a4ea24dc0f58cc308a6650a7c7d97e95c0f432983c4b3040802722d7df19bc3e395cf8100e56c936c0a58460498995bd6b9bfe283c6c68cb005f3ec7f60681640f970f0039601e188256ca87dc0061621ea7836c79e016088 chunk_0 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((0 <<< 12) ||| idx12)) (evalSliceS ((0 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([107, 611, 872, 957, 1378, 1402, 1428, 2204, 2511, 2664, 3050, 3112, 3144, 3270, 3365, 3389, 3489, 3539, 3976] : List Nat) := by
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

private theorem baseQ_eq_1 : evalListXor B_OUTER.reverse 17 0 = 0x52eebb1000 := by decide
private theorem baseS_eq_1 : evalListXor S_OUTER.reverse 17 0 = 0x59d221026beef60fd9fd4a2dbe602f762ba48da8e88ed668c7136c287707427478c2efe7e8fd1ba438ff796efa5d20f64889f510d08d206f2acb70df357ba0a87c6fc490f2719804cde0ecf8347de2081b5b924cabf302000fbbb6482724a01058191566ff897af050ede7430bebd85485c0b071305af8e4b1618b2444a29a1c356f6f6de87e8c1f9605673468d96fd1ef0636b265b618e0449002509b94085063e63fb6dbec0662b0c540e4f4262bb6e223006b2e4a49187e62919b408504087288ebb98a1473c4070dda107adf43c65090d70501a16ad73df3e683e35784d87d07c77c80141e00afa8706b984101905d1484d920001a21e0a03eef9841a080 := by decide
private theorem chunk_1_0 : checkChunk [286, 382, 550, 633, 663, 886, 922, 1083, 1597, 1659, 1747, 1846, 1984, 2070, 2108, 2774, 2802, 3037, 3248, 3270, 3618, 3706, 3708, 3732, 3856, 3998, 4094] S_INNER_10 0 0x59d221026beef60fd9fd4a2dbe602f762ba48da8e88ed668c7136c287707427478c2efe7e8fd1ba438ff796efa5d20f64889f510d08d206f2acb70df357ba0a87c6fc490f2719804cde0ecf8347de2081b5b924cabf302000fbbb6482724a01058191566ff897af050ede7430bebd85485c0b071305af8e4b1618b2444a29a1c356f6f6de87e8c1f9605673468d96fd1ef0636b265b618e0449002509b94085063e63fb6dbec0662b0c540e4f4262bb6e223006b2e4a49187e62919b408504087288ebb98a1473c4070dda107adf43c65090d70501a16ad73df3e683e35784d87d07c77c80141e00afa8706b984101905d1484d920001a21e0a03eef9841a080 = true := by decide
private theorem chunk_1_1 : checkChunk [286, 382, 550, 633, 663, 886, 922, 1083, 1597, 1659, 1747, 1846, 1984, 2070, 2108, 2774, 2802, 3037, 3248, 3270, 3618, 3706, 3708, 3732, 3856, 3998, 4094] S_INNER_10 1 0x13390ae4f7ea545d8be2f4052048561eb647585d3beeaf9539de679fe643eac87259d187b71139784ebfe020726804abc81428ec2aec33f699183e9ffdbe4aa810dd2b55e082a27bbb07f3492d85e5f7ba77417b6799a60a882c30958b4c5c30297e97248366c64f3f42c603d5590118aa176bfe97ed0d84a16b2bb535642400099961e92b6e8e0e559d8c86d1a35df8786edb7910804480da943db51b850a582c788cc882600ebee722e56205b79183150c48ff68ada10d5dd919d50627003870c2d4f48ef5c7cc34cf616da810ca792c00ad37cf4acafa21a5e7a5849148f870b42b03810c02003d27bd169460c10a5084e85821961241a18d1a568660e008 = true := by decide
private theorem chunk_1_2 : checkChunk [286, 382, 550, 633, 663, 886, 922, 1083, 1597, 1659, 1747, 1846, 1984, 2070, 2108, 2774, 2802, 3037, 3248, 3270, 3618, 3706, 3708, 3732, 3856, 3998, 4094] S_INNER_10 2 0x7aa13a932f81348be9e768ad0b33a49212c7d021c5be50ffff0cfbb5be5700102fada7cf89639f0bf9efd7bf598ff0f02d4d8cf8984da3617e782674629678187220142807ef1641a33ae6e51c608550b978195002ae9307e191a4c5a82050047be0c19c8f092305d6ff3e9e16bcc6402f9fcf0dfda9e536083895c1a15c603c37ed39611487f3a0fc7d23b6bfd39a33ed6651c341b274589e661f9d1801001473e4c216af9fb14d6eefed0c7dd8d874326d8d8c46d780c057b38000a47a2c2462fac2e27b0880a9fa724914dfcd82e85dccaa8218b91880dc5600041d8d44602fa2b911e0ee0640d6d000539c01e00e277528a9c0020200427851128821c00c = true := by decide
private theorem chunk_1_3 : checkChunk [286, 382, 550, 633, 663, 886, 922, 1083, 1597, 1659, 1747, 1846, 1984, 2070, 2108, 2774, 2802, 3037, 3248, 3270, 3618, 3706, 3708, 3732, 3856, 3998, 4094] S_INNER_10 3 0x304a1175b38596d9bbf8d685951bddfa8f2405d416de290201c1f0022f13a8ac253699afd68fbdd78faf4ef1d1bad4adadd05104622cb0f8cdab6834aa5392181e92fbed151c2c3ed5ddf954059882af1854ca67cec4370d660622180448ac240a8743def3e69fbab9501fdec80e1f0c004814825a1e105618323550d09ade200b1b37e5d797f1b13fe5c80406a9a81a7a0ebc0834842838006220789810021c3c7a7168f613b9913908488a8c496241c542c518003068d57408084ee2d8281460b0fdaf7fe934a1c9b0f2690d020b57215cd0b0d652b8adc00001227a4b88402211556ee1f61a40445fcd2e902020942ae54428c1940a60035575ab96008084 = true := by decide
theorem chunk_1 : checkChunk [286, 382, 550, 633, 663, 886, 922, 1083, 1597, 1659, 1747, 1846, 1984, 2070, 2108, 2774, 2802, 3037, 3248, 3270, 3618, 3706, 3708, 3732, 3856, 3998, 4094] S_INNER 0 0x59d221026beef60fd9fd4a2dbe602f762ba48da8e88ed668c7136c287707427478c2efe7e8fd1ba438ff796efa5d20f64889f510d08d206f2acb70df357ba0a87c6fc490f2719804cde0ecf8347de2081b5b924cabf302000fbbb6482724a01058191566ff897af050ede7430bebd85485c0b071305af8e4b1618b2444a29a1c356f6f6de87e8c1f9605673468d96fd1ef0636b265b618e0449002509b94085063e63fb6dbec0662b0c540e4f4262bb6e223006b2e4a49187e62919b408504087288ebb98a1473c4070dda107adf43c65090d70501a16ad73df3e683e35784d87d07c77c80141e00afa8706b984101905d1484d920001a21e0a03eef9841a080 = true := by
  have hx0 : (0x59d221026beef60fd9fd4a2dbe602f762ba48da8e88ed668c7136c287707427478c2efe7e8fd1ba438ff796efa5d20f64889f510d08d206f2acb70df357ba0a87c6fc490f2719804cde0ecf8347de2081b5b924cabf302000fbbb6482724a01058191566ff897af050ede7430bebd85485c0b071305af8e4b1618b2444a29a1c356f6f6de87e8c1f9605673468d96fd1ef0636b265b618e0449002509b94085063e63fb6dbec0662b0c540e4f4262bb6e223006b2e4a49187e62919b408504087288ebb98a1473c4070dda107adf43c65090d70501a16ad73df3e683e35784d87d07c77c80141e00afa8706b984101905d1484d920001a21e0a03eef9841a080 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x7aa13a932f81348be9e768ad0b33a49212c7d021c5be50ffff0cfbb5be5700102fada7cf89639f0bf9efd7bf598ff0f02d4d8cf8984da3617e782674629678187220142807ef1641a33ae6e51c608550b978195002ae9307e191a4c5a82050047be0c19c8f092305d6ff3e9e16bcc6402f9fcf0dfda9e536083895c1a15c603c37ed39611487f3a0fc7d23b6bfd39a33ed6651c341b274589e661f9d1801001473e4c216af9fb14d6eefed0c7dd8d874326d8d8c46d780c057b38000a47a2c2462fac2e27b0880a9fa724914dfcd82e85dccaa8218b91880dc5600041d8d44602fa2b911e0ee0640d6d000539c01e00e277528a9c0020200427851128821c00c := by decide
  have hx1 : (0x59d221026beef60fd9fd4a2dbe602f762ba48da8e88ed668c7136c287707427478c2efe7e8fd1ba438ff796efa5d20f64889f510d08d206f2acb70df357ba0a87c6fc490f2719804cde0ecf8347de2081b5b924cabf302000fbbb6482724a01058191566ff897af050ede7430bebd85485c0b071305af8e4b1618b2444a29a1c356f6f6de87e8c1f9605673468d96fd1ef0636b265b618e0449002509b94085063e63fb6dbec0662b0c540e4f4262bb6e223006b2e4a49187e62919b408504087288ebb98a1473c4070dda107adf43c65090d70501a16ad73df3e683e35784d87d07c77c80141e00afa8706b984101905d1484d920001a21e0a03eef9841a080 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x13390ae4f7ea545d8be2f4052048561eb647585d3beeaf9539de679fe643eac87259d187b71139784ebfe020726804abc81428ec2aec33f699183e9ffdbe4aa810dd2b55e082a27bbb07f3492d85e5f7ba77417b6799a60a882c30958b4c5c30297e97248366c64f3f42c603d5590118aa176bfe97ed0d84a16b2bb535642400099961e92b6e8e0e559d8c86d1a35df8786edb7910804480da943db51b850a582c788cc882600ebee722e56205b79183150c48ff68ada10d5dd919d50627003870c2d4f48ef5c7cc34cf616da810ca792c00ad37cf4acafa21a5e7a5849148f870b42b03810c02003d27bd169460c10a5084e85821961241a18d1a568660e008 := by decide
  have hx2 : (0x7aa13a932f81348be9e768ad0b33a49212c7d021c5be50ffff0cfbb5be5700102fada7cf89639f0bf9efd7bf598ff0f02d4d8cf8984da3617e782674629678187220142807ef1641a33ae6e51c608550b978195002ae9307e191a4c5a82050047be0c19c8f092305d6ff3e9e16bcc6402f9fcf0dfda9e536083895c1a15c603c37ed39611487f3a0fc7d23b6bfd39a33ed6651c341b274589e661f9d1801001473e4c216af9fb14d6eefed0c7dd8d874326d8d8c46d780c057b38000a47a2c2462fac2e27b0880a9fa724914dfcd82e85dccaa8218b91880dc5600041d8d44602fa2b911e0ee0640d6d000539c01e00e277528a9c0020200427851128821c00c ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x304a1175b38596d9bbf8d685951bddfa8f2405d416de290201c1f0022f13a8ac253699afd68fbdd78faf4ef1d1bad4adadd05104622cb0f8cdab6834aa5392181e92fbed151c2c3ed5ddf954059882af1854ca67cec4370d660622180448ac240a8743def3e69fbab9501fdec80e1f0c004814825a1e105618323550d09ade200b1b37e5d797f1b13fe5c80406a9a81a7a0ebc0834842838006220789810021c3c7a7168f613b9913908488a8c496241c542c518003068d57408084ee2d8281460b0fdaf7fe934a1c9b0f2690d020b57215cd0b0d652b8adc00001227a4b88402211556ee1f61a40445fcd2e902020942ae54428c1940a60035575ab96008084 := by decide
  have h01 : checkChunk [286, 382, 550, 633, 663, 886, 922, 1083, 1597, 1659, 1747, 1846, 1984, 2070, 2108, 2774, 2802, 3037, 3248, 3270, 3618, 3706, 3708, 3732, 3856, 3998, 4094] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x59d221026beef60fd9fd4a2dbe602f762ba48da8e88ed668c7136c287707427478c2efe7e8fd1ba438ff796efa5d20f64889f510d08d206f2acb70df357ba0a87c6fc490f2719804cde0ecf8347de2081b5b924cabf302000fbbb6482724a01058191566ff897af050ede7430bebd85485c0b071305af8e4b1618b2444a29a1c356f6f6de87e8c1f9605673468d96fd1ef0636b265b618e0449002509b94085063e63fb6dbec0662b0c540e4f4262bb6e223006b2e4a49187e62919b408504087288ebb98a1473c4070dda107adf43c65090d70501a16ad73df3e683e35784d87d07c77c80141e00afa8706b984101905d1484d920001a21e0a03eef9841a080 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_1_0, by rw [hx1]; exact chunk_1_1⟩
  have h23 : checkChunk [286, 382, 550, 633, 663, 886, 922, 1083, 1597, 1659, 1747, 1846, 1984, 2070, 2108, 2774, 2802, 3037, 3248, 3270, 3618, 3706, 3708, 3732, 3856, 3998, 4094] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x7aa13a932f81348be9e768ad0b33a49212c7d021c5be50ffff0cfbb5be5700102fada7cf89639f0bf9efd7bf598ff0f02d4d8cf8984da3617e782674629678187220142807ef1641a33ae6e51c608550b978195002ae9307e191a4c5a82050047be0c19c8f092305d6ff3e9e16bcc6402f9fcf0dfda9e536083895c1a15c603c37ed39611487f3a0fc7d23b6bfd39a33ed6651c341b274589e661f9d1801001473e4c216af9fb14d6eefed0c7dd8d874326d8d8c46d780c057b38000a47a2c2462fac2e27b0880a9fa724914dfcd82e85dccaa8218b91880dc5600041d8d44602fa2b911e0ee0640d6d000539c01e00e277528a9c0020200427851128821c00c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_1_2, by rw [hx2]; exact chunk_1_3⟩
  change checkChunk [286, 382, 550, 633, 663, 886, 922, 1083, 1597, 1659, 1747, 1846, 1984, 2070, 2108, 2774, 2802, 3037, 3248, 3270, 3618, 3706, 3708, 3732, 3856, 3998, 4094] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x59d221026beef60fd9fd4a2dbe602f762ba48da8e88ed668c7136c287707427478c2efe7e8fd1ba438ff796efa5d20f64889f510d08d206f2acb70df357ba0a87c6fc490f2719804cde0ecf8347de2081b5b924cabf302000fbbb6482724a01058191566ff897af050ede7430bebd85485c0b071305af8e4b1618b2444a29a1c356f6f6de87e8c1f9605673468d96fd1ef0636b265b618e0449002509b94085063e63fb6dbec0662b0c540e4f4262bb6e223006b2e4a49187e62919b408504087288ebb98a1473c4070dda107adf43c65090d70501a16ad73df3e683e35784d87d07c77c80141e00afa8706b984101905d1484d920001a21e0a03eef9841a080 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_1_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (286, 0xdc62291788, [0, 3, 4, 41, 5, 12, 73, 6, 13, 34, 31, 80, 54, 48], [0, 3, 4, 61, 33, 5, 12, 22, 54, 80, 68, 19], [0, 3, 4, 41, 5, 22, 56, 68, 54, 80, 58]),
  (382, 0x3b901817e8, [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58]),
  (550, 0x4d73fc1644, [0, 1, 2, 74, 47, 50, 4, 39, 27, 78, 36, 14, 64], [0, 1, 2, 64, 4, 27, 30, 8, 11, 68, 14, 5, 78], [0, 1, 2, 64, 4, 5, 68, 78, 14]),
  (633, 0xf132fa19e4, [0, 1, 2, 47, 72, 81, 3, 34, 33, 41, 8, 18, 14], [0, 1, 2, 47, 72, 3, 25, 18, 33, 41, 61], [0, 1, 2, 47, 72, 81, 3, 18, 26, 75, 33, 25]),
  (663, 0xce40081e94, [0, 2, 8, 16, 12, 17, 29, 14, 72, 41, 79, 58, 61], [0, 2, 8, 19, 12, 17, 34, 40, 18, 61, 24, 41, 14], [0, 2, 8, 16, 12, 18, 41, 61, 33]),
  (886, 0xe1840f16ec, [0, 4, 10, 57, 12, 41, 33, 58, 19, 59, 14, 25], [0, 4, 10, 57, 12, 41, 33, 58, 38, 72, 14, 19], [0, 4, 10, 57, 12, 41, 33, 38, 72, 19, 14, 25]),
  (922, 0x904918159c, [0, 1, 9, 73, 10, 83, 40, 66, 36, 37, 82], [0, 1, 9, 73, 10, 83, 40, 17, 57, 82, 36, 35], [0, 1, 9, 73, 10, 83, 34, 17, 66, 82, 36, 37]),
  (1083, 0x5f35ea1dc2, [0, 5, 9, 59, 14, 64, 68, 78], [0, 5, 9, 59, 14, 64, 68, 78], [0, 5, 9, 59, 14, 64, 68, 78]),
  (1597, 0x8a332e1bc6, [0, 4, 7, 63, 8, 18, 16, 14, 21, 55, 38, 72], [0, 4, 7, 9, 62, 67, 8, 18, 21, 55, 38, 72], [0, 4, 7, 9, 62, 67, 8, 18, 21, 55, 38, 72]),
  (1659, 0x76828c1de6, [0, 5, 7, 33, 9, 14, 68, 64, 78], [0, 5, 7, 41, 42, 75, 9, 14, 37, 64, 78], [0, 5, 7, 33, 9, 14, 68, 64, 78]),
  (1747, 0xb541dc1cb6, [0, 4, 7, 59, 8, 18, 25, 21, 54, 80, 58, 33], [0, 4, 7, 9, 15, 20, 8, 18, 58, 80, 14, 59], [0, 4, 7, 9, 15, 20, 8, 18, 66, 80, 10, 41, 14, 25]),
  (1846, 0x5e22e16ce, [0, 8, 12, 23, 51, 81, 14, 19, 25, 72], [0, 8, 12, 17, 14, 19, 25, 72], [0, 8, 12, 17, 14, 19, 25, 72]),
  (1984, 0x235f8a103e, [0, 1, 2, 72, 6, 9, 39, 41, 7, 14, 32, 45, 19], [0, 1, 2, 72, 6, 9, 61, 62, 32, 15, 7, 39, 76], [0, 1, 2, 72, 6, 14, 19, 15, 7, 45, 33, 39, 76]),
  (2070, 0x1e29ff1681, [0, 1, 4, 33, 14, 46, 16, 54, 65, 82, 31, 41], [0, 1, 4, 33, 16, 21, 45, 81, 82, 14, 31, 48, 58], [0, 1, 4, 61, 41, 16, 23, 21, 29, 31, 65, 82, 14]),
  (2108, 0x44c75a13c1, [0, 5, 6, 14, 78, 7, 9, 20, 67], [0, 5, 6, 14, 78, 7, 9, 20, 67], [0, 5, 6, 14, 78, 7, 9, 20, 67]),
  (2774, 0xe00c8916b5, [0, 1, 2, 47, 64, 81, 5, 14, 68, 78], [0, 1, 2, 47, 5, 41, 53, 78, 14, 68, 64], [0, 1, 2, 47, 64, 81, 5, 14, 68, 78]),
  (2802, 0xb5f0ff14f5, [0, 5, 12, 42, 71, 14, 25, 36, 64, 81, 20, 67], [0, 5, 12, 42, 71, 14, 25, 36, 64, 81, 20, 67], [0, 5, 12, 42, 71, 14, 25, 36, 64, 81, 20, 67]),
  (3037, 0x6fdd891bbd, [0, 6, 7, 16, 9, 33, 67, 57, 14, 60, 41, 38, 69], [0, 6, 7, 16, 9, 33, 67, 14, 48, 10, 69, 38, 41, 18], [0, 6, 7, 37, 9, 10, 18, 14, 48, 16, 38, 60, 49, 33]),
  (3248, 0x1bf7ef10d3, [0, 1, 2, 79, 47, 30, 81, 4, 8, 18, 39], [0, 1, 2, 79, 47, 31, 4, 48, 39, 14, 18, 30, 8], [0, 1, 2, 79, 47, 31, 4, 8, 18, 39, 30]),
  (3270, 0xead85b1633, [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14]),
  (3618, 0x41015b1447, [0, 14, 15, 59, 63, 17, 34, 27, 65, 46, 29, 58], [0, 14, 15, 59, 63, 17, 34, 27, 65, 46, 29, 58], [0, 14, 15, 59, 63, 17, 34, 27, 65, 46, 29, 58]),
  (3706, 0x75a7bf15e7, [0, 4, 5, 54, 9, 73, 39, 37, 12, 66, 36, 21], [0, 4, 5, 51, 68, 64, 9, 21, 37, 73, 12, 36], [0, 4, 5, 51, 68, 64, 9, 21, 47, 12, 36, 22, 66]),
  (3708, 0xa47faf13e7, [0, 7, 9, 14, 20, 67], [0, 7, 9, 14, 20, 67], [0, 7, 9, 14, 20, 67]),
  (3732, 0x4ad54d1297, [0, 4, 5, 80, 9, 59, 63, 73], [0, 4, 5, 17, 68, 78, 9, 59, 63, 73], [0, 4, 5, 17, 68, 78, 9, 10, 59, 63, 73]),
  (3856, 0x44bb7c108f, [0, 2, 3, 34, 68, 32, 7, 39, 45], [0, 2, 3, 34, 68, 32, 7, 39, 45], [0, 2, 3, 34, 68, 32, 7, 39, 45]),
  (3998, 0x9c3bbf179f, [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58]),
  (4094, 0x7bc98e17ff, [0, 1, 2, 50, 4, 9, 15, 62], [0, 1, 2, 50, 4, 9, 15, 62], [0, 1, 2, 50, 4, 9, 15, 62]),
]
private theorem chunk_1_hits_killed :
    ([286, 382, 550, 633, 663, 886, 922, 1083, 1597, 1659, 1747, 1846, 1984, 2070, 2108, 2774, 2802, 3037, 3248, 3270, 3618, 3706, 3708, 3732, 3856, 3998, 4094]).all (fun idx12 =>
      chunk_1_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x52eebb1000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((1 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x52eebb1000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 1 = 17 from rfl, baseQ_eq_1]
  have hseq : evalSliceS ((1 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x59d221026beef60fd9fd4a2dbe602f762ba48da8e88ed668c7136c287707427478c2efe7e8fd1ba438ff796efa5d20f64889f510d08d206f2acb70df357ba0a87c6fc490f2719804cde0ecf8347de2081b5b924cabf302000fbbb6482724a01058191566ff897af050ede7430bebd85485c0b071305af8e4b1618b2444a29a1c356f6f6de87e8c1f9605673468d96fd1ef0636b265b618e0449002509b94085063e63fb6dbec0662b0c540e4f4262bb6e223006b2e4a49187e62919b408504087288ebb98a1473c4070dda107adf43c65090d70501a16ad73df3e683e35784d87d07c77c80141e00afa8706b984101905d1484d920001a21e0a03eef9841a080 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 1 = 17 from rfl, baseS_eq_1]
  have hcc := checkChunk_spec [286, 382, 550, 633, 663, 886, 922, 1083, 1597, 1659, 1747, 1846, 1984, 2070, 2108, 2774, 2802, 3037, 3248, 3270, 3618, 3706, 3708, 3732, 3856, 3998, 4094] S_INNER 0 0x59d221026beef60fd9fd4a2dbe602f762ba48da8e88ed668c7136c287707427478c2efe7e8fd1ba438ff796efa5d20f64889f510d08d206f2acb70df357ba0a87c6fc490f2719804cde0ecf8347de2081b5b924cabf302000fbbb6482724a01058191566ff897af050ede7430bebd85485c0b071305af8e4b1618b2444a29a1c356f6f6de87e8c1f9605673468d96fd1ef0636b265b618e0449002509b94085063e63fb6dbec0662b0c540e4f4262bb6e223006b2e4a49187e62919b408504087288ebb98a1473c4070dda107adf43c65090d70501a16ad73df3e683e35784d87d07c77c80141e00afa8706b984101905d1484d920001a21e0a03eef9841a080 chunk_1 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((1 <<< 12) ||| idx12)) (evalSliceS ((1 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([286, 382, 550, 633, 663, 886, 922, 1083, 1597, 1659, 1747, 1846, 1984, 2070, 2108, 2774, 2802, 3037, 3248, 3270, 3618, 3706, 3708, 3732, 3856, 3998, 4094] : List Nat) := by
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

private theorem baseQ_eq_2 : evalListXor B_OUTER.reverse 18 0 = 0x3bab582000 := by decide
private theorem baseS_eq_2 : evalListXor S_OUTER.reverse 18 0 = 0x2e7c9947f88092b3d97fad679fcb08ca09ad38fe60ace1f51b8a7846c912c060434f1c085d0286c66382029b91a7de65d8dd286c5ae40e94015bd1dd494da26864379f97b10221eb30e5567c3d989356ba0f5703844b21282b06bb0081245c005fec7535067ebfaadce78fea2c7b991e29daa5ce94dbd306a16aabab803c9e8019f561e10f18081166a22bbd2cd12a51c340655960150a24dcd01f30128408c8606a8afecb020853a2554254c41cccbc123804832a9032084deaa99500a1704065adea841c7c14441585ba786f17329344505c22160ac058b1abe4c18216901055004008c104100003d558401a6121125ddfc4ccc180140120552a4400412010 := by decide
private theorem chunk_2_0 : checkChunk [73, 1023, 2338, 3499, 3890] S_INNER_10 0 0x2e7c9947f88092b3d97fad679fcb08ca09ad38fe60ace1f51b8a7846c912c060434f1c085d0286c66382029b91a7de65d8dd286c5ae40e94015bd1dd494da26864379f97b10221eb30e5567c3d989356ba0f5703844b21282b06bb0081245c005fec7535067ebfaadce78fea2c7b991e29daa5ce94dbd306a16aabab803c9e8019f561e10f18081166a22bbd2cd12a51c340655960150a24dcd01f30128408c8606a8afecb020853a2554254c41cccbc123804832a9032084deaa99500a1704065adea841c7c14441585ba786f17329344505c22160ac058b1abe4c18216901055004008c104100003d558401a6121125ddfc4ccc180140120552a4400412010 = true := by decide
private theorem chunk_2_1 : checkChunk [73, 1023, 2338, 3499, 3890] S_INNER_10 1 0x6497b2a1648430e18b60134f01e371a2944eed0bb3cc9808e54773f1585668dc49d4226802eea41a15c29bd51992fa385840f590a0851d0db2889f9d8188486808857052a3f11b94460249cd246094a91b23843448218522ac913ddd2d4ca0202e8bf7777a910315b348aeaaf2c94052060d7e41336c2666b1600b3af1fa209c25036f65cc080a00a53ac00f95ab1878542888921523564442d420d592950ac02ff43980928e008ff5b2e7d2358d7689e5174c176c77da1d6e5121db4603747067e7d5c9189da04c26470105bdd8bb2c38c02610d8e16075adfde5e7e5d05c3058b3ac77c01c0c00915a953d1640e188504fa84dc0161c6161780efd1e606098 = true := by decide
private theorem chunk_2_2 : checkChunk [73, 1023, 2338, 3499, 3890] S_INNER_10 2 0xd0f82d6bcef5037e9658fe72a98832e30ce65774d9c67622395efdb00428204142054203c9c0269a292ac4a32750e63bd19518412248d9a55e887761ea07ad86a784f2f449cafae5e3f5c611585f40e182cdc1f2d16b02fc52ca98d0e20ac147c15a1cf76fee65f5af55637312c870a8385dab25928ced41833b54e65c264a01b7737edf3e177ae0cda6f3ffbdbdfb3c12002284411669c062602fd9111008c7068775ebf71bf7c7c7fefbc4de23f7ec2768964420dfbd0643bb80ee45e586c75dfc3dfed60e729e8fa297cca05f3bd490c21a50f12b20f500e02467ccc50a807a53e65a1fe08407aad28781e21c08c27be68bc21820c20828d45b91021409c = true := by decide
private theorem chunk_2_3 : checkChunk [73, 1023, 2338, 3499, 3890] S_INNER_10 3 0x47e4a93020ebf265bb7a31cfb4b0fa46ad2db0829efc1e9fdd58e46c91062ab81ebb6a40637020b5d4d23504ba402a3e3d848c78e8459e03e63bc936d66590d806caa0ea566f95d128d843d00c7df3f1b9000f28e17c142542bb2f50a24850340d72238d0a115ae0355a7777ef9e5e46ac52013dfe9f3bb4083915df1404dabc2781396930f175bfcf42848d42a1ed9a5648efe331273afc98223d18110002843ff6c420e6fdb7a02b984a3abc73854b3559c1f004ea13c547803040a2fc5c5c7795fc92e9815321db38920118ca7a02359c5b97c1f912224c5803601b0a9c880a16d21aa0e61440e822e505120000162a2e043d20140440c3a061000e000014 = true := by decide
theorem chunk_2 : checkChunk [73, 1023, 2338, 3499, 3890] S_INNER 0 0x2e7c9947f88092b3d97fad679fcb08ca09ad38fe60ace1f51b8a7846c912c060434f1c085d0286c66382029b91a7de65d8dd286c5ae40e94015bd1dd494da26864379f97b10221eb30e5567c3d989356ba0f5703844b21282b06bb0081245c005fec7535067ebfaadce78fea2c7b991e29daa5ce94dbd306a16aabab803c9e8019f561e10f18081166a22bbd2cd12a51c340655960150a24dcd01f30128408c8606a8afecb020853a2554254c41cccbc123804832a9032084deaa99500a1704065adea841c7c14441585ba786f17329344505c22160ac058b1abe4c18216901055004008c104100003d558401a6121125ddfc4ccc180140120552a4400412010 = true := by
  have hx0 : (0x2e7c9947f88092b3d97fad679fcb08ca09ad38fe60ace1f51b8a7846c912c060434f1c085d0286c66382029b91a7de65d8dd286c5ae40e94015bd1dd494da26864379f97b10221eb30e5567c3d989356ba0f5703844b21282b06bb0081245c005fec7535067ebfaadce78fea2c7b991e29daa5ce94dbd306a16aabab803c9e8019f561e10f18081166a22bbd2cd12a51c340655960150a24dcd01f30128408c8606a8afecb020853a2554254c41cccbc123804832a9032084deaa99500a1704065adea841c7c14441585ba786f17329344505c22160ac058b1abe4c18216901055004008c104100003d558401a6121125ddfc4ccc180140120552a4400412010 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0xd0f82d6bcef5037e9658fe72a98832e30ce65774d9c67622395efdb00428204142054203c9c0269a292ac4a32750e63bd19518412248d9a55e887761ea07ad86a784f2f449cafae5e3f5c611585f40e182cdc1f2d16b02fc52ca98d0e20ac147c15a1cf76fee65f5af55637312c870a8385dab25928ced41833b54e65c264a01b7737edf3e177ae0cda6f3ffbdbdfb3c12002284411669c062602fd9111008c7068775ebf71bf7c7c7fefbc4de23f7ec2768964420dfbd0643bb80ee45e586c75dfc3dfed60e729e8fa297cca05f3bd490c21a50f12b20f500e02467ccc50a807a53e65a1fe08407aad28781e21c08c27be68bc21820c20828d45b91021409c := by decide
  have hx1 : (0x2e7c9947f88092b3d97fad679fcb08ca09ad38fe60ace1f51b8a7846c912c060434f1c085d0286c66382029b91a7de65d8dd286c5ae40e94015bd1dd494da26864379f97b10221eb30e5567c3d989356ba0f5703844b21282b06bb0081245c005fec7535067ebfaadce78fea2c7b991e29daa5ce94dbd306a16aabab803c9e8019f561e10f18081166a22bbd2cd12a51c340655960150a24dcd01f30128408c8606a8afecb020853a2554254c41cccbc123804832a9032084deaa99500a1704065adea841c7c14441585ba786f17329344505c22160ac058b1abe4c18216901055004008c104100003d558401a6121125ddfc4ccc180140120552a4400412010 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x6497b2a1648430e18b60134f01e371a2944eed0bb3cc9808e54773f1585668dc49d4226802eea41a15c29bd51992fa385840f590a0851d0db2889f9d8188486808857052a3f11b94460249cd246094a91b23843448218522ac913ddd2d4ca0202e8bf7777a910315b348aeaaf2c94052060d7e41336c2666b1600b3af1fa209c25036f65cc080a00a53ac00f95ab1878542888921523564442d420d592950ac02ff43980928e008ff5b2e7d2358d7689e5174c176c77da1d6e5121db4603747067e7d5c9189da04c26470105bdd8bb2c38c02610d8e16075adfde5e7e5d05c3058b3ac77c01c0c00915a953d1640e188504fa84dc0161c6161780efd1e606098 := by decide
  have hx2 : (0xd0f82d6bcef5037e9658fe72a98832e30ce65774d9c67622395efdb00428204142054203c9c0269a292ac4a32750e63bd19518412248d9a55e887761ea07ad86a784f2f449cafae5e3f5c611585f40e182cdc1f2d16b02fc52ca98d0e20ac147c15a1cf76fee65f5af55637312c870a8385dab25928ced41833b54e65c264a01b7737edf3e177ae0cda6f3ffbdbdfb3c12002284411669c062602fd9111008c7068775ebf71bf7c7c7fefbc4de23f7ec2768964420dfbd0643bb80ee45e586c75dfc3dfed60e729e8fa297cca05f3bd490c21a50f12b20f500e02467ccc50a807a53e65a1fe08407aad28781e21c08c27be68bc21820c20828d45b91021409c ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x47e4a93020ebf265bb7a31cfb4b0fa46ad2db0829efc1e9fdd58e46c91062ab81ebb6a40637020b5d4d23504ba402a3e3d848c78e8459e03e63bc936d66590d806caa0ea566f95d128d843d00c7df3f1b9000f28e17c142542bb2f50a24850340d72238d0a115ae0355a7777ef9e5e46ac52013dfe9f3bb4083915df1404dabc2781396930f175bfcf42848d42a1ed9a5648efe331273afc98223d18110002843ff6c420e6fdb7a02b984a3abc73854b3559c1f004ea13c547803040a2fc5c5c7795fc92e9815321db38920118ca7a02359c5b97c1f912224c5803601b0a9c880a16d21aa0e61440e822e505120000162a2e043d20140440c3a061000e000014 := by decide
  have h01 : checkChunk [73, 1023, 2338, 3499, 3890] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x2e7c9947f88092b3d97fad679fcb08ca09ad38fe60ace1f51b8a7846c912c060434f1c085d0286c66382029b91a7de65d8dd286c5ae40e94015bd1dd494da26864379f97b10221eb30e5567c3d989356ba0f5703844b21282b06bb0081245c005fec7535067ebfaadce78fea2c7b991e29daa5ce94dbd306a16aabab803c9e8019f561e10f18081166a22bbd2cd12a51c340655960150a24dcd01f30128408c8606a8afecb020853a2554254c41cccbc123804832a9032084deaa99500a1704065adea841c7c14441585ba786f17329344505c22160ac058b1abe4c18216901055004008c104100003d558401a6121125ddfc4ccc180140120552a4400412010 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_2_0, by rw [hx1]; exact chunk_2_1⟩
  have h23 : checkChunk [73, 1023, 2338, 3499, 3890] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0xd0f82d6bcef5037e9658fe72a98832e30ce65774d9c67622395efdb00428204142054203c9c0269a292ac4a32750e63bd19518412248d9a55e887761ea07ad86a784f2f449cafae5e3f5c611585f40e182cdc1f2d16b02fc52ca98d0e20ac147c15a1cf76fee65f5af55637312c870a8385dab25928ced41833b54e65c264a01b7737edf3e177ae0cda6f3ffbdbdfb3c12002284411669c062602fd9111008c7068775ebf71bf7c7c7fefbc4de23f7ec2768964420dfbd0643bb80ee45e586c75dfc3dfed60e729e8fa297cca05f3bd490c21a50f12b20f500e02467ccc50a807a53e65a1fe08407aad28781e21c08c27be68bc21820c20828d45b91021409c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_2_2, by rw [hx2]; exact chunk_2_3⟩
  change checkChunk [73, 1023, 2338, 3499, 3890] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x2e7c9947f88092b3d97fad679fcb08ca09ad38fe60ace1f51b8a7846c912c060434f1c085d0286c66382029b91a7de65d8dd286c5ae40e94015bd1dd494da26864379f97b10221eb30e5567c3d989356ba0f5703844b21282b06bb0081245c005fec7535067ebfaadce78fea2c7b991e29daa5ce94dbd306a16aabab803c9e8019f561e10f18081166a22bbd2cd12a51c340655960150a24dcd01f30128408c8606a8afecb020853a2554254c41cccbc123804832a9032084deaa99500a1704065adea841c7c14441585ba786f17329344505c22160ac058b1abe4c18216901055004008c104100003d558401a6121125ddfc4ccc180140120552a4400412010 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_2_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (73, 0x9137db2920, [0, 2, 4, 62, 23, 67, 5, 42, 52, 84, 79], [0, 2, 4, 62, 23, 67, 5, 17, 84, 52, 42], [0, 2, 4, 62, 23, 67, 5, 42, 52, 84, 79]),
  (1023, 0xd8a6cd2ffc, [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14]),
  (2338, 0xa30e2b2449, [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78]),
  (3499, 0x3a66992d5b, [0, 1, 4, 8, 30, 6, 48, 63, 71], [0, 1, 4, 8, 30, 6, 48, 63, 71], [0, 1, 4, 8, 30, 6, 48, 63, 71]),
  (3890, 0xa9daf924cf, [0, 1, 2, 50, 4, 15, 21, 38, 24, 78, 11], [0, 1, 2, 50, 4, 15, 21, 38, 24, 78, 11], [0, 1, 2, 50, 4, 15, 21, 38, 24, 78, 11]),
]
private theorem chunk_2_hits_killed :
    ([73, 1023, 2338, 3499, 3890]).all (fun idx12 =>
      chunk_2_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x3bab582000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((2 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x3bab582000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 2 = 18 from rfl, baseQ_eq_2]
  have hseq : evalSliceS ((2 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x2e7c9947f88092b3d97fad679fcb08ca09ad38fe60ace1f51b8a7846c912c060434f1c085d0286c66382029b91a7de65d8dd286c5ae40e94015bd1dd494da26864379f97b10221eb30e5567c3d989356ba0f5703844b21282b06bb0081245c005fec7535067ebfaadce78fea2c7b991e29daa5ce94dbd306a16aabab803c9e8019f561e10f18081166a22bbd2cd12a51c340655960150a24dcd01f30128408c8606a8afecb020853a2554254c41cccbc123804832a9032084deaa99500a1704065adea841c7c14441585ba786f17329344505c22160ac058b1abe4c18216901055004008c104100003d558401a6121125ddfc4ccc180140120552a4400412010 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 2 = 18 from rfl, baseS_eq_2]
  have hcc := checkChunk_spec [73, 1023, 2338, 3499, 3890] S_INNER 0 0x2e7c9947f88092b3d97fad679fcb08ca09ad38fe60ace1f51b8a7846c912c060434f1c085d0286c66382029b91a7de65d8dd286c5ae40e94015bd1dd494da26864379f97b10221eb30e5567c3d989356ba0f5703844b21282b06bb0081245c005fec7535067ebfaadce78fea2c7b991e29daa5ce94dbd306a16aabab803c9e8019f561e10f18081166a22bbd2cd12a51c340655960150a24dcd01f30128408c8606a8afecb020853a2554254c41cccbc123804832a9032084deaa99500a1704065adea841c7c14441585ba786f17329344505c22160ac058b1abe4c18216901055004008c104100003d558401a6121125ddfc4ccc180140120552a4400412010 chunk_2 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((2 <<< 12) ||| idx12)) (evalSliceS ((2 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([73, 1023, 2338, 3499, 3890] : List Nat) := by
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

private theorem baseQ_eq_3 : evalListXor B_OUTER.reverse 19 0 = 0xa6d12b3000 := by decide
private theorem baseS_eq_3 : evalListXor S_OUTER.reverse 19 0 = 0x160a181253709c9fa8f857172041079eb40985d84ff73607988de0bdc32320782a31d0ad8c8191a44a0dc8f466e80680ca9c915830458bf15d112ad72ea2527806178a2cf19c1540fb57eb883b85d352bb039900055a922feead89818b00dc00704db064e7ef86ce1a4058191b6597048a1f626fe9a4b414ad7b90b365eaceb02c985490ffe567bf3adf418bc30a95a22f06b5eb05a27c7c52b619ed8b8508d8168bc0e970fabfbb5c324f70c5b62402567e0e94794d924c3ccb118d8497704015572c4067f3a4638747e168f0a4e2391e98cd238f32f15935e7e0c1a78798782df46b0b21781840550dd8281421c10a25a7e868218618012a8d226c0601e018 := by decide
private theorem chunk_3_0 : checkChunk [41, 516, 630, 746, 927, 1565, 2260, 2804, 3164, 3250, 3263, 3890, 4053] S_INNER_10 0 0x160a181253709c9fa8f857172041079eb40985d84ff73607988de0bdc32320782a31d0ad8c8191a44a0dc8f466e80680ca9c915830458bf15d112ad72ea2527806178a2cf19c1540fb57eb883b85d352bb039900055a922feead89818b00dc00704db064e7ef86ce1a4058191b6597048a1f626fe9a4b414ad7b90b365eaceb02c985490ffe567bf3adf418bc30a95a22f06b5eb05a27c7c52b619ed8b8508d8168bc0e970fabfbb5c324f70c5b62402567e0e94794d924c3ccb118d8497704015572c4067f3a4638747e168f0a4e2391e98cd238f32f15935e7e0c1a78798782df46b0b21781840550dd8281421c10a25a7e868218618012a8d226c0601e018 = true := by decide
private theorem chunk_3_1 : checkChunk [41, 516, 630, 746, 927, 1565, 2260, 2804, 3164, 3250, 3263, 3890, 4053] S_INNER_10 1 0x5ce133f4cf743ecdfae7e93fbe697ef629ea502d9c974ffa6640eb0a526788c420aaeecdd36db3783c4d51baeedd22dd4a014ca4ca249868eec26497e667b8786aa565e9e36f2f3f8db0f439227dd4ad1a2f4a37c9303625693a0f5c27682020012a32269b003a7175ef7959c5d74e48a5c8b9e04e134174bd713022142c70ac106e5a143cf565aef947aa397a70a78bb86e58207094201cccb226080b940ad0591573972976b7670bd5eaf634279e37a15146003faa7a591f7099c3c2357470171d130d6312106bb4855a15226b6b866208b71141d9517429b1e1e7c04154582047877420600440c782155518000190283784e9201010616ba006d51820a090 = true := by decide
private theorem chunk_3_2 : checkChunk [41, 516, 630, 746, 927, 1565, 2260, 2804, 3164, 3250, 3263, 3890, 4053] S_INNER_10 2 0x35790383171f5e1b98e2759795128c7a8d6ad85162c7b090a09277200a73621c7d5e9885ed1f150b8b1d6625c53ad686af58e8b0788508ff09a27c7c794f8ac808585a9404029b05958de1951398b40a1920121cac07032800879b0c04042c1453b4649e976fdf3b9c5281c40632891020401d132457a9c614228e56801434902e1a029c031c180050a70509140060402d66d29a21a610c4884004200810009c06893d49048908948218e2984c48d7c08630837311d05b94151a00166068586c0525051b96ef570e7a38726c55b6231713c4b0a4962a830ed4420646595d58c07f511566418200002c75a810106120945fc64418c184002088554d9116618094 = true := by decide
private theorem chunk_3_3 : checkChunk [41, 516, 630, 746, 927, 1565, 2260, 2804, 3164, 3250, 3263, 3890, 4053] S_INNER_10 3 0x7f9228658b1bfc49cafdcbbf0b3af51210890da4b1a7c96d5e5f7c979b37caa077c5a6e5b2f337d7fd5dff6b4d0ff2db2fc5354c82e41b66ba71323cb18a60c864eab55116f1a17ae36afe240a60b3f5b80cc12b606da72287101dd1a86cd03422d3e6dceb806384f3fda084d880505c0f97c69c83e05ca604282ec7f1d28a8c12ec0c18c00c1a11933feebbad7a5269ba0e3f5154904ca416443bc58801029449178e375d050048d5ff471ebdd96df5711fcbe75737b38136a1885826ca5c5c076f3a56920ee30649fac9118779aaa86f54ca9658c12323c81407603e9b94e072e2f919409a1c00befa656d1c40e00e52562899c0120840c97869280840c01c = true := by decide
theorem chunk_3 : checkChunk [41, 516, 630, 746, 927, 1565, 2260, 2804, 3164, 3250, 3263, 3890, 4053] S_INNER 0 0x160a181253709c9fa8f857172041079eb40985d84ff73607988de0bdc32320782a31d0ad8c8191a44a0dc8f466e80680ca9c915830458bf15d112ad72ea2527806178a2cf19c1540fb57eb883b85d352bb039900055a922feead89818b00dc00704db064e7ef86ce1a4058191b6597048a1f626fe9a4b414ad7b90b365eaceb02c985490ffe567bf3adf418bc30a95a22f06b5eb05a27c7c52b619ed8b8508d8168bc0e970fabfbb5c324f70c5b62402567e0e94794d924c3ccb118d8497704015572c4067f3a4638747e168f0a4e2391e98cd238f32f15935e7e0c1a78798782df46b0b21781840550dd8281421c10a25a7e868218618012a8d226c0601e018 = true := by
  have hx0 : (0x160a181253709c9fa8f857172041079eb40985d84ff73607988de0bdc32320782a31d0ad8c8191a44a0dc8f466e80680ca9c915830458bf15d112ad72ea2527806178a2cf19c1540fb57eb883b85d352bb039900055a922feead89818b00dc00704db064e7ef86ce1a4058191b6597048a1f626fe9a4b414ad7b90b365eaceb02c985490ffe567bf3adf418bc30a95a22f06b5eb05a27c7c52b619ed8b8508d8168bc0e970fabfbb5c324f70c5b62402567e0e94794d924c3ccb118d8497704015572c4067f3a4638747e168f0a4e2391e98cd238f32f15935e7e0c1a78798782df46b0b21781840550dd8281421c10a25a7e868218618012a8d226c0601e018 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x35790383171f5e1b98e2759795128c7a8d6ad85162c7b090a09277200a73621c7d5e9885ed1f150b8b1d6625c53ad686af58e8b0788508ff09a27c7c794f8ac808585a9404029b05958de1951398b40a1920121cac07032800879b0c04042c1453b4649e976fdf3b9c5281c40632891020401d132457a9c614228e56801434902e1a029c031c180050a70509140060402d66d29a21a610c4884004200810009c06893d49048908948218e2984c48d7c08630837311d05b94151a00166068586c0525051b96ef570e7a38726c55b6231713c4b0a4962a830ed4420646595d58c07f511566418200002c75a810106120945fc64418c184002088554d9116618094 := by decide
  have hx1 : (0x160a181253709c9fa8f857172041079eb40985d84ff73607988de0bdc32320782a31d0ad8c8191a44a0dc8f466e80680ca9c915830458bf15d112ad72ea2527806178a2cf19c1540fb57eb883b85d352bb039900055a922feead89818b00dc00704db064e7ef86ce1a4058191b6597048a1f626fe9a4b414ad7b90b365eaceb02c985490ffe567bf3adf418bc30a95a22f06b5eb05a27c7c52b619ed8b8508d8168bc0e970fabfbb5c324f70c5b62402567e0e94794d924c3ccb118d8497704015572c4067f3a4638747e168f0a4e2391e98cd238f32f15935e7e0c1a78798782df46b0b21781840550dd8281421c10a25a7e868218618012a8d226c0601e018 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x5ce133f4cf743ecdfae7e93fbe697ef629ea502d9c974ffa6640eb0a526788c420aaeecdd36db3783c4d51baeedd22dd4a014ca4ca249868eec26497e667b8786aa565e9e36f2f3f8db0f439227dd4ad1a2f4a37c9303625693a0f5c27682020012a32269b003a7175ef7959c5d74e48a5c8b9e04e134174bd713022142c70ac106e5a143cf565aef947aa397a70a78bb86e58207094201cccb226080b940ad0591573972976b7670bd5eaf634279e37a15146003faa7a591f7099c3c2357470171d130d6312106bb4855a15226b6b866208b71141d9517429b1e1e7c04154582047877420600440c782155518000190283784e9201010616ba006d51820a090 := by decide
  have hx2 : (0x35790383171f5e1b98e2759795128c7a8d6ad85162c7b090a09277200a73621c7d5e9885ed1f150b8b1d6625c53ad686af58e8b0788508ff09a27c7c794f8ac808585a9404029b05958de1951398b40a1920121cac07032800879b0c04042c1453b4649e976fdf3b9c5281c40632891020401d132457a9c614228e56801434902e1a029c031c180050a70509140060402d66d29a21a610c4884004200810009c06893d49048908948218e2984c48d7c08630837311d05b94151a00166068586c0525051b96ef570e7a38726c55b6231713c4b0a4962a830ed4420646595d58c07f511566418200002c75a810106120945fc64418c184002088554d9116618094 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x7f9228658b1bfc49cafdcbbf0b3af51210890da4b1a7c96d5e5f7c979b37caa077c5a6e5b2f337d7fd5dff6b4d0ff2db2fc5354c82e41b66ba71323cb18a60c864eab55116f1a17ae36afe240a60b3f5b80cc12b606da72287101dd1a86cd03422d3e6dceb806384f3fda084d880505c0f97c69c83e05ca604282ec7f1d28a8c12ec0c18c00c1a11933feebbad7a5269ba0e3f5154904ca416443bc58801029449178e375d050048d5ff471ebdd96df5711fcbe75737b38136a1885826ca5c5c076f3a56920ee30649fac9118779aaa86f54ca9658c12323c81407603e9b94e072e2f919409a1c00befa656d1c40e00e52562899c0120840c97869280840c01c := by decide
  have h01 : checkChunk [41, 516, 630, 746, 927, 1565, 2260, 2804, 3164, 3250, 3263, 3890, 4053] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x160a181253709c9fa8f857172041079eb40985d84ff73607988de0bdc32320782a31d0ad8c8191a44a0dc8f466e80680ca9c915830458bf15d112ad72ea2527806178a2cf19c1540fb57eb883b85d352bb039900055a922feead89818b00dc00704db064e7ef86ce1a4058191b6597048a1f626fe9a4b414ad7b90b365eaceb02c985490ffe567bf3adf418bc30a95a22f06b5eb05a27c7c52b619ed8b8508d8168bc0e970fabfbb5c324f70c5b62402567e0e94794d924c3ccb118d8497704015572c4067f3a4638747e168f0a4e2391e98cd238f32f15935e7e0c1a78798782df46b0b21781840550dd8281421c10a25a7e868218618012a8d226c0601e018 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_3_0, by rw [hx1]; exact chunk_3_1⟩
  have h23 : checkChunk [41, 516, 630, 746, 927, 1565, 2260, 2804, 3164, 3250, 3263, 3890, 4053] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x35790383171f5e1b98e2759795128c7a8d6ad85162c7b090a09277200a73621c7d5e9885ed1f150b8b1d6625c53ad686af58e8b0788508ff09a27c7c794f8ac808585a9404029b05958de1951398b40a1920121cac07032800879b0c04042c1453b4649e976fdf3b9c5281c40632891020401d132457a9c614228e56801434902e1a029c031c180050a70509140060402d66d29a21a610c4884004200810009c06893d49048908948218e2984c48d7c08630837311d05b94151a00166068586c0525051b96ef570e7a38726c55b6231713c4b0a4962a830ed4420646595d58c07f511566418200002c75a810106120945fc64418c184002088554d9116618094 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_3_2, by rw [hx2]; exact chunk_3_3⟩
  change checkChunk [41, 516, 630, 746, 927, 1565, 2260, 2804, 3164, 3250, 3263, 3890, 4053] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x160a181253709c9fa8f857172041079eb40985d84ff73607988de0bdc32320782a31d0ad8c8191a44a0dc8f466e80680ca9c915830458bf15d112ad72ea2527806178a2cf19c1540fb57eb883b85d352bb039900055a922feead89818b00dc00704db064e7ef86ce1a4058191b6597048a1f626fe9a4b414ad7b90b365eaceb02c985490ffe567bf3adf418bc30a95a22f06b5eb05a27c7c52b619ed8b8508d8168bc0e970fabfbb5c324f70c5b62402567e0e94794d924c3ccb118d8497704015572c4067f3a4638747e168f0a4e2391e98cd238f32f15935e7e0c1a78798782df46b0b21781840550dd8281421c10a25a7e868218618012a8d226c0601e018 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_3_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (41, 0xebbf993940, [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14]),
  (516, 0x3d680a3204, [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14]),
  (630, 0x53204b36e4, [0, 5, 8, 72, 74, 12, 25, 42, 16, 66, 17, 69, 15], [0, 5, 8, 72, 74, 12, 25, 42, 69, 80, 46], [0, 5, 8, 72, 74, 12, 25, 42, 69, 80, 46]),
  (746, 0x21af83574, [0, 4, 5, 51, 7, 28, 67, 80, 19, 72, 14, 12, 25], [0, 4, 5, 68, 14, 34, 7, 32, 19, 72, 12, 25], [0, 4, 5, 51, 7, 8, 18, 61, 25, 13, 14, 19, 22, 32]),
  (927, 0xa22e8f3f9c, [0, 2, 4, 15, 20, 77, 5, 38, 46, 66], [0, 2, 4, 15, 20, 77, 5, 38, 46, 66], [0, 2, 4, 15, 20, 77, 5, 38, 46, 66]),
  (1565, 0xb4973d3b86, [0, 5, 7, 24, 58, 9, 14, 47, 49, 82, 26, 65, 22], [0, 5, 7, 24, 58, 9, 14, 49, 40, 47, 65, 10, 26, 63], [0, 5, 7, 24, 58, 9, 14, 49, 40, 64, 65, 82, 48]),
  (2260, 0x5e522832b1, [0, 5, 7, 75, 58, 14, 20, 49, 40, 78, 64, 37], [0, 5, 7, 75, 58, 14, 20, 49, 40, 78, 64, 37], [0, 5, 7, 75, 58, 14, 20, 49, 40, 78, 64, 37]),
  (2804, 0x90177f32f5, [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78]),
  (3164, 0x9e056833a3, [0, 5, 7, 42, 71, 13, 9, 20, 37, 39, 44, 50], [0, 5, 7, 41, 9, 20, 73, 39, 82, 37, 21, 50, 44], [0, 5, 7, 41, 9, 20, 73, 39, 30, 50, 40, 44, 78]),
  (3250, 0xa1779a34d3, [0, 5, 7, 24, 58, 9, 67, 73, 22, 56, 39], [0, 5, 7, 24, 58, 9, 67, 73, 22, 56, 39], [0, 5, 7, 24, 58, 9, 67, 73, 22, 56, 39]),
  (3263, 0xb9e55e3fd3, [0, 5, 8, 20, 83, 9, 59, 25, 46, 66, 23, 38], [0, 5, 8, 20, 83, 9, 59, 25, 46, 66, 23, 38], [0, 5, 8, 20, 83, 9, 59, 25, 46, 66, 23, 38]),
  (3890, 0x34a08a34cf, [0, 3, 4, 8, 39, 5, 22, 56, 73], [0, 3, 4, 8, 39, 5, 22, 56, 73], [0, 3, 4, 8, 39, 5, 22, 56, 73]),
  (4053, 0x8c27493abf, [0, 1, 2, 47, 79, 4, 9, 24, 75, 58, 7, 41], [0, 1, 2, 47, 79, 4, 9, 24, 75, 58, 7, 41], [0, 1, 2, 47, 79, 4, 9, 24, 75, 58, 7, 41]),
]
private theorem chunk_3_hits_killed :
    ([41, 516, 630, 746, 927, 1565, 2260, 2804, 3164, 3250, 3263, 3890, 4053]).all (fun idx12 =>
      chunk_3_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0xa6d12b3000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((3 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xa6d12b3000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 3 = 19 from rfl, baseQ_eq_3]
  have hseq : evalSliceS ((3 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x160a181253709c9fa8f857172041079eb40985d84ff73607988de0bdc32320782a31d0ad8c8191a44a0dc8f466e80680ca9c915830458bf15d112ad72ea2527806178a2cf19c1540fb57eb883b85d352bb039900055a922feead89818b00dc00704db064e7ef86ce1a4058191b6597048a1f626fe9a4b414ad7b90b365eaceb02c985490ffe567bf3adf418bc30a95a22f06b5eb05a27c7c52b619ed8b8508d8168bc0e970fabfbb5c324f70c5b62402567e0e94794d924c3ccb118d8497704015572c4067f3a4638747e168f0a4e2391e98cd238f32f15935e7e0c1a78798782df46b0b21781840550dd8281421c10a25a7e868218618012a8d226c0601e018 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 3 = 19 from rfl, baseS_eq_3]
  have hcc := checkChunk_spec [41, 516, 630, 746, 927, 1565, 2260, 2804, 3164, 3250, 3263, 3890, 4053] S_INNER 0 0x160a181253709c9fa8f857172041079eb40985d84ff73607988de0bdc32320782a31d0ad8c8191a44a0dc8f466e80680ca9c915830458bf15d112ad72ea2527806178a2cf19c1540fb57eb883b85d352bb039900055a922feead89818b00dc00704db064e7ef86ce1a4058191b6597048a1f626fe9a4b414ad7b90b365eaceb02c985490ffe567bf3adf418bc30a95a22f06b5eb05a27c7c52b619ed8b8508d8168bc0e970fabfbb5c324f70c5b62402567e0e94794d924c3ccb118d8497704015572c4067f3a4638747e168f0a4e2391e98cd238f32f15935e7e0c1a78798782df46b0b21781840550dd8281421c10a25a7e868218618012a8d226c0601e018 chunk_3 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((3 <<< 12) ||| idx12)) (evalSliceS ((3 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([41, 516, 630, 746, 927, 1565, 2260, 2804, 3164, 3250, 3263, 3890, 4053] : List Nat) := by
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

private theorem baseQ_eq_4 : evalListXor B_OUTER.reverse 20 0 = 0x7a8a94000 := by decide
private theorem baseS_eq_4 : evalListXor S_OUTER.reverse 20 0 = 0x41f8fa5f5601bd59e4c7cbfb1a6b34a21b813834f4b671f7ea28897660078ce026aaf75cd2e5bae0212d55fea81d0a731b34ac4c028d8a1510d030a9ef425a50663d65e9a77e37aa0fb89439e19d52ad93865b678939274d4b2a2f448b6004040d22b939056c36eb61b75d7b6557bc0e19d0b889aeba706435493aeb042cba841a7450101e9569b1fa472a193af163cbbd2821f151b528445cb403280b9508dc4f9703deef91b17f8b5dca36b4468c9d553cc7897e0b32cd0964a9956269fc74070f026751f380edffb79ad547eea6f1291476a1d1d949f83dbbe0c1f14c58702755fd2640f6124083d8d5579821201c0ff76c08e010160169f073569601a09c := by decide
private theorem chunk_4_0 : checkChunk [144, 181, 470, 664, 691, 757, 790, 1250, 1543, 1567, 1711, 1876, 2394, 2525, 2586, 2738, 2935, 3007, 3614, 4027] S_INNER_10 0 0x41f8fa5f5601bd59e4c7cbfb1a6b34a21b813834f4b671f7ea28897660078ce026aaf75cd2e5bae0212d55fea81d0a731b34ac4c028d8a1510d030a9ef425a50663d65e9a77e37aa0fb89439e19d52ad93865b678939274d4b2a2f448b6004040d22b939056c36eb61b75d7b6557bc0e19d0b889aeba706435493aeb042cba841a7450101e9569b1fa472a193af163cbbd2821f151b528445cb403280b9508dc4f9703deef91b17f8b5dca36b4468c9d553cc7897e0b32cd0964a9956269fc74070f026751f380edffb79ad547eea6f1291476a1d1d949f83dbbe0c1f14c58702755fd2640f6124083d8d5579821201c0ff76c08e010160169f073569601a09c = true := by decide
private theorem chunk_4_1 : checkChunk [144, 181, 470, 664, 691, 757, 790, 1250, 1543, 1567, 1711, 1876, 2394, 2525, 2586, 2738, 2935, 3007, 3614, 4027] S_INNER_10 1 0xb13d1b9ca051f0bb6d875d384434dca8662edc127d6080a14e582c1f143245c2c31c93c8d09983c576dccb020282e2e9ba971b0f8ec998ca3037ee92787b0500a8f8a2cb58d0dd5795f8b88f865555232aa885045538347ccbda9992708f8247c453b7b79838a540e187c3bbbe5654236076306090d850425439a7a75ea049826825e94dd856ba039dfc1ab838b51e22a40cc3a24837424c2b03ccd8b840ad40009b0a0b61db9a3dcba6fb045d736a8a2138f1d38ecdad82adf21db24cbf84405453d2a551234e5cc7521a895212f4e55840c931f32e9d521ede1e7968a94502ae6115941ee0e401157182a9400e08602670089e1861e6128dd57ef8820e014 = true := by decide
private theorem chunk_4_2 : checkChunk [144, 181, 470, 664, 691, 757, 790, 1250, 1543, 1567, 1711, 1876, 2394, 2525, 2586, 2738, 2935, 3007, 3614, 4027] S_INNER_10 2 0x628be1ce126e7fddd4dde97baf38bf4622e265bdd986f760d2371eeba957ce8471c5bf74b37b3e4fe03dfb2f0bcfda757ef0d5a44a4d091b44636602b8af82e06872b55152e0b9ef61629e24c98035f531a5d07b2064b64aa5003dc90464f4102edb6dc375ec6f1ee7a584a67800a21ab38fc7f563496db68c10240ee1d240a418f6061ce26c160e903f6e9bedfb9629bf48468075b144fc86421ee5880000985f95fe7e9be20650557767de3db87f5f85724a6e1696fb1520b5b80e8696d458177d2b3ca0ef738002c809d1e2fc67df24480b26c8c13bafdc1e06460f9698c875f0834b200c0a00faa0a56f9c61c1827596c07800120e20cb281cab8661c010 = true := by decide
private theorem chunk_4_3 : checkChunk [144, 181, 470, 664, 691, 757, 790, 1250, 1543, 1567, 1711, 1876, 2394, 2525, 2586, 2738, 2935, 3007, 3614, 4027] S_INNER_10 3 0x2860ca288e6add8f86c257533110c62ebf01b0480ae68e9d2cfa155c381366387b5e8114ec971c93967d626183fafe28fe6d0858b02c1a82f7b02842706a68e004c05a944013839017858195d078320a9089034cec0e12402297bb14a80c08305fbcef810903d3a1880aa5e6a6b27b569c581c7ac4fe98d69c1a849f9014feb824000898217c141f53a785295481a4002820ab4b0087189c1846210008110290100b4d00c26e0e8c0290c258cc29c56a725d02fa50711300030e3040c034d06815371471a40ec788310ab2ac3033ee6058d87114062a9b82c0480760685054e878436f3421141600682f6812904001187806acf9018406408a05381298408098 = true := by decide
theorem chunk_4 : checkChunk [144, 181, 470, 664, 691, 757, 790, 1250, 1543, 1567, 1711, 1876, 2394, 2525, 2586, 2738, 2935, 3007, 3614, 4027] S_INNER 0 0x41f8fa5f5601bd59e4c7cbfb1a6b34a21b813834f4b671f7ea28897660078ce026aaf75cd2e5bae0212d55fea81d0a731b34ac4c028d8a1510d030a9ef425a50663d65e9a77e37aa0fb89439e19d52ad93865b678939274d4b2a2f448b6004040d22b939056c36eb61b75d7b6557bc0e19d0b889aeba706435493aeb042cba841a7450101e9569b1fa472a193af163cbbd2821f151b528445cb403280b9508dc4f9703deef91b17f8b5dca36b4468c9d553cc7897e0b32cd0964a9956269fc74070f026751f380edffb79ad547eea6f1291476a1d1d949f83dbbe0c1f14c58702755fd2640f6124083d8d5579821201c0ff76c08e010160169f073569601a09c = true := by
  have hx0 : (0x41f8fa5f5601bd59e4c7cbfb1a6b34a21b813834f4b671f7ea28897660078ce026aaf75cd2e5bae0212d55fea81d0a731b34ac4c028d8a1510d030a9ef425a50663d65e9a77e37aa0fb89439e19d52ad93865b678939274d4b2a2f448b6004040d22b939056c36eb61b75d7b6557bc0e19d0b889aeba706435493aeb042cba841a7450101e9569b1fa472a193af163cbbd2821f151b528445cb403280b9508dc4f9703deef91b17f8b5dca36b4468c9d553cc7897e0b32cd0964a9956269fc74070f026751f380edffb79ad547eea6f1291476a1d1d949f83dbbe0c1f14c58702755fd2640f6124083d8d5579821201c0ff76c08e010160169f073569601a09c ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x628be1ce126e7fddd4dde97baf38bf4622e265bdd986f760d2371eeba957ce8471c5bf74b37b3e4fe03dfb2f0bcfda757ef0d5a44a4d091b44636602b8af82e06872b55152e0b9ef61629e24c98035f531a5d07b2064b64aa5003dc90464f4102edb6dc375ec6f1ee7a584a67800a21ab38fc7f563496db68c10240ee1d240a418f6061ce26c160e903f6e9bedfb9629bf48468075b144fc86421ee5880000985f95fe7e9be20650557767de3db87f5f85724a6e1696fb1520b5b80e8696d458177d2b3ca0ef738002c809d1e2fc67df24480b26c8c13bafdc1e06460f9698c875f0834b200c0a00faa0a56f9c61c1827596c07800120e20cb281cab8661c010 := by decide
  have hx1 : (0x41f8fa5f5601bd59e4c7cbfb1a6b34a21b813834f4b671f7ea28897660078ce026aaf75cd2e5bae0212d55fea81d0a731b34ac4c028d8a1510d030a9ef425a50663d65e9a77e37aa0fb89439e19d52ad93865b678939274d4b2a2f448b6004040d22b939056c36eb61b75d7b6557bc0e19d0b889aeba706435493aeb042cba841a7450101e9569b1fa472a193af163cbbd2821f151b528445cb403280b9508dc4f9703deef91b17f8b5dca36b4468c9d553cc7897e0b32cd0964a9956269fc74070f026751f380edffb79ad547eea6f1291476a1d1d949f83dbbe0c1f14c58702755fd2640f6124083d8d5579821201c0ff76c08e010160169f073569601a09c ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0xb13d1b9ca051f0bb6d875d384434dca8662edc127d6080a14e582c1f143245c2c31c93c8d09983c576dccb020282e2e9ba971b0f8ec998ca3037ee92787b0500a8f8a2cb58d0dd5795f8b88f865555232aa885045538347ccbda9992708f8247c453b7b79838a540e187c3bbbe5654236076306090d850425439a7a75ea049826825e94dd856ba039dfc1ab838b51e22a40cc3a24837424c2b03ccd8b840ad40009b0a0b61db9a3dcba6fb045d736a8a2138f1d38ecdad82adf21db24cbf84405453d2a551234e5cc7521a895212f4e55840c931f32e9d521ede1e7968a94502ae6115941ee0e401157182a9400e08602670089e1861e6128dd57ef8820e014 := by decide
  have hx2 : (0x628be1ce126e7fddd4dde97baf38bf4622e265bdd986f760d2371eeba957ce8471c5bf74b37b3e4fe03dfb2f0bcfda757ef0d5a44a4d091b44636602b8af82e06872b55152e0b9ef61629e24c98035f531a5d07b2064b64aa5003dc90464f4102edb6dc375ec6f1ee7a584a67800a21ab38fc7f563496db68c10240ee1d240a418f6061ce26c160e903f6e9bedfb9629bf48468075b144fc86421ee5880000985f95fe7e9be20650557767de3db87f5f85724a6e1696fb1520b5b80e8696d458177d2b3ca0ef738002c809d1e2fc67df24480b26c8c13bafdc1e06460f9698c875f0834b200c0a00faa0a56f9c61c1827596c07800120e20cb281cab8661c010 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x2860ca288e6add8f86c257533110c62ebf01b0480ae68e9d2cfa155c381366387b5e8114ec971c93967d626183fafe28fe6d0858b02c1a82f7b02842706a68e004c05a944013839017858195d078320a9089034cec0e12402297bb14a80c08305fbcef810903d3a1880aa5e6a6b27b569c581c7ac4fe98d69c1a849f9014feb824000898217c141f53a785295481a4002820ab4b0087189c1846210008110290100b4d00c26e0e8c0290c258cc29c56a725d02fa50711300030e3040c034d06815371471a40ec788310ab2ac3033ee6058d87114062a9b82c0480760685054e878436f3421141600682f6812904001187806acf9018406408a05381298408098 := by decide
  have h01 : checkChunk [144, 181, 470, 664, 691, 757, 790, 1250, 1543, 1567, 1711, 1876, 2394, 2525, 2586, 2738, 2935, 3007, 3614, 4027] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x41f8fa5f5601bd59e4c7cbfb1a6b34a21b813834f4b671f7ea28897660078ce026aaf75cd2e5bae0212d55fea81d0a731b34ac4c028d8a1510d030a9ef425a50663d65e9a77e37aa0fb89439e19d52ad93865b678939274d4b2a2f448b6004040d22b939056c36eb61b75d7b6557bc0e19d0b889aeba706435493aeb042cba841a7450101e9569b1fa472a193af163cbbd2821f151b528445cb403280b9508dc4f9703deef91b17f8b5dca36b4468c9d553cc7897e0b32cd0964a9956269fc74070f026751f380edffb79ad547eea6f1291476a1d1d949f83dbbe0c1f14c58702755fd2640f6124083d8d5579821201c0ff76c08e010160169f073569601a09c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_4_0, by rw [hx1]; exact chunk_4_1⟩
  have h23 : checkChunk [144, 181, 470, 664, 691, 757, 790, 1250, 1543, 1567, 1711, 1876, 2394, 2525, 2586, 2738, 2935, 3007, 3614, 4027] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x628be1ce126e7fddd4dde97baf38bf4622e265bdd986f760d2371eeba957ce8471c5bf74b37b3e4fe03dfb2f0bcfda757ef0d5a44a4d091b44636602b8af82e06872b55152e0b9ef61629e24c98035f531a5d07b2064b64aa5003dc90464f4102edb6dc375ec6f1ee7a584a67800a21ab38fc7f563496db68c10240ee1d240a418f6061ce26c160e903f6e9bedfb9629bf48468075b144fc86421ee5880000985f95fe7e9be20650557767de3db87f5f85724a6e1696fb1520b5b80e8696d458177d2b3ca0ef738002c809d1e2fc67df24480b26c8c13bafdc1e06460f9698c875f0834b200c0a00faa0a56f9c61c1827596c07800120e20cb281cab8661c010 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_4_2, by rw [hx2]; exact chunk_4_3⟩
  change checkChunk [144, 181, 470, 664, 691, 757, 790, 1250, 1543, 1567, 1711, 1876, 2394, 2525, 2586, 2738, 2935, 3007, 3614, 4027] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x41f8fa5f5601bd59e4c7cbfb1a6b34a21b813834f4b671f7ea28897660078ce026aaf75cd2e5bae0212d55fea81d0a731b34ac4c028d8a1510d030a9ef425a50663d65e9a77e37aa0fb89439e19d52ad93865b678939274d4b2a2f448b6004040d22b939056c36eb61b75d7b6557bc0e19d0b889aeba706435493aeb042cba841a7450101e9569b1fa472a193af163cbbd2821f151b528445cb403280b9508dc4f9703deef91b17f8b5dca36b4468c9d553cc7897e0b32cd0964a9956269fc74070f026751f380edffb79ad547eea6f1291476a1d1d949f83dbbe0c1f14c58702755fd2640f6124083d8d5579821201c0ff76c08e010160169f073569601a09c = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_4_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (144, 0x173f2c4090, [0, 1, 2, 31, 54, 76, 3, 37, 73, 9, 16, 58, 40], [0, 1, 2, 31, 54, 76, 3, 37, 73, 9, 16, 58, 40], [0, 1, 2, 31, 54, 76, 3, 37, 15, 73, 58, 16]),
  (181, 0x1bfca84ad0, [0, 1, 3, 7, 9, 16, 36, 55, 42, 43, 14, 17, 49], [0, 1, 3, 7, 16, 20, 17, 21, 55, 4, 42, 44, 24], [0, 1, 3, 7, 9, 16, 15, 24, 17, 20, 40, 4, 42, 55, 21]),
  (470, 0xad155a46b8, [0, 1, 3, 18, 4, 6, 23, 31, 25, 58, 66, 43], [0, 1, 3, 18, 4, 6, 23, 25, 58, 66, 43], [0, 1, 3, 41, 61, 6, 25, 31, 58, 66, 43]),
  (664, 0xcd2b3b4194, [0, 1, 3, 18, 4, 7, 20, 57, 17, 56], [0, 1, 3, 18, 4, 7, 20, 56, 17, 57], [0, 1, 3, 41, 61, 7, 24, 74, 56, 20, 17, 57]),
  (691, 0xcefa6c4cd4, [0, 3, 9, 55, 73, 59, 40, 58, 13, 23, 71, 37, 20, 44], [0, 3, 9, 55, 73, 59, 13, 23, 71, 37, 54, 20], [0, 3, 9, 55, 73, 40, 59, 81, 13, 23, 54, 71, 27]),
  (757, 0x324bce4af4, [0, 1, 9, 21, 63, 73, 10, 69, 14, 67, 42, 16, 18], [0, 1, 9, 21, 63, 29, 80, 10, 14, 42, 67, 69], [0, 1, 9, 21, 63, 73, 10, 69, 42, 67, 74, 80]),
  (790, 0x53302c468c, [0, 1, 2, 47, 22, 54, 5, 25, 61, 68, 58, 43], [0, 1, 2, 47, 22, 54, 5, 58, 34, 40, 43, 66], [0, 1, 2, 47, 5, 14, 43, 25, 66, 58]),
  (1250, 0xb078fe4472, [0, 2, 4, 15, 5, 71, 17, 32, 35, 68, 34, 51], [0, 2, 4, 15, 5, 71, 17, 32, 35, 68, 34, 51], [0, 2, 4, 15, 5, 71, 17, 32, 35, 68, 34, 51]),
  (1543, 0x429e0c4e06, [0, 3, 6, 47, 72, 7, 36, 66, 84, 32, 9, 59], [0, 3, 6, 47, 72, 7, 36, 66, 84, 32, 9, 59], [0, 3, 6, 47, 72, 7, 36, 66, 84, 32, 9, 59]),
  (1567, 0x5b515a4f86, [0, 8, 11, 72, 47, 12, 14, 41, 23, 68, 50, 37], [0, 8, 11, 72, 47, 12, 14, 41, 23, 68, 50, 37], [0, 8, 11, 72, 47, 12, 14, 41, 23, 68, 50, 37]),
  (1711, 0x815d5c4f56, [0, 1, 2, 72, 47, 50, 4, 55, 20, 17, 42, 68, 51], [0, 1, 2, 72, 47, 50, 7, 76, 4, 19, 38, 17, 51, 9], [0, 1, 2, 72, 47, 7, 46, 50, 4, 19, 25, 68, 51, 5]),
  (1876, 0xf9e9e842ae, [0, 3, 4, 61, 33, 5, 9, 15, 59, 73, 56], [0, 3, 4, 61, 33, 5, 9, 15, 59, 73, 56], [0, 3, 4, 61, 33, 5, 9, 15, 59, 73, 56]),
  (2394, 0x6130bd45a9, [0, 1, 3, 18, 4, 5, 68, 17, 34, 51], [0, 1, 3, 26, 46, 5, 38, 34, 68, 51, 17], [0, 1, 3, 18, 4, 5, 25, 34, 51, 17, 68]),
  (2525, 0x3e454f4bb9, [0, 4, 7, 20, 14, 8, 49, 71, 54, 42, 58, 24, 12], [0, 4, 7, 20, 14, 8, 32, 71, 16, 24, 41, 58], [0, 4, 7, 20, 14, 8, 58, 24, 41, 75]),
  (2586, 0xe1c0f4585, [0, 3, 6, 24, 7, 9, 73, 26, 77, 68, 17, 51], [0, 3, 6, 24, 7, 14, 37, 51, 68, 17, 34], [0, 3, 6, 47, 74, 57, 7, 17, 20, 49, 9, 51, 14]),
  (2738, 0xcddf5f44d5, [0, 6, 7, 37, 36, 52, 13, 28, 9, 18, 34, 17, 68], [0, 6, 7, 28, 9, 73, 10, 51, 83, 68, 17], [0, 6, 7, 28, 9, 73, 10, 51, 83, 68, 17]),
  (2935, 0xb7e72e4eed, [0, 1, 2, 50, 3, 17, 34, 68, 51], [0, 1, 2, 50, 3, 17, 34, 68, 51], [0, 1, 2, 50, 3, 17, 34, 68, 51]),
  (3007, 0x93d64f4fdd, [0, 1, 2, 54, 14, 32, 16, 51, 17, 68, 34], [0, 1, 2, 72, 47, 50, 49, 54, 14, 25, 16, 34, 51, 17], [0, 1, 2, 54, 14, 25, 34, 68, 51, 17]),
  (3614, 0x5874694787, [0, 14, 16, 47, 17, 23, 59, 19, 30, 45, 33, 54], [0, 14, 16, 32, 17, 33, 45, 19, 23, 54], [0, 14, 16, 32, 17, 30, 36, 78, 19, 23, 45, 54, 33]),
  (4027, 0xc5be294ddf, [0, 5, 7, 24, 41, 75, 58], [0, 5, 7, 24, 41, 75, 58], [0, 5, 7, 24, 41, 75, 58]),
]
private theorem chunk_4_hits_killed :
    ([144, 181, 470, 664, 691, 757, 790, 1250, 1543, 1567, 1711, 1876, 2394, 2525, 2586, 2738, 2935, 3007, 3614, 4027]).all (fun idx12 =>
      chunk_4_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x7a8a94000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((4 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x7a8a94000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 4 = 20 from rfl, baseQ_eq_4]
  have hseq : evalSliceS ((4 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x41f8fa5f5601bd59e4c7cbfb1a6b34a21b813834f4b671f7ea28897660078ce026aaf75cd2e5bae0212d55fea81d0a731b34ac4c028d8a1510d030a9ef425a50663d65e9a77e37aa0fb89439e19d52ad93865b678939274d4b2a2f448b6004040d22b939056c36eb61b75d7b6557bc0e19d0b889aeba706435493aeb042cba841a7450101e9569b1fa472a193af163cbbd2821f151b528445cb403280b9508dc4f9703deef91b17f8b5dca36b4468c9d553cc7897e0b32cd0964a9956269fc74070f026751f380edffb79ad547eea6f1291476a1d1d949f83dbbe0c1f14c58702755fd2640f6124083d8d5579821201c0ff76c08e010160169f073569601a09c := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 4 = 20 from rfl, baseS_eq_4]
  have hcc := checkChunk_spec [144, 181, 470, 664, 691, 757, 790, 1250, 1543, 1567, 1711, 1876, 2394, 2525, 2586, 2738, 2935, 3007, 3614, 4027] S_INNER 0 0x41f8fa5f5601bd59e4c7cbfb1a6b34a21b813834f4b671f7ea28897660078ce026aaf75cd2e5bae0212d55fea81d0a731b34ac4c028d8a1510d030a9ef425a50663d65e9a77e37aa0fb89439e19d52ad93865b678939274d4b2a2f448b6004040d22b939056c36eb61b75d7b6557bc0e19d0b889aeba706435493aeb042cba841a7450101e9569b1fa472a193af163cbbd2821f151b528445cb403280b9508dc4f9703deef91b17f8b5dca36b4468c9d553cc7897e0b32cd0964a9956269fc74070f026751f380edffb79ad547eea6f1291476a1d1d949f83dbbe0c1f14c58702755fd2640f6124083d8d5579821201c0ff76c08e010160169f073569601a09c chunk_4 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((4 <<< 12) ||| idx12)) (evalSliceS ((4 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([144, 181, 470, 664, 691, 757, 790, 1250, 1543, 1567, 1711, 1876, 2394, 2525, 2586, 2738, 2935, 3007, 3614, 4027] : List Nat) := by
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

private theorem baseQ_eq_5 : evalListXor B_OUTER.reverse 21 0 = 0x9ad2da5000 := by decide
private theorem baseS_eq_5 : evalListXor S_OUTER.reverse 21 0 = 0x798e7b0afdf1b3759540318ba5e13bf6a6258512dbeda605692f118d6a366cf84fd43bf90366ad8208a29f915f52d29609751578682c0f704c9acba388adaa40041d7052e7e00301c40a29cde78012a9928a95640828944a8e811dc58144840422837c68e4fd0f8fa7108a885249b214ba157f28d3c51776395801f3e1faeab42f196561ee68061fa63a402fd52adc38516ef14334025e1cd2d205f5929408cc397649c954690697753ac712b5ec6423117acd9e2dd692897845118de65ffc7477f5c4a32a7c30ca6d75c1c5d85d765b73dce7a048e178f9b9f7e4c1d4dd50185fa1d625a08a1a00d500553f9661c004778f40ac00161a0163287b7e90416094 := by decide
private theorem chunk_5_0 : checkChunk [73, 195, 936, 1037, 1099, 1280, 1286, 1527, 1806, 2127, 2475, 2485, 2547, 2658, 3146, 3298, 3497] S_INNER_10 0 0x798e7b0afdf1b3759540318ba5e13bf6a6258512dbeda605692f118d6a366cf84fd43bf90366ad8208a29f915f52d29609751578682c0f704c9acba388adaa40041d7052e7e00301c40a29cde78012a9928a95640828944a8e811dc58144840422837c68e4fd0f8fa7108a885249b214ba157f28d3c51776395801f3e1faeab42f196561ee68061fa63a402fd52adc38516ef14334025e1cd2d205f5929408cc397649c954690697753ac712b5ec6423117acd9e2dd692897845118de65ffc7477f5c4a32a7c30ca6d75c1c5d85d765b73dce7a048e178f9b9f7e4c1d4dd50185fa1d625a08a1a00d500553f9661c004778f40ac00161a0163287b7e90416094 = true := by decide
private theorem chunk_5_1 : checkChunk [73, 195, 936, 1037, 1099, 1280, 1286, 1527, 1806, 2127, 2475, 2485, 2547, 2658, 3146, 3298, 3497] S_INNER_10 1 0x336550ec61f51127c75f8fa33bc9429e3bc650e7088ddff897e21a3afb72c444454f05995c8a8f5e7ee206dfd767f6cb89e8c884924d1ce9ff4985e34068404068af9f97f513397eb2ed367cfe78155633a64653c442304009169b182d2c782453e4fe2a9812b330c8bfabc88cfb6b5895c2a4a77472e2162952a162903c54a813ef6be52d78040e65a2ab9d6c50ee11c6061c884134027c4cd63a1012850ac476e8fab70de50e4b22dd6294447dde16e655850a6b317a9c5bfe99c3a0fdf84475bffbee2e9d84c25eb77ab80a92ffe40f4c9d92860ad8d4a5a1e5e7b31b9c3852123a5aa1920600478f98429a40009e7a1f2c2d0180126122055fc78e60201c = true := by decide
private theorem chunk_5_2 : checkChunk [73, 195, 936, 1037, 1099, 1280, 1286, 1527, 1806, 2127, 2475, 2485, 2547, 2658, 3146, 3298, 3497] S_INNER_10 2 0x5afd609bb99e71f1a55a130b10b2b0129f46d89bf6dd209251308610a3662e9c18bb73d162f8292dc9b23140fc8002906cb16c9020ec8c7e18299d08df4072f00a52a0ea127e8d44aad023d0cf9d75f130a91e78a175054d60ab0f480e407410017aa892947d567a210253554f1eac00104a00541e360aa480011f16040410942d9b336d129179a0cc4204ad022029da530e9632100632a408241838110100882974b469201ab1b8ab106afa3c1297e1c1344079454b5b515194001602a0d4586787edf8db60c3a7900a52c17d4fb7757e809a2751f90aae585202462a0790a00d04a848c0700240ac7825079221219a0deeecdce0140220c1f0148380210018 = true := by decide
private theorem chunk_5_3 : checkChunk [73, 195, 936, 1037, 1099, 1280, 1286, 1527, 1806, 2127, 2475, 2485, 2547, 2658, 3146, 3298, 3497] S_INNER_10 3 0x10164b7d259ad3a3f745ad238e9ac97a02a50d6e25bd596faffd8da73222862012204db13d140bf1bff2a80e74b526cdec2cb16cda8d9fe7abfad348178598f066e04f2f008db73bdc373c61d665720e9185cd4f6d1fa147e73c8995a2288830701d2ad0e892eac54ead721591ac754c3f9ddbdbb981ffc4900bbf8775c2ae88116d3de9d1817bb10fdaef1fbb5a1bf3c4667bf965306ec4962027dd9110028066ea07177996b964fcf7cf7ccd832dd4361b08ed03acb344722f88584402d06865cdd2b5df8177afa3c8e9bcaf803eca0210e0159f12aa83440403604dc15c8000b74437c1681e403ef7e87a9e00e100007e805de1820a4080dd303a9e004090 = true := by decide
theorem chunk_5 : checkChunk [73, 195, 936, 1037, 1099, 1280, 1286, 1527, 1806, 2127, 2475, 2485, 2547, 2658, 3146, 3298, 3497] S_INNER 0 0x798e7b0afdf1b3759540318ba5e13bf6a6258512dbeda605692f118d6a366cf84fd43bf90366ad8208a29f915f52d29609751578682c0f704c9acba388adaa40041d7052e7e00301c40a29cde78012a9928a95640828944a8e811dc58144840422837c68e4fd0f8fa7108a885249b214ba157f28d3c51776395801f3e1faeab42f196561ee68061fa63a402fd52adc38516ef14334025e1cd2d205f5929408cc397649c954690697753ac712b5ec6423117acd9e2dd692897845118de65ffc7477f5c4a32a7c30ca6d75c1c5d85d765b73dce7a048e178f9b9f7e4c1d4dd50185fa1d625a08a1a00d500553f9661c004778f40ac00161a0163287b7e90416094 = true := by
  have hx0 : (0x798e7b0afdf1b3759540318ba5e13bf6a6258512dbeda605692f118d6a366cf84fd43bf90366ad8208a29f915f52d29609751578682c0f704c9acba388adaa40041d7052e7e00301c40a29cde78012a9928a95640828944a8e811dc58144840422837c68e4fd0f8fa7108a885249b214ba157f28d3c51776395801f3e1faeab42f196561ee68061fa63a402fd52adc38516ef14334025e1cd2d205f5929408cc397649c954690697753ac712b5ec6423117acd9e2dd692897845118de65ffc7477f5c4a32a7c30ca6d75c1c5d85d765b73dce7a048e178f9b9f7e4c1d4dd50185fa1d625a08a1a00d500553f9661c004778f40ac00161a0163287b7e90416094 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x5afd609bb99e71f1a55a130b10b2b0129f46d89bf6dd209251308610a3662e9c18bb73d162f8292dc9b23140fc8002906cb16c9020ec8c7e18299d08df4072f00a52a0ea127e8d44aad023d0cf9d75f130a91e78a175054d60ab0f480e407410017aa892947d567a210253554f1eac00104a00541e360aa480011f16040410942d9b336d129179a0cc4204ad022029da530e9632100632a408241838110100882974b469201ab1b8ab106afa3c1297e1c1344079454b5b515194001602a0d4586787edf8db60c3a7900a52c17d4fb7757e809a2751f90aae585202462a0790a00d04a848c0700240ac7825079221219a0deeecdce0140220c1f0148380210018 := by decide
  have hx1 : (0x798e7b0afdf1b3759540318ba5e13bf6a6258512dbeda605692f118d6a366cf84fd43bf90366ad8208a29f915f52d29609751578682c0f704c9acba388adaa40041d7052e7e00301c40a29cde78012a9928a95640828944a8e811dc58144840422837c68e4fd0f8fa7108a885249b214ba157f28d3c51776395801f3e1faeab42f196561ee68061fa63a402fd52adc38516ef14334025e1cd2d205f5929408cc397649c954690697753ac712b5ec6423117acd9e2dd692897845118de65ffc7477f5c4a32a7c30ca6d75c1c5d85d765b73dce7a048e178f9b9f7e4c1d4dd50185fa1d625a08a1a00d500553f9661c004778f40ac00161a0163287b7e90416094 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x336550ec61f51127c75f8fa33bc9429e3bc650e7088ddff897e21a3afb72c444454f05995c8a8f5e7ee206dfd767f6cb89e8c884924d1ce9ff4985e34068404068af9f97f513397eb2ed367cfe78155633a64653c442304009169b182d2c782453e4fe2a9812b330c8bfabc88cfb6b5895c2a4a77472e2162952a162903c54a813ef6be52d78040e65a2ab9d6c50ee11c6061c884134027c4cd63a1012850ac476e8fab70de50e4b22dd6294447dde16e655850a6b317a9c5bfe99c3a0fdf84475bffbee2e9d84c25eb77ab80a92ffe40f4c9d92860ad8d4a5a1e5e7b31b9c3852123a5aa1920600478f98429a40009e7a1f2c2d0180126122055fc78e60201c := by decide
  have hx2 : (0x5afd609bb99e71f1a55a130b10b2b0129f46d89bf6dd209251308610a3662e9c18bb73d162f8292dc9b23140fc8002906cb16c9020ec8c7e18299d08df4072f00a52a0ea127e8d44aad023d0cf9d75f130a91e78a175054d60ab0f480e407410017aa892947d567a210253554f1eac00104a00541e360aa480011f16040410942d9b336d129179a0cc4204ad022029da530e9632100632a408241838110100882974b469201ab1b8ab106afa3c1297e1c1344079454b5b515194001602a0d4586787edf8db60c3a7900a52c17d4fb7757e809a2751f90aae585202462a0790a00d04a848c0700240ac7825079221219a0deeecdce0140220c1f0148380210018 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x10164b7d259ad3a3f745ad238e9ac97a02a50d6e25bd596faffd8da73222862012204db13d140bf1bff2a80e74b526cdec2cb16cda8d9fe7abfad348178598f066e04f2f008db73bdc373c61d665720e9185cd4f6d1fa147e73c8995a2288830701d2ad0e892eac54ead721591ac754c3f9ddbdbb981ffc4900bbf8775c2ae88116d3de9d1817bb10fdaef1fbb5a1bf3c4667bf965306ec4962027dd9110028066ea07177996b964fcf7cf7ccd832dd4361b08ed03acb344722f88584402d06865cdd2b5df8177afa3c8e9bcaf803eca0210e0159f12aa83440403604dc15c8000b74437c1681e403ef7e87a9e00e100007e805de1820a4080dd303a9e004090 := by decide
  have h01 : checkChunk [73, 195, 936, 1037, 1099, 1280, 1286, 1527, 1806, 2127, 2475, 2485, 2547, 2658, 3146, 3298, 3497] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x798e7b0afdf1b3759540318ba5e13bf6a6258512dbeda605692f118d6a366cf84fd43bf90366ad8208a29f915f52d29609751578682c0f704c9acba388adaa40041d7052e7e00301c40a29cde78012a9928a95640828944a8e811dc58144840422837c68e4fd0f8fa7108a885249b214ba157f28d3c51776395801f3e1faeab42f196561ee68061fa63a402fd52adc38516ef14334025e1cd2d205f5929408cc397649c954690697753ac712b5ec6423117acd9e2dd692897845118de65ffc7477f5c4a32a7c30ca6d75c1c5d85d765b73dce7a048e178f9b9f7e4c1d4dd50185fa1d625a08a1a00d500553f9661c004778f40ac00161a0163287b7e90416094 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_5_0, by rw [hx1]; exact chunk_5_1⟩
  have h23 : checkChunk [73, 195, 936, 1037, 1099, 1280, 1286, 1527, 1806, 2127, 2475, 2485, 2547, 2658, 3146, 3298, 3497] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x5afd609bb99e71f1a55a130b10b2b0129f46d89bf6dd209251308610a3662e9c18bb73d162f8292dc9b23140fc8002906cb16c9020ec8c7e18299d08df4072f00a52a0ea127e8d44aad023d0cf9d75f130a91e78a175054d60ab0f480e407410017aa892947d567a210253554f1eac00104a00541e360aa480011f16040410942d9b336d129179a0cc4204ad022029da530e9632100632a408241838110100882974b469201ab1b8ab106afa3c1297e1c1344079454b5b515194001602a0d4586787edf8db60c3a7900a52c17d4fb7757e809a2751f90aae585202462a0790a00d04a848c0700240ac7825079221219a0deeecdce0140220c1f0148380210018 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_5_2, by rw [hx2]; exact chunk_5_3⟩
  change checkChunk [73, 195, 936, 1037, 1099, 1280, 1286, 1527, 1806, 2127, 2475, 2485, 2547, 2658, 3146, 3298, 3497] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x798e7b0afdf1b3759540318ba5e13bf6a6258512dbeda605692f118d6a366cf84fd43bf90366ad8208a29f915f52d29609751578682c0f704c9acba388adaa40041d7052e7e00301c40a29cde78012a9928a95640828944a8e811dc58144840422837c68e4fd0f8fa7108a885249b214ba157f28d3c51776395801f3e1faeab42f196561ee68061fa63a402fd52adc38516ef14334025e1cd2d205f5929408cc397649c954690697753ac712b5ec6423117acd9e2dd692897845118de65ffc7477f5c4a32a7c30ca6d75c1c5d85d765b73dce7a048e178f9b9f7e4c1d4dd50185fa1d625a08a1a00d500553f9661c004778f40ac00161a0163287b7e90416094 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_5_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (73, 0x304e595920, [0, 6, 7, 36, 9, 20, 18, 26, 43, 83, 50, 68], [0, 6, 7, 36, 19, 70, 9, 18, 20, 83, 48, 50], [0, 6, 7, 36, 19, 70, 9, 20, 43, 26, 50, 25]),
  (195, 0x77a96f5c30, [0, 1, 3, 12, 25, 43, 58, 66], [0, 1, 3, 12, 25, 43, 58, 66], [0, 1, 3, 12, 25, 43, 58, 66]),
  (936, 0x1b548a515c, [0, 1, 2, 31, 3, 11, 55, 73], [0, 1, 2, 31, 3, 11, 55, 73], [0, 1, 2, 31, 3, 11, 55, 73]),
  (1037, 0x4b4f8d5b02, [0, 14, 16, 47, 72, 79, 74], [0, 14, 16, 47, 72, 79, 74], [0, 14, 16, 47, 72, 79, 74]),
  (1099, 0xb7fe2f5d22, [0, 3, 11, 63, 73, 31, 40, 58, 12, 82, 26, 25, 36, 15], [0, 3, 11, 63, 73, 31, 12, 14, 27, 66, 82, 36], [0, 3, 11, 63, 73, 31, 40, 81, 12, 49, 29, 66, 36, 14]),
  (1280, 0x15469d500a, [0, 1, 2, 79, 47, 31, 49, 22, 9, 15, 29, 55, 59, 33], [0, 1, 2, 22, 9, 15, 73, 59, 63], [0, 1, 2, 22, 9, 15, 73, 59, 63]),
  (1286, 0xc49e8d560a, [0, 1, 2, 47, 72, 74, 79], [0, 1, 2, 47, 72, 74, 79], [0, 1, 2, 47, 72, 74, 79]),
  (1527, 0x6ac4cb5efa, [0, 4, 5, 64, 7, 29, 32, 39, 45, 34], [0, 4, 5, 68, 14, 34, 7, 32, 39, 45], [0, 4, 5, 64, 7, 25, 36, 55, 27, 34, 13, 32, 45, 39]),
  (1806, 0x1e8a9a570e, [0, 1, 4, 8, 30, 7, 47, 76, 25, 20, 14, 16, 29, 56], [0, 1, 4, 8, 30, 7, 47, 76, 25, 20, 14, 16, 29, 56], [0, 1, 4, 8, 30, 7, 47, 76, 25, 20, 14, 16, 29, 56]),
  (2127, 0xbb8c885f21, [0, 1, 2, 47, 74, 54, 3, 15, 5, 21, 32, 29, 40], [0, 1, 2, 47, 74, 3, 15, 29, 34, 27, 40], [0, 1, 2, 47, 74, 54, 3, 15, 34, 25, 27, 29]),
  (2475, 0x5210885d59, [0, 4, 5, 64, 18, 39, 41, 37, 36, 82, 66], [0, 4, 5, 17, 68, 54, 18, 39, 36, 66, 37, 82], [0, 4, 5, 17, 68, 54, 14, 18, 36, 37, 41, 58]),
  (2485, 0x9a07ce5ad9, [0, 8, 9, 63, 12, 29, 20, 79, 83], [0, 8, 9, 63, 12, 29, 20, 79, 83], [0, 8, 9, 63, 12, 29, 20, 79, 83]),
  (2547, 0x66b66c5cf9, [0, 1, 9, 59, 10, 27, 61, 33, 36, 82, 26, 51], [0, 1, 9, 59, 10, 27, 61, 33, 36, 82, 26, 51], [0, 1, 9, 59, 10, 27, 61, 33, 36, 82, 26, 51]),
  (2658, 0x6d5b1b5465, [0, 1, 3, 18, 4, 5, 68, 34, 13, 84, 25], [0, 1, 3, 33, 61, 5, 68, 34, 84, 25, 13], [0, 1, 3, 18, 4, 5, 25, 84, 13, 34]),
  (3146, 0xb4db1c5523, [0, 1, 6, 21, 63, 48, 14, 62, 69, 18, 37, 60], [0, 1, 6, 45, 14, 18, 28, 69, 59, 38, 60, 21, 34], [0, 1, 6, 21, 63, 48, 14, 23, 38, 66, 72, 60]),
  (3298, 0x77184c5473, [0, 3, 6, 15, 74, 57, 13, 25, 34, 84], [0, 3, 6, 79, 13, 25, 34, 84], [0, 3, 6, 15, 74, 57, 13, 25, 34, 84]),
  (3497, 0xd5a0fe595b, [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50]),
]
private theorem chunk_5_hits_killed :
    ([73, 195, 936, 1037, 1099, 1280, 1286, 1527, 1806, 2127, 2475, 2485, 2547, 2658, 3146, 3298, 3497]).all (fun idx12 =>
      chunk_5_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x9ad2da5000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((5 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x9ad2da5000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 5 = 21 from rfl, baseQ_eq_5]
  have hseq : evalSliceS ((5 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x798e7b0afdf1b3759540318ba5e13bf6a6258512dbeda605692f118d6a366cf84fd43bf90366ad8208a29f915f52d29609751578682c0f704c9acba388adaa40041d7052e7e00301c40a29cde78012a9928a95640828944a8e811dc58144840422837c68e4fd0f8fa7108a885249b214ba157f28d3c51776395801f3e1faeab42f196561ee68061fa63a402fd52adc38516ef14334025e1cd2d205f5929408cc397649c954690697753ac712b5ec6423117acd9e2dd692897845118de65ffc7477f5c4a32a7c30ca6d75c1c5d85d765b73dce7a048e178f9b9f7e4c1d4dd50185fa1d625a08a1a00d500553f9661c004778f40ac00161a0163287b7e90416094 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 5 = 21 from rfl, baseS_eq_5]
  have hcc := checkChunk_spec [73, 195, 936, 1037, 1099, 1280, 1286, 1527, 1806, 2127, 2475, 2485, 2547, 2658, 3146, 3298, 3497] S_INNER 0 0x798e7b0afdf1b3759540318ba5e13bf6a6258512dbeda605692f118d6a366cf84fd43bf90366ad8208a29f915f52d29609751578682c0f704c9acba388adaa40041d7052e7e00301c40a29cde78012a9928a95640828944a8e811dc58144840422837c68e4fd0f8fa7108a885249b214ba157f28d3c51776395801f3e1faeab42f196561ee68061fa63a402fd52adc38516ef14334025e1cd2d205f5929408cc397649c954690697753ac712b5ec6423117acd9e2dd692897845118de65ffc7477f5c4a32a7c30ca6d75c1c5d85d765b73dce7a048e178f9b9f7e4c1d4dd50185fa1d625a08a1a00d500553f9661c004778f40ac00161a0163287b7e90416094 chunk_5 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((5 <<< 12) ||| idx12)) (evalSliceS ((5 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([73, 195, 936, 1037, 1099, 1280, 1286, 1527, 1806, 2127, 2475, 2485, 2547, 2658, 3146, 3298, 3497] : List Nat) := by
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

private theorem baseQ_eq_6 : evalListXor B_OUTER.reverse 22 0 = 0xf397396000 := by decide
private theorem baseS_eq_6 : evalListXor S_OUTER.reverse 22 0 = 0xe20c34f6e9fd7c995c2d6c1844a1c4a842c304453cf9198b5b605e3d423eeec7459c816b69930e053dfe46434a82c059921c804e245218b670a6aa1f49ba8801c452b55a493baee390f9349ee6563f733de502b2790b762aa3c108d2744781425761c3b1d0acad52b1ae22175d9f35e160f6a9777443c942953217c2564ee2803836bed090e8211569d0ca6912299b87d28a2a831a14cd84a9218951b8408543afafc81448708a667aac5a285d68329e161c976290ce9994bcd2983a67b883c60d0c59ebc14574a7ffda1adcd95070e671c6c875f4ad27635afe683b59c44d077a65151e19a1400797d7d141441e086774400b9e1961421a3dd6fd50841e004 := by decide
private theorem chunk_6_0 : checkChunk [1053, 1371, 1406, 1557, 1584, 1910, 2179, 2224, 2717, 3408, 3445, 3869, 4021] S_INNER_10 0 0xe20c34f6e9fd7c995c2d6c1844a1c4a842c304453cf9198b5b605e3d423eeec7459c816b69930e053dfe46434a82c059921c804e245218b670a6aa1f49ba8801c452b55a493baee390f9349ee6563f733de502b2790b762aa3c108d2744781425761c3b1d0acad52b1ae22175d9f35e160f6a9777443c942953217c2564ee2803836bed090e8211569d0ca6912299b87d28a2a831a14cd84a9218951b8408543afafc81448708a667aac5a285d68329e161c976290ce9994bcd2983a67b883c60d0c59ebc14574a7ffda1adcd95070e671c6c875f4ad27635afe683b59c44d077a65151e19a1400797d7d141441e086774400b9e1961421a3dd6fd50841e004 = true := by decide
private theorem chunk_6_1 : checkChunk [1053, 1371, 1406, 1557, 1584, 1910, 2179, 2224, 2717, 3408, 3445, 3869, 4021] S_INNER_10 1 0x44cbe8a9f29b759bc7dd68e91a62652219cfe5b180afe8654b7b0e54456746507ec2f676e975123c259f7d2abc9d085819bc15f818243212d4d924e13c5e428070f7c490b66080914fe88cf8f79d640892f2831cebfa13682dab96508b2c843454119e7961e5766a44b5c361ab6b2a1239d8b118d0f3c9f4395981ed54a250343f756569ca1e80009505e7142858ab91ea404f63449710b8d49627709b950a5c75644fff1d0b007a304d60247447391c164e81e26feb018c6876a1cde0d98c0c629afad3b8f5e3424c3f1ad01f5a8eb11b8c16b591a1725b29f9e7a5d25a88f07a15bd2ee0820800ebf2b0691860201c7ad46c38e0001c41e2f04b6c1660a08c = true := by decide
private theorem chunk_6_2 : checkChunk [1053, 1371, 1406, 1557, 1584, 1910, 2179, 2224, 2717, 3408, 3445, 3869, 4021] S_INNER_10 2 0x2d53d8de2af0154da5d8f441311997aebd4f6dcd7eff170f8da9927e1d73ac882336803ed707b44f92cf4ab5977afc03fce5b1ecaa85a28533b93c0aa3767030120afbed510d34ab57d59954c67804af91fddb378ecd266544160200a8408800068fc8c16d8a9320ad083bfc688eed4abc5015ebbab72146900a3f99c09a140801013de1f5f7fdae3ce5482446286c5a7f48c5d915a5206090640558981100102af8012130f4bf89b980684a0c2870eb312f449141912041621c38184284a01070a2ecc54d08a427828232a96887c6206a4011004652a021d40a00044b46846825032f3c81600c4000050d2c100101180d25acc901940c000105002818218088 = true := by decide
private theorem chunk_6_3 : checkChunk [1053, 1371, 1406, 1557, 1584, 1910, 2179, 2224, 2717, 3408, 3445, 3869, 4021] S_INNER_10 3 0x67b8f338b6f4b71ff7c74a69af31eec620acb838ad9f6ef2736499c98c37043429adbe5e88eb9693e48fd3fb1f4fd85e7c786c1050e4b11c806a724a6bb39a307eb8142843fe0ed4213286e5df80035030d1080042a7826fc38184dd0428742077e84a8311652f9fc2a71abcb63c34069387ce641d00d42680009f08b15caa143df7336536e7ffbfff7da396ff525e73e820281260937c000e603abd180002186566b25f6978b755ee67cdccfdb9cadec6000c050776c85441a7b0560426a42072e8d38849e9102fb14089d4ba484f9f16d06b3288b9000cc85c01222c80484828b0c34380781040928ac0511c20c18200b5c04800020460402824910600c000 = true := by decide
theorem chunk_6 : checkChunk [1053, 1371, 1406, 1557, 1584, 1910, 2179, 2224, 2717, 3408, 3445, 3869, 4021] S_INNER 0 0xe20c34f6e9fd7c995c2d6c1844a1c4a842c304453cf9198b5b605e3d423eeec7459c816b69930e053dfe46434a82c059921c804e245218b670a6aa1f49ba8801c452b55a493baee390f9349ee6563f733de502b2790b762aa3c108d2744781425761c3b1d0acad52b1ae22175d9f35e160f6a9777443c942953217c2564ee2803836bed090e8211569d0ca6912299b87d28a2a831a14cd84a9218951b8408543afafc81448708a667aac5a285d68329e161c976290ce9994bcd2983a67b883c60d0c59ebc14574a7ffda1adcd95070e671c6c875f4ad27635afe683b59c44d077a65151e19a1400797d7d141441e086774400b9e1961421a3dd6fd50841e004 = true := by
  have hx0 : (0xe20c34f6e9fd7c995c2d6c1844a1c4a842c304453cf9198b5b605e3d423eeec7459c816b69930e053dfe46434a82c059921c804e245218b670a6aa1f49ba8801c452b55a493baee390f9349ee6563f733de502b2790b762aa3c108d2744781425761c3b1d0acad52b1ae22175d9f35e160f6a9777443c942953217c2564ee2803836bed090e8211569d0ca6912299b87d28a2a831a14cd84a9218951b8408543afafc81448708a667aac5a285d68329e161c976290ce9994bcd2983a67b883c60d0c59ebc14574a7ffda1adcd95070e671c6c875f4ad27635afe683b59c44d077a65151e19a1400797d7d141441e086774400b9e1961421a3dd6fd50841e004 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x2d53d8de2af0154da5d8f441311997aebd4f6dcd7eff170f8da9927e1d73ac882336803ed707b44f92cf4ab5977afc03fce5b1ecaa85a28533b93c0aa3767030120afbed510d34ab57d59954c67804af91fddb378ecd266544160200a8408800068fc8c16d8a9320ad083bfc688eed4abc5015ebbab72146900a3f99c09a140801013de1f5f7fdae3ce5482446286c5a7f48c5d915a5206090640558981100102af8012130f4bf89b980684a0c2870eb312f449141912041621c38184284a01070a2ecc54d08a427828232a96887c6206a4011004652a021d40a00044b46846825032f3c81600c4000050d2c100101180d25acc901940c000105002818218088 := by decide
  have hx1 : (0xe20c34f6e9fd7c995c2d6c1844a1c4a842c304453cf9198b5b605e3d423eeec7459c816b69930e053dfe46434a82c059921c804e245218b670a6aa1f49ba8801c452b55a493baee390f9349ee6563f733de502b2790b762aa3c108d2744781425761c3b1d0acad52b1ae22175d9f35e160f6a9777443c942953217c2564ee2803836bed090e8211569d0ca6912299b87d28a2a831a14cd84a9218951b8408543afafc81448708a667aac5a285d68329e161c976290ce9994bcd2983a67b883c60d0c59ebc14574a7ffda1adcd95070e671c6c875f4ad27635afe683b59c44d077a65151e19a1400797d7d141441e086774400b9e1961421a3dd6fd50841e004 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x44cbe8a9f29b759bc7dd68e91a62652219cfe5b180afe8654b7b0e54456746507ec2f676e975123c259f7d2abc9d085819bc15f818243212d4d924e13c5e428070f7c490b66080914fe88cf8f79d640892f2831cebfa13682dab96508b2c843454119e7961e5766a44b5c361ab6b2a1239d8b118d0f3c9f4395981ed54a250343f756569ca1e80009505e7142858ab91ea404f63449710b8d49627709b950a5c75644fff1d0b007a304d60247447391c164e81e26feb018c6876a1cde0d98c0c629afad3b8f5e3424c3f1ad01f5a8eb11b8c16b591a1725b29f9e7a5d25a88f07a15bd2ee0820800ebf2b0691860201c7ad46c38e0001c41e2f04b6c1660a08c := by decide
  have hx2 : (0x2d53d8de2af0154da5d8f441311997aebd4f6dcd7eff170f8da9927e1d73ac882336803ed707b44f92cf4ab5977afc03fce5b1ecaa85a28533b93c0aa3767030120afbed510d34ab57d59954c67804af91fddb378ecd266544160200a8408800068fc8c16d8a9320ad083bfc688eed4abc5015ebbab72146900a3f99c09a140801013de1f5f7fdae3ce5482446286c5a7f48c5d915a5206090640558981100102af8012130f4bf89b980684a0c2870eb312f449141912041621c38184284a01070a2ecc54d08a427828232a96887c6206a4011004652a021d40a00044b46846825032f3c81600c4000050d2c100101180d25acc901940c000105002818218088 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x67b8f338b6f4b71ff7c74a69af31eec620acb838ad9f6ef2736499c98c37043429adbe5e88eb9693e48fd3fb1f4fd85e7c786c1050e4b11c806a724a6bb39a307eb8142843fe0ed4213286e5df80035030d1080042a7826fc38184dd0428742077e84a8311652f9fc2a71abcb63c34069387ce641d00d42680009f08b15caa143df7336536e7ffbfff7da396ff525e73e820281260937c000e603abd180002186566b25f6978b755ee67cdccfdb9cadec6000c050776c85441a7b0560426a42072e8d38849e9102fb14089d4ba484f9f16d06b3288b9000cc85c01222c80484828b0c34380781040928ac0511c20c18200b5c04800020460402824910600c000 := by decide
  have h01 : checkChunk [1053, 1371, 1406, 1557, 1584, 1910, 2179, 2224, 2717, 3408, 3445, 3869, 4021] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0xe20c34f6e9fd7c995c2d6c1844a1c4a842c304453cf9198b5b605e3d423eeec7459c816b69930e053dfe46434a82c059921c804e245218b670a6aa1f49ba8801c452b55a493baee390f9349ee6563f733de502b2790b762aa3c108d2744781425761c3b1d0acad52b1ae22175d9f35e160f6a9777443c942953217c2564ee2803836bed090e8211569d0ca6912299b87d28a2a831a14cd84a9218951b8408543afafc81448708a667aac5a285d68329e161c976290ce9994bcd2983a67b883c60d0c59ebc14574a7ffda1adcd95070e671c6c875f4ad27635afe683b59c44d077a65151e19a1400797d7d141441e086774400b9e1961421a3dd6fd50841e004 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_6_0, by rw [hx1]; exact chunk_6_1⟩
  have h23 : checkChunk [1053, 1371, 1406, 1557, 1584, 1910, 2179, 2224, 2717, 3408, 3445, 3869, 4021] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x2d53d8de2af0154da5d8f441311997aebd4f6dcd7eff170f8da9927e1d73ac882336803ed707b44f92cf4ab5977afc03fce5b1ecaa85a28533b93c0aa3767030120afbed510d34ab57d59954c67804af91fddb378ecd266544160200a8408800068fc8c16d8a9320ad083bfc688eed4abc5015ebbab72146900a3f99c09a140801013de1f5f7fdae3ce5482446286c5a7f48c5d915a5206090640558981100102af8012130f4bf89b980684a0c2870eb312f449141912041621c38184284a01070a2ecc54d08a427828232a96887c6206a4011004652a021d40a00044b46846825032f3c81600c4000050d2c100101180d25acc901940c000105002818218088 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_6_2, by rw [hx2]; exact chunk_6_3⟩
  change checkChunk [1053, 1371, 1406, 1557, 1584, 1910, 2179, 2224, 2717, 3408, 3445, 3869, 4021] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0xe20c34f6e9fd7c995c2d6c1844a1c4a842c304453cf9198b5b605e3d423eeec7459c816b69930e053dfe46434a82c059921c804e245218b670a6aa1f49ba8801c452b55a493baee390f9349ee6563f733de502b2790b762aa3c108d2744781425761c3b1d0acad52b1ae22175d9f35e160f6a9777443c942953217c2564ee2803836bed090e8211569d0ca6912299b87d28a2a831a14cd84a9218951b8408543afafc81448708a667aac5a285d68329e161c976290ce9994bcd2983a67b883c60d0c59ebc14574a7ffda1adcd95070e671c6c875f4ad27635afe683b59c44d077a65151e19a1400797d7d141441e086774400b9e1961421a3dd6fd50841e004 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_6_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (1053, 0xe50ffb6b82, [0, 1, 3, 7, 20, 37, 71, 54], [0, 1, 3, 7, 20, 37, 71, 54], [0, 1, 3, 7, 20, 37, 71, 54]),
  (1371, 0x5f258d6daa, [0, 1, 2, 3, 16, 34, 25, 43, 58, 66], [0, 1, 2, 3, 5, 24, 15, 34, 25, 58, 43, 66], [0, 1, 2, 3, 17, 18, 16, 36, 66, 58, 43, 8]),
  (1406, 0x53e60967ea, [0, 1, 3, 18, 4, 10, 57, 82, 84], [0, 1, 3, 18, 4, 10, 57, 82, 84], [0, 1, 3, 26, 70, 49, 10, 57, 82, 84]),
  (1557, 0x3f1bec6a86, [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50], [0, 1, 2, 31, 47, 50]),
  (1584, 0x33d86860c6, [0, 1, 3, 18, 4, 6, 23, 9, 7, 58, 68, 80, 17], [0, 1, 3, 18, 4, 6, 23, 7, 52, 41, 58, 54, 9, 80], [0, 1, 3, 26, 70, 49, 6, 68, 54, 58, 80]),
  (1910, 0x89f21e66ee, [0, 1, 3, 5, 21, 63, 73, 55, 17, 79, 81, 27, 40], [0, 1, 3, 5, 21, 63, 73, 55, 56, 34, 40, 81, 58], [0, 1, 3, 5, 17, 24, 74, 79, 25, 56, 58, 73, 81]),
  (2179, 0x699fff6c11, [0, 1, 2, 47, 72, 64, 4, 9, 15, 62], [0, 1, 2, 47, 72, 64, 4, 8, 15, 9, 62], [0, 1, 2, 47, 72, 4, 9, 15, 62]),
  (2224, 0x7381fe60d1, [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80]),
  (2717, 0xa5566d6b95, [0, 4, 16, 17, 65, 68, 54, 58, 80], [0, 4, 16, 17, 65, 68, 54, 58, 80], [0, 4, 16, 17, 65, 68, 54, 58, 80]),
  (3408, 0xcc759860ab, [0, 4, 7, 9, 15, 20, 8, 18, 58, 80, 14, 59], [0, 4, 7, 9, 15, 20, 8, 18, 66, 80, 10, 41, 14, 25], [0, 4, 7, 59, 8, 18, 25, 21, 54, 80, 58, 33]),
  (3445, 0xc0b61c6aeb, [0, 4, 7, 15, 62, 60, 12, 37, 39, 50], [0, 4, 7, 9, 12, 25, 61, 14, 20, 39, 44, 50, 15], [0, 4, 7, 9, 12, 25, 50, 39, 37, 44]),
  (3869, 0xfd503a6b8f, [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80]),
  (4021, 0x3e936a6adf, [0, 6, 7, 36, 19, 70, 9, 18, 20, 83, 48, 50], [0, 6, 7, 36, 19, 70, 9, 20, 43, 26, 50, 25], [0, 6, 7, 36, 9, 20, 18, 26, 43, 83, 50, 68]),
]
private theorem chunk_6_hits_killed :
    ([1053, 1371, 1406, 1557, 1584, 1910, 2179, 2224, 2717, 3408, 3445, 3869, 4021]).all (fun idx12 =>
      chunk_6_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0xf397396000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((6 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xf397396000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 6 = 22 from rfl, baseQ_eq_6]
  have hseq : evalSliceS ((6 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0xe20c34f6e9fd7c995c2d6c1844a1c4a842c304453cf9198b5b605e3d423eeec7459c816b69930e053dfe46434a82c059921c804e245218b670a6aa1f49ba8801c452b55a493baee390f9349ee6563f733de502b2790b762aa3c108d2744781425761c3b1d0acad52b1ae22175d9f35e160f6a9777443c942953217c2564ee2803836bed090e8211569d0ca6912299b87d28a2a831a14cd84a9218951b8408543afafc81448708a667aac5a285d68329e161c976290ce9994bcd2983a67b883c60d0c59ebc14574a7ffda1adcd95070e671c6c875f4ad27635afe683b59c44d077a65151e19a1400797d7d141441e086774400b9e1961421a3dd6fd50841e004 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 6 = 22 from rfl, baseS_eq_6]
  have hcc := checkChunk_spec [1053, 1371, 1406, 1557, 1584, 1910, 2179, 2224, 2717, 3408, 3445, 3869, 4021] S_INNER 0 0xe20c34f6e9fd7c995c2d6c1844a1c4a842c304453cf9198b5b605e3d423eeec7459c816b69930e053dfe46434a82c059921c804e245218b670a6aa1f49ba8801c452b55a493baee390f9349ee6563f733de502b2790b762aa3c108d2744781425761c3b1d0acad52b1ae22175d9f35e160f6a9777443c942953217c2564ee2803836bed090e8211569d0ca6912299b87d28a2a831a14cd84a9218951b8408543afafc81448708a667aac5a285d68329e161c976290ce9994bcd2983a67b883c60d0c59ebc14574a7ffda1adcd95070e671c6c875f4ad27635afe683b59c44d077a65151e19a1400797d7d141441e086774400b9e1961421a3dd6fd50841e004 chunk_6 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((6 <<< 12) ||| idx12)) (evalSliceS ((6 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([1053, 1371, 1406, 1557, 1584, 1910, 2179, 2224, 2717, 3408, 3445, 3869, 4021] : List Nat) := by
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

private theorem baseQ_eq_7 : evalListXor B_OUTER.reverse 23 0 = 0x6eed4a7000 := by decide
private theorem baseS_eq_7 : evalListXor S_OUTER.reverse 23 0 = 0x3656421ac56fd9e5e4452cb13bc0131e39888d627c94466a36b19d18de120ef41d2704b3671a27827a502e0bc3e7f4e08b60713088e4a4ee3b4091ab937458907e653eeee40d8e45f2bd2ebde87823f332d29e28a68104656f97220c2d60f8140ad7d96afc9bf3b1edbd35d242c7fd44b5caad360a3b5b8625421a64c0b2be1836ee5e9cf9f3edbf0ae066907ef9264b916e721a54163a80c4f41e48828508444c1bb696ff7fbf4e99cdc886847c6b97a527c3617ad149dd3aec919b224d883c102a035ac79be76ded3ffabd5226d7a43dd4fd86c672e377b1e3e283900d4cb80f527a5201e61c402fa5fd7c1a01009e0f3c2c1d01901821a90567fd0e01200c := by decide
private theorem chunk_7_0 : checkChunk [395, 899, 1102, 1131, 1325, 1635, 2275, 2624, 2766, 3331] S_INNER_10 0 0x3656421ac56fd9e5e4452cb13bc0131e39888d627c94466a36b19d18de120ef41d2704b3671a27827a502e0bc3e7f4e08b60713088e4a4ee3b4091ab937458907e653eeee40d8e45f2bd2ebde87823f332d29e28a68104656f97220c2d60f8140ad7d96afc9bf3b1edbd35d242c7fd44b5caad360a3b5b8625421a64c0b2be1836ee5e9cf9f3edbf0ae066907ef9264b916e721a54163a80c4f41e48828508444c1bb696ff7fbf4e99cdc886847c6b97a527c3617ad149dd3aec919b224d883c102a035ac79be76ded3ffabd5226d7a43dd4fd86c672e377b1e3e283900d4cb80f527a5201e61c402fa5fd7c1a01009e0f3c2c1d01901821a90567fd0e01200c = true := by decide
private theorem chunk_7_1 : checkChunk [395, 899, 1102, 1131, 1325, 1635, 2275, 2624, 2766, 3331] S_INNER_10 1 0x7cbd69fc596b7bb7b65a9299a5e86a76a46b5897aff43f97c87c96af4f56a64817bc3ad338f6055e0c10b7454bd2d0bd0bfdaccc7285b7778893dfeb5bb1b29012d7d12bf6feb43a845a310cf180240c93fe4d1f6aeba06fe800a4d1810804347bb05b2880744f0e821214929c7524089a1d76b9ad8caee63548baf5b17400040a1850183ae3efaec9788d22c783146206069fd1212066e05af021ad02940a4c038505e8a6f3b792ce2a6d0075edd1a252088bf53c36a1c8195719d564ef8c0c12603c17c37a5365defd41c080e95e1b414487b40899435aadb5e3a5f7cb809802e1962d00fe0040bd2a30011620c00402ac409c00061041e828434410206084 = true := by decide
private theorem chunk_7_2 : checkChunk [395, 899, 1102, 1131, 1325, 1635, 2275, 2624, 2766, 3331] S_INNER_10 2 0x1525598b81001b61d45f0e318e9398fa00ebd0eb51a4c0fd0eae0a8517424c904a484c9b0684a32dbb4080da603524e6eea408d8c02427e06ff3c700c4998020702aee56119300009c6724a0c06544ab90f115340fdc956281bd3081a2640800292e0d908c1baa446bafec0f5f90e3501f95d24ac7c846549c1b0481254c4438346c0890050a920060982212a9f3d3a9930e156b701256381e020385011000005c194b368b0c086147e7656e0d82985575694e86124c8005133d8000c6b2a01000582a0136871400104069b9f734168a30888001df6a9120504604046ed78c005df7043f611c040056dd8d441e41e100755d806de19200000bdd08001e614080 = true := by decide
private theorem chunk_7_3 : checkChunk [395, 899, 1102, 1131, 1325, 1635, 2275, 2624, 2766, 3331] S_INNER_10 3 0x5fce726d1d04b9338640b01910bbe1929d08051e82c4b900f06301328606e42c40d372fb596881f1cd001994e80000bb6e39d5243a453479dc2089400c5c6a201c98019303603a7fea803b11d99d435431ddc603c3b63168062ab65c0e0cf42058498fd2f0f416fb0400cd4f81223a1c304209c5607fb3348c11a410548afa24089a0614c61a9011a300c9a01089e1800466f8a005240a5880063c60810102081387f848d28000bd1000c0e8fc1322608246061254ab68103086084e8010a4200212154c3266a0082382d2c425fb9f354c18fa331181310d4c100522091140205044e84060041800c45240391260219a78cdecece00408604af02cb900400008 = true := by decide
theorem chunk_7 : checkChunk [395, 899, 1102, 1131, 1325, 1635, 2275, 2624, 2766, 3331] S_INNER 0 0x3656421ac56fd9e5e4452cb13bc0131e39888d627c94466a36b19d18de120ef41d2704b3671a27827a502e0bc3e7f4e08b60713088e4a4ee3b4091ab937458907e653eeee40d8e45f2bd2ebde87823f332d29e28a68104656f97220c2d60f8140ad7d96afc9bf3b1edbd35d242c7fd44b5caad360a3b5b8625421a64c0b2be1836ee5e9cf9f3edbf0ae066907ef9264b916e721a54163a80c4f41e48828508444c1bb696ff7fbf4e99cdc886847c6b97a527c3617ad149dd3aec919b224d883c102a035ac79be76ded3ffabd5226d7a43dd4fd86c672e377b1e3e283900d4cb80f527a5201e61c402fa5fd7c1a01009e0f3c2c1d01901821a90567fd0e01200c = true := by
  have hx0 : (0x3656421ac56fd9e5e4452cb13bc0131e39888d627c94466a36b19d18de120ef41d2704b3671a27827a502e0bc3e7f4e08b60713088e4a4ee3b4091ab937458907e653eeee40d8e45f2bd2ebde87823f332d29e28a68104656f97220c2d60f8140ad7d96afc9bf3b1edbd35d242c7fd44b5caad360a3b5b8625421a64c0b2be1836ee5e9cf9f3edbf0ae066907ef9264b916e721a54163a80c4f41e48828508444c1bb696ff7fbf4e99cdc886847c6b97a527c3617ad149dd3aec919b224d883c102a035ac79be76ded3ffabd5226d7a43dd4fd86c672e377b1e3e283900d4cb80f527a5201e61c402fa5fd7c1a01009e0f3c2c1d01901821a90567fd0e01200c ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x1525598b81001b61d45f0e318e9398fa00ebd0eb51a4c0fd0eae0a8517424c904a484c9b0684a32dbb4080da603524e6eea408d8c02427e06ff3c700c4998020702aee56119300009c6724a0c06544ab90f115340fdc956281bd3081a2640800292e0d908c1baa446bafec0f5f90e3501f95d24ac7c846549c1b0481254c4438346c0890050a920060982212a9f3d3a9930e156b701256381e020385011000005c194b368b0c086147e7656e0d82985575694e86124c8005133d8000c6b2a01000582a0136871400104069b9f734168a30888001df6a9120504604046ed78c005df7043f611c040056dd8d441e41e100755d806de19200000bdd08001e614080 := by decide
  have hx1 : (0x3656421ac56fd9e5e4452cb13bc0131e39888d627c94466a36b19d18de120ef41d2704b3671a27827a502e0bc3e7f4e08b60713088e4a4ee3b4091ab937458907e653eeee40d8e45f2bd2ebde87823f332d29e28a68104656f97220c2d60f8140ad7d96afc9bf3b1edbd35d242c7fd44b5caad360a3b5b8625421a64c0b2be1836ee5e9cf9f3edbf0ae066907ef9264b916e721a54163a80c4f41e48828508444c1bb696ff7fbf4e99cdc886847c6b97a527c3617ad149dd3aec919b224d883c102a035ac79be76ded3ffabd5226d7a43dd4fd86c672e377b1e3e283900d4cb80f527a5201e61c402fa5fd7c1a01009e0f3c2c1d01901821a90567fd0e01200c ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x7cbd69fc596b7bb7b65a9299a5e86a76a46b5897aff43f97c87c96af4f56a64817bc3ad338f6055e0c10b7454bd2d0bd0bfdaccc7285b7778893dfeb5bb1b29012d7d12bf6feb43a845a310cf180240c93fe4d1f6aeba06fe800a4d1810804347bb05b2880744f0e821214929c7524089a1d76b9ad8caee63548baf5b17400040a1850183ae3efaec9788d22c783146206069fd1212066e05af021ad02940a4c038505e8a6f3b792ce2a6d0075edd1a252088bf53c36a1c8195719d564ef8c0c12603c17c37a5365defd41c080e95e1b414487b40899435aadb5e3a5f7cb809802e1962d00fe0040bd2a30011620c00402ac409c00061041e828434410206084 := by decide
  have hx2 : (0x1525598b81001b61d45f0e318e9398fa00ebd0eb51a4c0fd0eae0a8517424c904a484c9b0684a32dbb4080da603524e6eea408d8c02427e06ff3c700c4998020702aee56119300009c6724a0c06544ab90f115340fdc956281bd3081a2640800292e0d908c1baa446bafec0f5f90e3501f95d24ac7c846549c1b0481254c4438346c0890050a920060982212a9f3d3a9930e156b701256381e020385011000005c194b368b0c086147e7656e0d82985575694e86124c8005133d8000c6b2a01000582a0136871400104069b9f734168a30888001df6a9120504604046ed78c005df7043f611c040056dd8d441e41e100755d806de19200000bdd08001e614080 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x5fce726d1d04b9338640b01910bbe1929d08051e82c4b900f06301328606e42c40d372fb596881f1cd001994e80000bb6e39d5243a453479dc2089400c5c6a201c98019303603a7fea803b11d99d435431ddc603c3b63168062ab65c0e0cf42058498fd2f0f416fb0400cd4f81223a1c304209c5607fb3348c11a410548afa24089a0614c61a9011a300c9a01089e1800466f8a005240a5880063c60810102081387f848d28000bd1000c0e8fc1322608246061254ab68103086084e8010a4200212154c3266a0082382d2c425fb9f354c18fa331181310d4c100522091140205044e84060041800c45240391260219a78cdecece00408604af02cb900400008 := by decide
  have h01 : checkChunk [395, 899, 1102, 1131, 1325, 1635, 2275, 2624, 2766, 3331] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x3656421ac56fd9e5e4452cb13bc0131e39888d627c94466a36b19d18de120ef41d2704b3671a27827a502e0bc3e7f4e08b60713088e4a4ee3b4091ab937458907e653eeee40d8e45f2bd2ebde87823f332d29e28a68104656f97220c2d60f8140ad7d96afc9bf3b1edbd35d242c7fd44b5caad360a3b5b8625421a64c0b2be1836ee5e9cf9f3edbf0ae066907ef9264b916e721a54163a80c4f41e48828508444c1bb696ff7fbf4e99cdc886847c6b97a527c3617ad149dd3aec919b224d883c102a035ac79be76ded3ffabd5226d7a43dd4fd86c672e377b1e3e283900d4cb80f527a5201e61c402fa5fd7c1a01009e0f3c2c1d01901821a90567fd0e01200c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_7_0, by rw [hx1]; exact chunk_7_1⟩
  have h23 : checkChunk [395, 899, 1102, 1131, 1325, 1635, 2275, 2624, 2766, 3331] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x1525598b81001b61d45f0e318e9398fa00ebd0eb51a4c0fd0eae0a8517424c904a484c9b0684a32dbb4080da603524e6eea408d8c02427e06ff3c700c4998020702aee56119300009c6724a0c06544ab90f115340fdc956281bd3081a2640800292e0d908c1baa446bafec0f5f90e3501f95d24ac7c846549c1b0481254c4438346c0890050a920060982212a9f3d3a9930e156b701256381e020385011000005c194b368b0c086147e7656e0d82985575694e86124c8005133d8000c6b2a01000582a0136871400104069b9f734168a30888001df6a9120504604046ed78c005df7043f611c040056dd8d441e41e100755d806de19200000bdd08001e614080 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_7_2, by rw [hx2]; exact chunk_7_3⟩
  change checkChunk [395, 899, 1102, 1131, 1325, 1635, 2275, 2624, 2766, 3331] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x3656421ac56fd9e5e4452cb13bc0131e39888d627c94466a36b19d18de120ef41d2704b3671a27827a502e0bc3e7f4e08b60713088e4a4ee3b4091ab937458907e653eeee40d8e45f2bd2ebde87823f332d29e28a68104656f97220c2d60f8140ad7d96afc9bf3b1edbd35d242c7fd44b5caad360a3b5b8625421a64c0b2be1836ee5e9cf9f3edbf0ae066907ef9264b916e721a54163a80c4f41e48828508444c1bb696ff7fbf4e99cdc886847c6b97a527c3617ad149dd3aec919b224d883c102a035ac79be76ded3ffabd5226d7a43dd4fd86c672e377b1e3e283900d4cb80f527a5201e61c402fa5fd7c1a01009e0f3c2c1d01901821a90567fd0e01200c = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_7_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (395, 0x36ae5a7d18, [0, 1, 4, 61, 41, 7, 24, 12, 10, 20, 53, 22, 54], [0, 1, 4, 61, 41, 7, 24, 10, 38, 46, 50, 53, 58], [0, 1, 4, 61, 41, 7, 24, 10, 38, 46, 50, 53, 14, 20]),
  (899, 0xecba4d7c1c, [0, 1, 2, 50, 10, 81, 4, 9, 68, 80, 58], [0, 1, 2, 50, 10, 81, 4, 9, 20, 68, 80], [0, 1, 2, 50, 10, 81, 4, 9, 68, 80, 58]),
  (1102, 0x8599b87722, [0, 1, 3, 5, 6, 22, 25, 34, 66, 23, 37], [0, 1, 3, 5, 6, 22, 25, 34, 66, 23, 37], [0, 1, 3, 5, 6, 22, 25, 34, 66, 23, 37]),
  (1131, 0x895a3c7d62, [0, 1, 3, 12, 16, 25, 14, 31, 37, 53, 63, 48, 49, 44], [0, 1, 3, 12, 16, 25, 14, 54, 84, 49, 55, 53, 63], [0, 1, 3, 12, 16, 25, 14, 54, 31, 49, 84, 37, 53]),
  (1325, 0x33704a7b4a, [0, 1, 2, 31, 3, 73, 9, 15, 24, 62], [0, 1, 2, 31, 3, 73, 9, 15, 24, 62], [0, 1, 2, 31, 3, 73, 9, 15, 24, 62]),
  (1635, 0x534e2b7c66, [0, 1, 2, 54, 3, 71, 18, 25, 34, 68, 58, 80], [0, 1, 2, 54, 3, 71, 34, 25, 68, 58, 80], [0, 1, 2, 72, 3, 5, 33, 41, 14, 80, 54, 58, 68]),
  (2275, 0x1317bd7c71, [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58]),
  (2624, 0x1d40ed7025, [0, 3, 4, 8, 39, 5, 22, 68, 14, 82, 24, 57, 9, 10], [0, 3, 4, 8, 39, 5, 22, 7, 15, 24, 82, 57, 21], [0, 3, 4, 8, 39, 5, 22, 7, 68, 14, 10, 57, 78, 84]),
  (2766, 0xc5c02e7735, [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58]),
  (3331, 0xace3db7c0b, [0, 4, 15, 62, 16, 17, 40, 58, 68, 80], [0, 4, 15, 62, 16, 17, 37, 21, 18, 68, 49, 80, 41], [0, 4, 15, 62, 16, 17, 37, 40, 33, 58, 68, 80]),
]
private theorem chunk_7_hits_killed :
    ([395, 899, 1102, 1131, 1325, 1635, 2275, 2624, 2766, 3331]).all (fun idx12 =>
      chunk_7_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x6eed4a7000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((7 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x6eed4a7000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 7 = 23 from rfl, baseQ_eq_7]
  have hseq : evalSliceS ((7 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x3656421ac56fd9e5e4452cb13bc0131e39888d627c94466a36b19d18de120ef41d2704b3671a27827a502e0bc3e7f4e08b60713088e4a4ee3b4091ab937458907e653eeee40d8e45f2bd2ebde87823f332d29e28a68104656f97220c2d60f8140ad7d96afc9bf3b1edbd35d242c7fd44b5caad360a3b5b8625421a64c0b2be1836ee5e9cf9f3edbf0ae066907ef9264b916e721a54163a80c4f41e48828508444c1bb696ff7fbf4e99cdc886847c6b97a527c3617ad149dd3aec919b224d883c102a035ac79be76ded3ffabd5226d7a43dd4fd86c672e377b1e3e283900d4cb80f527a5201e61c402fa5fd7c1a01009e0f3c2c1d01901821a90567fd0e01200c := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 7 = 23 from rfl, baseS_eq_7]
  have hcc := checkChunk_spec [395, 899, 1102, 1131, 1325, 1635, 2275, 2624, 2766, 3331] S_INNER 0 0x3656421ac56fd9e5e4452cb13bc0131e39888d627c94466a36b19d18de120ef41d2704b3671a27827a502e0bc3e7f4e08b60713088e4a4ee3b4091ab937458907e653eeee40d8e45f2bd2ebde87823f332d29e28a68104656f97220c2d60f8140ad7d96afc9bf3b1edbd35d242c7fd44b5caad360a3b5b8625421a64c0b2be1836ee5e9cf9f3edbf0ae066907ef9264b916e721a54163a80c4f41e48828508444c1bb696ff7fbf4e99cdc886847c6b97a527c3617ad149dd3aec919b224d883c102a035ac79be76ded3ffabd5226d7a43dd4fd86c672e377b1e3e283900d4cb80f527a5201e61c402fa5fd7c1a01009e0f3c2c1d01901821a90567fd0e01200c chunk_7 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((7 <<< 12) ||| idx12)) (evalSliceS ((7 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([395, 899, 1102, 1131, 1325, 1635, 2275, 2624, 2766, 3331] : List Nat) := by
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

private theorem baseQ_eq_8 : evalListXor B_OUTER.reverse 24 0 = 0xd701988000 := by decide
private theorem baseS_eq_8 : evalListXor S_OUTER.reverse 24 0 = 0x235ccd3b400192e1915d1f790120648ba9a760cb749c890217c08168ff70ace003528092c2e8085d11e085c466b47a23577400fc02053c8cc7292183c47010500f1d5129a6f60cee1ed219501245f28c9a041c35492231056d3c250c0c6828205926f3ca3b900294000754678b957487b048e43a3ea98342b972b92ad0b454a400a69206c081638940222809aad562031068fe605104602cccb2206a93950ad4028b0180af17fd92ae1d23f14b47d52460514a1a2eb37ad80b5e19c34035d85c3567050751024df9dfb78c93240766b04008253151d951d4a9b5e3c3e144547825872f3460fe126143da25d69801019c2d36acda6016122160f067c79821a098 := by decide
private theorem chunk_8_0 : checkChunk [51, 105, 571, 874, 1026, 1065, 1135, 1137, 1223, 1338, 2090, 2202, 2242, 2244, 2650, 2758, 2884, 3182, 3200, 3206, 3314, 3332, 3467, 3562, 3762, 3794, 3807] S_INNER_10 0 0x235ccd3b400192e1915d1f790120648ba9a760cb749c890217c08168ff70ace003528092c2e8085d11e085c466b47a23577400fc02053c8cc7292183c47010500f1d5129a6f60cee1ed219501245f28c9a041c35492231056d3c250c0c6828205926f3ca3b900294000754678b957487b048e43a3ea98342b972b92ad0b454a400a69206c081638940222809aad562031068fe605104602cccb2206a93950ad4028b0180af17fd92ae1d23f14b47d52460514a1a2eb37ad80b5e19c34035d85c3567050751024df9dfb78c93240766b04008253151d951d4a9b5e3c3e144547825872f3460fe126143da25d69801019c2d36acda6016122160f067c79821a098 = true := by decide
private theorem chunk_8_1 : checkChunk [51, 105, 571, 874, 1026, 1065, 1135, 1137, 1223, 1338, 2090, 2202, 2242, 2244, 2650, 2758, 2884, 3182, 3200, 3206, 3314, 3332, 3467, 3562, 3762, 3794, 3807] S_INNER_10 1 0x69b7e6dddc0530b3c342a1519f081de33444b53ea7fcf0ffe90d8adf6e34045c09c9bef29d042a8167a01c8aee815e7ed7e9dd00f8642f1574fa6fc30cb5fa5063afbeecb4053691683506e10bbdf5733b28cf028548950feaaba3d1a000d40028417188477fbe2b6fa875275527adcb9f9f3fb5991e7622a97819bba172eab83c509c820391619883bac3bb13af502a870013ab24323c4c52b61f8f138408dc4d15b2fef69bf54ef9fa8677bad66f11977e028e685492cd28e5918d0697dc6c372d3a4a55e3f9f1ec7537eef6c8ef0f3c985f039f32f1f9b5e3e2e5868298582834c34b61e60e61d155e8ab9420c10620a6c05b61801a4121dd437e8600e010 = true := by decide
private theorem chunk_8_2 : checkChunk [51, 105, 571, 874, 1026, 1065, 1135, 1137, 1223, 1338, 2090, 2202, 2242, 2244, 2650, 2758, 2884, 3182, 3200, 3206, 3314, 3332, 3467, 3562, 3762, 3794, 3807] S_INNER_10 2 0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014 = true := by decide
private theorem chunk_8_3 : checkChunk [51, 105, 571, 874, 1026, 1065, 1135, 1137, 1223, 1338, 2090, 2202, 2242, 2244, 2650, 2758, 2884, 3182, 3200, 3206, 3314, 3332, 3467, 3562, 3762, 3794, 3807] S_INNER_10 3 0x4ac4fd4c986af237f35883d12a5b96070d27e8b78acc7668d1121d42a76446385ea6f6dafc9aae2ea6b0b25b4d538e78b22da4e8b0a4ac1b204939685b5822e06de06e54419bb8d406ef0cfc23a0922b990b441e2c1504080481b15c2f0424140bb8a57237ffe7dee9baacfa4870b3df35c040c954ed6bf01021075e448c10983ed2ca8eff681e27e9c28739c4a5a5c8856074da003650f488400242901100985d174f5e82e8426127d02b9f33289cd347308f6900c95b1501348016e268f440275f1311a4ff0a9c110aa4ea53da2e2131c42284862a83ae54460462785858e07a91bd26011c1621a82d9893906020985ac76c2b8182026083052c839660809c = true := by decide
theorem chunk_8 : checkChunk [51, 105, 571, 874, 1026, 1065, 1135, 1137, 1223, 1338, 2090, 2202, 2242, 2244, 2650, 2758, 2884, 3182, 3200, 3206, 3314, 3332, 3467, 3562, 3762, 3794, 3807] S_INNER 0 0x235ccd3b400192e1915d1f790120648ba9a760cb749c890217c08168ff70ace003528092c2e8085d11e085c466b47a23577400fc02053c8cc7292183c47010500f1d5129a6f60cee1ed219501245f28c9a041c35492231056d3c250c0c6828205926f3ca3b900294000754678b957487b048e43a3ea98342b972b92ad0b454a400a69206c081638940222809aad562031068fe605104602cccb2206a93950ad4028b0180af17fd92ae1d23f14b47d52460514a1a2eb37ad80b5e19c34035d85c3567050751024df9dfb78c93240766b04008253151d951d4a9b5e3c3e144547825872f3460fe126143da25d69801019c2d36acda6016122160f067c79821a098 = true := by
  have hx0 : (0x235ccd3b400192e1915d1f790120648ba9a760cb749c890217c08168ff70ace003528092c2e8085d11e085c466b47a23577400fc02053c8cc7292183c47010500f1d5129a6f60cee1ed219501245f28c9a041c35492231056d3c250c0c6828205926f3ca3b900294000754678b957487b048e43a3ea98342b972b92ad0b454a400a69206c081638940222809aad562031068fe605104602cccb2206a93950ad4028b0180af17fd92ae1d23f14b47d52460514a1a2eb37ad80b5e19c34035d85c3567050751024df9dfb78c93240766b04008253151d951d4a9b5e3c3e144547825872f3460fe126143da25d69801019c2d36acda6016122160f067c79821a098 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014 := by decide
  have hx1 : (0x235ccd3b400192e1915d1f790120648ba9a760cb749c890217c08168ff70ace003528092c2e8085d11e085c466b47a23577400fc02053c8cc7292183c47010500f1d5129a6f60cee1ed219501245f28c9a041c35492231056d3c250c0c6828205926f3ca3b900294000754678b957487b048e43a3ea98342b972b92ad0b454a400a69206c081638940222809aad562031068fe605104602cccb2206a93950ad4028b0180af17fd92ae1d23f14b47d52460514a1a2eb37ad80b5e19c34035d85c3567050751024df9dfb78c93240766b04008253151d951d4a9b5e3c3e144547825872f3460fe126143da25d69801019c2d36acda6016122160f067c79821a098 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x69b7e6dddc0530b3c342a1519f081de33444b53ea7fcf0ffe90d8adf6e34045c09c9bef29d042a8167a01c8aee815e7ed7e9dd00f8642f1574fa6fc30cb5fa5063afbeecb4053691683506e10bbdf5733b28cf028548950feaaba3d1a000d40028417188477fbe2b6fa875275527adcb9f9f3fb5991e7622a97819bba172eab83c509c820391619883bac3bb13af502a870013ab24323c4c52b61f8f138408dc4d15b2fef69bf54ef9fa8677bad66f11977e028e685492cd28e5918d0697dc6c372d3a4a55e3f9f1ec7537eef6c8ef0f3c985f039f32f1f9b5e3e2e5868298582834c34b61e60e61d155e8ab9420c10620a6c05b61801a4121dd437e8600e010 := by decide
  have hx2 : (0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x4ac4fd4c986af237f35883d12a5b96070d27e8b78acc7668d1121d42a76446385ea6f6dafc9aae2ea6b0b25b4d538e78b22da4e8b0a4ac1b204939685b5822e06de06e54419bb8d406ef0cfc23a0922b990b441e2c1504080481b15c2f0424140bb8a57237ffe7dee9baacfa4870b3df35c040c954ed6bf01021075e448c10983ed2ca8eff681e27e9c28739c4a5a5c8856074da003650f488400242901100985d174f5e82e8426127d02b9f33289cd347308f6900c95b1501348016e268f440275f1311a4ff0a9c110aa4ea53da2e2131c42284862a83ae54460462785858e07a91bd26011c1621a82d9893906020985ac76c2b8182026083052c839660809c := by decide
  have h01 : checkChunk [51, 105, 571, 874, 1026, 1065, 1135, 1137, 1223, 1338, 2090, 2202, 2242, 2244, 2650, 2758, 2884, 3182, 3200, 3206, 3314, 3332, 3467, 3562, 3762, 3794, 3807] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x235ccd3b400192e1915d1f790120648ba9a760cb749c890217c08168ff70ace003528092c2e8085d11e085c466b47a23577400fc02053c8cc7292183c47010500f1d5129a6f60cee1ed219501245f28c9a041c35492231056d3c250c0c6828205926f3ca3b900294000754678b957487b048e43a3ea98342b972b92ad0b454a400a69206c081638940222809aad562031068fe605104602cccb2206a93950ad4028b0180af17fd92ae1d23f14b47d52460514a1a2eb37ad80b5e19c34035d85c3567050751024df9dfb78c93240766b04008253151d951d4a9b5e3c3e144547825872f3460fe126143da25d69801019c2d36acda6016122160f067c79821a098 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_8_0, by rw [hx1]; exact chunk_8_1⟩
  have h23 : checkChunk [51, 105, 571, 874, 1026, 1065, 1135, 1137, 1223, 1338, 2090, 2202, 2242, 2244, 2650, 2758, 2884, 3182, 3200, 3206, 3314, 3332, 3467, 3562, 3762, 3794, 3807] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x2fd6aa046e5065a1473df9b473ef6f90c43d4259ac0f952fdf16f53620ee84543dc8baa3768cf2d0f02b15c566aa2532b079144ac5bf82939a7728939dc8e001528191536882ab7008134d3a5895d438279729e07fa00283163781836cd8347adf27304b105b6186158dba96c26a931a179b46f35a9e90002ba7cf354aae840224c40a3c781c362a5a6c8b7ddf97e11208991175000c9416443da7100002901289fc20db644abd70378e19c2b926e6b01fc7fd462eb300228f0858a4caf07025152c5ca01ebe9422c81f978115a79e4d5458b648c12383481005441f9e94c07722515900040a213aa255ee9c41e002575700aa80140a00c228083a8841c014 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_8_2, by rw [hx2]; exact chunk_8_3⟩
  change checkChunk [51, 105, 571, 874, 1026, 1065, 1135, 1137, 1223, 1338, 2090, 2202, 2242, 2244, 2650, 2758, 2884, 3182, 3200, 3206, 3314, 3332, 3467, 3562, 3762, 3794, 3807] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x235ccd3b400192e1915d1f790120648ba9a760cb749c890217c08168ff70ace003528092c2e8085d11e085c466b47a23577400fc02053c8cc7292183c47010500f1d5129a6f60cee1ed219501245f28c9a041c35492231056d3c250c0c6828205926f3ca3b900294000754678b957487b048e43a3ea98342b972b92ad0b454a400a69206c081638940222809aad562031068fe605104602cccb2206a93950ad4028b0180af17fd92ae1d23f14b47d52460514a1a2eb37ad80b5e19c34035d85c3567050751024df9dfb78c93240766b04008253151d951d4a9b5e3c3e144547825872f3460fe126143da25d69801019c2d36acda6016122160f067c79821a098 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_8_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (51, 0xcd1f998cc0, [0, 1, 7, 47, 72, 74, 79], [0, 1, 7, 47, 72, 74, 79], [0, 1, 7, 47, 72, 74, 79]),
  (105, 0xb706988960, [0, 5, 7, 24, 58, 9, 20, 59, 84, 79, 52, 77], [0, 5, 7, 24, 58, 9, 20, 59, 84, 79, 52, 77], [0, 5, 7, 24, 58, 9, 20, 59, 84, 79, 52, 77]),
  (571, 0x170b8e8dc4, [0, 1, 5, 25, 58, 7, 75, 47, 72, 74, 79], [0, 1, 5, 25, 58, 7, 75, 47, 72, 74, 79], [0, 1, 5, 25, 58, 7, 75, 47, 72, 74, 79]),
  (874, 0xe2c38f856c, [0, 1, 4, 8, 30, 5, 38, 66, 11, 25, 43, 58], [0, 1, 4, 8, 30, 5, 38, 66, 11, 25, 43, 58], [0, 1, 4, 8, 30, 5, 38, 66, 11, 25, 43, 58]),
  (1026, 0x50b1ee8402, [0, 1, 5, 25, 6, 62, 14, 72, 64, 40, 78, 68], [0, 1, 5, 25, 6, 62, 31, 68, 81, 64, 14], [0, 1, 5, 32, 6, 14, 68, 64, 78]),
  (1065, 0x5360b98942, [0, 4, 7, 59, 10, 47, 82, 57, 84], [0, 4, 7, 9, 15, 20, 10, 19, 84, 38, 28, 59], [0, 4, 7, 9, 15, 20, 10, 47, 17, 57, 84]),
  (1135, 0xafd11b8f62, [0, 1, 5, 82, 6, 14, 64, 68, 78], [0, 1, 5, 23, 66, 25, 6, 9, 44, 14, 64, 7], [0, 1, 5, 23, 66, 25, 6, 78, 9, 44, 64, 68]),
  (1137, 0x67c65d88e2, [0, 6, 14, 15, 29, 30, 71, 48, 63], [0, 6, 14, 15, 29, 30, 71, 48, 63], [0, 6, 14, 15, 29, 30, 71, 48, 63]),
  (1223, 0x6c124b8e32, [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80], [0, 4, 6, 54, 58, 68, 80]),
  (1338, 0xc57eef85ca, [0, 2, 9, 14, 7, 12, 17, 27, 24, 75, 41, 58], [0, 2, 9, 14, 7, 62, 15, 63, 12, 24, 41, 58, 46], [0, 2, 9, 14, 7, 15, 59, 62, 12, 31, 19, 75, 58, 27]),
  (2090, 0xd7f5fc8541, [0, 2, 8, 16, 36, 53, 12, 23, 51, 81, 58, 39], [0, 2, 8, 16, 36, 53, 12, 50, 58, 17, 40, 23, 31], [0, 2, 8, 19, 12, 23, 51, 81, 40, 74, 37, 58, 16]),
  (2202, 0xdf9fa8591, [0, 1, 9, 21, 63, 59, 49, 84, 14, 20, 58, 66, 43, 25], [0, 1, 9, 21, 63, 49, 53, 59, 14, 20, 25, 58, 17], [0, 1, 9, 21, 63, 59, 14, 20, 58, 25, 66, 43]),
  (2242, 0x395f1e8431, [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71], [0, 2, 5, 41, 42, 71]),
  (2244, 0xe8870e8231, [0, 2, 6, 8, 12, 14, 72, 27, 29, 40, 34], [0, 2, 6, 8, 12, 25, 29, 40, 27, 34], [0, 2, 6, 8, 12, 14, 72, 27, 40, 29, 34]),
  (2650, 0xf3dc8c85a5, [0, 1, 5, 25, 43, 66, 58], [0, 1, 5, 25, 43, 66, 58], [0, 1, 5, 25, 43, 66, 58]),
  (2758, 0xa2e63f8635, [0, 5, 7, 24, 58, 9, 14, 20, 67], [0, 5, 7, 24, 58, 9, 14, 20, 67], [0, 5, 7, 24, 58, 9, 14, 20, 67]),
  (2884, 0x7d501e822d, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
  (3182, 0xacf4288763, [0, 4, 5, 54, 8, 10, 73, 19, 59, 9, 63], [0, 4, 5, 51, 68, 64, 8, 31, 25, 59, 63, 43], [0, 4, 5, 51, 68, 64, 8, 31, 43, 73, 9, 63]),
  (3200, 0x9386da8013, [0, 4, 5, 80, 8, 20, 79, 84, 47, 74, 72], [0, 4, 5, 17, 68, 78, 8, 36, 79, 20, 72, 47], [0, 4, 5, 17, 68, 78, 8, 36, 28, 33, 47, 65, 74]),
  (3206, 0x425eca8613, [0, 3, 7, 34, 13, 17, 9, 14, 20, 67], [0, 3, 7, 34, 13, 17, 9, 14, 20, 67], [0, 3, 7, 34, 13, 17, 9, 14, 20, 67]),
  (3314, 0xfdce9b84f3, [0, 1, 5, 25, 58, 7, 24, 50, 28, 14, 47, 78, 75], [0, 1, 5, 25, 58, 7, 24, 50, 28, 14, 68, 78, 27], [0, 1, 5, 25, 58, 7, 24, 50, 28, 14, 68, 78, 27]),
  (3332, 0x9de8eb820b, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
  (3467, 0x1c57da8d1b, [0, 8, 12, 17, 34, 14, 19, 25, 72], [0, 8, 12, 17, 34, 14, 19, 25, 72], [0, 8, 12, 17, 34, 14, 19, 25, 72]),
  (3562, 0xa29a19857b, [0, 2, 4, 9, 73, 5, 39, 6, 18, 41, 76], [0, 2, 4, 9, 73, 5, 39, 6, 18, 41, 76], [0, 2, 4, 9, 73, 5, 39, 6, 18, 41, 76]),
  (3762, 0xd479fd84d7, [0, 1, 3, 18, 4, 5, 9, 78, 64, 68, 14], [0, 1, 3, 26, 70, 30, 5, 48, 68, 78, 64], [0, 1, 3, 18, 4, 5, 9, 68, 64, 78, 14]),
  (3794, 0x338bcc84b7, [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14]),
  (3807, 0x2b19088fb7, [0, 1, 5, 25, 58, 6, 61, 18, 64, 68, 14, 78], [0, 1, 5, 25, 58, 6, 61, 18, 64, 68, 14, 78], [0, 1, 5, 25, 58, 6, 61, 18, 64, 68, 14, 78]),
]
private theorem chunk_8_hits_killed :
    ([51, 105, 571, 874, 1026, 1065, 1135, 1137, 1223, 1338, 2090, 2202, 2242, 2244, 2650, 2758, 2884, 3182, 3200, 3206, 3314, 3332, 3467, 3562, 3762, 3794, 3807]).all (fun idx12 =>
      chunk_8_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0xd701988000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((8 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xd701988000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 8 = 24 from rfl, baseQ_eq_8]
  have hseq : evalSliceS ((8 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x235ccd3b400192e1915d1f790120648ba9a760cb749c890217c08168ff70ace003528092c2e8085d11e085c466b47a23577400fc02053c8cc7292183c47010500f1d5129a6f60cee1ed219501245f28c9a041c35492231056d3c250c0c6828205926f3ca3b900294000754678b957487b048e43a3ea98342b972b92ad0b454a400a69206c081638940222809aad562031068fe605104602cccb2206a93950ad4028b0180af17fd92ae1d23f14b47d52460514a1a2eb37ad80b5e19c34035d85c3567050751024df9dfb78c93240766b04008253151d951d4a9b5e3c3e144547825872f3460fe126143da25d69801019c2d36acda6016122160f067c79821a098 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 8 = 24 from rfl, baseS_eq_8]
  have hcc := checkChunk_spec [51, 105, 571, 874, 1026, 1065, 1135, 1137, 1223, 1338, 2090, 2202, 2242, 2244, 2650, 2758, 2884, 3182, 3200, 3206, 3314, 3332, 3467, 3562, 3762, 3794, 3807] S_INNER 0 0x235ccd3b400192e1915d1f790120648ba9a760cb749c890217c08168ff70ace003528092c2e8085d11e085c466b47a23577400fc02053c8cc7292183c47010500f1d5129a6f60cee1ed219501245f28c9a041c35492231056d3c250c0c6828205926f3ca3b900294000754678b957487b048e43a3ea98342b972b92ad0b454a400a69206c081638940222809aad562031068fe605104602cccb2206a93950ad4028b0180af17fd92ae1d23f14b47d52460514a1a2eb37ad80b5e19c34035d85c3567050751024df9dfb78c93240766b04008253151d951d4a9b5e3c3e144547825872f3460fe126143da25d69801019c2d36acda6016122160f067c79821a098 chunk_8 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((8 <<< 12) ||| idx12)) (evalSliceS ((8 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([51, 105, 571, 874, 1026, 1065, 1135, 1137, 1223, 1338, 2090, 2202, 2242, 2244, 2650, 2758, 2884, 3182, 3200, 3206, 3314, 3332, 3467, 3562, 3762, 3794, 3807] : List Nat) := by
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

private theorem baseQ_eq_9 : evalListXor B_OUTER.reverse 25 0 = 0x4a7beb9000 := by decide
private theorem baseS_eq_9 : evalListXor S_OUTER.reverse 25 0 = 0x1b2a4c6eebf19ccde0dae509beaa6bdf1403dded5bc75ef094c71993f5414cf86a2c4c37136b1f3f386f4fab91fba2c64535b9c868a4b9e99b63da89a39fe0406d3d4492e6683845d560a4a41458b2889b08d236c8338202a897178d064ca8207687369bda013bf0c6a08394bc8b7a9d138d239b43d6e450b56382323562049435cba777307c0c271c5f423f450eddf0fc2e2ed234b3167442d426b70a940ac4746a4b9714ef4a7a507a2ed54aed3d9a2417400d7d6eda9c7a7fa1dbc403d85c459dc3c32a8dfdde4d75d783bbb4b61a1ac0b430c8e160d52df9e7c3c4d55c105d73043780821a211502a5be9641e184554e807e80101e216a286fef9e616090 := by decide
private theorem chunk_9_0 : checkChunk [220, 425, 545, 639, 814, 900, 924, 996, 1414, 1573, 1902, 1920, 1963, 2320, 2547, 2839, 2895, 3332, 3428, 3480, 3644, 3724, 3794, 3881, 4039] S_INNER_10 0 0x1b2a4c6eebf19ccde0dae509beaa6bdf1403dded5bc75ef094c71993f5414cf86a2c4c37136b1f3f386f4fab91fba2c64535b9c868a4b9e99b63da89a39fe0406d3d4492e6683845d560a4a41458b2889b08d236c8338202a897178d064ca8207687369bda013bf0c6a08394bc8b7a9d138d239b43d6e450b56382323562049435cba777307c0c271c5f423f450eddf0fc2e2ed234b3167442d426b70a940ac4746a4b9714ef4a7a507a2ed54aed3d9a2417400d7d6eda9c7a7fa1dbc403d85c459dc3c32a8dfdde4d75d783bbb4b61a1ac0b430c8e160d52df9e7c3c4d55c105d73043780821a211502a5be9641e184554e807e80101e216a286fef9e616090 = true := by decide
private theorem chunk_9_1 : checkChunk [220, 425, 545, 639, 814, 900, 924, 996, 1414, 1573, 1902, 1920, 1963, 2320, 2547, 2839, 2895, 3332, 3428, 3480, 3644, 3724, 3794, 3881, 4039] S_INNER_10 1 0x51c1678877f53e9fb2c55b21208212b789e0081888a7270d6a0a12246405e44460b772574c873de34e2fd6e519ce869bc5a8643492c5aa7028b094c96b5a0a40018fab57f49b023aa387bb150da0b5773a240101045926082f009150aa24540007e0b4d9a6ee874fa90fa2d46239a3d13c5af814e4611130a56922a344a4ba88093da9f3f36c0e36dfc7a98dfc74efd96b46c31941854a14dcd019528a8508cc3bf4f8e94d6342a6079d8b53bb7c87afd33808993b89328959c4299582a1dc6c47d7fc8e2e6c49d67eb76cfe697b3fa56650ce02060ac0f831afe6e5a313903050c0e848819a0621878d68c39a60211e58deecff818616412b054b5680402018 = true := by decide
private theorem chunk_9_2 : checkChunk [220, 425, 545, 639, 814, 900, 924, 996, 1414, 1573, 1902, 1920, 1963, 2320, 2547, 2839, 2895, 3332, 3428, 3480, 3644, 3724, 3794, 3881, 4039] S_INNER_10 2 0x385957ffaf9e5e49d0c0c7890bf9e03b2d60806476f7d867acd88e0e3c110e9c3d43041f72f59b90f97fe17a322972c020f1c02020643ae7cfd08c22f47238f06372942a13f6b600bbbaaeb93c45d5d0392b592a616e130546bd050089485834557ee261aa81620540b25a49a1dc6489b9d25ce78e25f9820c3a9cd7d09cfeb43749f17bcc857398762706bd92042812fe4e49a310b77acc98223b7a890102806468b637609cfd558e50833dc313ce58f459cdea15f3134453aeb04020fcf07055efea98db910eb3b00a44871ea67734179cc9b7d1f91282cc5c01443a0f9ca80fd67a5ae07802616c7ad5869201001a2f2f2c0e60120600c8f000128e01001c = true := by decide
private theorem chunk_9_3 : checkChunk [220, 425, 545, 639, 814, 900, 924, 996, 1414, 1573, 1902, 1920, 1963, 2320, 2547, 2839, 2895, 3332, 3428, 3480, 3644, 3724, 3794, 3881, 4039] S_INNER_10 3 0x72b27c19339afc1b82df79a195d19953b0835591a597a19a521585b9ad55a62037d83a7f2d19b94c8f3f7834ba1c569da06c1ddcda05297e7c03c2623cb7d2f00fc07bef01058c7fcd5db10825bdd22f98078a1dad04b70fc12a83dd2520a41424196023d66edeba2f1d7b097f6ebdc59605876829920ce21c303c46a15a40a80bbfffff0f957189b5bfed0f2b7e1a3b6926a468658126ac0626049f091000882bf605493910f589d9b726bb3282746d0376857e5314fb517015380e665ef44057a5d5d5df70babb83c8fffacc69fe8b6b0cb3851f12b2afd00a00625dc9508802659625e1601e61fef518fb9e20c08022bf408f61840e6089dd24ab90204094 = true := by decide
theorem chunk_9 : checkChunk [220, 425, 545, 639, 814, 900, 924, 996, 1414, 1573, 1902, 1920, 1963, 2320, 2547, 2839, 2895, 3332, 3428, 3480, 3644, 3724, 3794, 3881, 4039] S_INNER 0 0x1b2a4c6eebf19ccde0dae509beaa6bdf1403dded5bc75ef094c71993f5414cf86a2c4c37136b1f3f386f4fab91fba2c64535b9c868a4b9e99b63da89a39fe0406d3d4492e6683845d560a4a41458b2889b08d236c8338202a897178d064ca8207687369bda013bf0c6a08394bc8b7a9d138d239b43d6e450b56382323562049435cba777307c0c271c5f423f450eddf0fc2e2ed234b3167442d426b70a940ac4746a4b9714ef4a7a507a2ed54aed3d9a2417400d7d6eda9c7a7fa1dbc403d85c459dc3c32a8dfdde4d75d783bbb4b61a1ac0b430c8e160d52df9e7c3c4d55c105d73043780821a211502a5be9641e184554e807e80101e216a286fef9e616090 = true := by
  have hx0 : (0x1b2a4c6eebf19ccde0dae509beaa6bdf1403dded5bc75ef094c71993f5414cf86a2c4c37136b1f3f386f4fab91fba2c64535b9c868a4b9e99b63da89a39fe0406d3d4492e6683845d560a4a41458b2889b08d236c8338202a897178d064ca8207687369bda013bf0c6a08394bc8b7a9d138d239b43d6e450b56382323562049435cba777307c0c271c5f423f450eddf0fc2e2ed234b3167442d426b70a940ac4746a4b9714ef4a7a507a2ed54aed3d9a2417400d7d6eda9c7a7fa1dbc403d85c459dc3c32a8dfdde4d75d783bbb4b61a1ac0b430c8e160d52df9e7c3c4d55c105d73043780821a211502a5be9641e184554e807e80101e216a286fef9e616090 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x385957ffaf9e5e49d0c0c7890bf9e03b2d60806476f7d867acd88e0e3c110e9c3d43041f72f59b90f97fe17a322972c020f1c02020643ae7cfd08c22f47238f06372942a13f6b600bbbaaeb93c45d5d0392b592a616e130546bd050089485834557ee261aa81620540b25a49a1dc6489b9d25ce78e25f9820c3a9cd7d09cfeb43749f17bcc857398762706bd92042812fe4e49a310b77acc98223b7a890102806468b637609cfd558e50833dc313ce58f459cdea15f3134453aeb04020fcf07055efea98db910eb3b00a44871ea67734179cc9b7d1f91282cc5c01443a0f9ca80fd67a5ae07802616c7ad5869201001a2f2f2c0e60120600c8f000128e01001c := by decide
  have hx1 : (0x1b2a4c6eebf19ccde0dae509beaa6bdf1403dded5bc75ef094c71993f5414cf86a2c4c37136b1f3f386f4fab91fba2c64535b9c868a4b9e99b63da89a39fe0406d3d4492e6683845d560a4a41458b2889b08d236c8338202a897178d064ca8207687369bda013bf0c6a08394bc8b7a9d138d239b43d6e450b56382323562049435cba777307c0c271c5f423f450eddf0fc2e2ed234b3167442d426b70a940ac4746a4b9714ef4a7a507a2ed54aed3d9a2417400d7d6eda9c7a7fa1dbc403d85c459dc3c32a8dfdde4d75d783bbb4b61a1ac0b430c8e160d52df9e7c3c4d55c105d73043780821a211502a5be9641e184554e807e80101e216a286fef9e616090 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x51c1678877f53e9fb2c55b21208212b789e0081888a7270d6a0a12246405e44460b772574c873de34e2fd6e519ce869bc5a8643492c5aa7028b094c96b5a0a40018fab57f49b023aa387bb150da0b5773a240101045926082f009150aa24540007e0b4d9a6ee874fa90fa2d46239a3d13c5af814e4611130a56922a344a4ba88093da9f3f36c0e36dfc7a98dfc74efd96b46c31941854a14dcd019528a8508cc3bf4f8e94d6342a6079d8b53bb7c87afd33808993b89328959c4299582a1dc6c47d7fc8e2e6c49d67eb76cfe697b3fa56650ce02060ac0f831afe6e5a313903050c0e848819a0621878d68c39a60211e58deecff818616412b054b5680402018 := by decide
  have hx2 : (0x385957ffaf9e5e49d0c0c7890bf9e03b2d60806476f7d867acd88e0e3c110e9c3d43041f72f59b90f97fe17a322972c020f1c02020643ae7cfd08c22f47238f06372942a13f6b600bbbaaeb93c45d5d0392b592a616e130546bd050089485834557ee261aa81620540b25a49a1dc6489b9d25ce78e25f9820c3a9cd7d09cfeb43749f17bcc857398762706bd92042812fe4e49a310b77acc98223b7a890102806468b637609cfd558e50833dc313ce58f459cdea15f3134453aeb04020fcf07055efea98db910eb3b00a44871ea67734179cc9b7d1f91282cc5c01443a0f9ca80fd67a5ae07802616c7ad5869201001a2f2f2c0e60120600c8f000128e01001c ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x72b27c19339afc1b82df79a195d19953b0835591a597a19a521585b9ad55a62037d83a7f2d19b94c8f3f7834ba1c569da06c1ddcda05297e7c03c2623cb7d2f00fc07bef01058c7fcd5db10825bdd22f98078a1dad04b70fc12a83dd2520a41424196023d66edeba2f1d7b097f6ebdc59605876829920ce21c303c46a15a40a80bbfffff0f957189b5bfed0f2b7e1a3b6926a468658126ac0626049f091000882bf605493910f589d9b726bb3282746d0376857e5314fb517015380e665ef44057a5d5d5df70babb83c8fffacc69fe8b6b0cb3851f12b2afd00a00625dc9508802659625e1601e61fef518fb9e20c08022bf408f61840e6089dd24ab90204094 := by decide
  have h01 : checkChunk [220, 425, 545, 639, 814, 900, 924, 996, 1414, 1573, 1902, 1920, 1963, 2320, 2547, 2839, 2895, 3332, 3428, 3480, 3644, 3724, 3794, 3881, 4039] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x1b2a4c6eebf19ccde0dae509beaa6bdf1403dded5bc75ef094c71993f5414cf86a2c4c37136b1f3f386f4fab91fba2c64535b9c868a4b9e99b63da89a39fe0406d3d4492e6683845d560a4a41458b2889b08d236c8338202a897178d064ca8207687369bda013bf0c6a08394bc8b7a9d138d239b43d6e450b56382323562049435cba777307c0c271c5f423f450eddf0fc2e2ed234b3167442d426b70a940ac4746a4b9714ef4a7a507a2ed54aed3d9a2417400d7d6eda9c7a7fa1dbc403d85c459dc3c32a8dfdde4d75d783bbb4b61a1ac0b430c8e160d52df9e7c3c4d55c105d73043780821a211502a5be9641e184554e807e80101e216a286fef9e616090 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_9_0, by rw [hx1]; exact chunk_9_1⟩
  have h23 : checkChunk [220, 425, 545, 639, 814, 900, 924, 996, 1414, 1573, 1902, 1920, 1963, 2320, 2547, 2839, 2895, 3332, 3428, 3480, 3644, 3724, 3794, 3881, 4039] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x385957ffaf9e5e49d0c0c7890bf9e03b2d60806476f7d867acd88e0e3c110e9c3d43041f72f59b90f97fe17a322972c020f1c02020643ae7cfd08c22f47238f06372942a13f6b600bbbaaeb93c45d5d0392b592a616e130546bd050089485834557ee261aa81620540b25a49a1dc6489b9d25ce78e25f9820c3a9cd7d09cfeb43749f17bcc857398762706bd92042812fe4e49a310b77acc98223b7a890102806468b637609cfd558e50833dc313ce58f459cdea15f3134453aeb04020fcf07055efea98db910eb3b00a44871ea67734179cc9b7d1f91282cc5c01443a0f9ca80fd67a5ae07802616c7ad5869201001a2f2f2c0e60120600c8f000128e01001c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_9_2, by rw [hx2]; exact chunk_9_3⟩
  change checkChunk [220, 425, 545, 639, 814, 900, 924, 996, 1414, 1573, 1902, 1920, 1963, 2320, 2547, 2839, 2895, 3332, 3428, 3480, 3644, 3724, 3794, 3881, 4039] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x1b2a4c6eebf19ccde0dae509beaa6bdf1403dded5bc75ef094c71993f5414cf86a2c4c37136b1f3f386f4fab91fba2c64535b9c868a4b9e99b63da89a39fe0406d3d4492e6683845d560a4a41458b2889b08d236c8338202a897178d064ca8207687369bda013bf0c6a08394bc8b7a9d138d239b43d6e450b56382323562049435cba777307c0c271c5f423f450eddf0fc2e2ed234b3167442d426b70a940ac4746a4b9714ef4a7a507a2ed54aed3d9a2417400d7d6eda9c7a7fa1dbc403d85c459dc3c32a8dfdde4d75d783bbb4b61a1ac0b430c8e160d52df9e7c3c4d55c105d73043780821a211502a5be9641e184554e807e80101e216a286fef9e616090 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_9_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (220, 0x3628ea93b0, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (425, 0x961c9d9958, [0, 2, 3, 17, 34, 68, 51], [0, 2, 3, 17, 34, 68, 51], [0, 2, 3, 17, 34, 68, 51]),
  (545, 0xdd014e9844, [0, 6, 7, 8, 9, 59, 76, 51, 17, 34, 68], [0, 6, 7, 8, 9, 59, 76, 68, 11, 51, 17, 34], [0, 6, 7, 66, 36, 52, 60, 8, 9, 11, 68, 17, 51]),
  (639, 0x387fba9fe4, [0, 1, 4, 61, 41, 5, 42, 25, 66, 43, 58], [0, 1, 4, 61, 41, 5, 42, 25, 66, 43, 58], [0, 1, 4, 61, 41, 5, 42, 25, 66, 43, 58]),
  (814, 0xcdb7bb974c, [0, 1, 5, 25, 58, 6, 61, 18, 55, 72, 12, 14, 19], [0, 1, 5, 25, 58, 6, 61, 18, 55, 72, 12, 14, 19], [0, 1, 5, 25, 58, 6, 61, 18, 55, 72, 12, 14, 19]),
  (900, 0x40cb0e921c, [0, 3, 4, 61, 33, 5, 54, 37, 36, 80, 58, 68], [0, 3, 4, 61, 33, 5, 54, 37, 36, 80, 58, 68], [0, 3, 4, 61, 33, 5, 54, 37, 36, 80, 58, 68]),
  (924, 0x590458939c, [0, 1, 9, 73, 11, 55, 81, 14, 20, 17, 34, 43], [0, 1, 9, 73, 11, 55, 14, 20, 17, 42, 68, 34], [0, 1, 9, 73, 11, 55, 81, 66, 34, 61, 68, 14, 17]),
  (996, 0xa7393f927c, [0, 2, 4, 5, 17, 51, 68, 34], [0, 2, 4, 5, 17, 51, 68, 34], [0, 2, 4, 5, 17, 51, 68, 34]),
  (1414, 0xc3a5ac961a, [0, 1, 5, 23, 46, 9, 44, 54, 55, 14, 42, 12, 20], [0, 1, 5, 23, 46, 9, 44, 59, 17, 42, 55, 30], [0, 1, 5, 23, 46, 9, 44, 54, 17, 20, 27, 42, 55]),
  (1573, 0x8b69289a46, [0, 1, 14, 18, 28, 69, 15, 56, 21, 17, 58, 45, 32], [0, 1, 14, 18, 28, 69, 15, 31, 47, 21, 32, 58, 78], [0, 1, 14, 33, 15, 56, 17, 45, 21, 78, 63]),
  (1902, 0x29d19a976e, [0, 4, 7, 9, 14, 8, 19, 25, 12, 72], [0, 4, 7, 9, 14, 15, 62, 63, 8, 25, 19, 49, 18], [0, 4, 7, 9, 14, 59, 62, 15, 8, 25, 12, 19, 58]),
  (1920, 0x16a368901e, [0, 4, 7, 9, 20, 67, 14], [0, 4, 7, 9, 20, 67, 14], [0, 4, 7, 9, 20, 67, 14]),
  (1963, 0x15723f9d5e, [0, 1, 5, 25, 58, 14, 20, 57, 17, 56], [0, 1, 5, 25, 58, 14, 56, 57, 17, 20], [0, 1, 5, 25, 58, 14, 17, 20, 56, 57]),
  (2320, 0x91ff6b9089, [0, 5, 7, 75, 58, 9, 14, 20, 67], [0, 5, 7, 75, 58, 9, 14, 20, 67], [0, 5, 7, 75, 58, 9, 14, 20, 67]),
  (2547, 0xb61f5d9cf9, [0, 1, 5, 23, 6, 9, 63, 48, 14, 20, 25, 65, 10], [0, 1, 5, 23, 6, 9, 63, 48, 82, 65, 31, 14], [0, 1, 5, 38, 66, 82, 6, 22, 65, 14, 9, 10]),
  (2839, 0x1dc65d9e8d, [0, 4, 10, 57, 82, 84], [0, 4, 10, 57, 82, 84], [0, 4, 10, 57, 82, 84]),
  (2895, 0x2960b99f2d, [0, 1, 5, 23, 38, 66, 46], [0, 1, 5, 23, 38, 66, 46], [0, 1, 5, 23, 38, 66, 46]),
  (3332, 0x9298920b, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (3428, 0xe760a9926b, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (3480, 0x51a82b919b, [0, 5, 7, 41, 14, 15, 21, 52, 51, 81, 12], [0, 5, 7, 41, 14, 15, 40, 54, 21, 51, 81, 52, 12], [0, 5, 7, 42, 71, 13, 14, 37, 52, 51, 15, 81]),
  (3644, 0x91834d93c7, [0, 2, 4, 9, 73, 5, 39, 6, 18, 41, 76], [0, 2, 4, 9, 73, 5, 39, 6, 18, 41, 76], [0, 2, 4, 9, 73, 5, 39, 6, 18, 41, 76]),
  (3724, 0x4b8f4b9317, [0, 1, 14, 18, 28, 41, 15, 51, 34, 17, 68], [0, 1, 14, 18, 28, 41, 15, 34, 51, 68, 17], [0, 1, 14, 52, 15, 51, 68, 17, 34]),
  (3794, 0xaef1bf94b7, [0, 2, 4, 9, 59, 63, 73], [0, 2, 4, 9, 59, 63, 73], [0, 2, 4, 9, 59, 63, 73]),
  (3881, 0xd6450b994f, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (4039, 0xe937f99e3f, [0, 4, 5, 68, 14, 34, 9, 15, 37, 63, 66, 36, 82], [0, 4, 5, 68, 14, 34, 9, 15, 37, 63, 66, 36, 82], [0, 4, 5, 68, 14, 34, 9, 15, 37, 63, 66, 36, 82]),
]
private theorem chunk_9_hits_killed :
    ([220, 425, 545, 639, 814, 900, 924, 996, 1414, 1573, 1902, 1920, 1963, 2320, 2547, 2839, 2895, 3332, 3428, 3480, 3644, 3724, 3794, 3881, 4039]).all (fun idx12 =>
      chunk_9_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x4a7beb9000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((9 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x4a7beb9000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 9 = 25 from rfl, baseQ_eq_9]
  have hseq : evalSliceS ((9 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x1b2a4c6eebf19ccde0dae509beaa6bdf1403dded5bc75ef094c71993f5414cf86a2c4c37136b1f3f386f4fab91fba2c64535b9c868a4b9e99b63da89a39fe0406d3d4492e6683845d560a4a41458b2889b08d236c8338202a897178d064ca8207687369bda013bf0c6a08394bc8b7a9d138d239b43d6e450b56382323562049435cba777307c0c271c5f423f450eddf0fc2e2ed234b3167442d426b70a940ac4746a4b9714ef4a7a507a2ed54aed3d9a2417400d7d6eda9c7a7fa1dbc403d85c459dc3c32a8dfdde4d75d783bbb4b61a1ac0b430c8e160d52df9e7c3c4d55c105d73043780821a211502a5be9641e184554e807e80101e216a286fef9e616090 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 9 = 25 from rfl, baseS_eq_9]
  have hcc := checkChunk_spec [220, 425, 545, 639, 814, 900, 924, 996, 1414, 1573, 1902, 1920, 1963, 2320, 2547, 2839, 2895, 3332, 3428, 3480, 3644, 3724, 3794, 3881, 4039] S_INNER 0 0x1b2a4c6eebf19ccde0dae509beaa6bdf1403dded5bc75ef094c71993f5414cf86a2c4c37136b1f3f386f4fab91fba2c64535b9c868a4b9e99b63da89a39fe0406d3d4492e6683845d560a4a41458b2889b08d236c8338202a897178d064ca8207687369bda013bf0c6a08394bc8b7a9d138d239b43d6e450b56382323562049435cba777307c0c271c5f423f450eddf0fc2e2ed234b3167442d426b70a940ac4746a4b9714ef4a7a507a2ed54aed3d9a2417400d7d6eda9c7a7fa1dbc403d85c459dc3c32a8dfdde4d75d783bbb4b61a1ac0b430c8e160d52df9e7c3c4d55c105d73043780821a211502a5be9641e184554e807e80101e216a286fef9e616090 chunk_9 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((9 <<< 12) ||| idx12)) (evalSliceS ((9 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([220, 425, 545, 639, 814, 900, 924, 996, 1414, 1573, 1902, 1920, 1963, 2320, 2547, 2839, 2895, 3332, 3428, 3480, 3644, 3724, 3794, 3881, 4039] : List Nat) := by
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

private theorem baseQ_eq_10 : evalListXor B_OUTER.reverse 26 0 = 0x233e08a000 := by decide
private theorem baseS_eq_10 : evalListXor S_OUTER.reverse 26 0 = 0x6c84f42b789ff871e05802439f014c63360a68bbd3e5696d485e0dfd4b54ceec51a1bfd8a694825d6312345efa015c55d56164b4e2cd9712b0f37b8bdfa9e28075651f95a51b81aa28651e201dbdc3d63a5c1779e78ba12a8c2a1ac5a04c5430717256c823f6feaa4aaaeb3d9b1b3bd7bf973624e757cfb2a568a2bdf1fc00081951a9fbd71a8829ecf80eb601069870d0687d39311004b0da943bd783840a5c77e6fedf0401444b42ea2c657ad7da90d40c44e579b4a18c49f799d58427ac1452b8c2febce59a5e5ffdb7ebae7cc74f0e003f17df4aca5aa1a1e581a59448d875748343c1921421b97f8d951461c1065585c06b61901001aadd7b440661e000 := by decide
private theorem chunk_10_0 : checkChunk [591, 605, 723, 1627, 2023, 2272, 2285, 2572, 3095, 3754, 3824] S_INNER_10 0 0x6c84f42b789ff871e05802439f014c63360a68bbd3e5696d485e0dfd4b54ceec51a1bfd8a694825d6312345efa015c55d56164b4e2cd9712b0f37b8bdfa9e28075651f95a51b81aa28651e201dbdc3d63a5c1779e78ba12a8c2a1ac5a04c5430717256c823f6feaa4aaaeb3d9b1b3bd7bf973624e757cfb2a568a2bdf1fc00081951a9fbd71a8829ecf80eb601069870d0687d39311004b0da943bd783840a5c77e6fedf0401444b42ea2c657ad7da90d40c44e579b4a18c49f799d58427ac1452b8c2febce59a5e5ffdb7ebae7cc74f0e003f17df4aca5aa1a1e581a59448d875748343c1921421b97f8d951461c1065585c06b61901001aadd7b440661e000 = true := by decide
private theorem chunk_10_1 : checkChunk [591, 605, 723, 1627, 2023, 2272, 2285, 2572, 3095, 3754, 3824] S_INNER_10 1 0x266fdfcde49b5a23b247bc6b0129350babe9bd4e00851090b693064ada1066505b3a81b8f978a0811552ad107234780855fcb94818ac848b032035cb176c088019d7f050b7e8bbd55e8201910445c4299b70c44e2be105200bbd9c180c24a8100015d48a5f1942152505ca7d45a9e29b9040edab40e03ad2b562022c803abe1425a7a77f140a8a382f60e504b87caa59470090f2442658d0449004320395085438784da15d8d4c97150d89e38b4660a523230c713f5349996a4c119bc285a82450f2fdb3b8042e566c3f0c967cb34ef07290452511a16a77bdf7e4a7c25284f878c76f3cc08a08212bf040e81840019c5815acea60061861ebf05ffd1840a088 = true := by decide
private theorem chunk_10_2 : checkChunk [591, 605, 723, 1627, 2023, 2272, 2285, 2572, 3095, 3754, 3824] S_INNER_10 2 0x4ff7efba3cf03af5d04220c32a52c7870f693532fed5effa70419a6082048c8806cef7f0c70a06f2a2029a8f59d38c53b0a51d5caa0d141ce4402d2088443a307b2acf2d50850fef46bf143d35a0a48e987f9c654ed6302d620008482f48a424528b82325376a75fccb832e0864c25c315c849582aa4d2601c31bc581402fa281bd3fff72be3f79686804a34d60c6d92d2081a48151468080062261a0011021867e4037f7072f3649cc0818df32929520442c902112968546026884e60d8843842caeba54df96933a28224ef0b6e0661035c4290c652b80d400403065b4e886027d1fd2ea1680c61c007fdad102120982fe46c1b81920820080514b91601808c = true := by decide
private theorem chunk_10_3 : checkChunk [591, 605, 723, 1627, 2023, 2272, 2285, 2572, 3095, 3754, 3824] S_INNER_10 3 0x51cc45ca0f498a7825d9eebb47abeef928ae0c72db596078e8c91d7134024340c55c99098e6242ed44203c1d1e6a80e3038c0a0506c0785579363604081d030179820e84276359030580b8c2c58a37139534f5282bc9427e5978e958320580423ec00702f991be0a31713a058fefc8f3a1f92d78d1327000c3b1cc965c444342725f173e8f3f5874518a1866f765fbb4560f783602234689e6619ff80000010287ab00129fefbb8cb27240b02b89367f36d819657ce8041439d0000267a80084080d4e84918dd3b91409f92d9a18fde7fcc38a208b918205c5202203c8844402a621151a0701061528830d01c00e0022274009a80040040492830000820c004 = true := by decide
theorem chunk_10 : checkChunk [591, 605, 723, 1627, 2023, 2272, 2285, 2572, 3095, 3754, 3824] S_INNER 0 0x6c84f42b789ff871e05802439f014c63360a68bbd3e5696d485e0dfd4b54ceec51a1bfd8a694825d6312345efa015c55d56164b4e2cd9712b0f37b8bdfa9e28075651f95a51b81aa28651e201dbdc3d63a5c1779e78ba12a8c2a1ac5a04c5430717256c823f6feaa4aaaeb3d9b1b3bd7bf973624e757cfb2a568a2bdf1fc00081951a9fbd71a8829ecf80eb601069870d0687d39311004b0da943bd783840a5c77e6fedf0401444b42ea2c657ad7da90d40c44e579b4a18c49f799d58427ac1452b8c2febce59a5e5ffdb7ebae7cc74f0e003f17df4aca5aa1a1e581a59448d875748343c1921421b97f8d951461c1065585c06b61901001aadd7b440661e000 = true := by
  have hx0 : (0x6c84f42b789ff871e05802439f014c63360a68bbd3e5696d485e0dfd4b54ceec51a1bfd8a694825d6312345efa015c55d56164b4e2cd9712b0f37b8bdfa9e28075651f95a51b81aa28651e201dbdc3d63a5c1779e78ba12a8c2a1ac5a04c5430717256c823f6feaa4aaaeb3d9b1b3bd7bf973624e757cfb2a568a2bdf1fc00081951a9fbd71a8829ecf80eb601069870d0687d39311004b0da943bd783840a5c77e6fedf0401444b42ea2c657ad7da90d40c44e579b4a18c49f799d58427ac1452b8c2febce59a5e5ffdb7ebae7cc74f0e003f17df4aca5aa1a1e581a59448d875748343c1921421b97f8d951461c1065585c06b61901001aadd7b440661e000 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x4ff7efba3cf03af5d04220c32a52c7870f693532fed5effa70419a6082048c8806cef7f0c70a06f2a2029a8f59d38c53b0a51d5caa0d141ce4402d2088443a307b2acf2d50850fef46bf143d35a0a48e987f9c654ed6302d620008482f48a424528b82325376a75fccb832e0864c25c315c849582aa4d2601c31bc581402fa281bd3fff72be3f79686804a34d60c6d92d2081a48151468080062261a0011021867e4037f7072f3649cc0818df32929520442c902112968546026884e60d8843842caeba54df96933a28224ef0b6e0661035c4290c652b80d400403065b4e886027d1fd2ea1680c61c007fdad102120982fe46c1b81920820080514b91601808c := by decide
  have hx1 : (0x6c84f42b789ff871e05802439f014c63360a68bbd3e5696d485e0dfd4b54ceec51a1bfd8a694825d6312345efa015c55d56164b4e2cd9712b0f37b8bdfa9e28075651f95a51b81aa28651e201dbdc3d63a5c1779e78ba12a8c2a1ac5a04c5430717256c823f6feaa4aaaeb3d9b1b3bd7bf973624e757cfb2a568a2bdf1fc00081951a9fbd71a8829ecf80eb601069870d0687d39311004b0da943bd783840a5c77e6fedf0401444b42ea2c657ad7da90d40c44e579b4a18c49f799d58427ac1452b8c2febce59a5e5ffdb7ebae7cc74f0e003f17df4aca5aa1a1e581a59448d875748343c1921421b97f8d951461c1065585c06b61901001aadd7b440661e000 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x266fdfcde49b5a23b247bc6b0129350babe9bd4e00851090b693064ada1066505b3a81b8f978a0811552ad107234780855fcb94818ac848b032035cb176c088019d7f050b7e8bbd55e8201910445c4299b70c44e2be105200bbd9c180c24a8100015d48a5f1942152505ca7d45a9e29b9040edab40e03ad2b562022c803abe1425a7a77f140a8a382f60e504b87caa59470090f2442658d0449004320395085438784da15d8d4c97150d89e38b4660a523230c713f5349996a4c119bc285a82450f2fdb3b8042e566c3f0c967cb34ef07290452511a16a77bdf7e4a7c25284f878c76f3cc08a08212bf040e81840019c5815acea60061861ebf05ffd1840a088 := by decide
  have hx2 : (0x4ff7efba3cf03af5d04220c32a52c7870f693532fed5effa70419a6082048c8806cef7f0c70a06f2a2029a8f59d38c53b0a51d5caa0d141ce4402d2088443a307b2acf2d50850fef46bf143d35a0a48e987f9c654ed6302d620008482f48a424528b82325376a75fccb832e0864c25c315c849582aa4d2601c31bc581402fa281bd3fff72be3f79686804a34d60c6d92d2081a48151468080062261a0011021867e4037f7072f3649cc0818df32929520442c902112968546026884e60d8843842caeba54df96933a28224ef0b6e0661035c4290c652b80d400403065b4e886027d1fd2ea1680c61c007fdad102120982fe46c1b81920820080514b91601808c ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x51cc45ca0f498a7825d9eebb47abeef928ae0c72db596078e8c91d7134024340c55c99098e6242ed44203c1d1e6a80e3038c0a0506c0785579363604081d030179820e84276359030580b8c2c58a37139534f5282bc9427e5978e958320580423ec00702f991be0a31713a058fefc8f3a1f92d78d1327000c3b1cc965c444342725f173e8f3f5874518a1866f765fbb4560f783602234689e6619ff80000010287ab00129fefbb8cb27240b02b89367f36d819657ce8041439d0000267a80084080d4e84918dd3b91409f92d9a18fde7fcc38a208b918205c5202203c8844402a621151a0701061528830d01c00e0022274009a80040040492830000820c004 := by decide
  have h01 : checkChunk [591, 605, 723, 1627, 2023, 2272, 2285, 2572, 3095, 3754, 3824] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x6c84f42b789ff871e05802439f014c63360a68bbd3e5696d485e0dfd4b54ceec51a1bfd8a694825d6312345efa015c55d56164b4e2cd9712b0f37b8bdfa9e28075651f95a51b81aa28651e201dbdc3d63a5c1779e78ba12a8c2a1ac5a04c5430717256c823f6feaa4aaaeb3d9b1b3bd7bf973624e757cfb2a568a2bdf1fc00081951a9fbd71a8829ecf80eb601069870d0687d39311004b0da943bd783840a5c77e6fedf0401444b42ea2c657ad7da90d40c44e579b4a18c49f799d58427ac1452b8c2febce59a5e5ffdb7ebae7cc74f0e003f17df4aca5aa1a1e581a59448d875748343c1921421b97f8d951461c1065585c06b61901001aadd7b440661e000 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_10_0, by rw [hx1]; exact chunk_10_1⟩
  have h23 : checkChunk [591, 605, 723, 1627, 2023, 2272, 2285, 2572, 3095, 3754, 3824] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x4ff7efba3cf03af5d04220c32a52c7870f693532fed5effa70419a6082048c8806cef7f0c70a06f2a2029a8f59d38c53b0a51d5caa0d141ce4402d2088443a307b2acf2d50850fef46bf143d35a0a48e987f9c654ed6302d620008482f48a424528b82325376a75fccb832e0864c25c315c849582aa4d2601c31bc581402fa281bd3fff72be3f79686804a34d60c6d92d2081a48151468080062261a0011021867e4037f7072f3649cc0818df32929520442c902112968546026884e60d8843842caeba54df96933a28224ef0b6e0661035c4290c652b80d400403065b4e886027d1fd2ea1680c61c007fdad102120982fe46c1b81920820080514b91601808c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_10_2, by rw [hx2]; exact chunk_10_3⟩
  change checkChunk [591, 605, 723, 1627, 2023, 2272, 2285, 2572, 3095, 3754, 3824] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x6c84f42b789ff871e05802439f014c63360a68bbd3e5696d485e0dfd4b54ceec51a1bfd8a694825d6312345efa015c55d56164b4e2cd9712b0f37b8bdfa9e28075651f95a51b81aa28651e201dbdc3d63a5c1779e78ba12a8c2a1ac5a04c5430717256c823f6feaa4aaaeb3d9b1b3bd7bf973624e757cfb2a568a2bdf1fc00081951a9fbd71a8829ecf80eb601069870d0687d39311004b0da943bd783840a5c77e6fedf0401444b42ea2c657ad7da90d40c44e579b4a18c49f799d58427ac1452b8c2febce59a5e5ffdb7ebae7cc74f0e003f17df4aca5aa1a1e581a59448d875748343c1921421b97f8d951461c1065585c06b61901001aadd7b440661e000 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_10_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (591, 0x5ca44faf24, [0, 1, 5, 25, 9, 63, 61, 18, 77, 43, 80, 32, 12], [0, 1, 5, 25, 9, 63, 14, 77, 52, 17, 32, 10, 43, 18], [0, 1, 5, 32, 9, 63, 68, 78, 17, 31, 61, 80, 51]),
  (605, 0xd51e3faba4, [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14]),
  (723, 0xd9efcacb4, [0, 4, 5, 51, 7, 9, 20, 67, 14], [0, 4, 5, 68, 14, 34, 7, 9, 20, 67], [0, 4, 5, 51, 7, 10, 46, 82, 32, 14, 31, 20, 68]),
  (1627, 0xcdc9bcada6, [0, 1, 5, 25, 58, 7, 75, 52, 84, 77, 79], [0, 1, 5, 25, 58, 7, 75, 52, 84, 77, 79], [0, 1, 5, 25, 58, 7, 75, 52, 84, 77, 79]),
  (2023, 0x10f358ae7e, [0, 1, 4, 8, 30, 12, 66, 25, 58, 43], [0, 1, 4, 8, 30, 12, 66, 25, 58, 43], [0, 1, 4, 8, 30, 12, 66, 25, 58, 43]),
  (2272, 0x4944e8a071, [0, 5, 9, 73, 22, 39, 56], [0, 5, 9, 73, 22, 39, 56], [0, 5, 9, 73, 22, 39, 56]),
  (2285, 0x51d62cab71, [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78], [0, 5, 6, 14, 64, 68, 78]),
  (2572, 0x3c572ba305, [0, 4, 6, 58, 80, 10, 57, 40, 16, 73, 19], [0, 4, 6, 58, 80, 10, 57, 30, 12, 19, 40, 16, 11], [0, 4, 6, 58, 80, 10, 57, 40, 16, 73, 19]),
  (3095, 0xffc92dae83, [0, 1, 5, 25, 43, 66, 58], [0, 1, 5, 25, 43, 66, 58], [0, 1, 5, 25, 43, 66, 58]),
  (3754, 0x39893ba557, [0, 4, 15, 62, 16, 65, 52, 54, 58, 81, 29], [0, 4, 15, 62, 16, 65, 52, 54, 58, 81, 29], [0, 4, 15, 62, 16, 65, 52, 54, 58, 81, 29]),
  (3824, 0x43903aa0f7, [0, 2, 4, 62, 5, 41, 42, 71], [0, 2, 4, 62, 5, 41, 42, 71], [0, 2, 4, 62, 5, 41, 42, 71]),
]
private theorem chunk_10_hits_killed :
    ([591, 605, 723, 1627, 2023, 2272, 2285, 2572, 3095, 3754, 3824]).all (fun idx12 =>
      chunk_10_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x233e08a000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((10 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x233e08a000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 10 = 26 from rfl, baseQ_eq_10]
  have hseq : evalSliceS ((10 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x6c84f42b789ff871e05802439f014c63360a68bbd3e5696d485e0dfd4b54ceec51a1bfd8a694825d6312345efa015c55d56164b4e2cd9712b0f37b8bdfa9e28075651f95a51b81aa28651e201dbdc3d63a5c1779e78ba12a8c2a1ac5a04c5430717256c823f6feaa4aaaeb3d9b1b3bd7bf973624e757cfb2a568a2bdf1fc00081951a9fbd71a8829ecf80eb601069870d0687d39311004b0da943bd783840a5c77e6fedf0401444b42ea2c657ad7da90d40c44e579b4a18c49f799d58427ac1452b8c2febce59a5e5ffdb7ebae7cc74f0e003f17df4aca5aa1a1e581a59448d875748343c1921421b97f8d951461c1065585c06b61901001aadd7b440661e000 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 10 = 26 from rfl, baseS_eq_10]
  have hcc := checkChunk_spec [591, 605, 723, 1627, 2023, 2272, 2285, 2572, 3095, 3754, 3824] S_INNER 0 0x6c84f42b789ff871e05802439f014c63360a68bbd3e5696d485e0dfd4b54ceec51a1bfd8a694825d6312345efa015c55d56164b4e2cd9712b0f37b8bdfa9e28075651f95a51b81aa28651e201dbdc3d63a5c1779e78ba12a8c2a1ac5a04c5430717256c823f6feaa4aaaeb3d9b1b3bd7bf973624e757cfb2a568a2bdf1fc00081951a9fbd71a8829ecf80eb601069870d0687d39311004b0da943bd783840a5c77e6fedf0401444b42ea2c657ad7da90d40c44e579b4a18c49f799d58427ac1452b8c2febce59a5e5ffdb7ebae7cc74f0e003f17df4aca5aa1a1e581a59448d875748343c1921421b97f8d951461c1065585c06b61901001aadd7b440661e000 chunk_10 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((10 <<< 12) ||| idx12)) (evalSliceS ((10 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([591, 605, 723, 1627, 2023, 2272, 2285, 2572, 3095, 3754, 3824] : List Nat) := by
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

private theorem baseQ_eq_11 : evalListXor B_OUTER.reverse 27 0 = 0xbe447bb000 := by decide
private theorem baseS_eq_11 : evalListXor S_OUTER.reverse 27 0 = 0x54f2757ed36ff65d91dff833208b43378baed59dfcbebe9fcb59950641652ef438df737d7717953f4a9dfe310d4e84b0c720dd80886c1277ecb98081b846129017450a2ee585b501e3d7a3d41ba083d23b50d97a669a122d49812844aa68d4305ed39399c267c7ce8c0d3cceac0535cd1c52f1859a28a8a0a97999a5142a50382c3c9c8a27e7e787b0856480eedd27833c2ead8b54a772e854f23d0a1a850a4c0107b4c8bff9f3a3bc8d21417b7d322e904a4ef22a6901c838d621cd0011ac142242043ac76a2a79cd3fecfb31cf17e554c8ae164672fb5b25ede181800540b00d80a84021ee1c61efa70dfd1a21211e2dfdeccf81961c01a005736c00212008 := by decide
private theorem chunk_11_0 : checkChunk [261, 395, 486, 808, 966, 971, 1308, 1778, 1870, 2356, 2422, 2439, 2526, 2870, 2875, 2986, 3330, 3440, 3486, 3824, 3833, 4030] S_INNER_10 0 0x54f2757ed36ff65d91dff833208b43378baed59dfcbebe9fcb59950641652ef438df737d7717953f4a9dfe310d4e84b0c720dd80886c1277ecb98081b846129017450a2ee585b501e3d7a3d41ba083d23b50d97a669a122d49812844aa68d4305ed39399c267c7ce8c0d3cceac0535cd1c52f1859a28a8a0a97999a5142a50382c3c9c8a27e7e787b0856480eedd27833c2ead8b54a772e854f23d0a1a850a4c0107b4c8bff9f3a3bc8d21417b7d322e904a4ef22a6901c838d621cd0011ac142242043ac76a2a79cd3fecfb31cf17e554c8ae164672fb5b25ede181800540b00d80a84021ee1c61efa70dfd1a21211e2dfdeccf81961c01a005736c00212008 = true := by decide
private theorem chunk_11_1 : checkChunk [261, 395, 486, 808, 966, 971, 1308, 1778, 1870, 2356, 2422, 2439, 2526, 2870, 2875, 2986, 3330, 3440, 3486, 3824, 3833, 4030] S_INNER_10 1 0x1e195e984f6b540fc3c0461bbea33a5f164d00682fdec76235949eb1d021864832444d1d28fbb7e33cdd677f857ba0ed47bd007c720d01ee5f6acec17083f8907bf7e5ebf7768f7e9530bc650258842d9a7c0a4daaf0b627ce16ae99060028102fb411dbbe887b71e3a21d8e72b7ec8133852a0a3d9f5dc0b973393465ecee2410ca920ee4f7e596731d8f3257a715aaab46404021912e88caf602ef9a9408444e9907b6e675fb7feb6a84c78aec881b676506666c8ee9dd1b6da98346b3a82420083b77c38b9e71fefd5786e3009e5a2858d42488995b7639bbe0a7e7c38c900033443f20f600617d28c0801600e184206d804e80001461e12857d51e006080 = true := by decide
private theorem chunk_11_2 : checkChunk [261, 395, 486, 808, 966, 971, 1308, 1778, 1870, 2356, 2422, 2439, 2526, 2870, 2875, 2986, 3330, 3440, 3486, 3824, 3833, 4030] S_INNER_10 2 0x77816eef970034d9a1c5dab395d8c8d3b2cd8814d18e3808f346029b88356c906fb03b55168911908b8d50e0ae9c54b6a2e4a468c0ac9179b80ad62aefabca20190ada96101b3b448d0da9c933bde48a99735266cfc7832aa7ab3ac9256c24247d2a4763b2e79e3b0a1fe513b1522bd9b60d8ef957dbb57210208740f1d4aa182ebeca86db1e9838dafd200239d7d2613e4ecafa70a31e508e0420c79910020811054968cb8a448c62a78ca9f283c1ec4004c31542f4c81011073056e4ee843832302d613676d91430407fff94ddd6cb5994d3915f6a890cc44807067edf80085f25d62d4114042196df7dc51e61c080579c40bf6194042002dd1c9110414084 = true := by decide
private theorem chunk_11_3 : checkChunk [261, 395, 486, 808, 966, 971, 1308, 1778, 1870, 2356, 2422, 2439, 2526, 2870, 2875, 2986, 3330, 3440, 3486, 3824, 3833, 4030] S_INNER_10 3 0x3d6a45090b04968bf3da649b0bf0b1bb2f2e5de102ee41f50d8b092c1971c42c652b05354965334cfdcdc9ae26a970eb227979943acd82e00bd9986a276e202075b8355302e8013bfbeab6782a45e375385f815103ad2720203cbc148904d8040c4dc521ce08228465b0c4536fe0f29599da5576f06c4012002a27d1801214041248c402180e9a291965cbb080ade048a92627310595423010001f22190100005e9bfa1692064c503540292f03127bd9b72b8b810413200532bcb818a24c8008307a122c32976d1c0382c48246125f742504a9a391812921d81e062019194c2852963a52400c18210450b0b81240001a5a0c2c3e60020c4043f038280e60000c = true := by decide
theorem chunk_11 : checkChunk [261, 395, 486, 808, 966, 971, 1308, 1778, 1870, 2356, 2422, 2439, 2526, 2870, 2875, 2986, 3330, 3440, 3486, 3824, 3833, 4030] S_INNER 0 0x54f2757ed36ff65d91dff833208b43378baed59dfcbebe9fcb59950641652ef438df737d7717953f4a9dfe310d4e84b0c720dd80886c1277ecb98081b846129017450a2ee585b501e3d7a3d41ba083d23b50d97a669a122d49812844aa68d4305ed39399c267c7ce8c0d3cceac0535cd1c52f1859a28a8a0a97999a5142a50382c3c9c8a27e7e787b0856480eedd27833c2ead8b54a772e854f23d0a1a850a4c0107b4c8bff9f3a3bc8d21417b7d322e904a4ef22a6901c838d621cd0011ac142242043ac76a2a79cd3fecfb31cf17e554c8ae164672fb5b25ede181800540b00d80a84021ee1c61efa70dfd1a21211e2dfdeccf81961c01a005736c00212008 = true := by
  have hx0 : (0x54f2757ed36ff65d91dff833208b43378baed59dfcbebe9fcb59950641652ef438df737d7717953f4a9dfe310d4e84b0c720dd80886c1277ecb98081b846129017450a2ee585b501e3d7a3d41ba083d23b50d97a669a122d49812844aa68d4305ed39399c267c7ce8c0d3cceac0535cd1c52f1859a28a8a0a97999a5142a50382c3c9c8a27e7e787b0856480eedd27833c2ead8b54a772e854f23d0a1a850a4c0107b4c8bff9f3a3bc8d21417b7d322e904a4ef22a6901c838d621cd0011ac142242043ac76a2a79cd3fecfb31cf17e554c8ae164672fb5b25ede181800540b00d80a84021ee1c61efa70dfd1a21211e2dfdeccf81961c01a005736c00212008 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x77816eef970034d9a1c5dab395d8c8d3b2cd8814d18e3808f346029b88356c906fb03b55168911908b8d50e0ae9c54b6a2e4a468c0ac9179b80ad62aefabca20190ada96101b3b448d0da9c933bde48a99735266cfc7832aa7ab3ac9256c24247d2a4763b2e79e3b0a1fe513b1522bd9b60d8ef957dbb57210208740f1d4aa182ebeca86db1e9838dafd200239d7d2613e4ecafa70a31e508e0420c79910020811054968cb8a448c62a78ca9f283c1ec4004c31542f4c81011073056e4ee843832302d613676d91430407fff94ddd6cb5994d3915f6a890cc44807067edf80085f25d62d4114042196df7dc51e61c080579c40bf6194042002dd1c9110414084 := by decide
  have hx1 : (0x54f2757ed36ff65d91dff833208b43378baed59dfcbebe9fcb59950641652ef438df737d7717953f4a9dfe310d4e84b0c720dd80886c1277ecb98081b846129017450a2ee585b501e3d7a3d41ba083d23b50d97a669a122d49812844aa68d4305ed39399c267c7ce8c0d3cceac0535cd1c52f1859a28a8a0a97999a5142a50382c3c9c8a27e7e787b0856480eedd27833c2ead8b54a772e854f23d0a1a850a4c0107b4c8bff9f3a3bc8d21417b7d322e904a4ef22a6901c838d621cd0011ac142242043ac76a2a79cd3fecfb31cf17e554c8ae164672fb5b25ede181800540b00d80a84021ee1c61efa70dfd1a21211e2dfdeccf81961c01a005736c00212008 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x1e195e984f6b540fc3c0461bbea33a5f164d00682fdec76235949eb1d021864832444d1d28fbb7e33cdd677f857ba0ed47bd007c720d01ee5f6acec17083f8907bf7e5ebf7768f7e9530bc650258842d9a7c0a4daaf0b627ce16ae99060028102fb411dbbe887b71e3a21d8e72b7ec8133852a0a3d9f5dc0b973393465ecee2410ca920ee4f7e596731d8f3257a715aaab46404021912e88caf602ef9a9408444e9907b6e675fb7feb6a84c78aec881b676506666c8ee9dd1b6da98346b3a82420083b77c38b9e71fefd5786e3009e5a2858d42488995b7639bbe0a7e7c38c900033443f20f600617d28c0801600e184206d804e80001461e12857d51e006080 := by decide
  have hx2 : (0x77816eef970034d9a1c5dab395d8c8d3b2cd8814d18e3808f346029b88356c906fb03b55168911908b8d50e0ae9c54b6a2e4a468c0ac9179b80ad62aefabca20190ada96101b3b448d0da9c933bde48a99735266cfc7832aa7ab3ac9256c24247d2a4763b2e79e3b0a1fe513b1522bd9b60d8ef957dbb57210208740f1d4aa182ebeca86db1e9838dafd200239d7d2613e4ecafa70a31e508e0420c79910020811054968cb8a448c62a78ca9f283c1ec4004c31542f4c81011073056e4ee843832302d613676d91430407fff94ddd6cb5994d3915f6a890cc44807067edf80085f25d62d4114042196df7dc51e61c080579c40bf6194042002dd1c9110414084 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x3d6a45090b04968bf3da649b0bf0b1bb2f2e5de102ee41f50d8b092c1971c42c652b05354965334cfdcdc9ae26a970eb227979943acd82e00bd9986a276e202075b8355302e8013bfbeab6782a45e375385f815103ad2720203cbc148904d8040c4dc521ce08228465b0c4536fe0f29599da5576f06c4012002a27d1801214041248c402180e9a291965cbb080ade048a92627310595423010001f22190100005e9bfa1692064c503540292f03127bd9b72b8b810413200532bcb818a24c8008307a122c32976d1c0382c48246125f742504a9a391812921d81e062019194c2852963a52400c18210450b0b81240001a5a0c2c3e60020c4043f038280e60000c := by decide
  have h01 : checkChunk [261, 395, 486, 808, 966, 971, 1308, 1778, 1870, 2356, 2422, 2439, 2526, 2870, 2875, 2986, 3330, 3440, 3486, 3824, 3833, 4030] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x54f2757ed36ff65d91dff833208b43378baed59dfcbebe9fcb59950641652ef438df737d7717953f4a9dfe310d4e84b0c720dd80886c1277ecb98081b846129017450a2ee585b501e3d7a3d41ba083d23b50d97a669a122d49812844aa68d4305ed39399c267c7ce8c0d3cceac0535cd1c52f1859a28a8a0a97999a5142a50382c3c9c8a27e7e787b0856480eedd27833c2ead8b54a772e854f23d0a1a850a4c0107b4c8bff9f3a3bc8d21417b7d322e904a4ef22a6901c838d621cd0011ac142242043ac76a2a79cd3fecfb31cf17e554c8ae164672fb5b25ede181800540b00d80a84021ee1c61efa70dfd1a21211e2dfdeccf81961c01a005736c00212008 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_11_0, by rw [hx1]; exact chunk_11_1⟩
  have h23 : checkChunk [261, 395, 486, 808, 966, 971, 1308, 1778, 1870, 2356, 2422, 2439, 2526, 2870, 2875, 2986, 3330, 3440, 3486, 3824, 3833, 4030] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x77816eef970034d9a1c5dab395d8c8d3b2cd8814d18e3808f346029b88356c906fb03b55168911908b8d50e0ae9c54b6a2e4a468c0ac9179b80ad62aefabca20190ada96101b3b448d0da9c933bde48a99735266cfc7832aa7ab3ac9256c24247d2a4763b2e79e3b0a1fe513b1522bd9b60d8ef957dbb57210208740f1d4aa182ebeca86db1e9838dafd200239d7d2613e4ecafa70a31e508e0420c79910020811054968cb8a448c62a78ca9f283c1ec4004c31542f4c81011073056e4ee843832302d613676d91430407fff94ddd6cb5994d3915f6a890cc44807067edf80085f25d62d4114042196df7dc51e61c080579c40bf6194042002dd1c9110414084 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_11_2, by rw [hx2]; exact chunk_11_3⟩
  change checkChunk [261, 395, 486, 808, 966, 971, 1308, 1778, 1870, 2356, 2422, 2439, 2526, 2870, 2875, 2986, 3330, 3440, 3486, 3824, 3833, 4030] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x54f2757ed36ff65d91dff833208b43378baed59dfcbebe9fcb59950641652ef438df737d7717953f4a9dfe310d4e84b0c720dd80886c1277ecb98081b846129017450a2ee585b501e3d7a3d41ba083d23b50d97a669a122d49812844aa68d4305ed39399c267c7ce8c0d3cceac0535cd1c52f1859a28a8a0a97999a5142a50382c3c9c8a27e7e787b0856480eedd27833c2ead8b54a772e854f23d0a1a850a4c0107b4c8bff9f3a3bc8d21417b7d322e904a4ef22a6901c838d621cd0011ac142242043ac76a2a79cd3fecfb31cf17e554c8ae164672fb5b25ede181800540b00d80a84021ee1c61efa70dfd1a21211e2dfdeccf81961c01a005736c00212008 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_11_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (261, 0x3e87a8ba08, [0, 4, 5, 17, 7, 9, 20, 67, 14], [0, 4, 5, 17, 7, 45, 59, 9, 14, 67, 20], [0, 4, 5, 68, 14, 34, 7, 9, 20, 67]),
  (395, 0xe6076bbd18, [0, 1, 3, 18, 4, 5, 25, 78, 64, 68, 14], [0, 1, 3, 26, 46, 5, 66, 7, 22, 34, 76, 64, 82, 39], [0, 1, 3, 18, 4, 5, 25, 68, 64, 78, 14]),
  (486, 0x19679eb678, [0, 1, 5, 25, 58, 6, 61, 18, 64, 63, 20, 53], [0, 1, 5, 25, 58, 6, 61, 18, 64, 63, 20, 53], [0, 1, 5, 25, 58, 6, 61, 18, 64, 63, 20, 53]),
  (808, 0xe8503bb14c, [0, 4, 5, 17, 7, 20, 49, 54, 31, 82, 14, 12, 48], [0, 4, 5, 17, 7, 30, 18, 33, 48, 56, 14, 60, 31, 20], [0, 4, 5, 68, 14, 34, 7, 20, 22, 82, 31, 42]),
  (966, 0xd722c9b63c, [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14], [0, 4, 5, 64, 68, 78, 14]),
  (971, 0xcfb00dbd3c, [0, 1, 5, 25, 58, 8, 76, 56, 68, 64, 14, 78], [0, 1, 5, 25, 58, 8, 76, 20, 64, 78, 14, 68], [0, 1, 5, 25, 58, 8, 76, 20, 64, 78, 14, 68]),
  (1308, 0xb7789fb38a, [0, 5, 6, 14, 78, 7, 36, 67, 41, 48, 31, 82, 18], [0, 5, 6, 14, 78, 7, 36, 67, 31, 48, 82, 65], [0, 5, 6, 14, 78, 7, 36, 67, 31, 48, 82, 65]),
  (1778, 0xca4f6db4f6, [0, 1, 4, 61, 41, 6, 22, 25, 62], [0, 1, 4, 61, 41, 6, 22, 25, 62], [0, 1, 4, 61, 41, 6, 22, 25, 62]),
  (1870, 0x177589b72e, [0, 1, 5, 23, 46, 7, 10, 75, 84, 53, 63, 12], [0, 1, 5, 23, 46, 7, 10, 75, 84, 53, 63, 12], [0, 1, 5, 23, 46, 7, 10, 75, 84, 53, 63, 12]),
  (2356, 0x303c8db2c9, [0, 4, 8, 33, 14, 16, 29, 58, 73, 40, 81], [0, 4, 8, 33, 16, 23, 73, 58, 81, 40], [0, 4, 8, 33, 16, 21, 55, 58, 81, 40, 73]),
  (2422, 0x53eadab6e9, [0, 5, 7, 41, 42, 75, 9, 14, 37, 64, 78], [0, 5, 7, 33, 9, 14, 68, 64, 78], [0, 5, 7, 33, 9, 14, 68, 64, 78]),
  (2439, 0xfdb09cbe19, [0, 1, 5, 23, 46, 7, 47, 17, 31, 22, 24, 60, 14], [0, 1, 5, 23, 46, 7, 47, 24, 31, 14, 60, 54, 22, 27], [0, 1, 5, 23, 46, 7, 47, 24, 31, 22, 60, 54, 27]),
  (2526, 0x90298ab7b9, [0, 1, 7, 31, 47, 76, 9, 33, 35, 48, 24, 53], [0, 1, 7, 31, 47, 76, 9, 18, 67, 11, 25, 53], [0, 1, 7, 50, 9, 67, 11, 66, 25, 35, 53, 18]),
  (2870, 0x7a5dbcb6cd, [0, 5, 9, 73, 39, 12, 38, 66, 14, 78, 20, 25], [0, 5, 9, 73, 39, 81, 12, 38, 14, 66, 65, 78], [0, 5, 9, 73, 39, 81, 12, 20, 50, 68, 77, 78]),
  (2875, 0x62cf78bdcd, [0, 1, 5, 23, 66, 25, 6, 9, 44, 14, 64, 7], [0, 1, 5, 23, 66, 25, 6, 78, 9, 44, 64, 68], [0, 1, 5, 82, 6, 14, 64, 68, 78]),
  (2986, 0x2b670fb55d, [0, 1, 5, 25, 58, 7, 24, 9, 20, 49, 54, 27, 52, 59], [0, 1, 5, 25, 58, 7, 24, 14, 28, 59, 27, 54, 60], [0, 1, 5, 25, 58, 7, 24, 17, 9, 52, 12, 27, 54, 33]),
  (3330, 0x257518b40b, [0, 1, 5, 25, 43, 66, 58], [0, 1, 5, 25, 43, 66, 58], [0, 1, 5, 25, 43, 66, 58]),
  (3440, 0x4b3d59b0eb, [0, 5, 7, 33, 18, 8, 39, 22, 73, 56], [0, 5, 7, 33, 18, 8, 39, 14, 73, 22, 56], [0, 5, 7, 33, 18, 8, 39, 22, 73, 56]),
  (3486, 0x744fabb79b, [0, 5, 7, 24, 58, 8, 14, 25, 43, 74, 57, 16, 53, 12], [0, 5, 7, 24, 58, 8, 25, 14, 39, 32, 16, 43, 53], [0, 5, 7, 24, 58, 8, 25, 39, 32, 43, 74, 53, 65]),
  (3824, 0xdeea49b0f7, [0, 4, 5, 17, 12, 19, 73, 39, 22, 56], [0, 4, 5, 17, 12, 22, 39, 73, 56], [0, 4, 5, 68, 14, 34, 80, 12, 19, 48, 73, 22, 16]),
  (3833, 0x591f78b9f7, [0, 2, 4, 9, 73, 10, 32, 45, 7, 36, 75, 41, 58], [0, 2, 4, 9, 73, 10, 32, 45, 7, 19, 33, 41, 75, 57], [0, 2, 4, 9, 73, 10, 32, 45, 7, 36, 75, 41, 58]),
  (4030, 0xba0afcb7df, [0, 1, 5, 25, 12, 72, 47, 81, 45, 61, 44, 53, 14], [0, 1, 5, 25, 12, 72, 47, 40, 81, 31, 38, 53, 21], [0, 1, 5, 38, 66, 82, 12, 72, 53, 21, 28, 61, 37]),
]
private theorem chunk_11_hits_killed :
    ([261, 395, 486, 808, 966, 971, 1308, 1778, 1870, 2356, 2422, 2439, 2526, 2870, 2875, 2986, 3330, 3440, 3486, 3824, 3833, 4030]).all (fun idx12 =>
      chunk_11_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0xbe447bb000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((11 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xbe447bb000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 11 = 27 from rfl, baseQ_eq_11]
  have hseq : evalSliceS ((11 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x54f2757ed36ff65d91dff833208b43378baed59dfcbebe9fcb59950641652ef438df737d7717953f4a9dfe310d4e84b0c720dd80886c1277ecb98081b846129017450a2ee585b501e3d7a3d41ba083d23b50d97a669a122d49812844aa68d4305ed39399c267c7ce8c0d3cceac0535cd1c52f1859a28a8a0a97999a5142a50382c3c9c8a27e7e787b0856480eedd27833c2ead8b54a772e854f23d0a1a850a4c0107b4c8bff9f3a3bc8d21417b7d322e904a4ef22a6901c838d621cd0011ac142242043ac76a2a79cd3fecfb31cf17e554c8ae164672fb5b25ede181800540b00d80a84021ee1c61efa70dfd1a21211e2dfdeccf81961c01a005736c00212008 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 11 = 27 from rfl, baseS_eq_11]
  have hcc := checkChunk_spec [261, 395, 486, 808, 966, 971, 1308, 1778, 1870, 2356, 2422, 2439, 2526, 2870, 2875, 2986, 3330, 3440, 3486, 3824, 3833, 4030] S_INNER 0 0x54f2757ed36ff65d91dff833208b43378baed59dfcbebe9fcb59950641652ef438df737d7717953f4a9dfe310d4e84b0c720dd80886c1277ecb98081b846129017450a2ee585b501e3d7a3d41ba083d23b50d97a669a122d49812844aa68d4305ed39399c267c7ce8c0d3cceac0535cd1c52f1859a28a8a0a97999a5142a50382c3c9c8a27e7e787b0856480eedd27833c2ead8b54a772e854f23d0a1a850a4c0107b4c8bff9f3a3bc8d21417b7d322e904a4ef22a6901c838d621cd0011ac142242043ac76a2a79cd3fecfb31cf17e554c8ae164672fb5b25ede181800540b00d80a84021ee1c61efa70dfd1a21211e2dfdeccf81961c01a005736c00212008 chunk_11 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((11 <<< 12) ||| idx12)) (evalSliceS ((11 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([261, 395, 486, 808, 966, 971, 1308, 1778, 1870, 2356, 2422, 2439, 2526, 2870, 2875, 2986, 3330, 3440, 3486, 3824, 3833, 4030] : List Nat) := by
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

private theorem baseQ_eq_12 : evalListXor B_OUTER.reverse 28 0 = 0x1f3df9c000 := by decide
private theorem baseS_eq_12 : evalListXor S_OUTER.reverse 28 0 = 0x3009733d61ed79bdde064df1aa1700b2426687147fff96fb9fcfccde241826c3444548c2973be7b21bd633bc3bb88431688e094baa41393a1789aff79a61ab8776fe5ebb36797eb1738dc65c1b8022d13d51b1deaf9a74fec068e81aa080c3423bc9ac420e477ebf7fa39acd2371ec78f9d2b63dd366cd0314b33fd75ec240c1ad0980ac697e989701d0f121726d1eaae00399100b026d05af027cf9a950a48581b77ff2092fd676be2a4070a8d9ab1930887ef2d2fa1490d7999d5e6ef2020301a2a1df16a0ef7b5cf97468685532d63441594189943fa2db1e181d6ce80b807213e6d40601661397200829621c00807ad68af40001201e37822569021608c := by decide
private theorem chunk_12_0 : checkChunk [757, 846, 998, 1486, 1607, 1705, 1810, 2042, 2289, 3007, 3861, 3923, 4091] S_INNER_10 0 0x3009733d61ed79bdde064df1aa1700b2426687147fff96fb9fcfccde241826c3444548c2973be7b21bd633bc3bb88431688e094baa41393a1789aff79a61ab8776fe5ebb36797eb1738dc65c1b8022d13d51b1deaf9a74fec068e81aa080c3423bc9ac420e477ebf7fa39acd2371ec78f9d2b63dd366cd0314b33fd75ec240c1ad0980ac697e989701d0f121726d1eaae00399100b026d05af027cf9a950a48581b77ff2092fd676be2a4070a8d9ab1930887ef2d2fa1490d7999d5e6ef2020301a2a1df16a0ef7b5cf97468685532d63441594189943fa2db1e181d6ce80b807213e6d40601661397200829621c00807ad68af40001201e37822569021608c = true := by decide
private theorem chunk_12_1 : checkChunk [757, 846, 998, 1486, 1607, 1705, 1810, 2042, 2289, 3007, 3861, 3923, 4091] S_INNER_10 1 0x49ebbcd54a1a75c98fffdaf784890963b9c5bd84949f80924731f77a73052ad03edf6aec769f9ca757fdfa754b8eac1e96153d6840c5000a12abd4bfb163f0b81bdd0a2ea194ad9461dfc3d4d84005d2b2f9c82a269303456b91085c0660f01452db18865c0bcb54985518ec0c85c78ba04af0ec7a8199b02141936c042a9a102626968e0587eb98b385e4a0ae5ce3c33968d45a75867ab0c4f4182a1a8408401785c481791ef5bb3c050181fb1c20846427cf7b6bc8495c2ec2119ba04d241032501550f58bbaff860d2c3b544ada921fd46fa6d672e3d731e7e0a7b1084c980a92d21241780a61abfdcdff9a0000920a3d042e41961a61a25506ef8e002004 = true := by decide
private theorem chunk_12_2 : checkChunk [757, 846, 998, 1486, 1607, 1705, 1810, 2042, 2289, 3007, 3861, 3923, 4091] S_INNER_10 2 0x20738ca29271151fedfa465faff2fbef1d4535f86acf7ff881e36b502b11c008632b1ca448ed3ad4e0adcdea60695845734c997cf264909df5cbcc542e4bc2087920355346f919ae79e2d678e9a56575b1f6900143a43648022c9c0c250cfc2000454e3e50642e1e71e8e071cf6000d325c2541f10c5710288122d189012de2c1852ce063a6e96361a654b90c02c2408ac605ee024b44a6880063a021900020c48198a5f54e14a48b5c809ef8373697343460a0845b2689124a8884e0210080c206803460076fd9a48b00442239792036e186813018131adcc1407062814400055844000209a0e21400a70ba926121967dccc4dfa0020a2041a04dab80410000 = true := by decide
private theorem chunk_12_3 : checkChunk [757, 846, 998, 1486, 1607, 1705, 1810, 2042, 2289, 3007, 3861, 3923, 4091] S_INNER_10 3 0x6a98a7440e75b74dbfe5f87731da828780a6e00db9af06057f2e60e7ba5568b469b022c41701180896ed54a4e85c7c18f3d144800805830446188214e68e28081592da96540a23d10f05c9c9f05d628a10da43368fce924285bb1ad1896400007122cc7c2c8b92a11e47c13111d2d99f0a158f90b772846298188d89e1d4603024a4c082f97e9427d9fda022795616213b08b32b518216081e0205e799110004078739210d6d4294e22fac6972e2d346b469429c035580840713000044b20c3c22223c0b049749927b72bf3ff1581bbc12881221cf6a9180d04206204fd28c205837ac7f21821221d285bdc79e40e10c705ca85ea1940240008d69129e604088 = true := by decide
theorem chunk_12 : checkChunk [757, 846, 998, 1486, 1607, 1705, 1810, 2042, 2289, 3007, 3861, 3923, 4091] S_INNER 0 0x3009733d61ed79bdde064df1aa1700b2426687147fff96fb9fcfccde241826c3444548c2973be7b21bd633bc3bb88431688e094baa41393a1789aff79a61ab8776fe5ebb36797eb1738dc65c1b8022d13d51b1deaf9a74fec068e81aa080c3423bc9ac420e477ebf7fa39acd2371ec78f9d2b63dd366cd0314b33fd75ec240c1ad0980ac697e989701d0f121726d1eaae00399100b026d05af027cf9a950a48581b77ff2092fd676be2a4070a8d9ab1930887ef2d2fa1490d7999d5e6ef2020301a2a1df16a0ef7b5cf97468685532d63441594189943fa2db1e181d6ce80b807213e6d40601661397200829621c00807ad68af40001201e37822569021608c = true := by
  have hx0 : (0x3009733d61ed79bdde064df1aa1700b2426687147fff96fb9fcfccde241826c3444548c2973be7b21bd633bc3bb88431688e094baa41393a1789aff79a61ab8776fe5ebb36797eb1738dc65c1b8022d13d51b1deaf9a74fec068e81aa080c3423bc9ac420e477ebf7fa39acd2371ec78f9d2b63dd366cd0314b33fd75ec240c1ad0980ac697e989701d0f121726d1eaae00399100b026d05af027cf9a950a48581b77ff2092fd676be2a4070a8d9ab1930887ef2d2fa1490d7999d5e6ef2020301a2a1df16a0ef7b5cf97468685532d63441594189943fa2db1e181d6ce80b807213e6d40601661397200829621c00807ad68af40001201e37822569021608c ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x20738ca29271151fedfa465faff2fbef1d4535f86acf7ff881e36b502b11c008632b1ca448ed3ad4e0adcdea60695845734c997cf264909df5cbcc542e4bc2087920355346f919ae79e2d678e9a56575b1f6900143a43648022c9c0c250cfc2000454e3e50642e1e71e8e071cf6000d325c2541f10c5710288122d189012de2c1852ce063a6e96361a654b90c02c2408ac605ee024b44a6880063a021900020c48198a5f54e14a48b5c809ef8373697343460a0845b2689124a8884e0210080c206803460076fd9a48b00442239792036e186813018131adcc1407062814400055844000209a0e21400a70ba926121967dccc4dfa0020a2041a04dab80410000 := by decide
  have hx1 : (0x3009733d61ed79bdde064df1aa1700b2426687147fff96fb9fcfccde241826c3444548c2973be7b21bd633bc3bb88431688e094baa41393a1789aff79a61ab8776fe5ebb36797eb1738dc65c1b8022d13d51b1deaf9a74fec068e81aa080c3423bc9ac420e477ebf7fa39acd2371ec78f9d2b63dd366cd0314b33fd75ec240c1ad0980ac697e989701d0f121726d1eaae00399100b026d05af027cf9a950a48581b77ff2092fd676be2a4070a8d9ab1930887ef2d2fa1490d7999d5e6ef2020301a2a1df16a0ef7b5cf97468685532d63441594189943fa2db1e181d6ce80b807213e6d40601661397200829621c00807ad68af40001201e37822569021608c ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x49ebbcd54a1a75c98fffdaf784890963b9c5bd84949f80924731f77a73052ad03edf6aec769f9ca757fdfa754b8eac1e96153d6840c5000a12abd4bfb163f0b81bdd0a2ea194ad9461dfc3d4d84005d2b2f9c82a269303456b91085c0660f01452db18865c0bcb54985518ec0c85c78ba04af0ec7a8199b02141936c042a9a102626968e0587eb98b385e4a0ae5ce3c33968d45a75867ab0c4f4182a1a8408401785c481791ef5bb3c050181fb1c20846427cf7b6bc8495c2ec2119ba04d241032501550f58bbaff860d2c3b544ada921fd46fa6d672e3d731e7e0a7b1084c980a92d21241780a61abfdcdff9a0000920a3d042e41961a61a25506ef8e002004 := by decide
  have hx2 : (0x20738ca29271151fedfa465faff2fbef1d4535f86acf7ff881e36b502b11c008632b1ca448ed3ad4e0adcdea60695845734c997cf264909df5cbcc542e4bc2087920355346f919ae79e2d678e9a56575b1f6900143a43648022c9c0c250cfc2000454e3e50642e1e71e8e071cf6000d325c2541f10c5710288122d189012de2c1852ce063a6e96361a654b90c02c2408ac605ee024b44a6880063a021900020c48198a5f54e14a48b5c809ef8373697343460a0845b2689124a8884e0210080c206803460076fd9a48b00442239792036e186813018131adcc1407062814400055844000209a0e21400a70ba926121967dccc4dfa0020a2041a04dab80410000 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x6a98a7440e75b74dbfe5f87731da828780a6e00db9af06057f2e60e7ba5568b469b022c41701180896ed54a4e85c7c18f3d144800805830446188214e68e28081592da96540a23d10f05c9c9f05d628a10da43368fce924285bb1ad1896400007122cc7c2c8b92a11e47c13111d2d99f0a158f90b772846298188d89e1d4603024a4c082f97e9427d9fda022795616213b08b32b518216081e0205e799110004078739210d6d4294e22fac6972e2d346b469429c035580840713000044b20c3c22223c0b049749927b72bf3ff1581bbc12881221cf6a9180d04206204fd28c205837ac7f21821221d285bdc79e40e10c705ca85ea1940240008d69129e604088 := by decide
  have h01 : checkChunk [757, 846, 998, 1486, 1607, 1705, 1810, 2042, 2289, 3007, 3861, 3923, 4091] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x3009733d61ed79bdde064df1aa1700b2426687147fff96fb9fcfccde241826c3444548c2973be7b21bd633bc3bb88431688e094baa41393a1789aff79a61ab8776fe5ebb36797eb1738dc65c1b8022d13d51b1deaf9a74fec068e81aa080c3423bc9ac420e477ebf7fa39acd2371ec78f9d2b63dd366cd0314b33fd75ec240c1ad0980ac697e989701d0f121726d1eaae00399100b026d05af027cf9a950a48581b77ff2092fd676be2a4070a8d9ab1930887ef2d2fa1490d7999d5e6ef2020301a2a1df16a0ef7b5cf97468685532d63441594189943fa2db1e181d6ce80b807213e6d40601661397200829621c00807ad68af40001201e37822569021608c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_12_0, by rw [hx1]; exact chunk_12_1⟩
  have h23 : checkChunk [757, 846, 998, 1486, 1607, 1705, 1810, 2042, 2289, 3007, 3861, 3923, 4091] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x20738ca29271151fedfa465faff2fbef1d4535f86acf7ff881e36b502b11c008632b1ca448ed3ad4e0adcdea60695845734c997cf264909df5cbcc542e4bc2087920355346f919ae79e2d678e9a56575b1f6900143a43648022c9c0c250cfc2000454e3e50642e1e71e8e071cf6000d325c2541f10c5710288122d189012de2c1852ce063a6e96361a654b90c02c2408ac605ee024b44a6880063a021900020c48198a5f54e14a48b5c809ef8373697343460a0845b2689124a8884e0210080c206803460076fd9a48b00442239792036e186813018131adcc1407062814400055844000209a0e21400a70ba926121967dccc4dfa0020a2041a04dab80410000 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_12_2, by rw [hx2]; exact chunk_12_3⟩
  change checkChunk [757, 846, 998, 1486, 1607, 1705, 1810, 2042, 2289, 3007, 3861, 3923, 4091] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x3009733d61ed79bdde064df1aa1700b2426687147fff96fb9fcfccde241826c3444548c2973be7b21bd633bc3bb88431688e094baa41393a1789aff79a61ab8776fe5ebb36797eb1738dc65c1b8022d13d51b1deaf9a74fec068e81aa080c3423bc9ac420e477ebf7fa39acd2371ec78f9d2b63dd366cd0314b33fd75ec240c1ad0980ac697e989701d0f121726d1eaae00399100b026d05af027cf9a950a48581b77ff2092fd676be2a4070a8d9ab1930887ef2d2fa1490d7999d5e6ef2020301a2a1df16a0ef7b5cf97468685532d63441594189943fa2db1e181d6ce80b807213e6d40601661397200829621c00807ad68af40001201e37822569021608c = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_12_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (757, 0x2ade9ecaf4, [0, 1, 7, 50, 9, 67, 11, 66, 25, 35, 53, 18], [0, 1, 7, 31, 47, 76, 9, 33, 35, 48, 24, 53], [0, 1, 7, 31, 47, 76, 9, 18, 67, 11, 25, 53]),
  (846, 0x7f0398c72c, [0, 3, 6, 65, 7, 25, 84, 34, 13], [0, 3, 6, 47, 7, 14, 56, 13, 30, 84, 34, 25], [0, 3, 6, 47, 7, 14, 25, 84, 13, 34]),
  (998, 0xbcc0c8c67c, [0, 6, 7, 66, 9, 24, 38, 59, 69, 46, 60, 48, 14], [0, 6, 7, 8, 9, 12, 41, 60, 38, 48, 69, 34], [0, 6, 7, 8, 9, 12, 60, 36, 43, 69, 58, 38, 20]),
  (1486, 0x6540cfc73a, [0, 2, 3, 25, 34, 84, 13], [0, 2, 3, 25, 34, 84, 13], [0, 2, 3, 25, 34, 84, 13]),
  (1607, 0x7762eece26, [0, 7, 8, 36, 37, 52, 9, 11, 14, 18, 39, 33, 26], [0, 7, 8, 36, 37, 52, 9, 11, 14, 18, 39, 33, 26], [0, 7, 8, 36, 37, 52, 9, 11, 14, 18, 39, 33, 26]),
  (1705, 0x48101cc956, [0, 1, 3, 18, 33, 41, 61], [0, 1, 3, 18, 33, 41, 61], [0, 1, 3, 18, 33, 41, 61]),
  (1810, 0x1dcd1ac48e, [0, 2, 4, 9, 59, 63, 73], [0, 2, 4, 9, 59, 63, 73], [0, 2, 4, 9, 59, 63, 73]),
  (2042, 0xf367f8c5fe, [0, 2, 3, 34, 13, 40, 9, 15, 59, 63, 73], [0, 2, 3, 34, 13, 40, 9, 15, 59, 63, 73], [0, 2, 3, 34, 13, 40, 9, 15, 59, 63, 73]),
  (2289, 0xeb7d7ec8f1, [0, 1, 4, 18, 33, 61, 41], [0, 1, 4, 18, 33, 61, 41], [0, 1, 4, 18, 33, 61, 41]),
  (3007, 0x8b431fcfdd, [0, 1, 4, 18, 33, 61, 41], [0, 1, 4, 18, 33, 61, 41], [0, 1, 4, 18, 33, 61, 41]),
  (3861, 0xcf3039ca8f, [0, 7, 9, 14, 43, 77, 16, 17, 30, 65, 53, 39], [0, 7, 9, 14, 16, 29, 30, 39, 18, 34, 53, 22, 65], [0, 7, 9, 14, 43, 77, 16, 58, 53, 39, 27, 24, 18]),
  (3923, 0x33819bccaf, [0, 2, 3, 27, 29, 34, 40], [0, 2, 3, 27, 29, 34, 40], [0, 2, 3, 27, 29, 34, 40]),
  (4091, 0xf042cbcdff, [0, 6, 7, 36, 28, 56, 9, 14, 74, 32, 21, 30, 37, 39], [0, 6, 7, 36, 28, 56, 9, 14, 32, 39, 13, 82], [0, 6, 7, 36, 9, 14, 32, 39, 34, 45]),
]
private theorem chunk_12_hits_killed :
    ([757, 846, 998, 1486, 1607, 1705, 1810, 2042, 2289, 3007, 3861, 3923, 4091]).all (fun idx12 =>
      chunk_12_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x1f3df9c000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((12 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x1f3df9c000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 12 = 28 from rfl, baseQ_eq_12]
  have hseq : evalSliceS ((12 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x3009733d61ed79bdde064df1aa1700b2426687147fff96fb9fcfccde241826c3444548c2973be7b21bd633bc3bb88431688e094baa41393a1789aff79a61ab8776fe5ebb36797eb1738dc65c1b8022d13d51b1deaf9a74fec068e81aa080c3423bc9ac420e477ebf7fa39acd2371ec78f9d2b63dd366cd0314b33fd75ec240c1ad0980ac697e989701d0f121726d1eaae00399100b026d05af027cf9a950a48581b77ff2092fd676be2a4070a8d9ab1930887ef2d2fa1490d7999d5e6ef2020301a2a1df16a0ef7b5cf97468685532d63441594189943fa2db1e181d6ce80b807213e6d40601661397200829621c00807ad68af40001201e37822569021608c := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 12 = 28 from rfl, baseS_eq_12]
  have hcc := checkChunk_spec [757, 846, 998, 1486, 1607, 1705, 1810, 2042, 2289, 3007, 3861, 3923, 4091] S_INNER 0 0x3009733d61ed79bdde064df1aa1700b2426687147fff96fb9fcfccde241826c3444548c2973be7b21bd633bc3bb88431688e094baa41393a1789aff79a61ab8776fe5ebb36797eb1738dc65c1b8022d13d51b1deaf9a74fec068e81aa080c3423bc9ac420e477ebf7fa39acd2371ec78f9d2b63dd366cd0314b33fd75ec240c1ad0980ac697e989701d0f121726d1eaae00399100b026d05af027cf9a950a48581b77ff2092fd676be2a4070a8d9ab1930887ef2d2fa1490d7999d5e6ef2020301a2a1df16a0ef7b5cf97468685532d63441594189943fa2db1e181d6ce80b807213e6d40601661397200829621c00807ad68af40001201e37822569021608c chunk_12 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((12 <<< 12) ||| idx12)) (evalSliceS ((12 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([757, 846, 998, 1486, 1607, 1705, 1810, 2042, 2289, 3007, 3861, 3923, 4091] : List Nat) := by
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

private theorem baseQ_eq_13 : evalListXor B_OUTER.reverse 29 0 = 0x82478ad000 := by decide
private theorem baseS_eq_13 : evalListXor S_OUTER.reverse 29 0 = 0x3b7616667deed9b7ac679eafa52b7f5f9982d55768a42e9d3afb6436e87062745d3a9829f8f0a9190832a95434f450a604c959a0d00596f6fd3261f51e49eaa8154ff050f3f9a340dc8a6191c7a5422912d9d51e6be8144829adbc00a02c8c340c1d5f95c1754e8f315dee5fe52910dd2c58ecc2a0490bc23d5a08e5903a743c2fbdad7b366a86272c606524f8fd6e194246e92365075088d496211203940a582efa3de89b6a4a8f9585a9230b27720fd74e8df87ef2010d7c5821cd62d9202040e0ecd98ae5bed0270dcc5619368387398c849581a172fba9fde581f35f88d07fd5156ea01c1e216faa80ea986120107fd5440ba0061e01e9a02a7e9661a084 := by decide
private theorem chunk_13_0 : checkChunk [258, 1039, 1043, 1109, 1187, 1243, 1454, 2070, 2296, 2307, 2475, 2541, 3105, 3148, 3503, 3596] S_INNER_10 0 0x3b7616667deed9b7ac679eafa52b7f5f9982d55768a42e9d3afb6436e87062745d3a9829f8f0a9190832a95434f450a604c959a0d00596f6fd3261f51e49eaa8154ff050f3f9a340dc8a6191c7a5422912d9d51e6be8144829adbc00a02c8c340c1d5f95c1754e8f315dee5fe52910dd2c58ecc2a0490bc23d5a08e5903a743c2fbdad7b366a86272c606524f8fd6e194246e92365075088d496211203940a582efa3de89b6a4a8f9585a9230b27720fd74e8df87ef2010d7c5821cd62d9202040e0ecd98ae5bed0270dcc5619368387398c849581a172fba9fde581f35f88d07fd5156ea01c1e216faa80ea986120107fd5440ba0061e01e9a02a7e9661a084 = true := by decide
private theorem chunk_13_1 : checkChunk [258, 1039, 1043, 1109, 1187, 1243, 1454, 2070, 2296, 2307, 2475, 2541, 3105, 3148, 3503, 3596] S_INNER_10 1 0x719d3d80e1ea7be5fe7820873b030637046100a2bbc45760c4366f817934cac857a1a649a71c8bc57e72301abcc174fb8454845c2a64856f4ee12fb5d68c00a879fd1f95e10a993faa6d7e20de5d45d6b3f50629a782b042ae3a3add0c4470147d7addd7bd9af2305ef2cf1f3b9bc991038f374d07fefea22d50a874e1fcca20134ba3fff57a8436eff88e9641875c30d52e04e810310ce84a921ef78385085061648e96c2e64253c2620ca5fab6c83a2061c56c3815e9185fe3a983247b241042aad3948e040ad814cf772bcbf90a38451cfea74f4ad2d6b5abe4a7949944f07266f911a1040221fd254d979440e08a7245288aa1901661a88d0ec78840e00c = true := by decide
private theorem chunk_13_2 : checkChunk [258, 1039, 1043, 1109, 1187, 1243, 1454, 2070, 2296, 2307, 2475, 2541, 3105, 3148, 3503, 3596] S_INNER_10 2 0x18050df739811b339c7dbc2f1078f4bba0e188de4594a80a02e4f3ab212020100a55d001996e2db6c9220785972680a0610d204898c515f8a981375e49a432181b0020e806672d05b2506b8cefb82571b0fa5e02c2b5854fc787ae8d2f287c202fe48b6fb1f5177ab74f3782f87e0ec9860793be6dba16108403160075c48e1c2d3ffb77ca93f998461821a62ff79bfb40268e5241033c300e603cdf8001021c3ef8c048ef19fda04baf04cb82d981cd0700001f166fc8d5558930568626080c5092c5827bf94dbdda725f52bc2442a934d0f91298b900ac485803060d8548682d706b03c0e6066116d2f0d29c21c18e05b4e87b400406204b7845838601c008 = true := by decide
private theorem chunk_13_3 : checkChunk [258, 1039, 1043, 1109, 1187, 1243, 1454, 2070, 2296, 2307, 2475, 2541, 3105, 3148, 3503, 3596] S_INNER_10 3 0x52ee2611a585b961ce6202078e508dd33d025d2b96f4d1f7fc29f81cb06488ac00ceee61c6820f6abf629ecb1f13a4fde190fdb462a406611a52791e8161d81877b2cf2d1494177ac4b7743df640228e11d68d350edf214540102850834080005e83092dcd1aabc5d8e016c226ccd785a9d04831ca0de3709409b6910402300011c9f5f30983fb898580ca14968da9d2d74e6399343560509064033a0010001471667336b695f57c1c48a14d73483bf8f02f488b508820c07632b818c0840c3c52d8facf7f18f9b5e9b0e42f6eebcb16484083205652a081540e02206a43844820c3877cc1fe1a61845d3daf90000114082484fa41920e400a55613a98208080 = true := by decide
theorem chunk_13 : checkChunk [258, 1039, 1043, 1109, 1187, 1243, 1454, 2070, 2296, 2307, 2475, 2541, 3105, 3148, 3503, 3596] S_INNER 0 0x3b7616667deed9b7ac679eafa52b7f5f9982d55768a42e9d3afb6436e87062745d3a9829f8f0a9190832a95434f450a604c959a0d00596f6fd3261f51e49eaa8154ff050f3f9a340dc8a6191c7a5422912d9d51e6be8144829adbc00a02c8c340c1d5f95c1754e8f315dee5fe52910dd2c58ecc2a0490bc23d5a08e5903a743c2fbdad7b366a86272c606524f8fd6e194246e92365075088d496211203940a582efa3de89b6a4a8f9585a9230b27720fd74e8df87ef2010d7c5821cd62d9202040e0ecd98ae5bed0270dcc5619368387398c849581a172fba9fde581f35f88d07fd5156ea01c1e216faa80ea986120107fd5440ba0061e01e9a02a7e9661a084 = true := by
  have hx0 : (0x3b7616667deed9b7ac679eafa52b7f5f9982d55768a42e9d3afb6436e87062745d3a9829f8f0a9190832a95434f450a604c959a0d00596f6fd3261f51e49eaa8154ff050f3f9a340dc8a6191c7a5422912d9d51e6be8144829adbc00a02c8c340c1d5f95c1754e8f315dee5fe52910dd2c58ecc2a0490bc23d5a08e5903a743c2fbdad7b366a86272c606524f8fd6e194246e92365075088d496211203940a582efa3de89b6a4a8f9585a9230b27720fd74e8df87ef2010d7c5821cd62d9202040e0ecd98ae5bed0270dcc5619368387398c849581a172fba9fde581f35f88d07fd5156ea01c1e216faa80ea986120107fd5440ba0061e01e9a02a7e9661a084 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x18050df739811b339c7dbc2f1078f4bba0e188de4594a80a02e4f3ab212020100a55d001996e2db6c9220785972680a0610d204898c515f8a981375e49a432181b0020e806672d05b2506b8cefb82571b0fa5e02c2b5854fc787ae8d2f287c202fe48b6fb1f5177ab74f3782f87e0ec9860793be6dba16108403160075c48e1c2d3ffb77ca93f998461821a62ff79bfb40268e5241033c300e603cdf8001021c3ef8c048ef19fda04baf04cb82d981cd0700001f166fc8d5558930568626080c5092c5827bf94dbdda725f52bc2442a934d0f91298b900ac485803060d8548682d706b03c0e6066116d2f0d29c21c18e05b4e87b400406204b7845838601c008 := by decide
  have hx1 : (0x3b7616667deed9b7ac679eafa52b7f5f9982d55768a42e9d3afb6436e87062745d3a9829f8f0a9190832a95434f450a604c959a0d00596f6fd3261f51e49eaa8154ff050f3f9a340dc8a6191c7a5422912d9d51e6be8144829adbc00a02c8c340c1d5f95c1754e8f315dee5fe52910dd2c58ecc2a0490bc23d5a08e5903a743c2fbdad7b366a86272c606524f8fd6e194246e92365075088d496211203940a582efa3de89b6a4a8f9585a9230b27720fd74e8df87ef2010d7c5821cd62d9202040e0ecd98ae5bed0270dcc5619368387398c849581a172fba9fde581f35f88d07fd5156ea01c1e216faa80ea986120107fd5440ba0061e01e9a02a7e9661a084 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x719d3d80e1ea7be5fe7820873b030637046100a2bbc45760c4366f817934cac857a1a649a71c8bc57e72301abcc174fb8454845c2a64856f4ee12fb5d68c00a879fd1f95e10a993faa6d7e20de5d45d6b3f50629a782b042ae3a3add0c4470147d7addd7bd9af2305ef2cf1f3b9bc991038f374d07fefea22d50a874e1fcca20134ba3fff57a8436eff88e9641875c30d52e04e810310ce84a921ef78385085061648e96c2e64253c2620ca5fab6c83a2061c56c3815e9185fe3a983247b241042aad3948e040ad814cf772bcbf90a38451cfea74f4ad2d6b5abe4a7949944f07266f911a1040221fd254d979440e08a7245288aa1901661a88d0ec78840e00c := by decide
  have hx2 : (0x18050df739811b339c7dbc2f1078f4bba0e188de4594a80a02e4f3ab212020100a55d001996e2db6c9220785972680a0610d204898c515f8a981375e49a432181b0020e806672d05b2506b8cefb82571b0fa5e02c2b5854fc787ae8d2f287c202fe48b6fb1f5177ab74f3782f87e0ec9860793be6dba16108403160075c48e1c2d3ffb77ca93f998461821a62ff79bfb40268e5241033c300e603cdf8001021c3ef8c048ef19fda04baf04cb82d981cd0700001f166fc8d5558930568626080c5092c5827bf94dbdda725f52bc2442a934d0f91298b900ac485803060d8548682d706b03c0e6066116d2f0d29c21c18e05b4e87b400406204b7845838601c008 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x52ee2611a585b961ce6202078e508dd33d025d2b96f4d1f7fc29f81cb06488ac00ceee61c6820f6abf629ecb1f13a4fde190fdb462a406611a52791e8161d81877b2cf2d1494177ac4b7743df640228e11d68d350edf214540102850834080005e83092dcd1aabc5d8e016c226ccd785a9d04831ca0de3709409b6910402300011c9f5f30983fb898580ca14968da9d2d74e6399343560509064033a0010001471667336b695f57c1c48a14d73483bf8f02f488b508820c07632b818c0840c3c52d8facf7f18f9b5e9b0e42f6eebcb16484083205652a081540e02206a43844820c3877cc1fe1a61845d3daf90000114082484fa41920e400a55613a98208080 := by decide
  have h01 : checkChunk [258, 1039, 1043, 1109, 1187, 1243, 1454, 2070, 2296, 2307, 2475, 2541, 3105, 3148, 3503, 3596] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x3b7616667deed9b7ac679eafa52b7f5f9982d55768a42e9d3afb6436e87062745d3a9829f8f0a9190832a95434f450a604c959a0d00596f6fd3261f51e49eaa8154ff050f3f9a340dc8a6191c7a5422912d9d51e6be8144829adbc00a02c8c340c1d5f95c1754e8f315dee5fe52910dd2c58ecc2a0490bc23d5a08e5903a743c2fbdad7b366a86272c606524f8fd6e194246e92365075088d496211203940a582efa3de89b6a4a8f9585a9230b27720fd74e8df87ef2010d7c5821cd62d9202040e0ecd98ae5bed0270dcc5619368387398c849581a172fba9fde581f35f88d07fd5156ea01c1e216faa80ea986120107fd5440ba0061e01e9a02a7e9661a084 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_13_0, by rw [hx1]; exact chunk_13_1⟩
  have h23 : checkChunk [258, 1039, 1043, 1109, 1187, 1243, 1454, 2070, 2296, 2307, 2475, 2541, 3105, 3148, 3503, 3596] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x18050df739811b339c7dbc2f1078f4bba0e188de4594a80a02e4f3ab212020100a55d001996e2db6c9220785972680a0610d204898c515f8a981375e49a432181b0020e806672d05b2506b8cefb82571b0fa5e02c2b5854fc787ae8d2f287c202fe48b6fb1f5177ab74f3782f87e0ec9860793be6dba16108403160075c48e1c2d3ffb77ca93f998461821a62ff79bfb40268e5241033c300e603cdf8001021c3ef8c048ef19fda04baf04cb82d981cd0700001f166fc8d5558930568626080c5092c5827bf94dbdda725f52bc2442a934d0f91298b900ac485803060d8548682d706b03c0e6066116d2f0d29c21c18e05b4e87b400406204b7845838601c008 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_13_2, by rw [hx2]; exact chunk_13_3⟩
  change checkChunk [258, 1039, 1043, 1109, 1187, 1243, 1454, 2070, 2296, 2307, 2475, 2541, 3105, 3148, 3503, 3596] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x3b7616667deed9b7ac679eafa52b7f5f9982d55768a42e9d3afb6436e87062745d3a9829f8f0a9190832a95434f450a604c959a0d00596f6fd3261f51e49eaa8154ff050f3f9a340dc8a6191c7a5422912d9d51e6be8144829adbc00a02c8c340c1d5f95c1754e8f315dee5fe52910dd2c58ecc2a0490bc23d5a08e5903a743c2fbdad7b366a86272c606524f8fd6e194246e92365075088d496211203940a582efa3de89b6a4a8f9585a9230b27720fd74e8df87ef2010d7c5821cd62d9202040e0ecd98ae5bed0270dcc5619368387398c849581a172fba9fde581f35f88d07fd5156ea01c1e216faa80ea986120107fd5440ba0061e01e9a02a7e9661a084 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_13_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (258, 0x8a63bbd408, [0, 2, 3, 25, 5, 23, 33, 54, 16, 17, 40, 81, 24], [0, 2, 3, 17, 5, 23, 24, 77, 81, 16, 58, 25, 36], [0, 2, 3, 17, 5, 14, 33, 81, 40, 58, 16, 73]),
  (1039, 0x1d6538df02, [0, 4, 6, 58, 80, 7, 41, 33, 12, 48, 43, 70, 11], [0, 4, 6, 58, 80, 7, 41, 33, 48, 79, 44, 70], [0, 4, 6, 58, 80, 7, 41, 33, 48, 79, 44, 70]),
  (1043, 0x9bcd9bdc82, [0, 7, 9, 14, 63, 43, 11, 53, 68, 84, 17, 12], [0, 7, 9, 14, 63, 11, 12, 68, 17, 34, 51], [0, 7, 9, 14, 63, 43, 11, 41, 17, 33, 37, 34, 27]),
  (1109, 0x677c39daa2, [0, 2, 4, 20, 5, 27, 37, 36, 74, 72, 79, 47], [0, 2, 4, 20, 5, 27, 79, 52, 74, 29, 47, 54], [0, 2, 4, 59, 9, 62, 7, 20, 5, 47, 74, 37, 72]),
  (1187, 0x41c19ddc52, [0, 14, 16, 72, 19, 35, 17, 24, 30, 77], [0, 14, 16, 72, 19, 35, 17, 24, 30, 77], [0, 14, 16, 72, 19, 35, 17, 24, 30, 77]),
  (1243, 0xbffcfaddb2, [0, 3, 4, 8, 39, 5, 22, 7, 32, 34, 45], [0, 3, 4, 8, 39, 5, 22, 7, 32, 34, 45], [0, 3, 4, 8, 39, 5, 22, 7, 32, 34, 45]),
  (1454, 0x1fc88dd75a, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (2070, 0xce80ced681, [0, 1, 4, 18, 33, 61, 41], [0, 1, 4, 18, 33, 61, 41], [0, 1, 4, 18, 33, 61, 41]),
  (2296, 0xf1f23cd1f1, [0, 3, 4, 18, 30, 61, 33, 41], [0, 3, 4, 18, 30, 61, 33, 41], [0, 3, 4, 18, 30, 61, 33, 41]),
  (2307, 0x894688dc09, [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34], [0, 4, 5, 17, 51, 68, 34]),
  (2475, 0x4a85d8dd59, [0, 2, 3, 17, 34, 68, 51], [0, 2, 3, 17, 34, 68, 51], [0, 2, 3, 17, 34, 68, 51]),
  (2541, 0xb6347adb79, [0, 4, 5, 68, 14, 34, 8, 18, 47, 61, 79, 29, 77], [0, 4, 5, 68, 14, 34, 8, 18, 47, 61, 79, 29, 77], [0, 4, 5, 68, 14, 34, 80, 8, 18, 47, 79, 44]),
  (3105, 0x82f6a9d843, [0, 1, 4, 33, 14, 46, 15, 45, 62, 17, 65, 16], [0, 1, 4, 33, 15, 62, 17, 65, 16, 46], [0, 1, 4, 61, 41, 15, 62, 25, 17, 65, 16, 46]),
  (3148, 0x7d965cd323, [0, 1, 3, 12, 13, 34, 59, 32, 45, 31, 77, 64], [0, 1, 3, 12, 13, 34, 59, 81, 80, 32, 77, 31], [0, 1, 3, 12, 13, 34, 59, 31, 77, 80, 32]),
  (3503, 0x1cedbedf5b, [0, 1, 5, 23, 7, 9, 14, 44, 70, 48, 79, 45], [0, 1, 5, 38, 7, 9, 14, 44, 37, 70, 58, 48], [0, 1, 5, 23, 7, 17, 56, 45, 58, 48, 66, 70, 42]),
  (3596, 0x54213ad307, [0, 1, 4, 8, 30, 10, 57, 17, 19, 77, 24], [0, 1, 4, 8, 30, 10, 57, 17, 19, 77, 24], [0, 1, 4, 8, 30, 10, 57, 17, 19, 77, 24]),
]
private theorem chunk_13_hits_killed :
    ([258, 1039, 1043, 1109, 1187, 1243, 1454, 2070, 2296, 2307, 2475, 2541, 3105, 3148, 3503, 3596]).all (fun idx12 =>
      chunk_13_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x82478ad000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((13 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x82478ad000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 13 = 29 from rfl, baseQ_eq_13]
  have hseq : evalSliceS ((13 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x3b7616667deed9b7ac679eafa52b7f5f9982d55768a42e9d3afb6436e87062745d3a9829f8f0a9190832a95434f450a604c959a0d00596f6fd3261f51e49eaa8154ff050f3f9a340dc8a6191c7a5422912d9d51e6be8144829adbc00a02c8c340c1d5f95c1754e8f315dee5fe52910dd2c58ecc2a0490bc23d5a08e5903a743c2fbdad7b366a86272c606524f8fd6e194246e92365075088d496211203940a582efa3de89b6a4a8f9585a9230b27720fd74e8df87ef2010d7c5821cd62d9202040e0ecd98ae5bed0270dcc5619368387398c849581a172fba9fde581f35f88d07fd5156ea01c1e216faa80ea986120107fd5440ba0061e01e9a02a7e9661a084 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 13 = 29 from rfl, baseS_eq_13]
  have hcc := checkChunk_spec [258, 1039, 1043, 1109, 1187, 1243, 1454, 2070, 2296, 2307, 2475, 2541, 3105, 3148, 3503, 3596] S_INNER 0 0x3b7616667deed9b7ac679eafa52b7f5f9982d55768a42e9d3afb6436e87062745d3a9829f8f0a9190832a95434f450a604c959a0d00596f6fd3261f51e49eaa8154ff050f3f9a340dc8a6191c7a5422912d9d51e6be8144829adbc00a02c8c340c1d5f95c1754e8f315dee5fe52910dd2c58ecc2a0490bc23d5a08e5903a743c2fbdad7b366a86272c606524f8fd6e194246e92365075088d496211203940a582efa3de89b6a4a8f9585a9230b27720fd74e8df87ef2010d7c5821cd62d9202040e0ecd98ae5bed0270dcc5619368387398c849581a172fba9fde581f35f88d07fd5156ea01c1e216faa80ea986120107fd5440ba0061e01e9a02a7e9661a084 chunk_13 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((13 <<< 12) ||| idx12)) (evalSliceS ((13 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([258, 1039, 1043, 1109, 1187, 1243, 1454, 2070, 2296, 2307, 2475, 2541, 3105, 3148, 3503, 3596] : List Nat) := by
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

private theorem baseQ_eq_14 : evalListXor B_OUTER.reverse 30 0 = 0xeb0269e000 := by decide
private theorem baseS_eq_14 : evalListXor S_OUTER.reverse 30 0 = 0x4cd8ae23ee80bd0bace579e5848058e3bb8b6001e0861900e66270585665e06066b76bc64d0f347b534fd2a15f0eae35949d84dc5a6cb80dd6a2c0f7627fe8680d17ab57b08a1aaf218fdb15ce403377b38d1051445037600d10b148062c70240be83fc638828bd5bd5786f6c2b951978042f97d04c820202d51286a54a470a00327a3f7d10c0229dcc729adbcf52b996e00bac860a4424c4cd63c728a840ac02d7688a08b8444be8715ab933b1d9505275589107a287a1d4fd019c322fd546857c5ede41c8dd9503585ac3e0cfef2d22d4c0fb2960ad87425a5e7c3921e9c1857d2921ae10c1021c3d7a8c11a4100927f1e041e4186102129553ed50e612014 := by decide
private theorem chunk_14_0 : checkChunk [407, 1594, 1748, 2234, 3161, 3863] S_INNER_10 0 0x4cd8ae23ee80bd0bace579e5848058e3bb8b6001e0861900e66270585665e06066b76bc64d0f347b534fd2a15f0eae35949d84dc5a6cb80dd6a2c0f7627fe8680d17ab57b08a1aaf218fdb15ce403377b38d1051445037600d10b148062c70240be83fc638828bd5bd5786f6c2b951978042f97d04c820202d51286a54a470a00327a3f7d10c0229dcc729adbcf52b996e00bac860a4424c4cd63c728a840ac02d7688a08b8444be8715ab933b1d9505275589107a287a1d4fd019c322fd546857c5ede41c8dd9503585ac3e0cfef2d22d4c0fb2960ad87425a5e7c3921e9c1857d2921ae10c1021c3d7a8c11a4100927f1e041e4186102129553ed50e612014 = true := by decide
private theorem chunk_14_1 : checkChunk [407, 1594, 1748, 2234, 3161, 3863] S_INNER_10 1 0x63385c572841f59fefac7cd1aa8218b2668b5f433e660fd18af7befc72148dc6c2c55a612e316a7250f4befd73b8a6814005920a00dab9465718eb7aaba026861a54492a27920d05768c4a4d7b8348812a1c366883a936a8a873795aa448c047a8fbd84446d376ad2f8a7b61c0b88dbaf9522f2a37fd5403d5b88fb2562cebc3fd1ad73121c00381f5fc21f058f19b0f968570315921e2cd2d203970a9508c862e83bded2084c62d0f20e15ca8c2f30d07ac1843ccf92086c6b918d645f5058558fd2a9186c6d5806471743de317b6d51dc758058e1785939f3e6e5f5d850385a617e65e0140c21515865bc1660c008728e689f4010184168781a6c1040609c = true := by decide
private theorem chunk_14_2 : checkChunk [407, 1594, 1748, 2234, 3161, 3863] S_INNER_10 2 0x6fabb5b2aaef7f8f9cff5b6531d3d30782e83d88cdb69f97de7de7c59f35a20431d823ee2c91b0d4925f7c70fcdc7e33f159fd3412ac3b038211965c359230d803587bef451494ea4f55d108e65d542f11ae9b4ded0da667e33aa3c5892880302811eb3c4802d2203b455f2bdfee4f832a1d8601c93b3df29408368fb15a8a8001a5f5fb2df57d96b6bf6d2f6bffde7b6c60ddb944a02ef4962021bf091102843d747500fff7f391593f067bb2e366c7f71b04f712b5b3c566010858c6027c4447b7c4bfed912a3dc8fa3f3aa9ec33fc201072358f12aa23c40001446cc45ca00577ec7781f60861baafd8f91e01e10c057fa86ea18408008b8d51281e014098 = true := by decide
private theorem chunk_14_3 : checkChunk [407, 1594, 1748, 2234, 3161, 3863] S_INNER_10 3 0x25409e5436ebddddcee0e54daffbaa6f1f0be87d1ed6e66a20b0ec720e710ab83b431d8e737d9208e41fe53e74e95a6e71c420c8e8cd289a31c2d81cfd57dad86fea942a57e7ae9539b2ceb9ffa553d0b082487a2167026d64ad251825407c105976697e34ed6e9f54ea7e6b015c96cf05ca5d8e6e8cc8928402961ec09c349c3d53fb7feee57f877527869dd285ec52fb0830723196729408241e5a8900008c72eac67ea67bfb4d0ed8a3fd4372dcf200344c6354525bd045ba801680a0787445fdfbf2e9709e35fb3884477b23ba435c80080741f90a0ed85600620b02908008c4000880ee1461282015841220219608efc4efa0120060caa0759100200010 = true := by decide
theorem chunk_14 : checkChunk [407, 1594, 1748, 2234, 3161, 3863] S_INNER 0 0x4cd8ae23ee80bd0bace579e5848058e3bb8b6001e0861900e66270585665e06066b76bc64d0f347b534fd2a15f0eae35949d84dc5a6cb80dd6a2c0f7627fe8680d17ab57b08a1aaf218fdb15ce403377b38d1051445037600d10b148062c70240be83fc638828bd5bd5786f6c2b951978042f97d04c820202d51286a54a470a00327a3f7d10c0229dcc729adbcf52b996e00bac860a4424c4cd63c728a840ac02d7688a08b8444be8715ab933b1d9505275589107a287a1d4fd019c322fd546857c5ede41c8dd9503585ac3e0cfef2d22d4c0fb2960ad87425a5e7c3921e9c1857d2921ae10c1021c3d7a8c11a4100927f1e041e4186102129553ed50e612014 = true := by
  have hx0 : (0x4cd8ae23ee80bd0bace579e5848058e3bb8b6001e0861900e66270585665e06066b76bc64d0f347b534fd2a15f0eae35949d84dc5a6cb80dd6a2c0f7627fe8680d17ab57b08a1aaf218fdb15ce403377b38d1051445037600d10b148062c70240be83fc638828bd5bd5786f6c2b951978042f97d04c820202d51286a54a470a00327a3f7d10c0229dcc729adbcf52b996e00bac860a4424c4cd63c728a840ac02d7688a08b8444be8715ab933b1d9505275589107a287a1d4fd019c322fd546857c5ede41c8dd9503585ac3e0cfef2d22d4c0fb2960ad87425a5e7c3921e9c1857d2921ae10c1021c3d7a8c11a4100927f1e041e4186102129553ed50e612014 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x6fabb5b2aaef7f8f9cff5b6531d3d30782e83d88cdb69f97de7de7c59f35a20431d823ee2c91b0d4925f7c70fcdc7e33f159fd3412ac3b038211965c359230d803587bef451494ea4f55d108e65d542f11ae9b4ded0da667e33aa3c5892880302811eb3c4802d2203b455f2bdfee4f832a1d8601c93b3df29408368fb15a8a8001a5f5fb2df57d96b6bf6d2f6bffde7b6c60ddb944a02ef4962021bf091102843d747500fff7f391593f067bb2e366c7f71b04f712b5b3c566010858c6027c4447b7c4bfed912a3dc8fa3f3aa9ec33fc201072358f12aa23c40001446cc45ca00577ec7781f60861baafd8f91e01e10c057fa86ea18408008b8d51281e014098 := by decide
  have hx1 : (0x4cd8ae23ee80bd0bace579e5848058e3bb8b6001e0861900e66270585665e06066b76bc64d0f347b534fd2a15f0eae35949d84dc5a6cb80dd6a2c0f7627fe8680d17ab57b08a1aaf218fdb15ce403377b38d1051445037600d10b148062c70240be83fc638828bd5bd5786f6c2b951978042f97d04c820202d51286a54a470a00327a3f7d10c0229dcc729adbcf52b996e00bac860a4424c4cd63c728a840ac02d7688a08b8444be8715ab933b1d9505275589107a287a1d4fd019c322fd546857c5ede41c8dd9503585ac3e0cfef2d22d4c0fb2960ad87425a5e7c3921e9c1857d2921ae10c1021c3d7a8c11a4100927f1e041e4186102129553ed50e612014 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x63385c572841f59fefac7cd1aa8218b2668b5f433e660fd18af7befc72148dc6c2c55a612e316a7250f4befd73b8a6814005920a00dab9465718eb7aaba026861a54492a27920d05768c4a4d7b8348812a1c366883a936a8a873795aa448c047a8fbd84446d376ad2f8a7b61c0b88dbaf9522f2a37fd5403d5b88fb2562cebc3fd1ad73121c00381f5fc21f058f19b0f968570315921e2cd2d203970a9508c862e83bded2084c62d0f20e15ca8c2f30d07ac1843ccf92086c6b918d645f5058558fd2a9186c6d5806471743de317b6d51dc758058e1785939f3e6e5f5d850385a617e65e0140c21515865bc1660c008728e689f4010184168781a6c1040609c := by decide
  have hx2 : (0x6fabb5b2aaef7f8f9cff5b6531d3d30782e83d88cdb69f97de7de7c59f35a20431d823ee2c91b0d4925f7c70fcdc7e33f159fd3412ac3b038211965c359230d803587bef451494ea4f55d108e65d542f11ae9b4ded0da667e33aa3c5892880302811eb3c4802d2203b455f2bdfee4f832a1d8601c93b3df29408368fb15a8a8001a5f5fb2df57d96b6bf6d2f6bffde7b6c60ddb944a02ef4962021bf091102843d747500fff7f391593f067bb2e366c7f71b04f712b5b3c566010858c6027c4447b7c4bfed912a3dc8fa3f3aa9ec33fc201072358f12aa23c40001446cc45ca00577ec7781f60861baafd8f91e01e10c057fa86ea18408008b8d51281e014098 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x25409e5436ebddddcee0e54daffbaa6f1f0be87d1ed6e66a20b0ec720e710ab83b431d8e737d9208e41fe53e74e95a6e71c420c8e8cd289a31c2d81cfd57dad86fea942a57e7ae9539b2ceb9ffa553d0b082487a2167026d64ad251825407c105976697e34ed6e9f54ea7e6b015c96cf05ca5d8e6e8cc8928402961ec09c349c3d53fb7feee57f877527869dd285ec52fb0830723196729408241e5a8900008c72eac67ea67bfb4d0ed8a3fd4372dcf200344c6354525bd045ba801680a0787445fdfbf2e9709e35fb3884477b23ba435c80080741f90a0ed85600620b02908008c4000880ee1461282015841220219608efc4efa0120060caa0759100200010 := by decide
  have h01 : checkChunk [407, 1594, 1748, 2234, 3161, 3863] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x4cd8ae23ee80bd0bace579e5848058e3bb8b6001e0861900e66270585665e06066b76bc64d0f347b534fd2a15f0eae35949d84dc5a6cb80dd6a2c0f7627fe8680d17ab57b08a1aaf218fdb15ce403377b38d1051445037600d10b148062c70240be83fc638828bd5bd5786f6c2b951978042f97d04c820202d51286a54a470a00327a3f7d10c0229dcc729adbcf52b996e00bac860a4424c4cd63c728a840ac02d7688a08b8444be8715ab933b1d9505275589107a287a1d4fd019c322fd546857c5ede41c8dd9503585ac3e0cfef2d22d4c0fb2960ad87425a5e7c3921e9c1857d2921ae10c1021c3d7a8c11a4100927f1e041e4186102129553ed50e612014 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_14_0, by rw [hx1]; exact chunk_14_1⟩
  have h23 : checkChunk [407, 1594, 1748, 2234, 3161, 3863] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x6fabb5b2aaef7f8f9cff5b6531d3d30782e83d88cdb69f97de7de7c59f35a20431d823ee2c91b0d4925f7c70fcdc7e33f159fd3412ac3b038211965c359230d803587bef451494ea4f55d108e65d542f11ae9b4ded0da667e33aa3c5892880302811eb3c4802d2203b455f2bdfee4f832a1d8601c93b3df29408368fb15a8a8001a5f5fb2df57d96b6bf6d2f6bffde7b6c60ddb944a02ef4962021bf091102843d747500fff7f391593f067bb2e366c7f71b04f712b5b3c566010858c6027c4447b7c4bfed912a3dc8fa3f3aa9ec33fc201072358f12aa23c40001446cc45ca00577ec7781f60861baafd8f91e01e10c057fa86ea18408008b8d51281e014098 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_14_2, by rw [hx2]; exact chunk_14_3⟩
  change checkChunk [407, 1594, 1748, 2234, 3161, 3863] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x4cd8ae23ee80bd0bace579e5848058e3bb8b6001e0861900e66270585665e06066b76bc64d0f347b534fd2a15f0eae35949d84dc5a6cb80dd6a2c0f7627fe8680d17ab57b08a1aaf218fdb15ce403377b38d1051445037600d10b148062c70240be83fc638828bd5bd5786f6c2b951978042f97d04c820202d51286a54a470a00327a3f7d10c0229dcc729adbcf52b996e00bac860a4424c4cd63c728a840ac02d7688a08b8444be8715ab933b1d9505275589107a287a1d4fd019c322fd546857c5ede41c8dd9503585ac3e0cfef2d22d4c0fb2960ad87425a5e7c3921e9c1857d2921ae10c1021c3d7a8c11a4100927f1e041e4186102129553ed50e612014 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_14_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (407, 0x35e9daee98, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
  (1594, 0xbb381ee5c6, [0, 2, 4, 62, 5, 42, 12, 21, 68, 80, 54], [0, 2, 4, 62, 5, 42, 40, 68, 54, 8, 12, 11], [0, 2, 4, 62, 5, 42, 40, 12, 80, 54, 68, 21]),
  (1748, 0x844aece2b6, [0, 2, 4, 15, 5, 71, 24, 74, 72, 16, 38, 55], [0, 2, 4, 15, 5, 71, 40, 10, 28, 23, 55, 38, 72], [0, 2, 4, 15, 5, 71, 40, 68, 55, 38, 8, 24]),
  (2234, 0xfb6188e5d1, [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58], [0, 4, 5, 54, 68, 80, 58]),
  (3161, 0x158e2de9a3, [0, 1, 4, 8, 18, 39, 30], [0, 1, 4, 8, 18, 39, 30], [0, 1, 4, 8, 18, 39, 30]),
  (3863, 0x75b04cee8f, [0, 1, 4, 8, 18, 39, 30], [0, 1, 4, 8, 18, 39, 30], [0, 1, 4, 8, 18, 39, 30]),
]
private theorem chunk_14_hits_killed :
    ([407, 1594, 1748, 2234, 3161, 3863]).all (fun idx12 =>
      chunk_14_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0xeb0269e000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((14 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xeb0269e000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 14 = 30 from rfl, baseQ_eq_14]
  have hseq : evalSliceS ((14 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x4cd8ae23ee80bd0bace579e5848058e3bb8b6001e0861900e66270585665e06066b76bc64d0f347b534fd2a15f0eae35949d84dc5a6cb80dd6a2c0f7627fe8680d17ab57b08a1aaf218fdb15ce403377b38d1051445037600d10b148062c70240be83fc638828bd5bd5786f6c2b951978042f97d04c820202d51286a54a470a00327a3f7d10c0229dcc729adbcf52b996e00bac860a4424c4cd63c728a840ac02d7688a08b8444be8715ab933b1d9505275589107a287a1d4fd019c322fd546857c5ede41c8dd9503585ac3e0cfef2d22d4c0fb2960ad87425a5e7c3921e9c1857d2921ae10c1021c3d7a8c11a4100927f1e041e4186102129553ed50e612014 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 14 = 30 from rfl, baseS_eq_14]
  have hcc := checkChunk_spec [407, 1594, 1748, 2234, 3161, 3863] S_INNER 0 0x4cd8ae23ee80bd0bace579e5848058e3bb8b6001e0861900e66270585665e06066b76bc64d0f347b534fd2a15f0eae35949d84dc5a6cb80dd6a2c0f7627fe8680d17ab57b08a1aaf218fdb15ce403377b38d1051445037600d10b148062c70240be83fc638828bd5bd5786f6c2b951978042f97d04c820202d51286a54a470a00327a3f7d10c0229dcc729adbcf52b996e00bac860a4424c4cd63c728a840ac02d7688a08b8444be8715ab933b1d9505275589107a287a1d4fd019c322fd546857c5ede41c8dd9503585ac3e0cfef2d22d4c0fb2960ad87425a5e7c3921e9c1857d2921ae10c1021c3d7a8c11a4100927f1e041e4186102129553ed50e612014 chunk_14 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((14 <<< 12) ||| idx12)) (evalSliceS ((14 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([407, 1594, 1748, 2234, 3161, 3863] : List Nat) := by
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

private theorem baseQ_eq_15 : evalListXor B_OUTER.reverse 31 0 = 0x76781af000 := by decide
private theorem baseS_eq_15 : evalListXor S_OUTER.reverse 31 0 = 0x74ae2f764570b327dd6283953b0a57b7062fdd27cfddcef26565e8a35c5400780fc9a7639c8c23197ac018cea84176d086dc3de830cd3d688ae83bfd059018786f37beecf0142e04ea3d66e1c85d7373b281de52c5418467c8bb83c90c08f0242449fa97d913b2b17bf05105f5a75f8d23873edc79b7473221401372b1722090364a968621f16d8780ba439b532e946a82466a7a05133414c2b03aaf13850ad05b97c2b7307cf3567972a6b73ab77dbb6313830729f5da593ef1a1dba6cb5468273f2b2067026977a747f72e934d227877849eb30f32e975a1e9e3c3b78f94702f26b91901701861950f28a91401e08a076628baa1801c21238d36fd0821e01c := by decide
private theorem chunk_15_0 : checkChunk [650, 1047, 1273, 2511, 2681, 3042] S_INNER_10 0 0x74ae2f764570b327dd6283953b0a57b7062fdd27cfddcef26565e8a35c5400780fc9a7639c8c23197ac018cea84176d086dc3de830cd3d688ae83bfd059018786f37beecf0142e04ea3d66e1c85d7373b281de52c5418467c8bb83c90c08f0242449fa97d913b2b17bf05105f5a75f8d23873edc79b7473221401372b1722090364a968621f16d8780ba439b532e946a82466a7a05133414c2b03aaf13850ad05b97c2b7307cf3567972a6b73ab77dbb6313830729f5da593ef1a1dba6cb5468273f2b2067026977a747f72e934d227877849eb30f32e975a1e9e3c3b78f94702f26b91901701861950f28a91401e08a076628baa1801c21238d36fd0821e01c = true := by decide
private theorem chunk_15_1 : checkChunk [650, 1047, 1273, 2511, 2681, 3042] S_INNER_10 1 0x3e450490d97411758f7d3dbda5222edf9bcc08d21cbdb70f9ba8e314cd10a8c405529903c36001c50c8081802074528d0641e014caac2ef1393b75bdcd55f27803855129e2e7147b9cda7950d1a5748c13ad0d65092b206d4f2c0514a0600c04552e78d5a5fc0e0e145f70452b1586c10c50e553de00b252314ab3e3c0b49e8c0abc9802e2e16f964322a829ea54a643152e87b1702568745cb4054a939408d8140971c969f0fb8a2e950331cb26c78e943ccb936f12324c1d4a2995e06950582575146d63e3dd7f94854c534182abc70b14e481c1d94958bdbfe2e5d049585022955566006804610780e5d4182020100af6443ba016144162a012441600a094 = true := by decide
private theorem chunk_15_2 : checkChunk [650, 1047, 1273, 2511, 2681, 3042] S_INNER_10 2 0x57dd34e7011f71a3ed78a1158e59dc533f4c80aee2ed48655d7a7f3e9504421c58a6ef4bfd12a7b6bbd0b61f0b93a6d6e3184400780dbe66de5b6d56527dc0c861786e54058aa04184e76cfce040142b10a2554e6c1c156026919144830c003007b02e6da993eb44fde288d8e8f0419989d841a0b4445ae098190d97548cdab034c8c08add081238eac207198424618880260d0b211758ac18462762901002944b953f17440f4479a7580b5fb3498e79b35d0ee0416813811720b04042347c44374d027b961e9a1a5a38642a365fe3567ad8e334162a9b22404c0544495554c87d83c774618a0021ec775891104101147d0784ca418204008155590018418090 = true := by decide
private theorem chunk_15_3 : checkChunk [650, 1047, 1273, 2511, 2681, 3042] S_INNER_10 3 0x1d361f019d1bd3f1bf671f3d1071a53ba2af555b318d3198a3b774890440eaa0523dd12ba2fe856acd902f5183a6828b638599fc826cadff6d8823169ab82ac80dca819117799a3ef200734df9b813d4b18e8679a076b16aa10617992f64fc1076d7ac2fd57c57fb924da998364298d5a60f9a2f13f3af808813ad06254a64ac083ece0e1e181029295aecab3d5e53a1174ee0c0542104cc864218871001009c040b8c691d834ca5f0bfaed942d8344c44724674078ffb94349b380e0496787435073d3692ff2e1269fadf57e4906ae906489906d8c13b0f5c1a04622e9398e870302b0b60921c217ef895ec1c60c18e7097e84b40140c60c0787db90660c018 = true := by decide
theorem chunk_15 : checkChunk [650, 1047, 1273, 2511, 2681, 3042] S_INNER 0 0x74ae2f764570b327dd6283953b0a57b7062fdd27cfddcef26565e8a35c5400780fc9a7639c8c23197ac018cea84176d086dc3de830cd3d688ae83bfd059018786f37beecf0142e04ea3d66e1c85d7373b281de52c5418467c8bb83c90c08f0242449fa97d913b2b17bf05105f5a75f8d23873edc79b7473221401372b1722090364a968621f16d8780ba439b532e946a82466a7a05133414c2b03aaf13850ad05b97c2b7307cf3567972a6b73ab77dbb6313830729f5da593ef1a1dba6cb5468273f2b2067026977a747f72e934d227877849eb30f32e975a1e9e3c3b78f94702f26b91901701861950f28a91401e08a076628baa1801c21238d36fd0821e01c = true := by
  have hx0 : (0x74ae2f764570b327dd6283953b0a57b7062fdd27cfddcef26565e8a35c5400780fc9a7639c8c23197ac018cea84176d086dc3de830cd3d688ae83bfd059018786f37beecf0142e04ea3d66e1c85d7373b281de52c5418467c8bb83c90c08f0242449fa97d913b2b17bf05105f5a75f8d23873edc79b7473221401372b1722090364a968621f16d8780ba439b532e946a82466a7a05133414c2b03aaf13850ad05b97c2b7307cf3567972a6b73ab77dbb6313830729f5da593ef1a1dba6cb5468273f2b2067026977a747f72e934d227877849eb30f32e975a1e9e3c3b78f94702f26b91901701861950f28a91401e08a076628baa1801c21238d36fd0821e01c ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x57dd34e7011f71a3ed78a1158e59dc533f4c80aee2ed48655d7a7f3e9504421c58a6ef4bfd12a7b6bbd0b61f0b93a6d6e3184400780dbe66de5b6d56527dc0c861786e54058aa04184e76cfce040142b10a2554e6c1c156026919144830c003007b02e6da993eb44fde288d8e8f0419989d841a0b4445ae098190d97548cdab034c8c08add081238eac207198424618880260d0b211758ac18462762901002944b953f17440f4479a7580b5fb3498e79b35d0ee0416813811720b04042347c44374d027b961e9a1a5a38642a365fe3567ad8e334162a9b22404c0544495554c87d83c774618a0021ec775891104101147d0784ca418204008155590018418090 := by decide
  have hx1 : (0x74ae2f764570b327dd6283953b0a57b7062fdd27cfddcef26565e8a35c5400780fc9a7639c8c23197ac018cea84176d086dc3de830cd3d688ae83bfd059018786f37beecf0142e04ea3d66e1c85d7373b281de52c5418467c8bb83c90c08f0242449fa97d913b2b17bf05105f5a75f8d23873edc79b7473221401372b1722090364a968621f16d8780ba439b532e946a82466a7a05133414c2b03aaf13850ad05b97c2b7307cf3567972a6b73ab77dbb6313830729f5da593ef1a1dba6cb5468273f2b2067026977a747f72e934d227877849eb30f32e975a1e9e3c3b78f94702f26b91901701861950f28a91401e08a076628baa1801c21238d36fd0821e01c ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x3e450490d97411758f7d3dbda5222edf9bcc08d21cbdb70f9ba8e314cd10a8c405529903c36001c50c8081802074528d0641e014caac2ef1393b75bdcd55f27803855129e2e7147b9cda7950d1a5748c13ad0d65092b206d4f2c0514a0600c04552e78d5a5fc0e0e145f70452b1586c10c50e553de00b252314ab3e3c0b49e8c0abc9802e2e16f964322a829ea54a643152e87b1702568745cb4054a939408d8140971c969f0fb8a2e950331cb26c78e943ccb936f12324c1d4a2995e06950582575146d63e3dd7f94854c534182abc70b14e481c1d94958bdbfe2e5d049585022955566006804610780e5d4182020100af6443ba016144162a012441600a094 := by decide
  have hx2 : (0x57dd34e7011f71a3ed78a1158e59dc533f4c80aee2ed48655d7a7f3e9504421c58a6ef4bfd12a7b6bbd0b61f0b93a6d6e3184400780dbe66de5b6d56527dc0c861786e54058aa04184e76cfce040142b10a2554e6c1c156026919144830c003007b02e6da993eb44fde288d8e8f0419989d841a0b4445ae098190d97548cdab034c8c08add081238eac207198424618880260d0b211758ac18462762901002944b953f17440f4479a7580b5fb3498e79b35d0ee0416813811720b04042347c44374d027b961e9a1a5a38642a365fe3567ad8e334162a9b22404c0544495554c87d83c774618a0021ec775891104101147d0784ca418204008155590018418090 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x1d361f019d1bd3f1bf671f3d1071a53ba2af555b318d3198a3b774890440eaa0523dd12ba2fe856acd902f5183a6828b638599fc826cadff6d8823169ab82ac80dca819117799a3ef200734df9b813d4b18e8679a076b16aa10617992f64fc1076d7ac2fd57c57fb924da998364298d5a60f9a2f13f3af808813ad06254a64ac083ece0e1e181029295aecab3d5e53a1174ee0c0542104cc864218871001009c040b8c691d834ca5f0bfaed942d8344c44724674078ffb94349b380e0496787435073d3692ff2e1269fadf57e4906ae906489906d8c13b0f5c1a04622e9398e870302b0b60921c217ef895ec1c60c18e7097e84b40140c60c0787db90660c018 := by decide
  have h01 : checkChunk [650, 1047, 1273, 2511, 2681, 3042] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x74ae2f764570b327dd6283953b0a57b7062fdd27cfddcef26565e8a35c5400780fc9a7639c8c23197ac018cea84176d086dc3de830cd3d688ae83bfd059018786f37beecf0142e04ea3d66e1c85d7373b281de52c5418467c8bb83c90c08f0242449fa97d913b2b17bf05105f5a75f8d23873edc79b7473221401372b1722090364a968621f16d8780ba439b532e946a82466a7a05133414c2b03aaf13850ad05b97c2b7307cf3567972a6b73ab77dbb6313830729f5da593ef1a1dba6cb5468273f2b2067026977a747f72e934d227877849eb30f32e975a1e9e3c3b78f94702f26b91901701861950f28a91401e08a076628baa1801c21238d36fd0821e01c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_15_0, by rw [hx1]; exact chunk_15_1⟩
  have h23 : checkChunk [650, 1047, 1273, 2511, 2681, 3042] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x57dd34e7011f71a3ed78a1158e59dc533f4c80aee2ed48655d7a7f3e9504421c58a6ef4bfd12a7b6bbd0b61f0b93a6d6e3184400780dbe66de5b6d56527dc0c861786e54058aa04184e76cfce040142b10a2554e6c1c156026919144830c003007b02e6da993eb44fde288d8e8f0419989d841a0b4445ae098190d97548cdab034c8c08add081238eac207198424618880260d0b211758ac18462762901002944b953f17440f4479a7580b5fb3498e79b35d0ee0416813811720b04042347c44374d027b961e9a1a5a38642a365fe3567ad8e334162a9b22404c0544495554c87d83c774618a0021ec775891104101147d0784ca418204008155590018418090 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_15_2, by rw [hx2]; exact chunk_15_3⟩
  change checkChunk [650, 1047, 1273, 2511, 2681, 3042] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x74ae2f764570b327dd6283953b0a57b7062fdd27cfddcef26565e8a35c5400780fc9a7639c8c23197ac018cea84176d086dc3de830cd3d688ae83bfd059018786f37beecf0142e04ea3d66e1c85d7373b281de52c5418467c8bb83c90c08f0242449fa97d913b2b17bf05105f5a75f8d23873edc79b7473221401372b1722090364a968621f16d8780ba439b532e946a82466a7a05133414c2b03aaf13850ad05b97c2b7307cf3567972a6b73ab77dbb6313830729f5da593ef1a1dba6cb5468273f2b2067026977a747f72e934d227877849eb30f32e975a1e9e3c3b78f94702f26b91901701861950f28a91401e08a076628baa1801c21238d36fd0821e01c = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
def chunk_15_wits : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (650, 0x3541f8f514, [0, 4, 7, 9, 8, 21, 55, 72, 38], [0, 4, 7, 20, 14, 8, 48, 31, 55, 38, 21, 58], [0, 4, 7, 9, 8, 16, 21, 72, 38, 55]),
  (1047, 0xf095fefe82, [0, 1, 4, 8, 18, 39, 30], [0, 1, 4, 8, 18, 39, 30], [0, 1, 4, 8, 18, 39, 30]),
  (1273, 0xcfe70cf9f2, [0, 3, 4, 8, 18, 30, 39], [0, 3, 4, 8, 18, 30, 39], [0, 3, 4, 8, 18, 30, 39]),
  (2511, 0xc62f8cff39, [0, 1, 4, 8, 30, 5, 20, 79, 58, 7, 44, 70, 16], [0, 1, 4, 8, 30, 5, 20, 79, 58, 7, 44, 70, 16], [0, 1, 4, 8, 30, 5, 20, 79, 58, 7, 78, 70, 43]),
  (2681, 0x8fbe9af9e5, [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62], [0, 2, 4, 9, 15, 62]),
  (3042, 0x10f81ff47d, [0, 1, 4, 61, 41, 5, 42, 7, 75, 24, 58], [0, 1, 4, 61, 41, 5, 42, 7, 75, 24, 58], [0, 1, 4, 61, 41, 5, 42, 7, 75, 24, 58]),
]
private theorem chunk_15_hits_killed :
    ([650, 1047, 1273, 2511, 2681, 3042]).all (fun idx12 =>
      chunk_15_wits.any (fun e =>
        (e.1 == idx12) &&
        (evalListXor B_INNER idx12 0x76781af000 == e.2.1) &&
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
  have hqeq : evalSliceQ ((15 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x76781af000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 15 = 31 from rfl, baseQ_eq_15]
  have hseq : evalSliceS ((15 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x74ae2f764570b327dd6283953b0a57b7062fdd27cfddcef26565e8a35c5400780fc9a7639c8c23197ac018cea84176d086dc3de830cd3d688ae83bfd059018786f37beecf0142e04ea3d66e1c85d7373b281de52c5418467c8bb83c90c08f0242449fa97d913b2b17bf05105f5a75f8d23873edc79b7473221401372b1722090364a968621f16d8780ba439b532e946a82466a7a05133414c2b03aaf13850ad05b97c2b7307cf3567972a6b73ab77dbb6313830729f5da593ef1a1dba6cb5468273f2b2067026977a747f72e934d227877849eb30f32e975a1e9e3c3b78f94702f26b91901701861950f28a91401e08a076628baa1801c21238d36fd0821e01c := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (1 <<< 4) ||| 15 = 31 from rfl, baseS_eq_15]
  have hcc := checkChunk_spec [650, 1047, 1273, 2511, 2681, 3042] S_INNER 0 0x74ae2f764570b327dd6283953b0a57b7062fdd27cfddcef26565e8a35c5400780fc9a7639c8c23197ac018cea84176d086dc3de830cd3d688ae83bfd059018786f37beecf0142e04ea3d66e1c85d7373b281de52c5418467c8bb83c90c08f0242449fa97d913b2b17bf05105f5a75f8d23873edc79b7473221401372b1722090364a968621f16d8780ba439b532e946a82466a7a05133414c2b03aaf13850ad05b97c2b7307cf3567972a6b73ab77dbb6313830729f5da593ef1a1dba6cb5468273f2b2067026977a747f72e934d227877849eb30f32e975a1e9e3c3b78f94702f26b91901701861950f28a91401e08a076628baa1801c21238d36fd0821e01c chunk_15 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_add_pop255S_le_255 (evalSliceQ ((15 <<< 12) ||| idx12)) (evalSliceS ((15 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([650, 1047, 1273, 2511, 2681, 3042] : List Nat) := by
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

/-- UNCONDITIONAL KILL OF ALL `65,536` LEAVES IN `0x100` CANONICAL SLICE #1
    (Triple `(1, 2, 9)`, dim `17`, half `1`):
    For EVERY `idx < 65536`, EVERY `c_sc ∈ {1, 214, 215}`, EVERY `α < 256`,
    if `M0_q40_100 (evalSliceQ idx) ≥ 39`, then `PH60_from_q40_100 (scaleQ40 c_sc (evalSliceQ idx)) α` HAS A ZERO ON `μ_85`! -/
theorem x21_orbit_0x100_slice1_unconditional_kill (idx c_sc α : Nat)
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

end APN8X21Orbit0x100Slice1Kill

#print axioms APN8X21Orbit0x100Slice1Kill.x21_orbit_0x100_slice1_unconditional_kill
