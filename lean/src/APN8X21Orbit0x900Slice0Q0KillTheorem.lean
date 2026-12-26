/-!
# 8-Bit Big APN (Boss #2): Unconditional Kill of `0x900` Canonical Slice #0
Triple `(1, 2, 9)`, dim `17`, half `0` (`4 × 4,096 = 16,384` leaves).

Standalone pure-`Init` Lean 4.15.0:
  ZERO Mathlib, ZERO imports, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
  ZERO `set_option`, ZERO custom axioms.
-/

namespace APN8X21Orbit0x900Slice0Q0Kill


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

def PART_900 : Nat := 0xe53560000
def PART_SYN_900 : Nat := 0x17c9ee1bd06c14e5e34073d3b09283279a89bd2ccd866628155491bbc2202e745e7677d13bf605b3adc02a47cd77c2b736bcc458daad959abaaad2a9cfe9dab8633ac0abf27ce7c0df38be45dfedb4fd19859c642867816f82bbb9952844f4147ffb95d6cefd7f0be2b235be22a4a4db5605bad31768fed01971a56c43eae8343efc980af2f975b6185a0682478fd422132e909261221ed842d406f793940a4056003faebb7ce3d779f80c8fcb790a53a377c1340646b38d1e42298de6df0c1030182c3fe3ec9a79960d4506f702815e35dcaea488b95a7379f7e585dbcbc0980aa1566d20640461fd2242910400e1162a73846280061401e1205b4410006084
def B_INNER : List Nat := [0x5a1ac10001, 0xc90f930002, 0x4ded40004, 0x469bd40008, 0xd792100010, 0x2d69b20020, 0xca9b830040, 0xc705950080, 0xdecac30100, 0x9f67f50200, 0x4ebfe50400, 0x593ff20800]
def B_OUTER : List Nat := [0x9d7a731000, 0xf43f902000, 0xc83c614000, 0x1895508000, 0xcf94c80000]
def S_INNER : List Nat := [0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c, 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088, 0x6e9e9fd54cfbd6959d72334fb661be472fed385abffd0f1f3d6fee8d1713c2b8525a688c8590a07112d08550c2cc245199153c4c28c43b0ce63a5f1cdd603870131023c5e51743aa5f85c201d02df1febafbc74f0b8fb562e0281dc58904f820553abf8a469aa209716a4d6bed12c1924a1dea1abfe684144839ba9f039e62ec50248c82a1729c46d2a048a950a5a448c52095515514641c1ae6058d911100941a980191dff35ac7b218c293466aacb3147e08c50713f8d8610ea816c636dc6c357f14072c0dc8d67eb706877c93ae206248460145e950f01c5204604150146878072f34218e0220c105a7879040011c7815acf90114166141a545939a408098, 0x2f19dce8c1e10025c2480ecca9b156bf9a4fd8853d9c9f6a90c6d2f3fe70e4d067430599d48e8a5cf62a24de74402c0af5f580c800ad2d67fdc3d7af454a40c069baa66ed5133c563eed66700665847b9b20085409419227c4bf14992c0458240525a709ba02b210603a2e2ff18871b897c7b6af0de02e8089721d60013c5cbc37c3afef2568050e65a88e9f41af5c3c020632f014a73eec42f6189d038508d4297c8e268f751e43c36006743bba291a6545851e145381413ae9738924ff704457afea90860d85c058ba4101907ad228254c8d8345e912a329fde685b21b9cb85ad6fa1aa19616007c2dc5069640c01a7a1d2c0d21120600e8ad2a468e40201c, 0x5051235fce65437cf7784ab2aa9e2ae358ac87b0ec47770e7b2bd58a46440080ca81528400e8a4825f0b19a06e5084a0488e9b0b2ecac9b03c89878df2022d870ea8c12f100db500fa89470c795358931dc401eabd5016825ad0e102a2424040526ac46346c067a10d7a8453f009a6165caf01156356ba040020b50460416d06ed2160c66629c467b08af3b795277e507406492042652c484c00252111102884504474f49f26222e3f5869d39bb20e641308d4901c9599524a562166078f0682747031380ec4c5e300a3dfae6c91488474c7c81831a820e54060506784858c022959526201814217aaa2ad00e00c186023880d6008204208288259114008094, 0x2dbbc9bcc89fc6d05f373d7e15a07cc817ebf05da36109954fbd669d8b508e281f597db1971820e967d0858ae094063bd7f5fdec28680b0c0b788f3410a038506ebaefd7b484c9fe77afe6a11c48877eab28c77f684aa422a7972d99ac6cf0207855becbfa17b4977375a164dc8221067f9d6e0fb1afb550d02baadf735226d47ed2128447100a4133baeabbb97af269d64e5de30137565496c43dd5100100941a9282be548f604ef46f27fd49d81cdc700f4dc554f7ea985233885a84867c7c357f3a462e0cccd46ff7ef3ea8b0aaa93cc0ce920e93c0f14c1c04642f93986870f02b0b019a0620978d2ac39c60c10e50a6e87821821261482d45938460c018, 0x98f754d6d699b16182f85313d193f5f15243d968f78967deecfb1bfae0646183da9bbd9947a8a15c26a9d1cf8601432abf93c00b089b3e1ff713a7a472e6840191fbed4f76338c56add2943c82d140312d8c70286e99342c93c238dac2080000d74e189d997a4335e7dbf42641fafeb1f956fc4e92e0c3e6c1a1ddda182eeec5bb7abf7a3fbe4de0e98613f6bf7fe7f4326133b41856c381ee2198f8101009c3ef1c868f67dc746d9b7f42b872cd9df157a0b8f3e07dd55533472028692d44c45dfebb0ed8b6d71ce776ffecc2404e810d846828e83f95cc81c02060f06902005c06808a1ee0c61d385e8e90c01c0882500283321821c204b251ca902210018, 0x32c3e63c7b1f4969e2c08b56828ae013bf86582997ede8071c1fdcffc571eecc102f26772afb358a6d5567670fbfcaf91ba055b4a0c5a7f21a12db8d33787a907be7c92b967eef7eb0b0656deb80352532d84d7b66fda44faa02a99da64c04300ed1177890f01351a98034fab27524e87e1d0a96a10d5fd4354829b757b8a00024eec21ed88ff1b0096fc622178fb1a63e6ecb1951060690dad03be58a840a4c5385bec6a693d1bdc9f00c0db79d8760971842d67af8b30919456bc98413843c0230057cf17f49b1eebd65efa3ef377d6c580a325242cbff65a5e7c7890400b005c0a84060e60660f972bf879621e19a0dcfecfcc0961601a8581a5682012008, 0x8fe514a7118b3f3d7501189176198d0a3201876f5a56187497f9cc58c236e941159ed1f167280f06780009286090c51c8793414108c2f74981833480d904a68747023d5a3e380687827268117cd72768053936167bfa00a82380495a34cdc0470183c04c9e2a2cd6aa8e9494b9223051e15ae1ec182d614c009a28715ce28cc51e531e18593fac160904b899020a1c8d02e0f5951100c141ac03b97811102887a7bf3d73914f96716506357440b9fb1b41bc695072fb088571a8854e67e7478559fd08f6d6f49f7a707c6471a113b25634c06134df141f80850076051d810285a257e65a1600661c107e5879260000c52bd68bf0110124143a501129260409c, 0x7d9d2027508bc602000247009b52610a92acbd86f40ab970c4d28830591662d071edf2427cf02772db581f4da936a6d7e5d1ac14c2c1809d834270cb1b178a20145acfbd9671d4a9e155919d31c877063357d84b27e3272d009791400100ac30569d037a4deebd8bcd28d587a7e4d756c1c20d755040a0609143ae2c42b2bc1c191961e1cf128919b8aa0912178b5062c300a0b830b0184040d018609294084c246bc17996154cd4f8b864e9c85a18d02633065305127a944afab99f40952c2c70a8fe871cfb7c966930a56fdd00581b06580b23d7e3a18979f3e0a5ca4284582807473ce1861a20d055ffaf8620e00600ca4015e1940e6062f567ff9a20a080, 0x135ffbfd1017f2827e37a0738e4b4de2b7e1b5622771f077da6dabbf5704244c4ae91ef8cd6483907f103c9e6a3534c6d33cd948fa41ab9fd4d24fd31a2dcab87c3d563c07e83785e2b7161bed90f772b9f7c94a02a8914fcf9398998d20fc000448c87f6e6fdc8f36c7d8783c75657f1bd5bbdd9df474eaf97812bbc12afa70495971e95f0a8b792ad06790ba506207800015e321353ccc5e761fff12940854676fbf3e5d1d7c1f3cdd1bf7b0dcc60d925e06f6680494440f6df3954687a8247280eac914fabad47f3d9c960748b5973cd05c269c1873f2b1abe0c5c34284d82003c77cc1820a212bf550ea8a20200220f94006e1001e00a15d4a7e9800a080, 0x23492136c867e516130f93ae37fafa640806f074592847171b4c4dc7ce1388f42d7f8bc6108c24dfc59a0741f95b986f6558c8045068a30090b9a3e5565bf0500edd71ebe4946dfe2f8ac9661c5d070ca10a5b2fc91ea6078ba92e99af6c00045fe1e4d8158829f4c3b5238d758b182ece15b6edb1bafc5ab148afe9d7bc889036820204e0f97f975d30a92dfc78cf9d5008b9e330a61e7056d03bf593940acc5893b9402d6193fba6055168c9af4a56b009c3c4787ced9048476bdbe46bd074253d157ff90e10e5edb59ad11b264ff7095415b3596049ddf1e7e5a7d84c18702fd57d6640e2164003d247469821209c0fd56c28e016166028d83fd79401a09c]
def S_INNER_10 : List Nat := [0x6e9e9fd54cfbd6959d72334fb661be472fed385abffd0f1f3d6fee8d1713c2b8525a688c8590a07112d08550c2cc245199153c4c28c43b0ce63a5f1cdd603870131023c5e51743aa5f85c201d02df1febafbc74f0b8fb562e0281dc58904f820553abf8a469aa209716a4d6bed12c1924a1dea1abfe684144839ba9f039e62ec50248c82a1729c46d2a048a950a5a448c52095515514641c1ae6058d911100941a980191dff35ac7b218c293466aacb3147e08c50713f8d8610ea816c636dc6c357f14072c0dc8d67eb706877c93ae206248460145e950f01c5204604150146878072f34218e0220c105a7879040011c7815acf90114166141a545939a408098, 0x2f19dce8c1e10025c2480ecca9b156bf9a4fd8853d9c9f6a90c6d2f3fe70e4d067430599d48e8a5cf62a24de74402c0af5f580c800ad2d67fdc3d7af454a40c069baa66ed5133c563eed66700665847b9b20085409419227c4bf14992c0458240525a709ba02b210603a2e2ff18871b897c7b6af0de02e8089721d60013c5cbc37c3afef2568050e65a88e9f41af5c3c020632f014a73eec42f6189d038508d4297c8e268f751e43c36006743bba291a6545851e145381413ae9738924ff704457afea90860d85c058ba4101907ad228254c8d8345e912a329fde685b21b9cb85ad6fa1aa19616007c2dc5069640c01a7a1d2c0d21120600e8ad2a468e40201c, 0x5051235fce65437cf7784ab2aa9e2ae358ac87b0ec47770e7b2bd58a46440080ca81528400e8a4825f0b19a06e5084a0488e9b0b2ecac9b03c89878df2022d870ea8c12f100db500fa89470c795358931dc401eabd5016825ad0e102a2424040526ac46346c067a10d7a8453f009a6165caf01156356ba040020b50460416d06ed2160c66629c467b08af3b795277e507406492042652c484c00252111102884504474f49f26222e3f5869d39bb20e641308d4901c9599524a562166078f0682747031380ec4c5e300a3dfae6c91488474c7c81831a820e54060506784858c022959526201814217aaa2ad00e00c186023880d6008204208288259114008094, 0x2dbbc9bcc89fc6d05f373d7e15a07cc817ebf05da36109954fbd669d8b508e281f597db1971820e967d0858ae094063bd7f5fdec28680b0c0b788f3410a038506ebaefd7b484c9fe77afe6a11c48877eab28c77f684aa422a7972d99ac6cf0207855becbfa17b4977375a164dc8221067f9d6e0fb1afb550d02baadf735226d47ed2128447100a4133baeabbb97af269d64e5de30137565496c43dd5100100941a9282be548f604ef46f27fd49d81cdc700f4dc554f7ea985233885a84867c7c357f3a462e0cccd46ff7ef3ea8b0aaa93cc0ce920e93c0f14c1c04642f93986870f02b0b019a0620978d2ac39c60c10e50a6e87821821261482d45938460c018, 0x98f754d6d699b16182f85313d193f5f15243d968f78967deecfb1bfae0646183da9bbd9947a8a15c26a9d1cf8601432abf93c00b089b3e1ff713a7a472e6840191fbed4f76338c56add2943c82d140312d8c70286e99342c93c238dac2080000d74e189d997a4335e7dbf42641fafeb1f956fc4e92e0c3e6c1a1ddda182eeec5bb7abf7a3fbe4de0e98613f6bf7fe7f4326133b41856c381ee2198f8101009c3ef1c868f67dc746d9b7f42b872cd9df157a0b8f3e07dd55533472028692d44c45dfebb0ed8b6d71ce776ffecc2404e810d846828e83f95cc81c02060f06902005c06808a1ee0c61d385e8e90c01c0882500283321821c204b251ca902210018, 0x32c3e63c7b1f4969e2c08b56828ae013bf86582997ede8071c1fdcffc571eecc102f26772afb358a6d5567670fbfcaf91ba055b4a0c5a7f21a12db8d33787a907be7c92b967eef7eb0b0656deb80352532d84d7b66fda44faa02a99da64c04300ed1177890f01351a98034fab27524e87e1d0a96a10d5fd4354829b757b8a00024eec21ed88ff1b0096fc622178fb1a63e6ecb1951060690dad03be58a840a4c5385bec6a693d1bdc9f00c0db79d8760971842d67af8b30919456bc98413843c0230057cf17f49b1eebd65efa3ef377d6c580a325242cbff65a5e7c7890400b005c0a84060e60660f972bf879621e19a0dcfecfcc0961601a8581a5682012008, 0x8fe514a7118b3f3d7501189176198d0a3201876f5a56187497f9cc58c236e941159ed1f167280f06780009286090c51c8793414108c2f74981833480d904a68747023d5a3e380687827268117cd72768053936167bfa00a82380495a34cdc0470183c04c9e2a2cd6aa8e9494b9223051e15ae1ec182d614c009a28715ce28cc51e531e18593fac160904b899020a1c8d02e0f5951100c141ac03b97811102887a7bf3d73914f96716506357440b9fb1b41bc695072fb088571a8854e67e7478559fd08f6d6f49f7a707c6471a113b25634c06134df141f80850076051d810285a257e65a1600661c107e5879260000c52bd68bf0110124143a501129260409c, 0x7d9d2027508bc602000247009b52610a92acbd86f40ab970c4d28830591662d071edf2427cf02772db581f4da936a6d7e5d1ac14c2c1809d834270cb1b178a20145acfbd9671d4a9e155919d31c877063357d84b27e3272d009791400100ac30569d037a4deebd8bcd28d587a7e4d756c1c20d755040a0609143ae2c42b2bc1c191961e1cf128919b8aa0912178b5062c300a0b830b0184040d018609294084c246bc17996154cd4f8b864e9c85a18d02633065305127a944afab99f40952c2c70a8fe871cfb7c966930a56fdd00581b06580b23d7e3a18979f3e0a5ca4284582807473ce1861a20d055ffaf8620e00600ca4015e1940e6062f567ff9a20a080, 0x135ffbfd1017f2827e37a0738e4b4de2b7e1b5622771f077da6dabbf5704244c4ae91ef8cd6483907f103c9e6a3534c6d33cd948fa41ab9fd4d24fd31a2dcab87c3d563c07e83785e2b7161bed90f772b9f7c94a02a8914fcf9398998d20fc000448c87f6e6fdc8f36c7d8783c75657f1bd5bbdd9df474eaf97812bbc12afa70495971e95f0a8b792ad06790ba506207800015e321353ccc5e761fff12940854676fbf3e5d1d7c1f3cdd1bf7b0dcc60d925e06f6680494440f6df3954687a8247280eac914fabad47f3d9c960748b5973cd05c269c1873f2b1abe0c5c34284d82003c77cc1820a212bf550ea8a20200220f94006e1001e00a15d4a7e9800a080, 0x23492136c867e516130f93ae37fafa640806f074592847171b4c4dc7ce1388f42d7f8bc6108c24dfc59a0741f95b986f6558c8045068a30090b9a3e5565bf0500edd71ebe4946dfe2f8ac9661c5d070ca10a5b2fc91ea6078ba92e99af6c00045fe1e4d8158829f4c3b5238d758b182ece15b6edb1bafc5ab148afe9d7bc889036820204e0f97f975d30a92dfc78cf9d5008b9e330a61e7056d03bf593940acc5893b9402d6193fba6055168c9af4a56b009c3c4787ced9048476bdbe46bd074253d157ff90e10e5edb59ad11b264ff7095415b3596049ddf1e7e5a7d84c18702fd57d6640e2164003d247469821209c0fd56c28e016166028d83fd79401a09c]
def S_OUTER : List Nat := [0x38768155abf00e2c7187fa70bf8a0f54bda4bd262f5bd7f2830798fb0a31e018697ecca5d1831762298fca6ff74fd8e51241b9346aa185655c4afb0a67eff010622015bb409e34abcbb2bdf4061d4004010cce038111b307c5ab32810a2480002fa1c551e1913964c6a7d7f3371e0e1aa3c5c7a17d7f67120c113b18e5d65030356d3571f0fd6fae5c7d6a36efdbbff3ec46d0b265b776588e6606dd9901001076e14a17bbf8b7e8fe670d2401aae8be44460a1753dda0447121b8188436000070fac6c47b8fb02792c25b109fb3d0aa5ac8910199383101844c04002591086878f42b03e07c084056d880680e40e01878782ca4e0060c000ad808280640c008, 0x4fd83910389e6a9071051d3a9e2128e89fad0870a779e06f5f9e8c95b424620c52f33f4a647c8a0072f2b19a9cb5267682156448e0c8ab9e77da5a081bd9f2d07a784ebc03ed8d4436b707700ff8315aa0580b4caea9902fe1163fc9ac247c102854a5021866fc3e4aadbf5a108e4f500fdfd21ed9fe4cf01c1a1b97214854ac19f73bfd179beba0acda26bfabd3fa73c00083596014649c16261bbd10110088756dff5fab16b9d9ecf70f9431900fb4b45d0eff5707db5442a98016c412744867dfc7f9ede7d7a7804a3b788a7ba1ff4e081a268e939b8e0814064244d01ca050f3ac77a16c0640faa5a8438c60c09a78b36cb101860220ca2d1c839e404098, 0x205c5a08961f457a4cbd7ba61b8114808d8108ba3363706dae3c7da51d312e8c3716d41eeb9bb626305de6ffa50ff26041fce068b8a12f1f6651bb7cbdd60ae87872b4c215919b0509eac535d3fdf0a189d10728a3db964a813aab8da66024147a9a690e1b74757ff7fd6dcb59a26a403fd5cf59e39fef9288398ad7a55870a81a760a0c06168a00303f271bbdf3b3e9be68c7f151b446fc964207a50900009c5a90767f8f8500f5c5ff87f641ca4f95f359cdf5039cdb9106278016a6daf87c057d2f1aa068430e6a781bd5a282359d234c30a54940122e84040242378ad4c022a61159209e04007aa825540e20c1942a9bc47520160020838845910800c014, 0x42f86d6c801f6ac23927af2400ca44a93fa75045b349889853d475bb82460e8c12eea3d0fb96049b009036c56ba682300dbc4cd8b8299986b1a8aa5696e440e8115280021419a0411880485c202550808053407a63c08002a72ca1c5216808302e9e23fd25884100964d64d7b760a2c9964d93ea738c1cb40402091671c09e8800a4c81ad80280388a5a250b2dd7b2211328186051050e94064424e791000294178c7421cf034c18e0bf6e31becb162cc634406653249384041d30408486dc543715287aa0998e1a4a780d93c16bf5dc4a506335c9400a02100a01402782d8c82074c34b00960421baaad5d50e00e014085a04a7a01004008a8851000620c010, 0x61a4a057c01ef823a87ab05d01ea20229600308ec7d5019a4414f4d37d36a26c11bc2342397e0cc61170b3010d12f8135ac84c24ba2ca50a76818bd5529450b81e4fd12bb2efacaf0652510c3260a20c1a575c4f2ae2b107ca1084c92d00201077b8d0371e184394964a30b03cf5d64e260577d04d259ff6bd70b03ca174ca2c00025a1c1883e3b1ca780d028702d0220340e60000016eb8caf6048d02950840150775a16014b18a4ea24dc0f58cc308a6650a7c7d97e95c0f432983c4b3040802722d7df19bc3e395cf8100e56c936c0a58460498995bd6b9bfe283c6c68cb005f3ec7f60681640f970f0039601e188256ca87dc0061621ea7836c79e016088]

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

private theorem baseQ_eq_0 : evalListXor B_OUTER.reverse 0 PART_900 = 0xe53560000 := by decide
private theorem baseS_eq_0 : evalListXor S_OUTER.reverse 0 PART_SYN_900 = 0x17c9ee1bd06c14e5e34073d3b09283279a89bd2ccd866628155491bbc2202e745e7677d13bf605b3adc02a47cd77c2b736bcc458daad959abaaad2a9cfe9dab8633ac0abf27ce7c0df38be45dfedb4fd19859c642867816f82bbb9952844f4147ffb95d6cefd7f0be2b235be22a4a4db5605bad31768fed01971a56c43eae8343efc980af2f975b6185a0682478fd422132e909261221ed842d406f793940a4056003faebb7ce3d779f80c8fcb790a53a377c1340646b38d1e42298de6df0c1030182c3fe3ec9a79960d4506f702815e35dcaea488b95a7379f7e585dbcbc0980aa1566d20640461fd2242910400e1162a73846280061401e1205b4410006084 := by decide
private theorem chunk_0_0 : checkChunk [] S_INNER_10 0 0x17c9ee1bd06c14e5e34073d3b09283279a89bd2ccd866628155491bbc2202e745e7677d13bf605b3adc02a47cd77c2b736bcc458daad959abaaad2a9cfe9dab8633ac0abf27ce7c0df38be45dfedb4fd19859c642867816f82bbb9952844f4147ffb95d6cefd7f0be2b235be22a4a4db5605bad31768fed01971a56c43eae8343efc980af2f975b6185a0682478fd422132e909261221ed842d406f793940a4056003faebb7ce3d779f80c8fcb790a53a377c1340646b38d1e42298de6df0c1030182c3fe3ec9a79960d4506f702815e35dcaea488b95a7379f7e585dbcbc0980aa1566d20640461fd2242910400e1162a73846280061401e1205b4410006084 = true := by decide
private theorem chunk_0_1 : checkChunk [] S_INNER_10 1 0x5d22c5fd4c68b6b7b15fcdfb2ebafa4f076a68d91ee61fd5eb999a0c536486c854ed49b1641a276fdb80b3094542e6eab62119a420cc860309799ce9072c30b80f882f6ee08fddbfa9dfa1f4c615b302b8a94f53e40d2565052c3f48842c08340e9c1794b212c3b48d1d14fefc167d9779d2615cb0df0bb0097b05fd322c5628020a968e31e977a7dbc2ed30fef5e60b84467d59141442b8dcd0391213850848199e8cd0e2f0eb0b2e1fa9093ae8b066545889a040a15b983df9a1c3a07d082032521372e70d2e71a5cffe7b25cd08e1494cd4964652fa5e65a1e4a3bc0d0cb80712ba12217c18616fad8fec0821218c27e3e8e381901c61a00d7ffd0e21200c = true := by decide
private theorem chunk_0_2 : checkChunk [] S_INNER_10 2 0x34baf58a9403d661d35a515305c108c3a3eae0a5e0b6e0bf2d4b06260b706c1009193ff95a68811c6cd084966ea512b15378bdb0926d1694ee198402980402086d75101307e26985b1e2b458f7f0d3a5bba61778813a10686c91ab18a74004005c02412cbe7d26fe64a0ec633ff3bacffc5ac5afda9be302a028bb89a61412143c7ece060e000a0972224200908521c0114ef7e34526726098221b3a100102044602c20ecf0f54f8a7d2a1674287f99173394cd36edb7a55379338160220243c206a056412f069146b72d602521040703880d32391a12824985203022511002058042800409e1c21845a32a9004000885012281260040c2043f834b900600008 = true := by decide
private theorem chunk_0_3 : checkChunk [] S_INNER_10 3 0x7e51de6c080774338145ef7b9be971ab3e09355033d69942d3860d919a34c4ac038201990584a3c01a901dd8e69036ecd3e5604c680c050d5dcaca4250c1e80801c7ffd6151153fac705abe9ee08d45a1a8ac44f4d50b462eb062dc50b28f8202d65c36ec2929a410b0fcd23e1416383d38d1e207d2c1662b0221b18d7d2ac080088c082cd100818b1baa9b229ff13e986261a2830102e00062624df9010000c099c717096835c24f03504e1b31643a484160447283c92401428b0584482200c22203a291611dd1c58b06d7f80dfc9cf4410a9115f4a88098404022442d7cc0055b7c47f4186002116d5ffd40c61c0125d8244936192044002d510001e414080 = true := by decide
theorem chunk_0 : checkChunk [] S_INNER 0 0x17c9ee1bd06c14e5e34073d3b09283279a89bd2ccd866628155491bbc2202e745e7677d13bf605b3adc02a47cd77c2b736bcc458daad959abaaad2a9cfe9dab8633ac0abf27ce7c0df38be45dfedb4fd19859c642867816f82bbb9952844f4147ffb95d6cefd7f0be2b235be22a4a4db5605bad31768fed01971a56c43eae8343efc980af2f975b6185a0682478fd422132e909261221ed842d406f793940a4056003faebb7ce3d779f80c8fcb790a53a377c1340646b38d1e42298de6df0c1030182c3fe3ec9a79960d4506f702815e35dcaea488b95a7379f7e585dbcbc0980aa1566d20640461fd2242910400e1162a73846280061401e1205b4410006084 = true := by
  have hx0 : (0x17c9ee1bd06c14e5e34073d3b09283279a89bd2ccd866628155491bbc2202e745e7677d13bf605b3adc02a47cd77c2b736bcc458daad959abaaad2a9cfe9dab8633ac0abf27ce7c0df38be45dfedb4fd19859c642867816f82bbb9952844f4147ffb95d6cefd7f0be2b235be22a4a4db5605bad31768fed01971a56c43eae8343efc980af2f975b6185a0682478fd422132e909261221ed842d406f793940a4056003faebb7ce3d779f80c8fcb790a53a377c1340646b38d1e42298de6df0c1030182c3fe3ec9a79960d4506f702815e35dcaea488b95a7379f7e585dbcbc0980aa1566d20640461fd2242910400e1162a73846280061401e1205b4410006084 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x34baf58a9403d661d35a515305c108c3a3eae0a5e0b6e0bf2d4b06260b706c1009193ff95a68811c6cd084966ea512b15378bdb0926d1694ee198402980402086d75101307e26985b1e2b458f7f0d3a5bba61778813a10686c91ab18a74004005c02412cbe7d26fe64a0ec633ff3bacffc5ac5afda9be302a028bb89a61412143c7ece060e000a0972224200908521c0114ef7e34526726098221b3a100102044602c20ecf0f54f8a7d2a1674287f99173394cd36edb7a55379338160220243c206a056412f069146b72d602521040703880d32391a12824985203022511002058042800409e1c21845a32a9004000885012281260040c2043f834b900600008 := by decide
  have hx1 : (0x17c9ee1bd06c14e5e34073d3b09283279a89bd2ccd866628155491bbc2202e745e7677d13bf605b3adc02a47cd77c2b736bcc458daad959abaaad2a9cfe9dab8633ac0abf27ce7c0df38be45dfedb4fd19859c642867816f82bbb9952844f4147ffb95d6cefd7f0be2b235be22a4a4db5605bad31768fed01971a56c43eae8343efc980af2f975b6185a0682478fd422132e909261221ed842d406f793940a4056003faebb7ce3d779f80c8fcb790a53a377c1340646b38d1e42298de6df0c1030182c3fe3ec9a79960d4506f702815e35dcaea488b95a7379f7e585dbcbc0980aa1566d20640461fd2242910400e1162a73846280061401e1205b4410006084 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x5d22c5fd4c68b6b7b15fcdfb2ebafa4f076a68d91ee61fd5eb999a0c536486c854ed49b1641a276fdb80b3094542e6eab62119a420cc860309799ce9072c30b80f882f6ee08fddbfa9dfa1f4c615b302b8a94f53e40d2565052c3f48842c08340e9c1794b212c3b48d1d14fefc167d9779d2615cb0df0bb0097b05fd322c5628020a968e31e977a7dbc2ed30fef5e60b84467d59141442b8dcd0391213850848199e8cd0e2f0eb0b2e1fa9093ae8b066545889a040a15b983df9a1c3a07d082032521372e70d2e71a5cffe7b25cd08e1494cd4964652fa5e65a1e4a3bc0d0cb80712ba12217c18616fad8fec0821218c27e3e8e381901c61a00d7ffd0e21200c := by decide
  have hx2 : (0x34baf58a9403d661d35a515305c108c3a3eae0a5e0b6e0bf2d4b06260b706c1009193ff95a68811c6cd084966ea512b15378bdb0926d1694ee198402980402086d75101307e26985b1e2b458f7f0d3a5bba61778813a10686c91ab18a74004005c02412cbe7d26fe64a0ec633ff3bacffc5ac5afda9be302a028bb89a61412143c7ece060e000a0972224200908521c0114ef7e34526726098221b3a100102044602c20ecf0f54f8a7d2a1674287f99173394cd36edb7a55379338160220243c206a056412f069146b72d602521040703880d32391a12824985203022511002058042800409e1c21845a32a9004000885012281260040c2043f834b900600008 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x7e51de6c080774338145ef7b9be971ab3e09355033d69942d3860d919a34c4ac038201990584a3c01a901dd8e69036ecd3e5604c680c050d5dcaca4250c1e80801c7ffd6151153fac705abe9ee08d45a1a8ac44f4d50b462eb062dc50b28f8202d65c36ec2929a410b0fcd23e1416383d38d1e207d2c1662b0221b18d7d2ac080088c082cd100818b1baa9b229ff13e986261a2830102e00062624df9010000c099c717096835c24f03504e1b31643a484160447283c92401428b0584482200c22203a291611dd1c58b06d7f80dfc9cf4410a9115f4a88098404022442d7cc0055b7c47f4186002116d5ffd40c61c0125d8244936192044002d510001e414080 := by decide
  have h01 : checkChunk [] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x17c9ee1bd06c14e5e34073d3b09283279a89bd2ccd866628155491bbc2202e745e7677d13bf605b3adc02a47cd77c2b736bcc458daad959abaaad2a9cfe9dab8633ac0abf27ce7c0df38be45dfedb4fd19859c642867816f82bbb9952844f4147ffb95d6cefd7f0be2b235be22a4a4db5605bad31768fed01971a56c43eae8343efc980af2f975b6185a0682478fd422132e909261221ed842d406f793940a4056003faebb7ce3d779f80c8fcb790a53a377c1340646b38d1e42298de6df0c1030182c3fe3ec9a79960d4506f702815e35dcaea488b95a7379f7e585dbcbc0980aa1566d20640461fd2242910400e1162a73846280061401e1205b4410006084 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_0_0, by rw [hx1]; exact chunk_0_1⟩
  have h23 : checkChunk [] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x34baf58a9403d661d35a515305c108c3a3eae0a5e0b6e0bf2d4b06260b706c1009193ff95a68811c6cd084966ea512b15378bdb0926d1694ee198402980402086d75101307e26985b1e2b458f7f0d3a5bba61778813a10686c91ab18a74004005c02412cbe7d26fe64a0ec633ff3bacffc5ac5afda9be302a028bb89a61412143c7ece060e000a0972224200908521c0114ef7e34526726098221b3a100102044602c20ecf0f54f8a7d2a1674287f99173394cd36edb7a55379338160220243c206a056412f069146b72d602521040703880d32391a12824985203022511002058042800409e1c21845a32a9004000885012281260040c2043f834b900600008 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_0_2, by rw [hx2]; exact chunk_0_3⟩
  change checkChunk [] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x17c9ee1bd06c14e5e34073d3b09283279a89bd2ccd866628155491bbc2202e745e7677d13bf605b3adc02a47cd77c2b736bcc458daad959abaaad2a9cfe9dab8633ac0abf27ce7c0df38be45dfedb4fd19859c642867816f82bbb9952844f4147ffb95d6cefd7f0be2b235be22a4a4db5605bad31768fed01971a56c43eae8343efc980af2f975b6185a0682478fd422132e909261221ed842d406f793940a4056003faebb7ce3d779f80c8fcb790a53a377c1340646b38d1e42298de6df0c1030182c3fe3ec9a79960d4506f702815e35dcaea488b95a7379f7e585dbcbc0980aa1566d20640461fd2242910400e1162a73846280061401e1205b4410006084 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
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
  have hqeq : evalSliceQ ((0 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xe53560000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 0 = 0 from rfl, baseQ_eq_0]
  have hseq : evalSliceS ((0 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x17c9ee1bd06c14e5e34073d3b09283279a89bd2ccd866628155491bbc2202e745e7677d13bf605b3adc02a47cd77c2b736bcc458daad959abaaad2a9cfe9dab8633ac0abf27ce7c0df38be45dfedb4fd19859c642867816f82bbb9952844f4147ffb95d6cefd7f0be2b235be22a4a4db5605bad31768fed01971a56c43eae8343efc980af2f975b6185a0682478fd422132e909261221ed842d406f793940a4056003faebb7ce3d779f80c8fcb790a53a377c1340646b38d1e42298de6df0c1030182c3fe3ec9a79960d4506f702815e35dcaea488b95a7379f7e585dbcbc0980aa1566d20640461fd2242910400e1162a73846280061401e1205b4410006084 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 0 = 0 from rfl, baseS_eq_0]
  have hcc := checkChunk_spec [] S_INNER 0 0x17c9ee1bd06c14e5e34073d3b09283279a89bd2ccd866628155491bbc2202e745e7677d13bf605b3adc02a47cd77c2b736bcc458daad959abaaad2a9cfe9dab8633ac0abf27ce7c0df38be45dfedb4fd19859c642867816f82bbb9952844f4147ffb95d6cefd7f0be2b235be22a4a4db5605bad31768fed01971a56c43eae8343efc980af2f975b6185a0682478fd422132e909261221ed842d406f793940a4056003faebb7ce3d779f80c8fcb790a53a377c1340646b38d1e42298de6df0c1030182c3fe3ec9a79960d4506f702815e35dcaea488b95a7379f7e585dbcbc0980aa1566d20640461fd2242910400e1162a73846280061401e1205b4410006084 chunk_0 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((0 <<< 12) ||| idx12)) (evalSliceS ((0 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([] : List Nat) := by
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

private theorem baseQ_eq_1 : evalListXor B_OUTER.reverse 1 PART_900 = 0x9329251000 := by decide
private theorem baseS_eq_1 : evalListXor S_OUTER.reverse 1 PART_SYN_900 = 0x2fbf6f4e7b9c1ac992c789a30f188c73272d000ae2ddb1da96530940c811ce6c3708bb74ea7512d1844fe0283a381a5224fd7d6cb00c10ffe6e029a3a8062aa8011ad510b2e2d36b148a03b1d9f0f4f918895267a976326847108b1422607414505a50872f6c466f2415e24d15baaac1f5c07d726a1799c215609e74a63cb8040b91ad7b02041a1844276cb4a8546bd1ff68402004956880ccb2002a0a950a5020e175b90084543f879f01abcad3e2ede731cb23559b13c96f63919562e90c1040e2eafb98632a5e04cf1e1668b151f46f143fa511816b72fdbbe185fe5ac8f072557d6ec0180c21abfac2f90a40010e520ba8c660001801ebf8536c1640a08c := by decide
private theorem chunk_1_0 : checkChunk [1543, 1787, 2225] S_INNER_10 0 0x2fbf6f4e7b9c1ac992c789a30f188c73272d000ae2ddb1da96530940c811ce6c3708bb74ea7512d1844fe0283a381a5224fd7d6cb00c10ffe6e029a3a8062aa8011ad510b2e2d36b148a03b1d9f0f4f918895267a976326847108b1422607414505a50872f6c466f2415e24d15baaac1f5c07d726a1799c215609e74a63cb8040b91ad7b02041a1844276cb4a8546bd1ff68402004956880ccb2002a0a950a5020e175b90084543f879f01abcad3e2ede731cb23559b13c96f63919562e90c1040e2eafb98632a5e04cf1e1668b151f46f143fa511816b72fdbbe185fe5ac8f072557d6ec0180c21abfac2f90a40010e520ba8c660001801ebf8536c1640a08c = true := by decide
private theorem chunk_1_1 : checkChunk [1543, 1787, 2225] S_INNER_10 1 0x655444a8e798b89bc0d8378b9130f51bbaced5ff31bdc827689e02f7595566d03d938514b599300df20f7966b20d3e0fa460a0904a6d0366553367e360c3c0a86da83ad5a011e914626d1c00c008f306b9a58150651c9662c0870dc98e088834213dd2c55383fad04bbac30dcb08738dda17a6fdcda06ca2056a3ee5d7fa06183767a3ffc114180987bf8706112e59f86800adeb71a334e052b63fcf8a8408586f7fc6c759085ce3d078a42d3b4258d8101e83b7137cfbdc4cd819db244b082042a8d5b69c829e56370da56bba7ed84b13844597df6acb5fe1ede0a3999c04d07fe69111c100102139750f840661c1945f9bc44761961061aad577d50861e004 = true := by decide
private theorem chunk_1_2 : checkChunk [1543, 1787, 2225] S_INNER_10 2 0xccc74df3ff3d84da2ddab23ba4b07971e4e5d83cfed374dae4c9edd01418c086067f35c8beb967e455f4ef999eaca5441390484f8cc93f1b2537f08ffebf2180f5505a8477c5d2e7a5009acf1ed93a1baaad97b002ba36fa93a9999ad64840073a3847d5fec1f9aa2073b9008edb4d55f9f020ea7e48410ac39809143c242240913fb77fefd65a72e5f28367f5e9e33fd0827512091043816441de78900021430e3881974f7e31059b5ac43432d112f377f46c43d06da1146b2800e8616243c5090c3a0697fd933f9b08d12cda390da62484222089919251c1e07020080084820f00303a0e21461d282b2c10e00e090286a04b68002002049203c910620c000 = true := by decide
private theorem chunk_1_3 : checkChunk [1543, 1787, 2225] S_INNER_10 3 0x46275f39a3f77a1ff0c2150b24637eff83ad88761c8d4eb05081956a900524b46afccd3cd407b4a2331fd7b711dfee09c1a4d97802ad806801803148372e181863e7ea6d558f67510cb7161de815945e1b860a4ccc4107652ead1f44010c782002c4063f2303a325cda81ad0d65f6d997048d98100537170bc3320003204fc3835e5f5f33ded67b6edc7c384c624ac1a6a60ca9a55a75858884022020911001c7f7d3b672d7bebcc0e5209c5b2bcab1ac0500e507be1320465090840c0b4200c52dafced6d9e6d3bca72366f1f6c19651ed83810c672b908004806246746c4682d43ef7ca1fa0861400d7fbc0221200a25fa683781940840080d182818018088 = true := by decide
theorem chunk_1 : checkChunk [1543, 1787, 2225] S_INNER 0 0x2fbf6f4e7b9c1ac992c789a30f188c73272d000ae2ddb1da96530940c811ce6c3708bb74ea7512d1844fe0283a381a5224fd7d6cb00c10ffe6e029a3a8062aa8011ad510b2e2d36b148a03b1d9f0f4f918895267a976326847108b1422607414505a50872f6c466f2415e24d15baaac1f5c07d726a1799c215609e74a63cb8040b91ad7b02041a1844276cb4a8546bd1ff68402004956880ccb2002a0a950a5020e175b90084543f879f01abcad3e2ede731cb23559b13c96f63919562e90c1040e2eafb98632a5e04cf1e1668b151f46f143fa511816b72fdbbe185fe5ac8f072557d6ec0180c21abfac2f90a40010e520ba8c660001801ebf8536c1640a08c = true := by
  have hx0 : (0x2fbf6f4e7b9c1ac992c789a30f188c73272d000ae2ddb1da96530940c811ce6c3708bb74ea7512d1844fe0283a381a5224fd7d6cb00c10ffe6e029a3a8062aa8011ad510b2e2d36b148a03b1d9f0f4f918895267a976326847108b1422607414505a50872f6c466f2415e24d15baaac1f5c07d726a1799c215609e74a63cb8040b91ad7b02041a1844276cb4a8546bd1ff68402004956880ccb2002a0a950a5020e175b90084543f879f01abcad3e2ede731cb23559b13c96f63919562e90c1040e2eafb98632a5e04cf1e1668b151f46f143fa511816b72fdbbe185fe5ac8f072557d6ec0180c21abfac2f90a40010e520ba8c660001801ebf8536c1640a08c ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0xccc74df3ff3d84da2ddab23ba4b07971e4e5d83cfed374dae4c9edd01418c086067f35c8beb967e455f4ef999eaca5441390484f8cc93f1b2537f08ffebf2180f5505a8477c5d2e7a5009acf1ed93a1baaad97b002ba36fa93a9999ad64840073a3847d5fec1f9aa2073b9008edb4d55f9f020ea7e48410ac39809143c242240913fb77fefd65a72e5f28367f5e9e33fd0827512091043816441de78900021430e3881974f7e31059b5ac43432d112f377f46c43d06da1146b2800e8616243c5090c3a0697fd933f9b08d12cda390da62484222089919251c1e07020080084820f00303a0e21461d282b2c10e00e090286a04b68002002049203c910620c000 := by decide
  have hx1 : (0x2fbf6f4e7b9c1ac992c789a30f188c73272d000ae2ddb1da96530940c811ce6c3708bb74ea7512d1844fe0283a381a5224fd7d6cb00c10ffe6e029a3a8062aa8011ad510b2e2d36b148a03b1d9f0f4f918895267a976326847108b1422607414505a50872f6c466f2415e24d15baaac1f5c07d726a1799c215609e74a63cb8040b91ad7b02041a1844276cb4a8546bd1ff68402004956880ccb2002a0a950a5020e175b90084543f879f01abcad3e2ede731cb23559b13c96f63919562e90c1040e2eafb98632a5e04cf1e1668b151f46f143fa511816b72fdbbe185fe5ac8f072557d6ec0180c21abfac2f90a40010e520ba8c660001801ebf8536c1640a08c ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x655444a8e798b89bc0d8378b9130f51bbaced5ff31bdc827689e02f7595566d03d938514b599300df20f7966b20d3e0fa460a0904a6d0366553367e360c3c0a86da83ad5a011e914626d1c00c008f306b9a58150651c9662c0870dc98e088834213dd2c55383fad04bbac30dcb08738dda17a6fdcda06ca2056a3ee5d7fa06183767a3ffc114180987bf8706112e59f86800adeb71a334e052b63fcf8a8408586f7fc6c759085ce3d078a42d3b4258d8101e83b7137cfbdc4cd819db244b082042a8d5b69c829e56370da56bba7ed84b13844597df6acb5fe1ede0a3999c04d07fe69111c100102139750f840661c1945f9bc44761961061aad577d50861e004 := by decide
  have hx2 : (0xccc74df3ff3d84da2ddab23ba4b07971e4e5d83cfed374dae4c9edd01418c086067f35c8beb967e455f4ef999eaca5441390484f8cc93f1b2537f08ffebf2180f5505a8477c5d2e7a5009acf1ed93a1baaad97b002ba36fa93a9999ad64840073a3847d5fec1f9aa2073b9008edb4d55f9f020ea7e48410ac39809143c242240913fb77fefd65a72e5f28367f5e9e33fd0827512091043816441de78900021430e3881974f7e31059b5ac43432d112f377f46c43d06da1146b2800e8616243c5090c3a0697fd933f9b08d12cda390da62484222089919251c1e07020080084820f00303a0e21461d282b2c10e00e090286a04b68002002049203c910620c000 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x46275f39a3f77a1ff0c2150b24637eff83ad88761c8d4eb05081956a900524b46afccd3cd407b4a2331fd7b711dfee09c1a4d97802ad806801803148372e181863e7ea6d558f67510cb7161de815945e1b860a4ccc4107652ead1f44010c782002c4063f2303a325cda81ad0d65f6d997048d98100537170bc3320003204fc3835e5f5f33ded67b6edc7c384c624ac1a6a60ca9a55a75858884022020911001c7f7d3b672d7bebcc0e5209c5b2bcab1ac0500e507be1320465090840c0b4200c52dafced6d9e6d3bca72366f1f6c19651ed83810c672b908004806246746c4682d43ef7ca1fa0861400d7fbc0221200a25fa683781940840080d182818018088 := by decide
  have h01 : checkChunk [1543, 1787, 2225] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x2fbf6f4e7b9c1ac992c789a30f188c73272d000ae2ddb1da96530940c811ce6c3708bb74ea7512d1844fe0283a381a5224fd7d6cb00c10ffe6e029a3a8062aa8011ad510b2e2d36b148a03b1d9f0f4f918895267a976326847108b1422607414505a50872f6c466f2415e24d15baaac1f5c07d726a1799c215609e74a63cb8040b91ad7b02041a1844276cb4a8546bd1ff68402004956880ccb2002a0a950a5020e175b90084543f879f01abcad3e2ede731cb23559b13c96f63919562e90c1040e2eafb98632a5e04cf1e1668b151f46f143fa511816b72fdbbe185fe5ac8f072557d6ec0180c21abfac2f90a40010e520ba8c660001801ebf8536c1640a08c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_1_0, by rw [hx1]; exact chunk_1_1⟩
  have h23 : checkChunk [1543, 1787, 2225] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0xccc74df3ff3d84da2ddab23ba4b07971e4e5d83cfed374dae4c9edd01418c086067f35c8beb967e455f4ef999eaca5441390484f8cc93f1b2537f08ffebf2180f5505a8477c5d2e7a5009acf1ed93a1baaad97b002ba36fa93a9999ad64840073a3847d5fec1f9aa2073b9008edb4d55f9f020ea7e48410ac39809143c242240913fb77fefd65a72e5f28367f5e9e33fd0827512091043816441de78900021430e3881974f7e31059b5ac43432d112f377f46c43d06da1146b2800e8616243c5090c3a0697fd933f9b08d12cda390da62484222089919251c1e07020080084820f00303a0e21461d282b2c10e00e090286a04b68002002049203c910620c000 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_1_2, by rw [hx2]; exact chunk_1_3⟩
  change checkChunk [1543, 1787, 2225] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x2fbf6f4e7b9c1ac992c789a30f188c73272d000ae2ddb1da96530940c811ce6c3708bb74ea7512d1844fe0283a381a5224fd7d6cb00c10ffe6e029a3a8062aa8011ad510b2e2d36b148a03b1d9f0f4f918895267a976326847108b1422607414505a50872f6c466f2415e24d15baaac1f5c07d726a1799c215609e74a63cb8040b91ad7b02041a1844276cb4a8546bd1ff68402004956880ccb2002a0a950a5020e175b90084543f879f01abcad3e2ede731cb23559b13c96f63919562e90c1040e2eafb98632a5e04cf1e1668b151f46f143fa511816b72fdbbe185fe5ac8f072557d6ec0180c21abfac2f90a40010e520ba8c660001801ebf8536c1640a08c = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_1_hit_0_q : evalListXor B_INNER 1543 0x9329251000 = 0xd61f801e06 := by decide
private theorem chunk_1_hit_0_a : checkWit900 0xd61f801e06 true 79 [0, 1, 3, 18, 4, 5, 25, 37, 51, 13, 41, 12, 20, 39, 36, 46] [4, 5, 12, 16, 17, 24, 25, 32, 35, 36, 41, 42, 45, 61, 62, 64, 68, 70, 71, 73, 76, 77, 78, 79, 80, 81, 82, 83, 88, 89, 90, 91, 97, 99, 101, 102, 104, 108, 111, 115, 117, 119, 122] = true := by decide
private theorem chunk_1_hit_0_b : checkWit900 (sig900Inv 0xd61f801e06) true 90 [0, 2, 5, 33, 6, 26, 27, 49, 9, 44, 62, 7, 34, 75, 42] [1, 2, 4, 8, 11, 12, 13, 18, 19, 20, 23, 27, 29, 30, 34, 37, 40, 43, 44, 46, 51, 52, 55, 56, 58, 61, 62, 64, 69, 71, 77, 85, 93, 98, 100, 121, 122, 124, 126, 133, 136, 139, 143] = true := by decide
private theorem chunk_1_hit_1_q : evalListXor B_INNER 1787 0x9329251000 = 0x60d7021df6 := by decide
private theorem chunk_1_hit_1_a : checkWit900 0x60d7021df6 true 166 [0, 1, 5, 23, 6, 18, 69, 14, 19, 83, 47, 50, 25, 33] [11, 18, 21, 26, 27, 28, 31, 37, 42, 43, 47, 55, 59, 67, 68, 71, 73, 76, 77, 80, 84, 85, 89, 90, 93, 96, 98, 99, 100, 101, 102, 104, 105, 106, 108, 114, 116, 130, 131, 134, 139, 141, 143] = true := by decide
private theorem chunk_1_hit_1_b : checkWit900 (sig900Inv 0x60d7021df6) true 107 [0, 3, 7, 25, 84, 60, 8, 20, 9, 43, 55, 59, 66] [15, 17, 20, 24, 25, 26, 29, 30, 31, 32, 45, 48, 49, 53, 54, 55, 62, 65, 67, 69, 72, 80, 82, 83, 89, 96, 97, 105, 106, 107, 111, 113, 119, 120, 121, 122, 124, 128, 129, 132, 133, 134, 140] = true := by decide
private theorem chunk_1_hit_2_q : evalListXor B_INNER 2225 0x9329251000 = 0x4a001018d1 := by decide
private theorem chunk_1_hit_2_a : checkWit900 0x4a001018d1 true 240 [0, 5, 6, 14, 7, 16, 30, 23, 44, 70, 41, 12, 32, 18, 46, 47] [12, 13, 24, 45, 48, 52, 55, 68, 69, 70, 71, 73, 80, 82, 83, 84, 101, 102, 104, 106, 110, 115, 120, 123, 124, 134, 142, 143, 146, 147, 154, 155, 156, 159, 160, 163, 166, 169, 170, 179, 180, 183, 186] = true := by decide
private theorem chunk_1_hit_2_b : checkWit900 (sig900Inv 0x4a001018d1) true 70 [0, 3, 6, 23, 7, 8, 9, 49, 22, 72, 83, 75, 20, 24, 26] [1, 10, 11, 13, 14, 17, 18, 20, 21, 30, 34, 37, 40, 42, 45, 46, 49, 50, 53, 58, 61, 65, 67, 70, 77, 85, 91, 98, 100, 106, 108, 114, 116, 120, 122, 124, 127, 133, 137, 141, 142, 149, 157] = true := by decide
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
  have hqeq : evalSliceQ ((1 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x9329251000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 1 = 1 from rfl, baseQ_eq_1]
  have hseq : evalSliceS ((1 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x2fbf6f4e7b9c1ac992c789a30f188c73272d000ae2ddb1da96530940c811ce6c3708bb74ea7512d1844fe0283a381a5224fd7d6cb00c10ffe6e029a3a8062aa8011ad510b2e2d36b148a03b1d9f0f4f918895267a976326847108b1422607414505a50872f6c466f2415e24d15baaac1f5c07d726a1799c215609e74a63cb8040b91ad7b02041a1844276cb4a8546bd1ff68402004956880ccb2002a0a950a5020e175b90084543f879f01abcad3e2ede731cb23559b13c96f63919562e90c1040e2eafb98632a5e04cf1e1668b151f46f143fa511816b72fdbbe185fe5ac8f072557d6ec0180c21abfac2f90a40010e520ba8c660001801ebf8536c1640a08c := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 1 = 1 from rfl, baseS_eq_1]
  have hcc := checkChunk_spec [1543, 1787, 2225] S_INNER 0 0x2fbf6f4e7b9c1ac992c789a30f188c73272d000ae2ddb1da96530940c811ce6c3708bb74ea7512d1844fe0283a381a5224fd7d6cb00c10ffe6e029a3a8062aa8011ad510b2e2d36b148a03b1d9f0f4f918895267a976326847108b1422607414505a50872f6c466f2415e24d15baaac1f5c07d726a1799c215609e74a63cb8040b91ad7b02041a1844276cb4a8546bd1ff68402004956880ccb2002a0a950a5020e175b90084543f879f01abcad3e2ede731cb23559b13c96f63919562e90c1040e2eafb98632a5e04cf1e1668b151f46f143fa511816b72fdbbe185fe5ac8f072557d6ec0180c21abfac2f90a40010e520ba8c660001801ebf8536c1640a08c chunk_1 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((1 <<< 12) ||| idx12)) (evalSliceS ((1 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([1543, 1787, 2225] : List Nat) := by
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

private theorem baseQ_eq_2 : evalListXor B_OUTER.reverse 2 PART_900 = 0xfa6cc62000 := by decide
private theorem baseS_eq_2 : evalListXor S_OUTER.reverse 2 PART_SYN_900 = 0x5811d70be8f27e7592456ee92eb3abcf0524b55c6aff86474aca1d2e76044c780c85489b5f8a8fb3df329bdd51c2e4c1b4a9a0103a653e04cd7088a1d430286819428e17f1916a84e98fb935d01585a7b9dd972886ce114063ad865c8460880457af30d4d69b8335a81f8ae4322aeb8b59da68cdce96b220056bbefb62a2bc98270ba3f7e5629e16b480203dec5c2e51d32e13cb01367a4454f21d4a83850ac8236dc0f1106a5a0e950f031bfae905e7172acfcb514168d95ceba99b22cd785857c7ebc60e0b4dde16477e7e7d7920a17bd4b482062ac1fd71e3e3c79f1bdc385a52fa1a810802210787ead28860218c52c0e8d3818016212b0d47c78e40201c := by decide
private theorem chunk_2_0 : checkChunk [21, 2021, 2245, 2479, 2917] S_INNER_10 0 0x5811d70be8f27e7592456ee92eb3abcf0524b55c6aff86474aca1d2e76044c780c85489b5f8a8fb3df329bdd51c2e4c1b4a9a0103a653e04cd7088a1d430286819428e17f1916a84e98fb935d01585a7b9dd972886ce114063ad865c8460880457af30d4d69b8335a81f8ae4322aeb8b59da68cdce96b220056bbefb62a2bc98270ba3f7e5629e16b480203dec5c2e51d32e13cb01367a4454f21d4a83850ac8236dc0f1106a5a0e950f031bfae905e7172acfcb514168d95ceba99b22cd785857c7ebc60e0b4dde16477e7e7d7920a17bd4b482062ac1fd71e3e3c79f1bdc385a52fa1a810802210787ead28860218c52c0e8d3818016212b0d47c78e40201c = true := by decide
private theorem chunk_2_1 : checkChunk [21, 2021, 2245, 2479, 2917] S_INNER_10 1 0x12fafced74f6dc27c05ad0c1b09bd2a798c760a9b99fffbab4071699e740e4c4061e76fb0066ad6fa9720293d9f7c09c34347decc0042d9d7ea3c6e11cf5c26875f061d2e36250fb9f68a684c9ed825818f1441f4aa4b54ae43a00812808742426c8b296aa743f8ac7b0aba4ec9832c7760db3426921474015611e6a136402841bfdad7326729c077718cb8f55261c784446fe0074002624caf622af039408c06cf3738f49e652d2c2e8a69d0b78bfd2e005875f17a680cc7f5021d5646f7c68558dd48b0aeaf9d62585c503afb6a91e0744ceb0c8c161d06db5e2e1f8dd101857e1166580101e21950827af8441e1165f50845280161e416a20637e90616094 = true := by decide
private theorem chunk_2_2 : checkChunk [21, 2021, 2245, 2479, 2917] S_INNER_10 2 0x7b62cc9aac9dbcf1a25f4c699be0202b3c47e8d547cf00d072d58ab3bf540e1c5bea00b33e140b1c1e22350cf21034c7d16dd9f872a5bd0a99c3de0a83ddf0d8170d5eaf040fe4c18755b328f808e2ff1bfe1c342f9380478d8794d10b6478107456e42ea61bdac02e0d53392f7df59ff38517b10365aff2bc32a01e875c46b82589f5fb199be1a9def864bf3b56dbb3d14e74ba253216fc8e0400870010028c336f3d516419ed214b25aef37317f625c764422c39dca101753ab800c632507447b5c29dff17beb3eb38ed7ad86be18f7688c9051f32b3aa9046054061c11c8008f78477e1f21a617eff9aea8c20c01228a144a361820e0089d5283a9e204090 = true := by decide
private theorem chunk_2_3 : checkChunk [21, 2021, 2245, 2479, 2917] S_INNER_10 3 0x3189e77c30991ea3f040f24105c85943a1a43d2094af792d8c1881042e10a6a051713ed361f829c06862ac427a25109a51f0040488c4ae932a10904a4b181ad87bbfb16a16fcdebef1b2ac99e1f0e500bad2cf03e3f9244d0a10120ca70c84300531666cdaf4667f41a27279f1cf2cd3dc52cc3ea4d25a92ac38008ff69af8a4197ffb7fda8be3b81d608f0d822ce99a4626997150044a9c10003f62800100847cf18e2f3d95e5fd1cc20b7582864c10304b0ab87f3b49145681304e8090544445fffdd0fbf60abbd8fa56070aa468300a18b337d1d913878c1004660607d0a005446808e0ea0661ec705797800100882531282260140660c8f80c8380010018 = true := by decide
theorem chunk_2 : checkChunk [21, 2021, 2245, 2479, 2917] S_INNER 0 0x5811d70be8f27e7592456ee92eb3abcf0524b55c6aff86474aca1d2e76044c780c85489b5f8a8fb3df329bdd51c2e4c1b4a9a0103a653e04cd7088a1d430286819428e17f1916a84e98fb935d01585a7b9dd972886ce114063ad865c8460880457af30d4d69b8335a81f8ae4322aeb8b59da68cdce96b220056bbefb62a2bc98270ba3f7e5629e16b480203dec5c2e51d32e13cb01367a4454f21d4a83850ac8236dc0f1106a5a0e950f031bfae905e7172acfcb514168d95ceba99b22cd785857c7ebc60e0b4dde16477e7e7d7920a17bd4b482062ac1fd71e3e3c79f1bdc385a52fa1a810802210787ead28860218c52c0e8d3818016212b0d47c78e40201c = true := by
  have hx0 : (0x5811d70be8f27e7592456ee92eb3abcf0524b55c6aff86474aca1d2e76044c780c85489b5f8a8fb3df329bdd51c2e4c1b4a9a0103a653e04cd7088a1d430286819428e17f1916a84e98fb935d01585a7b9dd972886ce114063ad865c8460880457af30d4d69b8335a81f8ae4322aeb8b59da68cdce96b220056bbefb62a2bc98270ba3f7e5629e16b480203dec5c2e51d32e13cb01367a4454f21d4a83850ac8236dc0f1106a5a0e950f031bfae905e7172acfcb514168d95ceba99b22cd785857c7ebc60e0b4dde16477e7e7d7920a17bd4b482062ac1fd71e3e3c79f1bdc385a52fa1a810802210787ead28860218c52c0e8d3818016212b0d47c78e40201c ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x7b62cc9aac9dbcf1a25f4c699be0202b3c47e8d547cf00d072d58ab3bf540e1c5bea00b33e140b1c1e22350cf21034c7d16dd9f872a5bd0a99c3de0a83ddf0d8170d5eaf040fe4c18755b328f808e2ff1bfe1c342f9380478d8794d10b6478107456e42ea61bdac02e0d53392f7df59ff38517b10365aff2bc32a01e875c46b82589f5fb199be1a9def864bf3b56dbb3d14e74ba253216fc8e0400870010028c336f3d516419ed214b25aef37317f625c764422c39dca101753ab800c632507447b5c29dff17beb3eb38ed7ad86be18f7688c9051f32b3aa9046054061c11c8008f78477e1f21a617eff9aea8c20c01228a144a361820e0089d5283a9e204090 := by decide
  have hx1 : (0x5811d70be8f27e7592456ee92eb3abcf0524b55c6aff86474aca1d2e76044c780c85489b5f8a8fb3df329bdd51c2e4c1b4a9a0103a653e04cd7088a1d430286819428e17f1916a84e98fb935d01585a7b9dd972886ce114063ad865c8460880457af30d4d69b8335a81f8ae4322aeb8b59da68cdce96b220056bbefb62a2bc98270ba3f7e5629e16b480203dec5c2e51d32e13cb01367a4454f21d4a83850ac8236dc0f1106a5a0e950f031bfae905e7172acfcb514168d95ceba99b22cd785857c7ebc60e0b4dde16477e7e7d7920a17bd4b482062ac1fd71e3e3c79f1bdc385a52fa1a810802210787ead28860218c52c0e8d3818016212b0d47c78e40201c ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x12fafced74f6dc27c05ad0c1b09bd2a798c760a9b99fffbab4071699e740e4c4061e76fb0066ad6fa9720293d9f7c09c34347decc0042d9d7ea3c6e11cf5c26875f061d2e36250fb9f68a684c9ed825818f1441f4aa4b54ae43a00812808742426c8b296aa743f8ac7b0aba4ec9832c7760db3426921474015611e6a136402841bfdad7326729c077718cb8f55261c784446fe0074002624caf622af039408c06cf3738f49e652d2c2e8a69d0b78bfd2e005875f17a680cc7f5021d5646f7c68558dd48b0aeaf9d62585c503afb6a91e0744ceb0c8c161d06db5e2e1f8dd101857e1166580101e21950827af8441e1165f50845280161e416a20637e90616094 := by decide
  have hx2 : (0x7b62cc9aac9dbcf1a25f4c699be0202b3c47e8d547cf00d072d58ab3bf540e1c5bea00b33e140b1c1e22350cf21034c7d16dd9f872a5bd0a99c3de0a83ddf0d8170d5eaf040fe4c18755b328f808e2ff1bfe1c342f9380478d8794d10b6478107456e42ea61bdac02e0d53392f7df59ff38517b10365aff2bc32a01e875c46b82589f5fb199be1a9def864bf3b56dbb3d14e74ba253216fc8e0400870010028c336f3d516419ed214b25aef37317f625c764422c39dca101753ab800c632507447b5c29dff17beb3eb38ed7ad86be18f7688c9051f32b3aa9046054061c11c8008f78477e1f21a617eff9aea8c20c01228a144a361820e0089d5283a9e204090 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x3189e77c30991ea3f040f24105c85943a1a43d2094af792d8c1881042e10a6a051713ed361f829c06862ac427a25109a51f0040488c4ae932a10904a4b181ad87bbfb16a16fcdebef1b2ac99e1f0e500bad2cf03e3f9244d0a10120ca70c84300531666cdaf4667f41a27279f1cf2cd3dc52cc3ea4d25a92ac38008ff69af8a4197ffb7fda8be3b81d608f0d822ce99a4626997150044a9c10003f62800100847cf18e2f3d95e5fd1cc20b7582864c10304b0ab87f3b49145681304e8090544445fffdd0fbf60abbd8fa56070aa468300a18b337d1d913878c1004660607d0a005446808e0ea0661ec705797800100882531282260140660c8f80c8380010018 := by decide
  have h01 : checkChunk [21, 2021, 2245, 2479, 2917] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x5811d70be8f27e7592456ee92eb3abcf0524b55c6aff86474aca1d2e76044c780c85489b5f8a8fb3df329bdd51c2e4c1b4a9a0103a653e04cd7088a1d430286819428e17f1916a84e98fb935d01585a7b9dd972886ce114063ad865c8460880457af30d4d69b8335a81f8ae4322aeb8b59da68cdce96b220056bbefb62a2bc98270ba3f7e5629e16b480203dec5c2e51d32e13cb01367a4454f21d4a83850ac8236dc0f1106a5a0e950f031bfae905e7172acfcb514168d95ceba99b22cd785857c7ebc60e0b4dde16477e7e7d7920a17bd4b482062ac1fd71e3e3c79f1bdc385a52fa1a810802210787ead28860218c52c0e8d3818016212b0d47c78e40201c = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_2_0, by rw [hx1]; exact chunk_2_1⟩
  have h23 : checkChunk [21, 2021, 2245, 2479, 2917] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x7b62cc9aac9dbcf1a25f4c699be0202b3c47e8d547cf00d072d58ab3bf540e1c5bea00b33e140b1c1e22350cf21034c7d16dd9f872a5bd0a99c3de0a83ddf0d8170d5eaf040fe4c18755b328f808e2ff1bfe1c342f9380478d8794d10b6478107456e42ea61bdac02e0d53392f7df59ff38517b10365aff2bc32a01e875c46b82589f5fb199be1a9def864bf3b56dbb3d14e74ba253216fc8e0400870010028c336f3d516419ed214b25aef37317f625c764422c39dca101753ab800c632507447b5c29dff17beb3eb38ed7ad86be18f7688c9051f32b3aa9046054061c11c8008f78477e1f21a617eff9aea8c20c01228a144a361820e0089d5283a9e204090 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_2_2, by rw [hx2]; exact chunk_2_3⟩
  change checkChunk [21, 2021, 2245, 2479, 2917] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x5811d70be8f27e7592456ee92eb3abcf0524b55c6aff86474aca1d2e76044c780c85489b5f8a8fb3df329bdd51c2e4c1b4a9a0103a653e04cd7088a1d430286819428e17f1916a84e98fb935d01585a7b9dd972886ce114063ad865c8460880457af30d4d69b8335a81f8ae4322aeb8b59da68cdce96b220056bbefb62a2bc98270ba3f7e5629e16b480203dec5c2e51d32e13cb01367a4454f21d4a83850ac8236dc0f1106a5a0e950f031bfae905e7172acfcb514168d95ceba99b22cd785857c7ebc60e0b4dde16477e7e7d7920a17bd4b482062ac1fd71e3e3c79f1bdc385a52fa1a810802210787ead28860218c52c0e8d3818016212b0d47c78e40201c = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_2_hit_0_q : evalListXor B_INNER 21 0xfa6cc62000 = 0xfb31542a80 := by decide
private theorem chunk_2_hit_0_a : checkWit900 0xfb31542a80 true 2 [0, 2, 9, 14, 11, 12, 72, 17, 7, 39, 43, 79, 26, 45, 74] [3, 6, 8, 14, 22, 23, 28, 33, 36, 37, 40, 41, 42, 48, 49, 53, 57, 58, 59, 66, 67, 69, 73, 75, 78, 80, 81, 83, 86, 87, 90, 91, 93, 98, 101, 105, 110, 122, 125, 132, 152, 156, 159] = true := by decide
private theorem chunk_2_hit_0_b : checkWit900 (sig900Inv 0xfb31542a80) true 47 [0, 1, 6, 21, 7, 36, 77, 24, 30, 31, 13, 41, 48, 61] [11, 12, 16, 17, 18, 20, 22, 23, 24, 35, 41, 48, 56, 57, 60, 70, 73, 77, 79, 82, 83, 87, 90, 92, 94, 97, 103, 104, 105, 107, 109, 110, 111, 114, 116, 118, 119, 129, 132, 133, 135, 136, 138] = true := by decide
private theorem chunk_2_hit_1_q : evalListXor B_INNER 2021 0xfa6cc62000 = 0x871e732a7e := by decide
private theorem chunk_2_hit_1_a : checkWit900 0x871e732a7e true 12 [0, 5, 6, 14, 7, 52, 42, 19, 18, 35, 84, 40, 41, 58, 71] [4, 6, 7, 8, 11, 14, 20, 21, 22, 28, 31, 39, 41, 42, 44, 48, 51, 53, 57, 67, 69, 70, 75, 81, 84, 87, 88, 91, 93, 96, 98, 99, 105, 110, 112, 121, 122, 132, 137, 151, 152, 155, 158] = true := by decide
private theorem chunk_2_hit_1_b : checkWit900 (sig900Inv 0x871e732a7e) true 5 [0, 3, 7, 45, 8, 9, 63, 22, 20, 29, 37, 67, 21, 78] [1, 6, 11, 17, 19, 23, 24, 31, 41, 46, 48, 50, 55, 56, 59, 60, 62, 67, 70, 76, 79, 82, 87, 90, 94, 97, 99, 103, 107, 110, 111, 117, 118, 119, 121, 122, 127, 133, 135, 137, 138, 140, 144] = true := by decide
private theorem chunk_2_hit_2_q : evalListXor B_INNER 2245 0xfa6cc62000 = 0x9cd5a22a31 := by decide
private theorem chunk_2_hit_2_a : checkWit900 0x9cd5a22a31 true 187 [0, 2, 4, 23, 5, 22, 16, 40, 67, 33, 45, 18, 8, 14, 39] [6, 10, 14, 21, 22, 30, 33, 36, 39, 40, 41, 42, 44, 48, 51, 53, 56, 57, 59, 64, 67, 68, 69, 71, 75, 76, 80, 83, 84, 87, 88, 91, 92, 93, 95, 98, 105, 110, 122, 132, 152, 156, 159] = true := by decide
private theorem chunk_2_hit_2_b : checkWit900 (sig900Inv 0x9cd5a22a31) true 51 [0, 1, 2, 54, 4, 8, 39, 29, 7, 76, 19, 34, 59, 65] [1, 11, 12, 16, 22, 24, 31, 41, 48, 56, 57, 59, 60, 62, 67, 69, 70, 77, 79, 81, 82, 84, 87, 94, 97, 99, 101, 103, 107, 110, 112, 114, 116, 118, 119, 121, 127, 133, 135, 136, 138, 140, 144] = true := by decide
private theorem chunk_2_hit_3_q : evalListXor B_INNER 2479 0xfa6cc62000 = 0xadc9612f59 := by decide
private theorem chunk_2_hit_3_a : checkWit900 0xadc9612f59 true 90 [0, 1, 4, 18, 5, 9, 16, 66, 6, 17, 39, 82, 35, 38, 43] [4, 5, 14, 15, 26, 27, 36, 38, 43, 44, 46, 51, 52, 57, 59, 76, 77, 84, 85, 100, 108, 113, 116, 118, 124, 129, 130, 131, 134, 136, 137, 138, 139, 142, 143, 146, 147, 154, 155, 161, 162, 166, 171] = true := by decide
private theorem chunk_2_hit_3_b : checkWit900 (sig900Inv 0xadc9612f59) true 40 [0, 2, 3, 29, 8, 23, 10, 41, 47, 69, 11, 33, 34, 7, 31] [2, 3, 4, 5, 14, 15, 16, 17, 26, 27, 28, 29, 32, 35, 40, 43, 44, 51, 52, 60, 63, 68, 69, 74, 75, 80, 82, 83, 87, 92, 93, 101, 105, 107, 110, 115, 125, 132, 133, 144, 145, 150, 151] = true := by decide
private theorem chunk_2_hit_4_q : evalListXor B_INNER 2917 0xfa6cc62000 = 0xc399312a6d := by decide
private theorem chunk_2_hit_4_a : checkWit900 0xc399312a6d true 91 [0, 2, 4, 43, 8, 29, 25, 66, 76, 14, 33, 37, 18, 39] [3, 6, 11, 14, 21, 23, 26, 31, 33, 37, 39, 40, 41, 42, 44, 45, 49, 51, 53, 57, 64, 66, 69, 77, 80, 81, 83, 84, 86, 89, 91, 92, 93, 94, 98, 102, 105, 110, 122, 132, 144, 152, 156] = true := by decide
private theorem chunk_2_hit_4_b : checkWit900 (sig900Inv 0xc399312a6d) true 155 [0, 1, 2, 22, 4, 29, 7, 64, 62, 9, 38, 55, 24, 59] [1, 11, 12, 16, 22, 24, 31, 41, 48, 56, 57, 59, 60, 62, 70, 73, 75, 77, 79, 82, 87, 90, 92, 94, 97, 103, 104, 107, 109, 110, 111, 116, 118, 121, 122, 124, 127, 129, 132, 135, 136, 144, 147] = true := by decide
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
  have hqeq : evalSliceQ ((2 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0xfa6cc62000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 2 = 2 from rfl, baseQ_eq_2]
  have hseq : evalSliceS ((2 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x5811d70be8f27e7592456ee92eb3abcf0524b55c6aff86474aca1d2e76044c780c85489b5f8a8fb3df329bdd51c2e4c1b4a9a0103a653e04cd7088a1d430286819428e17f1916a84e98fb935d01585a7b9dd972886ce114063ad865c8460880457af30d4d69b8335a81f8ae4322aeb8b59da68cdce96b220056bbefb62a2bc98270ba3f7e5629e16b480203dec5c2e51d32e13cb01367a4454f21d4a83850ac8236dc0f1106a5a0e950f031bfae905e7172acfcb514168d95ceba99b22cd785857c7ebc60e0b4dde16477e7e7d7920a17bd4b482062ac1fd71e3e3c79f1bdc385a52fa1a810802210787ead28860218c52c0e8d3818016212b0d47c78e40201c := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 2 = 2 from rfl, baseS_eq_2]
  have hcc := checkChunk_spec [21, 2021, 2245, 2479, 2917] S_INNER 0 0x5811d70be8f27e7592456ee92eb3abcf0524b55c6aff86474aca1d2e76044c780c85489b5f8a8fb3df329bdd51c2e4c1b4a9a0103a653e04cd7088a1d430286819428e17f1916a84e98fb935d01585a7b9dd972886ce114063ad865c8460880457af30d4d69b8335a81f8ae4322aeb8b59da68cdce96b220056bbefb62a2bc98270ba3f7e5629e16b480203dec5c2e51d32e13cb01367a4454f21d4a83850ac8236dc0f1106a5a0e950f031bfae905e7172acfcb514168d95ceba99b22cd785857c7ebc60e0b4dde16477e7e7d7920a17bd4b482062ac1fd71e3e3c79f1bdc385a52fa1a810802210787ead28860218c52c0e8d3818016212b0d47c78e40201c chunk_2 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((2 <<< 12) ||| idx12)) (evalSliceS ((2 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([21, 2021, 2245, 2479, 2917] : List Nat) := by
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

private theorem baseQ_eq_3 : evalListXor B_OUTER.reverse 3 PART_900 = 0x6716b53000 := by decide
private theorem baseS_eq_3 : evalListXor S_OUTER.reverse 3 PART_SYN_900 = 0x6067565e43027059e3c294999139a49bb880087a45a451b5c9cd85d57c35ac6065fb843e8e0998d1f6bd51b2a68d3c24a6e8192450c4bb61913a73abb3dfd8787b629bacb10f5e2f223d04c1d608c5a3b8d1592b07dfa247a606b4dd8e440804780ef585370aba516eb85d170534e591fa1faf6cb3e9d532097a85e38774eca812669686159ff1b8e8fd4a0b038791a23f68c37964810c1cda941b971a840ad8558c8ae6ab92ede66b680e3ffb43ed59536cc5dc029cc89d2dca1183a6fb7858273d2d027584fdf98485256ee2caf00b211c25839f12f0fcf5afe7c7ba8ad45022a6d11961740a61515f6aba8620c1942ab8c47761861a2121d54fef8800e014 := by decide
private theorem chunk_3_0 : checkChunk [577, 1523, 2566, 2835, 3257] S_INNER_10 0 0x6067565e43027059e3c294999139a49bb880087a45a451b5c9cd85d57c35ac6065fb843e8e0998d1f6bd51b2a68d3c24a6e8192450c4bb61913a73abb3dfd8787b629bacb10f5e2f223d04c1d608c5a3b8d1592b07dfa247a606b4dd8e440804780ef585370aba516eb85d170534e591fa1faf6cb3e9d532097a85e38774eca812669686159ff1b8e8fd4a0b038791a23f68c37964810c1cda941b971a840ad8558c8ae6ab92ede66b680e3ffb43ed59536cc5dc029cc89d2dca1183a6fb7858273d2d027584fdf98485256ee2caf00b211c25839f12f0fcf5afe7c7ba8ad45022a6d11961740a61515f6aba8620c1942ab8c47761861a2121d54fef8800e014 = true := by decide
private theorem chunk_3_1 : checkChunk [577, 1523, 2566, 2835, 3257] S_INNER_10 1 0x2a8c7db8df06d20bb1dd2ab10f11ddf32563dd8f96c4284837008e62ed7104dc6f60ba5ed1e5ba0d80fdc8fc2eb818792675c4d8aaa5a8f822e93deb7b1a327817d07469a3fc645054da1b70cff0c25c19fd8a1ccbb5064d21913200222cf424096977c74be506ee01177c57db863cddd5c874e3145e205219702572f6b252b42e909802d68ff3a92b65a1b9bafda38ba8002eb211b7507c449024729a9508d01a123998f21ee53a3c8fabb90ad2576ca4438d48447b20880e7199cde0597c682577124f716549f1b7479e13300579b45d8c5fb151f950d1e9f9e6e1dd4c18702f153d66606c1661c3d0a7c78a01010e2728a8f66010124160f86b569621a09c = true := by decide
private theorem chunk_3_2 : checkChunk [577, 1523, 2566, 2835, 3257] S_INNER_10 2 0x43144dcf076db2ddd3d8b619246a2f7f81e355f36894d722f1d21248b565ee043294cc16ef971c7e37adff63055fec22c32c60cc1804386fc5892500e43200c8752d4b144491d06a4ce70edcfe15a2fb1af2d237ae823340482ca6500140f8105bf7217f478ae3a4e8aa84ca1863fb855040d0107e1ac8e0b0239b06628a168810e4c08ae9668e0782850e89d48d64403d08a408408560a40062065a9911029c458e7746dfe15ac9b542a3d772bd1e9b8322483b6a010145041b001842045074374f045984980e9479fab66a47d831252c405804860a82ab140a0140445014e87003af74018e122128271a828260200a50d9680781840200830d201298608098 = true := by decide
private theorem chunk_3_3 : checkChunk [577, 1523, 2566, 2835, 3257] S_INNER_10 3 0x9ff66299b69108f81c70831ba4256171c008006bbf4aedf0f1f19ff242146b8380ff276b07b3ea241ed662d8d6ac87f43b1bd30e2652bf6765a6b402cf7eac8199fa4d15662ea153a00116de7eda504bbde010062e8974acfbb208dad2804302a90a33d3b655f1b8705a58ac6d122c97f970b9fd9ad3d80a0293b97134ca8942c12ce0e2a768c16411de53b6df75669aa6049c335b33cc49e6639bf190000940a10c438866d5215e2a50651832ca4ae740d00af2ce6e95027a0885604a6544435053b148079ba9c4a380d179517b89a50d0223648e12286085c00662396d8c87db0430b00960e21baa8d7ff8e41e0905d49048680120a60c22004ab8641c010 = true := by decide
theorem chunk_3 : checkChunk [577, 1523, 2566, 2835, 3257] S_INNER 0 0x6067565e43027059e3c294999139a49bb880087a45a451b5c9cd85d57c35ac6065fb843e8e0998d1f6bd51b2a68d3c24a6e8192450c4bb61913a73abb3dfd8787b629bacb10f5e2f223d04c1d608c5a3b8d1592b07dfa247a606b4dd8e440804780ef585370aba516eb85d170534e591fa1faf6cb3e9d532097a85e38774eca812669686159ff1b8e8fd4a0b038791a23f68c37964810c1cda941b971a840ad8558c8ae6ab92ede66b680e3ffb43ed59536cc5dc029cc89d2dca1183a6fb7858273d2d027584fdf98485256ee2caf00b211c25839f12f0fcf5afe7c7ba8ad45022a6d11961740a61515f6aba8620c1942ab8c47761861a2121d54fef8800e014 = true := by
  have hx0 : (0x6067565e43027059e3c294999139a49bb880087a45a451b5c9cd85d57c35ac6065fb843e8e0998d1f6bd51b2a68d3c24a6e8192450c4bb61913a73abb3dfd8787b629bacb10f5e2f223d04c1d608c5a3b8d1592b07dfa247a606b4dd8e440804780ef585370aba516eb85d170534e591fa1faf6cb3e9d532097a85e38774eca812669686159ff1b8e8fd4a0b038791a23f68c37964810c1cda941b971a840ad8558c8ae6ab92ede66b680e3ffb43ed59536cc5dc029cc89d2dca1183a6fb7858273d2d027584fdf98485256ee2caf00b211c25839f12f0fcf5afe7c7ba8ad45022a6d11961740a61515f6aba8620c1942ab8c47761861a2121d54fef8800e014 ^^^ 0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c) = 0x43144dcf076db2ddd3d8b619246a2f7f81e355f36894d722f1d21248b565ee043294cc16ef971c7e37adff63055fec22c32c60cc1804386fc5892500e43200c8752d4b144491d06a4ce70edcfe15a2fb1af2d237ae823340482ca6500140f8105bf7217f478ae3a4e8aa84ca1863fb855040d0107e1ac8e0b0239b06628a168810e4c08ae9668e0782850e89d48d64403d08a408408560a40062065a9911029c458e7746dfe15ac9b542a3d772bd1e9b8322483b6a010145041b001842045074374f045984980e9479fab66a47d831252c405804860a82ab140a0140445014e87003af74018e122128271a828260200a50d9680781840200830d201298608098 := by decide
  have hx1 : (0x6067565e43027059e3c294999139a49bb880087a45a451b5c9cd85d57c35ac6065fb843e8e0998d1f6bd51b2a68d3c24a6e8192450c4bb61913a73abb3dfd8787b629bacb10f5e2f223d04c1d608c5a3b8d1592b07dfa247a606b4dd8e440804780ef585370aba516eb85d170534e591fa1faf6cb3e9d532097a85e38774eca812669686159ff1b8e8fd4a0b038791a23f68c37964810c1cda941b971a840ad8558c8ae6ab92ede66b680e3ffb43ed59536cc5dc029cc89d2dca1183a6fb7858273d2d027584fdf98485256ee2caf00b211c25839f12f0fcf5afe7c7ba8ad45022a6d11961740a61515f6aba8620c1942ab8c47761861a2121d54fef8800e014 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x2a8c7db8df06d20bb1dd2ab10f11ddf32563dd8f96c4284837008e62ed7104dc6f60ba5ed1e5ba0d80fdc8fc2eb818792675c4d8aaa5a8f822e93deb7b1a327817d07469a3fc645054da1b70cff0c25c19fd8a1ccbb5064d21913200222cf424096977c74be506ee01177c57db863cddd5c874e3145e205219702572f6b252b42e909802d68ff3a92b65a1b9bafda38ba8002eb211b7507c449024729a9508d01a123998f21ee53a3c8fabb90ad2576ca4438d48447b20880e7199cde0597c682577124f716549f1b7479e13300579b45d8c5fb151f950d1e9f9e6e1dd4c18702f153d66606c1661c3d0a7c78a01010e2728a8f66010124160f86b569621a09c := by decide
  have hx2 : (0x43144dcf076db2ddd3d8b619246a2f7f81e355f36894d722f1d21248b565ee043294cc16ef971c7e37adff63055fec22c32c60cc1804386fc5892500e43200c8752d4b144491d06a4ce70edcfe15a2fb1af2d237ae823340482ca6500140f8105bf7217f478ae3a4e8aa84ca1863fb855040d0107e1ac8e0b0239b06628a168810e4c08ae9668e0782850e89d48d64403d08a408408560a40062065a9911029c458e7746dfe15ac9b542a3d772bd1e9b8322483b6a010145041b001842045074374f045984980e9479fab66a47d831252c405804860a82ab140a0140445014e87003af74018e122128271a828260200a50d9680781840200830d201298608098 ^^^ 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088) = 0x9ff66299b69108f81c70831ba4256171c008006bbf4aedf0f1f19ff242146b8380ff276b07b3ea241ed662d8d6ac87f43b1bd30e2652bf6765a6b402cf7eac8199fa4d15662ea153a00116de7eda504bbde010062e8974acfbb208dad2804302a90a33d3b655f1b8705a58ac6d122c97f970b9fd9ad3d80a0293b97134ca8942c12ce0e2a768c16411de53b6df75669aa6049c335b33cc49e6639bf190000940a10c438866d5215e2a50651832ca4ae740d00af2ce6e95027a0885604a6544435053b148079ba9c4a380d179517b89a50d0223648e12286085c00662396d8c87db0430b00960e21baa8d7ff8e41e0905d49048680120a60c22004ab8641c010 := by decide
  have h01 : checkChunk [577, 1523, 2566, 2835, 3257] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x6067565e43027059e3c294999139a49bb880087a45a451b5c9cd85d57c35ac6065fb843e8e0998d1f6bd51b2a68d3c24a6e8192450c4bb61913a73abb3dfd8787b629bacb10f5e2f223d04c1d608c5a3b8d1592b07dfa247a606b4dd8e440804780ef585370aba516eb85d170534e591fa1faf6cb3e9d532097a85e38774eca812669686159ff1b8e8fd4a0b038791a23f68c37964810c1cda941b971a840ad8558c8ae6ab92ede66b680e3ffb43ed59536cc5dc029cc89d2dca1183a6fb7858273d2d027584fdf98485256ee2caf00b211c25839f12f0fcf5afe7c7ba8ad45022a6d11961740a61515f6aba8620c1942ab8c47761861a2121d54fef8800e014 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_3_0, by rw [hx1]; exact chunk_3_1⟩
  have h23 : checkChunk [577, 1523, 2566, 2835, 3257] (0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 1 0x43144dcf076db2ddd3d8b619246a2f7f81e355f36894d722f1d21248b565ee043294cc16ef971c7e37adff63055fec22c32c60cc1804386fc5892500e43200c8752d4b144491d06a4ce70edcfe15a2fb1af2d237ae823340482ca6500140f8105bf7217f478ae3a4e8aa84ca1863fb855040d0107e1ac8e0b0239b06628a168810e4c08ae9668e0782850e89d48d64403d08a408408560a40062065a9911029c458e7746dfe15ac9b542a3d772bd1e9b8322483b6a010145041b001842045074374f045984980e9479fab66a47d831252c405804860a82ab140a0140445014e87003af74018e122128271a828260200a50d9680781840200830d201298608098 = true := by
    unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
    exact ⟨chunk_3_2, by rw [hx2]; exact chunk_3_3⟩
  change checkChunk [577, 1523, 2566, 2835, 3257] (0x23731b91446fc284301a2280b5538be439635d892d308697381f979dc9504264576f4828619e84afc110aed1a3d2d00665c479e848c0830e54b356ab57edd8b00e4fd0b8f59e8e456eda0a1d281d6758a2238b1ca95d9107ee2a128d8f04f01423f9d4fa708059f58612d9dd1d571e14aa5f7f7ccdf31dd2b9591ee5e5fefa200282560cfcf97fbf6a784482d70af5e20260677124046cb8daf61dcd839508441002fda07473b72fde2aade889fef3c2d04e8de7689dc9d829d1119be4ff282c1072295bf11cf36dfd7f9304a512c12e0d5c7d8719187257e1a5e687fedac0b852a57e6d60fa1840797870380440e19e7a61ac70e0021821a2d86ffd1060608c :: 0x4aeb2be69c04a252521fbe289e2879689de3d5f5d36079fdfecd0bb79144a8bc0a9b3e605fec22dc7640994e8835245d809dddfcfa611399b3d34e40c8c5ea006cb2efc512f33a7f76e71fb119f807ffa12cd337cc6aa40a879786ddac68fc20716782427cefbcbf6faf2140deb2d94c2fd7db8fa7b7f560100aa09171c6be1c3cf60e84c3100211c398ebb2b97a32299768edcb75365c609e043fe5801102084f9eb37e598c08dc57e7a586f191ba35f72f489446e7e81523bb884e46a20430024a3f4d04e1b40833c2bb7dd2cf89bf7c907a32ceeba02d1c56012667c6cc200db3ec7f01181c00928fcd7d0c21c09a0d906c8101960860412d24b91e214088 :: S_INNER_10) 0 0x6067565e43027059e3c294999139a49bb880087a45a451b5c9cd85d57c35ac6065fb843e8e0998d1f6bd51b2a68d3c24a6e8192450c4bb61913a73abb3dfd8787b629bacb10f5e2f223d04c1d608c5a3b8d1592b07dfa247a606b4dd8e440804780ef585370aba516eb85d170534e591fa1faf6cb3e9d532097a85e38774eca812669686159ff1b8e8fd4a0b038791a23f68c37964810c1cda941b971a840ad8558c8ae6ab92ede66b680e3ffb43ed59536cc5dc029cc89d2dca1183a6fb7858273d2d027584fdf98485256ee2caf00b211c25839f12f0fcf5afe7c7ba8ad45022a6d11961740a61515f6aba8620c1942ab8c47761861a2121d54fef8800e014 = true
  unfold checkChunk; simp only [strict_eq, Bool.and_eq_true]
  exact ⟨h01, by rw [hx0]; exact h23⟩
private theorem chunk_3_hit_0_q : evalListXor B_INNER 577 0x6716b53000 = 0x179e213824 := by decide
private theorem chunk_3_hit_0_a : checkWit900 0x179e213824 true 192 [0, 4, 7, 9, 11, 12, 39, 59, 75, 28, 48, 18, 82, 24, 26, 32] [5, 6, 12, 15, 19, 26, 34, 35, 36, 37, 38, 39, 42, 44, 45, 46, 47, 48, 49, 50, 51, 53, 56, 58, 59, 60, 61, 68, 77, 85, 92, 100, 101, 108, 109, 112, 116, 117, 119, 120, 121, 124, 125] = true := by decide
private theorem chunk_3_hit_0_b : checkWit900 (sig900Inv 0x179e213824) true 61 [0, 2, 6, 19, 9, 14, 47, 82, 32, 35, 61, 7, 12, 31, 34] [3, 4, 6, 10, 13, 15, 16, 18, 21, 25, 27, 28, 34, 35, 36, 40, 41, 42, 43, 52, 53, 55, 59, 60, 61, 62, 63, 64, 68, 71, 75, 83, 92, 106, 107, 114, 115, 121, 126, 128, 133, 135, 139] = true := by decide
private theorem chunk_3_hit_1_q : evalListXor B_INNER 1523 0x6716b53000 = 0x867513cfa := by decide
private theorem chunk_3_hit_1_a : checkWit900 0x867513cfa true 78 [0, 1, 4, 33, 5, 12, 17, 16, 13, 48, 60, 34, 14, 46, 66] [10, 12, 14, 15, 28, 29, 30, 31, 32, 33, 35, 40, 44, 46, 51, 56, 57, 58, 59, 60, 69, 74, 75, 76, 77, 78, 87, 88, 89, 90, 92, 93, 94, 95, 104, 105, 107, 110, 115, 128, 141, 144, 145] = true := by decide
private theorem chunk_3_hit_1_b : checkWit900 (sig900Inv 0x867513cfa) true 59 [0, 2, 6, 19, 53, 17, 30, 23, 33, 40, 18, 28, 49] [11, 16, 17, 20, 22, 23, 24, 34, 35, 46, 48, 57, 59, 60, 63, 68, 72, 78, 80, 81, 84, 85, 86, 87, 88, 89, 91, 93, 96, 98, 99, 105, 112, 113, 120, 124, 125, 138, 144, 145, 147, 149, 153] = true := by decide
private theorem chunk_3_hit_2_q : evalListXor B_INNER 2566 0x6716b53000 = 0xe80ab03605 := by decide
private theorem chunk_3_hit_2_a : checkWit900 0xe80ab03605 true 220 [0, 1, 3, 18, 4, 5, 25, 37, 54, 46, 65, 34, 14, 52, 58, 68] [6, 10, 13, 14, 15, 19, 22, 23, 26, 27, 30, 31, 36, 43, 44, 45, 61, 66, 67, 69, 70, 71, 74, 75, 78, 82, 83, 87, 91, 97, 100, 101, 103, 104, 108, 114, 116, 117, 118, 124, 125, 128, 130] = true := by decide
private theorem chunk_3_hit_2_b : checkWit900 (sig900Inv 0xe80ab03605) true 49 [0, 2, 4, 23, 9, 44, 10, 32, 24, 55, 26, 17, 27, 29, 34, 51] [11, 20, 37, 39, 40, 41, 44, 45, 49, 50, 51, 55, 58, 62, 63, 68, 73, 78, 92, 107, 112, 115, 119, 128, 129, 130, 131, 132, 133, 134, 135, 139, 140, 144, 145, 147, 148, 150, 151, 153, 154, 155, 156] = true := by decide
private theorem chunk_3_hit_3_q : evalListXor B_INNER 2835 0x6716b53000 = 0xafccf63c8d := by decide
private theorem chunk_3_hit_3_a : checkWit900 0xafccf63c8d true 1 [0, 2, 4, 15, 44, 77, 5, 24, 18, 41, 17, 30, 42, 27] [10, 14, 15, 21, 22, 23, 32, 33, 35, 40, 44, 45, 46, 48, 49, 50, 51, 57, 60, 69, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 93, 105, 107, 110, 115, 138, 141, 144, 145] = true := by decide
private theorem chunk_3_hit_3_b : checkWit900 (sig900Inv 0xafccf63c8d) true 48 [0, 1, 2, 50, 22, 81, 9, 15, 34, 39, 40, 67, 51] [6, 11, 12, 22, 23, 24, 31, 46, 48, 57, 59, 60, 62, 63, 64, 65, 68, 72, 73, 74, 75, 78, 80, 88, 89, 90, 91, 96, 98, 104, 105, 108, 109, 113, 120, 124, 125, 136, 137, 138, 144, 145, 147] = true := by decide
private theorem chunk_3_hit_4_q : evalListXor B_INNER 3257 0x6716b53000 = 0xa9fad039d3 := by decide
private theorem chunk_3_hit_4_a : checkWit900 0xa9fad039d3 true 28 [0, 1, 6, 45, 7, 31, 50, 26, 67, 16, 9, 60, 63, 66] [4, 6, 7, 8, 12, 13, 14, 20, 27, 30, 31, 33, 34, 35, 39, 40, 41, 43, 45, 48, 49, 50, 52, 66, 68, 70, 71, 72, 76, 81, 84, 90, 91, 98, 104, 113, 125, 126, 127, 128, 129, 131, 135] = true := by decide
private theorem chunk_3_hit_4_b : checkWit900 (sig900Inv 0xa9fad039d3) true 165 [0, 3, 7, 25, 13, 8, 76, 15, 33, 47, 41, 83] [2, 10, 14, 15, 19, 21, 22, 23, 29, 31, 35, 40, 50, 51, 54, 56, 57, 58, 64, 65, 67, 68, 70, 72, 81, 90, 92, 97, 100, 101, 102, 106, 109, 120, 124, 125, 127, 135, 138, 141, 144, 147, 149] = true := by decide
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
  have hqeq : evalSliceQ ((3 <<< 12) ||| idx12) = evalListXor B_INNER idx12 0x6716b53000 := by
    unfold evalSliceQ; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 3 = 3 from rfl, baseQ_eq_3]
  have hseq : evalSliceS ((3 <<< 12) ||| idx12) = evalListXor S_INNER idx12 0x6067565e43027059e3c294999139a49bb880087a45a451b5c9cd85d57c35ac6065fb843e8e0998d1f6bd51b2a68d3c24a6e8192450c4bb61913a73abb3dfd8787b629bacb10f5e2f223d04c1d608c5a3b8d1592b07dfa247a606b4dd8e440804780ef585370aba516eb85d170534e591fa1faf6cb3e9d532097a85e38774eca812669686159ff1b8e8fd4a0b038791a23f68c37964810c1cda941b971a840ad8558c8ae6ab92ede66b680e3ffb43ed59536cc5dc029cc89d2dca1183a6fb7858273d2d027584fdf98485256ee2caf00b211c25839f12f0fcf5afe7c7ba8ad45022a6d11961740a61515f6aba8620c1942ab8c47761861a2121d54fef8800e014 := by
    unfold evalSliceS; dsimp only; rw [hfull.1, hfull.2, show (0 <<< 4) ||| 3 = 3 from rfl, baseS_eq_3]
  have hcc := checkChunk_spec [577, 1523, 2566, 2835, 3257] S_INNER 0 0x6067565e43027059e3c294999139a49bb880087a45a451b5c9cd85d57c35ac6065fb843e8e0998d1f6bd51b2a68d3c24a6e8192450c4bb61913a73abb3dfd8787b629bacb10f5e2f223d04c1d608c5a3b8d1592b07dfa247a606b4dd8e440804780ef585370aba516eb85d170534e591fa1faf6cb3e9d532097a85e38774eca812669686159ff1b8e8fd4a0b038791a23f68c37964810c1cda941b971a840ad8558c8ae6ab92ede66b680e3ffb43ed59536cc5dc029cc89d2dca1183a6fb7858273d2d027584fdf98485256ee2caf00b211c25839f12f0fcf5afe7c7ba8ad45022a6d11961740a61515f6aba8620c1942ab8c47761861a2121d54fef8800e014 chunk_3 idx12 (by simpa [S_INNER] using h12)
  dsimp only at hcc
  rw [Nat.zero_shiftLeft, Nat.zero_or, ← hseq] at hcc
  rcases hcc with hpop | hhit
  · have hle := m0_900_add_pop255S_le_255 (evalSliceQ ((3 <<< 12) ||| idx12)) (evalSliceS ((3 <<< 12) ||| idx12)) (evalSlice_syn_match _)
    omega
  · have hmem : idx12 ∈ ([577, 1523, 2566, 2835, 3257] : List Nat) := by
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

/-- UNCONDITIONAL KILL OF ALL `16,384` LEAVES IN `0x900` CANONICAL SLICE #0 QUARTER 0
    (Triple `(1, 2, 9)`, dim `17`, half `0`, `idx ∈ [0, 16384)`):
    For EVERY `idx ∈ [0, 16384)`, EVERY `useSig : Bool`, EVERY `α < 256`,
    if `M0_q40_900 (evalSliceQ idx) ≥ 39`, then EITHER `PH60_from_q40_900 q' α` has a zero on `μ_85`
    OR `cntN40nz_q40_900 q' α ≥ 43` (contradicting File #34's `cntN40nz ≤ 42`)! -/
theorem x21_orbit_0x900_slice0_q0_unconditional_kill (idx α : Nat) (useSig : Bool)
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

end APN8X21Orbit0x900Slice0Q0Kill

#print axioms APN8X21Orbit0x900Slice0Q0Kill.x21_orbit_0x900_slice0_q0_unconditional_kill
