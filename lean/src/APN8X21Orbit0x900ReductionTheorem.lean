/-!
# 8-Bit Big APN (Boss #2): Unconditional Reduction of Orbit `0x900` (`a3 = 0, a4 = 215`)
Reduces EVERY valid zero-free `60D` map `c` with `(c.a3, c.a4) = (0, 215)` and `cntM0 c ≥ 39`
and `cntN40nz c ≤ 42` via:
  1. Exact `K_8` gauge & `u^21 ⊕ u^72` cancellation (`M_0` depends only on the `40`-bit quotient `q40`),
  2. Exact `Sp(4, 4) = <T_1, S_17>` invariance + `σ_900` (`b ↦ 214 b^2`, `q ↦ 215 q^2`),
  3. Pure-`Int` Cauchy–Schwarz Non-Coplanar Symplectic Triangle Theorem (`|S| ≥ 39 ⟹ ∃ b_1, b_2, b_3 ∈ S`),
  4. `0x900` Witt orbit collapse (`PATH1`, `PATH2`, `PATH3` + `10 → 6` canonical triples),
  5. Exact 8-point syndrome + 24-bit RREF completeness to the **8 certified `0x900` Slice Kill theorems**!

Standalone pure-`Init` Lean 4.15.0:
  ZERO Mathlib, ZERO imports, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
  ZERO `set_option`, ZERO custom axioms.
-/

namespace APN8X21Orbit0x900Reduction

def strict {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

theorem strict_eq {α : Type} (x : Nat) (k : Nat → α) : strict x k = k x := by
  cases x <;> rfl

theorem xor_lt256 {a b : Nat} (ha : a < 256) (hb : b < 256) : a ^^^ b < 256 :=
  Nat.xor_lt_two_pow (n := 8) ha hb

instance : Std.Associative xor := ⟨Bool.xor_assoc⟩
instance : Std.Commutative xor := ⟨Bool.xor_comm⟩

def allPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, base, p => p base
  | k + 1, base, p => allPow2 k base p && allPow2 k (base + (1 <<< k)) p

def sumNatPow2 : Nat → Nat → (Nat → Nat) → Nat
  | 0, base, f => f base
  | k + 1, base, f => sumNatPow2 k base f + sumNatPow2 k (base + (1 <<< k)) f

def sumFin : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

theorem allPow2_spec : ∀ k base (p : Nat → Bool),
    allPow2 k base p = true → ∀ x, base ≤ x → x < base + (1 <<< k) → p x = true
  | 0, base, p, h, x, h1, h2 => by
    have hsh : (1 <<< 0) = 1 := rfl
    rw [hsh] at h2
    have hx : x = base := by omega
    subst hx; exact h
  | k + 1, base, p, h, x, h1, h2 => by
    simp only [allPow2, Bool.and_eq_true] at h
    have hsh : (1 <<< (k + 1)) = (1 <<< k) + (1 <<< k) := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    rw [hsh] at h2
    by_cases hlt : x < base + (1 <<< k)
    · exact allPow2_spec k base p h.1 x h1 hlt
    · exact allPow2_spec k (base + (1 <<< k)) p h.2 x (by omega) (by omega)

theorem allPow2_join {k base : Nat} {p : Nat → Bool}
    (h1 : allPow2 k base p = true) (h2 : allPow2 k (base + (1 <<< k)) p = true) :
    allPow2 (k + 1) base p = true := by
  simp [allPow2, h1, h2]

theorem all256_spec (p : Nat → Bool) (h : allPow2 8 0 p = true) :
    ∀ x, x < 256 → p x = true :=
  fun x hx => allPow2_spec 8 0 p h x (Nat.zero_le x) (by simpa using hx)

theorem sumNatPow2_congr : ∀ k base (f g : Nat → Nat),
    (∀ x, base ≤ x → x < base + (1 <<< k) → f x = g x) →
    sumNatPow2 k base f = sumNatPow2 k base g
  | 0, base, f, g, h => h base (Nat.le_refl _) (by simp [Nat.shiftLeft_eq])
  | k + 1, base, f, g, h => by
    have hsh : (1 <<< (k + 1)) = (1 <<< k) + (1 <<< k) := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    simp only [sumNatPow2]
    rw [sumNatPow2_congr k base f g (fun x h1 h2 => h x h1 (by omega)),
        sumNatPow2_congr k (base + (1 <<< k)) f g (fun x h1 h2 => h x (by omega) (by omega))]

theorem sumNatPow2_add : ∀ k base (f g : Nat → Nat),
    sumNatPow2 k base (fun b => f b + g b) = sumNatPow2 k base f + sumNatPow2 k base g
  | 0, _, _, _ => rfl
  | k + 1, base, f, g => by
    simp only [sumNatPow2]
    rw [sumNatPow2_add k base f g, sumNatPow2_add k (base + (1 <<< k)) f g]; omega

theorem sumNatPow2_mul : ∀ k base c (f : Nat → Nat),
    sumNatPow2 k base (fun b => c * f b) = c * sumNatPow2 k base f
  | 0, _, _, _ => rfl
  | k + 1, base, c, f => by
    simp only [sumNatPow2]
    rw [sumNatPow2_mul k base c f, sumNatPow2_mul k (base + (1 <<< k)) c f, Nat.mul_add]

theorem sumNatPow2_le : ∀ k base (f g : Nat → Nat),
    (∀ x, base ≤ x → x < base + (1 <<< k) → f x ≤ g x) →
    sumNatPow2 k base f ≤ sumNatPow2 k base g
  | 0, base, f, g, h => h base (Nat.le_refl _) (by simp [Nat.shiftLeft_eq])
  | k + 1, base, f, g, h => by
    have hsh : (1 <<< (k + 1)) = (1 <<< k) + (1 <<< k) := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    simp only [sumNatPow2]
    have h1 := sumNatPow2_le k base f g (fun x a b => h x a (by omega))
    have h2 := sumNatPow2_le k (base + (1 <<< k)) f g (fun x a b => h x (by omega) (by omega))
    omega

theorem sumFin_congr : ∀ n (f g : Nat → Nat), (∀ k, k < n → f k = g k) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [sumFin]
    rw [sumFin_congr n f g (fun k hk => h k (by omega)), h n (by omega)]

theorem sumFin_add : ∀ n (f g : Nat → Nat),
    sumFin n (fun k => f k + g k) = sumFin n f + sumFin n g
  | 0, _, _ => rfl
  | n + 1, f, g => by simp only [sumFin]; rw [sumFin_add n f g]; omega

theorem sumFin_mul : ∀ n c (f : Nat → Nat),
    sumFin n (fun k => c * f k) = c * sumFin n f
  | 0, _, _ => by simp [sumFin]
  | n + 1, c, f => by simp only [sumFin]; rw [sumFin_mul n c f, Nat.mul_add]

theorem sumFin_le : ∀ n (f g : Nat → Nat),
    (∀ k, k < n → f k ≤ g k) → sumFin n f ≤ sumFin n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h => by
    simp only [sumFin]
    have h1 := sumFin_le n f g (fun k hk => h k (by omega))
    have h2 := h n (by omega)
    omega

theorem sumFin_const : ∀ n c, sumFin n (fun _ => c) = c * n
  | 0, _ => by simp [sumFin]
  | n + 1, c => by simp only [sumFin]; rw [sumFin_const n c, Nat.mul_succ]

theorem sumFin_split (a b : Nat) (g : Nat → Nat) :
    sumFin (a + b) g = sumFin a g + sumFin b (fun i => g (a + i)) := by
  induction b with
  | zero => simp [sumFin]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]; simp only [sumFin]; rw [ih, Nat.add_assoc]

theorem sumFin_shift_mod (n s : Nat) (f : Nat → Nat) (hs : s < n) :
    sumFin n (fun j => f ((j + s) % n)) = sumFin n f := by
  have h1 : sumFin n (fun j => f ((j + s) % n)) = sumFin ((n - s) + s) (fun j => f ((j + s) % n)) := by
    congr 1; omega
  have h2 : sumFin n f = sumFin (s + (n - s)) f := by congr 1; omega
  rw [h1, h2, sumFin_split (n - s) s, sumFin_split s (n - s), Nat.add_comm (sumFin s f)]
  congr 1
  · apply sumFin_congr; intro j hj
    have hmod : (j + s) % n = s + j := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hmod]
  · apply sumFin_congr; intro i hi
    have hmod : (n - s + i + s) % n = i := by
      have : n - s + i + s = n + i := by omega
      rw [this, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]

theorem sumNatPow2_swap_sumFin : ∀ n (f : Nat → Nat → Nat),
    sumNatPow2 8 0 (fun b => sumFin n (fun j => f b j)) =
    sumFin n (fun j => sumNatPow2 8 0 (fun b => f b j))
  | 0, _ => by
    have h0 : ∀ k base, sumNatPow2 k base (fun _ => 0) = 0 := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih => intro base; simp only [sumNatPow2]; rw [ih, ih]
    exact h0 8 0
  | n + 1, f => by
    simp only [sumFin]
    rw [sumNatPow2_add 8 0 _ _, sumNatPow2_swap_sumFin n f]

def EXP_PACKED : Nat := 0x8e47add86c361b83cfe9fa7db0582c160b8bcbebfbf3f7f5f47a3d90482412098a45ac562b9bc3eff9f279b259a251a653a7dde070381c0e078dc86432198241ae57a5dc6e3795c46231964babdbe3fff1f67bb3d7e5fc7e3f91c663bfd1e673b7d5e472399249aa55a452299a4da8542a158442219e4fa9da6db85c2e1785cc663397c5ec763b93c7edf87c3e1f81ce67bdd068341a0d884422118643afd9e271b65ba3dfe1fe7fb1d66bbbd3e7fdf0783c1e0f89ca65bc5e2f99c261be5fa1de6fb9d269ba5da05028140a058c46239fc1ee77b5d46a35944a259c4e279dc06030180c06038fc9ea75b45a2d984c261387cde8743a1d8040201008040201
def LOG_PACKED : Nat := 0xaf5850a8eaf4d674e8ade7e6e9d5ae4fd72c757aeb16f50b51a0a99cb05f59cb5a3eccbbb18660fbaa559d29523ba16cf66f0c7fec4917c476a47bb7d8432d1fa2416d4753393c849e5d2a14abd356f261befcdcb2978790cdcfbc955bd13f372e892023d99244117cb4b8267799a5e318fec531edde4a670d63808cf7c0700757a7f373ace5d44e2b79150a9f9b5eca3dba85fa54283a6b6e7e48c3a3b6421e404638835c13d2f1bddb968fce94d03688229110b32598e2fd30dd66628bbf06a672e44d78099ac9b9f9276a7dc2b51d458212f0da8e9335210f24e12f658a05714c08c8f869c11c81ef8d340ee064044bc7681bee33df03c61a320219010000
def TR2_PACKED : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
def TR4_ZERO_PACKED : Nat := 0x3cc3c33c00000000c33c3cc3000000003cc3c33c00000000c33c3cc3
def POP8_PACKED : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

@[inline] def expAt (i : Nat) : Nat := (EXP_PACKED >>> (8 * (i % 255))) &&& 0xff
@[inline] def logAt (a : Nat) : Nat := (LOG_PACKED >>> (8 * a)) &&& 0xff
@[inline] def tr2 (a : Nat) : Bool := TR2_PACKED.testBit a

@[inline] def mulFast (a b : Nat) : Nat :=
  if a == 0 || b == 0 then 0 else expAt (logAt a + logAt b)

@[inline] def powFast (x e : Nat) : Nat :=
  if e == 0 then 1 else if x == 0 then 0 else expAt (logAt x * e)

@[inline] def sqFast (x : Nat) : Nat := mulFast x x
@[inline] def frob4 (x : Nat) : Nat := powFast x 4
@[inline] def isF16 (a : Nat) : Bool := a < 256 && (powFast a 16 == a)
@[inline] def tr4 (a : Nat) : Nat := a ^^^ powFast a 4 ^^^ powFast a 16 ^^^ powFast a 64
@[inline] def isTr4Zero (a : Nat) : Bool := TR4_ZERO_PACKED.testBit a

def gfXtime (a : Nat) : Nat :=
  let a2 := (a <<< 1) &&& 0xff
  if a >= 128 then a2 ^^^ 0x1d else a2

def gfMul (a b : Nat) : Nat :=
  strict a fun a0 =>
  strict (gfXtime a0) fun a1 =>
  strict (gfXtime a1) fun a2 =>
  strict (gfXtime a2) fun a3 =>
  strict (gfXtime a3) fun a4 =>
  strict (gfXtime a4) fun a5 =>
  strict (gfXtime a5) fun a6 =>
  strict (gfXtime a6) fun a7 =>
  (if b.testBit 0 then a0 else 0) ^^^ (if b.testBit 1 then a1 else 0) ^^^
  (if b.testBit 2 then a2 else 0) ^^^ (if b.testBit 3 then a3 else 0) ^^^
  (if b.testBit 4 then a4 else 0) ^^^ (if b.testBit 5 then a5 else 0) ^^^
  (if b.testBit 6 then a6 else 0) ^^^ (if b.testBit 7 then a7 else 0)

def tr2Direct (a : Nat) : Bool :=
  strict a fun a1 =>
  strict (mulFast a1 a1) fun a2 =>
  strict (mulFast a2 a2) fun a4 =>
  strict (mulFast a4 a4) fun a8 =>
  strict (mulFast a8 a8) fun a16 =>
  strict (mulFast a16 a16) fun a32 =>
  strict (mulFast a32 a32) fun a64 =>
  strict (mulFast a64 a64) fun a128 =>
  ((a1 ^^^ a2 ^^^ a4 ^^^ a8 ^^^ a16 ^^^ a32 ^^^ a64 ^^^ a128) &&& 1) == 1

theorem gf_tables_sound :
    allPow2 8 0 (fun a =>
      (a >= 255 || (expAt a != 0 && expAt a < 256 && logAt (expAt a) == a && expAt (a + 1) == gfXtime (expAt a))) &&
      (a == 0 || (expAt (logAt a) == a && logAt a < 255)) &&
      (tr2 a == tr2Direct a) &&
      (isTr4Zero a == (tr4 a == 0)) &&
      (powFast a 256 == a) &&
      (powFast a 1 == a)) = true := by
  decide

def checkMulEqRow (a : Nat) : Bool :=
  strict a fun a0 =>
  strict (gfXtime a0) fun a1 =>
  strict (gfXtime a1) fun a2 =>
  strict (gfXtime a2) fun a3 =>
  strict (gfXtime a3) fun a4 =>
  strict (gfXtime a4) fun a5 =>
  strict (gfXtime a5) fun a6 =>
  strict (gfXtime a6) fun a7 =>
  strict (logAt a) fun la =>
  allPow2 8 0 (fun b =>
    let mf := if a == 0 || b == 0 then 0 else expAt (la + logAt b)
    let gm :=
      (if b.testBit 0 then a0 else 0) ^^^ (if b.testBit 1 then a1 else 0) ^^^
      (if b.testBit 2 then a2 else 0) ^^^ (if b.testBit 3 then a3 else 0) ^^^
      (if b.testBit 4 then a4 else 0) ^^^ (if b.testBit 5 then a5 else 0) ^^^
      (if b.testBit 6 then a6 else 0) ^^^ (if b.testBit 7 then a7 else 0)
    mf == gm)
private theorem mulFast_eq_gfMul_s0 : allPow2 4 0 checkMulEqRow = true := by decide
private theorem mulFast_eq_gfMul_s1 : allPow2 4 16 checkMulEqRow = true := by decide
private theorem mulFast_eq_gfMul_s2 : allPow2 4 32 checkMulEqRow = true := by decide
private theorem mulFast_eq_gfMul_s3 : allPow2 4 48 checkMulEqRow = true := by decide
private theorem mulFast_eq_gfMul_s4 : allPow2 4 64 checkMulEqRow = true := by decide
private theorem mulFast_eq_gfMul_s5 : allPow2 4 80 checkMulEqRow = true := by decide
private theorem mulFast_eq_gfMul_s6 : allPow2 4 96 checkMulEqRow = true := by decide
private theorem mulFast_eq_gfMul_s7 : allPow2 4 112 checkMulEqRow = true := by decide
private theorem mulFast_eq_gfMul_s8 : allPow2 4 128 checkMulEqRow = true := by decide
private theorem mulFast_eq_gfMul_s9 : allPow2 4 144 checkMulEqRow = true := by decide
private theorem mulFast_eq_gfMul_s10 : allPow2 4 160 checkMulEqRow = true := by decide
private theorem mulFast_eq_gfMul_s11 : allPow2 4 176 checkMulEqRow = true := by decide
private theorem mulFast_eq_gfMul_s12 : allPow2 4 192 checkMulEqRow = true := by decide
private theorem mulFast_eq_gfMul_s13 : allPow2 4 208 checkMulEqRow = true := by decide
private theorem mulFast_eq_gfMul_s14 : allPow2 4 224 checkMulEqRow = true := by decide
private theorem mulFast_eq_gfMul_s15 : allPow2 4 240 checkMulEqRow = true := by decide
private theorem mulFast_eq_gfMul_q0 : allPow2 5 0 checkMulEqRow = true := allPow2_join mulFast_eq_gfMul_s0 mulFast_eq_gfMul_s1
private theorem mulFast_eq_gfMul_q1 : allPow2 5 32 checkMulEqRow = true := allPow2_join mulFast_eq_gfMul_s2 mulFast_eq_gfMul_s3
private theorem mulFast_eq_gfMul_q2 : allPow2 5 64 checkMulEqRow = true := allPow2_join mulFast_eq_gfMul_s4 mulFast_eq_gfMul_s5
private theorem mulFast_eq_gfMul_q3 : allPow2 5 96 checkMulEqRow = true := allPow2_join mulFast_eq_gfMul_s6 mulFast_eq_gfMul_s7
private theorem mulFast_eq_gfMul_q4 : allPow2 5 128 checkMulEqRow = true := allPow2_join mulFast_eq_gfMul_s8 mulFast_eq_gfMul_s9
private theorem mulFast_eq_gfMul_q5 : allPow2 5 160 checkMulEqRow = true := allPow2_join mulFast_eq_gfMul_s10 mulFast_eq_gfMul_s11
private theorem mulFast_eq_gfMul_q6 : allPow2 5 192 checkMulEqRow = true := allPow2_join mulFast_eq_gfMul_s12 mulFast_eq_gfMul_s13
private theorem mulFast_eq_gfMul_q7 : allPow2 5 224 checkMulEqRow = true := allPow2_join mulFast_eq_gfMul_s14 mulFast_eq_gfMul_s15
private theorem mulFast_eq_gfMul_r0 : allPow2 6 0 checkMulEqRow = true := allPow2_join mulFast_eq_gfMul_q0 mulFast_eq_gfMul_q1
private theorem mulFast_eq_gfMul_r1 : allPow2 6 64 checkMulEqRow = true := allPow2_join mulFast_eq_gfMul_q2 mulFast_eq_gfMul_q3
private theorem mulFast_eq_gfMul_r2 : allPow2 6 128 checkMulEqRow = true := allPow2_join mulFast_eq_gfMul_q4 mulFast_eq_gfMul_q5
private theorem mulFast_eq_gfMul_r3 : allPow2 6 192 checkMulEqRow = true := allPow2_join mulFast_eq_gfMul_q6 mulFast_eq_gfMul_q7
private theorem mulFast_eq_gfMul_lo : allPow2 7 0 checkMulEqRow = true := allPow2_join mulFast_eq_gfMul_r0 mulFast_eq_gfMul_r1
private theorem mulFast_eq_gfMul_hi : allPow2 7 128 checkMulEqRow = true := allPow2_join mulFast_eq_gfMul_r2 mulFast_eq_gfMul_r3
theorem mulFast_eq_gfMul_all : allPow2 8 0 checkMulEqRow = true := allPow2_join mulFast_eq_gfMul_lo mulFast_eq_gfMul_hi

theorem mulFast_eq_gfMul (a b : Nat) (ha : a < 256) (hb : b < 256) :
    mulFast a b = gfMul a b := by
  have h := all256_spec _ mulFast_eq_gfMul_all a ha
  unfold checkMulEqRow at h; simp only [strict_eq] at h
  have h2 := all256_spec _ h b hb
  unfold mulFast gfMul; simp only [strict_eq]
  exact eq_of_beq h2

theorem mulFast_lt256 (a b : Nat) : mulFast a b < 256 := by
  unfold mulFast expAt; split; · omega
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem powFast_lt256 (a e : Nat) : powFast a e < 256 := by
  unfold powFast expAt; split; · omega
  split; · omega
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem expAt_lt256 (i : Nat) : expAt i < 256 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem tr4_lt256 (a : Nat) (ha : a < 256) : tr4 a < 256 := by
  unfold tr4; repeat first | apply xor_lt256 | exact ha | exact powFast_lt256 _ _

theorem mulFast_zero_left (b : Nat) : mulFast 0 b = 0 := by simp [mulFast]
theorem mulFast_zero_right (a : Nat) : mulFast a 0 = 0 := by simp [mulFast]

theorem mulFast_comm (a b : Nat) : mulFast a b = mulFast b a := by
  unfold mulFast
  by_cases ha : a == 0
  · by_cases hb : b == 0 <;> simp [ha, hb]
  · by_cases hb : b == 0
    · simp [ha, hb]
    · simp [ha, hb, Nat.add_comm]

theorem mulFast_one_left (b : Nat) (hb : b < 256) : mulFast 1 b = b := by
  have h : allPow2 8 0 (fun x => mulFast 1 x == x) = true := by decide
  exact eq_of_beq (all256_spec _ h b hb)

theorem mulFast_one_right (a : Nat) (ha : a < 256) : mulFast a 1 = a := by
  rw [mulFast_comm]; exact mulFast_one_left a ha

theorem mulFast_nz (x y : Nat) (_hx : x < 256) (_hy : y < 256) (hxn : x ≠ 0) (hyn : y ≠ 0) :
    mulFast x y ≠ 0 := by
  have hexp : ∀ i, i < 255 → expAt i ≠ 0 := by
    intro i hi
    have hs := all256_spec _ gf_tables_sound i (by omega)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hs
    rcases hs.1.1.1.1.1 with hge | ⟨⟨⟨hnz, _⟩, _⟩, _⟩
    · omega
    · exact hnz
  have hmod : ∀ i, expAt (i % 255) = expAt i := fun i => by simp [expAt, Nat.mod_mod]
  unfold mulFast
  simp only [beq_false_of_ne hxn, beq_false_of_ne hyn, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [← hmod]; exact hexp _ (Nat.mod_lt _ (by omega))

theorem mulFast_assoc (a b c : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    mulFast (mulFast a b) c = mulFast a (mulFast b c) := by
  by_cases ha0 : a = 0
  · subst ha0; simp [mulFast]
  by_cases hb0 : b = 0
  · subst hb0; simp [mulFast]
  by_cases hc0 : c = 0
  · subst hc0; simp [mulFast]
  have hexp : ∀ i, i < 255 → expAt i ≠ 0 ∧ logAt (expAt i) = i := by
    intro i hi
    have hs := all256_spec _ gf_tables_sound i (by omega)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hs
    rcases hs.1.1.1.1.1 with hge | ⟨⟨⟨hnz, _⟩, hle⟩, _⟩
    · omega
    · exact ⟨hnz, hle⟩
  have hmod : ∀ i, expAt (i % 255) = expAt i := fun i => by simp [expAt, Nat.mod_mod]
  have h1 := hexp ((logAt a + logAt b) % 255) (Nat.mod_lt _ (by omega))
  have h2 := hexp ((logAt b + logAt c) % 255) (Nat.mod_lt _ (by omega))
  rw [hmod] at h1 h2
  simp only [mulFast, beq_false_of_ne ha0, beq_false_of_ne hb0, beq_false_of_ne hc0,
             beq_false_of_ne h1.1, beq_false_of_ne h2.1, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [h1.2, h2.2]; simp only [expAt]; congr 1
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod (logAt a), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

theorem mulFast_xor_right (a b c : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    mulFast a (b ^^^ c) = mulFast a b ^^^ mulFast a c := by
  rw [mulFast_eq_gfMul a (b ^^^ c) ha (xor_lt256 hb hc),
      mulFast_eq_gfMul a b ha hb, mulFast_eq_gfMul a c ha hc]
  unfold gfMul; simp only [strict_eq, Nat.testBit_xor]
  have bit_xor : ∀ (p q : Bool) (v : Nat),
      (if (xor p q) then v else 0) = (if p then v else 0) ^^^ (if q then v else 0) := by
    intro p q v; cases p <;> cases q <;> simp
  simp only [bit_xor]; ac_rfl

theorem mulFast_xor_left (a b c : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    mulFast (a ^^^ b) c = mulFast a c ^^^ mulFast b c := by
  rw [mulFast_comm, mulFast_xor_right c a b hc ha hb, mulFast_comm c a, mulFast_comm c b]

theorem powFast_zero (a : Nat) : powFast a 0 = 1 := rfl

theorem powFast_one (a : Nat) (ha : a < 256) : powFast a 1 = a := by
  have hs := all256_spec _ gf_tables_sound a ha
  simp only [Bool.and_eq_true, beq_iff_eq] at hs; exact hs.2

theorem powFast_add (a e1 e2 : Nat) (ha : a < 256) :
    powFast a (e1 + e2) = mulFast (powFast a e1) (powFast a e2) := by
  by_cases h1 : e1 = 0
  · subst h1; simp only [Nat.zero_add, powFast_zero]; exact (mulFast_one_left _ (powFast_lt256 _ _)).symm
  by_cases h2 : e2 = 0
  · subst h2; simp only [Nat.add_zero, powFast_zero]; exact (mulFast_one_right _ (powFast_lt256 _ _)).symm
  by_cases ha0 : a = 0
  · subst ha0; have h12 : e1 + e2 ≠ 0 := by omega
    simp [powFast, h1, h2, h12, mulFast]
  have hexp : ∀ i, i < 255 → expAt i ≠ 0 ∧ logAt (expAt i) = i := by
    intro i hi
    have hs := all256_spec _ gf_tables_sound i (by omega)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hs
    rcases hs.1.1.1.1.1 with hge | ⟨⟨⟨hnz, _⟩, hle⟩, _⟩
    · omega
    · exact ⟨hnz, hle⟩
  have hmod : ∀ i, expAt (i % 255) = expAt i := fun i => by simp [expAt, Nat.mod_mod]
  have r1 := hexp ((logAt a * e1) % 255) (Nat.mod_lt _ (by omega))
  have r2 := hexp ((logAt a * e2) % 255) (Nat.mod_lt _ (by omega))
  rw [hmod] at r1 r2
  simp only [powFast, mulFast, beq_false_of_ne (by omega : e1 + e2 ≠ 0),
             beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne ha0,
             beq_false_of_ne r1.1, beq_false_of_ne r2.1, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [r1.2, r2.2]; simp only [expAt]; congr 1
  rw [← Nat.add_mod, ← Nat.mul_add]

theorem powFast_mul (a e1 e2 : Nat) (ha : a < 256) :
    powFast (powFast a e1) e2 = powFast a (e1 * e2) := by
  induction e2 with
  | zero => simp [powFast]
  | succ k ih =>
    rw [Nat.mul_succ, powFast_add _ (e1 * k) e1 ha, ← ih,
        powFast_add _ k 1 (powFast_lt256 a e1), powFast_one _ (powFast_lt256 a e1)]

theorem powFast_mul_distrib (a b e : Nat) (ha : a < 256) (hb : b < 256) :
    powFast (mulFast a b) e = mulFast (powFast a e) (powFast b e) := by
  induction e with
  | zero => simp [powFast, mulFast_one_left]
  | succ k ih =>
    rw [powFast_add _ k 1 (mulFast_lt256 a b), powFast_one _ (mulFast_lt256 a b), ih,
        powFast_add _ k 1 ha, powFast_one _ ha, powFast_add _ k 1 hb, powFast_one _ hb]
    have ha' := powFast_lt256 a k; have hb' := powFast_lt256 b k
    rw [mulFast_assoc _ _ _ ha' hb' (mulFast_lt256 a b),
        ← mulFast_assoc _ _ _ hb' ha hb, mulFast_comm (powFast b k) a,
        mulFast_assoc _ _ _ ha hb' hb, ← mulFast_assoc _ _ _ ha' ha (mulFast_lt256 _ _)]

theorem powFast_sq_xor (a b : Nat) (ha : a < 256) (hb : b < 256) :
    powFast (a ^^^ b) 2 = powFast a 2 ^^^ powFast b 2 := by
  have h2 : ∀ x, x < 256 → powFast x 2 = mulFast x x := fun x hx => by
    rw [show (2 : Nat) = 1 + 1 from rfl, powFast_add x 1 1 hx, powFast_one x hx]
  rw [h2 _ (xor_lt256 ha hb), h2 a ha, h2 b hb,
      mulFast_xor_left a b (a ^^^ b) ha hb (xor_lt256 ha hb),
      mulFast_xor_right a a b ha ha hb, mulFast_xor_right b a b hb ha hb, mulFast_comm b a]
  have hc : ∀ x y z : Nat, (x ^^^ y) ^^^ (y ^^^ z) = x ^^^ z := fun x y z => by
    calc (x ^^^ y) ^^^ (y ^^^ z) = x ^^^ ((y ^^^ y) ^^^ z) := by ac_rfl
      _ = x ^^^ z := by rw [Nat.xor_self, Nat.zero_xor]
  exact hc _ _ _

theorem powFast_pow2_xor : ∀ k a b, a < 256 → b < 256 →
    powFast (a ^^^ b) (1 <<< k) = powFast a (1 <<< k) ^^^ powFast b (1 <<< k)
  | 0, a, b, ha, hb => by
    rw [show (1 <<< 0) = 1 from rfl, powFast_one _ (xor_lt256 ha hb), powFast_one _ ha, powFast_one _ hb]
  | k + 1, a, b, ha, hb => by
    have hsh : (1 <<< (k + 1)) = (1 <<< k) * 2 := by simp [Nat.shiftLeft_eq, Nat.pow_succ]
    rw [hsh, ← powFast_mul _ _ _ (xor_lt256 ha hb), powFast_pow2_xor k a b ha hb,
        powFast_sq_xor _ _ (powFast_lt256 a _) (powFast_lt256 b _),
        powFast_mul _ _ _ ha, powFast_mul _ _ _ hb]

def normExp (mod e : Nat) : Nat :=
  if e == 0 then 0 else ((e - 1) % mod) + 1

theorem powFast_normExp255 (a e : Nat) (ha : a < 256) :
    powFast a (normExp 255 e) = powFast a e := by
  unfold normExp
  by_cases he : e = 0
  · subst he; rfl
  have he' : (e == 0) = false := beq_false_of_ne he
  simp only [he', Bool.false_eq_true, ↓reduceIte]
  by_cases ha0 : a = 0
  · subst ha0; simp [powFast, he']
  simp only [powFast, he', beq_false_of_ne ha0, show ((e - 1) % 255 + 1 == 0) = false by simp,
             Bool.false_eq_true, ↓reduceIte, expAt]
  congr 1
  have hmod : ((e - 1) % 255 + 1) % 255 = e % 255 := by omega
  rw [Nat.mul_mod, hmod, ← Nat.mul_mod]

theorem tr2_xor (a b : Nat) (ha : a < 256) (hb : b < 256) :
    tr2 (a ^^^ b) = xor (tr2 a) (tr2 b) := by
  have htr : ∀ x, x < 256 → tr2 x = tr2Direct x := fun x hx => by
    have hs := all256_spec _ gf_tables_sound x hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hs; exact hs.1.1.1.2
  have hsq : ∀ x, x < 256 → mulFast x x = powFast x 2 := fun x hx => by
    rw [show (2 : Nat) = 1 + 1 from rfl, powFast_add x 1 1 hx, powFast_one x hx]
  have hdir : ∀ x, x < 256 → tr2Direct x =
      (((x ^^^ powFast x 2 ^^^ powFast x 4 ^^^ powFast x 8 ^^^
         powFast x 16 ^^^ powFast x 32 ^^^ powFast x 64 ^^^ powFast x 128) &&& 1) == 1) := by
    intro x hx; unfold tr2Direct
    simp only [strict_eq, hsq _ hx, hsq _ (powFast_lt256 _ _), powFast_mul _ _ _ hx]
  rw [htr _ (xor_lt256 ha hb), htr a ha, htr b hb, hdir _ (xor_lt256 ha hb), hdir a ha, hdir b hb]
  have hp : ∀ k, powFast (a ^^^ b) (1 <<< k) = powFast a (1 <<< k) ^^^ powFast b (1 <<< k) :=
    fun k => powFast_pow2_xor k a b ha hb
  have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3; have hp4 := hp 4
  have hp5 := hp 5; have hp6 := hp 6; have hp7 := hp 7
  simp only [show (1 <<< 1) = 2 from rfl, show (1 <<< 2) = 4 from rfl, show (1 <<< 3) = 8 from rfl,
             show (1 <<< 4) = 16 from rfl, show (1 <<< 5) = 32 from rfl, show (1 <<< 6) = 64 from rfl,
             show (1 <<< 7) = 128 from rfl] at hp1 hp2 hp3 hp4 hp5 hp6 hp7
  rw [hp1, hp2, hp3, hp4, hp5, hp6, hp7]
  let Sa := a ^^^ powFast a 2 ^^^ powFast a 4 ^^^ powFast a 8 ^^^
            powFast a 16 ^^^ powFast a 32 ^^^ powFast a 64 ^^^ powFast a 128
  let Sb := b ^^^ powFast b 2 ^^^ powFast b 4 ^^^ powFast b 8 ^^^
            powFast b 16 ^^^ powFast b 32 ^^^ powFast b 64 ^^^ powFast b 128
  have hre : ((a ^^^ b) ^^^ (powFast a 2 ^^^ powFast b 2) ^^^ (powFast a 4 ^^^ powFast b 4) ^^^
              (powFast a 8 ^^^ powFast b 8) ^^^ (powFast a 16 ^^^ powFast b 16) ^^^
              (powFast a 32 ^^^ powFast b 32) ^^^ (powFast a 64 ^^^ powFast b 64) ^^^
              (powFast a 128 ^^^ powFast b 128)) = Sa ^^^ Sb := by dsimp only [Sa, Sb]; ac_rfl
  rw [hre]
  have hbit : ∀ x y : Nat, (((x ^^^ y) &&& 1) == 1) = xor ((x &&& 1) == 1) ((y &&& 1) == 1) := fun x y => by
    have h1 : ∀ z : Nat, ((z &&& 1) == 1) = z.testBit 0 := fun z => by simp [Nat.testBit, Nat.and_one_is_mod]
    rw [h1, h1, h1, Nat.testBit_xor]
  exact hbit Sa Sb

theorem tr2_sq (a : Nat) (ha : a < 256) : tr2 (powFast a 2) = tr2 a := by
  have h : allPow2 8 0 (fun x => tr2 (powFast x 2) == tr2 x) = true := by decide
  exact eq_of_beq (all256_spec _ h a ha)

theorem tr2_pow2 : ∀ k a, a < 256 → tr2 (powFast a (1 <<< k)) = tr2 a
  | 0, a, ha => by rw [show (1 <<< 0) = 1 from rfl, powFast_one _ ha]
  | k + 1, a, ha => by
    have hsh : (1 <<< (k + 1)) = (1 <<< k) * 2 := by simp [Nat.shiftLeft_eq, Nat.pow_succ]
    rw [hsh, ← powFast_mul _ _ _ ha, tr2_sq _ (powFast_lt256 _ _), tr2_pow2 k a ha]

theorem tr2_f16_zero (x : Nat) (hx : isF16 x = true) : tr2 x = false := by
  have h : allPow2 8 0 (fun a => (!isF16 a) || (!tr2 a)) = true := by decide
  have hxlt : x < 256 := by simp only [isF16, Bool.and_eq_true, decide_eq_true_eq] at hx; exact hx.1
  have hr := all256_spec _ h x hxlt
  simp only [hx, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hr; exact hr

theorem tr4_xor (a b : Nat) (ha : a < 256) (hb : b < 256) :
    tr4 (a ^^^ b) = tr4 a ^^^ tr4 b := by
  unfold tr4
  have h4 : powFast (a ^^^ b) 4 = powFast a 4 ^^^ powFast b 4 := by
    simpa [show (1 <<< 2) = 4 from rfl] using powFast_pow2_xor 2 a b ha hb
  have h16 : powFast (a ^^^ b) 16 = powFast a 16 ^^^ powFast b 16 := by
    simpa [show (1 <<< 4) = 16 from rfl] using powFast_pow2_xor 4 a b ha hb
  have h64 : powFast (a ^^^ b) 64 = powFast a 64 ^^^ powFast b 64 := by
    simpa [show (1 <<< 6) = 64 from rfl] using powFast_pow2_xor 6 a b ha hb
  rw [h4, h16, h64]; ac_rfl

theorem tr4_pow4 (a : Nat) (ha : a < 256) : tr4 (powFast a 4) = tr4 a := by
  have h : allPow2 8 0 (fun x => tr4 (powFast x 4) == tr4 x) = true := by decide
  exact eq_of_beq (all256_spec _ h a ha)

theorem tr4_pow16 (a : Nat) (ha : a < 256) : tr4 (powFast a 16) = tr4 a := by
  rw [show (16 : Nat) = 4 * 4 from rfl, ← powFast_mul a 4 4 ha, tr4_pow4 _ (powFast_lt256 _ _), tr4_pow4 a ha]

theorem tr4_pow64 (a : Nat) (ha : a < 256) : tr4 (powFast a 64) = tr4 a := by
  rw [show (64 : Nat) = 16 * 4 from rfl, ← powFast_mul a 16 4 ha, tr4_pow4 _ (powFast_lt256 _ _), tr4_pow16 a ha]

theorem tr4_f16_zero (x : Nat) (hx : isF16 x = true) : tr4 x = 0 := by
  have h : allPow2 8 0 (fun a => (!isF16 a) || (tr4 a == 0)) = true := by decide
  have hxlt : x < 256 := by simp only [isF16, Bool.and_eq_true, decide_eq_true_eq] at hx; exact hx.1
  have hr := all256_spec _ h x hxlt
  simp only [hx, Bool.not_true, Bool.false_or, beq_iff_eq] at hr; exact hr

theorem tr4_f4_mul (c x : Nat) (hc : c = 1 ∨ c = 214 ∨ c = 215) (hx : x < 256) :
    tr4 (mulFast c x) = mulFast c (tr4 x) := by
  have hclt : c < 256 := by rcases hc with rfl | rfl | rfl <;> omega
  have hc4 : powFast c 4 = c := by rcases hc with rfl | rfl | rfl <;> decide
  have hc16 : powFast c 16 = c := by rcases hc with rfl | rfl | rfl <;> decide
  have hc64 : powFast c 64 = c := by rcases hc with rfl | rfl | rfl <;> decide
  unfold tr4
  rw [powFast_mul_distrib c x 4 hclt hx, powFast_mul_distrib c x 16 hclt hx,
      powFast_mul_distrib c x 64 hclt hx, hc4, hc16, hc64]
  repeat rw [mulFast_xor_right c _ _ hclt (by repeat first | apply xor_lt256 | exact hx | exact powFast_lt256 _ _) (by repeat first | apply xor_lt256 | exact hx | exact powFast_lt256 _ _)]

theorem tr4_sq_eq_zero (x : Nat) (hx : x < 256) : (tr4 (powFast x 2) == 0) = (tr4 x == 0) := by
  have h : allPow2 8 0 (fun a => (tr4 (powFast a 2) == 0) == (tr4 a == 0)) = true := by decide
  exact eq_of_beq (all256_spec _ h x hx)

@[inline] def tr4_2 (y : Nat) : Bool := ((y ^^^ powFast y 2) &&& 1) == 1

theorem tr2_eq_tr4_2_tr4 (x : Nat) (hx : x < 256) : tr2 x = tr4_2 (tr4 x) := by
  have h : allPow2 8 0 (fun a => tr2 a == tr4_2 (tr4 a)) = true := by decide
  exact eq_of_beq (all256_spec _ h x hx)

theorem expAt_mul (i j : Nat) : mulFast (expAt i) (expAt j) = expAt (i + j) := by
  have hexp : ∀ t, t < 255 → expAt t ≠ 0 ∧ logAt (expAt t) = t := by
    intro t ht
    have hs := all256_spec _ gf_tables_sound t (by omega)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hs
    rcases hs.1.1.1.1.1 with hge | ⟨⟨⟨hnz, _⟩, hle⟩, _⟩
    · omega
    · exact ⟨hnz, hle⟩
  have hmod : ∀ t, expAt (t % 255) = expAt t := fun t => by simp [expAt, Nat.mod_mod]
  have hi := hexp (i % 255) (Nat.mod_lt _ (by omega))
  have hj := hexp (j % 255) (Nat.mod_lt _ (by omega))
  rw [hmod] at hi hj
  simp only [mulFast, beq_false_of_ne hi.1, beq_false_of_ne hj.1, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [hi.2, hj.2]; simp only [expAt]; congr 1; rw [← Nat.add_mod]

theorem powFast_expAt (i e : Nat) : powFast (expAt i) e = expAt (i * e) := by
  induction e with
  | zero => simp [powFast, expAt]; decide
  | succ k ih =>
    rw [powFast_add _ k 1 (expAt_lt256 i), powFast_one _ (expAt_lt256 i), ih, expAt_mul, Nat.mul_succ]


def Q60 (a0 a1 a2 a3 a4 a5 a6 a7 u : Nat) : Nat :=
  (mulFast a0 (powFast u 24) ^^^ mulFast (powFast a0 4) (powFast u 33)) ^^^
  (mulFast a1 (powFast u 6) ^^^ mulFast (powFast a1 16) (powFast u 36)) ^^^
  (mulFast a2 (powFast u 48) ^^^ mulFast (powFast a2 4) (powFast u 129)) ^^^
  (mulFast a3 (powFast u 96) ^^^ mulFast (powFast a3 4) (powFast u 66)) ^^^
  (mulFast a4 (powFast u 72)) ^^^
  (mulFast a5 (powFast u 9) ^^^ mulFast (powFast a5 64) (powFast u 18)) ^^^
  (mulFast a6 (powFast u 12) ^^^ mulFast (powFast a6 16) (powFast u 132)) ^^^
  (mulFast a7 (powFast u 3) ^^^ mulFast (powFast a7 64) (powFast u 144))

def PH60 (a0 a1 a2 a3 a4 a5 a6 a7 u : Nat) : Nat :=
  powFast u 21 ^^^ Q60 a0 a1 a2 a3 a4 a5 a6 a7 u

def QG (a3 a4 u : Nat) : Nat :=
  mulFast a3 (powFast u 96) ^^^ mulFast (powFast a3 4) (powFast u 66) ^^^ mulFast a4 (powFast u 72)

def LG (a3 a4 u : Nat) : Nat :=
  mulFast (powFast a3 128) (powFast u 16) ^^^ mulFast (powFast a4 128) (powFast u 4) ^^^ mulFast (powFast a3 2) u

def LGStar (a3 a4 b : Nat) : Nat :=
  mulFast (powFast b 16) (powFast a3 8) ^^^ mulFast (powFast b 64) (powFast a4 32) ^^^ mulFast b (powFast a3 2)

def c85G (a3 a4 : Nat) : Nat :=
  1 ^^^ powFast a3 34 ^^^ powFast a3 136 ^^^ powFast a4 10

def C3 (a0 a1 a2 a3 _a5 a6 a7 b : Nat) : Nat :=
  mulFast a7 b ^^^
  mulFast (powFast a2 8) (powFast b 2) ^^^
  mulFast (powFast a3 8) (powFast b 8) ^^^
  mulFast (powFast a2 16) (powFast b 16) ^^^
  mulFast (powFast a0 32) (powFast b 32) ^^^
  mulFast (powFast a6 64) (powFast b 64) ^^^
  mulFast (powFast a1 128) (powFast b 128)

def C9 (a0 a1 a3 a4 a5 a6 a7 b : Nat) : Nat :=
  mulFast a5 b ^^^
  mulFast (powFast a6 32) (powFast b 2) ^^^
  mulFast (powFast a3 16) (powFast b 4) ^^^
  mulFast (powFast a0 32) (powFast b 8) ^^^
  mulFast (powFast a7 4) (powFast b 16) ^^^
  mulFast (powFast a4 32) (powFast b 32) ^^^
  mulFast (powFast a1 4) (powFast b 64) ^^^
  mulFast (powFast a5 32) (powFast b 128)

@[inline] def zlamRes (c3 c9 : Nat) : Nat :=
  c3 ^^^ powFast c3 128 ^^^ c9 ^^^ powFast c9 32

@[inline] def mu85 (k : Nat) : Nat := expAt (3 * k)

theorem mu85_lt256 (k : Nat) : mu85 k < 256 := expAt_lt256 _

def wt85_PH (a0 a1 a2 a3 a4 a5 a6 a7 b : Nat) : Nat :=
  sumFin 85 (fun j => if tr2 (mulFast b (PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 j))) then 1 else 0)

def wtH_PH (a0 a1 a2 a3 a4 a5 a6 a7 b : Nat) : Nat :=
  sumFin 85 (fun j =>
    let u := mu85 j
    if isTr4Zero (mulFast (LGStar a3 a4 b) u) && tr2 (mulFast b (PH60 a0 a1 a2 a3 a4 a5 a6 a7 u)) then 1 else 0)

def wt85_c3c9 (c c3 c9 : Nat) : Nat :=
  sumFin 85 (fun j =>
    let u := mu85 j
    if tr2 (mulFast c (powFast u 21) ^^^ mulFast c3 (powFast u 3) ^^^ mulFast c9 (powFast u 9)) then 1 else 0)

def wtH_c3c9 (c c3 c9 a : Nat) : Nat :=
  sumFin 85 (fun j =>
    let u := mu85 j
    if isTr4Zero (mulFast a u) && tr2 (mulFast c (powFast u 21) ^^^ mulFast c3 (powFast u 3) ^^^ mulFast c9 (powFast u 9)) then 1 else 0)

def isZlam (a0 a1 a2 a3 a4 a5 a6 a7 c k : Nat) : Bool :=
  let u := mu85 k
  PH60 a0 a1 a2 a3 a4 a5 a6 a7 u == mulFast c (LG a3 a4 u)

def zlamCount (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  sumFin 85 (fun k =>
    (if isZlam a0 a1 a2 a3 a4 a5 a6 a7 1 k then 1 else 0) +
    (if isZlam a0 a1 a2 a3 a4 a5 a6 a7 214 k then 1 else 0) +
    (if isZlam a0 a1 a2 a3 a4 a5 a6 a7 215 k then 1 else 0))

theorem Q60_lt256 (a0 a1 a2 a3 a4 a5 a6 a7 u : Nat) : Q60 a0 a1 a2 a3 a4 a5 a6 a7 u < 256 := by
  unfold Q60; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _

theorem PH60_lt256 (a0 a1 a2 a3 a4 a5 a6 a7 u : Nat) : PH60 a0 a1 a2 a3 a4 a5 a6 a7 u < 256 :=
  xor_lt256 (powFast_lt256 _ _) (Q60_lt256 _ _ _ _ _ _ _ _ _)

theorem QG_lt256 (a3 a4 u : Nat) : QG a3 a4 u < 256 := by
  unfold QG; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _

theorem LG_lt256 (a3 a4 u : Nat) : LG a3 a4 u < 256 := by
  unfold LG; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _

theorem LGStar_lt256 (a3 a4 b : Nat) : LGStar a3 a4 b < 256 := by
  unfold LGStar; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _

theorem C3_lt256 (a0 a1 a2 a3 a5 a6 a7 b : Nat) : C3 a0 a1 a2 a3 a5 a6 a7 b < 256 := by
  unfold C3; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _

theorem C9_lt256 (a0 a1 a3 a4 a5 a6 a7 b : Nat) : C9 a0 a1 a3 a4 a5 a6 a7 b < 256 := by
  unfold C9; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _

theorem zlamRes_lt256 (c3 c9 : Nat) (h3 : c3 < 256) (h9 : c9 < 256) : zlamRes c3 c9 < 256 := by
  unfold zlamRes; repeat first | apply xor_lt256 | exact h3 | exact h9 | exact powFast_lt256 _ _

theorem isF16_lt256 {a : Nat} (h : isF16 a = true) : a < 256 := by
  simp only [isF16, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

theorem isF16_pow16 {a : Nat} (h : isF16 a = true) : powFast a 16 = a := by
  simp only [isF16, Bool.and_eq_true, beq_iff_eq] at h; exact h.2

/-- BREAKTHROUGH #1A: Exact `L_G` Factorization across ALL `4,096` `(a3, a4)` and ALL `u ∈ GF(2^8)`:
    `Q_G(a3, a4, u) = u^64 * L_G(a3, a4, u)^2`! -/

private def listCheckPerm : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, ys => ys.contains x && listCheckPerm xs (ys.erase x)
  | _, _ => false

private theorem listCheckPerm_sum (f : Nat → Nat) :
    ∀ (l1 l2 : List Nat), listCheckPerm l1 l2 = true →
    (l1.foldl (fun acc x => acc + f x) 0) = (l2.foldl (fun acc x => acc + f x) 0) := by
  have hfl_add : ∀ (l : List Nat) (a : Nat), l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
    intro l; induction l with
    | nil => intro a; simp
    | cons x xs ih => intro a; simp only [List.foldl_cons]; rw [ih (a + f x), ih (0 + f x)]; omega
  have her : ∀ (x : Nat) (ys : List Nat), ys.contains x = true →
      ys.foldl (fun acc z => acc + f z) 0 = f x + (ys.erase x).foldl (fun acc z => acc + f z) 0 := by
    intro x ys; induction ys with
    | nil => intro h; simp at h
    | cons y ys ihy =>
      intro h
      by_cases hxy : y = x
      · subst hxy; simp only [List.erase, beq_self_eq_true, List.foldl_cons, Nat.zero_add]; rw [hfl_add ys (f y)]
      · have hmem : ys.contains x = true := by simp only [List.contains, List.elem_cons, beq_false_of_ne (Ne.symm hxy), Bool.false_or] at h; exact h
        simp only [List.erase, beq_false_of_ne hxy, List.foldl_cons, Nat.zero_add]
        rw [hfl_add ys (f y), hfl_add (ys.erase x) (f y), ihy hmem]; omega
  intro l1; induction l1 with
  | nil => intro l2 h; cases l2 with | nil => rfl | cons _ _ => simp [listCheckPerm] at h
  | cons x xs ih =>
    intro l2 h; simp only [listCheckPerm, Bool.and_eq_true] at h
    simp only [List.foldl_cons, Nat.zero_add]
    rw [hfl_add xs (f x), ih (l2.erase x) h.2, ← her x l2 h.1]

private theorem sumFin_perm (n : Nat) (g : Nat → Nat) (f : Nat → Nat)
    (hperm : listCheckPerm ((List.range n).map g) (List.range n) = true) :
    sumFin n (fun j => f (g j)) = sumFin n f := by
  have heq := listCheckPerm_sum f _ _ hperm
  have hfold_range : ∀ m (h : Nat → Nat), (List.range m).foldl (fun acc x => acc + h x) 0 = sumFin m h := by
    intro m h; induction m with | zero => rfl | succ m ih => rw [List.range_succ, List.foldl_append, ih]; simp [sumFin]
  have hfold_map : ∀ (l : List Nat), (l.map g).foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + f (g x)) 0 := by
    intro l
    have go : ∀ (l : List Nat) (a : Nat), (l.map g).foldl (fun acc x => acc + f x) a = l.foldl (fun acc x => acc + f (g x)) a := by
      intro l; induction l with | nil => intro _; rfl | cons x xs ih => intro a; simp only [List.map_cons, List.foldl_cons]; exact ih (a + f (g x))
    exact go l 0
  rw [hfold_map, hfold_range n (fun j => f (g j)), hfold_range n f] at heq; exact heq

private theorem sumFin85_double_mod (f : Nat → Nat) :
    sumFin 85 (fun j => f ((2 * j) % 85)) = sumFin 85 f :=
  sumFin_perm 85 (fun j => (2 * j) % 85) f (by decide)

private theorem isTr4Zero_eq (x : Nat) (hx : x < 256) : isTr4Zero x = (tr4 x == 0) := by
  have hs := all256_spec _ gf_tables_sound x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at hs; exact hs.1.1.2


theorem mu85_shift (j k e : Nat) :
    powFast (mu85 ((j + k) % 85)) e = mulFast (powFast (mu85 k) e) (powFast (mu85 j) e) := by
  unfold mu85
  rw [powFast_expAt, powFast_expAt, powFast_expAt, expAt_mul]
  simp only [expAt]; congr 1
  have hdiv : j + k = 85 * ((j + k) / 85) + (j + k) % 85 := (Nat.div_add_mod (j + k) 85).symm
  have h1 : 3 * (j + k) * e = 255 * (((j + k) / 85) * e) + 3 * ((j + k) % 85) * e := by
    calc 3 * (j + k) * e = 3 * (85 * ((j + k) / 85) + (j + k) % 85) * e := by rw [← hdiv]
      _ = (3 * (85 * ((j + k) / 85)) + 3 * ((j + k) % 85)) * e := by rw [Nat.mul_add]
      _ = 3 * (85 * ((j + k) / 85)) * e + 3 * ((j + k) % 85) * e := Nat.add_mul _ _ _
      _ = 255 * (((j + k) / 85) * e) + 3 * ((j + k) % 85) * e := by
        congr 1; have : 3 * (85 * ((j + k) / 85)) * e = (3 * 85) * (((j + k) / 85) * e) := by ac_rfl
        rw [this]
  have h2 : 3 * k * e + 3 * j * e = 3 * (j + k) * e := by rw [← Nat.add_mul, ← Nat.mul_add, Nat.add_comm k j]
  symm; rw [h2, h1, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]


private theorem mu85_pow_mod85 (k e1 e2 : Nat) (hm : e1 % 85 = e2 % 85) :
    powFast (mu85 k) e1 = powFast (mu85 k) e2 := by
  unfold mu85; rw [powFast_expAt, powFast_expAt]; simp only [expAt]; congr 1
  have h1 : 3 * k * e1 % 255 = (3 * k * (e1 % 85)) % 255 := by
    have hd := (Nat.div_add_mod e1 85).symm
    have : 3 * k * e1 = 255 * (k * (e1 / 85)) + 3 * k * (e1 % 85) := by
      calc 3 * k * e1 = 3 * k * (85 * (e1 / 85) + e1 % 85) := by rw [← hd]
        _ = 3 * k * (85 * (e1 / 85)) + 3 * k * (e1 % 85) := Nat.mul_add _ _ _
        _ = 255 * (k * (e1 / 85)) + 3 * k * (e1 % 85) := by
          congr 1; have : 3 * k * (85 * (e1 / 85)) = (3 * 85) * (k * (e1 / 85)) := by ac_rfl
          rw [this]
    rw [this, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  have h2 : 3 * k * e2 % 255 = (3 * k * (e2 % 85)) % 255 := by
    have hd := (Nat.div_add_mod e2 85).symm
    have : 3 * k * e2 = 255 * (k * (e2 / 85)) + 3 * k * (e2 % 85) := by
      calc 3 * k * e2 = 3 * k * (85 * (e2 / 85) + e2 % 85) := by rw [← hd]
        _ = 3 * k * (85 * (e2 / 85)) + 3 * k * (e2 % 85) := Nat.mul_add _ _ _
        _ = 255 * (k * (e2 / 85)) + 3 * k * (e2 % 85) := by
          congr 1; have : 3 * k * (85 * (e2 / 85)) = (3 * 85) * (k * (e2 / 85)) := by ac_rfl
          rw [this]
    rw [this, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  rw [h1, h2, hm]


private theorem mu85_double_pow (j e : Nat) :
    powFast (mu85 ((2 * j) % 85)) e = powFast (powFast (mu85 j) e) 2 := by
  unfold mu85; rw [powFast_expAt, powFast_expAt, powFast_expAt]; simp only [expAt]; congr 1
  have hdiv : 2 * j = 85 * ((2 * j) / 85) + (2 * j) % 85 := (Nat.div_add_mod (2 * j) 85).symm
  have h1 : 3 * (2 * j) * e = 255 * (((2 * j) / 85) * e) + 3 * ((2 * j) % 85) * e := by
    calc 3 * (2 * j) * e = 3 * (85 * ((2 * j) / 85) + (2 * j) % 85) * e := by rw [← hdiv]
      _ = (3 * (85 * ((2 * j) / 85)) + 3 * ((2 * j) % 85)) * e := by rw [Nat.mul_add]
      _ = 3 * (85 * ((2 * j) / 85)) * e + 3 * ((2 * j) % 85) * e := Nat.add_mul _ _ _
      _ = 255 * (((2 * j) / 85) * e) + 3 * ((2 * j) % 85) * e := by
        congr 1
        have : 3 * (85 * ((2 * j) / 85)) * e = (3 * 85) * (((2 * j) / 85) * e) := by ac_rfl
        rw [this]
  have h2 : 3 * j * e * 2 = 3 * (2 * j) * e := by ac_rfl
  symm; rw [h2, h1, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]


def F16_LIST : List Nat := [0, 1, 10, 11, 68, 69, 78, 79, 146, 147, 152, 153, 214, 215, 220, 221]

private theorem isF16_iff_mem_F16_LIST (a : Nat) : isF16 a = true ↔ a ∈ F16_LIST := by
  have hd : allPow2 8 0 (fun x => isF16 x == F16_LIST.contains x) = true := by decide
  have hmem_of_contains : ∀ (l : List Nat) x, l.contains x = true ↔ x ∈ l := by
    intro l x; induction l with
    | nil => simp
    | cons y ys ih =>
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [List.contains, List.elem_cons, beq_false_of_ne hxy, ih]
  constructor
  · intro h
    have heq := eq_of_beq (all256_spec _ hd a (isF16_lt256 h))
    exact (hmem_of_contains F16_LIST a).mp (by rw [← heq, h])
  · intro h
    have hlt : a < 256 := by
      have h1 : F16_LIST.all (fun x => x < 256) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp h1 a h)
    have heq := eq_of_beq (all256_spec _ hd a hlt)
    rw [heq]; exact (hmem_of_contains F16_LIST a).mpr h


private theorem sumNatPow2_nz_eq_l255 (f : Nat → Nat) :
    sumNatPow2 8 0 (fun b => if b == 0 then 0 else f b) =
    ((List.range 255).map (fun i => i + 1)).foldl (fun acc x => acc + f x) 0 := by
  have hpow_range : ∀ k base (g : Nat → Nat),
      sumNatPow2 k base g = (List.range (1 <<< k)).foldl (fun acc i => acc + g (base + i)) 0 := by
    intro k; induction k with
    | zero =>
      intro base g
      rw [show (1 <<< 0) = 1 from rfl, show List.range 1 = [0] from rfl]
      simp [sumNatPow2]
    | succ k ih =>
      intro base g
      have hsh : (1 <<< (k + 1)) = (1 <<< k) + (1 <<< k) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      have hfl_add : ∀ (l : List Nat) (h : Nat → Nat) (a : Nat),
          l.foldl (fun acc x => acc + h x) a = a + l.foldl (fun acc x => acc + h x) 0 := by
        intro l h; induction l with
        | nil => intro a; simp
        | cons x xs ihx => intro a; simp only [List.foldl_cons]; rw [ihx (a + h x), ihx (0 + h x)]; omega
      have hrange_add : ∀ a b, List.range (a + b) = List.range a ++ (List.range b).map (fun i => a + i) := by
        intro a b; induction b with
        | zero => simp
        | succ b ihb => rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append, List.map_singleton, ihb, List.append_assoc]
      have hfl_map : ∀ (l : List Nat) (h1 h2 : Nat → Nat) (a : Nat),
          (l.map h1).foldl (fun acc x => acc + h2 x) a = l.foldl (fun acc x => acc + h2 (h1 x)) a := by
        intro l h1 h2; induction l with
        | nil => intro _; rfl
        | cons x xs ihx => intro a; simp only [List.map_cons, List.foldl_cons]; exact ihx _
      simp only [sumNatPow2]; rw [hsh, hrange_add, List.foldl_append, hfl_add, hfl_map, ih base g, ih (base + (1 <<< k)) g]
      congr 1; apply congrArg (fun fn => (List.range (1 <<< k)).foldl fn 0)
      funext acc i; simp [Nat.add_assoc]
  rw [hpow_range 8 0]
  have hrange256 : List.range (1 <<< 8) = 0 :: (List.range 255).map (fun i => i + 1) := by
    have : ∀ n, List.range (n + 1) = 0 :: (List.range n).map (fun i => i + 1) := by
      intro n; induction n with
      | zero => rfl
      | succ n ihn => rw [List.range_succ (n + 1), List.range_succ n, List.map_append, List.map_singleton, ← List.cons_append, ← ihn, ← List.range_succ]
    exact this 255
  rw [hrange256, List.foldl_cons]; simp only [Nat.zero_add, beq_self_eq_true, ↓reduceIte]
  have hfl_eq : ∀ (l : List Nat) (a : Nat), (∀ x ∈ l, x ≠ 0) →
      l.foldl (fun acc i => acc + if i == 0 then 0 else f i) a = l.foldl (fun acc x => acc + f x) a := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro a hl; simp only [List.foldl_cons, beq_false_of_ne (hl x (List.Mem.head _)), Bool.false_eq_true, ↓reduceIte]
      exact ih _ (fun y hy => hl y (List.Mem.tail _ hy))
  exact hfl_eq _ 0 (fun x hx => by simp only [List.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩; omega)

private theorem sumNatPow2_nz_perm (σ : Nat → Nat) (f : Nat → Nat)
    (hr : ∀ b, 1 ≤ b → b < 256 → 1 ≤ σ b ∧ σ b < 256)
    (hinj : ∀ b1 b2, 1 ≤ b1 → b1 < 256 → 1 ≤ b2 → b2 < 256 → σ b1 = σ b2 → b1 = b2) :
    sumNatPow2 8 0 (fun b => if b == 0 then 0 else f (σ b)) =
    sumNatPow2 8 0 (fun b => if b == 0 then 0 else f b) := by
  rw [sumNatPow2_nz_eq_l255 (fun b => f (σ b)), sumNatPow2_nz_eq_l255 f]
  have hfl_map : ∀ (l : List Nat) (a : Nat),
      (l.map σ).foldl (fun acc x => acc + f x) a = l.foldl (fun acc x => acc + f (σ x)) a := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x xs ih => intro a; simp only [List.map_cons, List.foldl_cons]; exact ih _
  rw [← hfl_map]
  have hnodup_snoc : ∀ (l : List Nat) (x : Nat), l.Nodup → x ∉ l → (l ++ [x]).Nodup := by
    intro l x; induction l with
    | nil => intro _ _; exact List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
    | cons y ys ih =>
      intro hnd hnot
      have hyx : y ≠ x := fun heq => hnot (heq ▸ List.Mem.head _)
      have hnd_ys : ys.Nodup := (List.nodup_cons.mp hnd).2
      have hy_not_ys : y ∉ ys := (List.nodup_cons.mp hnd).1
      have hx_not_ys : x ∉ ys := fun h => hnot (List.Mem.tail _ h)
      rw [List.cons_append, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd_ys hx_not_ys⟩
      rcases List.mem_append.mp hm with h1 | h2
      · exact hy_not_ys h1
      · simp only [List.mem_singleton] at h2; exact hyx h2
  have hnodup_l255 : ((List.range 255).map (fun i => i + 1)).Nodup := by
    have go : ∀ n, ((List.range n).map (fun i => i + 1)).Nodup := by
      intro n; induction n with
      | zero => exact List.Pairwise.nil
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_singleton]
        apply hnodup_snoc _ _ ih
        intro hm; simp only [List.mem_map, List.mem_range] at hm
        rcases hm with ⟨i, hi, heq⟩; omega
    exact go 255
  have hmem_l255 : ∀ x, x ∈ ((List.range 255).map (fun i => i + 1)) ↔ 1 ≤ x ∧ x < 256 := by
    intro x; simp only [List.mem_map, List.mem_range]; constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
  have hperm_of_sub : ∀ (l1 l2 : List Nat), l1.Nodup → l2.Nodup → l1.length = l2.length →
      (∀ x ∈ l1, x ∈ l2) → listCheckPerm l1 l2 = true := by
    have hcont : ∀ (l : List Nat) x, x ∈ l → l.contains x = true := by
      intro l x; induction l with
      | nil => intro h; cases h
      | cons y ys ih =>
        intro h; rcases List.mem_cons.mp h with rfl | htl
        · simp
        · simp only [List.contains, List.elem_cons, ih htl]; cases x == y <;> rfl
    intro l1; induction l1 with
    | nil => intro l2 _ _ hlen _; cases l2 with | nil => rfl | cons _ _ => simp at hlen
    | cons x xs ih =>
      intro l2 hnd1 hnd2 hlen hsub
      simp only [listCheckPerm, Bool.and_eq_true]
      have hx_in : x ∈ l2 := hsub x (List.Mem.head _)
      refine ⟨hcont l2 x hx_in, ?_⟩
      have hx_not_xs : x ∉ xs := (List.nodup_cons.mp hnd1).1
      have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd1).2
      have hnd_er : (l2.erase x).Nodup := hnd2.erase x
      have hlen_er : xs.length = (l2.erase x).length := by
        rw [List.length_erase_of_mem hx_in]; simp at hlen; omega
      have hsub_er : ∀ y ∈ xs, y ∈ l2.erase x := by
        intro y hy
        have hne : y ≠ x := fun h => hx_not_xs (h ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr (hsub y (List.Mem.tail _ hy))
      exact ih (l2.erase x) hnd_xs hnd_er hlen_er hsub_er
  have hnd_map : (((List.range 255).map (fun i => i + 1)).map σ).Nodup := by
    have go : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, 1 ≤ x ∧ x < 256) → (l.map σ).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons x xs ih =>
        intro hnd hbd
        rw [List.map_cons, List.nodup_cons]
        have hx := hbd x (List.Mem.head _)
        refine ⟨?_, ih (List.nodup_cons.mp hnd).2 (fun y hy => hbd y (List.Mem.tail _ hy))⟩
        intro hmem; simp only [List.mem_map] at hmem
        rcases hmem with ⟨y, hy, heq⟩
        have hyb := hbd y (List.Mem.tail _ hy)
        have := hinj y x hyb.1 hyb.2 hx.1 hx.2 heq
        subst this; exact (List.nodup_cons.mp hnd).1 hy
    exact go _ hnodup_l255 (fun x hx => (hmem_l255 x).mp hx)
  have hsub : ∀ x ∈ (((List.range 255).map (fun i => i + 1)).map σ), x ∈ ((List.range 255).map (fun i => i + 1)) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hyb := (hmem_l255 y).mp hy
    exact (hmem_l255 (σ y)).mpr (hr y hyb.1 hyb.2)
  exact listCheckPerm_sum f _ _ (hperm_of_sub _ _ hnd_map hnodup_l255 (by simp) hsub)


def isZlamB (a0 a1 a2 a3 a4 a5 a6 a7 b : Nat) : Bool :=
  let k := (logAt b * 58) % 85
  let u := mu85 k
  let u64 := powFast u 64
  let c := if b == mulFast 1 u64 then 1 else if b == mulFast 214 u64 then 214 else 215
  isZlam a0 a1 a2 a3 a4 a5 a6 a7 c k

def cntN12 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  sumNatPow2 8 0 (fun b => if b == 0 then 0 else if wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b == 48 then 1 else 0)
def cntN40nz (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  sumNatPow2 8 0 (fun b => if b == 0 then 0 else if (wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b == 40) && !(isZlamB a0 a1 a2 a3 a4 a5 a6 a7 b) then 1 else 0)
def cntN32 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  sumNatPow2 8 0 (fun b => if b == 0 then 0 else if wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b == 32 then 1 else 0)
def cntNm2 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  sumNatPow2 8 0 (fun b => if b == 0 then 0 else if wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b == 56 then 1 else 0)
def cntZ0 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  sumNatPow2 8 0 (fun b => if b == 0 then 0 else if (wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b == 40) && isZlamB a0 a1 a2 a3 a4 a5 a6 a7 b then 1 else 0)
def cntNp2 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  sumNatPow2 8 0 (fun b => if b == 0 then 0 else if wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b == 24 then 1 else 0)

def cntM0 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  sumNatPow2 8 0 (fun b => if b == 0 then 0 else if wtH_PH a0 a1 a2 a3 a4 a5 a6 a7 b == 0 then 1 else 0)

@[inline] def T1 (x : Nat) : Nat := powFast x 4 ^^^ powFast x 16 ^^^ powFast x 64

structure Coeff60 where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat
  a6 : Nat
  a7 : Nat

def Coeff60.valid (c : Coeff60) : Prop :=
  c.a0 < 256 ∧ c.a1 < 256 ∧ c.a2 < 256 ∧ c.a3 < 256 ∧ isF16 c.a4 = true ∧ c.a5 < 256 ∧ c.a6 < 256 ∧ c.a7 < 256

def Coeff60.ph (c : Coeff60) (u : Nat) : Nat := PH60 c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 u
def Coeff60.wt85 (c : Coeff60) (b : Nat) : Nat := wt85_PH c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 b
def Coeff60.zlam (c : Coeff60) : Nat := zlamCount c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7

def scaleC (s : Nat) (c : Coeff60) : Coeff60 :=
  let u := mu85 (s % 85)
  ⟨mulFast c.a0 (powFast u 3), mulFast c.a1 (powFast u 240), mulFast c.a2 (powFast u 27),
   mulFast c.a3 (powFast u 75), mulFast c.a4 (powFast u 51), mulFast c.a5 (powFast u 243),
   mulFast c.a6 (powFast u 246), mulFast c.a7 (powFast u 237)⟩

def t1C (c : Coeff60) : Coeff60 :=
  let p4 := fun x => powFast x 4
  let p16 := fun x => powFast x 16
  let p64 := fun x => powFast x 64
  ⟨(p4 c.a0 ^^^ p64 c.a0) ^^^ (c.a1 ^^^ p16 c.a1 ^^^ p64 c.a1) ^^^ (c.a2 ^^^ p4 c.a2) ^^^
   (p4 c.a3 ^^^ p16 c.a3 ^^^ p64 c.a3) ^^^ (p4 c.a4 ^^^ c.a4) ^^^ (p16 c.a5 ^^^ p64 c.a5) ^^^
   (p4 c.a6 ^^^ p16 c.a6 ^^^ p64 c.a6) ^^^ (c.a7 ^^^ p16 c.a7 ^^^ p64 c.a7),
   (c.a0 ^^^ p4 c.a0 ^^^ p16 c.a0) ^^^ p16 c.a1 ^^^ (c.a2 ^^^ p4 c.a2 ^^^ p64 c.a2) ^^^
   tr4 c.a3 ^^^ p4 c.a4 ^^^ (c.a5 ^^^ p4 c.a5 ^^^ p16 c.a5) ^^^ (c.a6 ^^^ p16 c.a6) ^^^
   (p4 c.a7 ^^^ p16 c.a7 ^^^ p64 c.a7),
   1 ^^^ (c.a0 ^^^ p64 c.a0) ^^^ (c.a1 ^^^ p4 c.a1 ^^^ p64 c.a1) ^^^ (p4 c.a2 ^^^ p64 c.a2) ^^^
   p4 c.a3 ^^^ c.a4 ^^^ (c.a5 ^^^ p16 c.a5 ^^^ p64 c.a5) ^^^ (c.a6 ^^^ p16 c.a6 ^^^ p64 c.a6) ^^^
   (c.a7 ^^^ p64 c.a7),
   (c.a3 ^^^ p4 c.a3 ^^^ p64 c.a3) ^^^ (c.a4 ^^^ p4 c.a4),
   tr4 c.a3 ^^^ c.a4,
   (p4 c.a0 ^^^ p16 c.a0) ^^^ (c.a1 ^^^ p16 c.a1 ^^^ p64 c.a1) ^^^ (c.a2 ^^^ p4 c.a2 ^^^ p16 c.a2) ^^^
   (c.a3 ^^^ p16 c.a3 ^^^ p64 c.a3) ^^^ (c.a4 ^^^ p4 c.a4) ^^^ (p4 c.a5 ^^^ p64 c.a5) ^^^
   (p4 c.a6 ^^^ p16 c.a6 ^^^ p64 c.a6) ^^^ (c.a7 ^^^ p64 c.a7),
   1 ^^^ (p4 c.a0 ^^^ p16 c.a0 ^^^ p64 c.a0) ^^^ (c.a1 ^^^ p16 c.a1) ^^^ (c.a2 ^^^ p4 c.a2 ^^^ p16 c.a2) ^^^
   (c.a3 ^^^ p4 c.a3) ^^^ (p4 c.a5 ^^^ p16 c.a5 ^^^ p64 c.a5) ^^^ p16 c.a6 ^^^
   (c.a7 ^^^ p16 c.a7 ^^^ p64 c.a7),
   1 ^^^ (c.a0 ^^^ p4 c.a0 ^^^ p16 c.a0) ^^^ (p4 c.a1 ^^^ p16 c.a1 ^^^ p64 c.a1) ^^^ (c.a2 ^^^ p4 c.a2) ^^^
   c.a3 ^^^ c.a4 ^^^ (c.a5 ^^^ p4 c.a5) ^^^ (c.a6 ^^^ p4 c.a6 ^^^ p16 c.a6) ^^^ (p4 c.a7 ^^^ p64 c.a7)⟩

def frob2C (c : Coeff60) : Coeff60 :=
  ⟨sqFast c.a0, sqFast c.a1, sqFast c.a2, sqFast c.a3, sqFast c.a4, sqFast c.a5, sqFast c.a6, sqFast c.a7⟩


private theorem scaleC_valid (s : Nat) (c : Coeff60) (hc : c.valid) : (scaleC s c).valid := by
  rcases hc with ⟨_, _, _, _, h4, _, _, _⟩
  refine ⟨mulFast_lt256 _ _, mulFast_lt256 _ _, mulFast_lt256 _ _, mulFast_lt256 _ _, ?_, mulFast_lt256 _ _, mulFast_lt256 _ _, mulFast_lt256 _ _⟩
  have h51 : isF16 (powFast (mu85 (s % 85)) 51) = true := by
    simp only [isF16, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨powFast_lt256 _ _, ?_⟩
    rw [powFast_mul (mu85 (s % 85)) 51 16 (mu85_lt256 _), mu85_pow_mod85 (s % 85) (51 * 16) 51 (by decide)]
  simp only [isF16, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h4 h51 ⊢
  unfold scaleC; dsimp only
  refine ⟨mulFast_lt256 _ _, ?_⟩
  rw [powFast_mul_distrib _ _ 16 h4.1 h51.1, h4.2, h51.2]

private theorem scaleC_ph_and_lg (s : Nat) (c : Coeff60) (hc : c.valid) (u : Nat) (hu : u < 256) :
    let us := mu85 (s % 85)
    let uinv := powFast us 64
    (scaleC s c).ph u = mulFast uinv (c.ph (mulFast us u)) ∧
    LG (scaleC s c).a3 (scaleC s c).a4 u = mulFast uinv (LG c.a3 c.a4 (mulFast us u)) := by
  rcases hc with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have h4lt := isF16_lt256 h4
  dsimp only
  let us := mu85 (s % 85)
  have hus : us < 256 := expAt_lt256 _
  have huinv : powFast us 64 < 256 := powFast_lt256 _ _
  have hst : ∀ a e1 e_sc, a < 256 → (64 + e1) % 85 = e_sc % 85 →
      mulFast (mulFast a (powFast us e_sc)) (powFast u e1) =
      mulFast (powFast us 64) (mulFast a (powFast (mulFast us u) e1)) := by
    intro a e1 e_sc ha hm
    rw [powFast_mul_distrib us u e1 hus hu,
        ← mulFast_assoc (powFast us 64) a _ huinv ha (mulFast_lt256 _ _),
        mulFast_comm (powFast us 64) a,
        mulFast_assoc a (powFast us 64) _ ha huinv (mulFast_lt256 _ _),
        ← mulFast_assoc (powFast us 64) (powFast us e1) _ huinv (powFast_lt256 _ _) (powFast_lt256 _ _),
        ← powFast_add us 64 e1 hus, mu85_pow_mod85 (s % 85) (64 + e1) e_sc hm,
        ← mulFast_assoc a (powFast us e_sc) _ ha (powFast_lt256 _ _) (powFast_lt256 _ _)]
  have hst_sq : ∀ a sq e2 e_sc, a < 256 → (64 + e2) % 85 = (e_sc * sq) % 85 →
      mulFast (powFast (mulFast a (powFast us e_sc)) sq) (powFast u e2) =
      mulFast (powFast us 64) (mulFast (powFast a sq) (powFast (mulFast us u) e2)) := by
    intro a sq e2 e_sc ha hm
    rw [powFast_mul_distrib a (powFast us e_sc) sq ha (powFast_lt256 _ _),
        powFast_mul us e_sc sq hus,
        hst (powFast a sq) e2 (e_sc * sq) (powFast_lt256 _ _) hm]
  constructor
  · unfold Coeff60.ph PH60 Q60 scaleC; dsimp only
    repeat rw [mulFast_xor_right (powFast us 64) _ _ huinv (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact mulFast_lt256 _ _) (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact mulFast_lt256 _ _)]
    have h21 : powFast u 21 = mulFast (powFast us 64) (powFast (mulFast us u) 21) := by
      rw [powFast_mul_distrib us u 21 hus hu, ← mulFast_assoc _ _ _ huinv (powFast_lt256 _ _) (powFast_lt256 _ _),
          ← powFast_add us 64 21 hus, mu85_pow_mod85 (s % 85) (64 + 21) 0 (by decide), powFast_zero, mulFast_one_left _ (powFast_lt256 _ _)]
    rw [h21,
        hst c.a0 24 3 h0 (by decide), hst_sq c.a0 4 33 3 h0 (by decide),
        hst c.a1 6 240 h1 (by decide), hst_sq c.a1 16 36 240 h1 (by decide),
        hst c.a2 48 27 h2 (by decide), hst_sq c.a2 4 129 27 h2 (by decide),
        hst c.a3 96 75 h3 (by decide), hst_sq c.a3 4 66 75 h3 (by decide),
        hst c.a4 72 51 h4lt (by decide),
        hst c.a5 9 243 h5 (by decide), hst_sq c.a5 64 18 243 h5 (by decide),
        hst c.a6 12 246 h6 (by decide), hst_sq c.a6 16 132 246 h6 (by decide),
        hst c.a7 3 237 h7 (by decide), hst_sq c.a7 64 144 237 h7 (by decide)]
  · unfold LG scaleC; dsimp only
    repeat rw [mulFast_xor_right (powFast us 64) _ _ huinv (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _) (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _)]
    have h1 := hst_sq c.a3 128 16 75 h3 (by decide)
    have h2' := hst_sq c.a4 128 4 51 h4lt (by decide)
    have h3' := hst_sq c.a3 2 1 75 h3 (by decide)
    rw [powFast_one u hu, powFast_one (mulFast us u) (mulFast_lt256 _ _)] at h3'
    rw [h1, h2', h3']


private theorem T1_lt256 (x : Nat) : T1 x < 256 := by
  unfold T1; repeat first | apply xor_lt256 | exact powFast_lt256 _ _

private theorem T1_xor (x y : Nat) (hx : x < 256) (hy : y < 256) : T1 (x ^^^ y) = T1 x ^^^ T1 y := by
  unfold T1
  have h4 : powFast (x ^^^ y) 4 = powFast x 4 ^^^ powFast y 4 := by simpa [show (1 <<< 2) = 4 from rfl] using powFast_pow2_xor 2 x y hx hy
  have h16 : powFast (x ^^^ y) 16 = powFast x 16 ^^^ powFast y 16 := by simpa [show (1 <<< 4) = 16 from rfl] using powFast_pow2_xor 4 x y hx hy
  have h64 : powFast (x ^^^ y) 64 = powFast x 64 ^^^ powFast y 64 := by simpa [show (1 <<< 6) = 64 from rfl] using powFast_pow2_xor 6 x y hx hy
  rw [h4, h16, h64]; ac_rfl

private theorem T1_basic_props :
    allPow2 8 0 (fun x =>
      (T1 (T1 x) == x) &&
      ((T1 x == 0) == (x == 0)) &&
      (T1 (mulFast 214 x) == mulFast 214 (T1 x)) &&
      (T1 (mulFast 215 x) == mulFast 215 (T1 x))) = true := by
  decide

private theorem T1_self_adjoint (b y : Nat) (hb : b < 256) (hy : y < 256) :
    tr2 (mulFast b (T1 y)) = tr2 (mulFast (T1 b) y) := by
  unfold T1
  rw [mulFast_xor_right b _ _ hb (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (powFast_lt256 _ _),
      mulFast_xor_right b _ _ hb (powFast_lt256 _ _) (powFast_lt256 _ _),
      mulFast_xor_left _ _ y (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (powFast_lt256 _ _) hy,
      mulFast_xor_left _ _ y (powFast_lt256 _ _) (powFast_lt256 _ _) hy,
      tr2_xor _ _ (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (mulFast_lt256 _ _),
      tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _),
      tr2_xor _ _ (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (mulFast_lt256 _ _),
      tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)]
  have hsh : ∀ k r, (1 <<< k) * r % 255 = 1 →
      tr2 (mulFast b (powFast y r)) = tr2 (mulFast (powFast b (1 <<< k)) y) := by
    intro k r hkr
    rw [← tr2_pow2 k _ (mulFast_lt256 _ _), powFast_mul_distrib b _ _ hb (powFast_lt256 _ _),
        powFast_mul y r (1 <<< k) hy, ← powFast_normExp255 y (r * (1 <<< k)) hy]
    have hnorm : normExp 255 (r * (1 <<< k)) = 1 := by
      have hmul : r * (1 <<< k) = (1 <<< k) * r := Nat.mul_comm _ _
      have hnz : r * (1 <<< k) ≠ 0 := by intro h0; rw [hmul] at h0; rw [h0] at hkr; simp at hkr
      unfold normExp; simp only [beq_false_of_ne hnz, Bool.false_eq_true, ↓reduceIte]
      have h1 : (r * (1 <<< k)) % 255 = 1 := by rw [hmul]; exact hkr
      omega
    rw [hnorm, powFast_one y hy]
  rw [hsh 6 4 (by decide), hsh 4 16 (by decide), hsh 2 64 (by decide)]
  simp only [show (1 <<< 6) = 64 from rfl, show (1 <<< 4) = 16 from rfl, show (1 <<< 2) = 4 from rfl]
  ac_rfl

private theorem t1C_valid (c : Coeff60) (hc : c.valid) : (t1C c).valid := by
  rcases hc with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have h4lt := isF16_lt256 h4
  have hlt : ∀ x y, x < 256 → y < 256 → x ^^^ y < 256 := fun _ _ => xor_lt256
  refine ⟨by unfold t1C; dsimp only; repeat first | apply hlt | exact powFast_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | exact tr4_lt256 _ _,
          by unfold t1C; dsimp only; repeat first | apply hlt | exact powFast_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | exact tr4_lt256 _ _,
          by unfold t1C; dsimp only; repeat first | apply hlt | exact powFast_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | omega,
          by unfold t1C; dsimp only; repeat first | apply hlt | exact powFast_lt256 _ _ | exact h3 | exact h4lt,
          ?_,
          by unfold t1C; dsimp only; repeat first | apply hlt | exact powFast_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7,
          by unfold t1C; dsimp only; repeat first | apply hlt | exact powFast_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | omega,
          by unfold t1C; dsimp only; repeat first | apply hlt | exact powFast_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | omega⟩
  -- `isF16 (tr4 c.a3 ^^^ c.a4) = true`
  have htr4_f16 : isF16 (tr4 c.a3) = true := by
    have hd : allPow2 8 0 (fun x => isF16 (tr4 x)) = true := by decide
    exact all256_spec _ hd c.a3 h3
  simp only [isF16, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htr4_f16 h4 ⊢
  unfold t1C; dsimp only
  refine ⟨xor_lt256 htr4_f16.1 h4.1, ?_⟩
  have h16 := powFast_pow2_xor 4 (tr4 c.a3) c.a4 htr4_f16.1 h4.1
  simp only [show (1 <<< 4) = 16 from rfl] at h16
  rw [h16, htr4_f16.2, h4.2]

-- Verify `T1(PH60(c, T1(u))) = PH60(t1C c, u)` via 9 tiny 1-block basis identities (8 bits × 256 u each)!
private theorem t1_blk_base :
    allPow2 8 0 (fun u => T1 (powFast (T1 u) 21) == PH60 0 0 1 0 0 0 1 1 u) = true := by decide
private theorem t1_blk0 :
    allPow2 3 0 (fun b => let a := 1 <<< b; allPow2 8 0 (fun u =>
      T1 (Q60 a 0 0 0 0 0 0 0 (T1 u)) ==
      Q60 (powFast a 4 ^^^ powFast a 64) (a ^^^ powFast a 4 ^^^ powFast a 16) (a ^^^ powFast a 64) 0 0
          (powFast a 4 ^^^ powFast a 16) (powFast a 4 ^^^ powFast a 16 ^^^ powFast a 64) (a ^^^ powFast a 4 ^^^ powFast a 16) u)) = true := by decide
private theorem t1_blk1 :
    allPow2 3 0 (fun b => let a := 1 <<< b; allPow2 8 0 (fun u =>
      T1 (Q60 0 a 0 0 0 0 0 0 (T1 u)) ==
      Q60 (a ^^^ powFast a 16 ^^^ powFast a 64) (powFast a 16) (a ^^^ powFast a 4 ^^^ powFast a 64) 0 0
          (a ^^^ powFast a 16 ^^^ powFast a 64) (a ^^^ powFast a 16) (powFast a 4 ^^^ powFast a 16 ^^^ powFast a 64) u)) = true := by decide
private theorem t1_blk2 :
    allPow2 3 0 (fun b => let a := 1 <<< b; allPow2 8 0 (fun u =>
      T1 (Q60 0 0 a 0 0 0 0 0 (T1 u)) ==
      Q60 (a ^^^ powFast a 4) (a ^^^ powFast a 4 ^^^ powFast a 64) (powFast a 4 ^^^ powFast a 64) 0 0
          (a ^^^ powFast a 4 ^^^ powFast a 16) (a ^^^ powFast a 4 ^^^ powFast a 16) (a ^^^ powFast a 4) u)) = true := by decide
private theorem t1_blk3 :
    allPow2 3 0 (fun b => let a := 1 <<< b; allPow2 8 0 (fun u =>
      T1 (Q60 0 0 0 a 0 0 0 0 (T1 u)) ==
      Q60 (powFast a 4 ^^^ powFast a 16 ^^^ powFast a 64) (tr4 a) (powFast a 4)
          (a ^^^ powFast a 4 ^^^ powFast a 64) (tr4 a)
          (a ^^^ powFast a 16 ^^^ powFast a 64) (a ^^^ powFast a 4) a u)) = true := by decide
private def t1Blk4Check (a : Nat) : Bool :=
  allPow2 8 0 (fun u =>
    T1 (Q60 0 0 0 0 a 0 0 0 (T1 u)) ==
    Q60 (powFast a 4 ^^^ a) (powFast a 4) a (a ^^^ powFast a 4) a (a ^^^ powFast a 4) 0 a u)
private theorem t1_blk4_q0 : (F16_LIST.take 4).all t1Blk4Check = true := by decide
private theorem t1_blk4_q1 : ((F16_LIST.drop 4).take 4).all t1Blk4Check = true := by decide
private theorem t1_blk4_q2 : ((F16_LIST.drop 8).take 4).all t1Blk4Check = true := by decide
private theorem t1_blk4_q3 : (F16_LIST.drop 12).all t1Blk4Check = true := by decide
private theorem t1_blk4 :
    F16_LIST.all (fun a => allPow2 8 0 (fun u =>
      T1 (Q60 0 0 0 0 a 0 0 0 (T1 u)) ==
      Q60 (powFast a 4 ^^^ a) (powFast a 4) a (a ^^^ powFast a 4) a (a ^^^ powFast a 4) 0 a u)) = true := by
  change F16_LIST.all t1Blk4Check = true
  have hsp : F16_LIST = F16_LIST.take 4 ++ ((F16_LIST.drop 4).take 4 ++ ((F16_LIST.drop 8).take 4 ++ F16_LIST.drop 12)) := rfl
  rw [hsp, List.all_append, List.all_append, List.all_append, t1_blk4_q0, t1_blk4_q1, t1_blk4_q2, t1_blk4_q3]; rfl
private theorem t1_blk5 :
    allPow2 3 0 (fun b => let a := 1 <<< b; allPow2 8 0 (fun u =>
      T1 (Q60 0 0 0 0 0 a 0 0 (T1 u)) ==
      Q60 (powFast a 16 ^^^ powFast a 64) (a ^^^ powFast a 4 ^^^ powFast a 16) (a ^^^ powFast a 16 ^^^ powFast a 64) 0 0
          (powFast a 4 ^^^ powFast a 64) (powFast a 4 ^^^ powFast a 16 ^^^ powFast a 64) (a ^^^ powFast a 4) u)) = true := by decide
private theorem t1_blk6 :
    allPow2 3 0 (fun b => let a := 1 <<< b; allPow2 8 0 (fun u =>
      T1 (Q60 0 0 0 0 0 0 a 0 (T1 u)) ==
      Q60 (powFast a 4 ^^^ powFast a 16 ^^^ powFast a 64) (a ^^^ powFast a 16) (a ^^^ powFast a 16 ^^^ powFast a 64) 0 0
          (powFast a 4 ^^^ powFast a 16 ^^^ powFast a 64) (powFast a 16) (a ^^^ powFast a 4 ^^^ powFast a 16) u)) = true := by decide
private theorem t1_blk7 :
    allPow2 3 0 (fun b => let a := 1 <<< b; allPow2 8 0 (fun u =>
      T1 (Q60 0 0 0 0 0 0 0 a (T1 u)) ==
      Q60 (a ^^^ powFast a 16 ^^^ powFast a 64) (powFast a 4 ^^^ powFast a 16 ^^^ powFast a 64) (a ^^^ powFast a 64) 0 0
          (a ^^^ powFast a 64) (a ^^^ powFast a 16 ^^^ powFast a 64) (powFast a 4 ^^^ powFast a 64) u)) = true := by decide

private theorem t1_LG_basis :
    allPow2 3 0 (fun b => let a := 1 <<< b; allPow2 8 0 (fun u =>
      T1 (LG a 0 (T1 u)) == LG (a ^^^ powFast a 4 ^^^ powFast a 64) (tr4 a) u)) = true ∧
    F16_LIST.all (fun a => allPow2 8 0 (fun u =>
      T1 (LG 0 a (T1 u)) == LG (a ^^^ powFast a 4) a u)) = true := by decide

private theorem lin_lift_8 (f g : Nat → Nat)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hfx : ∀ x y, x < 256 → y < 256 → f (x ^^^ y) = f x ^^^ f y)
    (hgx : ∀ x y, x < 256 → y < 256 → g (x ^^^ y) = g x ^^^ g y)
    (hbas : ∀ b, b < 8 → f (1 <<< b) = g (1 <<< b)) :
    ∀ a, a < 256 → f a = g a := by
  intro a ha
  have hdecomp : a = (if a.testBit 0 then 1 <<< 0 else 0) ^^^ (if a.testBit 1 then 1 <<< 1 else 0) ^^^
                     (if a.testBit 2 then 1 <<< 2 else 0) ^^^ (if a.testBit 3 then 1 <<< 3 else 0) ^^^
                     (if a.testBit 4 then 1 <<< 4 else 0) ^^^ (if a.testBit 5 then 1 <<< 5 else 0) ^^^
                     (if a.testBit 6 then 1 <<< 6 else 0) ^^^ (if a.testBit 7 then 1 <<< 7 else 0) := by
    have hd : allPow2 8 0 (fun x => x ==
      ((if x.testBit 0 then 1 <<< 0 else 0) ^^^ (if x.testBit 1 then 1 <<< 1 else 0) ^^^
       (if x.testBit 2 then 1 <<< 2 else 0) ^^^ (if x.testBit 3 then 1 <<< 3 else 0) ^^^
       (if x.testBit 4 then 1 <<< 4 else 0) ^^^ (if x.testBit 5 then 1 <<< 5 else 0) ^^^
       (if x.testBit 6 then 1 <<< 6 else 0) ^^^ (if x.testBit 7 then 1 <<< 7 else 0))) = true := by decide
    exact eq_of_beq (all256_spec _ hd a ha)
  have hlt : ∀ (p : Bool) (b : Nat), b < 8 → (if p then 1 <<< b else 0) < 256 := fun p b hb => by
    cases p <;> simp; match b, hb with | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide
  have hb0 := hlt (a.testBit 0) 0 (by omega); have hb1 := hlt (a.testBit 1) 1 (by omega)
  have hb2 := hlt (a.testBit 2) 2 (by omega); have hb3 := hlt (a.testBit 3) 3 (by omega)
  have hb4 := hlt (a.testBit 4) 4 (by omega); have hb5 := hlt (a.testBit 5) 5 (by omega)
  have hb6 := hlt (a.testBit 6) 6 (by omega); have hb7 := hlt (a.testBit 7) 7 (by omega)
  have hbi : ∀ (p : Bool) (b : Nat), b < 8 → f (if p then 1 <<< b else 0) = g (if p then 1 <<< b else 0) := fun p b hb => by
    cases p; · simp [hf0, hg0]
    · simp [hbas b hb]
  rw [hdecomp]
  repeat rw [hfx _ _ (by repeat first | apply xor_lt256 | exact hb0 | exact hb1 | exact hb2 | exact hb3 | exact hb4 | exact hb5 | exact hb6 | exact hb7) (by repeat first | apply xor_lt256 | exact hb0 | exact hb1 | exact hb2 | exact hb3 | exact hb4 | exact hb5 | exact hb6 | exact hb7)]
  repeat rw [hgx _ _ (by repeat first | apply xor_lt256 | exact hb0 | exact hb1 | exact hb2 | exact hb3 | exact hb4 | exact hb5 | exact hb6 | exact hb7) (by repeat first | apply xor_lt256 | exact hb0 | exact hb1 | exact hb2 | exact hb3 | exact hb4 | exact hb5 | exact hb6 | exact hb7)]
  rw [hbi _ 0 (by omega), hbi _ 1 (by omega), hbi _ 2 (by omega), hbi _ 3 (by omega),
      hbi _ 4 (by omega), hbi _ 5 (by omega), hbi _ 6 (by omega), hbi _ 7 (by omega)]

private theorem Q60_xor (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 u : Nat)
    (ha0 : a0 < 256) (ha1 : a1 < 256) (ha2 : a2 < 256) (ha3 : a3 < 256)
    (ha4 : a4 < 256) (ha5 : a5 < 256) (ha6 : a6 < 256) (ha7 : a7 < 256)
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256) (hb3 : b3 < 256)
    (hb4 : b4 < 256) (hb5 : b5 < 256) (hb6 : b6 < 256) (hb7 : b7 < 256) :
    Q60 (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) (a4 ^^^ b4) (a5 ^^^ b5) (a6 ^^^ b6) (a7 ^^^ b7) u =
    Q60 a0 a1 a2 a3 a4 a5 a6 a7 u ^^^ Q60 b0 b1 b2 b3 b4 b5 b6 b7 u := by
  unfold Q60
  have hp4 : ∀ x y, x < 256 → y < 256 → powFast (x ^^^ y) 4 = powFast x 4 ^^^ powFast y 4 := fun x y hx hy => by
    simpa [show (1 <<< 2) = 4 from rfl] using powFast_pow2_xor 2 x y hx hy
  have hp16 : ∀ x y, x < 256 → y < 256 → powFast (x ^^^ y) 16 = powFast x 16 ^^^ powFast y 16 := fun x y hx hy => by
    simpa [show (1 <<< 4) = 16 from rfl] using powFast_pow2_xor 4 x y hx hy
  have hp64 : ∀ x y, x < 256 → y < 256 → powFast (x ^^^ y) 64 = powFast x 64 ^^^ powFast y 64 := fun x y hx hy => by
    simpa [show (1 <<< 6) = 64 from rfl] using powFast_pow2_xor 6 x y hx hy
  rw [hp4 a0 b0 ha0 hb0, hp16 a1 b1 ha1 hb1, hp4 a2 b2 ha2 hb2, hp4 a3 b3 ha3 hb3,
      hp64 a5 b5 ha5 hb5, hp16 a6 b6 ha6 hb6, hp64 a7 b7 ha7 hb7]
  repeat rw [mulFast_xor_left _ _ _ (by repeat first | exact ha0 | exact ha1 | exact ha2 | exact ha3 | exact ha4 | exact ha5 | exact ha6 | exact ha7 | exact powFast_lt256 _ _) (by repeat first | exact hb0 | exact hb1 | exact hb2 | exact hb3 | exact hb4 | exact hb5 | exact hb6 | exact hb7 | exact powFast_lt256 _ _) (powFast_lt256 _ _)]
  ac_rfl

private theorem Q60_zero (u : Nat) : Q60 0 0 0 0 0 0 0 0 u = 0 := by
  unfold Q60; simp [powFast, mulFast_zero_left]

private theorem LG_coeff_xor (a3 a4 b3 b4 u : Nat)
    (ha3 : a3 < 256) (ha4 : a4 < 256) (hb3 : b3 < 256) (hb4 : b4 < 256) (hu : u < 256) :
    LG (a3 ^^^ b3) (a4 ^^^ b4) u = LG a3 a4 u ^^^ LG b3 b4 u := by
  unfold LG
  have h128 : ∀ x y, x < 256 → y < 256 → powFast (x ^^^ y) 128 = powFast x 128 ^^^ powFast y 128 := fun x y hx hy => by
    simpa [show (1 <<< 7) = 128 from rfl] using powFast_pow2_xor 7 x y hx hy
  rw [h128 a3 b3 ha3 hb3, h128 a4 b4 ha4 hb4, powFast_sq_xor a3 b3 ha3 hb3,
      mulFast_xor_left _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
      mulFast_xor_left _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
      mulFast_xor_left _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) hu]
  ac_rfl

private theorem t1C_ph_and_lg (c : Coeff60) (hc : c.valid) (u : Nat) (hu : u < 256) :
    (t1C c).ph u = T1 (c.ph (T1 u)) ∧
    LG (t1C c).a3 (t1C c).a4 u = T1 (LG c.a3 c.a4 (T1 u)) := by
  rcases hc with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have h4lt := isF16_lt256 h4
  have hp4 : ∀ x y, x < 256 → y < 256 → powFast (x ^^^ y) 4 = powFast x 4 ^^^ powFast y 4 := fun x y hx hy => by
    simpa [show (1 <<< 2) = 4 from rfl] using powFast_pow2_xor 2 x y hx hy
  have hp16 : ∀ x y, x < 256 → y < 256 → powFast (x ^^^ y) 16 = powFast x 16 ^^^ powFast y 16 := fun x y hx hy => by
    simpa [show (1 <<< 4) = 16 from rfl] using powFast_pow2_xor 4 x y hx hy
  have hp64 : ∀ x y, x < 256 → y < 256 → powFast (x ^^^ y) 64 = powFast x 64 ^^^ powFast y 64 := fun x y hx hy => by
    simpa [show (1 <<< 6) = 64 from rfl] using powFast_pow2_xor 6 x y hx hy
  have hT1_0 : T1 0 = 0 := by decide
  have hb_base : T1 (powFast (T1 u) 21) = PH60 0 0 1 0 0 0 1 1 u := eq_of_beq (all256_spec _ t1_blk_base u hu)
  have hb0 : T1 (Q60 c.a0 0 0 0 0 0 0 0 (T1 u)) =
      Q60 (powFast c.a0 4 ^^^ powFast c.a0 64) (c.a0 ^^^ powFast c.a0 4 ^^^ powFast c.a0 16) (c.a0 ^^^ powFast c.a0 64) 0 0
          (powFast c.a0 4 ^^^ powFast c.a0 16) (powFast c.a0 4 ^^^ powFast c.a0 16 ^^^ powFast c.a0 64) (c.a0 ^^^ powFast c.a0 4 ^^^ powFast c.a0 16) u := by
    apply lin_lift_8 (fun a => T1 (Q60 a 0 0 0 0 0 0 0 (T1 u)))
      (fun a => Q60 (powFast a 4 ^^^ powFast a 64) (a ^^^ powFast a 4 ^^^ powFast a 16) (a ^^^ powFast a 64) 0 0
                    (powFast a 4 ^^^ powFast a 16) (powFast a 4 ^^^ powFast a 16 ^^^ powFast a 64) (a ^^^ powFast a 4 ^^^ powFast a 16) u)
      (by dsimp only; rw [Q60_zero, hT1_0]) (by simp [powFast, Q60_zero])
      (fun x y hx hy => by dsimp only; have := Q60_xor x 0 0 0 0 0 0 0 y 0 0 0 0 0 0 0 (T1 u) hx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hy (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega); simp only [Nat.xor_zero] at this; rw [this, T1_xor _ _ (Q60_lt256 _ _ _ _ _ _ _ _ _) (Q60_lt256 _ _ _ _ _ _ _ _ _)])
      (fun x y hx hy => by
        dsimp only; rw [hp4 x y hx hy, hp16 x y hx hy, hp64 x y hx hy]
        have := Q60_xor (powFast x 4 ^^^ powFast x 64) (x ^^^ powFast x 4 ^^^ powFast x 16) (x ^^^ powFast x 64) 0 0
                        (powFast x 4 ^^^ powFast x 16) (powFast x 4 ^^^ powFast x 16 ^^^ powFast x 64) (x ^^^ powFast x 4 ^^^ powFast x 16)
                        (powFast y 4 ^^^ powFast y 64) (y ^^^ powFast y 4 ^^^ powFast y 16) (y ^^^ powFast y 64) 0 0
                        (powFast y 4 ^^^ powFast y 16) (powFast y 4 ^^^ powFast y 16 ^^^ powFast y 64) (y ^^^ powFast y 4 ^^^ powFast y 16) u
                        (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (xor_lt256 (xor_lt256 hx (powFast_lt256 _ _)) (powFast_lt256 _ _))
                        (xor_lt256 hx (powFast_lt256 _ _)) (by omega) (by omega) (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _))
                        (xor_lt256 (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (powFast_lt256 _ _)) (xor_lt256 (xor_lt256 hx (powFast_lt256 _ _)) (powFast_lt256 _ _))
                        (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (xor_lt256 (xor_lt256 hy (powFast_lt256 _ _)) (powFast_lt256 _ _))
                        (xor_lt256 hy (powFast_lt256 _ _)) (by omega) (by omega) (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _))
                        (xor_lt256 (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (powFast_lt256 _ _)) (xor_lt256 (xor_lt256 hy (powFast_lt256 _ _)) (powFast_lt256 _ _))
        rw [← this]; congr 1 <;> ac_rfl)
      (fun b hb => eq_of_beq (all256_spec _ (allPow2_spec 3 0 _ t1_blk0 b (Nat.zero_le _) (by omega)) u hu)) c.a0 h0
  have hb1 : T1 (Q60 0 c.a1 0 0 0 0 0 0 (T1 u)) =
      Q60 (c.a1 ^^^ powFast c.a1 16 ^^^ powFast c.a1 64) (powFast c.a1 16) (c.a1 ^^^ powFast c.a1 4 ^^^ powFast c.a1 64) 0 0
          (c.a1 ^^^ powFast c.a1 16 ^^^ powFast c.a1 64) (c.a1 ^^^ powFast c.a1 16) (powFast c.a1 4 ^^^ powFast c.a1 16 ^^^ powFast c.a1 64) u := by
    apply lin_lift_8 (fun a => T1 (Q60 0 a 0 0 0 0 0 0 (T1 u)))
      (fun a => Q60 (a ^^^ powFast a 16 ^^^ powFast a 64) (powFast a 16) (a ^^^ powFast a 4 ^^^ powFast a 64) 0 0
                    (a ^^^ powFast a 16 ^^^ powFast a 64) (a ^^^ powFast a 16) (powFast a 4 ^^^ powFast a 16 ^^^ powFast a 64) u)
      (by dsimp only; rw [Q60_zero, hT1_0]) (by simp [powFast, Q60_zero])
      (fun x y hx hy => by dsimp only; have := Q60_xor 0 x 0 0 0 0 0 0 0 y 0 0 0 0 0 0 (T1 u) (by omega) hx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hy (by omega) (by omega) (by omega) (by omega) (by omega) (by omega); simp only [Nat.xor_zero] at this; rw [this, T1_xor _ _ (Q60_lt256 _ _ _ _ _ _ _ _ _) (Q60_lt256 _ _ _ _ _ _ _ _ _)])
      (fun x y hx hy => by
        dsimp only; rw [hp4 x y hx hy, hp16 x y hx hy, hp64 x y hx hy]
        have := Q60_xor (x ^^^ powFast x 16 ^^^ powFast x 64) (powFast x 16) (x ^^^ powFast x 4 ^^^ powFast x 64) 0 0
                        (x ^^^ powFast x 16 ^^^ powFast x 64) (x ^^^ powFast x 16) (powFast x 4 ^^^ powFast x 16 ^^^ powFast x 64)
                        (y ^^^ powFast y 16 ^^^ powFast y 64) (powFast y 16) (y ^^^ powFast y 4 ^^^ powFast y 64) 0 0
                        (y ^^^ powFast y 16 ^^^ powFast y 64) (y ^^^ powFast y 16) (powFast y 4 ^^^ powFast y 16 ^^^ powFast y 64) u
                        (xor_lt256 (xor_lt256 hx (powFast_lt256 _ _)) (powFast_lt256 _ _)) (powFast_lt256 _ _)
                        (xor_lt256 (xor_lt256 hx (powFast_lt256 _ _)) (powFast_lt256 _ _)) (by omega) (by omega)
                        (xor_lt256 (xor_lt256 hx (powFast_lt256 _ _)) (powFast_lt256 _ _)) (xor_lt256 hx (powFast_lt256 _ _))
                        (xor_lt256 (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (powFast_lt256 _ _))
                        (xor_lt256 (xor_lt256 hy (powFast_lt256 _ _)) (powFast_lt256 _ _)) (powFast_lt256 _ _)
                        (xor_lt256 (xor_lt256 hy (powFast_lt256 _ _)) (powFast_lt256 _ _)) (by omega) (by omega)
                        (xor_lt256 (xor_lt256 hy (powFast_lt256 _ _)) (powFast_lt256 _ _)) (xor_lt256 hy (powFast_lt256 _ _))
                        (xor_lt256 (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (powFast_lt256 _ _))
        rw [← this]; congr 1 <;> ac_rfl)
      (fun b hb => eq_of_beq (all256_spec _ (allPow2_spec 3 0 _ t1_blk1 b (Nat.zero_le _) (by omega)) u hu)) c.a1 h1
  have hb2 : T1 (Q60 0 0 c.a2 0 0 0 0 0 (T1 u)) =
      Q60 (c.a2 ^^^ powFast c.a2 4) (c.a2 ^^^ powFast c.a2 4 ^^^ powFast c.a2 64) (powFast c.a2 4 ^^^ powFast c.a2 64) 0 0
          (c.a2 ^^^ powFast c.a2 4 ^^^ powFast c.a2 16) (c.a2 ^^^ powFast c.a2 4 ^^^ powFast c.a2 16) (c.a2 ^^^ powFast c.a2 4) u := by
    apply lin_lift_8 (fun a => T1 (Q60 0 0 a 0 0 0 0 0 (T1 u)))
      (fun a => Q60 (a ^^^ powFast a 4) (a ^^^ powFast a 4 ^^^ powFast a 64) (powFast a 4 ^^^ powFast a 64) 0 0
                    (a ^^^ powFast a 4 ^^^ powFast a 16) (a ^^^ powFast a 4 ^^^ powFast a 16) (a ^^^ powFast a 4) u)
      (by dsimp only; rw [Q60_zero, hT1_0]) (by simp [powFast, Q60_zero])
      (fun x y hx hy => by dsimp only; have := Q60_xor 0 0 x 0 0 0 0 0 0 0 y 0 0 0 0 0 (T1 u) (by omega) (by omega) hx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hy (by omega) (by omega) (by omega) (by omega) (by omega); simp only [Nat.xor_zero] at this; rw [this, T1_xor _ _ (Q60_lt256 _ _ _ _ _ _ _ _ _) (Q60_lt256 _ _ _ _ _ _ _ _ _)])
      (fun x y hx hy => by
        dsimp only; rw [hp4 x y hx hy, hp16 x y hx hy, hp64 x y hx hy]
        have := Q60_xor (x ^^^ powFast x 4) (x ^^^ powFast x 4 ^^^ powFast x 64) (powFast x 4 ^^^ powFast x 64) 0 0
                        (x ^^^ powFast x 4 ^^^ powFast x 16) (x ^^^ powFast x 4 ^^^ powFast x 16) (x ^^^ powFast x 4)
                        (y ^^^ powFast y 4) (y ^^^ powFast y 4 ^^^ powFast y 64) (powFast y 4 ^^^ powFast y 64) 0 0
                        (y ^^^ powFast y 4 ^^^ powFast y 16) (y ^^^ powFast y 4 ^^^ powFast y 16) (y ^^^ powFast y 4) u
                        (xor_lt256 hx (powFast_lt256 _ _)) (xor_lt256 (xor_lt256 hx (powFast_lt256 _ _)) (powFast_lt256 _ _))
                        (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (by omega) (by omega)
                        (xor_lt256 (xor_lt256 hx (powFast_lt256 _ _)) (powFast_lt256 _ _)) (xor_lt256 (xor_lt256 hx (powFast_lt256 _ _)) (powFast_lt256 _ _))
                        (xor_lt256 hx (powFast_lt256 _ _))
                        (xor_lt256 hy (powFast_lt256 _ _)) (xor_lt256 (xor_lt256 hy (powFast_lt256 _ _)) (powFast_lt256 _ _))
                        (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (by omega) (by omega)
                        (xor_lt256 (xor_lt256 hy (powFast_lt256 _ _)) (powFast_lt256 _ _)) (xor_lt256 (xor_lt256 hy (powFast_lt256 _ _)) (powFast_lt256 _ _))
                        (xor_lt256 hy (powFast_lt256 _ _))
        rw [← this]; congr 1 <;> ac_rfl)
      (fun b hb => eq_of_beq (all256_spec _ (allPow2_spec 3 0 _ t1_blk2 b (Nat.zero_le _) (by omega)) u hu)) c.a2 h2
  have hb3 : T1 (Q60 0 0 0 c.a3 0 0 0 0 (T1 u)) =
      Q60 (powFast c.a3 4 ^^^ powFast c.a3 16 ^^^ powFast c.a3 64) (tr4 c.a3) (powFast c.a3 4)
          (c.a3 ^^^ powFast c.a3 4 ^^^ powFast c.a3 64) (tr4 c.a3)
          (c.a3 ^^^ powFast c.a3 16 ^^^ powFast c.a3 64) (c.a3 ^^^ powFast c.a3 4) c.a3 u := by
    apply lin_lift_8 (fun a => T1 (Q60 0 0 0 a 0 0 0 0 (T1 u)))
      (fun a => Q60 (powFast a 4 ^^^ powFast a 16 ^^^ powFast a 64) (tr4 a) (powFast a 4)
                    (a ^^^ powFast a 4 ^^^ powFast a 64) (tr4 a)
                    (a ^^^ powFast a 16 ^^^ powFast a 64) (a ^^^ powFast a 4) a u)
      (by dsimp only; rw [Q60_zero, hT1_0]) (by simp [powFast, tr4, Q60_zero])
      (fun x y hx hy => by dsimp only; have := Q60_xor 0 0 0 x 0 0 0 0 0 0 0 y 0 0 0 0 (T1 u) (by omega) (by omega) (by omega) hx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hy (by omega) (by omega) (by omega) (by omega); simp only [Nat.xor_zero] at this; rw [this, T1_xor _ _ (Q60_lt256 _ _ _ _ _ _ _ _ _) (Q60_lt256 _ _ _ _ _ _ _ _ _)])
      (fun x y hx hy => by
        dsimp only; rw [hp4 x y hx hy, hp16 x y hx hy, hp64 x y hx hy, tr4_xor x y hx hy]
        have := Q60_xor (powFast x 4 ^^^ powFast x 16 ^^^ powFast x 64) (tr4 x) (powFast x 4)
                        (x ^^^ powFast x 4 ^^^ powFast x 64) (tr4 x) (x ^^^ powFast x 16 ^^^ powFast x 64) (x ^^^ powFast x 4) x
                        (powFast y 4 ^^^ powFast y 16 ^^^ powFast y 64) (tr4 y) (powFast y 4)
                        (y ^^^ powFast y 4 ^^^ powFast y 64) (tr4 y) (y ^^^ powFast y 16 ^^^ powFast y 64) (y ^^^ powFast y 4) y u
                        (xor_lt256 (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (powFast_lt256 _ _)) (tr4_lt256 x hx) (powFast_lt256 _ _)
                        (xor_lt256 (xor_lt256 hx (powFast_lt256 _ _)) (powFast_lt256 _ _)) (tr4_lt256 x hx)
                        (xor_lt256 (xor_lt256 hx (powFast_lt256 _ _)) (powFast_lt256 _ _)) (xor_lt256 hx (powFast_lt256 _ _)) hx
                        (xor_lt256 (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (powFast_lt256 _ _)) (tr4_lt256 y hy) (powFast_lt256 _ _)
                        (xor_lt256 (xor_lt256 hy (powFast_lt256 _ _)) (powFast_lt256 _ _)) (tr4_lt256 y hy)
                        (xor_lt256 (xor_lt256 hy (powFast_lt256 _ _)) (powFast_lt256 _ _)) (xor_lt256 hy (powFast_lt256 _ _)) hy
        rw [← this]; congr 1 <;> ac_rfl)
      (fun b hb => eq_of_beq (all256_spec _ (allPow2_spec 3 0 _ t1_blk3 b (Nat.zero_le _) (by omega)) u hu)) c.a3 h3
  have hb4 : T1 (Q60 0 0 0 0 c.a4 0 0 0 (T1 u)) =
      Q60 (powFast c.a4 4 ^^^ c.a4) (powFast c.a4 4) c.a4 (c.a4 ^^^ powFast c.a4 4) c.a4 (c.a4 ^^^ powFast c.a4 4) 0 c.a4 u :=
    eq_of_beq (all256_spec _ (List.all_eq_true.mp t1_blk4 c.a4 ((isF16_iff_mem_F16_LIST c.a4).mp h4)) u hu)
  have hb5 : T1 (Q60 0 0 0 0 0 c.a5 0 0 (T1 u)) =
      Q60 (powFast c.a5 16 ^^^ powFast c.a5 64) (c.a5 ^^^ powFast c.a5 4 ^^^ powFast c.a5 16) (c.a5 ^^^ powFast c.a5 16 ^^^ powFast c.a5 64) 0 0
          (powFast c.a5 4 ^^^ powFast c.a5 64) (powFast c.a5 4 ^^^ powFast c.a5 16 ^^^ powFast c.a5 64) (c.a5 ^^^ powFast c.a5 4) u := by
    apply lin_lift_8 (fun a => T1 (Q60 0 0 0 0 0 a 0 0 (T1 u)))
      (fun a => Q60 (powFast a 16 ^^^ powFast a 64) (a ^^^ powFast a 4 ^^^ powFast a 16) (a ^^^ powFast a 16 ^^^ powFast a 64) 0 0
                    (powFast a 4 ^^^ powFast a 64) (powFast a 4 ^^^ powFast a 16 ^^^ powFast a 64) (a ^^^ powFast a 4) u)
      (by dsimp only; rw [Q60_zero, hT1_0]) (by simp [powFast, Q60_zero])
      (fun x y hx hy => by dsimp only; have := Q60_xor 0 0 0 0 0 x 0 0 0 0 0 0 0 y 0 0 (T1 u) (by omega) (by omega) (by omega) (by omega) (by omega) hx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hy (by omega) (by omega); simp only [Nat.xor_zero] at this; rw [this, T1_xor _ _ (Q60_lt256 _ _ _ _ _ _ _ _ _) (Q60_lt256 _ _ _ _ _ _ _ _ _)])
      (fun x y hx hy => by
        dsimp only; rw [hp4 x y hx hy, hp16 x y hx hy, hp64 x y hx hy]
        have := Q60_xor (powFast x 16 ^^^ powFast x 64) (x ^^^ powFast x 4 ^^^ powFast x 16) (x ^^^ powFast x 16 ^^^ powFast x 64) 0 0
                        (powFast x 4 ^^^ powFast x 64) (powFast x 4 ^^^ powFast x 16 ^^^ powFast x 64) (x ^^^ powFast x 4)
                        (powFast y 16 ^^^ powFast y 64) (y ^^^ powFast y 4 ^^^ powFast y 16) (y ^^^ powFast y 16 ^^^ powFast y 64) 0 0
                        (powFast y 4 ^^^ powFast y 64) (powFast y 4 ^^^ powFast y 16 ^^^ powFast y 64) (y ^^^ powFast y 4) u
                        (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (xor_lt256 (xor_lt256 hx (powFast_lt256 _ _)) (powFast_lt256 _ _))
                        (xor_lt256 (xor_lt256 hx (powFast_lt256 _ _)) (powFast_lt256 _ _)) (by omega) (by omega)
                        (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (xor_lt256 (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (powFast_lt256 _ _))
                        (xor_lt256 hx (powFast_lt256 _ _))
                        (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (xor_lt256 (xor_lt256 hy (powFast_lt256 _ _)) (powFast_lt256 _ _))
                        (xor_lt256 (xor_lt256 hy (powFast_lt256 _ _)) (powFast_lt256 _ _)) (by omega) (by omega)
                        (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (xor_lt256 (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (powFast_lt256 _ _))
                        (xor_lt256 hy (powFast_lt256 _ _))
        rw [← this]; congr 1 <;> ac_rfl)
      (fun b hb => eq_of_beq (all256_spec _ (allPow2_spec 3 0 _ t1_blk5 b (Nat.zero_le _) (by omega)) u hu)) c.a5 h5
  have hb6 : T1 (Q60 0 0 0 0 0 0 c.a6 0 (T1 u)) =
      Q60 (powFast c.a6 4 ^^^ powFast c.a6 16 ^^^ powFast c.a6 64) (c.a6 ^^^ powFast c.a6 16) (c.a6 ^^^ powFast c.a6 16 ^^^ powFast c.a6 64) 0 0
          (powFast c.a6 4 ^^^ powFast c.a6 16 ^^^ powFast c.a6 64) (powFast c.a6 16) (c.a6 ^^^ powFast c.a6 4 ^^^ powFast c.a6 16) u := by
    apply lin_lift_8 (fun a => T1 (Q60 0 0 0 0 0 0 a 0 (T1 u)))
      (fun a => Q60 (powFast a 4 ^^^ powFast a 16 ^^^ powFast a 64) (a ^^^ powFast a 16) (a ^^^ powFast a 16 ^^^ powFast a 64) 0 0
                    (powFast a 4 ^^^ powFast a 16 ^^^ powFast a 64) (powFast a 16) (a ^^^ powFast a 4 ^^^ powFast a 16) u)
      (by dsimp only; rw [Q60_zero, hT1_0]) (by simp [powFast, Q60_zero])
      (fun x y hx hy => by dsimp only; have := Q60_xor 0 0 0 0 0 0 x 0 0 0 0 0 0 0 y 0 (T1 u) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hy (by omega); simp only [Nat.xor_zero] at this; rw [this, T1_xor _ _ (Q60_lt256 _ _ _ _ _ _ _ _ _) (Q60_lt256 _ _ _ _ _ _ _ _ _)])
      (fun x y hx hy => by
        dsimp only; rw [hp4 x y hx hy, hp16 x y hx hy, hp64 x y hx hy]
        have := Q60_xor (powFast x 4 ^^^ powFast x 16 ^^^ powFast x 64) (x ^^^ powFast x 16) (x ^^^ powFast x 16 ^^^ powFast x 64) 0 0
                        (powFast x 4 ^^^ powFast x 16 ^^^ powFast x 64) (powFast x 16) (x ^^^ powFast x 4 ^^^ powFast x 16)
                        (powFast y 4 ^^^ powFast y 16 ^^^ powFast y 64) (y ^^^ powFast y 16) (y ^^^ powFast y 16 ^^^ powFast y 64) 0 0
                        (powFast y 4 ^^^ powFast y 16 ^^^ powFast y 64) (powFast y 16) (y ^^^ powFast y 4 ^^^ powFast y 16) u
                        (xor_lt256 (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (powFast_lt256 _ _)) (xor_lt256 hx (powFast_lt256 _ _))
                        (xor_lt256 (xor_lt256 hx (powFast_lt256 _ _)) (powFast_lt256 _ _)) (by omega) (by omega)
                        (xor_lt256 (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (powFast_lt256 _ _)) (powFast_lt256 _ _)
                        (xor_lt256 (xor_lt256 hx (powFast_lt256 _ _)) (powFast_lt256 _ _))
                        (xor_lt256 (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (powFast_lt256 _ _)) (xor_lt256 hy (powFast_lt256 _ _))
                        (xor_lt256 (xor_lt256 hy (powFast_lt256 _ _)) (powFast_lt256 _ _)) (by omega) (by omega)
                        (xor_lt256 (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (powFast_lt256 _ _)) (powFast_lt256 _ _)
                        (xor_lt256 (xor_lt256 hy (powFast_lt256 _ _)) (powFast_lt256 _ _))
        rw [← this]; congr 1 <;> ac_rfl)
      (fun b hb => eq_of_beq (all256_spec _ (allPow2_spec 3 0 _ t1_blk6 b (Nat.zero_le _) (by omega)) u hu)) c.a6 h6
  have hb7 : T1 (Q60 0 0 0 0 0 0 0 c.a7 (T1 u)) =
      Q60 (c.a7 ^^^ powFast c.a7 16 ^^^ powFast c.a7 64) (powFast c.a7 4 ^^^ powFast c.a7 16 ^^^ powFast c.a7 64) (c.a7 ^^^ powFast c.a7 64) 0 0
          (c.a7 ^^^ powFast c.a7 64) (c.a7 ^^^ powFast c.a7 16 ^^^ powFast c.a7 64) (powFast c.a7 4 ^^^ powFast c.a7 64) u := by
    apply lin_lift_8 (fun a => T1 (Q60 0 0 0 0 0 0 0 a (T1 u)))
      (fun a => Q60 (a ^^^ powFast a 16 ^^^ powFast a 64) (powFast a 4 ^^^ powFast a 16 ^^^ powFast a 64) (a ^^^ powFast a 64) 0 0
                    (a ^^^ powFast a 64) (a ^^^ powFast a 16 ^^^ powFast a 64) (powFast a 4 ^^^ powFast a 64) u)
      (by dsimp only; rw [Q60_zero, hT1_0]) (by simp [powFast, Q60_zero])
      (fun x y hx hy => by dsimp only; have := Q60_xor 0 0 0 0 0 0 0 x 0 0 0 0 0 0 0 y (T1 u) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hy; simp only [Nat.xor_zero] at this; rw [this, T1_xor _ _ (Q60_lt256 _ _ _ _ _ _ _ _ _) (Q60_lt256 _ _ _ _ _ _ _ _ _)])
      (fun x y hx hy => by
        dsimp only; rw [hp4 x y hx hy, hp16 x y hx hy, hp64 x y hx hy]
        have := Q60_xor (x ^^^ powFast x 16 ^^^ powFast x 64) (powFast x 4 ^^^ powFast x 16 ^^^ powFast x 64) (x ^^^ powFast x 64) 0 0
                        (x ^^^ powFast x 64) (x ^^^ powFast x 16 ^^^ powFast x 64) (powFast x 4 ^^^ powFast x 64)
                        (y ^^^ powFast y 16 ^^^ powFast y 64) (powFast y 4 ^^^ powFast y 16 ^^^ powFast y 64) (y ^^^ powFast y 64) 0 0
                        (y ^^^ powFast y 64) (y ^^^ powFast y 16 ^^^ powFast y 64) (powFast y 4 ^^^ powFast y 64) u
                        (xor_lt256 (xor_lt256 hx (powFast_lt256 _ _)) (powFast_lt256 _ _)) (xor_lt256 (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (powFast_lt256 _ _))
                        (xor_lt256 hx (powFast_lt256 _ _)) (by omega) (by omega) (xor_lt256 hx (powFast_lt256 _ _))
                        (xor_lt256 (xor_lt256 hx (powFast_lt256 _ _)) (powFast_lt256 _ _)) (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _))
                        (xor_lt256 (xor_lt256 hy (powFast_lt256 _ _)) (powFast_lt256 _ _)) (xor_lt256 (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (powFast_lt256 _ _))
                        (xor_lt256 hy (powFast_lt256 _ _)) (by omega) (by omega) (xor_lt256 hy (powFast_lt256 _ _))
                        (xor_lt256 (xor_lt256 hy (powFast_lt256 _ _)) (powFast_lt256 _ _)) (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _))
        rw [← this]; congr 1 <;> ac_rfl)
      (fun b hb => eq_of_beq (all256_spec _ (allPow2_spec 3 0 _ t1_blk7 b (Nat.zero_le _) (by omega)) u hu)) c.a7 h7
  constructor
  · have hQ_decomp : Q60 c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 (T1 u) =
        Q60 c.a0 0 0 0 0 0 0 0 (T1 u) ^^^ Q60 0 c.a1 0 0 0 0 0 0 (T1 u) ^^^
        Q60 0 0 c.a2 0 0 0 0 0 (T1 u) ^^^ Q60 0 0 0 c.a3 0 0 0 0 (T1 u) ^^^
        Q60 0 0 0 0 c.a4 0 0 0 (T1 u) ^^^ Q60 0 0 0 0 0 c.a5 0 0 (T1 u) ^^^
        Q60 0 0 0 0 0 0 c.a6 0 (T1 u) ^^^ Q60 0 0 0 0 0 0 0 c.a7 (T1 u) := by
      unfold Q60; simp only [powFast_zero, show powFast 0 4 = 0 from by decide, show powFast 0 16 = 0 from by decide,
                             show powFast 0 64 = 0 from by decide, mulFast_zero_left, Nat.xor_zero, Nat.zero_xor]
    have hT1_8 : ∀ x0 x1 x2 x3 x4 x5 x6 x7,
        x0 < 256 → x1 < 256 → x2 < 256 → x3 < 256 → x4 < 256 → x5 < 256 → x6 < 256 → x7 < 256 →
        T1 (x0 ^^^ x1 ^^^ x2 ^^^ x3 ^^^ x4 ^^^ x5 ^^^ x6 ^^^ x7) =
        T1 x0 ^^^ T1 x1 ^^^ T1 x2 ^^^ T1 x3 ^^^ T1 x4 ^^^ T1 x5 ^^^ T1 x6 ^^^ T1 x7 := by
      intro x0 x1 x2 x3 x4 x5 x6 x7 k0 k1 k2 k3 k4 k5 k6 k7
      have l1 := xor_lt256 k0 k1; have l2 := xor_lt256 l1 k2; have l3 := xor_lt256 l2 k3
      have l4 := xor_lt256 l3 k4; have l5 := xor_lt256 l4 k5; have l6 := xor_lt256 l5 k6
      rw [T1_xor _ _ l6 k7, T1_xor _ _ l5 k6, T1_xor _ _ l4 k5, T1_xor _ _ l3 k4,
          T1_xor _ _ l2 k3, T1_xor _ _ l1 k2, T1_xor _ _ k0 k1]
    unfold Coeff60.ph PH60
    rw [T1_xor _ _ (powFast_lt256 _ _) (Q60_lt256 _ _ _ _ _ _ _ _ _), hb_base, hQ_decomp,
        hT1_8 _ _ _ _ _ _ _ _ (Q60_lt256 _ _ _ _ _ _ _ _ _) (Q60_lt256 _ _ _ _ _ _ _ _ _)
          (Q60_lt256 _ _ _ _ _ _ _ _ _) (Q60_lt256 _ _ _ _ _ _ _ _ _) (Q60_lt256 _ _ _ _ _ _ _ _ _)
          (Q60_lt256 _ _ _ _ _ _ _ _ _) (Q60_lt256 _ _ _ _ _ _ _ _ _) (Q60_lt256 _ _ _ _ _ _ _ _ _)]
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
    unfold PH60; rw [Nat.xor_assoc]
    congr 1
    -- Combine 9 Q60 terms via `Q60_xor`!
    repeat rw [← Q60_xor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u
      (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact tr4_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | omega)
      (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact tr4_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | omega)
      (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact tr4_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | omega)
      (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact tr4_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | omega)
      (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact tr4_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | omega)
      (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact tr4_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | omega)
      (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact tr4_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | omega)
      (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact tr4_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | omega)
      (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact tr4_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | omega)
      (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact tr4_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | omega)
      (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact tr4_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | omega)
      (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact tr4_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | omega)
      (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact tr4_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | omega)
      (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact tr4_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | omega)
      (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact tr4_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | omega)
      (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact tr4_lt256 _ _ | exact h0 | exact h1 | exact h2 | exact h3 | exact h4lt | exact h5 | exact h6 | exact h7 | omega)]
    unfold t1C; dsimp only; simp only [Nat.zero_xor, Nat.xor_zero]
    congr 1 <;> ac_rfl
  · -- `LG (t1C c).a3 (t1C c).a4 u = T1 (LG c.a3 c.a4 (T1 u))`
    have hlg3 : T1 (LG c.a3 0 (T1 u)) = LG (c.a3 ^^^ powFast c.a3 4 ^^^ powFast c.a3 64) (tr4 c.a3) u := by
      apply lin_lift_8 (fun a => T1 (LG a 0 (T1 u))) (fun a => LG (a ^^^ powFast a 4 ^^^ powFast a 64) (tr4 a) u)
        (by unfold LG; simp [powFast, mulFast_zero_left, hT1_0])
        (by unfold LG; simp [powFast, tr4, mulFast_zero_left])
        (fun x y hx hy => by dsimp only; have := LG_coeff_xor x 0 y 0 (T1 u) hx (by omega) hy (by omega) (T1_lt256 _); simp only [Nat.xor_zero] at this; rw [this, T1_xor _ _ (LG_lt256 _ _ _) (LG_lt256 _ _ _)])
        (fun x y hx hy => by
          dsimp only; rw [hp4 x y hx hy, hp64 x y hx hy, tr4_xor x y hx hy]
          have := LG_coeff_xor (x ^^^ powFast x 4 ^^^ powFast x 64) (tr4 x) (y ^^^ powFast y 4 ^^^ powFast y 64) (tr4 y) u
                    (xor_lt256 (xor_lt256 hx (powFast_lt256 _ _)) (powFast_lt256 _ _)) (tr4_lt256 x hx)
                    (xor_lt256 (xor_lt256 hy (powFast_lt256 _ _)) (powFast_lt256 _ _)) (tr4_lt256 y hy) hu
          rw [← this]; congr 1; ac_rfl)
        (fun b hb => eq_of_beq (all256_spec _ (allPow2_spec 3 0 _ t1_LG_basis.1 b (Nat.zero_le _) (by omega)) u hu)) c.a3 h3
    have hlg4 : T1 (LG 0 c.a4 (T1 u)) = LG (c.a4 ^^^ powFast c.a4 4) c.a4 u :=
      eq_of_beq (all256_spec _ (List.all_eq_true.mp t1_LG_basis.2 c.a4 ((isF16_iff_mem_F16_LIST c.a4).mp h4)) u hu)
    have hdecomp : LG c.a3 c.a4 (T1 u) = LG c.a3 0 (T1 u) ^^^ LG 0 c.a4 (T1 u) := by
      have := LG_coeff_xor c.a3 0 0 c.a4 (T1 u) h3 (by omega) (by omega) h4lt (T1_lt256 _)
      simpa [Nat.xor_zero, Nat.zero_xor] using this
    rw [hdecomp, T1_xor _ _ (LG_lt256 _ _ _) (LG_lt256 _ _ _), hlg3, hlg4,
        ← LG_coeff_xor _ _ _ _ u (xor_lt256 (xor_lt256 h3 (powFast_lt256 _ _)) (powFast_lt256 _ _)) (tr4_lt256 _ h3) (xor_lt256 h4lt (powFast_lt256 _ _)) h4lt hu]
    rfl

def T1_PI_PACKED : Nat := 0x301748b4e9f416328f2a4c896d01c41f09cb67e51e8d761609027003466730f545e04ecd2e614a750652a4348909b14c5688408d32a574463e6e488b88611e15a67c49c04d5d0e8a1d700
def T1_SC_PACKED : Nat := 0xd6d701d6010101d7d60101010101d6d601d70101d6010101d6010101d7d7d7d7d701d7d6d701d701d6d7d7010101d70101d70101d701d701d6d6d6d6d6d6d7d601d60101d6d6d7d7d7d60101d7d6d601d6d7d7d601
@[inline] def t1Pi (k : Nat) : Nat := (T1_PI_PACKED >>> (7 * k)) &&& 0x7f
@[inline] def t1Sc (k : Nat) : Nat := (T1_SC_PACKED >>> (8 * k)) &&& 0xff

private theorem t1_pi_sound :
    listCheckPerm ((List.range 85).map t1Pi) (List.range 85) = true ∧
    allPow2 7 0 (fun k => (k >= 85) ||
      ((t1Pi k < 85) && (t1Pi (t1Pi k) == k) &&
       (t1Sc k == 1 || t1Sc k == 214 || t1Sc k == 215) &&
       (T1 (mu85 k) == mulFast (t1Sc k) (mu85 (t1Pi k))))) = true := by
  decide

private theorem PH60_f4_invariant (c : Coeff60) (s u : Nat) (hs : s = 1 ∨ s = 214 ∨ s = 215) (hu : u < 256) :
    c.ph (mulFast s u) = c.ph u := by
  have hslt : s < 256 := by rcases hs with rfl | rfl | rfl <;> omega
  have hpow3 : ∀ e, e % 3 = 0 → powFast s e = 1 := fun e he => by
    have hdiv : e = 3 * (e / 3) := by omega
    rw [hdiv, ← powFast_mul s 3 (e / 3) hslt]
    have hs3 : powFast s 3 = 1 := by rcases hs with rfl | rfl | rfl <;> decide
    rw [hs3]; by_cases h0 : e / 3 = 0; · rw [h0]; rfl
    · simp [powFast, beq_false_of_ne h0, show logAt 1 = 0 from rfl]; decide
  have ht : ∀ e, e % 3 = 0 → powFast (mulFast s u) e = powFast u e := fun e he => by
    rw [powFast_mul_distrib s u e hslt hu, hpow3 e he, mulFast_one_left _ (powFast_lt256 _ _)]
  unfold Coeff60.ph PH60 Q60
  rw [ht 21 (by decide), ht 24 (by decide), ht 33 (by decide), ht 6 (by decide), ht 36 (by decide),
      ht 48 (by decide), ht 129 (by decide), ht 96 (by decide), ht 66 (by decide), ht 72 (by decide),
      ht 9 (by decide), ht 18 (by decide), ht 12 (by decide), ht 132 (by decide), ht 3 (by decide), ht 144 (by decide)]


private theorem frob2C_valid (c : Coeff60) (hc : c.valid) : (frob2C c).valid := by
  rcases hc with ⟨_, _, _, _, h4, _, _, _⟩
  refine ⟨mulFast_lt256 _ _, mulFast_lt256 _ _, mulFast_lt256 _ _, mulFast_lt256 _ _, ?_, mulFast_lt256 _ _, mulFast_lt256 _ _, mulFast_lt256 _ _⟩
  simp only [isF16, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h4 ⊢
  unfold frob2C; dsimp only
  refine ⟨mulFast_lt256 _ _, ?_⟩
  have hsq : sqFast c.a4 = powFast c.a4 2 := by unfold sqFast; rw [show (2:Nat) = 1+1 from rfl, powFast_add c.a4 1 1 h4.1, powFast_one c.a4 h4.1]
  rw [hsq, powFast_mul c.a4 2 16 h4.1, show 2 * 16 = 16 * 2 from rfl, ← powFast_mul c.a4 16 2 h4.1, h4.2]

private theorem frob2C_ph_and_lg (c : Coeff60) (hc : c.valid) (u : Nat) (hu : u < 256) :
    (frob2C c).ph (sqFast u) = sqFast (c.ph u) ∧
    LG (frob2C c).a3 (frob2C c).a4 (sqFast u) = sqFast (LG c.a3 c.a4 u) := by
  rcases hc with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have h4lt := isF16_lt256 h4
  have hsq : ∀ x, x < 256 → sqFast x = powFast x 2 := fun x hx => by
    unfold sqFast; rw [show (2:Nat) = 1+1 from rfl, powFast_add x 1 1 hx, powFast_one x hx]
  have htm : ∀ a e, a < 256 → mulFast (sqFast a) (powFast (sqFast u) e) = powFast (mulFast a (powFast u e)) 2 := fun a e ha => by
    rw [hsq a ha, hsq u hu, powFast_mul u 2 e hu, show 2 * e = e * 2 from Nat.mul_comm _ _, ← powFast_mul u e 2 hu,
        ← powFast_mul_distrib a (powFast u e) 2 ha (powFast_lt256 _ _)]
  have htms : ∀ a s e, a < 256 → mulFast (powFast (sqFast a) s) (powFast (sqFast u) e) = powFast (mulFast (powFast a s) (powFast u e)) 2 := fun a s e ha => by
    rw [hsq a ha, hsq u hu, powFast_mul a 2 s ha, show 2 * s = s * 2 from Nat.mul_comm _ _, ← powFast_mul a s 2 ha,
        powFast_mul u 2 e hu, show 2 * e = e * 2 from Nat.mul_comm _ _, ← powFast_mul u e 2 hu,
        ← powFast_mul_distrib (powFast a s) (powFast u e) 2 (powFast_lt256 _ _) (powFast_lt256 _ _)]
  constructor
  · unfold Coeff60.ph
    rw [hsq _ (PH60_lt256 _ _ _ _ _ _ _ _ _)]
    unfold PH60 Q60 frob2C; dsimp only
    repeat rw [powFast_sq_xor _ _ (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact mulFast_lt256 _ _) (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _ | exact mulFast_lt256 _ _)]
    have h21 : powFast (sqFast u) 21 = powFast (powFast u 21) 2 := by
      rw [hsq u hu, powFast_mul u 2 21 hu, powFast_mul u 21 2 hu]
    rw [h21, htm c.a0 24 h0, htms c.a0 4 33 h0, htm c.a1 6 h1, htms c.a1 16 36 h1,
        htm c.a2 48 h2, htms c.a2 4 129 h2, htm c.a3 96 h3, htms c.a3 4 66 h3,
        htm c.a4 72 h4lt, htm c.a5 9 h5, htms c.a5 64 18 h5,
        htm c.a6 12 h6, htms c.a6 16 132 h6, htm c.a7 3 h7, htms c.a7 64 144 h7]
  · rw [hsq _ (LG_lt256 _ _ _)]; unfold LG frob2C; dsimp only
    repeat rw [powFast_sq_xor _ _ (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _) (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _)]
    have h3' := htms c.a3 2 1 h3
    rw [powFast_one (sqFast u) (mulFast_lt256 _ _), powFast_one u hu] at h3'
    rw [htms c.a3 128 16 h3, htms c.a4 128 4 h4lt, h3']



/-! ## Section 1: Exact `K_8` Gauge & `u^21 ⊕ u^72` Cancellation on `0x900` (`a3 = 0, a4 = 215`) -/

@[inline] def byteAt (q40 i : Nat) : Nat := (q40 >>> (8 * i)) &&& 0xff

@[inline] def packQ40 (a0 q1 a2 a5 a7 : Nat) : Nat :=
  a0 ||| (q1 <<< 8) ||| (a2 <<< 16) ||| (a5 <<< 24) ||| (a7 <<< 32)

@[inline] def q40OfC (c : Coeff60) : Nat :=
  packQ40 c.a0 (c.a1 ^^^ powFast c.a6 64) c.a2 c.a5 c.a7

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

private theorem byteAt_packQ40 (a0 q1 a2 a5 a7 : Nat)
    (h0 : a0 < 256) (h1 : q1 < 256) (h2 : a2 < 256) (h5 : a5 < 256) (h7 : a7 < 256) :
    byteAt (packQ40 a0 q1 a2 a5 a7) 0 = a0 ∧
    byteAt (packQ40 a0 q1 a2 a5 a7) 1 = q1 ∧
    byteAt (packQ40 a0 q1 a2 a5 a7) 2 = a2 ∧
    byteAt (packQ40 a0 q1 a2 a5 a7) 3 = a5 ∧
    byteAt (packQ40 a0 q1 a2 a5 a7) 4 = a7 := by
  have hlt8 : ∀ x j, x < 256 → 8 ≤ j → x.testBit j = false := fun x j hx hj => by
    apply Nat.testBit_lt_two_pow
    have : 256 ≤ 2 ^ j := by calc (256 : Nat) = 2 ^ 8 := rfl
                                _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
    omega
  have hff_t : ∀ j, j < 8 → (0xff : Nat).testBit j = true := fun j hj => by
    match j, hj with
    | 0,_ => rfl | 1,_ => rfl | 2,_ => rfl | 3,_ => rfl | 4,_ => rfl | 5,_ => rfl | 6,_ => rfl | 7,_ => rfl
  have hff_f : ∀ j, 8 ≤ j → (0xff : Nat).testBit j = false := fun j hj => hlt8 0xff j (by omega) hj
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro j
    unfold byteAt packQ40
    by_cases hj : j < 8
    · simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.testBit_and, hff_t j hj, Bool.and_true,
                 Nat.testBit_or, Nat.testBit_shiftLeft,
                 show ¬(8 ≤ j) by omega, show ¬(16 ≤ j) by omega, show ¬(24 ≤ j) by omega, show ¬(32 ≤ j) by omega,
                 decide_false, Bool.false_and, Bool.or_false]
    · simp only [Nat.testBit_and, hff_f j (by omega), Bool.and_false, hlt8 a0 j h0 (by omega)]
  · apply Nat.eq_of_testBit_eq; intro j
    unfold byteAt packQ40
    by_cases hj : j < 8
    · simp only [Nat.testBit_and, hff_t j hj, Bool.and_true, Nat.testBit_shiftRight,
                 Nat.testBit_or, Nat.testBit_shiftLeft,
                 show 8 ≤ 8 * 1 + j by omega, show ¬(16 ≤ 8 * 1 + j) by omega, show ¬(24 ≤ 8 * 1 + j) by omega, show ¬(32 ≤ 8 * 1 + j) by omega,
                 decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false,
                 hlt8 a0 (8 * 1 + j) h0 (by omega), Bool.false_or, show 8 * 1 + j - 8 = j by omega]
    · simp only [Nat.testBit_and, hff_f j (by omega), Bool.and_false, hlt8 q1 j h1 (by omega)]
  · apply Nat.eq_of_testBit_eq; intro j
    unfold byteAt packQ40
    by_cases hj : j < 8
    · simp only [Nat.testBit_and, hff_t j hj, Bool.and_true, Nat.testBit_shiftRight,
                 Nat.testBit_or, Nat.testBit_shiftLeft,
                 show 8 ≤ 8 * 2 + j by omega, show 16 ≤ 8 * 2 + j by omega, show ¬(24 ≤ 8 * 2 + j) by omega, show ¬(32 ≤ 8 * 2 + j) by omega,
                 decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false,
                 hlt8 a0 (8 * 2 + j) h0 (by omega), hlt8 q1 (8 * 2 + j - 8) h1 (by omega), Bool.false_or, show 8 * 2 + j - 16 = j by omega]
    · simp only [Nat.testBit_and, hff_f j (by omega), Bool.and_false, hlt8 a2 j h2 (by omega)]
  · apply Nat.eq_of_testBit_eq; intro j
    unfold byteAt packQ40
    by_cases hj : j < 8
    · simp only [Nat.testBit_and, hff_t j hj, Bool.and_true, Nat.testBit_shiftRight,
                 Nat.testBit_or, Nat.testBit_shiftLeft,
                 show 8 ≤ 8 * 3 + j by omega, show 16 ≤ 8 * 3 + j by omega, show 24 ≤ 8 * 3 + j by omega, show ¬(32 ≤ 8 * 3 + j) by omega,
                 decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false,
                 hlt8 a0 (8 * 3 + j) h0 (by omega), hlt8 q1 (8 * 3 + j - 8) h1 (by omega), hlt8 a2 (8 * 3 + j - 16) h2 (by omega),
                 Bool.false_or, show 8 * 3 + j - 24 = j by omega]
    · simp only [Nat.testBit_and, hff_f j (by omega), Bool.and_false, hlt8 a5 j h5 (by omega)]
  · apply Nat.eq_of_testBit_eq; intro j
    unfold byteAt packQ40
    by_cases hj : j < 8
    · simp only [Nat.testBit_and, hff_t j hj, Bool.and_true, Nat.testBit_shiftRight,
                 Nat.testBit_or, Nat.testBit_shiftLeft,
                 show 8 ≤ 8 * 4 + j by omega, show 16 ≤ 8 * 4 + j by omega, show 24 ≤ 8 * 4 + j by omega, show 32 ≤ 8 * 4 + j by omega,
                 decide_true, Bool.true_and,
                 hlt8 a0 (8 * 4 + j) h0 (by omega), hlt8 q1 (8 * 4 + j - 8) h1 (by omega), hlt8 a2 (8 * 4 + j - 16) h2 (by omega),
                 hlt8 a5 (8 * 4 + j - 24) h5 (by omega), Bool.false_or, show 8 * 4 + j - 32 = j by omega]
    · simp only [Nat.testBit_and, hff_f j (by omega), Bool.and_false, hlt8 a7 j h7 (by omega)]

private theorem q40OfC_lt40 (c : Coeff60) (hc : c.valid) : q40OfC c < 1 <<< 40 := by
  rcases hc with ⟨h0, h1, h2, _, _, h5, h6, h7⟩
  have hq1 : c.a1 ^^^ powFast c.a6 64 < 256 := xor_lt256 h1 (powFast_lt256 _ _)
  have hmod : q40OfC c % 2 ^ 40 = q40OfC c := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < 40
    · simp [hi]
    · simp only [hi, decide_false, Bool.false_and]
      unfold q40OfC packQ40
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
      have hlt8 : ∀ x j, x < 256 → 8 ≤ j → x.testBit j = false := fun x j hx hj => by
        apply Nat.testBit_lt_two_pow
        have : 256 ≤ 2 ^ j := by calc (256 : Nat) = 2 ^ 8 := rfl
                                    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
        omega
      simp [hlt8 c.a0 i h0 (by omega), hlt8 _ (i - 8) hq1 (by omega), hlt8 c.a2 (i - 16) h2 (by omega),
            hlt8 c.a5 (i - 24) h5 (by omega), hlt8 c.a7 (i - 32) h7 (by omega)]
  rw [show (1 <<< 40 : Nat) = 2 ^ 40 from by simp [Nat.shiftLeft_eq], ← hmod]
  exact Nat.mod_lt _ (Nat.two_pow_pos 40)

private theorem k8_gauge_basis :
    allPow2 3 0 (fun bit =>
      let a := 1 <<< bit
      allPow2 8 0 (fun u =>
        (mulFast (powFast a 64) (powFast u 6) ^^^ mulFast (powFast (powFast a 64) 16) (powFast u 36) ^^^
         mulFast a (powFast u 12) ^^^ mulFast (powFast a 16) (powFast u 132)) ==
        mulFast (tr4 (mulFast (powFast a 64) (sqFast u))) (powFast u 4))) = true := by
  decide

private theorem k8_gauge_all (a6 u : Nat) (h6 : a6 < 256) (hu : u < 256) :
    mulFast (powFast a6 64) (powFast u 6) ^^^ mulFast (powFast (powFast a6 64) 16) (powFast u 36) ^^^
    mulFast a6 (powFast u 12) ^^^ mulFast (powFast a6 16) (powFast u 132) =
    mulFast (tr4 (mulFast (powFast a6 64) (sqFast u))) (powFast u 4) := by
  have hp16 : ∀ x y, x < 256 → y < 256 → powFast (x ^^^ y) 16 = powFast x 16 ^^^ powFast y 16 := fun x y hx hy => by
    simpa [show (1 <<< 4) = 16 from rfl] using powFast_pow2_xor 4 x y hx hy
  have hp64 : ∀ x y, x < 256 → y < 256 → powFast (x ^^^ y) 64 = powFast x 64 ^^^ powFast y 64 := fun x y hx hy => by
    simpa [show (1 <<< 6) = 64 from rfl] using powFast_pow2_xor 6 x y hx hy
  apply lin_lift_8
    (fun a => mulFast (powFast a 64) (powFast u 6) ^^^ mulFast (powFast (powFast a 64) 16) (powFast u 36) ^^^
              mulFast a (powFast u 12) ^^^ mulFast (powFast a 16) (powFast u 132))
    (fun a => mulFast (tr4 (mulFast (powFast a 64) (sqFast u))) (powFast u 4))
    (by simp [powFast, mulFast])
    (by simp [powFast, mulFast, tr4])
    (fun x y hx hy => by
      dsimp only; rw [hp64 x y hx hy, hp16 x y hx hy, hp16 _ _ (powFast_lt256 _ _) (powFast_lt256 _ _),
          mulFast_xor_left _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
          mulFast_xor_left _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
          mulFast_xor_left x y _ hx hy (powFast_lt256 _ _),
          mulFast_xor_left _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _)]
      ac_rfl)
    (fun x y hx hy => by
      dsimp only; unfold sqFast; rw [hp64 x y hx hy, mulFast_xor_left _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (mulFast_lt256 u u),
          tr4_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _),
          mulFast_xor_left _ _ _ (tr4_lt256 _ (mulFast_lt256 _ _)) (tr4_lt256 _ (mulFast_lt256 _ _)) (powFast_lt256 _ _)])
    (fun bit hb => eq_of_beq (all256_spec _ (allPow2_spec 3 0 _ k8_gauge_basis bit (Nat.zero_le _) (by omega)) u hu))
    a6 h6

private theorem u21_xor_u72_in_f4_u4 :
    allPow2 8 0 (fun u =>
      let f := powFast u 17 ^^^ powFast u 68
      ((f == 0) || (f == 1) || (f == 214) || (f == 215)) &&
      ((powFast u 21 ^^^ powFast u 72) == mulFast f (powFast u 4))) = true := by
  decide

private theorem f4_u4_tr2_zero_on_H :
    allPow2 8 0 (fun x =>
      !(isTr4Zero x) ||
      ((!tr2 (mulFast 0 (powFast x 4))) &&
       (!tr2 (mulFast 1 (powFast x 4))) &&
       (!tr2 (mulFast 214 (powFast x 4))) &&
       (!tr2 (mulFast 215 (powFast x 4))))) = true := by
  decide

private theorem tr2_b_f4_u4_eq_false (b u f : Nat) (hb : b < 256) (hu : u < 256)
    (hH : isTr4Zero (mulFast (powFast b 64) u) = true)
    (hf : f = 0 ∨ f = 1 ∨ f = 214 ∨ f = 215) :
    tr2 (mulFast b (mulFast f (powFast u 4))) = false := by
  have hx4 : powFast (mulFast (powFast b 64) u) 4 = mulFast b (powFast u 4) := by
    rw [powFast_mul_distrib (powFast b 64) u 4 (powFast_lt256 _ _) hu,
        powFast_mul b 64 4 hb]
    have hb256 : powFast b (64 * 4) = b := by
      have hd : allPow2 8 0 (fun z => powFast z 256 == z) = true := by decide
      exact eq_of_beq (all256_spec _ hd b hb)
    rw [hb256]
  have hcomm : mulFast b (mulFast f (powFast u 4)) = mulFast f (powFast (mulFast (powFast b 64) u) 4) := by
    have hflt : f < 256 := by rcases hf with rfl | rfl | rfl | rfl <;> omega
    rw [hx4, ← mulFast_assoc b f _ hb hflt (powFast_lt256 _ _), mulFast_comm b f,
        mulFast_assoc f b _ hflt hb (powFast_lt256 _ _)]
  rw [hcomm]
  have hchk := all256_spec _ f4_u4_tr2_zero_on_H (mulFast (powFast b 64) u) (mulFast_lt256 _ _)
  simp only [hH, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  rcases hf with rfl | rfl | rfl | rfl
  · exact hchk.1.1.1
  · exact hchk.1.1.2
  · exact hchk.1.2
  · exact hchk.2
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

@[inline] def sig900 (q40 : Nat) : Nat :=
  mulFast 215 (sqFast (byteAt q40 0)) |||
  (mulFast 215 (sqFast (byteAt q40 1)) <<< 8) |||
  (mulFast 215 (sqFast (byteAt q40 2)) <<< 16) |||
  (mulFast 215 (sqFast (byteAt q40 3)) <<< 24) |||
  (mulFast 215 (sqFast (byteAt q40 4)) <<< 32)

@[inline] def sig900Inv (q40 : Nat) : Nat :=
  powFast (mulFast 214 (byteAt q40 0)) 128 |||
  (powFast (mulFast 214 (byteAt q40 1)) 128 <<< 8) |||
  (powFast (mulFast 214 (byteAt q40 2)) 128 <<< 16) |||
  (powFast (mulFast 214 (byteAt q40 3)) 128 <<< 24) |||
  (powFast (mulFast 214 (byteAt q40 4)) 128 <<< 32)

private theorem ph60_eq_from_q40_900 (c : Coeff60) (hc : c.valid) (h900 : c.a3 = 0 ∧ c.a4 = 215)
    (u : Nat) (hu : u < 256) :
    c.ph u = PH60_from_q40_900 (q40OfC c) (powFast c.a6 64) u := by
  rcases hc with ⟨h0, h1, h2, _, _, h5, h6, h7⟩
  have hba := byteAt_packQ40 c.a0 (c.a1 ^^^ powFast c.a6 64) c.a2 c.a5 c.a7 h0 (xor_lt256 h1 (powFast_lt256 _ _)) h2 h5 h7
  unfold Coeff60.ph PH60 Q60 PH60_from_q40_900 evalQrest q40OfC; dsimp only
  rw [h900.1, h900.2, hba.1, hba.2.1, hba.2.2.1, hba.2.2.2.1, hba.2.2.2.2]
  have h16 : powFast (c.a1 ^^^ powFast c.a6 64) 16 = powFast c.a1 16 ^^^ powFast (powFast c.a6 64) 16 := by
    simpa [show (1 <<< 4) = 16 from rfl] using powFast_pow2_xor 4 c.a1 (powFast c.a6 64) h1 (powFast_lt256 _ _)
  rw [h16, mulFast_xor_left c.a1 (powFast c.a6 64) _ h1 (powFast_lt256 _ _) (powFast_lt256 _ _),
      mulFast_xor_left _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
      show powFast 0 4 = 0 from by decide, mulFast_zero_left, ← k8_gauge_all c.a6 u h6 hu]
  simp only [Nat.xor_zero, Nat.zero_xor]
  have hr : mulFast (powFast c.a6 64) (powFast u 6) ^^^
            mulFast (powFast (powFast c.a6 64) 16) (powFast u 36) ^^^
            (mulFast (powFast c.a6 64) (powFast u 6) ^^^
             mulFast (powFast (powFast c.a6 64) 16) (powFast u 36) ^^^
             mulFast c.a6 (powFast u 12) ^^^
             mulFast (powFast c.a6 16) (powFast u 132)) =
            mulFast c.a6 (powFast u 12) ^^^ mulFast (powFast c.a6 16) (powFast u 132) := by
    have h1' : ∀ a b c d : Nat, (a ^^^ b) ^^^ (a ^^^ b ^^^ c ^^^ d) = c ^^^ d := fun a b c d => by
      have : (a ^^^ b) ^^^ (a ^^^ b ^^^ c ^^^ d) = (a ^^^ a) ^^^ (b ^^^ b) ^^^ (c ^^^ d) := by ac_rfl
      rw [this, Nat.xor_self, Nat.xor_self, Nat.zero_xor, Nat.zero_xor]
    exact h1' _ _ _ _
  have hgoal : (powFast u 21 ^^^
      (mulFast c.a0 (powFast u 24) ^^^ mulFast (powFast c.a0 4) (powFast u 33) ^^^
       (mulFast c.a1 (powFast u 6) ^^^ mulFast (powFast c.a6 64) (powFast u 6)) ^^^
       (mulFast (powFast c.a1 16) (powFast u 36) ^^^ mulFast (powFast (powFast c.a6 64) 16) (powFast u 36)) ^^^
       mulFast c.a2 (powFast u 48) ^^^ mulFast (powFast c.a2 4) (powFast u 129) ^^^
       mulFast c.a5 (powFast u 9) ^^^ mulFast (powFast c.a5 64) (powFast u 18) ^^^
       mulFast c.a7 (powFast u 3) ^^^ mulFast (powFast c.a7 64) (powFast u 144)) ^^^
      mulFast 215 (powFast u 72) ^^^
      (mulFast (powFast c.a6 64) (powFast u 6) ^^^ mulFast (powFast (powFast c.a6 64) 16) (powFast u 36) ^^^
       mulFast c.a6 (powFast u 12) ^^^ mulFast (powFast c.a6 16) (powFast u 132))) =
      powFast u 21 ^^^
      (mulFast c.a0 (powFast u 24) ^^^ mulFast (powFast c.a0 4) (powFast u 33) ^^^
       mulFast c.a1 (powFast u 6) ^^^ mulFast (powFast c.a1 16) (powFast u 36) ^^^
       mulFast c.a2 (powFast u 48) ^^^ mulFast (powFast c.a2 4) (powFast u 129) ^^^
       mulFast 215 (powFast u 72) ^^^
       mulFast c.a5 (powFast u 9) ^^^ mulFast (powFast c.a5 64) (powFast u 18) ^^^
       mulFast c.a7 (powFast u 3) ^^^ mulFast (powFast c.a7 64) (powFast u 144) ^^^
       (mulFast (powFast c.a6 64) (powFast u 6) ^^^ mulFast (powFast (powFast c.a6 64) 16) (powFast u 36) ^^^
        (mulFast (powFast c.a6 64) (powFast u 6) ^^^ mulFast (powFast (powFast c.a6 64) 16) (powFast u 36) ^^^
         mulFast c.a6 (powFast u 12) ^^^ mulFast (powFast c.a6 16) (powFast u 132)))) := by ac_rfl
  rw [hgoal, hr]; ac_rfl

private theorem wtH_PH_eq_wtH_q40_900 (c : Coeff60) (hc : c.valid) (h900 : c.a3 = 0 ∧ c.a4 = 215)
    (b : Nat) (hb : b < 256) :
    wtH_PH c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 b = wtH_q40_900 (q40OfC c) b := by
  unfold wtH_PH wtH_q40_900
  apply sumFin_congr; intro j _; dsimp only
  have hlgs : LGStar c.a3 c.a4 b = mulFast (powFast b 64) 214 := by
    unfold LGStar; rw [h900.1, h900.2]
    simp only [show powFast 0 8 = 0 from by decide, show powFast 0 2 = 0 from by decide,
               show powFast 215 32 = 214 from by decide, mulFast_zero_right, Nat.zero_xor, Nat.xor_zero]
  have hH_eq : isTr4Zero (mulFast (LGStar c.a3 c.a4 b) (mu85 j)) = isTr4Zero (mulFast (powFast b 64) (mu85 j)) := by
    rw [hlgs, mulFast_comm (powFast b 64) 214, mulFast_assoc 214 (powFast b 64) (mu85 j) (by omega) (powFast_lt256 _ _) (expAt_lt256 _),
        isTr4Zero_eq _ (mulFast_lt256 _ _), isTr4Zero_eq _ (mulFast_lt256 _ _),
        tr4_f4_mul 214 _ (Or.inr (Or.inl rfl)) (mulFast_lt256 _ _)]
    by_cases h0 : tr4 (mulFast (powFast b 64) (mu85 j)) = 0
    · simp [h0, mulFast_zero_right]
    · have hnz := mulFast_nz 214 _ (by omega) (tr4_lt256 _ (mulFast_lt256 _ _)) (by omega) h0
      simp [beq_false_of_ne h0, beq_false_of_ne hnz]
  rw [hH_eq]
  cases hH : isTr4Zero (mulFast (powFast b 64) (mu85 j))
  · simp [hH]
  · simp only [hH, Bool.true_and]
    change (if tr2 (mulFast b (c.ph (mu85 j))) then 1 else 0) = _
    rw [ph60_eq_from_q40_900 c hc h900 (mu85 j) (expAt_lt256 _)]
    unfold PH60_from_q40_900
    have h215 : mulFast 215 (powFast (mu85 j) 72) = powFast (mu85 j) 72 ^^^ mulFast 214 (powFast (mu85 j) 72) := by
      have h1 : (215 : Nat) = 1 ^^^ 214 := by decide
      rw [h1, mulFast_xor_left 1 214 _ (by omega) (by omega) (powFast_lt256 _ _), mulFast_one_left _ (powFast_lt256 _ _)]
    rw [h215]
    have hre : powFast (mu85 j) 21 ^^^ evalQrest (q40OfC c) (mu85 j) ^^^
               (powFast (mu85 j) 72 ^^^ mulFast 214 (powFast (mu85 j) 72)) ^^^
               mulFast (tr4 (mulFast (powFast c.a6 64) (sqFast (mu85 j)))) (powFast (mu85 j) 4) =
               (evalQrest (q40OfC c) (mu85 j) ^^^ mulFast 214 (powFast (mu85 j) 72)) ^^^
               ((powFast (mu85 j) 21 ^^^ powFast (mu85 j) 72) ^^^
                mulFast (tr4 (mulFast (powFast c.a6 64) (sqFast (mu85 j)))) (powFast (mu85 j) 4)) := by ac_rfl
    have hev_lt : evalQrest (q40OfC c) (mu85 j) ^^^ mulFast 214 (powFast (mu85 j) 72) < 256 := by
      apply xor_lt256 _ (mulFast_lt256 _ _); unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
    rw [hre,
        mulFast_xor_right b _ _ hb hev_lt (xor_lt256 (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (mulFast_lt256 _ _)),
        mulFast_xor_right b _ _ hb (xor_lt256 (powFast_lt256 _ _) (powFast_lt256 _ _)) (mulFast_lt256 _ _),
        tr2_xor _ _ (mulFast_lt256 _ _) (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)),
        tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)]
    have h21_72 : tr2 (mulFast b (powFast (mu85 j) 21 ^^^ powFast (mu85 j) 72)) = false := by
      have hu := all256_spec _ u21_xor_u72_in_f4_u4 (mu85 j) (expAt_lt256 _)
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hu
      rw [hu.2]
      exact tr2_b_f4_u4_eq_false b (mu85 j) _ hb (expAt_lt256 _) hH (by rcases hu.1 with ((h | h) | h) | h <;> simp [h])
    have hk8 : tr2 (mulFast b (mulFast (tr4 (mulFast (powFast c.a6 64) (sqFast (mu85 j)))) (powFast (mu85 j) 4))) = false := by
      have htr_f4 : ∀ x, x < 256 → tr4 x = 0 ∨ tr4 x = 1 ∨ tr4 x = 214 ∨ tr4 x = 215 := fun x hx => by
        have hd : allPow2 8 0 (fun z => let t := tr4 z; (t == 0) || (t == 1) || (t == 214) || (t == 215)) = true := by decide
        have h := all256_spec _ hd x hx; simp only [Bool.or_eq_true, beq_iff_eq] at h
        rcases h with ((h | h) | h) | h <;> simp [h]
      exact tr2_b_f4_u4_eq_false b (mu85 j) _ hb (expAt_lt256 _) hH (htr_f4 _ (mulFast_lt256 _ _))
    rw [h21_72, hk8]; simp

private theorem cntM0_eq_M0_q40_900 (c : Coeff60) (hc : c.valid) (h900 : c.a3 = 0 ∧ c.a4 = 215) :
    cntM0 c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 = M0_q40_900 (q40OfC c) := by
  unfold cntM0 M0_q40_900; apply sumNatPow2_congr; intro b _ hb
  by_cases hb0 : b = 0
  · simp [hb0]
  · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte, wtH_PH_eq_wtH_q40_900 c hc h900 b (by simpa using hb)]

private theorem cntN40nz_eq_q40_900 (c : Coeff60) (hc : c.valid) (h900 : c.a3 = 0 ∧ c.a4 = 215) :
    cntN40nz c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 = cntN40nz_q40_900 (q40OfC c) (powFast c.a6 64) := by
  unfold cntN40nz cntN40nz_q40_900; apply sumNatPow2_congr; intro b _ _
  by_cases hb0 : b = 0
  · simp [hb0]
  · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte]
    have hw : wt85_PH c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 b = wt85_q40_900 (q40OfC c) (powFast c.a6 64) b := by
      unfold wt85_PH wt85_q40_900; apply sumFin_congr; intro j _
      change (if tr2 (mulFast b (c.ph (mu85 j))) then 1 else 0) = _
      rw [ph60_eq_from_q40_900 c hc h900 (mu85 j) (expAt_lt256 _)]
    have hz : isZlamB c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 b = isZlamB_q40_900 (q40OfC c) (powFast c.a6 64) b := by
      unfold isZlamB isZlamB_q40_900 isZlam; dsimp only
      change (c.ph (mu85 ((logAt b * 58) % 85)) == _) = _
      rw [ph60_eq_from_q40_900 c hc h900 (mu85 ((logAt b * 58) % 85)) (mu85_lt256 _)]
      have hlg : LG c.a3 c.a4 (mu85 ((logAt b * 58) % 85)) = mulFast 214 (powFast (mu85 ((logAt b * 58) % 85)) 4) := by
        unfold LG; rw [h900.1, h900.2]
        simp only [show powFast 0 128 = 0 from by decide, show powFast 0 2 = 0 from by decide,
                   show powFast 215 128 = 214 from by decide, mulFast_zero_left, Nat.zero_xor, Nat.xor_zero]
      rw [hlg]
    rw [hw, hz]

/-! ## Section 2: Exact `Sp(4, 4) = <T_1, S_17>` Invariance on `0x900` -/

@[inline] def applyOpC (op : Nat) (c : Coeff60) : Coeff60 :=
  if op == 0 then t1C c else scaleC (5 * (17 - (op % 17))) c

@[inline] def applyOpB (op b : Nat) : Nat :=
  if op == 0 then T1 b else mulFast (powFast (mu85 ((5 * op) % 85)) 64) b

def applyWordC : List Nat → Coeff60 → Coeff60
  | [], c => c
  | op :: rest, c => applyWordC rest (applyOpC op c)

def applyWordB : List Nat → Nat → Nat
  | [], b => b
  | op :: rest, b => applyWordB rest (applyOpB op b)

private theorem T1_self_adj_and_H :
    allPow2 3 0 (fun b1 => allPow2 3 0 (fun b2 =>
      let x := 1 <<< b1; let y := 1 <<< b2
      (tr2 (mulFast (T1 x) (T1 y)) == tr2 (mulFast x y)) &&
      (tr4 (mulFast (powFast (T1 x) 64) (T1 y)) == tr4 (mulFast (powFast x 64) y)))) = true := by
  decide

private theorem shl_lt256 (m : Nat) (hm : m < 8) : 1 <<< m < 256 := by
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem T1_tr2_and_tr4_H (b y : Nat) (hb : b < 256) (hy : y < 256) :
    tr2 (mulFast (T1 b) (T1 y)) = tr2 (mulFast b y) ∧
    isTr4Zero (mulFast (powFast (T1 b) 64) (T1 y)) = isTr4Zero (mulFast (powFast b 64) y) := by
  have hp64 : ∀ u v, u < 256 → v < 256 → powFast (u ^^^ v) 64 = powFast u 64 ^^^ powFast v 64 := fun u v hu hv => by
    simpa [show (1 <<< 6) = 64 from rfl] using powFast_pow2_xor 6 u v hu hv
  have hT1_0 : T1 0 = 0 := by decide
  have htr2_eq : ∀ u v, u < 256 → v < 256 → tr2 (mulFast (T1 u) (T1 v)) = tr2 (mulFast u v) := by
    intro u v hu hv
    have hbit : ∀ b1 v', b1 < 8 → v' < 256 → tr2 (mulFast (T1 (1 <<< b1)) (T1 v')) = tr2 (mulFast (1 <<< b1) v') := by
      intro b1 v' hb1 hv'
      have hlin : ∀ k z, k ≤ 8 → z < 1 <<< k → tr2 (mulFast (T1 (1 <<< b1)) (T1 z)) = tr2 (mulFast (1 <<< b1) z) := by
        intro k; induction k with
        | zero => intro z _ hz; have hz0 : z = 0 := by have : 1 <<< 0 = 1 := rfl; omega
                  subst hz0; simp [hT1_0, mulFast]
        | succ k ih =>
          intro z hk hz
          have hsh : 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
          by_cases hlt : z < 1 <<< k
          · exact ih z (by omega) hlt
          · have hk256 : 1 <<< k < 256 := shl_lt256 k (by omega)
            have hlo : z - (1 <<< k) < 1 <<< k := by omega
            have hlo256 : z - (1 <<< k) < 256 := by omega
            have hzeq : z = (z - (1 <<< k)) ^^^ (1 <<< k) := by
              have hchk : allPow2 8 0 (fun w => allPow2 3 0 (fun bi => (w >= 1 <<< bi) || ((w + (1 <<< bi)) == (w ^^^ (1 <<< bi))))) = true := by decide
              have h1 := allPow2_spec 3 0 _ (all256_spec _ hchk (z - (1 <<< k)) hlo256) k (Nat.zero_le _) (by omega)
              simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
              rcases h1 with hge | heq
              · omega
              · rw [← heq]; omega
            have hb1_lt : 1 <<< b1 < 256 := shl_lt256 b1 hb1
            rw [hzeq, T1_xor _ _ hlo256 hk256,
                mulFast_xor_right _ _ _ (T1_lt256 _) (T1_lt256 _) (T1_lt256 _),
                mulFast_xor_right _ _ _ hb1_lt hlo256 hk256,
                tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _),
                tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _), ih _ (by omega) hlo]
            have hbb := allPow2_spec 3 0 _ (allPow2_spec 3 0 _ T1_self_adj_and_H b1 (Nat.zero_le _) (by omega)) k (Nat.zero_le _) (by omega)
            simp only [Bool.and_eq_true, beq_iff_eq] at hbb; rw [hbb.1]
      exact hlin 8 v' (Nat.le_refl _) (by simpa using hv')
    have hlin2 : ∀ k z, k ≤ 8 → z < 1 <<< k → tr2 (mulFast (T1 z) (T1 v)) = tr2 (mulFast z v) := by
      intro k; induction k with
      | zero => intro z _ hz; have hz0 : z = 0 := by have : 1 <<< 0 = 1 := rfl; omega
                subst hz0; simp [hT1_0, mulFast]
      | succ k ih =>
        intro z hk hz
        have hsh : 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
        by_cases hlt : z < 1 <<< k
        · exact ih z (by omega) hlt
        · have hk256 : 1 <<< k < 256 := shl_lt256 k (by omega)
          have hlo : z - (1 <<< k) < 1 <<< k := by omega
          have hlo256 : z - (1 <<< k) < 256 := by omega
          have hzeq : z = (z - (1 <<< k)) ^^^ (1 <<< k) := by
            have hchk : allPow2 8 0 (fun w => allPow2 3 0 (fun bi => (w >= 1 <<< bi) || ((w + (1 <<< bi)) == (w ^^^ (1 <<< bi))))) = true := by decide
            have h1 := allPow2_spec 3 0 _ (all256_spec _ hchk (z - (1 <<< k)) hlo256) k (Nat.zero_le _) (by omega)
            simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
            rcases h1 with hge | heq
            · omega
            · rw [← heq]; omega
          rw [hzeq, T1_xor _ _ hlo256 hk256,
              mulFast_xor_left _ _ _ (T1_lt256 _) (T1_lt256 _) (T1_lt256 _),
              mulFast_xor_left _ _ _ hlo256 hk256 hv,
              tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _),
              tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _), ih _ (by omega) hlo, hbit k v (by omega) hv]
    exact hlin2 8 u (Nat.le_refl _) (by simpa using hu)
  have htr4_eq : ∀ u v, u < 256 → v < 256 → tr4 (mulFast (powFast (T1 u) 64) (T1 v)) = tr4 (mulFast (powFast u 64) v) := by
    intro u v hu hv
    have hbit : ∀ b1 v', b1 < 8 → v' < 256 → tr4 (mulFast (powFast (T1 (1 <<< b1)) 64) (T1 v')) = tr4 (mulFast (powFast (1 <<< b1) 64) v') := by
      intro b1 v' hb1 hv'
      apply lin_lift_8 (fun z => tr4 (mulFast (powFast (T1 (1 <<< b1)) 64) (T1 z))) (fun z => tr4 (mulFast (powFast (1 <<< b1) 64) z))
        (by simp [hT1_0, mulFast, tr4, powFast]) (by simp [mulFast, tr4, powFast])
        (fun x y hx hy => by dsimp only; rw [T1_xor x y hx hy, mulFast_xor_right _ _ _ (powFast_lt256 _ _) (T1_lt256 _) (T1_lt256 _), tr4_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)])
        (fun x y hx hy => by dsimp only; rw [mulFast_xor_right _ _ _ (powFast_lt256 _ _) hx hy, tr4_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)])
        (fun b2 hb2 => by
          have hbb := allPow2_spec 3 0 _ (allPow2_spec 3 0 _ T1_self_adj_and_H b1 (Nat.zero_le _) (by omega)) b2 (Nat.zero_le _) (by omega)
          simp only [Bool.and_eq_true, beq_iff_eq] at hbb; exact hbb.2)
        v' hv'
    apply lin_lift_8 (fun z => tr4 (mulFast (powFast (T1 z) 64) (T1 v))) (fun z => tr4 (mulFast (powFast z 64) v))
      (by simp [hT1_0, powFast, mulFast, tr4]) (by simp [powFast, mulFast, tr4])
      (fun x y hx hy => by dsimp only; rw [T1_xor x y hx hy, hp64 _ _ (T1_lt256 _) (T1_lt256 _), mulFast_xor_left _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (T1_lt256 _), tr4_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)])
      (fun x y hx hy => by dsimp only; rw [hp64 x y hx hy, mulFast_xor_left _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) hv, tr4_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)])
      (fun b1 hb1 => hbit b1 v hb1 hv) u hu
  refine ⟨htr2_eq b y hb hy, ?_⟩
  rw [isTr4Zero_eq _ (mulFast_lt256 _ _), isTr4Zero_eq _ (mulFast_lt256 _ _), htr4_eq b y hb hy]

private theorem applyOpB_lt256 (op b : Nat) : applyOpB op b < 256 := by
  unfold applyOpB; split; · exact T1_lt256 b
  · exact mulFast_lt256 _ _

private theorem applyOpB_nz (op b : Nat) (hb1 : 1 ≤ b) (hb2 : b < 256) :
    1 ≤ applyOpB op b ∧ applyOpB op b < 256 := by
  refine ⟨?_, applyOpB_lt256 op b⟩
  unfold applyOpB; split
  · have h := all256_spec _ T1_basic_props b hb2
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hnz : T1 b ≠ 0 := by
      intro hz
      have hbeq : (b == 0) = true := by rw [← h.1.1.2, hz]; rfl
      have := eq_of_beq hbeq; omega
    omega
  · have hu : powFast (mu85 ((5 * op) % 85)) 64 ≠ 0 := by
      have hd : allPow2 7 0 (fun j => (j >= 85) || (powFast (mu85 j) 64 != 0)) = true := by decide
      have h := allPow2_spec 7 0 _ hd ((5 * op) % 85) (Nat.zero_le _) (by have := Nat.mod_lt (5 * op) (by omega : 85 > 0); omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
      rcases h with hge | hnz; · have := Nat.mod_lt (5 * op) (by omega : 85 > 0); omega
      · exact hnz
    have hnz := mulFast_nz _ b (powFast_lt256 _ _) hb2 hu (by omega)
    omega

private theorem applyOpB_inj (op b1 b2 : Nat) (h1 : 1 ≤ b1) (h2 : b1 < 256) (h3 : 1 ≤ b2) (h4 : b2 < 256)
    (heq : applyOpB op b1 = applyOpB op b2) : b1 = b2 := by
  unfold applyOpB at heq; split at heq
  · have hinv : ∀ x, x < 256 → T1 (T1 x) = x := fun x hx => by
      have h := all256_spec _ T1_basic_props x hx; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1
    have := congrArg T1 heq; rwa [hinv b1 h2, hinv b2 h4] at this
  · have hu : powFast (mu85 ((5 * op) % 85)) 64 ≠ 0 := by
      have hd : allPow2 7 0 (fun j => (j >= 85) || (powFast (mu85 j) 64 != 0)) = true := by decide
      have h := allPow2_spec 7 0 _ hd ((5 * op) % 85) (Nat.zero_le _) (by have := Nat.mod_lt (5 * op) (by omega : 85 > 0); omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
      rcases h with hge | hnz; · have := Nat.mod_lt (5 * op) (by omega : 85 > 0); omega
      · exact hnz
    by_cases hxy : b1 = b2; · exact hxy
    · have h0 : mulFast (powFast (mu85 ((5 * op) % 85)) 64) (b1 ^^^ b2) = 0 := by
        rw [mulFast_xor_right _ b1 b2 (powFast_lt256 _ _) h2 h4, heq, Nat.xor_self]
      have hxynz : b1 ^^^ b2 ≠ 0 := fun hz => hxy (by
        calc b1 = b1 ^^^ (b2 ^^^ b2) := by rw [Nat.xor_self, Nat.xor_zero]
          _ = (b1 ^^^ b2) ^^^ b2 := by rw [Nat.xor_assoc]
          _ = b2 := by rw [hz, Nat.zero_xor])
      exact False.elim (mulFast_nz _ _ (powFast_lt256 _ _) (xor_lt256 h2 h4) hu hxynz h0)

private theorem applyOpC_preserves (op : Nat) (c : Coeff60) (hc : c.valid)
    (hG : c.a3 = 0 ∧ c.a4 = 215)
    (hzf : ∀ k, k < 85 → c.ph (mu85 k) ≠ 0) :
    (applyOpC op c).valid ∧
    ((applyOpC op c).a3 = 0 ∧ (applyOpC op c).a4 = 215) ∧
    (∀ k, k < 85 → (applyOpC op c).ph (mu85 k) ≠ 0) ∧
    (∀ b, 1 ≤ b → b < 256 →
      wtH_PH (applyOpC op c).a0 (applyOpC op c).a1 (applyOpC op c).a2 (applyOpC op c).a3 (applyOpC op c).a4 (applyOpC op c).a5 (applyOpC op c).a6 (applyOpC op c).a7 (applyOpB op b) =
      wtH_PH c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 b) ∧
    (cntM0 (applyOpC op c).a0 (applyOpC op c).a1 (applyOpC op c).a2 (applyOpC op c).a3 (applyOpC op c).a4 (applyOpC op c).a5 (applyOpC op c).a6 (applyOpC op c).a7 =
     cntM0 c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7) ∧
    (cntN40nz (applyOpC op c).a0 (applyOpC op c).a1 (applyOpC op c).a2 (applyOpC op c).a3 (applyOpC op c).a4 (applyOpC op c).a5 (applyOpC op c).a6 (applyOpC op c).a7 = cntN40nz c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7) := by
  have hwt_m0 : ∀ (c' : Coeff60),
      (∀ b, 1 ≤ b → b < 256 →
        wtH_PH c'.a0 c'.a1 c'.a2 c'.a3 c'.a4 c'.a5 c'.a6 c'.a7 (applyOpB op b) =
        wtH_PH c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 b) →
      cntM0 c'.a0 c'.a1 c'.a2 c'.a3 c'.a4 c'.a5 c'.a6 c'.a7 = cntM0 c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 := by
    intro c' hwt
    unfold cntM0
    rw [← sumNatPow2_nz_perm (applyOpB op) (fun b => if wtH_PH c'.a0 c'.a1 c'.a2 c'.a3 c'.a4 c'.a5 c'.a6 c'.a7 b == 0 then 1 else 0)
          (fun b h1 h2 => applyOpB_nz op b h1 h2) (fun b1 b2 h1 h2 h3 h4 heq => applyOpB_inj op b1 b2 h1 h2 h3 h4 heq)]
    apply sumNatPow2_congr; intro b _ hb
    by_cases hb0 : b = 0
    · simp [hb0]
    · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte, hwt b (by omega) (by simpa using hb)]
  unfold applyOpC
  by_cases hop : op = 0
  · subst hop; simp only [beq_self_eq_true, ↓reduceIte]
    have hG' : (t1C c).a3 = 0 ∧ (t1C c).a4 = 215 := by
      unfold t1C; dsimp only; rw [hG.1, hG.2]; decide
    have hpi_spec : ∀ k, k < 85 → t1Pi k < 85 ∧ t1Pi (t1Pi k) = k ∧
        (t1Sc k = 1 ∨ t1Sc k = 214 ∨ t1Sc k = 215) ∧ T1 (mu85 k) = mulFast (t1Sc k) (mu85 (t1Pi k)) := by
      intro k hk
      have h := allPow2_spec 7 0 _ t1_pi_sound.2 k (Nat.zero_le _) (by omega)
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with hge | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; · omega
      · exact ⟨h1, h2, by rcases h3 with (x | x) | x <;> simp [x], h4⟩
    have hph_pi : ∀ k, k < 85 → (t1C c).ph (mu85 k) = T1 (c.ph (mu85 (t1Pi k))) := fun k hk => by
      have hp := hpi_spec k hk
      rw [(t1C_ph_and_lg c hc (mu85 k) (expAt_lt256 _)).1, hp.2.2.2, PH60_f4_invariant c (t1Sc k) (mu85 (t1Pi k)) hp.2.2.1 (expAt_lt256 _)]
    have hzf' : ∀ k, k < 85 → (t1C c).ph (mu85 k) ≠ 0 := by
      intro k hk; rw [hph_pi k hk]
      have h := all256_spec _ T1_basic_props (c.ph (mu85 (t1Pi k))) (PH60_lt256 _ _ _ _ _ _ _ _ _)
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      intro hz; have hbeq : (c.ph (mu85 (t1Pi k)) == 0) = true := by rw [← h.1.1.2, hz]; rfl
      exact hzf (t1Pi k) (hpi_spec k hk).1 (eq_of_beq hbeq)
    have hwtH : ∀ b, 1 ≤ b → b < 256 →
        wtH_PH (t1C c).a0 (t1C c).a1 (t1C c).a2 (t1C c).a3 (t1C c).a4 (t1C c).a5 (t1C c).a6 (t1C c).a7 (applyOpB 0 b) =
        wtH_PH c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 b := by
      intro b hb1 hb2
      unfold applyOpB; simp only [beq_self_eq_true, ↓reduceIte]
      unfold wtH_PH; conv => rhs; rw [← sumFin_perm 85 t1Pi _ t1_pi_sound.1]
      apply sumFin_congr; intro k hk; dsimp only
      have hp := hpi_spec k hk
      have hlgs : ∀ d : Coeff60, d.a3 = 0 ∧ d.a4 = 215 → ∀ x, x < 256 →
          isTr4Zero (mulFast (LGStar d.a3 d.a4 x) (mu85 k)) = isTr4Zero (mulFast (powFast x 64) (mu85 k)) := fun d hd x _ => by
        unfold LGStar; rw [hd.1, hd.2]
        simp only [show powFast 0 8 = 0 from by decide, show powFast 0 2 = 0 from by decide, show powFast 215 32 = 214 from by decide, mulFast_zero_right, Nat.zero_xor, Nat.xor_zero]
        rw [mulFast_comm (powFast x 64) 214, mulFast_assoc 214 (powFast x 64) (mu85 k) (by omega) (powFast_lt256 _ _) (expAt_lt256 _),
            isTr4Zero_eq _ (mulFast_lt256 _ _), isTr4Zero_eq _ (mulFast_lt256 _ _),
            tr4_f4_mul 214 _ (Or.inr (Or.inl rfl)) (mulFast_lt256 _ _)]
        by_cases h0 : tr4 (mulFast (powFast x 64) (mu85 k)) = 0
        · simp [h0, mulFast_zero_right]
        · have hnz := mulFast_nz 214 _ (by omega) (tr4_lt256 _ (mulFast_lt256 _ _)) (by omega) h0
          simp [beq_false_of_ne h0, beq_false_of_ne hnz]
      have hlgs2 : ∀ d : Coeff60, d.a3 = 0 ∧ d.a4 = 215 → ∀ x, x < 256 →
          isTr4Zero (mulFast (LGStar d.a3 d.a4 x) (mu85 (t1Pi k))) = isTr4Zero (mulFast (powFast x 64) (mu85 (t1Pi k))) := fun d hd x _ => by
        unfold LGStar; rw [hd.1, hd.2]
        simp only [show powFast 0 8 = 0 from by decide, show powFast 0 2 = 0 from by decide, show powFast 215 32 = 214 from by decide, mulFast_zero_right, Nat.zero_xor, Nat.xor_zero]
        rw [mulFast_comm (powFast x 64) 214, mulFast_assoc 214 (powFast x 64) (mu85 (t1Pi k)) (by omega) (powFast_lt256 _ _) (expAt_lt256 _),
            isTr4Zero_eq _ (mulFast_lt256 _ _), isTr4Zero_eq _ (mulFast_lt256 _ _),
            tr4_f4_mul 214 _ (Or.inr (Or.inl rfl)) (mulFast_lt256 _ _)]
        by_cases h0 : tr4 (mulFast (powFast x 64) (mu85 (t1Pi k))) = 0
        · simp [h0, mulFast_zero_right]
        · have hnz := mulFast_nz 214 _ (by omega) (tr4_lt256 _ (mulFast_lt256 _ _)) (by omega) h0
          simp [beq_false_of_ne h0, beq_false_of_ne hnz]
      rw [hlgs (t1C c) hG' (T1 b) (T1_lt256 _), hlgs2 c hG b hb2]
      have hH_t1 : isTr4Zero (mulFast (powFast (T1 b) 64) (mu85 k)) = isTr4Zero (mulFast (powFast b 64) (mu85 (t1Pi k))) := by
        have hinv : T1 (T1 (mu85 k)) = mu85 k := by
          have h := all256_spec _ T1_basic_props (mu85 k) (expAt_lt256 _); simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1
        rw [← hinv, (T1_tr2_and_tr4_H b (T1 (mu85 k)) hb2 (T1_lt256 _)).2, hp.2.2.2,
            mulFast_comm (t1Sc k) (mu85 (t1Pi k)), ← mulFast_assoc (powFast b 64) (mu85 (t1Pi k)) (t1Sc k) (powFast_lt256 _ _) (expAt_lt256 _) (by rcases hp.2.2.1 with h | h | h <;> rw [h] <;> omega),
            mulFast_comm _ (t1Sc k), isTr4Zero_eq _ (mulFast_lt256 _ _), isTr4Zero_eq _ (mulFast_lt256 _ _),
            tr4_f4_mul (t1Sc k) _ hp.2.2.1 (mulFast_lt256 _ _)]
        by_cases h0 : tr4 (mulFast (powFast b 64) (mu85 (t1Pi k))) = 0
        · simp [h0, mulFast_zero_right]
        · have hsclt : t1Sc k < 256 := by rcases hp.2.2.1 with h | h | h <;> rw [h] <;> omega
          have hscnz : t1Sc k ≠ 0 := by rcases hp.2.2.1 with h | h | h <;> rw [h] <;> omega
          have hnz := mulFast_nz (t1Sc k) _ hsclt (tr4_lt256 _ (mulFast_lt256 _ _)) hscnz h0
          simp [beq_false_of_ne h0, beq_false_of_ne hnz]
      have htr2_t1 : tr2 (mulFast (T1 b) ((t1C c).ph (mu85 k))) = tr2 (mulFast b (c.ph (mu85 (t1Pi k)))) := by
        rw [hph_pi k hk, (T1_tr2_and_tr4_H b (c.ph (mu85 (t1Pi k))) hb2 (PH60_lt256 _ _ _ _ _ _ _ _ _)).1]
      change (if isTr4Zero _ && tr2 (mulFast (T1 b) ((t1C c).ph (mu85 k))) then 1 else 0) =
             (if isTr4Zero _ && tr2 (mulFast b (c.ph (mu85 (t1Pi k)))) then 1 else 0)
      rw [hH_t1, htr2_t1]
    have hn40 : cntN40nz (t1C c).a0 (t1C c).a1 (t1C c).a2 (t1C c).a3 (t1C c).a4 (t1C c).a5 (t1C c).a6 (t1C c).a7 =
                cntN40nz c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 := by
      unfold cntN40nz
      rw [← sumNatPow2_nz_perm (applyOpB 0) (fun b => if (wt85_PH (t1C c).a0 (t1C c).a1 (t1C c).a2 (t1C c).a3 (t1C c).a4 (t1C c).a5 (t1C c).a6 (t1C c).a7 b == 40) && !(isZlamB (t1C c).a0 (t1C c).a1 (t1C c).a2 (t1C c).a3 (t1C c).a4 (t1C c).a5 (t1C c).a6 (t1C c).a7 b) then 1 else 0)
            (fun b h1 h2 => applyOpB_nz 0 b h1 h2) (fun b1 b2 h1 h2 h3 h4 heq => applyOpB_inj 0 b1 b2 h1 h2 h3 h4 heq)]
      apply sumNatPow2_congr; intro b _ hb
      by_cases hb0 : b = 0
      · simp [hb0]
      · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte, applyOpB, beq_self_eq_true]
        have hb2 : b < 256 := by simpa using hb
        have hw85 : wt85_PH (t1C c).a0 (t1C c).a1 (t1C c).a2 (t1C c).a3 (t1C c).a4 (t1C c).a5 (t1C c).a6 (t1C c).a7 (T1 b) =
                    wt85_PH c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 b := by
          unfold wt85_PH; conv => rhs; rw [← sumFin_perm 85 t1Pi _ t1_pi_sound.1]
          apply sumFin_congr; intro k hk
          change (if tr2 (mulFast (T1 b) ((t1C c).ph (mu85 k))) then 1 else 0) =
                 (if tr2 (mulFast b (c.ph (mu85 (t1Pi k)))) then 1 else 0)
          rw [hph_pi k hk, (T1_tr2_and_tr4_H b (c.ph (mu85 (t1Pi k))) hb2 (PH60_lt256 _ _ _ _ _ _ _ _ _)).1]
        have hiz : isZlamB (t1C c).a0 (t1C c).a1 (t1C c).a2 (t1C c).a3 (t1C c).a4 (t1C c).a5 (t1C c).a6 (t1C c).a7 (T1 b) =
                   isZlamB c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 b := by
          -- Both check `c'.ph u_k == cc * LG(u_k)` where `b = cc * u_k^64`, and `T1` transports `b = cc * u_k^64` to `T1 b = (cc * t1Sc k) * u_{t1Pi k}^64`!
          have hd_iz : allPow2 8 0 (fun x => (x == 0) ||
            (let k := (logAt x * 58) % 85
             let u := mu85 k
             let cc := if x == mulFast 1 (powFast u 64) then 1 else if x == mulFast 214 (powFast u 64) then 214 else 215
             let kt := (logAt (T1 x) * 58) % 85
             let ut := mu85 kt
             let cct := if T1 x == mulFast 1 (powFast ut 64) then 1 else if T1 x == mulFast 214 (powFast ut 64) then 214 else 215
             (kt == t1Pi k) &&
             (T1 (mulFast cc (mulFast 214 (powFast u 4))) == mulFast cct (mulFast 214 (powFast ut 4))))) = true := by decide
          have hxb := all256_spec _ hd_iz b hb2
          simp only [beq_false_of_ne hb0, Bool.false_or, Bool.and_eq_true] at hxb
          unfold isZlamB isZlam; dsimp only
          change ((t1C c).ph (mu85 ((logAt (T1 b) * 58) % 85)) == mulFast _ (LG (t1C c).a3 (t1C c).a4 _)) =
                 (c.ph (mu85 ((logAt b * 58) % 85)) == mulFast _ (LG c.a3 c.a4 _))
          have hlg_eq : ∀ (d : Coeff60) u, d.a3 = 0 ∧ d.a4 = 215 → LG d.a3 d.a4 u = mulFast 214 (powFast u 4) := fun d u hd => by
            unfold LG; rw [hd.1, hd.2]
            simp only [show powFast 0 128 = 0 from by decide, show powFast 0 2 = 0 from by decide,
                       show powFast 215 128 = 214 from by decide, mulFast_zero_left, Nat.zero_xor, Nat.xor_zero]
          have hxb1 := eq_of_beq hxb.1
          have hxb2 := eq_of_beq hxb.2
          rw [hlg_eq (t1C c) _ hG', hlg_eq c _ hG, ← hxb2,
              hph_pi _ (Nat.mod_lt _ (by omega)), hxb1, (hpi_spec ((logAt b * 58) % 85) (Nat.mod_lt _ (by omega))).2.1]
          let cc := if b == mulFast 1 (powFast (mu85 ((logAt b * 58) % 85)) 64) then 1
                    else if b == mulFast 214 (powFast (mu85 ((logAt b * 58) % 85)) 64) then 214 else 215
          let rhs := mulFast cc (mulFast 214 (powFast (mu85 ((logAt b * 58) % 85)) 4))
          change (T1 (c.ph (mu85 ((logAt b * 58) % 85))) == T1 rhs) = (c.ph (mu85 ((logAt b * 58) % 85)) == rhs)
          by_cases heq : c.ph (mu85 ((logAt b * 58) % 85)) = rhs
          · simp [heq]
          · have hinv : ∀ x, x < 256 → T1 (T1 x) = x := fun x hx => by
              have h := all256_spec _ T1_basic_props x hx; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1
            have hne : T1 (c.ph (mu85 ((logAt b * 58) % 85))) ≠ T1 rhs := fun h => heq (by
              have h2 := congrArg T1 h
              have hlt1 : c.ph (mu85 ((logAt b * 58) % 85)) < 256 := PH60_lt256 _ _ _ _ _ _ _ _ _
              have hlt2 : rhs < 256 := mulFast_lt256 _ _
              rwa [hinv _ hlt1, hinv _ hlt2] at h2)
            simp [beq_false_of_ne heq, beq_false_of_ne hne]
        rw [hw85, hiz]
    exact ⟨t1C_valid c hc, hG', hzf', hwtH, hwt_m0 (t1C c) hwtH, hn40⟩
  · simp only [beq_false_of_ne hop, Bool.false_eq_true, ↓reduceIte]
    let s := 5 * (17 - (op % 17))
    have hG' : (scaleC s c).a3 = 0 ∧ (scaleC s c).a4 = 215 := by
      unfold scaleC; dsimp only; rw [hG.1, hG.2]
      have h51 : powFast (mu85 (s % 85)) 51 = 1 := by
        have hd : allPow2 5 0 (fun r => (r >= 17) || (powFast (mu85 ((5 * (17 - r)) % 85)) 51 == 1)) = true := by decide
        have h := allPow2_spec 5 0 _ hd (op % 17) (Nat.zero_le _) (by have := Nat.mod_lt op (by omega : 17 > 0); omega)
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        rcases h with hge | heq
        · have := Nat.mod_lt op (by omega : 17 > 0); omega
        · exact heq
      rw [h51, mulFast_zero_left, mulFast_one_right 215 (by omega)]; exact ⟨rfl, rfl⟩
    let s' := s % 85
    have hs' : s' < 85 := Nat.mod_lt _ (by omega)
    let us := mu85 s'
    let uinv := powFast us 64
    have huinv_lt : uinv < 256 := powFast_lt256 _ _
    have huinv_nz : uinv ≠ 0 := by
      have hd : allPow2 7 0 (fun j => (j >= 85) || (powFast (mu85 j) 64 != 0)) = true := by decide
      have h := allPow2_spec 7 0 _ hd s' (Nat.zero_le _) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
      rcases h with hge | hnz
      · omega
      · exact hnz
    have hsh : ∀ k, mulFast us (mu85 k) = mu85 ((k + s') % 85) := fun k => by
      have := mu85_shift k s' 1
      rw [powFast_one (mu85 ((k + s') % 85)) (mu85_lt256 _), powFast_one (mu85 s') (mu85_lt256 _), powFast_one (mu85 k) (mu85_lt256 _)] at this
      exact this.symm
    have hzf' : ∀ k, k < 85 → (scaleC s c).ph (mu85 k) ≠ 0 := fun k _ => by
      rw [(scaleC_ph_and_lg s c hc (mu85 k) (expAt_lt256 _)).1, hsh k]
      exact mulFast_nz _ _ huinv_lt (PH60_lt256 _ _ _ _ _ _ _ _ _) huinv_nz (hzf _ (Nat.mod_lt _ (by omega)))
    have hprod1 : mulFast (powFast (mu85 ((5 * op) % 85)) 64) uinv = 1 := by
      have hd : allPow2 5 0 (fun r => (r >= 17) ||
        (mulFast (powFast (mu85 ((5 * r) % 85)) 64) (powFast (mu85 ((5 * (17 - r)) % 85)) 64) == 1)) = true := by decide
      have h5op : (5 * op) % 85 = (5 * (op % 17)) % 85 := by omega
      have h := allPow2_spec 5 0 _ hd (op % 17) (Nat.zero_le _) (by have := Nat.mod_lt op (by omega : 17 > 0); omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with hge | heq; · have := Nat.mod_lt op (by omega : 17 > 0); omega
      · dsimp only [uinv, us, s', s]; rw [h5op]; exact heq
    have hprodH : powFast (powFast (mu85 ((5 * op) % 85)) 64) 64 = us := by
      have hd : allPow2 5 0 (fun r => (r >= 17) ||
        (powFast (powFast (mu85 ((5 * r) % 85)) 64) 64 == mu85 ((5 * (17 - r)) % 85))) = true := by decide
      have h5op : (5 * op) % 85 = (5 * (op % 17)) % 85 := by omega
      have h := allPow2_spec 5 0 _ hd (op % 17) (Nat.zero_le _) (by have := Nat.mod_lt op (by omega : 17 > 0); omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with hge | heq; · have := Nat.mod_lt op (by omega : 17 > 0); omega
      · dsimp only [us, s', s]; rw [h5op]; exact heq
    have hwtH : ∀ b, 1 ≤ b → b < 256 →
        wtH_PH (scaleC s c).a0 (scaleC s c).a1 (scaleC s c).a2 (scaleC s c).a3 (scaleC s c).a4 (scaleC s c).a5 (scaleC s c).a6 (scaleC s c).a7 (applyOpB op b) =
        wtH_PH c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 b := by
      intro b hb1 hb2
      unfold applyOpB; simp only [beq_false_of_ne hop, Bool.false_eq_true, ↓reduceIte]
      unfold wtH_PH; conv => rhs; rw [← sumFin_shift_mod 85 s' _ hs']
      apply sumFin_congr; intro k _; dsimp only
      have hlgs : ∀ d : Coeff60, d.a3 = 0 ∧ d.a4 = 215 → ∀ x u, x < 256 → u < 256 →
          isTr4Zero (mulFast (LGStar d.a3 d.a4 x) u) = isTr4Zero (mulFast (powFast x 64) u) := fun d hd x u _ hu => by
        unfold LGStar; rw [hd.1, hd.2]
        simp only [show powFast 0 8 = 0 from by decide, show powFast 0 2 = 0 from by decide, show powFast 215 32 = 214 from by decide, mulFast_zero_right, Nat.zero_xor, Nat.xor_zero]
        rw [mulFast_comm (powFast x 64) 214, mulFast_assoc 214 (powFast x 64) u (by omega) (powFast_lt256 _ _) hu,
            isTr4Zero_eq _ (mulFast_lt256 _ _), isTr4Zero_eq _ (mulFast_lt256 _ _),
            tr4_f4_mul 214 _ (Or.inr (Or.inl rfl)) (mulFast_lt256 _ _)]
        by_cases h0 : tr4 (mulFast (powFast x 64) u) = 0
        · simp [h0, mulFast_zero_right]
        · have hnz := mulFast_nz 214 _ (by omega) (tr4_lt256 _ (mulFast_lt256 _ _)) (by omega) h0
          simp [beq_false_of_ne h0, beq_false_of_ne hnz]
      rw [hlgs (scaleC s c) hG' _ (mu85 k) (mulFast_lt256 _ _) (mu85_lt256 _), hlgs c hG b (mu85 ((k + s') % 85)) hb2 (mu85_lt256 _)]
      have hH_sc : mulFast (powFast (mulFast (powFast (mu85 ((5 * op) % 85)) 64) b) 64) (mu85 k) =
                   mulFast (powFast b 64) (mu85 ((k + s') % 85)) := by
        rw [powFast_mul_distrib _ b 64 (powFast_lt256 _ _) hb2, hprodH,
            mulFast_comm us (powFast b 64), mulFast_assoc (powFast b 64) us (mu85 k) (powFast_lt256 _ _) (expAt_lt256 _) (expAt_lt256 _), hsh k]
      have htr_sc : mulFast (mulFast (powFast (mu85 ((5 * op) % 85)) 64) b) ((scaleC s c).ph (mu85 k)) =
                    mulFast b (c.ph (mu85 ((k + s') % 85))) := by
        rw [(scaleC_ph_and_lg s c hc (mu85 k) (expAt_lt256 _)).1, hsh k,
            mulFast_comm (powFast (mu85 ((5 * op) % 85)) 64) b,
            mulFast_assoc b (powFast (mu85 ((5 * op) % 85)) 64) _ hb2 (powFast_lt256 _ _) (mulFast_lt256 _ _)]
        dsimp only [uinv, us, s'] at hprod1 ⊢; unfold Coeff60.ph
        rw [← mulFast_assoc (powFast (mu85 ((5 * op) % 85)) 64) _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (PH60_lt256 _ _ _ _ _ _ _ _ _),
            hprod1, mulFast_one_left _ (PH60_lt256 _ _ _ _ _ _ _ _ _)]
      change (if isTr4Zero _ && tr2 (mulFast _ ((scaleC s c).ph (mu85 k))) then 1 else 0) =
             (if isTr4Zero _ && tr2 (mulFast b (c.ph (mu85 ((k + s') % 85)))) then 1 else 0)
      rw [hH_sc, htr_sc]
    have hn40 : cntN40nz (scaleC s c).a0 (scaleC s c).a1 (scaleC s c).a2 (scaleC s c).a3 (scaleC s c).a4 (scaleC s c).a5 (scaleC s c).a6 (scaleC s c).a7 =
                cntN40nz c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 := by
      unfold cntN40nz
      rw [← sumNatPow2_nz_perm (applyOpB op) (fun b => if (wt85_PH (scaleC s c).a0 (scaleC s c).a1 (scaleC s c).a2 (scaleC s c).a3 (scaleC s c).a4 (scaleC s c).a5 (scaleC s c).a6 (scaleC s c).a7 b == 40) && !(isZlamB (scaleC s c).a0 (scaleC s c).a1 (scaleC s c).a2 (scaleC s c).a3 (scaleC s c).a4 (scaleC s c).a5 (scaleC s c).a6 (scaleC s c).a7 b) then 1 else 0)
            (fun b h1 h2 => applyOpB_nz op b h1 h2) (fun b1 b2 h1 h2 h3 h4 heq => applyOpB_inj op b1 b2 h1 h2 h3 h4 heq)]
      apply sumNatPow2_congr; intro b _ hb
      by_cases hb0 : b = 0
      · simp [hb0]
      · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte, applyOpB, beq_false_of_ne hop]
        have hb2 : b < 256 := by simpa using hb
        have hw85 : wt85_PH (scaleC s c).a0 (scaleC s c).a1 (scaleC s c).a2 (scaleC s c).a3 (scaleC s c).a4 (scaleC s c).a5 (scaleC s c).a6 (scaleC s c).a7 (mulFast (powFast (mu85 ((5 * op) % 85)) 64) b) =
                    wt85_PH c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 b := by
          unfold wt85_PH; conv => rhs; rw [← sumFin_shift_mod 85 s' _ hs']
          apply sumFin_congr; intro k _
          change (if tr2 (mulFast _ ((scaleC s c).ph (mu85 k))) then 1 else 0) =
                 (if tr2 (mulFast b (c.ph (mu85 ((k + s') % 85)))) then 1 else 0)
          rw [(scaleC_ph_and_lg s c hc (mu85 k) (expAt_lt256 _)).1, hsh k,
              mulFast_comm (powFast (mu85 ((5 * op) % 85)) 64) b,
              mulFast_assoc b (powFast (mu85 ((5 * op) % 85)) 64) _ hb2 (powFast_lt256 _ _) (mulFast_lt256 _ _)]
          dsimp only [uinv, us, s'] at hprod1 ⊢; unfold Coeff60.ph
          rw [← mulFast_assoc (powFast (mu85 ((5 * op) % 85)) 64) _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (PH60_lt256 _ _ _ _ _ _ _ _ _),
              hprod1, mulFast_one_left _ (PH60_lt256 _ _ _ _ _ _ _ _ _)]
        have hiz : isZlamB (scaleC s c).a0 (scaleC s c).a1 (scaleC s c).a2 (scaleC s c).a3 (scaleC s c).a4 (scaleC s c).a5 (scaleC s c).a6 (scaleC s c).a7 (mulFast (powFast (mu85 ((5 * op) % 85)) 64) b) =
                   isZlamB c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 b := by
          have h5op : (5 * op) % 85 = (5 * (op % 17)) % 85 := by omega
          have hkc : ((logAt (mulFast (powFast (mu85 ((5 * op) % 85)) 64) b) * 58) % 85 + s') % 85 = (logAt b * 58) % 85 ∧
                     (let ks := (logAt (mulFast (powFast (mu85 ((5 * op) % 85)) 64) b) * 58) % 85
                      let kb := (logAt b * 58) % 85
                      (if mulFast (powFast (mu85 ((5 * op) % 85)) 64) b == mulFast 1 (powFast (mu85 ks) 64) then 1
                       else if mulFast (powFast (mu85 ((5 * op) % 85)) 64) b == mulFast 214 (powFast (mu85 ks) 64) then 214 else 215) =
                      (if b == mulFast 1 (powFast (mu85 kb) 64) then 1
                       else if b == mulFast 214 (powFast (mu85 kb) 64) then 214 else 215)) := by
            have hd : allPow2 5 0 (fun r => (r >= 17) ||
              allPow2 8 0 (fun x => (x == 0) ||
                (let bx := mulFast (powFast (mu85 ((5 * r) % 85)) 64) x
                 let sr := (5 * (17 - r)) % 85
                 let ks := (logAt bx * 58) % 85
                 let kb := (logAt x * 58) % 85
                 let cs := if bx == mulFast 1 (powFast (mu85 ks) 64) then 1 else if bx == mulFast 214 (powFast (mu85 ks) 64) then 214 else 215
                 let cb := if x == mulFast 1 (powFast (mu85 kb) 64) then 1 else if x == mulFast 214 (powFast (mu85 kb) 64) then 214 else 215
                 ((ks + sr) % 85 == kb) && (cs == cb)))) = true := by decide
            have h1 := allPow2_spec 5 0 _ hd (op % 17) (Nat.zero_le _) (by have := Nat.mod_lt op (by omega : 17 > 0); omega)
            simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
            rcases h1 with hge | h2; · have := Nat.mod_lt op (by omega : 17 > 0); omega
            · have h3 := all256_spec _ h2 b hb2
              simp only [beq_false_of_ne hb0, Bool.false_or, Bool.and_eq_true] at h3
              dsimp only [s', s]; rw [h5op]; exact ⟨eq_of_beq h3.1, eq_of_beq h3.2⟩
          unfold isZlamB isZlam; dsimp only
          change ((scaleC s c).ph (mu85 _) == mulFast _ (LG (scaleC s c).a3 (scaleC s c).a4 _)) =
                 (c.ph (mu85 _) == mulFast _ (LG c.a3 c.a4 _))
          rw [(scaleC_ph_and_lg s c hc (mu85 _) (mu85_lt256 _)).1, (scaleC_ph_and_lg s c hc (mu85 _) (mu85_lt256 _)).2,
              hsh _, hkc.1, hkc.2]
          have hclt : (if b == mulFast 1 (powFast (mu85 ((logAt b * 58) % 85)) 64) then 1
                       else if b == mulFast 214 (powFast (mu85 ((logAt b * 58) % 85)) 64) then 214 else 215) < 256 := by
            split
            · omega
            · split <;> omega
          rw [← mulFast_assoc _ uinv _ hclt huinv_lt (LG_lt256 _ _ _), mulFast_comm _ uinv,
              mulFast_assoc uinv _ _ huinv_lt hclt (LG_lt256 _ _ _)]
          let cc := if b == mulFast 1 (powFast (mu85 ((logAt b * 58) % 85)) 64) then 1
                    else if b == mulFast 214 (powFast (mu85 ((logAt b * 58) % 85)) 64) then 214 else 215
          let lhs := c.ph (mu85 ((logAt b * 58) % 85))
          let rhs := mulFast cc (LG c.a3 c.a4 (mu85 ((logAt b * 58) % 85)))
          change (mulFast uinv lhs == mulFast uinv rhs) = (lhs == rhs)
          by_cases heq : lhs = rhs
          · simp [heq]
          · have hne : mulFast uinv lhs ≠ mulFast uinv rhs := fun h => heq (by
              have hlhs : lhs < 256 := PH60_lt256 _ _ _ _ _ _ _ _ _
              have hrhs : rhs < 256 := mulFast_lt256 _ _
              have h0 : mulFast uinv (lhs ^^^ rhs) = 0 := by
                rw [mulFast_xor_right uinv lhs rhs huinv_lt hlhs hrhs, h, Nat.xor_self]
              by_cases hxz : lhs ^^^ rhs = 0
              · calc lhs = lhs ^^^ (rhs ^^^ rhs) := by rw [Nat.xor_self, Nat.xor_zero]
                  _ = (lhs ^^^ rhs) ^^^ rhs := by rw [Nat.xor_assoc]
                  _ = rhs := by rw [hxz, Nat.zero_xor]
              · exact False.elim (mulFast_nz uinv (lhs ^^^ rhs) huinv_lt (xor_lt256 hlhs hrhs) huinv_nz hxz h0))
            simp [beq_false_of_ne heq, beq_false_of_ne hne]
        rw [hw85, hiz]
    exact ⟨scaleC_valid s c hc, hG', hzf', hwtH, hwt_m0 (scaleC s c) hwtH, hn40⟩

private theorem applyWordB_nz (w : List Nat) (b : Nat) (hb1 : 1 ≤ b) (hb2 : b < 256) :
    1 ≤ applyWordB w b ∧ applyWordB w b < 256 := by
  induction w generalizing b with
  | nil => exact ⟨hb1, hb2⟩
  | cons op rest ih =>
    unfold applyWordB
    have h := applyOpB_nz op b hb1 hb2
    exact ih (applyOpB op b) h.1 h.2

private theorem applyWordC_preserves (w : List Nat) (c : Coeff60) (hc : c.valid)
    (hG : c.a3 = 0 ∧ c.a4 = 215)
    (hzf : ∀ k, k < 85 → c.ph (mu85 k) ≠ 0) :
    (applyWordC w c).valid ∧
    ((applyWordC w c).a3 = 0 ∧ (applyWordC w c).a4 = 215) ∧
    (∀ k, k < 85 → (applyWordC w c).ph (mu85 k) ≠ 0) ∧
    (∀ b, 1 ≤ b → b < 256 →
      wtH_PH (applyWordC w c).a0 (applyWordC w c).a1 (applyWordC w c).a2 (applyWordC w c).a3 (applyWordC w c).a4 (applyWordC w c).a5 (applyWordC w c).a6 (applyWordC w c).a7 (applyWordB w b) =
      wtH_PH c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 b) ∧
    (cntM0 (applyWordC w c).a0 (applyWordC w c).a1 (applyWordC w c).a2 (applyWordC w c).a3 (applyWordC w c).a4 (applyWordC w c).a5 (applyWordC w c).a6 (applyWordC w c).a7 =
     cntM0 c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7) ∧
    (cntN40nz (applyWordC w c).a0 (applyWordC w c).a1 (applyWordC w c).a2 (applyWordC w c).a3 (applyWordC w c).a4 (applyWordC w c).a5 (applyWordC w c).a6 (applyWordC w c).a7 = cntN40nz c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7) := by
  induction w generalizing c with
  | nil => exact ⟨hc, hG, hzf, fun _ _ _ => rfl, rfl, rfl⟩
  | cons op rest ih =>
    have h1 := applyOpC_preserves op c hc hG hzf
    have h2 := ih (applyOpC op c) h1.1 h1.2.1 h1.2.2.1
    refine ⟨h2.1, h2.2.1, h2.2.2.1, ?_, h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩
    intro b hb1 hb2
    have hbnz := applyOpB_nz op b hb1 hb2
    unfold applyWordC applyWordB
    rw [h2.2.2.2.1 (applyOpB op b) hbnz.1 hbnz.2, h1.2.2.2.1 b hb1 hb2]

private theorem sig900_props (q : Nat) (hq : q < 1 <<< 40) :
    (sig900 q < 1 <<< 40) ∧
    (sig900Inv (sig900 q) = q) ∧
    (∀ b, 1 ≤ b → b < 256 → wtH_q40_900 (sig900 q) (mulFast 214 (sqFast b)) = wtH_q40_900 q b) ∧
    (M0_q40_900 (sig900 q) = M0_q40_900 q) := by
  have hlt_b : ∀ i, byteAt q i < 256 := fun i => by
    unfold byteAt; have h : (0xff : Nat) = 2 ^ 8 - 1 := rfl
    have hmod : ((q >>> (8 * i)) &&& (2 ^ 8 - 1)) = (q >>> (8 * i)) % 2 ^ 8 := by
      apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]; cases decide (j < 8) <;> simp
    rw [h, hmod]; exact Nat.mod_lt _ (by decide)
  have hsig_lt : sig900 q < 1 <<< 40 := by
    have hmod : sig900 q % 2 ^ 40 = sig900 q := by
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_mod_two_pow]
      by_cases hi : i < 40; · simp [hi]
      · simp only [hi, decide_false, Bool.false_and]; unfold sig900; simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
        have hlt8 : ∀ x j, x < 256 → 8 ≤ j → x.testBit j = false := fun x j hx hj => by
          apply Nat.testBit_lt_two_pow; have : 256 ≤ 2 ^ j := Nat.le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by omega) hj); omega
        simp [hlt8 _ i (mulFast_lt256 _ _) (by omega), hlt8 _ (i - 8) (mulFast_lt256 _ _) (by omega),
              hlt8 _ (i - 16) (mulFast_lt256 _ _) (by omega), hlt8 _ (i - 24) (mulFast_lt256 _ _) (by omega),
              hlt8 _ (i - 32) (mulFast_lt256 _ _) (by omega)]
    rw [show (1 <<< 40 : Nat) = 2 ^ 40 from by simp [Nat.shiftLeft_eq], ← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos 40)
  have hba_sig := byteAt_packQ40 (mulFast 215 (sqFast (byteAt q 0))) (mulFast 215 (sqFast (byteAt q 1)))
    (mulFast 215 (sqFast (byteAt q 2))) (mulFast 215 (sqFast (byteAt q 3))) (mulFast 215 (sqFast (byteAt q 4)))
    (mulFast_lt256 _ _) (mulFast_lt256 _ _) (mulFast_lt256 _ _) (mulFast_lt256 _ _) (mulFast_lt256 _ _)
  have hinv_byte : ∀ x, x < 256 → powFast (mulFast 214 (mulFast 215 (sqFast x))) 128 = x := fun x hx => by
    have hd : allPow2 8 0 (fun z => powFast (mulFast 214 (mulFast 215 (sqFast z))) 128 == z) = true := by decide
    exact eq_of_beq (all256_spec _ hd x hx)
  have hinv_eq : sig900Inv (sig900 q) = q := by
    have hba2 := byteAt_packQ40 (powFast (mulFast 214 (mulFast 215 (sqFast (byteAt q 0)))) 128)
      (powFast (mulFast 214 (mulFast 215 (sqFast (byteAt q 1)))) 128)
      (powFast (mulFast 214 (mulFast 215 (sqFast (byteAt q 2)))) 128)
      (powFast (mulFast 214 (mulFast 215 (sqFast (byteAt q 3)))) 128)
      (powFast (mulFast 214 (mulFast 215 (sqFast (byteAt q 4)))) 128)
      (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _)
    apply Nat.eq_of_testBit_eq; intro i
    have hq_byte : ∀ k, k < 5 → byteAt (sig900Inv (sig900 q)) k = byteAt q k := by
      intro k hk
      change byteAt (packQ40 (powFast (mulFast 214 (byteAt (packQ40 _ _ _ _ _) 0)) 128)
        (powFast (mulFast 214 (byteAt (packQ40 _ _ _ _ _) 1)) 128)
        (powFast (mulFast 214 (byteAt (packQ40 _ _ _ _ _) 2)) 128)
        (powFast (mulFast 214 (byteAt (packQ40 _ _ _ _ _) 3)) 128)
        (powFast (mulFast 214 (byteAt (packQ40 _ _ _ _ _) 4)) 128)) k = _
      rw [hba_sig.1, hba_sig.2.1, hba_sig.2.2.1, hba_sig.2.2.2.1, hba_sig.2.2.2.2]
      match k, hk with
      | 0, _ => rw [hba2.1, hinv_byte _ (hlt_b 0)]
      | 1, _ => rw [hba2.2.1, hinv_byte _ (hlt_b 1)]
      | 2, _ => rw [hba2.2.2.1, hinv_byte _ (hlt_b 2)]
      | 3, _ => rw [hba2.2.2.2.1, hinv_byte _ (hlt_b 3)]
      | 4, _ => rw [hba2.2.2.2.2, hinv_byte _ (hlt_b 4)]
    by_cases hi : i < 40
    · have hk : i / 8 < 5 := by omega
      have hr : i % 8 < 8 := Nat.mod_lt i (by omega)
      have htb := congrArg (fun x => x.testBit (i % 8)) (hq_byte (i / 8) hk)
      unfold byteAt at htb
      have hff : (0xff : Nat).testBit (i % 8) = true := by
        match i % 8, hr with | 0,_ => rfl | 1,_ => rfl | 2,_ => rfl | 3,_ => rfl | 4,_ => rfl | 5,_ => rfl | 6,_ => rfl | 7,_ => rfl
      simp only [Nat.testBit_and, hff, Bool.and_true, Nat.testBit_shiftRight, show 8 * (i / 8) + i % 8 = i by omega] at htb
      exact htb
    · have h1 : sig900Inv (sig900 q) < 2 ^ i := by
        have hlt40 : sig900Inv (sig900 q) < 2 ^ 40 := by
          have hmod : sig900Inv (sig900 q) % 2 ^ 40 = sig900Inv (sig900 q) := by
            apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_mod_two_pow]
            by_cases hj : j < 40; · simp [hj]
            · simp only [hj, decide_false, Bool.false_and]; unfold sig900Inv; simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
              have hlt8 : ∀ x m, x < 256 → 8 ≤ m → x.testBit m = false := fun x m hx hm => by
                apply Nat.testBit_lt_two_pow; have : 256 ≤ 2 ^ m := Nat.le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by omega) hm); omega
              simp [hlt8 _ j (powFast_lt256 _ _) (by omega), hlt8 _ (j - 8) (powFast_lt256 _ _) (by omega),
                    hlt8 _ (j - 16) (powFast_lt256 _ _) (by omega), hlt8 _ (j - 24) (powFast_lt256 _ _) (by omega),
                    hlt8 _ (j - 32) (powFast_lt256 _ _) (by omega)]
          rw [← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos 40)
        have : 2 ^ 40 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega
      have h2 : q < 2 ^ i := by
        have hq' : q < 2 ^ 40 := by simpa [Nat.shiftLeft_eq] using hq
        have : 2 ^ 40 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hsq_eq : ∀ x, x < 256 → sqFast x = powFast x 2 := fun x hx => by
    unfold sqFast; rw [show (2 : Nat) = 1 + 1 from rfl, powFast_add x 1 1 hx, powFast_one x hx]
  have hev_sig : ∀ u, u < 256 → evalQrest (sig900 q) (sqFast u) = mulFast 215 (sqFast (evalQrest q u)) := fun u hu => by
    have hev_lt : evalQrest q u < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
    rw [hsq_eq _ hev_lt, hsq_eq u hu]
    unfold evalQrest
    have hba1 : byteAt (sig900 q) 0 = mulFast 215 (sqFast (byteAt q 0)) ∧
                byteAt (sig900 q) 1 = mulFast 215 (sqFast (byteAt q 1)) ∧
                byteAt (sig900 q) 2 = mulFast 215 (sqFast (byteAt q 2)) ∧
                byteAt (sig900 q) 3 = mulFast 215 (sqFast (byteAt q 3)) ∧
                byteAt (sig900 q) 4 = mulFast 215 (sqFast (byteAt q 4)) := hba_sig
    rw [hba1.1, hba1.2.1, hba1.2.2.1, hba1.2.2.2.1, hba1.2.2.2.2]; dsimp only
    repeat rw [powFast_sq_xor _ _ (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _) (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _)]
    repeat rw [mulFast_xor_right 215 _ _ (by omega) (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _) (by repeat first | apply xor_lt256 | exact powFast_lt256 _ _)]
    have hterm : ∀ x e, x < 256 → mulFast (mulFast 215 (sqFast x)) (powFast (powFast u 2) e) =
        mulFast 215 (powFast (mulFast x (powFast u e)) 2) := fun x e hx => by
      rw [hsq_eq x hx, powFast_mul u 2 e hu, show 2 * e = e * 2 by omega, ← powFast_mul u e 2 hu,
          powFast_mul_distrib x (powFast u e) 2 hx (powFast_lt256 _ _), mulFast_assoc 215 _ _ (by omega) (powFast_lt256 _ _) (powFast_lt256 _ _)]
    have hterm_p : ∀ x p e, x < 256 → powFast 215 p = 215 →
        mulFast (powFast (mulFast 215 (sqFast x)) p) (powFast (powFast u 2) e) =
        mulFast 215 (powFast (mulFast (powFast x p) (powFast u e)) 2) := fun x p e hx hp => by
      rw [hsq_eq x hx, powFast_mul_distrib 215 (powFast x 2) p (by omega) (powFast_lt256 _ _), hp,
          powFast_mul x 2 p hx, show 2 * p = p * 2 by omega, ← powFast_mul x p 2 hx,
          powFast_mul u 2 e hu, show 2 * e = e * 2 by omega, ← powFast_mul u e 2 hu,
          powFast_mul_distrib (powFast x p) (powFast u e) 2 (powFast_lt256 _ _) (powFast_lt256 _ _),
          mulFast_assoc 215 _ _ (by omega) (powFast_lt256 _ _) (powFast_lt256 _ _)]
    rw [hterm _ 24 (hlt_b 0), hterm_p _ 4 33 (hlt_b 0) (by decide),
        hterm _ 6 (hlt_b 1), hterm_p _ 16 36 (hlt_b 1) (by decide),
        hterm _ 48 (hlt_b 2), hterm_p _ 4 129 (hlt_b 2) (by decide),
        hterm _ 9 (hlt_b 3), hterm_p _ 64 18 (hlt_b 3) (by decide),
        hterm _ 3 (hlt_b 4), hterm_p _ 64 144 (hlt_b 4) (by decide)]
  have hwt : ∀ b, 1 ≤ b → b < 256 → wtH_q40_900 (sig900 q) (mulFast 214 (sqFast b)) = wtH_q40_900 q b := by
    intro b hb1 hb2
    unfold wtH_q40_900; conv => lhs; rw [← sumFin85_double_mod]
    apply sumFin_congr; intro k _
    have hsq_mu : mu85 ((2 * k) % 85) = sqFast (mu85 k) := by
      have h := mu85_double_pow k 1
      rw [powFast_one (mu85 ((2 * k) % 85)) (mu85_lt256 _), powFast_one (mu85 k) (mu85_lt256 _)] at h
      rw [h, hsq_eq _ (mu85_lt256 _)]
    rw [hsq_mu]
    have hH_eq : isTr4Zero (mulFast (powFast (mulFast 214 (sqFast b)) 64) (sqFast (mu85 k))) =
                 isTr4Zero (mulFast (powFast b 64) (mu85 k)) := by
      rw [powFast_mul_distrib 214 (sqFast b) 64 (by omega) (mulFast_lt256 _ _),
          show powFast 214 64 = 214 from by decide,
          mulFast_assoc 214 _ _ (by omega) (powFast_lt256 _ _) (by unfold sqFast; exact mulFast_lt256 _ _),
          isTr4Zero_eq _ (mulFast_lt256 _ _), isTr4Zero_eq _ (mulFast_lt256 _ _),
          tr4_f4_mul 214 _ (Or.inr (Or.inl rfl)) (mulFast_lt256 _ _),
          hsq_eq b hb2, powFast_mul b 2 64 hb2, show 2 * 64 = 64 * 2 from rfl, ← powFast_mul b 64 2 hb2,
          hsq_eq (mu85 k) (expAt_lt256 _), ← powFast_mul_distrib (powFast b 64) (mu85 k) 2 (powFast_lt256 _ _) (expAt_lt256 _)]
      have hts := tr4_sq_eq_zero (mulFast (powFast b 64) (mu85 k)) (mulFast_lt256 _ _)
      by_cases h0 : tr4 (mulFast (powFast b 64) (mu85 k)) = 0
      · have h0' : tr4 (powFast (mulFast (powFast b 64) (mu85 k)) 2) = 0 := eq_of_beq (by rw [h0] at hts; exact hts)
        simp [h0, h0', mulFast_zero_right]
      · have hne' : tr4 (powFast (mulFast (powFast b 64) (mu85 k)) 2) ≠ 0 := fun h => h0 (by
          rw [h] at hts; exact eq_of_beq hts.symm)
        have hnz := mulFast_nz 214 _ (by omega) (tr4_lt256 _ (powFast_lt256 _ _)) (by omega) hne'
        simp [beq_false_of_ne h0, beq_false_of_ne hnz]
    have htr_eq : tr2 (mulFast (mulFast 214 (sqFast b)) (evalQrest (sig900 q) (sqFast (mu85 k)) ^^^ mulFast 214 (powFast (sqFast (mu85 k)) 72))) =
                  tr2 (mulFast b (evalQrest q (mu85 k) ^^^ mulFast 214 (powFast (mu85 k) 72))) := by
      have hev_lt : evalQrest q (mu85 k) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
      have h72 : mulFast 214 (powFast (sqFast (mu85 k)) 72) = mulFast 215 (sqFast (mulFast 214 (powFast (mu85 k) 72))) := by
        rw [hsq_eq (mu85 k) (expAt_lt256 _), hsq_eq _ (mulFast_lt256 _ _),
            powFast_mul_distrib 214 (powFast (mu85 k) 72) 2 (by omega) (powFast_lt256 _ _),
            show powFast 214 2 = 215 from by decide, ← mulFast_assoc 215 215 _ (by omega) (by omega) (powFast_lt256 _ _),
            show mulFast 215 215 = 214 from by decide,
            powFast_mul (mu85 k) 2 72 (expAt_lt256 _), powFast_mul (mu85 k) 72 2 (expAt_lt256 _),
            show 2 * 72 = 72 * 2 from rfl]
      rw [hev_sig (mu85 k) (expAt_lt256 _), h72,
          ← mulFast_xor_right 215 _ _ (by omega) (by unfold sqFast; exact mulFast_lt256 _ _) (by unfold sqFast; exact mulFast_lt256 _ _),
          hsq_eq _ hev_lt, hsq_eq _ (mulFast_lt256 _ _), ← powFast_sq_xor _ _ hev_lt (mulFast_lt256 _ _),
          mulFast_comm 214 (sqFast b), mulFast_assoc (sqFast b) 214 _ (mulFast_lt256 _ _) (by omega) (mulFast_lt256 _ _),
          ← mulFast_assoc 214 215 _ (by omega) (by omega) (powFast_lt256 _ _),
          show mulFast 214 215 = 1 from by decide, mulFast_one_left _ (powFast_lt256 _ _),
          hsq_eq b hb2, ← powFast_mul_distrib b _ 2 hb2 (xor_lt256 hev_lt (mulFast_lt256 _ _)),
          tr2_sq _ (mulFast_lt256 _ _)]
    rw [hH_eq, htr_eq]
  have hm0 : M0_q40_900 (sig900 q) = M0_q40_900 q := by
    unfold M0_q40_900
    have hnz_s : ∀ b, 1 ≤ b → b < 256 → 1 ≤ mulFast 214 (sqFast b) ∧ mulFast 214 (sqFast b) < 256 := fun b h1 h2 =>
      ⟨by unfold sqFast; have h1' := mulFast_nz b b h2 h2 (by omega) (by omega); have h2' := mulFast_nz 214 _ (by omega) (mulFast_lt256 _ _) (by omega) h1'; omega, mulFast_lt256 _ _⟩
    have hinj_s : ∀ b1 b2, 1 ≤ b1 → b1 < 256 → 1 ≤ b2 → b2 < 256 → mulFast 214 (sqFast b1) = mulFast 214 (sqFast b2) → b1 = b2 := by
      intro b1 b2 _ h2 _ h4 heq
      have hd : allPow2 8 0 (fun x => powFast (mulFast 215 (mulFast 214 (sqFast x))) 128 == x) = true := by decide
      have := congrArg (fun x => powFast (mulFast 215 x) 128) heq
      dsimp only at this
      rwa [eq_of_beq (all256_spec _ hd b1 h2), eq_of_beq (all256_spec _ hd b2 h4)] at this
    rw [← sumNatPow2_nz_perm (fun b => mulFast 214 (sqFast b)) (fun b => if wtH_q40_900 (sig900 q) b == 0 then 1 else 0) hnz_s hinj_s]
    apply sumNatPow2_congr; intro b _ hb
    by_cases hb0 : b = 0
    · simp [hb0]
    · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte, hwt b (by omega) (by simpa using hb)]
  exact ⟨hsig_lt, hinv_eq, hwt, hm0⟩

/-! ## Section 3: Symplectic Form `sympForm`, `Sp(4, 4)` Path Tables (`PATH1/2/3`), & Invariance -/

@[inline] def sympForm (x y : Nat) : Nat := tr4 (mulFast x (powFast y 16))
@[inline] def sympOrd (v : Nat) : Nat := if v == 1 then 0 else if v == 214 then 1 else if v == 215 then 2 else 3
@[inline] def inF4Line (u x : Nat) : Bool := (x == 0) || (x == u) || (x == mulFast 214 u) || (x == mulFast 215 u)

@[inline] def inSpanF4 (b1 b2 y : Nat) : Bool :=
  (y == 0) || (y == b1) || (y == mulFast 214 b1) || (y == mulFast 215 b1) ||
  (y == b2) || (y == (b1 ^^^ b2)) || (y == (mulFast 214 b1 ^^^ b2)) || (y == (mulFast 215 b1 ^^^ b2)) ||
  (y == mulFast 214 b2) || (y == (b1 ^^^ mulFast 214 b2)) || (y == (mulFast 214 b1 ^^^ mulFast 214 b2)) || (y == (mulFast 215 b1 ^^^ mulFast 214 b2)) ||
  (y == mulFast 215 b2) || (y == (b1 ^^^ mulFast 215 b2)) || (y == (mulFast 214 b1 ^^^ mulFast 215 b2)) || (y == (mulFast 215 b1 ^^^ mulFast 215 b2))

@[inline] def invOpB (op b : Nat) : Nat :=
  if op == 0 then T1 b else mulFast (powFast (mu85 ((5 * (17 - (op % 17))) % 85)) 64) b

def invWordB : List Nat → Nat → Nat
  | [], b => b
  | op :: rest, b => invOpB op (invWordB rest b)

def PATH1_TBL : List (List Nat) := [[], [], [13, 0, 12], [0, 13, 0, 12], [16, 0, 10], [0, 16, 0, 10], [10, 0, 10, 0, 16], [6, 0, 9], [7, 0, 9], [0, 7, 0, 9], [15, 0, 16], [6, 0, 16, 0, 11], [16, 0, 15], [1, 0, 12, 0, 14], [0, 14], [14], [1, 0, 14], [0, 1, 0, 14], [3, 0, 12, 0, 14], [8, 0, 12, 0, 14], [1, 0, 6, 0, 15], [8, 0, 16], [0, 12, 0, 13], [12, 0, 13], [11, 0, 16, 0, 11], [1, 0, 16, 0, 11], [6], [0, 6], [0, 2, 0, 11], [2, 0, 11], [10, 0, 12], [8, 0, 11], [5, 0, 9, 0, 16], [5, 0, 9], [7, 0, 10, 0, 16], [4, 0, 10], [8], [2, 0, 16], [13], [16, 0, 9], [7, 0, 11], [1, 0, 15], [11, 0, 6, 0, 15], [14, 0, 11], [4], [3, 0, 9], [15, 0, 8, 0, 15], [11, 0, 13], [4, 0, 12, 0, 14], [16, 0, 12], [0, 8, 0, 14], [0, 4, 0, 16], [2, 0, 12], [2, 0, 13], [14, 0, 13], [8, 0, 9, 0, 16], [9, 0, 16], [12, 0, 14], [10, 0, 13], [2], [13, 0, 10], [15, 0, 9], [16, 0, 13], [3, 0, 12], [10, 0, 16], [0, 10, 0, 16], [16, 0, 14], [12, 0, 11], [13, 0, 15], [9, 0, 10, 0, 16], [12, 0, 9], [0, 12, 0, 9], [4, 0, 12], [10, 0, 10], [5, 0, 6, 0, 15], [15, 0, 12, 0, 14], [9, 0, 12], [0, 9, 0, 12], [10, 0, 14], [11, 0, 12], [15, 0, 13], [14, 0, 16, 0, 11], [13, 0, 16, 0, 11], [13, 0, 10, 0, 16], [0, 11], [11], [5, 0, 13], [13, 0, 13], [0, 12], [12], [14, 0, 14], [9, 0, 10], [16, 0, 10, 0, 16], [2, 0, 10, 0, 16], [0, 2, 0, 14], [2, 0, 14], [9], [11, 0, 16], [2, 0, 10], [9, 0, 16, 0, 11], [16], [4, 0, 15], [12, 0, 16], [11, 0, 9, 0, 16], [5, 0, 10], [3, 0, 16, 0, 11], [5, 0, 8, 0, 15], [7, 0, 13], [0, 8, 0, 15], [0, 16, 0, 11], [0, 1], [14, 0, 12], [12, 0, 6, 0, 15], [11, 0, 14], [16, 0, 9, 0, 16], [4, 0, 13], [13, 0, 8, 0, 15], [6, 0, 16], [15, 0, 12], [7, 0, 16, 0, 11], [4, 0, 9], [11, 0, 10], [9, 0, 14], [3, 0, 6, 0, 15], [2, 0, 8, 0, 15], [11, 0, 9], [6, 0, 10], [0, 15], [13, 0, 6, 0, 15], [2, 0, 6, 0, 15], [6, 0, 15], [0, 6, 0, 15], [0, 4, 0, 11], [4, 0, 11], [3, 0, 13], [15, 0, 16, 0, 11], [8, 0, 16, 0, 11], [9, 0, 12, 0, 14], [15, 0, 15], [11, 0, 15], [6, 0, 14], [15, 0, 10], [0, 6, 0, 13], [6, 0, 13], [0, 7], [7], [1, 0, 9], [14, 0, 12, 0, 14], [11, 0, 11], [4, 0, 14], [3], [0, 3], [12, 0, 10], [3, 0, 11], [12, 0, 10, 0, 16], [8, 0, 6, 0, 15], [0, 8, 0, 10], [8, 0, 10], [14, 0, 10], [1, 0, 12], [1, 0, 8, 0, 15], [8, 0, 9], [7, 0, 12, 0, 14], [6, 0, 12], [6, 0, 12, 0, 14], [5, 0, 11], [2, 0, 15], [12, 0, 8, 0, 15], [8, 0, 13], [15], [7, 0, 12], [5, 0, 16, 0, 11], [8, 0, 8, 0, 15], [7, 0, 15], [0, 4, 0, 9], [0, 11, 0, 10], [3, 0, 10], [11, 0, 10, 0, 16], [8, 0, 12], [0, 16], [1, 0, 9, 0, 16], [12, 0, 15], [0, 9], [13, 0, 11], [5, 0, 15], [1], [8, 0, 15], [16, 0, 11], [15, 0, 10, 0, 16], [7, 0, 14], [6, 0, 9, 0, 16], [14, 0, 15], [0, 5], [5], [14, 0, 6, 0, 15], [5, 0, 16], [10, 0, 9], [9, 0, 9], [2, 0, 12, 0, 14], [4, 0, 16, 0, 11], [12, 0, 12], [15, 0, 11], [16, 0, 16, 0, 11], [5, 0, 10, 0, 16], [0, 3, 0, 15], [3, 0, 15], [16, 0, 16], [14, 0, 16], [13, 0, 9], [8, 0, 10, 0, 16], [13, 0, 12, 0, 14], [10, 0, 6, 0, 15], [6, 0, 10, 0, 16], [7, 0, 6, 0, 15], [10, 0, 8, 0, 15], [12, 0, 9, 0, 16], [0, 3, 0, 16], [3, 0, 16], [10, 0, 12, 0, 14], [10, 0, 15], [16, 0, 6, 0, 15], [9, 0, 13], [0, 10], [10], [1, 0, 11], [5, 0, 12, 0, 14], [0, 2, 0, 13], [0, 2, 0, 12], [4, 0, 16], [8, 0, 14], [7, 0, 8, 0, 15], [7, 0, 16], [0, 3, 0, 12], [0, 16, 0, 13], [0, 13, 0, 10], [0, 15, 0, 9], [1, 0, 10], [0, 2], [0, 12, 0, 14], [0, 9, 0, 16], [15, 0, 14], [0, 13], [0, 8], [10, 0, 11], [13, 0, 9, 0, 16], [1, 0, 16], [9, 0, 11], [4, 0, 6, 0, 15], [3, 0, 10, 0, 16], [13, 0, 14], [5, 0, 14], [0, 4], [14, 0, 9], [2, 0, 9, 0, 16], [0, 7, 0, 11], [0, 1, 0, 15]]
def PATH2_TBL : List (List Nat) := [[], [], [], [0], [9, 0, 2, 0, 9], [3, 0, 14, 0, 3], [], [], [13, 0, 8, 0, 1, 0, 10], [8, 0, 4, 0, 11, 0, 8], [], [], [], [], [2, 0, 8, 0, 2], [12, 0, 5, 0, 12], [14, 0, 3, 0, 14, 0], [14, 0, 3, 0, 14], [], [], [], [], [10, 0, 9, 0, 15, 0, 10], [8, 0, 16, 0, 1, 0, 9], [], [], [14, 0, 6, 0, 14, 0, 14], [10, 0, 5, 0, 12, 0, 15], [14, 0, 14, 0, 6, 0, 14], [2, 0, 6, 0, 11, 0, 15], [], [], [], [10, 0, 4, 0, 15, 0, 14, 0, 16], [], [10, 0, 4, 0, 12, 0, 16], [15, 0, 14, 0, 2, 0, 10], [14, 0, 16, 0, 4, 0, 14], [11, 0, 6, 0, 11, 0], [16, 0, 15, 0, 15, 0, 16], [15, 0, 15, 0, 11, 0, 15], [3, 0, 11, 0, 6, 0, 14], [14, 0, 3, 0, 14], [16, 0, 13, 0, 16], [10, 0, 1, 0, 8, 0, 13], [13, 0, 1, 0, 13], [10, 0, 3, 0, 1, 0, 16], [12, 0, 4, 0, 13, 0, 5], [16, 0, 13, 0, 16, 0], [16, 0, 11, 0, 10, 0, 11], [16, 0, 11, 0, 10, 0, 11], [1, 0, 3, 0, 14, 0, 16], [12, 0, 6, 0, 7, 0, 16], [10, 0, 7, 0, 10], [6, 0, 2, 0, 15, 0, 11], [12, 0, 5, 0, 12], [15, 0, 9, 0, 15], [16, 0, 14, 0, 16, 0, 16], [4, 0, 8, 0, 9, 0, 13], [14, 0, 3, 0, 14], [1, 0, 4, 0, 1, 0], [2, 0, 6, 0, 11, 0, 15], [1, 0, 1, 0, 16, 0, 16], [5, 0, 3, 0, 5, 0, 15], [11, 0, 10, 0, 11, 0, 16], [14, 0, 4, 0, 16, 0, 14], [], [], [], [], [4, 0, 2, 0, 15, 0, 13], [9, 0, 16, 0, 5, 0, 14], [], [], [10, 0, 3, 0, 1, 0, 16], [9, 0, 16, 0, 2, 0, 3], [6, 0, 11, 0, 6, 0], [6, 0, 11, 0, 6], [], [], [], [], [14, 0, 7, 0, 11, 0, 13], [15, 0, 11, 0, 15, 0, 15], [10, 0, 7, 0, 10, 0], [10, 0, 7, 0, 10], [], [], [5, 0, 11, 0, 6, 0, 16], [7, 0, 3, 0, 7, 0, 7], [], [], [], [], [5, 0, 12, 0, 5], [5, 0, 12, 0, 5, 0], [10, 0, 7, 0, 10], [16, 0, 7, 0, 1, 0, 5], [9, 0, 2, 0, 9], [13, 0, 7, 0, 13, 0, 14], [10, 0, 3, 0, 1, 0, 16], [12, 0, 1, 0, 4, 0, 12], [9, 0, 2, 0, 9], [11, 0, 6, 0, 11], [2, 0, 8, 0, 2], [5, 0, 2, 0, 6, 0, 8], [11, 0, 3, 0, 3, 0, 11], [5, 0, 9, 0, 4, 0, 15], [13, 0, 7, 0, 13, 0, 14], [3, 0, 8, 0, 7, 0, 15], [16, 0, 6, 0, 16, 0, 12], [7, 0, 14, 0, 12, 0, 16], [4, 0, 6, 0, 13, 0, 14], [7, 0, 8, 0, 9, 0, 10], [3, 0, 14, 0, 3], [7, 0, 8, 0, 9, 0, 10], [5, 0, 12, 0, 5], [1, 0, 6, 0, 13, 0, 11], [16, 0, 5, 0, 8, 0, 16], [8, 0, 15, 0, 8], [7, 0, 10, 0, 7, 0], [7, 0, 14, 0, 12, 0, 16, 0], [14, 0, 4, 0, 16, 0, 14], [12, 0, 11, 0, 11, 0, 12], [1, 0, 4, 0, 1], [10, 0, 4, 0, 12, 0, 16], [10, 0, 6, 0, 10, 0, 13], [16, 0, 8, 0, 5, 0, 16], [], [], [7, 0, 12, 0, 14, 0, 15], [7, 0, 12, 0, 14, 0, 15, 0], [7, 0, 10, 0, 7], [4, 0, 16, 0, 4], [], [], [15, 0, 13, 0, 13, 0, 15], [2, 0, 2, 0, 15, 0, 15], [], [], [], [], [4, 0, 4, 0, 13, 0, 13], [7, 0, 2, 0, 15, 0, 10], [4, 0, 6, 0, 13, 0, 14], [12, 0, 16, 0, 6, 0, 16], [], [], [], [], [11, 0, 6, 0, 11], [11, 0, 6, 0, 11, 0], [], [], [15, 0, 9, 0, 15], [13, 0, 1, 0, 13], [7, 0, 15, 0, 12, 0, 15], [1, 0, 12, 0, 5, 0, 16], [], [], [8, 0, 15, 0, 8, 0], [12, 0, 8, 0, 5, 0, 15], [15, 0, 9, 0, 15], [2, 0, 10, 0, 9, 0, 14], [3, 0, 14, 0, 3, 0], [6, 0, 12, 0, 4, 0, 13], [2, 0, 4, 0, 13, 0, 15], [10, 0, 5, 0, 12, 0, 15], [8, 0, 1, 0, 15, 0, 14], [14, 0, 6, 0, 14, 0, 14], [3, 0, 2, 0, 14, 0, 8], [6, 0, 11, 0, 6], [3, 0, 3, 0, 14, 0, 14], [7, 0, 2, 0, 15, 0, 10], [7, 0, 10, 0, 7], [7, 0, 14, 0, 12, 0, 16], [4, 0, 16, 0, 4], [11, 0, 6, 0, 11, 0], [15, 0, 4, 0, 14, 0, 12], [14, 0, 6, 0, 14, 0, 14], [11, 0, 10, 0, 11, 0, 16], [9, 0, 2, 0, 9, 0], [13, 0, 1, 0, 13], [2, 0, 4, 0, 13, 0, 15], [4, 0, 2, 0, 15, 0, 13], [3, 0, 11, 0, 6, 0, 14], [5, 0, 1, 0, 7, 0, 16], [12, 0, 14, 0, 4, 0, 15], [7, 0, 13, 0, 1, 0, 16], [5, 0, 16, 0, 1, 0, 12], [15, 0, 7, 0, 11, 0, 14], [2, 0, 8, 0, 2, 0], [7, 0, 14, 0, 12, 0, 16], [13, 0, 13, 0, 5, 0, 13], [], [], [], [], [15, 0, 4, 0, 14, 0, 12], [5, 0, 1, 0, 7, 0, 16], [], [], [10, 0, 1, 0, 8, 0, 13], [12, 0, 6, 0, 7, 0, 16], [16, 0, 13, 0, 16, 0], [16, 0, 13, 0, 16], [], [], [], [], [13, 0, 14, 0, 5, 0, 11], [10, 0, 2, 0, 14, 0, 15], [6, 0, 4, 0, 11, 0, 16], [16, 0, 12, 0, 4, 0, 10], [], [], [16, 0, 5, 0, 8, 0, 16], [13, 0, 3, 0, 15, 0, 13], [], [], [], [], [5, 0, 7, 0, 10, 0, 12], [13, 0, 15, 0, 3, 0, 13], [16, 0, 16, 0, 14, 0, 16], [12, 0, 5, 0, 12, 0], [10, 0, 7, 0, 10, 0], [16, 0, 16, 0, 14, 0, 16], [6, 0, 4, 0, 11, 0, 16], [14, 0, 16, 0, 4, 0, 14], [16, 0, 13, 0, 16], [15, 0, 16, 0, 10, 0, 15], [6, 0, 12, 0, 4, 0, 13], [5, 0, 11, 0, 6, 0, 16], [1, 0, 4, 0, 1], [3, 0, 6, 0, 2, 0, 15], [13, 0, 13, 0, 5, 0, 13], [8, 0, 15, 0, 8], [11, 0, 13, 0, 2, 0, 16], [15, 0, 9, 0, 15, 0], [16, 0, 15, 0, 15, 0, 16, 0], [11, 0, 6, 0, 11], [15, 0, 7, 0, 11, 0, 14], [7, 0, 16, 0, 9, 0, 4], [0], [6, 0, 7, 0, 2, 0, 16], [16, 0, 11, 0, 14, 0, 11, 0, 16], [0], [3, 0, 3, 0, 14, 0, 14], [1, 0, 2, 0, 15, 0, 16], [13, 0, 1, 0, 13, 0], [1, 0, 2, 0, 15, 0, 16], [16, 0, 13, 0, 16, 0], [14, 0, 3, 0, 14, 0], [4, 0, 2, 0, 15, 0, 13], [12, 0, 6, 0, 7, 0, 16]]
def PATH3_2_TBL : List (List Nat) := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [6, 0, 5, 0, 12, 0, 11], [6, 0, 5, 0, 12, 0, 11], [7, 0, 7, 0, 10, 0, 10], [7, 0, 7, 0, 10, 0, 10], [], [], [], [], [], [5, 0, 5, 0, 12, 0, 12], [], [], [4, 0, 13, 0, 16, 0, 6], [4, 0, 13, 0, 16, 0, 6], [], [0, 10, 0, 6, 0, 10, 0, 13], [], [], [], [], [], [], [], [], [], [], [4, 0, 13, 0, 16, 0, 6], [4, 0, 13, 0, 16, 0, 6], [], [4, 0, 13, 0, 16, 0, 6], [], [], [], [], [], [], [], [], [], [0, 16, 0, 16, 0, 14, 0, 16], [0, 16, 0, 16, 0, 14, 0, 16], [0, 16, 0, 16, 0, 14, 0, 16], [], [], [], [], [1, 0, 1, 0, 16, 0, 16], [1, 0, 1, 0, 16, 0, 16], [], [1, 0, 1, 0, 16, 0, 16], [16, 0, 5, 0, 3, 0, 5, 0, 16], [16, 0, 5, 0, 3, 0, 5, 0, 16], [], [], [], [], [4, 0, 13, 0, 16, 0, 6], [], [], [], [0, 16, 0, 16, 0, 14, 0, 16], [0, 16, 0, 16, 0, 14, 0, 16], [11, 0, 1, 0, 4, 0, 13], [], [], [], [], [], [2, 0, 7, 0, 10, 0, 15], [], [7, 0, 8, 0, 9, 0, 10], [7, 0, 8, 0, 9, 0, 10], [], [], [0, 16, 0, 11, 0, 10, 0, 11], [], [], [], [], [], [2, 0, 7, 0, 10, 0, 15], [2, 0, 7, 0, 10, 0, 15], [], [], [], [], [], [], [], [], [], [], [], [], [11, 0, 1, 0, 4, 0, 13], [11, 0, 1, 0, 4, 0, 13], [11, 0, 1, 0, 4, 0, 13], [], [7, 0, 8, 0, 9, 0, 10], [], [7, 0, 8, 0, 9, 0, 10], [7, 0, 8, 0, 9, 0, 10], [], [], [], [], [8, 0, 14, 0, 8, 0, 14, 0, 14], [8, 0, 14, 0, 8, 0, 14, 0, 14], [8, 0, 14, 0, 8, 0, 14, 0, 14], [], [], [], [], [], [], [], [], [7, 0, 7, 0, 10, 0, 10], [1, 0, 2, 0, 15, 0, 16], [1, 0, 2, 0, 15, 0, 16], [], [], [], [1, 0, 2, 0, 15, 0, 16], [], [], [], [], [6, 0, 2, 0, 15, 0, 11], [6, 0, 2, 0, 15, 0, 11], [5, 0, 6, 0, 11, 0, 12], [5, 0, 6, 0, 11, 0, 12], [], [], [], [], [], [0, 16, 0, 16, 0, 14, 0, 16], [], [], [0, 10, 0, 6, 0, 10, 0, 13], [0, 10, 0, 6, 0, 10, 0, 13], [], [7, 0, 8, 0, 9, 0, 10], [], [], [], [2, 0, 7, 0, 10, 0, 15], [2, 0, 7, 0, 10, 0, 15], [2, 0, 7, 0, 10, 0, 15], [], [], [], [], [0, 10, 0, 6, 0, 10, 0, 13], [0, 10, 0, 6, 0, 10, 0, 13], [], [0, 10, 0, 6, 0, 10, 0, 13], [], [], [], [], [], [], [], [], [], [5, 0, 6, 0, 11, 0, 12], [5, 0, 6, 0, 11, 0, 12], [5, 0, 6, 0, 11, 0, 12], [], [], [], [], [7, 0, 7, 0, 10, 0, 10], [7, 0, 7, 0, 10, 0, 10], [], [7, 0, 7, 0, 10, 0, 10], [0, 16, 0, 11, 0, 10, 0, 11], [0, 16, 0, 11, 0, 10, 0, 11], [], [], [], [], [0, 15, 0, 5, 0, 3, 0, 5], [], [], [], [11, 0, 1, 0, 4, 0, 13], [11, 0, 1, 0, 4, 0, 13], [5, 0, 6, 0, 11, 0, 12], [], [], [], [], [], [8, 0, 14, 0, 8, 0, 14, 0, 14], [], [], [], [], [], [1, 0, 1, 0, 16, 0, 16], [], [], [], [], [], [7, 0, 9, 0, 7, 0, 4, 0, 16], [7, 0, 9, 0, 7, 0, 4, 0, 16], [], [], [], [], [0, 16, 0, 11, 0, 10, 0, 11], [], [0, 16, 0, 11, 0, 10, 0, 11], [0, 16, 0, 11, 0, 10, 0, 11], [], [], [], [], [5, 0, 5, 0, 12, 0, 12], [5, 0, 5, 0, 12, 0, 12], [5, 0, 5, 0, 12, 0, 12], [], [0, 15, 0, 5, 0, 3, 0, 5], [], [0, 15, 0, 5, 0, 3, 0, 5], [0, 15, 0, 5, 0, 3, 0, 5], [], [], [], [], [1, 0, 2, 0, 15, 0, 16], [1, 0, 2, 0, 15, 0, 16], [1, 0, 2, 0, 15, 0, 16], [], [], [], [], []]
def PATH3_32_TBL : List (List Nat) := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [12, 0, 4, 0, 13, 0, 5], [6, 0, 5, 0, 12, 0, 11], [], [], [], [], [], [], [4, 0, 12, 0, 5, 0, 13], [0, 14, 0, 15, 0, 1, 0, 8], [], [], [], [], [9, 0, 5, 0, 8, 0, 6], [], [], [], [], [16, 0, 8, 0, 5, 0, 16], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [13, 0, 14, 0, 12, 0, 2, 0, 16], [13, 0, 3, 0, 14, 0, 4], [], [], [], [], [2, 0, 1, 0, 16, 0, 15], [], [], [], [], [8, 0, 16, 0, 1, 0, 9], [], [], [0, 8, 0, 14, 0, 5, 0, 14], [], [], [], [], [11, 0, 11, 0, 16, 0, 11, 0, 16], [], [], [], [], [6, 0, 5, 0, 12, 0, 11, 16, 0, 8, 0, 5, 0, 16], [0, 15, 0, 12, 0, 15, 0, 7], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
def PATH3_34_TBL : List (List Nat) := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [11, 0, 6, 0, 10, 0, 13, 0, 16], [], [], [], [], [], [6, 0, 5, 0, 12, 0, 11], [], [], [], [], [], [0, 5, 0, 3, 0, 5, 0, 15], [3, 0, 1, 0, 16, 0, 14], [], [], [16, 0, 5, 0, 3, 0, 5, 0, 16], [16, 0, 5, 0, 3, 0, 5, 0, 16], [], [7, 0, 2, 0, 15, 0, 10], [], [], [12, 0, 1, 0, 4, 0, 12], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [16, 0, 5, 0, 3, 0, 5, 0, 16], [], [], [], [], [], [6, 0, 6, 0, 11, 0, 11], [], [], [], [2, 0, 1, 0, 16, 0, 15], [], [0, 13, 0, 10, 0, 6, 0, 10], [], [], [], [0, 11, 0, 10, 0, 11, 0, 16], [], [], [0, 5, 0, 3, 0, 5, 0, 15, 0, 16, 0, 14, 0, 16, 0, 16], [], [2, 0, 1, 0, 16, 0, 15], [0, 16, 0, 14, 0, 16, 0, 16], [], [], [12, 0, 1, 0, 4, 0, 12], [12, 0, 13, 0, 11, 0, 8, 0, 15], [], [6, 0, 5, 0, 12, 0, 11], [], [], [6, 0, 5, 0, 12, 0, 11], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [8, 0, 8, 0, 9, 0, 9], [], [0, 16, 0, 14, 0, 16, 0, 16], [], [], [], [8, 0, 7, 0, 10, 0, 9], [], [], [], [], [], [2, 0, 2, 0, 15, 0, 15], [], [], [8, 0, 7, 0, 10, 0, 9], [7, 0, 2, 0, 15, 0, 10], [], [6, 0, 6, 0, 11, 0, 11], [], [], [8, 0, 9, 0, 7, 0, 4, 0, 15], [], [], [], [0, 16, 0, 14, 0, 16, 0, 16], [], [5, 0, 13, 0, 16, 0, 5], [8, 0, 7, 0, 10, 0, 9], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 11, 0, 10, 0, 11, 0, 16], [], [], [], [], [], [3, 0, 7, 0, 10, 0, 14], [], [], [], [5, 0, 13, 0, 16, 0, 5], [], [12, 0, 1, 0, 4, 0, 12], [], [], [], [7, 0, 7, 0, 5, 0, 14, 0, 15], [3, 0, 7, 0, 10, 0, 14], [], [], [], [], [8, 0, 8, 0, 9, 0, 9], [7, 0, 5, 0, 12, 0, 10], [], [], [3, 0, 1, 0, 16, 0, 14], [], [7, 0, 5, 0, 12, 0, 10], [0, 5, 0, 3, 0, 5, 0, 15], []]

@[inline] def path1 (b : Nat) : List Nat := PATH1_TBL.getD b []
@[inline] def path2 (b : Nat) : List Nat := PATH2_TBL.getD b []
@[inline] def path3 (b2 b3 : Nat) : List Nat :=
  if b2 == 2 then PATH3_2_TBL.getD b3 []
  else if b2 == 32 then PATH3_32_TBL.getD b3 []
  else PATH3_34_TBL.getD b3 []

private theorem path1_sound :
    allPow2 8 0 (fun b => (b == 0) || (applyWordB (path1 b) b == 1)) = true := by
  decide

private theorem path2_sound :
    allPow2 8 0 (fun b =>
      (sympForm 1 b == 0) ||
      ((applyWordB (path2 b) 1 == 1) &&
       (let b2' := applyWordB (path2 b) b
        (b2' == 2) || (b2' == 32) || (b2' == 34)))) = true := by
  decide

def WITT10_LIST : List (Nat × Nat × Nat) :=
  [(1, 2, 4), (1, 2, 5), (1, 2, 9), (1, 2, 33), (1, 2, 34), (1, 2, 35), (1, 32, 38), (1, 34, 37), (1, 34, 48), (1, 34, 51)]

private theorem path3_sound :
    ([2, 32, 34]).all (fun b2 =>
      allPow2 8 0 (fun b3 =>
        (sympForm 1 b3 == 0) || (sympForm b2 b3 == 0) || inSpanF4 1 b2 b3 ||
        (sympOrd (sympForm 1 b2) > sympOrd (sympForm 1 b3)) ||
        (sympOrd (sympForm 1 b3) > sympOrd (sympForm b2 b3)) ||
        ((applyWordB (path3 b2 b3) 1 == 1) &&
         (applyWordB (path3 b2 b3) b2 == b2) &&
         WITT10_LIST.contains (1, b2, applyWordB (path3 b2 b3) b3)))) = true := by
  decide

private theorem applyOpB_zero (op : Nat) : applyOpB op 0 = 0 := by
  unfold applyOpB; split
  · decide
  · simp [mulFast]

private theorem invOpB_lt256 (op b : Nat) : invOpB op b < 256 := by
  unfold invOpB; split; · exact T1_lt256 b
  · exact mulFast_lt256 _ _

private theorem invOpB_zero (op : Nat) : invOpB op 0 = 0 := by
  unfold invOpB; split
  · decide
  · simp [mulFast]

private theorem applyOpB_invOpB (op x : Nat) (hx : x < 256) :
    applyOpB op (invOpB op x) = x ∧ invOpB op (applyOpB op x) = x := by
  unfold applyOpB invOpB; split
  · have h := all256_spec _ T1_basic_props x hx; simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1, h.1.1.1⟩
  · have hprod : mulFast (powFast (mu85 ((5 * op) % 85)) 64) (powFast (mu85 ((5 * (17 - (op % 17))) % 85)) 64) = 1 := by
      have hd : allPow2 5 0 (fun r => (r >= 17) ||
        (mulFast (powFast (mu85 ((5 * r) % 85)) 64) (powFast (mu85 ((5 * (17 - r)) % 85)) 64) == 1)) = true := by decide
      have h5op : (5 * op) % 85 = (5 * (op % 17)) % 85 := by omega
      have h := allPow2_spec 5 0 _ hd (op % 17) (Nat.zero_le _) (by have := Nat.mod_lt op (by omega : 17 > 0); omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with hge | heq; · have := Nat.mod_lt op (by omega : 17 > 0); omega
      · rw [h5op]; exact heq
    constructor
    · rw [← mulFast_assoc _ _ x (powFast_lt256 _ _) (powFast_lt256 _ _) hx, hprod, mulFast_one_left x hx]
    · rw [← mulFast_assoc _ _ x (powFast_lt256 _ _) (powFast_lt256 _ _) hx, mulFast_comm _ (powFast (mu85 ((5 * op) % 85)) 64), hprod, mulFast_one_left x hx]

private theorem applyWordB_lt256 (w : List Nat) (x : Nat) (hx : x < 256) : applyWordB w x < 256 := by
  induction w generalizing x with
  | nil => exact hx
  | cons op rest ih => exact ih (applyOpB op x) (applyOpB_lt256 op x)

private theorem invWordB_lt256 (w : List Nat) (x : Nat) (hx : x < 256) : invWordB w x < 256 := by
  induction w generalizing x with
  | nil => exact hx
  | cons op rest ih => unfold invWordB; exact invOpB_lt256 op _

private theorem applyWordB_zero (w : List Nat) : applyWordB w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons op rest ih => unfold applyWordB; rw [applyOpB_zero, ih]

private theorem invWordB_zero (w : List Nat) : invWordB w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons op rest ih => unfold invWordB; rw [ih, invOpB_zero]

private theorem applyWordB_invWordB (w : List Nat) (x : Nat) (hx : x < 256) :
    applyWordB w (invWordB w x) = x ∧ invWordB w (applyWordB w x) = x := by
  induction w generalizing x with
  | nil => exact ⟨rfl, rfl⟩
  | cons op rest ih =>
    unfold applyWordB invWordB
    constructor
    · rw [(applyOpB_invOpB op _ (invWordB_lt256 rest x hx)).1]; exact (ih x hx).1
    · rw [(ih (applyOpB op x) (applyOpB_lt256 op x)).2]; exact (applyOpB_invOpB op x hx).2

private theorem applyWordB_append (w1 w2 : List Nat) (x : Nat) :
    applyWordB (w1 ++ w2) x = applyWordB w2 (applyWordB w1 x) := by
  induction w1 generalizing x with
  | nil => rfl
  | cons op rest ih => exact ih (applyOpB op x)

private theorem applyWordB_inj (w : List Nat) (x y : Nat) (hx : x < 256) (hy : y < 256)
    (heq : applyWordB w x = applyWordB w y) : x = y := by
  have h := congrArg (invWordB w) heq
  rwa [(applyWordB_invWordB w x hx).2, (applyWordB_invWordB w y hy).2] at h

private theorem invWordB_nz (w : List Nat) (x : Nat) (h1 : 1 ≤ x) (h2 : x < 256) :
    1 ≤ invWordB w x ∧ invWordB w x < 256 := by
  refine ⟨?_, invWordB_lt256 w x h2⟩
  by_cases hz : invWordB w x = 0
  · have := (applyWordB_invWordB w x h2).1; rw [hz, applyWordB_zero] at this; omega
  · omega

private theorem applyOpB_preserves_symp_and_span (op x y z : Nat) (hx : x < 256) (hy : y < 256) (hz : z < 256) :
    (sympForm (applyOpB op x) (applyOpB op y) = sympForm x y) ∧
    (inSpanF4 (applyOpB op x) (applyOpB op y) (applyOpB op z) = inSpanF4 x y z) ∧
    (inF4Line (applyOpB op x) (applyOpB op z) = inF4Line x z) := by
  have hlin : ∀ u v c1 c2, u < 256 → v < 256 → (c1 = 0 ∨ c1 = 1 ∨ c1 = 214 ∨ c1 = 215) → (c2 = 0 ∨ c2 = 1 ∨ c2 = 214 ∨ c2 = 215) →
      applyOpB op (mulFast c1 u ^^^ mulFast c2 v) = mulFast c1 (applyOpB op u) ^^^ mulFast c2 (applyOpB op v) := by
    intro u v c1 c2 hu hv hc1 hc2
    have hsc : ∀ c w, (c = 0 ∨ c = 1 ∨ c = 214 ∨ c = 215) → w < 256 → applyOpB op (mulFast c w) = mulFast c (applyOpB op w) := by
      intro c w hc hw; unfold applyOpB; split
      · rcases hc with rfl | rfl | rfl | rfl
        · simp [mulFast_zero_left]; decide
        · rw [mulFast_one_left w hw, mulFast_one_left _ (T1_lt256 _)]
        · have h := all256_spec _ T1_basic_props w hw; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2
        · have h := all256_spec _ T1_basic_props w hw; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2
      · have hclt : c < 256 := by rcases hc with rfl | rfl | rfl | rfl <;> omega
        rw [← mulFast_assoc _ c w (powFast_lt256 _ _) hclt hw, mulFast_comm _ c,
            mulFast_assoc c _ w hclt (powFast_lt256 _ _) hw]
    have hadd : ∀ a b, a < 256 → b < 256 → applyOpB op (a ^^^ b) = applyOpB op a ^^^ applyOpB op b := by
      intro a b ha hb; unfold applyOpB; split
      · exact T1_xor a b ha hb
      · exact mulFast_xor_right _ a b (powFast_lt256 _ _) ha hb
    rw [hadd _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _), hsc c1 u hc1 hu, hsc c2 v hc2 hv]
  have hsymp : sympForm (applyOpB op x) (applyOpB op y) = sympForm x y := by
    unfold applyOpB sympForm; split
    · have hd : allPow2 3 0 (fun b1 => allPow2 3 0 (fun b2 =>
        tr4 (mulFast (T1 (1 <<< b1)) (powFast (T1 (1 <<< b2)) 16)) == tr4 (mulFast (1 <<< b1) (powFast (1 <<< b2) 16)))) = true := by decide
      have hp16 : ∀ u v, u < 256 → v < 256 → powFast (u ^^^ v) 16 = powFast u 16 ^^^ powFast v 16 := fun u v hu hv => by
        simpa [show (1 <<< 4) = 16 from rfl] using powFast_pow2_xor 4 u v hu hv
      have hT1_0 : T1 0 = 0 := by decide
      have hbit : ∀ b1 v, b1 < 8 → v < 256 → tr4 (mulFast (T1 (1 <<< b1)) (powFast (T1 v) 16)) = tr4 (mulFast (1 <<< b1) (powFast v 16)) := fun b1 v hb1 hv => by
        apply lin_lift_8 (fun z => tr4 (mulFast (T1 (1 <<< b1)) (powFast (T1 z) 16))) (fun z => tr4 (mulFast (1 <<< b1) (powFast z 16)))
          (by simp [hT1_0, powFast, mulFast, tr4]) (by simp [powFast, mulFast, tr4])
          (fun u w hu hw => by dsimp only; rw [T1_xor u w hu hw, hp16 _ _ (T1_lt256 _) (T1_lt256 _), mulFast_xor_right _ _ _ (T1_lt256 _) (powFast_lt256 _ _) (powFast_lt256 _ _), tr4_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)])
          (fun u w hu hw => by dsimp only; rw [hp16 u w hu hw, mulFast_xor_right _ _ _ (shl_lt256 b1 hb1) (powFast_lt256 _ _) (powFast_lt256 _ _), tr4_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)])
          (fun b2 hb2 => eq_of_beq (allPow2_spec 3 0 _ (allPow2_spec 3 0 _ hd b1 (Nat.zero_le _) (by omega)) b2 (Nat.zero_le _) (by omega))) v hv
      apply lin_lift_8 (fun z => tr4 (mulFast (T1 z) (powFast (T1 y) 16))) (fun z => tr4 (mulFast z (powFast y 16)))
        (by simp [hT1_0, mulFast, tr4, powFast]) (by simp [mulFast, tr4, powFast])
        (fun u w hu hw => by dsimp only; rw [T1_xor u w hu hw, mulFast_xor_left _ _ _ (T1_lt256 _) (T1_lt256 _) (powFast_lt256 _ _), tr4_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)])
        (fun u w hu hw => by dsimp only; rw [mulFast_xor_left u w _ hu hw (powFast_lt256 _ _), tr4_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)])
        (fun b1 hb1 => hbit b1 y hb1 hy) x hx
    · have h17 : mulFast (powFast (mu85 ((5 * op) % 85)) 64) (powFast (powFast (mu85 ((5 * op) % 85)) 64) 16) = 1 := by
        have hd : allPow2 5 0 (fun r => (r >= 17) ||
          (mulFast (powFast (mu85 ((5 * r) % 85)) 64) (powFast (powFast (mu85 ((5 * r) % 85)) 64) 16) == 1)) = true := by decide
        have h5op : (5 * op) % 85 = (5 * (op % 17)) % 85 := by omega
        have h := allPow2_spec 5 0 _ hd (op % 17) (Nat.zero_le _) (by have := Nat.mod_lt op (by omega : 17 > 0); omega)
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        rcases h with hge | heq
        · have := Nat.mod_lt op (by omega : 17 > 0); omega
        · rw [h5op]; exact heq
      rw [powFast_mul_distrib _ y 16 (powFast_lt256 _ _) hy]
      have hre : mulFast (mulFast (powFast (mu85 ((5 * op) % 85)) 64) x) (mulFast (powFast (powFast (mu85 ((5 * op) % 85)) 64) 16) (powFast y 16)) =
                 mulFast (mulFast (powFast (mu85 ((5 * op) % 85)) 64) (powFast (powFast (mu85 ((5 * op) % 85)) 64) 16)) (mulFast x (powFast y 16)) := by
        rw [mulFast_assoc _ x _ (powFast_lt256 _ _) hx (mulFast_lt256 _ _),
            ← mulFast_assoc x _ _ hx (powFast_lt256 _ _) (powFast_lt256 _ _),
            mulFast_comm x (powFast (powFast (mu85 ((5 * op) % 85)) 64) 16),
            mulFast_assoc _ x _ (powFast_lt256 _ _) hx (powFast_lt256 _ _),
            ← mulFast_assoc _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (mulFast_lt256 _ _)]
      rw [hre, h17, mulFast_one_left _ (mulFast_lt256 _ _)]
  have hbij : ∀ a b, a < 256 → b < 256 → (applyOpB op a == applyOpB op b) = (a == b) := fun a b ha hb => by
    by_cases hab : a = b; · simp [hab]
    · have hne : applyOpB op a ≠ applyOpB op b := fun heq => by
        have h := congrArg (invOpB op) heq
        rw [(applyOpB_invOpB op a ha).2, (applyOpB_invOpB op b hb).2] at h; exact hab h
      simp [beq_false_of_ne hab, beq_false_of_ne hne]
  have h1 : ∀ c1 c2, (c1 = 0 ∨ c1 = 1 ∨ c1 = 214 ∨ c1 = 215) → (c2 = 0 ∨ c2 = 1 ∨ c2 = 214 ∨ c2 = 215) →
      (applyOpB op z == (mulFast c1 (applyOpB op x) ^^^ mulFast c2 (applyOpB op y))) = (z == (mulFast c1 x ^^^ mulFast c2 y)) := fun c1 c2 hc1 hc2 => by
    rw [← hlin x y c1 c2 hx hy hc1 hc2]; exact hbij z _ hz (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _))
  have h1x : mulFast 1 x = x := mulFast_one_left x hx
  have h1y : mulFast 1 y = y := mulFast_one_left y hy
  have h1ox : mulFast 1 (applyOpB op x) = applyOpB op x := mulFast_one_left _ (applyOpB_lt256 _ _)
  have h1oy : mulFast 1 (applyOpB op y) = applyOpB op y := mulFast_one_left _ (applyOpB_lt256 _ _)
  have h00 := h1 0 0 (Or.inl rfl) (Or.inl rfl); simp only [mulFast_zero_left, Nat.xor_zero] at h00
  have h10 := h1 1 0 (Or.inr (Or.inl rfl)) (Or.inl rfl); simp only [mulFast_zero_left, Nat.xor_zero, h1x, h1ox] at h10
  have hw0 := h1 214 0 (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl); simp only [mulFast_zero_left, Nat.xor_zero] at hw0
  have hw20 := h1 215 0 (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl); simp only [mulFast_zero_left, Nat.xor_zero] at hw20
  have h01 := h1 0 1 (Or.inl rfl) (Or.inr (Or.inl rfl)); simp only [mulFast_zero_left, Nat.zero_xor, h1y, h1oy] at h01
  have h11 := h1 1 1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)); simp only [h1x, h1y, h1ox, h1oy] at h11
  have hw1 := h1 214 1 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)); simp only [h1y, h1oy] at hw1
  have hw21 := h1 215 1 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)); simp only [h1y, h1oy] at hw21
  have h0w := h1 0 214 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))); simp only [mulFast_zero_left, Nat.zero_xor] at h0w
  have h1w := h1 1 214 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))); simp only [h1x, h1ox] at h1w
  have hww := h1 214 214 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl)))
  have hw2w := h1 215 214 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl)))
  have h0w2 := h1 0 215 (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))); simp only [mulFast_zero_left, Nat.zero_xor] at h0w2
  have h1w2 := h1 1 215 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))); simp only [h1x, h1ox] at h1w2
  have hww2 := h1 214 215 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
  have hw2w2 := h1 215 215 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl)))
  refine ⟨hsymp, ?_, ?_⟩
  · unfold inSpanF4; rw [h00, h10, hw0, hw20, h01, h11, hw1, hw21, h0w, h1w, hww, hw2w, h0w2, h1w2, hww2, hw2w2]
  · unfold inF4Line; rw [h00, h10, hw0, hw20]

private theorem applyWordB_preserves_symp_and_span (w : List Nat) (x y z : Nat) (hx : x < 256) (hy : y < 256) (hz : z < 256) :
    (sympForm (applyWordB w x) (applyWordB w y) = sympForm x y) ∧
    (inSpanF4 (applyWordB w x) (applyWordB w y) (applyWordB w z) = inSpanF4 x y z) ∧
    (inF4Line (applyWordB w x) (applyWordB w z) = inF4Line x z) := by
  induction w generalizing x y z with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons op rest ih =>
    unfold applyWordB
    have h1 := applyOpB_preserves_symp_and_span op x y z hx hy hz
    have h2 := ih (applyOpB op x) (applyOpB op y) (applyOpB op z) (applyOpB_lt256 _ _) (applyOpB_lt256 _ _) (applyOpB_lt256 _ _)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-! ## Section 4: Geometric 3-Edge-Non-Isotropic Symplectic Triangle Theorem (`|S| ≥ 37 ⟹ ∃ sorted triangle`) -/

private theorem sympForm_symm (x y : Nat) (hx : x < 256) (hy : y < 256) :
    sympForm x y = sympForm y x := by
  unfold sympForm
  have htr16 : ∀ z, z < 256 → tr4 (powFast z 16) = tr4 z := fun z hz => by
    have hd : allPow2 8 0 (fun a => tr4 (powFast a 16) == tr4 a) = true := by decide
    exact eq_of_beq (all256_spec _ hd z hz)
  have hp256 : powFast (powFast y 16) 16 = y := by
    have hd : allPow2 8 0 (fun a => powFast (powFast a 16) 16 == a) = true := by decide
    exact eq_of_beq (all256_spec _ hd y hy)
  rw [← htr16 _ (mulFast_lt256 _ _), powFast_mul_distrib x (powFast y 16) 16 hx (powFast_lt256 _ _),
      hp256, mulFast_comm (powFast x 16) y]

private theorem mem_of_contains {α : Type} [BEq α] [LawfulBEq α] (L : List α) (x : α)
    (h : L.contains x = true) : x ∈ L := by
  induction L with
  | nil => simp [List.contains, List.elem] at h
  | cons a rest ih =>
    simp only [List.contains, List.elem] at h
    cases hxa : (x == a)
    · rw [hxa] at h; exact List.Mem.tail a (ih h)
    · rw [eq_of_beq hxa]; exact List.Mem.head rest

private theorem contains_of_mem {α : Type} [BEq α] [LawfulBEq α] (L : List α) (x : α)
    (h : x ∈ L) : L.contains x = true := by
  induction L with
  | nil => cases h
  | cons a rest ih =>
    simp only [List.contains, List.elem]
    cases h with
    | head => simp
    | tail _ h' =>
      cases hxa : (x == a)
      · exact ih h'
      · rfl

private theorem sumNatPow2_exists_pos (d base : Nat) (f : Nat → Nat)
    (h : 0 < sumNatPow2 d base f) :
    ∃ x, base ≤ x ∧ x < base + (1 <<< d) ∧ 0 < f x := by
  induction d generalizing base with
  | zero => exact ⟨base, Nat.le_refl _, by simp [Nat.shiftLeft_eq], h⟩
  | succ d ih =>
    unfold sumNatPow2 at h
    have hsh : 1 <<< (d + 1) = (1 <<< d) + (1 <<< d) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    by_cases h1 : 0 < sumNatPow2 d base f
    · rcases ih base h1 with ⟨x, hx1, hx2, hx3⟩; exact ⟨x, hx1, by omega, hx3⟩
    · rcases ih (base + (1 <<< d)) (by omega) with ⟨x, hx1, hx2, hx3⟩; exact ⟨x, by omega, by omega, hx3⟩

private theorem sumNatPow2_indicator_le_one (a : Nat) :
    sumNatPow2 8 0 (fun x => if x == a then 1 else 0) ≤ 1 := by
  have hgen : ∀ d b, sumNatPow2 d b (fun x => if x == a then 1 else 0) ≤ if b ≤ a && a < b + (1 <<< d) then 1 else 0 := by
    intro d; induction d with
    | zero =>
      intro b; unfold sumNatPow2
      by_cases hba : b = a
      · subst hba; simp [show 1 <<< 0 = 1 from rfl]
      · simp [beq_false_of_ne hba]
    | succ d ih =>
      intro b; unfold sumNatPow2
      have hsh : 1 <<< (d + 1) = (1 <<< d) + (1 <<< d) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      have h1 := ih b; have h2 := ih (b + (1 <<< d))
      by_cases hlt : a < b + (1 <<< d)
      · by_cases hge : b ≤ a
        · have hf : ¬(b + (1 <<< d) ≤ a) := by omega
          have hlt2 : a < b + (1 <<< (d + 1)) := by omega
          simp only [hge, hlt, hf, hlt2, decide_true, decide_false, Bool.true_and, Bool.false_and, ↓reduceIte, Bool.false_eq_true] at h1 h2 ⊢; omega
        · have hf : ¬(b + (1 <<< d) ≤ a) := by omega
          simp only [hge, hf, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢; omega
      · by_cases hlt2 : a < b + (1 <<< (d + 1))
        · have hge1 : b ≤ a := by omega
          have hge2 : b + (1 <<< d) ≤ a := by omega
          have hlt3 : a < b + (1 <<< d) + (1 <<< d) := by omega
          simp only [hlt, hge1, hge2, hlt2, hlt3, decide_true, decide_false, Bool.true_and, Bool.and_false, ↓reduceIte, Bool.false_eq_true] at h1 h2 ⊢; omega
        · have hf : ¬(a < b + (1 <<< d) + (1 <<< d)) := by omega
          simp only [hlt, hlt2, hf, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢; omega
  have h := hgen 8 0; split at h <;> omega

private theorem sumNatPow2_le_filter_length (L : List Nat) (p : Nat → Bool)
    (hcov : ∀ x, x < 256 → p x = true → L.contains x = true) :
    sumNatPow2 8 0 (fun x => if p x then 1 else 0) ≤ (L.filter p).length := by
  induction L generalizing p with
  | nil =>
    have h0 : sumNatPow2 8 0 (fun x => if p x then 1 else 0) = sumNatPow2 8 0 (fun _ => 0) := by
      apply sumNatPow2_congr; intro x _ hx
      cases hp : p x; · rfl
      · have := hcov x (by simpa using hx) hp; simp [List.contains] at this
    have hz : sumNatPow2 8 0 (fun _ => 0) = 0 := by decide
    rw [h0, hz]; exact Nat.zero_le _
  | cons a rest ih =>
    let p' : Nat → Bool := fun x => if x == a then false else p x
    have hcov' : ∀ x, x < 256 → p' x = true → rest.contains x = true := by
      intro x hx hp'
      dsimp only [p'] at hp'
      by_cases hxa : x = a
      · subst hxa; simp at hp'
      · simp only [beq_false_of_ne hxa, Bool.false_eq_true, ↓reduceIte] at hp'
        have hm := hcov x hx hp'
        simp only [List.contains, List.elem_cons, beq_false_of_ne hxa, Bool.false_or] at hm
        exact hm
    have hrest := ih p' hcov'
    have hfilt_le : ∀ (ms : List Nat), (ms.filter p').length ≤ (ms.filter p).length := by
      intro ms; induction ms with
      | nil => exact Nat.le_refl 0
      | cons y ys ihy =>
        simp only [List.filter_cons]
        cases hpy : p y
        · have : p' y = false := by
            dsimp only [p']; split
            · rfl
            · exact hpy
          simp [this]; exact ihy
        · cases hp'y : p' y <;> simp <;> omega
    have hstep : sumNatPow2 8 0 (fun x => if p x then 1 else 0) ≤
        sumNatPow2 8 0 (fun x => if p' x then 1 else 0) + (if p a then 1 else 0) := by
      have h1 : sumNatPow2 8 0 (fun x => if p x then 1 else 0) ≤
          sumNatPow2 8 0 (fun x => (if p' x then 1 else 0) + (if p a then (if x == a then 1 else 0) else 0)) := by
        apply sumNatPow2_le; intro x _ _
        dsimp only [p']
        by_cases hxa : x = a
        · subst hxa; simp
        · simp [beq_false_of_ne hxa]
      rw [sumNatPow2_add] at h1
      have h2 : sumNatPow2 8 0 (fun x => if p a then (if x == a then 1 else 0) else 0) ≤ if p a then 1 else 0 := by
        cases p a
        · have : sumNatPow2 8 0 (fun _ => 0) = 0 := by decide
          simpa using Nat.le_of_eq this
        · simpa using sumNatPow2_indicator_le_one a
      omega
    have hcons : ((a :: rest).filter p).length = (if p a then 1 else 0) + (rest.filter p).length := by
      simp only [List.filter_cons]; cases p a <;> simp <;> omega
    have hf := hfilt_le rest
    omega

def PERP1_LIST : List Nat :=
  [1, 6, 7, 10, 11, 12, 13, 18, 19, 20, 21, 24, 25, 30, 31, 66, 67, 68, 69, 72, 73, 78, 79, 80, 81, 86, 87, 90, 91, 92, 93, 128, 129, 134, 135, 138, 139, 140, 141, 146, 147, 148, 149, 152, 153, 158, 159, 194, 195, 196, 197, 200, 201, 206, 207, 208, 209, 214, 215, 218, 219, 220, 221]

private def checkPerp1Row (v : Nat) : Bool :=
  inF4Line 1 v || ((PERP1_LIST.filter (fun w => sympForm v w == 0)).length == 15)

private theorem perp1_cover_ok :
    allPow2 8 0 (fun w => (w == 0) || (sympForm 1 w != 0) || PERP1_LIST.contains w) = true := by decide
private theorem perp1_row_q0 : allPow2 6 0 checkPerp1Row = true := by decide
private theorem perp1_row_q1 : allPow2 6 64 checkPerp1Row = true := by decide
private theorem perp1_row_q2 : allPow2 6 128 checkPerp1Row = true := by decide
private theorem perp1_row_q3 : allPow2 6 192 checkPerp1Row = true := by decide
private theorem perp1_row_all : allPow2 8 0 checkPerp1Row = true :=
  allPow2_join (allPow2_join perp1_row_q0 perp1_row_q1) (allPow2_join perp1_row_q2 perp1_row_q3)

private theorem geom_b2_props :
    ([2, 32, 34]).all (fun b2 =>
      (sumNatPow2 8 0 (fun w => if w == 0 then 0 else if inSpanF4 1 b2 w || (sympForm 1 w == 0 && sympForm b2 w == 0) then 1 else 0) == 30) &&
      allPow2 8 0 (fun w =>
        (w == 0) || !(inSpanF4 1 b2 w) || inF4Line 1 w || inF4Line b2 w ||
        ((sympForm 1 w != 0) && (sympForm b2 w != 0) &&
         allPow2 8 0 (fun x =>
           (x == 0) || inSpanF4 1 b2 x || ((sympForm 1 x == 0) && (sympForm b2 x == 0)) ||
           ((sympForm 1 x != 0) && (sympForm b2 x != 0)) ||
           ((sympForm 1 x != 0) && (sympForm w x != 0) && !(inSpanF4 1 w x)) ||
           ((sympForm b2 x != 0) && (sympForm w x != 0) && !(inSpanF4 b2 w x))))) &&
      (let p12 := PERP1_LIST.filter (fun w => sympForm b2 w == 0)
       p12.all (fun w1 => p12.all (fun w2 => inF4Line w1 w2 || (sympForm w1 w2 != 0)))) &&
      allPow2 8 0 (fun b3 =>
        (b3 == 0) || (sympForm 1 b3 == 0) || (sympForm b2 b3 == 0) || inSpanF4 1 b2 b3 ||
        (!(inSpanF4 1 b3 b2) && !(inSpanF4 b2 1 b3) && !(inSpanF4 b2 b3 1) && !(inSpanF4 b3 1 b2) && !(inSpanF4 b3 b2 1)))) = true := by
  decide

private theorem symp_nz_not_in_f4line (x y : Nat) (hx1 : 1 ≤ x) (hx2 : x < 256) (hy : y < 256)
    (hsy : sympForm x y ≠ 0) : inF4Line x y = false := by
  have hd : allPow2 8 0 (fun z => (sympForm 1 z == 0) || !(inF4Line 1 z)) = true := by decide
  let w := path1 x
  have hx1' : applyWordB w x = 1 := by
    have h := all256_spec _ path1_sound x hx2
    simp only [beq_false_of_ne (by omega : x ≠ 0), Bool.false_or, beq_iff_eq] at h; exact h
  have hp := applyWordB_preserves_symp_and_span w x y y hx2 hy hy
  have h1 := all256_spec _ hd (applyWordB w y) (applyWordB_lt256 w y hy)
  have hsy' : sympForm 1 (applyWordB w y) ≠ 0 := by rw [← hx1', hp.1]; exact hsy
  simp only [beq_false_of_ne hsy', Bool.false_or, Bool.not_eq_true'] at h1
  rw [← hp.2.2, hx1']; exact h1

private theorem isotropic_card_le_15 (inT : Nat → Bool) (h0 : inT 0 = false)
    (hiso : ∀ x y, x < 256 → y < 256 → inT x = true → inT y = true → sympForm x y = 0) :
    sumNatPow2 8 0 (fun x => if inT x then 1 else 0) ≤ 15 := by
  by_cases hpos : 0 < sumNatPow2 8 0 (fun x => if inT x then 1 else 0)
  · rcases sumNatPow2_exists_pos 8 0 _ hpos with ⟨u, _, hu2, hupos⟩
    have hu256 : u < 256 := by simpa using hu2
    have huT : inT u = true := by cases h : inT u <;> simp [h] at hupos; rfl
    have hu1 : 1 ≤ u := by
      by_cases hz : u = 0
      · subst hz; rw [h0] at huT; cases huT
      · omega
    let w1 := path1 u
    have hu_eq1 : applyWordB w1 u = 1 := by
      have h := all256_spec _ path1_sound u hu256
      simp only [beq_false_of_ne (by omega : u ≠ 0), Bool.false_or, beq_iff_eq] at h; exact h
    let inT' : Nat → Bool := fun y => inT (invWordB w1 y)
    have h0' : inT' 0 = false := by dsimp only [inT']; rw [invWordB_zero]; exact h0
    have hcard_eq : sumNatPow2 8 0 (fun y => if inT' y then 1 else 0) = sumNatPow2 8 0 (fun x => if inT x then 1 else 0) := by
      have hnz : ∀ f : Nat → Bool, f 0 = false →
          sumNatPow2 8 0 (fun x => if f x then 1 else 0) = sumNatPow2 8 0 (fun x => if x == 0 then 0 else if f x then 1 else 0) := fun f hf0 => by
        apply sumNatPow2_congr; intro x _ _
        by_cases hx0 : x = 0
        · subst hx0; simp [hf0]
        · simp [beq_false_of_ne hx0]
      rw [hnz inT h0, hnz inT' h0',
          ← sumNatPow2_nz_perm (applyWordB w1) (fun y => if inT' y then 1 else 0)
            (fun b hb1 hb2 => applyWordB_nz w1 b hb1 hb2)
            (fun b1 b2 _ h2 _ h4 heq => applyWordB_inj w1 b1 b2 h2 h4 heq)]
      apply sumNatPow2_congr; intro x _ hx
      by_cases hx0 : x = 0; · simp [hx0]
      · simp only [beq_false_of_ne hx0, Bool.false_eq_true, ↓reduceIte, inT', (applyWordB_invWordB w1 x (by simpa using hx)).2]
    have h1T' : inT' 1 = true := by dsimp only [inT']; rw [← hu_eq1, (applyWordB_invWordB w1 u hu256).2]; exact huT
    have hiso' : ∀ x y, x < 256 → y < 256 → inT' x = true → inT' y = true → sympForm x y = 0 := by
      intro x y hx hy htx hty
      have hp := applyWordB_preserves_symp_and_span w1 (invWordB w1 x) (invWordB w1 y) 0 (invWordB_lt256 w1 x hx) (invWordB_lt256 w1 y hy) (by omega)
      rw [(applyWordB_invWordB w1 x hx).1, (applyWordB_invWordB w1 y hy).1] at hp
      rw [hp.1]; exact hiso _ _ (invWordB_lt256 w1 x hx) (invWordB_lt256 w1 y hy) htx hty
    rw [← hcard_eq]
    by_cases hex : 0 < sumNatPow2 8 0 (fun v => if inT' v && !(inF4Line 1 v) then 1 else 0)
    · rcases sumNatPow2_exists_pos 8 0 _ hex with ⟨v, _, hv2, hvpos⟩
      have hv256 : v < 256 := by simpa using hv2
      have hv_ok : inT' v = true ∧ inF4Line 1 v = false := by
        cases h1 : inT' v <;> cases h2 : inF4Line 1 v <;> simp [h1, h2] at hvpos; exact ⟨rfl, rfl⟩
      have hcov_p1 : ∀ x, x < 256 → inT' x = true → PERP1_LIST.contains x = true := by
        intro x hx htx
        have hxnz : x ≠ 0 := fun hz => by subst hz; rw [h0'] at htx; cases htx
        have hs1 : sympForm 1 x = 0 := hiso' 1 x (by omega) hx h1T' htx
        have h := all256_spec _ perp1_cover_ok x hx
        simp only [beq_false_of_ne hxnz, hs1, bne_self_eq_false, Bool.false_or] at h; exact h
      have hbound1 := sumNatPow2_le_filter_length PERP1_LIST inT' hcov_p1
      have hfilt_le : ∀ (ms : List Nat), (∀ w ∈ ms, w < 256) →
          (ms.filter inT').length ≤ (ms.filter (fun w => sympForm v w == 0)).length := by
        intro ms hms; induction ms with
        | nil => exact Nat.le_refl 0
        | cons y ys ihy =>
          simp only [List.filter_cons]
          have hylt : y < 256 := hms y (List.Mem.head _)
          have hrec := ihy (fun w hw => hms w (List.Mem.tail _ hw))
          cases hty : inT' y
          · cases sympForm v y == 0 <;> simp <;> omega
          · have hsv : sympForm v y = 0 := hiso' v y hv256 hylt hv_ok.1 hty
            simp [hsv]; omega
      have hp1_lt : ∀ w ∈ PERP1_LIST, w < 256 := by
        have hd : PERP1_LIST.all (fun w => w < 256) = true := by decide
        exact fun w hw => of_decide_eq_true (List.all_eq_true.mp hd w hw)
      have hlen15 : (PERP1_LIST.filter (fun w => sympForm v w == 0)).length = 15 := by
        have h := all256_spec _ perp1_row_all v hv256
        unfold checkPerp1Row at h
        simp only [hv_ok.2, Bool.false_or, beq_iff_eq] at h; exact h
      have hfl := hfilt_le PERP1_LIST hp1_lt
      omega
    · have hall_line : ∀ x, x < 256 → inT' x = true → ([1, 214, 215] : List Nat).contains x = true := by
        intro x hx htx
        have hxnz : x ≠ 0 := fun hz => by subst hz; rw [h0'] at htx; cases htx
        have hfl : inF4Line 1 x = true := by
          cases hf : inF4Line 1 x
          · exfalso
            have hpos' : 0 < sumNatPow2 8 0 (fun v => if inT' v && !(inF4Line 1 v) then 1 else 0) := by
              have hle : sumNatPow2 8 0 (fun v => if v == x then 1 else 0) ≤ sumNatPow2 8 0 (fun v => if inT' v && !(inF4Line 1 v) then 1 else 0) := by
                apply sumNatPow2_le; intro v _ _
                by_cases hvx : v = x
                · subst hvx; simp [htx, hf]
                · simp [beq_false_of_ne hvx]
              have h1x : sumNatPow2 8 0 (fun v => if v == x then 1 else 0) = 1 := by
                have hgen : ∀ d b, b ≤ x → x < b + (1 <<< d) → sumNatPow2 d b (fun v => if v == x then 1 else 0) = 1 := by
                  intro d; induction d with
                  | zero =>
                    intro b h1 h2; unfold sumNatPow2
                    have h0s : 1 <<< 0 = 1 := rfl
                    have hbx : b = x := by omega
                    subst hbx; simp
                  | succ d ih =>
                    intro b h1 h2; unfold sumNatPow2
                    have hsh : 1 <<< (d + 1) = (1 <<< d) + (1 <<< d) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
                    by_cases hlt : x < b + (1 <<< d)
                    · have hz0 : sumNatPow2 d (b + (1 <<< d)) (fun v => if v == x then 1 else 0) = 0 := by
                        have hle0 : sumNatPow2 d (b + (1 <<< d)) (fun v => if v == x then 1 else 0) ≤ 0 := by
                          have : ∀ m bs, (∀ v, bs ≤ v → v < bs + (1 <<< m) → v ≠ x) → sumNatPow2 m bs (fun v => if v == x then 1 else 0) = 0 := by
                            intro m; induction m with
                            | zero => intro bs hne; unfold sumNatPow2; simp [beq_false_of_ne (hne bs (Nat.le_refl _) (by simp [Nat.shiftLeft_eq]))]
                            | succ m ihm =>
                              intro bs hne; unfold sumNatPow2
                              have hsm : 1 <<< (m + 1) = (1 <<< m) + (1 <<< m) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
                              rw [ihm bs (fun v a b => hne v a (by omega)), ihm (bs + (1 <<< m)) (fun v a b => hne v (by omega) (by omega))]
                          exact Nat.le_of_eq (this d (b + (1 <<< d)) (fun v a _ => by omega))
                        omega
                      rw [ih b h1 hlt, hz0]
                    · have hz0 : sumNatPow2 d b (fun v => if v == x then 1 else 0) = 0 := by
                        have : ∀ m bs, (∀ v, bs ≤ v → v < bs + (1 <<< m) → v ≠ x) → sumNatPow2 m bs (fun v => if v == x then 1 else 0) = 0 := by
                          intro m; induction m with
                          | zero => intro bs hne; unfold sumNatPow2; simp [beq_false_of_ne (hne bs (Nat.le_refl _) (by simp [Nat.shiftLeft_eq]))]
                          | succ m ihm =>
                            intro bs hne; unfold sumNatPow2
                            have hsm : 1 <<< (m + 1) = (1 <<< m) + (1 <<< m) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
                            rw [ihm bs (fun v a b => hne v a (by omega)), ihm (bs + (1 <<< m)) (fun v a b => hne v (by omega) (by omega))]
                        exact this d b (fun v _ hb => by omega)
                      rw [hz0, ih (b + (1 <<< d)) (by omega) (by omega)]
                exact hgen 8 0 (Nat.zero_le _) (by simpa using hx)
              omega
            omega
          · rfl
        unfold inF4Line at hfl
        simp only [beq_false_of_ne hxnz, Bool.false_or, show mulFast 214 1 = 214 from by decide, show mulFast 215 1 = 215 from by decide, Bool.or_eq_true, beq_iff_eq] at hfl
        rcases hfl with (rfl | rfl) | rfl <;> decide
      have hle3 := sumNatPow2_le_filter_length [1, 214, 215] inT' hall_line
      have hfl3 : (([1, 214, 215] : List Nat).filter inT').length ≤ 3 := by
        simp only [List.filter_cons, List.filter_nil]; cases inT' 1 <;> cases inT' 214 <;> cases inT' 215 <;> decide
      omega
  · omega

private def hasTri3 (inS : Nat → Bool) : Prop :=
  ∃ b1 b2 b3,
    1 ≤ b1 ∧ b1 < 256 ∧ 1 ≤ b2 ∧ b2 < 256 ∧ 1 ≤ b3 ∧ b3 < 256 ∧
    inS b1 = true ∧ inS b2 = true ∧ inS b3 = true ∧
    sympForm b1 b2 ≠ 0 ∧ sympForm b1 b3 ≠ 0 ∧ sympForm b2 b3 ≠ 0 ∧
    inSpanF4 b1 b2 b3 = false

private theorem hasTri3_of_word (w : List Nat) (inS : Nat → Bool) (h0 : inS 0 = false)
    (ht : hasTri3 (fun y => inS (invWordB w y))) : hasTri3 inS := by
  rcases ht with ⟨a1, a2, a3, h1a, h1b, h2a, h2b, h3a, h3b, hS1, hS2, hS3, hs12, hs13, hs23, hsp⟩
  have hn1 := invWordB_nz w a1 h1a h1b
  have hn2 := invWordB_nz w a2 h2a h2b
  have hn3 := invWordB_nz w a3 h3a h3b
  have hp12 := applyWordB_preserves_symp_and_span w (invWordB w a1) (invWordB w a2) (invWordB w a3) hn1.2 hn2.2 hn3.2
  have hp13 := applyWordB_preserves_symp_and_span w (invWordB w a1) (invWordB w a3) 0 hn1.2 hn3.2 (by omega)
  have hp23 := applyWordB_preserves_symp_and_span w (invWordB w a2) (invWordB w a3) 0 hn2.2 hn3.2 (by omega)
  rw [(applyWordB_invWordB w a1 h1b).1, (applyWordB_invWordB w a2 h2b).1, (applyWordB_invWordB w a3 h3b).1] at hp12
  rw [(applyWordB_invWordB w a1 h1b).1, (applyWordB_invWordB w a3 h3b).1] at hp13
  rw [(applyWordB_invWordB w a2 h2b).1, (applyWordB_invWordB w a3 h3b).1] at hp23
  exact ⟨invWordB w a1, invWordB w a2, invWordB w a3, hn1.1, hn1.2, hn2.1, hn2.2, hn3.1, hn3.2,
         hS1, hS2, hS3, by rw [← hp12.1]; exact hs12, by rw [← hp13.1]; exact hs13, by rw [← hp23.1]; exact hs23,
         by rw [← hp12.2.1]; exact hsp⟩

private theorem card_eq_of_word (w : List Nat) (inS : Nat → Bool) (h0 : inS 0 = false) :
    sumNatPow2 8 0 (fun y => if inS (invWordB w y) then 1 else 0) = sumNatPow2 8 0 (fun x => if inS x then 1 else 0) := by
  have hnz : ∀ f : Nat → Bool, f 0 = false →
      sumNatPow2 8 0 (fun x => if f x then 1 else 0) = sumNatPow2 8 0 (fun x => if x == 0 then 0 else if f x then 1 else 0) := fun f hf0 => by
    apply sumNatPow2_congr; intro x _ _
    by_cases hx0 : x = 0
    · subst hx0; simp [hf0]
    · simp [beq_false_of_ne hx0]
  have h0' : inS (invWordB w 0) = false := by rw [invWordB_zero]; exact h0
  rw [hnz inS h0, hnz (fun y => inS (invWordB w y)) h0',
      ← sumNatPow2_nz_perm (applyWordB w) (fun y => if inS (invWordB w y) then 1 else 0)
        (fun b hb1 hb2 => applyWordB_nz w b hb1 hb2)
        (fun b1 b2 _ h2 _ h4 heq => applyWordB_inj w b1 b2 h2 h4 heq)]
  apply sumNatPow2_congr; intro x _ hx
  by_cases hx0 : x = 0; · simp [hx0]
  · simp only [beq_false_of_ne hx0, Bool.false_eq_true, ↓reduceIte, (applyWordB_invWordB w x (by simpa using hx)).2]

private theorem hasTri3_of_card_ge_37 (inS : Nat → Bool) (h0 : inS 0 = false)
    (hcard : sumNatPow2 8 0 (fun x => if inS x then 1 else 0) ≥ 37) : hasTri3 inS := by
  by_cases htri : hasTri3 inS
  · exact htri
  · exfalso
    -- Helper: map any non-orthogonal pair `(u, v)` in `S` to `(1, b2)` with `b2 in [2, 32, 34]` via `w12 = path1 u ++ path2 (applyWordB (path1 u) v)`!
    have hnorm_pair : ∀ u v, u < 256 → v < 256 → inS u = true → inS v = true → sympForm u v ≠ 0 →
        ∃ w12 b2, b2 ∈ ([2, 32, 34] : List Nat) ∧ applyWordB w12 u = 1 ∧ applyWordB w12 v = b2 := by
      intro u v hu hv hSu hSv hsy
      have hu1 : 1 ≤ u := by
        by_cases hz : u = 0
        · subst hz; rw [h0] at hSu; cases hSu
        · omega
      have hv1 : 1 ≤ v := by
        by_cases hz : v = 0
        · subst hz; rw [h0] at hSv; cases hSv
        · omega
      let w1 := path1 u
      have hu1' : applyWordB w1 u = 1 := by
        have h := all256_spec _ path1_sound u hu
        simp only [beq_false_of_ne (by omega : u ≠ 0), Bool.false_or, beq_iff_eq] at h; exact h
      let v1 := applyWordB w1 v
      have hv1_lt : v1 < 256 := applyWordB_lt256 w1 v hv
      have hsy1 : sympForm 1 v1 ≠ 0 := by
        have hp := applyWordB_preserves_symp_and_span w1 u v 0 hu hv (by omega)
        rw [← hu1', hp.1]; exact hsy
      let w2 := path2 v1
      have hp2 := all256_spec _ path2_sound v1 hv1_lt
      simp only [beq_false_of_ne hsy1, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp2
      refine ⟨w1 ++ w2, applyWordB w2 v1, ?_, ?_, ?_⟩
      · rcases hp2.2 with (h | h) | h <;> simp [h]
      · rw [applyWordB_append, hu1']; exact hp2.1
      · rw [applyWordB_append]
    -- Case 1: Is there ANY non-orthogonal pair `(u, v)` in `S`?
    by_cases hedge : ∃ u v, u < 256 ∧ v < 256 ∧ inS u = true ∧ inS v = true ∧ sympForm u v ≠ 0
    · -- Case 2a: Is there a hyperbolic line containing 3 projectively distinct points of `S`?
      by_cases h3line : ∃ u v w, u < 256 ∧ v < 256 ∧ w < 256 ∧ inS u = true ∧ inS v = true ∧ inS w = true ∧
          sympForm u v ≠ 0 ∧ inSpanF4 u v w = true ∧ inF4Line u w = false ∧ inF4Line v w = false
      · rcases h3line with ⟨u, v, w, hu, hv, hw, hSu, hSv, hSw, hsy, hsp, hnl1, hnl2⟩
        rcases hnorm_pair u v hu hv hSu hSv hsy with ⟨w12, b2, hb2_mem, h1eq, h2eq⟩
        let inS' : Nat → Bool := fun y => inS (invWordB w12 y)
        have hnot' : ¬ hasTri3 inS' := fun h => htri (hasTri3_of_word w12 inS h0 h)
        have hcard' : sumNatPow2 8 0 (fun y => if inS' y then 1 else 0) ≥ 37 := by rw [card_eq_of_word w12 inS h0]; exact hcard
        have hb2_nz : 1 ≤ b2 ∧ b2 < 256 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb2_mem; rcases hb2_mem with rfl | rfl | rfl <;> omega
        have h1S' : inS' 1 = true := by dsimp only [inS']; rw [← h1eq, (applyWordB_invWordB w12 u hu).2]; exact hSu
        have h2S' : inS' b2 = true := by dsimp only [inS']; rw [← h2eq, (applyWordB_invWordB w12 v hv).2]; exact hSv
        let w' := applyWordB w12 w
        have hw'lt : w' < 256 := applyWordB_lt256 w12 w hw
        have hw'S' : inS' w' = true := by dsimp only [inS', w']; rw [(applyWordB_invWordB w12 w hw).2]; exact hSw
        have hw'1 : 1 ≤ w' := by
          by_cases hz : w' = 0
          · dsimp only [inS'] at hw'S'; rw [hz, invWordB_zero, h0] at hw'S'; cases hw'S'
          · omega
        have hp_w := applyWordB_preserves_symp_and_span w12 u v w hu hv hw
        have hp_w2 := applyWordB_preserves_symp_and_span w12 v u w hv hu hw
        have hsp' : inSpanF4 1 b2 w' = true := by rw [← h1eq, ← h2eq, hp_w.2.1]; exact hsp
        have hnl1' : inF4Line 1 w' = false := by rw [← h1eq, hp_w.2.2]; exact hnl1
        have hnl2' : inF4Line b2 w' = false := by rw [← h2eq, hp_w2.2.2]; exact hnl2
        have hsy12' : sympForm 1 b2 ≠ 0 := by rw [← h1eq, ← h2eq, hp_w.1]; exact hsy
        have hg := List.all_eq_true.mp geom_b2_props b2 hb2_mem
        simp only [Bool.and_eq_true] at hg
        have hgw := all256_spec _ hg.1.1.2 w' hw'lt
        simp only [beq_false_of_ne (by omega : w' ≠ 0), hsp', hnl1', hnl2', Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at hgw
        have hle30 : sumNatPow2 8 0 (fun x => if inS' x then 1 else 0) ≤
            sumNatPow2 8 0 (fun x => if x == 0 then 0 else if inSpanF4 1 b2 x || (sympForm 1 x == 0 && sympForm b2 x == 0) then 1 else 0) := by
          apply sumNatPow2_le; intro x _ hx
          have hxlt : x < 256 := by simpa using hx
          cases hSx : inS' x
          · simp
          · have hxnz : x ≠ 0 := fun hz => by subst hz; dsimp only [inS'] at hSx; rw [invWordB_zero, h0] at hSx; cases hSx
            simp only [beq_false_of_ne hxnz, Bool.false_eq_true, ↓reduceIte]
            by_cases hok : (inSpanF4 1 b2 x || (sympForm 1 x == 0 && sympForm b2 x == 0)) = true
            · simp [hok]
            · exfalso
              have hokf : (inSpanF4 1 b2 x || (sympForm 1 x == 0 && sympForm b2 x == 0)) = false := Bool.eq_false_iff.mpr hok
              have hgx := all256_spec _ hgw.2 x hxlt
              simp only [beq_false_of_ne hxnz, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hgx
              have hsp_f : inSpanF4 1 b2 x = false := by
                cases h : inSpanF4 1 b2 x
                · rfl
                · rw [h, Bool.true_or] at hokf; cases hokf
              have hp_f : (sympForm 1 x == 0 && sympForm b2 x == 0) = false := by
                rw [hsp_f, Bool.false_or] at hokf; exact hokf
              rcases hgx with (((h1 | ⟨h2a, h2b⟩) | ⟨hs1x, hs2x⟩) | ⟨⟨hs1x, hswx⟩, hns⟩) | ⟨⟨hs2x, hswx⟩, hns⟩
              · rw [hsp_f] at h1; cases h1
              · rw [h2a, h2b] at hp_f; cases hp_f
              · exact hnot' ⟨1, b2, x, by omega, by omega, hb2_nz.1, hb2_nz.2, by omega, hxlt, h1S', h2S', hSx, hsy12', hs1x, hs2x, hsp_f⟩
              · exact hnot' ⟨1, w', x, by omega, by omega, hw'1, hw'lt, by omega, hxlt, h1S', hw'S', hSx, hgw.1.1, hs1x, hswx, hns⟩
              · exact hnot' ⟨b2, w', x, hb2_nz.1, hb2_nz.2, hw'1, hw'lt, by omega, hxlt, h2S', hw'S', hSx, hgw.1.2, hs2x, hswx, hns⟩
        rw [eq_of_beq hg.1.1.1] at hle30; omega
      · -- Case 2b: NO 3-edge-non-isotropic triangle AT ALL in `S` (coplanar or non-coplanar)!
        have hno_any3 : ∀ a b c, a < 256 → b < 256 → c < 256 → inS a = true → inS b = true → inS c = true →
            sympForm a b ≠ 0 → sympForm a c ≠ 0 → sympForm b c ≠ 0 → False := by
          intro a b c ha hb hc hSa hSb hSc hab hac hbc
          have ha1 : 1 ≤ a := by
            by_cases hz : a = 0
            · subst hz; rw [h0] at hSa; cases hSa
            · omega
          have hb1 : 1 ≤ b := by
            by_cases hz : b = 0
            · subst hz; rw [h0] at hSb; cases hSb
            · omega
          have hc1 : 1 ≤ c := by
            by_cases hz : c = 0
            · subst hz; rw [h0] at hSc; cases hSc
            · omega
          cases hsp : inSpanF4 a b c
          · exact htri ⟨a, b, c, ha1, ha, hb1, hb, hc1, hc, hSa, hSb, hSc, hab, hac, hbc, hsp⟩
          · exact h3line ⟨a, b, c, ha, hb, hc, hSa, hSb, hSc, hab, hsp,
              symp_nz_not_in_f4line a c ha1 ha hc hac, symp_nz_not_in_f4line b c hb1 hb hc hbc⟩
        rcases hedge with ⟨u, v, hu, hv, hSu, hSv, hsy⟩
        rcases hnorm_pair u v hu hv hSu hSv hsy with ⟨w12, b2, hb2_mem, h1eq, h2eq⟩
        let inS' : Nat → Bool := fun y => inS (invWordB w12 y)
        have h0' : inS' 0 = false := by dsimp only [inS']; rw [invWordB_zero]; exact h0
        have hcard' : sumNatPow2 8 0 (fun y => if inS' y then 1 else 0) ≥ 37 := by rw [card_eq_of_word w12 inS h0]; exact hcard
        have hb2_nz : 1 ≤ b2 ∧ b2 < 256 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb2_mem; rcases hb2_mem with rfl | rfl | rfl <;> omega
        have h1S' : inS' 1 = true := by dsimp only [inS']; rw [← h1eq, (applyWordB_invWordB w12 u hu).2]; exact hSu
        have h2S' : inS' b2 = true := by dsimp only [inS']; rw [← h2eq, (applyWordB_invWordB w12 v hv).2]; exact hSv
        have hno_any3' : ∀ a b c, a < 256 → b < 256 → c < 256 → inS' a = true → inS' b = true → inS' c = true →
            sympForm a b ≠ 0 → sympForm a c ≠ 0 → sympForm b c ≠ 0 → False := by
          intro a b c ha hb hc hSa hSb hSc hab hac hbc
          have hp12 := applyWordB_preserves_symp_and_span w12 (invWordB w12 a) (invWordB w12 b) 0 (invWordB_lt256 w12 a ha) (invWordB_lt256 w12 b hb) (by omega)
          have hp13 := applyWordB_preserves_symp_and_span w12 (invWordB w12 a) (invWordB w12 c) 0 (invWordB_lt256 w12 a ha) (invWordB_lt256 w12 c hc) (by omega)
          have hp23 := applyWordB_preserves_symp_and_span w12 (invWordB w12 b) (invWordB w12 c) 0 (invWordB_lt256 w12 b hb) (invWordB_lt256 w12 c hc) (by omega)
          rw [(applyWordB_invWordB w12 a ha).1, (applyWordB_invWordB w12 b hb).1] at hp12
          rw [(applyWordB_invWordB w12 a ha).1, (applyWordB_invWordB w12 c hc).1] at hp13
          rw [(applyWordB_invWordB w12 b hb).1, (applyWordB_invWordB w12 c hc).1] at hp23
          exact hno_any3 _ _ _ (invWordB_lt256 w12 a ha) (invWordB_lt256 w12 b hb) (invWordB_lt256 w12 c hc)
            hSa hSb hSc (by rw [← hp12.1]; exact hab) (by rw [← hp13.1]; exact hac) (by rw [← hp23.1]; exact hbc)
        -- Partition S' into A (symp(1,x)!=0), B (symp(b2,x)!=0), C (symp(1,x)=0 & symp(b2,x)=0)!
        let inA : Nat → Bool := fun x => inS' x && (sympForm 1 x != 0)
        let inB : Nat → Bool := fun x => inS' x && (sympForm b2 x != 0)
        let inC : Nat → Bool := fun x => inS' x && (sympForm 1 x == 0) && (sympForm b2 x == 0)
        have hA15 : sumNatPow2 8 0 (fun x => if inA x then 1 else 0) ≤ 15 := by
          apply isotropic_card_le_15 inA (by simp [inA, h0'])
          intro x y hx hy hxA hyA
          simp only [inA, Bool.and_eq_true, bne_iff_ne] at hxA hyA
          by_cases hxy : sympForm x y = 0; · exact hxy
          · exact False.elim (hno_any3' 1 x y (by omega) hx hy h1S' hxA.1 hyA.1 hxA.2 hyA.2 hxy)
        have hB15 : sumNatPow2 8 0 (fun x => if inB x then 1 else 0) ≤ 15 := by
          apply isotropic_card_le_15 inB (by simp [inB, h0'])
          intro x y hx hy hxB hyB
          simp only [inB, Bool.and_eq_true, bne_iff_ne] at hxB hyB
          by_cases hxy : sympForm x y = 0; · exact hxy
          · exact False.elim (hno_any3' b2 x y hb2_nz.2 hx hy h2S' hxB.1 hyB.1 hxB.2 hyB.2 hxy)
        have hC6 : sumNatPow2 8 0 (fun x => if inC x then 1 else 0) ≤ 6 := by
          have hg := List.all_eq_true.mp geom_b2_props b2 hb2_mem
          simp only [Bool.and_eq_true] at hg
          have hclique : ∀ w1 w2, w1 < 256 → w2 < 256 → inC w1 = true → inC w2 = true → inF4Line w1 w2 = false → sympForm w1 w2 ≠ 0 := by
            intro w1 w2 hw1 hw2 h1C h2C hnl
            simp only [inC, Bool.and_eq_true, beq_iff_eq] at h1C h2C
            have h1nz : w1 ≠ 0 := fun hz => by subst hz; rw [h0'] at h1C; cases h1C.1.1
            have h2nz : w2 ≠ 0 := fun hz => by subst hz; rw [h0'] at h2C; cases h2C.1.1
            have hmem_p12 : ∀ z, z < 256 → z ≠ 0 → sympForm 1 z = 0 → sympForm b2 z = 0 → z ∈ PERP1_LIST.filter (fun w => sympForm b2 w == 0) := by
              intro z hz hznz hs1 hs2
              have hc := all256_spec _ perp1_cover_ok z hz
              simp only [beq_false_of_ne hznz, hs1, bne_self_eq_false, Bool.false_or] at hc
              exact List.mem_filter.mpr ⟨mem_of_contains PERP1_LIST z hc, beq_iff_eq.mpr hs2⟩
            have h12 := List.all_eq_true.mp (List.all_eq_true.mp hg.1.2 w1 (hmem_p12 w1 hw1 h1nz h1C.1.2 h1C.2)) w2 (hmem_p12 w2 hw2 h2nz h2C.1.2 h2C.2)
            simp only [hnl, Bool.false_or, bne_iff_ne] at h12; exact h12
          by_cases hCpos : 0 < sumNatPow2 8 0 (fun x => if inC x then 1 else 0)
          · rcases sumNatPow2_exists_pos 8 0 _ hCpos with ⟨c1, _, hc1_2, hc1_pos⟩
            have hc1_lt : c1 < 256 := by simpa using hc1_2
            have hc1C : inC c1 = true := by cases h : inC c1 <;> simp [h] at hc1_pos; rfl
            by_cases hC2 : ∃ c2, c2 < 256 ∧ inC c2 = true ∧ inF4Line c1 c2 = false
            · rcases hC2 with ⟨c2, hc2_lt, hc2C, hnl12⟩
              have hs12 : sympForm c1 c2 ≠ 0 := hclique c1 c2 hc1_lt hc2_lt hc1C hc2C hnl12
              let L6 : List Nat := [c1, mulFast 214 c1, mulFast 215 c1, c2, mulFast 214 c2, mulFast 215 c2]
              have hcov6 : ∀ x, x < 256 → inC x = true → L6.contains x = true := by
                intro x hx hxC
                have hxnz : x ≠ 0 := fun hz => by subst hz; simp [inC, h0'] at hxC
                cases hl1 : inF4Line c1 x
                · cases hl2 : inF4Line c2 x
                  · exfalso
                    have hs1x := hclique c1 x hc1_lt hx hc1C hxC hl1
                    have hs2x := hclique c2 x hc2_lt hx hc2C hxC hl2
                    simp only [inC, Bool.and_eq_true] at hc1C hc2C hxC
                    exact hno_any3' c1 c2 x hc1_lt hc2_lt hx hc1C.1.1 hc2C.1.1 hxC.1.1 hs12 hs1x hs2x
                  · unfold inF4Line at hl2
                    simp only [beq_false_of_ne hxnz, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hl2
                    apply contains_of_mem; dsimp only [L6]; simp only [List.mem_cons, List.not_mem_nil, or_false]
                    rcases hl2 with (rfl | rfl) | rfl <;> simp
                · unfold inF4Line at hl1
                  simp only [beq_false_of_ne hxnz, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hl1
                  apply contains_of_mem; dsimp only [L6]; simp only [List.mem_cons, List.not_mem_nil, or_false]
                  rcases hl1 with (rfl | rfl) | rfl <;> simp
              have hle6 := sumNatPow2_le_filter_length L6 inC hcov6
              have hlen6 : (L6.filter inC).length ≤ 6 := by
                have hfl : ∀ (ms : List Nat), (ms.filter inC).length ≤ ms.length := fun ms => by
                  induction ms with | nil => exact Nat.le_refl 0 | cons y ys ih => simp only [List.filter_cons]; cases inC y <;> simp <;> omega
                exact Nat.le_trans (hfl L6) (by simp [L6])
              omega
            · let L3 : List Nat := [c1, mulFast 214 c1, mulFast 215 c1]
              have hcov3 : ∀ x, x < 256 → inC x = true → L3.contains x = true := by
                intro x hx hxC
                have hxnz : x ≠ 0 := fun hz => by subst hz; simp [inC, h0'] at hxC
                have hl1 : inF4Line c1 x = true := by
                  cases hf : inF4Line c1 x
                  · exact False.elim (hC2 ⟨x, hx, hxC, hf⟩)
                  · rfl
                unfold inF4Line at hl1
                simp only [beq_false_of_ne hxnz, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hl1
                apply contains_of_mem; dsimp only [L3]; simp only [List.mem_cons, List.not_mem_nil, or_false]
                rcases hl1 with (rfl | rfl) | rfl <;> simp
              have hle3 := sumNatPow2_le_filter_length L3 inC hcov3
              have hlen3 : (L3.filter inC).length ≤ 3 := by
                have hfl : ∀ (ms : List Nat), (ms.filter inC).length ≤ ms.length := fun ms => by
                  induction ms with | nil => exact Nat.le_refl 0 | cons y ys ih => simp only [List.filter_cons]; cases inC y <;> simp <;> omega
                exact Nat.le_trans (hfl L3) (by simp [L3])
              omega
          · omega
        have hpart : sumNatPow2 8 0 (fun x => if inS' x then 1 else 0) ≤
            sumNatPow2 8 0 (fun x => (if inA x then 1 else 0) + (if inB x then 1 else 0) + (if inC x then 1 else 0)) := by
          apply sumNatPow2_le; intro x _ _
          dsimp only [inA, inB, inC]
          cases inS' x <;> cases h1 : (sympForm 1 x == 0) <;> cases h2 : (sympForm b2 x == 0) <;> simp [bne, h1, h2]
        rw [sumNatPow2_add, sumNatPow2_add] at hpart
        omega
    · have hiso : ∀ x y, x < 256 → y < 256 → inS x = true → inS y = true → sympForm x y = 0 := fun x y hx hy hSx hSy => by
        by_cases h0s : sympForm x y = 0; · exact h0s
        · exact False.elim (hedge ⟨x, y, hx, hy, hSx, hSy, h0s⟩)
      have hle15 := isotropic_card_le_15 inS h0 hiso
      omega

private theorem inSpanF4_perm_of_tri3 (b1 b2 b3 : Nat)
    (h1a : 1 ≤ b1) (h1b : b1 < 256) (h2a : 1 ≤ b2) (h2b : b2 < 256) (h3a : 1 ≤ b3) (h3b : b3 < 256)
    (hs12 : sympForm b1 b2 ≠ 0) (hs13 : sympForm b1 b3 ≠ 0) (hs23 : sympForm b2 b3 ≠ 0)
    (hsp : inSpanF4 b1 b2 b3 = false) :
    inSpanF4 b1 b3 b2 = false ∧ inSpanF4 b2 b1 b3 = false ∧ inSpanF4 b2 b3 b1 = false ∧
    inSpanF4 b3 b1 b2 = false ∧ inSpanF4 b3 b2 b1 = false := by
  let w1 := path1 b1
  have hb1a : applyWordB w1 b1 = 1 := by
    have h := all256_spec _ path1_sound b1 h1b
    simp only [beq_false_of_ne (by omega : b1 ≠ 0), Bool.false_or, beq_iff_eq] at h; exact h
  let b2a := applyWordB w1 b2; let b3a := applyWordB w1 b3
  have hb2a_lt : b2a < 256 := applyWordB_lt256 w1 b2 h2b
  have hsy12a : sympForm 1 b2a ≠ 0 := by rw [← hb1a, (applyWordB_preserves_symp_and_span w1 b1 b2 0 h1b h2b (by omega)).1]; exact hs12
  let w2 := path2 b2a
  have hp2 := all256_spec _ path2_sound b2a hb2a_lt
  simp only [beq_false_of_ne hsy12a, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp2
  let w12 := w1 ++ w2
  let b2b := applyWordB w12 b2; let b3b := applyWordB w12 b3
  have h1eq : applyWordB w12 b1 = 1 := by rw [applyWordB_append, hb1a]; exact hp2.1
  have hb2_mem : b2b ∈ ([2, 32, 34] : List Nat) := by
    dsimp only [b2b]; rw [applyWordB_append]; rcases hp2.2 with (h | h) | h <;> simp [h]
  have hb3_nz := applyWordB_nz w12 b3 h3a h3b
  have hsy13b : sympForm 1 b3b ≠ 0 := by rw [← h1eq, (applyWordB_preserves_symp_and_span w12 b1 b3 0 h1b h3b (by omega)).1]; exact hs13
  have hsy23b : sympForm b2b b3b ≠ 0 := by rw [(applyWordB_preserves_symp_and_span w12 b2 b3 0 h2b h3b (by omega)).1]; exact hs23
  have hsp3b : inSpanF4 1 b2b b3b = false := by rw [← h1eq, (applyWordB_preserves_symp_and_span w12 b1 b2 b3 h1b h2b h3b).2.1]; exact hsp
  have hg := List.all_eq_true.mp geom_b2_props b2b hb2_mem
  simp only [Bool.and_eq_true] at hg
  have hp := all256_spec _ hg.2 b3b hb3_nz.2
  simp only [beq_false_of_ne (by omega : b3b ≠ 0), beq_false_of_ne hsy13b, beq_false_of_ne hsy23b, hsp3b,
             Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hp
  have hp_132 := (applyWordB_preserves_symp_and_span w12 b1 b3 b2 h1b h3b h2b).2.1
  have hp_213 := (applyWordB_preserves_symp_and_span w12 b2 b1 b3 h2b h1b h3b).2.1
  have hp_231 := (applyWordB_preserves_symp_and_span w12 b2 b3 b1 h2b h3b h1b).2.1
  have hp_312 := (applyWordB_preserves_symp_and_span w12 b3 b1 b2 h3b h1b h2b).2.1
  have hp_321 := (applyWordB_preserves_symp_and_span w12 b3 b2 b1 h3b h2b h1b).2.1
  rw [h1eq] at hp_132 hp_213 hp_231 hp_312 hp_321
  exact ⟨hp_132.symm.trans hp.1.1.1.1, hp_213.symm.trans hp.1.1.1.2, hp_231.symm.trans hp.1.1.2, hp_312.symm.trans hp.1.2, hp_321.symm.trans hp.2⟩

private theorem symplectic_noncoplanar_triangle_of_card_ge_39 (inS : Nat → Bool)
    (h0 : inS 0 = false)
    (hcard : sumNatPow2 8 0 (fun b => if inS b then 1 else 0) ≥ 39) :
    ∃ b1 b2 b3,
      1 ≤ b1 ∧ b1 < 256 ∧ 1 ≤ b2 ∧ b2 < 256 ∧ 1 ≤ b3 ∧ b3 < 256 ∧
      inS b1 = true ∧ inS b2 = true ∧ inS b3 = true ∧
      sympForm b1 b2 ≠ 0 ∧ sympForm b1 b3 ≠ 0 ∧ sympForm b2 b3 ≠ 0 ∧
      inSpanF4 b1 b2 b3 = false ∧
      sympOrd (sympForm b1 b2) ≤ sympOrd (sympForm b1 b3) ∧
      sympOrd (sympForm b1 b3) ≤ sympOrd (sympForm b2 b3) := by
  rcases hasTri3_of_card_ge_37 inS h0 (by omega) with
    ⟨x, y, z, hx1, hx2, hy1, hy2, hz1, hz2, hSx, hSy, hSz, hxy, hxz, hyz, hsp⟩
  have hperms := inSpanF4_perm_of_tri3 x y z hx1 hx2 hy1 hy2 hz1 hz2 hxy hxz hyz hsp
  have hsyx : sympForm y x = sympForm x y := sympForm_symm y x hy2 hx2
  have hszx : sympForm z x = sympForm x z := sympForm_symm z x hz2 hx2
  have hszy : sympForm z y = sympForm y z := sympForm_symm z y hz2 hy2
  let o12 := sympOrd (sympForm x y)
  let o13 := sympOrd (sympForm x z)
  let o23 := sympOrd (sympForm y z)
  by_cases h1 : o12 ≤ o13
  · by_cases h2 : o13 ≤ o23
    · exact ⟨x, y, z, hx1, hx2, hy1, hy2, hz1, hz2, hSx, hSy, hSz, hxy, hxz, hyz, hsp, h1, h2⟩
    · by_cases h3 : o12 ≤ o23
      · -- o12 ≤ o23 < o13 -> (y, x, z) has edges (yx=xy, yz, xz)
        exact ⟨y, x, z, hy1, hy2, hx1, hx2, hz1, hz2, hSy, hSx, hSz, by rw [hsyx]; exact hxy, hyz, hxz, hperms.2.1,
               by rw [hsyx]; exact h3, by omega⟩
      · -- o23 < o12 ≤ o13 -> (y, z, x) has edges (yz, yx=xy, zx=xz)
        exact ⟨y, z, x, hy1, hy2, hz1, hz2, hx1, hx2, hSy, hSz, hSx, hyz, by rw [hsyx]; exact hxy, by rw [hszx]; exact hxz, hperms.2.2.1,
               by rw [hsyx]; omega, by rw [hsyx, hszx]; exact h1⟩
  · by_cases h2 : o12 ≤ o23
    · -- o13 < o12 ≤ o23 -> (x, z, y) has edges (xz, xy, zy=yz)
      exact ⟨x, z, y, hx1, hx2, hz1, hz2, hy1, hy2, hSx, hSz, hSy, hxz, hxy, by rw [hszy]; exact hyz, hperms.1,
             by omega, by rw [hszy]; exact h2⟩
    · by_cases h3 : o13 ≤ o23
      · -- o13 ≤ o23 < o12 -> (z, x, y) has edges (zx=xz, zy=yz, xy)
        exact ⟨z, x, y, hz1, hz2, hx1, hx2, hy1, hy2, hSz, hSx, hSy, by rw [hszx]; exact hxz, by rw [hszy]; exact hyz, hxy, hperms.2.2.2.1,
               by rw [hszx, hszy]; exact h3, by rw [hszy]; omega⟩
      · -- o23 < o13 < o12 -> (z, y, x) has edges (zy=yz, zx=xz, yx=xy)
        exact ⟨z, y, x, hz1, hz2, hy1, hy2, hx1, hx2, hSz, hSy, hSx, by rw [hszy]; exact hyz, by rw [hszx]; exact hxz, by rw [hsyx]; exact hxy, hperms.2.2.2.2,
               by rw [hszy, hszx]; omega, by rw [hszx, hsyx]; omega⟩

/-! ## Section 5: Exact 8-Point Syndrome & 24-Bit RREF Completeness -/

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

private theorem evalQrest_xor (q1 q2 u : Nat) :
    evalQrest (q1 ^^^ q2) u = evalQrest q1 u ^^^ evalQrest q2 u := by
  have hbx : ∀ i, byteAt (q1 ^^^ q2) i = byteAt q1 i ^^^ byteAt q2 i := fun i => by
    apply Nat.eq_of_testBit_eq; intro j; simp only [byteAt, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight]; cases (0xff : Nat).testBit j <;> simp
  have hblt : ∀ q i, byteAt q i < 256 := fun q i => by
    unfold byteAt; have hmod : ∀ x, x &&& 0xff = x % 256 := fun x => by
      apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and, show (0xff : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]; cases decide (j < 8) <;> simp
    rw [hmod]; exact Nat.mod_lt _ (by omega)
  have hp4 : ∀ x y, x < 256 → y < 256 → powFast (x ^^^ y) 4 = powFast x 4 ^^^ powFast y 4 := fun x y hx hy => by simpa [show (1 <<< 2) = 4 from rfl] using powFast_pow2_xor 2 x y hx hy
  have hp16 : ∀ x y, x < 256 → y < 256 → powFast (x ^^^ y) 16 = powFast x 16 ^^^ powFast y 16 := fun x y hx hy => by simpa [show (1 <<< 4) = 16 from rfl] using powFast_pow2_xor 4 x y hx hy
  have hp64 : ∀ x y, x < 256 → y < 256 → powFast (x ^^^ y) 64 = powFast x 64 ^^^ powFast y 64 := fun x y hx hy => by simpa [show (1 <<< 6) = 64 from rfl] using powFast_pow2_xor 6 x y hx hy
  unfold evalQrest; simp only [hbx]
  rw [mulFast_xor_left _ _ _ (hblt q1 0) (hblt q2 0) (powFast_lt256 _ _),
      hp4 _ _ (hblt q1 0) (hblt q2 0), mulFast_xor_left _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
      mulFast_xor_left _ _ _ (hblt q1 1) (hblt q2 1) (powFast_lt256 _ _),
      hp16 _ _ (hblt q1 1) (hblt q2 1), mulFast_xor_left _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
      mulFast_xor_left _ _ _ (hblt q1 2) (hblt q2 2) (powFast_lt256 _ _),
      hp4 _ _ (hblt q1 2) (hblt q2 2), mulFast_xor_left _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
      mulFast_xor_left _ _ _ (hblt q1 3) (hblt q2 3) (powFast_lt256 _ _),
      hp64 _ _ (hblt q1 3) (hblt q2 3), mulFast_xor_left _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
      mulFast_xor_left _ _ _ (hblt q1 4) (hblt q2 4) (powFast_lt256 _ _),
      hp64 _ _ (hblt q1 4) (hblt q2 4), mulFast_xor_left _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _)]
  ac_rfl

private theorem synBit100_xor (q1 q2 b r : Nat) (hb : b < 256) :
    synBit100 (q1 ^^^ q2) b r = xor (synBit100 q1 b r) (synBit100 q2 b r) := by
  have hlt : ∀ q, evalQrest q (mu85 (pt8 b r)) < 256 := fun q => by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
  unfold synBit100; rw [evalQrest_xor, mulFast_xor_right b _ _ hb (hlt q1) (hlt q2), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)]

private theorem synBit100_zero (b r : Nat) : synBit100 0 b r = false := by
  unfold synBit100 evalQrest byteAt
  simp only [Nat.zero_shiftRight, Nat.zero_and, show powFast 0 4 = 0 from rfl,
             show powFast 0 16 = 0 from rfl, show powFast 0 64 = 0 from rfl, mulFast_zero_left,
             Nat.xor_zero, mulFast_zero_right]; rfl

def evalListXor : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | b :: rest, idx, acc =>
    let d := rest.length
    if idx.testBit d then evalListXor rest idx (acc ^^^ b) else evalListXor rest idx acc

def xorSyn24 (t1 t2 t3 pm q : Nat) : Bool :=
  let rec go : Nat → Bool → Bool
    | 0, acc => acc
    | n + 1, acc =>
      let b := if n < 8 then t1 else if n < 16 then t2 else t3
      let r := n % 8
      let acc' := if pm.testBit n then xor acc (synBit100 q b r) else acc
      go n acc'
  go 24 false

private theorem xorSyn24_eq_false_of_all_false (t1 t2 t3 pm q : Nat)
    (h1 : ∀ r, r < 8 → synBit100 q t1 r = false)
    (h2 : ∀ r, r < 8 → synBit100 q t2 r = false)
    (h3 : ∀ r, r < 8 → synBit100 q t3 r = false) :
    xorSyn24 t1 t2 t3 pm q = false := by
  unfold xorSyn24
  have hgo : ∀ n acc, n ≤ 24 → acc = false → xorSyn24.go t1 t2 t3 pm q n acc = false := by
    intro n; induction n with
    | zero => intro _ _ ha; exact ha
    | succ n ih =>
      intro acc hn ha; subst ha
      unfold xorSyn24.go; dsimp only
      have hsr : synBit100 q (if n < 8 then t1 else if n < 16 then t2 else t3) (n % 8) = false := by
        have hr : n % 8 < 8 := Nat.mod_lt _ (by omega)
        split; · exact h1 _ hr
        · split
          · exact h2 _ hr
          · exact h3 _ hr
      rw [hsr]; simp only [Bool.xor_false, ite_self]; exact ih false (by omega) rfl
  exact hgo 24 false (Nat.le_refl _) rfl

private theorem xorSyn24_xor (t1 t2 t3 pm q1 q2 : Nat) (ht1 : t1 < 256) (ht2 : t2 < 256) (ht3 : t3 < 256) :
    xorSyn24 t1 t2 t3 pm (q1 ^^^ q2) = xor (xorSyn24 t1 t2 t3 pm q1) (xorSyn24 t1 t2 t3 pm q2) := by
  unfold xorSyn24
  have hgo : ∀ n a1 a2, n ≤ 24 →
      xorSyn24.go t1 t2 t3 pm (q1 ^^^ q2) n (xor a1 a2) =
      xor (xorSyn24.go t1 t2 t3 pm q1 n a1) (xorSyn24.go t1 t2 t3 pm q2 n a2) := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro a1 a2 hn; unfold xorSyn24.go; dsimp only
      have hb_lt : (if n < 8 then t1 else if n < 16 then t2 else t3) < 256 := by split; exact ht1; split; exact ht2; exact ht3
      rw [synBit100_xor q1 q2 _ (n % 8) hb_lt]
      cases pm.testBit n
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih a1 a2 (by omega)
      · simp only [↓reduceIte]
        have hre : xor (xor a1 a2) (xor (synBit100 q1 (if n < 8 then t1 else if n < 16 then t2 else t3) (n % 8))
                                        (synBit100 q2 (if n < 8 then t1 else if n < 16 then t2 else t3) (n % 8))) =
                   xor (xor a1 (synBit100 q1 (if n < 8 then t1 else if n < 16 then t2 else t3) (n % 8)))
                       (xor a2 (synBit100 q2 (if n < 8 then t1 else if n < 16 then t2 else t3) (n % 8))) := by
          cases a1 <;> cases a2 <;> cases synBit100 q1 _ _ <;> cases synBit100 q2 _ _ <;> rfl
        rw [hre]; exact ih _ _ (by omega)
  simpa using hgo 24 false false (Nat.le_refl _)

private theorem xorSyn24_zero (t1 t2 t3 pm : Nat) : xorSyn24 t1 t2 t3 pm 0 = false :=
  xorSyn24_eq_false_of_all_false t1 t2 t3 pm 0 (fun r _ => synBit100_zero t1 r) (fun r _ => synBit100_zero t2 r) (fun r _ => synBit100_zero t3 r)

def bitDot40 (row q : Nat) : Bool :=
  let rec go : Nat → Bool → Bool
    | 0, acc => acc
    | n + 1, acc => go n (if row.testBit n && q.testBit n then !acc else acc)
  go 40 false

private theorem xorSyn24_eq_bitDot40 (t1 t2 t3 pm row q : Nat)
    (ht1 : t1 < 256) (ht2 : t2 < 256) (ht3 : t3 < 256) (hq : q < 1 <<< 40)
    (hunit : ∀ col, col < 40 → xorSyn24 t1 t2 t3 pm (1 <<< col) = row.testBit col) :
    xorSyn24 t1 t2 t3 pm q = bitDot40 row q := by
  have hgo : ∀ k x, k ≤ 40 → x < 1 <<< k →
      xorSyn24 t1 t2 t3 pm x = bitDot40.go row x k false := by
    intro k; induction k with
    | zero =>
      intro x _ hx; have hx0 : x = 0 := by have : 1 <<< 0 = 1 := rfl; omega
      subst hx0; exact xorSyn24_zero t1 t2 t3 pm
    | succ k ih =>
      intro x hk hx
      have hsh : 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      have hbit_flip : ∀ m z a, bitDot40.go row z m a = xor a (bitDot40.go row z m false) := by
        intro m; induction m with
        | zero => intro _ a; simp [bitDot40.go]
        | succ m ihm =>
          intro z a; unfold bitDot40.go
          cases hbm : (row.testBit m && z.testBit m)
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihm z a
          · simp only [↓reduceIte, Bool.not_false]; rw [ihm z (!a)]; conv => rhs; rw [ihm z true]
            cases a <;> cases bitDot40.go row z m false <;> rfl
      have hcongr_go : ∀ m z1 z2 a, (∀ i, i < m → z1.testBit i = z2.testBit i) →
          bitDot40.go row z1 m a = bitDot40.go row z2 m a := by
        intro m; induction m with
        | zero => intro _ _ _ _; rfl
        | succ m ihm =>
          intro z1 z2 a htb; unfold bitDot40.go; rw [htb m (by omega)]; exact ihm z1 z2 _ (fun i hi => htb i (by omega))
      by_cases hlt : x < 1 <<< k
      · have hkf : x.testBit k = false := Nat.testBit_lt_two_pow (by simpa [Nat.shiftLeft_eq] using hlt)
        unfold bitDot40.go; rw [hkf, Bool.and_false]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih x (by omega) hlt
      · have hlo : x - (1 <<< k) < 1 <<< k := by omega
        have hkt : x.testBit k = true := by
          have hdiv : x / 2 ^ k = 1 := by
            have h1 : 2 ^ k ≤ x := by simpa [Nat.shiftLeft_eq] using Nat.le_of_not_lt hlt
            have h2 : x < 2 * 2 ^ k := by
              have h2k : 1 <<< (k + 1) = 2 * 2 ^ k := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
              omega
            have hle1 : 1 ≤ x / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by omega)
            have hlt2 : x / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr h2
            omega
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
        have hxeq : x = (x - (1 <<< k)) ^^^ (1 <<< k) := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
          by_cases hik : i < k
          · have hf : ¬(k ≤ i) := by omega
            simp only [hf, decide_false, Bool.false_and, Bool.xor_false]
            have hadd : x = (x - (1 <<< k)) + 2 ^ k := by simpa [Nat.shiftLeft_eq] using (Nat.sub_add_cancel (Nat.le_of_not_lt hlt)).symm
            have hp : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - 1 - i)) := by
              have hidx : i + 1 + (k - 1 - i) = k := by omega
              rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add, hidx]
            conv => lhs; rw [hadd]
            rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hp,
                Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.and_comm 1, Nat.and_comm 1,
                Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
          · by_cases heq : i = k
            · subst heq; have hlf : (x - (1 <<< i)).testBit i = false := Nat.testBit_lt_two_pow (by simpa [Nat.shiftLeft_eq] using hlo)
              simp [hkt, hlf]
            · have hgt : k < i := by omega
              have h1 : x.testBit i = false := Nat.testBit_lt_two_pow (by
                have ha : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
                have hb : 1 <<< (k + 1) = 2 ^ (k + 1) := by simp [Nat.shiftLeft_eq]
                omega)
              have h2 : (x - (1 <<< k)).testBit i = false := Nat.testBit_lt_two_pow (by
                have ha : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
                have hb : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
                omega)
              have h3 : (1 : Nat).testBit (i - k) = false := Nat.testBit_lt_two_pow (by
                have ha : 2 ^ 1 ≤ 2 ^ (i - k) := Nat.pow_le_pow_right (by omega) (by omega)
                omega)
              simp [h1, h2, h3]
        rw [hxeq, xorSyn24_xor t1 t2 t3 pm _ _ ht1 ht2 ht3, ih _ (by omega) hlo, hunit k (by omega)]
        simp only [bitDot40.go]; rw [← hxeq, hkt, Bool.and_true]
        rw [hcongr_go k x (x - (1 <<< k)) _ (fun i hi => by
          conv => lhs; rw [hxeq]
          rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
          have hf : ¬(k ≤ i) := by omega
          simp [hf])]
        cases hrk : row.testBit k
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
        · simp only [↓reduceIte, Bool.not_false]; rw [hbit_flip k (x - (1 <<< k)) true]
          cases bitDot40.go row (x - (1 <<< k)) k false <;> rfl
  exact hgo 40 q (Nat.le_refl _) hq

private theorem bitDot40_single_pivot (row q p : Nat) (hp : p < 40)
    (hrow_p : row.testBit p = true)
    (hother : ∀ col, col < 40 → col ≠ p → row.testBit col = true → q.testBit col = false) :
    bitDot40 row q = q.testBit p := by
  unfold bitDot40
  have hgo : ∀ m a, m ≤ 40 →
      bitDot40.go row q m a = if p < m then xor a (q.testBit p) else a := by
    intro m; induction m with
    | zero => intro a _; simp [bitDot40.go]
    | succ m ih =>
      intro a hm; unfold bitDot40.go
      by_cases hpm : p = m
      · subst hpm
        rw [hrow_p, Bool.true_and, ih _ (by omega)]
        have hlt : p < p + 1 := by omega
        have hnf : ¬(p < p) := by omega
        simp only [hlt, hnf, ↓reduceIte]; cases a <;> cases q.testBit p <;> rfl
      · have hzero : (row.testBit m && q.testBit m) = false := by
          cases hr : row.testBit m; · rfl
          · rw [Bool.true_and]; exact hother m (by omega) (Ne.symm hpm) hr
        rw [hzero]; simp only [Bool.false_eq_true, ↓reduceIte, ih a (by omega)]
        have hiff : (p < m + 1) ↔ (p < m) := by omega
        simp [hiff]
  simpa [hp] using hgo 40 false (Nat.le_refl _)

def extractFreeIdx : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | col :: rest, q, acc => extractFreeIdx rest q ((acc <<< 1) ||| (if q.testBit col then 1 else 0))

private theorem extractFreeIdx_lt (cols : List Nat) (q : Nat) :
    ∀ acc, acc < 1 <<< 0 → extractFreeIdx cols q acc < 1 <<< cols.length := by
  have hgen : ∀ (ls : List Nat) (acc k : Nat), acc < 1 <<< k → extractFreeIdx ls q acc < 1 <<< (k + ls.length) := by
    intro ls; induction ls with
    | nil => intro acc k h; simpa using h
    | cons col rest ih =>
      intro acc k h
      unfold extractFreeIdx
      have h1 : (acc <<< 1) ||| (if q.testBit col then 1 else 0) < 1 <<< (k + 1) := by
        have hsh : acc <<< 1 = acc * 2 := by simp [Nat.shiftLeft_eq]
        have hsh2 : 1 <<< (k + 1) = 2 * (1 <<< k) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
        cases q.testBit col
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.or_zero]; omega
        · simp only [↓reduceIte]
          have hor : (acc <<< 1) ||| 1 = (acc <<< 1) + 1 := by
            apply Nat.eq_of_testBit_eq; intro i
            rw [Nat.testBit_or, Nat.testBit_shiftLeft]
            cases i with
            | zero =>
              have hev : (acc * 2 + 1) % 2 = 1 := by omega
              simp [Nat.testBit, Nat.shiftRight_zero, Nat.and_one_is_mod, hsh, hev]
            | succ i =>
              have hdiv : (acc * 2 + 1) / 2 = acc := by omega
              have h1f : (1 : Nat).testBit (i + 1) = false := Nat.testBit_lt_two_pow (by
                have : 2 ^ 1 ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega)
              simp only [Nat.testBit_succ, h1f, Bool.or_false, hsh, hdiv]
              have hge : 1 ≤ i + 1 := by omega
              have hsub : i + 1 - 1 = i := by omega
              simp [hge, hsub]
          rw [hor]; omega
      have hrec := ih _ (k + 1) h1
      have hlen : k + 1 + rest.length = k + (col :: rest).length := by simp; omega
      rwa [hlen] at hrec
  intro acc h; simpa using hgen cols acc 0 h

private theorem extractFreeIdx_testBit (cols : List Nat) (q : Nat) :
    ∀ i, i < cols.length → (extractFreeIdx cols q 0).testBit (cols.length - 1 - i) = q.testBit (cols.getD i 0) := by
  have hgen : ∀ (ls : List Nat) (acc : Nat) (i : Nat), i < ls.length →
      (extractFreeIdx ls q acc).testBit (ls.length - 1 - i) = q.testBit (ls.getD i 0) := by
    intro ls; induction ls with
    | nil => intro _ _ hi; simp at hi
    | cons col rest ih =>
      intro acc i hi
      unfold extractFreeIdx
      cases i with
      | zero =>
        simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.getD_cons_zero]
        have hstep : ∀ (ms : List Nat) (a : Nat), (extractFreeIdx ms q a).testBit ms.length = a.testBit 0 := by
          intro ms; induction ms with
          | nil => intro a; rfl
          | cons c cs ihms =>
            intro a; unfold extractFreeIdx
            have h1 := ihms ((a <<< 1) ||| (if q.testBit c then 1 else 0))
            have hlen : (c :: cs).length = cs.length + 1 := rfl
            -- Generalize to `testBit (ms.length + j) = a.testBit j`!
            have hgen2 : ∀ (ns : List Nat) (b j : Nat), (extractFreeIdx ns q b).testBit (ns.length + j) = b.testBit j := by
              intro ns; induction ns with
              | nil => intro b j; simp [extractFreeIdx]
              | cons d ds ihns =>
                intro b j; unfold extractFreeIdx
                have hr := ihns ((b <<< 1) ||| (if q.testBit d then 1 else 0)) (j + 1)
                have hadd : ds.length + (j + 1) = (d :: ds).length + j := by simp; omega
                rw [hadd] at hr; rw [hr, Nat.testBit_or, Nat.testBit_shiftLeft]
                have hge : 1 ≤ j + 1 := by omega
                have hsub : j + 1 - 1 = j := by omega
                have hif : (if q.testBit d then (1 : Nat) else 0).testBit (j + 1) = false := by
                  cases q.testBit d; · simp
                  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
                simp [hge, hsub, hif]
            simpa using hgen2 (c :: cs) a 0
        rw [hstep rest ((acc <<< 1) ||| (if q.testBit col then 1 else 0)), Nat.testBit_or, Nat.testBit_shiftLeft]
        cases q.testBit col <;> simp
      | succ i' =>
        have hsub : (col :: rest).length - 1 - (i' + 1) = rest.length - 1 - i' := by simp; omega
        rw [hsub, List.getD_cons_succ]; exact ih _ i' (by simp at hi; omega)
  exact hgen cols 0

private theorem evalListXor_bit (bs : List Nat) (idx acc bit : Nat) :
    (evalListXor bs idx acc).testBit bit =
    xor (acc.testBit bit) ((evalListXor bs idx 0).testBit bit) := by
  induction bs generalizing acc with
  | nil => simp [evalListXor]
  | cons b rest ih =>
    dsimp only [evalListXor]
    split
    · rw [ih (acc ^^^ b), ih (0 ^^^ b), Nat.zero_xor, Nat.testBit_xor]
      cases acc.testBit bit <;> cases b.testBit bit <;> cases (evalListXor rest idx 0).testBit bit <;> rfl
    · exact ih acc

def packSyn24 (t1 t2 t3 q : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | n + 1, acc =>
      let b := if n < 8 then t1 else if n < 16 then t2 else t3
      let r := n % 8
      let acc' := if synBit100 q b r then acc ||| (1 <<< n) else acc
      go n acc'
  go 24 0

def bitDot24 (a b : Nat) : Bool :=
  let rec go : Nat → Bool → Bool
    | 0, acc => acc
    | n + 1, acc => go n (if a.testBit n && b.testBit n then !acc else acc)
  go 24 false

private theorem packSyn24_testBit (t1 t2 t3 q i : Nat) (hi : i < 24) :
    (packSyn24 t1 t2 t3 q).testBit i = synBit100 q (if i < 8 then t1 else if i < 16 then t2 else t3) (i % 8) := by
  unfold packSyn24
  have hgo : ∀ m acc, (packSyn24.go t1 t2 t3 q m acc).testBit i =
      if i < m then acc.testBit i || synBit100 q (if i < 8 then t1 else if i < 16 then t2 else t3) (i % 8) else acc.testBit i := by
    intro m; induction m with
    | zero => intro acc; simp [packSyn24.go]
    | succ m ih =>
      intro acc; unfold packSyn24.go; dsimp only; rw [ih]
      by_cases him : i < m
      · have hlt : i < m + 1 := by omega
        have hnf : ¬(m ≤ i) := by omega
        simp only [him, hlt, ↓reduceIte]
        cases synBit100 q (if m < 8 then t1 else if m < 16 then t2 else t3) (m % 8)
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, hnf, decide_false, Bool.false_and, Bool.or_false]
      · by_cases heq : i = m
        · subst heq
          have hnf : ¬(i < i) := by omega
          have hlt : i < i + 1 := by omega
          simp only [hnf, hlt, ↓reduceIte]
          cases hs : synBit100 q (if i < 8 then t1 else if i < 16 then t2 else t3) (i % 8)
          · simp
          · simp [Nat.testBit_or, Nat.testBit_shiftLeft]
        · have hnf1 : ¬(i < m) := by omega
          have hnf2 : ¬(i < m + 1) := by omega
          have hgt : m < i := by omega
          simp only [hnf1, hnf2, ↓reduceIte]
          cases synBit100 q (if m < 8 then t1 else if m < 16 then t2 else t3) (m % 8)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
            have h1f : (1 : Nat).testBit (i - m) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [h1f]
  simpa [hi] using hgo 24 0

private theorem bitDot24_packSyn24 (t1 t2 t3 pm q : Nat) :
    bitDot24 pm (packSyn24 t1 t2 t3 q) = xorSyn24 t1 t2 t3 pm q := by
  unfold bitDot24 xorSyn24
  have hgo : ∀ m acc, m ≤ 24 →
      bitDot24.go pm (packSyn24 t1 t2 t3 q) m acc = xorSyn24.go t1 t2 t3 pm q m acc := by
    intro m; induction m with
    | zero => intro acc _; rfl
    | succ m ih =>
      intro acc hm; unfold bitDot24.go xorSyn24.go
      rw [packSyn24_testBit t1 t2 t3 q m (by omega)]
      have heq : (if pm.testBit m && synBit100 q (if m < 8 then t1 else if m < 16 then t2 else t3) (m % 8) then !acc else acc) =
                 (if pm.testBit m then xor acc (synBit100 q (if m < 8 then t1 else if m < 16 then t2 else t3) (m % 8)) else acc) := by
        cases pm.testBit m <;> cases synBit100 q (if m < 8 then t1 else if m < 16 then t2 else t3) (m % 8) <;> cases acc <;> rfl
      rw [heq]; exact ih _ (by omega)
  exact hgo 24 false (Nat.le_refl _)
def B_INNER_0 : List Nat := [0x5a1ac10001, 0xc90f930002, 0x4ded40004, 0x469bd40008, 0xd792100010, 0x2d69b20020, 0xca9b830040, 0xc705950080, 0xdecac30100, 0x9f67f50200, 0x4ebfe50400, 0x593ff20800]
def B_OUTER_0 : List Nat := [0x9d7a731000, 0xf43f902000, 0xc83c614000, 0x1895508000, 0xcf94c80000]
def PART_900_0 : Nat := 0xe53560000
def evalSliceQ_0 (idx : Nat) : Nat :=
  let outer := (0 <<< 4) ||| (idx >>> 12)
  let baseQ := evalListXor B_OUTER_0.reverse outer PART_900_0
  evalListXor B_INNER_0 (idx &&& 0xfff) baseQ

def B_INNER_1 : List Nat := [0x5a1ac10001, 0xc90f930002, 0x4ded40004, 0x469bd40008, 0xd792100010, 0x2d69b20020, 0xca9b830040, 0xc705950080, 0xdecac30100, 0x9f67f50200, 0x4ebfe50400, 0x593ff20800]
def B_OUTER_1 : List Nat := [0x9d7a731000, 0xf43f902000, 0xc83c614000, 0x1895508000, 0xcf94c80000]
def PART_900_1 : Nat := 0xe53560000
def evalSliceQ_1 (idx : Nat) : Nat :=
  let outer := (1 <<< 4) ||| (idx >>> 12)
  let baseQ := evalListXor B_OUTER_1.reverse outer PART_900_1
  evalListXor B_INNER_1 (idx &&& 0xfff) baseQ

def B_INNER_2 : List Nat := [0xdf9c0c0001, 0x9cbdf80002, 0x5119d40004, 0x4fc1940008, 0x4d46cc0010, 0xe2bcf40020, 0x145d910040, 0x1e2afd0080, 0x94aebc0100, 0xd2de150200, 0x381110400, 0xdea7310800]
def B_OUTER_2 : List Nat := [0xdc18dd1000, 0x69f3582000, 0x55c44c4000, 0x82f16c8000, 0xb444e0000]
def PART_900_2 : Nat := 0x165bcc0000
def evalSliceQ_2 (idx : Nat) : Nat :=
  let outer := (0 <<< 4) ||| (idx >>> 12)
  let baseQ := evalListXor B_OUTER_2.reverse outer PART_900_2
  evalListXor B_INNER_2 (idx &&& 0xfff) baseQ

def B_INNER_3 : List Nat := [0xdf9c0c0001, 0x9cbdf80002, 0x5119d40004, 0x4fc1940008, 0x4d46cc0010, 0xe2bcf40020, 0x145d910040, 0x1e2afd0080, 0x94aebc0100, 0xd2de150200, 0x381110400, 0xdea7310800]
def B_OUTER_3 : List Nat := [0xdc18dd1000, 0x69f3582000, 0x55c44c4000, 0x82f16c8000, 0xb444e0000]
def PART_900_3 : Nat := 0x165bcc0000
def evalSliceQ_3 (idx : Nat) : Nat :=
  let outer := (1 <<< 4) ||| (idx >>> 12)
  let baseQ := evalListXor B_OUTER_3.reverse outer PART_900_3
  evalListXor B_INNER_3 (idx &&& 0xfff) baseQ

def B_INNER_4 : List Nat := [0x8a4a400001, 0x4db22c1002, 0x59fcac0804, 0x807b300808, 0x5aeb2c0010, 0xeb323c1820, 0xda98cc1040, 0xd530ac1080, 0x3f3e40900, 0x44ce441a00, 0xc5e6e00c00, 0x2d10f82000]
def B_OUTER_4 : List Nat := [0x17108c4000, 0xd87df48000, 0x1fc4490000, 0x8618da0000]
def PART_900_4 : Nat := 0x5abe681000
def evalSliceQ_4 (idx : Nat) : Nat :=
  let outer := (0 <<< 4) ||| (idx >>> 12)
  let baseQ := evalListXor B_OUTER_4.reverse outer PART_900_4
  evalListXor B_INNER_4 (idx &&& 0xfff) baseQ

def B_INNER_5 : List Nat := [0x8d1b598001, 0x1d42980002, 0x9132b88004, 0x5e26fd8008, 0x9405018010, 0xa226f80020, 0x846ef18040, 0x9353c10080, 0xddae298100, 0xc465b40200, 0x32e7d0400, 0xcf9f0d0800]
def B_OUTER_5 : List Nat := [0x888d409000, 0xf56d0ca000, 0xdeafb84000, 0x4fa7ee0000]
def PART_900_5 : Nat := 0x1b8c1c8000
def evalSliceQ_5 (idx : Nat) : Nat :=
  let outer := (0 <<< 4) ||| (idx >>> 12)
  let baseQ := evalListXor B_OUTER_5.reverse outer PART_900_5
  evalListXor B_INNER_5 (idx &&& 0xfff) baseQ

def B_INNER_6 : List Nat := [0x87005a0001, 0x8769eb0002, 0x9397c40004, 0x5415870008, 0x45071c0010, 0xba20a20020, 0xcb726c0040, 0x1e2afd0080, 0xdad7490100, 0xc24e480200, 0xd9de8c0400, 0x96ab3a0800]
def B_OUTER_6 : List Nat := [0xe06901000, 0x62b7162000, 0xdf46574000, 0xe06898000]
def PART_900_6 : Nat := 0xd2a0220000
def evalSliceQ_6 (idx : Nat) : Nat :=
  let outer := (0 <<< 4) ||| (idx >>> 12)
  let baseQ := evalListXor B_OUTER_6.reverse outer PART_900_6
  evalListXor B_INNER_6 (idx &&& 0xfff) baseQ

def B_INNER_7 : List Nat := [0x9f06000001, 0x5eb7670402, 0x832fe10004, 0xa12470408, 0x4a53090010, 0xbdcac80020, 0x5c13050040, 0x914dce0080, 0xca6f6c0100, 0xd51c070200, 0x1e26630800, 0x1600ca1000]
def B_OUTER_7 : List Nat := [0x6a09692000, 0x5021644000, 0xe06898000, 0x1fec300000]
def PART_900_7 : Nat := 0x45c14b0000
def evalSliceQ_7 (idx : Nat) : Nat :=
  let outer := (0 <<< 4) ||| (idx >>> 12)
  let baseQ := evalListXor B_OUTER_7.reverse outer PART_900_7
  evalListXor B_INNER_7 (idx &&& 0xfff) baseQ

def FREE_INNER_T0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def FREE_OUTER_REV_T0 : List Nat := [19, 15, 14, 13, 12]
def RREF_T0 : List (Nat × Nat × Nat) := [
  (16, 0x157c3, 0x7d216),
  (17, 0x21962, 0x3af0c5),
  (18, 0x4068c, 0x26ef48),
  (20, 0x10babe, 0x59b0ff),
  (21, 0x205e20, 0x61780b),
  (22, 0x48df0d, 0x1d7167),
  (23, 0x882fef, 0x69e8d9),
  (24, 0x100aeea, 0x24ec34),
  (25, 0x2003f5f, 0x48025c),
  (26, 0x408ee86, 0x28ab4b),
  (27, 0x8007d6f, 0x2a776c),
  (28, 0x1008fc5d, 0x4f0e00),
  (29, 0x20007e20, 0x6178f3),
  (30, 0x40001324, 0x5fc62c),
  (31, 0x8008855c, 0x5b553e),
  (32, 0x100081ab2, 0x44239f),
  (33, 0x2000807d9, 0x2b968c),
  (34, 0x4000837bc, 0x36a8ab),
  (35, 0x80008df63, 0x359ce6),
  (36, 0x100000bb11, 0x314975),
  (37, 0x2000002020, 0x1c),
  (38, 0x4000086ddb, 0x1b23e4),
  (39, 0x80000873d2, 0x4d94fc),
]
private theorem rref_cert_ok_T0 :
    (RREF_T0.all (fun e =>
      let p := e.1; let pr := e.2.1
      (p < 40) && pr.testBit p &&
      allPow2 6 0 (fun col => (col >= 40) || (col == p) || (!pr.testBit col) || ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19].contains col))) &&
    allPow2 6 0 (fun col => (col >= 40) ||
      strict (packSyn24 1 2 9 (1 <<< col)) fun sv =>
      RREF_T0.all (fun e => bitDot24 e.2.2 sv == e.2.1.testBit col)) &&
    allPow2 6 0 (fun col => (col >= 40) || ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19].contains col) || RREF_T0.any (fun e => e.1 == col))) = true := by
  decide

private theorem basis_cert_ok_T0 :
    ((List.range 17).all (fun i =>
      let bv := ([0x5a1ac10001, 0xc90f930002, 0x4ded40004, 0x469bd40008, 0xd792100010, 0x2d69b20020, 0xca9b830040, 0xc705950080, 0xdecac30100, 0x9f67f50200, 0x4ebfe50400, 0x593ff20800, 0x9d7a731000, 0xf43f902000, 0xc83c614000, 0x1895508000, 0xcf94c80000] : List Nat).getD i 0
      (bv < 1 <<< 40) &&
      allPow2 3 0 (fun r => (!synBit100 bv 1 r) && (!synBit100 bv 2 r) && (!synBit100 bv 9 r)) &&
      (List.range 17).all (fun j =>
        bv.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat).getD j 0) == (i == j))) &&
    (0xe53560000 < 1 <<< 40) &&
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19]).all (fun fc => !(0xe53560000 : Nat).testBit fc) &&
    allPow2 3 0 (fun r =>
      (tr2 (mulFast 1 (evalQrest 0xe53560000 (mu85 (pt8 1 r)) ^^^ mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) == false) && (tr2 (mulFast 2 (evalQrest 0xe53560000 (mu85 (pt8 2 r)) ^^^ mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) == false) && (tr2 (mulFast 9 (evalQrest 0xe53560000 (mu85 (pt8 9 r)) ^^^ mulFast 214 (powFast (mu85 (pt8 9 r)) 72))) == false))) = true := by
  decide

private theorem rref_complete_T0 (q : Nat) (hq : q < 1 <<< 40)
    (h1 : wtH_q40_900 q 1 = 0) (h2 : wtH_q40_900 q 2 = 0) (h3 : wtH_q40_900 q 9 = 0) :
    (∃ idx, idx < 65536 ∧ q = evalSliceQ_0 idx) ∨ (∃ idx, idx < 65536 ∧ q = evalSliceQ_1 idx) := by
  let idx12 := extractFreeIdx FREE_INNER_T0 q 0
  let outer := extractFreeIdx FREE_OUTER_REV_T0 q 0
  have hidx12_lt : idx12 < 4096 := by simpa [idx12, FREE_INNER_T0] using extractFreeIdx_lt FREE_INNER_T0 q 0 (by decide)
  have houter_lt : outer < 32 := by simpa [outer, FREE_OUTER_REV_T0] using extractFreeIdx_lt FREE_OUTER_REV_T0 q 0 (by decide)
  let baseQ := evalListXor B_OUTER_0.reverse outer 0xe53560000
  let qCand := evalListXor B_INNER_0 idx12 baseQ
  -- Check `q = qCand` via `diff = q ^^^ qCand = 0`!
  have hb_ok := basis_cert_ok_T0
  simp only [Bool.and_eq_true] at hb_ok
  have hbv_props : ∀ i, i < 17 →
      let bv := ([0x5a1ac10001, 0xc90f930002, 0x4ded40004, 0x469bd40008, 0xd792100010, 0x2d69b20020, 0xca9b830040, 0xc705950080, 0xdecac30100, 0x9f67f50200, 0x4ebfe50400, 0x593ff20800, 0x9d7a731000, 0xf43f902000, 0xc83c614000, 0x1895508000, 0xcf94c80000] : List Nat).getD i 0
      (bv < 1 <<< 40) ∧
      (∀ r, r < 8 → synBit100 bv 1 r = false ∧ synBit100 bv 2 r = false ∧ synBit100 bv 9 r = false) ∧
      (∀ j, j < 17 → bv.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat).getD j 0) = (i == j)) := by
    intro i hi
    have hmem : i ∈ List.range 17 := List.mem_range.mpr hi
    have hri := List.all_eq_true.mp hb_ok.1.1.1 i hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hri
    refine ⟨hri.1.1, fun r hr => ?_, fun j hj => ?_⟩
    · have hrr := allPow2_spec 3 0 _ hri.1.2 r (Nat.zero_le _) (by omega)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrr
      exact ⟨hrr.1.1, hrr.1.2, hrr.2⟩
    · have hrj := List.all_eq_true.mp hri.2 j (List.mem_range.mpr hj)
      exact beq_iff_eq.mp hrj
  have hxor_lt40 : ∀ a b, a < 1 <<< 40 → b < 1 <<< 40 → a ^^^ b < 1 <<< 40 := fun a b ha hb => by
    have hmod : (a ^^^ b) % 2 ^ 40 = a ^^^ b := by
      apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_mod_two_pow]
      by_cases hk : k < 40; · simp [hk]
      · have hle : 2 ^ 40 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have ha' : a < 2 ^ 40 := by simpa [Nat.shiftLeft_eq] using ha
        have hb' : b < 2 ^ 40 := by simpa [Nat.shiftLeft_eq] using hb
        simp [hk, Nat.testBit_xor, Nat.testBit_lt_two_pow (by omega : a < 2 ^ k), Nat.testBit_lt_two_pow (by omega : b < 2 ^ k)]
    rw [show (1 <<< 40 : Nat) = 2 ^ 40 from by simp [Nat.shiftLeft_eq], ← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos 40)
  have hlist_lt40 : ∀ (ls : List Nat) (x acc : Nat), (∀ v ∈ ls, v < 1 <<< 40) → acc < 1 <<< 40 → evalListXor ls x acc < 1 <<< 40 := by
    intro ls; induction ls with
    | nil => intro _ acc _ hacc; exact hacc
    | cons v vs ih =>
      intro x acc hall hacc; dsimp only [evalListXor]; split
      · exact ih x _ (fun u hu => hall u (List.Mem.tail _ hu)) (hxor_lt40 acc v hacc (hall v (List.Mem.head _)))
      · exact ih x acc (fun u hu => hall u (List.Mem.tail _ hu)) hacc
  have hlist_syn0 : ∀ (ls : List Nat) (x acc : Nat),
      (∀ v ∈ ls, ∀ r, r < 8 → synBit100 v 1 r = false ∧ synBit100 v 2 r = false ∧ synBit100 v 9 r = false) →
      ∀ r, r < 8 →
        synBit100 (evalListXor ls x acc) 1 r = synBit100 acc 1 r ∧
        synBit100 (evalListXor ls x acc) 2 r = synBit100 acc 2 r ∧
        synBit100 (evalListXor ls x acc) 9 r = synBit100 acc 9 r := by
    intro ls; induction ls with
    | nil => intro _ _ _ _ _; exact ⟨rfl, rfl, rfl⟩
    | cons v vs ih =>
      intro x acc hall r hr; dsimp only [evalListXor]; split
      · have h1' := ih x (acc ^^^ v) (fun u hu => hall u (List.Mem.tail _ hu)) r hr
        have hv := hall v (List.Mem.head _) r hr
        rw [synBit100_xor acc v 1 r (by omega), synBit100_xor acc v 2 r (by omega), synBit100_xor acc v 9 r (by omega),
            hv.1, hv.2.1, hv.2.2] at h1'
        simpa using h1'
      · exact ih x acc (fun u hu => hall u (List.Mem.tail _ hu)) r hr
  have hmem_B_inner : ∀ v ∈ B_INNER_0, ∃ i, i < 12 ∧ v = ([0x5a1ac10001, 0xc90f930002, 0x4ded40004, 0x469bd40008, 0xd792100010, 0x2d69b20020, 0xca9b830040, 0xc705950080, 0xdecac30100, 0x9f67f50200, 0x4ebfe50400, 0x593ff20800, 0x9d7a731000, 0xf43f902000, 0xc83c614000, 0x1895508000, 0xcf94c80000] : List Nat).getD i 0 := by
    intro v hv; simp only [B_INNER_0, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
    · exact ⟨5, by omega, rfl⟩
    · exact ⟨6, by omega, rfl⟩
    · exact ⟨7, by omega, rfl⟩
    · exact ⟨8, by omega, rfl⟩
    · exact ⟨9, by omega, rfl⟩
    · exact ⟨10, by omega, rfl⟩
    · exact ⟨11, by omega, rfl⟩
  have hmem_B_outer : ∀ v ∈ B_OUTER_0.reverse, ∃ i, 12 ≤ i ∧ i < 17 ∧ v = ([0x5a1ac10001, 0xc90f930002, 0x4ded40004, 0x469bd40008, 0xd792100010, 0x2d69b20020, 0xca9b830040, 0xc705950080, 0xdecac30100, 0x9f67f50200, 0x4ebfe50400, 0x593ff20800, 0x9d7a731000, 0xf43f902000, 0xc83c614000, 0x1895508000, 0xcf94c80000] : List Nat).getD i 0 := by
    intro v hv; simp only [B_OUTER_0, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨16, by omega, by omega, rfl⟩
    · exact ⟨15, by omega, by omega, rfl⟩
    · exact ⟨14, by omega, by omega, rfl⟩
    · exact ⟨13, by omega, by omega, rfl⟩
    · exact ⟨12, by omega, by omega, rfl⟩
  have hp0_lt : 0xe53560000 < 1 <<< 40 := of_decide_eq_true hb_ok.1.1.2
  have hbaseQ_lt : baseQ < 1 <<< 40 := hlist_lt40 _ _ _ (fun v hv => by rcases hmem_B_outer v hv with ⟨i, _, hi, rfl⟩; exact (hbv_props i hi).1) hp0_lt
  have hqCand_lt : qCand < 1 <<< 40 := hlist_lt40 _ _ _ (fun v hv => by rcases hmem_B_inner v hv with ⟨i, hi, rfl⟩; exact (hbv_props i (by omega)).1) hbaseQ_lt
  let diff := q ^^^ qCand
  have hdiff_lt : diff < 1 <<< 40 := hxor_lt40 q qCand hq hqCand_lt
  -- 1. `diff` has all 24 syndrome bits `synBit100 diff t_m r = false`!
  have hsyn_q_eq : ∀ b, (b = 1 ∨ b = 2 ∨ b = 9) → wtH_q40_900 q b = 0 → ∀ r, r < 8 →
      synBit100 diff b r = false := by
    intro b hb hwb r hr
    have hblt : b < 256 := by rcases hb with rfl | rfl | rfl <;> omega
    have hbnz : b ≠ 0 := by rcases hb with rfl | rfl | rfl <;> omega
    have hpt := all256_spec _ pts8_all_in_hyperplane b hblt
    simp only [beq_false_of_ne hbnz, Bool.false_or] at hpt
    have hptr := allPow2_spec 3 0 _ hpt r (Nat.zero_le _) (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hptr
    have hterm : (if isTr4Zero (mulFast (powFast b 64) (mu85 (pt8 b r))) && tr2 (mulFast b (evalQrest q (mu85 (pt8 b r)) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72))) then 1 else 0) = 0 := by
      have hzero : ∀ n (f : Nat → Nat), sumFin n f = 0 → ∀ k, k < n → f k = 0 := by
        intro n f h; induction n with
        | zero => intro _ hk; omega
        | succ n ih =>
          unfold sumFin at h; intro k hk
          by_cases hlt : k < n
          · exact ih (by omega) k hlt
          · have hkn : k = n := by omega
            subst hkn; omega
      exact hzero 85 _ hwb (pt8 b r) hptr.1
    rw [hptr.2, Bool.true_and] at hterm
    have hq_tr : tr2 (mulFast b (evalQrest q (mu85 (pt8 b r)) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72))) = false := by
      cases h' : tr2 (mulFast b (evalQrest q (mu85 (pt8 b r)) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72)))
      · rfl
      · rw [h'] at hterm; simp at hterm
    have hcand_syn := hlist_syn0 B_INNER_0 idx12 baseQ (fun v hv => by rcases hmem_B_inner v hv with ⟨i, hi, rfl⟩; exact (hbv_props i (by omega)).2.1) r hr
    have hbase_syn := hlist_syn0 B_OUTER_0.reverse outer 0xe53560000 (fun v hv => by rcases hmem_B_outer v hv with ⟨i, _, hi, rfl⟩; exact (hbv_props i hi).2.1) r hr
    have hp0_syn := allPow2_spec 3 0 _ hb_ok.2 r (Nat.zero_le _) (by omega)
    simp only [Bool.and_eq_true, beq_iff_eq] at hp0_syn
    dsimp only [diff]
    rw [synBit100_xor q qCand b r hblt]
    rcases hb with rfl | rfl | rfl
    · rw [hcand_syn.1, hbase_syn.1]
      have h72 : synBit100 q 1 r = tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest q (mu85 (pt8 1 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        rw [mulFast_xor_right 1 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hq_tr
        cases ha : tr2 (mulFast 1 (evalQrest q (mu85 (pt8 1 r)))) <;> cases hb : tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) <;> rw [ha, hb] at hq_tr <;> cases hq_tr <;> rfl
      have hp72 : synBit100 0xe53560000 1 r = tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest 0xe53560000 (mu85 (pt8 1 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        have hp1 := hp0_syn.1.1
        rw [mulFast_xor_right 1 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hp1
        cases ha : tr2 (mulFast 1 (evalQrest 0xe53560000 (mu85 (pt8 1 r)))) <;> cases hb : tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) <;> rw [ha, hb] at hp1 <;> cases hp1 <;> rfl
      rw [h72, hp72, Bool.xor_self]
    · rw [hcand_syn.2.1, hbase_syn.2.1]
      have h72 : synBit100 q 2 r = tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest q (mu85 (pt8 2 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        rw [mulFast_xor_right 2 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hq_tr
        cases ha : tr2 (mulFast 2 (evalQrest q (mu85 (pt8 2 r)))) <;> cases hb : tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) <;> rw [ha, hb] at hq_tr <;> cases hq_tr <;> rfl
      have hp72 : synBit100 0xe53560000 2 r = tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest 0xe53560000 (mu85 (pt8 2 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        have hp1 := hp0_syn.1.2
        rw [mulFast_xor_right 2 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hp1
        cases ha : tr2 (mulFast 2 (evalQrest 0xe53560000 (mu85 (pt8 2 r)))) <;> cases hb : tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) <;> rw [ha, hb] at hp1 <;> cases hp1 <;> rfl
      rw [h72, hp72, Bool.xor_self]
    · rw [hcand_syn.2.2, hbase_syn.2.2]
      have h72 : synBit100 q 9 r = tr2 (mulFast 9 (mulFast 214 (powFast (mu85 (pt8 9 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest q (mu85 (pt8 9 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        rw [mulFast_xor_right 9 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hq_tr
        cases ha : tr2 (mulFast 9 (evalQrest q (mu85 (pt8 9 r)))) <;> cases hb : tr2 (mulFast 9 (mulFast 214 (powFast (mu85 (pt8 9 r)) 72))) <;> rw [ha, hb] at hq_tr <;> cases hq_tr <;> rfl
      have hp72 : synBit100 0xe53560000 9 r = tr2 (mulFast 9 (mulFast 214 (powFast (mu85 (pt8 9 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest 0xe53560000 (mu85 (pt8 9 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        have hp1 := hp0_syn.2
        rw [mulFast_xor_right 9 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hp1
        cases ha : tr2 (mulFast 9 (evalQrest 0xe53560000 (mu85 (pt8 9 r)))) <;> cases hb : tr2 (mulFast 9 (mulFast 214 (powFast (mu85 (pt8 9 r)) 72))) <;> rw [ha, hb] at hp1 <;> cases hp1 <;> rfl
      rw [h72, hp72, Bool.xor_self]
  -- 2. `diff` is `false` on EVERY free column!
  have hdiff_free : ∀ j, j < 17 → diff.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat).getD j 0) = false := by
    intro j hj
    dsimp only [diff, qCand, baseQ]
    rw [Nat.testBit_xor, evalListXor_bit, evalListXor_bit]
    have hp0_fc : (0xe53560000 : Nat).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat).getD j 0) = false := by
      have hmem : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat).getD j 0 ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat) := by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have h := List.all_eq_true.mp hb_ok.1.2 _ hmem; simp only [Bool.not_eq_true'] at h; exact h
    rw [hp0_fc, Bool.false_xor]
    -- Compute `evalListXor B_INNER idx12 0` and `evalListXor B_OUTER.reverse outer 0` at free col `j`!
    have hev_unit : ∀ (ls : List Nat) (x bit : Nat),
        (∀ m, m < ls.length → (ls.getD m 0).testBit bit = false) → (evalListXor ls x 0).testBit bit = false := by
      intro ls; induction ls with
      | nil => intro _ _ _; simp [evalListXor]
      | cons v vs ih =>
        intro x bit hall; dsimp only [evalListXor]
        split
        · have hv0 : v.testBit bit = false := by simpa using hall 0 (by simp)
          rw [evalListXor_bit, Nat.zero_xor, hv0, Bool.false_xor]
          exact ih x bit (fun m hm => hall (m + 1) (by simp; omega))
        · exact ih x bit (fun m hm => hall (m + 1) (by simp; omega))
    have hev_pick : ∀ (ls : List Nat) (x bit pos : Nat), pos < ls.length →
        (ls.getD pos 0).testBit bit = true →
        (∀ m, m < ls.length → m ≠ pos → (ls.getD m 0).testBit bit = false) →
        (evalListXor ls x 0).testBit bit = x.testBit (ls.length - 1 - pos) := by
      intro ls; induction ls with
      | nil => intro _ _ _ hp _ _; simp at hp
      | cons v vs ih =>
        intro x bit pos hp htrue hother; dsimp only [evalListXor]
        cases pos with
        | zero =>
          simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero]
          simp only [List.getD_cons_zero] at htrue
          have hrest0 : (evalListXor vs x 0).testBit bit = false :=
            hev_unit vs x bit (fun m hm => hother (m + 1) (by simp; omega) (by omega))
          split
          · rename_i ht; rw [evalListXor_bit, Nat.zero_xor, htrue, hrest0, ht]; rfl
          · rename_i hf; rw [hrest0]
            cases hx : x.testBit vs.length
            · rfl
            · exact absurd hx hf
        | succ pos' =>
          have hsub : (v :: vs).length - 1 - (pos' + 1) = vs.length - 1 - pos' := by simp; omega
          rw [hsub]
          have hv0 : v.testBit bit = false := hother 0 (by simp) (by omega)
          split
          · rw [evalListXor_bit, Nat.zero_xor, hv0, Bool.false_xor]
            exact ih x bit pos' (by simp at hp; omega) htrue (fun m hm hne => hother (m + 1) (by simp; omega) (by omega))
          · exact ih x bit pos' (by simp at hp; omega) htrue (fun m hm hne => hother (m + 1) (by simp; omega) (by omega))
    by_cases hj12 : j < 12
    · have hout0 : (evalListXor B_OUTER_0.reverse outer 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat).getD j 0) = false := by
        apply hev_unit; intro m hm
        have hmem_m : B_OUTER_0.reverse.getD m 0 ∈ B_OUTER_0.reverse := by
          have hm_lt : m < 5 := by simp [B_OUTER_0] at hm; exact hm
          rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
        rcases hmem_B_outer _ hmem_m with ⟨i, hi12, hid, heq⟩
        rw [heq, (hbv_props i hid).2.2 j hj]; exact beq_false_of_ne (by omega)
      have hin : (evalListXor B_INNER_0 idx12 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat).getD j 0) = q.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat).getD j 0) := by
        have h1 := hev_pick B_INNER_0 idx12 (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat).getD j 0) j (by simp [B_INNER_0]; omega)
          (by have hget : B_INNER_0.getD j 0 = ([0x5a1ac10001, 0xc90f930002, 0x4ded40004, 0x469bd40008, 0xd792100010, 0x2d69b20020, 0xca9b830040, 0xc705950080, 0xdecac30100, 0x9f67f50200, 0x4ebfe50400, 0x593ff20800, 0x9d7a731000, 0xf43f902000, 0xc83c614000, 0x1895508000, 0xcf94c80000] : List Nat).getD j 0 := by rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
              rw [hget, (hbv_props j hj).2.2 j hj]; exact beq_self_eq_true j)
          (fun m hm hne => by
            have hm12 : m < 12 := by simp [B_INNER_0] at hm; exact hm
            have hget : B_INNER_0.getD m 0 = ([0x5a1ac10001, 0xc90f930002, 0x4ded40004, 0x469bd40008, 0xd792100010, 0x2d69b20020, 0xca9b830040, 0xc705950080, 0xdecac30100, 0x9f67f50200, 0x4ebfe50400, 0x593ff20800, 0x9d7a731000, 0xf43f902000, 0xc83c614000, 0x1895508000, 0xcf94c80000] : List Nat).getD m 0 := by rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            rw [hget, (hbv_props m (by omega)).2.2 j hj]; exact beq_false_of_ne hne)
        have h2 := extractFreeIdx_testBit FREE_INNER_T0 q j (by simp [FREE_INNER_T0]; omega)
        have hfc_eq : FREE_INNER_T0.getD j 0 = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat).getD j 0 := by rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        have hlen1 : B_INNER_0.length = 12 := rfl; have hlen2 : FREE_INNER_T0.length = 12 := rfl
        rw [hlen1] at h1; rw [hlen2] at h2
        rw [h1]; dsimp only [idx12]; rw [← hfc_eq]; exact h2
      rw [hout0, hin, Bool.false_xor, Bool.xor_self]
    · have hin0 : (evalListXor B_INNER_0 idx12 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat).getD j 0) = false := by
        apply hev_unit; intro m hm
        have hm12 : m < 12 := by simp [B_INNER_0] at hm; exact hm
        have hget : B_INNER_0.getD m 0 = ([0x5a1ac10001, 0xc90f930002, 0x4ded40004, 0x469bd40008, 0xd792100010, 0x2d69b20020, 0xca9b830040, 0xc705950080, 0xdecac30100, 0x9f67f50200, 0x4ebfe50400, 0x593ff20800, 0x9d7a731000, 0xf43f902000, 0xc83c614000, 0x1895508000, 0xcf94c80000] : List Nat).getD m 0 := by rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hget, (hbv_props m (by omega)).2.2 j hj]; exact beq_false_of_ne (by omega)
      let pos := 16 - j
      have hpos_lt : pos < 5 := by omega
      have hout : (evalListXor B_OUTER_0.reverse outer 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat).getD j 0) = q.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat).getD j 0) := by
        have h1 := hev_pick B_OUTER_0.reverse outer (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat).getD j 0) pos (by simp [B_OUTER_0]; omega)
          (by have hget : B_OUTER_0.reverse.getD pos 0 = ([0x5a1ac10001, 0xc90f930002, 0x4ded40004, 0x469bd40008, 0xd792100010, 0x2d69b20020, 0xca9b830040, 0xc705950080, 0xdecac30100, 0x9f67f50200, 0x4ebfe50400, 0x593ff20800, 0x9d7a731000, 0xf43f902000, 0xc83c614000, 0x1895508000, 0xcf94c80000] : List Nat).getD j 0 := by
                dsimp only [pos]; rcases (show j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl
              rw [hget, (hbv_props j hj).2.2 j hj]; exact beq_self_eq_true j)
          (fun m hm hne => by
            have hm_lt : m < 5 := by simp [B_OUTER_0] at hm; exact hm
            have hget : B_OUTER_0.reverse.getD m 0 = ([0x5a1ac10001, 0xc90f930002, 0x4ded40004, 0x469bd40008, 0xd792100010, 0x2d69b20020, 0xca9b830040, 0xc705950080, 0xdecac30100, 0x9f67f50200, 0x4ebfe50400, 0x593ff20800, 0x9d7a731000, 0xf43f902000, 0xc83c614000, 0x1895508000, 0xcf94c80000] : List Nat).getD (16 - m) 0 := by
              rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl
            rw [hget, (hbv_props (16 - m) (by omega)).2.2 j hj]; exact beq_false_of_ne (by omega))
        have h2 := extractFreeIdx_testBit FREE_OUTER_REV_T0 q pos (by simp [FREE_OUTER_REV_T0]; omega)
        have hfc_eq : FREE_OUTER_REV_T0.getD pos 0 = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat).getD j 0 := by
          dsimp only [pos]; rcases (show j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl
        have hlen1 : B_OUTER_0.reverse.length = 5 := rfl; have hlen2 : FREE_OUTER_REV_T0.length = 5 := rfl
        rw [hlen1] at h1; rw [hlen2] at h2
        rw [h1]; dsimp only [outer]; rw [← hfc_eq]; exact h2
      rw [hin0, hout, Bool.xor_false, Bool.xor_self]
  -- 3. `diff` is `false` on EVERY col < 40 (free cols by step 2, pivot cols by RREF cert)!
  have hdiff0 : diff = 0 := by
    have hcert := rref_cert_ok_T0
    simp only [Bool.and_eq_true] at hcert
    apply Nat.eq_of_testBit_eq; intro col
    rw [Nat.zero_testBit]
    by_cases h40 : col < 40
    · have hcov := allPow2_spec 6 0 _ hcert.2 col (Nat.zero_le _) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
      rcases hcov with (hge | hfree) | hpiv
      · omega
      · -- col is in free_cols!
        have hidx_f : ∃ j, j < 17 ∧ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat).getD j 0 = col := by
          have hmf := mem_of_contains ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat) col hfree
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmf
          rcases hmf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, by omega, rfl⟩
          · exact ⟨1, by omega, rfl⟩
          · exact ⟨2, by omega, rfl⟩
          · exact ⟨3, by omega, rfl⟩
          · exact ⟨4, by omega, rfl⟩
          · exact ⟨5, by omega, rfl⟩
          · exact ⟨6, by omega, rfl⟩
          · exact ⟨7, by omega, rfl⟩
          · exact ⟨8, by omega, rfl⟩
          · exact ⟨9, by omega, rfl⟩
          · exact ⟨10, by omega, rfl⟩
          · exact ⟨11, by omega, rfl⟩
          · exact ⟨12, by omega, rfl⟩
          · exact ⟨13, by omega, rfl⟩
          · exact ⟨14, by omega, rfl⟩
          · exact ⟨15, by omega, rfl⟩
          · exact ⟨16, by omega, rfl⟩
        rcases hidx_f with ⟨j, hj, rfl⟩
        exact hdiff_free j hj
      · simp only [List.any_eq_true, beq_iff_eq] at hpiv
        rcases hpiv with ⟨⟨p, pr, pm⟩, hmem, rfl⟩
        have hrow := List.all_eq_true.mp hcert.1.1 (p, pr, pm) hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
        have hdot := xorSyn24_eq_bitDot40 1 2 9 pm pr diff (by omega) (by omega) (by omega) hdiff_lt (fun c hc => by
          have hc' := allPow2_spec 6 0 _ hcert.1.2 c (Nat.zero_le _) (by omega)
          simp only [Bool.or_eq_true, decide_eq_true_eq, strict_eq] at hc'
          rcases hc' with hge | hok; · omega
          have he := beq_iff_eq.mp (List.all_eq_true.mp hok (p, pr, pm) hmem)
          rwa [bitDot24_packSyn24] at he)
        have hsyn0 := xorSyn24_eq_false_of_all_false 1 2 9 pm diff
          (hsyn_q_eq 1 (Or.inl rfl) h1) (hsyn_q_eq 2 (Or.inr (Or.inl rfl)) h2) (hsyn_q_eq 9 (Or.inr (Or.inr rfl)) h3)
        have hsingle := bitDot40_single_pivot pr diff p hrow.1.1 hrow.1.2 (fun c hc hne hprc => by
          have hc' := allPow2_spec 6 0 _ hrow.2 c (Nat.zero_le _) (by omega)
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hc'
          rcases hc' with ((hge | heq) | hpr0) | hfree
          · omega
          · exact absurd heq hne
          · rw [hpr0] at hprc; cases hprc
          · have hidx_f : ∃ j, j < 17 ∧ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat).getD j 0 = c := by
              have hmf := mem_of_contains ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19] : List Nat) c hfree
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmf
              rcases hmf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, by omega, rfl⟩
              · exact ⟨1, by omega, rfl⟩
              · exact ⟨2, by omega, rfl⟩
              · exact ⟨3, by omega, rfl⟩
              · exact ⟨4, by omega, rfl⟩
              · exact ⟨5, by omega, rfl⟩
              · exact ⟨6, by omega, rfl⟩
              · exact ⟨7, by omega, rfl⟩
              · exact ⟨8, by omega, rfl⟩
              · exact ⟨9, by omega, rfl⟩
              · exact ⟨10, by omega, rfl⟩
              · exact ⟨11, by omega, rfl⟩
              · exact ⟨12, by omega, rfl⟩
              · exact ⟨13, by omega, rfl⟩
              · exact ⟨14, by omega, rfl⟩
              · exact ⟨15, by omega, rfl⟩
              · exact ⟨16, by omega, rfl⟩
            rcases hidx_f with ⟨j, hj, rfl⟩; exact hdiff_free j hj)
        rw [hsingle] at hdot; rw [← hdot, hsyn0]
    · exact Nat.testBit_lt_two_pow (by
        have h1 : diff < 2 ^ 40 := by simpa [Nat.shiftLeft_eq] using hdiff_lt
        have h2 : 2 ^ 40 ≤ 2 ^ col := Nat.pow_le_pow_right (by omega) (by omega); omega)
  have hq_eq : q = qCand := by
    calc q = q ^^^ (qCand ^^^ qCand) := by rw [Nat.xor_self, Nat.xor_zero]
      _ = (q ^^^ qCand) ^^^ qCand := by rw [Nat.xor_assoc]
      _ = qCand := by dsimp only [diff] at hdiff0; rw [hdiff0, Nat.zero_xor]
  -- Split on bit 4 of `outer` (`outer < 16` -> Slice 0, `outer >= 16` -> Slice 1)!
  have hidx_parts : ∀ hi lo, hi < 16 → lo < 4096 → ((hi <<< 12) ||| lo) < 65536 ∧ (((hi <<< 12) ||| lo) >>> 12 = hi) ∧ (((hi <<< 12) ||| lo) &&& 0xfff = lo) := by
    intro hi lo hhi hlo
    refine ⟨?_, ?_, ?_⟩
    · have hmod : ((hi <<< 12) ||| lo) % 2 ^ 16 = (hi <<< 12) ||| lo := by
        apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_mod_two_pow]
        by_cases hk : k < 16; · simp [hk]
        · have hle16 : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          have hhi_lt : hi <<< 12 < 2 ^ 16 := by rw [Nat.shiftLeft_eq]; omega
          simp [hk, Nat.testBit_or, Nat.testBit_lt_two_pow (by omega : hi <<< 12 < 2 ^ k), Nat.testBit_lt_two_pow (by omega : lo < 2 ^ k)]
      rw [show (65536 : Nat) = 2 ^ 16 from rfl, ← hmod]; exact Nat.mod_lt _ (by decide)
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, show 12 ≤ 12 + k by omega, decide_true, Bool.true_and, show 12 + k - 12 = k by omega]
      have hlf : lo.testBit (12 + k) = false := Nat.testBit_lt_two_pow (by have : 4096 ≤ 2 ^ (12 + k) := Nat.le_trans (by decide : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by omega) (by omega)); omega)
      simp [hlf]
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hk : k < 12
      · have hff : (0xfff : Nat).testBit k = true := by rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
        simp [show ¬(12 ≤ k) by omega, hff]
      · have hff : (0xfff : Nat).testBit k = false := by rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
        have hlf : lo.testBit k = false := Nat.testBit_lt_two_pow (by have : 4096 ≤ 2 ^ k := Nat.le_trans (by decide : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by omega) (by omega)); omega)
        simp [hff, hlf]
  by_cases hhalf : outer < 16
  · left; refine ⟨(outer <<< 12) ||| idx12, (hidx_parts outer idx12 hhalf hidx12_lt).1, ?_⟩
    unfold evalSliceQ_0; dsimp only
    rw [(hidx_parts outer idx12 hhalf hidx12_lt).2.1, (hidx_parts outer idx12 hhalf hidx12_lt).2.2, Nat.zero_shiftLeft, Nat.zero_or]
    exact hq_eq
  · right
    have hhi_lt : outer - 16 < 16 := by omega
    have hor16 : (1 <<< 4) ||| (outer - 16) = outer := by
      have hd : allPow2 5 0 (fun o => (o < 16) || (((1 <<< 4) ||| (o - 16)) == o)) = true := by decide
      have h := allPow2_spec 5 0 _ hd outer (Nat.zero_le _) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with hlt | heq
      · omega
      · exact heq
    refine ⟨((outer - 16) <<< 12) ||| idx12, (hidx_parts (outer - 16) idx12 hhi_lt hidx12_lt).1, ?_⟩
    unfold evalSliceQ_1; dsimp only
    rw [(hidx_parts (outer - 16) idx12 hhi_lt hidx12_lt).2.1, (hidx_parts (outer - 16) idx12 hhi_lt hidx12_lt).2.2, hor16]
    exact hq_eq

def FREE_INNER_T1 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def FREE_OUTER_REV_T1 : List Nat := [17, 15, 14, 13, 12]
def RREF_T1 : List (Nat × Nat × Nat) := [
  (16, 0x11ec0, 0x6a962),
  (18, 0x6d3bd, 0x6a1da),
  (19, 0xaf193, 0x23f5e1),
  (20, 0x103fee, 0x7a28dc),
  (21, 0x2089a2, 0x7d16ed),
  (22, 0x42f0b6, 0x54b025),
  (23, 0x8011fe, 0x3c08dd),
  (24, 0x100ac4e, 0x3c9d3b),
  (25, 0x2002b90, 0x766db2),
  (26, 0x4024b73, 0xe6275),
  (27, 0x80013e7, 0x40f550),
  (28, 0x1000b267, 0x2649bc),
  (29, 0x2000a9a2, 0x7d1615),
  (30, 0x4002e258, 0x1cab3f),
  (31, 0x8000ef2b, 0x55d86e),
  (32, 0x10002641d, 0x4b435a),
  (33, 0x200028ea9, 0x386bdd),
  (34, 0x4000059db, 0x16ccee),
  (35, 0x80002389b, 0x3c25e6),
  (36, 0x1000005bc7, 0x3054ab),
  (37, 0x2000002020, 0x1c),
  (38, 0x4000007a3d, 0x2b02ba),
  (39, 0x8000009b23, 0xe293e),
]
private theorem rref_cert_ok_T1 :
    (RREF_T1.all (fun e =>
      let p := e.1; let pr := e.2.1
      (p < 40) && pr.testBit p &&
      allPow2 6 0 (fun col => (col >= 40) || (col == p) || (!pr.testBit col) || ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17].contains col))) &&
    allPow2 6 0 (fun col => (col >= 40) ||
      strict (packSyn24 1 34 37 (1 <<< col)) fun sv =>
      RREF_T1.all (fun e => bitDot24 e.2.2 sv == e.2.1.testBit col)) &&
    allPow2 6 0 (fun col => (col >= 40) || ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17].contains col) || RREF_T1.any (fun e => e.1 == col))) = true := by
  decide

private theorem basis_cert_ok_T1 :
    ((List.range 17).all (fun i =>
      let bv := ([0xdf9c0c0001, 0x9cbdf80002, 0x5119d40004, 0x4fc1940008, 0x4d46cc0010, 0xe2bcf40020, 0x145d910040, 0x1e2afd0080, 0x94aebc0100, 0xd2de150200, 0x381110400, 0xdea7310800, 0xdc18dd1000, 0x69f3582000, 0x55c44c4000, 0x82f16c8000, 0xb444e0000] : List Nat).getD i 0
      (bv < 1 <<< 40) &&
      allPow2 3 0 (fun r => (!synBit100 bv 1 r) && (!synBit100 bv 34 r) && (!synBit100 bv 37 r)) &&
      (List.range 17).all (fun j =>
        bv.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat).getD j 0) == (i == j))) &&
    (0x165bcc0000 < 1 <<< 40) &&
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17]).all (fun fc => !(0x165bcc0000 : Nat).testBit fc) &&
    allPow2 3 0 (fun r =>
      (tr2 (mulFast 1 (evalQrest 0x165bcc0000 (mu85 (pt8 1 r)) ^^^ mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) == false) && (tr2 (mulFast 34 (evalQrest 0x165bcc0000 (mu85 (pt8 34 r)) ^^^ mulFast 214 (powFast (mu85 (pt8 34 r)) 72))) == false) && (tr2 (mulFast 37 (evalQrest 0x165bcc0000 (mu85 (pt8 37 r)) ^^^ mulFast 214 (powFast (mu85 (pt8 37 r)) 72))) == false))) = true := by
  decide

private theorem rref_complete_T1 (q : Nat) (hq : q < 1 <<< 40)
    (h1 : wtH_q40_900 q 1 = 0) (h2 : wtH_q40_900 q 34 = 0) (h3 : wtH_q40_900 q 37 = 0) :
    (∃ idx, idx < 65536 ∧ q = evalSliceQ_2 idx) ∨ (∃ idx, idx < 65536 ∧ q = evalSliceQ_3 idx) := by
  let idx12 := extractFreeIdx FREE_INNER_T1 q 0
  let outer := extractFreeIdx FREE_OUTER_REV_T1 q 0
  have hidx12_lt : idx12 < 4096 := by simpa [idx12, FREE_INNER_T1] using extractFreeIdx_lt FREE_INNER_T1 q 0 (by decide)
  have houter_lt : outer < 32 := by simpa [outer, FREE_OUTER_REV_T1] using extractFreeIdx_lt FREE_OUTER_REV_T1 q 0 (by decide)
  let baseQ := evalListXor B_OUTER_2.reverse outer 0x165bcc0000
  let qCand := evalListXor B_INNER_2 idx12 baseQ
  -- Check `q = qCand` via `diff = q ^^^ qCand = 0`!
  have hb_ok := basis_cert_ok_T1
  simp only [Bool.and_eq_true] at hb_ok
  have hbv_props : ∀ i, i < 17 →
      let bv := ([0xdf9c0c0001, 0x9cbdf80002, 0x5119d40004, 0x4fc1940008, 0x4d46cc0010, 0xe2bcf40020, 0x145d910040, 0x1e2afd0080, 0x94aebc0100, 0xd2de150200, 0x381110400, 0xdea7310800, 0xdc18dd1000, 0x69f3582000, 0x55c44c4000, 0x82f16c8000, 0xb444e0000] : List Nat).getD i 0
      (bv < 1 <<< 40) ∧
      (∀ r, r < 8 → synBit100 bv 1 r = false ∧ synBit100 bv 34 r = false ∧ synBit100 bv 37 r = false) ∧
      (∀ j, j < 17 → bv.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat).getD j 0) = (i == j)) := by
    intro i hi
    have hmem : i ∈ List.range 17 := List.mem_range.mpr hi
    have hri := List.all_eq_true.mp hb_ok.1.1.1 i hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hri
    refine ⟨hri.1.1, fun r hr => ?_, fun j hj => ?_⟩
    · have hrr := allPow2_spec 3 0 _ hri.1.2 r (Nat.zero_le _) (by omega)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrr
      exact ⟨hrr.1.1, hrr.1.2, hrr.2⟩
    · have hrj := List.all_eq_true.mp hri.2 j (List.mem_range.mpr hj)
      exact beq_iff_eq.mp hrj
  have hxor_lt40 : ∀ a b, a < 1 <<< 40 → b < 1 <<< 40 → a ^^^ b < 1 <<< 40 := fun a b ha hb => by
    have hmod : (a ^^^ b) % 2 ^ 40 = a ^^^ b := by
      apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_mod_two_pow]
      by_cases hk : k < 40; · simp [hk]
      · have hle : 2 ^ 40 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have ha' : a < 2 ^ 40 := by simpa [Nat.shiftLeft_eq] using ha
        have hb' : b < 2 ^ 40 := by simpa [Nat.shiftLeft_eq] using hb
        simp [hk, Nat.testBit_xor, Nat.testBit_lt_two_pow (by omega : a < 2 ^ k), Nat.testBit_lt_two_pow (by omega : b < 2 ^ k)]
    rw [show (1 <<< 40 : Nat) = 2 ^ 40 from by simp [Nat.shiftLeft_eq], ← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos 40)
  have hlist_lt40 : ∀ (ls : List Nat) (x acc : Nat), (∀ v ∈ ls, v < 1 <<< 40) → acc < 1 <<< 40 → evalListXor ls x acc < 1 <<< 40 := by
    intro ls; induction ls with
    | nil => intro _ acc _ hacc; exact hacc
    | cons v vs ih =>
      intro x acc hall hacc; dsimp only [evalListXor]; split
      · exact ih x _ (fun u hu => hall u (List.Mem.tail _ hu)) (hxor_lt40 acc v hacc (hall v (List.Mem.head _)))
      · exact ih x acc (fun u hu => hall u (List.Mem.tail _ hu)) hacc
  have hlist_syn0 : ∀ (ls : List Nat) (x acc : Nat),
      (∀ v ∈ ls, ∀ r, r < 8 → synBit100 v 1 r = false ∧ synBit100 v 34 r = false ∧ synBit100 v 37 r = false) →
      ∀ r, r < 8 →
        synBit100 (evalListXor ls x acc) 1 r = synBit100 acc 1 r ∧
        synBit100 (evalListXor ls x acc) 34 r = synBit100 acc 34 r ∧
        synBit100 (evalListXor ls x acc) 37 r = synBit100 acc 37 r := by
    intro ls; induction ls with
    | nil => intro _ _ _ _ _; exact ⟨rfl, rfl, rfl⟩
    | cons v vs ih =>
      intro x acc hall r hr; dsimp only [evalListXor]; split
      · have h1' := ih x (acc ^^^ v) (fun u hu => hall u (List.Mem.tail _ hu)) r hr
        have hv := hall v (List.Mem.head _) r hr
        rw [synBit100_xor acc v 1 r (by omega), synBit100_xor acc v 34 r (by omega), synBit100_xor acc v 37 r (by omega),
            hv.1, hv.2.1, hv.2.2] at h1'
        simpa using h1'
      · exact ih x acc (fun u hu => hall u (List.Mem.tail _ hu)) r hr
  have hmem_B_inner : ∀ v ∈ B_INNER_2, ∃ i, i < 12 ∧ v = ([0xdf9c0c0001, 0x9cbdf80002, 0x5119d40004, 0x4fc1940008, 0x4d46cc0010, 0xe2bcf40020, 0x145d910040, 0x1e2afd0080, 0x94aebc0100, 0xd2de150200, 0x381110400, 0xdea7310800, 0xdc18dd1000, 0x69f3582000, 0x55c44c4000, 0x82f16c8000, 0xb444e0000] : List Nat).getD i 0 := by
    intro v hv; simp only [B_INNER_2, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
    · exact ⟨5, by omega, rfl⟩
    · exact ⟨6, by omega, rfl⟩
    · exact ⟨7, by omega, rfl⟩
    · exact ⟨8, by omega, rfl⟩
    · exact ⟨9, by omega, rfl⟩
    · exact ⟨10, by omega, rfl⟩
    · exact ⟨11, by omega, rfl⟩
  have hmem_B_outer : ∀ v ∈ B_OUTER_2.reverse, ∃ i, 12 ≤ i ∧ i < 17 ∧ v = ([0xdf9c0c0001, 0x9cbdf80002, 0x5119d40004, 0x4fc1940008, 0x4d46cc0010, 0xe2bcf40020, 0x145d910040, 0x1e2afd0080, 0x94aebc0100, 0xd2de150200, 0x381110400, 0xdea7310800, 0xdc18dd1000, 0x69f3582000, 0x55c44c4000, 0x82f16c8000, 0xb444e0000] : List Nat).getD i 0 := by
    intro v hv; simp only [B_OUTER_2, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨16, by omega, by omega, rfl⟩
    · exact ⟨15, by omega, by omega, rfl⟩
    · exact ⟨14, by omega, by omega, rfl⟩
    · exact ⟨13, by omega, by omega, rfl⟩
    · exact ⟨12, by omega, by omega, rfl⟩
  have hp0_lt : 0x165bcc0000 < 1 <<< 40 := of_decide_eq_true hb_ok.1.1.2
  have hbaseQ_lt : baseQ < 1 <<< 40 := hlist_lt40 _ _ _ (fun v hv => by rcases hmem_B_outer v hv with ⟨i, _, hi, rfl⟩; exact (hbv_props i hi).1) hp0_lt
  have hqCand_lt : qCand < 1 <<< 40 := hlist_lt40 _ _ _ (fun v hv => by rcases hmem_B_inner v hv with ⟨i, hi, rfl⟩; exact (hbv_props i (by omega)).1) hbaseQ_lt
  let diff := q ^^^ qCand
  have hdiff_lt : diff < 1 <<< 40 := hxor_lt40 q qCand hq hqCand_lt
  -- 1. `diff` has all 24 syndrome bits `synBit100 diff t_m r = false`!
  have hsyn_q_eq : ∀ b, (b = 1 ∨ b = 34 ∨ b = 37) → wtH_q40_900 q b = 0 → ∀ r, r < 8 →
      synBit100 diff b r = false := by
    intro b hb hwb r hr
    have hblt : b < 256 := by rcases hb with rfl | rfl | rfl <;> omega
    have hbnz : b ≠ 0 := by rcases hb with rfl | rfl | rfl <;> omega
    have hpt := all256_spec _ pts8_all_in_hyperplane b hblt
    simp only [beq_false_of_ne hbnz, Bool.false_or] at hpt
    have hptr := allPow2_spec 3 0 _ hpt r (Nat.zero_le _) (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hptr
    have hterm : (if isTr4Zero (mulFast (powFast b 64) (mu85 (pt8 b r))) && tr2 (mulFast b (evalQrest q (mu85 (pt8 b r)) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72))) then 1 else 0) = 0 := by
      have hzero : ∀ n (f : Nat → Nat), sumFin n f = 0 → ∀ k, k < n → f k = 0 := by
        intro n f h; induction n with
        | zero => intro _ hk; omega
        | succ n ih =>
          unfold sumFin at h; intro k hk
          by_cases hlt : k < n
          · exact ih (by omega) k hlt
          · have hkn : k = n := by omega
            subst hkn; omega
      exact hzero 85 _ hwb (pt8 b r) hptr.1
    rw [hptr.2, Bool.true_and] at hterm
    have hq_tr : tr2 (mulFast b (evalQrest q (mu85 (pt8 b r)) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72))) = false := by
      cases h' : tr2 (mulFast b (evalQrest q (mu85 (pt8 b r)) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72)))
      · rfl
      · rw [h'] at hterm; simp at hterm
    have hcand_syn := hlist_syn0 B_INNER_2 idx12 baseQ (fun v hv => by rcases hmem_B_inner v hv with ⟨i, hi, rfl⟩; exact (hbv_props i (by omega)).2.1) r hr
    have hbase_syn := hlist_syn0 B_OUTER_2.reverse outer 0x165bcc0000 (fun v hv => by rcases hmem_B_outer v hv with ⟨i, _, hi, rfl⟩; exact (hbv_props i hi).2.1) r hr
    have hp0_syn := allPow2_spec 3 0 _ hb_ok.2 r (Nat.zero_le _) (by omega)
    simp only [Bool.and_eq_true, beq_iff_eq] at hp0_syn
    dsimp only [diff]
    rw [synBit100_xor q qCand b r hblt]
    rcases hb with rfl | rfl | rfl
    · rw [hcand_syn.1, hbase_syn.1]
      have h72 : synBit100 q 1 r = tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest q (mu85 (pt8 1 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        rw [mulFast_xor_right 1 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hq_tr
        cases ha : tr2 (mulFast 1 (evalQrest q (mu85 (pt8 1 r)))) <;> cases hb : tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) <;> rw [ha, hb] at hq_tr <;> cases hq_tr <;> rfl
      have hp72 : synBit100 0x165bcc0000 1 r = tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest 0x165bcc0000 (mu85 (pt8 1 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        have hp1 := hp0_syn.1.1
        rw [mulFast_xor_right 1 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hp1
        cases ha : tr2 (mulFast 1 (evalQrest 0x165bcc0000 (mu85 (pt8 1 r)))) <;> cases hb : tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) <;> rw [ha, hb] at hp1 <;> cases hp1 <;> rfl
      rw [h72, hp72, Bool.xor_self]
    · rw [hcand_syn.2.1, hbase_syn.2.1]
      have h72 : synBit100 q 34 r = tr2 (mulFast 34 (mulFast 214 (powFast (mu85 (pt8 34 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest q (mu85 (pt8 34 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        rw [mulFast_xor_right 34 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hq_tr
        cases ha : tr2 (mulFast 34 (evalQrest q (mu85 (pt8 34 r)))) <;> cases hb : tr2 (mulFast 34 (mulFast 214 (powFast (mu85 (pt8 34 r)) 72))) <;> rw [ha, hb] at hq_tr <;> cases hq_tr <;> rfl
      have hp72 : synBit100 0x165bcc0000 34 r = tr2 (mulFast 34 (mulFast 214 (powFast (mu85 (pt8 34 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest 0x165bcc0000 (mu85 (pt8 34 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        have hp1 := hp0_syn.1.2
        rw [mulFast_xor_right 34 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hp1
        cases ha : tr2 (mulFast 34 (evalQrest 0x165bcc0000 (mu85 (pt8 34 r)))) <;> cases hb : tr2 (mulFast 34 (mulFast 214 (powFast (mu85 (pt8 34 r)) 72))) <;> rw [ha, hb] at hp1 <;> cases hp1 <;> rfl
      rw [h72, hp72, Bool.xor_self]
    · rw [hcand_syn.2.2, hbase_syn.2.2]
      have h72 : synBit100 q 37 r = tr2 (mulFast 37 (mulFast 214 (powFast (mu85 (pt8 37 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest q (mu85 (pt8 37 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        rw [mulFast_xor_right 37 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hq_tr
        cases ha : tr2 (mulFast 37 (evalQrest q (mu85 (pt8 37 r)))) <;> cases hb : tr2 (mulFast 37 (mulFast 214 (powFast (mu85 (pt8 37 r)) 72))) <;> rw [ha, hb] at hq_tr <;> cases hq_tr <;> rfl
      have hp72 : synBit100 0x165bcc0000 37 r = tr2 (mulFast 37 (mulFast 214 (powFast (mu85 (pt8 37 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest 0x165bcc0000 (mu85 (pt8 37 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        have hp1 := hp0_syn.2
        rw [mulFast_xor_right 37 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hp1
        cases ha : tr2 (mulFast 37 (evalQrest 0x165bcc0000 (mu85 (pt8 37 r)))) <;> cases hb : tr2 (mulFast 37 (mulFast 214 (powFast (mu85 (pt8 37 r)) 72))) <;> rw [ha, hb] at hp1 <;> cases hp1 <;> rfl
      rw [h72, hp72, Bool.xor_self]
  -- 2. `diff` is `false` on EVERY free column!
  have hdiff_free : ∀ j, j < 17 → diff.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat).getD j 0) = false := by
    intro j hj
    dsimp only [diff, qCand, baseQ]
    rw [Nat.testBit_xor, evalListXor_bit, evalListXor_bit]
    have hp0_fc : (0x165bcc0000 : Nat).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat).getD j 0) = false := by
      have hmem : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat).getD j 0 ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat) := by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have h := List.all_eq_true.mp hb_ok.1.2 _ hmem; simp only [Bool.not_eq_true'] at h; exact h
    rw [hp0_fc, Bool.false_xor]
    -- Compute `evalListXor B_INNER idx12 0` and `evalListXor B_OUTER.reverse outer 0` at free col `j`!
    have hev_unit : ∀ (ls : List Nat) (x bit : Nat),
        (∀ m, m < ls.length → (ls.getD m 0).testBit bit = false) → (evalListXor ls x 0).testBit bit = false := by
      intro ls; induction ls with
      | nil => intro _ _ _; simp [evalListXor]
      | cons v vs ih =>
        intro x bit hall; dsimp only [evalListXor]
        split
        · have hv0 : v.testBit bit = false := by simpa using hall 0 (by simp)
          rw [evalListXor_bit, Nat.zero_xor, hv0, Bool.false_xor]
          exact ih x bit (fun m hm => hall (m + 1) (by simp; omega))
        · exact ih x bit (fun m hm => hall (m + 1) (by simp; omega))
    have hev_pick : ∀ (ls : List Nat) (x bit pos : Nat), pos < ls.length →
        (ls.getD pos 0).testBit bit = true →
        (∀ m, m < ls.length → m ≠ pos → (ls.getD m 0).testBit bit = false) →
        (evalListXor ls x 0).testBit bit = x.testBit (ls.length - 1 - pos) := by
      intro ls; induction ls with
      | nil => intro _ _ _ hp _ _; simp at hp
      | cons v vs ih =>
        intro x bit pos hp htrue hother; dsimp only [evalListXor]
        cases pos with
        | zero =>
          simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero]
          simp only [List.getD_cons_zero] at htrue
          have hrest0 : (evalListXor vs x 0).testBit bit = false :=
            hev_unit vs x bit (fun m hm => hother (m + 1) (by simp; omega) (by omega))
          split
          · rename_i ht; rw [evalListXor_bit, Nat.zero_xor, htrue, hrest0, ht]; rfl
          · rename_i hf; rw [hrest0]
            cases hx : x.testBit vs.length
            · rfl
            · exact absurd hx hf
        | succ pos' =>
          have hsub : (v :: vs).length - 1 - (pos' + 1) = vs.length - 1 - pos' := by simp; omega
          rw [hsub]
          have hv0 : v.testBit bit = false := hother 0 (by simp) (by omega)
          split
          · rw [evalListXor_bit, Nat.zero_xor, hv0, Bool.false_xor]
            exact ih x bit pos' (by simp at hp; omega) htrue (fun m hm hne => hother (m + 1) (by simp; omega) (by omega))
          · exact ih x bit pos' (by simp at hp; omega) htrue (fun m hm hne => hother (m + 1) (by simp; omega) (by omega))
    by_cases hj12 : j < 12
    · have hout0 : (evalListXor B_OUTER_2.reverse outer 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat).getD j 0) = false := by
        apply hev_unit; intro m hm
        have hmem_m : B_OUTER_2.reverse.getD m 0 ∈ B_OUTER_2.reverse := by
          have hm_lt : m < 5 := by simp [B_OUTER_2] at hm; exact hm
          rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
        rcases hmem_B_outer _ hmem_m with ⟨i, hi12, hid, heq⟩
        rw [heq, (hbv_props i hid).2.2 j hj]; exact beq_false_of_ne (by omega)
      have hin : (evalListXor B_INNER_2 idx12 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat).getD j 0) = q.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat).getD j 0) := by
        have h1 := hev_pick B_INNER_2 idx12 (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat).getD j 0) j (by simp [B_INNER_2]; omega)
          (by have hget : B_INNER_2.getD j 0 = ([0xdf9c0c0001, 0x9cbdf80002, 0x5119d40004, 0x4fc1940008, 0x4d46cc0010, 0xe2bcf40020, 0x145d910040, 0x1e2afd0080, 0x94aebc0100, 0xd2de150200, 0x381110400, 0xdea7310800, 0xdc18dd1000, 0x69f3582000, 0x55c44c4000, 0x82f16c8000, 0xb444e0000] : List Nat).getD j 0 := by rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
              rw [hget, (hbv_props j hj).2.2 j hj]; exact beq_self_eq_true j)
          (fun m hm hne => by
            have hm12 : m < 12 := by simp [B_INNER_2] at hm; exact hm
            have hget : B_INNER_2.getD m 0 = ([0xdf9c0c0001, 0x9cbdf80002, 0x5119d40004, 0x4fc1940008, 0x4d46cc0010, 0xe2bcf40020, 0x145d910040, 0x1e2afd0080, 0x94aebc0100, 0xd2de150200, 0x381110400, 0xdea7310800, 0xdc18dd1000, 0x69f3582000, 0x55c44c4000, 0x82f16c8000, 0xb444e0000] : List Nat).getD m 0 := by rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            rw [hget, (hbv_props m (by omega)).2.2 j hj]; exact beq_false_of_ne hne)
        have h2 := extractFreeIdx_testBit FREE_INNER_T1 q j (by simp [FREE_INNER_T1]; omega)
        have hfc_eq : FREE_INNER_T1.getD j 0 = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat).getD j 0 := by rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        have hlen1 : B_INNER_2.length = 12 := rfl; have hlen2 : FREE_INNER_T1.length = 12 := rfl
        rw [hlen1] at h1; rw [hlen2] at h2
        rw [h1]; dsimp only [idx12]; rw [← hfc_eq]; exact h2
      rw [hout0, hin, Bool.false_xor, Bool.xor_self]
    · have hin0 : (evalListXor B_INNER_2 idx12 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat).getD j 0) = false := by
        apply hev_unit; intro m hm
        have hm12 : m < 12 := by simp [B_INNER_2] at hm; exact hm
        have hget : B_INNER_2.getD m 0 = ([0xdf9c0c0001, 0x9cbdf80002, 0x5119d40004, 0x4fc1940008, 0x4d46cc0010, 0xe2bcf40020, 0x145d910040, 0x1e2afd0080, 0x94aebc0100, 0xd2de150200, 0x381110400, 0xdea7310800, 0xdc18dd1000, 0x69f3582000, 0x55c44c4000, 0x82f16c8000, 0xb444e0000] : List Nat).getD m 0 := by rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hget, (hbv_props m (by omega)).2.2 j hj]; exact beq_false_of_ne (by omega)
      let pos := 16 - j
      have hpos_lt : pos < 5 := by omega
      have hout : (evalListXor B_OUTER_2.reverse outer 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat).getD j 0) = q.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat).getD j 0) := by
        have h1 := hev_pick B_OUTER_2.reverse outer (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat).getD j 0) pos (by simp [B_OUTER_2]; omega)
          (by have hget : B_OUTER_2.reverse.getD pos 0 = ([0xdf9c0c0001, 0x9cbdf80002, 0x5119d40004, 0x4fc1940008, 0x4d46cc0010, 0xe2bcf40020, 0x145d910040, 0x1e2afd0080, 0x94aebc0100, 0xd2de150200, 0x381110400, 0xdea7310800, 0xdc18dd1000, 0x69f3582000, 0x55c44c4000, 0x82f16c8000, 0xb444e0000] : List Nat).getD j 0 := by
                dsimp only [pos]; rcases (show j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl
              rw [hget, (hbv_props j hj).2.2 j hj]; exact beq_self_eq_true j)
          (fun m hm hne => by
            have hm_lt : m < 5 := by simp [B_OUTER_2] at hm; exact hm
            have hget : B_OUTER_2.reverse.getD m 0 = ([0xdf9c0c0001, 0x9cbdf80002, 0x5119d40004, 0x4fc1940008, 0x4d46cc0010, 0xe2bcf40020, 0x145d910040, 0x1e2afd0080, 0x94aebc0100, 0xd2de150200, 0x381110400, 0xdea7310800, 0xdc18dd1000, 0x69f3582000, 0x55c44c4000, 0x82f16c8000, 0xb444e0000] : List Nat).getD (16 - m) 0 := by
              rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl
            rw [hget, (hbv_props (16 - m) (by omega)).2.2 j hj]; exact beq_false_of_ne (by omega))
        have h2 := extractFreeIdx_testBit FREE_OUTER_REV_T1 q pos (by simp [FREE_OUTER_REV_T1]; omega)
        have hfc_eq : FREE_OUTER_REV_T1.getD pos 0 = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat).getD j 0 := by
          dsimp only [pos]; rcases (show j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl
        have hlen1 : B_OUTER_2.reverse.length = 5 := rfl; have hlen2 : FREE_OUTER_REV_T1.length = 5 := rfl
        rw [hlen1] at h1; rw [hlen2] at h2
        rw [h1]; dsimp only [outer]; rw [← hfc_eq]; exact h2
      rw [hin0, hout, Bool.xor_false, Bool.xor_self]
  -- 3. `diff` is `false` on EVERY col < 40 (free cols by step 2, pivot cols by RREF cert)!
  have hdiff0 : diff = 0 := by
    have hcert := rref_cert_ok_T1
    simp only [Bool.and_eq_true] at hcert
    apply Nat.eq_of_testBit_eq; intro col
    rw [Nat.zero_testBit]
    by_cases h40 : col < 40
    · have hcov := allPow2_spec 6 0 _ hcert.2 col (Nat.zero_le _) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
      rcases hcov with (hge | hfree) | hpiv
      · omega
      · -- col is in free_cols!
        have hidx_f : ∃ j, j < 17 ∧ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat).getD j 0 = col := by
          have hmf := mem_of_contains ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat) col hfree
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmf
          rcases hmf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, by omega, rfl⟩
          · exact ⟨1, by omega, rfl⟩
          · exact ⟨2, by omega, rfl⟩
          · exact ⟨3, by omega, rfl⟩
          · exact ⟨4, by omega, rfl⟩
          · exact ⟨5, by omega, rfl⟩
          · exact ⟨6, by omega, rfl⟩
          · exact ⟨7, by omega, rfl⟩
          · exact ⟨8, by omega, rfl⟩
          · exact ⟨9, by omega, rfl⟩
          · exact ⟨10, by omega, rfl⟩
          · exact ⟨11, by omega, rfl⟩
          · exact ⟨12, by omega, rfl⟩
          · exact ⟨13, by omega, rfl⟩
          · exact ⟨14, by omega, rfl⟩
          · exact ⟨15, by omega, rfl⟩
          · exact ⟨16, by omega, rfl⟩
        rcases hidx_f with ⟨j, hj, rfl⟩
        exact hdiff_free j hj
      · simp only [List.any_eq_true, beq_iff_eq] at hpiv
        rcases hpiv with ⟨⟨p, pr, pm⟩, hmem, rfl⟩
        have hrow := List.all_eq_true.mp hcert.1.1 (p, pr, pm) hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
        have hdot := xorSyn24_eq_bitDot40 1 34 37 pm pr diff (by omega) (by omega) (by omega) hdiff_lt (fun c hc => by
          have hc' := allPow2_spec 6 0 _ hcert.1.2 c (Nat.zero_le _) (by omega)
          simp only [Bool.or_eq_true, decide_eq_true_eq, strict_eq] at hc'
          rcases hc' with hge | hok; · omega
          have he := beq_iff_eq.mp (List.all_eq_true.mp hok (p, pr, pm) hmem)
          rwa [bitDot24_packSyn24] at he)
        have hsyn0 := xorSyn24_eq_false_of_all_false 1 34 37 pm diff
          (hsyn_q_eq 1 (Or.inl rfl) h1) (hsyn_q_eq 34 (Or.inr (Or.inl rfl)) h2) (hsyn_q_eq 37 (Or.inr (Or.inr rfl)) h3)
        have hsingle := bitDot40_single_pivot pr diff p hrow.1.1 hrow.1.2 (fun c hc hne hprc => by
          have hc' := allPow2_spec 6 0 _ hrow.2 c (Nat.zero_le _) (by omega)
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hc'
          rcases hc' with ((hge | heq) | hpr0) | hfree
          · omega
          · exact absurd heq hne
          · rw [hpr0] at hprc; cases hprc
          · have hidx_f : ∃ j, j < 17 ∧ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat).getD j 0 = c := by
              have hmf := mem_of_contains ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] : List Nat) c hfree
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmf
              rcases hmf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, by omega, rfl⟩
              · exact ⟨1, by omega, rfl⟩
              · exact ⟨2, by omega, rfl⟩
              · exact ⟨3, by omega, rfl⟩
              · exact ⟨4, by omega, rfl⟩
              · exact ⟨5, by omega, rfl⟩
              · exact ⟨6, by omega, rfl⟩
              · exact ⟨7, by omega, rfl⟩
              · exact ⟨8, by omega, rfl⟩
              · exact ⟨9, by omega, rfl⟩
              · exact ⟨10, by omega, rfl⟩
              · exact ⟨11, by omega, rfl⟩
              · exact ⟨12, by omega, rfl⟩
              · exact ⟨13, by omega, rfl⟩
              · exact ⟨14, by omega, rfl⟩
              · exact ⟨15, by omega, rfl⟩
              · exact ⟨16, by omega, rfl⟩
            rcases hidx_f with ⟨j, hj, rfl⟩; exact hdiff_free j hj)
        rw [hsingle] at hdot; rw [← hdot, hsyn0]
    · exact Nat.testBit_lt_two_pow (by
        have h1 : diff < 2 ^ 40 := by simpa [Nat.shiftLeft_eq] using hdiff_lt
        have h2 : 2 ^ 40 ≤ 2 ^ col := Nat.pow_le_pow_right (by omega) (by omega); omega)
  have hq_eq : q = qCand := by
    calc q = q ^^^ (qCand ^^^ qCand) := by rw [Nat.xor_self, Nat.xor_zero]
      _ = (q ^^^ qCand) ^^^ qCand := by rw [Nat.xor_assoc]
      _ = qCand := by dsimp only [diff] at hdiff0; rw [hdiff0, Nat.zero_xor]
  -- Split on bit 4 of `outer` (`outer < 16` -> Slice 2, `outer >= 16` -> Slice 3)!
  have hidx_parts : ∀ hi lo, hi < 16 → lo < 4096 → ((hi <<< 12) ||| lo) < 65536 ∧ (((hi <<< 12) ||| lo) >>> 12 = hi) ∧ (((hi <<< 12) ||| lo) &&& 0xfff = lo) := by
    intro hi lo hhi hlo
    refine ⟨?_, ?_, ?_⟩
    · have hmod : ((hi <<< 12) ||| lo) % 2 ^ 16 = (hi <<< 12) ||| lo := by
        apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_mod_two_pow]
        by_cases hk : k < 16; · simp [hk]
        · have hle16 : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          have hhi_lt : hi <<< 12 < 2 ^ 16 := by rw [Nat.shiftLeft_eq]; omega
          simp [hk, Nat.testBit_or, Nat.testBit_lt_two_pow (by omega : hi <<< 12 < 2 ^ k), Nat.testBit_lt_two_pow (by omega : lo < 2 ^ k)]
      rw [show (65536 : Nat) = 2 ^ 16 from rfl, ← hmod]; exact Nat.mod_lt _ (by decide)
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, show 12 ≤ 12 + k by omega, decide_true, Bool.true_and, show 12 + k - 12 = k by omega]
      have hlf : lo.testBit (12 + k) = false := Nat.testBit_lt_two_pow (by have : 4096 ≤ 2 ^ (12 + k) := Nat.le_trans (by decide : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by omega) (by omega)); omega)
      simp [hlf]
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hk : k < 12
      · have hff : (0xfff : Nat).testBit k = true := by rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
        simp [show ¬(12 ≤ k) by omega, hff]
      · have hff : (0xfff : Nat).testBit k = false := by rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
        have hlf : lo.testBit k = false := Nat.testBit_lt_two_pow (by have : 4096 ≤ 2 ^ k := Nat.le_trans (by decide : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by omega) (by omega)); omega)
        simp [hff, hlf]
  by_cases hhalf : outer < 16
  · left; refine ⟨(outer <<< 12) ||| idx12, (hidx_parts outer idx12 hhalf hidx12_lt).1, ?_⟩
    unfold evalSliceQ_2; dsimp only
    rw [(hidx_parts outer idx12 hhalf hidx12_lt).2.1, (hidx_parts outer idx12 hhalf hidx12_lt).2.2, Nat.zero_shiftLeft, Nat.zero_or]
    exact hq_eq
  · right
    have hhi_lt : outer - 16 < 16 := by omega
    have hor16 : (1 <<< 4) ||| (outer - 16) = outer := by
      have hd : allPow2 5 0 (fun o => (o < 16) || (((1 <<< 4) ||| (o - 16)) == o)) = true := by decide
      have h := allPow2_spec 5 0 _ hd outer (Nat.zero_le _) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with hlt | heq
      · omega
      · exact heq
    refine ⟨((outer - 16) <<< 12) ||| idx12, (hidx_parts (outer - 16) idx12 hhi_lt hidx12_lt).1, ?_⟩
    unfold evalSliceQ_3; dsimp only
    rw [(hidx_parts (outer - 16) idx12 hhi_lt hidx12_lt).2.1, (hidx_parts (outer - 16) idx12 hhi_lt hidx12_lt).2.2, hor16]
    exact hq_eq

def FREE_INNER_T2 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13]
def FREE_OUTER_REV_T2 : List Nat := [17, 16, 15, 14]
def RREF_T2 : List (Nat × Nat × Nat) := [
  (11, 0xf2c, 0x4b690b),
  (12, 0x12e2, 0x478757),
  (18, 0x4c3f6, 0x5380f1),
  (19, 0xb60f6, 0xb4cad3),
  (20, 0x12a028, 0x1cdbfa),
  (21, 0x20a5be, 0xf5bd11),
  (22, 0x43a741, 0x284fc9),
  (23, 0x82e5c4, 0x7eb45d),
  (24, 0x1008118, 0xfd5a00),
  (25, 0x200073b, 0x9929a4),
  (26, 0x4018604, 0x5c8d70),
  (27, 0x802825d, 0x4aac55),
  (28, 0x1002e1ee, 0x6aba6a),
  (29, 0x200085be, 0xf5bde9),
  (30, 0x4001871d, 0xdffa62),
  (31, 0x80010756, 0x41aa32),
  (32, 0x1000165a6, 0x389868),
  (33, 0x200034171, 0x3d023b),
  (34, 0x400036682, 0xeaa16a),
  (35, 0x80001a077, 0x8b27ab),
  (36, 0x100001c0d4, 0x52b62d),
  (37, 0x2000002020, 0x1c),
  (38, 0x40000086f6, 0xe7a45d),
  (39, 0x80000284e9, 0xc4f91b),
]
private theorem rref_cert_ok_T2 :
    (RREF_T2.all (fun e =>
      let p := e.1; let pr := e.2.1
      (p < 40) && pr.testBit p &&
      allPow2 6 0 (fun col => (col >= 40) || (col == p) || (!pr.testBit col) || ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17].contains col))) &&
    allPow2 6 0 (fun col => (col >= 40) ||
      strict (packSyn24 1 2 5 (1 <<< col)) fun sv =>
      RREF_T2.all (fun e => bitDot24 e.2.2 sv == e.2.1.testBit col)) &&
    allPow2 6 0 (fun col => (col >= 40) || ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17].contains col) || RREF_T2.any (fun e => e.1 == col))) = true := by
  decide

private theorem basis_cert_ok_T2 :
    ((List.range 16).all (fun i =>
      let bv := ([0x8a4a400001, 0x4db22c1002, 0x59fcac0804, 0x807b300808, 0x5aeb2c0010, 0xeb323c1820, 0xda98cc1040, 0xd530ac1080, 0x3f3e40900, 0x44ce441a00, 0xc5e6e00c00, 0x2d10f82000, 0x17108c4000, 0xd87df48000, 0x1fc4490000, 0x8618da0000] : List Nat).getD i 0
      (bv < 1 <<< 40) &&
      allPow2 3 0 (fun r => (!synBit100 bv 1 r) && (!synBit100 bv 2 r) && (!synBit100 bv 5 r)) &&
      (List.range 16).all (fun j =>
        bv.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat).getD j 0) == (i == j))) &&
    (0x5abe681000 < 1 <<< 40) &&
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17]).all (fun fc => !(0x5abe681000 : Nat).testBit fc) &&
    allPow2 3 0 (fun r =>
      (tr2 (mulFast 1 (evalQrest 0x5abe681000 (mu85 (pt8 1 r)) ^^^ mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) == false) && (tr2 (mulFast 2 (evalQrest 0x5abe681000 (mu85 (pt8 2 r)) ^^^ mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) == false) && (tr2 (mulFast 5 (evalQrest 0x5abe681000 (mu85 (pt8 5 r)) ^^^ mulFast 214 (powFast (mu85 (pt8 5 r)) 72))) == false))) = true := by
  decide

private theorem rref_complete_T2 (q : Nat) (hq : q < 1 <<< 40)
    (h1 : wtH_q40_900 q 1 = 0) (h2 : wtH_q40_900 q 2 = 0) (h3 : wtH_q40_900 q 5 = 0) :
    ∃ idx, idx < 65536 ∧ q = evalSliceQ_4 idx := by
  let idx12 := extractFreeIdx FREE_INNER_T2 q 0
  let outer := extractFreeIdx FREE_OUTER_REV_T2 q 0
  have hidx12_lt : idx12 < 4096 := by simpa [idx12, FREE_INNER_T2] using extractFreeIdx_lt FREE_INNER_T2 q 0 (by decide)
  have houter_lt : outer < 16 := by simpa [outer, FREE_OUTER_REV_T2] using extractFreeIdx_lt FREE_OUTER_REV_T2 q 0 (by decide)
  let baseQ := evalListXor B_OUTER_4.reverse outer 0x5abe681000
  let qCand := evalListXor B_INNER_4 idx12 baseQ
  -- Check `q = qCand` via `diff = q ^^^ qCand = 0`!
  have hb_ok := basis_cert_ok_T2
  simp only [Bool.and_eq_true] at hb_ok
  have hbv_props : ∀ i, i < 16 →
      let bv := ([0x8a4a400001, 0x4db22c1002, 0x59fcac0804, 0x807b300808, 0x5aeb2c0010, 0xeb323c1820, 0xda98cc1040, 0xd530ac1080, 0x3f3e40900, 0x44ce441a00, 0xc5e6e00c00, 0x2d10f82000, 0x17108c4000, 0xd87df48000, 0x1fc4490000, 0x8618da0000] : List Nat).getD i 0
      (bv < 1 <<< 40) ∧
      (∀ r, r < 8 → synBit100 bv 1 r = false ∧ synBit100 bv 2 r = false ∧ synBit100 bv 5 r = false) ∧
      (∀ j, j < 16 → bv.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat).getD j 0) = (i == j)) := by
    intro i hi
    have hmem : i ∈ List.range 16 := List.mem_range.mpr hi
    have hri := List.all_eq_true.mp hb_ok.1.1.1 i hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hri
    refine ⟨hri.1.1, fun r hr => ?_, fun j hj => ?_⟩
    · have hrr := allPow2_spec 3 0 _ hri.1.2 r (Nat.zero_le _) (by omega)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrr
      exact ⟨hrr.1.1, hrr.1.2, hrr.2⟩
    · have hrj := List.all_eq_true.mp hri.2 j (List.mem_range.mpr hj)
      exact beq_iff_eq.mp hrj
  have hxor_lt40 : ∀ a b, a < 1 <<< 40 → b < 1 <<< 40 → a ^^^ b < 1 <<< 40 := fun a b ha hb => by
    have hmod : (a ^^^ b) % 2 ^ 40 = a ^^^ b := by
      apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_mod_two_pow]
      by_cases hk : k < 40; · simp [hk]
      · have hle : 2 ^ 40 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have ha' : a < 2 ^ 40 := by simpa [Nat.shiftLeft_eq] using ha
        have hb' : b < 2 ^ 40 := by simpa [Nat.shiftLeft_eq] using hb
        simp [hk, Nat.testBit_xor, Nat.testBit_lt_two_pow (by omega : a < 2 ^ k), Nat.testBit_lt_two_pow (by omega : b < 2 ^ k)]
    rw [show (1 <<< 40 : Nat) = 2 ^ 40 from by simp [Nat.shiftLeft_eq], ← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos 40)
  have hlist_lt40 : ∀ (ls : List Nat) (x acc : Nat), (∀ v ∈ ls, v < 1 <<< 40) → acc < 1 <<< 40 → evalListXor ls x acc < 1 <<< 40 := by
    intro ls; induction ls with
    | nil => intro _ acc _ hacc; exact hacc
    | cons v vs ih =>
      intro x acc hall hacc; dsimp only [evalListXor]; split
      · exact ih x _ (fun u hu => hall u (List.Mem.tail _ hu)) (hxor_lt40 acc v hacc (hall v (List.Mem.head _)))
      · exact ih x acc (fun u hu => hall u (List.Mem.tail _ hu)) hacc
  have hlist_syn0 : ∀ (ls : List Nat) (x acc : Nat),
      (∀ v ∈ ls, ∀ r, r < 8 → synBit100 v 1 r = false ∧ synBit100 v 2 r = false ∧ synBit100 v 5 r = false) →
      ∀ r, r < 8 →
        synBit100 (evalListXor ls x acc) 1 r = synBit100 acc 1 r ∧
        synBit100 (evalListXor ls x acc) 2 r = synBit100 acc 2 r ∧
        synBit100 (evalListXor ls x acc) 5 r = synBit100 acc 5 r := by
    intro ls; induction ls with
    | nil => intro _ _ _ _ _; exact ⟨rfl, rfl, rfl⟩
    | cons v vs ih =>
      intro x acc hall r hr; dsimp only [evalListXor]; split
      · have h1' := ih x (acc ^^^ v) (fun u hu => hall u (List.Mem.tail _ hu)) r hr
        have hv := hall v (List.Mem.head _) r hr
        rw [synBit100_xor acc v 1 r (by omega), synBit100_xor acc v 2 r (by omega), synBit100_xor acc v 5 r (by omega),
            hv.1, hv.2.1, hv.2.2] at h1'
        simpa using h1'
      · exact ih x acc (fun u hu => hall u (List.Mem.tail _ hu)) r hr
  have hmem_B_inner : ∀ v ∈ B_INNER_4, ∃ i, i < 12 ∧ v = ([0x8a4a400001, 0x4db22c1002, 0x59fcac0804, 0x807b300808, 0x5aeb2c0010, 0xeb323c1820, 0xda98cc1040, 0xd530ac1080, 0x3f3e40900, 0x44ce441a00, 0xc5e6e00c00, 0x2d10f82000, 0x17108c4000, 0xd87df48000, 0x1fc4490000, 0x8618da0000] : List Nat).getD i 0 := by
    intro v hv; simp only [B_INNER_4, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
    · exact ⟨5, by omega, rfl⟩
    · exact ⟨6, by omega, rfl⟩
    · exact ⟨7, by omega, rfl⟩
    · exact ⟨8, by omega, rfl⟩
    · exact ⟨9, by omega, rfl⟩
    · exact ⟨10, by omega, rfl⟩
    · exact ⟨11, by omega, rfl⟩
  have hmem_B_outer : ∀ v ∈ B_OUTER_4.reverse, ∃ i, 12 ≤ i ∧ i < 16 ∧ v = ([0x8a4a400001, 0x4db22c1002, 0x59fcac0804, 0x807b300808, 0x5aeb2c0010, 0xeb323c1820, 0xda98cc1040, 0xd530ac1080, 0x3f3e40900, 0x44ce441a00, 0xc5e6e00c00, 0x2d10f82000, 0x17108c4000, 0xd87df48000, 0x1fc4490000, 0x8618da0000] : List Nat).getD i 0 := by
    intro v hv; simp only [B_OUTER_4, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨15, by omega, by omega, rfl⟩
    · exact ⟨14, by omega, by omega, rfl⟩
    · exact ⟨13, by omega, by omega, rfl⟩
    · exact ⟨12, by omega, by omega, rfl⟩
  have hp0_lt : 0x5abe681000 < 1 <<< 40 := of_decide_eq_true hb_ok.1.1.2
  have hbaseQ_lt : baseQ < 1 <<< 40 := hlist_lt40 _ _ _ (fun v hv => by rcases hmem_B_outer v hv with ⟨i, _, hi, rfl⟩; exact (hbv_props i hi).1) hp0_lt
  have hqCand_lt : qCand < 1 <<< 40 := hlist_lt40 _ _ _ (fun v hv => by rcases hmem_B_inner v hv with ⟨i, hi, rfl⟩; exact (hbv_props i (by omega)).1) hbaseQ_lt
  let diff := q ^^^ qCand
  have hdiff_lt : diff < 1 <<< 40 := hxor_lt40 q qCand hq hqCand_lt
  -- 1. `diff` has all 24 syndrome bits `synBit100 diff t_m r = false`!
  have hsyn_q_eq : ∀ b, (b = 1 ∨ b = 2 ∨ b = 5) → wtH_q40_900 q b = 0 → ∀ r, r < 8 →
      synBit100 diff b r = false := by
    intro b hb hwb r hr
    have hblt : b < 256 := by rcases hb with rfl | rfl | rfl <;> omega
    have hbnz : b ≠ 0 := by rcases hb with rfl | rfl | rfl <;> omega
    have hpt := all256_spec _ pts8_all_in_hyperplane b hblt
    simp only [beq_false_of_ne hbnz, Bool.false_or] at hpt
    have hptr := allPow2_spec 3 0 _ hpt r (Nat.zero_le _) (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hptr
    have hterm : (if isTr4Zero (mulFast (powFast b 64) (mu85 (pt8 b r))) && tr2 (mulFast b (evalQrest q (mu85 (pt8 b r)) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72))) then 1 else 0) = 0 := by
      have hzero : ∀ n (f : Nat → Nat), sumFin n f = 0 → ∀ k, k < n → f k = 0 := by
        intro n f h; induction n with
        | zero => intro _ hk; omega
        | succ n ih =>
          unfold sumFin at h; intro k hk
          by_cases hlt : k < n
          · exact ih (by omega) k hlt
          · have hkn : k = n := by omega
            subst hkn; omega
      exact hzero 85 _ hwb (pt8 b r) hptr.1
    rw [hptr.2, Bool.true_and] at hterm
    have hq_tr : tr2 (mulFast b (evalQrest q (mu85 (pt8 b r)) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72))) = false := by
      cases h' : tr2 (mulFast b (evalQrest q (mu85 (pt8 b r)) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72)))
      · rfl
      · rw [h'] at hterm; simp at hterm
    have hcand_syn := hlist_syn0 B_INNER_4 idx12 baseQ (fun v hv => by rcases hmem_B_inner v hv with ⟨i, hi, rfl⟩; exact (hbv_props i (by omega)).2.1) r hr
    have hbase_syn := hlist_syn0 B_OUTER_4.reverse outer 0x5abe681000 (fun v hv => by rcases hmem_B_outer v hv with ⟨i, _, hi, rfl⟩; exact (hbv_props i hi).2.1) r hr
    have hp0_syn := allPow2_spec 3 0 _ hb_ok.2 r (Nat.zero_le _) (by omega)
    simp only [Bool.and_eq_true, beq_iff_eq] at hp0_syn
    dsimp only [diff]
    rw [synBit100_xor q qCand b r hblt]
    rcases hb with rfl | rfl | rfl
    · rw [hcand_syn.1, hbase_syn.1]
      have h72 : synBit100 q 1 r = tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest q (mu85 (pt8 1 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        rw [mulFast_xor_right 1 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hq_tr
        cases ha : tr2 (mulFast 1 (evalQrest q (mu85 (pt8 1 r)))) <;> cases hb : tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) <;> rw [ha, hb] at hq_tr <;> cases hq_tr <;> rfl
      have hp72 : synBit100 0x5abe681000 1 r = tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest 0x5abe681000 (mu85 (pt8 1 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        have hp1 := hp0_syn.1.1
        rw [mulFast_xor_right 1 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hp1
        cases ha : tr2 (mulFast 1 (evalQrest 0x5abe681000 (mu85 (pt8 1 r)))) <;> cases hb : tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) <;> rw [ha, hb] at hp1 <;> cases hp1 <;> rfl
      rw [h72, hp72, Bool.xor_self]
    · rw [hcand_syn.2.1, hbase_syn.2.1]
      have h72 : synBit100 q 2 r = tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest q (mu85 (pt8 2 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        rw [mulFast_xor_right 2 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hq_tr
        cases ha : tr2 (mulFast 2 (evalQrest q (mu85 (pt8 2 r)))) <;> cases hb : tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) <;> rw [ha, hb] at hq_tr <;> cases hq_tr <;> rfl
      have hp72 : synBit100 0x5abe681000 2 r = tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest 0x5abe681000 (mu85 (pt8 2 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        have hp1 := hp0_syn.1.2
        rw [mulFast_xor_right 2 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hp1
        cases ha : tr2 (mulFast 2 (evalQrest 0x5abe681000 (mu85 (pt8 2 r)))) <;> cases hb : tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) <;> rw [ha, hb] at hp1 <;> cases hp1 <;> rfl
      rw [h72, hp72, Bool.xor_self]
    · rw [hcand_syn.2.2, hbase_syn.2.2]
      have h72 : synBit100 q 5 r = tr2 (mulFast 5 (mulFast 214 (powFast (mu85 (pt8 5 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest q (mu85 (pt8 5 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        rw [mulFast_xor_right 5 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hq_tr
        cases ha : tr2 (mulFast 5 (evalQrest q (mu85 (pt8 5 r)))) <;> cases hb : tr2 (mulFast 5 (mulFast 214 (powFast (mu85 (pt8 5 r)) 72))) <;> rw [ha, hb] at hq_tr <;> cases hq_tr <;> rfl
      have hp72 : synBit100 0x5abe681000 5 r = tr2 (mulFast 5 (mulFast 214 (powFast (mu85 (pt8 5 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest 0x5abe681000 (mu85 (pt8 5 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        have hp1 := hp0_syn.2
        rw [mulFast_xor_right 5 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hp1
        cases ha : tr2 (mulFast 5 (evalQrest 0x5abe681000 (mu85 (pt8 5 r)))) <;> cases hb : tr2 (mulFast 5 (mulFast 214 (powFast (mu85 (pt8 5 r)) 72))) <;> rw [ha, hb] at hp1 <;> cases hp1 <;> rfl
      rw [h72, hp72, Bool.xor_self]
  -- 2. `diff` is `false` on EVERY free column!
  have hdiff_free : ∀ j, j < 16 → diff.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat).getD j 0) = false := by
    intro j hj
    dsimp only [diff, qCand, baseQ]
    rw [Nat.testBit_xor, evalListXor_bit, evalListXor_bit]
    have hp0_fc : (0x5abe681000 : Nat).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat).getD j 0) = false := by
      have hmem : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat).getD j 0 ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat) := by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have h := List.all_eq_true.mp hb_ok.1.2 _ hmem; simp only [Bool.not_eq_true'] at h; exact h
    rw [hp0_fc, Bool.false_xor]
    -- Compute `evalListXor B_INNER idx12 0` and `evalListXor B_OUTER.reverse outer 0` at free col `j`!
    have hev_unit : ∀ (ls : List Nat) (x bit : Nat),
        (∀ m, m < ls.length → (ls.getD m 0).testBit bit = false) → (evalListXor ls x 0).testBit bit = false := by
      intro ls; induction ls with
      | nil => intro _ _ _; simp [evalListXor]
      | cons v vs ih =>
        intro x bit hall; dsimp only [evalListXor]
        split
        · have hv0 : v.testBit bit = false := by simpa using hall 0 (by simp)
          rw [evalListXor_bit, Nat.zero_xor, hv0, Bool.false_xor]
          exact ih x bit (fun m hm => hall (m + 1) (by simp; omega))
        · exact ih x bit (fun m hm => hall (m + 1) (by simp; omega))
    have hev_pick : ∀ (ls : List Nat) (x bit pos : Nat), pos < ls.length →
        (ls.getD pos 0).testBit bit = true →
        (∀ m, m < ls.length → m ≠ pos → (ls.getD m 0).testBit bit = false) →
        (evalListXor ls x 0).testBit bit = x.testBit (ls.length - 1 - pos) := by
      intro ls; induction ls with
      | nil => intro _ _ _ hp _ _; simp at hp
      | cons v vs ih =>
        intro x bit pos hp htrue hother; dsimp only [evalListXor]
        cases pos with
        | zero =>
          simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero]
          simp only [List.getD_cons_zero] at htrue
          have hrest0 : (evalListXor vs x 0).testBit bit = false :=
            hev_unit vs x bit (fun m hm => hother (m + 1) (by simp; omega) (by omega))
          split
          · rename_i ht; rw [evalListXor_bit, Nat.zero_xor, htrue, hrest0, ht]; rfl
          · rename_i hf; rw [hrest0]
            cases hx : x.testBit vs.length
            · rfl
            · exact absurd hx hf
        | succ pos' =>
          have hsub : (v :: vs).length - 1 - (pos' + 1) = vs.length - 1 - pos' := by simp; omega
          rw [hsub]
          have hv0 : v.testBit bit = false := hother 0 (by simp) (by omega)
          split
          · rw [evalListXor_bit, Nat.zero_xor, hv0, Bool.false_xor]
            exact ih x bit pos' (by simp at hp; omega) htrue (fun m hm hne => hother (m + 1) (by simp; omega) (by omega))
          · exact ih x bit pos' (by simp at hp; omega) htrue (fun m hm hne => hother (m + 1) (by simp; omega) (by omega))
    by_cases hj12 : j < 12
    · have hout0 : (evalListXor B_OUTER_4.reverse outer 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat).getD j 0) = false := by
        apply hev_unit; intro m hm
        have hmem_m : B_OUTER_4.reverse.getD m 0 ∈ B_OUTER_4.reverse := by
          have hm_lt : m < 4 := by simp [B_OUTER_4] at hm; exact hm
          rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
        rcases hmem_B_outer _ hmem_m with ⟨i, hi12, hid, heq⟩
        rw [heq, (hbv_props i hid).2.2 j hj]; exact beq_false_of_ne (by omega)
      have hin : (evalListXor B_INNER_4 idx12 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat).getD j 0) = q.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat).getD j 0) := by
        have h1 := hev_pick B_INNER_4 idx12 (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat).getD j 0) j (by simp [B_INNER_4]; omega)
          (by have hget : B_INNER_4.getD j 0 = ([0x8a4a400001, 0x4db22c1002, 0x59fcac0804, 0x807b300808, 0x5aeb2c0010, 0xeb323c1820, 0xda98cc1040, 0xd530ac1080, 0x3f3e40900, 0x44ce441a00, 0xc5e6e00c00, 0x2d10f82000, 0x17108c4000, 0xd87df48000, 0x1fc4490000, 0x8618da0000] : List Nat).getD j 0 := by rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
              rw [hget, (hbv_props j hj).2.2 j hj]; exact beq_self_eq_true j)
          (fun m hm hne => by
            have hm12 : m < 12 := by simp [B_INNER_4] at hm; exact hm
            have hget : B_INNER_4.getD m 0 = ([0x8a4a400001, 0x4db22c1002, 0x59fcac0804, 0x807b300808, 0x5aeb2c0010, 0xeb323c1820, 0xda98cc1040, 0xd530ac1080, 0x3f3e40900, 0x44ce441a00, 0xc5e6e00c00, 0x2d10f82000, 0x17108c4000, 0xd87df48000, 0x1fc4490000, 0x8618da0000] : List Nat).getD m 0 := by rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            rw [hget, (hbv_props m (by omega)).2.2 j hj]; exact beq_false_of_ne hne)
        have h2 := extractFreeIdx_testBit FREE_INNER_T2 q j (by simp [FREE_INNER_T2]; omega)
        have hfc_eq : FREE_INNER_T2.getD j 0 = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat).getD j 0 := by rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        have hlen1 : B_INNER_4.length = 12 := rfl; have hlen2 : FREE_INNER_T2.length = 12 := rfl
        rw [hlen1] at h1; rw [hlen2] at h2
        rw [h1]; dsimp only [idx12]; rw [← hfc_eq]; exact h2
      rw [hout0, hin, Bool.false_xor, Bool.xor_self]
    · have hin0 : (evalListXor B_INNER_4 idx12 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat).getD j 0) = false := by
        apply hev_unit; intro m hm
        have hm12 : m < 12 := by simp [B_INNER_4] at hm; exact hm
        have hget : B_INNER_4.getD m 0 = ([0x8a4a400001, 0x4db22c1002, 0x59fcac0804, 0x807b300808, 0x5aeb2c0010, 0xeb323c1820, 0xda98cc1040, 0xd530ac1080, 0x3f3e40900, 0x44ce441a00, 0xc5e6e00c00, 0x2d10f82000, 0x17108c4000, 0xd87df48000, 0x1fc4490000, 0x8618da0000] : List Nat).getD m 0 := by rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hget, (hbv_props m (by omega)).2.2 j hj]; exact beq_false_of_ne (by omega)
      let pos := 15 - j
      have hpos_lt : pos < 4 := by omega
      have hout : (evalListXor B_OUTER_4.reverse outer 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat).getD j 0) = q.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat).getD j 0) := by
        have h1 := hev_pick B_OUTER_4.reverse outer (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat).getD j 0) pos (by simp [B_OUTER_4]; omega)
          (by have hget : B_OUTER_4.reverse.getD pos 0 = ([0x8a4a400001, 0x4db22c1002, 0x59fcac0804, 0x807b300808, 0x5aeb2c0010, 0xeb323c1820, 0xda98cc1040, 0xd530ac1080, 0x3f3e40900, 0x44ce441a00, 0xc5e6e00c00, 0x2d10f82000, 0x17108c4000, 0xd87df48000, 0x1fc4490000, 0x8618da0000] : List Nat).getD j 0 := by
                dsimp only [pos]; rcases (show j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with rfl | rfl | rfl | rfl <;> rfl
              rw [hget, (hbv_props j hj).2.2 j hj]; exact beq_self_eq_true j)
          (fun m hm hne => by
            have hm_lt : m < 4 := by simp [B_OUTER_4] at hm; exact hm
            have hget : B_OUTER_4.reverse.getD m 0 = ([0x8a4a400001, 0x4db22c1002, 0x59fcac0804, 0x807b300808, 0x5aeb2c0010, 0xeb323c1820, 0xda98cc1040, 0xd530ac1080, 0x3f3e40900, 0x44ce441a00, 0xc5e6e00c00, 0x2d10f82000, 0x17108c4000, 0xd87df48000, 0x1fc4490000, 0x8618da0000] : List Nat).getD (15 - m) 0 := by
              rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
            rw [hget, (hbv_props (15 - m) (by omega)).2.2 j hj]; exact beq_false_of_ne (by omega))
        have h2 := extractFreeIdx_testBit FREE_OUTER_REV_T2 q pos (by simp [FREE_OUTER_REV_T2]; omega)
        have hfc_eq : FREE_OUTER_REV_T2.getD pos 0 = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat).getD j 0 := by
          dsimp only [pos]; rcases (show j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with rfl | rfl | rfl | rfl <;> rfl
        have hlen1 : B_OUTER_4.reverse.length = 4 := rfl; have hlen2 : FREE_OUTER_REV_T2.length = 4 := rfl
        rw [hlen1] at h1; rw [hlen2] at h2
        rw [h1]; dsimp only [outer]; rw [← hfc_eq]; exact h2
      rw [hin0, hout, Bool.xor_false, Bool.xor_self]
  -- 3. `diff` is `false` on EVERY col < 40 (free cols by step 2, pivot cols by RREF cert)!
  have hdiff0 : diff = 0 := by
    have hcert := rref_cert_ok_T2
    simp only [Bool.and_eq_true] at hcert
    apply Nat.eq_of_testBit_eq; intro col
    rw [Nat.zero_testBit]
    by_cases h40 : col < 40
    · have hcov := allPow2_spec 6 0 _ hcert.2 col (Nat.zero_le _) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
      rcases hcov with (hge | hfree) | hpiv
      · omega
      · -- col is in free_cols!
        have hidx_f : ∃ j, j < 16 ∧ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat).getD j 0 = col := by
          have hmf := mem_of_contains ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat) col hfree
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmf
          rcases hmf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, by omega, rfl⟩
          · exact ⟨1, by omega, rfl⟩
          · exact ⟨2, by omega, rfl⟩
          · exact ⟨3, by omega, rfl⟩
          · exact ⟨4, by omega, rfl⟩
          · exact ⟨5, by omega, rfl⟩
          · exact ⟨6, by omega, rfl⟩
          · exact ⟨7, by omega, rfl⟩
          · exact ⟨8, by omega, rfl⟩
          · exact ⟨9, by omega, rfl⟩
          · exact ⟨10, by omega, rfl⟩
          · exact ⟨11, by omega, rfl⟩
          · exact ⟨12, by omega, rfl⟩
          · exact ⟨13, by omega, rfl⟩
          · exact ⟨14, by omega, rfl⟩
          · exact ⟨15, by omega, rfl⟩
        rcases hidx_f with ⟨j, hj, rfl⟩
        exact hdiff_free j hj
      · simp only [List.any_eq_true, beq_iff_eq] at hpiv
        rcases hpiv with ⟨⟨p, pr, pm⟩, hmem, rfl⟩
        have hrow := List.all_eq_true.mp hcert.1.1 (p, pr, pm) hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
        have hdot := xorSyn24_eq_bitDot40 1 2 5 pm pr diff (by omega) (by omega) (by omega) hdiff_lt (fun c hc => by
          have hc' := allPow2_spec 6 0 _ hcert.1.2 c (Nat.zero_le _) (by omega)
          simp only [Bool.or_eq_true, decide_eq_true_eq, strict_eq] at hc'
          rcases hc' with hge | hok; · omega
          have he := beq_iff_eq.mp (List.all_eq_true.mp hok (p, pr, pm) hmem)
          rwa [bitDot24_packSyn24] at he)
        have hsyn0 := xorSyn24_eq_false_of_all_false 1 2 5 pm diff
          (hsyn_q_eq 1 (Or.inl rfl) h1) (hsyn_q_eq 2 (Or.inr (Or.inl rfl)) h2) (hsyn_q_eq 5 (Or.inr (Or.inr rfl)) h3)
        have hsingle := bitDot40_single_pivot pr diff p hrow.1.1 hrow.1.2 (fun c hc hne hprc => by
          have hc' := allPow2_spec 6 0 _ hrow.2 c (Nat.zero_le _) (by omega)
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hc'
          rcases hc' with ((hge | heq) | hpr0) | hfree
          · omega
          · exact absurd heq hne
          · rw [hpr0] at hprc; cases hprc
          · have hidx_f : ∃ j, j < 16 ∧ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat).getD j 0 = c := by
              have hmf := mem_of_contains ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] : List Nat) c hfree
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmf
              rcases hmf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, by omega, rfl⟩
              · exact ⟨1, by omega, rfl⟩
              · exact ⟨2, by omega, rfl⟩
              · exact ⟨3, by omega, rfl⟩
              · exact ⟨4, by omega, rfl⟩
              · exact ⟨5, by omega, rfl⟩
              · exact ⟨6, by omega, rfl⟩
              · exact ⟨7, by omega, rfl⟩
              · exact ⟨8, by omega, rfl⟩
              · exact ⟨9, by omega, rfl⟩
              · exact ⟨10, by omega, rfl⟩
              · exact ⟨11, by omega, rfl⟩
              · exact ⟨12, by omega, rfl⟩
              · exact ⟨13, by omega, rfl⟩
              · exact ⟨14, by omega, rfl⟩
              · exact ⟨15, by omega, rfl⟩
            rcases hidx_f with ⟨j, hj, rfl⟩; exact hdiff_free j hj)
        rw [hsingle] at hdot; rw [← hdot, hsyn0]
    · exact Nat.testBit_lt_two_pow (by
        have h1 : diff < 2 ^ 40 := by simpa [Nat.shiftLeft_eq] using hdiff_lt
        have h2 : 2 ^ 40 ≤ 2 ^ col := Nat.pow_le_pow_right (by omega) (by omega); omega)
  have hq_eq : q = qCand := by
    calc q = q ^^^ (qCand ^^^ qCand) := by rw [Nat.xor_self, Nat.xor_zero]
      _ = (q ^^^ qCand) ^^^ qCand := by rw [Nat.xor_assoc]
      _ = qCand := by dsimp only [diff] at hdiff0; rw [hdiff0, Nat.zero_xor]
  have hidx_parts : ((outer <<< 12) ||| idx12) < 65536 ∧ (((outer <<< 12) ||| idx12) >>> 12 = outer) ∧ (((outer <<< 12) ||| idx12) &&& 0xfff = idx12) := by
    refine ⟨?_, ?_, ?_⟩
    · have hmod : ((outer <<< 12) ||| idx12) % 2 ^ 16 = (outer <<< 12) ||| idx12 := by
        apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_mod_two_pow]
        by_cases hk : k < 16; · simp [hk]
        · have hle16 : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          have hhi_lt : outer <<< 12 < 2 ^ 16 := by rw [Nat.shiftLeft_eq]; omega
          simp [hk, Nat.testBit_or, Nat.testBit_lt_two_pow (by omega : outer <<< 12 < 2 ^ k), Nat.testBit_lt_two_pow (by omega : idx12 < 2 ^ k)]
      rw [show (65536 : Nat) = 2 ^ 16 from rfl, ← hmod]; exact Nat.mod_lt _ (by decide)
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, show 12 ≤ 12 + k by omega, decide_true, Bool.true_and, show 12 + k - 12 = k by omega]
      have hlf : idx12.testBit (12 + k) = false := Nat.testBit_lt_two_pow (by have : 4096 ≤ 2 ^ (12 + k) := Nat.le_trans (by decide : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by omega) (by omega)); omega)
      simp [hlf]
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hk : k < 12
      · have hff : (0xfff : Nat).testBit k = true := by rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
        simp [show ¬(12 ≤ k) by omega, hff]
      · have hff : (0xfff : Nat).testBit k = false := by rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
        have hlf : idx12.testBit k = false := Nat.testBit_lt_two_pow (by have : 4096 ≤ 2 ^ k := Nat.le_trans (by decide : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by omega) (by omega)); omega)
        simp [hff, hlf]
  refine ⟨(outer <<< 12) ||| idx12, hidx_parts.1, ?_⟩
  unfold evalSliceQ_4; dsimp only
  rw [hidx_parts.2.1, hidx_parts.2.2, Nat.zero_shiftLeft, Nat.zero_or]
  exact hq_eq

def FREE_INNER_T3 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def FREE_OUTER_REV_T3 : List Nat := [17, 14, 13, 12]
def RREF_T3 : List (Nat × Nat × Nat) := [
  (15, 0xb15d, 0x9f7722),
  (16, 0x10dd9, 0x4e08fb),
  (18, 0x62e08, 0xaba52f),
  (19, 0xa6d2f, 0xb4c2ea),
  (20, 0x10466f, 0xaceb11),
  (21, 0x22476c, 0x86f148),
  (22, 0x4214e9, 0x765968),
  (23, 0x8242ee, 0x793853),
  (24, 0x1027a91, 0x81843b),
  (25, 0x2024def, 0x2880b6),
  (26, 0x4027f78, 0x73324f),
  (27, 0x8007d41, 0xed0eea),
  (28, 0x10000885, 0x4de3cf),
  (29, 0x2002676c, 0x86f1b0),
  (30, 0x400022c2, 0x8b1768),
  (31, 0x80025900, 0xad9970),
  (32, 0x100022d87, 0xda507e),
  (33, 0x200024ca8, 0xaf0a85),
  (34, 0x400026b5b, 0xf2a965),
  (35, 0x80002590b, 0x2e9825),
  (36, 0x100000619e, 0x97279e),
  (37, 0x2000002020, 0x1c),
  (38, 0x4000026b08, 0x518141),
  (39, 0x8000007bf5, 0x675b5b),
]
private theorem rref_cert_ok_T3 :
    (RREF_T3.all (fun e =>
      let p := e.1; let pr := e.2.1
      (p < 40) && pr.testBit p &&
      allPow2 6 0 (fun col => (col >= 40) || (col == p) || (!pr.testBit col) || ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17].contains col))) &&
    allPow2 6 0 (fun col => (col >= 40) ||
      strict (packSyn24 1 2 4 (1 <<< col)) fun sv =>
      RREF_T3.all (fun e => bitDot24 e.2.2 sv == e.2.1.testBit col)) &&
    allPow2 6 0 (fun col => (col >= 40) || ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17].contains col) || RREF_T3.any (fun e => e.1 == col))) = true := by
  decide

private theorem basis_cert_ok_T3 :
    ((List.range 16).all (fun i =>
      let bv := ([0x8d1b598001, 0x1d42980002, 0x9132b88004, 0x5e26fd8008, 0x9405018010, 0xa226f80020, 0x846ef18040, 0x9353c10080, 0xddae298100, 0xc465b40200, 0x32e7d0400, 0xcf9f0d0800, 0x888d409000, 0xf56d0ca000, 0xdeafb84000, 0x4fa7ee0000] : List Nat).getD i 0
      (bv < 1 <<< 40) &&
      allPow2 3 0 (fun r => (!synBit100 bv 1 r) && (!synBit100 bv 2 r) && (!synBit100 bv 4 r)) &&
      (List.range 16).all (fun j =>
        bv.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat).getD j 0) == (i == j))) &&
    (0x1b8c1c8000 < 1 <<< 40) &&
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17]).all (fun fc => !(0x1b8c1c8000 : Nat).testBit fc) &&
    allPow2 3 0 (fun r =>
      (tr2 (mulFast 1 (evalQrest 0x1b8c1c8000 (mu85 (pt8 1 r)) ^^^ mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) == false) && (tr2 (mulFast 2 (evalQrest 0x1b8c1c8000 (mu85 (pt8 2 r)) ^^^ mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) == false) && (tr2 (mulFast 4 (evalQrest 0x1b8c1c8000 (mu85 (pt8 4 r)) ^^^ mulFast 214 (powFast (mu85 (pt8 4 r)) 72))) == false))) = true := by
  decide

private theorem rref_complete_T3 (q : Nat) (hq : q < 1 <<< 40)
    (h1 : wtH_q40_900 q 1 = 0) (h2 : wtH_q40_900 q 2 = 0) (h3 : wtH_q40_900 q 4 = 0) :
    ∃ idx, idx < 65536 ∧ q = evalSliceQ_5 idx := by
  let idx12 := extractFreeIdx FREE_INNER_T3 q 0
  let outer := extractFreeIdx FREE_OUTER_REV_T3 q 0
  have hidx12_lt : idx12 < 4096 := by simpa [idx12, FREE_INNER_T3] using extractFreeIdx_lt FREE_INNER_T3 q 0 (by decide)
  have houter_lt : outer < 16 := by simpa [outer, FREE_OUTER_REV_T3] using extractFreeIdx_lt FREE_OUTER_REV_T3 q 0 (by decide)
  let baseQ := evalListXor B_OUTER_5.reverse outer 0x1b8c1c8000
  let qCand := evalListXor B_INNER_5 idx12 baseQ
  -- Check `q = qCand` via `diff = q ^^^ qCand = 0`!
  have hb_ok := basis_cert_ok_T3
  simp only [Bool.and_eq_true] at hb_ok
  have hbv_props : ∀ i, i < 16 →
      let bv := ([0x8d1b598001, 0x1d42980002, 0x9132b88004, 0x5e26fd8008, 0x9405018010, 0xa226f80020, 0x846ef18040, 0x9353c10080, 0xddae298100, 0xc465b40200, 0x32e7d0400, 0xcf9f0d0800, 0x888d409000, 0xf56d0ca000, 0xdeafb84000, 0x4fa7ee0000] : List Nat).getD i 0
      (bv < 1 <<< 40) ∧
      (∀ r, r < 8 → synBit100 bv 1 r = false ∧ synBit100 bv 2 r = false ∧ synBit100 bv 4 r = false) ∧
      (∀ j, j < 16 → bv.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat).getD j 0) = (i == j)) := by
    intro i hi
    have hmem : i ∈ List.range 16 := List.mem_range.mpr hi
    have hri := List.all_eq_true.mp hb_ok.1.1.1 i hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hri
    refine ⟨hri.1.1, fun r hr => ?_, fun j hj => ?_⟩
    · have hrr := allPow2_spec 3 0 _ hri.1.2 r (Nat.zero_le _) (by omega)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrr
      exact ⟨hrr.1.1, hrr.1.2, hrr.2⟩
    · have hrj := List.all_eq_true.mp hri.2 j (List.mem_range.mpr hj)
      exact beq_iff_eq.mp hrj
  have hxor_lt40 : ∀ a b, a < 1 <<< 40 → b < 1 <<< 40 → a ^^^ b < 1 <<< 40 := fun a b ha hb => by
    have hmod : (a ^^^ b) % 2 ^ 40 = a ^^^ b := by
      apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_mod_two_pow]
      by_cases hk : k < 40; · simp [hk]
      · have hle : 2 ^ 40 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have ha' : a < 2 ^ 40 := by simpa [Nat.shiftLeft_eq] using ha
        have hb' : b < 2 ^ 40 := by simpa [Nat.shiftLeft_eq] using hb
        simp [hk, Nat.testBit_xor, Nat.testBit_lt_two_pow (by omega : a < 2 ^ k), Nat.testBit_lt_two_pow (by omega : b < 2 ^ k)]
    rw [show (1 <<< 40 : Nat) = 2 ^ 40 from by simp [Nat.shiftLeft_eq], ← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos 40)
  have hlist_lt40 : ∀ (ls : List Nat) (x acc : Nat), (∀ v ∈ ls, v < 1 <<< 40) → acc < 1 <<< 40 → evalListXor ls x acc < 1 <<< 40 := by
    intro ls; induction ls with
    | nil => intro _ acc _ hacc; exact hacc
    | cons v vs ih =>
      intro x acc hall hacc; dsimp only [evalListXor]; split
      · exact ih x _ (fun u hu => hall u (List.Mem.tail _ hu)) (hxor_lt40 acc v hacc (hall v (List.Mem.head _)))
      · exact ih x acc (fun u hu => hall u (List.Mem.tail _ hu)) hacc
  have hlist_syn0 : ∀ (ls : List Nat) (x acc : Nat),
      (∀ v ∈ ls, ∀ r, r < 8 → synBit100 v 1 r = false ∧ synBit100 v 2 r = false ∧ synBit100 v 4 r = false) →
      ∀ r, r < 8 →
        synBit100 (evalListXor ls x acc) 1 r = synBit100 acc 1 r ∧
        synBit100 (evalListXor ls x acc) 2 r = synBit100 acc 2 r ∧
        synBit100 (evalListXor ls x acc) 4 r = synBit100 acc 4 r := by
    intro ls; induction ls with
    | nil => intro _ _ _ _ _; exact ⟨rfl, rfl, rfl⟩
    | cons v vs ih =>
      intro x acc hall r hr; dsimp only [evalListXor]; split
      · have h1' := ih x (acc ^^^ v) (fun u hu => hall u (List.Mem.tail _ hu)) r hr
        have hv := hall v (List.Mem.head _) r hr
        rw [synBit100_xor acc v 1 r (by omega), synBit100_xor acc v 2 r (by omega), synBit100_xor acc v 4 r (by omega),
            hv.1, hv.2.1, hv.2.2] at h1'
        simpa using h1'
      · exact ih x acc (fun u hu => hall u (List.Mem.tail _ hu)) r hr
  have hmem_B_inner : ∀ v ∈ B_INNER_5, ∃ i, i < 12 ∧ v = ([0x8d1b598001, 0x1d42980002, 0x9132b88004, 0x5e26fd8008, 0x9405018010, 0xa226f80020, 0x846ef18040, 0x9353c10080, 0xddae298100, 0xc465b40200, 0x32e7d0400, 0xcf9f0d0800, 0x888d409000, 0xf56d0ca000, 0xdeafb84000, 0x4fa7ee0000] : List Nat).getD i 0 := by
    intro v hv; simp only [B_INNER_5, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
    · exact ⟨5, by omega, rfl⟩
    · exact ⟨6, by omega, rfl⟩
    · exact ⟨7, by omega, rfl⟩
    · exact ⟨8, by omega, rfl⟩
    · exact ⟨9, by omega, rfl⟩
    · exact ⟨10, by omega, rfl⟩
    · exact ⟨11, by omega, rfl⟩
  have hmem_B_outer : ∀ v ∈ B_OUTER_5.reverse, ∃ i, 12 ≤ i ∧ i < 16 ∧ v = ([0x8d1b598001, 0x1d42980002, 0x9132b88004, 0x5e26fd8008, 0x9405018010, 0xa226f80020, 0x846ef18040, 0x9353c10080, 0xddae298100, 0xc465b40200, 0x32e7d0400, 0xcf9f0d0800, 0x888d409000, 0xf56d0ca000, 0xdeafb84000, 0x4fa7ee0000] : List Nat).getD i 0 := by
    intro v hv; simp only [B_OUTER_5, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨15, by omega, by omega, rfl⟩
    · exact ⟨14, by omega, by omega, rfl⟩
    · exact ⟨13, by omega, by omega, rfl⟩
    · exact ⟨12, by omega, by omega, rfl⟩
  have hp0_lt : 0x1b8c1c8000 < 1 <<< 40 := of_decide_eq_true hb_ok.1.1.2
  have hbaseQ_lt : baseQ < 1 <<< 40 := hlist_lt40 _ _ _ (fun v hv => by rcases hmem_B_outer v hv with ⟨i, _, hi, rfl⟩; exact (hbv_props i hi).1) hp0_lt
  have hqCand_lt : qCand < 1 <<< 40 := hlist_lt40 _ _ _ (fun v hv => by rcases hmem_B_inner v hv with ⟨i, hi, rfl⟩; exact (hbv_props i (by omega)).1) hbaseQ_lt
  let diff := q ^^^ qCand
  have hdiff_lt : diff < 1 <<< 40 := hxor_lt40 q qCand hq hqCand_lt
  -- 1. `diff` has all 24 syndrome bits `synBit100 diff t_m r = false`!
  have hsyn_q_eq : ∀ b, (b = 1 ∨ b = 2 ∨ b = 4) → wtH_q40_900 q b = 0 → ∀ r, r < 8 →
      synBit100 diff b r = false := by
    intro b hb hwb r hr
    have hblt : b < 256 := by rcases hb with rfl | rfl | rfl <;> omega
    have hbnz : b ≠ 0 := by rcases hb with rfl | rfl | rfl <;> omega
    have hpt := all256_spec _ pts8_all_in_hyperplane b hblt
    simp only [beq_false_of_ne hbnz, Bool.false_or] at hpt
    have hptr := allPow2_spec 3 0 _ hpt r (Nat.zero_le _) (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hptr
    have hterm : (if isTr4Zero (mulFast (powFast b 64) (mu85 (pt8 b r))) && tr2 (mulFast b (evalQrest q (mu85 (pt8 b r)) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72))) then 1 else 0) = 0 := by
      have hzero : ∀ n (f : Nat → Nat), sumFin n f = 0 → ∀ k, k < n → f k = 0 := by
        intro n f h; induction n with
        | zero => intro _ hk; omega
        | succ n ih =>
          unfold sumFin at h; intro k hk
          by_cases hlt : k < n
          · exact ih (by omega) k hlt
          · have hkn : k = n := by omega
            subst hkn; omega
      exact hzero 85 _ hwb (pt8 b r) hptr.1
    rw [hptr.2, Bool.true_and] at hterm
    have hq_tr : tr2 (mulFast b (evalQrest q (mu85 (pt8 b r)) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72))) = false := by
      cases h' : tr2 (mulFast b (evalQrest q (mu85 (pt8 b r)) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72)))
      · rfl
      · rw [h'] at hterm; simp at hterm
    have hcand_syn := hlist_syn0 B_INNER_5 idx12 baseQ (fun v hv => by rcases hmem_B_inner v hv with ⟨i, hi, rfl⟩; exact (hbv_props i (by omega)).2.1) r hr
    have hbase_syn := hlist_syn0 B_OUTER_5.reverse outer 0x1b8c1c8000 (fun v hv => by rcases hmem_B_outer v hv with ⟨i, _, hi, rfl⟩; exact (hbv_props i hi).2.1) r hr
    have hp0_syn := allPow2_spec 3 0 _ hb_ok.2 r (Nat.zero_le _) (by omega)
    simp only [Bool.and_eq_true, beq_iff_eq] at hp0_syn
    dsimp only [diff]
    rw [synBit100_xor q qCand b r hblt]
    rcases hb with rfl | rfl | rfl
    · rw [hcand_syn.1, hbase_syn.1]
      have h72 : synBit100 q 1 r = tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest q (mu85 (pt8 1 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        rw [mulFast_xor_right 1 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hq_tr
        cases ha : tr2 (mulFast 1 (evalQrest q (mu85 (pt8 1 r)))) <;> cases hb : tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) <;> rw [ha, hb] at hq_tr <;> cases hq_tr <;> rfl
      have hp72 : synBit100 0x1b8c1c8000 1 r = tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest 0x1b8c1c8000 (mu85 (pt8 1 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        have hp1 := hp0_syn.1.1
        rw [mulFast_xor_right 1 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hp1
        cases ha : tr2 (mulFast 1 (evalQrest 0x1b8c1c8000 (mu85 (pt8 1 r)))) <;> cases hb : tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) <;> rw [ha, hb] at hp1 <;> cases hp1 <;> rfl
      rw [h72, hp72, Bool.xor_self]
    · rw [hcand_syn.2.1, hbase_syn.2.1]
      have h72 : synBit100 q 2 r = tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest q (mu85 (pt8 2 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        rw [mulFast_xor_right 2 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hq_tr
        cases ha : tr2 (mulFast 2 (evalQrest q (mu85 (pt8 2 r)))) <;> cases hb : tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) <;> rw [ha, hb] at hq_tr <;> cases hq_tr <;> rfl
      have hp72 : synBit100 0x1b8c1c8000 2 r = tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest 0x1b8c1c8000 (mu85 (pt8 2 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        have hp1 := hp0_syn.1.2
        rw [mulFast_xor_right 2 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hp1
        cases ha : tr2 (mulFast 2 (evalQrest 0x1b8c1c8000 (mu85 (pt8 2 r)))) <;> cases hb : tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) <;> rw [ha, hb] at hp1 <;> cases hp1 <;> rfl
      rw [h72, hp72, Bool.xor_self]
    · rw [hcand_syn.2.2, hbase_syn.2.2]
      have h72 : synBit100 q 4 r = tr2 (mulFast 4 (mulFast 214 (powFast (mu85 (pt8 4 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest q (mu85 (pt8 4 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        rw [mulFast_xor_right 4 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hq_tr
        cases ha : tr2 (mulFast 4 (evalQrest q (mu85 (pt8 4 r)))) <;> cases hb : tr2 (mulFast 4 (mulFast 214 (powFast (mu85 (pt8 4 r)) 72))) <;> rw [ha, hb] at hq_tr <;> cases hq_tr <;> rfl
      have hp72 : synBit100 0x1b8c1c8000 4 r = tr2 (mulFast 4 (mulFast 214 (powFast (mu85 (pt8 4 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest 0x1b8c1c8000 (mu85 (pt8 4 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        have hp1 := hp0_syn.2
        rw [mulFast_xor_right 4 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hp1
        cases ha : tr2 (mulFast 4 (evalQrest 0x1b8c1c8000 (mu85 (pt8 4 r)))) <;> cases hb : tr2 (mulFast 4 (mulFast 214 (powFast (mu85 (pt8 4 r)) 72))) <;> rw [ha, hb] at hp1 <;> cases hp1 <;> rfl
      rw [h72, hp72, Bool.xor_self]
  -- 2. `diff` is `false` on EVERY free column!
  have hdiff_free : ∀ j, j < 16 → diff.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat).getD j 0) = false := by
    intro j hj
    dsimp only [diff, qCand, baseQ]
    rw [Nat.testBit_xor, evalListXor_bit, evalListXor_bit]
    have hp0_fc : (0x1b8c1c8000 : Nat).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat).getD j 0) = false := by
      have hmem : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat).getD j 0 ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat) := by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have h := List.all_eq_true.mp hb_ok.1.2 _ hmem; simp only [Bool.not_eq_true'] at h; exact h
    rw [hp0_fc, Bool.false_xor]
    -- Compute `evalListXor B_INNER idx12 0` and `evalListXor B_OUTER.reverse outer 0` at free col `j`!
    have hev_unit : ∀ (ls : List Nat) (x bit : Nat),
        (∀ m, m < ls.length → (ls.getD m 0).testBit bit = false) → (evalListXor ls x 0).testBit bit = false := by
      intro ls; induction ls with
      | nil => intro _ _ _; simp [evalListXor]
      | cons v vs ih =>
        intro x bit hall; dsimp only [evalListXor]
        split
        · have hv0 : v.testBit bit = false := by simpa using hall 0 (by simp)
          rw [evalListXor_bit, Nat.zero_xor, hv0, Bool.false_xor]
          exact ih x bit (fun m hm => hall (m + 1) (by simp; omega))
        · exact ih x bit (fun m hm => hall (m + 1) (by simp; omega))
    have hev_pick : ∀ (ls : List Nat) (x bit pos : Nat), pos < ls.length →
        (ls.getD pos 0).testBit bit = true →
        (∀ m, m < ls.length → m ≠ pos → (ls.getD m 0).testBit bit = false) →
        (evalListXor ls x 0).testBit bit = x.testBit (ls.length - 1 - pos) := by
      intro ls; induction ls with
      | nil => intro _ _ _ hp _ _; simp at hp
      | cons v vs ih =>
        intro x bit pos hp htrue hother; dsimp only [evalListXor]
        cases pos with
        | zero =>
          simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero]
          simp only [List.getD_cons_zero] at htrue
          have hrest0 : (evalListXor vs x 0).testBit bit = false :=
            hev_unit vs x bit (fun m hm => hother (m + 1) (by simp; omega) (by omega))
          split
          · rename_i ht; rw [evalListXor_bit, Nat.zero_xor, htrue, hrest0, ht]; rfl
          · rename_i hf; rw [hrest0]
            cases hx : x.testBit vs.length
            · rfl
            · exact absurd hx hf
        | succ pos' =>
          have hsub : (v :: vs).length - 1 - (pos' + 1) = vs.length - 1 - pos' := by simp; omega
          rw [hsub]
          have hv0 : v.testBit bit = false := hother 0 (by simp) (by omega)
          split
          · rw [evalListXor_bit, Nat.zero_xor, hv0, Bool.false_xor]
            exact ih x bit pos' (by simp at hp; omega) htrue (fun m hm hne => hother (m + 1) (by simp; omega) (by omega))
          · exact ih x bit pos' (by simp at hp; omega) htrue (fun m hm hne => hother (m + 1) (by simp; omega) (by omega))
    by_cases hj12 : j < 12
    · have hout0 : (evalListXor B_OUTER_5.reverse outer 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat).getD j 0) = false := by
        apply hev_unit; intro m hm
        have hmem_m : B_OUTER_5.reverse.getD m 0 ∈ B_OUTER_5.reverse := by
          have hm_lt : m < 4 := by simp [B_OUTER_5] at hm; exact hm
          rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
        rcases hmem_B_outer _ hmem_m with ⟨i, hi12, hid, heq⟩
        rw [heq, (hbv_props i hid).2.2 j hj]; exact beq_false_of_ne (by omega)
      have hin : (evalListXor B_INNER_5 idx12 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat).getD j 0) = q.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat).getD j 0) := by
        have h1 := hev_pick B_INNER_5 idx12 (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat).getD j 0) j (by simp [B_INNER_5]; omega)
          (by have hget : B_INNER_5.getD j 0 = ([0x8d1b598001, 0x1d42980002, 0x9132b88004, 0x5e26fd8008, 0x9405018010, 0xa226f80020, 0x846ef18040, 0x9353c10080, 0xddae298100, 0xc465b40200, 0x32e7d0400, 0xcf9f0d0800, 0x888d409000, 0xf56d0ca000, 0xdeafb84000, 0x4fa7ee0000] : List Nat).getD j 0 := by rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
              rw [hget, (hbv_props j hj).2.2 j hj]; exact beq_self_eq_true j)
          (fun m hm hne => by
            have hm12 : m < 12 := by simp [B_INNER_5] at hm; exact hm
            have hget : B_INNER_5.getD m 0 = ([0x8d1b598001, 0x1d42980002, 0x9132b88004, 0x5e26fd8008, 0x9405018010, 0xa226f80020, 0x846ef18040, 0x9353c10080, 0xddae298100, 0xc465b40200, 0x32e7d0400, 0xcf9f0d0800, 0x888d409000, 0xf56d0ca000, 0xdeafb84000, 0x4fa7ee0000] : List Nat).getD m 0 := by rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            rw [hget, (hbv_props m (by omega)).2.2 j hj]; exact beq_false_of_ne hne)
        have h2 := extractFreeIdx_testBit FREE_INNER_T3 q j (by simp [FREE_INNER_T3]; omega)
        have hfc_eq : FREE_INNER_T3.getD j 0 = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat).getD j 0 := by rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        have hlen1 : B_INNER_5.length = 12 := rfl; have hlen2 : FREE_INNER_T3.length = 12 := rfl
        rw [hlen1] at h1; rw [hlen2] at h2
        rw [h1]; dsimp only [idx12]; rw [← hfc_eq]; exact h2
      rw [hout0, hin, Bool.false_xor, Bool.xor_self]
    · have hin0 : (evalListXor B_INNER_5 idx12 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat).getD j 0) = false := by
        apply hev_unit; intro m hm
        have hm12 : m < 12 := by simp [B_INNER_5] at hm; exact hm
        have hget : B_INNER_5.getD m 0 = ([0x8d1b598001, 0x1d42980002, 0x9132b88004, 0x5e26fd8008, 0x9405018010, 0xa226f80020, 0x846ef18040, 0x9353c10080, 0xddae298100, 0xc465b40200, 0x32e7d0400, 0xcf9f0d0800, 0x888d409000, 0xf56d0ca000, 0xdeafb84000, 0x4fa7ee0000] : List Nat).getD m 0 := by rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hget, (hbv_props m (by omega)).2.2 j hj]; exact beq_false_of_ne (by omega)
      let pos := 15 - j
      have hpos_lt : pos < 4 := by omega
      have hout : (evalListXor B_OUTER_5.reverse outer 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat).getD j 0) = q.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat).getD j 0) := by
        have h1 := hev_pick B_OUTER_5.reverse outer (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat).getD j 0) pos (by simp [B_OUTER_5]; omega)
          (by have hget : B_OUTER_5.reverse.getD pos 0 = ([0x8d1b598001, 0x1d42980002, 0x9132b88004, 0x5e26fd8008, 0x9405018010, 0xa226f80020, 0x846ef18040, 0x9353c10080, 0xddae298100, 0xc465b40200, 0x32e7d0400, 0xcf9f0d0800, 0x888d409000, 0xf56d0ca000, 0xdeafb84000, 0x4fa7ee0000] : List Nat).getD j 0 := by
                dsimp only [pos]; rcases (show j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with rfl | rfl | rfl | rfl <;> rfl
              rw [hget, (hbv_props j hj).2.2 j hj]; exact beq_self_eq_true j)
          (fun m hm hne => by
            have hm_lt : m < 4 := by simp [B_OUTER_5] at hm; exact hm
            have hget : B_OUTER_5.reverse.getD m 0 = ([0x8d1b598001, 0x1d42980002, 0x9132b88004, 0x5e26fd8008, 0x9405018010, 0xa226f80020, 0x846ef18040, 0x9353c10080, 0xddae298100, 0xc465b40200, 0x32e7d0400, 0xcf9f0d0800, 0x888d409000, 0xf56d0ca000, 0xdeafb84000, 0x4fa7ee0000] : List Nat).getD (15 - m) 0 := by
              rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
            rw [hget, (hbv_props (15 - m) (by omega)).2.2 j hj]; exact beq_false_of_ne (by omega))
        have h2 := extractFreeIdx_testBit FREE_OUTER_REV_T3 q pos (by simp [FREE_OUTER_REV_T3]; omega)
        have hfc_eq : FREE_OUTER_REV_T3.getD pos 0 = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat).getD j 0 := by
          dsimp only [pos]; rcases (show j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with rfl | rfl | rfl | rfl <;> rfl
        have hlen1 : B_OUTER_5.reverse.length = 4 := rfl; have hlen2 : FREE_OUTER_REV_T3.length = 4 := rfl
        rw [hlen1] at h1; rw [hlen2] at h2
        rw [h1]; dsimp only [outer]; rw [← hfc_eq]; exact h2
      rw [hin0, hout, Bool.xor_false, Bool.xor_self]
  -- 3. `diff` is `false` on EVERY col < 40 (free cols by step 2, pivot cols by RREF cert)!
  have hdiff0 : diff = 0 := by
    have hcert := rref_cert_ok_T3
    simp only [Bool.and_eq_true] at hcert
    apply Nat.eq_of_testBit_eq; intro col
    rw [Nat.zero_testBit]
    by_cases h40 : col < 40
    · have hcov := allPow2_spec 6 0 _ hcert.2 col (Nat.zero_le _) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
      rcases hcov with (hge | hfree) | hpiv
      · omega
      · -- col is in free_cols!
        have hidx_f : ∃ j, j < 16 ∧ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat).getD j 0 = col := by
          have hmf := mem_of_contains ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat) col hfree
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmf
          rcases hmf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, by omega, rfl⟩
          · exact ⟨1, by omega, rfl⟩
          · exact ⟨2, by omega, rfl⟩
          · exact ⟨3, by omega, rfl⟩
          · exact ⟨4, by omega, rfl⟩
          · exact ⟨5, by omega, rfl⟩
          · exact ⟨6, by omega, rfl⟩
          · exact ⟨7, by omega, rfl⟩
          · exact ⟨8, by omega, rfl⟩
          · exact ⟨9, by omega, rfl⟩
          · exact ⟨10, by omega, rfl⟩
          · exact ⟨11, by omega, rfl⟩
          · exact ⟨12, by omega, rfl⟩
          · exact ⟨13, by omega, rfl⟩
          · exact ⟨14, by omega, rfl⟩
          · exact ⟨15, by omega, rfl⟩
        rcases hidx_f with ⟨j, hj, rfl⟩
        exact hdiff_free j hj
      · simp only [List.any_eq_true, beq_iff_eq] at hpiv
        rcases hpiv with ⟨⟨p, pr, pm⟩, hmem, rfl⟩
        have hrow := List.all_eq_true.mp hcert.1.1 (p, pr, pm) hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
        have hdot := xorSyn24_eq_bitDot40 1 2 4 pm pr diff (by omega) (by omega) (by omega) hdiff_lt (fun c hc => by
          have hc' := allPow2_spec 6 0 _ hcert.1.2 c (Nat.zero_le _) (by omega)
          simp only [Bool.or_eq_true, decide_eq_true_eq, strict_eq] at hc'
          rcases hc' with hge | hok; · omega
          have he := beq_iff_eq.mp (List.all_eq_true.mp hok (p, pr, pm) hmem)
          rwa [bitDot24_packSyn24] at he)
        have hsyn0 := xorSyn24_eq_false_of_all_false 1 2 4 pm diff
          (hsyn_q_eq 1 (Or.inl rfl) h1) (hsyn_q_eq 2 (Or.inr (Or.inl rfl)) h2) (hsyn_q_eq 4 (Or.inr (Or.inr rfl)) h3)
        have hsingle := bitDot40_single_pivot pr diff p hrow.1.1 hrow.1.2 (fun c hc hne hprc => by
          have hc' := allPow2_spec 6 0 _ hrow.2 c (Nat.zero_le _) (by omega)
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hc'
          rcases hc' with ((hge | heq) | hpr0) | hfree
          · omega
          · exact absurd heq hne
          · rw [hpr0] at hprc; cases hprc
          · have hidx_f : ∃ j, j < 16 ∧ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat).getD j 0 = c := by
              have hmf := mem_of_contains ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] : List Nat) c hfree
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmf
              rcases hmf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, by omega, rfl⟩
              · exact ⟨1, by omega, rfl⟩
              · exact ⟨2, by omega, rfl⟩
              · exact ⟨3, by omega, rfl⟩
              · exact ⟨4, by omega, rfl⟩
              · exact ⟨5, by omega, rfl⟩
              · exact ⟨6, by omega, rfl⟩
              · exact ⟨7, by omega, rfl⟩
              · exact ⟨8, by omega, rfl⟩
              · exact ⟨9, by omega, rfl⟩
              · exact ⟨10, by omega, rfl⟩
              · exact ⟨11, by omega, rfl⟩
              · exact ⟨12, by omega, rfl⟩
              · exact ⟨13, by omega, rfl⟩
              · exact ⟨14, by omega, rfl⟩
              · exact ⟨15, by omega, rfl⟩
            rcases hidx_f with ⟨j, hj, rfl⟩; exact hdiff_free j hj)
        rw [hsingle] at hdot; rw [← hdot, hsyn0]
    · exact Nat.testBit_lt_two_pow (by
        have h1 : diff < 2 ^ 40 := by simpa [Nat.shiftLeft_eq] using hdiff_lt
        have h2 : 2 ^ 40 ≤ 2 ^ col := Nat.pow_le_pow_right (by omega) (by omega); omega)
  have hq_eq : q = qCand := by
    calc q = q ^^^ (qCand ^^^ qCand) := by rw [Nat.xor_self, Nat.xor_zero]
      _ = (q ^^^ qCand) ^^^ qCand := by rw [Nat.xor_assoc]
      _ = qCand := by dsimp only [diff] at hdiff0; rw [hdiff0, Nat.zero_xor]
  have hidx_parts : ((outer <<< 12) ||| idx12) < 65536 ∧ (((outer <<< 12) ||| idx12) >>> 12 = outer) ∧ (((outer <<< 12) ||| idx12) &&& 0xfff = idx12) := by
    refine ⟨?_, ?_, ?_⟩
    · have hmod : ((outer <<< 12) ||| idx12) % 2 ^ 16 = (outer <<< 12) ||| idx12 := by
        apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_mod_two_pow]
        by_cases hk : k < 16; · simp [hk]
        · have hle16 : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          have hhi_lt : outer <<< 12 < 2 ^ 16 := by rw [Nat.shiftLeft_eq]; omega
          simp [hk, Nat.testBit_or, Nat.testBit_lt_two_pow (by omega : outer <<< 12 < 2 ^ k), Nat.testBit_lt_two_pow (by omega : idx12 < 2 ^ k)]
      rw [show (65536 : Nat) = 2 ^ 16 from rfl, ← hmod]; exact Nat.mod_lt _ (by decide)
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, show 12 ≤ 12 + k by omega, decide_true, Bool.true_and, show 12 + k - 12 = k by omega]
      have hlf : idx12.testBit (12 + k) = false := Nat.testBit_lt_two_pow (by have : 4096 ≤ 2 ^ (12 + k) := Nat.le_trans (by decide : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by omega) (by omega)); omega)
      simp [hlf]
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hk : k < 12
      · have hff : (0xfff : Nat).testBit k = true := by rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
        simp [show ¬(12 ≤ k) by omega, hff]
      · have hff : (0xfff : Nat).testBit k = false := by rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
        have hlf : idx12.testBit k = false := Nat.testBit_lt_two_pow (by have : 4096 ≤ 2 ^ k := Nat.le_trans (by decide : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by omega) (by omega)); omega)
        simp [hff, hlf]
  refine ⟨(outer <<< 12) ||| idx12, hidx_parts.1, ?_⟩
  unfold evalSliceQ_5; dsimp only
  rw [hidx_parts.2.1, hidx_parts.2.2, Nat.zero_shiftLeft, Nat.zero_or]
  exact hq_eq

def FREE_INNER_T4 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def FREE_OUTER_REV_T4 : List Nat := [15, 14, 13, 12]
def RREF_T4 : List (Nat × Nat × Nat) := [
  (16, 0x1c18a, 0xbc1e6a),
  (17, 0x2682b, 0x56605d),
  (18, 0x464dc, 0xe27e8f),
  (19, 0x88fd3, 0xe897d6),
  (20, 0x107891, 0xd7d85c),
  (21, 0x2008e2, 0x9130b6),
  (22, 0x4043c7, 0x7c8c08),
  (23, 0x8094ae, 0x67cd93),
  (24, 0x100291e, 0xf2cd75),
  (25, 0x200ffd4, 0xd1ed7b),
  (26, 0x400f71c, 0x88f0e1),
  (27, 0x8000e82, 0x700b96),
  (28, 0x1000254c, 0x85ba8d),
  (29, 0x200028e2, 0x91304e),
  (30, 0x40004742, 0x4b0915),
  (31, 0x80002d04, 0x2f1acd),
  (32, 0x100004457, 0xabb653),
  (33, 0x20000fbe7, 0xb81646),
  (34, 0x40000d89b, 0x2c42d8),
  (35, 0x80000d5e0, 0x1cadf5),
  (36, 0x1000004dac, 0x78f8ac),
  (37, 0x2000002020, 0x1c),
  (38, 0x4000006758, 0xe07911),
  (39, 0x8000004f67, 0x9590f7),
]
private theorem rref_cert_ok_T4 :
    (RREF_T4.all (fun e =>
      let p := e.1; let pr := e.2.1
      (p < 40) && pr.testBit p &&
      allPow2 6 0 (fun col => (col >= 40) || (col == p) || (!pr.testBit col) || ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].contains col))) &&
    allPow2 6 0 (fun col => (col >= 40) ||
      strict (packSyn24 1 2 34 (1 <<< col)) fun sv =>
      RREF_T4.all (fun e => bitDot24 e.2.2 sv == e.2.1.testBit col)) &&
    allPow2 6 0 (fun col => (col >= 40) || ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].contains col) || RREF_T4.any (fun e => e.1 == col))) = true := by
  decide

private theorem basis_cert_ok_T4 :
    ((List.range 16).all (fun i =>
      let bv := ([0x87005a0001, 0x8769eb0002, 0x9397c40004, 0x5415870008, 0x45071c0010, 0xba20a20020, 0xcb726c0040, 0x1e2afd0080, 0xdad7490100, 0xc24e480200, 0xd9de8c0400, 0x96ab3a0800, 0xe06901000, 0x62b7162000, 0xdf46574000, 0xe06898000] : List Nat).getD i 0
      (bv < 1 <<< 40) &&
      allPow2 3 0 (fun r => (!synBit100 bv 1 r) && (!synBit100 bv 2 r) && (!synBit100 bv 34 r)) &&
      (List.range 16).all (fun j =>
        bv.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).getD j 0) == (i == j))) &&
    (0xd2a0220000 < 1 <<< 40) &&
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).all (fun fc => !(0xd2a0220000 : Nat).testBit fc) &&
    allPow2 3 0 (fun r =>
      (tr2 (mulFast 1 (evalQrest 0xd2a0220000 (mu85 (pt8 1 r)) ^^^ mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) == false) && (tr2 (mulFast 2 (evalQrest 0xd2a0220000 (mu85 (pt8 2 r)) ^^^ mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) == false) && (tr2 (mulFast 34 (evalQrest 0xd2a0220000 (mu85 (pt8 34 r)) ^^^ mulFast 214 (powFast (mu85 (pt8 34 r)) 72))) == false))) = true := by
  decide

private theorem rref_complete_T4 (q : Nat) (hq : q < 1 <<< 40)
    (h1 : wtH_q40_900 q 1 = 0) (h2 : wtH_q40_900 q 2 = 0) (h3 : wtH_q40_900 q 34 = 0) :
    ∃ idx, idx < 65536 ∧ q = evalSliceQ_6 idx := by
  let idx12 := extractFreeIdx FREE_INNER_T4 q 0
  let outer := extractFreeIdx FREE_OUTER_REV_T4 q 0
  have hidx12_lt : idx12 < 4096 := by simpa [idx12, FREE_INNER_T4] using extractFreeIdx_lt FREE_INNER_T4 q 0 (by decide)
  have houter_lt : outer < 16 := by simpa [outer, FREE_OUTER_REV_T4] using extractFreeIdx_lt FREE_OUTER_REV_T4 q 0 (by decide)
  let baseQ := evalListXor B_OUTER_6.reverse outer 0xd2a0220000
  let qCand := evalListXor B_INNER_6 idx12 baseQ
  -- Check `q = qCand` via `diff = q ^^^ qCand = 0`!
  have hb_ok := basis_cert_ok_T4
  simp only [Bool.and_eq_true] at hb_ok
  have hbv_props : ∀ i, i < 16 →
      let bv := ([0x87005a0001, 0x8769eb0002, 0x9397c40004, 0x5415870008, 0x45071c0010, 0xba20a20020, 0xcb726c0040, 0x1e2afd0080, 0xdad7490100, 0xc24e480200, 0xd9de8c0400, 0x96ab3a0800, 0xe06901000, 0x62b7162000, 0xdf46574000, 0xe06898000] : List Nat).getD i 0
      (bv < 1 <<< 40) ∧
      (∀ r, r < 8 → synBit100 bv 1 r = false ∧ synBit100 bv 2 r = false ∧ synBit100 bv 34 r = false) ∧
      (∀ j, j < 16 → bv.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).getD j 0) = (i == j)) := by
    intro i hi
    have hmem : i ∈ List.range 16 := List.mem_range.mpr hi
    have hri := List.all_eq_true.mp hb_ok.1.1.1 i hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hri
    refine ⟨hri.1.1, fun r hr => ?_, fun j hj => ?_⟩
    · have hrr := allPow2_spec 3 0 _ hri.1.2 r (Nat.zero_le _) (by omega)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrr
      exact ⟨hrr.1.1, hrr.1.2, hrr.2⟩
    · have hrj := List.all_eq_true.mp hri.2 j (List.mem_range.mpr hj)
      exact beq_iff_eq.mp hrj
  have hxor_lt40 : ∀ a b, a < 1 <<< 40 → b < 1 <<< 40 → a ^^^ b < 1 <<< 40 := fun a b ha hb => by
    have hmod : (a ^^^ b) % 2 ^ 40 = a ^^^ b := by
      apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_mod_two_pow]
      by_cases hk : k < 40; · simp [hk]
      · have hle : 2 ^ 40 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have ha' : a < 2 ^ 40 := by simpa [Nat.shiftLeft_eq] using ha
        have hb' : b < 2 ^ 40 := by simpa [Nat.shiftLeft_eq] using hb
        simp [hk, Nat.testBit_xor, Nat.testBit_lt_two_pow (by omega : a < 2 ^ k), Nat.testBit_lt_two_pow (by omega : b < 2 ^ k)]
    rw [show (1 <<< 40 : Nat) = 2 ^ 40 from by simp [Nat.shiftLeft_eq], ← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos 40)
  have hlist_lt40 : ∀ (ls : List Nat) (x acc : Nat), (∀ v ∈ ls, v < 1 <<< 40) → acc < 1 <<< 40 → evalListXor ls x acc < 1 <<< 40 := by
    intro ls; induction ls with
    | nil => intro _ acc _ hacc; exact hacc
    | cons v vs ih =>
      intro x acc hall hacc; dsimp only [evalListXor]; split
      · exact ih x _ (fun u hu => hall u (List.Mem.tail _ hu)) (hxor_lt40 acc v hacc (hall v (List.Mem.head _)))
      · exact ih x acc (fun u hu => hall u (List.Mem.tail _ hu)) hacc
  have hlist_syn0 : ∀ (ls : List Nat) (x acc : Nat),
      (∀ v ∈ ls, ∀ r, r < 8 → synBit100 v 1 r = false ∧ synBit100 v 2 r = false ∧ synBit100 v 34 r = false) →
      ∀ r, r < 8 →
        synBit100 (evalListXor ls x acc) 1 r = synBit100 acc 1 r ∧
        synBit100 (evalListXor ls x acc) 2 r = synBit100 acc 2 r ∧
        synBit100 (evalListXor ls x acc) 34 r = synBit100 acc 34 r := by
    intro ls; induction ls with
    | nil => intro _ _ _ _ _; exact ⟨rfl, rfl, rfl⟩
    | cons v vs ih =>
      intro x acc hall r hr; dsimp only [evalListXor]; split
      · have h1' := ih x (acc ^^^ v) (fun u hu => hall u (List.Mem.tail _ hu)) r hr
        have hv := hall v (List.Mem.head _) r hr
        rw [synBit100_xor acc v 1 r (by omega), synBit100_xor acc v 2 r (by omega), synBit100_xor acc v 34 r (by omega),
            hv.1, hv.2.1, hv.2.2] at h1'
        simpa using h1'
      · exact ih x acc (fun u hu => hall u (List.Mem.tail _ hu)) r hr
  have hmem_B_inner : ∀ v ∈ B_INNER_6, ∃ i, i < 12 ∧ v = ([0x87005a0001, 0x8769eb0002, 0x9397c40004, 0x5415870008, 0x45071c0010, 0xba20a20020, 0xcb726c0040, 0x1e2afd0080, 0xdad7490100, 0xc24e480200, 0xd9de8c0400, 0x96ab3a0800, 0xe06901000, 0x62b7162000, 0xdf46574000, 0xe06898000] : List Nat).getD i 0 := by
    intro v hv; simp only [B_INNER_6, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
    · exact ⟨5, by omega, rfl⟩
    · exact ⟨6, by omega, rfl⟩
    · exact ⟨7, by omega, rfl⟩
    · exact ⟨8, by omega, rfl⟩
    · exact ⟨9, by omega, rfl⟩
    · exact ⟨10, by omega, rfl⟩
    · exact ⟨11, by omega, rfl⟩
  have hmem_B_outer : ∀ v ∈ B_OUTER_6.reverse, ∃ i, 12 ≤ i ∧ i < 16 ∧ v = ([0x87005a0001, 0x8769eb0002, 0x9397c40004, 0x5415870008, 0x45071c0010, 0xba20a20020, 0xcb726c0040, 0x1e2afd0080, 0xdad7490100, 0xc24e480200, 0xd9de8c0400, 0x96ab3a0800, 0xe06901000, 0x62b7162000, 0xdf46574000, 0xe06898000] : List Nat).getD i 0 := by
    intro v hv; simp only [B_OUTER_6, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨15, by omega, by omega, rfl⟩
    · exact ⟨14, by omega, by omega, rfl⟩
    · exact ⟨13, by omega, by omega, rfl⟩
    · exact ⟨12, by omega, by omega, rfl⟩
  have hp0_lt : 0xd2a0220000 < 1 <<< 40 := of_decide_eq_true hb_ok.1.1.2
  have hbaseQ_lt : baseQ < 1 <<< 40 := hlist_lt40 _ _ _ (fun v hv => by rcases hmem_B_outer v hv with ⟨i, _, hi, rfl⟩; exact (hbv_props i hi).1) hp0_lt
  have hqCand_lt : qCand < 1 <<< 40 := hlist_lt40 _ _ _ (fun v hv => by rcases hmem_B_inner v hv with ⟨i, hi, rfl⟩; exact (hbv_props i (by omega)).1) hbaseQ_lt
  let diff := q ^^^ qCand
  have hdiff_lt : diff < 1 <<< 40 := hxor_lt40 q qCand hq hqCand_lt
  -- 1. `diff` has all 24 syndrome bits `synBit100 diff t_m r = false`!
  have hsyn_q_eq : ∀ b, (b = 1 ∨ b = 2 ∨ b = 34) → wtH_q40_900 q b = 0 → ∀ r, r < 8 →
      synBit100 diff b r = false := by
    intro b hb hwb r hr
    have hblt : b < 256 := by rcases hb with rfl | rfl | rfl <;> omega
    have hbnz : b ≠ 0 := by rcases hb with rfl | rfl | rfl <;> omega
    have hpt := all256_spec _ pts8_all_in_hyperplane b hblt
    simp only [beq_false_of_ne hbnz, Bool.false_or] at hpt
    have hptr := allPow2_spec 3 0 _ hpt r (Nat.zero_le _) (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hptr
    have hterm : (if isTr4Zero (mulFast (powFast b 64) (mu85 (pt8 b r))) && tr2 (mulFast b (evalQrest q (mu85 (pt8 b r)) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72))) then 1 else 0) = 0 := by
      have hzero : ∀ n (f : Nat → Nat), sumFin n f = 0 → ∀ k, k < n → f k = 0 := by
        intro n f h; induction n with
        | zero => intro _ hk; omega
        | succ n ih =>
          unfold sumFin at h; intro k hk
          by_cases hlt : k < n
          · exact ih (by omega) k hlt
          · have hkn : k = n := by omega
            subst hkn; omega
      exact hzero 85 _ hwb (pt8 b r) hptr.1
    rw [hptr.2, Bool.true_and] at hterm
    have hq_tr : tr2 (mulFast b (evalQrest q (mu85 (pt8 b r)) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72))) = false := by
      cases h' : tr2 (mulFast b (evalQrest q (mu85 (pt8 b r)) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72)))
      · rfl
      · rw [h'] at hterm; simp at hterm
    have hcand_syn := hlist_syn0 B_INNER_6 idx12 baseQ (fun v hv => by rcases hmem_B_inner v hv with ⟨i, hi, rfl⟩; exact (hbv_props i (by omega)).2.1) r hr
    have hbase_syn := hlist_syn0 B_OUTER_6.reverse outer 0xd2a0220000 (fun v hv => by rcases hmem_B_outer v hv with ⟨i, _, hi, rfl⟩; exact (hbv_props i hi).2.1) r hr
    have hp0_syn := allPow2_spec 3 0 _ hb_ok.2 r (Nat.zero_le _) (by omega)
    simp only [Bool.and_eq_true, beq_iff_eq] at hp0_syn
    dsimp only [diff]
    rw [synBit100_xor q qCand b r hblt]
    rcases hb with rfl | rfl | rfl
    · rw [hcand_syn.1, hbase_syn.1]
      have h72 : synBit100 q 1 r = tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest q (mu85 (pt8 1 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        rw [mulFast_xor_right 1 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hq_tr
        cases ha : tr2 (mulFast 1 (evalQrest q (mu85 (pt8 1 r)))) <;> cases hb : tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) <;> rw [ha, hb] at hq_tr <;> cases hq_tr <;> rfl
      have hp72 : synBit100 0xd2a0220000 1 r = tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest 0xd2a0220000 (mu85 (pt8 1 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        have hp1 := hp0_syn.1.1
        rw [mulFast_xor_right 1 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hp1
        cases ha : tr2 (mulFast 1 (evalQrest 0xd2a0220000 (mu85 (pt8 1 r)))) <;> cases hb : tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) <;> rw [ha, hb] at hp1 <;> cases hp1 <;> rfl
      rw [h72, hp72, Bool.xor_self]
    · rw [hcand_syn.2.1, hbase_syn.2.1]
      have h72 : synBit100 q 2 r = tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest q (mu85 (pt8 2 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        rw [mulFast_xor_right 2 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hq_tr
        cases ha : tr2 (mulFast 2 (evalQrest q (mu85 (pt8 2 r)))) <;> cases hb : tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) <;> rw [ha, hb] at hq_tr <;> cases hq_tr <;> rfl
      have hp72 : synBit100 0xd2a0220000 2 r = tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest 0xd2a0220000 (mu85 (pt8 2 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        have hp1 := hp0_syn.1.2
        rw [mulFast_xor_right 2 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hp1
        cases ha : tr2 (mulFast 2 (evalQrest 0xd2a0220000 (mu85 (pt8 2 r)))) <;> cases hb : tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) <;> rw [ha, hb] at hp1 <;> cases hp1 <;> rfl
      rw [h72, hp72, Bool.xor_self]
    · rw [hcand_syn.2.2, hbase_syn.2.2]
      have h72 : synBit100 q 34 r = tr2 (mulFast 34 (mulFast 214 (powFast (mu85 (pt8 34 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest q (mu85 (pt8 34 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        rw [mulFast_xor_right 34 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hq_tr
        cases ha : tr2 (mulFast 34 (evalQrest q (mu85 (pt8 34 r)))) <;> cases hb : tr2 (mulFast 34 (mulFast 214 (powFast (mu85 (pt8 34 r)) 72))) <;> rw [ha, hb] at hq_tr <;> cases hq_tr <;> rfl
      have hp72 : synBit100 0xd2a0220000 34 r = tr2 (mulFast 34 (mulFast 214 (powFast (mu85 (pt8 34 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest 0xd2a0220000 (mu85 (pt8 34 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        have hp1 := hp0_syn.2
        rw [mulFast_xor_right 34 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hp1
        cases ha : tr2 (mulFast 34 (evalQrest 0xd2a0220000 (mu85 (pt8 34 r)))) <;> cases hb : tr2 (mulFast 34 (mulFast 214 (powFast (mu85 (pt8 34 r)) 72))) <;> rw [ha, hb] at hp1 <;> cases hp1 <;> rfl
      rw [h72, hp72, Bool.xor_self]
  -- 2. `diff` is `false` on EVERY free column!
  have hdiff_free : ∀ j, j < 16 → diff.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).getD j 0) = false := by
    intro j hj
    dsimp only [diff, qCand, baseQ]
    rw [Nat.testBit_xor, evalListXor_bit, evalListXor_bit]
    have hp0_fc : (0xd2a0220000 : Nat).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).getD j 0) = false := by
      have hmem : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).getD j 0 ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat) := by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have h := List.all_eq_true.mp hb_ok.1.2 _ hmem; simp only [Bool.not_eq_true'] at h; exact h
    rw [hp0_fc, Bool.false_xor]
    -- Compute `evalListXor B_INNER idx12 0` and `evalListXor B_OUTER.reverse outer 0` at free col `j`!
    have hev_unit : ∀ (ls : List Nat) (x bit : Nat),
        (∀ m, m < ls.length → (ls.getD m 0).testBit bit = false) → (evalListXor ls x 0).testBit bit = false := by
      intro ls; induction ls with
      | nil => intro _ _ _; simp [evalListXor]
      | cons v vs ih =>
        intro x bit hall; dsimp only [evalListXor]
        split
        · have hv0 : v.testBit bit = false := by simpa using hall 0 (by simp)
          rw [evalListXor_bit, Nat.zero_xor, hv0, Bool.false_xor]
          exact ih x bit (fun m hm => hall (m + 1) (by simp; omega))
        · exact ih x bit (fun m hm => hall (m + 1) (by simp; omega))
    have hev_pick : ∀ (ls : List Nat) (x bit pos : Nat), pos < ls.length →
        (ls.getD pos 0).testBit bit = true →
        (∀ m, m < ls.length → m ≠ pos → (ls.getD m 0).testBit bit = false) →
        (evalListXor ls x 0).testBit bit = x.testBit (ls.length - 1 - pos) := by
      intro ls; induction ls with
      | nil => intro _ _ _ hp _ _; simp at hp
      | cons v vs ih =>
        intro x bit pos hp htrue hother; dsimp only [evalListXor]
        cases pos with
        | zero =>
          simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero]
          simp only [List.getD_cons_zero] at htrue
          have hrest0 : (evalListXor vs x 0).testBit bit = false :=
            hev_unit vs x bit (fun m hm => hother (m + 1) (by simp; omega) (by omega))
          split
          · rename_i ht; rw [evalListXor_bit, Nat.zero_xor, htrue, hrest0, ht]; rfl
          · rename_i hf; rw [hrest0]
            cases hx : x.testBit vs.length
            · rfl
            · exact absurd hx hf
        | succ pos' =>
          have hsub : (v :: vs).length - 1 - (pos' + 1) = vs.length - 1 - pos' := by simp; omega
          rw [hsub]
          have hv0 : v.testBit bit = false := hother 0 (by simp) (by omega)
          split
          · rw [evalListXor_bit, Nat.zero_xor, hv0, Bool.false_xor]
            exact ih x bit pos' (by simp at hp; omega) htrue (fun m hm hne => hother (m + 1) (by simp; omega) (by omega))
          · exact ih x bit pos' (by simp at hp; omega) htrue (fun m hm hne => hother (m + 1) (by simp; omega) (by omega))
    by_cases hj12 : j < 12
    · have hout0 : (evalListXor B_OUTER_6.reverse outer 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).getD j 0) = false := by
        apply hev_unit; intro m hm
        have hmem_m : B_OUTER_6.reverse.getD m 0 ∈ B_OUTER_6.reverse := by
          have hm_lt : m < 4 := by simp [B_OUTER_6] at hm; exact hm
          rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
        rcases hmem_B_outer _ hmem_m with ⟨i, hi12, hid, heq⟩
        rw [heq, (hbv_props i hid).2.2 j hj]; exact beq_false_of_ne (by omega)
      have hin : (evalListXor B_INNER_6 idx12 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).getD j 0) = q.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).getD j 0) := by
        have h1 := hev_pick B_INNER_6 idx12 (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).getD j 0) j (by simp [B_INNER_6]; omega)
          (by have hget : B_INNER_6.getD j 0 = ([0x87005a0001, 0x8769eb0002, 0x9397c40004, 0x5415870008, 0x45071c0010, 0xba20a20020, 0xcb726c0040, 0x1e2afd0080, 0xdad7490100, 0xc24e480200, 0xd9de8c0400, 0x96ab3a0800, 0xe06901000, 0x62b7162000, 0xdf46574000, 0xe06898000] : List Nat).getD j 0 := by rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
              rw [hget, (hbv_props j hj).2.2 j hj]; exact beq_self_eq_true j)
          (fun m hm hne => by
            have hm12 : m < 12 := by simp [B_INNER_6] at hm; exact hm
            have hget : B_INNER_6.getD m 0 = ([0x87005a0001, 0x8769eb0002, 0x9397c40004, 0x5415870008, 0x45071c0010, 0xba20a20020, 0xcb726c0040, 0x1e2afd0080, 0xdad7490100, 0xc24e480200, 0xd9de8c0400, 0x96ab3a0800, 0xe06901000, 0x62b7162000, 0xdf46574000, 0xe06898000] : List Nat).getD m 0 := by rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            rw [hget, (hbv_props m (by omega)).2.2 j hj]; exact beq_false_of_ne hne)
        have h2 := extractFreeIdx_testBit FREE_INNER_T4 q j (by simp [FREE_INNER_T4]; omega)
        have hfc_eq : FREE_INNER_T4.getD j 0 = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).getD j 0 := by rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        have hlen1 : B_INNER_6.length = 12 := rfl; have hlen2 : FREE_INNER_T4.length = 12 := rfl
        rw [hlen1] at h1; rw [hlen2] at h2
        rw [h1]; dsimp only [idx12]; rw [← hfc_eq]; exact h2
      rw [hout0, hin, Bool.false_xor, Bool.xor_self]
    · have hin0 : (evalListXor B_INNER_6 idx12 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).getD j 0) = false := by
        apply hev_unit; intro m hm
        have hm12 : m < 12 := by simp [B_INNER_6] at hm; exact hm
        have hget : B_INNER_6.getD m 0 = ([0x87005a0001, 0x8769eb0002, 0x9397c40004, 0x5415870008, 0x45071c0010, 0xba20a20020, 0xcb726c0040, 0x1e2afd0080, 0xdad7490100, 0xc24e480200, 0xd9de8c0400, 0x96ab3a0800, 0xe06901000, 0x62b7162000, 0xdf46574000, 0xe06898000] : List Nat).getD m 0 := by rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hget, (hbv_props m (by omega)).2.2 j hj]; exact beq_false_of_ne (by omega)
      let pos := 15 - j
      have hpos_lt : pos < 4 := by omega
      have hout : (evalListXor B_OUTER_6.reverse outer 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).getD j 0) = q.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).getD j 0) := by
        have h1 := hev_pick B_OUTER_6.reverse outer (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).getD j 0) pos (by simp [B_OUTER_6]; omega)
          (by have hget : B_OUTER_6.reverse.getD pos 0 = ([0x87005a0001, 0x8769eb0002, 0x9397c40004, 0x5415870008, 0x45071c0010, 0xba20a20020, 0xcb726c0040, 0x1e2afd0080, 0xdad7490100, 0xc24e480200, 0xd9de8c0400, 0x96ab3a0800, 0xe06901000, 0x62b7162000, 0xdf46574000, 0xe06898000] : List Nat).getD j 0 := by
                dsimp only [pos]; rcases (show j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with rfl | rfl | rfl | rfl <;> rfl
              rw [hget, (hbv_props j hj).2.2 j hj]; exact beq_self_eq_true j)
          (fun m hm hne => by
            have hm_lt : m < 4 := by simp [B_OUTER_6] at hm; exact hm
            have hget : B_OUTER_6.reverse.getD m 0 = ([0x87005a0001, 0x8769eb0002, 0x9397c40004, 0x5415870008, 0x45071c0010, 0xba20a20020, 0xcb726c0040, 0x1e2afd0080, 0xdad7490100, 0xc24e480200, 0xd9de8c0400, 0x96ab3a0800, 0xe06901000, 0x62b7162000, 0xdf46574000, 0xe06898000] : List Nat).getD (15 - m) 0 := by
              rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
            rw [hget, (hbv_props (15 - m) (by omega)).2.2 j hj]; exact beq_false_of_ne (by omega))
        have h2 := extractFreeIdx_testBit FREE_OUTER_REV_T4 q pos (by simp [FREE_OUTER_REV_T4]; omega)
        have hfc_eq : FREE_OUTER_REV_T4.getD pos 0 = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).getD j 0 := by
          dsimp only [pos]; rcases (show j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with rfl | rfl | rfl | rfl <;> rfl
        have hlen1 : B_OUTER_6.reverse.length = 4 := rfl; have hlen2 : FREE_OUTER_REV_T4.length = 4 := rfl
        rw [hlen1] at h1; rw [hlen2] at h2
        rw [h1]; dsimp only [outer]; rw [← hfc_eq]; exact h2
      rw [hin0, hout, Bool.xor_false, Bool.xor_self]
  -- 3. `diff` is `false` on EVERY col < 40 (free cols by step 2, pivot cols by RREF cert)!
  have hdiff0 : diff = 0 := by
    have hcert := rref_cert_ok_T4
    simp only [Bool.and_eq_true] at hcert
    apply Nat.eq_of_testBit_eq; intro col
    rw [Nat.zero_testBit]
    by_cases h40 : col < 40
    · have hcov := allPow2_spec 6 0 _ hcert.2 col (Nat.zero_le _) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
      rcases hcov with (hge | hfree) | hpiv
      · omega
      · -- col is in free_cols!
        have hidx_f : ∃ j, j < 16 ∧ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).getD j 0 = col := by
          have hmf := mem_of_contains ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat) col hfree
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmf
          rcases hmf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, by omega, rfl⟩
          · exact ⟨1, by omega, rfl⟩
          · exact ⟨2, by omega, rfl⟩
          · exact ⟨3, by omega, rfl⟩
          · exact ⟨4, by omega, rfl⟩
          · exact ⟨5, by omega, rfl⟩
          · exact ⟨6, by omega, rfl⟩
          · exact ⟨7, by omega, rfl⟩
          · exact ⟨8, by omega, rfl⟩
          · exact ⟨9, by omega, rfl⟩
          · exact ⟨10, by omega, rfl⟩
          · exact ⟨11, by omega, rfl⟩
          · exact ⟨12, by omega, rfl⟩
          · exact ⟨13, by omega, rfl⟩
          · exact ⟨14, by omega, rfl⟩
          · exact ⟨15, by omega, rfl⟩
        rcases hidx_f with ⟨j, hj, rfl⟩
        exact hdiff_free j hj
      · simp only [List.any_eq_true, beq_iff_eq] at hpiv
        rcases hpiv with ⟨⟨p, pr, pm⟩, hmem, rfl⟩
        have hrow := List.all_eq_true.mp hcert.1.1 (p, pr, pm) hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
        have hdot := xorSyn24_eq_bitDot40 1 2 34 pm pr diff (by omega) (by omega) (by omega) hdiff_lt (fun c hc => by
          have hc' := allPow2_spec 6 0 _ hcert.1.2 c (Nat.zero_le _) (by omega)
          simp only [Bool.or_eq_true, decide_eq_true_eq, strict_eq] at hc'
          rcases hc' with hge | hok; · omega
          have he := beq_iff_eq.mp (List.all_eq_true.mp hok (p, pr, pm) hmem)
          rwa [bitDot24_packSyn24] at he)
        have hsyn0 := xorSyn24_eq_false_of_all_false 1 2 34 pm diff
          (hsyn_q_eq 1 (Or.inl rfl) h1) (hsyn_q_eq 2 (Or.inr (Or.inl rfl)) h2) (hsyn_q_eq 34 (Or.inr (Or.inr rfl)) h3)
        have hsingle := bitDot40_single_pivot pr diff p hrow.1.1 hrow.1.2 (fun c hc hne hprc => by
          have hc' := allPow2_spec 6 0 _ hrow.2 c (Nat.zero_le _) (by omega)
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hc'
          rcases hc' with ((hge | heq) | hpr0) | hfree
          · omega
          · exact absurd heq hne
          · rw [hpr0] at hprc; cases hprc
          · have hidx_f : ∃ j, j < 16 ∧ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).getD j 0 = c := by
              have hmf := mem_of_contains ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat) c hfree
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmf
              rcases hmf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, by omega, rfl⟩
              · exact ⟨1, by omega, rfl⟩
              · exact ⟨2, by omega, rfl⟩
              · exact ⟨3, by omega, rfl⟩
              · exact ⟨4, by omega, rfl⟩
              · exact ⟨5, by omega, rfl⟩
              · exact ⟨6, by omega, rfl⟩
              · exact ⟨7, by omega, rfl⟩
              · exact ⟨8, by omega, rfl⟩
              · exact ⟨9, by omega, rfl⟩
              · exact ⟨10, by omega, rfl⟩
              · exact ⟨11, by omega, rfl⟩
              · exact ⟨12, by omega, rfl⟩
              · exact ⟨13, by omega, rfl⟩
              · exact ⟨14, by omega, rfl⟩
              · exact ⟨15, by omega, rfl⟩
            rcases hidx_f with ⟨j, hj, rfl⟩; exact hdiff_free j hj)
        rw [hsingle] at hdot; rw [← hdot, hsyn0]
    · exact Nat.testBit_lt_two_pow (by
        have h1 : diff < 2 ^ 40 := by simpa [Nat.shiftLeft_eq] using hdiff_lt
        have h2 : 2 ^ 40 ≤ 2 ^ col := Nat.pow_le_pow_right (by omega) (by omega); omega)
  have hq_eq : q = qCand := by
    calc q = q ^^^ (qCand ^^^ qCand) := by rw [Nat.xor_self, Nat.xor_zero]
      _ = (q ^^^ qCand) ^^^ qCand := by rw [Nat.xor_assoc]
      _ = qCand := by dsimp only [diff] at hdiff0; rw [hdiff0, Nat.zero_xor]
  have hidx_parts : ((outer <<< 12) ||| idx12) < 65536 ∧ (((outer <<< 12) ||| idx12) >>> 12 = outer) ∧ (((outer <<< 12) ||| idx12) &&& 0xfff = idx12) := by
    refine ⟨?_, ?_, ?_⟩
    · have hmod : ((outer <<< 12) ||| idx12) % 2 ^ 16 = (outer <<< 12) ||| idx12 := by
        apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_mod_two_pow]
        by_cases hk : k < 16; · simp [hk]
        · have hle16 : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          have hhi_lt : outer <<< 12 < 2 ^ 16 := by rw [Nat.shiftLeft_eq]; omega
          simp [hk, Nat.testBit_or, Nat.testBit_lt_two_pow (by omega : outer <<< 12 < 2 ^ k), Nat.testBit_lt_two_pow (by omega : idx12 < 2 ^ k)]
      rw [show (65536 : Nat) = 2 ^ 16 from rfl, ← hmod]; exact Nat.mod_lt _ (by decide)
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, show 12 ≤ 12 + k by omega, decide_true, Bool.true_and, show 12 + k - 12 = k by omega]
      have hlf : idx12.testBit (12 + k) = false := Nat.testBit_lt_two_pow (by have : 4096 ≤ 2 ^ (12 + k) := Nat.le_trans (by decide : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by omega) (by omega)); omega)
      simp [hlf]
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hk : k < 12
      · have hff : (0xfff : Nat).testBit k = true := by rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
        simp [show ¬(12 ≤ k) by omega, hff]
      · have hff : (0xfff : Nat).testBit k = false := by rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
        have hlf : idx12.testBit k = false := Nat.testBit_lt_two_pow (by have : 4096 ≤ 2 ^ k := Nat.le_trans (by decide : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by omega) (by omega)); omega)
        simp [hff, hlf]
  refine ⟨(outer <<< 12) ||| idx12, hidx_parts.1, ?_⟩
  unfold evalSliceQ_6; dsimp only
  rw [hidx_parts.2.1, hidx_parts.2.2, Nat.zero_shiftLeft, Nat.zero_or]
  exact hq_eq

def FREE_INNER_T5 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12]
def FREE_OUTER_REV_T5 : List Nat := [20, 15, 14, 13]
def RREF_T5 : List (Nat × Nat × Nat) := [
  (10, 0x40a, 0x866d66),
  (16, 0x1aa5e, 0xb38c4),
  (17, 0x21a8a, 0xe7b0e1),
  (18, 0x443ca, 0x376a12),
  (19, 0x8b1b0, 0x5c75f5),
  (21, 0x306906, 0x741eb5),
  (22, 0x4079ae, 0x27034a),
  (23, 0x8090a4, 0x5ea098),
  (24, 0x10061d6, 0x22926d),
  (25, 0x200897f, 0x3e5060),
  (26, 0x4108b87, 0x3b45fc),
  (27, 0x81023a4, 0x72172d),
  (28, 0x1000025a, 0xefae7d),
  (29, 0x20104906, 0x741e4d),
  (30, 0x401001b0, 0x2633c1),
  (31, 0x80100022, 0xcf0651),
  (32, 0x1001002a5, 0xa18c2b),
  (33, 0x20010b91f, 0x85419e),
  (34, 0x400109a63, 0x781507),
  (35, 0x80010a97b, 0xc618ef),
  (36, 0x1000105ae3, 0x2f6bfe),
  (37, 0x2000002020, 0x1c),
  (38, 0x4000006352, 0x114db),
  (39, 0x80000003a5, 0x7ca2e4),
]
private theorem rref_cert_ok_T5 :
    (RREF_T5.all (fun e =>
      let p := e.1; let pr := e.2.1
      (p < 40) && pr.testBit p &&
      allPow2 6 0 (fun col => (col >= 40) || (col == p) || (!pr.testBit col) || ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20].contains col))) &&
    allPow2 6 0 (fun col => (col >= 40) ||
      strict (packSyn24 1 2 35 (1 <<< col)) fun sv =>
      RREF_T5.all (fun e => bitDot24 e.2.2 sv == e.2.1.testBit col)) &&
    allPow2 6 0 (fun col => (col >= 40) || ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20].contains col) || RREF_T5.any (fun e => e.1 == col))) = true := by
  decide

private theorem basis_cert_ok_T5 :
    ((List.range 16).all (fun i =>
      let bv := ([0x9f06000001, 0x5eb7670402, 0x832fe10004, 0xa12470408, 0x4a53090010, 0xbdcac80020, 0x5c13050040, 0x914dce0080, 0xca6f6c0100, 0xd51c070200, 0x1e26630800, 0x1600ca1000, 0x6a09692000, 0x5021644000, 0xe06898000, 0x1fec300000] : List Nat).getD i 0
      (bv < 1 <<< 40) &&
      allPow2 3 0 (fun r => (!synBit100 bv 1 r) && (!synBit100 bv 2 r) && (!synBit100 bv 35 r)) &&
      (List.range 16).all (fun j =>
        bv.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat).getD j 0) == (i == j))) &&
    (0x45c14b0000 < 1 <<< 40) &&
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20]).all (fun fc => !(0x45c14b0000 : Nat).testBit fc) &&
    allPow2 3 0 (fun r =>
      (tr2 (mulFast 1 (evalQrest 0x45c14b0000 (mu85 (pt8 1 r)) ^^^ mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) == false) && (tr2 (mulFast 2 (evalQrest 0x45c14b0000 (mu85 (pt8 2 r)) ^^^ mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) == false) && (tr2 (mulFast 35 (evalQrest 0x45c14b0000 (mu85 (pt8 35 r)) ^^^ mulFast 214 (powFast (mu85 (pt8 35 r)) 72))) == false))) = true := by
  decide

private theorem rref_complete_T5 (q : Nat) (hq : q < 1 <<< 40)
    (h1 : wtH_q40_900 q 1 = 0) (h2 : wtH_q40_900 q 2 = 0) (h3 : wtH_q40_900 q 35 = 0) :
    ∃ idx, idx < 65536 ∧ q = evalSliceQ_7 idx := by
  let idx12 := extractFreeIdx FREE_INNER_T5 q 0
  let outer := extractFreeIdx FREE_OUTER_REV_T5 q 0
  have hidx12_lt : idx12 < 4096 := by simpa [idx12, FREE_INNER_T5] using extractFreeIdx_lt FREE_INNER_T5 q 0 (by decide)
  have houter_lt : outer < 16 := by simpa [outer, FREE_OUTER_REV_T5] using extractFreeIdx_lt FREE_OUTER_REV_T5 q 0 (by decide)
  let baseQ := evalListXor B_OUTER_7.reverse outer 0x45c14b0000
  let qCand := evalListXor B_INNER_7 idx12 baseQ
  -- Check `q = qCand` via `diff = q ^^^ qCand = 0`!
  have hb_ok := basis_cert_ok_T5
  simp only [Bool.and_eq_true] at hb_ok
  have hbv_props : ∀ i, i < 16 →
      let bv := ([0x9f06000001, 0x5eb7670402, 0x832fe10004, 0xa12470408, 0x4a53090010, 0xbdcac80020, 0x5c13050040, 0x914dce0080, 0xca6f6c0100, 0xd51c070200, 0x1e26630800, 0x1600ca1000, 0x6a09692000, 0x5021644000, 0xe06898000, 0x1fec300000] : List Nat).getD i 0
      (bv < 1 <<< 40) ∧
      (∀ r, r < 8 → synBit100 bv 1 r = false ∧ synBit100 bv 2 r = false ∧ synBit100 bv 35 r = false) ∧
      (∀ j, j < 16 → bv.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat).getD j 0) = (i == j)) := by
    intro i hi
    have hmem : i ∈ List.range 16 := List.mem_range.mpr hi
    have hri := List.all_eq_true.mp hb_ok.1.1.1 i hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hri
    refine ⟨hri.1.1, fun r hr => ?_, fun j hj => ?_⟩
    · have hrr := allPow2_spec 3 0 _ hri.1.2 r (Nat.zero_le _) (by omega)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrr
      exact ⟨hrr.1.1, hrr.1.2, hrr.2⟩
    · have hrj := List.all_eq_true.mp hri.2 j (List.mem_range.mpr hj)
      exact beq_iff_eq.mp hrj
  have hxor_lt40 : ∀ a b, a < 1 <<< 40 → b < 1 <<< 40 → a ^^^ b < 1 <<< 40 := fun a b ha hb => by
    have hmod : (a ^^^ b) % 2 ^ 40 = a ^^^ b := by
      apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_mod_two_pow]
      by_cases hk : k < 40; · simp [hk]
      · have hle : 2 ^ 40 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have ha' : a < 2 ^ 40 := by simpa [Nat.shiftLeft_eq] using ha
        have hb' : b < 2 ^ 40 := by simpa [Nat.shiftLeft_eq] using hb
        simp [hk, Nat.testBit_xor, Nat.testBit_lt_two_pow (by omega : a < 2 ^ k), Nat.testBit_lt_two_pow (by omega : b < 2 ^ k)]
    rw [show (1 <<< 40 : Nat) = 2 ^ 40 from by simp [Nat.shiftLeft_eq], ← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos 40)
  have hlist_lt40 : ∀ (ls : List Nat) (x acc : Nat), (∀ v ∈ ls, v < 1 <<< 40) → acc < 1 <<< 40 → evalListXor ls x acc < 1 <<< 40 := by
    intro ls; induction ls with
    | nil => intro _ acc _ hacc; exact hacc
    | cons v vs ih =>
      intro x acc hall hacc; dsimp only [evalListXor]; split
      · exact ih x _ (fun u hu => hall u (List.Mem.tail _ hu)) (hxor_lt40 acc v hacc (hall v (List.Mem.head _)))
      · exact ih x acc (fun u hu => hall u (List.Mem.tail _ hu)) hacc
  have hlist_syn0 : ∀ (ls : List Nat) (x acc : Nat),
      (∀ v ∈ ls, ∀ r, r < 8 → synBit100 v 1 r = false ∧ synBit100 v 2 r = false ∧ synBit100 v 35 r = false) →
      ∀ r, r < 8 →
        synBit100 (evalListXor ls x acc) 1 r = synBit100 acc 1 r ∧
        synBit100 (evalListXor ls x acc) 2 r = synBit100 acc 2 r ∧
        synBit100 (evalListXor ls x acc) 35 r = synBit100 acc 35 r := by
    intro ls; induction ls with
    | nil => intro _ _ _ _ _; exact ⟨rfl, rfl, rfl⟩
    | cons v vs ih =>
      intro x acc hall r hr; dsimp only [evalListXor]; split
      · have h1' := ih x (acc ^^^ v) (fun u hu => hall u (List.Mem.tail _ hu)) r hr
        have hv := hall v (List.Mem.head _) r hr
        rw [synBit100_xor acc v 1 r (by omega), synBit100_xor acc v 2 r (by omega), synBit100_xor acc v 35 r (by omega),
            hv.1, hv.2.1, hv.2.2] at h1'
        simpa using h1'
      · exact ih x acc (fun u hu => hall u (List.Mem.tail _ hu)) r hr
  have hmem_B_inner : ∀ v ∈ B_INNER_7, ∃ i, i < 12 ∧ v = ([0x9f06000001, 0x5eb7670402, 0x832fe10004, 0xa12470408, 0x4a53090010, 0xbdcac80020, 0x5c13050040, 0x914dce0080, 0xca6f6c0100, 0xd51c070200, 0x1e26630800, 0x1600ca1000, 0x6a09692000, 0x5021644000, 0xe06898000, 0x1fec300000] : List Nat).getD i 0 := by
    intro v hv; simp only [B_INNER_7, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
    · exact ⟨5, by omega, rfl⟩
    · exact ⟨6, by omega, rfl⟩
    · exact ⟨7, by omega, rfl⟩
    · exact ⟨8, by omega, rfl⟩
    · exact ⟨9, by omega, rfl⟩
    · exact ⟨10, by omega, rfl⟩
    · exact ⟨11, by omega, rfl⟩
  have hmem_B_outer : ∀ v ∈ B_OUTER_7.reverse, ∃ i, 12 ≤ i ∧ i < 16 ∧ v = ([0x9f06000001, 0x5eb7670402, 0x832fe10004, 0xa12470408, 0x4a53090010, 0xbdcac80020, 0x5c13050040, 0x914dce0080, 0xca6f6c0100, 0xd51c070200, 0x1e26630800, 0x1600ca1000, 0x6a09692000, 0x5021644000, 0xe06898000, 0x1fec300000] : List Nat).getD i 0 := by
    intro v hv; simp only [B_OUTER_7, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨15, by omega, by omega, rfl⟩
    · exact ⟨14, by omega, by omega, rfl⟩
    · exact ⟨13, by omega, by omega, rfl⟩
    · exact ⟨12, by omega, by omega, rfl⟩
  have hp0_lt : 0x45c14b0000 < 1 <<< 40 := of_decide_eq_true hb_ok.1.1.2
  have hbaseQ_lt : baseQ < 1 <<< 40 := hlist_lt40 _ _ _ (fun v hv => by rcases hmem_B_outer v hv with ⟨i, _, hi, rfl⟩; exact (hbv_props i hi).1) hp0_lt
  have hqCand_lt : qCand < 1 <<< 40 := hlist_lt40 _ _ _ (fun v hv => by rcases hmem_B_inner v hv with ⟨i, hi, rfl⟩; exact (hbv_props i (by omega)).1) hbaseQ_lt
  let diff := q ^^^ qCand
  have hdiff_lt : diff < 1 <<< 40 := hxor_lt40 q qCand hq hqCand_lt
  -- 1. `diff` has all 24 syndrome bits `synBit100 diff t_m r = false`!
  have hsyn_q_eq : ∀ b, (b = 1 ∨ b = 2 ∨ b = 35) → wtH_q40_900 q b = 0 → ∀ r, r < 8 →
      synBit100 diff b r = false := by
    intro b hb hwb r hr
    have hblt : b < 256 := by rcases hb with rfl | rfl | rfl <;> omega
    have hbnz : b ≠ 0 := by rcases hb with rfl | rfl | rfl <;> omega
    have hpt := all256_spec _ pts8_all_in_hyperplane b hblt
    simp only [beq_false_of_ne hbnz, Bool.false_or] at hpt
    have hptr := allPow2_spec 3 0 _ hpt r (Nat.zero_le _) (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hptr
    have hterm : (if isTr4Zero (mulFast (powFast b 64) (mu85 (pt8 b r))) && tr2 (mulFast b (evalQrest q (mu85 (pt8 b r)) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72))) then 1 else 0) = 0 := by
      have hzero : ∀ n (f : Nat → Nat), sumFin n f = 0 → ∀ k, k < n → f k = 0 := by
        intro n f h; induction n with
        | zero => intro _ hk; omega
        | succ n ih =>
          unfold sumFin at h; intro k hk
          by_cases hlt : k < n
          · exact ih (by omega) k hlt
          · have hkn : k = n := by omega
            subst hkn; omega
      exact hzero 85 _ hwb (pt8 b r) hptr.1
    rw [hptr.2, Bool.true_and] at hterm
    have hq_tr : tr2 (mulFast b (evalQrest q (mu85 (pt8 b r)) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72))) = false := by
      cases h' : tr2 (mulFast b (evalQrest q (mu85 (pt8 b r)) ^^^ mulFast 214 (powFast (mu85 (pt8 b r)) 72)))
      · rfl
      · rw [h'] at hterm; simp at hterm
    have hcand_syn := hlist_syn0 B_INNER_7 idx12 baseQ (fun v hv => by rcases hmem_B_inner v hv with ⟨i, hi, rfl⟩; exact (hbv_props i (by omega)).2.1) r hr
    have hbase_syn := hlist_syn0 B_OUTER_7.reverse outer 0x45c14b0000 (fun v hv => by rcases hmem_B_outer v hv with ⟨i, _, hi, rfl⟩; exact (hbv_props i hi).2.1) r hr
    have hp0_syn := allPow2_spec 3 0 _ hb_ok.2 r (Nat.zero_le _) (by omega)
    simp only [Bool.and_eq_true, beq_iff_eq] at hp0_syn
    dsimp only [diff]
    rw [synBit100_xor q qCand b r hblt]
    rcases hb with rfl | rfl | rfl
    · rw [hcand_syn.1, hbase_syn.1]
      have h72 : synBit100 q 1 r = tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest q (mu85 (pt8 1 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        rw [mulFast_xor_right 1 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hq_tr
        cases ha : tr2 (mulFast 1 (evalQrest q (mu85 (pt8 1 r)))) <;> cases hb : tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) <;> rw [ha, hb] at hq_tr <;> cases hq_tr <;> rfl
      have hp72 : synBit100 0x45c14b0000 1 r = tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest 0x45c14b0000 (mu85 (pt8 1 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        have hp1 := hp0_syn.1.1
        rw [mulFast_xor_right 1 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hp1
        cases ha : tr2 (mulFast 1 (evalQrest 0x45c14b0000 (mu85 (pt8 1 r)))) <;> cases hb : tr2 (mulFast 1 (mulFast 214 (powFast (mu85 (pt8 1 r)) 72))) <;> rw [ha, hb] at hp1 <;> cases hp1 <;> rfl
      rw [h72, hp72, Bool.xor_self]
    · rw [hcand_syn.2.1, hbase_syn.2.1]
      have h72 : synBit100 q 2 r = tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest q (mu85 (pt8 2 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        rw [mulFast_xor_right 2 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hq_tr
        cases ha : tr2 (mulFast 2 (evalQrest q (mu85 (pt8 2 r)))) <;> cases hb : tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) <;> rw [ha, hb] at hq_tr <;> cases hq_tr <;> rfl
      have hp72 : synBit100 0x45c14b0000 2 r = tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest 0x45c14b0000 (mu85 (pt8 2 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        have hp1 := hp0_syn.1.2
        rw [mulFast_xor_right 2 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hp1
        cases ha : tr2 (mulFast 2 (evalQrest 0x45c14b0000 (mu85 (pt8 2 r)))) <;> cases hb : tr2 (mulFast 2 (mulFast 214 (powFast (mu85 (pt8 2 r)) 72))) <;> rw [ha, hb] at hp1 <;> cases hp1 <;> rfl
      rw [h72, hp72, Bool.xor_self]
    · rw [hcand_syn.2.2, hbase_syn.2.2]
      have h72 : synBit100 q 35 r = tr2 (mulFast 35 (mulFast 214 (powFast (mu85 (pt8 35 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest q (mu85 (pt8 35 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        rw [mulFast_xor_right 35 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hq_tr
        cases ha : tr2 (mulFast 35 (evalQrest q (mu85 (pt8 35 r)))) <;> cases hb : tr2 (mulFast 35 (mulFast 214 (powFast (mu85 (pt8 35 r)) 72))) <;> rw [ha, hb] at hq_tr <;> cases hq_tr <;> rfl
      have hp72 : synBit100 0x45c14b0000 35 r = tr2 (mulFast 35 (mulFast 214 (powFast (mu85 (pt8 35 r)) 72))) := by
        unfold synBit100
        have hevlt : evalQrest 0x45c14b0000 (mu85 (pt8 35 r)) < 256 := by unfold evalQrest; repeat first | apply xor_lt256 | exact mulFast_lt256 _ _
        have hp1 := hp0_syn.2
        rw [mulFast_xor_right 35 _ _ (by omega) hevlt (mulFast_lt256 _ _), tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)] at hp1
        cases ha : tr2 (mulFast 35 (evalQrest 0x45c14b0000 (mu85 (pt8 35 r)))) <;> cases hb : tr2 (mulFast 35 (mulFast 214 (powFast (mu85 (pt8 35 r)) 72))) <;> rw [ha, hb] at hp1 <;> cases hp1 <;> rfl
      rw [h72, hp72, Bool.xor_self]
  -- 2. `diff` is `false` on EVERY free column!
  have hdiff_free : ∀ j, j < 16 → diff.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat).getD j 0) = false := by
    intro j hj
    dsimp only [diff, qCand, baseQ]
    rw [Nat.testBit_xor, evalListXor_bit, evalListXor_bit]
    have hp0_fc : (0x45c14b0000 : Nat).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat).getD j 0) = false := by
      have hmem : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat).getD j 0 ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat) := by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have h := List.all_eq_true.mp hb_ok.1.2 _ hmem; simp only [Bool.not_eq_true'] at h; exact h
    rw [hp0_fc, Bool.false_xor]
    -- Compute `evalListXor B_INNER idx12 0` and `evalListXor B_OUTER.reverse outer 0` at free col `j`!
    have hev_unit : ∀ (ls : List Nat) (x bit : Nat),
        (∀ m, m < ls.length → (ls.getD m 0).testBit bit = false) → (evalListXor ls x 0).testBit bit = false := by
      intro ls; induction ls with
      | nil => intro _ _ _; simp [evalListXor]
      | cons v vs ih =>
        intro x bit hall; dsimp only [evalListXor]
        split
        · have hv0 : v.testBit bit = false := by simpa using hall 0 (by simp)
          rw [evalListXor_bit, Nat.zero_xor, hv0, Bool.false_xor]
          exact ih x bit (fun m hm => hall (m + 1) (by simp; omega))
        · exact ih x bit (fun m hm => hall (m + 1) (by simp; omega))
    have hev_pick : ∀ (ls : List Nat) (x bit pos : Nat), pos < ls.length →
        (ls.getD pos 0).testBit bit = true →
        (∀ m, m < ls.length → m ≠ pos → (ls.getD m 0).testBit bit = false) →
        (evalListXor ls x 0).testBit bit = x.testBit (ls.length - 1 - pos) := by
      intro ls; induction ls with
      | nil => intro _ _ _ hp _ _; simp at hp
      | cons v vs ih =>
        intro x bit pos hp htrue hother; dsimp only [evalListXor]
        cases pos with
        | zero =>
          simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero]
          simp only [List.getD_cons_zero] at htrue
          have hrest0 : (evalListXor vs x 0).testBit bit = false :=
            hev_unit vs x bit (fun m hm => hother (m + 1) (by simp; omega) (by omega))
          split
          · rename_i ht; rw [evalListXor_bit, Nat.zero_xor, htrue, hrest0, ht]; rfl
          · rename_i hf; rw [hrest0]
            cases hx : x.testBit vs.length
            · rfl
            · exact absurd hx hf
        | succ pos' =>
          have hsub : (v :: vs).length - 1 - (pos' + 1) = vs.length - 1 - pos' := by simp; omega
          rw [hsub]
          have hv0 : v.testBit bit = false := hother 0 (by simp) (by omega)
          split
          · rw [evalListXor_bit, Nat.zero_xor, hv0, Bool.false_xor]
            exact ih x bit pos' (by simp at hp; omega) htrue (fun m hm hne => hother (m + 1) (by simp; omega) (by omega))
          · exact ih x bit pos' (by simp at hp; omega) htrue (fun m hm hne => hother (m + 1) (by simp; omega) (by omega))
    by_cases hj12 : j < 12
    · have hout0 : (evalListXor B_OUTER_7.reverse outer 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat).getD j 0) = false := by
        apply hev_unit; intro m hm
        have hmem_m : B_OUTER_7.reverse.getD m 0 ∈ B_OUTER_7.reverse := by
          have hm_lt : m < 4 := by simp [B_OUTER_7] at hm; exact hm
          rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
        rcases hmem_B_outer _ hmem_m with ⟨i, hi12, hid, heq⟩
        rw [heq, (hbv_props i hid).2.2 j hj]; exact beq_false_of_ne (by omega)
      have hin : (evalListXor B_INNER_7 idx12 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat).getD j 0) = q.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat).getD j 0) := by
        have h1 := hev_pick B_INNER_7 idx12 (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat).getD j 0) j (by simp [B_INNER_7]; omega)
          (by have hget : B_INNER_7.getD j 0 = ([0x9f06000001, 0x5eb7670402, 0x832fe10004, 0xa12470408, 0x4a53090010, 0xbdcac80020, 0x5c13050040, 0x914dce0080, 0xca6f6c0100, 0xd51c070200, 0x1e26630800, 0x1600ca1000, 0x6a09692000, 0x5021644000, 0xe06898000, 0x1fec300000] : List Nat).getD j 0 := by rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
              rw [hget, (hbv_props j hj).2.2 j hj]; exact beq_self_eq_true j)
          (fun m hm hne => by
            have hm12 : m < 12 := by simp [B_INNER_7] at hm; exact hm
            have hget : B_INNER_7.getD m 0 = ([0x9f06000001, 0x5eb7670402, 0x832fe10004, 0xa12470408, 0x4a53090010, 0xbdcac80020, 0x5c13050040, 0x914dce0080, 0xca6f6c0100, 0xd51c070200, 0x1e26630800, 0x1600ca1000, 0x6a09692000, 0x5021644000, 0xe06898000, 0x1fec300000] : List Nat).getD m 0 := by rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            rw [hget, (hbv_props m (by omega)).2.2 j hj]; exact beq_false_of_ne hne)
        have h2 := extractFreeIdx_testBit FREE_INNER_T5 q j (by simp [FREE_INNER_T5]; omega)
        have hfc_eq : FREE_INNER_T5.getD j 0 = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat).getD j 0 := by rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        have hlen1 : B_INNER_7.length = 12 := rfl; have hlen2 : FREE_INNER_T5.length = 12 := rfl
        rw [hlen1] at h1; rw [hlen2] at h2
        rw [h1]; dsimp only [idx12]; rw [← hfc_eq]; exact h2
      rw [hout0, hin, Bool.false_xor, Bool.xor_self]
    · have hin0 : (evalListXor B_INNER_7 idx12 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat).getD j 0) = false := by
        apply hev_unit; intro m hm
        have hm12 : m < 12 := by simp [B_INNER_7] at hm; exact hm
        have hget : B_INNER_7.getD m 0 = ([0x9f06000001, 0x5eb7670402, 0x832fe10004, 0xa12470408, 0x4a53090010, 0xbdcac80020, 0x5c13050040, 0x914dce0080, 0xca6f6c0100, 0xd51c070200, 0x1e26630800, 0x1600ca1000, 0x6a09692000, 0x5021644000, 0xe06898000, 0x1fec300000] : List Nat).getD m 0 := by rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hget, (hbv_props m (by omega)).2.2 j hj]; exact beq_false_of_ne (by omega)
      let pos := 15 - j
      have hpos_lt : pos < 4 := by omega
      have hout : (evalListXor B_OUTER_7.reverse outer 0).testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat).getD j 0) = q.testBit (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat).getD j 0) := by
        have h1 := hev_pick B_OUTER_7.reverse outer (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat).getD j 0) pos (by simp [B_OUTER_7]; omega)
          (by have hget : B_OUTER_7.reverse.getD pos 0 = ([0x9f06000001, 0x5eb7670402, 0x832fe10004, 0xa12470408, 0x4a53090010, 0xbdcac80020, 0x5c13050040, 0x914dce0080, 0xca6f6c0100, 0xd51c070200, 0x1e26630800, 0x1600ca1000, 0x6a09692000, 0x5021644000, 0xe06898000, 0x1fec300000] : List Nat).getD j 0 := by
                dsimp only [pos]; rcases (show j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with rfl | rfl | rfl | rfl <;> rfl
              rw [hget, (hbv_props j hj).2.2 j hj]; exact beq_self_eq_true j)
          (fun m hm hne => by
            have hm_lt : m < 4 := by simp [B_OUTER_7] at hm; exact hm
            have hget : B_OUTER_7.reverse.getD m 0 = ([0x9f06000001, 0x5eb7670402, 0x832fe10004, 0xa12470408, 0x4a53090010, 0xbdcac80020, 0x5c13050040, 0x914dce0080, 0xca6f6c0100, 0xd51c070200, 0x1e26630800, 0x1600ca1000, 0x6a09692000, 0x5021644000, 0xe06898000, 0x1fec300000] : List Nat).getD (15 - m) 0 := by
              rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
            rw [hget, (hbv_props (15 - m) (by omega)).2.2 j hj]; exact beq_false_of_ne (by omega))
        have h2 := extractFreeIdx_testBit FREE_OUTER_REV_T5 q pos (by simp [FREE_OUTER_REV_T5]; omega)
        have hfc_eq : FREE_OUTER_REV_T5.getD pos 0 = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat).getD j 0 := by
          dsimp only [pos]; rcases (show j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with rfl | rfl | rfl | rfl <;> rfl
        have hlen1 : B_OUTER_7.reverse.length = 4 := rfl; have hlen2 : FREE_OUTER_REV_T5.length = 4 := rfl
        rw [hlen1] at h1; rw [hlen2] at h2
        rw [h1]; dsimp only [outer]; rw [← hfc_eq]; exact h2
      rw [hin0, hout, Bool.xor_false, Bool.xor_self]
  -- 3. `diff` is `false` on EVERY col < 40 (free cols by step 2, pivot cols by RREF cert)!
  have hdiff0 : diff = 0 := by
    have hcert := rref_cert_ok_T5
    simp only [Bool.and_eq_true] at hcert
    apply Nat.eq_of_testBit_eq; intro col
    rw [Nat.zero_testBit]
    by_cases h40 : col < 40
    · have hcov := allPow2_spec 6 0 _ hcert.2 col (Nat.zero_le _) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
      rcases hcov with (hge | hfree) | hpiv
      · omega
      · -- col is in free_cols!
        have hidx_f : ∃ j, j < 16 ∧ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat).getD j 0 = col := by
          have hmf := mem_of_contains ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat) col hfree
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmf
          rcases hmf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, by omega, rfl⟩
          · exact ⟨1, by omega, rfl⟩
          · exact ⟨2, by omega, rfl⟩
          · exact ⟨3, by omega, rfl⟩
          · exact ⟨4, by omega, rfl⟩
          · exact ⟨5, by omega, rfl⟩
          · exact ⟨6, by omega, rfl⟩
          · exact ⟨7, by omega, rfl⟩
          · exact ⟨8, by omega, rfl⟩
          · exact ⟨9, by omega, rfl⟩
          · exact ⟨10, by omega, rfl⟩
          · exact ⟨11, by omega, rfl⟩
          · exact ⟨12, by omega, rfl⟩
          · exact ⟨13, by omega, rfl⟩
          · exact ⟨14, by omega, rfl⟩
          · exact ⟨15, by omega, rfl⟩
        rcases hidx_f with ⟨j, hj, rfl⟩
        exact hdiff_free j hj
      · simp only [List.any_eq_true, beq_iff_eq] at hpiv
        rcases hpiv with ⟨⟨p, pr, pm⟩, hmem, rfl⟩
        have hrow := List.all_eq_true.mp hcert.1.1 (p, pr, pm) hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
        have hdot := xorSyn24_eq_bitDot40 1 2 35 pm pr diff (by omega) (by omega) (by omega) hdiff_lt (fun c hc => by
          have hc' := allPow2_spec 6 0 _ hcert.1.2 c (Nat.zero_le _) (by omega)
          simp only [Bool.or_eq_true, decide_eq_true_eq, strict_eq] at hc'
          rcases hc' with hge | hok; · omega
          have he := beq_iff_eq.mp (List.all_eq_true.mp hok (p, pr, pm) hmem)
          rwa [bitDot24_packSyn24] at he)
        have hsyn0 := xorSyn24_eq_false_of_all_false 1 2 35 pm diff
          (hsyn_q_eq 1 (Or.inl rfl) h1) (hsyn_q_eq 2 (Or.inr (Or.inl rfl)) h2) (hsyn_q_eq 35 (Or.inr (Or.inr rfl)) h3)
        have hsingle := bitDot40_single_pivot pr diff p hrow.1.1 hrow.1.2 (fun c hc hne hprc => by
          have hc' := allPow2_spec 6 0 _ hrow.2 c (Nat.zero_le _) (by omega)
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hc'
          rcases hc' with ((hge | heq) | hpr0) | hfree
          · omega
          · exact absurd heq hne
          · rw [hpr0] at hprc; cases hprc
          · have hidx_f : ∃ j, j < 16 ∧ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat).getD j 0 = c := by
              have hmf := mem_of_contains ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 20] : List Nat) c hfree
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmf
              rcases hmf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, by omega, rfl⟩
              · exact ⟨1, by omega, rfl⟩
              · exact ⟨2, by omega, rfl⟩
              · exact ⟨3, by omega, rfl⟩
              · exact ⟨4, by omega, rfl⟩
              · exact ⟨5, by omega, rfl⟩
              · exact ⟨6, by omega, rfl⟩
              · exact ⟨7, by omega, rfl⟩
              · exact ⟨8, by omega, rfl⟩
              · exact ⟨9, by omega, rfl⟩
              · exact ⟨10, by omega, rfl⟩
              · exact ⟨11, by omega, rfl⟩
              · exact ⟨12, by omega, rfl⟩
              · exact ⟨13, by omega, rfl⟩
              · exact ⟨14, by omega, rfl⟩
              · exact ⟨15, by omega, rfl⟩
            rcases hidx_f with ⟨j, hj, rfl⟩; exact hdiff_free j hj)
        rw [hsingle] at hdot; rw [← hdot, hsyn0]
    · exact Nat.testBit_lt_two_pow (by
        have h1 : diff < 2 ^ 40 := by simpa [Nat.shiftLeft_eq] using hdiff_lt
        have h2 : 2 ^ 40 ≤ 2 ^ col := Nat.pow_le_pow_right (by omega) (by omega); omega)
  have hq_eq : q = qCand := by
    calc q = q ^^^ (qCand ^^^ qCand) := by rw [Nat.xor_self, Nat.xor_zero]
      _ = (q ^^^ qCand) ^^^ qCand := by rw [Nat.xor_assoc]
      _ = qCand := by dsimp only [diff] at hdiff0; rw [hdiff0, Nat.zero_xor]
  have hidx_parts : ((outer <<< 12) ||| idx12) < 65536 ∧ (((outer <<< 12) ||| idx12) >>> 12 = outer) ∧ (((outer <<< 12) ||| idx12) &&& 0xfff = idx12) := by
    refine ⟨?_, ?_, ?_⟩
    · have hmod : ((outer <<< 12) ||| idx12) % 2 ^ 16 = (outer <<< 12) ||| idx12 := by
        apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_mod_two_pow]
        by_cases hk : k < 16; · simp [hk]
        · have hle16 : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          have hhi_lt : outer <<< 12 < 2 ^ 16 := by rw [Nat.shiftLeft_eq]; omega
          simp [hk, Nat.testBit_or, Nat.testBit_lt_two_pow (by omega : outer <<< 12 < 2 ^ k), Nat.testBit_lt_two_pow (by omega : idx12 < 2 ^ k)]
      rw [show (65536 : Nat) = 2 ^ 16 from rfl, ← hmod]; exact Nat.mod_lt _ (by decide)
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, show 12 ≤ 12 + k by omega, decide_true, Bool.true_and, show 12 + k - 12 = k by omega]
      have hlf : idx12.testBit (12 + k) = false := Nat.testBit_lt_two_pow (by have : 4096 ≤ 2 ^ (12 + k) := Nat.le_trans (by decide : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by omega) (by omega)); omega)
      simp [hlf]
    · apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hk : k < 12
      · have hff : (0xfff : Nat).testBit k = true := by rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
        simp [show ¬(12 ≤ k) by omega, hff]
      · have hff : (0xfff : Nat).testBit k = false := by rw [show (0xfff : Nat) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
        have hlf : idx12.testBit k = false := Nat.testBit_lt_two_pow (by have : 4096 ≤ 2 ^ k := Nat.le_trans (by decide : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by omega) (by omega)); omega)
        simp [hff, hlf]
  refine ⟨(outer <<< 12) ||| idx12, hidx_parts.1, ?_⟩
  unfold evalSliceQ_7; dsimp only
  rw [hidx_parts.2.1, hidx_parts.2.2, Nat.zero_shiftLeft, Nat.zero_or]
  exact hq_eq

/-! ## Section 6: MASTER `0x900` REDUCTION THEOREM (ALL `2^48` `0x900` MAPS → 8 CERTIFIED SLICES!) -/

def SliceHit900 (ev : Nat → Nat) : Prop :=
  ∃ (idx α : Nat) (useSig : Bool), idx < 65536 ∧ α < 256 ∧
    M0_q40_900 (ev idx) ≥ 39 ∧
    let q' := if useSig then sig900Inv (ev idx) else ev idx
    (∀ k, k < 85 → PH60_from_q40_900 q' α (mu85 k) ≠ 0) ∧
    cntN40nz_q40_900 q' α ≤ 42

theorem x21_orbit_0x900_reduces_to_8_certified_slices (c : Coeff60) (hc : c.valid)
    (h900 : c.a3 = 0 ∧ c.a4 = 215)
    (hzf : ∀ k, k < 85 → c.ph (mu85 k) ≠ 0)
    (hM0 : cntM0 c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 ≥ 39)
    (hN40 : cntN40nz c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 ≤ 42) :
    SliceHit900 evalSliceQ_0 ∨ SliceHit900 evalSliceQ_1 ∨ SliceHit900 evalSliceQ_2 ∨ SliceHit900 evalSliceQ_3 ∨
    SliceHit900 evalSliceQ_4 ∨ SliceHit900 evalSliceQ_5 ∨ SliceHit900 evalSliceQ_6 ∨ SliceHit900 evalSliceQ_7 := by
  let inS : Nat → Bool := fun b => if b == 0 then false else (wtH_PH c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 b == 0)
  have hcard : sumNatPow2 8 0 (fun b => if inS b then 1 else 0) ≥ 39 := by
    have heq : sumNatPow2 8 0 (fun b => if inS b then 1 else 0) = cntM0 c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 := by
      unfold cntM0; apply sumNatPow2_congr; intro b _ _; dsimp only [inS]; cases b == 0 <;> simp
    omega
  rcases symplectic_noncoplanar_triangle_of_card_ge_39 inS rfl hcard with
    ⟨b1, b2, b3, hb1_1, hb1_2, hb2_1, hb2_2, hb3_1, hb3_2, hS1, hS2, hS3, hsy12, hsy13, hsy23, hsp3, hord12, hord13⟩
  have hw_of_S : ∀ b, 1 ≤ b → inS b = true → wtH_PH c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 b = 0 := fun b hb h => by
    dsimp only [inS] at h; simp only [beq_false_of_ne (by omega : b ≠ 0), Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h; exact h
  have hw1 := hw_of_S b1 hb1_1 hS1; have hw2 := hw_of_S b2 hb2_1 hS2; have hw3 := hw_of_S b3 hb3_1 hS3
  let w1 := path1 b1; let c1 := applyWordC w1 c; have hp1 := applyWordC_preserves w1 c hc h900 hzf
  have hb1a : applyWordB w1 b1 = 1 := by
    have h := all256_spec _ path1_sound b1 hb1_2; simp only [beq_false_of_ne (by omega : b1 ≠ 0), Bool.false_or, beq_iff_eq] at h; exact h
  let b2a := applyWordB w1 b2; let b3a := applyWordB w1 b3
  have hb2a_nz := applyWordB_nz w1 b2 hb2_1 hb2_2; have hb3a_nz := applyWordB_nz w1 b3 hb3_1 hb3_2
  have h1a_wt : wtH_PH c1.a0 c1.a1 c1.a2 c1.a3 c1.a4 c1.a5 c1.a6 c1.a7 1 = 0 := by rw [← hb1a, hp1.2.2.2.1 b1 hb1_1 hb1_2, hw1]
  have h2a_wt : wtH_PH c1.a0 c1.a1 c1.a2 c1.a3 c1.a4 c1.a5 c1.a6 c1.a7 b2a = 0 := by rw [hp1.2.2.2.1 b2 hb2_1 hb2_2, hw2]
  have h3a_wt : wtH_PH c1.a0 c1.a1 c1.a2 c1.a3 c1.a4 c1.a5 c1.a6 c1.a7 b3a = 0 := by rw [hp1.2.2.2.1 b3 hb3_1 hb3_2, hw3]
  have hps1 := applyWordB_preserves_symp_and_span w1 b1 b2 b3 hb1_2 hb2_2 hb3_2
  have hsy12a_eq : sympForm 1 b2a = sympForm b1 b2 := by rw [← hb1a]; exact hps1.1
  have hsy13a_eq : sympForm 1 b3a = sympForm b1 b3 := by rw [← hb1a]; exact (applyWordB_preserves_symp_and_span w1 b1 b3 b2 hb1_2 hb3_2 hb2_2).1
  have hsy23a_eq : sympForm b2a b3a = sympForm b2 b3 := (applyWordB_preserves_symp_and_span w1 b2 b3 b1 hb2_2 hb3_2 hb1_2).1
  have hsy12a : sympForm 1 b2a ≠ 0 := by rw [hsy12a_eq]; exact hsy12
  have hsp3a : inSpanF4 1 b2a b3a = false := by rw [← hb1a, hps1.2.1]; exact hsp3
  let w2 := path2 b2a; let c2 := applyWordC w2 c1; have hp2 := applyWordC_preserves w2 c1 hp1.1 hp1.2.1 hp1.2.2.1
  have hp2s := all256_spec _ path2_sound b2a hb2a_nz.2
  simp only [beq_false_of_ne hsy12a, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp2s
  let b2b := applyWordB w2 b2a; let b3b := applyWordB w2 b3a
  have hb3b_nz := applyWordB_nz w2 b3a hb3a_nz.1 hb3a_nz.2
  have h1b_wt : wtH_PH c2.a0 c2.a1 c2.a2 c2.a3 c2.a4 c2.a5 c2.a6 c2.a7 1 = 0 := by rw [← hp2s.1, hp2.2.2.2.1 1 (by omega) (by omega), h1a_wt]
  have h2b_wt : wtH_PH c2.a0 c2.a1 c2.a2 c2.a3 c2.a4 c2.a5 c2.a6 c2.a7 b2b = 0 := by rw [hp2.2.2.2.1 b2a hb2a_nz.1 hb2a_nz.2, h2a_wt]
  have h3b_wt : wtH_PH c2.a0 c2.a1 c2.a2 c2.a3 c2.a4 c2.a5 c2.a6 c2.a7 b3b = 0 := by rw [hp2.2.2.2.1 b3a hb3a_nz.1 hb3a_nz.2, h3a_wt]
  have hps2 := applyWordB_preserves_symp_and_span w2 1 b2a b3a (by omega) hb2a_nz.2 hb3a_nz.2
  have hsy12b_eq : sympForm 1 b2b = sympForm b1 b2 := by rw [← hp2s.1, hps2.1, hsy12a_eq]
  have hsy13b_eq : sympForm 1 b3b = sympForm b1 b3 := by rw [← hp2s.1, (applyWordB_preserves_symp_and_span w2 1 b3a b2a (by omega) hb3a_nz.2 hb2a_nz.2).1, hsy13a_eq]
  have hsy23b_eq : sympForm b2b b3b = sympForm b2 b3 := by rw [(applyWordB_preserves_symp_and_span w2 b2a b3a 1 hb2a_nz.2 hb3a_nz.2 (by omega)).1, hsy23a_eq]
  have hsy13b : sympForm 1 b3b ≠ 0 := by rw [hsy13b_eq]; exact hsy13
  have hsy23b : sympForm b2b b3b ≠ 0 := by rw [hsy23b_eq]; exact hsy23
  have hsp3b : inSpanF4 1 b2b b3b = false := by rw [← hp2s.1, hps2.2.1]; exact hsp3a
  have hord12b : ¬(sympOrd (sympForm 1 b2b) > sympOrd (sympForm 1 b3b)) := by rw [hsy12b_eq, hsy13b_eq]; omega
  have hord13b : ¬(sympOrd (sympForm 1 b3b) > sympOrd (sympForm b2b b3b)) := by rw [hsy13b_eq, hsy23b_eq]; omega
  let w3 := path3 b2b b3b; let c3 := applyWordC w3 c2; have hp3 := applyWordC_preserves w3 c2 hp2.1 hp2.2.1 hp2.2.2.1
  have hb2b_mem : b2b ∈ ([2, 32, 34] : List Nat) := by dsimp only [b2b]; rcases hp2s.2 with (h | h) | h <;> simp [h]
  have hp3s := all256_spec _ (List.all_eq_true.mp path3_sound b2b hb2b_mem) b3b hb3b_nz.2
  simp only [beq_false_of_ne hsy13b, beq_false_of_ne hsy23b, hsp3b, decide_eq_false hord12b, decide_eq_false hord13b, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hp3s
  let b3c := applyWordB w3 b3b
  have h1c_wt : wtH_PH c3.a0 c3.a1 c3.a2 c3.a3 c3.a4 c3.a5 c3.a6 c3.a7 1 = 0 := by rw [← hp3s.1.1, hp3.2.2.2.1 1 (by omega) (by omega), h1b_wt]
  have h2c_wt : wtH_PH c3.a0 c3.a1 c3.a2 c3.a3 c3.a4 c3.a5 c3.a6 c3.a7 b2b = 0 := by
    have hb2b_nz : 1 ≤ b2b ∧ b2b < 256 := by dsimp only [b2b]; rcases hp2s.2 with (h | h) | h <;> rw [h] <;> omega
    rw [← hp3s.1.2, hp3.2.2.2.1 b2b hb2b_nz.1 hb2b_nz.2, h2b_wt]
  have h3c_wt : wtH_PH c3.a0 c3.a1 c3.a2 c3.a3 c3.a4 c3.a5 c3.a6 c3.a7 b3c = 0 := by rw [hp3.2.2.2.1 b3b hb3b_nz.1 hb3b_nz.2, h3b_wt]
  have hc3_m0 : cntM0 c3.a0 c3.a1 c3.a2 c3.a3 c3.a4 c3.a5 c3.a6 c3.a7 ≥ 39 := by
    rw [hp3.2.2.2.2.1, hp2.2.2.2.2.1, hp1.2.2.2.2.1]; exact hM0
  have hc3_n40 : cntN40nz c3.a0 c3.a1 c3.a2 c3.a3 c3.a4 c3.a5 c3.a6 c3.a7 ≤ 42 := by
    rw [hp3.2.2.2.2.2, hp2.2.2.2.2.2, hp1.2.2.2.2.2]; exact hN40
  have hmem10 := mem_of_contains WITT10_LIST (1, b2b, applyWordB (path3 b2b b3b) b3b) hp3s.2
  simp only [WITT10_LIST, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem10
  have hfinish : ∀ (c' : Coeff60) (useSig : Bool), c'.valid → (c'.a3 = 0 ∧ c'.a4 = 215) →
      (∀ k, k < 85 → c'.ph (mu85 k) ≠ 0) →
      cntM0 c'.a0 c'.a1 c'.a2 c'.a3 c'.a4 c'.a5 c'.a6 c'.a7 ≥ 39 →
      cntN40nz c'.a0 c'.a1 c'.a2 c'.a3 c'.a4 c'.a5 c'.a6 c'.a7 ≤ 42 →
      let q := if useSig then sig900 (q40OfC c') else q40OfC c'
      ((wtH_q40_900 q 1 = 0 ∧ wtH_q40_900 q 2 = 0 ∧ wtH_q40_900 q 9 = 0) ∨
       (wtH_q40_900 q 1 = 0 ∧ wtH_q40_900 q 34 = 0 ∧ wtH_q40_900 q 37 = 0) ∨
       (wtH_q40_900 q 1 = 0 ∧ wtH_q40_900 q 2 = 0 ∧ wtH_q40_900 q 5 = 0) ∨
       (wtH_q40_900 q 1 = 0 ∧ wtH_q40_900 q 2 = 0 ∧ wtH_q40_900 q 4 = 0) ∨
       (wtH_q40_900 q 1 = 0 ∧ wtH_q40_900 q 2 = 0 ∧ wtH_q40_900 q 34 = 0) ∨
       (wtH_q40_900 q 1 = 0 ∧ wtH_q40_900 q 2 = 0 ∧ wtH_q40_900 q 35 = 0)) →
      SliceHit900 evalSliceQ_0 ∨ SliceHit900 evalSliceQ_1 ∨ SliceHit900 evalSliceQ_2 ∨ SliceHit900 evalSliceQ_3 ∨
      SliceHit900 evalSliceQ_4 ∨ SliceHit900 evalSliceQ_5 ∨ SliceHit900 evalSliceQ_6 ∨ SliceHit900 evalSliceQ_7 := by
    intro c' useSig hc' h900' hzf' hm0' hn40' q htri
    have hsp := sig900_props (q40OfC c') (q40OfC_lt40 c' hc')
    have hq_lt : q < 1 <<< 40 := by
      cases useSig
      · dsimp only [q]; simp only [Bool.false_eq_true, ↓reduceIte]; exact q40OfC_lt40 c' hc'
      · dsimp only [q]; simp only [↓reduceIte]; exact hsp.1
    have hq_m0 : M0_q40_900 q ≥ 39 := by
      cases useSig
      · dsimp only [q]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [← cntM0_eq_M0_q40_900 c' hc' h900']; exact hm0'
      · dsimp only [q]; simp only [↓reduceIte]; rw [hsp.2.2.2, ← cntM0_eq_M0_q40_900 c' hc' h900']; exact hm0'
    have hq'_eq : (if useSig then sig900Inv q else q) = q40OfC c' := by
      cases useSig
      · dsimp only [q]; simp only [Bool.false_eq_true, ↓reduceIte]
      · dsimp only [q]; simp only [↓reduceIte]; exact hsp.2.1
    have hq_zf : ∀ k, k < 85 → PH60_from_q40_900 (if useSig then sig900Inv q else q) (powFast c'.a6 64) (mu85 k) ≠ 0 := fun k hk => by
      rw [hq'_eq, ← ph60_eq_from_q40_900 c' hc' h900' (mu85 k) (expAt_lt256 _)]; exact hzf' k hk
    have hq_n40 : cntN40nz_q40_900 (if useSig then sig900Inv q else q) (powFast c'.a6 64) ≤ 42 := by
      rw [hq'_eq, ← cntN40nz_eq_q40_900 c' hc' h900']; exact hn40'
    rcases htri with ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht2, ht3⟩ | ⟨ht1, ht2, ht3⟩
    · rcases rref_complete_T0 q hq_lt ht1 ht2 ht3 with ⟨idx, hidx, hqe⟩ | ⟨idx, hidx, hqe⟩
      · exact Or.inl ⟨idx, powFast c'.a6 64, useSig, hidx, powFast_lt256 _ _, by rw [← hqe]; exact hq_m0, fun k hk => by rw [← hqe]; exact hq_zf k hk, by rw [← hqe]; exact hq_n40⟩
      · exact Or.inr (Or.inl ⟨idx, powFast c'.a6 64, useSig, hidx, powFast_lt256 _ _, by rw [← hqe]; exact hq_m0, fun k hk => by rw [← hqe]; exact hq_zf k hk, by rw [← hqe]; exact hq_n40⟩)
    · rcases rref_complete_T1 q hq_lt ht1 ht2 ht3 with ⟨idx, hidx, hqe⟩ | ⟨idx, hidx, hqe⟩
      · exact Or.inr (Or.inr (Or.inl ⟨idx, powFast c'.a6 64, useSig, hidx, powFast_lt256 _ _, by rw [← hqe]; exact hq_m0, fun k hk => by rw [← hqe]; exact hq_zf k hk, by rw [← hqe]; exact hq_n40⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨idx, powFast c'.a6 64, useSig, hidx, powFast_lt256 _ _, by rw [← hqe]; exact hq_m0, fun k hk => by rw [← hqe]; exact hq_zf k hk, by rw [← hqe]; exact hq_n40⟩)))
    · rcases rref_complete_T2 q hq_lt ht1 ht2 ht3 with ⟨idx, hidx, hqe⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨idx, powFast c'.a6 64, useSig, hidx, powFast_lt256 _ _, by rw [← hqe]; exact hq_m0, fun k hk => by rw [← hqe]; exact hq_zf k hk, by rw [← hqe]; exact hq_n40⟩))))
    · rcases rref_complete_T3 q hq_lt ht1 ht2 ht3 with ⟨idx, hidx, hqe⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨idx, powFast c'.a6 64, useSig, hidx, powFast_lt256 _ _, by rw [← hqe]; exact hq_m0, fun k hk => by rw [← hqe]; exact hq_zf k hk, by rw [← hqe]; exact hq_n40⟩)))))
    · rcases rref_complete_T4 q hq_lt ht1 ht2 ht3 with ⟨idx, hidx, hqe⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨idx, powFast c'.a6 64, useSig, hidx, powFast_lt256 _ _, by rw [← hqe]; exact hq_m0, fun k hk => by rw [← hqe]; exact hq_zf k hk, by rw [← hqe]; exact hq_n40⟩))))))
    · rcases rref_complete_T5 q hq_lt ht1 ht2 ht3 with ⟨idx, hidx, hqe⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨idx, powFast c'.a6 64, useSig, hidx, powFast_lt256 _ _, by rw [← hqe]; exact hq_m0, fun k hk => by rw [← hqe]; exact hq_zf k hk, by rw [← hqe]; exact hq_n40⟩))))))
  rcases hmem10 with ⟨_, hb2e, hb3e⟩ | ⟨_, hb2e, hb3e⟩ | ⟨_, hb2e, hb3e⟩ | ⟨_, hb2e, hb3e⟩ | ⟨_, hb2e, hb3e⟩ | ⟨_, hb2e, hb3e⟩ | ⟨_, hb2e, hb3e⟩ | ⟨_, hb2e, hb3e⟩ | ⟨_, hb2e, hb3e⟩ | ⟨_, hb2e, hb3e⟩
  · -- Witt triple (1, 2, 4) -> tgt [1, 2, 4] (use_sig=0)
    dsimp only [b3c, w3] at h3c_wt; rw [hb2e] at h2c_wt; rw [hb3e] at h3c_wt
    have hw_t0 : wtH_q40_900 (q40OfC c3) 1 = 0 := by rw [← wtH_PH_eq_wtH_q40_900 c3 hp3.1 hp3.2.1 1 (by omega)]; exact h1c_wt
    have hw_t1 : wtH_q40_900 (q40OfC c3) 2 = 0 := by rw [← wtH_PH_eq_wtH_q40_900 c3 hp3.1 hp3.2.1 2 (by omega)]; exact h2c_wt
    have hw_t2 : wtH_q40_900 (q40OfC c3) 4 = 0 := by rw [← wtH_PH_eq_wtH_q40_900 c3 hp3.1 hp3.2.1 4 (by omega)]; exact h3c_wt
    exact hfinish c3 false hp3.1 hp3.2.1 hp3.2.2.1 hc3_m0 hc3_n40 (Or.inr (Or.inr (Or.inr (Or.inl (⟨hw_t0, hw_t1, hw_t2⟩)))))
  · -- Witt triple (1, 2, 5) -> tgt [1, 2, 5] (use_sig=0)
    dsimp only [b3c, w3] at h3c_wt; rw [hb2e] at h2c_wt; rw [hb3e] at h3c_wt
    have hw_t0 : wtH_q40_900 (q40OfC c3) 1 = 0 := by rw [← wtH_PH_eq_wtH_q40_900 c3 hp3.1 hp3.2.1 1 (by omega)]; exact h1c_wt
    have hw_t1 : wtH_q40_900 (q40OfC c3) 2 = 0 := by rw [← wtH_PH_eq_wtH_q40_900 c3 hp3.1 hp3.2.1 2 (by omega)]; exact h2c_wt
    have hw_t2 : wtH_q40_900 (q40OfC c3) 5 = 0 := by rw [← wtH_PH_eq_wtH_q40_900 c3 hp3.1 hp3.2.1 5 (by omega)]; exact h3c_wt
    exact hfinish c3 false hp3.1 hp3.2.1 hp3.2.2.1 hc3_m0 hc3_n40 (Or.inr (Or.inr (Or.inl (⟨hw_t0, hw_t1, hw_t2⟩))))
  · -- Witt triple (1, 2, 9) -> tgt [1, 2, 9] (use_sig=0)
    dsimp only [b3c, w3] at h3c_wt; rw [hb2e] at h2c_wt; rw [hb3e] at h3c_wt
    have hw_t0 : wtH_q40_900 (q40OfC c3) 1 = 0 := by rw [← wtH_PH_eq_wtH_q40_900 c3 hp3.1 hp3.2.1 1 (by omega)]; exact h1c_wt
    have hw_t1 : wtH_q40_900 (q40OfC c3) 2 = 0 := by rw [← wtH_PH_eq_wtH_q40_900 c3 hp3.1 hp3.2.1 2 (by omega)]; exact h2c_wt
    have hw_t2 : wtH_q40_900 (q40OfC c3) 9 = 0 := by rw [← wtH_PH_eq_wtH_q40_900 c3 hp3.1 hp3.2.1 9 (by omega)]; exact h3c_wt
    exact hfinish c3 false hp3.1 hp3.2.1 hp3.2.2.1 hc3_m0 hc3_n40 (Or.inl (⟨hw_t0, hw_t1, hw_t2⟩))
  · -- Witt triple (1, 2, 33) -> tgt [1, 2, 4] (use_sig=1)
    dsimp only [b3c, w3] at h3c_wt; rw [hb2e] at h2c_wt; rw [hb3e] at h3c_wt
    let c5 := applyWordC [1, 0, 6, 15, 0, 9, 0, 15, 0, 8, 0, 8, 0, 7, 0, 8] c3; have h5 := applyWordC_preserves [1, 0, 6, 15, 0, 9, 0, 15, 0, 8, 0, 8, 0, 7, 0, 8] c3 hp3.1 hp3.2.1 hp3.2.2.1
    have hsp := sig900_props (q40OfC c5) (q40OfC_lt40 c5 h5.1)
    have hq_of : ∀ b, 1 ≤ b → b < 256 → wtH_PH c3.a0 c3.a1 c3.a2 c3.a3 c3.a4 c3.a5 c3.a6 c3.a7 b = 0 → wtH_q40_900 (sig900 (q40OfC c5)) (mulFast 214 (sqFast (applyWordB [1, 0, 6, 15, 0, 9, 0, 15, 0, 8, 0, 8, 0, 7, 0, 8] b))) = 0 := by
      intro b hb1 hb2 hwb
      have hw_nz := applyWordB_nz [1, 0, 6, 15, 0, 9, 0, 15, 0, 8, 0, 8, 0, 7, 0, 8] b hb1 hb2
      rw [hsp.2.2.1 _ hw_nz.1 hw_nz.2, ← wtH_PH_eq_wtH_q40_900 c5 h5.1 h5.2.1 _ hw_nz.2, h5.2.2.2.1 b hb1 hb2, hwb]
    have hw_t0 : wtH_q40_900 (sig900 (q40OfC c5)) 1 = 0 := by
      rw [show (1 : Nat) = mulFast 214 (sqFast (applyWordB [1, 0, 6, 15, 0, 9, 0, 15, 0, 8, 0, 8, 0, 7, 0, 8] 33)) from by decide]
      exact hq_of 33 (by omega) (by omega) h3c_wt
    have hw_t1 : wtH_q40_900 (sig900 (q40OfC c5)) 2 = 0 := by
      rw [show (2 : Nat) = mulFast 214 (sqFast (applyWordB [1, 0, 6, 15, 0, 9, 0, 15, 0, 8, 0, 8, 0, 7, 0, 8] 1)) from by decide]
      exact hq_of 1 (by omega) (by omega) h1c_wt
    have hw_t2 : wtH_q40_900 (sig900 (q40OfC c5)) 4 = 0 := by
      rw [show (4 : Nat) = mulFast 214 (sqFast (applyWordB [1, 0, 6, 15, 0, 9, 0, 15, 0, 8, 0, 8, 0, 7, 0, 8] 2)) from by decide]
      exact hq_of 2 (by omega) (by omega) h2c_wt
    exact hfinish c5 true h5.1 h5.2.1 h5.2.2.1 (by rw [h5.2.2.2.2.1]; exact hc3_m0) (by rw [h5.2.2.2.2.2]; exact hc3_n40) (Or.inr (Or.inr (Or.inr (Or.inl (⟨hw_t0, hw_t1, hw_t2⟩)))))
  · -- Witt triple (1, 2, 34) -> tgt [1, 2, 34] (use_sig=0)
    dsimp only [b3c, w3] at h3c_wt; rw [hb2e] at h2c_wt; rw [hb3e] at h3c_wt
    have hw_t0 : wtH_q40_900 (q40OfC c3) 1 = 0 := by rw [← wtH_PH_eq_wtH_q40_900 c3 hp3.1 hp3.2.1 1 (by omega)]; exact h1c_wt
    have hw_t1 : wtH_q40_900 (q40OfC c3) 2 = 0 := by rw [← wtH_PH_eq_wtH_q40_900 c3 hp3.1 hp3.2.1 2 (by omega)]; exact h2c_wt
    have hw_t2 : wtH_q40_900 (q40OfC c3) 34 = 0 := by rw [← wtH_PH_eq_wtH_q40_900 c3 hp3.1 hp3.2.1 34 (by omega)]; exact h3c_wt
    exact hfinish c3 false hp3.1 hp3.2.1 hp3.2.2.1 hc3_m0 hc3_n40 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hw_t0, hw_t1, hw_t2⟩))))))
  · -- Witt triple (1, 2, 35) -> tgt [1, 2, 35] (use_sig=0)
    dsimp only [b3c, w3] at h3c_wt; rw [hb2e] at h2c_wt; rw [hb3e] at h3c_wt
    have hw_t0 : wtH_q40_900 (q40OfC c3) 1 = 0 := by rw [← wtH_PH_eq_wtH_q40_900 c3 hp3.1 hp3.2.1 1 (by omega)]; exact h1c_wt
    have hw_t1 : wtH_q40_900 (q40OfC c3) 2 = 0 := by rw [← wtH_PH_eq_wtH_q40_900 c3 hp3.1 hp3.2.1 2 (by omega)]; exact h2c_wt
    have hw_t2 : wtH_q40_900 (q40OfC c3) 35 = 0 := by rw [← wtH_PH_eq_wtH_q40_900 c3 hp3.1 hp3.2.1 35 (by omega)]; exact h3c_wt
    exact hfinish c3 false hp3.1 hp3.2.1 hp3.2.2.1 hc3_m0 hc3_n40 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hw_t0, hw_t1, hw_t2⟩))))))
  · -- Witt triple (1, 32, 38) -> tgt [1, 2, 9] (use_sig=1)
    dsimp only [b3c, w3] at h3c_wt; rw [hb2e] at h2c_wt; rw [hb3e] at h3c_wt
    let c5 := applyWordC [5, 0, 4, 0, 16, 8, 0, 15, 0, 8, 0] c3; have h5 := applyWordC_preserves [5, 0, 4, 0, 16, 8, 0, 15, 0, 8, 0] c3 hp3.1 hp3.2.1 hp3.2.2.1
    have hsp := sig900_props (q40OfC c5) (q40OfC_lt40 c5 h5.1)
    have hq_of : ∀ b, 1 ≤ b → b < 256 → wtH_PH c3.a0 c3.a1 c3.a2 c3.a3 c3.a4 c3.a5 c3.a6 c3.a7 b = 0 → wtH_q40_900 (sig900 (q40OfC c5)) (mulFast 214 (sqFast (applyWordB [5, 0, 4, 0, 16, 8, 0, 15, 0, 8, 0] b))) = 0 := by
      intro b hb1 hb2 hwb
      have hw_nz := applyWordB_nz [5, 0, 4, 0, 16, 8, 0, 15, 0, 8, 0] b hb1 hb2
      rw [hsp.2.2.1 _ hw_nz.1 hw_nz.2, ← wtH_PH_eq_wtH_q40_900 c5 h5.1 h5.2.1 _ hw_nz.2, h5.2.2.2.1 b hb1 hb2, hwb]
    have hw_t0 : wtH_q40_900 (sig900 (q40OfC c5)) 1 = 0 := by
      rw [show (1 : Nat) = mulFast 214 (sqFast (applyWordB [5, 0, 4, 0, 16, 8, 0, 15, 0, 8, 0] 1)) from by decide]
      exact hq_of 1 (by omega) (by omega) h1c_wt
    have hw_t1 : wtH_q40_900 (sig900 (q40OfC c5)) 2 = 0 := by
      rw [show (2 : Nat) = mulFast 214 (sqFast (applyWordB [5, 0, 4, 0, 16, 8, 0, 15, 0, 8, 0] 32)) from by decide]
      exact hq_of 32 (by omega) (by omega) h2c_wt
    have hw_t2 : wtH_q40_900 (sig900 (q40OfC c5)) 9 = 0 := by
      rw [show (9 : Nat) = mulFast 214 (sqFast (applyWordB [5, 0, 4, 0, 16, 8, 0, 15, 0, 8, 0] 38)) from by decide]
      exact hq_of 38 (by omega) (by omega) h3c_wt
    exact hfinish c5 true h5.1 h5.2.1 h5.2.2.1 (by rw [h5.2.2.2.2.1]; exact hc3_m0) (by rw [h5.2.2.2.2.2]; exact hc3_n40) (Or.inl (⟨hw_t0, hw_t1, hw_t2⟩))
  · -- Witt triple (1, 34, 37) -> tgt [1, 34, 37] (use_sig=0)
    dsimp only [b3c, w3] at h3c_wt; rw [hb2e] at h2c_wt; rw [hb3e] at h3c_wt
    have hw_t0 : wtH_q40_900 (q40OfC c3) 1 = 0 := by rw [← wtH_PH_eq_wtH_q40_900 c3 hp3.1 hp3.2.1 1 (by omega)]; exact h1c_wt
    have hw_t1 : wtH_q40_900 (q40OfC c3) 34 = 0 := by rw [← wtH_PH_eq_wtH_q40_900 c3 hp3.1 hp3.2.1 34 (by omega)]; exact h2c_wt
    have hw_t2 : wtH_q40_900 (q40OfC c3) 37 = 0 := by rw [← wtH_PH_eq_wtH_q40_900 c3 hp3.1 hp3.2.1 37 (by omega)]; exact h3c_wt
    exact hfinish c3 false hp3.1 hp3.2.1 hp3.2.2.1 hc3_m0 hc3_n40 (Or.inr (Or.inl (⟨hw_t0, hw_t1, hw_t2⟩)))
  · -- Witt triple (1, 34, 48) -> tgt [1, 2, 34] (use_sig=1)
    dsimp only [b3c, w3] at h3c_wt; rw [hb2e] at h2c_wt; rw [hb3e] at h3c_wt
    let c5 := applyWordC [4, 0, 5, 2, 0, 1, 0, 16, 0, 15] c3; have h5 := applyWordC_preserves [4, 0, 5, 2, 0, 1, 0, 16, 0, 15] c3 hp3.1 hp3.2.1 hp3.2.2.1
    have hsp := sig900_props (q40OfC c5) (q40OfC_lt40 c5 h5.1)
    have hq_of : ∀ b, 1 ≤ b → b < 256 → wtH_PH c3.a0 c3.a1 c3.a2 c3.a3 c3.a4 c3.a5 c3.a6 c3.a7 b = 0 → wtH_q40_900 (sig900 (q40OfC c5)) (mulFast 214 (sqFast (applyWordB [4, 0, 5, 2, 0, 1, 0, 16, 0, 15] b))) = 0 := by
      intro b hb1 hb2 hwb
      have hw_nz := applyWordB_nz [4, 0, 5, 2, 0, 1, 0, 16, 0, 15] b hb1 hb2
      rw [hsp.2.2.1 _ hw_nz.1 hw_nz.2, ← wtH_PH_eq_wtH_q40_900 c5 h5.1 h5.2.1 _ hw_nz.2, h5.2.2.2.1 b hb1 hb2, hwb]
    have hw_t0 : wtH_q40_900 (sig900 (q40OfC c5)) 1 = 0 := by
      rw [show (1 : Nat) = mulFast 214 (sqFast (applyWordB [4, 0, 5, 2, 0, 1, 0, 16, 0, 15] 34)) from by decide]
      exact hq_of 34 (by omega) (by omega) h2c_wt
    have hw_t1 : wtH_q40_900 (sig900 (q40OfC c5)) 2 = 0 := by
      rw [show (2 : Nat) = mulFast 214 (sqFast (applyWordB [4, 0, 5, 2, 0, 1, 0, 16, 0, 15] 48)) from by decide]
      exact hq_of 48 (by omega) (by omega) h3c_wt
    have hw_t2 : wtH_q40_900 (sig900 (q40OfC c5)) 34 = 0 := by
      rw [show (34 : Nat) = mulFast 214 (sqFast (applyWordB [4, 0, 5, 2, 0, 1, 0, 16, 0, 15] 1)) from by decide]
      exact hq_of 1 (by omega) (by omega) h1c_wt
    exact hfinish c5 true h5.1 h5.2.1 h5.2.2.1 (by rw [h5.2.2.2.2.1]; exact hc3_m0) (by rw [h5.2.2.2.2.2]; exact hc3_n40) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨hw_t0, hw_t1, hw_t2⟩))))))
  · -- Witt triple (1, 34, 51) -> tgt [1, 2, 5] (use_sig=1)
    dsimp only [b3c, w3] at h3c_wt; rw [hb2e] at h2c_wt; rw [hb3e] at h3c_wt
    let c5 := applyWordC [1, 0, 13, 0, 8, 12, 0, 5, 0, 12, 9, 0, 1, 0, 16, 0, 8] c3; have h5 := applyWordC_preserves [1, 0, 13, 0, 8, 12, 0, 5, 0, 12, 9, 0, 1, 0, 16, 0, 8] c3 hp3.1 hp3.2.1 hp3.2.2.1
    have hsp := sig900_props (q40OfC c5) (q40OfC_lt40 c5 h5.1)
    have hq_of : ∀ b, 1 ≤ b → b < 256 → wtH_PH c3.a0 c3.a1 c3.a2 c3.a3 c3.a4 c3.a5 c3.a6 c3.a7 b = 0 → wtH_q40_900 (sig900 (q40OfC c5)) (mulFast 214 (sqFast (applyWordB [1, 0, 13, 0, 8, 12, 0, 5, 0, 12, 9, 0, 1, 0, 16, 0, 8] b))) = 0 := by
      intro b hb1 hb2 hwb
      have hw_nz := applyWordB_nz [1, 0, 13, 0, 8, 12, 0, 5, 0, 12, 9, 0, 1, 0, 16, 0, 8] b hb1 hb2
      rw [hsp.2.2.1 _ hw_nz.1 hw_nz.2, ← wtH_PH_eq_wtH_q40_900 c5 h5.1 h5.2.1 _ hw_nz.2, h5.2.2.2.1 b hb1 hb2, hwb]
    have hw_t0 : wtH_q40_900 (sig900 (q40OfC c5)) 1 = 0 := by
      rw [show (1 : Nat) = mulFast 214 (sqFast (applyWordB [1, 0, 13, 0, 8, 12, 0, 5, 0, 12, 9, 0, 1, 0, 16, 0, 8] 51)) from by decide]
      exact hq_of 51 (by omega) (by omega) h3c_wt
    have hw_t1 : wtH_q40_900 (sig900 (q40OfC c5)) 2 = 0 := by
      rw [show (2 : Nat) = mulFast 214 (sqFast (applyWordB [1, 0, 13, 0, 8, 12, 0, 5, 0, 12, 9, 0, 1, 0, 16, 0, 8] 1)) from by decide]
      exact hq_of 1 (by omega) (by omega) h1c_wt
    have hw_t2 : wtH_q40_900 (sig900 (q40OfC c5)) 5 = 0 := by
      rw [show (5 : Nat) = mulFast 214 (sqFast (applyWordB [1, 0, 13, 0, 8, 12, 0, 5, 0, 12, 9, 0, 1, 0, 16, 0, 8] 34)) from by decide]
      exact hq_of 34 (by omega) (by omega) h2c_wt
    exact hfinish c5 true h5.1 h5.2.1 h5.2.2.1 (by rw [h5.2.2.2.2.1]; exact hc3_m0) (by rw [h5.2.2.2.2.2]; exact hc3_n40) (Or.inr (Or.inr (Or.inl (⟨hw_t0, hw_t1, hw_t2⟩))))

end APN8X21Orbit0x900Reduction

#print axioms APN8X21Orbit0x900Reduction.x21_orbit_0x900_reduces_to_8_certified_slices
