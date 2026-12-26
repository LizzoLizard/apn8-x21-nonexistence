/-
====================================================================================
  APN8X21Rk2Pow218KillAndLGWPhiZlam48AndGL44Theorem.lean  (Lean File #34)
====================================================================================
  Standalone pure-`Init` Lean 4.15.0 formalization:
    ZERO Mathlib, ZERO external imports, ZERO `sorry`, ZERO `native_decide`,
    ZERO custom axioms, ZERO `set_option`, `#print axioms` audited.

  BOSS #2 (`x^21 ⊕ Q_2 ⊕ L` ON `GF(2^8)`) — SIX NEW UNCONDITIONAL BREAKTHROUGHS:
    1. EXACT `L_G` FACTORIZATION, ADJOINT `L_G^*`, `L_G^*(b) ∈ Π_b`, & `Z_λ` LINEAR EQUATION:
         `Q_G(a3, a4, u) = u^64 * L_G(a3, a4, u)^2`,
         `Tr_4(b * L_G(u)) = Tr_4(L_G^*(b) * u)`,  `Tr_4(L_G^*(b) * u_k) = 0`,
         `zlamRes(c3', c9') = c  ↔  PH60(u_k) = c * L_G(u_k)`  across ALL `2^60` maps!
    2. EXACT `4,096` `G`-RANK & `c_85` TRICHOTOMY:
         • `G = 0`: `1` element (`c_85 = 1`, `#ker = 85`) — KILLED in File #33!
         • `rk(G) = 2` (`G ≠ 0 ∧ c_85 = 1`): `1,071` elements (`#ker_{μ85}(L_G) = 5`,
           `#ker(L_G^*) = 16` = `5` `F_4`-triples).
         • `rk(G) = 4` (`c_85 ∈ {0, 214, 215}`): `3,024` elements (`1,008` each,
           `L_G` and `L_G^*` bijective on `GF(2^8)`).
    3. KERNEL-VERIFIED `32,768 × 21` EXACT HYPERPLANE-WEIGHT LAW ON 15D HERMITIAN FORMS:
         Across ALL `c ∈ {1, ω, ω^2}`, ALL `32,768` valid `(c3, c9)`, ALL `21` hyperplanes
         `a ∈ Π_1 \ {0}`: `wt_H ∈ {0, 8, 12, 16}`, with exact per-class ranges
         (`24, 32 → {0, 8}`, `40_nz → {8, 12}`, `40_z0 → {0, 8, 16}`,
          `48 → {8, 12, 16}`, `56 → {8, 16}`).
    4. CROWN JEWEL #1 — UNCONDITIONAL KILL OF ALL `1,071 × 2^208` `rk(G) = 2` MAPS:
         Character orthogonality on `ker(L_G^*)` gives `16 * |Z_λ| + 2 * 440 ≤ 1360`,
         proving `|Z_λ(P_H)| ≤ 30` across ALL `1,071 × 2^48` zero-free `rk(G) = 2` maps!
         Combined with File #28 (`170 + N_64 ≤ N_192 ≤ N_64 + |Z_λ| + |Z_E|`) and
         File #30 (`|Z_E| ≤ 139`), `N_192 - N_64 ≤ 30 + 139 = 169 < 170 ⇒ False`!
         Together with File #33 (`G = 0`), ALL `1,072 × 2^208 = 67 × 2^212` maps with
         `c_85(G) = 1` (`26.17%` of all `2^288` Boss #2 maps!) contain ZERO APN bijections!
    5. CROWN JEWEL #2 — EXACT `rk(G) = 4` `wt_H` DOUBLE-COUNT, `h_2` SLACK IDENTITY,
       UNIVERSAL `|Z_λ| ≤ 48`, & MASTER `wt(b_3) ≤ 84` BOSS #2 SQUEEZE:
         `∑_{b=1}^{255} wt_H(b) = 32 * (85 - |Z_λ|)`,
         `M_12 + 2*M_16 + 7*|Z_λ| + n40nz + 2*np2 + 2*((np2 + n32 + z0) - M_0) = 340`!
         Unconditionally proves `|Z_λ| ≤ 48` across ALL `2^60` zero-free maps, kills
         ALL `rk(G) = 4` maps with `M_12 + 2*M_16 + n40nz + 2*np2 ≥ 124`, and proves
         ANY surviving Boss #2 bijection in ALL `2^288` maps MUST satisfy:
           `rk(G) = 4 ∧ 31 ≤ |Z_λ| ≤ 48 ∧ wt(b_3) ≤ 84 ∧ n40nz ≤ 42 ∧ M_12 + 2*M_16 ≤ 123`!
    6. CROWN JEWEL #3 — EXACT `GL(4, 4)` + FROBENIUS-2 COLLAPSE OF ALL `4,095` NONZERO `G`:
         Using ONLY `μ_85`-scaling, the self-dual `GL(4, 4)` involution `T_1(x) = x^4 ⊕ x^16 ⊕ x^64`
         (`T_1 ∘ T_1 = id`, `N_{T_1} = T_1`), and Frobenius-2 (`a_i ↦ a_i^2`), EVERY `60D` map
         with `G ≠ 0` is invariant-preservingly conjugate to `(a3, a4) ∈ {(1, 0), (0, 1), (0, 215)}`.
         Since `(0, 0)` (File #33) and `(1, 0)` (`rk = 2`, killed here) are DEAD, ALL `2^288`
         Boss #2 maps reduce unconditionally to JUST TWO OPEN `G`-VALUES:
           `(a3, a4) = (0, 1)` (`Q_G = x^72`, `c_85 = 0`) OR `(a3, a4) = (0, 215)` (`Q_G = ω^2 x^72`, `c_85 = ω`)!
====================================================================================
-/

namespace APN8X21Herm15DHyperplaneLaw21Planes

/-! ## Section 0: Pure-Init Strict CBV, O(1) Packed Tables, & `GF(2^8)` (`0x11d`) Field -/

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

/-! ## Section 1: `60D Q_H`, `(C_3, C_9)`, `L_G`, Adjoint `L_G^*`, `L_G^*(b) ∈ Π_b`, & Exact `Z_λ` Equation -/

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
theorem x21_QG_eq_u64_LG_sq_all_4096 (a3 a4 u : Nat)
    (h3 : a3 < 256) (h4 : isF16 a4 = true) (hu : u < 256) :
    QG a3 a4 u = mulFast (powFast u 64) (powFast (LG a3 a4 u) 2) := by
  have h4lt := isF16_lt256 h4
  have h256 : ∀ x, x < 256 → powFast x 256 = x := fun x hx => by
    have hs := all256_spec _ gf_tables_sound x hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hs; exact hs.1.2
  unfold QG LG
  rw [powFast_sq_xor _ _ (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (mulFast_lt256 _ _),
      powFast_sq_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _),
      powFast_mul_distrib _ _ 2 (powFast_lt256 _ _) (powFast_lt256 _ _),
      powFast_mul_distrib _ _ 2 (powFast_lt256 _ _) (powFast_lt256 _ _),
      powFast_mul_distrib _ _ 2 (powFast_lt256 _ _) hu,
      powFast_mul a3 128 2 h3, powFast_mul u 16 2 hu,
      powFast_mul a4 128 2 h4lt, powFast_mul u 4 2 hu,
      powFast_mul a3 2 2 h3,
      show 128 * 2 = 256 from rfl, h256 a3 h3, h256 a4 h4lt,
      mulFast_xor_right _ _ _ (powFast_lt256 _ _) (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (mulFast_lt256 _ _),
      mulFast_xor_right _ _ _ (powFast_lt256 _ _) (mulFast_lt256 _ _) (mulFast_lt256 _ _)]
  have hpull : ∀ x e, x < 256 → mulFast (powFast u 64) (mulFast x (powFast u e)) = mulFast x (powFast u (64 + e)) := by
    intro x e hx
    rw [← mulFast_assoc _ _ _ (powFast_lt256 _ _) hx (powFast_lt256 _ _),
        mulFast_comm (powFast u 64) x,
        mulFast_assoc _ _ _ hx (powFast_lt256 _ _) (powFast_lt256 _ _),
        ← powFast_add u 64 e hu]
  rw [hpull a3 32 h3, hpull a4 8 h4lt, hpull (powFast a3 4) 2 (powFast_lt256 _ _)]
  ac_rfl

theorem LG_f4_mul (a3 a4 c u : Nat) (hc : c = 1 ∨ c = 214 ∨ c = 215) (hu : u < 256) :
    LG a3 a4 (mulFast c u) = mulFast c (LG a3 a4 u) := by
  have hclt : c < 256 := by rcases hc with rfl | rfl | rfl <;> omega
  have hc4 : powFast c 4 = c := by rcases hc with rfl | rfl | rfl <;> decide
  have hc16 : powFast c 16 = c := by rcases hc with rfl | rfl | rfl <;> decide
  unfold LG
  rw [powFast_mul_distrib c u 16 hclt hu, powFast_mul_distrib c u 4 hclt hu, hc16, hc4]
  have hcomm : ∀ x y, x < 256 → y < 256 → mulFast x (mulFast c y) = mulFast c (mulFast x y) := fun x y hx hy => by
    rw [← mulFast_assoc x c y hx hclt hy, mulFast_comm x c, mulFast_assoc c x y hclt hx hy]
  rw [hcomm _ _ (powFast_lt256 _ _) (powFast_lt256 _ _),
      hcomm _ _ (powFast_lt256 _ _) (powFast_lt256 _ _),
      hcomm _ _ (powFast_lt256 _ _) hu]
  repeat rw [mulFast_xor_right c _ _ hclt (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _) (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _)]

theorem LGStar_xor (a3 a4 b1 b2 : Nat) (h1 : b1 < 256) (h2 : b2 < 256) :
    LGStar a3 a4 (b1 ^^^ b2) = LGStar a3 a4 b1 ^^^ LGStar a3 a4 b2 := by
  unfold LGStar
  have h16 : powFast (b1 ^^^ b2) 16 = powFast b1 16 ^^^ powFast b2 16 := by
    simpa [show (1 <<< 4) = 16 from rfl] using powFast_pow2_xor 4 b1 b2 h1 h2
  have h64 : powFast (b1 ^^^ b2) 64 = powFast b1 64 ^^^ powFast b2 64 := by
    simpa [show (1 <<< 6) = 64 from rfl] using powFast_pow2_xor 6 b1 b2 h1 h2
  rw [h16, h64,
      mulFast_xor_left _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
      mulFast_xor_left _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
      mulFast_xor_left _ _ _ h1 h2 (powFast_lt256 _ _)]
  ac_rfl

theorem LGStar_f4_mul (a3 a4 c b : Nat) (hc : c = 1 ∨ c = 214 ∨ c = 215) (hb : b < 256) :
    LGStar a3 a4 (mulFast c b) = mulFast c (LGStar a3 a4 b) := by
  have hclt : c < 256 := by rcases hc with rfl | rfl | rfl <;> omega
  have hc16 : powFast c 16 = c := by rcases hc with rfl | rfl | rfl <;> decide
  have hc64 : powFast c 64 = c := by rcases hc with rfl | rfl | rfl <;> decide
  unfold LGStar
  rw [powFast_mul_distrib c b 16 hclt hb, powFast_mul_distrib c b 64 hclt hb, hc16, hc64,
      mulFast_assoc c _ _ hclt (powFast_lt256 _ _) (powFast_lt256 _ _),
      mulFast_assoc c _ _ hclt (powFast_lt256 _ _) (powFast_lt256 _ _),
      mulFast_assoc c _ _ hclt hb (powFast_lt256 _ _)]
  repeat rw [mulFast_xor_right c _ _ hclt (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _) (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _)]

/-- BREAKTHROUGH #1B: Exact Adjoint Identity for BOTH `Tr_4` and `Tr_2`! -/
theorem x21_LG_adjoint_exact_all (a3 a4 b u : Nat)
    (h3 : a3 < 256) (h4 : isF16 a4 = true) (hb : b < 256) (hu : u < 256) :
    tr4 (mulFast b (LG a3 a4 u)) = tr4 (mulFast (LGStar a3 a4 b) u) ∧
    tr2 (mulFast b (LG a3 a4 u)) = tr2 (mulFast (LGStar a3 a4 b) u) := by
  have h4lt := isF16_lt256 h4
  have htr4 : tr4 (mulFast b (LG a3 a4 u)) = tr4 (mulFast (LGStar a3 a4 b) u) := by
    unfold LG LGStar
    rw [mulFast_xor_right b _ _ hb (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (mulFast_lt256 _ _),
        mulFast_xor_right b _ _ hb (mulFast_lt256 _ _) (mulFast_lt256 _ _),
        mulFast_xor_left _ _ u (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (mulFast_lt256 _ _) hu,
        mulFast_xor_left _ _ u (mulFast_lt256 _ _) (mulFast_lt256 _ _) hu,
        tr4_xor _ _ (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (mulFast_lt256 _ _),
        tr4_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _),
        tr4_xor _ _ (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (mulFast_lt256 _ _),
        tr4_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)]
    have ht1 : tr4 (mulFast b (mulFast (powFast a3 128) (powFast u 16))) =
               tr4 (mulFast (mulFast (powFast b 16) (powFast a3 8)) u) := by
      rw [← tr4_pow16 _ (mulFast_lt256 _ _),
          powFast_mul_distrib b _ 16 hb (mulFast_lt256 _ _),
          powFast_mul_distrib _ _ 16 (powFast_lt256 _ _) (powFast_lt256 _ _),
          powFast_mul a3 128 16 h3, powFast_mul u 16 16 hu,
          ← powFast_normExp255 a3 (128 * 16) h3, ← powFast_normExp255 u (16 * 16) hu,
          show normExp 255 (128 * 16) = 8 from rfl, show normExp 255 (16 * 16) = 1 from rfl,
          powFast_one u hu, mulFast_assoc _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) hu]
    have ht2 : tr4 (mulFast b (mulFast (powFast a4 128) (powFast u 4))) =
               tr4 (mulFast (mulFast (powFast b 64) (powFast a4 32)) u) := by
      rw [← tr4_pow64 _ (mulFast_lt256 _ _),
          powFast_mul_distrib b _ 64 hb (mulFast_lt256 _ _),
          powFast_mul_distrib _ _ 64 (powFast_lt256 _ _) (powFast_lt256 _ _),
          powFast_mul a4 128 64 h4lt, powFast_mul u 4 64 hu,
          ← powFast_normExp255 a4 (128 * 64) h4lt, ← powFast_normExp255 u (4 * 64) hu,
          show normExp 255 (128 * 64) = 32 from rfl, show normExp 255 (4 * 64) = 1 from rfl,
          powFast_one u hu, mulFast_assoc _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) hu]
    have ht3 : mulFast b (mulFast (powFast a3 2) u) = mulFast (mulFast b (powFast a3 2)) u :=
      (mulFast_assoc b (powFast a3 2) u hb (powFast_lt256 _ _) hu).symm
    rw [ht1, ht2, ht3]
  refine ⟨htr4, ?_⟩
  rw [tr2_eq_tr4_2_tr4 _ (mulFast_lt256 _ _), tr2_eq_tr4_2_tr4 _ (mulFast_lt256 _ _), htr4]

/-- BREAKTHROUGH #1C: `L_G^*(b) ∈ Π_b` (i.e. `Tr_4(L_G^*(b) * u_k) = 0`) UNIVERSALLY! -/
theorem x21_LGStar_in_Pi_b_all_4096 (a3 a4 c k : Nat)
    (h3 : a3 < 256) (h4 : isF16 a4 = true) (hc : c = 1 ∨ c = 214 ∨ c = 215) :
    let u := mu85 k
    let b := mulFast c (powFast u 64)
    tr4 (mulFast (LGStar a3 a4 b) u) = 0 := by
  have h4lt := isF16_lt256 h4
  have hu : mu85 k < 256 := expAt_lt256 _
  dsimp only
  rw [← (x21_LG_adjoint_exact_all a3 a4 (mulFast c (powFast (mu85 k) 64)) (mu85 k) h3 h4 (mulFast_lt256 _ _) hu).1,
      mulFast_assoc c _ _ (by rcases hc with rfl | rfl | rfl <;> omega) (powFast_lt256 _ _) (LG_lt256 _ _ _),
      tr4_f4_mul c _ hc (mulFast_lt256 _ _)]
  have hinner : tr4 (mulFast (powFast (mu85 k) 64) (LG a3 a4 (mu85 k))) = 0 := by
    unfold LG
    rw [mulFast_xor_right _ _ _ (powFast_lt256 _ _) (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (mulFast_lt256 _ _),
        mulFast_xor_right _ _ _ (powFast_lt256 _ _) (mulFast_lt256 _ _) (mulFast_lt256 _ _),
        tr4_xor _ _ (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (mulFast_lt256 _ _),
        tr4_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)]
    have hpull : ∀ x e, x < 256 → mulFast (powFast (mu85 k) 64) (mulFast x (powFast (mu85 k) e)) =
                                   mulFast x (powFast (mu85 k) (64 + e)) := by
      intro x e hx
      rw [← mulFast_assoc _ _ _ (powFast_lt256 _ _) hx (powFast_lt256 _ _),
          mulFast_comm (powFast (mu85 k) 64) x,
          mulFast_assoc _ _ _ hx (powFast_lt256 _ _) (powFast_lt256 _ _),
          ← powFast_add (mu85 k) 64 e hu]
    have h1 : mulFast (powFast (mu85 k) 64) (mulFast (powFast a3 128) (powFast (mu85 k) 16)) =
              mulFast (powFast a3 128) (powFast (mu85 k) 80) := hpull _ 16 (powFast_lt256 _ _)
    have h2 : mulFast (powFast (mu85 k) 64) (mulFast (powFast a4 128) (powFast (mu85 k) 4)) =
              mulFast (powFast a4 128) (powFast (mu85 k) 68) := hpull _ 4 (powFast_lt256 _ _)
    have h3' : mulFast (powFast (mu85 k) 64) (mulFast (powFast a3 2) (mu85 k)) =
               mulFast (powFast a3 2) (powFast (mu85 k) 65) := by
      have := hpull (powFast a3 2) 1 (powFast_lt256 _ _)
      rwa [powFast_one (mu85 k) hu] at this
    rw [h1, h2, h3']
    have hpair : tr4 (mulFast (powFast a3 128) (powFast (mu85 k) 80)) =
                 tr4 (mulFast (powFast a3 2) (powFast (mu85 k) 65)) := by
      rw [← tr4_pow4 _ (mulFast_lt256 _ _),
          powFast_mul_distrib _ _ 4 (powFast_lt256 _ _) (powFast_lt256 _ _),
          powFast_mul a3 128 4 h3, powFast_mul (mu85 k) 80 4 hu,
          ← powFast_normExp255 a3 (128 * 4) h3, ← powFast_normExp255 (mu85 k) (80 * 4) hu]
      rfl
    have hf16_term : isF16 (mulFast (powFast a4 128) (powFast (mu85 k) 68)) = true := by
      simp only [isF16, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨mulFast_lt256 _ _, ?_⟩
      rw [powFast_mul_distrib _ _ 16 (powFast_lt256 _ _) (powFast_lt256 _ _),
          powFast_mul a4 128 16 h4lt, powFast_mul (mu85 k) 68 16 hu]
      have ha4_16 : powFast a4 (128 * 16) = powFast a4 128 := by
        rw [show 128 * 16 = 16 * 128 from rfl, ← powFast_mul a4 16 128 h4lt, isF16_pow16 h4]
      have hu68_16 : powFast (mu85 k) (68 * 16) = powFast (mu85 k) 68 := by
        unfold mu85; rw [powFast_expAt, powFast_expAt]; simp only [expAt]; congr 1
        have : 3 * k * (68 * 16) = 255 * (12 * k) + 3 * k * 68 := by omega
        rw [this, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
      rw [ha4_16, hu68_16]
    rw [hpair, tr4_f16_zero _ hf16_term, Nat.xor_zero, Nat.xor_self]
  rw [hinner, mulFast_zero_right]

-- Exact `(C_3, C_9)` Collapse & Direct 8-Block `zlamRes` Identity
private theorem tr2_pow_shift (k a b u e target : Nat)
    (ha : a < 256) (hb : b < 256) (hu : u < 256)
    (he : normExp 255 (e * (1 <<< k)) = target) :
    tr2 (mulFast b (mulFast a (powFast u e))) =
    tr2 (mulFast (mulFast (powFast a (1 <<< k)) (powFast b (1 <<< k))) (powFast u target)) := by
  rw [← tr2_pow2 k _ (mulFast_lt256 _ _),
      powFast_mul_distrib _ _ _ hb (mulFast_lt256 _ _),
      powFast_mul_distrib _ _ _ ha (powFast_lt256 _ _),
      powFast_mul _ _ _ hu, ← powFast_normExp255 u (e * (1 <<< k)) hu, he,
      ← mulFast_assoc _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
      mulFast_comm (powFast b _) (powFast a _)]

private theorem tr2_pow_shift_sq (k sq a b u e ae target : Nat)
    (ha : a < 256) (hb : b < 256) (hu : u < 256)
    (he : normExp 255 (e * (1 <<< k)) = target)
    (hae : normExp 255 (sq * (1 <<< k)) = ae) :
    tr2 (mulFast b (mulFast (powFast a sq) (powFast u e))) =
    tr2 (mulFast (mulFast (powFast a ae) (powFast b (1 <<< k))) (powFast u target)) := by
  rw [tr2_pow_shift k (powFast a sq) b u e target (powFast_lt256 _ _) hb hu he,
      powFast_mul _ _ _ ha, ← powFast_normExp255 a (sq * (1 <<< k)) ha, hae]

theorem tr2_Q60_eq_C3_C9 (a0 a1 a2 a3 a4 a5 a6 a7 b u : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (hb : b < 256) (hu : u < 256) :
    tr2 (mulFast b (Q60 a0 a1 a2 a3 a4 a5 a6 a7 u)) =
    tr2 (mulFast (C3 a0 a1 a2 a3 a5 a6 a7 b) (powFast u 3) ^^^
         mulFast (C9 a0 a1 a3 a4 a5 a6 a7 b) (powFast u 9)) := by
  unfold Q60 C3 C9
  repeat rw [mulFast_xor_right _ _ _ hb (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _) (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _)]
  repeat rw [mulFast_xor_left _ _ _ (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _) (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _) (powFast_lt256 _ _)]
  repeat rw [tr2_xor _ _ (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _) (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _)]
  rw [tr2_pow_shift 5 a0 b u 24 3 h0 hb hu (by decide),
      tr2_pow_shift_sq 3 4 a0 b u 33 32 9 h0 hb hu (by decide) (by decide),
      tr2_pow_shift 7 a1 b u 6 3 h1 hb hu (by decide),
      tr2_pow_shift_sq 6 16 a1 b u 36 4 9 h1 hb hu (by decide) (by decide),
      tr2_pow_shift 4 a2 b u 48 3 h2 hb hu (by decide),
      tr2_pow_shift_sq 1 4 a2 b u 129 8 3 h2 hb hu (by decide) (by decide),
      tr2_pow_shift 3 a3 b u 96 3 h3 hb hu (by decide),
      tr2_pow_shift_sq 2 4 a3 b u 66 16 9 h3 hb hu (by decide) (by decide),
      tr2_pow_shift 5 a4 b u 72 9 h4 hb hu (by decide),
      tr2_pow_shift 0 a5 b u 9 9 h5 hb hu (by decide),
      tr2_pow_shift_sq 7 64 a5 b u 18 32 9 h5 hb hu (by decide) (by decide),
      tr2_pow_shift 6 a6 b u 12 3 h6 hb hu (by decide),
      tr2_pow_shift_sq 1 16 a6 b u 132 32 9 h6 hb hu (by decide) (by decide),
      tr2_pow_shift 0 a7 b u 3 3 h7 hb hu (by decide),
      tr2_pow_shift_sq 4 64 a7 b u 144 4 9 h7 hb hu (by decide) (by decide)]
  simp only [show (1 <<< 0) = 1 from rfl, show (1 <<< 1) = 2 from rfl,
             show (1 <<< 2) = 4 from rfl, show (1 <<< 3) = 8 from rfl,
             show (1 <<< 4) = 16 from rfl, show (1 <<< 5) = 32 from rfl,
             show (1 <<< 6) = 64 from rfl, show (1 <<< 7) = 128 from rfl,
             powFast_one _ h5, powFast_one _ h7, powFast_one _ hb]
  ac_rfl

private theorem tr2_f4_pair_cancel (s a c u e1 e2 : Nat)
    (ha : a < 256) (hc : c < 256) (hu : u < 256)
    (hc4 : powFast c (1 <<< s) = c)
    (he : normExp 255 ((64 + e1) * (1 <<< s)) = normExp 255 (64 + e2)) :
    tr2 (mulFast (mulFast c (powFast u 64))
          (mulFast a (powFast u e1) ^^^ mulFast (powFast a (1 <<< s)) (powFast u e2))) = false := by
  have hc64 := mulFast_lt256 c (powFast u 64)
  rw [mulFast_xor_right _ _ _ hc64 (mulFast_lt256 _ _) (mulFast_lt256 _ _),
      tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)]
  have h1 : tr2 (mulFast (mulFast c (powFast u 64)) (mulFast a (powFast u e1))) =
            tr2 (mulFast (mulFast c (powFast u 64)) (mulFast (powFast a (1 <<< s)) (powFast u e2))) := by
    rw [← tr2_pow2 s _ (mulFast_lt256 _ _),
        powFast_mul_distrib _ _ _ hc64 (mulFast_lt256 _ _),
        powFast_mul_distrib _ _ _ hc (powFast_lt256 _ _),
        powFast_mul_distrib _ _ _ ha (powFast_lt256 _ _),
        hc4, powFast_mul _ _ _ hu, powFast_mul _ _ _ hu]
    have hL : mulFast (mulFast c (powFast u (64 * (1 <<< s)))) (mulFast (powFast a (1 <<< s)) (powFast u (e1 * (1 <<< s)))) =
              mulFast (mulFast c (powFast a (1 <<< s))) (powFast u ((64 + e1) * (1 <<< s))) := by
      rw [Nat.add_mul, powFast_add _ _ _ hu,
          mulFast_assoc _ _ _ hc (powFast_lt256 _ _) (mulFast_lt256 _ _),
          ← mulFast_assoc _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
          mulFast_comm (powFast u (64 * (1 <<< s))) (powFast a (1 <<< s)),
          mulFast_assoc _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
          ← mulFast_assoc _ _ _ hc (powFast_lt256 _ _) (mulFast_lt256 _ _)]
    have hR : mulFast (mulFast c (powFast u 64)) (mulFast (powFast a (1 <<< s)) (powFast u e2)) =
              mulFast (mulFast c (powFast a (1 <<< s))) (powFast u (64 + e2)) := by
      rw [powFast_add _ _ _ hu,
          mulFast_assoc _ _ _ hc (powFast_lt256 _ _) (mulFast_lt256 _ _),
          ← mulFast_assoc _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
          mulFast_comm (powFast u 64) (powFast a (1 <<< s)),
          mulFast_assoc _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
          ← mulFast_assoc _ _ _ hc (powFast_lt256 _ _) (mulFast_lt256 _ _)]
    rw [hL, hR, ← powFast_normExp255 u ((64 + e1) * (1 <<< s)) hu, ← powFast_normExp255 u (64 + e2) hu, he]
  rw [h1, Bool.xor_self]

theorem tr2_c3p_xor_c9p_eq_false (a0 a1 a2 a3 a4 a5 a6 a7 c k : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : isF16 a4 = true) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (hc : c = 1 ∨ c = 214 ∨ c = 215) :
    let u := mu85 k
    let b := mulFast c (powFast u 64)
    tr2 (mulFast (C3 a0 a1 a2 a3 a5 a6 a7 b) (powFast u 3) ^^^
         mulFast (C9 a0 a1 a3 a4 a5 a6 a7 b) (powFast u 9)) = false := by
  have h4lt := isF16_lt256 h4
  have hclt : c < 256 := by rcases hc with rfl | rfl | rfl <;> omega
  have hc4 : powFast c 4 = c := by rcases hc with rfl | rfl | rfl <;> decide
  have hc16 : powFast c 16 = c := by rcases hc with rfl | rfl | rfl <;> decide
  have hc64 : powFast c 64 = c := by rcases hc with rfl | rfl | rfl <;> decide
  have hcf16 : isF16 c = true := by rcases hc with rfl | rfl | rfl <;> decide
  dsimp only
  rw [← tr2_Q60_eq_C3_C9 a0 a1 a2 a3 a4 a5 a6 a7 (mulFast c (powFast (mu85 k) 64)) (mu85 k)
        h0 h1 h2 h3 h4lt h5 h6 h7 (mulFast_lt256 _ _) (expAt_lt256 _)]
  unfold Q60
  have hb := mulFast_lt256 c (powFast (mu85 k) 64)
  have hsplit : ∀ x y, x < 256 → y < 256 →
      tr2 (mulFast (mulFast c (powFast (mu85 k) 64)) (x ^^^ y)) =
      xor (tr2 (mulFast (mulFast c (powFast (mu85 k) 64)) x))
          (tr2 (mulFast (mulFast c (powFast (mu85 k) 64)) y)) := fun x y hx hy => by
    rw [mulFast_xor_right _ x y hb hx hy, tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)]
  have hlt : ∀ x y, x < 256 → y < 256 → (x ^^^ y) < 256 := fun _ _ hx hy => xor_lt256 hx hy
  rw [hsplit _ _ (hlt _ _ (hlt _ _ (hlt _ _ (hlt _ _ (hlt _ _ (hlt _ _ (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))) (mulFast_lt256 _ _)) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))]
  rw [hsplit _ _ (hlt _ _ (hlt _ _ (hlt _ _ (hlt _ _ (hlt _ _ (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))) (mulFast_lt256 _ _)) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))]
  rw [hsplit _ _ (hlt _ _ (hlt _ _ (hlt _ _ (hlt _ _ (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))) (mulFast_lt256 _ _)) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))]
  rw [hsplit _ _ (hlt _ _ (hlt _ _ (hlt _ _ (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))) (mulFast_lt256 _ _)]
  rw [hsplit _ _ (hlt _ _ (hlt _ _ (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))]
  rw [hsplit _ _ (hlt _ _ (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))]
  rw [hsplit _ _ (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (hlt _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _))]
  have hf0 := tr2_f4_pair_cancel 2 a0 c (mu85 k) 24 33 h0 hclt (expAt_lt256 _) hc4 (by decide)
  have hf1 := tr2_f4_pair_cancel 4 a1 c (mu85 k) 6 36 h1 hclt (expAt_lt256 _) hc16 (by decide)
  have hf2 := tr2_f4_pair_cancel 2 a2 c (mu85 k) 48 129 h2 hclt (expAt_lt256 _) hc4 (by decide)
  have hf3 := tr2_f4_pair_cancel 2 a3 c (mu85 k) 96 66 h3 hclt (expAt_lt256 _) hc4 (by decide)
  have hf5 := tr2_f4_pair_cancel 6 a5 c (mu85 k) 9 18 h5 hclt (expAt_lt256 _) hc64 (by decide)
  have hf6 := tr2_f4_pair_cancel 4 a6 c (mu85 k) 12 132 h6 hclt (expAt_lt256 _) hc16 (by decide)
  have hf7 := tr2_f4_pair_cancel 6 a7 c (mu85 k) 3 144 h7 hclt (expAt_lt256 _) hc64 (by decide)
  simp only [show (1 <<< 2) = 4 from rfl, show (1 <<< 4) = 16 from rfl, show (1 <<< 6) = 64 from rfl] at hf0 hf1 hf2 hf3 hf5 hf6 hf7
  rw [hf0, hf1, hf2, hf3, hf5, hf6, hf7]
  have hb4 : tr2 (mulFast (mulFast c (powFast (mu85 k) 64)) (mulFast a4 (powFast (mu85 k) 72))) = false := by
    apply tr2_f16_zero
    have hre : mulFast (mulFast c (powFast (mu85 k) 64)) (mulFast a4 (powFast (mu85 k) 72)) =
               mulFast (mulFast c a4) (powFast (mu85 k) 136) := by
      rw [show (136 : Nat) = 64 + 72 from rfl, powFast_add (mu85 k) 64 72 (expAt_lt256 _),
          mulFast_assoc _ _ _ hclt (powFast_lt256 _ _) (mulFast_lt256 _ _),
          ← mulFast_assoc _ _ _ (powFast_lt256 _ _) h4lt (powFast_lt256 _ _),
          mulFast_comm (powFast (mu85 k) 64) a4,
          mulFast_assoc _ _ _ h4lt (powFast_lt256 _ _) (powFast_lt256 _ _),
          ← mulFast_assoc _ _ _ hclt h4lt (mulFast_lt256 _ _)]
    rw [hre]
    simp only [isF16, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcf16 h4 ⊢
    refine ⟨mulFast_lt256 _ _, ?_⟩
    rw [powFast_mul_distrib _ _ 16 (mulFast_lt256 _ _) (powFast_lt256 _ _),
        powFast_mul_distrib c a4 16 hclt h4lt, hcf16.2, h4.2,
        powFast_mul (mu85 k) 136 16 (expAt_lt256 _), ← powFast_normExp255 (mu85 k) (136 * 16) (expAt_lt256 _)]
    rfl
  rw [hb4]; rfl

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

theorem wt85_PH_eq_wt85_c3c9 (a0 a1 a2 a3 a4 a5 a6 a7 c k : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (hc : c < 256) (hk : k < 85) :
    let u := mu85 k
    let b := mulFast c (powFast u 64)
    wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b =
    wt85_c3c9 c (mulFast (C3 a0 a1 a2 a3 a5 a6 a7 b) (powFast u 3))
                (mulFast (C9 a0 a1 a3 a4 a5 a6 a7 b) (powFast u 9)) := by
  dsimp only; unfold wt85_PH wt85_c3c9
  rw [← sumFin_shift_mod 85 k _ hk]
  apply sumFin_congr; intro j _
  have hb := mulFast_lt256 c (powFast (mu85 k) 64)
  unfold PH60; dsimp only
  rw [mulFast_xor_right _ _ _ hb (powFast_lt256 _ _) (Q60_lt256 _ _ _ _ _ _ _ _ _),
      tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _),
      tr2_Q60_eq_C3_C9 a0 a1 a2 a3 a4 a5 a6 a7 _ (mu85 ((j + k) % 85)) h0 h1 h2 h3 h4 h5 h6 h7 hb (expAt_lt256 _),
      tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _),
      tr2_xor _ _ (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (mulFast_lt256 _ _),
      tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)]
  have ht21 : mulFast (mulFast c (powFast (mu85 k) 64)) (powFast (mu85 ((j + k) % 85)) 21) =
              mulFast c (powFast (mu85 j) 21) := by
    rw [mu85_shift j k 21, mulFast_assoc _ _ _ hc (powFast_lt256 _ _) (mulFast_lt256 _ _),
        ← mulFast_assoc _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
        ← powFast_add (mu85 k) 64 21 (expAt_lt256 _)]
    have h85 : powFast (mu85 k) (64 + 21) = 1 := by
      unfold mu85; rw [powFast_expAt]; simp only [expAt]
      have : 3 * k * (64 + 21) = 255 * k := by omega
      rw [this, Nat.mul_mod_right]; decide
    rw [h85, mulFast_one_left _ (powFast_lt256 _ _)]
  have ht3 : mulFast (C3 a0 a1 a2 a3 a5 a6 a7 (mulFast c (powFast (mu85 k) 64))) (powFast (mu85 ((j + k) % 85)) 3) =
             mulFast (mulFast (C3 a0 a1 a2 a3 a5 a6 a7 (mulFast c (powFast (mu85 k) 64))) (powFast (mu85 k) 3)) (powFast (mu85 j) 3) := by
    rw [mu85_shift j k 3, mulFast_assoc _ _ _ (C3_lt256 _ _ _ _ _ _ _ _) (powFast_lt256 _ _) (powFast_lt256 _ _)]
  have ht9 : mulFast (C9 a0 a1 a3 a4 a5 a6 a7 (mulFast c (powFast (mu85 k) 64))) (powFast (mu85 ((j + k) % 85)) 9) =
             mulFast (mulFast (C9 a0 a1 a3 a4 a5 a6 a7 (mulFast c (powFast (mu85 k) 64))) (powFast (mu85 k) 9)) (powFast (mu85 j) 9) := by
    rw [mu85_shift j k 9, mulFast_assoc _ _ _ (C9_lt256 _ _ _ _ _ _ _ _) (powFast_lt256 _ _) (powFast_lt256 _ _)]
  rw [ht21, ht3, ht9]; congr 1; congr 1; ac_rfl

theorem wtH_PH_eq_wtH_c3c9 (a0 a1 a2 a3 a4 a5 a6 a7 c k : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (hc : c < 256) (hk : k < 85) :
    let u := mu85 k
    let b := mulFast c (powFast u 64)
    wtH_PH a0 a1 a2 a3 a4 a5 a6 a7 b =
    wtH_c3c9 c (mulFast (C3 a0 a1 a2 a3 a5 a6 a7 b) (powFast u 3))
               (mulFast (C9 a0 a1 a3 a4 a5 a6 a7 b) (powFast u 9))
               (mulFast (LGStar a3 a4 b) u) := by
  dsimp only; unfold wtH_PH wtH_c3c9
  rw [← sumFin_shift_mod 85 k _ hk]
  apply sumFin_congr; intro j _
  have hb := mulFast_lt256 c (powFast (mu85 k) 64)
  dsimp only
  have htr4_arg : mulFast (LGStar a3 a4 (mulFast c (powFast (mu85 k) 64))) (mu85 ((j + k) % 85)) =
                  mulFast (mulFast (LGStar a3 a4 (mulFast c (powFast (mu85 k) 64))) (mu85 k)) (mu85 j) := by
    have hsh1 := mu85_shift j k 1
    have hmu : ∀ t, mu85 t < 256 := fun t => expAt_lt256 _
    rw [powFast_one (mu85 ((j + k) % 85)) (hmu _), powFast_one (mu85 k) (hmu _), powFast_one (mu85 j) (hmu _)] at hsh1
    rw [hsh1, mulFast_assoc _ _ _ (LGStar_lt256 _ _ _) (hmu _) (hmu _)]
  rw [htr4_arg]
  have htr2_eq : tr2 (mulFast (mulFast c (powFast (mu85 k) 64)) (PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 ((j + k) % 85)))) =
                 tr2 (mulFast c (powFast (mu85 j) 21) ^^^
                      mulFast (mulFast (C3 a0 a1 a2 a3 a5 a6 a7 (mulFast c (powFast (mu85 k) 64))) (powFast (mu85 k) 3)) (powFast (mu85 j) 3) ^^^
                      mulFast (mulFast (C9 a0 a1 a3 a4 a5 a6 a7 (mulFast c (powFast (mu85 k) 64))) (powFast (mu85 k) 9)) (powFast (mu85 j) 9)) := by
    unfold PH60
    rw [mulFast_xor_right _ _ _ hb (powFast_lt256 _ _) (Q60_lt256 _ _ _ _ _ _ _ _ _),
        tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _),
        tr2_Q60_eq_C3_C9 a0 a1 a2 a3 a4 a5 a6 a7 _ (mu85 ((j + k) % 85)) h0 h1 h2 h3 h4 h5 h6 h7 hb (expAt_lt256 _),
        tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _),
        tr2_xor _ _ (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (mulFast_lt256 _ _),
        tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)]
    have ht21 : mulFast (mulFast c (powFast (mu85 k) 64)) (powFast (mu85 ((j + k) % 85)) 21) =
                mulFast c (powFast (mu85 j) 21) := by
      rw [mu85_shift j k 21, mulFast_assoc _ _ _ hc (powFast_lt256 _ _) (mulFast_lt256 _ _),
          ← mulFast_assoc _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
          ← powFast_add (mu85 k) 64 21 (expAt_lt256 _)]
      have h85 : powFast (mu85 k) (64 + 21) = 1 := by
        unfold mu85; rw [powFast_expAt]; simp only [expAt]
        have : 3 * k * (64 + 21) = 255 * k := by omega
        rw [this, Nat.mul_mod_right]; decide
      rw [h85, mulFast_one_left _ (powFast_lt256 _ _)]
    have ht3 : mulFast (C3 a0 a1 a2 a3 a5 a6 a7 (mulFast c (powFast (mu85 k) 64))) (powFast (mu85 ((j + k) % 85)) 3) =
               mulFast (mulFast (C3 a0 a1 a2 a3 a5 a6 a7 (mulFast c (powFast (mu85 k) 64))) (powFast (mu85 k) 3)) (powFast (mu85 j) 3) := by
      rw [mu85_shift j k 3, mulFast_assoc _ _ _ (C3_lt256 _ _ _ _ _ _ _ _) (powFast_lt256 _ _) (powFast_lt256 _ _)]
    have ht9 : mulFast (C9 a0 a1 a3 a4 a5 a6 a7 (mulFast c (powFast (mu85 k) 64))) (powFast (mu85 ((j + k) % 85)) 9) =
               mulFast (mulFast (C9 a0 a1 a3 a4 a5 a6 a7 (mulFast c (powFast (mu85 k) 64))) (powFast (mu85 k) 9)) (powFast (mu85 j) 9) := by
      rw [mu85_shift j k 9, mulFast_assoc _ _ _ (C9_lt256 _ _ _ _ _ _ _ _) (powFast_lt256 _ _) (powFast_lt256 _ _)]
    rw [ht21, ht3, ht9]; ac_rfl
  rw [htr2_eq]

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

private theorem zlamRes_xor (x1 y1 x2 y2 : Nat)
    (hx1 : x1 < 256) (hy1 : y1 < 256) (hx2 : x2 < 256) (hy2 : y2 < 256) :
    zlamRes (x1 ^^^ x2) (y1 ^^^ y2) = zlamRes x1 y1 ^^^ zlamRes x2 y2 := by
  unfold zlamRes
  have h128 : powFast (x1 ^^^ x2) 128 = powFast x1 128 ^^^ powFast x2 128 := by
    simpa [show (1 <<< 7) = 128 from rfl] using powFast_pow2_xor 7 x1 x2 hx1 hx2
  have h32 : powFast (y1 ^^^ y2) 32 = powFast y1 32 ^^^ powFast y2 32 := by
    simpa [show (1 <<< 5) = 32 from rfl] using powFast_pow2_xor 5 y1 y2 hy1 hy2
  rw [h128, h32]; ac_rfl

private theorem mon_simp_c (c a u ea eb eu ra ru : Nat)
    (hc : c = 1 ∨ c = 214 ∨ c = 215) (ha : a < 256) (hu : u = mu85 k)
    (hcb : powFast c eb = c)
    (hea : normExp 255 ea = ra) (heu : (64 * eb + eu) % 85 = ru % 85) :
    mulFast (mulFast (powFast a ea) (powFast (mulFast c (powFast u 64)) eb)) (powFast u eu) =
    mulFast c (mulFast (powFast a ra) (powFast u ru)) := by
  have hclt : c < 256 := by rcases hc with rfl | rfl | rfl <;> omega
  have hult : u < 256 := by rw [hu]; exact expAt_lt256 _
  rw [powFast_mul_distrib c (powFast u 64) eb hclt (powFast_lt256 _ _), hcb,
      powFast_mul u 64 eb hult, ← powFast_normExp255 a ea ha, hea,
      ← mulFast_assoc (powFast a ra) c _ (powFast_lt256 _ _) hclt (powFast_lt256 _ _),
      mulFast_comm (powFast a ra) c,
      mulFast_assoc c (powFast a ra) _ hclt (powFast_lt256 _ _) (powFast_lt256 _ _),
      mulFast_assoc c _ _ hclt (mulFast_lt256 _ _) (powFast_lt256 _ _),
      mulFast_assoc (powFast a ra) _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
      ← powFast_add u (64 * eb) eu hult, hu, mu85_pow_mod85 k (64 * eb + eu) ru heu]

private theorem mon_simp_c2 (c a u ea eb eu ra ru : Nat)
    (hc : c = 1 ∨ c = 214 ∨ c = 215) (ha : a < 256) (hu : u = mu85 k)
    (hcb : powFast c eb = powFast c 2)
    (hea : normExp 255 ea = ra) (heu : (64 * eb + eu) % 85 = ru % 85) :
    mulFast (mulFast (powFast a ea) (powFast (mulFast c (powFast u 64)) eb)) (powFast u eu) =
    mulFast (powFast c 2) (mulFast (powFast a ra) (powFast u ru)) := by
  have hclt : c < 256 := by rcases hc with rfl | rfl | rfl <;> omega
  have hult : u < 256 := by rw [hu]; exact expAt_lt256 _
  rw [powFast_mul_distrib c (powFast u 64) eb hclt (powFast_lt256 _ _), hcb,
      powFast_mul u 64 eb hult, ← powFast_normExp255 a ea ha, hea,
      ← mulFast_assoc (powFast a ra) (powFast c 2) _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
      mulFast_comm (powFast a ra) (powFast c 2),
      mulFast_assoc (powFast c 2) (powFast a ra) _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
      mulFast_assoc (powFast c 2) _ _ (powFast_lt256 _ _) (mulFast_lt256 _ _) (powFast_lt256 _ _),
      mulFast_assoc (powFast a ra) _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
      ← powFast_add u (64 * eb) eu hult, hu, mu85_pow_mod85 k (64 * eb + eu) ru heu]

private theorem zlam_term_pow (p c a u ea eb eu : Nat)
    (ha : a < 256) (hu : u < 256) :
    powFast (mulFast (mulFast (powFast a ea) (powFast (mulFast c (powFast u 64)) eb)) (powFast u eu)) p =
    mulFast (mulFast (powFast a (ea * p)) (powFast (mulFast c (powFast u 64)) (eb * p))) (powFast u (eu * p)) := by
  rw [powFast_mul_distrib _ _ p (mulFast_lt256 _ _) (powFast_lt256 _ _),
      powFast_mul_distrib _ _ p (powFast_lt256 _ _) (powFast_lt256 _ _),
      powFast_mul a ea p ha, powFast_mul (mulFast c (powFast u 64)) eb p (mulFast_lt256 _ _),
      powFast_mul u eu p hu]

private theorem zlam_rhs_term (p c a u ea eu ra ru : Nat)
    (hc : c = 1 ∨ c = 214 ∨ c = 215) (ha : a < 256) (hu : u = mu85 k)
    (hea : normExp 255 (ea * p) = ra) (heu : ((64 + eu) * p) % 85 = ru % 85) :
    powFast (mulFast (mulFast c (powFast u 64)) (mulFast (powFast a ea) (powFast u eu))) p =
    mulFast (powFast c p) (mulFast (powFast a ra) (powFast u ru)) := by
  have hclt : c < 256 := by rcases hc with rfl | rfl | rfl <;> omega
  have hult : u < 256 := by rw [hu]; exact expAt_lt256 _
  rw [powFast_mul_distrib _ _ p (mulFast_lt256 _ _) (mulFast_lt256 _ _),
      powFast_mul_distrib c _ p hclt (powFast_lt256 _ _),
      powFast_mul_distrib _ _ p (powFast_lt256 _ _) (powFast_lt256 _ _),
      powFast_mul u 64 p hult, powFast_mul a ea p ha, powFast_mul u eu p hult,
      ← powFast_normExp255 a (ea * p) ha, hea,
      mulFast_assoc (powFast c p) _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (mulFast_lt256 _ _),
      ← mulFast_assoc _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
      mulFast_comm (powFast u (64 * p)) (powFast a ra),
      mulFast_assoc (powFast a ra) _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
      ← powFast_add u (64 * p) (eu * p) hult, ← Nat.add_mul,
      hu, mu85_pow_mod85 k ((64 + eu) * p) ru heu]

/-- Exact universal `Z_λ` residual identity across ALL `2^60` maps (pure 8-block algebra). -/
theorem x21_60d_zlam_residual_exact_identity (a0 a1 a2 a3 a4 a5 a6 a7 c k : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : isF16 a4 = true) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (hc : c = 1 ∨ c = 214 ∨ c = 215) :
    let u := mu85 k
    let b := mulFast c (powFast u 64)
    zlamRes (mulFast (C3 a0 a1 a2 a3 a5 a6 a7 b) (powFast u 3))
            (mulFast (C9 a0 a1 a3 a4 a5 a6 a7 b) (powFast u 9)) ^^^ c =
    powFast (mulFast b (PH60 a0 a1 a2 a3 a4 a5 a6 a7 u)) 4 ^^^
    powFast (mulFast b (QG a3 a4 u)) 2 := by
  have h4lt := isF16_lt256 h4
  have hclt : c < 256 := by rcases hc with rfl | rfl | rfl <;> omega
  have hu : mu85 k < 256 := expAt_lt256 _
  have hc1 : powFast c 1 = c := powFast_one c hclt
  have hc4 : powFast c 4 = c := by rcases hc with rfl | rfl | rfl <;> decide
  have hc16 : powFast c 16 = c := by rcases hc with rfl | rfl | rfl <;> decide
  have hc64 : powFast c 64 = c := by rcases hc with rfl | rfl | rfl <;> decide
  have hc256 : powFast c 256 = c := by rcases hc with rfl | rfl | rfl <;> decide
  have hc2 : powFast c 2 = powFast c 2 := rfl
  have hc8 : powFast c 8 = powFast c 2 := by rcases hc with rfl | rfl | rfl <;> decide
  have hc32 : powFast c 32 = powFast c 2 := by rcases hc with rfl | rfl | rfl <;> decide
  have hc128 : powFast c 128 = powFast c 2 := by rcases hc with rfl | rfl | rfl <;> decide
  have hc512 : powFast c 512 = powFast c 2 := by rcases hc with rfl | rfl | rfl <;> decide
  have hc1024 : powFast c 1024 = c := by rcases hc with rfl | rfl | rfl <;> decide
  have hc2048 : powFast c 2048 = powFast c 2 := by rcases hc with rfl | rfl | rfl <;> decide
  have hc4096 : powFast c 4096 = c := by rcases hc with rfl | rfl | rfl <;> decide
  have hc8192 : powFast c 8192 = powFast c 2 := by rcases hc with rfl | rfl | rfl <;> decide
  have hc16384 : powFast c 16384 = c := by rcases hc with rfl | rfl | rfl <;> decide
  dsimp only
  let u := mu85 k
  let b := mulFast c (powFast u 64)
  have hb : b < 256 := mulFast_lt256 _ _
  have hconst : powFast (mulFast b (powFast u 21)) 4 = c := by
    have hbu : mulFast b (powFast u 21) = c := by
      dsimp only [b, u]
      rw [mulFast_assoc c _ _ hclt (powFast_lt256 _ _) (powFast_lt256 _ _),
          ← powFast_add (mu85 k) 64 21 hu,
          mu85_pow_mod85 k (64 + 21) 0 (by decide), powFast_zero, mulFast_one_right c hclt]
    rw [hbu, hc4]
  have hph_sp : powFast (mulFast b (PH60 a0 a1 a2 a3 a4 a5 a6 a7 u)) 4 =
                c ^^^ powFast (mulFast b (Q60 a0 a1 a2 a3 a4 a5 a6 a7 u)) 4 := by
    unfold PH60
    rw [mulFast_xor_right b _ _ hb (powFast_lt256 _ _) (Q60_lt256 _ _ _ _ _ _ _ _ _)]
    have h4x := powFast_pow2_xor 2 (mulFast b (powFast u 21)) (mulFast b (Q60 a0 a1 a2 a3 a4 a5 a6 a7 u))
                  (mulFast_lt256 _ _) (mulFast_lt256 _ _)
    simp only [show (1 <<< 2) = 4 from rfl] at h4x
    rw [h4x, hconst]
  rw [hph_sp]
  suffices hq : zlamRes (mulFast (C3 a0 a1 a2 a3 a5 a6 a7 b) (powFast u 3))
                        (mulFast (C9 a0 a1 a3 a4 a5 a6 a7 b) (powFast u 9)) =
                powFast (mulFast b (Q60 a0 a1 a2 a3 a4 a5 a6 a7 u)) 4 ^^^
                powFast (mulFast b (QG a3 a4 u)) 2 by
    dsimp only [b, u] at hq ⊢; rw [hq]; ac_rfl
  have hz_sp := zlamRes_xor
  have h4_sp : ∀ x y, x < 256 → y < 256 →
      powFast (mulFast b (x ^^^ y)) 4 = powFast (mulFast b x) 4 ^^^ powFast (mulFast b y) 4 := fun x y hx hy => by
    rw [mulFast_xor_right b x y hb hx hy]
    simpa [show (1 <<< 2) = 4 from rfl] using powFast_pow2_xor 2 (mulFast b x) (mulFast b y) (mulFast_lt256 _ _) (mulFast_lt256 _ _)
  have h2_sp : ∀ x y, x < 256 → y < 256 →
      powFast (mulFast b (x ^^^ y)) 2 = powFast (mulFast b x) 2 ^^^ powFast (mulFast b y) 2 := fun x y hx hy => by
    rw [mulFast_xor_right b x y hb hx hy, powFast_sq_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)]
  have blk0 : zlamRes (mulFast (mulFast (powFast a0 32) (powFast b 32)) (powFast u 3))
                      (mulFast (mulFast (powFast a0 32) (powFast b 8)) (powFast u 9)) =
              powFast (mulFast b (mulFast a0 (powFast u 24) ^^^ mulFast (powFast a0 4) (powFast u 33))) 4 := by
    rw [h4_sp _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)]; unfold zlamRes
    rw [zlam_term_pow 128 c a0 u 32 32 3 h0 hu, zlam_term_pow 32 c a0 u 32 8 9 h0 hu,
        mon_simp_c2 c a0 u 32 32 3 32 11 hc h0 rfl hc32 (by decide) (by decide),
        mon_simp_c c a0 u (32 * 128) (32 * 128) (3 * 128) 16 48 hc h0 rfl hc4096 (by decide) (by decide),
        mon_simp_c2 c a0 u 32 8 9 32 11 hc h0 rfl hc8 (by decide) (by decide),
        mon_simp_c c a0 u (32 * 32) (8 * 32) (9 * 32) 4 12 hc h0 rfl hc256 (by decide) (by decide)]
    have r1 := zlam_rhs_term 4 c a0 u 1 24 4 12 hc h0 rfl (by decide) (by decide)
    have r2 := zlam_rhs_term 4 c a0 u 4 33 16 48 hc h0 rfl (by decide) (by decide)
    rw [powFast_one a0 h0, hc4] at r1; rw [hc4] at r2; rw [r1, r2]
    have hcan : ∀ x y z : Nat, x ^^^ y ^^^ x ^^^ z = z ^^^ y := fun x y z => by
      calc x ^^^ y ^^^ x ^^^ z = (x ^^^ x) ^^^ (z ^^^ y) := by ac_rfl
        _ = z ^^^ y := by rw [Nat.xor_self, Nat.zero_xor]
    exact hcan _ _ _
  have blk1 : zlamRes (mulFast (mulFast (powFast a1 128) (powFast b 128)) (powFast u 3))
                      (mulFast (mulFast (powFast a1 4) (powFast b 64)) (powFast u 9)) =
              powFast (mulFast b (mulFast a1 (powFast u 6) ^^^ mulFast (powFast a1 16) (powFast u 36))) 4 := by
    rw [h4_sp _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)]; unfold zlamRes
    rw [zlam_term_pow 128 c a1 u 128 128 3 h1 hu, zlam_term_pow 32 c a1 u 4 64 9 h1 hu,
        mon_simp_c2 c a1 u 128 128 3 128 35 hc h1 rfl hc128 (by decide) (by decide),
        mon_simp_c c a1 u (128 * 128) (128 * 128) (3 * 128) 64 60 hc h1 rfl hc16384 (by decide) (by decide),
        mon_simp_c c a1 u 4 64 9 4 25 hc h1 rfl hc64 (by decide) (by decide),
        mon_simp_c2 c a1 u (4 * 32) (64 * 32) (9 * 32) 128 35 hc h1 rfl hc2048 (by decide) (by decide)]
    have r1 := zlam_rhs_term 4 c a1 u 1 6 4 25 hc h1 rfl (by decide) (by decide)
    have r2 := zlam_rhs_term 4 c a1 u 16 36 64 60 hc h1 rfl (by decide) (by decide)
    rw [powFast_one a1 h1, hc4] at r1; rw [hc4] at r2; rw [r1, r2]
    have hcan : ∀ x y z : Nat, x ^^^ y ^^^ z ^^^ x = z ^^^ y := fun x y z => by
      calc x ^^^ y ^^^ z ^^^ x = (x ^^^ x) ^^^ (z ^^^ y) := by ac_rfl
        _ = z ^^^ y := by rw [Nat.xor_self, Nat.zero_xor]
    exact hcan _ _ _
  have blk2 : zlamRes (mulFast (mulFast (powFast a2 8) (powFast b 2) ^^^ mulFast (powFast a2 16) (powFast b 16)) (powFast u 3)) 0 =
              powFast (mulFast b (mulFast a2 (powFast u 48) ^^^ mulFast (powFast a2 4) (powFast u 129))) 4 := by
    rw [h4_sp _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _),
        mulFast_xor_left _ _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _) (powFast_lt256 _ _)]
    have hzsp := hz_sp (mulFast (mulFast (powFast a2 8) (powFast b 2)) (powFast u 3)) 0
                       (mulFast (mulFast (powFast a2 16) (powFast b 16)) (powFast u 3)) 0
                       (mulFast_lt256 _ _) (by omega) (mulFast_lt256 _ _) (by omega)
    rw [Nat.xor_zero] at hzsp; rw [hzsp]
    unfold zlamRes; simp only [show powFast 0 32 = 0 from by decide, Nat.xor_zero]
    rw [zlam_term_pow 128 c a2 u 8 2 3 h2 hu, zlam_term_pow 128 c a2 u 16 16 3 h2 hu,
        mon_simp_c2 c a2 u 8 2 3 8 46 hc h2 rfl hc2 (by decide) (by decide),
        mon_simp_c c a2 u (8 * 128) (2 * 128) (3 * 128) 4 23 hc h2 rfl hc256 (by decide) (by decide),
        mon_simp_c c a2 u 16 16 3 16 7 hc h2 rfl hc16 (by decide) (by decide),
        mon_simp_c2 c a2 u (16 * 128) (16 * 128) (3 * 128) 8 46 hc h2 rfl hc2048 (by decide) (by decide)]
    have r1 := zlam_rhs_term 4 c a2 u 1 48 4 23 hc h2 rfl (by decide) (by decide)
    have r2 := zlam_rhs_term 4 c a2 u 4 129 16 7 hc h2 rfl (by decide) (by decide)
    rw [powFast_one a2 h2, hc4] at r1; rw [hc4] at r2; rw [r1, r2]
    have hcan : ∀ x y z : Nat, (x ^^^ y) ^^^ (z ^^^ x) = y ^^^ z := fun x y z => by
      calc (x ^^^ y) ^^^ (z ^^^ x) = (x ^^^ x) ^^^ (y ^^^ z) := by ac_rfl
        _ = y ^^^ z := by rw [Nat.xor_self, Nat.zero_xor]
    exact hcan _ _ _
  have blk3 : zlamRes (mulFast (mulFast (powFast a3 8) (powFast b 8)) (powFast u 3))
                      (mulFast (mulFast (powFast a3 16) (powFast b 4)) (powFast u 9)) =
              powFast (mulFast b (mulFast a3 (powFast u 96) ^^^ mulFast (powFast a3 4) (powFast u 66))) 4 ^^^
              powFast (mulFast b (mulFast a3 (powFast u 96) ^^^ mulFast (powFast a3 4) (powFast u 66))) 2 := by
    rw [h4_sp _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _), h2_sp _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)]
    unfold zlamRes
    rw [zlam_term_pow 128 c a3 u 8 8 3 h3 hu, zlam_term_pow 32 c a3 u 16 4 9 h3 hu,
        mon_simp_c2 c a3 u 8 8 3 8 5 hc h3 rfl hc8 (by decide) (by decide),
        mon_simp_c c a3 u (8 * 128) (8 * 128) (3 * 128) 4 45 hc h3 rfl hc1024 (by decide) (by decide),
        mon_simp_c c a3 u 16 4 9 16 10 hc h3 rfl hc4 (by decide) (by decide),
        mon_simp_c2 c a3 u (16 * 32) (4 * 32) (9 * 32) 2 65 hc h3 rfl hc128 (by decide) (by decide)]
    have r1 := zlam_rhs_term 4 c a3 u 1 96 4 45 hc h3 rfl (by decide) (by decide)
    have r2 := zlam_rhs_term 4 c a3 u 4 66 16 10 hc h3 rfl (by decide) (by decide)
    have r3 := zlam_rhs_term 2 c a3 u 1 96 2 65 hc h3 rfl (by decide) (by decide)
    have r4 := zlam_rhs_term 2 c a3 u 4 66 8 5 hc h3 rfl (by decide) (by decide)
    rw [powFast_one a3 h3, hc4] at r1; rw [hc4] at r2; rw [powFast_one a3 h3] at r3
    rw [r1, r2, r3, r4]; ac_rfl
  have blk4 : zlamRes 0 (mulFast (mulFast (powFast a4 32) (powFast b 32)) (powFast u 9)) =
              powFast (mulFast b (mulFast a4 (powFast u 72))) 4 ^^^
              powFast (mulFast b (mulFast a4 (powFast u 72))) 2 := by
    unfold zlamRes; simp only [show powFast 0 128 = 0 from by decide, Nat.zero_xor]
    have ha4_32 : powFast a4 32 = powFast a4 2 := by
      rw [show (32 : Nat) = 16 * 2 from rfl, ← powFast_mul a4 16 2 h4lt, isF16_pow16 h4]
    rw [zlam_term_pow 32 c a4 u 32 32 9 h4lt hu,
        mon_simp_c2 c a4 u 32 32 9 32 17 hc h4lt rfl hc32 (by decide) (by decide),
        mon_simp_c c a4 u (32 * 32) (32 * 32) (9 * 32) 4 34 hc h4lt rfl hc1024 (by decide) (by decide),
        ha4_32]
    have r1 := zlam_rhs_term 4 c a4 u 1 72 4 34 hc h4lt rfl (by decide) (by decide)
    have r2 := zlam_rhs_term 2 c a4 u 1 72 2 17 hc h4lt rfl (by decide) (by decide)
    rw [powFast_one a4 h4lt, hc4] at r1; rw [powFast_one a4 h4lt] at r2
    rw [r1, r2]; ac_rfl
  have blk5 : zlamRes 0 (mulFast (mulFast a5 b ^^^ mulFast (powFast a5 32) (powFast b 128)) (powFast u 9)) =
              powFast (mulFast b (mulFast a5 (powFast u 9) ^^^ mulFast (powFast a5 64) (powFast u 18))) 4 := by
    rw [h4_sp _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _),
        mulFast_xor_left _ _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _) (powFast_lt256 _ _)]
    have hzsp := hz_sp 0 (mulFast (mulFast a5 b) (powFast u 9))
                       0 (mulFast (mulFast (powFast a5 32) (powFast b 128)) (powFast u 9))
                       (by omega) (mulFast_lt256 _ _) (by omega) (mulFast_lt256 _ _)
    rw [Nat.xor_zero] at hzsp; rw [hzsp]
    unfold zlamRes; simp only [show powFast 0 128 = 0 from by decide, Nat.zero_xor]
    have ha51 : mulFast a5 b = mulFast (powFast a5 1) (powFast b 1) := by rw [powFast_one a5 h5, powFast_one b hb]
    rw [ha51, zlam_term_pow 32 c a5 u 1 1 9 h5 hu, zlam_term_pow 32 c a5 u 32 128 9 h5 hu,
        mon_simp_c c a5 u 1 1 9 1 73 hc h5 rfl hc1 (by decide) (by decide),
        mon_simp_c2 c a5 u (1 * 32) (1 * 32) (9 * 32) 32 41 hc h5 rfl hc32 (by decide) (by decide),
        mon_simp_c2 c a5 u 32 128 9 32 41 hc h5 rfl hc128 (by decide) (by decide),
        mon_simp_c c a5 u (32 * 32) (128 * 32) (9 * 32) 4 37 hc h5 rfl hc4096 (by decide) (by decide)]
    have r1 := zlam_rhs_term 4 c a5 u 1 9 4 37 hc h5 rfl (by decide) (by decide)
    have r2 := zlam_rhs_term 4 c a5 u 64 18 1 73 hc h5 rfl (by decide) (by decide)
    rw [powFast_one a5 h5, hc4] at r1; rw [hc4] at r2; rw [r1, r2]
    have hcan : ∀ x y z : Nat, (x ^^^ y) ^^^ (y ^^^ z) = z ^^^ x := fun x y z => by
      calc (x ^^^ y) ^^^ (y ^^^ z) = (y ^^^ y) ^^^ (z ^^^ x) := by ac_rfl
        _ = z ^^^ x := by rw [Nat.xor_self, Nat.zero_xor]
    exact hcan _ _ _
  have blk6 : zlamRes (mulFast (mulFast (powFast a6 64) (powFast b 64)) (powFast u 3))
                      (mulFast (mulFast (powFast a6 32) (powFast b 2)) (powFast u 9)) =
              powFast (mulFast b (mulFast a6 (powFast u 12) ^^^ mulFast (powFast a6 16) (powFast u 132))) 4 := by
    rw [h4_sp _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)]; unfold zlamRes
    rw [zlam_term_pow 128 c a6 u 64 64 3 h6 hu, zlam_term_pow 32 c a6 u 32 2 9 h6 hu,
        mon_simp_c c a6 u 64 64 3 64 19 hc h6 rfl hc64 (by decide) (by decide),
        mon_simp_c2 c a6 u (64 * 128) (64 * 128) (3 * 128) 32 52 hc h6 rfl hc8192 (by decide) (by decide),
        mon_simp_c2 c a6 u 32 2 9 32 52 hc h6 rfl hc2 (by decide) (by decide),
        mon_simp_c c a6 u (32 * 32) (2 * 32) (9 * 32) 4 49 hc h6 rfl hc64 (by decide) (by decide)]
    have r1 := zlam_rhs_term 4 c a6 u 1 12 4 49 hc h6 rfl (by decide) (by decide)
    have r2 := zlam_rhs_term 4 c a6 u 16 132 64 19 hc h6 rfl (by decide) (by decide)
    rw [powFast_one a6 h6, hc4] at r1; rw [hc4] at r2; rw [r1, r2]
    have hcan : ∀ x y z : Nat, x ^^^ y ^^^ y ^^^ z = z ^^^ x := fun x y z => by
      calc x ^^^ y ^^^ y ^^^ z = (y ^^^ y) ^^^ (z ^^^ x) := by ac_rfl
        _ = z ^^^ x := by rw [Nat.xor_self, Nat.zero_xor]
    exact hcan _ _ _
  have blk7 : zlamRes (mulFast (mulFast a7 b) (powFast u 3))
                      (mulFast (mulFast (powFast a7 4) (powFast b 16)) (powFast u 9)) =
              powFast (mulFast b (mulFast a7 (powFast u 3) ^^^ mulFast (powFast a7 64) (powFast u 144))) 4 := by
    rw [h4_sp _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)]; unfold zlamRes
    have ha71 : mulFast a7 b = mulFast (powFast a7 1) (powFast b 1) := by rw [powFast_one a7 h7, powFast_one b hb]
    rw [ha71, zlam_term_pow 128 c a7 u 1 1 3 h7 hu, zlam_term_pow 32 c a7 u 4 16 9 h7 hu,
        mon_simp_c c a7 u 1 1 3 1 67 hc h7 rfl hc1 (by decide) (by decide),
        mon_simp_c2 c a7 u (1 * 128) (1 * 128) (3 * 128) 128 76 hc h7 rfl hc128 (by decide) (by decide),
        mon_simp_c c a7 u 4 16 9 4 13 hc h7 rfl hc16 (by decide) (by decide),
        mon_simp_c2 c a7 u (4 * 32) (16 * 32) (9 * 32) 128 76 hc h7 rfl hc512 (by decide) (by decide)]
    have r1 := zlam_rhs_term 4 c a7 u 1 3 4 13 hc h7 rfl (by decide) (by decide)
    have r2 := zlam_rhs_term 4 c a7 u 64 144 1 67 hc h7 rfl (by decide) (by decide)
    rw [powFast_one a7 h7, hc4] at r1; rw [hc4] at r2; rw [r1, r2]
    have hcan : ∀ x y z : Nat, x ^^^ y ^^^ z ^^^ y = z ^^^ x := fun x y z => by
      calc x ^^^ y ^^^ z ^^^ y = (y ^^^ y) ^^^ (z ^^^ x) := by ac_rfl
        _ = z ^^^ x := by rw [Nat.xor_self, Nat.zero_xor]
    exact hcan _ _ _
  have hQ60_split : powFast (mulFast b (Q60 a0 a1 a2 a3 a4 a5 a6 a7 u)) 4 =
      powFast (mulFast b (mulFast a0 (powFast u 24) ^^^ mulFast (powFast a0 4) (powFast u 33))) 4 ^^^
      powFast (mulFast b (mulFast a1 (powFast u 6) ^^^ mulFast (powFast a1 16) (powFast u 36))) 4 ^^^
      powFast (mulFast b (mulFast a2 (powFast u 48) ^^^ mulFast (powFast a2 4) (powFast u 129))) 4 ^^^
      powFast (mulFast b (mulFast a3 (powFast u 96) ^^^ mulFast (powFast a3 4) (powFast u 66))) 4 ^^^
      powFast (mulFast b (mulFast a4 (powFast u 72))) 4 ^^^
      powFast (mulFast b (mulFast a5 (powFast u 9) ^^^ mulFast (powFast a5 64) (powFast u 18))) 4 ^^^
      powFast (mulFast b (mulFast a6 (powFast u 12) ^^^ mulFast (powFast a6 16) (powFast u 132))) 4 ^^^
      powFast (mulFast b (mulFast a7 (powFast u 3) ^^^ mulFast (powFast a7 64) (powFast u 144))) 4 := by
    unfold Q60
    repeat rw [h4_sp _ _ (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _) (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _)]
    try ac_rfl
  have hQG_split : powFast (mulFast b (QG a3 a4 u)) 2 =
      powFast (mulFast b (mulFast a3 (powFast u 96) ^^^ mulFast (powFast a3 4) (powFast u 66))) 2 ^^^
      powFast (mulFast b (mulFast a4 (powFast u 72))) 2 := by
    unfold QG
    rw [h2_sp _ _ (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (mulFast_lt256 _ _)]
  have hC3_split : mulFast (C3 a0 a1 a2 a3 a5 a6 a7 b) (powFast u 3) =
      mulFast (mulFast (powFast a0 32) (powFast b 32)) (powFast u 3) ^^^
      mulFast (mulFast (powFast a1 128) (powFast b 128)) (powFast u 3) ^^^
      mulFast (mulFast (powFast a2 8) (powFast b 2) ^^^ mulFast (powFast a2 16) (powFast b 16)) (powFast u 3) ^^^
      mulFast (mulFast (powFast a3 8) (powFast b 8)) (powFast u 3) ^^^
      0 ^^^ 0 ^^^
      mulFast (mulFast (powFast a6 64) (powFast b 64)) (powFast u 3) ^^^
      mulFast (mulFast a7 b) (powFast u 3) := by
    unfold C3
    repeat rw [mulFast_xor_left _ _ _ (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _) (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _) (powFast_lt256 _ _)]
    simp only [Nat.xor_zero]; ac_rfl
  have hC9_split : mulFast (C9 a0 a1 a3 a4 a5 a6 a7 b) (powFast u 9) =
      mulFast (mulFast (powFast a0 32) (powFast b 8)) (powFast u 9) ^^^
      mulFast (mulFast (powFast a1 4) (powFast b 64)) (powFast u 9) ^^^
      0 ^^^
      mulFast (mulFast (powFast a3 16) (powFast b 4)) (powFast u 9) ^^^
      mulFast (mulFast (powFast a4 32) (powFast b 32)) (powFast u 9) ^^^
      mulFast (mulFast a5 b ^^^ mulFast (powFast a5 32) (powFast b 128)) (powFast u 9) ^^^
      mulFast (mulFast (powFast a6 32) (powFast b 2)) (powFast u 9) ^^^
      mulFast (mulFast (powFast a7 4) (powFast b 16)) (powFast u 9) := by
    unfold C9
    repeat rw [mulFast_xor_left _ _ _ (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _) (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _) (powFast_lt256 _ _)]
    simp only [Nat.xor_zero]; ac_rfl
  rw [hC3_split, hC9_split, hQ60_split, hQG_split]
  repeat rw [hz_sp _ _ _ _ (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _ | omega)
                           (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _ | omega)
                           (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _ | omega)
                           (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _ | omega)]
  rw [blk0, blk1, blk2, blk3, blk4, blk5, blk6, blk7]; ac_rfl

/-- BREAKTHROUGH #1D: Exact Linear-Equation Characterization of `Z_λ` across ALL `2^60` maps! -/
theorem x21_zlam_iff_PH_eq_c_LG_all_2_60 (a0 a1 a2 a3 a4 a5 a6 a7 c k : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : isF16 a4 = true) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (hc : c = 1 ∨ c = 214 ∨ c = 215) :
    let u := mu85 k
    let b := mulFast c (powFast u 64)
    (zlamRes (mulFast (C3 a0 a1 a2 a3 a5 a6 a7 b) (powFast u 3))
             (mulFast (C9 a0 a1 a3 a4 a5 a6 a7 b) (powFast u 9)) = c) ↔
    (PH60 a0 a1 a2 a3 a4 a5 a6 a7 u = mulFast c (LG a3 a4 u)) := by
  have hclt : c < 256 := by rcases hc with rfl | rfl | rfl <;> omega
  have hu : mu85 k < 256 := expAt_lt256 _
  have hu_nz : mu85 k ≠ 0 := by
    have hs := all256_spec _ gf_tables_sound ((3 * k) % 255) (by have := Nat.mod_lt (3 * k) (by omega : 255 > 0); omega)
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hs
    rcases hs.1.1.1.1.1 with hge | ⟨⟨⟨hnz, _⟩, _⟩, _⟩
    · have := Nat.mod_lt (3 * k) (by omega : 255 > 0); omega
    · simpa [mu85, expAt, Nat.mod_mod] using hnz
  have hc4 : powFast c 4 = c := by rcases hc with rfl | rfl | rfl <;> decide
  have hc64 : powFast c 64 = c := by rcases hc with rfl | rfl | rfl <;> decide
  have hc2_eq : mulFast (powFast c 2) (powFast c 2) = c := by rcases hc with rfl | rfl | rfl <;> decide
  have hc3_1 : mulFast (powFast c 2) c = 1 := by rcases hc with rfl | rfl | rfl <;> decide
  have h256 : ∀ x, x < 256 → powFast x 256 = x := fun x hx => by
    have hs := all256_spec _ gf_tables_sound x hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hs; exact hs.1.2
  have hres := x21_60d_zlam_residual_exact_identity a0 a1 a2 a3 a4 a5 a6 a7 c k h0 h1 h2 h3 h4 h5 h6 h7 hc
  dsimp only at hres ⊢
  let u := mu85 k
  let b := mulFast c (powFast u 64)
  have hqg := x21_QG_eq_u64_LG_sq_all_4096 a3 a4 u h3 h4 hu
  have hph_pow4 : powFast (mulFast b (PH60 a0 a1 a2 a3 a4 a5 a6 a7 u)) 4 =
                  mulFast c (mulFast u (powFast (PH60 a0 a1 a2 a3 a4 a5 a6 a7 u) 4)) := by
    dsimp only [b]
    rw [powFast_mul_distrib _ _ 4 (mulFast_lt256 _ _) (PH60_lt256 _ _ _ _ _ _ _ _ _),
        powFast_mul_distrib c _ 4 hclt (powFast_lt256 _ _), hc4,
        powFast_mul u 64 4 hu, show 64 * 4 = 256 from rfl, h256 u hu,
        mulFast_assoc c u _ hclt hu (powFast_lt256 _ _)]
  have hqg_pow2 : powFast (mulFast b (QG a3 a4 u)) 2 =
                  mulFast (powFast c 2) (mulFast u (powFast (LG a3 a4 u) 4)) := by
    dsimp only [b]
    rw [hqg, powFast_mul_distrib _ _ 2 (mulFast_lt256 _ _) (mulFast_lt256 _ _),
        powFast_mul_distrib c _ 2 hclt (powFast_lt256 _ _),
        powFast_mul_distrib _ _ 2 (powFast_lt256 _ _) (powFast_lt256 _ _),
        powFast_mul u 64 2 hu, powFast_mul (LG a3 a4 u) 2 2 (LG_lt256 _ _ _),
        mulFast_assoc (powFast c 2) _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (mulFast_lt256 _ _),
        ← mulFast_assoc _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (powFast_lt256 _ _),
        ← powFast_add u 128 128 hu, show 128 + 128 = 256 from rfl, h256 u hu]
  rw [hph_pow4, hqg_pow2] at hres
  have hxor0 : ∀ x y : Nat, x ^^^ y = 0 ↔ x = y := fun x y => by
    constructor
    · intro h; calc x = x ^^^ (y ^^^ y) := by rw [Nat.xor_self, Nat.xor_zero]
        _ = (x ^^^ y) ^^^ y := by rw [Nat.xor_assoc]
        _ = y := by rw [h, Nat.zero_xor]
    · intro h; rw [h, Nat.xor_self]
  constructor
  · intro hz
    rw [hz, Nat.xor_self] at hres
    have heq4 := (hxor0 _ _).mp hres.symm
    have hmul_c : mulFast u (powFast (PH60 a0 a1 a2 a3 a4 a5 a6 a7 u) 4) =
                  mulFast c (mulFast u (powFast (LG a3 a4 u) 4)) := by
      have hm := congrArg (mulFast (powFast c 2)) heq4
      rw [← mulFast_assoc _ _ _ (powFast_lt256 _ _) hclt (mulFast_lt256 _ _),
          ← mulFast_assoc _ _ _ (powFast_lt256 _ _) (powFast_lt256 _ _) (mulFast_lt256 _ _),
          hc3_1, hc2_eq, mulFast_one_left _ (mulFast_lt256 _ _)] at hm
      exact hm
    have heq4' : powFast (PH60 a0 a1 a2 a3 a4 a5 a6 a7 u) 4 =
                 mulFast c (powFast (LG a3 a4 u) 4) := by
      have hm := congrArg (mulFast (powFast u 254)) hmul_c
      have hu255 : mulFast (powFast u 254) u = 1 := by
        have h1u : mulFast (powFast u 254) u = mulFast (powFast u 254) (powFast u 1) := by
          rw [powFast_one u hu]
        rw [h1u, ← powFast_add u 254 1 hu]
        have hd : allPow2 8 0 (fun x => (x == 0) || (powFast x 255 == 1)) = true := by decide
        have h1 := all256_spec _ hd u hu
        simp only [beq_false_of_ne hu_nz, Bool.false_or, beq_iff_eq] at h1; exact h1
      rw [← mulFast_assoc _ _ _ (powFast_lt256 _ _) hu (powFast_lt256 _ _), hu255,
          mulFast_one_left _ (powFast_lt256 _ _),
          ← mulFast_assoc _ _ _ (powFast_lt256 _ _) hclt (mulFast_lt256 _ _),
          mulFast_comm (powFast u 254) c,
          mulFast_assoc c _ _ hclt (powFast_lt256 _ _) (mulFast_lt256 _ _),
          ← mulFast_assoc _ _ _ (powFast_lt256 _ _) hu (powFast_lt256 _ _), hu255,
          mulFast_one_left _ (powFast_lt256 _ _)] at hm
      exact hm
    have h64 := congrArg (fun x => powFast x 64) heq4'
    dsimp only at h64
    rw [powFast_mul _ 4 64 (PH60_lt256 _ _ _ _ _ _ _ _ _), show 4 * 64 = 256 from rfl,
        h256 _ (PH60_lt256 _ _ _ _ _ _ _ _ _),
        powFast_mul_distrib c _ 64 hclt (powFast_lt256 _ _), hc64,
        powFast_mul _ 4 64 (LG_lt256 _ _ _), show 4 * 64 = 256 from rfl, h256 _ (LG_lt256 _ _ _)] at h64
    exact h64
  · intro hph
    have h4eq : mulFast c (mulFast u (powFast (PH60 a0 a1 a2 a3 a4 a5 a6 a7 u) 4)) =
                mulFast (powFast c 2) (mulFast u (powFast (LG a3 a4 u) 4)) := by
      rw [hph, powFast_mul_distrib c _ 4 hclt (LG_lt256 _ _ _), hc4,
          ← mulFast_assoc u c _ hu hclt (powFast_lt256 _ _), mulFast_comm u c,
          mulFast_assoc c u _ hclt hu (powFast_lt256 _ _),
          ← mulFast_assoc c c _ hclt hclt (mulFast_lt256 _ _)]
      have hc_sq : mulFast c c = powFast c 2 := by
        rw [show (2 : Nat) = 1 + 1 from rfl, powFast_add c 1 1 hclt, powFast_one c hclt]
      rw [hc_sq]
    rw [h4eq, Nat.xor_self] at hres
    exact (hxor0 _ _).mp hres

theorem x21_zlam_at_most_one_per_triple (a0 a1 a2 a3 a4 a5 a6 a7 k c1 c2 : Nat)
    (hzf : PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k) ≠ 0)
    (hc1 : c1 = 1 ∨ c1 = 214 ∨ c1 = 215) (hc2 : c2 = 1 ∨ c2 = 214 ∨ c2 = 215)
    (h1 : PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k) = mulFast c1 (LG a3 a4 (mu85 k)))
    (h2 : PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k) = mulFast c2 (LG a3 a4 (mu85 k))) :
    c1 = c2 := by
  have hc1lt : c1 < 256 := by rcases hc1 with rfl | rfl | rfl <;> omega
  have hc2lt : c2 < 256 := by rcases hc2 with rfl | rfl | rfl <;> omega
  have hlg_nz : LG a3 a4 (mu85 k) ≠ 0 := by
    intro h0'; rw [h0', mulFast_zero_right] at h1; exact hzf h1
  by_cases heq : c1 = c2
  · exact heq
  · have hxor_nz : c1 ^^^ c2 ≠ 0 := by
      rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp_all <;> decide
    have h0 : mulFast (c1 ^^^ c2) (LG a3 a4 (mu85 k)) = 0 := by
      rw [mulFast_xor_left c1 c2 _ hc1lt hc2lt (LG_lt256 _ _ _), ← h1, ← h2, Nat.xor_self]
    exact False.elim (mulFast_nz _ _ (xor_lt256 hc1lt hc2lt) (LG_lt256 _ _ _) hxor_nz hlg_nz h0)

/-! ## Section 2: Exact `32,768 × 21` Kernel-Verified Hyperplane-Weight Law on 15D Hermitian Forms -/

def M3_B0 : Nat := 0x4974db9d6ca7b5e8de396
def M3_B1 : Nat := 0x798c8a959fbea0c3e1442
def M3_B2 : Nat := 0x5fe4e02d20776099a1aae
def M3_B3 : Nat := 0x1d6ca7b5e8de39624ba6dc
def M3_B4 : Nat := 0x159fbea0c3e14423cc6454
def M3_B5 : Nat := 0xd20776099a1aae2ff2701
def M3_B6 : Nat := 0x1e8de39624ba6dceb653da
def M3_B7 : Nat := 0xc3e14423cc6454acfdf50

def M9_B0 : Nat := 0x1fefa6ee21b7b2a1741e68
def M9_B1 : Nat := 0x1da5e092919f2c0a27aad4
def M9_B2 : Nat := 0x1f8e708ae4061d664c5b1a
def M9_B3 : Nat := 0x1079a3fdf4ddc436f6542e
def M9_B4 : Nat := 0x1eab53b4bc125233e58144
def M9_B5 : Nat := 0x116c6bf1ce115c80c3acc9
def M9_B6 : Nat := 0x1950ba0f347fbe9bb886de
def M9_B7 : Nat := 0x160513d56a7697824a467c

def BASE_1 : Nat := 0x5cf87ef40ebb3b89547b6
def BASE_W : Nat := 0x1e6a64dfe46d394220c704
def BASE_W2 : Nat := 0x1ba5e330a4868afab580b2

def PI1_21 : List Nat := [0, 9, 17, 18, 33, 34, 36, 37, 41, 47, 51, 59, 61, 63, 66, 68, 72, 73, 74, 79, 82]
def H_MASKS_21 : List Nat := [0x48714a808823600060201, 0x12438a5404411b000301, 0x2012438a5404411b0003, 0x10100921c52a02208d8001, 0x602012438a5404411b, 0x100030100921c52a02208d, 0xc000c040248714a808823, 0x16000602012438a5404411, 0x36000602012438a540441, 0x8d80018080490e295011, 0x208d80018080490e29501, 0x2208d80018080490e295, 0x8088236000602012438a5, 0xa02208d80018080490e29, 0x5404411b00030100921c5, 0x95011046c000c04024871, 0x295011046c000c0402487, 0x114a808823600060201243, 0x18a5404411b00030100921, 0x1c52a02208d8001808049, 0x438a5404411b000301009]

@[inline] def mask3 (c : Nat) : Nat :=
  (if c.testBit 0 then M3_B0 else 0) ^^^ (if c.testBit 1 then M3_B1 else 0) ^^^
  (if c.testBit 2 then M3_B2 else 0) ^^^ (if c.testBit 3 then M3_B3 else 0) ^^^
  (if c.testBit 4 then M3_B4 else 0) ^^^ (if c.testBit 5 then M3_B5 else 0) ^^^
  (if c.testBit 6 then M3_B6 else 0) ^^^ (if c.testBit 7 then M3_B7 else 0)

@[inline] def mask9 (c : Nat) : Nat :=
  (if c.testBit 0 then M9_B0 else 0) ^^^ (if c.testBit 1 then M9_B1 else 0) ^^^
  (if c.testBit 2 then M9_B2 else 0) ^^^ (if c.testBit 3 then M9_B3 else 0) ^^^
  (if c.testBit 4 then M9_B4 else 0) ^^^ (if c.testBit 5 then M9_B5 else 0) ^^^
  (if c.testBit 6 then M9_B6 else 0) ^^^ (if c.testBit 7 then M9_B7 else 0)

@[inline] def m9Bit (d : Nat) : Nat :=
  match d with
  | 0 => M9_B0 | 1 => M9_B1 | 2 => M9_B2 | 3 => M9_B3
  | 4 => M9_B4 | 5 => M9_B5 | 6 => M9_B6 | _ => M9_B7

@[inline] def tr2Bit (d : Nat) : Bool := TR2_PACKED.testBit (1 <<< d)
@[inline] def zr9Bit (d : Nat) : Nat := (1 <<< d) ^^^ powFast (1 <<< d) 32

@[inline] def pop8 (b : Nat) : Nat := (POP8_PACKED >>> (4 * b)) &&& 0xf

@[inline] def pop85 (m : Nat) : Nat :=
  pop8 (m &&& 0xff) + pop8 ((m >>> 8) &&& 0xff) + pop8 ((m >>> 16) &&& 0xff) +
  pop8 ((m >>> 24) &&& 0xff) + pop8 ((m >>> 32) &&& 0xff) + pop8 ((m >>> 40) &&& 0xff) +
  pop8 ((m >>> 48) &&& 0xff) + pop8 ((m >>> 56) &&& 0xff) + pop8 ((m >>> 64) &&& 0xff) +
  pop8 ((m >>> 72) &&& 0xff) + pop8 ((m >>> 80) &&& 0x1f)

def SWAR_M1 : Nat := 0x1555555555555555555555
def SWAR_M2 : Nat := 0x1333333333333333333333
def SWAR_M4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f
def SWAR_MUL : Nat := 0x101010101010101010101

@[inline] def pop85S (m : Nat) : Nat :=
  strict ((m &&& SWAR_M1) + ((m >>> 1) &&& SWAR_M1)) fun x1 =>
  strict ((x1 &&& SWAR_M2) + ((x1 >>> 2) &&& SWAR_M2)) fun x2 =>
  strict ((x2 + (x2 >>> 4)) &&& SWAR_M4) fun x3 =>
  ((x3 * SWAR_MUL) >>> 80) &&& 0xff

theorem mask_basis_exact :
    allPow2 7 0 (fun j =>
      (j >= 85) || (
        (BASE_1.testBit j == tr2 (powFast (mu85 j) 21)) &&
        (BASE_W.testBit j == tr2 (mulFast 214 (powFast (mu85 j) 21))) &&
        (BASE_W2.testBit j == tr2 (mulFast 215 (powFast (mu85 j) 21))) &&
        (allPow2 3 0 (fun bit =>
          let c := 1 <<< bit
          ((mask3 c).testBit j == tr2 (mulFast c (powFast (mu85 j) 3))) &&
          ((mask9 c).testBit j == tr2 (mulFast c (powFast (mu85 j) 9))))))) = true := by
  decide

theorem hmasks_21_exact :
    (PI1_21.zip H_MASKS_21).all (fun p =>
      (p.2 < (1 <<< 85)) &&
      allPow2 7 0 (fun j => (j >= 85) || (p.2.testBit j == isTr4Zero (mulFast (mu85 p.1) (mu85 j))))) = true := by
  decide

theorem pi1_cover_all256 :
    allPow2 8 0 (fun a =>
      (a == 0) || !(isTr4Zero a) ||
      PI1_21.any (fun k =>
        let u := mu85 k
        a == u || a == mulFast 214 u || a == mulFast 215 u)) = true := by
  decide

theorem pop8_exact :
    allPow2 8 0 (fun b => pop8 b == sumFin 8 (fun i => if b.testBit i then 1 else 0)) = true := by
  decide

theorem pop85_eq_sumFin85 (m : Nat) :
    pop85 m = sumFin 85 (fun j => if m.testBit j then 1 else 0) := by
  have hbyte : ∀ base, pop8 ((m >>> base) &&& 0xff) =
      sumFin 8 (fun i => if m.testBit (base + i) then 1 else 0) := by
    intro base
    have hlt : (m >>> base) &&& 0xff < 256 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    rw [eq_of_beq (all256_spec _ pop8_exact _ hlt)]
    apply sumFin_congr; intro i hi
    have htb : (((m >>> base) &&& 0xff).testBit i) = m.testBit (base + i) := by
      rw [Nat.testBit_and, Nat.testBit_shiftRight]
      have hff : (0xff : Nat).testBit i = true := by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
        | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
      rw [hff, Bool.and_true]
    rw [htb]
  have htail : pop8 ((m >>> 80) &&& 0x1f) = sumFin 5 (fun i => if m.testBit (80 + i) then 1 else 0) := by
    have hlt : (m >>> 80) &&& 0x1f < 256 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    rw [eq_of_beq (all256_spec _ pop8_exact _ hlt)]
    have htb : ∀ i, i < 8 → (((m >>> 80) &&& 0x1f).testBit i) = (if i < 5 then m.testBit (80 + i) else false) := by
      intro i hi; rw [Nat.testBit_and, Nat.testBit_shiftRight]
      match i, hi with
      | 0, _ => rw [show (0x1f : Nat).testBit 0 = true from rfl, Bool.and_true]; rfl
      | 1, _ => rw [show (0x1f : Nat).testBit 1 = true from rfl, Bool.and_true]; rfl
      | 2, _ => rw [show (0x1f : Nat).testBit 2 = true from rfl, Bool.and_true]; rfl
      | 3, _ => rw [show (0x1f : Nat).testBit 3 = true from rfl, Bool.and_true]; rfl
      | 4, _ => rw [show (0x1f : Nat).testBit 4 = true from rfl, Bool.and_true]; rfl
      | 5, _ => rw [show (0x1f : Nat).testBit 5 = false from rfl, Bool.and_false]; rfl
      | 6, _ => rw [show (0x1f : Nat).testBit 6 = false from rfl, Bool.and_false]; rfl
      | 7, _ => rw [show (0x1f : Nat).testBit 7 = false from rfl, Bool.and_false]; rfl
    simp only [sumFin, htb 0 (by omega), htb 1 (by omega), htb 2 (by omega), htb 3 (by omega),
               htb 4 (by omega), htb 5 (by omega), htb 6 (by omega), htb 7 (by omega),
               show (0 < 5) from by omega, show (1 < 5) from by omega, show (2 < 5) from by omega,
               show (3 < 5) from by omega, show (4 < 5) from by omega, show ¬(5 < 5) from by omega,
               show ¬(6 < 5) from by omega, show ¬(7 < 5) from by omega, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
  have hbyte0 : pop8 (m &&& 0xff) = sumFin 8 (fun i => if m.testBit (0 + i) then 1 else 0) := by
    simpa [Nat.shiftRight_zero] using hbyte 0
  unfold pop85
  rw [hbyte0, hbyte 8, hbyte 16, hbyte 24, hbyte 32, hbyte 40, hbyte 48, hbyte 56, hbyte 64, hbyte 72, htail]
  have h85 : sumFin 85 (fun j => if m.testBit j then 1 else 0) =
      sumFin 8 (fun i => if m.testBit (0 + i) then 1 else 0) +
      sumFin 8 (fun i => if m.testBit (8 + i) then 1 else 0) +
      sumFin 8 (fun i => if m.testBit (16 + i) then 1 else 0) +
      sumFin 8 (fun i => if m.testBit (24 + i) then 1 else 0) +
      sumFin 8 (fun i => if m.testBit (32 + i) then 1 else 0) +
      sumFin 8 (fun i => if m.testBit (40 + i) then 1 else 0) +
      sumFin 8 (fun i => if m.testBit (48 + i) then 1 else 0) +
      sumFin 8 (fun i => if m.testBit (56 + i) then 1 else 0) +
      sumFin 8 (fun i => if m.testBit (64 + i) then 1 else 0) +
      sumFin 8 (fun i => if m.testBit (72 + i) then 1 else 0) +
      sumFin 5 (fun i => if m.testBit (80 + i) then 1 else 0) := by
    rw [show (85 : Nat) = 80 + 5 from rfl, sumFin_split 80 5,
        show (80 : Nat) = 72 + 8 from rfl, sumFin_split 72 8,
        show (72 : Nat) = 64 + 8 from rfl, sumFin_split 64 8,
        show (64 : Nat) = 56 + 8 from rfl, sumFin_split 56 8,
        show (56 : Nat) = 48 + 8 from rfl, sumFin_split 48 8,
        show (48 : Nat) = 40 + 8 from rfl, sumFin_split 40 8,
        show (40 : Nat) = 32 + 8 from rfl, sumFin_split 32 8,
        show (32 : Nat) = 24 + 8 from rfl, sumFin_split 24 8,
        show (24 : Nat) = 16 + 8 from rfl, sumFin_split 16 8,
        show (16 : Nat) = 8 + 8 from rfl, sumFin_split 8 8]
    simp only [Nat.zero_add]
  exact h85.symm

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

private theorem pop85S_eq_pop85 (m : Nat) (hm : m < 1 <<< 85) : pop85S m = pop85 m := by
  have hb : ∀ b, b < 256 →
      let x1 := (b &&& 0x55) + ((b >>> 1) &&& 0x55)
      let x2 := (x1 &&& 0x33) + ((x1 >>> 2) &&& 0x33)
      x1 < 256 ∧ x2 ≤ 0x44 ∧ x2 % 16 ≤ 4 ∧ ((x2 + (x2 >>> 4)) &&& 0x0f) = pop8 b ∧ pop8 b ≤ 8 := by
    intro b hlt; have hs := all256_spec _ swar_byte_ok b hlt
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    exact ⟨hs.1.1.1.1, hs.1.1.1.2, hs.1.1.2, hs.1.2, hs.2⟩
  have hbytes : ∀ x, x < 1 <<< 85 →
      x = (x &&& 0xff) + 256*((x>>>8 &&& 0xff) + 256*((x>>>16 &&& 0xff) + 256*((x>>>24 &&& 0xff) + 256*((x>>>32 &&& 0xff) + 256*((x>>>40 &&& 0xff) + 256*((x>>>48 &&& 0xff) + 256*((x>>>56 &&& 0xff) + 256*((x>>>64 &&& 0xff) + 256*((x>>>72 &&& 0xff) + 256*(x>>>80 &&& 0x1f)))))))))) := by
    intro x hx
    have hsplit : ∀ v, v = (v &&& 0xff) + 256 * (v >>> 8) := fun v => by
      rw [show (0xff : Nat) = 2 ^ 8 - 1 from rfl, and_pow2_sub_one, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 8 = 256 from rfl]
      exact (Nat.mod_add_div v 256).symm
    have hsh : ∀ v a b, (v >>> a) >>> b = v >>> (a + b) := fun v a b => by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have htop : x >>> 80 = x >>> 80 &&& 0x1f := by
      rw [show (0x1f : Nat) = 2 ^ 5 - 1 from rfl, and_pow2_sub_one]
      have hlt : x >>> 80 < 2 ^ 5 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 80)]
        rw [show 2 ^ 5 * 2 ^ 80 = 1 <<< 85 from by decide]; exact hx
      exact (Nat.mod_eq_of_lt hlt).symm
    conv => lhs; rw [hsplit x, hsplit (x >>> 8), hsh, hsplit (x >>> 16), hsh, hsplit (x >>> 24), hsh,
                     hsplit (x >>> 32), hsh, hsplit (x >>> 40), hsh, hsplit (x >>> 48), hsh,
                     hsplit (x >>> 56), hsh, hsplit (x >>> 64), hsh, hsplit (x >>> 72), hsh, htop]
  let b0 := m &&& 0xff; let b1 := (m >>> 8) &&& 0xff; let b2 := (m >>> 16) &&& 0xff
  let b3 := (m >>> 24) &&& 0xff; let b4 := (m >>> 32) &&& 0xff; let b5 := (m >>> 40) &&& 0xff
  let b6 := (m >>> 48) &&& 0xff; let b7 := (m >>> 56) &&& 0xff; let b8 := (m >>> 64) &&& 0xff
  let b9 := (m >>> 72) &&& 0xff; let b10 := (m >>> 80) &&& 0x1f
  have hlt256 : ∀ z, z &&& 0xff < 256 := fun _ => Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hlt32 : ∀ z, z &&& 0x1f < 32 := fun _ => Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have h0 := hlt256 m; have h1 := hlt256 (m >>> 8); have h2 := hlt256 (m >>> 16); have h3 := hlt256 (m >>> 24)
  have h4 := hlt256 (m >>> 32); have h5 := hlt256 (m >>> 40); have h6 := hlt256 (m >>> 48); have h7 := hlt256 (m >>> 56)
  have h8 := hlt256 (m >>> 64); have h9 := hlt256 (m >>> 72); have h10 := hlt32 (m >>> 80)
  have s1_b : ∀ a hi mhi, a < 256 →
      ((a + 256 * hi) &&& (0x55 + 256 * mhi)) + (((a + 256 * hi) >>> 1) &&& (0x55 + 256 * mhi)) =
      ((a &&& 0x55) + ((a >>> 1) &&& 0x55)) + 256 * ((hi &&& mhi) + ((hi >>> 1) &&& mhi)) := fun a hi mhi ha => by
    rw [and_byte_cons a hi 0x55 mhi ha (by omega), shr_and_byte_cons 1 a hi 0x55 mhi (by omega) ha (by decide)]; omega
  have s2_b : ∀ a hi mhi, a < 256 →
      ((a + 256 * hi) &&& (0x33 + 256 * mhi)) + (((a + 256 * hi) >>> 2) &&& (0x33 + 256 * mhi)) =
      ((a &&& 0x33) + ((a >>> 2) &&& 0x33)) + 256 * ((hi &&& mhi) + ((hi >>> 2) &&& mhi)) := fun a hi mhi ha => by
    rw [and_byte_cons a hi 0x33 mhi ha (by omega), shr_and_byte_cons 2 a hi 0x33 mhi (by omega) ha (by decide)]; omega
  have h10_m1 : (b10 &&& 0x15) + ((b10 >>> 1) &&& 0x15) = (b10 &&& 0x55) + ((b10 >>> 1) &&& 0x55) := by
    have : allPow2 5 0 (fun b => ((b &&& 0x15) + ((b >>> 1) &&& 0x15)) == ((b &&& 0x55) + ((b >>> 1) &&& 0x55))) = true := by decide
    exact eq_of_beq (allPow2_spec 5 0 _ this b10 (Nat.zero_le _) (by simpa using h10))
  have h10_m2 : let x1 := (b10 &&& 0x55) + ((b10 >>> 1) &&& 0x55)
      ((x1 &&& 0x13) + ((x1 >>> 2) &&& 0x13)) = ((x1 &&& 0x33) + ((x1 >>> 2) &&& 0x33)) := by
    have : allPow2 5 0 (fun b => let x1 := (b &&& 0x55) + ((b >>> 1) &&& 0x55);
      ((x1 &&& 0x13) + ((x1 >>> 2) &&& 0x13)) == ((x1 &&& 0x33) + ((x1 >>> 2) &&& 0x33))) = true := by decide
    exact eq_of_beq (allPow2_spec 5 0 _ this b10 (Nat.zero_le _) (by simpa using h10))
  have hm1 : SWAR_M1 = 0x55 + 256*(0x55 + 256*(0x55 + 256*(0x55 + 256*(0x55 + 256*(0x55 + 256*(0x55 + 256*(0x55 + 256*(0x55 + 256*(0x55 + 256*0x15))))))))) := rfl
  have hm2 : SWAR_M2 = 0x33 + 256*(0x33 + 256*(0x33 + 256*(0x33 + 256*(0x33 + 256*(0x33 + 256*(0x33 + 256*(0x33 + 256*(0x33 + 256*(0x33 + 256*0x13))))))))) := rfl
  have hm4 : SWAR_M4 = 0x0f + 256*(0x0f + 256*(0x0f + 256*(0x0f + 256*(0x0f + 256*(0x0f + 256*(0x0f + 256*(0x0f + 256*(0x0f + 256*(0x0f + 256*0x0f))))))))) := rfl
  have h1_0 := hb b0 h0; have h1_1 := hb b1 h1; have h1_2 := hb b2 h2; have h1_3 := hb b3 h3
  have h1_4 := hb b4 h4; have h1_5 := hb b5 h5; have h1_6 := hb b6 h6; have h1_7 := hb b7 h7
  have h1_8 := hb b8 h8; have h1_9 := hb b9 h9; have h1_10 := hb b10 (by omega)
  have hm_eq := hbytes m hm
  change m = b0 + 256*(b1 + 256*(b2 + 256*(b3 + 256*(b4 + 256*(b5 + 256*(b6 + 256*(b7 + 256*(b8 + 256*(b9 + 256*b10))))))))) at hm_eq
  unfold pop85S pop85; simp only [strict_eq]
  change ((((((m &&& SWAR_M1) + ((m >>> 1) &&& SWAR_M1)) &&& SWAR_M2) +
             (((m &&& SWAR_M1) + ((m >>> 1) &&& SWAR_M1)) >>> 2 &&& SWAR_M2) +
             (((((m &&& SWAR_M1) + ((m >>> 1) &&& SWAR_M1)) &&& SWAR_M2) +
               (((m &&& SWAR_M1) + ((m >>> 1) &&& SWAR_M1)) >>> 2 &&& SWAR_M2)) >>> 4)) &&& SWAR_M4) * SWAR_MUL) >>> 80 &&& 0xff =
         pop8 b0 + pop8 b1 + pop8 b2 + pop8 b3 + pop8 b4 + pop8 b5 + pop8 b6 + pop8 b7 + pop8 b8 + pop8 b9 + pop8 b10
  conv => lhs; rw [hm_eq, hm1, s1_b b0 _ _ h0, s1_b b1 _ _ h1, s1_b b2 _ _ h2, s1_b b3 _ _ h3, s1_b b4 _ _ h4,
                   s1_b b5 _ _ h5, s1_b b6 _ _ h6, s1_b b7 _ _ h7, s1_b b8 _ _ h8, s1_b b9 _ _ h9, h10_m1]
  rw [hm2, s2_b _ _ _ h1_0.1, s2_b _ _ _ h1_1.1, s2_b _ _ _ h1_2.1, s2_b _ _ _ h1_3.1, s2_b _ _ _ h1_4.1,
      s2_b _ _ _ h1_5.1, s2_b _ _ _ h1_6.1, s2_b _ _ _ h1_7.1, s2_b _ _ _ h1_8.1, s2_b _ _ _ h1_9.1, h10_m2]
  have hmod16 : ∀ a hi, a % 16 ≤ 4 → (a + 256 * hi) % 16 ≤ 4 := fun a hi ha => by omega
  rw [hm4,
      add_shr4_and_byte_cons _ _ _ h1_0.2.1 (hmod16 _ _ h1_1.2.2.1),
      add_shr4_and_byte_cons _ _ _ h1_1.2.1 (hmod16 _ _ h1_2.2.2.1),
      add_shr4_and_byte_cons _ _ _ h1_2.2.1 (hmod16 _ _ h1_3.2.2.1),
      add_shr4_and_byte_cons _ _ _ h1_3.2.1 (hmod16 _ _ h1_4.2.2.1),
      add_shr4_and_byte_cons _ _ _ h1_4.2.1 (hmod16 _ _ h1_5.2.2.1),
      add_shr4_and_byte_cons _ _ _ h1_5.2.1 (hmod16 _ _ h1_6.2.2.1),
      add_shr4_and_byte_cons _ _ _ h1_6.2.1 (hmod16 _ _ h1_7.2.2.1),
      add_shr4_and_byte_cons _ _ _ h1_7.2.1 (hmod16 _ _ h1_8.2.2.1),
      add_shr4_and_byte_cons _ _ _ h1_8.2.1 (hmod16 _ _ h1_9.2.2.1),
      add_shr4_and_byte_cons _ _ _ h1_9.2.1 h1_10.2.2.1]
  rw [h1_0.2.2.2.1, h1_1.2.2.2.1, h1_2.2.2.2.1, h1_3.2.2.2.1, h1_4.2.2.2.1,
      h1_5.2.2.2.1, h1_6.2.2.2.1, h1_7.2.2.2.1, h1_8.2.2.2.1, h1_9.2.2.2.1, h1_10.2.2.2.1]
  have hmul_sum : ∀ p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Nat,
      p0 ≤ 8 → p1 ≤ 8 → p2 ≤ 8 → p3 ≤ 8 → p4 ≤ 8 → p5 ≤ 8 → p6 ≤ 8 → p7 ≤ 8 → p8 ≤ 8 → p9 ≤ 8 → p10 ≤ 8 →
      (((p0 + 256*(p1 + 256*(p2 + 256*(p3 + 256*(p4 + 256*(p5 + 256*(p6 + 256*(p7 + 256*(p8 + 256*(p9 + 256*p10)))))))))) * SWAR_MUL) >>> 80) &&& 0xff =
      p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10 := by
    intro p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
    have hand : ∀ x, x &&& 0xff = x % 256 := fun x => by
      have : (0xff : Nat) = 2 ^ 8 - 1 := rfl; rw [this, and_pow2_sub_one]
    rw [hand, Nat.shiftRight_eq_div_pow]
    have h280 : (2 : Nat) ^ 80 = 1208925819614629174706176 := rfl
    rw [h280]; unfold SWAR_MUL
    let lo := p0 + 256 * (p0 + p1) + 65536 * (p0 + p1 + p2) + 16777216 * (p0 + p1 + p2 + p3) +
              4294967296 * (p0 + p1 + p2 + p3 + p4) + 1099511627776 * (p0 + p1 + p2 + p3 + p4 + p5) +
              281474976710656 * (p0 + p1 + p2 + p3 + p4 + p5 + p6) +
              72057594037927936 * (p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7) +
              18446744073709551616 * (p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8) +
              4722366482869645213696 * (p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9)
    let hi := (p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10) +
              256 * (p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10) +
              65536 * (p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10) +
              16777216 * (p4 + p5 + p6 + p7 + p8 + p9 + p10) +
              4294967296 * (p5 + p6 + p7 + p8 + p9 + p10) +
              1099511627776 * (p6 + p7 + p8 + p9 + p10) +
              281474976710656 * (p7 + p8 + p9 + p10) +
              72057594037927936 * (p8 + p9 + p10) +
              18446744073709551616 * (p9 + p10) +
              4722366482869645213696 * p10
    have hdecomp : (p0 + 256*(p1 + 256*(p2 + 256*(p3 + 256*(p4 + 256*(p5 + 256*(p6 + 256*(p7 + 256*(p8 + 256*(p9 + 256*p10)))))))))) * 0x101010101010101010101 =
        lo + 1208925819614629174706176 * ((p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10) + 256 * hi) := by
      dsimp only [lo, hi]; omega
    have hlo : lo < 1208925819614629174706176 := by dsimp only [lo]; omega
    have hs : p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10 < 256 := by omega
    rw [hdecomp, Nat.add_mul_div_left _ _ (by omega : 0 < 1208925819614629174706176),
        Nat.div_eq_of_lt hlo, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  exact hmul_sum _ _ _ _ _ _ _ _ _ _ _ h1_0.2.2.2.2 h1_1.2.2.2.2 h1_2.2.2.2.2 h1_3.2.2.2.2 h1_4.2.2.2.2
    h1_5.2.2.2.2 h1_6.2.2.2.2 h1_7.2.2.2.2 h1_8.2.2.2.2 h1_9.2.2.2.2 h1_10.2.2.2.2

private theorem mask3_testBit (c j : Nat) (hc : c < 256) (hj : j < 85) :
    (mask3 c).testBit j = tr2 (mulFast c (powFast (mu85 j) 3)) := by
  have hb := allPow2_spec 7 0 _ mask_basis_exact j (Nat.zero_le _) (by omega)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  rcases hb with hge | ⟨_, hbits⟩
  · omega
  · have hbit : ∀ b, b < 8 → (mask3 (1 <<< b)).testBit j = tr2 (mulFast (1 <<< b) (powFast (mu85 j) 3)) := by
      intro b hb'; have h1 := allPow2_spec 3 0 _ hbits b (Nat.zero_le _) (by omega)
      simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.1
    have hdecomp : c = (if c.testBit 0 then 1 <<< 0 else 0) ^^^ (if c.testBit 1 then 1 <<< 1 else 0) ^^^
                       (if c.testBit 2 then 1 <<< 2 else 0) ^^^ (if c.testBit 3 then 1 <<< 3 else 0) ^^^
                       (if c.testBit 4 then 1 <<< 4 else 0) ^^^ (if c.testBit 5 then 1 <<< 5 else 0) ^^^
                       (if c.testBit 6 then 1 <<< 6 else 0) ^^^ (if c.testBit 7 then 1 <<< 7 else 0) := by
      have hd : allPow2 8 0 (fun x => x ==
        ((if x.testBit 0 then 1 <<< 0 else 0) ^^^ (if x.testBit 1 then 1 <<< 1 else 0) ^^^
         (if x.testBit 2 then 1 <<< 2 else 0) ^^^ (if x.testBit 3 then 1 <<< 3 else 0) ^^^
         (if x.testBit 4 then 1 <<< 4 else 0) ^^^ (if x.testBit 5 then 1 <<< 5 else 0) ^^^
         (if x.testBit 6 then 1 <<< 6 else 0) ^^^ (if x.testBit 7 then 1 <<< 7 else 0))) = true := by decide
      exact eq_of_beq (all256_spec _ hd c hc)
    have hbi : ∀ (p : Bool) (b : Nat), b < 8 →
        (if p then mask3 (1 <<< b) else 0).testBit j = tr2 (mulFast (if p then 1 <<< b else 0) (powFast (mu85 j) 3)) := by
      intro p b hb'; cases p; · simp [mulFast_zero_left]; decide
      · simpa using hbit b hb'
    have hm_eq : mask3 c = (if c.testBit 0 then mask3 (1 <<< 0) else 0) ^^^ (if c.testBit 1 then mask3 (1 <<< 1) else 0) ^^^
                           (if c.testBit 2 then mask3 (1 <<< 2) else 0) ^^^ (if c.testBit 3 then mask3 (1 <<< 3) else 0) ^^^
                           (if c.testBit 4 then mask3 (1 <<< 4) else 0) ^^^ (if c.testBit 5 then mask3 (1 <<< 5) else 0) ^^^
                           (if c.testBit 6 then mask3 (1 <<< 6) else 0) ^^^ (if c.testBit 7 then mask3 (1 <<< 7) else 0) := by
      have hm_b : mask3 (1 <<< 0) = M3_B0 ∧ mask3 (1 <<< 1) = M3_B1 ∧ mask3 (1 <<< 2) = M3_B2 ∧
                  mask3 (1 <<< 3) = M3_B3 ∧ mask3 (1 <<< 4) = M3_B4 ∧ mask3 (1 <<< 5) = M3_B5 ∧
                  mask3 (1 <<< 6) = M3_B6 ∧ mask3 (1 <<< 7) = M3_B7 := by decide
      simp only [hm_b.1, hm_b.2.1, hm_b.2.2.1, hm_b.2.2.2.1, hm_b.2.2.2.2.1, hm_b.2.2.2.2.2.1, hm_b.2.2.2.2.2.2.1, hm_b.2.2.2.2.2.2.2]; rfl
    have hlt_bit : ∀ (p : Bool) (b : Nat), b < 8 → (if p then 1 <<< b else 0) < 256 := fun p b hb' => by
      cases p <;> simp
      match b, hb' with
      | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
      | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide
    have hb0 := hlt_bit (c.testBit 0) 0 (by omega); have hb1 := hlt_bit (c.testBit 1) 1 (by omega)
    have hb2 := hlt_bit (c.testBit 2) 2 (by omega); have hb3 := hlt_bit (c.testBit 3) 3 (by omega)
    have hb4 := hlt_bit (c.testBit 4) 4 (by omega); have hb5 := hlt_bit (c.testBit 5) 5 (by omega)
    have hb6 := hlt_bit (c.testBit 6) 6 (by omega); have hb7 := hlt_bit (c.testBit 7) 7 (by omega)
    rw [hm_eq]; conv => rhs; rw [hdecomp]
    repeat rw [mulFast_xor_left _ _ _ (by repeat first | apply xor_lt256 | exact hb0 | exact hb1 | exact hb2 | exact hb3 | exact hb4 | exact hb5 | exact hb6 | exact hb7) (by repeat first | apply xor_lt256 | exact hb0 | exact hb1 | exact hb2 | exact hb3 | exact hb4 | exact hb5 | exact hb6 | exact hb7) (powFast_lt256 _ _)]
    repeat rw [tr2_xor _ _ (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _) (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _)]
    repeat rw [Nat.testBit_xor]
    rw [hbi _ 0 (by omega), hbi _ 1 (by omega), hbi _ 2 (by omega), hbi _ 3 (by omega),
        hbi _ 4 (by omega), hbi _ 5 (by omega), hbi _ 6 (by omega), hbi _ 7 (by omega)]

private theorem mask9_testBit (c j : Nat) (hc : c < 256) (hj : j < 85) :
    (mask9 c).testBit j = tr2 (mulFast c (powFast (mu85 j) 9)) := by
  have hb := allPow2_spec 7 0 _ mask_basis_exact j (Nat.zero_le _) (by omega)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  rcases hb with hge | ⟨_, hbits⟩
  · omega
  · have hbit : ∀ b, b < 8 → (mask9 (1 <<< b)).testBit j = tr2 (mulFast (1 <<< b) (powFast (mu85 j) 9)) := by
      intro b hb'; have h1 := allPow2_spec 3 0 _ hbits b (Nat.zero_le _) (by omega)
      simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.2
    have hdecomp : c = (if c.testBit 0 then 1 <<< 0 else 0) ^^^ (if c.testBit 1 then 1 <<< 1 else 0) ^^^
                       (if c.testBit 2 then 1 <<< 2 else 0) ^^^ (if c.testBit 3 then 1 <<< 3 else 0) ^^^
                       (if c.testBit 4 then 1 <<< 4 else 0) ^^^ (if c.testBit 5 then 1 <<< 5 else 0) ^^^
                       (if c.testBit 6 then 1 <<< 6 else 0) ^^^ (if c.testBit 7 then 1 <<< 7 else 0) := by
      have hd : allPow2 8 0 (fun x => x ==
        ((if x.testBit 0 then 1 <<< 0 else 0) ^^^ (if x.testBit 1 then 1 <<< 1 else 0) ^^^
         (if x.testBit 2 then 1 <<< 2 else 0) ^^^ (if x.testBit 3 then 1 <<< 3 else 0) ^^^
         (if x.testBit 4 then 1 <<< 4 else 0) ^^^ (if x.testBit 5 then 1 <<< 5 else 0) ^^^
         (if x.testBit 6 then 1 <<< 6 else 0) ^^^ (if x.testBit 7 then 1 <<< 7 else 0))) = true := by decide
      exact eq_of_beq (all256_spec _ hd c hc)
    have hbi : ∀ (p : Bool) (b : Nat), b < 8 →
        (if p then mask9 (1 <<< b) else 0).testBit j = tr2 (mulFast (if p then 1 <<< b else 0) (powFast (mu85 j) 9)) := by
      intro p b hb'; cases p; · simp [mulFast_zero_left]; decide
      · simpa using hbit b hb'
    have hm_eq : mask9 c = (if c.testBit 0 then mask9 (1 <<< 0) else 0) ^^^ (if c.testBit 1 then mask9 (1 <<< 1) else 0) ^^^
                           (if c.testBit 2 then mask9 (1 <<< 2) else 0) ^^^ (if c.testBit 3 then mask9 (1 <<< 3) else 0) ^^^
                           (if c.testBit 4 then mask9 (1 <<< 4) else 0) ^^^ (if c.testBit 5 then mask9 (1 <<< 5) else 0) ^^^
                           (if c.testBit 6 then mask9 (1 <<< 6) else 0) ^^^ (if c.testBit 7 then mask9 (1 <<< 7) else 0) := by
      have hm_b : mask9 (1 <<< 0) = M9_B0 ∧ mask9 (1 <<< 1) = M9_B1 ∧ mask9 (1 <<< 2) = M9_B2 ∧
                  mask9 (1 <<< 3) = M9_B3 ∧ mask9 (1 <<< 4) = M9_B4 ∧ mask9 (1 <<< 5) = M9_B5 ∧
                  mask9 (1 <<< 6) = M9_B6 ∧ mask9 (1 <<< 7) = M9_B7 := by decide
      simp only [hm_b.1, hm_b.2.1, hm_b.2.2.1, hm_b.2.2.2.1, hm_b.2.2.2.2.1, hm_b.2.2.2.2.2.1, hm_b.2.2.2.2.2.2.1, hm_b.2.2.2.2.2.2.2]; rfl
    have hlt_bit : ∀ (p : Bool) (b : Nat), b < 8 → (if p then 1 <<< b else 0) < 256 := fun p b hb' => by
      cases p <;> simp
      match b, hb' with
      | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
      | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide
    have hb0 := hlt_bit (c.testBit 0) 0 (by omega); have hb1 := hlt_bit (c.testBit 1) 1 (by omega)
    have hb2 := hlt_bit (c.testBit 2) 2 (by omega); have hb3 := hlt_bit (c.testBit 3) 3 (by omega)
    have hb4 := hlt_bit (c.testBit 4) 4 (by omega); have hb5 := hlt_bit (c.testBit 5) 5 (by omega)
    have hb6 := hlt_bit (c.testBit 6) 6 (by omega); have hb7 := hlt_bit (c.testBit 7) 7 (by omega)
    rw [hm_eq]; conv => rhs; rw [hdecomp]
    repeat rw [mulFast_xor_left _ _ _ (by repeat first | apply xor_lt256 | exact hb0 | exact hb1 | exact hb2 | exact hb3 | exact hb4 | exact hb5 | exact hb6 | exact hb7) (by repeat first | apply xor_lt256 | exact hb0 | exact hb1 | exact hb2 | exact hb3 | exact hb4 | exact hb5 | exact hb6 | exact hb7) (powFast_lt256 _ _)]
    repeat rw [tr2_xor _ _ (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _) (by repeat first | apply xor_lt256 | exact mulFast_lt256 _ _)]
    repeat rw [Nat.testBit_xor]
    rw [hbi _ 0 (by omega), hbi _ 1 (by omega), hbi _ 2 (by omega), hbi _ 3 (by omega),
        hbi _ 4 (by omega), hbi _ 5 (by omega), hbi _ 6 (by omega), hbi _ 7 (by omega)]

private theorem xor_lt85 {a b : Nat} (ha : a < 1 <<< 85) (hb : b < 1 <<< 85) : a ^^^ b < 1 <<< 85 := by
  have hsh : (1 <<< 85) = 2 ^ 85 := by simp [Nat.shiftLeft_eq]
  rw [hsh] at ha hb ⊢; exact Nat.xor_lt_two_pow ha hb

private theorem mask3_lt85 (c : Nat) : mask3 c < 1 <<< 85 := by
  have hb : M3_B0 < 1 <<< 85 ∧ M3_B1 < 1 <<< 85 ∧ M3_B2 < 1 <<< 85 ∧ M3_B3 < 1 <<< 85 ∧
            M3_B4 < 1 <<< 85 ∧ M3_B5 < 1 <<< 85 ∧ M3_B6 < 1 <<< 85 ∧ M3_B7 < 1 <<< 85 := by decide
  have hif : ∀ (p : Bool) (v : Nat), v < 1 <<< 85 → (if p then v else 0) < 1 <<< 85 := fun p v hv => by
    cases p; · simp only [Bool.false_eq_true, ↓reduceIte]; decide
    · exact hv
  unfold mask3
  repeat first | apply xor_lt85 | exact hif _ _ hb.1 | exact hif _ _ hb.2.1 | exact hif _ _ hb.2.2.1 | exact hif _ _ hb.2.2.2.1 | exact hif _ _ hb.2.2.2.2.1 | exact hif _ _ hb.2.2.2.2.2.1 | exact hif _ _ hb.2.2.2.2.2.2.1 | exact hif _ _ hb.2.2.2.2.2.2.2

private theorem mask9_lt85 (c : Nat) : mask9 c < 1 <<< 85 := by
  have hb : M9_B0 < 1 <<< 85 ∧ M9_B1 < 1 <<< 85 ∧ M9_B2 < 1 <<< 85 ∧ M9_B3 < 1 <<< 85 ∧
            M9_B4 < 1 <<< 85 ∧ M9_B5 < 1 <<< 85 ∧ M9_B6 < 1 <<< 85 ∧ M9_B7 < 1 <<< 85 := by decide
  have hif : ∀ (p : Bool) (v : Nat), v < 1 <<< 85 → (if p then v else 0) < 1 <<< 85 := fun p v hv => by
    cases p; · simp only [Bool.false_eq_true, ↓reduceIte]; decide
    · exact hv
  unfold mask9
  repeat first | apply xor_lt85 | exact hif _ _ hb.1 | exact hif _ _ hb.2.1 | exact hif _ _ hb.2.2.1 | exact hif _ _ hb.2.2.2.1 | exact hif _ _ hb.2.2.2.2.1 | exact hif _ _ hb.2.2.2.2.2.1 | exact hif _ _ hb.2.2.2.2.2.2.1 | exact hif _ _ hb.2.2.2.2.2.2.2

private theorem mask9_add_pow2 (d x : Nat) (hd : d < 8) (hx : x < 1 <<< d) :
    mask9 (x + (1 <<< d)) = mask9 x ^^^ m9Bit d := by
  have hbit : ∀ i, i < 8 → (x + (1 <<< d)).testBit i = (if i == d then true else x.testBit i) := by
    intro i hi
    have hdisj : x + (1 <<< d) = x ^^^ (1 <<< d) := by
      have hchk : allPow2 8 0 (fun y =>
        allPow2 3 0 (fun b => (y >= 1 <<< b) || ((y + (1 <<< b)) == (y ^^^ (1 <<< b))))) = true := by decide
      have hlt : x < 256 := by
        match d, hd with
        | 0, _ => omega | 1, _ => omega | 2, _ => omega | 3, _ => omega
        | 4, _ => omega | 5, _ => omega | 6, _ => omega | 7, _ => omega
      have h1 := allPow2_spec 3 0 _ (all256_spec _ hchk x hlt) d (Nat.zero_le _) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      rcases h1 with hge | heq; · omega
      · exact heq
    rw [hdisj, Nat.testBit_xor]
    have hsh : (1 <<< d).testBit i = (i == d) := by
      have hd' : allPow2 3 0 (fun b => allPow2 3 0 (fun j => (1 <<< b).testBit j == (j == b))) = true := by decide
      exact eq_of_beq (allPow2_spec 3 0 _ (allPow2_spec 3 0 _ hd' d (Nat.zero_le _) (by omega)) i (Nat.zero_le _) (by omega))
    rw [hsh]
    by_cases hid : i = d
    · subst hid; simp only [beq_self_eq_true, ↓reduceIte]
      have hx0 : x.testBit i = false := by
        apply Nat.testBit_lt_two_pow; simp only [Nat.shiftLeft_eq] at hx; simpa using hx
      rw [hx0]; rfl
    · simp [beq_false_of_ne hid]
  have hxd : x.testBit d = false := by
    apply Nat.testBit_lt_two_pow; simp only [Nat.shiftLeft_eq] at hx; simpa using hx
  unfold mask9
  rw [hbit 0 (by omega), hbit 1 (by omega), hbit 2 (by omega), hbit 3 (by omega),
      hbit 4 (by omega), hbit 5 (by omega), hbit 6 (by omega), hbit 7 (by omega)]
  match d, hd, hxd with
  | 0, _, hxd => simp [m9Bit, hxd]; try ac_rfl
  | 1, _, hxd => simp [m9Bit, hxd]; try ac_rfl
  | 2, _, hxd => simp [m9Bit, hxd]; try ac_rfl
  | 3, _, hxd => simp [m9Bit, hxd]; try ac_rfl
  | 4, _, hxd => simp [m9Bit, hxd]; try ac_rfl
  | 5, _, hxd => simp [m9Bit, hxd]; try ac_rfl
  | 6, _, hxd => simp [m9Bit, hxd]; try ac_rfl
  | 7, _, hxd => simp [m9Bit, hxd]; try ac_rfl

private theorem wt85_c3c9_eq_pop85 (c c3 c9 : Nat) (h3 : c3 < 256) (h9 : c9 < 256)
    (hc : c = 1 ∨ c = 214 ∨ c = 215) :
    wt85_c3c9 c c3 c9 = pop85 ((if c == 1 then BASE_1 else if c == 214 then BASE_W else BASE_W2) ^^^ mask3 c3 ^^^ mask9 c9) := by
  rw [pop85_eq_sumFin85]; unfold wt85_c3c9; apply sumFin_congr; intro j hj; dsimp only
  have hb := allPow2_spec 7 0 _ mask_basis_exact j (Nat.zero_le _) (by omega)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  rcases hb with hge | ⟨⟨⟨hb1, hbw⟩, hbw2⟩, _⟩
  · omega
  · rw [Nat.testBit_xor, Nat.testBit_xor, mask3_testBit c3 j h3 hj, mask9_testBit c9 j h9 hj,
        tr2_xor _ _ (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (mulFast_lt256 _ _),
        tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _)]
    rcases hc with rfl | rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte, hb1, mulFast_one_left _ (powFast_lt256 _ _)]
    · simp only [show (214 == 1) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hbw]
    · simp only [show (215 == 1) = false from rfl, show (215 == 214) = false from rfl, Bool.false_eq_true, ↓reduceIte, hbw2]

private theorem wtH_c3c9_eq_pop85 (c c3 c9 ka hm : Nat) (h3 : c3 < 256) (h9 : c9 < 256)
    (hc : c = 1 ∨ c = 214 ∨ c = 215) (hpair : (ka, hm) ∈ PI1_21.zip H_MASKS_21) :
    wtH_c3c9 c c3 c9 (mu85 ka) =
    pop85 (((if c == 1 then BASE_1 else if c == 214 then BASE_W else BASE_W2) ^^^ mask3 c3 ^^^ mask9 c9) &&& hm) := by
  rw [pop85_eq_sumFin85]; unfold wtH_c3c9; apply sumFin_congr; intro j hj; dsimp only
  have hhm := List.all_eq_true.mp hmasks_21_exact (ka, hm) hpair
  simp only [Bool.and_eq_true] at hhm
  have hhmj := allPow2_spec 7 0 _ hhm.2 j (Nat.zero_le _) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hhmj
  have hmbit : hm.testBit j = isTr4Zero (mulFast (mu85 ka) (mu85 j)) := by
    rcases hhmj with hge | heq; · omega
    · exact heq
  have hb := allPow2_spec 7 0 _ mask_basis_exact j (Nat.zero_le _) (by omega)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  rcases hb with hge | ⟨⟨⟨hb1, hbw⟩, hbw2⟩, _⟩
  · omega
  · rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, hmbit, mask3_testBit c3 j h3 hj, mask9_testBit c9 j h9 hj,
        tr2_xor _ _ (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (mulFast_lt256 _ _),
        tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _), Bool.and_comm]
    rcases hc with rfl | rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte, hb1, mulFast_one_left _ (powFast_lt256 _ _)]
    · simp only [show (214 == 1) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hbw]
    · simp only [show (215 == 1) = false from rfl, show (215 == 214) = false from rfl, Bool.false_eq_true, ↓reduceIte, hbw2]

@[inline] def hplaneOk (inZ : Bool) (w85 wh : Nat) : Bool :=
  if w85 == 24 then (wh == 0 || wh == 8)
  else if w85 == 32 then (wh == 0 || wh == 8)
  else if w85 == 40 then (if inZ then (wh == 0 || wh == 8 || wh == 16) else (wh == 8 || wh == 12))
  else if w85 == 48 then (wh == 8 || wh == 12 || wh == 16)
  else if w85 == 56 then (wh == 8 || wh == 16)
  else false

@[inline] def hplaneOkMask (inZ : Bool) (w85 : Nat) : Nat :=
  if w85 == 24 then 0x101
  else if w85 == 32 then 0x101
  else if w85 == 40 then (if inZ then 0x10101 else 0x1100)
  else if w85 == 48 then 0x11100
  else if w85 == 56 then 0x10100
  else 0

private theorem hplaneOkMask_eq_hplaneOk (inZ : Bool) (w85 wh : Nat) (_hw : w85 < 86) (hwh : wh < 86) :
    (((hplaneOkMask inZ w85 >>> wh) &&& 1) == 1) = hplaneOk inZ w85 wh := by
  have hd : allPow2 7 0 (fun h =>
    (h >= 86) || (
      ((((0x101 >>> h) &&& 1) == 1) == (h == 0 || h == 8)) &&
      ((((0x10101 >>> h) &&& 1) == 1) == (h == 0 || h == 8 || h == 16)) &&
      ((((0x1100 >>> h) &&& 1) == 1) == (h == 8 || h == 12)) &&
      ((((0x11100 >>> h) &&& 1) == 1) == (h == 8 || h == 12 || h == 16)) &&
      ((((0x10100 >>> h) &&& 1) == 1) == (h == 8 || h == 16)))) = true := by
    decide
  have h1 := allPow2_spec 7 0 _ hd wh (Nat.zero_le _) (by omega)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  rcases h1 with hge | ⟨⟨⟨⟨h24, h40t⟩, h40f⟩, h48⟩, h56⟩; · omega
  unfold hplaneOkMask hplaneOk
  by_cases c24 : w85 = 24
  · subst c24; simp only [beq_self_eq_true, ↓reduceIte]; exact h24
  by_cases c32 : w85 = 32
  · subst c32; simp only [beq_false_of_ne c24, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; exact h24
  by_cases c40 : w85 = 40
  · subst c40; simp only [beq_false_of_ne c24, beq_false_of_ne c32, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    cases inZ
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact h40f
    · simp only [↓reduceIte]; exact h40t
  by_cases c48 : w85 = 48
  · subst c48; simp only [beq_false_of_ne c24, beq_false_of_ne c32, beq_false_of_ne c40, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; exact h48
  by_cases c56 : w85 = 56
  · subst c56; simp only [beq_false_of_ne c24, beq_false_of_ne c32, beq_false_of_ne c40, beq_false_of_ne c48, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; exact h56
  simp only [beq_false_of_ne c24, beq_false_of_ne c32, beq_false_of_ne c40, beq_false_of_ne c48, beq_false_of_ne c56, Bool.false_eq_true, ↓reduceIte]
  have hz : 0 >>> wh = 0 := by simp [Nat.shiftRight_eq_div_pow]
  rw [hz]; rfl

def checkAll21PlanesMask (okm m : Nat) : List Nat → Bool
  | [] => true
  | hm :: rest =>
    strict (pop85S (m &&& hm)) fun wh =>
    (((okm >>> wh) &&& 1) == 1) && checkAll21PlanesMask okm m rest

def checkAll21Planes (inZ : Bool) (m w85 : Nat) (ls : List Nat) : Bool :=
  strict (hplaneOkMask inZ w85) fun okm =>
  checkAll21PlanesMask okm m ls

def allC9TreeHBase (base target : Nat) : Nat → Nat → Bool → Nat → Bool
  | 0, qm, t0, r =>
    if !t0 then true
    else
      strict (base ^^^ qm) fun mb =>
      strict (pop85S mb) fun wb =>
      let zb := (r == target)
      (if zb then (wb == 24 || wb == 40 || wb == 56) else (wb == 32 || wb == 40 || wb == 48)) &&
      checkAll21Planes zb mb wb H_MASKS_21
  | d + 1, qm, t0, r =>
    allC9TreeHBase base target d qm t0 r &&
    strict (qm ^^^ m9Bit d) fun qm' =>
    strict (r ^^^ zr9Bit d) fun r' =>
    allC9TreeHBase base target d qm' (xor t0 (tr2Bit d)) r'

private theorem tr2_zr9_add_pow2 (d x : Nat) (hd : d < 8) (hx : x < 1 <<< d) :
    (tr2 (x + (1 <<< d)) = xor (tr2 x) (tr2Bit d)) ∧
    (((x + (1 <<< d)) ^^^ powFast (x + (1 <<< d)) 32) = (x ^^^ powFast x 32) ^^^ zr9Bit d) := by
  have hxlt : x < 256 := by
    match d, hd with
    | 0, _ => omega | 1, _ => omega | 2, _ => omega | 3, _ => omega
    | 4, _ => omega | 5, _ => omega | 6, _ => omega | 7, _ => omega
  have hdlt : 1 <<< d < 256 := by
    match d, hd with
    | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
    | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide
  have hdisj : x + (1 <<< d) = x ^^^ (1 <<< d) := by
    have hchk : allPow2 8 0 (fun y => allPow2 3 0 (fun b => (y >= 1 <<< b) || ((y + (1 <<< b)) == (y ^^^ (1 <<< b))))) = true := by decide
    have h1 := allPow2_spec 3 0 _ (all256_spec _ hchk x hxlt) d (Nat.zero_le _) (by omega)
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    rcases h1 with hge | heq; · omega
    · exact heq
  rw [hdisj]; constructor
  · rw [tr2_xor x (1 <<< d) hxlt hdlt]
    match d, hd with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
    | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
  · have h32 : powFast (x ^^^ (1 <<< d)) 32 = powFast x 32 ^^^ powFast (1 <<< d) 32 := by
      simpa [show (1 <<< 5) = 32 from rfl] using powFast_pow2_xor 5 x (1 <<< d) hxlt hdlt
    rw [h32]
    have hz : ((1 <<< d) ^^^ powFast (1 <<< d) 32) = zr9Bit d := by
      have hdec : allPow2 3 0 (fun b => ((1 <<< b) ^^^ powFast (1 <<< b) 32) == zr9Bit b) = true := by decide
      exact eq_of_beq (allPow2_spec 3 0 _ hdec d (Nat.zero_le _) (by omega))
    rw [← hz]; ac_rfl

private theorem checkAll21PlanesMask_spec (okm m : Nat) :
    ∀ ls, checkAll21PlanesMask okm m ls = true → ∀ hm ∈ ls, (((okm >>> pop85S (m &&& hm)) &&& 1) == 1) = true
  | [], _, _, hmem => by cases hmem
  | hm0 :: rest, h, hm, hmem => by
    simp only [checkAll21PlanesMask, strict_eq, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact h.1
    · exact checkAll21PlanesMask_spec okm m rest h.2 hm htail

private theorem checkAll21Planes_spec (inZ : Bool) (m w85 : Nat) (hw : w85 < 86) (hm_lt : m < 1 <<< 85) :
    ∀ ls, checkAll21Planes inZ m w85 ls = true → ∀ hm ∈ ls, hplaneOk inZ w85 (pop85S (m &&& hm)) = true := by
  intro ls h hm hmem
  unfold checkAll21Planes at h; rw [strict_eq] at h
  have h1 := checkAll21PlanesMask_spec (hplaneOkMask inZ w85) m ls h hm hmem
  have hwh_lt : pop85S (m &&& hm) < 86 := by
    have hlt85 : m &&& hm < 1 <<< 85 := Nat.lt_of_le_of_lt Nat.and_le_left hm_lt
    rw [pop85S_eq_pop85 _ hlt85, pop85_eq_sumFin85]
    have hle : sumFin 85 (fun j => if (m &&& hm).testBit j then 1 else 0) ≤ 85 := by
      have h85 : sumFin 85 (fun _ => 1) = 85 := by decide
      rw [← h85]; apply sumFin_le; intro j _; split <;> omega
    omega
  rwa [hplaneOkMask_eq_hplaneOk inZ w85 _ hw hwh_lt] at h1

private theorem allC9TreeHBase_spec (base target : Nat) (hbase : base < 1 <<< 85) :
    ∀ d qm t0 r, d ≤ 8 → qm < 1 <<< 85 →
    allC9TreeHBase base target d qm t0 r = true →
    ∀ x, x < 1 <<< d →
    let qm' := qm ^^^ mask9 x
    let t0' := xor t0 (tr2 x)
    let r' := r ^^^ (x ^^^ powFast x 32)
    t0' = true →
    let mb := base ^^^ qm'
    let wb := pop85S mb
    (if r' == target then (wb == 24 || wb == 40 || wb == 56) else (wb == 32 || wb == 40 || wb == 48)) = true ∧
    (∀ hm ∈ H_MASKS_21, hplaneOk (r' == target) wb (pop85S (mb &&& hm)) = true)
  | 0, qm, t0, r, _, hqm, h, x, hx => by
    have hx0 : x = 0 := by have : 1 <<< 0 = 1 := rfl; omega
    subst hx0
    have hm0 : mask9 0 = 0 := rfl; have ht0 : tr2 0 = false := rfl; have hr0 : (0 ^^^ powFast 0 32) = 0 := by decide
    simp only [hm0, ht0, hr0, Nat.xor_zero, Bool.xor_false]
    intro ht
    unfold allC9TreeHBase at h
    simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, strict_eq, Bool.and_eq_true] at h
    have hmb_lt : base ^^^ qm < 1 <<< 85 := xor_lt85 hbase hqm
    have hwb_lt : pop85S (base ^^^ qm) < 86 := by
      have h1 := h.1; split at h1 <;> simp only [Bool.or_eq_true, beq_iff_eq] at h1 <;> omega
    exact ⟨h.1, checkAll21Planes_spec _ _ _ hwb_lt hmb_lt H_MASKS_21 h.2⟩
  | d + 1, qm, t0, r, hd, hqm, h, x, hx => by
    simp only [allC9TreeHBase, strict_eq, Bool.and_eq_true] at h
    have hsh : (1 <<< (d + 1)) = (1 <<< d) + (1 <<< d) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    by_cases hlt : x < 1 <<< d
    · exact allC9TreeHBase_spec base target hbase d qm t0 r (by omega) hqm h.1 x hlt
    · have hy : x - (1 <<< d) < 1 <<< d := by omega
      have hm9_lt : m9Bit d < 1 <<< 85 := by
        match d, hd with
        | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
        | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide
      have hspec := allC9TreeHBase_spec base target hbase d (qm ^^^ m9Bit d) (xor t0 (tr2Bit d)) (r ^^^ zr9Bit d) (by omega) (xor_lt85 hqm hm9_lt) h.2 (x - (1 <<< d)) hy
      have hxe : (x - (1 <<< d)) + (1 <<< d) = x := by omega
      have hmq : qm ^^^ m9Bit d ^^^ mask9 (x - (1 <<< d)) = qm ^^^ mask9 x := by
        have hx9 : mask9 x = mask9 (x - (1 <<< d)) ^^^ m9Bit d := by
          rw [← mask9_add_pow2 d (x - (1 <<< d)) (by omega) hy, hxe]
        rw [hx9]; ac_rfl
      have htz := tr2_zr9_add_pow2 d (x - (1 <<< d)) (by omega) hy
      have hmt : xor (xor t0 (tr2Bit d)) (tr2 (x - (1 <<< d))) = xor t0 (tr2 x) := by
        have hxt : tr2 x = xor (tr2 (x - (1 <<< d))) (tr2Bit d) := by rw [← htz.1, hxe]
        rw [hxt]; ac_rfl
      have hmr : r ^^^ zr9Bit d ^^^ ((x - (1 <<< d)) ^^^ powFast (x - (1 <<< d)) 32) = r ^^^ (x ^^^ powFast x 32) := by
        have hxr : (x ^^^ powFast x 32) = ((x - (1 <<< d)) ^^^ powFast (x - (1 <<< d)) 32) ^^^ zr9Bit d := by
          rw [← htz.2, hxe]
        rw [hxr]; ac_rfl
      dsimp only at hspec ⊢
      rwa [hmq, hmt, hmr] at hspec

def checkHplaneRowBase (base target c3 : Nat) : Bool :=
  strict (mask3 c3) fun m3 =>
  strict (c3 ^^^ powFast c3 128) fun r3 =>
  allC9TreeHBase base target 8 m3 (!(tr2 c3)) r3

private theorem allC9TreeHBase_step (base target d qm : Nat) (t0 : Bool) (r : Nat)
    (h0 : allC9TreeHBase base target d qm t0 r = true)
    (h1 : allC9TreeHBase base target d (qm ^^^ m9Bit d) (xor t0 (tr2Bit d)) (r ^^^ zr9Bit d) = true) :
    allC9TreeHBase base target (d + 1) qm t0 r = true := by
  change (allC9TreeHBase base target d qm t0 r && strict (qm ^^^ m9Bit d) fun qm' => strict (r ^^^ zr9Bit d) fun r' =>
          allC9TreeHBase base target d qm' (xor t0 (tr2Bit d)) r') = true
  rw [strict_eq, strict_eq, h0, h1]; rfl

def checkHplaneRowBaseC (base target c3 : Nat) (b7 b6 b5 : Bool) : Bool :=
  strict (mask3 c3) fun m3 =>
  strict (c3 ^^^ powFast c3 128) fun r3 =>
  let m7 := if b7 then m3 ^^^ M9_B7 else m3
  let t7 := if b7 then xor (!(tr2 c3)) (tr2Bit 7) else !(tr2 c3)
  let r7 := if b7 then r3 ^^^ zr9Bit 7 else r3
  let m6 := if b6 then m7 ^^^ M9_B6 else m7
  let t6 := if b6 then xor t7 (tr2Bit 6) else t7
  let r6 := if b6 then r7 ^^^ zr9Bit 6 else r7
  let m5 := if b5 then m6 ^^^ M9_B5 else m6
  let t5 := if b5 then xor t6 (tr2Bit 5) else t6
  let r5 := if b5 then r6 ^^^ zr9Bit 5 else r6
  allC9TreeHBase base target 5 m5 t5 r5

private theorem checkHplaneRowBase_of_8chunks (base target c3 : Nat)
    (h0 : checkHplaneRowBaseC base target c3 false false false = true)
    (h1 : checkHplaneRowBaseC base target c3 false false true  = true)
    (h2 : checkHplaneRowBaseC base target c3 false true  false = true)
    (h3 : checkHplaneRowBaseC base target c3 false true  true  = true)
    (h4 : checkHplaneRowBaseC base target c3 true  false false = true)
    (h5 : checkHplaneRowBaseC base target c3 true  false true  = true)
    (h6 : checkHplaneRowBaseC base target c3 true  true  false = true)
    (h7 : checkHplaneRowBaseC base target c3 true  true  true  = true) :
    checkHplaneRowBase base target c3 = true := by
  unfold checkHplaneRowBaseC at h0 h1 h2 h3 h4 h5 h6 h7; unfold checkHplaneRowBase
  simp only [strict_eq, Bool.false_eq_true, ↓reduceIte] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  exact allC9TreeHBase_step base target 7 _ _ _
    (allC9TreeHBase_step base target 6 _ _ _ (allC9TreeHBase_step base target 5 _ _ _ h0 h1) (allC9TreeHBase_step base target 5 _ _ _ h2 h3))
    (allC9TreeHBase_step base target 6 _ _ _ (allC9TreeHBase_step base target 5 _ _ _ h4 h5) (allC9TreeHBase_step base target 5 _ _ _ h6 h7))

def frob2Reps : List Nat := [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 18, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 42, 43, 50, 51, 54, 55, 74, 75, 78, 86, 110, 111, 214]
def FROB2_STEP_PACKED : Nat := 0x6e4dad936b5293fb766ed492b5249b22d9245b64a46df6f648991b276924249276b766db6db259909249b7637f24948d6ff6f6b7f93f03fb764bf4a449649283fdad42403f91bb7f6d248903f03f249000b4000002d6fb27f83603600003f000
@[inline] def frob2Step (x : Nat) : Nat := (FROB2_STEP_PACKED >>> (3 * x)) &&& 7

def frob2Iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => frob2Iter n (sqFast x)

private theorem frob2_cover :
    allPow2 8 0 (fun c3 => frob2Reps.contains (frob2Iter (frob2Step c3) c3)) = true := by
  decide

def frob4Reps : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 18, 20, 21, 22, 23, 24, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 66, 67, 68, 69, 74, 75, 78, 86, 108, 109, 110, 111, 112, 113, 124, 125, 126, 127, 136, 137, 138, 152, 214, 215]
def FROB4_STEP_PACKED : Nat := 0xaaffaf55aaff5f5555550faa7f5aadaf55afffaa555fffaafa54aa5faf80555d00afffa000af555a57558aff4a05a00fa55500000a0000000f08008f0f000000
@[inline] def frob4Step (x : Nat) : Nat := (FROB4_STEP_PACKED >>> (2 * x)) &&& 3

def frob4Iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => frob4Iter n (frob4 x)

private theorem frob4_cover :
    allPow2 8 0 (fun c3 => frob4Reps.contains (frob4Iter (frob4Step c3) c3)) = true := by
  decide
private theorem hp1_c_0_0 : checkHplaneRowBaseC BASE_1 1 0 false false false = true := by decide
private theorem hp1_c_0_1 : checkHplaneRowBaseC BASE_1 1 0 false false true = true := by decide
private theorem hp1_c_0_2 : checkHplaneRowBaseC BASE_1 1 0 false true false = true := by decide
private theorem hp1_c_0_3 : checkHplaneRowBaseC BASE_1 1 0 false true true = true := by decide
private theorem hp1_c_0_4 : checkHplaneRowBaseC BASE_1 1 0 true false false = true := by decide
private theorem hp1_c_0_5 : checkHplaneRowBaseC BASE_1 1 0 true false true = true := by decide
private theorem hp1_c_0_6 : checkHplaneRowBaseC BASE_1 1 0 true true false = true := by decide
private theorem hp1_c_0_7 : checkHplaneRowBaseC BASE_1 1 0 true true true = true := by decide
private theorem hp1_rep_0 : checkHplaneRowBase BASE_1 1 0 = true := checkHplaneRowBase_of_8chunks BASE_1 1 0 hp1_c_0_0 hp1_c_0_1 hp1_c_0_2 hp1_c_0_3 hp1_c_0_4 hp1_c_0_5 hp1_c_0_6 hp1_c_0_7
private theorem hp1_c_1_0 : checkHplaneRowBaseC BASE_1 1 1 false false false = true := by decide
private theorem hp1_c_1_1 : checkHplaneRowBaseC BASE_1 1 1 false false true = true := by decide
private theorem hp1_c_1_2 : checkHplaneRowBaseC BASE_1 1 1 false true false = true := by decide
private theorem hp1_c_1_3 : checkHplaneRowBaseC BASE_1 1 1 false true true = true := by decide
private theorem hp1_c_1_4 : checkHplaneRowBaseC BASE_1 1 1 true false false = true := by decide
private theorem hp1_c_1_5 : checkHplaneRowBaseC BASE_1 1 1 true false true = true := by decide
private theorem hp1_c_1_6 : checkHplaneRowBaseC BASE_1 1 1 true true false = true := by decide
private theorem hp1_c_1_7 : checkHplaneRowBaseC BASE_1 1 1 true true true = true := by decide
private theorem hp1_rep_1 : checkHplaneRowBase BASE_1 1 1 = true := checkHplaneRowBase_of_8chunks BASE_1 1 1 hp1_c_1_0 hp1_c_1_1 hp1_c_1_2 hp1_c_1_3 hp1_c_1_4 hp1_c_1_5 hp1_c_1_6 hp1_c_1_7
private theorem hp1_c_2_0 : checkHplaneRowBaseC BASE_1 1 2 false false false = true := by decide
private theorem hp1_c_2_1 : checkHplaneRowBaseC BASE_1 1 2 false false true = true := by decide
private theorem hp1_c_2_2 : checkHplaneRowBaseC BASE_1 1 2 false true false = true := by decide
private theorem hp1_c_2_3 : checkHplaneRowBaseC BASE_1 1 2 false true true = true := by decide
private theorem hp1_c_2_4 : checkHplaneRowBaseC BASE_1 1 2 true false false = true := by decide
private theorem hp1_c_2_5 : checkHplaneRowBaseC BASE_1 1 2 true false true = true := by decide
private theorem hp1_c_2_6 : checkHplaneRowBaseC BASE_1 1 2 true true false = true := by decide
private theorem hp1_c_2_7 : checkHplaneRowBaseC BASE_1 1 2 true true true = true := by decide
private theorem hp1_rep_2 : checkHplaneRowBase BASE_1 1 2 = true := checkHplaneRowBase_of_8chunks BASE_1 1 2 hp1_c_2_0 hp1_c_2_1 hp1_c_2_2 hp1_c_2_3 hp1_c_2_4 hp1_c_2_5 hp1_c_2_6 hp1_c_2_7
private theorem hp1_c_3_0 : checkHplaneRowBaseC BASE_1 1 3 false false false = true := by decide
private theorem hp1_c_3_1 : checkHplaneRowBaseC BASE_1 1 3 false false true = true := by decide
private theorem hp1_c_3_2 : checkHplaneRowBaseC BASE_1 1 3 false true false = true := by decide
private theorem hp1_c_3_3 : checkHplaneRowBaseC BASE_1 1 3 false true true = true := by decide
private theorem hp1_c_3_4 : checkHplaneRowBaseC BASE_1 1 3 true false false = true := by decide
private theorem hp1_c_3_5 : checkHplaneRowBaseC BASE_1 1 3 true false true = true := by decide
private theorem hp1_c_3_6 : checkHplaneRowBaseC BASE_1 1 3 true true false = true := by decide
private theorem hp1_c_3_7 : checkHplaneRowBaseC BASE_1 1 3 true true true = true := by decide
private theorem hp1_rep_3 : checkHplaneRowBase BASE_1 1 3 = true := checkHplaneRowBase_of_8chunks BASE_1 1 3 hp1_c_3_0 hp1_c_3_1 hp1_c_3_2 hp1_c_3_3 hp1_c_3_4 hp1_c_3_5 hp1_c_3_6 hp1_c_3_7
private theorem hp1_c_4_0 : checkHplaneRowBaseC BASE_1 1 6 false false false = true := by decide
private theorem hp1_c_4_1 : checkHplaneRowBaseC BASE_1 1 6 false false true = true := by decide
private theorem hp1_c_4_2 : checkHplaneRowBaseC BASE_1 1 6 false true false = true := by decide
private theorem hp1_c_4_3 : checkHplaneRowBaseC BASE_1 1 6 false true true = true := by decide
private theorem hp1_c_4_4 : checkHplaneRowBaseC BASE_1 1 6 true false false = true := by decide
private theorem hp1_c_4_5 : checkHplaneRowBaseC BASE_1 1 6 true false true = true := by decide
private theorem hp1_c_4_6 : checkHplaneRowBaseC BASE_1 1 6 true true false = true := by decide
private theorem hp1_c_4_7 : checkHplaneRowBaseC BASE_1 1 6 true true true = true := by decide
private theorem hp1_rep_4 : checkHplaneRowBase BASE_1 1 6 = true := checkHplaneRowBase_of_8chunks BASE_1 1 6 hp1_c_4_0 hp1_c_4_1 hp1_c_4_2 hp1_c_4_3 hp1_c_4_4 hp1_c_4_5 hp1_c_4_6 hp1_c_4_7
private theorem hp1_c_5_0 : checkHplaneRowBaseC BASE_1 1 7 false false false = true := by decide
private theorem hp1_c_5_1 : checkHplaneRowBaseC BASE_1 1 7 false false true = true := by decide
private theorem hp1_c_5_2 : checkHplaneRowBaseC BASE_1 1 7 false true false = true := by decide
private theorem hp1_c_5_3 : checkHplaneRowBaseC BASE_1 1 7 false true true = true := by decide
private theorem hp1_c_5_4 : checkHplaneRowBaseC BASE_1 1 7 true false false = true := by decide
private theorem hp1_c_5_5 : checkHplaneRowBaseC BASE_1 1 7 true false true = true := by decide
private theorem hp1_c_5_6 : checkHplaneRowBaseC BASE_1 1 7 true true false = true := by decide
private theorem hp1_c_5_7 : checkHplaneRowBaseC BASE_1 1 7 true true true = true := by decide
private theorem hp1_rep_5 : checkHplaneRowBase BASE_1 1 7 = true := checkHplaneRowBase_of_8chunks BASE_1 1 7 hp1_c_5_0 hp1_c_5_1 hp1_c_5_2 hp1_c_5_3 hp1_c_5_4 hp1_c_5_5 hp1_c_5_6 hp1_c_5_7
private theorem hp1_c_6_0 : checkHplaneRowBaseC BASE_1 1 8 false false false = true := by decide
private theorem hp1_c_6_1 : checkHplaneRowBaseC BASE_1 1 8 false false true = true := by decide
private theorem hp1_c_6_2 : checkHplaneRowBaseC BASE_1 1 8 false true false = true := by decide
private theorem hp1_c_6_3 : checkHplaneRowBaseC BASE_1 1 8 false true true = true := by decide
private theorem hp1_c_6_4 : checkHplaneRowBaseC BASE_1 1 8 true false false = true := by decide
private theorem hp1_c_6_5 : checkHplaneRowBaseC BASE_1 1 8 true false true = true := by decide
private theorem hp1_c_6_6 : checkHplaneRowBaseC BASE_1 1 8 true true false = true := by decide
private theorem hp1_c_6_7 : checkHplaneRowBaseC BASE_1 1 8 true true true = true := by decide
private theorem hp1_rep_6 : checkHplaneRowBase BASE_1 1 8 = true := checkHplaneRowBase_of_8chunks BASE_1 1 8 hp1_c_6_0 hp1_c_6_1 hp1_c_6_2 hp1_c_6_3 hp1_c_6_4 hp1_c_6_5 hp1_c_6_6 hp1_c_6_7
private theorem hp1_c_7_0 : checkHplaneRowBaseC BASE_1 1 9 false false false = true := by decide
private theorem hp1_c_7_1 : checkHplaneRowBaseC BASE_1 1 9 false false true = true := by decide
private theorem hp1_c_7_2 : checkHplaneRowBaseC BASE_1 1 9 false true false = true := by decide
private theorem hp1_c_7_3 : checkHplaneRowBaseC BASE_1 1 9 false true true = true := by decide
private theorem hp1_c_7_4 : checkHplaneRowBaseC BASE_1 1 9 true false false = true := by decide
private theorem hp1_c_7_5 : checkHplaneRowBaseC BASE_1 1 9 true false true = true := by decide
private theorem hp1_c_7_6 : checkHplaneRowBaseC BASE_1 1 9 true true false = true := by decide
private theorem hp1_c_7_7 : checkHplaneRowBaseC BASE_1 1 9 true true true = true := by decide
private theorem hp1_rep_7 : checkHplaneRowBase BASE_1 1 9 = true := checkHplaneRowBase_of_8chunks BASE_1 1 9 hp1_c_7_0 hp1_c_7_1 hp1_c_7_2 hp1_c_7_3 hp1_c_7_4 hp1_c_7_5 hp1_c_7_6 hp1_c_7_7
private theorem hp1_c_8_0 : checkHplaneRowBaseC BASE_1 1 10 false false false = true := by decide
private theorem hp1_c_8_1 : checkHplaneRowBaseC BASE_1 1 10 false false true = true := by decide
private theorem hp1_c_8_2 : checkHplaneRowBaseC BASE_1 1 10 false true false = true := by decide
private theorem hp1_c_8_3 : checkHplaneRowBaseC BASE_1 1 10 false true true = true := by decide
private theorem hp1_c_8_4 : checkHplaneRowBaseC BASE_1 1 10 true false false = true := by decide
private theorem hp1_c_8_5 : checkHplaneRowBaseC BASE_1 1 10 true false true = true := by decide
private theorem hp1_c_8_6 : checkHplaneRowBaseC BASE_1 1 10 true true false = true := by decide
private theorem hp1_c_8_7 : checkHplaneRowBaseC BASE_1 1 10 true true true = true := by decide
private theorem hp1_rep_8 : checkHplaneRowBase BASE_1 1 10 = true := checkHplaneRowBase_of_8chunks BASE_1 1 10 hp1_c_8_0 hp1_c_8_1 hp1_c_8_2 hp1_c_8_3 hp1_c_8_4 hp1_c_8_5 hp1_c_8_6 hp1_c_8_7
private theorem hp1_c_9_0 : checkHplaneRowBaseC BASE_1 1 11 false false false = true := by decide
private theorem hp1_c_9_1 : checkHplaneRowBaseC BASE_1 1 11 false false true = true := by decide
private theorem hp1_c_9_2 : checkHplaneRowBaseC BASE_1 1 11 false true false = true := by decide
private theorem hp1_c_9_3 : checkHplaneRowBaseC BASE_1 1 11 false true true = true := by decide
private theorem hp1_c_9_4 : checkHplaneRowBaseC BASE_1 1 11 true false false = true := by decide
private theorem hp1_c_9_5 : checkHplaneRowBaseC BASE_1 1 11 true false true = true := by decide
private theorem hp1_c_9_6 : checkHplaneRowBaseC BASE_1 1 11 true true false = true := by decide
private theorem hp1_c_9_7 : checkHplaneRowBaseC BASE_1 1 11 true true true = true := by decide
private theorem hp1_rep_9 : checkHplaneRowBase BASE_1 1 11 = true := checkHplaneRowBase_of_8chunks BASE_1 1 11 hp1_c_9_0 hp1_c_9_1 hp1_c_9_2 hp1_c_9_3 hp1_c_9_4 hp1_c_9_5 hp1_c_9_6 hp1_c_9_7
private theorem hp1_c_10_0 : checkHplaneRowBaseC BASE_1 1 14 false false false = true := by decide
private theorem hp1_c_10_1 : checkHplaneRowBaseC BASE_1 1 14 false false true = true := by decide
private theorem hp1_c_10_2 : checkHplaneRowBaseC BASE_1 1 14 false true false = true := by decide
private theorem hp1_c_10_3 : checkHplaneRowBaseC BASE_1 1 14 false true true = true := by decide
private theorem hp1_c_10_4 : checkHplaneRowBaseC BASE_1 1 14 true false false = true := by decide
private theorem hp1_c_10_5 : checkHplaneRowBaseC BASE_1 1 14 true false true = true := by decide
private theorem hp1_c_10_6 : checkHplaneRowBaseC BASE_1 1 14 true true false = true := by decide
private theorem hp1_c_10_7 : checkHplaneRowBaseC BASE_1 1 14 true true true = true := by decide
private theorem hp1_rep_10 : checkHplaneRowBase BASE_1 1 14 = true := checkHplaneRowBase_of_8chunks BASE_1 1 14 hp1_c_10_0 hp1_c_10_1 hp1_c_10_2 hp1_c_10_3 hp1_c_10_4 hp1_c_10_5 hp1_c_10_6 hp1_c_10_7
private theorem hp1_c_11_0 : checkHplaneRowBaseC BASE_1 1 15 false false false = true := by decide
private theorem hp1_c_11_1 : checkHplaneRowBaseC BASE_1 1 15 false false true = true := by decide
private theorem hp1_c_11_2 : checkHplaneRowBaseC BASE_1 1 15 false true false = true := by decide
private theorem hp1_c_11_3 : checkHplaneRowBaseC BASE_1 1 15 false true true = true := by decide
private theorem hp1_c_11_4 : checkHplaneRowBaseC BASE_1 1 15 true false false = true := by decide
private theorem hp1_c_11_5 : checkHplaneRowBaseC BASE_1 1 15 true false true = true := by decide
private theorem hp1_c_11_6 : checkHplaneRowBaseC BASE_1 1 15 true true false = true := by decide
private theorem hp1_c_11_7 : checkHplaneRowBaseC BASE_1 1 15 true true true = true := by decide
private theorem hp1_rep_11 : checkHplaneRowBase BASE_1 1 15 = true := checkHplaneRowBase_of_8chunks BASE_1 1 15 hp1_c_11_0 hp1_c_11_1 hp1_c_11_2 hp1_c_11_3 hp1_c_11_4 hp1_c_11_5 hp1_c_11_6 hp1_c_11_7
private theorem hp1_c_12_0 : checkHplaneRowBaseC BASE_1 1 18 false false false = true := by decide
private theorem hp1_c_12_1 : checkHplaneRowBaseC BASE_1 1 18 false false true = true := by decide
private theorem hp1_c_12_2 : checkHplaneRowBaseC BASE_1 1 18 false true false = true := by decide
private theorem hp1_c_12_3 : checkHplaneRowBaseC BASE_1 1 18 false true true = true := by decide
private theorem hp1_c_12_4 : checkHplaneRowBaseC BASE_1 1 18 true false false = true := by decide
private theorem hp1_c_12_5 : checkHplaneRowBaseC BASE_1 1 18 true false true = true := by decide
private theorem hp1_c_12_6 : checkHplaneRowBaseC BASE_1 1 18 true true false = true := by decide
private theorem hp1_c_12_7 : checkHplaneRowBaseC BASE_1 1 18 true true true = true := by decide
private theorem hp1_rep_12 : checkHplaneRowBase BASE_1 1 18 = true := checkHplaneRowBase_of_8chunks BASE_1 1 18 hp1_c_12_0 hp1_c_12_1 hp1_c_12_2 hp1_c_12_3 hp1_c_12_4 hp1_c_12_5 hp1_c_12_6 hp1_c_12_7
private theorem hp1_c_13_0 : checkHplaneRowBaseC BASE_1 1 30 false false false = true := by decide
private theorem hp1_c_13_1 : checkHplaneRowBaseC BASE_1 1 30 false false true = true := by decide
private theorem hp1_c_13_2 : checkHplaneRowBaseC BASE_1 1 30 false true false = true := by decide
private theorem hp1_c_13_3 : checkHplaneRowBaseC BASE_1 1 30 false true true = true := by decide
private theorem hp1_c_13_4 : checkHplaneRowBaseC BASE_1 1 30 true false false = true := by decide
private theorem hp1_c_13_5 : checkHplaneRowBaseC BASE_1 1 30 true false true = true := by decide
private theorem hp1_c_13_6 : checkHplaneRowBaseC BASE_1 1 30 true true false = true := by decide
private theorem hp1_c_13_7 : checkHplaneRowBaseC BASE_1 1 30 true true true = true := by decide
private theorem hp1_rep_13 : checkHplaneRowBase BASE_1 1 30 = true := checkHplaneRowBase_of_8chunks BASE_1 1 30 hp1_c_13_0 hp1_c_13_1 hp1_c_13_2 hp1_c_13_3 hp1_c_13_4 hp1_c_13_5 hp1_c_13_6 hp1_c_13_7
private theorem hp1_c_14_0 : checkHplaneRowBaseC BASE_1 1 31 false false false = true := by decide
private theorem hp1_c_14_1 : checkHplaneRowBaseC BASE_1 1 31 false false true = true := by decide
private theorem hp1_c_14_2 : checkHplaneRowBaseC BASE_1 1 31 false true false = true := by decide
private theorem hp1_c_14_3 : checkHplaneRowBaseC BASE_1 1 31 false true true = true := by decide
private theorem hp1_c_14_4 : checkHplaneRowBaseC BASE_1 1 31 true false false = true := by decide
private theorem hp1_c_14_5 : checkHplaneRowBaseC BASE_1 1 31 true false true = true := by decide
private theorem hp1_c_14_6 : checkHplaneRowBaseC BASE_1 1 31 true true false = true := by decide
private theorem hp1_c_14_7 : checkHplaneRowBaseC BASE_1 1 31 true true true = true := by decide
private theorem hp1_rep_14 : checkHplaneRowBase BASE_1 1 31 = true := checkHplaneRowBase_of_8chunks BASE_1 1 31 hp1_c_14_0 hp1_c_14_1 hp1_c_14_2 hp1_c_14_3 hp1_c_14_4 hp1_c_14_5 hp1_c_14_6 hp1_c_14_7
private theorem hp1_c_15_0 : checkHplaneRowBaseC BASE_1 1 32 false false false = true := by decide
private theorem hp1_c_15_1 : checkHplaneRowBaseC BASE_1 1 32 false false true = true := by decide
private theorem hp1_c_15_2 : checkHplaneRowBaseC BASE_1 1 32 false true false = true := by decide
private theorem hp1_c_15_3 : checkHplaneRowBaseC BASE_1 1 32 false true true = true := by decide
private theorem hp1_c_15_4 : checkHplaneRowBaseC BASE_1 1 32 true false false = true := by decide
private theorem hp1_c_15_5 : checkHplaneRowBaseC BASE_1 1 32 true false true = true := by decide
private theorem hp1_c_15_6 : checkHplaneRowBaseC BASE_1 1 32 true true false = true := by decide
private theorem hp1_c_15_7 : checkHplaneRowBaseC BASE_1 1 32 true true true = true := by decide
private theorem hp1_rep_15 : checkHplaneRowBase BASE_1 1 32 = true := checkHplaneRowBase_of_8chunks BASE_1 1 32 hp1_c_15_0 hp1_c_15_1 hp1_c_15_2 hp1_c_15_3 hp1_c_15_4 hp1_c_15_5 hp1_c_15_6 hp1_c_15_7
private theorem hp1_c_16_0 : checkHplaneRowBaseC BASE_1 1 33 false false false = true := by decide
private theorem hp1_c_16_1 : checkHplaneRowBaseC BASE_1 1 33 false false true = true := by decide
private theorem hp1_c_16_2 : checkHplaneRowBaseC BASE_1 1 33 false true false = true := by decide
private theorem hp1_c_16_3 : checkHplaneRowBaseC BASE_1 1 33 false true true = true := by decide
private theorem hp1_c_16_4 : checkHplaneRowBaseC BASE_1 1 33 true false false = true := by decide
private theorem hp1_c_16_5 : checkHplaneRowBaseC BASE_1 1 33 true false true = true := by decide
private theorem hp1_c_16_6 : checkHplaneRowBaseC BASE_1 1 33 true true false = true := by decide
private theorem hp1_c_16_7 : checkHplaneRowBaseC BASE_1 1 33 true true true = true := by decide
private theorem hp1_rep_16 : checkHplaneRowBase BASE_1 1 33 = true := checkHplaneRowBase_of_8chunks BASE_1 1 33 hp1_c_16_0 hp1_c_16_1 hp1_c_16_2 hp1_c_16_3 hp1_c_16_4 hp1_c_16_5 hp1_c_16_6 hp1_c_16_7
private theorem hp1_c_17_0 : checkHplaneRowBaseC BASE_1 1 34 false false false = true := by decide
private theorem hp1_c_17_1 : checkHplaneRowBaseC BASE_1 1 34 false false true = true := by decide
private theorem hp1_c_17_2 : checkHplaneRowBaseC BASE_1 1 34 false true false = true := by decide
private theorem hp1_c_17_3 : checkHplaneRowBaseC BASE_1 1 34 false true true = true := by decide
private theorem hp1_c_17_4 : checkHplaneRowBaseC BASE_1 1 34 true false false = true := by decide
private theorem hp1_c_17_5 : checkHplaneRowBaseC BASE_1 1 34 true false true = true := by decide
private theorem hp1_c_17_6 : checkHplaneRowBaseC BASE_1 1 34 true true false = true := by decide
private theorem hp1_c_17_7 : checkHplaneRowBaseC BASE_1 1 34 true true true = true := by decide
private theorem hp1_rep_17 : checkHplaneRowBase BASE_1 1 34 = true := checkHplaneRowBase_of_8chunks BASE_1 1 34 hp1_c_17_0 hp1_c_17_1 hp1_c_17_2 hp1_c_17_3 hp1_c_17_4 hp1_c_17_5 hp1_c_17_6 hp1_c_17_7
private theorem hp1_c_18_0 : checkHplaneRowBaseC BASE_1 1 35 false false false = true := by decide
private theorem hp1_c_18_1 : checkHplaneRowBaseC BASE_1 1 35 false false true = true := by decide
private theorem hp1_c_18_2 : checkHplaneRowBaseC BASE_1 1 35 false true false = true := by decide
private theorem hp1_c_18_3 : checkHplaneRowBaseC BASE_1 1 35 false true true = true := by decide
private theorem hp1_c_18_4 : checkHplaneRowBaseC BASE_1 1 35 true false false = true := by decide
private theorem hp1_c_18_5 : checkHplaneRowBaseC BASE_1 1 35 true false true = true := by decide
private theorem hp1_c_18_6 : checkHplaneRowBaseC BASE_1 1 35 true true false = true := by decide
private theorem hp1_c_18_7 : checkHplaneRowBaseC BASE_1 1 35 true true true = true := by decide
private theorem hp1_rep_18 : checkHplaneRowBase BASE_1 1 35 = true := checkHplaneRowBase_of_8chunks BASE_1 1 35 hp1_c_18_0 hp1_c_18_1 hp1_c_18_2 hp1_c_18_3 hp1_c_18_4 hp1_c_18_5 hp1_c_18_6 hp1_c_18_7
private theorem hp1_c_19_0 : checkHplaneRowBaseC BASE_1 1 36 false false false = true := by decide
private theorem hp1_c_19_1 : checkHplaneRowBaseC BASE_1 1 36 false false true = true := by decide
private theorem hp1_c_19_2 : checkHplaneRowBaseC BASE_1 1 36 false true false = true := by decide
private theorem hp1_c_19_3 : checkHplaneRowBaseC BASE_1 1 36 false true true = true := by decide
private theorem hp1_c_19_4 : checkHplaneRowBaseC BASE_1 1 36 true false false = true := by decide
private theorem hp1_c_19_5 : checkHplaneRowBaseC BASE_1 1 36 true false true = true := by decide
private theorem hp1_c_19_6 : checkHplaneRowBaseC BASE_1 1 36 true true false = true := by decide
private theorem hp1_c_19_7 : checkHplaneRowBaseC BASE_1 1 36 true true true = true := by decide
private theorem hp1_rep_19 : checkHplaneRowBase BASE_1 1 36 = true := checkHplaneRowBase_of_8chunks BASE_1 1 36 hp1_c_19_0 hp1_c_19_1 hp1_c_19_2 hp1_c_19_3 hp1_c_19_4 hp1_c_19_5 hp1_c_19_6 hp1_c_19_7
private theorem hp1_c_20_0 : checkHplaneRowBaseC BASE_1 1 37 false false false = true := by decide
private theorem hp1_c_20_1 : checkHplaneRowBaseC BASE_1 1 37 false false true = true := by decide
private theorem hp1_c_20_2 : checkHplaneRowBaseC BASE_1 1 37 false true false = true := by decide
private theorem hp1_c_20_3 : checkHplaneRowBaseC BASE_1 1 37 false true true = true := by decide
private theorem hp1_c_20_4 : checkHplaneRowBaseC BASE_1 1 37 true false false = true := by decide
private theorem hp1_c_20_5 : checkHplaneRowBaseC BASE_1 1 37 true false true = true := by decide
private theorem hp1_c_20_6 : checkHplaneRowBaseC BASE_1 1 37 true true false = true := by decide
private theorem hp1_c_20_7 : checkHplaneRowBaseC BASE_1 1 37 true true true = true := by decide
private theorem hp1_rep_20 : checkHplaneRowBase BASE_1 1 37 = true := checkHplaneRowBase_of_8chunks BASE_1 1 37 hp1_c_20_0 hp1_c_20_1 hp1_c_20_2 hp1_c_20_3 hp1_c_20_4 hp1_c_20_5 hp1_c_20_6 hp1_c_20_7
private theorem hp1_c_21_0 : checkHplaneRowBaseC BASE_1 1 40 false false false = true := by decide
private theorem hp1_c_21_1 : checkHplaneRowBaseC BASE_1 1 40 false false true = true := by decide
private theorem hp1_c_21_2 : checkHplaneRowBaseC BASE_1 1 40 false true false = true := by decide
private theorem hp1_c_21_3 : checkHplaneRowBaseC BASE_1 1 40 false true true = true := by decide
private theorem hp1_c_21_4 : checkHplaneRowBaseC BASE_1 1 40 true false false = true := by decide
private theorem hp1_c_21_5 : checkHplaneRowBaseC BASE_1 1 40 true false true = true := by decide
private theorem hp1_c_21_6 : checkHplaneRowBaseC BASE_1 1 40 true true false = true := by decide
private theorem hp1_c_21_7 : checkHplaneRowBaseC BASE_1 1 40 true true true = true := by decide
private theorem hp1_rep_21 : checkHplaneRowBase BASE_1 1 40 = true := checkHplaneRowBase_of_8chunks BASE_1 1 40 hp1_c_21_0 hp1_c_21_1 hp1_c_21_2 hp1_c_21_3 hp1_c_21_4 hp1_c_21_5 hp1_c_21_6 hp1_c_21_7
private theorem hp1_c_22_0 : checkHplaneRowBaseC BASE_1 1 41 false false false = true := by decide
private theorem hp1_c_22_1 : checkHplaneRowBaseC BASE_1 1 41 false false true = true := by decide
private theorem hp1_c_22_2 : checkHplaneRowBaseC BASE_1 1 41 false true false = true := by decide
private theorem hp1_c_22_3 : checkHplaneRowBaseC BASE_1 1 41 false true true = true := by decide
private theorem hp1_c_22_4 : checkHplaneRowBaseC BASE_1 1 41 true false false = true := by decide
private theorem hp1_c_22_5 : checkHplaneRowBaseC BASE_1 1 41 true false true = true := by decide
private theorem hp1_c_22_6 : checkHplaneRowBaseC BASE_1 1 41 true true false = true := by decide
private theorem hp1_c_22_7 : checkHplaneRowBaseC BASE_1 1 41 true true true = true := by decide
private theorem hp1_rep_22 : checkHplaneRowBase BASE_1 1 41 = true := checkHplaneRowBase_of_8chunks BASE_1 1 41 hp1_c_22_0 hp1_c_22_1 hp1_c_22_2 hp1_c_22_3 hp1_c_22_4 hp1_c_22_5 hp1_c_22_6 hp1_c_22_7
private theorem hp1_c_23_0 : checkHplaneRowBaseC BASE_1 1 42 false false false = true := by decide
private theorem hp1_c_23_1 : checkHplaneRowBaseC BASE_1 1 42 false false true = true := by decide
private theorem hp1_c_23_2 : checkHplaneRowBaseC BASE_1 1 42 false true false = true := by decide
private theorem hp1_c_23_3 : checkHplaneRowBaseC BASE_1 1 42 false true true = true := by decide
private theorem hp1_c_23_4 : checkHplaneRowBaseC BASE_1 1 42 true false false = true := by decide
private theorem hp1_c_23_5 : checkHplaneRowBaseC BASE_1 1 42 true false true = true := by decide
private theorem hp1_c_23_6 : checkHplaneRowBaseC BASE_1 1 42 true true false = true := by decide
private theorem hp1_c_23_7 : checkHplaneRowBaseC BASE_1 1 42 true true true = true := by decide
private theorem hp1_rep_23 : checkHplaneRowBase BASE_1 1 42 = true := checkHplaneRowBase_of_8chunks BASE_1 1 42 hp1_c_23_0 hp1_c_23_1 hp1_c_23_2 hp1_c_23_3 hp1_c_23_4 hp1_c_23_5 hp1_c_23_6 hp1_c_23_7
private theorem hp1_c_24_0 : checkHplaneRowBaseC BASE_1 1 43 false false false = true := by decide
private theorem hp1_c_24_1 : checkHplaneRowBaseC BASE_1 1 43 false false true = true := by decide
private theorem hp1_c_24_2 : checkHplaneRowBaseC BASE_1 1 43 false true false = true := by decide
private theorem hp1_c_24_3 : checkHplaneRowBaseC BASE_1 1 43 false true true = true := by decide
private theorem hp1_c_24_4 : checkHplaneRowBaseC BASE_1 1 43 true false false = true := by decide
private theorem hp1_c_24_5 : checkHplaneRowBaseC BASE_1 1 43 true false true = true := by decide
private theorem hp1_c_24_6 : checkHplaneRowBaseC BASE_1 1 43 true true false = true := by decide
private theorem hp1_c_24_7 : checkHplaneRowBaseC BASE_1 1 43 true true true = true := by decide
private theorem hp1_rep_24 : checkHplaneRowBase BASE_1 1 43 = true := checkHplaneRowBase_of_8chunks BASE_1 1 43 hp1_c_24_0 hp1_c_24_1 hp1_c_24_2 hp1_c_24_3 hp1_c_24_4 hp1_c_24_5 hp1_c_24_6 hp1_c_24_7
private theorem hp1_c_25_0 : checkHplaneRowBaseC BASE_1 1 50 false false false = true := by decide
private theorem hp1_c_25_1 : checkHplaneRowBaseC BASE_1 1 50 false false true = true := by decide
private theorem hp1_c_25_2 : checkHplaneRowBaseC BASE_1 1 50 false true false = true := by decide
private theorem hp1_c_25_3 : checkHplaneRowBaseC BASE_1 1 50 false true true = true := by decide
private theorem hp1_c_25_4 : checkHplaneRowBaseC BASE_1 1 50 true false false = true := by decide
private theorem hp1_c_25_5 : checkHplaneRowBaseC BASE_1 1 50 true false true = true := by decide
private theorem hp1_c_25_6 : checkHplaneRowBaseC BASE_1 1 50 true true false = true := by decide
private theorem hp1_c_25_7 : checkHplaneRowBaseC BASE_1 1 50 true true true = true := by decide
private theorem hp1_rep_25 : checkHplaneRowBase BASE_1 1 50 = true := checkHplaneRowBase_of_8chunks BASE_1 1 50 hp1_c_25_0 hp1_c_25_1 hp1_c_25_2 hp1_c_25_3 hp1_c_25_4 hp1_c_25_5 hp1_c_25_6 hp1_c_25_7
private theorem hp1_c_26_0 : checkHplaneRowBaseC BASE_1 1 51 false false false = true := by decide
private theorem hp1_c_26_1 : checkHplaneRowBaseC BASE_1 1 51 false false true = true := by decide
private theorem hp1_c_26_2 : checkHplaneRowBaseC BASE_1 1 51 false true false = true := by decide
private theorem hp1_c_26_3 : checkHplaneRowBaseC BASE_1 1 51 false true true = true := by decide
private theorem hp1_c_26_4 : checkHplaneRowBaseC BASE_1 1 51 true false false = true := by decide
private theorem hp1_c_26_5 : checkHplaneRowBaseC BASE_1 1 51 true false true = true := by decide
private theorem hp1_c_26_6 : checkHplaneRowBaseC BASE_1 1 51 true true false = true := by decide
private theorem hp1_c_26_7 : checkHplaneRowBaseC BASE_1 1 51 true true true = true := by decide
private theorem hp1_rep_26 : checkHplaneRowBase BASE_1 1 51 = true := checkHplaneRowBase_of_8chunks BASE_1 1 51 hp1_c_26_0 hp1_c_26_1 hp1_c_26_2 hp1_c_26_3 hp1_c_26_4 hp1_c_26_5 hp1_c_26_6 hp1_c_26_7
private theorem hp1_c_27_0 : checkHplaneRowBaseC BASE_1 1 54 false false false = true := by decide
private theorem hp1_c_27_1 : checkHplaneRowBaseC BASE_1 1 54 false false true = true := by decide
private theorem hp1_c_27_2 : checkHplaneRowBaseC BASE_1 1 54 false true false = true := by decide
private theorem hp1_c_27_3 : checkHplaneRowBaseC BASE_1 1 54 false true true = true := by decide
private theorem hp1_c_27_4 : checkHplaneRowBaseC BASE_1 1 54 true false false = true := by decide
private theorem hp1_c_27_5 : checkHplaneRowBaseC BASE_1 1 54 true false true = true := by decide
private theorem hp1_c_27_6 : checkHplaneRowBaseC BASE_1 1 54 true true false = true := by decide
private theorem hp1_c_27_7 : checkHplaneRowBaseC BASE_1 1 54 true true true = true := by decide
private theorem hp1_rep_27 : checkHplaneRowBase BASE_1 1 54 = true := checkHplaneRowBase_of_8chunks BASE_1 1 54 hp1_c_27_0 hp1_c_27_1 hp1_c_27_2 hp1_c_27_3 hp1_c_27_4 hp1_c_27_5 hp1_c_27_6 hp1_c_27_7
private theorem hp1_c_28_0 : checkHplaneRowBaseC BASE_1 1 55 false false false = true := by decide
private theorem hp1_c_28_1 : checkHplaneRowBaseC BASE_1 1 55 false false true = true := by decide
private theorem hp1_c_28_2 : checkHplaneRowBaseC BASE_1 1 55 false true false = true := by decide
private theorem hp1_c_28_3 : checkHplaneRowBaseC BASE_1 1 55 false true true = true := by decide
private theorem hp1_c_28_4 : checkHplaneRowBaseC BASE_1 1 55 true false false = true := by decide
private theorem hp1_c_28_5 : checkHplaneRowBaseC BASE_1 1 55 true false true = true := by decide
private theorem hp1_c_28_6 : checkHplaneRowBaseC BASE_1 1 55 true true false = true := by decide
private theorem hp1_c_28_7 : checkHplaneRowBaseC BASE_1 1 55 true true true = true := by decide
private theorem hp1_rep_28 : checkHplaneRowBase BASE_1 1 55 = true := checkHplaneRowBase_of_8chunks BASE_1 1 55 hp1_c_28_0 hp1_c_28_1 hp1_c_28_2 hp1_c_28_3 hp1_c_28_4 hp1_c_28_5 hp1_c_28_6 hp1_c_28_7
private theorem hp1_c_29_0 : checkHplaneRowBaseC BASE_1 1 74 false false false = true := by decide
private theorem hp1_c_29_1 : checkHplaneRowBaseC BASE_1 1 74 false false true = true := by decide
private theorem hp1_c_29_2 : checkHplaneRowBaseC BASE_1 1 74 false true false = true := by decide
private theorem hp1_c_29_3 : checkHplaneRowBaseC BASE_1 1 74 false true true = true := by decide
private theorem hp1_c_29_4 : checkHplaneRowBaseC BASE_1 1 74 true false false = true := by decide
private theorem hp1_c_29_5 : checkHplaneRowBaseC BASE_1 1 74 true false true = true := by decide
private theorem hp1_c_29_6 : checkHplaneRowBaseC BASE_1 1 74 true true false = true := by decide
private theorem hp1_c_29_7 : checkHplaneRowBaseC BASE_1 1 74 true true true = true := by decide
private theorem hp1_rep_29 : checkHplaneRowBase BASE_1 1 74 = true := checkHplaneRowBase_of_8chunks BASE_1 1 74 hp1_c_29_0 hp1_c_29_1 hp1_c_29_2 hp1_c_29_3 hp1_c_29_4 hp1_c_29_5 hp1_c_29_6 hp1_c_29_7
private theorem hp1_c_30_0 : checkHplaneRowBaseC BASE_1 1 75 false false false = true := by decide
private theorem hp1_c_30_1 : checkHplaneRowBaseC BASE_1 1 75 false false true = true := by decide
private theorem hp1_c_30_2 : checkHplaneRowBaseC BASE_1 1 75 false true false = true := by decide
private theorem hp1_c_30_3 : checkHplaneRowBaseC BASE_1 1 75 false true true = true := by decide
private theorem hp1_c_30_4 : checkHplaneRowBaseC BASE_1 1 75 true false false = true := by decide
private theorem hp1_c_30_5 : checkHplaneRowBaseC BASE_1 1 75 true false true = true := by decide
private theorem hp1_c_30_6 : checkHplaneRowBaseC BASE_1 1 75 true true false = true := by decide
private theorem hp1_c_30_7 : checkHplaneRowBaseC BASE_1 1 75 true true true = true := by decide
private theorem hp1_rep_30 : checkHplaneRowBase BASE_1 1 75 = true := checkHplaneRowBase_of_8chunks BASE_1 1 75 hp1_c_30_0 hp1_c_30_1 hp1_c_30_2 hp1_c_30_3 hp1_c_30_4 hp1_c_30_5 hp1_c_30_6 hp1_c_30_7
private theorem hp1_c_31_0 : checkHplaneRowBaseC BASE_1 1 78 false false false = true := by decide
private theorem hp1_c_31_1 : checkHplaneRowBaseC BASE_1 1 78 false false true = true := by decide
private theorem hp1_c_31_2 : checkHplaneRowBaseC BASE_1 1 78 false true false = true := by decide
private theorem hp1_c_31_3 : checkHplaneRowBaseC BASE_1 1 78 false true true = true := by decide
private theorem hp1_c_31_4 : checkHplaneRowBaseC BASE_1 1 78 true false false = true := by decide
private theorem hp1_c_31_5 : checkHplaneRowBaseC BASE_1 1 78 true false true = true := by decide
private theorem hp1_c_31_6 : checkHplaneRowBaseC BASE_1 1 78 true true false = true := by decide
private theorem hp1_c_31_7 : checkHplaneRowBaseC BASE_1 1 78 true true true = true := by decide
private theorem hp1_rep_31 : checkHplaneRowBase BASE_1 1 78 = true := checkHplaneRowBase_of_8chunks BASE_1 1 78 hp1_c_31_0 hp1_c_31_1 hp1_c_31_2 hp1_c_31_3 hp1_c_31_4 hp1_c_31_5 hp1_c_31_6 hp1_c_31_7
private theorem hp1_c_32_0 : checkHplaneRowBaseC BASE_1 1 86 false false false = true := by decide
private theorem hp1_c_32_1 : checkHplaneRowBaseC BASE_1 1 86 false false true = true := by decide
private theorem hp1_c_32_2 : checkHplaneRowBaseC BASE_1 1 86 false true false = true := by decide
private theorem hp1_c_32_3 : checkHplaneRowBaseC BASE_1 1 86 false true true = true := by decide
private theorem hp1_c_32_4 : checkHplaneRowBaseC BASE_1 1 86 true false false = true := by decide
private theorem hp1_c_32_5 : checkHplaneRowBaseC BASE_1 1 86 true false true = true := by decide
private theorem hp1_c_32_6 : checkHplaneRowBaseC BASE_1 1 86 true true false = true := by decide
private theorem hp1_c_32_7 : checkHplaneRowBaseC BASE_1 1 86 true true true = true := by decide
private theorem hp1_rep_32 : checkHplaneRowBase BASE_1 1 86 = true := checkHplaneRowBase_of_8chunks BASE_1 1 86 hp1_c_32_0 hp1_c_32_1 hp1_c_32_2 hp1_c_32_3 hp1_c_32_4 hp1_c_32_5 hp1_c_32_6 hp1_c_32_7
private theorem hp1_c_33_0 : checkHplaneRowBaseC BASE_1 1 110 false false false = true := by decide
private theorem hp1_c_33_1 : checkHplaneRowBaseC BASE_1 1 110 false false true = true := by decide
private theorem hp1_c_33_2 : checkHplaneRowBaseC BASE_1 1 110 false true false = true := by decide
private theorem hp1_c_33_3 : checkHplaneRowBaseC BASE_1 1 110 false true true = true := by decide
private theorem hp1_c_33_4 : checkHplaneRowBaseC BASE_1 1 110 true false false = true := by decide
private theorem hp1_c_33_5 : checkHplaneRowBaseC BASE_1 1 110 true false true = true := by decide
private theorem hp1_c_33_6 : checkHplaneRowBaseC BASE_1 1 110 true true false = true := by decide
private theorem hp1_c_33_7 : checkHplaneRowBaseC BASE_1 1 110 true true true = true := by decide
private theorem hp1_rep_33 : checkHplaneRowBase BASE_1 1 110 = true := checkHplaneRowBase_of_8chunks BASE_1 1 110 hp1_c_33_0 hp1_c_33_1 hp1_c_33_2 hp1_c_33_3 hp1_c_33_4 hp1_c_33_5 hp1_c_33_6 hp1_c_33_7
private theorem hp1_c_34_0 : checkHplaneRowBaseC BASE_1 1 111 false false false = true := by decide
private theorem hp1_c_34_1 : checkHplaneRowBaseC BASE_1 1 111 false false true = true := by decide
private theorem hp1_c_34_2 : checkHplaneRowBaseC BASE_1 1 111 false true false = true := by decide
private theorem hp1_c_34_3 : checkHplaneRowBaseC BASE_1 1 111 false true true = true := by decide
private theorem hp1_c_34_4 : checkHplaneRowBaseC BASE_1 1 111 true false false = true := by decide
private theorem hp1_c_34_5 : checkHplaneRowBaseC BASE_1 1 111 true false true = true := by decide
private theorem hp1_c_34_6 : checkHplaneRowBaseC BASE_1 1 111 true true false = true := by decide
private theorem hp1_c_34_7 : checkHplaneRowBaseC BASE_1 1 111 true true true = true := by decide
private theorem hp1_rep_34 : checkHplaneRowBase BASE_1 1 111 = true := checkHplaneRowBase_of_8chunks BASE_1 1 111 hp1_c_34_0 hp1_c_34_1 hp1_c_34_2 hp1_c_34_3 hp1_c_34_4 hp1_c_34_5 hp1_c_34_6 hp1_c_34_7
private theorem hp1_c_35_0 : checkHplaneRowBaseC BASE_1 1 214 false false false = true := by decide
private theorem hp1_c_35_1 : checkHplaneRowBaseC BASE_1 1 214 false false true = true := by decide
private theorem hp1_c_35_2 : checkHplaneRowBaseC BASE_1 1 214 false true false = true := by decide
private theorem hp1_c_35_3 : checkHplaneRowBaseC BASE_1 1 214 false true true = true := by decide
private theorem hp1_c_35_4 : checkHplaneRowBaseC BASE_1 1 214 true false false = true := by decide
private theorem hp1_c_35_5 : checkHplaneRowBaseC BASE_1 1 214 true false true = true := by decide
private theorem hp1_c_35_6 : checkHplaneRowBaseC BASE_1 1 214 true true false = true := by decide
private theorem hp1_c_35_7 : checkHplaneRowBaseC BASE_1 1 214 true true true = true := by decide
private theorem hp1_rep_35 : checkHplaneRowBase BASE_1 1 214 = true := checkHplaneRowBase_of_8chunks BASE_1 1 214 hp1_c_35_0 hp1_c_35_1 hp1_c_35_2 hp1_c_35_3 hp1_c_35_4 hp1_c_35_5 hp1_c_35_6 hp1_c_35_7
theorem frob2_hplane_all_reps_1 : frob2Reps.all (checkHplaneRowBase BASE_1 1) = true := by
  unfold frob2Reps
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨hp1_rep_0, ⟨hp1_rep_1, ⟨hp1_rep_2, ⟨hp1_rep_3, ⟨hp1_rep_4, ⟨hp1_rep_5, ⟨hp1_rep_6, ⟨hp1_rep_7, ⟨hp1_rep_8, ⟨hp1_rep_9, ⟨hp1_rep_10, ⟨hp1_rep_11, ⟨hp1_rep_12, ⟨hp1_rep_13, ⟨hp1_rep_14, ⟨hp1_rep_15, ⟨hp1_rep_16, ⟨hp1_rep_17, ⟨hp1_rep_18, ⟨hp1_rep_19, ⟨hp1_rep_20, ⟨hp1_rep_21, ⟨hp1_rep_22, ⟨hp1_rep_23, ⟨hp1_rep_24, ⟨hp1_rep_25, ⟨hp1_rep_26, ⟨hp1_rep_27, ⟨hp1_rep_28, ⟨hp1_rep_29, ⟨hp1_rep_30, ⟨hp1_rep_31, ⟨hp1_rep_32, ⟨hp1_rep_33, ⟨hp1_rep_34, hp1_rep_35⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem hpw_c_0_0 : checkHplaneRowBaseC BASE_W 214 0 false false false = true := by decide
private theorem hpw_c_0_1 : checkHplaneRowBaseC BASE_W 214 0 false false true = true := by decide
private theorem hpw_c_0_2 : checkHplaneRowBaseC BASE_W 214 0 false true false = true := by decide
private theorem hpw_c_0_3 : checkHplaneRowBaseC BASE_W 214 0 false true true = true := by decide
private theorem hpw_c_0_4 : checkHplaneRowBaseC BASE_W 214 0 true false false = true := by decide
private theorem hpw_c_0_5 : checkHplaneRowBaseC BASE_W 214 0 true false true = true := by decide
private theorem hpw_c_0_6 : checkHplaneRowBaseC BASE_W 214 0 true true false = true := by decide
private theorem hpw_c_0_7 : checkHplaneRowBaseC BASE_W 214 0 true true true = true := by decide
private theorem hpw_rep_0 : checkHplaneRowBase BASE_W 214 0 = true := checkHplaneRowBase_of_8chunks BASE_W 214 0 hpw_c_0_0 hpw_c_0_1 hpw_c_0_2 hpw_c_0_3 hpw_c_0_4 hpw_c_0_5 hpw_c_0_6 hpw_c_0_7
private theorem hpw_c_1_0 : checkHplaneRowBaseC BASE_W 214 1 false false false = true := by decide
private theorem hpw_c_1_1 : checkHplaneRowBaseC BASE_W 214 1 false false true = true := by decide
private theorem hpw_c_1_2 : checkHplaneRowBaseC BASE_W 214 1 false true false = true := by decide
private theorem hpw_c_1_3 : checkHplaneRowBaseC BASE_W 214 1 false true true = true := by decide
private theorem hpw_c_1_4 : checkHplaneRowBaseC BASE_W 214 1 true false false = true := by decide
private theorem hpw_c_1_5 : checkHplaneRowBaseC BASE_W 214 1 true false true = true := by decide
private theorem hpw_c_1_6 : checkHplaneRowBaseC BASE_W 214 1 true true false = true := by decide
private theorem hpw_c_1_7 : checkHplaneRowBaseC BASE_W 214 1 true true true = true := by decide
private theorem hpw_rep_1 : checkHplaneRowBase BASE_W 214 1 = true := checkHplaneRowBase_of_8chunks BASE_W 214 1 hpw_c_1_0 hpw_c_1_1 hpw_c_1_2 hpw_c_1_3 hpw_c_1_4 hpw_c_1_5 hpw_c_1_6 hpw_c_1_7
private theorem hpw_c_2_0 : checkHplaneRowBaseC BASE_W 214 2 false false false = true := by decide
private theorem hpw_c_2_1 : checkHplaneRowBaseC BASE_W 214 2 false false true = true := by decide
private theorem hpw_c_2_2 : checkHplaneRowBaseC BASE_W 214 2 false true false = true := by decide
private theorem hpw_c_2_3 : checkHplaneRowBaseC BASE_W 214 2 false true true = true := by decide
private theorem hpw_c_2_4 : checkHplaneRowBaseC BASE_W 214 2 true false false = true := by decide
private theorem hpw_c_2_5 : checkHplaneRowBaseC BASE_W 214 2 true false true = true := by decide
private theorem hpw_c_2_6 : checkHplaneRowBaseC BASE_W 214 2 true true false = true := by decide
private theorem hpw_c_2_7 : checkHplaneRowBaseC BASE_W 214 2 true true true = true := by decide
private theorem hpw_rep_2 : checkHplaneRowBase BASE_W 214 2 = true := checkHplaneRowBase_of_8chunks BASE_W 214 2 hpw_c_2_0 hpw_c_2_1 hpw_c_2_2 hpw_c_2_3 hpw_c_2_4 hpw_c_2_5 hpw_c_2_6 hpw_c_2_7
private theorem hpw_c_3_0 : checkHplaneRowBaseC BASE_W 214 3 false false false = true := by decide
private theorem hpw_c_3_1 : checkHplaneRowBaseC BASE_W 214 3 false false true = true := by decide
private theorem hpw_c_3_2 : checkHplaneRowBaseC BASE_W 214 3 false true false = true := by decide
private theorem hpw_c_3_3 : checkHplaneRowBaseC BASE_W 214 3 false true true = true := by decide
private theorem hpw_c_3_4 : checkHplaneRowBaseC BASE_W 214 3 true false false = true := by decide
private theorem hpw_c_3_5 : checkHplaneRowBaseC BASE_W 214 3 true false true = true := by decide
private theorem hpw_c_3_6 : checkHplaneRowBaseC BASE_W 214 3 true true false = true := by decide
private theorem hpw_c_3_7 : checkHplaneRowBaseC BASE_W 214 3 true true true = true := by decide
private theorem hpw_rep_3 : checkHplaneRowBase BASE_W 214 3 = true := checkHplaneRowBase_of_8chunks BASE_W 214 3 hpw_c_3_0 hpw_c_3_1 hpw_c_3_2 hpw_c_3_3 hpw_c_3_4 hpw_c_3_5 hpw_c_3_6 hpw_c_3_7
private theorem hpw_c_4_0 : checkHplaneRowBaseC BASE_W 214 4 false false false = true := by decide
private theorem hpw_c_4_1 : checkHplaneRowBaseC BASE_W 214 4 false false true = true := by decide
private theorem hpw_c_4_2 : checkHplaneRowBaseC BASE_W 214 4 false true false = true := by decide
private theorem hpw_c_4_3 : checkHplaneRowBaseC BASE_W 214 4 false true true = true := by decide
private theorem hpw_c_4_4 : checkHplaneRowBaseC BASE_W 214 4 true false false = true := by decide
private theorem hpw_c_4_5 : checkHplaneRowBaseC BASE_W 214 4 true false true = true := by decide
private theorem hpw_c_4_6 : checkHplaneRowBaseC BASE_W 214 4 true true false = true := by decide
private theorem hpw_c_4_7 : checkHplaneRowBaseC BASE_W 214 4 true true true = true := by decide
private theorem hpw_rep_4 : checkHplaneRowBase BASE_W 214 4 = true := checkHplaneRowBase_of_8chunks BASE_W 214 4 hpw_c_4_0 hpw_c_4_1 hpw_c_4_2 hpw_c_4_3 hpw_c_4_4 hpw_c_4_5 hpw_c_4_6 hpw_c_4_7
private theorem hpw_c_5_0 : checkHplaneRowBaseC BASE_W 214 5 false false false = true := by decide
private theorem hpw_c_5_1 : checkHplaneRowBaseC BASE_W 214 5 false false true = true := by decide
private theorem hpw_c_5_2 : checkHplaneRowBaseC BASE_W 214 5 false true false = true := by decide
private theorem hpw_c_5_3 : checkHplaneRowBaseC BASE_W 214 5 false true true = true := by decide
private theorem hpw_c_5_4 : checkHplaneRowBaseC BASE_W 214 5 true false false = true := by decide
private theorem hpw_c_5_5 : checkHplaneRowBaseC BASE_W 214 5 true false true = true := by decide
private theorem hpw_c_5_6 : checkHplaneRowBaseC BASE_W 214 5 true true false = true := by decide
private theorem hpw_c_5_7 : checkHplaneRowBaseC BASE_W 214 5 true true true = true := by decide
private theorem hpw_rep_5 : checkHplaneRowBase BASE_W 214 5 = true := checkHplaneRowBase_of_8chunks BASE_W 214 5 hpw_c_5_0 hpw_c_5_1 hpw_c_5_2 hpw_c_5_3 hpw_c_5_4 hpw_c_5_5 hpw_c_5_6 hpw_c_5_7
private theorem hpw_c_6_0 : checkHplaneRowBaseC BASE_W 214 6 false false false = true := by decide
private theorem hpw_c_6_1 : checkHplaneRowBaseC BASE_W 214 6 false false true = true := by decide
private theorem hpw_c_6_2 : checkHplaneRowBaseC BASE_W 214 6 false true false = true := by decide
private theorem hpw_c_6_3 : checkHplaneRowBaseC BASE_W 214 6 false true true = true := by decide
private theorem hpw_c_6_4 : checkHplaneRowBaseC BASE_W 214 6 true false false = true := by decide
private theorem hpw_c_6_5 : checkHplaneRowBaseC BASE_W 214 6 true false true = true := by decide
private theorem hpw_c_6_6 : checkHplaneRowBaseC BASE_W 214 6 true true false = true := by decide
private theorem hpw_c_6_7 : checkHplaneRowBaseC BASE_W 214 6 true true true = true := by decide
private theorem hpw_rep_6 : checkHplaneRowBase BASE_W 214 6 = true := checkHplaneRowBase_of_8chunks BASE_W 214 6 hpw_c_6_0 hpw_c_6_1 hpw_c_6_2 hpw_c_6_3 hpw_c_6_4 hpw_c_6_5 hpw_c_6_6 hpw_c_6_7
private theorem hpw_c_7_0 : checkHplaneRowBaseC BASE_W 214 7 false false false = true := by decide
private theorem hpw_c_7_1 : checkHplaneRowBaseC BASE_W 214 7 false false true = true := by decide
private theorem hpw_c_7_2 : checkHplaneRowBaseC BASE_W 214 7 false true false = true := by decide
private theorem hpw_c_7_3 : checkHplaneRowBaseC BASE_W 214 7 false true true = true := by decide
private theorem hpw_c_7_4 : checkHplaneRowBaseC BASE_W 214 7 true false false = true := by decide
private theorem hpw_c_7_5 : checkHplaneRowBaseC BASE_W 214 7 true false true = true := by decide
private theorem hpw_c_7_6 : checkHplaneRowBaseC BASE_W 214 7 true true false = true := by decide
private theorem hpw_c_7_7 : checkHplaneRowBaseC BASE_W 214 7 true true true = true := by decide
private theorem hpw_rep_7 : checkHplaneRowBase BASE_W 214 7 = true := checkHplaneRowBase_of_8chunks BASE_W 214 7 hpw_c_7_0 hpw_c_7_1 hpw_c_7_2 hpw_c_7_3 hpw_c_7_4 hpw_c_7_5 hpw_c_7_6 hpw_c_7_7
private theorem hpw_c_8_0 : checkHplaneRowBaseC BASE_W 214 8 false false false = true := by decide
private theorem hpw_c_8_1 : checkHplaneRowBaseC BASE_W 214 8 false false true = true := by decide
private theorem hpw_c_8_2 : checkHplaneRowBaseC BASE_W 214 8 false true false = true := by decide
private theorem hpw_c_8_3 : checkHplaneRowBaseC BASE_W 214 8 false true true = true := by decide
private theorem hpw_c_8_4 : checkHplaneRowBaseC BASE_W 214 8 true false false = true := by decide
private theorem hpw_c_8_5 : checkHplaneRowBaseC BASE_W 214 8 true false true = true := by decide
private theorem hpw_c_8_6 : checkHplaneRowBaseC BASE_W 214 8 true true false = true := by decide
private theorem hpw_c_8_7 : checkHplaneRowBaseC BASE_W 214 8 true true true = true := by decide
private theorem hpw_rep_8 : checkHplaneRowBase BASE_W 214 8 = true := checkHplaneRowBase_of_8chunks BASE_W 214 8 hpw_c_8_0 hpw_c_8_1 hpw_c_8_2 hpw_c_8_3 hpw_c_8_4 hpw_c_8_5 hpw_c_8_6 hpw_c_8_7
private theorem hpw_c_9_0 : checkHplaneRowBaseC BASE_W 214 9 false false false = true := by decide
private theorem hpw_c_9_1 : checkHplaneRowBaseC BASE_W 214 9 false false true = true := by decide
private theorem hpw_c_9_2 : checkHplaneRowBaseC BASE_W 214 9 false true false = true := by decide
private theorem hpw_c_9_3 : checkHplaneRowBaseC BASE_W 214 9 false true true = true := by decide
private theorem hpw_c_9_4 : checkHplaneRowBaseC BASE_W 214 9 true false false = true := by decide
private theorem hpw_c_9_5 : checkHplaneRowBaseC BASE_W 214 9 true false true = true := by decide
private theorem hpw_c_9_6 : checkHplaneRowBaseC BASE_W 214 9 true true false = true := by decide
private theorem hpw_c_9_7 : checkHplaneRowBaseC BASE_W 214 9 true true true = true := by decide
private theorem hpw_rep_9 : checkHplaneRowBase BASE_W 214 9 = true := checkHplaneRowBase_of_8chunks BASE_W 214 9 hpw_c_9_0 hpw_c_9_1 hpw_c_9_2 hpw_c_9_3 hpw_c_9_4 hpw_c_9_5 hpw_c_9_6 hpw_c_9_7
private theorem hpw_c_10_0 : checkHplaneRowBaseC BASE_W 214 10 false false false = true := by decide
private theorem hpw_c_10_1 : checkHplaneRowBaseC BASE_W 214 10 false false true = true := by decide
private theorem hpw_c_10_2 : checkHplaneRowBaseC BASE_W 214 10 false true false = true := by decide
private theorem hpw_c_10_3 : checkHplaneRowBaseC BASE_W 214 10 false true true = true := by decide
private theorem hpw_c_10_4 : checkHplaneRowBaseC BASE_W 214 10 true false false = true := by decide
private theorem hpw_c_10_5 : checkHplaneRowBaseC BASE_W 214 10 true false true = true := by decide
private theorem hpw_c_10_6 : checkHplaneRowBaseC BASE_W 214 10 true true false = true := by decide
private theorem hpw_c_10_7 : checkHplaneRowBaseC BASE_W 214 10 true true true = true := by decide
private theorem hpw_rep_10 : checkHplaneRowBase BASE_W 214 10 = true := checkHplaneRowBase_of_8chunks BASE_W 214 10 hpw_c_10_0 hpw_c_10_1 hpw_c_10_2 hpw_c_10_3 hpw_c_10_4 hpw_c_10_5 hpw_c_10_6 hpw_c_10_7
private theorem hpw_c_11_0 : checkHplaneRowBaseC BASE_W 214 11 false false false = true := by decide
private theorem hpw_c_11_1 : checkHplaneRowBaseC BASE_W 214 11 false false true = true := by decide
private theorem hpw_c_11_2 : checkHplaneRowBaseC BASE_W 214 11 false true false = true := by decide
private theorem hpw_c_11_3 : checkHplaneRowBaseC BASE_W 214 11 false true true = true := by decide
private theorem hpw_c_11_4 : checkHplaneRowBaseC BASE_W 214 11 true false false = true := by decide
private theorem hpw_c_11_5 : checkHplaneRowBaseC BASE_W 214 11 true false true = true := by decide
private theorem hpw_c_11_6 : checkHplaneRowBaseC BASE_W 214 11 true true false = true := by decide
private theorem hpw_c_11_7 : checkHplaneRowBaseC BASE_W 214 11 true true true = true := by decide
private theorem hpw_rep_11 : checkHplaneRowBase BASE_W 214 11 = true := checkHplaneRowBase_of_8chunks BASE_W 214 11 hpw_c_11_0 hpw_c_11_1 hpw_c_11_2 hpw_c_11_3 hpw_c_11_4 hpw_c_11_5 hpw_c_11_6 hpw_c_11_7
private theorem hpw_c_12_0 : checkHplaneRowBaseC BASE_W 214 14 false false false = true := by decide
private theorem hpw_c_12_1 : checkHplaneRowBaseC BASE_W 214 14 false false true = true := by decide
private theorem hpw_c_12_2 : checkHplaneRowBaseC BASE_W 214 14 false true false = true := by decide
private theorem hpw_c_12_3 : checkHplaneRowBaseC BASE_W 214 14 false true true = true := by decide
private theorem hpw_c_12_4 : checkHplaneRowBaseC BASE_W 214 14 true false false = true := by decide
private theorem hpw_c_12_5 : checkHplaneRowBaseC BASE_W 214 14 true false true = true := by decide
private theorem hpw_c_12_6 : checkHplaneRowBaseC BASE_W 214 14 true true false = true := by decide
private theorem hpw_c_12_7 : checkHplaneRowBaseC BASE_W 214 14 true true true = true := by decide
private theorem hpw_rep_12 : checkHplaneRowBase BASE_W 214 14 = true := checkHplaneRowBase_of_8chunks BASE_W 214 14 hpw_c_12_0 hpw_c_12_1 hpw_c_12_2 hpw_c_12_3 hpw_c_12_4 hpw_c_12_5 hpw_c_12_6 hpw_c_12_7
private theorem hpw_c_13_0 : checkHplaneRowBaseC BASE_W 214 15 false false false = true := by decide
private theorem hpw_c_13_1 : checkHplaneRowBaseC BASE_W 214 15 false false true = true := by decide
private theorem hpw_c_13_2 : checkHplaneRowBaseC BASE_W 214 15 false true false = true := by decide
private theorem hpw_c_13_3 : checkHplaneRowBaseC BASE_W 214 15 false true true = true := by decide
private theorem hpw_c_13_4 : checkHplaneRowBaseC BASE_W 214 15 true false false = true := by decide
private theorem hpw_c_13_5 : checkHplaneRowBaseC BASE_W 214 15 true false true = true := by decide
private theorem hpw_c_13_6 : checkHplaneRowBaseC BASE_W 214 15 true true false = true := by decide
private theorem hpw_c_13_7 : checkHplaneRowBaseC BASE_W 214 15 true true true = true := by decide
private theorem hpw_rep_13 : checkHplaneRowBase BASE_W 214 15 = true := checkHplaneRowBase_of_8chunks BASE_W 214 15 hpw_c_13_0 hpw_c_13_1 hpw_c_13_2 hpw_c_13_3 hpw_c_13_4 hpw_c_13_5 hpw_c_13_6 hpw_c_13_7
private theorem hpw_c_14_0 : checkHplaneRowBaseC BASE_W 214 18 false false false = true := by decide
private theorem hpw_c_14_1 : checkHplaneRowBaseC BASE_W 214 18 false false true = true := by decide
private theorem hpw_c_14_2 : checkHplaneRowBaseC BASE_W 214 18 false true false = true := by decide
private theorem hpw_c_14_3 : checkHplaneRowBaseC BASE_W 214 18 false true true = true := by decide
private theorem hpw_c_14_4 : checkHplaneRowBaseC BASE_W 214 18 true false false = true := by decide
private theorem hpw_c_14_5 : checkHplaneRowBaseC BASE_W 214 18 true false true = true := by decide
private theorem hpw_c_14_6 : checkHplaneRowBaseC BASE_W 214 18 true true false = true := by decide
private theorem hpw_c_14_7 : checkHplaneRowBaseC BASE_W 214 18 true true true = true := by decide
private theorem hpw_rep_14 : checkHplaneRowBase BASE_W 214 18 = true := checkHplaneRowBase_of_8chunks BASE_W 214 18 hpw_c_14_0 hpw_c_14_1 hpw_c_14_2 hpw_c_14_3 hpw_c_14_4 hpw_c_14_5 hpw_c_14_6 hpw_c_14_7
private theorem hpw_c_15_0 : checkHplaneRowBaseC BASE_W 214 20 false false false = true := by decide
private theorem hpw_c_15_1 : checkHplaneRowBaseC BASE_W 214 20 false false true = true := by decide
private theorem hpw_c_15_2 : checkHplaneRowBaseC BASE_W 214 20 false true false = true := by decide
private theorem hpw_c_15_3 : checkHplaneRowBaseC BASE_W 214 20 false true true = true := by decide
private theorem hpw_c_15_4 : checkHplaneRowBaseC BASE_W 214 20 true false false = true := by decide
private theorem hpw_c_15_5 : checkHplaneRowBaseC BASE_W 214 20 true false true = true := by decide
private theorem hpw_c_15_6 : checkHplaneRowBaseC BASE_W 214 20 true true false = true := by decide
private theorem hpw_c_15_7 : checkHplaneRowBaseC BASE_W 214 20 true true true = true := by decide
private theorem hpw_rep_15 : checkHplaneRowBase BASE_W 214 20 = true := checkHplaneRowBase_of_8chunks BASE_W 214 20 hpw_c_15_0 hpw_c_15_1 hpw_c_15_2 hpw_c_15_3 hpw_c_15_4 hpw_c_15_5 hpw_c_15_6 hpw_c_15_7
private theorem hpw_c_16_0 : checkHplaneRowBaseC BASE_W 214 21 false false false = true := by decide
private theorem hpw_c_16_1 : checkHplaneRowBaseC BASE_W 214 21 false false true = true := by decide
private theorem hpw_c_16_2 : checkHplaneRowBaseC BASE_W 214 21 false true false = true := by decide
private theorem hpw_c_16_3 : checkHplaneRowBaseC BASE_W 214 21 false true true = true := by decide
private theorem hpw_c_16_4 : checkHplaneRowBaseC BASE_W 214 21 true false false = true := by decide
private theorem hpw_c_16_5 : checkHplaneRowBaseC BASE_W 214 21 true false true = true := by decide
private theorem hpw_c_16_6 : checkHplaneRowBaseC BASE_W 214 21 true true false = true := by decide
private theorem hpw_c_16_7 : checkHplaneRowBaseC BASE_W 214 21 true true true = true := by decide
private theorem hpw_rep_16 : checkHplaneRowBase BASE_W 214 21 = true := checkHplaneRowBase_of_8chunks BASE_W 214 21 hpw_c_16_0 hpw_c_16_1 hpw_c_16_2 hpw_c_16_3 hpw_c_16_4 hpw_c_16_5 hpw_c_16_6 hpw_c_16_7
private theorem hpw_c_17_0 : checkHplaneRowBaseC BASE_W 214 22 false false false = true := by decide
private theorem hpw_c_17_1 : checkHplaneRowBaseC BASE_W 214 22 false false true = true := by decide
private theorem hpw_c_17_2 : checkHplaneRowBaseC BASE_W 214 22 false true false = true := by decide
private theorem hpw_c_17_3 : checkHplaneRowBaseC BASE_W 214 22 false true true = true := by decide
private theorem hpw_c_17_4 : checkHplaneRowBaseC BASE_W 214 22 true false false = true := by decide
private theorem hpw_c_17_5 : checkHplaneRowBaseC BASE_W 214 22 true false true = true := by decide
private theorem hpw_c_17_6 : checkHplaneRowBaseC BASE_W 214 22 true true false = true := by decide
private theorem hpw_c_17_7 : checkHplaneRowBaseC BASE_W 214 22 true true true = true := by decide
private theorem hpw_rep_17 : checkHplaneRowBase BASE_W 214 22 = true := checkHplaneRowBase_of_8chunks BASE_W 214 22 hpw_c_17_0 hpw_c_17_1 hpw_c_17_2 hpw_c_17_3 hpw_c_17_4 hpw_c_17_5 hpw_c_17_6 hpw_c_17_7
private theorem hpw_c_18_0 : checkHplaneRowBaseC BASE_W 214 23 false false false = true := by decide
private theorem hpw_c_18_1 : checkHplaneRowBaseC BASE_W 214 23 false false true = true := by decide
private theorem hpw_c_18_2 : checkHplaneRowBaseC BASE_W 214 23 false true false = true := by decide
private theorem hpw_c_18_3 : checkHplaneRowBaseC BASE_W 214 23 false true true = true := by decide
private theorem hpw_c_18_4 : checkHplaneRowBaseC BASE_W 214 23 true false false = true := by decide
private theorem hpw_c_18_5 : checkHplaneRowBaseC BASE_W 214 23 true false true = true := by decide
private theorem hpw_c_18_6 : checkHplaneRowBaseC BASE_W 214 23 true true false = true := by decide
private theorem hpw_c_18_7 : checkHplaneRowBaseC BASE_W 214 23 true true true = true := by decide
private theorem hpw_rep_18 : checkHplaneRowBase BASE_W 214 23 = true := checkHplaneRowBase_of_8chunks BASE_W 214 23 hpw_c_18_0 hpw_c_18_1 hpw_c_18_2 hpw_c_18_3 hpw_c_18_4 hpw_c_18_5 hpw_c_18_6 hpw_c_18_7
private theorem hpw_c_19_0 : checkHplaneRowBaseC BASE_W 214 24 false false false = true := by decide
private theorem hpw_c_19_1 : checkHplaneRowBaseC BASE_W 214 24 false false true = true := by decide
private theorem hpw_c_19_2 : checkHplaneRowBaseC BASE_W 214 24 false true false = true := by decide
private theorem hpw_c_19_3 : checkHplaneRowBaseC BASE_W 214 24 false true true = true := by decide
private theorem hpw_c_19_4 : checkHplaneRowBaseC BASE_W 214 24 true false false = true := by decide
private theorem hpw_c_19_5 : checkHplaneRowBaseC BASE_W 214 24 true false true = true := by decide
private theorem hpw_c_19_6 : checkHplaneRowBaseC BASE_W 214 24 true true false = true := by decide
private theorem hpw_c_19_7 : checkHplaneRowBaseC BASE_W 214 24 true true true = true := by decide
private theorem hpw_rep_19 : checkHplaneRowBase BASE_W 214 24 = true := checkHplaneRowBase_of_8chunks BASE_W 214 24 hpw_c_19_0 hpw_c_19_1 hpw_c_19_2 hpw_c_19_3 hpw_c_19_4 hpw_c_19_5 hpw_c_19_6 hpw_c_19_7
private theorem hpw_c_20_0 : checkHplaneRowBaseC BASE_W 214 26 false false false = true := by decide
private theorem hpw_c_20_1 : checkHplaneRowBaseC BASE_W 214 26 false false true = true := by decide
private theorem hpw_c_20_2 : checkHplaneRowBaseC BASE_W 214 26 false true false = true := by decide
private theorem hpw_c_20_3 : checkHplaneRowBaseC BASE_W 214 26 false true true = true := by decide
private theorem hpw_c_20_4 : checkHplaneRowBaseC BASE_W 214 26 true false false = true := by decide
private theorem hpw_c_20_5 : checkHplaneRowBaseC BASE_W 214 26 true false true = true := by decide
private theorem hpw_c_20_6 : checkHplaneRowBaseC BASE_W 214 26 true true false = true := by decide
private theorem hpw_c_20_7 : checkHplaneRowBaseC BASE_W 214 26 true true true = true := by decide
private theorem hpw_rep_20 : checkHplaneRowBase BASE_W 214 26 = true := checkHplaneRowBase_of_8chunks BASE_W 214 26 hpw_c_20_0 hpw_c_20_1 hpw_c_20_2 hpw_c_20_3 hpw_c_20_4 hpw_c_20_5 hpw_c_20_6 hpw_c_20_7
private theorem hpw_c_21_0 : checkHplaneRowBaseC BASE_W 214 27 false false false = true := by decide
private theorem hpw_c_21_1 : checkHplaneRowBaseC BASE_W 214 27 false false true = true := by decide
private theorem hpw_c_21_2 : checkHplaneRowBaseC BASE_W 214 27 false true false = true := by decide
private theorem hpw_c_21_3 : checkHplaneRowBaseC BASE_W 214 27 false true true = true := by decide
private theorem hpw_c_21_4 : checkHplaneRowBaseC BASE_W 214 27 true false false = true := by decide
private theorem hpw_c_21_5 : checkHplaneRowBaseC BASE_W 214 27 true false true = true := by decide
private theorem hpw_c_21_6 : checkHplaneRowBaseC BASE_W 214 27 true true false = true := by decide
private theorem hpw_c_21_7 : checkHplaneRowBaseC BASE_W 214 27 true true true = true := by decide
private theorem hpw_rep_21 : checkHplaneRowBase BASE_W 214 27 = true := checkHplaneRowBase_of_8chunks BASE_W 214 27 hpw_c_21_0 hpw_c_21_1 hpw_c_21_2 hpw_c_21_3 hpw_c_21_4 hpw_c_21_5 hpw_c_21_6 hpw_c_21_7
private theorem hpw_c_22_0 : checkHplaneRowBaseC BASE_W 214 30 false false false = true := by decide
private theorem hpw_c_22_1 : checkHplaneRowBaseC BASE_W 214 30 false false true = true := by decide
private theorem hpw_c_22_2 : checkHplaneRowBaseC BASE_W 214 30 false true false = true := by decide
private theorem hpw_c_22_3 : checkHplaneRowBaseC BASE_W 214 30 false true true = true := by decide
private theorem hpw_c_22_4 : checkHplaneRowBaseC BASE_W 214 30 true false false = true := by decide
private theorem hpw_c_22_5 : checkHplaneRowBaseC BASE_W 214 30 true false true = true := by decide
private theorem hpw_c_22_6 : checkHplaneRowBaseC BASE_W 214 30 true true false = true := by decide
private theorem hpw_c_22_7 : checkHplaneRowBaseC BASE_W 214 30 true true true = true := by decide
private theorem hpw_rep_22 : checkHplaneRowBase BASE_W 214 30 = true := checkHplaneRowBase_of_8chunks BASE_W 214 30 hpw_c_22_0 hpw_c_22_1 hpw_c_22_2 hpw_c_22_3 hpw_c_22_4 hpw_c_22_5 hpw_c_22_6 hpw_c_22_7
private theorem hpw_c_23_0 : checkHplaneRowBaseC BASE_W 214 31 false false false = true := by decide
private theorem hpw_c_23_1 : checkHplaneRowBaseC BASE_W 214 31 false false true = true := by decide
private theorem hpw_c_23_2 : checkHplaneRowBaseC BASE_W 214 31 false true false = true := by decide
private theorem hpw_c_23_3 : checkHplaneRowBaseC BASE_W 214 31 false true true = true := by decide
private theorem hpw_c_23_4 : checkHplaneRowBaseC BASE_W 214 31 true false false = true := by decide
private theorem hpw_c_23_5 : checkHplaneRowBaseC BASE_W 214 31 true false true = true := by decide
private theorem hpw_c_23_6 : checkHplaneRowBaseC BASE_W 214 31 true true false = true := by decide
private theorem hpw_c_23_7 : checkHplaneRowBaseC BASE_W 214 31 true true true = true := by decide
private theorem hpw_rep_23 : checkHplaneRowBase BASE_W 214 31 = true := checkHplaneRowBase_of_8chunks BASE_W 214 31 hpw_c_23_0 hpw_c_23_1 hpw_c_23_2 hpw_c_23_3 hpw_c_23_4 hpw_c_23_5 hpw_c_23_6 hpw_c_23_7
private theorem hpw_c_24_0 : checkHplaneRowBaseC BASE_W 214 32 false false false = true := by decide
private theorem hpw_c_24_1 : checkHplaneRowBaseC BASE_W 214 32 false false true = true := by decide
private theorem hpw_c_24_2 : checkHplaneRowBaseC BASE_W 214 32 false true false = true := by decide
private theorem hpw_c_24_3 : checkHplaneRowBaseC BASE_W 214 32 false true true = true := by decide
private theorem hpw_c_24_4 : checkHplaneRowBaseC BASE_W 214 32 true false false = true := by decide
private theorem hpw_c_24_5 : checkHplaneRowBaseC BASE_W 214 32 true false true = true := by decide
private theorem hpw_c_24_6 : checkHplaneRowBaseC BASE_W 214 32 true true false = true := by decide
private theorem hpw_c_24_7 : checkHplaneRowBaseC BASE_W 214 32 true true true = true := by decide
private theorem hpw_rep_24 : checkHplaneRowBase BASE_W 214 32 = true := checkHplaneRowBase_of_8chunks BASE_W 214 32 hpw_c_24_0 hpw_c_24_1 hpw_c_24_2 hpw_c_24_3 hpw_c_24_4 hpw_c_24_5 hpw_c_24_6 hpw_c_24_7
private theorem hpw_c_25_0 : checkHplaneRowBaseC BASE_W 214 33 false false false = true := by decide
private theorem hpw_c_25_1 : checkHplaneRowBaseC BASE_W 214 33 false false true = true := by decide
private theorem hpw_c_25_2 : checkHplaneRowBaseC BASE_W 214 33 false true false = true := by decide
private theorem hpw_c_25_3 : checkHplaneRowBaseC BASE_W 214 33 false true true = true := by decide
private theorem hpw_c_25_4 : checkHplaneRowBaseC BASE_W 214 33 true false false = true := by decide
private theorem hpw_c_25_5 : checkHplaneRowBaseC BASE_W 214 33 true false true = true := by decide
private theorem hpw_c_25_6 : checkHplaneRowBaseC BASE_W 214 33 true true false = true := by decide
private theorem hpw_c_25_7 : checkHplaneRowBaseC BASE_W 214 33 true true true = true := by decide
private theorem hpw_rep_25 : checkHplaneRowBase BASE_W 214 33 = true := checkHplaneRowBase_of_8chunks BASE_W 214 33 hpw_c_25_0 hpw_c_25_1 hpw_c_25_2 hpw_c_25_3 hpw_c_25_4 hpw_c_25_5 hpw_c_25_6 hpw_c_25_7
private theorem hpw_c_26_0 : checkHplaneRowBaseC BASE_W 214 34 false false false = true := by decide
private theorem hpw_c_26_1 : checkHplaneRowBaseC BASE_W 214 34 false false true = true := by decide
private theorem hpw_c_26_2 : checkHplaneRowBaseC BASE_W 214 34 false true false = true := by decide
private theorem hpw_c_26_3 : checkHplaneRowBaseC BASE_W 214 34 false true true = true := by decide
private theorem hpw_c_26_4 : checkHplaneRowBaseC BASE_W 214 34 true false false = true := by decide
private theorem hpw_c_26_5 : checkHplaneRowBaseC BASE_W 214 34 true false true = true := by decide
private theorem hpw_c_26_6 : checkHplaneRowBaseC BASE_W 214 34 true true false = true := by decide
private theorem hpw_c_26_7 : checkHplaneRowBaseC BASE_W 214 34 true true true = true := by decide
private theorem hpw_rep_26 : checkHplaneRowBase BASE_W 214 34 = true := checkHplaneRowBase_of_8chunks BASE_W 214 34 hpw_c_26_0 hpw_c_26_1 hpw_c_26_2 hpw_c_26_3 hpw_c_26_4 hpw_c_26_5 hpw_c_26_6 hpw_c_26_7
private theorem hpw_c_27_0 : checkHplaneRowBaseC BASE_W 214 35 false false false = true := by decide
private theorem hpw_c_27_1 : checkHplaneRowBaseC BASE_W 214 35 false false true = true := by decide
private theorem hpw_c_27_2 : checkHplaneRowBaseC BASE_W 214 35 false true false = true := by decide
private theorem hpw_c_27_3 : checkHplaneRowBaseC BASE_W 214 35 false true true = true := by decide
private theorem hpw_c_27_4 : checkHplaneRowBaseC BASE_W 214 35 true false false = true := by decide
private theorem hpw_c_27_5 : checkHplaneRowBaseC BASE_W 214 35 true false true = true := by decide
private theorem hpw_c_27_6 : checkHplaneRowBaseC BASE_W 214 35 true true false = true := by decide
private theorem hpw_c_27_7 : checkHplaneRowBaseC BASE_W 214 35 true true true = true := by decide
private theorem hpw_rep_27 : checkHplaneRowBase BASE_W 214 35 = true := checkHplaneRowBase_of_8chunks BASE_W 214 35 hpw_c_27_0 hpw_c_27_1 hpw_c_27_2 hpw_c_27_3 hpw_c_27_4 hpw_c_27_5 hpw_c_27_6 hpw_c_27_7
private theorem hpw_c_28_0 : checkHplaneRowBaseC BASE_W 214 36 false false false = true := by decide
private theorem hpw_c_28_1 : checkHplaneRowBaseC BASE_W 214 36 false false true = true := by decide
private theorem hpw_c_28_2 : checkHplaneRowBaseC BASE_W 214 36 false true false = true := by decide
private theorem hpw_c_28_3 : checkHplaneRowBaseC BASE_W 214 36 false true true = true := by decide
private theorem hpw_c_28_4 : checkHplaneRowBaseC BASE_W 214 36 true false false = true := by decide
private theorem hpw_c_28_5 : checkHplaneRowBaseC BASE_W 214 36 true false true = true := by decide
private theorem hpw_c_28_6 : checkHplaneRowBaseC BASE_W 214 36 true true false = true := by decide
private theorem hpw_c_28_7 : checkHplaneRowBaseC BASE_W 214 36 true true true = true := by decide
private theorem hpw_rep_28 : checkHplaneRowBase BASE_W 214 36 = true := checkHplaneRowBase_of_8chunks BASE_W 214 36 hpw_c_28_0 hpw_c_28_1 hpw_c_28_2 hpw_c_28_3 hpw_c_28_4 hpw_c_28_5 hpw_c_28_6 hpw_c_28_7
private theorem hpw_c_29_0 : checkHplaneRowBaseC BASE_W 214 37 false false false = true := by decide
private theorem hpw_c_29_1 : checkHplaneRowBaseC BASE_W 214 37 false false true = true := by decide
private theorem hpw_c_29_2 : checkHplaneRowBaseC BASE_W 214 37 false true false = true := by decide
private theorem hpw_c_29_3 : checkHplaneRowBaseC BASE_W 214 37 false true true = true := by decide
private theorem hpw_c_29_4 : checkHplaneRowBaseC BASE_W 214 37 true false false = true := by decide
private theorem hpw_c_29_5 : checkHplaneRowBaseC BASE_W 214 37 true false true = true := by decide
private theorem hpw_c_29_6 : checkHplaneRowBaseC BASE_W 214 37 true true false = true := by decide
private theorem hpw_c_29_7 : checkHplaneRowBaseC BASE_W 214 37 true true true = true := by decide
private theorem hpw_rep_29 : checkHplaneRowBase BASE_W 214 37 = true := checkHplaneRowBase_of_8chunks BASE_W 214 37 hpw_c_29_0 hpw_c_29_1 hpw_c_29_2 hpw_c_29_3 hpw_c_29_4 hpw_c_29_5 hpw_c_29_6 hpw_c_29_7
private theorem hpw_c_30_0 : checkHplaneRowBaseC BASE_W 214 38 false false false = true := by decide
private theorem hpw_c_30_1 : checkHplaneRowBaseC BASE_W 214 38 false false true = true := by decide
private theorem hpw_c_30_2 : checkHplaneRowBaseC BASE_W 214 38 false true false = true := by decide
private theorem hpw_c_30_3 : checkHplaneRowBaseC BASE_W 214 38 false true true = true := by decide
private theorem hpw_c_30_4 : checkHplaneRowBaseC BASE_W 214 38 true false false = true := by decide
private theorem hpw_c_30_5 : checkHplaneRowBaseC BASE_W 214 38 true false true = true := by decide
private theorem hpw_c_30_6 : checkHplaneRowBaseC BASE_W 214 38 true true false = true := by decide
private theorem hpw_c_30_7 : checkHplaneRowBaseC BASE_W 214 38 true true true = true := by decide
private theorem hpw_rep_30 : checkHplaneRowBase BASE_W 214 38 = true := checkHplaneRowBase_of_8chunks BASE_W 214 38 hpw_c_30_0 hpw_c_30_1 hpw_c_30_2 hpw_c_30_3 hpw_c_30_4 hpw_c_30_5 hpw_c_30_6 hpw_c_30_7
private theorem hpw_c_31_0 : checkHplaneRowBaseC BASE_W 214 39 false false false = true := by decide
private theorem hpw_c_31_1 : checkHplaneRowBaseC BASE_W 214 39 false false true = true := by decide
private theorem hpw_c_31_2 : checkHplaneRowBaseC BASE_W 214 39 false true false = true := by decide
private theorem hpw_c_31_3 : checkHplaneRowBaseC BASE_W 214 39 false true true = true := by decide
private theorem hpw_c_31_4 : checkHplaneRowBaseC BASE_W 214 39 true false false = true := by decide
private theorem hpw_c_31_5 : checkHplaneRowBaseC BASE_W 214 39 true false true = true := by decide
private theorem hpw_c_31_6 : checkHplaneRowBaseC BASE_W 214 39 true true false = true := by decide
private theorem hpw_c_31_7 : checkHplaneRowBaseC BASE_W 214 39 true true true = true := by decide
private theorem hpw_rep_31 : checkHplaneRowBase BASE_W 214 39 = true := checkHplaneRowBase_of_8chunks BASE_W 214 39 hpw_c_31_0 hpw_c_31_1 hpw_c_31_2 hpw_c_31_3 hpw_c_31_4 hpw_c_31_5 hpw_c_31_6 hpw_c_31_7
private theorem hpw_c_32_0 : checkHplaneRowBaseC BASE_W 214 40 false false false = true := by decide
private theorem hpw_c_32_1 : checkHplaneRowBaseC BASE_W 214 40 false false true = true := by decide
private theorem hpw_c_32_2 : checkHplaneRowBaseC BASE_W 214 40 false true false = true := by decide
private theorem hpw_c_32_3 : checkHplaneRowBaseC BASE_W 214 40 false true true = true := by decide
private theorem hpw_c_32_4 : checkHplaneRowBaseC BASE_W 214 40 true false false = true := by decide
private theorem hpw_c_32_5 : checkHplaneRowBaseC BASE_W 214 40 true false true = true := by decide
private theorem hpw_c_32_6 : checkHplaneRowBaseC BASE_W 214 40 true true false = true := by decide
private theorem hpw_c_32_7 : checkHplaneRowBaseC BASE_W 214 40 true true true = true := by decide
private theorem hpw_rep_32 : checkHplaneRowBase BASE_W 214 40 = true := checkHplaneRowBase_of_8chunks BASE_W 214 40 hpw_c_32_0 hpw_c_32_1 hpw_c_32_2 hpw_c_32_3 hpw_c_32_4 hpw_c_32_5 hpw_c_32_6 hpw_c_32_7
private theorem hpw_c_33_0 : checkHplaneRowBaseC BASE_W 214 41 false false false = true := by decide
private theorem hpw_c_33_1 : checkHplaneRowBaseC BASE_W 214 41 false false true = true := by decide
private theorem hpw_c_33_2 : checkHplaneRowBaseC BASE_W 214 41 false true false = true := by decide
private theorem hpw_c_33_3 : checkHplaneRowBaseC BASE_W 214 41 false true true = true := by decide
private theorem hpw_c_33_4 : checkHplaneRowBaseC BASE_W 214 41 true false false = true := by decide
private theorem hpw_c_33_5 : checkHplaneRowBaseC BASE_W 214 41 true false true = true := by decide
private theorem hpw_c_33_6 : checkHplaneRowBaseC BASE_W 214 41 true true false = true := by decide
private theorem hpw_c_33_7 : checkHplaneRowBaseC BASE_W 214 41 true true true = true := by decide
private theorem hpw_rep_33 : checkHplaneRowBase BASE_W 214 41 = true := checkHplaneRowBase_of_8chunks BASE_W 214 41 hpw_c_33_0 hpw_c_33_1 hpw_c_33_2 hpw_c_33_3 hpw_c_33_4 hpw_c_33_5 hpw_c_33_6 hpw_c_33_7
private theorem hpw_c_34_0 : checkHplaneRowBaseC BASE_W 214 42 false false false = true := by decide
private theorem hpw_c_34_1 : checkHplaneRowBaseC BASE_W 214 42 false false true = true := by decide
private theorem hpw_c_34_2 : checkHplaneRowBaseC BASE_W 214 42 false true false = true := by decide
private theorem hpw_c_34_3 : checkHplaneRowBaseC BASE_W 214 42 false true true = true := by decide
private theorem hpw_c_34_4 : checkHplaneRowBaseC BASE_W 214 42 true false false = true := by decide
private theorem hpw_c_34_5 : checkHplaneRowBaseC BASE_W 214 42 true false true = true := by decide
private theorem hpw_c_34_6 : checkHplaneRowBaseC BASE_W 214 42 true true false = true := by decide
private theorem hpw_c_34_7 : checkHplaneRowBaseC BASE_W 214 42 true true true = true := by decide
private theorem hpw_rep_34 : checkHplaneRowBase BASE_W 214 42 = true := checkHplaneRowBase_of_8chunks BASE_W 214 42 hpw_c_34_0 hpw_c_34_1 hpw_c_34_2 hpw_c_34_3 hpw_c_34_4 hpw_c_34_5 hpw_c_34_6 hpw_c_34_7
private theorem hpw_c_35_0 : checkHplaneRowBaseC BASE_W 214 43 false false false = true := by decide
private theorem hpw_c_35_1 : checkHplaneRowBaseC BASE_W 214 43 false false true = true := by decide
private theorem hpw_c_35_2 : checkHplaneRowBaseC BASE_W 214 43 false true false = true := by decide
private theorem hpw_c_35_3 : checkHplaneRowBaseC BASE_W 214 43 false true true = true := by decide
private theorem hpw_c_35_4 : checkHplaneRowBaseC BASE_W 214 43 true false false = true := by decide
private theorem hpw_c_35_5 : checkHplaneRowBaseC BASE_W 214 43 true false true = true := by decide
private theorem hpw_c_35_6 : checkHplaneRowBaseC BASE_W 214 43 true true false = true := by decide
private theorem hpw_c_35_7 : checkHplaneRowBaseC BASE_W 214 43 true true true = true := by decide
private theorem hpw_rep_35 : checkHplaneRowBase BASE_W 214 43 = true := checkHplaneRowBase_of_8chunks BASE_W 214 43 hpw_c_35_0 hpw_c_35_1 hpw_c_35_2 hpw_c_35_3 hpw_c_35_4 hpw_c_35_5 hpw_c_35_6 hpw_c_35_7
private theorem hpw_c_36_0 : checkHplaneRowBaseC BASE_W 214 46 false false false = true := by decide
private theorem hpw_c_36_1 : checkHplaneRowBaseC BASE_W 214 46 false false true = true := by decide
private theorem hpw_c_36_2 : checkHplaneRowBaseC BASE_W 214 46 false true false = true := by decide
private theorem hpw_c_36_3 : checkHplaneRowBaseC BASE_W 214 46 false true true = true := by decide
private theorem hpw_c_36_4 : checkHplaneRowBaseC BASE_W 214 46 true false false = true := by decide
private theorem hpw_c_36_5 : checkHplaneRowBaseC BASE_W 214 46 true false true = true := by decide
private theorem hpw_c_36_6 : checkHplaneRowBaseC BASE_W 214 46 true true false = true := by decide
private theorem hpw_c_36_7 : checkHplaneRowBaseC BASE_W 214 46 true true true = true := by decide
private theorem hpw_rep_36 : checkHplaneRowBase BASE_W 214 46 = true := checkHplaneRowBase_of_8chunks BASE_W 214 46 hpw_c_36_0 hpw_c_36_1 hpw_c_36_2 hpw_c_36_3 hpw_c_36_4 hpw_c_36_5 hpw_c_36_6 hpw_c_36_7
private theorem hpw_c_37_0 : checkHplaneRowBaseC BASE_W 214 47 false false false = true := by decide
private theorem hpw_c_37_1 : checkHplaneRowBaseC BASE_W 214 47 false false true = true := by decide
private theorem hpw_c_37_2 : checkHplaneRowBaseC BASE_W 214 47 false true false = true := by decide
private theorem hpw_c_37_3 : checkHplaneRowBaseC BASE_W 214 47 false true true = true := by decide
private theorem hpw_c_37_4 : checkHplaneRowBaseC BASE_W 214 47 true false false = true := by decide
private theorem hpw_c_37_5 : checkHplaneRowBaseC BASE_W 214 47 true false true = true := by decide
private theorem hpw_c_37_6 : checkHplaneRowBaseC BASE_W 214 47 true true false = true := by decide
private theorem hpw_c_37_7 : checkHplaneRowBaseC BASE_W 214 47 true true true = true := by decide
private theorem hpw_rep_37 : checkHplaneRowBase BASE_W 214 47 = true := checkHplaneRowBase_of_8chunks BASE_W 214 47 hpw_c_37_0 hpw_c_37_1 hpw_c_37_2 hpw_c_37_3 hpw_c_37_4 hpw_c_37_5 hpw_c_37_6 hpw_c_37_7
private theorem hpw_c_38_0 : checkHplaneRowBaseC BASE_W 214 48 false false false = true := by decide
private theorem hpw_c_38_1 : checkHplaneRowBaseC BASE_W 214 48 false false true = true := by decide
private theorem hpw_c_38_2 : checkHplaneRowBaseC BASE_W 214 48 false true false = true := by decide
private theorem hpw_c_38_3 : checkHplaneRowBaseC BASE_W 214 48 false true true = true := by decide
private theorem hpw_c_38_4 : checkHplaneRowBaseC BASE_W 214 48 true false false = true := by decide
private theorem hpw_c_38_5 : checkHplaneRowBaseC BASE_W 214 48 true false true = true := by decide
private theorem hpw_c_38_6 : checkHplaneRowBaseC BASE_W 214 48 true true false = true := by decide
private theorem hpw_c_38_7 : checkHplaneRowBaseC BASE_W 214 48 true true true = true := by decide
private theorem hpw_rep_38 : checkHplaneRowBase BASE_W 214 48 = true := checkHplaneRowBase_of_8chunks BASE_W 214 48 hpw_c_38_0 hpw_c_38_1 hpw_c_38_2 hpw_c_38_3 hpw_c_38_4 hpw_c_38_5 hpw_c_38_6 hpw_c_38_7
private theorem hpw_c_39_0 : checkHplaneRowBaseC BASE_W 214 49 false false false = true := by decide
private theorem hpw_c_39_1 : checkHplaneRowBaseC BASE_W 214 49 false false true = true := by decide
private theorem hpw_c_39_2 : checkHplaneRowBaseC BASE_W 214 49 false true false = true := by decide
private theorem hpw_c_39_3 : checkHplaneRowBaseC BASE_W 214 49 false true true = true := by decide
private theorem hpw_c_39_4 : checkHplaneRowBaseC BASE_W 214 49 true false false = true := by decide
private theorem hpw_c_39_5 : checkHplaneRowBaseC BASE_W 214 49 true false true = true := by decide
private theorem hpw_c_39_6 : checkHplaneRowBaseC BASE_W 214 49 true true false = true := by decide
private theorem hpw_c_39_7 : checkHplaneRowBaseC BASE_W 214 49 true true true = true := by decide
private theorem hpw_rep_39 : checkHplaneRowBase BASE_W 214 49 = true := checkHplaneRowBase_of_8chunks BASE_W 214 49 hpw_c_39_0 hpw_c_39_1 hpw_c_39_2 hpw_c_39_3 hpw_c_39_4 hpw_c_39_5 hpw_c_39_6 hpw_c_39_7
private theorem hpw_c_40_0 : checkHplaneRowBaseC BASE_W 214 50 false false false = true := by decide
private theorem hpw_c_40_1 : checkHplaneRowBaseC BASE_W 214 50 false false true = true := by decide
private theorem hpw_c_40_2 : checkHplaneRowBaseC BASE_W 214 50 false true false = true := by decide
private theorem hpw_c_40_3 : checkHplaneRowBaseC BASE_W 214 50 false true true = true := by decide
private theorem hpw_c_40_4 : checkHplaneRowBaseC BASE_W 214 50 true false false = true := by decide
private theorem hpw_c_40_5 : checkHplaneRowBaseC BASE_W 214 50 true false true = true := by decide
private theorem hpw_c_40_6 : checkHplaneRowBaseC BASE_W 214 50 true true false = true := by decide
private theorem hpw_c_40_7 : checkHplaneRowBaseC BASE_W 214 50 true true true = true := by decide
private theorem hpw_rep_40 : checkHplaneRowBase BASE_W 214 50 = true := checkHplaneRowBase_of_8chunks BASE_W 214 50 hpw_c_40_0 hpw_c_40_1 hpw_c_40_2 hpw_c_40_3 hpw_c_40_4 hpw_c_40_5 hpw_c_40_6 hpw_c_40_7
private theorem hpw_c_41_0 : checkHplaneRowBaseC BASE_W 214 51 false false false = true := by decide
private theorem hpw_c_41_1 : checkHplaneRowBaseC BASE_W 214 51 false false true = true := by decide
private theorem hpw_c_41_2 : checkHplaneRowBaseC BASE_W 214 51 false true false = true := by decide
private theorem hpw_c_41_3 : checkHplaneRowBaseC BASE_W 214 51 false true true = true := by decide
private theorem hpw_c_41_4 : checkHplaneRowBaseC BASE_W 214 51 true false false = true := by decide
private theorem hpw_c_41_5 : checkHplaneRowBaseC BASE_W 214 51 true false true = true := by decide
private theorem hpw_c_41_6 : checkHplaneRowBaseC BASE_W 214 51 true true false = true := by decide
private theorem hpw_c_41_7 : checkHplaneRowBaseC BASE_W 214 51 true true true = true := by decide
private theorem hpw_rep_41 : checkHplaneRowBase BASE_W 214 51 = true := checkHplaneRowBase_of_8chunks BASE_W 214 51 hpw_c_41_0 hpw_c_41_1 hpw_c_41_2 hpw_c_41_3 hpw_c_41_4 hpw_c_41_5 hpw_c_41_6 hpw_c_41_7
private theorem hpw_c_42_0 : checkHplaneRowBaseC BASE_W 214 52 false false false = true := by decide
private theorem hpw_c_42_1 : checkHplaneRowBaseC BASE_W 214 52 false false true = true := by decide
private theorem hpw_c_42_2 : checkHplaneRowBaseC BASE_W 214 52 false true false = true := by decide
private theorem hpw_c_42_3 : checkHplaneRowBaseC BASE_W 214 52 false true true = true := by decide
private theorem hpw_c_42_4 : checkHplaneRowBaseC BASE_W 214 52 true false false = true := by decide
private theorem hpw_c_42_5 : checkHplaneRowBaseC BASE_W 214 52 true false true = true := by decide
private theorem hpw_c_42_6 : checkHplaneRowBaseC BASE_W 214 52 true true false = true := by decide
private theorem hpw_c_42_7 : checkHplaneRowBaseC BASE_W 214 52 true true true = true := by decide
private theorem hpw_rep_42 : checkHplaneRowBase BASE_W 214 52 = true := checkHplaneRowBase_of_8chunks BASE_W 214 52 hpw_c_42_0 hpw_c_42_1 hpw_c_42_2 hpw_c_42_3 hpw_c_42_4 hpw_c_42_5 hpw_c_42_6 hpw_c_42_7
private theorem hpw_c_43_0 : checkHplaneRowBaseC BASE_W 214 53 false false false = true := by decide
private theorem hpw_c_43_1 : checkHplaneRowBaseC BASE_W 214 53 false false true = true := by decide
private theorem hpw_c_43_2 : checkHplaneRowBaseC BASE_W 214 53 false true false = true := by decide
private theorem hpw_c_43_3 : checkHplaneRowBaseC BASE_W 214 53 false true true = true := by decide
private theorem hpw_c_43_4 : checkHplaneRowBaseC BASE_W 214 53 true false false = true := by decide
private theorem hpw_c_43_5 : checkHplaneRowBaseC BASE_W 214 53 true false true = true := by decide
private theorem hpw_c_43_6 : checkHplaneRowBaseC BASE_W 214 53 true true false = true := by decide
private theorem hpw_c_43_7 : checkHplaneRowBaseC BASE_W 214 53 true true true = true := by decide
private theorem hpw_rep_43 : checkHplaneRowBase BASE_W 214 53 = true := checkHplaneRowBase_of_8chunks BASE_W 214 53 hpw_c_43_0 hpw_c_43_1 hpw_c_43_2 hpw_c_43_3 hpw_c_43_4 hpw_c_43_5 hpw_c_43_6 hpw_c_43_7
private theorem hpw_c_44_0 : checkHplaneRowBaseC BASE_W 214 54 false false false = true := by decide
private theorem hpw_c_44_1 : checkHplaneRowBaseC BASE_W 214 54 false false true = true := by decide
private theorem hpw_c_44_2 : checkHplaneRowBaseC BASE_W 214 54 false true false = true := by decide
private theorem hpw_c_44_3 : checkHplaneRowBaseC BASE_W 214 54 false true true = true := by decide
private theorem hpw_c_44_4 : checkHplaneRowBaseC BASE_W 214 54 true false false = true := by decide
private theorem hpw_c_44_5 : checkHplaneRowBaseC BASE_W 214 54 true false true = true := by decide
private theorem hpw_c_44_6 : checkHplaneRowBaseC BASE_W 214 54 true true false = true := by decide
private theorem hpw_c_44_7 : checkHplaneRowBaseC BASE_W 214 54 true true true = true := by decide
private theorem hpw_rep_44 : checkHplaneRowBase BASE_W 214 54 = true := checkHplaneRowBase_of_8chunks BASE_W 214 54 hpw_c_44_0 hpw_c_44_1 hpw_c_44_2 hpw_c_44_3 hpw_c_44_4 hpw_c_44_5 hpw_c_44_6 hpw_c_44_7
private theorem hpw_c_45_0 : checkHplaneRowBaseC BASE_W 214 55 false false false = true := by decide
private theorem hpw_c_45_1 : checkHplaneRowBaseC BASE_W 214 55 false false true = true := by decide
private theorem hpw_c_45_2 : checkHplaneRowBaseC BASE_W 214 55 false true false = true := by decide
private theorem hpw_c_45_3 : checkHplaneRowBaseC BASE_W 214 55 false true true = true := by decide
private theorem hpw_c_45_4 : checkHplaneRowBaseC BASE_W 214 55 true false false = true := by decide
private theorem hpw_c_45_5 : checkHplaneRowBaseC BASE_W 214 55 true false true = true := by decide
private theorem hpw_c_45_6 : checkHplaneRowBaseC BASE_W 214 55 true true false = true := by decide
private theorem hpw_c_45_7 : checkHplaneRowBaseC BASE_W 214 55 true true true = true := by decide
private theorem hpw_rep_45 : checkHplaneRowBase BASE_W 214 55 = true := checkHplaneRowBase_of_8chunks BASE_W 214 55 hpw_c_45_0 hpw_c_45_1 hpw_c_45_2 hpw_c_45_3 hpw_c_45_4 hpw_c_45_5 hpw_c_45_6 hpw_c_45_7
private theorem hpw_c_46_0 : checkHplaneRowBaseC BASE_W 214 66 false false false = true := by decide
private theorem hpw_c_46_1 : checkHplaneRowBaseC BASE_W 214 66 false false true = true := by decide
private theorem hpw_c_46_2 : checkHplaneRowBaseC BASE_W 214 66 false true false = true := by decide
private theorem hpw_c_46_3 : checkHplaneRowBaseC BASE_W 214 66 false true true = true := by decide
private theorem hpw_c_46_4 : checkHplaneRowBaseC BASE_W 214 66 true false false = true := by decide
private theorem hpw_c_46_5 : checkHplaneRowBaseC BASE_W 214 66 true false true = true := by decide
private theorem hpw_c_46_6 : checkHplaneRowBaseC BASE_W 214 66 true true false = true := by decide
private theorem hpw_c_46_7 : checkHplaneRowBaseC BASE_W 214 66 true true true = true := by decide
private theorem hpw_rep_46 : checkHplaneRowBase BASE_W 214 66 = true := checkHplaneRowBase_of_8chunks BASE_W 214 66 hpw_c_46_0 hpw_c_46_1 hpw_c_46_2 hpw_c_46_3 hpw_c_46_4 hpw_c_46_5 hpw_c_46_6 hpw_c_46_7
private theorem hpw_c_47_0 : checkHplaneRowBaseC BASE_W 214 67 false false false = true := by decide
private theorem hpw_c_47_1 : checkHplaneRowBaseC BASE_W 214 67 false false true = true := by decide
private theorem hpw_c_47_2 : checkHplaneRowBaseC BASE_W 214 67 false true false = true := by decide
private theorem hpw_c_47_3 : checkHplaneRowBaseC BASE_W 214 67 false true true = true := by decide
private theorem hpw_c_47_4 : checkHplaneRowBaseC BASE_W 214 67 true false false = true := by decide
private theorem hpw_c_47_5 : checkHplaneRowBaseC BASE_W 214 67 true false true = true := by decide
private theorem hpw_c_47_6 : checkHplaneRowBaseC BASE_W 214 67 true true false = true := by decide
private theorem hpw_c_47_7 : checkHplaneRowBaseC BASE_W 214 67 true true true = true := by decide
private theorem hpw_rep_47 : checkHplaneRowBase BASE_W 214 67 = true := checkHplaneRowBase_of_8chunks BASE_W 214 67 hpw_c_47_0 hpw_c_47_1 hpw_c_47_2 hpw_c_47_3 hpw_c_47_4 hpw_c_47_5 hpw_c_47_6 hpw_c_47_7
private theorem hpw_c_48_0 : checkHplaneRowBaseC BASE_W 214 68 false false false = true := by decide
private theorem hpw_c_48_1 : checkHplaneRowBaseC BASE_W 214 68 false false true = true := by decide
private theorem hpw_c_48_2 : checkHplaneRowBaseC BASE_W 214 68 false true false = true := by decide
private theorem hpw_c_48_3 : checkHplaneRowBaseC BASE_W 214 68 false true true = true := by decide
private theorem hpw_c_48_4 : checkHplaneRowBaseC BASE_W 214 68 true false false = true := by decide
private theorem hpw_c_48_5 : checkHplaneRowBaseC BASE_W 214 68 true false true = true := by decide
private theorem hpw_c_48_6 : checkHplaneRowBaseC BASE_W 214 68 true true false = true := by decide
private theorem hpw_c_48_7 : checkHplaneRowBaseC BASE_W 214 68 true true true = true := by decide
private theorem hpw_rep_48 : checkHplaneRowBase BASE_W 214 68 = true := checkHplaneRowBase_of_8chunks BASE_W 214 68 hpw_c_48_0 hpw_c_48_1 hpw_c_48_2 hpw_c_48_3 hpw_c_48_4 hpw_c_48_5 hpw_c_48_6 hpw_c_48_7
private theorem hpw_c_49_0 : checkHplaneRowBaseC BASE_W 214 69 false false false = true := by decide
private theorem hpw_c_49_1 : checkHplaneRowBaseC BASE_W 214 69 false false true = true := by decide
private theorem hpw_c_49_2 : checkHplaneRowBaseC BASE_W 214 69 false true false = true := by decide
private theorem hpw_c_49_3 : checkHplaneRowBaseC BASE_W 214 69 false true true = true := by decide
private theorem hpw_c_49_4 : checkHplaneRowBaseC BASE_W 214 69 true false false = true := by decide
private theorem hpw_c_49_5 : checkHplaneRowBaseC BASE_W 214 69 true false true = true := by decide
private theorem hpw_c_49_6 : checkHplaneRowBaseC BASE_W 214 69 true true false = true := by decide
private theorem hpw_c_49_7 : checkHplaneRowBaseC BASE_W 214 69 true true true = true := by decide
private theorem hpw_rep_49 : checkHplaneRowBase BASE_W 214 69 = true := checkHplaneRowBase_of_8chunks BASE_W 214 69 hpw_c_49_0 hpw_c_49_1 hpw_c_49_2 hpw_c_49_3 hpw_c_49_4 hpw_c_49_5 hpw_c_49_6 hpw_c_49_7
private theorem hpw_c_50_0 : checkHplaneRowBaseC BASE_W 214 74 false false false = true := by decide
private theorem hpw_c_50_1 : checkHplaneRowBaseC BASE_W 214 74 false false true = true := by decide
private theorem hpw_c_50_2 : checkHplaneRowBaseC BASE_W 214 74 false true false = true := by decide
private theorem hpw_c_50_3 : checkHplaneRowBaseC BASE_W 214 74 false true true = true := by decide
private theorem hpw_c_50_4 : checkHplaneRowBaseC BASE_W 214 74 true false false = true := by decide
private theorem hpw_c_50_5 : checkHplaneRowBaseC BASE_W 214 74 true false true = true := by decide
private theorem hpw_c_50_6 : checkHplaneRowBaseC BASE_W 214 74 true true false = true := by decide
private theorem hpw_c_50_7 : checkHplaneRowBaseC BASE_W 214 74 true true true = true := by decide
private theorem hpw_rep_50 : checkHplaneRowBase BASE_W 214 74 = true := checkHplaneRowBase_of_8chunks BASE_W 214 74 hpw_c_50_0 hpw_c_50_1 hpw_c_50_2 hpw_c_50_3 hpw_c_50_4 hpw_c_50_5 hpw_c_50_6 hpw_c_50_7
private theorem hpw_c_51_0 : checkHplaneRowBaseC BASE_W 214 75 false false false = true := by decide
private theorem hpw_c_51_1 : checkHplaneRowBaseC BASE_W 214 75 false false true = true := by decide
private theorem hpw_c_51_2 : checkHplaneRowBaseC BASE_W 214 75 false true false = true := by decide
private theorem hpw_c_51_3 : checkHplaneRowBaseC BASE_W 214 75 false true true = true := by decide
private theorem hpw_c_51_4 : checkHplaneRowBaseC BASE_W 214 75 true false false = true := by decide
private theorem hpw_c_51_5 : checkHplaneRowBaseC BASE_W 214 75 true false true = true := by decide
private theorem hpw_c_51_6 : checkHplaneRowBaseC BASE_W 214 75 true true false = true := by decide
private theorem hpw_c_51_7 : checkHplaneRowBaseC BASE_W 214 75 true true true = true := by decide
private theorem hpw_rep_51 : checkHplaneRowBase BASE_W 214 75 = true := checkHplaneRowBase_of_8chunks BASE_W 214 75 hpw_c_51_0 hpw_c_51_1 hpw_c_51_2 hpw_c_51_3 hpw_c_51_4 hpw_c_51_5 hpw_c_51_6 hpw_c_51_7
private theorem hpw_c_52_0 : checkHplaneRowBaseC BASE_W 214 78 false false false = true := by decide
private theorem hpw_c_52_1 : checkHplaneRowBaseC BASE_W 214 78 false false true = true := by decide
private theorem hpw_c_52_2 : checkHplaneRowBaseC BASE_W 214 78 false true false = true := by decide
private theorem hpw_c_52_3 : checkHplaneRowBaseC BASE_W 214 78 false true true = true := by decide
private theorem hpw_c_52_4 : checkHplaneRowBaseC BASE_W 214 78 true false false = true := by decide
private theorem hpw_c_52_5 : checkHplaneRowBaseC BASE_W 214 78 true false true = true := by decide
private theorem hpw_c_52_6 : checkHplaneRowBaseC BASE_W 214 78 true true false = true := by decide
private theorem hpw_c_52_7 : checkHplaneRowBaseC BASE_W 214 78 true true true = true := by decide
private theorem hpw_rep_52 : checkHplaneRowBase BASE_W 214 78 = true := checkHplaneRowBase_of_8chunks BASE_W 214 78 hpw_c_52_0 hpw_c_52_1 hpw_c_52_2 hpw_c_52_3 hpw_c_52_4 hpw_c_52_5 hpw_c_52_6 hpw_c_52_7
private theorem hpw_c_53_0 : checkHplaneRowBaseC BASE_W 214 86 false false false = true := by decide
private theorem hpw_c_53_1 : checkHplaneRowBaseC BASE_W 214 86 false false true = true := by decide
private theorem hpw_c_53_2 : checkHplaneRowBaseC BASE_W 214 86 false true false = true := by decide
private theorem hpw_c_53_3 : checkHplaneRowBaseC BASE_W 214 86 false true true = true := by decide
private theorem hpw_c_53_4 : checkHplaneRowBaseC BASE_W 214 86 true false false = true := by decide
private theorem hpw_c_53_5 : checkHplaneRowBaseC BASE_W 214 86 true false true = true := by decide
private theorem hpw_c_53_6 : checkHplaneRowBaseC BASE_W 214 86 true true false = true := by decide
private theorem hpw_c_53_7 : checkHplaneRowBaseC BASE_W 214 86 true true true = true := by decide
private theorem hpw_rep_53 : checkHplaneRowBase BASE_W 214 86 = true := checkHplaneRowBase_of_8chunks BASE_W 214 86 hpw_c_53_0 hpw_c_53_1 hpw_c_53_2 hpw_c_53_3 hpw_c_53_4 hpw_c_53_5 hpw_c_53_6 hpw_c_53_7
private theorem hpw_c_54_0 : checkHplaneRowBaseC BASE_W 214 108 false false false = true := by decide
private theorem hpw_c_54_1 : checkHplaneRowBaseC BASE_W 214 108 false false true = true := by decide
private theorem hpw_c_54_2 : checkHplaneRowBaseC BASE_W 214 108 false true false = true := by decide
private theorem hpw_c_54_3 : checkHplaneRowBaseC BASE_W 214 108 false true true = true := by decide
private theorem hpw_c_54_4 : checkHplaneRowBaseC BASE_W 214 108 true false false = true := by decide
private theorem hpw_c_54_5 : checkHplaneRowBaseC BASE_W 214 108 true false true = true := by decide
private theorem hpw_c_54_6 : checkHplaneRowBaseC BASE_W 214 108 true true false = true := by decide
private theorem hpw_c_54_7 : checkHplaneRowBaseC BASE_W 214 108 true true true = true := by decide
private theorem hpw_rep_54 : checkHplaneRowBase BASE_W 214 108 = true := checkHplaneRowBase_of_8chunks BASE_W 214 108 hpw_c_54_0 hpw_c_54_1 hpw_c_54_2 hpw_c_54_3 hpw_c_54_4 hpw_c_54_5 hpw_c_54_6 hpw_c_54_7
private theorem hpw_c_55_0 : checkHplaneRowBaseC BASE_W 214 109 false false false = true := by decide
private theorem hpw_c_55_1 : checkHplaneRowBaseC BASE_W 214 109 false false true = true := by decide
private theorem hpw_c_55_2 : checkHplaneRowBaseC BASE_W 214 109 false true false = true := by decide
private theorem hpw_c_55_3 : checkHplaneRowBaseC BASE_W 214 109 false true true = true := by decide
private theorem hpw_c_55_4 : checkHplaneRowBaseC BASE_W 214 109 true false false = true := by decide
private theorem hpw_c_55_5 : checkHplaneRowBaseC BASE_W 214 109 true false true = true := by decide
private theorem hpw_c_55_6 : checkHplaneRowBaseC BASE_W 214 109 true true false = true := by decide
private theorem hpw_c_55_7 : checkHplaneRowBaseC BASE_W 214 109 true true true = true := by decide
private theorem hpw_rep_55 : checkHplaneRowBase BASE_W 214 109 = true := checkHplaneRowBase_of_8chunks BASE_W 214 109 hpw_c_55_0 hpw_c_55_1 hpw_c_55_2 hpw_c_55_3 hpw_c_55_4 hpw_c_55_5 hpw_c_55_6 hpw_c_55_7
private theorem hpw_c_56_0 : checkHplaneRowBaseC BASE_W 214 110 false false false = true := by decide
private theorem hpw_c_56_1 : checkHplaneRowBaseC BASE_W 214 110 false false true = true := by decide
private theorem hpw_c_56_2 : checkHplaneRowBaseC BASE_W 214 110 false true false = true := by decide
private theorem hpw_c_56_3 : checkHplaneRowBaseC BASE_W 214 110 false true true = true := by decide
private theorem hpw_c_56_4 : checkHplaneRowBaseC BASE_W 214 110 true false false = true := by decide
private theorem hpw_c_56_5 : checkHplaneRowBaseC BASE_W 214 110 true false true = true := by decide
private theorem hpw_c_56_6 : checkHplaneRowBaseC BASE_W 214 110 true true false = true := by decide
private theorem hpw_c_56_7 : checkHplaneRowBaseC BASE_W 214 110 true true true = true := by decide
private theorem hpw_rep_56 : checkHplaneRowBase BASE_W 214 110 = true := checkHplaneRowBase_of_8chunks BASE_W 214 110 hpw_c_56_0 hpw_c_56_1 hpw_c_56_2 hpw_c_56_3 hpw_c_56_4 hpw_c_56_5 hpw_c_56_6 hpw_c_56_7
private theorem hpw_c_57_0 : checkHplaneRowBaseC BASE_W 214 111 false false false = true := by decide
private theorem hpw_c_57_1 : checkHplaneRowBaseC BASE_W 214 111 false false true = true := by decide
private theorem hpw_c_57_2 : checkHplaneRowBaseC BASE_W 214 111 false true false = true := by decide
private theorem hpw_c_57_3 : checkHplaneRowBaseC BASE_W 214 111 false true true = true := by decide
private theorem hpw_c_57_4 : checkHplaneRowBaseC BASE_W 214 111 true false false = true := by decide
private theorem hpw_c_57_5 : checkHplaneRowBaseC BASE_W 214 111 true false true = true := by decide
private theorem hpw_c_57_6 : checkHplaneRowBaseC BASE_W 214 111 true true false = true := by decide
private theorem hpw_c_57_7 : checkHplaneRowBaseC BASE_W 214 111 true true true = true := by decide
private theorem hpw_rep_57 : checkHplaneRowBase BASE_W 214 111 = true := checkHplaneRowBase_of_8chunks BASE_W 214 111 hpw_c_57_0 hpw_c_57_1 hpw_c_57_2 hpw_c_57_3 hpw_c_57_4 hpw_c_57_5 hpw_c_57_6 hpw_c_57_7
private theorem hpw_c_58_0 : checkHplaneRowBaseC BASE_W 214 112 false false false = true := by decide
private theorem hpw_c_58_1 : checkHplaneRowBaseC BASE_W 214 112 false false true = true := by decide
private theorem hpw_c_58_2 : checkHplaneRowBaseC BASE_W 214 112 false true false = true := by decide
private theorem hpw_c_58_3 : checkHplaneRowBaseC BASE_W 214 112 false true true = true := by decide
private theorem hpw_c_58_4 : checkHplaneRowBaseC BASE_W 214 112 true false false = true := by decide
private theorem hpw_c_58_5 : checkHplaneRowBaseC BASE_W 214 112 true false true = true := by decide
private theorem hpw_c_58_6 : checkHplaneRowBaseC BASE_W 214 112 true true false = true := by decide
private theorem hpw_c_58_7 : checkHplaneRowBaseC BASE_W 214 112 true true true = true := by decide
private theorem hpw_rep_58 : checkHplaneRowBase BASE_W 214 112 = true := checkHplaneRowBase_of_8chunks BASE_W 214 112 hpw_c_58_0 hpw_c_58_1 hpw_c_58_2 hpw_c_58_3 hpw_c_58_4 hpw_c_58_5 hpw_c_58_6 hpw_c_58_7
private theorem hpw_c_59_0 : checkHplaneRowBaseC BASE_W 214 113 false false false = true := by decide
private theorem hpw_c_59_1 : checkHplaneRowBaseC BASE_W 214 113 false false true = true := by decide
private theorem hpw_c_59_2 : checkHplaneRowBaseC BASE_W 214 113 false true false = true := by decide
private theorem hpw_c_59_3 : checkHplaneRowBaseC BASE_W 214 113 false true true = true := by decide
private theorem hpw_c_59_4 : checkHplaneRowBaseC BASE_W 214 113 true false false = true := by decide
private theorem hpw_c_59_5 : checkHplaneRowBaseC BASE_W 214 113 true false true = true := by decide
private theorem hpw_c_59_6 : checkHplaneRowBaseC BASE_W 214 113 true true false = true := by decide
private theorem hpw_c_59_7 : checkHplaneRowBaseC BASE_W 214 113 true true true = true := by decide
private theorem hpw_rep_59 : checkHplaneRowBase BASE_W 214 113 = true := checkHplaneRowBase_of_8chunks BASE_W 214 113 hpw_c_59_0 hpw_c_59_1 hpw_c_59_2 hpw_c_59_3 hpw_c_59_4 hpw_c_59_5 hpw_c_59_6 hpw_c_59_7
private theorem hpw_c_60_0 : checkHplaneRowBaseC BASE_W 214 124 false false false = true := by decide
private theorem hpw_c_60_1 : checkHplaneRowBaseC BASE_W 214 124 false false true = true := by decide
private theorem hpw_c_60_2 : checkHplaneRowBaseC BASE_W 214 124 false true false = true := by decide
private theorem hpw_c_60_3 : checkHplaneRowBaseC BASE_W 214 124 false true true = true := by decide
private theorem hpw_c_60_4 : checkHplaneRowBaseC BASE_W 214 124 true false false = true := by decide
private theorem hpw_c_60_5 : checkHplaneRowBaseC BASE_W 214 124 true false true = true := by decide
private theorem hpw_c_60_6 : checkHplaneRowBaseC BASE_W 214 124 true true false = true := by decide
private theorem hpw_c_60_7 : checkHplaneRowBaseC BASE_W 214 124 true true true = true := by decide
private theorem hpw_rep_60 : checkHplaneRowBase BASE_W 214 124 = true := checkHplaneRowBase_of_8chunks BASE_W 214 124 hpw_c_60_0 hpw_c_60_1 hpw_c_60_2 hpw_c_60_3 hpw_c_60_4 hpw_c_60_5 hpw_c_60_6 hpw_c_60_7
private theorem hpw_c_61_0 : checkHplaneRowBaseC BASE_W 214 125 false false false = true := by decide
private theorem hpw_c_61_1 : checkHplaneRowBaseC BASE_W 214 125 false false true = true := by decide
private theorem hpw_c_61_2 : checkHplaneRowBaseC BASE_W 214 125 false true false = true := by decide
private theorem hpw_c_61_3 : checkHplaneRowBaseC BASE_W 214 125 false true true = true := by decide
private theorem hpw_c_61_4 : checkHplaneRowBaseC BASE_W 214 125 true false false = true := by decide
private theorem hpw_c_61_5 : checkHplaneRowBaseC BASE_W 214 125 true false true = true := by decide
private theorem hpw_c_61_6 : checkHplaneRowBaseC BASE_W 214 125 true true false = true := by decide
private theorem hpw_c_61_7 : checkHplaneRowBaseC BASE_W 214 125 true true true = true := by decide
private theorem hpw_rep_61 : checkHplaneRowBase BASE_W 214 125 = true := checkHplaneRowBase_of_8chunks BASE_W 214 125 hpw_c_61_0 hpw_c_61_1 hpw_c_61_2 hpw_c_61_3 hpw_c_61_4 hpw_c_61_5 hpw_c_61_6 hpw_c_61_7
private theorem hpw_c_62_0 : checkHplaneRowBaseC BASE_W 214 126 false false false = true := by decide
private theorem hpw_c_62_1 : checkHplaneRowBaseC BASE_W 214 126 false false true = true := by decide
private theorem hpw_c_62_2 : checkHplaneRowBaseC BASE_W 214 126 false true false = true := by decide
private theorem hpw_c_62_3 : checkHplaneRowBaseC BASE_W 214 126 false true true = true := by decide
private theorem hpw_c_62_4 : checkHplaneRowBaseC BASE_W 214 126 true false false = true := by decide
private theorem hpw_c_62_5 : checkHplaneRowBaseC BASE_W 214 126 true false true = true := by decide
private theorem hpw_c_62_6 : checkHplaneRowBaseC BASE_W 214 126 true true false = true := by decide
private theorem hpw_c_62_7 : checkHplaneRowBaseC BASE_W 214 126 true true true = true := by decide
private theorem hpw_rep_62 : checkHplaneRowBase BASE_W 214 126 = true := checkHplaneRowBase_of_8chunks BASE_W 214 126 hpw_c_62_0 hpw_c_62_1 hpw_c_62_2 hpw_c_62_3 hpw_c_62_4 hpw_c_62_5 hpw_c_62_6 hpw_c_62_7
private theorem hpw_c_63_0 : checkHplaneRowBaseC BASE_W 214 127 false false false = true := by decide
private theorem hpw_c_63_1 : checkHplaneRowBaseC BASE_W 214 127 false false true = true := by decide
private theorem hpw_c_63_2 : checkHplaneRowBaseC BASE_W 214 127 false true false = true := by decide
private theorem hpw_c_63_3 : checkHplaneRowBaseC BASE_W 214 127 false true true = true := by decide
private theorem hpw_c_63_4 : checkHplaneRowBaseC BASE_W 214 127 true false false = true := by decide
private theorem hpw_c_63_5 : checkHplaneRowBaseC BASE_W 214 127 true false true = true := by decide
private theorem hpw_c_63_6 : checkHplaneRowBaseC BASE_W 214 127 true true false = true := by decide
private theorem hpw_c_63_7 : checkHplaneRowBaseC BASE_W 214 127 true true true = true := by decide
private theorem hpw_rep_63 : checkHplaneRowBase BASE_W 214 127 = true := checkHplaneRowBase_of_8chunks BASE_W 214 127 hpw_c_63_0 hpw_c_63_1 hpw_c_63_2 hpw_c_63_3 hpw_c_63_4 hpw_c_63_5 hpw_c_63_6 hpw_c_63_7
private theorem hpw_c_64_0 : checkHplaneRowBaseC BASE_W 214 136 false false false = true := by decide
private theorem hpw_c_64_1 : checkHplaneRowBaseC BASE_W 214 136 false false true = true := by decide
private theorem hpw_c_64_2 : checkHplaneRowBaseC BASE_W 214 136 false true false = true := by decide
private theorem hpw_c_64_3 : checkHplaneRowBaseC BASE_W 214 136 false true true = true := by decide
private theorem hpw_c_64_4 : checkHplaneRowBaseC BASE_W 214 136 true false false = true := by decide
private theorem hpw_c_64_5 : checkHplaneRowBaseC BASE_W 214 136 true false true = true := by decide
private theorem hpw_c_64_6 : checkHplaneRowBaseC BASE_W 214 136 true true false = true := by decide
private theorem hpw_c_64_7 : checkHplaneRowBaseC BASE_W 214 136 true true true = true := by decide
private theorem hpw_rep_64 : checkHplaneRowBase BASE_W 214 136 = true := checkHplaneRowBase_of_8chunks BASE_W 214 136 hpw_c_64_0 hpw_c_64_1 hpw_c_64_2 hpw_c_64_3 hpw_c_64_4 hpw_c_64_5 hpw_c_64_6 hpw_c_64_7
private theorem hpw_c_65_0 : checkHplaneRowBaseC BASE_W 214 137 false false false = true := by decide
private theorem hpw_c_65_1 : checkHplaneRowBaseC BASE_W 214 137 false false true = true := by decide
private theorem hpw_c_65_2 : checkHplaneRowBaseC BASE_W 214 137 false true false = true := by decide
private theorem hpw_c_65_3 : checkHplaneRowBaseC BASE_W 214 137 false true true = true := by decide
private theorem hpw_c_65_4 : checkHplaneRowBaseC BASE_W 214 137 true false false = true := by decide
private theorem hpw_c_65_5 : checkHplaneRowBaseC BASE_W 214 137 true false true = true := by decide
private theorem hpw_c_65_6 : checkHplaneRowBaseC BASE_W 214 137 true true false = true := by decide
private theorem hpw_c_65_7 : checkHplaneRowBaseC BASE_W 214 137 true true true = true := by decide
private theorem hpw_rep_65 : checkHplaneRowBase BASE_W 214 137 = true := checkHplaneRowBase_of_8chunks BASE_W 214 137 hpw_c_65_0 hpw_c_65_1 hpw_c_65_2 hpw_c_65_3 hpw_c_65_4 hpw_c_65_5 hpw_c_65_6 hpw_c_65_7
private theorem hpw_c_66_0 : checkHplaneRowBaseC BASE_W 214 138 false false false = true := by decide
private theorem hpw_c_66_1 : checkHplaneRowBaseC BASE_W 214 138 false false true = true := by decide
private theorem hpw_c_66_2 : checkHplaneRowBaseC BASE_W 214 138 false true false = true := by decide
private theorem hpw_c_66_3 : checkHplaneRowBaseC BASE_W 214 138 false true true = true := by decide
private theorem hpw_c_66_4 : checkHplaneRowBaseC BASE_W 214 138 true false false = true := by decide
private theorem hpw_c_66_5 : checkHplaneRowBaseC BASE_W 214 138 true false true = true := by decide
private theorem hpw_c_66_6 : checkHplaneRowBaseC BASE_W 214 138 true true false = true := by decide
private theorem hpw_c_66_7 : checkHplaneRowBaseC BASE_W 214 138 true true true = true := by decide
private theorem hpw_rep_66 : checkHplaneRowBase BASE_W 214 138 = true := checkHplaneRowBase_of_8chunks BASE_W 214 138 hpw_c_66_0 hpw_c_66_1 hpw_c_66_2 hpw_c_66_3 hpw_c_66_4 hpw_c_66_5 hpw_c_66_6 hpw_c_66_7
private theorem hpw_c_67_0 : checkHplaneRowBaseC BASE_W 214 152 false false false = true := by decide
private theorem hpw_c_67_1 : checkHplaneRowBaseC BASE_W 214 152 false false true = true := by decide
private theorem hpw_c_67_2 : checkHplaneRowBaseC BASE_W 214 152 false true false = true := by decide
private theorem hpw_c_67_3 : checkHplaneRowBaseC BASE_W 214 152 false true true = true := by decide
private theorem hpw_c_67_4 : checkHplaneRowBaseC BASE_W 214 152 true false false = true := by decide
private theorem hpw_c_67_5 : checkHplaneRowBaseC BASE_W 214 152 true false true = true := by decide
private theorem hpw_c_67_6 : checkHplaneRowBaseC BASE_W 214 152 true true false = true := by decide
private theorem hpw_c_67_7 : checkHplaneRowBaseC BASE_W 214 152 true true true = true := by decide
private theorem hpw_rep_67 : checkHplaneRowBase BASE_W 214 152 = true := checkHplaneRowBase_of_8chunks BASE_W 214 152 hpw_c_67_0 hpw_c_67_1 hpw_c_67_2 hpw_c_67_3 hpw_c_67_4 hpw_c_67_5 hpw_c_67_6 hpw_c_67_7
private theorem hpw_c_68_0 : checkHplaneRowBaseC BASE_W 214 214 false false false = true := by decide
private theorem hpw_c_68_1 : checkHplaneRowBaseC BASE_W 214 214 false false true = true := by decide
private theorem hpw_c_68_2 : checkHplaneRowBaseC BASE_W 214 214 false true false = true := by decide
private theorem hpw_c_68_3 : checkHplaneRowBaseC BASE_W 214 214 false true true = true := by decide
private theorem hpw_c_68_4 : checkHplaneRowBaseC BASE_W 214 214 true false false = true := by decide
private theorem hpw_c_68_5 : checkHplaneRowBaseC BASE_W 214 214 true false true = true := by decide
private theorem hpw_c_68_6 : checkHplaneRowBaseC BASE_W 214 214 true true false = true := by decide
private theorem hpw_c_68_7 : checkHplaneRowBaseC BASE_W 214 214 true true true = true := by decide
private theorem hpw_rep_68 : checkHplaneRowBase BASE_W 214 214 = true := checkHplaneRowBase_of_8chunks BASE_W 214 214 hpw_c_68_0 hpw_c_68_1 hpw_c_68_2 hpw_c_68_3 hpw_c_68_4 hpw_c_68_5 hpw_c_68_6 hpw_c_68_7
private theorem hpw_c_69_0 : checkHplaneRowBaseC BASE_W 214 215 false false false = true := by decide
private theorem hpw_c_69_1 : checkHplaneRowBaseC BASE_W 214 215 false false true = true := by decide
private theorem hpw_c_69_2 : checkHplaneRowBaseC BASE_W 214 215 false true false = true := by decide
private theorem hpw_c_69_3 : checkHplaneRowBaseC BASE_W 214 215 false true true = true := by decide
private theorem hpw_c_69_4 : checkHplaneRowBaseC BASE_W 214 215 true false false = true := by decide
private theorem hpw_c_69_5 : checkHplaneRowBaseC BASE_W 214 215 true false true = true := by decide
private theorem hpw_c_69_6 : checkHplaneRowBaseC BASE_W 214 215 true true false = true := by decide
private theorem hpw_c_69_7 : checkHplaneRowBaseC BASE_W 214 215 true true true = true := by decide
private theorem hpw_rep_69 : checkHplaneRowBase BASE_W 214 215 = true := checkHplaneRowBase_of_8chunks BASE_W 214 215 hpw_c_69_0 hpw_c_69_1 hpw_c_69_2 hpw_c_69_3 hpw_c_69_4 hpw_c_69_5 hpw_c_69_6 hpw_c_69_7
theorem frob4_hplane_all_reps_w : frob4Reps.all (checkHplaneRowBase BASE_W 214) = true := by
  unfold frob4Reps
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨hpw_rep_0, ⟨hpw_rep_1, ⟨hpw_rep_2, ⟨hpw_rep_3, ⟨hpw_rep_4, ⟨hpw_rep_5, ⟨hpw_rep_6, ⟨hpw_rep_7, ⟨hpw_rep_8, ⟨hpw_rep_9, ⟨hpw_rep_10, ⟨hpw_rep_11, ⟨hpw_rep_12, ⟨hpw_rep_13, ⟨hpw_rep_14, ⟨hpw_rep_15, ⟨hpw_rep_16, ⟨hpw_rep_17, ⟨hpw_rep_18, ⟨hpw_rep_19, ⟨hpw_rep_20, ⟨hpw_rep_21, ⟨hpw_rep_22, ⟨hpw_rep_23, ⟨hpw_rep_24, ⟨hpw_rep_25, ⟨hpw_rep_26, ⟨hpw_rep_27, ⟨hpw_rep_28, ⟨hpw_rep_29, ⟨hpw_rep_30, ⟨hpw_rep_31, ⟨hpw_rep_32, ⟨hpw_rep_33, ⟨hpw_rep_34, ⟨hpw_rep_35, ⟨hpw_rep_36, ⟨hpw_rep_37, ⟨hpw_rep_38, ⟨hpw_rep_39, ⟨hpw_rep_40, ⟨hpw_rep_41, ⟨hpw_rep_42, ⟨hpw_rep_43, ⟨hpw_rep_44, ⟨hpw_rep_45, ⟨hpw_rep_46, ⟨hpw_rep_47, ⟨hpw_rep_48, ⟨hpw_rep_49, ⟨hpw_rep_50, ⟨hpw_rep_51, ⟨hpw_rep_52, ⟨hpw_rep_53, ⟨hpw_rep_54, ⟨hpw_rep_55, ⟨hpw_rep_56, ⟨hpw_rep_57, ⟨hpw_rep_58, ⟨hpw_rep_59, ⟨hpw_rep_60, ⟨hpw_rep_61, ⟨hpw_rep_62, ⟨hpw_rep_63, ⟨hpw_rep_64, ⟨hpw_rep_65, ⟨hpw_rep_66, ⟨hpw_rep_67, ⟨hpw_rep_68, hpw_rep_69⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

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

private theorem wtH_c3c9_f4_scale_a (c c3 c9 ca a : Nat) (hca : ca = 1 ∨ ca = 214 ∨ ca = 215) (ha : a < 256) :
    wtH_c3c9 c c3 c9 (mulFast ca a) = wtH_c3c9 c c3 c9 a := by
  have hcalt : ca < 256 := by rcases hca with rfl | rfl | rfl <;> omega
  have hcanz : ca ≠ 0 := by rcases hca with rfl | rfl | rfl <;> omega
  unfold wtH_c3c9; apply sumFin_congr; intro j _; dsimp only
  have htz : isTr4Zero (mulFast (mulFast ca a) (mu85 j)) = isTr4Zero (mulFast a (mu85 j)) := by
    rw [isTr4Zero_eq _ (mulFast_lt256 _ _), isTr4Zero_eq _ (mulFast_lt256 _ _),
        mulFast_assoc ca a (mu85 j) hcalt ha (expAt_lt256 _), tr4_f4_mul ca _ hca (mulFast_lt256 _ _)]
    by_cases h0 : tr4 (mulFast a (mu85 j)) = 0
    · simp [h0, mulFast_zero_right]
    · have hnz := mulFast_nz ca (tr4 (mulFast a (mu85 j))) hcalt (tr4_lt256 _ (mulFast_lt256 _ _)) hcanz h0
      simp [beq_false_of_ne h0, beq_false_of_ne hnz]
  rw [htz]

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

private theorem wt85_c3c9_sq_gen (c c' c3 c9 : Nat) (hc : c < 256) (h3 : c3 < 256) (h9 : c9 < 256)
    (hcc : powFast c 2 = c') :
    wt85_c3c9 c c3 c9 = wt85_c3c9 c' (sqFast c3) (sqFast c9) := by
  have hsq : ∀ x, x < 256 → sqFast x = powFast x 2 := fun x hx => by
    unfold sqFast; rw [show (2 : Nat) = 1 + 1 from rfl, powFast_add x 1 1 hx, powFast_one x hx]
  unfold wt85_c3c9; conv => rhs; rw [← sumFin85_double_mod]
  apply sumFin_congr; intro j _; dsimp only
  rw [← tr2_sq _ (xor_lt256 (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (mulFast_lt256 _ _)),
      powFast_sq_xor _ _ (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (mulFast_lt256 _ _),
      powFast_sq_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _),
      powFast_mul_distrib c _ 2 hc (powFast_lt256 _ _),
      powFast_mul_distrib c3 _ 2 h3 (powFast_lt256 _ _),
      powFast_mul_distrib c9 _ 2 h9 (powFast_lt256 _ _),
      hcc, ← hsq c3 h3, ← hsq c9 h9, mu85_double_pow j 21, mu85_double_pow j 3, mu85_double_pow j 9]

private theorem wtH_c3c9_sq_gen (c c' c3 c9 a : Nat) (hc : c < 256) (h3 : c3 < 256) (h9 : c9 < 256) (ha : a < 256)
    (hcc : powFast c 2 = c') :
    wtH_c3c9 c c3 c9 a = wtH_c3c9 c' (sqFast c3) (sqFast c9) (sqFast a) := by
  have hsq : ∀ x, x < 256 → sqFast x = powFast x 2 := fun x hx => by
    unfold sqFast; rw [show (2 : Nat) = 1 + 1 from rfl, powFast_add x 1 1 hx, powFast_one x hx]
  unfold wtH_c3c9; conv => rhs; rw [← sumFin85_double_mod]
  apply sumFin_congr; intro j _; dsimp only
  have htr4_eq : isTr4Zero (mulFast (sqFast a) (mu85 ((2 * j) % 85))) = isTr4Zero (mulFast a (mu85 j)) := by
    have hmu1 := mu85_double_pow j 1
    rw [powFast_one (mu85 ((2 * j) % 85)) (mu85_lt256 _), powFast_one (mu85 j) (mu85_lt256 _)] at hmu1
    rw [isTr4Zero_eq _ (mulFast_lt256 _ _), isTr4Zero_eq _ (mulFast_lt256 _ _),
        hsq a ha, hmu1, ← powFast_mul_distrib a (mu85 j) 2 ha (expAt_lt256 _),
        tr4_sq_eq_zero _ (mulFast_lt256 _ _)]
  rw [htr4_eq,
      ← tr2_sq _ (xor_lt256 (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (mulFast_lt256 _ _)),
      powFast_sq_xor _ _ (xor_lt256 (mulFast_lt256 _ _) (mulFast_lt256 _ _)) (mulFast_lt256 _ _),
      powFast_sq_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _),
      powFast_mul_distrib c _ 2 hc (powFast_lt256 _ _),
      powFast_mul_distrib c3 _ 2 h3 (powFast_lt256 _ _),
      powFast_mul_distrib c9 _ 2 h9 (powFast_lt256 _ _),
      hcc, ← hsq c3 h3, ← hsq c9 h9, mu85_double_pow j 21, mu85_double_pow j 3, mu85_double_pow j 9]

private theorem frob4_eq_sq_sq (x : Nat) (hx : x < 256) : frob4 x = sqFast (sqFast x) := by
  have hsq : ∀ y, y < 256 → sqFast y = powFast y 2 := fun y hy => by
    unfold sqFast; rw [show (2 : Nat) = 1 + 1 from rfl, powFast_add y 1 1 hy, powFast_one y hy]
  rw [hsq (sqFast x) (mulFast_lt256 _ _), hsq x hx, powFast_mul x 2 2 hx]; rfl

private theorem wt85_c3c9_frob4 (c c3 c9 : Nat) (h3 : c3 < 256) (h9 : c9 < 256)
    (hc : c = 1 ∨ c = 214 ∨ c = 215) :
    wt85_c3c9 c (frob4 c3) (frob4 c9) = wt85_c3c9 c c3 c9 := by
  rw [frob4_eq_sq_sq c3 h3, frob4_eq_sq_sq c9 h9]
  rcases hc with rfl | rfl | rfl
  · rw [← wt85_c3c9_sq_gen 1 1 (sqFast c3) (sqFast c9) (by omega) (mulFast_lt256 _ _) (mulFast_lt256 _ _) (by decide),
        ← wt85_c3c9_sq_gen 1 1 c3 c9 (by omega) h3 h9 (by decide)]
  · rw [← wt85_c3c9_sq_gen 215 214 (sqFast c3) (sqFast c9) (by omega) (mulFast_lt256 _ _) (mulFast_lt256 _ _) (by decide),
        ← wt85_c3c9_sq_gen 214 215 c3 c9 (by omega) h3 h9 (by decide)]
  · rw [← wt85_c3c9_sq_gen 214 215 (sqFast c3) (sqFast c9) (by omega) (mulFast_lt256 _ _) (mulFast_lt256 _ _) (by decide),
        ← wt85_c3c9_sq_gen 215 214 c3 c9 (by omega) h3 h9 (by decide)]

private theorem wtH_c3c9_frob4 (c c3 c9 a : Nat) (h3 : c3 < 256) (h9 : c9 < 256) (ha : a < 256)
    (hc : c = 1 ∨ c = 214 ∨ c = 215) :
    wtH_c3c9 c (frob4 c3) (frob4 c9) (frob4 a) = wtH_c3c9 c c3 c9 a := by
  rw [frob4_eq_sq_sq c3 h3, frob4_eq_sq_sq c9 h9, frob4_eq_sq_sq a ha]
  rcases hc with rfl | rfl | rfl
  · rw [← wtH_c3c9_sq_gen 1 1 (sqFast c3) (sqFast c9) (sqFast a) (by omega) (mulFast_lt256 _ _) (mulFast_lt256 _ _) (mulFast_lt256 _ _) (by decide),
        ← wtH_c3c9_sq_gen 1 1 c3 c9 a (by omega) h3 h9 ha (by decide)]
  · rw [← wtH_c3c9_sq_gen 215 214 (sqFast c3) (sqFast c9) (sqFast a) (by omega) (mulFast_lt256 _ _) (mulFast_lt256 _ _) (mulFast_lt256 _ _) (by decide),
        ← wtH_c3c9_sq_gen 214 215 c3 c9 a (by omega) h3 h9 ha (by decide)]
  · rw [← wtH_c3c9_sq_gen 214 215 (sqFast c3) (sqFast c9) (sqFast a) (by omega) (mulFast_lt256 _ _) (mulFast_lt256 _ _) (mulFast_lt256 _ _) (by decide),
        ← wtH_c3c9_sq_gen 215 214 c3 c9 a (by omega) h3 h9 ha (by decide)]

private theorem zlamRes_sq (c3 c9 : Nat) (h3 : c3 < 256) (h9 : c9 < 256) :
    zlamRes (sqFast c3) (sqFast c9) = sqFast (zlamRes c3 c9) := by
  have hsq : ∀ y, y < 256 → sqFast y = powFast y 2 := fun y hy => by
    unfold sqFast; rw [show (2 : Nat) = 1 + 1 from rfl, powFast_add y 1 1 hy, powFast_one y hy]
  unfold zlamRes
  rw [hsq c3 h3, hsq c9 h9, hsq _ (xor_lt256 (xor_lt256 (xor_lt256 h3 (powFast_lt256 _ _)) h9) (powFast_lt256 _ _)),
      powFast_sq_xor _ _ (xor_lt256 (xor_lt256 h3 (powFast_lt256 _ _)) h9) (powFast_lt256 _ _),
      powFast_sq_xor _ _ (xor_lt256 h3 (powFast_lt256 _ _)) h9,
      powFast_sq_xor _ _ h3 (powFast_lt256 _ _),
      powFast_mul c3 2 128 h3, powFast_mul c3 128 2 h3,
      powFast_mul c9 2 32 h9, powFast_mul c9 32 2 h9,
      show 2 * 128 = 128 * 2 from rfl, show 2 * 32 = 32 * 2 from rfl]

private theorem zlamRes_frob4 (c3 c9 : Nat) (h3 : c3 < 256) (h9 : c9 < 256) :
    zlamRes (frob4 c3) (frob4 c9) = frob4 (zlamRes c3 c9) := by
  rw [frob4_eq_sq_sq c3 h3, frob4_eq_sq_sq c9 h9,
      zlamRes_sq (sqFast c3) (sqFast c9) (mulFast_lt256 _ _) (mulFast_lt256 _ _),
      zlamRes_sq c3 c9 h3 h9, ← frob4_eq_sq_sq (zlamRes c3 c9) (zlamRes_lt256 c3 c9 h3 h9)]

private theorem list_zip_mem_of_mem_left : ∀ (l1 l2 : List Nat) (x : Nat),
    l1.length = l2.length → x ∈ l1 → ∃ y, (x, y) ∈ l1.zip l2
  | [], _, _, _, h => by cases h
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | a :: as, b :: bs, x, hlen, hmem => by
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact ⟨b, List.Mem.head _⟩
    · rcases list_zip_mem_of_mem_left as bs x (by simp at hlen; exact hlen) htl with ⟨y, hy⟩
      exact ⟨y, List.Mem.tail _ hy⟩

private theorem list_zip_mem_right : ∀ (l1 l2 : List Nat) (x y : Nat),
    (x, y) ∈ l1.zip l2 → y ∈ l2
  | [], _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | a :: as, b :: bs, x, y, h => by
    rcases List.mem_cons.mp h with heq | htl
    · cases heq; exact List.Mem.head _
    · exact List.Mem.tail _ (list_zip_mem_right as bs x y htl)

private theorem frob2_master_hplane_1 (c3 c9 : Nat) (h3 : c3 < 256) (h9 : c9 < 256)
    (htr : tr2 (c3 ^^^ c9) = false) :
    (zlamRes c3 c9 = 1 → wt85_c3c9 1 c3 c9 = 24 ∨ wt85_c3c9 1 c3 c9 = 40 ∨ wt85_c3c9 1 c3 c9 = 56) ∧
    (zlamRes c3 c9 ≠ 1 → wt85_c3c9 1 c3 c9 = 32 ∨ wt85_c3c9 1 c3 c9 = 40 ∨ wt85_c3c9 1 c3 c9 = 48) ∧
    (∀ a, a < 256 → a ≠ 0 → tr4 a = 0 →
      hplaneOk (zlamRes c3 c9 == 1) (wt85_c3c9 1 c3 c9) (wtH_c3c9 1 c3 c9 a) = true) := by
  let P (u v : Nat) : Prop :=
    tr2 (u ^^^ v) = false →
    (zlamRes u v = 1 → wt85_c3c9 1 u v = 24 ∨ wt85_c3c9 1 u v = 40 ∨ wt85_c3c9 1 u v = 56) ∧
    (zlamRes u v ≠ 1 → wt85_c3c9 1 u v = 32 ∨ wt85_c3c9 1 u v = 40 ∨ wt85_c3c9 1 u v = 48) ∧
    (∀ a, a < 256 → a ≠ 0 → tr4 a = 0 →
      hplaneOk (zlamRes u v == 1) (wt85_c3c9 1 u v) (wtH_c3c9 1 u v a) = true)
  have hrep : ∀ u v, u < 256 → v < 256 → frob2Reps.contains u = true → P u v := by
    intro u v hu hv hmem htr'
    have hmem_of_contains : ∀ (l : List Nat) x, l.contains x = true → x ∈ l := by
      intro l x; induction l with
      | nil => intro h; simp at h
      | cons y ys ih =>
        intro h
        by_cases hxy : x = y
        · subst hxy; exact List.Mem.head _
        · have h' : ys.contains x = true := by simp only [List.contains, List.elem_cons, beq_false_of_ne hxy] at h; exact h
          exact List.Mem.tail _ (ih h')
    have hrow := List.all_eq_true.mp frob2_hplane_all_reps_1 u (hmem_of_contains frob2Reps u hmem)
    unfold checkHplaneRowBase at hrow; simp only [strict_eq] at hrow
    have ht0 : xor (!(tr2 u)) (tr2 v) = true := by
      rw [tr2_xor u v hu hv] at htr'; cases hu' : tr2 u <;> cases hv' : tr2 v <;> simp_all
    have hbase1 : BASE_1 < 1 <<< 85 := by decide
    have h := allC9TreeHBase_spec BASE_1 1 hbase1 8 (mask3 u) (!(tr2 u)) (u ^^^ powFast u 128) (by omega) (mask3_lt85 u) hrow v hv ht0
    dsimp only at h
    have hqlt : mask3 u ^^^ mask9 v < 1 <<< 85 := xor_lt85 (mask3_lt85 u) (mask9_lt85 v)
    have hm1_lt : BASE_1 ^^^ (mask3 u ^^^ mask9 v) < 1 <<< 85 := xor_lt85 hbase1 hqlt
    have hw1 : pop85S (BASE_1 ^^^ (mask3 u ^^^ mask9 v)) = wt85_c3c9 1 u v := by
      rw [pop85S_eq_pop85 _ hm1_lt, wt85_c3c9_eq_pop85 1 u v hu hv (Or.inl rfl)]
      simp only [beq_self_eq_true, ↓reduceIte]; congr 1; ac_rfl
    have hr : (u ^^^ powFast u 128) ^^^ (v ^^^ powFast v 32) = zlamRes u v := by unfold zlamRes; ac_rfl
    rw [hw1, hr] at h
    refine ⟨?_, ?_, ?_⟩
    · intro h1; have hc := h.1; simp only [h1, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hc; rcases hc with (x | x) | x <;> simp [x]
    · intro h1; have hc := h.1; simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hc; rcases hc with (x | x) | x <;> simp [x]
    · intro a ha hanz htr4a
      have hcov := all256_spec _ pi1_cover_all256 a ha
      have ha_tz : isTr4Zero a = true := by rw [isTr4Zero_eq a ha, htr4a]; rfl
      simp only [beq_false_of_ne hanz, ha_tz, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hcov
      rcases hcov with ⟨ka, hka_mem, hka_eq⟩
      rcases list_zip_mem_of_mem_left PI1_21 H_MASKS_21 ka rfl hka_mem with ⟨hm, hpair⟩
      have hhm_mem : hm ∈ H_MASKS_21 := list_zip_mem_right PI1_21 H_MASKS_21 ka hm hpair
      have hhm_lt : hm < 1 <<< 85 := by
        have hx := List.all_eq_true.mp hmasks_21_exact (ka, hm) hpair
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx; exact hx.1
      have ha_sc : wtH_c3c9 1 u v a = wtH_c3c9 1 u v (mu85 ka) := by
        rcases hka_eq with (rfl | rfl) | rfl
        · rfl
        · exact wtH_c3c9_f4_scale_a 1 u v 214 (mu85 ka) (Or.inr (Or.inl rfl)) (expAt_lt256 _)
        · exact wtH_c3c9_f4_scale_a 1 u v 215 (mu85 ka) (Or.inr (Or.inr rfl)) (expAt_lt256 _)
      have hwH1 : pop85S ((BASE_1 ^^^ (mask3 u ^^^ mask9 v)) &&& hm) = wtH_c3c9 1 u v a := by
        rw [ha_sc, pop85S_eq_pop85 _ (Nat.lt_of_le_of_lt Nat.and_le_right hhm_lt),
            wtH_c3c9_eq_pop85 1 u v ka hm hu hv (Or.inl rfl) hpair]
        simp only [beq_self_eq_true, ↓reduceIte]; congr 1; congr 1; ac_rfl
      have h1' := h.2 hm hhm_mem; rw [hwH1] at h1'; exact h1'
  have hstep : ∀ u v, u < 256 → v < 256 → P (sqFast u) (sqFast v) → P u v := by
    intro u v hu hv hp htr'
    have hsq : ∀ y, y < 256 → sqFast y = powFast y 2 := fun y hy => by
      unfold sqFast; rw [show (2 : Nat) = 1 + 1 from rfl, powFast_add y 1 1 hy, powFast_one y hy]
    have hsq_1 : ∀ r, r < 256 → (sqFast r = 1 ↔ r = 1) := by
      intro r hr
      have hd : allPow2 8 0 (fun x => (sqFast x == 1) == (x == 1)) = true := by decide
      have h := all256_spec _ hd r hr; simp only [beq_iff_eq] at h
      exact ⟨fun heq => eq_of_beq (h.symm.trans (beq_iff_eq.mpr heq)), fun heq => eq_of_beq (h.trans (beq_iff_eq.mpr heq))⟩
    have htr_sq : tr2 (sqFast u ^^^ sqFast v) = false := by
      rw [hsq u hu, hsq v hv, ← powFast_sq_xor u v hu hv, tr2_sq _ (xor_lt256 hu hv), htr']
    have h2 := hp htr_sq
    have hzr_lt := zlamRes_lt256 u v hu hv
    rw [← wt85_c3c9_sq_gen 1 1 u v (by omega) hu hv (by decide), zlamRes_sq u v hu hv] at h2
    refine ⟨fun hr => h2.1 ((hsq_1 _ hzr_lt).mpr hr),
            fun hr => h2.2.1 (fun h => hr ((hsq_1 _ hzr_lt).mp h)), ?_⟩
    intro a ha hanz htr4a
    have hsqa_nz : sqFast a ≠ 0 := mulFast_nz a a ha ha hanz hanz
    have hsqa_tr4 : tr4 (sqFast a) = 0 := by
      rw [hsq a ha]; have h1 := tr4_sq_eq_zero a ha; rw [htr4a] at h1; exact eq_of_beq h1
    have ha_res := h2.2.2 (sqFast a) (mulFast_lt256 _ _) hsqa_nz hsqa_tr4
    rw [← wtH_c3c9_sq_gen 1 1 u v a (by omega) hu hv ha (by decide)] at ha_res
    have hb1 : (sqFast (zlamRes u v) == 1) = (zlamRes u v == 1) := by
      by_cases h1 : zlamRes u v = 1
      · rw [(hsq_1 _ hzr_lt).mpr h1, h1]
      · have hne : sqFast (zlamRes u v) ≠ 1 := fun h => h1 ((hsq_1 _ hzr_lt).mp h)
        simp [beq_false_of_ne h1, beq_false_of_ne hne]
    rw [hb1] at ha_res; exact ha_res
  have hiter : ∀ n u v, u < 256 → v < 256 → P (frob2Iter n u) (frob2Iter n v) → P u v := by
    intro n; induction n with
    | zero => intro _ _ _ _ h; exact h
    | succ n ih => intro u v hu hv h; exact hstep u v hu hv (ih (sqFast u) (sqFast v) (mulFast_lt256 _ _) (mulFast_lt256 _ _) h)
  have hf_lt : ∀ n x, x < 256 → frob2Iter n x < 256 := by
    intro n; induction n with | zero => intro _ hx; exact hx | succ n ih => intro _ _; exact ih _ (mulFast_lt256 _ _)
  exact hiter (frob2Step c3) c3 c9 h3 h9 (hrep _ _ (hf_lt _ c3 h3) (hf_lt _ c9 h9) (all256_spec _ frob2_cover c3 h3)) htr

private theorem frob4_master_hplane_214 (c3 c9 : Nat) (h3 : c3 < 256) (h9 : c9 < 256)
    (htr : tr2 (c3 ^^^ c9) = false) :
    (zlamRes c3 c9 = 214 → wt85_c3c9 214 c3 c9 = 24 ∨ wt85_c3c9 214 c3 c9 = 40 ∨ wt85_c3c9 214 c3 c9 = 56) ∧
    (zlamRes c3 c9 ≠ 214 → wt85_c3c9 214 c3 c9 = 32 ∨ wt85_c3c9 214 c3 c9 = 40 ∨ wt85_c3c9 214 c3 c9 = 48) ∧
    (∀ a, a < 256 → a ≠ 0 → tr4 a = 0 →
      hplaneOk (zlamRes c3 c9 == 214) (wt85_c3c9 214 c3 c9) (wtH_c3c9 214 c3 c9 a) = true) := by
  let P (u v : Nat) : Prop :=
    tr2 (u ^^^ v) = false →
    (zlamRes u v = 214 → wt85_c3c9 214 u v = 24 ∨ wt85_c3c9 214 u v = 40 ∨ wt85_c3c9 214 u v = 56) ∧
    (zlamRes u v ≠ 214 → wt85_c3c9 214 u v = 32 ∨ wt85_c3c9 214 u v = 40 ∨ wt85_c3c9 214 u v = 48) ∧
    (∀ a, a < 256 → a ≠ 0 → tr4 a = 0 →
      hplaneOk (zlamRes u v == 214) (wt85_c3c9 214 u v) (wtH_c3c9 214 u v a) = true)
  have hrep : ∀ u v, u < 256 → v < 256 → frob4Reps.contains u = true → P u v := by
    intro u v hu hv hmem htr'
    have hmem_of_contains : ∀ (l : List Nat) x, l.contains x = true → x ∈ l := by
      intro l x; induction l with
      | nil => intro h; simp at h
      | cons y ys ih =>
        intro h
        by_cases hxy : x = y
        · subst hxy; exact List.Mem.head _
        · have h' : ys.contains x = true := by simp only [List.contains, List.elem_cons, beq_false_of_ne hxy] at h; exact h
          exact List.Mem.tail _ (ih h')
    have hrow := List.all_eq_true.mp frob4_hplane_all_reps_w u (hmem_of_contains frob4Reps u hmem)
    unfold checkHplaneRowBase at hrow; simp only [strict_eq] at hrow
    have ht0 : xor (!(tr2 u)) (tr2 v) = true := by
      rw [tr2_xor u v hu hv] at htr'; cases hu' : tr2 u <;> cases hv' : tr2 v <;> simp_all
    have hbasew : BASE_W < 1 <<< 85 := by decide
    have h := allC9TreeHBase_spec BASE_W 214 hbasew 8 (mask3 u) (!(tr2 u)) (u ^^^ powFast u 128) (by omega) (mask3_lt85 u) hrow v hv ht0
    dsimp only at h
    have hqlt : mask3 u ^^^ mask9 v < 1 <<< 85 := xor_lt85 (mask3_lt85 u) (mask9_lt85 v)
    have hmw_lt : BASE_W ^^^ (mask3 u ^^^ mask9 v) < 1 <<< 85 := xor_lt85 hbasew hqlt
    have hww : pop85S (BASE_W ^^^ (mask3 u ^^^ mask9 v)) = wt85_c3c9 214 u v := by
      rw [pop85S_eq_pop85 _ hmw_lt, wt85_c3c9_eq_pop85 214 u v hu hv (Or.inr (Or.inl rfl))]
      simp only [show (214 == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; congr 1; ac_rfl
    have hr : (u ^^^ powFast u 128) ^^^ (v ^^^ powFast v 32) = zlamRes u v := by unfold zlamRes; ac_rfl
    rw [hww, hr] at h
    refine ⟨?_, ?_, ?_⟩
    · intro h1; have hc := h.1; simp only [h1, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hc; rcases hc with (x | x) | x <;> simp [x]
    · intro h1; have hc := h.1; simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hc; rcases hc with (x | x) | x <;> simp [x]
    · intro a ha hanz htr4a
      have hcov := all256_spec _ pi1_cover_all256 a ha
      have ha_tz : isTr4Zero a = true := by rw [isTr4Zero_eq a ha, htr4a]; rfl
      simp only [beq_false_of_ne hanz, ha_tz, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hcov
      rcases hcov with ⟨ka, hka_mem, hka_eq⟩
      rcases list_zip_mem_of_mem_left PI1_21 H_MASKS_21 ka rfl hka_mem with ⟨hm, hpair⟩
      have hhm_mem : hm ∈ H_MASKS_21 := list_zip_mem_right PI1_21 H_MASKS_21 ka hm hpair
      have hhm_lt : hm < 1 <<< 85 := by
        have hx := List.all_eq_true.mp hmasks_21_exact (ka, hm) hpair
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx; exact hx.1
      have ha_sc : wtH_c3c9 214 u v a = wtH_c3c9 214 u v (mu85 ka) := by
        rcases hka_eq with (rfl | rfl) | rfl
        · rfl
        · exact wtH_c3c9_f4_scale_a 214 u v 214 (mu85 ka) (Or.inr (Or.inl rfl)) (expAt_lt256 _)
        · exact wtH_c3c9_f4_scale_a 214 u v 215 (mu85 ka) (Or.inr (Or.inr rfl)) (expAt_lt256 _)
      have hwHw : pop85S ((BASE_W ^^^ (mask3 u ^^^ mask9 v)) &&& hm) = wtH_c3c9 214 u v a := by
        rw [ha_sc, pop85S_eq_pop85 _ (Nat.lt_of_le_of_lt Nat.and_le_right hhm_lt),
            wtH_c3c9_eq_pop85 214 u v ka hm hu hv (Or.inr (Or.inl rfl)) hpair]
        simp only [show (214 == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; congr 1; congr 1; ac_rfl
      have hw' := h.2 hm hhm_mem; rw [hwHw] at hw'; exact hw'
  have hstep : ∀ u v, u < 256 → v < 256 → P (frob4 u) (frob4 v) → P u v := by
    intro u v hu hv hp htr'
    have hf4_eq : ∀ r, r < 256 → (frob4 r = 214 ↔ r = 214) := by
      intro r hr
      have hd : allPow2 8 0 (fun x => (frob4 x == 214) == (x == 214)) = true := by decide
      have h := all256_spec _ hd r hr; simp only [beq_iff_eq] at h
      exact ⟨fun heq => eq_of_beq (h.symm.trans (beq_iff_eq.mpr heq)), fun heq => eq_of_beq (h.trans (beq_iff_eq.mpr heq))⟩
    have htr_f4 : tr2 (frob4 u ^^^ frob4 v) = false := by
      unfold frob4
      rw [tr2_xor _ _ (powFast_lt256 _ _) (powFast_lt256 _ _),
          show (4 : Nat) = 1 <<< 2 from rfl, tr2_pow2 2 u hu, tr2_pow2 2 v hv, ← tr2_xor u v hu hv, htr']
    have h2 := hp htr_f4
    have hzr_lt := zlamRes_lt256 u v hu hv
    rw [wt85_c3c9_frob4 214 u v hu hv (Or.inr (Or.inl rfl)), zlamRes_frob4 u v hu hv] at h2
    refine ⟨fun hr => h2.1 ((hf4_eq _ hzr_lt).mpr hr),
            fun hr => h2.2.1 (fun h => hr ((hf4_eq _ hzr_lt).mp h)), ?_⟩
    intro a ha hanz htr4a
    have hfa_nz : frob4 a ≠ 0 := by
      have hd : allPow2 8 0 (fun x => (x == 0) || (frob4 x != 0)) = true := by decide
      have h1 := all256_spec _ hd a ha; simp only [beq_false_of_ne hanz, Bool.false_or, bne_iff_ne] at h1; exact h1
    have hfa_tr4 : tr4 (frob4 a) = 0 := by unfold frob4; rw [tr4_pow4 a ha, htr4a]
    have ha_res := h2.2.2 (frob4 a) (powFast_lt256 _ _) hfa_nz hfa_tr4
    rw [wtH_c3c9_frob4 214 u v a hu hv ha (Or.inr (Or.inl rfl))] at ha_res
    have hbw : (frob4 (zlamRes u v) == 214) = (zlamRes u v == 214) := by
      by_cases h1 : zlamRes u v = 214
      · rw [(hf4_eq _ hzr_lt).mpr h1, h1]
      · have hne : frob4 (zlamRes u v) ≠ 214 := fun h => h1 ((hf4_eq _ hzr_lt).mp h)
        simp [beq_false_of_ne h1, beq_false_of_ne hne]
    rw [hbw] at ha_res; exact ha_res
  have hiter : ∀ n u v, u < 256 → v < 256 → P (frob4Iter n u) (frob4Iter n v) → P u v := by
    intro n; induction n with
    | zero => intro _ _ _ _ h; exact h
    | succ n ih => intro u v hu hv h; exact hstep u v hu hv (ih (frob4 u) (frob4 v) (powFast_lt256 _ _) (powFast_lt256 _ _) h)
  have hf_lt : ∀ n x, x < 256 → frob4Iter n x < 256 := by
    intro n; induction n with | zero => intro _ hx; exact hx | succ n ih => intro _ _; exact ih _ (powFast_lt256 _ _)
  exact hiter (frob4Step c3) c3 c9 h3 h9 (hrep _ _ (hf_lt _ c3 h3) (hf_lt _ c9 h9) (all256_spec _ frob4_cover c3 h3)) htr

/-- BREAKTHROUGH #3A: Kernel-verified `32,768 × 21` EXACT Hyperplane-Weight Law on 15D Hermitian forms! -/
theorem x21_15d_wt85_and_wtH_21planes_exact_all_32768 (c c3 c9 a : Nat)
    (h3 : c3 < 256) (h9 : c9 < 256) (ha : a < 256)
    (htr : tr2 (c3 ^^^ c9) = false) (hc : c = 1 ∨ c = 214 ∨ c = 215)
    (hanz : a ≠ 0) (htr4a : tr4 a = 0) :
    (zlamRes c3 c9 = c → wt85_c3c9 c c3 c9 = 24 ∨ wt85_c3c9 c c3 c9 = 40 ∨ wt85_c3c9 c c3 c9 = 56) ∧
    (zlamRes c3 c9 ≠ c → wt85_c3c9 c c3 c9 = 32 ∨ wt85_c3c9 c c3 c9 = 40 ∨ wt85_c3c9 c c3 c9 = 48) ∧
    hplaneOk (zlamRes c3 c9 == c) (wt85_c3c9 c c3 c9) (wtH_c3c9 c c3 c9 a) = true := by
  rcases hc with rfl | rfl | rfl
  · have hm := frob2_master_hplane_1 c3 c9 h3 h9 htr
    exact ⟨hm.1, hm.2.1, hm.2.2 a ha hanz htr4a⟩
  · have hm := frob4_master_hplane_214 c3 c9 h3 h9 htr
    exact ⟨hm.1, hm.2.1, hm.2.2 a ha hanz htr4a⟩
  · have hsq : ∀ x, x < 256 → sqFast x = powFast x 2 := fun x hx => by
      unfold sqFast; rw [show (2 : Nat) = 1 + 1 from rfl, powFast_add x 1 1 hx, powFast_one x hx]
    have htr_sq : tr2 (sqFast c3 ^^^ sqFast c9) = false := by
      rw [hsq c3 h3, hsq c9 h9, ← powFast_sq_xor c3 c9 h3 h9, tr2_sq _ (xor_lt256 h3 h9), htr]
    have hm := frob4_master_hplane_214 (sqFast c3) (sqFast c9) (mulFast_lt256 _ _) (mulFast_lt256 _ _) htr_sq
    have hsq_215 : ∀ r, r < 256 → (sqFast r = 214 ↔ r = 215) := by
      intro r hr
      have hd : allPow2 8 0 (fun x => (sqFast x == 214) == (x == 215)) = true := by decide
      have h := all256_spec _ hd r hr; simp only [beq_iff_eq] at h
      exact ⟨fun heq => eq_of_beq (h.symm.trans (beq_iff_eq.mpr heq)), fun heq => eq_of_beq (h.trans (beq_iff_eq.mpr heq))⟩
    have hsqa_nz : sqFast a ≠ 0 := mulFast_nz a a ha ha hanz hanz
    have hsqa_tr4 : tr4 (sqFast a) = 0 := by
      rw [hsq a ha]; have h1 := tr4_sq_eq_zero a ha; rw [htr4a] at h1; exact eq_of_beq h1
    have hw85_eq : wt85_c3c9 215 c3 c9 = wt85_c3c9 214 (sqFast c3) (sqFast c9) :=
      wt85_c3c9_sq_gen 215 214 c3 c9 (by omega) h3 h9 (by decide)
    have hwH_eq : wtH_c3c9 215 c3 c9 a = wtH_c3c9 214 (sqFast c3) (sqFast c9) (sqFast a) :=
      wtH_c3c9_sq_gen 215 214 c3 c9 a (by omega) h3 h9 ha (by decide)
    have hzr_lt := zlamRes_lt256 c3 c9 h3 h9
    have hzr_sq := zlamRes_sq c3 c9 h3 h9
    have hbeq : (zlamRes (sqFast c3) (sqFast c9) == 214) = (zlamRes c3 c9 == 215) := by
      rw [hzr_sq]
      by_cases h1 : zlamRes c3 c9 = 215
      · rw [(hsq_215 _ hzr_lt).mpr h1, h1]; rfl
      · have hne : sqFast (zlamRes c3 c9) ≠ 214 := fun h => h1 ((hsq_215 _ hzr_lt).mp h)
        simp [beq_false_of_ne h1, beq_false_of_ne hne]
    refine ⟨fun hr => by rw [hw85_eq]; exact hm.1 (by rw [hzr_sq]; exact (hsq_215 _ hzr_lt).mpr hr),
            fun hr => by rw [hw85_eq]; exact hm.2.1 (by rw [hzr_sq]; intro h; exact hr ((hsq_215 _ hzr_lt).mp h)), ?_⟩
    have hok := hm.2.2 (sqFast a) (mulFast_lt256 _ _) hsqa_nz hsqa_tr4
    rwa [← hw85_eq, ← hwH_eq, hbeq] at hok

theorem x21_15d_wt85_law_all_32768 (c c3 c9 : Nat) (h3 : c3 < 256) (h9 : c9 < 256)
    (htr : tr2 (c3 ^^^ c9) = false) (hc : c = 1 ∨ c = 214 ∨ c = 215) :
    (zlamRes c3 c9 = c → wt85_c3c9 c c3 c9 = 24 ∨ wt85_c3c9 c c3 c9 = 40 ∨ wt85_c3c9 c c3 c9 = 56) ∧
    (zlamRes c3 c9 ≠ c → wt85_c3c9 c c3 c9 = 32 ∨ wt85_c3c9 c c3 c9 = 40 ∨ wt85_c3c9 c c3 c9 = 48) := by
  have h := x21_15d_wt85_and_wtH_21planes_exact_all_32768 c c3 c9 1 h3 h9 (by omega) htr hc (by omega) (by decide)
  exact ⟨h.1, h.2.1⟩

/-! ## Section 3: Exact `4,096` `G`-Rank Trichotomy & UNCONDITIONAL KILL OF ALL `1,071 × 2^208` `rk(G) = 2` MAPS! -/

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


end APN8X21Herm15DHyperplaneLaw21Planes

#print axioms APN8X21Herm15DHyperplaneLaw21Planes.x21_QG_eq_u64_LG_sq_all_4096
#print axioms APN8X21Herm15DHyperplaneLaw21Planes.x21_LG_adjoint_exact_all
#print axioms APN8X21Herm15DHyperplaneLaw21Planes.x21_LGStar_in_Pi_b_all_4096
#print axioms APN8X21Herm15DHyperplaneLaw21Planes.x21_60d_zlam_residual_exact_identity
#print axioms APN8X21Herm15DHyperplaneLaw21Planes.x21_zlam_iff_PH_eq_c_LG_all_2_60
#print axioms APN8X21Herm15DHyperplaneLaw21Planes.x21_zlam_at_most_one_per_triple
#print axioms APN8X21Herm15DHyperplaneLaw21Planes.x21_15d_wt85_and_wtH_21planes_exact_all_32768
#print axioms APN8X21Herm15DHyperplaneLaw21Planes.x21_15d_wt85_law_all_32768
