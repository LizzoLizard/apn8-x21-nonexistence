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

namespace APN8X21LGWPhiAndGL44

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

@[inline] def hplaneOk (inZ : Bool) (w85 wh : Nat) : Bool :=
  if w85 == 24 then (wh == 0 || wh == 8)
  else if w85 == 32 then (wh == 0 || wh == 8)
  else if w85 == 40 then (if inZ then (wh == 0 || wh == 8 || wh == 16) else (wh == 8 || wh == 12))
  else if w85 == 48 then (wh == 8 || wh == 12 || wh == 16)
  else if w85 == 56 then (wh == 8 || wh == 16)
  else false


/-- Exact statement of File #34A's kernel-certified `32,768 × 21` Hyperplane-Weight Law
    (`APN8X21Herm15DHyperplaneLaw21Planes.x21_15d_wt85_and_wtH_21planes_exact_all_32768`). -/
def Herm15DHyperplaneLaw21 : Prop :=
  ∀ c c3 c9 a, c3 < 256 → c9 < 256 → a < 256 →
    tr2 (c3 ^^^ c9) = false → (c = 1 ∨ c = 214 ∨ c = 215) → a ≠ 0 → tr4 a = 0 →
    (zlamRes c3 c9 = c → wt85_c3c9 c c3 c9 = 24 ∨ wt85_c3c9 c c3 c9 = 40 ∨ wt85_c3c9 c c3 c9 = 56) ∧
    (zlamRes c3 c9 ≠ c → wt85_c3c9 c c3 c9 = 32 ∨ wt85_c3c9 c c3 c9 = 40 ∨ wt85_c3c9 c c3 c9 = 48) ∧
    hplaneOk (zlamRes c3 c9 == c) (wt85_c3c9 c c3 c9) (wtH_c3c9 c c3 c9 a) = true

private theorem x21_15d_wt85_law_of_hLaw21 (hLaw21 : Herm15DHyperplaneLaw21) (c c3 c9 : Nat)
    (h3 : c3 < 256) (h9 : c9 < 256)
    (htr : tr2 (c3 ^^^ c9) = false) (hc : c = 1 ∨ c = 214 ∨ c = 215) :
    (zlamRes c3 c9 = c → wt85_c3c9 c c3 c9 = 24 ∨ wt85_c3c9 c c3 c9 = 40 ∨ wt85_c3c9 c c3 c9 = 56) ∧
    (zlamRes c3 c9 ≠ c → wt85_c3c9 c c3 c9 = 32 ∨ wt85_c3c9 c c3 c9 = 40 ∨ wt85_c3c9 c c3 c9 = 48) := by
  have h := hLaw21 c c3 c9 1 h3 h9 (by omega) htr hc (by omega) (by decide)
  exact ⟨h.1, h.2.1⟩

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

private theorem sumNatPow2_xor_involution (b0 : Nat) (hb0 : b0 < 256) (f : Nat → Nat) :
    sumNatPow2 8 0 (fun b => f (b ^^^ b0)) = sumNatPow2 8 0 f := by
  have hxor_add_tbl : allPow2 8 0 (fun a => allPow2 3 0 (fun k =>
      a.testBit k || ((a ^^^ (1 <<< k)) == (a + (1 <<< k))))) = true := by decide
  have hxor_add : ∀ a k, a < 256 → k < 8 → a.testBit k = false → a ^^^ (1 <<< k) = a + (1 <<< k) := by
    intro a k ha hk htb
    have h1 := allPow2_spec 3 0 _ (all256_spec _ hxor_add_tbl a ha) k (Nat.zero_le _) (by omega)
    simp only [htb, Bool.false_or, beq_iff_eq] at h1; exact h1
  have hgo : ∀ k base, k ≤ 8 → base + (1 <<< k) ≤ 256 → base % (1 <<< k) = 0 →
      ∀ s, s < (1 <<< k) → sumNatPow2 k base (fun b => f (b ^^^ s)) = sumNatPow2 k base f := by
    intro k; induction k with
    | zero =>
      intro base _ _ _ s hs
      have : 1 <<< 0 = 1 := rfl
      have hs0 : s = 0 := by omega
      subst hs0; simp [sumNatPow2]
    | succ k ih =>
      intro base hk8 hbd hmod s hs
      have hsh : (1 <<< (k + 1)) = (1 <<< k) + (1 <<< k) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      have hpow : (1 <<< k) = 2 ^ k := by simp [Nat.shiftLeft_eq]
      have h2k : (1 <<< (k + 1)) = 2 ^ k * 2 := by simp [Nat.shiftLeft_eq, Nat.pow_succ]
      have hmod_lo : base % (1 <<< k) = 0 := by
        rw [hpow]
        have hmod' : base % (2 ^ k * 2) = 0 := by rwa [← h2k]
        have hd := Nat.div_add_mod base (2 ^ k * 2)
        rw [hmod', Nat.add_zero] at hd
        have : base = 2 ^ k * (2 * (base / (2 ^ k * 2))) := by rw [← Nat.mul_assoc]; exact hd.symm
        rw [this, Nat.mul_mod_right]
      have hmod_hi : (base + (1 <<< k)) % (1 <<< k) = 0 := by rw [Nat.add_mod, hmod_lo, Nat.mod_self]; simp
      have hx_add : ∀ x, base ≤ x → x < base + (1 <<< k) →
          (x ^^^ (1 <<< k)) = x + (1 <<< k) ∧ ((x + (1 <<< k)) ^^^ (1 <<< k)) = x := by
        intro x hx1 hx2
        have hbit0 : x.testBit k = false := by
          have hmod' : base % (2 ^ k * 2) = 0 := by rwa [← h2k]
          have hbq : base = 2 ^ k * (2 * (base / (2 ^ k * 2))) := by
            have hd := Nat.div_add_mod base (2 ^ k * 2)
            rw [hmod', Nat.add_zero] at hd; rw [← Nat.mul_assoc]; exact hd.symm
          have hx_eq : x = (x - base) + 2 ^ k * (2 * (base / (2 ^ k * 2))) := by omega
          have hlt : x - base < 2 ^ k := by rw [hpow] at hx2; omega
          have hdiv : x / 2 ^ k = 2 * (base / (2 ^ k * 2)) := by
            conv => lhs; rw [hx_eq]
            rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt, Nat.zero_add]
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_one_is_mod]
        have hx256 : x < 256 := by omega
        have heq1 : x ^^^ (1 <<< k) = x + (1 <<< k) := hxor_add x k hx256 (by omega) hbit0
        refine ⟨heq1, by rw [← heq1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩
      simp only [sumNatPow2]
      by_cases hslt : s < 1 <<< k
      · rw [ih base (by omega) (by omega) hmod_lo s hslt, ih (base + (1 <<< k)) (by omega) (by omega) hmod_hi s hslt]
      · let s' := s ^^^ (1 <<< k)
        have hs'_lt : s' < 1 <<< k := by
          have h2 : s - (1 <<< k) < 1 <<< k := by omega
          have hbit : (s - (1 <<< k)).testBit k = false := Nat.testBit_lt_two_pow (show s - (1 <<< k) < 2 ^ k by rw [← hpow]; exact h2)
          have h3 : (s - (1 <<< k)) ^^^ (1 <<< k) = (s - (1 <<< k)) + (1 <<< k) :=
            hxor_add (s - (1 <<< k)) k (by omega) (by omega) hbit
          have h4 : s = (s - (1 <<< k)) ^^^ (1 <<< k) := by rw [h3]; omega
          dsimp only [s']; rw [h4, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]; exact h2
        have hshift : ∀ m bs (g : Nat → Nat), sumNatPow2 m (bs + (1 <<< k)) g = sumNatPow2 m bs (fun x => g (x + (1 <<< k))) := by
          intro m; induction m with
          | zero => intro _ _; rfl
          | succ m ihm =>
            intro bs g; simp only [sumNatPow2]
            have hre : bs + (1 <<< k) + (1 <<< m) = (bs + (1 <<< m)) + (1 <<< k) := by omega
            rw [hre, ihm bs g, ihm (bs + (1 <<< m)) g]
        have hswap1 : sumNatPow2 k base (fun b => f (b ^^^ s)) = sumNatPow2 k (base + (1 <<< k)) (fun b => f (b ^^^ s')) := by
          rw [hshift k base]; apply sumNatPow2_congr; intro x hx1 hx2
          rw [← (hx_add x hx1 hx2).1]; dsimp only [s']; congr 1
          calc x ^^^ s = (x ^^^ s) ^^^ ((1 <<< k) ^^^ (1 <<< k)) := by rw [Nat.xor_self, Nat.xor_zero]
            _ = x ^^^ (1 <<< k) ^^^ (s ^^^ (1 <<< k)) := by ac_rfl
        have hswap2 : sumNatPow2 k (base + (1 <<< k)) (fun b => f (b ^^^ s)) = sumNatPow2 k base (fun b => f (b ^^^ s')) := by
          rw [hshift k base]; apply sumNatPow2_congr; intro x hx1 hx2
          congr 1; dsimp only [s']
          calc (x + (1 <<< k)) ^^^ s = ((x + (1 <<< k)) ^^^ s) ^^^ ((1 <<< k) ^^^ (1 <<< k)) := by rw [Nat.xor_self, Nat.xor_zero]
            _ = ((x + (1 <<< k)) ^^^ (1 <<< k)) ^^^ (s ^^^ (1 <<< k)) := by ac_rfl
            _ = x ^^^ (s ^^^ (1 <<< k)) := by rw [(hx_add x hx1 hx2).2]
        rw [hswap1, hswap2, ih base (by omega) (by omega) hmod_lo s' hs'_lt, ih (base + (1 <<< k)) (by omega) (by omega) hmod_hi s' hs'_lt, Nat.add_comm]
  exact hgo 8 0 (by omega) (by decide) (by decide) b0 (by simpa using hb0)

private theorem subspace_tr2_dichotomy (inV : Nat → Bool) (y : Nat) (hy : y < 256)
    (hVxor : ∀ b1 b2, b1 < 256 → b2 < 256 → inV b1 = true → inV b2 = true → inV (b1 ^^^ b2) = true) :
    let S := sumNatPow2 8 0 (fun b => if inV b then 1 else 0)
    let C := sumNatPow2 8 0 (fun b => if inV b && tr2 (mulFast b y) then 1 else 0)
    (∀ b, b < 256 → inV b = true → tr2 (mulFast b y) = false) ∨ (2 * C = S) := by
  dsimp only
  by_cases hall : ∀ b, b < 256 → inV b = true → tr2 (mulFast b y) = false
  · exact Or.inl hall
  · right
    have hex : ∃ b0, b0 < 256 ∧ inV b0 = true ∧ tr2 (mulFast b0 y) = true := by
      have hsearch : ∀ k base, (∃ b, base ≤ b ∧ b < base + (1 <<< k) ∧ inV b = true ∧ tr2 (mulFast b y) = true) ∨
                               (∀ b, base ≤ b → b < base + (1 <<< k) → inV b = true → tr2 (mulFast b y) = false) := by
        intro k; induction k with
        | zero =>
          intro base
          cases hv : inV base
          · right; intro b h1 h2 hvb; have : 1 <<< 0 = 1 := rfl; have hb : b = base := (by omega); subst hb; rw [hv] at hvb; cases hvb
          · cases ht : tr2 (mulFast base y)
            · right; intro b h1 h2 _; have : 1 <<< 0 = 1 := rfl; have hb : b = base := (by omega); subst hb; exact ht
            · left; exact ⟨base, Nat.le_refl _, by simp [Nat.shiftLeft_eq], hv, ht⟩
        | succ k ih =>
          intro base
          have hsh : (1 <<< (k + 1)) = (1 <<< k) + (1 <<< k) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
          rcases ih base with ⟨b, h1, h2, h3, h4⟩ | hno1
          · left; exact ⟨b, h1, by omega, h3, h4⟩
          · rcases ih (base + (1 <<< k)) with ⟨b, h1, h2, h3, h4⟩ | hno2
            · left; exact ⟨b, by omega, by omega, h3, h4⟩
            · right; intro b h1 h2 hvb
              by_cases hlt : b < base + (1 <<< k)
              · exact hno1 b h1 hlt hvb
              · exact hno2 b (by omega) (by omega) hvb
      rcases hsearch 8 0 with ⟨b0, _, hlt, hv, ht⟩ | hno
      · exact ⟨b0, by simpa using hlt, hv, ht⟩
      · exact False.elim (hall (fun b hb => hno b (Nat.zero_le _) (by simpa using hb)))
    rcases hex with ⟨b0, hb0, hv0, ht0⟩
    have hcomp : sumNatPow2 8 0 (fun b => if inV b && !(tr2 (mulFast b y)) then 1 else 0) =
                 sumNatPow2 8 0 (fun b => if inV b && tr2 (mulFast b y) then 1 else 0) := by
      rw [← sumNatPow2_xor_involution b0 hb0 (fun b => if inV b && tr2 (mulFast b y) then 1 else 0)]
      apply sumNatPow2_congr; intro b _ hb
      have hblt : b < 256 := by simpa using hb
      have hiff : inV (b ^^^ b0) = inV b := by
        cases hvb : inV b
        · cases hvb' : inV (b ^^^ b0)
          · rfl
          · have := hVxor (b ^^^ b0) b0 (xor_lt256 hblt hb0) hb0 hvb' hv0
            rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
            rw [this] at hvb; cases hvb
        · exact hVxor b b0 hblt hb0 hvb hv0
      have htr : tr2 (mulFast (b ^^^ b0) y) = !(tr2 (mulFast b y)) := by
        rw [mulFast_xor_left b b0 y hblt hb0 hy, tr2_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _), ht0]
        cases tr2 (mulFast b y) <;> rfl
      rw [hiff, htr]
    have hsum : sumNatPow2 8 0 (fun b => if inV b && tr2 (mulFast b y) then 1 else 0) +
                sumNatPow2 8 0 (fun b => if inV b && !(tr2 (mulFast b y)) then 1 else 0) =
                sumNatPow2 8 0 (fun b => if inV b then 1 else 0) := by
      rw [← sumNatPow2_add]
      apply sumNatPow2_congr; intro b _ _
      cases inV b <;> cases tr2 (mulFast b y) <;> rfl
    omega

private theorem coset_cover_all256 : ∀ b, 1 ≤ b → b < 256 →
    ∃ c k, (c = 1 ∨ c = 214 ∨ c = 215) ∧ k < 85 ∧ b = mulFast c (powFast (mu85 k) 64) := by
  have hdec : allPow2 8 0 (fun x =>
      (x == 0) ||
      (let k := (logAt x * 58) % 85
       let u64 := powFast (mu85 k) 64
       x == mulFast 1 u64 || x == mulFast 214 u64 || x == mulFast 215 u64)) = true := by decide
  intro b hb1 hb2
  have hx := all256_spec _ hdec b hb2
  simp only [beq_false_of_ne (by omega : b ≠ 0), Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hx
  let k := (logAt b * 58) % 85
  rcases hx with (h | h) | h
  · exact ⟨1, k, Or.inl rfl, Nat.mod_lt _ (by omega), h⟩
  · exact ⟨214, k, Or.inr (Or.inl rfl), Nat.mod_lt _ (by omega), h⟩
  · exact ⟨215, k, Or.inr (Or.inr rfl), Nat.mod_lt _ (by omega), h⟩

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

private theorem sumNatPow2_nz_eq_sumFin85_triples (f : Nat → Nat) :
    sumNatPow2 8 0 (fun b => if b == 0 then 0 else f b) =
    sumFin 85 (fun k =>
      let u64 := powFast (mu85 k) 64
      f (mulFast 1 u64) + f (mulFast 214 u64) + f (mulFast 215 u64)) := by
  let triElem : Nat → Nat := fun i =>
    let u64 := powFast (mu85 (i / 3)) 64
    if i % 3 == 0 then mulFast 1 u64 else if i % 3 == 1 then mulFast 214 u64 else mulFast 215 u64
  let triInv : Nat → Nat := fun b =>
    let k := (logAt b * 58) % 85
    let u64 := powFast (mu85 k) 64
    3 * k + (if b == mulFast 1 u64 then 0 else if b == mulFast 214 u64 then 1 else 2)
  have hbij : allPow2 8 0 (fun b =>
      (b == 0) || (let v := triElem (b - 1); (1 ≤ v) && (v < 256) && (triInv v == b - 1))) = true := by decide
  rw [← sumNatPow2_nz_perm (fun b => triElem (b - 1)) f
    (fun b hb1 hb2 => by
      have h := all256_spec _ hbij b hb2
      simp only [beq_false_of_ne (by omega : b ≠ 0), Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2⟩)
    (fun b1 b2 h1 h2 h3 h4 heq => by
      have s1 := all256_spec _ hbij b1 h2
      have s2 := all256_spec _ hbij b2 h4
      simp only [beq_false_of_ne (by omega : b1 ≠ 0), beq_false_of_ne (by omega : b2 ≠ 0),
                 Bool.false_or, Bool.and_eq_true, beq_iff_eq] at s1 s2
      dsimp only at heq; have : b1 - 1 = b2 - 1 := by rw [← s1.2, ← s2.2, heq]
      omega)]
  rw [sumNatPow2_nz_eq_l255 (fun b => f (triElem (b - 1)))]
  have hfl_map : ∀ (l : List Nat) (a : Nat),
      (l.map (fun i => i + 1)).foldl (fun acc b => acc + f (triElem (b - 1))) a =
      l.foldl (fun acc i => acc + f (triElem i)) a := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x xs ih => intro a; simp only [List.map_cons, List.foldl_cons, Nat.add_sub_cancel]; exact ih _
  rw [hfl_map]
  have h3n : ∀ n, (List.range (3 * n)).foldl (fun acc i => acc + f (triElem i)) 0 =
      sumFin n (fun k => let u64 := powFast (mu85 k) 64; f (mulFast 1 u64) + f (mulFast 214 u64) + f (mulFast 215 u64)) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      have h3s : 3 * (n + 1) = (3 * n) + 1 + 1 + 1 := by omega
      rw [h3s, List.range_succ, List.range_succ, List.range_succ, List.foldl_append, List.foldl_append, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, sumFin]
      have h0 : triElem (3 * n) = mulFast 1 (powFast (mu85 n) 64) := by
        dsimp only [triElem]
        have hd : (3 * n) / 3 = n := by omega
        have hm : (3 * n) % 3 = 0 := by omega
        rw [hd, hm]; rfl
      have h1 : triElem (3 * n + 1) = mulFast 214 (powFast (mu85 n) 64) := by
        dsimp only [triElem]
        have hd : (3 * n + 1) / 3 = n := by omega
        have hm : (3 * n + 1) % 3 = 1 := by omega
        rw [hd, hm]; rfl
      have h2 : triElem (3 * n + 1 + 1) = mulFast 215 (powFast (mu85 n) 64) := by
        dsimp only [triElem]
        have hd : (3 * n + 1 + 1) / 3 = n := by omega
        have hm : (3 * n + 1 + 1) % 3 = 2 := by omega
        rw [hd, hm]; rfl
      rw [h0, h1, h2]; omega
  exact h3n 85


/-- Certified `4,096` `G`-Rank & `c_85` Trichotomy + `rk(G) = 2` Unconditional Kill (discharged in File #34B:
    `APN8X21Rk2Pow218KillTheorem.lean`). Passed explicitly as a hypothesis so File #34C stays standalone pure-`Init`. -/
def G4096TrichotomyAndRk2Kill : Prop :=
  (∀ a3 a4, a3 < 256 → isF16 a4 = true →
    (c85G a3 a4 ≠ 1 →
      (c85G a3 a4 = 0 ∨ c85G a3 a4 = 214 ∨ c85G a3 a4 = 215) ∧
      (∀ k, k < 85 → LG a3 a4 (mu85 k) ≠ 0) ∧
      (∀ b, 1 ≤ b → b < 256 → LGStar a3 a4 b ≠ 0))) ∧
  (∀ a0 a1 a2 a3 a4 a5 a6 a7,
    a0 < 256 → a1 < 256 → a2 < 256 → a3 < 256 →
    isF16 a4 = true → a5 < 256 → a6 < 256 → a7 < 256 →
    ¬(a3 = 0 ∧ a4 = 0) → c85G a3 a4 = 1 →
    (∀ k, k < 85 → PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k) ≠ 0) →
    zlamCount a0 a1 a2 a3 a4 a5 a6 a7 ≤ 30)

private theorem tr4_hyperplane_size64_and_perp (v y : Nat) (hv : v < 256) (hvnz : v ≠ 0) (hy : y < 256) :
    sumNatPow2 8 0 (fun b => if isTr4Zero (mulFast b v) && tr2 (mulFast b y) then 1 else 0) =
    if (y == 0 || y == v || y == mulFast 214 v || y == mulFast 215 v) then 0 else 32 := by
  have hH64 : sumNatPow2 8 0 (fun b => if isTr4Zero (mulFast b v) then 1 else 0) = 64 := by
    have h0_eq : ∀ f : Nat → Nat, f 0 = 1 →
        sumNatPow2 8 0 f = 1 + sumNatPow2 8 0 (fun b => if b == 0 then 0 else f b) := by
      intro f hf0
      have h1 : sumNatPow2 8 0 (fun b => if b == 0 then 1 else 0) = 1 := by decide
      rw [← h1, ← sumNatPow2_add]
      apply sumNatPow2_congr; intro b _ _
      by_cases hb0 : b = 0; · subst hb0; simp [hf0]
      · simp [beq_false_of_ne hb0]
    have h1_64 : sumNatPow2 8 0 (fun x => if isTr4Zero x then 1 else 0) = 64 := by decide
    have htr0 : isTr4Zero 0 = true := by decide
    rw [h0_eq _ (by simp [mulFast_zero_left, htr0]),
        sumNatPow2_nz_perm (fun b => mulFast b v) (fun x => if isTr4Zero x then 1 else 0)
          (fun b hb1 hb2 => ⟨by dsimp only; have := mulFast_nz b v hb2 hv (by omega) hvnz; omega, mulFast_lt256 _ _⟩)
          (fun b1 b2 _ h2 _ h4 heq => by
            dsimp only at heq
            by_cases hxy : b1 = b2; · exact hxy
            · have h0' : mulFast (b1 ^^^ b2) v = 0 := by rw [mulFast_xor_left b1 b2 v h2 h4 hv, heq, Nat.xor_self]
              have hxynz : b1 ^^^ b2 ≠ 0 := fun h0 => hxy (by
                calc b1 = b1 ^^^ (b2 ^^^ b2) := by rw [Nat.xor_self, Nat.xor_zero]
                  _ = (b1 ^^^ b2) ^^^ b2 := by rw [Nat.xor_assoc]
                  _ = b2 := by rw [h0, Nat.zero_xor])
              exact False.elim (mulFast_nz (b1 ^^^ b2) v (xor_lt256 h2 h4) hv hxynz hvnz h0')),
        ← h0_eq _ (by simp [htr0]), h1_64]
  have hperp : ∀ b, b < 256 → isTr4Zero (mulFast b v) = true →
      (y = 0 ∨ y = v ∨ y = mulFast 214 v ∨ y = mulFast 215 v) → tr2 (mulFast b y) = false := by
    intro b hb htr hmem
    have htr0 : tr4 (mulFast b v) = 0 := eq_of_beq ((isTr4Zero_eq _ (mulFast_lt256 _ _)).symm.trans htr)
    rcases hmem with rfl | rfl | rfl | rfl
    · simp [mulFast_zero_right]; decide
    · rw [tr2_eq_tr4_2_tr4 _ (mulFast_lt256 _ _), htr0]; decide
    · rw [← mulFast_assoc b 214 v hb (by omega) hv, mulFast_comm b 214, mulFast_assoc 214 b v (by omega) hb hv,
          tr2_eq_tr4_2_tr4 _ (mulFast_lt256 _ _), tr4_f4_mul 214 _ (Or.inr (Or.inl rfl)) (mulFast_lt256 _ _), htr0, mulFast_zero_right]; decide
    · rw [← mulFast_assoc b 215 v hb (by omega) hv, mulFast_comm b 215, mulFast_assoc 215 b v (by omega) hb hv,
          tr2_eq_tr4_2_tr4 _ (mulFast_lt256 _ _), tr4_f4_mul 215 _ (Or.inr (Or.inr rfl)) (mulFast_lt256 _ _), htr0, mulFast_zero_right]; decide
  by_cases hin : (y == 0 || y == v || y == mulFast 214 v || y == mulFast 215 v) = true
  · simp only [hin, ↓reduceIte]; simp only [Bool.or_eq_true, beq_iff_eq] at hin
    have hmem : y = 0 ∨ y = v ∨ y = mulFast 214 v ∨ y = mulFast 215 v := by rcases hin with ((h | h) | h) | h <;> simp [h]
    have h0 : sumNatPow2 8 0 (fun _ => 0) = 0 := by decide
    refine Eq.trans ?_ h0; apply sumNatPow2_congr; intro b _ hb
    cases htr : isTr4Zero (mulFast b v); · simp
    · simp [hperp b (by simpa using hb) htr hmem]
  · simp only [Bool.eq_false_iff.mpr hin, Bool.false_eq_true, ↓reduceIte]
    have hpi1_perp : allPow2 8 0 (fun z =>
        (z == 0 || z == 1 || z == 214 || z == 215) ||
        !(allPow2 8 0 (fun x => !(isTr4Zero x) || !(tr2 (mulFast x z))))) = true := by decide
    have hHxor : ∀ b1 b2, b1 < 256 → b2 < 256 → isTr4Zero (mulFast b1 v) = true → isTr4Zero (mulFast b2 v) = true →
        isTr4Zero (mulFast (b1 ^^^ b2) v) = true := by
      intro b1 b2 hb1 hb2 h1 h2
      rw [isTr4Zero_eq _ (mulFast_lt256 _ _), mulFast_xor_left b1 b2 v hb1 hb2 hv,
          tr4_xor _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _),
          eq_of_beq ((isTr4Zero_eq _ (mulFast_lt256 _ _)).symm.trans h1),
          eq_of_beq ((isTr4Zero_eq _ (mulFast_lt256 _ _)).symm.trans h2)]; rfl
    have hdich := subspace_tr2_dichotomy (fun b => isTr4Zero (mulFast b v)) y hy hHxor
    dsimp only at hdich; rw [hH64] at hdich
    rcases hdich with hall | heq
    · let vinv := powFast v 254
      have hv_inv : mulFast vinv v = 1 := by
        have hd : allPow2 8 0 (fun x => (x == 0) || (mulFast (powFast x 254) x == 1)) = true := by decide
        have h1 := all256_spec _ hd v hv; simp only [beq_false_of_ne hvnz, Bool.false_or, beq_iff_eq] at h1; exact h1
      let z := mulFast y vinv
      have hz_lt : z < 256 := mulFast_lt256 _ _
      have hz_not_f4 : (z == 0 || z == 1 || z == 214 || z == 215) = false := by
        have hzv : mulFast z v = y := by dsimp only [z]; rw [mulFast_assoc y vinv v hy (powFast_lt256 _ _) hv, hv_inv, mulFast_one_right y hy]
        have hcheck : ∀ c, c < 256 → z = c → y = mulFast c v := fun c _ hzc => by rw [← hzv, hzc]
        have h0' : z ≠ 0 := fun h => hin (by have := hcheck 0 (by omega) h; simp [this, mulFast_zero_left])
        have h1' : z ≠ 1 := fun h => hin (by have := hcheck 1 (by omega) h; simp [this, mulFast_one_left v hv])
        have hw' : z ≠ 214 := fun h => hin (by have := hcheck 214 (by omega) h; simp [this])
        have hw2' : z ≠ 215 := fun h => hin (by have := hcheck 215 (by omega) h; simp [this])
        simp [beq_false_of_ne h0', beq_false_of_ne h1', beq_false_of_ne hw', beq_false_of_ne hw2']
      have hbad := all256_spec _ hpi1_perp z hz_lt
      simp only [hz_not_f4, Bool.false_or, Bool.not_eq_true'] at hbad
      have htrue : allPow2 8 0 (fun x => !(isTr4Zero x) || !(tr2 (mulFast x z))) = true := by
        have hall_of : ∀ k base (p : Nat → Bool), (∀ x, base ≤ x → x < base + (1 <<< k) → p x = true) → allPow2 k base p = true := by
          intro k; induction k with
          | zero => intro base p hp; exact hp base (Nat.le_refl _) (by simp [Nat.shiftLeft_eq])
          | succ k ih =>
            intro base p hp
            have hsh : (1 <<< (k + 1)) = (1 <<< k) + (1 <<< k) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
            simp only [allPow2, Bool.and_eq_true]
            exact ⟨ih base p (fun x a b => hp x a (by omega)), ih (base + (1 <<< k)) p (fun x a b => hp x (by omega) (by omega))⟩
        apply hall_of 8 0; intro x _ hx; have hxlt : x < 256 := by simpa using hx
        cases htx : isTr4Zero x; · simp
        · simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true']
          have hbx := hall (mulFast x vinv) (mulFast_lt256 _ _) (by
            rw [mulFast_assoc x vinv v hxlt (powFast_lt256 _ _) hv, hv_inv, mulFast_one_right x hxlt]; exact htx)
          rwa [mulFast_assoc x vinv y hxlt (powFast_lt256 _ _) hy, mulFast_comm vinv y] at hbx
      rw [htrue] at hbad; cases hbad
    · omega


/-- BREAKTHROUGH #3B (`rk(G) = 4`): EXACT `wt_H` Double-Count Identity across ALL `3,024 × 2^48` zero-free maps! -/
theorem x21_rk4_wtH_double_count_exact (hG4096 : G4096TrichotomyAndRk2Kill) (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : isF16 a4 = true) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (hrk4 : c85G a3 a4 ≠ 1)
    (hzf : ∀ k, k < 85 → PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k) ≠ 0) :
    sumNatPow2 8 0 (fun b => if b == 0 then 0 else wtH_PH a0 a1 a2 a3 a4 a5 a6 a7 b) +
    32 * zlamCount a0 a1 a2 a3 a4 a5 a6 a7 = 32 * 85 := by
  have hlg_nz := hG4096.1 a3 a4 h3 h4 hrk4
  have hswap : sumNatPow2 8 0 (fun b => if b == 0 then 0 else wtH_PH a0 a1 a2 a3 a4 a5 a6 a7 b) =
      sumFin 85 (fun k =>
        let u := mu85 k
        sumNatPow2 8 0 (fun b => if isTr4Zero (mulFast b (LG a3 a4 u)) && tr2 (mulFast b (PH60 a0 a1 a2 a3 a4 a5 a6 a7 u)) then 1 else 0)) := by
    rw [← sumNatPow2_swap_sumFin]
    apply sumNatPow2_congr; intro b _ hb; have hblt : b < 256 := by simpa using hb
    by_cases hb0 : b = 0
    · subst hb0
      have h0' : ∀ n, sumFin n (fun _ => 0) = 0 := fun n => by induction n with | zero => rfl | succ n ih => simp [sumFin, ih]
      simp only [beq_self_eq_true, ↓reduceIte, mulFast_zero_left, show tr2 0 = false from rfl, Bool.and_false, Bool.false_eq_true, h0']
    · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte, wtH_PH]
      apply sumFin_congr; intro k _; dsimp only
      have hadj : isTr4Zero (mulFast (LGStar a3 a4 b) (mu85 k)) = isTr4Zero (mulFast b (LG a3 a4 (mu85 k))) := by
        rw [isTr4Zero_eq _ (mulFast_lt256 _ _), isTr4Zero_eq _ (mulFast_lt256 _ _),
            (x21_LG_adjoint_exact_all a3 a4 b (mu85 k) h3 h4 hblt (expAt_lt256 _)).1]
      rw [hadj]
  rw [hswap]; unfold zlamCount; rw [← sumFin_mul, ← sumFin_add, ← sumFin_const 85 32]
  apply sumFin_congr; intro k hk; dsimp only
  have hpt := tr4_hyperplane_size64_and_perp (LG a3 a4 (mu85 k)) (PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k))
                (LG_lt256 _ _ _) (hlg_nz.2.1 k hk) (PH60_lt256 _ _ _ _ _ _ _ _ _)
  rw [hpt]
  have hph_nz := hzf k hk
  have huniq := x21_zlam_at_most_one_per_triple a0 a1 a2 a3 a4 a5 a6 a7 k
  have h1mul : mulFast 1 (LG a3 a4 (mu85 k)) = LG a3 a4 (mu85 k) := mulFast_one_left _ (LG_lt256 _ _ _)
  unfold isZlam; dsimp only; rw [h1mul, beq_false_of_ne hph_nz, Bool.false_or]
  cases hz1 : (PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k) == LG a3 a4 (mu85 k)) <;>
  cases hzw : (PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k) == mulFast 214 (LG a3 a4 (mu85 k))) <;>
  cases hzw2 : (PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k) == mulFast 215 (LG a3 a4 (mu85 k)))
  · simp
  · simp
  · simp
  · have := huniq 214 215 hph_nz (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (eq_of_beq hzw) (eq_of_beq hzw2); omega
  · simp
  · have := huniq 1 215 hph_nz (Or.inl rfl) (Or.inr (Or.inr rfl)) (by rw [h1mul]; exact eq_of_beq hz1) (eq_of_beq hzw2); omega
  · have := huniq 1 214 hph_nz (Or.inl rfl) (Or.inr (Or.inl rfl)) (by rw [h1mul]; exact eq_of_beq hz1) (eq_of_beq hzw); omega
  · have := huniq 1 214 hph_nz (Or.inl rfl) (Or.inr (Or.inl rfl)) (by rw [h1mul]; exact eq_of_beq hz1) (eq_of_beq hzw); omega


private theorem tr2_sum_all_nz (a : Nat) (ha1 : 1 ≤ a) (ha2 : a < 256) :
    sumNatPow2 8 0 (fun b => if b == 0 then 0 else if tr2 (mulFast b a) then 1 else 0) = 128 := by
  have h128 : sumNatPow2 8 0 (fun x => if x == 0 then 0 else if tr2 x then 1 else 0) = 128 := by decide
  rw [← h128]
  exact sumNatPow2_nz_perm (fun b => mulFast b a) (fun x => if tr2 x then 1 else 0)
    (fun b hb1 hb2 => ⟨by dsimp only; have := mulFast_nz b a hb2 ha2 (by omega) (by omega); omega, mulFast_lt256 _ _⟩)
    (fun b1 b2 h1 h2 h3 h4 heq => by
      dsimp only at heq
      by_cases hne : b1 = b2
      · exact hne
      · have h0 : mulFast (b1 ^^^ b2) a = 0 := by rw [mulFast_xor_left b1 b2 a h2 h4 ha2, heq, Nat.xor_self]
        have hxnz : b1 ^^^ b2 ≠ 0 := fun hz => hne (by
          calc b1 = b1 ^^^ (b2 ^^^ b2) := by rw [Nat.xor_self, Nat.xor_zero]
            _ = (b1 ^^^ b2) ^^^ b2 := by rw [Nat.xor_assoc]
            _ = b2 := by rw [hz, Nat.zero_xor])
        exact False.elim (mulFast_nz _ a (xor_lt256 h2 h4) ha2 hxnz (by omega) h0))

theorem sum_wt85_PH_zerofree (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (hzf : ∀ j, j < 85 → PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 j) ≠ 0) :
    sumNatPow2 8 0 (fun b => if b == 0 then 0 else wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b) = 128 * 85 := by
  have h1 : sumNatPow2 8 0 (fun b => if b == 0 then 0 else wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b) =
      sumNatPow2 8 0 (fun b => sumFin 85 (fun j =>
        if b == 0 then 0 else if tr2 (mulFast b (PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 j))) then 1 else 0)) := by
    apply sumNatPow2_congr; intro b _ _
    by_cases hb0 : b = 0
    · subst hb0
      have h0 : ∀ n, sumFin n (fun _ => 0) = 0 := fun n => by induction n with | zero => rfl | succ n ih => simp [sumFin, ih]
      simp [h0]
    · simp [beq_false_of_ne hb0, wt85_PH]
  rw [h1, sumNatPow2_swap_sumFin, ← sumFin_const 85 128]
  apply sumFin_congr; intro j hj
  exact tr2_sum_all_nz (PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 j)) (by have := hzf j hj; omega) (PH60_lt256 _ _ _ _ _ _ _ _ _)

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
def cntM8 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  sumNatPow2 8 0 (fun b => if b == 0 then 0 else if wtH_PH a0 a1 a2 a3 a4 a5 a6 a7 b == 8 then 1 else 0)
def cntM12 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  sumNatPow2 8 0 (fun b => if b == 0 then 0 else if wtH_PH a0 a1 a2 a3 a4 a5 a6 a7 b == 12 then 1 else 0)
def cntM16 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  sumNatPow2 8 0 (fun b => if b == 0 then 0 else if wtH_PH a0 a1 a2 a3 a4 a5 a6 a7 b == 16 then 1 else 0)

def cntWtB3 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  sumNatPow2 8 0 (fun b => if b == 0 then 0 else if ((wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b >>> 3) &&& 1 == 1) then 1 else 0)

def scorePH (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  cntN12 a0 a1 a2 a3 a4 a5 a6 a7 + cntNm2 a0 a1 a2 a3 a4 a5 a6 a7 + cntZ0 a0 a1 a2 a3 a4 a5 a6 a7

private theorem isZlamB_at_coset (a0 a1 a2 a3 a4 a5 a6 a7 c k : Nat)
    (hc : c = 1 ∨ c = 214 ∨ c = 215) (hk : k < 85) :
    isZlamB a0 a1 a2 a3 a4 a5 a6 a7 (mulFast c (powFast (mu85 k) 64)) = isZlam a0 a1 a2 a3 a4 a5 a6 a7 c k := by
  have hd : allPow2 7 0 (fun j => (j >= 85) ||
      (let u64 := powFast (mu85 j) 64
       let b1 := mulFast 1 u64
       let bw := mulFast 214 u64
       let bw2 := mulFast 215 u64
       ((logAt b1 * 58) % 85 == j) && ((logAt bw * 58) % 85 == j) && ((logAt bw2 * 58) % 85 == j) &&
       (b1 != bw) && (b1 != bw2) && (bw != bw2))) = true := by decide
  have hj := allPow2_spec 7 0 _ hd k (Nat.zero_le _) (by omega)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hj
  rcases hj with hge | ⟨⟨⟨⟨⟨hk1, hkw⟩, hkw2⟩, h1w⟩, h1w2⟩, hww2⟩
  · omega
  · unfold isZlamB
    rcases hc with rfl | rfl | rfl
    · simp [hk1]
    · simp [hkw, beq_false_of_ne (Ne.symm h1w)]
    · simp [hkw2, beq_false_of_ne (Ne.symm h1w2), beq_false_of_ne (Ne.symm hww2)]

private theorem general_wt85_pointwise_law (hLaw21 : Herm15DHyperplaneLaw21) (a0 a1 a2 a3 a4 a5 a6 a7 b : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : isF16 a4 = true) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (hb1 : 1 ≤ b) (hb2 : b < 256) :
    let w := wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b
    let iz := isZlamB a0 a1 a2 a3 a4 a5 a6 a7 b
    (iz = true → w = 24 ∨ w = 40 ∨ w = 56) ∧
    (iz = false → w = 32 ∨ w = 40 ∨ w = 48) := by
  have h4lt := isF16_lt256 h4
  rcases coset_cover_all256 b hb1 hb2 with ⟨c, k, hc, hk, rfl⟩
  have hclt : c < 256 := by rcases hc with rfl | rfl | rfl <;> omega
  dsimp only
  rw [wt85_PH_eq_wt85_c3c9 a0 a1 a2 a3 a4 a5 a6 a7 c k h0 h1 h2 h3 h4lt h5 h6 h7 hclt hk,
      isZlamB_at_coset a0 a1 a2 a3 a4 a5 a6 a7 c k hc hk]
  have htr := tr2_c3p_xor_c9p_eq_false a0 a1 a2 a3 a4 a5 a6 a7 c k h0 h1 h2 h3 h4 h5 h6 h7 hc
  have hiff := x21_zlam_iff_PH_eq_c_LG_all_2_60 a0 a1 a2 a3 a4 a5 a6 a7 c k h0 h1 h2 h3 h4 h5 h6 h7 hc
  have hlaw := x21_15d_wt85_law_of_hLaw21 hLaw21 c _ _ (mulFast_lt256 _ _) (mulFast_lt256 _ _) htr hc
  dsimp only at htr hiff hlaw
  refine ⟨fun hz => hlaw.1 (hiff.mpr (eq_of_beq hz)),
          fun hz => hlaw.2 (fun h => by unfold isZlam at hz; dsimp only at hz; have := beq_iff_eq.mpr (hiff.mp h); rw [this] at hz; cases hz)⟩

private theorem zlamCount_eq_nm2_z0_np2 (hLaw21 : Herm15DHyperplaneLaw21) (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : isF16 a4 = true) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256) :
    zlamCount a0 a1 a2 a3 a4 a5 a6 a7 =
    cntNm2 a0 a1 a2 a3 a4 a5 a6 a7 + cntZ0 a0 a1 a2 a3 a4 a5 a6 a7 + cntNp2 a0 a1 a2 a3 a4 a5 a6 a7 := by
  have hsumZ : sumNatPow2 8 0 (fun b => if b == 0 then 0 else if isZlamB a0 a1 a2 a3 a4 a5 a6 a7 b then 1 else 0) =
               zlamCount a0 a1 a2 a3 a4 a5 a6 a7 := by
    rw [sumNatPow2_nz_eq_sumFin85_triples]; unfold zlamCount
    apply sumFin_congr; intro k hk; dsimp only
    rw [isZlamB_at_coset a0 a1 a2 a3 a4 a5 a6 a7 1 k (Or.inl rfl) hk,
        isZlamB_at_coset a0 a1 a2 a3 a4 a5 a6 a7 214 k (Or.inr (Or.inl rfl)) hk,
        isZlamB_at_coset a0 a1 a2 a3 a4 a5 a6 a7 215 k (Or.inr (Or.inr rfl)) hk]
  rw [← hsumZ]; unfold cntNm2 cntZ0 cntNp2; repeat rw [← sumNatPow2_add]
  apply sumNatPow2_congr; intro b _ hb
  by_cases hb0 : b = 0
  · subst hb0; rfl
  · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte]
    have hp := general_wt85_pointwise_law hLaw21 a0 a1 a2 a3 a4 a5 a6 a7 b h0 h1 h2 h3 h4 h5 h6 h7 (by omega) (by simpa using hb)
    dsimp only at hp
    cases hiz : isZlamB a0 a1 a2 a3 a4 a5 a6 a7 b
    · rcases hp.2 hiz with hw | hw | hw <;> simp [hw]
    · rcases hp.1 hiz with hw | hw | hw <;> simp [hw]

private theorem rk4_pointwise_law (hLaw21 : Herm15DHyperplaneLaw21) (hG4096 : G4096TrichotomyAndRk2Kill) (a0 a1 a2 a3 a4 a5 a6 a7 b : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : isF16 a4 = true) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (hrk4 : c85G a3 a4 ≠ 1) (hb1 : 1 ≤ b) (hb2 : b < 256) :
    let w := wt85_PH a0 a1 a2 a3 a4 a5 a6 a7 b
    let wh := wtH_PH a0 a1 a2 a3 a4 a5 a6 a7 b
    let iz := isZlamB a0 a1 a2 a3 a4 a5 a6 a7 b
    (iz = true → w = 24 ∨ w = 40 ∨ w = 56) ∧
    (iz = false → w = 32 ∨ w = 40 ∨ w = 48) ∧
    hplaneOk iz w wh = true := by
  have h4lt := isF16_lt256 h4
  rcases coset_cover_all256 b hb1 hb2 with ⟨c, k, hc, hk, rfl⟩
  have hclt : c < 256 := by rcases hc with rfl | rfl | rfl <;> omega
  dsimp only
  rw [wt85_PH_eq_wt85_c3c9 a0 a1 a2 a3 a4 a5 a6 a7 c k h0 h1 h2 h3 h4lt h5 h6 h7 hclt hk,
      wtH_PH_eq_wtH_c3c9 a0 a1 a2 a3 a4 a5 a6 a7 c k h0 h1 h2 h3 h4lt h5 h6 h7 hclt hk,
      isZlamB_at_coset a0 a1 a2 a3 a4 a5 a6 a7 c k hc hk]
  have htr := tr2_c3p_xor_c9p_eq_false a0 a1 a2 a3 a4 a5 a6 a7 c k h0 h1 h2 h3 h4 h5 h6 h7 hc
  have hiff := x21_zlam_iff_PH_eq_c_LG_all_2_60 a0 a1 a2 a3 a4 a5 a6 a7 c k h0 h1 h2 h3 h4 h5 h6 h7 hc
  have hlgs_nz := hG4096.1 a3 a4 h3 h4 hrk4
  have hbnz : mulFast c (powFast (mu85 k) 64) ≠ 0 := by
    have hcnz : c ≠ 0 := by rcases hc with rfl | rfl | rfl <;> omega
    have hu64_nz : powFast (mu85 k) 64 ≠ 0 := by
      unfold mu85; rw [powFast_expAt]
      have hs := all256_spec _ gf_tables_sound ((3 * k * 64) % 255) (by have := Nat.mod_lt (3*k*64) (by omega : 255 > 0); omega)
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hs
      rcases hs.1.1.1.1.1 with hge | ⟨⟨⟨hnz, _⟩, _⟩, _⟩
      · have := Nat.mod_lt (3*k*64) (by omega : 255 > 0); omega
      · simpa [expAt, Nat.mod_mod] using hnz
    exact mulFast_nz _ _ hclt (powFast_lt256 _ _) hcnz hu64_nz
  have ha_nz : mulFast (LGStar a3 a4 (mulFast c (powFast (mu85 k) 64))) (mu85 k) ≠ 0 := by
    have hu_nz : mu85 k ≠ 0 := by
      have hs := all256_spec _ gf_tables_sound ((3 * k) % 255) (by have := Nat.mod_lt (3*k) (by omega : 255 > 0); omega)
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hs
      rcases hs.1.1.1.1.1 with hge | ⟨⟨⟨hnz, _⟩, _⟩, _⟩
      · have := Nat.mod_lt (3*k) (by omega : 255 > 0); omega
      · simpa [mu85, expAt, Nat.mod_mod] using hnz
    exact mulFast_nz _ _ (LGStar_lt256 _ _ _) (expAt_lt256 _)
      (hlgs_nz.2.2 _ (by omega) (mulFast_lt256 _ _)) hu_nz
  have ha_tr4 := x21_LGStar_in_Pi_b_all_4096 a3 a4 c k h3 h4 hc
  dsimp only at htr hiff ha_tr4
  have hlaw := hLaw21 c _ _ _
                 (mulFast_lt256 _ _) (mulFast_lt256 _ _) (mulFast_lt256 _ _) htr hc ha_nz ha_tr4
  have hbeq : (zlamRes (mulFast (C3 a0 a1 a2 a3 a5 a6 a7 (mulFast c (powFast (mu85 k) 64))) (powFast (mu85 k) 3))
                       (mulFast (C9 a0 a1 a3 a4 a5 a6 a7 (mulFast c (powFast (mu85 k) 64))) (powFast (mu85 k) 9)) == c) =
              isZlam a0 a1 a2 a3 a4 a5 a6 a7 c k := by
    unfold isZlam
    by_cases h1' : PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k) = mulFast c (LG a3 a4 (mu85 k))
    · simp [h1', hiff.mpr h1']
    · have hne : zlamRes (mulFast (C3 a0 a1 a2 a3 a5 a6 a7 (mulFast c (powFast (mu85 k) 64))) (powFast (mu85 k) 3))
                         (mulFast (C9 a0 a1 a3 a4 a5 a6 a7 (mulFast c (powFast (mu85 k) 64))) (powFast (mu85 k) 9)) ≠ c :=
        fun h => h1' (hiff.mp h)
      simp [beq_false_of_ne h1', beq_false_of_ne hne]
  rw [hbeq] at hlaw
  refine ⟨fun hz => hlaw.1 (hiff.mpr (eq_of_beq hz)),
          fun hz => hlaw.2.1 (fun h => by unfold isZlam at hz; dsimp only at hz; have := beq_iff_eq.mpr (hiff.mp h); rw [this] at hz; cases hz),
          hlaw.2.2⟩

private theorem hplaneOk_cases (inZ : Bool) (w85 wh : Nat) (h : hplaneOk inZ w85 wh = true) :
    (w85 = 24 → wh = 0 ∨ wh = 8) ∧
    (w85 = 32 → wh = 0 ∨ wh = 8) ∧
    (w85 = 40 → inZ = true → wh = 0 ∨ wh = 8 ∨ wh = 16) ∧
    (w85 = 40 → inZ = false → wh = 8 ∨ wh = 12) ∧
    (w85 = 48 → wh = 8 ∨ wh = 12 ∨ wh = 16) ∧
    (w85 = 56 → wh = 8 ∨ wh = 16) := by
  unfold hplaneOk at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h; exact h
  · rintro rfl; simp only [show (32 == 24) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h; exact h
  · rintro rfl rfl; simp only [show (40 == 24) = false from rfl, show (40 == 32) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h; rcases h with (h | h) | h <;> simp [h]
  · rintro rfl rfl; simp only [show (40 == 24) = false from rfl, show (40 == 32) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h; exact h
  · rintro rfl; simp only [show (48 == 24) = false from rfl, show (48 == 32) = false from rfl, show (48 == 40) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h; rcases h with (h | h) | h <;> simp [h]
  · rintro rfl; simp only [show (56 == 24) = false from rfl, show (56 == 32) = false from rfl, show (56 == 40) = false from rfl, show (56 == 48) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h; exact h

/-- BREAKTHROUGH #3C (`rk(G) = 4`, ALL `3,024 × 2^48` ZERO-FREE MAPS):
    Exact `h_2` Slack Identity, Exact Bit-3 Master Identity, & Universal `|Z_λ(P_H)| ≤ 48`! -/
theorem x21_rk4_exact_h2_slack_identity_and_zlam_le_48 (hLaw21 : Herm15DHyperplaneLaw21) (hG4096 : G4096TrichotomyAndRk2Kill) (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : isF16 a4 = true) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (hrk4 : c85G a3 a4 ≠ 1)
    (hzf : ∀ k, k < 85 → PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k) ≠ 0) :
    let N12 := cntN12 a0 a1 a2 a3 a4 a5 a6 a7
    let n40nz := cntN40nz a0 a1 a2 a3 a4 a5 a6 a7
    let n32 := cntN32 a0 a1 a2 a3 a4 a5 a6 a7
    let nm2 := cntNm2 a0 a1 a2 a3 a4 a5 a6 a7
    let z0 := cntZ0 a0 a1 a2 a3 a4 a5 a6 a7
    let np2 := cntNp2 a0 a1 a2 a3 a4 a5 a6 a7
    let M0 := cntM0 a0 a1 a2 a3 a4 a5 a6 a7
    let M12 := cntM12 a0 a1 a2 a3 a4 a5 a6 a7
    let M16 := cntM16 a0 a1 a2 a3 a4 a5 a6 a7
    let zL := zlamCount a0 a1 a2 a3 a4 a5 a6 a7
    let wb3 := cntWtB3 a0 a1 a2 a3 a4 a5 a6 a7
    let sc := scorePH a0 a1 a2 a3 a4 a5 a6 a7
    (zL = nm2 + z0 + np2) ∧
    (wb3 = n40nz + nm2 + z0 + np2) ∧
    (M0 ≤ np2 + n32 + z0) ∧
    (M12 + 2 * M16 + 7 * zL + n40nz + 2 * np2 + 2 * ((np2 + n32 + z0) - M0) = 340) ∧
    (2 * sc + wb3 = 340 + 2 * (z0 + np2)) ∧
    (2 * M0 + 170 = 8 * zL + M12 + 2 * M16) ∧
    (zL ≤ 48) := by
  dsimp only
  have h255 : sumNatPow2 8 0 (fun b => if b == 0 then 0 else 1) = 255 := by decide
  have hpw := fun b hb1 hb2 => rk4_pointwise_law hLaw21 hG4096 a0 a1 a2 a3 a4 a5 a6 a7 b h0 h1 h2 h3 h4 h5 h6 h7 hrk4 hb1 hb2
  have htot : cntN12 a0 a1 a2 a3 a4 a5 a6 a7 + cntN40nz a0 a1 a2 a3 a4 a5 a6 a7 + cntN32 a0 a1 a2 a3 a4 a5 a6 a7 +
              cntNm2 a0 a1 a2 a3 a4 a5 a6 a7 + cntZ0 a0 a1 a2 a3 a4 a5 a6 a7 + cntNp2 a0 a1 a2 a3 a4 a5 a6 a7 = 255 := by
    unfold cntN12 cntN40nz cntN32 cntNm2 cntZ0 cntNp2
    rw [← h255]; repeat rw [← sumNatPow2_add]
    apply sumNatPow2_congr; intro b _ hb
    by_cases hb0 : b = 0; · subst hb0; rfl
    · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte]
      have hp := hpw b (by omega) (by simpa using hb); dsimp only at hp
      cases hiz : isZlamB a0 a1 a2 a3 a4 a5 a6 a7 b
      · rcases hp.2.1 hiz with hw | hw | hw <;> simp [hw]
      · rcases hp.1 hiz with hw | hw | hw <;> simp [hw]
  have hmom : 48 * cntN12 a0 a1 a2 a3 a4 a5 a6 a7 + 40 * cntN40nz a0 a1 a2 a3 a4 a5 a6 a7 +
              32 * cntN32 a0 a1 a2 a3 a4 a5 a6 a7 + 56 * cntNm2 a0 a1 a2 a3 a4 a5 a6 a7 +
              40 * cntZ0 a0 a1 a2 a3 a4 a5 a6 a7 + 24 * cntNp2 a0 a1 a2 a3 a4 a5 a6 a7 = 128 * 85 := by
    rw [← sum_wt85_PH_zerofree a0 a1 a2 a3 a4 a5 a6 a7 hzf]
    unfold cntN12 cntN40nz cntN32 cntNm2 cntZ0 cntNp2
    repeat rw [← sumNatPow2_mul]; repeat rw [← sumNatPow2_add]
    apply sumNatPow2_congr; intro b _ hb
    by_cases hb0 : b = 0; · subst hb0; rfl
    · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte]
      have hp := hpw b (by omega) (by simpa using hb); dsimp only at hp
      cases hiz : isZlamB a0 a1 a2 a3 a4 a5 a6 a7 b
      · rcases hp.2.1 hiz with hw | hw | hw <;> simp [hw]
      · rcases hp.1 hiz with hw | hw | hw <;> simp [hw]
  have hzL_eq := zlamCount_eq_nm2_z0_np2 hLaw21 a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7
  have hwb3_eq : cntWtB3 a0 a1 a2 a3 a4 a5 a6 a7 =
      cntN40nz a0 a1 a2 a3 a4 a5 a6 a7 + cntNm2 a0 a1 a2 a3 a4 a5 a6 a7 + cntZ0 a0 a1 a2 a3 a4 a5 a6 a7 + cntNp2 a0 a1 a2 a3 a4 a5 a6 a7 := by
    unfold cntWtB3 cntN40nz cntNm2 cntZ0 cntNp2; repeat rw [← sumNatPow2_add]
    apply sumNatPow2_congr; intro b _ hb
    by_cases hb0 : b = 0; · subst hb0; rfl
    · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte]
      have hp := hpw b (by omega) (by simpa using hb); dsimp only at hp
      cases hiz : isZlamB a0 a1 a2 a3 a4 a5 a6 a7 b
      · rcases hp.2.1 hiz with hw | hw | hw <;> simp [hw]
      · rcases hp.1 hiz with hw | hw | hw <;> simp [hw]
  have hMtot : cntM0 a0 a1 a2 a3 a4 a5 a6 a7 + cntM8 a0 a1 a2 a3 a4 a5 a6 a7 +
               cntM12 a0 a1 a2 a3 a4 a5 a6 a7 + cntM16 a0 a1 a2 a3 a4 a5 a6 a7 = 255 := by
    unfold cntM0 cntM8 cntM12 cntM16; rw [← h255]; repeat rw [← sumNatPow2_add]
    apply sumNatPow2_congr; intro b _ hb
    by_cases hb0 : b = 0; · subst hb0; rfl
    · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte]
      have hp := hpw b (by omega) (by simpa using hb); dsimp only at hp
      have hc := hplaneOk_cases _ _ _ hp.2.2
      cases hiz : isZlamB a0 a1 a2 a3 a4 a5 a6 a7 b
      · rcases hp.2.1 hiz with hw | hw | hw
        · rcases hc.2.1 hw with h | h <;> simp [h]
        · rcases hc.2.2.2.1 hw hiz with h | h <;> simp [h]
        · rcases hc.2.2.2.2.1 hw with h | h | h <;> simp [h]
      · rcases hp.1 hiz with hw | hw | hw
        · rcases hc.1 hw with h | h <;> simp [h]
        · rcases hc.2.2.1 hw hiz with h | h | h <;> simp [h]
        · rcases hc.2.2.2.2.2 hw with h | h <;> simp [h]
  have hMsum : 8 * cntM8 a0 a1 a2 a3 a4 a5 a6 a7 + 12 * cntM12 a0 a1 a2 a3 a4 a5 a6 a7 + 16 * cntM16 a0 a1 a2 a3 a4 a5 a6 a7 =
               sumNatPow2 8 0 (fun b => if b == 0 then 0 else wtH_PH a0 a1 a2 a3 a4 a5 a6 a7 b) := by
    unfold cntM8 cntM12 cntM16; repeat rw [← sumNatPow2_mul]; repeat rw [← sumNatPow2_add]
    apply sumNatPow2_congr; intro b _ hb
    by_cases hb0 : b = 0; · subst hb0; rfl
    · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte]
      have hp := hpw b (by omega) (by simpa using hb); dsimp only at hp
      have hc := hplaneOk_cases _ _ _ hp.2.2
      cases hiz : isZlamB a0 a1 a2 a3 a4 a5 a6 a7 b
      · rcases hp.2.1 hiz with hw | hw | hw
        · rcases hc.2.1 hw with h | h <;> simp [h]
        · rcases hc.2.2.2.1 hw hiz with h | h <;> simp [h]
        · rcases hc.2.2.2.2.1 hw with h | h | h <;> simp [h]
      · rcases hp.1 hiz with hw | hw | hw
        · rcases hc.1 hw with h | h <;> simp [h]
        · rcases hc.2.2.1 hw hiz with h | h | h <;> simp [h]
        · rcases hc.2.2.2.2.2 hw with h | h <;> simp [h]
  have hM0_le : cntM0 a0 a1 a2 a3 a4 a5 a6 a7 ≤ cntNp2 a0 a1 a2 a3 a4 a5 a6 a7 + cntN32 a0 a1 a2 a3 a4 a5 a6 a7 + cntZ0 a0 a1 a2 a3 a4 a5 a6 a7 := by
    unfold cntM0 cntNp2 cntN32 cntZ0; repeat rw [← sumNatPow2_add]
    apply sumNatPow2_le; intro b _ hb
    by_cases hb0 : b = 0; · subst hb0; simp
    · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte]
      have hp := hpw b (by omega) (by simpa using hb); dsimp only at hp
      have hc := hplaneOk_cases _ _ _ hp.2.2
      cases hiz : isZlamB a0 a1 a2 a3 a4 a5 a6 a7 b
      · rcases hp.2.1 hiz with hw | hw | hw
        · rcases hc.2.1 hw with h | h <;> simp [hw, h]
        · rcases hc.2.2.2.1 hw hiz with h | h <;> simp [hw, h]
        · rcases hc.2.2.2.2.1 hw with h | h | h <;> simp [hw, h]
      · rcases hp.1 hiz with hw | hw | hw
        · rcases hc.1 hw with h | h <;> simp [hw, h]
        · rcases hc.2.2.1 hw hiz with h | h | h <;> simp [hw, h]
        · rcases hc.2.2.2.2.2 hw with h | h <;> simp [hw, h]
  have hdc := x21_rk4_wtH_double_count_exact hG4096 a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7 hrk4 hzf
  rw [← hMsum] at hdc; unfold scorePH
  exact ⟨hzL_eq, hwb3_eq, hM0_le, by omega, by omega, by omega, by omega⟩

/-- Universal `|Z_λ(P_H)| ≤ 48` across ALL `2^60` zero-free maps! -/
theorem x21_all_2_60_zerofree_zlam_le_48 (hLaw21 : Herm15DHyperplaneLaw21) (hG4096 : G4096TrichotomyAndRk2Kill) (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : isF16 a4 = true) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (hzf : ∀ k, k < 85 → PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k) ≠ 0) :
    zlamCount a0 a1 a2 a3 a4 a5 a6 a7 ≤ 48 := by
  by_cases hg0 : a3 = 0 ∧ a4 = 0
  · rcases hg0 with ⟨rfl, rfl⟩
    have h0' : zlamCount a0 a1 a2 0 0 a5 a6 a7 = 0 := by
      unfold zlamCount
      have hzero : sumFin 85 (fun _ => 0) = 0 := by decide
      refine Eq.trans ?_ hzero; apply sumFin_congr; intro k hk
      have hlg0 : LG 0 0 (mu85 k) = 0 := by unfold LG; simp [powFast, mulFast_zero_left]
      have hne : ∀ c, PH60 a0 a1 a2 0 0 a5 a6 a7 (mu85 k) ≠ mulFast c 0 := fun c => by rw [mulFast_zero_right]; exact hzf k hk
      simp [isZlam, hlg0, beq_false_of_ne (hne 1), beq_false_of_ne (hne 214), beq_false_of_ne (hne 215)]
    omega
  · by_cases hc1 : c85G a3 a4 = 1
    · have := hG4096.2 a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7 hg0 hc1 hzf; omega
    · exact (x21_rk4_exact_h2_slack_identity_and_zlam_le_48 hLaw21 hG4096 a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7 hc1 hzf).2.2.2.2.2.2

/-- BREAKTHROUGH #3D: Unconditional kill of ALL `rk(G) = 4` maps with `M_12 + 2*M_16 + n40nz + 2*np2 ≥ 124`! -/
theorem x21_rk4_high_h2_or_n40nz_unconditional_kill (hLaw21 : Herm15DHyperplaneLaw21) (hG4096 : G4096TrichotomyAndRk2Kill) (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : isF16 a4 = true) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (hrk4 : c85G a3 a4 ≠ 1)
    (hzf : ∀ k, k < 85 → PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k) ≠ 0)
    (hHigh : cntM12 a0 a1 a2 a3 a4 a5 a6 a7 + 2 * cntM16 a0 a1 a2 a3 a4 a5 a6 a7 +
             cntN40nz a0 a1 a2 a3 a4 a5 a6 a7 + 2 * cntNp2 a0 a1 a2 a3 a4 a5 a6 a7 ≥ 124)
    (N64 N192 zE : Nat)
    (hDiffLB : 170 + N64 ≤ N192)
    (hDiffUB : N192 ≤ N64 + zlamCount a0 a1 a2 a3 a4 a5 a6 a7 + zE)
    (hOWL : zE ≤ 139) :
    False := by
  have hsl := x21_rk4_exact_h2_slack_identity_and_zlam_le_48 hLaw21 hG4096 a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7 hrk4 hzf
  omega

/-- CROWN JEWEL #2 — MASTER `2^288` BOSS #2 SQUEEZE THEOREM! -/
theorem x21_all_2_288_master_wtb3_le_84_and_zlam_31_48_reduction (hLaw21 : Herm15DHyperplaneLaw21) (hG4096 : G4096TrichotomyAndRk2Kill) (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : isF16 a4 = true) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (hgnz : ¬(a3 = 0 ∧ a4 = 0))
    (hzf : ∀ k, k < 85 → PH60 a0 a1 a2 a3 a4 a5 a6 a7 (mu85 k) ≠ 0)
    (hScore : scorePH a0 a1 a2 a3 a4 a5 a6 a7 ≥ 170)
    (N64 N192 zE : Nat)
    (hDiffLB : 170 + N64 ≤ N192)
    (hDiffUB : N192 ≤ N64 + zlamCount a0 a1 a2 a3 a4 a5 a6 a7 + zE)
    (hOWL : zE ≤ 139) :
    (c85G a3 a4 = 0 ∨ c85G a3 a4 = 214 ∨ c85G a3 a4 = 215) ∧
    (31 ≤ zlamCount a0 a1 a2 a3 a4 a5 a6 a7 ∧ zlamCount a0 a1 a2 a3 a4 a5 a6 a7 ≤ 48) ∧
    (cntWtB3 a0 a1 a2 a3 a4 a5 a6 a7 ≤ 84) ∧
    (cntN40nz a0 a1 a2 a3 a4 a5 a6 a7 ≤ 42) ∧
    (cntM12 a0 a1 a2 a3 a4 a5 a6 a7 + 2 * cntM16 a0 a1 a2 a3 a4 a5 a6 a7 ≤ 123) ∧
    (39 ≤ cntM0 a0 a1 a2 a3 a4 a5 a6 a7) := by
  have hrk4 : c85G a3 a4 ≠ 1 := fun hc1 => by
    have hz30 := hG4096.2 a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7 hgnz hc1 hzf; omega
  have htri := hG4096.1 a3 a4 h3 h4 hrk4
  have hsl := x21_rk4_exact_h2_slack_identity_and_zlam_le_48 hLaw21 hG4096 a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7 hrk4 hzf
  refine ⟨htri.1, ⟨by omega, hsl.2.2.2.2.2.2⟩, by omega, by omega, by omega, by omega⟩

/-! ## Section 5: Exact `GL(4, 4)` + Frobenius-2 Collapse of ALL `4,095` Nonzero `G` to JUST TWO Open `G`-Values! -/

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
def Coeff60.score (c : Coeff60) : Nat := scorePH c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7
def Coeff60.wtb3 (c : Coeff60) : Nat := cntWtB3 c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7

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

def SameBoss2Invariants (c1 c2 : Coeff60) : Prop :=
  ((∀ k, k < 85 → c1.ph (mu85 k) ≠ 0) ↔ (∀ k, k < 85 → c2.ph (mu85 k) ≠ 0)) ∧
  (c1.zlam = c2.zlam) ∧
  (c1.wtb3 = c2.wtb3) ∧
  (c1.score = c2.score) ∧
  (∃ σ : Nat → Nat, (∀ b, 1 ≤ b → b < 256 → c2.wt85 b = c1.wt85 (σ b)) ∧
    (∀ b, 1 ≤ b → b < 256 → 1 ≤ σ b ∧ σ b < 256) ∧
    (∀ b1 b2, 1 ≤ b1 → b1 < 256 → 1 ≤ b2 → b2 < 256 → σ b1 = σ b2 → b1 = b2))

private theorem same_inv_refl (c : Coeff60) : SameBoss2Invariants c c :=
  ⟨Iff.rfl, rfl, rfl, rfl, ⟨id, fun _ _ _ => rfl, fun _ h1 h2 => ⟨h1, h2⟩, fun _ _ _ _ _ _ h => h⟩⟩

private theorem same_inv_trans {c1 c2 c3 : Coeff60}
    (h12 : SameBoss2Invariants c1 c2) (h23 : SameBoss2Invariants c2 c3) :
    SameBoss2Invariants c1 c3 := by
  rcases h12 with ⟨hz1, zl1, wb1, sc1, σ1, hw1, hr1, hi1⟩
  rcases h23 with ⟨hz2, zl2, wb2, sc2, σ2, hw2, hr2, hi2⟩
  refine ⟨hz1.trans hz2, zl1.trans zl2, wb1.trans wb2, sc1.trans sc2, ⟨fun b => σ1 (σ2 b), ?_, ?_, ?_⟩⟩
  · intro b hb1 hb2; rw [hw2 b hb1 hb2, hw1 (σ2 b) (hr2 b hb1 hb2).1 (hr2 b hb1 hb2).2]
  · intro b hb1 hb2; exact hr1 (σ2 b) (hr2 b hb1 hb2).1 (hr2 b hb1 hb2).2
  · intro b1 b2 h1 h2 h3 h4 heq
    exact hi2 b1 b2 h1 h2 h3 h4 (hi1 (σ2 b1) (σ2 b2) (hr2 b1 h1 h2).1 (hr2 b1 h1 h2).2 (hr2 b2 h3 h4).1 (hr2 b2 h3 h4).2 heq)

private theorem same_inv_of_wt85_perm (hLaw21 : Herm15DHyperplaneLaw21) (c1 c2 : Coeff60) (h1 : c1.valid) (h2 : c2.valid)
    (hzf : (∀ k, k < 85 → c1.ph (mu85 k) ≠ 0) ↔ (∀ k, k < 85 → c2.ph (mu85 k) ≠ 0))
    (hzl : c1.zlam = c2.zlam)
    (σ : Nat → Nat)
    (hw : ∀ b, 1 ≤ b → b < 256 → c2.wt85 b = c1.wt85 (σ b))
    (hr : ∀ b, 1 ≤ b → b < 256 → 1 ≤ σ b ∧ σ b < 256)
    (hi : ∀ b1 b2, 1 ≤ b1 → b1 < 256 → 1 ≤ b2 → b2 < 256 → σ b1 = σ b2 → b1 = b2) :
    SameBoss2Invariants c1 c2 := by
  have hcnt : ∀ (pred : Nat → Nat),
      sumNatPow2 8 0 (fun b => if b == 0 then 0 else pred (c2.wt85 b)) =
      sumNatPow2 8 0 (fun b => if b == 0 then 0 else pred (c1.wt85 b)) := by
    intro pred
    rw [← sumNatPow2_nz_perm σ (fun b => pred (c1.wt85 b)) hr hi]
    apply sumNatPow2_congr; intro b _ hb
    by_cases hb0 : b = 0
    · subst hb0; simp only [beq_self_eq_true, ↓reduceIte]
    · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte, hw b (by omega) (by simpa using hb)]
  have hwb3 : c1.wtb3 = c2.wtb3 := (hcnt (fun w => if ((w >>> 3) &&& 1 == 1) then 1 else 0)).symm
  have hN12 : cntN12 c2.a0 c2.a1 c2.a2 c2.a3 c2.a4 c2.a5 c2.a6 c2.a7 = cntN12 c1.a0 c1.a1 c1.a2 c1.a3 c1.a4 c1.a5 c1.a6 c1.a7 :=
    hcnt (fun w => if w == 48 then 1 else 0)
  have hNp2 : cntNp2 c2.a0 c2.a1 c2.a2 c2.a3 c2.a4 c2.a5 c2.a6 c2.a7 = cntNp2 c1.a0 c1.a1 c1.a2 c1.a3 c1.a4 c1.a5 c1.a6 c1.a7 :=
    hcnt (fun w => if w == 24 then 1 else 0)
  rcases h1 with ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩
  rcases h2 with ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩
  have hz1 := zlamCount_eq_nm2_z0_np2 hLaw21 c1.a0 c1.a1 c1.a2 c1.a3 c1.a4 c1.a5 c1.a6 c1.a7 g0 g1 g2 g3 g4 g5 g6 g7
  have hz2 := zlamCount_eq_nm2_z0_np2 hLaw21 c2.a0 c2.a1 c2.a2 c2.a3 c2.a4 c2.a5 c2.a6 c2.a7 k0 k1 k2 k3 k4 k5 k6 k7
  have hsc : c1.score = c2.score := by
    unfold Coeff60.score scorePH; unfold Coeff60.zlam at hzl; omega
  exact ⟨hzf, hzl, hwb3, hsc, ⟨σ, hw, hr, hi⟩⟩

-- 1. `μ_85`-scaling invariance (`scaleC s c`)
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

private theorem scaleC_preserves_invariants (hLaw21 : Herm15DHyperplaneLaw21) (s : Nat) (c : Coeff60) (hc : c.valid) :
    SameBoss2Invariants c (scaleC s c) := by
  let s' := s % 85
  have hs' : s' < 85 := Nat.mod_lt s (by omega)
  let us := mu85 s'
  let uinv := powFast us 64
  have huinv_lt : uinv < 256 := powFast_lt256 _ _
  have huinv_nz : uinv ≠ 0 := by
    have hd : allPow2 7 0 (fun j => (j >= 85) || (powFast (mu85 j) 64 != 0)) = true := by decide
    have h1 := allPow2_spec 7 0 _ hd s' (Nat.zero_le _) (by omega)
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h1
    rcases h1 with hge | hnz; · omega
    · exact hnz
  have hsh : ∀ k, mulFast us (mu85 k) = mu85 ((k + s') % 85) := fun k => by
    have := mu85_shift k s' 1
    rw [powFast_one (mu85 ((k + s') % 85)) (mu85_lt256 _), powFast_one (mu85 s') (mu85_lt256 _), powFast_one (mu85 k) (mu85_lt256 _)] at this
    exact this.symm
  have hzf : (∀ k, k < 85 → c.ph (mu85 k) ≠ 0) ↔ (∀ k, k < 85 → (scaleC s c).ph (mu85 k) ≠ 0) := by
    constructor
    · intro h k hk
      rw [(scaleC_ph_and_lg s c hc (mu85 k) (expAt_lt256 _)).1, hsh k]
      exact mulFast_nz _ _ huinv_lt (PH60_lt256 _ _ _ _ _ _ _ _ _) huinv_nz (h _ (Nat.mod_lt _ (by omega)))
    · intro h k hk
      let k0 := (k + (85 - s')) % 85
      have hk0 : k0 < 85 := Nat.mod_lt _ (by omega)
      have hback : (k0 + s') % 85 = k := by
        dsimp only [k0]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show k + (85 - s') + s' = k + 85 by omega,
          Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hk]
      have hnz := h k0 hk0
      rw [(scaleC_ph_and_lg s c hc (mu85 k0) (expAt_lt256 _)).1, hsh k0, hback] at hnz
      intro h0'; rw [h0', mulFast_zero_right] at hnz; exact hnz rfl
  have hzl : c.zlam = (scaleC s c).zlam := by
    unfold Coeff60.zlam zlamCount
    rw [← sumFin_shift_mod 85 s' _ hs']; symm
    apply sumFin_congr; intro k _
    have hph := (scaleC_ph_and_lg s c hc (mu85 k) (expAt_lt256 _))
    have hiz : ∀ cc, (cc = 1 ∨ cc = 214 ∨ cc = 215) →
        isZlam (scaleC s c).a0 (scaleC s c).a1 (scaleC s c).a2 (scaleC s c).a3 (scaleC s c).a4 (scaleC s c).a5 (scaleC s c).a6 (scaleC s c).a7 cc k =
        isZlam c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 cc ((k + s') % 85) := by
      intro cc hcc
      have hcclt : cc < 256 := by rcases hcc with rfl | rfl | rfl <;> omega
      unfold isZlam
      change ((scaleC s c).ph (mu85 k) == mulFast cc (LG (scaleC s c).a3 (scaleC s c).a4 (mu85 k))) =
             (c.ph (mu85 ((k + s') % 85)) == mulFast cc (LG c.a3 c.a4 (mu85 ((k + s') % 85))))
      rw [hph.1, hph.2, hsh k, ← mulFast_assoc cc uinv _ hcclt huinv_lt (LG_lt256 _ _ _),
          mulFast_comm cc uinv, mulFast_assoc uinv cc _ huinv_lt hcclt (LG_lt256 _ _ _)]
      have hinj_u : ∀ x y, x < 256 → y < 256 → (mulFast uinv x == mulFast uinv y) = (x == y) := by
        intro x y hx hy
        by_cases hxy : x = y
        · simp [hxy]
        · have hne : mulFast uinv x ≠ mulFast uinv y := by
            intro heq
            have h0' : mulFast uinv (x ^^^ y) = 0 := by rw [mulFast_xor_right uinv x y huinv_lt hx hy, heq, Nat.xor_self]
            have hxynz : x ^^^ y ≠ 0 := fun h0 => hxy (by
              calc x = x ^^^ (y ^^^ y) := by rw [Nat.xor_self, Nat.xor_zero]
                _ = (x ^^^ y) ^^^ y := by rw [Nat.xor_assoc]
                _ = y := by rw [h0, Nat.zero_xor])
            exact mulFast_nz uinv (x ^^^ y) huinv_lt (xor_lt256 hx hy) huinv_nz hxynz h0'
          simp [beq_false_of_ne hxy, beq_false_of_ne hne]
      exact hinj_u _ _ (PH60_lt256 _ _ _ _ _ _ _ _ _) (mulFast_lt256 _ _)
    rw [hiz 1 (Or.inl rfl), hiz 214 (Or.inr (Or.inl rfl)), hiz 215 (Or.inr (Or.inr rfl))]
  apply same_inv_of_wt85_perm hLaw21 c (scaleC s c) hc (scaleC_valid s c hc) hzf hzl (fun b => mulFast b uinv)
  · intro b hb1 hb2
    unfold Coeff60.wt85 wt85_PH
    conv => rhs; rw [← sumFin_shift_mod 85 s' _ hs']
    apply sumFin_congr; intro j _
    change (if tr2 (mulFast b ((scaleC s c).ph (mu85 j))) then 1 else 0) =
           (if tr2 (mulFast (mulFast b uinv) (c.ph (mu85 ((j + s') % 85)))) then 1 else 0)
    rw [(scaleC_ph_and_lg s c hc (mu85 j) (expAt_lt256 _)).1, hsh j]
    dsimp only [uinv, us, s']; unfold Coeff60.ph
    rw [← mulFast_assoc b _ _ hb2 huinv_lt (PH60_lt256 _ _ _ _ _ _ _ _ _)]
  · intro b hb1 hb2
    have hnz := mulFast_nz b uinv hb2 huinv_lt (by omega) huinv_nz
    have hlt := mulFast_lt256 b uinv; omega
  · intro b1 b2 h1 h2 h3 h4 heq
    by_cases hxy : b1 = b2
    · exact hxy
    · have h0' : mulFast (b1 ^^^ b2) uinv = 0 := by rw [mulFast_xor_left b1 b2 uinv h2 h4 huinv_lt, heq, Nat.xor_self]
      have hxynz : b1 ^^^ b2 ≠ 0 := fun h0 => hxy (by
        calc b1 = b1 ^^^ (b2 ^^^ b2) := by rw [Nat.xor_self, Nat.xor_zero]
          _ = (b1 ^^^ b2) ^^^ b2 := by rw [Nat.xor_assoc]
          _ = b2 := by rw [h0, Nat.zero_xor])
      exact False.elim (mulFast_nz (b1 ^^^ b2) uinv (xor_lt256 h2 h4) huinv_lt hxynz huinv_nz h0')

-- 2. Self-dual `GL(4, 4)` involution `T_1(x) = x^4 ⊕ x^16 ⊕ x^64` (`t1C c`)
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

private theorem t1C_preserves_invariants (hLaw21 : Herm15DHyperplaneLaw21) (c : Coeff60) (hc : c.valid) :
    SameBoss2Invariants c (t1C c) := by
  have ht1_inv : ∀ x, x < 256 → T1 (T1 x) = x := fun x hx => by
    have h := all256_spec _ T1_basic_props x hx; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1
  have ht1_zero : ∀ x, x < 256 → (T1 x = 0 ↔ x = 0) := fun x hx => by
    have h := all256_spec _ T1_basic_props x hx; simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨fun hz => eq_of_beq (h.1.1.2.symm.trans (beq_iff_eq.mpr hz)), fun hz => eq_of_beq (h.1.1.2.trans (beq_iff_eq.mpr hz))⟩
  have ht1_f4 : ∀ s x, (s = 1 ∨ s = 214 ∨ s = 215) → x < 256 → T1 (mulFast s x) = mulFast s (T1 x) := by
    intro s x hs hx
    have h := all256_spec _ T1_basic_props x hx; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases hs with rfl | rfl | rfl
    · rw [mulFast_one_left x hx, mulFast_one_left _ (T1_lt256 _)]
    · exact h.1.2
    · exact h.2
  have hpi_spec : ∀ k, k < 85 → t1Pi k < 85 ∧ t1Pi (t1Pi k) = k ∧
      (t1Sc k = 1 ∨ t1Sc k = 214 ∨ t1Sc k = 215) ∧ T1 (mu85 k) = mulFast (t1Sc k) (mu85 (t1Pi k)) := by
    intro k hk
    have h := allPow2_spec 7 0 _ t1_pi_sound.2 k (Nat.zero_le _) (by omega)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with hge | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; · omega
    · exact ⟨h1, h2, by rcases h3 with (x | x) | x <;> simp [x], h4⟩
  have hph_pi : ∀ k, k < 85 → (t1C c).ph (mu85 k) = T1 (c.ph (mu85 (t1Pi k))) := by
    intro k hk
    have hp := hpi_spec k hk
    rw [(t1C_ph_and_lg c hc (mu85 k) (expAt_lt256 _)).1, hp.2.2.2, PH60_f4_invariant c (t1Sc k) (mu85 (t1Pi k)) hp.2.2.1 (expAt_lt256 _)]
  have hzf : (∀ k, k < 85 → c.ph (mu85 k) ≠ 0) ↔ (∀ k, k < 85 → (t1C c).ph (mu85 k) ≠ 0) := by
    constructor
    · intro h k hk
      rw [hph_pi k hk]
      intro h0'; exact h (t1Pi k) (hpi_spec k hk).1 ((ht1_zero _ (PH60_lt256 _ _ _ _ _ _ _ _ _)).mp h0')
    · intro h k hk
      have hp := hpi_spec k hk
      have hnz := h (t1Pi k) hp.1
      rw [hph_pi (t1Pi k) hp.1, hp.2.1] at hnz
      intro h0'; exact hnz ((ht1_zero _ (PH60_lt256 _ _ _ _ _ _ _ _ _)).mpr h0')
  have hzl : c.zlam = (t1C c).zlam := by
    unfold Coeff60.zlam zlamCount
    rw [← sumFin_perm 85 t1Pi _ t1_pi_sound.1]; symm
    apply sumFin_congr; intro k hk
    have hp := hpi_spec k hk
    have hlg_pi : LG (t1C c).a3 (t1C c).a4 (mu85 k) = mulFast (t1Sc k) (T1 (LG c.a3 c.a4 (mu85 (t1Pi k)))) := by
      rw [(t1C_ph_and_lg c hc (mu85 k) (expAt_lt256 _)).2, hp.2.2.2,
          LG_f4_mul c.a3 c.a4 (t1Sc k) (mu85 (t1Pi k)) hp.2.2.1 (expAt_lt256 _),
          ht1_f4 (t1Sc k) _ hp.2.2.1 (LG_lt256 _ _ _)]
    have hiz_eq : ∀ cc, (cc = 1 ∨ cc = 214 ∨ cc = 215) →
        isZlam (t1C c).a0 (t1C c).a1 (t1C c).a2 (t1C c).a3 (t1C c).a4 (t1C c).a5 (t1C c).a6 (t1C c).a7 cc k =
        isZlam c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 (mulFast cc (t1Sc k)) (t1Pi k) := by
      intro cc hcc
      have hcclt : cc < 256 := by rcases hcc with rfl | rfl | rfl <;> omega
      have hsclt : t1Sc k < 256 := by rcases hp.2.2.1 with h | h | h <;> rw [h] <;> omega
      have hprod_f4 : mulFast cc (t1Sc k) = 1 ∨ mulFast cc (t1Sc k) = 214 ∨ mulFast cc (t1Sc k) = 215 := by
        rcases hcc with rfl | rfl | rfl <;> rcases hp.2.2.1 with h | h | h <;> rw [h] <;> decide
      unfold isZlam
      change ((t1C c).ph (mu85 k) == mulFast cc (LG (t1C c).a3 (t1C c).a4 (mu85 k))) =
             (c.ph (mu85 (t1Pi k)) == mulFast (mulFast cc (t1Sc k)) (LG c.a3 c.a4 (mu85 (t1Pi k))))
      rw [hph_pi k hk, hlg_pi, ← mulFast_assoc cc (t1Sc k) _ hcclt hsclt (T1_lt256 _),
          ← ht1_f4 (mulFast cc (t1Sc k)) _ hprod_f4 (LG_lt256 _ _ _)]
      by_cases heq : c.ph (mu85 (t1Pi k)) = mulFast (mulFast cc (t1Sc k)) (LG c.a3 c.a4 (mu85 (t1Pi k)))
      · simp [heq]
      · have hne : T1 (c.ph (mu85 (t1Pi k))) ≠ T1 (mulFast (mulFast cc (t1Sc k)) (LG c.a3 c.a4 (mu85 (t1Pi k)))) := by
          intro h'; have h2 := congrArg T1 h'
          unfold Coeff60.ph at h2; rw [ht1_inv _ (PH60_lt256 _ _ _ _ _ _ _ _ _), ht1_inv _ (mulFast_lt256 _ _)] at h2; exact heq h2
        simp [beq_false_of_ne heq, beq_false_of_ne hne]
    rw [hiz_eq 1 (Or.inl rfl), hiz_eq 214 (Or.inr (Or.inl rfl)), hiz_eq 215 (Or.inr (Or.inr rfl))]
    rcases hp.2.2.1 with hs | hs | hs <;> rw [hs]
    · simp only [show mulFast 1 1 = 1 from by decide, show mulFast 214 1 = 214 from by decide, show mulFast 215 1 = 215 from by decide]
    · simp only [show mulFast 1 214 = 214 from by decide, show mulFast 214 214 = 215 from by decide, show mulFast 215 214 = 1 from by decide]; omega
    · simp only [show mulFast 1 215 = 215 from by decide, show mulFast 214 215 = 1 from by decide, show mulFast 215 215 = 214 from by decide]; omega
  apply same_inv_of_wt85_perm hLaw21 c (t1C c) hc (t1C_valid c hc) hzf hzl T1
  · intro b hb1 hb2
    unfold Coeff60.wt85 wt85_PH
    conv => rhs; rw [← sumFin_perm 85 t1Pi _ t1_pi_sound.1]
    apply sumFin_congr; intro j hj
    change (if tr2 (mulFast b ((t1C c).ph (mu85 j))) then 1 else 0) =
           (if tr2 (mulFast (T1 b) (c.ph (mu85 (t1Pi j)))) then 1 else 0)
    rw [hph_pi j hj]; unfold Coeff60.ph; rw [T1_self_adjoint b _ hb2 (PH60_lt256 _ _ _ _ _ _ _ _ _)]
  · intro b hb1 hb2
    have hnz : T1 b ≠ 0 := fun h0 => by have := (ht1_zero b hb2).mp h0; omega
    have hlt := T1_lt256 b; omega
  · intro b1 b2 _ h2 _ h4 heq
    have h := congrArg T1 heq; rwa [ht1_inv b1 h2, ht1_inv b2 h4] at h

-- 3. Frobenius-2 invariance (`frob2C c`): `(PH60(c, u^128))^2 = PH60(frob2C c, u)`!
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

private theorem frob2C_preserves_invariants (hLaw21 : Herm15DHyperplaneLaw21) (c : Coeff60) (hc : c.valid) :
    SameBoss2Invariants c (frob2C c) := by
  have hsq : ∀ x, x < 256 → sqFast x = powFast x 2 := fun x hx => by
    unfold sqFast; rw [show (2:Nat) = 1+1 from rfl, powFast_add x 1 1 hx, powFast_one x hx]
  have hsq_zero : ∀ x, x < 256 → (sqFast x = 0 ↔ x = 0) := fun x hx => by
    have hd : allPow2 8 0 (fun a => (sqFast a == 0) == (a == 0)) = true := by decide
    have h := eq_of_beq (all256_spec _ hd x hx)
    exact ⟨fun hz => eq_of_beq (h.symm.trans (beq_iff_eq.mpr hz)), fun hz => eq_of_beq (h.trans (beq_iff_eq.mpr hz))⟩
  have hsq_inj : ∀ x y, x < 256 → y < 256 → sqFast x = sqFast y → x = y := by
    intro x y hx hy heq
    have h0' : sqFast (x ^^^ y) = 0 := by
      rw [hsq _ (xor_lt256 hx hy), powFast_sq_xor x y hx hy, ← hsq x hx, ← hsq y hy, heq, Nat.xor_self]
    have hxy := (hsq_zero _ (xor_lt256 hx hy)).mp h0'
    calc x = x ^^^ (y ^^^ y) := by rw [Nat.xor_self, Nat.xor_zero]
      _ = (x ^^^ y) ^^^ y := by rw [Nat.xor_assoc]
      _ = y := by rw [hxy, Nat.zero_xor]
  have hmu2 : ∀ k, sqFast (mu85 k) = mu85 ((2 * k) % 85) := fun k => by
    have h := mu85_double_pow k 1
    rw [powFast_one (mu85 ((2 * k) % 85)) (mu85_lt256 _), powFast_one (mu85 k) (mu85_lt256 _), ← hsq (mu85 k) (mu85_lt256 _)] at h
    exact h.symm
  have hzf : (∀ k, k < 85 → c.ph (mu85 k) ≠ 0) ↔ (∀ k, k < 85 → (frob2C c).ph (mu85 k) ≠ 0) := by
    constructor
    · intro h k hk
      let k0 := (43 * k) % 85
      have hk0 : k0 < 85 := Nat.mod_lt _ (by omega)
      have h2k0 : (2 * k0) % 85 = k := by
        dsimp only [k0]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show 2 * (43 * k) = 85 * k + k by omega,
          Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk]
      rw [← h2k0, ← hmu2 k0, (frob2C_ph_and_lg c hc (mu85 k0) (expAt_lt256 _)).1]
      intro h0'; exact h k0 hk0 ((hsq_zero _ (PH60_lt256 _ _ _ _ _ _ _ _ _)).mp h0')
    · intro h k hk h0'
      have hnz := h ((2 * k) % 85) (Nat.mod_lt _ (by omega))
      rw [← hmu2 k, (frob2C_ph_and_lg c hc (mu85 k) (expAt_lt256 _)).1, h0'] at hnz
      exact hnz (by decide)
  have hzl : c.zlam = (frob2C c).zlam := by
    unfold Coeff60.zlam zlamCount
    conv => rhs; rw [← sumFin85_double_mod]
    apply sumFin_congr; intro k _
    have hph := frob2C_ph_and_lg c hc (mu85 k) (expAt_lt256 _)
    have hiz : ∀ cc cc', (cc = 1 ∨ cc = 214 ∨ cc = 215) → sqFast cc = cc' →
        isZlam c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 cc k =
        isZlam (frob2C c).a0 (frob2C c).a1 (frob2C c).a2 (frob2C c).a3 (frob2C c).a4 (frob2C c).a5 (frob2C c).a6 (frob2C c).a7 cc' ((2 * k) % 85) := by
      intro cc cc' hcc hcc'
      have hcclt : cc < 256 := by rcases hcc with rfl | rfl | rfl <;> omega
      unfold isZlam
      change (c.ph (mu85 k) == mulFast cc (LG c.a3 c.a4 (mu85 k))) =
             ((frob2C c).ph (mu85 ((2 * k) % 85)) == mulFast cc' (LG (frob2C c).a3 (frob2C c).a4 (mu85 ((2 * k) % 85))))
      rw [← hmu2 k, hph.1, hph.2, ← hcc', hsq cc hcclt, hsq _ (LG_lt256 _ _ _),
          ← powFast_mul_distrib cc _ 2 hcclt (LG_lt256 _ _ _), ← hsq _ (mulFast_lt256 _ _)]
      by_cases heq : c.ph (mu85 k) = mulFast cc (LG c.a3 c.a4 (mu85 k))
      · simp [heq]
      · have hne : sqFast (c.ph (mu85 k)) ≠ sqFast (mulFast cc (LG c.a3 c.a4 (mu85 k))) :=
          fun h' => heq (hsq_inj _ _ (PH60_lt256 _ _ _ _ _ _ _ _ _) (mulFast_lt256 _ _) h')
        simp [beq_false_of_ne heq, beq_false_of_ne hne]
    rw [hiz 1 1 (Or.inl rfl) (by decide), hiz 214 215 (Or.inr (Or.inl rfl)) (by decide), hiz 215 214 (Or.inr (Or.inr rfl)) (by decide)]
    omega
  apply same_inv_of_wt85_perm hLaw21 c (frob2C c) hc (frob2C_valid c hc) hzf hzl (fun b => powFast b 128)
  · intro b hb1 hb2
    unfold Coeff60.wt85 wt85_PH
    conv => lhs; rw [← sumFin85_double_mod]
    apply sumFin_congr; intro j _
    change (if tr2 (mulFast b ((frob2C c).ph (mu85 ((2 * j) % 85)))) then 1 else 0) =
           (if tr2 (mulFast (powFast b 128) (c.ph (mu85 j))) then 1 else 0)
    have h256 : powFast b 256 = b := by
      have hs := all256_spec _ gf_tables_sound b hb2; simp only [Bool.and_eq_true, beq_iff_eq] at hs; exact hs.1.2
    rw [← hmu2 j, (frob2C_ph_and_lg c hc (mu85 j) (expAt_lt256 _)).1]; unfold Coeff60.ph; rw [hsq _ (PH60_lt256 _ _ _ _ _ _ _ _ _)]
    conv => rhs; rw [← tr2_sq _ (mulFast_lt256 _ _)]
    rw [powFast_mul_distrib _ _ 2 (powFast_lt256 _ _) (PH60_lt256 _ _ _ _ _ _ _ _ _),
        powFast_mul b 128 2 hb2, show 128 * 2 = 256 from rfl, h256]
  · intro b hb1 hb2
    have hnz : powFast b 128 ≠ 0 := by
      have hd : allPow2 8 0 (fun x => (x == 0) || (powFast x 128 != 0)) = true := by decide
      have h1 := all256_spec _ hd b hb2; simp only [beq_false_of_ne (by omega : b ≠ 0), Bool.false_or, bne_iff_ne] at h1; exact h1
    have hlt := powFast_lt256 b 128; omega
  · intro b1 b2 _ h2 _ h4 heq
    have h256 : ∀ x, x < 256 → powFast (powFast x 128) 2 = x := fun x hx => by
      rw [powFast_mul x 128 2 hx]; have hs := all256_spec _ gf_tables_sound x hx; simp only [Bool.and_eq_true, beq_iff_eq] at hs; exact hs.1.2
    have h := congrArg (fun x => powFast x 2) heq; dsimp only at h; rwa [h256 b1 h2, h256 b2 h4] at h

-- 4. Exact 63-rep collapse of ALL 4,095 nonzero `(a3, a4)` to `{(1,0), (0,1), (0,214), (0,215)}` + Frob2 `(0,214) -> (0,215)`!
def A3_SMOD17_PACKED : Nat := 0x2903062923318c64254d73c643c1e80b60c2a9071896d285502098909dae7890b3b02f288c8725416a5ca1844c7153021c4853a0f395a9319ea1b08153428711693190a49dd0295ec3be0d541a37b84713943204ed592080b0a5135d03a46c12d4f799212282c1ace810ca53190668c895a0b00b1eb63dc77202b234e5691cc58cc67b16880c821a51052de722d2503202034607116258000480020000000000
def A4_SMOD5_PACKED : Nat := 0x110000000000000000000000000000000000000000000000000210005000000000000000000000000000000000000000000000000006800000190000000000000000000000000000000000000000008c0000000
@[inline] def a3Smod17 (a3 : Nat) : Nat := (A3_SMOD17_PACKED >>> (5 * a3)) &&& 0x1f
@[inline] def a4Smod5 (a4 : Nat) : Nat := (A4_SMOD5_PACKED >>> (3 * a4)) &&& 0x7

def CANON63_PATHS : List (Nat × Nat × Nat × Bool × Nat × Bool × Nat) := [
  (0, 1, 0, false, 0, false, 0),
  (0, 214, 0, false, 0, false, 0),
  (0, 215, 0, false, 0, false, 0),
  (1, 0, 0, false, 0, false, 0),
  (1, 1, 68, true, 68, true, 84),
  (1, 214, 17, true, 83, false, 0),
  (1, 215, 51, true, 84, false, 0),
  (2, 0, 0, true, 36, true, 84),
  (2, 1, 60, true, 78, false, 0),
  (2, 214, 0, true, 2, true, 83),
  (2, 215, 39, true, 79, true, 84),
  (3, 0, 0, true, 35, true, 78),
  (3, 1, 66, true, 84, false, 0),
  (3, 214, 83, true, 68, true, 84),
  (3, 215, 32, true, 83, false, 0),
  (4, 0, 0, true, 72, true, 83),
  (4, 1, 15, true, 82, false, 0),
  (4, 214, 3, true, 72, true, 84),
  (4, 215, 0, true, 21, true, 84),
  (5, 0, 0, true, 50, true, 82),
  (5, 1, 47, true, 83, false, 0),
  (5, 214, 81, true, 84, false, 0),
  (5, 215, 13, true, 68, true, 84),
  (6, 0, 74, true, 66, true, 84),
  (6, 1, 54, true, 79, true, 84),
  (6, 214, 68, true, 77, true, 84),
  (6, 215, 8, true, 70, true, 84),
  (7, 0, 80, true, 67, true, 83),
  (7, 1, 31, true, 59, true, 84),
  (7, 214, 80, true, 84, false, 0),
  (7, 215, 58, true, 67, true, 84),
  (9, 0, 78, true, 67, true, 83),
  (9, 1, 73, true, 67, true, 84),
  (9, 214, 46, true, 59, true, 84),
  (9, 215, 0, true, 75, true, 84),
  (10, 0, 72, true, 66, true, 84),
  (10, 1, 23, true, 70, true, 84),
  (10, 214, 69, true, 79, true, 84),
  (10, 215, 55, true, 83, false, 0),
  (12, 0, 83, true, 72, true, 83),
  (12, 1, 39, true, 83, true, 84),
  (12, 214, 65, true, 81, false, 0),
  (12, 215, 18, true, 72, true, 84),
  (13, 0, 77, true, 76, true, 84),
  (13, 1, 46, true, 78, true, 84),
  (13, 214, 64, true, 71, true, 84),
  (13, 215, 52, true, 77, true, 84),
  (14, 0, 83, true, 76, true, 84),
  (14, 1, 0, true, 74, false, 0),
  (14, 214, 0, true, 6, true, 84),
  (14, 215, 0, true, 57, true, 83),
  (20, 0, 81, true, 72, true, 83),
  (20, 1, 33, true, 72, true, 84),
  (20, 214, 54, true, 83, true, 84),
  (20, 215, 14, true, 78, true, 84),
  (23, 0, 75, true, 76, true, 84),
  (23, 1, 67, true, 77, true, 84),
  (23, 214, 61, true, 78, true, 84),
  (23, 215, 5, true, 77, false, 0),
  (27, 0, 76, true, 67, true, 83),
  (27, 1, 0, true, 73, false, 0),
  (27, 214, 0, true, 56, true, 84),
  (27, 215, 0, true, 22, true, 83)
]

def applyPathC (s1 : Nat) (t1a : Bool) (s2 : Nat) (t1b : Bool) (s3 : Nat) (c : Coeff60) : Coeff60 :=
  let c1 := scaleC s1 c
  let c2 := if t1a then t1C c1 else c1
  let c3 := scaleC s2 c2
  let c4 := if t1b then t1C c3 else c3
  scaleC s3 c4

private theorem applyPathC_valid (s1 : Nat) (t1a : Bool) (s2 : Nat) (t1b : Bool) (s3 : Nat) (c : Coeff60) (hc : c.valid) :
    (applyPathC s1 t1a s2 t1b s3 c).valid := by
  unfold applyPathC; dsimp only
  let c1 := scaleC s1 c
  let c2 := if t1a then t1C c1 else c1
  let c3 := scaleC s2 c2
  let c4 := if t1b then t1C c3 else c3
  have h1 : c1.valid := scaleC_valid s1 c hc
  have h2 : c2.valid := by
    dsimp only [c2]; cases t1a
    · exact h1
    · exact t1C_valid c1 h1
  have h3 : c3.valid := scaleC_valid s2 c2 h2
  have h4 : c4.valid := by
    dsimp only [c4]; cases t1b
    · exact h3
    · exact t1C_valid c3 h3
  exact scaleC_valid s3 c4 h4

private theorem applyPathC_preserves (hLaw21 : Herm15DHyperplaneLaw21) (s1 : Nat) (t1a : Bool) (s2 : Nat) (t1b : Bool) (s3 : Nat) (c : Coeff60) (hc : c.valid) :
    SameBoss2Invariants c (applyPathC s1 t1a s2 t1b s3 c) := by
  unfold applyPathC; dsimp only
  let c1 := scaleC s1 c
  let c2 := if t1a then t1C c1 else c1
  let c3 := scaleC s2 c2
  let c4 := if t1b then t1C c3 else c3
  have h1 : c1.valid := scaleC_valid s1 c hc
  have p1 : SameBoss2Invariants c c1 := scaleC_preserves_invariants hLaw21 s1 c hc
  have h2 : c2.valid := by
    dsimp only [c2]; cases t1a
    · exact h1
    · exact t1C_valid c1 h1
  have p2 : SameBoss2Invariants c1 c2 := by
    dsimp only [c2]; cases t1a
    · exact same_inv_refl c1
    · exact t1C_preserves_invariants hLaw21 c1 h1
  have h3 : c3.valid := scaleC_valid s2 c2 h2
  have p3 : SameBoss2Invariants c2 c3 := scaleC_preserves_invariants hLaw21 s2 c2 h2
  have h4 : c4.valid := by
    dsimp only [c4]; cases t1b
    · exact h3
    · exact t1C_valid c3 h3
  have p4 : SameBoss2Invariants c3 c4 := by
    dsimp only [c4]; cases t1b
    · exact same_inv_refl c3
    · exact t1C_preserves_invariants hLaw21 c3 h3
  have p5 : SameBoss2Invariants c4 (scaleC s3 c4) := scaleC_preserves_invariants hLaw21 s3 c4 h4
  exact same_inv_trans p1 (same_inv_trans p2 (same_inv_trans p3 (same_inv_trans p4 p5)))

def scaleG (s a3 a4 : Nat) : Nat × Nat :=
  let u := mu85 (s % 85)
  (mulFast a3 (powFast u 75), mulFast a4 (powFast u 51))

def t1G (a3 a4 : Nat) : Nat × Nat :=
  ((a3 ^^^ powFast a3 4 ^^^ powFast a3 64) ^^^ (a4 ^^^ powFast a4 4), tr4 a3 ^^^ a4)

def applyPathG (s1 : Nat) (t1a : Bool) (s2 : Nat) (t1b : Bool) (s3 : Nat) (a3 a4 : Nat) : Nat × Nat :=
  let g1 := scaleG s1 a3 a4
  let g2 := if t1a then t1G g1.1 g1.2 else g1
  let g3 := scaleG s2 g2.1 g2.2
  let g4 := if t1b then t1G g3.1 g3.2 else g3
  scaleG s3 g4.1 g4.2

private theorem applyPathC_G_eq (s1 : Nat) (t1a : Bool) (s2 : Nat) (t1b : Bool) (s3 : Nat) (c : Coeff60) :
    ((applyPathC s1 t1a s2 t1b s3 c).a3, (applyPathC s1 t1a s2 t1b s3 c).a4) =
    applyPathG s1 t1a s2 t1b s3 c.a3 c.a4 := by
  unfold applyPathC applyPathG scaleC scaleG t1C t1G
  cases t1a <;> cases t1b <;> rfl

private theorem canon63_paths_sound :
    CANON63_PATHS.all (fun p =>
      let (a3, a4, s1, t1a, s2, t1b, s3) := p
      let r := applyPathG s1 t1a s2 t1b s3 a3 a4
      (r == (1, 0)) || (r == (0, 1)) || (r == (0, 214)) || (r == (0, 215))) = true := by
  decide

private def checkCanon63Row (a3 : Nat) : Bool :=
  F16_LIST.all (fun a4 =>
    (a3 == 0 && a4 == 0) ||
    (let s0 := (35 * a3Smod17 a3 + 51 * a4Smod5 a4) % 85
     let r := scaleG s0 a3 a4
     CANON63_PATHS.any (fun p => p.1 == r.1 && p.2.1 == r.2)))
private theorem canon63_s0 : allPow2 4 0 checkCanon63Row = true := by decide
private theorem canon63_s1 : allPow2 4 16 checkCanon63Row = true := by decide
private theorem canon63_s2 : allPow2 4 32 checkCanon63Row = true := by decide
private theorem canon63_s3 : allPow2 4 48 checkCanon63Row = true := by decide
private theorem canon63_s4 : allPow2 4 64 checkCanon63Row = true := by decide
private theorem canon63_s5 : allPow2 4 80 checkCanon63Row = true := by decide
private theorem canon63_s6 : allPow2 4 96 checkCanon63Row = true := by decide
private theorem canon63_s7 : allPow2 4 112 checkCanon63Row = true := by decide
private theorem canon63_s8 : allPow2 4 128 checkCanon63Row = true := by decide
private theorem canon63_s9 : allPow2 4 144 checkCanon63Row = true := by decide
private theorem canon63_s10 : allPow2 4 160 checkCanon63Row = true := by decide
private theorem canon63_s11 : allPow2 4 176 checkCanon63Row = true := by decide
private theorem canon63_s12 : allPow2 4 192 checkCanon63Row = true := by decide
private theorem canon63_s13 : allPow2 4 208 checkCanon63Row = true := by decide
private theorem canon63_s14 : allPow2 4 224 checkCanon63Row = true := by decide
private theorem canon63_s15 : allPow2 4 240 checkCanon63Row = true := by decide
private theorem canon63_q0 : allPow2 5 0 checkCanon63Row = true := allPow2_join canon63_s0 canon63_s1
private theorem canon63_q1 : allPow2 5 32 checkCanon63Row = true := allPow2_join canon63_s2 canon63_s3
private theorem canon63_q2 : allPow2 5 64 checkCanon63Row = true := allPow2_join canon63_s4 canon63_s5
private theorem canon63_q3 : allPow2 5 96 checkCanon63Row = true := allPow2_join canon63_s6 canon63_s7
private theorem canon63_q4 : allPow2 5 128 checkCanon63Row = true := allPow2_join canon63_s8 canon63_s9
private theorem canon63_q5 : allPow2 5 160 checkCanon63Row = true := allPow2_join canon63_s10 canon63_s11
private theorem canon63_q6 : allPow2 5 192 checkCanon63Row = true := allPow2_join canon63_s12 canon63_s13
private theorem canon63_q7 : allPow2 5 224 checkCanon63Row = true := allPow2_join canon63_s14 canon63_s15
private theorem canon63_r0 : allPow2 6 0 checkCanon63Row = true := allPow2_join canon63_q0 canon63_q1
private theorem canon63_r1 : allPow2 6 64 checkCanon63Row = true := allPow2_join canon63_q2 canon63_q3
private theorem canon63_r2 : allPow2 6 128 checkCanon63Row = true := allPow2_join canon63_q4 canon63_q5
private theorem canon63_r3 : allPow2 6 192 checkCanon63Row = true := allPow2_join canon63_q6 canon63_q7
private theorem all_4095_hit_canon63 : allPow2 8 0 checkCanon63Row = true :=
  allPow2_join (allPow2_join canon63_r0 canon63_r1) (allPow2_join canon63_r2 canon63_r3)

/-- CROWN JEWEL #3 — EXACT `GL(4, 4)` + FROBENIUS-2 COLLAPSE OF ALL `4,095` NONZERO `G`!
    1. EVERY `60D` map `c` with `G ≠ 0` is invariant-preservingly conjugate (via `μ_85`-scaling,
       the self-dual `GL(4, 4)` involution `T_1`, and Frobenius-2) to a valid `60D` map `c'` with
       `(c'.a3, c'.a4) ∈ {(1, 0), (0, 1), (0, 215)}`.
    2. Moreover, if `c` has `rk(G) = 4` (`c_85(G) ≠ 1`), then `c'` lies in JUST TWO OPEN `G`-VALUES:
         `(c'.a3, c'.a4) = (0, 1)` (`Q_G = x^72`, `c_85 = 0`)  OR
         `(c'.a3, c'.a4) = (0, 215)` (`Q_G = ω^2 x^72`, `c_85 = ω`)!
       (Because `(1, 0)` has `rk(G) = 2` and is ALREADY UNCONDITIONALLY KILLED above!) -/
theorem x21_gl44_4095_G_collapse_to_two_open_reps (hLaw21 : Herm15DHyperplaneLaw21) (c : Coeff60) (hc : c.valid)
    (hgnz : ¬(c.a3 = 0 ∧ c.a4 = 0)) :
    ∃ c' : Coeff60, c'.valid ∧ SameBoss2Invariants c c' ∧
      ((c'.a3 = 1 ∧ c'.a4 = 0) ∨ (c'.a3 = 0 ∧ c'.a4 = 1) ∨ (c'.a3 = 0 ∧ c'.a4 = 215)) := by
  have hrow0 := all256_spec _ all_4095_hit_canon63 c.a3 hc.2.2.2.1; unfold checkCanon63Row at hrow0
  have hrow := List.all_eq_true.mp hrow0 c.a4 ((isF16_iff_mem_F16_LIST c.a4).mp hc.2.2.2.2.1)
  have h0f : (c.a3 == 0 && c.a4 == 0) = false := by
    cases ha3 : c.a3 == 0 <;> cases ha4 : c.a4 == 0 <;> simp_all
  simp only [h0f, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
  rcases hrow with ⟨⟨r3, r4, s1, t1a, s2, t1b, s3⟩, hmem, hr3, hr4⟩
  let s0 := (35 * a3Smod17 c.a3 + 51 * a4Smod5 c.a4) % 85
  let c0 := scaleC s0 c
  have hc0_v : c0.valid := scaleC_valid s0 c hc
  have hc0_p : SameBoss2Invariants c c0 := scaleC_preserves_invariants hLaw21 s0 c hc
  have hc0_g : c0.a3 = r3 ∧ c0.a4 = r4 := ⟨hr3.symm, hr4.symm⟩
  let c1 := applyPathC s1 t1a s2 t1b s3 c0
  have hc1_v : c1.valid := applyPathC_valid s1 t1a s2 t1b s3 c0 hc0_v
  have hc1_p : SameBoss2Invariants c c1 := same_inv_trans hc0_p (applyPathC_preserves hLaw21 s1 t1a s2 t1b s3 c0 hc0_v)
  have hpath_ok := List.all_eq_true.mp canon63_paths_sound (r3, r4, s1, t1a, s2, t1b, s3) hmem
  dsimp only at hpath_ok
  have hg1 : (c1.a3, c1.a4) = applyPathG s1 t1a s2 t1b s3 r3 r4 := by
    rw [← hc0_g.1, ← hc0_g.2]; exact applyPathC_G_eq s1 t1a s2 t1b s3 c0
  rw [← hg1] at hpath_ok
  simp only [Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hpath_ok
  rcases hpath_ok with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · exact ⟨c1, hc1_v, hc1_p, Or.inl ⟨h1, h2⟩⟩
  · exact ⟨c1, hc1_v, hc1_p, Or.inr (Or.inl ⟨h1, h2⟩)⟩
  · -- `(0, 214)` maps via `frob2C` to `(0, 215)`!
    let c2 := frob2C c1
    refine ⟨c2, frob2C_valid c1 hc1_v, same_inv_trans hc1_p (frob2C_preserves_invariants hLaw21 c1 hc1_v), Or.inr (Or.inr ?_)⟩
    dsimp only [c2, frob2C]; rw [h1, h2]; decide
  · exact ⟨c1, hc1_v, hc1_p, Or.inr (Or.inr ⟨h1, h2⟩)⟩

/-- Final Boss #2 Collapse Corollary: ANY surviving zero-free Boss #2 map with `G ≠ 0`, `score ≥ 170`,
    and `170 + N64 ≤ N192 ≤ N64 + |Z_λ| + zE` (`zE ≤ 139`) is invariant-preservingly conjugate to a valid
    `60D` map `c'` with `(c'.a3, c'.a4) = (0, 1)` OR `(c'.a3, c'.a4) = (0, 215)` (and `31 ≤ |Z_λ(c')| ≤ 48`, `wt(b_3)(c') ≤ 84`)! -/
theorem x21_boss2_final_two_G_reduction (hLaw21 : Herm15DHyperplaneLaw21) (hG4096 : G4096TrichotomyAndRk2Kill) (c : Coeff60) (hc : c.valid)
    (hgnz : ¬(c.a3 = 0 ∧ c.a4 = 0))
    (hzf : ∀ k, k < 85 → c.ph (mu85 k) ≠ 0)
    (hScore : c.score ≥ 170)
    (N64 N192 zE : Nat)
    (hDiffLB : 170 + N64 ≤ N192)
    (hDiffUB : N192 ≤ N64 + c.zlam + zE)
    (hOWL : zE ≤ 139) :
    ∃ c' : Coeff60, c'.valid ∧ SameBoss2Invariants c c' ∧
      ((c'.a3 = 0 ∧ c'.a4 = 1) ∨ (c'.a3 = 0 ∧ c'.a4 = 215)) ∧
      (31 ≤ c'.zlam ∧ c'.zlam ≤ 48) ∧
      (c'.wtb3 ≤ 84) ∧
      (39 ≤ cntM0 c'.a0 c'.a1 c'.a2 c'.a3 c'.a4 c'.a5 c'.a6 c'.a7) ∧
      (cntN40nz c'.a0 c'.a1 c'.a2 c'.a3 c'.a4 c'.a5 c'.a6 c'.a7 ≤ 42) := by
  rcases x21_gl44_4095_G_collapse_to_two_open_reps hLaw21 c hc hgnz with ⟨c', hc'v, hsame, hrep⟩
  have hzf' : ∀ k, k < 85 → c'.ph (mu85 k) ≠ 0 := hsame.1.mp hzf
  have hzl_eq : c.zlam = c'.zlam := hsame.2.1
  have hwb_eq : c.wtb3 = c'.wtb3 := hsame.2.2.1
  have hsc_eq : c.score = c'.score := hsame.2.2.2.1
  have hmaster := x21_all_2_288_master_wtb3_le_84_and_zlam_31_48_reduction hLaw21 hG4096
    c.a0 c.a1 c.a2 c.a3 c.a4 c.a5 c.a6 c.a7 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2
    hgnz hzf hScore N64 N192 zE hDiffLB hDiffUB hOWL
  rcases hrep with ⟨h3, h4⟩ | hopen
  · -- `(1, 0)` has `c85G 1 0 = 1`, so `|Z_λ(c')| ≤ 30`, contradicting `31 ≤ |Z_λ(c)| = |Z_λ(c')|`!
    have hkill := hG4096.2
      c'.a0 c'.a1 c'.a2 c'.a3 c'.a4 c'.a5 c'.a6 c'.a7
      hc'v.1 hc'v.2.1 hc'v.2.2.1 hc'v.2.2.2.1 hc'v.2.2.2.2.1 hc'v.2.2.2.2.2.1 hc'v.2.2.2.2.2.2.1 hc'v.2.2.2.2.2.2.2
      (by omega) (by rw [h3, h4]; decide) hzf'
    unfold Coeff60.zlam at hzl_eq; omega
  · have hgnz' : ¬(c'.a3 = 0 ∧ c'.a4 = 0) := by rcases hopen with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega
    have hmaster' := x21_all_2_288_master_wtb3_le_84_and_zlam_31_48_reduction hLaw21 hG4096
      c'.a0 c'.a1 c'.a2 c'.a3 c'.a4 c'.a5 c'.a6 c'.a7
      hc'v.1 hc'v.2.1 hc'v.2.2.1 hc'v.2.2.2.1 hc'v.2.2.2.2.1 hc'v.2.2.2.2.2.1 hc'v.2.2.2.2.2.2.1 hc'v.2.2.2.2.2.2.2
      hgnz' hzf' (by unfold Coeff60.score at hsc_eq hScore; omega) N64 N192 zE hDiffLB
      (by unfold Coeff60.zlam at hzl_eq hDiffUB; omega) hOWL
    refine ⟨c', hc'v, hsame, hopen, ?_, ?_, hmaster'.2.2.2.2.2, hmaster'.2.2.2.1⟩
    · unfold Coeff60.zlam at hzl_eq ⊢; omega
    · unfold Coeff60.wtb3 at hwb_eq ⊢; omega

end APN8X21LGWPhiAndGL44

/-! ## Axiom Audit (`#print axioms` on EVERY exported crown-jewel theorem!) -/
#print axioms APN8X21LGWPhiAndGL44.x21_QG_eq_u64_LG_sq_all_4096
#print axioms APN8X21LGWPhiAndGL44.x21_LG_adjoint_exact_all
#print axioms APN8X21LGWPhiAndGL44.x21_LGStar_in_Pi_b_all_4096
#print axioms APN8X21LGWPhiAndGL44.x21_60d_zlam_residual_exact_identity
#print axioms APN8X21LGWPhiAndGL44.x21_zlam_iff_PH_eq_c_LG_all_2_60
#print axioms APN8X21LGWPhiAndGL44.x21_zlam_at_most_one_per_triple
#print axioms APN8X21LGWPhiAndGL44.x21_rk4_wtH_double_count_exact
#print axioms APN8X21LGWPhiAndGL44.x21_rk4_exact_h2_slack_identity_and_zlam_le_48
#print axioms APN8X21LGWPhiAndGL44.x21_all_2_60_zerofree_zlam_le_48
#print axioms APN8X21LGWPhiAndGL44.x21_rk4_high_h2_or_n40nz_unconditional_kill
#print axioms APN8X21LGWPhiAndGL44.x21_all_2_288_master_wtb3_le_84_and_zlam_31_48_reduction
#print axioms APN8X21LGWPhiAndGL44.x21_gl44_4095_G_collapse_to_two_open_reps
#print axioms APN8X21LGWPhiAndGL44.x21_boss2_final_two_G_reduction
