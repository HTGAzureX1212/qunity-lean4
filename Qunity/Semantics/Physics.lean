import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Qunity.Semantics.Denotations
import Qunity.Semantics.WellDefined

/-!
# Kraus operators and the physical semantics of Qunity

This file starts the formalization of Theorem 4.8 of the Qunity paper:

* the denotation of a pure expression (at a fixed classical valuation) and of a
  coherent program is a *Kraus operator*, i.e. a linear map `E` with
  `E† E ⊑ 1`;
* the denotation of a mixed expression and of a quantum channel is a completely
  positive, trace non-increasing superoperator.

We store a linear map `H(X) → H(Y)` as a `Matrix X Y ℂ` whose entry `M x y` is
the amplitude of `y` on input `x`.  Consequently matrix multiplication `A * B`
is the composite `B ∘ A`, and the Kraus condition `E† E ⊑ 1` reads
`M * M† ≤ 1` in the Loewner order on `Matrix X X ℂ`.

The file contains the order/norm infrastructure together with the easy
combinators (composition and adjunction of Kraus operators, the coherent
abstraction rule, and the `left`/`right` embeddings).  The rule-by-rule
induction over derivations is developed on top of it.
-/

namespace Qunity

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker
open Matrix

/-! ## The Kraus predicate and its closure properties -/

/-- A matrix `M : Matrix X Y ℂ` is a Kraus operator when `M * M† ≤ 1`.  In the
usual orientation (rows are inputs, columns are outputs) this is the Löwner
condition `E† E ⊑ 1`. -/
def IsKraus {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (M : Matrix X Y ℂ) : Prop :=
  M * Matrix.conjTranspose M ≤ 1

theorem isKraus_one {X : Type*} [Fintype X] [DecidableEq X] :
    IsKraus (1 : Matrix X X ℂ) := by
  unfold IsKraus
  rw [Matrix.conjTranspose_one, Matrix.mul_one]

/-- A Kraus operator is a contraction for the operator norm. -/
theorem isKraus_norm {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] {M : Matrix X Y ℂ} (h : IsKraus M) : ‖M‖ ≤ 1 := by
  unfold IsKraus at h
  have hpsd : (M * Matrix.conjTranspose M).PosSemidef :=
    Matrix.posSemidef_self_mul_conjTranspose M
  have hnorm : ‖M * Matrix.conjTranspose M‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ hpsd.nonneg).mpr h
  have h1 : ‖M * Matrix.conjTranspose M‖ = ‖M‖ * ‖M‖ := by
    have := Matrix.l2_opNorm_conjTranspose_mul_self (Matrix.conjTranspose M)
    simpa [Matrix.l2_opNorm_conjTranspose] using this
  rw [h1] at hnorm
  nlinarith [norm_nonneg M]

/-- Conversely, a contraction is a Kraus operator. -/
theorem isKraus_of_norm {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] {M : Matrix X Y ℂ} (h : ‖M‖ ≤ 1) : IsKraus M := by
  unfold IsKraus
  have hpsd : (M * Matrix.conjTranspose M).PosSemidef :=
    Matrix.posSemidef_self_mul_conjTranspose M
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ hpsd.nonneg).mp
  have h1 : ‖M * Matrix.conjTranspose M‖ = ‖M‖ * ‖M‖ := by
    have := Matrix.l2_opNorm_conjTranspose_mul_self (Matrix.conjTranspose M)
    simpa [Matrix.l2_opNorm_conjTranspose] using this
  rw [h1]
  nlinarith [norm_nonneg M]

/-- Swapping the two products preserves the Kraus bound. -/
theorem adjoint_le_one {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] {M : Matrix X Y ℂ}
    (h : Matrix.conjTranspose M * M ≤ 1) : M * Matrix.conjTranspose M ≤ 1 := by
  have hpsd : (Matrix.conjTranspose M * M).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self M
  have hnorm : ‖Matrix.conjTranspose M * M‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ hpsd.nonneg).mpr h
  have h1 : ‖Matrix.conjTranspose M * M‖ = ‖M‖ * ‖M‖ := by
    have := Matrix.l2_opNorm_conjTranspose_mul_self M
    simpa using this
  rw [h1] at hnorm
  have hM : ‖M‖ ≤ 1 := by nlinarith [norm_nonneg M]
  have hpsd2 : (M * Matrix.conjTranspose M).PosSemidef :=
    Matrix.posSemidef_self_mul_conjTranspose M
  have hnorm2 : ‖M * Matrix.conjTranspose M‖ ≤ 1 := by
    have h2 : ‖M * Matrix.conjTranspose M‖ = ‖M‖ * ‖M‖ := by
      have := Matrix.l2_opNorm_conjTranspose_mul_self (Matrix.conjTranspose M)
      simpa [Matrix.l2_opNorm_conjTranspose] using this
    rw [h2]
    nlinarith [norm_nonneg M]
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ hpsd2.nonneg).mp hnorm2

/-- The adjoint of a Kraus operator is again a Kraus operator. -/
theorem isKraus_conjTranspose {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {M : Matrix X Y ℂ} (h : IsKraus M) :
    IsKraus (Matrix.conjTranspose M) := by
  unfold IsKraus at h ⊢
  simpa using adjoint_le_one (M := Matrix.conjTranspose M) (by simpa using h)

/-- Conjugation preserves the Löwner order. -/
theorem conj_order {b c : Type*} [Fintype b] [Fintype c] [DecidableEq b]
    [DecidableEq c] {A B : Matrix b b ℂ} (h : A ≤ B) (C : Matrix b c ℂ) :
    Matrix.conjTranspose C * A * C ≤ Matrix.conjTranspose C * B * C := by
  rw [Matrix.le_iff] at h ⊢
  have hsub : Matrix.conjTranspose C * B * C - Matrix.conjTranspose C * A * C
      = Matrix.conjTranspose C * (B - A) * C := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  have := Matrix.PosSemidef.mul_mul_conjTranspose_same h (Matrix.conjTranspose C)
  simpa using this

/-- Kraus operators are closed under composition. -/
theorem isKraus_comp {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {A : Matrix X Y ℂ} {B : Matrix Y Z ℂ} (hA : IsKraus A) (hB : IsKraus B) :
    IsKraus (A * B) := by
  unfold IsKraus at hA hB ⊢
  rw [Matrix.conjTranspose_mul]
  have hstep : A * B * (Matrix.conjTranspose B * Matrix.conjTranspose A)
      = A * (B * Matrix.conjTranspose B) * Matrix.conjTranspose A := by
    rw [Matrix.mul_assoc A B (Matrix.conjTranspose B * Matrix.conjTranspose A),
      Matrix.mul_assoc A (B * Matrix.conjTranspose B) (Matrix.conjTranspose A),
      Matrix.mul_assoc B (Matrix.conjTranspose B) (Matrix.conjTranspose A)]
  rw [hstep]
  have hle : A * (B * Matrix.conjTranspose B) * Matrix.conjTranspose A
      ≤ A * (1 : Matrix Y Y ℂ) * Matrix.conjTranspose A := by
    have := conj_order (A := B * Matrix.conjTranspose B) (B := 1) hB
      (Matrix.conjTranspose A)
    simpa using this
  refine hle.trans ?_
  rw [Matrix.mul_one]
  exact hA

/-- A sub-convex combination of Kraus operators is again a Kraus operator:
if the coefficients `w i` are nonnegative reals with `∑ w i ≤ 1`, then
`∑ i, w i • B i` is Kraus whenever every `B i` is.  This is the algebraic
content of the fact that classical mixing cannot increase the norm. -/
theorem isKraus_convex {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i) ≤ 1)
    (B : ι → Matrix X Y ℂ) (hB : ∀ i, IsKraus (B i)) :
    IsKraus (∑ i, ((w i : ℝ) : ℂ) • B i) := by
  apply isKraus_of_norm
  calc ‖∑ i, ((w i : ℝ) : ℂ) • B i‖
      ≤ ∑ i, ‖((w i : ℝ) : ℂ) • B i‖ := norm_sum_le _ _
    _ = ∑ i, w i * ‖B i‖ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_smul]
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]
    _ ≤ ∑ i, w i * 1 := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (isKraus_norm (hB i)) (hw i)
    _ = ∑ i, w i := by simp
    _ ≤ 1 := hw1

theorem Matrix.posSemidef_blockDiagonal {o m : Type*} [Fintype o] [Fintype m] [DecidableEq o]
    (F : o → Matrix m m ℂ) (hF : ∀ k, (F k).PosSemidef) :
    (Matrix.blockDiagonal F).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.isHermitian_blockDiagonal_iff.mpr (fun k => (hF k).1)
  · intro x
    have hsplit : dotProduct (star x) (Matrix.mulVec (Matrix.blockDiagonal F) x)
        = ∑ k, dotProduct (star (fun a => x (a, k)))
            (Matrix.mulVec (F k) (fun a => x (a, k))) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
      simp
      rw [Finset.sum_comm]
    rw [hsplit]
    exact Finset.sum_nonneg (fun k _ => (hF k).dotProduct_mulVec_nonneg _)



theorem isKraus_blockDiagonal {Δ Δ' Y : Type*} [Fintype Δ] [Fintype Δ'] [Fintype Y]
    [DecidableEq Δ] [DecidableEq Δ'] [DecidableEq Y]
    (M : Matrix (Δ' × Δ) Y ℂ)
    (hdiag : ∀ (δ δ' : Δ), δ ≠ δ' → ∀ (a a' : Δ'),
      ∑ y, M (a, δ) y * star (M (a', δ') y) = 0)
    (hblock : ∀ δ, IsKraus (fun (a : Δ') (y : Y) => M (a, δ) y)) :
    IsKraus M := by
  let N : Δ → Matrix Δ' Y ℂ := fun δ a y => M (a, δ) y
  unfold IsKraus
  rw [Matrix.le_iff]
  have heq : M * Matrix.conjTranspose M
      = Matrix.blockDiagonal (fun δ => N δ * Matrix.conjTranspose (N δ)) := by
    ext ⟨a, δ⟩ ⟨a', δ'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.blockDiagonal_apply, N]
    by_cases h : δ = δ'
    · subst h; rw [ite_eq_left rfl]; rfl
    · rw [ite_eq_right h]
      exact hdiag δ δ' h a a'
  rw [heq]
  rw [show (1 : Matrix (Δ' × Δ) (Δ' × Δ) ℂ) = Matrix.blockDiagonal (fun _ => 1) from
    (Matrix.blockDiagonal_one).symm]
  rw [← Matrix.blockDiagonal_sub]
  apply Matrix.posSemidef_blockDiagonal
  intro δ
  have hb : IsKraus (N δ) := hblock δ
  unfold IsKraus at hb
  rw [Matrix.le_iff] at hb
  exact hb

theorem isKraus_submatrix_equiv {X X' Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype Y]
    (e : X' ≃ X) (M : Matrix X Y ℂ) :
    IsKraus (M.submatrix e id) ↔ IsKraus M := by
  unfold IsKraus
  rw [Matrix.le_iff, Matrix.le_iff]
  have hgram : ((M.submatrix e id) * (M.submatrix e id).conjTranspose)
      = (M * M.conjTranspose).submatrix e e := by
    rw [Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul M M.conjTranspose e id e (Function.bijective_id)]
  have hsub : ((1 : Matrix X X ℂ) - M * M.conjTranspose).submatrix e e
      = 1 - (M * M.conjTranspose).submatrix e e := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
  rw [hgram, ← hsub]
  exact Matrix.posSemidef_submatrix_equiv e

/-- The coherent abstraction rule `λ e ↦ e'` is the composite of the Kraus
operators of `e'` and `e†`. -/
theorem isKraus_coherentAbs {Δ X Y : Type*} [Fintype Δ] [Fintype X] [Fintype Y]
    [DecidableEq Δ] [DecidableEq X] [DecidableEq Y]
    {Mp : Matrix Δ X ℂ} {Mq : Matrix Δ Y ℂ} (hp : IsKraus Mp) (hq : IsKraus Mq) :
    IsKraus (Matrix.conjTranspose Mp * Mq) := by
  apply isKraus_of_norm
  calc ‖Matrix.conjTranspose Mp * Mq‖ ≤ ‖Matrix.conjTranspose Mp‖ * ‖Mq‖ :=
        Matrix.l2_opNorm_mul _ _
  _ = ‖Mp‖ * ‖Mq‖ := by rw [Matrix.l2_opNorm_conjTranspose]
  _ ≤ 1 * 1 := mul_le_mul (isKraus_norm hp) (isKraus_norm hq) (norm_nonneg _) zero_le_one
  _ = 1 := one_mul 1

/-! ## Matrices of pure expressions and coherent programs -/

/-- The linear operator denoted by a pure expression at a fixed classical
valuation `σ`.  Its domain is the quantum context `Δ`, its codomain the type
`T`. -/
noncomputable abbrev PureMatrix {Γ Δ : Context} {e : Expression} {T : DataType}
    (d : PureDerivation Γ Δ e T) (σ : Valuation Γ) :
    Matrix (Valuation Δ) (Value T) ℂ :=
  fun τ v => pureAmplitude d σ τ v

/-- The linear operator denoted by a coherent program. -/
noncomputable abbrev CoherentMatrix {f : Program} {T T' : DataType}
    (d : ProgramDerivation f (T ⇝ T')) : Matrix (Value T) (Value T') ℂ :=
  fun v w => programAmplitude d v w

/-- The matrix of an application is the product of the argument matrix with
the program matrix. -/
theorem pureMatrix_pureApp {Γ Δ : Context} {e : Expression} {f : Program}
    {T T' : DataType} (df : ProgramDerivation f (T ⇝ T'))
    (de : PureDerivation Γ Δ e T) (σ : Valuation Γ) :
    PureMatrix (.hasTypePureApp df de) σ = PureMatrix de σ * CoherentMatrix df := by
  ext τ v
  simp only [PureMatrix, CoherentMatrix, Matrix.mul_apply]
  rw [pureAmplitude.eq_6, Value.sum_enum]
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- The matrix of a coherent abstraction is `Mq * Mp†` (written `Mp† * Mq` in
the input/output orientation). -/
theorem coherentMatrix_coherentAbs {Δ : Context} {e e' : Expression}
    {T T' : DataType} (dp : PureDerivation [] Δ e T)
    (dq : PureDerivation [] Δ e' T') :
    CoherentMatrix (.hasCoherentTypeAbs dp dq)
      = Matrix.conjTranspose (PureMatrix dp .nil) * PureMatrix dq .nil := by
  ext v w
  simp only [CoherentMatrix, PureMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [programAmplitude.eq_4]
  beta_reduce
  rw [Valuation.sum_enum]
  apply Finset.sum_congr rfl
  intro τ _
  ring

/-! ## The `left` and `right` embeddings -/

/-- The matrix of the `left` embedding `T₀ ⇝ T₀ ⊕ T₁`. -/
def leftMatrix (T₀ T₁ : DataType) : Matrix (Value T₀) (Value (T₀ ⊕ T₁)) ℂ :=
  fun v w => leftAmplitude v w

/-- The matrix of the `right` embedding `T₁ ⇝ T₀ ⊕ T₁`. -/
def rightMatrix (T₀ T₁ : DataType) : Matrix (Value T₁) (Value (T₀ ⊕ T₁)) ℂ :=
  fun v w => rightAmplitude v w

theorem coherentMatrix_left {T₀ T₁ : DataType} :
    CoherentMatrix (.hasTypeLeft (T₀ := T₀) (T₁ := T₁)) = leftMatrix T₀ T₁ := by
  funext v w
  simp only [CoherentMatrix, leftMatrix]
  rw [programAmplitude.eq_2]

theorem coherentMatrix_right {T₀ T₁ : DataType} :
    CoherentMatrix (.hasTypeRight (T₀ := T₀) (T₁ := T₁)) = rightMatrix T₀ T₁ := by
  funext v w
  simp only [CoherentMatrix, rightMatrix]
  rw [programAmplitude.eq_3]

theorem leftMatrix_isometry (T₀ T₁ : DataType) :
    leftMatrix T₀ T₁ * Matrix.conjTranspose (leftMatrix T₀ T₁) = 1 := by
  ext a a'
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases haa : a = a'
  · subst haa
    rw [ite_eq_left rfl]
    rw [Fintype.sum_eq_single (Value.inl a)]
    · simp [leftMatrix, leftAmplitude]
    · intro b hb
      cases b with
      | inl x =>
          have hx : a ≠ x := fun h => hb (by rw [h])
          simp [leftMatrix, leftAmplitude, hx]
      | inr x => simp [leftMatrix, leftAmplitude]
  · rw [ite_eq_right haa]
    apply Finset.sum_eq_zero
    intro b _
    cases b with
    | inl x =>
        by_cases hx : a = x
        · subst hx
          have hx' : a' ≠ a := fun h => haa h.symm
          simp [leftMatrix, leftAmplitude, hx']
        · simp [leftMatrix, leftAmplitude, hx]
    | inr x => simp [leftMatrix, leftAmplitude]

theorem rightMatrix_isometry (T₀ T₁ : DataType) :
    rightMatrix T₀ T₁ * Matrix.conjTranspose (rightMatrix T₀ T₁) = 1 := by
  ext a a'
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases haa : a = a'
  · subst haa
    rw [ite_eq_left rfl]
    rw [Fintype.sum_eq_single (Value.inr a)]
    · simp [rightMatrix, rightAmplitude]
    · intro b hb
      cases b with
      | inl x => simp [rightMatrix, rightAmplitude]
      | inr x =>
          have hx : a ≠ x := fun h => hb (by rw [h])
          simp [rightMatrix, rightAmplitude, hx]
  · rw [ite_eq_right haa]
    apply Finset.sum_eq_zero
    intro b _
    cases b with
    | inl x => simp [rightMatrix, rightAmplitude]
    | inr x =>
        by_cases hx : a = x
        · subst hx
          have hx' : a' ≠ a := fun h => haa h.symm
          simp [rightMatrix, rightAmplitude, hx']
        · simp [rightMatrix, rightAmplitude, hx]

theorem isKraus_left (T₀ T₁ : DataType) :
    IsKraus (leftMatrix T₀ T₁) := by
  unfold IsKraus
  rw [leftMatrix_isometry]

theorem isKraus_right (T₀ T₁ : DataType) :
    IsKraus (rightMatrix T₀ T₁) := by
  unfold IsKraus
  rw [rightMatrix_isometry]

/-! ## The `u₃` gate -/

/-- The matrix of the `u₃` gate. -/
noncomputable def gateMatrix (θ φ ρ : RealConstant) :
    Matrix (Value Bit) (Value Bit) ℂ :=
  fun v w => gateAmplitude θ φ ρ v w

theorem bit_cases (v : Value Bit) :
    v = (Value.inl .unit : Value Bit) ∨ v = (Value.inr .unit : Value Bit) := by
  cases v with
  | inl a => cases a; exact Or.inl rfl
  | inr b => cases b; exact Or.inr rfl

theorem Value.univ_bit : (Finset.univ : Finset (Value Bit)) =
    ({(Value.inl .unit : Value Bit), (Value.inr .unit : Value Bit)} : Finset (Value Bit)) := by
  decide

/-- A sum over the two values of `Bit`. -/
theorem Value.sum_bit {α : Type*} [AddCommMonoid α] (f : Value Bit → α) :
    (∑ v, f v) = f (Value.inl .unit : Value Bit) + f (Value.inr .unit : Value Bit) := by
  rw [Value.univ_bit]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton, add_comm]

theorem gate_inl_inl (θ φ ρ : RealConstant) :
    gateAmplitude θ φ ρ (.inl .unit) (.inl .unit) = (Real.cos (θ.eval / 2) : ℂ) := rfl
theorem gate_inl_inr (θ φ ρ : RealConstant) :
    gateAmplitude θ φ ρ (.inl .unit) (.inr .unit) =
      Complex.exp (Complex.I * (φ.eval : ℂ)) * (Real.sin (θ.eval / 2) : ℂ) := rfl
theorem gate_inr_inl (θ φ ρ : RealConstant) :
    gateAmplitude θ φ ρ (.inr .unit) (.inl .unit) =
      -Complex.exp (Complex.I * (ρ.eval : ℂ)) * (Real.sin (θ.eval / 2) : ℂ) := rfl
theorem gate_inr_inr (θ φ ρ : RealConstant) :
    gateAmplitude θ φ ρ (.inr .unit) (.inr .unit) =
      Complex.exp (Complex.I * ((φ.eval + ρ.eval) : ℂ)) * (Real.cos (θ.eval / 2) : ℂ) := rfl

theorem star_ofReal' (r : ℝ) : star ((r:ℂ)) = (r:ℂ) := by
  rw [Complex.star_def]; exact Complex.conj_ofReal r

theorem star_exp_neg (r : ℝ) :
    star (Complex.exp (Complex.I * (r:ℂ))) = Complex.exp (-(Complex.I * (r:ℂ))) := by
  have h : -(Complex.I * (r:ℂ)) = star (Complex.I * (r:ℂ)) := by
    simp [Complex.conj_I]
  rw [h]
  exact (Complex.exp_conj _).symm

theorem exp_mul_star (r : ℝ) :
    Complex.exp (Complex.I * (r:ℂ)) * star (Complex.exp (Complex.I * (r:ℂ))) = 1 := by
  rw [star_exp_neg, ← Complex.exp_add,
    show Complex.I * (r:ℂ) + -(Complex.I * (r:ℂ)) = 0 by ring, Complex.exp_zero]

theorem exp_mul_star_exp_add (φ ρ : ℝ) :
    Complex.exp (Complex.I * (φ:ℂ)) * star (Complex.exp (Complex.I * ((φ:ℂ)+(ρ:ℂ))))
      = star (Complex.exp (Complex.I * (ρ:ℂ))) := by
  rw [show ((φ:ℂ)+(ρ:ℂ)) = ((φ+ρ:ℝ):ℂ) by push_cast; ring]
  rw [star_exp_neg (φ+ρ), star_exp_neg ρ, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem exp_add_mul_star_exp (φ ρ : ℝ) :
    Complex.exp (Complex.I * ((φ:ℂ)+(ρ:ℂ))) * star (Complex.exp (Complex.I * (φ:ℂ)))
      = Complex.exp (Complex.I * (ρ:ℂ)) := by
  rw [show ((φ:ℂ)+(ρ:ℂ)) = ((φ+ρ:ℝ):ℂ) by push_cast; ring]
  rw [star_exp_neg φ, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem unit_mul_star (u : ℂ) (hu : u * star u = 1) (s : ℂ) :
    (u*s) * star (u*s) = s * star s := by
  rw [star_mul]
  calc (u*s)*(star s * star u) = (u*star u)*(s*star s) := by ring
  _ = s * star s := by rw [hu, one_mul]

theorem cos_sin_one (x : ℝ) :
    (Real.cos x : ℂ) * star (Real.cos x : ℂ)
      + (Real.sin x : ℂ) * star (Real.sin x : ℂ) = 1 := by
  rw [star_ofReal' (Real.cos x), star_ofReal' (Real.sin x)]
  norm_cast
  nlinarith [Real.cos_sq_add_sin_sq x]

theorem diag_inl (c s u : ℂ) (hu : u * star u = 1)
    (h : c * star c + s * star s = 1) :
    c * star c + (u*s) * star (u*s) = 1 := by
  rw [unit_mul_star u hu s]; exact h

theorem neg_exp_mul_star (r : ℝ) :
    (-Complex.exp (Complex.I * (r:ℂ))) * star (-Complex.exp (Complex.I * (r:ℂ))) = 1 := by
  rw [star_neg, neg_mul_neg, exp_mul_star]

theorem offdiag_inl_inr (c s eφ eφρ eρ : ℂ) (hc : star c = c) (hs : star s = s)
    (h : eφ * star eφρ = star eρ) :
    c * star ((-eρ) * s) + (eφ * s) * star (eφρ * c) = 0 := by
  rw [neg_mul, star_neg, star_mul, star_mul, hc, hs]
  rw [show (eφ*s)*(c*star eφρ) = (s*c)*(eφ*star eφρ) by ring, h]
  ring

theorem offdiag_inr_inl (c s eφ eφρ eρ : ℂ) (hc : star c = c) (hs : star s = s)
    (h : eφρ * star eφ = eρ) :
    ((-eρ) * s) * star c + (eφρ * c) * star (eφ * s) = 0 := by
  rw [neg_mul, hc, star_mul, hs]
  rw [show (eφρ*c)*(s*star eφ) = (c*s)*(eφρ*star eφ) by ring, h]
  ring

theorem gateMatrix_unitary (θ φ ρ : RealConstant) :
    gateMatrix θ φ ρ * Matrix.conjTranspose (gateMatrix θ φ ρ) = 1 := by
  ext v v'
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases bit_cases v with rfl | rfl <;> rcases bit_cases v' with rfl | rfl
  · rw [ite_eq_left rfl, Value.sum_bit]
    simp only [Matrix.conjTranspose_apply, gateMatrix, gate_inl_inl, gate_inl_inr,
      gate_inr_inl, gate_inr_inr]
    exact diag_inl _ _ _ (exp_mul_star φ.eval) (cos_sin_one (θ.eval / 2))
  · rw [ite_eq_right (by intro h; cases h), Value.sum_bit]
    simp only [Matrix.conjTranspose_apply, gateMatrix, gate_inl_inl, gate_inl_inr,
      gate_inr_inl, gate_inr_inr]
    exact offdiag_inl_inr _ _ _ _ _ (star_ofReal' _) (star_ofReal' _)
      (exp_mul_star_exp_add φ.eval ρ.eval)
  · rw [ite_eq_right (by intro h; cases h), Value.sum_bit]
    simp only [Matrix.conjTranspose_apply, gateMatrix, gate_inl_inl, gate_inl_inr,
      gate_inr_inl, gate_inr_inr]
    exact offdiag_inr_inl _ _ _ _ _ (star_ofReal' _) (star_ofReal' _)
      (exp_add_mul_star_exp φ.eval ρ.eval)
  · rw [ite_eq_left rfl, Value.sum_bit]
    simp only [Matrix.conjTranspose_apply, gateMatrix, gate_inl_inl, gate_inl_inr,
      gate_inr_inl, gate_inr_inr]
    rw [show ((φ.eval:ℂ) + (ρ.eval:ℂ)) = ((φ.eval + ρ.eval:ℝ):ℂ) by push_cast; ring]
    rw [unit_mul_star (-Complex.exp (Complex.I * (ρ.eval:ℂ))) (neg_exp_mul_star ρ.eval) _,
      unit_mul_star _ (exp_mul_star (φ.eval + ρ.eval)) _]
    rw [add_comm]
    exact cos_sin_one (θ.eval / 2)

theorem isKraus_gate (θ φ ρ : RealConstant) :
    IsKraus (gateMatrix θ φ ρ) := by
  unfold IsKraus
  rw [gateMatrix_unitary]

theorem coherentMatrix_gate (θ φ ρ : RealConstant) :
    CoherentMatrix (.hasTypeGate (θ := θ) (φ := φ) (ρ := ρ)) = gateMatrix θ φ ρ := by
  funext v w
  simp only [CoherentMatrix, gateMatrix]
  rw [programAmplitude.eq_1]

theorem isKraus_coherent_gate (θ φ ρ : RealConstant) :
    IsKraus (CoherentMatrix (.hasTypeGate (θ := θ) (φ := φ) (ρ := ρ))) := by
  rw [coherentMatrix_gate]
  exact isKraus_gate θ φ ρ

/-! ## Relative phase -/

/-- The phase `e^{ir}` attached to a real constant. -/
noncomputable def phase (r : RealConstant) : ℂ :=
  Complex.exp (Complex.I * (r.eval : ℂ))

theorem coherentMatrix_rphase {Δ : Context} {e : Expression} {T : DataType}
    (dp : PureDerivation [] Δ e T) (γ γ' : RealConstant) :
    CoherentMatrix (.hasTypeRphase (γ := γ) (γ' := γ') dp)
      = phase γ' • (1 : Matrix (Value T) (Value T) ℂ)
        + (phase γ - phase γ') •
            (Matrix.conjTranspose (PureMatrix dp .nil) * PureMatrix dp .nil) := by
  ext v w
  simp only [CoherentMatrix, phase]
  rw [programAmplitude.eq_5]
  beta_reduce
  have hsum : (List.map (fun τ => pureAmplitude dp .nil τ w * star (pureAmplitude dp .nil τ v))
        (Valuation.enum Δ)).sum
      = (Matrix.conjTranspose (PureMatrix dp .nil) * PureMatrix dp .nil) v w := by
    rw [Valuation.sum_enum]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, PureMatrix]
    apply Finset.sum_congr rfl
    intro τ _
    ring
  rw [hsum]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : v = w
  · subst h
    rw [ite_eq_left rfl]
    simp only [ite_true]
    ring
  · rw [ite_eq_right h]
    simp only [ite_eq_right h]
    ring

theorem scalar_hc (a b : ℂ) (ha : a * star a = 1) (hb : b * star b = 1) :
    (a-b) * star (a-b) = -(b * star (a-b) + (a-b) * star b) := by
  rw [star_sub]
  rw [show (a - b) * (star a - star b) = a*star a - a*star b - b*star a + b*star b by ring]
  rw [show -(b * (star a - star b) + (a - b) * star b)
        = -b*star a - a*star b + b*star b + b*star b by ring]
  rw [ha, hb]
  ring

theorem rphase_expand {T : Type*} [Fintype T] [DecidableEq T]
    (P : Matrix T T ℂ) (hP : Matrix.conjTranspose P = P) (a b : ℂ)
    (hb : b * star b = 1)
    (hc : (a-b) * star (a-b) = -(b * star (a-b) + (a-b) * star b)) :
    (b • (1 : Matrix T T ℂ) + (a - b) • P) *
      Matrix.conjTranspose (b • (1 : Matrix T T ℂ) + (a - b) • P)
      = 1 + (b * star (a - b) + (a - b) * star b) • (P - P * P) := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hP]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [show star b * b = 1 from by rw [mul_comm]; exact hb]
  rw [show star (a - b) * b = b * star (a - b) from mul_comm _ _]
  rw [show star b * (a - b) = (a - b) * star b from mul_comm _ _]
  rw [show star (a - b) * (a - b) = (a - b) * star (a - b) from mul_comm _ _]
  rw [hc]
  module

/-- A relative-phase operator `b·1 + (a-b)·P` with `|a| = |b| = 1` and
`0 ≤ P ≤ 1` is a contraction. -/
theorem rphase_contraction {T : Type*} [Fintype T] [DecidableEq T]
    (P : Matrix T T ℂ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hP : Matrix.conjTranspose P = P)
    (a b : ℂ) (ha : a * star a = 1) (hb : b * star b = 1) :
    (b • (1 : Matrix T T ℂ) + (a - b) • P) *
      Matrix.conjTranspose (b • (1 : Matrix T T ℂ) + (a - b) • P) ≤ 1 := by
  have hc := scalar_hc a b ha hb
  rw [rphase_expand P hP a b hb hc]
  rw [Matrix.le_iff]
  have hnorm : ‖P‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg P hP0).mpr hP1
  have hsq : (P - P * P).PosSemidef :=
    Matrix.le_iff.mp (CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one hP0 hnorm)
  have hr : b * star (a - b) + (a - b) * star b = -((a-b) * star (a-b)) := by
    rw [hc]; ring
  rw [hr]
  rw [show (1 : Matrix T T ℂ) - (1 + (-((a - b) * star (a - b))) • (P - P * P))
        = ((a - b) * star (a - b)) • (P - P * P) by module]
  rw [show (a - b) * star (a - b) = ((Complex.normSq (a - b) : ℝ) : ℂ) by
    rw [Complex.star_def, Complex.mul_conj]]
  rw [show ((Complex.normSq (a - b) : ℝ) : ℂ) • (P - P * P)
        = Complex.normSq (a - b) • (P - P * P) from
      IsScalarTower.algebraMap_smul ℂ (Complex.normSq (a - b)) (P - P * P)]
  exact Matrix.PosSemidef.smul hsq (Complex.normSq_nonneg _)

theorem isKraus_coherent_rphase {Δ : Context} {e : Expression} {T : DataType}
    (dp : PureDerivation [] Δ e T) (γ γ' : RealConstant)
    (hp : IsKraus (PureMatrix dp .nil)) :
    IsKraus (CoherentMatrix (.hasTypeRphase (γ := γ) (γ' := γ') dp)) := by
  rw [coherentMatrix_rphase]
  apply rphase_contraction
  · exact (Matrix.posSemidef_conjTranspose_mul_self (PureMatrix dp .nil)).nonneg
  · simpa using adjoint_le_one (M := Matrix.conjTranspose (PureMatrix dp .nil))
      (by simpa [IsKraus] using hp)
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · exact exp_mul_star γ.eval
  · exact exp_mul_star γ'.eval

/-! ## First program rules -/

theorem isKraus_coherent_left {T₀ T₁ : DataType} :
    IsKraus (CoherentMatrix (.hasTypeLeft (T₀ := T₀) (T₁ := T₁))) := by
  rw [coherentMatrix_left]
  exact isKraus_left T₀ T₁

theorem isKraus_coherent_right {T₀ T₁ : DataType} :
    IsKraus (CoherentMatrix (.hasTypeRight (T₀ := T₀) (T₁ := T₁))) := by
  rw [coherentMatrix_right]
  exact isKraus_right T₀ T₁

theorem isKraus_coherent_abs {Δ : Context} {e e' : Expression} {T T' : DataType}
    (dp : PureDerivation [] Δ e T) (dq : PureDerivation [] Δ e' T')
    (hp : IsKraus (PureMatrix dp .nil)) (hq : IsKraus (PureMatrix dq .nil)) :
    IsKraus (CoherentMatrix (.hasCoherentTypeAbs dp dq)) := by
  rw [coherentMatrix_coherentAbs]
  exact isKraus_coherentAbs hp hq

/-- **Coherent programs are Kraus operators**, assuming the same statement for
pure expressions.  This isolates the remaining pure-expression obligations
(the leaves, `pair`, `perm`, and especially `ctrl`) from the program rules. -/
theorem coherentMatrix_isKraus
    (hpure : ∀ {Γ Δ : Context} {e : Expression} {T : DataType}
      (dp : PureDerivation Γ Δ e T) (σ : Valuation Γ), IsKraus (PureMatrix dp σ))
    {f : Program} {T T' : DataType} (d : ProgramDerivation f (T ⇝ T')) :
    IsKraus (CoherentMatrix d) := by
  match d with
  | .hasTypeGate => exact isKraus_coherent_gate _ _ _
  | .hasTypeLeft => exact isKraus_coherent_left
  | .hasTypeRight => exact isKraus_coherent_right
  | .hasCoherentTypeAbs dp dq =>
      exact isKraus_coherent_abs dp dq (hpure dp .nil) (hpure dq .nil)
  | .hasTypeRphase dp => exact isKraus_coherent_rphase dp _ _ (hpure dp .nil)

/-! ## Pure expressions: the leaves -/

theorem isKraus_pureUnit {Γ : Context} (h : Context.WellFormed Γ) (σ : Valuation Γ) :
    IsKraus (PureMatrix (.hasTypeUnit h : PureDerivation Γ [] .unit .unit) σ) := by
  unfold IsKraus
  have hmul : PureMatrix (.hasTypeUnit h : PureDerivation Γ [] .unit .unit) σ *
      Matrix.conjTranspose (PureMatrix (.hasTypeUnit h : PureDerivation Γ [] .unit .unit) σ)
      = 1 := by
    ext τ τ'
    cases τ with | nil => ?_
    cases τ' with | nil => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, PureMatrix]
    rw [Fintype.sum_eq_single Value.unit]
    · rw [pureAmplitude.eq_1]; simp
    · intro v hv; cases v; exact absurd rfl hv
  rw [hmul]

theorem isKraus_pureCVar {Γ₁ Γ₂ : Context} {x : Variable} {T : DataType}
    (h : Context.WellFormed (Γ₁ ++ [(x, T)] ++ Γ₂))
    (σ : Valuation (Γ₁ ++ [(x, T)] ++ Γ₂)) :
    IsKraus (PureMatrix (.hasTypeCVar (Γ₁ := Γ₁) (Γ₂ := Γ₂) (x := x) (T := T) h) σ) := by
  unfold IsKraus
  have hmul : PureMatrix (.hasTypeCVar (Γ₁ := Γ₁) (Γ₂ := Γ₂) (x := x) (T := T) h) σ *
      Matrix.conjTranspose
        (PureMatrix (.hasTypeCVar (Γ₁ := Γ₁) (Γ₂ := Γ₂) (x := x) (T := T) h) σ) = 1 := by
    ext τ τ'
    cases τ with | nil => ?_
    cases τ' with | nil => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, PureMatrix]
    simp only [pureAmplitude.eq_3]
    rw [Fintype.sum_eq_single ((σ.lookup x T).get (by
      apply Valuation.lookup_isSome
      exact List.mem_append_left Γ₂
        (List.mem_append_right Γ₁ (List.mem_singleton_self (x, T)))))]
    · rw [ite_eq_left rfl]; simp
    · intro v hv
      rw [ite_eq_right hv]; simp
  rw [hmul]

theorem isKraus_pureQVar {Γ : Context} {x : Variable} {T : DataType}
    (h : Context.WellFormed Γ) (hx : x ∉ Γ.dom) (σ : Valuation Γ) :
    IsKraus (PureMatrix (.hasTypeQVar (Γ := Γ) (x := x) (T := T) h hx) σ) := by
  unfold IsKraus
  have hmul : PureMatrix (.hasTypeQVar (Γ := Γ) (x := x) (T := T) h hx) σ *
      Matrix.conjTranspose
        (PureMatrix (.hasTypeQVar (Γ := Γ) (x := x) (T := T) h hx) σ) = 1 := by
    ext τ τ'
    cases τ with
    | cons a ta =>
      cases ta with | nil => ?_
      cases τ' with
      | cons b tb =>
        cases tb with | nil => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, PureMatrix]
        simp only [pureAmplitude.eq_4, Valuation.singleton]
        by_cases hab : a = b
        · subst hab
          rw [ite_eq_left rfl]
          rw [Fintype.sum_eq_single a]
          · rw [ite_eq_left rfl]; simp
          · intro v hv
            rw [ite_eq_right hv]; simp
        · rw [ite_eq_right (by intro hEq; cases hEq; exact hab rfl)]
          apply Finset.sum_eq_zero
          intro v hv
          by_cases hva : v = a
          · subst hva
            have hvb : v ≠ b := by intro hEq; exact hab hEq
            rw [ite_eq_left rfl, ite_eq_right hvb]; simp
          · rw [ite_eq_right hva]; simp
  rw [hmul]

/-! ## Mixed expressions: kernels, complete positivity, trace non-increase -/

/-- The kernel matrix of a mixed derivation.  Entry `(τ,v),(τ',v')` is the
amplitude `A(τ,τ',v,v')`. -/
noncomputable abbrev MixedKernel {Δ : Context} {e : Expression} {T : DataType}
    (d : MixedDerivation Δ e T) :
    Matrix (Valuation Δ × Value T) (Valuation Δ × Value T) ℂ :=
  fun (τ, v) (τ', v') => mixedAmplitude d τ τ' v v'

/-- Action of a kernel on an operator, extended by the identity on an ancilla
`α`. -/
noncomputable def applyKernel {α Δ T : Type*} [Fintype α] [Fintype Δ] [Fintype T]
    (K : Matrix (Δ × T) (Δ × T) ℂ) (X : Matrix (α × Δ) (α × Δ) ℂ) :
    Matrix (α × T) (α × T) ℂ :=
  fun (a, c) (a', c') => ∑ b, ∑ b', K (b, c) (b', c') * X (a, b) (a', b')

/-- A kernel is completely positive when every ancilla extension sends
positive semidefinite operators to positive semidefinite operators. -/
def IsCP {Δ T : Type*} [Fintype Δ] [Fintype T]
    (K : Matrix (Δ × T) (Δ × T) ℂ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (X : Matrix (α × Δ) (α × Δ) ℂ),
    X.PosSemidef → (applyKernel K X).PosSemidef

/-- Partial trace of a kernel over the output index. -/
noncomputable def partialTraceT {Δ T : Type*} [Fintype T]
    (K : Matrix (Δ × T) (Δ × T) ℂ) : Matrix Δ Δ ℂ :=
  fun τ τ' => ∑ v, K (τ, v) (τ', v)

/-- Trace non-increase: the partial trace over the output is a contraction. -/
def IsTNI {Δ T : Type*} [Fintype Δ] [DecidableEq Δ] [Fintype T]
    (K : Matrix (Δ × T) (Δ × T) ℂ) : Prop :=
  partialTraceT K ≤ 1

section MixedKernel

variable {Δ T : Type*} [Fintype Δ] [Fintype T] [DecidableEq Δ] [DecidableEq T]

/-- Kernels act additively on operators. -/
theorem applyKernel_add {α : Type*} [Fintype α]
    (K L : Matrix (Δ × T) (Δ × T) ℂ) (X : Matrix (α × Δ) (α × Δ) ℂ) :
    applyKernel (K + L) X = applyKernel K X + applyKernel L X := by
  ext x y
  simp only [applyKernel, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Swap the two outer blocks of a four-fold sum. -/
theorem sum_swap_four {ι κ σ τ : Type*} [Fintype ι] [Fintype κ] [Fintype σ] [Fintype τ]
    (f : ι → κ → σ → τ → ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  calc (∑ i, ∑ j, ∑ k, ∑ l, f i j k l)
      = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l := by
        apply Finset.sum_congr rfl; intro i _
        exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, f i j k l := by
        exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l := by
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro i _
        exact Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
        apply Finset.sum_congr rfl; intro k _
        exact Finset.sum_comm

/-- Kernels compose: the action of `applyKernel K L` is the composite action. -/
theorem applyKernel_applyKernel {ΔK TK ΔL α : Type*}
    [Fintype ΔK] [Fintype TK] [Fintype ΔL] [Fintype α]
    (K : Matrix (ΔK × TK) (ΔK × TK) ℂ)
    (L : Matrix (ΔL × ΔK) (ΔL × ΔK) ℂ) (X : Matrix (α × ΔL) (α × ΔL) ℂ) :
    applyKernel (applyKernel K L) X = applyKernel K (applyKernel L X) := by
  ext x y
  obtain ⟨a, c⟩ := x
  obtain ⟨a', c'⟩ := y
  simp only [applyKernel, Finset.mul_sum, Finset.sum_mul]
  rw [sum_swap_four (f := fun b b' w w' =>
    K (w, c) (w', c') * L (b, w) (b', w') * X (a, b) (a', b'))]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro b' _
  apply Finset.sum_congr rfl; intro w _
  apply Finset.sum_congr rfl; intro w' _
  ring

/-- The rank-one kernel `M ρ M†` associated with a linear operator `M`. -/
noncomputable def rankOneKernel (M : Matrix Δ T ℂ) :
    Matrix (Δ × T) (Δ × T) ℂ :=
  fun (b, c) (b', c') => M b c * star (M b' c')

theorem partialTraceT_rankOneKernel (M : Matrix Δ T ℂ) :
    partialTraceT (rankOneKernel M) = M * Matrix.conjTranspose M := by
  ext τ τ'
  simp only [partialTraceT, rankOneKernel, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The rank-one kernel is trace non-increasing exactly when `M` is a Kraus
operator. -/
theorem isTNI_rankOneKernel (M : Matrix Δ T ℂ) (hM : IsKraus M) :
    IsTNI (rankOneKernel M) := by
  unfold IsTNI
  rw [partialTraceT_rankOneKernel]
  exact hM

/-- The ancilla lift of a linear operator: identity on `α`, `star M` on the
`Δ → T` part.  It is the operator whose sandwich is `rankOneKernel M`. -/
noncomputable def liftRight {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix Δ T ℂ) : Matrix (α × Δ) (α × T) ℂ :=
  fun (a, b) (a', c) => if a = a' then star (M b c) else 0

/-- The sandwich form of a rank-one kernel. -/
theorem applyKernel_rankOneKernel {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix Δ T ℂ) (X : Matrix (α × Δ) (α × Δ) ℂ) :
    applyKernel (rankOneKernel M) X
      = Matrix.conjTranspose (liftRight M) * X * liftRight M := by
  ext x y
  obtain ⟨a, c⟩ := x
  obtain ⟨a', c'⟩ := y
  have hR : (Matrix.conjTranspose (liftRight M) * X * liftRight M :
        Matrix (α × T) (α × T) ℂ) (a, c) (a', c')
      = ∑ b1, ∑ b2, M b1 c * X (a, b1) (a', b2) * star (M b2 c') := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftRight, Fintype.sum_prod_type]
    simp only [apply_ite star, ite_mul, mul_ite, mul_zero, zero_mul, star_zero, star_star]
    rw [Fintype.sum_eq_single a']
    · simp only [ite_true]
      have hinner : ∀ x : Δ,
          (∑ x_1 : α, ∑ x_2 : Δ, if x_1 = a then M x_2 c * X (x_1, x_2) (a', x) else 0)
          = ∑ x_2 : Δ, M x_2 c * X (a, x_2) (a', x) := by
        intro x
        rw [Fintype.sum_eq_single a]
        · simp only [ite_true]
        · intro x_1 hx
          apply Finset.sum_eq_zero
          intro x_2 _
          rw [ite_eq_right hx]
      simp_rw [hinner]
      simp only [Finset.sum_mul]
      conv_lhs => rw [Finset.sum_comm]
    · intro x hx
      apply Finset.sum_eq_zero; intro x_1 _
      rw [ite_eq_right hx]
  rw [hR]
  simp only [applyKernel, rankOneKernel]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro b' _
  ring

/-- Rank-one kernels are completely positive. -/
theorem isCP_rankOneKernel (M : Matrix Δ T ℂ) : IsCP (rankOneKernel M) := by
  intro β _ _ X hX
  rw [applyKernel_rankOneKernel]
  simpa using Matrix.PosSemidef.mul_mul_conjTranspose_same hX
    (Matrix.conjTranspose (liftRight (α := β) M))

/-- Complete positivity is closed under composition of kernels. -/
theorem isCP_applyKernel {ΔK TK ΔL : Type*}
    [Fintype ΔK] [Fintype TK] [Fintype ΔL] [DecidableEq ΔK] [DecidableEq ΔL]
    {K : Matrix (ΔK × TK) (ΔK × TK) ℂ} {L : Matrix (ΔL × ΔK) (ΔL × ΔK) ℂ}
    (hK : IsCP K) (hL : IsCP L) : IsCP (applyKernel K L) := by
  intro α _ _ X hX
  rw [applyKernel_applyKernel]
  exact hK α (applyKernel L X) (hL α X hX)

/-! ### The `mix` rule -/

theorem MixedKernel_hasTypeMix {Δ : Context} {e : Expression} {T : DataType}
    (hΔ : Context.WellFormed Δ) (dp : PureDerivation [] Δ e T) :
    MixedKernel (.hasTypeMix hΔ dp) = rankOneKernel (PureMatrix dp .nil) := by
  ext x y
  obtain ⟨τ, v⟩ := x
  obtain ⟨τ', v'⟩ := y
  simp only [MixedKernel, rankOneKernel, PureMatrix, mixedAmplitude.eq_1]

theorem isCP_mixedMix {Δ : Context} {e : Expression} {T : DataType}
    (hΔ : Context.WellFormed Δ) (dp : PureDerivation [] Δ e T) :
    IsCP (MixedKernel (.hasTypeMix hΔ dp)) := by
  rw [MixedKernel_hasTypeMix]
  exact isCP_rankOneKernel _

theorem isTNI_mixedMix {Δ : Context} {e : Expression} {T : DataType}
    (hΔ : Context.WellFormed Δ) (dp : PureDerivation [] Δ e T)
    (hp : IsKraus (PureMatrix dp .nil)) :
    IsTNI (MixedKernel (.hasTypeMix hΔ dp)) := by
  rw [MixedKernel_hasTypeMix]
  exact isTNI_rankOneKernel _ hp

end MixedKernel

/-! ### Channels -/

/-- The kernel of a program derivation of quantum-channel type. -/
noncomputable abbrev ChannelKernel {f : Program} {T T' : DataType}
    (d : ProgramDerivation f (T ⇛ T')) :
    Matrix (Value T × Value T') (Value T × Value T') ℂ :=
  fun (v, w) (v', w') => programAmplitude d v v' w w'

/-- A coherent program induces a channel by `ρ ↦ M ρ M†`. -/
theorem ChannelKernel_hasTypeChannel {f : Program} {T T' : DataType}
    (df : ProgramDerivation f (T ⇝ T')) :
    ChannelKernel (.hasTypeChannel df) = rankOneKernel (CoherentMatrix df) := by
  ext x y
  obtain ⟨v, w⟩ := x
  obtain ⟨v', w'⟩ := y
  simp only [ChannelKernel, rankOneKernel, CoherentMatrix, programAmplitude.eq_6]

theorem isCP_channel_hasTypeChannel {f : Program} {T T' : DataType}
    (df : ProgramDerivation f (T ⇝ T')) :
    IsCP (ChannelKernel (.hasTypeChannel df)) := by
  rw [ChannelKernel_hasTypeChannel]
  exact isCP_rankOneKernel _

theorem isTNI_channel_hasTypeChannel {f : Program} {T T' : DataType}
    (df : ProgramDerivation f (T ⇝ T')) (hf : IsKraus (CoherentMatrix df)) :
    IsTNI (ChannelKernel (.hasTypeChannel df)) := by
  rw [ChannelKernel_hasTypeChannel]
  exact isTNI_rankOneKernel _ hf

/-! ### The mixed `app` rule -/

theorem MixedKernel_hasMixedTypeApp {Δ : Context} {e : Expression} {T : DataType}
    {f : Program} {T' : DataType} (df : ProgramDerivation f (T ⇛ T'))
    (de : MixedDerivation Δ e T) :
    MixedKernel (.hasMixedTypeApp df de) = applyKernel (ChannelKernel df) (MixedKernel de) := by
  ext x y
  obtain ⟨τ, v⟩ := x
  obtain ⟨τ', v'⟩ := y
  simp only [MixedKernel, applyKernel, ChannelKernel, mixedAmplitude.eq_5]
  simp only [Value.sum_enum]

theorem isCP_mixedApp {Δ : Context} {e : Expression} {T : DataType}
    {f : Program} {T' : DataType} (df : ProgramDerivation f (T ⇛ T'))
    (de : MixedDerivation Δ e T)
    (hdf : IsCP (ChannelKernel df)) (hde : IsCP (MixedKernel de)) :
    IsCP (MixedKernel (.hasMixedTypeApp df de)) := by
  rw [MixedKernel_hasMixedTypeApp]
  exact isCP_applyKernel hdf hde

/-! ### Reindexing kernels -/

section Reindex

variable {β Δ T : Type*} [Fintype β] [DecidableEq β]
  [Fintype Δ] [Fintype T] [DecidableEq Δ] [DecidableEq T]

/-- Transport a kernel along an equivalence of input contexts. -/
noncomputable def reindexKernel (e : β ≃ Δ) (K : Matrix (Δ × T) (Δ × T) ℂ) :
    Matrix (β × T) (β × T) ℂ :=
  fun (b, v) (b', v') => K (e b, v) (e b', v')

theorem applyKernel_reindexKernel {α : Type} [Fintype α] [DecidableEq α]
    (e : β ≃ Δ) (K : Matrix (Δ × T) (Δ × T) ℂ) (X : Matrix (α × β) (α × β) ℂ) :
    applyKernel (reindexKernel e K) X
      = applyKernel K (fun (a, δ) (a', δ') => X (a, e.symm δ) (a', e.symm δ')) := by
  ext x y
  obtain ⟨a, c⟩ := x
  obtain ⟨a', c'⟩ := y
  simp only [applyKernel, reindexKernel]
  rw [Fintype.sum_equiv e
        (fun b => ∑ b', K (e b, c) (e b', c') * X (a, b) (a', b'))
        (fun δ => ∑ b', K (δ, c) (e b', c') * X (a, e.symm δ) (a', b'))
        (by intro b; simp)]
  apply Finset.sum_congr rfl
  intro δ _
  rw [Fintype.sum_equiv e
        (fun b' => K (δ, c) (e b', c') * X (a, e.symm δ) (a', b'))
        (fun δ' => K (δ, c) (δ', c') * X (a, e.symm δ) (a', e.symm δ'))
        (by intro b'; simp)]

/-- Transport a linear map along an equivalence of input contexts. -/
noncomputable def reindexMatrix (e : β ≃ Δ) (M : Matrix Δ T ℂ) : Matrix β T ℂ :=
  fun b t => M (e b) t

theorem isKraus_reindexMatrix (e : β ≃ Δ) {M : Matrix Δ T ℂ} (hM : IsKraus M) :
    IsKraus (reindexMatrix e M) := by
  unfold IsKraus at hM ⊢
  have hsub : reindexMatrix e M * Matrix.conjTranspose (reindexMatrix e M)
      = (M * Matrix.conjTranspose M).submatrix e e := by
    ext i j
    simp [reindexMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix]
  rw [hsub, Matrix.le_iff] at *
  have h := hM.submatrix e
  convert h using 1
  ext i j
  simp [Matrix.submatrix, Matrix.one_apply, e.injective.eq_iff]

theorem isCP_reindexKernel (e : β ≃ Δ) {K : Matrix (Δ × T) (Δ × T) ℂ}
    (hK : IsCP K) : IsCP (reindexKernel e K) := by
  intro α _ _ X hX
  rw [applyKernel_reindexKernel]
  exact hK α (fun (a, δ) (a', δ') => X (a, e.symm δ) (a', e.symm δ'))
    (hX.submatrix (fun x : α × Δ => (x.1, e.symm x.2)))

theorem isTNI_reindexKernel (e : β ≃ Δ) {K : Matrix (Δ × T) (Δ × T) ℂ}
    (hK : IsTNI K) : IsTNI (reindexKernel e K) := by
  unfold IsTNI at hK ⊢
  have hsub : partialTraceT (reindexKernel e K) = (partialTraceT K).submatrix e e := by
    ext i j
    simp [partialTraceT, reindexKernel]
  rw [hsub, Matrix.le_iff] at *
  have h := hK.submatrix e
  convert h using 1
  ext i j
  simp [Matrix.submatrix, Matrix.one_apply, e.injective.eq_iff]

/-- The valuation-level equivalence induced by a context permutation. -/
noncomputable def Valuation.reorderEquiv {Δ₁ Δ₂ : Context} (h : List.Perm Δ₁ Δ₂)
    (hnd : Δ₁.Nodup) : Valuation Δ₁ ≃ Valuation Δ₂ where
  toFun := Valuation.reorder h.symm
  invFun := Valuation.reorder h
  left_inv σ := Valuation.reorder_reorder (h := h.symm) hnd σ
  right_inv τ := Valuation.reorder_reorder (h := h) (h.nodup_iff.mp hnd) τ

/-! ### The `perm` rule -/

theorem MixedKernel_hasMixedTypePerm {Δ Δ' : Context} {e : Expression} {T : DataType}
    (a : Context.WellFormed Δ') (d : MixedDerivation Δ e T) (hperm : List.Perm Δ Δ') :
    MixedKernel (.hasMixedTypePerm a d hperm) =
      reindexKernel (Valuation.reorderEquiv hperm.symm a.nodup) (MixedKernel d) := by
  ext x y
  obtain ⟨τ, v⟩ := x
  obtain ⟨τ', v'⟩ := y
  simp only [MixedKernel, reindexKernel]
  rw [mixedAmplitude.eq_2]
  simp [Valuation.reorderEquiv]

theorem isCP_mixedPerm {Δ Δ' : Context} {e : Expression} {T : DataType}
    (a : Context.WellFormed Δ') (d : MixedDerivation Δ e T) (hperm : List.Perm Δ Δ')
    (hd : IsCP (MixedKernel d)) :
    IsCP (MixedKernel (.hasMixedTypePerm a d hperm)) := by
  rw [MixedKernel_hasMixedTypePerm]
  exact isCP_reindexKernel _ hd

theorem isTNI_mixedPerm {Δ Δ' : Context} {e : Expression} {T : DataType}
    (a : Context.WellFormed Δ') (d : MixedDerivation Δ e T) (hperm : List.Perm Δ Δ')
    (hd : IsTNI (MixedKernel d)) :
    IsTNI (MixedKernel (.hasMixedTypePerm a d hperm)) := by
  rw [MixedKernel_hasMixedTypePerm]
  exact isTNI_reindexKernel _ hd

/-! ### The pure `perm` rule -/

theorem PureMatrix_hasTypePurePerm {Γ Δ Γ' Δ' : Context} {e : Expression} {T : DataType}
    (hΓ' : Context.WellFormed Γ') (hΔ' : Context.WellFormed Δ')
    (d : PureDerivation Γ Δ e T) (hΓ : List.Perm Γ Γ') (hΔ : List.Perm Δ Δ')
    (σ : Valuation Γ') :
    PureMatrix (.hasTypePurePerm hΓ' hΔ' d hΓ hΔ) σ =
      reindexMatrix (Valuation.reorderEquiv hΔ.symm hΔ'.nodup)
        (PureMatrix d (Valuation.reorder hΓ σ)) := by
  ext τ v
  simp only [PureMatrix, reindexMatrix]
  rw [pureAmplitude.eq_7]
  simp [Valuation.reorderEquiv]

theorem isKraus_purePerm {Γ Δ Γ' Δ' : Context} {e : Expression} {T : DataType}
    (hΓ' : Context.WellFormed Γ') (hΔ' : Context.WellFormed Δ')
    (d : PureDerivation Γ Δ e T) (hΓ : List.Perm Γ Γ') (hΔ : List.Perm Δ Δ')
    (σ : Valuation Γ')
    (hd : IsKraus (PureMatrix d (Valuation.reorder hΓ σ))) :
    IsKraus (PureMatrix (.hasTypePurePerm hΓ' hΔ' d hΓ hΔ) σ) := by
  rw [PureMatrix_hasTypePurePerm]
  exact isKraus_reindexMatrix _ hd

end Reindex

/-! ## Positivity of the Kronecker product -/

section KroneckerPos

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem sub_kronecker {l m n p : Type*} (A A' : Matrix l m ℂ) (B : Matrix n p ℂ) :
    (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B := by
  ext i j
  simp [Matrix.kroneckerMap_apply, Matrix.sub_apply]
  ring

theorem kronecker_sub {l m n p : Type*} (A : Matrix l m ℂ) (B B' : Matrix n p ℂ) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' := by
  ext i j
  simp [Matrix.kroneckerMap_apply, Matrix.sub_apply]
  ring

/-- The Kronecker product of positive semidefinite matrices is positive
semidefinite (the Schur product theorem, Kronecker form). -/
theorem Matrix.PosSemidef.kronecker {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨D, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [Matrix.mul_kronecker_mul, Matrix.star_eq_conjTranspose C,
    Matrix.star_eq_conjTranspose D, ← Matrix.conjTranspose_kronecker]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The Kronecker product of two contractions is a contraction. -/
theorem kronecker_le_one {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA0 : A.PosSemidef) (_hB0 : B.PosSemidef) (hA : A ≤ 1) (hB : B ≤ 1) :
    (A ⊗ₖ B) ≤ 1 := by
  rw [Matrix.le_iff] at hA hB ⊢
  have h1 : ((1 - A) ⊗ₖ (1 : Matrix n n ℂ)).PosSemidef :=
    hA.kronecker Matrix.PosSemidef.one
  have h2 : (A ⊗ₖ (1 - B)).PosSemidef := hA0.kronecker hB
  have hsum : ((1 - A) ⊗ₖ (1 : Matrix n n ℂ)) + (A ⊗ₖ (1 - B)) = 1 - A ⊗ₖ B := by
    rw [sub_kronecker, kronecker_sub, Matrix.one_kronecker_one]
    abel
  rw [← hsum]
  exact h1.add h2

/-- The Kronecker product of two contractions, restricted to any injective
index set, is still a contraction. -/
theorem kronecker_submatrix_le_one {m n β : Type*} [Fintype m] [Fintype n] [Fintype β]
    [DecidableEq m] [DecidableEq n] [DecidableEq β]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (f : β → m × n)
    (hf : Function.Injective f) (hA0 : A.PosSemidef) (hB0 : B.PosSemidef)
    (hA : A ≤ 1) (hB : B ≤ 1) :
    (A ⊗ₖ B).submatrix f f ≤ 1 := by
  have hKron : (A ⊗ₖ B) ≤ 1 := kronecker_le_one hA0 hB0 hA hB
  rw [Matrix.le_iff] at hKron ⊢
  have hsubeq : (1 - A ⊗ₖ B).submatrix f f = 1 - (A ⊗ₖ B).submatrix f f := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hfij : f i ≠ f j := fun h => hij (hf h)
      simp [hij, hfij]
  rw [← hsubeq]
  exact hKron.submatrix f

end KroneckerPos

/-! ## The pure `pair` rule -/

theorem Valuation.append_left_cancel {Γ Δ : Context} {σ : Valuation Γ} {τ τ' : Valuation Δ}
    (h : σ.append τ = σ.append τ') : τ = τ' := by
  induction σ with
  | nil => exact h
  | cons v σ ih =>
      exact ih (Valuation.cons.inj h).2

/-- The diagonal (sharing) embedding induced by splitting a valuation into its
`Δ`, `Δ₀`, and `Δ₁` parts. -/
noncomputable def pairIndex (Δ Δ₀ Δ₁ : Context) :
    Valuation (Δ ++ Δ₀ ++ Δ₁) → Valuation (Δ ++ Δ₀) × Valuation (Δ ++ Δ₁) :=
  fun τ =>
    ((Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1,
     ((Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1.split (Γ := Δ) (Δ := Δ₀)).1.append
       (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).2)

theorem pairIndex_fst {Δ Δ₀ Δ₁ : Context} (τ : Valuation (Δ ++ Δ₀ ++ Δ₁)) :
    (pairIndex Δ Δ₀ Δ₁ τ).1 = (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1 := rfl

theorem pairIndex_snd {Δ Δ₀ Δ₁ : Context} (τ : Valuation (Δ ++ Δ₀ ++ Δ₁)) :
    (pairIndex Δ Δ₀ Δ₁ τ).2 =
      ((Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1.split (Γ := Δ) (Δ := Δ₀)).1.append
        (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).2 := rfl

theorem pairIndex_injective (Δ Δ₀ Δ₁ : Context) :
    Function.Injective (pairIndex Δ Δ₀ Δ₁) := by
  intro τ τ' h
  have hp : (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1
      = (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ').1 := by
    rw [← pairIndex_fst τ, ← pairIndex_fst τ']
    exact congrArg Prod.fst h
  have hq : ((Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1.split (Γ := Δ) (Δ := Δ₀)).1.append
        (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).2
      = ((Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ').1.split (Γ := Δ) (Δ := Δ₀)).1.append
        (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ').2 := by
    rw [← pairIndex_snd τ, ← pairIndex_snd τ']
    exact congrArg Prod.snd h
  have hq' : ((Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1.split (Γ := Δ) (Δ := Δ₀)).1.append
        (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).2
      = ((Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1.split (Γ := Δ) (Δ := Δ₀)).1.append
        (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ').2 := by
    rw [hq, ← hp]
  have ht2 : (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).2
      = (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ').2 :=
    Valuation.append_left_cancel hq'
  calc τ = (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1.append
        (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).2 :=
        Valuation.split_append_inv (Δ ++ Δ₀) Δ₁ τ
    _ = (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ').1.append
        (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ').2 := by rw [hp, ht2]
    _ = τ' := (Valuation.split_append_inv (Δ ++ Δ₀) Δ₁ τ').symm

theorem PureMatrix_pair_mul {Γ Δ Δ₀ Δ₁ : Context} {e₀ e₁ : Expression}
    {T₀ T₁ : DataType} (hΓ : Context.WellFormed Γ)
    (hΔ : Context.WellFormed (Δ ++ Δ₀ ++ Δ₁))
    (d₀ : PureDerivation Γ (Δ ++ Δ₀) e₀ T₀)
    (d₁ : PureDerivation Γ (Δ ++ Δ₁) e₁ T₁) (σ : Valuation Γ) :
    PureMatrix (.hasTypePurePair hΓ hΔ d₀ d₁) σ *
      Matrix.conjTranspose (PureMatrix (.hasTypePurePair hΓ hΔ d₀ d₁) σ)
      = ((PureMatrix d₀ σ * Matrix.conjTranspose (PureMatrix d₀ σ)) ⊗ₖ
          (PureMatrix d₁ σ * Matrix.conjTranspose (PureMatrix d₁ σ))).submatrix
        (pairIndex Δ Δ₀ Δ₁) (pairIndex Δ Δ₀ Δ₁) := by
  ext τ τ'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply]
  rw [Value.sum_product]
  simp only [PureMatrix, pureAmplitude.eq_5, Value.unpair]
  simp only [Valuation.pair_first_split hΔ τ, Valuation.pair_second_split hΔ τ,
    Valuation.pair_first_split hΔ τ', Valuation.pair_second_split hΔ τ']
  simp only [pairIndex]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x_1 _
  rw [star_mul]
  ring

theorem isKraus_purePair {Γ Δ Δ₀ Δ₁ : Context} {e₀ e₁ : Expression}
    {T₀ T₁ : DataType} (hΓ : Context.WellFormed Γ)
    (hΔ : Context.WellFormed (Δ ++ Δ₀ ++ Δ₁))
    (d₀ : PureDerivation Γ (Δ ++ Δ₀) e₀ T₀)
    (d₁ : PureDerivation Γ (Δ ++ Δ₁) e₁ T₁) (σ : Valuation Γ)
    (h0 : IsKraus (PureMatrix d₀ σ)) (h1 : IsKraus (PureMatrix d₁ σ)) :
    IsKraus (PureMatrix (.hasTypePurePair hΓ hΔ d₀ d₁) σ) := by
  unfold IsKraus
  rw [PureMatrix_pair_mul hΓ hΔ d₀ d₁ σ]
  exact kronecker_submatrix_le_one (pairIndex Δ Δ₀ Δ₁) (pairIndex_injective Δ Δ₀ Δ₁)
    (Matrix.posSemidef_self_mul_conjTranspose _)
    (Matrix.posSemidef_self_mul_conjTranspose _) h0 h1

/-! ## The pure application rule -/

theorem isKraus_pureApp {Γ Δ : Context} {e : Expression} {f : Program}
    {T T' : DataType} (df : ProgramDerivation f (T ⇝ T'))
    (de : PureDerivation Γ Δ e T) (σ : Valuation Γ)
    (hde : IsKraus (PureMatrix de σ)) (hdf : IsKraus (CoherentMatrix df)) :
    IsKraus (PureMatrix (.hasTypePureApp df de) σ) := by
  rw [pureMatrix_pureApp]
  exact isKraus_comp hde hdf

/-! ## Trace preservation for isometric coherent programs -/

/-- A kernel is trace-preserving when its partial trace over the output is the
identity. -/
def IsTP {Δ T : Type*} [Fintype Δ] [DecidableEq Δ] [Fintype T]
    (K : Matrix (Δ × T) (Δ × T) ℂ) : Prop :=
  partialTraceT K = 1

theorem isTNI_of_isTP {Δ T : Type*} [Fintype Δ] [DecidableEq Δ] [Fintype T]
    {K : Matrix (Δ × T) (Δ × T) ℂ} (h : IsTP K) : IsTNI K := by
  unfold IsTP at h
  unfold IsTNI
  rw [h]

/-- A channel induced by an isometry is trace-preserving (and hence CPTP). -/
theorem isTP_channel_hasTypeChannel {f : Program} {T T' : DataType}
    (df : ProgramDerivation f (T ⇝ T'))
    (hf : CoherentMatrix df * Matrix.conjTranspose (CoherentMatrix df) = 1) :
    IsTP (ChannelKernel (.hasTypeChannel df)) := by
  unfold IsTP
  rw [ChannelKernel_hasTypeChannel, partialTraceT_rankOneKernel]
  exact hf

theorem isTNI_channel_hasTypeChannel_of_isometry {f : Program} {T T' : DataType}
    (df : ProgramDerivation f (T ⇝ T'))
    (hf : CoherentMatrix df * Matrix.conjTranspose (CoherentMatrix df) = 1) :
    IsTNI (ChannelKernel (.hasTypeChannel df)) :=
  isTNI_of_isTP (isTP_channel_hasTypeChannel df hf)

/-! ## The `try` rule (trace non-increase) -/

/-- Splitting a valuation is a bijection. -/
noncomputable def Valuation.splitEquiv (Γ Δ : Context) :
    Valuation (Γ ++ Δ) ≃ Valuation Γ × Valuation Δ where
  toFun := Valuation.split
  invFun p := p.1.append p.2
  left_inv τ := (Valuation.split_append_inv Γ Δ τ).symm
  right_inv p := by obtain ⟨σ, ρ⟩ := p; exact Valuation.split_append σ ρ

theorem le_one_submatrix_equiv {β Δ : Type*} [Fintype β] [Fintype Δ]
    [DecidableEq β] [DecidableEq Δ] (e : β ≃ Δ) {M : Matrix Δ Δ ℂ} (h : M ≤ 1) :
    M.submatrix e e ≤ 1 := by
  rw [Matrix.le_iff] at h ⊢
  have hsub := h.submatrix e
  have heq : (1 - M).submatrix e e = 1 - M.submatrix e e := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have heij : e i ≠ e j := fun hh => hij (e.injective hh)
      simp [hij, heij]
  rw [← heq]
  exact hsub

/-- The partial trace of the `try` kernel is `I − (I−F₀)⊗(I−F₁)`. -/
theorem partialTraceT_try {Δ₀ Δ₁ : Context} {e₀ e₁ : Expression} {T : DataType}
    (hΔ : Context.WellFormed (Δ₀ ++ Δ₁))
    (d₀ : MixedDerivation Δ₀ e₀ T) (d₁ : MixedDerivation Δ₁ e₁ T) :
    partialTraceT (MixedKernel (.hasTypeTry hΔ d₀ d₁))
      = 1 - ((1 - partialTraceT (MixedKernel d₀)) ⊗ₖ
              (1 - partialTraceT (MixedKernel d₁))).submatrix
            (Valuation.split (Γ := Δ₀) (Δ := Δ₁)) (Valuation.split (Γ := Δ₀) (Δ := Δ₁)) := by
  ext τ τ'
  simp only [partialTraceT, MixedKernel, Matrix.sub_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [mixedAmplitude.eq_4]
  simp only [Value.sum_enum]
  have hδ : (if τ = τ' then (1:ℂ) else 0)
      = (if τ.split.1 = τ'.split.1 then 1 else 0) *
        (if τ.split.2 = τ'.split.2 then 1 else 0) := by
    by_cases h : τ = τ'
    · subst h; simp
    · rw [ite_eq_right h]
      by_cases h1 : τ.split.1 = τ'.split.1
      · by_cases h2 : τ.split.2 = τ'.split.2
        · rw [ite_eq_left h1, ite_eq_left h2]
          exfalso; apply h
          have hsplit : τ.split = τ'.split := Prod.ext h1 h2
          exact (Valuation.splitEquiv Δ₀ Δ₁).injective hsplit
        · rw [ite_eq_right h2]; ring
      · rw [ite_eq_right h1]; ring
  rw [hδ]
  rw [Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem isTNI_mixedTry {Δ₀ Δ₁ : Context} {e₀ e₁ : Expression} {T : DataType}
    (hΔ : Context.WellFormed (Δ₀ ++ Δ₁))
    (d₀ : MixedDerivation Δ₀ e₀ T) (d₁ : MixedDerivation Δ₁ e₁ T)
    (h0 : IsTNI (MixedKernel d₀)) (h1 : IsTNI (MixedKernel d₁)) :
    IsTNI (MixedKernel (.hasTypeTry hΔ d₀ d₁)) := by
  unfold IsTNI
  rw [partialTraceT_try hΔ d₀ d₁, Matrix.le_iff]
  have hF0 : (1 - partialTraceT (MixedKernel d₀)).PosSemidef := Matrix.le_iff.mp h0
  have hF1 : (1 - partialTraceT (MixedKernel d₁)).PosSemidef := Matrix.le_iff.mp h1
  simp only [sub_sub_cancel]
  exact (Matrix.PosSemidef.kronecker hF0 hF1).submatrix _

/-! ## The mixed `pair` rule (trace non-increase) -/

theorem partialTraceT_mixedPair {Δ Δ₀ Δ₁ : Context} {e₀ e₁ : Expression}
    {T₀ T₁ : DataType} (hΔ : Context.WellFormed (Δ ++ Δ₀ ++ Δ₁))
    (d₀ : MixedDerivation (Δ ++ Δ₀) e₀ T₀)
    (d₁ : MixedDerivation (Δ ++ Δ₁) e₁ T₁) :
    partialTraceT (MixedKernel (.hasMixedTypePair hΔ d₀ d₁))
      = (partialTraceT (MixedKernel d₀) ⊗ₖ partialTraceT (MixedKernel d₁)).submatrix
          (pairIndex Δ Δ₀ Δ₁) (pairIndex Δ Δ₀ Δ₁) := by
  ext τ τ'
  simp only [partialTraceT, MixedKernel, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [Value.sum_product]
  simp only [mixedAmplitude.eq_3, Value.unpair]
  simp only [Valuation.pair_first_split hΔ τ, Valuation.pair_second_split hΔ τ,
    Valuation.pair_first_split hΔ τ', Valuation.pair_second_split hΔ τ']
  simp only [pairIndex]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.mul_sum]

/-- Trace non-increase for the pair rule.  The two positivity hypotheses are
the Choi-positivity of the two subderivations; in the completed induction they
are supplied by the corresponding `IsCP` results. -/
theorem isTNI_mixedPair {Δ Δ₀ Δ₁ : Context} {e₀ e₁ : Expression}
    {T₀ T₁ : DataType} (hΔ : Context.WellFormed (Δ ++ Δ₀ ++ Δ₁))
    (d₀ : MixedDerivation (Δ ++ Δ₀) e₀ T₀)
    (d₁ : MixedDerivation (Δ ++ Δ₁) e₁ T₁)
    (h0 : IsTNI (MixedKernel d₀)) (h1 : IsTNI (MixedKernel d₁))
    (hpsd0 : (partialTraceT (MixedKernel d₀)).PosSemidef)
    (hpsd1 : (partialTraceT (MixedKernel d₁)).PosSemidef) :
    IsTNI (MixedKernel (.hasMixedTypePair hΔ d₀ d₁)) := by
  unfold IsTNI at h0 h1 ⊢
  rw [partialTraceT_mixedPair hΔ d₀ d₁]
  exact kronecker_submatrix_le_one (pairIndex Δ Δ₀ Δ₁) (pairIndex_injective Δ Δ₀ Δ₁)
    hpsd0 hpsd1 h0 h1

/-! ## Sums of CP kernels and the partial trace -/

/-- Swap the outer block of a three-fold sum. -/
theorem sum_swap_three {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]
    (f : ι → κ → σ → ℂ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  calc (∑ i, ∑ j, ∑ k, f i j k)
      = ∑ i, ∑ k, ∑ j, f i j k := by
        apply Finset.sum_congr rfl; intro i _
        exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, f i j k := Finset.sum_comm

theorem applyKernel_sum {Δ T ι : Type*} [Fintype Δ] [Fintype T] [Fintype ι]
    (K : ι → Matrix (Δ × T) (Δ × T) ℂ)
    {α : Type} [Fintype α] (X : Matrix (α × Δ) (α × Δ) ℂ) :
    applyKernel (∑ i, K i) X = ∑ i, applyKernel (K i) X := by
  ext x y
  obtain ⟨a, c⟩ := x
  obtain ⟨a', c'⟩ := y
  simp only [applyKernel, Matrix.sum_apply, Finset.sum_mul]
  rw [sum_swap_three]

theorem IsCP.add {Δ T : Type*} [Fintype Δ] [Fintype T] [DecidableEq Δ] [DecidableEq T]
    {K L : Matrix (Δ × T) (Δ × T) ℂ} (hK : IsCP K) (hL : IsCP L) :
    IsCP (K + L) := by
  intro α _ _ X hX
  rw [applyKernel_add]
  exact (hK α X hX).add (hL α X hX)

theorem IsCP.sum {Δ T ι : Type*} [Fintype Δ] [Fintype T] [Fintype ι]
    [DecidableEq Δ] [DecidableEq T] (K : ι → Matrix (Δ × T) (Δ × T) ℂ)
    (h : ∀ i, IsCP (K i)) : IsCP (∑ i, K i) := by
  intro α _ _ X hX
  rw [applyKernel_sum]
  exact Matrix.posSemidef_sum Finset.univ (fun i _ => h i α X hX)

/-- Every positive semidefinite kernel is a sum of rank-one kernels, via its
positive square root. -/
theorem posSemidef_eq_sum_rankOneKernel {Δ T : Type*} [Fintype Δ] [Fintype T]
    [DecidableEq Δ] [DecidableEq T] {K : Matrix (Δ × T) (Δ × T) ℂ}
    (hK : K.PosSemidef) :
    K = ∑ k : Δ × T, rankOneKernel (fun δ τ => (CFC.sqrt K) (δ, τ) k) := by
  have hK0 : (0 : Matrix (Δ × T) (Δ × T) ℂ) ≤ K := by
    rwa [Matrix.nonneg_iff_posSemidef]
  have hsq : CFC.sqrt K * CFC.sqrt K = K := by
    have h := CFC.sq_sqrt K hK0
    simpa [pow_two] using h
  have hpn : (0 : Matrix (Δ × T) (Δ × T) ℂ) ≤ CFC.sqrt K := CFC.sqrt_nonneg K
  have hHerm : (CFC.sqrt K).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp hpn).isHermitian
  ext p q
  obtain ⟨pd, pt⟩ := p
  obtain ⟨qd, qt⟩ := q
  conv_lhs => rw [← hsq]
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply, rankOneKernel]
  apply Finset.sum_congr rfl
  intro k _
  have hh : CFC.sqrt K k (qd, qt) = star (CFC.sqrt K (qd, qt) k) := by
    have h := hHerm
    simp only [Matrix.IsHermitian] at h
    exact (congrFun (congrFun h k) (qd, qt)).symm
  rw [hh]

/-- A positive semidefinite kernel is completely positive. -/
theorem isCP_of_posSemidef {Δ T : Type*} [Fintype Δ] [Fintype T]
    [DecidableEq Δ] [DecidableEq T] {K : Matrix (Δ × T) (Δ × T) ℂ}
    (hK : K.PosSemidef) : IsCP K := by
  rw [posSemidef_eq_sum_rankOneKernel hK]
  exact IsCP.sum _ (fun k => isCP_rankOneKernel _)

/-- The row used to expose one slice of the partial trace. -/
noncomputable def ptM {Δ₀ Δ₁ : Type*} [DecidableEq Δ₀] [DecidableEq Δ₁]
    (k : Δ₁) : Matrix (Δ₀ × Δ₁) Δ₀ ℂ :=
  fun (δ₀, δ₁) τ₀ => if τ₀ = δ₀ ∧ δ₁ = k then 1 else 0

/-- Kernel of the partial trace over the second factor. -/
noncomputable def partialTraceKernel {Δ₀ Δ₁ : Type*} [DecidableEq Δ₀] [DecidableEq Δ₁] :
    Matrix ((Δ₀ × Δ₁) × Δ₀) ((Δ₀ × Δ₁) × Δ₀) ℂ :=
  fun ((δ₀, δ₁), τ₀) ((δ₀', δ₁'), τ₀') =>
    if τ₀ = δ₀ then (if τ₀' = δ₀' then (if δ₁ = δ₁' then 1 else 0) else 0) else 0

theorem partialTraceKernel_eq_sum {Δ₀ Δ₁ : Type*} [Fintype Δ₀] [Fintype Δ₁]
    [DecidableEq Δ₀] [DecidableEq Δ₁] :
    partialTraceKernel (Δ₀ := Δ₀) (Δ₁ := Δ₁)
      = ∑ k : Δ₁, rankOneKernel (ptM (Δ₀ := Δ₀) (Δ₁ := Δ₁) k) := by
  ext x y
  obtain ⟨⟨δ₀, δ₁⟩, τ₀⟩ := x
  obtain ⟨⟨δ₀', δ₁'⟩, τ₀'⟩ := y
  simp only [partialTraceKernel, rankOneKernel, ptM, Matrix.sum_apply]
  by_cases h0 : τ₀ = δ₀ <;> by_cases h0' : τ₀' = δ₀' <;> by_cases h1 : δ₁ = δ₁' <;>
    simp_all [Finset.sum_ite_eq', Finset.mem_univ]

/-- The partial trace over one factor is completely positive. -/
theorem isCP_partialTraceKernel {Δ₀ Δ₁ : Type*} [Fintype Δ₀] [Fintype Δ₁]
    [DecidableEq Δ₀] [DecidableEq Δ₁] :
    IsCP (partialTraceKernel (Δ₀ := Δ₀) (Δ₁ := Δ₁)) := by
  rw [partialTraceKernel_eq_sum]
  exact IsCP.sum _ (fun k => isCP_rankOneKernel _)

/-! ## The channel abstraction rule (complete positivity) -/

/-- The ancilla kernel attached to a pure expression in the channel abstraction
rule. -/
noncomputable def channelAbsJ {Δ Δ₀ : Context} {e : Expression} {T : DataType}
    (dp : PureDerivation [] (Δ ++ Δ₀) e T) :
    Matrix (Value T × Valuation Δ) (Value T × Valuation Δ) ℂ :=
  fun (v, τ) (v', τ') => ∑ τ₀ : Valuation Δ₀,
    star (pureAmplitude dp .nil (τ.append τ₀) v) *
      pureAmplitude dp .nil (τ'.append τ₀) v'

noncomputable def channelAbsM {Δ Δ₀ : Context} {e : Expression} {T : DataType}
    (dp : PureDerivation [] (Δ ++ Δ₀) e T) (τ₀ : Valuation Δ₀) :
    Matrix (Value T) (Valuation Δ) ℂ :=
  fun v τ => star (pureAmplitude dp .nil (τ.append τ₀) v)

theorem channelAbsJ_eq_sum {Δ Δ₀ : Context} {e : Expression} {T : DataType}
    (dp : PureDerivation [] (Δ ++ Δ₀) e T) :
    channelAbsJ dp = ∑ τ₀ : Valuation Δ₀, rankOneKernel (channelAbsM dp τ₀) := by
  ext x y
  obtain ⟨v, τ⟩ := x
  obtain ⟨v', τ'⟩ := y
  simp only [channelAbsJ, channelAbsM, rankOneKernel, Matrix.sum_apply, star_star]

theorem isCP_channelAbsJ {Δ Δ₀ : Context} {e : Expression} {T : DataType}
    (dp : PureDerivation [] (Δ ++ Δ₀) e T) :
    IsCP (channelAbsJ dp) := by
  rw [channelAbsJ_eq_sum]
  exact IsCP.sum _ (fun τ₀ => isCP_rankOneKernel _)

theorem ChannelKernel_hasChannelTypeAbs {Δ Δ₀ : Context} {e e' : Expression}
    {T T' : DataType} (dp : PureDerivation [] (Δ ++ Δ₀) e T)
    (dm : MixedDerivation Δ e' T') :
    ChannelKernel (.hasChannelTypeAbs dp dm)
      = applyKernel (MixedKernel dm) (channelAbsJ dp) := by
  ext x y
  obtain ⟨v, w⟩ := x
  obtain ⟨v', w'⟩ := y
  simp only [ChannelKernel, applyKernel, MixedKernel, channelAbsJ, programAmplitude.eq_7]
  simp only [Valuation.sum_enum]

theorem isCP_channel_hasChannelTypeAbs {Δ Δ₀ : Context} {e e' : Expression}
    {T T' : DataType} (dp : PureDerivation [] (Δ ++ Δ₀) e T)
    (dm : MixedDerivation Δ e' T') (hdm : IsCP (MixedKernel dm)) :
    IsCP (ChannelKernel (.hasChannelTypeAbs dp dm)) := by
  rw [ChannelKernel_hasChannelTypeAbs]
  exact isCP_applyKernel hdm (isCP_channelAbsJ dp)

/-! ## Tensor products of CP kernels -/

/-- The tensor product of two kernels. -/
noncomputable def tensorKernel {Δ0 T0 Δ1 T1 : Type*}
    (K0 : Matrix (Δ0 × T0) (Δ0 × T0) ℂ) (K1 : Matrix (Δ1 × T1) (Δ1 × T1) ℂ) :
    Matrix ((Δ0 × Δ1) × (T0 × T1)) ((Δ0 × Δ1) × (T0 × T1)) ℂ :=
  fun ((δ0, δ1), (τ0, τ1)) ((δ0', δ1'), (τ0', τ1')) =>
    K0 (δ0, τ0) (δ0', τ0') * K1 (δ1, τ1) (δ1', τ1')

/-- Complete positivity is closed under tensor products. -/
theorem isCP_tensorKernel {Δ0 T0 Δ1 T1 : Type}
    [Fintype Δ0] [Fintype T0] [Fintype Δ1] [Fintype T1]
    [DecidableEq Δ0] [DecidableEq T0] [DecidableEq Δ1] [DecidableEq T1]
    {K0 : Matrix (Δ0 × T0) (Δ0 × T0) ℂ}
    {K1 : Matrix (Δ1 × T1) (Δ1 × T1) ℂ} (h0 : IsCP K0) (h1 : IsCP K1) :
    IsCP (tensorKernel K0 K1) := by
  intro α _ _ X hX
  let e1 : ((α × Δ0) × Δ1) ≃ (α × (Δ0 × Δ1)) :=
    { toFun := fun p => (p.1.1, (p.1.2, p.2))
      invFun := fun p => ((p.1, p.2.1), p.2.2)
      left_inv := by rintro ⟨⟨a, δ0⟩, δ1⟩; rfl
      right_inv := by rintro ⟨a, δ0, δ1⟩; rfl }
  let X1 : Matrix ((α × Δ0) × Δ1) ((α × Δ0) × Δ1) ℂ := X.submatrix e1 e1
  have hX1 : X1.PosSemidef := by
    change (X.submatrix e1 e1).PosSemidef
    exact (Matrix.posSemidef_submatrix_equiv e1).mpr hX
  have hY : (applyKernel K1 X1).PosSemidef := h1 (α × Δ0) X1 hX1
  let e2 : ((α × T1) × Δ0) ≃ ((α × Δ0) × T1) :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := by rintro ⟨⟨a, τ1⟩, δ0⟩; rfl
      right_inv := by rintro ⟨⟨a, δ0⟩, τ1⟩; rfl }
  let Y0 : Matrix ((α × T1) × Δ0) ((α × T1) × Δ0) ℂ :=
    (applyKernel K1 X1).submatrix e2 e2
  have hY0 : Y0.PosSemidef := by
    change ((applyKernel K1 X1).submatrix e2 e2).PosSemidef
    exact (Matrix.posSemidef_submatrix_equiv e2).mpr hY
  have hZ : (applyKernel K0 Y0).PosSemidef := h0 (α × T1) Y0 hY0
  let e3 : ((α × T1) × T0) ≃ (α × (T0 × T1)) :=
    { toFun := fun p => (p.1.1, (p.2, p.1.2))
      invFun := fun p => ((p.1, p.2.2), p.2.1)
      left_inv := by rintro ⟨⟨a, τ1⟩, τ0⟩; rfl
      right_inv := by rintro ⟨a, τ0, τ1⟩; rfl }
  have hEq : (applyKernel (tensorKernel K0 K1) X).submatrix e3 e3
      = applyKernel K0 Y0 := by
    ext x y
    obtain ⟨⟨a, τ1⟩, τ0⟩ := x
    obtain ⟨⟨a', τ1'⟩, τ0'⟩ := y
    simp only [Matrix.submatrix_apply, applyKernel, tensorKernel, X1, Y0, e1, e2, e3,
      Equiv.coe_fn_mk]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
    rw [show (∑ x : Δ0, ∑ x1 : Δ1, ∑ x2 : Δ0, ∑ x3 : Δ1,
          K0 (x, τ0) (x2, τ0') * K1 (x1, τ1) (x3, τ1') * X (a, x, x1) (a', x2, x3))
        = ∑ x : Δ0, ∑ x2 : Δ0, ∑ x1 : Δ1, ∑ x3 : Δ1,
          K0 (x, τ0) (x2, τ0') * K1 (x1, τ1) (x3, τ1') * X (a, x, x1) (a', x2, x3) from by
      apply Finset.sum_congr rfl; intro x _
      exact Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro b' _
    apply Finset.sum_congr rfl; intro b1 _
    apply Finset.sum_congr rfl; intro b1' _
    ring
  rw [← Matrix.posSemidef_submatrix_equiv e3]
  rw [hEq]
  exact hZ

/-! ## Weighted partial trace positivity -/

/-- If `C` is positive semidefinite, then the weighted partial trace
`X ↦ (a,a') ↦ ∑ δ δ', C δ δ' X (a,δ) (a',δ')` preserves positive
semidefiniteness.  This is the failure term of the `try` rule. -/
theorem posSemidef_weightedTrace {Δ α : Type} [Fintype Δ] [Fintype α]
    [DecidableEq Δ] [DecidableEq α] {C : Matrix Δ Δ ℂ} (hC : C.PosSemidef)
    {X : Matrix (α × Δ) (α × Δ) ℂ} (hX : X.PosSemidef) :
    Matrix.PosSemidef (fun a a' => ∑ δ, ∑ δ', C δ δ' * X (a, δ) (a', δ')) := by
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC.nonneg
  rw [hL]
  let Wm : Δ → Matrix (α × Δ) α ℂ := fun m (a, δ) a' => if a = a' then L m δ else 0
  have hY : (fun a a' => ∑ δ, ∑ δ', (star L * L) δ δ' * X (a, δ) (a', δ'))
      = ∑ m, Matrix.conjTranspose (Wm m) * X * Wm m := by
    ext a a'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [Wm]
    simp only [Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq', Finset.mem_univ, apply_ite (starRingEnd ℂ)]
    simp only [Finset.sum_mul]
    rw [sum_swap_three (f := fun δ δ' j => (starRingEnd ℂ) (L j δ) * L j δ' * X (a, δ) (a', δ'))]
    rw [show (∑ j : Δ, ∑ δ : Δ, ∑ δ' : Δ, (starRingEnd ℂ) (L j δ) * L j δ' * X (a, δ) (a', δ'))
        = ∑ j : Δ, ∑ δ' : Δ, ∑ δ : Δ, (starRingEnd ℂ) (L j δ) * L j δ' * X (a, δ) (a', δ') from by
      apply Finset.sum_congr rfl; intro j _
      exact Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro x_1 _
    apply Finset.sum_congr rfl; intro x_2 _
    ring
  rw [hY]
  simpa using Matrix.posSemidef_sum _
    (fun m _ => Matrix.PosSemidef.mul_mul_conjTranspose_same hX (Matrix.conjTranspose (Wm m)))

/-- The partial trace of a positive semidefinite kernel is positive semidefinite. -/
theorem partialTraceT_posSemidef {Δ T : Type} [Fintype Δ] [Fintype T]
    [DecidableEq Δ] [DecidableEq T] {K : Matrix (Δ × T) (Δ × T) ℂ}
    (hK : K.PosSemidef) : (partialTraceT K).PosSemidef := by
  have h := posSemidef_weightedTrace (Δ := T) (α := Δ) (C := (1 : Matrix T T ℂ))
    Matrix.PosSemidef.one (X := K) hK
  rw [show partialTraceT K
      = (fun a a' => ∑ δ : T, ∑ δ' : T, (1 : Matrix T T ℂ) δ δ' * K (a, δ) (a', δ')) from by
    funext a a'
    simp only [partialTraceT]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_eq_single d]
    · simp [Matrix.one_apply]
    · intro d' _ hd'
      simp [Matrix.one_apply, Ne.symm hd']
    · intro hh; exact absurd (Finset.mem_univ d) hh]
  exact h

/-! ## The `try` decomposition -/

namespace Valuation

theorem sum_append {Δ0 Δ1 : Context} {M : Type*} [AddCommMonoid M]
    (f : Valuation (Δ0 ++ Δ1) → M) :
    (∑ τ, f τ) = ∑ (τ0 : Valuation Δ0), ∑ (τ1 : Valuation Δ1), f (τ0.append τ1) := by
  rw [Fintype.sum_equiv (Valuation.splitEquiv Δ0 Δ1) f (fun p => f (p.1.append p.2))]
  · rw [Fintype.sum_prod_type]
  · intro τ
    exact congrArg f (Valuation.split_append_inv Δ0 Δ1 τ)

end Valuation

/-- The complement `I - F₀` appearing in the `try` rule. -/
noncomputable def tryC {Δ0 : Context} {e0 : Expression} {T : DataType}
    (d0 : MixedDerivation Δ0 e0 T) : Matrix (Valuation Δ0) (Valuation Δ0) ℂ :=
  1 - partialTraceT (MixedKernel d0)

/-- The success input of the `try` rule. -/
noncomputable def tryY {α : Type} [Fintype α] {Δ0 Δ1 : Context}
    (X : Matrix (α × Valuation (Δ0 ++ Δ1)) (α × Valuation (Δ0 ++ Δ1)) ℂ) :
    Matrix (α × Valuation Δ0) (α × Valuation Δ0) ℂ :=
  fun (a, τ0) (a', τ0') => ∑ τ1 : Valuation Δ1, X (a, τ0.append τ1) (a', τ0'.append τ1)

/-- The failure input of the `try` rule. -/
noncomputable def tryZ {α : Type} [Fintype α] {Δ0 Δ1 : Context}
    {e0 : Expression} {T : DataType} (d0 : MixedDerivation Δ0 e0 T)
    (X : Matrix (α × Valuation (Δ0 ++ Δ1)) (α × Valuation (Δ0 ++ Δ1)) ℂ) :
    Matrix (α × Valuation Δ1) (α × Valuation Δ1) ℂ :=
  fun (a, τ1) (a', τ1') => ∑ τ0 : Valuation Δ0, ∑ τ0' : Valuation Δ0,
    tryC d0 τ0 τ0' * X (a, τ0.append τ1) (a', τ0'.append τ1')

/-- Operational decomposition of the `try` rule into its success and failure
parts. -/
theorem applyKernel_try_decomp {Δ0 Δ1 : Context} {e0 e1 : Expression} {T : DataType}
    (hΔ : Context.WellFormed (Δ0 ++ Δ1))
    (d0 : MixedDerivation Δ0 e0 T) (d1 : MixedDerivation Δ1 e1 T)
    {α : Type} [Fintype α] [DecidableEq α]
    (X : Matrix (α × Valuation (Δ0 ++ Δ1)) (α × Valuation (Δ0 ++ Δ1)) ℂ) :
    applyKernel (MixedKernel (.hasTypeTry hΔ d0 d1)) X
      = applyKernel (MixedKernel d0) (tryY X) + applyKernel (MixedKernel d1) (tryZ d0 X) := by
  ext x y
  obtain ⟨a, v⟩ := x
  obtain ⟨a', v'⟩ := y
  simp only [applyKernel, MixedKernel]
  rw [Valuation.sum_append (f := fun τ => ∑ τ', mixedAmplitude (MixedDerivation.hasTypeTry hΔ d0 d1) τ τ' v v' * X (a, τ) (a', τ'))]
  simp_rw [Valuation.sum_append]
  simp only [mixedAmplitude.eq_4, Valuation.split_append]
  simp only [Value.sum_enum]
  simp only [applyKernel, tryY, tryZ, tryC, Matrix.add_apply]
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · have hcol : ∀ (x : Valuation Δ0) (x1 : Valuation Δ1) (x2 : Valuation Δ0),
        (∑ x3 : Valuation Δ1, (if x1 = x3 then (1:ℂ) else 0) *
          mixedAmplitude d0 x x2 v v' * X (a, x.append x1) (a', x2.append x3))
        = mixedAmplitude d0 x x2 v v' * X (a, x.append x1) (a', x2.append x1) := by
      intro x x1 x2
      rw [Finset.sum_eq_single x1]
      · rw [ite_eq_left rfl, one_mul]
      · intro x3 _ hx3
        simp [Ne.symm hx3]
      · intro h; exact absurd (Finset.mem_univ x1) h
    simp_rw [hcol]
    rw [show (∑ x : Valuation Δ0, ∑ x1 : Valuation Δ1, ∑ x2 : Valuation Δ0,
          mixedAmplitude d0 x x2 v v' * X (a, x.append x1) (a', x2.append x1))
        = ∑ x : Valuation Δ0, ∑ x2 : Valuation Δ0, ∑ x1 : Valuation Δ1,
          mixedAmplitude d0 x x2 v v' * X (a, x.append x1) (a', x2.append x1) from by
      apply Finset.sum_congr rfl; intro x _
      exact Finset.sum_comm]
    simp only [Finset.mul_sum]
  · have hC : ∀ (x : Valuation Δ0) (x2 : Valuation Δ0),
        ((if x = x2 then (1:ℂ) else 0) - ∑ w, mixedAmplitude d0 x x2 w w)
        = (1 - partialTraceT (MixedKernel d0)) x x2 := by
      intro x x2
      simp only [Matrix.sub_apply, Matrix.one_apply, partialTraceT, MixedKernel]
    simp_rw [hC]
    rw [show (∑ x : Valuation Δ0, ∑ x1 : Valuation Δ1, ∑ x2 : Valuation Δ0, ∑ x3 : Valuation Δ1,
          (1 - partialTraceT (MixedKernel d0)) x x2 * mixedAmplitude d1 x1 x3 v v' *
            X (a, x.append x1) (a', x2.append x3))
        = ∑ x1 : Valuation Δ1, ∑ x3 : Valuation Δ1, ∑ x : Valuation Δ0, ∑ x2 : Valuation Δ0,
          (1 - partialTraceT (MixedKernel d0)) x x2 * mixedAmplitude d1 x1 x3 v v' *
            X (a, x.append x1) (a', x2.append x3) from by
      calc (∑ x : Valuation Δ0, ∑ x1 : Valuation Δ1, ∑ x2 : Valuation Δ0, ∑ x3 : Valuation Δ1,
            (1 - partialTraceT (MixedKernel d0)) x x2 * mixedAmplitude d1 x1 x3 v v' *
              X (a, x.append x1) (a', x2.append x3))
          = ∑ x : Valuation Δ0, ∑ x1 : Valuation Δ1, ∑ x3 : Valuation Δ1, ∑ x2 : Valuation Δ0,
              (1 - partialTraceT (MixedKernel d0)) x x2 * mixedAmplitude d1 x1 x3 v v' *
                X (a, x.append x1) (a', x2.append x3) := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro x1 _
            exact Finset.sum_comm
        _ = ∑ x1 : Valuation Δ1, ∑ x : Valuation Δ0, ∑ x3 : Valuation Δ1, ∑ x2 : Valuation Δ0,
              (1 - partialTraceT (MixedKernel d0)) x x2 * mixedAmplitude d1 x1 x3 v v' *
                X (a, x.append x1) (a', x2.append x3) := by
            rw [Finset.sum_comm]
        _ = ∑ x1 : Valuation Δ1, ∑ x3 : Valuation Δ1, ∑ x : Valuation Δ0, ∑ x2 : Valuation Δ0,
              (1 - partialTraceT (MixedKernel d0)) x x2 * mixedAmplitude d1 x1 x3 v v' *
                X (a, x.append x1) (a', x2.append x3) := by
            apply Finset.sum_congr rfl; intro x1 _
            rw [Finset.sum_comm]]
    simp only [MixedKernel, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x1 _
    apply Finset.sum_congr rfl; intro x3 _
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro x2 _
    ring

/-! ## The `try` rule (complete positivity) -/

section TryCP
variable {α : Type} [Fintype α] [DecidableEq α] {Δ0 Δ1 : Context}

theorem tryY_psd {X : Matrix (α × Valuation (Δ0 ++ Δ1)) (α × Valuation (Δ0 ++ Δ1)) ℂ}
    (hX : X.PosSemidef) : Matrix.PosSemidef (tryY X) := by
  let eY : ((α × Valuation Δ0) × Valuation Δ1) ≃ (α × Valuation (Δ0 ++ Δ1)) :=
    { toFun := fun p => (p.1.1, p.1.2.append p.2)
      invFun := fun q => ((q.1, q.2.split.1), q.2.split.2)
      left_inv := by
        rintro ⟨⟨a, τ0⟩, τ1⟩
        show ((a, (τ0.append τ1).split.1), (τ0.append τ1).split.2) = ((a, τ0), τ1)
        rw [Valuation.split_append]
      right_inv := by
        rintro ⟨a, τ⟩
        show (a, τ.split.1.append τ.split.2) = (a, τ)
        exact congrArg (fun x => (a, x)) (Valuation.split_append_inv Δ0 Δ1 τ).symm }
  let X1 : Matrix ((α × Valuation Δ0) × Valuation Δ1)
      ((α × Valuation Δ0) × Valuation Δ1) ℂ := X.submatrix eY eY
  have hX1 : X1.PosSemidef := (Matrix.posSemidef_submatrix_equiv eY).mpr hX
  have h := posSemidef_weightedTrace (Δ := Valuation Δ1) (α := α × Valuation Δ0)
    (C := (1 : Matrix (Valuation Δ1) (Valuation Δ1) ℂ)) Matrix.PosSemidef.one hX1
  have heq : tryY X = (fun a a' => ∑ δ, ∑ δ', (1 : Matrix (Valuation Δ1) (Valuation Δ1) ℂ) δ δ'
      * X1 (a, δ) (a', δ')) := by
    ext a a'
    obtain ⟨a0, τ0⟩ := a
    obtain ⟨a0', τ0'⟩ := a'
    simp only [tryY, X1, eY, Matrix.submatrix_apply, Equiv.coe_fn_mk, Matrix.one_apply]
    rw [show (∑ δ : Valuation Δ1, ∑ δ' : Valuation Δ1,
          (if δ = δ' then (1:ℂ) else 0) * X (a0, τ0.append δ) (a0', τ0'.append δ'))
        = ∑ δ : Valuation Δ1, X (a0, τ0.append δ) (a0', τ0'.append δ) from by
      apply Finset.sum_congr rfl; intro δ _
      rw [Finset.sum_eq_single δ]
      · simp
      · intro δ' _ hδ; simp [Ne.symm hδ]
      · intro h; exact absurd (Finset.mem_univ δ) h]
  rw [heq]; exact h

theorem tryZ_psd {e0 : Expression} {T : DataType} {d0 : MixedDerivation Δ0 e0 T}
    {X : Matrix (α × Valuation (Δ0 ++ Δ1)) (α × Valuation (Δ0 ++ Δ1)) ℂ}
    (hC : (tryC d0).PosSemidef) (hX : X.PosSemidef) : Matrix.PosSemidef (tryZ d0 X) := by
  let eZ : ((α × Valuation Δ1) × Valuation Δ0) ≃ (α × Valuation (Δ0 ++ Δ1)) :=
    { toFun := fun p => (p.1.1, p.2.append p.1.2)
      invFun := fun q => ((q.1, q.2.split.2), q.2.split.1)
      left_inv := by
        rintro ⟨⟨a, τ1⟩, τ0⟩
        show ((a, (τ0.append τ1).split.2), (τ0.append τ1).split.1) = ((a, τ1), τ0)
        rw [Valuation.split_append]
      right_inv := by
        rintro ⟨a, τ⟩
        show (a, τ.split.1.append τ.split.2) = (a, τ)
        exact congrArg (fun x => (a, x)) (Valuation.split_append_inv Δ0 Δ1 τ).symm }
  let X2 : Matrix ((α × Valuation Δ1) × Valuation Δ0)
      ((α × Valuation Δ1) × Valuation Δ0) ℂ := X.submatrix eZ eZ
  have hX2 : X2.PosSemidef := (Matrix.posSemidef_submatrix_equiv eZ).mpr hX
  have h := posSemidef_weightedTrace (Δ := Valuation Δ0) (α := α × Valuation Δ1)
    (C := tryC d0) hC hX2
  have heq : tryZ d0 X = (fun a a' => ∑ δ, ∑ δ', (tryC d0) δ δ'
      * X2 (a, δ) (a', δ')) := by
    ext a a'
    obtain ⟨a1, τ1⟩ := a
    obtain ⟨a1', τ1'⟩ := a'
    simp only [tryZ, X2, eZ, Matrix.submatrix_apply, Equiv.coe_fn_mk]
  rw [heq]; exact h

theorem isCP_mixedTry {e0 e1 : Expression} {T : DataType}
    (hΔ : Context.WellFormed (Δ0 ++ Δ1))
    (d0 : MixedDerivation Δ0 e0 T) (d1 : MixedDerivation Δ1 e1 T)
    (h0 : IsCP (MixedKernel d0)) (h1 : IsCP (MixedKernel d1))
    (htni0 : IsTNI (MixedKernel d0)) :
    IsCP (MixedKernel (.hasTypeTry hΔ d0 d1)) := by
  intro α _ _ X hX
  rw [applyKernel_try_decomp hΔ d0 d1 X]
  apply Matrix.PosSemidef.add
  · exact h0 α (tryY X) (tryY_psd hX)
  · exact h1 α (tryZ d0 X) (tryZ_psd (Matrix.le_iff.mp htni0) hX)

end TryCP

/-! ## Partial trace of a composition -/

theorem partialTraceT_applyKernel {Δ T T' : Type} [Fintype Δ] [Fintype T] [Fintype T']
    [DecidableEq Δ] [DecidableEq T] [DecidableEq T']
    (K : Matrix (T × T') (T × T') ℂ) (L : Matrix (Δ × T) (Δ × T) ℂ) :
    partialTraceT (applyKernel K L)
      = fun τ τ' => ∑ w, ∑ w', partialTraceT K w w' * L (τ, w) (τ', w') := by
  ext τ τ'
  simp only [partialTraceT, applyKernel, Fintype.sum_prod_type]
  rw [show (∑ c, ∑ w, ∑ w', K (w, c) (w', c) * L (τ, w) (τ', w'))
      = ∑ w, ∑ w', ∑ c, K (w, c) (w', c) * L (τ, w) (τ', w') from by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.sum_comm]]
  apply Finset.sum_congr rfl; intro w _
  apply Finset.sum_congr rfl; intro w' _
  rw [Finset.sum_mul]

/-- Trace non-increase is preserved by composition (with Choi positivity of the
inner kernel). -/
theorem isTNI_applyKernel {Δ T T' : Type} [Fintype Δ] [Fintype T] [Fintype T']
    [DecidableEq Δ] [DecidableEq T] [DecidableEq T']
    (K : Matrix (T × T') (T × T') ℂ) (L : Matrix (Δ × T) (Δ × T) ℂ)
    (hK : IsTNI K) (hL : IsTNI L) (hLpsd : L.PosSemidef) :
    IsTNI (applyKernel K L) := by
  unfold IsTNI at hK hL ⊢
  rw [partialTraceT_applyKernel]
  set P : Matrix Δ Δ ℂ := fun τ τ' => ∑ w, ∑ w', partialTraceT K w w' * L (τ, w) (τ', w') with hP
  rw [Matrix.le_iff] at hK hL
  apply Matrix.le_iff.mpr
  let Q : Matrix T T ℂ := 1 - partialTraceT K
  have hQ : Q.PosSemidef := hK
  set R : Matrix Δ Δ ℂ := fun τ τ' => ∑ w, ∑ w', Q w w' * L (τ, w) (τ', w') with hR
  have h2 : R.PosSemidef := by
    rw [hR]
    exact posSemidef_weightedTrace hQ hLpsd
  have heq : (1 : Matrix Δ Δ ℂ) - P = (1 - partialTraceT L) + R := by
    ext τ τ'
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.sub_apply]
    change (if τ = τ' then (1:ℂ) else 0) - (∑ w, ∑ w', partialTraceT K w w' * L (τ, w) (τ', w'))
      = ((if τ = τ' then (1:ℂ) else 0) - (∑ w, L (τ, w) (τ', w))) +
        (∑ w, ∑ w', (1 - partialTraceT K) w w' * L (τ, w) (τ', w'))
    simp only [Matrix.sub_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib]
    have h1w : (∑ w : T, ∑ w' : T, (if w = w' then (1:ℂ) else 0) * L (τ, w) (τ', w'))
        = ∑ w : T, L (τ, w) (τ', w) := by
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_eq_single w]
      · simp
      · intro w' _ hw; simp [Ne.symm hw]
      · intro h; exact absurd (Finset.mem_univ w) h
    rw [h1w]
    ring
  rw [heq]
  exact hL.add h2

/-- The `app` rule is trace non-increasing (with Choi positivity of the
subderivation). -/
theorem isTNI_mixedApp {Δ : Context} {e : Expression} {T : DataType}
    {f : Program} {T' : DataType} (df : ProgramDerivation f (T ⇛ T'))
    (de : MixedDerivation Δ e T)
    (hdf : IsTNI (ChannelKernel df)) (hde : IsTNI (MixedKernel de))
    (hde_psd : (MixedKernel de).PosSemidef) :
    IsTNI (MixedKernel (.hasMixedTypeApp df de)) := by
  rw [MixedKernel_hasMixedTypeApp]
  exact isTNI_applyKernel _ _ hdf hde hde_psd

/-! ## The channel abstraction rule (trace non-increase) -/

theorem rankOneKernel_posSemidef {Δ T : Type*} [Fintype Δ] [Fintype T]
    (M : Matrix Δ T ℂ) : (rankOneKernel M).PosSemidef := by
  let A : Matrix (Δ × T) Unit ℂ := fun p _ => M p.1 p.2
  have hA : rankOneKernel M = A * Matrix.conjTranspose A := by
    ext p q
    simp only [rankOneKernel, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single ()]
    · simp [A]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hA]
  exact Matrix.posSemidef_self_mul_conjTranspose A

theorem channelAbsJ_posSemidef {Δ Δ₀ : Context} {e : Expression} {T : DataType}
    (dp : PureDerivation [] (Δ ++ Δ₀) e T) : (channelAbsJ dp).PosSemidef := by
  rw [channelAbsJ_eq_sum]
  exact Matrix.posSemidef_sum _ (fun τ₀ _ => rankOneKernel_posSemidef _)

theorem partialTraceT_channelAbsJ {Δ Δ₀ : Context} {e : Expression} {T : DataType}
    (dp : PureDerivation [] (Δ ++ Δ₀) e T) :
    partialTraceT (channelAbsJ dp)
      = Matrix.conjTranspose (PureMatrix dp .nil) * PureMatrix dp .nil := by
  ext τ τ'
  simp only [partialTraceT, channelAbsJ, PureMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]
  conv_rhs => rw [Valuation.sum_append]

theorem isTNI_channelAbsJ {Δ Δ₀ : Context} {e : Expression} {T : DataType}
    (dp : PureDerivation [] (Δ ++ Δ₀) e T) (hdp : IsKraus (PureMatrix dp .nil)) :
    IsTNI (channelAbsJ dp) := by
  unfold IsTNI
  rw [partialTraceT_channelAbsJ]
  simpa using adjoint_le_one (M := Matrix.conjTranspose (PureMatrix dp .nil))
    (by simpa [IsKraus] using hdp)

theorem isTNI_channel_hasChannelTypeAbs {Δ Δ₀ : Context} {e e' : Expression}
    {T T' : DataType} (dp : PureDerivation [] (Δ ++ Δ₀) e T)
    (dm : MixedDerivation Δ e' T')
    (hdp : IsKraus (PureMatrix dp .nil)) (hdm : IsTNI (MixedKernel dm)) :
    IsTNI (ChannelKernel (.hasChannelTypeAbs dp dm)) := by
  rw [ChannelKernel_hasChannelTypeAbs]
  exact isTNI_applyKernel _ _ hdm (isTNI_channelAbsJ dp hdp) (channelAbsJ_posSemidef dp)

/-! ## Choi positivity of the mixed channels -/

theorem MixedKernel_posSemidef_mix {Δ : Context} {e : Expression} {T : DataType}
    (hΔ : Context.WellFormed Δ) (dp : PureDerivation [] Δ e T) :
    (MixedKernel (.hasTypeMix hΔ dp)).PosSemidef := by
  rw [MixedKernel_hasTypeMix]
  exact rankOneKernel_posSemidef _

theorem ChannelKernel_posSemidef_hasTypeChannel {f : Program} {T T' : DataType}
    (df : ProgramDerivation f (T ⇝ T')) :
    (ChannelKernel (.hasTypeChannel df)).PosSemidef := by
  rw [ChannelKernel_hasTypeChannel]
  exact rankOneKernel_posSemidef _

theorem MixedKernel_posSemidef_app {Δ : Context} {e : Expression} {T : DataType}
    {f : Program} {T' : DataType} (df : ProgramDerivation f (T ⇛ T'))
    (de : MixedDerivation Δ e T)
    (hdf : IsCP (ChannelKernel df)) (hde : (MixedKernel de).PosSemidef) :
    (MixedKernel (.hasMixedTypeApp df de)).PosSemidef := by
  rw [MixedKernel_hasMixedTypeApp]
  exact hdf _ _ hde

theorem ChannelKernel_posSemidef_channelAbs {Δ Δ₀ : Context} {e e' : Expression}
    {T T' : DataType} (dp : PureDerivation [] (Δ ++ Δ₀) e T)
    (dm : MixedDerivation Δ e' T')
    (hdm : IsCP (MixedKernel dm)) :
    (ChannelKernel (.hasChannelTypeAbs dp dm)).PosSemidef := by
  rw [ChannelKernel_hasChannelTypeAbs]
  exact hdm _ _ (channelAbsJ_posSemidef dp)

theorem reindexKernel_posSemidef {β Δ T : Type*} [Fintype β] [Fintype Δ] [Fintype T]
    [DecidableEq β] [DecidableEq Δ] [DecidableEq T]
    (e : β ≃ Δ) {K : Matrix (Δ × T) (Δ × T) ℂ} (hK : K.PosSemidef) :
    (reindexKernel e K).PosSemidef := by
  have h : reindexKernel e K =
      K.submatrix (fun p : β × T => (e p.1, p.2)) (fun p => (e p.1, p.2)) := rfl
  rw [h]
  exact hK.submatrix _

theorem MixedKernel_posSemidef_perm {Δ Δ' : Context} {e : Expression} {T : DataType}
    (a : Context.WellFormed Δ') (d : MixedDerivation Δ e T) (hperm : List.Perm Δ Δ')
    (hd : (MixedKernel d).PosSemidef) :
    (MixedKernel (.hasMixedTypePerm a d hperm)).PosSemidef := by
  rw [MixedKernel_hasMixedTypePerm]
  exact reindexKernel_posSemidef _ hd

theorem tensorKernel_posSemidef {Δ0 T0 Δ1 T1 : Type*} [Fintype Δ0] [Fintype T0]
    [Fintype Δ1] [Fintype T1] [DecidableEq Δ0] [DecidableEq T0] [DecidableEq Δ1]
    [DecidableEq T1] {K0 : Matrix (Δ0 × T0) (Δ0 × T0) ℂ}
    {K1 : Matrix (Δ1 × T1) (Δ1 × T1) ℂ} (h0 : K0.PosSemidef) (h1 : K1.PosSemidef) :
    (tensorKernel K0 K1).PosSemidef := by
  let e : ((Δ0 × Δ1) × (T0 × T1)) ≃ ((Δ0 × T0) × (Δ1 × T1)) :=
    { toFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
      invFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
      left_inv := by rintro ⟨⟨a, b⟩, c, d⟩; rfl
      right_inv := by rintro ⟨⟨a, c⟩, b, d⟩; rfl }
  have h : tensorKernel K0 K1 = (K0 ⊗ₖ K1).submatrix e e := by
    ext p q
    simp only [tensorKernel, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, e,
      Equiv.coe_fn_mk]
  rw [h]
  exact (Matrix.PosSemidef.kronecker h0 h1).submatrix e

theorem MixedKernel_pair {Δ Δ₀ Δ₁ : Context} {e₀ e₁ : Expression} {T₀ T₁ : DataType}
    (hΔ : Context.WellFormed (Δ ++ Δ₀ ++ Δ₁))
    (d₀ : MixedDerivation (Δ ++ Δ₀) e₀ T₀)
    (d₁ : MixedDerivation (Δ ++ Δ₁) e₁ T₁) :
    MixedKernel (.hasMixedTypePair hΔ d₀ d₁) =
      (tensorKernel (MixedKernel d₀) (MixedKernel d₁)).submatrix
        (fun p : Valuation (Δ ++ Δ₀ ++ Δ₁) × Value (T₀ ⊗ T₁) =>
          (pairIndex Δ Δ₀ Δ₁ p.1, p.2.unpair))
        (fun p => (pairIndex Δ Δ₀ Δ₁ p.1, p.2.unpair)) := by
  ext x y
  obtain ⟨τ, v⟩ := x
  obtain ⟨τ', v'⟩ := y
  simp only [MixedKernel, Matrix.submatrix_apply, tensorKernel]
  rw [mixedAmplitude.eq_3]
  simp only [Value.unpair]
  simp only [Valuation.pair_first_split hΔ τ, Valuation.pair_second_split hΔ τ,
    Valuation.pair_first_split hΔ τ', Valuation.pair_second_split hΔ τ']
  simp only [pairIndex]

theorem MixedKernel_posSemidef_pair {Δ Δ₀ Δ₁ : Context} {e₀ e₁ : Expression}
    {T₀ T₁ : DataType} (hΔ : Context.WellFormed (Δ ++ Δ₀ ++ Δ₁))
    (d₀ : MixedDerivation (Δ ++ Δ₀) e₀ T₀)
    (d₁ : MixedDerivation (Δ ++ Δ₁) e₁ T₁)
    (h0 : (MixedKernel d₀).PosSemidef) (h1 : (MixedKernel d₁).PosSemidef) :
    (MixedKernel (.hasMixedTypePair hΔ d₀ d₁)).PosSemidef := by
  rw [MixedKernel_pair hΔ d₀ d₁]
  exact (tensorKernel_posSemidef h0 h1).submatrix _

theorem isCP_mixedPair {Δ Δ₀ Δ₁ : Context} {e₀ e₁ : Expression}
    {T₀ T₁ : DataType} (hΔ : Context.WellFormed (Δ ++ Δ₀ ++ Δ₁))
    (d₀ : MixedDerivation (Δ ++ Δ₀) e₀ T₀)
    (d₁ : MixedDerivation (Δ ++ Δ₁) e₁ T₁)
    (h0 : (MixedKernel d₀).PosSemidef) (h1 : (MixedKernel d₁).PosSemidef) :
    IsCP (MixedKernel (.hasMixedTypePair hΔ d₀ d₁)) :=
  isCP_of_posSemidef (MixedKernel_posSemidef_pair hΔ d₀ d₁ h0 h1)

/-! ### Choi positivity of `try` -/

noncomputable def idKernel (Δ : Type*) [DecidableEq Δ] : Matrix (Δ × Unit) (Δ × Unit) ℂ :=
  fun (δ, _) (δ', _) => if δ = δ' then 1 else 0

theorem idKernel_posSemidef (Δ : Type*) [Fintype Δ] [DecidableEq Δ] :
    (idKernel Δ).PosSemidef := by
  have h : idKernel Δ = (1 : Matrix (Δ × Unit) (Δ × Unit) ℂ) := by
    ext x y
    obtain ⟨δ, u⟩ := x
    obtain ⟨δ', u'⟩ := y
    cases u; cases u'
    simp [idKernel, Matrix.one_apply]
  rw [h]; exact Matrix.PosSemidef.one

noncomputable def diagKernel {Δ : Type*} (C : Matrix Δ Δ ℂ) : Matrix (Δ × Unit) (Δ × Unit) ℂ :=
  fun (δ, _) (δ', _) => C δ δ'

theorem diagKernel_posSemidef {Δ : Type*} [Fintype Δ] {C : Matrix Δ Δ ℂ} (hC : C.PosSemidef) :
    (diagKernel C).PosSemidef := by
  have h : diagKernel C = C.submatrix (fun p : Δ × Unit => p.1) (fun p => p.1) := by
    ext x y
    obtain ⟨δ, u⟩ := x
    obtain ⟨δ', u'⟩ := y
    cases u; cases u'
    simp [diagKernel, Matrix.submatrix_apply]
  rw [h]; exact hC.submatrix _

theorem MixedKernel_try {Δ0 Δ1 : Context} {e0 e1 : Expression} {T : DataType}
    (hΔ : Context.WellFormed (Δ0 ++ Δ1))
    (d0 : MixedDerivation Δ0 e0 T) (d1 : MixedDerivation Δ1 e1 T) :
    MixedKernel (.hasTypeTry hΔ d0 d1)
      = (tensorKernel (MixedKernel d0) (idKernel (Valuation Δ1))).submatrix
          (fun p : Valuation (Δ0 ++ Δ1) × Value T =>
            ((p.1.split.1, p.1.split.2), (p.2, ())))
          (fun p => ((p.1.split.1, p.1.split.2), (p.2, ())))
        + (tensorKernel (diagKernel (tryC d0)) (MixedKernel d1)).submatrix
          (fun p : Valuation (Δ0 ++ Δ1) × Value T =>
            ((p.1.split.1, p.1.split.2), ((), p.2)))
          (fun p => ((p.1.split.1, p.1.split.2), ((), p.2))) := by
  ext x y
  obtain ⟨τ, v⟩ := x
  obtain ⟨τ', v'⟩ := y
  simp only [MixedKernel, Matrix.add_apply, Matrix.submatrix_apply, tensorKernel, idKernel,
    diagKernel]
  rw [mixedAmplitude.eq_4]
  simp only [Valuation.split_append, Value.sum_enum]
  have hC : ((if τ.split.1 = τ'.split.1 then (1:ℂ) else 0) - ∑ w, mixedAmplitude d0 τ.split.1 τ'.split.1 w w)
      = tryC d0 τ.split.1 τ'.split.1 := by
    simp only [tryC, Matrix.sub_apply, Matrix.one_apply, partialTraceT, MixedKernel]
  rw [hC]
  rw [mul_comm]

theorem MixedKernel_posSemidef_try {Δ0 Δ1 : Context} {e0 e1 : Expression} {T : DataType}
    (hΔ : Context.WellFormed (Δ0 ++ Δ1))
    (d0 : MixedDerivation Δ0 e0 T) (d1 : MixedDerivation Δ1 e1 T)
    (h0 : (MixedKernel d0).PosSemidef) (h1 : (MixedKernel d1).PosSemidef)
    (ht0 : IsTNI (MixedKernel d0)) :
    (MixedKernel (.hasTypeTry hΔ d0 d1)).PosSemidef := by
  rw [MixedKernel_try hΔ d0 d1]
  apply Matrix.PosSemidef.add
  · exact (tensorKernel_posSemidef h0 (idKernel_posSemidef _)).submatrix _
  · exact (tensorKernel_posSemidef (diagKernel_posSemidef (Matrix.le_iff.mp ht0)) h1).submatrix _

/-! ## The remaining `ctrl` obligation

The `ctrl` denotation at a fixed classical valuation is

`M(τ,v) = ∑_u p_δ(u) ∑_j ∑_{σⱼ} P_j(u,σⱼ) · B_j(σⱼ, τ, v)`,

where `p_δ(u) = mixedAmplitude dMix τCtrl τCtrl u u`, `P_j` is the pattern
amplitude and `B_j` the branch body.  The Kraus proof has two halves:

* **Basis patterns / convexity.**  `Spanning`/`Ortho` force every pattern
  amplitude to be `0` or `1`, and `patternSum_row_le_one` bounds
  `∑_{j,σⱼ} P_j(u,σⱼ) ≤ 1`; the probabilities are nonnegative and sum to at
  most one (`MixedKernel_diag_nonneg`, `MixedKernel_trace_diag_le_one`).  So on
  each block of the erased context the branch term is a sub-convex combination
  of the body matrices, and `isKraus_convex` bounds it.

* **Erasure / block structure.**  The `Erases` hypotheses must show that the
  branch bodies are supported on outputs carrying the erased value, so distinct
  values of the erased context give orthogonal blocks; `isKraus_blockDiagonal`
  then assembles the per-block bounds into `IsKraus M`.

The first half is formalised (`SpanD.basis_aux`, `Spanning.pattern_basis`,
`patternSum_row_le_one`, `BranchDerivation.patterns_row_le_one`,
`isKraus_convex`).  The second half is the list-level support induction on
`Erases` (`ErasesSemList`, with `erasesVar` and `erasesGphase` already proved).
The Qunity paper does not give a direct semantic proof of this step either: it
obtains it as a consequence of the correctness of the compilation procedure
(Lemma H.19).  We therefore isolate the whole `ctrl` rule as the hypothesis
`CtrlKraus` and derive every other rule unconditionally. -/

def CtrlKraus : Prop :=
  ∀ {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {e : Expression} {T T' : DataType}
    (hWF : Context.WellFormed (Γ ++ Γ' ++ Δ ++ Δ'))
    (dMix : MixedDerivation (Γ ++ Δ) e T)
    (hO : Ortho T (l.map (Prod.fst ∘ Prod.fst)))
    (dB : BranchDerivation Γ Γ' Δ Δ' l T T')
    (hE : ∀ x, x ∈ Context.dom Δ → Erases x T' (l.map (Prod.snd ∘ Prod.fst)))
    (σ : Valuation (Γ ++ Γ')),
    IsKraus (PureMatrix (.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ)

theorem ctrl_isKraus_of_blocks
    {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {e : Expression} {T T' : DataType}
    (hWF : Context.WellFormed (Γ ++ Γ' ++ Δ ++ Δ'))
    (dMix : MixedDerivation (Γ ++ Δ) e T)
    (hO : Ortho T (l.map (Prod.fst ∘ Prod.fst)))
    (dB : BranchDerivation Γ Γ' Δ Δ' l T T')
    (hE : ∀ x, x ∈ Context.dom Δ → Erases x T' (l.map (Prod.snd ∘ Prod.fst)))
    (σ : Valuation (Γ ++ Γ'))
    (hdiag : ∀ (δ δ' : Valuation Δ), δ ≠ δ' → ∀ (a a' : Valuation Δ'),
      ∑ v : Value T',
        PureMatrix (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ (δ.append a) v *
        star (PureMatrix (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ (δ'.append a') v) = 0)
    (hblock : ∀ δ : Valuation Δ,
      IsKraus (fun (a : Valuation Δ') (v : Value T') =>
        PureMatrix (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ (δ.append a) v)) :
    IsKraus (PureMatrix (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ) := by
  let eq : (Valuation Δ' × Valuation Δ) ≃ Valuation (Δ ++ Δ') :=
    { toFun := fun p => p.2.append p.1
      invFun := fun τ => ((Valuation.split (Γ := Δ) (Δ := Δ') τ).2,
        (Valuation.split (Γ := Δ) (Δ := Δ') τ).1)
      left_inv := by
        intro p
        obtain ⟨a, δ⟩ := p
        show ((Valuation.split (Γ := Δ) (Δ := Δ') (δ.append a)).2,
          (Valuation.split (Γ := Δ) (Δ := Δ') (δ.append a)).1) = (a, δ)
        rw [Valuation.split_append]
      right_inv := by
        intro τ
        exact (Valuation.split_append_inv Δ Δ' τ).symm }
  let M' : Matrix (Valuation Δ' × Valuation Δ) (Value T') ℂ :=
    fun p v =>
      PureMatrix (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ (eq p) v
  have hdiag' : ∀ (δ δ' : Valuation Δ), δ ≠ δ' → ∀ (a a' : Valuation Δ'),
      ∑ y, M' (a, δ) y * star (M' (a', δ') y) = 0 := by
    intro δ δ' hne a a'
    exact hdiag δ δ' hne a a'
  have hblock' : ∀ δ : Valuation Δ,
      IsKraus (fun (a : Valuation Δ') (y : Value T') => M' (a, δ) y) := by
    intro δ
    exact hblock δ
  have hM' : IsKraus M' := isKraus_blockDiagonal M' hdiag' hblock'
  have h := (isKraus_submatrix_equiv eq.symm M').mpr hM'
  have heq : M'.submatrix eq.symm id =
      PureMatrix (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ := by
    ext τ v
    change M' (eq.symm τ) v = PureMatrix (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ τ v
    change PureMatrix (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ (eq (eq.symm τ)) v =
      PureMatrix (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ τ v
    rw [eq.apply_symm_apply]
  rwa [heq] at h


def CtrlDiag : Prop :=
  ∀ {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {e : Expression} {T T' : DataType}
    (hWF : Context.WellFormed (Γ ++ Γ' ++ Δ ++ Δ'))
    (dMix : MixedDerivation (Γ ++ Δ) e T)
    (hO : Ortho T (l.map (Prod.fst ∘ Prod.fst)))
    (dB : BranchDerivation Γ Γ' Δ Δ' l T T')
    (hE : ∀ x, x ∈ Context.dom Δ → Erases x T' (l.map (Prod.snd ∘ Prod.fst)))
    (σ : Valuation (Γ ++ Γ')),
    ∀ (δ δ' : Valuation Δ), δ ≠ δ' → ∀ (a a' : Valuation Δ'),
      ∑ v : Value T',
        PureMatrix (.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ (δ.append a) v *
        star (PureMatrix (.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ (δ'.append a') v) = 0

def CtrlBlock : Prop :=
  ∀ {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {e : Expression} {T T' : DataType}
    (hWF : Context.WellFormed (Γ ++ Γ' ++ Δ ++ Δ'))
    (dMix : MixedDerivation (Γ ++ Δ) e T)
    (hO : Ortho T (l.map (Prod.fst ∘ Prod.fst)))
    (dB : BranchDerivation Γ Γ' Δ Δ' l T T')
    (hE : ∀ x, x ∈ Context.dom Δ → Erases x T' (l.map (Prod.snd ∘ Prod.fst)))
    (σ : Valuation (Γ ++ Γ')) (δ : Valuation Δ),
    IsKraus (fun (a : Valuation Δ') (v : Value T') =>
      PureMatrix (.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ (δ.append a) v)

theorem ctrlKraus_of_diag_block (hd : CtrlDiag) (hb : CtrlBlock) : CtrlKraus := by
  intro Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE σ
  exact ctrl_isKraus_of_blocks hWF dMix hO dB hE σ
    (fun δ δ' hne a a' => hd hWF dMix hO dB hE σ δ δ' hne a a')
    (fun δ => hb hWF dMix hO dB hE σ δ)

structure PhysUpTo (n : Nat) : Prop where
  pure : ∀ {Γ Δ : Context} {e : Expression} {T : DataType}
    (dp : PureDerivation Γ Δ e T), dp.depth ≤ n → ∀ σ, IsKraus (PureMatrix dp σ)
  coherent : ∀ {f : Program} {T T' : DataType}
    (df : ProgramDerivation f (T ⇝ T')), df.depth ≤ n → IsKraus (CoherentMatrix df)
  mixedPSD : ∀ {Δ : Context} {e : Expression} {T : DataType}
    (dm : MixedDerivation Δ e T), dm.depth ≤ n → (MixedKernel dm).PosSemidef
  mixedTNI : ∀ {Δ : Context} {e : Expression} {T : DataType}
    (dm : MixedDerivation Δ e T), dm.depth ≤ n → IsTNI (MixedKernel dm)
  channelPSD : ∀ {f : Program} {T T' : DataType}
    (dk : ProgramDerivation f (T ⇛ T')), dk.depth ≤ n → (ChannelKernel dk).PosSemidef
  channelTNI : ∀ {f : Program} {T T' : DataType}
    (dk : ProgramDerivation f (T ⇛ T')), dk.depth ≤ n → IsTNI (ChannelKernel dk)

theorem phys_base : PhysUpTo 0 where
  pure := by
    intro Γ Δ e T dp hd σ
    cases dp with
    | hasTypeUnit h => exact isKraus_pureUnit h σ
    | hasTypeCVar h => exact isKraus_pureCVar h σ
    | hasTypeQVar h hx => exact isKraus_pureQVar h hx σ
    | hasTypePurePair hΓ hΔ d₀ d₁ =>
        simp [PureDerivation.depth] at hd
    | hasTypeCtrl hWF dMix hO dB hE =>
        simp [PureDerivation.depth] at hd
    | hasTypePureApp df de =>
        simp [PureDerivation.depth] at hd
    | hasTypePurePerm hΓ' hΔ' d hΓ hΔ =>
        simp [PureDerivation.depth] at hd
  coherent := by
    intro f T T' df hd
    cases df with
    | hasTypeGate => exact isKraus_coherent_gate _ _ _
    | hasTypeLeft => exact isKraus_coherent_left
    | hasTypeRight => exact isKraus_coherent_right
    | hasCoherentTypeAbs dp dq => simp [ProgramDerivation.depth] at hd
    | hasTypeRphase dp => simp [ProgramDerivation.depth] at hd
  mixedPSD := by
    intro Δ e T dm hd
    cases dm <;> simp [MixedDerivation.depth] at hd
  mixedTNI := by
    intro Δ e T dm hd
    cases dm <;> simp [MixedDerivation.depth] at hd
  channelPSD := by
    intro f T T' dk hd
    cases dk <;> simp [ProgramDerivation.depth] at hd
  channelTNI := by
    intro f T T' dk hd
    cases dk <;> simp [ProgramDerivation.depth] at hd

theorem phys_step (hctrl : CtrlKraus) {n : Nat} (ih : PhysUpTo n) : PhysUpTo (n + 1) where
  pure := by
    intro Γ Δ e T dp hd σ
    cases dp with
    | hasTypeUnit h => exact isKraus_pureUnit h σ
    | hasTypeCVar h => exact isKraus_pureCVar h σ
    | hasTypeQVar h hx => exact isKraus_pureQVar h hx σ
    | hasTypePurePair hΓ hΔ d₀ d₁ =>
        simp only [PureDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isKraus_purePair hΓ hΔ d₀ d₁ σ
          (ih.pure d₀ (le_trans (le_max_left _ _) hd) σ)
          (ih.pure d₁ (le_trans (le_max_right _ _) hd) σ)
    | hasTypeCtrl Γ₀ Γ₁ Δ₀ Δ₁ l e₀ Tctrl Tret hWF dMix hO dB hE =>
        exact hctrl hWF dMix hO dB hE σ
    | hasTypePureApp df de =>
        simp only [PureDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isKraus_pureApp df de σ
          (ih.pure de (le_trans (le_max_right _ _) hd) σ)
          (ih.coherent df (le_trans (le_max_left _ _) hd))
    | hasTypePurePerm hΓ' hΔ' d hΓ hΔ =>
        simp only [PureDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isKraus_purePerm hΓ' hΔ' d hΓ hΔ σ (ih.pure d hd (Valuation.reorder hΓ σ))
  coherent := by
    intro f T T' df hd
    cases df with
    | hasTypeGate => exact isKraus_coherent_gate _ _ _
    | hasTypeLeft => exact isKraus_coherent_left
    | hasTypeRight => exact isKraus_coherent_right
    | hasCoherentTypeAbs dp dq =>
        simp only [ProgramDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isKraus_coherent_abs dp dq
          (ih.pure dp (le_trans (le_max_left _ _) hd) .nil)
          (ih.pure dq (le_trans (le_max_right _ _) hd) .nil)
    | hasTypeRphase dp =>
        simp only [ProgramDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isKraus_coherent_rphase dp _ _ (ih.pure dp hd .nil)
  mixedPSD := by
    intro Δ e T dm hd
    cases dm with
    | hasTypeMix hΔ dp =>
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact MixedKernel_posSemidef_mix hΔ dp
    | hasMixedTypePerm a d hperm =>
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact MixedKernel_posSemidef_perm a d hperm (ih.mixedPSD d hd)
    | hasMixedTypePair hΔ d₀ d₁ =>
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact MixedKernel_posSemidef_pair hΔ d₀ d₁
          (ih.mixedPSD d₀ (le_trans (le_max_left _ _) hd))
          (ih.mixedPSD d₁ (le_trans (le_max_right _ _) hd))
    | hasTypeTry hΔ d₀ d₁ =>
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact MixedKernel_posSemidef_try hΔ d₀ d₁
          (ih.mixedPSD d₀ (le_trans (le_max_left _ _) hd))
          (ih.mixedPSD d₁ (le_trans (le_max_right _ _) hd))
          (ih.mixedTNI d₀ (le_trans (le_max_left _ _) hd))
    | hasMixedTypeApp df de =>
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact MixedKernel_posSemidef_app df de
          (isCP_of_posSemidef (ih.channelPSD df (le_trans (le_max_left _ _) hd)))
          (ih.mixedPSD de (le_trans (le_max_right _ _) hd))
  mixedTNI := by
    intro Δ e T dm hd
    cases dm with
    | hasTypeMix hΔ dp =>
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isTNI_mixedMix hΔ dp (ih.pure dp hd .nil)
    | hasMixedTypePerm a d hperm =>
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isTNI_mixedPerm a d hperm (ih.mixedTNI d hd)
    | hasMixedTypePair hΔ d₀ d₁ =>
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isTNI_mixedPair hΔ d₀ d₁
          (ih.mixedTNI d₀ (le_trans (le_max_left _ _) hd))
          (ih.mixedTNI d₁ (le_trans (le_max_right _ _) hd))
          (partialTraceT_posSemidef (ih.mixedPSD d₀ (le_trans (le_max_left _ _) hd)))
          (partialTraceT_posSemidef (ih.mixedPSD d₁ (le_trans (le_max_right _ _) hd)))
    | hasTypeTry hΔ d₀ d₁ =>
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isTNI_mixedTry hΔ d₀ d₁
          (ih.mixedTNI d₀ (le_trans (le_max_left _ _) hd))
          (ih.mixedTNI d₁ (le_trans (le_max_right _ _) hd))
    | hasMixedTypeApp df de =>
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isTNI_mixedApp df de
          (ih.channelTNI df (le_trans (le_max_left _ _) hd))
          (ih.mixedTNI de (le_trans (le_max_right _ _) hd))
          (ih.mixedPSD de (le_trans (le_max_right _ _) hd))
  channelPSD := by
    intro f T T' dk hd
    cases dk with
    | hasTypeChannel df =>
        exact ChannelKernel_posSemidef_hasTypeChannel df
    | hasChannelTypeAbs dp dm =>
        simp only [ProgramDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact ChannelKernel_posSemidef_channelAbs dp dm
          (isCP_of_posSemidef (ih.mixedPSD dm (le_trans (le_max_right _ _) hd)))
  channelTNI := by
    intro f T T' dk hd
    cases dk with
    | hasTypeChannel df =>
        simp only [ProgramDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isTNI_channel_hasTypeChannel df (ih.coherent df hd)
    | hasChannelTypeAbs dp dm =>
        simp only [ProgramDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isTNI_channel_hasChannelTypeAbs dp dm
          (ih.pure dp (le_trans (le_max_left _ _) hd) .nil)
          (ih.mixedTNI dm (le_trans (le_max_right _ _) hd))

theorem phys_all (hctrl : CtrlKraus) (n : Nat) : PhysUpTo n := by
  induction n with
  | zero => exact phys_base
  | succ n ih => exact phys_step hctrl ih

/-! ### Final physicality theorems (modulo `ctrl`) -/

theorem pure_isKraus_of_ctrl (hctrl : CtrlKraus) {Γ Δ : Context} {e : Expression}
    {T : DataType} (dp : PureDerivation Γ Δ e T) (σ : Valuation Γ) :
    IsKraus (PureMatrix dp σ) :=
  (phys_all hctrl dp.depth).pure dp (le_refl _) σ

theorem coherent_isKraus_of_ctrl (hctrl : CtrlKraus) {f : Program} {T T' : DataType}
    (df : ProgramDerivation f (T ⇝ T')) :
    IsKraus (CoherentMatrix df) :=
  (phys_all hctrl df.depth).coherent df (le_refl _)

theorem mixed_isCP_of_ctrl (hctrl : CtrlKraus) {Δ : Context} {e : Expression}
    {T : DataType} (dm : MixedDerivation Δ e T) :
    IsCP (MixedKernel dm) :=
  isCP_of_posSemidef ((phys_all hctrl dm.depth).mixedPSD dm (le_refl _))

theorem mixed_isTNI_of_ctrl (hctrl : CtrlKraus) {Δ : Context} {e : Expression}
    {T : DataType} (dm : MixedDerivation Δ e T) :
    IsTNI (MixedKernel dm) :=
  (phys_all hctrl dm.depth).mixedTNI dm (le_refl _)

theorem channel_isCP_of_ctrl (hctrl : CtrlKraus) {f : Program} {T T' : DataType}
    (dk : ProgramDerivation f (T ⇛ T')) :
    IsCP (ChannelKernel dk) :=
  isCP_of_posSemidef ((phys_all hctrl dk.depth).channelPSD dk (le_refl _))

theorem channel_isTNI_of_ctrl (hctrl : CtrlKraus) {f : Program} {T T' : DataType}
    (dk : ProgramDerivation f (T ⇛ T')) :
    IsTNI (ChannelKernel dk) :=
  (phys_all hctrl dk.depth).channelTNI dk (le_refl _)

/-! ### The CPTP refinement -/

/-- A completely positive, trace-preserving channel. -/
def IsCPTP {Δ T : Type*} [Fintype Δ] [DecidableEq Δ] [Fintype T]
    (K : Matrix (Δ × T) (Δ × T) ℂ) : Prop :=
  IsCP K ∧ IsTP K

/-- A coherent program whose matrix is an isometry induces a CPTP channel. -/
theorem channel_isCPTP_of_isometry {f : Program} {T T' : DataType}
    (df : ProgramDerivation f (T ⇝ T'))
    (hf : CoherentMatrix df * Matrix.conjTranspose (CoherentMatrix df) = 1) :
    IsCPTP (ChannelKernel (.hasTypeChannel df)) :=
  ⟨isCP_channel_hasTypeChannel df, isTP_channel_hasTypeChannel df hf⟩

/-- The abstracted channel is trace preserving when the mixed kernel is trace
preserving and the pure witness is an isometry. -/
theorem isTP_channel_hasChannelTypeAbs {Δ Δ₀ : Context} {e e' : Expression}
    {T T' : DataType} (dp : PureDerivation [] (Δ ++ Δ₀) e T)
    (dm : MixedDerivation Δ e' T')
    (hTP : IsTP (MixedKernel dm))
    (hIso : Matrix.conjTranspose (PureMatrix dp .nil) * PureMatrix dp .nil = 1) :
    IsTP (ChannelKernel (.hasChannelTypeAbs dp dm)) := by
  unfold IsTP at hTP ⊢
  rw [ChannelKernel_hasChannelTypeAbs]
  rw [partialTraceT_applyKernel]
  funext τ τ'
  have hK : partialTraceT (MixedKernel dm) = (1 : Matrix (Valuation Δ) (Valuation Δ) ℂ) := hTP
  rw [hK]
  simp only [Matrix.one_apply]
  rw [show (∑ w : Valuation Δ, ∑ w' : Valuation Δ,
      (if w = w' then (1:ℂ) else 0) * channelAbsJ dp (τ, w) (τ', w'))
      = ∑ w : Valuation Δ, channelAbsJ dp (τ, w) (τ', w) from by
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hw'; simp [Ne.symm hw']
    · intro h; exact absurd (Finset.mem_univ w) h]
  rw [show (∑ w : Valuation Δ, channelAbsJ dp (τ, w) (τ', w))
      = partialTraceT (channelAbsJ dp) τ τ' from rfl]
  rw [partialTraceT_channelAbsJ, hIso]
  simp [Matrix.one_apply]



/-! ## Spanning semantics (first installment)

The paper's Lemma 4.9 says that a spanning family of patterns is a resolution
of the identity, `∑ⱼ Mⱼ† Mⱼ = I`.  In our row-vector convention the relevant
adjoint product is on the *output* side, `M† * M`.  This section records the
atomic cases (`unit`, `qvar`) together with the permutation invariance that
lets the induction over `Spanning` handle the `spanningPerm` rule. -/

section
variable {β Δ T : Type*} [Fintype β] [Fintype Δ] [Fintype T]
  [DecidableEq β] [DecidableEq Δ] [DecidableEq T]

/-- Reindexing preserves `M† * M` exactly. -/
theorem reindexMatrix_conjTranspose_mul (e : β ≃ Δ) (M : Matrix Δ T ℂ) :
    Matrix.conjTranspose (reindexMatrix e M) * reindexMatrix e M
      = Matrix.conjTranspose M * M := by
  ext v v'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, reindexMatrix]
  rw [Fintype.sum_equiv e
    (fun b => star (M (e b) v) * M (e b) v')
    (fun d => star (M d v) * M d v')
    (by intro b; simp)]

end

/-- The unique valuation of a singleton quantum context. -/
theorem Valuation.eq_cons_singleton {x : Variable} {T : DataType}
    (τ : Valuation [(x, T)]) :
    τ = Valuation.cons τ.singleton Valuation.nil := by
  cases τ with
  | cons v tl =>
    cases tl with
    | nil => rfl

/-- Spanning semantics for `unit`: a unit-typed pattern with empty classical
context is an isometry on the output side. -/
theorem pureUnit_isometry_aux (n : Nat) :
    ∀ {Γ Δ : Context} (d : PureDerivation Γ Δ .unit .unit) (σ : Valuation Γ),
      d.depth ≤ n → Γ = [] →
      Matrix.conjTranspose (PureMatrix d σ) * PureMatrix d σ = 1 := by
  induction n with
  | zero =>
      intro Γ Δ d σ hd hΓ
      cases d with
      | hasTypeUnit h =>
          ext v v'
          cases v; cases v'
          simp only [PureMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.one_apply, ite_true]
          rw [Finset.sum_eq_single (Valuation.nil)]
          · rw [pureAmplitude.eq_1]; simp
          · intro τ _ hτ; exact absurd (by cases τ; rfl) hτ
          · intro h; exact absurd (Finset.mem_univ _) h
      | hasTypePurePerm hΓ' hΔ' d' h1 h2 =>
          simp only [PureDerivation.depth] at hd
          omega
  | succ n ih =>
      intro Γ Δ d σ hd hΓ
      cases d with
      | hasTypeUnit h =>
          ext v v'
          cases v; cases v'
          simp only [PureMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.one_apply, ite_true]
          rw [Finset.sum_eq_single (Valuation.nil)]
          · rw [pureAmplitude.eq_1]; simp
          · intro τ _ hτ; exact absurd (by cases τ; rfl) hτ
          · intro h; exact absurd (Finset.mem_univ _) h
      | hasTypePurePerm hΓ' hΔ' d' h1 h2 =>
          rw [PureMatrix_hasTypePurePerm]
          rw [reindexMatrix_conjTranspose_mul]
          have h0 : d'.depth ≤ n := by
            simp only [PureDerivation.depth] at hd; omega
          have hΓ0 : _ = [] := List.Perm.eq_nil (hΓ ▸ h1)
          exact ih d' (Valuation.reorder h1 σ) h0 hΓ0

theorem pureUnit_isometry {Γ Δ : Context} (d : PureDerivation Γ Δ .unit .unit)
    (σ : Valuation Γ) (hΓ : Γ = []) :
    Matrix.conjTranspose (PureMatrix d σ) * PureMatrix d σ = 1 :=
  pureUnit_isometry_aux d.depth d σ (le_refl _) hΓ

/-- The canonical `qvar` pattern is an isometry on the output side. -/
theorem pureQVar_isometry_one {Γ : Context} {x : Variable} {T : DataType}
    (h : Γ.WellFormed) (hx : x ∉ Γ.dom) (σ : Valuation Γ) :
    Matrix.conjTranspose (PureMatrix (.hasTypeQVar (x := x) (T := T) h hx) σ)
        * PureMatrix (.hasTypeQVar (x := x) (T := T) h hx) σ = 1 := by
  ext v v'
  simp only [PureMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  simp_rw [pureAmplitude.eq_4]
  have hsig : (Valuation.cons v Valuation.nil : Valuation [(x, T)]).singleton = v := rfl
  rw [Finset.sum_eq_single (Valuation.cons v Valuation.nil)]
  · rw [hsig]
    by_cases hvv : v = v'
    · subst hvv; simp
    · rw [ite_eq_left rfl, ite_eq_right (Ne.symm hvv), mul_zero]
      simp [hvv]
  · intro τ _ hτ
    have hτeq : τ = Valuation.cons τ.singleton Valuation.nil := Valuation.eq_cons_singleton τ
    have hsing : τ.singleton ≠ v := by
      intro hh
      apply hτ
      rw [hτeq, hh]
    rw [ite_eq_right (Ne.symm hsing)]
    simp
  · intro hh; exact absurd (Finset.mem_univ _) hh

/-- Spanning semantics for `qvar`, with permutation invariance folded in. -/
theorem pureQVar_isometry_aux (n : Nat) :
    ∀ {Γ Δ : Context} {x : Variable} {T : DataType}
      (d : PureDerivation Γ Δ (.var x) T) (σ : Valuation Γ),
      d.depth ≤ n → Γ = [] →
      Matrix.conjTranspose (PureMatrix d σ) * PureMatrix d σ = 1 := by
  induction n with
  | zero =>
      intro Γ Δ x T d σ hd hΓ
      cases d with
      | hasTypeCVar h => simp at hΓ
      | hasTypeQVar h hx => exact pureQVar_isometry_one h hx σ
      | hasTypePurePerm hΓ' hΔ' d' h1 h2 =>
          simp only [PureDerivation.depth] at hd
          omega
  | succ n ih =>
      intro Γ Δ x T d σ hd hΓ
      cases d with
      | hasTypeCVar h => simp at hΓ
      | hasTypeQVar h hx => exact pureQVar_isometry_one h hx σ
      | hasTypePurePerm hΓ' hΔ' d' h1 h2 =>
          rw [PureMatrix_hasTypePurePerm]
          rw [reindexMatrix_conjTranspose_mul]
          have h0 : d'.depth ≤ n := by
            simp only [PureDerivation.depth] at hd; omega
          have hΓ0 : _ = [] := List.Perm.eq_nil (hΓ ▸ h1)
          exact ih d' (Valuation.reorder h1 σ) h0 hΓ0

theorem pureQVar_isometry {Γ Δ : Context} {x : Variable} {T : DataType}
    (d : PureDerivation Γ Δ (.var x) T) (σ : Valuation Γ) (hΓ : Γ = []) :
    Matrix.conjTranspose (PureMatrix d σ) * PureMatrix d σ = 1 :=
  pureQVar_isometry_aux d.depth d σ (le_refl _) hΓ

/-- A pattern: a pure derivation of an expression of type `T` with empty
classical context. -/
structure Pattern (T : DataType) where
  Γ : Context
  e : Expression
  d : PureDerivation [] Γ e T

namespace Pattern

/-- The matrix denoted by a pattern. -/
noncomputable def mat {T : DataType} (p : Pattern T) :
    Matrix (Valuation p.Γ) (Value T) ℂ :=
  PureMatrix p.d .nil

end Pattern

/-- Sum of the pattern projectors `Mⱼ† Mⱼ`; Lemma 4.9 asserts this is `I` for
a spanning list. -/
noncomputable def patternSum {T : DataType} (ps : List (Pattern T)) :
    Matrix (Value T) (Value T) ℂ :=
  (ps.map fun p => Matrix.conjTranspose p.mat * p.mat).sum



namespace Pattern

def left (T T' : DataType) (p : Pattern T) : Pattern (T ⊕ T') where
  Γ := p.Γ
  e := p.e ▹ .left T T'
  d := .hasTypePureApp .hasTypeLeft p.d

def right (T T' : DataType) (p : Pattern T') : Pattern (T ⊕ T') where
  Γ := p.Γ
  e := p.e ▹ .right T T'
  d := .hasTypePureApp .hasTypeRight p.d

theorem mat_left (T T' : DataType) (p : Pattern T) :
    (Pattern.left T T' p).mat = p.mat * leftMatrix T T' := by
  simp only [Pattern.left, Pattern.mat, PureMatrix, pureMatrix_pureApp, coherentMatrix_left]

theorem mat_right (T T' : DataType) (p : Pattern T') :
    (Pattern.right T T' p).mat = p.mat * rightMatrix T T' := by
  simp only [Pattern.right, Pattern.mat, PureMatrix, pureMatrix_pureApp, coherentMatrix_right]

end Pattern

theorem patternSum_nil {T : DataType} : patternSum ([] : List (Pattern T)) = 0 := rfl

theorem patternSum_append {T : DataType} (ps qs : List (Pattern T)) :
    patternSum (ps ++ qs) = patternSum ps + patternSum qs := by
  simp [patternSum, List.map_append, List.sum_append]

theorem patternSum_map_left (T T' : DataType) (ps : List (Pattern T)) :
    patternSum (ps.map (Pattern.left T T'))
      = Matrix.conjTranspose (leftMatrix T T') * patternSum ps * leftMatrix T T' := by
  induction ps with
  | nil => simp [patternSum]
  | cons p ps ih =>
      simp only [List.map_cons, patternSum, List.sum_cons] at *
      simp only [Pattern.left, Pattern.mat, pureMatrix_pureApp, coherentMatrix_left] at ih ⊢
      rw [ih]
      have h1 : Matrix.conjTranspose ((PureMatrix p.d Valuation.nil) * leftMatrix T T') *
            ((PureMatrix p.d Valuation.nil) * leftMatrix T T')
          = Matrix.conjTranspose (leftMatrix T T') *
            (Matrix.conjTranspose (PureMatrix p.d Valuation.nil) * PureMatrix p.d Valuation.nil) *
            leftMatrix T T' := by
        rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
          Matrix.mul_assoc (Matrix.conjTranspose (leftMatrix T T'))
            (Matrix.conjTranspose (PureMatrix p.d Valuation.nil)) (PureMatrix p.d Valuation.nil),
          Matrix.mul_assoc (Matrix.conjTranspose (leftMatrix T T'))]
      conv_rhs => rw [Matrix.mul_add, Matrix.add_mul]
      exact congrArg (fun M => M + Matrix.conjTranspose (leftMatrix T T') *
        (List.map (fun p => Matrix.conjTranspose (PureMatrix p.d Valuation.nil) *
          PureMatrix p.d Valuation.nil) ps).sum * leftMatrix T T') h1



theorem patternSum_map_right (T T' : DataType) (ps : List (Pattern T')) :
    patternSum (ps.map (Pattern.right T T'))
      = Matrix.conjTranspose (rightMatrix T T') * patternSum ps * rightMatrix T T' := by
  induction ps with
  | nil => simp [patternSum]
  | cons p ps ih =>
      simp only [List.map_cons, patternSum, List.sum_cons] at *
      simp only [Pattern.right, Pattern.mat, pureMatrix_pureApp, coherentMatrix_right] at ih ⊢
      rw [ih]
      have h1 : Matrix.conjTranspose ((PureMatrix p.d Valuation.nil) * rightMatrix T T') *
            ((PureMatrix p.d Valuation.nil) * rightMatrix T T')
          = Matrix.conjTranspose (rightMatrix T T') *
            (Matrix.conjTranspose (PureMatrix p.d Valuation.nil) * PureMatrix p.d Valuation.nil) *
            rightMatrix T T' := by
        rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
          Matrix.mul_assoc (Matrix.conjTranspose (rightMatrix T T'))
            (Matrix.conjTranspose (PureMatrix p.d Valuation.nil)) (PureMatrix p.d Valuation.nil),
          Matrix.mul_assoc (Matrix.conjTranspose (rightMatrix T T'))]
      conv_rhs => rw [Matrix.mul_add, Matrix.add_mul]
      exact congrArg (fun M => M + Matrix.conjTranspose (rightMatrix T T') *
        (List.map (fun p => Matrix.conjTranspose (PureMatrix p.d Valuation.nil) *
          PureMatrix p.d Valuation.nil) ps).sum * rightMatrix T T') h1

theorem leftMatrix_conjTranspose_mul_add (T T' : DataType) :
    Matrix.conjTranspose (leftMatrix T T') * leftMatrix T T' +
      Matrix.conjTranspose (rightMatrix T T') * rightMatrix T T' =
      (1 : Matrix (Value (T ⊕ T')) (Value (T ⊕ T')) ℂ) := by
  ext w w'
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, leftMatrix, rightMatrix]
  cases w with
  | inl x =>
    cases w' with
    | inl y =>
      have hL : (∑ j : Value T, star (leftAmplitude j (Value.inl (B := T') x)) *
          leftAmplitude j (Value.inl (B := T') y)) = (if x = y then 1 else 0) := by
        rw [Finset.sum_eq_single x]
        · by_cases h : x = y
          · subst h; simp [leftAmplitude]
          · simp [leftAmplitude, h, Ne.symm h]
        · intro b _ hb
          by_cases h : b = y
          · subst h; simp [leftAmplitude]
            exact hb
          · simp [leftAmplitude, h]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR : (∑ j : Value T', star (rightAmplitude j (Value.inl (B := T') x)) *
          rightAmplitude j (Value.inl (B := T') y)) = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        simp [rightAmplitude]
      rw [hL, hR]
      by_cases h : x = y <;> simp [h]
    | inr y =>
      have hL : (∑ j : Value T, star (leftAmplitude j (Value.inl (B := T') x)) *
          leftAmplitude j (Value.inr (A := T) y)) = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        simp [leftAmplitude]
      have hR : (∑ j : Value T', star (rightAmplitude j (Value.inl (B := T') x)) *
          rightAmplitude j (Value.inr (A := T) y)) = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        simp [rightAmplitude]
      rw [hL, hR]
      simp
  | inr x =>
    cases w' with
    | inl y =>
      have hL : (∑ j : Value T, star (leftAmplitude j (Value.inr (A := T) x)) *
          leftAmplitude j (Value.inl (B := T') y)) = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        simp [leftAmplitude]
      have hR : (∑ j : Value T', star (rightAmplitude j (Value.inr (A := T) x)) *
          rightAmplitude j (Value.inl (B := T') y)) = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        simp [rightAmplitude]
      rw [hL, hR]
      simp
    | inr y =>
      have hL : (∑ j : Value T, star (leftAmplitude j (Value.inr (A := T) x)) *
          leftAmplitude j (Value.inr (A := T) y)) = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        simp [leftAmplitude]
      have hR : (∑ j : Value T', star (rightAmplitude j (Value.inr (A := T) x)) *
          rightAmplitude j (Value.inr (A := T) y)) = (if x = y then 1 else 0) := by
        rw [Finset.sum_eq_single x]
        · by_cases h : x = y
          · subst h; simp [rightAmplitude]
          · simp [rightAmplitude, h, Ne.symm h]
        · intro b _ hb
          by_cases h : b = y
          · subst h; simp [rightAmplitude]
            exact hb
          · simp [rightAmplitude, h]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR]
      by_cases h : x = y <;> simp [h]



theorem patternSum_sum (T T' : DataType) (ps₁ : List (Pattern T)) (ps₂ : List (Pattern T')) :
    patternSum (ps₁.map (Pattern.left T T') ++ ps₂.map (Pattern.right T T'))
      = Matrix.conjTranspose (leftMatrix T T') * patternSum ps₁ * leftMatrix T T' +
        Matrix.conjTranspose (rightMatrix T T') * patternSum ps₂ * rightMatrix T T' := by
  rw [patternSum_append, patternSum_map_left, patternSum_map_right]

/-- The `spanningSum` step of Lemma 4.9: if the two components resolve the
identity, then so does the sum-typed family. -/
theorem spanningSum_resolution (T T' : DataType) (ps₁ : List (Pattern T))
    (ps₂ : List (Pattern T')) (h1 : patternSum ps₁ = 1) (h2 : patternSum ps₂ = 1) :
    patternSum (ps₁.map (Pattern.left T T') ++ ps₂.map (Pattern.right T T')) = 1 := by
  rw [patternSum_sum, h1, h2, Matrix.mul_one]
  rw [show (rightMatrix T T').conjTranspose * (1 : Matrix (Value T') (Value T') ℂ) * rightMatrix T T'
      = (rightMatrix T T').conjTranspose * rightMatrix T T' from by rw [Matrix.mul_assoc, Matrix.one_mul]]
  rw [leftMatrix_conjTranspose_mul_add]



theorem patternSum_perm {T : DataType} {ps qs : List (Pattern T)} (h : ps.Perm qs) :
    patternSum ps = patternSum qs := by
  unfold patternSum
  exact List.Perm.sum_eq (h.map _)

theorem perm_lift {α β : Type*} {f : α → β} {l₁ l₂ : List β} {l : List α}
    (h : l₁.Perm l₂) (hl : l₂ = l.map f) : ∃ l' : List α, l'.map f = l₁ ∧ l'.Perm l := by
  induction h generalizing l with
  | nil =>
      have hl0 : l = [] := List.map_eq_nil_iff.mp hl.symm
      subst hl0
      exact ⟨[], rfl, .refl _⟩
  | cons a _ ih =>
      cases l with
      | nil => simp at hl
      | cons y ys =>
        rw [List.map_cons] at hl
        have hy : f y = a := (List.cons.inj hl).1.symm
        have hys : ys.map f = _ := (List.cons.inj hl).2.symm
        obtain ⟨l'', hmap, hperm⟩ := ih hys.symm
        exact ⟨y :: l'', by simp [hy, hmap], .cons y hperm⟩
  | swap a b l₀ =>
      cases l with
      | nil => simp at hl
      | cons x xs =>
        cases xs with
        | nil => simp at hl
        | cons y ys =>
          rw [List.map_cons, List.map_cons] at hl
          have hx : f x = a := (List.cons.inj hl).1.symm
          have hy : f y = b := (List.cons.inj (List.cons.inj hl).2).1.symm
          have hys : ys.map f = l₀ := (List.cons.inj (List.cons.inj hl).2).2.symm
          refine ⟨y :: x :: ys, ?_, ?_⟩
          · simp [hx, hy, hys]
          · exact .trans (.cons y (.cons x (.refl ys))) (.swap x y ys)
  | trans _ _ ih1 ih2 =>
      obtain ⟨l'', hmap, hperm⟩ := ih2 hl
      obtain ⟨l', hmap', hperm'⟩ := ih1 hmap.symm
      exact ⟨l', hmap', hperm'.trans hperm⟩



theorem spanningPerm_resolution {T : DataType} {es e's : List Expression}
    (hperm : es.Perm e's)
    (ih : ∀ ps : List (Pattern T), ps.map (·.e) = es → patternSum ps = 1)
    (ps : List (Pattern T)) (hps : ps.map (·.e) = e's) :
    patternSum ps = 1 := by
  obtain ⟨ps', hmap, hperm'⟩ := perm_lift hperm (by rw [hps])
  rw [← patternSum_perm hperm']
  exact ih ps' hmap



def Value.unpairEquiv (T T' : DataType) : Value (T ⊗ T') ≃ Value T × Value T' where
  toFun := Value.unpair
  invFun p := Value.pair p.1 p.2
  left_inv w := by cases w; rfl
  right_inv p := by obtain ⟨a, b⟩ := p; rfl

namespace Pattern

@[reducible] def pair (q : Pattern T) (q' : Pattern T') (h : Context.WellFormed (q.Γ ++ q'.Γ)) :
    Pattern (T ⊗ T') where
  Γ := q.Γ ++ q'.Γ
  e := #(q.e, q'.e)
  d := .hasTypePurePair (Δ := []) (Δ₀ := q.Γ) (Δ₁ := q'.Γ) (e₀ := q.e) (e₁ := q'.e)
        (T₀ := T) (T₁ := T') .nil h q.d q'.d

theorem mat_pair (q : Pattern T) (q' : Pattern T') (h : Context.WellFormed (q.Γ ++ q'.Γ))
    (τ : Valuation (q.Γ ++ q'.Γ)) (v : Value T) (v' : Value T') :
    (Pattern.pair q q' h).mat τ (Value.pair v v')
      = q.mat τ.split.1 v * q'.mat τ.split.2 v' := by
  have hτ : τ = τ.split.1.append τ.split.2 := Valuation.split_append_inv _ _ τ
  rw [hτ]
  simp only [Pattern.pair, Pattern.mat, PureMatrix, pureAmplitude.eq_5, Value.unpair]
  simp only [Valuation.pair_first_split (Δ := []) (Δ₀ := q.Γ) (Δ₁ := q'.Γ) h,
    Valuation.pair_second_split (Δ := []) (Δ₀ := q.Γ) (Δ₁ := q'.Γ) h]
  simp only [Valuation.split_append]
  rfl

end Pattern


theorem pairTerm_tensor (q : Pattern T) (q' : Pattern T') (h : Context.WellFormed (q.Γ ++ q'.Γ)) :
    Matrix.conjTranspose (Pattern.pair q q' h).mat * (Pattern.pair q q' h).mat
      = (Matrix.kroneckerMap (· * ·) (Matrix.conjTranspose q.mat * q.mat)
          (Matrix.conjTranspose q'.mat * q'.mat)).submatrix
        (Value.unpairEquiv T T') (Value.unpairEquiv T T') := by
  ext w w'
  set p := Value.unpair w with hp
  set r := Value.unpair w' with hr
  have hw : w = Value.pair p.1 p.2 := by
    simpa [Value.unpairEquiv, hp] using (Equiv.symm_apply_apply (Value.unpairEquiv T T') w).symm
  have hw' : w' = Value.pair r.1 r.2 := by
    simpa [Value.unpairEquiv, hr] using (Equiv.symm_apply_apply (Value.unpairEquiv T T') w').symm
  rw [hw, hw']
  simp only [Matrix.submatrix_apply, Value.unpairEquiv, Equiv.coe_fn_mk, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Pattern.mat_pair q q' h, Matrix.kroneckerMap_apply,
    Value.unpair, Prod.mk.eta]
  rw [Fintype.sum_equiv (Valuation.splitEquiv q.Γ q'.Γ)
    (fun τ : Valuation (q.Γ ++ q'.Γ) =>
      star (q.mat τ.split.1 p.1 * q'.mat τ.split.2 p.2) *
        (q.mat τ.split.1 r.1 * q'.mat τ.split.2 r.2))
    (fun s : Valuation q.Γ × Valuation q'.Γ =>
      star (q.mat s.1 p.1 * q'.mat s.2 p.2) * (q.mat s.1 r.1 * q'.mat s.2 r.2))
    (by intro τ; rw [Valuation.splitEquiv]; rfl)]
  rw [Fintype.sum_prod_type]
  simp only [star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring



section
variable {l m n p : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype p]

theorem kroneckerMap_sum_right {ι : Type*} [Fintype ι]
    (A : Matrix l m ℂ) (B : ι → Matrix n p ℂ) :
    (∑ i, Matrix.kroneckerMap (· * ·) A (B i))
      = Matrix.kroneckerMap (· * ·) A (∑ i, B i) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

theorem kroneckerMap_sum_left {ι : Type*} [Fintype ι]
    (A : ι → Matrix l m ℂ) (B : Matrix n p ℂ) :
    (∑ i, Matrix.kroneckerMap (· * ·) (A i) B)
      = Matrix.kroneckerMap (· * ·) (∑ i, A i) B := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

theorem kroneckerMap_add_right (A : Matrix l m ℂ) (B B' : Matrix n p ℂ) :
    Matrix.kroneckerMap (· * ·) A B + Matrix.kroneckerMap (· * ·) A B'
      = Matrix.kroneckerMap (· * ·) A (B + B') := by
  ext i j
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, mul_add]

theorem kroneckerMap_add_left (A A' : Matrix l m ℂ) (B : Matrix n p ℂ) :
    Matrix.kroneckerMap (· * ·) A B + Matrix.kroneckerMap (· * ·) A' B
      = Matrix.kroneckerMap (· * ·) (A + A') B := by
  ext i j
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, add_mul]

end




theorem pairSum_fixed (q : Pattern T) (ps' : List (Pattern T'))
    (h : ∀ q', Context.WellFormed (q.Γ ++ q'.Γ)) :
    patternSum (ps'.map (fun q' => Pattern.pair q q' (h q')))
      = (Matrix.kroneckerMap (· * ·) (Matrix.conjTranspose q.mat * q.mat)
          (patternSum ps')).submatrix (Value.unpairEquiv T T') (Value.unpairEquiv T T') := by
  induction ps' with
  | nil =>
      simp only [patternSum, List.map_nil, List.sum_nil]
      rw [show Matrix.kroneckerMap (· * ·) (Matrix.conjTranspose q.mat * q.mat)
            (0 : Matrix (Value T') (Value T') ℂ) = 0 from by
        ext i j; simp [Matrix.kroneckerMap_apply]]
      ext i j
      simp
  | cons q' ps' ih =>
      rw [List.map_cons]
      rw [show patternSum (Pattern.pair q q' (h q') :: ps'.map (fun q' => Pattern.pair q q' (h q')))
            = Matrix.conjTranspose (Pattern.pair q q' (h q')).mat * (Pattern.pair q q' (h q')).mat
              + patternSum (ps'.map (fun q' => Pattern.pair q q' (h q'))) from rfl]
      rw [pairTerm_tensor q q' (h q'), ih]
      rw [show patternSum (q' :: ps') = Matrix.conjTranspose q'.mat * q'.mat + patternSum ps' from rfl]
      ext i j
      simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      ring

theorem patternSum_pairs :
    ∀ (qs : List (Pattern T)) (qs' : List (Pattern T'))
      (h : ∀ q q', Context.WellFormed (q.Γ ++ q'.Γ)),
    patternSum (qs.flatMap (fun q => qs'.map (fun q' => Pattern.pair q q' (h q q'))))
      = (Matrix.kroneckerMap (· * ·) (patternSum qs) (patternSum qs')).submatrix
          (Value.unpairEquiv T T') (Value.unpairEquiv T T') := by
  intro qs
  induction qs with
  | nil =>
      intro qs' h
      rw [List.flatMap_nil]
      ext i j
      simp only [patternSum, List.map_nil, List.sum_nil, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply]
      simp
  | cons q qs ih =>
      intro qs' h
      rw [List.flatMap_cons, patternSum_append, pairSum_fixed q qs' (h q)]
      rw [ih qs' (fun q₂ q' => h q₂ q')]
      rw [show patternSum (q :: qs) = Matrix.conjTranspose q.mat * q.mat + patternSum qs from rfl]
      ext i j
      simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      ring


theorem spanningPair_resolution (qs : List (Pattern T)) (qs' : List (Pattern T'))
    (h : ∀ q q', Context.WellFormed (q.Γ ++ q'.Γ))
    (h1 : patternSum qs = 1) (h2 : patternSum qs' = 1) :
    patternSum (qs.flatMap (fun q => qs'.map (fun q' => Pattern.pair q q' (h q q')))) = 1 := by
  rw [patternSum_pairs qs qs' h, h1, h2]
  rw [show Matrix.kroneckerMap (· * ·) (1 : Matrix (Value T) (Value T) ℂ)
        (1 : Matrix (Value T') (Value T') ℂ) = 1 from Matrix.one_kronecker_one]
  ext i j
  simp [Matrix.submatrix_apply, Matrix.one_apply, (Value.unpairEquiv T T').injective.eq_iff]




theorem spanningVoid_resolution (ps : List (Pattern .void)) (hps : ps.map (·.e) = []) :
    patternSum ps = 1 := by
  have h : ps = [] := List.map_eq_nil_iff.mp hps
  subst h
  ext i j
  cases i



theorem pattern_unit_resolution (p : Pattern .unit) (he : p.e = .unit) :
    patternSum [p] = 1 := by
  obtain ⟨Γ, e, d⟩ := p
  simp only at he
  cases he
  simp only [patternSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Pattern.mat]
  exact pureUnit_isometry d .nil rfl

theorem pattern_qvar_resolution {T : DataType} {x : Variable} (p : Pattern T)
    (he : p.e = .var x) : patternSum [p] = 1 := by
  obtain ⟨Γ, e, d⟩ := p
  simp only at he
  cases he
  simp only [patternSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Pattern.mat]
  exact pureQVar_isometry d .nil rfl

theorem pattern_left_factor_aux (n : Nat) :
    ∀ {Γc Γ : Context} {e : Expression} {T T' : DataType}
      (σ : Valuation Γc)
      (d : PureDerivation Γc Γ (e ▹ .left T T') (T ⊕ T')), Γc = [] →
      d.depth ≤ n →
      ∃ (q : Pattern T),
        Matrix.conjTranspose (PureMatrix d σ) * PureMatrix d σ
          = Matrix.conjTranspose (Pattern.left T T' q).mat * (Pattern.left T T' q).mat := by
  induction n with
  | zero =>
      intro Γc Γ e T T' σ d hΓc hd
      cases d with
      | hasTypePureApp df de =>
          cases df with
          | hasTypeLeft =>
              subst hΓc
              cases σ
              exact ⟨⟨_, e, de⟩, rfl⟩
      | hasTypePurePerm hΓw hΔw d' h1 h2 =>
          simp only [PureDerivation.depth] at hd
          omega
  | succ n ih =>
      intro Γc Γ e T T' σ d hΓc hd
      cases d with
      | hasTypePureApp df de =>
          cases df with
          | hasTypeLeft =>
              subst hΓc
              cases σ
              exact ⟨⟨_, e, de⟩, rfl⟩
      | hasTypePurePerm hΓw hΔw d' h1 h2 =>
          simp only [PureDerivation.depth] at hd
          have h0 : _ = ([] : Context) := List.Perm.eq_nil (hΓc ▸ h1)
          subst h0
          rw [PureMatrix_hasTypePurePerm]
          rw [reindexMatrix_conjTranspose_mul]
          have hd' : d'.depth ≤ n := by omega
          obtain ⟨q, hq⟩ := ih (Valuation.reorder h1 σ) d' rfl hd'
          exact ⟨q, hq⟩



theorem pattern_right_factor_aux (n : Nat) :
    ∀ {Γc Γ : Context} {e : Expression} {T T' : DataType}
      (σ : Valuation Γc)
      (d : PureDerivation Γc Γ (e ▹ .right T T') (T ⊕ T')), Γc = [] →
      d.depth ≤ n →
      ∃ (q : Pattern T'),
        Matrix.conjTranspose (PureMatrix d σ) * PureMatrix d σ
          = Matrix.conjTranspose (Pattern.right T T' q).mat * (Pattern.right T T' q).mat := by
  induction n with
  | zero =>
      intro Γc Γ e T T' σ d hΓc hd
      cases d with
      | hasTypePureApp df de =>
          cases df with
          | hasTypeRight =>
              subst hΓc
              cases σ
              exact ⟨⟨_, e, de⟩, rfl⟩
      | hasTypePurePerm hΓw hΔw d' h1 h2 =>
          simp only [PureDerivation.depth] at hd
          omega
  | succ n ih =>
      intro Γc Γ e T T' σ d hΓc hd
      cases d with
      | hasTypePureApp df de =>
          cases df with
          | hasTypeRight =>
              subst hΓc
              cases σ
              exact ⟨⟨_, e, de⟩, rfl⟩
      | hasTypePurePerm hΓw hΔw d' h1 h2 =>
          simp only [PureDerivation.depth] at hd
          have h0 : _ = ([] : Context) := List.Perm.eq_nil (hΓc ▸ h1)
          subst h0
          rw [PureMatrix_hasTypePurePerm]
          rw [reindexMatrix_conjTranspose_mul]
          have hd' : d'.depth ≤ n := by omega
          obtain ⟨q, hq⟩ := ih (Valuation.reorder h1 σ) d' rfl hd'
          exact ⟨q, hq⟩

theorem pattern_left_factor {Γ : Context} {e : Expression} {T T' : DataType}
    (d : PureDerivation [] Γ (e ▹ .left T T') (T ⊕ T')) :
    ∃ (q : Pattern T),
      Matrix.conjTranspose (PureMatrix d .nil) * PureMatrix d .nil
        = Matrix.conjTranspose (Pattern.left T T' q).mat * (Pattern.left T T' q).mat :=
  pattern_left_factor_aux d.depth .nil d rfl (le_refl _)

theorem pattern_right_factor {Γ : Context} {e : Expression} {T T' : DataType}
    (d : PureDerivation [] Γ (e ▹ .right T T') (T ⊕ T')) :
    ∃ (q : Pattern T'),
      Matrix.conjTranspose (PureMatrix d .nil) * PureMatrix d .nil
        = Matrix.conjTranspose (Pattern.right T T' q).mat * (Pattern.right T T' q).mat :=
  pattern_right_factor_aux d.depth .nil d rfl (le_refl _)



theorem pattern_left_factorE_aux (n : Nat) :
    ∀ {Γc Γ : Context} {e : Expression} {T T' : DataType}
      (σ : Valuation Γc)
      (d : PureDerivation Γc Γ (e ▹ .left T T') (T ⊕ T')), Γc = [] →
      d.depth ≤ n →
      ∃ (q : Pattern T), q.e = e ∧
        Matrix.conjTranspose (PureMatrix d σ) * PureMatrix d σ
          = Matrix.conjTranspose (Pattern.left T T' q).mat * (Pattern.left T T' q).mat := by
  induction n with
  | zero =>
      intro Γc Γ e T T' σ d hΓc hd
      cases d with
      | hasTypePureApp df de =>
          cases df with
          | hasTypeLeft =>
              subst hΓc
              cases σ
              exact ⟨⟨_, e, de⟩, rfl, rfl⟩
      | hasTypePurePerm hΓw hΔw d' h1 h2 =>
          simp only [PureDerivation.depth] at hd
          omega
  | succ n ih =>
      intro Γc Γ e T T' σ d hΓc hd
      cases d with
      | hasTypePureApp df de =>
          cases df with
          | hasTypeLeft =>
              subst hΓc
              cases σ
              exact ⟨⟨_, e, de⟩, rfl, rfl⟩
      | hasTypePurePerm hΓw hΔw d' h1 h2 =>
          simp only [PureDerivation.depth] at hd
          have h0 : _ = ([] : Context) := List.Perm.eq_nil (hΓc ▸ h1)
          subst h0
          rw [PureMatrix_hasTypePurePerm]
          rw [reindexMatrix_conjTranspose_mul]
          have hd' : d'.depth ≤ n := by omega
          obtain ⟨q, hqe, hq⟩ := ih (Valuation.reorder h1 σ) d' rfl hd'
          exact ⟨q, hqe, hq⟩

theorem pattern_right_factorE_aux (n : Nat) :
    ∀ {Γc Γ : Context} {e : Expression} {T T' : DataType}
      (σ : Valuation Γc)
      (d : PureDerivation Γc Γ (e ▹ .right T T') (T ⊕ T')), Γc = [] →
      d.depth ≤ n →
      ∃ (q : Pattern T'), q.e = e ∧
        Matrix.conjTranspose (PureMatrix d σ) * PureMatrix d σ
          = Matrix.conjTranspose (Pattern.right T T' q).mat * (Pattern.right T T' q).mat := by
  induction n with
  | zero =>
      intro Γc Γ e T T' σ d hΓc hd
      cases d with
      | hasTypePureApp df de =>
          cases df with
          | hasTypeRight =>
              subst hΓc
              cases σ
              exact ⟨⟨_, e, de⟩, rfl, rfl⟩
      | hasTypePurePerm hΓw hΔw d' h1 h2 =>
          simp only [PureDerivation.depth] at hd
          omega
  | succ n ih =>
      intro Γc Γ e T T' σ d hΓc hd
      cases d with
      | hasTypePureApp df de =>
          cases df with
          | hasTypeRight =>
              subst hΓc
              cases σ
              exact ⟨⟨_, e, de⟩, rfl, rfl⟩
      | hasTypePurePerm hΓw hΔw d' h1 h2 =>
          simp only [PureDerivation.depth] at hd
          have h0 : _ = ([] : Context) := List.Perm.eq_nil (hΓc ▸ h1)
          subst h0
          rw [PureMatrix_hasTypePurePerm]
          rw [reindexMatrix_conjTranspose_mul]
          have hd' : d'.depth ≤ n := by omega
          obtain ⟨q, hqe, hq⟩ := ih (Valuation.reorder h1 σ) d' rfl hd'
          exact ⟨q, hqe, hq⟩

theorem pattern_left_factorE {Γ : Context} {e : Expression} {T T' : DataType}
    (d : PureDerivation [] Γ (e ▹ .left T T') (T ⊕ T')) :
    ∃ (q : Pattern T), q.e = e ∧
      Matrix.conjTranspose (PureMatrix d .nil) * PureMatrix d .nil
        = Matrix.conjTranspose (Pattern.left T T' q).mat * (Pattern.left T T' q).mat :=
  pattern_left_factorE_aux d.depth .nil d rfl (le_refl _)

theorem pattern_right_factorE {Γ : Context} {e : Expression} {T T' : DataType}
    (d : PureDerivation [] Γ (e ▹ .right T T') (T ⊕ T')) :
    ∃ (q : Pattern T'), q.e = e ∧
      Matrix.conjTranspose (PureMatrix d .nil) * PureMatrix d .nil
        = Matrix.conjTranspose (Pattern.right T T' q).mat * (Pattern.right T T' q).mat :=
  pattern_right_factorE_aux d.depth .nil d rfl (le_refl _)

theorem pattern_left_factor' {T T' : DataType} (p : Pattern (T ⊕ T')) (e₀ : Expression)
    (he : p.e = (e₀ ▹ .left T T')) :
    ∃ q : Pattern T, q.e = e₀ ∧
      Matrix.conjTranspose p.mat * p.mat
        = Matrix.conjTranspose (Pattern.left T T' q).mat * (Pattern.left T T' q).mat := by
  obtain ⟨Γ, e, d⟩ := p
  simp only at he
  cases he
  exact pattern_left_factorE d

theorem patternSum_left_lift {T T' : DataType} :
    ∀ (es : List Expression) (ps : List (Pattern (T ⊕ T'))),
      ps.map (·.e) = es.map (· ▹ .left T T') →
      ∃ qs : List (Pattern T), qs.map (·.e) = es ∧
        patternSum ps = patternSum (qs.map (Pattern.left T T')) := by
  intro es
  induction es with
  | nil =>
      intro ps h
      have h0 : ps.map (fun p => p.e) = [] := by simpa using h
      have hps : ps = [] := List.map_eq_nil_iff.mp h0
      subst hps
      exact ⟨[], rfl, rfl⟩
  | cons e₀ es' ih =>
      intro ps h
      cases ps with
      | nil => simp at h
      | cons p ps' =>
          simp only [List.map_cons] at h
          obtain ⟨hp, hps⟩ := List.cons.inj h
          obtain ⟨q, hqe, hq⟩ := pattern_left_factor' p e₀ hp
          obtain ⟨qs, hqmap, hqsum⟩ := ih ps' hps
          refine ⟨q :: qs, ?_, ?_⟩
          · simp [hqe, hqmap]
          · simp only [patternSum, List.map_cons, List.sum_cons]
            rw [hq]
            change (Pattern.left T T' q).mat.conjTranspose * (Pattern.left T T' q).mat + patternSum ps'
              = (Pattern.left T T' q).mat.conjTranspose * (Pattern.left T T' q).mat
                + patternSum (qs.map (Pattern.left T T'))
            rw [hqsum]



theorem pattern_right_factor' {T T' : DataType} (p : Pattern (T ⊕ T')) (e₀ : Expression)
    (he : p.e = (e₀ ▹ .right T T')) :
    ∃ q : Pattern T', q.e = e₀ ∧
      Matrix.conjTranspose p.mat * p.mat
        = Matrix.conjTranspose (Pattern.right T T' q).mat * (Pattern.right T T' q).mat := by
  obtain ⟨Γ, e, d⟩ := p
  simp only at he
  cases he
  exact pattern_right_factorE d

theorem patternSum_right_lift {T T' : DataType} :
    ∀ (es : List Expression) (ps : List (Pattern (T ⊕ T'))),
      ps.map (·.e) = es.map (· ▹ .right T T') →
      ∃ qs : List (Pattern T'), qs.map (·.e) = es ∧
        patternSum ps = patternSum (qs.map (Pattern.right T T')) := by
  intro es
  induction es with
  | nil =>
      intro ps h
      have h0 : ps.map (fun p => p.e) = [] := by simpa using h
      have hps : ps = [] := List.map_eq_nil_iff.mp h0
      subst hps
      exact ⟨[], rfl, rfl⟩
  | cons e₀ es' ih =>
      intro ps h
      cases ps with
      | nil => simp at h
      | cons p ps' =>
          simp only [List.map_cons] at h
          obtain ⟨hp, hps⟩ := List.cons.inj h
          obtain ⟨q, hqe, hq⟩ := pattern_right_factor' p e₀ hp
          obtain ⟨qs, hqmap, hqsum⟩ := ih ps' hps
          refine ⟨q :: qs, ?_, ?_⟩
          · simp [hqe, hqmap]
          · simp only [patternSum, List.map_cons, List.sum_cons]
            rw [hq]
            change (Pattern.right T T' q).mat.conjTranspose * (Pattern.right T T' q).mat + patternSum ps'
              = (Pattern.right T T' q).mat.conjTranspose * (Pattern.right T T' q).mat
                + patternSum (qs.map (Pattern.right T T'))
            rw [hqsum]

theorem patternSum_sum_lift {T T' : DataType} :
    ∀ (es₁ es₂ : List Expression) (ps : List (Pattern (T ⊕ T'))),
      ps.map (·.e) = es₁.map (· ▹ .left T T') ++ es₂.map (· ▹ .right T T') →
      ∃ (qs₁ : List (Pattern T)) (qs₂ : List (Pattern T')),
        qs₁.map (·.e) = es₁ ∧ qs₂.map (·.e) = es₂ ∧
        patternSum ps = patternSum (qs₁.map (Pattern.left T T') ++ qs₂.map (Pattern.right T T')) := by
  intro es₁
  induction es₁ with
  | nil =>
      intro es₂ ps h
      simp only [List.map_nil, List.nil_append] at h
      obtain ⟨qs₂, hmap, hsum⟩ := patternSum_right_lift es₂ ps h
      refine ⟨[], qs₂, rfl, hmap, ?_⟩
      simpa using hsum
  | cons e₀ es₁' ih =>
      intro es₂ ps h
      cases ps with
      | nil => simp at h
      | cons p ps' =>
          simp only [List.map_cons, List.cons_append] at h
          obtain ⟨hp, hps⟩ := List.cons.inj h
          obtain ⟨q, hqe, hq⟩ := pattern_left_factor' p e₀ hp
          obtain ⟨qs₁, qs₂, hmap₁, hmap₂, hsum⟩ := ih es₂ ps' hps
          refine ⟨q :: qs₁, qs₂, by simp [hqe, hmap₁], hmap₂, ?_⟩
          simp only [patternSum, List.map_cons, List.sum_cons]
          rw [hq]
          change (Pattern.left T T' q).mat.conjTranspose * (Pattern.left T T' q).mat
              + patternSum ps'
            = (Pattern.left T T' q).mat.conjTranspose * (Pattern.left T T' q).mat
              + patternSum (qs₁.map (Pattern.left T T') ++ qs₂.map (Pattern.right T T'))
          rw [hsum]



theorem spanningSum_sem {T T' : DataType} (es₁ es₂ : List Expression)
    (ih1 : ∀ ps : List (Pattern T), ps.map (·.e) = es₁ → patternSum ps = 1)
    (ih2 : ∀ ps : List (Pattern T'), ps.map (·.e) = es₂ → patternSum ps = 1)
    (ps : List (Pattern (T ⊕ T')))
    (hps : ps.map (·.e) = es₁.map (· ▹ .left T T') ++ es₂.map (· ▹ .right T T')) :
    patternSum ps = 1 := by
  obtain ⟨qs₁, qs₂, hmap₁, hmap₂, hsum⟩ := patternSum_sum_lift es₁ es₂ ps hps
  rw [hsum]
  exact spanningSum_resolution T T' qs₁ qs₂ (ih1 qs₁ hmap₁) (ih2 qs₂ hmap₂)



theorem patternSum_pairs_of_one {T T' : DataType} (qs : List (Pattern T))
    (inner : Pattern T → List (Pattern T'))
    (h : ∀ q, patternSum (inner q) = 1)
    (hgf : ∀ q q', Context.WellFormed (q.Γ ++ q'.Γ)) :
    patternSum (qs.flatMap (fun q => (inner q).map (fun q' => Pattern.pair q q' (hgf q q'))))
      = (Matrix.kroneckerMap (· * ·) (patternSum qs) (1 : Matrix (Value T') (Value T') ℂ)).submatrix
          (Value.unpairEquiv T T') (Value.unpairEquiv T T') := by
  induction qs with
  | nil =>
      simp only [List.flatMap_nil]
      ext i j; simp [patternSum]
  | cons q qs ih =>
      rw [List.flatMap_cons, patternSum_append, pairSum_fixed q (inner q) (hgf q)]
      rw [h q]
      rw [ih]
      rw [show patternSum (q :: qs) = Matrix.conjTranspose q.mat * q.mat + patternSum qs from rfl]
      ext i j
      simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      ring

theorem spanningPair_resolution' {T T' : DataType} (qs : List (Pattern T))
    (inner : Pattern T → List (Pattern T'))
    (h : ∀ q, patternSum (inner q) = 1) (houter : patternSum qs = 1)
    (hgf : ∀ q q', Context.WellFormed (q.Γ ++ q'.Γ)) :
    patternSum (qs.flatMap (fun q => (inner q).map (fun q' => Pattern.pair q q' (hgf q q')))) = 1 := by
  rw [patternSum_pairs_of_one qs inner h hgf, houter]
  rw [show Matrix.kroneckerMap (· * ·) (1 : Matrix (Value T) (Value T) ℂ)
        (1 : Matrix (Value T') (Value T') ℂ) = 1 from Matrix.one_kronecker_one]
  ext i j
  simp [Matrix.submatrix_apply, Matrix.one_apply, (Value.unpairEquiv T T').injective.eq_iff]



theorem Context.wellFormed_append {Γ₁ Γ₂ : Context}
    (h₁ : Context.WellFormed Γ₁) (h₂ : Context.WellFormed Γ₂)
    (hd : Context.Disjoint Γ₁ Γ₂) : Context.WellFormed (Γ₁ ++ Γ₂) :=
  Context.concatenation_well_formed_iff_disjoint.mpr ⟨h₁, h₂, hd⟩


def NonCtrl : Expression → Prop
  | .unit => True
  | .var _ => True
  | .pair e₁ e₂ => NonCtrl e₁ ∧ NonCtrl e₂
  | .coherentControl .. => False
  | .tryCatch _ _ => True
  | .application _ e => NonCtrl e

theorem Context.dom_append (Γ Δ : Context) :
    Context.dom (Γ ++ Δ) = Context.dom Γ ∪ Context.dom Δ := by
  simp [Context.dom, List.map_append, List.toFinset_append]

theorem pure_dom_subset_freeVariables_aux (n : Nat) :
    ∀ {Γ Δ : Context} {e : Expression} {T : DataType}
      (d : PureDerivation Γ Δ e T), d.depth ≤ n → NonCtrl e →
      Context.dom Δ ⊆ FreeVariables e := by
  induction n with
  | zero =>
      intro Γ Δ e T d hd hnc
      cases d with
      | hasTypeUnit h => simp
      | hasTypeCVar h => simp
      | hasTypeQVar h hx => simp [FreeVariables, Context.dom]
      | hasTypePurePair hΓ hΔ d0 d1 =>
          simp only [PureDerivation.depth] at hd; omega
      | hasTypeCtrl Γ0 Γ1 Δ0 Δ1 l e0 Tc Tr hWF dMix hO dB hE =>
          exact hnc.elim
      | hasTypePureApp df de =>
          simp only [PureDerivation.depth] at hd; omega
      | hasTypePurePerm hΓ hΔ d' h1 h2 =>
          simp only [PureDerivation.depth] at hd; omega
  | succ n ih =>
      intro Γ Δ e T d hd hnc
      cases d with
      | hasTypeUnit h => simp
      | hasTypeCVar h => simp
      | hasTypeQVar h hx => simp [FreeVariables, Context.dom]
      | hasTypePurePair hΓ hΔ d0 d1 =>
          simp only [PureDerivation.depth] at hd
          obtain ⟨hnc0, hnc1⟩ := hnc
          intro x hx
          simp only [FreeVariables, Finset.mem_union]
          rw [Context.dom_append] at hx
          rcases Finset.mem_union.mp hx with hx | hx1
          · rw [Context.dom_append] at hx
            rcases Finset.mem_union.mp hx with hx | hx0
            · refine Or.inl (ih d0 (by omega) hnc0 ?_)
              rw [Context.dom_append]
              exact Finset.mem_union.mpr (Or.inl hx)
            · refine Or.inl (ih d0 (by omega) hnc0 ?_)
              rw [Context.dom_append]
              exact Finset.mem_union.mpr (Or.inr hx0)
          · refine Or.inr (ih d1 (by omega) hnc1 ?_)
            rw [Context.dom_append]
            exact Finset.mem_union.mpr (Or.inr hx1)
      | hasTypeCtrl Γ0 Γ1 Δ0 Δ1 l e0 Tc Tr hWF dMix hO dB hE =>
          exact hnc.elim
      | hasTypePureApp df de =>
          simp only [PureDerivation.depth] at hd
          intro x hx
          exact ih de (by omega) hnc hx
      | hasTypePurePerm hΓ hΔ d' h1 h2 =>
          simp only [PureDerivation.depth] at hd
          intro x hx
          rw [← Context.permutation_preserves_dom h2] at hx
          exact ih d' (by omega) hnc hx



theorem Context.eq_nil_of_dom_subset_empty {Γ : Context} (h : Context.dom Γ ⊆ ∅) : Γ = [] := by
  cases Γ with
  | nil => rfl
  | cons b t =>
      exfalso
      have hb : b.1 ∈ Context.dom (b :: t) := by simp [Context.dom]
      have hmem := h hb
      simp at hmem



theorem pattern_pair_factor_aux (n : Nat) :
    ∀ {Γc Γ : Context} {e₀ e₁ : Expression} {T T' : DataType}
      (σ : Valuation Γc) (d : PureDerivation Γc Γ (#(e₀, e₁)) (T ⊗ T')),
      Γc = [] → d.depth ≤ n → NonCtrl e₀ → NonCtrl e₁ →
      Disjoint (FreeVariables e₀) (FreeVariables e₁) →
      ∃ (q₀ : Pattern T) (q₁ : Pattern T') (h : Context.WellFormed (q₀.Γ ++ q₁.Γ)),
        q₀.e = e₀ ∧ q₁.e = e₁ ∧
        Matrix.conjTranspose (PureMatrix d σ) * PureMatrix d σ
          = Matrix.conjTranspose (Pattern.pair q₀ q₁ h).mat * (Pattern.pair q₀ q₁ h).mat := by
  induction n with
  | zero =>
      intro Γc Γ e₀ e₁ T T' σ d hΓc hd hnc0 hnc1 hdisj
      cases d with
      | hasTypePurePair hΓ hΔ d₀ d₁ =>
          simp only [PureDerivation.depth] at hd; omega
      | hasTypePurePerm hΓw hΔw d' h1 h2 =>
          simp only [PureDerivation.depth] at hd; omega
  | succ n ih =>
      intro Γc Γ e₀ e₁ T T' σ d hΓc hd hnc0 hnc1 hdisj
      cases d with
      | hasTypePurePair hΓ hΔ d₀ d₁ =>
          rename_i Δ Δ₀ Δ₁
          have hsub0 : Context.dom Δ ⊆ FreeVariables e₀ := by
            intro x hx
            apply pure_dom_subset_freeVariables_aux d₀.depth d₀ (le_refl _) hnc0
            rw [Context.dom_append]
            exact Finset.mem_union.mpr (Or.inl hx)
          have hsub1 : Context.dom Δ ⊆ FreeVariables e₁ := by
            intro x hx
            apply pure_dom_subset_freeVariables_aux d₁.depth d₁ (le_refl _) hnc1
            rw [Context.dom_append]
            exact Finset.mem_union.mpr (Or.inl hx)
          have hsub : Context.dom Δ ⊆ ∅ := by
            intro x hx
            exact False.elim ((Finset.disjoint_left.mp hdisj) (hsub0 hx) (hsub1 hx))
          have hΔnil : Δ = [] := Context.eq_nil_of_dom_subset_empty hsub
          subst hΔnil
          subst hΓc
          cases σ
          exact ⟨⟨Δ₀, e₀, d₀⟩, ⟨Δ₁, e₁, d₁⟩, hΔ, rfl, rfl, rfl⟩
      | hasTypePurePerm hΓw hΔw d' h1 h2 =>
          simp only [PureDerivation.depth] at hd
          have h0 : _ = ([] : Context) := List.Perm.eq_nil (hΓc ▸ h1)
          subst h0
          rw [PureMatrix_hasTypePurePerm]
          rw [reindexMatrix_conjTranspose_mul]
          have hd' : d'.depth ≤ n := by omega
          obtain ⟨q₀, q₁, h, hq0, hq1, hq⟩ := ih (Valuation.reorder h1 σ) d' rfl hd' hnc0 hnc1 hdisj
          exact ⟨q₀, q₁, h, hq0, hq1, hq⟩

end Qunity

namespace Qunity

theorem pattern_pair_factor {T T' : DataType} (p : Pattern (T ⊗ T')) (e₀ e₁ : Expression)
    (he : p.e = #(e₀, e₁))
    (hnc0 : NonCtrl e₀) (hnc1 : NonCtrl e₁)
    (hdisj : Disjoint (FreeVariables e₀) (FreeVariables e₁)) :
    ∃ (q₀ : Pattern T) (q₁ : Pattern T') (h : Context.WellFormed (q₀.Γ ++ q₁.Γ)),
      q₀.e = e₀ ∧ q₁.e = e₁ ∧
      Matrix.conjTranspose p.mat * p.mat
        = Matrix.conjTranspose (Pattern.pair q₀ q₁ h).mat * (Pattern.pair q₀ q₁ h).mat := by
  obtain ⟨Γ, e, d⟩ := p
  simp only at he
  cases he
  exact pattern_pair_factor_aux d.depth .nil d rfl (le_refl _) hnc0 hnc1 hdisj



inductive SpanD : DataType → Expression → Prop
  | unit : SpanD .unit .unit
  | var (T : DataType) (x : Variable) : SpanD T (.var x)
  | pair {T₀ T₁ : DataType} {e₀ e₁ : Expression} :
      SpanD T₀ e₀ → SpanD T₁ e₁ →
      Disjoint (FreeVariables e₀) (FreeVariables e₁) →
      SpanD (T₀ ⊗ T₁) (#(e₀, e₁))
  | left {T T' : DataType} {e : Expression} :
      SpanD T e → SpanD (T ⊕ T') (e ▹ .left T T')
  | right {T T' : DataType} {e : Expression} :
      SpanD T' e → SpanD (T ⊕ T') (e ▹ .right T T')

theorem SpanD.nonCtrl {T : DataType} {e : Expression} (h : SpanD T e) : NonCtrl e :=
  SpanD.rec (motive := fun _ e _ => NonCtrl e)
    trivial
    (fun _ _ => trivial)
    (fun _ _ _ ih0 ih1 => ⟨ih0, ih1⟩)
    (fun _ ih => ih)
    (fun _ ih => ih)
    h

theorem mulL_term {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (M : Matrix X Y ℂ) (L : Matrix Y Z ℂ) :
    Matrix.conjTranspose (M * L) * (M * L)
      = Matrix.conjTranspose L * (Matrix.conjTranspose M * M) * L := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]


theorem pairTerm_raw {T0 T1 : DataType} {e0 e1 : Expression} {Δ0 Δ1 : Context}
    (hΔ : Context.WellFormed ([] ++ Δ0 ++ Δ1))
    (d0 : PureDerivation [] ([] ++ Δ0) e0 T0)
    (d1 : PureDerivation [] ([] ++ Δ1) e1 T1) :
    Matrix.conjTranspose
        (PureMatrix (.hasTypePurePair (Γ := []) (T₀ := T0) (T₁ := T1)
          (Δ := []) (Δ₀ := Δ0) (Δ₁ := Δ1) .nil hΔ d0 d1) .nil)
      * PureMatrix (.hasTypePurePair (Γ := []) (T₀ := T0) (T₁ := T1)
          (Δ := []) (Δ₀ := Δ0) (Δ₁ := Δ1) .nil hΔ d0 d1) .nil
      = (Matrix.kroneckerMap (· * ·)
          (Matrix.conjTranspose (PureMatrix d0 .nil) * PureMatrix d0 .nil)
          (Matrix.conjTranspose (PureMatrix d1 .nil) * PureMatrix d1 .nil)).submatrix
          (Value.unpairEquiv T0 T1) (Value.unpairEquiv T0 T1) := by
  let q0 : Pattern T0 := ⟨Δ0, e0, d0⟩
  let q1 : Pattern T1 := ⟨Δ1, e1, d1⟩
  have h := pairTerm_tensor q0 q1 hΔ
  simpa [q0, q1, Pattern.pair, Pattern.mat] using h

theorem pattern_term_expr_aux (n : Nat) :
    ∀ {T : DataType} {e : Expression} (h : SpanD T e)
      {Γc Γc' Γp Γq : Context} (σ : Valuation Γc) (σ' : Valuation Γc')
      (p : PureDerivation Γc Γp e T) (q : PureDerivation Γc' Γq e T),
      Γc = [] → Γc' = [] → p.depth + q.depth ≤ n →
      Matrix.conjTranspose (PureMatrix p σ) * PureMatrix p σ
        = Matrix.conjTranspose (PureMatrix q σ') * PureMatrix q σ' := by
  induction n with
  | zero =>
      intro T e h Γc Γc' Γp Γq σ σ' p q hp hq hsum
      cases h with
      | unit => rw [pureUnit_isometry p σ hp, pureUnit_isometry q σ' hq]
      | var T x => rw [pureQVar_isometry p σ hp, pureQVar_isometry q σ' hq]
      | pair h0 h1 hd => cases p <;> simp only [PureDerivation.depth] at hsum <;> omega
      | left h0 => cases p <;> simp only [PureDerivation.depth] at hsum <;> omega
      | right h0 => cases p <;> simp only [PureDerivation.depth] at hsum <;> omega
  | succ n ih =>
      intro T e h Γc Γc' Γp Γq σ σ' p q hp hq hsum
      cases h with
      | unit => rw [pureUnit_isometry p σ hp, pureUnit_isometry q σ' hq]
      | var T x => rw [pureQVar_isometry p σ hp, pureQVar_isometry q σ' hq]
      | pair h0 h1 hdisj =>
          rename_i T0 T1 e0 e1
          cases p with
          | hasTypePurePair hΓ hΔ pd0 pd1 =>
              rename_i Δp Δp0 Δp1
              have hsub0 : Context.dom Δp ⊆ FreeVariables e0 := by
                intro z hz
                apply pure_dom_subset_freeVariables_aux pd0.depth pd0 (le_refl _) (SpanD.nonCtrl h0)
                rw [Context.dom_append]; exact Finset.mem_union.mpr (Or.inl hz)
              have hsub1 : Context.dom Δp ⊆ FreeVariables e1 := by
                intro z hz
                apply pure_dom_subset_freeVariables_aux pd1.depth pd1 (le_refl _) (SpanD.nonCtrl h1)
                rw [Context.dom_append]; exact Finset.mem_union.mpr (Or.inl hz)
              have hsub : Context.dom Δp ⊆ ∅ := by
                intro z hz
                exact False.elim ((Finset.disjoint_left.mp hdisj) (hsub0 hz) (hsub1 hz))
              have hpnil : Δp = [] := Context.eq_nil_of_dom_subset_empty hsub
              subst hpnil
              cases q with
              | hasTypePurePair hΓ' hΔ' qd0 qd1 =>
                  rename_i Δq Δq0 Δq1
                  have hq0 : Context.dom Δq ⊆ FreeVariables e0 := by
                    intro z hz
                    apply pure_dom_subset_freeVariables_aux qd0.depth qd0 (le_refl _) (SpanD.nonCtrl h0)
                    rw [Context.dom_append]; exact Finset.mem_union.mpr (Or.inl hz)
                  have hq1 : Context.dom Δq ⊆ FreeVariables e1 := by
                    intro z hz
                    apply pure_dom_subset_freeVariables_aux qd1.depth qd1 (le_refl _) (SpanD.nonCtrl h1)
                    rw [Context.dom_append]; exact Finset.mem_union.mpr (Or.inl hz)
                  have hqe : Context.dom Δq ⊆ ∅ := by
                    intro z hz
                    exact False.elim ((Finset.disjoint_left.mp hdisj) (hq0 hz) (hq1 hz))
                  have hqnil : Δq = [] := Context.eq_nil_of_dom_subset_empty hqe
                  subst hqnil
                  subst hp; subst hq; cases σ; cases σ'
                  rw [pairTerm_raw hΔ pd0 pd1, pairTerm_raw hΔ' qd0 qd1]
                  have e0' : Matrix.conjTranspose (PureMatrix pd0 .nil) * PureMatrix pd0 .nil
                      = Matrix.conjTranspose (PureMatrix qd0 .nil) * PureMatrix qd0 .nil :=
                    ih h0 .nil .nil pd0 qd0 rfl rfl (by
                      simp only [PureDerivation.depth] at hsum ⊢; omega)
                  have e1' : Matrix.conjTranspose (PureMatrix pd1 .nil) * PureMatrix pd1 .nil
                      = Matrix.conjTranspose (PureMatrix qd1 .nil) * PureMatrix qd1 .nil :=
                    ih h1 .nil .nil pd1 qd1 rfl rfl (by
                      simp only [PureDerivation.depth] at hsum ⊢; omega)
                  rw [e0', e1']
              | hasTypePurePerm hΓw hΔw qd' h1q h2q =>
                  simp only [PureDerivation.depth] at hsum
                  have h0q : _ = ([] : Context) := List.Perm.eq_nil (hq ▸ h1q)
                  subst h0q
                  rw [PureMatrix_hasTypePurePerm, reindexMatrix_conjTranspose_mul]
                  exact ih (SpanD.pair h0 h1 hdisj) σ (Valuation.reorder h1q σ')
                    (.hasTypePurePair hΓ hΔ pd0 pd1) qd' hp rfl (by simp only [PureDerivation.depth] at hsum ⊢; omega)
          | hasTypePurePerm hΓw hΔw pd' h1p h2p =>
              simp only [PureDerivation.depth] at hsum
              have h0p : _ = ([] : Context) := List.Perm.eq_nil (hp ▸ h1p)
              subst h0p
              rw [PureMatrix_hasTypePurePerm, reindexMatrix_conjTranspose_mul]
              exact ih (SpanD.pair h0 h1 hdisj) (Valuation.reorder h1p σ) σ'
                pd' q rfl hq (by omega)
      | left h0 =>
          rename_i T0 T1 e0
          cases p with
          | hasTypePureApp df de =>
              cases df with
              | hasTypeLeft =>
                  cases q with
                  | hasTypePureApp df' qe =>
                      cases df' with
                      | hasTypeLeft =>
                          subst hp; subst hq; cases σ; cases σ'
                          simp only [pureMatrix_pureApp, coherentMatrix_left]
                          have heq : Matrix.conjTranspose (PureMatrix de .nil) * PureMatrix de .nil
                              = Matrix.conjTranspose (PureMatrix qe .nil) * PureMatrix qe .nil :=
                            ih h0 .nil .nil de qe rfl rfl (by
                              simp only [PureDerivation.depth] at hsum ⊢; omega)
                          have hL : (PureMatrix de .nil * leftMatrix T0 T1).conjTranspose
                              * (PureMatrix de .nil * leftMatrix T0 T1)
                              = Matrix.conjTranspose (leftMatrix T0 T1)
                                * ((PureMatrix de .nil).conjTranspose * PureMatrix de .nil)
                                * leftMatrix T0 T1 := mulL_term (PureMatrix de .nil) (leftMatrix T0 T1)
                          have hL' : (PureMatrix qe .nil * leftMatrix T0 T1).conjTranspose
                              * (PureMatrix qe .nil * leftMatrix T0 T1)
                              = Matrix.conjTranspose (leftMatrix T0 T1)
                                * ((PureMatrix qe .nil).conjTranspose * PureMatrix qe .nil)
                                * leftMatrix T0 T1 := mulL_term (PureMatrix qe .nil) (leftMatrix T0 T1)
                          rw [hL, hL', heq]
                  | hasTypePurePerm hΓw hΔw qd' h1q h2q =>
                      simp only [PureDerivation.depth] at hsum
                      have h0q : _ = ([] : Context) := List.Perm.eq_nil (hq ▸ h1q)
                      subst h0q
                      rw [PureMatrix_hasTypePurePerm, reindexMatrix_conjTranspose_mul]
                      exact ih (SpanD.left h0) σ (Valuation.reorder h1q σ')
                        (.hasTypePureApp .hasTypeLeft de) qd' hp rfl
                          (by simp only [PureDerivation.depth] at hsum ⊢; omega)
          | hasTypePurePerm hΓw hΔw pd' h1p h2p =>
              simp only [PureDerivation.depth] at hsum
              have h0p : _ = ([] : Context) := List.Perm.eq_nil (hp ▸ h1p)
              subst h0p
              rw [PureMatrix_hasTypePurePerm, reindexMatrix_conjTranspose_mul]
              exact ih (SpanD.left h0) (Valuation.reorder h1p σ) σ' pd' q rfl hq (by omega)
      | right h0 =>
          rename_i T0 T1 e0
          cases p with
          | hasTypePureApp df de =>
              cases df with
              | hasTypeRight =>
                  cases q with
                  | hasTypePureApp df' qe =>
                      cases df' with
                      | hasTypeRight =>
                          subst hp; subst hq; cases σ; cases σ'
                          simp only [pureMatrix_pureApp, coherentMatrix_right]
                          have heq : Matrix.conjTranspose (PureMatrix de .nil) * PureMatrix de .nil
                              = Matrix.conjTranspose (PureMatrix qe .nil) * PureMatrix qe .nil :=
                            ih h0 .nil .nil de qe rfl rfl (by
                              simp only [PureDerivation.depth] at hsum ⊢; omega)
                          have hL : (PureMatrix de .nil * rightMatrix T0 T1).conjTranspose
                              * (PureMatrix de .nil * rightMatrix T0 T1)
                              = Matrix.conjTranspose (rightMatrix T0 T1)
                                * ((PureMatrix de .nil).conjTranspose * PureMatrix de .nil)
                                * rightMatrix T0 T1 := mulL_term (PureMatrix de .nil) (rightMatrix T0 T1)
                          have hL' : (PureMatrix qe .nil * rightMatrix T0 T1).conjTranspose
                              * (PureMatrix qe .nil * rightMatrix T0 T1)
                              = Matrix.conjTranspose (rightMatrix T0 T1)
                                * ((PureMatrix qe .nil).conjTranspose * PureMatrix qe .nil)
                                * rightMatrix T0 T1 := mulL_term (PureMatrix qe .nil) (rightMatrix T0 T1)
                          rw [hL, hL', heq]
                  | hasTypePurePerm hΓw hΔw qd' h1q h2q =>
                      simp only [PureDerivation.depth] at hsum
                      have h0q : _ = ([] : Context) := List.Perm.eq_nil (hq ▸ h1q)
                      subst h0q
                      rw [PureMatrix_hasTypePurePerm, reindexMatrix_conjTranspose_mul]
                      exact ih (SpanD.right h0) σ (Valuation.reorder h1q σ')
                        (.hasTypePureApp .hasTypeRight de) qd' hp rfl
                          (by simp only [PureDerivation.depth] at hsum ⊢; omega)
          | hasTypePurePerm hΓw hΔw pd' h1p h2p =>
              simp only [PureDerivation.depth] at hsum
              have h0p : _ = ([] : Context) := List.Perm.eq_nil (hp ▸ h1p)
              subst h0p
              rw [PureMatrix_hasTypePurePerm, reindexMatrix_conjTranspose_mul]
              exact ih (SpanD.right h0) (Valuation.reorder h1p σ) σ' pd' q rfl hq (by omega)

end Qunity

namespace Qunity

theorem pattern_term_expr {T : DataType} (p q : Pattern T) (he : p.e = q.e)
    (h : SpanD T p.e) :
    Matrix.conjTranspose p.mat * p.mat = Matrix.conjTranspose q.mat * q.mat := by
  obtain ⟨Γp, ep, dp⟩ := p
  obtain ⟨Γq, eq, dq⟩ := q
  simp only at he
  subst eq
  exact pattern_term_expr_aux (dp.depth + dq.depth) h .nil .nil dp dq rfl rfl (le_refl _)

theorem pattern_term_expr' {T : DataType} (e : Expression) (h : SpanD T e)
    (p q : Pattern T) (hp : p.e = e) (hq : q.e = e) :
    Matrix.conjTranspose p.mat * p.mat = Matrix.conjTranspose q.mat * q.mat := by
  obtain ⟨Γp, ep, dp⟩ := p
  obtain ⟨Γq, eq, dq⟩ := q
  simp only at hp hq
  subst hp; subst hq
  exact pattern_term_expr_aux (dp.depth + dq.depth) h .nil .nil dp dq rfl rfl (le_refl _)

theorem patternSum_pair_group {T T' : DataType} (e : Expression) (hout : SpanD T e)
    (q : Pattern T) (hq : q.e = e) :
    ∀ (e's : List Expression) (ps : List (Pattern (T ⊗ T'))),
      (∀ e' ∈ e's, NonCtrl e') →
      (∀ e' ∈ e's, Disjoint (FreeVariables e) (FreeVariables e')) →
      ps.map (·.e) = e's.map (fun e' => #(e, e')) →
      ∃ (qs' : List (Pattern T')), qs'.map (·.e) = e's ∧
        patternSum ps = (Matrix.kroneckerMap (· * ·) (Matrix.conjTranspose q.mat * q.mat)
          (patternSum qs')).submatrix (Value.unpairEquiv T T') (Value.unpairEquiv T T') := by
  intro e's
  induction e's with
  | nil =>
      intro ps _ _ hps
      have h0 : ps.map (fun p => p.e) = [] := by simpa using hps
      have hps0 : ps = [] := List.map_eq_nil_iff.mp h0
      subst hps0
      refine ⟨[], rfl, ?_⟩
      simp only [patternSum, List.map_nil, List.sum_nil]
      ext i j
      simp [Matrix.kroneckerMap_apply]
  | cons e' e's ih =>
      intro ps hnc hdisj hps
      cases ps with
      | nil => simp at hps
      | cons p ps' =>
          simp only [List.map_cons] at hps
          obtain ⟨hp, hps'⟩ := List.cons.inj hps
          obtain ⟨q0, q1, hqq, hq0, hq1, hterm⟩ :=
            pattern_pair_factor p e e' hp (SpanD.nonCtrl hout) (hnc e' (by simp))
              (hdisj e' (by simp))
          have hq0eq : Matrix.conjTranspose q0.mat * q0.mat
              = Matrix.conjTranspose q.mat * q.mat :=
            pattern_term_expr' e hout q0 q hq0 hq
          obtain ⟨qs'', hmap, hsum⟩ :=
            ih ps' (fun e2 he2 => hnc e2 (List.mem_cons_of_mem e' he2))
              (fun e2 he2 => hdisj e2 (List.mem_cons_of_mem e' he2)) hps'
          refine ⟨q1 :: qs'', by simp [hq1, hmap], ?_⟩
          have hpterm : Matrix.conjTranspose p.mat * p.mat
              = (Matrix.kroneckerMap (· * ·) (Matrix.conjTranspose q.mat * q.mat)
                  (Matrix.conjTranspose q1.mat * q1.mat)).submatrix
                  (Value.unpairEquiv T T') (Value.unpairEquiv T T') := by
            rw [hterm, pairTerm_tensor q0 q1 hqq, hq0eq]
          change Matrix.conjTranspose p.mat * p.mat + patternSum ps' = _
          rw [hpterm, hsum]
          rw [show patternSum (q1 :: qs'') =
              Matrix.conjTranspose q1.mat * q1.mat + patternSum qs'' from rfl]
          ext i j
          simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
          ring

theorem Finset.subset_foldl_union_mono {β : Type*} [DecidableEq β]
    (l : List (Finset β)) {s t : Finset β} (h : s ⊆ t) :
    s ⊆ l.foldl (· ∪ ·) t := by
  induction l generalizing t with
  | nil => simpa using h
  | cons a l ih =>
      rw [List.foldl_cons]
      exact ih (fun x hx => Finset.mem_union_left _ (h hx))

theorem Finset.foldl_union_mono {β : Type*} [DecidableEq β]
    (l : List (Finset β)) {t₁ t₂ : Finset β} (h : t₁ ⊆ t₂) :
    l.foldl (· ∪ ·) t₁ ⊆ l.foldl (· ∪ ·) t₂ := by
  induction l generalizing t₁ t₂ with
  | nil => simpa using h
  | cons a l ih =>
      rw [List.foldl_cons, List.foldl_cons]
      exact ih (fun x hx => by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ (h hx)
        · exact Finset.mem_union_right _ hx)

theorem Finset.subset_foldl_union {β : Type*} [DecidableEq β]
    (l : List (Finset β)) :
    ∀ a ∈ l, a ⊆ l.foldl (· ∪ ·) ∅ := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons b l' ih =>
      intro a ha
      rw [List.mem_cons] at ha
      rw [List.foldl_cons]
      rcases ha with rfl | ha
      · exact Finset.subset_foldl_union_mono l' Finset.subset_union_right
      · exact fun x hx => Finset.foldl_union_mono l' Finset.subset_union_left (ih a ha hx)

theorem Spanning.spanD {T : DataType} {es : List Expression} (h : Spanning T es) :
    ∀ e ∈ es, SpanD T e := by
  induction h with
  | spanningVoid => intro e he; simp at he
  | spanningUnit => intro e he; simp at he; subst he; exact SpanD.unit
  | spanningVar => intro e he; simp at he; subst he; exact SpanD.var _ _
  | @spanningSum T T' es e's _ _ ih1 ih2 =>
      intro e he
      simp only [List.mem_append, List.mem_map] at he
      rcases he with ⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩
      · exact SpanD.left (ih1 e0 he0)
      · exact SpanD.right (ih2 e0 he0)
  | @spanningPair T T' l _ _ h3 ih1 ih2 =>
      intro e he
      rw [List.mem_flatMap] at he
      obtain ⟨⟨ei, l'⟩, hl, he'⟩ := he
      rw [List.mem_map] at he'
      obtain ⟨e', he', rfl⟩ := he'
      refine SpanD.pair (ih1 ei (List.mem_map.mpr ⟨(ei, l'), hl, rfl⟩))
        (ih2 ei l' hl e' he') ?_
      exact Finset.disjoint_left.mpr (fun x hx hx' =>
        (Finset.disjoint_left.mp (h3 ei l' hl)) hx
          (Finset.subset_foldl_union (FreeVariables <$> l') (FreeVariables e') (List.mem_map.mpr ⟨e', he', rfl⟩) hx'))
  | @spanningPerm T es e's _ hperm ih =>
      intro e he
      exact ih e (hperm.mem_iff.mpr he)

theorem isEmpty_of_zero_eq_one {X : Type*} [Fintype X] [DecidableEq X]
    (h : (0 : Matrix X X ℂ) = 1) : IsEmpty X := by
  by_contra hne
  rw [not_isEmpty_iff] at hne
  obtain ⟨x⟩ := hne
  have hxx := congrFun (congrFun h x) x
  simp at hxx

theorem List.map_eq_append_split {α β : Type*} (f : α → β) :
    ∀ (A : List β) (ps : List α) (B : List β),
      ps.map f = A ++ B →
      ∃ ps1 ps2 : List α, ps = ps1 ++ ps2 ∧ ps1.map f = A ∧ ps2.map f = B := by
  intro A
  induction A with
  | nil =>
      intro ps B h
      exact ⟨[], ps, by simp, by simp, by simpa using h⟩
  | cons a A ih =>
      intro ps B h
      cases ps with
      | nil => simp at h
      | cons p ps' =>
          simp only [List.map_cons, List.cons_append] at h
          obtain ⟨hp, hps⟩ := List.cons.inj h
          obtain ⟨ps1, ps2, hsplit, h1, h2⟩ := ih ps' B hps
          exact ⟨p :: ps1, ps2, by simp [hsplit], by simp [hp, h1], h2⟩

theorem patternSum_eq_one_of_isEmpty {T T' : DataType} [IsEmpty (Value T)]
    (ps : List (Pattern (T ⊗ T'))) : patternSum ps = 1 := by
  ext i j
  cases i with
  | pair v _ => exact isEmptyElim v

theorem patternSum_pairs_decomp_nonempty {T T' : DataType} :
    ∀ (l : List (Expression × List Expression)) (ps : List (Pattern (T ⊗ T'))),
      (∀ (e : Expression) (l' : List Expression), (e, l') ∈ l → SpanD T e) →
      (∀ (e : Expression) (l' : List Expression), (e, l') ∈ l → ∀ e' ∈ l', NonCtrl e') →
      (∀ (e : Expression) (l' : List Expression), (e, l') ∈ l →
        ∀ e' ∈ l', Disjoint (FreeVariables e) (FreeVariables e')) →
      (∀ (e : Expression) (l' : List Expression), (e, l') ∈ l →
        ∀ inner : List (Pattern T'), inner.map (·.e) = l' → patternSum inner = 1) →
      (∀ (e : Expression) (l' : List Expression), (e, l') ∈ l → l' ≠ []) →
      ps.map (·.e) = l.flatMap (fun (e, l') => l'.map (fun e' => #(e, e'))) →
      ∃ qs : List (Pattern T), qs.map (·.e) = l.map Prod.fst ∧
        patternSum ps = (Matrix.kroneckerMap (· * ·) (patternSum qs)
          (1 : Matrix (Value T') (Value T') ℂ)).submatrix
          (Value.unpairEquiv T T') (Value.unpairEquiv T T') := by
  intro l
  induction l with
  | nil =>
      intro ps _ _ _ _ _ hps
      have h0 : ps.map (fun p => p.e) = [] := by simpa using hps
      have hps0 : ps = [] := List.map_eq_nil_iff.mp h0
      subst hps0
      refine ⟨[], rfl, ?_⟩
      simp only [patternSum, List.map_nil, List.sum_nil, List.map]
      ext i j
      simp [Matrix.kroneckerMap_apply]
  | cons hd tl ih =>
      intro ps hout hnc hdisj hinner hne hps
      obtain ⟨e0, l0'⟩ := hd
      simp only [List.flatMap_cons] at hps
      obtain ⟨ps0, ps1, hsplit, hmap0, hmap1⟩ :=
        List.map_eq_append_split (fun p : Pattern (T ⊗ T') => p.e) (l0'.map (fun e' => #(e0, e')))
          ps (tl.flatMap (fun (e, l') => l'.map (fun e' => #(e, e')))) (by simpa using hps)
      have hl0 : l0' ≠ [] := hne e0 l0' (by simp)
      cases l0' with
      | nil => exact absurd rfl hl0
      | cons e1 l0'' =>
          cases ps0 with
          | nil => simp at hmap0
          | cons p0 ps0' =>
              obtain ⟨hp0, hps0'⟩ := List.cons.inj (by simpa only [List.map_cons] using hmap0)
              obtain ⟨q0, q1, hqq, hq0, _, hterm⟩ :=
                pattern_pair_factor p0 e0 e1 hp0
                  (SpanD.nonCtrl (hout e0 (e1 :: l0'') (by simp)))
                  (hnc e0 (e1 :: l0'') (by simp) e1 (by simp))
                  (hdisj e0 (e1 :: l0'') (by simp) e1 (by simp))
              obtain ⟨inner, hinner_map, hinner_sum⟩ :=
                patternSum_pair_group e0 (hout e0 (e1 :: l0'') (by simp)) q0 hq0
                  (e1 :: l0'') (p0 :: ps0')
                  (fun e' he' => hnc e0 (e1 :: l0'') (by simp) e' he')
                  (fun e' he' => hdisj e0 (e1 :: l0'') (by simp) e' he')
                  hmap0
              have hinner1 : patternSum inner = 1 := hinner e0 (e1 :: l0'') (by simp) inner hinner_map
              obtain ⟨qs_tail, hqs_map, hqs_sum⟩ :=
                ih ps1 (fun e l' hmem => hout e l' (by simp [hmem]))
                  (fun e l' hmem => hnc e l' (by simp [hmem]))
                  (fun e l' hmem => hdisj e l' (by simp [hmem]))
                  (fun e l' hmem => hinner e l' (by simp [hmem]))
                  (fun e l' hmem => hne e l' (by simp [hmem])) hmap1
              refine ⟨q0 :: qs_tail, by simp [hq0, hqs_map], ?_⟩
              have hsplit_sum : patternSum ps = patternSum (p0 :: ps0') + patternSum ps1 := by
                rw [hsplit]; exact patternSum_append _ _
              rw [hsplit_sum, hinner_sum, hinner1, hqs_sum]
              rw [show patternSum (q0 :: qs_tail)
                  = Matrix.conjTranspose q0.mat * q0.mat + patternSum qs_tail from rfl]
              ext i j
              simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
                Value.unpairEquiv, Equiv.coe_fn_mk, Prod.mk.eta]
              ring

theorem patternSum_eq_one_of_isEmpty_right {T T' : DataType} [IsEmpty (Value T')]
    (ps : List (Pattern (T ⊗ T'))) : patternSum ps = 1 := by
  ext i j
  cases i with
  | pair _ v => exact isEmptyElim v


theorem spanning_sem {T : DataType} {es : List Expression} (h : Spanning T es) :
    ∀ ps : List (Pattern T), ps.map (·.e) = es → patternSum ps = 1 := by
  induction h with
  | spanningVoid => intro ps hps; exact spanningVoid_resolution ps hps
  | spanningUnit =>
      intro ps hps
      cases ps with
      | nil => simp at hps
      | cons p ps' =>
          simp only [List.map_cons] at hps
          obtain ⟨hp, hps'⟩ := List.cons.inj hps
          have h0 : ps' = [] := List.map_eq_nil_iff.mp hps'
          subst h0
          exact pattern_unit_resolution p hp
  | spanningVar =>
      intro ps hps
      cases ps with
      | nil => simp at hps
      | cons p ps' =>
          simp only [List.map_cons] at hps
          obtain ⟨hp, hps'⟩ := List.cons.inj hps
          have h0 : ps' = [] := List.map_eq_nil_iff.mp hps'
          subst h0
          exact pattern_qvar_resolution p hp
  | @spanningSum T0 es1 T1 es2 h1 h2 ih1 ih2 =>
      intro ps hps
      exact spanningSum_sem es1 es2 ih1 ih2 ps hps
  | spanningPerm h0 hperm ih =>
      intro ps hps
      exact spanningPerm_resolution hperm ih ps hps
  | spanningPair l h1 h2 h3 ih1 ih2 =>
      rename_i T0 T1
      intro ps hps
      by_cases hne : ∀ (e : Expression) (l' : List Expression), (e, l') ∈ l → l' ≠ []
      · obtain ⟨qs, hqs_map, hsum⟩ :=
          patternSum_pairs_decomp_nonempty l ps
            (fun e l' hmem => Spanning.spanD h1 e
              (List.mem_map.mpr ⟨(e, l'), hmem, rfl⟩))
            (fun e l' hmem e' he' =>
              SpanD.nonCtrl (Spanning.spanD (h2 e l' hmem) e' he'))
            (fun e l' hmem e' he' =>
              Finset.disjoint_left.mpr (fun x hx hx' =>
                (Finset.disjoint_left.mp (h3 e l' hmem)) hx
                  (Finset.subset_foldl_union (FreeVariables <$> l') (FreeVariables e')
                    (List.mem_map.mpr ⟨e', he', rfl⟩) hx')))
            (fun e l' hmem inner hinner_map => ih2 e l' hmem inner hinner_map)
            hne hps
        rw [hsum, ih1 qs hqs_map, Matrix.one_kronecker_one]
        ext i j
        simp [Matrix.submatrix_apply, Matrix.one_apply, (Value.unpairEquiv T0 T1).injective.eq_iff]
      · push_neg at hne
        obtain ⟨e, l', hmem, hl'⟩ := hne
        have h1e : patternSum ([] : List (Pattern T1)) = 1 :=
          ih2 e l' hmem [] (by simp [hl'])
        have hempty : IsEmpty (Value T1) := isEmpty_of_zero_eq_one h1e
        letI := hempty
        exact patternSum_eq_one_of_isEmpty_right ps

open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1000000

theorem patternSum_posSemidef {T : DataType} : ∀ ps : List (Pattern T),
    (patternSum ps).PosSemidef
  | [] => by
      simp only [patternSum, List.map_nil, List.sum_nil]
      exact Matrix.PosSemidef.zero
  | p :: ps => by
      simp only [patternSum, List.map_cons, List.sum_cons]
      have h1 : (Matrix.conjTranspose p.mat * p.mat).PosSemidef :=
        Matrix.posSemidef_conjTranspose_mul_self p.mat
      have h2 : (patternSum ps).PosSemidef := patternSum_posSemidef ps
      exact Matrix.PosSemidef.add h1 h2

theorem patternSum_cons_ge {T : DataType} (a : Pattern T) (ps : List (Pattern T)) :
    patternSum ps ≤ patternSum (a :: ps) := by
  simp only [patternSum, List.map_cons, List.sum_cons]
  rw [Matrix.le_iff]
  have hA := Matrix.posSemidef_conjTranspose_mul_self a.mat
  have hS := patternSum_posSemidef ps
  rw [add_comm]
  simpa using hA

theorem patternSum_sublist_le {T : DataType} {ps ps' : List (Pattern T)}
    (h : List.Sublist ps ps') : patternSum ps ≤ patternSum ps' := by
  induction h with
  | slnil => exact le_refl _
  | cons a h ih => exact le_trans ih (patternSum_cons_ge a _)
  | cons_cons a h ih =>
      simp only [patternSum, List.map_cons, List.sum_cons]
      exact add_le_add (le_refl _) ih

theorem Context.WellFormed.of_append_right {Γ₁ Γ₂ : Context}
    (h : Context.WellFormed (Γ₁ ++ Γ₂)) : Context.WellFormed Γ₂ :=
  (Context.concatenation_well_formed_iff_disjoint.mp h).2.1

theorem Context.WellFormed.of_append_right4 {Γ₁ Γ₂ Γ₃ Γ₄ : Context}
    (h : Context.WellFormed (Γ₁ ++ Γ₂ ++ Γ₃ ++ Γ₄)) :
    Context.WellFormed (Γ₃ ++ Γ₄) := by
  have h' : Context.WellFormed (Γ₁ ++ (Γ₂ ++ (Γ₃ ++ Γ₄))) := by
    simpa only [List.append_assoc] using h
  have h1 : Context.WellFormed (Γ₂ ++ (Γ₃ ++ Γ₄)) :=
    (Context.concatenation_well_formed_iff_disjoint.mp h').2.1
  exact (Context.concatenation_well_formed_iff_disjoint.mp h1).2.1

theorem PureDerivation.wellFormed_aux (n : Nat) :
    ∀ {Γ Δ : Context} {e : Expression} {T : DataType}
      (d : PureDerivation Γ Δ e T), d.depth ≤ n → Context.WellFormed Δ := by
  induction n with
  | zero =>
      intro Γ Δ e T d hd
      cases d with
      | hasTypeUnit h => exact Context.WellFormed.nil
      | hasTypeCVar h => exact Context.WellFormed.nil
      | hasTypeQVar h hx => exact Context.WellFormed.cons Context.WellFormed.nil (by simp)
      | hasTypePurePair hΓ hΔ d₀ d₁ => simp only [PureDerivation.depth] at hd; omega
      | hasTypeCtrl Γ' Γ'' Δ' Δ'' l e' T' T'' hWF dMix hO dB hE =>
          simp only [PureDerivation.depth] at hd; omega
      | hasTypePureApp df de => simp only [PureDerivation.depth] at hd; omega
      | hasTypePurePerm hΓ hΔ d' h1 h2 => simp only [PureDerivation.depth] at hd; omega
  | succ n ih =>
      intro Γ Δ e T d hd
      cases d with
      | hasTypeUnit h => exact Context.WellFormed.nil
      | hasTypeCVar h => exact Context.WellFormed.nil
      | hasTypeQVar h hx => exact Context.WellFormed.cons Context.WellFormed.nil (by simp)
      | hasTypePurePair hΓ hΔ d₀ d₁ => exact hΔ
      | hasTypeCtrl Γ' Γ'' Δ' Δ'' l e' T' T'' hWF dMix hO dB hE =>
          exact Context.WellFormed.of_append_right4 hWF
      | hasTypePureApp df de =>
          simp only [PureDerivation.depth] at hd
          exact ih de (by omega)
      | hasTypePurePerm hΓ hΔ d' h1 h2 => exact hΔ

theorem PureDerivation.wellFormed {Γ Δ : Context} {e : Expression} {T : DataType}
    (d : PureDerivation Γ Δ e T) : Context.WellFormed Δ :=
  PureDerivation.wellFormed_aux d.depth d (le_refl _)


theorem MixedDerivation.wellFormed_aux (n : Nat) :
    ∀ {Δ : Context} {e : Expression} {T : DataType}
      (d : MixedDerivation Δ e T), d.depth ≤ n → Context.WellFormed Δ := by
  induction n with
  | zero =>
      intro Δ e T d hd
      cases d with
      | hasTypeMix hΔ dp => exact hΔ
      | hasMixedTypePerm hW d' hperm => exact hW
      | hasMixedTypePair hΔ d₀ d₁ => exact hΔ
      | hasTypeTry hΔ d₀ d₁ => exact hΔ
      | hasMixedTypeApp df de => simp only [MixedDerivation.depth] at hd; omega
  | succ n ih =>
      intro Δ e T d hd
      cases d with
      | hasTypeMix hΔ dp => exact hΔ
      | hasMixedTypePerm hW d' hperm => exact hW
      | hasMixedTypePair hΔ d₀ d₁ => exact hΔ
      | hasTypeTry hΔ d₀ d₁ => exact hΔ
      | hasMixedTypeApp df de =>
          simp only [MixedDerivation.depth] at hd
          exact ih de (by omega)

theorem MixedDerivation.wellFormed {Δ : Context} {e : Expression} {T : DataType}
    (d : MixedDerivation Δ e T) : Context.WellFormed Δ :=
  MixedDerivation.wellFormed_aux d.depth d (le_refl _)

theorem Context.disjoint_of_fv {Γ₁ Γ₂ : Context} {e₁ e₂ : Expression}
    (h0 : Context.dom Γ₁ ⊆ FreeVariables e₁) (h1 : Context.dom Γ₂ ⊆ FreeVariables e₂)
    (hd : _root_.Disjoint (FreeVariables e₁) (FreeVariables e₂)) :
    Context.Disjoint Γ₁ Γ₂ := by
  rw [Context.Disjoint, List.disjoint_left]
  intro x hx1 hx2
  have hx1' : x ∈ Context.dom Γ₁ := (Context.mem_dom_iff_in_context x Γ₁).mpr hx1
  have hx2' : x ∈ Context.dom Γ₂ := (Context.mem_dom_iff_in_context x Γ₂).mpr hx2
  exact (Finset.disjoint_left.mp hd) (h0 hx1') (h1 hx2')

theorem pure_dom_subset_freeVariables {Γ Δ : Context} {e : Expression} {T : DataType}
    (d : PureDerivation Γ Δ e T) (hnc : NonCtrl e) :
    Context.dom Δ ⊆ FreeVariables e :=
  pure_dom_subset_freeVariables_aux d.depth d (le_refl _) hnc

theorem spanning_pair_patterns {T T' : DataType} :
    ∀ (l : List (Expression × List Expression)) (qs : List (Pattern T)),
      qs.map (·.e) = l.map Prod.fst →
      (∀ (e : Expression) (l' : List Expression), (e, l') ∈ l → SpanD T e) →
      (∀ (e : Expression) (l' : List Expression), (e, l') ∈ l → ∀ e' ∈ l', NonCtrl e') →
      (∀ (e : Expression) (l' : List Expression), (e, l') ∈ l →
        ∀ e' ∈ l', _root_.Disjoint (FreeVariables e) (FreeVariables e')) →
      (∀ (e : Expression) (l' : List Expression), (e, l') ∈ l →
        ∃ ps : List (Pattern T'), ps.map (·.e) = l') →
      ∃ ps : List (Pattern (T ⊗ T')),
        ps.map (·.e) = l.flatMap (fun (e, l') => l'.map (fun e' => #(e, e'))) := by
  intro l
  induction l with
  | nil =>
      intro qs hqs _ _ _ _
      have h0 : qs.map (fun p => p.e) = [] := by simpa using hqs
      have hqs0 : qs = [] := List.map_eq_nil_iff.mp h0
      subst hqs0
      exact ⟨[], rfl⟩
  | cons hd tl ih =>
      intro qs hqs hout hnc hdisj hinner
      obtain ⟨e0, l0'⟩ := hd
      simp only [List.map_cons, List.flatMap_cons] at hqs ⊢
      cases qs with
      | nil => simp at hqs
      | cons q0 qs' =>
          obtain ⟨hq0e, hqs'⟩ := List.cons.inj hqs
          obtain ⟨inner, hinner_map⟩ := hinner e0 l0' (by simp)
          obtain ⟨ps_tail, htail_map⟩ :=
            ih qs' hqs'
              (fun e l' hmem => hout e l' (List.mem_cons_of_mem _ hmem))
              (fun e l' hmem e' he' => hnc e l' (List.mem_cons_of_mem _ hmem) e' he')
              (fun e l' hmem e' he' => hdisj e l' (List.mem_cons_of_mem _ hmem) e' he')
              (fun e l' hmem => hinner e l' (List.mem_cons_of_mem _ hmem))
          have hnc0 : NonCtrl e0 := SpanD.nonCtrl (hout e0 l0' (by simp))
          have hwell : ∀ q' ∈ inner, Context.WellFormed (q0.Γ ++ q'.Γ) := by
            intro q' hq'
            have he' : q'.e ∈ l0' := by
              rw [← hinner_map]
              exact List.mem_map_of_mem (f := fun p : Pattern T' => p.e) hq'
            have hd' : _root_.Disjoint (FreeVariables e0) (FreeVariables q'.e) :=
              hdisj e0 l0' (by simp) q'.e he'
            have hnc' : NonCtrl q'.e := hnc e0 l0' (by simp) q'.e he'
            have hnc0' : NonCtrl q0.e := Eq.mpr (congrArg NonCtrl hq0e) hnc0
            have hsub0 : Context.dom q0.Γ ⊆ FreeVariables e0 := fun x hx =>
              (congrArg FreeVariables hq0e) ▸
                (pure_dom_subset_freeVariables q0.d hnc0' hx)
            have hsub1 : Context.dom q'.Γ ⊆ FreeVariables q'.e :=
              pure_dom_subset_freeVariables q'.d hnc'
            have hdctx : Context.Disjoint q0.Γ q'.Γ := Context.disjoint_of_fv hsub0 hsub1 hd'
            exact Context.wellFormed_append (PureDerivation.wellFormed q0.d)
              (PureDerivation.wellFormed q'.d) hdctx
          let pairPs : List (Pattern (T ⊗ T')) :=
            inner.attach.map (fun q' => Pattern.pair q0 q'.1 (hwell q'.1 q'.2))
          have hpair_map : pairPs.map (·.e) = l0'.map (fun e' => #(e0, e')) := by
            have h1 : pairPs.map (·.e) = inner.attach.map (fun i => #(e0, i.1.e)) := by
              simp only [pairPs, List.map_map, Function.comp]
              congr 1
              funext i
              simp [Pattern.pair, hq0e]
            rw [h1]
            have h2 : inner.attach.map (fun i => #(e0, i.1.e))
                = inner.map (fun q' => #(e0, q'.e)) := by
              rw [show (fun i : {x // x ∈ inner} => #(e0, i.1.e))
                  = (fun i => (fun q' : Pattern T' => #(e0, q'.e)) i.1) from rfl]
              exact List.attach_map_val (α := Pattern T') (β := Expression) (l := inner) (f := fun q' : Pattern T' => #(e0, q'.e))
            rw [h2, ← hinner_map, List.map_map]
            rfl
          refine ⟨pairPs ++ ps_tail, ?_⟩
          rw [List.map_append, hpair_map, htail_map]

theorem spanning_patterns {T : DataType} {es : List Expression} (h : Spanning T es) :
    ∃ ps : List (Pattern T), ps.map (·.e) = es := by
  induction h with
  | spanningVoid => exact ⟨[], rfl⟩
  | spanningUnit =>
      exact ⟨[⟨[], .unit, .hasTypeUnit (Γ := []) .nil⟩], rfl⟩
  | spanningVar =>
      rename_i T x
      exact ⟨[⟨[(x, T)], .var x, .hasTypeQVar (Γ := []) .nil (by simp)⟩], rfl⟩
  | @spanningSum T0 es1 T1 es2 h1 h2 ih1 ih2 =>
      obtain ⟨ps1, hps1⟩ := ih1
      obtain ⟨ps2, hps2⟩ := ih2
      refine ⟨ps1.map (Pattern.left T0 T1) ++ ps2.map (Pattern.right T0 T1), ?_⟩
      have h1' : (ps1.map (Pattern.left T0 T1)).map (·.e) = (ps1.map (·.e)).map (· ▹ .left T0 T1) := by
        rw [List.map_map, List.map_map]; rfl
      have h2' : (ps2.map (Pattern.right T0 T1)).map (·.e) = (ps2.map (·.e)).map (· ▹ .right T0 T1) := by
        rw [List.map_map, List.map_map]; rfl
      rw [List.map_append, h1', h2', hps1, hps2]
      rfl
  | spanningPerm h0 hperm ih =>
      obtain ⟨ps, hps⟩ := ih
      obtain ⟨ps', hps', _⟩ := perm_lift hperm.symm hps.symm
      exact ⟨ps', hps'⟩
  | spanningPair l h1 h2 h3 ih1 ih2 =>
      obtain ⟨qs, hqs⟩ := ih1
      exact spanning_pair_patterns l qs hqs
        (fun e l' hmem => Spanning.spanD h1 e (List.mem_map.mpr ⟨(e, l'), hmem, rfl⟩))
        (fun e l' hmem e' he' => SpanD.nonCtrl (Spanning.spanD (h2 e l' hmem) e' he'))
        (fun e l' hmem e' he' => Finset.disjoint_left.mpr (fun x hx hx' =>
          (Finset.disjoint_left.mp (h3 e l' hmem)) hx
            (Finset.subset_foldl_union (FreeVariables <$> l') (FreeVariables e')
              (List.mem_map.mpr ⟨e', he', rfl⟩) hx')))
        (fun e l' hmem => ih2 e l' hmem)

theorem patternSublist_extract {T : DataType} :
    ∀ {l l' : List Expression}, List.Sublist l l' →
      ∀ (ps ps' : List (Pattern T)),
        ps.map (·.e) = l → ps'.map (·.e) = l' →
        ∃ ps'' : List (Pattern T), List.Sublist ps'' ps' ∧ ps''.map (·.e) = l := by
  intro l l' hsub
  induction hsub with
  | slnil =>
      intro ps ps' hps hps'
      have h0 : ps.map (fun p => p.e) = [] := by simpa using hps
      have hps0 : ps = [] := List.map_eq_nil_iff.mp h0
      subst hps0
      exact ⟨[], List.nil_sublist ps', rfl⟩
  | cons a h ih =>
      intro ps ps' hps hps'
      cases ps' with
      | nil => simp at hps'
      | cons p' ps₂ =>
          simp only [List.map_cons] at hps'
          obtain ⟨hp', hps₂⟩ := List.cons.inj hps'
          obtain ⟨ps'', hsub'', hmap''⟩ := ih ps ps₂ hps hps₂
          exact ⟨ps'', List.Sublist.cons p' hsub'', hmap''⟩
  | cons_cons a h ih =>
      intro ps ps' hps hps'
      cases ps with
      | nil => simp at hps
      | cons p ps₁ =>
          cases ps' with
          | nil => simp at hps'
          | cons p' ps₂ =>
              simp only [List.map_cons] at hps hps'
              obtain ⟨hp, hps₁⟩ := List.cons.inj hps
              obtain ⟨hp', hps₂⟩ := List.cons.inj hps'
              obtain ⟨ps'', hsub'', hmap''⟩ := ih ps₁ ps₂ hps₁ hps₂
              refine ⟨p' :: ps'', List.Sublist.cons_cons p' hsub'', ?_⟩
              simp only [List.map_cons, hp', hmap'']

theorem patternSum_eq_of_map_eq {T : DataType} :
    ∀ {ps qs : List (Pattern T)},
      (∀ e ∈ ps.map (·.e), SpanD T e) →
      ps.map (·.e) = qs.map (·.e) →
      patternSum ps = patternSum qs := by
  intro ps
  induction ps with
  | nil =>
      intro qs _ h
      have h0 : qs.map (fun p => p.e) = [] := by simpa using h.symm
      have hqs0 : qs = [] := List.map_eq_nil_iff.mp h0
      subst hqs0
      rfl
  | cons p ps ih =>
      intro qs hD h
      cases qs with
      | nil => simp at h
      | cons q qs' =>
          simp only [List.map_cons] at h
          obtain ⟨hpq, hpq'⟩ := List.cons.inj h
          have hDp : SpanD T p.e := hD p.e (by simp)
          have hterm : Matrix.conjTranspose p.mat * p.mat
              = Matrix.conjTranspose q.mat * q.mat :=
            pattern_term_expr' p.e hDp p q rfl hpq.symm
          have hrec : patternSum ps = patternSum qs' :=
            ih (fun e he => hD e (by simp [he])) hpq'
          change Matrix.conjTranspose p.mat * p.mat + patternSum ps
              = Matrix.conjTranspose q.mat * q.mat + patternSum qs'
          rw [hterm, hrec]

theorem patternSum_sublist_le_one {T : DataType} {l l' : List Expression}
    (hsub : List.Sublist l l') (hspan : Spanning T l')
    (ps : List (Pattern T)) (hps : ps.map (·.e) = l) :
    patternSum ps ≤ 1 := by
  obtain ⟨ps', hps'⟩ := spanning_patterns (T := T) hspan
  obtain ⟨ps'', hsub'', hmap''⟩ := patternSublist_extract hsub ps ps' hps hps'
  have hspanD : ∀ e ∈ ps.map (·.e), SpanD T e := by
    intro e he
    rw [hps] at he
    exact Spanning.spanD hspan e (hsub.subset he)
  have h1 : patternSum ps = patternSum ps'' :=
    patternSum_eq_of_map_eq hspanD (by rw [hps, hmap''])
  have h2 : patternSum ps'' ≤ patternSum ps' := patternSum_sublist_le hsub''
  have h3 : patternSum ps' = 1 := spanning_sem hspan ps' hps'
  rw [h1]
  exact le_trans h2 (le_of_eq h3)

theorem MixedKernel_diag_nonneg {Δ : Context} {e : Expression} {T : DataType}
    (d : MixedDerivation Δ e T) (hPSD : (MixedKernel d).PosSemidef)
    (τ : Valuation Δ) (u : Value T) :
    (0 : ℂ) ≤ mixedAmplitude d τ τ u u := by
  have h := hPSD.dotProduct_mulVec_nonneg (Pi.single (τ, u) (1 : ℂ))
  simpa [MixedKernel, dotProduct, Matrix.mulVec_single, Pi.single_apply, Finset.sum_eq_single]
    using h

theorem MixedKernel_trace_diag_le_one {Δ : Context} {e : Expression} {T : DataType}
    (d : MixedDerivation Δ e T) (hTNI : IsTNI (MixedKernel d)) (τ : Valuation Δ) :
    (∑ u, mixedAmplitude d τ τ u u) ≤ 1 := by
  unfold IsTNI at hTNI
  have hPSD : (1 - partialTraceT (MixedKernel d)).PosSemidef := by
    rw [Matrix.le_iff] at hTNI; exact hTNI
  have h := hPSD.dotProduct_mulVec_nonneg (Pi.single τ (1 : ℂ))
  have hdiag : (1 - partialTraceT (MixedKernel d)) τ τ
      = 1 - ∑ u, mixedAmplitude d τ τ u u := by
    simp [partialTraceT, Matrix.sub_apply, Matrix.one_apply, MixedKernel]
  have h' : (0 : ℂ) ≤ (1 - partialTraceT (MixedKernel d)) τ τ := by
    simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply, Finset.sum_eq_single] using h
  rw [hdiag] at h'
  exact sub_nonneg.mp h'

/-- The body is *classical* (block-diagonal) in the control context: output
states for different control values are orthogonal.  Copying the control value
is allowed (this is what `erasesVar` permits); what is forbidden is coherence
between different control values.  This is the semantic content of `Erases`
that the `ctrl` Kraus bound consumes. -/
def BodyClassical {Γc Δ Δ' : Context} {e' : Expression} {T' : DataType}
    (dBody : PureDerivation Γc (Δ ++ Δ') e' T') : Prop :=
  ∀ (σ : Valuation Γc) (τ' : Valuation Δ') (δ δ' : Valuation Δ),
    δ ≠ δ' →
    (∑ v : Value T', star (pureAmplitude dBody σ (δ.append τ') v) *
      pureAmplitude dBody σ (δ'.append τ') v) = 0

/-- `BranchClassical` asserts `BodyClassical` for every branch of a branch
derivation. -/
def BranchClassical :
    {Γ Γ' Δ Δ' : Context} → {l : List ((Expression × Expression) × Context)} →
    {T T' : DataType} → BranchDerivation Γ Γ' Δ Δ' l T T' → Prop
  | _, _, _, _, _, _, _, .nil .. => True
  | _, _, _, _, _, _, _, .cons _ dBody b' => BodyClassical dBody ∧ BranchClassical b'

/-- The `ctrl` obligation under the classical/block-diagonal erasure hypothesis. -/
def CtrlKrausOfClassical : Prop :=
  ∀ {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {e : Expression} {T T' : DataType}
    (hWF : Context.WellFormed (Γ ++ Γ' ++ Δ ++ Δ'))
    (dMix : MixedDerivation (Γ ++ Δ) e T)
    (hO : Ortho T (l.map (Prod.fst ∘ Prod.fst)))
    (dB : BranchDerivation Γ Γ' Δ Δ' l T T')
    (_hbody : BranchClassical dB)
    (hE : ∀ x, x ∈ Context.dom Δ → Erases x T' (l.map (Prod.snd ∘ Prod.fst)))
    (σ : Valuation (Γ ++ Γ')),
    IsKraus (PureMatrix (.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ)


/-- Replace the value of variable `x` (of type `T`) in a valuation. -/
def Valuation.set : ∀ {Γ : Context}, Valuation Γ → (x : Variable) → (T : DataType)
    → Value T → Valuation Γ
  | [], .nil, _, _, _ => .nil
  | (y, S) :: Γ, .cons v τ, x, T, w =>
      if h : y = x ∧ S = T then .cons (h.2 ▸ w) τ
      else .cons v (Valuation.set τ x T w)

@[simp] theorem Valuation.set_nil (x : Variable) (T : DataType) (w : Value T) :
    (Valuation.nil : Valuation []).set x T w = .nil := rfl

theorem Valuation.set_cons_same {y : Variable} {S : DataType} {Γ : Context}
    (v : Value S) (τ : Valuation Γ) {x : Variable} {T : DataType} (w : Value T)
    (h : y = x ∧ S = T) :
    (Valuation.cons v τ : Valuation ((y, S) :: Γ)).set x T w = .cons (h.2 ▸ w) τ := by
  rw [Valuation.set, dite_eq_left h]

theorem Valuation.set_cons_other {y : Variable} {S : DataType} {Γ : Context}
    (v : Value S) (τ : Valuation Γ) {x : Variable} {T : DataType} (w : Value T)
    (h : ¬ (y = x ∧ S = T)) :
    (Valuation.cons v τ : Valuation ((y, S) :: Γ)).set x T w
      = .cons v (τ.set x T w) := by
  rw [Valuation.set, dite_eq_right h]

/-- Looking up the variable just overwritten returns the new value. -/
theorem Valuation.lookup_set_same {Γ : Context} (τ : Valuation Γ) {x : Variable}
    {T : DataType} (w : Value T) (h : (x, T) ∈ Γ) :
    (τ.set x T w).lookup x T = some w := by
  induction τ with
  | nil => simp at h
  | cons v τ ih =>
      rename_i y S Γ'
      by_cases hc : y = x ∧ S = T
      · obtain ⟨hy, hST⟩ := hc
        subst hy; subst hST
        rw [Valuation.set_cons_same v τ w ⟨rfl, rfl⟩]
        rw [Valuation.lookup.eq_2]
        simp
      · rw [Valuation.set_cons_other v τ w hc]
        rw [Valuation.lookup.eq_2, dite_eq_right hc]
        apply ih
        rcases List.mem_cons.mp h with h' | h'
        · obtain ⟨hxy, hTS⟩ := Prod.mk.inj h'
          exact absurd ⟨hxy.symm, hTS.symm⟩ hc
        · exact h'

/-- Looking up any other variable is unaffected by `set`. -/
theorem Valuation.lookup_set_other {Γ : Context} (τ : Valuation Γ) {x : Variable}
    {T : DataType} (w : Value T) {y : Variable} {S : DataType} (hne : y ≠ x) :
    (τ.set x T w).lookup y S = τ.lookup y S := by
  induction τ with
  | nil => rfl
  | cons v τ ih =>
      rename_i z U Γ'
      by_cases hc : z = x ∧ U = T
      · rw [Valuation.set_cons_same v τ w hc]
        rw [Valuation.lookup.eq_2, Valuation.lookup.eq_2]
        have hzy : ¬ (z = y ∧ U = S) := by
          intro h; exact hne (by rw [← h.1, hc.1])
        rw [dite_eq_right hzy, dite_eq_right hzy]
      · rw [Valuation.set_cons_other v τ w hc]
        rw [Valuation.lookup.eq_2, Valuation.lookup.eq_2]
        by_cases hzy : z = y ∧ U = S
        · rw [dite_eq_left hzy, dite_eq_left hzy]
        · rw [dite_eq_right hzy, dite_eq_right hzy]
          exact ih

theorem SpanD.basis_aux (n : Nat) :
    ∀ {T : DataType} {e : Expression} (_h : SpanD T e)
      {Γc Γ : Context} (d : PureDerivation Γc Γ e T), d.depth ≤ n →
      ∀ (σ : Valuation Γc) (τ : Valuation Γ) (v : Value T),
        pureAmplitude d σ τ v = 0 ∨ pureAmplitude d σ τ v = 1 := by
  induction n with
  | zero =>
      intro T e h Γc Γ d hd σ τ v
      cases h with
      | unit =>
          cases d with
          | hasTypeUnit hh =>
              cases τ with | nil =>
              cases v with | unit =>
              right; rw [pureAmplitude.eq_1]
          | hasTypePurePerm hh1 hh2 dd hp1 hp2 =>
              exact absurd hd (Nat.not_succ_le_zero dd.depth)
      | var T x =>
          cases d with
          | hasTypeCVar hh =>
              simp only [pureAmplitude.eq_3]
              split_ifs with hv
              · exact Or.inr rfl
              · exact Or.inl rfl
          | hasTypeQVar hh hx =>
              cases τ with
              | cons w tl =>
                  cases tl with
                  | nil =>
                      simp only [pureAmplitude.eq_4, Valuation.singleton]
                      split_ifs with hv
                      · exact Or.inr rfl
                      · exact Or.inl rfl
          | hasTypePurePerm hh1 hh2 dd hp1 hp2 =>
              exact absurd hd (Nat.not_succ_le_zero dd.depth)
      | pair h0 h1 hdisj => cases d <;> simp only [PureDerivation.depth] at hd <;> omega
      | left h0 => cases d <;> simp only [PureDerivation.depth] at hd <;> omega
      | right h0 => cases d <;> simp only [PureDerivation.depth] at hd <;> omega
  | succ n ih =>
      intro T e h Γc Γ d hd σ τ v
      cases h with
      | unit =>
          cases d with
          | hasTypeUnit hh =>
              cases τ with | nil =>
              cases v with | unit =>
              right; rw [pureAmplitude.eq_1]
          | hasTypePurePerm hh1 hh2 dd hp1 hp2 =>
              simp only [PureDerivation.depth] at hd
              rw [pureAmplitude.eq_7]
              exact ih (SpanD.unit) dd (by omega) (Valuation.reorder hp1 σ) (Valuation.reorder hp2 τ) v
      | var T x =>
          cases d with
          | hasTypeCVar hh =>
              simp only [pureAmplitude.eq_3]
              split_ifs with hv
              · exact Or.inr rfl
              · exact Or.inl rfl
          | hasTypeQVar hh hx =>
              cases τ with
              | cons w tl =>
                  cases tl with
                  | nil =>
                      simp only [pureAmplitude.eq_4, Valuation.singleton]
                      split_ifs with hv
                      · exact Or.inr rfl
                      · exact Or.inl rfl
          | hasTypePurePerm hh1 hh2 dd hp1 hp2 =>
              simp only [PureDerivation.depth] at hd
              rw [pureAmplitude.eq_7]
              exact ih (SpanD.var T x) dd (by omega) (Valuation.reorder hp1 σ) (Valuation.reorder hp2 τ) v
      | pair h0 h1 hdisj =>
          cases d with
          | hasTypePurePair hΓ hΔ d0 d1 =>
              simp only [PureDerivation.depth] at hd
              have hd0 : d0.depth ≤ n := by omega
              have hd1 : d1.depth ≤ n := by omega
              cases v with
              | pair v0 v1 =>
                  rw [pureAmplitude.eq_5]
                  set τ' := List.append_assoc _ _ _ ▸ τ with hτ'
                  rcases ih h0 d0 hd0 σ (τ'.split.1.append τ'.split.2.split.1) v0 with h | h <;>
                    rcases ih h1 d1 hd1 σ (τ'.split.1.append τ'.split.2.split.2) v1 with h' | h' <;>
                    simp [h, h', Value.unpair]
          | hasTypePurePerm hh1 hh2 dd hp1 hp2 =>
              simp only [PureDerivation.depth] at hd
              rw [pureAmplitude.eq_7]
              exact ih (SpanD.pair h0 h1 hdisj) dd (by omega) (Valuation.reorder hp1 σ) (Valuation.reorder hp2 τ) v
      | left h0 =>
          cases d with
          | hasTypePureApp df de =>
              simp only [PureDerivation.depth] at hd
              have hde : de.depth ≤ n := by omega
              cases df with
              | hasTypeLeft =>
                  cases v with
                  | inl u =>
                      rw [pureAmplitude.eq_6, Value.sum_enum]
                      simp only [programAmplitude.eq_2, leftAmplitude]
                      rw [Finset.sum_eq_single u]
                      · simp only [ite_true, one_mul]
                        exact ih h0 de hde σ τ u
                      · intro w _ hw
                        rw [ite_eq_right hw, zero_mul]
                      · intro h; exact absurd (Finset.mem_univ u) h
                  | inr u =>
                      rw [pureAmplitude.eq_6, Value.sum_enum]
                      simp only [programAmplitude.eq_2, leftAmplitude]
                      left; simp
          | hasTypePurePerm hh1 hh2 dd hp1 hp2 =>
              simp only [PureDerivation.depth] at hd
              rw [pureAmplitude.eq_7]
              exact ih (SpanD.left h0) dd (by omega) (Valuation.reorder hp1 σ) (Valuation.reorder hp2 τ) v
      | right h0 =>
          cases d with
          | hasTypePureApp df de =>
              simp only [PureDerivation.depth] at hd
              have hde : de.depth ≤ n := by omega
              cases df with
              | hasTypeRight =>
                  cases v with
                  | inl u =>
                      rw [pureAmplitude.eq_6, Value.sum_enum]
                      simp only [programAmplitude.eq_3, rightAmplitude]
                      left; simp
                  | inr u =>
                      rw [pureAmplitude.eq_6, Value.sum_enum]
                      simp only [programAmplitude.eq_3, rightAmplitude]
                      rw [Finset.sum_eq_single u]
                      · simp only [ite_true, one_mul]
                        exact ih h0 de hde σ τ u
                      · intro w _ hw
                        rw [ite_eq_right hw, zero_mul]
                      · intro h; exact absurd (Finset.mem_univ u) h
          | hasTypePurePerm hh1 hh2 dd hp1 hp2 =>
              simp only [PureDerivation.depth] at hd
              rw [pureAmplitude.eq_7]
              exact ih (SpanD.right h0) dd (by omega) (Valuation.reorder hp1 σ) (Valuation.reorder hp2 τ) v


/-! ### Basis-pattern API -/

/-- A pattern is a *basis pattern* when every amplitude is `0` or `1`. -/
def Pattern.Basis {T : DataType} (p : Pattern T) : Prop :=
  ∀ (σ : Valuation p.Γ) (v : Value T), p.mat σ v = 0 ∨ p.mat σ v = 1

theorem Pattern.basis_of_spanD {T : DataType} {e : Expression} (h : SpanD T e)
    (p : Pattern T) (hp : p.e = e) : p.Basis := by
  obtain ⟨Γ, e', d⟩ := p
  simp only at hp
  subst hp
  intro σ v
  exact SpanD.basis_aux d.depth h d (le_refl _) .nil σ v

theorem Pattern.basis_real {T : DataType} {p : Pattern T} (h : p.Basis)
    (σ : Valuation p.Γ) (v : Value T) : star (p.mat σ v) = p.mat σ v := by
  rcases h σ v with h | h <;> simp [h]

theorem Pattern.basis_idem {T : DataType} {p : Pattern T} (h : p.Basis)
    (σ : Valuation p.Γ) (v : Value T) : star (p.mat σ v) * p.mat σ v = p.mat σ v := by
  rcases h σ v with h | h <;> simp [h]

theorem Pattern.basis_nonneg {T : DataType} {p : Pattern T} (h : p.Basis)
    (σ : Valuation p.Γ) (v : Value T) : 0 ≤ p.mat σ v := by
  rcases h σ v with h | h <;> simp [h]

theorem Spanning.pattern_basis {T : DataType} {es : List Expression} (h : Spanning T es)
    (p : Pattern T) (hp : p.e ∈ es) : p.Basis :=
  Pattern.basis_of_spanD (Spanning.spanD h p.e hp) p rfl

/-! ### Row-sum bound -/

/-- The diagonal of `patternSum` is at most one. -/
theorem patternSum_diag_le_one {T : DataType} (ps : List (Pattern T))
    (h : patternSum ps ≤ 1) (v : Value T) : (patternSum ps) v v ≤ 1 := by
  rw [Matrix.le_iff] at h
  have hne : (0 : ℂ) ≤ (1 - patternSum ps) v v := by
    have := h.dotProduct_mulVec_nonneg (Pi.single v (1 : ℂ))
    simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply, Finset.sum_eq_single] using this
  rw [Matrix.sub_apply, Matrix.one_apply, ite_eq_left rfl] at hne
  exact sub_nonneg.mp hne

/-- The diagonal of `patternSum` equals the sum of the pattern entries when the
patterns are basis patterns. -/
theorem patternSum_diag_eq {T : DataType} (ps : List (Pattern T))
    (hb : ∀ p ∈ ps, p.Basis) (v : Value T) :
    (patternSum ps) v v = (ps.map fun p => ∑ σ, p.mat σ v).sum := by
  induction ps with
  | nil => simp [patternSum]
  | cons p ps ih =>
      have hbp : p.Basis := hb p (by simp)
      have hbps : ∀ q ∈ ps, q.Basis := fun q hq => hb q (by simp [hq])
      rw [show patternSum (p :: ps)
            = (Matrix.conjTranspose p.mat * p.mat) + patternSum ps from rfl]
      rw [Matrix.add_apply, ih hbps]
      congr 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact Finset.sum_congr rfl (fun σ _ => Pattern.basis_idem hbp σ v)

/-- For basis patterns whose `patternSum` is below the identity, the pointwise
row sums are at most one.  This is the bound consumed by the `ctrl` rule. -/
theorem patternSum_row_le_one {T : DataType} (ps : List (Pattern T))
    (hb : ∀ p ∈ ps, p.Basis) (h : patternSum ps ≤ 1) (v : Value T) :
    (ps.map fun p => ∑ σ, p.mat σ v).sum ≤ 1 := by
  have hd := patternSum_diag_le_one ps h v
  rwa [patternSum_diag_eq ps hb v] at hd

def BranchDerivation.patterns :
    {Γ Γ' Δ Δ' : Context} → {l : List ((Expression × Expression) × Context)} →
    {T T' : DataType} → BranchDerivation Γ Γ' Δ Δ' l T T' → List (Pattern T)
  | _, _, _, _, _, _, _, .nil .. => []
  | _, _, _, _, _, _, _, .cons (Γⱼ := Γⱼ) (eⱼ := eⱼ) dPat _ b' =>
      ⟨Γⱼ, eⱼ, dPat⟩ :: b'.patterns

theorem BranchDerivation.patterns_map :
    {Γ Γ' Δ Δ' : Context} → {l : List ((Expression × Expression) × Context)} →
    {T T' : DataType} → (b : BranchDerivation Γ Γ' Δ Δ' l T T') →
    b.patterns.map (·.e) = l.map (Prod.fst ∘ Prod.fst)
  | _, _, _, _, _, _, _, .nil .. => rfl
  | _, _, _, _, _, _, _, .cons (Γⱼ := Γⱼ) (eⱼ := eⱼ) dPat _ b' => by
      simp only [BranchDerivation.patterns, List.map_cons]
      rw [BranchDerivation.patterns_map (b := b')]
      rfl

theorem BranchDerivation.patterns_basis
    {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {T T' : DataType} {es : List Expression}
    (b : BranchDerivation Γ Γ' Δ Δ' l T T') (hb : Spanning T es)
    (hsub : List.Sublist (l.map (Prod.fst ∘ Prod.fst)) es) :
    ∀ p ∈ b.patterns, p.Basis := by
  intro p hp
  have hmem : p.e ∈ b.patterns.map (·.e) := List.mem_map_of_mem (f := Pattern.e) hp
  rw [BranchDerivation.patterns_map b] at hmem
  exact Spanning.pattern_basis hb p (hsub.subset hmem)

theorem BranchDerivation.patterns_row_le_one
    {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {T T' : DataType} {es : List Expression}
    (b : BranchDerivation Γ Γ' Δ Δ' l T T') (hb : Spanning T es)
    (hsub : List.Sublist (l.map (Prod.fst ∘ Prod.fst)) es) (u : Value T) :
    (b.patterns.map fun p => ∑ σ, p.mat σ u).sum ≤ 1 := by
  apply patternSum_row_le_one
  · exact BranchDerivation.patterns_basis b hb hsub
  · exact patternSum_sublist_le_one hsub hb b.patterns (BranchDerivation.patterns_map b)

/-! ## Erasure semantics: list-level orthogonality -/

/-! The `ctrl` rule requires that every branch body "uncomputes" the quantum
variables in `Δ`.  The semantic content is that any two bodies whose expressions
belong to the erased list are cross-orthogonal across differing values of the
erased variable.  We isolate this as `ErasesSemList` and prove it by induction
on the `Erases` derivation.  This first block contains the base case
(`erasesVar`) and its single-derivation core `qvar_cross`. -/

theorem qvar_cross {Γc1 Γc2 : Context} {x : Variable} {T' : DataType}
    (hw1 : Γc1.WellFormed) (hx1 : x ∉ Γc1.dom)
    (hw2 : Γc2.WellFormed) (hx2 : x ∉ Γc2.dom)
    (σ1 : Valuation Γc1) (σ2 : Valuation Γc2)
    (τ1 τ2 : Valuation [(x, T')])
    (h : τ1.lookup x T' ≠ τ2.lookup x T') :
    ∑ v, pureAmplitude (PureDerivation.hasTypeQVar hw1 hx1) σ1 τ1 v *
       star (pureAmplitude (PureDerivation.hasTypeQVar hw2 hx2) σ2 τ2 v) = 0 := by
  simp only [pureAmplitude.eq_4]
  have hl1 : τ1.lookup x T' = some τ1.singleton := by
    cases τ1 with
    | cons w tail => cases tail with | nil =>
      rw [Valuation.lookup.eq_2, dite_eq_left ⟨rfl, rfl⟩]; rfl
  have hl2 : τ2.lookup x T' = some τ2.singleton := by
    cases τ2 with
    | cons w tail => cases tail with | nil =>
      rw [Valuation.lookup.eq_2, dite_eq_left ⟨rfl, rfl⟩]; rfl
  rw [hl1, hl2] at h
  have hne : τ1.singleton ≠ τ2.singleton := fun he => h (by rw [he])
  rw [Finset.sum_eq_zero]
  intro v _
  by_cases hv : v = τ1.singleton
  · rw [ite_eq_left hv]
    have hv2 : ¬ v = τ2.singleton := by rw [hv]; exact hne
    rw [ite_eq_right hv2]; simp
  · rw [ite_eq_right hv]; simp

theorem var_cross_aux (n : Nat) :
    ∀ {Γc1 Γc2 Γq1 Γq2 : Context} {x : Variable} {T' : DataType}
      (hx1 : (x, T') ∈ Γq1) (hx2 : (x, T') ∈ Γq2)
      (d1 : PureDerivation Γc1 Γq1 (.var x) T')
      (d2 : PureDerivation Γc2 Γq2 (.var x) T'),
      d1.depth + d2.depth ≤ n →
      ∀ (σ1 : Valuation Γc1) (σ2 : Valuation Γc2)
        (τ1 : Valuation Γq1) (τ2 : Valuation Γq2),
      τ1.lookup x T' ≠ τ2.lookup x T' →
      ∑ v, pureAmplitude d1 σ1 τ1 v * star (pureAmplitude d2 σ2 τ2 v) = 0 := by
  induction n with
  | zero =>
      intro Γc1 Γc2 Γq1 Γq2 x T' hx1 hx2 d1 d2 hd σ1 σ2 τ1 τ2 h
      cases d1 with
      | hasTypeCVar hw => simp at hx1
      | hasTypeQVar hw hx =>
          cases d2 with
          | hasTypeCVar hw2 => simp at hx2
          | hasTypeQVar hw2 hx2' => exact qvar_cross hw hx hw2 hx2' σ1 σ2 τ1 τ2 h
          | hasTypePurePerm hw1 hw2 d2' hp1 hp2 =>
              simp only [PureDerivation.depth] at hd; omega
      | hasTypePurePerm hw1 hw2 d1' hp1 hp2 =>
          simp only [PureDerivation.depth] at hd; omega
  | succ n ih =>
      intro Γc1 Γc2 Γq1 Γq2 x T' hx1 hx2 d1 d2 hd σ1 σ2 τ1 τ2 h
      cases d1 with
      | hasTypeCVar hw => simp at hx1
      | hasTypeQVar hw hx =>
          cases d2 with
          | hasTypeCVar hw2 => simp at hx2
          | hasTypeQVar hw2 hx2' => exact qvar_cross hw hx hw2 hx2' σ1 σ2 τ1 τ2 h
          | hasTypePurePerm hw1 hw2 d2' hp1 hp2 =>
              simp only [PureDerivation.depth] at hd
              simp only [pureAmplitude.eq_7]
              have hx2' : (x, T') ∈ _ := hp2.symm.mem_iff.mp hx2
              have hlook : Valuation.lookup (Valuation.reorder hp2 τ2) x T'
                  = τ2.lookup x T' := Valuation.lookup_reorder hp2 τ2 hx2' hx2
              have h' : τ1.lookup x T' ≠ (Valuation.reorder hp2 τ2).lookup x T' := by
                rw [hlook]; exact h
              exact ih hx1 hx2' (PureDerivation.hasTypeQVar hw hx) d2'
                (by simp only [PureDerivation.depth]; omega) σ1
                (Valuation.reorder hp1 σ2) τ1 (Valuation.reorder hp2 τ2) h'
      | hasTypePurePerm hw1 hw2 d1' hp1 hp2 =>
          simp only [PureDerivation.depth] at hd
          simp only [pureAmplitude.eq_7]
          have hx1' : (x, T') ∈ _ := hp2.symm.mem_iff.mp hx1
          have hlook : Valuation.lookup (Valuation.reorder hp2 τ1) x T'
              = τ1.lookup x T' := Valuation.lookup_reorder hp2 τ1 hx1' hx1
          have h' : (Valuation.reorder hp2 τ1).lookup x T' ≠ τ2.lookup x T' := by
            rw [hlook]; exact h
          exact ih hx1' hx2 d1' d2 (by omega)
            (Valuation.reorder hp1 σ1) σ2 (Valuation.reorder hp2 τ1) τ2 h'

/-- List-level erasure orthogonality: any two bodies whose expressions occur in
the erased list have cross-orthogonal amplitudes across differing values of the
erased variable. -/
def ErasesSemList (x : Variable) (T' : DataType) (bs : List Expression) : Prop :=
  ∀ (e1 : Expression), e1 ∈ bs → ∀ (e2 : Expression), e2 ∈ bs →
  ∀ {Γc1 Γc2 Γq1 Γq2 : Context}
    (_hx1 : (x, T') ∈ Γq1) (_hx2 : (x, T') ∈ Γq2)
    (d1 : PureDerivation Γc1 Γq1 e1 T') (d2 : PureDerivation Γc2 Γq2 e2 T')
    (σ1 : Valuation Γc1) (σ2 : Valuation Γc2)
    (τ1 : Valuation Γq1) (τ2 : Valuation Γq2),
    τ1.lookup x T' ≠ τ2.lookup x T' →
    ∑ v, pureAmplitude d1 σ1 τ1 v * star (pureAmplitude d2 σ2 τ2 v) = 0

theorem erasesVar_sem_list (x : Variable) (T' : DataType) (n : Nat) :
    ErasesSemList x T' (List.replicate n (.var x)) := by
  intro e1 he1 e2 he2 Γc1 Γc2 Γq1 Γq2 hx1 hx2 d1 d2 σ1 σ2 τ1 τ2 h
  have h1 : e1 = .var x := List.eq_of_mem_replicate he1
  have h2 : e2 = .var x := List.eq_of_mem_replicate he2
  subst h1; subst h2
  exact var_cross_aux (d1.depth + d2.depth) hx1 hx2 d1 d2 (le_refl _) σ1 σ2 τ1 τ2 h

theorem gphase_appAmplitude {Γc Γq Δrv : Context} {e : Expression} {T' : DataType}
    {γ : RealConstant} (dp : PureDerivation [] Δrv (.var "x") T')
    (de : PureDerivation Γc Γq e T') (σ : Valuation Γc) (τ : Valuation Γq) (v : Value T') :
    pureAmplitude (.hasTypePureApp (.hasTypeRphase (γ := γ) (γ' := γ) dp) de) σ τ v
      = phase γ * pureAmplitude de σ τ v := by
  change PureMatrix (.hasTypePureApp (.hasTypeRphase (γ := γ) (γ' := γ) dp) de) σ τ v = _
  rw [pureMatrix_pureApp, coherentMatrix_rphase dp γ γ]
  rw [show (phase γ - phase γ) = 0 from sub_self _]
  rw [zero_smul, add_zero]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]

theorem gphase_unwrap_aux (n : Nat) :
    ∀ {x : Variable} {Γc Γq : Context} {e : Expression} {T' : DataType} {γ : RealConstant}
      (d : PureDerivation Γc Γq (e ▹ gphase T' γ) T')
      (σ : Valuation Γc) (τ : Valuation Γq) (hx : (x, T') ∈ Γq), d.depth ≤ n →
      ∃ (Γc' Γq' : Context) (de : PureDerivation Γc' Γq' e T')
        (σ' : Valuation Γc') (τ' : Valuation Γq'),
        (x, T') ∈ Γq' ∧ τ'.lookup x T' = τ.lookup x T' ∧
        ∀ v, pureAmplitude d σ τ v = phase γ * pureAmplitude de σ' τ' v := by
  induction n with
  | zero =>
      intro x Γc Γq e T' γ d σ τ hx hd
      cases d with
      | hasTypePureApp df de => cases df <;> simp only [PureDerivation.depth] at hd <;> omega
      | hasTypePurePerm hw1 hw2 d' hp1 hp2 => simp only [PureDerivation.depth] at hd; omega
  | succ n ih =>
      intro x Γc Γq e T' γ d σ τ hx hd
      cases d with
      | hasTypePureApp df de =>
          cases df with
          | hasTypeRphase dp =>
              exact ⟨Γc, Γq, de, σ, τ, hx, rfl, fun v => gphase_appAmplitude dp de σ τ v⟩
      | hasTypePurePerm hw1 hw2 d' hp1 hp2 =>
          simp only [PureDerivation.depth] at hd
          have hx' : (x, T') ∈ _ := hp2.symm.mem_iff.mp hx
          obtain ⟨Γc', Γq', de, σ', τ', hx'', hlook, hamp⟩ :=
            ih d' (Valuation.reorder hp1 σ) (Valuation.reorder hp2 τ) hx' (by omega)
          refine ⟨Γc', Γq', de, σ', τ', hx'', ?_, fun v => ?_⟩
          · rw [hlook, Valuation.lookup_reorder hp2 τ hx' hx]
          · rw [pureAmplitude.eq_7]; exact hamp v

theorem erasesGphase_sem {x : Variable} {T' : DataType} {l1 l2 : List Expression}
    {e : Expression} {γ : RealConstant}
    (h : ErasesSemList x T' (l1 ++ e :: l2)) :
    ErasesSemList x T' (l1 ++ (e ▹ gphase T' γ) :: l2) := by
  intro e1 he1 e2 he2 Γc1 Γc2 Γq1 Γq2 hx1 hx2 d1 d2 σ1 σ2 τ1 τ2 hlook
  have hX1 : e1 = (e ▹ gphase T' γ) ∨ e1 ∈ l1 ++ e :: l2 := by
    simp only [List.mem_append, List.mem_cons] at he1
    rcases he1 with hh | hh | hh
    · exact Or.inr (List.mem_append_left _ hh)
    · exact Or.inl hh
    · exact Or.inr (List.mem_append_right _ (List.mem_cons_of_mem _ hh))
  have hX2 : e2 = (e ▹ gphase T' γ) ∨ e2 ∈ l1 ++ e :: l2 := by
    simp only [List.mem_append, List.mem_cons] at he2
    rcases he2 with hh | hh | hh
    · exact Or.inr (List.mem_append_left _ hh)
    · exact Or.inl hh
    · exact Or.inr (List.mem_append_right _ (List.mem_cons_of_mem _ hh))
  have hmem : e ∈ l1 ++ e :: l2 := by simp
  rcases hX1 with rfl | h1old <;> rcases hX2 with rfl | h2old
  · -- both gphase
    obtain ⟨Γc1', Γq1', de1, σ1', τ1', hx1', hl1, ha1⟩ :=
      gphase_unwrap_aux d1.depth d1 σ1 τ1 hx1 (le_refl _)
    obtain ⟨Γc2', Γq2', de2, σ2', τ2', hx2', hl2, ha2⟩ :=
      gphase_unwrap_aux d2.depth d2 σ2 τ2 hx2 (le_refl _)
    have hlook' : τ1'.lookup x T' ≠ τ2'.lookup x T' := by rw [hl1, hl2]; exact hlook
    have hinner := h e hmem e hmem hx1' hx2' de1 de2 σ1' σ2' τ1' τ2' hlook'
    rw [show (∑ v, pureAmplitude d1 σ1 τ1 v * star (pureAmplitude d2 σ2 τ2 v))
        = (∑ v, pureAmplitude de1 σ1' τ1' v * star (pureAmplitude de2 σ2' τ2' v))
          * (phase γ * star (phase γ)) from ?_]
    · rw [hinner, zero_mul]
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro v _
      rw [ha1 v, ha2 v, star_mul]
      ring
  · -- e1 gphase, e2 old
    obtain ⟨Γc1', Γq1', de1, σ1', τ1', hx1', hl1, ha1⟩ :=
      gphase_unwrap_aux d1.depth d1 σ1 τ1 hx1 (le_refl _)
    have hlook' : τ1'.lookup x T' ≠ τ2.lookup x T' := by rw [hl1]; exact hlook
    have hinner := h e hmem e2 h2old hx1' hx2 de1 d2 σ1' σ2 τ1' τ2 hlook'
    rw [show (∑ v, pureAmplitude d1 σ1 τ1 v * star (pureAmplitude d2 σ2 τ2 v))
        = phase γ * (∑ v, pureAmplitude de1 σ1' τ1' v * star (pureAmplitude d2 σ2 τ2 v)) from ?_]
    · rw [hinner, mul_zero]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      rw [ha1 v]; ring
  · -- e1 old, e2 gphase
    obtain ⟨Γc2', Γq2', de2, σ2', τ2', hx2', hl2, ha2⟩ :=
      gphase_unwrap_aux d2.depth d2 σ2 τ2 hx2 (le_refl _)
    have hlook' : τ1.lookup x T' ≠ τ2'.lookup x T' := by rw [hl2]; exact hlook
    have hinner := h e1 h1old e hmem hx1 hx2' d1 de2 σ1 σ2' τ1 τ2' hlook'
    rw [show (∑ v, pureAmplitude d1 σ1 τ1 v * star (pureAmplitude d2 σ2 τ2 v))
        = star (phase γ) * (∑ v, pureAmplitude d1 σ1 τ1 v * star (pureAmplitude de2 σ2' τ2' v)) from ?_]
    · rw [hinner, mul_zero]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      rw [ha2 v, star_mul]; ring
  · exact h e1 h1old e2 h2old hx1 hx2 d1 d2 σ1 σ2 τ1 τ2 hlook

/-! ## Erasure semantics, part 1: the syntactic shape of erased bodies -/

/-- Syntactic shape of an expression that appears in an `Erases` list: it is
built from the erased variable `x` by the four erasure constructors. -/
inductive ErasesShape (x : Variable) : DataType → Expression → Prop
  | var (T : DataType) : ErasesShape x T (.var x)
  | gphase {T : DataType} {e : Expression} {γ : RealConstant} :
      ErasesShape x T e → ErasesShape x T (e ▹ gphase T γ)
  | ctrl {T T' : DataType} {e : Expression} {l : List (Expression × Expression)} :
      (∀ b ∈ l.map Prod.snd, ErasesShape x T' b) →
      ErasesShape x T' (Expression.coherentControl e T l T')
  | pair0 {T₀ T₁ : DataType} {a b : Expression} :
      ErasesShape x T₀ a → ErasesShape x (T₀ ⊗ T₁) (#(a, b))
  | pair1 {T₀ T₁ : DataType} {a b : Expression} :
      ErasesShape x T₁ b → ErasesShape x (T₀ ⊗ T₁) (#(a, b))

theorem Erases.shape {x : Variable} {T : DataType} {bs : List Expression}
    (h : Erases x T bs) :
    ∀ (e : Expression), e ∈ bs → ErasesShape x T e := by
  induction h with
  | erasesVar n T =>
      intro e he
      have he' : e = .var x := List.eq_of_mem_replicate he
      rw [he']
      exact ErasesShape.var T
  | erasesGphase T l1 e l2 γ h_inner ih =>
      intro e0 he0
      simp only [List.mem_append, List.mem_cons] at he0
      rcases he0 with he0 | rfl | he0
      · exact ih e0 (List.mem_append_left _ he0)
      · exact ErasesShape.gphase (ih e (List.mem_append_right _ (List.mem_cons_self)))
      · exact ih e0 (List.mem_append_right _ (List.mem_cons_of_mem _ he0))
  | erasesCtrl T T' e l l1 l2 h_inner ih =>
      intro e0 he0
      simp only [List.mem_append, List.mem_cons] at he0
      rcases he0 with he0 | rfl | he0
      · exact ih e0 (List.mem_append_left _ (List.mem_append_left _ he0))
      · refine ErasesShape.ctrl ?_
        intro b hb
        exact ih b (List.mem_append_left _ (List.mem_append_right _ hb))
      · exact ih e0 (List.mem_append_right _ he0)
  | erasesPair0 T₀ T₁ l h_inner ih =>
      intro e0 he0
      simp only [List.mem_map] at he0
      obtain ⟨p, hp, rfl⟩ := he0
      exact ErasesShape.pair0 (ih p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))
  | erasesPair1 T₀ T₁ l h_inner ih =>
      intro e0 he0
      simp only [List.mem_map] at he0
      obtain ⟨p, hp, rfl⟩ := he0
      exact ErasesShape.pair1 (ih p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩))

/-- Each `snd` of a branch pair is a free-variable subset of the branch list. -/
theorem FreeVariables_subset_branches :
    ∀ {l : List (Expression × Expression)} {b : Expression}, b ∈ l.map Prod.snd →
      FreeVariables b ⊆ FreeVariablesBranches l
  | [], _, hb => by simp at hb
  | (p :: ps), b, hb => by
      simp only [List.map_cons, List.mem_cons] at hb
      rcases hb with rfl | hb
      · intro y hy
        simp only [FreeVariablesBranches, Finset.mem_union]
        exact Or.inl (Or.inr hy)
      · intro y hy
        simp only [FreeVariablesBranches, Finset.mem_union]
        exact Or.inr (FreeVariables_subset_branches hb hy)

/-- A body expression's free variables inject into the free variables of the
whole `ctrl` expression. -/
theorem FreeVariables_subset_ctrl {e : Expression} {T : DataType}
    {l : List (Expression × Expression)} {T' : DataType} {b : Expression}
    (hb : b ∈ l.map Prod.snd) :
    FreeVariables b ⊆ FreeVariables (Expression.coherentControl e T l T') := by
  intro y hy
  simp only [FreeVariables, Finset.mem_union]
  exact Or.inr (FreeVariables_subset_branches hb hy)

theorem branchAmplitude_zero {Γ Γ' Δ Δ' : Context} {T T' : DataType}
    {l : List ((Expression × Expression) × Context)}
    (dB : BranchDerivation Γ Γ' Δ Δ' l T T') (prob : Value T → ℂ)
    (H : ∀ {Γⱼ : Context} {eⱼ' : Expression}
        (dBody : PureDerivation (Γ ++ Γ' ++ Γⱼ) (Δ ++ Δ') eⱼ' T'),
        eⱼ' ∈ l.map (Prod.snd ∘ Prod.fst) → ∀ (σ : Valuation (Γ ++ Γ' ++ Γⱼ))
          (τ : Valuation (Δ ++ Δ')) (v : Value T'), pureAmplitude dBody σ τ v = 0) :
    ∀ (σ : Valuation (Γ ++ Γ')) (τ : Valuation (Δ ++ Δ')) (v : Value T'),
      branchAmplitude dB prob σ τ v = 0 := by
  have aux : ∀ n, ∀ {l : List ((Expression × Expression) × Context)}
      (dB : BranchDerivation Γ Γ' Δ Δ' l T T'), dB.depth ≤ n → ∀ (prob : Value T → ℂ),
      (∀ {Γⱼ : Context} {eⱼ' : Expression}
        (dBody : PureDerivation (Γ ++ Γ' ++ Γⱼ) (Δ ++ Δ') eⱼ' T'),
        eⱼ' ∈ l.map (Prod.snd ∘ Prod.fst) → ∀ (σ : Valuation (Γ ++ Γ' ++ Γⱼ))
          (τ : Valuation (Δ ++ Δ')) (v : Value T'), pureAmplitude dBody σ τ v = 0) →
      ∀ (σ : Valuation (Γ ++ Γ')) (τ : Valuation (Δ ++ Δ')) (v : Value T'),
        branchAmplitude dB prob σ τ v = 0 := by
    intro n
    induction n with
    | zero =>
        intro l dB hd prob H σ τ v
        cases dB with
        | nil => rw [branchAmplitude.eq_1]
        | cons dPat dBody b' => simp only [BranchDerivation.depth] at hd; omega
    | succ n ih =>
        intro l dB hd prob H σ τ v
        cases dB with
        | nil => rw [branchAmplitude.eq_1]
        | cons dPat dBody b' =>
            rw [branchAmplitude.eq_2]
            have hbody : ∀ (σⱼ : Valuation _), pureAmplitude dBody (σ.append σⱼ) τ v = 0 :=
              fun σⱼ => H dBody (by simp) (σ.append σⱼ) τ v
            have hhead : (List.map (fun u =>
                  prob u * (List.map (fun σⱼ =>
                    star (pureAmplitude dPat Valuation.nil σⱼ u) *
                      pureAmplitude dBody (σ.append σⱼ) τ v)
                    (Valuation.enum _)).sum) (Value.enum T)).sum = 0 := by
              simp [hbody]
            rw [hhead, zero_add]
            apply ih b' _ prob (fun dBody' hb' σ' τ' v' =>
              H dBody' (List.mem_cons_of_mem _ hb') σ' τ' v') σ τ v
            simp only [BranchDerivation.depth] at hd; omega
  exact aux dB.depth dB (le_refl _) prob H

theorem ErasesShape.fv_zero {x : Variable} {T : DataType} {e : Expression}
    (hs : ErasesShape x T e) : x ∉ FreeVariables e →
      ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq e T)
        (σ : Valuation Γc) (τ : Valuation Γq) (v : Value T),
        pureAmplitude d σ τ v = 0 := by
  induction hs with
  | var T =>
      intro hfv Γc Γq d σ τ v
      cases d with
      | hasTypeCVar _ => exact absurd (by simp [FreeVariables]) hfv
      | hasTypeQVar _ _ => exact absurd (by simp [FreeVariables]) hfv
      | hasTypePurePerm _ _ _ _ _ => exact absurd (by simp [FreeVariables]) hfv
  | @gphase T e0 γ hs_inner ih_inner =>
      intro hfv Γc Γq d σ τ v
      have hfv' : x ∉ FreeVariables e0 := by
        simpa only [FreeVariables, Expression.apply] using hfv
      have aux : ∀ n, ∀ {Γc Γq} (dd : PureDerivation Γc Γq (e0 ▹ Qunity.gphase T γ) T), dd.depth ≤ n →
          ∀ σ τ v, pureAmplitude dd σ τ v = 0 := by
        intro n
        induction n with
        | zero =>
            intro Γc Γq dd hd σ τ v
            cases dd <;> simp only [PureDerivation.depth] at hd <;> omega
        | succ n ihd =>
            intro Γc Γq dd hd σ τ v
            cases dd with
            | hasTypePureApp df de =>
                cases df with
                | hasTypeRphase dp =>
                    simp only [PureDerivation.depth] at hd
                    have hg : pureAmplitude (PureDerivation.hasTypePureApp (ProgramDerivation.hasTypeRphase dp) de) σ τ v
                        = phase γ * pureAmplitude de σ τ v :=
                      gphase_appAmplitude (γ := γ) dp de σ τ v
                    refine hg.trans ?_
                    rw [ih_inner hfv' de σ τ v, mul_zero]
            | hasTypePurePerm hw1 hw2 dd' hp1 hp2 =>
                simp only [PureDerivation.depth] at hd
                rw [pureAmplitude.eq_7]
                exact ihd dd' (by omega) _ _ _
      exact aux d.depth d (le_refl _) σ τ v
  | @pair0 T₀ T₁ a b hs_a ih_a =>
      intro hfv Γc Γq d σ τ v
      have hfv' : x ∉ FreeVariables a := by
        simp only [FreeVariables, Finset.mem_union, not_or] at hfv; exact hfv.1
      have aux : ∀ n, ∀ {Γc Γq} (dd : PureDerivation Γc Γq (#(a, b)) (T₀ ⊗ T₁)), dd.depth ≤ n →
          ∀ σ τ v, pureAmplitude dd σ τ v = 0 := by
        intro n
        induction n with
        | zero =>
            intro Γc Γq dd hd σ τ v
            cases dd <;> simp only [PureDerivation.depth] at hd <;> omega
        | succ n ihd =>
            intro Γc Γq dd hd σ τ v
            cases dd with
            | hasTypePurePair hG hD da db =>
                cases v with
                | pair v0 v1 =>
                    simp only [PureDerivation.depth] at hd
                    rw [pureAmplitude.eq_5, Value.unpair]
                    simp [ih_a hfv' da]
            | hasTypePurePerm hw1 hw2 dd' hp1 hp2 =>
                simp only [PureDerivation.depth] at hd
                rw [pureAmplitude.eq_7]
                exact ihd dd' (by omega) _ _ _
      exact aux d.depth d (le_refl _) σ τ v
  | @pair1 T₀ T₁ a b hs_b ih_b =>
      intro hfv Γc Γq d σ τ v
      have hfv' : x ∉ FreeVariables b := by
        simp only [FreeVariables, Finset.mem_union, not_or] at hfv; exact hfv.2
      have aux : ∀ n, ∀ {Γc Γq} (dd : PureDerivation Γc Γq (#(a, b)) (T₀ ⊗ T₁)), dd.depth ≤ n →
          ∀ σ τ v, pureAmplitude dd σ τ v = 0 := by
        intro n
        induction n with
        | zero =>
            intro Γc Γq dd hd σ τ v
            cases dd <;> simp only [PureDerivation.depth] at hd <;> omega
        | succ n ihd =>
            intro Γc Γq dd hd σ τ v
            cases dd with
            | hasTypePurePair hG hD da db =>
                cases v with
                | pair v0 v1 =>
                    simp only [PureDerivation.depth] at hd
                    rw [pureAmplitude.eq_5, Value.unpair]
                    simp [ih_b hfv' db]
            | hasTypePurePerm hw1 hw2 dd' hp1 hp2 =>
                simp only [PureDerivation.depth] at hd
                rw [pureAmplitude.eq_7]
                exact ihd dd' (by omega) _ _ _
      exact aux d.depth d (le_refl _) σ τ v
  | @ctrl Tc Tret ec l hs_bodies ih_bodies =>
      intro hfv Γc Γq d σ τ v
      have hfvb : ∀ b ∈ l.map Prod.snd, x ∉ FreeVariables b :=
        fun b hb hx => hfv (FreeVariables_subset_ctrl hb hx)
      have aux : ∀ n, ∀ {Γc Γq} (dd : PureDerivation Γc Γq (.coherentControl ec Tc l Tret) Tret),
          dd.depth ≤ n → ∀ σ τ v, pureAmplitude dd σ τ v = 0 := by
        intro n
        induction n with
        | zero =>
            intro Γc Γq dd hd σ τ v
            cases dd <;> simp only [PureDerivation.depth] at hd <;> omega
        | succ n ihd =>
            intro Γc Γq dd hd σ τ v
            cases dd with
            | hasTypeCtrl Γ Γ' Δ Δ' l_t e' Tc' Tret' hWF dMix hO dB hE =>
                simp only [PureDerivation.depth] at hd
                rw [pureAmplitude.eq_8]
                exact branchAmplitude_zero dB _ (fun dBody hb σ' τ' v' =>
                  ih_bodies _ (by simpa [List.map_map] using hb) (hfvb _ (by simpa [List.map_map] using hb)) dBody σ' τ' v') σ τ v
            | hasTypePurePerm hw1 hw2 dd' hp1 hp2 =>
                simp only [PureDerivation.depth] at hd
                rw [pureAmplitude.eq_7]
                exact ihd dd' (by omega) _ _ _
      exact aux d.depth d (le_refl _) σ τ v

/-! ## Classical/quantum disjointness of pure derivations -/

/-! Every pure derivation `PureDerivation Γ Δ e T` has disjoint classical and
quantum contexts.  This is derived from the rule premises (the `ctrl` rule's
combined `WellFormed`, the `qvar` freshness, and permutation invariance), so no
typing-rule change is needed.  It is the missing ingredient for the erasure
support argument. -/

theorem Context.disjoint_append_mid {Γ Δ Δ₀ Δ₁ : Context}
    (h0 : Context.Disjoint Γ (Δ ++ Δ₀)) (h1 : Context.Disjoint Γ (Δ ++ Δ₁)) :
    Context.Disjoint Γ (Δ ++ Δ₀ ++ Δ₁) := by
  unfold Context.Disjoint List.Disjoint at *
  intro a ha
  have h1' := h1 ha
  rw [List.map_append, List.mem_append] at h1'
  rw [List.map_append]
  intro h
  rw [List.mem_append] at h
  rcases h with h | h
  · exact h0 ha h
  · exact h1' (Or.inr h)

theorem pureQVar_disjoint {Γ : Context} {x : Variable} {T : DataType}
    (hx : x ∉ Γ.dom) : Context.Disjoint Γ [(x, T)] := by
  unfold Context.Disjoint List.Disjoint
  intro a ha hax
  simp only [List.map_cons, List.map_nil] at hax
  rw [List.mem_singleton] at hax
  subst hax
  exact hx (by rwa [Context.mem_dom_iff_in_context])

theorem PureDerivation.disjoint {Γ Δ : Context} {e : Expression} {T : DataType}
    (d : PureDerivation Γ Δ e T) : Context.Disjoint Γ Δ := by
  suffices h : ∀ n, ∀ {Γ Δ : Context} {e : Expression} {T : DataType}
      (d : PureDerivation Γ Δ e T), d.depth ≤ n → Context.Disjoint Γ Δ by
    exact h d.depth d (le_refl _)
  intro n
  induction n with
  | zero =>
      intro Γ Δ e T d hd
      cases d with
      | hasTypeUnit hΓ => unfold Context.Disjoint List.Disjoint; intro a ha; simp
      | hasTypeCVar hΓ => unfold Context.Disjoint List.Disjoint; intro a ha; simp
      | hasTypeQVar hΓ hx => exact pureQVar_disjoint hx
      | hasTypePurePair _ _ _ _ => simp only [PureDerivation.depth] at hd; omega
      | hasTypeCtrl _ _ _ _ _ _ _ _ _ _ _ _ _ => simp only [PureDerivation.depth] at hd; omega
      | hasTypePureApp _ _ => simp only [PureDerivation.depth] at hd; omega
      | hasTypePurePerm _ _ _ _ _ => simp only [PureDerivation.depth] at hd; omega
  | succ n ih =>
      intro Γ Δ e T d hd
      cases d with
      | hasTypeUnit hΓ => unfold Context.Disjoint List.Disjoint; intro a ha; simp
      | hasTypeCVar hΓ => unfold Context.Disjoint List.Disjoint; intro a ha; simp
      | hasTypeQVar hΓ hx => exact pureQVar_disjoint hx
      | hasTypePurePair hΓ hΔ d₀ d₁ =>
          simp only [PureDerivation.depth] at hd
          exact Context.disjoint_append_mid (ih d₀ (by omega)) (ih d₁ (by omega))
      | hasTypeCtrl Γa Γb Δa Δb l e Tctrl Tret hWF hMix hO hB hE =>
          have hWF' : Context.WellFormed ((Γa ++ Γb) ++ (Δa ++ Δb)) := by
            simpa only [← List.append_assoc] using hWF
          exact (Context.concatenation_well_formed_iff_disjoint.mp hWF').2.2
      | hasTypePureApp hf he =>
          simp only [PureDerivation.depth] at hd
          exact ih he (by omega)
      | hasTypePurePerm hΓ' hΔ' d hPermΓ hPermΔ =>
          simp only [PureDerivation.depth] at hd
          exact ((hPermΔ.map Prod.fst).disjoint_right).mp
            (((hPermΓ.map Prod.fst).disjoint_left).mp (ih d (by omega)))

/-! ## Name hygiene (the paper's implicit global-freshness convention) -/

/-! The paper's rules only require each context to have distinct variables; its
semantics (classical `σ` vs quantum `τ`, and name-based `Erases`) additionally
assumes that branch-local binders are globally fresh.  We isolate that
convention as `PureDerivation.Hygienic`: the branch-local names are distinct
and disjoint from the derivation's ambient context. -/

mutual
  /-- All variable names bound by `ctrl` branch-local contexts (with multiplicity),
  together with those of nested branch-local contexts. -/
  def PureDerivation.branchNamesList {Γ Δ : Context} {e : Expression} {T : DataType} :
      PureDerivation Γ Δ e T → List Variable
    | .hasTypeUnit _ | .hasTypeCVar _ | .hasTypeQVar .. => []
    | .hasTypePurePair _ _ d₀ d₁ => d₀.branchNamesList ++ d₁.branchNamesList
    | .hasTypeCtrl _ _ _ _ l _ _ _ _ dMix _ dB _ =>
        (l.map (fun p => p.2.map Prod.fst)).flatten ++ dMix.branchNamesList ++ dB.branchNamesList
    | .hasTypePureApp _ de => de.branchNamesList
    | .hasTypePurePerm _ _ d _ _ => d.branchNamesList

  def MixedDerivation.branchNamesList {Δ : Context} {e : Expression} {T : DataType} :
      MixedDerivation Δ e T → List Variable
    | .hasTypeMix _ dp => dp.branchNamesList
    | .hasMixedTypePerm _ d _ => d.branchNamesList
    | .hasMixedTypePair _ d₀ d₁ => d₀.branchNamesList ++ d₁.branchNamesList
    | .hasTypeTry _ d₀ d₁ => d₀.branchNamesList ++ d₁.branchNamesList
    | .hasMixedTypeApp df de => df.branchNamesList ++ de.branchNamesList

  def ProgramDerivation.branchNamesList {f : Program} {F : ProgramType} :
      ProgramDerivation f F → List Variable
    | .hasTypeGate | .hasTypeLeft | .hasTypeRight => []
    | .hasCoherentTypeAbs dp dq => dp.branchNamesList ++ dq.branchNamesList
    | .hasTypeRphase dp => dp.branchNamesList
    | .hasTypeChannel df => df.branchNamesList
    | .hasChannelTypeAbs dp dm => dp.branchNamesList ++ dm.branchNamesList

  def BranchDerivation.branchNamesList {Γ Γ' Δ Δ' : Context}
      {l : List ((Expression × Expression) × Context)} {T T' : DataType} :
      BranchDerivation Γ Γ' Δ Δ' l T T' → List Variable
    | .nil .. => []
    | .cons (Γⱼ := Γⱼ) dPat dBody b' =>
        (Γⱼ.map Prod.fst) ++ dPat.branchNamesList ++ dBody.branchNamesList ++ b'.branchNamesList
end

namespace PureDerivation

/-- The set of branch-local variable names. -/
def branchNames {Γ Δ : Context} {e : Expression} {T : DataType}
    (d : PureDerivation Γ Δ e T) : Finset Variable :=
  d.branchNamesList.toFinset

/-- The paper's implicit global-freshness convention: branch-local variables are
all distinct and disjoint from the derivation's ambient context. -/
def Hygienic {Γ Δ : Context} {e : Expression} {T : DataType}
    (d : PureDerivation Γ Δ e T) : Prop :=
  d.branchNamesList.Nodup ∧
    Disjoint d.branchNames (Context.dom Γ ∪ Context.dom Δ)

end PureDerivation

namespace PureDerivation

/-- Under the hygiene convention, a `ctrl`'s branch-local context is disjoint
from the whole `ctrl` context. -/
theorem ctrl_branch_disjoint
    {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {e : Expression} {T T' : DataType} {hWF hMix hO} {dB} {hE}
    (hhyg : (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF hMix hO dB hE).Hygienic)
    {p : (Expression × Expression) × Context} (hp : p ∈ l) :
    Disjoint (Context.dom p.2)
      (Context.dom (Γ ++ Γ') ∪ Context.dom (Δ ++ Δ')) := by
  have hsub : Context.dom p.2 ⊆
      (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF hMix hO dB hE).branchNames := by
    intro y hy
    rw [Context.mem_dom_iff_in_context] at hy
    rw [PureDerivation.branchNames, List.mem_toFinset]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatten.mpr ⟨p.2.map Prod.fst, List.mem_map.mpr ⟨p, hp, rfl⟩, hy⟩))
  exact hhyg.2.mono_left hsub

end PureDerivation

/-! ### Hygiene is inherited by branch bodies -/

namespace BranchDerivation
def branchNames {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {T T' : DataType} (dB : BranchDerivation Γ Γ' Δ Δ' l T T') : Finset Variable :=
  dB.branchNamesList.toFinset
end BranchDerivation

def BranchDerivation.HygienicBodies {Γ Γ' Δ Δ' : Context}
    {l : List ((Expression × Expression) × Context)} {T T' : DataType} :
    BranchDerivation Γ Γ' Δ Δ' l T T' → Prop
  | .nil .. => True
  | .cons (Γⱼ := Γⱼ) _ dBody b' =>
      PureDerivation.Hygienic dBody ∧ BranchDerivation.HygienicBodies b'

theorem BranchDerivation.hygienicBodies {Γ Γ' Δ Δ' : Context}
    {l : List ((Expression × Expression) × Context)} {T T' : DataType}
    (dB : BranchDerivation Γ Γ' Δ Δ' l T T')
    (hnd : dB.branchNamesList.Nodup)
    (hdisj : Disjoint dB.branchNames (Context.dom (Γ ++ Γ') ∪ Context.dom (Δ ++ Δ'))) :
    dB.HygienicBodies := by
  suffices h : ∀ n, ∀ {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
      {T T' : DataType} (dB : BranchDerivation Γ Γ' Δ Δ' l T T'), dB.depth ≤ n →
      dB.branchNamesList.Nodup →
      Disjoint dB.branchNames (Context.dom (Γ ++ Γ') ∪ Context.dom (Δ ++ Δ')) →
      dB.HygienicBodies by
    exact h dB.depth dB (le_refl _) hnd hdisj
  intro n
  induction n with
  | zero =>
      intro Γ Γ' Δ Δ' l T T' dB hd hnd hdisj
      cases dB with
      | nil => trivial
      | cons _ _ _ => simp only [BranchDerivation.depth] at hd; omega
  | succ n ih =>
      intro Γ Γ' Δ Δ' l T T' dB hd hnd hdisj
      cases dB with
      | nil => trivial
      | cons dPat dBody b' =>
          rename_i Γⱼ eⱼ eⱼ' l'
          simp only [BranchDerivation.depth] at hd
          have hun : (BranchDerivation.cons dPat dBody b').branchNamesList =
              (((Γⱼ.map Prod.fst) ++ dPat.branchNamesList) ++ dBody.branchNamesList)
                ++ b'.branchNamesList := rfl
          rw [hun] at hnd
          have hp := List.nodup_append.mp hnd
          have hi := List.nodup_append.mp hp.1
          refine ⟨?_, ?_⟩
          · constructor
            · exact hi.2.1
            · have hsub : dBody.branchNames ⊆
                  (BranchDerivation.cons dPat dBody b').branchNames := by
                intro y hy
                simp only [PureDerivation.branchNames, BranchDerivation.branchNames, List.mem_toFinset] at hy ⊢
                rw [hun]
                exact List.mem_append_left _ (List.mem_append_right _ hy)
              have hd_amb : Disjoint dBody.branchNames
                  (Context.dom (Γ ++ Γ') ∪ Context.dom (Δ ++ Δ')) :=
                hdisj.mono_left hsub
              have hd_branch : Disjoint dBody.branchNames (Context.dom Γⱼ) := by
                rw [Finset.disjoint_left]
                intro y hy1 hy2
                rw [Context.mem_dom_iff_in_context] at hy2
                simp only [PureDerivation.branchNames, List.mem_toFinset] at hy1
                exact (hi.2.2 y (List.mem_append_left _ hy2) y hy1) rfl
              rw [Context.dom_append (Γ ++ Γ') Γⱼ, Finset.disjoint_left]
              intro y hy hy2
              rw [Finset.mem_union] at hy2
              rcases hy2 with hy2 | hy2
              · rw [Finset.mem_union] at hy2
                rcases hy2 with hy2 | hy2
                · exact (Finset.disjoint_left.mp hd_amb) hy (Finset.mem_union_left _ hy2)
                · exact (Finset.disjoint_left.mp hd_branch) hy hy2
              · exact (Finset.disjoint_left.mp hd_amb) hy (Finset.mem_union_right _ hy2)
          · apply ih b' (by omega) hp.2.1 _
            have hsub : b'.branchNames ⊆
                (BranchDerivation.cons dPat dBody b').branchNames := by
              intro y hy
              simp only [BranchDerivation.branchNames, List.mem_toFinset] at hy ⊢
              rw [hun]
              exact List.mem_append_right _ hy
            exact hdisj.mono_left hsub

/-! ## Free variables lie in the context or in branch-local names -/

/-! For a pure/mixed/branch derivation, every free variable of its expression is
either in the ambient (classical or quantum) context or is one of the
branch-local names.  Under hygiene the latter is disjoint from the ambient
context, so a free ambient variable is genuinely in the context — the fact the
erasure support proof needs at the `pair` step. -/

namespace MixedDerivation
def branchNames {Δ : Context} {e : Expression} {T : DataType}
    (d : MixedDerivation Δ e T) : Finset Variable := d.branchNamesList.toFinset
end MixedDerivation

def FVUpTo (n : Nat) : Prop :=
  (∀ {Γ Δ : Context} {e : Expression} {T : DataType} (d : PureDerivation Γ Δ e T),
      d.depth ≤ n → FreeVariables e ⊆ Context.dom Γ ∪ Context.dom Δ ∪ d.branchNames) ∧
  (∀ {Δ : Context} {e : Expression} {T : DataType} (d : MixedDerivation Δ e T),
      d.depth ≤ n → FreeVariables e ⊆ Context.dom Δ ∪ d.branchNames) ∧
  (∀ {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
      {T T' : DataType} (dB : BranchDerivation Γ Γ' Δ Δ' l T T'),
      dB.depth ≤ n →
      FreeVariablesBranches (l.map Prod.fst) ⊆
        Context.dom (Γ ++ Γ') ∪ Context.dom (Δ ++ Δ') ∪ dB.branchNames)

theorem fvUpTo_base : FVUpTo 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γ Δ e T d hd
    cases d with
    | hasTypeUnit _ => rw [FreeVariables.eq_1]; exact Finset.empty_subset _
    | hasTypeCVar h =>
        intro y hy; rw [FreeVariables.eq_2] at hy
        simp only [Finset.mem_singleton] at hy; subst hy
        simp [PureDerivation.branchNames, PureDerivation.branchNamesList, Context.dom]
    | hasTypeQVar h hx =>
        intro y hy; rw [FreeVariables.eq_2] at hy
        simp only [Finset.mem_singleton] at hy; subst hy
        simp [PureDerivation.branchNames, PureDerivation.branchNamesList, Context.dom]
    | hasTypePurePair _ _ _ _ => simp only [PureDerivation.depth] at hd; omega
    | hasTypeCtrl _ _ _ _ _ _ _ _ _ _ _ _ _ => simp only [PureDerivation.depth] at hd; omega
    | hasTypePureApp _ _ => simp only [PureDerivation.depth] at hd; omega
    | hasTypePurePerm _ _ _ _ _ => simp only [PureDerivation.depth] at hd; omega
  · intro Δ e T d hd
    cases d <;> simp only [MixedDerivation.depth] at hd <;> omega
  · intro Γ Γ' Δ Δ' l T T' dB hd
    cases dB with
    | nil => rw [List.map_nil, FreeVariablesBranches]; exact Finset.empty_subset _
    | cons _ _ _ => simp only [BranchDerivation.depth] at hd; omega


theorem pure_fv_step {n : Nat} (ih : FVUpTo n) :
    ∀ {Γ Δ : Context} {e : Expression} {T : DataType} (d : PureDerivation Γ Δ e T),
      d.depth ≤ n + 1 → FreeVariables e ⊆ Context.dom Γ ∪ Context.dom Δ ∪ d.branchNames := by
  intro Γ Δ e T d hd
  cases d with
  | hasTypeUnit _ => rw [FreeVariables.eq_1]; exact Finset.empty_subset _
  | hasTypeCVar h =>
      intro y hy; rw [FreeVariables.eq_2] at hy
      simp only [Finset.mem_singleton] at hy; subst hy
      simp [PureDerivation.branchNames, PureDerivation.branchNamesList, Context.dom]
  | hasTypeQVar h hx =>
      intro y hy; rw [FreeVariables.eq_2] at hy
      simp only [Finset.mem_singleton] at hy; subst hy
      simp [PureDerivation.branchNames, PureDerivation.branchNamesList, Context.dom]
  | hasTypePurePair hΓ hΔ d₀ d₁ =>
      simp only [PureDerivation.depth] at hd
      intro y hy
      simp only [FreeVariables, Finset.mem_union] at hy
      simp only [PureDerivation.branchNames, PureDerivation.branchNamesList, List.toFinset_append,
        Context.dom_append, Finset.mem_union]
      rcases hy with hy | hy
      · have h := ih.1 d₀ (by omega) hy
        simp only [Finset.mem_union, Context.dom_append] at h
        tauto
      · have h := ih.1 d₁ (by omega) hy
        simp only [Finset.mem_union, Context.dom_append] at h
        tauto
  | hasTypeCtrl _ _ _ _ l _ _ _ _ dMix _ dB _ =>
      simp only [PureDerivation.depth] at hd
      intro y hy
      simp only [FreeVariables, Finset.mem_union] at hy
      simp only [PureDerivation.branchNames, PureDerivation.branchNamesList, List.toFinset_append,
        Context.dom_append, Finset.mem_union]
      rcases hy with hy | hy
      · have h := ih.2.1 dMix (by omega) hy
        simp only [MixedDerivation.branchNames, Finset.mem_union, Context.dom_append] at h
        tauto
      · have h := ih.2.2 dB (by omega) hy
        simp only [BranchDerivation.branchNames, Finset.mem_union, Context.dom_append] at h
        tauto
  | hasTypePureApp hf de =>
      simp only [PureDerivation.depth] at hd
      simpa [Expression.apply, FreeVariables, PureDerivation.branchNames, PureDerivation.branchNamesList] using
        ih.1 de (by omega)
  | hasTypePurePerm hΓ' hΔ' d hPermΓ hPermΔ =>
      simp only [PureDerivation.depth] at hd
      simp only [PureDerivation.branchNames, PureDerivation.branchNamesList]
      rw [← Context.permutation_preserves_dom hPermΓ,
        ← Context.permutation_preserves_dom hPermΔ]
      exact ih.1 d (by omega)


theorem mixed_fv_step {n : Nat} (ih : FVUpTo n) :
    ∀ {Δ : Context} {e : Expression} {T : DataType} (d : MixedDerivation Δ e T),
      d.depth ≤ n + 1 → FreeVariables e ⊆ Context.dom Δ ∪ d.branchNames := by
  intro Δ e T d hd
  cases d with
  | hasTypeMix hΔ dp =>
      simp only [MixedDerivation.depth] at hd
      simpa [MixedDerivation.branchNames, MixedDerivation.branchNamesList,
          PureDerivation.branchNames, PureDerivation.branchNamesList, Context.dom]
        using ih.1 dp (by omega)
  | hasMixedTypePerm hΔ' d hperm =>
      simp only [MixedDerivation.depth] at hd
      simp only [MixedDerivation.branchNames, MixedDerivation.branchNamesList]
      rw [← Context.permutation_preserves_dom hperm]
      exact ih.2.1 d (by omega)
  | hasMixedTypePair hΔ d₀ d₁ =>
      simp only [MixedDerivation.depth] at hd
      intro y hy
      simp only [FreeVariables, Finset.mem_union] at hy
      simp only [MixedDerivation.branchNames, MixedDerivation.branchNamesList,
        List.toFinset_append, Context.dom_append, Finset.mem_union]
      rcases hy with hy | hy
      · have h := ih.2.1 d₀ (by omega) hy
        simp only [Finset.mem_union, Context.dom_append] at h; tauto
      · have h := ih.2.1 d₁ (by omega) hy
        simp only [Finset.mem_union, Context.dom_append] at h; tauto
  | hasTypeTry hΔ d₀ d₁ =>
      simp only [MixedDerivation.depth] at hd
      intro y hy
      simp only [FreeVariables, Finset.mem_union] at hy
      simp only [MixedDerivation.branchNames, MixedDerivation.branchNamesList,
        List.toFinset_append, Context.dom_append, Finset.mem_union]
      rcases hy with hy | hy
      · have h := ih.2.1 d₀ (by omega) hy
        simp only [Finset.mem_union, Context.dom_append] at h; tauto
      · have h := ih.2.1 d₁ (by omega) hy
        simp only [Finset.mem_union, Context.dom_append] at h; tauto
  | hasMixedTypeApp df de =>
      simp only [MixedDerivation.depth] at hd
      intro y hy
      simp only [Expression.apply, FreeVariables, Finset.mem_union] at hy
      simp only [MixedDerivation.branchNames, MixedDerivation.branchNamesList,
        List.toFinset_append, Finset.mem_union]
      have h := ih.2.1 de (by omega) hy
      simp only [Finset.mem_union, Context.dom_append] at h; tauto

theorem branch_fv_step {n : Nat} (ih : FVUpTo n) :
    ∀ {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
      {T T' : DataType} (dB : BranchDerivation Γ Γ' Δ Δ' l T T'), dB.depth ≤ n + 1 →
      FreeVariablesBranches (l.map Prod.fst) ⊆
        Context.dom (Γ ++ Γ') ∪ Context.dom (Δ ++ Δ') ∪ dB.branchNames := by
  intro Γ Γ' Δ Δ' l T T' dB hd
  cases dB with
  | nil => rw [List.map_nil, FreeVariablesBranches]; exact Finset.empty_subset _
  | cons dPat dBody b' =>
      rename_i Γⱼ eⱼ eⱼ' l'
      simp only [BranchDerivation.depth] at hd
      intro y hy
      simp only [List.map_cons, FreeVariablesBranches, Finset.mem_union] at hy
      simp only [BranchDerivation.branchNames, BranchDerivation.branchNamesList,
        List.toFinset_append, Context.dom_append, Finset.mem_union]
      rcases hy with (hy | hy) | hy
      · have h := ih.1 dPat (by omega) hy
        simp only [Finset.mem_union, Context.dom_append] at h; tauto
      · have h := ih.1 dBody (by omega) hy
        simp only [Finset.mem_union, Context.dom_append] at h; tauto
      · have h := ih.2.2 b' (by omega) hy
        simp only [BranchDerivation.branchNames, Finset.mem_union, Context.dom_append] at h
        tauto

theorem fvUpTo_all (n : Nat) : FVUpTo n := by
  induction n with
  | zero => exact fvUpTo_base
  | succ n ih => exact ⟨pure_fv_step ih, mixed_fv_step ih, branch_fv_step ih⟩

/-! ## Erasure support: the `Supp` predicate -/

/-! A pure derivation is *supported on the erased variable* when a nonzero
amplitude forces the variable's value to equal `proj` of the output.  Two
supported derivations with the same `proj` and different variable values are
orthogonal.  `supp_var` is the base case (the `erasesVar` rule). -/

/-- A pure derivation is *supported on the erased variable*: if its amplitude at
output `v` is nonzero, then the erased variable's value is `proj v`. -/
def Supp {Γc Γq : Context} {e : Expression} {Tr : DataType}
    (d : PureDerivation Γc Γq e Tr) (x : Variable) (Tx : DataType)
    (proj : Value Tr → Value Tx) : Prop :=
  ∀ (σ : Valuation Γc) (τ : Valuation Γq) (v : Value Tr),
    pureAmplitude d σ τ v ≠ 0 → Valuation.lookup τ x Tx = some (proj v)

theorem supp_var (x : Variable) (T : DataType) (n : Nat) :
    ∃ proj : Value T → Value T,
      ∀ (e : Expression), e ∈ List.replicate n (.var x) →
        ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq e T)
          (_hx : (x, T) ∈ Γq),
          Supp d x T proj := by
  refine ⟨id, ?_⟩
  intro e he
  have hev : e = .var x := List.eq_of_mem_replicate he
  subst hev
  suffices h : ∀ m, ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq (.var x) T),
      d.depth ≤ m → ∀ (hx : (x, T) ∈ Γq), Supp d x T id by
    exact fun Γc Γq d hx => h d.depth d (le_refl _) hx
  intro m
  induction m with
  | zero =>
      intro Γc Γq d hd hx σ τ v hv
      cases d with
      | hasTypeCVar _ => simp at hx
      | hasTypeQVar h hq =>
          rw [pureAmplitude.eq_4] at hv
          cases τ with
          | cons w tail =>
              cases tail with
              | nil =>
                  simp only [Valuation.singleton] at hv ⊢
                  by_cases hvv : v = w
                  · rw [hvv, Valuation.lookup.eq_2, dite_eq_left ⟨rfl, rfl⟩]; rfl
                  · rw [ite_eq_right hvv] at hv; exact absurd rfl hv
      | hasTypePurePerm _ _ _ _ _ => simp only [PureDerivation.depth] at hd; omega
  | succ m ih =>
      intro Γc Γq d hd hx σ τ v hv
      cases d with
      | hasTypeCVar _ => simp at hx
      | hasTypeQVar h hq =>
          rw [pureAmplitude.eq_4] at hv
          cases τ with
          | cons w tail =>
              cases tail with
              | nil =>
                  simp only [Valuation.singleton] at hv ⊢
                  by_cases hvv : v = w
                  · rw [hvv, Valuation.lookup.eq_2, dite_eq_left ⟨rfl, rfl⟩]; rfl
                  · rw [ite_eq_right hvv] at hv; exact absurd rfl hv
      | hasTypePurePerm hΓ' hΔ' d' hpΓ hpΔ =>
          simp only [PureDerivation.depth] at hd
          rw [pureAmplitude.eq_7] at hv
          have hx' : (x, T) ∈ _ := hpΔ.mem_iff.mpr hx
          have hres := ih d' (by omega) hx' (Valuation.reorder hpΓ σ) (Valuation.reorder hpΔ τ) v hv
          rwa [Valuation.lookup_reorder hpΔ τ hx' hx] at hres

theorem gphase_unwrap_relax (n : Nat) :
    ∀ {x : Variable} {Tx T' : DataType} {Γc Γq : Context} {e : Expression} {γ : RealConstant}
      (d : PureDerivation Γc Γq (e ▹ gphase T' γ) T')
      (σ : Valuation Γc) (τ : Valuation Γq) (hx : (x, Tx) ∈ Γq), d.depth ≤ n →
      d.Hygienic →
      ∃ (Γc' Γq' : Context) (de : PureDerivation Γc' Γq' e T')
        (σ' : Valuation Γc') (τ' : Valuation Γq'),
        (x, Tx) ∈ Γq' ∧ τ'.lookup x Tx = τ.lookup x Tx ∧ de.Hygienic ∧
        ∀ v, pureAmplitude d σ τ v = phase γ * pureAmplitude de σ' τ' v := by
  induction n with
  | zero =>
      intro x Tx T' Γc Γq e γ d σ τ hx hd hh
      cases d with
      | hasTypePureApp df de => cases df <;> simp only [PureDerivation.depth] at hd <;> omega
      | hasTypePurePerm hw1 hw2 d' hp1 hp2 => simp only [PureDerivation.depth] at hd; omega
  | succ n ih =>
      intro x Tx T' Γc Γq e γ d σ τ hx hd hh
      cases d with
      | hasTypePureApp df de =>
          cases df with
          | hasTypeRphase dp =>
              exact ⟨Γc, Γq, de, σ, τ, hx, rfl, hh, fun v => gphase_appAmplitude dp de σ τ v⟩
      | hasTypePurePerm hw1 hw2 d' hp1 hp2 =>
          simp only [PureDerivation.depth] at hd
          have hx' : (x, Tx) ∈ _ := hp2.symm.mem_iff.mp hx
          have hh' : d'.Hygienic := by
            obtain ⟨hnd, hdisj⟩ := hh
            exact ⟨hnd, by
              rw [(Context.permutation_preserves_dom hp1).symm,
                  (Context.permutation_preserves_dom hp2).symm] at hdisj
              exact hdisj⟩
          obtain ⟨Γc', Γq', de, σ', τ', hx'', hlook, hdehyg, hamp⟩ :=
            ih d' (Valuation.reorder hp1 σ) (Valuation.reorder hp2 τ) hx' (by omega) hh'
          refine ⟨Γc', Γq', de, σ', τ', hx'', ?_, hdehyg, fun v => ?_⟩
          · rw [hlook, Valuation.lookup_reorder hp2 τ hx' hx]
          · rw [pureAmplitude.eq_7]; exact hamp v

theorem supp_gphase {x : Variable} {Tx : DataType} {T : DataType}
    {l1 l2 : List Expression} {e0 : Expression} {γ : RealConstant}
    (proj : Value T → Value Tx)
    (hprem : ∀ (e : Expression), e ∈ l1 ++ e0 :: l2 →
      ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq e T) (_hx : (x, Tx) ∈ Γq),
        d.Hygienic → Supp d x Tx proj) :
    ∀ (e : Expression), e ∈ l1 ++ (e0 ▹ gphase T γ) :: l2 →
      ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq e T) (_hx : (x, Tx) ∈ Γq),
        d.Hygienic → Supp d x Tx proj := by
  intro e he Γc Γq d hx hh
  simp only [List.mem_append, List.mem_cons] at he
  rcases he with he | rfl | he
  · exact hprem e (List.mem_append_left _ he) d hx hh
  · intro σ τ v hv
    obtain ⟨Γc', Γq', de, σ', τ', hx', hlook, hdehyg, hamp⟩ :=
      gphase_unwrap_relax d.depth d σ τ hx (le_refl _) hh
    have hde : pureAmplitude de σ' τ' v ≠ 0 := by
      intro h0; apply hv; rw [hamp v, h0, mul_zero]
    have hres := hprem e0 (List.mem_append_right _ (List.mem_cons_self)) de hx' hdehyg σ' τ' v hde
    rw [hlook] at hres
    exact hres
  · exact hprem e (List.mem_append_right _ (List.mem_cons_of_mem _ he)) d hx hh

/-- In a well-formed context a variable has a unique binding type. -/

theorem Context.WellFormed.binding_unique {Γ : Context} (h : Context.WellFormed Γ)
    {x : Variable} {S T : DataType} (hS : (x, S) ∈ Γ) (hT : (x, T) ∈ Γ) : S = T := by
  rw [Context.well_formed_iff_variables_distinct] at h
  rw [List.nodup_iff_pairwise_ne] at h
  rw [List.pairwise_iff_getElem] at h
  by_contra hne
  have hpair : (x, S) ≠ (x, T) := fun hh => hne (Prod.mk.inj hh).2
  obtain ⟨i, hi, hiS⟩ := List.getElem_of_mem hS
  obtain ⟨j, hj, hjT⟩ := List.getElem_of_mem hT
  have hmi : (Γ.map Prod.fst)[i]'(by simpa using hi) = x := by
    rw [List.getElem_map]; simp [hiS]
  have hmj : (Γ.map Prod.fst)[j]'(by simpa using hj) = x := by
    rw [List.getElem_map]; simp [hjT]
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact (h i j (by simpa using hi) (by simpa using hj) hlt) (hmi.trans hmj.symm)
  · subst heq; exact hpair (hiS.symm.trans hjT)
  · exact (h j i (by simpa using hj) (by simpa using hi) hgt) (hmj.trans hmi.symm)

theorem pureAmplitude_pair_split {Γc Δ Δ₀ Δ₁ : Context} {a b : Expression} {T₀ T₁ : DataType}
    (hΓ : Context.WellFormed Γc) (hΔ : Context.WellFormed (Δ ++ Δ₀ ++ Δ₁))
    (d₀ : PureDerivation Γc (Δ ++ Δ₀) a T₀) (d₁ : PureDerivation Γc (Δ ++ Δ₁) b T₁)
    (σ : Valuation Γc) (τ : Valuation ((Δ ++ Δ₀) ++ Δ₁))
    (v0 : Value T₀) (v1 : Value T₁) :
    pureAmplitude (.hasTypePurePair (Δ := Δ) (Δ₀ := Δ₀) (Δ₁ := Δ₁) hΓ hΔ d₀ d₁) σ τ (Value.pair v0 v1)
      = pureAmplitude d₀ σ (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1 v0 *
        pureAmplitude d₁ σ (((Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1.split
          (Γ := Δ) (Δ := Δ₀)).1.append (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).2) v1 := by
  simp only [pureAmplitude.eq_5, Value.unpair]
  rw [show (Valuation.split (Γ := Δ) (Δ := Δ₀ ++ Δ₁)
        (List.append_assoc Δ Δ₀ Δ₁ ▸ τ)).1.append
      (Valuation.split (Γ := Δ₀) (Δ := Δ₁)
        (Valuation.split (Γ := Δ) (Δ := Δ₀ ++ Δ₁)
          (List.append_assoc Δ Δ₀ Δ₁ ▸ τ)).2).1
      = (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1 from Valuation.pair_first_split hΔ τ]
  rw [show (Valuation.split (Γ := Δ) (Δ := Δ₀ ++ Δ₁)
        (List.append_assoc Δ Δ₀ Δ₁ ▸ τ)).1.append
      (Valuation.split (Γ := Δ₀) (Δ := Δ₁)
        (Valuation.split (Γ := Δ) (Δ := Δ₀ ++ Δ₁)
          (List.append_assoc Δ Δ₀ Δ₁ ▸ τ)).2).2
      = ((Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1.split
          (Γ := Δ) (Δ := Δ₀)).1.append
        (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).2 from Valuation.pair_second_split hΔ τ]

theorem Valuation.lookup_pair_second {Δ Δ₀ Δ₁ : Context}
    (hW : Context.WellFormed ((Δ ++ Δ₀) ++ Δ₁))
    (τ : Valuation ((Δ ++ Δ₀) ++ Δ₁)) :
    ∀ ⦃x : Variable⦄ ⦃S : DataType⦄, (x, S) ∈ Δ ++ Δ₁ →
      Valuation.lookup
        (((Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1.split
            (Γ := Δ) (Δ := Δ₀)).1.append
          (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).2) x S
        = Valuation.lookup τ x S := by
  intro x S hm
  have hnd : (((Δ ++ Δ₀) ++ Δ₁)).Nodup := Context.WellFormed.nodup hW
  have hnd' := List.nodup_append.mp hnd
  have hdisjR : ∀ a ∈ Δ ++ Δ₀, ∀ b ∈ Δ₁, a ≠ b := hnd'.2.2
  by_cases hΔ : (x, S) ∈ Δ
  · rw [Valuation.lookup_append_left _ _ hΔ,
      Valuation.lookup_split_left (Γ := Δ) (Δ := Δ₀)
        (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1 hΔ,
      Valuation.lookup_split_left (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ
        (List.mem_append_left Δ₀ hΔ)]
  · have hΔ₁ : (x, S) ∈ Δ₁ := by
      rcases List.mem_append.mp hm with h | h
      · exact absurd h hΔ
      · exact h
    have hnot : (x, S) ∉ Δ := hΔ
    have hnot' : (x, S) ∉ Δ ++ Δ₀ := fun h => hdisjR (x, S) h (x, S) hΔ₁ rfl
    rw [Valuation.lookup_append_right _ _ hΔ₁ hnot,
      Valuation.lookup_split_right (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ hΔ₁ hnot']

theorem Context.dom_subset_append_left (Γ Δ : Context) :
    Context.dom Γ ⊆ Context.dom (Γ ++ Δ) := by
  rw [Context.dom_append]; exact Finset.subset_union_left

theorem PureDerivation.hygienic_left {Γc Δ Δ₀ Δ₁ : Context} {a b : Expression} {T₀ T₁ : DataType}
    (hΓ : Context.WellFormed Γc) (hΔ : Context.WellFormed (Δ ++ Δ₀ ++ Δ₁))
    (d₀ : PureDerivation Γc (Δ ++ Δ₀) a T₀) (d₁ : PureDerivation Γc (Δ ++ Δ₁) b T₁)
    (hh : (PureDerivation.hasTypePurePair (Δ := Δ) (Δ₀ := Δ₀) (Δ₁ := Δ₁) hΓ hΔ d₀ d₁).Hygienic) :
    d₀.Hygienic := by
  obtain ⟨hnd, hdisj⟩ := hh
  have hpair : (PureDerivation.hasTypePurePair (Δ := Δ) (Δ₀ := Δ₀) (Δ₁ := Δ₁) hΓ hΔ d₀ d₁).branchNamesList
      = d₀.branchNamesList ++ d₁.branchNamesList := rfl
  have hsub : d₀.branchNames ⊆
      (PureDerivation.hasTypePurePair (Δ := Δ) (Δ₀ := Δ₀) (Δ₁ := Δ₁) hΓ hΔ d₀ d₁).branchNames := by
    intro y hy
    simp only [PureDerivation.branchNames, List.mem_toFinset] at hy ⊢
    rw [hpair]; exact List.mem_append_left _ hy
  constructor
  · rw [hpair] at hnd; exact (List.nodup_append.mp hnd).1
  · have hdom : Context.dom Γc ∪ Context.dom (Δ ++ Δ₀) ⊆
        Context.dom Γc ∪ Context.dom (Δ ++ Δ₀ ++ Δ₁) := by
      apply Finset.union_subset
      · exact Finset.subset_union_left
      · exact Finset.Subset.trans (Context.dom_subset_append_left (Δ ++ Δ₀) Δ₁)
          Finset.subset_union_right
    exact (hdisj.mono_left hsub).mono_right hdom

theorem supp_pair0 {x : Variable} {Tx T₀ T₁ : DataType} {l : List (Expression × Expression)}
    (proj0 : Value T₀ → Value Tx)
    (hprem : ∀ (a : Expression), a ∈ l.map Prod.fst →
      ∀ {Γc Γq : Context} (da : PureDerivation Γc Γq a T₀) (_hx : (x, Tx) ∈ Γq),
        da.Hygienic → Supp da x Tx proj0)
    {a b : Expression} (ha : a ∈ l.map Prod.fst) (hshape : ErasesShape x T₀ a) :
    ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq (#(a,b)) (T₀ ⊗ T₁)) (_hx : (x, Tx) ∈ Γq),
      d.Hygienic → Supp d x Tx (fun v => proj0 v.unpair.1) := by
  suffices h : ∀ m, ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq (#(a,b)) (T₀ ⊗ T₁)),
      d.depth ≤ m → (hx : (x, Tx) ∈ Γq) → d.Hygienic → Supp d x Tx (fun v => proj0 v.unpair.1) by
    exact fun Γc Γq d hx hh => h d.depth d (le_refl _) hx hh
  intro m
  induction m with
  | zero =>
      intro Γc Γq d hd hx hh σ τ v hv
      cases d <;> simp only [PureDerivation.depth] at hd <;> omega
  | succ m ih =>
      intro Γc Γq d hd hx hh
      have hdisj_d : Context.Disjoint Γc Γq := PureDerivation.disjoint d
      cases d with
      | hasTypePurePair hΓ hΔ d₀ d₁ =>
          rename_i Δ Δ₀ Δ₁
          intro σ τ v hv
          cases v with
          | pair v0 v1 =>
              have hA := pureAmplitude_pair_split hΓ hΔ d₀ d₁ σ τ v0 v1
              rw [hA] at hv
              have hA0 : pureAmplitude d₀ σ (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1 v0 ≠ 0 := by
                intro h0; apply hv; rw [h0, zero_mul]
              have hsub : d₀.branchNames ⊆
                  (PureDerivation.hasTypePurePair (Δ := Δ) (Δ₀ := Δ₀) (Δ₁ := Δ₁) hΓ hΔ d₀ d₁).branchNames := by
                intro y hy
                simp only [PureDerivation.branchNames, List.mem_toFinset] at hy ⊢
                rw [show (PureDerivation.hasTypePurePair (Δ := Δ) (Δ₀ := Δ₀) (Δ₁ := Δ₁) hΓ hΔ d₀ d₁).branchNamesList
                    = d₀.branchNamesList ++ d₁.branchNamesList from rfl]
                exact List.mem_append_left _ hy
              have hxdom : x ∈ (Δ ++ Δ₀ ++ Δ₁).map Prod.fst :=
                List.mem_map.mpr ⟨(x, Tx), hx, rfl⟩
              have hx0 : (x, Tx) ∈ (Δ ++ Δ₀) := by
                by_contra hnot
                have hzero : pureAmplitude d₀ σ (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1 v0 = 0 := by
                  apply ErasesShape.fv_zero hshape
                  intro hxFV
                  have hsub' := (fvUpTo_all d₀.depth).1 d₀ (le_refl _) hxFV
                  rw [Finset.mem_union, Finset.mem_union] at hsub'
                  rcases hsub' with (hsub' | hsub') | hsub'
                  · exfalso
                    have hΓc : x ∈ Γc.map Prod.fst := (Context.mem_dom_iff_in_context x Γc).mp hsub'
                    exact hdisj_d hΓc hxdom
                  · exfalso
                    obtain ⟨⟨y, S⟩, hmem, hyx⟩ :=
                      List.mem_map.mp ((Context.mem_dom_iff_in_context x (Δ ++ Δ₀)).mp hsub')
                    simp only at hyx
                    rw [hyx] at hmem
                    have hSq : (x, S) ∈ (Δ ++ Δ₀ ++ Δ₁) := List.mem_append_left _ hmem
                    have hu := Context.WellFormed.binding_unique hΔ hSq hx
                    exact hnot (hu ▸ hmem)
                  · exfalso
                    exact (Finset.disjoint_left.mp (hh.2.mono_left hsub)) hsub'
                      (Finset.mem_union_right _ ((Context.mem_dom_iff_in_context x (Δ ++ Δ₀ ++ Δ₁)).mpr
                        (List.mem_map.mpr ⟨(x, Tx), hx, rfl⟩)))
                exact hA0 hzero
              have hsupp := hprem a ha d₀ hx0 (PureDerivation.hygienic_left hΓ hΔ d₀ d₁ hh)
                σ (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1 v0 hA0
              rw [show Valuation.lookup τ x Tx =
                  Valuation.lookup (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1 x Tx
                from (Valuation.lookup_split_left τ hx0).symm]
              exact hsupp
      | hasTypePurePerm hΓ' hΔ' d' hpΓ hpΔ =>
          simp only [PureDerivation.depth] at hd
          have hx' : (x, Tx) ∈ _ := hpΔ.mem_iff.mpr hx
          have hh' : d'.Hygienic := by
            obtain ⟨hnd, hdisj⟩ := hh
            exact ⟨hnd, by
              rw [(Context.permutation_preserves_dom hpΓ).symm,
                  (Context.permutation_preserves_dom hpΔ).symm] at hdisj
              exact hdisj⟩
          intro σ τ v hv
          rw [pureAmplitude.eq_7] at hv
          have hres := ih d' (by omega) hx' hh' (Valuation.reorder hpΓ σ) (Valuation.reorder hpΔ τ) v hv
          rw [Valuation.lookup_reorder hpΔ τ hx' hx] at hres
          exact hres

theorem PureDerivation.hygienic_right {Γc Δ Δ₀ Δ₁ : Context} {a b : Expression} {T₀ T₁ : DataType}
    (hΓ : Context.WellFormed Γc) (hΔ : Context.WellFormed (Δ ++ Δ₀ ++ Δ₁))
    (d₀ : PureDerivation Γc (Δ ++ Δ₀) a T₀) (d₁ : PureDerivation Γc (Δ ++ Δ₁) b T₁)
    (hh : (PureDerivation.hasTypePurePair (Δ := Δ) (Δ₀ := Δ₀) (Δ₁ := Δ₁) hΓ hΔ d₀ d₁).Hygienic) :
    d₁.Hygienic := by
  obtain ⟨hnd, hdisj⟩ := hh
  have hpair : (PureDerivation.hasTypePurePair (Δ := Δ) (Δ₀ := Δ₀) (Δ₁ := Δ₁) hΓ hΔ d₀ d₁).branchNamesList
      = d₀.branchNamesList ++ d₁.branchNamesList := rfl
  have hsub : d₁.branchNames ⊆
      (PureDerivation.hasTypePurePair (Δ := Δ) (Δ₀ := Δ₀) (Δ₁ := Δ₁) hΓ hΔ d₀ d₁).branchNames := by
    intro y hy
    simp only [PureDerivation.branchNames, List.mem_toFinset] at hy ⊢
    rw [hpair]; exact List.mem_append_right _ hy
  constructor
  · rw [hpair] at hnd; exact (List.nodup_append.mp hnd).2.1
  · have hdom : Context.dom Γc ∪ Context.dom (Δ ++ Δ₁) ⊆
        Context.dom Γc ∪ Context.dom (Δ ++ Δ₀ ++ Δ₁) := by
      apply Finset.union_subset
      · exact Finset.subset_union_left
      · intro z hz
        simp only [Context.dom_append, Finset.mem_union] at hz ⊢
        tauto
    exact (hdisj.mono_left hsub).mono_right hdom

theorem supp_pair1 {x : Variable} {Tx T₀ T₁ : DataType} {l : List (Expression × Expression)}
    (proj1 : Value T₁ → Value Tx)
    (hprem : ∀ (b : Expression), b ∈ l.map Prod.snd →
      ∀ {Γc Γq : Context} (db : PureDerivation Γc Γq b T₁) (_hx : (x, Tx) ∈ Γq),
        db.Hygienic → Supp db x Tx proj1)
    {a b : Expression} (hb : b ∈ l.map Prod.snd) (hshape : ErasesShape x T₁ b) :
    ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq (#(a,b)) (T₀ ⊗ T₁)) (_hx : (x, Tx) ∈ Γq),
      d.Hygienic → Supp d x Tx (fun v => proj1 v.unpair.2) := by
  suffices h : ∀ m, ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq (#(a,b)) (T₀ ⊗ T₁)),
      d.depth ≤ m → (hx : (x, Tx) ∈ Γq) → d.Hygienic → Supp d x Tx (fun v => proj1 v.unpair.2) by
    exact fun Γc Γq d hx hh => h d.depth d (le_refl _) hx hh
  intro m
  induction m with
  | zero =>
      intro Γc Γq d hd hx hh σ τ v hv
      cases d <;> simp only [PureDerivation.depth] at hd <;> omega
  | succ m ih =>
      intro Γc Γq d hd hx hh
      have hdisj_d : Context.Disjoint Γc Γq := PureDerivation.disjoint d
      cases d with
      | hasTypePurePair hΓ hΔ d₀ d₁ =>
          rename_i Δ Δ₀ Δ₁
          intro σ τ v hv
          cases v with
          | pair v0 v1 =>
              have hA := pureAmplitude_pair_split hΓ hΔ d₀ d₁ σ τ v0 v1
              rw [hA] at hv
              have hA1 : pureAmplitude d₁ σ
                  (((Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1.split
                    (Γ := Δ) (Δ := Δ₀)).1.append
                  (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).2) v1 ≠ 0 := by
                intro h1; apply hv; rw [h1, mul_zero]
              have hsub : d₁.branchNames ⊆
                  (PureDerivation.hasTypePurePair (Δ := Δ) (Δ₀ := Δ₀) (Δ₁ := Δ₁) hΓ hΔ d₀ d₁).branchNames := by
                intro y hy
                simp only [PureDerivation.branchNames, List.mem_toFinset] at hy ⊢
                rw [show (PureDerivation.hasTypePurePair (Δ := Δ) (Δ₀ := Δ₀) (Δ₁ := Δ₁) hΓ hΔ d₀ d₁).branchNamesList
                    = d₀.branchNamesList ++ d₁.branchNamesList from rfl]
                exact List.mem_append_right _ hy
              have hxdom : x ∈ (Δ ++ Δ₀ ++ Δ₁).map Prod.fst := List.mem_map.mpr ⟨(x, Tx), hx, rfl⟩
              have hx1 : (x, Tx) ∈ (Δ ++ Δ₁) := by
                by_contra hnot
                have hzero : pureAmplitude d₁ σ
                    (((Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1.split
                      (Γ := Δ) (Δ := Δ₀)).1.append
                    (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).2) v1 = 0 := by
                  apply ErasesShape.fv_zero hshape
                  intro hxFV
                  have hsub' := (fvUpTo_all d₁.depth).1 d₁ (le_refl _) hxFV
                  rw [Finset.mem_union, Finset.mem_union] at hsub'
                  rcases hsub' with (hsub' | hsub') | hsub'
                  · exfalso
                    have hΓc : x ∈ Γc.map Prod.fst := (Context.mem_dom_iff_in_context x Γc).mp hsub'
                    exact hdisj_d hΓc hxdom
                  · exfalso
                    obtain ⟨⟨y, S⟩, hmem, hyx⟩ :=
                      List.mem_map.mp ((Context.mem_dom_iff_in_context x (Δ ++ Δ₁)).mp hsub')
                    simp only at hyx
                    rw [hyx] at hmem
                    have hmem' : (x, S) ∈ (Δ ++ Δ₀ ++ Δ₁) := by
                      rcases List.mem_append.mp hmem with h | h
                      · exact List.mem_append_left Δ₁ (List.mem_append_left Δ₀ h)
                      · exact List.mem_append_right (Δ ++ Δ₀) h
                    have hu := Context.WellFormed.binding_unique hΔ hmem' hx
                    exact hnot (hu ▸ hmem)
                  · exfalso
                    exact (Finset.disjoint_left.mp (hh.2.mono_left hsub)) hsub'
                      (Finset.mem_union_right _ ((Context.mem_dom_iff_in_context x (Δ ++ Δ₀ ++ Δ₁)).mpr
                        (List.mem_map.mpr ⟨(x, Tx), hx, rfl⟩)))
                exact hA1 hzero
              have hsupp := hprem b hb d₁ hx1 (PureDerivation.hygienic_right hΓ hΔ d₀ d₁ hh)
                σ (((Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).1.split
                    (Γ := Δ) (Δ := Δ₀)).1.append
                  (Valuation.split (Γ := Δ ++ Δ₀) (Δ := Δ₁) τ).2) v1 hA1
              rw [← Valuation.lookup_pair_second hΔ τ hx1]
              exact hsupp
      | hasTypePurePerm hΓ' hΔ' d' hpΓ hpΔ =>
          simp only [PureDerivation.depth] at hd
          have hx' : (x, Tx) ∈ _ := hpΔ.mem_iff.mpr hx
          have hh' : d'.Hygienic := by
            obtain ⟨hnd, hdisj⟩ := hh
            exact ⟨hnd, by
              rw [(Context.permutation_preserves_dom hpΓ).symm,
                  (Context.permutation_preserves_dom hpΔ).symm] at hdisj
              exact hdisj⟩
          intro σ τ v hv
          rw [pureAmplitude.eq_7] at hv
          have hres := ih d' (by omega) hx' hh' (Valuation.reorder hpΓ σ) (Valuation.reorder hpΔ τ) v hv
          rw [Valuation.lookup_reorder hpΔ τ hx' hx] at hres
          exact hres

theorem branchAmplitude_support {Γ Γ' Δ Δ' : Context} {T T' : DataType}
    {l : List ((Expression × Expression) × Context)}
    (x : Variable) (Tx : DataType) (proj : Value T' → Value Tx)
    (dB : BranchDerivation Γ Γ' Δ Δ' l T T') (prob : Value T → ℂ)
    (hhb : dB.HygienicBodies)
    (H : ∀ {Γⱼ : Context} {eⱼ' : Expression}
        (dBody : PureDerivation (Γ ++ Γ' ++ Γⱼ) (Δ ++ Δ') eⱼ' T'),
        eⱼ' ∈ l.map (Prod.snd ∘ Prod.fst) → dBody.Hygienic →
        ∀ (σ : Valuation (Γ ++ Γ' ++ Γⱼ))
          (τ : Valuation (Δ ++ Δ')) (v : Value T'),
          pureAmplitude dBody σ τ v ≠ 0 → Valuation.lookup τ x Tx = some (proj v)) :
    ∀ (σ : Valuation (Γ ++ Γ')) (τ : Valuation (Δ ++ Δ')) (v : Value T'),
      branchAmplitude dB prob σ τ v ≠ 0 → Valuation.lookup τ x Tx = some (proj v) := by
  have aux : ∀ n, ∀ {l : List ((Expression × Expression) × Context)}
      (dB : BranchDerivation Γ Γ' Δ Δ' l T T'), dB.depth ≤ n → dB.HygienicBodies →
      ∀ (prob : Value T → ℂ),
      (∀ {Γⱼ : Context} {eⱼ' : Expression}
        (dBody : PureDerivation (Γ ++ Γ' ++ Γⱼ) (Δ ++ Δ') eⱼ' T'),
        eⱼ' ∈ l.map (Prod.snd ∘ Prod.fst) → dBody.Hygienic →
        ∀ (σ : Valuation (Γ ++ Γ' ++ Γⱼ))
          (τ : Valuation (Δ ++ Δ')) (v : Value T'),
          pureAmplitude dBody σ τ v ≠ 0 → Valuation.lookup τ x Tx = some (proj v)) →
      ∀ (σ : Valuation (Γ ++ Γ')) (τ : Valuation (Δ ++ Δ')) (v : Value T'),
        branchAmplitude dB prob σ τ v ≠ 0 → Valuation.lookup τ x Tx = some (proj v) := by
    intro n
    induction n with
    | zero =>
        intro l dB hd hhb prob H σ τ v hp
        cases dB with
        | nil => rw [branchAmplitude.eq_1] at hp; exact absurd rfl hp
        | cons dPat dBody b' => simp only [BranchDerivation.depth] at hd; omega
    | succ n ih =>
        intro l dB hd hhb prob H σ τ v hp
        cases dB with
        | nil => rw [branchAmplitude.eq_1] at hp; exact absurd rfl hp
        | cons dPat dBody b' =>
            simp only [BranchDerivation.depth] at hd
            obtain ⟨hdBodyHyg, hb'Hyg⟩ := hhb
            rw [branchAmplitude.eq_2] at hp
            by_cases hhead : (List.map (fun u =>
                  prob u * (List.map (fun σⱼ =>
                    star (pureAmplitude dPat Valuation.nil σⱼ u) *
                      pureAmplitude dBody (σ.append σⱼ) τ v)
                    (Valuation.enum _)).sum) (Value.enum T)).sum = 0
            · rw [hhead, zero_add] at hp
              exact ih b' (by omega) hb'Hyg prob
                (fun dBody' hb' hyg' σ' τ' v' =>
                  H dBody' (List.mem_cons_of_mem _ hb') hyg' σ' τ' v') σ τ v hp
            · rw [Value.sum_enum] at hhead
              obtain ⟨u, _hu, hpu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hhead
              have hu2 : (List.map (fun σⱼ =>
                    star (pureAmplitude dPat Valuation.nil σⱼ u) *
                      pureAmplitude dBody (σ.append σⱼ) τ v)
                    (Valuation.enum _)).sum ≠ 0 :=
                fun h0 => hpu (by rw [h0, mul_zero])
              rw [Valuation.sum_enum] at hu2
              obtain ⟨σⱼ, _hσⱼ, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu2
              have hbody : pureAmplitude dBody (σ.append σⱼ) τ v ≠ 0 := by
                intro h0; exact hb (by rw [h0, mul_zero])
              exact H dBody (by simp) hdBodyHyg (σ.append σⱼ) τ v hbody
  exact aux dB.depth dB (le_refl _) hhb prob H

theorem PureDerivation.ctrl_branchHygienic
    {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {e : Expression} {T T' : DataType} {hWF hMix hO dB hE}
    (hh : (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF hMix hO dB hE).Hygienic) :
    dB.HygienicBodies := by
  obtain ⟨hnd, hdisj⟩ := hh
  have hun : (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF hMix hO dB hE).branchNamesList
      = ((l.map (fun p => p.2.map Prod.fst)).flatten ++ hMix.branchNamesList) ++ dB.branchNamesList := rfl
  have hsub : dB.branchNames ⊆
      (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF hMix hO dB hE).branchNames := by
    intro y hy
    simp only [BranchDerivation.branchNames, PureDerivation.branchNames,
      List.mem_toFinset] at hy ⊢
    rw [hun]; exact List.mem_append_right _ hy
  have hndB : dB.branchNamesList.Nodup := by
    rw [hun] at hnd
    exact (List.nodup_append.mp hnd).2.1
  exact BranchDerivation.hygienicBodies dB hndB (hdisj.mono_left hsub)

theorem supp_ctrl {x : Variable} {Tx Tctrl T' : DataType}
    {e0 : Expression} {lB : List (Expression × Expression)}
    (proj : Value T' → Value Tx)
    (hprem : ∀ (e' : Expression), e' ∈ lB.map Prod.snd →
      ∀ {Γc Γq : Context} (db : PureDerivation Γc Γq e' T') (_hx : (x, Tx) ∈ Γq),
        db.Hygienic → Supp db x Tx proj) :
    ∀ {Γc Γq : Context}
      (d : PureDerivation Γc Γq (.coherentControl e0 Tctrl lB T') T')
      (_hx : (x, Tx) ∈ Γq), d.Hygienic → Supp d x Tx proj := by
  suffices h : ∀ m, ∀ {Γc Γq : Context}
      (d : PureDerivation Γc Γq (.coherentControl e0 Tctrl lB T') T'),
      d.depth ≤ m → (hx : (x, Tx) ∈ Γq) → d.Hygienic → Supp d x Tx proj by
    exact fun Γc Γq d hx hh => h d.depth d (le_refl _) hx hh
  intro m
  induction m with
  | zero =>
      intro Γc Γq d hd hx hh σ τ v hv
      cases d <;> simp only [PureDerivation.depth] at hd <;> omega
  | succ m ih =>
      intro Γc Γq d hd hx hh
      cases d with
      | hasTypeCtrl Γ₀ Γ₁ Δ₀ Δ₁ l_t e' Tc' Tr' hWF dMix hO dB hE =>
          intro σ τ v hv
          rw [pureAmplitude.eq_8] at hv
          exact branchAmplitude_support x Tx proj dB
            (fun u => mixedAmplitude dMix (σ.split.1.append τ.split.1)
              (σ.split.1.append τ.split.1) u u)
            (PureDerivation.ctrl_branchHygienic hh)
            (fun dBody hmem hbodhyg σ' τ' v' hv' =>
              hprem _ (by simpa [List.map_map] using hmem) dBody hx hbodhyg σ' τ' v' hv')
            σ τ v hv
      | hasTypePurePerm hΓ' hΔ' d' hpΓ hpΔ =>
          simp only [PureDerivation.depth] at hd
          have hx' : (x, Tx) ∈ _ := hpΔ.mem_iff.mpr hx
          have hh' : d'.Hygienic := by
            obtain ⟨hnd, hdisj⟩ := hh
            exact ⟨hnd, by
              rw [(Context.permutation_preserves_dom hpΓ).symm,
                  (Context.permutation_preserves_dom hpΔ).symm] at hdisj
              exact hdisj⟩
          intro σ τ v hv
          rw [pureAmplitude.eq_7] at hv
          have hres := ih d' (by omega) hx' hh' (Valuation.reorder hpΓ σ) (Valuation.reorder hpΔ τ) v hv
          rw [Valuation.lookup_reorder hpΔ τ hx' hx] at hres
          exact hres

/-- List-level support for an `Erases` derivation: there is a type `Tx` and a
projection `proj` such that every body in the list whose derivation outputs `v`
with nonzero amplitude has the erased variable's value equal to `proj v`. -/
def ErasesSem (x : Variable) (T' : DataType) (bs : List Expression) : Prop :=
  ∃ (Tx : DataType) (proj : Value T' → Value Tx),
    ∀ (e : Expression), e ∈ bs → ∀ {Γc Γq : Context}
      (d : PureDerivation Γc Γq e T') (_hx : (x, Tx) ∈ Γq),
      d.Hygienic → Supp d x Tx proj

theorem Erases.sem {x : Variable} {T' : DataType} {bs : List Expression}
    (h : Erases x T' bs) : ErasesSem x T' bs := by
  induction h with
  | erasesVar n T =>
      obtain ⟨proj, hp⟩ := supp_var x T n
      exact ⟨T, proj, fun e he Γc Γq d hx _hh => hp e he d hx⟩
  | erasesGphase T l1 e0 l2 γ h_inner ih =>
      obtain ⟨Tx, proj, hsem⟩ := ih
      exact ⟨Tx, proj, fun e he Γc Γq d hx hh =>
        supp_gphase proj hsem e he d hx hh⟩
  | erasesCtrl T T' e l l1 l2 h_inner ih =>
      obtain ⟨Tx, proj, hsem⟩ := ih
      refine ⟨Tx, proj, ?_⟩
      intro e0 he0 Γc Γq d hx hh
      simp only [List.mem_append, List.mem_cons] at he0
      rcases he0 with he0 | rfl | he0
      · exact hsem e0 (List.mem_append_left _ (List.mem_append_left _ he0)) d hx hh
      · exact supp_ctrl proj (fun b hb Γc' Γq' db hx' hh' =>
          hsem b (List.mem_append_left _ (List.mem_append_right _ hb)) db hx' hh') d hx hh
      · exact hsem e0 (List.mem_append_right _ he0) d hx hh
  | erasesPair0 T₀ T₁ l h_inner ih =>
      obtain ⟨Tx, proj0, hsem⟩ := ih
      refine ⟨Tx, (fun v => proj0 v.unpair.1), ?_⟩
      intro e he Γc Γq d hx hh
      simp only [List.mem_map] at he
      obtain ⟨p, hp, rfl⟩ := he
      exact supp_pair0 proj0
        (fun a ha Γc' Γq' da hx' hh' => hsem a ha da hx' hh')
        (List.mem_map.mpr ⟨p, hp, rfl⟩)
        (Erases.shape h_inner p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)) d hx hh
  | erasesPair1 T₀ T₁ l h_inner ih =>
      obtain ⟨Tx, proj1, hsem⟩ := ih
      refine ⟨Tx, (fun v => proj1 v.unpair.2), ?_⟩
      intro e he Γc Γq d hx hh
      simp only [List.mem_map] at he
      obtain ⟨p, hp, rfl⟩ := he
      exact supp_pair1 proj1
        (fun b hb Γc' Γq' db hx' hh' => hsem b hb db hx' hh')
        (List.mem_map.mpr ⟨p, hp, rfl⟩)
        (Erases.shape h_inner p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩)) d hx hh

theorem Supp.sum_mul_star_eq_zero {Γc1 Γc2 Γq1 Γq2 : Context} {e1 e2 : Expression}
    {Tr : DataType} {d1 : PureDerivation Γc1 Γq1 e1 Tr} {d2 : PureDerivation Γc2 Γq2 e2 Tr}
    {x : Variable} {Tx : DataType} {proj : Value Tr → Value Tx}
    (h1 : Supp d1 x Tx proj) (h2 : Supp d2 x Tx proj)
    (σ1 : Valuation Γc1) (σ2 : Valuation Γc2)
    (τ1 : Valuation Γq1) (τ2 : Valuation Γq2)
    (hne : Valuation.lookup τ1 x Tx ≠ Valuation.lookup τ2 x Tx) :
    ∑ v, pureAmplitude d1 σ1 τ1 v * star (pureAmplitude d2 σ2 τ2 v) = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  by_cases h0 : pureAmplitude d1 σ1 τ1 v = 0
  · rw [h0, zero_mul]
  · by_cases h0' : pureAmplitude d2 σ2 τ2 v = 0
    · rw [h0', star_zero, mul_zero]
    · exact absurd ((h1 σ1 τ1 v h0).trans (h2 σ2 τ2 v h0').symm) hne

theorem ctrl_diag_of_support
    {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {e : Expression} {T T' : DataType}
    (hWF : Context.WellFormed (Γ ++ Γ' ++ Δ ++ Δ'))
    (dMix : MixedDerivation (Γ ++ Δ) e T)
    (hO : Ortho T (l.map (Prod.fst ∘ Prod.fst)))
    (dB : BranchDerivation Γ Γ' Δ Δ' l T T')
    (hE : ∀ x, x ∈ Context.dom Δ → Erases x T' (l.map (Prod.snd ∘ Prod.fst)))
    (σ : Valuation (Γ ++ Γ'))
    (hh : (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE).Hygienic)
    (halign : ∀ x, x ∈ Context.dom Δ →
      ∃ (Tx : DataType) (proj : Value T' → Value Tx),
        (x, Tx) ∈ Δ ∧
        ∀ (e' : Expression), e' ∈ l.map (Prod.snd ∘ Prod.fst) →
          ∀ {Γc Γq : Context} (dBody : PureDerivation Γc Γq e' T')
            (_hxq : (x, Tx) ∈ Γq), dBody.Hygienic → Supp dBody x Tx proj) :
    ∀ (δ δ' : Valuation Δ), δ ≠ δ' → ∀ (a a' : Valuation Δ'),
      ∑ v : Value T',
        PureMatrix (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ (δ.append a) v *
        star (PureMatrix (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ (δ'.append a') v) = 0 := by
  -- abbreviation for the ctrl derivation
  let d := PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE
  let probD : Valuation Δ → Value T → ℂ := fun δ u =>
    mixedAmplitude dMix
      ((Valuation.split (Γ := Γ) (Δ := Γ') σ).1.append δ)
      ((Valuation.split (Γ := Γ) (Δ := Γ') σ).1.append δ) u u
  have hprob : ∀ (δ : Valuation Δ) (a : Valuation Δ'),
      (Valuation.split (Γ := Δ) (Δ := Δ') (δ.append a)).1 = δ := by
    intro δ a; rw [Valuation.split_append]
  have hamp : ∀ (δ : Valuation Δ) (a : Valuation Δ') (v : Value T'),
      PureMatrix d σ (δ.append a) v = branchAmplitude dB (probD δ) σ (δ.append a) v := by
    intro δ a v
    rw [PureMatrix, pureAmplitude.eq_8]
    congr 1
    funext u
    rw [hprob δ a]
  -- well-formedness of Δ, for valuation extensionality
  have hΔΔ' : Context.WellFormed (Δ ++ Δ') := Context.WellFormed.of_append_right4 hWF
  have hΔ : Context.WellFormed Δ := (Context.concatenation_well_formed_iff_disjoint.mp hΔΔ').1
  have hΔnodup : Δ.Nodup := Context.WellFormed.nodup hΔ
  have hhb : dB.HygienicBodies := PureDerivation.ctrl_branchHygienic hh
  intro δ δ' hne a a'
  -- find an erased variable where δ and δ' differ
  have hex : ∃ (x : Variable) (S : DataType), (x, S) ∈ Δ ∧
      Valuation.lookup δ x S ≠ Valuation.lookup δ' x S := by
    by_contra h
    apply hne
    apply Valuation.ext hΔnodup
    intro x S hxS
    by_contra hne2
    exact h ⟨x, S, hxS, hne2⟩
  obtain ⟨x, S, hxS, hneS⟩ := hex
  have hxdom : x ∈ Context.dom Δ :=
    (Context.mem_dom_iff_in_context x Δ).mpr (List.mem_map.mpr ⟨(x, S), hxS, rfl⟩)
  obtain ⟨Tx, proj, hxT, hsupp⟩ := halign x hxdom
  have hTxS : Tx = S := Context.WellFormed.binding_unique hΔ hxT hxS
  have hne_x : Valuation.lookup δ x Tx ≠ Valuation.lookup δ' x Tx := by
    rw [hTxS]; exact hneS
  -- the common body-support hypothesis, as needed by branchAmplitude_support
  have H : ∀ {Γⱼ : Context} {eⱼ' : Expression}
      (dBody : PureDerivation (Γ ++ Γ' ++ Γⱼ) (Δ ++ Δ') eⱼ' T'),
      eⱼ' ∈ l.map (Prod.snd ∘ Prod.fst) → dBody.Hygienic →
      ∀ (σ' : Valuation (Γ ++ Γ' ++ Γⱼ)) (τ' : Valuation (Δ ++ Δ')) (v' : Value T'),
        pureAmplitude dBody σ' τ' v' ≠ 0 → Valuation.lookup τ' x Tx = some (proj v') := by
    intro Γⱼ eⱼ' dBody hmem hbodhyg σ' τ' v' hamp'
    exact hsupp eⱼ' hmem dBody (List.mem_append_left Δ' hxT) hbodhyg σ' τ' v' hamp'
  -- pointwise: the two amplitudes cannot both be nonzero
  apply Finset.sum_eq_zero
  intro v _
  by_cases h1 : branchAmplitude dB (probD δ) σ (δ.append a) v = 0
  · rw [hamp δ a v, hamp δ' a' v, h1, zero_mul]
  · by_cases h2 : branchAmplitude dB (probD δ') σ (δ'.append a') v = 0
    · rw [hamp δ a v, hamp δ' a' v, h2, star_zero, mul_zero]
    · have hl1 := branchAmplitude_support x Tx proj dB (probD δ) hhb H σ (δ.append a) v h1
      have hl2 := branchAmplitude_support x Tx proj dB (probD δ') hhb H σ (δ'.append a') v h2
      rw [Valuation.lookup_append_left _ _ hxT] at hl1
      rw [Valuation.lookup_append_left _ _ hxT] at hl2
      exact absurd (hl1.trans hl2.symm) hne_x

theorem binding_var_align (x : Variable) (T : DataType) (n : Nat) :
    ∀ (e : Expression), e ∈ List.replicate n (.var x) →
      ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq e T),
        x ∉ Context.dom Γc → x ∉ d.branchNames →
        (x, T) ∈ Γq ∨ ∀ (σ : Valuation Γc) (τ : Valuation Γq) (v : Value T),
          pureAmplitude d σ τ v = 0 := by
  intro e he
  have hev : e = .var x := List.eq_of_mem_replicate he
  subst hev
  suffices h : ∀ m, ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq (.var x) T),
      d.depth ≤ m → x ∉ Context.dom Γc → x ∉ d.branchNames →
      (x, T) ∈ Γq ∨ ∀ (σ : Valuation Γc) (τ : Valuation Γq) (v : Value T),
        pureAmplitude d σ τ v = 0 by
    exact fun Γc Γq d => h d.depth d (le_refl _)
  intro m
  induction m with
  | zero =>
      intro Γc Γq d hd hx hb
      cases d with
      | hasTypeCVar hΓ =>
          exfalso
          apply hx
          rw [Context.mem_dom_iff_in_context]
          exact List.mem_map.mpr ⟨(x, T), by simp, rfl⟩
      | hasTypeQVar h hq => exact Or.inl (by simp)
      | hasTypePurePerm _ _ _ _ _ => simp only [PureDerivation.depth] at hd; omega
  | succ m ih =>
      intro Γc Γq d hd hx hb
      cases d with
      | hasTypeCVar hΓ =>
          exfalso
          apply hx
          rw [Context.mem_dom_iff_in_context]
          exact List.mem_map.mpr ⟨(x, T), by simp, rfl⟩
      | hasTypeQVar h hq => exact Or.inl (by simp)
      | hasTypePurePerm hΓ' hΔ' d' hpΓ hpΔ =>
          rename_i Γ₀ Δ₀
          simp only [PureDerivation.depth] at hd
          have hx' : x ∉ Context.dom Γ₀ := by
            rw [Context.permutation_preserves_dom hpΓ]; exact hx
          have hb' : x ∉ d'.branchNames := by
            simpa only [PureDerivation.branchNames, PureDerivation.branchNamesList] using hb
          rcases ih d' (by omega) hx' hb' with h | h
          · left
            exact hpΔ.mem_iff.mp h
          · right
            intro σ τ v
            rw [pureAmplitude.eq_7]
            exact h (Valuation.reorder hpΓ σ) (Valuation.reorder hpΔ τ) v

theorem binding_gphase_align {x : Variable} {Tx : DataType} {T : DataType}
    {l1 l2 : List Expression} {e0 : Expression} {γ : RealConstant}
    (halign : ∀ (e : Expression), e ∈ l1 ++ e0 :: l2 →
      ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq e T),
        x ∉ Context.dom Γc → x ∉ d.branchNames →
        (x, Tx) ∈ Γq ∨ ∀ (σ : Valuation Γc) (τ : Valuation Γq) (v : Value T),
          pureAmplitude d σ τ v = 0) :
    ∀ (e : Expression), e ∈ l1 ++ (e0 ▹ gphase T γ) :: l2 →
      ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq e T),
        x ∉ Context.dom Γc → x ∉ d.branchNames →
        (x, Tx) ∈ Γq ∨ ∀ (σ : Valuation Γc) (τ : Valuation Γq) (v : Value T),
          pureAmplitude d σ τ v = 0 := by
  intro e he
  simp only [List.mem_append, List.mem_cons] at he
  rcases he with he | rfl | he
  · exact halign e (List.mem_append_left _ he)
  · intro Γc Γq d hx hb
    suffices h : ∀ m, ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq (e0 ▹ gphase T γ) T),
        d.depth ≤ m → x ∉ Context.dom Γc → x ∉ d.branchNames →
        (x, Tx) ∈ Γq ∨ ∀ (σ : Valuation Γc) (τ : Valuation Γq) (v : Value T),
          pureAmplitude d σ τ v = 0 by
      exact h d.depth d (le_refl _) hx hb
    intro m
    induction m with
    | zero =>
        intro Γc Γq d hd hx hb
        cases d with
        | hasTypePureApp df de => cases df <;> simp only [PureDerivation.depth] at hd <;> omega
        | hasTypePurePerm _ _ _ _ _ => simp only [PureDerivation.depth] at hd; omega
    | succ m ih =>
        intro Γc Γq d hd hx hb
        cases d with
        | hasTypePureApp df de =>
            cases df with
            | hasTypeRphase dp =>
                have hbde : x ∉ de.branchNames := by
                  simpa only [PureDerivation.branchNames, PureDerivation.branchNamesList] using hb
                rcases halign e0 (by simp) de hx hbde with hmem | hzero
                · exact Or.inl hmem
                · right
                  intro σ τ v
                  simp only [gphase]
                  rw [gphase_appAmplitude dp de σ τ v, hzero σ τ v, mul_zero]
        | hasTypePurePerm hΓ' hΔ' d' hpΓ hpΔ =>
            rename_i Γ₀ Δ₀
            simp only [PureDerivation.depth] at hd
            have hx' : x ∉ Context.dom Γ₀ := by
              rw [Context.permutation_preserves_dom hpΓ]; exact hx
            have hb' : x ∉ d'.branchNames := by
              simpa only [PureDerivation.branchNames, PureDerivation.branchNamesList] using hb
            have hres := ih d' (by omega) hx' hb'
            rcases hres with hmem | hzero
            · exact Or.inl (hpΔ.mem_iff.mp hmem)
            · right
              intro σ τ v
              rw [pureAmplitude.eq_7]
              exact hzero (Valuation.reorder hpΓ σ) (Valuation.reorder hpΔ τ) v
  · exact halign e (List.mem_append_right _ (List.mem_cons_of_mem _ he))

theorem binding_pair0_align {x : Variable} {Tx T₀ T₁ : DataType}
    {l : List (Expression × Expression)}
    (halign0 : ∀ (a : Expression), a ∈ l.map Prod.fst →
      ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq a T₀),
        x ∉ Context.dom Γc → x ∉ d.branchNames →
        (x, Tx) ∈ Γq ∨ ∀ (σ : Valuation Γc) (τ : Valuation Γq) (v : Value T₀),
          pureAmplitude d σ τ v = 0) :
    ∀ (e : Expression), e ∈ l.map (fun p => #(p.1, p.2)) →
      ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq e (T₀ ⊗ T₁)),
        x ∉ Context.dom Γc → x ∉ d.branchNames →
        (x, Tx) ∈ Γq ∨ ∀ (σ : Valuation Γc) (τ : Valuation Γq) (v : Value (T₀ ⊗ T₁)),
          pureAmplitude d σ τ v = 0 := by
  intro e he Γc Γq d hx hb
  simp only [List.mem_map] at he
  obtain ⟨p, _hp, rfl⟩ := he
  -- membership in the erased list for the first component
  have hmem : p.1 ∈ l.map Prod.fst := List.mem_map.mpr ⟨p, _hp, rfl⟩
  suffices h : ∀ m, ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq (#(p.1, p.2)) (T₀ ⊗ T₁)),
      d.depth ≤ m → x ∉ Context.dom Γc → x ∉ d.branchNames →
      (x, Tx) ∈ Γq ∨ ∀ (σ : Valuation Γc) (τ : Valuation Γq) (v : Value (T₀ ⊗ T₁)),
        pureAmplitude d σ τ v = 0 by
    exact h d.depth d (le_refl _) hx hb
  intro m
  induction m with
  | zero =>
      intro Γc Γq d hd hx hb
      cases d <;> simp only [PureDerivation.depth] at hd <;> omega
  | succ m ih =>
      intro Γc Γq d hd hx hb
      cases d with
      | hasTypePurePair hΓ hΔ d₀ d₁ =>
          rename_i Δ Δ₀ Δ₁
          have hb0 : x ∉ d₀.branchNames := by
            intro hc
            apply hb
            simp only [PureDerivation.branchNames, PureDerivation.branchNamesList, List.mem_toFinset]
            exact List.mem_append_left _ (by
              simp only [PureDerivation.branchNames, List.mem_toFinset] at hc; exact hc)
          rcases halign0 p.1 hmem d₀ hx hb0 with hmem0 | hzero0
          · left
            rcases List.mem_append.mp hmem0 with h | h
            · exact List.mem_append_left Δ₁ (List.mem_append_left Δ₀ h)
            · exact List.mem_append_left Δ₁ (List.mem_append_right Δ h)
          · right
            intro σ τ v
            cases v with
            | pair v0 v1 =>
                rw [pureAmplitude.eq_5]
                simp only [Value.unpair, hzero0, zero_mul]
      | hasTypePurePerm hΓ' hΔ' d' hpΓ hpΔ =>
          rename_i Γ₀ Δ₀
          simp only [PureDerivation.depth] at hd
          have hx' : x ∉ Context.dom Γ₀ := by
            rw [Context.permutation_preserves_dom hpΓ]; exact hx
          have hb' : x ∉ d'.branchNames := by
            simpa only [PureDerivation.branchNames, PureDerivation.branchNamesList] using hb
          rcases ih d' (by omega) hx' hb' with hmem' | hzero'
          · exact Or.inl (hpΔ.mem_iff.mp hmem')
          · right
            intro σ τ v
            rw [pureAmplitude.eq_7]
            exact hzero' (Valuation.reorder hpΓ σ) (Valuation.reorder hpΔ τ) v

theorem binding_pair1_align {x : Variable} {Tx T₀ T₁ : DataType}
    {l : List (Expression × Expression)}
    (halign1 : ∀ (b : Expression), b ∈ l.map Prod.snd →
      ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq b T₁),
        x ∉ Context.dom Γc → x ∉ d.branchNames →
        (x, Tx) ∈ Γq ∨ ∀ (σ : Valuation Γc) (τ : Valuation Γq) (v : Value T₁),
          pureAmplitude d σ τ v = 0) :
    ∀ (e : Expression), e ∈ l.map (fun p => #(p.1, p.2)) →
      ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq e (T₀ ⊗ T₁)),
        x ∉ Context.dom Γc → x ∉ d.branchNames →
        (x, Tx) ∈ Γq ∨ ∀ (σ : Valuation Γc) (τ : Valuation Γq) (v : Value (T₀ ⊗ T₁)),
          pureAmplitude d σ τ v = 0 := by
  intro e he Γc Γq d hx hb
  simp only [List.mem_map] at he
  obtain ⟨p, _hp, rfl⟩ := he
  have hmem : p.2 ∈ l.map Prod.snd := List.mem_map.mpr ⟨p, _hp, rfl⟩
  suffices h : ∀ m, ∀ {Γc Γq : Context} (d : PureDerivation Γc Γq (#(p.1, p.2)) (T₀ ⊗ T₁)),
      d.depth ≤ m → x ∉ Context.dom Γc → x ∉ d.branchNames →
      (x, Tx) ∈ Γq ∨ ∀ (σ : Valuation Γc) (τ : Valuation Γq) (v : Value (T₀ ⊗ T₁)),
        pureAmplitude d σ τ v = 0 by
    exact h d.depth d (le_refl _) hx hb
  intro m
  induction m with
  | zero =>
      intro Γc Γq d hd hx hb
      cases d <;> simp only [PureDerivation.depth] at hd <;> omega
  | succ m ih =>
      intro Γc Γq d hd hx hb
      cases d with
      | hasTypePurePair hΓ hΔ d₀ d₁ =>
          rename_i Δ Δ₀ Δ₁
          have hb1 : x ∉ d₁.branchNames := by
            intro hc
            apply hb
            simp only [PureDerivation.branchNames, PureDerivation.branchNamesList, List.mem_toFinset]
            exact List.mem_append_right _ (by
              simp only [PureDerivation.branchNames, List.mem_toFinset] at hc; exact hc)
          rcases halign1 p.2 hmem d₁ hx hb1 with hmem1 | hzero1
          · left
            rcases List.mem_append.mp hmem1 with h | h
            · exact List.mem_append_left Δ₁ (List.mem_append_left Δ₀ h)
            · exact List.mem_append_right _ h
          · right
            intro σ τ v
            cases v with
            | pair v0 v1 =>
                rw [pureAmplitude.eq_5]
                simp only [Value.unpair, hzero1, mul_zero]
      | hasTypePurePerm hΓ' hΔ' d' hpΓ hpΔ =>
          rename_i Γ₀ Δ₀
          simp only [PureDerivation.depth] at hd
          have hx' : x ∉ Context.dom Γ₀ := by
            rw [Context.permutation_preserves_dom hpΓ]; exact hx
          have hb' : x ∉ d'.branchNames := by
            simpa only [PureDerivation.branchNames, PureDerivation.branchNamesList] using hb
          rcases ih d' (by omega) hx' hb' with hmem' | hzero'
          · exact Or.inl (hpΔ.mem_iff.mp hmem')
          · right
            intro σ τ v
            rw [pureAmplitude.eq_7]
            exact hzero' (Valuation.reorder hpΓ σ) (Valuation.reorder hpΔ τ) v

theorem branchAmplitude_align {Γ Γ' Δ Δ' : Context} {T T' : DataType}
    {l : List ((Expression × Expression) × Context)}
    (x : Variable) (Tx : DataType)
    (dB : BranchDerivation Γ Γ' Δ Δ' l T T') (prob : Value T → ℂ)
    (hbn : x ∉ dB.branchNames)
    (H : ∀ {Γⱼ : Context} {eⱼ' : Expression}
        (dBody : PureDerivation (Γ ++ Γ' ++ Γⱼ) (Δ ++ Δ') eⱼ' T'),
        eⱼ' ∈ l.map (Prod.snd ∘ Prod.fst) → x ∉ Context.dom Γⱼ →
        x ∉ dBody.branchNames →
        (x, Tx) ∈ (Δ ++ Δ') ∨ ∀ (σ : Valuation (Γ ++ Γ' ++ Γⱼ))
          (τ : Valuation (Δ ++ Δ')) (v : Value T'), pureAmplitude dBody σ τ v = 0) :
    (x, Tx) ∈ (Δ ++ Δ') ∨
      ∀ (σ : Valuation (Γ ++ Γ')) (τ : Valuation (Δ ++ Δ')) (v : Value T'),
        branchAmplitude dB prob σ τ v = 0 := by
  by_cases hmem : (x, Tx) ∈ (Δ ++ Δ')
  · exact Or.inl hmem
  · right
    have aux : ∀ n, ∀ {l : List ((Expression × Expression) × Context)}
        (dB : BranchDerivation Γ Γ' Δ Δ' l T T'), dB.depth ≤ n →
        x ∉ dB.branchNames →
        (∀ {Γⱼ : Context} {eⱼ' : Expression}
          (dBody : PureDerivation (Γ ++ Γ' ++ Γⱼ) (Δ ++ Δ') eⱼ' T'),
          eⱼ' ∈ l.map (Prod.snd ∘ Prod.fst) → x ∉ Context.dom Γⱼ →
          x ∉ dBody.branchNames → ∀ (σ : Valuation (Γ ++ Γ' ++ Γⱼ))
            (τ : Valuation (Δ ++ Δ')) (v : Value T'), pureAmplitude dBody σ τ v = 0) →
        ∀ (σ : Valuation (Γ ++ Γ')) (τ : Valuation (Δ ++ Δ')) (v : Value T'),
          branchAmplitude dB prob σ τ v = 0 := by
      intro n
      induction n with
      | zero =>
          intro l dB hd hbn H σ τ v
          cases dB with
          | nil => rw [branchAmplitude.eq_1]
          | cons dPat dBody b' => simp only [BranchDerivation.depth] at hd; omega
      | succ n ih =>
          intro l dB hd hbn H σ τ v
          cases dB with
          | nil => rw [branchAmplitude.eq_1]
          | cons dPat dBody b' =>
              rename_i Γⱼ eⱼ eⱼ' l'
              simp only [BranchDerivation.depth] at hd
              rw [branchAmplitude.eq_2]
              have hun : (BranchDerivation.cons dPat dBody b').branchNamesList =
                  (((Γⱼ.map Prod.fst) ++ dPat.branchNamesList) ++ dBody.branchNamesList)
                    ++ b'.branchNamesList := rfl
              have hxlist : x ∉ (((Γⱼ.map Prod.fst) ++ dPat.branchNamesList)
                    ++ dBody.branchNamesList) ++ b'.branchNamesList := by
                rw [← hun]
                simpa only [BranchDerivation.branchNames, List.mem_toFinset] using hbn
              have hxΓj_map : x ∉ Γⱼ.map Prod.fst := fun hc =>
                hxlist (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_left _ hc)))
              have hxΓj : x ∉ Context.dom Γⱼ := by
                simpa only [Context.mem_dom_iff_in_context] using hxΓj_map
              have hxbody_list : x ∉ dBody.branchNamesList := fun hc =>
                hxlist (List.mem_append_left _ (List.mem_append_right _ hc))
              have hxbody : x ∉ dBody.branchNames := by
                simpa only [PureDerivation.branchNames, List.mem_toFinset] using hxbody_list
              have hbody : ∀ (σⱼ : Valuation _),
                  pureAmplitude dBody (σ.append σⱼ) τ v = 0 :=
                fun σⱼ => H dBody (by simp) hxΓj hxbody (σ.append σⱼ) τ v
              have hhead : (List.map (fun u =>
                    prob u * (List.map (fun σⱼ =>
                      star (pureAmplitude dPat Valuation.nil σⱼ u) *
                        pureAmplitude dBody (σ.append σⱼ) τ v)
                      (Valuation.enum _)).sum) (Value.enum T)).sum = 0 := by
                simp [hbody]
              rw [hhead, zero_add]
              have hbn' : x ∉ b'.branchNames := by
                simpa only [BranchDerivation.branchNames, List.mem_toFinset] using
                  (fun hc => hxlist (List.mem_append_right _ hc))
              exact ih b' (by omega) hbn' (fun dBody' hb' hxj hxbd σ' τ' v' =>
                H dBody' (List.mem_cons_of_mem _ hb') hxj hxbd σ' τ' v') σ τ v
    apply aux dB.depth dB (le_refl _) hbn
    intro Γⱼ eⱼ' dBody hb hxj hxbd σ' τ' v'
    rcases H dBody hb hxj hxbd with h | h
    · exact absurd h hmem
    · exact h σ' τ' v'

theorem binding_ctrl_align {x : Variable} {Tx Tctrl T' : DataType}
    {e0 : Expression} {lB : List (Expression × Expression)}
    (halign : ∀ (e' : Expression), e' ∈ lB.map Prod.snd →
      ∀ {Γc Γq : Context} (dBody : PureDerivation Γc Γq e' T'),
        x ∉ Context.dom Γc → x ∉ dBody.branchNames →
        (x, Tx) ∈ Γq ∨ ∀ (σ : Valuation Γc) (τ : Valuation Γq) (v : Value T'),
          pureAmplitude dBody σ τ v = 0) :
    ∀ {Γc Γq : Context}
      (d : PureDerivation Γc Γq (.coherentControl e0 Tctrl lB T') T'),
      x ∉ Context.dom Γc → x ∉ d.branchNames →
      (x, Tx) ∈ Γq ∨ ∀ (σ : Valuation Γc) (τ : Valuation Γq) (v : Value T'),
        pureAmplitude d σ τ v = 0 := by
  intro Γc Γq d hx hb
  suffices h : ∀ m, ∀ {Γc Γq : Context}
      (d : PureDerivation Γc Γq (.coherentControl e0 Tctrl lB T') T'),
      d.depth ≤ m → x ∉ Context.dom Γc → x ∉ d.branchNames →
      (x, Tx) ∈ Γq ∨ ∀ (σ : Valuation Γc) (τ : Valuation Γq) (v : Value T'),
        pureAmplitude d σ τ v = 0 by
    exact h d.depth d (le_refl _) hx hb
  intro m
  induction m with
  | zero =>
      intro Γc Γq d hd hx hb
      cases d <;> simp only [PureDerivation.depth] at hd <;> omega
  | succ m ih =>
      intro Γc Γq d hd hx hb
      cases d with
      | hasTypeCtrl Γ Γ' Δ Δ' l _ _ _ hWF dMix hO dB hE =>
          -- the expression index forces lB = l.map fst
          by_cases hmem : (x, Tx) ∈ (Δ ++ Δ')
          · exact Or.inl hmem
          · right
            -- x ∉ dB.branchNames from x ∉ d.branchNames
            have hun : (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e0 Tctrl T' hWF dMix hO dB hE).branchNamesList =
                ((l.map (fun p => p.2.map Prod.fst)).flatten ++ dMix.branchNamesList)
                  ++ dB.branchNamesList := rfl
            have hsub : dB.branchNames ⊆
                (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e0 Tctrl T' hWF dMix hO dB hE).branchNames := by
              intro y hy
              simp only [BranchDerivation.branchNames, PureDerivation.branchNames,
                List.mem_toFinset] at hy ⊢
              rw [hun]
              exact List.mem_append_right _ hy
            have hbn_db : x ∉ dB.branchNames := fun hc => hb (hsub hc)
            intro σ τ v
            let prob : Value Tctrl → ℂ := fun u =>
              mixedAmplitude dMix
                ((Valuation.split (Γ := Γ) (Δ := Γ') σ).1.append
                  (Valuation.split (Γ := Δ) (Δ := Δ') τ).1)
                ((Valuation.split (Γ := Γ) (Δ := Γ') σ).1.append
                  (Valuation.split (Γ := Δ) (Δ := Δ') τ).1) u u
            have hBA := branchAmplitude_align x Tx dB prob hbn_db
              (fun {Γⱼ eⱼ'} dBody hmem' hxj hxbd =>
                halign eⱼ' (by simpa [List.map_map] using hmem') dBody
                  (by
                    rw [Context.dom_append]
                    simp only [Finset.mem_union]; tauto)
                  hxbd)
            rcases hBA with h | h
            · exact absurd h hmem
            · rw [pureAmplitude.eq_8]
              exact h σ τ v
      | hasTypePurePerm hΓ' hΔ' d' hpΓ hpΔ =>
          rename_i Γ₀ Δ₀
          simp only [PureDerivation.depth] at hd
          have hx' : x ∉ Context.dom Γ₀ := by
            rw [Context.permutation_preserves_dom hpΓ]; exact hx
          have hb' : x ∉ d'.branchNames := by
            simpa only [PureDerivation.branchNames, PureDerivation.branchNamesList] using hb
          rcases ih d' (by omega) hx' hb' with hmem' | hzero'
          · exact Or.inl (hpΔ.mem_iff.mp hmem')
          · right
            intro σ τ v
            rw [pureAmplitude.eq_7]
            exact hzero' (Valuation.reorder hpΓ σ) (Valuation.reorder hpΔ τ) v

def ErasesSemA (x : Variable) (T' : DataType) (bs : List Expression) : Prop :=
  ∃ (Tx : DataType) (proj : Value T' → Value Tx),
    (∀ (e : Expression), e ∈ bs → ∀ {Γc Γq : Context}
      (d : PureDerivation Γc Γq e T') (_hx : (x, Tx) ∈ Γq),
      d.Hygienic → Supp d x Tx proj) ∧
    (∀ (e : Expression), e ∈ bs → ∀ {Γc Γq : Context}
      (d : PureDerivation Γc Γq e T'), x ∉ Context.dom Γc → x ∉ d.branchNames →
      (x, Tx) ∈ Γq ∨ ∀ (σ : Valuation Γc) (τ : Valuation Γq) (v : Value T'),
        pureAmplitude d σ τ v = 0)

theorem Erases.sem_align {x : Variable} {T' : DataType} {bs : List Expression}
    (h : Erases x T' bs) : ErasesSemA x T' bs := by
  induction h with
  | erasesVar n T =>
      obtain ⟨proj, hp⟩ := supp_var x T n
      exact ⟨T, proj,
        (fun e he Γc Γq d hx hh => hp e he d hx),
        binding_var_align x T n⟩
  | erasesGphase T l1 e0 l2 γ h_inner ih =>
      obtain ⟨Tx, proj, hsupp, halign⟩ := ih
      exact ⟨Tx, proj,
        (fun e he Γc Γq d hx hh => supp_gphase proj hsupp e he d hx hh),
        binding_gphase_align halign⟩
  | erasesCtrl T T' e l l1 l2 h_inner ih =>
      obtain ⟨Tx, proj, hsupp, halign⟩ := ih
      refine ⟨Tx, proj, ?_, ?_⟩
      · intro e0 he0 Γc Γq d hx hh
        simp only [List.mem_append, List.mem_cons] at he0
        rcases he0 with he0 | rfl | he0
        · exact hsupp e0 (List.mem_append_left _ (List.mem_append_left _ he0)) d hx hh
        · exact supp_ctrl (lB := l) proj
            (fun b hb Γc' Γq' db hx' hh' =>
              hsupp b (List.mem_append_left _ (List.mem_append_right _ hb)) db hx' hh') d hx hh
        · exact hsupp e0 (List.mem_append_right _ he0) d hx hh
      · intro e0 he0 Γc Γq d hx hb
        simp only [List.mem_append, List.mem_cons] at he0
        rcases he0 with he0 | rfl | he0
        · exact halign e0 (List.mem_append_left _ (List.mem_append_left _ he0)) d hx hb
        · exact binding_ctrl_align (lB := l)
            (fun e' he' Γc' Γq' db hx' hb' =>
              halign e' (List.mem_append_left _ (List.mem_append_right _ he')) db hx' hb') d hx hb
        · exact halign e0 (List.mem_append_right _ he0) d hx hb
  | erasesPair0 T₀ T₁ l h_inner ih =>
      obtain ⟨Tx, proj0, hsupp, halign⟩ := ih
      refine ⟨Tx, (fun v => proj0 v.unpair.1), ?_, ?_⟩
      · intro e he Γc Γq d hx hh
        simp only [List.mem_map] at he
        obtain ⟨p, hp, rfl⟩ := he
        exact supp_pair0 proj0
          (fun a ha Γc' Γq' da hx' hh' => hsupp a ha da hx' hh')
          (List.mem_map.mpr ⟨p, hp, rfl⟩)
          (Erases.shape h_inner p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)) d hx hh
      · exact binding_pair0_align halign
  | erasesPair1 T₀ T₁ l h_inner ih =>
      obtain ⟨Tx, proj1, hsupp, halign⟩ := ih
      refine ⟨Tx, (fun v => proj1 v.unpair.2), ?_, ?_⟩
      · intro e he Γc Γq d hx hh
        simp only [List.mem_map] at he
        obtain ⟨p, hp, rfl⟩ := he
        exact supp_pair1 proj1
          (fun b hb Γc' Γq' db hx' hh' => hsupp b hb db hx' hh')
          (List.mem_map.mpr ⟨p, hp, rfl⟩)
          (Erases.shape h_inner p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩)) d hx hh
      · exact binding_pair1_align halign

theorem ctrl_diag_of_erases
    {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {e : Expression} {T T' : DataType}
    (hWF : Context.WellFormed (Γ ++ Γ' ++ Δ ++ Δ'))
    (dMix : MixedDerivation (Γ ++ Δ) e T)
    (hO : Ortho T (l.map (Prod.fst ∘ Prod.fst)))
    (dB : BranchDerivation Γ Γ' Δ Δ' l T T')
    (hE : ∀ x, x ∈ Context.dom Δ → Erases x T' (l.map (Prod.snd ∘ Prod.fst)))
    (σ : Valuation (Γ ++ Γ'))
    (hh : (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE).Hygienic) :
    ∀ (δ δ' : Valuation Δ), δ ≠ δ' → ∀ (a a' : Valuation Δ'),
      ∑ v : Value T',
        PureMatrix (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ (δ.append a) v *
        star (PureMatrix (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ (δ'.append a') v) = 0 := by
  let d := PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE
  let probD : Valuation Δ → Value T → ℂ := fun δ u =>
    mixedAmplitude dMix
      ((Valuation.split (Γ := Γ) (Δ := Γ') σ).1.append δ)
      ((Valuation.split (Γ := Γ) (Δ := Γ') σ).1.append δ) u u
  have hprob : ∀ (δ : Valuation Δ) (a : Valuation Δ'),
      (Valuation.split (Γ := Δ) (Δ := Δ') (δ.append a)).1 = δ := by
    intro δ a; rw [Valuation.split_append]
  have hamp : ∀ (δ : Valuation Δ) (a : Valuation Δ') (v : Value T'),
      PureMatrix d σ (δ.append a) v = branchAmplitude dB (probD δ) σ (δ.append a) v := by
    intro δ a v
    rw [PureMatrix, pureAmplitude.eq_8]
    congr 1
    funext u
    rw [hprob δ a]
  have hΔΔ' : Context.WellFormed (Δ ++ Δ') := Context.WellFormed.of_append_right4 hWF
  have hΔ : Context.WellFormed Δ := (Context.concatenation_well_formed_iff_disjoint.mp hΔΔ').1
  have hΔnodup : Δ.Nodup := Context.WellFormed.nodup hΔ
  have hΔdisjΔ' : Context.Disjoint Δ Δ' :=
    (Context.concatenation_well_formed_iff_disjoint.mp hΔΔ').2.2
  have hhb : dB.HygienicBodies := PureDerivation.ctrl_branchHygienic hh
  have hdisjd : Context.Disjoint (Γ ++ Γ') (Δ ++ Δ') := PureDerivation.disjoint d
  intro δ δ' hne a a'
  have hex : ∃ (x : Variable) (S : DataType), (x, S) ∈ Δ ∧
      Valuation.lookup δ x S ≠ Valuation.lookup δ' x S := by
    by_contra h
    apply hne
    apply Valuation.ext hΔnodup
    intro x S hxS
    by_contra hne2
    exact h ⟨x, S, hxS, hne2⟩
  obtain ⟨x, S, hxS, hneS⟩ := hex
  have hxdom : x ∈ Context.dom Δ :=
    (Context.mem_dom_iff_in_context x Δ).mpr (List.mem_map.mpr ⟨(x, S), hxS, rfl⟩)
  -- alignment witness from the Erases sem
  obtain ⟨Tx, proj, hsupp, halign⟩ := Erases.sem_align (hE x hxdom)
  -- x is not in the ctrl's classical context, and not a branch-local name
  have hxΓ : x ∉ Context.dom (Γ ++ Γ') := by
    intro hxG
    exact hdisjd ((Context.mem_dom_iff_in_context x (Γ ++ Γ')).mp hxG)
      (List.mem_map.mpr ⟨(x, S), List.mem_append_left _ hxS, rfl⟩)
  have hbnd : x ∉ d.branchNames := by
    intro hc
    exact (Finset.disjoint_left.mp hh.2) hc
      (Finset.mem_union_right _ ((Context.mem_dom_iff_in_context x (Δ ++ Δ')).mpr
        (List.mem_map.mpr ⟨(x, S), List.mem_append_left _ hxS, rfl⟩)))
  by_cases hmem : (x, Tx) ∈ (Δ ++ Δ')
  · -- membership: reduce to ctrl_diag_of_support's pointwise argument
    have hxTΔ : (x, Tx) ∈ Δ := by
      rcases List.mem_append.mp hmem with h | h
      · exact h
      · exfalso
        exact hΔdisjΔ' (List.mem_map.mpr ⟨(x, S), hxS, rfl⟩)
          (List.mem_map.mpr ⟨(x, Tx), h, rfl⟩)
    have hTxS : Tx = S := Context.WellFormed.binding_unique hΔ hxTΔ hxS
    have hne_x : Valuation.lookup δ x Tx ≠ Valuation.lookup δ' x Tx := by
      rw [hTxS]; exact hneS
    have H : ∀ {Γⱼ : Context} {eⱼ' : Expression}
        (dBody : PureDerivation (Γ ++ Γ' ++ Γⱼ) (Δ ++ Δ') eⱼ' T'),
        eⱼ' ∈ l.map (Prod.snd ∘ Prod.fst) → dBody.Hygienic →
        ∀ (σ' : Valuation (Γ ++ Γ' ++ Γⱼ)) (τ' : Valuation (Δ ++ Δ')) (v' : Value T'),
          pureAmplitude dBody σ' τ' v' ≠ 0 → Valuation.lookup τ' x Tx = some (proj v') := by
      intro Γⱼ eⱼ' dBody hmem' hbodhyg σ' τ' v' hamp'
      exact hsupp eⱼ' hmem' dBody hmem hbodhyg σ' τ' v' hamp'
    apply Finset.sum_eq_zero
    intro v _
    by_cases h1 : branchAmplitude dB (probD δ) σ (δ.append a) v = 0
    · rw [hamp δ a v, hamp δ' a' v, h1, zero_mul]
    · by_cases h2 : branchAmplitude dB (probD δ') σ (δ'.append a') v = 0
      · rw [hamp δ a v, hamp δ' a' v, h2, star_zero, mul_zero]
      · have hl1 := branchAmplitude_support x Tx proj dB (probD δ) hhb H σ (δ.append a) v h1
        have hl2 := branchAmplitude_support x Tx proj dB (probD δ') hhb H σ (δ'.append a') v h2
        rw [Valuation.lookup_append_left _ _ hxTΔ] at hl1
        rw [Valuation.lookup_append_left _ _ hxTΔ] at hl2
        exact absurd (hl1.trans hl2.symm) hne_x
  · -- no membership: the whole ctrl amplitude is identically zero
    have hzero : ∀ (σ : Valuation (Γ ++ Γ')) (τ : Valuation (Δ ++ Δ')) (v : Value T'),
        pureAmplitude d σ τ v = 0 := by
      rcases binding_ctrl_align (lB := l.map Prod.fst)
        (fun e' he' Γc' Γq' db hx' hb' =>
          halign e' (by simpa [List.map_map] using he') db hx' hb') d hxΓ hbnd with h | h
      · exact absurd h hmem
      · exact h
    apply Finset.sum_eq_zero
    intro v _
    rw [show PureMatrix d σ (δ.append a) v = 0 from hzero σ (δ.append a) v,
      show PureMatrix d σ (δ'.append a') v = 0 from hzero σ (δ'.append a') v, zero_mul]


def CtrlDiagHyg : Prop :=
  ∀ {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {e : Expression} {T T' : DataType}
    (hWF : Context.WellFormed (Γ ++ Γ' ++ Δ ++ Δ'))
    (dMix : MixedDerivation (Γ ++ Δ) e T)
    (hO : Ortho T (l.map (Prod.fst ∘ Prod.fst)))
    (dB : BranchDerivation Γ Γ' Δ Δ' l T T')
    (hE : ∀ x, x ∈ Context.dom Δ → Erases x T' (l.map (Prod.snd ∘ Prod.fst)))
    (σ : Valuation (Γ ++ Γ'))
    (hh : (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE).Hygienic),
    ∀ (δ δ' : Valuation Δ), δ ≠ δ' → ∀ (a a' : Valuation Δ'),
      ∑ v : Value T',
        PureMatrix (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ (δ.append a) v *
        star (PureMatrix (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ (δ'.append a') v) = 0

theorem ctrlDiagHyg : CtrlDiagHyg :=
  fun hWF dMix hO dB hE σ hh => ctrl_diag_of_erases hWF dMix hO dB hE σ hh

def CtrlBlockHyg : Prop :=
  ∀ {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {e : Expression} {T T' : DataType}
    (hWF : Context.WellFormed (Γ ++ Γ' ++ Δ ++ Δ'))
    (dMix : MixedDerivation (Γ ++ Δ) e T)
    (hO : Ortho T (l.map (Prod.fst ∘ Prod.fst)))
    (dB : BranchDerivation Γ Γ' Δ Δ' l T T')
    (hE : ∀ x, x ∈ Context.dom Δ → Erases x T' (l.map (Prod.snd ∘ Prod.fst)))
    (_hh : (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE).Hygienic)
    (σ : Valuation (Γ ++ Γ')) (δ : Valuation Δ),
    IsKraus (fun (a : Valuation Δ') (v : Value T') =>
      PureMatrix (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ (δ.append a) v)

def CtrlKrausHyg : Prop :=
  ∀ {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {e : Expression} {T T' : DataType}
    (hWF : Context.WellFormed (Γ ++ Γ' ++ Δ ++ Δ'))
    (dMix : MixedDerivation (Γ ++ Δ) e T)
    (hO : Ortho T (l.map (Prod.fst ∘ Prod.fst)))
    (dB : BranchDerivation Γ Γ' Δ Δ' l T T')
    (hE : ∀ x, x ∈ Context.dom Δ → Erases x T' (l.map (Prod.snd ∘ Prod.fst)))
    (_hh : (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE).Hygienic)
    (σ : Valuation (Γ ++ Γ')),
    IsKraus (PureMatrix (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ)

theorem ctrlKrausHyg_of_blocks (hd : CtrlDiagHyg) (hb : CtrlBlockHyg) : CtrlKrausHyg := by
  intro Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE hh σ
  exact ctrl_isKraus_of_blocks hWF dMix hO dB hE σ
    (fun δ δ' hne a a' => hd hWF dMix hO dB hE σ hh δ δ' hne a a')
    (fun δ => hb hWF dMix hO dB hE hh σ δ)

mutual
  def PureDeep : {Γ Δ : Context} → {e : Expression} → {T : DataType} →
      PureDerivation Γ Δ e T → Prop
    | _, _, _, _, .hasTypeUnit _ => True
    | _, _, _, _, .hasTypeCVar _ => True
    | _, _, _, _, .hasTypeQVar _ _ => True
    | _, _, _, _, .hasTypePurePair _ _ d₀ d₁ => PureDeep d₀ ∧ PureDeep d₁
    | _, _, _, _, .hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE =>
        ((PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE).Hygienic ∧
          MixedDeep dMix) ∧ BranchDeep dB
    | _, _, _, _, .hasTypePureApp df de => ProgDeep df ∧ PureDeep de
    | _, _, _, _, .hasTypePurePerm _ _ d _ _ => PureDeep d
  def MixedDeep : {Δ : Context} → {e : Expression} → {T : DataType} →
      MixedDerivation Δ e T → Prop
    | _, _, _, .hasTypeMix _ dp => PureDeep dp
    | _, _, _, .hasMixedTypePerm _ d _ => MixedDeep d
    | _, _, _, .hasMixedTypePair _ d₀ d₁ => MixedDeep d₀ ∧ MixedDeep d₁
    | _, _, _, .hasTypeTry _ d₀ d₁ => MixedDeep d₀ ∧ MixedDeep d₁
    | _, _, _, .hasMixedTypeApp df de => ProgDeep df ∧ MixedDeep de
  def ProgDeep : {f : Program} → {F : ProgramType} → ProgramDerivation f F → Prop
    | _, _, .hasTypeGate => True
    | _, _, .hasTypeLeft => True
    | _, _, .hasTypeRight => True
    | _, _, .hasCoherentTypeAbs dp dq => PureDeep dp ∧ PureDeep dq
    | _, _, .hasTypeRphase dp => PureDeep dp
    | _, _, .hasTypeChannel df => ProgDeep df
    | _, _, .hasChannelTypeAbs dp dm => PureDeep dp ∧ MixedDeep dm
  /-- Deep freshness for a branch derivation: every branch body is deep-fresh. -/
  def BranchDeep : {Γ Γ' Δ Δ' : Context} → {l : List ((Expression × Expression) × Context)} →
      {T T' : DataType} → BranchDerivation Γ Γ' Δ Δ' l T T' → Prop
    | _, _, _, _, _, _, _, .nil .. => True
    | _, _, _, _, _, _, _, .cons _ dBody b' => PureDeep dBody ∧ BranchDeep b'
end

structure PhysUpToH (n : Nat) : Prop where
  pure : ∀ {Γ Δ : Context} {e : Expression} {T : DataType}
    (dp : PureDerivation Γ Δ e T), dp.depth ≤ n → PureDeep dp → ∀ σ, IsKraus (PureMatrix dp σ)
  coherent : ∀ {f : Program} {T T' : DataType}
    (df : ProgramDerivation f (T ⇝ T')), df.depth ≤ n → ProgDeep df → IsKraus (CoherentMatrix df)
  mixedPSD : ∀ {Δ : Context} {e : Expression} {T : DataType}
    (dm : MixedDerivation Δ e T), dm.depth ≤ n → MixedDeep dm → (MixedKernel dm).PosSemidef
  mixedTNI : ∀ {Δ : Context} {e : Expression} {T : DataType}
    (dm : MixedDerivation Δ e T), dm.depth ≤ n → MixedDeep dm → IsTNI (MixedKernel dm)
  channelPSD : ∀ {f : Program} {T T' : DataType}
    (dk : ProgramDerivation f (T ⇛ T')), dk.depth ≤ n → ProgDeep dk → (ChannelKernel dk).PosSemidef
  channelTNI : ∀ {f : Program} {T T' : DataType}
    (dk : ProgramDerivation f (T ⇛ T')), dk.depth ≤ n → ProgDeep dk → IsTNI (ChannelKernel dk)

theorem phys_base_H : PhysUpToH 0 where
  pure := by
    intro Γ Δ e T dp hd _hdeep σ
    cases dp with
    | hasTypeUnit h => exact isKraus_pureUnit h σ
    | hasTypeCVar h => exact isKraus_pureCVar h σ
    | hasTypeQVar h hx => exact isKraus_pureQVar h hx σ
    | hasTypePurePair hΓ hΔ d₀ d₁ => simp [PureDerivation.depth] at hd
    | hasTypeCtrl _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [PureDerivation.depth] at hd
    | hasTypePureApp df de => simp [PureDerivation.depth] at hd
    | hasTypePurePerm hΓ' hΔ' d hΓ hΔ => simp [PureDerivation.depth] at hd
  coherent := by
    intro f T T' df hd _hdeep
    cases df with
    | hasTypeGate => exact isKraus_coherent_gate _ _ _
    | hasTypeLeft => exact isKraus_coherent_left
    | hasTypeRight => exact isKraus_coherent_right
    | hasCoherentTypeAbs dp dq => simp [ProgramDerivation.depth] at hd
    | hasTypeRphase dp => simp [ProgramDerivation.depth] at hd
  mixedPSD := by
    intro Δ e T dm hd _hdeep
    cases dm <;> simp [MixedDerivation.depth] at hd
  mixedTNI := by
    intro Δ e T dm hd _hdeep
    cases dm <;> simp [MixedDerivation.depth] at hd
  channelPSD := by
    intro f T T' dk hd _hdeep
    cases dk <;> simp [ProgramDerivation.depth] at hd
  channelTNI := by
    intro f T T' dk hd _hdeep
    cases dk <;> simp [ProgramDerivation.depth] at hd

theorem IsKraus.submatrix_injective {X X' Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype Y]
    (f : X' → X) (hf : Function.Injective f) {M : Matrix X Y ℂ}
    (h : IsKraus M) : IsKraus (M.submatrix f id) := by
  unfold IsKraus at h ⊢
  rw [Matrix.le_iff] at h ⊢
  have hgram : ((M.submatrix f id) * (M.submatrix f id).conjTranspose)
      = (M * M.conjTranspose).submatrix f f := by
    rw [Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul M M.conjTranspose f id f (Function.bijective_id)]
  have hsub : ((1 : Matrix X X ℂ) - M * M.conjTranspose).submatrix f f
      = 1 - (M * M.conjTranspose).submatrix f f := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.one_apply, hf.eq_iff]
  rw [hgram, ← hsub]
  exact h.submatrix f

/-- Appending on the left is injective. -/
theorem Valuation.append_left_injective {Γ Δ : Context} :
    ∀ (δ : Valuation Γ) {a a' : Valuation Δ}, δ.append a = δ.append a' → a = a' := by
  intro δ
  induction δ with
  | nil => intro a a' h; exact h
  | cons v δ ih =>
      intro a a' h
      exact ih (Valuation.cons.inj h).2

/-- The fixed-erased-context block of a branch-body matrix is Kraus: it is the
input submatrix `a ↦ δ.append a` of the (Kraus) body matrix. -/
theorem bodyBlock_kraus {Γ Γ' Δ Δ' Γⱼ : Context} {e' : Expression} {T' : DataType}
    (dBody : PureDerivation (Γ ++ Γ' ++ Γⱼ) (Δ ++ Δ') e' T')
    (σ : Valuation (Γ ++ Γ')) (σⱼ : Valuation Γⱼ) (δ : Valuation Δ)
    (h : IsKraus (PureMatrix dBody (σ.append σⱼ))) :
    IsKraus (fun (a : Valuation Δ') (v : Value T') =>
      pureAmplitude dBody (σ.append σⱼ) (δ.append a) v) :=
  h.submatrix_injective (fun a => δ.append a)
    (fun _ _ he => Valuation.append_left_injective δ he)

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker

theorem Complex.norm_eq_re_of_nonneg {z : ℂ} (h : 0 ≤ z) : ‖z‖ = z.re := by
  have hz : z = ((z.re : ℝ) : ℂ) := by
    apply Complex.ext
    · exact (Complex.ofReal_re z.re).symm
    · rw [Complex.ofReal_im]; exact h.2.symm
  rw [hz, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs, abs_of_nonneg h.1]

/-- The contribution of one branch (pattern `dPat`, body `dBody`) to the block
matrix at fixed erased context `δ`. -/
noncomputable def headBlock {Γ Γ' Δ Δ' Γⱼ : Context} {T T' : DataType}
    {eⱼ e' : Expression}
    (dPat : PureDerivation [] Γⱼ eⱼ T) (dBody : PureDerivation (Γ ++ Γ' ++ Γⱼ) (Δ ++ Δ') e' T')
    (σ : Valuation (Γ ++ Γ')) (δ : Valuation Δ) (prob : Value T → ℂ) :
    Matrix (Valuation Δ') (Value T') ℂ :=
  fun a v => ((Value.enum T).map (fun u =>
    prob u * ((Valuation.enum Γⱼ).map (fun σⱼ =>
      star (pureAmplitude dPat .nil σⱼ u) *
        pureAmplitude dBody (σ.append σⱼ) (δ.append a) v)).sum)).sum

theorem headBlock_norm_le {Γ Γ' Δ Δ' Γⱼ : Context} {T T' : DataType}
    {eⱼ e' : Expression}
    (dPat : PureDerivation [] Γⱼ eⱼ T) (dBody : PureDerivation (Γ ++ Γ' ++ Γⱼ) (Δ ++ Δ') e' T')
    (σ : Valuation (Γ ++ Γ')) (δ : Valuation Δ) (prob : Value T → ℂ)
    (hprob : ∀ u, 0 ≤ prob u)
    (hbasis : ∀ (σⱼ : Valuation Γⱼ) (u : Value T),
      pureAmplitude dPat .nil σⱼ u = 0 ∨ pureAmplitude dPat .nil σⱼ u = 1)
    (hbody : ∀ (σⱼ : Valuation Γⱼ), IsKraus
      (fun (a : Valuation Δ') (v : Value T') =>
        pureAmplitude dBody (σ.append σⱼ) (δ.append a) v)) :
    ‖headBlock dPat dBody σ δ prob‖
      ≤ ∑ u, (prob u).re * (∑ σⱼ, (pureAmplitude dPat .nil σⱼ u).re) := by
  -- rewrite the List sums as Finset sums
  have hrepr : headBlock dPat dBody σ δ prob =
      fun a v => ∑ u, prob u * ∑ σⱼ, star (pureAmplitude dPat .nil σⱼ u) *
        pureAmplitude dBody (σ.append σⱼ) (δ.append a) v := by
    funext a v
    simp only [headBlock, Value.sum_enum, Valuation.sum_enum]
  rw [hrepr]
  -- express as a weighted sum of C_u
  set C : Value T → Matrix (Valuation Δ') (Value T') ℂ := fun u a v =>
    ∑ σⱼ, star (pureAmplitude dPat .nil σⱼ u) *
      pureAmplitude dBody (σ.append σⱼ) (δ.append a) v with hC
  set bb : Valuation Γⱼ → Matrix (Valuation Δ') (Value T') ℂ :=
    fun σⱼ a v => pureAmplitude dBody (σ.append σⱼ) (δ.append a) v with hbb
  have hbbk : ∀ σⱼ, IsKraus (bb σⱼ) := fun σⱼ => hbody σⱼ
  have hweighted : (fun a v => ∑ u, prob u * ∑ σⱼ, star (pureAmplitude dPat .nil σⱼ u) *
        pureAmplitude dBody (σ.append σⱼ) (δ.append a) v) = ∑ u, prob u • C u := by
    ext a v
    conv_rhs => rw [Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro u _
    rw [Matrix.smul_apply, smul_eq_mul]
  rw [hweighted]
  calc ‖∑ u, prob u • C u‖
      ≤ ∑ u, ‖prob u • C u‖ := norm_sum_le _ _
    _ = ∑ u, ‖prob u‖ * ‖C u‖ := by simp only [norm_smul]
    _ = ∑ u, (prob u).re * ‖C u‖ := by
        apply Finset.sum_congr rfl; intro u _; rw [Complex.norm_eq_re_of_nonneg (hprob u)]
    _ ≤ ∑ u, (prob u).re * (∑ σⱼ, (pureAmplitude dPat .nil σⱼ u).re) := by
        apply Finset.sum_le_sum
        intro u _
        apply mul_le_mul_of_nonneg_left _ (hprob u).1
        -- bound ‖C u‖
        have hCu : C u = ∑ σⱼ, star (pureAmplitude dPat .nil σⱼ u) • bb σⱼ := by
          ext a v
          rw [Matrix.sum_apply]
          apply Finset.sum_congr rfl
          intro σⱼ _
          rw [Matrix.smul_apply, smul_eq_mul]
        rw [hCu]
        calc ‖∑ σⱼ, star (pureAmplitude dPat .nil σⱼ u) • bb σⱼ‖
            ≤ ∑ σⱼ, ‖star (pureAmplitude dPat .nil σⱼ u) • bb σⱼ‖ := norm_sum_le _ _
          _ = ∑ σⱼ, ‖star (pureAmplitude dPat .nil σⱼ u)‖ * ‖bb σⱼ‖ := by
              apply Finset.sum_congr rfl; intro σⱼ _; rw [norm_smul]
          _ ≤ ∑ σⱼ, (pureAmplitude dPat .nil σⱼ u).re * 1 := by
              apply Finset.sum_le_sum
              intro σⱼ _
              apply mul_le_mul
              · rcases hbasis σⱼ u with h | h
                · simp [h]
                · simp [h]
              · exact isKraus_norm (hbody σⱼ)
              · positivity
              · rcases hbasis σⱼ u with h | h <;> simp [h]
          _ = ∑ σⱼ, (pureAmplitude dPat .nil σⱼ u).re := by simp

noncomputable def blockOf {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {T T' : DataType} (dB : BranchDerivation Γ Γ' Δ Δ' l T T')
    (σ : Valuation (Γ ++ Γ')) (δ : Valuation Δ) (prob : Value T → ℂ) :
    Matrix (Valuation Δ') (Value T') ℂ :=
  fun a v => branchAmplitude dB prob σ (δ.append a) v

noncomputable def rowReal {T : DataType} (ps : List (Pattern T)) (u : Value T) : ℝ :=
  (ps.map fun p => ∑ σ, (p.mat σ u).re).sum

def BranchBodyKraus :
    {Γ Γ' Δ Δ' : Context} → {l : List ((Expression × Expression) × Context)} →
    {T T' : DataType} → BranchDerivation Γ Γ' Δ Δ' l T T' →
    Valuation (Γ ++ Γ') → Prop
  | _, _, _, _, _, _, _, .nil .., _ => True
  | _, _, _, _, _, _, _, .cons _ dBody b', σ =>
      (∀ σⱼ, IsKraus (PureMatrix dBody (σ.append σⱼ))) ∧ BranchBodyKraus b' σ

theorem ctrl_block_norm_le
    {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {T T' : DataType}
    (dB : BranchDerivation Γ Γ' Δ Δ' l T T')
    (σ : Valuation (Γ ++ Γ')) (δ : Valuation Δ) (prob : Value T → ℂ)
    (hprob : ∀ u, 0 ≤ prob u)
    (hbasis : ∀ p ∈ dB.patterns, p.Basis)
    (hbody : BranchBodyKraus dB σ) :
    ‖blockOf dB σ δ prob‖ ≤ ∑ u, (prob u).re * rowReal dB.patterns u := by
  suffices h : ∀ n, ∀ {l : List ((Expression × Expression) × Context)}
      (d : BranchDerivation Γ Γ' Δ Δ' l T T'), d.depth ≤ n →
      (∀ p ∈ d.patterns, p.Basis) → BranchBodyKraus d σ →
      ‖blockOf d σ δ prob‖ ≤ ∑ u, (prob u).re * rowReal d.patterns u by
    exact h dB.depth dB (le_refl _) hbasis hbody
  intro n
  induction n with
  | zero =>
      intro l d hd hbasis dbody
      cases d with
      | nil =>
          rw [show blockOf (BranchDerivation.nil Γ Γ' Δ Δ' T T') σ δ prob = 0 from by
            ext a v; simp only [blockOf, branchAmplitude.eq_1, Matrix.zero_apply]]
          simp [rowReal, BranchDerivation.patterns]
      | cons dPat dBody b' => simp only [BranchDerivation.depth] at hd; omega
  | succ n ih =>
      intro l d hd hbasis dbody
      cases d with
      | nil =>
          rw [show blockOf (BranchDerivation.nil Γ Γ' Δ Δ' T T') σ δ prob = 0 from by
            ext a v; simp only [blockOf, branchAmplitude.eq_1, Matrix.zero_apply]]
          simp [rowReal, BranchDerivation.patterns]
      | cons dPat dBody b' =>
          rename_i Γⱼ eⱼ eⱼ' l'
          simp only [BranchDerivation.depth] at hd
          obtain ⟨hbody_head, hbody_tail⟩ := dbody
          have hbasis_head : (⟨Γⱼ, eⱼ, dPat⟩ : Pattern T).Basis :=
            hbasis ⟨Γⱼ, eⱼ, dPat⟩ (by
              show (⟨Γⱼ, eⱼ, dPat⟩ : Pattern T) ∈
                (BranchDerivation.cons dPat dBody b').patterns
              exact List.mem_cons_self)
          have hbasis_tail : ∀ p ∈ b'.patterns, p.Basis :=
            fun p hp => hbasis p (by
              show p ∈ (BranchDerivation.cons dPat dBody b').patterns
              exact List.mem_cons_of_mem _ hp)
          have heq : blockOf (BranchDerivation.cons dPat dBody b') σ δ prob =
              headBlock dPat dBody σ δ prob + blockOf b' σ δ prob := by
            ext a v
            simp only [blockOf, headBlock, Matrix.add_apply, branchAmplitude.eq_2]
          calc ‖blockOf (BranchDerivation.cons dPat dBody b') σ δ prob‖
              = ‖headBlock dPat dBody σ δ prob + blockOf b' σ δ prob‖ := by rw [heq]
            _ ≤ ‖headBlock dPat dBody σ δ prob‖ + ‖blockOf b' σ δ prob‖ := norm_add_le _ _
            _ ≤ (∑ u, (prob u).re * (∑ σⱼ, (pureAmplitude dPat .nil σⱼ u).re))
                  + (∑ u, (prob u).re * rowReal b'.patterns u) := by
                apply add_le_add
                · exact headBlock_norm_le dPat dBody σ δ prob hprob
                    (fun σⱼ u => hbasis_head σⱼ u)
                    (fun σⱼ => bodyBlock_kraus dBody σ σⱼ δ (hbody_head σⱼ))
                · exact ih b' (by omega) hbasis_tail hbody_tail
            _ = ∑ u, (prob u).re * rowReal (BranchDerivation.cons dPat dBody b').patterns u := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro u _
                rw [rowReal, rowReal, BranchDerivation.patterns, List.map_cons, List.sum_cons]
                rw [mul_add]
                simp only [Pattern.mat, PureMatrix]


theorem ctrl_block_isKraus
    {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {T T' : DataType}
    (dB : BranchDerivation Γ Γ' Δ Δ' l T T')
    (σ : Valuation (Γ ++ Γ')) (δ : Valuation Δ) (prob : Value T → ℂ)
    (hprob : ∀ u, 0 ≤ prob u)
    (hprob_sum : (∑ u, (prob u).re) ≤ 1)
    (hbasis : ∀ p ∈ dB.patterns, p.Basis)
    (hrow : ∀ u, rowReal dB.patterns u ≤ 1)
    (hbody : BranchBodyKraus dB σ) :
    IsKraus (blockOf dB σ δ prob) := by
  apply isKraus_of_norm
  calc ‖blockOf dB σ δ prob‖
      ≤ ∑ u, (prob u).re * rowReal dB.patterns u :=
        ctrl_block_norm_le dB σ δ prob hprob hbasis hbody
    _ ≤ ∑ u, (prob u).re * 1 := by
        apply Finset.sum_le_sum
        intro u _
        exact mul_le_mul_of_nonneg_left (hrow u) (hprob u).1
    _ = ∑ u, (prob u).re := by simp
    _ ≤ 1 := hprob_sum

theorem branchBodyKraus_of_deep {n : Nat} (ihn : PhysUpToH n)
    {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {T T' : DataType} (dB : BranchDerivation Γ Γ' Δ Δ' l T T')
    (hd : dB.depth ≤ n) (hdeep : BranchDeep dB) (σ : Valuation (Γ ++ Γ')) :
    BranchBodyKraus dB σ := by
  suffices h : ∀ m, ∀ {Γ Γ' Δ Δ' : Context}
      {l : List ((Expression × Expression) × Context)} {T T' : DataType}
      (d : BranchDerivation Γ Γ' Δ Δ' l T T'), d.depth ≤ m → d.depth ≤ n →
      ∀ σ, BranchDeep d → BranchBodyKraus d σ by
    exact h dB.depth dB (le_refl _) hd σ hdeep
  intro m
  induction m with
  | zero =>
      intro Γ Γ' Δ Δ' l T T' d hd0 hdn σ hdeep
      cases d with
      | nil => trivial
      | cons dPat dBody b' => simp only [BranchDerivation.depth] at hd0; omega
  | succ m ih =>
      intro Γ Γ' Δ Δ' l T T' d hd0 hdn σ hdeep
      cases d with
      | nil => trivial
      | cons dPat dBody b' =>
          rename_i Γⱼ eⱼ eⱼ' l'
          simp only [BranchDerivation.depth] at hd0 hdn
          obtain ⟨hhead, htail⟩ := hdeep
          refine ⟨?_, ?_⟩
          · intro σⱼ
            exact ihn.pure dBody (by omega) hhead (σ.append σⱼ)
          · exact ih b' (by omega) (by omega) σ htail

theorem complex_sum_re_eq_rowReal {T : DataType} (ps : List (Pattern T)) (u : Value T) :
    ((ps.map fun (p : Pattern T) => ∑ σ, p.mat σ u).sum).re = rowReal ps u := by
  unfold rowReal
  induction ps with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Complex.add_re]
      rw [ih]
      congr 1
      rw [Complex.re_sum]

theorem rowReal_le_one {T : DataType} (ps : List (Pattern T)) (u : Value T)
    (h : (ps.map fun (p : Pattern T) => ∑ σ, p.mat σ u).sum ≤ (1 : ℂ)) :
    rowReal ps u ≤ 1 := by
  have hre : ((ps.map fun (p : Pattern T) => ∑ σ, p.mat σ u).sum).re ≤ 1 := by
    have hh := (Complex.le_def.mp h).1
    simpa using hh
  rwa [complex_sum_re_eq_rowReal] at hre

theorem ctrl_isKraus_direct {n : Nat} (ih : PhysUpToH n)
    {Γ Γ' Δ Δ' : Context} {l : List ((Expression × Expression) × Context)}
    {e : Expression} {T T' : DataType}
    (hWF : Context.WellFormed (Γ ++ Γ' ++ Δ ++ Δ'))
    (dMix : MixedDerivation (Γ ++ Δ) e T)
    (hO : Ortho T (l.map (Prod.fst ∘ Prod.fst)))
    (dB : BranchDerivation Γ Γ' Δ Δ' l T T')
    (hE : ∀ x, x ∈ Context.dom Δ → Erases x T' (l.map (Prod.snd ∘ Prod.fst)))
    (hh : (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE).Hygienic)
    (hdmix : MixedDeep dMix) (hdb : BranchDeep dB)
    (hd : (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE).depth ≤ n + 1)
    (σ : Valuation (Γ ++ Γ')) :
    IsKraus (PureMatrix (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ) := by
  have hddepth : dMix.depth ≤ n := by
    simp only [PureDerivation.depth] at hd; omega
  have hbdepth : dB.depth ≤ n := by
    simp only [PureDerivation.depth] at hd; omega
  have hPSD := ih.mixedPSD dMix hddepth hdmix
  have hTNI := ih.mixedTNI dMix hddepth hdmix
  let es := Classical.choose hO
  have hsub : List.Sublist (l.map (Prod.fst ∘ Prod.fst)) es := (Classical.choose_spec hO).1
  have hspan : Spanning T es := (Classical.choose_spec hO).2
  refine ctrl_isKraus_of_blocks hWF dMix hO dB hE σ ?_ ?_
  · -- off-diagonal
    intro δ δ' hne a a'
    exact ctrl_diag_of_erases hWF dMix hO dB hE σ hh δ δ' hne a a'
  · -- diagonal block
    intro δ
    let σΓ : Valuation Γ := (Valuation.split (Γ := Γ) (Δ := Γ') σ).1
    let prob : Value T → ℂ := fun u =>
      mixedAmplitude dMix (σΓ.append δ) (σΓ.append δ) u u
    have hprob : ∀ u, 0 ≤ prob u := fun u => MixedKernel_diag_nonneg dMix hPSD (σΓ.append δ) u
    have hprob_sum : (∑ u, (prob u).re) ≤ 1 := by
      have hc : (∑ u, prob u) ≤ (1 : ℂ) :=
        MixedKernel_trace_diag_le_one dMix hTNI (σΓ.append δ)
      have hre : (∑ u, prob u).re ≤ 1 := by
        have := (Complex.le_def.mp hc).1; simpa using this
      rwa [Complex.re_sum] at hre
    have hbasis : ∀ p ∈ dB.patterns, p.Basis := dB.patterns_basis hspan hsub
    have hrow : ∀ u, rowReal dB.patterns u ≤ 1 :=
      fun u => rowReal_le_one dB.patterns u (dB.patterns_row_le_one hspan hsub u)
    have hbody : BranchBodyKraus dB σ := branchBodyKraus_of_deep ih dB hbdepth hdb σ
    have hk := ctrl_block_isKraus dB σ δ prob hprob hprob_sum hbasis hrow hbody
    have heqblock : blockOf dB σ δ prob =
        fun a v => PureMatrix (PureDerivation.hasTypeCtrl Γ Γ' Δ Δ' l e T T' hWF dMix hO dB hE) σ (δ.append a) v := by
      ext a v
      rw [blockOf, PureMatrix, pureAmplitude.eq_8]
      congr 1
      funext u
      congr 3 <;> rw [Valuation.split_append]
    rw [heqblock] at hk
    exact hk

theorem phys_step_H {n : Nat} (ih : PhysUpToH n) : PhysUpToH (n + 1) where
  pure := by
    intro Γ Δ e T dp hd hdeep σ
    cases dp with
    | hasTypeUnit h => exact isKraus_pureUnit h σ
    | hasTypeCVar h => exact isKraus_pureCVar h σ
    | hasTypeQVar h hx => exact isKraus_pureQVar h hx σ
    | hasTypePurePair hΓ hΔ d₀ d₁ =>
        simp only [PureDeep] at hdeep
        obtain ⟨h₀, h₁⟩ := hdeep
        simp only [PureDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isKraus_purePair hΓ hΔ d₀ d₁ σ
          (ih.pure d₀ (le_trans (le_max_left _ _) hd) h₀ σ)
          (ih.pure d₁ (le_trans (le_max_right _ _) hd) h₁ σ)
    | hasTypeCtrl Γ₀ Γ₁ Δ₀ Δ₁ l e₀ Tctrl Tret hWF dMix hO dB hE =>
        obtain ⟨⟨hh, hdmix⟩, hdb⟩ := hdeep
        exact ctrl_isKraus_direct ih hWF dMix hO dB hE hh hdmix hdb hd σ
    | hasTypePureApp df de =>
        simp only [PureDeep] at hdeep
        obtain ⟨hdf, hde⟩ := hdeep
        simp only [PureDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isKraus_pureApp df de σ
          (ih.pure de (le_trans (le_max_right _ _) hd) hde σ)
          (ih.coherent df (le_trans (le_max_left _ _) hd) hdf)
    | hasTypePurePerm hΓ' hΔ' d hΓ hΔ =>
        simp only [PureDeep] at hdeep
        simp only [PureDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isKraus_purePerm hΓ' hΔ' d hΓ hΔ σ
          (ih.pure d hd hdeep (Valuation.reorder hΓ σ))
  coherent := by
    intro f T T' df hd hdeep
    cases df with
    | hasTypeGate => exact isKraus_coherent_gate _ _ _
    | hasTypeLeft => exact isKraus_coherent_left
    | hasTypeRight => exact isKraus_coherent_right
    | hasCoherentTypeAbs dp dq =>
        simp only [ProgDeep] at hdeep
        obtain ⟨hdp, hdq⟩ := hdeep
        simp only [ProgramDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isKraus_coherent_abs dp dq
          (ih.pure dp (le_trans (le_max_left _ _) hd) hdp .nil)
          (ih.pure dq (le_trans (le_max_right _ _) hd) hdq .nil)
    | hasTypeRphase dp =>
        simp only [ProgDeep] at hdeep
        simp only [ProgramDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isKraus_coherent_rphase dp _ _ (ih.pure dp hd hdeep .nil)
  mixedPSD := by
    intro Δ e T dm hd hdeep
    cases dm with
    | hasTypeMix hΔ dp =>
        simp only [MixedDeep] at hdeep
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact MixedKernel_posSemidef_mix hΔ dp
    | hasMixedTypePerm a d hperm =>
        simp only [MixedDeep] at hdeep
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact MixedKernel_posSemidef_perm a d hperm (ih.mixedPSD d hd hdeep)
    | hasMixedTypePair hΔ d₀ d₁ =>
        simp only [MixedDeep] at hdeep
        obtain ⟨h₀, h₁⟩ := hdeep
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact MixedKernel_posSemidef_pair hΔ d₀ d₁
          (ih.mixedPSD d₀ (le_trans (le_max_left _ _) hd) h₀)
          (ih.mixedPSD d₁ (le_trans (le_max_right _ _) hd) h₁)
    | hasTypeTry hΔ d₀ d₁ =>
        simp only [MixedDeep] at hdeep
        obtain ⟨h₀, h₁⟩ := hdeep
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact MixedKernel_posSemidef_try hΔ d₀ d₁
          (ih.mixedPSD d₀ (le_trans (le_max_left _ _) hd) h₀)
          (ih.mixedPSD d₁ (le_trans (le_max_right _ _) hd) h₁)
          (ih.mixedTNI d₀ (le_trans (le_max_left _ _) hd) h₀)
    | hasMixedTypeApp df de =>
        simp only [MixedDeep] at hdeep
        obtain ⟨hdf, hde⟩ := hdeep
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact MixedKernel_posSemidef_app df de
          (isCP_of_posSemidef (ih.channelPSD df (le_trans (le_max_left _ _) hd) hdf))
          (ih.mixedPSD de (le_trans (le_max_right _ _) hd) hde)
  mixedTNI := by
    intro Δ e T dm hd hdeep
    cases dm with
    | hasTypeMix hΔ dp =>
        simp only [MixedDeep] at hdeep
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isTNI_mixedMix hΔ dp (ih.pure dp hd hdeep .nil)
    | hasMixedTypePerm a d hperm =>
        simp only [MixedDeep] at hdeep
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isTNI_mixedPerm a d hperm (ih.mixedTNI d hd hdeep)
    | hasMixedTypePair hΔ d₀ d₁ =>
        simp only [MixedDeep] at hdeep
        obtain ⟨h₀, h₁⟩ := hdeep
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isTNI_mixedPair hΔ d₀ d₁
          (ih.mixedTNI d₀ (le_trans (le_max_left _ _) hd) h₀)
          (ih.mixedTNI d₁ (le_trans (le_max_right _ _) hd) h₁)
          (partialTraceT_posSemidef (ih.mixedPSD d₀ (le_trans (le_max_left _ _) hd) h₀))
          (partialTraceT_posSemidef (ih.mixedPSD d₁ (le_trans (le_max_right _ _) hd) h₁))
    | hasTypeTry hΔ d₀ d₁ =>
        simp only [MixedDeep] at hdeep
        obtain ⟨h₀, h₁⟩ := hdeep
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isTNI_mixedTry hΔ d₀ d₁
          (ih.mixedTNI d₀ (le_trans (le_max_left _ _) hd) h₀)
          (ih.mixedTNI d₁ (le_trans (le_max_right _ _) hd) h₁)
    | hasMixedTypeApp df de =>
        simp only [MixedDeep] at hdeep
        obtain ⟨hdf, hde⟩ := hdeep
        simp only [MixedDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isTNI_mixedApp df de
          (ih.channelTNI df (le_trans (le_max_left _ _) hd) hdf)
          (ih.mixedTNI de (le_trans (le_max_right _ _) hd) hde)
          (ih.mixedPSD de (le_trans (le_max_right _ _) hd) hde)
  channelPSD := by
    intro f T T' dk hd hdeep
    cases dk with
    | hasTypeChannel df =>
        exact ChannelKernel_posSemidef_hasTypeChannel df
    | hasChannelTypeAbs dp dm =>
        simp only [ProgDeep] at hdeep
        obtain ⟨hdp, hdm⟩ := hdeep
        simp only [ProgramDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact ChannelKernel_posSemidef_channelAbs dp dm
          (isCP_of_posSemidef (ih.mixedPSD dm (le_trans (le_max_right _ _) hd) hdm))
  channelTNI := by
    intro f T T' dk hd hdeep
    cases dk with
    | hasTypeChannel df =>
        simp only [ProgDeep] at hdeep
        simp only [ProgramDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isTNI_channel_hasTypeChannel df (ih.coherent df hd hdeep)
    | hasChannelTypeAbs dp dm =>
        simp only [ProgDeep] at hdeep
        obtain ⟨hdp, hdm⟩ := hdeep
        simp only [ProgramDerivation.depth, Nat.succ_le_succ_iff] at hd
        exact isTNI_channel_hasChannelTypeAbs dp dm
          (ih.pure dp (le_trans (le_max_left _ _) hd) hdp .nil)
          (ih.mixedTNI dm (le_trans (le_max_right _ _) hd) hdm)


theorem phys_all_H (n : Nat) : PhysUpToH n := by
  induction n with
  | zero => exact phys_base_H
  | succ n ih => exact phys_step_H ih

theorem pure_isKraus_hyg {Γ Δ : Context} {e : Expression}
    {T : DataType} (dp : PureDerivation Γ Δ e T) (hdeep : PureDeep dp) (σ : Valuation Γ) :
    IsKraus (PureMatrix dp σ) :=
  (phys_all_H dp.depth).pure dp (le_refl _) hdeep σ

theorem coherent_isKraus_hyg {f : Program} {T T' : DataType}
    (df : ProgramDerivation f (T ⇝ T')) (hdeep : ProgDeep df) :
    IsKraus (CoherentMatrix df) :=
  (phys_all_H df.depth).coherent df (le_refl _) hdeep

theorem mixed_isCP_hyg {Δ : Context} {e : Expression}
    {T : DataType} (dm : MixedDerivation Δ e T) (hdeep : MixedDeep dm) :
    IsCP (MixedKernel dm) :=
  isCP_of_posSemidef ((phys_all_H dm.depth).mixedPSD dm (le_refl _) hdeep)

theorem mixed_isTNI_hyg {Δ : Context} {e : Expression}
    {T : DataType} (dm : MixedDerivation Δ e T) (hdeep : MixedDeep dm) :
    IsTNI (MixedKernel dm) :=
  (phys_all_H dm.depth).mixedTNI dm (le_refl _) hdeep

theorem channel_isCP_hyg {f : Program} {T T' : DataType}
    (dk : ProgramDerivation f (T ⇛ T')) (hdeep : ProgDeep dk) :
    IsCP (ChannelKernel dk) :=
  isCP_of_posSemidef ((phys_all_H dk.depth).channelPSD dk (le_refl _) hdeep)

theorem channel_isTNI_hyg {f : Program} {T T' : DataType}
    (dk : ProgramDerivation f (T ⇛ T')) (hdeep : ProgDeep dk) :
    IsTNI (ChannelKernel dk) :=
  (phys_all_H dk.depth).channelTNI dk (le_refl _) hdeep



end Qunity
