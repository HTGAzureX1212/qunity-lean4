import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Qunity.Semantics.Denotations
import Qunity.Semantics.WellDefined

-- The legacy rule-by-rule proofs intentionally list redundant `simp` lemmas
-- and occasionally use `<;>` where `;` suffices; keep the build output quiet.
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Kraus operators and kernel infrastructure

The Loewner/norm infrastructure for `Matrix X Y ℂ`, the Kraus predicate and its
closure properties, the gates and relative phase, and the mixed-kernel CP/TNI
machinery used by the rule-by-rule physicality proof.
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


/-! ### The `mix` rule -/

theorem MixedKernel_hasTypeMix {Δ : Context} {e : Expression} {T : DataType}
    (hΔ : Context.WellFormed Δ) (dp : PureDerivation [] Δ e T) :
    MixedKernel (.hasTypeMix hΔ dp) = rankOneKernel (PureMatrix dp .nil) := by
  ext x y
  obtain ⟨τ, v⟩ := x
  obtain ⟨τ', v'⟩ := y
  simp only [MixedKernel, rankOneKernel, PureMatrix, mixedAmplitude.eq_1]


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


/-! ### Reindexing kernels -/

section Reindex

variable {β Δ T : Type*} [Fintype β] [DecidableEq β]
  [Fintype Δ] [Fintype T] [DecidableEq Δ] [DecidableEq T]

/-- Transport a kernel along an equivalence of input contexts. -/
noncomputable def reindexKernel (e : β ≃ Δ) (K : Matrix (Δ × T) (Δ × T) ℂ) :
    Matrix (β × T) (β × T) ℂ :=
  fun (b, v) (b', v') => K (e b, v) (e b', v')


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


/-- A channel induced by an isometry is trace-preserving (and hence CPTP). -/
theorem isTP_channel_hasTypeChannel {f : Program} {T T' : DataType}
    (df : ProgramDerivation f (T ⇝ T'))
    (hf : CoherentMatrix df * Matrix.conjTranspose (CoherentMatrix df) = 1) :
    IsTP (ChannelKernel (.hasTypeChannel df)) := by
  unfold IsTP
  rw [ChannelKernel_hasTypeChannel, partialTraceT_rankOneKernel]
  exact hf


/-! ## The `try` rule (trace non-increase) -/

/-- Splitting a valuation is a bijection. -/
noncomputable def Valuation.splitEquiv (Γ Δ : Context) :
    Valuation (Γ ++ Δ) ≃ Valuation Γ × Valuation Δ where
  toFun := Valuation.split
  invFun p := p.1.append p.2
  left_inv τ := (Valuation.split_append_inv Γ Δ τ).symm
  right_inv p := by obtain ⟨σ, ρ⟩ := p; exact Valuation.split_append σ ρ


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


/-! ## Tensor products of CP kernels -/

/-- The tensor product of two kernels. -/
noncomputable def tensorKernel {Δ0 T0 Δ1 T1 : Type*}
    (K0 : Matrix (Δ0 × T0) (Δ0 × T0) ℂ) (K1 : Matrix (Δ1 × T1) (Δ1 × T1) ℂ) :
    Matrix ((Δ0 × Δ1) × (T0 × T1)) ((Δ0 × Δ1) × (T0 × T1)) ℂ :=
  fun ((δ0, δ1), (τ0, τ1)) ((δ0', δ1'), (τ0', τ1')) =>
    K0 (δ0, τ0) (δ0', τ0') * K1 (δ1, τ1) (δ1', τ1')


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




/-! ## The `try` rule (complete positivity) -/

section TryCP
variable {α : Type} [Fintype α] [DecidableEq α] {Δ0 Δ1 : Context}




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

/-! ## Block decomposition of the coherent-control matrix

Reindexed by the split of the control valuation, the coherent-control matrix is
Kraus once its off-diagonal blocks vanish and each diagonal block is Kraus.
The off-diagonal half follows from the erasure support induction
(`ctrl_diag_of_erases`); the diagonal half from the spanning-pattern row-sum
bound, the control probabilities and the branch-body Kraus operators
(`ctrl_block_isKraus`). -/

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


def IsCPTP {Δ T : Type*} [Fintype Δ] [DecidableEq Δ] [Fintype T]
    (K : Matrix (Δ × T) (Δ × T) ℂ) : Prop :=
  IsCP K ∧ IsTP K

/-- A coherent program whose matrix is an isometry induces a CPTP channel. -/
theorem channel_isCPTP_of_isometry {f : Program} {T T' : DataType}
    (df : ProgramDerivation f (T ⇝ T'))
    (hf : CoherentMatrix df * Matrix.conjTranspose (CoherentMatrix df) = 1) :
    IsCPTP (ChannelKernel (.hasTypeChannel df)) :=
  ⟨isCP_channel_hasTypeChannel df, isTP_channel_hasTypeChannel df hf⟩

end Qunity
