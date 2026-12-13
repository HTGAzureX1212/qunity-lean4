import Qunity.Semantics.Physics.Kraus

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

/-!
# Spanning patterns

Pattern/spanning liftings and the basis-pattern row-sum bound.
-/

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker
open Matrix

namespace Qunity

/-! ## Spanning patterns and the resolution of the identity

The paper's Lemma 4.9 says that a spanning family of patterns is a resolution
of the identity, `∑ⱼ Mⱼ† Mⱼ = I`.  In our row-vector convention the relevant
adjoint product is on the *output* side, `M† * M`.  This section develops the
pattern/spanning machinery: the atomic cases, permutation invariance, the
pair/sum liftings, and the basis-pattern row-sum bound consumed by the
coherent-control rule. -/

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



end Pattern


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
      · push Not at hne
        obtain ⟨e, l', hmem, hl'⟩ := hne
        have h1e : patternSum ([] : List (Pattern T1)) = 1 :=
          ih2 e l' hmem [] (by simp [hl'])
        have hempty : IsEmpty (Value T1) := isEmpty_of_zero_eq_one h1e
        exact @patternSum_eq_one_of_isEmpty_right T0 T1 hempty ps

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


theorem Pattern.basis_idem {T : DataType} {p : Pattern T} (h : p.Basis)
    (σ : Valuation p.Γ) (v : Value T) : star (p.mat σ v) * p.mat σ v = p.mat σ v := by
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

end Qunity
