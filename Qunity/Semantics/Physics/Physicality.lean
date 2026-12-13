import Qunity.Semantics.Physics.Erasure

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

/-!
# Physicality

Deep freshness, the coherent-control block bound, and the final physicality theorems.
-/

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker
open Matrix

namespace Qunity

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
      rw [Valuation.split_append]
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
