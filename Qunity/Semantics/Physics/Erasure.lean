import Qunity.Semantics.Physics.Patterns

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

/-!
# Erasure semantics

Syntactic shape, hygiene, free variables, and the erasure support/alignment induction.
-/

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker
open Matrix

namespace Qunity

/-! ## Relative-phase application amplitude -/

theorem gphase_appAmplitude {Γc Γq Δrv : Context} {e : Expression} {T' : DataType}
    {γ : RealConstant} (dp : PureDerivation [] Δrv (.var "x") T')
    (de : PureDerivation Γc Γq e T') (σ : Valuation Γc) (τ : Valuation Γq) (v : Value T') :
    pureAmplitude (.hasTypePureApp (.hasTypeRphase (γ := γ) (γ' := γ) dp) de) σ τ v
      = phase γ * pureAmplitude de σ τ v := by
  change PureMatrix (.hasTypePureApp (.hasTypeRphase (γ := γ) (γ' := γ) dp) de) σ τ v = _
  rw [pureMatrix_pureApp, coherentMatrix_rphase dp γ γ, show (phase γ - phase γ) = 0 from sub_self _, zero_smul, add_zero, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]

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
      | hasTypePureApp df de => cases df ; simp only [PureDerivation.depth] at hd ; omega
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
  rw [Context.well_formed_iff_variables_distinct, List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem] at h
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
    Context.dom Γ ⊆ Context.dom (Γ ++ Δ) := by rw [Context.dom_append]; exact Finset.subset_union_left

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
        | hasTypePureApp df de => cases df ; simp only [PureDerivation.depth] at hd ; omega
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
    have hp : (fun u => mixedAmplitude dMix
        ((Valuation.split (Γ := Γ) (Δ := Γ') σ).1.append
          (Valuation.split (Γ := Δ) (Δ := Δ') (δ.append a)).1)
        ((Valuation.split (Γ := Γ) (Δ := Γ') σ).1.append
          (Valuation.split (Γ := Δ) (Δ := Δ') (δ.append a)).1) u u) = probD δ := by
      funext u
      rw [hprob δ a]
    rw [PureMatrix, pureAmplitude.eq_8]
    simp only [hp]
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
  · -- membership: the erasure support pins both lookups to the same projection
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

end Qunity
