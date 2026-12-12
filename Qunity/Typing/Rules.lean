import Mathlib.Data.Finset.Basic
import Qunity.Language.Syntax
import Qunity.Language.SyntaxSugar
import Qunity.Language.Types
import Qunity.Typing.Context

namespace Qunity

mutual
  def FreeVariables : Expression -> Finset Variable
    | .unit => ∅
    | .var x => {x}
    | .pair e₁ e₂
    | .tryCatch e₁ e₂ => FreeVariables e₁ ∪ FreeVariables e₂
    | .coherentControl e _ l _ =>
        FreeVariables e ∪ FreeVariablesBranches l
    | .application _ e => FreeVariables e

  def FreeVariablesBranches : List (Expression × Expression) → Finset Variable
    | [] => ∅
    | (e₁, e₂) :: l =>
      FreeVariables e₁ ∪ FreeVariables e₂ ∪ FreeVariablesBranches l
end

inductive Erases (x : String) : DataType -> List Expression -> Prop
where
  | erasesVar (n : Nat) (T : DataType) : Erases x T (.replicate n (.var x))
  | erasesGphase (T : DataType) (l1 : List Expression) (e : Expression) (l2 : List Expression) (γ : RealConstant) :
      Erases x T (l1 ++ e :: l2) →
      Erases x T (l1 ++ (e ▹ gphase T γ) :: l2)
  | erasesCtrl (T T' : DataType) (e : Expression) (l : List (Expression × Expression))  (l1 l2 : List Expression) :
      Erases x T' (l1 ++ l.map Prod.snd ++ l2) →
      Erases x T' (l1 ++ Expression.coherentControl e T l T' :: l2)
  | erasesPair0 (T₀ T₁ : DataType) (l : List (Expression × Expression)) :
      Erases x T₀ (l.map Prod.fst) →
      Erases x (T₀ ⊗ T₁) (l.map (Function.uncurry Expression.pair))
  | erasesPair1 (T₀ T₁ : DataType) (l : List (Expression × Expression)) :
      Erases x T₁ (l.map Prod.snd) →
      Erases x (T₀ ⊗ T₁) (l.map (Function.uncurry Expression.pair))

inductive Spanning : DataType -> List Expression -> Prop where
  | spanningVoid : Spanning .void []
  | spanningUnit : Spanning .unit [.unit]
  | spanningVar : Spanning T [.var x]
  | spanningSum :
      Spanning T es →
      Spanning T' e's →
      Spanning (T ⊕ T') (es.map (.application (.left T T')) ++ e's.map (.application (.right T T')))
  | spanningPair (l : List (Expression × List Expression)) :
      Spanning T (l.map Prod.fst) →
      (∀ (e l'), (e, l') ∈ l → Spanning T' l') →
      (∀ (e l'), (e, l') ∈ l → Disjoint (FreeVariables e) ((FreeVariables <$> l').foldl (· ∪ ·) ∅)) →
      Spanning (T ⊗ T') (l.flatMap fun (e, l') => l'.map fun e' => #(e, e'))
  | spanningPerm : Spanning T es → List.Perm es e's → Spanning T e's

/-- The paper's `ortho` judgment (O-Sub): the list `l` is a sublist of a
spanning list `l'`.  Note the orientation: `l` is the *given* (branch) list
and `l'` is the spanning extension. -/
def Ortho (T : DataType) (l : List Expression) : Prop :=
  ∃ l', List.Sublist l l' ∧ Spanning T l'

mutual
  open Context

  inductive Branches :
    Context → Context → Context → Context →
    List ((Expression × Expression) × Context) → DataType → DataType → Prop
  where
    | nil (Γ Γ' Δ Δ' : Context) (T T' : DataType) :
        Branches Γ Γ' Δ Δ' [] T T'
    | cons {Γ Γ' Δ Δ' Γⱼ eⱼ eⱼ' l T T'} :
        HasPureType [] Γⱼ eⱼ T →
        HasPureType (Γ ++ Γ' ++ Γⱼ) (Δ ++ Δ') eⱼ' T' →
        Branches Γ Γ' Δ Δ' l T T' →
        Branches Γ Γ' Δ Δ' (((eⱼ, eⱼ'), Γⱼ) :: l) T T'

  inductive HasPureType : Context -> Context -> Expression -> DataType -> Prop
  where
    | hasTypeUnit : WellFormed Γ → HasPureType Γ [] .unit .unit
    | hasTypeCVar : WellFormed (Γ₁ ++ [(x, T)] ++ Γ₂) →
        HasPureType (Γ₁ ++ [(x, T)] ++ Γ₂) [] (.var x) T
    | hasTypeQVar : WellFormed Γ → x ∉ Γ.dom → HasPureType Γ [(x, T)] (.var x) T
    | hasTypePurePair :
        WellFormed Γ →
        WellFormed (Δ ++ Δ₀ ++ Δ₁) →
        HasPureType Γ (Δ ++ Δ₀) e₀ T₀ →
        HasPureType Γ (Δ ++ Δ₁) e₁ T₁ →
        HasPureType Γ (Δ ++ Δ₀ ++ Δ₁) (.pair e₀ e₁) (T₀ ⊗ T₁)
    | hasTypeCtrl (Γ Γ' Δ Δ' : Context) (l : List ((Expression × Expression) × Context))
        (e : Expression) (T T' : DataType) :
        WellFormed (Γ ++ Γ' ++ Δ ++ Δ') →
        HasMixedType (Γ ++ Δ) e T →
        Ortho T (l.map (Prod.fst ∘ Prod.fst)) →
        Branches Γ Γ' Δ Δ' l T T' →
        (∀ x, x ∈ Context.dom Δ → Erases x T' (l.map (Prod.snd ∘ Prod.fst))) →
        HasPureType (Γ ++ Γ') (Δ ++ Δ') (.coherentControl e T (l.map Prod.fst) T') T'
    | hasTypePureApp :
        HasProgramType f (T ⇝ T') ->
        HasPureType Γ Δ e T ->
        HasPureType Γ Δ (e ▹ f) T'
    | hasTypePurePerm :
        WellFormed Γ' →
        WellFormed Δ' →
        HasPureType Γ Δ e T →
        List.Perm Γ Γ' →
        List.Perm Δ Δ' →
        HasPureType Γ' Δ' e T

  inductive HasMixedType : Context -> Expression -> DataType -> Prop
  where
    | hasTypeMix : WellFormed Δ → HasPureType [] Δ e T → HasMixedType Δ e T
    | hasMixedTypePerm :
        WellFormed Δ' →
        HasMixedType Δ e T →
        List.Perm Δ Δ' →
        HasMixedType Δ' e T
    | hasMixedTypePair :
        WellFormed (Δ ++ Δ₀ ++ Δ₁) →
        HasMixedType (Δ ++ Δ₀) e₀ T₀ →
        HasMixedType (Δ ++ Δ₁) e₁ T₁ →
        HasMixedType (Δ ++ Δ₀ ++ Δ₁) #(e₀, e₁) (T₀ ⊗ T₁)
    | hasTypeTry :
        WellFormed (Δ₀ ++ Δ₁) →
        HasMixedType Δ₀ e₀ T →
        HasMixedType Δ₁ e₁ T →
        HasMixedType (Δ₀ ++ Δ₁) (try e₀ catch e₁) T
    | hasMixedTypeApp :
        HasProgramType f (T ⇛ T') →
        HasMixedType Δ e T →
        HasMixedType Δ (e ▹ f) T'

  inductive HasProgramType : Program -> ProgramType -> Prop
  where
    | hasTypeGate : HasProgramType (.u₃ θ φ ρ) (Bit ⇝ Bit)
    | hasTypeLeft : HasProgramType (.left T₀ T₁) (T₀ ⇝ T₀ ⊕ T₁)
    | hasTypeRight : HasProgramType (.right T₀ T₁) (T₁ ⇝ T₀ ⊕ T₁)
    | hasCoherentTypeAbs :
        HasPureType [] Δ e T →
        HasPureType [] Δ e' T' →
        HasProgramType (.lambda e T e') (T ⇝ T')
    | hasTypeRphase :
        HasPureType [] Δ e T →
        HasProgramType (.rphase T e γ γ') (T ⇝ T)
    | hasTypeChannel :
        HasProgramType f (T ⇝ T') →
        HasProgramType f (T ⇛ T')
    | hasChannelTypeAbs :
        HasPureType [] (Δ ++ Δ₀) e T →
        HasMixedType Δ e' T' →
        HasProgramType (.lambda e T e') (T ⇛ T')
end

open Context

mutual
  theorem HasPureType.context_well_formed (h : HasPureType Γ Δ e T) :
      (Γ ++ Δ).WellFormed :=
    match h with
    | .hasTypeUnit hΓ => by simpa using hΓ
    | .hasTypeCVar hΓ => by simpa using hΓ
    | .hasTypeQVar hΓ hx => by
        rename_i x
        have hw : WellFormed ((x, T) :: Γ) := WellFormed.cons hΓ hx
        have hp : ((x, T) :: Γ).Perm (Γ ++ [(x, T)]) := by
          change ([(x, T)] ++ Γ).Perm (Γ ++ [(x, T)])
          exact List.perm_append_comm
        exact (permutation_preserves_well_formedness hp).mp hw
    | .hasTypePurePair hΓ hΔ h₀ h₁ =>
        concatenation_well_formed_iff_disjoint.mpr ⟨hΓ, hΔ,
          disjoint_of_shared_prefix_concatenation
            (concatenation_well_formed_iff_disjoint.mp
              (HasPureType.context_well_formed h₀)).2.2
            (concatenation_well_formed_iff_disjoint.mp
              (HasPureType.context_well_formed h₁)).2.2⟩
    | .hasTypeCtrl _ _ _ _ _ _ _ _ hWF _ _ __ _ => by
        rw [← List.append_assoc]
        exact hWF
    | .hasTypePureApp _ he =>
        HasPureType.context_well_formed he
    | .hasTypePurePerm _ _ he hpermΓ hpermΔ =>
        (permutation_preserves_well_formedness (hpermΓ.append hpermΔ)).mp
          (HasPureType.context_well_formed he)
    termination_by structural h

  theorem HasMixedType.context_well_formed (h : HasMixedType Δ e T) :
      Δ.WellFormed :=
    match h with
    | .hasTypeMix hΔ _ | .hasMixedTypePerm hΔ _ _
    | .hasMixedTypePair hΔ _ _ | .hasTypeTry hΔ _ _ => hΔ
    | .hasMixedTypeApp _ he => HasMixedType.context_well_formed he
    termination_by structural h
end

theorem HasPureType.context_permutation_invariant (hΓ : Γ₁.Perm Γ₂) (hΔ : Δ₁.Perm Δ₂) :
    HasPureType Γ₁ Δ₁ e T ↔ HasPureType Γ₂ Δ₂ e T := by
  constructor <;> intro h
  · rcases concatenation_well_formed_iff_disjoint.mp
      (HasPureType.context_well_formed h) with ⟨hΓWF, hΔWF, _⟩
    exact .hasTypePurePerm
      ((permutation_preserves_well_formedness hΓ).mp hΓWF)
      ((permutation_preserves_well_formedness hΔ).mp hΔWF)
      h hΓ hΔ
  · rcases concatenation_well_formed_iff_disjoint.mp
      (HasPureType.context_well_formed h) with
      ⟨hΓWF, hΔWF, _⟩
    exact .hasTypePurePerm
      ((permutation_preserves_well_formedness hΓ).mpr hΓWF)
      ((permutation_preserves_well_formedness hΔ).mpr hΔWF)
      h hΓ.symm hΔ.symm

theorem HasMixedType.context_permutation_disjoint (hΔ : Δ₁.Perm Δ₂) :
    HasMixedType Δ₁ e T ↔ HasMixedType Δ₂ e T := by
  constructor <;> intro h
  · exact .hasMixedTypePerm
      ((permutation_preserves_well_formedness hΔ).mp
        (HasMixedType.context_well_formed h))
      h hΔ
  · exact .hasMixedTypePerm
      ((permutation_preserves_well_formedness hΔ).mpr
        (HasMixedType.context_well_formed h))
      h hΔ.symm

theorem HasPureType.contexts_disjoint (h : HasPureType Γ Δ e T) :
    Context.Disjoint Γ Δ := by
  exact (concatenation_well_formed_iff_disjoint.mp (HasPureType.context_well_formed h)).2.2

end Qunity
