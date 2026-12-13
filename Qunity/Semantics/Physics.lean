import Qunity.Semantics.Physics.Physicality

/-!
# Kraus operators and the physical semantics of Qunity

This file formalizes Theorem 4.8 of the Qunity paper:

* the denotation of a pure expression (at a fixed classical valuation) and of a
  coherent program is a *Kraus operator*, i.e. a linear map `E` with
  `E† E ⊑ 1`;
* the denotation of a mixed expression and of a quantum channel is a completely
  positive, trace non-increasing superoperator.

We store a linear map `H(X) → H(Y)` as a `Matrix X Y ℂ` whose entry `M x y` is
the amplitude of `y` on input `x`.  Consequently matrix multiplication `A * B`
is the composite `B ∘ A`, and the Kraus condition `E† E ⊑ 1` reads
`M * M† ≤ 1` in the Loewner order on `Matrix X X ℂ`.

The development contains:

* the order/norm infrastructure and the rule-by-rule Kraus/CP/TNI bounds;
* the coherent-control rule, whose Kraus bound is the hardest case.  It is
  reduced to a block decomposition over the erased control context: distinct
  values of that context give orthogonal blocks, proved from an erasure
  support/alignment induction, and each block is a sub-convex combination of
  branch-body Kraus operators.  The argument uses the paper's implicit
  branch-freshness convention, exposed as `PureDeep`/`MixedDeep`/`ProgDeep`
  (built on `PureDerivation.Hygienic`);
* the headline results `pure_isKraus_hyg`, `coherent_isKraus_hyg`,
  `mixed_isCP_hyg`, `mixed_isTNI_hyg`, `channel_isCP_hyg`, `channel_isTNI_hyg`
  and the CPTP refinement `channel_isCPTP_of_isometry`.

Well-definedness is proved separately in `WellDefined.lean`.
-/
