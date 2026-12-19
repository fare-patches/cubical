{-
  The left leg is split surjective on objects and split full. We choose
  a representative of each object and a lift of each morphism between
  the images of any two apex objects.

  For a faithful left leg these are the choices for an anafunctor
  described in Span.Relation.Functor. Without faithfulness the selected
  lifts can fail to preserve composition (Span.Split.Examples).

  This example combines data on 2-cells with a propositional restriction.
  An action on marks records how a comparison carries representatives
  to representatives, including higher paths. To preserve both choices
  we also require that the comparison preserve the selected lifts,
  using the same proposition as for split spans.
-}
module Cubical.Categories.Span.Choices where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Modalities.Family
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Relation
open import Cubical.Categories.Span.Marked
import Cubical.Categories.Span.Marked.Equivalence as E
import Cubical.Categories.Span.Split as L
import Cubical.WildCat.Base as W
open import Cubical.WildCat.Bicategory
open import Cubical.WildCat.Bicategory.Decorated
open import Cubical.WildCat.Bicategory.HomProperty₂

open Span
open Functor
open Marked
open E.Choice
open TotalityLaws identityFamily

module _ {ℓ ℓ'} where
  private variable
    A B : Category ℓ ℓ'

  record Choices (T : Marked A B) : Type (ℓ-max ℓ ℓ') where
    no-eta-equality
    constructor mkChoices
    field
      objects : E.Choice T
      lifts : SplitLocallyLeftTotal (T .unmarked)

  open Choices

  SpanWithChoices : Category ℓ ℓ' → Category ℓ ℓ' → Type (ℓ-suc (ℓ-max ℓ ℓ'))
  SpanWithChoices A B = Σ (Marked A B) Choices

  -- Mark the graph of the chosen representatives. Composition instead
  -- pairs marks, so the same object choice can have different markings.
  withChoices : (S : Span A B ℓ ℓ') →
    SplitLeftTotal S × SplitLocallyLeftTotal S → SpanWithChoices A B
  withChoices S (s , l) = graphMarked S s ,
    mkChoices (E.choice s (λ a → a , refl) (uniqueGraph S s)) l

  toSplitSpan : SpanWithChoices A B → L.SplitSpan A B
  toSplitSpan (T , p) = T .unmarked , p .lifts

  choicesDecoration :
    Decoration (MarkedSpans {ℓ} {ℓ'}) (λ X → X) (λ _ _ → Choices)
  choicesDecoration .Decoration.id₁ᴰ A =
    mkChoices (E.choice (leftTotalId {A = A}) (λ _ → tt*) (uniqueId A))
              (L.liftsDecoration .Decoration.id₁ᴰ A)
  choicesDecoration .Decoration.comp₁ᴰ A B C {S} {T} p q =
    mkChoices
      (E.choice (leftTotalCompose (S .unmarked) (T .unmarked) (s .rep) (t .rep))
        (λ a → s .pick a , t .pick (S .unmarked .right ⟅ s .rep a .fst ⟆))
        (uniqueCompose S T (s .unique) (t .unique)))
      (L.liftsDecoration .Decoration.comp₁ᴰ A B C
        {S .unmarked} {T .unmarked} (p .lifts) (q .lifts))
    where
    s = p .objects
    t = q .objects

  private
    module R = HomProperty₂ (L.preservingLifts {ℓ} {ℓ'})
    markedChoices = decorated MarkedSpans (λ X → X) choicesDecoration

    preservingChoices : HomProperty₂ {r = ℓ-max ℓ ℓ'} markedChoices
    preservingChoices .HomProperty₂.over F G m =
      R.over (toSplitSpan F) (toSplitSpan G) (m .fst)
    preservingChoices .HomProperty₂.isPropOver F G m =
      R.isPropOver (toSplitSpan F) (toSplitSpan G) (m .fst)
    preservingChoices .HomProperty₂.id₂ᴰ F = R.id₂ᴰ (toSplitSpan F)
    preservingChoices .HomProperty₂.verticalᴰ F G K {u} {v} =
      R.verticalᴰ (toSplitSpan F) (toSplitSpan G) (toSplitSpan K) {u .fst} {v .fst}
    preservingChoices .HomProperty₂.horizontalᴰ F F' G G' {u} {v} =
      R.horizontalᴰ (toSplitSpan F) (toSplitSpan F') (toSplitSpan G) (toSplitSpan G')
        {u .fst} {v .fst}
    preservingChoices .HomProperty₂.unitorLᴰ F = R.unitorLᴰ (toSplitSpan F)
    preservingChoices .HomProperty₂.unitorRᴰ F = R.unitorRᴰ (toSplitSpan F)
    preservingChoices .HomProperty₂.associatorᴰ F G K =
      R.associatorᴰ (toSplitSpan F) (toSplitSpan G) (toSplitSpan K)

  SpansWithChoices : WildBicategory (ℓ-suc (ℓ-max ℓ ℓ'))
    (ℓ-suc (ℓ-max ℓ ℓ')) (ℓ-max ℓ ℓ')
  SpansWithChoices = restrict markedChoices preservingChoices

  module _ {A B : Category ℓ ℓ'} (F G : SpanWithChoices A B) where
    private
      Cells = WildBicategory.hom SpansWithChoices A B W.[ F , G ]
      Keeps = E.PreservesChoice (F .snd .objects) (G .snd .objects)

    -- Replace the action on marks by paths in the target fibers.
    -- The span map and its proof of preservation of lifts stay fixed.
    cellChoicesEquiv : Cells ≃
      (Σ[ p ∈ Σ _ Keeps ]
        L.preservesLifts (toSplitSpan F) (toSplitSpan G) (p .fst))
    cellChoicesEquiv = Σ-cong-equiv-fst
      {B = λ p → L.preservesLifts (toSplitSpan F) (toSplitSpan G) (p .fst)}
      (E.markedMapEquiv (F .snd .objects) (G .snd .objects))

    cellRepresentatives : (u : Cells) → Keeps (u .fst .fst)
    cellRepresentatives u = cellChoicesEquiv .fst u .fst .snd

  inducedFunctorWithChoices : (F : SpanWithChoices A B) →
    isFaithful (F .fst .unmarked .left) → Functor A B
  inducedFunctorWithChoices (T , p) = inducedFunctor (T .unmarked) (p .objects .rep) (p .lifts)
