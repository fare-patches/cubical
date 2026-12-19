{-
  The legs of a span give a functor from its apex to A ×C B.
  Spans compose by a path pullback over the common endpoint.
-}
module Cubical.Categories.Span.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.PathPullback

private
  variable
    ℓA ℓA' ℓB ℓB' ℓC ℓC' ℓS ℓS' ℓT ℓT' : Level
    A : Category ℓA ℓA'
    B : Category ℓB ℓB'
    C : Category ℓC ℓC'

record Span (A : Category ℓA ℓA') (B : Category ℓB ℓB')
            (ℓS ℓS' : Level) :
  Type (ℓ-max (ℓ-max (ℓ-max ℓA ℓA') (ℓ-max ℓB ℓB'))
              (ℓ-suc (ℓ-max ℓS ℓS'))) where
  no-eta-equality
  constructor span
  field
    apex : Category ℓS ℓS'
    left : Functor apex A
    right : Functor apex B

open Span

idSpan : (A : Category ℓA ℓA') → Span A A ℓA ℓA'
idSpan A .apex = A
idSpan A .left = 𝟙⟨ A ⟩
idSpan A .right = 𝟙⟨ A ⟩

converseSpan : Span A B ℓS ℓS' → Span B A ℓS ℓS'
converseSpan S .apex = S .apex
converseSpan S .left = S .right
converseSpan S .right = S .left

module _ {B : Category ℓB ℓB'} (S : Span A B ℓS ℓS')
         (T : Span B C ℓT ℓT') where
  private module P = PathPullback (S .right) (T .left)

  composeSpan : Span A C (ℓ-max (ℓ-max ℓS ℓT) ℓB) (ℓ-max (ℓ-max ℓS' ℓT') ℓB')
  composeSpan .apex = P.apex
  composeSpan .left = S .left ∘F P.π₁
  composeSpan .right = T .right ∘F P.π₂

-- The inverse triangles follow by precomposing with backward and using
-- sec to cancel forward ∘F backward.
record SpanIso {A : Category ℓA ℓA'} {B : Category ℓB ℓB'}
               (S : Span A B ℓS ℓS') (T : Span A B ℓT ℓT') :
  Type (ℓ-max (ℓ-max (ℓ-max ℓA ℓA') (ℓ-max ℓB ℓB'))
              (ℓ-max (ℓ-max ℓS ℓS') (ℓ-max ℓT ℓT'))) where
  no-eta-equality
  constructor spanIso
  field
    forward : Functor (S .apex) (T .apex)
    backward : Functor (T .apex) (S .apex)
    ret : backward ∘F forward ≡ 𝟙⟨ S .apex ⟩
    sec : forward ∘F backward ≡ 𝟙⟨ T .apex ⟩
    leg₁ : T .left ∘F forward ≡ S .left
    leg₂ : T .right ∘F forward ≡ S .right
