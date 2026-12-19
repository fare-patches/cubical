{-
  A span A ← S → B with surjective-on-objects, fully faithful left
  leg describes an anafunctor in the sense of Makkai (1996), as
  recalled by Roberts (2012, p. 789). Given representatives and lifts,
  we can construct an ordinary functor without any choice principle.

  Transport the endpoints before lifting. Faithfulness lets us check
  the functor laws after projecting the lifts back to A.
-}
module Cubical.Categories.Span.Relation.Functor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span.Base
open import Cubical.Categories.Span.Relation.Base

open Span
open Functor

module _ {ℓA ℓA' ℓB ℓB' ℓS ℓS'} {A : Category ℓA ℓA'} {B : Category ℓB ℓB'}
         (S : Span A B ℓS ℓS') (r : SplitLeftTotal S)
         (lifts : SplitLocallyLeftTotal S) (faithful : isFaithful (S .left)) where
  private
    back : (x y : Category.ob A) → I → Type ℓA'
    back x y i = A [ r x .snd (~ i) , r y .snd (~ i) ]

    chosenLift : ∀ {x y} (f : A [ x , y ]) →
      fiber (S .left .F-hom {r x .fst} {r y .fst})
            (transport (λ i → back x y i) f)
    chosenLift {x} {y} f =
      lifts (r x .fst) (r y .fst) (transport (λ i → back x y i) f)

    projects : ∀ {x y} (f : A [ x , y ]) →
      PathP (back x y) f (S .left .F-hom (chosenLift f .fst))
    projects {x} {y} f = toPathP {A = back x y} (sym (chosenLift f .snd))

    sectionF : Functor A (S .apex)
    sectionF .F-ob x = r x .fst
    sectionF .F-hom f = chosenLift f .fst
    sectionF .F-id {x} = faithful _ _ _ _
      (chosenLift (Category.id A {x}) .snd ∙
       fromPathP {A = back x x} (λ i → Category.id A {r x .snd (~ i)}) ∙
       sym (S .left .F-id))
    sectionF .F-seq {x} {y} {z} f g = faithful _ _ _ _
      (chosenLift (f ⋆⟨ A ⟩ g) .snd ∙
       fromPathP {A = back x z} (λ i → projects f i ⋆⟨ A ⟩ projects g i) ∙
       sym (S .left .F-seq (chosenLift f .fst) (chosenLift g .fst)))

  inducedFunctor : Functor A B
  inducedFunctor = S .right ∘F sectionF
