{-
  Given a span A ← S → B, when can we recover the left image of
  a morphism from its right image and its two endpoints in S?

  Suppose the right leg is full. Every morphism in B between the
  images of the given endpoints then has a lift to S. We can recover
  its image in A precisely when all such lifts agree on the left.
  We need no choice of lifts.

  Keeping the objects of S and taking the morphisms from B gives
  the full image of the right leg. The recovered maps on hom-sets
  form a functor from this category to A. They are uniquely determined
  by requiring that projecting a morphism of S and then applying
  the functor gives its left image.
-}
module Cubical.Categories.Span.Descent where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.FullImage
open import Cubical.Categories.Span.Base
open import Cubical.Categories.Span.Relation.Base using (isLocallyLeftUnique)

module _ {ℓA ℓA' ℓB ℓB' ℓS ℓS'}
         {A : Category ℓA ℓA'} {B : Category ℓB ℓB'}
         (S : Span A B ℓS ℓS') where
  open Span S
  open Functor
  private
    module L = Functor left
    module R = Functor right
    fullImage = FullImage right

  -- Necessity uses neither fullness nor functoriality of the proposed maps.
  factor→locallyLeftUnique :
    (k : ∀ {x y} → fullImage [ x , y ] → A [ L.F-ob x , L.F-ob y ]) →
    (∀ {x y} (u : apex [ x , y ]) → k {x} {y} (R.F-hom u) ≡ L.F-hom u) →
    isLocallyLeftUnique S
  factor→locallyLeftUnique k law {x} {y} u v p =
    sym (law u) ∙ cong (k {x} {y}) p ∙ law v

  module Descent (full : isFull right) (agree : isLocallyLeftUnique S) where
    -- Only the left image escapes the truncation. Agreement makes
    -- the map from lifts to this hom-set constant.
    private
      fromLifts : ∀ {x y} (f : fullImage [ x , y ]) →
        (∃[ u ∈ apex [ x , y ] ] R.F-hom u ≡ f) → A [ L.F-ob x , L.F-ob y ]
      fromLifts f = PT.rec→Set (Category.isSetHom A) (λ w → L.F-hom (w .fst))
        (λ w v → agree (w .fst) (v .fst) (w .snd ∙ sym (v .snd)))

    descendHom : ∀ {x y} → fullImage [ x , y ] → A [ L.F-ob x , L.F-ob y ]
    descendHom {x} {y} f = fromLifts {x} {y} f (full x y f)

    -- Any particular lift suffices to compute the result.
    computes : ∀ {x y} (u : apex [ x , y ]) → descendHom {x} {y} (R.F-hom u) ≡ L.F-hom u
    computes {x} {y} u = cong (fromLifts {x} {y} (R.F-hom u))
      (PT.squash₁ (full x y (R.F-hom u)) PT.∣ u , refl ∣₁)

    -- For composition we may use the composite of any two lifts.
    descend : Functor fullImage A
    descend .F-ob = L.F-ob
    descend .F-hom = descendHom
    descend .F-id {x} = cong (descendHom {x} {x}) (sym R.F-id) ∙
      computes (Category.id apex) ∙ L.F-id
    descend .F-seq {x} {y} {z} f g = PT.rec2 (Category.isSetHom A _ _)
      (λ { (u , p) (v , q) →
        cong (descendHom {x} {z}) (sym (R.F-seq u v ∙ cong₂ (Category._⋆_ B) p q)) ∙
        computes (u ⋆⟨ apex ⟩ v) ∙ L.F-seq u v ∙
        cong₂ (Category._⋆_ A)
          (sym (computes u) ∙ cong (descendHom {x} {y}) p)
          (sym (computes v) ∙ cong (descendHom {y} {z}) q) })
      (full x y f) (full y z g)

    factor : descend ∘F ToFullImage right ≡ left
    factor = Functor≡ (λ _ → refl) computes

    unique : ∀ {x y} (k : fullImage [ x , y ] → A [ L.F-ob x , L.F-ob y ]) →
      ((u : apex [ x , y ]) → k (R.F-hom u) ≡ L.F-hom u) → k ≡ descendHom {x} {y}
    unique {x} {y} k law = funExt λ f → PT.rec (Category.isSetHom A _ _)
      (λ { (u , p) → cong k (sym p) ∙ law u ∙ sym (computes u) ∙
        cong (descendHom {x} {y}) p }) (full x y f)
