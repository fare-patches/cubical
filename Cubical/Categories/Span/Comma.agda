{-
  Compose spans A ← S → M and M ← T → C using the comma category
  of their inner legs F and G. In place of the equality F s ≡ G t
  in the path pullback, an object carries a morphism d : F s → G t.
  A pair (u , v) defines a morphism to (s′ , t′ , e) precisely when
  d ⋆ G v ≡ F u ⋆ e. Neither d nor e need be invertible.

  A family on the arrows of M can restrict the objects of the
  comma category. We keep all squares between the selected objects.
  Composition pastes squares along a shared edge, so the family
  need not be closed under composition.

  Roland Baumann, A Weakly Unital 3-Category of Spans with Comma
  Object Composition (2025), §§2.3 and 4.2.
-}
module Cubical.Categories.Span.Comma where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Comma using (module Comma)
open import Cubical.Categories.Instances.FullSubcategory using (FullSubcategory; FullInclusion)
open import Cubical.Categories.Span.Base

private
  variable
    ℓA ℓA' ℓM ℓM' ℓC ℓC' ℓS ℓS' ℓT ℓT' ℓP : Level

open Span
open Functor

module _ {A : Category ℓA ℓA'} {M : Category ℓM ℓM'} {C : Category ℓC ℓC'}
         (S : Span A M ℓS ℓS') (T : Span M C ℓT ℓT') where
  private module K = Comma (S .right) (T .left)

  -- Define the legs componentwise so their functor laws reduce
  -- to those of the outer legs even in iterated composites.
  commaCompose : Span A C (ℓ-max (ℓ-max ℓS ℓT) ℓM') (ℓ-max (ℓ-max ℓS' ℓT') ℓM')
  commaCompose .apex = K.apex
  commaCompose .left .F-ob x = S .left ⟅ K.π₁ ⟅ x ⟆ ⟆
  commaCompose .left .F-hom f = S .left .F-hom (K.π₁ .F-hom f)
  commaCompose .left .F-id = S .left .F-id
  commaCompose .left .F-seq f g = S .left .F-seq (K.π₁ .F-hom f) (K.π₁ .F-hom g)
  commaCompose .right .F-ob x = T .right ⟅ K.π₂ ⟅ x ⟆ ⟆
  commaCompose .right .F-hom f = T .right .F-hom (K.π₂ .F-hom f)
  commaCompose .right .F-id = T .right .F-id
  commaCompose .right .F-seq f g = T .right .F-seq (K.π₂ .F-hom f) (K.π₂ .F-hom g)

  -- The evidence for P is part of the object. It need not be propositional.
  restrictedCommaCompose : (∀ {x y} → M [ x , y ] → Type ℓP) →
    Span A C (ℓ-max (ℓ-max (ℓ-max ℓS ℓT) ℓM') ℓP) (ℓ-max (ℓ-max ℓS' ℓT') ℓM')
  restrictedCommaCompose P = span (FullSubcategory K.apex keep)
    (commaCompose .left ∘F incl) (commaCompose .right ∘F incl)
    where
    keep = λ (x : Category.ob K.apex) → P (x .snd)
    incl = FullInclusion K.apex keep
