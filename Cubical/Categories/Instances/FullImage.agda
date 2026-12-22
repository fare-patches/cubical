{-
  Factor F : B → C through the change of objects of C along F₀.
  ToFullImage fixes the objects of B and acts by F on morphisms.
  FromFullImage acts by F on objects and fixes the morphisms of C.
  In particular, two objects of B with the same image keep their
  distinct names in FullImage F.

  See Max New et al., cubical-categorical-logic (2024),
  Cubical.Categories.Instances.FullImage.
  Copyright (c) 2024 cubical-categorical-logic contributors (MIT).
-}
module Cubical.Categories.Instances.FullImage where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.ChangeOfObjects

module _ {ℓB ℓB' ℓC ℓC'} {B : Category ℓB ℓB'} {C : Category ℓC ℓC'}
         (F : Functor B C) where
  open Functor

  FullImage : Category ℓB ℓC'
  FullImage = ChangeOfObjects C (F-ob F)

  ToFullImage : Functor B FullImage
  ToFullImage .F-ob x = x
  ToFullImage .F-hom = F-hom F
  ToFullImage .F-id = F-id F
  ToFullImage .F-seq = F-seq F

  FromFullImage : Functor FullImage C
  FromFullImage = π C (F-ob F)

  isFullyFaithfulFromFullImage : isFullyFaithful FromFullImage
  isFullyFaithfulFromFullImage = isFullyFaithfulπ C (F-ob F)

  CompFullImage : FromFullImage ∘F ToFullImage ≡ F
  CompFullImage = Functor≡ (λ _ → refl) (λ _ → refl)
