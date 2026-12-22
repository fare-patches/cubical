{-
  Given a category C and a function p : X → ob C, give X the structure
  of a category by taking the morphisms from x to y to be precisely
  the morphisms from p x to p y in C.

  This lets us select, rename or duplicate objects while keeping the
  morphisms and their composition unchanged. The object type remains
  definitionally X, even when X lives in a smaller universe than ob C.

  For example, taking p to be the first projection of a dependent pair
  gives the full subcategory on objects equipped with extra data.

  Taking p to be the object map of a functor F : B → C separates its
  action on morphisms from its action on objects. First project from B
  to the induced category, keeping the objects and applying F to the
  morphisms. Then apply F to the objects and keep the morphisms.
  This second functor is fully faithful, and their composite is F.
-}
module Cubical.Categories.Instances.Induced where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base

module Induced {ℓ ℓ' ℓX} (C : Category ℓ ℓ') {X : Type ℓX} (p : X → Category.ob C) where
  private module C = Category C
  open Category
  open Functor

  induced : Category ℓX ℓ'
  induced .ob = X
  induced .Hom[_,_] x y = C [ p x , p y ]
  induced .id = C.id
  induced ._⋆_ = C._⋆_
  induced .⋆IdL = C.⋆IdL
  induced .⋆IdR = C.⋆IdR
  induced .⋆Assoc = C.⋆Assoc
  induced .isSetHom = C.isSetHom

  include : Functor induced C
  include .F-ob = p
  include .F-hom f = f
  include .F-id = refl
  include .F-seq _ _ = refl

  includeFullyFaithful : isFullyFaithful include
  includeFullyFaithful _ _ = idEquiv _ .snd

module FactorThroughImage {ℓB ℓB' ℓC ℓC'}
    {B : Category ℓB ℓB'} {C : Category ℓC ℓC'} (F : Functor B C) where
  open Functor
  open Induced C (F-ob F) public renaming (induced to fullImage)

  project : Functor B fullImage
  project .F-ob x = x
  project .F-hom = F-hom F
  project .F-id = F-id F
  project .F-seq = F-seq F

  factorization : include ∘F project ≡ F
  factorization = Functor≡ (λ _ → refl) (λ _ → refl)
