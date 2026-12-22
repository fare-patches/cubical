{-
  Given a category C and a function p : X → ob C, give X the structure
  of a category by taking the morphisms from x to y to be precisely
  the morphisms from p x to p y in C.

  This lets us select, rename or duplicate objects while keeping the
  morphisms and their composition unchanged. The object type remains
  definitionally X, even when X lives in a smaller universe than ob C.

  For example, taking p to be the first projection of a dependent pair
  gives the full subcategory on objects equipped with extra data.

  For the factorization of a functor through its full image,
  apply this construction to its object map. See Instances.FullImage.

  See Max New et al., cubical-categorical-logic (2024),
  Cubical.Categories.Instances.ChangeOfObjects.
  Copyright (c) 2024 cubical-categorical-logic contributors (MIT).
-}
module Cubical.Categories.Instances.ChangeOfObjects where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base

module _ {ℓ ℓ' ℓX} {X : Type ℓX} (C : Category ℓ ℓ') (p : X → Category.ob C) where
  private module C = Category C
  open Category
  open Functor

  ChangeOfObjects : Category ℓX ℓ'
  ChangeOfObjects .ob = X
  ChangeOfObjects .Hom[_,_] x y = C [ p x , p y ]
  ChangeOfObjects .id = C.id
  ChangeOfObjects ._⋆_ = C._⋆_
  ChangeOfObjects .⋆IdL = C.⋆IdL
  ChangeOfObjects .⋆IdR = C.⋆IdR
  ChangeOfObjects .⋆Assoc = C.⋆Assoc
  ChangeOfObjects .isSetHom = C.isSetHom

  π : Functor ChangeOfObjects C
  π .F-ob = p
  π .F-hom f = f
  π .F-id = refl
  π .F-seq _ _ = refl

  isFullyFaithfulπ : isFullyFaithful π
  isFullyFaithfulπ _ _ = idEquiv _ .snd
