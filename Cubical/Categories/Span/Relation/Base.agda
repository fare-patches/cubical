{-
  Read A ← S → B as a relation from A to B. Left totality supplies
  a witness for each object of A. Left uniqueness says that witnesses
  agreeing in B agree in A, without requiring equality in S.

  The local conditions use the relation on morphisms at each fixed
  pair of objects of S. Object types need not be sets, so agreement
  on objects can carry data even though local agreement is propositional.
-}
module Cubical.Categories.Span.Relation.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functor.Modal
open import Cubical.Categories.Span.Base
open import Cubical.Modalities.Family

open Span
open Functor

private
  variable
    ℓA ℓA' ℓB ℓB' ℓS ℓS' : Level

module _ {A : Category ℓA ℓA'} {B : Category ℓB ℓB'} where
  ◯LeftTotal : ModalFamily → Span A B ℓS ℓS' → Type (ℓ-max ℓS ℓA)
  ◯LeftTotal D S = ◯SurjectiveOb D (S .left)

  isLeftTotal : Span A B ℓS ℓS' → Type (ℓ-max ℓS ℓA)
  isLeftTotal = ◯LeftTotal propTruncFamily

  SplitLeftTotal : Span A B ℓS ℓS' → Type (ℓ-max ℓS ℓA)
  SplitLeftTotal = ◯LeftTotal identityFamily

  ◯RightTotal : ModalFamily → Span A B ℓS ℓS' → Type (ℓ-max ℓS ℓB)
  ◯RightTotal D S = ◯SurjectiveOb D (S .right)

  isRightTotal : Span A B ℓS ℓS' → Type (ℓ-max ℓS ℓB)
  isRightTotal = ◯RightTotal propTruncFamily

  SplitRightTotal : Span A B ℓS ℓS' → Type (ℓ-max ℓS ℓB)
  SplitRightTotal = ◯RightTotal identityFamily

  ◯LocallyLeftTotal : ModalFamily → Span A B ℓS ℓS' → Type (ℓ-max ℓS (ℓ-max ℓS' ℓA'))
  ◯LocallyLeftTotal D S = ◯Full D (S .left)

  isLocallyLeftTotal : Span A B ℓS ℓS' → Type (ℓ-max ℓS (ℓ-max ℓS' ℓA'))
  isLocallyLeftTotal = ◯LocallyLeftTotal propTruncFamily

  SplitLocallyLeftTotal : Span A B ℓS ℓS' → Type (ℓ-max ℓS (ℓ-max ℓS' ℓA'))
  SplitLocallyLeftTotal = ◯LocallyLeftTotal identityFamily

  ◯LocallyRightTotal : ModalFamily → Span A B ℓS ℓS' → Type (ℓ-max ℓS (ℓ-max ℓS' ℓB'))
  ◯LocallyRightTotal D S = ◯Full D (S .right)

  isLocallyRightTotal : Span A B ℓS ℓS' → Type (ℓ-max ℓS (ℓ-max ℓS' ℓB'))
  isLocallyRightTotal = ◯LocallyRightTotal propTruncFamily

  SplitLocallyRightTotal : Span A B ℓS ℓS' → Type (ℓ-max ℓS (ℓ-max ℓS' ℓB'))
  SplitLocallyRightTotal = ◯LocallyRightTotal identityFamily

module _ {A : Category ℓA ℓA'} {B : Category ℓB ℓB'} (S : Span A B ℓS ℓS') where
  LeftUnique : Type (ℓ-max ℓS (ℓ-max ℓA ℓB))
  LeftUnique = (x y : Category.ob (S .apex)) →
    S .right ⟅ x ⟆ ≡ S .right ⟅ y ⟆ → S .left ⟅ x ⟆ ≡ S .left ⟅ y ⟆

  isLocallyLeftUnique : Type (ℓ-max (ℓ-max ℓS ℓS') (ℓ-max ℓA' ℓB'))
  isLocallyLeftUnique = ∀ {x y} (f g : (S .apex) [ x , y ]) →
    S .right .F-hom f ≡ S .right .F-hom g → S .left .F-hom f ≡ S .left .F-hom g

module _ {A : Category ℓA ℓA'} {B : Category ℓB ℓB'} where
  RightUnique : Span A B ℓS ℓS' → Type (ℓ-max ℓS (ℓ-max ℓA ℓB))
  RightUnique S = LeftUnique (converseSpan S)

  isLocallyRightUnique : Span A B ℓS ℓS' →
    Type (ℓ-max (ℓ-max ℓS ℓS') (ℓ-max ℓA' ℓB'))
  isLocallyRightUnique S = isLocallyLeftUnique (converseSpan S)
