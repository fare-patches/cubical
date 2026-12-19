{-
  Totality and uniqueness are closed under composition by path pullback.
  On morphisms the matching paths compare the two images only after
  transport along the paths matching their endpoints.
-}
module Cubical.Categories.Span.Relation.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Modalities.Family
open import Cubical.Modalities.Modality
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functor.Properties
open import Cubical.Categories.Instances.PathPullback
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Relation.Base

open Span
open Functor
open ModalFamily

private
  variable
    ℓA ℓA' ℓB ℓB' ℓC ℓC' ℓD ℓD' ℓS ℓS' ℓT ℓT' ℓU ℓU' : Level
    A : Category ℓA ℓA'
    B : Category ℓB ℓB'
    C : Category ℓC ℓC'
    D : Category ℓD ℓD'

module TotalityLaws (M : ModalFamily) where
  private module Mod {ℓ} = Modality (ModalFamily.modalityAt M {ℓ})

  leftTotalId : ◯LeftTotal M (idSpan A)
  leftTotalId x = Mod.η (x , refl)

  rightTotalId : ◯RightTotal M (idSpan A)
  rightTotalId {A = A} = leftTotalId {A = A}

  locallyLeftTotalId : ◯LocallyLeftTotal M (idSpan A)
  locallyLeftTotalId x y f = Mod.η (f , refl)

  locallyRightTotalId : ◯LocallyRightTotal M (idSpan A)
  locallyRightTotalId {A = A} = locallyLeftTotalId {A = A}

  module _ (S : Span A B ℓS ℓS') (T : Span B C ℓT ℓT') where
    private module P = PathPullback (S .right) (T .left)

    leftTotalCompose : ◯LeftTotal M S → ◯LeftTotal M T →
      ◯LeftTotal M (composeSpan S T)
    leftTotalCompose u v a =
      bind M (u a) λ { (x , p) →
        fmap M (λ w → P.fiber₁ x w .fst , p) (v (S .right .F-ob x)) }

    locallyLeftTotalCompose : ◯LocallyLeftTotal M S → ◯LocallyLeftTotal M T →
      ◯LocallyLeftTotal M (composeSpan S T)
    locallyLeftTotalCompose u v x y h =
      bind M (u (P.π₁ ⟅ x ⟆) (P.π₁ ⟅ y ⟆) h) λ { (f , p) →
        fmap M (λ w → P.HomLifts.lift₁ x y f w .fst , p)
          (v _ _ (P.HomLifts.across₁ x y f)) }

  -- Swapping the pullback factors takes left witnesses for the reversed
  -- composite to right witnesses for the original composite.
  module _ (S : Span A B ℓS ℓS') (T : Span B C ℓT ℓT') where
    private
      module P = PathPullback (S .right) (T .left)
      revT = converseSpan T
      revS = converseSpan S
      module Back = P.BySwap (composeSpan revT revS .left)

    rightTotalCompose : ◯RightTotal M S → ◯RightTotal M T →
      ◯RightTotal M (composeSpan S T)
    rightTotalCompose u v c =
      fmap M (Back.onOb c) (leftTotalCompose revT revS v u c)

    locallyRightTotalCompose : ◯LocallyRightTotal M S → ◯LocallyRightTotal M T →
      ◯LocallyRightTotal M (composeSpan S T)
    locallyRightTotalCompose u v x y h =
      fmap M (Back.onHom x y h) (locallyLeftTotalCompose revT revS v u _ _ h)

-- Reassociation preserves chosen preimages, including their paths.
module _ (S : Span A B ℓS ℓS') (T : Span B C ℓT ℓT')
         (U : Span C D ℓU ℓU') where
  private
    open TotalityLaws identityFamily
    α = SpanIso.forward (composeSpanAssoc S T U)

  leftTotalAssoc : (s : SplitLeftTotal S) (t : SplitLeftTotal T)
    (u : SplitLeftTotal U) (a : Category.ob A) →
    let x , p = leftTotalCompose (composeSpan S T) U (leftTotalCompose S T s t) u a
    in (α ⟅ x ⟆ , p) ≡ leftTotalCompose S (composeSpan T U) s (leftTotalCompose T U t u) a
  leftTotalAssoc s t u a = refl

  locallyLeftTotalAssoc : (s : SplitLocallyLeftTotal S)
    (t : SplitLocallyLeftTotal T) (u : SplitLocallyLeftTotal U)
    (x y : Category.ob ((composeSpan (composeSpan S T) U) .apex)) (f : _) →
    let h , p = locallyLeftTotalCompose (composeSpan S T) U
          (locallyLeftTotalCompose S T s t) u x y f
    in (α .F-hom h , p) ≡ locallyLeftTotalCompose S (composeSpan T U)
       s (locallyLeftTotalCompose T U t u) (α ⟅ x ⟆) (α ⟅ y ⟆) f
  locallyLeftTotalAssoc s t u x y f = refl

leftUniqueId : LeftUnique (idSpan A)
leftUniqueId _ _ e = e

rightUniqueId : RightUnique (idSpan A)
rightUniqueId _ _ e = e

locallyLeftUniqueId : isLocallyLeftUnique (idSpan A)
locallyLeftUniqueId _ _ e = e

locallyRightUniqueId : isLocallyRightUnique (idSpan A)
locallyRightUniqueId _ _ e = e

module _ {B : Category ℓB ℓB'} (S : Span A B ℓS ℓS')
         (T : Span B C ℓT ℓT') where
  private ST = composeSpan S T

  leftUniqueCompose : LeftUnique S → LeftUnique T → LeftUnique ST
  leftUniqueCompose s t ((x , u) , p) ((y , v) , q) e =
    s x y (p ∙ t u v e ∙ sym q)

  rightUniqueCompose : RightUnique S → RightUnique T → RightUnique ST
  rightUniqueCompose s t ((x , u) , p) ((y , v) , q) e =
    t u v (sym p ∙ s x y e ∙ q)

  locallyLeftUniqueCompose : isLocallyLeftUnique S → isLocallyLeftUnique T →
    isLocallyLeftUnique ST
  locallyLeftUniqueCompose s t {x} {y} ((u , f) , p) ((v , g) , q) e =
    s u v (sym (fromPathP {A = back} (λ i → p (~ i))) ∙
      cong (transport (λ i → back i)) (t f g e) ∙
      fromPathP {A = back} (λ i → q (~ i)))
    where back = λ i → B [ x .snd (~ i) , y .snd (~ i) ]

  locallyRightUniqueCompose : isLocallyRightUnique S → isLocallyRightUnique T →
    isLocallyRightUnique ST
  locallyRightUniqueCompose s t {x} {y} ((u , f) , p) ((v , g) , q) e =
    t f g (sym (fromPathP {A = along} p) ∙
      cong (transport (λ i → along i)) (s u v e) ∙ fromPathP {A = along} q)
    where along = λ i → B [ x .snd i , y .snd i ]

-- Faithfulness of a leg implies local uniqueness on the opposite side.
faithfulRight→locallyLeftUnique : (S : Span A B ℓS ℓS') →
  isFaithful (S .right) → isLocallyLeftUnique S
faithfulRight→locallyLeftUnique S h f g p =
  cong (S .left .F-hom) (h _ _ f g p)

faithfulLeft→locallyRightUnique : (S : Span A B ℓS ℓS') →
  isFaithful (S .left) → isLocallyRightUnique S
faithfulLeft→locallyRightUnique S =
  faithfulRight→locallyLeftUnique (converseSpan S)

module _ (S : Span A B ℓS ℓS') (T : Span B C ℓT ℓT') where
  private module P = PathPullback (S .right) (T .left)

  faithfulLeftCompose : isFaithful (S .left) → isFaithful (T .left) →
    isFaithful (composeSpan S T .left)
  faithfulLeftCompose s t =
    isFaithfulG∘F {F = P.π₁} {G = S .left} (P.faithful₁ t) s

  faithfulRightCompose : isFaithful (S .right) → isFaithful (T .right) →
    isFaithful (composeSpan S T .right)
  faithfulRightCompose s t =
    isFaithfulG∘F {F = P.π₂} {G = T .right} (P.faithful₂ s) t

  fullyFaithfulLeftCompose : isFullyFaithful (S .left) →
    isFullyFaithful (T .left) → isFullyFaithful (composeSpan S T .left)
  fullyFaithfulLeftCompose s t =
    isFullyFaithfulG∘F {F = P.π₁} {G = S .left} (P.fullyFaithful₁ t) s

  fullyFaithfulRightCompose : isFullyFaithful (S .right) →
    isFullyFaithful (T .right) → isFullyFaithful (composeSpan S T .right)
  fullyFaithfulRightCompose s t =
    isFullyFaithfulG∘F {F = P.π₂} {G = T .right} (P.fullyFaithful₂ s) t
