{-
  The comma category of F and G is displayed over the product of
  their domains. A functor into it pairs two functors with a natural
  transformation between their composites with F and G.

  Adapted from Cubical.Categories.Displayed.Instances.Comma in
  cubical-categorical-logic.
  Copyright (c) 2024 cubical-categorical-logic contributors (MIT).
-}
module Cubical.Categories.Instances.Comma where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Morphism
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Instances.BinProduct as BP
open import Cubical.Categories.Instances.TotalCategory.Base
import Cubical.Categories.Instances.TotalCategory.Properties as TC
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.HLevels
open import Cubical.Categories.Displayed.Instances.Reindex.Base
open import Cubical.Categories.Displayed.Instances.StructureOver.Base

private
  variable
    ℓL ℓL' ℓM ℓM' ℓR ℓR' ℓX ℓX' : Level

  module _ (M : Category ℓM ℓM') where
    open StructureOver
    module M = Category M

    squares : StructureOver (M ×C M) ℓM' ℓM'
    squares .ob[_] (m , n) = M [ m , n ]
    squares .Hom[_][_,_] (u , v) d e = d M.⋆ v ≡ u M.⋆ e
    squares .idᴰ = M.⋆IdR _ ∙ sym (M.⋆IdL _)
    squares ._⋆ᴰ_ {f = u , v} {u' , v'} {d} {e} {r} =
      compSq M {f = d} {v} {u} {e} {v'} {u'} {r}
    squares .isPropHomᴰ = M.isSetHom _ _

module Comma {L : Category ℓL ℓL'} {M : Category ℓM ℓM'}
             {R : Category ℓR ℓR'} (F : Functor L M) (G : Functor R M) where
  open Functor
  open NatTrans

  Commaᴰ : Categoryᴰ (L ×C R) ℓM' ℓM'
  Commaᴰ = reindex (StructureOver→Catᴰ (squares M)) (F ×F G)

  hasPropHomsCommaᴰ : hasPropHoms Commaᴰ
  hasPropHomsCommaᴰ _ _ _ = Category.isSetHom M _ _

  apex : Category (ℓ-max (ℓ-max ℓL ℓR) ℓM') (ℓ-max (ℓ-max ℓL' ℓR') ℓM')
  apex = ∫C Commaᴰ

  π₁ : Functor apex L
  π₁ = BP.Fst L R ∘F TC.Fst {Cᴰ = Commaᴰ}

  π₂ : Functor apex R
  π₂ = BP.Snd L R ∘F TC.Fst {Cᴰ = Commaᴰ}

  π⇒ : NatTrans (F ∘F π₁) (G ∘F π₂)
  π⇒ .N-ob = snd
  π⇒ .N-hom f = sym (f .snd)

  module Universal (X : Category ℓX ℓX') where
    Cone : Type (ℓ-max (ℓ-max ℓX ℓX')
      (ℓ-max (ℓ-max ℓL ℓL') (ℓ-max (ℓ-max ℓR ℓR') ℓM')))
    Cone = Σ[ U ∈ Functor X L ] Σ[ V ∈ Functor X R ]
      NatTrans (F ∘F U) (G ∘F V)

    pair : Cone → Functor X apex
    pair (U , V , α) = TC.intro (U ,F V)
      (mkPropHomsSection hasPropHomsCommaᴰ (α .N-ob) (λ f → sym (α .N-hom f)))

    cone : Functor X apex → Cone
    cone H .fst = π₁ ∘F H
    cone H .snd .fst = π₂ ∘F H
    cone H .snd .snd .N-ob x = π⇒ .N-ob (H ⟅ x ⟆)
    cone H .snd .snd .N-hom f = π⇒ .N-hom (H .F-hom f)

    pairCone : (H : Functor X apex) → pair (cone H) ≡ H
    pairCone H = Functor≡ (λ _ → refl) (λ _ → refl)

    conePair : (c : Cone) → cone (pair c) ≡ c
    conePair c@(U , V , α) i = u i , v i ,
      makeNatTransPathP {α = cone (pair c) .snd .snd} {β = α}
        (cong (F ∘F_) u) (cong (G ∘F_) v) refl i
      where
      u : π₁ ∘F pair c ≡ U
      u = Functor≡ (λ _ → refl) (λ _ → refl)
      v : π₂ ∘F pair c ≡ V
      v = Functor≡ (λ _ → refl) (λ _ → refl)

    coneEquiv : Functor X apex ≃ Cone
    coneEquiv = isoToEquiv (iso cone pair conePair pairCone)
