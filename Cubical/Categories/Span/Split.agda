{-
  Spans with chosen lifts of morphisms and maps preserving those lifts.
  The choices need not preserve identities or composition.

  For fixed endpoints, a split full left leg chooses a lift of each
  morphism between their images. A span map preserves these choices
  exactly when it sends selected morphisms to selected morphisms.
  This formulation avoids transporting the input morphism along the
  map's triangle. In a composite, a morphism is selected exactly when
  both of its components are selected.
-}
module Cubical.Categories.Span.Split where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Modalities.Family using (identityFamily)
open import Cubical.Categories.Instances.PathPullback
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Relation
open import Cubical.Categories.Span.Map
open import Cubical.Categories.Span.Bicategory
open import Cubical.WildCat.Bicategory
open import Cubical.WildCat.Bicategory.Decorated
open import Cubical.WildCat.Bicategory.HomProperty₂

open Span
open SpanMap
open Functor
open Decoration

module _ {ℓ ℓ'} where
  private variable
    A B C : Category ℓ ℓ'

  open TotalityLaws identityFamily

  liftsDecoration :
    Decoration (Spans ℓ ℓ') (λ A → A) (λ _ _ → SplitLocallyLeftTotal)
  liftsDecoration .id₁ᴰ A = locallyLeftTotalId {A = A}
  liftsDecoration .comp₁ᴰ A B C {S} {T} = locallyLeftTotalCompose S T

  private
    allMaps = decorated (Spans ℓ ℓ') (λ A → A) liftsDecoration

  SplitSpan : Category ℓ ℓ' → Category ℓ ℓ' → Type (ℓ-suc (ℓ-max ℓ ℓ'))
  SplitSpan A B = Σ (Span A B ℓ ℓ') SplitLocallyLeftTotal

  module Selection {A B : Category ℓ ℓ'} (F : SplitSpan A B) where
    private
      S : Span A B ℓ ℓ'
      S = F .fst
      u = F .snd

    isSelected : ∀ x y → S .apex [ x , y ] → Type ℓ'
    isSelected x y f = u x y (S .left .F-hom f) .fst ≡ f

    selected : ∀ x y h → isSelected x y (u x y h .fst)
    selected x y h = cong (λ g → u x y g .fst) (u x y h .snd)

  open Selection

  preservesLifts : (F G : SplitSpan A B) → SpanMap (F .fst) (G .fst) →
    Type (ℓ-max ℓ ℓ')
  preservesLifts F G m = ∀ x y f → isSelected F x y f →
    isSelected G (m .map ⟅ x ⟆) (m .map ⟅ y ⟆) (m .map .F-hom f)

  private
    module Pair {A B C : Category ℓ ℓ'}
                (F : SplitSpan A B) (G : SplitSpan B C) where
      private
        S : Span A B ℓ ℓ'
        S = F .fst
        T : Span B C ℓ ℓ'
        T = G .fst
        module P = PathPullback (S .right) (T .left)
        FG : SplitSpan A C
        FG = composeSpan S T , locallyLeftTotalCompose S T (F .snd) (G .snd)

      Components : ∀ x y → P.apex [ x , y ] → Type ℓ'
      Components x y h =
        isSelected F (P.π₁ ⟅ x ⟆) (P.π₁ ⟅ y ⟆) (h .fst .fst) ×
        isSelected G (P.π₂ ⟅ x ⟆) (P.π₂ ⟅ y ⟆) (h .fst .snd)

      decompose : ∀ x y h → isSelected FG x y h → Components x y h
      decompose x y h p = subst (Components x y) p
        (selected F _ _ (S .left .F-hom (h .fst .fst)) ,
         selected G _ _ (P.HomLifts.across₁ x y
           (F .snd _ _ (S .left .F-hom (h .fst .fst)) .fst)))

      combine : ∀ x y h → Components x y h → isSelected FG x y h
      combine x y h (p , q) = Σ≡Prop (P.isPropHomPath x y) (λ i → p i , r i)
        where
        r = cong (λ g → G .snd (P.π₂ ⟅ x ⟆) (P.π₂ ⟅ y ⟆) g .fst)
              (cong (P.HomLifts.across₁ x y) p ∙ fromPathP (h .snd)) ∙ q

  preservingLifts : HomProperty₂ {r = ℓ-max ℓ ℓ'} allMaps
  preservingLifts .HomProperty₂.over = preservesLifts
  preservingLifts .HomProperty₂.isPropOver F G m = isPropΠ4 λ _ _ _ _ →
    Category.isSetHom (G .fst .apex) _ _
  preservingLifts .HomProperty₂.id₂ᴰ F x y f p = p
  preservingLifts .HomProperty₂.verticalᴰ F G K {u} p q x y f s =
    q (u .map ⟅ x ⟆) (u .map ⟅ y ⟆) (u .map .F-hom f) (p x y f s)
  preservingLifts .HomProperty₂.horizontalᴰ F F' G G' {u} {v} p q x y f s =
    Pair.combine F' G' _ _ _
      (p _ _ _ (parts .fst) , q _ _ _ (parts .snd))
    where
    parts = Pair.decompose F G x y f s
  preservingLifts .HomProperty₂.unitorLᴰ {a} F =
    (λ x y f p → Pair.decompose E F x y f p .snd) ,
    (λ x y f p → Pair.combine E F _ _ _ (refl , p))
    where
    E = idSpan a , liftsDecoration .id₁ᴰ a
  preservingLifts .HomProperty₂.unitorRᴰ {b = b} F =
    (λ x y f p → Pair.decompose F E x y f p .fst) ,
    (λ x y f p → Pair.combine F E _ _ _ (p , refl))
    where
    E = idSpan b , liftsDecoration .id₁ᴰ b
  preservingLifts .HomProperty₂.associatorᴰ F G K =
    (λ x y f p i →
      let ((u , v) , q) , w = p i .fst
      in (u , (v , w) , p i .snd) , q) ,
    (λ x y f p i →
      let u , (v , w) , q = p i .fst
      in (((u , v) , p i .snd) , w) , q)

  SplitSpans : WildBicategory _ _ _
  SplitSpans = restrict allMaps preservingLifts
