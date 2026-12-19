{-
  An inverse on apexes gives an inverse of span maps, including the
  commuting paths. Construct a section twice to avoid assuming that
  the two apex inverse laws satisfy an additional triangle identity.
-}
module Cubical.Categories.Span.Inverse where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functor.Path
open import Cubical.Categories.Span.Base
open import Cubical.Categories.Span.Map
import Cubical.WildCat.Base as W

private
  variable
    ℓA ℓA' ℓB ℓB' ℓS ℓS' ℓT ℓT' : Level
    A : Category ℓA ℓA'
    B : Category ℓB ℓB'

open Span
open SpanMap
open Functor
open SpanIso using (forward; backward)

private
  cancel : ∀ {ℓ} {X : Type ℓ} {x y z : X} (p : x ≡ y) (q : x ≡ z) →
    Square (p ∙ sym p ∙ q) refl q refl
  cancel p q = subst (λ r → Square r refl q refl)
    (sym (compPathl-cancel p q))
    (λ i j → q (i ∨ j))

  module BackLeg {S : Span A B ℓS ℓS'} {T : Span A B ℓT ℓT'}
                 (f : SpanMap S T) (G : Functor (T .apex) (S .apex))
                 (s : f .map ∘F G ≡ 𝟙⟨ T .apex ⟩) where
    legPath : S .left ∘F G ≡ T .left
    legPath = Functor≡ {G = T .left ∘F (f .map ∘F G)}
      (λ x i → f .leg₁ (~ i) ⟅ G ⟅ x ⟆ ⟆)
      (λ h i → f .leg₁ (~ i) .F-hom (G .F-hom h)) ∙F
      Functor≡ (λ x i → T .left ⟅ s i ⟅ x ⟆ ⟆)
               (λ h i → T .left .F-hom (s i .F-hom h))

  module SpanMapSection {S : Span A B ℓS ℓS'} {T : Span A B ℓT ℓT'}
                 (f : SpanMap S T) (G : Functor (T .apex) (S .apex))
                 (s : f .map ∘F G ≡ 𝟙⟨ T .apex ⟩) where
    sectionMap : SpanMap T S
    sectionMap = spanMap G (BackLeg.legPath f G s)
                     (BackLeg.legPath (converseMap f) G s)

    law : sectionMap ⋆Map f ≡ idSpanMap T
    law = spanMapPath _ _ s
      (λ x → cancel (λ i → f .leg₁ i ⟅ G ⟅ x ⟆ ⟆)
                    (λ i → T .left ⟅ s i ⟅ x ⟆ ⟆))
      (λ x → cancel (λ i → f .leg₂ i ⟅ G ⟅ x ⟆ ⟆)
                    (λ i → T .right ⟅ s i ⟅ x ⟆ ⟆))

module Inverse {S : Span A B ℓS ℓS'} {T : Span A B ℓT ℓT'}
               (e : SpanIso S T) where
  open SpanMapSection (SpanIso→SpanMap e) (e .backward) (e .SpanIso.sec) public
    renaming (sectionMap to inverse; law to sec)

  -- Inverting the inverse gives back the original map, up to a path.
  -- Exported for callers who must lift ret over extra data (see Marked).
  open SpanMapSection inverse (e .forward) (e .SpanIso.ret) public
    renaming (sectionMap to doubleInverse; law to doubleInverseSec)

  ret : SpanIso→SpanMap e ⋆Map inverse ≡ idSpanMap S
  ret = cong (_⋆Map inverse) (sym sectionMapPath) ∙ doubleInverseSec
    where
    sectionMapPath : doubleInverse ≡ SpanIso→SpanMap e
    sectionMapPath = sym (⋆MapIdR doubleInverse) ∙
      cong (doubleInverse ⋆Map_) (sym sec) ∙
      sym (⋆MapAssoc doubleInverse inverse (SpanIso→SpanMap e)) ∙
      cong (_⋆Map SpanIso→SpanMap e) doubleInverseSec ∙
      ⋆MapIdL (SpanIso→SpanMap e)

open W.wildIsIso

SpanIso→isIso : ∀ {ℓ ℓ'} {A B : Category ℓ ℓ'} {S T : Span A B ℓ ℓ'}
  (e : SpanIso S T) → W.wildIsIso {C = SpanHomCat A B ℓ ℓ'}
    (SpanIso→SpanMap e)
SpanIso→isIso e .inv' = Inverse.inverse e
SpanIso→isIso e .sect = Inverse.sec e
SpanIso→isIso e .retr = Inverse.ret e
