{-
  Given spans A ← S → M and M ← T → C, relate their middle images
  by a cospan in M. For the inner legs F and G the new apex is
  the comma category (F × G ↓ Δ). An object chooses s, t and a
  cocone F s → z ← G t. A morphism is a pair of arrows in S and T
  together with a map of vertices making both squares commute.

  We keep the cocone as data. No pushouts in M are required and
  no associativity of this operation on spans is assumed.

  Daniel Cicala, Rewriting Structured Cospans: A Syntax for Open
  Systems (2019), proof of Theorem 8, uses the diagonal to present
  a category of structured cospans as a comma category.
-}
module Cubical.Categories.Span.Cospan where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Instances.Comma using (module Comma)
open import Cubical.Categories.Span.Base

private
  variable
    ℓA ℓA' ℓM ℓM' ℓC ℓC' ℓS ℓS' ℓT ℓT' : Level

open Span

composeViaCospan : {A : Category ℓA ℓA'} {M : Category ℓM ℓM'} {C : Category ℓC ℓC'}
  → Span A M ℓS ℓS' → Span M C ℓT ℓT'
  → Span A C (ℓ-max (ℓ-max ℓS ℓT) (ℓ-max ℓM ℓM'))
             (ℓ-max (ℓ-max ℓS' ℓT') ℓM')
composeViaCospan {M = M} S T = span K.apex
  (S .left ∘F (Fst (S .apex) (T .apex) ∘F K.π₁))
  (T .right ∘F (Snd (S .apex) (T .apex) ∘F K.π₁))
  where
  module K = Comma (S .right ×F T .left) (Δ M)

-- Susan Niefield, Span, Cospan, and Other Double Categories (2012),
-- §3. The companion and conjoint of an arrow place an identity on
-- the right and left respectively. For fixed maps of the feet, an
-- identity leg in the source determines the map of vertices uniquely.
module CospanMaps (M : Category ℓM ℓM') where
  open Category M
  private variable
    a b x y z w : ob

  Cospan : ob → ob → Type (ℓ-max ℓM ℓM')
  Cospan a x = Σ[ z ∈ ob ] Hom[ a , z ] × Hom[ x , z ]

  companion : Hom[ a , x ] → Cospan a x
  companion d = _ , d , id

  conjoint : Hom[ x , a ] → Cospan a x
  conjoint u = _ , id , u

  -- This is definitionally the remaining data of a comma morphism
  -- once its two outer arrows have images p and q.
  Cell : Cospan a x → Cospan b y → Hom[ a , b ] → Hom[ x , y ] → Type ℓM'
  Cell (z , l , r) (w , l′ , r′) p q =
    Σ[ m ∈ Hom[ z , w ] ] Path (Hom[ _ , w ] × Hom[ _ , w ]) (l ⋆ m , r ⋆ m) (p ⋆ l′ , q ⋆ r′)

  private
    fromCompanion : (d : Hom[ a , x ]) (l : Hom[ b , w ]) (r : Hom[ y , w ])
      (p : Hom[ a , b ]) (q : Hom[ x , y ]) →
      Iso (Cell (companion d) (w , l , r) p q) (d ⋆ (q ⋆ r) ≡ p ⋆ l)
    fromCompanion d l r p q = iso
      (λ { (m , e) → cong (d ⋆_) (sym (forced m e)) ∙ cong fst e })
      (λ h → q ⋆ r , ≡-× h (⋆IdL _))
      (λ _ → isSetHom _ _ _ _)
      (λ { (m , e) → Σ≡Prop (λ _ → isSet× isSetHom isSetHom _ _) (sym (forced m e)) })
      where
      forced : ∀ m → Path (Hom[ _ , _ ] × Hom[ _ , _ ]) (d ⋆ m , id ⋆ m) (p ⋆ l , q ⋆ r) → m ≡ q ⋆ r
      forced m e = sym (⋆IdL m) ∙ cong snd e

    -- Interchanging the feet trades a conjoint for a companion.
    flipCell : (u : Hom[ x , a ]) (l : Hom[ b , w ]) (r : Hom[ y , w ])
      (p : Hom[ a , b ]) (q : Hom[ x , y ]) →
      Iso (Cell (conjoint u) (w , l , r) p q) (Cell (companion u) (w , r , l) q p)
    flipCell u l r p q = iso
      (λ { (m , e) → m , λ i → snd (e i) , fst (e i) })
      (λ { (m , e) → m , λ i → snd (e i) , fst (e i) })
      (λ _ → refl) (λ _ → refl)

    adjust : {f g h k : Hom[ a , b ]} → f ≡ h → g ≡ k → Iso (f ≡ g) (h ≡ k)
    adjust s t = iso (λ e → sym s ∙ e ∙ t) (λ e → s ∙ e ∙ sym t)
      (λ _ → isSetHom _ _ _ _) (λ _ → isSetHom _ _ _ _)

  -- With an identity in the target too, the remaining equation is
  -- either a commuting square or a factorization through three arrows.
  companionCompanion : (d : Hom[ a , x ]) (e : Hom[ b , y ])
    (p : Hom[ a , b ]) (q : Hom[ x , y ]) →
    Iso (Cell (companion d) (companion e) p q) (d ⋆ q ≡ p ⋆ e)
  companionCompanion d e p q = compIso (fromCompanion d e id p q)
    (adjust (cong (d ⋆_) (⋆IdR q)) refl)

  companionConjoint : (d : Hom[ a , x ]) (v : Hom[ y , b ])
    (p : Hom[ a , b ]) (q : Hom[ x , y ]) →
    Iso (Cell (companion d) (conjoint v) p q) ((d ⋆ q) ⋆ v ≡ p)
  companionConjoint d v p q = compIso (fromCompanion d id v p q)
    (adjust (sym (⋆Assoc d q v)) (⋆IdR p))

  conjointCompanion : (u : Hom[ x , a ]) (e : Hom[ b , y ])
    (p : Hom[ a , b ]) (q : Hom[ x , y ]) →
    Iso (Cell (conjoint u) (companion e) p q) ((u ⋆ p) ⋆ e ≡ q)
  conjointCompanion u e p q = compIso (flipCell u e id p q) (companionConjoint u e q p)

  conjointConjoint : (u : Hom[ x , a ]) (v : Hom[ y , b ])
    (p : Hom[ a , b ]) (q : Hom[ x , y ]) →
    Iso (Cell (conjoint u) (conjoint v) p q) (u ⋆ p ≡ q ⋆ v)
  conjointConjoint u v p q = compIso (flipCell u id v p q) (companionCompanion u v q p)
