{-
  A propositional condition on 2-cells, for example preservation of
  data attached to 1-cells by Decorated.decorated. The two compositions
  and both directions of the structural isomorphisms must satisfy it.
  Since the condition is a proposition, every equation lifts uniquely
  over its base path.
-}
module Cubical.WildCat.Bicategory.HomProperty₂ where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.WildCat.Base
open import Cubical.WildCat.Functor
open import Cubical.WildCat.Bicategory

open WildCat renaming (ob to ob₁)
open WildFunctor
open WildNatTrans
open WildNatIso
open wildIsIso

module _ {o h m r} (B : WildBicategory o h m) where
  open WildBicategory B

  record HomProperty₂ : Type (ℓ-max (ℓ-max o h) (ℓ-max m (ℓ-suc r))) where
    no-eta-equality
    field
      over : {a b : ob} (f g : hom a b .ob₁) → hom a b [ f , g ] → Type r
      isPropOver : ∀ {a b} (f g : hom a b .ob₁) u → isProp (over f g u)
      id₂ᴰ : ∀ {a b} (f : hom a b .ob₁) → over f f (hom a b .id)
      verticalᴰ : ∀ {a b} (f g k : hom a b .ob₁) {u v} →
        over f g u → over g k v → over f k (u ⋆⟨ hom a b ⟩ v)
      horizontalᴰ : ∀ {a b c} (f f' : hom a b .ob₁) (g g' : hom b c .ob₁)
        {u v} → over f f' u → over g g' v →
        over (comp₁ a b c $ (f , g)) (comp₁ a b c $ (f' , g'))
             (comp₁ a b c $→ (u , v))

    BothDirections : ∀ {a b} {f g : hom a b .ob₁} {u : hom a b [ f , g ]} →
      wildIsIso {C = hom a b} u → Type r
    BothDirections {f = f} {g} {u} i = over f g u × over g f (i .inv')

    field
      unitorLᴰ : ∀ {a b} (f : hom a b .ob₁) →
        BothDirections (unitorL a b .isIs f)
      unitorRᴰ : ∀ {a b} (f : hom a b .ob₁) →
        BothDirections (unitorR a b .isIs f)
      associatorᴰ : ∀ {a b c d} (f : hom a b .ob₁) (g : hom b c .ob₁)
              (k : hom c d .ob₁) →
        BothDirections (associator a b c d .isIs (f , g , k))

  module _ (R : HomProperty₂) where
    open HomProperty₂ R
    private
      H : ob → ob → WildCat h (ℓ-max m r)
      H a b .ob₁ = hom a b .ob₁
      H a b .Hom[_,_] f g = Σ _ (over f g)
      H a b .id = hom a b .id , id₂ᴰ _
      H a b ._⋆_ (u , p) (v , q) =
        u ⋆⟨ hom a b ⟩ v , verticalᴰ _ _ _ p q
      H a b .⋆IdL u = Σ≡Prop (isPropOver _ _) (hom a b .⋆IdL (u .fst))
      H a b .⋆IdR u = Σ≡Prop (isPropOver _ _) (hom a b .⋆IdR (u .fst))
      H a b .⋆Assoc u v w = Σ≡Prop (isPropOver _ _)
        (hom a b .⋆Assoc (u .fst) (v .fst) (w .fst))

      liftIso : ∀ {a b} {f g : hom a b .ob₁} {u : hom a b [ f , g ]}
        (i : wildIsIso {C = hom a b} u) (p : BothDirections i) →
        wildIsIso {C = H a b} (u , p .fst)
      liftIso i p .inv' = i .inv' , p .snd
      liftIso i p .sect = Σ≡Prop (isPropOver _ _) (i .sect)
      liftIso i p .retr = Σ≡Prop (isPropOver _ _) (i .retr)

    restrict : WildBicategory o h (ℓ-max m r)
    restrict .WildBicategory.ob = ob
    restrict .WildBicategory.hom = H
    restrict .WildBicategory.id₁ = id₁
    restrict .WildBicategory.comp₁ a b c .F-ob = comp₁ a b c .F-ob
    restrict .WildBicategory.comp₁ a b c .F-hom ((u , p) , (v , q)) =
      comp₁ a b c $→ (u , v) , horizontalᴰ _ _ _ _ p q
    restrict .WildBicategory.comp₁ a b c .F-id =
      Σ≡Prop (isPropOver _ _) (comp₁ a b c .F-id)
    restrict .WildBicategory.comp₁ a b c .F-seq (u , v) (w , z) =
      Σ≡Prop (isPropOver _ _) (comp₁ a b c .F-seq
        (u .fst , v .fst) (w .fst , z .fst))
    restrict .WildBicategory.unitorL a b .trans .N-ob f =
      unitorL a b .trans .N-ob f , unitorLᴰ f .fst
    restrict .WildBicategory.unitorL a b .trans .N-hom u =
      Σ≡Prop (isPropOver _ _) (unitorL a b .trans .N-hom (u .fst))
    restrict .WildBicategory.unitorL a b .isIs f =
      liftIso (unitorL a b .isIs f) (unitorLᴰ f)
    restrict .WildBicategory.unitorR a b .trans .N-ob f =
      unitorR a b .trans .N-ob f , unitorRᴰ f .fst
    restrict .WildBicategory.unitorR a b .trans .N-hom u =
      Σ≡Prop (isPropOver _ _) (unitorR a b .trans .N-hom (u .fst))
    restrict .WildBicategory.unitorR a b .isIs f =
      liftIso (unitorR a b .isIs f) (unitorRᴰ f)
    restrict .WildBicategory.associator a b c d .trans .N-ob (f , g , k) =
      α a b c d f g k , associatorᴰ f g k .fst
    restrict .WildBicategory.associator a b c d .trans .N-hom (u , v , w) =
      Σ≡Prop (isPropOver _ _) (associator a b c d .trans .N-hom
        (u .fst , v .fst , w .fst))
    restrict .WildBicategory.associator a b c d .isIs (f , g , k) =
      liftIso (associator a b c d .isIs (f , g , k)) (associatorᴰ f g k)
    restrict .WildBicategory.triangle a b c f g =
      Σ≡Prop (isPropOver _ _) (triangle a b c f g)
    restrict .WildBicategory.pentagon a b c d e f g k l =
      Σ≡Prop (isPropOver _ _) (pentagon a b c d e f g k l)
