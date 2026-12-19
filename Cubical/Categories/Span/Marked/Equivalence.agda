{-
  isUnique gives at most one marked representative over each state.
  A choice also supplies one. An action on marks then amounts to a
  path in each fiber of the target left leg, including the path of
  meanings. No truncation of the object types is required.
-}
module Cubical.Categories.Span.Marked.Equivalence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functor.Modal
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Map
open import Cubical.Categories.Span.Marked

open Span
open SpanMap
open Functor
open Marked

module _ {ℓ ℓ'} {A B : Category ℓ ℓ'} where
  record Choice (X : Marked A B) : Type ℓ where
    no-eta-equality
    constructor choice
    field
      rep : SplitSurjectiveOb (X .unmarked .left)
      pick : ∀ a → X .Mark (rep a .fst)
      unique : isUnique X

  open Choice

  private
    module Evaluation {X : Marked A B} (s : Choice X)
      (D : Category.ob (X .unmarked .apex) → Type ℓ) where
      L = X .unmarked .left
      Values = (a : Category.ob A) → D (s .rep a .fst)
      Maps = (x : Category.ob (X .unmarked .apex)) → X .Mark x → D x

      at : Maps → Values
      at k a = k _ (s .pick a)

      route = λ (x : Category.ob (X .unmarked .apex)) (u : X .Mark x)
        (a : Category.ob A) (p : L ⟅ x ⟆ ≡ a) →
        s .unique a (s .rep a .fst , s .pick a , s .rep a .snd)
          (x , u , p)

      along : Values → ∀ x → X .Mark x → singl (L ⟅ x ⟆) → D x
      along z x u (a , p) =
        transport (λ i → D (route x u a p i .fst)) (z a)

      extend : Values → Maps
      extend z x u = along z x u (_ , refl)

      extendAt : ∀ k → extend (at k) ≡ k
      extendAt k = funExt λ x → funExt λ u →
        let r = route x u _ refl
        in fromPathP {A = λ i → D (r i .fst)} (λ i → k _ (r i .snd .fst))

      atExtend : ∀ z → at (extend z) ≡ z
      atExtend z = funExt λ a →
        let x = s .rep a .fst
            u = s .pick a
            h = s .rep a .snd
            loop = isProp→isSet (s .unique a) _ _ (route x u a h) refl
        in cong (along z x u) (isPropSingl (_ , refl) (a , h)) ∙
           (λ i → transport (λ j → D (loop i j .fst)) (z a)) ∙
           transportRefl (z a)

  module _ {X Y : Marked A B} (s : Choice X) (t : Choice Y) where
    module _ (m : SpanMap (X .unmarked) (Y .unmarked)) where
      private
        open Evaluation s (λ x → Y .Mark (m .map ⟅ x ⟆))
        image = λ (a : Category.ob A) → m .map ⟅ s .rep a .fst ⟆
        law = λ (a : Category.ob A) →
          (λ i → m .leg₁ i ⟅ s .rep a .fst ⟆) ∙ s .rep a .snd

      PreservesChoice : Type ℓ
      PreservesChoice = (a : Category.ob A) →
        (image a , law a) ≡ t .rep a

      private
        end : (a : Category.ob A) → Σ[ y ∈ Category.ob (Y .unmarked .apex) ]
          Y .Mark y × (Y .unmarked .left ⟅ y ⟆ ≡ a)
        end = λ (a : Category.ob A) →
          t .rep a .fst , t .pick a , t .rep a .snd
        path = λ (k : Maps) (a : Category.ob A) →
          t .unique a (image a , at k a , law a) (end a)

        read : Maps → PreservesChoice
        read k a i = path k a i .fst , path k a i .snd .snd

        value : PreservesChoice → Values
        value p a = transport (λ i → Y .Mark (p a (~ i) .fst)) (t .pick a)

        write : PreservesChoice → Maps
        write p = extend (value p)

        writeRead : ∀ k → write (read k) ≡ k
        writeRead k = cong extend (funExt λ a →
          fromPathP {A = λ i → Y .Mark (path k a (~ i) .fst)}
            (λ i → path k a (~ i) .snd .fst)) ∙ extendAt k

        readWrite : ∀ p → read (write p) ≡ p
        readWrite p i a j = sq .fst , sq .snd .snd
          where
          sq = isProp→SquareP (λ _ _ → t .unique a)
            (λ r → image a , atExtend (value p) r a , law a)
            (λ _ → end a)
            (path (write p) a)
            (λ r → p a r .fst ,
              transport-filler (λ v → Y .Mark (p a (~ v) .fst))
                (t .pick a) (~ r) , p a r .snd) i j

      actionEquiv : MarkAction X Y m ≃ PreservesChoice
      actionEquiv = isoToEquiv (iso read write readWrite writeRead)

    markedMapEquiv : MarkedMap X Y ≃
      (Σ[ m ∈ SpanMap (X .unmarked) (Y .unmarked) ] PreservesChoice m)
    markedMapEquiv = Σ-cong-equiv-snd actionEquiv
