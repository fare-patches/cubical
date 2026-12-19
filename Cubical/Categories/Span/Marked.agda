{-
  A family of marks on apex objects composes by pairing. Comparisons
  act on marks, including their higher paths. No choice of morphisms is
  required. A family with contractible marked fibers over the left
  leg presents a choice of representatives.

  A map of marks carries data, including paths between choices.
  Neither decorating 1-cells alone nor imposing a propositional
  condition on 2-cells captures these actions.
-}
module Cubical.Categories.Span.Marked where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.HLevels using (isPropRetract)
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functor.Modal
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Map
open import Cubical.Categories.Span.Horizontal
open import Cubical.Categories.Span.Inverse
import Cubical.Categories.Span.Coherence as Laws
open import Cubical.WildCat.Base
open import Cubical.WildCat.Properties
open import Cubical.WildCat.Bicategory
open import Cubical.WildCat.Functor

open WildCat
open wildIsIso
open WildBicategory
open WildNatIso
open WildNatTrans

module _ {ℓ ℓ'} where
  private variable
    A B C D : Category ℓ ℓ'

  record Marked (A B : Category ℓ ℓ') : Type (ℓ-suc (ℓ-max ℓ ℓ')) where
    no-eta-equality
    constructor marked
    field
      unmarked : Span A B ℓ ℓ'
      Mark : Category.ob (Span.apex unmarked) → Type ℓ

  open Marked

  idMarked : (A : Category ℓ ℓ') → Marked A A
  idMarked A = marked (idSpan A) (λ _ → Unit*)

  composeMarked : Marked A B → Marked B C → Marked A C
  composeMarked X Y .unmarked = composeSpan (X .unmarked) (Y .unmarked)
  composeMarked X Y .Mark ((x , y) , _) = X .Mark x × Y .Mark y

  MarkAction : (X Y : Marked A B) → SpanMap (X .unmarked) (Y .unmarked) → Type ℓ
  MarkAction X Y m = ∀ x → X .Mark x → Y .Mark (SpanMap.map m ⟅ x ⟆)

  MarkedMap : Marked A B → Marked A B → Type (ℓ-max ℓ ℓ')
  MarkedMap X Y = Σ[ m ∈ SpanMap (X .unmarked) (Y .unmarked) ] MarkAction X Y m

  private
    markedMapPath : {X Y : Marked A B} {f g : MarkedMap X Y}
      (p : f .fst ≡ g .fst) →
      PathP (λ i → MarkAction X Y (p i)) (f .snd) (g .snd) → f ≡ g
    markedMapPath p q i = p i , q i

  MarkedHomCat : (A B : Category ℓ ℓ') → WildCat _ _
  MarkedHomCat A B .ob = Marked A B
  MarkedHomCat A B .Hom[_,_] = MarkedMap
  MarkedHomCat A B .id = idSpanMap _ , (λ _ u → u)
  MarkedHomCat A B ._⋆_ (f , k) (g , l) =
    f ⋆Map g , (λ x u → l _ (k x u))
  MarkedHomCat A B .⋆IdL {X} {Y} f =
    markedMapPath {X = X} {Y} (⋆MapIdL (f .fst)) (λ _ → f .snd)
  MarkedHomCat A B .⋆IdR {X} {Y} f =
    markedMapPath {X = X} {Y} (⋆MapIdR (f .fst)) (λ _ → f .snd)
  MarkedHomCat A B .⋆Assoc {X} {_} {_} {Y} f g h = markedMapPath {X = X} {Y}
    (⋆MapAssoc (f .fst) (g .fst) (h .fst))
    (λ _ x u → h .snd _ (g .snd _ (f .snd x u)))

  horizontalMarked : {X X' : Marked A B} {Y Y' : Marked B C} →
    MarkedMap X X' → MarkedMap Y Y' →
      MarkedMap (composeMarked X Y) (composeMarked X' Y')
  horizontalMarked (f , k) (g , l) = horizontal f g ,
    (λ x u → k _ (u .fst) , l _ (u .snd))

  private
    invert : {X Y : Marked A B} (e : SpanIso (X .unmarked) (Y .unmarked))
      (p : MarkAction X Y (SpanIso→SpanMap e))
      (q : MarkAction Y X (Inverse.inverse e)) →
      PathP (λ i → MarkAction Y Y (Inverse.sec e i))
        (λ x u → p _ (q x u)) (λ _ u → u) →
      PathP (λ i → MarkAction X X (Inverse.doubleInverseSec e i))
        (λ x u → q _ (p x u)) (λ _ u → u) →
      wildIsIso {C = MarkedHomCat A B} {x = X} {y = Y} (SpanIso→SpanMap e , p)
    invert e p q s r .inv' = Inverse.inverse e , q
    invert {Y = Y} e p q s r .sect = markedMapPath {X = Y} {Y} (Inverse.sec e) s
    invert {A = A} {B} {X} {Y} e p q s r .retr =
      twoSections (MarkedHomCat A B) {X} {Y}
      (SpanIso→SpanMap e , p) (Inverse.inverse e , q)
        (Inverse.doubleInverse e , p)
      (markedMapPath {X = Y} {Y} (Inverse.sec e) s)
      (markedMapPath {X = X} {X} (Inverse.doubleInverseSec e) r)

  private
    dropL : (X : Marked A B) → MarkedMap (composeMarked (idMarked A) X) X
    dropL X = SpanIso→SpanMap (composeSpanIdL (X .unmarked)) ,
      (λ _ u → u .snd)

    dropR : (X : Marked A B) → MarkedMap (composeMarked X (idMarked B)) X
    dropR X = SpanIso→SpanMap (composeSpanIdR (X .unmarked)) ,
      (λ _ u → u .fst)

    regroup : (X : Marked A B) (Y : Marked B C) (Z : Marked C D) →
      MarkedMap (composeMarked (composeMarked X Y) Z)
        (composeMarked X (composeMarked Y Z))
    regroup X Y Z =
      SpanIso→SpanMap
        (composeSpanAssoc (X .unmarked) (Y .unmarked) (Z .unmarked)) ,
      (λ { _ ((u , v) , w) → u , v , w })

  MarkedSpans : WildBicategory (ℓ-suc (ℓ-max ℓ ℓ'))
    (ℓ-suc (ℓ-max ℓ ℓ')) (ℓ-max ℓ ℓ')
  MarkedSpans .ob = Category ℓ ℓ'
  MarkedSpans .hom = MarkedHomCat
  MarkedSpans .id₁ = idMarked
  MarkedSpans .comp₁ A B C .WildFunctor.F-ob (X , Y) = composeMarked X Y
  MarkedSpans .comp₁ A B C .WildFunctor.F-hom
    {X , Y} {U , V} (f , g) = horizontalMarked {X = X} {U} {Y} {V} f g
  MarkedSpans .comp₁ A B C .WildFunctor.F-id {X , Y} =
    markedMapPath {X = composeMarked X Y} {composeMarked X Y}
      (horizontalId (X .unmarked) (Y .unmarked)) (λ _ _ u → u)
  MarkedSpans .comp₁ A B C .WildFunctor.F-seq
    {X , Y} {_} {Z , W} (f , g) (h , k) =
    markedMapPath {X = composeMarked X Y} {composeMarked Z W}
      (interchange (f .fst) (g .fst) (h .fst) (k .fst))
      (λ _ x u → h .snd _ (f .snd _ (u .fst)) ,
                 k .snd _ (g .snd _ (u .snd)))
  MarkedSpans .unitorL A B .trans .N-ob = dropL
  MarkedSpans .unitorL A B .trans .N-hom {X} {Y} f =
    markedMapPath {X = composeMarked (idMarked A) X} {Y}
      (Laws.unitorLNatural (f .fst))
      (λ _ _ u → f .snd _ (u .snd))
  MarkedSpans .unitorL A B .isIs X =
    invert {X = composeMarked (idMarked A) X} {X}
      (composeSpanIdL (X .unmarked)) (dropL X .snd)
      (λ _ u → tt* , u)
      (λ _ _ u → u) (λ _ _ u → u)
  MarkedSpans .unitorR A B .trans .N-ob = dropR
  MarkedSpans .unitorR A B .trans .N-hom {X} {Y} f =
    markedMapPath {X = composeMarked X (idMarked B)} {Y}
      (Laws.unitorRNatural (f .fst))
      (λ _ _ u → f .snd _ (u .fst))
  MarkedSpans .unitorR A B .isIs X =
    invert {X = composeMarked X (idMarked B)} {X}
      (composeSpanIdR (X .unmarked)) (dropR X .snd)
      (λ _ u → u , tt*)
      (λ _ _ u → u) (λ _ _ u → u)
  MarkedSpans .associator A B C D .trans .N-ob (X , Y , Z) = regroup X Y Z
  MarkedSpans .associator A B C D .trans .N-hom
    {X , Y , Z} {U , V , W} (f , g , h) =
    markedMapPath {X = composeMarked (composeMarked X Y) Z}
      {composeMarked U (composeMarked V W)}
      (Laws.associatorNatural (f .fst) (g .fst) (h .fst))
      (λ _ _ u → f .snd _ (u .fst .fst) ,
                 g .snd _ (u .fst .snd) , h .snd _ (u .snd))
  MarkedSpans .associator A B C D .isIs (X , Y , Z) =
    invert {X = composeMarked (composeMarked X Y) Z}
      {composeMarked X (composeMarked Y Z)}
      (composeSpanAssoc (X .unmarked) (Y .unmarked) (Z .unmarked))
      (regroup X Y Z .snd)
      ((λ { _ (u , v , w) → (u , v) , w }))
      (λ _ _ u → u) (λ _ _ u → u)
  MarkedSpans .triangle A B C X Y =
    markedMapPath {X = composeMarked (composeMarked X (idMarked B)) Y}
      {composeMarked X Y}
      (Laws.triangle (X .unmarked) (Y .unmarked))
      (λ _ _ u → u .fst .fst , u .snd)
  MarkedSpans .pentagon A B C D E X Y Z W =
    markedMapPath {X = composeMarked (composeMarked (composeMarked X Y) Z) W}
      {composeMarked X (composeMarked Y (composeMarked Z W))}
      (Laws.pentagon (X .unmarked) (Y .unmarked) (Z .unmarked) (W .unmarked))
      (λ { _ _ (((u , v) , w) , z) → u , v , w , z })

  open Span
  open Functor

  isUnique : Marked A B → Type ℓ
  isUnique {A = A} X = (a : Category.ob A) → isProp
    (Σ[ x ∈ Category.ob (X .unmarked .apex) ] X .Mark x ×
      (X .unmarked .left ⟅ x ⟆ ≡ a))

  uniqueId : (A : Category ℓ ℓ') → isUnique (idMarked A)
  uniqueId A a (x , _ , p) (y , _ , q) i =
    let z = isPropSingl (x , sym p) (y , sym q) i
    in z .fst , tt* , sym (z .snd)

  uniqueCompose : (X : Marked A B) (Y : Marked B C) →
    isUnique X → isUnique Y → isUnique (composeMarked X Y)
  uniqueCompose X Y m n a
    (((x , y) , p) , (u , v) , r) (((x' , y') , q) , (u' , v') , r') i =
    let l = m a (x , u , r) (x' , u' , r')
        k = isProp→PathP (λ j → n (X .unmarked .right ⟅ l j .fst ⟆))
              (y , v , sym p) (y' , v' , sym q)
    in ((l i .fst , k i .fst) , sym (k i .snd .snd)) ,
       (l i .snd .fst , k i .snd .fst) , l i .snd .snd

  module _ (S : Span A B ℓ ℓ') (s : SplitSurjectiveOb (S .left)) where
    graphMarked : Marked A B
    graphMarked = marked S (fiber (λ a → s a .fst))

    uniqueGraph : isUnique graphMarked
    uniqueGraph a = isPropRetract out back backOut
      (subst (λ K → isProp (fiber K a))
        (sym (funExt (λ b → s b .snd)))
        (λ { (x , p) (y , q) i →
          let z = isPropSingl (x , sym p) (y , sym q) i
          in z .fst , sym (z .snd) }))
      where
      P = λ x → S .left ⟅ x ⟆ ≡ a
      X = Σ[ x ∈ Category.ob (S .apex) ] graphMarked .Mark x × P x
      Y = fiber (λ b → S .left ⟅ s b .fst ⟆) a
      out : X → Y
      out (x , (b , p) , q) = b , subst P (sym p) q
      back : Y → X
      back (b , q) = s b .fst , (b , refl) , q
      backOut : ∀ w → back (out w) ≡ w
      backOut (x , (b , p) , q) i =
        p i , (b , λ j → p (i ∧ j)) , subst-filler P (sym p) q (~ i)
