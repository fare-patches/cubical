{-
  Categories, spans of functors and maps of spans. All categories here,
  including the apexes, have the same pair of levels so that identities
  and path pullbacks stay in the chosen hom-categories.
-}
module Cubical.Categories.Span.Bicategory where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Map
open import Cubical.Categories.Span.Inverse
open import Cubical.Categories.Span.Horizontal
import Cubical.Categories.Span.Coherence as Laws
open import Cubical.WildCat.Bicategory
open import Cubical.WildCat.Bicategory.Homotopy
open import Cubical.WildCat.Functor

open WildBicategory
open WildNatIso
open WildNatTrans

Spans : (ℓ ℓ' : Level) → WildBicategory _ _ _
Spans ℓ ℓ' .ob = Category ℓ ℓ'
Spans ℓ ℓ' .hom A B = SpanHomCat A B ℓ ℓ'
Spans ℓ ℓ' .id₁ = idSpan
Spans ℓ ℓ' .comp₁ A B C = composeSpanFunctor A B C ℓ ℓ' ℓ ℓ'
Spans ℓ ℓ' .unitorL A B .trans .N-ob S = SpanIso→SpanMap (composeSpanIdL S)
Spans ℓ ℓ' .unitorL A B .trans .N-hom = Laws.unitorLNatural
Spans ℓ ℓ' .unitorL A B .isIs S = SpanIso→isIso (composeSpanIdL S)
Spans ℓ ℓ' .unitorR A B .trans .N-ob S = SpanIso→SpanMap (composeSpanIdR S)
Spans ℓ ℓ' .unitorR A B .trans .N-hom = Laws.unitorRNatural
Spans ℓ ℓ' .unitorR A B .isIs S = SpanIso→isIso (composeSpanIdR S)
Spans ℓ ℓ' .associator A B C D .trans .N-ob (S , T , U) =
  SpanIso→SpanMap (composeSpanAssoc S T U)
Spans ℓ ℓ' .associator A B C D .trans .N-hom (f , g , h) =
  Laws.associatorNatural f g h
Spans ℓ ℓ' .associator A B C D .isIs (S , T , U) =
  SpanIso→isIso (composeSpanAssoc S T U)
Spans ℓ ℓ' .triangle A B C = Laws.triangle
Spans ℓ ℓ' .pentagon A B C D E = Laws.pentagon

-- Ordinary morphisms are spans modulo invertible maps of spans.
SpanCategory : (ℓ ℓ' : Level) → Category _ _
SpanCategory ℓ ℓ' = homotopyCategory (Spans ℓ ℓ')
