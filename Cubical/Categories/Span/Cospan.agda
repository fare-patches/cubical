{-
  Given spans A ← S → M and M ← T → C, relate their middle images
  by a cospan in M. For the inner legs F and G the new apex is
  the comma category (F × G ↓ Δ). An object chooses s, t and a
  cocone F s → z ← G t. A morphism is a pair of arrows in S and T
  together with a map of vertices making both squares commute.

  We keep the cocone as data. No pushouts in M are required.
  CospanAssoc proves associativity up to isomorphism of spans.
  PullbackToCospan compares ordinary span composition with this
  construction by a span map fully faithful on the apices.

  Daniel Cicala, Rewriting Structured Cospans: A Syntax for Open
  Systems (2019), proof of Theorem 8, uses the diagonal to present
  a category of structured cospans as a comma category.
-}
module Cubical.Categories.Span.Cospan where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels using
  (isSet×; isSetΣ; isSet→SquareP; isOfHLevelPathP'; isOfHLevelRetractFromIso)
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Categories.Isomorphism using (pathToIso-Comm; pathToIso-Square)
open import Cubical.Categories.Span.Map using (SpanMap; spanMap)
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

  -- Complete a span x ← a → b to a commuting square by choosing
  -- a cospan x → y ← b. The family Q restricts its right leg.
  -- We retain the chosen completion and impose no universal property.
  -- The same square describes a cell between the companions of the
  -- two horizontal arrows (Niefield, cited above).
  module _ {ℓQ} (Q : ∀ {u v} → Hom[ u , v ] → Type ℓQ) where
    Residual : ∀ {a x b} → Hom[ a , x ] → Hom[ a , b ] → Type (ℓ-max ℓM (ℓ-max ℓM' ℓQ))
    Residual {a} {x} {b} p f =
      Σ[ y ∈ ob ] Σ[ g ∈ Hom[ x , y ] ] Σ[ q ∈ Hom[ b , y ] ]
        Q q × (p ⋆ g ≡ f ⋆ q)

    residualId : (∀ {u} → Q (id {u})) → (f : Hom[ a , b ]) → Residual id f
    residualId ids f = _ , f , id , ids , ⋆IdL f ∙ sym (⋆IdR f)

    residualFromCells : (p : Hom[ a , x ]) (f : Hom[ a , b ]) →
      Iso (Σ[ y ∈ ob ] Σ[ g ∈ Hom[ x , y ] ] Σ[ q ∈ Hom[ b , y ] ]
             Q q × Cell (companion p) (companion q) f g)
          (Residual p f)
    residualFromCells p f = Σ-cong-iso-snd λ y → Σ-cong-iso-snd λ g →
      Σ-cong-iso-snd λ q → Σ-cong-iso-snd λ _ → companionCompanion p q f g

-- Compare the path pullback of F and G with (F × G ↓ Δ).
-- Send a path F s ≡ G t to the cospan F s → G t ← G t whose
-- left leg is transport of the identity and whose right leg is
-- the identity. A map of such cospans is determined by its feet.
-- Its remaining square says exactly that the two arrows agree
-- over the paths in the pullback. No univalence is required.
module PullbackToCospan {A : Category ℓA ℓA'} {M : Category ℓM ℓM'} {C : Category ℓC ℓC'}
                        (S : Span A M ℓS ℓS') (T : Span M C ℓT ℓT') where
  open Functor
  private
    module P = Category (composeSpan S T .apex)
    module K = Category (composeViaCospan S T .apex)
    module M = Category M
    open CospanMaps M
    open Category M using (_⋆_)
    F = S .right
    G = T .left
    at : ∀ {a b} → a ≡ b → M [ a , b ]
    at = pathToMorphism {C = M}

  point : P.ob → K.ob
  point ((s , t) , p) = ((s , t) , G ⟅ t ⟆) , companion (at p) .snd

  private
    square : (x y : P.ob) (f : (S .apex) [ x .fst .fst , y .fst .fst ])
      (g : (T .apex) [ x .fst .snd , y .fst .snd ]) →
      Iso (Cell (companion (at (x .snd))) (companion (at (y .snd)))
                (F .F-hom f) (G .F-hom g))
          (at (x .snd) ⋆ G .F-hom g ≡ F .F-hom f ⋆ at (y .snd))
    square x y f g = companionCompanion (at (x .snd)) (at (y .snd))
      (F .F-hom f) (G .F-hom g)

    send : ∀ {x y} → P.Hom[ x , y ] → K.Hom[ point x , point y ]
    send {x} {y} ((f , g) , h) = ((f , g) , c .fst) , c .snd
      where
      c = Iso.inv (square x y f g) (sym (pathToIso-Comm {C = M} (x .snd) (y .snd)
        (F .F-hom f) (G .F-hom g) h))

  -- The inverse on homs retains both arrows definitionally.
  restrictHom : ∀ {x y} → K.Hom[ point x , point y ] → P.Hom[ x , y ]
  restrictHom {x} {y} (((f , g) , m) , e) = (f , g) ,
    pathToIso-Square {C = M} (x .snd) (y .snd) (F .F-hom f)
      (G .F-hom g) (sym (Iso.fun (square x y f g) (m , e)))

  private
    -- The arrows at the feet determine the map of vertices.
    same : {x y : P.ob} {h k : K.Hom[ point x , point y ]} →
      h .fst .fst ≡ k .fst .fst → h ≡ k
    same {x} {y} {h} {k} p i =
      let c = isProp→PathP
            (λ j → isOfHLevelRetractFromIso 1 (square x y (p j .fst) (p j .snd))
              (M.isSetHom _ _))
            (h .fst .snd , h .snd) (k .fst .snd , k .snd) i
      in (p i , c .fst) , c .snd

  inclusion : Functor (composeSpan S T .apex) (composeViaCospan S T .apex)
  inclusion .F-ob = point
  inclusion .F-hom = send
  inclusion .F-id = same refl
  inclusion .F-seq f g = same refl

  fullyFaithful : isFullyFaithful inclusion
  fullyFaithful x y = isoToIsEquiv (iso send restrictHom (λ h → same refl)
    (λ h → Σ≡Prop (λ _ → isOfHLevelPathP' 1 M.isSetHom _ _) refl))

  -- Both outside projections are unchanged.
  includeSpan : SpanMap (composeSpan S T) (composeViaCospan S T)
  includeSpan = spanMap inclusion (Functor≡ (λ _ → refl) (λ _ → refl))
    (Functor≡ (λ _ → refl) (λ _ → refl))

  -- If M has a set of objects, the map on objects is an embedding.
  -- The object types of the two apices may have higher paths.
  pointEmbedding : isSet M.ob → isEmbedding point
  pointEmbedding setM x y = isoToIsEquiv (iso (cong point) back pointSection pointRetract)
    where
    back : point x ≡ point y → x ≡ y
    back e = Σ≡Prop (λ _ → setM _ _) (λ i → e i .fst .fst)

    -- Over fixed feet the type of cospans is a set, so the paths
    -- of vertices and legs over the same paths of feet agree.
    pointSection : ∀ e → cong point (back e) ≡ e
    pointSection e i j = ((e j .fst .fst , c i j .fst) , c i j .snd)
      where
      c = isSet→SquareP
        {A = λ _ k → Cospan (F ⟅ e k .fst .fst .fst ⟆) (G ⟅ e k .fst .fst .snd ⟆)}
        (λ _ _ → isSetΣ setM (λ _ → isSet× M.isSetHom M.isSetHom))
        (λ k → point (back e k) .fst .snd , point (back e k) .snd)
        (λ k → e k .fst .snd , e k .snd) refl refl

    pointRetract : ∀ e → back (cong point e) ≡ e
    pointRetract e i j = e j .fst , isSet→SquareP
      {A = λ _ k → F .F-ob (e k .fst .fst) ≡ G .F-ob (e k .fst .snd)}
      (λ _ _ → isProp→isSet (setM _ _))
      (λ k → back (cong point e) k .snd) (λ k → e k .snd) refl refl i j

-- The two cocones lie in M and N respectively. Neither
-- depends on the vertex of the other, so we can exchange the
-- order in which the iterated comma categories introduce them.
module CospanAssoc {ℓN ℓN' ℓU ℓU' : Level}
  {A : Category ℓA ℓA'} {M : Category ℓM ℓM'}
  {N : Category ℓN ℓN'} {C : Category ℓC ℓC'}
  (S : Span A M ℓS ℓS') (T : Span M N ℓT ℓT') (U : Span N C ℓU ℓU') where
  open Functor
  private
    lhs = composeViaCospan (composeViaCospan S T) U
    rhs = composeViaCospan S (composeViaCospan T U)

    -- Commutativity of both squares is an equality in a product of hom-sets.
    -- Once their sides agree, the evidence of commutation agrees too.
    square : {ℓ ℓ′ : Level} (D : Category ℓ ℓ′) → ∀ {a b c d}
      {f g : D [ a , b ] × D [ c , d ]} → isProp (f ≡ g)
    square D = isSet× (Category.isSetHom D) (Category.isSetHom D) _ _

  -- Keep the three apex objects and both cocones. On morphisms
  -- move each pair of commuting squares with its vertex map.
  regroup : Functor (lhs .apex) (rhs .apex)
  regroup .F-ob ((((((u , v) , m) , p) , l) , n) , q) =
    ((u , (((v , l) , n) , q)) , m) , p
  regroup .F-hom ((((((f , g) , i) , s) , h) , j) , t) =
    ((f , (((g , h) , j) , t)) , i) , s
  regroup .F-id = ΣPathP
    (ΣPathP (ΣPathP (refl , ΣPathP (refl , isProp→PathP (λ _ → square N) _ _)) , refl) ,
     isProp→PathP (λ _ → square M) _ _)
  regroup .F-seq _ _ = ΣPathP
    (ΣPathP (ΣPathP (refl , ΣPathP (refl , isProp→PathP (λ _ → square N) _ _)) , refl) ,
     isProp→PathP (λ _ → square M) _ _)

  -- Regroup the first two spans.
  undo : Functor (rhs .apex) (lhs .apex)
  undo .F-ob (((u , (((v , l) , n) , q)) , m) , p) =
    (((((u , v) , m) , p) , l) , n) , q
  undo .F-hom (((f , (((g , h) , j) , t)) , i) , s) =
    (((((f , g) , i) , s) , h) , j) , t
  undo .F-id = ΣPathP
    (ΣPathP (ΣPathP (ΣPathP (refl , isProp→PathP (λ _ → square M) _ _) , refl) , refl) ,
     isProp→PathP (λ _ → square N) _ _)
  undo .F-seq _ _ = ΣPathP
    (ΣPathP (ΣPathP (ΣPathP (refl , isProp→PathP (λ _ → square M) _ _) , refl) , refl) ,
     isProp→PathP (λ _ → square N) _ _)

  -- The inverse functors commute with both outer legs.
  assoc : SpanIso lhs rhs
  -- Repacking twice restores every field, including the squares.
  assoc = spanIso regroup undo
    (Functor≡ (λ _ → refl) (λ _ → refl))
    (Functor≡ (λ _ → refl) (λ _ → refl))
    (Functor≡ (λ _ → refl) (λ _ → refl))
    (Functor≡ (λ _ → refl) (λ _ → refl))
