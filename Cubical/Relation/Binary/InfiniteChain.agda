{-
  An infinite R-chain starting at x determines a productive family
  containing x. Conversely, a proof of productivity supplies a next
  step at each visit, so iteration constructs a chain in the family.
  This needs no choice axiom. The constructions need not be inverse,
  since one chain may visit only part of a branching family.

  Plain gives this result for a binary relation. Accumulate also
  lets membership depend on information carried along the chain.
  For example, in a category we can accumulate the composite of
  all arrows traversed so far, starting with the identity at x.
-}
module Cubical.Relation.Binary.InfiniteChain where

open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; iter)
open import Cubical.Data.Sigma

module _ {a b} {X : Type a} (R : X → X → Type b) (x : X) where
  record Chain : Type (ℓ-max a b) where
    no-eta-equality
    field
      state : ℕ → X
      initial : x ≡ state zero
      step : (n : ℕ) → R (state n) (state (suc n))

  -- At y we carry a value of A y. Each R-step updates that value.
  module Accumulate {c} (A : X → Type c) (unit : A x)
                    (add : ∀ {y z} → A y → R y z → A z) where
    Family = (y : X) → A y → Type (ℓ-max a c)

    -- Keep the chosen step and evidence of membership after the update.
    Productive : Family → Type (ℓ-max a (ℓ-max b c))
    Productive P = ∀ {y} (f : A y) → P y f →
      Σ[ z ∈ X ] Σ[ g ∈ R y z ] P z (add f g)

    module _ (t : Chain) where
      open Chain t
      prefix : (n : ℕ) → A (state n)
      prefix zero = subst A initial unit
      prefix (suc n) = add (prefix n) (step n)

      -- The index distinguishes repeated visits to the same pair.
      Occurs : Family
      Occurs y f = Σ[ n ∈ ℕ ] Path (Σ X A) (state n , prefix n) (y , f)

      starts : Occurs x unit
      starts = zero , sym (ΣPathP (initial , toPathP refl))

      extend : Productive Occurs
      extend f (n , p) = subst Extend p (state (suc n) , step n , suc n , refl)
        where
        Extend : Σ X A → Type _
        Extend (y , u) = Σ[ z ∈ X ] Σ[ g ∈ R y z ] Occurs z (add u g)

    module Unfold (P : Family) (root : P x unit) (next : Productive P) where
      private
        Visit = Σ[ y ∈ X ] Σ[ f ∈ A y ] P y f
        advance : Visit → Visit
        advance (y , f , p) = let z , g , q = next f p in z , add f g , q
        visit : ℕ → Visit
        visit n = iter n advance (x , unit , root)

      chain : Chain
      chain .Chain.state n = visit n .fst
      chain .Chain.initial = refl
      chain .Chain.step n = next (visit n .snd .fst) (visit n .snd .snd) .snd .fst

      private
        agrees : (n : ℕ) → prefix chain n ≡ visit n .snd .fst
        agrees zero = substRefl {B = A} unit
        agrees (suc n) = cong (λ f → add f (Chain.step chain n)) (agrees n)

      included : ∀ {y f} → Occurs chain y f → P y f
      included (n , p) = subst (λ a → P (a .fst) (a .snd))
        (cong (λ f → visit n .fst , f) (sym (agrees n)) ∙ p)
        (visit n .snd .snd)

-- With no information to accumulate, membership depends only on y.
module Plain {a b} {X : Type a} (R : X → X → Type b) (x : X) where
  private module A = Accumulate R x (λ _ → Unit) tt (λ _ _ → tt)

  Productive : (X → Type a) → Type (ℓ-max a b)
  Productive P = (y : X) → P y → Σ[ z ∈ X ] R y z × P z

  Sequence = Σ[ f ∈ (ℕ → X) ] (f zero ≡ x) × ((n : ℕ) → R (f n) (f (suc n)))
  Family = Σ[ P ∈ (X → Type a) ] P x × Productive P

  sequence→family : Sequence → Family
  sequence→family (f , e , s) =
    let c : Chain R x
        c = record { state = f ; initial = sym e ; step = s }
    in (λ y → A.Occurs c y tt) , A.starts c , λ y → A.extend c {y} tt

  module _ (F : Family) where
    private
      P = F .fst
      module U = A.Unfold (λ y _ → P y) (F .snd .fst) (λ {y} _ → F .snd .snd y)

    family→sequence : Sequence
    family→sequence = let open Chain U.chain in state , sym initial , step

    stays : (n : ℕ) → P (family→sequence .fst n)
    stays n = U.included {f = tt} (n , refl)
