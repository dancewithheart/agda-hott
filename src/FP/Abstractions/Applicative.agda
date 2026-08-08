{-# OPTIONS --without-K --exact-split --safe #-}

module FP.Abstractions.Applicative where

open import TypeTheory.Universes using (Type; 𝑢; usuc)
open import TypeTheory.SimpleTypes using (id)
open import HoTT.Identity-Types using (refl; _≡_)
open import FP.Types using (Id)
open import FP.Abstractions.Functor using (Functor)

record Applicative (F : Type 𝑢 -> Type 𝑢) : Type (usuc 𝑢) where
  field
    {{ functor }} : Functor F
    -- operations
    pure : forall {A : Type 𝑢} -> A -> F A
    _<*>_ : forall {A B : Type 𝑢} -> F (A -> B) -> F A -> F B
    -- laws
    identity : forall {A : Type 𝑢}
               -> (fa : F A)
               -> ((pure id) <*> fa) ≡ fa
    composition : forall {A B C : Type 𝑢}
               -> (fbc : F (B -> C))
               -> (fab : F (A -> B))
               -> (fa : F A)
               -> pure (\ f g x -> f (g x)) <*> fbc <*> fab <*> fa ≡ fbc <*> (fab <*> fa)
    homomorphism : forall {A B : Type 𝑢}
               -> (f : A -> B)
               -> (x : A)
               -> pure (f x) ≡ pure f <*> pure x
    interchange : forall {A B : Type 𝑢} (fab : F (A -> B))(a : A)
               -> fab <*> pure a ≡ pure (\ f -> f a) <*> fab
  -- compativility with functor
    fmap-pure-ap : forall {A B : Type 𝑢}
               -> (f : A -> B)
               -> (fa : F A)
               -> Functor.fmap functor f fa ≡ pure f <*> fa
  -- derived operations
  liftA : forall {A B : Type 𝑢}
        -> (A -> B) -> F A
        -> F B
  liftA f fa = pure f <*> fa

  liftA2 : forall {A B C : Type 𝑢}
        -> (A -> B -> C) -> F A -> F B -> F C
  liftA2 f fa fb =  (pure f) <*> fa <*> fb

  liftA3 : forall {A B C D : Type 𝑢}
         -> (A -> B -> C -> D)
         -> F A -> F B -> F C
         -> F D
  liftA3 f fa fb fc = pure f <*> fa <*> fb <*> fc

  _<*_ : forall {A B : Type 𝑢}
       -> F A -> F B -> F A
  fa <* fb = liftA2 (\ a _ -> a) fa fb

  _*>_ : forall {A B : Type 𝑢}
       -> F A -> F B -> F B
  fa *> fb = liftA2 (\ _ b -> b) fa fb

  -- preserves the effect order fa followed by fab
  _<**>_ : forall {A B : Type 𝑢}
         -> F A
         -> F (A -> B)
         -> F B
  fa <**> fab = liftA2 (\ a f -> f a) fa fab

  infixl 10 _<*>_ _<*_ _*>_ _<**>_
