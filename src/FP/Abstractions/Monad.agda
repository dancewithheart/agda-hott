{-# OPTIONS --without-K --exact-split --safe --no-unicode #-}

module FP.Abstractions.Monad where

open import TypeTheory.Universes using (Type; 𝑢; usuc; Universe)
open import HoTT.Identity-Types using (refl; _≡_)
open import TypeTheory.SimpleTypes using (id ; id')
open import FP.Abstractions.Applicative using (Applicative)
open import FP.Abstractions.Functor using (Functor)

record Monad (F : Type 𝑢 -> Type 𝑢)  : Type (usuc 𝑢) where
  field
    {{ applicative }} : Applicative F
    -- operations
    _>>=_  : forall {A B : Type 𝑢} -> F A -> (A -> F B) -> F B
  return = Applicative.pure applicative
  field
    -- laws
    return-flatmap : forall {A B : Type 𝑢} -- left identity
           -> (a : A)
           -> (f : A -> F B)
           -> return a >>= f ≡ f a
    flatmap-return : forall {A : Type 𝑢}  -- right identity
           -> (fa : F A)
           -> fa >>= return ≡ fa
    flatmap-compose : forall {A B C : Type 𝑢} -- associativity
           -> (f : A -> F B)
           -> (g : B -> F C)
           -> (fa : F A)
           -> fa >>= (\ x -> f x >>= g) ≡ (fa >>= f) >>= g
    -- laws coherence with Applicative
    ap-bind : forall {A B : Type 𝑢}
           -> (mf : F (A -> B))
           -> (ma : F A)
           -> Applicative._<*>_ applicative mf ma
              ≡
              mf >>= (\ f ->
                ma >>= (\ a ->
                  return (f a)))
  -- derived operations
  infixl 1 _>>=_ _>>_
  infixr 1 _=<<_
  infixr 1 _>=>_ _<=<_

  join : forall {A : Type 𝑢}
       -> F (F A)
       -> F A
  join mma = mma >>= id

  _=<<_ : forall {A B : Type 𝑢}
        -> (A -> F B) -> F A -> F B
  f =<< ma = ma >>= f

  _>>_ : forall {A B : Type 𝑢}
       -> F A -> F B -> F B
  ma >> mb = ma >>= (\ _ -> mb)

  _>=>_ : {A B C : Type 𝑢} -> (A -> F B) -> (B -> F C)
       -> (A -> F C)
  (f >=> g) a = f a >>= g

  _<=<_ : forall {A B C : Type 𝑢}
        -> (B -> F C) -> (A -> F B)
        -> A -> F C
  (g <=< f) a = f a >>= g

  apM : forall {A B : Type 𝑢}
      -> F (A -> B)
      -> F A -> F B
  apM mf ma =
    mf >>= (\ f ->
      ma >>= (\ a ->
        return (f a)))

  liftM : forall {A B : Type 𝑢}
        -> (A -> B)
        -> F A -> F B
  liftM f ma = ma >>= (\ a -> return (f a))

  liftM2 : forall {A B C : Type 𝑢}
         -> (A -> B -> C)
         -> F A -> F B -> F C
  liftM2 f ma mb =
    ma >>= (\ a ->
      mb >>= (\ b ->
        return (f a b)))

