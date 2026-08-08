{-# OPTIONS --without-K --exact-split --safe --no-unicode #-}

module FP.Id.Instances where

open import TypeTheory.Universes using (Type; 𝑢)
open import TypeTheory.SimpleTypes using (id)
open import HoTT.Identity-Types using (refl)
open import FP.Abstractions.Functor using (Functor)
open import FP.Abstractions.Applicative using (Applicative)
open import FP.Abstractions.Monad using (Monad)
open import FP.Types using (Id)

instance
  FunctorId : Functor {𝑢} Id
  FunctorId = record
    { fmap = id
    ; fmap-id = refl
    ; fmap-compose = \ f g fa -> refl (g (f fa))
    }

  ApplicativeId : Applicative {𝑢} Id
  ApplicativeId = record
    { pure         = id
    ; _<*>_        = id
    ; identity     = refl
    ; composition  = \ fbc fab fa -> refl (fbc (fab fa))
    ; homomorphism = \ f x -> refl (f x)
    ; interchange  = \ fab a -> refl (fab a)
    ; fmap-pure-ap = \ f fa -> refl (Functor.fmap FunctorId f fa)
    }

  MonadId : Monad {𝑢} Id
  MonadId = record
    { _>>=_           = \ fa f -> f fa
    ; return-flatmap  = \ a f -> refl (f (Applicative.pure ApplicativeId a)) 
    ; flatmap-return  = \ fa -> refl (Applicative.pure ApplicativeId fa)
    ; flatmap-compose = \ f g fa -> refl (g (f fa))
    ; ap-bind         = \ mf ma -> refl ((ApplicativeId Applicative.<*> mf) ma)
    }
