{-# OPTIONS --without-K --exact-split --safe #-}

module FP.Maybe.Instances where

open import TypeTheory.Universes using (Type; 𝑢)
open import FP.Maybe using (
  Maybe;
  map-Maybe; maybe-map-id; maybe-map-compose;
  Just;
  flatMap-Maybe;
  maybe-flatMap-just-f; maybe-flatMap-f-just; maybe-flatMap-compose;
  ap-Maybe;
  maybe-ap-id; maybe-ap-compose; maybe-ap-homo; maybe-ap-interchange;
  maybe-map-ap; maybe-ap-bind)
open import FP.Abstractions.Functor using (Functor)
open import FP.Abstractions.Applicative using (Applicative)
open import FP.Abstractions.Monad using (Monad)

instance
  FunctorMaybe : Functor {𝑢} Maybe
  FunctorMaybe = record
    { fmap         = map-Maybe
    ; fmap-id      = maybe-map-id
    ; fmap-compose = maybe-map-compose
    }

  ApplicativeMaybe : Applicative {𝑢} Maybe
  ApplicativeMaybe = record
    { pure         = Just
    ; _<*>_        = ap-Maybe  
    ; identity     = maybe-ap-id   
    ; composition  = maybe-ap-compose 
    ; homomorphism = maybe-ap-homo  
    ; interchange  = maybe-ap-interchange
    ; fmap-pure-ap = maybe-map-ap
    }

  MonadMaybe : Monad {𝑢} Maybe
  MonadMaybe = record
    { _>>=_ = flatMap-Maybe
    ; return-flatmap  = maybe-flatMap-just-f
    ; flatmap-return  = maybe-flatMap-f-just
    ; flatmap-compose = maybe-flatMap-compose
    ; ap-bind         = maybe-ap-bind
    }
