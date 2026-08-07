{-# OPTIONS --without-K --exact-split --safe --no-unicode #-}

module FP.Maybe where

open import TypeTheory.Universes using (Type; 𝑢)
open import TypeTheory.SimpleTypes using (id; _compose_)
open import HoTT.Identity-Types using (_≡_; refl)

data Maybe (A : Type 𝑢) : Type 𝑢 where
  Just : (x : A) -> Maybe A
  None :            Maybe A

-- operations

map-Maybe : {A B : Type 𝑢} -> (A -> B) -> Maybe A -> Maybe B
map-Maybe f (Just a) = Just (f a)
map-Maybe f None     = None

flatMap-Maybe : {A B : Type 𝑢} -> Maybe A -> (A -> Maybe B) -> Maybe B
flatMap-Maybe (Just a) f = f a
flatMap-Maybe None     f = None

ap-Maybe : {A B : Type 𝑢} -> Maybe (A -> B) -> Maybe A -> Maybe B
ap-Maybe (Just f) fa = map-Maybe f fa
ap-Maybe None fa     = None

-- propos of map

maybe-map-id : {A : Type 𝑢} (fa : Maybe A)
            -> map-Maybe id fa ≡ fa
maybe-map-id (Just a) = refl (Just a)
maybe-map-id None     = refl None

maybe-map-compose : {A B C : Type 𝑢}
                 -> (f : A -> B)
                 -> (g : B -> C)
                 -> (fa : Maybe A)
                 -> map-Maybe (g compose f) fa ≡ map-Maybe g (map-Maybe f fa)
maybe-map-compose f g (Just a) = refl (Just (g (f a)))
maybe-map-compose f g None     = refl None

-- propos of flatMap

maybe-flatMap-just-f : {A B : Type 𝑢} (a : A) (f : A -> Maybe B)
            -> flatMap-Maybe (Just a) f ≡ f a
maybe-flatMap-just-f a fab = refl (fab a)

maybe-flatMap-f-just : {A : Type 𝑢} (fa : Maybe A) -> flatMap-Maybe fa Just ≡ fa
maybe-flatMap-f-just (Just a) = refl (Just a)
maybe-flatMap-f-just None     = refl None

maybe-flatMap-compose : {A B C : Type 𝑢}
  -> (f : A -> Maybe B)
  -> (g : B -> Maybe C)
  -> (fa : Maybe A)
  -> flatMap-Maybe fa (\ x -> flatMap-Maybe (f x) g) ≡ flatMap-Maybe (flatMap-Maybe fa f) g
maybe-flatMap-compose f g (Just a) = refl (flatMap-Maybe (f a) g)
maybe-flatMap-compose f g None = refl None

-- props of ap

maybe-ap-id : {A : Type 𝑢} -> forall (fa : Maybe A) ->
  ap-Maybe (Just id) fa ≡ fa
maybe-ap-id (Just a) = refl (Just a)
maybe-ap-id None     = refl None

maybe-ap-compose : forall {A B C : Type 𝑢} (fbc : Maybe (B -> C)) (fab : Maybe (A -> B)) (fa : Maybe A) ->
    ap-Maybe (ap-Maybe (ap-Maybe (Just (\ f g x -> f (g x))) fbc) fab) fa
    ≡
    ap-Maybe fbc (ap-Maybe fab fa)
maybe-ap-compose None fab fa = refl None
maybe-ap-compose (Just f) None fa = refl None
maybe-ap-compose (Just f) (Just g) None = refl None
maybe-ap-compose (Just f) (Just g) (Just a) = refl (Just (f (g a)))

maybe-ap-homo : forall {A B : Type 𝑢} (f : A -> B) (x : A) ->
  Just (f x) ≡ ap-Maybe (Just f) (Just x)
maybe-ap-homo f x = refl (Just (f x))

maybe-ap-interchange : forall {A B : Type 𝑢} (fab : Maybe (A -> B)) (a : A) ->
    ap-Maybe fab (Just a) ≡ ap-Maybe (Just (\ f -> f a)) fab
maybe-ap-interchange (Just f) a = refl (ap-Maybe (Just f) (Just a))
maybe-ap-interchange None a = refl (ap-Maybe None (Just a))

maybe-map-ap : forall {A B : Type 𝑢}
  -> (f : A -> B) -> (fa : Maybe A)
  -> map-Maybe f fa ≡ ap-Maybe (Just f) fa
maybe-map-ap f fa = refl (map-Maybe f fa)

maybe-ap-bind : forall {A B : Type 𝑢}
  -> (mf : Maybe (A -> B)) -> (ma : Maybe A)
  -> ap-Maybe mf ma
     ≡ flatMap-Maybe mf
         (\ f ->
           flatMap-Maybe ma
             (\ a -> Just (f a)))
maybe-ap-bind None     ma       = refl None
maybe-ap-bind (Just f) None     = refl None
maybe-ap-bind (Just f) (Just a) = refl (Just (f a))

