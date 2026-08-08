{-# OPTIONS --without-K --exact-split --safe --no-unicode #-}

module FP.Tree where

open import TypeTheory.Universes using (Type; 𝑢; 𝑤)
open import HoTT.Identity-Types using (_≡_; refl; ap2; _∙_)
open import HoTT.Homotopy using (_~_)

data Tree (A : Type 𝑢) : Type 𝑢 where
  leaf   : A -> Tree A
  branch : Tree A -> Tree A -> Tree A

-- Dependent fold / induction

Tree-induction :
  {A : Type 𝑢}
  (P : Tree A -> Type 𝑤)
  -> ((a : A) -> P (leaf a))
  -> ((l r : Tree A) ->
      P l -> P r -> P (branch l r))
  -> (t : Tree A) -> P t
Tree-induction P onLeaf onBranch (leaf a) = onLeaf a
Tree-induction P onLeaf onBranch (branch l r) =
  onBranch l r
    (Tree-induction P onLeaf onBranch l)
    (Tree-induction P onLeaf onBranch r)

-- Paramorphism: the branch case receives both original subtrees
-- and their recursively computed results.

Tree-para :
  {A : Type 𝑢} {B : Type 𝑤}
  -> (A -> B)
  -> (Tree A -> Tree A -> B -> B -> B)
  -> Tree A -> B
Tree-para {u} {w} {A} {B} onLeaf onBranch = Tree-induction (\ _ -> B) onLeaf onBranch

-- Catamorphism: ignore the original subtrees.

Tree-fold :
  {A : Type 𝑢} {B : Type 𝑤}
  -> (A -> B)
  -> (B -> B -> B)
  -> Tree A -> B
Tree-fold onLeaf onBranch =
  Tree-para onLeaf
    (\ _ _ leftResult rightResult ->
       onBranch leftResult rightResult)

-- β-laws

Tree-fold-leaf :
  {A : Type 𝑢} {B : Type 𝑤}
  (onLeaf : A -> B)
  (onBranch : B -> B -> B)
  (a : A)
  -> Tree-fold onLeaf onBranch (leaf a)
   ≡ onLeaf a
Tree-fold-leaf onLeaf onBranch a = refl (onLeaf a)

Tree-fold-branch :
  {A : Type 𝑢} {B : Type 𝑤}
  (onLeaf : A -> B)
  (onBranch : B -> B -> B)
  (l r : Tree A)
  -> Tree-fold onLeaf onBranch (branch l r)
   ≡ onBranch
       (Tree-fold onLeaf onBranch l)
       (Tree-fold onLeaf onBranch r)
Tree-fold-branch onLeaf onBranch l r = refl (Tree-fold onLeaf onBranch (branch l r))

-- η/uniqueness:
-- every function satisfying the algebra equations is pointwise
-- equal to the fold.

Tree-fold-unique :
  {A : Type 𝑢} {B : Type 𝑤}
  (onLeaf : A -> B)
  (onBranch : B -> B -> B)
  (h : Tree A -> B)
  -> ((a : A) -> h (leaf a) ≡ onLeaf a)
  -> ((l r : Tree A) -> h (branch l r) ≡ onBranch (h l) (h r))
  -> h ~ Tree-fold onLeaf onBranch
Tree-fold-unique onLeaf onBranch h h-leaf h-branch (leaf x) = h-leaf x
Tree-fold-unique onLeaf onBranch h h-leaf h-branch (branch l r) =  h-branch l r ∙
  ap2 onBranch
    (Tree-fold-unique onLeaf onBranch h h-leaf h-branch l)
    (Tree-fold-unique onLeaf onBranch h h-leaf h-branch r)

