(** * ZFNotation.v — the [zf_scope] notations.

    Syntax for the [ZFSet]-level operations.  Mirrors the symbols in
    [EnsNotation.v] but targets the quotient [ZFSet] instead of [Ens];
    equality on [ZFSet] is Rocq's Leibniz [=], so there is no separate
    [≃] notation. *)

(* Depends on [ZFDefs] (which re-exports [ZFSetCore]) — the operations the
   notations denote, including the function space [Pi].  [ZFDefs] is itself
   notation-free, so there is no import cycle, and [ZFSetFacts] may import
   this file and state its lemmas with this syntax. *)
Require Export ZFDefs.

From Stdlib Require Import Setoid Morphisms.


(** The scope is bound to the type [ZFSet], so the notations apply to the
    arguments of every function that expects a [ZFSet]. *)
Declare Scope zf_scope.
Delimit Scope zf_scope with zf.
Bind Scope zf_scope with ZFSet.
Open Scope zf_scope.

(** ** Constants *)

(** The empty set [Empty] and the set of natural numbers [Omega]. *)
Notation "∅"   := Empty   : zf_scope.
Notation "'ω'" := Omega   : zf_scope.

(** ** Membership and inclusion *)

(** [In] and [Inc].  Both are at level 70, like [=]. *)
Notation "x ∈ y" := (In x y)
  (at level 70, no associativity) : zf_scope.
Notation "x ⊆ y" := (Inc x y)
  (at level 70, no associativity) : zf_scope.

(** ** Set-formers *)

(** The union [Union] and the intersection [Inter] of a set of sets. *)
Notation "⋃ E"    := (Union E)
  (at level 35, right associativity) : zf_scope.
Notation "⋂ E"    := (Inter E)
  (at level 35, right associativity) : zf_scope.

(** The singleton [Sing] and the unordered pair [Paire]. *)
Notation "{| x |}"     := (Sing x)      (at level 0) : zf_scope.
Notation "{| x ; y |}" := (Paire x y)   (at level 0) : zf_scope.

(** Separation [Comp]: the members [x] of [E] that satisfy [P]. *)
Notation "⦃ x ∈ E | P ⦄" := (Comp E (fun x => P))
  (at level 0, x name, E at level 90, P at level 99) : zf_scope.

(** The binary intersection [BinInter] and union [BinUnion]. *)
Notation "x ∩ y" := (BinInter x y)
  (at level 51, right associativity) : zf_scope.
Notation "x ∪ y" := (BinUnion x y)
  (at level 51, right associativity) : zf_scope.

(** Replacement [iUnion]: the union of the sets [F], for [x] in [E].  The
    notation is right associative, so that unions nest like the binds of
    a monad: [x ← A ;; y ← B ;; F]. *)
Notation "x ← E ;; F" := (iUnion E (fun x => F))
  (at level 61, E at next level, right associativity) : zf_scope.

(** ** Ordered pairs *)

(** The ordered pair [Couple]. *)
Notation "⟨ x , y ⟩"    := (Couple x y)  (at level 0) : zf_scope.

(** A triple is a nested pair: [⟨ a , b , c ⟩ = ⟨ a , ⟨ b , c ⟩ ⟩]. *)
Notation "⟨ a , b , c ⟩" :=
  (Couple a (Couple b c)) (at level 0) : zf_scope.

(** Pattern-binding unions, [iUnion_pat] and [iUnion_pat3].  When each
    member of [E] is a pair, ['⟨ x , y ⟩ ← E ;; F] binds [x] to its first
    component and [y] to its second; for triples,
    ['⟨ x , y , z ⟩ ← E ;; F] binds the three components.  The leading
    apostrophe distinguishes these from the pair and triple notations. *)
Notation "''⟨' x , y '⟩' ← E ;; F" := (iUnion_pat E (fun x y => F))
  (at level 61, x name, y name, E at next level, right associativity)
  : zf_scope.

Notation "''⟨' x , y , z '⟩' ← E ;; F" := (iUnion_pat3 E (fun x y z => F))
  (at level 61, x name, y name, z name, E at next level, right associativity)
  : zf_scope.

(** The cartesian product [Prod].  It is right associative, like the
    triple notation: the members of [A × B × C] are the triples
    [⟨ a , b , c ⟩]. *)
Notation "A × B" := (Prod A B)
  (at level 38, right associativity) : zf_scope.

(** The dependent sum [Sig]: the pairs [⟨ x , y ⟩] with [x] in [A] and [y]
    in [B]. *)
Notation "'Σ[' x ∈ A ] B" := (Sig A (fun x => B))
  (at level 200, x name, A at level 90, right associativity) : zf_scope.

(** ** Functions *)

(** The function space [Pi]: the functions that map each [x] in [A] to a
    member of [B]. *)
Notation "'Π[' x ∈ A ] B" := (Pi A (fun x => B))
  (at level 200, x name, A at level 90, right associativity) : zf_scope.

(** The non-dependent case of [Pi]: the functions from [A] to [B].  It is
    declared after the dependent notation, so a [Pi] whose codomain does
    not mention the bound variable is printed with the arrow. *)
Notation "A ⇒ B" := (Pi A (fun _ => B))
  (at level 60, right associativity) : zf_scope.

(** Function application [applyFun]. *)
Notation "E [ F ]" := (applyFun E F) : zf_scope.

(** ** Natural numbers *)

(** A Rocq natural number is read as a [ZFSet] where one is expected. *)
Coercion natZ : nat >-> ZFSet.

(** Addition [natZAdd]. *)
Notation "E + F" := (natZAdd E F) : zf_scope.
