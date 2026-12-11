(** * ZFDefs.v — the derived operations.

    Definitions of the operations that are built from the primitives of
    [ZFSetCore.v] ([Empty], [Omega], [Sing], [Paire], [Couple], [Union],
    [In], [Inc], [Comp], [iUnion], [Power], [Prod], [pfst], [psnd]).

    This file contains _only_ definitions; their laws are in
    [ZFSetFacts.v].  It is organised from sets, to relations, to functions:

    - [BinUnion], [BinInter]; [is_subsingleton], [is_nonempty];
    - [iUnion_pat], [iUnion_pat3] and the triple projections; [Sig];
    - [dom], [rng], [image]; [IsDiag], [diag], [pIdFun]; [natId];
    - [isFunction], [theOf], [applyFun]; [Pi]; [ParPi], [pFun].

    The file does not use the notations of [ZFNotation.v], which are
    declared after it; each definition's comment also gives its body in
    that notation. *)

Require Export ZFSetCore.
Require Import logic.classical.

(* ================================================================== *)
(** * Binary union and intersection *)
(* ================================================================== *)

(** Binary union [E ∪ E' = ⋃ {E, E'}].
    In notation: [Union {| E ; E' |}]. *)
Definition BinUnion (E E' : ZFSet) : ZFSet := Union (Paire E E').

(** Binary intersection [A ∩ B = { x ∈ A | x ∈ B }].
    In notation: [⦃ x ∈ A | x ∈ B ⦄]. *)
Definition BinInter (A B : ZFSet) : ZFSet :=
  Comp A (fun x => In x B).

(* ================================================================== *)
(** * Subsingletons and nonempty sets *)
(* ================================================================== *)

(** [X] is a _subsingleton_ when all its members are equal.
    In notation: [forall y z, y ∈ X -> z ∈ X -> y = z]. *)
Definition is_subsingleton (X : ZFSet) : Prop :=
  forall y z : ZFSet, In y X -> In z X -> y = z.

(** [X] is _nonempty_ when it has a member.
    In notation: [exists y, y ∈ X]. *)
Definition is_nonempty (X : ZFSet) : Prop :=
  exists y : ZFSet, In y X.

(* ================================================================== *)
(** * Pattern-binding unions and triple projections *)
(* ================================================================== *)

(** Pair-pattern variant of [iUnion]: bind [pfst] / [psnd] of each
    iterated element.  ([pfst]/[psnd] are the projections of the primitive
    couple, lifted in [ZFSetCore].)
    In notation: [p ← E ;; F (pfst p) (psnd p)]. *)
Definition iUnion_pat
  (E : ZFSet) (F : ZFSet -> ZFSet -> ZFSet) : ZFSet :=
  iUnion E (fun p => F (pfst p) (psnd p)).

(** Triple projections: [⟨ a , b , c ⟩ = ⟨ a , ⟨ b , c ⟩ ⟩]. *)
Definition proj1 (t : ZFSet) : ZFSet := pfst t.
Definition proj2 (t : ZFSet) : ZFSet := pfst (psnd t).
Definition proj3 (t : ZFSet) : ZFSet := psnd (psnd t).

(** Triple-pattern variant of [iUnion]: bind [proj1] / [proj2] / [proj3]
    of each iterated element.
    In notation: [t ← E ;; F (proj1 t) (proj2 t) (proj3 t)]. *)
Definition iUnion_pat3
  (E : ZFSet) (F : ZFSet -> ZFSet -> ZFSet -> ZFSet) : ZFSet :=
  iUnion E (fun t => F (proj1 t) (proj2 t) (proj3 t)).

(* ================================================================== *)
(** * Dependent sums *)
(* ================================================================== *)

(** The dependent sum [Σ_{a ∈ A} B a], realised as the set of couples
    [⟨a, b⟩] with [a ∈ A] and [b ∈ B a].  This is the denotation of an
    existential: a witness paired with a value of the instantiated body.
    Notation: [Σ[ a ∈ A ] B a].  In notation, its body is
    [a ← A ;; b ← B a ;; {| ⟨ a , b ⟩ |}]. *)
Definition Sig (A : ZFSet) (B : ZFSet -> ZFSet) : ZFSet :=
  iUnion A (fun a => iUnion (B a) (fun b => Sing (Couple a b))).

(* ================================================================== *)
(** * Relations: domain, range, image *)
(* ================================================================== *)

(** A relation [r] is a set of ordered pairs.  [dom r] collects the
    first components, [rng r] the second, and [image r S] the second
    components of pairs whose first component lies in [S].  A couple is
    memberless, so its components are not reached by [Union]; the ambient
    set is the replacement [⋃_{p ∈ r} {pfst p}] (resp. [{psnd p}]), and the
    [Comp] predicate does the real work.
    In notation, [dom r] is
    [⦃ a ∈ (p ← r ;; {| pfst p |}) | exists b, ⟨ a , b ⟩ ∈ r ⦄]. *)
Definition dom (r : ZFSet) : ZFSet :=
  Comp (iUnion r (fun p => Sing (pfst p)))
       (fun a => exists b : ZFSet, In (Couple a b) r).

(** The range.  In notation:
    [⦃ b ∈ (p ← r ;; {| psnd p |}) | exists a, ⟨ a , b ⟩ ∈ r ⦄]. *)
Definition rng (r : ZFSet) : ZFSet :=
  Comp (iUnion r (fun p => Sing (psnd p)))
       (fun b => exists a : ZFSet, In (Couple a b) r).

(** The image of [S].  In notation:
    [⦃ b ∈ rng r | exists a, a ∈ S /\ ⟨ a , b ⟩ ∈ r ⦄]. *)
Definition image (r S : ZFSet) : ZFSet :=
  Comp (rng r)
       (fun b => exists a : ZFSet, In a S /\ In (Couple a b) r).

(* ================================================================== *)
(** * Diagonal relations and partial identities *)
(* ================================================================== *)

(** A relation [R] is _diagonal_ when every element is its own diagonal
    pair ⟨psnd p, psnd p⟩.
    In notation: [forall p, p ∈ R -> p = ⟨ psnd p , psnd p ⟩]. *)
Definition IsDiag (R : ZFSet) : Prop :=
  forall p, In p R -> p = Couple (psnd p) (psnd p).

(** The diagonal of a set [S]: the identity relation [{⟨a,a⟩ : a ∈ S}].
    In notation: [a ← S ;; {| ⟨ a , a ⟩ |}]. *)
Definition diag (S : ZFSet) : ZFSet := iUnion S (fun a => Sing (Couple a a)).

(** The partial _identity_ functions on [A]: the subsets of the diagonal
    [diag A].  (A subset of the diagonal is automatically single-valued.) *)
Definition pIdFun (A : ZFSet) : ZFSet := Power (diag A).

(* ================================================================== *)
(** * The identity relation on the natural numbers *)
(* ================================================================== *)

(** [natId = { ⟨a,a⟩ | a ∈ ω }], the identity relation on [Omega].
    In notation: [n ← Omega ;; {| ⟨ n , n ⟩ |}]. *)
Definition natId : ZFSet := iUnion Omega (fun n => Sing (Couple n n)).

(* ================================================================== *)
(** * Functions: single-valued relations and application *)
(* ================================================================== *)

(** [isFunction f]: the relation [f] is single-valued — each input is
    paired with at most one output.  This is the functional clause of the
    [Pi] comprehension, named as a standalone predicate. *)
Definition isFunction (f : ZFSet) : Prop :=
  forall a b1 b2, In (Couple a b1) f -> In (Couple a b2) f -> b1 = b2.

(** The unique member of a singleton, by Hilbert's [epsilon]
    (derived in [logic/classical.v]): [theOf {| b |} = b].  (It is not
    [Union {| b |}], which would be wrong for a number or couple [b]: the
    union of a singleton is always a set.) *)
Definition theOf (S : ZFSet) : ZFSet := epsilon (inhabits Empty) (fun b => In b S).

(** Set-theoretic function application: [applyFun f v] is the [b] with
    [⟨v,b⟩ ∈ f], chosen by Hilbert's [epsilon]
    (derived in [logic/classical.v]).  When [f] is functional and
    [v ∈ dom f] this is the unique output ([applyFun_edge]).
    Notation: [f [ v ]]. *)
Definition applyFun (f v : ZFSet) : ZFSet :=
  epsilon (inhabits Empty) (fun b => In (Couple v b) f).

(* ================================================================== *)
(** * The function space [Pi] *)
(* ================================================================== *)

(** [Pi A B] is the set of total functional graphs [f] from [A] into
    [⋃B] with [f a ∈ B a].  Built ZF-style: separate the power set of
    [A × ⋃B] down to the subsets that are total and functional.
    Equality on [ZFSet] is Leibniz [=], so the functionality clause is
    just [b1 = b2].  (The functional clause is spelled out with the core
    operations rather than [isFunction], so the [ZFSetFacts] proofs may
    destruct it directly.)
    Notation: [Π[ a ∈ A ] B a]. *)
Definition Pi (A : ZFSet) (B : ZFSet -> ZFSet) : ZFSet :=
  Comp (Power (Prod A (iUnion A B)))
       (fun f =>
          (forall a, In a A -> exists b, In b (B a) /\ In (Couple a b) f)
          /\ (forall a b1 b2,
                In (Couple a b1) f -> In (Couple a b2) f -> b1 = b2)).

(* TODO: use set=theoretic function for B, don't have to pass in 
   set for A? *)
(*
Definition Pi' (AB : ZFSet) : ZFSet := 
    Comp (Power AB)
         (fun ab => ab = ⟨a,b⟩  ) *)

(* ================================================================== *)
(** * Partial functions *)
(* ================================================================== *)

(** [ParPi A B]: the _partial_ functions from [A] to [B] — the
    single-valued subsets of the product [A × ⋃_{a∈A} B a].  Unlike [Pi],
    the totality requirement is dropped.
    In notation: [⦃ f ∈ Power (Prod A (a ← A ;; B a)) | isFunction f ⦄]. *)
Definition ParPi (A : ZFSet) (B : ZFSet -> ZFSet) : ZFSet :=
  Comp (Power (Prod A (iUnion A B))) isFunction.

(** [pFun A B]: the non-dependent case — the single-valued subsets of
    the product [A × B].
    In notation: [⦃ G ∈ Power (Prod A B) | isFunction G ⦄]. *)
Definition pFun (A B : ZFSet) : ZFSet :=
  Comp (Power (Prod A B)) (fun G => isFunction G).
