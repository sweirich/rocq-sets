(** * Overview: the type [ZFSet], its operations and their properties

    This file is a guided tour of the library.  Apart from a few examples
    it defines nothing new; it consists of [Check] commands of three forms:

    - [Check (Sing : ZFSet -> ZFSet)] introduces an operation, by its
      name and its type;
    - [Check (fun a => eq_refl : {| a |} = Sing a)] introduces the
      notation for an operation: the two sides of the equation are the
      same term, written first with the notation and then with the name;
    - [Check (IN_Sing : forall x, x ∈ {| x |})] states a property and
      names the lemma that proves it.

    Some operations are primitive; the others are _derived_: defined from
    the primitive ones.  For a derived operation a fourth form gives its
    definition, again as an equation that holds by unfolding:

    - [Check (fun A B => eq_refl : A ∪ B = ⋃ {| A ; B |})].

    The file is thus also an index of the notations and of the lemmas one
    reaches for first.

    The library provides a type [ZFSet] of sets in the style of
    Zermelo–Fraenkel set theory.  Two sets with the same members are
    _equal_, for Rocq's ordinary equality [=].  One can therefore rewrite
    with equations between sets, and use sets as the values of a
    denotational semantics; see the tutorials [zf.examples.STLC] and
    [zf.examples.CC].

    Each section ends its introduction by naming the modules where its
    definitions and lemmas are found.  All of them except
    [zf.quot.Universes] are exported by [zf.ZFSets].  In the HTML version
    every name in a [Check] also links to its definition. *)

Require Import zf.ZFSets.
Require Import zf.quot.Universes.

(** The notations are declared in [zf.quot.ZFNotation].  They live in
    the scope [zf_scope], which is bound to the type [ZFSet] and opened by
    [zf.ZFSets]. *)

Open Scope zf_scope.

(** ** The type

    [ZFSet] is an abstract type: its values are only built and inspected
    with the operations below, and reasoned about with their laws.

    Module: [zf.quot.ZFSetCore]. *)

Check (ZFSet : Type).

(** ** Three kinds of values

    A [ZFSet] is not always a set.  Besides sets there are _natural
    numbers_ and _primitive pairs_.  Every value is of exactly one kind.
    The three predicates have no notation.

    Module: [zf.quot.ZFSetCore]. *)

Check (IsSet : ZFSet -> Prop).
Check (IsNat : ZFSet -> Prop).
Check (IsPair : ZFSet -> Prop).

Check (ZFSet_sorts : forall X, IsNat X \/ IsPair X \/ IsSet X).
Check (IsNat_not_IsSet : forall X, IsNat X -> ~ IsSet X).
Check (IsPair_not_IsSet : forall X, IsPair X -> ~ IsSet X).
Check (IsNat_not_IsPair : forall X, IsNat X -> ~ IsPair X).

(** [IsSet] is a type class, with an instance for every set-former: a
    side condition [IsSet X] is discharged by [typeclasses eauto] when [X]
    is built from the operations below. *)

Example IsSet_example (a b : ZFSet) : IsSet ({| a |} ∪ ⋃ b).
Proof. typeclasses eauto. Qed.

(** ** Membership, inclusion and equality

    Membership is [In], written [x ∈ X], and inclusion is [Inc], written
    [X ⊆ Y].

    Module: [zf.quot.ZFSetCore]. *)

Check (In : ZFSet -> ZFSet -> Prop).
Check (fun x X => eq_refl : (x ∈ X) = In x X).

Check (Inc : ZFSet -> ZFSet -> Prop).
Check (fun X Y => eq_refl : (X ⊆ Y) = Inc X Y).

(** For a _set_ [A], inclusion means that every member of [A] is a member
    of [B].  (A number or a pair is included only in itself.)  The tactic
    [inc_def] applies [Inc_intro] and discharges the side condition. *)

Check (Inc_intro : forall A B, IsSet A -> (forall x, x ∈ A -> x ∈ B) -> A ⊆ B).
Check (Inc_IN : forall A B x, A ⊆ B -> x ∈ A -> x ∈ B).
Check (Inc_refl : forall X, X ⊆ X).
Check (Inc_tran : forall X Y Z, X ⊆ Y -> Y ⊆ Z -> X ⊆ Z).

(** Equality is extensional: sets that include each other, or that have
    the same members, are equal. *)

Check (set_ext : forall X Y, X ⊆ Y -> Y ⊆ X -> X = Y).
Check (set_ext_mem : forall X Y, IsSet X -> IsSet Y ->
         (forall z, z ∈ X <-> z ∈ Y) -> X = Y).

(** ** The set-formers

    Modules: [zf.quot.ZFSetCore] for the primitive set-formers and their laws;
    [zf.quot.ZFDefs] for the binary union [BinUnion] and intersection
    [BinInter], which are defined from them, and [zf.quot.ZFSetFacts] for
    the laws of those two.

    *** The empty set

    [Empty], written [∅]. *)

Check (Empty : ZFSet).
Check (eq_refl : ∅ = Empty).

Check (not_In_Empty : forall x, ~ x ∈ ∅).

(** *** Singletons and unordered pairs

    [Sing a], written [{| a |}], is the set whose only member is [a].
    [Paire a b], written [{| a ; b |}], is the set whose members are [a]
    and [b]. *)

Check (Sing : ZFSet -> ZFSet).
Check (fun a => eq_refl : {| a |} = Sing a).

Check (IN_Sing : forall x, x ∈ {| x |}).
Check (IN_Sing_EQ : forall x y, x ∈ {| y |} -> x = y).

Check (Paire : ZFSet -> ZFSet -> ZFSet).
Check (fun a b => eq_refl : {| a ; b |} = Paire a b).

Check (IN_Paire_left : forall a b, a ∈ {| a ; b |}).
Check (IN_Paire_right : forall a b, b ∈ {| a ; b |}).
Check (Paire_IN : forall a b x, x ∈ {| a ; b |} -> x = a \/ x = b).

(** *** Unions

    [Union E], written [⋃ E], is the union of the members of [E].
    [BinUnion A B], written [A ∪ B], is the union of two sets. *)

Check (Union : ZFSet -> ZFSet).
Check (fun E => eq_refl : ⋃ E = Union E).

Check (IN_Union : forall E Y X, Y ∈ E -> X ∈ Y -> X ∈ ⋃ E).
Check (Union_IN : forall E X, X ∈ ⋃ E -> exists Y, Y ∈ E /\ X ∈ Y).

Check (BinUnion : ZFSet -> ZFSet -> ZFSet).
Check (fun A B => eq_refl : A ∪ B = BinUnion A B).

(** [BinUnion] is derived: it is the union of an unordered pair. *)

Check (fun A B => eq_refl : A ∪ B = ⋃ {| A ; B |}).

Check (IN_BinUnion_l : forall x A B, x ∈ A -> x ∈ A ∪ B).
Check (IN_BinUnion_r : forall x A B, x ∈ B -> x ∈ A ∪ B).
Check (BinUnion_IN : forall x A B, x ∈ A ∪ B -> x ∈ A \/ x ∈ B).

(** *** Intersections

    [Inter E], written [⋂ E], is the intersection of the members of [E].
    [BinInter A B], written [A ∩ B], is the intersection of two sets. *)

Check (Inter : ZFSet -> ZFSet).
Check (fun E => eq_refl : ⋂ E = Inter E).

(** [Inter] is derived, by separation from the union.  The intersection
    of the empty set is therefore [∅]. *)

Check (fun E => eq_refl : ⋂ E = ⦃ x ∈ ⋃ E | forall a, a ∈ E -> x ∈ a ⦄).

Check (IN_Inter_all : forall E X, X ∈ ⋂ E -> forall A, A ∈ E -> X ∈ A).
Check (all_IN_Inter : forall E X Y,
         Y ∈ E -> (forall A, A ∈ E -> X ∈ A) -> X ∈ ⋂ E).

Check (BinInter : ZFSet -> ZFSet -> ZFSet).
Check (fun A B => eq_refl : A ∩ B = BinInter A B).

(** [BinInter] is derived, by separation from its first argument. *)

Check (fun A B => eq_refl : A ∩ B = ⦃ x ∈ A | x ∈ B ⦄).

Check (IN_BinInter : forall x A B, x ∈ A -> x ∈ B -> x ∈ A ∩ B).
Check (BinInter_IN_l : forall x A B, x ∈ A ∩ B -> x ∈ A).
Check (BinInter_IN_r : forall x A B, x ∈ A ∩ B -> x ∈ B).

(** *** Separation

    [Comp E P], written [⦃ x ∈ E | P x ⦄], is the set of the members of
    [E] that satisfy the predicate [P], which may be any Rocq
    proposition. *)

Check (Comp : ZFSet -> (ZFSet -> Prop) -> ZFSet).
Check (fun E (P : ZFSet -> Prop) => eq_refl : ⦃ x ∈ E | P x ⦄ = Comp E P).

Check (In_P_Comp : forall E (P : ZFSet -> Prop) x,
         x ∈ E -> P x -> x ∈ ⦃ y ∈ E | P y ⦄).
Check (In_Comp_P : forall E (P : ZFSet -> Prop) x,
         x ∈ ⦃ y ∈ E | P y ⦄ -> P x).
Check (Comp_Inc : forall E (P : ZFSet -> Prop), ⦃ y ∈ E | P y ⦄ ⊆ E).

(** *** Replacement

    [iUnion E F], written [x ← E ;; F x], is the union of the sets [F x],
    for [x] in [E].  The family [F] is any Rocq function, so this
    operation is also how one takes the image of a set under a function:
    the image of [E] under [f] is [x ← E ;; {| f x |}]. *)

Check (iUnion : ZFSet -> (ZFSet -> ZFSet) -> ZFSet).
Check (fun E (F : ZFSet -> ZFSet) => eq_refl : (x ← E ;; F x) = iUnion E F).

Check (IN_iUnion : forall E (F : ZFSet -> ZFSet) y x,
         y ∈ E -> x ∈ F y -> x ∈ (z ← E ;; F z)).
Check (iUnion_IN : forall E (F : ZFSet -> ZFSet) x,
         x ∈ (z ← E ;; F z) -> exists y, y ∈ E /\ x ∈ F y).

(** *** Power set

    [Power E] is the set of the subsets of [E].  It has no notation. *)

Check (Power : ZFSet -> ZFSet).

Check (Inc_IN_Power : forall E X, IsSet E -> X ⊆ E -> X ∈ Power E).
Check (IN_Power_Inc : forall E X, X ∈ Power E -> X ⊆ E).

(** ** Pairs and products

    [Couple a b], written [⟨ a , b ⟩], is the ordered pair of [a] and
    [b].  Pairs are primitive: a pair is not a set, and has no members.
    The projections [pfst] and [psnd] have no notation.

    Modules: [zf.quot.ZFSetCore] for pairs, projections and [Prod];
    [zf.quot.ZFDefs] for [Sig] and the pattern-binding unions, and
    [zf.quot.ZFSetFacts] for the laws of [Sig]. *)

Check (Couple : ZFSet -> ZFSet -> ZFSet).
Check (fun a b => eq_refl : ⟨ a , b ⟩ = Couple a b).

Check (pfst : ZFSet -> ZFSet).
Check (psnd : ZFSet -> ZFSet).

Check (pfst_Couple : forall a b, pfst ⟨ a , b ⟩ = a).
Check (psnd_Couple : forall a b, psnd ⟨ a , b ⟩ = b).
Check (Couple_inj_left : forall a a' b b', ⟨ a , a' ⟩ = ⟨ b , b' ⟩ -> a = b).
Check (Couple_inj_right : forall a a' b b', ⟨ a , a' ⟩ = ⟨ b , b' ⟩ -> a' = b').

Check (Couple_IsPair : forall a b, IsPair ⟨ a , b ⟩).
Check (not_In_Couple : forall x a b, ~ x ∈ ⟨ a , b ⟩).
Check (IsSet_neq_Couple : forall X a b, IsSet X -> X <> ⟨ a , b ⟩).

(** A triple [⟨ a , b , c ⟩] is the nested pair [⟨ a , ⟨ b , c ⟩ ⟩]. *)

Check (fun a b c => eq_refl : ⟨ a , b , c ⟩ = Couple a (Couple b c)).

(** When the members of [E] are pairs, the replacement operation can
    bind their components: [iUnion_pat E F], written
    ['⟨ x , y ⟩ ← E ;; F x y]. *)

Check (iUnion_pat : ZFSet -> (ZFSet -> ZFSet -> ZFSet) -> ZFSet).
Check (fun E (F : ZFSet -> ZFSet -> ZFSet) =>
         eq_refl : ('⟨ x , y ⟩ ← E ;; F x y) = iUnion_pat E F).

(** [iUnion_pat] is derived from [iUnion] and the projections. *)

Check (fun E (F : ZFSet -> ZFSet -> ZFSet) =>
         eq_refl : ('⟨ x , y ⟩ ← E ;; F x y) = (p ← E ;; F (pfst p) (psnd p))).

(** Likewise for triples: [iUnion_pat3 E F], written
    ['⟨ x , y , z ⟩ ← E ;; F x y z]. *)

Check (iUnion_pat3 : ZFSet -> (ZFSet -> ZFSet -> ZFSet -> ZFSet) -> ZFSet).
Check (fun E (F : ZFSet -> ZFSet -> ZFSet -> ZFSet) =>
         eq_refl : ('⟨ x , y , z ⟩ ← E ;; F x y z) = iUnion_pat3 E F).

(** [iUnion_pat3] is derived in the same way. *)

Check (fun E (F : ZFSet -> ZFSet -> ZFSet -> ZFSet) =>
         eq_refl : ('⟨ x , y , z ⟩ ← E ;; F x y z)
                   = (t ← E ;; F (pfst t) (pfst (psnd t)) (psnd (psnd t)))).

(** [Prod A B], written [A × B], is the cartesian product.  It is
    primitive.  The notation is right associative, like the triple
    notation. *)

Check (Prod : ZFSet -> ZFSet -> ZFSet).
Check (fun A B => eq_refl : A × B = Prod A B).
Check (fun A B C => eq_refl : A × B × C = Prod A (Prod B C)).

Check (Couple_IN_Prod : forall A B a b, a ∈ A -> b ∈ B -> ⟨ a , b ⟩ ∈ A × B).
Check (Couple_Prod_IN : forall A B a b, ⟨ a , b ⟩ ∈ A × B -> a ∈ A /\ b ∈ B).

(** [Sig A B], written [Σ[ a ∈ A ] B a], is the dependent sum of a family
    [B] of sets indexed by [A]: the set of the pairs [⟨ a , b ⟩] with
    [a ∈ A] and [b ∈ B a]. *)

Check (Sig : ZFSet -> (ZFSet -> ZFSet) -> ZFSet).
Check (fun A (B : ZFSet -> ZFSet) => eq_refl : (Σ[ a ∈ A ] B a) = Sig A B).

(** [Sig] is derived: a union of unions of singletons. *)

Check (fun A (B : ZFSet -> ZFSet) =>
         eq_refl : (Σ[ a ∈ A ] B a) = (a ← A ;; b ← B a ;; {| ⟨ a , b ⟩ |})).

Check (Sig_intro : forall A (B : ZFSet -> ZFSet) a b,
         a ∈ A -> b ∈ B a -> ⟨ a , b ⟩ ∈ Σ[ x ∈ A ] B x).
Check (Sig_elim : forall A (B : ZFSet -> ZFSet) p,
         p ∈ (Σ[ x ∈ A ] B x) -> exists a b, a ∈ A /\ b ∈ B a /\ p = ⟨ a , b ⟩).

(** ** Natural numbers

    [Omega], written [ω], is the set of natural numbers.  Its members are
    the values [natZ n], for [n] a Rocq natural number.  [natZ] is a
    coercion: a Rocq number is read as a [ZFSet] where one is expected,
    so one may write [3 ∈ ω].

    Module: [zf.quot.ZFSetCore]. *)

Check (Omega : ZFSet).
Check (eq_refl : ω = Omega).

Check (natZ : nat -> ZFSet).
Check (eq_refl : (3 ∈ ω) = In (natZ 3) Omega).

Check (natZ_mem_omega : forall n : nat, natZ n ∈ ω).
Check (In_omega : forall X, X ∈ ω -> { n | natZ n = X }).
Check (natZ_neq : forall n m : nat, n <> m -> natZ n <> natZ m).

(** Numbers are primitive: a number is not a set, and has no members. *)

Check (natZ_IsNat : forall n, IsNat (natZ n)).
Check (not_In_natZ : forall x n, ~ x ∈ natZ n).
Check (IsSet_neq_natZ : forall X n, IsSet X -> X <> natZ n).

(** Addition on [ω] is [natZAdd], written [E + F].  The successor
    [natZSucc] and the predecessor [natZPred] have no notation.  All
    three agree with the operations of [nat]. *)

Check (natZAdd : ZFSet -> ZFSet -> ZFSet).
Check (fun E F : ZFSet => eq_refl : E + F = natZAdd E F).

Check (natZSucc : ZFSet -> ZFSet).
Check (natZPred : ZFSet -> ZFSet).

Check (natZAdd_natZ : forall n m : nat, natZ n + natZ m = natZ (n + m)).
Check (natZSucc_natZ : forall n : nat, natZSucc (natZ n) = natZ (S n)).
Check (natZPred_natZ : forall n : nat, natZPred (natZ n) = natZ (pred n)).

(** ** Functions

    A function is a set of pairs: its graph.  [Pi A B], written
    [Π[ a ∈ A ] B a], is the set of the total functions that map each [a]
    in [A] to a member of [B a]; when [B] does not depend on [a] it is
    the set of functions from [A] to [B].

    Modules: [zf.quot.ZFDefs] for the definitions, [zf.quot.ZFSetFacts] for
    their laws; [zf.quot.PiFacts] has further lemmas about
    function graphs. *)

Check (Pi : ZFSet -> (ZFSet -> ZFSet) -> ZFSet).
Check (fun A (B : ZFSet -> ZFSet) => eq_refl : (Π[ a ∈ A ] B a) = Pi A B).

(** When [B] does not depend on [a], the function space is written
    [A ⇒ B]. *)

Check (fun A B : ZFSet => eq_refl : A ⇒ B = Pi A (fun _ => B)).
Check (fun A B : ZFSet => eq_refl : A ⇒ B = Π[ _ ∈ A ] B).

(** [Pi] is derived, by separation from a power set: a function is a
    subset of [A × ⋃B] that is total and single-valued. *)

Check (fun A (B : ZFSet -> ZFSet) =>
         eq_refl : (Π[ a ∈ A ] B a)
                   = ⦃ f ∈ Power (A × (a ← A ;; B a)) |
                       (forall a, a ∈ A -> exists b, b ∈ B a /\ ⟨ a , b ⟩ ∈ f)
                       /\ (forall a b1 b2,
                             ⟨ a , b1 ⟩ ∈ f -> ⟨ a , b2 ⟩ ∈ f -> b1 = b2) ⦄).

(** [applyFun f v], written [f [ v ]], is the value that the function
    [f] pairs with [v]. *)

Check (applyFun : ZFSet -> ZFSet -> ZFSet).
Check (fun f v => eq_refl : f [ v ] = applyFun f v).

(** [applyFun] is derived, with Hilbert's [epsilon] (from
    [zf.utils.axioms]): it chooses a [b] such that [⟨ v , b ⟩ ∈ f].  For a
    function [f] with [v] in its domain that [b] is unique; when there is
    no such [b] the result is an unspecified value. *)

Check (fun f v =>
         eq_refl : f [ v ] = axioms.epsilon (inhabits ∅) (fun b => ⟨ v , b ⟩ ∈ f)).

(** A function is built from a Rocq function [g] as the graph
    [a ← A ;; {| ⟨ a , g a ⟩ |}].  Applying a graph computes. *)

Check (iUnion_graph_mem_pi : forall A B (g : ZFSet -> ZFSet),
         (forall a, a ∈ A -> g a ∈ B a) ->
         (a ← A ;; {| ⟨ a , g a ⟩ |}) ∈ Π[ a ∈ A ] B a).
Check (applyFun_mem_of_pi : forall A B f v,
         f ∈ (Π[ a ∈ A ] B a) -> v ∈ A -> f [ v ] ∈ B v).
Check (applyFun_graph : forall A (g : ZFSet -> ZFSet) v,
         v ∈ A -> (a ← A ;; {| ⟨ a , g a ⟩ |}) [ v ] = g v).

(** More generally, [dom r] and [rng r] are the domain and range of a
    relation [r], and [image r S] is the image of the set [S] under it.
    They have no notation. *)

Check (dom : ZFSet -> ZFSet).
Check (rng : ZFSet -> ZFSet).
Check (image : ZFSet -> ZFSet -> ZFSet).

(** All three are derived, by separation. *)

Check (fun r =>
         eq_refl : dom r = ⦃ a ∈ (p ← r ;; {| pfst p |}) | exists b, ⟨ a , b ⟩ ∈ r ⦄).
Check (fun r =>
         eq_refl : rng r = ⦃ b ∈ (p ← r ;; {| psnd p |}) | exists a, ⟨ a , b ⟩ ∈ r ⦄).
Check (fun r S =>
         eq_refl : image r S = ⦃ b ∈ rng r | exists a, a ∈ S /\ ⟨ a , b ⟩ ∈ r ⦄).

Check (IN_dom : forall a b r, ⟨ a , b ⟩ ∈ r -> a ∈ dom r).
Check (dom_elim : forall r a, a ∈ dom r -> exists b, ⟨ a , b ⟩ ∈ r).
Check (rng_intro : forall r a b, ⟨ a , b ⟩ ∈ r -> b ∈ rng r).
Check (rng_elim : forall r b, b ∈ rng r -> exists a, ⟨ a , b ⟩ ∈ r).

(** ** Foundation

    Membership is well founded: there is no infinite descending chain
    [… ∈ x2 ∈ x1 ∈ x0], and in particular no set is a member of itself,
    directly or through other sets.  The same holds for the relation
    [Below], which also relates a pair to its components.

    Module: [zf.quot.Foundation]. *)

Check (InRel_wf : well_founded InRel).
Check (InTC_irrefl : forall x, ~ InTC x x).
Check (Below_wf : well_founded Below).

(** ** Universes

    The module [zf.quot.Universes], which [zf.ZFSets] does not export,
    provides Grothendieck universes: sets that are closed under the
    set-formers above.

    [ZFSet] itself is a single type, at one fixed Rocq universe level.
    The universes inside it are _universe polymorphic_: there is a set
    [Univ@{i}] for every Rocq universe level [i] below that of [ZFSet],
    the set of the sets that can be built at level [i].  Its properties
    are proved once, for every [i].  ([Univ] has no notation.)

    Module: [zf.quot.Universes]. *)

Check (Univ : ZFSet).

Check (Univ_transitive : forall X Y, X ∈ Y -> Y ∈ Univ -> X ∈ Univ).
Check (Univ_Empty : ∅ ∈ Univ).
Check (Univ_Omega : ω ∈ Univ).
Check (Univ_Paire : forall X Y, X ∈ Univ -> Y ∈ Univ -> {| X ; Y |} ∈ Univ).
Check (Univ_Union : forall X, X ∈ Univ -> ⋃ X ∈ Univ).
Check (Univ_Power : forall X, X ∈ Univ -> Power X ∈ Univ).
Check (Univ_of_Inc : forall X V, X ⊆ V -> V ∈ Univ -> X ∈ Univ).

(** [Univ] is closed under replacement: a union of members indexed by a
    member is a member.  Hence it is closed under dependent products. *)

Check (Univ_iUnion : forall A (B : ZFSet -> ZFSet),
         A ∈ Univ -> (forall a, a ∈ A -> B a ∈ Univ) -> (a ← A ;; B a) ∈ Univ).
Check (Univ_Pi : forall A (B : ZFSet -> ZFSet),
         A ∈ Univ -> (forall a, a ∈ A -> B a ∈ Univ) -> (Π[ a ∈ A ] B a) ∈ Univ).

(** The universes form a tower: the universe of a lower level is a member,
    and a subset, of the universe of a higher one.  The lemmas
    [Univ_in_Univ@{i j}] and [Univ_sub_Univ@{i j}] hold for any two levels
    with [i < j], a constraint that Rocq checks at each use; they are
    shown here at the two levels [u0 < u1] that the library declares. *)

Check (Univ_in_Univ@{u0 u1} : Univ@{u0} ∈ Univ@{u1}).
Check (Univ_sub_Univ@{u0 u1} : forall X, X ∈ Univ@{u0} -> X ∈ Univ@{u1}).

(** Two universes are named: [U0] and [U1], the instances of [Univ] at
    those two levels.  A member of [U0] is called _small_. *)

Check (U0 : ZFSet).
Check (U1 : ZFSet).
Check (eq_refl : U0 = Univ@{u0}).
Check (eq_refl : U1 = Univ@{u1}).

Check (U0_in_U1 : U0 ∈ U1).
Check (U0_sub_U1 : forall X, X ∈ U0 -> X ∈ U1).

(** The lemmas above are also available under their own names for [U0]
    and for [U1]; these are instances, not separate proofs. *)

Check (U0_transitive : forall X Y, X ∈ Y -> Y ∈ U0 -> X ∈ U0).
Check (Empty_small : ∅ ∈ U0).
Check (Omega_small : ω ∈ U0).
Check (Paire_small : forall X Y, X ∈ U0 -> Y ∈ U0 -> {| X ; Y |} ∈ U0).
Check (Union_small : forall X, X ∈ U0 -> ⋃ X ∈ U0).
Check (In_Power_U0 : forall X, X ∈ U0 -> Power X ∈ U0).
Check (small_of_Inc : forall X V, X ⊆ V -> V ∈ U0 -> X ∈ U0).
Check (iUnion_U0 : forall A (B : ZFSet -> ZFSet),
         A ∈ U0 -> (forall a, a ∈ A -> B a ∈ U0) -> (a ← A ;; B a) ∈ U0).
Check (U0_Pi : forall A (B : ZFSet -> ZFSet),
         A ∈ U0 -> (forall a, a ∈ A -> B a ∈ U0) -> (Π[ a ∈ A ] B a) ∈ U0).
Check (U1_transitive : forall X Y, X ∈ Y -> Y ∈ U1 -> X ∈ U1).
Check (iUnion_U1 : forall A (B : ZFSet -> ZFSet),
         A ∈ U1 -> (forall a, a ∈ A -> B a ∈ U1) -> (a ← A ;; B a) ∈ U1).
Check (U1_Pi : forall A (B : ZFSet -> ZFSet),
         A ∈ U1 -> (forall a, a ∈ A -> B a ∈ U1) -> (Π[ a ∈ A ] B a) ∈ U1).

(** A further universe needs only a new level; the [Univ] lemmas apply
    to it as they stand. *)

Universe u2.
Definition U2 : ZFSet := Univ@{u2}.

Example U1_in_U2 : U1 ∈ U2.
Proof. exact Univ_in_Univ@{u1 u2}. Qed.

Example U2_Pi_example (A B : ZFSet) : A ∈ U2 -> B ∈ U2 -> A ⇒ B ∈ U2.
Proof. intros HA HB. apply Univ_Pi; [ exact HA | intros _ _; exact HB ]. Qed.

(** The levels are Rocq universe levels, so one cannot quantify over them
    in a proposition: there are as many universes as one declares, but no
    function [nat -> ZFSet] that enumerates them. *)

(** ** The axioms of ZFC

    Each axiom of Zermelo–Fraenkel set theory with choice holds in
    [ZFSet].  Most are the laws already shown; this section restates them
    in their usual form.  They are theorems of the library, not
    assumptions: what the library assumes is listed in the last section.

    Two differences from the textbook theory are visible in the
    statements.  First, not every value is a set: numbers and pairs are
    values without members, so extensionality is stated for sets.
    Second, [ω] is the set of the primitive numbers, not of the von
    Neumann ordinals, so infinity is stated with [0] and [natZSucc]. *)

(** _Extensionality._  Sets with the same members are equal. *)

Check (set_ext_mem : forall X Y, IsSet X -> IsSet Y ->
         (forall z, z ∈ X <-> z ∈ Y) -> X = Y).

(** _Empty set._  There is a set without members. *)

Check (not_In_Empty : forall x, ~ x ∈ ∅).

(** _Pairing._  For any [a] and [b] there is a set whose members are
    exactly [a] and [b]. *)

Example ZFC_pairing (a b x : ZFSet) : x ∈ {| a ; b |} <-> x = a \/ x = b.
Proof.
  split.
  - apply Paire_IN.
  - intros [H | H]; subst x; [ apply IN_Paire_left | apply IN_Paire_right ].
Qed.

(** _Union._  For any [E] there is a set whose members are exactly the
    members of the members of [E]. *)

Example ZFC_union (E x : ZFSet) : x ∈ ⋃ E <-> exists Y, Y ∈ E /\ x ∈ Y.
Proof.
  split.
  - apply Union_IN.
  - intros (Y & HY & Hx). exact (IN_Union E Y x HY Hx).
Qed.

(** _Power set._  For any set [E] there is a set whose members are
    exactly the subsets of [E]. *)

Example ZFC_power (E X : ZFSet) : IsSet E -> (X ∈ Power E <-> X ⊆ E).
Proof.
  intro HE. split.
  - apply IN_Power_Inc.
  - apply Inc_IN_Power. exact HE.
Qed.

(** _Separation._  For any [E] and any property [P] there is a set whose
    members are exactly the members of [E] that satisfy [P].  The
    property is any Rocq predicate, not only a first-order formula. *)

Example ZFC_separation (E : ZFSet) (P : ZFSet -> Prop) (x : ZFSet) :
  x ∈ ⦃ y ∈ E | P y ⦄ <-> x ∈ E /\ P x.
Proof.
  split.
  - intro H. split.
    + exact (Inc_IN _ _ _ (Comp_Inc E P) H).
    + exact (In_Comp_P E P x H).
  - intros [HE HP]. exact (In_P_Comp E P x HE HP).
Qed.

(** _Replacement._  The image of a set under a function is a set.  The
    function is any Rocq function on [ZFSet]. *)

Example ZFC_replacement (E : ZFSet) (F : ZFSet -> ZFSet) (y : ZFSet) :
  y ∈ (x ← E ;; {| F x |}) <-> exists x, x ∈ E /\ y = F x.
Proof.
  split.
  - intro H. apply iUnion_IN in H. destruct H as (x & Hx & Hy).
    exists x. split; [ exact Hx | exact (IN_Sing_EQ _ _ Hy) ].
  - intros (x & Hx & Hy). subst y.
    exact (IN_iUnion E (fun x => {| F x |}) x (F x) Hx (IN_Sing (F x))).
Qed.

(** _Infinity._  There is a set that contains [0] and is closed under
    successor. *)

Example ZFC_infinity : 0 ∈ ω /\ forall n, n ∈ ω -> natZSucc n ∈ ω.
Proof.
  split.
  - apply natZ_mem_omega.
  - intros n Hn. destruct (In_omega n Hn) as [k Hk]. subst n.
    rewrite natZSucc_natZ. apply natZ_mem_omega.
Qed.

(** _Foundation._  Membership is well founded ([InRel_wf], above).
    Equivalently, a property that holds of a value whenever it holds of
    all its members holds of every value: induction on membership. *)

Example ZFC_foundation (P : ZFSet -> Prop) :
  (forall x, (forall y, y ∈ x -> P y) -> P x) -> forall x, P x.
Proof. intro H. exact (well_founded_ind InRel_wf P H). Qed.

(** _Choice._  A set [E] of nonempty sets has a choice function: a
    function [f] on [E] with [f [ x ] ∈ x] for every [x ∈ E].  It is
    built with Hilbert's [epsilon] (from [zf.utils.axioms]). *)

Example ZFC_choice (E : ZFSet) :
  (forall x, x ∈ E -> exists y, y ∈ x) ->
  exists f, f ∈ (Π[ x ∈ E ] x) /\ forall x, x ∈ E -> f [ x ] ∈ x.
Proof.
  intro Hne.
  pose (g := fun x : ZFSet => axioms.epsilon (inhabits ∅) (fun y => y ∈ x)).
  assert (Hg : forall x, x ∈ E -> g x ∈ x).
  { intros x Hx. unfold g. apply axioms.epsilon_spec. exact (Hne x Hx). }
  assert (Hf : (x ← E ;; {| ⟨ x , g x ⟩ |}) ∈ (Π[ x ∈ E ] x)).
  { apply iUnion_graph_mem_pi. exact Hg. }
  exists (x ← E ;; {| ⟨ x , g x ⟩ |}). split; [ exact Hf | ].
  intros x Hx. exact (applyFun_mem_of_pi E (fun x => x) _ x Hf Hx).
Qed.

(** ** A small proof

    Here is a typical argument in the library's style: the union of a
    singleton is its member, when that member is a set.  Equality of sets
    is proved by double inclusion, each inclusion by chasing members with
    the introduction and elimination lemmas above. *)

Example Union_Sing_example : forall E, IsSet E -> ⋃ {| E |} = E.
Proof.
  intros E HE. apply set_ext.
  - inc_def. intros x Hx.
    apply Union_IN in Hx. destruct Hx as (Y & HY & Hx).
    apply IN_Sing_EQ in HY. subst Y. exact Hx.
  - apply Inc_intro; [ exact HE | ]. intros x Hx.
    apply IN_Union with (Y := E); [ apply IN_Sing | exact Hx ].
Qed.

(** ** The library's own axioms

    These are the assumptions of the library itself, as opposed to the
    axioms of ZFC, which it proves (see above).  The library assumes propositional and function extensionality,
    quotient types, and constructive indefinite description, from which it
    derives excluded middle; see [zf.utils.axioms]. *)

Print Assumptions Union_Sing_example.
