(** * A set-theoretic semantics for the simply typed λ-calculus

    This tutorial shows how to use the [zf] library to give a _denotational
    semantics in sets_ to a small programming language: the simply typed
    λ-calculus with natural numbers.

    The recipe is the textbook one:

    - a type denotes a set;
    - a term denotes an element of the set its type denotes;
    - a function type denotes the set of _all_ set-theoretic functions between
      two sets, and a λ-abstraction denotes its graph, a set of ordered pairs.

    The library provides the sets.  Because [ZFSet] is a quotient, equality of
    denotations is Rocq's ordinary equality [=], so the equations of the model
    can be used with [rewrite].

    ** Setup

    [ZFSets] is the umbrella module: it exports the type [ZFSet], the
    set-formers, their laws, and the notations ([∈], [⊆], [⟨a, b⟩], [ω], …). *)

Require Import zf.ZFSets.

Open Scope zf_scope.

(** The library declares [natZ : nat -> ZFSet], the embedding of Rocq's numbers
    into [ω], as a coercion.  We ask Rocq to display it, so that the goals below
    distinguish a number from the set that represents it. *)

Set Printing Coercions.

(** ** Well-scoped syntax

    Variables are de Bruijn indices, and the syntax is _well scoped_: the type
    [tm n] contains the terms with at most [n] free variables, so an
    out-of-range index cannot be written down.

    A variable of a term in [tm n] is an element of [fin n], a type with
    exactly [n] elements: [fin 0] is empty, and [fin (S n)] has one more
    element than [fin n]: [var_zero], the most recently bound variable. *)

Fixpoint fin (n : nat) : Type :=
  match n with
  | 0   => False
  | S m => option (fin m)
  end.

Definition var_zero {n : nat} : fin (S n) := None.

(** Everything indexed by the variables in scope — typing contexts, and later
    environments — is a function out of [fin n].  Such a function is extended
    with a value for a new variable by [x .: ρ]. *)

Definition scons {X : Type} {n : nat} (x : X) (ρ : fin n -> X)
  : fin (S n) -> X :=
  fun i => match i with
           | None   => x
           | Some j => ρ j
           end.

Notation "x .: ρ" := (scons x ρ) (at level 55, ρ at level 56, right associativity).

(** Types are the natural numbers and function types. *)

Inductive ty : Type :=
| TNat : ty
| TArr : ty -> ty -> ty.

(** Besides the λ-calculus proper, terms include numeric literals and addition,
    so that programs can compute something.  The body of [lam] has one more
    variable in scope. *)

Inductive tm (n : nat) : Type :=
| var : fin n -> tm n
| lam : ty -> tm (S n) -> tm n
| app : tm n -> tm n -> tm n
| lit : nat -> tm n
| add : tm n -> tm n -> tm n.

Arguments var {n}.
Arguments lam {n}.
Arguments app {n}.
Arguments lit {n}.
Arguments add {n}.

(** A typing context gives a type to each variable in scope. *)

Definition ctx (n : nat) : Type := fin n -> ty.

(** The typing judgement [Γ ⊢ t : A] says that the term [t] has type [A]
    in context [Γ]. *)

Reserved Notation "Γ ⊢ t : A" (at level 70, t at level 99).

Inductive has_type {n : nat} (Γ : ctx n) : tm n -> ty -> Prop :=
| T_var : forall i,
    Γ ⊢ var i : Γ i
| T_lam : forall A B t,
    A .: Γ ⊢ t : B ->
    Γ ⊢ lam A t : TArr A B
| T_app : forall A B t u,
    Γ ⊢ t : TArr A B ->
    Γ ⊢ u : A ->
    Γ ⊢ app t u : B
| T_lit : forall k,
    Γ ⊢ lit k : TNat
| T_add : forall t u,
    Γ ⊢ t : TNat ->
    Γ ⊢ u : TNat ->
    Γ ⊢ add t u : TNat
where "Γ ⊢ t : A" := (has_type Γ t A).

(** ** Types denote sets

    We write [⦉ A ⦊] for the set that the type [A] denotes.

    The type of numbers denotes [ω], the set of natural numbers.  A function
    type denotes a _function space_.  The library's [Pi A B] is the set of
    total functional graphs from a set [A] into a family [B] of sets indexed
    by [A].  The simply typed λ-calculus has no dependency, so we only need
    the case of a constant family, for which the library provides the
    notation [A ⇒ B]. *)

Check (fun A B : ZFSet => eq_refl : A ⇒ B = Pi A (fun _ => B)).

Reserved Notation "⦉ A ⦊" (at level 0, A at level 99).

Fixpoint ty_den (A : ty) : ZFSet :=
  match A with
  | TNat     => ω
  | TArr A B => ⦉ A ⦊ ⇒ ⦉ B ⦊
  end
where "⦉ A ⦊" := (ty_den A).

(** ** Terms denote elements

    An _environment_ gives a value (a set) to each variable in scope.
    Environments are ordinary Rocq functions: only the _values_ of the object
    language live in the set theory, not its syntax or its bookkeeping. *)

Definition env (n : nat) : Type := fin n -> ZFSet.

(** We write [⟦ t ⟧ ρ] for the denotation of the term [t] in the environment
    [ρ].  It is defined by recursion on the term, using the library's
    notations for sets.

    - A variable is looked up in the environment.  Because the syntax is well
      scoped, the lookup is total: no default value is needed.
    - A λ-abstraction denotes its _graph_: the set of pairs [⟨a, b⟩] where
      [a] ranges over the denotation of the argument type and [b] is the
      denotation of the body with [a] bound.  The notation [a ← A ;; F] is the
      indexed union of the sets [F], for [a] in [A].
    - An application applies a graph to an argument: [f [ v ]] (the
      library's [applyFun]) is the [b] such that [⟨v, b⟩ ∈ f].
    - A literal is embedded in [ω] by [natZ], and [+] is the library's
      addition on [ω] ([natZAdd]). *)

Reserved Notation "⟦ t ⟧ ρ" (at level 9, t at level 99, ρ at level 9).

Fixpoint tm_den {n : nat} (t : tm n) (ρ : env n) : ZFSet :=
  match t with
  | var i   => ρ i
  | lam A t => a ← ⦉ A ⦊ ;; {| ⟨ a , ⟦ t ⟧ (a .: ρ) ⟩ |}
  | app t u => (⟦ t ⟧ ρ) [ ⟦ u ⟧ ρ ]
  | lit k   => natZ k
  | add t u => ⟦ t ⟧ ρ + ⟦ u ⟧ ρ
  end
where "⟦ t ⟧ ρ" := (tm_den t ρ).

(** An environment _models_ a context, written [ρ ⊨ Γ], when the value of
    each variable is in the denotation of that variable's type.  Extending both
    with a new variable preserves this. *)

Definition env_den {n : nat} (Γ : ctx n) (ρ : env n) : Prop :=
  forall i, ρ i ∈ ⦉ Γ i ⦊.

Notation "ρ ⊨ Γ" := (env_den Γ ρ) (at level 70).

Lemma env_den_scons : forall n (Γ : ctx n) (ρ : env n) A a,
  ρ ⊨ Γ -> a ∈ ⦉ A ⦊ -> a .: ρ ⊨ A .: Γ.
Proof.
  intros n Γ ρ A a Hρ Ha [i |]; cbn.
  - apply Hρ.
  - exact Ha.
Qed.

(** ** Soundness

    The model is _sound_ for typing: a well-typed term denotes an element of the
    denotation of its type.  Each case is one lemma of the library. *)

Theorem soundness : forall n (Γ : ctx n) t A,
  Γ ⊢ t : A ->
  forall ρ, ρ ⊨ Γ -> ⟦ t ⟧ ρ ∈ ⦉ A ⦊.
Proof.
  induction 1 as [n Γ i | n Γ A B t Ht IH | n Γ A B t u Ht IHt Hu IHu
                 | n Γ k | n Γ t u Ht IHt Hu IHu];
    intros ρ Hρ; cbn [tm_den ty_den].
  - (* Variables: the environment models the context. *)
    apply Hρ.
  - (* Abstractions: a graph [{ ⟨a, g a⟩ | a ∈ A }] is in the function
       space as soon as [g] maps [A] into the codomain. *)
    apply iUnion_graph_mem_pi.
    intros a Ha. apply IH. apply env_den_scons; assumption.
  - (* Applications: applying a member of a function space to a
       member of its domain gives a member of its codomain. *)
    apply applyFun_mem_of_pi with (A := ⦉ A ⦊) (B := fun _ => ⦉ B ⦊).
    + apply IHt. exact Hρ.
    + apply IHu. exact Hρ.
  - (* Literals. *)
    apply natZ_mem_omega.
  - (* Addition: members of [ω] are exactly the numerals [natZ n]. *)
    destruct (In_omega _ (IHt ρ Hρ)) as [k1 <-].
    destruct (In_omega _ (IHu ρ Hρ)) as [k2 <-].
    rewrite natZAdd_natZ. apply natZ_mem_omega.
Qed.

(** ** The β-law

    Applying an abstraction to an argument is the same as evaluating its body in
    an environment extended with the argument.  The statement is an _equation
    between sets_, proved by the fact that applying a graph at a point of its
    domain returns the corresponding value. *)

Lemma beta : forall n A (t : tm (S n)) (u : tm n) (ρ : env n),
  ⟦ u ⟧ ρ ∈ ⦉ A ⦊ ->
  ⟦ app (lam A t) u ⟧ ρ = ⟦ t ⟧ (⟦ u ⟧ ρ .: ρ).
Proof.
  intros n A t u ρ Hu. cbn [tm_den].
  apply applyFun_graph. exact Hu.
Qed.

(** For well-typed programs the side condition follows from soundness. *)

Corollary beta_typed : forall n (Γ : ctx n) A t u ρ,
  Γ ⊢ u : A -> ρ ⊨ Γ ->
  ⟦ app (lam A t) u ⟧ ρ = ⟦ t ⟧ (⟦ u ⟧ ρ .: ρ).
Proof.
  intros n Γ A t u ρ Hu Hρ. apply beta.
  apply soundness with (Γ := Γ); assumption.
Qed.

(** ** Running a program

    Denotations are sets, not Rocq functions, so [Compute] does not evaluate
    them.  Instead we _calculate_ with the equations of the model.  Here is the
    closed program [(λ x. x + 1) 2]; a closed term lives in [tm 0], and its
    context and environment are the empty functions. *)

Definition empty {X : Type} : fin 0 -> X := fun i => match i with end.

Definition example : tm 0 :=
  app (lam TNat (add (var var_zero) (lit 1))) (lit 2).

Lemma example_typed : empty ⊢ example : TNat.
Proof.
  unfold example. eapply T_app.
  - apply T_lam. apply T_add.
    + exact (T_var (TNat .: empty) var_zero).
    + apply T_lit.
  - apply T_lit.
Qed.

Lemma example_den : ⟦ example ⟧ empty = natZ 3.
Proof.
  unfold example.
  rewrite beta by apply natZ_mem_omega.
  cbn [tm_den scons var_zero].
  rewrite natZAdd_natZ.
  reflexivity.
Qed.

(** ** Axioms

    The semantics inherits the axioms of the library: quotient types,
    propositional and function extensionality, and constructive indefinite
    description (see the [README]).  [Print Assumptions] lists them. *)

Print Assumptions soundness.
