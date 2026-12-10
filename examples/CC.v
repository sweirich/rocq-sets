(** * A set-theoretic semantics for the calculus of constructions

    This tutorial gives a _proof-irrelevant_ model of the calculus of
    constructions in sets, and uses it to show that the calculus is
    consistent.  It follows the tutorial on the simply typed λ-calculus
    ([zf.examples.STLC]), and adds what dependent types, polymorphism and
    an impredicative sort of propositions require:

    - types are terms, so there is a single denotation function, and a
      type variable is looked up in the environment like any other;
    - the sort [Prop] denotes the two-element set [{∅, {∅}}] of truth
      values, and the sort [Type] denotes the Grothendieck universe [U0];
    - a product [Π x : A. B] of propositions must again be a truth value,
      however large [A] is.  For this, functions are not represented by
      their graphs but by an encoding due to Aczel.

    ** Setup *)

Require Import zf.ZFSets.
Require Import zf.quot.Universes.
Require zf.utils.axioms.
From Stdlib Require Import FunctionalExtensionality.

Open Scope zf_scope.

(** ** Sets *)

(** *** The sets among the members of a set

    The values of the library are sets, but also natural numbers and
    primitive pairs, which have no members.  Aczel's encoding of functions describes
    a value by its members, so it only makes sense for sets.  We therefore
    read a type [A] as the set [El A] of the _sets_ that are members
    of [A]. *)

Definition El (A : ZFSet) : ZFSet := ⦃ x ∈ A | IsSet x ⦄.

Lemma El_intro : forall x A, x ∈ A -> IsSet x -> x ∈ El A.
Proof. intros x A Hx Hs. apply In_P_Comp; assumption. Qed.

Lemma El_elim : forall x A, x ∈ El A -> x ∈ A.
Proof. intros x A Hx. exact (Inc_IN _ _ _ (Comp_Inc _ _) Hx). Qed.

Lemma El_IsSet : forall x A, x ∈ El A -> IsSet x.
Proof. intros x A Hx. exact (In_Comp_P _ _ _ Hx). Qed.

Lemma empty_ext : forall X, IsSet X -> (forall z, ~ z ∈ X) -> X = ∅.
Proof.
  intros X HX Hno. apply set_ext_mem; [ exact HX | typeclasses eauto | ].
  intros z; split; intro Hz.
  - destruct (Hno z Hz).
  - destruct (not_In_Empty z Hz).
Qed.

(** *** Functions, after Aczel

    The function [f] with domain [A] is represented by the set of pairs
    [⟨x, y⟩] where [y] is a _member_ of [f x], instead of the pairs
    [⟨x, f x⟩] of its graph.  Application collects the members back. *)

Definition cc_lam (A : ZFSet) (f : ZFSet -> ZFSet) : ZFSet :=
  x ← El A ;; y ← f x ;; {| ⟨ x , y ⟩ |}.

Definition cc_app (h a : ZFSet) : ZFSet :=
  ⦃ y ∈ rng h | ⟨ a , y ⟩ ∈ h ⦄.

Lemma in_cc_lam : forall A f a y,
  ⟨ a , y ⟩ ∈ cc_lam A f <-> a ∈ El A /\ y ∈ f a.
Proof.
  intros A f a y; split.
  - intros H. apply iUnion_IN in H. destruct H as (x & Hx & H).
    apply iUnion_IN in H. destruct H as (y' & Hy' & H).
    apply IN_Sing_EQ in H.
    rewrite (Couple_inj_left _ _ _ _ H), (Couple_inj_right _ _ _ _ H).
    split; assumption.
  - intros [Ha Hy].
    apply IN_iUnion with (y := a); [ exact Ha | ].
    apply IN_iUnion with (y := y); [ exact Hy | ].
    apply IN_Sing.
Qed.

Lemma cc_lam_pairs : forall A f p,
  p ∈ cc_lam A f -> exists x y, p = ⟨ x , y ⟩ /\ x ∈ El A /\ y ∈ f x.
Proof.
  intros A f p H. apply iUnion_IN in H. destruct H as (x & Hx & H).
  apply iUnion_IN in H. destruct H as (y & Hy & H).
  apply IN_Sing_EQ in H. exists x, y. repeat split; assumption.
Qed.

Lemma in_cc_app : forall h a y, y ∈ cc_app h a <-> ⟨ a , y ⟩ ∈ h.
Proof.
  intros h a y; split.
  - intros H. exact (In_Comp_P _ _ _ H).
  - intros H. apply In_P_Comp; [ apply rng_intro with (a := a) | ]; exact H.
Qed.

(** The β-law.  The result [f a] must be a set: the encoding only records
    its members. *)

Lemma cc_beta : forall A f a,
  a ∈ El A -> IsSet (f a) -> cc_app (cc_lam A f) a = f a.
Proof.
  intros A f a Ha Hs.
  apply set_ext_mem; [ typeclasses eauto | exact Hs | ].
  intros z. rewrite in_cc_app, in_cc_lam. tauto.
Qed.

(** An encoded function only depends on the values of [f] on its
    domain. *)

Lemma cc_lam_ext : forall A f f',
  (forall x, x ∈ El A -> f x = f' x) -> cc_lam A f = cc_lam A f'.
Proof.
  intros A f f' Hf.
  apply set_ext_mem; [ typeclasses eauto | typeclasses eauto | ].
  intros p; split; intros Hp;
    apply cc_lam_pairs in Hp; destruct Hp as (x & y & -> & Hx & Hy);
    apply in_cc_lam; split; try exact Hx.
  - rewrite <- (Hf x Hx). exact Hy.
  - rewrite (Hf x Hx). exact Hy.
Qed.

(** The point of the encoding: a function whose values are all empty is
    itself the empty set, whatever its domain. *)

Lemma cc_lam_empty : forall A f,
  (forall x, x ∈ El A -> f x = ∅) -> cc_lam A f = ∅.
Proof.
  intros A f Hf. apply empty_ext; [ typeclasses eauto | ].
  intros p Hp. apply cc_lam_pairs in Hp. destruct Hp as (x & y & _ & Hx & Hy).
  rewrite (Hf x Hx) in Hy. exact (not_In_Empty y Hy).
Qed.

(** *** Dependent products

    The product of a family [B] of sets over [A] is the set of the
    encodings of the functions that map each [x] in [A] to a member of
    [B x].  We obtain it from the library's space [Pi] of functional
    graphs, by re-encoding each graph [g]. *)

Definition cc_prod (A : ZFSet) (B : ZFSet -> ZFSet) : ZFSet :=
  g ← Pi (El A) (fun x => El (B x)) ;; {| cc_lam A (fun x => g [ x ]) |}.

Lemma cc_prod_intro : forall A B f,
  (forall x, x ∈ El A -> f x ∈ El (B x)) -> cc_lam A f ∈ cc_prod A B.
Proof.
  intros A B f Hf. unfold cc_prod.
  apply IN_iUnion with (y := x ← El A ;; {| ⟨ x , f x ⟩ |}).
  - apply iUnion_graph_mem_pi. exact Hf.
  - replace (cc_lam A f)
      with (cc_lam A (fun x => (x ← El A ;; {| ⟨ x , f x ⟩ |}) [ x ])).
    + apply IN_Sing.
    + apply cc_lam_ext. intros x Hx. apply applyFun_graph. exact Hx.
Qed.

Lemma cc_prod_inv : forall A B h,
  h ∈ cc_prod A B ->
  exists g, g ∈ Pi (El A) (fun x => El (B x))
            /\ h = cc_lam A (fun x => g [ x ]).
Proof.
  intros A B h H. apply iUnion_IN in H. destruct H as (g & Hg & H).
  exists g. split; [ exact Hg | exact (IN_Sing_EQ _ _ H) ].
Qed.

Lemma cc_prod_app : forall A B h a,
  h ∈ cc_prod A B -> a ∈ El A -> cc_app h a ∈ El (B a).
Proof.
  intros A B h a Hh Ha.
  destruct (cc_prod_inv _ _ _ Hh) as (g & Hg & ->).
  pose proof (applyFun_mem_of_pi _ _ g a Hg Ha) as Hga.
  rewrite cc_beta; [ exact Hga | exact Ha | exact (El_IsSet _ _ Hga) ].
Qed.

Lemma cc_prod_ext : forall A A' B B',
  A = A' -> (forall x, x ∈ El A -> B x = B' x) -> cc_prod A B = cc_prod A' B'.
Proof.
  intros A A' B B' <- HB. unfold cc_prod.
  rewrite (Pi_ext (El A) (fun x => El (B x)) (fun x => El (B' x))).
  - reflexivity.
  - intros x Hx. rewrite (HB x Hx). reflexivity.
Qed.

(** *** Propositions

    A proposition denotes a truth value: the empty set (false, no proof)
    or the singleton [{∅}] (true, with a single proof [∅]). *)

Definition props : ZFSet := {| ∅ ; {| ∅ |} |}.

Lemma in_props_mem : forall P x, P ∈ props -> x ∈ P -> x = ∅.
Proof.
  intros P x HP Hx. destruct (Paire_IN _ _ _ HP) as [-> | ->].
  - destruct (not_In_Empty x Hx).
  - exact (IN_Sing_EQ _ _ Hx).
Qed.

(** _Impredicativity_: a product of propositions is a proposition,
    whatever the domain.  All its members are functions with empty
    values, so they are all the empty set: the product has at most one
    member.  Deciding whether it has one uses excluded middle. *)

Lemma cc_prod_prop : forall A B,
  (forall x, x ∈ El A -> B x ∈ props) -> cc_prod A B ∈ props.
Proof.
  intros A B HB.
  assert (Hmem : forall h, h ∈ cc_prod A B -> h = ∅).
  { intros h Hh. destruct (cc_prod_inv _ _ _ Hh) as (g & Hg & ->).
    apply cc_lam_empty. intros x Hx.
    apply in_props_mem with (P := B x); [ exact (HB x Hx) | ].
    exact (El_elim _ _ (applyFun_mem_of_pi _ _ g x Hg Hx)). }
  destruct (axioms.excluded_middle_informative (exists h, h ∈ cc_prod A B))
    as [[h Hh] | Hno].
  - replace (cc_prod A B) with {| ∅ |}; [ apply IN_Paire_right | ].
    apply set_ext_mem; [ typeclasses eauto | typeclasses eauto | ].
    intros z; split; intros Hz.
    + apply IN_Sing_EQ in Hz. subst z. rewrite <- (Hmem h Hh). exact Hh.
    + rewrite (Hmem z Hz). apply IN_Sing.
  - replace (cc_prod A B) with ∅; [ apply IN_Paire_left | ].
    symmetry. apply empty_ext; [ typeclasses eauto | ].
    intros z Hz. apply Hno. exists z. exact Hz.
Qed.

(** *** Smallness

    The universe [U0] contains the set of truth values and is closed
    under products. *)

Lemma props_small : props ∈ U0.
Proof.
  apply Paire_small; [ | apply Sing_small ]; apply Empty_small.
Qed.

Lemma El_small : forall A, A ∈ U0 -> El A ∈ U0.
Proof. intros A HA. exact (small_of_Inc _ _ (Comp_Inc _ _) HA). Qed.

Lemma cc_prod_small : forall A B,
  A ∈ U0 -> (forall x, x ∈ El A -> B x ∈ U0) -> cc_prod A B ∈ U0.
Proof.
  intros A B HA HB. unfold cc_prod. apply iUnion_U0.
  - apply U0_Pi; [ exact (El_small _ HA) | ].
    intros x Hx. exact (El_small _ (HB x Hx)).
  - intros g Hg. apply Sing_small. unfold cc_lam.
    apply iUnion_U0; [ exact (El_small _ HA) | ]. intros x Hx.
    assert (Hgx : g [ x ] ∈ U0).
    { apply U0_transitive with (Y := B x); [ | exact (HB x Hx) ].
      exact (El_elim _ _ (applyFun_mem_of_pi _ _ g x Hg Hx)). }
    apply iUnion_U0; [ exact Hgx | ]. intros y Hy.
    apply Sing_small, Couple_small.
    + exact (U0_transitive _ _ (El_elim _ _ Hx) HA).
    + exact (U0_transitive _ _ Hy Hgx).
Qed.

(** ** Well-scoped syntax

    As in the previous tutorial, [tm n] is the type of terms with at most
    [n] free variables, which are elements of [fin n]. *)

Fixpoint fin (n : nat) : Type :=
  match n with
  | 0   => False
  | S m => option (fin m)
  end.

Definition var_zero {n : nat} : fin (S n) := None.
Definition shift {n : nat} : fin n -> fin (S n) := Some.

Definition scons {X : Type} {n : nat} (x : X) (ρ : fin n -> X)
  : fin (S n) -> X :=
  fun i => match i with
           | None   => x
           | Some j => ρ j
           end.

Notation "x .: ρ" := (scons x ρ) (at level 55, ρ at level 56, right associativity).

Definition empty {X : Type} : fin 0 -> X := fun i => match i with end.

(** There are two sorts: [prop], the sort of propositions, and [type],
    the sort of [prop] and of the other kinds.  Types and terms form a
    single syntactic class; [pi A B] and [lam A t] bind a variable in [B]
    and [t]. *)

Inductive sort : Type := prop | type.

Inductive tm (n : nat) : Type :=
| var : fin n -> tm n
| srt : sort -> tm n
| pi  : tm n -> tm (S n) -> tm n
| lam : tm n -> tm (S n) -> tm n
| app : tm n -> tm n -> tm n.

Arguments var {n}.
Arguments srt {n}.
Arguments pi {n}.
Arguments lam {n}.
Arguments app {n}.

(** *** Renaming and substitution

    Dependent types mention terms, so the typing rules need substitution.
    A renaming maps variables to variables, a substitution maps them to
    terms; both are extended when they go under a binder. *)

Fixpoint ren {n m : nat} (ξ : fin n -> fin m) (t : tm n) : tm m :=
  match t with
  | var i   => var (ξ i)
  | srt s   => srt s
  | pi A B  => pi (ren ξ A) (ren (var_zero .: fun i => shift (ξ i)) B)
  | lam A t => lam (ren ξ A) (ren (var_zero .: fun i => shift (ξ i)) t)
  | app t u => app (ren ξ t) (ren ξ u)
  end.

Definition up {n m : nat} (σ : fin n -> tm m) : fin (S n) -> tm (S m) :=
  var var_zero .: fun i => ren shift (σ i).

Fixpoint subst {n m : nat} (σ : fin n -> tm m) (t : tm n) : tm m :=
  match t with
  | var i   => σ i
  | srt s   => srt s
  | pi A B  => pi (subst σ A) (subst (up σ) B)
  | lam A t => lam (subst σ A) (subst (up σ) t)
  | app t u => app (subst σ t) (subst σ u)
  end.

(** [subst1 t u] replaces the most recently bound variable of [t]
    by [u]. *)

Definition subst1 {n : nat} (t : tm (S n)) (u : tm n) : tm n :=
  subst (u .: var) t.

(** ** Typing

    A context gives a type to each variable in scope.  These types may
    themselves mention the variables in scope, so extending a context
    with a new variable weakens every type in it. *)

Definition ctx (n : nat) : Type := fin n -> tm n.

Definition ctx_cons {n : nat} (Γ : ctx n) (A : tm n) : ctx (S n) :=
  fun i => ren shift ((A .: Γ) i).

Notation "Γ ▹ A" := (ctx_cons Γ A) (at level 58, left associativity).

(** The typing judgement [Γ ⊢ t : A] is defined together with
    _conversion_ [Γ ⊢ t ≡ u], the equational theory of terms, because a
    term of type [A] also has every type convertible to [A].

    The products are those of the calculus of constructions: the domain
    and the codomain of [pi A B] may each be of either sort, and the
    product has the sort of its codomain.  In particular [pi (srt prop) B]
    is a proposition when [B] is: propositions may quantify over all
    propositions.

    Conversion is typed: the β-rule requires the argument to have the type
    of the bound variable.  This is what makes it sound in sets, where a
    function is only defined on its domain. *)

Reserved Notation "Γ ⊢ t : A" (at level 70, t at level 99).
Reserved Notation "Γ ⊢ t ≡ u" (at level 70, t at level 99).

Inductive has_type : forall n, ctx n -> tm n -> tm n -> Prop :=
| T_var : forall n (Γ : ctx n) i,
    Γ ⊢ var i : Γ i
| T_prop : forall n (Γ : ctx n),
    Γ ⊢ srt prop : srt type
| T_pi : forall n (Γ : ctx n) A B s1 s2,
    Γ ⊢ A : srt s1 ->
    Γ ▹ A ⊢ B : srt s2 ->
    Γ ⊢ pi A B : srt s2
| T_lam : forall n (Γ : ctx n) A B t s,
    Γ ⊢ pi A B : srt s ->
    Γ ▹ A ⊢ t : B ->
    Γ ⊢ lam A t : pi A B
| T_app : forall n (Γ : ctx n) A B t u,
    Γ ⊢ t : pi A B ->
    Γ ⊢ u : A ->
    Γ ⊢ app t u : subst1 B u
| T_conv : forall n (Γ : ctx n) A B t,
    Γ ⊢ t : A ->
    Γ ⊢ A ≡ B ->
    Γ ⊢ t : B

with conv : forall n, ctx n -> tm n -> tm n -> Prop :=
| E_refl : forall n (Γ : ctx n) t,
    Γ ⊢ t ≡ t
| E_sym : forall n (Γ : ctx n) t u,
    Γ ⊢ t ≡ u ->
    Γ ⊢ u ≡ t
| E_trans : forall n (Γ : ctx n) t u v,
    Γ ⊢ t ≡ u ->
    Γ ⊢ u ≡ v ->
    Γ ⊢ t ≡ v
| E_beta : forall n (Γ : ctx n) A t u,
    Γ ⊢ u : A ->
    Γ ⊢ app (lam A t) u ≡ subst1 t u
| E_pi : forall n (Γ : ctx n) A A' B B',
    Γ ⊢ A ≡ A' ->
    Γ ▹ A ⊢ B ≡ B' ->
    Γ ⊢ pi A B ≡ pi A' B'
| E_lam : forall n (Γ : ctx n) A A' t t',
    Γ ⊢ A ≡ A' ->
    Γ ▹ A ⊢ t ≡ t' ->
    Γ ⊢ lam A t ≡ lam A' t'
| E_app : forall n (Γ : ctx n) t t' u u',
    Γ ⊢ t ≡ t' ->
    Γ ⊢ u ≡ u' ->
    Γ ⊢ app t u ≡ app t' u'

where "Γ ⊢ t : A" := (has_type _ Γ t A)
  and "Γ ⊢ t ≡ u" := (conv _ Γ t u).

Scheme has_type_mut := Minimality for has_type Sort Prop
  with conv_mut := Minimality for conv Sort Prop.
Combined Scheme typing_ind from has_type_mut, conv_mut.

(** ** Terms denote sets

    An environment gives a value to each variable in scope.  We write
    [⟦ t ⟧ ρ] for the denotation of the term [t] in the environment [ρ].

    - The sort [prop] denotes the set of truth values, and the sort
      [type] denotes the universe [U0].
    - A product type denotes a product of sets: the family is the
      denotation of the codomain, as a function of the value of the bound
      variable.
    - Abstraction and application are those of Aczel's encoding. *)

Definition env (n : nat) : Type := fin n -> ZFSet.

Definition sort_den (s : sort) : ZFSet :=
  match s with
  | prop => props
  | type => U0
  end.

Reserved Notation "⟦ t ⟧ ρ" (at level 9, t at level 99, ρ at level 9).

Fixpoint den {n : nat} (t : tm n) (ρ : env n) : ZFSet :=
  match t with
  | var i   => ρ i
  | srt s   => sort_den s
  | pi A B  => cc_prod (⟦ A ⟧ ρ) (fun a => ⟦ B ⟧ (a .: ρ))
  | lam A t => cc_lam (⟦ A ⟧ ρ) (fun a => ⟦ t ⟧ (a .: ρ))
  | app t u => cc_app (⟦ t ⟧ ρ) (⟦ u ⟧ ρ)
  end
where "⟦ t ⟧ ρ" := (den t ρ).

(** Every term denotes a set, as long as the variables do. *)

Lemma den_IsSet : forall n (t : tm n) (ρ : env n),
  (forall i, IsSet (ρ i)) -> IsSet (⟦ t ⟧ ρ).
Proof.
  intros n t ρ Hρ. destruct t as [i | [|] | A B | A t | t u]; cbn.
  - apply Hρ.
  - unfold props. typeclasses eauto.
  - typeclasses eauto.
  - unfold cc_prod. typeclasses eauto.
  - unfold cc_lam. typeclasses eauto.
  - unfold cc_app. typeclasses eauto.
Qed.

(** *** Renaming and substitution, semantically

    The denotation of a renamed term is the denotation of the term in the
    renamed environment, and the denotation of a substituted term is its
    denotation in the environment of the denotations of the substituted
    terms. *)

Lemma den_ren : forall n (t : tm n) m (ξ : fin n -> fin m) (ρ : env m),
  ⟦ ren ξ t ⟧ ρ = ⟦ t ⟧ (fun i => ρ (ξ i)).
Proof.
  induction t as [n i | n s | n A IHA B IHB | n A IHA t IHt | n t IHt u IHu];
    intros m ξ ρ; cbn.
  - reflexivity.
  - reflexivity.
  - rewrite IHA. f_equal. extensionality a. rewrite IHB.
    f_equal. extensionality i. destruct i; reflexivity.
  - rewrite IHA. f_equal. extensionality a. rewrite IHt.
    f_equal. extensionality i. destruct i; reflexivity.
  - rewrite IHt, IHu. reflexivity.
Qed.

Lemma den_subst : forall n (t : tm n) m (σ : fin n -> tm m) (ρ : env m),
  ⟦ subst σ t ⟧ ρ = ⟦ t ⟧ (fun i => ⟦ σ i ⟧ ρ).
Proof.
  induction t as [n i | n s | n A IHA B IHB | n A IHA t IHt | n t IHt u IHu];
    intros m σ ρ; cbn.
  - reflexivity.
  - reflexivity.
  - rewrite IHA. f_equal. extensionality a. rewrite IHB.
    f_equal. extensionality i. destruct i; cbn.
    + apply den_ren.
    + reflexivity.
  - rewrite IHA. f_equal. extensionality a. rewrite IHt.
    f_equal. extensionality i. destruct i; cbn.
    + apply den_ren.
    + reflexivity.
  - rewrite IHt, IHu. reflexivity.
Qed.

Lemma den_subst1 : forall n (t : tm (S n)) (u : tm n) (ρ : env n),
  ⟦ subst1 t u ⟧ ρ = ⟦ t ⟧ (⟦ u ⟧ ρ .: ρ).
Proof.
  intros n t u ρ. unfold subst1. rewrite den_subst.
  f_equal. extensionality i. destruct i; reflexivity.
Qed.

(** ** Soundness

    An environment _models_ a context, written [ρ ⊨ Γ], when the value of
    each variable is a set in the denotation of that variable's type. *)

Definition env_den {n : nat} (Γ : ctx n) (ρ : env n) : Prop :=
  forall i, ρ i ∈ El (⟦ Γ i ⟧ ρ).

Notation "ρ ⊨ Γ" := (env_den Γ ρ) (at level 70).

Lemma env_den_cons : forall n (Γ : ctx n) (ρ : env n) A a,
  ρ ⊨ Γ -> a ∈ El (⟦ A ⟧ ρ) -> a .: ρ ⊨ Γ ▹ A.
Proof.
  intros n Γ ρ A a Hρ Ha [i |]; unfold ctx_cons; cbn; rewrite den_ren.
  - apply Hρ.
  - exact Ha.
Qed.

Lemma env_den_IsSet : forall n (Γ : ctx n) (ρ : env n),
  ρ ⊨ Γ -> forall i, IsSet (ρ i).
Proof. intros n Γ ρ Hρ i. exact (El_IsSet _ _ (Hρ i)). Qed.

(** The model is sound: a well-typed term denotes a member of the
    denotation of its type, and convertible terms have the same
    denotation.  The two statements are proved together, by induction on
    the derivations. *)

Theorem soundness :
  (forall n (Γ : ctx n) t A,
     Γ ⊢ t : A -> forall ρ, ρ ⊨ Γ -> ⟦ t ⟧ ρ ∈ El (⟦ A ⟧ ρ))
  /\
  (forall n (Γ : ctx n) t u,
     Γ ⊢ t ≡ u -> forall ρ, ρ ⊨ Γ -> ⟦ t ⟧ ρ = ⟦ u ⟧ ρ).
Proof.
  apply typing_ind.
  - (* Variables: the environment models the context. *)
    intros n Γ i ρ Hρ. apply Hρ.
  - (* [prop] is a small set. *)
    intros n Γ ρ Hρ. apply El_intro; [ exact props_small | ].
    unfold props. typeclasses eauto.
  - (* Products.  A product of propositions is a proposition; a product
       of small sets is small. *)
    intros n Γ A B s1 s2 _ IHA _ IHB ρ Hρ. cbn [den].
    assert (HB : forall a, a ∈ El (⟦ A ⟧ ρ) -> ⟦ B ⟧ (a .: ρ) ∈ sort_den s2).
    { intros a Ha. apply El_elim. apply IHB. apply env_den_cons; assumption. }
    apply El_intro; [ | unfold cc_prod; typeclasses eauto ].
    destruct s2; cbn [sort_den] in *.
    + apply cc_prod_prop. exact HB.
    + apply cc_prod_small; [ | exact HB ].
      pose proof (El_elim _ _ (IHA ρ Hρ)) as HA.
      destruct s1; cbn [sort_den] in HA.
      * exact (U0_transitive _ _ HA props_small).
      * exact HA.
  - (* Abstractions. *)
    intros n Γ A B t s _ _ _ IHt ρ Hρ. cbn [den].
    apply El_intro; [ | unfold cc_lam; typeclasses eauto ].
    apply cc_prod_intro. intros a Ha. apply IHt. apply env_den_cons; assumption.
  - (* Applications: the type of the result is the codomain, at the value
       of the argument. *)
    intros n Γ A B t u _ IHt _ IHu ρ Hρ. cbn [den]. rewrite den_subst1.
    apply cc_prod_app with (A := ⟦ A ⟧ ρ) (B := fun a => ⟦ B ⟧ (a .: ρ)).
    + exact (El_elim _ _ (IHt ρ Hρ)).
    + exact (IHu ρ Hρ).
  - (* Conversion: convertible types denote the same set. *)
    intros n Γ A B t _ IHt _ IHAB ρ Hρ.
    rewrite <- (IHAB ρ Hρ). exact (IHt ρ Hρ).
  - (* Reflexivity, symmetry, transitivity. *)
    intros n Γ t ρ Hρ. reflexivity.
  - intros n Γ t u _ IH ρ Hρ. symmetry. exact (IH ρ Hρ).
  - intros n Γ t u v _ IH1 _ IH2 ρ Hρ.
    rewrite (IH1 ρ Hρ). exact (IH2 ρ Hρ).
  - (* The β-rule: the argument is in the domain of the function. *)
    intros n Γ A t u _ IHu ρ Hρ. cbn [den]. rewrite den_subst1.
    apply cc_beta; [ exact (IHu ρ Hρ) | ].
    apply den_IsSet. intros [i |]; cbn.
    + exact (env_den_IsSet _ _ _ Hρ i).
    + exact (El_IsSet _ _ (IHu ρ Hρ)).
  - (* Congruence rules. *)
    intros n Γ A A' B B' _ IHA _ IHB ρ Hρ. cbn [den].
    apply cc_prod_ext; [ exact (IHA ρ Hρ) | ].
    intros a Ha. apply IHB. apply env_den_cons; assumption.
  - intros n Γ A A' t t' _ IHA _ IHt ρ Hρ. cbn [den].
    rewrite <- (IHA ρ Hρ). apply cc_lam_ext.
    intros a Ha. apply IHt. apply env_den_cons; assumption.
  - intros n Γ t t' u u' _ IHt _ IHu ρ Hρ. cbn [den].
    rewrite (IHt ρ Hρ), (IHu ρ Hρ). reflexivity.
Qed.

Corollary soundness_typing : forall n (Γ : ctx n) t A,
  Γ ⊢ t : A -> forall ρ, ρ ⊨ Γ -> ⟦ t ⟧ ρ ∈ El (⟦ A ⟧ ρ).
Proof. destruct soundness as [H _]. exact H. Qed.

(** ** An example: the polymorphic identity

    The term [λ X : prop. λ x : X. x] has type [Π X : prop. Π x : X. X]:
    its first argument is a proposition, which is also the type of its
    second argument. *)

Definition poly_id : tm 0 :=
  lam (srt prop) (lam (var var_zero) (var var_zero)).

Definition poly_id_ty : tm 0 :=
  pi (srt prop) (pi (var var_zero) (var (shift var_zero))).

Lemma poly_id_ty_typed : empty ⊢ poly_id_ty : srt prop.
Proof.
  unfold poly_id_ty.
  apply T_pi with (s1 := type); [ apply T_prop | ].
  apply T_pi with (s1 := prop).
  - exact (T_var _ (empty ▹ srt prop) var_zero).
  - exact (T_var _ (empty ▹ srt prop ▹ var var_zero) (shift var_zero)).
Qed.

Lemma poly_id_typed : empty ⊢ poly_id : poly_id_ty.
Proof.
  unfold poly_id, poly_id_ty.
  apply T_lam with (s := prop); [ exact poly_id_ty_typed | ].
  apply T_lam with (s := prop).
  - apply T_pi with (s1 := prop).
    + exact (T_var _ (empty ▹ srt prop) var_zero).
    + exact (T_var _ (empty ▹ srt prop ▹ var var_zero) (shift var_zero)).
  - exact (T_var _ (empty ▹ srt prop ▹ var var_zero) var_zero).
Qed.

(** ** Consistency

    The proposition [Π X : prop. X] says that every proposition has a
    proof.  It denotes the empty set: a member would be a function
    giving, in particular, a member of the false proposition [∅]. *)

Definition falsity : tm 0 := pi (srt prop) (var var_zero).

Lemma falsity_den : forall ρ, ⟦ falsity ⟧ ρ = ∅.
Proof.
  intros ρ. apply empty_ext; [ cbn; unfold cc_prod; typeclasses eauto | ].
  intros h Hh. cbn in Hh.
  destruct (cc_prod_inv _ _ _ Hh) as (g & Hg & _).
  assert (H0 : ∅ ∈ El props).
  { apply El_intro; [ apply IN_Paire_left | typeclasses eauto ]. }
  pose proof (applyFun_mem_of_pi _ _ g ∅ Hg H0) as Hg0.
  exact (not_In_Empty _ (El_elim _ _ Hg0)).
Qed.

(** Since a closed term of type [falsity] would denote a member of the
    empty set, there is none: the calculus of constructions is
    consistent. *)

Theorem consistency : forall t : tm 0, ~ (empty ⊢ t : falsity).
Proof.
  intros t Ht.
  assert (Hρ : (empty : env 0) ⊨ empty) by (intros []).
  pose proof (soundness_typing _ _ _ _ Ht empty Hρ) as H.
  rewrite falsity_den in H.
  exact (not_In_Empty _ (El_elim _ _ H)).
Qed.

(** ** Axioms

    The model uses the axioms of the library (see the [README]); excluded
    middle, which it uses to show that a product of propositions is a
    truth value, is derived from them. *)

Print Assumptions consistency.
