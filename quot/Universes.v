(** * Universes.v — a universe-polymorphic family of Grothendieck universes.

    The universe layer of the [zf] library, split out from the general set
    theory: a set [Univ@{i}] for every Rocq universe level [i] below the
    library's own level, the closure lemmas that say each one is closed
    under the set-formers — the material a model needs to read a _type_ as
    a small set — and the two named instances [U0 ∈ U1].

    _Universe polymorphism._  [ZFSet] itself is one type, at the single
    monomorphic level [ulib] (declared in [EnsDefs.v]).  The universes
    inside it, however, form a family indexed by a Rocq universe level:

    - [Univ@{i}], for any level [i < ulib], is the set of the sets that
      can be built at level [i];
    - every closure lemma ([Univ_transitive], [Univ_Power], [Univ_iUnion],
      [Univ_Pi], …) is proved once, polymorphically in [i];
    - [Univ_in_Univ@{i j}] gives the tower: [Univ@{i} ∈ Univ@{j}] whenever
      [i < j].

    The file names two instances, at the monomorphic levels [u0 < u1]:
    [U0 := Univ@{u0}] and [U1 := Univ@{u1}], so that [U0 ∈ U1].  A third
    universe takes three lines:

<<
    Universe u2.
    Definition U2 : ZFSet := Univ@{u2}.
    Lemma U1_in_U2 : U1 ∈ U2.  Proof. exact Univ_in_Univ@{u1 u2}. Qed.
>>

    and every [Univ] lemma then applies to [U2] as it stands.  Rocq
    records the constraints these commands need ([u2 < ulib], [u1 < u2])
    and rejects any later use that contradicts them, such as [U2 ∈ U1].

    The levels are Rocq universe levels, so one cannot quantify over them
    inside the logic: there are as many universes as one declares, but no
    function [nat -> ZFSet] enumerating them.

    For convenience the lemmas are also stated under their own names for
    [U0] and for [U1] ([Paire_small] / [Paire_U1], [U0_Pi] / [U1_Pi], …);
    see the last section.  These are instances, not separate proofs.

    Like the rest of the set theory, this module is re-exported by
    [ZFSets.v]. *)

Require zf.zfc.Sets.
Require zf.zfc.Axioms.
Require zf.zfc.Cartesian.
Require zf.zfc.Omega.
Require zf.zfc.Hierarchy.

Import zf.zfc.Sets.
Import zf.zfc.Axioms.
Import zf.zfc.Cartesian.
Import zf.zfc.Omega.
Import zf.zfc.Hierarchy.

(* [EnsDefs] is imported (not just required) for the universe name [ulib],
   which it declares; the [ZFSet] layers are imported after it, so the ZFSet-level
   names and notations shadow the [Ens]-level ones. *)
Require Import logic.classical.
Require Import EnsDefs.
Require EnsLib.
Require EnsNat.


(* The layers of the set theory, imported one by one: the umbrella
   [ZFSets] re-exports this file, so importing it here would cycle. *)
Require Import ZFSetCore.
Require Import ZFDefs.
Require Import ZFNotation.
Require Import ZFSetFacts.
Require Import Foundation.
Require Import Diagonal.
Require Import Projections.
Require Import PiFacts.

(* ================================================================== *)
(** * Preliminaries *)
(* ================================================================== *)

(** The two named levels.  ([Hierarchy.injp] and [Hierarchy.Univ] are the
    polymorphic injection [Ens@{i} -> Ens@{j}] and the [Ens@{j}]-level set
    of all [Ens@{i}] sets, from [zf.zfc.Hierarchy].) *)
Universe u0 u1.
Constraint u0 < u1, u1 < ulib.

(** The product is the replacement of the couples over the two factors. *)
Lemma Prod_eq_iUnion : forall A B : ZFSet,
  Prod A B = iUnion A (fun a => iUnion B (fun b => Sing (Couple a b))).
Proof.
  intros A B. apply set_ext; inc_def; intros y Hy.
  - apply IN_Prod_EX in Hy. destruct Hy as [a [b [Ha [Hb Heq]]]]. subst y.
    apply IN_iUnion with a; [ exact Ha | ].
    apply IN_iUnion with b; [ exact Hb | apply IN_Sing ].
  - apply iUnion_IN in Hy. destruct Hy as [a [Ha Hy]].
    apply iUnion_IN in Hy. destruct Hy as [b [Hb Hy]].
    apply IN_Sing_EQ in Hy. subst y. apply Couple_IN_Prod; assumption.
Qed.

Set Universe Polymorphism.

(** Injecting in two steps is injecting in one. *)
Lemma injp_injp@{i j k +} : forall E : Sets.Ens@{i},
  EQ (Hierarchy.injp@{i k} E) (Hierarchy.injp@{j k} (Hierarchy.injp@{i j} E)).
Proof.
  induction E as [n | a IHa b IHb | A f IH]; simpl.
  - reflexivity.
  - split; assumption.
  - split; intro a; exists a; apply IH.
Qed.

(* ================================================================== *)
(** * The universe [Univ@{i}] *)
(* ================================================================== *)

Section Univ.

(** Everything in this section is polymorphic in the level [i]. *)
Universe i.
Constraint i < ulib.

(** [Univ] collects every [i]-level set, gathered at the library's level.
    It behaves like a Grothendieck universe: it is transitive and closed
    under the set-formers, so it models an (uncountable, strongly)
    inaccessible stage of the cumulative hierarchy. *)
Definition Univ : ZFSet := mk Hierarchy.Univ@{i ulib}.

(** [Univ] is a set (the quotient of a [sup]). *)
#[global] Instance IsSet_Univ : IsSet Univ.
Proof. unfold Univ. rewrite IsSet_mk. exact I. Qed.

(** ** Membership, below the quotient

    The witness type [Ens@{i}] and its injection live _below_ the
    quotient, so an [i]-level set appears on [ZFSet] as [mk (injp E)]. *)

Lemma Univ_intro : forall E : Sets.Ens@{i}, In (mk (Hierarchy.injp@{i ulib} E)) Univ.
Proof.
  intro E. unfold Univ, mk. rewrite In_mk.
  unfold Hierarchy.Univ, IN. exists E. apply EQ_refl.
Qed.

Lemma Univ_inv :
  forall X : ZFSet, In X Univ ->
    exists E : Sets.Ens@{i}, X = mk (Hierarchy.injp@{i ulib} E).
Proof.
  intro X. pattern X; apply quot_ind. intros eX.
  unfold Univ, mk. rewrite In_mk. intro H.
  destruct (Hierarchy.IN_Univ_small eX H) as [E' HE'].
  exists E'. apply mk_eq. exact HE'.
Qed.

(** ** Closure under the set-formers

    Each lemma lifts the corresponding closure theorem of
    [zf.zfc.Hierarchy] across the quotient. *)

(** [Univ] is transitive: a member of a member of [Univ] is again in [Univ]. *)
Lemma Univ_transitive :
  forall X Y : ZFSet, In X Y -> In Y Univ -> In X Univ.
Proof.
  intros X Y. pattern X; apply quot_ind. intros eX.
  pattern Y; apply quot_ind. intros eY.
  unfold Univ, mk. rewrite !In_mk.
  apply Hierarchy.Univ_transitive.
Qed.

(** [Univ] is closed under power sets — the strong-inaccessibility clause. *)
Lemma Univ_Power :
  forall X : ZFSet, In X Univ -> In (Power X) Univ.
Proof.
  intro X. pattern X; apply quot_ind. intros eX. fold (mk eX).
  unfold Univ. rewrite Power_mk. unfold mk. rewrite !In_mk.
  apply Hierarchy.Univ_closed_Power.
Qed.

Lemma Univ_Empty : In Empty Univ.
Proof.
  unfold Empty, Univ. rewrite In_mk.
  unfold Hierarchy.Univ, IN. exists Vide.
  apply EQ_sym. apply Hierarchy.injp_Vide.
Qed.

Lemma Univ_Union : forall X : ZFSet, In X Univ -> In (Union X) Univ.
Proof.
  intro X. pattern X; apply quot_ind. intros eX. fold (mk eX).
  unfold Univ. rewrite Union_mk. unfold mk. rewrite !In_mk.
  apply Hierarchy.Univ_closed_Union.
Qed.

Lemma Univ_Paire :
  forall X Y : ZFSet, In X Univ -> In Y Univ -> In (Paire X Y) Univ.
Proof.
  intros X Y. pattern X; apply quot_ind. intros eX.
  pattern Y; apply quot_ind. intros eY. fold (mk eX). fold (mk eY).
  unfold Univ. rewrite Paire_mk. unfold mk. rewrite !In_mk.
  apply Hierarchy.Univ_closed_Paire.
Qed.

Lemma Univ_Sing : forall X : ZFSet, In X Univ -> In (Sing X) Univ.
Proof. intros X HX. rewrite Sing_eq_Paire. apply Univ_Paire; exact HX. Qed.

Lemma Univ_BinUnion : forall A B : ZFSet,
  A ∈ Univ -> B ∈ Univ -> A ∪ B ∈ Univ.
Proof.
  intros A B HA HB. rewrite BinUnion_eq_Union_Paire.
  apply Univ_Union, Univ_Paire; assumption.
Qed.

(** Every natural number is in [Univ], and so is [ω]: it is the image of
    the type [nat], which is below every level (the closure-under-[ω]
    clause of inaccessibility). *)
Lemma Univ_natZ : forall k : nat, In (natZ k) Univ.
Proof.
  intro k. unfold natZ, Univ. rewrite In_mk. apply Hierarchy.Univ_contains_atom.
Qed.

Lemma Univ_Omega : In Omega Univ.
Proof.
  unfold Omega, Univ. rewrite In_mk.
  unfold Hierarchy.Univ, IN. exists (sup nat (fun n => atom n)).
  simpl. split; intro n; exists n; reflexivity.
Qed.

(** Couples of members are members, and conversely. *)
Lemma Univ_Couple :
  forall X Y : ZFSet, In X Univ -> In Y Univ -> In (Couple X Y) Univ.
Proof.
  intros X Y. pattern X; apply quot_ind. intros eX.
  pattern Y; apply quot_ind. intros eY. fold (mk eX). fold (mk eY).
  unfold Univ. rewrite Couple_mk. unfold mk. rewrite !In_mk.
  apply Hierarchy.Univ_closed_pair.
Qed.

Lemma Univ_Couple_inv :
  forall X Y : ZFSet, In (Couple X Y) Univ -> In X Univ /\ In Y Univ.
Proof.
  intros X Y. pattern X; apply quot_ind. intros eX.
  pattern Y; apply quot_ind. intros eY. fold (mk eX). fold (mk eY).
  unfold Univ. rewrite Couple_mk. unfold mk. rewrite !In_mk.
  apply Hierarchy.IN_Univ_pair_inv.
Qed.

(** The projections of a member are members (they are [∅] off couples). *)
Lemma Univ_pfst : forall X : ZFSet, In X Univ -> In (pfst X) Univ.
Proof.
  intros X HX. destruct (ZFSet_sorts X) as [HA | [HP | HS]].
  - rewrite pfst_not_pair; [ apply Univ_Empty | ].
    intro HP. revert HA HP. pattern X; apply quot_ind. intros e.
    rewrite IsNat_mk, IsPair_mk. destruct e; simpl; tauto.
  - destruct (IsPair_Couple X HP) as [a [b Hab]]. subst X.
    rewrite pfst_Couple. destruct (Univ_Couple_inv _ _ HX) as [H1 _]. exact H1.
  - rewrite pfst_not_pair; [ apply Univ_Empty | ].
    intro HP. revert HS HP. pattern X; apply quot_ind. intros e.
    rewrite IsSet_mk, IsPair_mk. destruct e; simpl; tauto.
Qed.

Lemma Univ_psnd : forall X : ZFSet, In X Univ -> In (psnd X) Univ.
Proof.
  intros X HX. destruct (ZFSet_sorts X) as [HA | [HP | HS]].
  - rewrite psnd_not_pair; [ apply Univ_Empty | ].
    intro HP. revert HA HP. pattern X; apply quot_ind. intros e.
    rewrite IsNat_mk, IsPair_mk. destruct e; simpl; tauto.
  - destruct (IsPair_Couple X HP) as [a [b Hab]]. subst X.
    rewrite psnd_Couple. destruct (Univ_Couple_inv _ _ HX) as [_ H2]. exact H2.
  - rewrite psnd_not_pair; [ apply Univ_Empty | ].
    intro HP. revert HS HP. pattern X; apply quot_ind. intros e.
    rewrite IsSet_mk, IsPair_mk. destruct e; simpl; tauto.
Qed.

(** A subset of a member of [Univ] is again a member: it lies in the power
    set of that member, and [Univ] is transitive. *)
Lemma Univ_of_Inc : forall X V : ZFSet, X ⊆ V -> V ∈ Univ -> X ∈ Univ.
Proof.
  intros X V HXV HV.
  destruct (ZFSet_sorts V) as [HVA | [HVP | HVS]].
  - (* [V] is a number: [X] is [V], or an empty set *)
    destruct (ZFSet_sorts X) as [HXA | [HXP | HXS]].
    + rewrite (Inc_not_set_eq X V); [ exact HV | | exact HXV ].
      intro HS. revert HXA HS. pattern X; apply quot_ind. intros e.
      rewrite IsNat_mk, IsSet_mk. destruct e; simpl; tauto.
    + rewrite (Inc_not_set_eq X V); [ exact HV | | exact HXV ].
      intro HS. revert HXP HS. pattern X; apply quot_ind. intros e.
      rewrite IsPair_mk, IsSet_mk. destruct e; simpl; tauto.
    + rewrite (all_empty_eq_Empty X HXS); [ apply Univ_Empty | ].
      apply Inc_not_set_no_mem with V; [ | exact HXV ].
      intro HS. revert HVA HS. pattern V; apply quot_ind. intros e.
      rewrite IsNat_mk, IsSet_mk. destruct e; simpl; tauto.
  - destruct (ZFSet_sorts X) as [HXA | [HXP | HXS]].
    + rewrite (Inc_not_set_eq X V); [ exact HV | | exact HXV ].
      intro HS. revert HXA HS. pattern X; apply quot_ind. intros e.
      rewrite IsNat_mk, IsSet_mk. destruct e; simpl; tauto.
    + rewrite (Inc_not_set_eq X V); [ exact HV | | exact HXV ].
      intro HS. revert HXP HS. pattern X; apply quot_ind. intros e.
      rewrite IsPair_mk, IsSet_mk. destruct e; simpl; tauto.
    + rewrite (all_empty_eq_Empty X HXS); [ apply Univ_Empty | ].
      apply Inc_not_set_no_mem with V; [ | exact HXV ].
      intro HS. revert HVP HS. pattern V; apply quot_ind. intros e.
      rewrite IsPair_mk, IsSet_mk. destruct e; simpl; tauto.
  - apply Univ_transitive with (Power V).
    + apply Inc_IN_Power; [ exact HVS | exact HXV ].
    + apply Univ_Power; exact HV.
Qed.

(** A member of [Univ] is a subset of [Univ] (transitivity). *)
Lemma Univ_subset : forall S : ZFSet, IsSet S -> S ∈ Univ -> S ⊆ Univ.
Proof.
  intros S HSs HS. apply (Inc_intro _ _ HSs). intros x Hx.
  exact (Univ_transitive _ _ Hx HS).
Qed.

(** ** Closure under indexed unions (replacement)

    This is the one Grothendieck-universe closure property that is not
    definitional in the Aczel encoding: a [ulib]-indexed union of members of
    [Univ] need not itself be a [Univ]-member unless the index set is
    genuinely at level [i].  The Aczel-level core [iUnion_Univ_Ens] supplies
    the argument; [Univ_iUnion] lifts it across the quotient.  It is what
    makes [Univ] closed under dependent products ([Univ_Pi]).

    [E ∈ Univ] means [E] is [EQ] to the [injp]-image of an [i]-level set
    [sup I0 f0], so the [ulib]-indexed family [fun a => G (fE a)] can be
    re-indexed by [I0].  Each of its elements has an [i]-level preimage,
    picked with [functional_choice] — the informative content [IN]/[EXType]
    withholds, since membership is [Prop]-valued.  Only the existence of
    the choice function is used, which is weaker than the indefinite
    description behind [repr].  [G] must respect [EQ]; in the application
    [G = liftF B] does, since it factors through [mk]. *)
Lemma iUnion_Univ_Ens :
  forall (G : Ens -> Ens),
    (forall x y : Ens, EQ x y -> EQ (G x) (G y)) ->
    forall E : Ens,
      IN E Hierarchy.Univ@{i ulib} ->
      (forall a : Ens, IN a E -> IN (G a) Hierarchy.Univ@{i ulib}) ->
      IN (EnsDefs.iUnion E G) Hierarchy.Univ@{i ulib}.
Proof.
  intros G HG E HE HB.
  destruct E as [n | a b | IE fE].
  { (* a non-set indexes the empty union *)
    cbn [EnsDefs.iUnion]. unfold Hierarchy.Univ, IN. exists Vide.
    apply EQ_sym. apply Hierarchy.injp_Vide. }
  { cbn [EnsDefs.iUnion]. unfold Hierarchy.Univ, IN. exists Vide.
    apply EQ_sym. apply Hierarchy.injp_Vide. }
  (* [iUnion (sup IE fE) G = Union (sup IE (fun a => G (fE a)))]; [Univ] is
     closed under [Union], so it suffices to place the family-[sup] in [Univ]. *)
  cbn [EnsDefs.iUnion].
  apply Hierarchy.Univ_closed_Union.
  (* [E]'s preimage [sup I0 f0] (index [I0] genuinely at level [i]). *)
  destruct (Hierarchy.IN_Univ_small _ HE) as [E' HEE'].
  destruct E' as [n0 | a0 b0 | I0 f0]; try (simpl in HEE'; contradiction).
  change (Hierarchy.injp@{i ulib} (sup I0 f0))
    with (sup I0 (fun k => Hierarchy.injp@{i ulib} (f0 k))) in HEE'.
  (* each [injp (f0 k)] is a member of [E], so [G] sends it into [Univ]. *)
  assert (Hmem : forall k : I0, IN (Hierarchy.injp@{i ulib} (f0 k)) (sup IE fE)).
  { intro k.
    apply IN_sound_right
      with (E' := sup I0 (fun k => Hierarchy.injp@{i ulib} (f0 k))).
    - apply EQ_sym; exact HEE'.
    - exists k; apply EQ_refl. }
  assert (Hex : forall k : I0,
             exists e, EQ (G (Hierarchy.injp@{i ulib} (f0 k)))
                          (Hierarchy.injp@{i ulib} e)).
  { intro k.
    apply (Hierarchy.IN_Univ_small (G (Hierarchy.injp@{i ulib} (f0 k)))).
    apply HB; apply Hmem. }
  (* an [i]-level preimage for each image element, all at once: only the
     existence of the choice function is needed ([functional_choice]). *)
  destruct (functional_choice _ Hex) as [h Hh].
  (* [sup I0 h : Ens@{i}] is the witness placing the family in [Univ]. *)
  unfold Hierarchy.Univ, IN.
  exists (sup I0 h).
  change (Hierarchy.injp@{i ulib} (sup I0 h))
    with (sup I0 (fun k => Hierarchy.injp@{i ulib} (h k))).
  destruct HEE' as [Hfwd Hbwd].
  split.
  - intro x. destruct (Hfwd x) as [k Hk]. exists k.
    apply EQ_tran with (G (Hierarchy.injp@{i ulib} (f0 k))).
    + apply HG; exact Hk.
    + exact (Hh k).
  - intro k. destruct (Hbwd k) as [x Hx]. exists x.
    apply EQ_tran with (G (Hierarchy.injp@{i ulib} (f0 k))).
    + apply HG; exact Hx.
    + exact (Hh k).
Qed.

(** [Univ] is closed under indexed unions. *)
Lemma Univ_iUnion : forall (A : ZFSet) (B : ZFSet -> ZFSet),
  In A Univ -> (forall a, In a A -> In (B a) Univ) -> In (iUnion A B) Univ.
Proof.
  intros A B. pattern A; apply quot_ind. intros eA. fold (mk eA).
  intros HA HB.
  rewrite iUnion_mk. unfold Univ. rewrite In_mk.
  apply iUnion_Univ_Ens.
  - intros x y Hxy. exact (liftF_Proper B x y Hxy).
  - unfold Univ in HA. rewrite In_mk in HA. exact HA.
  - intros a Ha.
    assert (Hmem : In (mk a) (mk eA)) by (rewrite In_mk; exact Ha).
    specialize (HB (mk a) Hmem).
    unfold Univ in HB. rewrite <- (mk_repr (B (mk a))) in HB. rewrite In_mk in HB.
    exact HB.
Qed.

(** ** Products and function spaces *)

(** [Univ] is closed under cartesian products: a product is an indexed
    union of indexed unions of singleton couples. *)
Lemma Univ_Prod : forall A B : ZFSet,
  A ∈ Univ -> B ∈ Univ -> Prod A B ∈ Univ.
Proof.
  intros A B HA HB. rewrite Prod_eq_iUnion.
  apply Univ_iUnion; [ exact HA | ]. intros a Ha.
  apply Univ_iUnion; [ exact HB | ]. intros b Hb.
  apply Univ_Sing. apply Univ_Couple.
  - exact (Univ_transitive _ _ Ha HA).
  - exact (Univ_transitive _ _ Hb HB).
Qed.

(** [Univ] is closed under _dependent_ products [Pi A B].  The elements of
    [Pi A B] are functional graphs, subsets of [A × ⋃B]; hence
    [Pi A B ⊆ Power (Prod A (iUnion A B))], and [Univ] — being closed under
    replacement ([Univ_iUnion]), products ([Univ_Prod]) and power sets
    ([Univ_Power]) — contains it. *)
Lemma Univ_Pi : forall (A : ZFSet) (B : ZFSet -> ZFSet),
  A ∈ Univ -> (forall a, a ∈ A -> B a ∈ Univ) -> Pi A B ∈ Univ.
Proof.
  intros A B HA HB.
  apply Univ_of_Inc with (V := Power (Prod A (iUnion A B))).
  - unfold Pi. apply Comp_Inc.
  - apply Univ_Power. apply Univ_Prod.
    + exact HA.
    + apply Univ_iUnion; [ exact HA | exact HB ].
Qed.

(** The non-dependent case: function spaces. *)
Lemma Univ_Arr : forall A B : ZFSet,
  A ∈ Univ -> B ∈ Univ -> A ⇒ B ∈ Univ.
Proof. intros A B HA HB. apply Univ_Pi; [ exact HA | intros _ _; exact HB ]. Qed.

(** Unioning a graph's images over all sources in [Univ] recovers its range. *)
Lemma image_Univ_rng (f : ZFSet) :
  (forall a b, In (Couple a b) f -> In a Univ) ->
  (v ← Univ ;; image f {| v |}) = rng f.
Proof.
  intro Hsmall. apply set_ext; inc_def; intros b Hb.
  - apply iUnion_IN in Hb. destruct Hb as [v [_ Hb]].
    apply image_elim in Hb. destruct Hb as [a [_ Hab]].
    exact (rng_intro f a b Hab).
  - apply rng_elim in Hb. destruct Hb as [a Hab].
    apply (IN_iUnion Univ (fun v => image f {| v |}) a b).
    + exact (Hsmall a b Hab).
    + exact (image_intro f {| a |} b a (IN_Sing a) Hab).
Qed.

(** ** Diagonals and partial identities *)

(** The diagonal of a subset of [Univ] is a subset of the diagonal on [Univ]. *)
Lemma Univ_diag_Inc S : (forall x, x ∈ S -> x ∈ Univ) -> diag S ⊆ diag Univ.
Proof.
  intros HS. inc_def. intros x Hx.
  unfold diag in Hx. apply iUnion_IN in Hx. destruct Hx as [a [Ha Hx]].
  apply IN_Sing_EQ in Hx. rewrite Hx.
  unfold diag. apply IN_iUnion with (y := a); [ exact (HS a Ha) | apply IN_Sing ].
Qed.

(** The diagonal of a member is a member. *)
Lemma Univ_diag S : S ∈ Univ -> diag S ∈ Univ.
Proof.
  intros HS. apply Univ_of_Inc with (V := Prod S S).
  - inc_def. intros x Hx. unfold diag in Hx.
    apply iUnion_IN in Hx. destruct Hx as [a [Ha Hx]]. apply IN_Sing_EQ in Hx.
    rewrite Hx. apply Couple_IN_Prod; exact Ha.
  - apply Univ_Prod; exact HS.
Qed.

(** The range of a member is a member. *)
Lemma Univ_rng X : X ∈ Univ -> rng X ∈ Univ.
Proof.
  intros HX. apply Univ_of_Inc with (V := iUnion X (fun p => Sing (psnd p))).
  - unfold rng. apply Comp_Inc.
  - apply Univ_iUnion; [ exact HX | ]. intros p Hp.
    apply Univ_Sing. apply Univ_psnd. exact (Univ_transitive _ _ Hp HX).
Qed.

(** [pId]: the partial identities of [Univ] — the members of [Univ] that
    are subsets of its diagonal.  A universe of types read as partial
    identity relations. *)
(* notation:  ⦃ r ∈ Univ | r ⊆ diag Univ ⦄ *)
Definition pId : ZFSet :=
  Comp Univ (fun r => Inc r (diag Univ)).

(** A partial identity is a member of [Univ]. *)
Lemma pId_Univ r : r ∈ pId -> r ∈ Univ.
Proof. intro H. unfold pId in H. exact (Inc_IN _ _ _ (Comp_Inc _ _) H). Qed.

(** The diagonal of any member of [Univ] is a partial identity. *)
Lemma diag_in_pId S : S ∈ Univ -> diag S ∈ pId.
Proof.
  intro HS. unfold pId. apply In_P_Comp.
  - apply Univ_diag; exact HS.
  - apply Univ_diag_Inc. intros x Hx. exact (Univ_transitive _ _ Hx HS).
Qed.

(** A partial identity is the diagonal of its own range — every element
    of [pId] is a (full) diagonal. *)
Lemma diag_rng_pId f : f ∈ pId -> diag (rng f) = f.
Proof.
  intro Hf. pose proof (In_Comp_P _ _ _ Hf) as Hsub.   (* f ⊆ diag Univ *)
  pose proof (Inc_IsSet _ _ Hsub (IsSet_diag _)) as HfS.
  apply set_ext; [ inc_def | apply (Inc_intro _ _ HfS) ]; intros p Hp.
  - (* diag (rng f) ⊆ f *)
    apply iUnion_IN in Hp. destruct Hp as [b [Hb Hp]]. apply IN_Sing_EQ in Hp. subst p.
    apply rng_elim in Hb. destruct Hb as [a Hab].
    pose proof (Inc_IN _ _ _ Hsub Hab) as Hd.
    apply iUnion_IN in Hd. destruct Hd as [c [_ Hc]]. apply IN_Sing_EQ in Hc.
    pose proof (Couple_inj_left _ _ _ _ Hc) as Ea.
    pose proof (Couple_inj_right _ _ _ _ Hc) as Eb. subst a b. exact Hab.
  - (* f ⊆ diag (rng f) *)
    pose proof (Inc_IN _ _ _ Hsub Hp) as Hd.
    apply iUnion_IN in Hd. destruct Hd as [c [_ Hpc]]. apply IN_Sing_EQ in Hpc. subst p.
    apply IN_iUnion with (y := c); [ apply (rng_intro _ c c); exact Hp | apply IN_Sing ].
Qed.

End Univ.

(* ================================================================== *)
(** * The tower: [Univ@{i} ∈ Univ@{j}] for [i < j] *)
(* ================================================================== *)

(** The lower universe is a member of the higher one: it is the image of
    the [j]-level set of all [i]-level sets. *)
Lemma Univ_in_Univ@{i j +} : In Univ@{i} Univ@{j}.
Proof.
  unfold Univ. rewrite In_mk.
  unfold Hierarchy.Univ at 2. unfold IN.
  exists Hierarchy.Univ@{i j}.
  unfold Hierarchy.Univ. simpl.
  split; intro e; exists e; apply injp_injp.
Qed.

(** Hence it is also a subset of it. *)
Lemma Univ_sub_Univ@{i j +} : forall X : ZFSet, X ∈ Univ@{i} -> X ∈ Univ@{j}.
Proof.
  intros X HX. apply Univ_transitive with Univ@{i}.
  - exact HX.
  - apply Univ_in_Univ.
Qed.

(** The identity relation on the lower partial identities is a partial
    identity one level up.  (In a model where a sort [∗] denotes
    [diag pId@{i}] and the next sort [□] ranges over [pId@{j}], this is
    the axiom [∗ : □].) *)
Lemma diag_pId_in_pId@{i j +} : diag pId@{i} ∈ pId@{j}.
Proof.
  apply diag_in_pId.
  apply Univ_of_Inc with (V := Univ@{i}).
  - unfold pId. apply Comp_Inc.
  - apply Univ_in_Univ.
Qed.

Unset Universe Polymorphism.

(* ================================================================== *)
(** * The named universes [U0 ∈ U1] *)
(* ================================================================== *)

(** Two instances of [Univ], at the levels [u0 < u1].  A member of [U0]
    is called _small_. *)
Definition U0 : ZFSet := Univ@{u0}.
Definition U1 : ZFSet := Univ@{u1}.

#[global] Instance IsSet_U0 : IsSet U0.
Proof. exact IsSet_Univ. Qed.

#[global] Instance IsSet_U1 : IsSet U1.
Proof. exact IsSet_Univ. Qed.

Lemma U0_in_U1 : In U0 U1.
Proof. exact Univ_in_Univ. Qed.

(** [U0 ⊆ U1] as sets. *)
Lemma U0_sub_U1 : forall X : ZFSet, X ∈ U0 -> X ∈ U1.
Proof. exact Univ_sub_Univ. Qed.

(** ** Derived universe-level sets *)

(** The full diagonal on the universe [U0] — the identity relation on
    every small set. *)
Definition anyId : ZFSet := diag U0.

(** [smallId]: the small partial identities — small subsets of the
    diagonal on [U0]. *)
(* notation:  ⦃ r ∈ U0 | r ⊆ diag U0 ⦄ *)
Definition smallId : ZFSet := pId@{u0}.

(** [bigId]: the same construction one level up, over [U1]. *)
(* notation:  ⦃ r ∈ U1 | r ⊆ diag U1 ⦄ *)
Definition bigId : ZFSet := pId@{u1}.

(** The identity relation on the partial identities [pIdFun U0] — the
    diagonal {⟨f,f⟩ : f ∈ pIdFun U0}. *)
Definition is_type : ZFSet := diag (pIdFun U0).

Lemma diag_smallId_in_bigId : diag smallId ∈ bigId.
Proof. exact diag_pId_in_pId. Qed.

(** ** The lemmas of [Univ], stated for [U0] and for [U1]

    These are instances of the polymorphic lemmas above, under the names
    they have always had.  A further universe does not need them: the
    polymorphic lemmas apply to it directly. *)

(** *** At [U0] *)

Lemma U0_transitive : forall X Y : ZFSet, In X Y -> In Y U0 -> In X U0.
Proof. exact Univ_transitive. Qed.

Lemma U0_subset : forall S : ZFSet, IsSet S -> S ∈ U0 -> S ⊆ U0.
Proof. exact Univ_subset. Qed.

Lemma small_of_Inc : forall X V : ZFSet, X ⊆ V -> V ∈ U0 -> X ∈ U0.
Proof. exact Univ_of_Inc. Qed.

Lemma Empty_small : In Empty U0.
Proof. exact Univ_Empty. Qed.

Lemma Sing_small : forall X : ZFSet, In X U0 -> In (Sing X) U0.
Proof. exact Univ_Sing. Qed.

Lemma Paire_small :
  forall X Y : ZFSet, In X U0 -> In Y U0 -> In (Paire X Y) U0.
Proof. exact Univ_Paire. Qed.

Lemma Union_small : forall X : ZFSet, In X U0 -> In (Union X) U0.
Proof. exact Univ_Union. Qed.

Lemma BinUnion_small :
  forall A B : ZFSet, A ∈ U0 -> B ∈ U0 -> A ∪ B ∈ U0.
Proof. exact Univ_BinUnion. Qed.

Lemma In_Power_U0 : forall X : ZFSet, In X U0 -> In (Power X) U0.
Proof. exact Univ_Power. Qed.

Lemma natZ_small : forall k : nat, In (natZ k) U0.
Proof. exact Univ_natZ. Qed.

Lemma Omega_small : In Omega U0.
Proof. exact Univ_Omega. Qed.

Lemma Couple_small :
  forall X Y : ZFSet, In X U0 -> In Y U0 -> In (Couple X Y) U0.
Proof. exact Univ_Couple. Qed.

Lemma Couple_small_inv :
  forall X Y : ZFSet, In (Couple X Y) U0 -> In X U0 /\ In Y U0.
Proof. exact Univ_Couple_inv. Qed.

Lemma pfst_small : forall X : ZFSet, In X U0 -> In (pfst X) U0.
Proof. exact Univ_pfst. Qed.

Lemma psnd_small : forall X : ZFSet, In X U0 -> In (psnd X) U0.
Proof. exact Univ_psnd. Qed.

Lemma iUnion_U0 :
  forall (A : ZFSet) (B : ZFSet -> ZFSet),
  In A U0 -> (forall a, In a A -> In (B a) U0) -> In (iUnion A B) U0.
Proof. exact Univ_iUnion. Qed.

Lemma Prod_small :
  forall A B : ZFSet, A ∈ U0 -> B ∈ U0 -> Prod A B ∈ U0.
Proof. exact Univ_Prod. Qed.

Lemma Arr_small :
  forall A B : ZFSet, A ∈ U0 -> B ∈ U0 -> A ⇒ B ∈ U0.
Proof. exact Univ_Arr. Qed.

Lemma U0_Pi :
  forall (A : ZFSet) (B : ZFSet -> ZFSet),
  A ∈ U0 -> (forall a, a ∈ A -> B a ∈ U0) -> Pi A B ∈ U0.
Proof. exact Univ_Pi. Qed.

Lemma image_U0_rng :
  forall f : ZFSet, (forall a b, In (Couple a b) f -> In a U0) ->
  (v ← U0 ;; image f {| v |}) = rng f.
Proof. exact image_Univ_rng. Qed.

Lemma diag_Inc :
  forall S : ZFSet, (forall x, x ∈ S -> x ∈ U0) -> diag S ⊆ diag U0.
Proof. exact Univ_diag_Inc. Qed.

Lemma diag_small : forall S : ZFSet, S ∈ U0 -> diag S ∈ U0.
Proof. exact Univ_diag. Qed.

Lemma rng_small : forall X : ZFSet, X ∈ U0 -> rng X ∈ U0.
Proof. exact Univ_rng. Qed.

Lemma smallId_small : forall r : ZFSet, r ∈ smallId -> r ∈ U0.
Proof. exact pId_Univ. Qed.

Lemma diag_in_smallId : forall S : ZFSet, S ∈ U0 -> diag S ∈ smallId.
Proof. exact diag_in_pId. Qed.

Lemma diag_rng_smallId :
  forall f : ZFSet, f ∈ smallId -> diag (rng f) = f.
Proof. exact diag_rng_pId. Qed.

(** *** At [U1] *)

Lemma U1_transitive : forall X Y : ZFSet, In X Y -> In Y U1 -> In X U1.
Proof. exact Univ_transitive. Qed.

Lemma U1_subset : forall S : ZFSet, IsSet S -> S ∈ U1 -> S ⊆ U1.
Proof. exact Univ_subset. Qed.

Lemma big_of_Inc : forall X V : ZFSet, X ⊆ V -> V ∈ U1 -> X ∈ U1.
Proof. exact Univ_of_Inc. Qed.

Lemma U0_sub_U1_Empty : In Empty U1.
Proof. exact Univ_Empty. Qed.

Lemma U0_sub_U1_Sing : forall X : ZFSet, In X U1 -> In (Sing X) U1.
Proof. exact Univ_Sing. Qed.

Lemma Paire_U1 :
  forall X Y : ZFSet, In X U1 -> In Y U1 -> In (Paire X Y) U1.
Proof. exact Univ_Paire. Qed.

Lemma Union_U1 : forall X : ZFSet, In X U1 -> In (Union X) U1.
Proof. exact Univ_Union. Qed.

Lemma BinUnion_U1 : forall A B : ZFSet, A ∈ U1 -> B ∈ U1 -> A ∪ B ∈ U1.
Proof. exact Univ_BinUnion. Qed.

Lemma In_Power_U1 : forall X : ZFSet, In X U1 -> In (Power X) U1.
Proof. exact Univ_Power. Qed.

Lemma natZ_U1 : forall k : nat, In (natZ k) U1.
Proof. exact Univ_natZ. Qed.

Lemma Omega_U1 : In Omega U1.
Proof. exact Univ_Omega. Qed.

Lemma Couple_U1 :
  forall X Y : ZFSet, In X U1 -> In Y U1 -> In (Couple X Y) U1.
Proof. exact Univ_Couple. Qed.

Lemma Couple_U1_inv :
  forall X Y : ZFSet, In (Couple X Y) U1 -> In X U1 /\ In Y U1.
Proof. exact Univ_Couple_inv. Qed.

Lemma pfst_U1 : forall X : ZFSet, In X U1 -> In (pfst X) U1.
Proof. exact Univ_pfst. Qed.

Lemma psnd_U1 : forall X : ZFSet, In X U1 -> In (psnd X) U1.
Proof. exact Univ_psnd. Qed.

Lemma iUnion_U1 :
  forall (A : ZFSet) (B : ZFSet -> ZFSet),
  In A U1 -> (forall a, In a A -> In (B a) U1) -> In (iUnion A B) U1.
Proof. exact Univ_iUnion. Qed.

Lemma Prod_U1 : forall A B : ZFSet, A ∈ U1 -> B ∈ U1 -> Prod A B ∈ U1.
Proof. exact Univ_Prod. Qed.

Lemma Arr_U1 :
  forall A B : ZFSet, A ∈ U1 -> B ∈ U1 -> A ⇒ B ∈ U1.
Proof. exact Univ_Arr. Qed.

Lemma U1_Pi :
  forall (A : ZFSet) (B : ZFSet -> ZFSet),
  A ∈ U1 -> (forall a, a ∈ A -> B a ∈ U1) -> Pi A B ∈ U1.
Proof. exact Univ_Pi. Qed.

Lemma image_U1_rng :
  forall f : ZFSet, (forall a b, In (Couple a b) f -> In a U1) ->
  (v ← U1 ;; image f {| v |}) = rng f.
Proof. exact image_Univ_rng. Qed.

Lemma diag_Inc_U1 :
  forall S : ZFSet, (forall x, x ∈ S -> x ∈ U1) -> diag S ⊆ diag U1.
Proof. exact Univ_diag_Inc. Qed.

Lemma diag_small_U1 : forall S : ZFSet, S ∈ U1 -> diag S ∈ U1.
Proof. exact Univ_diag. Qed.

Lemma rng_big : forall X : ZFSet, X ∈ U1 -> rng X ∈ U1.
Proof. exact Univ_rng. Qed.

Lemma bigId_big : forall r : ZFSet, r ∈ bigId -> r ∈ U1.
Proof. exact pId_Univ. Qed.

Lemma diag_in_bigId : forall S : ZFSet, S ∈ U1 -> diag S ∈ bigId.
Proof. exact diag_in_pId. Qed.

Lemma diag_rng_bigId : forall f : ZFSet, f ∈ bigId -> diag (rng f) = f.
Proof. exact diag_rng_pId. Qed.
