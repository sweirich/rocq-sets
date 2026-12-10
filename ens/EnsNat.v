(** * EnsNat.v — natural numbers in [Ens].

    The numerals are atoms.  This file proves that they are distinct and
    defines successor, predecessor and addition on them. *)

Require Import Sets.
Require Import Axioms.
Require Import Cartesian.
Require Import Omega.
Require Import EnsNotation.


From Stdlib Require Import Arith.PeanoNat.


From Stdlib Require Import Setoid Morphisms.

Require Import EnsLib.

(* Universe polymorphic, like [EnsLib]/the [zfc] core. *)
Set Universe Polymorphism.
Unset Universe Minimization ToSet.


(** ** Numerals and their decoder *)

(** Injectivity of the numerals: the atom clause of [EQ]. *)
Lemma Nat_inj :
  forall k1 k2 : nat, EQ (Nat k1) (Nat k2) -> k1 = k2.
Proof. intros k1 k2 H. exact H. Qed.

(* Decoder. Numerals are atoms ([Nat k = atom k]), so this is a plain
   match: for E = Nat k it returns k, and 0 for any non-atom (a value we
   never rely on). *)
Definition natOfEns (E : Ens) : nat :=
  match E with
  | atom k => k
  | _ => 0%nat
  end.

Lemma natOfEns_Nat : forall k : nat, natOfEns (Nat k) = k.
Proof. reflexivity. Qed.

(** ** Arithmetic *)

(** Addition, through the decoder. *)
Definition natZAdd (a b : Ens) : Ens := Nat (natOfEns a + natOfEns b).

Lemma natZAdd_natZ :
  forall k1 k2 : nat,
  EQ (natZAdd (Nat k1) (Nat k2)) (Nat (k1 + k2)).
Proof.
  intros k1 k2. unfold natZAdd.
  rewrite (natOfEns_Nat k1), (natOfEns_Nat k2).
  apply EQ_refl.
Qed.

(* [EQ] relates an atom only to the same atom, so [natOfEns] respects [≃]. *)
Lemma natOfEns_sound :
  forall a a' : Ens, a ≃ a' -> natOfEns a = natOfEns a'.
Proof.
  intros [n | a1 a2 | I f] [n' | b1 b2 | I' f'] H; simpl in H |- *;
    solve [ exact H | contradiction | reflexivity ].
Qed.

Lemma natZAdd_sound :
  forall a a' b b' : Ens,
  a ≃ a' -> b ≃ b' -> natZAdd a b ≃ natZAdd a' b'.
Proof.
  intros a a' b b' Ha Hb. unfold natZAdd.
  rewrite (natOfEns_sound _ _ Ha), (natOfEns_sound _ _ Hb).
  apply EQ_refl.
Qed.

#[global] Instance natZAdd_Proper : Proper (EQ ==> EQ ==> EQ) natZAdd.
Proof. intros a a' Ha b b' Hb; apply natZAdd_sound; assumption. Qed.

(* Successor on naturals: [natZSucc (Nat k) ≃ Nat (S k)]. *)
Definition natZSucc (a : Ens) : Ens := Nat (S (natOfEns a)).

Lemma natZSucc_natZ : forall k : nat, EQ (natZSucc (Nat k)) (Nat (S k)).
Proof. intro k. unfold natZSucc. rewrite (natOfEns_Nat k). apply EQ_refl. Qed.

Lemma natZSucc_sound : forall a a' : Ens, a ≃ a' -> natZSucc a ≃ natZSucc a'.
Proof. intros a a' Ha. unfold natZSucc. rewrite (natOfEns_sound _ _ Ha). apply EQ_refl. Qed.

#[global] Instance natZSucc_Proper : Proper (EQ ==> EQ) natZSucc.
Proof. intros a a' Ha; apply natZSucc_sound; assumption. Qed.

(* Predecessor on naturals (truncated: [natZPred (Nat 0) ≃ Nat 0]). *)
Definition natZPred (a : Ens) : Ens := Nat (pred (natOfEns a)).

Lemma natZPred_natZ : forall k : nat, EQ (natZPred (Nat k)) (Nat (pred k)).
Proof. intro k. unfold natZPred. rewrite (natOfEns_Nat k). apply EQ_refl. Qed.

Lemma natZPred_sound : forall a a' : Ens, a ≃ a' -> natZPred a ≃ natZPred a'.
Proof. intros a a' Ha. unfold natZPred. rewrite (natOfEns_sound _ _ Ha). apply EQ_refl. Qed.

#[global] Instance natZPred_Proper : Proper (EQ ==> EQ) natZPred.
Proof. intros a a' Ha; apply natZPred_sound; assumption. Qed.

(** ** Numerals, [ω] and the other kinds *)

(** Every numeral is a member of [ω]. *)
Theorem natZ_mem_natSet : forall n : nat, natZ n ∈ ω.
Proof. intro n. unfold natZ, Omega, IN. exists n. apply EQ_refl. Qed.

(* A numeral is not a set — in particular [0] is not the empty set. *)
Theorem natZ_not_set : forall n : nat, is_set (natZ n) -> False.
Proof. intros n H. exact H. Qed.

Theorem natZ_zero_ne_empty : natZ 0 ≃ ∅ -> False.
Proof. intro H. exact H. Qed.

Lemma pair_self_mem_natId :
  forall n : nat, ⟨ natZ n , natZ n ⟩ ∈ natId.
Proof.
  intro n; unfold natId.
  apply IN_iUnion with (y := natZ n).
  - intros u v Huv. apply Sing_sound.
    apply EQ_tran with (⟨ u , v ⟩).
    + apply Couple_sound_right; exact Huv.
    + apply Couple_sound_left; exact Huv.
  - apply natZ_mem_natSet.
  - apply IN_Sing.
Qed.
