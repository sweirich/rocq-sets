(** * ZFSets.v — umbrella for the quotient set theory.

    The [zf] library is built in layers:

      - [zf/quot/ZFSetCore.v] — the quotient construction and the
        _Ens-lifted_ interface (definitions and lemmas proved by descending
        to the underlying [Ens] representation; the only layer that unfolds
        [mk]);

      - [zf/quot/ZFSetFacts.v] — the _pure_ ZFSet theory, reasoning only
        through the core interface, plus the [zf_reduce] step-tactic
        infrastructure;

      - [zf/quot/ZFDefs.v], [ZFNotation.v] — derived-structure definitions
        and notation;

      - [zf/quot/{Diagonal,Projections,PiFacts}.v] — further derived
        constructions (diagonals, projections, Π-facts);

      - [zf/quot/Universes.v] — the Grothendieck universes [Univ@{i}],
        their closure theory, and the named instances [U0 ∈ U1].

    This file is the _single_ module that code outside [zf] should import:
    [Require Import ZFSets] re-exports the whole public surface, so
    downstream files never need to name the individual submodules.

    (The internal [zf/quot] files must NOT import this umbrella — that would
    cycle, since [ZFSets] re-exports them; they import [ZFSetFacts] and the
    lower layers directly.) *)

(** ** The exported modules *)

Require Export ZFSetCore.
Require Export ZFDefs.
Require Export ZFNotation.
Require Export ZFSetFacts.
Require Export Foundation.
Require Export Diagonal.
Require Export Projections.
Require Export PiFacts.
Require Export Universes.
