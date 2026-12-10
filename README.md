# rocq-sets

A Rocq library of ZF-style set theory, built as a quotient of Aczel's
type-theoretic encoding of sets. It provides a type `ZFSet` whose equality is
Rocq's ordinary (Leibniz) `=`, the usual set-formers and their laws, a theory
of functions as sets of pairs, and a tower of Grothendieck universes
`U0 ∈ U1` for interpreting types as sets.

## Values: sets, natural numbers and pairs

The underlying representation is the `Ens` type of
[`sweirich/zfc`](https://github.com/sweirich/zfc), a fork of Benjamin Werner's
ZFC development included here as the `zfc/` submodule. Besides sets, `Ens` has
two other kinds of values:

- **natural numbers** `atom n`, and
- **primitive pairs** `pair a b`.

Neither has members, and values of different kinds are never equal. So
numerals are not sets (and in particular not functions), and the components of
a pair are read off directly instead of being decoded from a set encoding. See
the fork's `ATOMS_AND_PAIRS.md` for details.

## Layers

| Directory | Contents |
|---|---|
| `zfc/` | (submodule) `Ens`, extensional equality `EQ`, membership `IN`, and the basic set-formers: empty set, pairing, union, separation, power set, products, `Omega`; the small-sets hierarchy in `Hierarchy.v`. |
| `utils/` | The axioms the library uses (see below); `utils/axioms.v` is the entry point. |
| `ens/` | Further operations on `Ens`: binary union and intersection, indexed union, the dependent function space `Pi`, domain and range, pair projections, natural numbers; their setoid instances and laws. |
| `quot/` | The quotient `ZFSet := Ens / EQ` and the theory built on it. |
| `examples/` | Tutorials: set-theoretic semantics for the simply typed λ-calculus (`STLC.v`) and for the calculus of constructions (`CC.v`). |

Within `quot/`:

- `ZFSetCore.v` defines `ZFSet` and lifts each `Ens` operation to it. It is
  the only file that works with the representation directly.
- `ZFSetFacts.v` develops the theory abstractly, through the interface of
  `ZFSetCore.v`: functions (`Pi`, `applyFun`), images and ranges, iterated
  unions, smallness lemmas, and the `zf_reduce` tactic.
- `ZFDefs.v` and `ZFNotation.v` collect the derived definitions and the
  `zf_scope` notations (`∈`, `⊆`, `⟨a, b⟩`, `{| a |}`, `⦃ x ∈ E | P ⦄`, `∪`,
  `∩`, `x ← E ;; F`, …).
- `Foundation.v`: membership (together with "is a component of a pair") is
  well-founded, so no value contains itself.
- `Projections.v`: `FST`/`SND` on sets of pairs, defined by well-founded
  recursion.
- `Diagonal.v`, `PiFacts.v`: lemmas about diagonal relations and function
  graphs.
- `Universes.v`: Grothendieck universes and the lemmas that each is closed
  under the set-formers. `ZFSet` is one type at a fixed Rocq universe level, but
  the universes inside it are universe polymorphic: `Univ@{i}` is a set for
  every lower level `i`, its closure lemmas are proved once for all `i`, and
  `Univ@{i} ∈ Univ@{j}` whenever `i < j`. Two instances are named, `U0 ∈ U1`;
  another is a new level and one definition (`Definition U2 := Univ@{u2}`).

## Using the library

The logical name of the library is `zf`.

```coq
Require Import zf.ZFSets.            (* the set theory: re-exports quot/ *)
Require Import zf.quot.Universes.    (* the universes U0 and U1 (not re-exported) *)
```

`Overview.v` is a guided tour of the type `ZFSet`, its operations and their
properties: it states each basic law in the library's notation and names the
lemma that proves it.

There are two worked examples in `examples/`:

- `STLC.v` interprets the types of the simply typed λ-calculus as sets and
  its terms as their elements, and proves that the interpretation is sound
  for typing and validates the β-law.
- `CC.v` gives a proof-irrelevant model of the calculus of constructions:
  `Prop` denotes the set of truth values, `Type` denotes the universe `U0`,
  and functions use Aczel's encoding so that a product of propositions is a
  proposition. It proves soundness for typing and conversion, and derives
  the consistency of the calculus.

## Documentation

`make doc` builds HTML documentation in `html/` with rocqdoc, from the
coqdoc comments in the sources. Start at `html/index.html` (the table of
contents), or `html/identifiers.html` for the index of definitions and lemmas.
Proofs are folded by default; click one to open it, or use "Show proofs" in
the page header. The header, footer and stylesheet are in `doc/`, and
`doc/tidy.pl` (which needs `perl`) post-processes the pages. `doc/toc.pl`
rewrites the table of contents: it holds the introduction, the grouping and
order of the modules, and one-line descriptions of the `zfc` modules.

## Axioms

Besides the Rocq kernel, the library uses:

- propositional extensionality and function extensionality,
- quotient types, postulated in `utils/axioms.v` (an axiomatization due to
  Meven Lennon-Bertrand),
- constructive indefinite description
  (`ConstructiveIndefiniteDescription_on` from `Stdlib.Logic.ChoiceFacts`),
  postulated in `utils/axioms.v`. It picks a representative of a `ZFSet`
  (`repr`, used to lift `iUnion` and `Pi`) and small preimages in the
  universe lemmas. Together with the extensionality axioms it implies
  informative excluded middle (Diaconescu), which `utils/axioms.v` derives
  and uses to define a total Hilbert `epsilon` for `theOf` and `applyFun`.
  So the development is classical.

The `zfc/` core itself uses no axioms.

## Building

Requirements: Rocq 9.0 and `rocq-stdlib`.

```sh
git clone --recurse-submodules https://github.com/sweirich/rocq-sets
cd rocq-sets
make
```

For an existing clone, run `git submodule update --init` first.

## Installing with opam

The library is packaged as `rocq-sets` (`rocq-sets.opam`). It is not in an
opam repository; install it by pinning the git repository:

```sh
opam pin add rocq-sets git+https://github.com/sweirich/rocq-sets.git
```

or, from a local clone (with the `zfc` submodule checked out),

```sh
opam pin add rocq-sets .
```

This installs the library under the logical name `zf` in Rocq's
`user-contrib`, so a project can `Require Import zf.ZFSets` without a
`-R`/`-Q` flag for it. `make install` does the same without opam.

## License

MIT (see `LICENSE`), with two exceptions:

- `zfc/` (the submodule) is LGPL-2.1 or later, like the original ZFC
  contribution.
- `utils/` is adapted from code by Meven Lennon-Bertrand in the
  [`domains`](https://github.com/sweirich/domains) development and is
  distributed under that project's BSD-3-Clause license (see
  `utils/LICENSE`).
