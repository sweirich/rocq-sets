# rocq-sets

A Rocq library of ZF-style set theory, built as a quotient of Aczel's
type-theoretic encoding of sets. It provides a type `ZFSet` with extensional
equality (two sets with the same members are equal, for Rocq's `=`), the usual
set-formers and their laws, functions as sets of pairs, and Grothendieck
universes for interpreting types as sets.

**Documentation: <https://sweirich.github.io/rocq-sets/>.** It has an overview
of the type, its operations, notations and laws; two tutorials (set-theoretic
semantics for the simply typed λ-calculus and for the calculus of
constructions); and every module with its definitions and lemmas.

## Using the library

The logical name of the library is `zf`.

```coq
Require Import zf.ZFSets.            (* the set theory *)
Require Import zf.quot.Universes.    (* the universes (not re-exported) *)
Open Scope zf_scope.                 (* the notations *)
```

## Repository layout

| Directory | Contents |
|---|---|
| `zfc/` | Submodule: [`sweirich/zfc`](https://github.com/sweirich/zfc), a fork of Benjamin Werner's ZFC development. It defines the representation type `Ens`, extended in the fork with primitive natural numbers and pairs (see its `ATOMS_AND_PAIRS.md`). |
| `utils/` | The axioms the library assumes. |
| `ens/` | Further operations on `Ens`. |
| `quot/` | The quotient `ZFSet` and the theory built on it. |
| `Overview.v`, `examples/` | The overview and the tutorials. |
| `doc/` | Header, footer, stylesheet and scripts for the HTML documentation. |

## Axioms

The library assumes propositional and function extensionality, quotient types,
and constructive indefinite description; from these it derives excluded
middle, so the development is classical. The `zfc/` core uses no axioms. The
axioms are stated and discussed in `utils/axioms.v`
([online](https://sweirich.github.io/rocq-sets/zf.utils.axioms.html)).

## Building the documentation

`make doc` builds the HTML documentation in `html/` with rocqdoc, from the
comments in the sources; it needs `perl`. Open `html/index.html`. The scripts
`doc/tidy.pl` and `doc/toc.pl` post-process the pages; the second holds the
introduction and the grouping of the modules on the contents page.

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
