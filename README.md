# rocq-sets

A Rocq library for working  with ZF-style set theory in *classical* logic.
This library includes a set type `ZFSet` along with standard operations and 
properties. The set type is implemented as a quotient of Aczel's
type-theoretic encoding of sets; thus providing extensional
equality (two sets with the same members are equal, for Rocq's `=`). 
In addition to the usual set-formers and their laws, the library also 
represents functions as sets of pairs, and Grothendieck
universes for interpreting types as sets.

**Documentation**: See <https://sweirich.github.io/rocq-sets/> for an overview
of the `ZFSet` type, its operations, notations and laws, and two tutorials 
(set-theoretic semantics for the simply typed λ-calculus and for the calculus of
constructions).

## Classical logic

The library assumes propositional and function extensionality, quotient types,
and constructive indefinite description; from these it derives excluded
middle, so the development is classical. The
axioms are stated and discussed in [`logic/classical.v`](https://sweirich.github.io/rocq-sets/zf.logic.classical.html).

The library is based on a constructive core `zfc/` (see below) that uses no axioms.

## Using the library

The logical name of the library is `zf`.

```coq
Require Import zf.ZFSets.            (* the set theory, with the universes *)
Open Scope zf_scope.                 (* make notations available *)
```

## Repository layout

| Directory | Contents |
|---|---|
| `zfc/` | Submodule: [`sweirich/zfc`](https://github.com/sweirich/zfc), a fork of Benjamin Werner's ZFC development. It defines the representation type `Ens`, extended in the fork with primitive natural numbers and pairs (see its `ATOMS_AND_PAIRS.md`). |
| `logic/` | The axioms the library assumes. |
| `ens/` | Further operations on `Ens`. |
| `quot/` | The quotient `ZFSet` and the theory built on it. |
| `Overview.v`, `examples/` | The overview and the tutorials. |
| `doc/` | Header, footer, stylesheet and scripts for the HTML documentation. |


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


## Building the library

Requirements: Rocq 9.0 and `rocq-stdlib`.

```sh
git clone --recurse-submodules https://github.com/sweirich/rocq-sets
cd rocq-sets
make
```
For an existing clone, run `git submodule update --init` first.

## Building the documentation

`make doc` builds the HTML documentation in `html/` with rocqdoc, from the
comments in the sources; it needs `perl`. Open `html/index.html`. The scripts
`doc/tidy.pl` and `doc/toc.pl` post-process the pages; the second holds the
introduction and the grouping of the modules on the contents page.

## License

MIT (see `LICENSE`), with two exceptions:

- `zfc/` (the submodule) is LGPL-2.1 or later, like the original ZFC
  contribution.
- `logic/` is adapted from code by Meven Lennon-Bertrand in the
  [`domains`](https://github.com/sweirich/domains) development and is
  distributed under that project's BSD-3-Clause license (see
  `logic/LICENSE`).
