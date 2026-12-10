#!/usr/bin/env perl
# Rearrange the table of contents written by rocqdoc (run by `make doc`,
# after tidy.pl): rocqdoc lists the libraries in compilation order, which
# starts with the lowest layer.  This script
#
#   - puts an introduction at the top;
#   - lists the libraries in reading order, in the groups given below,
#     each with a heading and a short description;
#   - describes the libraries of the [zfc] submodule, whose sources have
#     no rocqdoc headers.
#
# A library that no group names is kept, in a final group "Other".
#
# Usage: perl doc/toc.pl html/toc.html

use strict;
use warnings;
use utf8;    # this script's own text contains non-ASCII characters

my $intro = <<'HTML';
<p><b>rocq-sets</b> is a Rocq library of sets in the style of
Zermelo–Fraenkel set theory.  It provides a type <code>ZFSet</code> with
extensional equality&mdash;two sets with the same members are equal.</p>
<p>Import <code>zf.ZFSets</code> to use the core library.  Open
<code>zf_scope</code> to enable notations.</p>
HTML

# [ group title, description, libraries in order ]
my @groups = (
  [ 'Start here',
    'A guided tour of the library, and two worked examples that use sets
     as the values of a denotational semantics.',
    [qw(zf.Overview zf.examples.STLC zf.examples.CC)] ],
  [ 'The set theory',
    'What <code>zf.ZFSets</code> exports.  <code>ZFSetCore</code> defines
     the type and the primitive operations; <code>ZFDefs</code>,
     <code>ZFNotation</code> and <code>ZFSetFacts</code> give the derived
     operations, their notations and their laws; the remaining modules
     develop particular topics.',
    [qw(zf.ZFSets zf.quot.ZFSetCore zf.quot.ZFDefs zf.quot.ZFNotation
        zf.quot.ZFSetFacts zf.quot.Foundation zf.quot.Diagonal
        zf.quot.Projections zf.quot.PiFacts)] ],
  [ 'Universes',
    'Grothendieck universes: sets closed under the set-formers.  Not
     exported by <code>zf.ZFSets</code>; require it explicitly.',
    [qw(zf.quot.Universes)] ],
  [ 'The representation',
    '<code>ZFSet</code> is a quotient of the type <code>Ens</code> of
     well-founded trees.  These modules define <code>Ens</code> and its
     operations.  Users of the library do not need them.',
    [qw(zf.zfc.Sets zf.zfc.Axioms zf.zfc.Cartesian zf.zfc.Omega
        zf.zfc.Hierarchy zf.ens.EnsDefs zf.ens.EnsNotation zf.ens.EnsLib
        zf.ens.EnsNat)] ],
  [ 'Axioms',
    'The axioms that the library assumes, and what it derives from them.',
    [qw(zf.utils.basics zf.utils.axioms)] ],
);

# One-line descriptions for libraries without rocqdoc headers.
my %note = (
  'zf.zfc.Sets'      => 'The type <code>Ens</code> of well-founded trees (sets, numbers, couples); extensional equality, membership and inclusion.',
  'zf.zfc.Axioms'    => 'The set-formers on <code>Ens</code>: empty set, pairing, union, intersection, power set, separation; and the ZF axioms they satisfy.',
  'zf.zfc.Cartesian' => 'Ordered pairs and cartesian products on <code>Ens</code>.',
  'zf.zfc.Omega'     => 'Natural numbers on <code>Ens</code>, and the set <code>Omega</code>.',
  'zf.zfc.Hierarchy' => 'Small sets and Grothendieck universes on <code>Ens</code>: the injections between universe levels and the sets of all sets of a level.',
);

my $file = shift or die "usage: toc.pl html/toc.html\n";
open my $in, '<:encoding(UTF-8)', $file or die "$file: $!";
my $html = do { local $/; <$in> };
close $in;

$html =~ m{(<div id="toc">\n)(.*?)(</div>)}s or die "$file: no table of contents\n";
my ($before, $toc, $after) = ($`, $2, $3 . $');
my $open = $1;

# One block per library: its <h2> line and the list that follows.
my (%block, @order);
for my $b (split /(?=<h2><a href=")/, $toc) {
    next unless $b =~ m{^<h2><a href="([\w.]+)\.html">};
    $block{$1} = $b;
    push @order, $1;
}

my %seen;
my $out = qq{<div class="toc-intro">\n$intro</div>\n};
my $emit = sub {
    my ($title, $blurb, $libs) = @_;
    my @have = grep { exists $block{$_} } @$libs;
    return unless @have;
    $out .= qq{<h1 class="toc-group">$title</h1>\n};
    $out .= qq{<p class="toc-blurb">$blurb</p>\n} if $blurb;
    for my $lib (@have) {
        my $b = $block{$lib};
        $b =~ s{(</h2>\n)}{$1<p class="libnote">$note{$lib}</p>\n} if $note{$lib};
        $out .= $b;
        $seen{$lib} = 1;
    }
};
$emit->(@$_) for @groups;
$emit->('Other', '', [ grep { !$seen{$_} } @order ]);

open my $o, '>:encoding(UTF-8)', $file or die "$file: $!";
print $o $before, $open, $out, $after;
close $o;
