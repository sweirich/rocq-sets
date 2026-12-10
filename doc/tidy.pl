#!/usr/bin/env perl
# Post-process the HTML pages written by rocqdoc (run by `make doc`):
#
#   - drop the empty code blocks that rocqdoc emits between consecutive
#     comments, and the blank lines that pad every code block;
#   - fold each proof script, from [Proof] to [Qed] / [Defined] /
#     [Admitted], into a collapsed <details> element.
#   - link the name of a library of this project, where rocqdoc left it
#     unlinked (it links only the libraries that the file requires).
#
# Usage: perl -0pi doc/tidy.pl html/*.html

my $kw    = '<span class="id" title="keyword">';
my $proof = qr{${kw}Proof</span>(?:(?!${kw}Proof</span>).)*?${kw}(?:Qed|Defined|Admitted)</span>\.}s;

s{<div class="code">\s*(?:<br/>\s*)*</div>}{}g;
s{(<div class="code">)\s*(?:<br/>\s*)+}{$1\n}g;
s{(?:<br/>\s*)+(</div>)}{$1}g;

s{($proof)(\s*<br/>)?}{fold($1)}ge;

s{(?<!\#">)(<span class="id" title="library">(zf\.[\w.]+)</span>)}
 {-e "html/$2.html" ? qq{<a class="idref" href="$2.html">$1</a>} : $1}ge;

sub fold {
    my ($body) = @_;
    # The summary shows the [Proof.] line; the rest unfolds below it.
    $body =~ s{^(${kw}Proof</span>\.?)\s*(?:<br/>\s*)?}{};
    my $head = $1;
    return qq{<details class="proof"><summary>$head</summary>\n$body</details>\n};
}
