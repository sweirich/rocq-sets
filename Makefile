
all: Makefile.coq
	@+$(MAKE) -f Makefile.coq all

clean: Makefile.coq
	@+$(MAKE) -f Makefile.coq cleanall
	@rm -rf html
	@rm -f Makefile.coq Makefile.coq.conf

# HTML documentation with rocqdoc, in html/ (start at html/toc.html).
# The page header, footer and stylesheet are in doc/; doc/tidy.pl tidies
# the pages and makes the proofs collapsible.
DOCFLAGS := --toc-depth 2 --no-lib-name --index identifiers \
            --with-header doc/header.html --with-footer doc/footer.html

doc: all
	@rm -rf html
	@+$(MAKE) -f Makefile.coq html COQDOCEXTRAFLAGS="$(DOCFLAGS)"
	@cp doc/coqdoc.css html/coqdoc.css
	@perl -0pi doc/tidy.pl html/*.html
	@perl doc/toc.pl html/toc.html
	@cp html/toc.html html/index.html

Makefile.coq: _CoqProject
	rocq makefile -f _CoqProject -o Makefile.coq

force _CoqProject Makefile: ;

%: Makefile.coq force
	@+$(MAKE) -f Makefile.coq $@

.PHONY: all clean doc force
