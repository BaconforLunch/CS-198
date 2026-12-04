all: CoqMakefile
	$(MAKE) -f CoqMakefile

clean: CoqMakefile
	$(MAKE) -f CoqMakefile clean
	rm -f CoqMakefile CoqMakefile.conf .CoqMakefile.d

CoqMakefile CoqMakefile.conf: _CoqProject
	rocq makefile -f _CoqProject -o CoqMakefile

%: CoqMakefile
	$(MAKE) -f CoqMakefile $@

.PHONY: all clean