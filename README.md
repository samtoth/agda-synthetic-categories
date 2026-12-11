<h1>
  Agda Synthetic Categories
  <img align="right" src="assets/logo-wide-transparent.svg" alt="The Agda-simplex logo" width="240">
  <br clear="right">
</h1>

An Agda development focussed on the synthetic theory of ∞-categories using simplicial
type theory. Visit [the forest](https://samtoth.github.io/agda-synthetic-categories)
to browse the resource and find out more about the project.

Have questions or just want to chat? Join our
[Discord server](https://discord.gg/Jfxv4jPTva)!

## Development

The easiest way to build or work on this project is using nix, and we provide a range
of targets for building, watching, and serving the site via the Makefile. To build
the project and set up a server you can run `make server` from the nix shell, with an
optional `PORT=` parameter (default: `1313`). To see all `make` targets run
`make help`.

### Installing without nix

To get working on the library without nix you will at minimum need a working
installation of Agda nightly version
[f369741](https://github.com/agda/agda/commit/f3697415ac835c4e0898fb7eb0a5a46e313c2065)
or newer. You can find the latest release binaries
[here](https://github.com/agda/agda/releases/). See also the Agda documentation:
[installing from source](https://agda.readthedocs.io/en/latest/getting-started/installation.html#option-2-install-the-development-version-of-agda-from-source-for-advanced-users).

We use [pre-commit](https://pre-commit.com/) (or the faster alternative
[prek](https://prek.j178.dev/)) to run a series of quality checks on contributions.
Pre-commit can be installed as a stand alone program or via
[Python](https://www.python.org/) using `python -m pip install pre-commit`. After it
is installed you can run the checks manually with `pre-commit run --all-files`, or
alternatively enable the automatic git hooks with `pre-commit install` (to disable
them later run `pre-commit uninstall`). Prek can be installed as a stand alone
program and is a drop in alternative to pre-commit, so it can be used with the same
commands as above, replacing `pre-commit` with `prek`.

In order to build the forest, you will need:

- [agda-forester](https://github.com/samtoth/agda-forester)
- [treelist](https://github.com/samtoth/treelist)
- [Forester version 5](https://sr.ht/~jonsterling/forester/)
- A tool to serve Forest locally. We use
  [Kento Okura's forest-server](https://github.com/kentookura/forest-server) by
  default, but you may choose other options. A python server target is provided in
  the makefile.

### Emacs mode

I have been using the emacs mode by the Topos Institute at
[github:ToposInstitute/forester.el](https://github.com/ToposInstitute/forester.el),
which works well when editing trees, but there is currently no solution for working
with literate agda in forests.

### Benchmarking

Benchmarking history is published at
[the benchmarks page](https://samtoth.github.io/agda-synthetic-categories/benchmarks/).
