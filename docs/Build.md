# Rebuilding the proof and guide

The PDF sources are [Proof.md](Proof.md), [note.css](note.css), [typeset.cjs](typeset.cjs) and [Guide.html](Guide.html). The guide contains the diagrams as accessible inline SVG. No external image files or network requests are needed during printing. Rebuilding the documents is optional for checking the Lean proofs.

Use a recent Node.js with npm and a Chromium-based browser. For the archived layout the fonts were Cambria, Calibri and Consolas on Windows. Other font metrics can change wrapping. Run these commands in the repository root.

```sh
npm install --no-save --package-lock=false --ignore-scripts katex@0.16.22
node docs/typeset.cjs
```

If an existing KaTeX 0.16.22 distribution is available, pass its absolute `dist` directory as the first argument to the script and omit installation. The generated `docs/Proof.html` refers to the local KaTeX stylesheet and fonts. Regenerate it after moving the project.

Open `docs/Proof.html` and `docs/Guide.html` locally. Print each to PDF at 100% on A4 with margins set to none, background graphics enabled and browser headers and footers disabled. The expected page counts are four and three. Check that each footer is clear of the text.

For example, in a POSIX shell with Chromium on the path and a repository path containing no spaces, use

```sh
chromium --headless --no-pdf-header-footer --print-to-pdf="$PWD/Proof.pdf" "file://$PWD/docs/Proof.html"
chromium --headless --no-pdf-header-footer --print-to-pdf="$PWD/Guide.pdf" "file://$PWD/docs/Guide.html"
```

Metadata, browser versions and fonts affect byte-level output. The archived PDFs are the reference rendering. The Lean package uses only the pinned toolchain and has no dependency on this document build.
