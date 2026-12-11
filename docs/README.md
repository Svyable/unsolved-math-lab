# Docs / GitHub Pages

Development and publishing are GitHub-only: independent GitHub development, GitHub Pages deployment target, no Lovable layer or credit dependency.

- Source: `docs/` plain HTML + CSS, no build step, existing URLs preserved (`index.html`, assets, problem briefs).
- Pages: legacy source `main:/docs` currently; `.github/workflows/pages.yml` builds a Pages artifact from `docs/`, link-checks it on PRs, and deploys on `main` once Pages source is switched to GitHub Actions in repo settings. Until that switch, legacy deployment keeps serving the same `docs/` tree.
- Link check: `python3 scripts/check_links.py docs` validates internal href/src targets and anchors.
- New pages: add `docs/<slug>.html`, link from `docs/index.html` nav/programs, keep claim labels exact (proved / computational / written / conjecture).
