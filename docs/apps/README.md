# Texts for the ArcFlare apps

A release of ArcProof has two files: `arcproof-linux-x64`, the compiler, and `arcproof-texts.json`, which the ArcFlare CLI
(`arcflare arcproof`) and ArcFlare Desktop install beside it. The JSON holds:

| In the JSON | From |
|---|---|
| `guide.md` | `docs/apps/guide.md` |
| `skills/arcproof/SKILL.md` | `docs/apps/SKILL.md` |
| `skills/arcproof/LIBRARY.md` | `docs/library.md` |
| `LICENSE` | `LICENSE` |
| `library/*.arcp` | `library/*.arcp` |

`.github/workflows/ci.yml` makes both files when a tag `v*` is pushed, after every test has passed. It checks every program in the
two skill texts and every library file with the new compiler first, and puts both files into a draft release.
