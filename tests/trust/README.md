# Trusted-base safety tests

Minimal single-fault tests for the open categories in `TODO.md` section 2:
arrays, `forall`, calls, loops, and products.

Each refused test targets one check in `compiler/conditions/` or
`compiler/products/` so that dropping or weakening that check flips the
test to `WRONGLY_PROVEN`. Paired positive controls (`proven`) check that
tightening the same rule does not accidentally reject valid code.

That `arcproof fmt` changes nothing a second time and keeps every verdict is a step of the checks on GitHub (`.github/workflows/ci.yml`).
