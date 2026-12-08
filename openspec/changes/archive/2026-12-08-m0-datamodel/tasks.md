# Tasks

## 1. Interface

- [x] 1.1 `Datamodel.bindLoc` and `Datamodel.locName`, used by `foreach` and `namelist` (`@tg: implements:: [[openspec:datamodel#Datamodel Interface]]`)
- [x] 1.2 Annotate `execBlock`, `firstEnabled` (`Errors Become Events`) and `ctxOf` (`In Predicate Is Native`)

## 2. Tests

- [x] 2.1 `Tests/Datamodel.lean` with `@tg: verifies::` for Pure evaluation, Failing guard, Failing assignment, Null chart runs natively
- [x] 2.2 Leave *In with Tape*, *Tape Datamodel* and *Tape Replay Determinism* to `m2-tape-differential`

## 3. Docs and validation

- [x] 3.1 Update `tg.md/capabilities.md` and `tg.md/roadmap.md`
- [x] 3.2 Run `lake build`, the checks, `openspec validate --all --strict`, `tg check`, `tg ontology check`, `tg trace datamodel --gaps`
