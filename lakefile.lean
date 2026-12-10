import Lake

open Lake DSL

/-- hareL4: Harel statecharts with W3C SCXML semantics, a verified interpreter and a proven
SCXML round trip. Lean core and `Std` only. -/
-- @tg: implements:: [[openspec:verification-hygiene#Licence]]
-- @tg: implements:: [[openspec:verification-hygiene#Dependency Policy]]
package hareL4 where
  version := v!"0.1.1"
  description := "Harel statecharts you can prove things about."
  license := "MIT OR Apache-2.0"
  licenseFiles := #["LICENSE-MIT", "LICENSE-APACHE"]
  keywords := #["software-verification", "statecharts", "scxml", "state-machines", "dsl"]
  homepage := "https://volland.github.io/hareL4/"
  leanOptions := #[⟨`autoImplicit, false⟩]

/-- Options every library builds with: warnings (including `sorry`) are errors. -/
-- @tg: implements:: [[openspec:verification-hygiene#Warnings Are Errors]]
def harelOptions : Array LeanOption :=
  #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩, ⟨`warningAsError, true⟩]

-- @tg: implements:: [[openspec:verification-hygiene#Layered Libraries]]
@[default_target] lean_lib «Harel.Core» where
  roots := #[`Harel.Core]
  leanOptions := harelOptions

@[default_target] lean_lib «Harel.Termination» where
  roots := #[`Harel.Termination]
  leanOptions := harelOptions

@[default_target] lean_lib «Harel.Native» where
  roots := #[`Harel.Native]
  leanOptions := harelOptions

@[default_target] lean_lib «Harel.Tape» where
  roots := #[`Harel.Tape]
  leanOptions := harelOptions

@[default_target] lean_lib «Harel.System» where
  roots := #[`Harel.System]
  leanOptions := harelOptions

@[default_target] lean_lib «Harel.Xml» where
  roots := #[`Harel.Xml]
  leanOptions := harelOptions

@[default_target] lean_lib «Harel.Scxml» where
  roots := #[`Harel.Scxml]
  leanOptions := harelOptions

@[default_target] lean_lib «Harel.Check» where
  roots := #[`Harel.Check]
  leanOptions := harelOptions

@[default_target] lean_lib «Harel.Dsl» where
  roots := #[`Harel.Dsl]
  leanOptions := harelOptions

@[default_target] lean_lib «Harel.Conformance» where
  roots := #[`Harel.Conformance]
  leanOptions := harelOptions

/-- The differential oracle: replays vertep's recorded runs through the Tape datamodel. -/
-- @tg: implements:: [[openspec:conformance#Differential Oracle]]
lean_exe «harel-oracle» where
  root := `HarelOracle

/-- The native run of the W3C IRP suite (`Tests/irp`). -/
-- @tg: implements:: [[openspec:conformance#Native IRP Run]]
lean_exe «harel-irp» where
  root := `HarelIrp

/-- `lake test`: the Lean test files, then the W3C IRP suite run natively (its vocabulary, then
every applicable test), then the import, export and import again of every document. -/
-- @tg: implements:: [[openspec:conformance#Native IRP Run]]
@[test_driver] script test do
  let run (cmd : String) (args : Array String) : IO UInt32 := do
    (← IO.Process.spawn { cmd, args }).wait
  for (cmd, args) in [("scripts/run_tests.sh", #[]), ("lake", #["build", "harel-irp"]),
      ("lake", #["exe", "harel-irp", "--vocab"]), ("lake", #["exe", "harel-irp"]),
      ("lake", #["exe", "harel-irp", "--normalise"])] do
    let code ← run cmd args
    if code != 0 then return code
  return 0
