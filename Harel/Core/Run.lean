import Harel.Core.Exec

/-!
# Running `EM`

How `EM.run` unfolds through `bind`, `pure`, `map`, `tryCatch` and the state operations: the
lemmas proofs about executable content rewrite with.
-/

namespace Harel.Core

section
variable {D : Datamodel}

theorem run_bind {α β : Type} (m : EM D α) (f : α → EM D β) (st : ExState D) :
    EM.run (m >>= f) st = match EM.run m st with
      | (.ok a, st') => EM.run (f a) st'
      | (.error e, st') => (.error e, st') := by
  simp only [EM.run, ExceptT.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind]
  rcases h : m st with ⟨r, st'⟩
  cases r <;> rfl

theorem run_pure {α : Type} (a : α) (st : ExState D) : EM.run (pure a : EM D α) st = (.ok a, st) :=
  rfl

theorem run_dm {α : Type} (f : D.Store → Except DmError α × D.Store) (st : ExState D) :
    EM.run (EM.dm f) st = ((f st.store).1, { st with store := (f st.store).2 }) := rfl

theorem run_modify (g : ExState D → ExState D) (st : ExState D) :
    EM.run (EM.modifyEx g) st = (.ok (), g st) := rfl

theorem run_get (st : ExState D) : EM.run EM.getEx st = (.ok st, st) := rfl

theorem run_throw {α : Type} (e : DmError) (st : ExState D) :
    EM.run (throw e : EM D α) st = (.error e, st) := rfl

theorem run_tryCatch {α : Type} (m : EM D α) (h : DmError → EM D α) (st : ExState D) :
    EM.run (tryCatch m h) st = match EM.run m st with
      | (.ok a, st') => (.ok a, st')
      | (.error e, st') => EM.run (h e) st' := by
  show (tryCatchThe DmError m h) st = _
  simp only [tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch, ExceptT.mk, bind,
    StateT.bind, EM.run, ExceptT.run]
  rcases hm : m st with ⟨r, st'⟩
  cases r <;> rfl

theorem run_map {α β : Type} (g : α → β) (m : EM D α) (st : ExState D) :
    EM.run (g <$> m) st = match EM.run m st with
      | (.ok a, st') => (.ok (g a), st')
      | (.error e, st') => (.error e, st') := by
  simp only [EM.run, ExceptT.run, Functor.map, ExceptT.map, ExceptT.mk, bind, StateT.bind]
  rcases hm : m st with ⟨r, st'⟩
  cases r <;> rfl

end

end Harel.Core
