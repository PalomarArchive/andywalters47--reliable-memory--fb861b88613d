module

public import Gacs.Paper.Control.Medium

/-! The physical binding in L may add auxiliary tracks and update the result register on an occupied output. Each control lemma reads the same pure port tuple. The actual medium supplies the binding without any extra assumption. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} {i : Input (S s)} {d : D s}

structure Follows (i : Input (S s)) (d : D s) : Prop where
  clean : Pure i
  writes : ∃ x, d = put (update i) x

/-- A clean §10 execution supplies the exact coupled control update for either outcome of Rand. -/
theorem follows {v : S s} (a : Ten.produced (alphabet s) (step s) i v) :
    Follows (ports (alphabet s) i) v.2 :=
  ⟨ports_pure i,_,(produced i a).trans (put_id _).symm⟩

/-- A program writing the new result bits still supplies the same local binding. -/
theorem with_result (i : Input (S s)) (x : Decision) :
    Follows (ports (alphabet s) i) (put (step s i) x) := by
  rw [step_eq]
  exact ⟨ports_pure i,x,rfl⟩

/-- Kind is committed even on an erasure. -/
theorem Follows.kind (a : Follows i d) : d.kind = (change i).kind := by
  obtain ⟨x,rfl⟩ := a.writes
  rw [put_kind,update,commit_kind]

/-- A surviving output is exactly the parallel assembly, apart from the result register. -/
theorem Follows.on (a : Follows i d) (l : d.kind ≠ .vac) :
    ∃ x, d = put (assembled i (change i)) x := by
  rw [a.kind] at l
  obtain ⟨x,h⟩ := a.writes
  exact ⟨x,by rw [h,update,commit,ite_eq_right l]⟩

/-- The selected edit supplies the full head of each occupied output. -/
theorem Follows.head (a : Follows i d) (l : d.kind ≠ .vac) :
    d.repair.toHead = (change i).core.val.toHead := by
  obtain ⟨x,rfl⟩ := a.on l
  rw [put_repair]
  rfl

/-- On an inactive input the outgoing cell receives the exact initial assignment. -/
theorem Follows.activation (a : Follows i d) (p : ¬i.center.2.kind.live) (l : d.kind ≠ .vac) :
    d.repair.toCell = (change i).core.val := by
  rw [a.kind] at l
  obtain ⟨x,rfl⟩ := a.writes
  rw [put_repair,update,commit_inactive _ _ p l]

/-- A live input gives a live or dormant output, never an instant erasure. -/
theorem Follows.remains (a : Follows i d) (p : i.center.2.kind.live) : d.kind ≠ .vac := by
  rw [a.kind,change,ite_eq_right p.1,ite_eq_right p.2]
  exact living_stays i p

/-- The old inactive branch writes the actual selected data on every occupation. -/
theorem Follows.birth (a : Follows i d) (l : i.center.2.kind = .vac) :
    d.kind = birthKind (requests i) := by
  obtain ⟨x,rfl⟩ := a.writes
  rw [put_kind,from_empty i l]

/-- All fresh occupants reset the latent retry latch and both creation timers. -/
theorem Follows.fresh (a : Follows i d) (l : i.center.2.kind = .vac) (p : d.kind ≠ .vac) :
    d.kind = .latent ∧ d.death = Fourteen.fresh p₁ ∧ d.passive = loaded p₁ ∧
    ∀ j, d.req j = unloaded := by
  have b := (newborn (requests i) l).2.resolve_right (fun q => p (a.birth l |>.trans q))
  have f : Fourteen.birth (requests i) := by
    by_contra h
    rw [birthKind,ite_eq_right h] at b
    exact Kind.noConfusion (l.symm.trans b)
  obtain ⟨x,rfl⟩ := a.on p
  rw [put_kind,put_death,put_passive,put_req,change,ite_eq_left l,birthEdit,ite_eq_left f]
  refine ⟨rfl,rfl,rfl,fun j => ?_⟩
  exact ite_eq_left l

/-- On a retained physical letter the raw creating bit uses only the visible adjacency test. -/
theorem Follows.request (a : Follows i d) (l : i.center.2.kind ≠ .vac)
    (p : d.kind ≠ .vac) (j : Bool) :
    d.req j = guardedStep (i.adjacent j) (decide ((i.side j).2.kind ≠ .vac)) (decide (bold i j)) (i.center.2.req j) := by
  obtain ⟨x,rfl⟩ := a.on p
  rw [put_req]
  exact ite_eq_right l

/-- After a call of a present cell a germ or a latent holds the two color marks of this read. -/
theorem marks_write (a : Follows i d) (old : i.center.2.kind ≠ .vac) (on : d.kind = .germ ∨ d.kind = .latent) : d.syncWait = hueMarks i := by
  have h : (change i).kind = .germ ∨ (change i).kind = .latent := by rwa [a.kind] at on
  have no : (change i).kind ≠ .member := fun m => by rw [m] at h;revert h;decide
  obtain ⟨x,e⟩ := a.on (by rcases on with k|k <;> rw [k] <;> decide)
  have same (z : D s) : (put z x).syncWait = z.syncWait := by unfold put; split <;> rfl
  rw [e,same]
  change (if i.center.2.kind = .member ∧ (change i).kind = .member then syncClock i
    else if i.center.2.kind ≠ .vac ∧ ((change i).kind = .germ ∨ (change i).kind = .latent) then hueMarks i else 0 : Counter 128) = _
  exact (ite_eq_right fun k => no k.2).trans (ite_eq_left ⟨old,h⟩)

/-- A new germ records itself on side r, or it has the end record of a germ of its color, one address nearer to the center. -/
theorem Follows.bornEnds (a : Follows i d) (lat : i.center.2.kind = .latent) (on : d.kind = .germ) (r : Bool) :
    d.ends r = d.core.val.addr ∨ i.adjacent r = true ∧ (i.side r).2.kind = .germ ∧
      d.core.val.color = (i.side r).2.core.val.color ∧
      (i.side r).2.core.val.addr.val = d.core.val.addr.val + Twelve.sign r ∧ d.ends r = (i.side r).2.ends r := by
  have live : d.kind ≠ .vac := by rw [on];decide
  have off : ¬continuing i (change i) := fun v => v.1.2 lat
  have copy : d.core.val = (change i).core.val := a.activation (fun v => v.2 lat) live
  obtain ⟨x,e⟩ := a.on live
  have same (z : D s) : (put z x).ends = z.ends := by unfold put; split <;> rfl
  have w : d.ends r = birthEnds i (change i) r := by
    rw [e,same]
    change (if continuing i (change i) then endsStep i else birthEnds i (change i)) r = _
    rw [ite_eq_right off]
  by_cases h : heir i (change i) r
  · exact .inr ⟨h.2.1,h.2.2.1,by rw [copy];exact h.2.2.2.1,by rw [copy];exact h.2.2.2.2.1,w.trans (ite_eq_left h)⟩
  · exact .inl (by rw [w,birthEnds_own _ _ _ h,copy])

noncomputable def issuer (r : Rates s) : Issuer s (medium r) where
  fields := raw
  req := fun v => v.2.req
  agrees := fun _ _ => rfl
  occupied := fun _ => Iff.rfl
  bold := fun w x j => decide (bold (ports (alphabet s) (Ten.neighborhood (alphabet s) (medium r).B w x)) j)
  fitting := fun _ _ _ _ e => e.symm.imp (fun h => ⟨h.1,.inl h.2⟩) id
  strict := fun up _ _ f => f.resolve_left fun k => up k.1
  action := fun _ _ _ l p z => (follows z).request l p

end
end Gacs.Paper.Control
