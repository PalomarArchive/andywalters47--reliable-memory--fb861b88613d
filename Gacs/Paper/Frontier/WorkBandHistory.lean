module

public import Gacs.Paper.Frontier.WorkBandPast

/-! Actual switches of each individual column after the first
quarter furnish the tape-loader history on an ordinary passage. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


open Gap15
/-- The first charged call has enough warm history, even if this
is only the intact portion surrounding one decoder job. -/
def launchRoom (j : Stage D δ) (o : ℤ) (lo : Time) (r : Fin 3) :=
  ∀ i, i < j.s.Q → heightAt j o i lo + 7000 < threshold j.s r

theorem Pass.earlyStart (g : Pass j o lo hi pivot r) : launchRoom j o lo r := by
  intro i on
  have small := g.span.small on
  have cost := compute j.s g.span.room
  have origin : j.s.compute ≤ Wave.origin j.s r := Nat.le_add_right _ _
  have := (stages j.s).1
  unfold threshold
  omega

namespace Passage
variable (b : Passage j o lo hi pivot r)
include b

theorem thawed (fee : launchRoom j o lo r) (on : i < j.s.Q)
    (start : lo ≤ u) (stop : u ≤ hi)
    (phase : threshold j.s r ≤ heightAt j o i u + 4) : EarlyStrip.margin j lo < u := by
  by_contra! bad
  have cap := b.drift (k:=2820) on le_rfl start stop (by rw [Nat.cast_ofNat]; exact bad)
  have former := fee i on
  omega


theorem identified (on : i < j.s.Q) (inside : t ∈ Set.Icc lo hi) :
    registeredAt D.toTower j.n i (j.h (point j o i) t) := by
  let z := headAt j.r j.h ⟨point j o i,t⟩
  have row := (b.strip.rows _ inside).cohort
  have kind : z.kind = .member := (row.2 _ on).2
  have law : Twelve.legal z.toHead := j.legal_read _ _
  have fit : innerAddr j.s z.addr := by simpa only [Twelve.legal,kind] using law
  exact ⟨kind,(Int.emod_eq_of_lt fit.1 fit.2).symm.trans (row.1.2 i on)⟩

theorem initial (fee : launchRoom j o lo r) (on : i < j.s.Q) (age : heightAt j o i u + 1 = threshold j.s r)
    (ready : lo ≤ u) (before : u ≤ hi)
    (act : PhysicalRead j.A (point j o i) u t)
    (next : heightAt j o i t = threshold j.s r) :
    Nonempty (Past D.toTower j.n i r (j.h (point j o i) t)) := by
  have changed : j.h (point j o i) u ≠ j.h (point j o i) lo := by
    intro same
    have s := fee i on
    unfold heightAt Ballot.ageAt at age
    rw [same] at age
    unfold heightAt Ballot.ageAt at s
    omega
  let x := point j o i
  obtain ⟨w,l,m,p⟩ := change_between j.ground.regular.right ready changed
  obtain ⟨v,h,s,e,a⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x u
  have past := l.trans_le (a w m p)
  obtain ⟨d,q⟩ := (b.run on).read_switch past (h.trans before) s
  have same : j.h x (max lo d) = j.h x d :=
    q.held _ (le_max_right _ _) (max_lt past q.before)
  have mem := b.identified on (t:=max lo d)
    ⟨le_max_left _ _,(max_lt past q.before).le.trans (h.trans before)⟩
  change registeredAt _ _ _ (j.h x _) at mem
  rw [same] at mem
  change j.h x u = j.h x v at e
  have first : Ten.produced j.M.L j.M.Tr (Ten.neighborhood j.M.L j.M.B (atTime j.h d) x)
      (j.h x u) := by erw [e];exact q.called
  exact ⟨Past.start mem (b.identified on ⟨ready,before⟩) age next
    ⟨_,rfl,first⟩ ⟨_,rfl,act.called⟩⟩

theorem through (on : i < j.s.Q) (warm : EarlyStrip.margin j lo < t) (order : t ≤ u)
    (before : u ≤ hi) (rise : heightAt j o i t = threshold j.s r)
    (stop : heightAt j o i u ≤ resetAge j.s r)
    (init : Nonempty (Past D.toTower j.n i r (j.h (point j o i) t))) :
    Nonempty (Past D.toTower j.n i r (j.h (point j o i) u)) := by
  let x := point j o i
  have st : lo ≤ t := le_self_add.trans warm.le
  have alive := b.run on
  have life : MemberRun j.A x t u := ⟨j.ground,order,
    fun k h => alive.live _ ⟨st.trans h.1,h.2.trans before⟩,
    fun k h => alive.tests _ ⟨st.trans h.1,h.2.trans before⟩⟩
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x order
  have each (k : ℕ) (bound : k ≤ g.n) :
      Nonempty (Past D.toTower j.n i r (j.h x (g.date k))) := by
    induction k with
    | zero => rw [g.first];exact init
    | succ k ih =>
      have prev := Nat.le_of_succ_le bound
      obtain ⟨old⟩ := ih prev
      by_cases stay : j.h x (g.date (k+1)) = j.h x (g.date k)
      · rw [stay]; exact ⟨old⟩
      obtain ⟨w,call,eq⟩ := PairGrid.active (A:=j.A) g life bound stay
      have lo' := (g.point prev).1
      have hi' := (g.point prev).2.1
      have d : g.date k ∈ Set.Icc lo hi := ⟨st.trans lo',hi'.trans before⟩
      have up := (ordinary_upper (j.pin_step life g bound)).resolve_right (fun rev =>
        (Ballot.notCut b.strip on b.time _ ⟨st.trans (g.point bound).1,(g.point bound).2.1.trans before⟩).ne rev.2)
      refine ⟨old.extend (b.identified on d) ⟨?_,?_⟩ up ⟨_,eq,call.called⟩⟩
      · exact rise.symm.le.trans (b.strip.monotone on warm.le lo' d.2)
      exact le_trans (b.strip.monotone on (warm.le.trans lo') hi' before) stop
  have finish := each _ le_rfl
  rw [g.last] at finish
  exact finish

theorem self (fee : launchRoom j o lo r) (on : i < j.s.Q) (warm : EarlyStrip.margin j lo < u) (endAt : u ≤ hi)
    (load : heightAt j o i u = resetAge j.s r) :
    Nonempty (Past D.toTower j.n i r (j.h (point j o i) u)) := by
  have q := interval j.s r b.room
  have h : j.s.compute ≤ Wave.origin j.s r := Nat.le_add_right _ _
  have size := (stages j.s).1
  have pos : 0 < threshold j.s r := by unfold threshold;omega
  have high : threshold j.s r < resetAge j.s r := by unfold threshold resetAge;omega
  let x := point j o i
  let bound := threshold j.s r - 1
  have start : heightAt j o i lo < bound := by have := fee i on;unfold bound;omega
  have order : lo ≤ u := le_self_add.trans warm.le
  have life : MemberRun j.A x lo u :=
    ⟨j.ground,order,fun v a => (b.run on).live _ ⟨a.1,a.2.trans endAt⟩,
      fun v a => (b.run on).tests _ ⟨a.1,a.2.trans endAt⟩⟩
  have stop : bound < heightAt j o i u := by unfold bound;omega
  obtain ⟨d,date,la,last,call,before,after,_⟩ := sourceAt life
    (fun v h => Ballot.notCut b.strip on b.time v ⟨h.1,h.2.trans endAt⟩)
    bound 0 (fun _ => ()) (fun _ => ()) (by
      intro f i l change
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) f life l change
      exact ⟨w,act,eq,fun _ => (ite_self _).symm⟩)
    start stop
  have rise : heightAt j o i d + 1 = threshold j.s r :=
    (congrArg (·+1) before).trans (Nat.sub_add_cancel pos)
  have began : heightAt j o i date = threshold j.s r := after.trans (Nat.sub_add_cancel pos)
  have stopD := call.before.le.trans (last.trans endAt)
  have warmD := b.thawed fee on la.le stopD (by omega)
  exact b.through on (warmD.trans call.before) last endAt began load.le
    (b.initial fee on rise la.le stopD call began)

end Passage

theorem Stretch.identified (b : Stretch j o lo hi pivot) (on : i < j.s.Q) (inside : t ∈ Set.Icc lo hi) :
    registeredAt D.toTower j.n i (j.h (point j o i) t) :=
  (b.passage 0).identified on inside

end
end Gacs.Paper.Frontier.WorkBand
