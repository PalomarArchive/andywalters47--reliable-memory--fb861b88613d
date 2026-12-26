module

public import Gacs.Paper.Time19.PressureRipeRangeGerm

/-! §21.12. The March price of a germ, counted from the first cell of its color at the center place of its colony,
and not from time 0. The proof is the one of `invested`, with the color carried along. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase.Pressure.Ripe
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 750000
noncomputable section

variable {c : ℤ} {t a : Time} {d : Bool} {s : Level}
variable {p : Design} {δ : ℝ} {j : Stage p δ} {q r : Time}
variable {z : D s} {w : Input (Control.S s)}

/-- A germ which stays a germ keeps its color. -/
theorem germColor (step : Follows w z) (old : w.center.2.kind = .germ) (on : z.kind = .germ) :
    z.core.val.color = w.center.2.core.val.color := by
  have alive : w.center.2.kind.live := by simp [old,Kind.live]
  have live : z.kind.live := by simp [on,Kind.live]
  have keep : change w = proceed w z.death := by
    rcases (step.survivor alive live).2 with e|⟨_,_,e⟩
    · exact e.2
    have new := step.kind.symm.trans on
    rw [e] at new
    exact (Kind.noConfusion new)
  obtain ⟨r,eq⟩ := step.on live.1
  rw [eq,put_core,keep]
  rfl

/-- Every germ of color d of the colony centered at c has paid its age since the date a. -/
def inkCost (j : Stage p δ) (c : ℤ) (d : Bool) (a t : Time) :=
  ∀ i : Address j.s, (col j c i.val t).kind = .germ →
    (col j c i.val t).core.val.addr = i → (col j c i.val t).core.val.color = d →
      a+(ticksAt (col j c i.val t):Time)*j.s.low ≤ t

theorem inkCost.step (early : q ≤ t) (delay : r+j.s.low ≤ t)
    (none : ∀ v < a, (j.data c v).kind = .germ → (j.data c v).core.val.color ≠ d)
    (atQ : inkCost j c d a q) (atR : inkCost j c d a r) {i : Address j.s}
    (same : col j c i.val q = col j c i.val r) (on : j.present (body j c i.val) q)
    (act : Follows (atCol j c i.val q) (col j c i.val t))
    (live : (col j c i.val t).kind = .germ) (addr : (col j c i.val t).core.val.addr = i)
    (ink : (col j c i.val t).core.val.color = d) :
    a+(ticksAt (col j c i.val t):Time)*j.s.low ≤ t := by
  rcases previousKind act ((p.present _ _).mp on) live with old|born
  · have label : (col j c i.val q).core.val.addr = i := (captured act old live).1.symm.trans addr
    have hue : (col j c i.val q).core.val.color = d := (germColor act old live).symm.trans ink
    have paid := atR i (same ▸ (show (col j c i.val q).kind = .germ from old)) (same ▸ label)
      (same ▸ hue)
    rw [←same] at paid
    have charge : ticksAt (col j c i.val t) ≤ ticksAt (col j c i.val q) + 1 := tickPrice act old live
    refine (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr charge) zero_le) a).trans ?_
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,←add_assoc]
    exact (add_le_add_left paid _).trans delay
  have reset : (col j c i.val t).marchWait.val = p₁ := congrArg Fin.val (latentBoth act born live).2
  rw [ticksAt,reset,Nat.sub_self,Nat.add_zero]
  let u := atCol j c i.val q
  rcases act.germ born live with fresh|⟨r',b,terms,src,pos,copy⟩
  · have zero : (col j c i.val t).core.val.age.val = 0 := congrArg (fun x => x.age.val) fresh
    have mid : i.val = center j.s := (congrArg Subtype.val addr).symm.trans
      (congrArg (fun x => x.addr.val) fresh)
    rw [zero,Nat.mul_zero,Nat.cast_zero,zero_mul,add_zero]
    by_contra! before
    have place : col j c i.val t = j.data c t := by rw [mid,col,bodyCenter]
    rw [place] at live ink
    exact none t before live ink
  let k := (u.side r').2.core.val.addr
  have label : (col j c i.val t).core.val.addr = b := congrArg (fun x => x.addr) copy
  have place : k.val = i.val+sign r' := by rw [←addr,label];exact pos
  have see := ((animate_iff _ _).mp terms.2).2.2
  have atK := sameRootSide (i:=i) (j:=j) (c:=c) (r:=r') (q:=q) see place
  change col j c k.val q = (u.side r').2 at atK
  have hue : (col j c i.val t).core.val.color = (u.side r').2.core.val.color :=
    congrArg (fun x => x.color) copy
  have back := atQ k (by rw [atK];exact src) (by rw [atK]) (by rw [atK];exact hue.symm.trans ink)
  rw [atK,ticksAt] at back
  have age : (col j c i.val t).core.val.age = (u.side r').2.core.val.age :=
    congrArg (fun x => x.age) copy
  rw [age]
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _))
    zero_le) a).trans (back.trans early)

/-- `priorWide` from the clean ground itself, at any date. -/
theorem priorClean (start : j.startBirth)
    (ground : ∀ i : Address j.s, ∀ v ≤ t, Fourteen.guard j.M j.h (body j c i.val) v true) {i : Address j.s}
    (live : (col j c i.val t).kind.live) :
    ∃ q r, ⌊q⌋₊ < ⌊t⌋₊ ∧ q+j.s.low/4 ≤ t ∧ r < q ∧ r+j.s.low ≤ t ∧
      col j c i.val q = col j c i.val r ∧ j.present (body j c i.val) q ∧
      Follows (atCol j c i.val q) (col j c i.val t) := by
  let z := body j c i.val
  obtain ⟨v,early,sw,eq,_⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite z t
  change j.h z t = j.h z v at eq
  change (j.cell (j.h z t)).2.kind.live at live
  rw [eq] at live
  have checked := ground i v early
  have old : ¬ Control.firstRead (j.data z v) := fun h => live.2 h.1
  have on : j.present z v := (p.present _ _).mpr live.1
  obtain ⟨r,stamp,next,present,_,_⟩ := Stage.trace_old start checked sw on old
  have lower := Fourteen.lower j.ok.2 stamp next present (own_guard _ checked)
  obtain ⟨q,rq,lag,_,seen,act⟩ := Fourteen.observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite stamp next present checked
  have delay : q + j.s.low/4 ≤ v := lag
  have qv : q < v := (lt_add_of_pos_right _ (by have := (limits j.s).2.2.1;positivity :
    (0:Time) < j.s.low/4)).trans_le delay
  change j.h z q = j.h z r at seen
  refine ⟨q,r,?_,delay.trans early,rq,lower.trans early,?_,?_,?_⟩
  · obtain ⟨m,date⟩ := switches_integer (Nineteen.grid p.qread j.w j.n) sw
    rw [date] at qv early
    exact lt_of_lt_of_le ((Nat.floor_lt (by exact zero_le)).mpr qv) (Nat.le_floor early)
  · change (j.cell (j.h z q)).2 = _
    rw [seen];rfl
  · change j.M.L.present (j.h z q)
    rw [seen];exact present
  change Follows _ (j.cell (j.h z t)).2
  rw [eq]
  exact j.physical _ _ _ act

/-- If the center place of a colony shows no germ of color d before a, then every germ of this colony and color
has paid 132 lower dwells for each age since a. -/
theorem investedInk (start : j.startBirth)
    (ground : ∀ i : Address j.s, ∀ v ≤ t, Fourteen.guard j.M j.h (body j c i.val) v true)
    (none : ∀ v < a, (j.data c v).kind = .germ → (j.data c v).core.val.color ≠ d) :
    inkCost j c d a t := by
  suffices ∀ m : ℕ, ∀ v : Time, ⌊v⌋₊ = m →
      v ≤ t → inkCost j c d a v from this _ t rfl le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v date paid i live addr ink
    have ok : (col j c i.val v).kind.live := by rw [live];decide
    obtain ⟨q,r,older,lag,rq,delay,same,on,act⟩ := priorClean start
      (fun i u h => ground i u (h.trans paid)) ok
    have early : q ≤ v := le_self_add.trans lag
    have atQ := ih _ (older.trans_eq date) q rfl (early.trans paid)
    have atR := ih _ ((Nat.floor_mono rq.le).trans_lt (older.trans_eq date)) r rfl
      (rq.le.trans (early.trans paid))
    exact atQ.step early delay none atR same on act live addr ink

#print axioms investedInk

end
end Gacs.Paper.Frontier.Time19.Chase.Pressure.Ripe
