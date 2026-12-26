module

public import Mine.LinkStatic
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. One call against a linked neighbour, for live cells of any kind at an interior place. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fifteen Nineteen Twenty Seventeen
open LipCount
open Fourteen hiding potential height
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s} {r : Bool}

/-- One call of a live non-member that stays live: it keeps kind and address and ages by at most one,
or it turns from the last age into a member of age 0. -/
inductive Aged (i : Ten.Input (Control.S s)) (z : Control.D s) : Prop
  | keep (kind : z.kind = i.center.2.kind) (addr : z.repair.addr = (Control.cells i).center.addr)
      (age : z.repair.age = (Control.cells i).center.age) : Aged i z
  | grow (kind : z.kind = i.center.2.kind) (addr : z.repair.addr = (Control.cells i).center.addr)
      (young : (Control.cells i).center.age.val < s.U-1)
      (age : z.repair.age.val = (Control.cells i).center.age.val+1) : Aged i z
  | turn (kind : z.kind = .member) (addr : z.repair.addr = asAddress (Control.cells i).center)
      (last : (Control.cells i).center.age.val = s.U-1) (age : z.repair.age.val = 0) : Aged i z

theorem aged (step : Control.Follows i z) (live : i.center.2.kind.live) (other : i.center.2.kind ≠ .member)
    (now : z.kind.live) : Aged i z := by
  have head := step.head now.1
  rcases (step.survivor live now).2 with ⟨_,e⟩|⟨f,_,e⟩
  · rw [e] at head
    have kind : z.kind = i.center.2.kind := by
      have h := congrArg Head.kind head; exact h
    have addr : z.repair.addr = (Control.cells i).center.addr := by
      have h := congrArg Head.addr head; exact h
    have age : z.repair.age = Control.ageOut i := congrArg Head.age head
    rw [Control.ageOut,ite_eq_right (fun h => other h.1),Control.movement,Control.marchStep_eq] at age
    change _ = (march (Control.cells i) i.center.2.marchWait).1.age at age
    unfold march at age
    split_ifs at age with go
    · exact .grow kind addr go.2.2.1 (by rw [age,(plus_age go.2.2.1).1])
    exact .keep kind addr age
  rw [e] at head
  exact .turn (congrArg Head.kind head) (congrArg Head.addr head) f.1
    (congrArg Fin.val (congrArg Head.age head))

theorem place_same {x y : Cell s} (h : y.addr = x.addr) : place y = place x := by
  unfold place index; rw [h]

theorem place_turned {x y : Cell s} (h : y.addr = asAddress x) : place y = place x := by
  unfold place index
  rw [h]
  change ((x.addr.val % (s.Q:ℤ)) % s.Q) = _
  rw [Int.emod_emod]

theorem shifts_last {x y : Cell s} (last : x.age.val = s.U-1) (zero : y.age.val = 0) : shifts x y 1 := by
  have big := Fifteen.long_age s
  refine shifts_of fun a ha => ?_
  unfold represents at *
  rw [zero,Int.cast_add,ha,last,Nat.cast_zero,Int.cast_one]
  have : ((s.U-1+1:ℕ):ZMod s.U) = 0 := by rw [show s.U-1+1 = s.U by omega,ZMod.natCast_self]
  push_cast at this
  exact this

/-- One call of a live cell that stays live moves the clock by at most one. -/
theorem small_shift (step : Control.Follows i z) (live : i.center.2.kind.live) (now : z.kind.live) :
    ∃ n : ℤ, |n| ≤ 1 ∧ shifts (Control.cells i).center z.repair.toCell n := by
  by_cases m : i.center.2.kind = .member
  · have mz : z.kind = .member := (after_member step m).resolve_right (fun h => now.2 h.1)
    cases turned step m mz with
    | stay h => exact ⟨0,by norm_num,h⟩
    | rise h => exact ⟨1,by norm_num,h⟩
    | pull h => exact ⟨_,by cases i.center.2.raise <;> simp [sign],h⟩
  cases aged step live m now with
  | keep _ _ age => exact ⟨0,by norm_num,shifts_zero age⟩
  | turn _ _ last age => exact ⟨1,by norm_num,shifts_last last age⟩
  | grow _ _ _ age =>
    refine ⟨1,by norm_num,shifts_of fun a ha => ?_⟩
    unfold represents at *
    rw [age,Int.cast_add,ha]
    push_cast; rfl

/-- What a call of the live cell c against its linked neighbour y leaves behind in z. -/
structure Called (c y z : Cell s) : Prop where
  place : place z = place c
  near : ∀ a, representsOn z a → ∃ b, representsOn y b ∧ |a-b| ≤ 2
  both : c.kind = .member → y.kind = .member → z.kind = .member ∧ Close z y
  own : c.kind = .member → y.kind ≠ .member →
    z.kind = .member ∧ z.age.val = 0 ∧ z.addr = c.addr ∧ c.age.val = 0 ∧ y.age.val = s.U-1
  other : c.kind ≠ .member → y.kind = .member → y.age.val = 0 ∧ c.age.val = s.U-1 ∧
    ((z.kind ≠ .member ∧ z.age.val = s.U-1) ∨ (z.kind = .member ∧ z.age.val = 0))
  turn : c.kind ≠ .member → z.kind = .member → c.age.val = s.U-1 ∧ z.age.val = 0

theorem link_call (step : Control.Follows i z) (live : i.center.2.kind.live) (now : z.kind.live)
    (adj : i.adjacent r = true)
    (link : siblings (Control.cells i).center ((Control.cells i).side r) r)
    (inside : ¬endCell r (Control.cells i).center.toHead) :
    Called (Control.cells i).center ((Control.cells i).side r) z.repair.toCell := by
  have lc : Twelve.legal (Control.cells i).center.toHead := Control.legal_actor i.center
  have ly : Twelve.legal ((Control.cells i).side r).toHead := Control.legal_actor (i.side r)
  obtain ⟨_,matched,own,other,near⟩ := link_static lc ly link inside
  have big : 210 ≤ s.Q ∧ 4*s.Q ≤ s.U := ⟨(stages s).1,le_add_self⟩
  have mem (m : i.center.2.kind = .member) : z.kind = .member :=
    (after_member step m).resolve_right (fun h => now.2 h.1)
  have turn : i.center.2.kind ≠ .member → z.kind = .member →
      (Control.cells i).center.age.val = s.U-1 ∧ z.repair.age.val = 0 := by
    intro m n
    cases aged step live m now with
    | keep k => exact (m (k.symm.trans n)).elim
    | grow k => exact (m (k.symm.trans n)).elim
    | turn _ _ a b => exact ⟨a,b⟩
  refine ⟨?_,?_,fun m n => ⟨mem m,?_⟩,fun m n => ?_,fun m n => ?_,turn⟩
  · by_cases m : i.center.2.kind = .member
    · exact place_same (addr_call step m (mem m) (member_regular lc m))
    cases aged step live m now with
    | keep _ a => exact place_same a
    | grow _ a => exact place_same a
    | turn _ a => exact place_turned a
  · obtain ⟨n,hn,go⟩ := small_shift step live now
    intro a ha
    obtain ⟨b,hb,d⟩ := near _ (shift_back go ha)
    refine ⟨b,hb,?_⟩
    rw [abs_le] at *; omega
  · exact close_call step m (mem m) adj (matched m n) link
  · obtain ⟨c0,y1⟩ := own m n
    have mz := mem m
    refine ⟨mz,?_,addr_call step m mz (member_regular lc m),c0,y1⟩
    have head := step.head now.1
    rcases (step.survivor live now).2 with ⟨_,e⟩|⟨f,_,_⟩
    swap
    · have : (Control.cells i).center.age.val = s.U-1 := f.1
      omega
    rw [e] at head
    have age : z.repair.age = Control.ageOut i := congrArg Head.age head
    suffices h : z.repair.age = (Control.cells i).center.age by
      change z.repair.age.val = 0; rw [h]; exact c0
    by_cases cold : (Control.cells i).center.frozen.val = 0
    · rw [Control.ageOut,ite_eq_right (fun h => h.2 cold),Control.movement,Control.marchStep_eq] at age
      change _ = (march (Control.cells i) i.center.2.marchWait).1.age at age
      unfold march at age
      split_ifs at age with go
      · exfalso
        have l := (go.2.2.2 r adj link).resolve_right fun permit => inside permit.2.1
        have p := (plus_age go.2.2.1).1
        rcases (link_facts _ _ _ l).1 with (⟨_,g,h⟩|⟨_,g,h⟩)|(⟨_,g,h⟩|⟨_,g,h⟩) <;> omega
      exact age
    rw [Control.ageOut,ite_eq_left ⟨m,cold⟩,Control.rephase] at age
    split_ifs at age with go paid
    · exact (n (pull_sees go r).2.1.that.1).elim
    · exact age
    exact age
  obtain ⟨y0,c1⟩ := other m n
  refine ⟨y0,c1,?_⟩
  cases aged step live m now with
  | keep k _ a => exact .inl ⟨fun h => m (k.symm.trans h),by rw [a]; exact c1⟩
  | grow _ _ g => omega
  | turn k _ _ a => exact .inr ⟨k,a⟩

variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {t v : Time}

/-- A live cell and a live cell one body away see each other, under a test. -/
theorem seen_adjacent (ck : guard j.M j.h x t true) (vt : v ≤ t) (short : t < v+2*j.M.P.upper)
    (here : (j.data x v).kind.live) (there : (j.data (Gap15.near j.A x r) v).kind.live)
    (hue : (j.data x v).core.val.color = (j.data (Gap15.near j.A x r) v).core.val.color) :
    (j.inputAt x v).adjacent r = true := by
  have hx := j.ground.letters (j.h x v) here
  have hy := j.ground.letters (j.h (Gap15.near j.A x r) v) there
  have pos : 0 < j.M.B := (limits j.s).2.1
  have nb : Ten.neighbor j.M.L j.M.B (atTime j.h v) x r (Gap15.near j.A x r) := by
    refine ⟨hx.1,hy.1,?_,?_⟩
    · change Ten.nearSide j.M.B x r (Ten.shift x r j.M.B)
      cases r <;> simp only [Ten.nearSide,Ten.shift,Bool.false_eq_true,ite_false,ite_true] <;> omega
    intro w hw bad
    have hw : Ten.straddles x (Ten.shift x r j.M.B) w := hw
    refine ck t le_rfl le_self_add v ⟨short,vt.trans le_self_add⟩ ⟨w,Ten.in_I.mpr ?_,bad⟩
    cases r <;> simp only [Ten.straddles,Ten.shift,Bool.false_eq_true,ite_false,ite_true] at hw ⊢ <;> omega
  have e := Ten.port_of_neighbor j.M.L (j.ground.regular.legal v) nb
  change (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h v) x)).adjacent r = true
  have a : ((Ten.neighborhood j.M.L j.M.B (atTime j.h v) x).side r) = j.h (Gap15.near j.A x r) v :=
    congrArg Prod.fst e
  have b : ((Ten.neighborhood j.M.L j.M.B (atTime j.h v) x).adjacent r) = true :=
    (congrArg Prod.snd e).trans (decide_eq_true ⟨rfl,p.fits_ink j.n hue⟩)
  simp only [ports]
  rw [ite_eq_left ⟨hx.1,by rw [a]; exact hy⟩]
  exact b

/-- One link of a ray at an interior place. -/
theorem Linked.called (h : Linked j x r t v) (ck : guard j.M j.h x t true)
    (inside : ¬endCell r (spot j x v).toHead) :
    Called (spot j x v) (spot j (Gap15.near j.A x r) v) (spot j x t) := by
  obtain ⟨b,q⟩ := h.seen
  have vt : v ≤ t := q.call.lt.le.trans q.le
  have adj := seen_adjacent (r:=r) ck vt q.short h.sib.1 h.sib.2.1 h.sib.2.2.2.1
  have site : (Control.cells (j.inputAt x v)).side r = spot j (Gap15.near j.A x r) v := by
    change ((j.inputAt x v).side r).2.repair.toCell = _
    rw [side_at adj]; rfl
  have now : (j.data x b).kind.live := by
    have := h.live
    unfold data at *; rwa [q.same] at this
  have link := h.sib
  rw [←site] at link
  have := link_call q.call.act h.sib.1 now adj link inside
  rw [site] at this
  rw [spot_congr q.same]
  exact this

/-- The places of a link, and the age lifts at the read. -/
theorem Linked.static (h : Linked j x r t v)
    (inside : ¬endCell r (spot j x v).toHead) :
    place (spot j (Gap15.near j.A x r) v) = place (spot j x v) + sign r ∧
    ∀ a, representsOn (spot j x v) a → ∃ b, representsOn (spot j (Gap15.near j.A x r) v) b ∧ |a-b| ≤ 1 := by
  have := link_static (Control.legal_actor (j.cell (j.h x v)))
    (Control.legal_actor (j.cell (j.h (Gap15.near j.A x r) v))) h.sib inside
  exact ⟨this.1,this.2.2.2.2⟩
end
end Gacs.Paper.Frontier.Stage
