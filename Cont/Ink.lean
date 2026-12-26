module

public import Cont.Captured
public import Gacs.Paper.Frontier.RainGlassConverted

/-! **The first word of a new row is a printed word**, from its recent history only. `Glass.converted` asks for a clean strip since the
start of the trial. Its proof reads the strip only after the last date at which the row was not yet a full old arm. Here the strip is
clean from lo on, and s₀ is a date after lo+400H at which the row was not a full old arm. The proofs follow RainGlassTimeline, -Dates,
-Writer and -Converted. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}

variable {D : Design} {r : Stage D δ} {lo s₀ : Time}

structure Recent {P : Design} (j : Stage P δ) (o : ℤ) (lo s₀ h : Time) : Prop where
  first : 2*j.s.high ≤ lo
  start : lo+400*j.s.high ≤ s₀
  late : s₀+1033*(j.s.Q:Time)*j.s.high ≤ h
  old : 1200*(j.s.Q:Time)*j.s.high < h
  strip : ∀ {v t : Time}, t ≤ h → lo ≤ v → v ≤ t → t ≤ v+reachSpan j.s → Survey j o v t
  cold : ∀ d, ¬Mark j o s₀ d (12000*j.s.Q)

structure NearDates (s : Level) (v w t h : Time) : Prop extends CutDates s v w t h where
  near : w ≤ v+400*s.high

theorem nearDates (s : Level) (late : 1200*(s.Q:Time)*s.high < h) :
    ∃ v w, NearDates s v w (h-500*(s.Q:Time)*s.high) h := by
  let M := (s.Q:Time)*s.high
  have high := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  have q : (3:Time) ≤ s.Q := by exact_mod_cast (show 3 ≤ s.Q by have := (stages s).1;omega)
  have wide : 3*s.high ≤ M := mul_le_mul_of_nonneg_right q zero_le
  rw [mul_assoc] at late
  change 1200*M < h at late
  let w := h-1033*M
  let v := w-400*s.high
  have end₀ : h-500*M+500*M = h := tsub_add_cancel_of_le (by
    rify at wide high late ⊢; linarith only [wide,high,late])
  have berth : w+1033*M = h := tsub_add_cancel_of_le (by
    rify at wide high late ⊢; linarith only [wide,high,late])
  have back : v+400*s.high = w := tsub_add_cancel_of_le (by
    rify at wide high late berth ⊢; linarith only [wide,high,late,berth])
  have fee : oldLag s s.Q = 533*M := by unfold oldLag M;ring
  rw [mul_assoc]
  refine ⟨v,w,⟨?_,?_,by rw [mul_assoc]; exact berth,by rw [mul_assoc];exact end₀,?_,?_,?_⟩,back.ge⟩
  · rify at wide high late berth back ⊢;linarith only [wide,high,late,berth,back]
  · rify at high back ⊢;linarith only [high,back]
  · rw [fee]
    change w+533*M = h-500*M
    rify at berth end₀ ⊢;linarith only [berth,end₀]
  · rw [mul_assoc]
    change h+s.high ≤ h-500*M+512*M
    rify at end₀ high wide ⊢;linarith only [end₀,high,wide]
  · unfold reachSpan
    rw [mul_assoc]
    change h ≤ v+10000000*M
    rify at berth back high wide ⊢;linarith only [berth,back,high,wide]

theorem Recent.run (c : Recent r o lo s₀ h) (funds : funded r.s)
    {a : Time} (date : u ≤ h) (past : s₀ ≤ u) (warm : a+r.s.high < u) (full : Voted r o a u d) :
    ∃ v, lo ≤ v ∧ Passage r o v u d := by
  obtain ⟨n,ramp,minimal⟩ := pivot r warm full
  have last := ramp.2 n ⟨le_rfl,ramp.1⟩
  have lag : s₀ < n := by
    by_contra! early
    exact c.cold d (ramp.2 s₀ ⟨early,past⟩)
  have pos : 1 ≤ r.s.high := by
    unfold Level.high
    exact_mod_cast (show 1 ≤ Eleven.upper r.s.plan.R r.s.n from
      (scales_pos r.s.plan.large r.s.n).2.2)
  have units : (1:Time) ≤ r.s.Q := by
    exact_mod_cast (show 1 ≤ r.s.Q by have := (stages r.s).1;omega)
  have gap : lo+400*r.s.high < n := c.start.trans_lt lag
  cases n with
  | zero => exact absurd gap (by simp)
  | succ k =>
    let t := (↑(k+1:ℕ):Time)
    let v := (k:Time)
    have tk : t = v+1 := by simp [t,v]
    have earlier : v < t := by rw [tk];simp
    change lo+400*r.s.high < t at gap
    let a₀ := t-400*r.s.high
    have back : a₀+400*r.s.high = t :=
      tsub_add_cancel_of_le (le_add_self.trans gap.le)
    have low : lo ≤ a₀ := by (rify at back gap ⊢;linarith only [back,gap])
    have floor : 2*r.s.high ≤ a₀ := c.first.trans low
    have lag' : a₀+267*r.s.high < v := by (rify at tk back pos ⊢;linarith only [tk,back,pos])
    have window : t ≤ a₀ + reachSpan r.s := by
      apply back.ge.trans
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        ((by norm_num : (400:Time) ≤ 10000000).trans
          (le_mul_of_one_le_right zero_le units)) zero_le) _
    have survey := c.strip (ramp.1.trans date) low tsub_le_self window
    have below : ¬Mark r o v d (12000*r.s.Q) := stepBack ramp minimal
    have retreat := rollback r funds survey last
    have fee : 12000*r.s.Q ≤ lossJ r.s := by
      unfold lossJ budgetJ
      rw [show attribUnits=846302829 by decide]
      omega
    refine ⟨v,low.trans (le_self_add.trans lag'.le),earlier.trans_le ramp.1, floor.trans (le_self_add.trans lag'.le),
      ?_,fun i site => (full i site).2,?_⟩
    · intro i site
      by_contra! late
      apply below
      intro j edge
      obtain ⟨m,addr,col⟩ := (retreat v lag' earlier.le).1 j edge
      have spread := (retreat v lag' earlier.le).2 i site j edge
      refine ⟨⟨m.live,m.former,?_⟩,addr,col⟩
      change r.s.U-1 ≤ posAge r (pitch r o j) v + 12000*r.s.Q
      unfold Rain.base at late
      omega
    intro w range
    rcases le_total w t with early|late
    · exact (retreat _ (lag'.trans_le range.1) early).1
    intro i site
    obtain ⟨m,addr,col⟩ := ramp.2 w ⟨late,range.2⟩ i site
    exact ⟨⟨m.live,m.former,m.age.trans (Nat.add_le_add_left fee _)⟩,addr,col⟩

theorem Recent.record (c : Recent r o lo s₀ h) (funds : funded r.s)
    {a : Time} (date : u ≤ h) (past : s₀ ≤ u) (warm : a+r.s.high < u)
    (full : Voted r o a u d) : ∃ v, lo ≤ v ∧ Studio r o v u d := by
  obtain ⟨v,low,strip⟩ := c.run funds date past warm full
  refine ⟨v,low,strip,?_⟩
  intro i site t where₀
  have search := c.strip (where₀.2.trans date) (low.trans where₀.1) le_rfl le_self_add
  exact (search.site (l:=(i:ℤ)) (by unfold innerAddr;omega)).2 t ⟨le_rfl,le_rfl⟩

theorem Recent.intact (c : Recent j o lo s₀ h) (dates : CutDates j.s v₀ w t h) (low : lo ≤ v₀) (body : FreshBody j o h) : Intact (a:=a) j o w h := by
  have paid := dates.berth
  have begin₀ := le_self_add.trans paid.le
  have vis := c.strip le_rfl low (le_self_add.trans (dates.back.le.trans (le_self_add.trans dates.berth.le))) dates.scope
  refine ⟨begin₀,?_,fun k site u range => body.active k site u range.2
    (paid.ge.trans (add_le_add_left range.1 _)),?_⟩
  · have room : 400000000 ≤ j.s.plan.R :=
      Stage.Pending.room_of_width j.s a.margins.smallGap
    have k := j.s.plan.positive
    have l : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
    have bound : 1551*j.s.Q < j.s.compute := by
      apply Nat.mul_lt_mul_of_pos_right _ (by have := (stages j.s).1;omega)
      exact lt_of_lt_of_le (show 1551 < j.s.plan.R by omega)
        ((Nat.le_mul_of_pos_left _ k).trans (Nat.le_mul_of_pos_right _ l))
    refine paid.ge.trans_lt (add_lt_add_right ?_ _)
    calc
      _ ≤ 1034*(j.s.Q:Time)*j.s.high := by gcongr;norm_num
      _ = 517*(j.s.Q:Time)*(2*j.s.high) := by ring
      _ ≤ 517*(j.s.Q:Time)*(3*j.s.low) :=
        mul_le_mul_of_nonneg_left (limits j.s).2.2.2.2 zero_le
      _ = ((1551*j.s.Q:ℕ):Time)*j.s.low := by push_cast;ring
      _ < _ := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr bound) (limits j.s).2.2.1
  intro i site y atY
  exact (vis.site (l:=(i:ℤ)) (by unfold innerAddr;omega)).2 y
    ⟨le_self_add.trans (dates.back.le.trans atY.1.le),atY.2⟩

theorem Recent.suffix (c : Recent j o lo s₀ h) (dates : CutDates j.s v₀ w t h) (low : lo ≤ v₀)
    (body : FreshBody j o h) {q : Time} (later : w ≤ q) (limit : q ≤ h)
    (site : i < j.s.Q) : Nonempty (Locus.Holding j.A (pitch j o i) q h) := by
  have vis := c.strip le_rfl low (le_self_add.trans (dates.back.le.trans (le_self_add.trans dates.berth.le))) dates.scope
  obtain ⟨col,seen⟩ := vis.site (l:=(i:ℤ)) (by unfold innerAddr;omega)
  have atW : v₀+j.s.high < w :=
    lt_of_le_of_lt (add_le_add_right (le_mul_of_one_le_left zero_le
      (by norm_num : (1:Time) ≤ 267)) _) dates.back
  exact col.lifetime (z':=⟨Splice.pitch j o i,h⟩) limit (fun y span =>
    (c.intact (a:=a) dates low body).held i site y ⟨later.trans span.1,span.2⟩)
    (atW.trans_le later) le_rfl (seen q ⟨le_self_add.trans (atW.le.trans later),limit⟩) dates.scope

theorem Recent.writer (c : Recent j o lo s₀ h) (dates : CutDates j.s v₀ w t h) (low : lo ≤ v₀)
    (body : FreshBody j o h) (funds : funded j.s)
    (row : cohort j.r j.h o h) : ∃ d, Voted j o v₀ w d := by
  obtain ⟨k,site,old⟩ := body.newAt
  rw [←dates.end₀,add_tsub_cancel_right] at old
  let y := Splice.pitch j o k
  have tw : w ≤ t := le_self_add.trans dates.fee.le
  have th : t ≤ h := le_self_add.trans dates.end₀.le
  obtain ⟨p⟩ := c.suffix (a:=a) dates low body tw th site
  have tab := j.table funds
  have hold : ∀ m, m ≤ p.n → index (j.A.F (p.letters 0)).toHead =
      index (j.A.F (p.letters m)).toHead := by
    intro m small
    induction m with
    | zero => rfl
    | succ m ih =>
      exact (ih (by omega)).trans
        (live_index (tab.switch _ _ (p.move m small)) (p.move m small).2.2)
  have addr := hold p.n le_rfl
  rw [p.first,p.last] at addr
  have actual : index (atCell j.A ⟨y,t⟩).toHead = k := addr.trans (row.1.2 k site)
  have parent : Twelve.colony y (atCell j.A ⟨y,t⟩).toHead = o := by
    rw [Twelve.colony,actual]
    exact add_sub_cancel_right _ _
  have mature : Mature (atCell j.A ⟨y,t⟩) (768*j.s.Q) :=
    ⟨(c.intact (a:=a) dates low body).held k site t ⟨tw,th⟩,old,
     (p.old tab old (row.2 k site).2).trans (Nat.add_le_add_left (Splice.price p dates.price) _)⟩
  exact ⟨_,Splice.dated j funds (c.strip th low (le_self_add.trans (dates.back.le.trans tw)) (th.trans dates.scope)) parent
    mature dates.back dates.fee⟩

/-- **The printed word of a fresh row, from its recent history.** -/
theorem Recent.converted {g : Goal} {j : MachineStage g} (row : cohort j.r j.h o h) (c : Recent j o lo s₀ h)
    (body : FreshBody j o h) : ∃ d, signedAt g j o h d ∧
      ∃ c, ∀ i < j.s.Q, (atCell j.A ⟨pitch j o i,h⟩).color = c := by
  let a := Ribbon.receiver305 g
  have funds := Gap15.affordable (s:=j.s)
    (Stage.Pending.room_of_width j.s a.margins.smallGap)
  have size := (stages j.s).1
  obtain ⟨v,w,win⟩ := nearDates j.s c.old
  have atS : s₀ ≤ w := le_of_add_le_add_right (c.late.trans win.berth.ge)
  have low : lo ≤ v := by
    have z := c.start.trans atS
    have y := win.near
    rify at z y ⊢
    linarith only [z,y]
  obtain ⟨d,done⟩ := c.writer (a:=a) win.toCutDates low body funds row
  have wh := le_self_add.trans win.berth.le
  have past : v+j.s.high < w :=
    lt_of_le_of_lt (add_le_add_right (le_mul_of_one_le_left zero_le
      (by norm_num : (1:Time) ≤ 267)) _) win.back
  obtain ⟨u,lowU,record⟩ := c.record funds wh atS past done
  have ok : Checkpoints j o u w := by
    intro start t opens paid ends
    have units : (1:Time) ≤ j.s.Q := by exact_mod_cast (show 1 ≤ j.s.Q by omega)
    apply c.strip (ends.trans wh) (lowU.trans opens) (le_self_add.trans paid.le)
    rw [←paid]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      ((by norm_num : (268:Time) ≤ 10000000).trans
        (le_mul_of_one_le_right zero_le units)) zero_le) _
  have route := youngRail a j record (c.intact (a:=a) win.toCutDates low body)
  refine ⟨_,signed g j record (two a j record funds ok) route,d,?_⟩
  intro i site
  obtain ⟨run⟩ := c.suffix (a:=a) win.toCutDates low body le_rfl wh site
  exact (Splice.flows (Splice.fixed j) run).symm.trans
    (record.live w ⟨record.inside.le,le_rfl⟩ i site).2.2

end
end Gacs.Paper.Frontier.Cradle.Glass
