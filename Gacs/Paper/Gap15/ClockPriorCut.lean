module

public import Gacs.Paper.Gap15.ClockPriorMove

/-! G · §16.4 → §20.2. At the last age only a member can refuse an old member's safe transition. Charge a real link to that member, or spend a unit of the old timer. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}


open Control (cells)
open scoped Control
/-- At a full home, the inward port of each noncentral member is a real
matched sibling. If it does not release the mark, it refuses the cut. -/
theorem cut_peer (now : resident j.r j.h o ⟨x,u⟩)
    (mem : (j.inputAt x u).center.2.kind = .member)
    (top : (cells (j.inputAt x u)).center.age.val = j.s.U-1)
    (out : (cells (j.inputAt x u)).center.addr.val ≠ center j.s)
    (safe : guard j.M j.h x u true) (row : Nineteen.cohort j.r j.h o u)
    (held : ¬(cut j.s (cells (j.inputAt x u)).center.age.val ∧
      ∃ d, (j.inputAt x u).adjacent d = true ∧
        Matched (cells (j.inputAt x u)).center ((cells (j.inputAt x u)).side d) d ∧
        ((cells (j.inputAt x u)).side d).age.val = 0)) :
    ∃ d, (j.inputAt x u).adjacent d = true ∧
      ((cells (j.inputAt x u)).side d).kind = .member ∧
      siblings (cells (j.inputAt x u)).center ((cells (j.inputAt x u)).side d) d ∧
        ¬Control.acceptsCut (cells (j.inputAt x u)).center ((cells (j.inputAt x u)).side d) := by
  obtain ⟨k,on,rfl⟩ := j.in_pitch now mem
  let i := j.inputAt (Nineteen.place j.s o k) u
  let c : Cell j.s := (cells i).center
  let d := decide (c.addr.val < center j.s)
  have mc : c.kind = .member := mem
  have lc : Twelve.legal c.toHead := Control.legal_actor i.center
  have inside : innerAddr j.s c.addr.val := by simpa only [Twelve.legal,mc] using lc
  have ic : index c.toHead = c.addr.val := Int.emod_eq_of_lt inside.1 inside.2
  change c.addr.val ≠ center j.s at out
  have notEnd : ¬endCell d c.toHead := by
    rw [endCell,ic]
    have q := (stages j.s).1
    unfold d endAddr
    simp only [decide_eq_true_eq]
    unfold center at out ⊢
    split <;> omega
  rcases j.cohort_port on row d with endc|⟨other,sib,_⟩
  · exact (notEnd endc).elim
  have see : i.adjacent d ∧
      i.side d = j.cell (j.h (Gap15.near j.A (Nineteen.place j.s o k) d) u) :=
    j.contact_on sib.2.2.2.1 (row.2 k on).2 other safe
  let y : Cell j.s := (cells i).side d
  have link : siblings c y d := by
    change siblings _ ((Control.actor (i.side d)).toCell) d
    rw [see.2]
    exact sib
  have my : y.kind = .member := by
    change (i.side d).2.kind = _
    rw [see.2]
    exact other
  have ly : Twelve.legal y.toHead := Control.legal_actor (i.side d)
  have iy : innerAddr j.s y.addr.val := by simpa only [Twelve.legal,my] using ly
  have next : y.addr.val = c.addr.val + sign d := by
    rcases link.2.2.1 with work|cross
    · exact work.2.1
    have eq := cross.address
    have i₂ : index y.toHead = y.addr.val := Int.emod_eq_of_lt iy.1 iy.2
    rwa [ic,i₂] at eq
  have match₀ : Matched c y d := ⟨⟨mc,inside⟩,⟨my,iy⟩,next,link.2.2.2.1⟩
  have closer : Thirteen.ahead y c := by
    rw [Thirteen.ahead,centerDist,centerDist,next,sign]
    simp only [d,decide_eq_true_eq,abs_eq_max_neg]
    split <;> omega
  refine ⟨d,see.1,my,link,?_⟩
  rintro (⟨_,zero⟩|⟨far,_⟩)
  · exact held ⟨top,d,see.1,match₀,zero⟩
  exact closer.asymm far


/-- Either the charged effective count drops or an inward contact
refuses the cut, limiting the successor timer to 65. -/
theorem terminal_count {i : Ten.Input (Control.S s)} {z : Control.D s}
    (act : Control.Follows i z)
    (high : (cells i).center.age.val = s.U-1)
    (m : i.center.2.kind = .member) (cold : (cells i).center.frozen.val = 0)
    (held : ¬Control.ending i) (now : z.kind.live)
    (stall : (cells i).center.addr.val ≠ center s → ¬Control.relief i →
      ∃ d, i.adjacent d = true ∧ ((cells i).side d).kind = .member ∧
        siblings (cells i).center ((cells i).side d) d ∧
        ¬Control.acceptsCut (cells i).center ((cells i).side d)) :
    cutCalls z.core.val (marchLeft (Control.marchClock i)) + 1 ≤
      cutCalls (cells i).center (marchLeft i.center.2.marchWait) ∨
    (marchLeft (Control.marchClock i) ≤ Seventeen.pause ∧
      ∃ d, i.adjacent d = true ∧ ((cells i).side d).kind = .member ∧
        siblings (cells i).center ((cells i).side d) d ∧
        ¬Control.acceptsCut (cells i).center ((cells i).side d)) := by
  have live : i.center.2.kind.live := by rw [m];trivial
  have eq := act.head now.1
  rw [((act.survivor live now).2.resolve_right (fun n => held n.1)).2] at eq
  have d : z.core.val.doomed =
      if Control.decision i then i.center.2.result.doomed else Control.headDoom i :=
    congrArg Head.doomed eq
  have late : s.U-3*s.Q < (cells i).center.age.val := by
    have := (stages s).1
    have full : 4*s.Q ≤ s.U := le_add_self
    omega
  rw [ite_eq_right (show ¬Control.decision i from fun h => h.2.1 high)] at d
  have keep (out : z.core.val.doomed = true) :
      (cells i).center.doomed = true ∧ ¬Control.relief i := by
    have on := d.symm.trans out
    refine ⟨(Control.end_retained i late).symm.trans (Control.headDoom_true i on),?_⟩
    intro bad
    have closed : ¬Control.doomPhase s (cells i).center.age.val :=
      fun q => by have := q.2.2;omega
    unfold Control.headDoom at on
    rw [ite_eq_right closed,ite_eq_left
      (show i.center.2.kind = .member ∧ ((cells i).center.age.val = 0 ∨ Control.relief i ∨ Control.cleared i)
        from ⟨m,.inr (.inl bad)⟩)] at on
    contradiction
  by_cases marked : (cells i).center.doomed = true
  case neg =>
    rcases final_step high m cold held (fun h => (marked h).elim) with tick|stop
    · left
      unfold cutCalls
      rw [ite_eq_right (fun h => marked (keep h.2.2).1),ite_eq_right (fun h => marked h.2.2)]
      exact tick
    exact .inr stop
  have out : (cells i).center.addr.val ≠ center s := by
    intro mid
    have off : (cells i).center.doomed ≠ false := by rw [marked];decide
    exact held ⟨high,fun h => h.1 m,by simp [Control.channel,m],.inl cold,
      fun _ q => (off q).elim,fun _ q => (off q).elim,fun _ _ => .inl mid⟩
  have one : 1 ≤ marchLeft i.center.2.marchWait := (march_range _).1
  have large : cutCalls (cells i).center (marchLeft i.center.2.marchWait) =
      max (marchLeft i.center.2.marchWait) 65+1 :=
    ite_eq_left ⟨by omega,high,marked⟩
  rw [large]
  have no : ¬Control.paidCut i := fun h => Bool.false_ne_true (h.2.2.1.symm.trans marked)
  have hold : ¬mayMarch (cells i) := fun a => a.2.1.ne high
  rw [Control.march_member i m,ite_eq_right no,Control.movement,Control.marchStep]
  dsimp only
  split
  · by_cases mark : z.core.val.doomed = true
    · exact .inr ⟨by decide,stall out (keep mark).2⟩
    left
    unfold cutCalls
    rw [ite_eq_right (fun h => mark h.2.2)]
    change 65+1 ≤ _
    omega
  rename_i free
  have permitted : i.center.2.marchWait.val = 0 ∨ 65 < i.center.2.marchWait.val := by
    by_cases zero : i.center.2.marchWait.val = 0
    · exact .inl zero
    exact .inr (lt_of_not_ge fun bound => free ⟨Nat.pos_of_ne_zero zero,bound,hold⟩)
  left
  have room : 66 ≤ marchLeft i.center.2.marchWait := by
    unfold marchLeft
    split
    · decide
    omega
  have tick : marchLeft (waitStep true i.center.2.marchWait).2 + 1 ≤
      marchLeft i.center.2.marchWait := by
    rcases permitted with zero|big
    · simp [marchLeft,waitStep,zero,loaded,p₁,p₀]
    have nz : i.center.2.marchWait.val ≠ 0 := by omega
    have ne : i.center.2.marchWait.val ≠ 1 := by omega
    have back : i.center.2.marchWait.val-1 ≠ 0 := by omega
    simp only [marchLeft,waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq,nz,ne,back,ite_false]
    omega
  unfold cutCalls
  split <;> omega

theorem prior_cut
    (st : Seven.nextSwitch j.h x w v) (lag : v ≤ w+j.s.high)
    (start : w ≤ u) (wait : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (row : Nineteen.cohort j.r j.h o u) (safe : guard j.M j.h x u true)
    (now : j.priorCell o a ⟨x,v⟩)
    (old : j.priorCell o a ⟨x,w⟩)
    (price : splitBalance j.r j.h b ⟨x,w⟩ (j.calls x w))
    (free : (headAt j.r j.h ⟨x,w⟩).frozen.val = 0)
    (read : ∀ y, j.priorCell o a ⟨y,u⟩ → splitBalance j.r j.h b ⟨y,u⟩ 0)
    (begun : a ≤ w) (top : (headAt j.r j.h ⟨x,w⟩).age.val = j.s.U-1) :
    splitBalance j.r j.h b ⟨x,v⟩ (j.calls x v) := by
  have pos : 0 < j.s.low := (limits j.s).2.2.1
  have early : u < v := (lt_add_of_pos_right _ (by positivity : 0 < j.s.low/4)).trans_le wait
  have eq := throughout j.ground.regular.right st start early
  obtain ⟨head,count,ag,rad⟩ := j.data_eq eq 0
  have l := old.2.1.body top.not_lt
  have nz := (j.prior_age now (begun.trans st.1.le)).ne'
  have good := old.1
  rw [← head] at l free top
  simp only [resident,← head] at good
  have h := top
  have c := free
  obtain ⟨no,_,addr,time,clk⟩ := old_edge act l nz now.1.1 c h
  have same : age j.r j.h ⟨x,v⟩ 0 = age j.r j.h ⟨x,u⟩ 0 :=
    congrArg (fun t : Age j.s => t.val+0*j.s.U) time.symm
  have dist : radius j.r j.h ⟨x,v⟩ = radius j.r j.h ⟨x,u⟩ :=
    congrArg (fun a : Address j.s => (a.val-center j.s).natAbs) addr.symm
  have ed : j.calls x v = marchLeft (Control.marchClock (j.inputAt x u)) :=
    congrArg marchLeft clk.symm
  rcases terminal_count act h l c no now.1.1
      (fun out => j.cut_peer good l h out safe row) with less|⟨short,b,adj,mem,pair,stop⟩
  · exact price.count lag (same.trans ag) (dist.trans rad)
      (by rw [ed,← count,← head];exact less)
  have seen : ((j.inputAt x u).side b).2 = j.data (Ten.shift x b j.M.B) u := (nearby adj).2
  have data : (Control.cells (j.inputAt x u)).side b = headAt j.r j.h ⟨Ten.shift x b j.M.B,u⟩ :=
    congrArg (fun z => z.repair.toCell) seen
  rw [data] at pair stop mem
  have loc : Ten.shift x b j.M.B = x+sign b*j.s.B := by
    change Ten.shift x b j.s.B = _
    cases b <;> simp [Ten.shift,sign,sub_eq_add_neg]
  obtain ⟨other,block⟩ := cut_link (i:=⟨Ten.shift x b j.M.B,u⟩) (dir:=b) good h loc pair stop 0
  apply j.prior_link now wait near _ other (.inr mem) (ed.le.trans short) (read _)
  unfold DelayLink at block ⊢
  rw [same,dist]
  exact block

end Stage

end
end Gacs.Paper.Frontier
