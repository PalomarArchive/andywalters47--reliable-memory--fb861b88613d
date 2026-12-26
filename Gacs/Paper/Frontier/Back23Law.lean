module

public import Gacs.Paper.Frontier.Back23Result
public import Gacs.Paper.Frontier.Sight23
public import Gacs.Paper.Frontier.Dye

/-! §18.1. The two laws the backward trace asks of the machine, proved for the installed one:
a birth writes no light, and a light written by a real switch has a local cause. Hence a lit
landing mark at a receiving member pays for a real safe end, from the guards alone. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Back23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Stage Stage.Ballot
open WorkBand WorkBand.Cycle WorkBand.Cycle.MailTime
open WorkBand.Loading WorkBand.Loading.Post
open scoped Classical
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 1200000
variable {g : Gacs.Paper.Frontier.Goal} {K : ℕ}
    {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)} {δ : ℝ} {j : Stage a.design δ}
variable {x : ℤ} {u v : Time} {d l : Bool}

theorem lane_of {s : Level} {l : Bool} {z : ℤ} (h : Sign23.lane s l z = true) : lane s l z := by
  unfold Sign23.lane at h
  unfold lane
  cases l <;> simpa using h

/-- A birth writes no light. -/
theorem born_dark (late : j.M.P.upper < v) (test : Fourteen.guard j.M j.h x v true)
    (born : Ten.birth j.M.L j.h x v) (live : (data j x v).kind.live) (d l : Bool) :
    flag j x v d l = false := by
  obtain ⟨w,lo,hi,h⟩ := Fifteen.birth_anchor j.A late born
  have clean := j.ok.2 _ _ .legalBirth (by simp) (test w lo hi)
  have valid : Ten.validStep j.M.L j.M.Tr j.h x v := by_contradiction fun q => clean ⟨v,h,q⟩
  obtain ⟨s,left,i,center,act⟩ := valid
  obtain ⟨-,s',left',gone⟩ := born
  have e : s = s' := left_unique left left'
  refine Glow23.dark_birth a (n:=j.n) act live ?_ d l
  intro alive
  rw [center,e] at alive
  exact gone (j.ground.letters _ alive).1

/-- A light written by a real switch has a local cause at the read behind it. -/
theorem lit_cause
    (made : Ten.produced j.M.L j.M.Tr (Ten.neighborhood j.M.L j.M.B (atTime j.h u) x) (j.h x v))
    (live : (data j x v).kind.live) (on : flag j x v d l = true) :
    (data j x u).kind.live ∧ addr j x u = addr j x v ∧ reason j x u d l := by
  have st := Glow23.steadyStep a (n:=j.n) (i:=Caller.Field.readAt a j x u) made live
  have eq := Glow23.glowAt a.frame j.n _ _ st d l
  unfold flag at on
  rw [eq] at on
  obtain ⟨⟨head,-⟩,-⟩ := st
  unfold Sign23.bit at on
  simp only [Bool.and_eq_true,decide_eq_true_eq] at on
  obtain ⟨same,here,lane,cause⟩ := on
  have ch : (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)).center.head.live = true := here
  rw [head] at ch
  have alive : (data j x u).kind.live := of_decide_eq_true ch
  have caddr : (Live.ports (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)) View.card).center.here.addr = addr j x u := by
    change (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)).center.head.addr = _
    rw [head]; rfl
  refine ⟨alive,same.symm,?_⟩
  unfold Sign23.cause at cause
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at cause
  rw [caddr] at cause
  rcases cause with ⟨lf,aeq,mem,safe⟩|⟨ylive,rest⟩
  · left
    refine ⟨lf,aeq,?_,?_⟩
    · have m : (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)).center.head.member = true := mem
      rw [head] at m
      exact of_decide_eq_true m
    · have m : Live.safe j.s (some (Caller.Field.portsAt a.frame j.n
          (Caller.Field.readAt a j x u)).center.head.age) = true := safe
      rw [head] at m
      exact m
  right
  have peer := Rail23.seen a.frame j.n (Caller.Field.readAt a j x u) (!d) (made.1.2 (!d)) ylive
  have pres : j.M.L.present ((Caller.Field.readAt a j x u).side (!d)) :=
    (j.ground.letters _ peer).1
  by_cases ex : ∃ y, Ten.neighbor j.M.L j.M.B (atTime j.h u) x (!d) y
  swap
  · have e : (Caller.Field.readAt a j x u).side (!d) = j.M.L.vacancy.vac :=
      congrArg Prod.fst (Ten.port_of_absent _ ex)
    exact absurd j.M.L.vacancy.empty (e ▸ pres)
  obtain ⟨y,nb⟩ := ex
  have pe := Ten.port_of_neighbor _ (j.ground.regular.legal u) nb
  have side : (Caller.Field.readAt a j x u).side (!d) = j.h y u := congrArg Prod.fst pe
  have adj : (Caller.Field.readAt a j x u).adjacent (!d) =
      decide (y = Ten.shift x (!d) j.M.B ∧ j.M.L.fits (j.h x u) (j.h y u)) := congrArg Prod.snd pe
  have sh := Rail23.shown a.frame j.n (Caller.Field.readAt a j x u) (!d) peer
  have yaddr : ((Live.ports (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)) View.card).side (!d)).here.addr = addr j y u := by
    change ((Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)).side (!d)).head.addr = _
    exact sh.2.2.2.trans (congrArg (fun z => (a.frame.cell j.n z).2.core.val.addr.val) side)
  have ylit : ∀ p, Sign23.lit ((Live.ports (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)) View.card).side (!d)) d p = flag j y u d p := by
    intro p
    change (((Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x u)).side (!d)).old.rack
      d p .age).any Live.Stamp.adj = _
    exact (congrArg (fun r : Bool → Bool → Live.Field → Live.Letter => (r d p .age).any Live.Stamp.adj) sh.2.2.1).trans
      (congrArg (fun z => Glow23.glow (Caller.bank a.frame j.n z) d p) side)
  have there : (data j y u).kind.live := (congrArg (fun z => (a.frame.cell j.n z).2.kind.live) side).mp peer
  rw [yaddr] at rest
  rcases rest with ⟨touch,step,valid,lit⟩|⟨land,low,edge,valid,lit⟩
  · refine ⟨y,l,nb,there,(ylit l).symm.trans lit,lane_of valid,Or.inl ⟨rfl,step,?_⟩⟩
    rcases Nat.eq_zero_or_pos j.n with z|up
    · have one : j.M.B = 1 := by change Eleven.B a.design.plan.R j.n = 1; rw [z]; rfl
      have span := peer_span (d:=d) nb
      unfold distance at span
      rw [show j.s.B = j.M.B from rfl,one] at span
      rw [one]
      unfold Ten.shift
      cases d <;> simp only [ite_true,ite_false,Bool.false_eq_true,Bool.not_true,Bool.not_false] at span ⊢ <;> omega
    · have t := Rail23.touched a.frame j.n _ (!d) up touch
      unfold Fourteen.ports at t
      simp only at t
      split at t
      · rw [adj] at t; exact (of_decide_eq_true t).1
      · exact Bool.noConfusion t
  · exact ⟨y,false,nb,there,(ylit false).symm.trans lit,lane_of valid,Or.inr ⟨land,rfl,low,edge⟩⟩


/-- The whole input contract of the backward trace follows from the guards. -/
theorem wide {e : j.Task} {q : Time} (late : six j + j.M.P.upper < q)
    (guards : ∀ x, strip j.s e.x x → ∀ v, paid j q v → Fourteen.guard j.M j.h x v true) :
    Wide e q where
  lead := le_self_add.trans late.le
  guards := guards
  birth := fun x sx v pv born live d l => by
    have h : j.M.P.upper + six j < v + six j := by rw [add_comm]; exact late.trans_le pv.2
    exact born_dark (lt_of_add_lt_add_right h) (guards x sx v pv) born live d l
  write := fun _ _ _ _ _ _ _ _ made live _ _ on => lit_cause made live on

/-- §18.1. On the installed machine a lit landing mark at a receiving member pays for a real
safe end of the facing colony within the last 6QH, from the guards alone. -/
theorem found {e : j.Task} {q : Time} {i : ℕ} (late : six j + j.M.P.upper < q)
    (guards : ∀ x, strip j.s e.x x → ∀ v, paid j q v → Fourteen.guard j.M j.h x v true)
    (valid : i < j.s.Q) (role : (data j (point j e.x i) q).kind = .member)
    (place : addr j (point j e.x i) q = i) (on : flag j (point j e.x i) q d true = true) :
    Found e q d :=
  backwards (wide late guards) valid role place on

/-- The same, read the other way: with no safe facing end in the last 6QH the mark is dark. -/
theorem silent {e : j.Task} {q : Time} {i : ℕ} (late : six j + j.M.P.upper < q)
    (guards : ∀ x, strip j.s e.x x → ∀ v, paid j q v → Fourteen.guard j.M j.h x v true)
    (valid : i < j.s.Q) (role : (data j (point j e.x i) q).kind = .member)
    (place : addr j (point j e.x i) q = i) (none : ¬Found e q d) :
    flag j (point j e.x i) q d true = false :=
  Bool.eq_false_iff.mpr fun on => none (found late guards valid role place on)

#print axioms born_dark
#print axioms lit_cause
#print axioms found
#print axioms silent
end
end Gacs.Paper.Frontier.Cradle.Glass.Back23
