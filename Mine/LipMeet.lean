module

public import Mine.LipAhead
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

/-! §17.2. Two space-time paths of reads that cross at a pair of neighbours. The one whose read comes first
stands still until its switch, and the other cannot slip past it. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fifteen Seventeen Nineteen Twenty LipCount
open Fourteen hiding potential height
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x y : ℤ} {r k : Bool} {C : ℤ} {σ τ b e t u lo hi : Time}

/-- The plain cell stored in column x at time t. -/
def spot (j : Stage p d) (x : ℤ) (t : Time) : Cell j.s := (j.data x t).repair.toCell

theorem spot_congr (h : j.h x t = j.h x u) : spot j x t = spot j x u := by
  unfold spot data; rw [h]

/-- A neighbour seen by a read of x is the state of the neighbouring column at that date. -/
theorem side_at (adj : (j.inputAt x u).adjacent r = true) :
    (j.inputAt x u).side r = j.cell (j.A.h (Gap15.near j.A x r) u) := Chain.siteAt adj

theorem spot_kind (h : (j.data x t).kind = .member) : (spot j x t).kind = .member := h

theorem spot_regular (h : (j.data x t).kind = .member) : regularMember (spot j x t) :=
  j.registered (x:=x) (u:=t) h

/-- Walking back through at most two calls from an unmarked state with one count left. -/
theorem still_before (warm : j.M.P.upper < u) (l : u ≤ σ) (short : σ < u+j.M.P.upper)
    (tests : ∀ w ∈ Set.Icc u σ, guard j.M j.h x w true)
    (first : (j.data x u).kind = .member) (last : (j.data x σ).kind = .member)
    (bare : (spot j x σ).frozen.val = 0) (count : (j.data x σ).marchWait.val = 1) :
    (spot j x u).frozen.val = 0 ∧ (spot j x u).age = (spot j x σ).age ∧
      (spot j x u).addr = (spot j x σ).addr := by
  have back {v b : Time} (c : Call j x v b) (m : (j.data x v).kind = .member)
      (n : (j.data x b).kind = .member) (few : (j.data x b).marchWait.val ≤ 64) :
      (spot j x v).frozen.val = 0 ∧ (j.data x v).marchWait.val = (j.data x b).marchWait.val+1 ∧
        (spot j x v).age = (spot j x b).age ∧ (spot j x v).addr = (spot j x b).addr := by
    obtain ⟨f,w,a⟩ := low_call c.act m n few
    exact ⟨f,w,a.symm,(addr_call c.act m n (spot_regular m)).symm⟩
  have eqd {v w : Time} (h : j.h x v = j.h x w) : j.data x v = j.data x w := by unfold data; rw [h]
  rcases recent warm l short tests first last with h|⟨v,b,c,_,_,s,e⟩|⟨v,b,v',b',c,c',_,_,_,s,e,e',mid⟩
  · rw [spot_congr h] at bare ⊢; exact ⟨bare,rfl,rfl⟩
  · have n : (j.data x b).kind = .member := by rw [←eqd e]; exact last
    have m : (j.data x v).kind = .member := by rw [eqd s]; exact first
    obtain ⟨f,_,a,q⟩ := back c m n (by rw [←eqd e,count]; omega)
    rw [←spot_congr s,spot_congr e]; exact ⟨f,a,q⟩
  have n' : (j.data x b').kind = .member := by rw [←eqd e']; exact last
  have m' : (j.data x v').kind = .member := by rw [eqd e]; exact mid
  have m : (j.data x v).kind = .member := by rw [eqd s]; exact first
  obtain ⟨_,w',a',q'⟩ := back c' m' n' (by rw [←eqd e',count]; omega)
  obtain ⟨f,_,a,q⟩ := back c m mid (by rw [←eqd e,w',←eqd e',count]; omega)
  rw [←spot_congr s,spot_congr e']
  exact ⟨f,a.trans ((spot_congr e ▸ a')),q.trans (spot_congr e ▸ q')⟩

/-- How column x left its state read at σ: one step in the direction k. -/
inductive Steps (j : Stage p d) (x : ℤ) (σ : Time) (k : Bool) : Prop
  | up (h : k = true) (bare : (spot j x σ).frozen.val = 0) (count : (j.data x σ).marchWait.val = 1) :
      Steps j x σ k
  | pull (h : (j.data x σ).raise = k) (mark : (spot j x σ).frozen.val ≠ 0)
      (go : Seventeen.moves (Control.pulseRead (j.inputAt x σ)) (j.data x σ).depth) : Steps j x σ k

/-- What is known about the pair (x standing, y = near x r moving) between σ and the switch b of x. -/
structure Pair (j : Stage p d) (x y : ℤ) (r : Bool) (lo hi : Time) : Prop where
  there : Gap15.near j.A x r = y
  back : Gap15.near j.A y (!r) = x
  warm : j.M.P.upper < lo
  testx : ∀ w ∈ Set.Icc lo hi, guard j.M j.h x w true
  testy : ∀ w ∈ Set.Icc lo hi, guard j.M j.h y w true

theorem Pair.flip (h : Pair j x y r lo hi) : Pair j y x (!r) lo hi :=
  ⟨h.back,by rw [Bool.not_not]; exact h.there,h.warm,h.testy,h.testx⟩

theorem lift_ext {s : Level} {x y : Cell s} {a : ℤ} (e : y.age = x.age) (h : representsOn x a) :
    representsOn y a := by unfold representsOn at *; rwa [e]

/-- While x stands and is about to step by k, a neighbour one ahead of it cannot be pulled back onto it. -/
theorem calm (P : Pair j x y r lo hi) (c : Call j x σ b) (mx : (j.data x σ).kind = .member)
    (st : Steps j x σ k) {v : Time} (lov : lo ≤ v) (hiσ : σ ≤ hi) (vb : v < b) (near : σ < v+j.M.P.upper)
    {a c' : ℤ} (hx : representsOn (spot j x σ) a) (hy : representsOn (spot j y v) c')
    (one : potential k (spot j y v) c' = potential k (spot j x σ) a+1)
    (early : v < σ → (spot j x σ).frozen.val ≠ 0 → (j.data y v).raise = k)
    (flip : (j.data y v).raise = !k)
    (go : Seventeen.moves (Control.pulseRead (j.inputAt y v)) (j.data y v).depth) : False := by
  obtain ⟨adj,m,_,_⟩ := pull_sees (i:=j.inputAt y v) go (!r)
  have site : (Control.cells (j.inputAt y v)).side (!r) = spot j x v := by
    change ((j.inputAt y v).side (!r)).2.repair.toCell = _
    rw [side_at adj,P.back]; rfl
  have raise : ((j.inputAt y v).side (!r)).2.raise = (j.data x v).raise := by
    rw [side_at adj,P.back]; rfl
  have mv : (j.data x v).kind = .member := by
    have := m.that.1; rw [site] at this; exact this
  rcases le_or_gt σ v with late|before
  · have same : j.h x v = j.h x σ := c.still v late vb
    have t := touching (i:=j.inputAt y v) (x:=spot j x σ) (!r) go (by rw [site,spot_congr same])
      (by rw [site,spot_congr same]) hx hy one flip
    rw [site,raise,spot_congr same] at t
    have rr : (j.data x v).raise = (j.data x σ).raise := by unfold data; rw [same]
    cases st with
    | up _ bare _ => exact t.1 bare
    | pull h _ _ =>
      have := h.symm.trans (rr.symm.trans t.2)
      exact absurd this (by cases k <;> decide)
  cases st with
  | up h bare count =>
    obtain ⟨f,ag,ad⟩ := still_before (P.warm.trans_le lov) before.le near
      (fun w hw => P.testx w ⟨lov.trans hw.1,hw.2.trans hiσ⟩) mv mx bare count
    have t := touching (i:=j.inputAt y v) (x:=spot j x σ) (!r) go (by rw [site]; exact ag)
      (by rw [site]; exact ad) hx hy one flip
    rw [site] at t
    exact t.1 f
  | pull h mark _ =>
    exact absurd (flip.symm.trans (early before mark)) (by cases k <;> decide)

theorem shift_back {s : Level} {x z : Cell s} {n a : ℤ} (h : shifts x z n) (ha : representsOn z a) :
    representsOn x (a-n) := by
  obtain ⟨m,e⟩ := lifts_differ (h _ (lift_self x)) ha
  have := (lift_self x).shift m
  rwa [show a-n = (x.age.on:ℤ)+m*s.U by rw [e]; ring]

/-- One call of the moving neighbour. -/
theorem mover (P : Pair j x y r lo hi) (c : Call j x σ b) (mx : (j.data x σ).kind = .member)
    (st : Steps j x σ k) (hiσ : σ ≤ hi) (warm : lo+j.M.P.upper ≤ σ) {a : ℤ}
    (hx : representsOn (spot j x σ) a) {v v' : Time} (q : Call j y v v') (vb : v < b)
    (first : σ ≤ v ∨ (σ < v' ∧ j.h y v = j.h y σ))
    (mark : ∀ c', representsOn (spot j y σ) c' → potential k (spot j y σ) c' = potential k (spot j x σ) a+1 →
      (spot j x σ).frozen.val ≠ 0 → (j.data y σ).raise = k)
    (my : (j.data y v).kind = .member) (my' : (j.data y v').kind = .member) {n : ℕ} {c' D : ℤ}
    (safe : Safe k (potential k (spot j x σ) a) n (j.data y v) c' D) (odd : D % 2 = 1) (few : n ≤ 60) :
    ∃ c'' D', Safe k (potential k (spot j x σ) a) (n+1) (j.data y v') c'' D' ∧ D' % 2 = 1 ∧ |D'-D| ≤ 2 := by
  have near : σ < v+j.M.P.upper := by
    rcases first with h|h
    · exact h.trans_lt (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
    exact h.1.trans q.near
  refine Safe.step safe q.act my my' (spot_regular my) odd few fun one _ flip go => ?_
  refine calm P c mx st (v:=v) ?_ hiσ vb near hx safe.lift (safe.gap.trans (by rw [one])) ?_ flip go
  · exact le_of_add_le_add_right (warm.trans near.le)
  intro before m
  rcases first with h|⟨_,h⟩
  · exact (h.not_gt before).elim
  have e : j.data y v = j.data y σ := by unfold data; rw [h]
  rw [e]
  have l := safe.lift
  have g := safe.gap
  rw [e,one] at g
  rw [e] at l
  exact mark c' l g m

/-- The standing column x steps by k at b. Its neighbour y, at least one ahead when x was read, is still
at least level with one behind the new x at every later date before b, and after one more call. -/
theorem meet (P : Pair j x y r lo hi) (c : Call j x σ b) (mx : (j.data x σ).kind = .member)
    (mxb : (j.data x b).kind = .member) (st : Steps j x σ k)
    (go : shifts (spot j x σ) (spot j x b) (signed k 1)) (warm : lo+j.M.P.upper ≤ σ)
    (στ : σ ≤ τ) (τb : τ < b) (τhi : τ ≤ hi)
    (my : (j.data y σ).kind = .member) (myτ : (j.data y τ).kind = .member)
    (M : Matched (spot j x σ) (spot j y σ) r) (ahead : Ahead k C (spot j x b) (spot j y σ)) :
    Ahead k (C+4) (spot j x b) (spot j y τ) ∧
      ∀ e, Call j y τ e → (j.data y e).kind = .member → Ahead k (C+6) (spot j x b) (spot j y e) := by
  have addr : (spot j x b).addr = (spot j x σ).addr := addr_call c.act mx mxb (spot_regular mx)
  have big : 210 ≤ j.s.Q ∧ 4*j.s.Q ≤ j.s.U := ⟨(stages j.s).1,le_add_self⟩
  have low : lo ≤ σ := le_self_add.trans warm
  suffices main : ∀ a, representsOn (spot j x σ) a → ∀ c' D, representsOn (spot j y σ) c' →
      potential k (spot j y σ) c' = potential k (spot j x σ) a+D → 1 ≤ D → D ≤ C+2 →
      ∃ n c'' D', n ≤ 2 ∧ Safe k (potential k (spot j x σ) a) n (j.data y τ) c'' D' ∧ D' % 2 = 1 ∧
        D' ≤ C+6 ∧ ∀ e, Call j y τ e → (j.data y e).kind = .member →
          ∃ c'' D', Safe k (potential k (spot j x σ) a) (n+1) (j.data y e) c'' D' ∧ D' ≤ C+8 by
    have pre (a : ℤ) (ha : representsOn (spot j x b) a) : potential k (spot j x b) a = potential k (spot j x σ) (a-signed k 1)+2*1 ∧ ∃ n c'' D', n ≤ 2 ∧
        Safe k (potential k (spot j x σ) (a-signed k 1)) n (j.data y τ) c'' D' ∧ D' % 2 = 1 ∧
        D' ≤ C+6 ∧ ∀ e, Call j y τ e → (j.data y e).kind = .member →
          ∃ c'' D', Safe k (potential k (spot j x σ) (a-signed k 1)) (n+1) (j.data y e) c'' D' ∧ D' ≤ C+8 := by
      have h₀ := shift_back go ha
      obtain ⟨c',hc,lo',hi'⟩ := ahead a ha
      have e := pot_shift (k:=k) (a:=a-signed k 1) (signed k 1) addr
      rw [sub_add_cancel] at e
      have two : signed k (signed k 1) = 1 := by cases k <;> rfl
      rw [two] at e
      obtain ⟨n,c'',D',few,safe,odd,top,more⟩ := main _ h₀ c' (potential k (spot j y σ) c'
        - potential k (spot j x σ) (a-signed k 1)) hc (by ring) (by linarith) (by linarith)
      exact ⟨e,n,c'',D',few,safe,odd,top,more⟩
    constructor
    · intro a ha
      obtain ⟨e,n,c'',D',_,safe,_,top,_⟩ := pre a ha
      have g := safe.gap; have := safe.above
      exact ⟨c'',safe.lift,by change _ ≤ potential k (j.data y τ).repair.toCell c''; linarith,
        by change potential k (j.data y τ).repair.toCell c'' ≤ _; linarith⟩
    intro t ct mt a ha
    obtain ⟨e,n,_,_,_,_,_,_,more⟩ := pre a ha
    obtain ⟨c'',D',safe,top⟩ := more t ct mt
    have g := safe.gap; have := safe.above
    exact ⟨c'',safe.lift,by change _ ≤ potential k (j.data y t).repair.toCell c''; linarith,
      by change potential k (j.data y t).repair.toCell c'' ≤ _; linarith⟩
  intro a ha c' D hc gap pos cap
  have odd : D % 2 = 1 := by
    have := odd_gap (k:=k) M a c'
    rwa [gap,add_sub_cancel_left] at this
  have mark : ∀ c₁, representsOn (spot j y σ) c₁ →
      potential k (spot j y σ) c₁ = potential k (spot j x σ) a+1 → (spot j x σ).frozen.val ≠ 0 →
      (spot j y σ).frozen.val ≠ 0 ∧ (j.data y σ).raise = k := by
    intro c₁ h₁ one m
    cases st with
    | up _ bare _ => exact (m bare).elim
    | pull h _ go =>
      obtain ⟨adj,_,_,small⟩ := pull_sees (i:=j.inputAt x σ) go r
      have site : (Control.cells (j.inputAt x σ)).side r = spot j y σ := by
        change ((j.inputAt x σ).side r).2.repair.toCell = _
        rw [side_at adj,P.there]; rfl
      have raise : ((j.inputAt x σ).side r).2.raise = (j.data y σ).raise := by
        rw [side_at adj,P.there]; rfl
      have cd := neighbours M
      have near : |2*(c₁-a)| ≤ 2 := by
        unfold potential height at one
        cases k <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] at one <;>
          rw [abs_le] <;> constructor <;> omega
      rw [abs_le] at near
      have jl := jump_liftOn (k:=k) ha h₁ (by omega) (by omega)
      have center : (Control.cells (j.inputAt x σ)).center = spot j x σ := rfl
      have rise : (j.inputAt x σ).center.2.raise = k := h
      rw [site,raise,center,rise] at small
      exact small (by rw [jl,one]; linarith)
  have start : Safe k (potential k (spot j x σ) a) 0 (j.data y σ) c' D := by
    refine ⟨hc,gap,pos,fun kf one => ?_⟩
    left
    cases st with
    | up h _ _ => rw [h] at kf; cases kf
    | pull h m go => exact (mark c' hc (gap.trans (by rw [one])) m).1
  have mark' := fun c₁ h₁ one m => (mark c₁ h₁ one m).2
  have hiσ := στ.trans τhi
  have eqd {v w : Time} (h : j.h y v = j.h y w) : j.data y v = j.data y w := by unfold data; rw [h]
  have wide := j.M.P.pos.trans_le j.M.P.ordered
  have hσ : j.M.P.upper < σ := P.warm.trans_le low
  have done {n : ℕ} {c₂ D₂ : ℤ} (few : n ≤ 2) (safe : Safe k (potential k (spot j x σ) a) n (j.data y τ) c₂ D₂)
      (odd₂ : D₂ % 2 = 1) (cap₂ : D₂ ≤ C+6) : ∃ n c'' D', n ≤ 2 ∧
        Safe k (potential k (spot j x σ) a) n (j.data y τ) c'' D' ∧ D' % 2 = 1 ∧
        D' ≤ C+6 ∧ ∀ e, Call j y τ e → (j.data y e).kind = .member →
          ∃ c'' D', Safe k (potential k (spot j x σ) a) (n+1) (j.data y e) c'' D' ∧ D' ≤ C+8 := by
    refine ⟨n,c₂,D₂,few,safe,odd₂,cap₂,fun e ce me => ?_⟩
    obtain ⟨c₃,D₃,s₃,_,d₃⟩ := mover P c mx st hiσ warm ha ce τb (.inl στ) mark' myτ me safe odd₂ (by omega)
    rw [abs_le] at d₃
    exact ⟨c₃,D₃,s₃,by linarith [d₃.2]⟩
  rcases recent hσ στ (τb.trans c.near) (fun w hw => P.testy w ⟨low.trans hw.1,hw.2.trans τhi⟩) my myτ with
    h|⟨v,v',q,l,rr,s,e⟩|⟨v,v',w,w',q,q',l,m,rr,s,e,e',mid⟩
  · exact done (n:=0) (by omega) (eqd h ▸ start) odd (by linarith)
  · have mv : (j.data y v).kind = .member := by rw [eqd s]; exact my
    have mv' : (j.data y v').kind = .member := by rw [←eqd e]; exact myτ
    obtain ⟨c₂,D₂,s₂,o₂,d₂⟩ := mover P c mx st hiσ warm ha q ((q.lt.trans_le rr).trans τb) (.inr ⟨l,s⟩) mark'
      mv mv' ((eqd s).symm ▸ start) odd (by omega)
    rw [abs_le] at d₂
    exact done (by omega) ((eqd e).symm ▸ s₂) o₂ (by linarith [d₂.2])
  have mv : (j.data y v).kind = .member := by rw [eqd s]; exact my
  have mw : (j.data y w).kind = .member := by rw [eqd e]; exact mid
  have mw' : (j.data y w').kind = .member := by rw [←eqd e']; exact myτ
  have wb : w < b := (q'.lt.trans_le rr).trans τb
  obtain ⟨c₂,D₂,s₂,o₂,d₂⟩ := mover P c mx st hiσ warm ha q ((q.lt.trans_le m).trans wb) (.inr ⟨l,s⟩) mark'
    mv mid ((eqd s).symm ▸ start) odd (by omega)
  obtain ⟨c₃,D₃,s₃,o₃,d₃⟩ := mover P c mx st hiσ warm ha q' wb (.inl (l.le.trans m)) mark'
    mw mw' ((eqd e).symm ▸ s₂) o₂ (by omega)
  rw [abs_le] at d₂ d₃
  exact done (by omega) ((eqd e').symm ▸ s₃) o₃ (by linarith [d₂.2,d₃.2])
end
end Gacs.Paper.Frontier.Stage
