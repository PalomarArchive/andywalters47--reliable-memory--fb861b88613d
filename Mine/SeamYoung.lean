module

public import Mine.SeamDuel
public import Gacs.Paper.S17.Relight.GrantZero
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

/-! From the lone open pair to the library's `Duel`. If no pitch sits on the final tick for two dwells and
the two clocks 20 pitches out come within 41 heights once, then no pitch reaches the final tick later in the
stretch and the two seam clocks stay close, so the `Duel` conditions all hold and contradict that reading. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Chain
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i k m n N : ℕ}
  {v a b s t u w z : Time} {r : Rims j.s} {x y : ℤ}

/-- A member that never sits on the final tick moves at most 2N+2 ages in N upper dwells. -/
theorem drift_short (run : MemberRun j.A y a b)
    (low : ∀ w ∈ Set.Icc a b, (j.A.F (j.h y w)).age.on < j.s.U-1)
    (short : b ≤ a+(N:Time)*j.s.high) :
    (j.A.F (j.h y a)).age.on ≤ (j.A.F (j.h y b)).age.on+(2*N+2) ∧
    (j.A.F (j.h y b)).age.on ≤ (j.A.F (j.h y a)).age.on+(2*N+2) := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have ticks : g.n ≤ 2*N+2 := j.grid_span run g short
  let age (n : ℕ) := (j.A.F (j.h y (g.date n))).age
  have lows n (h : n ≤ g.n) : (age n).on < j.s.U-1 := low _ ⟨(g.point h).1,(g.point h).2.1⟩
  have diff n (h : n ≤ g.n) : (age 0).on ≤ (age n).on+n ∧ (age n).on ≤ (age 0).on+n := by
    induction n with
    | zero => omega
    | succ i ih =>
      have sub := Nat.le_of_succ_le h
      have n₀ := ih sub
      have paid := age_span (x:=age i) (y:=age (i+1)) (j.pin_step run g h) (lows _ sub) (lows _ h)
      omega
  have w := diff g.n le_rfl
  simp only [age,g.first,g.last] at w
  omega

namespace Lone
variable (q : Lone j x k s t)
include q

theorem shorter (l : s ≤ a) (h : b ≤ t) (ab : a ≤ b) : Lone j x k a b :=
  ⟨q.L,q.R,fun n hn => (q.life n hn).during l ab h,fun w hw => q.pos w ⟨l.trans hw.1,hw.2.trans h⟩,
    fun w hw => q.paired w ⟨l.trans hw.1,hw.2.trans h⟩,
    fun w hw => q.apart w ⟨l.trans hw.1,hw.2.trans h⟩,fun w hw => q.hue w ⟨l.trans hw.1,hw.2.trans h⟩⟩

/-- The two halves of the row, each one age per pitch, when no pitch is on the final tick. -/
theorem half (hw : w ∈ Set.Icc s t) (low : ∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1)
    (mn : m ≤ n) (on : n < j.s.Q) (side : n ≤ k ∨ k < m) :
    (plate j x w m).age.on ≤ (plate j x w n).age.on+(n-m) ∧
    (plate j x w n).age.on ≤ (plate j x w m).age.on+(n-m) :=
  row_span (j:=j) (f:=plate j x w) mn (fun l _ h => low l (by omega))
    (fun l _ _ => q.paired w hw l (by omega) (by omega))

/-- All the conditions of the library's duel except the clock ones hold by themselves. -/
theorem duel (len : s+3119*j.s.high ≤ t) (size : 2000000 < j.s.U)
    (low : ∀ w ∈ Set.Icc s t, ∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1)
    (near : ∀ w ∈ Set.Icc s t, let f := plate j x w
      (f k).age.on ≤ (f (k+1)).age.on+300100 ∧ (f (k+1)).age.on ≤ (f k).age.on+300100) :
    Duel j x k s t := by
  have R := q.R
  refine ⟨q.L,q.R,len,size,q.life,q.pos,low,q.paired,fun w hw => ?_,q.apart,near⟩
  have lk : k < j.s.Q := by omega
  have rk : k+1 < j.s.Q := by omega
  refine ⟨j.registered ((q.life _ lk).live _ hw),j.registered ((q.life _ rk).live _ hw),?_,q.hue w hw⟩
  have h₀ := q.pos w hw k lk
  have h₁ := q.pos w hw (k+1) rk
  change (Seventeen.row j.A x w (k+1)).addr.val = (Seventeen.row j.A x w k).addr.val+sign true
  rw [h₀,h₁]
  simp [sign]

/-- At an age-zero call every inner port shows an age far from the final tick. -/
theorem zero_ports (size : 2000000 < j.s.U) (hw : w ∈ Set.Icc s t)
    (low : ∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1)
    (near : let f := plate j x w
      (f k).age.on ≤ (f (k+1)).age.on+300100 ∧ (f (k+1)).age.on ≤ (f k).age.on+300100)
    (on : m < j.s.Q) (zero : (plate j x w m).age.on = 0) :
    earlyPortsOn (j.readControl (Nineteen.place j.s x m) w) := by
  have across (l) (hl : l+1 < j.s.Q) :
      (plate j x w l).age.on ≤ (plate j x w (l+1)).age.on+300100 ∧
      (plate j x w (l+1)).age.on ≤ (plate j x w l).age.on+300100 := by
    by_cases eq : l = k
    · subst eq; exact near
    have := q.half hw low (show l ≤ l+1 by omega) hl (by omega)
    omega
  intro r open₀
  let y := Nineteen.place j.s x m
  let c := j.readControl y w
  have l := q.life m on
  have mid : (m:ℤ) ≠ endAddr j.s r := by
    intro eq
    apply open₀
    change index (plate j x w m).toHead = _
    rw [index,show (plate j x w m).addr.val = (m:ℤ) from q.pos w hw m on,
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast on),eq]
  have peer : ∃ n, n < j.s.Q ∧ Gap15.near j.A y r = Nineteen.place j.s x n ∧
      (plate j x w n).age.on ≤ (plate j x w m).age.on+300100 := by
    cases r
    · cases m with
      | zero => exact False.elim (mid rfl)
      | succ m => exact ⟨m,Nat.lt_of_succ_lt on,(j.pitch_next x m).2,(across m on).1⟩
    change (m:ℤ) ≠ (j.s.Q:ℤ)-1 at mid
    have next : m+1 < j.s.Q := by omega
    exact ⟨m+1,next,(j.pitch_next x m).1,(across m next).2⟩
  obtain ⟨n,hn,eq,nearby⟩ := peer
  have p₀ := (q.life n hn).live w hw
  change member j.A (Nineteen.place j.s x n) w at p₀
  rw [←eq] at p₀
  have port : c.side r = j.cell (j.h (Gap15.near j.A y r) w) :=
    (j.contact_at (l.live _ hw) p₀ (l.tests _ hw)).2
  change 2*(c.side r).2.repair.age.on < _
  rw [port,eq]
  change 2*(plate j x w n).age.on < j.s.U
  omega

/-- No pitch reaches the final tick, if none is there for two dwells, the two halves start within 100000
ages and one pitch on each side of the seam has a margin of 100 ages throughout. -/
theorem stay_low (size : 2000000 < j.s.U) (short : t ≤ s+3119*j.s.high)
    (first : ∀ w ∈ Set.Ico s (s+2*j.s.high), ∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1)
    (near : let f := plate j x s
      (f k).age.on ≤ (f (k+1)).age.on+100000 ∧ (f (k+1)).age.on ≤ (f k).age.on+100000)
    (cap : ∀ w ∈ Set.Icc s t, ∀ n < j.s.Q, (∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1) →
      (plate j x w n).age.on+100 < j.s.U) :
    ∀ w ∈ Set.Icc s t, (∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1) ∧
      (let f := plate j x w
      (f k).age.on ≤ (f (k+1)).age.on+300100 ∧ (f (k+1)).age.on ≤ (f k).age.on+300100) := by
  have R := q.R
  have close (w) (hw : w ∈ Set.Icc s t)
      (low : ∀ z ∈ Set.Icc s w, ∀ n < j.s.Q, (plate j x z n).age.on < j.s.U-1) :
      let f := plate j x w
      (f k).age.on ≤ (f (k+1)).age.on+300100 ∧ (f (k+1)).age.on ≤ (f k).age.on+300100 := by
    have move (n) (hn : n < j.s.Q) := drift_short (N:=3119) ((q.life n hn).until hw.1 hw.2)
      (fun z hz => low z hz n hn) (hw.2.trans (by exact_mod_cast short))
    have l : (plate j x s k).age.on ≤ (plate j x w k).age.on+(2*3119+2) ∧
      (plate j x w k).age.on ≤ (plate j x s k).age.on+(2*3119+2) := move k (by omega)
    have h : (plate j x s (k+1)).age.on ≤ (plate j x w (k+1)).age.on+(2*3119+2) ∧
      (plate j x w (k+1)).age.on ≤ (plate j x s (k+1)).age.on+(2*3119+2) := move (k+1) (by omega)
    dsimp only at near ⊢
    omega
  have low : ∀ w ∈ Set.Icc s t, ∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1 := by
    intro w hw
    refine row_induction (g:=j.h) (grid p.qread j.w j.n)
      (fun c => ∀ n < j.s.Q, (j.A.F (c (Nineteen.place j.s x n))).age.on < j.s.U-1) ?_ hw
    intro w hw prev
    rcases lt_or_ge w (s+2*j.s.high) with early|late
    · exact first w ⟨hw.1,early⟩
    intro n hn
    obtain ⟨c,sc,cw,_,call⟩ := ((q.life n hn).until hw.1 hw.2).latest late
    have hc : c ∈ Set.Icc s t := ⟨sc,cw.le.trans hw.2⟩
    have lowc : ∀ n < j.s.Q, (plate j x c n).age.on < j.s.U-1 := prev c ⟨sc,cw⟩
    have nearc := close c hc (fun z hz => prev z ⟨hz.1,hz.2.trans_lt cw⟩)
    have step := clock_limit (j:=j) (j.physical (atTime j.h c) (Nineteen.place j.s x n) _ call)
      ((q.life n hn).live c hc) ((q.life n hn).live w hw) (lowc n hn)
      (fun zero => q.zero_ports size hc lowc nearc hn zero)
    have room := cap c hc n hn lowc
    change (j.A.F (j.h (Nineteen.place j.s x n) w)).age.on ≤ (plate j x c n).age.on+1 at step
    change (j.A.F (j.h (Nineteen.place j.s x n) w)).age.on < _
    omega
  exact fun w hw => ⟨low w hw,close w hw fun z hz => low z ⟨hz.1,hz.2.trans hw.2⟩⟩
end Lone
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Lone.stay_low
