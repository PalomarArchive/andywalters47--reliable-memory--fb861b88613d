module

public import Gacs.Paper.Time19.PressureRipeCapture
public import Gacs.Paper.Frontier.RainGlassConverted

/-! (From the shared tree, `Frontier/RipeInk24`, first part.) §21.11, growth. A pending round already pays for a clear reading.
Use the physical conversion from §19 without postulating an arrival. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase.Pressure.Ripe
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 1500000
variable {g : Goal} {e : Round g} {o : ℤ} {v b : Time}

/-- The pursuit's own clean rectangle covers the germ cone and the whole
writer strip through the last allowed date. No Rise.success is available. -/
theorem printingHistory (loc : Chase.near (installed g).plan e.j.n e.x o)
    (date : v ≤ byFinish (installed g).plan e.j.n) :
    Cradle.Glass.ClearHistory e.j o v := by
  let s := e.j.s
  let f := (installed g).plan
  have room : e.x-78*(s.next.B:ℤ) < o ∧ o < e.x+79*(s.next.B:ℤ) := loc
  have pos : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
  have wide : 23*(s.B:ℤ) ≤ (s.next.B:ℤ) := by exact_mod_cast (Eleven.step s.plan.large s.n).bigW
  have ratio : (s.Q:ℤ)*s.B = s.next.B := by exact_mod_cast (limits s).1.symm
  have dry : ∀ z : ℤ, |z-o| ≤ 1801*(s.next.B:ℤ) →
      ∀ t : Time, t ≤ v+3*s.high → Ten.point z t ∉ scars (installed g).base e.j.n e.j.w := by
    intro z width t ht
    rw [abs_le] at width
    have h : t ≤ endDate f e.j.n :=
      ht.trans ((add_le_add_right (mul_le_mul_of_nonneg_right
        (by norm_num : (3:Time) ≤ 6) zero_le) v).trans (reserveSpan _ _ date))
    refine e.waiting.1.clean z ?_ ?_ t h ?_
    · change e.x-Lift21.guard*(s.next.B:ℤ) ≤ z
      norm_num [Lift21.guard,C₂,Twelve.span₀]
      omega
    · change z < e.x+(Lift21.guard+2:ℤ)*s.next.B
      norm_num [Lift21.guard,C₂,Twelve.span₀]
      omega
    exact (show (endDate f e.j.n:Time) < Ysize f e.j.n * H f e.j.n by
      unfold H
      exact_mod_cast paidToZero f e.j.n).trans_le le_add_self
  constructor
  · intro t endAt _ y near
    have reach : |y-o| ≤ 1800*(s.next.B:ℤ) := by
      rw [←ratio,←mul_assoc]
      change |y-o| ≤ ((1800*s.Q:ℕ):ℤ)*(s.B:ℤ) at near
      simpa using near
    refine Reach.paidGuard (j:=e.j) (y:=y) (t:=t) ?_ _ (by simp)
    intro z dist a high _
    change |z-y| ≤ 9*(s.B:ℤ) at dist
    rw [abs_le] at dist reach
    exact dry z (by rw [abs_le];omega) a (high.trans (add_le_add_left endAt _))
  · intro a t endAt warm span k site
    refine ⟨?_,warm,span⟩
    intro z diff u upto _ bad
    have step : (k:ℤ)*s.B ≤ (s.next.B:ℤ) := by
      rw [←ratio]
      exact_mod_cast Nat.mul_le_mul_right _ site.le
    have lo : 0 ≤ (k:ℤ)*s.B := by positivity
    change 100*|z-(o+k*(s.B:ℤ))| ≤ 9*(s.next.B:ℤ) at diff
    have close : |z-(o+k*(s.B:ℤ))| ≤ (s.next.B:ℤ) := by omega
    rw [abs_le] at close
    apply dry z (by rw [abs_le];omega) u (upto.trans (add_le_add_left endAt _))
    rw [←e.waiting.1.level.1.2,Ten.damage_iff]
    exact bad

/-- Every captured fresh conversion in a pending round reads a signed letter.
The earlier germ comes from Fresh, and occupation follows from the crossing. -/
theorem freshInk : FreshInk := by
  intro seed g e o v near fresh cap
  obtain ⟨run,payment,k,site,germ⟩ := fresh
  have history := printingHistory (e:=e) near run.2.2.1
  obtain ⟨_,_,_,d,cross⟩ := run
  have body : Cradle.Glass.FreshBody e.j o v := by
    constructor
    · intro i inside t tv early
      have lo : e.stop ≤ t := le_of_add_le_add_right (payment.trans early)
      obtain ⟨q,path⟩ := cross i inside
      have mark := (path.site t ⟨lo,tv⟩).2.2
      change (stateRow e.j.r e.j.h o t i).kind.live
      rcases lt_or_ge t q with h|h
      · rw [mark.1 h];decide
      · rw [mark.2 h];decide
    · refine ⟨k,site,?_⟩
      change (stateRow e.j.r e.j.h o (v-500*(e.j.s.Q:Time)*e.j.s.high) k).kind ≠ .member
      rw [germ];decide
  obtain ⟨color,paid,_⟩ := Cradle.Glass.converted g e.j (seed g e.j) o v cap.1.2.2 history body
  exact ⟨color,paid⟩

/-- A physical conversion window with its lower time budget already gives
the required arrival, independently of all earlier arm losses. -/
theorem Window.arrives (seed : Seeded) (w : Window e o b) (paid : backed e b) :
    Lift21.arrived (installed g).orbit e.j.w e.j.n e.x := by
  obtain ⟨v,time,run,cap⟩ := capture g e o b w
  obtain ⟨d,signed⟩ := freshInk seed g e o v w.near (w.fresh paid time run) cap
  exact seen g e o v w.near (w.after.trans time.1) run cap d signed
#print axioms Window.arrives

end
end Gacs.Paper.Frontier.Time19.Chase.Pressure.Ripe
