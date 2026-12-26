module

public import Race.Sober

/-! §21.12. Beside a whole home no strange cell is live except a germ. Its own home had stood too, at a date after `stop`,
and two homes do not stand on the same ground. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
namespace Ripe
variable {g : Goal} {e : Round g} {c y : ℤ} {i k l : Address e.j.s} {r : Bool} {a q t v : Time}

/-- Every cell of the home is a germ in its place. -/
def rowed (e : Round g) (c : ℤ) (t : Time) : Prop := ∀ i, here e c i t

/-- A germ passes `stopAt` only after `stop`. -/
theorem afterStop (seed : Seeded) (space : farBand e.j.s e.x c 0) (cap : t ≤ byFinish (installed g).plan e.j.n) (on : here e c i t)
    (late : Gap15.stopAt e.j.s < aged e c i t) : e.stop ≤ t := by
  have cost := wideCost (seed g e.j) e.waiting.1 space cap i on.1 (Subtype.ext on.2)
  have fund := (Gap15.affordable (s:=e.j.s) (huge g)).fit
  have ages := stages e.j.s
  have ratio : 2*e.j.s.high ≤ 3*e.j.s.low := (limits e.j.s).2.2.2.2
  have u : e.j.s.U = 2*e.j.s.compute + scale e.j.s + 13*e.j.s.Q := by
    unfold Level.U Level.stop Level.growing Level.process Level.compute scale
    ring
  have k : scale e.j.s ≤ e.j.s.compute := by
    rw [Level.compute,mul_assoc e.j.s.plan.K,mul_assoc e.j.s.plan.K]
    exact Nat.le_mul_of_pos_left _ (by have := room1024 e; omega)
  have less : scale e.j.s ≤ Gap15.stopAt e.j.s := by
    omega
  have ticks : 3*scale e.j.s ≤ ticksAt (col e.j c i.val t) := by
    unfold ticksAt
    have : (col e.j c i.val t).core.val.age.val = aged e c i t := rfl
    rw [this]
    have : 132*aged e c i t ≤ p₁*aged e c i t := Nat.mul_le_mul_right _ (by decide)
    omega
  have early : e.stop ≤ 2*(scale e.j.s:Time)*e.j.s.high := e.early
  refine early.trans (le_trans ?_ cost)
  calc 2*(scale e.j.s:Time)*e.j.s.high = (scale e.j.s:Time)*(2*e.j.s.high) := by ring
    _ ≤ (scale e.j.s:Time)*(3*e.j.s.low) := mul_le_mul_of_nonneg_left ratio zero_le
    _ = ((3*scale e.j.s:ℕ):Time)*e.j.s.low := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ticks) zero_le

theorem alone (seed : Seeded) (space : |c-e.x| ≤ 93*big (installed g).plan e.j.n) (from₀ : a ≤ e.stop) (at' : a ≤ t) (cap : t ≤ dusk e)
    (row : ∀ v, a ≤ v → v ≤ t → rowed e c v) (near' : |y - body e.j c i.val| < 2*(e.j.s.B:ℤ)) (live : otherLive (e.j.data y t)) : False := by
  have B0 : (0:ℤ) < e.j.s.B := by have := e.j.M.width; exact_mod_cast this
  have bigB : (big (installed g).plan e.j.n:ℤ) = (e.j.s.Q:ℤ)*e.j.s.B := by exact_mod_cast (limits e.j.s).1
  have Q0 : 2 ≤ e.j.s.Q := by have := (stages e.j.s).1; omega
  have usual := shoreUsual live.1 live.2
  change -(e.j.s.Q:ℤ) ≤ (e.j.data y t).core.val.addr.val ∧ (e.j.data y t).core.val.addr.val < 2*(e.j.s.Q:ℤ) at usual
  generalize had : (e.j.data y t).core.val.addr = ad at usual
  obtain ⟨c',hc⟩ : ∃ c', c' = y - (ad.val - center e.j.s)*e.j.s.B := ⟨_,rfl⟩
  have spot : body e.j c' ad.val = y := by rw [hc]; unfold body; ring
  have li := i.2; have la := ad.2
  rw [Set.mem_Ico] at li la
  have gap : c'-c = (y - body e.j c i.val) + (i.val-ad.val)*e.j.s.B := by rw [hc]; unfold body; ring
  have wide : |c'-c| ≤ 6*big (installed g).plan e.j.n := by
    rw [gap,bigB]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos B0]
    have : |i.val-ad.val| ≤ 5*e.j.s.Q := by rw [abs_le]; omega
    have := mul_le_mul_of_nonneg_right this B0.le
    have q : (2:ℤ)*e.j.s.B ≤ (e.j.s.Q:ℤ)*e.j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
    linarith
  have big0 : (0:ℤ) ≤ big (installed g).plan e.j.n := by rw [bigB]; positivity
  have space' : |c'-e.x| ≤ 100*big (installed g).plan e.j.n := by
    have := abs_add_le (c'-c) (c-e.x)
    rw [show c'-c+(c-e.x) = c'-e.x by ring] at this
    linarith
  have band : farBand e.j.s e.x c' 0 := by
    unfold farBand
    have : big e.j.s.plan e.j.s.n = big (installed g).plan e.j.n := rfl
    rw [this]; push_cast; linarith
  have eq : col e.j c' ad.val t = e.j.data y t := by unfold col; rw [spot]
  obtain ⟨b1,_,_⟩ := duskBudget e
  have paid : t ≤ byFinish (installed g).plan e.j.n := (cap.trans le_self_add).trans b1
  obtain ⟨m,q,_,qt,_,was,top⟩ := fromHome (c:=c') (i:=ad) seed space' cap (by rw [eq]; exact had) (by rw [eq]; exact live)
  obtain ⟨l,pos,small⟩ : ∃ l : Address e.j.s, |body e.j c' l.val - body e.j c i.val| < e.j.s.B ∧ True := by
    rw [abs_lt] at near'
    have shape (z : ℤ) : body e.j c' z - body e.j c i.val = (y - body e.j c i.val) + (z-ad.val)*e.j.s.B := by
      rw [←spot]; unfold body; ring
    rcases lt_or_ge (y - body e.j c i.val) (e.j.s.B:ℤ) with h|h
    · rcases lt_or_ge (-(e.j.s.B:ℤ)) (y - body e.j c i.val) with h'|h'
      · exact ⟨ad,by rw [shape,sub_self,zero_mul,add_zero,abs_lt]; exact ⟨h',h⟩,trivial⟩
      · refine ⟨⟨ad.val+1,by rw [Set.mem_Ico]; omega⟩,?_,trivial⟩
        rw [shape,abs_lt]; constructor <;> linarith
    · refine ⟨⟨ad.val-1,by rw [Set.mem_Ico]; omega⟩,?_,trivial⟩
      rw [shape,abs_lt]; constructor <;> linarith
  obtain ⟨v,vq,there,late⟩ := lateRow seed band (qt.trans paid) was (by have : aged e c' m q = e.j.s.U-1 := top; omega) l
  have after := afterStop seed band ((vq.trans qt).trans paid) there late
  have mine := row v (from₀.trans after) (vq.trans qt) i
  have p1 : e.j.present (body e.j c' l.val) v := ((installed g).present _ _).mpr (there.1.trans_ne (by decide : Kind.germ ≠ .vac))
  have p2 : e.j.present (body e.j c i.val) v := ((installed g).present _ _).mpr (mine.1.trans_ne (by decide : Kind.germ ≠ .vac))
  have legal := e.j.ground.regular.legal v
  have h1 : body e.j c' l.val < body e.j c i.val → body e.j c' l.val + (e.j.s.B:ℤ) ≤ body e.j c i.val := legal _ _ p1 p2
  have h2 : body e.j c i.val < body e.j c' l.val → body e.j c i.val + (e.j.s.B:ℤ) ≤ body e.j c' l.val := legal _ _ p2 p1
  rw [abs_lt] at pos
  have same : body e.j c' l.val = body e.j c i.val := by omega
  have ln : l.val = i.val := by
    have : col e.j c' l.val v = col e.j c i.val v := by unfold col; rw [same]
    exact there.2.symm.trans ((by rw [this] : (col e.j c' l.val v).core.val.addr.val = (col e.j c i.val v).core.val.addr.val).trans mine.2)
  have cc : c' = c := by
    rw [ln] at same; unfold body at same; linarith
  subst cc
  have germ := (row t at' le_rfl ad).1
  exact live.2 ((congrArg (fun z => z.kind) eq).symm.trans germ)
#print axioms alone

end Ripe
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
