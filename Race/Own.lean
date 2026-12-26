module

public import Race.Member

/-! §21.12. Beside a cell which has stood in its place since a date before `stop`, a live cell other than a germ belongs to the same
home. So while the home turns, a germ of the home still sees no strange wish. -/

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
variable {g : Goal} {e : Round g} {c x y z : ℤ} {i : Address e.j.s} {r : Bool} {a q t v : Time}

theorem own (seed : Seeded) (space : |c-e.x| ≤ 93*big (installed g).plan e.j.n) (from₀ : a ≤ e.stop) (cap : t ≤ dusk e)
    (stand : ∀ v, a ≤ v → v ≤ t → e.j.present (body e.j c i.val) v ∧ (col e.j c i.val v).core.val.addr.val = i.val)
    (near' : |y - body e.j c i.val| < 2*(e.j.s.B:ℤ)) (live : otherLive (e.j.data y t)) :
    ∃ ad : Address e.j.s, y = body e.j c ad.val := by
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
  have mine := stand v (from₀.trans after) (vq.trans qt)
  have p1 : e.j.present (body e.j c' l.val) v := ((installed g).present _ _).mpr (there.1.trans_ne (by decide : Kind.germ ≠ .vac))
  have legal := e.j.ground.regular.legal v
  have h1 : body e.j c' l.val < body e.j c i.val → body e.j c' l.val + (e.j.s.B:ℤ) ≤ body e.j c i.val := legal _ _ p1 mine.1
  have h2 : body e.j c i.val < body e.j c' l.val → body e.j c i.val + (e.j.s.B:ℤ) ≤ body e.j c' l.val := legal _ _ mine.1 p1
  rw [abs_lt] at pos
  have same : body e.j c' l.val = body e.j c i.val := by omega
  have ln : l.val = i.val := by
    have : col e.j c' l.val v = col e.j c i.val v := by unfold col; rw [same]
    exact there.2.symm.trans ((by rw [this] : (col e.j c' l.val v).core.val.addr.val = (col e.j c i.val v).core.val.addr.val).trans mine.2)
  have cc : c' = c := by
    rw [ln] at same; unfold body at same; linarith
  exact ⟨ad,by rw [←cc]; exact spot.symm⟩
#print axioms own

/-- A germ near the home has no wish for a member or an arm. -/
theorem quietGerm (seed : Seeded) (space : |c-e.x| ≤ 90*big (installed g).plan e.j.n) (cap : q ≤ dusk e) (X : spot e x)
    (d1 : |z - body e.j c (center e.j.s + x)| < 2*(e.j.s.B:ℤ)) (live : (e.j.data z q).kind.live) (germ : (e.j.data z q).kind = .germ) :
    (e.j.data z q).sprout.wish (!r) = .latent ∨ (e.j.data z q).sprout.wish (!r) = .germ := by
  have B0 : (0:ℤ) < e.j.s.B := by have := e.j.M.width; exact_mod_cast this
  have bigB : (big (installed g).plan e.j.n:ℤ) = (e.j.s.Q:ℤ)*e.j.s.B := by exact_mod_cast (limits e.j.s).1
  have Q0 := (stages e.j.s).1
  have big0 : (0:ℤ) ≤ big (installed g).plan e.j.n := by rw [bigB]; positivity
  have paid : q ≤ byFinish (installed g).plan e.j.n := (cap.trans le_self_add).trans (duskBudget e).1
  have wide : |z - c| ≤ 4*big (installed g).plan e.j.n := by
    have : z - c = (z - body e.j c (center e.j.s + x)) + x*e.j.s.B := by unfold body; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos B0,bigB]
    have l : |x| ≤ 3*e.j.s.Q := by
      unfold spot at X; rw [Set.mem_Ico] at X
      have c0 : center e.j.s = (e.j.s.Q:ℤ)/2 := rfl
      rw [abs_le]; omega
    have := mul_le_mul_of_nonneg_right l B0.le
    have h : (2:ℤ)*e.j.s.B ≤ (e.j.s.Q:ℤ)*e.j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
    linarith
  have band : farBand e.j.s e.x z 0 := by
    unfold farBand
    have : big e.j.s.plan e.j.s.n = big (installed g).plan e.j.n := rfl
    rw [this]
    have := abs_add_le (z-c) (c-e.x)
    rw [show z-c+(c-e.x) = z-e.x by ring] at this
    push_cast; linarith
  have spot' : body e.j z (centerAddress e.j.s).val = z := by
    have : (centerAddress e.j.s).val = center e.j.s := rfl
    unfold body; rw [this]; ring
  have own : col e.j z (centerAddress e.j.s).val q = e.j.data z q := by unfold col; rw [spot']
  obtain ⟨u,w,_,_,_,_,_,there,act⟩ := priorWide (seed g e.j) e.waiting.1 band paid (i:=centerAddress e.j.s) (by rw [own]; exact live)
  have prev := previousKind act (((installed g).present _ _).mp there) (by rw [own]; exact germ)
  have := intend act prev (by rw [own]; exact live) (!r)
  rwa [own] at this

/-- While the cell x and its next cells in the home are germs, its ports are quiet. -/
theorem quietPlace (seed : Seeded) (H : housed e c) (from₀ : a ≤ e.stop) (cap : q ≤ dusk e) (X : spot e x)
    (stand : ∀ v, a ≤ v → v ≤ q → e.j.present (body e.j c (center e.j.s + x)) v ∧ (at' e c x v).core.val.addr.val = center e.j.s + x)
    (germ : ∀ r, spot e (x+sign r) → (at' e c (x+sign r) q).kind = .germ) (self : (at' e c x q).kind = .germ) :
    quietPorts (atCol e.j c (center e.j.s + x) q) := by
  have B0 : (0:ℤ) < e.j.s.B := by have := e.j.M.width; exact_mod_cast this
  have big0 : (0:ℤ) ≤ big (installed g).plan e.j.n := by positivity
  intro r
  rcases actualSide e.j (body e.j c (center e.j.s + x)) q r with none|⟨z,near',live,eq⟩
  · left
    have : ((atCol e.j c (center e.j.s + x) q).side r).2 = blankData e.j.s := none
    rw [this]; rfl
  have eq : ((atCol e.j c (center e.j.s + x) q).side r).2 = e.j.data z q := eq
  rw [eq]
  have d1 : |z - body e.j c (center e.j.s + x)| < 2*(e.j.s.B:ℤ) := by
    have : (e.j.M.B:ℤ) = e.j.s.B := rfl
    rw [abs_lt]
    cases r <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at near' <;> omega
  refine quietGerm seed ((homeMid H).trans (by linarith)) cap X d1 live ?_
  by_contra no
  obtain ⟨ad,place⟩ := own (i:=⟨center e.j.s + x,X⟩) seed ((homeMid H).trans (by linarith)) from₀ cap stand d1 ⟨live,no⟩
  have shape : z - body e.j c (center e.j.s + x) = (ad.val - (center e.j.s + x))*e.j.s.B := by rw [place]; unfold body; ring
  rw [shape,abs_mul,abs_of_pos B0] at d1
  have small : |ad.val - (center e.j.s + x)| < 2 := lt_of_mul_lt_mul_right d1 B0.le
  rw [abs_lt] at small
  have A := ad.2
  have s1 : sign true = 1 := rfl
  have s0 : sign false = -1 := rfl
  have back : ∀ y, center e.j.s + y = ad.val → (at' e c y q).kind = .germ → False := by
    intro y h k
    refine no ?_
    rw [place,←h]; exact k
  rcases (by omega : ad.val = center e.j.s + x ∨ ad.val = center e.j.s + (x+sign true) ∨ ad.val = center e.j.s + (x+sign false)) with h|h|h
  · exact back x h.symm self
  · exact back _ h.symm (germ true (by unfold spot; rw [←h]; exact A))
  · exact back _ h.symm (germ false (by unfold spot; rw [←h]; exact A))
#print axioms quietPlace

end Ripe
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
