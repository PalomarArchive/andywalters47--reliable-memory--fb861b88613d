module

public import Gacs.Paper.S17.Advert
public import Gacs.Paper.S15.Paths

/-! Lemmas 17.2(1–2) → 20.2. Convert the actual old read of
a live site into vertical links of 15.1. This permits tracing
the measured depth behind a Purge or an issued grant. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell path link vertical horizontal)
open Gap15 (viewed producedAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {u t b : Time}

/-- One vertical step to the determining switch, then an
optional second step to the observation time. -/
theorem vertical_read (g : guard A.M A.h x t true)
    (o : (atCell A ⟨x,u⟩).kind.live) (e : (atCell A ⟨x,b⟩).kind.live)
    (a : u < b) (k : b ≤ t) (l : t < u+2*A.M.P.upper)
    (h : ∀ i, u < i → i < b → ¬switch A.h x i)
    (y : ∀ i, b < i → i ≤ t → ¬switch A.h x i) :
    ∃ ps, path A ⟨x,u⟩ ps ⟨x,t⟩ := by
  have clean : ∀ i ∈ body x A.M.B, ∀ v ∈ Set.Icc u t, A.h i v ∉ A.M.L.bad := by
    intro i m v d r
    refine g t le_rfl le_self_add v ⟨l.trans_le (add_le_add_left d.1 _),
      d.2.trans le_self_add⟩ ⟨i,Ten.in_I.mpr ?_,r⟩
    simp [body] at m
    simp; omega
  have z : vertical A ⟨x,u⟩ ⟨x,b⟩ := ⟨rfl,a,o,fun i p v w =>
    clean i p v ⟨w.1,w.2.trans k⟩,fun i w => h i w.1 w.2⟩
  rcases k.eq_or_lt with d|d
  · subst t
    exact ⟨_,.step (Or.inl z) (.nil _)⟩
  have v : vertical A ⟨x,b⟩ ⟨x,t⟩ := ⟨rfl,d,e,fun i p r w =>
    clean i p r ⟨a.le.trans w.1,w.2⟩,fun i w => y i w.1 w.2.le⟩
  exact ⟨_,.step (Or.inl z) (.step (Or.inl v) (.nil _))⟩

/-- A recently read predecessor of a live letter always
carries an actual production, and a path if that predecessor
was live. No assumption of a full period of uptime. -/
theorem reads_back (q : Ground A) (c : viewed A x t)
    (m : (atCell A ⟨x,t⟩).kind.live) (e : A.M.P.upper ≤ t) :
    ∃ u, u < t ∧ t < u+2*A.M.P.upper ∧ producedAt A x u t ∧
      ((atCell A ⟨x,u⟩).kind.live → ∃ ps, path A ⟨x,u⟩ ps ⟨x,t⟩) := by
  obtain ⟨f,l,f₀,z⟩ := Gap15.recent_live q c m e
  obtain ⟨b,k,sw,eq,last₀⟩ := latest q.regular.right q.regular.finite x t
  have recent := f₀.trans_le (add_le_add_left (last₀ f l z) _)
  have pos : 0 < b := by
    by_contra! y
    exact recent.not_ge ((add_le_add_left y _).trans (by simpa))
  obtain ⟨w,b₀,wb,_⟩ := prior q.regular.finite pos sw
  obtain ⟨test,act⟩ := c b k recent
  have live : (atCell A ⟨x,b⟩).kind.live := by
    change (A.F (A.h x t)).kind.live at m
    rw [eq] at m
    exact m
  have old : A.M.L.present (A.h x w) := by
    rcases Fifteen.prior_live A q test live with ⟨d,_⟩|⟨y,j,yp⟩
    · exact (pos.ne' d).elim
    have pre : leftValue A.h x b (A.h x w) :=
      ⟨w,wb.1,fun _ i d => throughout q.regular.right wb i.le d⟩
    rwa [left_unique pre j]
  obtain ⟨u,wu,lag,age,_,r⟩ := observation q.tests q.regular.right q.regular.finite b₀ wb old act
  have ub : u < b := (lt_add_of_pos_right _ (by have := A.M.P.pos; positivity :
    0 < A.M.P.lower/4)).trans_le lag
  have short : t < u+2*A.M.P.upper := by
    rw [two_mul,←add_assoc]; exact recent.trans (add_lt_add_left age _)
  refine ⟨u,ub.trans_le k,short,by unfold producedAt; rwa [eq],?_⟩
  intro j
  have guard₀ := (c _ le_rfl (lt_add_of_pos_right _ (A.M.P.pos.trans_le A.M.P.ordered))).2
  exact vertical_read guard₀ j live ub k short
    (fun i b₁ y d => y.not_ge (wb.2.2 i (wu.trans b₁) d))
    (fun i b₁ y d => b₁.not_ge (last₀ i y d))

end
end Gacs.Paper.Seventeen
