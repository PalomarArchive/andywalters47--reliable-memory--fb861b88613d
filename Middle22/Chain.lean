module

public import Mine.ChainHold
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

/-! A chain of links read at staggered dates stands as one chain while its first member lives. Its first broken pitch
would have been open on one side at its last read, while both its links are there from their readings on. So that read
came before the link to the pitch before it was read, and the loss less than one dwell after. The donor itself is never
the broken pitch. Losses elsewhere in the band, also that of the pitch being refilled, do not matter. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R : ℤ} {h z₀ z₁ : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}

theorem World.chain_right55 (W : World L R h z₀ z₁ M J D Ev) {x : ℤ} {s E : ℝ} (c : ℤ → ℝ) (lx : L ≤ x)
    (sE : s ≤ E) (top : E ≤ z₁) (tie : ∀ m, x < m → m ≤ R → J m (c m) ∧ z₀ ≤ c m ∧ c m ≤ s)
    (step : ∀ m, x < m → m < R → c (m+1) ≤ c m ∧ c m ≤ c (m+1)+9*h)
    (stay : ∀ u, c (x+1) ≤ u → u ≤ E → M x u)
    (none : ∀ y t w, x < y → y < R → D y t w → t < c y → c y < w → E < w) :
    ∀ z, s ≤ z → z ≤ E → right J R x z := by
  have pos := W.pos
  let F := Ev.filter fun w => ∃ y t, x < y ∧ y < R ∧ D y t w ∧ c y < w ∧ w ≤ E
  have breaks {m : ℤ} {z : ℝ} (xm : x < m) (mR : m ≤ R) (cz : c m ≤ z) (zE : z ≤ E) (gone : ¬J m z) :
      ∃ y t w, x < y ∧ y < R ∧ D y t w ∧ c y < w ∧ w ≤ z := by
    obtain ⟨on,lo,-⟩ := tie m xm mR
    obtain ⟨y,t,w,hy,ly,yR,d,a,b⟩ := W.cut (by omega) mR lo cz (by linarith) on gone
    rcases hy with rfl|rfl
    · exact ⟨y,t,w,xm,yR,d,a,b⟩
    rcases (show x = m-1 ∨ x < m-1 by omega) with eq|lt
    · refine ((W.short d).2.2.2 ?_).elim
      rw [←eq]
      refine stay w ?_ (by linarith)
      rw [show x+1 = m by omega]; exact a.le
    refine ⟨m-1,t,w,lt,yR,d,?_,b⟩
    by_contra! early
    have ⟨u,v⟩ := step (m-1) lt (by omega)
    rw [show m-1+1 = m by ring] at u v
    have back := W.back ly yR lo a.le early (by have := (tie (m-1) lt (by omega)).2.2; linarith) (W.ends on).1
      (W.short d).2.2.2 (W.ends (tie (m-1) lt (by omega)).1).2
    linarith
  intro z sz zE m xm mR
  by_contra gone
  have some₁ : F.Nonempty := by
    obtain ⟨y,t,w,xy,yR,d,a,b⟩ := breaks xm mR ((tie m xm mR).2.2.trans sz) zE gone
    exact ⟨w,Finset.mem_filter.mpr ⟨(W.short d).2.2.1,y,t,xy,yR,d,a,by linarith⟩⟩
  obtain ⟨w,hw,least⟩ := Finset.exists_min_image F id some₁
  obtain ⟨-,y,t,xy,yR,d,cw,wE⟩ := Finset.mem_filter.mp hw
  obtain ⟨tw,wt,-,-⟩ := W.short d
  have far : c y ≤ t := by
    by_contra! near
    exact (none y t w xy yR d near cw).not_ge wE
  have whole {n : ℤ} (xn : x < n) (nR : n ≤ R) (cn : c n ≤ t) : J n t := by
    by_contra gone
    obtain ⟨y',t',w',xy',yR',d',a,b⟩ := breaks xn nR cn (by linarith) gone
    have := least w' (Finset.mem_filter.mpr ⟨(W.short d').2.2.1,y',t',xy',yR',d',a,by linarith⟩)
    simp only [id] at this
    linarith
  exact W.last d ⟨whole xy yR.le far,whole (by omega) (by omega) ((step y xy yR).1.trans far)⟩

theorem World.chain_left55 (W : World L R h z₀ z₁ M J D Ev) {x : ℤ} {s E : ℝ} (c : ℤ → ℝ) (xR : x < R)
    (sE : s ≤ E) (top : E ≤ z₁) (tie : ∀ m, L ≤ m → m ≤ x → J m (c m) ∧ z₀ ≤ c m ∧ c m ≤ s)
    (step : ∀ m, L ≤ m → m < x → c m ≤ c (m+1) ∧ c (m+1) ≤ c m+9*h)
    (stay : ∀ u, c x ≤ u → u ≤ E → M x u)
    (none : ∀ y t w, L ≤ y → y < x → D y t w → t < c (y+1) → c (y+1) < w → E < w) :
    ∀ z, s ≤ z → z ≤ E → left J L x z := by
  intro z a b
  refine flip_right.mp (W.flip.chain_right55 (x:=-x) (fun m => c (1-m)) (by omega) sE top (fun m l r => ?_) (fun m l r => ?_)
    (fun u p q => ?_) (fun y t w l r d p q => ?_) z a b)
  · exact tie (1-m) (by omega) (by omega)
  · have := step (-m) (by omega) (by omega)
    rw [show -m+1 = 1-m by ring] at this
    simpa [show 1-(m+1) = -m by ring] using this
  · simp only [neg_neg]
    refine stay u ?_ q
    simpa using p
  exact none (-y) t w (by omega) (by omega) d (by rwa [show -y+1 = 1-y by ring]) (by rwa [show -y+1 = 1-y by ring])
end
end Gacs.Paper.Frontier.Front
