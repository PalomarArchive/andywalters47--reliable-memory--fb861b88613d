module

public import Mine.EndFill
public import Mine.TracesTally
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

/-! The count at an end. The end input asks for a date m, among 990, with no loss from slot m until 3700 dwells into slot
m+4. If every late loss comes at most 50,775 dwells after a root, a root spoils at most five dates m. The roots are the
losses of original members, at most 42, and further dates, at most four in any 28 slots. With ten exceptional slots this
spoils at most 980 dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {r : Rims j.s} {i k m n E : ℕ}
  {a b c g o s t u v w : Time}

/-- Numbers that are pairwise less than five apart are at most five. -/
theorem five_card {S : Finset ℕ} (close : ∀ m ∈ S, ∀ n ∈ S, n < m+5) : S.card ≤ 5 := by
  rcases S.eq_empty_or_nonempty with rfl|some'
  · simp
  have sub : S ⊆ Finset.Ico (S.min' some') (S.min' some'+5) := fun n hn =>
    Finset.mem_Ico.mpr ⟨S.min'_le n hn,close _ (S.min'_mem some') n hn⟩
  have := Finset.card_le_card sub
  rwa [Nat.card_Ico,Nat.add_sub_cancel_left] at this

theorem slot_cover : ∀ N, slot j v m ≤ t → t ≤ slot j v (m+N) → 0 < N →
    ∃ i < N, slot j v (m+i) ≤ t ∧ t ≤ slot j v (m+i+1) := by
  intro N lo
  induction N with
  | zero => intro _ h; exact absurd h (lt_irrefl _)
  | succ N ih =>
    intro hi _
    rcases le_total (slot j v (m+N)) t with h|h
    · exact ⟨N,by omega,h,hi⟩
    rcases Nat.eq_zero_or_pos N with rfl|pos
    · exact ⟨0,by omega,lo,hi⟩
    obtain ⟨i,hi',x⟩ := ih h pos
    exact ⟨i,by omega,x⟩

/-- Every loss of the opening in a slot outside X comes at most 50,775 dwells after a root. -/
def EndRooted (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (T : Set Time) (X : Finset ℕ) : Prop :=
  ∀ n k w, 1 ≤ n → n < 995 → n ∉ X → r.L ≤ k → k < r.R → slot j v n ≤ w → w ≤ slot j v (n+1) →
    w ≤ slot j v 994+3700*j.s.high →
    e.falls k (slot j v 1) w → ∃ o, o ≤ w ∧ w ≤ o+50775*j.s.high ∧ (o ∈ T ∨ ∃ k', r.L ≤ k' ∧ k' < r.R ∧ e.original v k' o)

/-- At most four dates of T in any 28 slots. -/
def Sparse (j : Stage p d) (v : Time) (T : Finset Time) : Prop :=
  ∀ n, (T.filter (fun o => slot j v n < o ∧ o ≤ slot j v (n+28))).card ≤ 4

/-- The dates m that a root at o can spoil. -/
def spoilt (j : Stage p d) (v o : Time) : Finset ℕ :=
  (Finset.Icc 1 990).filter (fun m => slot j v m < o+50775*j.s.high ∧ o ≤ slot j v (m+4)+3700*j.s.high)

theorem spoilt_card : (spoilt j v o).card ≤ 5 := by
  refine five_card (fun m hm n hn => ?_)
  by_contra! far
  have lo := (Finset.mem_filter.mp hm).2.2
  have hi := (Finset.mem_filter.mp hn).2.1
  have : o+50775*j.s.high ≤ slot j v n := by
    refine (add_le_add_left lo _).trans (le_trans (le_of_eq ?_) (slot_mono j v far))
    unfold slot; push_cast; ring
  exact this.not_gt hi

/-- A date m with no loss in its run and without an exceptional slot. -/
theorem quiet_run {T : Finset Time} {X : Finset ℕ} (root : e.EndRooted r v T X) (sparse : Sparse j v T) (ten : X.card ≤ 10) :
    ∃ m, 1 ≤ m ∧ m ≤ 990 ∧ (∀ i < 5, m+i ∉ X) ∧
      ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k (slot j v m) (slot j v (m+4)+3700*j.s.high) := by
  have pick : ∀ k, ∃ o, (∃ o, e.original v k o) → e.original v k o := by
    intro k
    by_cases h : ∃ o, e.original v k o
    · obtain ⟨o,ho⟩ := h
      exact ⟨o,fun _ => ho⟩
    exact ⟨0,fun h' => absurd h' h⟩
  choose D hD using pick
  let G : ℕ → Finset Time := fun l => T.filter (fun o => slot j v (28*l) < o ∧ o ≤ slot j v (28*l+28))
  let A := (Finset.Ico r.L r.R).biUnion fun k => spoilt j v (D k)
  let B := ((Finset.range 36).biUnion G).biUnion fun o => spoilt j v o
  let C := X.biUnion fun x => (Finset.Icc 1 990).filter (fun m => m ≤ x ∧ x ≤ m+4)
  have cardA : A.card ≤ 210 := by
    have h := Finset.card_biUnion_le_card_mul (Finset.Ico r.L r.R) (fun k => spoilt j v (D k)) 5 (fun _ _ => spoilt_card)
    rw [Nat.card_Ico] at h
    have wide := r.ends
    unfold delta at wide
    change A.card ≤ _ at h
    omega
  have cardB : B.card ≤ 720 := by
    have h₁ := Finset.card_biUnion_le_card_mul (Finset.range 36) G 4 (fun l _ => sparse (28*l))
    rw [Finset.card_range] at h₁
    have h₂ := Finset.card_biUnion_le_card_mul ((Finset.range 36).biUnion G) (fun o => spoilt j v o) 5
      (fun _ _ => spoilt_card)
    change B.card ≤ _ at h₂
    omega
  have cardC : C.card ≤ 50 := by
    have h := Finset.card_biUnion_le_card_mul X (fun x => (Finset.Icc 1 990).filter (fun m => m ≤ x ∧ x ≤ m+4)) 5
      (fun x _ => five_card (fun m hm n hn => by
        have h₁ := (Finset.mem_filter.mp hm).2
        have h₂ := (Finset.mem_filter.mp hn).2
        omega))
    change C.card ≤ _ at h
    omega
  obtain ⟨m,hm,good⟩ : ∃ m ∈ Finset.Icc 1 990, m ∉ A ∪ B ∪ C := by
    by_contra! all
    have h₀ := Finset.card_le_card (show Finset.Icc 1 990 ⊆ A ∪ B ∪ C from all)
    have h₁ := Finset.card_union_le (A ∪ B) C
    have h₂ := Finset.card_union_le A B
    rw [Nat.card_Icc] at h₀
    omega
  have range := Finset.mem_Icc.mp hm
  have plain : ∀ i < 5, m+i ∉ X := fun i hi bad => good
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m+i,bad,Finset.mem_filter.mpr ⟨hm,by omega,by omega⟩⟩))
  refine ⟨m,range.1,range.2,plain,?_⟩
  rintro k lk kr ⟨w,date,sw,gone,c,sc,cw,old⟩
  have stop : slot j v (m+4)+3700*j.s.high ≤ slot j v 995 := by
    refine le_trans ?_ (slot_mono j v (show m+4+1 ≤ 995 by omega))
    rw [slot_step j v (m+4)]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (3700:Time) ≤ 54475) zero_le) _
  have up : w ≤ slot j v (m+5) := date.2.trans (by
    rw [show m+5 = m+4+1 by ring,slot_step j v (m+4)]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (3700:Time) ≤ 54475) zero_le) _)
  obtain ⟨l,hl,here,there⟩ := slot_cover 5 date.1.le up (by omega)
  obtain ⟨o,ow,wo,src⟩ := root (m+l) k w (by omega) (by omega) (plain l hl) lk kr here there
    (date.2.trans (add_le_add_left (slot_mono j v (by omega)) _)) ⟨sw,gone,c,(slot_mono j v range.1).trans sc,cw,old⟩
  have hit : m ∈ spoilt j v o := Finset.mem_filter.mpr ⟨hm,date.1.trans_le wo,ow.trans date.2⟩
  rcases src with mem|⟨k',l',h,org⟩
  · have low : slot j v 0 < o := by
      refine lt_of_add_lt_add_right (a:=50775*j.s.high) (lt_of_le_of_lt ?_ (date.1.trans_le wo))
      refine le_trans ?_ (slot_mono j v range.1)
      rw [slot_step j v 0]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (50775:Time) ≤ 54475) zero_le) _
    obtain ⟨n,hn,lo,hi⟩ : ∃ n < 1008, slot j v n < o ∧ o ≤ slot j v (n+1) := by
      have top : o ≤ slot j v (0+1008) := (ow.trans (date.2.trans stop)).trans (slot_mono j v (by omega))
      have ex : ∃ n, o ≤ slot j v n := ⟨_,top⟩
      have some₁ : Nat.find ex ≠ 0 := fun h => absurd (h ▸ Nat.find_spec ex) (not_le.mpr low)
      have small : Nat.find ex ≤ 0+1008 := Nat.find_min' ex top
      refine ⟨Nat.find ex-1,by omega,not_le.mp (Nat.find_min ex (by omega)),?_⟩
      rw [show Nat.find ex-1+1 = Nat.find ex by omega]
      exact Nat.find_spec ex
    refine good (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨o,?_,hit⟩)))
    exact Finset.mem_biUnion.mpr ⟨n/28,Finset.mem_range.mpr (by omega),Finset.mem_filter.mpr
      ⟨mem,(slot_mono j v (by omega)).trans_lt lo,hi.trans (slot_mono j v (by omega))⟩⟩
  have eq : D k' = o := (hD k' ⟨o,org⟩).once org
  exact good (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
    ⟨k',Finset.mem_Ico.mpr ⟨l',h⟩,by rw [eq]; exact hit⟩)))

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.quiet_run
