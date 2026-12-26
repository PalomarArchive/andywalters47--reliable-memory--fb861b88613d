module

public import Cont.Prompt
public import Cont.Rootwindow
public import Cont.Leftfill
public import Cont.Dyed

/-! **A sender's arm over a body whose own row may still stand.** Two parts. A cell which is no growth cell toward k wishes to grow toward k only if it
is an end member (`Law.quiet_inner`), so members of the crossed body are harmless at every pitch short of the last one. And the end cell of a flagged
stretch leads the arm from its first growth wish up to its last growth age (`root_leads`), with no condition on the crossed body.

WARNING, as in `Leftland`: `L : Law j.s j.M` contains the candidate rules R1-R3. This says nothing about the present machine. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section

section law
variable {s : Level} {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {y : ℤ} {a₀ a t q : Time} {k : Bool}
  {i : Input (Control.S s)} {d : Control.D s}

/-- **A growth cell short of the last age stays a growth cell.** -/
theorem Obeys.grows_on (o : Obeys i d) (g : i.center.2.kind = .growth k) (lv : d.kind.live) (low : i.center.2.core.val.age.val ≤ stopAt s)
    (sU : stopAt s+1 < s.U) : d.kind = .growth k := by
  have nl : i.center.2.kind ≠ .latent := by rw [g]; exact fun h => Kind.noConfusion h
  have ne : ¬ending i := fun e => by
    have c : i.center.2.core.val.age.val = s.U-1 := e.1
    omega
  rw [o.kind,ite_eq_right nl] at lv ⊢
  cases t : timerOut i with
  | none =>
    have q : living i = retired i i.center.2.death := by unfold living; rw [t]
    rw [q] at lv
    exact (lv.2 rfl).elim
  | some w =>
    have q : living i = proceed i w := by unfold living; rw [t]; exact ite_eq_right ne
    rw [q]
    exact g

/-- **`Ground'.quiet` at one site, with members allowed away from the end of their row.** As `Law.quiet_at`. -/
theorem Law.quiet_inner (z : Law s M) (pass : passed M h) (legal : Regular M.L.vacancy M.B h) (lead : a₀+2*M.P.upper ≤ a)
    (sU : stopAt s+1 < s.U)
    (clean : ∀ τ, a₀ ≤ τ → τ ≤ t → guard M h y τ true)
    (new : ∀ σ, a₀ < σ → σ ≤ t → Ten.birth M.L h y σ → (z.at' h y σ).kind = .latent)
    (inner : ∀ e, a₀ < e → e ≤ t → M.L.present (h y e) → (z.at' h y e).kind = .member → (z.at' h y e).core.val.addr.val ≠ endAddr s k)
    (plain : ∀ e, a₀ < e → e ≤ t → (z.at' h y e).kind = .channel k →
      ¬((z.at' h y e).core.val.growing k = true ∧ growAt s < (z.at' h y e).core.val.age.val ∧
        (z.at' h y e).core.val.age.val ≤ stopAt s))
    (aq : a ≤ q) (qt : q ≤ t) (lv : (z.at' h y q).kind.live) (n : (z.at' h y q).kind ≠ .growth k) :
    (Control.actor (z.cell (h y q))).wish k ≠ .growth k := by
  have on : M.L.present (h y q) := (z.present _).mpr lv.1
  have key := z.traced pass legal lead clean (P := fun d => d.kind.live → d.kind ≠ .growth k → d.wish k ≠ .growth k)
    (fun σ l u b lv _ => absurd (new σ l u b) lv.2)
    (fun e σ ae eσ σt one onσ ob lv n w => by
      have ws : wishStep (z.look h y e) k = .growth k := by
        rw [←congrFun (ob.wish ((z.present _).mp onσ)) k]; exact w
      have gt := growth_wish ws
      rcases gt.2.2.2.2.1 with x|x
      · rcases x.1 with c|c
        · exact plain e ae (eσ.le.trans σt) c ⟨gt.2.2.1,gt.1,gt.2.1⟩
        · exact n (ob.grows_on c lv gt.2.1 sU)
      · exact inner e ae (eσ.le.trans σt) one x.2 x.1) aq qt on
  intro c
  exact key lv n (actor_growth c)

end law

section root
open SelfOrg Nineteen Twenty Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Gacs.Paper.Frontier.WorkBand Stage.Ballot
variable {p : Design} {d : ℝ} {j : Stage p d} {o : ℤ} {a N : ℕ} {lo hi a₁ v e : Time}

/-- **The end cell of a flagged stretch leads the arm** from its first growth wish on, as long as it is ready. -/
theorem root_leads (L : Law j.s j.M) (cell : L.cell = j.cell) (b : Stretch j o lo hi (j.s.Q/2)) (dye : dyed j o lo hi)
    (from₀ : lo+2818*j.s.high ≤ date a 0) (to₀ : date a N ≤ hi) (a0 : date a 0 ≤ a₁) (av : a₁ ≤ v) (eN : e ≤ date a N)
    (before : ∀ q, a₁ ≤ q → q < v → (Control.actor (j.cell (j.h (rootAt j o) q))).wish true ≠ .growth true)
    (ready : ∀ q, v ≤ q → q ≤ e → Ready (j.cell (j.h (rootAt j o) q)) true)
    (word : ∀ q, v ≤ q → q ≤ e → ∀ d, Control.Follows (seenAt j o (endIx j.s true) q) d → d.wish true = .growth true)
    (safe : ∀ q, v ≤ q → q ≤ e → guard j.M j.h (rootAt j o+j.s.B) q true) :
    Leads' L j.h (rootAt j o) true (endAddr j.s true) a₁ 0 v e := by
  have q210 := (stages j.s).1
  have mb : j.M.B = j.s.B := rfl
  have pa : ∀ m : ℕ, pitchAt j.M (rootAt j o) true m = rootAt j o+m*j.s.B := fun m => by unfold pitchAt; simp only [ite_true]; rfl
  have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at' Stage.data; rw [cell]
  have rp := rootAt_place (j := j) (o := o)
  have R0 : pitchAt j.M (rootAt j o) true 0 = rootAt j o := by rw [pa]; push_cast; ring
  have R1 : pitchAt j.M (rootAt j o) true (0+1) = rootAt j o+j.s.B := by rw [pa]; push_cast; ring
  have ea : endAddr j.s true = (j.s.Q:ℤ)-1 := rfl
  have lined := lined_of_strip b.strip (a := a) (r := 0) (N := N) from₀ to₀
  have loq : ∀ {q}, v ≤ q → lo ≤ q := fun l => le_self_add.trans (from₀.trans (a0.trans (av.trans l)))
  have row : ∀ q, v ≤ q → q ≤ e → claim j o ((j.s.Q:ℤ)-1) q ∧ (j.data (rootAt j o) q).core.val.frozen.val = 0 := fun q l u => by
    obtain ⟨i,_,i1,_,eq⟩ := at_date (a0.trans (av.trans l)) (u.trans eN)
    have c := lined.1.row i (Nat.zero_le _) i1 ((j.s.Q:ℤ)-1) (by omega) (by omega)
    refine ⟨?_,?_⟩
    · have c1 := c.1
      unfold claim member Stage.markAt at c1 ⊢
      rw [show j.A.h (pt j o ((j.s.Q:ℤ)-1)) q = j.A.h (pt j o ((j.s.Q:ℤ)-1)) (date a i) from eq _]
      exact c1
    · rw [show j.data (rootAt j o) q = j.data (rootAt j o) (date a i) by unfold Stage.data; rw [eq]]
      exact c.2.1
  have giver₀ : giver j.M (rootAt j o+j.s.B) true = Nineteen.place j.s o (endIx j.s true) := by
    rw [← rp]
    unfold giver Ten.shift
    simp only [Bool.not_true,Bool.false_eq_true,ite_false]
    exact add_sub_cancel_right _ _
  exact {
    ready := fun q l u => by rw [R0,cell]; exact ready q l u
    wish := fun q l u v on made => by
      rw [R0,rootAt_place] at made
      rw [cell]
      exact word q l u _ (j.physical _ _ _ made)
    fits := fun q l u on => by
      rw [R1] at on ⊢
      have h := ready_fits b true (loq l) (u.trans (eN.trans to₀)) (by rw [← rp]; exact ready q l u) giver₀ (safe q l u) on
      have e : L.look j.h (rootAt j o+j.s.B) q =
          j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h q) (rootAt j o+j.s.B))) := by
        unfold Law.look; rw [cell]; rfl
      rw [e]; exact h
    body := fun q l u g => by
      rw [R0,data_eq] at g
      exact Kind.noConfusion (g.symm.trans (row q l u).1.1)
    still := by
      obtain ⟨w,dw⟩ := dye
      refine ⟨w,fun q l u _ => ?_⟩
      rw [R0,data_eq]
      refine ⟨(row q l u).2,?_⟩
      have h := dw q ⟨loq l,u.trans (eN.trans to₀)⟩ _ (end_on j.s true).1 (by rw [← rp]; exact (ready q l u).low)
      rwa [← rp] at h
    addr := fun q l u => by
      rw [R0,data_eq,ea]
      push_cast
      rw [zero_mul,add_zero]
      exact (row q l u).1.2
    early := fun q l u _ => by rw [R0,cell]; exact before q l u
    chain := fun k h => absurd h (Nat.not_lt_zero _) }

end root
end
end Gacs.Paper.SteadyBirth
