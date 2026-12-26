module

public import Gacs.Paper.Frontier.HueOwnTrace
public import Gacs.Paper.Frontier.HueGap

/-! §§14.8, 16.3, 21.12. The foot of a member. Followed back in time, a member of the body of o goes to a place of the same body at any date
of the full germ row from which this body started. The trace keeps the color and the grid. The length of the trace and the ages do not matter. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
open Stage Cradle.Splice Ridge
variable {g : Goal} {j : MachineStage g} {o X x : ℤ} {a b v s : Time} {d : Bool}

theorem pitchGuard' (dry : Dry (g:=g) j o v) {k : ℕ} (on : k < j.s.Q) : ∀ q ≤ v, Fourteen.guard j.M j.h (pitch j o k) q true := by
  intro q qv
  have h := dryGuard dry qv (i:=⟨(k:ℤ),by rw [Set.mem_Ico];omega⟩) (by constructor <;> dsimp only <;> omega)
  rwa [atPitch] at h

theorem Ripe.mature (h : Ripe j o x v) : Mature (atCell j.A ⟨x,v⟩) 0 :=
  ⟨h.1,h.2.1,h.2.2.1.ge⟩

/-- A place whose cell finished its period on the body of o was occupied, by a cell of that body, back to the start of the clean stretch. -/
theorem ripe_back (dry : Dry (g:=g) j o v) (floor : 2*j.s.high ≤ a) (span : v ≤ a+reachSpan j.s)
    {k : ℕ} (on : k < j.s.Q) (ripe : Ripe j o (pitch j o k) v) :
    ∀ q, a+j.s.high < q → q ≤ v → j.present (pitch j o k) q := by
  have tape : Search j.s j.L j.h (pitch j o k) a v := ⟨dry _ le_rfl k on,floor,span⟩
  have col := strip_scan (r:=j.r) (c:=j.c) (M:=j.M)
    rfl rfl rfl rfl j.ground tape.dry tape.old tape.span (pitch j o k) (by simp)
  have row := rewind (j.table (Sprout.funds j)) j.orders col
    (fun q h => j.see tape (x:=pitch j o k) (by simp) h.1 h.2) span ripe.2.2.2 ripe.mature
    (by unfold lossJ budgetJ; rw [show attribUnits = 846302829 by decide]; omega) le_rfl le_rfl
  exact fun q aq qv => ((Assembly.receiver.design g).present _ _).mpr (row q aq qv).1.live.1

/-- The foot of a member at any date of the row from which its body started. -/
theorem member_foot (up : j.s.n ≠ 0) (dry : Dry (g:=g) j o v) (owner : LastOwner (g:=g) j o X b v)
    (here : belonging j.A o x v) (ink : j.hue (j.h x v) = d)
    (floor : 2*j.s.high ≤ a) (start : b = a+1200*((j.s.Q:Time)*j.s.high)) (as : a+j.s.high < s)
    (early : s+j.s.high ≤ b) :
    ∃ k < j.s.Q, Trace (Rope j d o) j.s.B x v (pitch j o k) s := by
  let H := j.s.high
  let M := (j.s.Q:Time)*H
  have pos : 0 < H := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have wide : 1000*H ≤ M := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 1000 ≤ j.s.Q by have := reach_modulus j.s;omega)) zero_le
  change b = a+1200*M at start
  have bv : b ≤ v := owner.2.1
  let a₀ := a+900*M
  have late : j.M.P.upper < a₀ := by
    change H < a₀
    unfold a₀
    rify at wide pos ⊢;linarith only [wide,pos,NNReal.coe_nonneg a]
  have below : a₀ ≤ v := by
    unfold a₀
    rify at start bv wide pos ⊢;linarith only [start,bv,wide,pos]
  have gap (y : ℤ) (q : Time) (lo : a₀ < q+H) (hi : q < b) : ¬belonging j.A o y q := by
    refine owner.1.2 y q hi ?_
    rw [mul_assoc]
    change b ≤ q+600*M
    unfold a₀ at lo
    rify at lo start wide pos ⊢;linarith only [lo,start,wide,pos]
  have member (y : ℤ) (q : Time) (h : Kept j True o y q) : belonging j.A o y q := ⟨h.1.2,h.2 trivial⟩
  have old : Kept j True o x v := by
    refine ⟨⟨?_,here.1⟩,fun _ => here.2⟩
    rw [show (j.data x v).kind = .member from here.2]
    exact ⟨by simp [Kind.live],by decide⟩
  obtain ⟨y,c,ac,cv,tr,fin⟩ := own_trace (S:={y | ∃ k < j.s.Q, y = pitch j o k}) (V:=v) up late
    (by rintro _ ⟨k,on,rfl⟩ q qv; exact pitchGuard' dry on q qv)
    (fun y q _ _ h => spot (member y q h)) le_rfl below old ink
  change a₀ < c+H at ac
  rcases fin with ⟨soon,k⟩|⟨ripe,m,cm,mv,mc,mem⟩
  · refine (gap y c ac ?_ (member y c k)).elim
    change c < a₀+H at soon
    unfold a₀ at soon
    rify at soon start wide pos ⊢;linarith only [soon,start,wide,pos]
  have bm : b ≤ m := by
    by_contra! l
    exact gap y m (ac.trans (add_lt_add_left cm _)) l mem
  change m < c+H at mc
  have sc : s ≤ c := by
    rify at bm mc early ⊢;linarith only [bm,mc,early]
  have home : c < b+1200*M := by
    by_contra! l
    refine noRelapse dry here owner y c (by rw [mul_assoc]; exact l) cv ripe.2.2.2 ⟨ripe.1,ripe.2.1,?_⟩
    exact ripe.mature.age.trans (by omega)
  obtain ⟨k,on,rfl⟩ := spot mem
  have hold := ripe_back (g:=g) (fun q qc => dry q (qc.trans cv)) floor
    (by
      unfold reachSpan
      rw [mul_assoc]
      change c ≤ a+10000000*M
      rify at home start wide pos ⊢;linarith only [home,start,wide,pos]) on ripe
  have near {i : ℕ} (l : i < j.s.Q) : |pitch j o i-o| ≤ 4*((j.s.Q:ℤ)*j.s.B) := by
    have b0 : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
    have := mul_le_mul_of_nonneg_right (show (i:ℤ) ≤ j.s.Q by exact_mod_cast l.le) b0.le
    have pos' : 0 ≤ (i:ℤ)*j.s.B := by positivity
    change |o+(i:ℤ)*j.s.B-o| ≤ _
    rw [add_sub_cancel_left,abs_of_nonneg pos']
    linarith
  refine ⟨k,on,(tr.mono fun x q h => ⟨h.1,by obtain ⟨i,l,rfl⟩ := h.2; exact near l⟩).append (.stay sc fun q h => ⟨?_,near on⟩)⟩
  have last := tr.last.1
  refine ⟨⟨hold q (as.trans_le h.1) h.2,?_⟩,last.2⟩
  rw [←last.1.2]
  exact (j.keep_hue up h.2 (fun u _ uc => pitchGuard' dry on u (uc.trans cv))
    fun u l r => hold u (as.trans_le (h.1.trans l)) r).symm

#print axioms member_foot
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
