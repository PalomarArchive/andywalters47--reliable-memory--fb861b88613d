module

public import Gacs.Paper.Frontier.HueFoot
public import Gacs.Paper.Frontier.HueTouch
public import Quiet23.Survey

/-! §§14.13–16, 19.3, 21.12. From a member back to a full row of its body. The row stands at one of a fixed finite list of dates. A young body
gives the germ row from which it started, an old one the row of an earlier survey. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
open Stage Cradle.Splice Ridge
open FirstHue (byStart)

section row
variable {g : Goal} {j : MachineStage g} {o X x : ℤ} {b s t v : Time} {d : Bool}

/-- All places of the body of o are occupied at s. -/
def FullRow (j : MachineStage g) (o : ℤ) (s : Time) : Prop := ∀ k < j.s.Q, j.present (pitch j o k) s

/-- The fixed dates. -/
def rowDate (j : MachineStage g) (t : Time) (i : ℕ) : Time :=
  let M := (j.s.Q:Time)*j.s.high
  let c := t-13000000000*M
  if i < 32 then c+2402*M-900000000000*j.s.high+(i:Time)*(400000000000*j.s.high) else c+(i-32:ℕ)*(100*M)

/-- The young case. -/
theorem young_row (up : j.s.n ≠ 0) (init : j.startBirth) (dry : Dry (g:=g) j o v) (owner : LastOwner (g:=g) j o X b v)
    (here : belonging j.A o x v) (ink : j.hue (j.h x v) = d) (hi : v ≤ t+2*((j.s.Q:Time)*j.s.high))
    (young : t-13000000000*((j.s.Q:Time)*j.s.high)+1200*((j.s.Q:Time)*j.s.high) ≤ b) :
    ∃ i < 2^28, j.s.high ≤ rowDate j t i ∧ rowDate j t i+j.s.high ≤ v ∧ FullRow j o (rowDate j t i) ∧
      ∃ k < j.s.Q, Trace (Rope j d o) j.s.B x v (pitch j o k) (rowDate j t i) := by
  let H := j.s.high
  let M := (j.s.Q:Time)*H
  let c := t-13000000000*M
  have pos : 0 < H := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have wide : 1000*H ≤ M := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 1000 ≤ j.s.Q by have := reach_modulus j.s;omega)) zero_le
  obtain ⟨a,w,e,floor,_,wb,ab,vote⟩ := newPass init dry owner
  rw [mul_assoc] at wb ab
  change w+1033*M = b at wb
  change b = a+1200*M at ab
  change 2*H ≤ a at floor
  change c+1200*M ≤ b at young
  change v ≤ t+2*M at hi
  have ca : c ≤ a := by rw [ab] at young; exact le_of_add_le_add_right young
  have bv := owner.2.1
  have tc : t ≤ c+13000000000*M := tsub_le_iff_right.mp le_rfl
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) wide
  -- the first date beyond a+2H
  obtain ⟨m,lo,up'⟩ : ∃ m : ℕ, a+2*H ≤ c+(m:Time)*(100*M) ∧ c+(m:Time)*(100*M) ≤ a+2*H+100*M := by
    obtain ⟨y,ye⟩ := exists_add_of_le (ca.trans (le_self_add : a ≤ a+2*H))
    have P : 0 < 100*M := by positivity
    refine ⟨⌈y/(100*M)⌉₊,?_,?_⟩
    · rw [ye]
      refine add_le_add_right ?_ _
      have := Nat.le_ceil (y/(100*M))
      rwa [div_le_iff₀ P] at this
    rw [ye,add_assoc]
    refine add_le_add_right ?_ _
    have := (Nat.ceil_lt_add_one (zero_le : 0 ≤ y/(100*M))).le
    calc
      _ ≤ (y/(100*M)+1)*(100*M) := mul_le_mul_of_nonneg_right this zero_le
      _ = _ := by rw [add_mul,div_mul_cancel₀ _ P.ne',one_mul]
  have few : m < 130000100 := by
    by_contra! big
    have big' : (130000100:Time) ≤ m := by exact_mod_cast big
    have := mul_le_mul_of_nonneg_right big' (zero_le : 0 ≤ 100*M)
    rify at this lo up' tc hi bv ab wide pos M0 ⊢
    nlinarith only [this,lo,up',tc,hi,bv,ab,wide,pos,M0]
  have eq : rowDate j t (m+32) = c+(m:Time)*(100*M) := by
    unfold rowDate
    simp only [show ¬m+32 < 32 by omega,ite_false,Nat.add_sub_cancel]
    rfl
  refine ⟨m+32,by omega,?_⟩
  rw [eq]
  generalize c+(m:Time)*(100*M) = s at lo up' ⊢
  have as : a+H < s := lt_of_lt_of_le (by rify at pos ⊢; linarith only [pos]) lo
  have sw : s ≤ w := by
    rify at wb ab up' wide pos ⊢; linarith only [wb,ab,up',wide,pos]
  have sb : s+H ≤ b := by
    rify at wb sw wide pos ⊢; linarith only [wb,sw,wide,pos]
  refine ⟨?_,sb.trans bv,fun k on => ?_,member_foot up dry owner here ink floor ab as sb⟩
  · change H ≤ s
    exact (le_add_self : H ≤ a+H).trans as.le
  have := ((vote k on).1.1 s as sw).1
  exact ((Assembly.receiver.design g).present _ _).mpr this.live.1

/-- The old case. -/
theorem old_row (huge : 2^60 ≤ j.s.Q) (up : j.s.n ≠ 0) (init : j.startBirth) (dry : Dry (g:=g) j o v) (clean : Glass.Quiet23.rim j o 0 v)
    (owner : LastOwner (g:=g) j o X b v) (here : belonging j.A o x v) (ink : j.hue (j.h x v) = d)
    (lo : t ≤ v+6000*((j.s.Q:Time)*j.s.high))
    (old : b < t-13000000000*((j.s.Q:Time)*j.s.high)+1200*((j.s.Q:Time)*j.s.high)) :
    ∃ i < 2^28, j.s.high ≤ rowDate j t i ∧ rowDate j t i+j.s.high ≤ v ∧ FullRow j o (rowDate j t i) ∧
      ∃ k < j.s.Q, Trace (Rope j d o) j.s.B x v (pitch j o k) (rowDate j t i) := by
  let H := j.s.high
  let M := (j.s.Q:Time)*H
  let c := t-13000000000*M
  have pos : 0 < H := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have wide : 1000000000000000000*H ≤ M := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 1000000000000000000 ≤ j.s.Q by omega)) zero_le
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) wide
  obtain ⟨a,w,e,_,_,_,ab,_⟩ := newPass init dry owner
  rw [mul_assoc] at ab
  change b = a+1200*M at ab
  change b < c+1200*M at old
  change t ≤ v+6000*M at lo
  have c0 : 0 < c := by
    rify at ab old ⊢; linarith only [ab,old,NNReal.coe_nonneg a]
  have tc : c+13000000000*M = t := tsub_add_cancel_of_le (tsub_pos_iff_lt.mp c0).le
  have late : c+12999994000*M ≤ v := by
    rify at tc lo ⊢; linarith only [tc,lo]
  obtain ⟨h,⟨rh,hr⟩,_,row⟩ := Glass.Quiet23.slot init clean here owner (r:=c+2402*M)
    (by change 0+10*H+1202*M ≤ c+2402*M; rify at wide pos ⊢; linarith only [wide,pos,NNReal.coe_nonneg c])
    (by change b+1202*M ≤ c+2402*M; rify at old ⊢; linarith only [old])
    (by change c+2402*M+11000000000*M ≤ v; rify at late M0 ⊢; linarith only [late,M0])
  change h ≤ c+2402*M+12000000000000*H at hr
  change ∀ u ∈ Set.Icc (h-900000000000*H) h, cohort j.r j.h o u at row
  let P := 400000000000*H
  have P0 : 0 < P := by unfold P; positivity
  have sub : 900000000000*H ≤ c+2402*M := by
    rify at wide pos ⊢; linarith only [wide,pos,NNReal.coe_nonneg c]
  let f := c+2402*M-900000000000*H
  have ff : f+900000000000*H = c+2402*M := tsub_add_cancel_of_le sub
  let k := h-900000000000*H
  have kk : k+900000000000*H = h := tsub_add_cancel_of_le (sub.trans rh)
  obtain ⟨y,ye⟩ := exists_add_of_le (show f ≤ k from tsub_le_tsub_right rh _)
  let i := ⌈y/P⌉₊
  have low : k ≤ f+(i:Time)*P := by
    rw [ye]
    refine add_le_add_right ?_ _
    have := Nat.le_ceil (y/P)
    rwa [div_le_iff₀ P0] at this
  have high : f+(i:Time)*P ≤ k+P := by
    rw [ye,add_assoc]
    refine add_le_add_right ?_ _
    have := (Nat.ceil_lt_add_one (zero_le : 0 ≤ y/P)).le
    calc
      _ ≤ (y/P+1)*P := mul_le_mul_of_nonneg_right this zero_le
      _ = _ := by rw [add_mul,div_mul_cancel₀ _ P0.ne',one_mul]
  have few : i < 32 := by
    refine Nat.lt_succ_of_le (Nat.ceil_le.mpr ?_)
    rw [div_le_iff₀ P0]
    unfold P
    push_cast
    rify at ye ff kk hr pos ⊢
    linarith only [ye,ff,kk,hr,pos]
  have eq : rowDate j t i = f+(i:Time)*P := by
    unfold rowDate
    simp only [few,ite_true]
    rfl
  refine ⟨i,by omega,?_⟩
  rw [eq]
  generalize f+(i:Time)*P = s at low high ⊢
  unfold P at high
  have hv : h ≤ v := by
    rify at hr wide late M0 ⊢; linarith only [hr,wide,late,M0]
  have s2 : s+2*H ≤ h := by
    rify at high kk pos ⊢; linarith only [high,kk,pos]
  have sb : b+1200*M ≤ s := by
    rify at low kk rh old wide pos ⊢; linarith only [low,kk,rh,old,wide,pos]
  have hs : H ≤ s := by
    rify at sb wide pos ⊢; linarith only [sb,wide,pos,NNReal.coe_nonneg b]
  have there (u : Time) (su : s ≤ u) (us : u ≤ s+2*H) (n : ℕ) (on : n < j.s.Q) : j.present (pitch j o n) u :=
    ((row u ⟨low.trans su,us.trans s2⟩).2 n on).1
  have sH : s+H ≤ v := (by rify at pos ⊢; linarith only [pos] : s+H ≤ s+2*H).trans (s2.trans hv)
  refine ⟨hs,sH,fun n on => there s le_rfl le_self_add n on,?_⟩
  have member (y : ℤ) (q : Time) (h : Kept j True o y q) : belonging j.A o y q := ⟨h.1.2,h.2 trivial⟩
  have now : Kept j True o x v := by
    refine ⟨⟨?_,here.1⟩,fun _ => here.2⟩
    rw [show (j.data x v).kind = .member from here.2]
    exact ⟨by simp [Kind.live],by decide⟩
  obtain ⟨y,c',ac,cv,tr,fin⟩ := own_trace (a:=s+H) (S:={y | ∃ k < j.s.Q, y = pitch j o k}) (V:=v) up
    (by change H < s+H; exact lt_add_of_pos_left _ (pos.trans_le hs))
    (by rintro _ ⟨k,on,rfl⟩ q qv; exact pitchGuard' dry on q qv)
    (fun y q _ _ h => spot (member y q h)) le_rfl sH now ink
  change s+H < c'+H at ac
  have sc : s < c' := lt_of_add_lt_add_right ac
  rcases fin with ⟨soon,kept⟩|⟨ripe,_⟩
  swap
  · refine (noRelapse dry here owner y c' (by rw [mul_assoc]; exact sb.trans sc.le) cv ripe.2.2.2 ⟨ripe.1,ripe.2.1,?_⟩).elim
    exact ripe.mature.age.trans (by omega)
  change c' < s+H+H at soon
  obtain ⟨k,on,rfl⟩ := spot (member y c' kept)
  have near {i : ℕ} (l : i < j.s.Q) : |pitch j o i-o| ≤ 4*((j.s.Q:ℤ)*j.s.B) := by
    have b0 : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
    have := mul_le_mul_of_nonneg_right (show (i:ℤ) ≤ j.s.Q by exact_mod_cast l.le) b0.le
    have pos' : 0 ≤ (i:ℤ)*j.s.B := by positivity
    change |o+(i:ℤ)*j.s.B-o| ≤ _
    rw [add_sub_cancel_left,abs_of_nonneg pos']
    linarith
  have hold (q : Time) (h : q ∈ Set.Icc s c') : j.present (pitch j o k) q :=
    there q h.1 (h.2.trans (soon.le.trans (by rw [add_assoc,←two_mul]))) k on
  refine ⟨k,on,(tr.mono fun x q h => ⟨h.1,by obtain ⟨i,l,rfl⟩ := h.2; exact near l⟩).append (.stay sc.le fun q h => ⟨?_,near on⟩)⟩
  have last := tr.last.1
  refine ⟨⟨hold q h,?_⟩,last.2⟩
  rw [←last.1.2]
  exact (j.keep_hue up h.2 (fun u _ uc => pitchGuard' dry on u (uc.trans cv))
    fun u l r => hold u ⟨h.1.trans l,r⟩).symm

/-- Every member has a trace to a full row of its body at one of the dates. -/
theorem to_row (huge : 2^60 ≤ j.s.Q) (up : j.s.n ≠ 0) (init : j.startBirth) (dry : Dry (g:=g) j o v) (clean : Glass.Quiet23.rim j o 0 v)
    (here : belonging j.A o x v) (ink : j.hue (j.h x v) = d)
    (lo : t ≤ v+6000*((j.s.Q:Time)*j.s.high)) (hi : v ≤ t+2*((j.s.Q:Time)*j.s.high)) :
    ∃ i < 2^28, j.s.high ≤ rowDate j t i ∧ rowDate j t i+j.s.high ≤ v ∧ FullRow j o (rowDate j t i) ∧
      ∃ k < j.s.Q, Trace (Rope j d o) j.s.B x v (pitch j o k) (rowDate j t i) := by
  obtain ⟨X,b,owner⟩ := latest here
  rcases le_or_gt (t-13000000000*((j.s.Q:Time)*j.s.high)+1200*((j.s.Q:Time)*j.s.high)) b with y|y
  · exact young_row up init dry owner here ink hi y
  exact old_row huge up init dry clean owner here ink lo y

end row

#print axioms to_row
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
