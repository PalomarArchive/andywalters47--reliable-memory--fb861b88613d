module

public import Passage22.Tick

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 6000

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v d : Time} {x y z o : ℤ} {n k l m : ℕ} {i q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)
variable {w : Time}

theorem lift_raise {q : Event} (paid : j.liftPrice t q k n) (limit : t ≤ b) :
    j.liftPrice b q k n := le_trans paid (add_le_add_left limit _)

theorem lift_block (now : j.liftOK o a ⟨x,v⟩ k)
    (lag : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (edge : DelayLink j.r j.h ⟨y,u⟩ ⟨x,v⟩ l k)
    (other : resident j.r j.h o ⟨y,u⟩)
    (kind : calm (headAt j.r j.h ⟨y,u⟩))
    (short : j.calls x v ≤ Seventeen.pause)
    (read : j.liftOK o a ⟨y,u⟩ l → j.liftPrice t ⟨y,u⟩ l 0) :
    j.liftPrice t ⟨x,v⟩ k (j.calls x v) := by
  have price := read ⟨other,kind,now.2.2.move lag (by
    rcases edge.2 with ⟨e,_⟩|⟨e,_⟩ <;> omega)⟩
  change j.calls x v ≤ 65 at short
  have cost := cutCalls_cap (headAt j.r j.h ⟨x,v⟩) short le_rfl
  apply j.lift_change price near
  rcases edge.2 with ⟨e,r⟩|⟨e,r⟩ <;> omega

theorem lift_birth (now : j.liftOK o a ⟨x,v⟩ k)
    (lag : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (sleep : (j.data x u).kind = .latent)
    (out : (headAt j.r j.h ⟨x,v⟩).kind ≠ .member)
    (read : ∀ y l, j.liftOK o a ⟨y,u⟩ l → j.liftPrice t ⟨y,u⟩ l 0) :
    j.liftPrice t ⟨x,v⟩ k (j.calls x v) := by
  have early := now.2.1.resolve_right out
  obtain ⟨_,y,r,loc,same,rad,_⟩ := j.arm_issuer act sleep now.1 out (early_of_calm early)
  have short : j.calls x v ≤ Seventeen.pause :=
    (first_phase act sleep now.1.1 now.1.2.1 out).1.le
  exact j.lift_block now lag near ⟨loc,.inl ⟨by unfold age; rw [same],rad⟩⟩ r
    (.inl (same.symm ▸ early)) short (read y k)

theorem lift_run (act : Control.Follows (j.inputAt x u) (j.data x v))
    (valid : eligible (headAt j.r j.h ⟨x,u⟩) (noSplitWait (Control.cells (j.inputAt x u))))
    (now : j.liftOK o a ⟨x,v⟩ k)
    (same : j.h x u = j.h x w) (wu : w ≤ u)
    (lag : u+j.s.low/4 ≤ v) (near : v ≤ w+j.s.high)
    (old : j.liftOK o a ⟨x,w⟩ k → j.liftPrice t ⟨x,w⟩ k (j.calls x w))
    (read : ∀ y l, j.liftOK o a ⟨y,u⟩ l → j.liftPrice t ⟨y,u⟩ l 0) :
    j.liftPrice t ⟨x,v⟩ k (j.calls x v) := by
  obtain ⟨was,dist,move⟩ := j.running_step k act valid now.1
  obtain ⟨hd,count,ag,rad⟩ := j.data_eq same k
  have diff : age j.r j.h ⟨x,v⟩ k ≤ age j.r j.h ⟨x,w⟩ k+1 := by
    rcases move with h|h|h <;> rw [←ag] <;> have := h.1 <;> omega
  have paid := old ⟨by simpa only [resident,hd] using was,by rw [←hd]; exact valid.2.2.2.2,
    now.2.2.move ((add_le_add_left wu _).trans lag) diff⟩
  rcases move with ⟨eq,less⟩|⟨eq,limit⟩|⟨eq,limit,y,res,edge⟩
  · have young : (headAt j.r j.h ⟨x,v⟩).age.val < j.s.U-1 := by
      unfold age at eq
      exact (Nat.add_right_cancel eq).trans_lt valid.2.2.2.1
    have := cutCalls_floor (headAt j.r j.h ⟨x,w⟩) (j.calls x w)
    apply j.lift_change paid near
    rw [cutCalls_young _ young]
    omega
  · have live : 1 ≤ j.calls x w := (march_range _).1
    change j.calls x v ≤ 132 at limit
    have := cutCalls_cap (headAt j.r j.h ⟨x,v⟩) limit (by decide)
    apply j.lift_change paid near
    omega
  apply j.lift_block now lag (near.trans (add_le_add_left wu _)) _ res (j.calm_link res valid.2.2.2 edge) limit (read _ k)
  unfold DelayLink at edge ⊢
  rw [eq,dist]
  exact edge

theorem lift_end (act : Control.Follows (j.inputAt x u) (j.data x v))
    (row : Nineteen.cohort j.r j.h o u) (safe : guard j.M j.h x u true)
    (free : (headAt j.r j.h ⟨x,u⟩).frozen.val = 0)
    (mem : (headAt j.r j.h ⟨x,u⟩).kind = .member)
    (top : (headAt j.r j.h ⟨x,u⟩).age.val = j.s.U-1)
    (nz : (headAt j.r j.h ⟨x,v⟩).age.val ≠ 0)
    (now : j.liftOK o a ⟨x,v⟩ k)
    (same : j.h x u = j.h x w) (wu : w ≤ u)
    (lag : u+j.s.low/4 ≤ v) (near : v ≤ w+j.s.high)
    (res : resident j.r j.h o ⟨x,w⟩)
    (old : j.liftOK o a ⟨x,w⟩ k → j.liftPrice t ⟨x,w⟩ k (j.calls x w))
    (read : ∀ y l, j.liftOK o a ⟨y,u⟩ l → j.liftPrice t ⟨y,u⟩ l 0) :
    j.liftPrice t ⟨x,v⟩ k (j.calls x v) := by
  obtain ⟨head,count,ag,rad⟩ := j.data_eq same k
  have good : resident j.r j.h o ⟨x,u⟩ := by simpa only [resident,head] using res
  obtain ⟨no,_,addr,time,clk⟩ := old_edge act mem nz now.1.1 free top
  have level : age j.r j.h ⟨x,v⟩ k = age j.r j.h ⟨x,u⟩ k :=
    congrArg (fun t : Age j.s => t.val+k*j.s.U) time.symm
  have dist : radius j.r j.h ⟨x,v⟩ = radius j.r j.h ⟨x,u⟩ :=
    congrArg (fun a : Address j.s => (a.val-center j.s).natAbs) addr.symm
  have ed : j.calls x v = marchLeft (Control.marchClock (j.inputAt x u)) :=
    congrArg marchLeft clk.symm
  rcases terminal_count act top mem free no now.1.1
      (fun out => j.cut_peer good mem top out safe row) with less|⟨short,b,adj,member,pair,stop⟩
  · have paid := old ⟨res,.inr (by rw [←head];exact mem),
      now.2.2.prev (wu.trans (le_self_add.trans lag)) (level.trans ag)⟩
    have dec : cutCalls (headAt j.r j.h ⟨x,v⟩) (j.calls x v)+1 ≤
        cutCalls (headAt j.r j.h ⟨x,w⟩) (j.calls x w) := by
      rw [ed,←count,←head]
      exact less
    apply j.lift_change paid near
    omega
  have seen : ((j.inputAt x u).side b).2 = j.data (Ten.shift x b j.M.B) u := (nearby adj).2
  have data : (Control.cells (j.inputAt x u)).side b = headAt j.r j.h ⟨Ten.shift x b j.M.B,u⟩ :=
    congrArg (fun z => z.repair.toCell) seen
  rw [data] at pair stop member
  have loc : Ten.shift x b j.M.B = x+sign b*j.s.B := by
    change Ten.shift x b j.s.B = _
    cases b <;> simp [Ten.shift,sign,sub_eq_add_neg]
  obtain ⟨other,block⟩ := cut_link (i:=⟨Ten.shift x b j.M.B,u⟩) (dir:=b) good top loc pair stop k
  apply j.lift_block now lag (near.trans (add_le_add_left wu _)) _ other (.inr member)
    (ed.le.trans short) (read _ k)
  unfold DelayLink at block ⊢
  rw [level,dist]
  exact block

end Stage
end
end Gacs.Paper.Frontier
