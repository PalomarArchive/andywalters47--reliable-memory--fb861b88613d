module

public import Soundings23.Double
public import Dry21.Reset
public import Break22.Window
public import Gacs.Paper.Frontier.ReceiptCrossStamp
public import Survey23.Result
public import Gacs.Paper.Frontier.ReceiptWindowGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Sender
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.QuietFlag FlagOwner
open WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o X x : ℤ} {d b T t : Time}

/-- The actual guarded read excludes a young owner without a growth flag. -/
theorem ageOwner (dry : j.clearBand o d T)
    (room : d+10*j.s.high+12000000000*halfRead j.s ≤ T)
    (owner : LastOwner (g:=g) j o X b T) (here : belonging j.A o x T)
    (gate : Uniform.Live.safe j.s (some (j.data x T).core.val.age.val) = true) :
    b+12000000000*halfRead j.s < T := by
  by_contra! stay
  have warm := le_of_add_le_add_right (room.trans stay)
  let N := 100000000000*j.s.Q
  have hi : 100000000001 ≤ j.s.plan.R :=
    (by decide : 100000000001 ≤ Lift21.wideEnough).trans (Assembly.receiver.room g)
  have p : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
  have h := Nat.mul_le_mul_right j.s.Q (hi.trans (Nat.le_mul_of_pos_right _ p))
  have k : 0 < j.s.plan.K := by exact j.s.plan.positive
  have r := Nat.mul_le_mul_right (j.s.next.P*j.s.Q) (Nat.le_mul_of_pos_left j.s.plan.R k)
  have q := (stages j.s).1
  have left : N < j.s.process := by unfold N Level.process Level.compute;rw [←mul_assoc,←mul_assoc] at r;omega
  have right : j.s.process+N < j.s.U := by unfold N Level.U Level.stop Level.growing;omega
  have cost : T < b+N*(j.s.low/4) := by
    apply lt_of_le_of_lt stay
    apply add_lt_add_right
    have rat := (limits j.s).2.2.2.2
    have l := (limits j.s).2.2.1
    have size : (0:Time) < j.s.Q := by exact_mod_cast (show 0 < j.s.Q by omega)
    unfold halfRead N
    rw [Nat.cast_mul,Nat.cast_ofNat]
    rify at rat l size ⊢
    nlinarith
  have test := episode dry owner.1 warm left right N le_rfl T x le_rfl
    (owner.2.1.trans le_self_add) cost here
  have wide : 100000000000 ≤ j.s.plan.K :=
    (by decide : 100000000000 ≤ 2^46).trans (Ribbon.receiver305 g).cost.ge
  have cover : N ≤ Uniform.Live.margin j.s := Nat.mul_le_mul_right _ wide
  simp only [Uniform.Live.safe,decide_eq_true_eq] at gate
  have cut := test.1
  unfold Stage.QuietFlag.close at cut
  rcases cut with small|near
  · exact gate.1.not_ge (small.trans cover)
  · exact right.not_ge (near.trans ((Nat.add_le_add_left cover _).trans
      (gate.2.trans (Nat.le_add_right _ _))))

open Stage.SingleFlag
open Control in
theorem anyFlag {s : Level} : Stage.SingleFlag.safeValue (s:=s) (fun _ => True) := by
  intro i z k f m _ _ active sides _
  have live : z.kind.live := by rw [m];trivial
  have vac : i.center.2.kind ≠ .vac := fun c => f.vacant c live
  by_cases latent : i.center.2.kind = .latent
  · obtain ⟨d,c,y,request,_,anim,addr,_,out⟩ := f.nongerm latent live (by simp [m])
    have val : z.kind = c := congrArg (fun x : Cell s => x.kind) out
    rw [m] at val
    subst c
    have mem := (memberCall _ _ request).1
    have same : z.core.val.addr = y := congrArg (fun c : Cell s => c.addr) out
    rw [←same] at addr
    have paid := sides d (animate_iff _ _ |>.mp anim).2.2 mem addr
    have sameAge : z.core.val.age = (i.side d).2.core.val.age :=
      by have hEq := congrArg (fun c : Cell s => c.age) out; exact hEq
    rw [sameAge]
    exact ⟨by have ha := paid.1;unfold SingleFlag.close at *;omega,trivial⟩
  have old : i.center.2.kind.live := ⟨vac,latent⟩
  have head := f.head live.1
  rcases (f.survivor old live).2 with ⟨_,go⟩ | ⟨_,_,cut⟩
  · rw [go] at head
    have mem := (congrArg Head.kind head).symm.trans m
    have pos := (congrArg Head.addr head).symm
    have drift : z.core.val.age = ageOut i := congrArg Head.age head
    rw [drift]
    exact ⟨SingleFlag.age (active mem pos).1,trivial⟩
  rw [cut] at head
  have zero : z.core.val.age.val = 0 := congrArg (fun y => y.age.val) head
  exact ⟨Or.inl (zero.trans_le (Nat.zero_le _)),trivial⟩

variable {a v : Time} {k : ℕ} {s : Level}
theorem edgeFour {c : ℕ → Cell s} (row : Thirteen.full c)
    (on : k < s.Q) (late : s.U ≤ (c k).age.val + 4*s.Q) (i : ℕ) (fi : i < s.Q) :
    Stage.edgeAge (6*s.Q) (c i).age := by
  have left (d n : ℕ) (fd : d < s.Q) (h : Stage.edgeAge n (c d).age) :
      Stage.edgeAge (n+d) (c 0).age := by
    induction d generalizing n with
    | zero => exact h
    | succ d ih =>
      rw [show n+d.succ = (n+1)+d by omega]
      exact ih (n+1) (by omega) (edge_next (Thirteen.swap _ _ _ (row.1.2 _ fd)) h)
  have right : Stage.edgeAge (4*s.Q+k+i) (c i).age := by
    induction i with
    | zero => exact left k _ on (.inr late)
    | succ i ih => exact edge_next (row.1.2 _ fi) (ih (by omega))
  unfold Stage.edgeAge at *
  omega


theorem reverse_two (r : MemberRun j.A x a v)
    (length : v ≤ a+2*j.s.high)
    (late : Stage.edgeAge (6*j.s.Q) (j.A.F (j.h x v)).age) :
    SingleFlag.close (j.A.F (j.h x a)).age (8*j.s.Q) := by
  obtain ⟨l⟩ := PairGrid.build j.ground.regular.finite x x r.first
  have cap := j.grid_span (n:=2) r l (by simpa using length)
  let A (i : ℕ) := (j.A.F (j.h x (l.date i))).age
  have back (i : ℕ) (lt : i ≤ l.n) : Stage.edgeAge (6*j.s.Q+(l.n-i)) (A i) := by
    induction lt using Nat.decreasingInduction with
    | self => simpa only [A,l.last,Nat.sub_self,Nat.add_zero] using late
    | of_succ i lt ih =>
      rw [show 6*j.s.Q+(l.n-i) = 6*j.s.Q+(l.n-(i+1))+1 by omega]
      exact stays_edge ih (reverse_amount (j.pin_step r l lt))
  have h := back 0 (Nat.zero_le _)
  simp only [A,l.first] at h
  have q := (stages j.s).1
  unfold Stage.edgeAge at h
  unfold SingleFlag.close
  omega

theorem below (dry : j.clearBand o d T)
    (owner : LastOwner (g:=g) j o X b T) (here : belonging j.A o x T)
    (gate : Uniform.Live.safe j.s (some (j.data x T).core.val.age.val) = true)
    (start : d+10*j.s.high+1203*halfRead j.s ≤ v) (early : b+1203*halfRead j.s ≤ v)
    (stop : v ≤ T) (cost : T ≤ v+11000000002*halfRead j.s)
    (rows : ∀ u, v ≤ u+2*j.s.high → u ≤ v → cohort j.r j.h o u) (on : k < j.s.Q) :
    (stateRow j.r j.h o v k).age.val+4*j.s.Q < j.s.U := by
  by_contra! late
  have H := Span.wide j
  have hi := Damage.positive j.s
  have spread := edgeFour (rows v le_self_add le_rfl).1 on late
  have seed (u : Time) (y : ℤ) (lo : v ≤ u+2*j.s.high) (up : u ≤ v)
      (live : belonging j.A o y u) :
      SingleFlag.close (j.data y u).core.val.age (8*j.s.Q) ∧ True := by
    obtain ⟨i,fi,rfl⟩ := Doom.aligned (j:=j) live
    have safe := Break.pitch_guard dry (a:=u) (by
      rify at H hi start lo ⊢;linarith only [H,hi,start,lo]) stop
    have run : MemberRun j.A (Nineteen.place j.s o i) u v :=
      ⟨j.ground,up,fun w date =>
        ((rows w (lo.trans (add_le_add_left date.1 _)) date.2).2 i fi).2,safe _ fi⟩
    exact ⟨reverse_two run lo (spread i fi),trivial⟩
  let N := 100000000000*j.s.Q
  obtain ⟨l,r⟩ := Thrust.readRoom j
  have left : 8*j.s.Q+N < j.s.process := by unfold N;omega
  have right : j.s.process+8*j.s.Q+N < j.s.U := by unfold N;omega
  have time : T < v+N*(j.s.low/4) := by
    apply lt_of_le_of_lt cost
    apply add_lt_add_right
    have rat := (limits j.s).2.2.2.2
    have pos := (limits j.s).2.2.1
    have size : (0:Time) < j.s.Q := by exact_mod_cast (show 0 < j.s.Q by have := (stages j.s).1;omega)
    unfold halfRead N
    rw [Nat.cast_mul,Nat.cast_ofNat]
    rify at rat pos size ⊢
    nlinarith
  obtain ⟨close,_⟩ := Wings.crossEnd (fun _ => True) anyFlag (by
    intro u lo up y base old
    apply Home.noLate here owner dry (by omega) _ _ up up base old
    · rify at early lo H hi ⊢;linarith only [early,lo,H,hi]
    · rify at start lo H hi ⊢;linarith only [start,lo,H,hi])
    dry (le_self_add.trans start) left right seed _ le_rfl T x le_rfl (stop.trans le_self_add) time here
  have wide : 100000000008 ≤ j.s.plan.K :=
    (by decide : 100000000008 ≤ 2^46).trans (Ribbon.receiver305 g).cost.ge
  have cover : 8*j.s.Q+N ≤ Uniform.Live.margin j.s := by
    unfold N Uniform.Live.margin
    exact le_trans (by omega : 8*j.s.Q+100000000000*j.s.Q ≤ 100000000008*j.s.Q)
      (Nat.mul_le_mul_right _ wide)
  simp only [Uniform.Live.safe,decide_eq_true_eq] at gate
  unfold SingleFlag.close at close
  rcases close with small|near
  · exact gate.1.not_ge (small.trans cover)
  · exact right.not_ge (near.trans ((Nat.add_le_add_left cover _).trans
      (gate.2.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))))

/-- One late eligible observation pays for a complete sender strip
through the shared read, without assuming persistence or uniform flags. -/
theorem senderStrip {e : j.Task} (init : j.startBirth) (soon : MailTime.soon g j e t)
    (dry : j.clearBand o d T) (here : belonging j.A o x T)
    (gate : Uniform.Live.safe j.s (some (j.data x T).core.val.age.val) = true)
    (room : d+10*j.s.high+12000000000*halfRead j.s ≤ T)
    (lag : t+11000000000*halfRead j.s = T) :
    ∃ a, e.u < t ∧ a+2820*j.s.high ≤ t ∧ j.BodyStrip o a T (j.s.Q/2) := by
  obtain ⟨X,b,owner⟩ := latest (g:=g) (j:=j) here
  have old := ageOwner dry room owner here gate
  have H := Span.wide j
  have hi := Damage.positive j.s
  have q := (stages j.s).1
  obtain ⟨r,hr⟩ := exists_add_of_le (show halfRead j.s ≤ t by
    rify at hi H lag room ⊢;linarith only [hi,H,lag,room,NNReal.coe_nonneg d])
  obtain ⟨h,⟨rh,hrb⟩,_,held⟩ := Home.slot init dry here owner (r:=r)
    (by rify at hi H lag room hr ⊢;linarith only [hi,H,lag,room,hr])
    (by rify at hi H old lag hr ⊢;linarith only [hi,H,old,lag,hr])
    (by rify at hi H lag hr ⊢;linarith only [hi,H,lag,hr])
  obtain ⟨a,ha⟩ := exists_add_of_le (show 2*j.s.high ≤ h by
    rify at hi H lag room hr rh ⊢;linarith only [hi,H,lag,room,hr,rh,NNReal.coe_nonneg d])
  rw [add_comm] at ha
  have buffer : a+2820*j.s.high ≤ t := by
    rify at hi H hrb hr ha ⊢;linarith only [hi,H,hr,ha,hrb]
  have start : d+10*j.s.high+1203*halfRead j.s ≤ a := by
    rify at hi H room hr lag rh ha ⊢;linarith only [hi,H,hr,lag,room,rh,ha]
  have early : b+1203*halfRead j.s ≤ a := by
    rify at hi H old hr lag rh ha ⊢;linarith only [hi,H,hr,lag,old,rh,ha]
  have cost : T ≤ a+11000000002*halfRead j.s := by
    rify at hi H hr lag rh ha ⊢;linarith only [hi,H,hr,lag,rh,ha]
  have aT : a ≤ T := le_self_add.trans (buffer.trans (le_self_add.trans lag.le))
  have pre (u : Time) (lo : a ≤ u+2*j.s.high) (up : u ≤ h) : cohort j.r j.h o u := by
    refine held u ⟨tsub_le_iff_right.mpr ?_,up⟩
    rify at hi ha lo ⊢;linarith only [hi,ha,lo]
  have young (v : Time) (av : a ≤ v) (vT : v ≤ T) (vh : v ≤ h) :
      ∀ i < j.s.Q, (stateRow j.r j.h o v i).age.val+4*j.s.Q < j.s.U :=
    fun _ l => below dry owner here gate (start.trans av) (early.trans av) vT
      (cost.trans (add_le_add_left av _)) (fun u x y => pre u (av.trans x) (y.trans vh)) l
  have warm : j.warmRow o a T := by
    intro v av vh
    change v < a+2*j.s.high at vh
    have up := vh.le.trans ha.ge
    apply no_straddle j (pre v (av.1.trans le_self_add) up)
    intro i on
    have lo := young v av.1 av.2 up i on
    omega
  have fund := Stage.paid (Assembly.receiver.room g) j
  have safe : j.pitchGuard o a T := Break.pitch_guard dry (le_self_add.trans start) le_rfl
  have inside : 0 < j.s.Q/2 ∧ j.s.Q/2+1 < j.s.Q := by omega
  refine ⟨a,soon.1,buffer,fund,inside,?_,safe,warm,?_⟩
  · intro z l v u w
    exact dry z l v ((le_self_add.trans (le_self_add.trans start)).trans_lt u) w
  intro v av
  let P := fun c => (j.r.state c).age.val+j.s.Q < j.s.U
  let y := Nineteen.place j.s o (j.s.Q/2)
  have first : P (j.h y a) := by
    change (stateRow j.r j.h o a (j.s.Q/2)).age.val+j.s.Q < j.s.U
    have young₀ := young a le_rfl aT (le_self_add.trans ha.ge) _ (by omega : j.s.Q/2 < j.s.Q)
    omega
  change P (j.h y v)
  by_contra bad
  obtain ⟨m,am,mv,_,exit,prior⟩ := Seventeen.firstExit (P:=P) j.ground.regular.right
    j.ground.regular.finite av.1 first bad
  have mT := mv.trans av.2.le
  have all : ∀ u ∈ Set.Icc a m, members j.r j.h o u := fun _ date =>
    j.whole_until fund inside (fun _ uv => warm _ ⟨uv.1,uv.2.trans mT⟩)
      (fun i l v w => safe i l v ⟨w.1,w.2.trans mT⟩)
      (fun w z => prior w z.1 z.2) date
  have held₂ (u : Time) (lo : m ≤ u+2*j.s.high) (up : u ≤ m) : cohort j.r j.h o u := by
    rcases le_total u a with ua|au
    · exact pre u (am.le.trans lo) (ua.trans (le_self_add.trans ha.ge))
    have row := all u ⟨au,up⟩
    exact ⟨row.1,row.2.2⟩
  have young₁ := below dry owner here gate (start.trans am.le) (early.trans am.le)
    mT (cost.trans (add_le_add_left am.le _)) held₂ (k:=j.s.Q/2) (by omega)
  apply exit
  change (stateRow j.r j.h o m (j.s.Q/2)).age.val+j.s.Q < j.s.U
  omega


end
end Gacs.Paper.Frontier.Cradle.Glass.Sender
