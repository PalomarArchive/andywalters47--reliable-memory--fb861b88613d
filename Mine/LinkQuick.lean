module

public import Mine.LinkRay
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

/-! §17.2. A column that lost its member does not soon show a cell near its turn, nor a member. A retired
cell waits 132 calls before it can be made a member, and a new germ or extension copies an age that is
not past the last expansion date. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fifteen Nineteen Twenty Seventeen
open LipCount
open Fourteen hiding potential height
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s} {n : ℕ}

/-- What an occupied column can hold n calls after it lost its member. -/
def Since (n : ℕ) (z : Control.D s) : Prop :=
  (z.kind = .latent ∧ 132 ≤ z.passive.val+n) ∨
  (z.kind.live ∧ z.kind ≠ .member ∧ z.repair.age.val ≤ s.stop+n) ∨ (z.kind = .member ∧ 132 ≤ n)

theorem since_step (step : Control.Follows i z) (old : Since n i.center.2) (out : z.kind ≠ .vac)
    (donor : ∀ r, i.adjacent r = true → (i.side r).2.kind = .germ →
      (i.side r).2.repair.wish (!r) = .germ → (i.side r).2.repair.age.val ≤ s.stop) :
    Since (n+1) z := by
  have big : 210 ≤ s.Q ∧ s.U = s.stop+4*s.Q := ⟨(stages s).1,rfl⟩
  have st := stages s
  rcases old with ⟨k,w⟩|⟨live,other,age⟩|⟨m,w⟩
  · have wake := Control.change_latent i step.clean k
    have kz := step.kind
    have head := step.head out
    have pz : z.passive = (Control.change i).passive := by
      obtain ⟨x,rfl⟩ := step.on out
      rw [Control.put_passive]; rfl
    generalize Control.change i = e at wake kz head pz
    cases wake with
    | start =>
      have kz : z.kind = .germ := kz
      have a : z.repair.age.val = 0 := by
        have h := congrArg Head.age head; exact congrArg Fin.val h
      refine .inr (.inl ⟨by rw [kz]; decide,by rw [kz]; decide,?_⟩)
      rw [a]; exact Nat.zero_le _
    | hold c e =>
      refine .inl ⟨kz.trans k,?_⟩
      have pz : z.passive = c := pz
      rw [pz]
      have full : (loaded p₁).val = 132 := rfl
      rcases e with rfl|rfl
      · omega
      simp only [waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq]
      split_ifs <;> simp only [full] <;> omega
    | gone => exact (out kz).elim
    | member _ _ _ one => exact .inr (.inr ⟨kz,by omega⟩)
    | expand v k₁ _ _ right adj _ c =>
      have kz : z.kind = k₁ := kz
      have a : z.repair.age = ((Control.cells i).side v).age := by
        have h := congrArg Head.age head; exact h
      have bound : ((Control.cells i).side v).age.val ≤ s.stop := by
        rcases right with ⟨_,g,wish,_⟩|⟨g,_,due⟩
        · exact donor v adj g wish
        have time := due.1.2.1
        cases g
        · have h : ((Control.front i).side v).age.val ≤ s.compute := time.2
          change ((Control.front i).side v).age.val ≤ _
          omega
        have h : ((Control.front i).side v).age.val ≤ Gap15.stopAt s := time.2.1
        exact h.trans (Gap15.stop_le s)
      refine .inr (.inl ⟨kz ▸ c.1,?_,?_⟩)
      · rw [kz]
        rcases right with ⟨g,_⟩|⟨g,h,_⟩
        · rw [g]; decide
        rw [h]; cases g <;> exact fun q => Kind.noConfusion q
      rw [a]; omega
  · by_cases now : z.kind.live
    · cases aged step live other now with
      | keep k _ a => exact .inr (.inl ⟨now,k ▸ other,by
          have : z.repair.age.val = (Control.cells i).center.age.val := congrArg Fin.val a
          change (Control.cells i).center.age.val ≤ _ at age
          omega⟩)
      | grow k _ _ a => exact .inr (.inl ⟨now,k ▸ other,by
          change (Control.cells i).center.age.val ≤ _ at age
          omega⟩)
      | turn k _ a _ => exact .inr (.inr ⟨k,by
          change (Control.cells i).center.age.val ≤ _ at age
          omega⟩)
    have k : z.kind = .latent := by
      by_contra no
      exact now ⟨out,no⟩
    refine .inl ⟨k,?_⟩
    rw [step.retired live k]
    change 132 ≤ 132+_
    omega
  rcases after_member step m with k|⟨k,a⟩
  · exact .inr (.inr ⟨k,by omega⟩)
  exact .inl ⟨k,by omega⟩

theorem turn_room (s : Level) : s.stop+750 ≤ s.U-1 := by
  have big : 210 ≤ s.Q ∧ s.U = s.stop+4*s.Q := ⟨(stages s).1,rfl⟩
  omega

variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {E α β t : Time}

/-- A germ that offers to grow is not past the last expansion date. -/
theorem donor_young (warm : j.M.P.upper ≤ E) (room : E+j.M.P.upper ≤ t)
    (tests : ∀ w ∈ Set.Icc E t, guard j.M j.h x w true) (g : (j.data x t).kind = .germ) {r : Bool}
    (wish : (j.data x t).repair.wish r = .germ) : (j.data x t).repair.age.val ≤ j.s.stop := by
  obtain ⟨v,b,q,_⟩ := link_seen warm room tests (by rw [g]; decide)
  have eq : j.data x t = j.data x b := by unfold data; rw [q.same]
  rw [eq] at g wish ⊢
  have w := q.call.act.germWants g r wish
  have kv : (j.inputAt x v).center.2.kind = .germ := w.1
  have young : (Control.cells (j.inputAt x v)).center.age.val < Gap15.stopAt j.s := w.2.2.2.1
  have top := Gap15.stop_le j.s
  cases aged q.call.act (by rw [kv]; decide) (by rw [kv]; decide) (by rw [g]; decide) with
  | keep _ _ a => rw [a]; omega
  | grow _ _ _ a => omega
  | turn k => rw [g] at k; cases k

/-- From a date with a member on: it stayed, or the site is empty, or some n calls have been paid since. -/
theorem since_loss (warm : j.M.P.upper ≤ E) (room : E+j.M.P.upper ≤ α)
    (tests : ∀ w ∈ Set.Icc E β, guard j.M j.h x w true)
    (sides : ∀ r, ∀ w ∈ Set.Icc E β, guard j.M j.h (Gap15.near j.A x r) w true)
    (first : (j.data x α).kind = .member) (l : α ≤ t) (r : t ≤ β) :
    (∀ w ∈ Set.Icc α t, (j.data x w).kind = .member) ∨ (j.data x t).kind = .vac ∨
      ∃ n : ℕ, α+(n:Time)*j.M.P.lower ≤ t ∧ Since n (j.data x t) := by
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  have pos : 0 < j.M.P.upper := j.M.P.pos.trans_le j.M.P.ordered
  have Eα : E < α := (lt_add_of_pos_right _ pos).trans_le room
  let Good := fun t : Time => (∀ w ∈ Set.Icc α t, (j.data x w).kind = .member) ∨ (j.data x t).kind = .vac ∨
      ∃ n : ℕ, α+(n:Time)*j.M.P.lower ≤ t ∧ Since n (j.data x t)
  change Good t
  let Bad := {b | α < b ∧ b ≤ β ∧ switch j.h x b ∧ ¬Good b}
  have F : Bad.Finite := (reg.finite x β).subset fun _ k => ⟨k.2.1,k.2.2.1⟩
  have reduce (v : Time) (av : α ≤ v) (vt : v ≤ β) (fail : ¬Good v) : ∃ w ∈ Bad, w ≤ v := by
    obtain ⟨w,wv,k,e,hi⟩ := latest reg.right reg.finite x v
    have flat (u : Time) (wu : w ≤ u) (uv : u ≤ v) : j.h x u = j.h x v := by
      by_contra g
      obtain ⟨z,uz,zv,sz⟩ := change_between reg.right uv (Ne.symm g)
      exact (wu.trans_lt uz).not_ge (hi z zv sz)
    have eq (u : Time) (wu : w ≤ u) (uv : u ≤ v) : j.data x u = j.data x v := by
      unfold data; rw [flat u wu uv]
    by_cases h : α < w
    · refine ⟨w,⟨h,wv.trans vt,k,?_⟩,wv⟩
      rintro (q|q|⟨n,c,q⟩)
      · refine fail (.inl fun u hu => ?_)
        rcases le_or_gt u w with g|g
        · exact q u ⟨hu.1,g⟩
        rw [eq u g.le hu.2,←eq w le_rfl wv]; exact q w ⟨h.le,le_rfl⟩
      · exact fail (.inr (.inl (eq w le_rfl wv ▸ q)))
      exact fail (.inr (.inr ⟨n,c.trans wv,eq w le_rfl wv ▸ q⟩))
    refine (fail (.inl fun u hu => ?_)).elim
    have h := le_of_not_gt h
    rw [eq u (h.trans hu.1) hu.2,←eq α h av]; exact first
  by_contra fail
  obtain ⟨v,m,_⟩ := reduce t l r fail
  have ne : F.toFinset.Nonempty := ⟨v,F.mem_toFinset.mpr m⟩
  let b := F.toFinset.min' ne
  have bad : b ∈ Bad := F.mem_toFinset.mp (Finset.min'_mem _ _)
  obtain ⟨αb,bβ,sw,no⟩ := bad
  have before (w : Time) (aw : α ≤ w) (wb : w < b) : Good w := by
    by_contra y
    obtain ⟨z,mem,zw⟩ := reduce w aw (wb.le.trans bβ) y
    exact wb.not_ge ((Finset.min'_le _ _ (F.mem_toFinset.mpr mem)).trans zw)
  obtain ⟨c,stamp,cb,_⟩ := prior reg.finite (zero_le.trans_lt αb) sw
  have ck := tests b ⟨(Eα.trans αb).le,bβ⟩
  have flat (u : Time) (cu : c ≤ u) (ub : u < b) : j.data x u = j.data x c := by
    unfold data; rw [throughout reg.right cb cu ub]
  have base := flat (max α c) (le_max_right _ _) (max_lt αb cb.1)
  rcases before (max α c) (le_max_left _ _) (max_lt αb cb.1) with q|q|⟨n,cost,q⟩
  · have mem : (j.data x c).kind = .member := by
      rw [←base]; exact q _ ⟨le_max_left _ _,le_rfl⟩
    obtain ⟨u,cu,_,call⟩ := call_of cb stamp (by rw [mem]; decide) ck
    have here : (j.inputAt x u).center.2.kind = .member := by
      change (j.data x u).kind = _; rw [flat u cu call.lt]; exact mem
    rcases after_member call.act here with k|⟨k,w⟩
    · refine no (.inl fun w hw => ?_)
      rcases hw.2.eq_or_lt with g|g
      · rw [g]; exact k
      rcases le_or_gt w (max α c) with e|e
      · exact q w ⟨hw.1,e⟩
      rw [flat w ((le_max_right _ _).trans e.le) g]; exact mem
    exact no (.inr (.inr ⟨0,by simpa using αb.le,.inl ⟨k,by omega⟩⟩))
  · have vac : (j.data x c).kind = .vac := by rw [←base]; exact q
    by_cases k : (j.data x b).kind = .vac
    · exact no (.inr (.inl k))
    have left : leftValue j.h x b (j.h x c) := ⟨c,cb.1,fun _ i e => throughout reg.right cb i.le e⟩
    have tested : Fifteen.tested j.A ⟨x,b⟩ :=
      ⟨fun _ h _ => (h.not_gt (warm.trans_lt (Eα.trans αb))).elim,fun _ => ck⟩
    have legal := Fifteen.valid_birth j.A (p:=⟨x,b⟩) j.ground.tests tested
      ⟨(p.present j.n _).mpr k,_,left,fun g => (p.present j.n _).mp g vac⟩
    obtain ⟨v,lv,al⟩ := legal
    obtain ⟨i,e,step⟩ := j.allowed al
    have kv : i.center.2.kind = .vac := by rw [e,left_unique lv left]; exact vac
    obtain ⟨kb,_,pb,_⟩ := step.fresh kv k
    refine no (.inr (.inr ⟨0,by simpa using αb.le,.inl ⟨kb,?_⟩⟩))
    change (j.data x b).passive = _ at pb
    rw [pb]; exact le_rfl
  have αc : α < c := by
    by_contra g
    have g := le_of_not_gt g
    rw [max_eq_left g] at cost q
    have pl := j.M.P.pos
    have z : n = 0 := by
      by_contra n0
      have h : (0:Time) < (n:Time)*j.M.P.lower :=
        mul_pos (by exact_mod_cast Nat.pos_of_ne_zero n0) pl
      exact (lt_add_of_pos_right α h).not_ge cost
    subst z
    rcases q with ⟨k,_⟩|⟨_,k,_⟩|⟨_,k⟩
    · rw [first] at k; cases k
    · exact k first
    omega
  rw [max_eq_right αc.le] at cost q
  have occ : (j.data x c).kind ≠ .vac := by
    rcases q with ⟨k,_⟩|⟨k,_⟩|⟨k,_⟩
    · rw [k]; decide
    · exact k.1
    rw [k]; decide
  obtain ⟨u,cu,_,call⟩ := call_of cb stamp occ ck
  have pay : α+((n+1:ℕ):Time)*j.M.P.lower ≤ b := by
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact (add_le_add_left cost _).trans
      (Fourteen.lower j.ok.2 stamp cb ((p.present j.n _).mpr occ) (own_guard _ ck))
  by_cases k : (j.data x b).kind = .vac
  · exact no (.inr (.inl k))
  refine no (.inr (.inr ⟨n+1,pay,since_step call.act ?_ k ?_⟩))
  · change Since n (j.data x u); rw [flat u cu call.lt]; exact q
  intro r adj g wish
  have site := side_at (j:=j) adj
  rw [site] at g wish ⊢
  exact donor_young warm (room.trans (αc.le.trans cu))
    (fun w hw => sides r w ⟨hw.1,hw.2.trans (call.lt.le.trans bβ)⟩) g wish

theorem few_calls {n A B : ℕ} (cost : α+(n:Time)*j.M.P.lower ≤ β) (short : β < α+(A:Time)*j.M.P.upper)
    (h : 3*A ≤ 2*B) : n < B := by
  by_contra! big
  have ratio : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
  have pos := j.M.P.pos
  have q := mul_le_mul_of_nonneg_right (show (B:Time) ≤ n by exact_mod_cast big) (zero_le : 0 ≤ j.M.P.lower)
  have e := mul_le_mul_of_nonneg_right (show (3*A:Time) ≤ 2*B by exact_mod_cast h) (zero_le : 0 ≤ j.M.P.lower)
  have f := mul_le_mul_of_nonneg_left ratio (zero_le : 0 ≤ (A:Time))
  rw [←NNReal.coe_lt_coe] at short pos
  rw [←NNReal.coe_le_coe] at cost q e f
  push_cast at short pos cost q e f
  nlinarith

/-- No quick return near the turn: up to 500 upper dwells after a member, a live cell is a member or has
an age below U-1. -/
theorem no_quick (warm : j.M.P.upper ≤ E) (room : E+j.M.P.upper ≤ α)
    (tests : ∀ w ∈ Set.Icc E β, guard j.M j.h x w true)
    (sides : ∀ r, ∀ w ∈ Set.Icc E β, guard j.M j.h (Gap15.near j.A x r) w true)
    (first : (j.data x α).kind = .member) (l : α ≤ β) (short : β < α+500*j.M.P.upper)
    (live : (j.data x β).kind.live) :
    (j.data x β).kind = .member ∨ (spot j x β).age.val < j.s.U-1 := by
  rcases since_loss warm room tests sides first l le_rfl with q|q|⟨n,cost,q⟩
  · exact .inl (q β ⟨l,le_rfl⟩)
  · exact (live.1 q).elim
  have few := few_calls (A:=500) (B:=750) cost (by exact_mod_cast short) (by norm_num)
  rcases q with ⟨k,_⟩|⟨_,_,a⟩|⟨k,_⟩
  · exact (live.2 k).elim
  · refine .inr ?_
    exact a.trans_lt ((Nat.add_lt_add_left few _).trans_le (turn_room j.s))
  exact .inl k

/-- A member at two dates less than 88 upper dwells apart was a member throughout. -/
theorem still_member (warm : j.M.P.upper ≤ E) (room : E+j.M.P.upper ≤ α)
    (tests : ∀ w ∈ Set.Icc E β, guard j.M j.h x w true)
    (sides : ∀ r, ∀ w ∈ Set.Icc E β, guard j.M j.h (Gap15.near j.A x r) w true)
    (first : (j.data x α).kind = .member) (l : α ≤ β) (short : β < α+88*j.M.P.upper)
    (last : (j.data x β).kind = .member) : ∀ w ∈ Set.Icc α β, (j.data x w).kind = .member := by
  rcases since_loss warm room tests sides first l le_rfl with q|q|⟨n,cost,q⟩
  · exact q
  · rw [last] at q; cases q
  have few := few_calls (A:=88) (B:=132) cost (by exact_mod_cast short) (by norm_num)
  rcases q with ⟨k,_⟩|⟨_,k,_⟩|⟨_,k⟩
  · rw [last] at k; cases k
  · exact (k last).elim
  omega
end
end Gacs.Paper.Frontier.Stage
