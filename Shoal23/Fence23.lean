module

public import Gacs.Paper.S11.Charged
public import Soundings23.Result
public import Gacs.Paper.Frontier.TraverseBehind
public import Gacs.Paper.Control.Paid

/-! At SoundingRest A/B, three consecutive pitches cannot all be installed
on the short interval just after an island. A fast grant must already
have been waiting repeatedly before the first hit, as must the other
two. On the middle pitch two latent neighbors force a genuine wake. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Fence
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}
open Control in
theorem wake (f : Follows i z) (h : i.center.2.kind = .latent)
    (sides : ∀ r, ¬(i.side r).2.kind.live) : z.kind = .germ := by
  have vacant (r) := f.clean r (sides r)
  have no (r) : ¬offer (Control.read i) r := by
    intro q
    have t : (i.side r).2.kind = .member := q.1.1
    rw [vacant] at t
    exact Kind.noConfusion t
  have ex (r g) : ¬extRequest i r g := by
    intro q
    have t : (i.side r).2.actor.wish (!r) = Fourteen.ext g (!r) := q.2.2.2.1
    rw [vacant] at t
    cases g <;> exact Kind.noConfusion t
  have noDue (r g) : ¬dueExt i r g := fun a => ex r g a.1
  have noOrder (r) : ¬gOrder i r := by
    intro q
    have t : (i.side r).2.kind = .germ := q.1
    rw [vacant] at t
    exact Kind.noConfusion t
  have p : prefer i = germStart i := by
    rw [prefer,dite_eq_right (no _),dite_eq_right (no _),other_quiet i ex,plainOther]
    simp only [noDue, noOrder, ex, false_and, exists_false, and_false, ite_false]
  have st : (germStart i).kind = .germ := rfl
  rw [f.kind, change, ite_eq_right (by rw [h];decide),ite_eq_left h, dormant,p,
      ite_eq_right (by rw [st];decide)]
  exact st

variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {v u a b : Time} {n : ℕ}
local notation "H" => j.M.P.upper
local notation "L" => j.M.P.lower
local notation "B₀" => j.M.B

/-- Every short passive history goes back to the same latent pitch.
The switch at the left endpoint need not be aligned. -/
theorem held (warm : H < a) (av : a ≤ v)
    (clear : ∀ r, a < r → r ≤ v → guard j.M j.h x r true)
    (last : switch j.h x v) (short : v ≤ a+(n:Time)*L)
    (sleep : (j.data x v).kind = .latent) (spent : (j.data x v).passive.val+n < 132) :
    ∀ w, a ≤ w → w ≤ v → (j.data x w).kind = .latent := by
  induction n generalizing v with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at short
    intro w aw wv
    rwa [le_antisymm wv (short.trans aw)]
  | succ n ih =>
    intro w aw wv
    rcases wv.eq_or_lt with rfl | lt
    · exact sleep
    have past := aw.trans_lt lt
    have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
    obtain ⟨r,sr,rv,_⟩ := prior reg.finite (zero_le.trans_lt past) last
    have ck := clear _ past le_rfl
    have live : j.M.L.present (j.h x v) :=
      (p.present j.n _).mpr (show (j.data x v).kind ≠ .vac by rw [sleep]; decide)
    have occ : j.M.L.present (j.h x r) := by
      by_contra vac
      have hit : Ten.birth j.M.L j.h x v :=
        ⟨live, _,⟨r,rv.1, fun _ l k => throughout reg.right rv l.le k⟩,vac⟩
      have test : tested j.A ⟨x,v⟩ :=
        ⟨fun _ h => ((warm.trans past).not_ge h).elim, fun _ => ck⟩
      have law := valid_birth j.A j.ok.2 test hit
      obtain ⟨k,e,act⟩ := j.allowed (prior_legal reg.right rv law)
      have old : k.center.2.kind = .vac := by
        rw [e]
        exact by_contradiction (fun b => vac ((p.present j.n _).mpr b))
      have full : (j.data x v).passive.val = 132 := by
        change (j.cell (j.h x v)).2.passive.val = _
        rw [(act.fresh old ((p.present j.n _).mp live)).2.2.1]
        rfl
      omega
    obtain ⟨t,_,_,_,eq,trueStep⟩ := observation j.ok.2 reg.right reg.finite sr rv occ ck
    have call := j.physical _ _ _ trueStep
    have shift : (j.inputAt x t).center.2 = j.data x r :=
      congrArg (fun h => (j.cell h).2) eq
    rcases call.pays sleep with full|⟨sk,f,q⟩
    · have c : (j.data x v).passive.val = 132 := by rw [full]; rfl
      omega
    change (j.inputAt x t).center.2.kind = .latent at sk
    change (j.data x v).passive = (waitStep f (j.inputAt x t).center.2.passive).2 at q
    rw [shift] at sk q
    have tail : (j.data x r).passive.val+n < 132 := by
      rw [q] at spent
      have unit : (loaded p₁).val = 132 := rfl
      unfold waitStep at spent
      split_ifs at spent <;> simp only [unit] at spent <;> omega
    rcases le_total r w with inside|early
    · unfold data; rw [throughout reg.right rv inside lt]; exact sk
    have lag := Fourteen.lower j.ok.2 sr rv occ (own_guard _ ck)
    have back : r ≤ a+(n:Time)*L := by
      push_cast at short
      rw [add_mul,one_mul,←add_assoc] at short
      exact le_of_add_le_add_right (lag.trans short)
    exact ih (aw.trans early) (fun t h q => clear t h (q.trans rv.1.le)) sr back sk tail w aw early


/-- The installation read can be as early as a+4H or as late as a+110H.
It need not occur at the same time as either neighbor's read. -/
def Quick (j : Stage p d) (x : ℤ) (a : Time) : Prop :=
  ∃ t, a+4*j.M.P.upper ≤ t ∧ t ≤ a+110*j.M.P.upper ∧
    (∀ u, a < u → u ≤ t → guard j.M j.h x u true) ∧
    (j.data x t).kind = .latent ∧ (j.data x t).passive.val = 1

theorem Quick.initial (fast : Quick j x a) (warm : H < a) (left : a ≤ u) (right : u ≤ a+4*H) :
    (j.data x u).kind = .latent := by
  obtain ⟨t,lo,hi,tests,kind,w⟩ := fast
  have ut := right.trans lo
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  obtain ⟨v,vt,sw,eq,top⟩ := Thirteen.latest reg.right reg.finite x t
  unfold data at kind w
  rw [eq] at kind w
  rcases le_total v u with before|after
  · have equal : j.h x u = j.h x v := by
      by_contra no
      obtain ⟨b,h,l,f⟩ := change_between reg.right before no
      exact h.not_ge (top _ (l.trans ut) f)
    unfold data; rwa [equal]
  have cost : v ≤ a+((126:ℕ):Time)*L := by
    have ratio : 1000000*H ≤ 1000071*L := by
      change 1000000*j.s.high ≤ 1000071*j.s.low
      unfold Level.high Level.low
      exact_mod_cast (j.s.plan.tight j.s.n)
    refine vt.trans (hi.trans (add_le_add_right ?_ _))
    norm_num
    have pos := j.M.P.pos; rify at pos ratio ⊢; linarith only [ratio,pos]
  exact held warm (left.trans after) (fun r l k => tests r l (k.trans vt)) sw cost kind
    (by change (j.cell (j.h x v)).2.passive.val+126 < 132; rw [w]; decide) u left after

/-- Consecutive pitches, in the physical geometry of the actual medium. -/
theorem fastThree (warm : H < a) (q : Quick j x a)
    (sides : ∀ r, Quick j (Ten.shift x r B₀) a) : False := by
  have row := fun t l r => q.initial warm (u:=t) l r
  obtain ⟨t,lo,_,ck,_,_⟩ := q
  have pos := j.M.P.pos.trans_le j.M.P.ordered
  have at4 : H ≤ a+4*H := warm.le.trans le_self_add
  have up4 : Fourteen.up j.M j.h x (a+4*H) := by
    intro r k w
    have start : a ≤ r := by rify at pos w ⊢; linarith only [pos,w]
    apply (p.present j.n _).mpr
    change (j.data x r).kind ≠ .vac
    rw [row _ start k]
    decide
  have look : Fourteen.observed j.M j.h x (a+4*H) := by
    intro r k w
    apply ck r _ (k.trans lo)
    rify at pos w ⊢; linarith only [pos,w]
  obtain ⟨b,b4,big,sw⟩ := last_switch j.ok.2 up4 look at4
  have ab : a+2*H < b := by rify at big pos ⊢; linarith only [big,pos]
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  obtain ⟨r,sr,rb,_⟩ := Thirteen.prior reg.finite (zero_le.trans_lt ab) sw
  have present : j.M.L.present (j.h x r) := by
    rcases le_total (a+2*H) r with l|l
    · apply (p.present j.n _).mpr
      change (j.data x r).kind ≠ .vac
      rw [row _ (le_self_add.trans l) (rb.1.le.trans b4)]
      decide
    rw [←throughout reg.right rb l ab]
    apply (p.present j.n _).mpr
    change (j.data x (a+2*H)).kind ≠ .vac
    rw [row _ le_self_add (by rify at pos ⊢;linarith only [pos])]
    decide
  obtain ⟨u,_,lag,near,_,act⟩ := observation j.ok.2 reg.right reg.finite sr rb present (look b b4 big)
  have au : a ≤ u := by rify at ab near pos ⊢; linarith only [ab,near,pos]
  have ub := (le_self_add.trans lag : u ≤ b)
  have u4 := ub.trans b4
  have fire := j.physical _ _ _ act
  have same : (j.data x b).kind = .germ := by
    apply wake fire (row u au u4)
    intro arm vis
    obtain ⟨y,seen,nearby,eq,_⟩ := Traverse.sender vis
    have latent := (sides arm).initial warm au u4
    have occ : j.present (Ten.shift x arm B₀) u := by
      apply (p.present j.n _).mpr
      change (j.data _ u).kind ≠ .vac
      rw [latent]
      decide
    have sep : Gacs.Paper.separated j.M.L.vacancy B₀ (atTime j.h u) := reg.legal u
    have upper := sep _ _ seen occ
    have lower := sep _ _ occ seen
    have id : y = Ten.shift x arm B₀ := by
      cases arm <;> simp [Ten.shift,Ten.nearSide] at nearby upper lower ⊢ <;> omega
    exact vis.2 ((congrArg (fun z => z.kind) eq).trans (id ▸ latent : (j.data y u).kind = .latent))
  have sleep := row b (au.trans ub) b4
  rw [sleep] at same
  contradiction
end
end Gacs.Paper.Frontier.Stage.Fence


namespace Gacs.Paper.Frontier.Cradle.Glass.Shoal
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Fence Gap15 Seventeen.Locus
open scoped Classical ENNReal Control
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New} {x y : ℤ}
local notation "H" => j.M.P.upper
local notation "B₀" => (j.M.B:ℤ)
variable (r : Soundings.Row j e)
def scar (x : ℤ) := ∃ m t, j.strike r.o e.a r.T m t ∧ m ∈ Ten.I j.M.B x true
def pen (r : Soundings.Row j e) : Set ℤ :=
  {x | ∃ y, scar r y ∧ |y-x| ≤ 2*(j.M.B:ℤ)}
def Thin := ∀ y z u v, j.strike r.o e.a r.T y u → j.strike r.o e.a r.T z v →
  Restore.near (9*B₀+2*(B₀/2)-B₀/2) y z



variable {r}
def mid (s : Level) (l k n a : ℕ) : Prop := l+2*n < a ∧ a+k+2*n < s.U
def hot (r : Soundings.Row j e) (l k n : ℕ) (x : ℤ) (t : Time) :=
  belonging j.A r.o x t ∧ mid j.s l k n (j.data x t).core.val.age.val

/-- A real unsafe member is in the pen. After the 2H per link of
the Watch backtrace, the whole distance recorded by its depth is
real. After 68H no recorded Member grant of such a cell survives. -/
structure Held (r : Soundings.Row j e) (x : ℤ) (t : Time) : Prop where
  inside : x ∈ pen r
  backing : ∀ b (d : ℕ), d ≤ 21 → d < ((j.data x t).depth b).val →
    r.z+24*H+(d:Time)*(2*H) ≤ t →
    x+(d:ℤ)*(sign b*B₀) ∈ pen r
  closed : r.z+68*H ≤ t → ∀ b, (j.data x t).repair.wish b ≠ .member

/-- A lower switch read costs at least L/4, a watched neighbor one more
age. The premise is just the two-dwell seed before the hit. -/
def Escape (r : Soundings.Row j e) (l k : ℕ) (a : Time) :=
  Thin r → a+20*H=r.z → 3 ≤ k →
  (∀ t x, a ≤ t+2*H → t ≤ a → ¬hot r l k 0 x t) →
    ∀ (n : ℕ) t x, t ≤ r.T → a ≤ t+2*H →
      t < a+(n:Time)*(j.M.P.lower/4) → hot r l k n x t → Held r x t

variable {a t b u v w : Time}
theorem width (f : Thin r) (xx : x ∈ pen r) (yy : y ∈ pen r) : |x-y| < 21*B₀ := by
  obtain ⟨i,⟨m,s,q,fi⟩,ix⟩ := xx
  obtain ⟨k,⟨n,z,h,fk⟩,ky⟩ := yy
  have near := f m n s z q h
  unfold Restore.near at near
  rw [abs_le] at ix ky
  simp only [Ten.in_I,ite_true] at fi fk
  rw [abs_lt]
  have pos : 0 < j.M.B := by exact (limits j.s).2.1
  omega

inductive Spill (r : Soundings.Row j e) (b : Time) : ℤ → Prop
  | struck (x : ℤ) : scar r x → Spill r b x
  | grant (x : ℤ) (d : Bool) : Spill r b (Ten.shift x d j.M.B) →
      Quick j x b → Spill r b x

theorem Spill.bound (p : Spill r b x) (warm : H < b) :
    ∃ y, scar r y ∧ |y-x| ≤ 2*B₀ ∧ (y ≠ x →
      Quick j x b ∧ ((y=x-B₀ ∨ y=x+B₀) ∨ (y=x-2*B₀ ∧ Quick j (x-B₀) b) ∨
                               (y=x+2*B₀ ∧ Quick j (x+B₀) b))) := by
  induction p with
  | struck x s => exact ⟨x,s,by simp,fun n => (n rfl).elim⟩
  | grant x d _ now ih =>
    obtain ⟨y,orig,loc,q⟩ := ih
    have bl : 0 < B₀ := by exact_mod_cast (show 0 < j.M.B from (limits j.s).2.1)
    by_cases there : y = Ten.shift x d B₀
    · refine ⟨y,orig,?_,fun _ => ⟨now,.inl ?_⟩⟩ <;>
        cases d <;> simp [Ten.shift] at there <;> (try rw [abs_le]) <;> omega
    obtain ⟨other,near⟩ := q there
    cases d
    · simp only [Ten.shift,Bool.false_eq_true,ite_false] at near loc other
      rcases near with n|⟨_,far⟩|⟨n,_⟩
      · refine ⟨y,orig,by rw [abs_le]; omega,fun _ => ⟨now,?_⟩⟩
        -- all points are on the same pitch lattice
        rcases n with n|n
        · exact .inr (.inl ⟨by omega,other⟩)
        · omega
      · apply False.elim
        apply fastThree warm other
        intro w
        cases w
        · exact far
        · simpa only [Ten.shift,ite_true,sub_add_cancel] using now
      · exact ⟨y,orig,by rw [abs_le]; omega,fun _ => ⟨now,Or.inl (by omega)⟩⟩
    · simp only [Ten.shift,ite_true] at near loc other
      rcases near with n|⟨n,_⟩|⟨_,far⟩
      · refine ⟨y,orig,by rw [abs_le]; omega,fun g => ⟨now,?_⟩⟩
        rcases n with n|n
        · omega
        · exact .inr (.inr ⟨by omega,other⟩)
      · exact ⟨y,orig,by rw [abs_le]; omega,fun _ => ⟨now,Or.inl (by omega)⟩⟩
      apply False.elim
      apply fastThree warm other
      intro w
      cases w
      · simpa only [Ten.shift,Bool.false_eq_true,ite_false,add_sub_cancel_right] using now
      · exact far


theorem Spill.narrow (p : Spill r b x) (warm : H < b) : x ∈ pen r := by
  obtain ⟨y,hy,l,_⟩ := p.bound warm
  exact ⟨y,hy,l⟩

variable {l k n : ℕ}
section
open Control
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}

theorem oldOrGrant (f : Follows i z) (m : z.kind = .member)
    (late : mid s l k (n+1) z.core.val.age.val) :
    (i.center.2.kind = .member ∧ i.center.2.core.val.addr = z.core.val.addr ∧
      l+2*n+1 < i.center.2.core.val.age.val ∧ i.center.2.core.val.age.val+k+2*n+1 < s.U) ∨
    (i.center.2.kind = .latent ∧ i.center.2.passive.val = 1 ∧ ∃ d, i.adjacent d ∧
      (i.side d).2.kind = .member ∧ (i.side d).2.core.val.addr.val = z.core.val.addr.val+sign d ∧
      (i.side d).2.core.val.age = z.core.val.age ∧ (i.side d).2.repair.wish (!d) = .member) := by
  have live : z.kind.live := by rw [m];trivial
  by_cases lat : i.center.2.kind = .latent
  · obtain ⟨d,q,adj,on,e⟩ := (change_latent i f.clean lat).member_read lat (f.kind.symm.trans m)
    have head := f.head live.1
    rw [e] at head
    have addr : z.core.val.addr.val = (i.side d).2.core.val.addr.val - sign d :=
      congrArg (fun v => v.addr.val) head
    exact .inr ⟨lat,on,d,adj,q.1.1,by omega,(congrArg Head.age head).symm,q.2.1⟩
  have was : i.center.2.kind.live := ⟨fun c => f.vacant c live,lat⟩
  have head := f.head live.1
  unfold mid at late
  rcases (f.survivor was live).2 with ⟨_,out⟩|⟨_,_,out⟩
  · rw [out] at head
    have age : z.core.val.age = ageOut i := congrArg Head.age head
    have valid : ¬ QuietFlag.close (cells i).center.age 1 := by
      intro a
      have w := QuietFlag.age a
      rw [age] at late
      unfold QuietFlag.close at w
      omega
    unfold QuietFlag.close at valid
    have step := one_adjust i (by omega) (by omega)
    change (ageOut i).val ≤ i.center.2.core.val.age.val+1 ∧
      i.center.2.core.val.age.val ≤ (ageOut i).val+1 at step
    rw [age] at late
    exact .inl ⟨(congrArg Head.kind head).symm.trans m,(congrArg Head.addr head).symm,
      by omega,by omega⟩
  rw [out] at head
  have zero : z.core.val.age.val = 0 := congrArg (fun y => y.age.val) head
  omega

theorem rear (f : Follows i z) (m : z.kind = .member)
    (h : i.center.2.kind = .member)
    (lo : l+2*n+1 < i.center.2.core.val.age.val) (hi : i.center.2.core.val.age.val+k+2*n+1 < s.U)
    {d : ℕ} {b : Bool} (counted : d+1 < (z.depth b).val) :
    i.adjacent b ∧ (i.side b).2.kind = .member ∧
      (i.side b).2.core.val.addr.val = i.center.2.core.val.addr.val + sign b ∧
      mid s l k n (i.side b).2.core.val.age.val ∧ d < ((i.side b).2.depth b).val := by
  have watched := (f.watch (show z.kind.live by rw [m]; trivial) b).1
  change d+1 < (z.repair.depth b).val at counted
  unfold Thirteen.watch at watched
  split at watched
  · rename_i linked
    have kin : siblings (cells i).center ((cells i).side b) b := linked.1.2
    have can : ¬endCell b (cells i).center.toHead := linked.2
    have start : l+2*n+1 < (cells i).center.age.val := lo
    have stop : (cells i).center.age.val+k+2*n+1 < s.U := hi
    have same : sameWork (cells i).center ((cells i).side b) b := by
      rcases kin.2.2.1 with a|a
      · exact a
      rcases a.crossing with ⟨_,g⟩|⟨_,g⟩ <;> unfold cutPair at g <;> omega
    have mem := inside_peer (z:=(cells i).center) (y:=(cells i).side b)
      i.center.2.core.property (i.side b).2.core.property h can same kin.2.1
    refine ⟨linked.1.1,mem,same.2.1,?_,?_⟩
    · change mid s l k n ((cells i).side b).age.val
      unfold mid
      rcases same.1 with ⟨_,a⟩|⟨_,a⟩ <;> unfold Thirteen.layer at a <;> omega
    · change d < (((Control.read i).side b).depth b).val
      simp only [Thirteen.count] at watched
      omega
  change (z.repair.depth b).val ≤ 1 at watched
  omega
end


open Seventeen in
theorem lagged {s : Level} {S D : Type} {A : Scene s S D} (q : Ground A) (c : viewed A x t)
    (m : (atCell A ⟨x,t⟩).kind.live) (e : A.M.P.upper ≤ t) :
    ∃ u, u+A.M.P.lower/4 ≤ t ∧ t < u+2*A.M.P.upper ∧ producedAt A x u t := by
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
  have short : t < u+2*A.M.P.upper := by
    rw [two_mul,←add_assoc]; exact recent.trans (add_lt_add_left age _)
  exact ⟨u,lag.trans k,short,by unfold producedAt; rwa [eq]⟩

theorem warmUp (r : Soundings.Row j e) : e.a+1000*H < r.z := by
  have size := Tide.large_half j
  have pos := Damage.positive j.s
  have cost := r.cost
  have start : e.a+j.s.next.high < e.v := e.late
  change e.a+1000*j.s.high < r.z
  rify at size pos cost start ⊢;linarith only [size,pos,cost,start]

theorem checked (here : belonging j.A r.o x t) (low : e.a+10*H < v) (stop : v ≤ r.T)
    (off : ¬scar r x ∨ r.z+19*H ≤ v) : guard j.M j.h x v true := by
  have resident_now : resident j.r j.h r.o ⟨x,t⟩ := by
    have own : x-(j.data x t).core.val.addr.val*j.s.B = r.o := here.1
    have kind : (headAt j.r j.h ⟨x,t⟩).kind = .member := here.2
    refine ⟨by rw [kind];trivial,by simp [kind],?_⟩
    change x = r.o + (j.data x t).core.val.addr.val*j.s.B
    omega
  apply Fourteen.cover
  rintro w l h ⟨z,loc,bad⟩
  have inside := j.within_arm resident_now loc
  have hi := h.trans (add_le_add_left stop _)
  have pos : 0 < H := Damage.positive j.s
  rcases off with a|a
  · apply a; refine ⟨z,w,⟨inside,?_,hi,bad⟩,loc⟩
    change e.a < w+3*H
    rify at pos low l ⊢;linarith only [pos,low,l]
  refine r.dry z inside w ?_ hi bad
  change r.z+18*H < w+3*H
  rify at a l ⊢;linarith only [a,l]

theorem follows (here : belonging j.A r.o x t) (stop : t ≤ r.T)
    (date : a+20*H=r.z) (after : a < t) (off : ¬scar r x ∨ r.z+20*H ≤ t) :
    ∃ u, u+j.M.P.lower/4 ≤ t ∧ t < u+2*H ∧ Control.Follows (j.inputAt x u) (j.data x t) := by
  have warm := warmUp r
  have pos : 0 < H := Damage.positive j.s
  have high : H ≤ t := by rify at warm date after pos ⊢;linarith only [warm,date,after,pos,NNReal.coe_nonneg e.a]
  have seen : viewed j.A x t := by
    intro v vt near
    change t < v+H at near
    have low : e.a+10*H < v := by
      rify at warm date after near pos ⊢;linarith only [warm,date,after,near,pos]
    have fine : guard j.M j.h x v true := by
      apply checked here low (vt.trans stop)
      rcases off with q|q
      · exact .inl q
      right; rify at q near ⊢;linarith only [q,near]
    have warmV : H < v := by rify at low pos ⊢;linarith only [low,pos,NNReal.coe_nonneg e.a]
    exact ⟨⟨fun _ f => (warmV.not_ge f).elim,fun _ => fine⟩,fine⟩
  obtain ⟨u,early,near,hit⟩ := lagged j.ground seen (by rw [here.2];trivial) high
  exact ⟨u,early,near,j.physical _ _ _ hit⟩


theorem sideAt {d : Bool} (adj : (j.inputAt x u).adjacent d)
    (m : ((j.inputAt x u).side d).2.kind = .member)
    (addr : ((j.inputAt x u).side d).2.core.val.addr.val =
        (j.data x t).core.val.addr.val+sign d)
    (a₀ : mid j.s l k n ((j.inputAt x u).side d).2.core.val.age.val)
    (here : belonging j.A r.o x t) :
    hot r l k n (Ten.shift x d j.M.B) u := by
  have origin : x-(j.data x t).core.val.addr.val*j.s.B = r.o := here.1
  have same := (j.nearby adj).2
  rw [same] at m addr a₀
  refine ⟨⟨?_,m⟩,a₀⟩
  change Ten.shift x d j.s.B - (j.data (Ten.shift x d j.M.B) u).core.val.addr.val*j.s.B = r.o
  rw [addr,add_mul]
  cases d <;> simp [Ten.shift,sign] <;> omega

theorem noWish (f : Control.Follows (j.inputAt x u) (j.data x t))
    (m : (j.data x t).kind = .member) (thin : Thin r)
    (paid : Held r x u) (lag : t < u+2*H) (late : r.z+68*H ≤ t) :
    ∀ b, (j.data x t).repair.wish b ≠ .member := by
  intro d wish
  have counted : 21 < ((j.data x u).depth (!d)).val :=
    ((Seventeen.priority _ _).mp (f.ordered m d wish)).2
  have time : r.z+24*H+((21:ℕ):Time)*(2*H) ≤ u := by
    norm_num
    rify at lag late ⊢;linarith only [lag,late]
  have far := width thin (paid.backing (!d) 21 le_rfl counted time) paid.inside
  rw [add_sub_cancel_left] at far
  cases d <;> simp [sign,abs_mul] at far


theorem newbornHeld (f : Control.Follows (j.inputAt x u) (j.data x t))
    (m : (j.data x t).kind = .member) (lat : (j.inputAt x u).center.2.kind = .latent)
    (inside : x ∈ pen r) : Held r x t := by
  refine ⟨inside,?_,?_⟩
  · intro d y _ count _
    cases y with
    | zero => simpa using inside
    | succ y =>
      have w := (f.watch (show (j.data x t).kind.live by rw [m]; trivial) d).1
      change y+1 < ((j.data x t).repair.depth d).val at count
      unfold Thirteen.watch at w
      split at w
      · rename_i yes
        exact (yes.1.2.1.2 lat).elim
      change ((j.data x t).repair.depth d).val ≤ 1 at w
      omega
  · intro _ d wish
    have was : (j.inputAt x u).center.2.kind = .member := (f.wish m d wish).2.1
    exact (by rw [lat] at was; contradiction : False)


theorem escape (r : Soundings.Row j e) (l k : ℕ) (a : Time) : Escape r l k a := by
  intro thin date km seed
  have warm := warmUp r
  have pos : 0 < H := Damage.positive j.s
  have six : 6*H ≤ a := by
    rify at warm date pos ⊢;linarith only [warm,date,pos,NNReal.coe_nonneg e.a]
  obtain ⟨b,hb⟩ := exists_add_of_le six
  have bw : e.a+10*H < b := by
    rify at warm hb date pos ⊢;linarith only [warm,hb,date,pos]
  have ready : H < b := by rify at bw pos ⊢;linarith only [bw,pos,NNReal.coe_nonneg e.a]
  suffices extra : ∀ (n : ℕ) t x, t ≤ r.T → a ≤ t+2*H →
      t < a+(n:Time)*(j.M.P.lower/4) → hot r l k n x t → Spill r b x ∧ Held r x t from
    fun n t x z y v w => (extra n t x z y v w).2
  intro n
  induction n with
  | zero =>
    intro t x _ recent cost hot₀
    rw [Nat.cast_zero,zero_mul,add_zero] at cost
    exact (seed t x recent cost.le hot₀).elim
  | succ n ih =>
    rintro t x stop recent cost ⟨here,unsafe₀⟩
    rcases le_or_gt t a with early|after
    · apply False.elim
      apply seed t x recent early
      refine ⟨here,?_⟩; unfold mid at unsafe₀ ⊢; omega
    by_cases fresh : scar r x ∧ t ≤ r.z+20*H
    · have p : Spill r b x := .struck x fresh.1
      have too := fresh.2
      refine ⟨p,p.narrow ready,?_,?_⟩
      · intro d y _ _ late
        have extra : 0 ≤ (y:Time)*(2*H) := zero_le
        rify at late extra too pos
        exfalso;linarith only [late,extra,too,pos]
      intro late; rify at late too pos; exfalso;linarith only [late,too,pos]
    obtain ⟨u,lag,near,f⟩ := follows here stop date after (or_iff_not_imp_left.mpr
      (fun h => le_of_not_ge (fun d => fresh ⟨not_not.mp h,d⟩)))
    have before : u < a+n*(j.M.P.lower/4) := by
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at cost
      exact lt_of_add_lt_add_right (lag.trans_lt cost)
    have paid : a ≤ u+2*H := (after.trans near).le
    have ut : u ≤ t := le_self_add.trans lag
    have prev (y : ℤ) (was : hot r l k n y u) := ih u y (ut.trans stop) paid before was
    have member : (j.data x t).kind = .member := here.2


    rcases oldOrGrant (s:=j.s) f member unsafe₀ with ⟨was,same,lo,hi⟩|⟨latent,one,d,adj,mem,addr,age,wish⟩
    · have old : belonging j.A r.o x u := by
        refine ⟨?_,was⟩
        change x-(j.inputAt x u).center.2.core.val.addr.val*j.s.B = r.o
        rw [same]
        exact here.1
      obtain ⟨p,h⟩ := prev x ⟨old,show mid j.s l k n (j.inputAt x u).center.2.core.val.age.val
        from by unfold mid; omega⟩
      refine ⟨p,h.inside,?_,noWish f member thin h near⟩
      intro side y short counted time
      cases y with
      | zero => simpa using h.inside
      | succ y =>
        obtain ⟨adj,m,ad,age,count⟩ := rear f member was lo hi counted
        rw [same] at ad
        have held := (prev _ (sideAt adj m ad age here)).2
        have port := (j.nearby adj).2
        rw [port] at count
        have timeY : r.z+24*H+(y:Time)*(2*H) ≤ u := by
          rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at time
          exact le_of_lt (lt_of_add_lt_add_right (time.trans_lt near))
        rw [show x+((↑(y+1:ℕ)):ℤ)*(sign side*B₀) =
            Ten.shift x side j.M.B+(y:ℤ)*(sign side*B₀) by
              cases side <;> simp [Ten.shift,sign] <;> ring]
        exact held.backing side y (by omega) count timeY
    have old : mid j.s l k n ((j.inputAt x u).side d).2.core.val.age.val := by
      rw [age]
      unfold mid at unsafe₀ ⊢
      omega
    have donor := prev _ (sideAt adj mem addr old here)
    have pr : Spill r b x := by
      by_cases marked : scar r x
      · exact .struck _ marked
      have early : u < r.z+68*H := by
        by_contra! n
        rw [(j.nearby adj).2] at wish
        exact donor.2.closed n _ wish
      refine .grant _ d donor.1 ⟨u,?_,?_,?_,latent,one⟩
      · rify at after near hb ⊢;linarith only [after,near,hb]
      · rify at early date hb pos ⊢;linarith only [early,date,hb,pos]
      intro w left right
      exact checked here (bw.trans left) ((right.trans ut).trans stop) (.inl marked)
    exact ⟨pr,newbornHeld f member latent (pr.narrow ready)⟩


