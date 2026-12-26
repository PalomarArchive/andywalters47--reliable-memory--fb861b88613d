module

public import Race.Near
public import Race.Nonzero25

/-! §21.11. The bit of a later stage of a home is the answer to one request: the center opens the stage at a date n, the
coin rule sees this at n, and either the request at n is met or the stage has the other bit, up to its end. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
noncomputable section

section
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {t u v w : Time}

/-- As `centerWrite`, with the state of the center when the bit is written. -/
theorem centerHeld (a : LocalInput j.trial p.orbit j.n x j.w)
    (inside : inner p.plan j.n x y) {k : ℕ} (life : standing j y k)
    (nonzero : 0 < (j.data y k).sprout.age.val)
    (pick : coin p j.n j.w y (k + delay p.plan j.n))
    {date : ℕ} (eq : date = k + delay p.plan j.n) (pos : 1 ≤ date)
    (begin : (SelfOrg.start p.plan j.n:Time) ≤ date) (stop : (date:Time) ≤ byFinish p.plan j.n)
    (bit : Bool) :
    reading j.n j.trial p.orbit j.w (bit,y,date) ∨
      ∃ t : Time, (k:Time) ≤ t ∧ t ≤ k+3*j.s.high ∧ readyAt j y t (p₁-1-1-1-1) ∧ (j.data y t).sprout.dominant = !bit := by
  have low : (k:Time) ≤ date := Nat.cast_le.mpr (by omega)
  have start := low.trans stop
  have bound : (0:Time) < date := Nat.cast_pos.mpr pos
  obtain ⟨r,one,dwell,oneCap,after,atR,_⟩ := centerStep a inside start life (by decide : 65 < p₁-1)
    life.1 (trueCoin life pick) le_rfl le_self_add nonzero.ne'
  have within : (date:Time) < r := by
    rw [eq,Nat.cast_add]
    exact (add_lt_add_right (lagFits p.plan j.n) _).trans_le dwell
  have rStop : r ≤ k+2*j.s.high := by
    rw [two_mul,←add_assoc]
    exact oneCap.trans le_self_add
  obtain ⟨s,two,_,twoCap,during,atS,_⟩ := centerStep a inside start life (by decide : 65 < p₁-1-1)
    one.2.1 after one.1.le rStop atR
  have sStop : s ≤ k+2*j.s.high := by
    rw [two_mul,←add_assoc]
    exact twoCap.trans (add_le_add_left oneCap _)
  obtain ⟨t,three,_,threeCap,held,_,written⟩ := centerStep a inside start life
    (by decide : 65 < p₁-1-1-1) two.2.1 during (one.1.trans two.1).le sStop atS
  by_cases bad : j.L.L.rand (j.h y s) = bit
  · left
    refine ⟨begin,stop,r,s,⟨?_,activeCenter after,two,sStop.trans (add_le_add_left low _)⟩,
      activeCenter during,bad⟩
    rw [ite_eq_right (fun h => bound.ne' h.1)]
    exact ⟨within,one.2.1,fun w h => one.2.2 w (low.trans_lt h)⟩
  right
  refine ⟨t,((one.1.trans two.1).trans three.1).le,(threeCap.trans (add_le_add_left sStop _)).trans_eq (by ring),held,(written rfl).trans ?_⟩
  exact (by decide : ∀ b c : Bool, b ≠ c → b = !c) _ _ bad
end

namespace Pressure
open Control
open Ten (Input)

section
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {a b : Time}

/-- A center which has just opened a stage takes 130 calls for its next age. -/
theorem launch (loc : LocalInput j.trial p.orbit j.n x j.w) (safe : inner p.plan j.n x y)
    (early : a ≤ b) (cap : b ≤ byFinish p.plan j.n + 3*j.s.high)
    (stay : ∀ t ∈ Set.Icc a b, (j.data y t).kind = .germ) (count : (j.data y a).marchWait.val = p₁-1)
    (pos : 0 < (j.data y a).core.val.age.val) (more : (j.data y a).core.val.age.val < (j.data y b).core.val.age.val) :
    a + 80*j.s.high ≤ b := by
  let A := (j.data y a).core.val.age.val
  have start : prepaid (A-1) (0+2) (j.data y a) :=
    ⟨stay a ⟨le_rfl,early⟩,by
      change p₁*A + 1 ≤ p₁*(A-1) + (0+2) + (j.data y a).marchWait.val
      rw [count]
      simp only [show p₁ = 132 by rfl]
      have : 0 < A := pos
      omega⟩
  have charged : j.fundedAt y a b (fun n => prepaid (A-1) (n+2)) := by
    apply Stage.pay_calls _ early _ start (fun _ _ h =>
      h.1.trans_ne (by decide : Kind.germ ≠ .vac))
    · intro v newer prior _ u _ _ _ step n _ h
      have := h.step step (stay v ⟨newer.le,prior⟩)
      rwa [show n+1+2 = n+2+1 by omega]
    exact fun _ _ prior => dayGuard loc safe (prior.trans cap)
  obtain ⟨n,spent,h,_⟩ := charged
  have bound := (j.data y b).marchWait.isLt
  have enough : p₁*(j.data y b).core.val.age.val + 1 ≤ p₁*(A-1) + (n+2) + (j.data y b).marchWait.val := h.2
  have calls : 131 ≤ n := by
    have : A < (j.data y b).core.val.age.val := more
    have : 0 < A := pos
    simp only [show p₁ = 132 by rfl] at bound enough
    omega
  have ratio : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
  have p0 : 0 < j.M.P.lower := (limits j.s).2.2.1
  change a + 80*j.M.P.upper ≤ b
  have calls' : (131:ℝ) ≤ n := by exact_mod_cast calls
  rify at spent ratio p0 ⊢
  have := mul_le_mul_of_nonneg_right calls' p0.le
  linarith
end

variable {g : Goal} {e : Round g} {c : ℤ} {i k : Address e.j.s} {b t u : Time}

/-- The bit of a stage is the answer at its start. -/
theorem tossed (seed : Seeded) (ok : Ordered e c b) {n : ℕ} (npos : 0 < n) (rise : Rise e c k n) (pos : 0 < datedAge e c k n)
    (nb : (n:Time) ≤ b) (stage : (phaseTag e c k b).start = datedAge e c k n) (young : datedAge e c k n < datedAge e c k b)
    (room : datedAge e c k b < (phaseTag e c k b).limit)
    (pick : coin (installed g) e.j.n e.j.w (body e.j c k.val) (n + delay (installed g).plan e.j.n))
    (begin : (SelfOrg.start (installed g).plan e.j.n:Time) ≤ (n + delay (installed g).plan e.j.n:ℕ))
    (stop : ((n + delay (installed g).plan e.j.n:ℕ):Time) ≤ byFinish (installed g).plan e.j.n) (bit : Bool) :
    n + 80*e.j.s.high ≤ b ∧
      (Lift21.reading e.j.n e.j.trial (installed g).orbit e.j.w (bit,body e.j c k.val,n + delay (installed g).plan e.j.n) ∨
        flag e c k b = !bit) := by
  have mid := rise.mid
  have stay (t : Time) (h1 : (n:Time) ≤ t) (h2 : t ≤ b) := ok.clear.stay seed ok.cap rise.live h1 h2
  have now := stay b nb le_rfl
  have space := (ok.clear k n nb rise.live).1
  have capB : b ≤ byFinish (installed g).plan e.j.n + 3*e.j.s.high := (ok.cap.trans e.time).trans le_self_add
  have long : n + 80*e.j.s.high ≤ b :=
    launch e.waiting.1 space.inside nb capB (fun t h => (stay t h.1 h.2).on) rise.count pos young
  refine ⟨long,?_⟩
  have three : (n:Time) + 3*e.j.s.high ≤ b := (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans long
  rcases centerHeld e.waiting.1 space.inside (k:=n) ⟨rise.changed,fun t h => (stay t h.1 (h.2.trans three)).on⟩ pos pick rfl (by omega) begin stop bit with
    h|⟨q,nq,q3,held,wrote⟩
  · left
    simpa only [Nat.cast_add] using h
  right
  have qb := q3.trans three
  have live := stay q nq qb
  by_contra diff
  have ne : flag e c k q ≠ flag e c k b := fun h => diff (h.symm.trans wrote)
  -- the age at q
  have up := agesForward seed (qb.trans ok.cap) (ok.clear.earlier qb) rise.live nq
  have ageQ : datedAge e c k q = datedAge e c k n := by
    refine le_antisymm (not_lt.mp fun more => ?_) up
    have := launch e.waiting.1 space.inside nq (qb.trans capB) (fun t h => (stay t h.1 (h.2.trans qb)).on) rise.count pos more
    have H := high_one e
    have := this.trans q3
    rify at this H
    linarith
  obtain ⟨f,book⟩ := ok.rules
  have bq : phaseTag e c k q = Stamp.series e.j.s.plan.R f (datedAge e c k q) := book q qb k live
  have bb : phaseTag e c k b = Stamp.series e.j.s.plan.R f (datedAge e c k b) := book b le_rfl k now
  have opens := (Stamp.opens (R:=e.j.s.plan.R) (f:=f) (datedAge e c k b)).2.2
  rw [←bb,stage,←ageQ,←bq] at opens
  have rawQ : (phaseTag e c k q).limit = (col e.j c k.val q).core.val.stageEnd.val := by
    have : phaseTag e c k q = rawStamp (col e.j c k.val q).core.val := ite_eq_right (ne_of_lt held.2.1)
    exact congrArg Stamp.limit this
  have cool : cooling (datedAge e c k q) (phaseTag e c k q).limit (col e.j c k.val q) := by
    rw [rawQ]
    refine ⟨live.on,fun _ => ⟨(congrArg Fin.val held.1.2.2).symm,rfl,le_rfl,fun _ => ?_⟩⟩
    have : (col e.j c k.val q).marchWait.val = p₁-1-1-1-1 := held.2.2
    rw [this]
    decide
  obtain ⟨u,ub,tap,since,_⟩ := tapRead seed ok.cap ok.clear mid qb live ne
  have low : (col e.j c k.val u).marchWait.val ≤ 128 := by
    rcases since with qu|same
    · have thro := coolThrough seed (ub.trans ok.cap) (ok.clear.earlier ub) live qu cool
      have ub' := agesForward seed ok.cap ok.clear tap.1 ub
      obtain ⟨s,_,_,small⟩ := thro.2 (by
        change datedAge e c k u < _
        rw [opens]; omega)
      exact (small ((congrArg Fin.val tap.2.1).trans s)).2
    · have : col e.j c k.val u = col e.j c k.val q := by unfold col Stage.data; rw [same]
      rw [this]
      exact (held.2.2).trans_le (by decide)
  rw [tap.2.2] at low
  exact (by decide : ¬p₁-3 ≤ 128) low

namespace Life
variable {L : Life e}

/-- Each later stage of a home begins with a request, and its bit is the answer. -/
theorem toss (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ t) (cap : t ≤ e.stop) (ok : L.sound t) (pos : 0 < (L.tag t).start)
    (young : (L.tag t).start < L.age t) :
    ∃ n : ℕ, L.b+2 ≤ n ∧ n + 80*e.j.s.high ≤ t ∧ L.age n = (L.tag t).start ∧ Rise L.round L.c L.m n ∧
      coin (installed g) e.j.n e.j.w (body e.j L.c L.m.val) (n + delay (installed g).plan e.j.n) ∧
      ((SelfOrg.start (installed g).plan e.j.n:Time) ≤ (n + delay (installed g).plan e.j.n:ℕ) →
        ((n + delay (installed g).plan e.j.n:ℕ):Time) ≤ byFinish (installed g).plan e.j.n → ∀ bit,
          Lift21.reading e.j.n e.j.trial (installed g).orbit e.j.w (bit,body e.j L.c L.m.val,n + delay (installed g).plan e.j.n) ∨
            (face e L.c L.m t).bit = !bit) := by
  obtain ⟨O,st,f,v,book,tag,p,ph⟩ := L.view seed lo cap ok
  have pos' := pos
  rw [tag] at pos'
  obtain ⟨lim,sa,_,_,_⟩ := Stamp.turned _ pos'
  rw [←tag] at lim sa
  obtain ⟨N,n1,n2,n3,_⟩ := firstDate seed lo cap ok (A:=(L.tag t).start-1) (by omega)
  have stN := L.core seed (by exact_mod_cast n1) (n2.trans cap) (ok.earlier n2)
  have tagN : (phaseTag L.round L.c L.m N).limit = (L.tag t).start := by
    have : phaseTag L.round L.c L.m N = Stamp.series e.j.s.plan.R f (L.age N) := book N n2 L.m stN
    rw [this,n3]; exact lim
  obtain ⟨n,h1,h2,rise,age⟩ := nextRise seed _ L.round L.c t O L.m L.born.mid N n2 stN (by rw [tagN]; exact young)
  rw [tagN] at age
  have h1' : N < n := Nat.cast_lt.mp h1
  have before := L.core seed (t:=(↑(n-1):Time)) (Nat.cast_le.mpr (by omega)) (((Nat.cast_le.mpr (Nat.sub_le n 1)).trans h2).trans cap)
    (ok.earlier ((Nat.cast_le.mpr (Nat.sub_le n 1)).trans h2))
  have pick := (liveCoin _ L.round L.c L.m n L.born.mid rise.live before (by omega)).mpr rise
  have room : datedAge L.round L.c L.m t < (phaseTag L.round L.c L.m t).limit := p.before.trans_eq (congrArg Stamp.limit tag).symm
  have all := fun begin stop bit => tossed (e:=L.round) seed O (n:=n) (Nat.zero_le N |>.trans_lt h1') rise (by rw [age]; exact pos) h2 age.symm
    (by rw [age]; exact young) room pick begin stop bit
  have long : (n:Time) + 80*e.j.s.high ≤ t :=
    launch L.round.waiting.1 (O.clear L.m n h2 rise.live).1.inside h2 ((cap.trans e.time).trans le_self_add)
      (fun u h => (O.clear.stay seed cap rise.live h.1 h.2).on) rise.count (by
        change 0 < datedAge L.round L.c L.m n
        rw [age]; exact pos) (by
        change datedAge L.round L.c L.m n < datedAge L.round L.c L.m t
        rw [age]; exact young)
  exact ⟨n,by omega,long,age,rise,pick,fun begin stop bit => (all begin stop bit).2⟩

end Life
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Life.toss
