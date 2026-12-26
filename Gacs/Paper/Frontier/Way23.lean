module

public import Gacs.Paper.Frontier.Seen23
public import Gacs.Paper.Uniform.LiveTwin23

/-! §18. Arithmetic of a travel line and its one seam, and the timing of an occupied column. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Road23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot Rack23 Rail23
open Gacs.Paper.Uniform.Live.Desk.Wave.Line23
set_option maxRecDepth 4600
set_option maxHeartbeats 400000

section faces
variable {s : Level} {x y : Face} {k ad : Bool} {u v : ℤ}

theorem edge_same (a : x.live = true) (b : y.live = true) (h : y.addr = x.addr + dir k) :
    edge s x y k ad = .same := by simp [edge,a,b,h]

theorem ahead_same (a : x.live = true) (b : y.live = true) (h : x.addr = Mail.place s k u)
    (g : y.addr = Mail.place s k (u+1)) : edge s x y k ad = .same :=
  edge_same a b (by
    rw [h,g]; cases k
    · simp only [Mail.place,dir,Bool.false_eq_true,ite_false]; omega
    rfl)

theorem back_same (a : x.live = true) (b : y.live = true) (h : x.addr = Mail.place s k (u+1))
    (g : y.addr = Mail.place s k u) : edge s x y (!k) ad = .same :=
  edge_same a b (by rw [h,g]; cases k <;> (simp only [Mail.place,dir,Bool.false_eq_true,ite_true,ite_false,Bool.not_true,Bool.not_false]; omega))

/-- The crossing, seen from the sending side. -/
theorem ahead_cross (a : x.live = true) (b : y.live = true) (h : x.addr = Mail.place s k u)
    (g : y.addr = Mail.place s k v) (hu : (s.Q:ℤ)-1 ≤ u) (hv : v ≤ 0)
    (one : u = (s.Q:ℤ)-1 ∨ v = 0) (touch : Bool)
    (real : u = (s.Q:ℤ)-1 → v = 0 → ad = touch) (gap : touch = true → u = (s.Q:ℤ)-1 ∧ v = 0) :
    edge s x y k ad = if touch then .touching else .extended := by
  have q := (stages s).1
  have e₁ : (x.addr - Live.endAddr s k) * dir k = u-((s.Q:ℤ)-1) := by
    rw [h]; cases k <;> simp [Mail.place,dir,Live.endAddr]
  have e₂ : (y.addr - Live.endAddr s (!k)) * dir (!k) = -v := by
    rw [g]; cases k <;> simp [Mail.place,dir,Live.endAddr]
  have n : y.addr ≠ x.addr + dir k := by
    rw [h,g]; cases k <;> simp [Mail.place,dir] <;> omega
  unfold edge
  dsimp only
  rw [e₁,e₂,a,b,ite_eq_right (by decide),ite_eq_right n]
  cases touch with
  | true =>
    obtain ⟨p,r⟩ := gap rfl
    rw [ite_eq_left ⟨real p r,by omega,by omega⟩]; rfl
  | false =>
    rw [ite_eq_right (by
      rintro ⟨t,p,r⟩
      exact absurd ((real (by omega) (by omega)).symm.trans t) (by decide)),ite_eq_left (by omega)]
    rfl

/-- The crossing, seen from the receiving side. -/
theorem back_cross (a : x.live = true) (b : y.live = true) (h : x.addr = Mail.place s k v)
    (g : y.addr = Mail.place s k u) (hu : (s.Q:ℤ)-1 ≤ u) (hv : v ≤ 0)
    (one : u = (s.Q:ℤ)-1 ∨ v = 0) (touch : Bool)
    (real : u = (s.Q:ℤ)-1 → v = 0 → ad = touch) (gap : touch = true → u = (s.Q:ℤ)-1 ∧ v = 0) :
    edge s x y (!k) ad = if touch then .touching else .extended := by
  have swap : ∀ w, Mail.place s k w = Mail.place s (!k) ((s.Q:ℤ)-1-w) := by
    intro w; cases k <;> simp [Mail.place]
  exact ahead_cross (u:=(s.Q:ℤ)-1-v) (v:=(s.Q:ℤ)-1-u) a b (h.trans (swap v)) (g.trans (swap u))
    (by omega) (by omega) (by omega) touch (fun p r => real (by omega) (by omega))
    (fun t => by obtain ⟨p,r⟩ := gap t; omega)
end faces

/-- A travel line: `seam` is the first place on the receiving side. -/
structure Way where
  n : ℕ
  k : Bool
  active : Bool
  seam : ℕ
  touch : Bool
  site : ℕ → ℤ

def Way.loc (w : Way) (s : Level) (i : ℕ) : ℤ :=
  if i < w.seam then (i:ℤ) else (i:ℤ)-((w.n:ℤ)-s.Q)

/-- The lengths allowed: a bare colony, two that touch, or two joined by one arm. -/
structure Way.Shape (w : Way) (s : Level) : Prop where
  bounds : s.Q ≤ w.n ∧ w.n ≤ 3*s.Q
  shape : if w.active then s.Q ≤ w.seam ∧ w.seam ≤ w.n-s.Q else w.n = s.Q ∧ w.seam = 0
  arms : w.active = true → w.seam = s.Q ∨ w.seam = w.n-s.Q
  met : w.active = true → w.touch = true → w.n = 2*s.Q

namespace Way
variable {w : Way} {s : Level} (h : w.Shape s) {i m : ℕ} {x y : Face} {ad : Bool}
include h

theorem flat : w.seam ≤ w.n-s.Q ∧ (w.seam = 0 ∨ s.Q ≤ w.seam) := by
  have e := h.shape
  split at e <;> omega

omit h in
theorem near (z : i < w.seam) : w.loc s i = i := ite_eq_left z
omit h in
theorem far (z : ¬i < w.seam) : w.loc s i = (i:ℤ)-((w.n:ℤ)-s.Q) := ite_eq_right z

/-- Which place answers to an address, on either side of the seam. -/
theorem heads (hm : m < s.Q) (at_ : x.addr = Mail.place s w.k (w.loc s i))
    (mem : x.member = true ↔ (w.active = true ∧ i < s.Q) ∨ w.n-s.Q ≤ i) :
    ((!decide (w.seam ≤ i) && x.member && x.addr == (m:ℤ)) = true ↔
      w.active = true ∧ i = if w.k then m else s.Q-1-m) ∧
    ((decide (w.seam ≤ i) && x.member && x.addr == (m:ℤ)) = true ↔
      i = w.n-s.Q+if w.k then m else s.Q-1-m) := by
  have b := h.bounds
  have e := h.shape
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,beq_iff_eq,mem,at_]
  unfold loc Mail.place
  cases ha : w.active <;> cases w.k <;> simp only [ha,Bool.false_eq_true,ite_true,ite_false,
    false_and,true_and,false_or,iff_false] at e ⊢ <;> split <;> constructor <;> omega

/-- The contact behind place `i`. -/
theorem contact_back (on : i+1 < w.n) (a : x.live = true) (b : y.live = true)
    (p : x.addr = Mail.place s w.k (w.loc s (i+1))) (q : y.addr = Mail.place s w.k (w.loc s i))
    (cross : w.active = true → w.n = 2*s.Q → i+1 = w.seam → ad = w.touch) :
    edge s x y (!w.k) ad = if i+1 = w.seam then (if w.touch then .touching else .extended) else .same := by
  have r := (stages s).1
  have c := h.bounds
  have e := h.shape
  by_cases z : i+1 = w.seam
  · have ac : w.active = true := by
      by_contra no
      rw [ite_eq_right no] at e; omega
    rw [ite_eq_left ac] at e
    have arm := h.arms ac
    have met := h.met ac
    rw [ite_eq_left z]
    refine back_cross (u:=(i:ℤ)) (v:=((i+1:ℕ):ℤ)-((w.n:ℤ)-s.Q)) a b ?_ ?_ (by omega) (by omega) (by omega) w.touch
      (fun _ _ => cross ac (by omega) z) (fun t => by have := met t; omega)
    · rw [p,loc,ite_eq_right (by omega)]
    rw [q,loc,ite_eq_left (by omega)]
  rw [ite_eq_right z]
  refine back_same (u:=w.loc s i) a b ?_ q
  rw [p]; congr 1; unfold loc; split <;> split <;> omega

/-- The contact ahead of place `i`. -/
theorem contact_fore (on : i+1 < w.n) (a : x.live = true) (b : y.live = true)
    (p : x.addr = Mail.place s w.k (w.loc s i)) (q : y.addr = Mail.place s w.k (w.loc s (i+1)))
    (cross : w.active = true → w.n = 2*s.Q → i+1 = w.seam → ad = w.touch) :
    edge s x y w.k ad = if i+1 = w.seam then (if w.touch then .touching else .extended) else .same := by
  have r := (stages s).1
  have c := h.bounds
  have e := h.shape
  by_cases z : i+1 = w.seam
  · have ac : w.active = true := by
      by_contra no
      rw [ite_eq_right no] at e; omega
    rw [ite_eq_left ac] at e
    have arm := h.arms ac
    have met := h.met ac
    rw [ite_eq_left z]
    refine ahead_cross (u:=(i:ℤ)) (v:=((i+1:ℕ):ℤ)-((w.n:ℤ)-s.Q)) a b ?_ ?_ (by omega) (by omega) (by omega) w.touch
      (fun _ _ => cross ac (by omega) z) (fun t => by have := met t; omega)
    · rw [p,loc,ite_eq_left (by omega)]
    rw [q,loc,ite_eq_right (by omega)]
  rw [ite_eq_right z]
  refine ahead_same (u:=w.loc s i) a b p ?_
  rw [q]; congr 1; unfold loc; split <;> split <;> omega

variable {v : Ten.Input Card}

theorem port_rear (p : v.center.here.addr = Mail.place s w.k (w.loc s i))
    (first : i = 0 → w.active = false →
      edge s v.center.here (v.side (!w.k)).here (!w.k) (v.adjacent (!w.k)) = .absent)
    (later : 0 < i → edge s v.center.here (v.side (!w.k)).here (!w.k) (v.adjacent (!w.k)) =
      if i = w.seam then (if w.touch then .touching else .extended) else .same) :
    Pace23.port (Pace23.atLevel s) v w.k (decide (w.seam ≤ i)) true =
      if i = 0 then none else some (decide (w.seam ≤ i-1)) := by
  have r := (stages s).1
  have e := h.shape
  have fl := flat h
  unfold Pace23.port Pace23.atLevel
  dsimp only
  simp only [ite_true]
  by_cases z : i = 0
  · rw [ite_eq_left z]
    cases ha : w.active with
    | false => rw [first z ha]; split <;> rfl
    | true =>
      rw [ite_eq_left ha] at e
      rw [ite_eq_left]
      simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,decide_eq_true_eq,beq_iff_eq,p]
      refine ⟨by omega,?_⟩
      rw [near (by omega),z]
      unfold Mail.place Live.endAddr
      cases w.k <;> simp
  rw [ite_eq_right z,later (by omega),ite_eq_right]
  · by_cases q : i = w.seam
    · rw [ite_eq_left q,decide_eq_true (show w.seam ≤ i by omega),decide_eq_false (show ¬w.seam ≤ i-1 by omega)]
      cases w.touch <;> rfl
    rw [ite_eq_right q]
    exact congrArg some (decide_eq_decide.mpr (by omega))
  simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,decide_eq_true_eq,beq_iff_eq,p]
  rintro ⟨u,t⟩
  rw [near (by omega)] at t
  unfold Mail.place Live.endAddr at t
  cases hk : w.k <;> simp only [hk,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at t <;> omega

theorem port_fore (on : i < w.n) (p : v.center.here.addr = Mail.place s w.k (w.loc s i))
    (later : i+1 < w.n → edge s v.center.here (v.side w.k).here w.k (v.adjacent w.k) =
      if i+1 = w.seam then (if w.touch then .touching else .extended) else .same) :
    Pace23.port (Pace23.atLevel s) v w.k (decide (w.seam ≤ i)) false =
      if i+1 < w.n then some (decide (w.seam ≤ i+1)) else none := by
  have r := (stages s).1
  have b := h.bounds
  have fl := flat h
  unfold Pace23.port Pace23.atLevel
  dsimp only
  simp only [Bool.false_eq_true,ite_false]
  by_cases z : i+1 < w.n
  · rw [ite_eq_left z,later z,ite_eq_right]
    · by_cases q : i+1 = w.seam
      · rw [ite_eq_left q,decide_eq_false (show ¬w.seam ≤ i by omega),decide_eq_true (show w.seam ≤ i+1 by omega)]
        cases w.touch <;> rfl
      rw [ite_eq_right q]
      exact congrArg some (decide_eq_decide.mpr (by omega))
    simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,Bool.not_eq_false,decide_eq_true_eq,beq_iff_eq,p]
    rintro ⟨u,t⟩
    rw [far (by omega)] at t
    unfold Mail.place Live.endAddr at t
    cases hk : w.k <;> simp only [hk,Bool.false_eq_true,ite_true,ite_false] at t <;> omega
  rw [ite_eq_right z,ite_eq_left]
  simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,Bool.not_eq_false,decide_eq_true_eq,beq_iff_eq,p]
  refine ⟨by omega,?_⟩
  rw [far (by omega)]
  unfold Mail.place Live.endAddr
  cases w.k <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega
end Way





section timing
variable {D : Design} {δ : ℝ} (j : Stage D δ)

/-- The same history with every occupied letter called a member, for timing only. -/
def occ {s : Level} {S E : Type} (A : Scene s S E) : Scene s S E :=
  { A with F := fun z => { A.F z with kind := if (A.F z).kind.live then .member else .vac } }

theorem occupied {x : ℤ} {lo hi : Time} (first : lo ≤ hi)
    (live : ∀ t ∈ Set.Icc lo hi, (j.A.F (j.h x t)).kind.live)
    (tests : ∀ t ∈ Set.Icc lo hi, guard j.M j.h x t true) : MemberRun (occ j.A) x lo hi := by
  refine ⟨⟨j.ground.regular,j.ground.tests,fun y z e => j.ground.fitting y z e,?_⟩,first,fun t d => ite_eq_left (live t d),tests⟩
  intro z up
  apply j.ground.letters
  change Kind.live (if (j.A.F z).kind.live then .member else .vac) at up
  split at up
  · assumption
  exact False.elim (up.1 rfl)
end timing

#print axioms Way.contact_back
#print axioms Way.port_rear
#print axioms Way.port_fore
#print axioms Way.heads
#print axioms occupied
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Road23
