module

public import Gacs.Paper.S17.Donor

/-! Lemma 17.2(4–5), serial service of the old 14.20
recipient at the front. Charge the entire two-phase Die and
latent passive counters, including arbitrary initial positions. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level}

/-- The relevant receiver-side registers and the installed kind. -/
structure Station where
  kind : Kind
  death : Timer p₁
  passive : Counter p₁
  deriving Fintype

def waiting (w : Counter p₁) := if w.val = 0 then p₁+1 else w.val

def effort (x : Station) :=
  if x.kind = .vac ∨ x.kind = .member then 0
  else if x.kind = .latent then waiting x.passive
  else p₁+1+left x.death

def respond (u : Input (Repair s)) (j : Bool) (x : Station) : Station :=
  match reviver u j x.passive with
  | .die => match Fourteen.next x.death with
    | none => ⟨.latent,x.death,loaded p₁⟩
    | some w => ⟨u.center.kind,w,x.passive⟩
  | .animate => ⟨.member,fresh p₁,loaded p₁⟩
  | .erase => ⟨.vac,fresh p₁,loaded p₁⟩
  | _ => ⟨u.center.kind,x.death,(waitStep true x.passive).2⟩

/-- Remaining passive delay is at most 133 even for a zero
count. A non-firing eligible call reduces it by one. -/
theorem waits (w : Counter p₁) :
    0 < waiting w ∧ waiting w ≤ 133 ∧
      (w.val ≠ 1 → waiting (waitStep true w).2 + 1 = waiting w) := by
  have b := w.isLt
  have p : p₁ = 132 := rfl
  constructor
  · unfold waiting; split <;> omega
  constructor
  · unfold waiting; split <;> omega
  intro d
  by_cases z : w.val = 0
  · simp [waitStep,waiting,z,loaded,p]
  have k : w.val-1 ≠ 0 := by omega
  simp only [waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq,ite_eq_right z,ite_eq_right d]
  simp [waiting,k,z]
  omega

/-- An occupied nonmember has positive work. The largest charge
is 265 calls followed by 133. -/
theorem effort_range (x : Station) : effort x ≤ 398 ∧
    (effort x = 0 ↔ x.kind = .vac ∨ x.kind = .member) := by
  have g := waits x.passive
  have e := Fourteen.range x.death (by decide)
  simp only [effort,p₁,p₀] at e ⊢
  split_ifs <;> simp_all <;> omega

variable (u : Input (Repair s)) (j : Bool) (x : Station)

/-- A latent agent services the offer at every step. At expiry
the donor either installs an adjacent member or erases the
nonadjacent body. -/
theorem passive_effect (q : offer u j) (m : u.center.kind = .latent) :
    respond u j x =
      if x.passive.val = 1 then
        if u.adjacent j then ⟨.member,fresh p₁,loaded p₁⟩ else ⟨.vac,fresh p₁,loaded p₁⟩
      else ⟨.latent,x.death,(waitStep true x.passive).2⟩ := by
  have k : (acting u).center.kind = .latent := m
  have a : (acting u).adjacent j = u.adjacent j := rfl
  unfold respond reviver
  simp only [q,m,fires,Kind.live,true_and,ne_eq,not_true_eq_false,and_false]
  by_cases b : x.passive.val = 1
  · cases t : u.adjacent j <;> simp [adapt,permission_of_offer _ _ q,k,a,t,b]
  simp [b]

/-- Whether the old target was a weak live blocker or an adjacent
latent body, the qualified caller makes a strict payment. A tie
may be resolved anew at each invocation. -/
theorem progress (q : offer u j) (m : x.kind = u.center.kind)
    (a : x.kind ≠ .vac) (b : x.kind ≠ .member) :
    effort (respond u j x) < effort x := by
  by_cases l : x.kind = .latent
  · rw [passive_effect u j x q (m ▸ l)]
    have p := waits x.passive
    split
    · split <;> simpa [effort,l] using p.1
    rename_i n
    simp only [effort,l,reduceCtorEq,false_or,ite_false,ite_true]
    have y := p.2.2 n
    omega
  have t := clear_weaker u j x.passive q (m ▸ (show x.kind.live from ⟨a,l⟩)) (m ▸ b)
  unfold respond
  rw [t]
  cases g : Fourteen.next x.death with
  | none =>
    have p : p₁ = 132 := rfl
    have v₀ := (waits (loaded p₁)).2.1
    have v := (Fourteen.range x.death (by decide)).1
    simp only [effort,a,b,l,reduceCtorEq,false_or,ite_true,ite_false]
    omega
  | some w =>
    have h := drops x.death (by decide) g
    simp [effort,← m,a,b,l]
    omega

/-- On a newly born latent the first step is the immediate
p.134 germ. Retain the Die announcement through a killed
recipient's passive phase, so it does not restart as a germ.
The nonadjacent erasure is 14.6(3)'s fast branch. -/
def actualReply : Station :=
  if x.kind = .latent then
    if x.death.dying = false then ⟨.germ,fresh p₁,loaded p₁⟩
    else if u.adjacent j then respond u j x else ⟨.vac,fresh p₁,loaded p₁⟩
  else respond u j x

def burden := if x.kind = .latent ∧ x.death.dying = false then 398 else effort x

/-- The newly visible germ costs one call and then at most
264 + 133. The same total charge works for arbitrary inputs. -/
theorem burden_bound : burden x ≤ 398 ∧
    (burden x = 0 ↔ x.kind = .vac ∨ x.kind = .member) := by
  unfold burden
  split
  · rename_i h; simp [h.1]
  exact effort_range _

/-- Every actual service call on an occupied weak blocker
reduces that charge, including the immediate first germ step. -/
theorem paid (q : offer u j) (m : x.kind = u.center.kind)
    (a : x.kind ≠ .vac) (b : x.kind ≠ .member) :
    burden (actualReply u j x) < burden x := by
  have g := progress u j x q m a b
  unfold actualReply
  by_cases l : x.kind = .latent
  · rw [ite_eq_left l]
    cases w : x.death.dying
    · simp [burden,effort,l,w,left,fresh,loaded,p₁,p₀]
    rw [ite_eq_right (by decide : ¬true = false)]
    have d : burden x = effort x := by simp [burden,w]
    rw [d]
    cases _h : u.adjacent j
    · have := (effort_range x).2
      simp [burden,effort,l]
      exact (waits x.passive).1
    simp only [ite_true]
    have y : (respond u j x).kind = .latent → (respond u j x).death.dying ≠ false := by
      rw [passive_effect u j x q (m ▸ l)]
      split <;> simp [w]
    rw [burden,ite_eq_right (fun k => y k.1 k.2)]
    exact g
  rw [ite_eq_right l]
  have d : burden x = effort x := by simp [burden,l]
  rw [d]
  have y : (respond u j x).kind = .latent → (respond u j x).death.dying ≠ false := by
    have t := clear_weaker u j x.passive q (m ▸ (show x.kind.live from ⟨a,l⟩)) (m ▸ b)
    unfold respond
    rw [t]
    cases g : Fourteen.next x.death with
    | none => simp [((last x.death (by decide)).2.mp g).1]
    | some w => simp [← m,l]
  rw [burden,ite_eq_right (fun k => y k.1 k.2)]
  exact g

end
end Gacs.Paper.Seventeen


