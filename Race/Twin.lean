module

public import Race.Toss
public import Race.Anew

/-! §21.11. Two histories which agree up to a date show the same homes up to a few timers before. So a choice of a home
depends only on the past, as it must for a plan of requests to be legal. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section

section
variable {S D : Type} (L : Ten.Alphabet S D) {B : ℕ} {x : ℤ} {a a' : Config ℤ S}

theorem choose_same {P P' : ℤ → Prop} (e : P = P') (h : ∃ y, P y) (h' : ∃ y, P' y) : h.choose = h'.choose := by subst e; rfl

/-- What a cell sees depends on the two bodies around it. -/
theorem neighborhood_same (eq : ∀ z, |z-x| ≤ 2*(B:ℤ) → a z = a' z) : Ten.neighborhood L B a x = Ten.neighborhood L B a' x := by
  have here : a x = a' x := eq x (by simp)
  have nb (j : Bool) : Ten.neighbor L B a x j = Ten.neighbor L B a' x j := by
    funext y
    refine propext ⟨?_,?_⟩
    · rintro ⟨h1,h2,h3,h4⟩
      have close : ∀ z, z = y ∨ Ten.straddles x y z → a z = a' z := by
        intro z hz
        refine eq z ?_
        rw [abs_le]
        cases j <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at h3 <;>
          rcases hz with rfl|hz <;> (try unfold Ten.straddles at hz) <;> constructor <;> omega
      exact ⟨here ▸ h1,close y (.inl rfl) ▸ h2,h3,fun z hz => close z (.inr hz) ▸ h4 z hz⟩
    · rintro ⟨h1,h2,h3,h4⟩
      have close : ∀ z, z = y ∨ Ten.straddles x y z → a z = a' z := by
        intro z hz
        refine eq z ?_
        rw [abs_le]
        cases j <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at h3 <;>
          rcases hz with rfl|hz <;> (try unfold Ten.straddles at hz) <;> constructor <;> omega
      exact ⟨here.symm ▸ h1,(close y (.inl rfl)).symm ▸ h2,h3,fun z hz => (close z (.inr hz)).symm ▸ h4 z hz⟩
  have port (j : Bool) : Ten.port L B a x j = Ten.port L B a' x j := by
    unfold Ten.port
    by_cases h : ∃ y, Ten.neighbor L B a x j y
    · have h' : ∃ y, Ten.neighbor L B a' x j y := nb j ▸ h
      rw [dite_eq_left h,dite_eq_left h',choose_same (nb j) h h',here]
      have near' := h'.choose_spec.2.2.1
      have : a h'.choose = a' h'.choose := by
        refine eq _ ?_
        rw [abs_le]
        cases j <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at near' <;> constructor <;> omega
      rw [this]
    · have h' : ¬∃ y, Ten.neighbor L B a' x j y := nb j ▸ h
      rw [dite_eq_right h,dite_eq_right h']
  unfold Ten.neighborhood
  rw [here]
  congr 1 <;> funext j <;> rw [port j]
end

namespace Pressure
open Control Trio
open Ten (Input)
variable {g : Goal}

/-- What the histories of one target have in common. -/
structure Spot (g : Goal) where
  tr : Trial (installed g).base g.val
  n : ℕ
  x : ℤ
  stop : Time
  time : stop ≤ byFinish (installed g).plan n
  early : stop ≤ 2*((((installed g).lev n).plan.R*((installed g).lev n).next.P*((installed g).lev n).Q:ℕ):Time)*((installed g).lev n).high

namespace Spot
variable (p : Spot g)

def waits : Set (Sample (installed g).base) := Lift21.pending p.tr (installed g).orbit p.n p.x

def round (w : Sample (installed g).base) (h : w ∈ p.waits) : Round g where
  j := ⟨p.tr,p.n,w,h.1.init,h.1.level⟩
  x := p.x
  waiting := h
  stop := p.stop
  time := p.time
  early := p.early
  root := 0
  born := 0
  fresh := fun h => (h rfl).elim

/-- The two histories agree up to T. -/
def alike (w v : Sample (installed g).base) (T : Time) : Prop :=
  ∀ y, inner (installed g).plan p.n p.x y → ∀ s ≤ T, (installed g).history p.n w y s = (installed g).history p.n v y s

variable {p} {w v : Sample (installed g).base} {hw : w ∈ p.waits} {hv : v ∈ p.waits} {T s t : Time} {y : ℤ}

theorem alike.flip (A : p.alike w v T) : p.alike v w T := fun y h s hs => (A y h s hs).symm

theorem alike_of (eq : agrees (sites (installed g).plan p.n p.x) t w v) (h : T + 6*((installed g).lev p.n).high ≤ t) : p.alike w v T :=
  fun y hy s hs => agreeSeen eq ⟨y,s⟩ hy ((add_le_add_left hs _).trans h)

theorem alike.data (A : p.alike w v T) (hy : inner (installed g).plan p.n p.x y) (hs : s ≤ T) :
    (p.round w hw).j.data y s = (p.round v hv).j.data y s :=
  congrArg (fun z => ((installed g).cell p.n z).2) (A y hy s hs)

/-- Two more bodies on each side. -/
def core (p : Spot g) (y : ℤ) : Prop := |y-p.x| ≤ 117*big (installed g).plan p.n

theorem core.wide (h : p.core y) {z : ℤ} (d : |z-y| ≤ 2*(((installed g).lev p.n).B:ℤ)) : inner (installed g).plan p.n p.x z := by
  have bnd : 23*(((installed g).lev p.n).B:ℤ) ≤ big (installed g).plan p.n := by
    exact_mod_cast (Eleven.step (installed g).plan.large p.n).bigW
  unfold core at h
  unfold inner
  rw [abs_le] at *
  omega

theorem core.inner (h : p.core y) : inner (installed g).plan p.n p.x y := h.wide (by simp)

theorem alike.sight (A : p.alike w v T) (hy : p.core y) (hs : s ≤ T) :
    sight (p.round w hw).j y s = sight (p.round v hv).j y s := by
  have := neighborhood_same (p.round w hw).j.M.L (B := (p.round w hw).j.M.B) (x := y) (a := atTime (p.round w hw).j.h s)
    (a' := atTime (p.round v hv).j.h s) (fun z hz => A z (hy.wide hz) s hs)
  exact congrArg (fun i => (p.round w hw).j.take (Fourteen.ports (p.round w hw).j.M.L i)) this

/-- The homes stand in the core. -/
theorem near_core (h : near (installed g).plan p.n p.x y) : p.core y := by
  have m : 0 < big (installed g).plan p.n := by exact_mod_cast (scales_pos (installed g).plan.large (p.n+1)).1
  unfold core
  unfold near at h
  rw [abs_le]
  omega

variable {c : ℤ} {i : Address ((installed g).lev p.n)} {b : ℕ}

theorem alike.col (A : p.alike w v T) (hc : housed (p.round w hw) c) (i : Address ((installed g).lev p.n)) (hs : s ≤ T) :
    Pressure.col (p.round w hw).j c i.val s = Pressure.col (p.round v hv).j c i.val s :=
  A.data (near_core (hc i)).inner hs

theorem alike.here (A : p.alike w v T) (hc : housed (p.round w hw) c) (hs : s ≤ T) :
    here (p.round w hw) c i s ↔ here (p.round v hv) c i s := by
  have := A.col (hw:=hw) (hv:=hv) hc i hs
  unfold Pressure.here markedAt
  change ((Pressure.col (p.round w hw).j c i.val s).kind = _ ∧ (Pressure.col (p.round w hw).j c i.val s).core.val.addr.val = _) ↔
    ((Pressure.col (p.round v hv).j c i.val s).kind = _ ∧ (Pressure.col (p.round v hv).j c i.val s).core.val.addr.val = _)
  rw [this]
  exact Iff.rfl

theorem alike.newborn (A : p.alike w v T) (hc : housed (p.round w hw) c) (hT : (b:Time) + 9000*((installed g).lev p.n).high ≤ T)
    (h : Newborn (p.round w hw) c i b) : Newborn (p.round v hv) c i b where
  mid := h.mid
  gone := fun no => h.gone ((A.here hc (le_self_add.trans hT)).mpr no)
  stand t lo hi := (A.here hc (hi.trans hT)).mp (h.stand t lo hi)
  cap := h.cap
  wide := h.wide

/-- The same home in the other history. -/
def alike.life (A : p.alike w v T) (seed : Seeded) (L : Life (p.round w hw)) (hT : (L.b:Time) + 9000*((installed g).lev p.n).high ≤ T) :
    Life (p.round v hv) where
  c := L.c
  m := L.m
  b := L.b
  born := A.newborn L.home hT L.born
  home := L.home
  fresh := (A.newborn L.home hT L.born).clean seed L.home

theorem alike.expelled (A : p.alike w v T) (hy : p.core y) (a : ℤ) (o : ℕ) (hs : s ≤ T) :
    Expelled (p.round w hw) y a o s → Expelled (p.round v hv) y a o s := by
  have hi := hy.inner
  rintro ⟨k,q,ok,qk,ks,calm,eq,on,step,none,off⟩
  have kT := ks.trans hs
  have qT := qk.le.trans kT
  have k₀ : (k:Time) ≤ T := (Nat.cast_le.mpr k.le_succ).trans kT
  have d1 := A.data (hw:=hw) (hv:=hv) hi qT
  have d2 := A.data (hw:=hw) (hv:=hv) hi kT
  have d3 := A.sight (hw:=hw) (hv:=hv) hy qT
  refine ⟨k,q,ok,qk,ks,fun t h1 h2 => (A y hi t (h2.trans k₀)).symm.trans ((calm t h1 h2).trans (A y hi k k₀)),
    (A y hi q qT).symm.trans (eq.trans (A y hi k k₀)),?_,?_,?_,?_⟩
  · unfold markedAt at on ⊢; rwa [←d1]
  · rwa [←d2,←d3]
  · rwa [←d3]
  · unfold markedAt at off ⊢; rwa [←d2]

theorem alike.sound (A : p.alike w v T) (seed : Seeded) (L : Life (p.round w hw)) (hT : (L.b:Time) + 9000*((installed g).lev p.n).high ≤ T)
    (hs : s ≤ T) (ok : L.sound s) : (A.life (hv:=hv) seed L hT).sound s := by
  intro i u us on
  obtain ⟨h1,h2⟩ := ok i u us (by
    refine ⟨?_,?_,on.2.2⟩
    · have := A.col (hw:=hw) (hv:=hv) L.home i (us.trans hs)
      exact (congrArg (fun z => z.kind) this).trans on.1
    · have := A.col (hw:=hw) (hv:=hv) L.home i (us.trans hs)
      exact (congrArg (fun z => z.core.val.addr.val) this).trans on.2.1)
  exact ⟨h1,fun no => h2 (A.flip.expelled (hw:=hv) (hv:=hw) (near_core (L.home i)) _ _ hs no)⟩

theorem alike.tag (A : p.alike w v T) (seed : Seeded) (L : Life (p.round w hw)) (hT : (L.b:Time) + 9000*((installed g).lev p.n).high ≤ T)
    (hs : s ≤ T) : (A.life (hv:=hv) seed L hT).tag s = L.tag s :=
  congrArg (fun z : D ((installed g).lev p.n) => stamp z.core.val) (A.col (hw:=hw) (hv:=hv) L.home L.m hs).symm

theorem alike.age (A : p.alike w v T) (seed : Seeded) (L : Life (p.round w hw)) (hT : (L.b:Time) + 9000*((installed g).lev p.n).high ≤ T)
    (hs : s ≤ T) : (A.life (hv:=hv) seed L hT).age s = L.age s :=
  congrArg (fun z : D ((installed g).lev p.n) => z.core.val.age.val) (A.col (hw:=hw) (hv:=hv) L.home L.m hs).symm

/-- A whole home of ρ digits at s, at c, as seen in the history w. -/
def shows (p : Spot g) (w : Sample (installed g).base) (hw : w ∈ p.waits) (c : ℤ) (ρ : ℕ) (s : Time) : Prop :=
  ∃ L : Life (p.round w hw), L.c = c ∧ (↑(L.b+1):Time) ≤ s ∧ L.sound s ∧ sizeRank (L.tag s).width = ρ

theorem alike.shows (A : p.alike w v T) (seed : Seeded) {ρ : ℕ} (hs : s + 9000*((installed g).lev p.n).high ≤ T) (h : p.shows w hw c ρ s) :
    p.shows v hv c ρ s := by
  obtain ⟨L,hc,lo,ok,rk⟩ := h
  have hT : (L.b:Time) + 9000*((installed g).lev p.n).high ≤ T :=
    (add_le_add_left ((Nat.cast_le.mpr L.b.le_succ).trans lo) _).trans hs
  have sT := le_self_add.trans hs
  exact ⟨A.life seed L hT,hc,lo,A.sound seed L hT sT ok,by rw [A.tag seed L hT sT]; exact rk⟩

end Spot
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Spot.alike.shows
