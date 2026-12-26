module

public import Gacs.Paper.Uniform.LiveDrainLane

/-! §18.1–3. When release closes unevenly, old packets can be held at their sending origin, at the enabled leading sender for a bounded gap, or at their addressed receiver. The next lane is still a valid chain, including a sweep cut off before the back edge. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Mail.Drain
open Twelve
open scoped Classical
noncomputable section


namespace Coherent
variable {q i : ℤ} {x y : Lane} {a b c : Token} {e e' : ℤ → Prop}
variable (h : Coherent q x e) (p : Pass q x y e)
include h p

theorem scope (u : y i = some a) : Scope q i a := by
  rcases p.causes u with ⟨l,v⟩|n|⟨l,_⟩|⟨l,_⟩
  · have s := h.span l
    exact ⟨s.start,s.stop,s.passed.trans (by omega),v⟩
  · have r := n.origin; have z := n.start; have l := n.stop
    constructor <;> omega
  · exact h.span l
  · exact h.span l

theorem behindNew (n : New q i x e a) : y (i-1) = none := by
  have m : x (i-1) = none := by
    cases l : x (i-1) with
    | none => rfl
    | some b =>
      have o := h.whole l (by have := n.stop;omega)
      exact False.elim (o (by simpa only [sub_add_cancel] using n.clear))
  cases f : y (i-1) with
  | none => rfl
  | some b =>
    rcases p.causes f with ⟨l,_⟩|b'|⟨l,_⟩|⟨l,_⟩
    · have o := h.whole l (by have := n.stop;omega)
      exact False.elim (o (by simpa only [sub_add_cancel] using m))
    · rcases b'.fired with ⟨w,_⟩|⟨c,w,_⟩
      · have := n.stop;omega
      rw [sub_add_cancel,n.clear] at w;contradiction
    · rw [m] at l;contradiction
    · rw [m] at l;contradiction

theorem passive (u : y i = some a) (hi : i < q+a.home) (ne : y (i+1) ≠ some a) :
    y (i-1) = none ∧ i = a.home ∨ y (i-1) = some a := by
  rcases p.causes u with ⟨l,v⟩|n|⟨l,_⟩|⟨_,endAt,_⟩
  · right
    apply p.hold l (by omega)
    rw [sub_add_cancel]
    exact fun h => ne (p.move h hi)
  · exact Or.inl ⟨h.behindNew p n,n.origin.symm⟩
  · exact False.elim (ne (p.move l hi))
  · omega

theorem wholeNext (u : y i = some a) (b : i+1 < q) : y (i+1) ≠ none := by
  cases f : x i with
  | some w =>
    have start := (h.span f).start
    rw [p.move f (by omega)];simp
  | none =>
    rcases p.causes u with ⟨l,_⟩|n|⟨l,_⟩|⟨l,_⟩
    · exact False.elim (h.whole l (by omega) (by rw [sub_add_cancel];exact f))
    · obtain ⟨w,m,k⟩ := n.fired.resolve_left (by rintro ⟨h,_⟩; omega)
      have start := (h.span m).start
      have empty : x (i+1+1) ≠ some w := fun a => h.active n.openAt m k a f
      rw [p.hold m (by omega) empty]; simp
    · rw [f] at l;contradiction
    · rw [f] at l;contradiction

theorem pairNext (u : y i = some a) (v : y (i+1) = some b) : Pair a b := by
  cases f : x i with
  | some j =>
    by_cases b' : i < q+j.home
    · have eq : j = b := Option.some.inj ((p.move f b').symm.trans v)
      subst b
      rcases p.causes u with ⟨l,_⟩|n|⟨l,_⟩|⟨l,_⟩
      · exact h.behind f l
      · rw [n.clear] at f;contradiction
      · exact .inl (Option.some.inj (l.symm.trans f))
      · exact .inl (Option.some.inj (l.symm.trans f))
    have i' := (h.span f).coming
    have left := (h.scope p u).coming
    have right := (h.scope p v).stop
    have upper : a.home ≤ j.home := by
      rcases p.causes u with ⟨m,_⟩|n|⟨m,_⟩|⟨m,_⟩
      · exact (h.behind f m).le
      · rw [n.clear] at f;contradiction
      · rw [Option.some.inj (m.symm.trans f)]
      · rw [Option.some.inj (m.symm.trans f)]
    right
    have d := (h.span f).start
    rcases p.causes v with ⟨l,high⟩|n|⟨_,⟨w,_⟩|⟨w,_⟩⟩|⟨_,w,_⟩
    · rw [add_sub_cancel_right] at l
      have := Option.some.inj (f.symm.trans l)
      subst b
      omega
    · have := n.stop;omega
    · omega
    · omega
    · omega
  | none =>
    have f' : x (i+1-1) = none := by rw [add_sub_cancel_right,f]
    have eq : b.home = i+1 := by
      rcases p.causes v with ⟨l,_⟩|n|⟨m,⟨w,_⟩|⟨w,_⟩⟩|⟨_,_,w⟩
      · rw [f'] at l;contradiction
      · exact n.origin
      · exact w.symm
      · rcases p.causes u with ⟨l,_⟩|u'|⟨l,_⟩|⟨l,_⟩
        · exact False.elim (h.whole l (by omega) (by rw [sub_add_cancel];exact f))
        · rcases u'.fired with ⟨z,_⟩|⟨c,g,z⟩
          · omega
          rw [m] at g
          exact Option.some.inj g ▸ z
        · rw [f] at l; contradiction
        · rw [f] at l; contradiction
      · contradiction
    have d := (h.scope p v).stop
    rcases p.causes u with ⟨l,_⟩|n|⟨l,_⟩|⟨l,_⟩
    · exact False.elim (h.whole l (by omega) (by rw [sub_add_cancel];exact f))
    · exact .inr (by rw [n.origin,eq])
    · rw [f] at l;contradiction
    · rw [f] at l;contradiction

end Coherent


end
end Gacs.Paper.Uniform.Live.Mail.Drain



