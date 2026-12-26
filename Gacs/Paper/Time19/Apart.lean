module

public import Gacs.Paper.Time19.Reserve

/-! Separate the real charged rectangles. Within one round the
inner lane suffices. Different rounds have disjoint dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

variable {f : Layout} {n : ℕ} {x : ℤ} {r s : Request}

theorem apartTime (lt : anchorTime r + 3*H f n ≤ anchorTime s) :
    Disjoint (exposure f n r) (exposure f n s) := by
  apply Set.disjoint_left.mpr
  intro v a b
  exact b.2.1.not_ge (a.2.2.trans lt)

def separate (f : Layout) (n : ℕ) (r s : Request) :=
  Disjoint (Lift21.atSite f n r.2.1 r.2.2) (Lift21.atSite f n s.2.1 s.2.2)

theorem apartSmall (lt : Disjoint (exposure f n r) (exposure f n s)) :
    separate f n r s :=
  Disjoint.mono (fun _ a => a.1) (fun _ a => a.1) lt

theorem apartLane (d : (B f.R n:ℤ) ≤ |r.2.1-s.2.1|) :
    separate f n r s := by
  apply Set.disjoint_left.mpr
  intro v a b
  exact Set.disjoint_left.mp (lanes f n r.2.1 d) a.2 b.2

namespace Reserve
variable {p : Design} {w : Sample p.base} {i l : ℕ} {j k : Fin 4} {a b : ℕ}
    {u v : Pair p.plan n x}

theorem later (h : Reserve p n x w i u j a) (g : Reserve p n x w l v k b)
    (lt : i < l) : (a:Time) + 3*H p.plan n ≤ b := by
  have cut := h.before.le_later lt g.tag
  calc
    _ ≤ (v.z.date + 6*H p.plan n) + 3*H p.plan n := add_le_add_left cut.le _
    _ = v.z.date + 9*H p.plan n := by ring
    _ ≤ _ := g.past

theorem apart (h : Reserve p n x w i u j a) (g : Reserve p n x w l v k b)
    (ne : i ≠ l) :
    Disjoint (exposure p.plan n (u.bill j a)) (exposure p.plan n (v.bill k b)) := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact apartTime (h.later g lt)
  exact Disjoint.symm (apartTime (g.later h lt))

theorem narrow (h : Reserve p n x w i u j a) (g : Reserve p n x w i v k b)
    (ne : j ≠ k) : separate p.plan n (u.bill j a) (v.bill k b) := by
  obtain rfl := matched.unique h.race g.race
  by_cases e : u.role j = u.role k
  · have neq : u.number j ≠ u.number k :=
      fun eq => ne (slots_unique _ _ _ _ (Prod.ext e eq))
    have eq : u.site j = u.site k := congrArg u.d.place e
    have e' := h.chosen
    rw [eq] at e'
    rcases lt_or_gt_of_ne neq with lt|lt
    · exact apartSmall (apartTime (e'.spacing g.chosen lt))
    exact apartSmall (Disjoint.symm (apartTime (g.chosen.spacing e' lt)))
  exact apartLane (u.d.distant e)

end Reserve
end
end Gacs.Paper.Frontier.Time19.Chase
