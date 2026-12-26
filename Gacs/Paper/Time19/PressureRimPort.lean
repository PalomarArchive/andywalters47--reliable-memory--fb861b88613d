module

public import Gacs.Paper.Time19.PressureUncharged

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c z : ℤ} {i k : Address e.j.s} {a b q t u : Time} {r : Bool}

theorem ContactAt.flip (h : ContactAt e c z i k r b) : ContactAt e z c k i (!r) b := by
  refine ⟨h.target,h.sender,?_,Ne.symm h.distinct⟩
  have t := h.side
  cases r <;> simp [Ten.nearSide] at t ⊢ <;> omega

theorem stands.held (p : stands e c i b) : e.j.present (body e.j c i.val) b :=
  ((installed g).present _ _).mpr (p.on.trans_ne (by decide : Kind.germ ≠ .vac))

theorem ContactAt.port (p : ContactAt e c z i k r b) (target : Ordered e z b) :
    ((atCol e.j z k.val b).side r).2 = col e.j c i.val b := by
  let j := e.j
  let x := body j z k.val
  let y := body j c i.val
  let a := Ten.neighborhood j.M.L j.M.B (atTime j.h b) x
  have edge : Ten.neighbor j.M.L j.M.B (atTime j.h b) x r y := by
    refine ⟨p.target.held,p.sender.held,p.side,?_⟩
    intro u near bad
    have pos := j.M.P.pos.trans_le j.M.P.ordered
    have active : Ten.active j.M.P.upper b b :=
      ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩
    have here := (target.clear k b le_rfl p.target).1
    apply dayGuard e.waiting.1 here.inside ((target.cap.trans e.time).trans le_self_add)
      b le_rfl le_self_add b active
    refine ⟨u,(Ten.in_I (B:=j.M.B)).mpr ?_,bad⟩
    have side : Ten.nearSide j.M.B x r y := p.side
    change 10*x-31*j.M.B ≤ 10*u ∧ 10*u < 10*x+41*j.M.B
    cases r <;> simp [Ten.straddles,Ten.nearSide] at near side <;> omega
  have exactSide := Ten.port_of_neighbor j.M.L (B:=j.M.B)
    (w:=atTime j.h b) (j.ground.regular.legal b) edge
  have atSite : a.side r = j.h y b := by
    change (Ten.port _ _ _ _ _).1 = _
    rw [exactSide];rfl
  have live : Fourteen.seenLetter j.M.L (a.side r) := by
    rw [atSite]
    refine ⟨p.sender.held,fun dormant => ?_⟩
    exact Kind.noConfusion (p.sender.on.symm.trans (((installed g).latent_iff _ _).mp dormant))
  have seen := (Fourteen.unchanged j.M.L a r p.target.held live).1
  change (j.cell ((Fourteen.ports j.M.L a).side r)).2 = (j.cell (j.h y b)).2
  rw [seen,atSite]

theorem ContactAt.outer (p : ContactAt e c z i k r b) (seed : Seeded) (ok : Ordered e z b) :
    ∀ y, stands e z y b → further r y.val k.val := by
  intro y live
  by_contra farther
  obtain ⟨w,src,place,_⟩ := ok.toward seed p.target live farther
  let a := body e.j z k.val
  let u := body e.j c i.val
  let v := body e.j z w.val
  have pos : v = Ten.shift a r e.j.M.B := by
    change body e.j z w.val = donor e.j (body e.j z k.val) r
    rw [donorBody,place]
  have same : u = v := by
    have near : Ten.nearSide e.j.M.B a r u := p.side
    have legal := e.j.ground.regular.legal b
    have one : u < v → u+e.j.M.B ≤ v := legal _ _ p.sender.held src.held
    have two : v < u → v+e.j.M.B ≤ u := legal _ _ src.held p.sender.held
    have low : a < u → a+e.j.M.B ≤ u := legal _ _ p.target.held p.sender.held
    have high : u < a → u+e.j.M.B ≤ a := legal _ _ p.sender.held p.target.held
    cases r <;> simp [Ten.nearSide,Ten.shift] at near pos <;> omega
  have label : i.val = w.val := by
    have x : (e.j.data u b).core.val.addr.val = i.val := p.sender.addr
    rw [same] at x
    exact x.symm.trans src.addr
  unfold u v body at same
  rw [label] at same
  exact p.distinct (add_right_cancel same)

theorem outerPort : OuterPort := by
  intro seed g e c z t own other i k r p
  have left := p.outer seed other
  have right := p.flip.outer seed own
  refine ⟨p.port other,left,right,?_⟩
  obtain ⟨v,mid,base,_⟩ := centerAge seed other.cap other.clear (other.paired _ le_rfl) p.target
  obtain ⟨w,head,live,_⟩ := centerAge seed own.cap own.clear (own.paired _ le_rfl) p.sender
  have one := left v base
  have two := right w live
  rw [mid] at one
  rw [head] at two
  intro eq
  cases r <;> simp only [further,sign,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at one two eq <;> omega

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
