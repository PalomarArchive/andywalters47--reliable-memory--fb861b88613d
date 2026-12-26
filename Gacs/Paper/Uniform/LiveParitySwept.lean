module

public import Gacs.Paper.Uniform.LiveParityConfined

/-! §§13.3,19.1. Copies along the two directional scan
fronts never address outside the physical colony. The pull
stage writes only transit and reads only the old carrier. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

namespace Pulse
variable {N z src dst home : ℕ} {f : ℕ → Orders}

theorem pulls (dir : Bool) :
    safe N (fun i => write transit (pull N dir i)) := by
  intro i b
  apply set (dst:=transit) (a:=pull N dir i) rfl (by unfold own transit;omega)
  cases dir <;> simp only [pull,Bool.false_eq_true,ite_false,ite_true]
  · split
    next h =>
      exact ⟨by unfold own carrier;omega,fun _ => h,show i-1<N by omega,
        other _ (by decide : carrier ≠ transit)⟩
    trivial
  split
  next h =>
    exact ⟨by unfold own carrier;omega,by simp,h,other _ (by decide : carrier ≠ transit)⟩
  trivial

theorem scan (h : own src) (e : src ≠ carrier) (dir : Bool) (a : Choice) :
    safe N (sweep N src dir a z) := by
  unfold sweep
  dsimp only
  by_cases b : z = 0
  · simp only [ite_eq_left b]
    exact fun _ j => copy (dst:=carrier) (src:=src)
      j rfl (by unfold own carrier;omega) h e
  by_cases q : (z-1)%4 = 0
  · simp only [ite_eq_right b,ite_eq_left q]
    exact pulls dir
  by_cases l : (z-1)%4 = 1
  · simp only [ite_eq_right b,ite_eq_right q,ite_eq_left l]
    intro i u
    apply solo (dst:=shadow) (a:=tap (a ((z-1)/4) i)) u rfl
      (by unfold own shadow;omega)
    cases a ((z-1)/4) i <;> simp [inputs,tap,fresh,own,carrier,result,shadow]
  by_cases y : (z-1)%4 = 2
  · simp only [ite_eq_right b,ite_eq_right q,ite_eq_right l,ite_eq_left y]
    exact fun _ j => copy (dst:=result) (src:=shadow) j rfl (by unfold own result;omega)
      (by unfold own shadow;omega) (by decide)
  simp only [ite_eq_right b,ite_eq_right q,ite_eq_right l,ite_eq_right y]
  exact fun _ j => copy (dst:=carrier) (src:=transit) j rfl (by unfold own carrier;omega)
    (by unfold own transit;omega) (by decide)

theorem route (h : own src) (e : src ≠ carrier) (a : MapAt) :
    safe N (normalize N src a z) := by
  unfold normalize
  by_cases b : z < span N
  · simp only [ite_eq_left b]
    exact scan h e _ _
  simp only [ite_eq_right b]
  exact scan h e _ _

theorem value {P : ℕ} (h : 0 < w) (p : 0 < P)
    (room : (n+8)*(P*w) ≤ N) (e : Permute) (t : ℕ) :
    safe N (reduce N w P n z held e t) := by
  unfold reduce
  by_cases b : t < charge w
  · simp only [ite_eq_left b]
    exact grouped h p room e t
  simp only [ite_eq_right b]
  exact scan (by unfold own contribution;omega) (by decide) _ _


end Pulse

end
end Gacs.Paper.Uniform.Live.Parity

