/- Copyright (c) 2026 G. D. Partin. Released under the MIT license. -/
module

public import LeanHuygensDerivation.VacuumTangent

/-! Finite domain of dependence for the action-derived transverse χ tangent.
The bound is a graph cone, not a sharp Huygens shell. -/

@[expose] public section

namespace Huygens

open LeanDirac C19Core.CoarseGraining
noncomputable section

variable {Site : Type}

def tangentStep (g : C19Lattice Site) (h : ℝ)
    (old now : Site → ℂ) (x : Site) : ℂ :=
  scalarCenteredStep h (old x) (now x) (-2 * linkStencil g now x)

/-- An n-step cone includes the center and all sites reached by at most n
C19 neighbor moves. -/
def reach (g : C19Lattice Site) : ℕ → Site → Site → Prop
  | 0, x, y => x = y
  | n+1, x, y => reach g n x y ∨ ∃ d, reach g n (g.neighbor x d) y

theorem reach_self (g : C19Lattice Site) (n : ℕ) (x : Site) : reach g n x x := by
  induction n with
  | zero => rfl
  | succ n ih => exact Or.inl ih

theorem reach_mono (g : C19Lattice Site) (n : ℕ) (x y : Site)
    (hy : reach g n x y) : reach g (n+1) x y := Or.inl hy

theorem reach_neighbor (g : C19Lattice Site) (n : ℕ) (x y : Site)
    (d : C19Neighbor) (hy : reach g n (g.neighbor x d) y) :
    reach g (n+1) x y := Or.inr ⟨d, hy⟩

def sameCone (g : C19Lattice Site) (n : ℕ) (x : Site)
    (u v : Site → ℂ) : Prop := ∀ y, reach g n x y → u y = v y

theorem tangentStep_local (g : C19Lattice Site) (h : ℝ) (x : Site)
    (old old' now now' : Site → ℂ)
    (ho : old x = old' x) (hn : now x = now' x)
    (hnei : ∀ d, now (g.neighbor x d) = now' (g.neighbor x d)) :
    tangentStep g h old now x = tangentStep g h old' now' x := by
  rw [tangentStep, tangentStep, ho, hn,
    linkStencil_eq_of_local_agreement g now now' x hn hnei]

def tangentHistory (g : C19Lattice Site) (h : ℝ)
    (old now : Site → ℂ) : ℕ → Site → ℂ
  | 0 => old
  | 1 => now
  | n+2 => tangentStep g h (tangentHistory g h old now n)
      (tangentHistory g h old now (n+1))

/-- Localized data cannot influence a site from outside the n-link cone
within n centered updates. This bound permits an interior lattice tail. -/
theorem tangent_history_local (g : C19Lattice Site) (h : ℝ)
    (old old' now now' : Site → ℂ) (n : ℕ) (x : Site)
    (ho : sameCone g n x old old') (hn : sameCone g n x now now') :
    tangentHistory g h old now n x = tangentHistory g h old' now' n x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => exact ho x (reach_self g 0 x)
  | one => exact hn x (reach_self g 1 x)
  | more n ih₀ ih₁ =>
      change tangentStep g h (tangentHistory g h old now n)
        (tangentHistory g h old now (n+1)) x =
        tangentStep g h (tangentHistory g h old' now' n)
          (tangentHistory g h old' now' (n+1)) x
      apply tangentStep_local
      · exact ih₀ x
          (fun y hy => ho y (reach_mono g (n+1) x y (reach_mono g n x y hy)))
          (fun y hy => hn y (reach_mono g (n+1) x y (reach_mono g n x y hy)))
      · exact ih₁ x
          (fun y hy => ho y (reach_mono g (n+1) x y hy))
          (fun y hy => hn y (reach_mono g (n+1) x y hy))
      · intro d
        exact ih₁ (g.neighbor x d)
          (fun y hy => ho y (reach_neighbor g (n+1) x y d hy))
          (fun y hy => hn y (reach_neighbor g (n+1) x y d hy))

theorem tangent_history_zero (g : C19Lattice Site) (h : ℝ)
    (n : ℕ) (x : Site) :
    tangentHistory g h (fun _ => 0) (fun _ => 0) n x = 0 := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => rfl
  | one => rfl
  | more n ih₀ ih₁ =>
      change tangentStep g h
        (tangentHistory g h (fun _ => 0) (fun _ => 0) n)
        (tangentHistory g h (fun _ => 0) (fun _ => 0) (n+1)) x = 0
      have hz := linkStencil_zero_of_local_zero g
        (tangentHistory g h (fun _ => 0) (fun _ => 0) (n+1)) x
        (ih₁ x) (fun d => ih₁ (g.neighbor x d))
      simp [tangentStep, scalarCenteredStep, ih₀ x, ih₁ x, hz]

/-- A compact initial perturbation cannot reach a point whose n-step
past cone misses its support. This is finite propagation, not a statement
that all points *inside* the cone are dark after the front passes. -/
theorem tangent_no_signal_outside_cone (g : C19Lattice Site) (h : ℝ)
    (old now : Site → ℂ) (n : ℕ) (x : Site)
    (quiet : ∀ y, reach g n x y → old y = 0 ∧ now y = 0) :
    tangentHistory g h old now n x = 0 := by
  have sameOld : sameCone g n x old (fun _ => 0) :=
    fun y hy => (quiet y hy).1
  have sameNow : sameCone g n x now (fun _ => 0) :=
    fun y hy => (quiet y hy).2
  exact (tangent_history_local g h old (fun _ => 0) now (fun _ => 0)
    n x sameOld sameNow).trans (tangent_history_zero g h n x)

end
end Huygens
