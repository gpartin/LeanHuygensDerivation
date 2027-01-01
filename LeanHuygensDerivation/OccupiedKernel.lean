/- Copyright (c) 2026 G. D. Partin. Released under the MIT license. -/
module

public import LeanHuygensDerivation.OccupiedMassless

/-! The finite-speed cone for the prepared occupied massless tangent.
The retiming identity reuses the already proved action-derived vacuum
stencil; it does not identify the full nonlinear impulse response. -/

@[expose] public section

namespace Huygens

open LeanDirac C19Core.CoarseGraining
noncomputable section

def masslessCoupling : ℝ := 1 + masslessPopulation / 361

theorem massless_coupling_positive : 0 < masslessCoupling := by
  unfold masslessCoupling
  have hp := massless_population_positive
  positivity

def occupiedEffectiveTick : ℝ := (1/19) * Real.sqrt masslessCoupling

theorem occupied_effective_tick_sq :
    occupiedEffectiveTick ^ 2 = (1/19 : ℝ)^2 * masslessCoupling := by
  unfold occupiedEffectiveTick
  rw [mul_pow, Real.sq_sqrt massless_coupling_positive.le]

def occupiedTangentStep {Site : Type} (g : C19Lattice Site)
    (old now : Site → ℂ) (i : Site) : ℂ :=
  scalarCenteredStep (1/19) (old i) (now i)
    ((masslessCoupling : ℂ) * spectralRulerForce g now i)

/-- After the action-fixed amplitude rescales the tick, the occupied
massless tangent has exactly the same local stencil as the proved vacuum
tangent. This is an algebraic retiming of the linearized rule only. -/
theorem occupied_tangent_retimed {Site : Type} (g : C19Lattice Site)
    (old now : Site → ℂ) (i : Site) :
    occupiedTangentStep g old now i =
      tangentStep g occupiedEffectiveTick old now i := by
  have hs : spectralRulerForce g now i = -2 * linkStencil g now i := by
    rw [← vacuum_chi_tangent g now i]
    exact vacuum_chi_tangent_eq_link g now i
  unfold occupiedTangentStep tangentStep scalarCenteredStep
  rw [hs]
  have he := occupied_effective_tick_sq
  have hec : (occupiedEffectiveTick : ℂ)^2 =
      ((1/19 : ℝ)^2 * masslessCoupling : ℝ) := by
    exact_mod_cast he
  rw [hec]
  push_cast
  ring

def occupiedTangentKernel {Site : Type} [DecidableEq Site]
    (g : C19Lattice Site) (source : Site) : ℕ → Site → ℂ :=
  impulseKernel g occupiedEffectiveTick source

/-- The native response of the occupied massless tangent has finite C19
graph speed. Interior values and the continuum sharp front are separate. -/
theorem occupied_kernel_outside_cone {Site : Type} [DecidableEq Site]
    (g : C19Lattice Site) (source x : Site) (n : ℕ)
    (hout : ¬ reach g n x source) :
    occupiedTangentKernel g source n x = 0 :=
  impulseKernel_outside_cone g occupiedEffectiveTick source x n hout

/-- The occupied branch inherits the fixed-physical-momentum spatial
consistency bound with its action-derived positive coupling. No temporal
stability or kernel convergence is inferred from this symbol estimate. -/
theorem occupied_fixed_scale_symbol (ε radius : ℝ) (k : LatticeMomentum)
    (hε : 0 < ε) (hr : 0 ≤ radius)
    (hk : ∀ j, |k j| ≤ radius)
    (hsmall : 2 * (ε * radius) ≤ 1) :
    |masslessCoupling * c19TransportSymbol (scaledMomentum ε k) / ε^2 -
      masslessCoupling * c19QuadraticSymbol k| ≤
      masslessCoupling * (40 * ε^2 * radius^4) := by
  have hb := fixed_scale_spatial_symbol ε radius k hε hr hk hsmall
  have hm := mul_le_mul_of_nonneg_left hb massless_coupling_positive.le
  have heq : masslessCoupling * c19TransportSymbol (scaledMomentum ε k) / ε^2 -
      masslessCoupling * c19QuadraticSymbol k =
      masslessCoupling *
        (c19TransportSymbol (scaledMomentum ε k) / ε^2 - c19QuadraticSymbol k) := by
    ring
  rw [heq, abs_mul, abs_of_pos massless_coupling_positive]
  exact hm

end
end Huygens
