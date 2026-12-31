/- Copyright (c) 2026 G. D. Partin. Released under the MIT license. -/
module

public import LeanHuygensDerivation.ContinuumSymbol
public import C19Core.Extensions.CoarseGraining.LongWaveEquations

/-! A native interior-tail witness for the action-derived transverse tangent.
It shows why the finite graph-cone theorem cannot be called sharp Huygens. -/

@[expose] public section

namespace Huygens

open LeanDirac C19Core.CoarseGraining
noncomputable section

variable {Site : Type} [DecidableEq Site]

theorem pulse_link_value (g : C19Lattice Site) (source : Site)
    (hneighbor : ∀ d, g.neighbor source d ≠ source) :
    linkStencil g (pointPulse source) source = 24 := by
  simp [linkStencil, pointPulse, hneighbor]
  exact_mod_cast weights_sum

/-- The original site still responds two layers after the point pulse was
placed. No incoming wave or independent force was inserted. -/
theorem impulseKernel_second_center (g : C19Lattice Site) (h : ℝ)
    (source : Site) (hneighbor : ∀ d, g.neighbor source d ≠ source) :
    impulseKernel g h source 2 source = 2 - 48 * (h : ℂ)^2 := by
  change tangentStep g h (fun _ => 0) (pointPulse source) source = _
  simp [tangentStep, scalarCenteredStep, pointPulse,
    pulse_link_value g source hneighbor]
  ring

def cubicGeometry : C19Lattice InfiniteCubicSite where
  neighbor := infiniteC19Neighbor
  neighbor_reverse i d := by
    ext a
    simp [infiniteC19Neighbor, c19_reverse_coord]

theorem infinite_neighbor_ne_self (source : InfiniteCubicSite)
    (d : C19Neighbor) :
    cubicGeometry.neighbor source d ≠ source := by
  intro he
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  fin_cases d <;> simp [cubicGeometry, infiniteC19Neighbor,
    c19Coord] at h0 h1 h2

/-- At the prepared native tick 1/19, the central tail is nonzero. This is
a finite-spacing statement only; it does not rule out a sharp continuum
limit under a separately proved fixed-scale normalization. -/
theorem infinite_impulse_second_center (source : InfiniteCubicSite) :
    impulseKernel cubicGeometry (1/19)
      source 2 source = (674/361 : ℂ) := by
  rw [impulseKernel_second_center _ _ source (infinite_neighbor_ne_self source)]
  norm_num

end
end Huygens
