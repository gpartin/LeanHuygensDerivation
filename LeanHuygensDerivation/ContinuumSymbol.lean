/- Copyright (c) 2026 G. D. Partin. Released under the MIT license. -/
module

public import LeanHuygensDerivation.ImpulseKernel
public import C19Core.Extensions.Stencil

/-! The spatial part of a fixed-scale continuum comparison. This is a
Fourier-symbol estimate, not convergence of the retarded impulse kernel. -/

@[expose] public section

namespace Huygens

open LeanDirac
noncomputable section

def scaledMomentum (ε : ℝ) (k : LatticeMomentum) : LatticeMomentum :=
  fun j => ε * k j

theorem scaled_quadratic_symbol (ε : ℝ) (k : LatticeMomentum) :
    c19QuadraticSymbol (scaledMomentum ε k) = ε^2 * c19QuadraticSymbol k := by
  unfold c19QuadraticSymbol scaledMomentum
  ring

/-- At fixed physical momentum, the action-derived C19 spatial symbol has
an O(ε²) normalized error. The coefficient and isotropic quadratic symbol
come from the native face/edge weights. -/
theorem fixed_scale_spatial_symbol (ε radius : ℝ) (k : LatticeMomentum)
    (hε : 0 < ε) (hr : 0 ≤ radius)
    (hk : ∀ j, |k j| ≤ radius)
    (hsmall : 2 * (ε * radius) ≤ 1) :
    |c19TransportSymbol (scaledMomentum ε k) / ε^2 -
      c19QuadraticSymbol k| ≤ 40 * ε^2 * radius^4 := by
  have hscaled (j : Fin 3) : |scaledMomentum ε k j| ≤ ε * radius := by
    rw [scaledMomentum, abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (hk j) hε.le
  have hb := c19_spatial_remainder_bound (scaledMomentum ε k)
    (ε * radius) (mul_nonneg hε.le hr) hscaled hsmall
  have hquad := scaled_quadratic_symbol ε k
  have hε2 : 0 < ε^2 := sq_pos_of_pos hε
  have hs : c19TransportSymbol (scaledMomentum ε k) =
      ε^2 * c19QuadraticSymbol k +
        c19SpatialRemainder (scaledMomentum ε k) := by
    rw [c19_symbol_exact_quadratic_plus_remainder, hquad]
  calc
    |c19TransportSymbol (scaledMomentum ε k) / ε^2 -
        c19QuadraticSymbol k| =
        |c19SpatialRemainder (scaledMomentum ε k)| / ε^2 := by
          rw [hs]
          have hid : (ε^2 * c19QuadraticSymbol k +
              c19SpatialRemainder (scaledMomentum ε k)) / ε^2 -
                c19QuadraticSymbol k =
              c19SpatialRemainder (scaledMomentum ε k) / ε^2 := by
            field_simp
            ring
          rw [hid, abs_div, abs_of_pos hε2]
    _ ≤ 40 * (ε * radius)^4 / ε^2 := by
      exact div_le_div_of_nonneg_right hb hε2.le
    _ = 40 * ε^2 * radius^4 := by
      field_simp

end
end Huygens
