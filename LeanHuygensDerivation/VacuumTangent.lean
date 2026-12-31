/- Copyright (c) 2026 G. D. Partin. Released under the MIT license. -/
module

public import C19Core.Extensions.CoarseGraining.AmplitudeTangent
public import LeanHuygensDerivation.Locality

/-! A diagnostic action-derived tangent on the empty-matter, uniform-χ
vacuum. This is not an occupied cosmological background or a nonlinear packet. -/

@[expose] public section

namespace Huygens

open LeanDirac C19Core.CoarseGraining
noncomputable section

variable {Site : Type}

def vacuumPsi : Site → ℂ := fun _ => 0
def vacuumChi : Site → ℂ := fun _ => 19

/-- The full V3.7 χ-force derivative, restricted to the uniform vacuum,
has no onsite restoring term. The spatial term is the canonical χ spring. -/
theorem vacuum_chi_tangent (g : C19Lattice Site) (u : Site → ℂ) (i : Site) :
    chiForceVariation g vacuumPsi vacuumChi vacuumPsi vacuumPsi u vacuumPsi i =
      spectralRulerForce g u i := by
  simp [chiForceVariation, vacuumPsi, vacuumChi, wellSlope, calibrationWell,
    populationVariation, areaVariation]
  norm_num

/-- The action-derived χ tangent is the C19 stencil, with its sign and
coefficient fixed by the original spring. -/
theorem vacuum_chi_tangent_eq_link (g : C19Lattice Site) (u : Site → ℂ) (i : Site) :
    chiForceVariation g vacuumPsi vacuumChi vacuumPsi vacuumPsi u vacuumPsi i =
      -2 * linkStencil g u i := by
  rw [vacuum_chi_tangent]
  simp [spectralRulerForce, linkStencil, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- The transverse χ component has the same massless first variation. -/
theorem vacuum_transverse_chi_tangent (g : C19Lattice Site) (u : Site → ℂ) (i : Site) :
    chiForceVariation g vacuumPsi vacuumPsi vacuumChi vacuumPsi u vacuumPsi i =
      -2 * linkStencil g u i := by
  rw [show chiForceVariation g vacuumPsi vacuumPsi vacuumChi vacuumPsi u vacuumPsi i =
      spectralRulerForce g u i by
        simp [chiForceVariation, vacuumPsi, vacuumChi, wellSlope, calibrationWell,
          populationVariation, areaVariation]
        norm_num]
  rw [← vacuum_chi_tangent_eq_link g u i, vacuum_chi_tangent]

/-- This is the derivative of the *complete reciprocal native step*,
not a separately postulated wave update. The assumptions identify the
uniform empty-matter reference layer and a transverse perturbation. -/
theorem vacuum_transverse_native_step_derivative [Fintype Site]
    (g : C19Lattice Site) (h : ℝ)
    {old now : Fin 3 → ℝ → Site → ℂ} {dold dnow : Fin 3 → Site → ℂ} {t : ℝ}
    (ho : ∀ k i, HasDerivAt (fun x => old k x i) (dold k i) t)
    (hn : ∀ k i, HasDerivAt (fun x => now k x i) (dnow k i) t)
    (ha : now 0 t = vacuumPsi) (hb : now 1 t = vacuumChi)
    (hc : now 2 t = vacuumPsi)
    (hda : dnow 0 = vacuumPsi) (hdb : dnow 1 = vacuumPsi)
    (i : Site) :
    HasDerivAt (fun x => (vectorLayer (LeanGauge.advance h (c19Bond g)
      (stateOfLayer (polarizedLayer (old 0 x) (old 1 x) (old 2 x)))
      (stateOfLayer (polarizedLayer (now 0 x) (now 1 x) (now 2 x)))) i).2 2)
      (scalarCenteredStep h (dold 2 i) (dnow 2 i)
        (-2 * linkStencil g (dnow 2) i)) t := by
  have step := (polarized_native_step_derivative g h ho hn i).2.2
  dsimp only at step
  rw [ha, hb, hc, hda, hdb] at step
  simpa only [vacuum_transverse_chi_tangent] using step

end
end Huygens
