/- Copyright (c) 2026 G. D. Partin. Released under the MIT license. -/
module

public import LeanHuygensDerivation.FiniteTail

/-! A dynamically occupied reference for testing whether the transverse
vacuum tangent survives when Ψ and χ both evolve. -/

@[expose] public section

namespace Huygens

open LeanDirac C19Core.CoarseGraining
noncomputable section

variable {Site : Type} [Fintype Site]

def occupiedReference : ℕ → State Site :=
  polarizedHistory (fun _ => 1) (fun _ => 1) (fun _ => 1)
    1 360 0 (1/19) (polarizedRates 1 360 0 0 0 0 0)

/-- Both native fields are live, χ has density below 19², and the whole
homogeneous history obeys the exact reciprocal centered action update. -/
theorem occupied_reference_exact (g : C19Lattice Site) (n : ℕ) :
    LeanGauge.advance (1/19) (c19Bond g)
      (occupiedReference n) (occupiedReference (n+1)) =
        occupiedReference (n+2) := by
  unfold occupiedReference
  apply polarized_history_exact g (fun _ => 1) (fun _ => 1) (fun _ => 1)
    1 360 0 0 0 0 0 (1/19)
  all_goals norm_num [spectralRulerForce, polarizedRates,
    centeredPhaseRateSq, calibrationWell]

omit [Fintype Site] in
theorem occupied_reference_densities (n : ℕ) (i : Site) :
    density ((occupiedReference n).psi i) = 1 ∧
      density ((occupiedReference n).chi i) = 360 := by
  have hp : 0 ≤ centeredPhaseRateSq (1/19) (polarizedRates 1 360 0 0 0 0 0).psi := by
    norm_num [centeredPhaseRateSq, polarizedRates]
  have hc : 0 ≤ centeredPhaseRateSq (1/19) (polarizedRates 1 360 0 0 0 0 0).probe := by
    norm_num [centeredPhaseRateSq, polarizedRates, calibrationWell]
  simp [occupiedReference, polarizedHistory, stateOfLayer, polarizedLayer,
    density, Fin.sum_univ_three]
  simp only [one_div] at hp hc
  rw [clock_norm _ _ _ n hp, clock_norm _ _ _ n hc]
  norm_num [Complex.normSq_ofReal, clockAmplitude]

omit [Fintype Site] in
/-- At the zero layer of the exact occupied history, a transverse χ ripple
has an action-derived onsite clock term and an occupied spatial response.
This is a force variation, not yet a Huygens theorem for the live packet. -/
theorem occupied_transverse_force (g : C19Lattice Site) (u : Site → ℂ) (i : Site) :
    chiForceVariation g (fun _ => 1) (fun _ => 0)
      (fun _ => ((Real.sqrt 360 : ℝ) : ℂ))
      (fun _ => 0) u (fun _ => 0) i =
      -(1 + calibrationWell 360 : ℂ) * u i +
        (1 + 1/361 : ℂ) * spectralRulerForce g u i := by
  simp [chiForceVariation, populationVariation, areaVariation,
    Complex.normSq_ofReal, spectralRulerForce]
  ring_nf

omit [Fintype Site] in
/-- The same transverse response is explicitly attached to layer zero of
the exact occupied solution, rather than to a separately chosen state. -/
theorem occupied_reference_transverse_force (g : C19Lattice Site)
    (u : Site → ℂ) (i : Site) :
    chiForceVariation g (fun j => ((occupiedReference 0).psi j) 0)
      (fun j => ((occupiedReference 0).chi j) 2)
      (fun j => ((occupiedReference 0).chi j) 1)
      (fun _ => 0) u (fun _ => 0) i =
      -(1 + calibrationWell 360 : ℂ) * u i +
        (1 + 1/361 : ℂ) * spectralRulerForce g u i := by
  simpa [occupiedReference, polarizedHistory, stateOfLayer, polarizedLayer,
    clockAmplitude] using occupied_transverse_force g u i

omit [Fintype Site] in
/-- The onsite multiplier equals the transverse reference clock rate picked
by the exact occupied solution. The gradient coefficient is action-fixed. -/
theorem occupied_reference_clock_match (g : C19Lattice Site)
    (u : Site → ℂ) (i : Site) :
    chiForceVariation g (fun j => ((occupiedReference 0).psi j) 0)
      (fun j => ((occupiedReference 0).chi j) 2)
      (fun j => ((occupiedReference 0).chi j) 1)
      (fun _ => 0) u (fun _ => 0) i =
      -((polarizedRates 1 360 0 0 0 0 0).reference : ℂ) * u i +
        (362/361 : ℂ) * spectralRulerForce g u i := by
  rw [occupied_reference_transverse_force]
  simp only [polarizedRates]
  push_cast
  ring_nf

end
end Huygens
