/- Copyright (c) 2026 G. D. Partin. Released under the MIT license. -/
module

public import LeanHuygensDerivation.OccupiedTangent

/-! A prepared, nonempty-matter background that cancels the transverse
onsite tangent multiplier by the exact V3.7 well. No dynamic selection of
this background is asserted. -/

@[expose] public section

namespace Huygens

open LeanDirac C19Core.CoarseGraining
noncomputable section

variable {Site : Type} [Fintype Site]

def masslessPopulation : ℝ := -calibrationWell 360

def masslessRates : PolarizedRates :=
  polarizedRates masslessPopulation 360 0 0 0 0 0

def masslessOccupiedReference : ℕ → State Site :=
  polarizedHistory (fun _ => 1) (fun _ => 1) (fun _ => 1)
    masslessPopulation 360 0 (1/19) masslessRates

def masslessOccupiedReferenceAt (h : ℝ) : ℕ → State Site :=
  polarizedHistory (fun _ => 1) (fun _ => 1) (fun _ => 1)
    masslessPopulation 360 0 h masslessRates

theorem massless_population_positive : 0 < masslessPopulation := by
  norm_num [masslessPopulation, calibrationWell]

theorem massless_reference_rate_zero : masslessRates.reference = 0 := by
  norm_num [masslessRates, masslessPopulation, polarizedRates, calibrationWell]

/-- Both fields are present, and the whole homogeneous reference solves the
complete reciprocal centered action update. The very small matter density
was derived by the cancellation equation, not by a measured input. -/
theorem massless_occupied_reference_exact (g : C19Lattice Site) (n : ℕ) :
    LeanGauge.advance (1/19) (c19Bond g)
      (masslessOccupiedReference n) (masslessOccupiedReference (n+1)) =
        masslessOccupiedReference (n+2) := by
  unfold masslessOccupiedReference masslessRates
  apply polarized_history_exact g (fun _ => 1) (fun _ => 1) (fun _ => 1)
    masslessPopulation 360 0 0 0 0 0 (1/19)
  all_goals norm_num [spectralRulerForce, masslessPopulation,
    polarizedRates, centeredPhaseRateSq, calibrationWell]

/-- The same action-derived occupied state persists for any native tick
inside its explicit centered-clock stability range. This supplies a time
refinement family; a fixed-scale kernel convergence theorem remains open. -/
theorem massless_occupied_reference_at_exact (g : C19Lattice Site) (h : ℝ)
    (hclock : 0 ≤ centeredPhaseRateSq h masslessRates.psi) (n : ℕ) :
    LeanGauge.advance h (c19Bond g)
      (masslessOccupiedReferenceAt h n) (masslessOccupiedReferenceAt h (n+1)) =
        masslessOccupiedReferenceAt h (n+2) := by
  unfold masslessOccupiedReferenceAt masslessRates
  apply polarized_history_exact g (fun _ => 1) (fun _ => 1) (fun _ => 1)
    masslessPopulation 360 0 0 0 0 0 h
  all_goals first
    | norm_num [spectralRulerForce, masslessPopulation,
        polarizedRates, centeredPhaseRateSq, calibrationWell]
  norm_num [masslessRates, masslessPopulation, polarizedRates,
    calibrationWell, centeredPhaseRateSq] at hclock
  nlinarith [hclock]

def masslessMatterAmplitude (n : ℕ) : ℂ :=
  clockAmplitude masslessPopulation (1/19) masslessRates.psi n

def masslessChiAmplitude (n : ℕ) : ℂ :=
  clockAmplitude 360 (1/19) masslessRates.probe n

omit [Fintype Site] in
theorem massless_reference_components (n : ℕ) (i : Site) :
    ((masslessOccupiedReference n).psi i) 0 = masslessMatterAmplitude n ∧
    ((masslessOccupiedReference n).chi i) 1 = masslessChiAmplitude n ∧
    ((masslessOccupiedReference n).chi i) 2 = 0 := by
  simp [masslessOccupiedReference, masslessMatterAmplitude, masslessChiAmplitude,
    polarizedHistory, stateOfLayer, polarizedLayer, clockAmplitude]

theorem massless_matter_norm (n : ℕ) :
    Complex.normSq (masslessMatterAmplitude n) = masslessPopulation := by
  have h : 0 ≤ centeredPhaseRateSq (1/19) masslessRates.psi := by
    norm_num [centeredPhaseRateSq, masslessRates, masslessPopulation,
      polarizedRates, calibrationWell]
  rw [masslessMatterAmplitude, clock_norm _ _ _ n h]
  simpa only [Complex.normSq_ofReal, pow_two] using
    Real.sq_sqrt (le_of_lt massless_population_positive)

theorem massless_chi_norm (n : ℕ) :
    Complex.normSq (masslessChiAmplitude n) = 360 := by
  have h : 0 ≤ centeredPhaseRateSq (1/19) masslessRates.probe := by
    norm_num [centeredPhaseRateSq, masslessRates, masslessPopulation,
      polarizedRates, calibrationWell]
  rw [masslessChiAmplitude, clock_norm _ _ _ n h]
  norm_num [Complex.normSq_ofReal]

omit [Fintype Site] in
/-- The cancellation state has a genuine action-derived massless transverse
first variation on every occupied layer, with nonzero spatial coupling. -/
theorem massless_occupied_transverse_force (g : C19Lattice Site)
    (n : ℕ) (u : Site → ℂ) (i : Site) :
    chiForceVariation g (fun _ => masslessMatterAmplitude n)
      (fun _ => 0) (fun _ => masslessChiAmplitude n)
      (fun _ => 0) u (fun _ => 0) i =
      (1 + masslessPopulation/361 : ℂ) * spectralRulerForce g u i := by
  simp [chiForceVariation, populationVariation, areaVariation,
    massless_matter_norm, massless_chi_norm]
  have hfun :
      ((fun _ : Site => (0 : ℂ)) * (fun _ => 0)) +
        (fun _ => masslessMatterAmplitude n) * u =
      fun j => masslessMatterAmplitude n * u j := by
    funext j
    simp
  rw [hfun, rulerForce_const_mul]
  have ha : star (masslessMatterAmplitude n) * masslessMatterAmplitude n =
      (masslessPopulation : ℂ) := by
    have hm : star (masslessMatterAmplitude n) * masslessMatterAmplitude n =
        (Complex.normSq (masslessMatterAmplitude n) : ℂ) := by
      simpa [mul_comm] using Complex.mul_conj (masslessMatterAmplitude n)
    rw [hm, massless_matter_norm]
  simp only [starRingEnd_apply]
  rw [← mul_assoc (star (masslessMatterAmplitude n))
    (masslessMatterAmplitude n) (spectralRulerForce g u i), ha]
  have hrate : masslessPopulation + calibrationWell 360 = 0 := by
    simp [masslessPopulation]
  rw [show (masslessPopulation + calibrationWell 360 : ℂ) = 0 by
    exact_mod_cast hrate]
  ring_nf

omit [Fintype Site] in
theorem massless_other_forces (g : C19Lattice Site)
    (n : ℕ) (u : Site → ℂ) (i : Site) :
    psiForceVariation g (fun _ => masslessMatterAmplitude n)
      (fun _ => masslessChiAmplitude n) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) u i = 0 ∧
    chiForceVariation g (fun _ => masslessMatterAmplitude n)
      (fun _ => masslessChiAmplitude n) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) u i = 0 := by
  simp [psiForceVariation, chiForceVariation, populationVariation,
    areaVariation, spectralRulerForce]

/-- Exact full-action linearization at any layer of the occupied cancellation
state. An arbitrary transverse spatial profile follows a massless centered
stencil; the other two first-order forces vanish. No nonlinear localized
solution or dynamic selection of the cancellation state is assumed. -/
theorem massless_occupied_native_step_derivative (g : C19Lattice Site)
    (n : ℕ) {old now : Fin 3 → ℝ → Site → ℂ}
    {dold dnow : Fin 3 → Site → ℂ} {t : ℝ}
    (ho : ∀ k i, HasDerivAt (fun x => old k x i) (dold k i) t)
    (hn : ∀ k i, HasDerivAt (fun x => now k x i) (dnow k i) t)
    (hpsi : now 0 t = fun _ => masslessMatterAmplitude n)
    (hchi : now 1 t = fun _ => masslessChiAmplitude n)
    (htrans : now 2 t = fun _ => 0)
    (hdpsi : dnow 0 = fun _ => 0) (hdchi : dnow 1 = fun _ => 0)
    (i : Site) :
    HasDerivAt (fun x => (vectorLayer (LeanGauge.advance (1/19) (c19Bond g)
      (stateOfLayer (polarizedLayer (old 0 x) (old 1 x) (old 2 x)))
      (stateOfLayer (polarizedLayer (now 0 x) (now 1 x) (now 2 x)))) i).2 2)
      (scalarCenteredStep (1/19) (dold 2 i) (dnow 2 i)
        ((1 + masslessPopulation/361 : ℂ) *
          spectralRulerForce g (dnow 2) i)) t := by
  have step := (polarized_native_step_derivative g (1/19) ho hn i).2.2
  dsimp only at step
  rw [hpsi, hchi, htrans, hdpsi, hdchi] at step
  simpa only [massless_occupied_transverse_force] using step

/-- Zero transverse-to-matter and transverse-to-longitudinal transfer at
first order holds for the same complete action step. -/
theorem massless_occupied_other_step_derivatives (g : C19Lattice Site)
    (n : ℕ) {old now : Fin 3 → ℝ → Site → ℂ}
    {dold dnow : Fin 3 → Site → ℂ} {t : ℝ}
    (ho : ∀ k i, HasDerivAt (fun x => old k x i) (dold k i) t)
    (hn : ∀ k i, HasDerivAt (fun x => now k x i) (dnow k i) t)
    (hpsi : now 0 t = fun _ => masslessMatterAmplitude n)
    (hchi : now 1 t = fun _ => masslessChiAmplitude n)
    (htrans : now 2 t = fun _ => 0)
    (hdpsi : dnow 0 = fun _ => 0) (hdchi : dnow 1 = fun _ => 0)
    (hopsi : dold 0 = fun _ => 0) (hochi : dold 1 = fun _ => 0)
    (i : Site) :
    HasDerivAt (fun x => (vectorLayer (LeanGauge.advance (1/19) (c19Bond g)
      (stateOfLayer (polarizedLayer (old 0 x) (old 1 x) (old 2 x)))
      (stateOfLayer (polarizedLayer (now 0 x) (now 1 x) (now 2 x)))) i).1 0)
      0 t ∧
    HasDerivAt (fun x => (vectorLayer (LeanGauge.advance (1/19) (c19Bond g)
      (stateOfLayer (polarizedLayer (old 0 x) (old 1 x) (old 2 x)))
      (stateOfLayer (polarizedLayer (now 0 x) (now 1 x) (now 2 x)))) i).2 1)
      0 t := by
  obtain ⟨hfirst, hsecond, _⟩ :=
    polarized_native_step_derivative g (1/19) ho hn i
  dsimp only at hfirst hsecond
  rw [hpsi, hchi, htrans, hdpsi, hdchi, hopsi] at hfirst
  rw [hpsi, hchi, htrans, hdpsi, hdchi, hochi] at hsecond
  have hz := massless_other_forces g n (dnow 2) i
  rw [hz.1] at hfirst
  rw [hz.2] at hsecond
  exact ⟨by simpa [scalarCenteredStep] using hfirst,
    by simpa [scalarCenteredStep] using hsecond⟩

end
end Huygens
