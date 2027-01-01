/- Copyright (c) 2026 G. D. Partin. Released under the MIT license. -/
module

public import LeanHuygensDerivation.OccupiedReference

/-! Linearize an arbitrary transverse spatial disturbance around every layer
of the exact, dynamically occupied two-field reference. -/

@[expose] public section

namespace Huygens

open LeanDirac C19Core.CoarseGraining
noncomputable section

variable {Site : Type}

def occupiedMatterAmplitude (n : ℕ) : ℂ :=
  clockAmplitude 1 (1/19) (polarizedRates 1 360 0 0 0 0 0).psi n

def occupiedChiAmplitude (n : ℕ) : ℂ :=
  clockAmplitude 360 (1/19) (polarizedRates 1 360 0 0 0 0 0).probe n

/-- The amplitudes used below are the actual components of the exact live
reference, rather than parameters selected independently for the tangent. -/
theorem occupied_reference_components (n : ℕ) (i : Site) :
    ((occupiedReference n).psi i) 0 = occupiedMatterAmplitude n ∧
    ((occupiedReference n).chi i) 1 = occupiedChiAmplitude n ∧
    ((occupiedReference n).chi i) 2 = 0 := by
  simp [occupiedReference, occupiedMatterAmplitude, occupiedChiAmplitude,
    polarizedHistory, stateOfLayer, polarizedLayer, clockAmplitude]

theorem occupied_matter_norm (n : ℕ) :
    Complex.normSq (occupiedMatterAmplitude n) = 1 := by
  have h : 0 ≤ centeredPhaseRateSq (1/19)
      (polarizedRates 1 360 0 0 0 0 0).psi := by
    norm_num [centeredPhaseRateSq, polarizedRates]
  rw [occupiedMatterAmplitude, clock_norm _ _ _ n h]
  norm_num [Complex.normSq_ofReal]

theorem occupied_chi_norm (n : ℕ) :
    Complex.normSq (occupiedChiAmplitude n) = 360 := by
  have h : 0 ≤ centeredPhaseRateSq (1/19)
      (polarizedRates 1 360 0 0 0 0 0).probe := by
    norm_num [centeredPhaseRateSq, polarizedRates, calibrationWell]
  rw [occupiedChiAmplitude, clock_norm _ _ _ n h]
  norm_num [Complex.normSq_ofReal]

theorem rulerForce_const_mul (g : C19Lattice Site) (a : ℂ)
    (u : Site → ℂ) (i : Site) :
    spectralRulerForce g (fun j => a * u j) i =
      a * spectralRulerForce g u i := by
  simp only [spectralRulerForce, Complex.real_smul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- The other two polarized channels receive no first-order force from an
arbitrary transverse χ disturbance on the occupied reference. -/
theorem occupied_transverse_other_forces (g : C19Lattice Site)
    (n : ℕ) (u : Site → ℂ) (i : Site) :
    psiForceVariation g (fun _ => occupiedMatterAmplitude n)
      (fun _ => occupiedChiAmplitude n) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) u i = 0 ∧
    chiForceVariation g (fun _ => occupiedMatterAmplitude n)
      (fun _ => occupiedChiAmplitude n) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) u i = 0 := by
  simp [psiForceVariation, chiForceVariation, populationVariation,
    areaVariation, spectralRulerForce]

/-- The transverse tangent closes on any spatial profile at every layer of
the live occupied history. Its onsite frequency is the reference clock; its
spatial coefficient is action-fixed. This is not an exact nonlinear packet. -/
theorem occupied_transverse_force_all_layers (g : C19Lattice Site)
    (n : ℕ) (u : Site → ℂ) (i : Site) :
    chiForceVariation g (fun _ => occupiedMatterAmplitude n)
      (fun _ => 0) (fun _ => occupiedChiAmplitude n)
      (fun _ => 0) u (fun _ => 0) i =
      -((polarizedRates 1 360 0 0 0 0 0).reference : ℂ) * u i +
        (362/361 : ℂ) * spectralRulerForce g u i := by
  simp [chiForceVariation, populationVariation, areaVariation,
    occupied_matter_norm, occupied_chi_norm, polarizedRates]
  have hfun :
      ((fun _ : Site => (0 : ℂ)) * (fun _ => 0)) +
        (fun _ => occupiedMatterAmplitude n) * u =
      fun j => occupiedMatterAmplitude n * u j := by
    funext j
    simp
  rw [hfun, rulerForce_const_mul]
  have ha : star (occupiedMatterAmplitude n) * occupiedMatterAmplitude n = 1 := by
    have hm : star (occupiedMatterAmplitude n) * occupiedMatterAmplitude n =
        Complex.normSq (occupiedMatterAmplitude n) := by
      simpa [mul_comm] using Complex.mul_conj (occupiedMatterAmplitude n)
    rw [hm, occupied_matter_norm]
    norm_num
  simp only [starRingEnd_apply]
  rw [← mul_assoc (star (occupiedMatterAmplitude n))
    (occupiedMatterAmplitude n) (spectralRulerForce g u i), ha]
  ring_nf

/-- The exact reciprocal centered update has a closed transverse first
variation at every layer of the live occupied history. The input curves
may vary arbitrarily away from that reference layer. -/
theorem occupied_transverse_native_step_derivative [Fintype Site]
    (g : C19Lattice Site) (n : ℕ)
    {old now : Fin 3 → ℝ → Site → ℂ}
    {dold dnow : Fin 3 → Site → ℂ} {t : ℝ}
    (ho : ∀ k i, HasDerivAt (fun x => old k x i) (dold k i) t)
    (hn : ∀ k i, HasDerivAt (fun x => now k x i) (dnow k i) t)
    (hψ : now 0 t = fun _ => occupiedMatterAmplitude n)
    (hχ : now 1 t = fun _ => occupiedChiAmplitude n)
    (htrans : now 2 t = fun _ => 0)
    (hdψ : dnow 0 = fun _ => 0)
    (hdχ : dnow 1 = fun _ => 0)
    (i : Site) :
    HasDerivAt (fun x => (vectorLayer (LeanGauge.advance (1/19) (c19Bond g)
      (stateOfLayer (polarizedLayer (old 0 x) (old 1 x) (old 2 x)))
      (stateOfLayer (polarizedLayer (now 0 x) (now 1 x) (now 2 x)))) i).2 2)
      (scalarCenteredStep (1/19) (dold 2 i) (dnow 2 i)
        (-((polarizedRates 1 360 0 0 0 0 0).reference : ℂ) * dnow 2 i +
          (362/361 : ℂ) * spectralRulerForce g (dnow 2) i)) t := by
  have step := (polarized_native_step_derivative g (1/19) ho hn i).2.2
  dsimp only at step
  rw [hψ, hχ, htrans, hdψ, hdχ] at step
  simpa only [occupied_transverse_force_all_layers] using step

/-- The two unperturbed channels have zero first variation after the same
full native step. This verifies closure rather than just one force formula. -/
theorem occupied_other_native_step_derivatives [Fintype Site]
    (g : C19Lattice Site) (n : ℕ)
    {old now : Fin 3 → ℝ → Site → ℂ}
    {dold dnow : Fin 3 → Site → ℂ} {t : ℝ}
    (ho : ∀ k i, HasDerivAt (fun x => old k x i) (dold k i) t)
    (hn : ∀ k i, HasDerivAt (fun x => now k x i) (dnow k i) t)
    (hψ : now 0 t = fun _ => occupiedMatterAmplitude n)
    (hχ : now 1 t = fun _ => occupiedChiAmplitude n)
    (htrans : now 2 t = fun _ => 0)
    (hdψ : dnow 0 = fun _ => 0) (hdχ : dnow 1 = fun _ => 0)
    (hoψ : dold 0 = fun _ => 0) (hoχ : dold 1 = fun _ => 0)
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
  rw [hψ, hχ, htrans, hdψ, hdχ, hoψ] at hfirst
  rw [hψ, hχ, htrans, hdψ, hdχ, hoχ] at hsecond
  have hz := occupied_transverse_other_forces g n (dnow 2) i
  rw [hz.1] at hfirst
  rw [hz.2] at hsecond
  exact ⟨by simpa [scalarCenteredStep] using hfirst,
    by simpa [scalarCenteredStep] using hsecond⟩

end
end Huygens
