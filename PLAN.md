# Huygens derivation gates

## Authority and prior results

- Canonical V3.7/v40.5 action: C19Core at
  `0604380407f4bf6806e378802ae226bcc0826383`. The native site state is
  complex Ψ and χ; C19 bonds have six face and twelve edge directions.
- `LeanDirac.C19Lattice`, `c19Bond`, `c19Weight`, and
  `LeanGauge.advance` are the exact geometry and centered update to reuse.
- Maxwell owner result at workspace pin
  `9bd9bd764eb1b6edd9339b5c1c73b6f474fdb491` establishes a prepared
  single-wave massless family and measured continuum Maxwell fields. Its
  `LeanEinstein.Wave.radiation` theorem does not cover arbitrary localized
  superpositions or a sharp spherical wavefront.
- Young and DarkMatter have finite-propagation and retarded-response results
  on selected histories. Those are reuse candidates, not proof of a Huygens
  limit. Compare their exact hypotheses before importing them.
- Workspace discovery `c19.py before` failed on an unrelated missing
  `LeanHiggsSelfCouplingDerivation` checkout previously and now on missing
  `C19DeterministicRuntime`. These are coverage gaps; no novelty claim follows
  from either failed scan. The closest pinned C19Core declarations were read
  directly and their applications compiled in this consumer.
- `C19Core.CoarseGraining.polarized_history_exact` and
  `polarized_native_step_derivative` at Core
  `0604380407f4bf6806e378802ae226bcc0826383` provide the occupied exact
  history and the full polarized first variation. `LeanHuygensDerivation`
  specializes those declarations without changing the action. The remaining
  implication is localized occupied evolution in the co-rotating clock frame.
  Next, apply `polarized_native_step_derivative` to an arbitrary localized
  transverse χ disturbance on every layer of the exact occupied history;
  prove the Ψ and longitudinal χ variations vanish and the transverse
  variation closes. This is a tangent statement, not nonlinear packet
  existence or a sharp continuum support result.
- Young's `Causality.causal_box` proves exact finite-box dependence of the
  full native action history. Reuse its statement or method with the exact
  registered assumptions; it is not a sharp Huygens support theorem.

## Required handoffs

1. **Native locality:** formalize the scalar C19 link stencil as a readout of
   the canonical bond geometry and prove a one-step neighborhood dependence.
   The scalar recurrence is labeled as a candidate massless tangent until a
   compiled action-to-tangent bridge is supplied.
2. **Action bridge:** derive the relevant massless tangent from the full
   reciprocal Ψ–χ centered update. Identify precisely which occupied or
   vacuum background supports it. No free wave equation may be inserted as an
   independent governing law.
3. **Localized kernel:** construct its three-dimensional retarded impulse
   response and prove finite propagation. Test and document the interior
   lattice tail; sharp Huygens behavior is not assumed at finite spacing.
4. **Fixed-scale refinement:** hold source size, observer distance, wavelength
   band and physical time fixed. Prove convergence of the retarded kernel and
   its wave-built readout to the three-dimensional continuum wave solution.
5. **Sharp continuum front:** use the derived limit to prove the Kirchhoff
   spherical-mean formula or an equivalent support theorem for compact data.
   Existing general wave-equation formalizations may supply mathematics only
   after the C19 convergence bridge is proved.
6. **Maxwell transfer and red team:** apply the result to the matching
   transverse Maxwell packet sector. Check polarization, zero modes,
   anisotropy, time alignment, and whether nonlinear superposition prevents a
   statement about full live v40.5 histories. Run the guarded owner verifier.

## Claim boundary

The target is a sharp **continuum** propagation theorem for a derived
massless sector, plus an explicit native error or tail statement. Exact sharp
Huygens propagation on the finite lattice, arbitrary nonlinear light packets,
physical photons, and observations are outside the claim unless separately
proved. A finite-speed bound alone does not close the project.

## Current status

- Gate 1 passes: `Locality.lean` proves the scalar C19 bond stencil is local.
- Gate 2 has a verified vacuum control: `VacuumTangent.lean` uses C19Core's
  exact derivative of the complete reciprocal update to obtain a massless
  transverse χ tangent and its action-fixed `-2` link coefficient. The
  occupied-background and localized-wave implications remain open.
- Gate 3 has a verified finite-propagation handoff:
  `FinitePropagation.lean` proves a past-cone agreement theorem and a
  zero-signal theorem for the action-derived transverse tangent.
  `ImpulseKernel.lean` defines its retarded point response and proves
  graph-cone support. `FiniteTail.lean` proves the finite-spacing interior
  response at the launch site is 674/361 after two updates on the infinite
  C19 lattice. Quantitative fixed-scale kernel convergence is still open.
  Young's full-action finite-box result is an independent comparison.
- Gate 4 has a verified spatial consistency ingredient:
  `ContinuumSymbol.lean` rescales C19Core's exact Fourier symbol and bounds
  its difference from the isotropic quadratic symbol at fixed momentum by
  `40 ε² radius⁴`. Temporal stability, kernel convergence and a fixed-scale
  wave-built readout remain open.
- Gates 5–6 are open. A sharp continuum front requires the full kernel
  convergence theorem and a matching wave-built readout.
- `OccupiedReference.lean` supplies an exact homogeneous occupied solution
  with Ψ density 1 and χ density 360. Its zero-layer transverse χ variation
  has onsite coefficient equal to that history's transverse clock rate and
  spatial coefficient 362/361. This is not yet a rotating-frame evolution or
  a localized solution; full Ψ/χ coupling, time stability, and the measured
  kernel limit remain open.
- `OccupiedTangent.lean` now specializes the full first variation at every
  layer and proves that an arbitrary transverse spatial profile has zero
  first-order force in the Ψ and longitudinal χ channels. Its own centered
  update closes. Red-team finding: the occupied density-1 reference has a
  nonzero onsite multiplier, so a clock-rate match alone does not make it a
  massless wave. Next test the action-derived cancellation condition
  `p = -calibrationWell 360` on a prepared occupied state, with the physical
  selection of that state explicitly open. Workspace discovery remains
  blocked on the unrelated absent `C19DeterministicRuntime` checkout; the
  pinned Core 0604380 declarations and compiled consumer applications are
  the current direct evidence.
- `OccupiedMassless.lean` derives the prepared cancellation population
  `p = -calibrationWell 360 = 3/19^8 > 0`. The homogeneous Ψ/χ history is an
  exact solution of the same action. For arbitrary transverse spatial
  disturbances on every layer, the complete update has a closed massless
  first variation, with zero first-order force in the other two channels.
  This is a specially selected background, not dynamically selected by the
  action. No finite-amplitude localized solution is proved.
- `OccupiedKernel.lean` proves that this occupied massless tangent equals the
  earlier tangent after the action-fixed tick rescaling, and transfers its
  graph-cone support theorem. Its fixed-momentum spatial error inherits the
  factor `1+p/361`. This is not a fixed-physical-scale kernel convergence
  theorem. `massless_occupied_reference_at_exact` now supplies an exact
  history for arbitrary native ticks within the centered-clock stability
  condition; wave-built clocks and rulers, uniform stability through time
  and spatial refinement, and a source normalization are next. Only after those
  handoffs may a sharp continuum shell theorem be claimed.
