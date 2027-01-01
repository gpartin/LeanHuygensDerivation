import LeanHuygensDerivation

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if Name.isPrefixOf `LeanHuygensDerivation mod then
      logInfo m!"AUDITED_MODULE {mod}"
      for decl in env.header.moduleData[i]!.constNames do
        let some info := env.find? decl | throwError "Missing declaration {decl}"
        if info.isUnsafe then throwError "Unsafe production declaration {decl}"
        for ax in ← Lean.collectAxioms decl do
          unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
            throwError "Unexpected axiom {ax} in {decl}"
  logInfo "C19_HUYGENS_AUDIT_PASS"

#check Huygens.linkStencil_eq_of_local_agreement
#check Huygens.linkStencil_zero_of_local_zero
#check Huygens.linkStencil_eq_bond_sum
#check Huygens.vacuum_chi_tangent
#check Huygens.vacuum_chi_tangent_eq_link
#check Huygens.vacuum_transverse_chi_tangent
#check Huygens.vacuum_transverse_native_step_derivative
#check Huygens.tangent_history_local
#check Huygens.tangent_no_signal_outside_cone
#check Huygens.impulseKernel_outside_cone
#check Huygens.fixed_scale_spatial_symbol
#check Huygens.infinite_impulse_second_center
#check Huygens.occupied_reference_exact
#check Huygens.occupied_reference_densities
#check Huygens.occupied_transverse_force
#check Huygens.occupied_reference_transverse_force
#check Huygens.occupied_reference_clock_match
#check Huygens.occupied_reference_components
#check Huygens.occupied_transverse_other_forces
#check Huygens.occupied_transverse_force_all_layers
#check Huygens.occupied_transverse_native_step_derivative
#check Huygens.occupied_other_native_step_derivatives
#check Huygens.massless_occupied_reference_exact
#check Huygens.massless_occupied_transverse_force
#check Huygens.massless_occupied_native_step_derivative
#check Huygens.massless_occupied_other_step_derivatives
#check Huygens.occupied_tangent_retimed
#check Huygens.occupied_kernel_outside_cone
#check Huygens.occupied_fixed_scale_symbol
#check Huygens.massless_occupied_reference_at_exact
#print axioms Huygens.linkStencil_eq_of_local_agreement
#print axioms Huygens.linkStencil_zero_of_local_zero
#print axioms Huygens.linkStencil_eq_bond_sum
#print axioms Huygens.vacuum_chi_tangent
#print axioms Huygens.vacuum_chi_tangent_eq_link
#print axioms Huygens.vacuum_transverse_chi_tangent
#print axioms Huygens.vacuum_transverse_native_step_derivative
#print axioms Huygens.tangent_history_local
#print axioms Huygens.tangent_no_signal_outside_cone
#print axioms Huygens.impulseKernel_outside_cone
#print axioms Huygens.fixed_scale_spatial_symbol
#print axioms Huygens.infinite_impulse_second_center
#print axioms Huygens.occupied_reference_exact
#print axioms Huygens.occupied_reference_densities
#print axioms Huygens.occupied_transverse_force
#print axioms Huygens.occupied_reference_transverse_force
#print axioms Huygens.occupied_reference_clock_match
#print axioms Huygens.occupied_reference_components
#print axioms Huygens.occupied_transverse_other_forces
#print axioms Huygens.occupied_transverse_force_all_layers
#print axioms Huygens.occupied_transverse_native_step_derivative
#print axioms Huygens.occupied_other_native_step_derivatives
#print axioms Huygens.massless_occupied_reference_exact
#print axioms Huygens.massless_occupied_transverse_force
#print axioms Huygens.massless_occupied_native_step_derivative
#print axioms Huygens.massless_occupied_other_step_derivatives
#print axioms Huygens.occupied_tangent_retimed
#print axioms Huygens.occupied_kernel_outside_cone
#print axioms Huygens.occupied_fixed_scale_symbol
#print axioms Huygens.massless_occupied_reference_at_exact
