/- Copyright (c) 2026 G. D. Partin. Released under the MIT license. -/
module

public import LeanHuygensDerivation.FinitePropagation

/-! The retarded impulse response of the action-derived transverse χ tangent.
Its graph-cone support is exact; a sharp spherical support limit is open. -/

@[expose] public section

namespace Huygens

open LeanDirac C19Core.CoarseGraining
noncomputable section

variable {Site : Type} [DecidableEq Site]

def pointPulse (source : Site) (x : Site) : ℂ :=
  if x = source then 1 else 0

/-- Zero first layer, unit impulse on the second layer, then the native
action-derived linear response. -/
def impulseKernel (g : C19Lattice Site) (h : ℝ) (source : Site) :
    ℕ → Site → ℂ :=
  tangentHistory g h (fun _ => 0) (pointPulse source)

@[simp] theorem impulseKernel_zero (g : C19Lattice Site) (h : ℝ)
    (source x : Site) : impulseKernel g h source 0 x = 0 := rfl

@[simp] theorem impulseKernel_one (g : C19Lattice Site) (h : ℝ)
    (source x : Site) : impulseKernel g h source 1 x = pointPulse source x := rfl

theorem impulseKernel_recurrence (g : C19Lattice Site) (h : ℝ)
    (source : Site) (n : ℕ) (x : Site) :
    impulseKernel g h source (n+2) x =
      tangentStep g h (impulseKernel g h source n)
        (impulseKernel g h source (n+1)) x := rfl

/-- The native impulse cannot arrive before the C19 graph cone reaches its
source. This does not prohibit a later interior tail. -/
theorem impulseKernel_outside_cone (g : C19Lattice Site) (h : ℝ)
    (source x : Site) (n : ℕ) (outside : ¬ reach g n x source) :
    impulseKernel g h source n x = 0 := by
  apply tangent_no_signal_outside_cone
  intro y hy
  constructor
  · rfl
  · simp only [pointPulse]
    split_ifs with he
    · exact False.elim (outside (he ▸ hy))
    · rfl

end
end Huygens
