/- Copyright (c) 2026 G. D. Partin. Released under the MIT license. -/
module

public import C19Core.Geometry

/-! The first native handoff: one C19 link stencil reads only the center
and its eighteen face/edge neighbors. This is a geometric statement, not a
claim that an independently imposed scalar equation governs full V3.7 light. -/

@[expose] public section

namespace Huygens

open LeanDirac

noncomputable section

variable {Site : Type}

/-- The scalar link stencil induced by the canonical directed C19 geometry. -/
def linkStencil (g : C19Lattice Site) (u : Site → ℂ) (x : Site) : ℂ :=
  ∑ d : C19Neighbor, (c19Weight d : ℂ) * (u x - u (g.neighbor x d))

/-- Agreement at a site and its C19 neighbors determines its stencil value. -/
theorem linkStencil_eq_of_local_agreement (g : C19Lattice Site)
    (u v : Site → ℂ) (x : Site)
    (hx : u x = v x)
    (hn : ∀ d, u (g.neighbor x d) = v (g.neighbor x d)) :
    linkStencil g u x = linkStencil g v x := by
  simp [linkStencil, hx, hn]

/-- A field absent from the complete local neighborhood has zero link force. -/
theorem linkStencil_zero_of_local_zero (g : C19Lattice Site)
    (u : Site → ℂ) (x : Site)
    (hx : u x = 0)
    (hn : ∀ d, u (g.neighbor x d) = 0) :
    linkStencil g u x = 0 := by
  simp [linkStencil, hx, hn]

/-- The canonical C19 bonds give the same scalar stencil when read as
weighted source-minus-target differences. -/
theorem linkStencil_eq_bond_sum (g : C19Lattice Site)
    (u : Site → ℂ) (x : Site) :
    linkStencil g u x =
      ∑ d : C19Neighbor,
        ((c19Bond g (x, d)).weight : ℂ) *
          (u (c19Bond g (x, d)).source -
            u (c19Bond g (x, d)).target) := by
  rfl

end
end Huygens
