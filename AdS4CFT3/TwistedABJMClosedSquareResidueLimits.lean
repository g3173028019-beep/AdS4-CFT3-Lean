import AdS4CFT3.TwistedABJMClosedSquareNormalizedDefects
/-! # Continuous genuine three-letter residues at isolated chiral defects
The normalized letters are continuous in the moving chemical
and relative holonomy parameters when the two denominator
fugacities are nonzero. At each specified singular edge of
an alternating square, the corresponding regular residue
retains only the other three letters and is continuous when
those letters stay regular at the limit. The exterior original
matter ratio also converges at every matter-regular limit. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset
variable {ι:Type*}{F:Filter ι}[NeBot F]

theorem moving_letter_defect_tendsto(Y:ι→Flavors)(r:ι→ℂ)(Y₀:Flavors)(r₀:ℂ)
    (ny:∀a,Y₀ a≠0)(HY:Tendsto Y F (𝓝 Y₀))(HR:Tendsto r F (𝓝 r₀))(a:Fin 4):
    Tendsto (fun t=>letterDefect (Y t) (r t) a) F (𝓝 (letterDefect Y₀ r₀ a)):=by
  have yt(a:Fin 4):Tendsto (fun t=>Y t a) F (𝓝 (Y₀ a)):=
    (continuous_apply a).continuousAt.tendsto.comp HY
  fin_cases a
  · exact tendsto_const_nhds.sub (HR.div (yt 0) (ny 0))
  · exact tendsto_const_nhds.sub (HR.div (yt 1) (ny 1))
  · exact tendsto_const_nhds.sub ((yt 2).mul HR)
  · exact tendsto_const_nhds.sub ((yt 3).mul HR)

theorem moving_square_residueA_tendsto(Y:ι→Flavors)(r:ι→ℂ)(Y₀:Flavors)(r₀:ℂ)
    (ny:∀a,Y₀ a≠0)(HY:Tendsto Y F (𝓝 Y₀))(HR:Tendsto r F (𝓝 r₀))
    (R:∀a:Fin 4,a≠2→letterDefect Y₀ r₀ a≠0):
    Tendsto (fun t=>squareResidueA (Y t) (r t)) F (𝓝 (squareResidueA Y₀ r₀)):=by
  have L:=moving_letter_defect_tendsto Y r Y₀ r₀ ny HY HR
  exact (L 3).div ((L 0).mul (L 1)) (mul_ne_zero (R 0 (by decide)) (R 1 (by decide)))

theorem moving_square_residueB_tendsto(Y:ι→Flavors)(r:ι→ℂ)(Y₀:Flavors)(r₀:ℂ)
    (ny:∀a,Y₀ a≠0)(HY:Tendsto Y F (𝓝 Y₀))(HR:Tendsto r F (𝓝 r₀))
    (R:∀a:Fin 4,a≠3→letterDefect Y₀ r₀ a≠0):
    Tendsto (fun t=>squareResidueB (Y t) (r t)) F (𝓝 (squareResidueB Y₀ r₀)):=by
  have L:=moving_letter_defect_tendsto Y r Y₀ r₀ ny HY HR
  exact (L 2).div ((L 0).mul (L 1)) (mul_ne_zero (R 0 (by decide)) (R 1 (by decide)))

theorem moving_square_residueC_tendsto(Y:ι→Flavors)(r:ι→ℂ)(Y₀:Flavors)(r₀:ℂ)
    (ny:∀a,Y₀ a≠0)(HY:Tendsto Y F (𝓝 Y₀))(HR:Tendsto r F (𝓝 r₀))
    (R:∀a:Fin 4,a≠0→letterDefect Y₀ r₀ a≠0):
    Tendsto (fun t=>squareResidueC (Y t) (r t)) F (𝓝 (squareResidueC Y₀ r₀)):=by
  have L:=moving_letter_defect_tendsto Y r Y₀ r₀ ny HY HR
  exact ((L 2).mul (L 3)).div (L 1) (R 1 (by decide))

theorem moving_square_residueD_tendsto(Y:ι→Flavors)(r:ι→ℂ)(Y₀:Flavors)(r₀:ℂ)
    (ny:∀a,Y₀ a≠0)(HY:Tendsto Y F (𝓝 Y₀))(HR:Tendsto r F (𝓝 r₀))
    (R:∀a:Fin 4,a≠1→letterDefect Y₀ r₀ a≠0):
    Tendsto (fun t=>squareResidueD (Y t) (r t)) F (𝓝 (squareResidueD Y₀ r₀)):=by
  have L:=moving_letter_defect_tendsto Y r Y₀ r₀ ny HY HR
  exact ((L 2).mul (L 3)).div (L 0) (R 0 (by decide))

theorem moving_square_exterior_matter_tendsto(Y:ι→Flavors)(x y:ι→ℂ)(Y₀:Flavors)(x₀ y₀:ℂ)
    (HY:Tendsto Y F (𝓝 Y₀))(HX:Tendsto x F (𝓝 x₀))(HZ:Tendsto y F (𝓝 y₀))
    (nx:x₀≠0)(R:regularEdge Y₀ x₀ y₀):
    Tendsto (fun t=>matter (Y t) (y t/x t)) F (𝓝 (matter Y₀ (y₀/x₀))):=by
  have H:=link_limit HY HX HZ R
  rw [homogeneousLink_is_actual Y₀ nx] at H
  exact H.congr' ((HX.eventually_ne nx).mono (fun t h=>homogeneousLink_is_actual (Y t) h))

theorem square_residueA_nonzero(Y:Flavors)(r:ℂ)(R:∀a:Fin 4,a≠2→letterDefect Y r a≠0):
    squareResidueA Y r≠0:=
  div_ne_zero (R 3 (by decide)) (mul_ne_zero (R 0 (by decide)) (R 1 (by decide)))
theorem square_residueB_nonzero(Y:Flavors)(r:ℂ)(R:∀a:Fin 4,a≠3→letterDefect Y r a≠0):
    squareResidueB Y r≠0:=
  div_ne_zero (R 2 (by decide)) (mul_ne_zero (R 0 (by decide)) (R 1 (by decide)))
theorem square_residueC_nonzero(Y:Flavors)(r:ℂ)(R:∀a:Fin 4,a≠0→letterDefect Y r a≠0):
    squareResidueC Y r≠0:=
  div_ne_zero (mul_ne_zero (R 2 (by decide)) (R 3 (by decide))) (R 1 (by decide))
theorem square_residueD_nonzero(Y:Flavors)(r:ℂ)(R:∀a:Fin 4,a≠1→letterDefect Y r a≠0):
    squareResidueD Y r≠0:=
  div_ne_zero (mul_ne_zero (R 2 (by decide)) (R 3 (by decide))) (R 0 (by decide))

#print axioms moving_square_exterior_matter_tendsto
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
