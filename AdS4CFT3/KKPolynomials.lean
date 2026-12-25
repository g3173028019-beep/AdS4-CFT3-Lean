import AdS4CFT3.GeometricCasimir
import AdS4CFT3.ProductWave

/-! # Actual 11-dimensional scalar probe modes from harmonic polynomials
We pass the round-sphere divergence through any real polarization, then use
the proved equality to the angular Casimir. No geometric eigenvalue condition
on the internal mode is assumed. -/
noncomputable section
namespace AdS4CFT3.KKPolynomials
open FluxForms SphereChartGeneral ProductCurvature ProductWave AngularCasimir

private theorem projection_deriv {f : ℝ → ℂ} {c : ℂ} (l : ℂ →L[ℝ] ℝ) (h : HasDerivAt f c 0) :
    deriv (fun t => l (f t)) 0 = l (deriv f 0) := by
  rw [h.deriv]; exact (l.hasFDerivAt.comp_hasDerivAt 0 h).deriv

private theorem projection_mul (l : ℂ →L[ℝ] ℝ) (r : ℝ) (w : ℂ) : l ((r:ℂ)*w) = r*l w :=
  l.map_smul r w

private theorem projection_div (l : ℂ →L[ℝ] ℝ) (w : ℂ) (r : ℝ) : l (w/(r:ℂ)) = l w/r := by
  rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv, projection_mul, div_eq_mul_inv, mul_comm]

theorem angular_real_component {m} (p : P (Fin ((m+2)+1))) (l : ℂ →L[ℝ] ℝ) (y : Coord (m+2)) :
    angularLaplacian (fun z => l (restrict p z)) y = l (lapC (restrict p) y) := by
  have hinner (z : Coord (m+2)) (i : Fin (m+2)) :
      directional (fun w => l (restrict p w)) z i = l (directionalC (restrict p) z i) :=
    projection_deriv l (restrict_direction p z i)
  have houter (i : Fin (m+2)) : directional (fun z => B z^m * l (directionalC (restrict p) z i)) y i =
      l (directionalC (fun z => (B z^m : ℝ)*directionalC (restrict p) z i) y i) := by
    simp_rw [←projection_mul]
    exact projection_deriv l (weighted_restrict_direction p y i)
  simp only [angularLaplacian,hinner,houter,lapC,projection_div,map_sum]

theorem unit_lap (u : Coord 7 → ℝ) (y : Coord 7) : lap7 1 u y = angularLaplacian (m:=5) u y := by
  have hs (z : Coord 7) : internalScale 1 z = B z := by simp [internalScale,B,q]
  have hw (z : Coord 7) (i : Fin 7) : v7 1 z*inv7 1 z i = B z^5 := by
    simp [v7,inv7,ClassicalSolution.sphereI,hs]; field_simp [(B_pos z).ne']
  unfold lap7 divN angularLaplacian
  simp only [hw]
  rw [v7,hs]

theorem sphere7_eigen (d : ℕ) (p : P (Fin 8)) (hh : flatLaplacian p=0) (hd : p.IsHomogeneous d)
    (l : ℂ →L[ℝ] ℝ) (y : Coord 7) :
    lap7 1 (fun z => l (restrict p z)) y = -ABJM.angularEigenvalue d * l (restrict p y) := by
  rw [unit_lap, angular_real_component, geometric_harmonic_eigen (m:=5) d p hh hd]
  have h : -((d:ℂ)*(d+(((5:ℕ):ℂ)+2)-1)) = ((-ABJM.angularEigenvalue d : ℝ):ℂ) := by
    unfold ABJM.angularEigenvalue;push_cast;ring
  rw [h,projection_mul]

/-- For every real polarization of an ambient harmonic polynomial, the genuine
11d wave operator gives a massive AdS scalar and its standard root Δ₊. -/
theorem geometric_polynomial_KK (d : ℕ) (p : P (Fin 8)) (hh : flatLaplacian p=0)
    (hd : p.IsHomogeneous d) (l : ℂ →L[ℝ] ℝ) (L : ℝ) (hL : 0<L) (φ : Coord 4 → ℝ)
    (x : FluxForms.X) (hz : x.1 0≠0) :
    let Y := fun z : Coord 7 => l (restrict (n:=7) p z)
    wave11 L (2*L) (fun z => φ z.1*Y z.2) x =
      (wave4 L φ x.1 - ABJM.angularEigenvalue d/(2*L)^2*φ x.1)*Y x.2 ∧
    (3+(d:ℝ)/2)*((3+(d:ℝ)/2)-3) = L^2*(ABJM.angularEigenvalue d/(2*L)^2) :=
  KK_probe_dictionary L hL d φ (fun z : Coord 7 => l (restrict (n:=7) p z)) x hz
    (sphere7_eigen d p hh hd l x.2)

end AdS4CFT3.KKPolynomials
