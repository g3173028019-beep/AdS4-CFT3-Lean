import AdS4CFT3.KKPolynomials
import AdS4CFT3.LensCover

/-! The same downstairs functions counted in `ABJM.totalLensRestriction` now
obey the actual geometric eigen-equation in the stereographic lifts and solve
the internal part of the eleven-dimensional scalar probe equation. A chart
can use any ordering of the real/imaginary coordinates. -/
noncomputable section
namespace AdS4CFT3.LensHarmonicModes
open MvPolynomial FluxForms SphereChartGeneral KKPolynomials ProductWave

abbrev Frame := ABJM.RealEight ≃ Fin 8

def standardFrame : Frame := Fintype.equivOfCardEq (by simp [ABJM.RealEight])

def complexChart (e : Frame) (y : Coord 7) : ABJM.C4 := fun j =>
  ⟨position y (e (false,j)), position y (e (true,j))⟩

theorem real_coords_chart (e : Frame) (y : Coord 7) :
    ABJM.realCoords (complexChart e y) = fun i => (position y (e i) : ℂ) := by
  funext ⟨b,i⟩;cases b <;> rfl

theorem norm_complex_chart (e : Frame) (y : Coord 7) : ‖WithLp.toLp 2 (complexChart e y)‖=1 := by
  let v : Gravity.Transverse := WithLp.toLp 2 (complexChart e y)
  have h := (e.sum_comp (fun a : Fin 8 => position y a^2)).trans (position_unit y)
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at h
  have h1 : ‖v‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [v,Complex.sq_norm,Complex.normSq_apply,complexChart,←pow_two,
      Finset.sum_add_distrib]
    linarith only [h]
  nlinarith only [h1,norm_nonneg v]

def sphereChart (e : Frame) (y : Coord 7) : Gravity.SevenSphere :=
  ⟨WithLp.toLp 2 (complexChart e y), mem_sphere_zero_iff_norm.mpr (norm_complex_chart e y)⟩

def lensChart (k : ℕ) (e : Frame) (y : Coord 7) : Gravity.Lens k := LensCover.projection k (sphereChart e y)

theorem flat_rename {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (p : AngularCasimir.P ι) :
    AngularCasimir.flatLaplacian (rename e p) = rename e (AngularCasimir.flatLaplacian p) := by
  simp only [AngularCasimir.flatLaplacian,map_sum]
  rw [← e.sum_comp (fun i => pderiv i (pderiv i (rename e p)))]
  simp only [pderiv_rename e.injective]

def lifted (e : Frame) (p : ABJM.MixedPolynomial) : AngularCasimir.P (Fin 8) := rename e (ABJM.mixedLift p)

theorem same_function (k d : ℕ) (p : ABJM.totalModes k d) (e : Frame) (y : Coord 7) :
    restrict (lifted e p.val) y = ABJM.totalLensRestriction k d p (lensChart k e y) := by
  unfold restrict lifted
  rw [eval_rename]
  change eval (fun i => (position y (e i):ℂ)) (ABJM.mixedLift p.val) = ABJM.mixedEval (complexChart e y) p.val
  rw [←real_coords_chart,ABJM.eval_mixedLift_realCoords]

theorem lifted_harmonic (k d : ℕ) (p : ABJM.totalModes k d) (e : Frame) :
    AngularCasimir.flatLaplacian (lifted e p.val)=0 ∧ (lifted e p.val).IsHomogeneous d := by
  obtain ⟨hd,ht,_⟩ := (ABJM.mem_totalModes p.val).mp p.property
  constructor
  · unfold lifted; rw [flat_rename]
    change rename e (ABJM.flatLaplacian (ABJM.mixedLift p.val)) = 0
    rw [ABJM.mixed_laplacian_intertwines,ht,map_zero,mul_zero,map_zero]
  · exact (ABJM.mixedLift_total_homogeneous hd).rename_isHomogeneous

theorem downstairs_geometric_eigen (k d : ℕ) (p : ABJM.totalModes k d) (e : Frame) (y : Coord 7) :
    lapC (m:=5) (fun z => ABJM.totalLensRestriction k d p (lensChart k e z)) y =
    -((d:ℂ)*(d+6))*ABJM.totalLensRestriction k d p (lensChart k e y) := by
  obtain ⟨hh,hd⟩ := lifted_harmonic k d p e
  simp_rw [←same_function]
  rw [geometric_harmonic_eigen (m:=5) d _ hh hd]
  push_cast;ring

/-- The descended function here is exactly the one whose image rank gives the
published polynomial multiplet count; no undeclared spectral assumption. -/
theorem downstairs_probe (k d : ℕ) (p : ABJM.totalModes k d) (e : Frame) (l : ℂ →L[ℝ] ℝ)
    (L : ℝ) (hL : 0<L) (φ : Coord 4 → ℝ) (x : FluxForms.X) (hz : x.1 0≠0) :
    let Y := fun z : Coord 7 => l (ABJM.totalLensRestriction k d p (lensChart k e z))
    wave11 L (2*L) (fun z => φ z.1*Y z.2) x =
      (wave4 L φ x.1 - ABJM.angularEigenvalue d/(2*L)^2*φ x.1)*Y x.2 ∧
    (3+(d:ℝ)/2)*((3+(d:ℝ)/2)-3) = L^2*(ABJM.angularEigenvalue d/(2*L)^2) := by
  obtain ⟨hh,hd⟩ := lifted_harmonic k d p e
  have h := geometric_polynomial_KK d (lifted e p.val) hh hd l L hL φ x hz
  dsimp only at h ⊢
  simpa only [same_function k d p e] using h

end AdS4CFT3.LensHarmonicModes
#print axioms AdS4CFT3.LensHarmonicModes.downstairs_probe
