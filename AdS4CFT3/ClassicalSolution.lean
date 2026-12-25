import AdS4CFT3.FluxSolution
import AdS4CFT3.ProductCurvature
import AdS4CFT3.Gravity

/-! # Classical 11d source-free Freund–Rubin fields in one theorem
This is a local classical supergravity solution, not a construction of the
quantum M-theory/ABJM equivalence. The opposite orientation of the Page
integration cycle is explicit under the mostly-plus spacetime convention.
-/
noncomputable section
namespace AdS4CFT3.ClassicalSolution
open FluxForms FluxHodge FluxSolution ProductCurvature FreundRubin SphereGeometry

def adsM (L : ℝ) : MField 4 := fun x => Geometry.Curvature.metric L (x 0)
def adsI (L : ℝ) : MField 4 := fun x => Geometry.Curvature.inverseMetric L (x 0)

def sphereM (R : ℝ) : MField 7 := fun y i j => if i=j then internalScale R y^2 else 0
def sphereI (R : ℝ) : MField 7 := fun y i j => if i=j then (internalScale R y^2)⁻¹ else 0

theorem internalScale_ne_zero (R : ℝ) (hR : R ≠ 0) (y : Coord 7) : internalScale R y ≠ 0 :=
  div_ne_zero (mul_ne_zero (by norm_num) hR) (internal_den_pos y).ne'

theorem sphere_inverse (R : ℝ) (hR : R ≠ 0) (y : Coord 7) (i j : Fin 7) :
    ∑ k, sphereI R y i k * sphereM R y k j = if i=j then 1 else 0 := by
  have hb : internalScale R y ^ 2 ≠ 0 := pow_ne_zero _ (internalScale_ne_zero R hR y)
  simp [sphereI,sphereM,ite_mul,mul_ite,hb,eq_comm]

theorem mixed_ricci (L R : ℝ) (x : X) (i : I4) (j : I7) :
    ricciP (adsM L) (adsI L) (sphereM R) (sphereI R) x (.inl i) (.inr j) = 0 ∧
    ricciP (adsM L) (adsI L) (sphereM R) (sphereI R) x (.inr j) (.inl i) = 0 := by
  simp only [ricci_split,b2,and_self]

/-- Physically significant local equations. Positive AdS radius L and z>0 are
the only nontrivial hypotheses; the internal radius and flux are fixed. -/
structure SatisfiesClassicalEquations (L : ℝ) (x : X) : Prop where
  adsEinstein : ∀ i j, adsFrameRicci L (x.1 0) i j = fluxRicci (3/L) (.inl i) (.inl j)
  sphereEinstein : ∃ e : I7 → E, (∀ i, dot (Stereographic.embed (2*L) x.2) (e i)=0) ∧
    (∀ i j, dot (e i) (e j) = (delta7 i j : ℝ)) ∧
    ∀ i j, inducedFrameRicci (2*L) (Stereographic.embed (2*L) x.2) e i j =
       fluxRicci (3/L) (.inr i) (.inr j)
  mixedEinstein : ∀ (i : I4) (j : I7),
    ricciP (adsM L) (adsI L) (sphereM (2*L)) (sphereI (2*L)) x (.inl i) (.inr j) =
      fluxRicci (3/L) (.inl i) (.inr j) ∧
    ricciP (adsM L) (adsI L) (sphereM (2*L)) (sphereI (2*L)) x (.inr j) (.inl i) =
      fluxRicci (3/L) (.inr j) (.inl i)
  dual : star (externalScale L x.1) (internalScale (2*L) x.2) (components (electric L (3/L) x)) =
    components (magnetic (2*L) (-(3/L)) x)
  bianchi : extDeriv (electric L (3/L)) x = 0
  maxwellCS : (extDeriv (magnetic (2*L) (-(3/L))) x).toAlternatingMap +
    (1/2 : ℝ) • wedge44 (electric L (3/L) x) (electric L (3/L) x) = 0

theorem freund_rubin_classical (L : ℝ) (x : X) (hL : 0<L) (hz : 0<x.1 0) :
    SatisfiesClassicalEquations L x := by
  obtain ⟨ha,hs⟩ := geometric_freund_rubin L (x.1 0) hL hz.ne' (Stereographic.embed (2*L) x.2)
    (Stereographic.sphere_constraint (2*L) x.2)
  obtain ⟨hd,hb,hm⟩ := form_equations L (2*L) (3/L) x hL.ne' hz.ne'
  refine ⟨ha,hs,fun i j => ?_,hd,hb,hm⟩
  obtain ⟨hrl,hlr⟩ := mixed_ricci L (2*L) x i j
  obtain ⟨hfl,hfr⟩ := fluxRicci_mixed (3/L) i j
  exact ⟨hrl.trans hfl.symm,hlr.trans hfr.symm⟩

/-- The seven-cycle orientation is opposite to the spacetime-induced one in
this charge convention. Its magnetic coefficient is then +6/R. -/
theorem page_oriented_density (L : ℝ) (hL : L ≠ 0) :
    -(magneticCoeff (-(3/L)) 1 intIndices) = 6/(2*L) := by
  simp [magneticCoeff]; field_simp; norm_num

/-- Quantization is still an explicit input; changing the sign of the cycle
is not a new microscopic proof of the quantum charge law. -/
theorem oriented_charge_radius (L ell : ℝ) (k N : ℕ) (hL : 0<L) (hk : 0<k)
    (hquant : -(magneticCoeff (-(3/L)) 1 intIndices)*((2*L)^7*Gravity.unitLensVolume k) =
        (2*Real.pi*ell)^6*N) : (2*L)^6 = 32*Real.pi^2*k*N*ell^6 := by
  rw [page_oriented_density L hL.ne'] at hquant
  exact Gravity.flux_radius_sixth hk (by positivity) hquant

end AdS4CFT3.ClassicalSolution
