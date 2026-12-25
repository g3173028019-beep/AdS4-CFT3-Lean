import AdS4CFT3.ThermalHairPolarReciprocalTrajectory
import AdS4CFT3.ThermalHairPolarSpectralMatrix

/-!
# Variational reciprocity of the compact polar metric–scalar response

The geometry respects time reflection for a neutral scalar. At a common
Laplace frequency the Einstein–KG flux gives a transpose symmetry (no
complex conjugation). This is distinct from the anti-Hermitian optical
identity at oscillatory frequency. Positive real part of z suffices for
a bounded optical phase; analyticity is not assumed or concluded here.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter Complex
open scoped Topology

def bilinear (out src : ℂ × ℂ) := out.1*src.1+out.2*src.2

theorem halfplane_gap {R D lam : ℝ} (rp : 0<R) (dp : 0<D) (lp : 0<lam) {z : ℂ} (zr : 0≤z.re) :
    gap R D lam z≠0 := by
  intro e
  have h:=congrArg Complex.re e
  have w:gap R D lam z=(((lam*D/(2*R^2):ℝ):ℂ))+z*(R⁻¹:ℝ):=by simp [gap,div_eq_mul_inv]
  rw [w] at h
  simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero] at h
  have pos:0<lam*D/(2*R^2):=by positivity
  have val:0≤z.re*R⁻¹:=mul_nonneg zr (inv_nonneg.mpr rp.le)
  linarith

theorem phase_bounded_at_horizon {R : ℝ} {τ : ℝ→ℝ} (mono : MonotoneOn τ (Ioi R)) {z : ℂ} (zr : 0≤z.re) :
    ∃K : ℝ,∀ᶠ r : ℝ in 𝓝[>]R,‖Complex.exp (z*(τ r:ℂ))‖≤K := by
  refine ⟨Real.exp (z.re*τ (R+1)),?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_add_one R)] with r e
  rw [Complex.norm_exp];apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_left (mono e.1 (lt_add_one R) e.2.le) zr

theorem exterior_clock_monotone {R : ℝ} {s τ : ℝ→ℝ}
    (hs : ∀r,R<r → 0<s r) (hj : ∀r,R<r → HasDerivAt τ (s r)⁻¹ r) : MonotoneOn τ (Ioi R) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
  · exact fun r er=>(hj r er).continuousAt.continuousWithinAt
  · exact fun r er=>(hj r (interior_subset er)).differentiableAt.differentiableWithinAt
  · intro r er;rw [(hj r (interior_subset er)).deriv];exact (inv_pos.mpr (hs r (interior_subset er))).le

def sameBoundary (γ lam z : ℂ) (a b : BoundaryColumn) :=
  boundaryValue γ lam z a.m a.h a.j a.α a.β b.m b.h (-b.j) b.α b.β

theorem mixed_same_pair (γ lam A₀ κ z : ℂ) (a b : BoundaryColumn) :
    sameBoundary γ lam z a b=2*(bilinear (mixedResponse γ lam A₀ κ z a) (mixedSources κ b)-
      bilinear (mixedResponse γ lam A₀ κ z b) (mixedSources κ a)) := by
  dsimp [sameBoundary,boundaryValue,gravityLimit,bilinear,mixedResponse,mixedSources,mixedPressure,robinDrive,scalarDensity,metricPressure]
  ring

theorem fixed_same_pair (γ lam B₀ z : ℂ) (a b : BoundaryColumn) :
    sameBoundary γ lam z a b=2*(bilinear (fixedResponse γ lam B₀ z a) (fixedSources b)-
      bilinear (fixedResponse γ lam B₀ z b) (fixedSources a)) := by
  dsimp [sameBoundary,boundaryValue,gravityLimit,bilinear,fixedResponse,fixedSources,dirichletPressure,scalarDensity,metricPressure]
  ring

theorem TracedMode.reciprocal {R d₀ k p₀ b₀ γ lam : ℝ} {d s Z p b mass log weight τ : ℝ→ℝ}
    (G : RealBackground R d₀ k p₀ b₀ d s Z p b log weight) (lp : 0<lam) {z : ℂ} (zr : 0≤z.re) (nz : z≠0)
    {A B : BoundaryColumn} {w y : ℝ→Cell} {a e : ℝ→Advanced} {t u : Advanced}
    (U : TracedMode R γ lam d s Z p b mass log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z A.m A.h A.j A.α A.β w a t)
    (V : TracedMode R γ lam d s Z p b mass log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z B.m B.h B.j B.α B.β y e u)
    (clock : MonotoneOn τ (Ioi R)) : sameBoundary γ lam z A B=0 :=
  bulk_reciprocity G.radial G.horizon G.infinity G.scale nz (halfplane_gap G.radial.radius G.lapse lp zr)
    U.physical V.physical U.horizon V.horizon (phase_bounded_at_horizon clock zr) U.geometry V.geometry U.scalar V.scalar U.decay V.decay

theorem TracedMode.fixed_and_Robin_reciprocity {R d₀ k p₀ b₀ γ lam : ℝ} {d s Z p b mass log weight τ : ℝ→ℝ}
    (G : RealBackground R d₀ k p₀ b₀ d s Z p b log weight) (lp : 0<lam) {z : ℂ} (zr : 0≤z.re) (nz : z≠0)
    {A B : BoundaryColumn} {w y : ℝ→Cell} {a e : ℝ→Advanced} {t u : Advanced}
    (U : TracedMode R γ lam d s Z p b mass log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z A.m A.h A.j A.α A.β w a t)
    (V : TracedMode R γ lam d s Z p b mass log weight (fun r=>Complex.exp (z*(τ r:ℂ))) z B.m B.h B.j B.α B.β y e u)
    (clock : MonotoneOn τ (Ioi R)) (A₀ B₀ κ : ℂ) :
    bilinear (mixedResponse γ lam A₀ κ z A) (mixedSources κ B)=bilinear (mixedResponse γ lam A₀ κ z B) (mixedSources κ A) ∧
    bilinear (fixedResponse γ lam B₀ z A) (fixedSources B)=bilinear (fixedResponse γ lam B₀ z B) (fixedSources A) := by
  have H:=U.reciprocal G lp zr nz V clock
  constructor
  · rw [mixed_same_pair (A₀:=A₀) (κ:=κ)] at H
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (by norm_num))
  · rw [fixed_same_pair (B₀:=B₀)] at H
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (by norm_num))

/-- A pure metric unit source and a pure scalar unit source now have
equal, canonically normalized crossed outputs. Do not identify angular
shear with metric work, nor forget γ in the scalar-density row. -/
theorem mixed_reciprocal_entries {γ lam A₀ κ z : ℂ} {a b : BoundaryColumn}
    (sa : mixedSources κ a=(1,0)) (sb : mixedSources κ b=(0,1))
    (r : bilinear (mixedResponse γ lam A₀ κ z a) (mixedSources κ b)=
      bilinear (mixedResponse γ lam A₀ κ z b) (mixedSources κ a)) :
    (mixedResponse γ lam A₀ κ z a).2=(mixedResponse γ lam A₀ κ z b).1 := by
  rw [sa,sb] at r;simpa [bilinear] using r

#print axioms TracedMode.fixed_and_Robin_reciprocity
#print axioms mixed_reciprocal_entries
end AdS4CFT3.Scalar.Thermal.Polar.Flux
