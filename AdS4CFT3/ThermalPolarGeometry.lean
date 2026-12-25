import AdS4CFT3.ThermalPolarEquation

/-! Native Poincaré upper half-plane realization of the polar H² transform:
distance from i really is r; the horocyclic wave is the one used by the
CFT transform; the Jacobian of dx dy/y² really is sinh(r) dr dθ. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology UpperHalfPlane
noncomputable section

def polarX (r θ:ℝ):ℝ:=Real.sinh r*Real.sin θ/polarDen r θ
def polarY (r θ:ℝ):ℝ:=(polarDen r θ)⁻¹
lemma polar_exp (r θ:ℝ):Real.exp (polarLog r θ)=polarY r θ:=by rw[polarLog,Real.exp_neg,Real.exp_log (polarDen_pos _ _)];rfl
lemma polar_wave_pullback (xi r θ:ℝ):testH xi (polarLog r θ)=polarWave xi r θ:=by
  rw[testH,polar_exp,polarY,polarWave,posPower,posPower,Real.log_inv,Complex.ofReal_neg];congr 1;ring
lemma polar_native_radius {r:ℝ}(hr:0≤r)(θ:ℝ):chartRadius (polarLog r θ,polarX r θ)=r:=by
  let v:=polarLog r θ;let x:=polarX r θ;let D:=polarDen r θ;have P:0<D:=polarDen_pos _ _
  have H:=h_distance v 0 x;rw[transverseMass_formula,Real.cosh_zero] at H
  change 2*(Real.cosh (chartRadius (v,x))+1)=(Real.exp v^2+1+2*Real.exp v*1+x^2)/Real.exp v at H
  have Y:Real.exp v=D⁻¹:=polar_exp r θ
  have Q:D^2+1+(Real.sinh r*Real.sin θ)^2=2*Real.cosh r*D:=by unfold D polarDen;linear_combination (Real.sinh r)^2*(Real.sin_sq_add_cos_sq θ)-(Real.cosh_sq_sub_sinh_sq r)
  rw[Y] at H;unfold x polarX at H;change 2*(Real.cosh (chartRadius (v,polarX r θ))+1)=(D⁻¹^2+1+2*D⁻¹*1+(Real.sinh r*Real.sin θ/D)^2)/D⁻¹ at H
  have E:Real.cosh (chartRadius (v,polarX r θ))=Real.cosh r:=by
    field_simp[P.ne'] at H
    apply mul_left_cancel₀ (show 2*D≠0 by positivity);linear_combination H+Q
  have N:0≤chartRadius (v,polarX r θ):=dist_nonneg
  rw[←Real.arcosh_cosh N,E,Real.arcosh_cosh hr]
lemma x_dt (r θ:ℝ):HasDerivAt (fun s=>polarX s θ) (Real.sin θ/polarDen r θ^2) r:=by
  have P:=(polarDen_pos r θ).ne';apply (((Real.hasDerivAt_sinh r).mul_const (Real.sin θ)).div (polarDT r θ) P).congr_deriv
  field_simp[P];unfold polarDen polarDenT;linear_combination (Real.sin θ)*(Real.cosh_sq_sub_sinh_sq r)
lemma x_da (r θ:ℝ):HasDerivAt (polarX r) (-Real.sinh r*polarDenT r θ/polarDen r θ^2) θ:=by
  have P:=(polarDen_pos r θ).ne';apply (((Real.hasDerivAt_sin θ).const_mul (Real.sinh r)).div (polarDA r θ) P).congr_deriv
  field_simp[P];unfold polarDen polarDenT;linear_combination -(Real.sinh r)^2*(Real.sin_sq_add_cos_sq θ)
lemma y_dt (r θ:ℝ):HasDerivAt (fun s=>polarY s θ) (-polarDenT r θ/polarDen r θ^2) r:=by
  apply ((polarDT r θ).inv (polarDen_pos _ _).ne').congr_deriv;ring
lemma y_da (r θ:ℝ):HasDerivAt (polarY r) (-(Real.sinh r*Real.sin θ)/polarDen r θ^2) θ:=by
  apply ((polarDA r θ).inv (polarDen_pos _ _).ne').congr_deriv;ring
/-- Jacobian of the native invariant density, with all four entries the
actual derivatives of the coordinate functions. -/
theorem native_polar_area {r:ℝ}(hr:0≤r)(θ:ℝ):
    |deriv (fun s=>polarX s θ) r*deriv (polarY r) θ-deriv (polarX r) θ*deriv (fun s=>polarY s θ) r|/polarY r θ^2=Real.sinh r:=by
  rw[(x_dt r θ).deriv,(x_da r θ).deriv,(y_dt r θ).deriv,(y_da r θ).deriv]
  have P:=(polarDen_pos r θ).ne'
  have J:Real.sin θ/polarDen r θ^2*(-(Real.sinh r*Real.sin θ)/polarDen r θ^2)-(-Real.sinh r*polarDenT r θ/polarDen r θ^2)*(-polarDenT r θ/polarDen r θ^2)= -Real.sinh r/polarDen r θ^2:=by
    field_simp[P];linear_combination -Real.sinh r*(polar_metric r θ)
  rw[J,abs_div,abs_neg,abs_of_nonneg (Real.sinh_nonneg_iff.mpr hr),abs_of_nonneg (sq_nonneg _),polarY];field_simp[P]

#print axioms native_polar_area
end
end AdS4CFT3.Scalar.Thermal
