import AdS4CFT3.ThermalCFTGeometry

/-! Fourier–horocyclic transform of the actual position-space half-period scalar
primary two-point kernel on R×H². No retarded bulk response is used here. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology UpperHalfPlane ComplexConjugate
noncomputable section

def horoExp (xi:ℝ):ℂ:=1/2+I*(xi:ℂ)
def testH (xi v:ℝ):ℂ:=posPower (horoExp xi) (Real.exp v)
def Kplus (xi ω:ℝ):ℝ:=(xi+ω)/2
def Kminus (xi ω:ℝ):ℝ:=(xi-ω)/2

/-- e^(−v) is the exact invariant chart-volume factor; e^(iωt) is the
time Fourier plane wave and y^(1/2+iξ) the generalized H² eigenfunction. -/
def cftDensity (d xi ω t v x:ℝ):ℂ:=(Real.exp (-v):ℂ)*oscillate ω t*testH xi v*(halfKernel d t (hPoint v x):ℂ)
def cftHalfTransform (d xi ω:ℝ):ℂ:=∫t:ℝ,∫v:ℝ,∫x:ℝ,cftDensity d xi ω t v x

lemma density_factor (d xi ω t v:ℝ):
    (Real.exp (-v):ℂ)*oscillate ω t*testH xi v*((Real.exp v^d:ℝ):ℂ)*((transverseMass v t^(-(d-1/2)):ℝ):ℂ)=
    lineKernel (d-1/2) (Kplus xi ω) (v+t)*lineKernel (d-1/2) (Kminus xi ω) (v-t):=by
  rw[←posPower_real d (Real.exp_pos v),←posPower_real (-(d-1/2)) (mass_pos v t)]
  unfold transverseMass;rw[posPower_mul _ (mul_pos (Real.exp_pos _) (twocosh_pos _)) (twocosh_pos _),posPower_mul _ (Real.exp_pos _) (twocosh_pos _)]
  unfold lineKernel oscillate testH horoExp posPower Kplus Kminus
  rw[Complex.ofReal_exp];simp only[Real.log_exp,←Complex.exp_add];congr 1;push_cast;ring

lemma complex_integral_real {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℝ):
    (∫x,(f x:ℂ) ∂μ)=Complex.ofReal (∫x,f x ∂μ):=by
  simpa only[RCLike.ofReal_eq_complex_ofReal] using (integral_ofReal (𝕜:=ℂ) (μ:=μ) (f:=f))

/-- The full horocycle integral; the ensuing two variables factorize in
null coordinates without a bulk wave equation or a KMS multiplier. -/
theorem horocycle_integral {d:ℝ}(hd:1/2<d)(xi ω t v:ℝ):
    (∫x:ℝ,cftDensity d xi ω t v x)=(transverseConst d:ℂ)*(lineKernel (d-1/2) (Kplus xi ω) (v+t)*lineKernel (d-1/2) (Kminus xi ω) (v-t)):=by
  have P:(fun x:ℝ=>cftDensity d xi ω t v x)=fun x:ℝ=>((Real.exp (-v):ℂ)*oscillate ω t*testH xi v*((Real.exp v^d:ℝ):ℂ))*(((transverseMass v t+x^2)^(-d):ℝ):ℂ):=by
    funext x;unfold cftDensity;rw[kernel_chart,Complex.ofReal_mul];ring
  have G:=complex_integral_real (volume:Measure ℝ) (fun x:ℝ=>(transverseMass v t+x^2)^(-d))
  rw[P,integral_const_mul,G,(horizontal_integral hd (mass_pos v t)).2,Complex.ofReal_mul];linear_combination ((transverseConst d:ℝ):ℂ)*density_factor d xi ω t v

theorem halfTransform_lines {d:ℝ}(hd:1/2<d)(xi ω:ℝ):
    cftHalfTransform d xi ω=(transverseConst d:ℂ)*(1/2)*(∫x:ℝ,lineKernel (d-1/2) (Kplus xi ω) x)*(∫x:ℝ,lineKernel (d-1/2) (Kminus xi ω) x):=by
  have M:=sub_pos.mpr hd
  unfold cftHalfTransform;simp only[horocycle_integral hd,integral_const_mul]
  rw[lightcone_integral (line_meas _ _) (line_meas _ _) (line_integrable M _) (line_integrable M _)];ring

theorem boundary_transform {d:ℝ}(hd:1/2<d)(xi ω:ℝ):
    cftHalfTransform d xi ω=(transverseConst d:ℂ)/2*(Complex.normSq (Complex.Gamma (lineArg (d-1/2) (Kplus xi ω))):ℂ)*
      (Complex.normSq (Complex.Gamma (lineArg (d-1/2) (Kminus xi ω))):ℂ)/(Complex.Gamma ((d-1/2:ℝ):ℂ))^2:=by
  rw[halfTransform_lines hd,line_fourier (sub_pos.mpr hd),line_fourier (sub_pos.mpr hd)];ring

/-- The exactly same transform exists absolutely over all three chart variables.
The zero-frequency and zero-ξ integrand gives its *pointwise* norm, so the
positive finite result cannot arise from mathlib's default nonintegrable value. -/
lemma norm_cftDensity (d xi ω t v x:ℝ):‖cftDensity d xi ω t v x‖=(cftDensity d 0 0 t v x).re:=by
  have Y:0<2*(Real.cosh (dist (hPoint v x) UpperHalfPlane.I)+Real.cosh t):=by positivity
  have P:0<halfKernel d t (hPoint v x):=Real.rpow_pos_of_pos Y _
  have N:‖testH xi v‖=Real.exp v^(1/2:ℝ):=by rw[testH,posPower_norm _ (Real.exp_pos _)];simp[horoExp,Complex.mul_re]
  have T:testH 0 v=((Real.exp v^(1/2:ℝ):ℝ):ℂ):=by unfold testH horoExp;simp only[Complex.ofReal_zero,mul_zero,add_zero];convert posPower_real (1/2:ℝ) (Real.exp_pos v) using 1 <;> push_cast <;> rfl
  have E:‖oscillate ω t‖=1:=by unfold oscillate;rw[Complex.norm_exp];simp[Complex.mul_re,Complex.mul_im]
  simp only[cftDensity,norm_mul,N,E,T];simp [oscillate,Complex.mul_re,Complex.mul_im,P.le,(Real.exp_pos (-v)).le];rw[←Complex.ofReal_neg,←Complex.ofReal_exp];simp only[Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),abs_of_pos P,Complex.ofReal_re]

#print axioms boundary_transform
end
end AdS4CFT3.Scalar.Thermal
