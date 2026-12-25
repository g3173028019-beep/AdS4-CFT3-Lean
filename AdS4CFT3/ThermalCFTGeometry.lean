import AdS4CFT3.ThermalCFTLines
import AdS4CFT3.AdSContactThree
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-! Independent CFT side: a scalar primary on the Rindler cylinder.
We use the native hyperbolic metric and its global log-height horocycle chart.
The flat-space conformal two-point law and Weyl weight are the physical inputs.
The complex angular shift to half a thermal period and the horizontal integral
are actual equalities, not proposed momentum-space CFT data. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology UpperHalfPlane
noncomputable section

/-- All v,x in R: y=eᵛ spans exactly the upper half-plane. -/
def hPoint (v x:ℝ):ℍ:=⟨⟨x,Real.exp v⟩,Real.exp_pos _⟩
lemma hPoint_surj (z:ℍ):hPoint (Real.log z.im) z.re=z:=by apply UpperHalfPlane.ext;apply Complex.ext <;> simp[hPoint,Real.exp_log z.im_pos]

def chord (t:ℂ)(x y:ℝ):ℂ:=(x:ℂ)^2+(y:ℂ)^2+1-2*(y:ℂ)*Complex.cos t

theorem flat_chord (x y θ:ℝ):((x^2+(y*Real.cos θ-1)^2+(y*Real.sin θ)^2:ℝ):ℂ)=chord (θ:ℂ) x y:=by
  unfold chord;rw[←Complex.ofReal_cos];push_cast;linear_combination ((y:ℂ)^2)*(Complex.sin_sq_add_cos_sq (θ:ℂ))

theorem half_period_chord (t x y:ℝ):chord ((t:ℂ)*I+(Real.pi:ℂ)) x y=((x^2+y^2+1+2*y*Real.cosh t:ℝ):ℂ):=by
  unfold chord;rw[Complex.cos_add_pi,Complex.cos_mul_I,←Complex.ofReal_cosh];push_cast;ring

def transverseMass (v t:ℝ):ℝ:=Real.exp v*twocosh (v+t)*twocosh (v-t)
lemma mass_pos (v t:ℝ):0<transverseMass v t:=mul_pos (mul_pos (Real.exp_pos _) (twocosh_pos _)) (twocosh_pos _)
lemma cosh_lightcone (v t:ℝ):twocosh (v+t)*twocosh (v-t)=2*(Real.cosh v+Real.cosh t):=by
  let a:=(v+t)/2;let b:=(v-t)/2
  have A:a+b=v:=by unfold a b;ring
  have B:a-b=t:=by unfold a b;ring
  calc _=2*(Real.cosh (a+b)+Real.cosh (a-b)):=by rw[Real.cosh_add,Real.cosh_sub];unfold twocosh a b;ring
       _=_:=by rw[A,B]
lemma transverseMass_formula (v t:ℝ):transverseMass v t=(Real.exp v)^2+1+2*Real.exp v*Real.cosh t:=by
  unfold transverseMass;rw[mul_assoc,cosh_lightcone,Real.cosh_eq v,Real.exp_neg];field_simp [(Real.exp_pos v).ne'] <;> ring

/-- The regular half-period location-space two-point kernel. -/
def halfKernel (d t:ℝ)(z:ℍ):ℝ:=(2*(Real.cosh (dist z UpperHalfPlane.I)+Real.cosh t))^(-d)

lemma h_distance (v t x:ℝ):2*(Real.cosh (dist (hPoint v x) UpperHalfPlane.I)+Real.cosh t)=(transverseMass v t+x^2)/Real.exp v:=by
  rw[UpperHalfPlane.cosh_dist',transverseMass_formula];simp [hPoint];field_simp [(Real.exp_pos v).ne'] <;> ring

lemma kernel_chart (d t v x:ℝ):halfKernel d t (hPoint v x)=Real.exp v^d*(transverseMass v t+x^2)^(-d):=by
  have P:0<transverseMass v t+x^2:=add_pos_of_pos_of_nonneg (mass_pos _ _) (sq_nonneg _)
  unfold halfKernel;rw[h_distance,Real.div_rpow P.le (Real.exp_pos v).le,Real.rpow_neg (Real.exp_pos v).le];field_simp

/-- In log-height coordinates the invariant measure is e^(−v) dx dv: this
is the exact pullback of the half-plane density dx dy/y² by y=eᵛ. -/
lemma log_volume_jac (v:ℝ):Real.exp v/(Real.exp v)^2=Real.exp (-v):=by rw[Real.exp_neg];field_simp [(Real.exp_pos _).ne']

def transverseConst (d:ℝ):ℝ:=AdS4CFT3.AdSContactThree.beta (1/2) (d-1/2)

theorem horizontal_integral {d M:ℝ}(hd:1/2<d)(hM:0<M):
    Integrable (fun x:ℝ=>(M+x^2)^(-d)) ∧ (∫x:ℝ,(M+x^2)^(-d))=transverseConst d*M^(-(d-1/2)):=by
  let f:=fun x:ℝ=>(M+x^2)^(-d)
  have HP:=AdS4CFT3.AdSContactThree.radial_power (u:=1/2) (v:=d-1/2) (M:=M) (by norm_num) (sub_pos.mpr hd) hM
  have H:(∫x in Ioi (0:ℝ),f x)=1/2*M^(-(d-1/2))*transverseConst d:=by simpa only[show (2:ℝ)*(1/2)-1=0 by norm_num,Real.rpow_zero,one_mul,show (1/2:ℝ)+(d-1/2)=d by ring,transverseConst,f] using HP
  have V:0<transverseConst d:=AdS4CFT3.AdSContactThree.beta_pos (by norm_num) (sub_pos.mpr hd)
  have E:(∫x in Iic (0:ℝ),f x)=∫x in Ioi (0:ℝ),f x:=by simpa [f] using (integral_comp_neg_Ioi 0 f).symm
  have J:0<∫x in Ioi (0:ℝ),f x:=by rw[H];positivity
  have P:IntegrableOn f (Ioi 0):=Integrable.of_integral_ne_zero J.ne'
  have Q:IntegrableOn f (Iic 0):=Integrable.of_integral_ne_zero (E.trans_ne J.ne')
  have I:Integrable f:=by have Z:=P.union Q;simpa only[Ioi_union_Iic,integrableOn_univ] using Z
  refine ⟨I,?_⟩;change (∫x,f x)=_;rw[←integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi I,compl_Ioi,E,H];ring

#print axioms horizontal_integral
#print axioms kernel_chart
end
end AdS4CFT3.Scalar.Thermal
