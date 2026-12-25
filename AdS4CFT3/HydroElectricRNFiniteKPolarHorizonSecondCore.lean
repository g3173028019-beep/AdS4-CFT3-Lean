import AdS4CFT3.HydroElectricRNFiniteKPolarRegular
import AdS4CFT3.HydroElectricRNFiniteKPolarQuadratureGaugeUV
/-!
# A second-order regular future-horizon comparison

The first recovered polar horizon derivative has an oscillatory
integrating factor. For the second derivative, subtract its
*exact* leading derivative contribution w p Q(0) from the
current, then run the weighted radial estimate with weight x w(x).
Its modulus is monotone on the causal half-plane. This proves
the next regular derivative, including zero damping, without a
formal Frobenius expansion or assuming a holomorphic radius.
-/
noncomputable section
open Real Set Filter Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open AdS4CFT3.Scalar.Thermal ComponentCompat

def lightB (a:ℝ) (s:ℂ) (x:ℝ):ℂ:=-(fp a (1-x):ℂ)+2*s
def secondWeight (a:ℝ) (s:ℂ) (x:ℝ):ℂ:=w a s x*(x:ℂ)
def secondDen (a:ℝ) (s:ℂ):ℂ:=2+2*s/(tipK a:ℂ)
def secondCompared (a:ℝ) (s:ℂ) (x:ℝ):ℂ:=2+2*s*(x:ℂ)/(p a x:ℂ)

lemma secondDen_nonzero {a:ℝ} {s:ℂ} (hot:a<3) (causal:0≤s.re):
    secondDen a s≠0:=by
  have k:0<tipK a:=sub_pos.mpr hot
  have k0:(tipK a:ℂ)≠0:=ofReal_ne_zero.mpr k.ne'
  intro H
  unfold secondDen at H
  field_simp [k0] at H
  have E:=congrArg Complex.re H
  simp [Complex.add_re,Complex.mul_re] at E
  linarith

lemma secondCompared_limit {a:ℝ} (hot:a<3) (s:ℂ):
    Tendsto (secondCompared a s) (𝓝[>](0:ℝ)) (𝓝 (secondDen a s)):=by
  have H:= (compared_limit hot s).const_add 1
  have e:1+tipDen a s=secondDen a s:=by unfold tipDen secondDen;ring
  rw [e] at H
  apply H.congr'
  filter_upwards [] with x
  unfold compared secondCompared
  ring

lemma secondWeight_order {a:ℝ} {s:ℂ}
    (ha:0≤a) (hot:a<3) (causal:0≤s.re):
    MonotoneOn (fun x=>‖secondWeight a s x‖) (Ioc (0:ℝ) 1):=by
  let Q:=global_patch (K:=0) (c:=0) ha hot causal
  intro x X y Y h
  change ‖w a s x*(x:ℂ)‖≤‖w a s y*(y:ℂ)‖
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos X.1,abs_of_pos Y.1]
  exact mul_le_mul (Q.order X Y h) h X.1.le (norm_nonneg _)

lemma secondWeight_nonzero (a:ℝ) (s:ℂ) {x:ℝ} (X:x∈Ioc (0:ℝ) 1):
    secondWeight a s x≠0:=mul_ne_zero (w_nonzero a s x) (ofReal_ne_zero.mpr X.1.ne')

lemma secondComparison_deriv {a x:ℝ} (ha:0≤a) (hot:a<3)
    (X:x∈Ioc (0:ℝ) 1) (s:ℂ):
    HasDerivAt (fun x:ℝ=>w a s x*(x:ℂ)^2) (secondWeight a s x*secondCompared a s x) x:=by
  apply ((weightD ha hot X s).fun_mul ((hasDerivAt_id' x).ofReal_comp.pow 2)).congr_deriv
  unfold secondWeight secondCompared
  simp only [Pi.pow_apply]
  push_cast
  ring

lemma lightB0 (a:ℝ) (s:ℂ):lightB a s 0=(tipK a:ℂ)+2*s:=by
  unfold lightB tipK fp
  norm_num
  ring

lemma lightB_limit (a:ℝ) (s:ℂ):
    Tendsto (lightB a s) (𝓝[>](0:ℝ)) (𝓝 ((tipK a:ℂ)+2*s)):=by
  have C:Continuous (lightB a s):=by unfold lightB fp;fun_prop
  have P:ContinuousAt (lightB a s) 0:=C.continuousAt
  rw [←lightB0]
  exact P.tendsto.mono_left nhdsWithin_le_nhds

/-- Given the true first horizon indicial coefficient, and the
right derivative of the driven source g−bQ(0), this establishes
the next slope and true interior acceleration limit. -/
theorem horizon_second_comparison {a:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (causal:0≤s.re)
    {Q Z G:ℝ→ℂ} {d:ℂ}
    (QC:ContinuousOn Q (Ico 0 1))
    (D:∀x∈Ioo (0:ℝ) 1,HasDerivAt Q (Z x) x)
    (E:∀x∈Ioo (0:ℝ) 1,(p a x:ℂ)*Z x+lightB a s x*Q x=G x)
    (B0:G 0=lightB a s 0*Q 0)
    (GD:HasDerivWithinAt (fun x=>G x-lightB a s x*Q 0) d (Ici 0) 0):
    Tendsto (fun x=>(Q x-Q 0)/(x:ℂ)) (𝓝[>](0:ℝ)) (𝓝 (d/(2*(tipK a:ℂ)+2*s))) ∧
    Tendsto Z (𝓝[>](0:ℝ)) (𝓝 (d/(2*(tipK a:ℂ)+2*s))) :=by
  let L:=fun x:ℝ=>(G x-lightB a s x*Q 0)/(x:ℂ)
  have Lh:Tendsto L (𝓝[>](0:ℝ)) (𝓝 d):=by
    have H:=hasDerivWithinAt_iff_tendsto_slope.mp GD
    rw [Ici_sdiff_left] at H
    apply H.congr'
    filter_upwards [] with x
    unfold slope L
    simp [B0,vsub_eq_sub,Complex.real_smul,ofReal_inv,div_eq_mul_inv,mul_comm]
  let J:=fun x:ℝ=>w a s x*(p a x:ℂ)*(Q x-Q 0)
  have W:=global_patch (K:=0) (c:=0) ha hot causal
  have mono:=secondWeight_order ha hot causal
  have z:=secondDen_nonzero hot causal
  let α:=d/secondDen a s
  let rem:=fun x:ℝ=>J x-w a s x*(x:ℂ)^2*α
  let e:=fun x:ℝ=>L x-secondCompared a s x*α
  have zeroE:Tendsto e (𝓝[>](0:ℝ)) (𝓝 0):=by
    have h:=Lh.sub ((secondCompared_limit hot s).mul_const α)
    have b:d-secondDen a s*α=0:=by unfold α;field_simp [z] <;> ring
    simpa only [e,b] using h
  have wp:Tendsto (fun x:ℝ=>w a s x*(x:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [sub_zero] using Jost.vanishing_weighted_radius W.width W.order
  have PT:Tendsto (fun x:ℝ=>(p a x/x:ℝ)) (𝓝[>](0:ℝ)) (𝓝 (tipK a)):=p_tip_normal hot
  have qdiff:= (endLeft_Ico QC).sub_const (Q 0)
  rw [sub_self] at qdiff
  have j0:Tendsto J (𝓝[>](0:ℝ)) (𝓝 0):=by
    have Q:= (wp.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp PT)).mul qdiff
    simp only [zero_mul] at Q
    apply Q.congr'
    filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
    unfold J
    simp only [Function.comp_apply,ofReal_div]
    field_simp [ofReal_ne_zero.mpr X.ne'] <;>ring
  have wp2:Tendsto (fun x:ℝ=>w a s x*(x:ℂ)^2) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have H:=Jost.vanishing_weighted_radius (R:=0) (b:=1) zero_lt_one mono
    apply (show Tendsto (fun x=>secondWeight a s x*(x:ℂ)) _ (𝓝 0)
      from by simpa only [sub_zero] using H).congr'
    filter_upwards [] with x
    unfold secondWeight
    ring
  have rem0:Tendsto rem (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [rem,zero_mul,sub_zero] using j0.sub (wp2.mul_const α)
  have derivJ:∀x∈Ioo (0:ℝ) 1,HasDerivAt J (secondWeight a s x*L x) x:=by
    intro x X
    have P0:(p a x:ℂ)≠0:=p_nonzero ha hot ⟨X.1,X.2.le⟩
    have x0:(x:ℂ)≠0:=ofReal_ne_zero.mpr X.1.ne'
    apply ((((weightD ha hot ⟨X.1,X.2.le⟩ s).fun_mul (pD a x).ofReal_comp).fun_mul
      ((D x X).sub_const (Q 0)))).congr_deriv
    simp only [Function.comp_apply,ofReal_inv,ofReal_neg]
    unfold lightB at E
    have h:=E x X
    unfold secondWeight L lightB
    field_simp [P0,x0]
    linear_combination (norm:=ring) (w a s x)*h
  have Rd:∀x∈Ioo (0:ℝ) 1,HasDerivAt rem (secondWeight a s x*e x) x:=by
    intro x X
    apply ((derivJ x X).sub ((secondComparison_deriv ha hot ⟨X.1,X.2.le⟩ s).mul_const α)).congr_deriv
    unfold e
    ring
  have R:=Jost.oscillatory_remainder_limit (R:=0) (b:=1) zero_lt_one mono
    (fun u U=>secondWeight_nonzero a s U) Rd rem0 zeroE
  have H:Tendsto (fun x:ℝ=>J x/(w a s x*(x:ℂ)^2)) (𝓝[>](0:ℝ)) (𝓝 α):=by
    have T:=R.add_const α
    rw [zero_add] at T
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
    unfold rem secondWeight
    simp only [sub_zero]
    field_simp [w_nonzero a s x,ofReal_ne_zero.mpr X.ne'] <;>ring
  have γ:0<tipK a:=sub_pos.mpr hot
  have γ0:(tipK a:ℂ)≠0:=ofReal_ne_zero.mpr γ.ne'
  have pInv:=Complex.continuous_ofReal.continuousAt.tendsto.comp (PT.inv₀ γ.ne')
  have Q1:=H.mul pInv
  have eq:α*((tipK a)⁻¹:ℝ)=d/(2*(tipK a:ℂ)+2*s):=by
    have nz:2*(tipK a:ℂ)+2*s≠0:=by
      intro h
      apply z
      unfold secondDen
      field_simp [γ0]
      linear_combination h
    unfold α secondDen
    push_cast
    field_simp [γ0,z,nz] <;>ring
  rw [eq] at Q1
  have Dlim:Tendsto (fun x=>(Q x-Q 0)/(x:ℂ)) (𝓝[>](0:ℝ))
      (𝓝 (d/(2*(tipK a:ℂ)+2*s))):=by
    apply Q1.congr'
    filter_upwards [nhdsGT_in_Ioo] with x X
    unfold J
    simp only [Function.comp_apply,ofReal_inv,ofReal_div]
    field_simp [w_nonzero a s x,p_nonzero ha hot ⟨X.1,X.2.le⟩,ofReal_ne_zero.mpr X.1.ne'] <;>ring
  refine ⟨Dlim,?_⟩
  have Zlim:=pInv.mul (Lh.sub ((lightB_limit a s).mul Dlim))
  have eq':((tipK a)⁻¹:ℝ)*(d-((tipK a:ℂ)+2*s)*(d/(2*(tipK a:ℂ)+2*s)))=
      d/(2*(tipK a:ℂ)+2*s):=by
    have nz:2*(tipK a:ℂ)+2*s≠0:=by
      intro h
      apply z
      unfold secondDen
      field_simp [γ0]
      linear_combination h
    have nz1:(tipK a:ℂ)+s≠0:=by
      intro e
      apply nz
      linear_combination 2*e
    push_cast
    field_simp [γ0,nz,nz1] <;>ring
  rw [eq'] at Zlim
  apply Zlim.congr'
  filter_upwards [nhdsGT_in_Ioo] with x X
  have h:=E x X
  unfold L
  simp only [Function.comp_apply,ofReal_inv,ofReal_div]
  field_simp [ofReal_ne_zero.mpr X.1.ne',p_nonzero ha hot ⟨X.1,X.2.le⟩]
  linear_combination (norm:=ring) -h

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
