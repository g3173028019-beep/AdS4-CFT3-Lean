import AdS4CFT3.HydroElectricRNFiniteKExtremalOuterSecond
import AdS4CFT3.HydroElectricRNFiniteKExtremalPrimitiveAsymptotic
/-!
# IR coefficient of the true second extremal outer mode

The reduction-of-order integral in the global outer solution
has leading behaviour x^(−2l−1)/[6(2l+1)]. Its actual derivative
and leading ratio follow from the real normalized first mode
and the double-zero RN lapse. This identifies the two independent
leading IR powers and their exact Wronskian normalization.
-/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeOuter

lemma inverseWeight_reality {c l u:ℝ} (h:0≤l) (U:u∈Ico 0 1):
    conj (inverseWeight (c:=c) h u)=inverseWeight (c:=c) h u:=by
  unfold inverseWeight
  simp only [map_div₀,map_one,map_mul,map_pow,Complex.conj_ofReal]
  rw [real_Y h ⟨U.1,U.2.le⟩]

lemma integral_reality {K c l u:ℝ} (h:0<l) (K0:0<K) (rt:rootEq 3 K c)
    (mass:V 3 K c 1=6*l*(l+1)) (U:u∈Ico 0 1):
    conj (secondIntegral (c:=c) h.le u)=secondIntegral (c:=c) h.le u:=by
  unfold secondIntegral
  rw [←intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le U.1]
  intro v V
  exact inverseWeight_reality h.le ⟨V.1,V.2.trans_lt U.2⟩

def primitiveR {c l:ℝ} (h:0≤l) (x:ℝ):ℝ:=(secondIntegral (c:=c) h (1-x)).re
def primitiveD {c l:ℝ} (h:0≤l) (x:ℝ):ℝ:= -(inverseWeight (c:=c) h (1-x)).re
def ratioR {c l:ℝ} (h:0≤l) (x:ℝ):ℝ:=
  (1/((2*l+1:ℝ)*(Q x:ℝ)*(outerH (c:=c) h x)^2):ℂ).re

lemma primitiveR_jet {K c l x:ℝ} (h:0<l) (K0:0<K) (rt:rootEq 3 K c)
    (mass:V 3 K c 1=6*l*(l+1)) (X:x∈Ioo 0 1):
    HasDerivAt (primitiveR (c:=c) h.le) (primitiveD (c:=c) h.le x) x:=by
  have C:HasDerivAt (fun r:ℝ=>1-r) (-1) x:=((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
  have D:= (second_integral_jet h K0 rt mass (reverse_chart_open X)).scomp x C
  change HasDerivAt (fun t:ℝ=>(secondIntegral (c:=c) h.le (1-t)).re) (-(inverseWeight (c:=c) h.le (1-x)).re) x
  simpa [Complex.real_smul,Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x D

lemma derivative_ratio_exact {K c l x:ℝ} (h:0<l) (K0:0<K) (rt:rootEq 3 K c)
    (mass:V 3 K c 1=6*l*(l+1)) (X:x∈Ioo 0 1):
    primitiveD (c:=c) h.le x/(-(2*l+1)*x^(-(2*l+1)-1))=ratioR (c:=c) h.le x:=by
  have xn:(x:ℂ)≠0:=ofReal_ne_zero.mpr X.1.ne'
  have xln:((x^l:ℝ):ℂ)≠0:=ofReal_ne_zero.mpr (Real.rpow_pos_of_pos X.1 _).ne'
  have Qn:(Q x:ℂ)≠0:=ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (Q_lower ⟨X.1.le,X.2.le⟩)).ne'
  have yn:outerH (c:=c) h.le x≠0:=by
    intro z
    have non:=no_node h K0 rt mass (reverse_chart_open X)
    unfold uY outerY field at non
    rw [show 1-(1-x)=x by ring,z,mul_zero] at non
    exact non rfl
  have pn:((2*l+1:ℝ):ℂ)≠0:=ofReal_ne_zero.mpr (by positivity:0<2*l+1).ne'
  have ex:x^(-(2*l+1)-1)=((x^l)^2)⁻¹*(x^2)⁻¹:=by
    rw [show -(2*l+1)-1=-(l+l+(2:ℝ)) by ring,Real.rpow_neg X.1.le,
      Real.rpow_add X.1,Real.rpow_add X.1,Real.rpow_ofNat]
    simp only [Nat.cast_ofNat,mul_inv_rev]
    ring
  unfold primitiveD inverseWeight uY outerY field ratioR
  rw [exact_outer_lapse,show 1-(1-x)=x by ring,ex]
  have E:-( (1/((x^2*Q x:ℝ)*(((x^l:ℝ):ℂ)*outerH (c:=c) h.le x)^2):ℂ).re)/
    (-(2*l+1)*((x^l)^2)⁻¹*(x^2)⁻¹)=
    (1/((2*l+1:ℝ)*(Q x:ℝ)*(outerH (c:=c) h.le x)^2):ℂ).re:=by
    rw [←Complex.neg_re,←Complex.div_ofReal_re]
    congr 1
    push_cast
    field_simp [xn,xln,Qn,yn,pn]
    <;>ring
  convert E using 1 <;>ring

lemma ratio_limit {c l:ℝ} (h:0<l):
    Tendsto (ratioR (c:=c) h.le) (𝓝[>](0:ℝ)) (𝓝 (1/(6*(2*l+1)))):=by
  have C:Tendsto (fun x:ℝ=>(Q x:ℂ)) (𝓝[>](0:ℝ)) (𝓝 6):=by
    have t:Tendsto (fun x:ℝ=>(Q x:ℂ)) (𝓝[>](0:ℝ)) (𝓝 (Q 0:ℂ)):=
      (QD 0).ofReal_comp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [Q] using t
  have T: Tendsto (fun x=>((2*l+1:ℝ):ℂ)*(Q x:ℂ)*(outerH (c:=c) h.le x)^2)
    (𝓝[>](0:ℝ)) (𝓝 (((2*l+1:ℝ):ℂ)*6*1^2)):=
    (C.const_mul _).mul ((outerH_tip (c:=c) h.le).pow 2)
  have n:((2*l+1:ℝ):ℂ)*6*1^2≠0:=by
    exact mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr (by positivity:0<2*l+1).ne') (by norm_num)) (by norm_num)
  have N:Tendsto (fun _:ℝ=>(1:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=tendsto_const_nhds
  have A:=Complex.continuous_re.continuousAt.tendsto.comp (N.div T n)
  have e:(1/(((2*l+1:ℝ):ℂ)*6*1^2)).re=1/(6*(2*l+1)):=by
    norm_num
    rw [←Complex.ofReal_ofNat,←Complex.ofReal_mul,←Complex.ofReal_one,←Complex.ofReal_div,Complex.ofReal_re]
    ring
  rw [e] at A
  change Tendsto (fun x:ℝ=>ratioR (c:=c) h.le x) _ _
  exact A

theorem actual_second_primitive {K c l:ℝ} (h:0<l) (K0:0<K) (rt:rootEq 3 K c)
    (mass:V 3 K c 1=6*l*(l+1)):
    Tendsto (fun x:ℝ=>x^(2*l+1)*primitiveR (c:=c) h.le x)
      (𝓝[>](0:ℝ)) (𝓝 (1/(6*(2*l+1)))):=by
  have L:Tendsto (fun x=>primitiveD (c:=c) h.le x/(-(2*l+1)*x^(-(2*l+1)-1)))
    (𝓝[>](0:ℝ)) (𝓝 (1/(6*(2*l+1)))):=by
    apply (ratio_limit (c:=c) h).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
    exact (derivative_ratio_exact h K0 rt mass X).symm
  exact primitive_leading (show 0<2*l+1 by positivity)
    (fun x X=>primitiveR_jet h K0 rt mass X) L

theorem second_physical_tip {K c l:ℝ} (h:0<l) (K0:0<K) (rt:rootEq 3 K c)
    (mass:V 3 K c 1=6*l*(l+1)):
    Tendsto (fun x:ℝ=>(x^(l+1):ℝ)*secondY (c:=c) h.le (1-x))
      (𝓝[>](0:ℝ)) (𝓝 ((1/(6*(2*l+1)):ℝ):ℂ)):=by
  have P:=Complex.continuous_ofReal.continuousAt.tendsto.comp (actual_second_primitive h K0 rt mass)
  have H:=outerH_tip (c:=c) h.le
  have T:=H.mul P
  simp only [one_mul] at T
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
  have r:=integral_reality h K0 rt mass (reverse_chart ⟨X.1,X.2.le⟩)
  have real:(primitiveR (c:=c) h.le x:ℂ)=secondIntegral (c:=c) h.le (1-x):=by
    unfold primitiveR
    apply Complex.ext
    · simp
    · have q:=congrArg Complex.im r
      simp only [Complex.conj_im] at q
      simp;linarith
  have e:x^(l+1)*x^l=x^(2*l+1):=by rw [←Real.rpow_add X.1];congr 1;ring
  have eq:((x^(l+1):ℝ):ℂ)*((x^l:ℝ):ℂ)=((x^(2*l+1):ℝ):ℂ):=by exact_mod_cast e
  unfold secondY uY outerY field
  rw [show 1-(1-x)=x by ring]
  simp only [Function.comp_apply]
  push_cast
  rw [real,←eq]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeOuter
