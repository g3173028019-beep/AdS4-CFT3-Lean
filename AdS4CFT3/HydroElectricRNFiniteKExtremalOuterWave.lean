import AdS4CFT3.HydroElectricRNFiniteKExtremalOuterPatch
/-!
# Actual global static outer RN mode and its UV and IR traces

The horizon-extracted Volterra mode satisfies the original
extremal Schwarzschild equation on the entire radial exterior.
Both field and canonical momentum have the actual power-law
tip limits, including a normalized leading coefficient and
vanishing horizon flux. No analytic continuation of a formal
power series is invoked.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeOuter
open AdS4CFT3.Scalar.Thermal

def outerY {c l:ℝ} (h:0≤l):ℝ→ℂ:=field l (outerH (c:=c) h)
def outerP {c l:ℝ} (h:0≤l):ℝ→ℂ:=momentum l (outerH (c:=c) h) (outerD (c:=c) h)
def waveD {c l:ℝ} (h:0≤l) (x:ℝ):ℂ:=
  (x^(l-1):ℝ)*((l:ℂ)*outerH (c:=c) h x+(x:ℂ)*outerD (c:=c) h x)

lemma power_step {x l:ℝ} (X:0<x):
    x^(l+1)=x^l*x ∧ x^l=x^(l-1)*x:=by
  rw [Real.rpow_add X,Real.rpow_one]
  refine ⟨rfl,?_⟩
  rw [←show l-1+1=l by ring,Real.rpow_add X,Real.rpow_one]
  congr 1;ring

lemma outer_wave_ode {K c l x:ℝ} (h:0≤l) (X:x∈Ioo 0 1)
    (mass:V 3 K c 1=6*l*(l+1)):
    HasDerivAt (outerY (c:=c) h) (waveD (c:=c) h x) x ∧
    outerP (c:=c) h x=(f 3 (1-x):ℂ)*waveD (c:=c) h x ∧
    HasDerivAt (outerP (c:=c) h)
      ((V 3 K c (1-x):ℂ)*outerY (c:=c) h x) x:=by
  have j:=outer_jets (c:=c) h X
  have e:=power_step (l:=l) X.1
  have e1:((x^(l+1):ℝ):ℂ)=((x^l:ℝ):ℂ)*(x:ℂ):=by exact_mod_cast e.1
  have e2:((x^l:ℝ):ℂ)=((x^(l-1):ℝ):ℂ)*(x:ℂ):=by exact_mod_cast e.2
  have a:=Real.hasDerivAt_rpow_const (p:=l) (Or.inl X.1.ne')
  have b:=Real.hasDerivAt_rpow_const (p:=l+1) (Or.inl X.1.ne')
  constructor
  · apply (a.ofReal_comp.fun_mul j.1).congr_deriv
    unfold waveD
    push_cast
    rw [e2]
    ring
  constructor
  · unfold outerP momentum waveD
    rw [exact_outer_lapse]
    push_cast
    rw [e1,e2]
    ring
  · have z: (p x:ℂ)≠0:=ofReal_ne_zero.mpr ((outer_patch (c:=c) h).positive ⟨X.1,X.2.le⟩).ne'
    have x0:(x:ℂ)≠0:=ofReal_ne_zero.mpr X.1.ne'
    have Q0:(Q x:ℂ)≠0:=ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (Q_lower ⟨X.1.le,X.2.le⟩)).ne'
    apply ((b.ofReal_comp.fun_mul (QD x).ofReal_comp).fun_mul
      ((j.1.const_mul (l:ℂ)).fun_add ((hasDerivAt_id' x).ofReal_comp.fun_mul j.2))).congr_deriv
    unfold outerY field
    rw [show l+1-1=l by ring]
    push_cast
    rw [e1]
    have res:((V 3 K c (1-x):ℝ):ℂ)-(l:ℂ)*((l:ℂ)+1)*(Q x:ℂ)-
      (l:ℂ)*(x:ℂ)*(Qp x:ℂ)=(x:ℂ)*(W c l x):=by
      unfold W
      exact_mod_cast residual_load mass x
    unfold p at *
    push_cast at *
    field_simp [x0,Q0]
    linear_combination (norm:=ring) -((x^l:ℝ):ℂ)*outerH (c:=c) h x*res

lemma outer_tip_amplitude {c l:ℝ} (h:0≤l):
    Tendsto (fun x:ℝ=>outerY (c:=c) h x/(x^l:ℝ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
  have S:=solves_outer (c:=c) h
  have t:=S.continuous.continuousAt.tendsto (x:=0)
  rw [S.horizon zero_le_one] at t
  apply (t.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
  unfold outerY field
  field_simp [ofReal_ne_zero.mpr (Real.rpow_pos_of_pos X _).ne']

lemma outerH_tip {c l:ℝ} (h:0≤l):
    Tendsto (outerH (c:=c) h) (𝓝[>](0:ℝ)) (𝓝 1):=by
  have S:=solves_outer (c:=c) h
  have t:=S.continuous.continuousAt.tendsto (x:=0)
  rw [S.horizon zero_le_one] at t
  exact t.mono_left nhdsWithin_le_nhds

lemma xD_tip {c l:ℝ} (h:0≤l):
    Tendsto (fun x:ℝ=>(x:ℂ)*outerD (c:=c) h x) (𝓝[>](0:ℝ)) (𝓝 0):=by
  obtain ⟨M,M0,B⟩:=slope_bound (c:=c) h
  apply squeeze_zero_norm' (a:=fun x:ℝ=>x*M)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos X.1]
    exact mul_le_mul_of_nonneg_left (B x ⟨X.1,X.2.le⟩) X.1.le
  · have t: Tendsto (fun x:ℝ=>x*M) (𝓝 (0:ℝ)) (𝓝 (0*M)):=tendsto_id.mul_const M
    rw [zero_mul] at t;exact t.mono_left nhdsWithin_le_nhds

lemma outer_tip_momentum {c l:ℝ} (h:0≤l):
    Tendsto (fun x:ℝ=>outerP (c:=c) h x/(x^(l+1):ℝ))
      (𝓝[>](0:ℝ)) (𝓝 (6*(l:ℂ))):=by
  have A:=outerH_tip (c:=c) h
  have B:=xD_tip (c:=c) h
  have C: Tendsto (fun x:ℝ=>(Q x:ℂ)) (𝓝[>](0:ℝ)) (𝓝 6):=by
    have a:Tendsto (fun x:ℝ=>(Q x:ℂ)) (𝓝[>](0:ℝ)) (𝓝 (Q 0:ℂ)):=((QD 0).ofReal_comp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [Q] using a
  have T:=C.mul ((A.const_mul (l:ℂ)).add B)
  simp only [mul_one,add_zero] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
  unfold outerP momentum
  field_simp [ofReal_ne_zero.mpr (Real.rpow_pos_of_pos X _).ne']

lemma rpow_tip {p:ℝ} (P:0<p):
    Tendsto (fun x:ℝ=>(x^p:ℝ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have C:=Real.continuousAt_rpow_const 0 p (Or.inr P.le)
  have A:=C.tendsto
  rw [Real.zero_rpow P.ne'] at A
  exact A.mono_left nhdsWithin_le_nhds

lemma outerY_tip {c l:ℝ} (h:0<l):
    Tendsto (outerY (c:=c) h.le) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have T:=Complex.continuous_ofReal.continuousAt.tendsto.comp (rpow_tip h)
  have A:=T.mul (outerH_tip (c:=c) h.le)
  change Tendsto (fun x=>field l (outerH (c:=c) h.le) x) _ _
  simpa [field,Function.comp_def] using A

lemma outerP_tip {c l:ℝ} (h:0≤l):
    Tendsto (outerP (c:=c) h) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have A:=Complex.continuous_ofReal.continuousAt.tendsto.comp (rpow_tip (show 0<l+1 by linarith))
  have B: Tendsto (fun x:ℝ=>(Q x:ℂ)) (𝓝[>](0:ℝ)) (𝓝 6):=by
    have a:Tendsto (fun x:ℝ=>(Q x:ℂ)) (𝓝[>](0:ℝ)) (𝓝 (Q 0:ℂ)):=((QD 0).ofReal_comp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [Q] using a
  change Tendsto (fun x=>momentum l (outerH (c:=c) h) (outerD (c:=c) h) x) _ _
  simpa [momentum,Function.comp_def] using (A.mul B).mul
    (((outerH_tip (c:=c) h).const_mul (l:ℂ)).add (xD_tip (c:=c) h))

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeOuter
