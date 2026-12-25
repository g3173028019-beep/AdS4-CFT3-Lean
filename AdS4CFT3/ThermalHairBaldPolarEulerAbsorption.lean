import AdS4CFT3.ThermalHairBaldPolarEulerTraces
import AdS4CFT3.ThermalHairBaldPolarPower
import AdS4CFT3.ThermalHairPolarPhysicalAxis

/-!
# The dissipative part of the explicit compact gravitational response

The real-frequency identity is independently fixed by the conserved
master power, not by a Gamma reflection convention. On the future
horizon the stripped momentum is z times the stripped field; at the
other end its limit is minus B. The resulting signed flux determines
the imaginary part of the gamma quotient and a strictly positive
spectral density for any nonconstant compact mode and nonzero real
frequency (with z=iω). No continuum momentum approximation is used.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler
open Set Filter Complex
open scoped Topology ComplexConjugate

def horizonValue (lam : ℝ) (z : ℂ) :=exp (z*(Real.log 2:ℂ))*shape lam z 1

theorem stripped_horizon_pair {lam : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) :
    Tendsto (fun r=>ψ lam z r/phase z r) (𝓝[>]1) (𝓝 (horizonValue lam z)) ∧
    Tendsto (fun r=>momentum lam z r/phase z r) (𝓝[>]1) (𝓝 (z*horizonValue lam z)) :=by
  have at1:coord 1=1:=by norm_num [coord]
  have X:Tendsto coord (𝓝[>]1) (𝓝 1):=by
    have c:ContinuousAt coord 1:=by unfold coord;fun_prop (disch:=norm_num)
    simpa only [at1] using c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 1))
  have U:Tendsto (F lam z) (𝓝[>]1) (𝓝 (shape lam z 1)):=(shape_jets lp zp zero_lt_one).1.continuousAt.tendsto.comp X
  have V:Tendsto (D lam z) (𝓝[>]1) (𝓝 (deriv (shape lam z) 1)):=(shape_jets lp zp zero_lt_one).2.continuousAt.tendsto.comp X
  have id:Tendsto (fun r : ℝ=>(r:ℂ)) (𝓝[>](1:ℝ)) (𝓝 (1:ℂ)):=by
    simpa only [Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  have s:Tendsto (fun r : ℝ=>f r) (𝓝[>]1) (𝓝 0):=by simpa [f] using (id.pow 2).sub_const 1
  have n:Tendsto (fun r : ℝ=>normal r z (F lam z r) (D lam z r)) (𝓝[>]1) (𝓝 (z*shape lam z 1)):=by
    simpa [normal,Pi.div_def] using (((tendsto_const_nhds (x:=z)).div id one_ne_zero).mul U).sub
      (((s.const_mul 2).div (id.pow 3) (by norm_num)).mul V)
  refine ⟨((smooth_tip z).mul U).congr' ?_,?_⟩
  · filter_upwards with r;dsimp [ψ,amplitude];field_simp [show phase z r≠0 from exp_ne_zero _]
  · have j:=(smooth_tip z).mul n
    rw [show exp (z*(Real.log 2:ℂ))*(z*shape lam z 1)=z*horizonValue lam z by dsimp [horizonValue];ring] at j
    apply j.congr';filter_upwards with r
    dsimp [momentum,amplitude];field_simp [show phase z r≠0 from exp_ne_zero _]

theorem product_stripped (a b h : ℂ) (u : h*conj h=1) : (a/h)*conj (b/h)=a*conj b:=by rw [map_div₀,div_mul_div_comm,u,div_one]

theorem optical_work_balance {lam : ℝ} {z : ℂ} (lp : 0<lam) (iz : z.re=0) :
    (conj z*((-BUV lam z)*conj (AUV lam z))).re=
      (conj z*((z*horizonValue lam z)*conj (horizonValue lam z))).re :=by
  have zp:0≤z.re:=le_of_eq iz.symm
  let u:=ψ lam z;let p:=momentum lam z
  let W:=work z u p
  have der (r : ℝ) (e : 1<r):HasDerivAt W 0 r:=by
    simpa only [iz,zero_mul] using work_jet (actual_propagates lp zp) e
  have flat (r : ℝ) (e : 1<r):W r=W 2:=by
    apply (isOpen_Ioi (a:=(1:ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi _ _ e (by norm_num : (1:ℝ)<2)
    · exact fun t et=>(der t et).differentiableAt.differentiableWithinAt
    · exact fun t et=>(der t et).deriv
  obtain ⟨a,b⟩:=stripped_horizon_pair lp zp
  have tip:=Power.multiplier_limit a b (conj z)
  have ir:Tendsto W (𝓝[>]1) (𝓝 (conj z*((z*horizonValue lam z)*conj (horizonValue lam z))).re):=by
    apply tip.congr'
    filter_upwards with r
    have c:phase z r*conj (phase z r)=1:=clock_unit z iz (tortoise r)
    change (conj z*((momentum lam z r/phase z r)*conj (ψ lam z r/phase z r))).re=(conj z*(momentum lam z r*conj (ψ lam z r))).re
    rw [product_stripped _ _ _ c]
  obtain ⟨X,Y⟩:=physical_master_traces lp zp
  have uv:=Power.multiplier_limit X Y (conj z)
  have U:W=ᶠ[atTop] (fun _=>W 2):=(eventually_gt_atTop (1:ℝ)).mono (fun r er=>flat r er)
  have V:W=ᶠ[𝓝[>]1] (fun _=>W 2):=by filter_upwards [self_mem_nhdsWithin] with r er using flat r er
  exact (tendsto_nhds_unique uv (tendsto_const_nhds.congr' U.symm)).trans
    (tendsto_nhds_unique (tendsto_const_nhds.congr' V.symm) ir)

theorem uv_work (ω : ℝ) (B G : ℂ) :
    (conj (I*(ω:ℂ))*((-B)*conj ((-G/2)*B))).re= -ω/2*G.im*normSq B :=by
  simp only [Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.neg_im,Complex.neg_re,
    Complex.div_ofNat_im,Complex.div_ofNat_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.normSq_apply]
  ring

theorem horizon_work (ω : ℝ) (h : ℂ) :
    (conj (I*(ω:ℂ))*(((I*(ω:ℂ))*h)*conj h)).re=ω^2*normSq h :=by
  simp only [Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.normSq_apply]
  ring

theorem gamma_absorption {lam ω : ℝ} (lp : 0<lam) (n : ω≠0) :
    (normSq (BUV lam (I*(ω:ℂ))))*(ratio lam (I*(ω:ℂ))).im=
    -2*ω*normSq (horizonValue lam (I*(ω:ℂ))) :=by
  let z:=I*(ω:ℂ)
  have iz:z.re=0:=by simp [z,Complex.mul_re]
  obtain ⟨_,b,q⟩:=exact_UV_ratio lp (le_of_eq iz.symm)
  have a:AUV lam z= -ratio lam z/2*BUV lam z:=(div_eq_iff b).mp q
  have H:=optical_work_balance lp iz
  rw [a,uv_work,horizon_work] at H
  apply mul_left_cancel₀ n
  linear_combination (norm:=ring) -2*H

def metricDissipation (lam ω : ℝ):=lam*(lam+2)/4*normSq (horizonValue lam (I*(ω:ℂ)))/normSq (BUV lam (I*(ω:ℂ)))

theorem positive_pressure_absorption {lam ω : ℝ} (lp : 0<lam) (n : ω≠0) :
    0<metricDissipation lam ω ∧
    (((lam:ℂ)*((lam:ℂ)+2)/8)*ratio lam (I*(ω:ℂ))).im= -ω*metricDissipation lam ω :=by
  let z:=I*(ω:ℂ)
  have zp:0≤z.re:=by simp [z,Complex.mul_re]
  have bn:=normSq_pos.mpr (exact_UV_ratio lp zp).2.1
  have hn:0<normSq (horizonValue lam z):=normSq_pos.mpr (mul_ne_zero (exp_ne_zero _) (horizon_shape lp zp))
  change 0<lam*(lam+2)/4*normSq (horizonValue lam z)/normSq (BUV lam z) ∧ _
  refine ⟨div_pos (mul_pos (by positivity) hn) bn,?_⟩
  have g:=gamma_absorption lp n
  have co:((lam:ℂ)*((lam:ℂ)+2)/8)=((lam*(lam+2)/8:ℝ):ℂ):=by push_cast;rfl
  rw [co,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  change (lam*(lam+2)/8)*(ratio lam z).im= -ω*(lam*(lam+2)/4*normSq (horizonValue lam z)/normSq (BUV lam z))
  change normSq (BUV lam z)*(ratio lam z).im= -2*ω*normSq (horizonValue lam z) at g
  rw [←mul_div_assoc];apply (eq_div_iff bn.ne').mpr
  linear_combination (norm:=ring) lam*(lam+2)*g/8

#print axioms optical_work_balance
#print axioms positive_pressure_absorption
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler
