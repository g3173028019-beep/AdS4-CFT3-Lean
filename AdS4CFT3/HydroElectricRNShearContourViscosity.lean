import AdS4CFT3.HydroElectricRNShearDarbouxUniform
import AdS4CFT3.HydroElectricRNShearUVDispersionSum
import AdS4CFT3.HydroElectricRNShearQuarterContour
/-!
# The causal viscosity amplitude with its truly removable zero

The actual horizon Kubo limit supplies the value at zero. The pressure
comparison A/(1+s) is used only inside the temporary contour kernel:
it changes no physical observable and has a known positive-axis mass.
-/
noncomputable section
set_option maxHeartbeats 330000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
open AdS4CFT3.Scalar.Thermal
open AdS4CFT3.Planar.Hydro.Spectral

def viscosityAmplitude {a:ℝ} (hot:a<3) (s:ℂ):ℂ:=if s=0 then 1 else vacuumSubtracted hot s/s
def zeroKernel {a:ℝ} (hot:a<3) (s:ℂ):ℂ:=viscosityAmplitude hot s-(uvCoefficient a:ℂ)/(1+s)

theorem viscosity_origin {a:ℝ} (hot:a<3):
    Tendsto (fun s=>vacuumSubtracted hot s/s) (𝓝[TensorModuli.puncturedRetarded]0) (𝓝 1):=by
  have J:=TensorModuli.canonical_kubo (rnAreal hot) (rnEnd hot) (fun _ _=>zero_le_one)
  have id:Tendsto (fun s:ℂ=>s) (𝓝[TensorModuli.puncturedRetarded]0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have H:=(J.add (id.mul_const (heightOffset a:ℂ))).add (id.pow 2)
  simp only [Complex.ofReal_one,one_pow,zero_mul,add_zero,zero_pow (by decide : 2≠0)] at H
  apply H.congr';filter_upwards [self_mem_nhdsWithin] with s hs
  have nz:s≠0:=hs.2
  unfold vacuumSubtracted flatStress heightStress;field_simp [nz] <;>ring

theorem amplitude_continuous {a:ℝ} (hot:a<3):ContinuousOn (viscosityAmplitude hot) Quarter.half:=by
  intro s hs;by_cases z:s=0
  · subst s
    have h:ContinuousWithinAt (viscosityAmplitude hot) TensorModuli.puncturedRetarded 0:=by
      change Tendsto _ _ (𝓝 (viscosityAmplitude hot 0));rw [show viscosityAmplitude hot 0=1 by simp [viscosityAmplitude]]
      apply (viscosity_origin hot).congr';filter_upwards [self_mem_nhdsWithin] with u hu using (if_neg hu.2).symm
    apply h.insert.mono;intro u hu;by_cases n:u=0
    · exact Or.inl n
    · exact Or.inr ⟨hu,n⟩
  · have C:ContinuousWithinAt (heightStress hot) Quarter.half s:=
      TensorModuli.boundary_continuous (rnAreal hot) (rnEnd hot) (fun _ _=>zero_le_one) hs z
    have A:ContinuousWithinAt (fun w:ℂ=>vacuumSubtracted hot w/w) Quarter.half s:=
      ((C.add ((continuousWithinAt_id.pow 2).mul continuousWithinAt_const)).add (continuousWithinAt_id.pow 3)).div continuousWithinAt_id z
    apply A.congr_of_eventuallyEq
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds z)] with u hu using if_neg hu
    exact if_neg z

theorem amplitude_analytic {a:ℝ} (hot:a<3) {s:ℂ} (sp:0<s.re):AnalyticAt ℂ (viscosityAmplitude hot) s:=by
  have nz:s≠0:=by intro e;simpa [e] using sp
  apply ((analytic_subtracted hot sp).div analyticAt_id nz).congr
  filter_upwards [isOpen_ne.mem_nhds nz] with u hu using (if_neg hu).symm

theorem amplitude_real {a x:ℝ} (an:0≤a) (hot:a<3) (xp:0≤x):(viscosityAmplitude hot (x:ℂ)).im=0:=by
  rcases xp.eq_or_lt with e|xpos
  · subst x;simp [viscosityAmplitude]
  · rw [viscosityAmplitude,if_neg (Complex.ofReal_ne_zero.mpr xpos.ne'),analytic_equals_euclidean an hot xpos,←Complex.ofReal_div,Complex.ofReal_im]

theorem right_distance {s:ℂ} (p:0≤s.re) {k:ℝ} (kp:0<k):‖s‖≤‖(k:ℂ)+s‖ ∧ (k:ℂ)+s≠0:=by
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,zero_add]
    nlinarith only [mul_nonneg kp.le p,sq_nonneg k]
  · intro e;have h:=congrArg Complex.re e;simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at h;linarith

theorem zero_geometry {a:ℝ} (an:0≤a) (hot:a<3):
    ContinuousOn (zeroKernel hot) Quarter.half ∧ DifferentiableOn ℂ (zeroKernel hot) Quarter.inside ∧
    (∀x:ℝ,0≤x→(zeroKernel hot (x:ℂ)).im=0):=by
  refine ⟨(amplitude_continuous hot).sub (continuousOn_const.div (continuousOn_const.add continuousOn_id)
    (fun z p=>by simpa only [Complex.ofReal_one] using (right_distance p zero_lt_one).2)),?_,?_⟩
  · intro s hs;exact ((amplitude_analytic hot hs).sub (analyticAt_const.div (analyticAt_const.add analyticAt_id)
      (by change 1+s≠0;simpa only [Complex.ofReal_one] using (right_distance (le_of_lt hs) zero_lt_one).2))).differentiableAt.differentiableWithinAt
  · intro x xp;unfold zeroKernel;rw [Complex.sub_im,amplitude_real an hot xp];simp [Complex.div_im]

theorem zero_tail {a:ℝ} (an:0≤a) (hot:a<3):
    ∃C≥0,∃B,Rectangle.QuadraticTail (zeroKernel hot) C B:=by
  obtain ⟨C,cn,B,bp,H⟩:=Darboux.uniform_contact_decay an hot
  refine ⟨C+‖(uvCoefficient a:ℂ)‖,add_nonneg cn (norm_nonneg _),B,?_⟩;intro s sp large
  have pos:0<‖s‖:=zero_lt_one.trans_le (bp.trans large)
  have nz:=norm_pos_iff.mp pos
  obtain ⟨slope,ss⟩:=right_distance sp zero_lt_one
  simp only [Complex.ofReal_one] at slope ss
  let U:ℂ:=uvCoefficient a
  have hc:‖vacuumSubtracted hot s-U‖≤C/‖s‖:=by rw [norm_sub_rev];exact H s sp large
  calc ‖zeroKernel hot s‖=‖(vacuumSubtracted hot s-U)/s+U/(s*(1+s))‖:=by
         congr 1;unfold zeroKernel viscosityAmplitude;rw [if_neg nz];dsimp [U];field_simp [nz,ss] <;>ring
       _≤‖(vacuumSubtracted hot s-U)/s‖+‖U/(s*(1+s))‖:=norm_add_le .. 
       _≤(C/‖s‖)/‖s‖+‖U‖/(‖s‖*‖s‖):=by
         rw [norm_div,norm_div,norm_mul];exact add_le_add (div_le_div_of_nonneg_right hc pos.le)
           (div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos pos pos) (mul_le_mul_of_nonneg_left slope pos.le))
       _=(C+‖(uvCoefficient a:ℂ)‖)/‖s‖^2:=by dsimp [U];field_simp [pos.ne'] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
