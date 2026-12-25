import AdS4CFT3.ThermalHairSchwarzPolarGeometry
import AdS4CFT3.ThermalHairSchwarzPolarCoercive
import AdS4CFT3.ThermalHairBaldPolarEnds

/-!
# Complete growing-mode exclusion for the vacuum hyperbolic longitudinal channel

R>0, 3R²>1 and λ>0 characterize the nonextremal saddle and a
nonconstant compact scalar harmonic. The boundary metric is kept
fixed, the horizon metric is smooth in advanced coordinates. We
derive the true UV law Q∞=m/[2(λ+2)], and the horizon work vanishes
for every Re z>0. Thus all three original polar metric components
vanish. This does not constrain a scalar BF instability, an extremal
horizon, or the fully backreacted finite-hair longitudinal channel.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
open Set Filter Complex
open scoped Topology ComplexConjugate

def clockFactor (τ : ℝ→ℝ) (z : ℂ) (r : ℝ) :=Complex.exp (z*(τ r:ℂ))

theorem clock_vanishes {R : ℝ} {τ : ℝ→ℝ} (rp : 0<R) (hot : 1<3*R^2) (clock : ∀r,R<r → HasDerivAt τ (1/f R r) r)
    {z : ℂ} (zp : 0<z.re) : Tendsto (clockFactor τ z) (𝓝[>]R) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply (Real.tendsto_exp_atBot.comp ((horizon_clock rp hot clock).const_mul_atBot zp)).congr'
  filter_upwards with r;simp [clockFactor,Complex.norm_exp]

theorem actual_boundary {z m h j : ℂ} {w : ℝ→Cell} (T : MetricTrace z w m h j) (zn : z≠0) (R lam : ℝ) (lp : 0≤lam) :
    Tendsto (master (f R) z w) atTop (𝓝 (Bald.boundaryMaster z h j)) ∧
    Tendsto (impulse (f R) (ell R lam) lam z w) atTop (𝓝 (m/(2*((lam:ℂ)+2)))) := by
  have u:=(Bald.boundary_inputs T zn (lam:ℂ)).1
  have j0:Tendsto (fun r : ℝ=>w r 1) atTop (𝓝 0):=by
    apply (show Tendsto (fun r : ℝ=>((r:ℂ)*w r 1)*(r:ℂ)⁻¹) atTop (𝓝 0) by simpa using T.shift.mul Bald.inverse_radius).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r e;field_simp [Complex.ofReal_ne_zero.mpr e.ne']
  have v:Tendsto (master (f R) z w) atTop (𝓝 (Bald.boundaryMaster z h j)):=by
    apply (show Tendsto (fun r : ℝ=>Bald.wave z w r+((mass R:ℂ)/(2*z))*(w r 1*(r:ℂ)⁻¹))
        atTop (𝓝 (Bald.boundaryMaster z h j)) by simpa using u.add ((j0.mul Bald.inverse_radius).const_mul ((mass R:ℂ)/(2*z)))).congr'
    filter_upwards with r;dsimp [Bald.wave,Bald.master,Bald.f,master,X,f];push_cast;ring
  have l:Tendsto (fun r : ℝ=>(ell R lam r:ℂ)) atTop (𝓝 ((lam:ℂ)+2)):=by
    simpa only [Function.comp_def,Complex.ofReal_add,Complex.ofReal_ofNat] using
      (Complex.continuous_ofReal.tendsto _).comp (chart_boundary R lam)
  have ln: (lam:ℂ)+2≠0:=by exact_mod_cast (show lam+2≠0 by linarith)
  have jm:=(((l.mul T.angular).div_const 2).sub (((v.mul Bald.inverse_radius).const_mul (lam:ℂ)).div_const 2)).div (l.pow 2) (pow_ne_zero _ ln)
  rw [show (((lam:ℂ)+2)*m/2-(lam:ℂ)*(Bald.boundaryMaster z h j*0)/2)/((lam:ℂ)+2)^2=
      m/(2*((lam:ℂ)+2)) by field_simp [ln] <;> ring] at jm
  refine ⟨v,?_⟩
  apply (show Tendsto (fun r : ℝ=>((ell R lam r:ℂ)*w r 2/2-(lam:ℂ)*(master (f R) z w r*(r:ℂ)⁻¹)/2)/(ell R lam r:ℂ)^2) atTop
     (𝓝 (m/(2*((lam:ℂ)+2)))) by simpa only [Pi.div_def] using jm).congr'
  filter_upwards with r;dsimp [master,impulse,Q,P];ring

theorem actual_horizon {R lam : ℝ} (rp : 0<R) (hot : 1<3*R^2) (lp : 0≤lam)
    {γ z : ℂ} {w : ℝ→Cell} {a : ℝ→Advanced} {t : Advanced} {phase : ℝ→ℂ}
    (A : Ingoing R (fun _=>1) (fun r=>(f R r:ℂ)) (fun r=>(drift R r:ℂ)) (fun _=>0) γ lam z w phase a t)
    (zn : z≠0) (ph : Tendsto phase (𝓝[>]R) (𝓝 0)) :
    Tendsto (master (f R) z w) (𝓝[>]R) (𝓝 0) ∧ Tendsto (impulse (f R) (ell R lam) lam z w) (𝓝[>]R) (𝓝 0) := by
  have c:Tendsto (fun r=>(a r).size) (𝓝[>]R) (𝓝 t.size):=tendsto_pi_nhds.mp A.regular 0
  have y:Tendsto (fun r=>(a r).shift) (𝓝[>]R) (𝓝 t.shift):=tendsto_pi_nhds.mp A.regular 2
  have l:Tendsto (fun r=>(a r).lapse) (𝓝[>]R) (𝓝 t.lapse):=tendsto_pi_nhds.mp A.regular 4
  have r0:Tendsto (fun r : ℝ=>(r:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨fs,ls⟩:=horizon_geometry (lam:=lam) rp
  have ft:Tendsto (fun r=>(f R r:ℂ)) (𝓝[>]R) (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto _).comp fs
  let ℓ:=lam+3*R^2-1
  have lt:Tendsto (fun r=>(ell R lam r:ℂ)) (𝓝[>]R) (𝓝 (ℓ:ℂ)):= (Complex.continuous_ofReal.tendsto _).comp ls
  have coeff:=(r0.mul c).sub ((l.add ((ft.pow 2).mul y)).div_const (2*z))
  have u:Tendsto (master (f R) z w) (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r : ℝ=>phase r*((r:ℂ)*(a r).size-((a r).lapse+(f R r:ℂ)^2*(a r).shift)/(2*z))) (𝓝[>]R) (𝓝 0) by
      simpa only [zero_mul] using ph.mul coeff).congr'
    filter_upwards [A.state,self_mem_nhdsWithin] with r e er
    unfold master X;rw [e];dsimp [stationary,pack]
    field_simp [Complex.ofReal_ne_zero.mpr (physical_speed rp hot er).ne',zn] <;> ring
  have wc:Tendsto (fun r=>w r 2) (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r=>phase r*(a r).size) (𝓝[>]R) (𝓝 0) by simpa only [zero_mul] using ph.mul c).congr'
    filter_upwards [A.state] with r e;rw [e];rfl
  have ln:(ℓ:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (by dsimp [ℓ];linarith)
  have sn:(2:ℂ)*(R:ℂ)≠0:=mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr rp.ne')
  have J:=(((lt.mul wc).div_const 2).sub ((u.const_mul (lam:ℂ)).div (r0.const_mul 2) sn)).div (lt.pow 2) (pow_ne_zero _ ln)
  refine ⟨u,?_⟩
  change Tendsto (fun r : ℝ=>((ell R lam r:ℂ)*w r 2/2-(lam:ℂ)*master (f R) z w r/(2*(r:ℂ)))/(ell R lam r:ℂ)^2) _ _
  simpa only [Pi.div_def,mul_zero,zero_div,sub_zero] using J

theorem actual_no_growth {R lam : ℝ} (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam) {τ : ℝ→ℝ}
    (clock : ∀r,R<r → HasDerivAt τ (1/f R r) r) {γ z h j : ℂ} {M : ℝ→ℂ} {w : ℝ→Cell} {a : ℝ→Advanced} {t : Advanced}
    (zp : 0<z.re) (E : Einstein R (f R) (drift R) M γ lam z w)
    (I : Ingoing R (fun _=>1) (fun r=>(f R r:ℂ)) (fun r=>(drift R r:ℂ)) (fun _=>0) γ lam z w (clockFactor τ z) a t)
    (B : MetricTrace z w 0 h j) : ∀r : ℝ,R<r → w r 0=0 ∧ w r 1=0 ∧ w r 2=0 := by
  have zn:z≠0:=fun e=>by simpa only [e,Complex.zero_re,lt_irrefl] using zp
  have G:=physical_profile rp hot lp.le;have Mst:=real_master G E zn
  obtain ⟨x,p⟩:=actual_horizon rp hot lp.le I zn (clock_vanishes rp hot clock zp)
  obtain ⟨v,k⟩:=actual_boundary B zn R lam lp.le
  have limit {F : Filter ℝ} {a b : ℂ} {u p : ℝ→ℂ} (x : Tendsto u F (𝓝 a)) (y : Tendsto p F (𝓝 b)) :
      Tendsto (work z u p) F (𝓝 (conj z*(b*conj a)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp ((y.mul (Complex.continuous_conj.continuousAt.tendsto.comp x)).const_mul (conj z))
  have ir:Tendsto (work z (master (f R) z w) (impulse (f R) (ell R lam) lam z w)) (𝓝[>]R) (𝓝 0):=by simpa using limit x p
  have uv:Tendsto (work z (master (f R) z w) (impulse (f R) (ell R lam) lam z w)) atTop (𝓝 0):=by simpa using limit v k
  intro r er
  obtain ⟨ux,uq⟩:=(positive_work G Mst lp.le zp ir uv).2 rfl r er
  have d:=E.hamiltonian r er
  have Z:(drift R r:ℂ)=((ell R lam r:ℂ)-(lam:ℂ)+2*(f R r:ℂ))/(r:ℂ):=by exact_mod_cast G.massIdentity r er
  rw [Z] at d
  exact no_null_chart (Complex.ofReal_ne_zero.mpr (rp.trans er).ne') (Complex.ofReal_ne_zero.mpr (G.speed r er).ne')
    (Complex.ofReal_ne_zero.mpr (G.angular r er).ne') zn lam γ (w r) d ux uq

#print axioms actual_no_growth
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
