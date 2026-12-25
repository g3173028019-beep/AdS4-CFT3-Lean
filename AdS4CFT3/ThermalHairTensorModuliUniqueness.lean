import AdS4CFT3.ThermalHairTensorModuliRetarded

/-!
# The strong incoming spin-two line, not just one chosen mode

All solutions with a finite ingoing metric amplitude and the corresponding
finite ingoing canonical momentum are proportional to the constructed
global wave. The conserved Wronskian vanishes even on the oscillatory
edge, where the horizon phase itself generally has no limit. Positivity
of the auxiliary canonical power excludes interior zeros of the actual
tensor reference and permits global division.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.TensorModuli
open Set Filter
open scoped Topology
variable {R k D0 : ℝ} {D S τ : ℝ→ℝ} {z : ℂ}

structure Ingoing (R : ℝ) (S τ : ℝ→ℝ) (z a : ℂ) (h : ℝ→ℂ) : Prop where
  field : Tendsto (fun r=>h r/Jost.clockFactor z τ r) (𝓝[>]R) (𝓝 a)
  canonical : Tendsto (fun r=>momentum S h r/Jost.clockFactor z τ r) (𝓝[>]R) (𝓝 ((R:ℂ)^2*z*a))

lemma true_incoming_data (G : Shear.ArealData R k D0 D S τ) (p : 0≤z.re) (n : z≠0) :
    Ingoing R S τ z 1 (incoming G z) := by
  refine ⟨normalized_tip G p n,?_⟩
  have h:=((Shear.horizon_field_tip G 0 1 p).1.const_mul ((R:ℂ)^2*z))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r e
  rw [incoming,dual_momentum (Shear.incoming_master G 0 1 p) n e (G.optical.radius.trans e).ne' (G.optical.positive r e).ne']
  dsimp [Shear.staticShear,Jost.staticField]
  field_simp [show Jost.clockFactor z τ r≠0 from Complex.exp_ne_zero _]

lemma nodeless_tensor (G : Shear.ArealData R k D0 D S τ)
    (pos : ∀ t,R<t → 0≤D t) (p : 0≤z.re) (n : z≠0) {r : ℝ} (e : R<r) :
    incoming G z r≠0 := by
  have h:=Shear.positive_exterior_power G 0 p n pos e
  have f:Shear.flux S (Shear.staticShear G 0 1 z) r≠0:=by
    intro w;unfold Shear.power at h;rw [w] at h;simp at h
  exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr G.optical.radius.ne')) n) f

def wronskian (S : ℝ→ℝ) (u v : ℝ→ℂ) (r : ℝ) := u r*momentum S v r-v r*momentum S u r

lemma Wave.wronskian_jet {u v : ℝ→ℂ} (A : Wave R S z u) (B : Wave R S z v) {r : ℝ} (e : R<r) :
    HasDerivAt (wronskian S u v) 0 r := by
  apply ((((A.smooth r e).hasDerivAt.fun_mul (B.eom r e))).fun_sub
    ((B.smooth r e).hasDerivAt.fun_mul (A.eom r e))).congr_deriv
  unfold momentum;ring

lemma bounded_phase_times_zero (G : Shear.ArealData R k D0 D S τ) (p : 0≤z.re)
    {f : ℝ→ℂ} (h : Tendsto f (𝓝[>]R) (𝓝 0)) :
    Tendsto (fun r=>Jost.phase z τ r*f r) (𝓝[>]R) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_
    (show Tendsto (fun r=>‖Jost.phase z τ (R+1)‖*‖f r‖) _ (𝓝 0) by simpa using h.norm.const_mul ‖Jost.phase z τ (R+1)‖)
  filter_upwards [Ioo_mem_nhdsGT (lt_add_one R)] with r e
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((G.optical.phase_order p) e.1 (lt_add_one R) e.2.le) (norm_nonneg _)

lemma wronskian_tip (G : Shear.ArealData R k D0 D S τ) (p : 0≤z.re)
    {u v : ℝ→ℂ} {a b : ℂ} (I : Ingoing R S τ z a u) (J : Ingoing R S τ z b v) :
    Tendsto (wronskian S u v) (𝓝[>]R) (𝓝 0) := by
  have T:=((I.field.mul J.canonical).sub (J.field.mul I.canonical))
  rw [show a*((R:ℂ)^2*z*b)-b*((R:ℂ)^2*z*a)=0 by ring] at T
  apply (bounded_phase_times_zero G p T).congr'
  filter_upwards with r
  have ph:Jost.phase z τ r=(Jost.clockFactor z τ r)^2:=by
    rw [Jost.phase,Jost.clockFactor,pow_two,←Complex.exp_add];congr 1;ring
  rw [ph];unfold wronskian
  field_simp [show Jost.clockFactor z τ r≠0 from Complex.exp_ne_zero _] <;> ring

theorem incoming_solution_line (G : Shear.ArealData R k D0 D S τ)
    (pos : ∀ r,R<r → 0≤D r) (p : 0≤z.re) (n : z≠0)
    {h : ℝ→ℂ} {a : ℂ} (W : Wave R S z h) (I : Ingoing R S τ z a h) :
    ∀ r,R<r → h r=a*incoming G z r := by
  let u:=incoming G z
  have U:Wave R S z u:=dual_wave (Shear.incoming_master G 0 1 p) n G.optical.radius (fun _ e=>(G.optical.positive _ e).ne')
  have N:=true_incoming_data G p n
  obtain ⟨w,K⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r e=>(U.wronskian_jet W e).differentiableAt.differentiableWithinAt)
    (fun r e=>(U.wronskian_jet W e).deriv)
  have c:Tendsto (wronskian S u h) (𝓝[>]R) (𝓝 w):=tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with r e using (K r e).symm)
  have w0:w=0:=tendsto_nhds_unique c (wronskian_tip G p N I)
  have u0 {r : ℝ} (e : R<r) : u r≠0:=nodeless_tensor G pos p n e
  have Q (r : ℝ) (e : R<r) : HasDerivAt (fun t=>h t/u t) 0 r:=by
    apply ((W.smooth r e).hasDerivAt.fun_div (U.smooth r e).hasDerivAt (u0 e)).congr_deriv
    have j:=K r e;rw [w0] at j;unfold wronskian momentum at j
    have x: (r:ℂ)^2*(S r:ℂ)≠0:=mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (G.optical.radius.trans e).ne'))
      (Complex.ofReal_ne_zero.mpr (G.optical.positive r e).ne')
    have E:(r:ℂ)^2*(S r:ℂ)*(deriv h r*u r-h r*deriv u r)=0:=by linear_combination j
    rw [(mul_eq_zero.mp E).resolve_left x,zero_div]
  obtain ⟨b,C⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r e=>(Q r e).differentiableAt.differentiableWithinAt) (fun r e=>(Q r e).deriv)
  have c1:Tendsto (fun r=>h r/u r) (𝓝[>]R) (𝓝 b):=tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with r e using (C r e).symm)
  have c2:Tendsto (fun r=>h r/u r) (𝓝[>]R) (𝓝 a):=by
    have t:=I.field.div N.field one_ne_zero;rw [div_one] at t
    apply t.congr';filter_upwards [self_mem_nhdsWithin] with r e
    change (h r/Jost.clockFactor z τ r)/(u r/Jost.clockFactor z τ r)=h r/u r
    field_simp [show Jost.clockFactor z τ r≠0 from Complex.exp_ne_zero _,u0 e]
  have b0:=tendsto_nhds_unique c1 c2;rw [b0] at C
  exact fun r e=>(div_eq_iff (u0 e)).mp (C r e)

#print axioms incoming_solution_line
end AdS4CFT3.Scalar.Thermal.TensorModuli
