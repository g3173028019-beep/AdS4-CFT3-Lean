import AdS4CFT3.HydroElectricRNDyonicTensorHorizonWeight
/-!
# The hot dyonic horizon has no extra causal C¹ tensor solution

The estimate is uniform on each finite physical interval [h,R], not an
asymptotic series and not just the first Frobenius coefficient. It is
valid for both complex Fourier polarizations, including purely real
frequency where the Dirichlet bulk energy is conserved rather than
strictly decreasing.
-/
noncomputable section
open Filter Set Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy

lemma norm_deriv {Y:ℝ→ℂ} {D:ℂ} {r:ℝ} (H:HasDerivAt Y D r):
    HasDerivAt (fun t=>normSq (Y t)) (2*dot (Y r) D) r:=by
  have F:HasDerivAt (fun t=>dot (Y t) (Y t)) (dot D (Y r)+dot (Y r) D) r:=dot_deriv H H
  have f:(fun t=>normSq (Y t))=fun t=>dot (Y t) (Y t):=by funext t;simp [dot,Complex.normSq_apply]
  rw [f];apply F.congr_deriv;unfold dot;ring

def rate (h n b r:ℝ) (z:ℂ) (Y:ℝ→ℂ):ℝ:=
  normSq (gain h n b r z)*normSq (Y r)-normSq (weightSlope h n b Y r-gain h n b r z*Y r)+
  (4*r^2*z.re/q h n b r)*normSq (weightSlope h n b Y r)

theorem tip_deriv {h n b r:ℝ} {z:ℂ} {Y:ℝ→ℂ} (hp:0<h)
    (hot:0<temperature h n b) (hr:h<r) (S:shell h n b z Y):
    HasDerivAt (tipEnergy h n b Y) (rate h n b r z Y) r:=by
  obtain ⟨D,M,eq⟩:=slope_equation hp hot hr S
  have nn:=q_positive hp hot hr.le
  have dY:=norm_deriv (S r hr).1.hasDerivAt
  have dW:=norm_deriv M
  apply (dY.fun_add (((hasDerivAt_id' r).sub_const h).fun_mul dW)).congr_deriv
  have sharp:=square_identity nn.ne' z (Y r) (weightSlope h n b Y r) D eq
  have j:weightSlope h n b Y r/(q h n b r:ℂ)=deriv Y r:=by
    unfold weightSlope;field_simp [Complex.ofReal_ne_zero.mpr nn.ne']
  rw [j] at sharp;unfold rate gain;dsimp only at sharp
  linear_combination (norm:=ring) sharp

theorem min_q {h n b r:ℝ} (hp:0<h) (hr:h≤r):q h n b h≤q h n b r:=by
  have rp:=hp.trans_le hr
  have B:0≤(r-h)*(r^2+2*h*r+3*h^2):=mul_nonneg (sub_nonneg.mpr hr) (by positivity)
  unfold q;linarith only [show (r-h)*(r^2+2*h*r+3*h^2)=
      (r^3+h*r^2+h^2*r)-(h^3+h*h^2+h^2*h) by ring,B]

def rateBound (h n b R:ℝ) (z:ℂ):ℝ:=(1/q h n b h+2*R*‖z‖)^2

theorem gain_bound {h n b r R:ℝ} (hp:0<h) (hot:0<temperature h n b)
    (hr:h≤r) (upper:r≤R) (z:ℂ):normSq (gain h n b r z)≤rateBound h n b R z:=by
  have qh:=q_positive hp hot (r:=h) le_rfl
  have qr:=q_positive hp hot hr
  have iq:(q h n b r)⁻¹≤(q h n b h)⁻¹:=inv_anti₀ qh (min_q hp hr)
  have h1:‖gain h n b r z‖≤1/q h n b h+2*R*‖z‖:=by
    have H:=norm_add_le ((q h n b r:ℂ)⁻¹) (2*(r:ℂ)*z)
    unfold gain;refine H.trans ?_
    have rp:=hp.trans_le hr
    simp only [norm_inv,Complex.norm_real,Real.norm_of_nonneg qr.le,norm_mul,
      Real.norm_of_nonneg rp.le,one_div]
    norm_num only [norm_ofNat]
    exact add_le_add iq (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rw [normSq_eq_norm_sq];exact pow_le_pow_left₀ (norm_nonneg _) h1 2

theorem growth {h n b r R:ℝ} {z:ℂ} {Y:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (hr:h<r) (upper:r≤R) (causal:z.re≤0):
    rate h n b r z Y≤rateBound h n b R z*tipEnergy h n b Y r:=by
  have qh:=q_positive hp hot hr.le
  have sign:4*r^2*z.re/q h n b r≤0:=div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) causal) qh.le
  have s:=mul_nonpos_of_nonpos_of_nonneg sign (normSq_nonneg (weightSlope h n b Y r))
  have g:=mul_le_mul_of_nonneg_right (gain_bound hp hot hr.le upper z) (normSq_nonneg (Y r))
  have gainpos:0≤rateBound h n b R z:=sq_nonneg _
  have e:=mul_nonneg gainpos (mul_nonneg (sub_nonneg.mpr hr.le)
      (normSq_nonneg (weightSlope h n b Y r)))
  unfold rate tipEnergy
  linarith only [s,g,e,normSq_nonneg (weightSlope h n b Y r-gain h n b r z*Y r)]

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
