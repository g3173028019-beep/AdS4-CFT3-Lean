import AdS4CFT3.TwistedGeneralLevelUpper
import AdS4CFT3.TwistedVacuumLimsup
/-! # Sharp fixed-level asymptotic upper bound from the actual finite vacuum. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Filter Real
open scoped Topology
private def levelMeshPoly (D M V z:ℝ):ℝ:=3*D*M*z+2*M*(z^2+z/D)+2*M*V*(D^2*z^2+4*D*z)
theorem level_grid_error_vanishes (D M V:ℝ)(dp:0<D):Tendsto (fun N:ℕ=> gridError N M V (D/Real.sqrt N)/(N:ℝ)) atTop (𝓝 0):=by
  have ct:Continuous (levelMeshPoly D M V):=by unfold levelMeshPoly;fun_prop
  have cv:=ct.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.1 scaleN_limit).1
  have zero:levelMeshPoly D M V 0=0:=by unfold levelMeshPoly;ring
  rw [zero] at cv
  apply cv.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  let u:=Real.sqrt (N:ℝ)
  have u0:0<u:=by dsimp [u];positivity
  have u2:u^2=(N:ℝ):=Real.sq_sqrt (by positivity)
  change levelMeshPoly D M V u⁻¹=gridError N M V (D/u)/(N:ℝ)
  unfold gridError levelMeshPoly;rw [←u2];field_simp [u0.ne',dp.ne'] <;> ring
theorem level_sharp_upper_eventually (k:ℕ)(hk:0<k){ε:ℝ}(he:0<ε):∀ᶠ N:ℕ in atTop, ∀w:Point N,State (levelTime k hk) w→levelYang k (rpart w) (apart w)/((N:ℝ)*sqrt N)≤sqrt k*optimalValue+ε:=by
  let D:=meshD/sqrt (k:ℝ)
  have kp:0<sqrt (k:ℝ):=sqrt_pos.mpr (by exact_mod_cast hk)
  have value:D*(sqrt (k:ℝ)*optimalValue)=Real.pi^3/6:=by dsimp [D];rw [div_mul_eq_mul_div, mul_comm (sqrt (k:ℝ)) optimalValue,←mul_assoc,mul_div_cancel_right₀ _ kp.ne',meshD_value]
  let η:=min 1 (ε*D/Real.pi^3)
  have d0:0<D:=div_pos meshD_pos kp
  have ep:0<η:=lt_min (by norm_num) (by positivity)
  have e1:η≤1:=min_le_left .. 
  have cut:η*(Real.pi^3/2)≤ε*D/2:=by
    have p:η≤ε*D/Real.pi^3:=min_le_right .. 
    have q:=(le_div_iff₀ (by positivity:0<Real.pi^3)).1 p;linarith
  let K:=1/2+Real.pi/2
  have k0:0<K:=by dsimp [K];positivity
  have lim:Tendsto (fun N:ℕ=> K*(levelRefError N k (D/Real.sqrt N) η/(N:ℝ))) atTop (𝓝 0):=by
    simpa [levelRefError] using (level_grid_error_vanishes D (compactMajor (refWindow η)) ((k:ℝ)/(4*Real.pi)) d0).const_mul K
  filter_upwards [eventually_gt_atTop (0:ℕ),lim.eventually_lt_const (show 0<ε*D/2 by positivity)] with N hn small
  intro w S
  have np:0<(N:ℝ):=by exact_mod_cast hn
  let u:=Real.sqrt (N:ℝ)
  have up:0<u:=by dsimp [u];positivity
  have u2:u^2=(N:ℝ):=Real.sq_sqrt np.le
  have scale:(k:ℝ)*(N:ℝ)*(D/u)^2=2*Real.pi^2:=by
    rw [←u2,←meshD_sq];dsimp [D];field_simp [kp.ne',up.ne'];rw [Real.sq_sqrt (by positivity : 0≤(k:ℝ))];ring
  have f:=level_sharp_finite_upper hk S (div_pos d0 up) ep e1 scale
  let E:=levelRefError N k (D/u) η
  change K*(E/(N:ℝ))<ε*D/2 at small
  have subE:K*E<ε*D/2*N:=by rwa [←mul_div_assoc,div_lt_iff₀ np] at small
  have subC:=mul_le_mul_of_nonneg_right cut np.le
  change D/u*levelYang k (rpart w) (apart w)≤Real.pi^3/6*N+K*E+η*(Real.pi^3/2)*N at f
  rw [←value] at f
  have all:D/u*levelYang k (rpart w) (apart w)≤D*(sqrt (k:ℝ)*optimalValue+ε)*N:=by nlinarith
  change levelYang k (rpart w) (apart w)/((N:ℝ)*u)≤sqrt (k:ℝ)*optimalValue+ε
  apply (div_le_iff₀ (mul_pos np up)).2
  apply (mul_le_mul_iff_right₀ d0).mp
  have g:=mul_le_mul_of_nonneg_right all up.le
  convert g using 1 <;>field_simp [up.ne'] <;>ring

#print axioms level_sharp_upper_eventually
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
