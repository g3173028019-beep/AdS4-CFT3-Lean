import AdS4CFT3.TwistedVacuumUpper
/-! # Sharp large-rank upper bound at the genuine Bethe vacuum
Fixed angular cutoffs have vanishing mesh errors; only afterwards is the
cutoff removed. The quantity here is the real, half-normalized Yang–Yang
potential, not the logarithm of the twisted index. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Filter Real
open scoped Topology
def meshD : ℝ := Real.pi*Real.sqrt 2
theorem meshD_pos : 0<meshD :=by unfold meshD;positivity
theorem meshD_sq:meshD^2=2*Real.pi^2:=by unfold meshD;rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)];ring
def vacValue {N:ℕ}(w:Point N):ℝ:=yangYang (rpart w) (apart w)/((N:ℝ)*Real.sqrt N)
def optimalValue:ℝ:=Real.pi^2/(6*Real.sqrt 2)
theorem meshD_value:meshD*optimalValue=Real.pi^3/6:=by unfold meshD optimalValue;field_simp <;> ring
private def meshPoly (M V z:ℝ):ℝ:=3*meshD*M*z+2*M*(z^2+z/meshD)+2*M*V*(meshD^2*z^2+4*meshD*z)
theorem grid_error_vanishes (M V:ℝ):Tendsto (fun N:ℕ=> gridError N M V (meshD/Real.sqrt N)/(N:ℝ)) atTop (𝓝 0):=by
  have ct:Continuous (meshPoly M V):=by unfold meshPoly;fun_prop
  have cv:=ct.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.1 scaleN_limit).1
  have zero:meshPoly M V 0=0:=by unfold meshPoly;ring
  rw [zero] at cv
  apply cv.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  let u:=Real.sqrt (N:ℝ)
  have u0:0<u:=by dsimp [u];positivity
  have u2:u^2=(N:ℝ):=Real.sq_sqrt (by positivity)
  change meshPoly M V u⁻¹=gridError N M V (meshD/u)/(N:ℝ)
  unfold gridError meshPoly;rw [←u2];field_simp [u0.ne',meshD_pos.ne'] <;> ring
theorem sharp_upper_eventually {ε:ℝ}(he:0<ε):∀ᶠ N:ℕ in atTop, ∀w:Point N,State 1 w→vacValue w≤optimalValue+ε:=by
  let D:=meshD
  let η:=min 1 (ε*D/Real.pi^3)
  have d0:0<D:=meshD_pos
  have ep:0<η:=lt_min (by norm_num) (by positivity)
  have e1:η≤1:=min_le_left .. 
  have cut:η*(Real.pi^3/2)≤ε*D/2:=by
    have p:η≤ε*D/Real.pi^3:=min_le_right .. 
    have q:=(le_div_iff₀ (by positivity:0<Real.pi^3)).1 p;linarith
  let K:=1/2+Real.pi/2
  have k0:0<K:=by dsimp [K];positivity
  have lim:Tendsto (fun N:ℕ=> K*(refError N (D/Real.sqrt N) η/(N:ℝ))) atTop (𝓝 0):=by
    simpa [refError,D] using (grid_error_vanishes (compactMajor (refWindow η)) (1/(4*Real.pi))).const_mul K
  filter_upwards [eventually_gt_atTop (0:ℕ),lim.eventually_lt_const (show 0<ε*D/2 by positivity)] with N hn small
  intro w S
  have np:0<(N:ℝ):=by exact_mod_cast hn
  let u:=Real.sqrt (N:ℝ)
  have up:0<u:=by dsimp [u];positivity
  have u2:u^2=(N:ℝ):=Real.sq_sqrt np.le
  have scale:(N:ℝ)*(D/u)^2=2*Real.pi^2:=by rw [←u2,←meshD_sq];change u^2*(D/u)^2=D^2;field_simp
  have f:=sharp_finite_upper S (div_pos d0 up) ep e1 scale
  let E:=refError N (D/u) η
  change K*(E/(N:ℝ))<ε*D/2 at small
  have subE:K*E<ε*D/2*N:=by rwa [←mul_div_assoc,div_lt_iff₀ np] at small
  have subC:=mul_le_mul_of_nonneg_right cut np.le
  change D/u*yangYang (rpart w) (apart w)≤Real.pi^3/6*N+K*E+η*(Real.pi^3/2)*N at f
  rw [←meshD_value] at f
  have all:D/u*yangYang (rpart w) (apart w)≤D*(optimalValue+ε)*N:=by change _≤meshD*(optimalValue+ε)*N;dsimp [D] at subE subC;linarith
  change yangYang (rpart w) (apart w)/((N:ℝ)*u)≤optimalValue+ε
  apply (div_le_iff₀ (mul_pos np up)).2
  apply (mul_le_mul_iff_right₀ d0).mp
  have g:=mul_le_mul_of_nonneg_right all up.le
  convert g using 1 <;>field_simp [up.ne'] <;>ring
#print axioms sharp_upper_eventually
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

