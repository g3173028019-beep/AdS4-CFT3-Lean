import AdS4CFT3.TwistedABJMActualAdditiveCandidateHandle
import AdS4CFT3.TwistedABJMActualPrincipalAdditiveDensityRate
/-! # Actual fixed-label additive candidate pressure transfer
For h=H/(N√N), ε_add=E/(N²√N), fixed positive d and genuine
radial mesh s≥s*/√N, the full actual finite handle correction
bound is at most C_*N, hence misses the N√N pressure scale.
This is an explicit scalar control of the true original
microscopic handle (including ordinary row multipliers).
No assumption of a precomputed inverse is introduced. -/
noncomputable section
open scoped Classical Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter
variable {N:ℕ}

def actualAdditiveUniformHandleFactor(d s H E:ℝ)(c:ℝ≥0):ℝ:=
  4*(Real.log (1+(c:ℝ))-Real.log (1-(c:ℝ)))+4*E+4*H+48*H/d+48*H/s

theorem actual_additive_density_handle_linear_bound(hN:0<N){d s s0 H E:ℝ}
    (d0:0<d)(s0p:0<s0)(sP:0<s)(H0:0≤H)(E0:0≤E)
    (S:s0≤s*Real.sqrt N)(c:ℝ≥0):
    actualAdditiveHandleCorrectionBudget N (actualAdditiveDensityRadius N H) d s (actualAdditiveDensityResidual N E) c≤
      actualAdditiveUniformHandleFactor d s0 H E c*(N:ℝ):=by
  let r:=Real.sqrt (N:ℝ)
  let n:ℝ:=N
  let h:=actualAdditiveDensityRadius N H
  let ε:=actualAdditiveDensityResidual N E
  have n0:0<n:=by dsimp [n];exact_mod_cast hN
  have n1:1≤n:=by dsimp [n];exact_mod_cast (show 1≤N by omega)
  have r0:0<r:=Real.sqrt_pos_of_pos (by exact_mod_cast hN)
  have r1:1≤r:=(Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by norm_num;exact_mod_cast (show 1≤N by omega))
  have r2:r^2=n:=Real.sq_sqrt (Nat.cast_nonneg _)
  have rn:r≤n:=by nlinarith [mul_nonneg r0.le (sub_nonneg.mpr r1)]
  have n2h:n^2*h=H*r:=by
    change n^2*(H/(n*r))=H*r
    field_simp [n0.ne',r0.ne'] 
    nlinarith [r2]
  have hB:n^2*h≤H*n:=n2h.trans_le (mul_le_mul_of_nonneg_left rn H0)
  have hc:n^2*(8*h/d)≤8*H*n/d:=by
    calc
      _=8*(n^2*h)/d:=by ring
      _≤8*(H*n)/d:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) d0.le
      _=_:=by ring
  have rs:r/s≤n/s0:=by
    rw [le_div_iff₀ s0p,div_mul_eq_mul_div,div_le_iff₀ sP]
    have P:=mul_le_mul_of_nonneg_right S r0.le
    change s0*r≤s*r*r at P
    rw [mul_assoc,←pow_two,r2] at P
    simpa [mul_comm] using P
  have hw:n^2*(8*h/s)≤8*H*n/s0:=by
    calc
      _=8*(n^2*h)/s:=by ring
      _=8*H*(r/s):=by rw [n2h];ring
      _≤8*H*(n/s0):=mul_le_mul_of_nonneg_left rs (by positivity)
      _=_:=by ring
  have eps:ε≤E:=by
    change E/(n^2*r)≤E
    exact div_le_self E0 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ n1) r1)
  have eB:=mul_le_mul_of_nonneg_left eps n0.le
  unfold actualAdditiveHandleCorrectionBudget actualAdditiveUniformHandleFactor
  change 4*n*(Real.log (1+(c:ℝ))-Real.log (1-(c:ℝ)))+4*n*ε+4*n^2*h+6*n^2*(8*h/d)+6*n^2*(8*h/s)≤_
  calc
    _≤4*n*(Real.log (1+(c:ℝ))-Real.log (1-(c:ℝ)))+4*n*E+4*(H*n)+6*(8*H*n/d)+6*(8*H*n/s0):=by
      have p0:=mul_le_mul_of_nonneg_left eB (by norm_num:0≤(4:ℝ))
      have p1:=mul_le_mul_of_nonneg_left hB (by norm_num:0≤(4:ℝ))
      have p2:=mul_le_mul_of_nonneg_left hc (by norm_num:0≤(6:ℝ))
      have p3:=mul_le_mul_of_nonneg_left hw (by norm_num:0≤(6:ℝ))
      linarith
    _=_:=by change _=(4*(Real.log (1+(c:ℝ))-Real.log (1-(c:ℝ)))+4*E+4*H+48*H/d+48*H/s0)*n;ring

theorem actual_additive_density_handle_budget_subleading
    {d s0 H E:ℝ}(d0:0<d)(s0p:0<s0)(H0:0≤H)(E0:0≤E)
    (s:ℕ→ℝ)(sP:∀N,0<s N)(S:∀N,0<N→s0≤s N*Real.sqrt N)
    {c:ℝ≥0}(c1:c<1):
    Tendsto (fun N:ℕ=>actualAdditiveHandleCorrectionBudget N (actualAdditiveDensityRadius N H)
      d (s N) (actualAdditiveDensityResidual N E) c/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  let C:=actualAdditiveUniformHandleFactor d s0 H E c
  have K0:0≤Real.log (1+(c:ℝ))-Real.log (1-(c:ℝ)):=by
    have c' : (c:ℝ)<1:=by exact_mod_cast c1
    exact sub_nonneg.mpr (Real.log_le_log (sub_pos.mpr c') (by linarith [c.coe_nonneg]))
  have L:=((tendsto_const_nhds (x:=C)).div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have NN(N:ℕ):0≤actualAdditiveHandleCorrectionBudget N (actualAdditiveDensityRadius N H)
      d (s N) (actualAdditiveDensityResidual N E) c/((N:ℝ)*Real.sqrt N):=by
    apply div_nonneg _ (by positivity)
    have h0:0≤actualAdditiveDensityRadius N H:=by unfold actualAdditiveDensityRadius; positivity
    have e0:0≤actualAdditiveDensityResidual N E:=by unfold actualAdditiveDensityResidual; positivity
    have s0_N:=sP N
    unfold actualAdditiveHandleCorrectionBudget
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) K0) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  apply squeeze_zero' (.of_forall NN) _ L
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have r0:0<Real.sqrt (N:ℝ):=Real.sqrt_pos_of_pos n0
  calc
    _≤C*(N:ℝ)/((N:ℝ)*Real.sqrt N):=
      div_le_div_of_nonneg_right (actual_additive_density_handle_linear_bound hN d0 s0p (sP N) H0 E0 (S N hN) c)
        (mul_pos n0 r0).le
    _=_:=by
      change C*(N:ℝ)/((N:ℝ)*Real.sqrt N)=C/Real.sqrt N
      field_simp [n0.ne',r0.ne'] <;>ring

#print axioms actual_additive_density_handle_linear_bound
#print axioms actual_additive_density_handle_budget_subleading
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
