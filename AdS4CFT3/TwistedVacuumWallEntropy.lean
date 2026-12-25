import AdS4CFT3.TwistedVacuumWallMass
import AdS4CFT3.TwistedJacobianAsymptotic
/-! # Subextensive total logarithmic angular-wall cost at the genuine vacuum
A single arbitrarily close wall row is not ruled out. What is proved is
the aggregate estimate needed by a product of rowwise Jacobian constants:
Σ log⁺(1/e_i)=o(N√N), using the true diagonal force and the selected
radial/angular empirical laws. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter Finset
open scoped Topology
def wallCut (N:ℕ):ℝ:=1/((N:ℝ)+1)
def wallConstant:ℝ:=wallSlope/2+Real.log 2
def wallEntropy {N:ℕ}(w:Point N):ℝ:=∑i,max 0 (Real.log (1/wallMargin w i))
theorem wallCut_vanishes:Tendsto wallCut atTop (𝓝 0):=tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
theorem wall_entropy_nonneg {N:ℕ}(w:Point N):0≤wallEntropy w:=sum_nonneg (fun i _=>le_max_left ..)
theorem row_entropy_upper {N:ℕ}{w:Point N}(S:State 1 w)(i:Fin N):
    max 0 (Real.log (1/wallMargin w i))≤Real.log ((N:ℝ)+1)+wallConstant+(if wallMargin w i≤wallCut N then |rpart w i|/2 else 0):=by
  let e:=wallMargin w i;have ep:0<e:=wallMargin_pos S i
  have p:0<(N:ℝ)+1:=by positivity
  have ln:0≤Real.log ((N:ℝ)+1):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have cp:0≤wallConstant:=add_nonneg (div_nonneg wallSlope_pos.le (by norm_num)) (Real.log_nonneg (by norm_num))
  change max 0 (Real.log (1/e))≤_+(if e≤wallCut N then _ else _)
  split_ifs with h
  · have n0:0≤(N:ℝ):=Nat.cast_nonneg N
    have norm:(N:ℝ)*e≤1:=by change e≤1/((N:ℝ)+1) at h;have hh:=(le_div_iff₀ p).1 h;linarith
    have v:=mul_le_mul_of_nonneg_right norm wallSlope_pos.le
    have cap:=diagonal_margin_cost S i;change Real.log (1/e)≤|rpart w i|/2+(N:ℝ)*wallSlope*e/2+Real.log 2 at cap
    apply max_le;positivity
    unfold wallConstant;linarith
  · rw [add_zero];apply max_le (add_nonneg ln cp)
    have eh:1/((N:ℝ)+1)<e:=lt_of_not_ge h
    have en:1/e≤(N:ℝ)+1:=(div_le_iff₀ ep).2 (by have t:=(div_lt_iff₀ p).1 eh;linarith)
    exact (Real.log_le_log (by positivity) en).trans (le_add_of_nonneg_right cp)
theorem wall_entropy_bound {N:ℕ}{w:Point N}(S:State 1 w)(hN:0<N):
    wallEntropy w/((N:ℝ)*Real.sqrt N)≤(Real.log ((N:ℝ)+1)+wallConstant)/Real.sqrt N+wallRadiusMass w (wallCut N)/2:=by
  let u:=Real.sqrt (N:ℝ)
  have np:0<(N:ℝ):=by exact_mod_cast hN
  have up:0<u:=by dsimp [u];positivity
  let f:=fun i=>if wallMargin w i≤wallCut N then |radialX w i| else 0
  have one(i:Fin N):(if wallMargin w i≤wallCut N then |rpart w i|/2 else 0)=(u/2)*f i:=by
    dsimp [f];split_ifs
    · unfold radialX;change _=u/2*|rpart w i/u|;rw [abs_div,abs_of_pos up];field_simp [up.ne']
    · ring
  have s:=sum_le_sum (s:=univ) (fun i _=>row_entropy_upper S i)
  simp only [one,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  change wallEntropy w/((N:ℝ)*u)≤(Real.log ((N:ℝ)+1)+wallConstant)/u+((∑i,f i)/(N:ℝ))/2
  apply (div_le_iff₀ (mul_pos np up)).mpr;apply s.trans_eq;field_simp [np.ne',up.ne'] <;>ring
theorem actual_wall_entropy (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N)):
    Tendsto (fun N=>wallEntropy (w N)/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  have hz:Tendsto (fun N:ℕ=>wallConstant/Real.sqrt N) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have x:=((shrinking_wall_radial_mass w S wallCut wallCut_vanishes).div_const 2)
  have lim:=((log_rank_over_sqrt.add hz).add x)
  simp only [add_zero,zero_div,←add_div] at lim
  apply squeeze_zero' (.of_forall (fun N=>div_nonneg (wall_entropy_nonneg _) (by positivity))) _ lim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N np;exact wall_entropy_bound (S N) np
#print axioms actual_wall_entropy
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

