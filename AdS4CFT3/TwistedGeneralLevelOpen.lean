import AdS4CFT3.TwistedGeneralLevelAngularGap
import AdS4CFT3.TwistedVacuumSamplingGap
/-! The general-level trial angular profile is tested inside the open chamber. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Set Finset Real Filter
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
def levelTestValue {N:ℕ}(K:ℕ)(w:Point N)(a:Fin N→ℝ):ℝ:=levelYang K (rpart w) a/((N:ℝ)*(K:ℝ)*levelWidth K N)
theorem level_open_normalized_cell {N M K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(hN:0<N)(q:Fin N→Option (Fin M))(c:Fin M→ℝ){δ T:ℝ}(dp:0<δ)(tp:0<T)
    (cell:∀k,∀i∈binFiber q (some k),levelRadialX K w i∈Icc (c k) (c k+δ)){τ:ℝ}(lo:0≤τ)(hi:τ<1):
    τ*levelBinCS K w q c+levelBinInteraction K q c δ T≤levelTestValue K w (fun i=>τ*binAngle q c (levelRadialX K w) i):=by
  let B:=binAngle q c (levelRadialX K w)
  let u:=levelWidth K N
  have np:0<(N:ℝ):=by exact_mod_cast hN
  have kr:0<(K:ℝ):=by exact_mod_cast kp
  have up:0<u:=by dsimp [u,levelWidth];positivity
  have u2:u^2*(K:ℝ)=(N:ℝ):=by dsimp [u,levelWidth];rw [div_pow,Real.sq_sqrt np.le,Real.sq_sqrt kr.le];field_simp
  have dd:0<δ+T/u:=by positivity
  have wpp:0<u*δ+T:=by positivity
  have ce(k)(i:Fin N)(hi:i∈binFiber q (some k)): rpart w i∈Icc (u*c k) (u*c k+u*δ):=by
    obtain ⟨h1,h2⟩:=cell k i hi
    change c k≤rpart w i/u at h1;change rpart w i/u≤c k+δ at h2
    have a:=(le_div_iff₀ up).1 h1;have d:=(div_le_iff₀ up).1 h2;constructor <;>linarith
  have Bp(i):|B i|≤Real.pi/4:=by dsimp [B,binAngle];split <;>exact clipped_bound _
  have H:=level_open_test_lower kp S q (fun k=>u*c k) (fun k=>b (c k)) B (mul_nonneg up.le dp.le) tp Bp (fun _=>clipped_bound _) ce (fun k i h=>bin_angle_mem q c _ k h) lo hi

  have h:=div_le_div_of_nonneg_right H (show 0≤(N:ℝ)*(K:ℝ)*u by positivity)
  let F:=fun k:Fin M=> ((binFiber q (some k)).card:ℝ)^2/(u*δ+T)*(2*m (2*b (c k))-tailErr T)
  change ((K:ℝ)*τ*(∑i,rpart w i*B i)+(∑k,F k)/2)/((N:ℝ)*(K:ℝ)*u)≤levelTestValue K w (fun i=>τ*B i) at h
  rw [add_div,div_div,Finset.sum_div] at h
  apply le_trans _ h;apply le_of_eq;congr 1
  · unfold levelBinCS;have ef:(∑i,levelRadialX K w i*B i)=(∑i,rpart w i*B i)/u:=by
      rw [Finset.sum_div];apply sum_congr rfl;intro i _;change rpart w i/u*B i=rpart w i*B i/u;ring
    change τ*((∑i,levelRadialX K w i*B i)/(N:ℝ))=_
    rw [ef];field_simp [kr.ne',up.ne',np.ne'] <;>ring
  · apply sum_congr rfl;intro k _
    change (binMass q k)^2/(δ+T/u)*(m (2*b (c k))-tailErr T/2)=F k/(2*((N:ℝ)*(K:ℝ)*u))
    dsimp [F,binMass]
    rw [←u2];field_simp [up.ne',kr.ne',wpp.ne',dd.ne'] <;>ring

#print axioms level_open_normalized_cell
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
