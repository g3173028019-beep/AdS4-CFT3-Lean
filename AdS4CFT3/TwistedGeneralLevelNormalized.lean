import AdS4CFT3.TwistedGeneralLevelBins
import AdS4CFT3.TwistedVacuumNormalizedCells
/-! Fixed-level rescaling retains the precise cutoff width T√k/√N. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Set Finset Real
open AdS4CFT3.TwistedContinuumCertificate
def levelWidth (k N:ℕ):ℝ:=sqrt (N:ℝ)/sqrt (k:ℝ)
def levelRadialX {N:ℕ}(k:ℕ)(w:Point N)(i:Fin N):ℝ:=rpart w i/levelWidth k N
def levelValue {N:ℕ}(k:ℕ)(w:Point N):ℝ:=levelYang k (rpart w) (apart w)/((N:ℝ)*(k:ℝ)*levelWidth k N)
theorem level_normalized_cell_lower {N M K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(hN:0<N)(q:Fin N→Option (Fin M))(c:Fin M→ℝ){δ T:ℝ}(dp:0<δ)(tp:0<T)
    (cell:∀k,∀i∈binFiber q (some k),levelRadialX K w i∈Icc (c k) (c k+δ)):
    (∑i,levelRadialX K w i*binAngle q c (levelRadialX K w) i)/(N:ℝ)
    +(∑k:Fin M,binMass q k^2/(δ+T/levelWidth K N)*(m (2*b (c k))-tailErr T/2))≤levelValue K w:=by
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
  have H:=level_closed_test_lower kp S q (fun k=>u*c k) (fun k=>b (c k)) B (mul_nonneg up.le dp.le) tp Bp (fun _=>clipped_bound _) ce (fun k i h=>bin_angle_mem q c _ k h)
  have h:=div_le_div_of_nonneg_right H (show 0≤(N:ℝ)*(K:ℝ)*u by positivity)
  let F:=fun k:Fin M=> ((binFiber q (some k)).card:ℝ)^2/(u*δ+T)*(2*m (2*b (c k))-tailErr T)
  change ((K:ℝ)*(∑i,rpart w i*B i)+(∑k,F k)/2)/((N:ℝ)*(K:ℝ)*u)≤levelValue K w at h
  rw [add_div,div_div,mul_div_assoc,Finset.sum_div,Finset.sum_div] at h
  change (∑i,levelRadialX K w i*B i)/(N:ℝ)+(∑k,binMass q k^2/(δ+T/u)*(m (2*b (c k))-tailErr T/2))≤levelValue K w
  rw [Finset.sum_div];apply le_trans _ h;apply le_of_eq;congr 1
  · rw [Finset.mul_sum];apply sum_congr rfl;intro i _;unfold levelRadialX;change (rpart w i/u*B i)/(N:ℝ)=_;field_simp [kr.ne',up.ne',np.ne'] <;> ring
  · apply sum_congr rfl;intro k _;dsimp [F,binMass]
    rw [←u2];field_simp [up.ne',kr.ne',wpp.ne',dd.ne'] <;>ring

#print axioms level_normalized_cell_lower
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
