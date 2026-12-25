import AdS4CFT3.TwistedVacuumBinning
import AdS4CFT3.TwistedVacuumLimsup
/-! # Normalized cell comparison at the actual vacuum
Exact finite-rank algebra retains the microscopic cutoff as the true
additive width T/√N. The cell sampler makes no density assumption. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Set Finset Real
open AdS4CFT3.TwistedContinuumCertificate
def radialX {N:ℕ}(w:Point N)(i:Fin N):ℝ:=rpart w i/Real.sqrt N
def binMass {N M:ℕ}(q:Fin N→Option (Fin M))(k:Fin M):ℝ:=((binFiber q (some k)).card:ℝ)/(N:ℝ)
def binAngle {N M:ℕ}(q:Fin N→Option (Fin M))(c:Fin M→ℝ)(x:Fin N→ℝ)(i:Fin N):ℝ:=
  match q i with |none=>b (x i)|some k=> b (c k)
theorem bin_angle_mem {N M:ℕ}(q:Fin N→Option (Fin M))(c:Fin M→ℝ)(x:Fin N→ℝ)(k:Fin M){i:Fin N}(h:i∈binFiber q (some k)):
    binAngle q c x i=b (c k):=by have e: q i=some k:=(mem_filter.mp h).2;simp [binAngle,e]
def binCS {N M:ℕ}(w:Point N)(q:Fin N→Option (Fin M))(c:Fin M→ℝ):ℝ:=(∑i,radialX w i*binAngle q c (radialX w) i)/(N:ℝ)
def binInteraction {N M:ℕ}(q:Fin N→Option (Fin M))(c:Fin M→ℝ)(δ T:ℝ):ℝ:=∑k:Fin M,binMass q k^2/(δ+T/Real.sqrt N)*(m (2*b (c k))-tailErr T/2)
def testValue {N:ℕ}(w:Point N)(a:Fin N→ℝ):ℝ:=yangYang (rpart w) a/((N:ℝ)*Real.sqrt N)
theorem open_normalized_cell {N M:ℕ}{w:Point N}(S:State 1 w)(hN:0<N)(q:Fin N→Option (Fin M))(c:Fin M→ℝ){δ T:ℝ}(dp:0<δ)(tp:0<T)
    (cell:∀k,∀i∈binFiber q (some k),radialX w i∈Icc (c k) (c k+δ)){τ:ℝ}(lo:0≤τ)(hi:τ<1):
    τ*binCS w q c+binInteraction q c δ T≤testValue w (fun i=>τ*binAngle q c (radialX w) i):=by
  let B:=binAngle q c (radialX w)
  let u:=Real.sqrt (N:ℝ)
  have np:0<(N:ℝ):=by exact_mod_cast hN
  have up:0<u:=by unfold u;positivity
  have u2:u^2=(N:ℝ):=Real.sq_sqrt np.le
  have dd:0<δ+T/u:=by positivity
  have wpp:0<u*δ+T:=by positivity
  have ce(k)(i:Fin N)(hi:i∈binFiber q (some k)): rpart w i∈Icc (u*c k) (u*c k+u*δ):=by
    obtain ⟨h1,h2⟩:=cell k i hi
    change c k≤rpart w i/u at h1;change rpart w i/u≤c k+δ at h2
    have a:=(le_div_iff₀ up).1 h1;have d:=(div_le_iff₀ up).1 h2;constructor <;>linarith
  have Bp(i):|B i|≤Real.pi/4:=by dsimp [B,binAngle];split <;>exact clipped_bound _
  have H:=open_test_lower S q (fun k=>u*c k) (fun k=>b (c k)) B (mul_nonneg up.le dp.le) tp Bp (fun _=>clipped_bound _) ce (fun k i h=>bin_angle_mem q c _ k h) lo hi

  have h:=div_le_div_of_nonneg_right H (mul_nonneg np.le up.le)
  let F:=fun k:Fin M=> ((binFiber q (some k)).card:ℝ)^2/(u*δ+T)*(2*m (2*b (c k))-tailErr T)
  change (τ*(∑i,rpart w i*B i)+(∑k,F k)/2)/((N:ℝ)*u)≤testValue w (fun i=>τ*B i) at h
  rw [add_div,div_div,Finset.sum_div] at h
  apply le_trans _ h;apply le_of_eq;congr 1
  · unfold binCS;have ef:(∑i,radialX w i*B i)=(∑i,rpart w i*B i)/u:=by
      rw [Finset.sum_div];apply sum_congr rfl;intro i _;change rpart w i/u*B i=rpart w i*B i/u;ring
    change τ*((∑i,radialX w i*B i)/(N:ℝ))=_
    rw [ef];ring
  · apply sum_congr rfl;intro k _
    change (binMass q k)^2/(δ+T/u)*(m (2*b (c k))-tailErr T/2)=F k/(2*((N:ℝ)*u))
    dsimp [F,binMass]
    rw [←u2];field_simp [up.ne',wpp.ne',dd.ne'] <;>ring
theorem normalized_cell_lower {N M:ℕ}{w:Point N}(S:State 1 w)(hN:0<N)(q:Fin N→Option (Fin M))(c:Fin M→ℝ){δ T:ℝ}(dp:0<δ)(tp:0<T)
    (cell:∀k,∀i∈binFiber q (some k),radialX w i∈Icc (c k) (c k+δ)):
    (∑i,radialX w i*binAngle q c (radialX w) i)/(N:ℝ)
    +(∑k:Fin M,binMass q k^2/(δ+T/Real.sqrt N)*(m (2*b (c k))-tailErr T/2))≤vacValue w:=by
  let B:=binAngle q c (radialX w)
  let u:=Real.sqrt (N:ℝ)
  have np:0<(N:ℝ):=by exact_mod_cast hN
  have up:0<u:=by unfold u;positivity
  have u2:u^2=(N:ℝ):=Real.sq_sqrt np.le
  have dd:0<δ+T/u:=by positivity
  have wpp:0<u*δ+T:=by positivity
  have ce(k)(i:Fin N)(hi:i∈binFiber q (some k)): rpart w i∈Icc (u*c k) (u*c k+u*δ):=by
    obtain ⟨h1,h2⟩:=cell k i hi
    change c k≤rpart w i/u at h1;change rpart w i/u≤c k+δ at h2
    have a:=(le_div_iff₀ up).1 h1;have d:=(div_le_iff₀ up).1 h2;constructor <;>linarith
  have Bp(i):|B i|≤Real.pi/4:=by dsimp [B,binAngle];split <;>exact clipped_bound _
  have H:=closed_test_lower S q (fun k=>u*c k) (fun k=>b (c k)) B (mul_nonneg up.le dp.le) tp Bp (fun _=>clipped_bound _) ce (fun k i h=>bin_angle_mem q c _ k h)
  have h:=div_le_div_of_nonneg_right H (mul_nonneg np.le up.le)
  let F:=fun k:Fin M=> ((binFiber q (some k)).card:ℝ)^2/(u*δ+T)*(2*m (2*b (c k))-tailErr T)
  change ((∑i,rpart w i*B i)+(∑k,F k)/2)/((N:ℝ)*u)≤vacValue w at h
  rw [add_div,div_div,Finset.sum_div,Finset.sum_div] at h
  change (∑i,radialX w i*B i)/(N:ℝ)+(∑k,binMass q k^2/(δ+T/u)*(m (2*b (c k))-tailErr T/2))≤vacValue w
  rw [Finset.sum_div];apply le_trans _ h;apply le_of_eq;congr 1
  · apply sum_congr rfl;intro i _;unfold radialX;change (rpart w i/u*B i)/(N:ℝ)=_;ring
  · apply sum_congr rfl;intro k _;dsimp [F,binMass]
    rw [←u2];field_simp [up.ne',wpp.ne',dd.ne'] <;>ring
#print axioms normalized_cell_lower
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

