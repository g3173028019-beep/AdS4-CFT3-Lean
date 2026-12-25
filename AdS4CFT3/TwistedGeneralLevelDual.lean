import AdS4CFT3.TwistedGeneralLevelNormalized
import AdS4CFT3.TwistedVacuumLower
/-! Universal dual estimate for an independently rescaled microscopic width. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Set Finset Real
open AdS4CFT3.TwistedContinuumCertificate
theorem arbitrary_bin_dual {N M:ℕ}(x:Fin N→ℝ)(hN:0<N)(q:Fin N→Option (Fin M))(c:Fin M→ℝ){δ T t:ℝ}(dp:0<δ)(tp:0≤t)(Tpos:0<T)
    (cell:∀k,∀i∈binFiber q (some k),x i∈Set.Icc (c k) (c k+δ))
    (out:∀i∈binFiber q none,m (2*b (x i))=0):
    mu-δ*(Real.pi/4)-(δ+t)*(∑k:Fin M,background (c k))-(M:ℝ)*(tailErr T/(2*δ))
    +(∑k:Fin M,cellLoss (c k) (δ+t) (binMass q k))+(∑i∈binFiber q none,penalty (x i))/(N:ℝ)≤(∑i,x i*binAngle q c x i)/(N:ℝ)+(∑k:Fin M,binMass q k^2/(δ+t)*(m (2*b (c k))-tailErr T/2)):=by
  let B:=binAngle q c x;let e:=δ*(Real.pi/4);let d:=δ+t
  let row:=fun i=>x i*B i+e-mu
  let ln:=fun k=>c k*b (c k)-mu
  let Q:=fun k=>binMass q k^2/d*(m (2*b (c k))-tailErr T/2)
  let P:=∑i∈binFiber q none,penalty (x i)
  let cs:=(∑i,x i*B i)/(N:ℝ)
  have np:0<(N:ℝ):=by exact_mod_cast hN
  have e0:0≤e:=by dsimp [e];positivity
  have R(k:Fin M)(i:Fin N)(hi:i∈binFiber q (some k)):ln k≤row i:=by
    have h:=cell k i hi
    have dif:|c k-x i|≤δ:=by apply abs_le.mpr;constructor <;>linarith [h.1,h.2]
    have ad: (c k-x i)*b (c k)≤e:=by apply (le_abs_self _).trans;rw [abs_mul];exact mul_le_mul dif (clipped_bound _) (abs_nonneg _) dp.le
    dsimp [ln,row,B];rw [bin_angle_mem q c x k hi];dsimp [e] at ad ⊢;linarith
  have X(i:Fin N)(hi:i∈binFiber q none):penalty (x i)≤row i:=by
    have h:q i=none:=(mem_filter.mp hi).2
    have id:=linear_certificate (x i);rw [out i hi,mul_zero,add_zero] at id
    dsimp [row,B,binAngle];rw [h];dsimp;linarith
  have boundK(k:Fin M):((binFiber q (some k)).card:ℝ)*ln k≤∑i∈binFiber q (some k),row i:=by
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s:=binFiber q (some k)) (fun i hi=>R k i hi))
  have K:=sum_le_sum (s:=univ) (fun k _=>boundK k)
  have O:=sum_le_sum (s:=binFiber q none) (fun i hi=>X i hi)
  have H: P+(∑k:Fin M,((binFiber q (some k)).card:ℝ)*ln k)≤∑i,row i:=(add_le_add O K).trans_eq (split_bins q row)
  have normR:(∑i,row i)/(N:ℝ)=cs+e-mu:=by
    simp only [row,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,cs];field_simp [np.ne'] <;>ring
  have HR:P/(N:ℝ)+(∑k:Fin M,binMass q k*ln k)≤cs+e-mu:=by
    have zz:(∑k:Fin M,((binFiber q (some k)).card:ℝ)*ln k)/(N:ℝ)=∑k,binMass q k*ln k:=by
      rw [Finset.sum_div];apply sum_congr rfl;intro k _;unfold binMass;ring
    have h:=div_le_div_of_nonneg_right H np.le;rw [normR,add_div,zz] at h;exact h
  have tail:0≤tailErr T:=by unfold tailErr;positivity [maj_pos]
  have A:=sum_le_sum (s:=univ) (fun (k:Fin M) _=>dual_cell (c k) dp tp tail (bin_mass_unit hN q k).1 (bin_mass_unit hN q k).2)
  change (∑k:Fin M,(cellLoss (c k) d (binMass q k)-d*background (c k)-tailErr T/(2*δ)))≤∑k:Fin M,(binMass q k*ln k+Q k) at A
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at A
  change mu-e-d*(∑k:Fin M,background (c k))-(M:ℝ)*(tailErr T/(2*δ))+(∑k:Fin M,cellLoss (c k) d (binMass q k))+P/(N:ℝ)≤cs+(∑k:Fin M,Q k)
  linarith

#print axioms arbitrary_bin_dual
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
