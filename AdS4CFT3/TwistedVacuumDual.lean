import AdS4CFT3.TwistedVacuumNormalizedCells
/-! # Finite microscopic dual certificate with a positive density defect
This estimate simultaneously retains the radial exterior penalty and the
squared deviation of every coarse density. It is applied directly to the
genuine finite-rank solution, without an empirical-limit hypothesis. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Set Finset Real
open AdS4CFT3.TwistedContinuumCertificate
def cellLoss (c d ν:ℝ):ℝ:=d*m (2*b c)*(ν/d-rho0)^2
theorem cell_loss_nonneg (c ν:ℝ){d:ℝ}(hd:0≤d):0≤cellLoss c d ν:=mul_nonneg (mul_nonneg hd (mass_nonneg c)) (sq_nonneg _)
theorem dual_cell (c:ℝ){δ t E ν:ℝ}(dp:0<δ)(tp:0≤t)(en:0≤E)(v0:0≤ν)(v1:ν≤1):
    cellLoss c (δ+t) ν-(δ+t)*background c-E/(2*δ)
    ≤ν*(c*b c-mu)+ν^2/(δ+t)*(m (2*b c)-E/2):=by
  let d:=δ+t
  have dd:0<d:=by unfold d;linarith
  have ν2:ν^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr v1) (show 0≤1+ν by linarith)]
  have cmp:ν^2/d≤1/δ:=(div_le_div_iff₀ dd dp).mpr (by dsimp [d];nlinarith [mul_le_mul_of_nonneg_right ν2 dp.le])
  have tail:=mul_le_mul_of_nonneg_right cmp (by positivity:0≤E/2)
  have eq:ν*(c*b c-mu)+ν^2/d*m (2*b c)=cellLoss c d ν-d*background c+penalty c*ν:=by
    have cert:=linear_certificate c
    rw [show mu=c*b c+2*rho0*m (2*b c)-penalty c by linarith]
    unfold cellLoss background;field_simp [dd.ne'] <;>ring
  change cellLoss c d ν-d*background c-E/(2*δ)≤ν*(c*b c-mu)+ν^2/d*(m (2*b c)-E/2)
  have e:1/δ*(E/2)=E/(2*δ):=by ring
  rw [e] at tail
  linarith [mul_nonneg (penalty_nonneg c) v0]
theorem bin_mass_unit {N M:ℕ}(hN:0<N)(q:Fin N→Option (Fin M))(k:Fin M):binMass q k∈Set.Icc 0 1:=by
  have np:0<(N:ℝ):=by exact_mod_cast hN
  unfold binMass;constructor;positivity
  apply (div_le_iff₀ np).mpr;rw [one_mul];exact_mod_cast (Finset.card_le_univ (binFiber q (some k))).trans_eq (Fintype.card_fin N)
theorem finite_bin_dual {N M:ℕ}{w:Point N}(hN:0<N)(q:Fin N→Option (Fin M))(c:Fin M→ℝ){δ T:ℝ}(dp:0<δ)(tp:0<T)
    (cell:∀k,∀i∈binFiber q (some k),radialX w i∈Set.Icc (c k) (c k+δ))
    (out:∀i∈binFiber q none,m (2*b (radialX w i))=0):
    mu-δ*(Real.pi/4)-(δ+T/Real.sqrt N)*(∑k:Fin M,background (c k))-(M:ℝ)*(tailErr T/(2*δ))
    +(∑k:Fin M,cellLoss (c k) (δ+T/Real.sqrt N) (binMass q k))+(∑i∈binFiber q none,penalty (radialX w i))/(N:ℝ)≤binCS w q c+binInteraction q c δ T:=by
  let x:=radialX w;let B:=binAngle q c x;let e:=δ*(Real.pi/4);let d:=δ+T/Real.sqrt N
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
  have A:=sum_le_sum (s:=univ) (fun (k:Fin M) _=>dual_cell (c k) dp (show 0≤T/Real.sqrt N by positivity) tail (bin_mass_unit hN q k).1 (bin_mass_unit hN q k).2)
  change (∑k:Fin M,(cellLoss (c k) d (binMass q k)-d*background (c k)-tailErr T/(2*δ)))≤∑k:Fin M,(binMass q k*ln k+Q k) at A
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at A
  change mu-e-d*(∑k:Fin M,background (c k))-(M:ℝ)*(tailErr T/(2*δ))+(∑k:Fin M,cellLoss (c k) d (binMass q k))+P/(N:ℝ)≤cs+(∑k:Fin M,Q k)
  linarith
theorem finite_dual_gap {N M:ℕ}{w:Point N}(S:State 1 w)(hN:0<N)(q:Fin N→Option (Fin M))(c:Fin M→ℝ){δ T:ℝ}(dp:0<δ)(tp:0<T)
    (cell:∀k,∀i∈binFiber q (some k),radialX w i∈Set.Icc (c k) (c k+δ))
    (out:∀i∈binFiber q none,m (2*b (radialX w i))=0):
    mu-δ*(Real.pi/4)-(δ+T/Real.sqrt N)*(∑k:Fin M,background (c k))-(M:ℝ)*(tailErr T/(2*δ))
    +(∑k:Fin M,cellLoss (c k) (δ+T/Real.sqrt N) (binMass q k))+(∑i∈binFiber q none,penalty (radialX w i))/(N:ℝ)≤vacValue w:=by
  exact (finite_bin_dual hN q c dp tp cell out).trans (normalized_cell_lower S hN q c dp tp cell)
#print axioms finite_dual_gap
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

