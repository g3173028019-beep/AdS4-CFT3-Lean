import AdS4CFT3.TwistedABJMOddChainActualDeterminantCore
/-! Actual determinant scaling from the checked physical score table. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Real Complex Finset Filter Matrix
namespace ChainSeed
variable {m k:ℕ}(D:ChainSeed m k)

theorem scaledDeterminant_boundary:
    D.scaledDeterminant (0,0)=
      (k:ℂ)^2*(∏e:ChainEdges m,D.normalPoleScore (0,0) e)*
        (incidenceDifference m*incidenceSum m).det:=by
  unfold scaledDeterminant
  rw [D.regularMatrix_inverse_base,D.regularMatrix_base]
  simp only [zero_smul,zero_add,Matrix.det_smul,Matrix.det_one,mul_one,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  rw [Matrix.mul_assoc,Matrix.det_mul,Matrix.det_diagonal]
  have Icard:Fintype.card (ChainVertices m)=2*m+2:=by simp [ChainVertices];omega
  have Ecard:Fintype.card (ChainEdges m)=2*m:=by simp [ChainEdges];omega
  rw [Icard,Ecard,pow_add]
  have K:(k:ℂ)≠0:=by exact_mod_cast D.positiveLevel.ne'
  have H:(k:ℂ)^(2*m)*((k:ℂ)⁻¹)^(2*m)=1:=by rw [←mul_pow,mul_inv_cancel₀ K,one_pow]
  calc
    _=(k:ℂ)^2*((k:ℂ)^(2*m)*((k:ℂ)⁻¹)^(2*m))*(∏e:ChainEdges m,D.normalPoleScore (0,0) e)*
        (incidenceDifference m*incidenceSum m).det:=by ring
    _=_:=by rw [H,mul_one]

theorem scaledDeterminant_nonzero:D.scaledDeterminant (0,0)≠0:=by
  rw [D.scaledDeterminant_boundary]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast D.positiveLevel.ne'))
    (prod_ne_zero_iff.mpr fun e _=>D.normalPoleScore_nonzero e)) (signed_edge_gram_nonzero m)

theorem actual_original_logJacobian_update(p:Chart m)(T:p.1≠0)
    (A:∀j,D.aNormal j p.2≠0)(B:∀j,D.bNormal j p.2≠0)
    (L:∀i,D.actualLow p i≠0)(RA:∀j,D.aRatio j p≠0)(RB:∀j,D.bRatio j p≠0)
    (R:configurationRegular (pairedMass D.a D.b p.1) (D.actualLow p) (D.actualHigh p)):
    originalLogJacobian (k:ℂ) (pairedMass D.a D.b p.1) (D.actualLow p) (D.actualHigh p)=
      D.regularMatrix p+incidenceSum m*Matrix.diagonal (fun e=>p.1⁻¹*D.normalPoleScore p e)*incidenceDifference m:=by
  unfold originalLogJacobian regularMatrix
  have E(i j:Fin (m+1)):
      tangentEdge (pairedMass D.a D.b p.1) (D.actualHigh p j/D.actualLow p i)=
        D.regularScore p i j+edgeScores (fun e=>p.1⁻¹*D.normalPoleScore p e) i j:=
    D.exact_scaled_physical_chain_score p T A B L RA RB R i j
  simp_rw [E]
  exact full_original_collision_update _ _ _

private theorem chain_rescaled_determinant_exact (m:ℕ)
    (Am:Matrix (ChainVertices m) (ChainVertices m) ℂ)(d:ChainEdges m→ℂ)
    (W:IsUnit Am.det)(t:ℂ)(T:t≠0):
    t^(2*m)*(Am+incidenceSum m*Matrix.diagonal (fun e=>t⁻¹*d e)*incidenceDifference m).det=
      Am.det*(t • (1:Matrix (ChainEdges m) (ChainEdges m) ℂ)+
        Matrix.diagonal d*incidenceDifference m*Am⁻¹*incidenceSum m).det:=by
  have E:Matrix.diagonal (fun e=>t⁻¹*d e)=t⁻¹ • Matrix.diagonal d:=by
    ext i j;by_cases Z:i=j <;>simp [Z]
  rw [E,Matrix.mul_assoc]
  have C:Fintype.card (ChainEdges m)=2*m:=by simp [ChainEdges];omega
  rw [←C]
  have H:(Am+incidenceSum m*(t⁻¹ • Matrix.diagonal d*incidenceDifference m)).det=
      Am.det*(1+(t⁻¹ • Matrix.diagonal d*incidenceDifference m)*Am⁻¹*incidenceSum m).det:=
    Matrix.det_add_mul (incidenceSum m) (t⁻¹ • Matrix.diagonal d*incidenceDifference m) W
  rw [H]
  have Q:(t • (1:Matrix (ChainEdges m) (ChainEdges m) ℂ)+Matrix.diagonal d*incidenceDifference m*Am⁻¹*incidenceSum m)=
      t • (1+(t⁻¹ • Matrix.diagonal d*incidenceDifference m)*Am⁻¹*incidenceSum m):=by
    simp only [smul_add,Matrix.smul_mul,smul_smul,mul_inv_cancel₀ T,one_smul]
  rw [Q,Matrix.det_smul]
  ring

theorem actual_original_logdet_scaling(p:Chart m)(T:p.1≠0)
    (A:∀j,D.aNormal j p.2≠0)(B:∀j,D.bNormal j p.2≠0)
    (L:∀i,D.actualLow p i≠0)(RA:∀j,D.aRatio j p≠0)(RB:∀j,D.bRatio j p≠0)
    (R:configurationRegular (pairedMass D.a D.b p.1) (D.actualLow p) (D.actualHigh p))
    (W:IsUnit (D.regularMatrix p).det):
    p.1^(2*m)*(originalLogJacobian (k:ℂ) (pairedMass D.a D.b p.1) (D.actualLow p) (D.actualHigh p)).det=
      D.scaledDeterminant p:=by
  rw [D.actual_original_logJacobian_update p T A B L RA RB R]
  exact chain_rescaled_determinant_exact m (D.regularMatrix p) (D.normalPoleScore p) W p.1 T

#print axioms actual_original_logdet_scaling
#print axioms scaledDeterminant_nonzero
end ChainSeed
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain
