import AdS4CFT3.TwistedABJMOddChainBoundaryProducts
/-! # The actual regularized odd-chain Bethe system has invertible normal IFT
All rows of the finite physical system are retained: m+1 lower rows,
m upper chain rows and one upper spectator row. Their zero-slice
equations become exponentials of the previously inverted chain
normal operator, by independent exact finite-row algebra, not by
inserting a linearization in place of the original nonlinear system.
Consequently analytic solutions exist for every finite length for
which the explicit seed conditions hold. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Finset Complex Filter
namespace ChainSeed
variable {m k:ℕ}(D:ChainSeed m k)

def regularizedLow (i:Fin (m+1))(p:Chart m):ℂ:=
  (D.actualLow p i)^k*∏j,D.regularizedLink i j p
def regularizedHigh (j:Fin (m+1))(p:Chart m):ℂ:=
  D.τ*((D.actualHigh p j)^k*∏i,D.regularizedLink i j p)
def physicalSystem (p:Chart m):Normals m
  | .inl _=>D.regularizedLow 0 p-1
  | .inr (.inl _)=>D.regularizedHigh (Fin.last m) p-1
  | .inr (.inr (.inl i))=>D.regularizedLow i.succ p-1
  | .inr (.inr (.inr j))=>D.regularizedHigh j.castSucc p-1

theorem regularizedLow_analytic(i:Fin (m+1)):AnalyticAt ℂ (D.regularizedLow i) (0,0):=
  ((D.actualLow_analytic i).pow k).mul
    (analytic_prod_finset univ (fun j=>D.regularizedLink i j) (fun j _=>D.regularizedLink_analytic i j))
theorem regularizedHigh_analytic(j:Fin (m+1)):AnalyticAt ℂ (D.regularizedHigh j) (0,0):=
  analyticAt_const.mul (((D.actualHigh_analytic j).pow k).mul
    (analytic_prod_finset univ (fun i=>D.regularizedLink i j) (fun i _=>D.regularizedLink_analytic i j)))
theorem physicalSystem_analytic:AnalyticAt ℂ D.physicalSystem (0,0):=by
  apply AnalyticAt.pi;intro q
  rcases q with q|q
  · exact (D.regularizedLow_analytic 0).sub analyticAt_const
  rcases q with q|q
  · exact (D.regularizedHigh_analytic (Fin.last m)).sub analyticAt_const
  rcases q with i|j
  · exact (D.regularizedLow_analytic i.succ).sub analyticAt_const
  · exact (D.regularizedHigh_analytic j.castSucc).sub analyticAt_const

theorem exp_rescaled_power (K:0<k) (v:ℂ):Complex.exp (v/(k:ℂ))^k=Complex.exp v:=by
  rw [←Complex.exp_nat_mul]
  congr 1;field_simp [show (k:ℂ)≠0 by exact_mod_cast K.ne']
theorem low_power_at_zero_slice(i:Fin (m+1))(v:Normals m):
    (D.actualLow (0,v) i)^k=(D.seedLow i.val)^k*Complex.exp (v (rootLabel m)):=by
  unfold actualLow
  rw [D.lowAt_zero_slice (by have H:=i.isLt;omega),mul_pow,exp_rescaled_power D.positiveLevel]
theorem high_chain_power_at_zero_slice(j:Fin m)(v:Normals m):
    (D.actualHigh (0,v) j.castSucc)^k=(D.seedHigh j.val)^k*Complex.exp (v (rootLabel m)):=by
  unfold actualHigh
  simp only [Fin.val_castSucc,dif_pos j.isLt,aRatio_zero_slice]
  rw [D.lowAt_zero_slice j.isLt.le]
  unfold seedHigh
  rw [←mul_assoc,mul_pow,exp_rescaled_power D.positiveLevel]
theorem spectator_power_at_zero_slice(v:Normals m):
    (D.actualHigh (0,v) (Fin.last m))^k=D.z^k*Complex.exp (v (spectatorLabel m)):=by
  unfold actualHigh spectatorCoordinate
  simp only [Fin.val_last,dif_neg (lt_irrefl m),mul_pow,exp_rescaled_power D.positiveLevel]

theorem normal_low_zero_row(v:Normals m):
    (D.actualLow (0,v) 0)^k*(∏j,D.boundaryLink 0 j v)=
      Complex.exp (normalRows v (rootLabel m)):=by
  rw [D.low_power_at_zero_slice,D.boundary_lower_zero_product]
  change (D.seedLow 0)^k*Complex.exp (v (rootLabel m))*
    (D.leftBoundary 0*Complex.exp (edgeExtended v 0))=
    Complex.exp (v (rootLabel m)+edgeExtended v 0)
  rw [Complex.exp_add]
  have E:=D.boundary_lower_row 0
  rw [D.right_boundary_start,mul_one] at E
  linear_combination (Complex.exp (v (rootLabel m))*Complex.exp (edgeExtended v 0))*E

theorem normal_low_succ_row(i:Fin m)(v:Normals m):
    (D.actualLow (0,v) i.succ)^k*(∏j,D.boundaryLink i.succ j v)=
      Complex.exp (normalRows v (leftEdge i)):=by
  rw [D.low_power_at_zero_slice,D.boundary_lower_succ_product]
  change (D.seedLow (i.val+1))^k*Complex.exp (v (rootLabel m))*
    ((D.leftBoundary (i.val+1)*Complex.exp (edgeExtended v (i.val+1)))*
     (D.rightBoundary (i.val+1)*Complex.exp (v (rightEdge i))))=
    Complex.exp (v (rootLabel m)+v (rightEdge i)+edgeExtended v (i.val+1))
  rw [Complex.exp_add,Complex.exp_add]
  linear_combination (Complex.exp (v (rootLabel m))*Complex.exp (v (rightEdge i))*
    Complex.exp (edgeExtended v (i.val+1)))*(D.boundary_lower_row (i.val+1))

theorem normal_upper_row(j:Fin m)(v:Normals m):
    D.τ*((D.actualHigh (0,v) j.castSucc)^k*(∏i,D.boundaryLink i j.castSucc v))=
      Complex.exp (normalRows v (rightEdge j)):=by
  rw [D.high_chain_power_at_zero_slice,D.boundary_upper_pair_product]
  unfold edgeAValue edgeBValue
  change D.τ*((D.seedHigh j.val)^k*Complex.exp (v (rootLabel m))*
    (D.leftBoundary j.val*Complex.exp (v (leftEdge j))*(D.rightBoundary (j.val+1)*Complex.exp (v (rightEdge j)))))=
    Complex.exp (v (rootLabel m)+v (leftEdge j)+v (rightEdge j))
  rw [Complex.exp_add,Complex.exp_add]
  linear_combination (Complex.exp (v (rootLabel m))*Complex.exp (v (leftEdge j))*Complex.exp (v (rightEdge j)))*
    (D.boundary_upper_row j.val)

theorem normal_spectator_row(v:Normals m):
    D.τ*((D.actualHigh (0,v) (Fin.last m))^k*(∏i,D.boundaryLink i (Fin.last m) v))=
      Complex.exp (normalRows v (spectatorLabel m)):=by
  rw [D.spectator_power_at_zero_slice,D.boundary_upper_spectator_product,mul_one,←mul_assoc,D.spectatorPower,one_mul]
  rfl

theorem physical_boundary_operator:
    (fun v:Normals m=>D.physicalSystem (0,v))=ᶠ[𝓝 0] boundaryExponentialRows:=by
  filter_upwards [eventually_all.mpr (fun i=>eventually_all.mpr (D.regularizedLink_matches_boundary_near_zero i))] with v E
  funext q
  rcases q with q|q
  · cases q
    change D.regularizedLow 0 (0,v)-1=Complex.exp (normalRows v (rootLabel m))-1
    unfold regularizedLow
    simp_rw [E,D.normal_low_zero_row]
  rcases q with q|q
  · cases q
    change D.regularizedHigh (Fin.last m) (0,v)-1=Complex.exp (normalRows v (spectatorLabel m))-1
    unfold regularizedHigh
    simp_rw [E,D.normal_spectator_row]
  rcases q with i|j
  · change D.regularizedLow i.succ (0,v)-1=Complex.exp (normalRows v (leftEdge i))-1
    unfold regularizedLow
    simp_rw [E,D.normal_low_succ_row]
  · change D.regularizedHigh j.castSucc (0,v)-1=Complex.exp (normalRows v (rightEdge j))-1
    unfold regularizedHigh
    simp_rw [E,D.normal_upper_row]

theorem actual_odd_chain_analytic_system:
    ∃G:ℂ→Normals m,G 0=0∧AnalyticAt ℂ G 0∧
      (∀ᶠt:ℂ in 𝓝 0,D.physicalSystem (t,G t)=0):=
  implicit_chain_resolution m D.physicalSystem D.physicalSystem_analytic D.physical_boundary_operator

#print axioms physical_boundary_operator
#print axioms actual_odd_chain_analytic_system
end ChainSeed
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

