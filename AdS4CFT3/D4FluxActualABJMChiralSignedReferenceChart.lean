import AdS4CFT3.D4FluxActualBalancedBlockChartCovariants
import AdS4CFT3.D4FluxActualABJMChiralSignedRowSelection

/-! # True opposite-orientation A,B non-diagonal reference chart

On the open microscopic chart with invertible A₁, write
A₁=B₀, A₂=B₀ R_A, B₁=R_{B1} B₀⁻¹,
B₂=R_{B2} B₀⁻¹. All relative matrices transform by the
same second-node conjugation, while the reference transforms
bifundamentally. This differs from the all-Y same-orientation
ratio chart. The chart realizes arbitrary A,B matrix
configurations with that reference invertible and recovers
the actual ratios. No F-flat or commuting hypothesis is
used in the exact gauge covariance. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralSignedReferenceChart
open Matrix MvPolynomial
open D4FluxActualMultiflavorBlockSemiInvariant (Mat Letters diagonalLetters)
open D4FluxActualReferenceRatioTrace (UnitMat conjugateMatrix conjugateLetters)
open D4FluxActualBalancedBlockChartCovariants (diagonalUnit)
structure ChiralChart (n:ℕ) where
  reference:UnitMat n
  ratio:Letters n
  ratio_zero:ratio 0=1
def realized {n:ℕ} (x:ChiralChart n) :Letters n:=
  fun a=>if a.val<2 then x.reference.val*x.ratio a else x.ratio a*(↑x.reference⁻¹:Mat n)
def twoNodeGauge {n:ℕ} (U V:UnitMat n) (Y:Letters n):Letters n:=
  fun a=>if a.val<2 then U.val*Y a*(↑V⁻¹:Mat n) else V.val*Y a*(↑U⁻¹:Mat n)
def gaugeChart {n:ℕ} (U V:UnitMat n) (x:ChiralChart n):ChiralChart n where
  reference:=U*x.reference*V⁻¹
  ratio:=conjugateLetters V x.ratio
  ratio_zero:=by simp [conjugateLetters,x.ratio_zero]
theorem actual_reference {n:ℕ} (x:ChiralChart n):realized x 0=x.reference.val:=by
  simp [realized,x.ratio_zero]
theorem signed_chart_covariance {n:ℕ} (U V:UnitMat n) (x:ChiralChart n):
    realized (gaugeChart U V x)=twoNodeGauge U V (realized x):=by
  funext a
  by_cases H:a.val<2
  · simp only [realized,twoNodeGauge,H,ite_true,gaugeChart,conjugateLetters,conjugateMatrix,Units.val_mul]
    change (U.val*x.reference.val*(↑V⁻¹:Mat n))*(V.val*x.ratio a*(↑V⁻¹:Mat n))=
      U.val*(x.reference.val*x.ratio a)*(↑V⁻¹:Mat n)
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (↑V⁻¹:Mat n) V.val,Units.inv_mul,Matrix.one_mul]
  · simp only [realized,twoNodeGauge,H,ite_false,gaugeChart,conjugateLetters,conjugateMatrix]
    change (V.val*x.ratio a*(↑V⁻¹:Mat n))*(↑(U*x.reference*V⁻¹)⁻¹:Mat n)=
      V.val*(x.ratio a*(↑x.reference⁻¹:Mat n))*(↑U⁻¹:Mat n)
    rw [_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv]
    simp only [Units.val_mul,Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (↑V⁻¹:Mat n) V.val,Units.inv_mul,Matrix.one_mul]
def makeChart {n:ℕ} (R:UnitMat n) (Y:Letters n) (h:Y 0=R.val):ChiralChart n where
  reference:=R
  ratio:=fun a=>if a.val<2 then (↑R⁻¹:Mat n)*Y a else Y a*R.val
  ratio_zero:=by simp [h]
theorem chart_recovers {n:ℕ} (R:UnitMat n) (Y:Letters n) (h:Y 0=R.val):
    realized (makeChart R Y h)=Y:=by
  funext a
  by_cases E:a.val<2
  · simp only [realized,makeChart,E,ite_true,←Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul]
  · simp only [realized,makeChart,E,ite_false,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
def signedRatios {n:ℕ} (z:Fin n→Fin 4→ℂ):Fin n→Fin 4→ℂ:=
  fun i a=>if a.val<2 then z i a/z i 0 else z i a*z i 0
def cartanChart {n:ℕ} (z:Fin n→Fin 4→ℂ) (h:∀i,z i 0≠0):ChiralChart n where
  reference:=diagonalUnit (fun i=>z i 0) h
  ratio:=diagonalLetters (signedRatios z)
  ratio_zero:=by
    apply Matrix.ext
    intro i j
    by_cases E:i=j <;>simp [diagonalLetters,signedRatios,E,h,Matrix.one_apply]
theorem actual_cartan_chart {n:ℕ} (z:Fin n→Fin 4→ℂ) (h:∀i,z i 0≠0):
    realized (cartanChart z h)=diagonalLetters z:=by
  funext a
  by_cases H:a.val<2
  · simp only [realized,cartanChart,H,ite_true,diagonalUnit,diagonalLetters,signedRatios,diagonal_mul_diagonal]
    congr 1
    funext i
    rw [mul_comm,div_mul_cancel₀ _ (h i)]
  · simp only [realized,cartanChart,H,ite_false,diagonalLetters,signedRatios]
    change diagonal (fun i=>z i a*z i 0)*diagonal (fun i=>(z i 0)⁻¹)=diagonal (fun i=>z i a)
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [mul_assoc,mul_inv_cancel₀ (h i),mul_one]
end AdS4CFT3.D4FluxActualABJMChiralSignedReferenceChart
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedReferenceChart.signed_chart_covariance
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedReferenceChart.actual_cartan_chart
