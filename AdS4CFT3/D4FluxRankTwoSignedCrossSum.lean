import AdS4CFT3.D4FluxRankTwoNineCrossFlows
import AdS4CFT3.D4FluxAbelianFirstIndexCharacter

/-! # First non-factorizing rank-two coefficient, including all signs

Normalize to a fixed pair of distinct matched nonnegative GNO
eigenvalues. At the onset the signed nine crossing flows can cancel,
so a single occupation witness does not determine the true deviation
from the independent-color integrand. We sum all nine, including
all root signs and the bosonic doublet weights. The surviving
coefficient is the two endpoint weights of the combined magnetic
charge. Thus the first inter-color correction is nonzero unrefined;
it is not merely a kinematic bound. -/
noncomputable section
namespace AdS4CFT3.D4FluxRankTwoSignedCrossSum
open D4FluxRankTwoNineCrossFlows (Choice Raw index nine present leftShift rightShift)
open D4FluxRankTwoFirstCrossPurity (roots)
open D4FluxRankTwoGroundTransport (bit netL netR)
open D4FluxRankTwoGroundCharacter (chi hom zero one rec peel)
open D4FluxAbelianFirstIndexCharacter (lower forward peel_left)
def kernel (U V:ℤ→ℂ) (D:ℂ) (z:Raw):ℂ:=(-1:ℂ)^(roots z.1).toNat*U (leftShift z)*V (rightShift z)*D^(z.2.1.val+z.2.2.val)
def signed (U V:ℤ→ℂ) (D:ℂ):ℂ:=∑z:Choice,kernel U V D z.val
theorem nine_weights (U V:ℤ→ℂ) (D:ℂ):signed U V D=
    2*U 0*V 0+U (-1)*V 1+U 1*V (-1)-2*D*(U 0*V (-1)+U (-1)*V 0)+D^2*U (-1)*V (-1) := by
  rw [signed,←Equiv.sum_comp index (fun z:Choice=>kernel U V D z.val)]
  change (∑i:Fin 9,kernel U V D (nine i))=_
  simp [Fin.sum_univ_succ,nine,kernel,roots,leftShift,rightShift,netL,netR,bit];ring
def shifted (p:ℕ) (r:ℂ) (d:ℤ):ℂ:=if (p:ℤ)+d<0 then 0 else chi ((p:ℤ)+d).toNat r
theorem center (p:ℕ) (r:ℂ):shifted p r 0=chi p r := by simp [shifted]
theorem raised (p:ℕ) (r:ℂ):shifted p r 1=chi (p+1) r := by simp [shifted];omega
theorem lowered (p:ℕ) (r:ℂ):shifted p r (-1)=lower p r := by
  cases p with
  | zero=>simp [shifted,lower]
  | succ p=>have L:lower (p+1) r=chi p r:=by simpa [lower] using forward p r
            simp [shifted,L]
theorem up (p:ℕ) {r:ℂ} (h:r≠0):chi (p+1) r=(r+r⁻¹)*chi p r-lower p r := by
  cases p with
  | zero=>simp [zero,one,lower]
  | succ p=>have L:lower (p+1) r=chi p r:=by simpa [lower] using forward p r
            rw [L,rec p r h]
theorem endpoint_a (p:ℕ) (r:ℂ):chi p r-r*lower p r=r⁻¹^p := by
  cases p with
  | zero=>simp [zero,lower]
  | succ p=>have L:lower (p+1) r=chi p r:=by simpa [lower] using forward p r
            rw [L,chi,peel_left];unfold chi;ring
theorem endpoint_b (p:ℕ) (r:ℂ):chi p r-r⁻¹*lower p r=r^p := by
  cases p with
  | zero=>simp [zero,lower]
  | succ p=>have L:lower (p+1) r=chi p r:=by simpa [lower] using forward p r
            rw [L,chi,peel];unfold chi;ring
def correction (p q:ℕ) (r:ℂ):ℂ:=signed (shifted p r) (shifted q r) (chi 1 r)
theorem endpoints (p q:ℕ) {r:ℂ} (hr:r≠0):correction p q r=r^(p+q)+r⁻¹^(p+q) := by
  rw [correction,nine_weights];simp only [center,raised,lowered,one,up p hr,up q hr]
  calc
    _=(chi p r-r*lower p r)*(chi q r-r*lower q r)+(chi p r-r⁻¹*lower p r)*(chi q r-r⁻¹*lower q r):=by
       linear_combination 2*lower p r*lower q r*(mul_inv_cancel₀ hr)
    _=_:=by rw [endpoint_a,endpoint_a,endpoint_b,endpoint_b,pow_add,pow_add];ring
theorem unrefined (p q:ℕ):correction p q 1=2 := by rw [endpoints p q one_ne_zero];norm_num
end AdS4CFT3.D4FluxRankTwoSignedCrossSum
#print axioms AdS4CFT3.D4FluxRankTwoSignedCrossSum.endpoints
