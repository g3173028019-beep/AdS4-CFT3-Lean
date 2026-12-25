import AdS4CFT3.MellinBPSOriginalFlatSpectralWeight
import AdS4CFT3.MellinBPSFlatSpinKinematics
import AdS4CFT3.MellinOddKKCompositionQuadrature
/-!
# Reindex the genuine two-polarization × KK spectrum, including all edges

The physical supermultiplet starts at r=1, while the finite signed
spectral identity starts at z=r−i−j=0. At i=j=0 this would add the
untransmitted cubic endpoint r=0. Its homogeneous energy tensor, not
the analytic continuation of a nonzero endpoint residue, is identically
zero. The finite change of domain explicitly accounts for this edge.
-/
namespace AdS4CFT3.MellinBPSFlatPhysicalReindex
open Finset
open MellinAllBPSExchangeSupport (Weights high low transmits pair allowed E Chan common_width)
open MellinAllBPSExchangeResidue (total scale kt ku ks)
open MellinAllBPSChannelKinematics (degree degree_physical)
open MellinAllBPSMeromorphicExchange (legs live)
open MellinAllBPSComplexShell (Label labels)
open MellinAllBPSFlatNumerator (homogeneous)
open MellinAllBPSPhysicalFlatPlane (pref direct)
open MellinAllBPSHighEnergyRay (mass)
open MellinBPSFlatFactorialResidue (common)
open MellinBPSOriginalFlatSpectralWeight (weights with_polar omitted)
open MellinOddKKCompositionQuadrature (prune)
noncomputable section

def width (k:Weights):Prop:=high k=low k+2*degree k

theorem crossed_width {k:Weights} (ok:allowed k) (x:Chan):width (pair k x):=by
  unfold width;rw [degree_physical ok x,common_width ok x]

theorem multiplets (k:Weights) (h:width k):
    legs k=(range (degree k-1)).image (fun r=>low k+2*(r+1)):=by
  ext p;rw [live,mem_image];unfold transmits width at *
  constructor
  · rintro ⟨a,b,c⟩;refine ⟨(p-low k)/2-1,mem_range.mpr (by omega),by omega⟩
  · rintro ⟨r,hr,rfl⟩;have R:=mem_range.mp hr;omega

theorem legsum {T:Type*} [AddCommMonoid T] (k:Weights) (h:width k) (f:ℕ→T):
    ∑p∈legs k,f p=∑r∈range (degree k-1),f (low k+2*(r+1)):=by
  rw [multiplets k h,sum_image];intro i hi j hj H;dsimp only at H;omega

theorem tensor_sum {T:Type*} [AddCommMonoid T] (k:Weights) (h:width k) (f:Label→T):
    ∑a∈labels k,f a=∑i∈range (degree k+1),∑j∈range (degree k-i+1),
      ∑r∈range (degree k-1),f (i,j,low k+2*(r+1)):=by
  unfold labels;simp only [product_eq_sprod];rw [sum_filter,sum_product];apply sum_congr rfl;intro i hi
  rw [sum_product];rw [prune _ (by omega:degree k-i≤degree k)]
  · apply sum_congr rfl;intro j hj;have I:=mem_range.mp hi;have J:=mem_range.mp hj
    have H:i+j≤degree k:=by omega
    simpa only [ite_eq_left H] using legsum k h (fun p=>f (i,j,p))
  · intro j J M;have I:=mem_range.mp hi
    have H:¬i+j≤degree k:=by omega
    simp only [ite_eq_right H,sum_const_zero]

theorem shift {T:Type*} [AddCommMonoid T] (f:ℕ→T) {e h:ℕ} (E0:0<e) (H:h≤e)
    (edge:f 0=0) (cut:∀j,j<h→f j=0):
    ∑r∈range (e-1),f (r+1)=∑z∈range (e-h),f (h+z):=by
  have P:∑r∈range e,f r=∑r∈range (e-1),f (r+1):=by
    conv_lhs=>rw [show e=(e-1)+1 by omega,sum_range_succ']
    rw [edge,add_zero]
  rw [←P];conv_lhs=>rw [show e=h+(e-h) by omega,sum_range_add]
  rw [sum_eq_zero (fun j hj=>cut j (mem_range.mp hj)),zero_add]

def object (N:ℝ) (k:Weights) (i j r:ℕ) (s t u X Y Z:ℂ):ℂ:=
  if i+j≤r then X^(degree k-i-j)*Y^i*Z^j*
    (scale N k*common (total k)*(weights (low k) (degree k) (ks k/2)
      (kt k/2) (ku k/2) r i j:ℝ):ℝ)*homogeneous k (low k+2*r) i j t u/s else 0

theorem edge {k:Weights} (ev:(total k)%2=0) (i j:ℕ) {s t u:ℂ} (plane:s+t+u=0)
    (N:ℝ) (X Y Z:ℂ):object N k i j 0 s t u X Y Z=0:=by
  unfold object;split_ifs with H
  · obtain rfl:i=0:=by omega
    obtain rfl:j=0:=by omega
    have K:=MellinBPSFlatSpinKinematics.actual ev 0 0 0 plane
    norm_num at K;rw [show low k+2*0=low k by omega,K,mul_zero,zero_div]
  · rfl

theorem genuine {k:Weights} (h:width k) (ev:(total k)%2=0) {i j r:ℕ}
    (rpos:0<r) (rend:r<degree k) (N:ℝ) (s t u X Y Z:ℂ):
    let p:=low k+2*r
    pref N k (i,j,p) X Y Z*homogeneous k p i j t u*(mass k p:ℂ)/s=
      object N k i j r s t u X Y Z:=by
  let p:=low k+2*r
  have ok:transmits k p:=by unfold transmits width p at *;omega
  have L:MellinBPSAllColorFactorials.level k p=r:=by unfold MellinBPSAllColorFactorials.level p;omega
  dsimp only;unfold object;split_ifs with K
  · rw [mul_right_comm,with_polar ok ev (by omega)];rw [L]
  · rw [omitted ok ev (by omega),zero_mul,zero_mul,zero_div]

theorem original {k:Weights} (h:width k) (ev:(total k)%2=0) (E0:0<degree k)
    (N:ℝ) {s t u:ℂ} (plane:s+t+u=0) (X Y Z:ℂ):
    direct N k s t u X Y Z=
      ∑i∈range (degree k+1),∑j∈range (degree k-i+1),∑z∈range (degree k-i-j),
        object N k i j (i+j+z) s t u X Y Z:=by
  unfold direct;rw [tensor_sum k h]
  apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj
  have I:=mem_range.mp hi;have J:=mem_range.mp hj;have H:i+j≤degree k:=by omega
  calc
    _=∑r∈range (degree k-1),object N k i j (r+1) s t u X Y Z:=by
      apply sum_congr rfl;intro r hr
      exact genuine h ev (by omega) (by have:=mem_range.mp hr;omega) N s t u X Y Z
    _=_:=by rw [show degree k-i-j=degree k-(i+j) by omega]
            exact shift (fun r=>object N k i j r s t u X Y Z) E0 H (edge ev i j plane N X Y Z)
              (fun z hz=>by unfold object;rw [ite_eq_right (by omega)])

#print axioms original
end
end AdS4CFT3.MellinBPSFlatPhysicalReindex
