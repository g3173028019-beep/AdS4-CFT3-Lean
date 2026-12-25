import AdS4CFT3.HydroElectricRNTrueSeventhBound
import AdS4CFT3.HydroElectricRNDispersiveSixthRow

/-!
# Propagation of the bounded Robin error through the physical source map

A norm estimate, unlike a formal Taylor coefficient, survives both
sheet recombination and the frequency-dependent removal of the
unphysical Robin denominator. The bound is for each fixed nonzero
physical momentum and each calibrated pair, not uniform as K→0.
-/
noncomputable section
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
open GlobalRN Mixed

theorem combined_seventh_estimate {a k m n x y U V : ℝ} {L R t : ℂ} {C D : ℝ}
    (uv : x*(-k)-y*(-k)=U) (sv : x*(-m)-y*(-n)=V)
    (p : ‖L-(Transfer.masterJet a k m t+modalSixth a k m*t^6)‖≤C*‖t‖^7)
    (q : ‖R-(Transfer.masterJet a k n t+modalSixth a k n*t^6)‖≤D*‖t‖^7) :
    ‖(x:ℂ)*L-(y:ℂ)*R-(Transfer.matrixJet U V k (3*k^2/8+a) t+
      ((k^2*V/2+3*(1+a)*k*U/8:ℝ):ℂ)*t^6)‖≤(‖(x:ℂ)‖*C+‖(y:ℂ)‖*D)*‖t‖^7 := by
  let A:=Transfer.masterJet a k m t+modalSixth a k m*t^6
  let B:=Transfer.masterJet a k n t+modalSixth a k n*t^6
  have eq:(x:ℂ)*A-(y:ℂ)*B=Transfer.matrixJet U V k (3*k^2/8+a) t+((k^2*V/2+3*(1+a)*k*U/8:ℝ):ℂ)*t^6 := by
    unfold A B;rw [←Transfer.combine_jets a t uv sv];push_cast;rw [←pair_sixth uv sv];ring
  rw [←eq,show (x:ℂ)*L-(y:ℂ)*R-((x:ℂ)*A-(y:ℂ)*B)=(x:ℂ)*(L-A)-(y:ℂ)*(R-B) by ring]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul,add_mul]; exact add_le_add (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left p (norm_nonneg _))
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left q (norm_nonneg _))

theorem actual_source_seventh_bound {ι : Type*} {l : Filter ι} {a q ν : ℝ} (ap : 0<a) (ha : a<3)
    (qn : q≠0) (vn : ν≠0) (u v : Source) {s:ι→ℂ} (hs : ∀i,0≤(s i).re) (lg : Tendsto (fun i=>‖s i‖) l atTop) :
    ∃C≥0,∀ᶠ i in l,‖physical ha ν u v q (s i)-(dimensionlessMatrixJet a (q^2) ν u v (s i)⁻¹+
      ((sixthRow a (q^2) ν u v:ℝ):ℂ)*((s i)⁻¹)^6)‖≤C*‖(s i)⁻¹‖^7 := by
  let k:=q^2;let m:=rightRoot a k;let n:=leftRoot a k;have kp:0<k := sq_pos_of_ne_zero qn
  let x:=n*Optical.vertex m ν u*Optical.vertex m ν v/(ν^2*(m-n))
  let y:=m*Optical.vertex n ν u*Optical.vertex n ν v/(ν^2*(m-n))
  obtain ⟨su,pr,d⟩:=root_pair ap kp.le;obtain ⟨sh,sn⟩:=physical_sheets ap kp.le;have opp:=roots_opposite ap kp
  have uv:x*(-k)-y*(-k)=uvMatrix a k ν u v := vertices_uv vn d.ne' pr u v
  have sv:x*(-m)-y*(-n)=secondMatrix a k ν u v := vertices_second vn d.ne' su pr u v
  obtain ⟨C,cp,S,_,A⟩:=master_seventh_bound ha k m (left_ne_zero_of_mul opp.ne) sh
  obtain ⟨D,dp,T,_,B⟩:=master_seventh_bound ha k n (right_ne_zero_of_mul opp.ne) sn
  refine ⟨‖(x:ℂ)‖*C+‖(y:ℂ)‖*D,by positivity,?_⟩
  filter_upwards [eventual_physical_row (ν:=ν) ap ha qn u v hs lg,lg.eventually_gt_atTop S,lg.eventually_gt_atTop T] with i eq h j
  rw [eq];exact combined_seventh_estimate uv sv (A _ _ h) (B _ _ j)

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
