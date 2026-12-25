import AdS4CFT3.HydroElectricRNBoundaryApproximation
import AdS4CFT3.HydroElectricRNMatrixExpansion
import AdS4CFT3.HydroSpectralGlobalRNSecondUV

/-!
# The physical ingoing master combination at large causal frequency

Both sheet roots and their regularized physical response are used.
The two master UV expansions and exact source-map identities fix
all polarizations at once, before restoring force-source dimensions.
-/
noncomputable section
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
open GlobalRN Mixed

def dimensionlessMatrixJet (a k ν : ℝ) (u v : Source) :=
  Transfer.matrixJet (uvMatrix a k ν u v) (secondMatrix a k ν u v) k (3*k^2/8+a)

/-- Actual mode combination, after using both charged polynomial roots. -/
theorem row_expansion {ι : Type*} {l : Filter ι} {a k ν : ℝ} (ap : 0<a) (ha : a<3)
    (kp : 0<k) (vn : ν≠0) (u v : Source) {s : ι→ℂ} (hs : ∀i,0≤(s i).re)
    (lg : Tendsto (fun i=>‖s i‖) l atTop) :
    Tendsto (fun i=>(row ha k (rightRoot a k) (leftRoot a k) ν (hs i) u v-
      dimensionlessMatrixJet a k ν u v (s i)⁻¹)/((s i)⁻¹)^5) l (𝓝 0) := by
  let m:=rightRoot a k; let n:=leftRoot a k
  let x:=n*Optical.vertex m ν u*Optical.vertex m ν v/(ν^2*(m-n))
  let y:=m*Optical.vertex n ν u*Optical.vertex n ν v/(ν^2*(m-n))
  obtain ⟨su,pr,d⟩:=root_pair ap kp.le
  have opp:=roots_opposite ap kp
  have uv:x*(-k)-y*(-k)=uvMatrix a k ν u v := vertices_uv vn d.ne' pr u v
  have sv:x*(-m)-y*(-n)=secondMatrix a k ν u v := vertices_second vn d.ne' su pr u v
  exact Transfer.combine_limits a uv sv (master_fifth ha k m (left_ne_zero_of_mul opp.ne) hs lg)
    (master_fifth ha k n (right_ne_zero_of_mul opp.ne) hs lg)

/-- The removable master-sheet denominator has no support at large |s|,
including paths touching the oscillatory boundary. -/
theorem eventual_physical_row {ι : Type*} {l : Filter ι} {a q ν : ℝ} (ap : 0<a) (ha : a<3)
    (qn : q≠0) (u v : Source) {s : ι→ℂ} (hs : ∀i,0≤(s i).re) (lg : Tendsto (fun i=>‖s i‖) l atTop) :
    ∀ᶠ i in l,physical ha ν u v q (s i)=row ha (q^2) (rightRoot a (q^2)) (leftRoot a (q^2)) ν (hs i) u v := by
  let k:=q^2; let m:=rightRoot a k; let n:=leftRoot a k
  have kp:0<k := sq_pos_of_ne_zero qn; have opp:=roots_opposite ap kp
  obtain ⟨x,y⟩:=physical_sheets ap kp.le
  have eq (r:ℝ) (sh:Sheet a k r) (rn:r≠0) : ∀ᶠ i in l,dressed ha k r (s i)=master ha k r (hs i) := by
    filter_upwards [lg.eventually_gt_atTop ‖(Optical.B k r:ℂ)‖] with i hi
    unfold dressed; rw [dite_eq_left (hs i)]
    apply (reduced_agreement ha sh kp.ne' rn (hs i) _).symm
    intro z; rw [add_eq_zero_iff_eq_neg.mp z,norm_neg] at hi; exact lt_irrefl _ hi
  filter_upwards [eq m x (left_ne_zero_of_mul opp.ne),eq n y (right_ne_zero_of_mul opp.ne)] with i A B
  unfold physical causal row; rw [A,B]

/-- At large frequency the regularized causal response and the master
row coincide exactly, even for a path touching the real-frequency edge. -/
theorem causal_expansion {ι : Type*} {l : Filter ι} {a q ν : ℝ} (ap : 0<a) (ha : a<3)
    (qn : q≠0) (vn : ν≠0) (u v : Source) {s : ι→ℂ} (hs : ∀i,0≤(s i).re)
    (lg : Tendsto (fun i=>‖s i‖) l atTop) :
    Tendsto (fun i=>(physical ha ν u v q (s i)-dimensionlessMatrixJet a (q^2) ν u v (s i)⁻¹)/
      ((s i)⁻¹)^5) l (𝓝 0) := by
  apply (row_expansion ap ha (sq_pos_of_ne_zero qn) vn u v hs lg).congr'
  filter_upwards [eventual_physical_row (ν:=ν) ap ha qn u v hs lg] with i eq; rw [eq]



end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
