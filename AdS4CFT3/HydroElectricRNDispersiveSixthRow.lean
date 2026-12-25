import AdS4CFT3.HydroElectricRNActualSixthMaster
import AdS4CFT3.HydroElectricRNCausalRows

/-!
# Pressure-sensitive real dispersion in the physical coupled response

Each true master-sheet coefficient is combined with its original
charge/gravitational source vertex. The common physical causal row
then inherits the sixth coefficient without a high-energy extrapolation
of the real-frequency determinant or a new dispersion relation.
-/
noncomputable section
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
open Real Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
open GlobalRN Mixed

def sixthRow (a k ν : ℝ) (u v : Source) := k^2*secondMatrix a k ν u v/2+3*(1+a)*k*uvMatrix a k ν u v/8

theorem modes_sixth {ι : Type*} {l : Filter ι} {a k m n x y U V : ℝ} {t L R : ι→ℂ}
    (uv : x*(-k)-y*(-k)=U) (sv : x*(-m)-y*(-n)=V)
    (left : Tendsto (fun i=>(L i-Transfer.masterJet a k m (t i))/(t i)^6) l (𝓝 (modalSixth a k m)))
    (right : Tendsto (fun i=>(R i-Transfer.masterJet a k n (t i))/(t i)^6) l (𝓝 (modalSixth a k n))) :
    Tendsto (fun i=>((x:ℂ)*L i-(y:ℂ)*R i-Transfer.matrixJet U V k (3*k^2/8+a) (t i))/(t i)^6) l
      (𝓝 ((k^2*V/2+3*(1+a)*k*U/8:ℝ):ℂ)) := by
  have h:=(left.const_mul (x:ℂ)).sub (right.const_mul (y:ℂ)); rw [pair_sixth uv sv] at h
  push_cast; apply h.congr; intro i; rw [←Transfer.combine_jets a _ uv sv];ring

theorem physical_row_sixth {ι : Type*} {l : Filter ι} {a q ν : ℝ} (ap : 0<a) (ha : a<3)
    (qn : q≠0) (vn : ν≠0) (u v : Source) {s : ι→ℂ} (hs : ∀i,0≤(s i).re) (lg : Tendsto (fun i=>‖s i‖) l atTop) :
    Tendsto (fun i=>(physical ha ν u v q (s i)-dimensionlessMatrixJet a (q^2) ν u v (s i)⁻¹)/((s i)⁻¹)^6) l
      (𝓝 ((sixthRow a (q^2) ν u v:ℝ):ℂ)) := by
  let k:=q^2; let m:=rightRoot a k; let n:=leftRoot a k; have kp:0<k := sq_pos_of_ne_zero qn
  let x:=n*Optical.vertex m ν u*Optical.vertex m ν v/(ν^2*(m-n))
  let y:=m*Optical.vertex n ν u*Optical.vertex n ν v/(ν^2*(m-n))
  obtain ⟨su,pr,d⟩:=root_pair ap kp.le; obtain ⟨sh,sn⟩:=physical_sheets ap kp.le; have opp:=roots_opposite ap kp
  have uv:x*(-k)-y*(-k)=uvMatrix a k ν u v := vertices_uv vn d.ne' pr u v
  have sv:x*(-m)-y*(-n)=secondMatrix a k ν u v := vertices_second vn d.ne' su pr u v
  have base:=modes_sixth uv sv (master_sixth ha k m (left_ne_zero_of_mul opp.ne) sh hs lg)
    (master_sixth ha k n (right_ne_zero_of_mul opp.ne) sn hs lg)
  apply base.congr';filter_upwards [eventual_physical_row (ν:=ν) ap ha qn u v hs lg] with i e; rw [e];rfl

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
