import AdS4CFT3.HydroSpectralGlobalRNForcedUV
import AdS4CFT3.HydroSpectralGlobalRNCausalTraces

/-!
# Second closed-half-plane ultraviolet coefficient of the sourced RN correlator

For both radial roots the quantity s(s M + k) converges to −m.
The source mixing no longer cancels between roots. Apart from the metric
diagonal term the subleading coefficient is a genuine electric/metric
cross response. No independent OPE coefficients or sum rules are used.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 640000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed
open Optical (vertex)

/-- Cancel the large source terms *before* taking any frequency limits. -/
theorem second_numerator {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (k m : ℝ) :
    s*numerator ha k m hs+(k:ℂ)*robin ha k m hs=
      (k:ℂ)*(s-(Optical.B k m:ℂ))*current ha hs (potential a k m) 0+
        ((k:ℂ)^2/2-(m:ℂ)*s)*source ha k m hs := by
  unfold numerator robin normal; push_cast; ring

theorem master_second_coefficient {ι : Type*} {l : Filter ι} {a : ℝ} (ha : a<3)
    {s : ι → ℂ} (hs : ∀i,0≤(s i).re) (large : Tendsto (fun i=>‖s i‖) l atTop) (k m : ℝ) :
    Tendsto (fun i=>s i*(s i*master ha k m (hs i)+(k:ℂ))) l (𝓝 (-(m:ℂ))) := by
  have invs : Tendsto (fun i=>(s i)⁻¹) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa only [Function.comp_def,norm_inv] using tendsto_inv_atTop_zero.comp large)
  have J:=current_vanishes ha hs large k m
  have S:=(large_axial ha hs large k m).1
  have D:=(large_robin ha hs large k m).1
  have f:=(((tendsto_const_nhds (x:=(1:ℂ))).sub (invs.const_mul (Optical.B k m:ℂ))).mul J).const_mul (k:ℂ)
  have g:=((invs.const_mul ((k:ℂ)^2/2)).sub (tendsto_const_nhds (x:=(m:ℂ)))).mul S
  have t:=(f.add g).div D (by norm_num : (1:ℂ)≠0)
  simp only [mul_zero,sub_zero,zero_sub,mul_one,zero_add,div_one] at t
  apply t.congr'
  filter_upwards [large.eventually_gt_atTop 0,no_ultraviolet_robin_zero ha hs large k m] with i lp nr
  let z:=s i; let Y:=source ha k m (hs i); let j:=current ha (hs i) (potential a k m) 0
  let B:ℂ:=(Optical.B k m:ℂ); let R:=robin ha k m (hs i); let N:=numerator ha k m (hs i)
  have Z : z≠0 := norm_pos_iff.mp lp
  have e : z*N+(k:ℂ)*R=(k:ℂ)*(z-B)*j+((k:ℂ)^2/2-(m:ℂ)*z)*Y := second_numerator ha (hs i) k m
  change ((k:ℂ)*((1-B*z⁻¹)*j)+((k:ℂ)^2/2*z⁻¹-(m:ℂ))*Y)/(R/z^2)=z*(z*(N/R)+(k:ℂ))
  have RN : R≠0 := nr
  field_simp [Z,RN]
  linear_combination (norm:=ring) -2*e

def secondMatrix (a k ν : ℝ) (u v : Source) :=
  (a*k*traceRoot a/(16*ν^2))*(u.1*v.1)-
    a*k/(2*ν)*(u.1*v.2+u.2*v.1)

theorem vertices_second {a k m n ν : ℝ} (vn : ν≠0) (dif : m-n≠0)
    (su : m+n=traceRoot a) (pr : m*n= -(4*a*k)) (u v : Source) :
    (n*vertex m ν u*vertex m ν v/(ν^2*(m-n)))*(-m)-
    (m*vertex n ν u*vertex n ν v/(ν^2*(m-n)))*(-n)=secondMatrix a k ν u v := by
  calc _= -(m*n)*(m+n)/(64*ν^2)*(u.1*v.1)+(m*n)/(8*ν)*(u.1*v.2+u.2*v.1) := by
          unfold vertex; field_simp [vn,dif]; ring
       _=_ := by rw [su,pr]; unfold secondMatrix; ring

theorem row_second_coefficient {ι : Type*} {l : Filter ι} {a ν k : ℝ} (ap : 0<a) (ha : a<3)
    (kp : 0≤k) (vn : ν≠0) (u v : Source) {s : ι → ℂ} (hs : ∀i,0≤(s i).re)
    (large : Tendsto (fun i=>‖s i‖) l atTop) :
    Tendsto (fun i=>s i*(s i*row ha k (rightRoot a k) (leftRoot a k) ν (hs i) u v-
      (uvMatrix a k ν u v:ℂ))) l (𝓝 (secondMatrix a k ν u v:ℂ)) := by
  let m:=rightRoot a k; let n:=leftRoot a k
  let A:=n*vertex m ν u*vertex m ν v/(ν^2*(m-n))
  let B:=m*vertex n ν u*vertex n ν v/(ν^2*(m-n))
  obtain ⟨su,pr,d⟩:=root_pair ap kp
  have t:=((master_second_coefficient ha hs large k m).const_mul (A:ℂ)).sub
    ((master_second_coefficient ha hs large k n).const_mul (B:ℂ))
  have first : (A:ℂ)*(-(k:ℂ))-(B:ℂ)*(-(k:ℂ))=(uvMatrix a k ν u v:ℂ) := by
    exact_mod_cast vertices_uv vn d.ne' pr u v
  have next : (A:ℂ)*(-(m:ℂ))-(B:ℂ)*(-(n:ℂ))=(secondMatrix a k ν u v:ℂ) := by
    exact_mod_cast vertices_second vn d.ne' su pr u v
  rw [next] at t; apply t.congr; intro i
  change (A:ℂ)*(s i*(s i*master ha k m (hs i)+(k:ℂ)))-
    (B:ℂ)*(s i*(s i*master ha k n (hs i)+(k:ℂ)))=
    s i*(s i*((A:ℂ)*master ha k m (hs i)-(B:ℂ)*master ha k n (hs i))-(uvMatrix a k ν u v:ℂ))
  rw [←first]; ring

/-- The regularized *physical* response has both coefficients along
arbitrary, even tangential, ultraviolet paths in the closed half-plane. -/
theorem causal_second_coefficient {ι : Type*} {l : Filter ι} {a ν q : ℝ} (ap : 0<a) (ha : a<3)
    (qn : q≠0) (vn : ν≠0) (u v : Source) {s : ι → ℂ} (hs : ∀i,0≤(s i).re)
    (large : Tendsto (fun i=>‖s i‖) l atTop) :
    Tendsto (fun i=>s i*(s i*physical ha ν u v q (s i)-(uvMatrix a (q^2) ν u v:ℂ)))
      l (𝓝 (secondMatrix a (q^2) ν u v:ℂ)) := by
  let k:=q^2; let m:=rightRoot a k; let n:=leftRoot a k
  have kp : 0<k := sq_pos_of_ne_zero qn
  have opp:=roots_opposite ap kp
  obtain ⟨x,y⟩:=physical_sheets ap kp.le
  have eq (r:ℝ) (sh:Sheet a k r) (rn:r≠0) : ∀ᶠ i in l,dressed ha k r (s i)=master ha k r (hs i) := by
    filter_upwards [large.eventually_gt_atTop ‖(Optical.B k r:ℂ)‖] with i h
    unfold dressed; rw [dite_eq_left (hs i)]
    apply (reduced_agreement ha sh kp.ne' rn (hs i) _).symm
    intro z; rw [add_eq_zero_iff_eq_neg.mp z,norm_neg] at h; exact lt_irrefl _ h
  apply (row_second_coefficient ap ha kp.le vn u v hs large).congr'
  filter_upwards [eq m x (left_ne_zero_of_mul opp.ne),eq n y (right_ne_zero_of_mul opp.ne)] with i A B
  unfold physical causal row; rw [A,B]

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
