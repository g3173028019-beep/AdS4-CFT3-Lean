import AdS4CFT3.HydroSpectralGlobalRNSecondUV
import Mathlib.Analysis.Asymptotics.Ring

/-!
# Absolute third-order bound after both known holographic UV coefficients

Only a bound is claimed at third order. It is sufficient to justify an
ordinary absolutely convergent frequency sum after subtraction of the
leading continuum level. A little-o estimate at second order, by itself,
would not suffice for that purpose.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 580000
open Real Complex Set Filter Asymptotics
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed
open Optical (vertex)

theorem master_third_remainder {ι : Type*} {l : Filter ι} {a : ℝ} (ha : a<3)
    {s : ι → ℂ} (hs : ∀i,0≤(s i).re) (large : Tendsto (fun i=>‖s i‖) l atTop) (k m : ℝ) :
    (fun i=>s i*(s i*(s i*master ha k m (hs i)+(k:ℂ))+(m:ℂ))) =O[l] (fun _=>(1:ℝ)) := by
  let B:ℂ:=(Optical.B k m:ℂ)
  let j:=fun i=>current ha (hs i) (potential a k m) 0
  let y:=fun i=>source ha k m (hs i)
  let r:=fun i=>robin ha k m (hs i)
  let t:=fun i=>(s i)⁻¹
  have invs : Tendsto t l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa only [t,Function.comp_def,norm_inv] using tendsto_inv_atTop_zero.comp large)
  have jb : (fun i=>s i*j i) =O[l] (fun _=>(1:ℝ)) := by
    rw [isBigO_iff]; refine ⟨(‖(k:ℂ)‖+‖weightedDriveD a k m‖)/2+2*‖potential a k m‖^2,?_⟩
    filter_upwards [large.eventually_gt_atTop (2*‖potential a k m‖)] with i h
    have p:0<‖s i‖ := lt_of_le_of_lt (by positivity) h
    rw [norm_mul,norm_one,mul_one,mul_comm]
    exact (le_div_iff₀ p).mp (resolving_current ha (hs i) k m h)
  let H:=fun i=>(k:ℂ)-(k:ℂ)*B*t i-(m:ℂ)*B*(t i)^2
  let G:=fun i=>(k:ℂ)^2/2+(m:ℂ)*B+((m:ℂ)*(k:ℂ)/2)*t i
  have Ht:Tendsto H l (𝓝 (k:ℂ)) := by
    simpa only [H,zero_pow (by decide : 2≠0),mul_zero,sub_zero] using
      (((tendsto_const_nhds (x:=(k:ℂ))).sub (invs.const_mul ((k:ℂ)*B))).sub ((invs.pow 2).const_mul ((m:ℂ)*B)))
  have Gt:Tendsto G l (𝓝 ((k:ℂ)^2/2+(m:ℂ)*B)) := by
    simpa only [G,mul_zero,add_zero] using
      (tendsto_const_nhds (x:=(k:ℂ)^2/2+(m:ℂ)*B)).add (invs.const_mul ((m:ℂ)*(k:ℂ)/2))
  have hy:= (large_axial ha hs large k m).1
  have rd:= (large_robin ha hs large k m).1.inv₀ (by norm_num : (1:ℂ)≠0)
  have jH : (fun i=>H i*(s i*j i)) =O[l] (fun _=>(1:ℝ)) := by
    simpa only [one_mul] using (Ht.isBigO_one ℝ).mul jb
  have gY := (Gt.mul hy).isBigO_one ℝ
  have rb : (fun i=>(H i*(s i*j i)+G i*y i)*(r i/(s i)^2)⁻¹) =O[l] (fun _=>(1:ℝ)) := by
    simpa only [one_mul] using (jH.add gY).mul (rd.isBigO_one ℝ)
  apply rb.congr' _ EventuallyEq.rfl
  filter_upwards [large.eventually_gt_atTop 0,no_ultraviolet_robin_zero ha hs large k m] with i lp rp
  let z:=s i; let N:=numerator ha k m (hs i)
  have n:z≠0 := norm_pos_iff.mp lp
  have rn:r i≠0 := rp
  have eq1 : z*N+(k:ℂ)*r i=(k:ℂ)*(z-B)*j i+((k:ℂ)^2/2-(m:ℂ)*z)*y i := second_numerator ha (hs i) k m
  have eq2 : r i=(z^2+B*z+(k:ℂ)/2)*y i-B*j i := by unfold r B y j z robin normal; ring
  change (((k:ℂ)-(k:ℂ)*B*z⁻¹-(m:ℂ)*B*(z⁻¹)^2)*(z*j i)+
    ((k:ℂ)^2/2+(m:ℂ)*B+((m:ℂ)*(k:ℂ)/2)*z⁻¹)*y i)*(r i/z^2)⁻¹=
    z*(z*(z*(N/r i)+(k:ℂ))+(m:ℂ))
  field_simp [n,rn]
  linear_combination (norm:=ring) -2*z*eq1-2*(m:ℂ)*eq2

theorem row_third_remainder {ι : Type*} {l : Filter ι} {a ν k : ℝ} (ap : 0<a) (ha : a<3)
    (kp : 0≤k) (vn : ν≠0) (u v : Source) {s : ι → ℂ} (hs : ∀i,0≤(s i).re)
    (large : Tendsto (fun i=>‖s i‖) l atTop) :
    (fun i=>s i*(s i*(s i*row ha k (rightRoot a k) (leftRoot a k) ν (hs i) u v-
        (uvMatrix a k ν u v:ℂ))-(secondMatrix a k ν u v:ℂ))) =O[l] (fun _=>(1:ℝ)) := by
  let m:=rightRoot a k; let n:=leftRoot a k
  let A:=n*vertex m ν u*vertex m ν v/(ν^2*(m-n))
  let B:=m*vertex n ν u*vertex n ν v/(ν^2*(m-n))
  obtain ⟨su,pr,d⟩:=root_pair ap kp
  have p:=((master_third_remainder ha hs large k m).const_mul_left (A:ℂ)).sub
    ((master_third_remainder ha hs large k n).const_mul_left (B:ℂ))
  have F : (A:ℂ)*(-(k:ℂ))-(B:ℂ)*(-(k:ℂ))=(uvMatrix a k ν u v:ℂ) := by
    exact_mod_cast vertices_uv vn d.ne' pr u v
  have V : (A:ℂ)*(-(m:ℂ))-(B:ℂ)*(-(n:ℂ))=(secondMatrix a k ν u v:ℂ) := by
    exact_mod_cast vertices_second vn d.ne' su pr u v
  apply p.congr_left; intro i
  change (A:ℂ)*(s i*(s i*(s i*master ha k m (hs i)+(k:ℂ))+(m:ℂ)))-
    (B:ℂ)*(s i*(s i*(s i*master ha k n (hs i)+(k:ℂ))+(n:ℂ)))=
    s i*(s i*(s i*((A:ℂ)*master ha k m (hs i)-(B:ℂ)*master ha k n (hs i))-(uvMatrix a k ν u v:ℂ))-
      (secondMatrix a k ν u v:ℂ))
  rw [←F,←V]; ring

def absorptionRemainder {a : ℝ} (ha : a<3) (ν : ℝ) (u v : Source) (q ω : ℝ) :=
  ω*(boundary ha ν u v q ω).im-uvMatrix a (q^2) ν u v

/-- The signed absorption moment after its true leading continuum term
is subtracted decays quadratically, including at negative frequency. -/
theorem absorption_remainder_bound {a ν q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (u v : Source) : ∃C≥0,∃R:ℝ,∀ω:ℝ,R≤|ω| → ω^2*‖absorptionRemainder ha ν u v q ω‖≤C := by
  let l:=comap (fun ω:ℝ=>|ω|) atTop
  have lg : Tendsto (fun ω:ℝ=>‖lap ω‖) l atTop := by
    simpa only [lap,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      using (show Tendsto (fun x:ℝ=>|x|) l atTop from tendsto_comap)
  obtain ⟨C,H⟩:=isBigO_iff.mp (row_third_remainder ap ha (sq_nonneg q) vn u v realAxis lg)
  obtain ⟨R,r⟩:=eventually_atTop.mp (eventually_comap.mp H)
  refine ⟨max 0 C,le_max_left ..,R,?_⟩; intro ω h
  have e:=r |ω| h ω rfl
  let z:=lap ω; let F:=boundary ha ν u v q ω
  let U:ℂ:=(uvMatrix a (q^2) ν u v:ℂ); let V:ℂ:=(secondMatrix a (q^2) ν u v:ℂ)
  let T:=z*(z*(z*F-U)-V)
  change ‖T‖≤C*‖(1:ℝ)‖ at e
  have E:T.re= -(ω^2)*absorptionRemainder ha ν u v q ω := by
    unfold T z U V F absorptionRemainder
    simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,lap_re,lap_im]; ring
  have b:=Complex.abs_re_le_norm T
  rw [E,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)] at b
  exact b.trans ((e.trans_eq (by simp)).trans (le_max_right ..))

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
