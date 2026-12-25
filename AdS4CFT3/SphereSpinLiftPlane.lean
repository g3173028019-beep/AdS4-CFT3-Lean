import AdS4CFT3.BivectorLift
import AdS4CFT3.LensUnitary
/-! The infinitesimal Spin(8) lift of the simple ambient rotation
x↦〈n,x〉y−〈y,x〉n is the explicit antisymmetrized Clifford product.
This fixes the normalization of the spinorial Lie derivative. -/
noncomputable section
namespace AdS4CFT3.SphereSpinLiftPlane
open HopfClifford SphereSpinConnection SphereSpinDerivatives BivectorLift TrialityTable LensUnitary
open scoped ComplexConjugate
theorem dot_rev (u v : Vec) : dot u v=dot v u := by simp [dot,mul_comm]
theorem dot_add (u x y : Vec) : dot u (x+y)=dot u x+dot u y := by simp [dot,mul_add,Finset.sum_add_distrib]
theorem dot_scale (u x : Vec) (r : ℝ) : dot u (r • x)=r*dot u x := by
  rw [dot_rev,dot_smul_left,dot_rev x u]

def mix (n y : Vec) : Map where
  toFun x := dot n x • y-dot y x • n
  map_add' u v := by simp only [dot_add,add_smul];abel
  map_smul' r u := by simp only [dot_scale,RingHom.id_apply,smul_sub,smul_smul]

theorem mix_skew (n y : Vec) : Skew (mix n y) := by
  rw [skew_iff];intro i j
  simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,dot_unit,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring

def coeffR (u v : Vec) (i j : Axis) : ℝ := u i*v j-v i*u j

private theorem cell_sum (p : Plane) (F : Axis→Axis→ℂ) :
    (∑ i,∑ j,(cell p i j:ℂ)*F i j)=F (a p) (b p)-F (b p) (a p) := by
  simp only [cell,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,sub_mul,ite_mul,
    zero_mul,one_mul,ite_and,Finset.sum_sub_distrib,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

private theorem reorder (F : Axis→Axis→Plane→ℂ) :
    (∑ i,∑ j,∑ p,F i j p)=∑ p,∑ i,∑ j,F i j p := by
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_comm]

theorem two_form (u v : Vec) (F : Axis→Axis→ℂ) :
    (∑ i,∑ j,(coeffR u v i j:ℂ)*F i j)=
      ∑ p,(coeffR u v (a p) (b p):ℂ)*(F (a p) (b p)-F (b p) (a p)) := by
  have hs (i j : Axis) : coeffR u v i j= -coeffR u v j i := by simp [coeffR];ring
  have hr (i j : Axis) : (coeffR u v i j:ℂ)=∑ p,(coeffR u v (a p) (b p):ℂ)*(cell p i j:ℂ) := by
    have e:=congrArg (fun t:ℝ=>(t:ℂ)) (reconstruct (coeffR u v) hs i j);push_cast at e;exact e.symm
  calc _ = ∑ i,∑ j,∑ p,(coeffR u v (a p) (b p):ℂ)*((cell p i j:ℂ)*F i j) := by
         apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
         rw [hr,Finset.sum_mul];apply Finset.sum_congr rfl;intro p _;ring
       _=_ := by rw [reorder];simp only [←Finset.mul_sum,cell_sum]

private theorem component (u v : Vec) (w : Spinor) (s : State) :
    (slash u (slash v w)) s=∑ i,∑ j,((u i:ℂ)*(v j:ℂ))*((gamma i) (gamma j w) s) := by
  simp only [slash,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,
    Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm];repeat' (apply Finset.sum_congr rfl;intro _ _);ring

theorem signed_plane (n y : Vec) :
    lift (mix n y)=(-1/4:ℂ) • (slash n*slash y-slash y*slash n) := by
  apply LinearMap.ext;intro w;funext s
  have h (i j : Axis) : ((n i:ℂ)*(y j:ℂ))*((gamma i) (gamma j w) s) -
      ((y i:ℂ)*(n j:ℂ))*((gamma i) (gamma j w) s)=(coeffR n y i j:ℂ)*((gamma i) (gamma j w) s) := by
    unfold coeffR;push_cast;ring
  change (∑ p,(-(mix n y (unit (a p)) (b p):ℂ)/2) • biv p) w s=
    (-1/4:ℂ)*((slash n (slash y w)) s-(slash y (slash n w)) s)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,component,
    ←Finset.sum_sub_distrib,h,two_form,Finset.mul_sum,mix,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,dot_unit]
  apply Finset.sum_congr rfl;intro p _
  have anti:=congrFun (gamma_anticommute (b p) (a p) (Ne.symm (plane_ne p)) w) s
  rw [anti];change _=(-1/4:ℂ)*((coeffR n y (a p) (b p):ℂ)*(((gamma (a p)) (gamma (b p) w)) s- -((gamma (a p)) (gamma (b p) w)) s))
  simp only [coeffR,biv,Module.End.mul_apply,Pi.smul_apply,smul_eq_mul];push_cast;ring

theorem tangent_plane (n y : Vec) (hy : dot n y=0) :
    lift (mix n y)=(-1/2:ℂ) • intrinsic n y := by
  rw [signed_plane,show slash y*slash n= -(slash n*slash y) by rw [slash_normal_anti n y hy,neg_neg],
    sub_neg_eq_add,←two_smul ℂ _,smul_smul];congr 1;norm_num
end AdS4CFT3.SphereSpinLiftPlane
#print axioms AdS4CFT3.SphereSpinLiftPlane.tangent_plane
