import AdS4CFT3.D4FluxM2TorusCalibration
import AdS4CFT3.D4FluxM2TorusMeridian

/-! # Geometry at the critical giant: a helical ring of null geodesics

The collapsed equator is not a regular M2 with the area determinant set
to zero. Its two remaining coordinate tangent vectors have a rank-one
Gram form; subtracting the azimuthal tangent from the time tangent
produces the target-space null generator (1,0,0,−1,1/2). The
five-coordinate metric's geodesic action obeys all five Euler–Lagrange
equations along this equatorial orbit at constant radius. This explains
the critical spin ratio independently of the ill-defined collapsed DBI
derivative. It is a statement about this standard consistent metric
sector, not a quantization of a tensionless membrane. -/
noncomputable section
namespace AdS4CFT3.D4FluxCriticalTorusNullOrbit
open Matrix Real
open D4FluxM2TorusCalibration
abbrev V:=Fin 5→ℝ
def gen:V:=![1,0,0,-1,1/2]
def orbit (r φ y t:ℝ):V:=![t,r,π/2,φ-t,y+t/2]
def coeff (x:V):V:=![-g (x 1),(g (x 1))⁻¹,(x 1)^2,az (x 1) (x 2),4]
def worldlineL (x v:V):ℝ:=(∑i:Fin 5,coeff x i*(v i)^2)/2
def momentum (x v:V) (i:Fin 5):ℝ:=deriv (fun a:ℝ=>worldlineL x (Function.update v i a)) (v i)
def force (x v:V) (i:Fin 5):ℝ:=deriv (fun a:ℝ=>worldlineL (Function.update x i a) v) (x i)
theorem tangent (r φ y t:ℝ) (i:Fin 5):HasDerivAt (fun s=>orbit r φ y s i) (gen i) t := by
  fin_cases i
  · exact hasDerivAt_id' t
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact (hasDerivAt_id' t).const_sub φ
  · convert ((hasDerivAt_id' t).div_const 2).const_add y using 1 <;> norm_num [orbit,gen]
theorem collapse_gram {r w:ℝ} (rad:r^2=2*w) : pull r (π/2) 0 0 w (w+1/2) 0=
    (2*w*(1+2*w)) • (!![1,0,1;0,0,0;1,0,1]:Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [metric_pullback];unfold localMetric az lineSq g
  ext i j;fin_cases i <;> fin_cases j <;> simp [rad] <;> ring
theorem kernel {r w:ℝ} (h:0<w) (rad:r^2=2*w) (v:Fin 3→ℝ) :
    (pull r (π/2) 0 0 w (w+1/2) 0).mulVec v=0 ↔ v 0+v 2=0 := by
  rw [collapse_gram rad]
  have pos:2*w*(1+2*w)≠0:=by positivity
  constructor
  · intro F
    have X:=congrFun F 0
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at X
    apply (mul_eq_zero.mp (show (2*w*(1+2*w))*(v 0+v 2)=0 by linear_combination X)).resolve_left pos
  · intro F;ext i;fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> linear_combination 2*w*(1+2*w)*F
theorem generator (w:ℝ) :
    (jac 0 0 w (w+1/2) 0).mulVec (![1,0,-1]:Fin 3→ℝ)=gen := by
  ext i;fin_cases i <;> norm_num [jac,gen,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
theorem on_generator (x:V):worldlineL x gen=((x 1)^2*(sin (x 2))^2-(x 1)^2)/2 := by
  norm_num [worldlineL,coeff,gen,Fin.sum_univ_succ,g,az];ring
theorem null (r φ y t:ℝ):worldlineL (orbit r φ y t) gen=0 := by
  rw [on_generator];change (r^2*(sin (π/2))^2-r^2)/2=0;simp
private theorem quadratic (A C z:ℝ) : deriv (fun a:ℝ=>A*a^2+C) z=2*A*z := by
  have p:=((((hasDerivAt_id' z).pow 2).const_mul A).add_const C).deriv
  convert p using 1 <;> ring
theorem momentum_of_metric (x v:V) (i:Fin 5):momentum x v i=coeff x i*v i := by
  let c:ℝ:=∑j∈(Finset.univ.erase i), coeff x j*(v j)^2
  have unchanged (a:ℝ) : (∑j∈(Finset.univ.erase i), coeff x j*(Function.update v i a j)^2)=c:=by
    apply Finset.sum_congr rfl
    intro j hj;rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have q:(fun a:ℝ=>worldlineL x (Function.update v i a))=fun a=>coeff x i/2*a^2+c/2:=by
    funext a;unfold worldlineL
    rw [←Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),Function.update_self,unchanged];ring
  rw [momentum,q,quadratic];ring
theorem canonical (r φ y t:ℝ) : momentum (orbit r φ y t) gen = ![-g r,0,0,-r^2,2] := by
  funext i;rw [momentum_of_metric];fin_cases i <;>norm_num [coeff,orbit,gen,az]
theorem force_zero (r φ y t:ℝ) (i:Fin 5):force (orbit r φ y t) gen i=0 := by
  let x:=orbit r φ y t
  by_cases n:i=2
  · subst i
    have q:(fun a=>worldlineL (Function.update x 2 a) gen)=fun a=>(r^2*(sin a)^2-r^2)/2:=by
      funext a;rw [on_generator,Function.update_self,Function.update_of_ne (by decide : (1:Fin 5)≠2)];rfl
    change deriv (fun a=>worldlineL (Function.update x 2 a) gen) (π/2)=0
    rw [q]
    have d:=(((((hasDerivAt_sin (π/2)).pow 2).const_mul (r^2)).sub_const (r^2)).div_const 2).deriv
    simpa only [Pi.pow_apply,cos_pi_div_two,mul_zero,zero_div] using d
  · have q:(fun a=>worldlineL (Function.update x i a) gen)=fun _=>0:=by
      funext a;rw [on_generator,Function.update_of_ne (Ne.symm n)]
      have e:x 2=π/2:=rfl;rw [e];simp
    change deriv (fun a=>worldlineL (Function.update x i a) gen) (x i)=0;rw [q,deriv_const]
theorem geodesic (r φ y t:ℝ) (i:Fin 5) :
    deriv (fun τ=>momentum (orbit r φ y τ) gen i) t=force (orbit r φ y t) gen i := by
  have q:(fun τ=>momentum (orbit r φ y τ) gen i)=fun _=> ![-g r,0,0,-r^2,2] i:=by
    funext τ;rw [canonical]
  rw [q,deriv_const,force_zero]
theorem charge_ratios {r w:ℝ} (rad:r^2=2*w) (φ y t:ℝ) :
    let p:V:=momentum (orbit r φ y t) gen;
    -p 3=w*p 4 ∧ -p 0= -p 3+p 4/2 := by
  dsimp only;rw [canonical];norm_num [g,rad];constructor <;> ring
end AdS4CFT3.D4FluxCriticalTorusNullOrbit
#print axioms AdS4CFT3.D4FluxCriticalTorusNullOrbit.geodesic
#print axioms AdS4CFT3.D4FluxCriticalTorusNullOrbit.kernel
