import AdS4CFT3.ToricKahler
/-! Universal projective Grassmann connection. Differentiate the
actual Hermitian projector zz†/(z†z) along an arbitrary horizontal
direction at any unit lift. P(dP∧dP)P and (1−P)(dP∧dP)(1−P) then
give the curvature of the tautological line and quotient in ambient
coordinates, without imposing constant Chern numbers as hypotheses. -/
noncomputable section
namespace AdS4CFT3.ProjectiveProjector
open Complex Matrix
open scoped ComplexConjugate BigOperators
abbrev V (n:ℕ):=Fin n→ℂ
abbrev M (n:ℕ):=Matrix (Fin n) (Fin n) ℂ
def ip {n:ℕ} (x y:V n):ℂ:=dotProduct (fun i=>conj (x i)) y
def out {n:ℕ} (x y:V n):M n:=vecMulVec x (fun i=>conj (y i))
theorem trace_out {n:ℕ} (x y:V n):(out x y).trace=ip y x:=by rw [out,trace_vecMulVec,dotProduct_comm];rfl
theorem mul_out {n:ℕ} (x y u v:V n):out x y*out u v=ip y u • out x v:=by
  ext i j;rw [out,out,vecMulVec_mul_vecMulVec];change x i*(ip y u*conj (v j))=ip y u*(x i*conj (v j));ring
theorem ip_swap {n:ℕ} (x y:V n):ip y x=conj (ip x y):=by simp [ip,dotProduct,map_sum,mul_comm]
theorem ip_addL {n:ℕ} (x y z:V n):ip (x+y) z=ip x z+ip y z:=by simp [ip,dotProduct,add_mul,Finset.sum_add_distrib]
theorem ip_addR {n:ℕ} (x y z:V n):ip x (y+z)=ip x y+ip x z:=by simp [ip,dotProduct,mul_add,Finset.sum_add_distrib]
theorem ip_scaleL {n:ℕ} (a:ℂ) (x y:V n):ip (a • x) y=conj a*ip x y:=by simp [ip,dotProduct,Finset.mul_sum,mul_assoc]
theorem ip_scaleR {n:ℕ} (a:ℂ) (x y:V n):ip x (a • y)=a*ip x y:=by simp [ip,dotProduct,Finset.mul_sum,mul_left_comm]
def projector {n:ℕ} (v:V n):M n:=(ip v v)⁻¹ • out v v
theorem unchanged {n:ℕ} (v:V n) {a:ℂ} (ha:a≠0):projector (a • v)=projector v:=by
  rw [projector,projector,ip_scaleL,ip_scaleR];ext i j
  change (conj a*(a*ip v v))⁻¹*(a*v i*conj (a*v j))=_
  rw [map_mul,_root_.mul_inv_rev,_root_.mul_inv_rev];change _=(ip v v)⁻¹*(v i*conj (v j))
  field_simp [ha,(map_ne_zero (starRingEnd ℂ)).mpr ha] <;> ring
def step {n:ℕ} (u x:V n):M n:=out x u+out u x
theorem derivative {n:ℕ} (u x:V n) (hu:ip u u=1) (hx:ip u x=0):
    HasDerivAt (fun r:ℝ=>projector (u+(r:ℂ) • x)) (step u x) 0:=by
  have hxu:ip x u=0:=by rw [ip_swap u x,hx,map_zero]
  have D (r:ℝ):ip (u+(r:ℂ) • x) (u+(r:ℂ) • x)=1+(r:ℂ)^2*ip x x:=by
    rw [ip_addL,ip_addR,ip_scaleL,ip_scaleR,ip_addR,ip_scaleR,hx,hxu,hu,Complex.conj_ofReal];ring
  have cr:HasDerivAt (fun r:ℝ=>(r:ℂ)) 1 0:=Complex.ofRealCLM.hasDerivAt
  have hD:HasDerivAt (fun r:ℝ=>(1+(r:ℂ)^2*ip x x)⁻¹) 0 0:=by
    have him:(ip x x).im=0:=by have hh:=congrArg Complex.im (ip_swap x x);simp only [Complex.conj_im] at hh;linarith
    have hr:(ip x x).re=(ip x x):=by apply Complex.ext <;> simp [him]
    have dh:HasDerivAt (fun r:ℝ=>(1+r^2*(ip x x).re)⁻¹) 0 0:=by
      simpa using ((((hasDerivAt_id (0:ℝ)).fun_pow 2).mul_const (ip x x).re).const_add 1).fun_inv (by norm_num)
    simpa only [Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_pow,hr,Complex.ofReal_zero] using dh.ofReal_comp
  apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
  have xi:HasDerivAt (fun r:ℝ=>u i+(r:ℂ)*x i) (x i) 0:=by simpa using (cr.mul_const (x i)).const_add (u i)
  have xj:HasDerivAt (fun r:ℝ=>conj (u j)+(r:ℂ)*conj (x j)) (conj (x j)) 0:=by simpa using (cr.mul_const (conj (x j))).const_add (conj (u j))
  have H:=hD.fun_mul (xi.fun_mul xj)
  convert H using 1
  · funext r;change (ip (u+(r:ℂ) • x) (u+(r:ℂ) • x))⁻¹*((u i+(r:ℂ)*x i)*conj (u j+(r:ℂ)*x j))=_
    rw [D,map_add,map_mul,Complex.conj_ofReal]
  · simp only [Complex.ofReal_zero,zero_mul,add_zero,zero_pow (by decide : 2≠0),inv_one,one_mul,zero_add]
    rfl

def S {n:ℕ} (x y:V n):ℂ:=ip x y-ip y x
def W {n:ℕ} (x y:V n):M n:=out x y-out y x
theorem mixed_orth {n:ℕ} (u x y:V n) (hx:ip u x=0) (hy:ip u y=0):
    out u u* W x y=0 ∧ W x y*out u u=0:=by
  have X:ip x u=0:=by rw [ip_swap u x,hx,map_zero]
  have Y:ip y u=0:=by rw [ip_swap u y,hy,map_zero]
  simp [W,mul_sub,sub_mul,mul_out,hx,hy,X,Y]
theorem commutator {n:ℕ} (u x y:V n) (hu:ip u u=1) (hx:ip u x=0) (hy:ip u y=0):
    step u x*step u y-step u y*step u x=W x y+S x y • out u u:=by
  have X:ip x u=0:=by rw [ip_swap u x,hx,map_zero]
  have Y:ip y u=0:=by rw [ip_swap u y,hy,map_zero]
  simp only [step,W,S,add_mul,mul_add,mul_out,hx,hy,X,Y,hu,one_smul,zero_smul,add_zero,zero_add,sub_smul];abel
theorem projected_curvatures {n:ℕ} (u x y:V n) (hu:ip u u=1) (hx:ip u x=0) (hy:ip u y=0):
    let P:=projector u
    let F:=step u x*step u y-step u y*step u x
    (P*F*P=S x y • P) ∧ ((1-P)*F*(1-P)=W x y):=by
  dsimp only;rw [commutator u x y hu hx hy];simp only [projector,hu,inv_one,one_smul]
  have P:out u u*out u u=out u u:=by rw [mul_out,hu,one_smul]
  have E:=mixed_orth u x y hx hy
  simp only [mul_add,add_mul,sub_mul,mul_sub,one_mul,mul_one,Matrix.mul_smul,Matrix.smul_mul,P,E.1,E.2,add_zero,zero_add,sub_zero,sub_self,zero_smul,zero_mul,mul_zero,smul_zero,sub_add,sub_self,sub_zero,and_self] <;> try constructor <;> abel
end AdS4CFT3.ProjectiveProjector
#print axioms AdS4CFT3.ProjectiveProjector.derivative
#print axioms AdS4CFT3.ProjectiveProjector.projected_curvatures
