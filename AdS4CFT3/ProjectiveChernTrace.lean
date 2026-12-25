import AdS4CFT3.ProjectiveProjector
/-! Chern--Weil traces from the two actual projective Grassmann curvatures.
Tangent is Hom(tautological line, quotient), normal of a linear hyperplane
is Hom(tautological line, fixed orthogonal line). Traces are taken on the
ambient complex matrices by extending tangent action by zero on the line. -/
noncomputable section
namespace AdS4CFT3.ProjectiveChernTrace
open ProjectiveProjector Matrix Complex
open scoped BigOperators ComplexConjugate
def Q {m:ℕ} (u:V m):M m:=1-out u u
def T {m:ℕ} (u x y:V m):M m:=W x y-S x y • Q u
theorem quotient {n:ℕ} (u:V (n+1)) (hu:ip u u=1):
    Q u*Q u=Q u ∧ (Q u).trace=(n:ℂ):=by
  constructor
  · simp only [Q,mul_sub,sub_mul,one_mul,mul_one,mul_out,hu,one_smul,sub_self,sub_zero]
  · simp only [Q,trace_sub,trace_one,Fintype.card_fin,trace_out,hu,Nat.cast_add,Nat.cast_one];ring
theorem orbit {m:ℕ} (u x y:V m) (hx:ip u x=0) (hy:ip u y=0):
    Q u*W x y=W x y ∧ W x y*Q u=W x y:=by
  have h:=mixed_orth u x y hx hy
  simp [Q,sub_mul,mul_sub,h.1,h.2]
/-- Curvature on Hom(S,Q) is left quotient curvature minus right line curvature;
transport through v↦v u† directly identifies its matrix with T. -/
theorem tangent_hom {m:ℕ} (u x y v:V m) (hu:ip u u=1) (hv:ip u v=0):
    W x y*out v u-out v u*(S x y • out u u)=T u x y*out v u:=by
  simp only [T,Q,sub_mul,one_mul,Matrix.smul_mul,Matrix.mul_smul,mul_out,hv,hu,zero_smul,one_smul,sub_zero]
/-- Test a transverse normal vector in the same ambient space (e.g. the
omitted coordinate of a hyperplane). Its full Hom curvature is -S. -/
theorem normal_hom {m:ℕ} (u x y v:V m) (hu:ip u u=1) (hv:ip u v=0)
    (hx:ip x v=0) (hy:ip y v=0):
    T u x y*out v u=(-S x y) • out v u:=by
  rw [←tangent_hom u x y v hu hv]
  simp only [W,sub_mul,mul_out,hx,hy,zero_smul,sub_self,Matrix.mul_smul,hu,one_smul,zero_sub,neg_smul]
theorem trW {m:ℕ} (x y:V m):(W x y).trace= -S x y:=by simp [W,S,trace_sub,trace_out]
theorem trace_ww {m:ℕ} (x y a b:V m):(W x y*W a b).trace=
    ip y a*ip b x-ip y b*ip a x-ip x a*ip b y+ip x b*ip a y:=by
  simp only [W,mul_sub,sub_mul,mul_out,trace_sub,trace_smul,smul_eq_mul,trace_out];ring
theorem pair {n:ℕ} (u x y a b:V (n+1)) (hu:ip u u=1)
    (hx:ip u x=0) (hy:ip u y=0) (ha:ip u a=0) (hb:ip u b=0):
    (T u x y*T u a b).trace=(W x y*W a b).trace+((n:ℂ)+2)*S x y*S a b:=by
  have q:=quotient u hu
  have e:=orbit u x y hx hy
  have f:=orbit u a b ha hb
  simp only [T,mul_sub,sub_mul,Matrix.smul_mul,Matrix.mul_smul,e.2,f.1,q.1,trace_sub,trace_smul,smul_eq_mul,trW,q.2];ring
/-- Six shuffles for a product of two matrix-valued 2-forms (prior to
taking traces, the factors may not be interchanged). -/
def shuf {α:Type*} [AddCommGroup α] (f:Fin 4→Fin 4→Fin 4→Fin 4→α):α:=
  f 0 1 2 3-f 0 2 1 3+f 0 3 1 2+f 1 2 0 3-f 1 3 0 2+f 2 3 0 1
def sq {m:ℕ} (x:Fin 4→V m):ℂ:=shuf (fun i j a b=>S (x i) (x j)*S (x a) (x b))
theorem trW_wedge {m:ℕ} (x:Fin 4→V m):
    shuf (fun i j a b=>(W (x i) (x j)*W (x a) (x b)).trace) = -sq x:=by
  simp only [shuf,sq,trace_ww,S];ring
theorem trT_wedge {n:ℕ} (u:V (n+1)) (x:Fin 4→V (n+1)) (hu:ip u u=1) (hx:∀i,ip u (x i)=0):
    shuf (fun i j a b=>(T u (x i) (x j)*T u (x a) (x b)).trace)=((n:ℂ)+1)*sq x:=by
  have h:=trW_wedge x
  simp_rw [fun i j a b=>pair u (x i) (x j) (x a) (x b) hu (hx i) (hx j) (hx a) (hx b)]
  simp only [shuf,sq] at h ⊢;linear_combination h
theorem trN_wedge {m:ℕ} (x:Fin 4→V m):
    shuf (fun i j a b=>(-S (x i) (x j))*(-S (x a) (x b)))=sq x:=by simp [sq]
theorem s_kahler {m:ℕ} (x y:V m):S x y=(2:ℂ)*I*(ip x y).im:=by
  rw [S,ip_swap x y];apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
def Jsq {m:ℕ} (x:Fin 4→V m):ℝ:=shuf (fun i j a b=>(ip (x i) (x j)).im*(ip (x a) (x b)).im)
theorem kahler_square {m:ℕ} (x:Fin 4→V m):sq x=(-4:ℂ)*Jsq x:=by
  have e (i j a b:Fin 4):S (x i) (x j)*S (x a) (x b)=(-4:ℂ)*((ip (x i) (x j)).im*(ip (x a) (x b)).im:ℝ):=by
    rw [s_kahler,s_kahler,Complex.ofReal_mul];linear_combination (4*((ip (x i) (x j)).im:ℂ)*(ip (x a) (x b)).im)*Complex.I_mul_I
  simp only [sq,Jsq,shuf,e,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul];ring
end AdS4CFT3.ProjectiveChernTrace
#print axioms AdS4CFT3.ProjectiveChernTrace.tangent_hom
#print axioms AdS4CFT3.ProjectiveChernTrace.normal_hom
#print axioms AdS4CFT3.ProjectiveChernTrace.trT_wedge
#print axioms AdS4CFT3.ProjectiveChernTrace.kahler_square
