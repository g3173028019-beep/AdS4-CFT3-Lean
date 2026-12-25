import AdS4CFT3.D4FluxActualTensorPolynomialTT

/-! # True round covariant derivative of a tangential internal two-tensor

The induced Levi-Civita connection on the round embedded sphere is
the pointwise tangential projection of the Cartesian derivative.
For an actual homogeneous transverse tensor the radial derivative
of its normal contraction equals minus the tensor itself. Thus the
projected scalar derivative K_a must be corrected by the two
normal slot connection terms X_i T_aj+X_j T_ia. We explicitly
identify the result with the genuine double projection formula on
the sphere. The directional slot is tangential as well. These
normal corrections are indispensable: scalar coefficient harmonicity
by itself would give the wrong connection Laplace eigenvalue. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorIntrinsicConnection
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT (Field normal symmetric tensorTT normal_derivative tt_normal_second
  divergence harmonic_divergence)
open D4FluxActualHaarFormGradientAdjoint (projectedDerivative)
open D4FluxRaritaActualEulerHomogeneity (scalarEuler)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify complex_unit)
open MvPolynomial

abbrev ThirdField:=Axis→Field
def r2:P:=∑a:Axis,X a*X a
def ev (x:Sphere) (f:P):ℂ:=eval (complexify x.1) f
def coord (x:Sphere) (a:Axis):ℂ:=complexify x.1 a
theorem ev_r2 (x:Sphere):ev x r2=1:=by
  have E:(∑a:Axis,complexify x.1 a ^ 2)=1:=complex_unit x
  simpa [ev,r2,pow_two] using E

theorem ev_add (x:Sphere) (f g:P):ev x (f+g)=ev x f+ev x g:=map_add _ _ _
theorem ev_sub (x:Sphere) (f g:P):ev x (f-g)=ev x f-ev x g:=map_sub _ _ _
theorem ev_neg (x:Sphere) (f:P):ev x (-f)= -ev x f:=map_neg _ _
theorem ev_mul (x:Sphere) (f g:P):ev x (f*g)=ev x f*ev x g:=map_mul _ _ _
theorem ev_C (x:Sphere) (c:ℂ):ev x (C c)=c:=eval_C _
theorem ev_nat (x:Sphere) (n:ℕ):ev x (n:P)=(n:ℂ):=map_natCast _ _
theorem ev_two (x:Sphere):ev x (2:P)=2:=by simp [ev]
theorem ev_twelve (x:Sphere):ev x (12:P)=12:=by simp [ev]
theorem projected_normal_first {n:ℕ} {T:Field} (h:tensorTT n T) (a j:Axis):
    ∑i:Axis,X i*projectedDerivative a (T (i,j))= -T (a,j):=by
  simp only [projectedDerivative,mul_sub,Finset.sum_sub_distrib,fun i=>(h.1 i).1,smul_eq_C_mul]
  have E:=normal_derivative T a j
  rw [h.2.2.2 j,map_zero] at E
  have H:(∑i:Axis,X i*(X a*(C (n:ℂ)*T (i,j))))=X a*C (n:ℂ)*normal T j:=by
    unfold normal
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [H,h.2.2.2 j,mul_zero,sub_zero]
  exact eq_neg_of_add_eq_zero_right E.symm

theorem projected_normal_second {n:ℕ} {T:Field} (h:tensorTT n T) (a i:Axis):
    ∑j:Axis,X j*projectedDerivative a (T (i,j))= -T (i,a):=by
  have E:=projected_normal_first h a i
  rw [show (∑j:Axis,X j*projectedDerivative a (T (i,j)))=
      ∑j:Axis,X j*projectedDerivative a (T (j,i)) by
    apply Finset.sum_congr rfl
    intro j _
    rw [h.2.1 i j]]
  rwa [h.2.1 a i] at E

theorem projected_double_normal {n:ℕ} {T:Field} (h:tensorTT n T) (a:Axis):
    ∑i:Axis,X i*(∑j:Axis,X j*projectedDerivative a (T (i,j)))=0:=by
  simp_rw [projected_normal_second h,mul_neg,Finset.sum_neg_distrib]
  change -normal T a=0
  rw [h.2.2.2 a,neg_zero]

def connection (T:Field):ThirdField:=fun a ij=>projectedDerivative a (T ij)+
  X ij.1*T (a,ij.2)+X ij.2*T (ij.1,a)

def projector (x:Sphere) (i j:Axis):ℂ:=(if i=j then 1 else 0)-coord x i*coord x j

theorem project_one (x:Sphere) (i:Axis) (f:Axis→ℂ):
    ∑b:Axis,projector x i b*f b=f i-coord x i*(∑b:Axis,coord x b*f b):=by
  simp only [projector,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ h;simp [Ne.symm h]
    · simp
  · apply Finset.sum_congr rfl;intro b _;ring
theorem project_both (x:Sphere) (F:Field) (i j:Axis):
    ∑b:Axis,∑c:Axis,projector x i b*projector x j c*ev x (F (b,c))=
    ev x (F (i,j))-coord x i*ev x (∑b:Axis,X b*F (b,j))-
      coord x j*ev x (∑c:Axis,X c*F (i,c))+
      coord x i*coord x j*ev x (∑b:Axis,X b*(∑c:Axis,X c*F (b,c))) :=by
  calc
    _=∑b:Axis,projector x i b*(∑c:Axis,projector x j c*ev x (F (b,c))):=by
      apply Finset.sum_congr rfl;intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro c _;ring
    _=∑b:Axis,projector x i b*(ev x (F (b,j))-coord x j*(∑c:Axis,coord x c*ev x (F (b,c)))):=by
      apply Finset.sum_congr rfl;intro b _
      rw [project_one x j]
    _=(∑b:Axis,projector x i b*ev x (F (b,j)))-coord x j*
        (∑b:Axis,projector x i b*(∑c:Axis,coord x c*ev x (F (b,c)))):=by
      simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl;intro b _
      apply Finset.sum_congr rfl;intro c _;ring
    _=_:=by
      rw [project_one x i,project_one x i]
      simp only [ev,coord,map_sum,map_mul,eval_X]
      ring
theorem genuine_projected_connection {n:ℕ} {T:Field} (h:tensorTT n T) (x:Sphere) (a i j:Axis):
    ev x (connection T a (i,j))=
      ∑b:Axis,∑c:Axis,projector x i b*projector x j c*ev x (projectedDerivative a (T (b,c))) :=by
  rw [project_both x (fun ij=>projectedDerivative a (T ij))]
  rw [projected_double_normal h,projected_normal_first h,projected_normal_second h]
  simp [connection,ev,coord]

theorem connection_normal_first {n:ℕ} {T:Field} (h:tensorTT n T) (a j:Axis):
    ∑i:Axis,X i*connection T a (i,j)=(r2-1)*T (a,j):=by
  simp only [connection,mul_add,Finset.sum_add_distrib,projected_normal_first h]
  have E:(∑i:Axis,X i*(X i*T (a,j)))=r2*T (a,j):=by
    unfold r2;rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;ring
  have F:(∑i:Axis,X i*(X j*T (i,a)))=X j*normal T a:=by
    unfold normal;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
  rw [E,F,h.2.2.2 a,mul_zero,add_zero]
  ring
theorem connection_tangent_on_sphere {n:ℕ} {T:Field} (h:tensorTT n T) (x:Sphere) (a j:Axis):
    ev x (∑i:Axis,X i*connection T a (i,j))=0:=by
  rw [connection_normal_first h]
  have E:eval (complexify x.1) r2=1:=ev_r2 x
  simp [ev,E]

end D4FluxActualTensorIntrinsicConnection
#print axioms AdS4CFT3.D4FluxActualTensorIntrinsicConnection.genuine_projected_connection
