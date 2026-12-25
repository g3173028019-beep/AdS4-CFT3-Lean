import AdS4CFT3.ProjectiveChernTrace
import AdS4CFT3.D4WZ
/-! Local Pontryagin representatives of the actual tautological projector
connection restricted to the embedded projective hyperplane. Their periods
give the degree-four WZ coupling on a D4 on CP². The A-roof brane coupling
is a standard physical input (Cheung--Yin); it is not a Page-charge rule
for this curved background and is not a correction to the DBI mass. -/
noncomputable section
namespace AdS4CFT3.D4GravitationalWZ
open ProjectiveProjector ProjectiveChernTrace ToricGram ToricLift Complex Matrix MeasureTheory Set
open scoped BigOperators ComplexConjugate
theorem ip_inner {n:ℕ} (u v:E n):ip u.ofLp v.ofLp=inner ℂ u v:=by
  simp only [ip,dotProduct,PiLp.inner_apply,RCLike.inner_apply];apply Finset.sum_congr rfl;intro i _;exact mul_comm _ _
def horizontal {n:ℕ} (u v:E n):E n:=v-inner ℂ u v • u
theorem normed {n:ℕ} {u:E n} (hu:‖u‖=1):inner ℂ u u=1:=by rw [inner_self_eq_norm_sq_to_K,hu];norm_num
theorem orth {n:ℕ} {u:E n} (hu:‖u‖=1) (v:E n):ip u.ofLp (horizontal u v).ofLp=0:=by
  rw [ip_inner,horizontal,inner_sub_right,inner_smul_right,normed hu,mul_one,sub_self]
theorem horizontal_pair {n:ℕ} {u:E n} (hu:‖u‖=1) (v w:E n):
    ip (horizontal u v).ofLp (horizontal u w).ofLp=inner ℂ v w-conj (inner ℂ u v)*inner ℂ u w:=by
  rw [ip_inner,horizontal,horizontal,inner_sub_left,inner_sub_right,inner_smul_right,inner_smul_left,inner_sub_right,inner_smul_right,normed hu,mul_one,sub_self,mul_zero,sub_zero,←inner_conj_symm u v];simp only [Complex.conj_conj];ring
def frame {n:ℕ} (t p:Vec n) (v:Vec n × Vec n):V (n+1):=(horizontal (z t p) (dz t p v.1 v.2)).ofLp
theorem kahler {n:ℕ} (t p:Vec n) (v w:Vec n × Vec n) (ht:∀i,0<t i) (h0:0<head t):
    (ip (frame t p v) (frame t p w)).im=ToricKahler.bracket v.1 v.2 w.1 w.2/2:=by
  rw [frame,frame,horizontal_pair (sphere t p (fun i=>(ht i).le) h0.le),Complex.sub_im,ToricKahler.curvature_tensor _ _ _ _ _ _ ht h0,inner_value _ _ _ _ ht h0,inner_value _ _ _ _ ht h0]
  simp [Complex.mul_im,Complex.mul_re]
/-- The oriented real Pontryagin form -tr_R(F∧F)/(8π²) for a complex
unitary bundle is -Re tr_C(F∧F)/(4π²), including the factor two from
realification. -/
def pon (v:ℂ):ℝ:= -v.re/(4*Real.pi^2)
def realification {m:ℕ} (A:M m):Matrix (Fin m⊕Fin m) (Fin m⊕Fin m) ℝ:=
  Matrix.fromBlocks (A.map Complex.re) (-(A.map Complex.im)) (A.map Complex.im) (A.map Complex.re)
theorem real_trace {m:ℕ} (A:M m):(realification A).trace=2*A.trace.re:=by
  rw [realification,Matrix.trace_fromBlocks]
  simp only [Matrix.trace,Matrix.diag,Matrix.map_apply,Complex.re_sum];ring
def Ftan (t p:Vec 2):ℝ:=
  let u:=(z t p).ofLp; let X:=fun i=>frame t p (D4WZ.basis i)
  pon (shuf (fun i j a b=>(T u (X i) (X j)*T u (X a) (X b)).trace))
def Fnor (t p:Vec 2):ℝ:=
  let X:=fun i=>frame t p (D4WZ.basis i)
  pon (shuf (fun i j a b=>(-S (X i) (X j))*(-S (X a) (X b))))
theorem regular (t p:Vec 2) (ht:∀i,0<t i) (h0:0<head t):
    Ftan t p=3/(2*Real.pi^2) ∧ Fnor t p=1/(2*Real.pi^2):=by
  let u:=(z t p).ofLp;let X:=fun i=>frame t p (D4WZ.basis i)
  have N:=sphere t p (fun i=>(ht i).le) h0.le
  have hu:ip u u=1:=(ip_inner _ _).trans (normed N)
  have hx (i):ip u (X i)=0:=orth N _
  have J:Jsq X=1/2:=by
    have h (i j): (ip (X i) (X j)).im=D4WZ.K (D4WZ.basis i) (D4WZ.basis j):=kahler t p _ _ ht h0
    simp only [Jsq,shuf,h]
    simpa only [D4WZ.wedge,one_mul,mul_one] using D4WZ.coordinate 1 1
  change pon (shuf (fun i j a b=>(T u (X i) (X j)*T u (X a) (X b)).trace))=_ ∧ pon (shuf (fun i j a b=>(-S (X i) (X j))*(-S (X a) (X b))))=_
  rw [trT_wedge u X hu hx,trN_wedge,kahler_square,J,pon,pon];constructor <;> norm_num <;> field_simp [Real.pi_ne_zero] <;> ring
def period (f:Vec 2→Vec 2→ℝ):ℝ:=
  ∫ x in Ioo (0:ℝ) 1,∫ y in Ioo (0:ℝ) (1-x),∫ a in Ioo (0:ℝ) (2*Real.pi),∫ b in Ioo (0:ℝ) (2*Real.pi),f ![x,y] ![a,b]
theorem const_period (f:Vec 2→Vec 2→ℝ) (c:ℝ) (h:∀t p,(∀i,0<t i)→0<head t→f t p=c):period f=2*Real.pi^2*c:=by
  have cut (x:ℝ) (hx:x∈Ioo (0:ℝ) 1):
      (∫ y in Ioo (0:ℝ) (1-x),∫ a in Ioo (0:ℝ) (2*Real.pi),∫ b in Ioo (0:ℝ) (2*Real.pi),f ![x,y] ![a,b])=(1-x)*((2*Real.pi)*((2*Real.pi)*c)):=by
    rw [←ToricVolume.flat (1-x) (by linarith [hx.2])];apply setIntegral_congr_fun measurableSet_Ioo;intro y hy
    have ht:∀i,0<(![x,y]:Vec 2) i:=by intro i;fin_cases i;exact hx.1;exact hy.1
    have h0:0<head ![x,y]:=by simp only [head,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons];linarith [hy.2]
    simp_rw [fun a b=>h ![x,y] ![a,b] ht h0]
    rw [ToricVolume.flat _ (by positivity),ToricVolume.flat _ (by positivity)]
  rw [period,setIntegral_congr_fun measurableSet_Ioo cut,integral_mul_const]
  have e:=ToricVolume.slice 1 (by norm_num) 1;simp only [pow_one] at e;rw [e];norm_num;ring
theorem pontryagin_periods:period Ftan=3 ∧ period Fnor=1:=by
  rw [const_period Ftan _ (fun t p ht h0=>(regular t p ht h0).1),const_period Fnor _ (fun t p ht h0=>(regular t p ht h0).2)]
  constructor <;> field_simp [Real.pi_ne_zero] <;> ring
def roofCorrection:ℝ:=(period Fnor-period Ftan)/48
def inducedD0 (q:ℝ):ℝ:=D4WZ.d0Source q+roofCorrection
theorem gravitational_charge (q:ℝ):roofCorrection= -1/24 ∧ inducedD0 q=q^2/2-1/24:=by
  have e:roofCorrection= -1/24:=by rw [roofCorrection,pontryagin_periods.1,pontryagin_periods.2];norm_num
  exact ⟨e,by rw [inducedD0,(D4WZ.charges 0 q).1,e];ring⟩
end AdS4CFT3.D4GravitationalWZ
#print axioms AdS4CFT3.D4GravitationalWZ.regular
#print axioms AdS4CFT3.D4GravitationalWZ.pontryagin_periods
#print axioms AdS4CFT3.D4GravitationalWZ.gravitational_charge
