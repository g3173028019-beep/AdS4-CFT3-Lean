import AdS4CFT3.SevenSpinorLadder
import AdS4CFT3.PolynomialCurve
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
/-! Concrete polynomial spinor fields on R⁸, their real-curve
differentials, Euclidean Clifford–Dirac and Clifford coordinate operators. -/
noncomputable section
namespace AdS4CFT3.SevenSpinPolynomials
open MvPolynomial HopfClifford SphereSpinConnection RoundSevenDirac SevenSpinorLadder
abbrev P:=MvPolynomial Axis ℂ
abbrev Field:=State→P
def scalar (n:Vec) (p:P):ℂ:=eval (fun i=>(n i:ℂ)) p
def value (n:Vec) (F:Field):Spinor:=fun s=>scalar n (F s)
def diff (i:Axis) (F:Field):Field:=fun s=>pderiv i (F s)
def jet (F:Field) (n:Vec):Jet:=fun i=>value n (diff i F)
def cliff (i:Axis) (F:Field):Field:=fun s=>C (phase i*(oscSign i s:ℂ))*F (toggle i.1 s)
def dirac (F:Field):Field:=∑ i:Axis,cliff i (diff i F)
def slashX (F:Field):Field:=∑ i:Axis,(X i:P) • cliff i F
def Hom (d:ℕ) (F:Field):Prop:=∀s,(F s).IsHomogeneous d

theorem ext {F G:Field} (e:∀n,value n F=value n G):F=G:=by
  funext s
  apply MvPolynomial.funext_set (fun _:Axis=>Set.range ((↑):ℝ→ℂ)) (fun _=>Set.infinite_range_of_injective Complex.ofReal_injective)
  intro y hy
  have ex (i:Axis):∃r:ℝ,(r:ℂ)=y i:=hy i (Set.mem_univ _)
  choose n hn using ex;have hw:(fun i=>(n i:ℂ))=y:=funext hn
  rw [←hw];exact congrFun (e n) s

theorem value_sum {ι:Type*} (t:Finset ι) (Fs:ι→Field) (n:Vec):value n (∑ j∈t,Fs j)=∑ j∈t,value n (Fs j):=by
  funext s;simp [value,scalar,Finset.sum_apply]
theorem value_cliff (i:Axis) (F:Field) (n:Vec):value n (cliff i F)=gamma i (value n F):=by
  funext s;simp [value,scalar,cliff,gamma]
theorem value_dirac (F:Field) (n:Vec):value n (dirac F)=ambient (jet F n):=by
  rw [dirac,value_sum];simp only [value_cliff];rfl
theorem value_X (F:Field) (n:Vec):value n (slashX F)=slash n (value n F):=by
  rw [slashX,value_sum,slash_u];apply Finset.sum_congr rfl;intro i _
  funext s;simp [value,scalar,cliff,gamma]
theorem represents (F:Field) (n:Vec):Represents (fun x=>value x F) n (jet F n):=by
  intro g v t eq hg;apply hasDerivAt_pi.mpr;intro s
  have h:=PolynomialCurve.eval_curve_deriv (F s) (fun i t=>(g t i:ℂ)) (fun i=>(v i:ℂ)) t
    (fun i=>(hasDerivAt_pi.mp hg i).ofReal_comp)
  simpa only [value,scalar,jet,diff,euler,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eq] using h

theorem jet_X (F:Field) (n:Vec):jet (slashX F) n=cliffJet n (value n F) (jet F n):=by
  have hd:=represents_normal (represents F n)
  have hx:=represents (slashX F) n
  funext i
  let line:ℝ→Vec:=fun t=>n+t • axis i
  have h0:line 0=n:=by simp [line]
  have hlin:HasDerivAt line (axis i) 0:=by simpa only [line,id_eq,one_smul,zero_add] using (hasDerivAt_const (0:ℝ) n).fun_add ((hasDerivAt_id (0:ℝ)).smul_const (axis i))
  have h1:=hx line (axis i) 0 h0 hlin
  have h2:=hd line (axis i) 0 h0 hlin
  simp_rw [value_X] at h1
  have e:=h1.unique h2
  have eul (J:Jet):euler (axis i) J=J i:=by
    rw [euler,Finset.sum_eq_single i]
    · simp [axis]
    · intro j _ h;simp [axis,h]
    · simp
  simpa only [eul] using e

theorem euler_hom {d:ℕ} {F:Field} (h:Hom d F) (n:Vec):euler n (jet F n)=(d:ℂ) • value n F:=by
  funext s;have e:=congrArg (scalar n) (h s).sum_X_mul_pderiv
  simpa [euler,jet,value,diff,scalar,Finset.sum_apply,Nat.cast_smul_eq_nsmul,nsmul_eq_mul] using e

theorem hom_dirac {d:ℕ} {F:Field} (h:Hom d F):Hom (d-1) (dirac F):=by
  intro s;change (∑ i:Axis,cliff i (diff i F) s).IsHomogeneous _;apply IsHomogeneous.sum;intro i _
  apply IsHomogeneous.C_mul;exact (h _).pderiv
theorem hom_X {d:ℕ} {F:Field} (h:Hom d F):Hom (d+1) (slashX F):=by
  intro s;change (∑ i:Axis,X i*(C (phase i*(oscSign i s:ℂ))*F (toggle i.1 s))).IsHomogeneous _
  apply IsHomogeneous.sum;intro i _;rw [Nat.add_comm]
  exact (isHomogeneous_X ℂ i).mul ((h _).C_mul _)

theorem ladder {d:ℕ} {F:Field} (h:Hom d F) (m:dirac F=0) (R:ℝ) (hR:R≠0) (n:Vec) (hn:dot n n=1):
    angular R n (value n F) (jet F n)=(-(d+7/2:ℂ)/R) • value n F ∧
    angular R n (value n (slashX F)) (jet (slashX F) n)=((d+7/2:ℂ)/R) • value n (slashX F):=by
  rw [value_X,jet_X];apply branches _ _ hR _ hn _ _ (euler_hom h n)
  rw [←value_dirac,m];funext s;change eval _ 0=0;rw [map_zero]

end AdS4CFT3.SevenSpinPolynomials
#print axioms AdS4CFT3.SevenSpinPolynomials.ladder

