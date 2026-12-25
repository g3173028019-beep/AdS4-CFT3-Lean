import AdS4CFT3.TwistedABJMAllCyclicSheets
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! # Paired-flavor chiral collision regularization
At Y=(a,b,a⁻¹ exp t,b⁻¹ exp(-t)), a Bethe ratio equal to a or b
at t=0 meets a simultaneous zero and pole. The microscopic fraction
need not approach one when the ratio moves normally at order t.
We evaluate the *true* original matter factor after blowing up these
two divisors; no assigned value at an excluded singular configuration
is used as if it were the actual Bethe factor. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Complex Finset Filter

def pairedMass (a b t:ℂ):Flavors:=![a,b,a⁻¹*Complex.exp t,b⁻¹*Complex.exp (-t)]

def actualRatio (a b t r:ℂ):ℂ:=
  ((a-Complex.exp t*r)*(b-Complex.exp (-t)*r))/((a-r)*(b-r))

theorem microscopic_ratio_identity {a b:ℂ}(na:a≠0)(nb:b≠0)(t r:ℂ):
    matter (pairedMass a b t) r=actualRatio a b t r:=by
  change (a*b)*(((1-a⁻¹*Complex.exp t*r)*(1-b⁻¹*Complex.exp (-t)*r))/((a-r)*(b-r)))=_
  unfold actualRatio
  rw [←mul_div_assoc];congr 1;field_simp [na,nb]

theorem actual_pair_denominator (a b t r:ℂ):
    denominator (pairedMass a b t) r=(a-r)*(b-r):=rfl

theorem balanced_microscopic_mass {a b:ℂ}(na:a≠0)(nb:b≠0)(t:ℂ):
    (∏i:Fin 4,pairedMass a b t i)=1:=by
  rw [Fin.prod_univ_four]
  change a*b*(a⁻¹*Complex.exp t)*(b⁻¹*Complex.exp (-t))=1
  rw [Complex.exp_neg];field_simp [na,nb,Complex.exp_ne_zero]

def expSlope (t:ℂ):ℂ:=dslope Complex.exp 0 t
@[simp] theorem expSlope_at_zero:expSlope 0=1:=by simp [expSlope,dslope_same,Complex.deriv_exp]
theorem expSlope_analytic (t:ℂ):AnalyticAt ℂ expSlope t:=(analyticAt_cexp (z:=t)).dslope 0
theorem expSlope_identity (t:ℂ):t*expSlope t=Complex.exp t-1:=by
  simpa only [expSlope,sub_zero,smul_eq_mul,Complex.exp_zero] using sub_smul_dslope Complex.exp 0 t

def resolvedA (a t u:ℂ):ℂ:=a*(1+t/u)
def resolvedB (b t v:ℂ):ℂ:=b*(1+t/v)
def firstLink (a b t u:ℂ):ℂ:=
  (Complex.exp t+u*expSlope t)*((b-Complex.exp (-t)*resolvedA a t u)/(b-resolvedA a t u))
def secondLink (a b t v:ℂ):ℂ:=
  ((a-Complex.exp t*resolvedB b t v)/(a-resolvedB b t v))*(Complex.exp (-t)-v*expSlope (-t))

theorem resolvedA_self_not_zero {a t u:ℂ}(na:a≠0)(nt:t≠0)(nu:u≠0):
    a-resolvedA a t u≠0:=by
  have eq:a-resolvedA a t u= -(a*t/u):=by unfold resolvedA;ring
  rw [eq,neg_ne_zero];exact div_ne_zero (mul_ne_zero na nt) nu

theorem resolvedB_self_not_zero {b t v:ℂ}(nb:b≠0)(nt:t≠0)(nv:v≠0):
    b-resolvedB b t v≠0:=resolvedA_self_not_zero nb nt nv

private theorem remove_first_chiral_pole {a t u:ℂ}(na:a≠0)(nt:t≠0)(nu:u≠0):
    (a-Complex.exp t*resolvedA a t u)/(a-resolvedA a t u)=Complex.exp t+u*expSlope t:=by
  apply (div_eq_iff (resolvedA_self_not_zero na nt nu)).mpr
  unfold resolvedA
  have key:=expSlope_identity t
  field_simp [nu]
  linear_combination u*key

private theorem remove_second_chiral_pole {b t v:ℂ}(nb:b≠0)(nt:t≠0)(nv:v≠0):
    (b-Complex.exp (-t)*resolvedB b t v)/(b-resolvedB b t v)=Complex.exp (-t)-v*expSlope (-t):=by
  apply (div_eq_iff (resolvedB_self_not_zero nb nt nv)).mpr
  unfold resolvedB
  have key:=expSlope_identity (-t)
  field_simp [nv]
  linear_combination v*key

theorem firstLink_is_original {a b t u:ℂ}(na:a≠0)(nb:b≠0)(nt:t≠0)(nu:u≠0):
    matter (pairedMass a b t) (resolvedA a t u)=firstLink a b t u:=by
  rw [microscopic_ratio_identity na nb,actualRatio,←div_mul_div_comm,remove_first_chiral_pole na nt nu,firstLink]

theorem secondLink_is_original {a b t v:ℂ}(na:a≠0)(nb:b≠0)(nt:t≠0)(nv:v≠0):
    matter (pairedMass a b t) (resolvedB b t v)=secondLink a b t v:=by
  rw [microscopic_ratio_identity na nb,actualRatio,←div_mul_div_comm,remove_second_chiral_pole nb nt nv,secondLink]

theorem firstLink_boundary {a b:ℂ}(D:a≠b)(u:ℂ):firstLink a b 0 u=1+u:=by
  simp [firstLink,resolvedA,sub_ne_zero.mpr D.symm]
theorem secondLink_boundary {a b:ℂ}(D:a≠b)(v:ℂ):secondLink a b 0 v=1-v:=by
  simp [secondLink,resolvedB,sub_ne_zero.mpr D]
theorem regularLink_boundary {a b r:ℂ}(A:r≠a)(B:r≠b):actualRatio a b 0 r=1:=by
  simp [actualRatio,mul_ne_zero (sub_ne_zero.mpr A.symm) (sub_ne_zero.mpr B.symm)]

theorem firstLink_analytic {a b u:ℂ}(D:a≠b)(nu:u≠0):
    AnalyticAt ℂ (fun (p : ℂ × ℂ) =>firstLink a b p.1 p.2) (0,u):=by
  have T:AnalyticAt ℂ (fun (p:ℂ × ℂ)=>p.1) (0,u):=analyticAt_fst
  have U:AnalyticAt ℂ (fun (p:ℂ × ℂ)=>p.2) (0,u):=analyticAt_snd
  have S:AnalyticAt ℂ (fun (p:ℂ × ℂ)=>expSlope p.1) (0,u):=
    (expSlope_analytic ((0,u):ℂ × ℂ).1).comp_of_eq T rfl
  have R:AnalyticAt ℂ (fun (p:ℂ × ℂ)=>resolvedA a p.1 p.2) (0,u):=
    (analyticAt_const (v:=a)).mul ((analyticAt_const (v:=(1:ℂ))).add (T.div U nu))
  have NZ:b-resolvedA a 0 u≠0:=by simp [resolvedA,sub_ne_zero.mpr D.symm]
  exact (T.cexp.add (U.mul S)).mul
    (((analyticAt_const (v:=b)).sub (T.neg.cexp.mul R)).div ((analyticAt_const (v:=b)).sub R) NZ)

theorem secondLink_analytic {a b v:ℂ}(D:a≠b)(nv:v≠0):
    AnalyticAt ℂ (fun (p:ℂ × ℂ)=>secondLink a b p.1 p.2) (0,v):=by
  have T:AnalyticAt ℂ (fun (p:ℂ × ℂ)=>p.1) (0,v):=analyticAt_fst
  have V:AnalyticAt ℂ (fun (p:ℂ × ℂ)=>p.2) (0,v):=analyticAt_snd
  have neg:AnalyticAt ℂ (fun (p:ℂ × ℂ)=> -p.1) (0,v):=T.neg
  have S:AnalyticAt ℂ (fun (p:ℂ × ℂ)=>expSlope (-p.1)) (0,v):=
    (expSlope_analytic (-((0,v):ℂ × ℂ).1)).comp_of_eq neg rfl
  have R:AnalyticAt ℂ (fun (p:ℂ × ℂ)=>resolvedB b p.1 p.2) (0,v):=
    (analyticAt_const (v:=b)).mul ((analyticAt_const (v:=(1:ℂ))).add (T.div V nv))
  have NZ:a-resolvedB b 0 v≠0:=by simp [resolvedB,sub_ne_zero.mpr D]
  exact (((analyticAt_const (v:=a)).sub (T.cexp.mul R)).div ((analyticAt_const (v:=a)).sub R) NZ).mul
    (T.neg.cexp.sub (V.mul S))

theorem regularLink_analytic {a b r:ℂ}(A:r≠a)(B:r≠b):
    AnalyticAt ℂ (fun (p:ℂ × ℂ)=>actualRatio a b p.1 p.2) (0,r):=by
  have T:AnalyticAt ℂ (fun (p:ℂ × ℂ)=>p.1) (0,r):=analyticAt_fst
  have R:AnalyticAt ℂ (fun (p:ℂ × ℂ)=>p.2) (0,r):=analyticAt_snd
  exact (((analyticAt_const (v:=a)).sub (T.cexp.mul R)).mul
    ((analyticAt_const (v:=b)).sub (T.neg.cexp.mul R))).div
      (((analyticAt_const (v:=a)).sub R).mul ((analyticAt_const (v:=b)).sub R))
      (mul_ne_zero (sub_ne_zero.mpr A.symm) (sub_ne_zero.mpr B.symm))

#print axioms firstLink_is_original
#print axioms secondLink_is_original
#print axioms firstLink_analytic
#print axioms secondLink_analytic
end AdS4CFT3.Twisted.CyclicSector.Star

