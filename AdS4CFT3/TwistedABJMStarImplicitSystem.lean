import AdS4CFT3.TwistedABJMStarRegularization
/-! # Analytic rank-two candidate at a V-shaped chiral collision
Two lower roots approach y₀/a and y₀/b, one upper root approaches y₀,
and a spectator approaches z₀. The determinant equation prescribes
y₀^k=τ(ab)^k and z₀^k=τ⁻¹. The normal collision variables absorb
the two exceptional matter factors; their boundary equations become
linear coordinate equations. The CS determinant and the remaining
upper equation yield exponential coordinate equations. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter
structure CollisionData (k : ℕ) where
  a : ℂ
  b : ℂ
  τ : ℂ
  y₀ : ℂ
  z₀ : ℂ
  pos : 0<k
  na : a ≠ 0
  nb : b ≠ 0
  nt : τ ≠ 0
  ny : y₀ ≠ 0
  nz : z₀ ≠ 0
  distinct : a ≠ b
  yPower : y₀^k = τ * (a * b)^k
  zPower : τ * z₀^k = 1
  normalA : (a / y₀)^k-1 ≠ 0
  normalB : 1-(b / y₀)^k ≠ 0
  specAa : z₀ * a / y₀ ≠ a
  specAb : z₀ * a / y₀ ≠ b
  specBa : z₀ * b / y₀ ≠ a
  specBb : z₀ * b / y₀ ≠ b

abbrev NormalSpace:=Fin 4→ℂ
abbrev CollisionSpace:=ℂ × NormalSpace
namespace CollisionData
variable {k:ℕ}(D:CollisionData k)

def cy (v:NormalSpace):ℂ:=D.y₀*Complex.exp ((v 2+v 3)/(k:ℂ))
def cz (v:NormalSpace):ℂ:=D.z₀*Complex.exp (v 3/(k:ℂ))
def nA (v:NormalSpace):ℂ:=(D.a/D.cy v)^k-1+v 0
def nB (v:NormalSpace):ℂ:=1-(D.b/D.cy v)^k-v 1
def rA (p:CollisionSpace):ℂ:=resolvedA D.a p.1 (D.nA p.2)
def rB (p:CollisionSpace):ℂ:=resolvedB D.b p.1 (D.nB p.2)
def sA (p:CollisionSpace):ℂ:=D.cz p.2*D.rA p/D.cy p.2
def sB (p:CollisionSpace):ℂ:=D.cz p.2*D.rB p/D.cy p.2
def fA (p:CollisionSpace):ℂ:=
  firstLink D.a D.b p.1 (D.nA p.2)*actualRatio D.a D.b p.1 (D.sA p)-(D.rA p/D.cy p.2)^k
def fB (p:CollisionSpace):ℂ:=
  secondLink D.a D.b p.1 (D.nB p.2)*actualRatio D.a D.b p.1 (D.sB p)-(D.rB p/D.cy p.2)^k
def fC (p:CollisionSpace):ℂ:=
  Complex.exp (p.2 2)-((D.rA p*D.rB p)/(D.a*D.b))^k
def fD (p:CollisionSpace):ℂ:=
  Complex.exp (p.2 3)*actualRatio D.a D.b p.1 (D.sA p)*actualRatio D.a D.b p.1 (D.sB p)-1
def system (p:CollisionSpace):NormalSpace:=![D.fA p,D.fB p,D.fC p,D.fD p]

theorem cy_ne (v:NormalSpace):D.cy v≠0:=mul_ne_zero D.ny (Complex.exp_ne_zero _)
theorem cz_ne (v:NormalSpace):D.cz v≠0:=mul_ne_zero D.nz (Complex.exp_ne_zero _)
@[simp] theorem cy_zero:D.cy 0=D.y₀:=by simp [cy]
@[simp] theorem cz_zero:D.cz 0=D.z₀:=by simp [cz]
@[simp] theorem nA_zero:D.nA 0=(D.a/D.y₀)^k-1:=by simp [nA]
@[simp] theorem nB_zero:D.nB 0=1-(D.b/D.y₀)^k:=by simp [nB]
@[simp] theorem rA_slice (v:NormalSpace):D.rA (0,v)=D.a:=by simp [rA,resolvedA]
@[simp] theorem rB_slice (v:NormalSpace):D.rB (0,v)=D.b:=by simp [rB,resolvedB]
@[simp] theorem sA_zero:D.sA (0,0)=D.z₀*D.a/D.y₀:=by simp [sA]
@[simp] theorem sB_zero:D.sB (0,0)=D.z₀*D.b/D.y₀:=by simp [sB]

theorem cy_power (v:NormalSpace):D.cy v^k=D.y₀^k*Complex.exp (v 2+v 3):=by
  rw [cy,mul_pow,←Complex.exp_nat_mul]
  congr 2;field_simp [show (k:ℂ)≠0 from by exact_mod_cast D.pos.ne']
theorem cz_power (v:NormalSpace):D.cz v^k=D.z₀^k*Complex.exp (v 3):=by
  rw [cz,mul_pow,←Complex.exp_nat_mul]
  congr 2;field_simp [show (k:ℂ)≠0 from by exact_mod_cast D.pos.ne']

theorem all_coordinates_analytic :
    AnalyticAt ℂ (fun p:CollisionSpace=>D.cy p.2) (0,0) ∧
    AnalyticAt ℂ (fun p:CollisionSpace=>D.cz p.2) (0,0) ∧
    AnalyticAt ℂ (fun p:CollisionSpace=>D.nA p.2) (0,0) ∧
    AnalyticAt ℂ (fun p:CollisionSpace=>D.nB p.2) (0,0) ∧
    AnalyticAt ℂ D.rA (0,0) ∧ AnalyticAt ℂ D.rB (0,0) ∧
    AnalyticAt ℂ D.sA (0,0) ∧ AnalyticAt ℂ D.sB (0,0):=by
  have cy:ContDiffAt ℂ ω (fun p:CollisionSpace=>D.cy p.2) (0,0):=by unfold CollisionData.cy;fun_prop
  have cz:ContDiffAt ℂ ω (fun p:CollisionSpace=>D.cz p.2) (0,0):=by unfold CollisionData.cz;fun_prop
  have nA:ContDiffAt ℂ ω (fun p:CollisionSpace=>D.nA p.2) (0,0):=by
    unfold CollisionData.nA;fun_prop (disch:=exact D.cy_ne _)
  have nB:ContDiffAt ℂ ω (fun p:CollisionSpace=>D.nB p.2) (0,0):=by
    unfold CollisionData.nB;fun_prop (disch:=exact D.cy_ne _)
  have rA:ContDiffAt ℂ ω D.rA (0,0):=by
    unfold CollisionData.rA resolvedA;fun_prop (disch:=simpa only [nA_zero] using D.normalA)
  have rB:ContDiffAt ℂ ω D.rB (0,0):=by
    unfold CollisionData.rB resolvedB;fun_prop (disch:=simpa only [nB_zero] using D.normalB)
  have sA:ContDiffAt ℂ ω D.sA (0,0):=by unfold CollisionData.sA;fun_prop (disch:=exact D.cy_ne _)
  have sB:ContDiffAt ℂ ω D.sB (0,0):=by unfold CollisionData.sB;fun_prop (disch:=exact D.cy_ne _)
  exact ⟨cy.analyticAt,cz.analyticAt,nA.analyticAt,nB.analyticAt,rA.analyticAt,rB.analyticAt,sA.analyticAt,sB.analyticAt⟩

theorem system_analytic:AnalyticAt ℂ D.system (0,0):=by
  obtain ⟨cy,cz,nA,nB,rA,rB,sA,sB⟩:=D.all_coordinates_analytic
  have T:AnalyticAt ℂ (fun p:CollisionSpace=>p.1) (0,0):=analyticAt_fst
  have F:ContDiffAt ℂ ω (fun p:CollisionSpace=>firstLink D.a D.b p.1 (D.nA p.2)) (0,0):=
    ((firstLink_analytic D.distinct (by simpa only [nA_zero] using D.normalA)).comp_of_eq (T.prod nA) rfl).contDiffAt
  have G:ContDiffAt ℂ ω (fun p:CollisionSpace=>secondLink D.a D.b p.1 (D.nB p.2)) (0,0):=
    ((secondLink_analytic D.distinct (by simpa only [nB_zero] using D.normalB)).comp_of_eq (T.prod nB) rfl).contDiffAt
  have I:ContDiffAt ℂ ω (fun p:CollisionSpace=>actualRatio D.a D.b p.1 (D.sA p)) (0,0):=
    ((regularLink_analytic (by simpa only [sA_zero] using D.specAa) (by simpa only [sA_zero] using D.specAb)).comp_of_eq
      (T.prod sA) rfl).contDiffAt
  have J:ContDiffAt ℂ ω (fun p:CollisionSpace=>actualRatio D.a D.b p.1 (D.sB p)) (0,0):=
    ((regularLink_analytic (by simpa only [sB_zero] using D.specBa) (by simpa only [sB_zero] using D.specBb)).comp_of_eq
      (T.prod sB) rfl).contDiffAt
  have CY:=cy.contDiffAt (n:=ω)
  have RA:=rA.contDiffAt (n:=ω)
  have RB:=rB.contDiffAt (n:=ω)
  have E2:ContDiffAt ℂ ω (fun p:CollisionSpace=>Complex.exp (p.2 2)) (0,0):=by fun_prop
  have E3:ContDiffAt ℂ ω (fun p:CollisionSpace=>Complex.exp (p.2 3)) (0,0):=by fun_prop
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr;intro q;fin_cases q
  · change ContDiffAt ℂ ω D.fA (0,0)
    exact (F.mul I).sub ((RA.div CY (D.cy_ne _)).pow k)
  · change ContDiffAt ℂ ω D.fB (0,0)
    exact (G.mul J).sub ((RB.div CY (D.cy_ne _)).pow k)
  · change ContDiffAt ℂ ω D.fC (0,0)
    exact E2.sub (((RA.mul RB).div_const (D.a*D.b)).pow k)
  · change ContDiffAt ℂ ω D.fD (0,0)
    exact ((E3.mul I).mul J).sub contDiffAt_const

def boundarySystem (v:NormalSpace):NormalSpace:=![v 0,v 1,Complex.exp (v 2)-1,Complex.exp (v 3)-1]

theorem exact_system_zero_slice (v:NormalSpace)
    (A:D.sA (0,v)≠D.a)(B:D.sA (0,v)≠D.b)(C:D.sB (0,v)≠D.a)(E:D.sB (0,v)≠D.b):
    D.system (0,v)=boundarySystem v:=by
  have I:=regularLink_boundary A B
  have J:=regularLink_boundary C E
  funext q;fin_cases q
  · change D.fA (0,v)=v 0
    simp only [fA,firstLink_boundary D.distinct,I,mul_one,rA_slice,nA];ring
  · change D.fB (0,v)=v 1
    simp only [fB,secondLink_boundary D.distinct,J,mul_one,rB_slice,nB];ring
  · change D.fC (0,v)=Complex.exp (v 2)-1
    simp [fC,mul_ne_zero D.na D.nb]
  · change D.fD (0,v)=Complex.exp (v 3)-1
    simp only [fD,I,J,mul_one]

theorem true_system_zero_at_base:D.system (0,0)=0:=by
  rw [D.exact_system_zero_slice 0 (by simpa using D.specAa) (by simpa using D.specAb)
    (by simpa using D.specBa) (by simpa using D.specBb)]
  funext q;fin_cases q <;>simp [boundarySystem]

theorem vertical_is_identity:
    fderiv ℂ (fun v:NormalSpace=>D.system (0,v)) 0=ContinuousLinearMap.id ℂ NormalSpace:=by
  obtain ⟨cy,cz,nA,nB,rA,rB,sA,sB⟩:=D.all_coordinates_analytic
  have embed:AnalyticAt ℂ (fun v:NormalSpace=>((0:ℂ),v)) 0:=analyticAt_const.prod analyticAt_id
  have ca:ContinuousAt (fun v:NormalSpace=>D.sA (0,v)) 0:=(sA.comp_of_eq embed rfl).continuousAt
  have cb:ContinuousAt (fun v:NormalSpace=>D.sB (0,v)) 0:=(sB.comp_of_eq embed rfl).continuousAt
  have near:(fun v:NormalSpace=>D.system (0,v))=ᶠ[𝓝 0]boundarySystem:=by
    filter_upwards [ca.eventually_ne (by simpa using D.specAa : D.sA (0,0)≠D.a),
      ca.eventually_ne (by simpa using D.specAb : D.sA (0,0)≠D.b),
      cb.eventually_ne (by simpa using D.specBa : D.sB (0,0)≠D.a),
      cb.eventually_ne (by simpa using D.specBb : D.sB (0,0)≠D.b)] with v A B C E
    exact D.exact_system_zero_slice v A B C E
  rw [near.fderiv_eq]
  apply HasFDerivAt.fderiv;apply hasFDerivAt_pi'';intro q
  fin_cases q
  · exact hasFDerivAt_apply (𝕜:=ℂ) 0 (0:NormalSpace)
  · exact hasFDerivAt_apply (𝕜:=ℂ) 1 (0:NormalSpace)
  · change HasFDerivAt (fun v:NormalSpace=>Complex.exp (v 2)-1) (ContinuousLinearMap.proj 2) 0
    simpa only [Pi.zero_apply,Complex.exp_zero,one_smul,ContinuousLinearMap.comp_id] using
      ((hasFDerivAt_apply (𝕜:=ℂ) 2 (0:NormalSpace)).cexp.sub_const (1:ℂ))
  · change HasFDerivAt (fun v:NormalSpace=>Complex.exp (v 3)-1) (ContinuousLinearMap.proj 3) 0
    simpa only [Pi.zero_apply,Complex.exp_zero,one_smul,ContinuousLinearMap.comp_id] using
      ((hasFDerivAt_apply (𝕜:=ℂ) 3 (0:NormalSpace)).cexp.sub_const (1:ℂ))

theorem actual_analytic_resolution:
    ∃G:ℂ→NormalSpace,G 0=0 ∧ AnalyticAt ℂ G 0 ∧ (∀ᶠt:ℂ in 𝓝 0,D.system (t,G t)=0):=by
  let O:CollisionSpace:=(0,0)
  have H:ContDiffAt ℂ ω D.system O:=D.system_analytic.contDiffAt
  let right:=ContinuousLinearMap.inr ℂ ℂ NormalSpace
  let derivF:=fderiv ℂ D.system O
  have dr:HasFDerivAt (fun v=>D.system (right v)) (derivF.comp right) (0:NormalSpace):=
    (H.differentiableAt (by decide)).hasFDerivAt.comp _ right.hasFDerivAt
  have vert:derivF.comp right=ContinuousLinearMap.id ℂ NormalSpace:=dr.fderiv.symm.trans D.vertical_is_identity
  have inv:(derivF.comp right).IsInvertible:=by rw [vert];exact ⟨ContinuousLinearEquiv.refl ℂ _,rfl⟩
  let G:=H.implicitFunction (by decide) inv
  refine ⟨G,H.implicitFunction_apply_self (by decide) inv,
      (H.contDiffAt_implicitFunction (by decide) inv).analyticAt,?_⟩
  filter_upwards [H.eventually_apply_implicitFunction (by decide) inv] with t ht
  exact ht.trans D.true_system_zero_at_base

#print axioms actual_analytic_resolution
end CollisionData
end AdS4CFT3.Twisted.CyclicSector.Star

