import AdS4CFT3.MellinWardCompletion
/-! # SO(8)-singlet double-trace slice of the genuine tree amplitude
Project the six polarizations *before* integrating the s=2 double pole.
Both crossed tensor/vector/scalar series collapse to one master F plus a
linear term, while the direct graviton is a degree-two Mack polynomial. -/
namespace AdS4CFT3.MellinSinglet
open MellinWard MellinSpin MellinScalarTower MellinTree MellinShift
noncomputable section
def project (P:Quad ℂ):=P.xx+(P.xy+P.xz)/8+(P.yy+P.zz)/35+3*P.yz/280
def harmonics (i a b c d e:ℂ):Quad ℂ:=
  ⟨i-b/4+c/21+e/15,a+b-c/3-2*d/5-2*e/3,-a+b-c/3+2*d/5-2*e/3,
   c+d+e,-2*c+4*e,c-d+e⟩
theorem picks (i a b c d e:ℂ):project (harmonics i a b c d e)=i:=by unfold project harmonics;ring
theorem spans (P:Quad ℂ):∃a b c d e:ℂ,harmonics (project P) a b c d e=P:=by
  let c:=(2*(P.yy+P.zz)-P.yz)/6
  let d:=(P.yy-P.zz)/2
  let e:=(P.yy+P.zz+P.yz)/6
  refine ⟨(P.xy-P.xz)/2+2*d/5,(P.xy+P.xz)/2+c/3+2*e/3,c,d,e,?_⟩
  cases P;unfold harmonics project c d e;congr 1 <;>ring

def components (f:ℂ→ℂ→ℂ→ℂ):Quad ℂ:=
  ⟨f 1 0 0,f 1 1 0-f 1 0 0-f 0 1 0,f 1 0 1-f 1 0 0-f 0 0 1,
   f 0 1 0,f 0 1 1-f 0 1 0-f 0 0 1,f 0 0 1⟩
def sing (f:ℂ→ℂ→ℂ→ℂ):=project (components f)
theorem components_eval (P:Quad ℂ):components (eval P)=P:=by cases P;unfold components eval;congr 1 <;>ring
def disconn (U V:ℂ):Quad ℂ:=⟨1,0,0,U,0,U/V⟩
theorem mean_field (U:ℂ):project (disconn U 1)=1+U*(2/35):=by unfold project disconn;ring

def dir (s t u:ℂ):=sing (exchange 1 s t u)
def tchan (s t u:ℂ):=sing (fun x y z=>exchange 1 t s u z y x)
def uchan (s t u:ℂ):=sing (fun x y z=>exchange 1 u t s y x z)
def ct (s t u:ℂ):=sing (contact 1 s t u)

theorem proj_formula (s t u:ℂ) :
    dir s t u=G s (t-u)/3 ∧
    tchan s t u=18/35*F t+16/35*V t (s-u)+G t (s-u)/105 ∧
    uchan s t u=18/35*F u-16/35*V u (t-s)+G u (t-s)/105 :=by
  unfold dir tchan uchan sing project components exchange scalarColor vectorColor
  constructor;ring
  constructor <;>ring

theorem projected (l s t u:ℂ):sing (amplitude l s t u)=l*(dir s t u+tchan s t u+uchan s t u+ct s t u) :=by
  unfold sing dir tchan uchan ct sing components project amplitude exchange contact;ring

theorem spin_diag {q:ℂ} (h:q≠0)(h':q+2≠0)(hr:Regular q):
    V q q=F q+(Real.pi:ℂ)/2 ∧ G q q=3*(F q+(Real.pi:ℂ)*q/2):=by
  rw [vector_closed h hr,grav_closed h h' hr];unfold A B C MellinWeights.N
  constructor <;>field_simp [h,h'] <;>ring

theorem direct_slice (t u:ℂ):dir 2 t u=(Real.pi:ℂ)/16*(4+3*(t-u)^2):=by
  have h₂:Regular (2:ℂ):=by simpa using regularEven 1
  have f₂:F 2=0:=by simpa using even_zero 0
  rw [(proj_formula 2 t u).1,grav_closed (by norm_num) (by norm_num) h₂,f₂];unfold A B C MellinWeights.N;ring

theorem contact_slice (t u:ℂ) (h:t+u=2):ct 2 t u=18*(Real.pi:ℂ)/35 :=by
  have hu:u=2-t:=by linear_combination h
  rw [hu];unfold ct sing components project contact;ring

theorem t_slice {t u:ℂ} (h:t+u=2) (ht:t≠0) (ht':t+2≠0) (rt:Regular t):
    tchan 2 t u=F t+(Real.pi:ℂ)*(16+t)/70 :=by
  rw [(proj_formula 2 t u).2.1,show 2-u=t by linear_combination -h,(spin_diag ht ht' rt).1,(spin_diag ht ht' rt).2];ring
theorem u_slice {t u:ℂ} (h:t+u=2) (hu:u≠0) (hu':u+2≠0) (ru:Regular u):
    uchan 2 t u=F u+(Real.pi:ℂ)*(16+u)/70 :=by
  rw [(proj_formula 2 t u).2.2,show t-2= -u by linear_combination h,(parity u u).1,(parity u u).2,
    (spin_diag hu hu' ru).1,(spin_diag hu hu' ru).2];ring

#print axioms projected
#print axioms t_slice
end
end AdS4CFT3.MellinSinglet
