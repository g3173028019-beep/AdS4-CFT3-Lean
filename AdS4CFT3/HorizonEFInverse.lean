import AdS4CFT3.HorizonEFJet
import Mathlib.Analysis.Calculus.Deriv.Inv
/-! # The true inverse-metric curve behind the dual-number curvature calculation
The inverse is nonlinear in ε; in particular its rr component retains X²/g_xx.
At first order its derivatives are *not* prescribed independent data. -/
noncomputable section
namespace AdS4CFT3.Planar.Hor
set_option linter.unusedSimpArgs false
def aff(z:D)(e:ℂ):=z.fst+e*z.snd
lemma Raff(z:D):Rep (aff z) z:=by
  refine ⟨by simp [aff],?_⟩
  unfold aff
  convert (hasDerivAt_const (0:ℂ) z.fst).fun_add ((hasDerivAt_id' (0:ℂ)).mul_const z.snd) using 1 <;> ring
lemma Rneg {f:ℂ→ℂ}{a:D}(h:Rep f a):Rep (fun t=> -f t) (-a):=⟨by simp[h.1],h.2.neg⟩
def recJ(z:D):D:=j z.fst⁻¹ (-z.snd/z.fst^2)
lemma Rinv {f:ℂ→ℂ}{a:D}(h:Rep f a)(n:a.fst≠0):Rep (fun t=>(f t)⁻¹) (recJ a):=by
  refine ⟨by simp[recJ,h.1],?_⟩
  have z:f 0≠0:=by rwa [h.1]
  convert h.2.inv z using 1 <;> simp [recJ,h.1] <;> ring
/-- Inverse matrix of the exact, finite-amplitude radial-gauge metric. -/
def invE(A:Sound)(e:ℂ)(i k:Idx):ℂ:=
  if (i=0 ∧ k=1) ∨ (i=1 ∧ k=0) then 1
  else if i=1 ∧ k=1 then -aff (j 0 A.h.v) e+
    aff (j 0 A.x.v) e*aff (j 0 A.x.v) e*(aff (j 1 A.t.v) e)⁻¹
  else if (i=1 ∧ k=2) ∨ (i=2 ∧ k=1) then -aff (j 0 A.x.v) e*(aff (j 1 A.t.v) e)⁻¹
  else if i=2 ∧ k=2 then (aff (j 1 A.t.v) e)⁻¹
  else if i=3 ∧ k=3 then (aff (j 1 A.u.v) e)⁻¹ else 0
theorem exact_inverse(A:Sound)(e:ℂ)(ht:1+e*A.t.v≠0)(hu:1+e*A.u.v≠0)(i k:Idx):
   (S fun l=>aff ((tensor A).g i l) e*invE A e l k)=if i=k then 1 else 0:=by
  fin_cases i <;> fin_cases k <;> norm_num [S,tensor,back,amp,zeroJ,invE,aff] <;> field_simp [ht,hu] <;> ring
lemma invED(A:Sound)(i k:Idx):Rep (fun e=>invE A e i k) ((tensor A).gi i k):=by
  have x:=Raff (j 0 A.x.v)
  have h:=Raff (j 0 A.h.v)
  have t:=Rinv (Raff (j 1 A.t.v)) (by simp)
  have u:=Rinv (Raff (j 1 A.u.v)) (by simp)
  have rr:=Radd (Rneg h) (Rmul (Rmul x x) t)
  have rx:=Rmul (Rneg x) t
  have rrE:-(j 0 A.h.v)+(j 0 A.x.v)*(j 0 A.x.v)*recJ (j 1 A.t.v)=j 0 (-A.h.v):=by ext <;> simp [recJ]
  have rxE:-(j 0 A.x.v)*recJ (j 1 A.t.v)=j 0 (-A.x.v):=by ext <;> simp [recJ]
  rw [rrE] at rr;rw [rxE] at rx
  have z:∀c:ℂ,recJ (j 1 c)=j 1 (-c):=by intro c;ext <;> simp[recJ]
  rw [z] at t u
  fin_cases i <;> fin_cases k <;> norm_num [invE,tensor,iback,iamp,zeroJ] <;>
    first | exact rr | exact rx | simpa only [neg_mul] using rx | exact t | exact u | exact Rconst _ 
/-- ∂_a(g⁻¹) = −g⁻¹(∂_a g)g⁻¹. -/
def inverseD {K:Type*}[CommRing K](gi:Idx→Idx→K)(dg:Idx→Idx→Idx→K)(a i k:Idx):K:=
  -(S fun l=>S fun m=>gi i l*dg a l m*gi m k)
set_option maxHeartbeats 3000000 in
theorem invD_identity (A:Sound)(a i k:Idx):(tensor A).dgi a i k=
    inverseD (tensor A).gi (tensor A).dg a i k:=by
  fin_cases i <;> fin_cases k <;> by_cases ha:a=1 <;> ext <;>
    norm_num [inverseD,S,tensor,back,amp,iback,iamp,dR,dW,ha,zeroJ,jmul] <;> ring
def exactFrame(A:Sound)(e:ℂ):Frame ℂ:=
  ⟨fun i k=>aff ((tensor A).g i k) e, invE A e,
   fun a i k=>aff ((tensor A).dg a i k) e,
   inverseD (invE A e) (fun a i k=>aff ((tensor A).dg a i k) e),
   fun a b i k=>aff ((tensor A).dd a b i k) e⟩
theorem represents(A:Sound):Represents (exactFrame A) (tensor A):=by
  constructor
  · intro i k; exact Raff _
  · exact invED A
  · intro a i k; exact Raff _
  · intro a i k;rw [invD_identity];exact Rneg (RS fun l=>RS fun m=>
      Rmul (Rmul (invED A i l) (Raff ((tensor A).dg a l m))) (invED A m k))
  · intro a b i k;exact Raff _
end AdS4CFT3.Planar.Hor
