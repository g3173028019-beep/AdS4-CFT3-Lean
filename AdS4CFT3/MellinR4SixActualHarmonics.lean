import AdS4CFT3.MellinR4RawPolarFacts
import AdS4CFT3.MellinProtectedMixedPrimaryResidues
/-!
# All six original 22pp R⁴ tensor channels on the twist-two Mellin pole

Use the full signed R422pp ancillary and the Y_nm of ACR (2.7).
The upper three numerators vanish at identical charge, the lower
three generally do not. These lower three give a genuine logarithm
at the identical-charge pole. A universal "simple-pole" prescription
would incorrectly remove the long anomalous dimension.
-/
namespace AdS4CFT3.MellinR4SixActualHarmonics
open Filter
open scoped Topology
open MellinProtectedRawHarmonics (den k0 first mixed twoL cross twoR)
noncomputable section

inductive Rep | singlet | adjoint | symmetric | two | mixed567 | plus
  deriving DecidableEq

/-- The coefficients of the six ambient polarization monomials are
not treated as six independent physical representations. -/
structure Polar where
  constant : ℂ
  sigma : ℂ
  tau : ℂ
  sigma2 : ℂ
  sigmatau : ℂ
  tau2 : ℂ

def original (p s t:ℂ):Polar:=
  ⟨k0 p s t,first p s t,mixed p s t,twoL p s t,cross p s t,twoR p s t⟩

def y22 (r:Polar):ℂ:=(r.sigma2+r.tau2+r.sigmatau)/6
def y20 (r:Polar):ℂ:=(2*r.sigma2+2*r.tau2-r.sigmatau)/6
def y21 (r:Polar):ℂ:=(r.sigma2-r.tau2)/2
def y10 (r:Polar):ℂ:=(r.sigma-r.tau)/2+(2/5)*y21 r
def y11 (r:Polar):ℂ:=(r.sigma+r.tau)/2+(1/3)*y20 r+(2/3)*y22 r
def y00 (r:Polar):ℂ:=r.constant+y11 r/4-y20 r/21-y22 r/15

def component (c:Rep):Polar→ℂ:=
  match c with
  | .singlet=>y00 | .adjoint=>y10 | .symmetric=>y11
  | .two=>y20 | .mixed567=>y21 | .plus=>y22

theorem reconstruction (r:Polar) (s t:ℂ):
    r.constant+r.sigma*s+r.tau*t+r.sigma2*s^2+r.sigmatau*s*t+r.tau2*t^2=
      y00 r+y10 r*(s-t)+y11 r*(s+t-1/4)+
      y20 r*(s^2+t^2-2*s*t-(1/3)*(s+t)+1/21)+
      y21 r*(s^2-t^2-(2/5)*(s-t))+
      y22 r*(s^2+t^2+4*s*t-(2/3)*(s+t)+1/15):=by
  unfold y00 y11 y10 y21 y20 y22;ring

/-- Orientation verified against M4 in each of the six ambient terms. -/
def raw (c:Rep) (p s t:ℂ):ℂ:=-component c (original p s t)/den p

def charge : Rep→ℂ→ℂ
  | .plus,p=>4*p*(p-2)/((p+3)*(p+5))
  | .mixed567,p=>4*(p-2)*(5*p+12)/((p+3)*(p+5))
  | .two,p=>8*(p-2)/(p+5)
  | .symmetric,p=>16*(p+4)*(3*p+10)/((p+3)*(p+5))
  | .adjoint,p=>8*(5*p+22)/(5*(p+5))
  | .singlet,_=>16/35

def weight : Rep→ℂ→ℂ
  | .plus,_=>1
  | .mixed567,y=>2*y-1
  | .two,y=>3*y^2-3*y+2
  | .symmetric,y=>3*y^2-3*y+1
  | .adjoint,y=>(2*y-1)*(5*y^2-5*y+6)
  | .singlet,y=>35*y^4-70*y^3+85*y^2-50*y+24

/-- Independently project the original Ward tensor, then substitute
the radial pole; do not infer the lower irreps from the short ones. -/
theorem all_originals (c:Rep) {p:ℂ} (h3:p+3≠0) (h5:p+5≠0) (y:ℂ):
    raw c p 2 ((p+2)/2-2*y)=charge c p*weight c y:=by
  unfold raw original
  rw [MellinR4RawPolarFacts.k0Head,MellinR4RawPolarFacts.firstHead,MellinR4RawPolarFacts.mixedHead,MellinR4RawPolarFacts.twoLHead,MellinR4RawPolarFacts.crossHead,MellinR4RawPolarFacts.twoRHead]
  cases c <;> simp only [component,charge,weight,y00,y11,y10,y21,y20,y22,den,
    MellinR4RawPolarFacts.k0At,MellinR4RawPolarFacts.firstAt,MellinR4RawPolarFacts.mixedAt,MellinR4RawPolarFacts.twoLAt,MellinR4RawPolarFacts.crossAt,MellinR4RawPolarFacts.twoRAt] <;>
    field_simp [h3,h5] <;> ring

theorem collision_split (c:Rep):
    charge c 2=0 ↔ c=.plus ∨ c=.mixed567 ∨ c=.two:=by
  cases c <;> norm_num [charge]

theorem identical (y:ℂ):
    raw .singlet 2 2 (2-2*y)=(16/35)*weight .singlet y ∧
    raw .symmetric 2 2 (2-2*y)=(1536/35)*weight .symmetric y ∧
    raw .adjoint 2 2 (2-2*y)=(256/35)*weight .adjoint y:=by
  have h (c:Rep):=all_originals c (p:=2) (by norm_num) (by norm_num) y
  have A:=h Rep.singlet
  have B:=h Rep.symmetric
  have C:=h Rep.adjoint
  norm_num [charge] at A B C ⊢
  exact ⟨A,B,C⟩

/-- Physical pre-angular kernel; the two upper short channels are
exactly the channels of the previously checked tensor pole. -/
def kernel (c:Rep) (p:ℝ) (y z:ℂ):ℂ:=
  (MellinProtectedMixedPrimaryResidues.radiusB p:ℂ)*
    Complex.Gamma ((p:ℂ)/2-1+z)*Complex.Gamma z*
    raw c p (2-2*z) (((p:ℂ)+2)/2-2*y)

theorem continuous_original (c:Rep) (p t:ℂ):
    Continuous (fun z:ℂ=>raw c p (2-2*z) t):=by
  have H (a b d e f g:ℂ→ℂ) (A:Continuous a) (B:Continuous b) (D:Continuous d)
      (E:Continuous e) (F:Continuous f) (G:Continuous g):
      Continuous (fun z:ℂ=> -component c ⟨a z,b z,d z,e z,f z,g z⟩/den p):=by
    cases c <;> simp only [component,y00,y11,y10,y21,y20,y22] <;> fun_prop
  exact H _ _ _ _ _ _
    (MellinR4RawPolarFacts.k0Cont p t) (MellinR4RawPolarFacts.firstCont p t) (MellinR4RawPolarFacts.mixedCont p t) (MellinR4RawPolarFacts.twoLCont p t) (MellinR4RawPolarFacts.crossCont p t) (MellinR4RawPolarFacts.twoRCont p t)

/-- The double-pole coefficient at p=2 controls the U log U term.
The -log U sign comes from U^(-z); no simple coefficient at such
a collision is asserted by this theorem. -/
theorem double (c:Rep) (y:ℂ):
    Tendsto (fun z:ℂ=>z^2*kernel c 2 y z) (𝓝[≠] 0)
      (𝓝 (1120*(charge c 2*weight c y))):=by
  have B:MellinProtectedMixedPrimaryResidues.radiusB 2=1120:=by norm_num [MellinProtectedMixedPrimaryResidues.radiusB]
  have D:=((continuous_original c 2 (2-2*y)).continuousAt (x:=0)).continuousWithinAt (s:={0}ᶜ)
  have G:=((tendsto_const_nhds (x:=(1120:ℂ))).mul (Complex.tendsto_self_mul_Gamma_nhds_zero.pow 2)).mul D.tendsto
  simp only [mul_zero,sub_zero,one_pow,mul_one] at G
  have A:=all_originals c (p:=2) (by norm_num) (by norm_num) y
  norm_num only [show ((2:ℂ)+2)/2=2 by norm_num] at A
  rw [←A]
  convert G using 1
  funext z
  unfold kernel
  rw [B]
  norm_num only [Complex.ofReal_ofNat,show ((2:ℂ)+2)/2=2 by norm_num,show (2:ℂ)/2-1=0 by norm_num,zero_add]
  ring

#print axioms all_originals
#print axioms double
end
end AdS4CFT3.MellinR4SixActualHarmonics
