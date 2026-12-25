import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
/-! # Original magnetic response lattice for all four bifundamentals
The Ramond one-loop weight is exp(iu/2)/(1−exp(iu)), with the original
signed monopole exponent ±d−nₐ+1. Hence a background-only flux
displacement δ changes the microscopic product by the character
∏wₐ^(−δₐ), independently of the gauge flux. The three standard
baryonic and two intradoublet magnetic directions generate the
twist-preserving lattice only after doubling: the index-two
saturation matters for shifts with odd doublet charge. The exact
integer identity below avoids assuming a fictitious integral basis. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.MagneticLattice
open Finset Complex Filter
abbrev FluxVector:=Fin 4→ℤ
def baryonic:FluxVector:=![1,1,-1,-1]
def firstSplit:FluxVector:=![1,-1,0,0]
def secondSplit:FluxVector:=![0,0,1,-1]

def baryonicCoord (δ:FluxVector):ℤ:=δ 0+δ 1
def firstCoord (δ:FluxVector):ℤ:=δ 0-δ 1
def secondCoord (δ:FluxVector):ℤ:=δ 2-δ 3

theorem preserve_flux_constraint (δ:FluxVector)(h:∑a,δ a=0):
    ∀a:Fin 4,2*δ a=baryonicCoord δ*baryonic a+firstCoord δ*firstSplit a+secondCoord δ*secondSplit a:=by
  rw [Fin.sum_univ_four] at h
  intro a;fin_cases a <;>simp [baryonicCoord,firstCoord,secondCoord,baryonic,firstSplit,secondSplit] <;>omega

theorem all_three_directions_balanced:
    (∑a,baryonic a)=0 ∧ (∑a,firstSplit a)=0 ∧ (∑a,secondSplit a)=0:=by
  norm_num [Fin.sum_univ_four,baryonic,firstSplit,secondSplit]

theorem integral_basis_is_not_saturated :
    ∃δ:FluxVector,(∑a,δ a)=0 ∧ ¬∃b x y:ℤ,∀a:Fin 4,δ a=b*baryonic a+x*firstSplit a+y*secondSplit a:=by
  refine ⟨![1,0,-1,0],by norm_num [Fin.sum_univ_four],?_⟩
  rintro ⟨b,x,y,H⟩
  have h0:=H 0;have h1:=H 1
  change 1=b*1+x*1+y*0 at h0
  change 0=b*1+x*(-1)+y*0 at h1
  omega

def ramondWeight (u:ℂ):ℂ:=Complex.exp (Complex.I*u/2)/(1-Complex.exp (Complex.I*u))
def chirality (a:Fin 4):ℤ:=if a.val<2 then 1 else -1
def physicalWeight (A:Fin 4→ℂ)(v:ℂ)(a:Fin 4):ℂ:=ramondWeight ((chirality a:ℂ)*v+A a)
def actualMatterFactor (d:ℤ)(n:FluxVector)(A:Fin 4→ℂ)(v:ℂ):ℂ:=
  ∏a:Fin 4,(physicalWeight A v a)^(chirality a*d-n a+1)

theorem microscopic_weights_ne_zero (A:Fin 4→ℂ)(v:ℂ)
    (R:∀a,1-Complex.exp (Complex.I*((chirality a:ℂ)*v+A a))≠0):
    ∀a,physicalWeight A v a≠0:=by
  intro a;exact div_ne_zero (Complex.exp_ne_zero _) (R a)

def fluxResponse (W:Fin 4→ℂ)(δ:FluxVector):ℂ:=∏a:Fin 4,(W a)^(-δ a)

theorem fluxResponse_ne_zero (W:Fin 4→ℂ)(nw:∀a,W a≠0)(δ:FluxVector):
    fluxResponse W δ≠0:=prod_ne_zero_iff.mpr (fun a _=>zpow_ne_zero _ (nw a))

theorem actual_background_shift (d:ℤ)(n δ:FluxVector)(A:Fin 4→ℂ)(v:ℂ)
    (R:∀a,1-Complex.exp (Complex.I*((chirality a:ℂ)*v+A a))≠0):
    actualMatterFactor d (fun a=>n a+δ a) A v=
      actualMatterFactor d n A v*fluxResponse (physicalWeight A v) δ:=by
  unfold actualMatterFactor fluxResponse
  have E(a:Fin 4):chirality a*d-(n a+δ a)+1=(chirality a*d-n a+1)+(-δ a):=by ring
  simp_rw [E,zpow_add₀ (microscopic_weights_ne_zero A v R _)]
  exact prod_mul_distrib

theorem fluxResponse_add (W:Fin 4→ℂ)(nw:∀a,W a≠0)(δ ε:FluxVector):
    fluxResponse W (fun a=>δ a+ε a)=fluxResponse W δ*fluxResponse W ε:=by
  unfold fluxResponse;simp_rw [neg_add,zpow_add₀ (nw _),prod_mul_distrib]

theorem fluxResponse_scaled (W:Fin 4→ℂ)(m:ℤ)(δ:FluxVector):
    fluxResponse W (fun a=>m*δ a)=(fluxResponse W δ)^m:=by
  unfold fluxResponse
  rw [←Finset.prod_zpow]
  apply prod_congr rfl;intro a _
  rw [show -(m*δ a)=(-δ a)*m by ring,zpow_mul]

theorem fluxResponse_squared_twist_lattice (W:Fin 4→ℂ)(nw:∀a,W a≠0)(δ:FluxVector)
    (h:∑a,δ a=0):
    (fluxResponse W δ)^2=
      (fluxResponse W baryonic)^(baryonicCoord δ)*
      (fluxResponse W firstSplit)^(firstCoord δ)*
      (fluxResponse W secondSplit)^(secondCoord δ):=by
  rw [←show fluxResponse W (fun a=>(2:ℤ)*δ a)=(fluxResponse W δ)^2 by exact fluxResponse_scaled W 2 δ]
  rw [show (fun a=>(2:ℤ)*δ a)=(fun a=>(baryonicCoord δ*baryonic a+firstCoord δ*firstSplit a)+secondCoord δ*secondSplit a)
    from funext (preserve_flux_constraint δ h),fluxResponse_add W nw,fluxResponse_add W nw,
    fluxResponse_scaled,fluxResponse_scaled,fluxResponse_scaled]

theorem exact_log_fluxResponse (W:Fin 4→ℂ)(nw:∀a,W a≠0)(δ:FluxVector):
    Real.log ‖fluxResponse W δ‖= -(∑a:Fin 4,(δ a:ℝ)*Real.log ‖W a‖):=by
  unfold fluxResponse;rw [norm_prod,Real.log_prod (fun a _=>norm_ne_zero_iff.mpr (zpow_ne_zero _ (nw a)))]
  simp only [norm_zpow,Real.log_zpow,Int.cast_neg,neg_mul,sum_neg_distrib]

theorem twist_lattice_log_response (W:Fin 4→ℂ)(nw:∀a,W a≠0)(δ:FluxVector)
    (h:∑a,δ a=0):
    2*Real.log ‖fluxResponse W δ‖=
      (baryonicCoord δ:ℝ)*Real.log ‖fluxResponse W baryonic‖+
      (firstCoord δ:ℝ)*Real.log ‖fluxResponse W firstSplit‖+
      (secondCoord δ:ℝ)*Real.log ‖fluxResponse W secondSplit‖:=by
  have nW(ε:FluxVector):‖fluxResponse W ε‖≠0:=norm_ne_zero_iff.mpr (fluxResponse_ne_zero W nw ε)
  have H:=congrArg (fun z:ℂ=>Real.log ‖z‖) (fluxResponse_squared_twist_lattice W nw δ h)
  simp only [norm_pow,norm_mul,norm_zpow,Real.log_pow,Real.log_zpow,Nat.cast_ofNat] at H
  rw [Real.log_mul (mul_ne_zero (zpow_ne_zero _ (nW _)) (zpow_ne_zero _ (nW _))) (zpow_ne_zero _ (nW _)),
    Real.log_mul (zpow_ne_zero _ (nW _)) (zpow_ne_zero _ (nW _)),Real.log_zpow,Real.log_zpow,Real.log_zpow] at H
  exact H

#print axioms actual_background_shift
#print axioms twist_lattice_log_response
end AdS4CFT3.Twisted.CyclicSector.MagneticLattice

