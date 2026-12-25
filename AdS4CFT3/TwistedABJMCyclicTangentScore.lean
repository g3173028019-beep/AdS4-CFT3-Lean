import AdS4CFT3.TwistedABJMAllCyclicSheets
import Mathlib.Analysis.Calculus.LogDeriv
/-! # Logarithmic tangent response of a genuine cyclic Bethe scattering edge
This is the actual differentiated rational matter factor at a regular
torus point. Summing over all d charged sheets gives d times the lower
rank edge score in the powered fugacities. The transverse characters
are not replaced by that same derivative. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {d:ℕ}{ω:ℂ}

def tangentEdge (Y:Flavors)(r:ℂ):ℂ:=r*logDeriv (matter Y) r

theorem torus_matter_nz (Y:Flavors)(r:ℂ)(reg:regular Y r)(nz:∀a,Y a≠0):matter Y r≠0:=
  mul_ne_zero (mul_ne_zero (nz _) (nz _)) (div_ne_zero reg.1 reg.2)

theorem matter_analytic (Y:Flavors)(r:ℂ)(reg:regular Y r):DifferentiableAt ℂ (matter Y) r:=by
  have num:DifferentiableAt ℂ (fun z:ℂ=>(1-Y 2*z)*(1-Y 3*z)) r:=by fun_prop
  have den:DifferentiableAt ℂ (fun z:ℂ=>(Y 0-z)*(Y 1-z)) r:=by fun_prop
  exact (num.div den reg.2).const_mul (Y 0*Y 1)

theorem one_sheet_score (Y:Flavors)(r:ℂ)(s:Fin d)(reg:regular Y (sheet ω s r)):
    r*logDeriv (fun z=>matter Y (sheet ω s z)) r=tangentEdge Y (sheet ω s r):=by
  have g:HasDerivAt (fun z:ℂ=>sheet ω s z) (ω^s.val) r:=by
    simpa only [sheet,mul_one] using (hasDerivAt_id' r).const_mul (ω^s.val)
  have e:=logDeriv_comp (matter_analytic Y _ reg) g.differentiableAt
  rw [tangentEdge,←Function.comp_def (f:=matter Y) (g:=fun z=>sheet ω s z),e,g.deriv]
  unfold sheet;ring

theorem powered_score (d:ℕ)(hd:0<d)(Y:Flavors)(r:ℂ)(reg:regular (powered d Y) (r^d)):
    r*logDeriv (fun z=>matter (powered d Y) (z^d)) r=(d:ℂ)*tangentEdge (powered d Y) (r^d):=by
  have g:=hasDerivAt_pow d r
  have e:=logDeriv_comp (g:=fun z:ℂ=>z^d) (x:=r) (matter_analytic _ _ reg) g.differentiableAt
  rw [←Function.comp_def (f:=matter (powered d Y)) (g:=fun z:ℂ=>z^d),e,g.deriv,tangentEdge]
  have p:r^(d-1)*r=r^d:=by rw [←pow_succ];congr 1;omega
  linear_combination (d:ℂ)*logDeriv (matter (powered d Y)) (r^d)*p

theorem constant_mode_score (hω:IsPrimitiveRoot ω d)(hd:0<d)(Y:Flavors)(r:ℂ)
    (reg:regular (powered d Y) (r^d))(nz:∀a,Y a≠0):
    (∑s:Fin d,tangentEdge Y (sheet ω s r))=(d:ℂ)*tangentEdge (powered d Y) (r^d):=by
  have R:=(no_hidden_sheet_poles hω hd Y r).mpr reg
  have fd(s:Fin d):DifferentiableAt ℂ (fun t=>matter Y (sheet ω s t)) r:=
    (matter_analytic Y _ (R s)).comp r (by unfold sheet;fun_prop)
  have denom:=logDeriv_fun_prod (s:=(univ:Finset (Fin d))) (x:=r)
    (f:=fun s t=>matter Y (sheet ω s t)) (fun s _=>torus_matter_nz Y _ (R s) nz) (fun s _=>fd s)
  rw [←powered_score d hd Y r reg,show (fun z=>matter (powered d Y) (z^d))=
    (fun z=>∏s:Fin d,matter Y (sheet ω s z)) from funext (fun z=>(all_scattering_cycles hω hd Y z).symm),
    denom,Finset.mul_sum]
  exact sum_congr rfl (fun s _=>(one_sheet_score Y r s (R s)).symm)

/-- The reduced mode has d times the level and d times each edge; the
linearized fixed locus scales uniformly, not just its matter branch. -/
theorem fixed_row_tangent {J:Type*}[Fintype J](hω:IsPrimitiveRoot ω d)(hd:0<d)(κ:ℕ)(Y:Flavors)
    (v:J→ℂ)(A:ℂ)(B:J→ℂ)(reg:∀j,regular (powered d Y) (v j^d))(nz:∀a,Y a≠0):
    (d*κ:ℕ)*A+(∑j:J,∑s:Fin d,tangentEdge Y (sheet ω s (v j))*(B j-A))=
    (d:ℂ)*((κ:ℂ)*A+∑j:J,tangentEdge (powered d Y) ((v j)^d)*(B j-A)):=by
  have each(j:J):(∑s:Fin d,tangentEdge Y (sheet ω s (v j))*(B j-A))=
      (d:ℂ)*(tangentEdge (powered d Y) (v j^d)*(B j-A)):=by
    rw [←Finset.sum_mul,constant_mode_score hω hd Y _ (reg j) nz,mul_assoc]
  simp only [each,←Finset.mul_sum,Nat.cast_mul];ring

#print axioms constant_mode_score
#print axioms fixed_row_tangent
end AdS4CFT3.Twisted.CyclicSector
