import AdS4CFT3.TwistedABJMActualCompleteIndexLocalSourceResponse
import AdS4CFT3.TwistedABJMPrincipalActiveFiniteSum
/-! # Real principal chemical directions and exact local analytic half-lift

At an arbitrary positive principal angle θ and tangent v of
zero total, θ+t v remains principal for small real t.
The real physical fugacity path is the restriction of the
balanced complex exponential source of log velocity
h_a=2π i v_a. On that real neighborhood its canonical
principal half-fugacity is exactly the local analytic
chemical half-lift through the original H, proved by
continuity and the two square-root signs. Thus the physical
real directional source inherits the previous complex
orbital derivative without imposing an artificial complex
principal chamber. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

def principalAngleAffineLine(θ:Angles)(v:Angles)(t:ℝ):Angles:=
  fun a=>θ a+t*v a

def principalAngleRealGerm(θ:PrincipalAnglePoint)(v:Angles)(t:ℝ):PrincipalAnglePoint:=
  if P:principalAngles (principalAngleAffineLine θ.val v t) then ⟨principalAngleAffineLine θ.val v t,P⟩
  else θ

def principalDirectionLogSource(v:Angles):Flavors:=fun a=>2*(Real.pi:ℂ)*I*(v a:ℂ)

theorem principal_direction_log_source_balanced {v:Angles}(B:∑a:Fin 4,v a=0):
    ∑a:Fin 4,principalDirectionLogSource v a=0:=by
  unfold principalDirectionLogSource
  rw [←mul_sum,←Complex.ofReal_sum,B,Complex.ofReal_zero,mul_zero]

theorem principal_angle_affine_line_continuous(θ v:Angles):
    Continuous (principalAngleAffineLine θ v):=by
  apply continuous_pi
  intro a;unfold principalAngleAffineLine;fun_prop

theorem principal_angle_real_germ_at_zero(θ:PrincipalAnglePoint)(v:Angles):principalAngleRealGerm θ v 0=θ:=by
  have E:principalAngleAffineLine θ.val v 0=θ.val:=by funext a;simp [principalAngleAffineLine]
  unfold principalAngleRealGerm
  rw [dif_pos (by rw [E];exact θ.property)]
  exact Subtype.ext E

theorem principal_angle_real_germ_eventual_line(θ:PrincipalAnglePoint){v:Angles}(B:∑a:Fin 4,v a=0):
    ∀ᶠt:ℝ in 𝓝 0,(principalAngleRealGerm θ v t).val=principalAngleAffineLine θ.val v t:=by
  have P:∀ᶠt:ℝ in 𝓝 0,∀a:Fin 4,0<principalAngleAffineLine θ.val v t a:=by
    apply eventually_all.mpr
    intro a
    have C:ContinuousAt (fun t:ℝ=>principalAngleAffineLine θ.val v t a) 0:=
      ((continuous_apply a).comp (principal_angle_affine_line_continuous θ.val v)).continuousAt
    exact continuousAt_const.eventually_lt C (by simpa [principalAngleAffineLine] using θ.property.1 a)
  filter_upwards [P] with t X
  unfold principalAngleRealGerm
  rw [dif_pos (show principalAngles (principalAngleAffineLine θ.val v t) from ⟨X,by
    unfold principalAngleAffineLine
    rw [sum_add_distrib,←mul_sum,B,mul_zero,add_zero,θ.property.2]⟩)]

theorem principal_angle_real_germ_continuousAt(θ:PrincipalAnglePoint){v:Angles}(B:∑a:Fin 4,v a=0):
    ContinuousAt (principalAngleRealGerm θ v) 0:=by
  unfold ContinuousAt
  rw [principal_angle_real_germ_at_zero]
  apply tendsto_subtype_rng.mpr
  have E:principalAngleAffineLine θ.val v 0=θ.val:=by funext a;simp [principalAngleAffineLine]
  have C:ContinuousAt (principalAngleAffineLine θ.val v) 0:=(principal_angle_affine_line_continuous θ.val v).continuousAt
  rw [ContinuousAt,E] at C
  have U:(fun t:ℝ=>(principalAngleRealGerm θ v t).val)=ᶠ[𝓝 0]principalAngleAffineLine θ.val v:=
    principal_angle_real_germ_eventual_line θ B
  exact C.congr' U.symm

theorem principal_affine_line_fugacity(θ v:Angles)(t:ℝ):
    phaseFugacity (principalAngleAffineLine θ v t)=
      actualExponentialChemicalSource (phaseFugacity θ) (principalDirectionLogSource v) (t:ℂ):=by
  funext a
  unfold phaseFugacity principalAngleAffineLine actualExponentialChemicalSource principalDirectionLogSource
  push_cast
  rw [mul_add,Complex.exp_add]
  congr 2 <;>ring

theorem principal_real_germ_fugacity_eventual(θ:PrincipalAnglePoint){v:Angles}(B:∑a:Fin 4,v a=0):
    ∀ᶠt:ℝ in 𝓝 0,phaseFugacity (principalAngleRealGerm θ v t).val=
      actualExponentialChemicalSource (phaseFugacity θ.val) (principalDirectionLogSource v) (t:ℂ):=
  (principal_angle_real_germ_eventual_line θ B).mono (fun t E=>(congrArg phaseFugacity E).trans
    (principal_affine_line_fugacity θ.val v t))

theorem principal_real_germ_half_lift_eventual(θ:PrincipalAnglePoint){v:Angles}(B:∑a:Fin 4,v a=0):
    ∀ᶠt:ℝ in 𝓝 0,principalHalfFugacity (principalAngleRealGerm θ v t).val=
      localPhysicalChemicalHalfLift (principalHalfFugacity θ.val) (phaseFugacity θ.val)
        (actualExponentialChemicalSource (phaseFugacity θ.val) (principalDirectionLogSource v)) (t:ℂ):=by
  let H:=principalHalfFugacity θ.val
  let Y:=phaseFugacity θ.val
  let h:=principalDirectionLogSource v
  let Yt:=actualExponentialChemicalSource Y h
  let Ht:=localPhysicalChemicalHalfLift H Y Yt
  let K(t:ℝ):Flavors:=principalHalfFugacity (principalAngleRealGerm θ v t).val
  let ny:=phaseFugacity_nonzero θ.val
  have L:PhysicalHalfLift Y H:=principal_half_fugacity_valid θ.property
  have H0:Ht 0=H:=local_physical_chemical_lift_at_base (actual_exponential_chemical_source_at_zero Y h) ny
  have K0:K 0=H:=by simp [K,H,principal_angle_real_germ_at_zero]
  have Kc:ContinuousAt K 0:=principal_half_fugacity_continuous.continuousAt.comp
    (continuous_subtype_val.continuousAt.comp (principal_angle_real_germ_continuousAt θ B))
  have Hc(a:Fin 4):ContinuousAt (fun t:ℝ=>Ht (t:ℂ) a) 0:=by
    have F:ContinuousAt (fun t:ℂ=>Ht t a) ((0:ℝ):ℂ):=by
      simpa only [Complex.ofReal_zero] using (local_physical_chemical_lift_response (H:=H)
        (actual_exponential_chemical_source_at_zero Y h) ny (actual_exponential_chemical_source_derivative Y h) a).continuousAt
    exact F.comp (Complex.continuous_ofReal.continuousAt (x:=0))
  have Hv:∀ᶠt:ℝ in 𝓝 0,PhysicalHalfLift (Yt (t:ℂ)) (Ht (t:ℂ)):=
    (Complex.continuous_ofReal.continuousAt.tendsto (x:=0)).eventually
      (local_physical_chemical_half_lift_eventual (actual_exponential_chemical_source_at_zero Y h) ny L
        (actual_exponential_chemical_source_derivative Y h)
        (Eventually.of_forall (actual_exponential_chemical_source_balanced
          (phaseFugacity_balanced θ.property) (principal_direction_log_source_balanced B))))
  have Ex:∀ᶠt:ℝ in 𝓝 0,∀a:Fin 4,K t a/Ht (t:ℂ) a≠ -1:=by
    apply eventually_all.mpr
    intro a
    have C:ContinuousAt (fun t:ℝ=>K t a/Ht (t:ℂ) a) 0:=
      ((continuous_apply a).continuousAt.comp Kc).div (Hc a)
        (by rw [Complex.ofReal_zero,H0];exact half_lift_nonzero L a)
    apply C.eventually_ne
    rw [Complex.ofReal_zero,H0,K0,div_self (half_lift_nonzero L a)]
    norm_num
  filter_upwards [Hv,Ex,principal_real_germ_fugacity_eventual θ B] with t V X E
  funext a
  have W:=principal_half_fugacity_valid (principalAngleRealGerm θ v t).property
  have Ksq:K t a^2=Yt (t:ℂ) a:=(W.1 a).trans (congrFun E a)
  have Hsq:Ht (t:ℂ) a^2=Yt (t:ℂ) a:=V.1 a
  have N:Ht (t:ℂ) a≠0:=half_lift_nonzero V a
  have Sq:(K t a/Ht (t:ℂ) a)^2=1:=by rw [div_pow,Ksq,←Hsq,div_self (pow_ne_zero 2 N)]
  exact (div_eq_one_iff_eq N).mp ((sq_eq_one_iff.mp Sq).resolve_right (X a))

#print axioms principal_angle_real_germ_continuousAt
#print axioms principal_real_germ_half_lift_eventual
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
