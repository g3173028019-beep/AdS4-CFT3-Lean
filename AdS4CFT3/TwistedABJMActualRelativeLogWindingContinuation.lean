import AdS4CFT3.TwistedABJMActualRelativeCartanLogWinding
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.Ring.Real
/-! # Global unwrapped relative-log winding along a genuine regular branch

On a preconnected parameter domain with continuous logarithmic
lifts of all actual Cartan holonomies and topological source, the
integer in the exact global Bethe row sum cannot jump. This is
stronger than constancy of its determinant root label modulo k:
the full unwrapped integer is constant for the chosen continuous
lifts. Consequently any two points on the same continuous regular
branch satisfy the exact mean-log displacement law independent
of the rank. No existence of such global branch through a chiral
singularity or Weyl degeneration is assumed.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

theorem continuous_actual_cartan_log_winding_constant
    {I0:Type*}[TopologicalSpace I0][PreconnectedSpace I0]
    (z:I0→CoeffPoint N)(Yt:I0→Flavors)(τt:I0→ℂ)
    (u v:I0→Fin N→ℂ)(η:I0→ℂ)
    (UC:∀i,Continuous (fun t=>u t i))(VC:∀i,Continuous (fun t=>v t i))(TC:Continuous η)
    (U:∀t i,Complex.exp (u t i)=lowerTuple (z t) i)
    (V:∀t j,Complex.exp (v t j)=upperTuple (z t) j)
    (T:∀t,Complex.exp (η t)=τt t)
    (R:∀t,configurationRegular (Yt t) (lowerTuple (z t)) (upperTuple (z t))∧
      solutions k (τt t) (Yt t) (lowerTuple (z t)) (upperTuple (z t))):
    ∀s t:I0,(N:ℂ)*η t+(k:ℂ)*actualRelativeUnwrappedLog (u t) (v t)=
      (N:ℂ)*η s+(k:ℂ)*actualRelativeUnwrappedLog (u s) (v s):=by
  let W(t:I0):ℂ:=(N:ℂ)*η t+(k:ℂ)*actualRelativeUnwrappedLog (u t) (v t)
  have E(t:I0):∃l:ℤ,W t=(l:ℂ)*(2*(Real.pi:ℂ)*I):=
    actual_relative_cartan_log_winding_exists (R t).1 (R t).2 (u t) (v t) (U t) (V t) (T t)
  choose m M using E
  have WC:Continuous W:=by
    unfold W actualRelativeUnwrappedLog
    have CS(s:Finset (Fin N)):Continuous (fun t=>∑i∈s,(v t i-u t i)):=by
      induction s using Finset.induction_on with
      | empty=>
        simp only [sum_empty]
        exact continuous_const
      | insert i s ni ih=>
        simp only [sum_insert ni]
        exact ((VC i).sub (UC i)).add ih
    exact (continuous_const.mul TC).add (continuous_const.mul (CS univ))
  have Cast(t:I0):(m t:ℝ)=(W t).im/(2*Real.pi):=by
    have F:=congrArg Complex.im (M t)
    norm_num [Complex.mul_re,Complex.mul_im] at F
    apply (eq_div_iff (by positivity:2*Real.pi≠0)).mpr
    linarith
  have MC:Continuous (fun t:I0=>(m t:ℝ)):=by
    simp_rw [Cast]
    exact (Complex.continuous_im.comp WC).div_const _
  have MI:Continuous m:=
    Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr MC
  have ML:IsLocallyConstant m:=(IsLocallyConstant.iff_continuous m).mpr MI
  intro s t
  change W t=W s
  rw [M t,M s,ML.apply_eq_of_preconnectedSpace t s]

theorem continuous_actual_relative_mean_log_displacement
    {I0:Type*}[TopologicalSpace I0][PreconnectedSpace I0]
    (hN:0<N)(hk:0<k)
    (z:I0→CoeffPoint N)(Yt:I0→Flavors)(τt:I0→ℂ)
    (u v:I0→Fin N→ℂ)(η:I0→ℂ)
    (UC:∀i,Continuous (fun t=>u t i))(VC:∀i,Continuous (fun t=>v t i))(TC:Continuous η)
    (U:∀t i,Complex.exp (u t i)=lowerTuple (z t) i)
    (V:∀t j,Complex.exp (v t j)=upperTuple (z t) j)
    (T:∀t,Complex.exp (η t)=τt t)
    (R:∀t,configurationRegular (Yt t) (lowerTuple (z t)) (upperTuple (z t))∧
      solutions k (τt t) (Yt t) (lowerTuple (z t)) (upperTuple (z t)))
    (s t:I0):
    actualRelativeUnwrappedLog (u t) (v t)/(N:ℂ)-
      actualRelativeUnwrappedLog (u s) (v s)/(N:ℂ)=-(η t-η s)/(k:ℂ):=by
  have E:=continuous_actual_cartan_log_winding_constant z Yt τt u v η UC VC TC U V T R s t
  have nN:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
  have nk:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  field_simp [nN,nk]
  linear_combination E

#print axioms continuous_actual_cartan_log_winding_constant
#print axioms continuous_actual_relative_mean_log_displacement
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
