import AdS4CFT3.RenyiChemicalExterior
import AdS4CFT3.RenyiCurrentResponse
import AdS4CFT3.RenyiStressDictionary
import AdS4CFT3.MaxwellAction
/-! # The R-current accounts for the ordinary/supersymmetric Rényi slope splitting
The source is the Euclidean R holonomy in a smooth two-parameter ensemble.
Physical inputs at finite N are stated separately: the replica Ward identity,
the supermultiplet relation in this normalization, and the localization mass
Ward identity. All covariance integrals and the bulk family derivatives are
computed, not assumed. -/
noncomputable section
namespace AdS4CFT3.Renyi.Response
open Real MeasureTheory Filter Set FourierTransform CFT CFT.Current
open scoped Topology SchwartzMap FourierTransform
def combined(Ct Cr U:ℝ):=wardSlope Ct U+(deriv Chemical.branch 1)^2/2*sourceWard Cr U
theorem combined_covariance(Ct Cr:ℝ):Tendsto (combined Ct Cr) atTop (𝓝 (π^4*Ct/12-π^4*Cr/4)):=by
  have h:=(universal_slope Ct).add ((current_susceptibility Cr).const_mul ((deriv Chemical.branch 1)^2/2))
  have e:π^4*Ct/12+(deriv Chemical.branch 1)^2/2*(-2*π^4*Cr)=π^4*Ct/12-π^4*Cr/4:=by rw [Chemical.path_velocity.deriv];ring
  rw [←e];exact h
def SupersymmetricThermalWard (s Ct Cr:ℝ):Prop:=Tendsto (combined Ct Cr) atTop (𝓝 s)
def RMultipletWard(Ct Cr:ℝ):Prop:=Cr=Ct/6
theorem finite_rank_susy {k n:ℕ}{c s Cr:ℝ}(hw:MassGas.MassWard k n c)
    (hm:RMultipletWard (3/(32*π^2)*c) Cr)(hR:SupersymmetricThermalWard s (3/(32*π^2)*c) Cr):
    s=deriv (deriv (MassGas.free k n)) 0/4:=by
  rw [tendsto_nhds_unique hR (combined_covariance _ _),hm,hw];field_simp [pi_ne_zero] <;> ring
theorem two_k1_susy {c s Cr:ℝ}(hw:MassGas.MassWard 1 2 c)(hm:RMultipletWard (3/(32*π^2)*c) Cr)
    (hR:SupersymmetricThermalWard s (3/(32*π^2)*c) Cr):s=7*π^2/48:=by
  rw [finite_rank_susy hw hm hR,MassGas.Two.hessian_k1];ring
theorem two_k2_susy {c s Cr:ℝ}(hw:MassGas.MassWard 2 2 c)(hm:RMultipletWard (3/(32*π^2)*c) Cr)
    (hR:SupersymmetricThermalWard s (3/(32*π^2)*c) Cr):s=π^2/6:=by
  rw [finite_rank_susy hw hm hR,MassGas.Two.hessian_k2];ring
/-- Relative Maxwell/Einstein coefficients from their respective native action normalizations. -/
lemma fields_ratio {L G g:ℝ}(hL:0<L)(hG:0<G)(hg:g^2=4*π*G/L^2):
    2/(π^2*g^2)=CFT.Stress.central L G/6:=by
  unfold CFT.Stress.central;rw [hg];field_simp [hL.ne',hG.ne',pi_ne_zero] <;> ring
/-- Distributional Maxwell response with the **same** stress coefficient
  used in the holographic stress tensor, not an algebraically assigned C_R. -/
theorem gauged_current {L G g:ℝ}(hL:0<L)(hG:0<G)(hg:0<g)(hm:g^2=4*π*G/L^2)(i j:Fin 3)(φ:𝓢(E3,ℂ)):
    𝓕 (((CFT.Stress.central L G/6:ℝ):ℂ) • current i j) φ=
      ∫ ξ:E3,(-Scalar.momentumNorm (Maxwell.Action.angular ξ)*Maxwell.projector (Maxwell.Action.angular ξ) i j/g^2:ℝ) • φ ξ:=by
  have e:2/((π:ℂ)^2*(g:ℂ)^2)=((CFT.Stress.central L G/6:ℝ):ℂ):=by exact_mod_cast fields_ratio hL hG hm
  rw [←e];exact Maxwell.Action.twoPoint_coefficient hg i j φ
theorem matched_charge {L G g:ℝ}(hL:0<L)(hG:0<G)(hg:g^2=4*π*G/L^2):
    Tendsto (sourceWard (2/(π^2*g^2))) atTop
      (𝓝 (deriv (deriv (fun η=>Chemical.energy 1 η (roundF L G))) 0)) ∧
    Tendsto (combined (CFT.Stress.central L G) (2/(π^2*g^2))) atTop
      (𝓝 (deriv (fun q=>finitePart q (roundF L G)) 1)):=by
  rw [fields_ratio hL hG hg,(Chemical.susceptibility _).deriv,(Ordinary.supersymmetric_slope _).deriv]
  have h1:-(2*roundF L G)= -2*π^4*(CFT.Stress.central L G/6):=by unfold roundF CFT.Stress.central;field_simp [hG.ne',pi_ne_zero] <;> ring
  have h2:roundF L G/4=π^4*CFT.Stress.central L G/12-π^4*(CFT.Stress.central L G/6)/4:=by unfold roundF CFT.Stress.central;field_simp [hG.ne',pi_ne_zero] <;> ring
  exact ⟨h1.symm ▸ current_susceptibility _,h2.symm ▸ combined_covariance _ _⟩
theorem microscopic_susy {k:ℕ}(hk:0<k){c Cr s:ℕ→ℝ}(hw:∀n,MassGas.MassWard k n (c n))
    (hm:∀n,RMultipletWard (3/(32*π^2)*c n) (Cr n))
    (hR:∀n,SupersymmetricThermalWard (s n) (3/(32*π^2)*c n) (Cr n)):
    Tendsto (fun n=>s n/MassGas.Tilt.size n) atTop (𝓝 (deriv (fun q=>finitePart q (π*sqrt (2*(k:ℝ))/3)) 1)):=by
  rw [(Ordinary.supersymmetric_slope _).deriv]
  have h:=(MassGas.Centered.hessian_limit hk).div_const 4
  have e:MassGas.Tilt.rate k/4=π*sqrt (2*(k:ℝ))/3/4:=by unfold MassGas.Tilt.rate;ring
  rw [←e]
  apply h.congr;intro n
  rw [finite_rank_susy (hw n) (hm n) (hR n)];change (deriv (deriv (MassGas.free k n)) 0/MassGas.Tilt.size n)/4=_;ring
end AdS4CFT3.Renyi.Response
