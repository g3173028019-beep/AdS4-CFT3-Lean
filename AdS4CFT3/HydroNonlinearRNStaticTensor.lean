import AdS4CFT3.HydroNonlinearRNMixedTower
import AdS4CFT3.HydroNonlinearRNBiasDerivatives

/-!
# The cubic static stress/current tensor licensed by the RN saddle

Inserting a physical source u means −u_E∂β + u_N∂α. The resulting
full trilinear response differentiates the already calibrated two-point
thermodynamic Hessian along a *finite* change of the original intensive
forces. This prevents treating a formal polarization polynomial as a
connected thermal three-point derivation.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand RN

def hessianValue (β α : ℝ) (u v : Source) :=
  6*reducedMassieu α/β^4*u.1*v.1+
  2*charge1 α/β^3*(u.1*v.2+u.2*v.1)+charge2 α/β^2*u.2*v.2

def cubicValue (β α : ℝ) (u v w : Source) :=
  24*reducedMassieu α/β^5*(u.1*v.1*w.1)+
  6*charge1 α/β^4*(u.1*v.1*w.2+u.1*v.2*w.1+u.2*v.1*w.1)+
  2*charge2 α/β^3*(u.1*v.2*w.2+u.2*v.1*w.2+u.2*v.2*w.1)+
  charge3 α/β^2*(u.2*v.2*w.2)

theorem scaled_discriminant (x : ℝ) : disc x=(3+(chartCharge x)^2)*scaledRadius x := by
  have g:=horizon_gap x
  have h:6*scaledRadius x=scale+disc x := by unfold scaledRadius; ring
  nlinarith only [g,h]

theorem calibrated_charge2 (x : ℝ) : charge2 x=scaledRadius x*RN.isoSuscept ((chartCharge x)^2) := by
  have e:charge2 x=scaledRadius x+x^2/(2*disc x) := by
    unfold charge2 scaledRadius; field_simp [(disc_pos x).ne']
    ring_nf; rw [square_disc]; ring
  have z:2*chartCharge x*scaledRadius x=x := by unfold chartCharge; field_simp [(radius_positive x).ne']
  rw [e,scaled_discriminant]; unfold RN.isoSuscept
  field_simp [(radius_positive x).ne',show 3+(chartCharge x)^2≠0 by positivity]
  linear_combination (norm:=ring) -(x+2*chartCharge x*scaledRadius x)*z

theorem physical_hessian {β : ℝ} (bp : 0<β) (α : ℝ) (u v : Source) :
    Grand.hessian (chartCharge α) (chartRadius β α) u v=hessianValue β α u v := by
  have rp:0<chartRadius β α := div_pos (radius_positive α) bp
  let Q:=chartCharge α; let r:=chartRadius β α
  have hot:Q^2<3 := admissible_chart α
  obtain ⟨E,_⟩:=Grand.fixed_alpha_fluctuations rp hot
  obtain ⟨M,N⟩:=Grand.fixed_beta_fluctuations rp hot
  have t:RN.horizonTemp Q r=1/β := by
    have a:1/RN.horizonTemp Q r=β := (force_at_chart bp α).1
    have d:RN.horizonTemp Q r≠0 := (Grand.temperature_positive rp hot).ne'
    field_simp [bp.ne',d] at a ⊢; linarith
  have F:RN.pressure Q r=reducedMassieu α/β^3 := by
    have h:=force_energy bp α; change 2*RN.pressure Q r=_ at h
    field_simp [bp.ne'] at h ⊢; linarith
  change Grand.hessian Q r u v=_
  unfold Grand.hessian; rw [E,M,N,F,t,force_density bp]
  unfold hessianValue charge1
  rw [calibrated_charge2]
  unfold chartRadius Q
  field_simp [bp.ne']

def thermalKick (β : ℝ) (u : Source) (s : ℝ) := β-s*u.1
def electricKick (α : ℝ) (u : Source) (s : ℝ) := α+s*u.2

theorem kicked_entry {β α : ℝ} (bp : 0<β) (u : Source) (n : ℕ) {f : ℝ → ℝ} {f' : ℝ}
    (h : HasDerivAt f f' α) :
    HasDerivAt (fun s=>f (electricKick α u s)/(thermalKick β u s)^n)
      (f'*u.2/β^n+(n:ℝ)*f α*u.1/β^(n+1)) 0 := by
  have B:HasDerivAt (thermalKick β u) (-u.1) 0 := by
    rw [show thermalKick β u=(fun s:ℝ=>β+ -(s*u.1)) by funext s; unfold thermalKick; ring]
    apply (((hasDerivAt_id' (0:ℝ)).mul_const u.1).neg.const_add β).congr_deriv; ring
  have A:HasDerivAt (electricKick α u) u.2 0 := by
    apply (((hasDerivAt_id' (0:ℝ)).mul_const u.2).const_add α).congr_deriv; ring
  have hi:HasDerivAt f f' (electricKick α u 0) := by simpa [electricKick] using h
  have b0:thermalKick β u 0=β := by simp [thermalKick]
  apply ((hi.comp 0 A).fun_div (B.fun_pow n) (by rw [b0]; exact pow_ne_zero _ bp.ne')).congr_deriv
  simp only [b0,Function.comp_apply,electricKick,zero_mul,add_zero]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    field_simp [bp.ne']; ring

theorem cubic_from_kick {β α : ℝ} (bp : 0<β) (u v w : Source) :
    HasDerivAt (fun s=>hessianValue (thermalKick β w s) (electricKick α w s) u v)
      (cubicValue β α u v w) 0 := by
  have E:=(((kicked_entry bp w 4 (charge_gradient α)).const_mul 6).mul_const u.1).mul_const v.1
  have M:=((kicked_entry bp w 3 (charge_second α)).const_mul 2).mul_const (u.1*v.2+u.2*v.1)
  have N:=((kicked_entry bp w 2 (charge_third α)).mul_const u.2).mul_const v.2
  have H:=(E.add M).add N
  apply (H.congr_deriv (g':=cubicValue β α u v w) (by unfold cubicValue; norm_num; ring)).congr_of_eventuallyEq
  apply Eventually.of_forall; intro s; unfold hessianValue; dsimp only [Pi.add_apply]; ring

theorem cubic_symmetric (β α : ℝ) (u v w : Source) :
    cubicValue β α u v w=cubicValue β α v u w ∧
    cubicValue β α u v w=cubicValue β α w v u := by
  unfold cubicValue; constructor <;> ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
