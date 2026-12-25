import AdS4CFT3.HydroElectricRNVectorForcedSolution
/-!
# Actual finite-cutoff momentum in the driven vector solution

At the local fluid rest point compute Kᵗₓ from the EF unit normal.
There are two physically distinct sources in Γʳₜₓ: ∂ₜgᵣₓ=−A and
∂ₓgₜₜ=p/r−nν/(2r²). The boost correction rA in the metric cancels the
first at the boundary. The remaining finite-cutoff momentum is not
declared zero but shown to decay.
-/
noncomputable section
set_option maxHeartbeats 425000
open Real Matrix Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Driven.Momentum
open Physical AdS4CFT3.Graviton

def slope (r n p ν:ℝ):ℝ:=p/r-n*ν/(2*r^2)
def eff (U r H e:ℝ):ℝ:=U+e^2*H^2/r^2
def rawJet (r P n p ν A H K e:ℝ) (a i j:I):ℝ:=
  if a=0 then
    if i=1 ∧ j=1 then -P else if Bulk.tx i j then e*K else
    if (i=2 ∧ j=2) ∨ (i=3 ∧ j=3) then 2*r else 0
  else if a=1 then
    if (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) then -e*A else
    if Bulk.tx i j then e*H else 0
  else if a=2 ∧ i=1 ∧ j=1 then e*slope r n p ν else 0

/-- Hvel=(U−r²)A is the time slope of the ideal velocity contribution.
It cancels inside Γʳₜₓ but is retained in the true input jet. -/
def gamma (r U P n p ν A H K e:ℝ) (i j:I):ℝ:=
  let D:=rawJet r P n p ν A ((U-r^2)*A) K e
  (∑l,Flux.up r U H e 0 l*(D i l j+D j l i-D l i j))/2

theorem gaussian_projection (r U P n p ν A H K e:ℝ):
    gamma r U P n p ν A H K e 1 2=e*(-eff U r H e*(A+K)+slope r n p ν)/2 ∧
    gamma r U P n p ν A H K e 2 2= -r*eff U r H e := by
  constructor <;>norm_num [gamma,rawJet,Flux.up,eff,Bulk.tx,Fin.sum_univ_four] <;>ring

def intrinsic (r U H e:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  !![-U,e*H,0;e*H,r^2,0;0,0,r^2]
def intrinsicInv (r U H e:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  let R:=eff U r H e
  !![-1/R,e*H/(r^2*R),0;e*H/(r^2*R),U/(r^2*R),0;0,0,1/r^2]

theorem eff_pos {U r:ℝ} (up:0<U) (rp:0<r) (H e:ℝ):0<eff U r H e:=by
  unfold eff;positivity

theorem actual_induced_inverse {r U:ℝ} (rp:0<r) (up:0<U) (H e:ℝ):
    intrinsicInv r U H e*intrinsic r U H e=1:=by
  have d:=(eff_pos up rp H e).ne'
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [intrinsicInv,intrinsic,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_three] <;>
    field_simp [rp.ne',d] <;>unfold eff <;>field_simp [rp.ne'] <;>ring

def mixedK (r U P n p ν A H K e:ℝ):ℝ:=
  intrinsicInv r U H e 0 0*(-gamma r U P n p ν A H K e 1 2/Real.sqrt (eff U r H e))+
  intrinsicInv r U H e 0 1*(-gamma r U P n p ν A H K e 2 2/Real.sqrt (eff U r H e))

def weight (r U n p ν A H K e:ℝ):ℝ:=
  let D:=eff U r H e
  (-(A+K)+slope r n p ν/D+2*H/r)/(2*Real.sqrt D)

theorem finite_momentum {U r:ℝ} (up:0<U) (rp:0<r) (P n p ν A H K e:ℝ):
    mixedK r U P n p ν A H K e=e*weight r U n p ν A H K e := by
  have d:=eff_pos up rp H e;have s:=Real.sqrt_pos_of_pos d
  unfold mixedK weight;rw [(gaussian_projection ..).1,(gaussian_projection ..).2]
  norm_num [intrinsicInv];field_simp [rp.ne',d.ne',s.ne'] <;>ring

theorem true_normal_variation {r U:ℝ} (rp:0<r) (up:0<U) (P n p ν A H K:ℝ):
    HasDerivAt (mixedK r U P n p ν A H K)
      ((-(A+K)+slope r n p ν/U+2*H/r)/(2*Real.sqrt U)) 0:=by
  have d:DifferentiableAt ℝ (eff U r H) 0:=by unfold eff;fun_prop
  have dn:eff U r H 0≠0:=(eff_pos up rp H 0).ne'
  have sn:Real.sqrt (eff U r H 0)≠0:=(Real.sqrt_pos_of_pos (eff_pos up rp H 0)).ne'
  have k:DifferentiableAt ℝ (weight r U n p ν A H K) 0:=by unfold weight;fun_prop (disch:=first |assumption |positivity)
  have x:HasDerivAt (fun e:ℝ=>e*weight r U n p ν A H K e) (weight r U n p ν A H K 0) 0:=by
    apply ((hasDerivAt_id' (0:ℝ)).fun_mul k.hasDerivAt).congr_deriv;ring
  have e:mixedK r U P n p ν A H K=ᶠ[𝓝 0](fun a=>a*weight r U n p ν A H K a):=by
    filter_upwards with a;exact finite_momentum up rp P n p ν A H K a
  apply (x.congr_of_eventuallyEq e).congr_deriv;simp [weight,eff]

end AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Driven.Momentum
