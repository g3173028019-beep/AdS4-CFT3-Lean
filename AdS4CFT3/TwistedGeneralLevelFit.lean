import AdS4CFT3.TwistedGeneralLevelMicro
import AdS4CFT3.TwistedVacuumAngleFit
/-! Exact finite strong control of the general-level angular fit. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real Set
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
def levelFitError {N:ℕ}(K:ℕ)(R:ℝ)(w:Point N)(p:Fin N→ℝ):ℝ:=(∑i,if |levelRadialX K w i|≤R then (p i-apart w i)^2 else 0)/(N:ℝ)
theorem level_fit_bound {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(hN:0<N){p:Fin N→ℝ}(hp:allowed p){R σ η:ℝ}(rr:R<Λ)(sp:0<σ)(ep:0<η)(eb:η≤Real.pi/2)
    (interior:∀i,|levelRadialX K w i|≤R→|p i|≤Real.pi/4-η/2):
    levelFitError K R w p≤poorCellCost*σ+sqrt (K:ℝ)*(levelValue K w-levelTestValue K w p)/((localCurv η/8)*σ):=by
  let u:=Real.sqrt (N:ℝ);let kap:=localCurv η/8;let B:=(Real.pi/2)^2;let q:=levelMicroTag K R w
  let r:=rpart w;let a:=apart w;let d:=fun i=>p i-a i
  let G:=levelValue K w-levelTestValue K w p
  let D:=∑i,if |levelRadialX K w i|≤R then d i^2 else 0
  let F:=fun k:Fin (microCount N)=>∑i∈binFiber q (some k),∑j∈binFiber q (some k),(d i+d j)^2
  have gp:0<kap:=div_pos (localCurv_pos ep eb) (by norm_num)
  have np:0<(N:ℝ):=by exact_mod_cast hN
  have up:0<u:=by dsimp [u];positivity
  have u1:1≤u:=Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have u2:u^2=(N:ℝ):=Real.sq_sqrt np.le
  have b(k:Fin (microCount N))(i:Fin N)(hi:i∈binFiber q (some k))(j:Fin N)(hj:j∈binFiber q (some k)):
      |p i+p j|≤Real.pi/2-η:=by linarith [abs_add_le (p i) (p j),interior i (level_micro_cell hi).1,interior j (level_micro_cell hj).1]
  have zz:=level_budget_bins kp S hp q ep (fun k i hi j hj=>level_micro_physical_dist kp hN hi hj) b
  have gg:sqrt (K:ℝ)*G*((N:ℝ)*u)=levelYang K r a-levelYang K r p:=by
    unfold G levelValue levelTestValue levelWidth
    have kr:0<(K:ℝ):=by exact_mod_cast kp
    have sk:0<sqrt (K:ℝ):=sqrt_pos.mpr kr
    change _ = levelYang K r a-levelYang K r p
    field_simp [np.ne',up.ne',kr.ne',sk.ne']
    rw [Real.sq_sqrt kr.le];dsimp [u,r,a];ring
  change kap*(∑k,F k)≤2*(levelYang K r a-levelYang K r p) at zz
  have v: (∑k,F k)/2≤sqrt (K:ℝ)*G*((N:ℝ)*u)/kap:=by apply (le_div_iff₀ gp).mpr;rw [gg];linarith
  have db(i:Fin N):d i^2≤B:=by
    have x:=hp i;have y:=angles S i
    have h:|d i|≤Real.pi/2:=by unfold d a;apply abs_le.mpr;constructor <;>linarith [x.1,x.2,y.1,y.2]
    exact sq_le_sq.mpr (h.trans (le_abs_self _))
  have o:=sum_le_sum (s:=univ) (fun (k:Fin (microCount N)) _=>occupancy_square (binFiber q (some k)) d (z:=σ*u) (mul_nonneg sp.le up.le) (K:=B) (sq_nonneg _) (fun i _=>db i))
  simp only [←mul_sum,sum_add_distrib,←sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at o
  rw [show (σ*u)^2*((microCount N:ℝ)*B)=(microCount N:ℝ)*((σ*u)^2*B) by ring] at o
  change σ*u*(∑k:Fin (microCount N),∑i∈binFiber q (some k),d i^2)≤(microCount N:ℝ)*((σ*u)^2*B)+(∑k,F k)/2 at o
  rw [level_micro_sum rr] at o
  have raw:σ*u*D≤(microCount N:ℝ)*((σ*u)^2*B)+sqrt (K:ℝ)*G*((N:ℝ)*u)/kap:=o.trans (add_le_add le_rfl v)
  have ms:(microCount N:ℝ)≤(2*Λ+2)*u:=by have h:=(micro_bounds N).2;change _≤2*Λ*u+2 at h;linarith
  have cap:=mul_le_mul_of_nonneg_right ms (mul_nonneg (sq_nonneg (σ*u)) (sq_nonneg (Real.pi/2)))
  change D/(N:ℝ)≤poorCellCost*σ+sqrt (K:ℝ)*G/(kap*σ)
  apply (div_le_iff₀ np).mpr;apply (mul_le_mul_iff_right₀ (mul_pos sp up)).mp
  apply raw.trans;apply (add_le_add cap le_rfl).trans_eq
  unfold poorCellCost;rw [←u2];field_simp [gp.ne',sp.ne'] <;>ring

#print axioms level_fit_bound
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
