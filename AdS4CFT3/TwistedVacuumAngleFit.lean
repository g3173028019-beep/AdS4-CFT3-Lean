import AdS4CFT3.TwistedVacuumMicroCells
import AdS4CFT3.TwistedVacuumSamplingGap
/-! # Finite-rank strong control of solved angular profiles in the bulk
An explicit angular tolerance is paid only on comparison points in the
interior; real roots need not have any uniform angular or radial spacing. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real Set
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
def fitError {N:ℕ}(R:ℝ)(w:Point N)(p:Fin N→ℝ):ℝ:=(∑i,if |radialX w i|≤R then (p i-apart w i)^2 else 0)/(N:ℝ)
def poorCellCost:ℝ:=(Real.pi/2)^2*(2*Λ+2)
theorem poorCellCost_pos:0<poorCellCost:=by unfold poorCellCost;positivity [L_pos]
theorem fit_bound {N:ℕ}{w:Point N}(S:State 1 w)(hN:0<N){p:Fin N→ℝ}(hp:allowed p){R σ η:ℝ}(rr:R<Λ)(sp:0<σ)(ep:0<η)(eb:η≤Real.pi/2)
    (interior:∀i,|radialX w i|≤R→|p i|≤Real.pi/4-η/2):
    fitError R w p≤poorCellCost*σ+(vacValue w-testValue w p)/((localCurv η/8)*σ):=by
  let u:=Real.sqrt (N:ℝ);let kap:=localCurv η/8;let K:=(Real.pi/2)^2;let q:=microTag R w
  let r:=rpart w;let a:=apart w;let d:=fun i=>p i-a i
  let G:=vacValue w-testValue w p
  let D:=∑i,if |radialX w i|≤R then d i^2 else 0
  let F:=fun k:Fin (microCount N)=>∑i∈binFiber q (some k),∑j∈binFiber q (some k),(d i+d j)^2
  have gp:0<kap:=div_pos (localCurv_pos ep eb) (by norm_num)
  have np:0<(N:ℝ):=by exact_mod_cast hN
  have up:0<u:=by dsimp [u];positivity
  have u1:1≤u:=Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have u2:u^2=(N:ℝ):=Real.sq_sqrt np.le
  have b(k:Fin (microCount N))(i:Fin N)(hi:i∈binFiber q (some k))(j:Fin N)(hj:j∈binFiber q (some k)):
      |p i+p j|≤Real.pi/2-η:=by linarith [abs_add_le (p i) (p j),interior i (micro_cell hi).1,interior j (micro_cell hj).1]
  have zz:=budget_bins S hp q ep (fun k i hi j hj=>micro_physical_dist hN hi hj) b
  have gg:G*((N:ℝ)*u)=yangYang r a-yangYang r p:=by
    unfold G vacValue testValue;change (_/((N:ℝ)*u)-_/((N:ℝ)*u))*_=_
    field_simp [np.ne',up.ne'] <;> rfl
  change kap*(∑k,F k)≤2*(yangYang r a-yangYang r p) at zz
  have v: (∑k,F k)/2≤G*((N:ℝ)*u)/kap:=by apply (le_div_iff₀ gp).mpr;rw [gg];linarith
  have db(i:Fin N):d i^2≤K:=by
    have x:=hp i;have y:=angles S i
    have h:|d i|≤Real.pi/2:=by unfold d a;apply abs_le.mpr;constructor <;>linarith [x.1,x.2,y.1,y.2]
    exact sq_le_sq.mpr (h.trans (le_abs_self _))
  have o:=sum_le_sum (s:=univ) (fun (k:Fin (microCount N)) _=>occupancy_square (binFiber q (some k)) d (z:=σ*u) (mul_nonneg sp.le up.le) (K:=K) (sq_nonneg _) (fun i _=>db i))
  simp only [←mul_sum,sum_add_distrib,←sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at o
  rw [show (σ*u)^2*((microCount N:ℝ)*K)=(microCount N:ℝ)*((σ*u)^2*K) by ring] at o
  change σ*u*(∑k:Fin (microCount N),∑i∈binFiber q (some k),d i^2)≤(microCount N:ℝ)*((σ*u)^2*K)+(∑k,F k)/2 at o
  rw [micro_sum rr] at o
  have raw:σ*u*D≤(microCount N:ℝ)*((σ*u)^2*K)+G*((N:ℝ)*u)/kap:=o.trans (add_le_add le_rfl v)
  have ms:(microCount N:ℝ)≤(2*Λ+2)*u:=by have h:=(micro_bounds N).2;change _≤2*Λ*u+2 at h;linarith
  have cap:=mul_le_mul_of_nonneg_right ms (mul_nonneg (sq_nonneg (σ*u)) (sq_nonneg (Real.pi/2)))
  change D/(N:ℝ)≤poorCellCost*σ+G/(kap*σ)
  apply (div_le_iff₀ np).mpr;apply (mul_le_mul_iff_right₀ (mul_pos sp up)).mp
  apply raw.trans;apply (add_le_add cap le_rfl).trans_eq
  unfold poorCellCost;rw [←u2];field_simp [gp.ne',sp.ne'] <;>ring
#print axioms fit_bound
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

