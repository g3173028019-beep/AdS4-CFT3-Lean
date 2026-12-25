import AdS4CFT3.TwistedGeneralLevelMarkedControl
import AdS4CFT3.TwistedVacuumMarkedCost
/-! Exact finite cost of deleting arbitrary marked angles at general fixed level. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
def levelClearedCS {N M:ℕ}(K:ℕ)(w:Point N)(U:Finset (Fin N))(q:Fin N→Option (Fin M))(c:Fin M→ℝ):ℝ:=(∑i,levelRadialX K w i*clearedAngle U (binAngle q c (levelRadialX K w)) i)/(N:ℝ)
def levelMarkProbe {N:ℕ}(K:ℕ)(U:Finset (Fin N))(w:Point N)(R:ℝ):ℝ:=(∑i,∑j,markTerm U (rpart w) R i j)/((N:ℝ)*(K:ℝ)*levelWidth K N)
theorem level_cleared_cs_cost {N M:ℕ}(K:ℕ)(w:Point N)(U:Finset (Fin N))(q:Fin N→Option (Fin M))(c:Fin M→ℝ):
    levelBinCS K w q c-levelClearedCS K w U q c≤(Real.pi/4*Λ)*markMass U+levelExteriorLoss K w:=by
  let x:=levelRadialX K w;let B:=binAngle q c x
  have b(i:Fin N):|B i|≤Real.pi/4:=binAngle_bound .. 
  have pt(i:Fin N):x i*B i-x i*clearedAngle U B i≤(Real.pi/4*Λ)*(if i∈U then (1:ℝ) else 0)+penalty (x i):=by
    by_cases h:i∈U
    · simp only [clearedAngle,if_pos h,mul_zero,sub_zero,mul_one];unfold penalty
      calc
        _≤|x i*B i|:=le_abs_self _
        _≤|x i| *(Real.pi/4):=by rw [abs_mul];exact mul_le_mul_of_nonneg_left (b i) (abs_nonneg _)
        _≤_:=by
          have z:|x i|≤Λ+max (|x i|-Λ) 0:=by linarith [le_max_left (|x i|-Λ) 0]
          nlinarith only [mul_le_mul_of_nonneg_left z (show 0≤Real.pi/4 by positivity)]
    · simp [clearedAngle,h,penalty_nonneg]
  have H:=sum_le_sum (s:=univ) (fun i _=>pt i)
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_boole,filter_mem_eq_inter,univ_inter] at H
  have v:=div_le_div_of_nonneg_right H (Nat.cast_nonneg (α:=ℝ) N)
  unfold levelBinCS levelClearedCS markMass levelExteriorLoss
  change (∑i,x i*B i)/(N:ℝ)-(∑i,x i*clearedAngle U B i)/(N:ℝ)≤(Real.pi/4*Λ)*((U.card:ℝ)/(N:ℝ))+(∑i,penalty (x i))/(N:ℝ)
  rw [←sub_div,←mul_div_assoc,←add_div];exact v
theorem level_erased_interaction {N M:ℕ}(K:ℕ)(np:0<N)(U:Finset (Fin N))(q:Fin N→Option (Fin M))(c:Fin M→ℝ){δ T:ℝ}(dp:0<δ)(tp:0≤T):
    levelBinInteraction K q c δ T-levelBinInteraction K (eraseTags U q) c δ T≤massCap*((M:ℝ)*2/δ)*markMass U:=by
  let d:=eraseTags U q;let D:=δ+T/levelWidth K N
  have dD:δ≤D:=le_add_of_nonneg_right (div_nonneg tp (by unfold levelWidth;positivity))
  have Dp:=dp.trans_le dD
  have tail:0≤tailErr T:=by unfold tailErr;positivity [maj_pos]
  have mm(k:Fin M):m (2*b (c k))-tailErr T/2≤massCap:=by unfold massCap m;nlinarith only [mul_nonneg Real.pi_pos.le (sq_nonneg (2*b (c k))),tail]
  have sub(k:Fin M):binMass d k≤binMass q k:=by
    unfold d binMass;rw [erased_cell];exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (Finset.sdiff_subset (s:=binFiber q (some k)) (t:=U))) (Nat.cast_nonneg ..)
  have el(k:Fin M):binMass q k^2/D*(m (2*b (c k))-tailErr T/2)-binMass d k^2/D*(m (2*b (c k))-tailErr T/2)≤massCap*(binMass q k^2/D-binMass d k^2/D):=by
    have b:=bin_mass_unit np d k;have a:=bin_mass_unit np q k
    have z:0≤binMass q k^2/D-binMass d k^2/D:=sub_nonneg.mpr (div_le_div_of_nonneg_right ((sq_le_sq₀ b.1 a.1).mpr (sub k)) Dp.le)
    rw [←sub_mul,mul_comm massCap];exact mul_le_mul_of_nonneg_left (mm k) z
  have E:=sum_le_sum (s:=univ) (fun k _=>el k)
  simp only [sum_sub_distrib,←mul_sum] at E
  have v:=erased_square np U q (fun _=>1) (fun _=>⟨zero_le_one,le_rfl⟩) Dp
  simp only [squareSample,one_mul] at v
  have hv:=E.trans (mul_le_mul_of_nonneg_left v massCap_pos.le)
  have x:(M:ℝ)*2/D≤(M:ℝ)*2/δ:=div_le_div_of_nonneg_left (by positivity) dp dD
  change _≤massCap*((M:ℝ)*2/δ)*markMass U
  change levelBinInteraction K q c δ T-levelBinInteraction K d c δ T≤massCap*(((M:ℝ)*2/D)*markMass U) at hv
  exact hv.trans (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left x massCap_pos.le) (by unfold markMass;positivity))
theorem level_normalized_marked_control {N M K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(np:0<N)(mp:0<M)(U:Finset (Fin N)){T R:ℝ}(tp:0<T)(rp:0<R):
    let q:=levelSampleTag K mp w;let δ:=binWidth M
    levelBinCS K w q binBase+levelBinInteraction K q binBase δ T+probeStiff R (Real.pi/4)/2*levelMarkProbe K U w R≤levelValue K w+markCost M*markMass U+levelExteriorLoss K w:=by
  let q:=levelSampleTag K mp w;let d:=eraseTags U q;let δ:=binWidth M;let u:=levelWidth K N;let B:=binAngle q binBase (levelRadialX K w)
  have dp:0<δ:=width_pos mp
  have nr:0<(N:ℝ):=by exact_mod_cast np
  have kr:0<(K:ℝ):=by exact_mod_cast kp
  have up:0<u:=by dsimp [u,levelWidth];positivity
  have u2:u^2*(K:ℝ)=(N:ℝ):=by dsimp [u,levelWidth];rw [div_pow,Real.sq_sqrt nr.le,Real.sq_sqrt kr.le];field_simp
  have dd:0<δ+T/u:=by positivity
  have wp:0<u*δ+T:=by positivity
  have cell(k)(i:Fin N)(hi:i∈binFiber q (some k)):rpart w i∈Set.Icc (u*binBase k) (u*binBase k+u*δ):=by
    have h:q i=some k:=by simpa [binFiber] using hi
    obtain ⟨lo,ha⟩:=chart_inside mp (x:=levelRadialX K w i) h
    change binBase k≤rpart w i/u at lo;change rpart w i/u≤binBase k+δ at ha
    constructor <;>linarith [(le_div_iff₀ up).mp lo,(div_le_iff₀ up).mp ha]
  have H:=level_closed_marked_control kp S U q (fun k=>u*binBase k) (fun k=>b (binBase k)) B (mul_nonneg up.le dp.le) tp rp (fun i=>binAngle_bound q binBase _ i) (fun k=>clipped_bound _) (fun k i h=>bin_angle_mem q binBase _ k h) cell
  let Z:=∑k:Fin M,cellRef (binFiber d (some k)) (u*δ) T*(2*m (2*b (binBase k))-tailErr T)
  have hz:Z/2/((N:ℝ)*(K:ℝ)*u)=levelBinInteraction K d binBase δ T:=by
    unfold Z levelBinInteraction;rw [div_div,Finset.sum_div];apply sum_congr rfl;intro k _
    change cellRef _ (u*δ) T*(2*m (2*b (binBase k))-tailErr T)/(2*((N:ℝ)*(K:ℝ)*u))=binMass d k^2/(δ+T/u)*(m (2*b (binBase k))-tailErr T/2)
    unfold cellRef binMass;rw [←u2];field_simp [up.ne',kr.ne',wp.ne',dd.ne'] <;>ring
  let A:=∑i,rpart w i*clearedAngle U B i
  have ha:(K:ℝ)*A/((N:ℝ)*(K:ℝ)*u)=levelClearedCS K w U q binBase:=by unfold A levelClearedCS;rw [Finset.mul_sum,Finset.sum_div,Finset.sum_div];apply sum_congr rfl;intro i _;change _=(rpart w i/u*clearedAngle U B i)/(N:ℝ);field_simp [kr.ne',up.ne',nr.ne']
  have e:=div_le_div_of_nonneg_right H (show 0≤(N:ℝ)*(K:ℝ)*u by positivity)
  change ((K:ℝ)*A+Z/2+probeStiff R (Real.pi/4)/2*(∑i,∑j,markTerm U (rpart w) R i j))/((N:ℝ)*(K:ℝ)*u)≤levelValue K w at e
  rw [add_div,add_div,ha,hz,mul_div_assoc] at e
  change levelClearedCS K w U q binBase+levelBinInteraction K d binBase δ T+probeStiff R (Real.pi/4)/2*levelMarkProbe K U w R≤_ at e
  have c:=level_cleared_cs_cost K w U q binBase
  have z:=level_erased_interaction K np U q binBase dp tp.le
  change levelBinCS K w q binBase+levelBinInteraction K q binBase δ T+probeStiff R (Real.pi/4)/2*levelMarkProbe K U w R≤levelValue K w+(Real.pi/4*Λ+massCap*((M:ℝ)*2/δ))*markMass U+levelExteriorLoss K w
  change levelBinInteraction K q binBase δ T-levelBinInteraction K d binBase δ T≤_ at z;linarith

#print axioms level_normalized_marked_control
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
