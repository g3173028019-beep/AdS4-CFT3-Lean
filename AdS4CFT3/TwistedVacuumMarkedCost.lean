import AdS4CFT3.TwistedVacuumMarkedControl
/-! # Cost of zeroing arbitrary angles at fixed macroscopic mesh
The retained unmarked Gram mass and Cartan–Chern–Simons term differ from
their original empirical counterparts by an explicit bound in terms of
the marked fraction and the already controlled radial tail, even when
all marked points are near a wall or outside the limiting interval. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
def clearedCS {N M:ℕ}(w:Point N)(U:Finset (Fin N))(q:Fin N→Option (Fin M))(c:Fin M→ℝ):ℝ:=(∑i,radialX w i*clearedAngle U (binAngle q c (radialX w)) i)/(N:ℝ)
def massCap:ℝ:=Real.pi^3/8
def markCost (M:ℕ):ℝ:=Real.pi/4*Λ+massCap*((M:ℝ)*2/binWidth M)
theorem massCap_pos:0<massCap:=by unfold massCap;positivity
theorem cleared_cs_cost {N M:ℕ}(w:Point N)(U:Finset (Fin N))(q:Fin N→Option (Fin M))(c:Fin M→ℝ):
    binCS w q c-clearedCS w U q c≤(Real.pi/4*Λ)*markMass U+exteriorLoss w:=by
  let x:=radialX w;let B:=binAngle q c x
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
  unfold binCS clearedCS markMass exteriorLoss
  change (∑i,x i*B i)/(N:ℝ)-(∑i,x i*clearedAngle U B i)/(N:ℝ)≤(Real.pi/4*Λ)*((U.card:ℝ)/(N:ℝ))+(∑i,penalty (x i))/(N:ℝ)
  rw [←sub_div,←mul_div_assoc,←add_div];exact v
theorem erased_interaction {N M:ℕ}(np:0<N)(U:Finset (Fin N))(q:Fin N→Option (Fin M))(c:Fin M→ℝ){δ T:ℝ}(dp:0<δ)(tp:0≤T):
    binInteraction q c δ T-binInteraction (eraseTags U q) c δ T≤massCap*((M:ℝ)*2/δ)*markMass U:=by
  let d:=eraseTags U q;let D:=δ+T/Real.sqrt N
  have dD:δ≤D:=le_add_of_nonneg_right (div_nonneg tp (Real.sqrt_nonneg _))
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
  change binInteraction q c δ T-binInteraction d c δ T≤massCap*(((M:ℝ)*2/D)*markMass U) at hv
  exact hv.trans (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left x massCap_pos.le) (by unfold markMass;positivity))
theorem normalized_marked_control {N M:ℕ}{w:Point N}(S:State 1 w)(np:0<N)(mp:0<M)(U:Finset (Fin N)){T R:ℝ}(tp:0<T)(rp:0<R):
    let q:=sampleTag mp w;let δ:=binWidth M
    binCS w q binBase+binInteraction q binBase δ T+probeStiff R (Real.pi/4)/2*markProbe U w R≤vacValue w+markCost M*markMass U+exteriorLoss w:=by
  let q:=sampleTag mp w;let d:=eraseTags U q;let δ:=binWidth M;let u:=Real.sqrt (N:ℝ);let B:=binAngle q binBase (radialX w)
  have dp:0<δ:=width_pos mp
  have nr:0<(N:ℝ):=by exact_mod_cast np
  have up:0<u:=Real.sqrt_pos.mpr nr
  have u2:u^2=(N:ℝ):=Real.sq_sqrt nr.le
  have dd:0<δ+T/u:=by positivity
  have wp:0<u*δ+T:=by positivity
  have cell(k)(i:Fin N)(hi:i∈binFiber q (some k)):rpart w i∈Set.Icc (u*binBase k) (u*binBase k+u*δ):=by
    have h:q i=some k:=by simpa [binFiber] using hi
    obtain ⟨lo,ha⟩:=chart_inside mp (x:=radialX w i) h
    change binBase k≤rpart w i/u at lo;change rpart w i/u≤binBase k+δ at ha
    constructor <;>linarith [(le_div_iff₀ up).mp lo,(div_le_iff₀ up).mp ha]
  have H:=closed_marked_control S U q (fun k=>u*binBase k) (fun k=>b (binBase k)) B (mul_nonneg up.le dp.le) tp rp (fun i=>binAngle_bound q binBase _ i) (fun k=>clipped_bound _) (fun k i h=>bin_angle_mem q binBase _ k h) cell
  let Z:=∑k:Fin M,cellRef (binFiber d (some k)) (u*δ) T*(2*m (2*b (binBase k))-tailErr T)
  have hz:Z/2/((N:ℝ)*u)=binInteraction d binBase δ T:=by
    unfold Z binInteraction;rw [div_div,Finset.sum_div];apply sum_congr rfl;intro k _
    change cellRef _ (u*δ) T*(2*m (2*b (binBase k))-tailErr T)/(2*((N:ℝ)*u))=binMass d k^2/(δ+T/u)*(m (2*b (binBase k))-tailErr T/2)
    unfold cellRef binMass;rw [←u2];field_simp [up.ne',wp.ne',dd.ne'] <;>ring
  let A:=∑i,rpart w i*clearedAngle U B i
  have ha:A/((N:ℝ)*u)=clearedCS w U q binBase:=by unfold A clearedCS;rw [Finset.sum_div,Finset.sum_div];apply sum_congr rfl;intro i _;change _=(rpart w i/u*clearedAngle U B i)/(N:ℝ);ring
  have e:=div_le_div_of_nonneg_right H (mul_nonneg nr.le up.le)
  change (A+Z/2+probeStiff R (Real.pi/4)/2*(∑i,∑j,markTerm U (rpart w) R i j))/((N:ℝ)*u)≤vacValue w at e
  rw [add_div,add_div,ha,hz,mul_div_assoc] at e
  change clearedCS w U q binBase+binInteraction d binBase δ T+probeStiff R (Real.pi/4)/2*markProbe U w R≤_ at e
  have c:=cleared_cs_cost w U q binBase
  have z:=erased_interaction np U q binBase dp tp.le
  change binCS w q binBase+binInteraction q binBase δ T+probeStiff R (Real.pi/4)/2*markProbe U w R≤vacValue w+(Real.pi/4*Λ+massCap*((M:ℝ)*2/δ))*markMass U+exteriorLoss w
  change binInteraction q binBase δ T-binInteraction d binBase δ T≤_ at z;linarith
#print axioms normalized_marked_control
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

