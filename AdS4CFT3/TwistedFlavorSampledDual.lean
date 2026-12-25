import AdS4CFT3.TwistedFlavorMacroMesh
import AdS4CFT3.TwistedVacuumDual
/-! # Finite dual lower bound with arbitrary bins and arbitrary point cloud
Choose the physical saddle voltage in the exterior and a tag voltage
in each bin. The continuum chemical potential pays the full exterior
mass, and positive interaction is only needed within the bins. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Real Finset Set Filter AlgebraicBethe.Chamber.Homotopy
def frozen {N M:ℕ}(D:Charges)(k:ℝ)(x:Fin N→ℝ)(q:Fin N→Option (Fin M))(c:Fin M→ℝ)(i:Fin N):ℝ:=
  match q i with | some j=>phaseLevel D k (c j) | none=>phaseLevel D k (x i)
theorem frozen_in {N M:ℕ}(D:Charges)(k:ℝ)(x:Fin N→ℝ)(q:Fin N→Option (Fin M))(c:Fin M→ℝ){i:Fin N}{j:Fin M}(h:i∈binFiber q (some j)):
    frozen D k x q c i=phaseLevel D k (c j):=by simp only [frozen,(mem_filter.mp h).2]
theorem frozen_volt {N M:ℕ}{D:Charges}(H:D.positive){k:ℝ}(hk:0<k)(x:Fin N→ℝ)(q:Fin N→Option (Fin M))(c:Fin M→ℝ)(i:Fin N):volt D (frozen D k x q c i):=by
  unfold frozen;split <;>exact (level_point H hk _).angle
private theorem loss_cell {D:Charges}(H:D.positive)(ho:D.ordered){k δ e h ν:ℝ}(hk:0<k)(dp:0<δ)(de:δ≤e)(hp:0≤h)(nu:ν∈Set.Icc 0 1)(c:ℝ):
    -e*bg D k c-h/δ≤ν*(k*c*phaseLevel D k c-μk D k)+ν^2/e*(P D (phaseLevel D k c)-h):=by
  have ep:0<e:=dp.trans_le de
  have q:ν^2/e≤1/δ:=by
    apply (div_le_div_of_nonneg_right (show ν^2≤1 by nlinarith [mul_nonneg nu.1 (sub_nonneg.mpr nu.2)]) ep.le).trans
    exact one_div_le_one_div_of_le dp de
  have A:=cell_dual H ho hk ep nu.1 c
  have B:=mul_le_mul_of_nonneg_right q hp
  linear_combination A+B
theorem sampled_linear {N M:ℕ}{D:Charges}(H:D.positive){k δ:ℝ}(hk:0<k)(hn:0<N)(dp:0<δ)
    (x:Fin N→ℝ)(q:Fin N→Option (Fin M))(c:Fin M→ℝ)
    (near:∀j,∀i∈binFiber q (some j),|c j-x i|≤δ)(out:∀i∈binFiber q none,rhoLevel D k (x i)=0):
    (∑j,binMass q j*(k*c j*phaseLevel D k (c j)-μk D k))≤
      k*(∑i,x i*frozen D k x q c i)/(N:ℝ)+k*δ*max D.c D.a-μk D k:=by
  let B:=frozen D k x q c;let μ:=μk D k;let loss:=k*δ*max D.c D.a
  let cs:=k*(∑i,x i*B i)/(N:ℝ)
  let row:=fun i=>k*(x i*B i)+loss-μ
  let lin:=fun j=>k*c j*phaseLevel D k (c j)-μ
  have n:0<(N:ℝ):=by exact_mod_cast hn
  have lpos:0≤loss:=mul_nonneg (mul_nonneg hk.le dp.le) (H.1.le.trans (le_max_right D.c D.a))
  have L(j:Fin M)(i:Fin N)(hi:i∈binFiber q (some j)):lin j≤row i:=by
    let v:=phaseLevel D k (c j)
    have bound:(c j-x i)*v≤δ*max D.c D.a:=by
      apply (le_abs_self _).trans;rw [abs_mul]
      exact mul_le_mul (near j i hi) (voltage_abs (level_point H hk (c j)).angle) (abs_nonneg _) dp.le
    dsimp [lin,row,B,loss];rw [frozen_in D k x q c hi];dsimp [v] at bound
    nlinarith only [mul_le_mul_of_nonneg_left bound hk.le]
  have O(i:Fin N)(hi:i∈binFiber q none):0≤row i:=by
    have eq:q i=none:=(mem_filter.mp hi).2
    have s:μ≤k*x i*phaseLevel D k (x i):=by
      have e:μ≤slope D (k*x i) (rhoLevel D k (x i)) (phaseLevel D k (x i)):=(level_point H hk (x i)).price
      simpa only [out i hi,slope,mul_zero,add_zero] using e
    dsimp [row,B,frozen];rw [eq];dsimp;linarith only [s,lpos]
  have before:(∑j:Fin M,((binFiber q (some j)).card:ℝ)*lin j)≤∑i,row i:=by
    have one(j:Fin M):((binFiber q (some j)).card:ℝ)*lin j≤∑i∈binFiber q (some j),row i:=by
      simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s:=binFiber q (some j)) (fun i hi=>L j i hi))
    rw [←split_bins q row];exact (sum_le_sum (s:=univ) (fun j _=>one j)).trans (le_add_of_nonneg_left (sum_nonneg fun i hi=>O i hi))
  have rowEq:(∑i,row i)/(N:ℝ)=cs+loss-μ:=by
    simp only [row,cs,sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [n.ne'] <;>ring
  have lEq:(∑j:Fin M,((binFiber q (some j)).card:ℝ)*lin j)/(N:ℝ)=∑j,binMass q j*lin j:=by
    rw [sum_div];apply sum_congr rfl;intro j _;unfold binMass;ring
  have linBound:=div_le_div_of_nonneg_right before n.le;rw [rowEq,lEq] at linBound
  exact linBound
theorem sampled_lower {N M:ℕ}{D:Charges}(H:D.positive)(ho:D.ordered){k δ e h:ℝ}(hk:0<k)(hn:0<N)(dp:0<δ)(de:δ≤e)(hp:0≤h)
    (x:Fin N→ℝ)(q:Fin N→Option (Fin M))(c:Fin M→ℝ)
    (near:∀j,∀i∈binFiber q (some j),|c j-x i|≤δ)(out:∀i∈binFiber q none,rhoLevel D k (x i)=0)
    (tags:(∑j,δ*bg D k (c j))≤μk D k/3):
    μk D k-k*δ*max D.c D.a-(e/δ)*(μk D k/3)-(M:ℝ)*(h/δ)≤
    k*(∑i,x i*frozen D k x q c i)/(N:ℝ)+(∑j,binMass q j^2/e*(P D (phaseLevel D k (c j))-h)):=by
  let B:=frozen D k x q c;let μ:=μk D k;let loss:=k*δ*max D.c D.a
  let cs:=k*(∑i,x i*B i)/(N:ℝ)
  let row:=fun i=>k*(x i*B i)+loss-μ
  let lin:=fun j=>k*c j*phaseLevel D k (c j)-μ
  let Q:=fun j=>binMass q j^2/e*(P D (phaseLevel D k (c j))-h)
  have linBound:=sampled_linear H hk hn dp x q c near out
  change (∑j,binMass q j*lin j)≤cs+loss-μ at linBound
  have cells:=sum_le_sum (s:=univ) (fun (j:Fin M) _=>loss_cell H ho hk dp de hp (bin_mass_unit hn q j) (c j))
  change (∑j:Fin M,(-e*bg D k (c j)-h/δ))≤∑j:Fin M,(binMass q j*lin j+Q j) at cells
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at cells
  rw [←mul_sum] at tags
  have et:e*(∑j,bg D k (c j))≤e/δ*(μ/3):=by
    calc
      _=e/δ*(δ*(∑j,bg D k (c j))):=by field_simp
      _≤_:=mul_le_mul_of_nonneg_left tags (div_nonneg (dp.le.trans de) dp.le)
  change μ-loss-e/δ*(μ/3)-(M:ℝ)*(h/δ)≤cs+∑j,Q j
  linarith only [cells,linBound,et]
#print axioms sampled_lower
end AdS4CFT3.Twisted.FlavorCertificate
