import AdS4CFT3.TwistedFlavorPotentialLimit
/-! # Quantitative radial localization cost of the actual flavor vacuum
Keeping the quadratic term in the density dual, rather than discarding
it in the value proof, controls the true cell occupancies. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Real Finset Set Filter AlgebraicBethe.Chamber.Homotopy
def defect (D:Charges)(k e c ν:ℝ):ℝ:=P D (phaseLevel D k c)/e*(ν-e*rhoLevel D k c)^2
theorem defect_nn {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k){e:ℝ}(en:0≤e)(c ν:ℝ):0≤defect D k e c ν:=
  mul_nonneg (div_nonneg (P_nonneg H ho (level_point H hk c).angle) en) (sq_nonneg _)
theorem dual_gap {D:Charges}(H:D.positive)(ho:D.ordered){k δ e h ν:ℝ}(hk:0<k)(dp:0<δ)(de:δ≤e)(hp:0≤h)(nu:ν∈Set.Icc 0 1)(c:ℝ):
    defect D k e c ν-e*bg D k c-h/δ≤ν*(k*c*phaseLevel D k c-μk D k)+ν^2/e*(P D (phaseLevel D k c)-h):=by
  let v:=phaseLevel D k c;let r:=rhoLevel D k c
  have ep:0<e:=dp.trans_le de
  have A:μk D k≤k*c*v+2*P D v*r:=(level_point H hk c).price
  have z:ν^2/e≤1/δ:=(div_le_div_of_nonneg_right (show ν^2≤1 by nlinarith [mul_nonneg nu.1 (sub_nonneg.mpr nu.2)]) ep.le).trans (one_div_le_one_div_of_le dp de)
  have id:defect D k e c ν-e*bg D k c=ν^2/e*P D v-2*P D v*ν*r:=by
    change P D v/e*(ν-e*r)^2-e*(P D v*r^2)=_;field_simp [ep.ne'] <;>ring
  rw [id];change _≤ν*(k*c*v-μk D k)+ν^2/e*(P D v-h)
  linear_combination (mul_le_mul_of_nonneg_right A nu.1)+(mul_le_mul_of_nonneg_right z hp)
theorem defect_shift {D:Charges}(H:D.positive)(ho:D.ordered){k δ t ν:ℝ}(hk:0<k)(dp:0<δ)(tp:0≤t)(nu:ν∈Set.Icc 0 1)(c:ℝ):
    defect D k δ c ν≤defect D k (δ+t) c ν+t/δ^2*pcap D:=by
  let e:=δ+t;let r:=rhoLevel D k c;let v:=phaseLevel D k c
  have ep:0<e:=dp.trans_le (le_add_of_nonneg_right tp);have hv:volt D v:=(level_point H hk c).angle
  have cn:0≤P D v:=P_nonneg H ho hv
  have sq:ν^2≤1:=by nlinarith [mul_nonneg nu.1 (sub_nonneg.mpr nu.2)]
  have delta:ν^2/δ-ν^2/e≤t/δ^2:=by
    rw [show ν^2/δ-ν^2/e=ν^2*t/(δ*e) by dsimp [e];field_simp [dp.ne',ep.ne'] <;>ring]
    apply (div_le_div_of_nonneg_right (show ν^2*t≤t by simpa using mul_le_mul_of_nonneg_right sq tp) (mul_nonneg dp.le ep.le)).trans
    exact div_le_div_of_nonneg_left tp (sq_pos_of_pos dp) (by dsimp [e];nlinarith [mul_nonneg dp.le tp])
  have id:defect D k δ c ν-defect D k e c ν=P D v*((ν^2/δ-ν^2/e)-t*r^2):=by
    unfold defect;change P D v/δ*(ν-δ*r)^2-P D v/e*(ν-e*r)^2=_
    field_simp [dp.ne',ep.ne'];dsimp [e];ring
  have z:0≤t*r^2:=mul_nonneg tp (sq_nonneg _)
  have l: P D v*((ν^2/δ-ν^2/e)-t*r^2)≤pcap D*(t/δ^2):=
    (mul_le_mul_of_nonneg_left (show (ν^2/δ-ν^2/e)-t*r^2≤t/δ^2 by linarith) cn).trans (mul_le_mul_of_nonneg_right (P_le_cap H hv) (div_nonneg tp (sq_nonneg _)))
  change _≤defect D k e c ν+_;linarith only [id,l]
theorem sampled_defect {N M:ℕ}{D:Charges}(H:D.positive)(ho:D.ordered){k δ e h:ℝ}(hk:0<k)(hn:0<N)(dp:0<δ)(de:δ≤e)(hp:0≤h)
    (x:Fin N→ℝ)(q:Fin N→Option (Fin M))(c:Fin M→ℝ)
    (near:∀j,∀i∈binFiber q (some j),|c j-x i|≤δ)(out:∀i∈binFiber q none,rhoLevel D k (x i)=0)
    (tags:(∑j,δ*bg D k (c j))≤μk D k/3):
    μk D k-k*δ*max D.c D.a-(e/δ)*(μk D k/3)-(M:ℝ)*(h/δ)+(∑j,defect D k e (c j) (binMass q j))≤
    k*(∑i,x i*frozen D k x q c i)/(N:ℝ)+(∑j,binMass q j^2/e*(P D (phaseLevel D k (c j))-h)):=by
  let B:=frozen D k x q c;let μ:=μk D k;let loss:=k*δ*max D.c D.a;let cs:=k*(∑i,x i*B i)/(N:ℝ)
  let lin:=fun j=>k*c j*phaseLevel D k (c j)-μ
  let Q:=fun j=>binMass q j^2/e*(P D (phaseLevel D k (c j))-h)
  have A:=sampled_linear H hk hn dp x q c near out;change (∑j,binMass q j*lin j)≤cs+loss-μ at A
  have G:=sum_le_sum (s:=univ) (fun j _=>dual_gap H ho hk dp de hp (bin_mass_unit hn q j) (c j))
  change (∑j:Fin M,(defect D k e (c j) (binMass q j)-e*bg D k (c j)-h/δ))≤∑j:Fin M,(binMass q j*lin j+Q j) at G
  rw [←mul_sum] at tags
  have et:e*(∑j,bg D k (c j))≤e/δ*(μ/3):=by
    calc
      _=e/δ*(δ*(∑j,bg D k (c j))):=by field_simp
      _≤_:=mul_le_mul_of_nonneg_left tags (div_nonneg (dp.le.trans de) dp.le)
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at G
  change μ-loss-e/δ*(μ/3)-(M:ℝ)*(h/δ)+(∑j,defect D k e (c j) (binMass q j))≤cs+∑j,Q j
  linarith only [A,G,et]
#print axioms sampled_defect
end AdS4CFT3.Twisted.FlavorCertificate
