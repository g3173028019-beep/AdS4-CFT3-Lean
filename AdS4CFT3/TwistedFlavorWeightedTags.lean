import AdS4CFT3.TwistedFlavorActualOccupancy
import AdS4CFT3.TwistedFlavorDensityQuadrature
/-! # Transfer from the true mesh loss to radial observables
The cellwise Cauchy bound remains valid where the mass polynomial vanishes;
there is no division by that polynomial. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Real Finset Set MeasureTheory Filter AlgebraicBethe.Chamber.Homotopy
open scoped Topology
def empirical {N:ℕ}(x:Fin N→ℝ)(g:ℝ→ℝ):ℝ:=(∑i,g (x i))/(N:ℝ)
def average (D:Charges)(k:ℝ)(g:ℝ→ℝ):ℝ:=∫t,g t*rhoLevel D k t
def cellMod {M:ℕ}(D:Charges)(k:ℝ)(c:Fin M→ℝ)(g:ℝ→ℝ)(e:ℝ):Prop:=∀j,∀t∈cellI D k j,|g t-g (c j)|≤e
theorem cell_subset {M:ℕ}{D:Charges}{k:ℝ}(hm:0<M)(dp:0<step D k M)(j:Fin M):cellI D k j⊆Icc (start D k) (stop D k):=by
  intro x hx;let δ:=step D k M;have j0:0≤(j:ℝ):=by positivity
  have jm:(j:ℝ)+1≤(M:ℝ):=by exact_mod_cast j.isLt
  have L:=mul_nonneg j0 dp.le;have R:=mul_le_mul_of_nonneg_right jm dp.le
  have a:=hx.1;have b:=hx.2;change start D k+(j:ℝ)*step D k M≤x at a
  change x<start D k+(j:ℝ)*step D k M+step D k M at b
  constructor
  · linarith
  · rw [←step_end (D:=D) (k:=k) hm];linarith
theorem mod_fine {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k){g:ℝ→ℝ}(hg:Continuous g){e:ℝ}(ep:0<e):
    ∀ᶠ M:ℕ in atTop,∀C:Tags D k M,cellMod D k C.c g e:=by
  obtain ⟨d,hd,h⟩:=Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous (s:=Icc (start D k) (stop D k)) hg.continuousOn) e ep
  filter_upwards [eventually_gt_atTop (0:ℕ),(step_zero D k).eventually_lt_const hd] with M hm md
  have dp:=step_pos H ho hk hm
  intro C j t ht;have c:=C.mem j;have a:=cell_subset hm dp j ht;have b:=cell_subset hm dp j c
  have ed:|t-C.c j|≤step D k M:=by apply abs_le.mpr;constructor <;>linarith [ht.1,ht.2,c.1,c.2]
  simpa only [Real.dist_eq] using (h t a (C.c j) b (by simpa only [Real.dist_eq] using ed.trans_lt md)).le
theorem weighted_tag {M:ℕ}{D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k)(hm:0<M)(C:Tags D k M)(ν:Fin M→ℝ)(g:ℝ→ℝ)
    {A B:ℝ}(ap:0≤A)(bp:0≤B)(bd:∀t,|g t|≤B)(wg:∀t,(g t)^2≤A*P D (phaseLevel D k t)):
    |(∑j,g (C.c j)*ν j)-(∑j,g (C.c j)*weight D k j)|≤
      Real.sqrt ((stop D k-start D k)*A*∑j,defect D k (step D k M) (C.c j) (ν j))+
        B*step D k M*varCap D k:=by
  let δ:=step D k M;let r:=rhoLevel D k;let d:=fun j=>g (C.c j)*(ν j-δ*r (C.c j));let h:=fun j=>defect D k δ (C.c j) (ν j)
  have dp:0<δ:=step_pos H ho hk hm
  have pt(j:Fin M):(d j)^2≤(δ*A)*h j:=by
    change (g (C.c j)*(ν j-δ*r (C.c j)))^2≤δ*A*(P D (phaseLevel D k (C.c j))/δ*(ν j-δ*r (C.c j))^2)
    rw [mul_pow,show δ*A*(P D (phaseLevel D k (C.c j))/δ*(ν j-δ*r (C.c j))^2)=A*P D (phaseLevel D k (C.c j))*(ν j-δ*r (C.c j))^2 by field_simp [dp.ne']]
    exact mul_le_mul_of_nonneg_right (wg _) (sq_nonneg _)
  have sq:=sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f:=fun _:Fin M=>δ*A) (g:=h) (fun _ _=>mul_nonneg dp.le ap) (fun j _=>defect_nn H ho hk dp.le _ _) (fun j _=>pt j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sq
  have mul:(M:ℝ)*(δ*A)=(stop D k-start D k)*A:=by rw [←mul_assoc];congr 1;linarith only [step_end (D:=D) (k:=k) hm]
  rw [mul] at sq
  have sq':|∑j,d j|≤Real.sqrt ((stop D k-start D k)*A*∑j,h j):=by rw [←Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt sq
  let h':=fun j=>g (C.c j)*(δ*r (C.c j)-weight D k j)
  have z':|∑j,h' j|≤B*δ*varCap D k:=by
    apply (abs_sum_le_sum_abs _ _).trans
    have D1(j:Fin M):|h' j|≤B*|weight D k j-δ*r (C.c j)|:=by dsimp only [h'];rw [abs_mul,abs_sub_comm];exact mul_le_mul_of_nonneg_right (bd _) (abs_nonneg _)
    apply (sum_le_sum (s:=univ) (fun j _=>D1 j)).trans
    rw [←mul_sum,mul_assoc];exact mul_le_mul_of_nonneg_left (tag_L1 H ho hk hm C.c C.mem) bp
  have E:((∑j,g (C.c j)*ν j)-(∑j,g (C.c j)*weight D k j))=(∑j,d j)+∑j,h' j:=by
    rw [←sum_sub_distrib,←sum_add_distrib];apply sum_congr rfl;intro j _;dsimp only [d,h'];ring
  rw [E];exact (abs_add_le ..).trans (add_le_add sq' z')
#print axioms weighted_tag
end AdS4CFT3.Twisted.FlavorCertificate
