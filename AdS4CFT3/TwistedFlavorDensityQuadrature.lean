import AdS4CFT3.TwistedFlavorDensityVariation
import AdS4CFT3.TwistedFlavorRecoveryCells
/-! # Uniform L¹ quadrature of the possibly discontinuous saddle
The error is mesh times total variation over all cells, not one error
of that size per cell, so collapsed-wall endpoint jumps cost nothing
in the fine-mesh limit. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Real Set Finset MeasureTheory
theorem var_monotone {D:Charges}(H:D.positive)(ho:D.ordered)(k:ℝ):Monotone (varfun D k):=fun _ _ h=>sub_nonneg.mp ((abs_nonneg _).trans (rho_variation H ho h))
theorem tag_integral {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k){u δ c:ℝ}(dp:0<δ)(tag:c∈Set.Ico u (u+δ)):
    |(∫t in Set.Ico u (u+δ),rhoLevel D k t)-δ*rhoLevel D k c|≤δ*(varfun D k (u+δ)-varfun D k u):=by
  let U:=Set.Ico u (u+δ);let r:=rhoLevel D k;let B:=varfun D k;let e:=B (u+δ)-B u
  have M:Monotone B:=var_monotone H ho k
  have point(t:ℝ)(ht:t∈U):|r t-r c|≤e:=by
    rcases le_total t c with h|h
    · rw [abs_sub_comm];exact (rho_variation H ho h).trans (sub_le_sub (M tag.2.le) (M ht.1))
    · exact (rho_variation H ho h).trans (sub_le_sub (M ht.2.le) (M tag.1))
  have I:IntegrableOn r U:=(level_rho_int H ho hk).integrableOn
  have cc(z:ℝ):IntegrableOn (fun _:ℝ=>z) U:=integrableOn_const (hs:=measure_Ico_lt_top.ne)
  have val(z:ℝ):(∫_ in U,z)=δ*z:=by rw [setIntegral_const,show volume.real U=δ by simp [U,Real.volume_real_Ico,max_eq_left dp.le],smul_eq_mul]
  have L:=setIntegral_mono_on (cc (r c-e)) I measurableSet_Ico (fun t ht=>by have q: _ :=(abs_le.mp (point t ht)).1;change r c-e≤r t;linarith)
  have R:=setIntegral_mono_on I (cc (r c+e)) measurableSet_Ico (fun t ht=>by have q: _ :=(abs_le.mp (point t ht)).2;change r t≤r c+e;linarith)
  rw [val] at L R;change |(∫t in U,r t)-δ*r c|≤δ*e;rw [abs_le];constructor <;>linarith
theorem tag_L1 {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k){M:ℕ}(hm:0<M)(c:Fin M→ℝ)(C:∀j,c j∈cellI D k j):
    (∑j,|weight D k j-step D k M*rhoLevel D k (c j)|)≤step D k M*varCap D k:=by
  let δ:=step D k M;let u:=base (M:=M) (start D k) δ;let B:=varfun D k
  have dp:0<δ:=step_pos H ho hk hm
  have row(j:Fin M):|weight D k j-δ*rhoLevel D k (c j)|≤δ*(B (u j+δ)-B (u j)):=tag_integral H ho hk dp (C j)
  have T:=sum_le_sum (s:=univ) (fun j _=>row j)
  rw [←mul_sum] at T
  let A:=fun n:ℕ=>B (start D k+(n:ℝ)*δ)
  have F(j:Fin M):B (u j+δ)-B (u j)=A (j.val+1)-A j.val:=by dsimp [A,u,base];rw [Nat.cast_add_one];congr 2;ring
  have eq:(∑j:Fin M,(B (u j+δ)-B (u j)))=A M-A 0:=by simp_rw [F];rw [Fin.sum_univ_eq_sum_range (fun n=>A (n+1)-A n),Finset.sum_range_sub]
  rw [eq] at T;exact T.trans (mul_le_mul_of_nonneg_left (show A M-A 0≤varCap D k by linarith only [(var_cap H (k:=k) (start D k+(M:ℝ)*δ)).2,(var_cap H (k:=k) (start D k+(0:ℕ)*δ)).1]) dp.le)
#print axioms tag_L1
end AdS4CFT3.Twisted.FlavorCertificate
