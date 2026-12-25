import AdS4CFT3.TwistedFlavorWeightedTags
/-! # Comparing genuine and continuum empirical tests on one finite mesh -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Real Finset Set MeasureTheory Filter AlgebraicBethe.Chamber.Homotopy
open scoped Topology
theorem empirical_round {N M:ℕ}{D:Charges}{k:ℝ}(hm:0<M)(hn:0<N)(dp:0<step D k M)(x:Fin N→ℝ)(C:Tags D k M)(g:ℝ→ℝ)
    (out:∀t,t<start D k ∨ stop D k≤t→g t=0){e:ℝ}(ep:0≤e)(modu:cellMod D k C.c g e):
    let q:=fun i=>index (start D k) dp (x i)
    |empirical x g-∑j,g (C.c j)*binMass q j|≤e:=by
  intro q;let f:=fun i=>(q i).elim 0 (fun j=>g (C.c j))
  have eq:(∑i,f i)/(N:ℝ)=∑j,g (C.c j)*binMass q j:=by
    have sp:=split_bins q f
    have outside(i:Fin N)(hi:i∈binFiber q none):f i=0:=by simp [f,(mem_filter.mp hi).2]
    have inside(j:Fin M)(i:Fin N)(hi:i∈binFiber q (some j)):f i=g (C.c j):=by simp [f,(mem_filter.mp hi).2]
    have J(j:Fin M):(∑i∈binFiber q (some j),f i)=((binFiber q (some j)).card:ℝ)*g (C.c j):=by
      rw [sum_congr rfl (fun i hi=>inside j i hi),sum_const,nsmul_eq_mul]
    rw [sum_eq_zero outside,zero_add] at sp;simp_rw [J] at sp
    rw [←sp,sum_div];apply sum_congr rfl;intro j _;unfold binMass;ring
  have h(i:Fin N):|g (x i)-f i|≤e:=by
    cases h:q i with
    |none=>
      have o:=idx_outside (a:=start D k) (t:=x i) dp h;rw [step_end hm] at o
      simp [f,h,out _ o,ep]
    |some j=>simpa [f,h] using modu j (x i) (idx_inside dp h)
  have np:0<(N:ℝ):=by exact_mod_cast hn
  rw [←eq,empirical,←sub_div,←sum_sub_distrib,abs_div,abs_of_pos np,div_le_iff₀ np]
  exact (abs_sum_le_sum_abs ..).trans (by simpa [mul_comm] using sum_le_sum (s:=univ) (fun i _=>h i))
theorem tested_int {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k){g:ℝ→ℝ}(hg:Continuous g){B:ℝ}(bd:∀t,|g t|≤B):
    Integrable (fun t=>g t*rhoLevel D k t):=(level_rho_int H ho hk).bdd_mul hg.aestronglyMeasurable (ae_of_all _ bd)
theorem continuum_round {M:ℕ}{D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k)(hm:0<M)(C:Tags D k M){g:ℝ→ℝ}(hg:Continuous g){B:ℝ}(bd:∀t,|g t|≤B)
    {e:ℝ}(modu:cellMod D k C.c g e):
    |average D k g-∑j,g (C.c j)*weight D k j|≤e:=by
  let U:=cellI (M:=M) D k;let r:=rhoLevel D k;let δ:=step D k M;have dp:=step_pos H ho hk hm
  have I:Integrable (fun t=>g t*r t):=tested_int H ho hk hg bd
  have R:Integrable r:=level_rho_int H ho hk
  have o(t:ℝ)(ht:t∉⋃j,U j):g t*r t=0:=by
    apply mul_eq_zero_of_right;apply outside_zero H ho hk
    cases eq:index (M:=M) (start D k) dp t with
    |none=>have z:=idx_outside dp eq;rwa [step_end hm] at z
    |some j=>exact (ht (mem_iUnion.mpr ⟨j,idx_inside dp eq⟩)).elim
  have full:(∑j,∫t in U j,g t*r t)=average D k g:=by
    rw [←integral_iUnion_fintype (s:=U) (fun _=>measurableSet_Ico) (separated _ dp) (fun _=>I.integrableOn),setIntegral_eq_integral_of_forall_compl_eq_zero o];rfl
  have row(j:Fin M):|(∫t in U j,g t*r t)-g (C.c j)*weight D k j|≤e*weight D k j:=by
    have mon(t:ℝ)(ht:t∈U j):(g (C.c j)-e)*r t≤g t*r t ∧ g t*r t≤(g (C.c j)+e)*r t:=by
      have d:=abs_le.mp (modu j t ht);have pos:0≤r t:=(level_point H hk t).density
      exact ⟨mul_le_mul_of_nonneg_right (by linarith [d.1]) pos,mul_le_mul_of_nonneg_right (by linarith [d.2]) pos⟩
    have l:=setIntegral_mono_on (s:=U j) ((R.const_mul (g (C.c j)-e)).integrableOn) I.integrableOn measurableSet_Ico (fun t ht=>(mon t ht).1)
    have u:=setIntegral_mono_on (s:=U j) I.integrableOn ((R.const_mul (g (C.c j)+e)).integrableOn) measurableSet_Ico (fun t ht=>(mon t ht).2)
    rw [integral_const_mul] at l u
    change (g (C.c j)-e)*weight D k j≤_ at l
    change _≤(g (C.c j)+e)*weight D k j at u
    apply abs_le.mpr;constructor <;>linarith
  rw [←full,←sum_sub_distrib];apply (abs_sum_le_sum_abs ..).trans;apply (sum_le_sum (s:=univ) (fun j _=>row j)).trans
  rw [←mul_sum,(weights_total H ho hk hm).1,mul_one]
#print axioms empirical_round
#print axioms continuum_round
end AdS4CFT3.Twisted.FlavorCertificate
