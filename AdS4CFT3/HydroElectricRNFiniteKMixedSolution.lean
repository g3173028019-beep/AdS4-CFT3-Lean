import AdS4CFT3.HydroElectricRNFiniteKMasterBasis
import AdS4CFT3.HydroElectricRNFiniteKCanonicalSpectrum
/-!
# An actual two-source transverse Einstein-Maxwell radial solution

The two arbitrarily prescribed complex source values in the symmetric
gauge-invariant basis are first transformed to the actual axial master
sources. Each is solved on the full exterior; then the exact inverse
eigenvector change returns the pair of regular coupled fields. The
inversion is at fixed real k and electric charge, not a division by ω.
The neutral case follows from the two already diagonal equations.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

theorem inverse_equations {a K m:ℝ} {s:ℂ}
    {P DP M DM:ℝ→ℂ} (ha:0≤a) (hK:0≤K) (hm:m≠0) (charge:m^2=4*a*K)
    (AP:RegularEF a K (rootP a K) s P DP)
    (AM:RegularEF a K (rootM a K) s M DM):
    MixedEF a K m s (recoverY a K P M) (recoverY a K DP DM)
      (recoverA a K m P M) (recoverA a K m DP DM):=by
  have δ:(delta a K:ℂ)≠0:=ofReal_ne_zero.mpr (delta_pos ha hK).ne'
  have m0:(m:ℂ)≠0:=ofReal_ne_zero.mpr hm
  have md:((m*delta a K:ℝ):ℂ)≠0:=ofReal_ne_zero.mpr
    (mul_ne_zero hm (delta_pos ha hK).ne')
  have sum:=congrArg (fun x:ℝ=>(x:ℂ)) (root_sum a K)
  have prod:=congrArg (fun x:ℝ=>(x:ℂ)) (show rootP a K*rootM a K= -m^2 by rw [root_product ha hK,charge];ring)
  push_cast at sum prod
  constructor
  · exact (AP.fieldC.sub AM.fieldC).div continuousOn_const (fun _ _=>δ)
  · exact (AP.slopeC.sub AM.slopeC).div continuousOn_const (fun _ _=>δ)
  · exact ((continuousOn_const.mul AM.fieldC).sub (continuousOn_const.mul AP.fieldC)).div continuousOn_const (fun _ _=>md)
  · exact ((continuousOn_const.mul AM.slopeC).sub (continuousOn_const.mul AP.slopeC)).div continuousOn_const (fun _ _=>md)
  · intro u U
    obtain ⟨q,pD,qD,e⟩:=AP.equation u U
    obtain ⟨r,mD,rD,t⟩:=AM.equation u U
    refine ⟨(q-r)/(delta a K:ℂ),
      ((rootP a K:ℂ)*r-(rootM a K:ℂ)*q)/((m*delta a K:ℝ):ℂ),
      (pD.fun_sub mD).div_const _,
      ((mD.const_mul (rootP a K:ℂ)).fun_sub (pD.const_mul (rootM a K:ℂ))).div_const _,
      (qD.fun_sub rD).div_const _,
      ((rD.const_mul (rootP a K:ℂ)).fun_sub (qD.const_mul (rootM a K:ℂ))).div_const _,?_,?_⟩
    · simp only [recoverY,recoverA,mixY,mixA,V] at e t ⊢
      push_cast at *
      try simp only [zero_mul,sub_zero] at *
      field_simp [δ,m0]
      linear_combination (norm:=ring) e-t-
        (u:ℂ)*(P u-M u)*sum
    · simp only [recoverY,recoverA,mixY,mixA,V] at e t ⊢
      push_cast at *
      try simp only [zero_mul,sub_zero] at *
      field_simp [δ,m0]
      linear_combination (norm:=ring) (rootP a K:ℂ)*t-(rootM a K:ℂ)*e+
        (u:ℂ)*(P u-M u)*prod

lemma MixedEF.sub {a K m:ℝ} {s:ℂ} {Y DY A DA X DX B DB:ℝ→ℂ}
    (P:MixedEF a K m s Y DY A DA) (M:MixedEF a K m s X DX B DB):
    MixedEF a K m s (fun u=>Y u-X u) (fun u=>DY u-DX u)
      (fun u=>A u-B u) (fun u=>DA u-DB u):=by
  refine ⟨P.fieldC.sub M.fieldC,P.shearC.sub M.shearC,P.photonC.sub M.photonC,P.electricC.sub M.electricC,?_⟩
  intro u U
  obtain ⟨q,r,dY,dA,dP,dE,e,t⟩:=P.equation u U
  obtain ⟨w,z,dX,dB,dQ,dF,f,j⟩:=M.equation u U
  exact ⟨q-w,r-z,dY.fun_sub dX,dA.fun_sub dB,dP.fun_sub dQ,dE.fun_sub dF,
    by linear_combination (norm:=ring) e-f,by linear_combination (norm:=ring) t-j⟩

theorem complete_mixed_dirichlet {a K m:ℝ} {s:ℂ}
    (ha:0≤a) (hot:a<3) (hK:0<K) (charge:m^2=4*a*K) (causal:0≤s.re)
    (SY SA:ℂ):
    ∃Y DY A DA:ℝ→ℂ,MixedEF a K m s Y DY A DA ∧ Y 0=SY ∧ A 0=SA ∧
      ∀X DX B DB:ℝ→ℂ,MixedEF a K m s X DX B DB→X 0=SY→B 0=SA→
        EqOn X Y (Icc 0 1) ∧ EqOn B A (Icc 0 1):=by
  have ex:∃Y DY A DA:ℝ→ℂ,MixedEF a K m s Y DY A DA ∧ Y 0=SY ∧ A 0=SA:=by
    by_cases hm:m=0
    · subst m
      have rY:rootEq a K (c0 a):=by unfold rootEq;nlinarith
      have rA:rootEq a K 0:=by unfold rootEq;nlinarith
      obtain ⟨Y,DY,R,hY,_⟩:=actual_dirichlet ha hot hK rY causal SY
      obtain ⟨A,DA,S,hA,_⟩:=actual_dirichlet ha hot hK rA causal SA
      refine ⟨Y,DY,A,DA,⟨R.fieldC,R.slopeC,S.fieldC,S.slopeC,?_⟩,hY,hA⟩
      intro u U
      obtain ⟨q,dy,dp,e⟩:=R.equation u U
      obtain ⟨r,da,de,t⟩:=S.equation u U
      exact ⟨q,r,dy,da,dp,de,by simpa [mixY] using e,by simpa [mixA] using t⟩
    · obtain ⟨rp,rm⟩:=roots ha hK.le
      obtain ⟨P,DP,AP,hP,_⟩:=actual_dirichlet ha hot hK rp causal ((rootP a K:ℂ)*SY+(m:ℂ)*SA)
      obtain ⟨M,DM,AM,hM,_⟩:=actual_dirichlet ha hot hK rm causal ((rootM a K:ℂ)*SY+(m:ℂ)*SA)
      obtain ⟨x,y⟩:=inverse_basis ha hK.le hm (fun _=>SY) (fun _=>SA) 0
      refine ⟨recoverY a K P M,recoverY a K DP DM,recoverA a K m P M,recoverA a K m DP DM,
        inverse_equations ha hK.le hm charge AP AM,?_,?_⟩
      · unfold recoverY;rw [hP,hM];exact x
      · unfold recoverA;rw [hP,hM];exact y
  obtain ⟨Y,DY,A,DA,R,y,a⟩:=ex
  refine ⟨Y,DY,A,DA,R,y,a,?_⟩
  intro X DX B DB S x b
  have q:=no_mixed_dirichlet ha hot hK charge causal (S.sub R)
    (sub_eq_zero.mpr (x.trans y.symm)) (sub_eq_zero.mpr (b.trans a.symm))
  have qY:EqOn X Y (Ioo 0 1):=fun u U=>sub_eq_zero.mp (q u U).1
  have qA:EqOn B A (Ioo 0 1):=fun u U=>sub_eq_zero.mp (q u U).2
  constructor
  · intro u U
    rcases U.1.eq_or_lt with z|z
    · rw [←z,x,y]
    rcases U.2.eq_or_lt with h|h
    · subst u
      apply tendsto_nhds_unique (end_right S.fieldC)
      apply (end_right R.fieldC).congr'
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with v V using (qY V).symm
    · exact qY ⟨z,h⟩
  · intro u U
    rcases U.1.eq_or_lt with z|z
    · rw [←z,b,a]
    rcases U.2.eq_or_lt with h|h
    · subst u
      apply tendsto_nhds_unique (end_right S.photonC)
      apply (end_right R.photonC).congr'
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with v V using (qA V).symm
    · exact qA ⟨z,h⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability
