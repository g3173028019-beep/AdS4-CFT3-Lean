import AdS4CFT3.HydroElectricRNFiniteKMixedSolution
/-!
# Actual finite-momentum 2×2 transverse response matrix

This is the fixed-source matrix in the symmetric shear-momentum and
Maxwell gauge-invariant coordinates. Its two eigenresponses are the
actual Dirichlet-normalized Green functions. The off diagonal entry
is m(G₊−G₋)/δ and appears identically in the reciprocal equation.
There is no divide-by-frequency reconstruction or frequency-dependent
change of the measured source, and the neutral branch remains defined.
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

def plusResponse {a K:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (causal:0≤s.re):ℂ:=
  response (K:=K) (c:=rootP a K) ha hot causal
def minusResponse {a K:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (causal:0≤s.re):ℂ:=
  response (K:=K) (c:=rootM a K) ha hot causal
def YY (a K:ℝ) (P M:ℂ):ℂ:=((rootP a K:ℂ)*P-(rootM a K:ℂ)*M)/(delta a K:ℂ)
def AA (a K:ℝ) (P M:ℂ):ℂ:=((rootP a K:ℂ)*M-(rootM a K:ℂ)*P)/(delta a K:ℂ)
def YA (a K m:ℝ) (P M:ℂ):ℂ:=(m:ℂ)*(P-M)/(delta a K:ℂ)

lemma master_canonical (c m:ℝ) (s:ℂ) (Y DY A DA:ℝ→ℂ):
    canonical s (splitField c m Y A) (splitField c m DY DA)=
      (c:ℂ)*canonical s Y DY+(m:ℂ)*canonical s A DA:=by
  unfold canonical splitField;ring

theorem response_eigen_equations {a K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hK:0<K) (charge:m^2=4*a*K) (causal:0≤s.re)
    (B:MixedEF a K m s Y DY A DA):
    let P:=plusResponse (K:=K) ha hot causal
    let M:=minusResponse (K:=K) ha hot causal
    (rootP a K:ℂ)*canonical s Y DY+(m:ℂ)*canonical s A DA=
      ((rootP a K:ℂ)*Y 0+(m:ℂ)*A 0)*P ∧
    (rootM a K:ℂ)*canonical s Y DY+(m:ℂ)*canonical s A DA=
      ((rootM a K:ℂ)*Y 0+(m:ℂ)*A 0)*M:=by
  obtain ⟨rp,rm⟩:=roots ha hK.le
  have P:=physical_response ha hot hK rp causal _ _ (decouple charge rp B)
  have M:=physical_response ha hot hK rm causal _ _ (decouple charge rm B)
  rw [master_canonical] at P M
  exact ⟨P,M⟩

theorem nonzero_mixed_matrix {a K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hK:0<K) (charge:m^2=4*a*K) (hm:m≠0)
    (causal:0≤s.re) (B:MixedEF a K m s Y DY A DA):
    let P:=plusResponse (K:=K) ha hot causal
    let M:=minusResponse (K:=K) ha hot causal
    canonical s Y DY=YY a K P M*Y 0+YA a K m P M*A 0 ∧
    canonical s A DA=YA a K m P M*Y 0+AA a K P M*A 0:=by
  have d:(delta a K:ℂ)≠0:=ofReal_ne_zero.mpr (delta_pos ha hK.le).ne'
  have m0:(m:ℂ)≠0:=ofReal_ne_zero.mpr hm
  have prod:=congrArg (fun x:ℝ=>(x:ℂ)) (show rootP a K*rootM a K= -m^2 by
    rw [root_product ha hK.le,charge];ring)
  push_cast at prod
  obtain ⟨e,t⟩:=response_eigen_equations ha hot hK charge causal B
  dsimp only at e t ⊢
  constructor
  · unfold YY YA
    field_simp [d];unfold delta;push_cast
    linear_combination (norm:=ring) e-t
  · let P:=plusResponse (K:=K) ha hot causal
    let M:=minusResponse (K:=K) ha hot causal
    have H:(m:ℂ)*((delta a K:ℂ)*canonical s A DA-
      ((m:ℂ)*(P-M)*Y 0+((rootP a K:ℂ)*M-(rootM a K:ℂ)*P)*A 0))=0:=by
      unfold delta P M;push_cast
      linear_combination (norm:=ring) (rootP a K:ℂ)*t-(rootM a K:ℂ)*e-
        (plusResponse (K:=K) ha hot causal-minusResponse (K:=K) ha hot causal)*Y 0*prod
    have h:= (mul_eq_zero.mp H).resolve_left m0
    unfold YA AA
    field_simp [d]
    dsimp [P,M] at h
    linear_combination (norm:=ring) h

theorem neutral_mixed_matrix {K:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (hK:0<K) (causal:0≤s.re) (B:MixedEF 0 K 0 s Y DY A DA):
    canonical s Y DY=plusResponse (K:=K) (by norm_num:0≤(0:ℝ)) (by norm_num) causal*Y 0 ∧
    canonical s A DA=minusResponse (K:=K) (by norm_num:0≤(0:ℝ)) (by norm_num) causal*A 0:=by
  have cp:rootP 0 K=c0 0:=by norm_num [rootP,c0]
  have cm:rootM 0 K=0:=by norm_num [rootM,c0]
  have BY:RegularEF 0 K (c0 0) s Y DY:=by
    refine ⟨B.fieldC,B.shearC,?_⟩
    intro u U;obtain ⟨q,r,dy,da,dp,de,e,t⟩:=B.equation u U
    exact ⟨q,dy,dp,by simpa [mixY] using e⟩
  have BA:RegularEF 0 K 0 s A DA:=by
    refine ⟨B.photonC,B.electricC,?_⟩
    intro u U;obtain ⟨q,r,dy,da,dp,de,e,t⟩:=B.equation u U
    exact ⟨r,da,de,by simpa [mixA] using t⟩
  have rY:rootEq 0 K (c0 0):=by unfold rootEq;ring
  have rA:rootEq 0 K 0:=by unfold rootEq;ring
  unfold plusResponse minusResponse
  rw [cp,cm]
  exact ⟨(physical_response (by norm_num) (by norm_num) hK rY causal Y DY BY).trans (mul_comm _ _),
    (physical_response (by norm_num) (by norm_num) hK rA causal A DA BA).trans (mul_comm _ _)⟩

theorem actual_response_matrix {a K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hK:0<K) (charge:m^2=4*a*K)
    (causal:0≤s.re) (B:MixedEF a K m s Y DY A DA):
    let P:=plusResponse (K:=K) ha hot causal
    let M:=minusResponse (K:=K) ha hot causal
    canonical s Y DY=YY a K P M*Y 0+YA a K m P M*A 0 ∧
    canonical s A DA=YA a K m P M*Y 0+AA a K P M*A 0:=by
  by_cases hm:m=0
  · subst m
    have az:a=0:=by nlinarith [mul_pos (by linarith:0<(4:ℝ)) hK]
    subst a
    have cp:rootP 0 K=3:=by norm_num [rootP,c0]
    have cm:rootM 0 K=0:=by norm_num [rootM,c0]
    have D:delta 0 K=3:=by unfold delta;rw [cp,cm];norm_num
    dsimp only;unfold YY YA AA;rw [cp,cm,D];push_cast
    simp only [zero_mul,sub_zero,zero_div,zero_add,add_zero]
    rw [mul_div_cancel_left₀ _ (by norm_num:(3:ℂ)≠0),mul_div_cancel_left₀ _ (by norm_num:(3:ℂ)≠0)]
    exact neutral_mixed_matrix hK causal B
  · exact nonzero_mixed_matrix ha hot hK charge hm causal B

end AdS4CFT3.Planar.Hydro.FiniteKStability
