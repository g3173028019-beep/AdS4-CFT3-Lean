import AdS4CFT3.ThermalQuotientEinstein
/-! Closure of all four-dimensional trace-reversed Einstein components,
not just the two independent first-order constraints. The remaining time
residual is exactly minus γrφ′ times the nonlinear KG residual after the
differentiated constraints, so no division by φ′ is used. -/
namespace AdS4CFT3.Scalar.Thermal
open Real AdS4CFT3.Graviton
noncomputable section

def qBlackDD (r m m₁ m₂:ℝ):ℝ:=2-2*m₂/r+4*m₁/r^2-4*m/r^3
def qTimeDD (e f p b c c₁:ℝ):ℝ:=e*(b-4*c*p+(4*c^2-2*c₁)*f)
def qEAdd (r f p z w V Vp γ:ℝ):ℝ:=γ*(2*r*(f*z^2/2+V)+r^2*(p*z^2/2+f*z*w+Vp*z))
def qEChidd (r z w γ:ℝ):ℝ:= -γ*(z^2+2*r*z*w)
def qArealKGValue (r f p c z w Vp:ℝ):ℝ:=f*w+(p+2*f/r-c*f)*z-Vp
lemma qRicTimeExpanded (r f p b e c c₁:ℝ)(R:r≠0)(F:f≠0)(E:e≠0):
    qBaseRic f p (e*f) (e*(p-2*f*c)) (qTimeDD e f p b c c₁)-f*(e*(p-2*f*c))/((e*f)*r)=
    -b/2+3*c*p/2-c^2*f+c₁*f-p/r+2*f*c/r:=by
  unfold qBaseRic qTimeDD;field_simp[R,F,E] <;> ring
theorem time_residual_KG (r m m₁ χ z w V Vp γ h:ℝ)(R:r≠0)(F:qBlack r m≠0)(H:h≠0):
    let f:=qBlack r m;let p:=qBlackD r m m₁;let c:= -γ*r*z^2;let e:=Real.exp (-2*χ)
    let b:=qBlackDD r m m₁ (qEAdd r f p z w V Vp γ);let c₁:=qEChidd r z w γ
    let G:=qGravityGrid r f p b (e*f) (e*(p-2*f*c)) (qTimeDD e f p b c c₁) h
    qMixedRic G 1+3-2*γ*V= -(γ*r*z)*qArealKGValue r f p c z w Vp:=by
  dsimp only;let f:=qBlack r m;let p:=qBlackD r m m₁;let c:= -γ*r*z^2;let e:=Real.exp (-2*χ)
  let b:=qBlackDD r m m₁ (qEAdd r f p z w V Vp γ);let c₁:=qEChidd r z w γ
  have E:e≠0:=Real.exp_ne_zero _
  rw[(independent_ricci r f p b (e*f) (e*(p-2*f*c)) (qTimeDD e f p b c c₁) h R F (mul_ne_zero E F) H).2.1,qRicTimeExpanded _ _ _ _ _ _ _ R F E]
  unfold b c₁ c qBlackDD qEAdd qEChidd qArealKGValue p qBlackD;field_simp[R] <;> ring
set_option maxHeartbeats 1000000 in
lemma qEinsteinSym (r f p b a a₁ a₂ h:ℝ)(R:r≠0)(F:f≠0)(A:a≠0)(H:h≠0):
    let G:=qGravityGrid r f p b a a₁ a₂ h
    qMixedRic G 3=qMixedRic G 2 ∧ ∀i j:I,i≠j → ricci G i j=0:=by
  dsimp only;constructor
  · norm_num[qMixedRic,ricci,Fin.sum_univ_four,dGamma,gamma,dnum,num,qGravityGrid,Renyi.grid,Graviton.d,dd];field_simp[R,F,A,H] <;> ring
  · intro i j N;fin_cases i <;> fin_cases j <;> first | exact (N rfl).elim | norm_num[ricci,Fin.sum_univ_four,dGamma,gamma,dnum,num,qGravityGrid,Renyi.grid,Graviton.d,dd] <;> field_simp[R,F,A,H] <;> ring
theorem curvature_all_sourced (r m m₁ χ z w V Vp γ h:ℝ)(R:r≠0)(F:qBlack r m≠0)(H:h≠0)
    (M:m₁=γ*r^2*(qBlack r m*z^2/2+V))(K:qArealKGValue r (qBlack r m) (qBlackD r m m₁) (-γ*r*z^2) z w Vp=0):
    let f:=qBlack r m;let p:=qBlackD r m m₁;let c:= -γ*r*z^2;let e:=Real.exp (-2*χ)
    let b:=qBlackDD r m m₁ (qEAdd r f p z w V Vp γ);let c₁:=qEChidd r z w γ
    let G:=qGravityGrid r f p b (e*f) (e*(p-2*f*c)) (qTimeDD e f p b c c₁) h
    ∀i j:I,ricci G i j=(-3+2*γ*V)*(if i=j then (G i).v else 0)+(if i=0 ∧ j=0 then 2*γ*z^2 else 0):=by
  dsimp only;let f:=qBlack r m;let p:=qBlackD r m m₁;let c:= -γ*r*z^2;let e:=Real.exp (-2*χ)
  let b:=qBlackDD r m m₁ (qEAdd r f p z w V Vp γ);let c₁:=qEChidd r z w γ
  let G:=qGravityGrid r f p b (e*f) (e*(p-2*f*c)) (qTimeDD e f p b c c₁) h
  have E:e≠0:=Real.exp_ne_zero _
  have X: qMixedRic G 0-qMixedRic G 1=2*γ*f*z^2 ∧ qMixedRic G 2= -3+2*γ*V:=(scalar_einstein_constraints r m m₁ χ c b (qTimeDD e f p b c c₁) h z V γ R F H).2 ⟨M,rfl⟩
  have T:=time_residual_KG r m m₁ χ z w V Vp γ h R F H;dsimp only at T;rw[K,mul_zero] at T
  have B:qMixedRic G 1= -3+2*γ*V:=by linarith
  have S:=qEinsteinSym r f p b (e*f) (e*(p-2*f*c)) (qTimeDD e f p b c c₁) h R F (mul_ne_zero E F) H
  have B0:qMixedRic G 0= -3+2*γ*V+2*γ*f*z^2:=by linarith[X.1]
  have B3:qMixedRic G 3= -3+2*γ*V:=S.1.trans X.2
  have fN:f≠0:=F
  have Di(i:I):qMixedRic G i= -3+2*γ*V+(if i=0 then 2*γ*f*z^2 else 0):=by
    fin_cases i
    · exact B0
    · simpa using B
    · simpa using X.2
    · simpa using B3
  intro i j;change ricci G i j=(-3+2*γ*V)*(if i=j then (G i).v else 0)+(if i=0 ∧ j=0 then 2*γ*z^2 else 0)
  by_cases D:i=j
  · subst j;rw[if_pos rfl];have N:(G i).v≠0:=by fin_cases i <;> norm_num[G,qGravityGrid,Renyi.grid,R,fN,H,E]
    have Q:ricci G i i=qMixedRic G i*(G i).v:=by unfold qMixedRic;field_simp[N]
    rw[Q,Di];by_cases A:i=0
    · subst i;simp only[if_true,and_self];change (-3+2*γ*V+2*γ*f*z^2)*(1/f)=(-3+2*γ*V)*(1/f)+2*γ*z^2;field_simp[fN] <;> ring
    · simp[A]
  · rw[S.2 i j D,if_neg D,if_neg (show ¬(i=0 ∧ j=0) from fun W=>D (W.1.trans W.2.symm))];ring
#print axioms curvature_all_sourced
end
end AdS4CFT3.Scalar.Thermal
