import AdS4CFT3.ThermalHairPolarDynamicHighAngularLeading
import AdS4CFT3.ThermalHairPolarDynamicRobinMixedExact

/-!
# The exact BF and mixed UV face cancellations are uniform in inverse angle

For the scalar diagonal the full real Robin jet τ=−θ²
cancels on the entire BF face for every positive harmonic,
and also at n=0. The mixed angularly rescaled numerator on
ρ=0 has an exact n² times cubic-background factor. The
coefficient remains regular at n=0, so a large angular
eigenvalue cannot undo the BF logarithmic suppression.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular

def atUVFace (B:Background):Background:={B with rho:=0}
def atBFFace (B:Background):Background:={B with F:=B.d,rho:=0,mass:= -(9/4)}

theorem UV_face_data (B:Background) (n:ℝ):
    data (atUVFace B) n=atRho (data B n) 0:=rfl
theorem BF_face_data (B:Background) (n:ℝ):
    data (atBFFace B) n=bfBoundaryData (data B n):=rfl

theorem angular_BF_scalar_face (B:Background) (n theta:ℝ)
    (nn:0≤n) (d:0<B.d) (g:0<B.g)
    (en:0<ellBar B n) (tn:0<totalBar (atBFFace B) n):
    sBar (atBFFace B) n theta (-theta^2)=0:=by
  rcases eq_or_lt_of_le nn with z|np
  · subst n
    rw [high_angular_scalar_leading (atBFFace B) theta (-theta^2) d.ne']
    simp [atBFFace]
  · let C:=atBFFace B
    have N:0<1+2*n:=by positivity
    have E0:0<ellBar C n:=en
    have T0:0<totalBar C n:=tn
    have D0:0<detBar C n:=by
      unfold detBar
      exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos d)) g) N) T0
    have S:=scalar_potential_rescaling C n theta (-theta^2) np.ne' d.ne' d.ne' g.ne'
      N.ne' E0.ne' T0.ne' D0.ne'
    have el:(data B n).L≠0:=by rw [ell_exact B n np.ne'];exact div_ne_zero en.ne' np.ne'
    have l2:(data B n).lam+2≠0:=by dsimp [data];positivity
    have tt:(data B n).L+2*(data B n).d*(data B n).gamma*(data B n).P^2≠0:=by
      have e:(data B n).L+2*(data B n).d*(data B n).gamma*(data B n).P^2=T (data C n):=by
        unfold T C atBFFace data;ring
      rw [e,total_exact C n np.ne'];exact div_ne_zero T0.ne' np.ne'
    have Z:=robin_scalar_face_exact (data B n) theta d.ne' el g.ne'
      (inv_ne_zero np.ne') l2 tt
    rw [BF_face_data] at S
    rw [robin_V22scale_uv,Z, mul_zero] at S
    exact S.symm

def mixedFaceP (B:Background) (n theta:ℝ):ℝ:=
  2*B.F*B.d*B.g^2*
    (9*(ellBar B n)^2*B.F+18*n*ellBar B n*B.P^2*B.F^2*B.g+
      4*ellBar B n*B.F*B.d*(1+2*n)+4*n*B.P^2*B.F^2*B.d*B.g*(1+2*n))/
      ((ellBar B n)^2*(totalBar B n)^2)-
  24*n*B.g^3*B.d^2*B.F^2*B.P^2/(ellBar B n*(totalBar B n)^2)-
  4*B.d*B.g^2*B.F^2*theta/(ellBar B n*totalBar B n)

def mixedFaceQ (B:Background) (n:ℝ):ℝ:=
  2*B.F*B.d*B.g^2*(-6*(ellBar B n)^2*B.d-
      8*n*ellBar B n*B.P^2*B.F*B.d*B.g)/((ellBar B n)^2*(totalBar B n)^2)+
    8*n*B.g^3*B.d^2*B.F^2*B.P^2/(ellBar B n*(totalBar B n)^2)

theorem mixed_Pfactor_rescaling (B:Background) (n:ℝ) (nn:n≠0)
    (en:ellBar B n≠0) (tn:totalBar B n≠0):
    n*mixedPfactor (data B n)=n^2*(B.P*mixedFaceP B n 0+B.Q*mixedFaceQ B n):=by
  unfold mixedPfactor mixedFaceP mixedFaceQ
  rw [ell_exact B n nn,total_exact B n nn]
  dsimp only [data]
  field_simp [nn,en,tn] <;> ring

theorem mixed_robin_face_normalization (B:Background) (n theta:ℝ) (nn:n≠0)
    (en:ellBar B n≠0) (tn:totalBar B n≠0):
    n*robinBhat (data B n) theta*
      (2*(data B n).d*(data B n).gamma*(data B n).lam*(data B n).F/
      ((data B n).L*T (data B n)))=
        n^2*(-4*B.d*B.g^2*B.F^2*theta/(ellBar B n*totalBar B n)):=by
  unfold robinBhat
  rw [ell_exact B n nn,total_exact B n nn]
  dsimp only [data]
  field_simp [nn,en,tn] <;> ring

theorem mixed_face_robin_delta (B:Background) (n theta:ℝ):
    mixedFaceP B n theta=mixedFaceP B n 0-
      4*B.d*B.g^2*B.F^2*theta/(ellBar B n*totalBar B n):=by
  unfold mixedFaceP
  ring

theorem angular_mixed_face_factored (B:Background) (n theta:ℝ)
    (nn:0≤n) (d:0<B.d) (f:0<B.F) (g:0<B.g)
    (en:0<ellBar B n) (tn:0<totalBar B n):
    mBar (atUVFace B) n theta=
      n^2*(B.P^3*mixedFaceP B n theta+B.P^2*B.Q*mixedFaceQ B n):=by
  rcases eq_or_lt_of_le nn with nz|np
  · subst n
    rw [high_angular_mixed_leading (atUVFace B) theta d.ne' f.ne' g.ne']
    simp [atUVFace]
  · let q:=data B n
    have N:0<1+2*n:=by positivity
    have el:q.L≠0:=by dsimp [q];rw [ell_exact B n np.ne'];exact div_ne_zero en.ne' np.ne'
    have tt:T q≠0:=by dsimp [q];rw [total_exact B n np.ne'];exact div_ne_zero tn.ne' np.ne'
    have l2:q.lam+2≠0:=by dsimp [q,data];positivity
    have l:q.lam≠0:=inv_ne_zero np.ne'
    have M:=mixed_potential_rescaling (atUVFace B) n theta np.ne' d.ne' f.ne' g.ne'
      N.ne' en.ne' tn.ne'
    rw [UV_face_data] at M
    have C:=corrected_mixed_face_factored q d.ne' f.ne' el g.ne' l l2 tt
    have D:=mixed_shift_direction_face q d.ne' f.ne' el g.ne' l2 tt
    have Z:robinV12 (atRho q 0) theta=q.P^2*mixedPfactor q+
      robinBhat q theta*(2*q.d*q.gamma*q.lam*q.F*q.P^3/(q.L*T q)):=by
      unfold robinV12
      rw [C,D]
      rfl
    rw [show data B n=q by rfl] at M
    rw [←M,Z]
    have c:=mixed_Pfactor_rescaling B n np.ne' en.ne' tn.ne'
    have r:=mixed_robin_face_normalization B n theta np.ne' en.ne' tn.ne'
    change n*mixedPfactor q=_ at c
    change n*robinBhat q theta*(2*q.d*q.gamma*q.lam*q.F/(q.L*T q))=_ at r
    rw [mixed_face_robin_delta]
    calc
      _=q.P^2*(n*mixedPfactor q)+q.P^3*(n*robinBhat q theta*
        (2*q.d*q.gamma*q.lam*q.F/(q.L*T q))):=by ring
      _=_:=by rw [c,r];dsimp [q,data];ring

#print axioms angular_BF_scalar_face
#print axioms angular_mixed_face_factored
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
