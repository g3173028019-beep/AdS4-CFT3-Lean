import AdS4CFT3.ThermalHairHomogeneousStaticThermalStateHessian

/-! # The dual intensive-source Gibbs Hessian from the true response columns

The physical Legendre potential G=E−TS−N j α has differential
dG=−S dT−N α dj. For the actual real two-control static response,
the derivative of (S,α) with respect to (T,j) is given by the
same canonical inverse source matrix. Therefore its source-coordinate
Hessian is the negative of the inverse state Hessian, with the
explicit N scaling on the second intensive coordinate.
This calculation identifies all four physical Hessian entries and
their nonzero determinant solely by the actual static response
columns and Maxwell reciprocity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous

namespace RealStaticStateResponse
variable (M:RealStaticStateResponse)

def gibbsTT:ℝ:=M.σ*M.ja/M.det
def gibbsTj:ℝ:= -(M.σ*M.ta)/M.det
def gibbsjT:ℝ:= -(M.N*(M.αa*M.jJ-M.αJ*M.ja))/M.det
def gibbsjj:ℝ:= -(M.N*(M.αJ*M.ta-M.αa*M.tJ))/M.det
def gibbsDet:ℝ:=M.gibbsTT*M.gibbsjj-M.gibbsTj*M.gibbsjT
def stateDet:ℝ:=M.hSS*M.hαα-M.hSα*M.hαS

theorem gibbs_hessian_symmetric
    (R:M.σ*M.ta=M.N*(M.αa*M.jJ-M.αJ*M.ja)):
    M.gibbsTj=M.gibbsjT:=by
  unfold gibbsTj gibbsjT
  rw [R]

theorem gibbs_hessian_det (dn:M.det≠0):
    M.gibbsDet= -(M.σ*M.N*M.αa)/M.det:=by
  unfold gibbsDet gibbsTT gibbsTj gibbsjT gibbsjj
  field_simp [dn]
  unfold det
  ring

theorem state_hessian_det_nonzero (sn:M.σ≠0) (nn:M.N≠0) (an:M.αa≠0) (dn:M.det≠0):
    M.stateDet≠0:=by
  unfold stateDet
  rw [M.state_hessian_det sn an]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr nn) dn) (mul_ne_zero sn an)

theorem gibbs_state_determinants (sn:M.σ≠0) (an:M.αa≠0) (dn:M.det≠0):
    M.gibbsDet*M.stateDet=M.N^2:=by
  rw [M.gibbs_hessian_det dn]
  unfold stateDet
  rw [M.state_hessian_det sn an]
  field_simp [sn,an,dn] <;> ring

theorem gibbs_inverse_state_readouts (sn:M.σ≠0) (nn:M.N≠0) (an:M.αa≠0) (dn:M.det≠0)
    (R:M.σ*M.ta=M.N*(M.αa*M.jJ-M.αJ*M.ja)):
    M.gibbsTT= -M.hαα/M.stateDet∧
      M.gibbsTj=M.N*M.hSα/M.stateDet∧
      M.gibbsjT=M.N*M.hαS/M.stateDet∧
      M.gibbsjj= -(M.N^2*M.hSS)/M.stateDet:=by
  have D:=M.state_hessian_det sn an
  have sym:=M.state_hessian_symmetric sn an R
  have gs:=M.gibbs_hessian_symmetric R
  unfold stateDet
  rw [D]
  refine ⟨?_,?_,?_,?_⟩
  · unfold gibbsTT hαα
    field_simp [sn,nn,an,dn] <;> ring
  · unfold gibbsTj hSα
    field_simp [sn,nn,an,dn] <;> ring
  · rw [←gs,←sym]
    unfold gibbsTj hSα
    field_simp [sn,nn,an,dn] <;> ring
  · unfold gibbsjj hSS
    field_simp [sn,nn,an,dn] <;> ring

def gibbsQuadratic (t j:ℝ):ℝ:=
  M.gibbsTT*t^2+(M.gibbsTj+M.gibbsjT)*t*j+M.gibbsjj*j^2

theorem gibbs_quadratic_completed_square (sym:M.gibbsTj=M.gibbsjT) (n:M.gibbsTT≠0)
    (t j:ℝ):
    M.gibbsQuadratic t j=M.gibbsTT*(t+M.gibbsTj/M.gibbsTT*j)^2+
      M.gibbsDet/M.gibbsTT*j^2:=by
  unfold gibbsQuadratic gibbsDet
  rw [←sym]
  field_simp [n]
  ring

end RealStaticStateResponse

#print axioms RealStaticStateResponse.gibbs_inverse_state_readouts
#print axioms RealStaticStateResponse.gibbs_state_determinants
end AdS4CFT3.Scalar.Thermal.Homogeneous
