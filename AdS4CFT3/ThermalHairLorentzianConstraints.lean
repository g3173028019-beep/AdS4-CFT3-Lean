import AdS4CFT3.ThermalHairDynamicalRicci

/-!
# Three nonlinear Lorentzian areal Einstein constraints for a BF scalar

For ds²=−D²Fdt²+dr²/F+r²dH²₂, D=e^(−χ), F=r²−1−2M/r, the time
momentum constraint M_t=γr²F φ_r φ_t is independent of the lapse.
The energy and lapse constraints receive positive time-kinetic terms.
Those terms are quadratic in φ_t and drop out only on linearization
about a genuinely static background; this is not a static ansatz for
the perturbation. The following equivalence starts from indexed Ricci.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real
noncomputable section

def qLorentzEnergy (γ r D F φr φt V : ℝ) :=
  γ*r^2*(F*φr^2/2+φt^2/(2*D^2*F)+V)
def qLorentzLapse (γ r D F φr φt : ℝ) :=
  -(γ*r)*(φr^2+φt^2/(D^2*F^2))
def qLorentzMassFlow (γ r F φr φt : ℝ) := γ*r^2*F*φr*φt

def qLorentzArealGrid (r h m mr mt D χr at₁ arr art att brr brt btt : ℝ) : LorentzJet.Axis→LorentzJet.Jet :=
  let F:=qBlack r m; let P:=qBlackD r m mr
  LorentzJet.metric r h (LorentzJet.base (1/F) (-P/F^2) (2*mt/(r*F^2)) brr brt btt)
    (LorentzJet.base (-(D^2*F)) (-(D^2*(P-2*F*χr))) at₁ arr art att)

theorem qLorentzAreal_ricci (r h m mr mt D χr at₁ arr art att brr brt btt : ℝ)
    (R : r≠0) (H : h≠0) (Z : D≠0) (F : qBlack r m≠0) :
    let G:=qLorentzArealGrid r h m mr mt D χr at₁ arr art att brr brt btt
    LorentzJet.ricci G 0 1=2*mt/(r^2*qBlack r m) ∧
    LorentzJet.ricci G 0 0/(1/qBlack r m)-LorentzJet.ricci G 1 1/(-(D^2*qBlack r m))= -2*qBlack r m*χr/r ∧
    LorentzJet.ricci G 2 2/(r^2*h)= -3+2*mr/r^2+qBlack r m*χr/r := by
  let f:=qBlack r m; let p:=qBlackD r m mr
  have fN:f≠0:=F
  have bN:1/f≠0:=one_div_ne_zero fN
  have aN:-(D^2*f)≠0:=neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ Z) fN)
  have X:=LorentzJet.mixed_curvature r h (1/f) (-p/f^2) (2*mt/(r*f^2)) brr brt btt
    (-(D^2*f)) (-(D^2*(p-2*f*χr))) at₁ arr art att R H bN aN
  obtain ⟨Y,B⟩:=LorentzJet.diagonal_curvature r h (1/f) (-p/f^2) (2*mt/(r*f^2)) brr brt btt
    (-(D^2*f)) (-(D^2*(p-2*f*χr))) at₁ arr art att R H bN aN
  refine ⟨X.trans ?_,Y.trans ?_,B.trans ?_⟩
  · change _=2*mt/(r^2*f); field_simp [fN,R]
  · change _= -2*f*χr/r; field_simp [fN,R,Z]; ring
  · change _= -3+2*mr/r^2+f*χr/r
    field_simp [fN,R,Z]
    unfold f p qBlack qBlackD; field_simp [R]; ring

theorem qLorentzAreal_constraints (r h m mr mt D χr φr φt V γ at₁ arr art att brr brt btt : ℝ)
    (R : r≠0) (H : h≠0) (Z : D≠0) (F : qBlack r m≠0) :
    let f:=qBlack r m; let G:=qLorentzArealGrid r h m mr mt D χr at₁ arr art att brr brt btt
    (LorentzJet.ricci G 0 1=2*γ*φr*φt ∧
      LorentzJet.ricci G 0 0/(1/f)-LorentzJet.ricci G 1 1/(-(D^2*f))=2*γ*(f*φr^2+φt^2/(D^2*f)) ∧
      LorentzJet.ricci G 2 2/(r^2*h)= -3+2*γ*V) ↔
      (mt=qLorentzMassFlow γ r f φr φt ∧ χr=qLorentzLapse γ r D f φr φt ∧ mr=qLorentzEnergy γ r D f φr φt V) := by
  dsimp only
  obtain ⟨x,y,b⟩:=qLorentzAreal_ricci r h m mr mt D χr at₁ arr art att brr brt btt R H Z F
  rw [x,y,b]
  let f:=qBlack r m; have fN:f≠0:=F
  change (_ ∧ -2*f*χr/r=2*γ*(f*φr^2+φt^2/(D^2*f)) ∧ -3+2*mr/r^2+f*χr/r= -3+2*γ*V) ↔
    (mt=qLorentzMassFlow γ r f φr φt ∧ χr=qLorentzLapse γ r D f φr φt ∧ mr=qLorentzEnergy γ r D f φr φt V)
  have a:(2*mt/(r^2*f)=2*γ*φr*φt) ↔ mt=qLorentzMassFlow γ r f φr φt := by
    unfold qLorentzMassFlow; field_simp [R,fN]
  have c:(-2*f*χr/r=2*γ*(f*φr^2+φt^2/(D^2*f))) ↔ χr=qLorentzLapse γ r D f φr φt := by
    unfold qLorentzLapse
    field_simp [R,Z,fN]
    constructor <;> intro e <;> linear_combination -e
  rw [a,c]
  constructor
  · rintro ⟨a,c,b⟩; refine ⟨a,c,?_⟩
    rw [c] at b; unfold qLorentzLapse at b; unfold qLorentzEnergy
    field_simp [R,Z,fN] at b ⊢
    ring_nf at b ⊢; linarith only [b]
  · rintro ⟨a,c,m⟩; refine ⟨a,c,?_⟩
    rw [c,m]; unfold qLorentzLapse qLorentzEnergy; field_simp [R,Z,fN]; ring

#print axioms qLorentzAreal_constraints
end
end AdS4CFT3.Scalar.Thermal
