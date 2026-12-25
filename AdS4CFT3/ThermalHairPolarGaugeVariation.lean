import AdS4CFT3.ThermalHairShearWarpedRicci

/-!
# Genuine scalar-type diffeomorphisms on the warped compact horizon

Scalar perturbations have h_ab=A_ab Y, h_ai=r²B_a D_iY and
h_ij=2r²(Cγ_ijY+E Z_ij) with Z the trace-free Hessian, together with
δφ=uY. This file computes the pure-gauge metric from its defining
Lie derivative, including the mixed warped Christoffels, in the
same intrinsic normal frames used for the axial derivation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open AxialGeometry

def gaugeCov (r : ℝ) (T : V1) (L Y : ℝ) (dY : V1) : C→ℝ
  | .inl a => T a*Y
  | .inr i => r^2*L*dY i

def gaugePartial (r : ℝ) (dr T dL dY : V1) (L Y : ℝ) (DT HY : V2) : C→C→ℝ
  | .inl a,.inl b =>DT a b*Y
  | .inl a,.inr i => (2*r*dr a*L+r^2*dL a)*dY i
  | .inr i,.inl a => T a*dY i
  | .inr i,.inr j => r^2*L*HY i j

def lieMetric (r : ℝ) (dr T dL dY : V1) (L Y : ℝ) (DT HY : V2) (m n : C) :=
  gaugePartial r dr T dL dY L Y DT HY m n+gaugePartial r dr T dL dY L Y DT HY n m-
  2*∑ p:C,gamma r dr p m n*gaugeCov r T L Y dY p

theorem lie_base {r : ℝ} (hr : r≠0) (dr T dL dY : V1) (L Y : ℝ) (DT HY : V2) (a b : I) :
    lieMetric r dr T dL dY L Y DT HY (.inl a) (.inl b)=(DT a b+DT b a)*Y := by
  simp [lieMetric,gaugePartial,gaugeCov,warp_gamma_eq dr hr,warpGamma,Fintype.sum_sum_type]
  ring

theorem lie_cross {r : ℝ} (hr : r≠0) (dr T dL dY : V1) (L Y : ℝ) (DT HY : V2) (a i : I) :
    lieMetric r dr T dL dY L Y DT HY (.inl a) (.inr i)=r^2*(dL a+T a/r^2)*dY i := by
  fin_cases i <;> simp [lieMetric,gaugePartial,gaugeCov,warp_gamma_eq dr hr,warpGamma,
    Fintype.sum_sum_type,Fin.sum_univ_two,delta] <;> field_simp <;> ring

theorem lie_fiber {r : ℝ} (hr : r≠0) (dr T dL dY : V1) (L Y lam : ℝ) (DT HY : V2)
    (sym : ∀ i j,HY i j=HY j i) (i j : I) :
    let Z:=HY i j+lam/2*delta i j*Y
    lieMetric r dr T dL dY L Y DT HY (.inr i) (.inr j)=
      2*r^2*(L*Z+(innerO dr T/r-lam/2*L)*delta i j*Y) := by
  dsimp only
  simp [lieMetric,gaugePartial,gaugeCov,warp_gamma_eq dr hr,warpGamma,Fintype.sum_sum_type,
    Fin.sum_univ_two,innerO]
  rw [sym j i]; field_simp; ring

/-- Relative to h→h−£ξg the sign of the scalar displacement is fixed by
ξᵃ∂ₐφ; it is not a new matter source or a transverse mode. -/
def gaugeMatter (T dφ : V1) (Y : ℝ) := innerO T dφ*Y

structure State where
  A : V2
  B : V1
  C : ℝ
  E : ℝ
  u : ℝ
  DB : V2
  DE : V1
  DDE : V2

structure Gauge where
  T : V1
  L : ℝ
  DT : V2
  DL : V1
  DDL : V2

/-- Normal-frame tensor jets after the actual Lie derivative just
computed. The r-derivative of T_b/r² in DB is essential. -/
def transform (r lam : ℝ) (dr dφ : V1) (g : Gauge) (s : State) : State where
  A a b:=s.A a b-g.DT a b-g.DT b a
  B a:=s.B a-g.DL a-g.T a/r^2
  C:=s.C+lam*g.L/2-innerO dr g.T/r
  E:=s.E-g.L
  u:=s.u-innerO dφ g.T
  DB a b:=s.DB a b-g.DDL a b-g.DT a b/r^2+2*dr a*g.T b/r^3
  DE a:=s.DE a-g.DL a
  DDE a b:=s.DDE a b-g.DDL a b

def displacement (r : ℝ) (s : State) (a : I) := r^2*(s.B a-s.DE a)
def displacementJet (r : ℝ) (dr : V1) (s : State) (a b : I) :=
  2*r*dr a*(s.B b-s.DE b)+r^2*(s.DB a b-s.DDE a b)

def metricInvariant (r : ℝ) (dr : V1) (s : State) (a b : I) :=
  s.A a b-displacementJet r dr s a b-displacementJet r dr s b a

def sizeInvariant (r lam : ℝ) (dr : V1) (s : State) :=
  s.C+lam*s.E/2-innerO dr (displacement r s)/r

def matterInvariant (r : ℝ) (dφ : V1) (s : State) := s.u-innerO dφ (displacement r s)

theorem displacement_action {r : ℝ} (hr : r≠0) (lam : ℝ) (dr dφ : V1) (g : Gauge) (s : State) (a : I) :
    displacement r (transform r lam dr dφ g s) a=displacement r s a-g.T a := by
  simp [displacement,transform]; field_simp; ring

theorem displacementJet_action {r : ℝ} (hr : r≠0) (lam : ℝ) (dr dφ : V1) (g : Gauge) (s : State) (a b : I) :
    displacementJet r dr (transform r lam dr dφ g s) a b=displacementJet r dr s a b-g.DT a b := by
  simp [displacementJet,transform]; field_simp; ring

theorem true_polar_invariants {r : ℝ} (hr : r≠0) (lam : ℝ) (dr dφ : V1) (g : Gauge) (s : State) :
    (∀ a b,metricInvariant r dr (transform r lam dr dφ g s) a b=metricInvariant r dr s a b) ∧
    sizeInvariant r lam dr (transform r lam dr dφ g s)=sizeInvariant r lam dr s ∧
    matterInvariant r dφ (transform r lam dr dφ g s)=matterInvariant r dφ s := by
  have x:=displacement_action hr lam dr dφ g s
  have j:=displacementJet_action hr lam dr dφ g s
  refine ⟨fun a b=>?_,?_,?_⟩
  · unfold metricInvariant
    rw [j,j]; simp [transform]; ring
  · unfold sizeInvariant
    simp only [innerO,Fin.sum_univ_two]
    rw [x,x]
    simp [transform,innerO,Fin.sum_univ_two] <;> ring
  · unfold matterInvariant
    simp only [innerO,Fin.sum_univ_two]
    rw [x,x]
    simp [transform,innerO,Fin.sum_univ_two] <;> ring

/-- Regge–Wheeler gauge, attained by explicit diffeomorphism jets.
The scalar cannot generally be set to zero after fixing B,E; its gauge
invariant value is u−Dᵃφ Xₐ. -/
def fixingGauge (r : ℝ) (dr : V1) (s : State) : Gauge :=
  ⟨displacement r s,s.E,displacementJet r dr s,s.DE,s.DDE⟩

theorem regge_wheeler_rep {r : ℝ} (hr : r≠0) (lam : ℝ) (dr dφ : V1) (s : State) :
    let h:=transform r lam dr dφ (fixingGauge r dr s) s
    (∀ a,h.B a=0) ∧ h.E=0 ∧ (∀ a b,h.A a b=metricInvariant r dr s a b) ∧
    h.C=sizeInvariant r lam dr s ∧ h.u=matterInvariant r dφ s := by
  refine ⟨fun a=>?_,by simp [transform,fixingGauge],fun _ _=>rfl,rfl,rfl⟩
  simp [transform,fixingGauge,displacement]; field_simp; ring

#print axioms true_polar_invariants
#print axioms regge_wheeler_rep
end AdS4CFT3.Scalar.Thermal.Polar
