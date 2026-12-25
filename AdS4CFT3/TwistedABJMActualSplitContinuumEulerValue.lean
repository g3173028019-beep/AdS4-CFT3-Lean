import AdS4CFT3.TwistedQuadrature
import AdS4CFT3.TwistedABJMActualSplitNaturalPhysicalNormalization
/-! # Exact three-cell solution and value of the split paired continuum functional

Use ordered physical charges D=(a,b,c,d), and the genuine physical
voltage v in [-c,a]. The local functional (before 1/(2π)) is
  ρ² bethePoly D v − k t ρ v.
The archived three affine cells solve the opposite radial coordinate
u=−√k(t−mean). The corresponding density scales by √k, and physical
voltage remains unchanged. We compute both charge and radial moments,
the exact bulk and CS energies separately, then their level-scaled
total. The true mean voltage is exactly zero; the required mean radial
gauge is an explicit common translation, which does not change energy.

These are exact continuum results; the finite-N→continuum theorem is
separate. No root sampling assumption is made here.
-/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open scoped Classical
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges Real MeasureTheory

def actualSplitOrderedCharges(θ:Fin 4→ℝ):Charges:=
  ⟨min (θ 0) (θ 1),max (θ 0) (θ 1),min (θ 2) (θ 3),max (θ 2) (θ 3)⟩

theorem actual_split_ordered_charges(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:∑i:Fin 4,θ i=2*Real.pi):
    (actualSplitOrderedCharges θ).positive∧(actualSplitOrderedCharges θ).ordered∧
      (actualSplitOrderedCharges θ).sum=2*Real.pi:=by
  unfold actualSplitOrderedCharges Charges.positive Charges.ordered Charges.sum
  refine ⟨⟨lt_min (P 0).1 (P 1).1,(P 0).1.trans_le (le_max_left _ _),
    lt_min (P 2).1 (P 3).1,(P 2).1.trans_le (le_max_left _ _)⟩,
    ⟨(min_le_left _ _).trans (le_max_left _ _),(min_le_left _ _).trans (le_max_left _ _)⟩,?_⟩
  rw [Fin.sum_univ_four] at Bal
  have E:=min_add_max (θ 0) (θ 1)
  have F:=min_add_max (θ 2) (θ 3)
  linarith

def actualSplitCenteredCharges(a b:ℝ):Charges:=⟨a,Real.pi-a,b,Real.pi-b⟩

theorem actual_split_physical_charge_center(θ:Fin 4→ℝ)(Bal:∑i:Fin 4,θ i=2*Real.pi):
    let D:=actualSplitOrderedCharges θ
    let a:=actualSplitLowerAngle θ
    let b:=actualSplitUpperAngle θ
    let d:=actualSplitAngleCenter θ
    D.a=a+d∧D.b=Real.pi-a+d∧D.c=b-d∧D.d=Real.pi-b-d:=by
  dsimp only
  unfold actualSplitOrderedCharges actualSplitLowerAngle actualSplitUpperAngle
  have L:=min_add_max (θ 0) (θ 1)
  have U:=min_add_max (θ 2) (θ 3)
  have E: min (θ 0-actualSplitAngleCenter θ) (θ 1-actualSplitAngleCenter θ)=
      min (θ 0) (θ 1)-actualSplitAngleCenter θ:=by rw [min_sub_sub_right]
  have F:min (θ 2+actualSplitAngleCenter θ) (θ 3+actualSplitAngleCenter θ)=
      min (θ 2) (θ 3)+actualSplitAngleCenter θ:=by rw [min_add_add_right]
  rw [E,F,Fin.sum_univ_four] at *
  unfold actualSplitAngleCenter
  refine ⟨?_,?_,?_,?_⟩ <;> dsimp <;>linarith

theorem actual_split_centered_bethe_polynomial(θ:Fin 4→ℝ)(Bal:∑i:Fin 4,θ i=2*Real.pi)(α:ℝ):
    bethePoly (actualSplitOrderedCharges θ) (actualSplitAngleCenter θ+α)=
      bethePoly (actualSplitCenteredCharges (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)) α:=by
  obtain ⟨A,B,C,D⟩:=actual_split_physical_charge_center θ Bal
  unfold bethePoly
  rw [A,B,C,D]
  unfold actualSplitCenteredCharges
  dsimp
  congr 1 <;> congr 1 <;> ring

def actualSplitContinuumLocal(D:Charges)(k t r v:ℝ):ℝ:=
  (r^2*bethePoly D v-k*t*r*v)/(2*Real.pi)

def actualSplitTNodes(D:Charges)(μ:ℝ):Nodes:=⟨tA D μ,tB D μ,tC D μ,tD D μ⟩
def actualSplitOneNodes:Nodes:=⟨1,1,1,1⟩

def actualSplitCellVoltageMean(D:Charges)(μ:ℝ):ℝ:=moment D μ (wNodes D μ) actualSplitOneNodes
def actualSplitCellRadialMean(D:Charges)(μ:ℝ):ℝ:=moment D μ (rNodes D μ) (actualSplitTNodes D μ)
def actualSplitCellBulkEnergy(D:Charges)(μ:ℝ):ℝ:= -D.sum/2*ww D μ+D.e*rwMom D μ+D.T/2*rr D μ
def actualSplitCellCSEnergy(D:Charges)(μ:ℝ):ℝ:=moment D μ (actualSplitTNodes D μ) (wNodes D μ)

theorem actual_split_cell_voltage_mean_zero{D:Charges}(H:D.positive)(μ:ℝ):
    actualSplitCellVoltageMean D μ=0:=by
  rcases H with ⟨a,b,c,d⟩
  simp only [actualSplitCellVoltageMean,moment,wNodes,actualSplitOneNodes,seg_exact,tA,tB,tC,tD,L,R]
  field_simp [a.ne',b.ne',c.ne',d.ne',(add_pos a c).ne',(add_pos b c).ne',(add_pos a d).ne']
  ring

theorem actual_split_cell_radial_mean_exact{D:Charges}(H:D.positive)(μ:ℝ):
    actualSplitCellRadialMean D μ=
      -μ^3*(D.a*D.b*(D.c+D.d)-D.c*D.d*(D.a+D.b))/(6*D.prod^2):=by
  rcases H with ⟨a,b,c,d⟩
  simp only [actualSplitCellRadialMean,moment,rNodes,actualSplitTNodes,seg_exact,tA,tB,tC,tD,L,R,prod]
  field_simp [a.ne',b.ne',c.ne',d.ne',(add_pos a c).ne',(add_pos b c).ne',(add_pos a d).ne']
  ring

theorem actual_split_cell_bulk_energy_exact{D:Charges}(H:D.positive)(μ:ℝ):
    actualSplitCellBulkEnergy D μ=μ^3/(6*D.prod):=by
  rcases H with ⟨a,b,c,d⟩
  simp only [actualSplitCellBulkEnergy,ww_eval,rr_eval,rw_eval,Aform,Bform,Cform,sum,e,T,tA,tB,tC,tD,L,R,prod]
  field_simp [a.ne',b.ne',c.ne',d.ne',(add_pos a c).ne',(add_pos b c).ne',(add_pos a d).ne']
  ring

theorem actual_split_cell_cs_energy_exact{D:Charges}(H:D.positive)(μ:ℝ):
    actualSplitCellCSEnergy D μ=μ^3/(6*D.prod):=by
  rcases H with ⟨a,b,c,d⟩
  simp only [actualSplitCellCSEnergy,moment,wNodes,actualSplitTNodes,seg_exact,tA,tB,tC,tD,L,R,prod]
  field_simp [a.ne',b.ne',c.ne',d.ne',(add_pos a c).ne',(add_pos b c).ne',(add_pos a d).ne']
  ring

def actualSplitCellPhysicalEnergy(D:Charges)(κ μ m:ℝ):ℝ:=
  κ/(2*Real.pi)*(actualSplitCellBulkEnergy D μ+actualSplitCellCSEnergy D μ)-
      κ^2*m/(2*Real.pi)*actualSplitCellVoltageMean D μ

theorem actual_split_continuum_local_scaled(D:Charges)(κ m u r v:ℝ)(K:κ≠0):
    actualSplitContinuumLocal D (κ^2) (m-u/κ) (κ*r) v=
      κ^2/(2*Real.pi)*(r^2*bethePoly D v+u*r*v)-κ^3*m/(2*Real.pi)*(r*v):=by
  unfold actualSplitContinuumLocal
  field_simp [K,Real.pi_ne_zero]
  ring

theorem actual_split_cell_physical_normalized_value{D:Charges}(H:D.positive){k μ:ℝ}
    (K:0<k)(M:0≤μ)(Mass:cellMass D μ=1)(m:ℝ):
    actualSplitCellPhysicalEnergy D (Real.sqrt k) μ m=Real.sqrt (2*k*D.prod)/(3*Real.pi):=by
  have DP:0<D.prod:=by rcases H with ⟨a,b,c,d⟩;unfold prod;positivity
  have Mu:μ=Real.sqrt (2*D.prod):=(chemical_potential H M).mp Mass
  have E:μ^2=2*D.prod:=by rw [Mu,Real.sq_sqrt (by positivity)]
  unfold actualSplitCellPhysicalEnergy
  rw [actual_split_cell_bulk_energy_exact H,actual_split_cell_cs_energy_exact H,actual_split_cell_voltage_mean_zero H]
  have S:Real.sqrt (2*k*D.prod)=Real.sqrt k*μ:=by
    rw [Mu,show 2*k*D.prod=k*(2*D.prod) by ring,Real.sqrt_mul K.le]
  rw [S,show μ^3=μ*(μ^2) by ring,E]
  field_simp [DP.ne',Real.pi_ne_zero]
  ring

#print axioms actual_split_centered_bethe_polynomial
#print axioms actual_split_cell_voltage_mean_zero
#print axioms actual_split_cell_physical_normalized_value
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
