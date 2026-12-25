import AdS4CFT3.ThermalHairPolarRadialFlux

/-!
# Canonical normalization and exact ingoing-coordinate expression of the flux

The mixed extrinsic stress is tr(K)·1−K and the scalar normal momentum
is −2γ n·dφ, as in the archive. The metric momentum has the factor
one-half from varying both lower source indices. In the RW gauge
δq_tt=DS H and δq_ij=2r² C Y γ_ij. Variation of the density and
raising of the time/spatial index must be done before antisymmetrization.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux

/-- q=−DS dt²+r²dΣ², n=ρ. The two unperturbed principal curvatures
are f/(2ρ), 1/(rρ), and η=δ√|q|/√|q|=−H/2+2C. For the time slot,
δq^tt/q^tt = H; for the angular slots it is −2C. -/
def metricDensity (r ρ f slope z s H J C Hp Cp : ℂ) :=
  let kt:=f/(2*ρ);let ks:=1/(r*ρ)
  let dt:= -Hp/(2*ρ)-kt*H/2+z*J/(s*ρ)
  let ds:=Cp/ρ-ks*H/2;let η:= -H/2+2*C
  (-(slope*r^2/2)*(2*ds+(η+H)*2*ks),
    2*slope*r^2*(dt+ds+(η-2*C)*(kt+ks)))

/-- Here slope=√(DS)=ρS; the last field is the scalar canonical
momentum density before including any boundary counterterms. -/
def ADMslot (r s Z p γ z : ℂ) (w : Cell) (cp : ℂ) :=
  (-r^2*s*(cp+2*w 2/r),
    r^2*(z*w 1-4*γ*s*p*w 3-2*s*w 0/r),
    -2*γ*(w 4+r^2*s*p*(2*w 2-w 0)))

theorem actual_metric_densities {r s ρ : ℂ} (rn : r≠0) (sn : s≠0) (wn : ρ≠0)
    (Z p γ z cp : ℂ) (w : Cell) :
    let hp:=z*w 1/s+2*cp+4*γ*p*w 3-Z*w 0/s
    let q:=metricDensity r ρ (Z/s) (ρ*s) z s (w 0) (w 1) (w 2) hp cp
    q.1=(ADMslot r s Z p γ z w cp).1 ∧ q.2=(ADMslot r s Z p γ z w cp).2.1 := by
  dsimp [metricDensity,ADMslot]
  constructor <;> field_simp [rn,sn,wn] <;> ring

def drivePair (a : ℂ × ℂ × ℂ) (w : Cell) := a.1*w 0+a.2.1*w 2+a.2.2*w 3

def cutPair (r s p γ z : ℂ) (w y : Cell) (cp cq : ℂ) :=
  -r^2*s*(cp*y 0-cq*w 0)+r^2*z*(w 1*y 2+w 2*y 1)-
  2*γ*(w 4*y 3-w 3*y 4)+2*γ*r^2*s*p*(w 0*y 3-w 3*y 0)

theorem canonical_antisymmetrization (r s Z p γ z : ℂ) (w y : Cell) (cp cq : ℂ) :
    drivePair (ADMslot r s Z p γ z w cp) y-drivePair (ADMslot r s Z p γ (-z) y cq) w=
      cutPair r s p γ z w y cp cq := by
  dsimp [drivePair,ADMslot,cutPair];ring

theorem reduction_of_canonical_cut {r s z : ℂ} (rn : r≠0) (sn : s≠0) (zn : z≠0)
    (d Z p γ lam : ℂ) (w y : Cell) :
    cutPair r s p γ z w y (offSlope r d s Z p γ lam z w) (offSlope r d s Z p γ lam (-z) y)=
      redPair r d s Z p γ lam z w y := by
  dsimp [cutPair,offSlope,redPair,polarForm,alt,symm];field_simp [rn,sn,zn] <;> ring

structure Advanced where
  size : ℂ
  matter : ℂ
  shift : ℂ
  normal : ℂ
  lapse : ℂ
  volumeJet : ℂ

/-- This is the actual advanced coordinate lift H=hX/S, J=h(X/S+SY).
It does not set the horizon lapse X or the regular shift Y to zero. -/
def stationary (r s z h : ℂ) (a : Advanced) : Cell :=
  pack (h*a.lapse/s) (h*(a.lapse/s+s*a.shift)) (h*a.size) (h*a.matter) (h*r^2*(s*a.normal+z*a.matter))
def sizeNormal (s z h : ℂ) (a : Advanced) := h*(a.volumeJet+z*a.size/s)

def advancedPair (r s p γ z : ℂ) (a b : Advanced) :=
  r^2*(a.lapse*b.volumeJet-a.volumeJet*b.lapse+z*s*(a.shift*b.size+a.size*b.shift)-
    2*γ*s*(a.normal*b.matter-a.matter*b.normal)-4*γ*z*a.matter*b.matter+
    2*γ*p*(a.lapse*b.matter-a.matter*b.lapse))

theorem regular_horizon_cancellation {s : ℂ} (sn : s≠0) (r p γ z h k : ℂ) (a b : Advanced) :
    cutPair r s p γ z (stationary r s z h a) (stationary r s (-z) k b)
      (sizeNormal s z h a) (sizeNormal s (-z) k b)=h*k*advancedPair r s p γ z a b := by
  dsimp [stationary,pack,sizeNormal,cutPair,advancedPair];field_simp [sn] <;> ring

theorem tip_pair (r p γ z : ℂ) (a b : Advanced) :
    advancedPair r 0 p γ z a b=r^2*(a.lapse*(b.volumeJet+2*γ*p*b.matter)-
      (a.volumeJet+2*γ*p*a.matter)*b.lapse-4*γ*z*a.matter*b.matter) := by
  dsimp [advancedPair];ring

#print axioms regular_horizon_cancellation
#print axioms canonical_antisymmetrization
end AdS4CFT3.Scalar.Thermal.Polar.Flux
