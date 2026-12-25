import AdS4CFT3.MellinSpin
/-! # Complete crossing-symmetric classical N=8 tree Mellin amplitude

Physical input: s-, t-, u-exchange Witten prescription with relative
scalar:vector:graviton couplings 1:−4:1/3, and the finite contact polynomial
of Chester arXiv:1803.01379 eqs.(17)–(20) (Zhou arXiv:1712.02800).
We prove its analytic transformations and channel properties; these inputs
are not presented as an independent derivation of every bulk SUGRA vertex.
The homogeneous R variables x,y,z avoid spurious divisions at vanishing
polarizations. Divide by x² to recover σ=y/x and τ=z/x. -/
namespace AdS4CFT3.MellinTree
open MellinScalarTower MellinSpin MellinWeights
noncomputable section

def scalarColor (x y z:ℂ):=4*x*y+4*x*z-x^2
def vectorColor (x y z:ℂ):= -4*x*(y-z)
def exchange (l s t u x y z:ℂ):=l*(scalarColor x y z*F s+
  vectorColor x y z*V s (t-u)+x^2/3*G s (t-u))
def contact (l s t u x y z:ℂ):= -(Real.pi:ℂ)*l/2*
  (s*x^2+u*y^2+t*z^2-4*(t+u)*y*z-4*(s+u)*x*y-4*(s+t)*x*z)
def amplitude (l s t u x y z:ℂ):=exchange l s t u x y z+exchange l t s u z y x+
  exchange l u t s y x z+contact l s t u x y z

/-- The spin-one numerator is odd, exactly offsetting the antisymmetric
R tensor. The spin-two numerator and scalar are even in t−u. -/
theorem local_symmetry (l s t u x y z:ℂ) :
    exchange l s t u x y z=exchange l s u t x z y := by
  have h:=parity s (t-u)
  simp only [exchange,scalarColor,vectorColor,show u-t= -(t-u) by ring,h.1,h.2];ring

/-- Full S₃ crossing, including the contact. These are equalities of the
actual infinite exchange sums, valid even when any R cross-ratio denominator
vanishes. Analytic physical evaluations themselves exclude physical poles. -/
theorem crossing (l s t u x y z:ℂ) :
    amplitude l s t u x y z=amplitude l t s u z y x ∧
    amplitude l s t u x y z=amplitude l u t s y x z := by
  constructor
  · simp only [amplitude,contact]
    rw [local_symmetry l u t s y x z];ring
  · simp only [amplitude,contact]
    rw [local_symmetry l t s u z y x];ring

theorem homegen (l s t u x y z h:ℂ) :
    amplitude l s t u (h*x) (h*y) (h*z)=h^2*amplitude l s t u x y z := by
  unfold amplitude exchange contact scalarColor vectorColor;ring

theorem ratios (l s t u σ τ:ℂ) (hs:σ≠0) (ht:τ≠0) :
    amplitude l s t u 1 σ τ=τ^2*amplitude l t s u 1 (σ/τ) (1/τ) ∧
    amplitude l s t u 1 σ τ=σ^2*amplitude l u t s 1 (1/σ) (τ/σ) := by
  constructor
  · rw [(crossing l s t u 1 σ τ).1,←homegen];field_simp [ht]
  · rw [(crossing l s t u 1 σ τ).2,←homegen];field_simp [hs]

def D (s w x y z:ℂ):=scalarColor x y z+vectorColor x y z*w/s+x^2*A s w
def H (s w x y z:ℂ):=vectorColor x y z*w/s*((Real.pi:ℂ)/2)+x^2*(B s w*((Real.pi:ℂ)/2)+C s w*((Real.pi:ℂ)/4))

theorem closed {s:ℂ} (hs:s≠0) (ht:s+2≠0) (hr:Regular s) (l t u x y z:ℂ) :
    exchange l s t u x y z=l*(D s (t-u) x y z*F s+H s (t-u) x y z) :=by
  rw [exchange,vector_closed hs hr,grav_closed hs ht hr,D,H];ring

/-- Rational Mellin solution with exactly one Gamma-ratio function per
channel; an equality to the complete infinite descendant sums. The removable
points s,t,u=0,-2 are excluded just from this rational decomposition. -/
theorem all_channels {s t u:ℂ} (hs:s≠0) (hs':s+2≠0) (rs:Regular s) (ht:t≠0) (ht':t+2≠0) (rt:Regular t)
    (hu:u≠0) (hu':u+2≠0) (ru:Regular u) (l x y z:ℂ) :
    amplitude l s t u x y z=l*(D s (t-u) x y z*F s+H s (t-u) x y z+
      D t (s-u) z y x*F t+H t (s-u) z y x+D u (t-s) y x z*F u+H u (t-s) y x z)+contact l s t u x y z := by
  rw [amplitude,closed hs hs' rs,closed ht ht' rt,closed hu hu' ru];ring

#print axioms crossing
#print axioms all_channels
end
end AdS4CFT3.MellinTree
