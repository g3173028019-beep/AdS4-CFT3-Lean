import AdS4CFT3.ThermalHairPolarHorizonAbsorption
import AdS4CFT3.ThermalHairPolarFluxConservation

/-!
# Deriving both horizon constraint rows from the actual exterior

The regularity premise is precisely finite advanced metric, scalar and
first radial data. Neither row of the horizon absorption factorization
is imposed as a boundary equation: the mixed and diagonal Einstein
equations yield polynomial identities on the punctured exterior, which
have continuous limits even at S=0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Filter Set
open scoped Topology

abbrev Six := Fin 6→ℂ
def advFields (q : Six) : Advanced := ⟨q 0,q 1,q 2,q 3,q 4,q 5⟩
def asFields (q : Advanced) : Six := ![q.size,q.matter,q.shift,q.normal,q.lapse,q.volumeJet]
@[simp] theorem fields_roundtrip (q : Advanced) : advFields (asFields q)=q := by cases q;rfl

def geometry (d s Z p b : ℝ→ℂ) (r : ℝ) : Six := ![(r:ℂ),d r,s r,Z r,p r,b r]
def geometryTip (R d k p b : ℂ) : Six := ![R,d,0,k,p,b]

def shiftPoly (r d s Z p γ lam z : ℂ) (a : Advanced) :=
  (lam*d+2*r*z)*a.lapse-4*r^2*z*s*a.volumeJet-
    (2*r^2*z*(2*z-Z)*a.size+4*r*z*s*a.size+4*γ*r^2*z*s*p*a.matter-lam*d*s^2*a.shift)
def areaPoly (r d s Z p b γ lam z : ℂ) (a : Advanced) :=
  2*r^2*(Z+2*z)*a.volumeJet-2*(1-γ*r^2*p^2)*a.lapse-
    (2*d*(lam+2)-4*r*z)*a.size-s*(lam*d-2*r*z)*a.shift+
    (4*γ*r^2*d*b-8*γ*r*s*p)*a.matter-4*γ*r^2*s*p*a.normal

theorem exact_mixed_transfer {r s z h : ℂ} (rn : r≠0) (sn : s≠0) (zn : z≠0) (hn : h≠0)
    (d Z p γ lam : ℂ) (a : Advanced) :
    shiftPoly r d s Z p γ lam z a= -4*z*r^2*s/h*(sizeNormal s z h a-
      offSlope r d s Z p γ lam z (stationary r s z h a)) := by
  dsimp [shiftPoly,sizeNormal,offSlope,stationary,pack];field_simp [rn,sn,zn,hn] <;> ring

theorem exact_diagonal_transfer {r s h : ℂ} (rn : r≠0) (sn : s≠0) (hn : h≠0)
    (d Z p b γ lam z : ℂ) (a : Advanced) :
    s*areaPoly r d s Z p b γ lam z a+shiftPoly r d s Z p γ lam z a=
      2*r^2*s/h*(Z*sizeNormal s z h a-hamiltonLoad r d s p b γ lam z (stationary r s z h a)) := by
  dsimp [shiftPoly,areaPoly,sizeNormal,hamiltonLoad,stationary,pack];field_simp [rn,sn,hn] <;> ring

structure Ingoing (R : ℝ) (d s Z p : ℝ→ℂ) (γ lam z : ℂ) (w : ℝ→Cell) (phase : ℝ→ℂ)
    (a : ℝ→Advanced) (tip : Advanced) : Prop where
  regular : Tendsto (fun r=>asFields (a r)) (𝓝[>]R) (𝓝 (asFields tip))
  nonzero : ∀ᶠ r : ℝ in 𝓝[>]R,phase r≠0
  state : ∀ᶠ r : ℝ in 𝓝[>]R,w r=stationary r (s r) z (phase r) (a r)
  slope : ∀ᶠ r : ℝ in 𝓝[>]R,offSlope r (d r) (s r) (Z r) (p r) γ lam z (w r)=sizeNormal (s r) z (phase r) (a r)

structure HorizonGeometry (R : ℝ) (d s Z p b : ℝ→ℂ) (d₀ k p₀ b₀ : ℂ) : Prop where
  regular : Tendsto (geometry d s Z p b) (𝓝[>]R) (𝓝 (geometryTip R d₀ k p₀ b₀))
  scalarKG : k*p₀=d₀*b₀

def fullPolynomials (γ lam z : ℂ) (q : Six × Six) :=
  (shiftPoly (q.1 0) (q.1 1) (q.1 2) (q.1 3) (q.1 4) γ lam z (advFields q.2),
   areaPoly (q.1 0) (q.1 1) (q.1 2) (q.1 3) (q.1 4) (q.1 5) γ lam z (advFields q.2))

theorem polynomials_continuous (γ lam z : ℂ) : Continuous (fullPolynomials γ lam z) := by
  unfold fullPolynomials;dsimp [shiftPoly,areaPoly,advFields];fun_prop

theorem Ingoing.limit_rows {R : ℝ} {d s Z p b mass phase : ℝ→ℂ} (G : Background R d s Z p b)
    {d₀ k p₀ b₀ γ lam z : ℂ} (O : HorizonGeometry R d s Z p b d₀ k p₀ b₀) {w : ℝ→Cell}
    (W : OnShell R d s Z p b mass γ lam z w) {a : ℝ→Advanced} {tip : Advanced}
    (I : Ingoing R d s Z p γ lam z w phase a tip) (nz : z≠0) : TipRows R d₀ k p₀ γ lam z tip := by
  let f:=fun r=>fullPolynomials γ lam z (geometry d s Z p b r,asFields (a r))
  have v:=((polynomials_continuous γ lam z).tendsto (geometryTip R d₀ k p₀ b₀,asFields tip)).comp (O.regular.prodMk_nhds I.regular)
  have eq : f=ᶠ[𝓝[>]R] fun _=>(0,0):=by
    filter_upwards [I.state,I.slope,I.nonzero,self_mem_nhdsWithin] with r q t n er
    have rn:=Complex.ofReal_ne_zero.mpr (G.radius.trans er).ne';have sn:=G.positiveSpeed r er
    have hor:=W.hamiltonian r er;dsimp only [diagonal] at hor
    rw [t,q] at hor
    rw [q] at t
    have a0:=exact_mixed_transfer rn sn nz n (d r) (Z r) (p r) γ lam (a r)
    rw [t,sub_self,mul_zero] at a0
    have a1:=exact_diagonal_transfer rn sn n (d r) (Z r) (p r) (b r) γ lam z (a r)
    rw [hor,mul_zero,a0,add_zero] at a1
    have zero:areaPoly r (d r) (s r) (Z r) (p r) (b r) γ lam z (a r)=0:=(mul_eq_zero.mp a1).resolve_left sn
    dsimp only [f,fullPolynomials,geometry,fields_roundtrip];exact Prod.ext a0 zero
  have lim : fullPolynomials γ lam z (geometryTip R d₀ k p₀ b₀,asFields tip)=(0,0):=tendsto_nhds_unique v (tendsto_const_nhds.congr' eq.symm)
  have a0:=congrArg Prod.fst lim;have a1:=congrArg Prod.snd lim
  dsimp [fullPolynomials,geometryTip,shiftPoly,areaPoly,advFields,asFields] at a0 a1
  have rn:=Complex.ofReal_ne_zero.mpr G.radius.ne'
  constructor
  · dsimp [gap];field_simp [rn];linear_combination (norm:=ring) a0
  · rw [show 2*γ*k*p₀=2*γ*(d₀*b₀) by rw [←O.scalarKG];ring]
    field_simp [rn];linear_combination (norm:=ring) a1/2

#print axioms Ingoing.limit_rows
end AdS4CFT3.Scalar.Thermal.Polar.Flux
