import AdS4CFT3.ThermalHairPolarFrequencySeedGerm
import AdS4CFT3.ThermalHairPolarNormalUniqueness

/-!
# A two-seed normalization simultaneously controls every complex horizon drive

Separate local existence at each fixed amplitude does not immediately
give a *common* frequency neighborhood for all amplitudes. The
uneliminated regular horizon equations are linear, including their
indicial equations at the endpoint. Two unit solutions generate every
regular amplitude and uniqueness of just the homogeneous seed suffices
for uniqueness of the full six-field regular solution on that single
frequency window.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology

def blend {R t : ℝ} (a b : ℂ) (u v : SlabPath R t) : SlabPath R t:=lift a*u+lift b*v

def Seed.blend {R t : ℝ} (a b : ℂ) (u v : Seed R t) : Seed R t :=
  ⟨Frequency.blend a b u.area v.area,Frequency.blend a b u.scalar v.scalar,Frequency.blend a b u.metric v.metric,
   Frequency.blend a b u.areaNormal v.areaNormal,Frequency.blend a b u.scalarNormal v.scalarNormal,
   Frequency.blend a b u.shift v.shift⟩

theorem primitive_blend {R t : ℝ} {rt : R≤t} {C V : ℂ} {a b u v : SlabPath R t}
    (S : PrimitiveEquation rt C a u) (T : PrimitiveEquation rt V b v) (c d : ℂ) :
    PrimitiveEquation rt (c*C+d*V) (blend c d a b) (blend c d u v) :=by
  refine ⟨?_,?_⟩
  · change c*u _+d*v _=c*C+d*V;rw [S.1,T.1]
  · intro r h;exact ((S.2 r h).const_mul c).fun_add ((T.2 r h).const_mul d)

theorem regular_blend {R t : ℝ} {N : NormalData R t} {z : ℂ} {f g u v : SlabPath R t}
    (A : RegularRow N z f u) (B : RegularRow N z g v) (c d : ℂ) :
    RegularRow N z (blend c d f g) (blend c d u v) :=(A.scale c).add (B.scale d)

theorem half_as_product {X : Type*} [TopologicalSpace X] (P : Path X) : half P=lift (1/2:ℂ)*P:=by ext x;rfl

theorem SeedODE.blend {R t k : ℝ} {rt : R<t} {H : SlabChart R t} {d s : ℝ→ℝ}
    {γ lam z C V c v : ℂ} {P Q : Seed R t} (S : SeedODE rt H d s k γ lam z C V P)
    (T : SeedODE rt H d s k γ lam z c v Q) (a b : ℂ) :
    SeedODE rt H d s k γ lam z (a*C+b*c) (a*V+b*v) (Seed.blend a b P Q) :=by
  refine ⟨primitive_blend S.areaPrimitive T.areaPrimitive _ _,primitive_blend S.scalarPrimitive T.scalarPrimitive _ _,?_,?_,?_,?_⟩
  · have f:=S.mixed;have h:=T.mixed
    dsimp only [Seed.blend,Frequency.blend,metricForce] at f h ⊢
    simp only [half_as_product] at f h ⊢
    linear_combination (norm:=ring) lift a*f+lift b*h
  · have f:=S.hamiltonian;have h:=T.hamiltonian
    dsimp only [Seed.blend,Frequency.blend,areaForce] at f h ⊢
    simp only [half_as_product] at f h ⊢
    linear_combination (norm:=ring) lift a*f+lift b*h
  · convert regular_blend S.kleinGordon T.kleinGordon a b using 1 <;> first | rfl | (dsimp [Seed.blend,Frequency.blend];ring)
  · convert regular_blend S.longitudinalShift T.longitudinalShift a b using 1 <;> first | rfl | (dsimp [Seed.blend,Frequency.blend];ring)

theorem Seed.blend_separates {R t : ℝ} {P Q U V : Seed R t}
    (eq : Seed.blend 1 (-1) P Q=Seed.blend 1 (-1) U V) (uv : U=V) : P=Q :=by
  subst V
  have h {f g u : SlabPath R t} (j : Frequency.blend 1 (-1) f g=Frequency.blend 1 (-1) u u) : f=g:=by
    ext x
    have E:=congrArg (fun a : SlabPath R t=>a x) j
    change 1*f x+(-1)*g x=1*u x+(-1)*u x at E
    linear_combination (norm:=ring) E
  exact Seed.ext (h (congrArg Seed.area eq)) (h (congrArg Seed.scalar eq)) (h (congrArg Seed.metric eq)) (h (congrArg Seed.areaNormal eq)) (h (congrArg Seed.scalarNormal eq)) (h (congrArg Seed.shift eq))

theorem joint_seed_solver {R t k : ℝ} {rt : R<t} {H : SlabChart R t} {d s : ℝ→ℝ} {γ lam z : ℂ} {P Q O : Seed R t}
    (S : SeedODE rt H d s k γ lam z 1 0 P) (T : SeedODE rt H d s k γ lam z 0 1 Q)
    (zero : ∀W,SeedODE rt H d s k γ lam z 0 0 W → W=O) :
    ∀c v : ℂ, SeedODE rt H d s k γ lam z c v (Seed.blend c v P Q) ∧
      ∀W,SeedODE rt H d s k γ lam z c v W → W=Seed.blend c v P Q :=by
  intro c v
  let M:=Seed.blend c v P Q
  have m:SeedODE rt H d s k γ lam z c v M:=by simpa only [mul_one,mul_zero,zero_add,add_zero] using S.blend T c v
  refine ⟨m,?_⟩;intro W w
  have w₀:SeedODE rt H d s k γ lam z 0 0 (Seed.blend 1 (-1) W M):=by simpa using w.blend m 1 (-1)
  have m₀:SeedODE rt H d s k γ lam z 0 0 (Seed.blend 1 (-1) M M):=by simpa using m.blend m 1 (-1)
  exact Seed.blend_separates ((zero _ w₀).trans (zero _ m₀).symm) rfl

#print axioms joint_seed_solver
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
