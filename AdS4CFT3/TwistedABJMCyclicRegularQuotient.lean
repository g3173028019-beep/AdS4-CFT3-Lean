import AdS4CFT3.TwistedABJMCyclicFixedHolonomies
/-! # Exact reduction of all regular, collision-free center-fixed Bethe spectra
Keep the chiral numerator and denominator individually nonzero on
every pair of sheets, and retain the nonzero torus as well as the Weyl
collision divisor at each node. These tests descend to the power map.
Jacobian nondegeneracy is a separate test and is not assumed to descend.
The original external topological fugacity τ is unchanged. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {d:ℕ}{ω:ℂ}{J:Type*}[Fintype J]

theorem factor_regular_at (hω:IsPrimitiveRoot ω d)(hd:0<d)(Y:Flavors)(u v:ℂ)(q:Fin d):
    (∀s:Fin d,regular Y (sheet ω s v/sheet ω q u)) ↔ regular (powered d Y) (v^d/u^d):=by
  have eq(s:Fin d):sheet ω s v/sheet ω q u=sheet ω s (v/sheet ω q u):=by unfold sheet;ring
  simp only [eq,no_hidden_sheet_poles hω hd,div_pow,forget_sheet hω]

theorem exact_all_pair_divisors (hω:IsPrimitiveRoot ω d)(hd:0<d)(Y:Flavors)(u v:J→ℂ):
    (∀p q:J×Fin d,regular Y (spread ω v q/spread ω u p)) ↔
      ∀i j:J,regular (powered d Y) (v j^d/u i^d):=by
  let z:Fin d:=⟨0,hd⟩
  constructor
  · intro h i j;exact (factor_regular_at hω hd Y (u i) (v j) z).mp (fun s=>h (i,z) (j,s))
  · rintro h ⟨i,q⟩ ⟨j,s⟩;exact (factor_regular_at hω hd Y _ _ q).mpr (h i j) s

theorem all_nonzero_iff (hω:IsPrimitiveRoot ω d)(hd:0<d)(u:J→ℂ):
    (∀p:J×Fin d,spread ω u p≠0)↔(∀i:J,u i^d≠0):=by
  constructor
  · intro h i
    have n:=(h (i,⟨0,hd⟩))
    have nx:u i≠0:=by simpa only [spread,sheet,pow_zero,one_mul] using n
    exact pow_ne_zero _ nx
  · intro h p;apply mul_ne_zero (pow_ne_zero _ (hω.ne_zero hd.ne'))
    intro bad;have f:=h p.1;simp [bad,zero_pow hd.ne'] at f

theorem all_regularity_iff (hω:IsPrimitiveRoot ω d)(hd:0<d)(Y:Flavors)(u v:J→ℂ):
    configurationRegular Y (spread ω u:J×Fin d→ℂ) (spread ω v)↔
      configurationRegular (powered d Y) (quotientPoint d u) (quotientPoint d v):=by
  unfold configurationRegular;rw [all_nonzero_iff hω hd,all_nonzero_iff hω hd,exact_all_pair_divisors hω hd];rfl

theorem exact_single_node_Weyl (hω:IsPrimitiveRoot ω d)(hd:0<d)(u:J→ℂ)(nz:∀i,u i≠0):
    Function.Injective (spread ω u:J×Fin d→ℂ) ↔ Function.Injective (quotientPoint d u):=by
  let s0:Fin d:=⟨0,hd⟩
  constructor
  · intro h i j eq
    obtain ⟨s,es⟩:=(equal_power_iff_sector hω hd (nz i)).mp (show u j^d=u i^d from eq.symm)
    have h0:spread ω u (j,s0)=u j:=by simp [spread,sheet,s0]
    have h1:spread ω u (i,s)=spread ω u (j,s0):=es.trans h0.symm
    exact congrArg Prod.fst (h h1)
  · intro h p q eq
    have poweq:=congrArg (fun w:ℂ=>w^d) eq
    simp only [spread,forget_sheet hω] at poweq
    have e:p.1=q.1:=h poweq
    have b:sheet ω p.2 (u p.1)=sheet ω q.2 (u p.1):=by simpa only [spread,←e] using eq
    exact Prod.ext e (all_bits_distinct hω (nz _) b)

def distinctRegularSolution (k:ℕ)(τ:ℂ)(Y:Flavors)(u v:J→ℂ):Prop:=
  solutions k τ Y u v∧configurationRegular Y u v∧Function.Injective u∧Function.Injective v

theorem exact_torus_and_Weyl_sectors (hω:IsPrimitiveRoot ω d)(hd:0<d)(κ:ℕ)(τ:ℂ)(Y:Flavors)
    (u v:J→ℂ)(nu:∀i,u i≠0)(nv:∀j,v j≠0):
    distinctRegularSolution (d*κ) τ Y (spread ω u:J×Fin d→ℂ) (spread ω v) ↔
      distinctRegularSolution κ τ (powered d Y) (quotientPoint d u) (quotientPoint d v):=by
  unfold distinctRegularSolution
  rw [quotient_bethe_iff hω hd,all_regularity_iff hω hd,exact_single_node_Weyl hω hd u nu,
    exact_single_node_Weyl hω hd v nv]

#print axioms exact_all_pair_divisors
#print axioms exact_torus_and_Weyl_sectors
end AdS4CFT3.Twisted.CyclicSector
