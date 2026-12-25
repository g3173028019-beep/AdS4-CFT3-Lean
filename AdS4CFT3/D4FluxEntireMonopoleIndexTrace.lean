import AdS4CFT3.D4FluxNonabelianHolonomyShell
import AdS4CFT3.D4FluxNonabelianOscillatorCompleteness

/-! # Fixed-flux ordinary index as the trace over actual global oscillator states

The gauge integral's finite coordinate sum and the global finite-support
Pauli oscillator shell are now related as one theorem. Finite rank does
not mean finitely many derivative species; energy fixes the finite shell
without an unproved cutoff or the deletion of zero-energy Weyl roots. -/
noncomputable section
namespace AdS4CFT3.D4FluxEntireMonopoleIndexTrace
open D4FluxNonabelianOrdinaryIndexShell (Fock Flux amplitude shell)
open D4FluxNonabelianHolonomyShell (projected division gaugeWeight coefficient_gauss)
open D4FluxNonabelianOscillatorCompleteness (Entire Cut encode physicalShell)
instance finite {n:ℕ} (d:ℕ) (m t:Flux n):Fintype (Entire d m t):=Fintype.ofEquiv (Cut d m t) (physicalShell d m t)
def coordinates {n d:ℕ} {m t:Flux n} (f:Entire d m t):Fock n d:=encode f.property.1.le f.property.2
theorem recover {n d:ℕ} {m t:Flux n} (v:Cut d m t):
    coordinates (physicalShell d m t v)=v.val:=congrArg Subtype.val ((physicalShell d m t).symm_apply_apply v)
theorem trace {n:ℕ} (d k:ℕ) (m t:Flux n) (r s:ℂ):
    projected d k m t r s=division m t*
      ∑f:Entire d m t,if gaugeWeight k m t (coordinates f)=0 then amplitude r s (coordinates f) else 0 := by
  classical
  rw [coefficient_gauss];congr 1
  calc
    _=∑v:Cut d m t,if gaugeWeight k m t v.val=0 then amplitude r s v.val else 0:=by
      apply Finset.sum_subtype;simp only [shell,Finset.mem_filter,Finset.mem_univ,true_and];intro _;trivial
    _=_:=by
      apply Fintype.sum_equiv (physicalShell d m t);intro v;rw [recover]
end AdS4CFT3.D4FluxEntireMonopoleIndexTrace
#print axioms AdS4CFT3.D4FluxEntireMonopoleIndexTrace.trace
