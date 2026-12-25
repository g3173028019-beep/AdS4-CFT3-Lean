import AdS4CFT3.MellinOddKKFifthPrefixGeometry
/-! # Assemble direct pointwise Barnes–Mack residual equations

Isolating the actual charge value from the quantifier over a finite
set reduces intermediate kernel objects but does not replace any
four-leg descendant by an externally supplied coefficient. -/
namespace AdS4CFT3.MellinOddKKScalarMeshAssembly
open MellinOddKKCertifiedRowPrefix (meshPoint interval)
theorem single {g:ℚ→ℕ→ℕ→ℚ} {q l k:ℕ} (tested:meshPoint g q l k):interval g q l k 1 := by
  intro i;have atZero:i.val=0:=by have:=i.isLt;omega
  simpa only [atZero,Nat.add_zero] using tested
end AdS4CFT3.MellinOddKKScalarMeshAssembly
