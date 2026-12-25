import AdS4CFT3.MellinOddKKNineteenTraceQ8
/-! The measured original Ward/Barnes equations, assembled from bounded radial and spin strips. -/
namespace AdS4CFT3.MellinOddKKWardNineteenP3Q8
open MellinOddKKNineteenIntegerChargeGrid (at3)
open MellinOddKKHigherRowCertificate (trial)
theorem radial8 : trial at3 3 8 0=at3 8 0 := MellinOddKKNineteenTraceQ8.measured
end AdS4CFT3.MellinOddKKWardNineteenP3Q8
