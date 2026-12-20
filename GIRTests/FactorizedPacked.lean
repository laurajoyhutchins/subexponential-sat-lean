import GIR.Algebra.PackedDenseConvolution
import GIRTests.OwnershipFactorization

/-! Reuse the exact same signed fixtures with the packed leaf product. -/
#eval GIRTests.OwnershipFactorization.runProduct "packed factorization"
  GIR.Algebra.PackedInteger.factorizedPacked
