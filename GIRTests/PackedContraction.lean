import GIR.Counting.PackedContraction
import GIRTests.ContractionFixture

namespace GIRTests.PackedContraction
open GIR.Algebra GIR.Algebra.PackedInteger GIR.Scheme GIR.Counting GIR.RobustRetrieval

def run : IO Unit :=
  GIRTests.ContractionFixture.run "packed" schemeContractPacked countWithSchemePacked

end GIRTests.PackedContraction

-- The packed backend shares the same fixed-width semantic product.
#check GIR.Algebra.PackedInteger.packedQuotientMul_fixed
#check GIR.Algebra.ownerEq_iff_projection
