"""Run from an extracted project using Python 3.9+ and elan/Lake on PATH."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent

def checked(args, marker=None, cwd=ROOT):
    print("+", " ".join(args), flush=True)
    if marker is None:
        subprocess.run(args, cwd=cwd, check=True)
        return
    run = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    message = run.stdout.decode("utf-8", errors="replace")
    for line in message.splitlines():
        if "PROOF  " not in line:
            print(line.encode(sys.stdout.encoding or "utf-8", errors="replace").decode(sys.stdout.encoding or "utf-8"))
    run.check_returncode()
    if not re.search(marker, message):
        raise RuntimeError("Missing verification marker " + marker)

if __name__ == "__main__":
    hashes = json.loads((ROOT / "verification/project-sha256.json").read_text(encoding="utf-8"))
    for rel, expected in hashes.items():
        if hashlib.sha256((ROOT / rel).read_bytes()).hexdigest() != expected:
            raise RuntimeError("File digest mismatch: " + rel)
    print(f"Verified {len(hashes)} file hashes", flush=True)
    checked(["lake", "env", "lean", "--version"])
    checked(["lake", "build", "ArxivVerification", "VerificationUpdates"])
    checked(["lake", "env", "lean", "-DwarningAsError=true", "ArxivAudit.lean"],
            marker=r"AUDIT_OK\s+modules=70\s+theorems=404\s+definitions=9")
    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/KernelReplay.lean"],
            marker=r"KERNEL_REPLAY_OK\s+modules=70")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperEnergyBoundary.lean"], marker=r"KERNEL_OK PaperEnergyBoundary")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperReverseSchur.lean"], marker=r"KERNEL_OK PaperReverseSchur")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperProposition22.lean"], marker=r"KERNEL_OK PaperProposition22")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperConcentrationMeasures.lean"], marker=r"KERNEL_OK PaperConcentrationMeasures")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperLocalGreenSmallness.lean"], marker=r"KERNEL_OK PaperLocalGreenSmallness")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperOrderedSmallness.lean"], marker=r"KERNEL_OK PaperOrderedSmallness")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperSourceSupport.lean"], marker=r"KERNEL_OK PaperSourceSupport")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperInteriorGreenKernels.lean"], marker=r"KERNEL_OK PaperInteriorGreenKernels")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperSchurFiniteIndex.lean"], marker=r"KERNEL_OK PaperSchurFiniteIndex")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperC2UniqueDiff.lean"], marker=r"KERNEL_OK PaperC2UniqueDiff")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperFullGreenValues.lean"], marker=r"KERNEL_OK PaperFullGreenValues")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenPairValues.lean"], marker=r"KERNEL_OK PaperGreenPairValues")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenPairInterior.lean"], marker=r"KERNEL_OK PaperGreenPairInterior")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperBoundaryGradientGraph.lean"], marker=r"KERNEL_OK PaperBoundaryGradientGraph")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperBoundaryGradientDecay.lean"], marker=r"KERNEL_OK PaperBoundaryGradientDecay")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenPairClosureGradient.lean"], marker=r"KERNEL_OK PaperGreenPairClosureGradient")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperLocalEnergyFlux.lean"], marker=r"KERNEL_OK PaperLocalEnergyFlux")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenPairClosedC1.lean"], marker=r"KERNEL_OK PaperGreenPairClosedC1")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperPerronDiagonal.lean"], marker=r"KERNEL_OK PaperPerronDiagonal")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperActualCircleBounds.lean"], marker=r"KERNEL_OK PaperActualCircleBounds")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperRadialFluxConvergence.lean"], marker=r"KERNEL_OK PaperRadialFluxConvergence")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperSourceRobinExtraction.lean"], marker=r"KERNEL_OK PaperSourceRobinExtraction")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperSingleAtomNormalization.lean"], marker=r"KERNEL_OK PaperSingleAtomNormalization")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperCorollary29.lean"], marker=r"KERNEL_OK PaperCorollary29")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperEndpointSourceExchange.lean"], marker=r"KERNEL_OK PaperEndpointSourceExchange")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperCorollary210.lean"], marker=r"KERNEL_OK PaperCorollary210")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperRobinLowerBound.lean"], marker=r"KERNEL_OK PaperRobinLowerBound")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperEnergyGapTail.lean"], marker=r"KERNEL_OK PaperEnergyGapTail")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperLeastEnergyRobinExtraction.lean"], marker=r"KERNEL_OK PaperLeastEnergyRobinExtraction")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperProposition211.lean"], marker=r"KERNEL_OK PaperProposition211")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperKSUniformSources.lean"], marker=r"KERNEL_OK PaperKSUniformSources")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperHolderGraphScaling.lean"], marker=r"KERNEL_OK PaperHolderGraphScaling")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperProposition212Complete.lean"], marker=r"KERNEL_OK PaperProposition212Complete")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperProjectionFormulaComplete.lean"], marker=r"KERNEL_OK PaperProjectionFormulaComplete")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGalerkin.lean"], marker=r"KERNEL_OK PaperGalerkin")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperPerron.lean"], marker=r"KERNEL_OK PaperPerron")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMatching.lean"], marker=r"KERNEL_OK PaperMatching")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenBounds.lean"], marker=r"KERNEL_OK PaperGreenBounds")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperSchurApproximation.lean"], marker=r"KERNEL_OK PaperSchurApproximation")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenOperator.lean"], marker=r"KERNEL_OK PaperGreenOperator")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenTesting.lean"], marker=r"KERNEL_OK PaperGreenTesting")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenTrial.lean"], marker=r"KERNEL_OK PaperGreenTrial")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenDistribution.lean"], marker=r"KERNEL_OK PaperGreenDistribution")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenLp.lean"], marker=r"KERNEL_OK PaperGreenLp")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperQuotient.lean"], marker=r"KERNEL_OK PaperQuotient")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperCompactCompression.lean"], marker=r"KERNEL_OK PaperCompactCompression")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckSignedScaleAudit.lean"], marker=r"KERNEL_OK SignedScaleAudit")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenSections.lean"], marker=r"KERNEL_OK PaperGreenSections")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperInertia.lean"], marker=r"KERNEL_OK PaperInertia")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenCompact.lean"], marker=r"KERNEL_OK PaperGreenCompact")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenAttainment.lean"], marker=r"KERNEL_OK PaperGreenAttainment")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenRepresentation.lean"], marker=r"KERNEL_OK PaperGreenRepresentation")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenEnergy.lean"], marker=r"KERNEL_OK PaperGreenEnergy")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenReciprocity.lean"], marker=r"KERNEL_OK PaperGreenReciprocity")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenInterior.lean"], marker=r"KERNEL_OK PaperGreenInterior")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenEuler.lean"], marker=r"KERNEL_OK PaperGreenEuler")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenRates.lean"], marker=r"KERNEL_OK PaperGreenRates")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperConcentrationLocal.lean"], marker=r"KERNEL_OK PaperConcentrationLocal")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperEnergyExtraction.lean"], marker=r"KERNEL_OK PaperEnergyExtraction")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperCommonConcentration.lean"], marker=r"KERNEL_OK PaperCommonConcentration")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperSpectralGap.lean"], marker=r"KERNEL_OK PaperSpectralGap")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperPositiveGap.lean"], marker=r"KERNEL_OK PaperPositiveGap")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperRelativeIndex.lean"], marker=r"KERNEL_OK PaperRelativeIndex")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperProjectedSchur.lean"], marker=r"KERNEL_OK PaperProjectedSchur")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperSourceExtraction.lean"], marker=r"KERNEL_OK PaperSourceExtraction")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperCompactSourceDecay.lean"], marker=r"KERNEL_OK PaperCompactSourceDecay")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperSchurSquare.lean"], marker=r"KERNEL_OK PaperSchurSquare")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperHessianRotation.lean"], marker=r"KERNEL_OK PaperHessianRotation")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperHessianGalerkin.lean"], marker=r"KERNEL_OK PaperHessianGalerkin")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPublicHilbertExhaustion.lean"], marker=r"KERNEL_OK PublicHilbertExhaustion")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPublicOrthogonalAssembly.lean"], marker=r"KERNEL_OK PublicOrthogonalAssembly")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPublicCountableHilbertBasis.lean"], marker=r"KERNEL_OK PublicCountableHilbertBasis")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenDifferentiation.lean"], marker=r"KERNEL_OK PaperGreenDifferentiation")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperSourceIntegrals.lean"], marker=r"KERNEL_OK PaperSourceIntegrals")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperAtomicGreenConvergence.lean"], marker=r"KERNEL_OK PaperAtomicGreenConvergence")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperClosureGreenKernel.lean"], marker=r"KERNEL_OK PaperClosureGreenKernel")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperClosureGreenConvergence.lean"], marker=r"KERNEL_OK PaperClosureGreenConvergence")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGreenRemainder.lean"], marker=r"KERNEL_OK PaperGreenRemainder")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperC2Interpolation.lean"], marker=r"KERNEL_OK PaperC2Interpolation")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperC2RoughHigher.lean"], marker=r"KERNEL_OK PaperC2RoughHigher")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperC2SmallSlope.lean"], marker=r"KERNEL_OK PaperC2SmallSlope")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperInteriorGradientDecay.lean"], marker=r"KERNEL_OK PaperInteriorGradientDecay")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperInteriorGreenHarmonic.lean"], marker=r"KERNEL_OK PaperInteriorGreenHarmonic")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperC2HalfBallRepresentative.lean"], marker=r"KERNEL_OK PaperC2HalfBallRepresentative")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperC2PhysicalHigher.lean"], marker=r"KERNEL_OK PaperC2PhysicalHigher")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperClosureGradientDecay.lean"], marker=r"KERNEL_OK PaperClosureGradientDecay")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperClosureGradientExtension.lean"], marker=r"KERNEL_OK PaperClosureGradientExtension")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperC2PoissonC1Patch.lean"], marker=r"KERNEL_OK PaperC2PoissonC1Patch")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperClassicalH01.lean"], marker=r"KERNEL_OK PaperClassicalH01")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperC2ClosedRegularity.lean"], marker=r"KERNEL_OK PaperC2ClosedRegularity")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperPerronPoleExpansion.lean"], marker=r"KERNEL_OK PaperPerronPoleExpansion")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperScaledEnergyFlux.lean"], marker=r"KERNEL_OK PaperScaledEnergyFlux")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperAtomicEnergyEquality.lean"], marker=r"KERNEL_OK PaperAtomicEnergyEquality")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperPohozaevMassLimit.lean"], marker=r"KERNEL_OK PaperPohozaevMassLimit")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperC2HarmonicLiftC1.lean"], marker=r"KERNEL_OK PaperC2HarmonicLiftC1")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperScalarPoleMass.lean"], marker=r"KERNEL_OK PaperScalarPoleMass")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperActualMassProduct.lean"], marker=r"KERNEL_OK PaperActualMassProduct")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperVectorCircleLimit.lean"], marker=r"KERNEL_OK PaperVectorCircleLimit")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperVectorStressZero.lean"], marker=r"KERNEL_OK PaperVectorStressZero")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperActualVectorStress.lean"], marker=r"KERNEL_OK PaperActualVectorStress")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperPerronVectorStress.lean"], marker=r"KERNEL_OK PaperPerronVectorStress")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperActualRobinBalance.lean"], marker=r"KERNEL_OK PaperActualRobinBalance")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperC2UniformGradient.lean"], marker=r"KERNEL_OK PaperC2UniformGradient")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperSourceTotalMass.lean"], marker=r"KERNEL_OK PaperSourceTotalMass")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperSingleAtomAlgebra.lean"], marker=r"KERNEL_OK PaperSingleAtomAlgebra")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperSingleAtomConsequences.lean"], marker=r"KERNEL_OK PaperSingleAtomConsequences")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperC2HarmonicC1Bound.lean"], marker=r"KERNEL_OK PaperC2HarmonicC1Bound")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperPlaneCompactSchauder.lean"], marker=r"KERNEL_OK PaperPlaneCompactSchauder")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperPlaneFlatSchauder.lean"], marker=r"KERNEL_OK PaperPlaneFlatSchauder")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperPlaneJetBounds.lean"], marker=r"KERNEL_OK PaperPlaneJetBounds")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperPlaneFullFlatSchauder.lean"], marker=r"KERNEL_OK PaperPlaneFullFlatSchauder")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperClosedFirstJetFromValues.lean"], marker=r"KERNEL_OK PaperClosedFirstJetFromValues")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperC2HolderUniform.lean"], marker=r"KERNEL_OK PaperC2HolderUniform")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperBranchUniformIsolation.lean"], marker=r"KERNEL_OK PaperBranchUniformIsolation")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGroundBranchUniformClassification.lean"], marker=r"KERNEL_OK PaperGroundBranchUniformClassification")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperSignedScaleDiskCounterexample.lean"], marker=r"KERNEL_OK PaperSignedScaleDiskCounterexample")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperAnnulusRobinMinimum.lean"], marker=r"KERNEL_OK PaperAnnulusRobinMinimum")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperAnnulusPolygon.lean"], marker=r"KERNEL_OK PaperAnnulusPolygon")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperAnnulusTranslationWeights.lean"], marker=r"KERNEL_OK PaperAnnulusTranslationWeights")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperAnnulusNonlinearSymmetry.lean"], marker=r"KERNEL_OK PaperAnnulusNonlinearSymmetry")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperAnnulusPolygonBranch.lean"], marker=r"KERNEL_OK PaperAnnulusPolygonBranch")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperAnnulusPolygonEnergy.lean"], marker=r"KERNEL_OK PaperAnnulusPolygonEnergy")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperAnnulusPhysicalKernel.lean"], marker=r"KERNEL_OK PaperAnnulusPhysicalKernel")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperAnnulusLeastOrbit.lean"], marker=r"KERNEL_OK PaperAnnulusLeastOrbit")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperAnnulusPolygonStrict.lean"], marker=r"KERNEL_OK PaperAnnulusPolygonStrict")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperRobinGapQuantizedTransfer.lean"], marker=r"KERNEL_OK PaperRobinGapQuantizedTransfer")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperRobinGapConsequencesOriginal.lean"], marker=r"KERNEL_OK PaperRobinGapConsequencesOriginal")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMorseNativeIndex.lean"], marker=r"KERNEL_OK PaperMorseNativeIndex")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperAnnulusOrbitOriginal.lean"], marker=r"KERNEL_OK PaperAnnulusOrbitOriginal")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGroundBranchOriginal.lean"], marker=r"KERNEL_OK PaperGroundBranchOriginal")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperRobinGapPhysicalCellSums.lean"], marker=r"KERNEL_OK PaperRobinGapPhysicalCellSums")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMorseSelectedPhysicalShift.lean"], marker=r"KERNEL_OK PaperMorseSelectedPhysicalShift")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMorseSelectedIndexUpper.lean"], marker=r"KERNEL_OK PaperMorseSelectedIndexUpper")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperRobinGapUniqueLevel.lean"], marker=r"KERNEL_OK PaperRobinGapUniqueLevel")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMorseForceGramDerivative.lean"], marker=r"KERNEL_OK PaperMorseForceGramDerivative")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMorseRescaledSpatialDerivative.lean"], marker=r"KERNEL_OK PaperMorseRescaledSpatialDerivative")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMorsePhysicalMultiplierLimit.lean"], marker=r"KERNEL_OK PaperMorsePhysicalMultiplierLimit")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMorseScalePairings.lean"], marker=r"KERNEL_OK PaperMorseScalePairings")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperIdentificationCellStateLipschitz.lean"], marker=r"KERNEL_OK PaperIdentificationCellStateLipschitz")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperRiemannLogCutoff.lean"], marker=r"KERNEL_OK PaperRiemannLogCutoff")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperOutwardHolomorphicField.lean"], marker=r"KERNEL_OK PaperOutwardHolomorphicField")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperProposition212.lean"], marker=r"KERNEL_OK PaperProposition212")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperKSPeakAlgebra.lean"], marker=r"KERNEL_OK PaperKSPeakAlgebra")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperKSActualGreenBall.lean"], marker=r"KERNEL_OK PaperKSActualGreenBall")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperC2HolderChart.lean"], marker=r"KERNEL_OK PaperC2HolderChart")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperC2HolderGreenInverse.lean"], marker=r"KERNEL_OK PaperC2HolderGreenInverse")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperConstructionUniformLifting.lean"], marker=r"KERNEL_OK PaperConstructionUniformLifting")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperConstructionProjectionClassical.lean"], marker=r"KERNEL_OK PaperConstructionProjectionClassical")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperContinuousCoupledFredholm.lean"], marker=r"KERNEL_OK PaperContinuousCoupledFredholm")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperLemma312.lean"], marker=r"KERNEL_OK PaperLemma312")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperActualC1LinearData.lean"], marker=r"KERNEL_OK PaperActualC1LinearData")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperActualSameMultiplierBound.lean"], marker=r"KERNEL_OK PaperActualSameMultiplierBound")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperResidualComplete.lean"], marker=r"KERNEL_OK PaperResidualComplete")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperEnvelopeGreen.lean"], marker=r"KERNEL_OK PaperEnvelopeGreen")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperActualOuterC1.lean"], marker=r"KERNEL_OK PaperActualOuterC1")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperActualZeroBubbleCutoff.lean"], marker=r"KERNEL_OK PaperActualZeroBubbleCutoff")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperBarrierActualPotential.lean"], marker=r"KERNEL_OK PaperBarrierActualPotential")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperActualHomogeneousKernel.lean"], marker=r"KERNEL_OK PaperActualHomogeneousKernel")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperActualInverseConclusion.lean"], marker=r"KERNEL_OK PaperActualInverseConclusion")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperProposition44.lean"], marker=r"KERNEL_OK PaperProposition44")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperLemma45.lean"], marker=r"KERNEL_OK PaperLemma45")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperCoreLogMoments.lean"], marker=r"KERNEL_OK PaperCoreLogMoments")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperLemma46.lean"], marker=r"KERNEL_OK PaperLemma46")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperTangentKernelEquiv.lean"], marker=r"KERNEL_OK PaperTangentKernelEquiv")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperCoreLogLocalL1.lean"], marker=r"KERNEL_OK PaperCoreLogLocalL1")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperLemma43.lean"], marker=r"KERNEL_OK PaperLemma43")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperActualReducedFamilySupply.lean"], marker=r"KERNEL_OK PaperActualReducedFamilySupply")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperNonlinearExteriorLaplacian.lean"], marker=r"KERNEL_OK PaperNonlinearExteriorLaplacian")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperNonlinearFamilySpatialCore.lean"], marker=r"KERNEL_OK PaperNonlinearFamilySpatialCore")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperNonlinearExteriorCellSourceJets.lean"], marker=r"KERNEL_OK PaperNonlinearExteriorCellSourceJets")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperNonlinearExteriorPowerHolder.lean"], marker=r"KERNEL_OK PaperNonlinearExteriorPowerHolder")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperNonlinearExteriorBackgroundLaplacian.lean"], marker=r"KERNEL_OK PaperNonlinearExteriorBackgroundLaplacian")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperNonlinearExteriorLiftedSourceHolder.lean"], marker=r"KERNEL_OK PaperNonlinearExteriorLiftedSourceHolder")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperNonlinearActualCutoffGeometry.lean"], marker=r"KERNEL_OK PaperNonlinearActualCutoffGeometry")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperNonlinearActualExteriorJets.lean"], marker=r"KERNEL_OK PaperNonlinearActualExteriorJets")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperLemma47.lean"], marker=r"KERNEL_OK PaperLemma47")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperReducedFamilyForceData.lean"], marker=r"KERNEL_OK PaperReducedFamilyForceData")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperReducedActualCanonicalCircle.lean"], marker=r"KERNEL_OK PaperReducedActualCanonicalCircle")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperReducedActualForceLimit.lean"], marker=r"KERNEL_OK PaperReducedActualForceLimit")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperReducedActualForceZero.lean"], marker=r"KERNEL_OK PaperReducedActualForceZero")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperReducedOriginalLimit.lean"], marker=r"KERNEL_OK PaperReducedOriginalLimit")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperConstructionGreenCompactBounds.lean"], marker=r"KERNEL_OK PaperConstructionGreenCompactBounds")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperCentersSelectedInnerScale.lean"], marker=r"KERNEL_OK PaperCentersSelectedInnerScale")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperLogInverseUniformTail.lean"], marker=r"KERNEL_OK PaperLogInverseUniformTail")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperSharpHolderAugmentedEquiv.lean"], marker=r"KERNEL_OK PaperSharpHolderAugmentedEquiv")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperSharpActualHolderEquiv.lean"], marker=r"KERNEL_OK PaperSharpActualHolderEquiv")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperSharpClosedDataTransfer.lean"], marker=r"KERNEL_OK PaperSharpClosedDataTransfer")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperSharpActualLiftWeight.lean"], marker=r"KERNEL_OK PaperSharpActualLiftWeight")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperSharpOriginalFullInverse.lean"], marker=r"KERNEL_OK PaperSharpOriginalFullInverse")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperCentersOriginalInnerScale.lean"], marker=r"KERNEL_OK PaperCentersOriginalInnerScale")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperConstructionSelectedCoreEnergy.lean"], marker=r"KERNEL_OK PaperConstructionSelectedCoreEnergy")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperConstructionSelectedPeakPaths.lean"], marker=r"KERNEL_OK PaperConstructionSelectedPeakPaths")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperConstructionSelectedOuterPath.lean"], marker=r"KERNEL_OK PaperConstructionSelectedOuterPath")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperConstructionSelectedFixedPeaks.lean"], marker=r"KERNEL_OK PaperConstructionSelectedFixedPeaks")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperCorollary49.lean"], marker=r"KERNEL_OK PaperCorollary49")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperConstructionPrescribedFinal.lean"], marker=r"KERNEL_OK PaperConstructionPrescribedFinal")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperTheorem11.lean"], marker=r"KERNEL_OK PaperTheorem11")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperTransportBackgroundSourceIdentity.lean"], marker=r"KERNEL_OK PaperTransportBackgroundSourceIdentity")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperCorrectionBackgroundIdentityTransfer.lean"], marker=r"KERNEL_OK PaperCorrectionBackgroundIdentityTransfer")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperTransportCanonicalHarmonicRemainder.lean"], marker=r"KERNEL_OK PaperTransportCanonicalHarmonicRemainder")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperTransportOriginalFullData.lean"], marker=r"KERNEL_OK PaperTransportOriginalFullData")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperLemma52.lean"], marker=r"KERNEL_OK PaperLemma52")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperReducedCanonicalGreenGradientIntegrated.lean"], marker=r"KERNEL_OK PaperReducedCanonicalGreenGradientIntegrated")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperReducedC1ForceConfigurationEndpointIntegrated.lean"], marker=r"KERNEL_OK PaperReducedC1ForceConfigurationEndpointIntegrated")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperUniqueReducedZeroOriginalStatement.lean"], marker=r"KERNEL_OK PaperUniqueReducedZeroOriginalStatement")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperFiniteSuperlevelEnergyZero.lean"], marker=r"KERNEL_OK PaperFiniteSuperlevelEnergyZero")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperLemma519.lean"], marker=r"KERNEL_OK PaperLemma519")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperIndividualPeaksActualInnerPeaks.lean"], marker=r"KERNEL_OK PaperIndividualPeaksActualInnerPeaks")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperFineScalesActualCoreMax.lean"], marker=r"KERNEL_OK PaperFineScalesActualCoreMax")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperBoundedGapOriginal.lean"], marker=r"KERNEL_OK PaperBoundedGapOriginal")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperTransportCorrectionForcingIdentification.lean"], marker=r"KERNEL_OK PaperTransportCorrectionForcingIdentification")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperCorrectionOriginalStatement.lean"], marker=r"KERNEL_OK PaperCorrectionOriginalStatement")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperLogPotentialCompactOperator.lean"], marker=r"KERNEL_OK PaperLogPotentialCompactOperator")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperRefinedOriginalStatement.lean"], marker=r"KERNEL_OK PaperRefinedOriginalStatement")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperFirstCorrectionOriginalStatement.lean"], marker=r"KERNEL_OK PaperFirstCorrectionOriginalStatement")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperTubeModulationOriginalFamily.lean"], marker=r"KERNEL_OK PaperTubeModulationOriginalFamily")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperTubeNondegenerateIsolation.lean"], marker=r"KERNEL_OK PaperTubeNondegenerateIsolation")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMainPropertiesFixedPeaks.lean"], marker=r"KERNEL_OK PaperMainPropertiesFixedPeaks")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMainPropertiesSameConstruction.lean"], marker=r"KERNEL_OK PaperMainPropertiesSameConstruction")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperLogZeroMode.lean"], marker=r"KERNEL_OK PaperLogZeroMode")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperTwoByTwoGramBound.lean"], marker=r"KERNEL_OK PaperTwoByTwoGramBound")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMulticoreActualC2Compactness.lean"], marker=r"KERNEL_OK PaperMulticoreActualC2Compactness")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMulticoreActualCompactness.lean"], marker=r"KERNEL_OK PaperMulticoreActualCompactness")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMulticoreFullLogTail.lean"], marker=r"KERNEL_OK PaperMulticoreFullLogTail")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMulticoreMeasurableLogUpper.lean"], marker=r"KERNEL_OK PaperMulticoreMeasurableLogUpper")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMulticoreEntireClassification.lean"], marker=r"KERNEL_OK PaperMulticoreEntireClassification")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMulticoreOriginalEntry.lean"], marker=r"KERNEL_OK PaperMulticoreOriginalEntry")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMulticoreRescaledBounds.lean"], marker=r"KERNEL_OK PaperMulticoreRescaledBounds")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMulticoreFixedSourceCoefficients.lean"], marker=r"KERNEL_OK PaperMulticoreFixedSourceCoefficients")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMulticoreActualLogRepresentation.lean"], marker=r"KERNEL_OK PaperMulticoreActualLogRepresentation")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMulticoreCenteredPotential.lean"], marker=r"KERNEL_OK PaperMulticoreCenteredPotential")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMulticoreCanonicalContinuity.lean"], marker=r"KERNEL_OK PaperMulticoreCanonicalContinuity")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMulticoreBoundaryAverages.lean"], marker=r"KERNEL_OK PaperMulticoreBoundaryAverages")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperProposition516.lean"], marker=r"KERNEL_OK PaperProposition516")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperActualReducedKernelIdentity.lean"], marker=r"KERNEL_OK PaperActualReducedKernelIdentity")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperKernelOriginalStatement.lean"], marker=r"KERNEL_OK PaperKernelOriginalStatement")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGroundStateQuotient.lean"], marker=r"KERNEL_OK PaperGroundStateQuotient")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGroundStateExpandingDirection.lean"], marker=r"KERNEL_OK PaperGroundStateExpandingDirection")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGroundStatePhysicalConclusion.lean"], marker=r"KERNEL_OK PaperGroundStatePhysicalConclusion")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperGroundStateMinimizerStability.lean"], marker=r"KERNEL_OK PaperGroundStateMinimizerStability")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMorseConstructedPath.lean"], marker=r"KERNEL_OK PaperMorseConstructedPath")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMorseSelectedLowerUniform.lean"], marker=r"KERNEL_OK PaperMorseSelectedLowerUniform")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMorseMulticoreSpectrum.lean"], marker=r"KERNEL_OK PaperMorseMulticoreSpectrum")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMorsePhysicalBlowup.lean"], marker=r"KERNEL_OK PaperMorsePhysicalBlowup")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperLemma514.lean"], marker=r"KERNEL_OK PaperLemma514")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperIdentificationActualCoefficientDecay.lean"], marker=r"KERNEL_OK PaperIdentificationActualCoefficientDecay")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperIdentificationActualInverse.lean"], marker=r"KERNEL_OK PaperIdentificationActualInverse")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperSphereStereoMeasure.lean"], marker=r"KERNEL_OK PaperSphereStereoMeasure")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMorseProjectedCoreMass.lean"], marker=r"KERNEL_OK PaperMorseProjectedCoreMass")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperIdentificationActualSourceMoments.lean"], marker=r"KERNEL_OK PaperIdentificationActualSourceMoments")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperIdentificationPhysicalMasses.lean"], marker=r"KERNEL_OK PaperIdentificationPhysicalMasses")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMorseZeroParameterCount.lean"], marker=r"KERNEL_OK PaperMorseZeroParameterCount")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMorseActualDilationMass.lean"], marker=r"KERNEL_OK PaperMorseActualDilationMass")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperIdentificationActualMatchingState.lean"], marker=r"KERNEL_OK PaperIdentificationActualMatchingState")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMorseOneParameterCount.lean"], marker=r"KERNEL_OK PaperMorseOneParameterCount")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMorseBoundedWitness.lean"], marker=r"KERNEL_OK PaperMorseBoundedWitness")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMorseIndexTransport.lean"], marker=r"KERNEL_OK PaperMorseIndexTransport")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperIdentificationQuantizedFamily.lean"], marker=r"KERNEL_OK PaperIdentificationQuantizedFamily")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperIdentificationQuantizedSubsequence.lean"], marker=r"KERNEL_OK PaperIdentificationQuantizedSubsequence")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperMorseSelectedIndexLower.lean"], marker=r"KERNEL_OK PaperMorseSelectedIndexLower")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperIdentificationActualCoreEnergy.lean"], marker=r"KERNEL_OK PaperIdentificationActualCoreEnergy")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperIdentificationTotalEnergy.lean"], marker=r"KERNEL_OK PaperIdentificationTotalEnergy")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperIdentificationCellEnergyFormula.lean"], marker=r"KERNEL_OK PaperIdentificationCellEnergyFormula")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperRadialEnergyLimit.lean"], marker=r"KERNEL_OK PaperRadialEnergyLimit")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperRobinGapGroundExtraction.lean"], marker=r"KERNEL_OK PaperRobinGapGroundExtraction")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperAnnulusOriginal.lean"], marker=r"KERNEL_OK PaperAnnulusOriginal")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperIdentificationNeighborhoodFamily.lean"], marker=r"KERNEL_OK PaperIdentificationNeighborhoodFamily")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperIdentificationOrderedProperty.lean"], marker=r"KERNEL_OK PaperIdentificationOrderedProperty")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/CheckPaperTheorem15.lean"], marker=r"KERNEL_OK PaperTheorem15")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/oai/CheckOAI-batch-1796057409.lean"], marker=r"KERNEL_OK")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/oai/CheckOAI-batch-1796057938.lean"], marker=r"KERNEL_OK")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/oai/CheckOAI-bridge-1796058047.lean"], marker=r"KERNEL_OK")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/oai/CheckOAI-even-1796056506.lean"], marker=r"KERNEL_OK")

    checked(["lake", "env", "lean", "-DwarningAsError=true", "verification/oai/CheckOAI-half-1796056754.lean"], marker=r"KERNEL_OK")

    native = ROOT / "native-R56"
    checked(["lake", "build", "PaperPhysicalKernel"], cwd=native)
    checked(["lake", "env", "lean", "-DwarningAsError=true", "CheckPhysicalKernel.lean"], marker=r"KERNEL_OK PaperPhysicalKernel", cwd=native)

    checked(["lake", "build", "NativeVerificationUpdates"], cwd=native)
    checked(["lake", "env", "lean", "-DwarningAsError=true", "CheckPaperPhysicalOperatorBridge.lean"], marker=r"KERNEL_OK", cwd=native)
    checked(["lake", "env", "lean", "-DwarningAsError=true", "CheckPaperPowerWeights.lean"], marker=r"KERNEL_OK", cwd=native)
    checked(["lake", "env", "lean", "-DwarningAsError=true", "CheckPaperDirichletBasis.lean"], marker=r"KERNEL_OK", cwd=native)
    checked(["lake", "env", "lean", "-DwarningAsError=true", "CheckPaperLaneEmdenIndex.lean"], marker=r"KERNEL_OK", cwd=native)
