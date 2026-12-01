# Paper results

The numbering follows the manuscript. Each entry links to Lean source. The full declaration list is in [coverage.csv](coverage.csv).

| Item | Manuscript label | Result | Source |
| --- | --- | --- | --- |
| 1.1 | thm:general-energy-main | Verified | [PaperTheorem11](PaperTheorem11.lean) · [PaperGeneralEnergyMain](PaperGeneralEnergyMain.lean) |
| 1.3 | thm:construction | Verified | [PaperConstructionPrescribedFinal](PaperConstructionPrescribedFinal.lean) · [PaperConstructionSelectedPrescribedPeaks](PaperConstructionSelectedPrescribedPeaks.lean) |
| 1.4 | thm:main-properties | Verified | [PaperMainPropertiesJointCircle](PaperMainPropertiesJointCircle.lean) · [PaperMainPropertiesJointRefined](PaperMainPropertiesJointRefined.lean) |
| 1.5 | thm:multicore-identification | Verified | [PaperTheorem15](PaperTheorem15.lean) |
| 1.6 | cor:branch-separation | Verified | [PaperBranchSeparationOriginal](PaperBranchSeparationOriginal.lean) |
| 1.7 | thm:groundstate-branches-main | Verified | [PaperGroundBranchOriginal](PaperGroundBranchOriginal.lean) |
| 1.8 | thm:relative-index-main | Verified | [PaperMorseConstructedOriginal](PaperMorseConstructedOriginal.lean) · [PaperMorseNativeIndex](PaperMorseNativeIndex.lean) |
| 2.1 | lem:pde-peak-comparison | Verified | [PeakLemma](PeakLemma.lean) |
| 2.2 | prop:pde-energy-maximum-growth | Verified | [PaperLevelTest](PaperLevelTest.lean) · [PaperClassicalEnergy](PaperClassicalEnergy.lean) |
| 2.3 | lem:green-quotient-quantitative | Verified | [PaperGreenBounds](PaperGreenBounds.lean) · [PaperGreenOperator](PaperGreenOperator.lean) |
| 2.4 | prop:least-energy-all-exponents | Verified | [PaperGreenRates](PaperGreenRates.lean) · [PaperGreenEuler](PaperGreenEuler.lean) |
| 2.5 | lem:normalized-powers-boundary-tightness | Verified | [NormalizedBoundaryOriginalStatement](NormalizedBoundaryOriginalStatement.lean) |
| 2.6 | prop:common-concentration-all-paths | Verified | [PaperEnergyExtraction](PaperEnergyExtraction.lean) · [PaperConcentrationLocal](PaperConcentrationLocal.lean) |
| 2.7 | lem:local-green-smallness | Verified | [PaperLocalGreenSmallness](PaperLocalGreenSmallness.lean) · [PaperSourceMassBound](PaperSourceMassBound.lean) |
| 2.8 | prop:all-path-source-robin | Verified | [PaperSourceRobinExtraction](PaperSourceRobinExtraction.lean) · [PaperProposition28](PaperProposition28.lean) |
| 2.9 | cor:all-path-own-mass-green | Verified | [PaperCorollary29](PaperCorollary29.lean) · [PaperSinglePeakConclusion](PaperSinglePeakConclusion.lean) |
| 2.10 | cor:general-domain-endpoint-source-coefficients | Verified | [PaperCorollary210](PaperCorollary210.lean) · [PaperEndpointFullMass](PaperEndpointFullMass.lean) |
| 2.11 | prop:least-energy-robin-minimum | Verified | [PaperProposition211](PaperProposition211.lean) · [PaperGivenConcentration](PaperGivenConcentration.lean) |
| 2.12 | prop:simply-connected-energy | Verified | [PaperProposition212Complete](PaperProposition212Complete.lean) · [PaperKSUniformPeaks](PaperKSUniformPeaks.lean) |
| 3.1 | thm:known-entire | Verified | [KnownEntireOriginalStatement](KnownEntireOriginalStatement.lean) |
| 3.2 | lem:sc-ordering | Verified | [RadialShootingComplete](RadialShootingComplete.lean) |
| 3.3 | prop:sc-interval | Verified | [RadialFiniteMassIntervalComplete](RadialFiniteMassIntervalComplete.lean) |
| 3.4 | lem:volterra | Verified | [RadialInitialValueEstimate](RadialInitialValueEstimate.lean) |
| 3.5 | prop:mass-coordinate | Verified | [RadialMassCoordinateComplete](RadialMassCoordinateComplete.lean) · [RadialMassCoordinatePlanar](RadialMassCoordinatePlanar.lean) |
| 3.6 | lem:finite-global | Verified | [FinitePowerGlobalComplete](FinitePowerGlobalComplete.lean) |
| 3.7 | lem:power-parameters | Verified | [PowerParameterComplete](PowerParameterComplete.lean) |
| 3.8 | prop:finite-expansion | Verified | [FiniteExpansionComplete](FiniteExpansionComplete.lean) |
| 3.9 | cor:finite-tail-uniform | Verified | [FiniteTailComplete](FiniteTailComplete.lean) |
| 3.10 | lem:projection | Verified | [PaperProjectionFormulaComplete](PaperProjectionFormulaComplete.lean) · [PaperProjectionPhysicalHarmonicSmallness](PaperProjectionPhysicalHarmonicSmallness.lean) |
| 3.11 | prop:matching | Verified | [PaperMatching](PaperMatching.lean) · [PaperPerron](PaperPerron.lean) |
| 3.12 | lem:geometric-error | Verified | [PaperLemma312](PaperLemma312.lean) · [GeometricComplete](GeometricComplete.lean) |
| 4.1 | lem:residual | Verified | [PaperResidualActualNormalization](PaperResidualActualNormalization.lean) · [PaperResidualActualLocalSource](PaperResidualActualLocalSource.lean) |
| 4.3 | lem:signed-green | Verified | [PaperLemma43](PaperLemma43.lean) · [PaperSignedBoundedGreen](PaperSignedBoundedGreen.lean) |
| 4.4 | prop:linear-inverse | Verified | [PaperProposition44](PaperProposition44.lean) · [PaperActualCompleteInverseFamily](PaperActualCompleteInverseFamily.lean) |
| 4.5 | lem:core-logarithmic-integrability | Verified | [PaperCoreLogMoments](PaperCoreLogMoments.lean) · [PaperCoreLogLocalL1](PaperCoreLogLocalL1.lean) |
| 4.6 | lem:nonlinear | Verified | [PaperLemma46](PaperLemma46.lean) · [NonlinearComplete](NonlinearComplete.lean) |
| 4.7 | lem:correction-spatial | Verified | [PaperNonlinearActualCoreSecond](PaperNonlinearActualCoreSecond.lean) · [PaperNonlinearActualSecondBound](PaperNonlinearActualSecondBound.lean) |
| 4.8 | lem:reduced-limit | Verified | [PaperReducedCanonicalCircleBounds](PaperReducedCanonicalCircleBounds.lean) · [PaperReducedCanonicalGreenPole](PaperReducedCanonicalGreenPole.lean) |
| 4.9 | cor:centers-degree | Verified | [PaperConstructionHarmonicLift](PaperConstructionHarmonicLift.lean) · [PaperConstructionLiftingNorm](PaperConstructionLiftingNorm.lean) |
| 5.1 | lem:sharp-inverse | Verified | [PaperSharpClosedLaplacian](PaperSharpClosedLaplacian.lean) · [PaperSharpHolderForwardEquation](PaperSharpHolderForwardEquation.lean) |
| 5.2 | lem:transport-data | Verified | [PaperLemma52](PaperLemma52.lean) · [TransportOriginalCurveData](TransportOriginalCurveData.lean) |
| 5.3 | prop:transport-correction | Verified | [PaperCorrectionOriginalStatement](PaperCorrectionOriginalStatement.lean) · [PaperCorrectionActualFamilyCoefficients](PaperCorrectionActualFamilyCoefficients.lean) |
| 5.4 | prop:reduced-C1 | Verified | [PaperReducedOriginalStatement](PaperReducedOriginalStatement.lean) · [ReducedOriginalStatement](ReducedOriginalStatement.lean) |
| 5.5 | cor:unique-reduced-zero | Verified | [PaperUniqueReducedZeroOriginalStatement](PaperUniqueReducedZeroOriginalStatement.lean) · [UniqueReducedZeroOriginalStatement](UniqueReducedZeroOriginalStatement.lean) |
| 5.6 | prop:refined-reduced-map | Verified | [PaperRefinedOriginalStatement](PaperRefinedOriginalStatement.lean) · [RefinedOriginalStatement](RefinedOriginalStatement.lean) |
| 5.7 | cor:center-first-correction | Verified | [PaperFirstCorrectionOriginalStatement](PaperFirstCorrectionOriginalStatement.lean) · [FirstCorrectionOriginalStatement](FirstCorrectionOriginalStatement.lean) |
| 5.9 | thm:constructed-nondegenerate | Verified | [PaperActualTangentKernelEquiv](PaperActualTangentKernelEquiv.lean) · [PaperActualReverseGramDomination](PaperActualReverseGramDomination.lean) |
| 5.10 | lem:tube-modulation | Verified | [PaperTubeModulationOriginalFamily](PaperTubeModulationOriginalFamily.lean) · [TubeModulationActualConclusion](TubeModulationActualConclusion.lean) |
| 5.11 | thm:tube-uniqueness | Verified | [PaperTubeNondegenerateIsolation](PaperTubeNondegenerateIsolation.lean) · [PolynomialUniquenessOriginalStatement](PolynomialUniquenessOriginalStatement.lean) |
| 5.12 | lem:Pohozaev-no-additional-mass | Verified | [PaperSignedScaleDiskData](PaperSignedScaleDiskData.lean) · [PaperSignedScaleDiskCounterexample](PaperSignedScaleDiskCounterexample.lean) |
| 5.13 | prop:Pohozaev-tightness-conditions | Verified | [ArxivOuterCriterion](ArxivOuterCriterion.lean) · [ArxivTightness](ArxivTightness.lean) |
| 5.14 | lem:bridge-log-inverse | Verified | [PaperLogKernelClassification](PaperLogKernelClassification.lean) · [PaperLogPotentialDistribution](PaperLogPotentialDistribution.lean) |
| 5.15 | lem:multicore-entry | Verified | [PaperInteriorHessianFromFirstJets](PaperInteriorHessianFromFirstJets.lean) · [PaperMulticoreSourceFirstJets](PaperMulticoreSourceFirstJets.lean) |
| 5.16 | prop:bounded-energy-finite-cores | Verified | [PaperFiniteCoresGeometry](PaperFiniteCoresGeometry.lean) · [PaperFiniteCoresBalance](PaperFiniteCoresBalance.lean) |
| 5.17 | cor:robin-energy-gap | Verified | [PaperRobinGapOriginal](PaperRobinGapOriginal.lean) · [PaperRobinGapConsequencesOriginal](PaperRobinGapConsequencesOriginal.lean) |
| 5.18 | cor:annulus-orbit | Verified | [PaperAnnulusOriginal](PaperAnnulusOriginal.lean) |
| 5.19 | lem:finite-superlevel-energy | Verified | [PaperLemma519](PaperLemma519.lean) |
| 5.20 | prop:individual-peaks | Verified | [PaperFineScalesOriginal](PaperFineScalesOriginal.lean) · [IndividualPeaksActualPhysicalPeaks](IndividualPeaksActualPhysicalPeaks.lean) |
| 5.21 | thm:fine | Verified | [PaperFineScalesOriginal](PaperFineScalesOriginal.lean) · [FineScalesActualHeights](FineScalesActualHeights.lean) |
| 5.23 | lem:component-comparison | Verified | [ComponentComparison](ComponentComparison.lean) |
| 5.24 | cor:bounded-gap | Verified | [PaperBoundedGapOriginal](PaperBoundedGapOriginal.lean) · [PaperC2HolderUniform](PaperC2HolderUniform.lean) |
| 5.25 | lem:dirichlet-schur-reduction | Verified | [PaperLaneEmdenIndex](native-R56/PaperLaneEmdenIndex.lean) · [PaperPhysicalIndex](native-R56/PaperPhysicalIndex.lean) |
| A.2 | thm:necessary | Revision required (signed scale) | [SignedScaleAudit](SignedScaleAudit.lean) |
| A.3 | lem:energy-boundary-average | Verified | [PaperClassicalPotential](PaperClassicalPotential.lean) · [PaperEnergyBoundary](PaperEnergyBoundary.lean) |
| B.1 | prop:profile-endpoints | Verified | [ProfileEndpointsOriginalStatement](ProfileEndpointsOriginalStatement.lean) |
| C.1 | prop:disk-radial-all-exponents, lem:disk-all-positive-symmetry | Verified | [ArxivDisk](ArxivDisk.lean) · [DiskDirichletComplete](DiskDirichletComplete.lean) |
| C.2 | prop:disk-all-path-energy, prop:disk-source-concentration | Verified | [ArxivDiskLimits](ArxivDiskLimits.lean) · [ArxivDisk](ArxivDisk.lean) |
| C.3 | cor:disk-bounded-peak-criterion | Verified | [DiskBoundedPeakOriginalStatement](DiskBoundedPeakOriginalStatement.lean) |
| C.4 | prop:disk-endpoint-actual-inner | Verified | [ArxivDisk](ArxivDisk.lean) · [DiskEndpointInnerActualPathOriginalStatement](DiskEndpointInnerActualPathOriginalStatement.lean) |
