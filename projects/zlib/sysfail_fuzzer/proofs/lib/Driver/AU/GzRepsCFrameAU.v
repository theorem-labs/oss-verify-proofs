(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA SrepFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA GzRepsCAU.
Open Scope Z_scope.

 
Lemma hka_zc_hdr_nonneg : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_hdr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.HKA_ZC.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.HKA_ZC. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_hdr]. lia. Qed.

Lemma gz_defrepCA_frame : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.GZ_DEFREP_FRAME_A
                            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_defrepCA.
Proof.
  intros m m' L pv z ds (HA & H) K. exists HA.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SrepFrameAU.srep_defA_hz_frameA _ _ _ hka_zc_hdr_nonneg m m' L HA pv z ds H K).
Qed.

Lemma gz_infrepCA_frame : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.GZ_INFREP_FRAME_A
                            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_infrepCA.
Proof.
  intros m m' L pv z st (HA & H) K. exists HA.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SrepFrameAU.srep_infA_hz_frameA _ _ _ hka_zc_hdr_nonneg m m' L HA pv z st H K).
Qed.

Lemma gz_defrepCA_map : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.GZ_DEFREP_MAP_A
                          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_defrepCA.
Proof.
  intros m L L' pv z ds (HA & H) E. exists HA.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SrepFrameAU.srep_defA_hz_mapA _ _ _ m L L' HA pv z ds H E).
Qed.

Lemma gz_infrepCA_map : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.GZ_INFREP_MAP_A
                          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_infrepCA.
Proof.
  intros m L L' pv z st (HA & H) E. exists HA.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SrepFrameAU.srep_infA_hz_mapA _ _ _ m L L' HA pv z st H E).
Qed.
