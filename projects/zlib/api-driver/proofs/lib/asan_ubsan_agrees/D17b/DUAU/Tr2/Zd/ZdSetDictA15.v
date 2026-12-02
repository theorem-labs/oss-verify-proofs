From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiBsU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiSdU.
Open Scope Z_scope.

Lemma bsroom_sdA : forall (m : word -> option byte) L HA pv z ds, ZdRepA.srep_defA m L HA pv z ds ->
  ds_strstart ds - ds_block_start ds <= 2^61.
Proof. intros m L HA pv z ds (ds2 & _ & _ & _ & _ & _ & RD). exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiBsU.bsroom_rdi ds z RD). Qed.

Lemma adler_sdA : forall (m : word -> option byte) L HA pv z ds, ZdRepA.srep_defA m L HA pv z ds ->
  ds_wrap ds = 1 -> AdlerModel.adler_canon (zs_adler z).
Proof.
  intros m L HA pv z ds (ds2 & _ & _ & _ & _ & _ & RD) W. destruct RD as (_ & _ & _ & _ & (_ & AC) & _).
  exact (AC W).
Qed.

Theorem deflateSetDictionary_stmtA_okA {rc : runConstT} : ZdStmtA.deflateSetDictionary_stmtA.
Proof. exact (ZdSetDictA14.deflateSetDictionary_stmtA_ok bsroom_sdA adler_sdA ZdRdiSdU.rdi_setdict). Qed.
