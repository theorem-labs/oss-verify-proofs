(*                        (              ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/Zd/ZdSetDictA15.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/DUA/Zd/ZdSetDictA15.v (0 replay lines;
   BYTECMP: the zlib functions of api-driver.asan are RELOC-UB, same size as 11-15), then            's substall
   hand rows (declines_a1's real rows),            and           ; the 11-15 AddrA sums are kept as written.
   No hand rows (declines_a1: none). Same names. *)
(*         (ASan deflate, arm 6's two open premises;           item 2): ZdSetDictA14.deflateSetDictionary_stmtA_ok's
   Section hypotheses discharged, so SETDICT holds for srep_defA with none left:
   - BS_ROOM_SDA from srep_defA's dsk_rdi by             's ZdRdiBsU.bsroom_rdi (U's bsroom_U, word for word at A);
   - ADLER_SDA from dsk_rdi's r_dadler2 (U's ZdRdiProjU.adler_U, at A);
   - RDI_SDA is        's ZdRdiSdU.rdi_setdict (laid, closed).
   bsroom_sdA also has the text of ZdParamsA14's BS_ROOM_PA. NEW. *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdStmtA ZdSetDictA14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdRdiBsU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiSdU.
Open Scope Z_scope.

(** BS_ROOM_SDA: a represented state's strstart - block_start fits (DI's coverage, or DIG's normalized twin) *)
Lemma bsroom_sdA : forall (m : word -> option byte) L HA pv z ds, ZdRepA.srep_defA m L HA pv z ds ->
  ds_strstart ds - ds_block_start ds <= 2^61.
Proof. intros m L HA pv z ds (ds2 & _ & _ & _ & _ & _ & RD). exact (ZdRdiBsU.bsroom_rdi ds z RD). Qed.

(** ADLER_SDA: at wrap 1 the stream's adler is canonical (dsk_rdi's r_dadler2) *)
Lemma adler_sdA : forall (m : word -> option byte) L HA pv z ds, ZdRepA.srep_defA m L HA pv z ds ->
  ds_wrap ds = 1 -> AdlerModel.adler_canon (zs_adler z).
Proof.
  intros m L HA pv z ds (ds2 & _ & _ & _ & _ & _ & RD) W. destruct RD as (_ & _ & _ & _ & (_ & AC) & _).
  exact (AC W).
Qed.

(** SETDICT for srep_defA, no hypotheses *)
Theorem deflateSetDictionary_stmtA_okA {rc : runConstT} : ZdStmtA.deflateSetDictionary_stmtA.
Proof. exact (ZdSetDictA14.deflateSetDictionary_stmtA_ok bsroom_sdA adler_sdA ZdRdiSdU.rdi_setdict). Qed.
