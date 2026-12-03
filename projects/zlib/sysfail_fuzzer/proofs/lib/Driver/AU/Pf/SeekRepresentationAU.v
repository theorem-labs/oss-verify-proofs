(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzqS GzReadM GzBoundS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzHinvMsgP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg GzHinvMsgAU GzStateAU GzRepsCAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
Import ListNotations GzStateS.
Local Open Scope Z_scope.
Local Notation gd:=GzRepsCAU.gz_defrepCA.
Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation rh:=GzRhinvCAU.gz_rhinvCA.
Local Notation wh:=(GzCallAU.gz_whinvA DAUSImg.psegsAUS).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzResetOI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A50_proof.

Lemma handle m m' L L' p g off whence g' :
  SU_A50_proof.seek_out50 g off whence g' -> GzStateAU.gz_handle_invA gd gi rh wh m L p g ->
  GzStateAU.gzrepA gd gi m' L' p g' -> (gz_mode g'=GZ_READ -> GzReadM.gz_rhinv g') ->
  (gz_mode g'=GZ_WRITE -> gz_have g'=0 /\ wh m' L' p g') ->
  GzStateAU.gz_handle_invA gd gi rh wh m' L' p g'.
Proof.
  intros O (_ & R & _) REP RD WR. split;[exact REP|]. split;[|exact WR].
  intros M. pose proof (SU_A50_proof.seek_mode50 _ _ _ _ O) as ME.
  destruct (R (eq_trans (eq_sym ME) M)) as (_ & WQ & UI & WB & CP).
  split;[exact (RD M)|]. destruct O as [->|[(disp & pos & _ & ->)|[(pos & _ & ->)|(pos & _ & ->)]]].
  - tauto.
  - exact (conj (GzResetOI.gz_seek_copy_WQ g pos WQ) (conj (GzResetOI.gz_seek_copy_GzUI g pos UI)
      (conj (GzResetOI.gz_seek_copy_GzWB g pos WB) (GzResetOI.gz_seek_copy_copy0 g pos)))).
  - exact (conj (GzResetOI.gz_seek_tail_WQ g pos WQ) (conj (GzResetOI.gz_seek_tail_GzUI g pos UI)
      (conj (GzResetOI.gz_seek_tail_GzWB g pos WB) (GzResetOI.gz_seek_tail_copy0 g pos CP)))).
  - exact (conj (GzResetOI.gz_seek_tail_WQ _ pos (GzResetOI.gz_reset_m_WQ g WQ))
      (conj (GzResetOI.gz_seek_tail_GzUI _ pos (GzResetOI.gz_reset_m_GzUI g UI))
      (conj (GzResetOI.gz_seek_tail_GzWB _ pos (GzResetOI.gz_reset_m_GzWB g WB)) (GzResetOI.gz_seek_tail_copy0 _ pos (GzResetOI.gz_reset_m_copy0 g))))).
Qed.
