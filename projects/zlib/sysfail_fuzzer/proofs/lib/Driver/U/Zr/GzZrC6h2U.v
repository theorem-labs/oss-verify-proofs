(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.

Lemma buf_head_rw : forall (m : mem) (L : N -> option block) (b : N) (s : list Z) (ia n : Z),
  buf_ok PS m L (Some (b, s)) ia 0 0 -> 0 <= n <= zlen s ->
  exists junk, rw_cells PS m ia [CB (Z.to_nat n) junk].
Proof.
  intros m L b s ia n (_ & _ & _ & j1 & j2 & Hc) Hn. unfold zlen in Hn.
  apply GzZrC2U.rw_cells_cb3 in Hc. destruct Hc as ((L1 & _ & L3) & Hb & Hw).
  assert (Ej1 : j1 = []) by (apply length_zero_iff_nil; rewrite L1; reflexivity). subst j1.
  assert (Esl : gz_slice s 0 0 = []) by reflexivity. rewrite Esl in Hb. cbn [zbytes map app] in Hb.
  exists (firstn (Z.to_nat n) j2). apply GzZrC2U.rw_cells_cb1.
  split; [rewrite firstn_length; lia|]. split.
  - rewrite <- (firstn_skipn (Z.to_nat n) j2) in Hb. apply bytes_at_app in Hb. exact (proj1 Hb).
  - apply (wr_at_sub PS m ia _ ia _ Hw); lia.
Qed.
