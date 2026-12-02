(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPfA GzCompPf7A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipCompEntryA.
Import ListNotations.
Local Open Scope Z_scope.

Lemma saved m sp (j1 : list byte) (w128 : word) (j2 : list byte) (w160 w168 w176 : word)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)  :
  rw_cells psegsAS m (sp - 288) (gzc_frameD j1 w128 j2 w160 w168 w176 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
  rw_cells psegsAS m (sp - 120) [C8 w168] /\
  exists junk, rw_cells psegsAS m (sp - 288) (gzc_frame junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
Proof.
  intros frame. split.
  - pose proof (GzipCompEntryA.gzcm_cells_nthA psegsAS m _ _ 4 frame ltac:(cbn; lia)) as slot.
    change (rw_cells psegsAS m (sp - 288 + 168) [C8 w168]) in slot.
    replace (sp - 120) with (sp - 288 + 168) by ring. exact slot.
  - eexists. exact (rw_cells_merge psegsAS m _ [] [CB 128 j1; C8 w128; CB 24 j2; C8 w160; C8 w168; C8 w176] [C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] frame).
Qed.
