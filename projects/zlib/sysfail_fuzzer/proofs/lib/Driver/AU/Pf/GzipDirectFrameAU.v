(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPfAU GzCompPf5AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipCompEntryAU.
Import ListNotations.
Local Open Scope Z_scope.

Lemma saved m sp (j1 : list byte) (w120 w128 : word) (j2 : list byte) (w144 w152 w160 : word)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)  :
  rw_cells psegsAUS m (sp - 272) (gzc_frameD j1 w120 w128 j2 w144 w152 w160 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
  rw_cells psegsAUS m (sp - 120) [C8 w152] /\
  exists junk, rw_cells psegsAUS m (sp - 272) (gzc_frame junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
Proof.
  intros frame. split.
  - pose proof (GzipCompEntryAU.gzcm_cells_nthAU psegsAUS m _ _ 5 frame ltac:(cbn; lia)) as slot.
    change (rw_cells psegsAUS m (sp - 272 + 152) [C8 w152]) in slot.
    replace (sp - 120) with (sp - 272 + 152) by ring. exact slot.
  - eexists. exact (rw_cells_merge psegsAUS m _ [] [CB 120 j1; C8 w120; C8 w128; CB 8 j2; C8 w144; C8 w152; C8 w160] [C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] frame).
Qed.
