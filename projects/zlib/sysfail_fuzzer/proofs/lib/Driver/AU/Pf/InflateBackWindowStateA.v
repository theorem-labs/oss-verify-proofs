(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA LibRepInstA ZtRepA GzRepsCAU GzRepsCFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflateBackStmtA ZiRepA ZiRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateBackWindowA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate aptr zt zobj).
Lemma target_window (d : DS) w : ZtInvU.ztinv d -> arr_len w = InflateBackStmtA.WIN_A ->
  (forall j, 0 <= arr_get w j < 256) -> ZtInvU.ztinv (sd_t d (zt_set_win (d_t d) w)).
Proof.
  intros (hf & ib & dg & ih & iv & fit & xl & hr & ic & _ & dh & gz & errno) length bytes.
  exact (conj hf (conj ib (conj dg (conj ih (conj iv (conj fit (conj xl (conj hr
       (conj ic (conj (conj length bytes) (conj dh (conj gz errno)))))))))))).
Qed.

Lemma replace_window m m' (d : DS) ps la lbl ha la0 p4 a4 b3 b2 b1 w :
  LibRepFullA.librepFullAH ha m d ps la lbl ->
  la = la0 ++ [(p4,a4,32784);b3;b2;b1] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= a4 ->
  arr_len w = InflateBackStmtA.WIN_A -> (forall j, 0 <= arr_get w j < 256) ->
  rw_cells psegsAUS m' (a4+16) [CB (Z.to_nat InflateBackStmtA.WIN_A) (to_bytes (arr_slice w 0 InflateBackStmtA.WIN_A))] ->
  LibRepA.statics_cellsA m' -> LibRepA.fa_ready1A m' ->
  LibRepA.keepsA m m' (fun x => ZtRepA.tfpA (d_t d) la ha x /\ ~(a4+16<=x<a4+16+InflateBackStmtA.WIN_A)) ->
  (forall i, (i < 16)%nat -> LibRepA.keepsA m m' (LibRepA.slot_fpA (LibRepA.bmapA (d_blocks d) lbl)
       (nth i ps 0) (nth i (d_h d) DslState.h_empty))) ->
  LibRepFullA.librepFullAH ha m' (sd_t d (zt_set_win (d_t d) w)) ps la lbl.
Proof.
  intros (_ & (rep & slots) & blocks & perm & apart & arena & hl & pl & words & target & ba)
         layout lo length bytes win globals ready kept saved.
  split; [exact (conj globals ready)|]. split.
  - split.
    + eapply InflateBackWindowA.trepA_win_set_ok; eassumption.
    + intros i within. eapply LibRepAP.slot_repA_frame; first [exact (slots i within)|exact (saved i within)|exact ZdRepLawsA.srep_defA_frame|exact ZiRepLawsA.srep_infA_frame
          |exact GzRepsCFrameAU.gz_defrepCA_frame|exact GzRepsCFrameAU.gz_infrepCA_frame|exact GzRhinvCAU.gz_rhinv_frame_CA
          |exact GzRepsCFrameAU.gz_defrepCA_map|exact GzRepsCFrameAU.gz_infrepCA_map|exact GzRhinvCAU.gz_rhinv_map_CA].
  - split; [exact blocks|]. split; [exact perm|]. split; [exact apart|].
    split; [exact arena|]. split; [exact hl|]. split; [exact pl|]. split; [exact words|].
    split; [now apply target_window|exact ba].
Qed.
