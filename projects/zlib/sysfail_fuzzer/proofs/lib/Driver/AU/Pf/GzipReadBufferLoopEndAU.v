(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileRetryModel GzGrowS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzStateAU GzWriteSAU GzRepsCAU GzReadSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadAtEofHandleAU GzipReadBufferLoopFrameAU
  GzipGetcCallerAU GzipGetcInvokeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcFrameA GzipReadAtEofModel.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.

Module Frame := GzipReadBufferLoopFrameAU.



Local Notation io := AddrAUS.d_sc_io.
Local Notation lm d lib := (bmapA (DState.d_blocks d) lib).
Local Notation wz := (Z_to_bv 64).
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation rep := (GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation count xs := (Z.of_nat (length xs)).

Lemma field m p cs n cell : rw_cells psegsAUS m p cs -> cell_at cs n = Some cell ->
  rw_cells psegsAUS m (p+Z.of_nat n) [cell].
Proof.
  intros whole part. destruct (cell_at_split _ _ _ cell part) as (prefix & suffix & -> & len & _).
  rewrite <- len. apply GzUngetcFrameA.gzua_cells_take with (cs2:=suffix).
  exact (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ whole).
Qed.

Lemma fields m map p g :
  rep m map p g -> gz_mode g=GZ_READ ->
  rw_cells psegsAUS m p [C4 (wz (gz_have g))] /\
  rw_cells psegsAUS m (p+88) [C4 (wz (gz_eof g))] /\ rw_cells psegsAUS m (p+92) [C4 (wz (gz_past g))] /\
  rw_cells psegsAUS m (p+72) [C4 (wz (gz_how g))] /\ rw_cells psegsAUS m (p+120) [C4 (wz (gz_err g))] /\
  rw_cells psegsAUS m (p+144) [C4 (wz (gz_avail_in g))] /\ gz_s32 (gz_eof g) /\ gz_s32 (gz_how g) /\ gz_s32 (gz_err g).
Proof.
  intros (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad & pad2 & zr1 & zr2 &
    self & cells & _ & _ & _ & _ & ranges & _) mode.
  assert (read:GzStateP.gz_rd g=true) by (unfold GzStateP.gz_rd;rewrite mode,Z.eqb_refl;reflexivity).
  split.
  - replace p with (p+Z.of_nat 0) at 1 by lia. exact (field m p _ 0%nat _ cells eq_refl).
  - pose proof (field m p _ 88%nat _ cells eq_refl) as eof.
    change (rw_cells psegsAUS m (p+88) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef))]) in eof;rewrite read in eof.
    pose proof (field m p _ 72%nat _ cells eq_refl) as how.
    change (rw_cells psegsAUS m (p+72) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw))]) in how;rewrite read in how.
    split;[exact eof|]. split;[exact (field m p _ 92%nat _ cells eq_refl)|].
    split;[exact how|]. split;[exact (field m p _ 120%nat _ cells eq_refl)|].
    split;[exact (field m p _ 144%nat _ cells eq_refl)|].
    destruct ranges as (_ & _ & _ & _ & _ & _ & _ & _ & how' & _ & _ & eof' & _ & _ & _ & _ & _ & _ & err' & _).
    exact (conj eof' (conj how' err')).
Qed.

Lemma restore_past {rc:runConstT} (keep:bool) resv D T L R m final st d lb lib fk ra sp tp fc lo B p g :
  4368<=D -> GzipGetcCallerAU.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  handle m d lib p g -> gz_mode g=GZ_READ -> munch [(p+92,p+96)] m final -> wmono psegsAUS m final ->
  rw_cells psegsAUS final (p+92) [C4 (wz (if keep then gz_past g else 1))] ->
  handle final d lib p (if keep then g else gz_set_past 1 g).
Proof.
  intros depth parent hand mode changed wm field.
  destruct (Frame.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g depth parent hand)
    as (above & upper & floor & stack & owned).
  set (past:=if keep then gz_past g else 1) in *.
  assert (result:(if keep then g else gz_set_past 1 g)=gz_set_past past g)
    by (unfold past;destruct (keep);[destruct g|];reflexivity). rewrite result.
  pose proof ((proj1 (proj2 (proj1 hand))) mode) as (rh & laws).
  pose proof rh as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & bit & _).
  assert (flag:past=0 \/ past=1) by (unfold past;destruct (keep);[exact bit|now right]).
  split;[|exact (proj2 hand)]. split;[|split].
  - eapply GzipReadAtEofHandleAU.represented_past with (sp:=bv_unsigned sp)(lo:=lo)(m:=m);
      first [eassumption|exact (proj1 (proj1 hand))|unfold gz_s32;lia|idtac].
    all: try solve [assert (0<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity);lia].
    eapply munch_weaken;[|exact changed]. intros a away;cbn [outside] in *;tauto.
  - intros _. split;[|exact laws]. eapply (proj1 (GzGrowS_proof.rhinvE_past _ _ (conj rh (GzipGetcInvokeAU.msgok m d lib p g hand)) flag)).
  - intros write. change (gz_mode g=GZ_WRITE) in write;rewrite mode in write;discriminate.
Qed.
