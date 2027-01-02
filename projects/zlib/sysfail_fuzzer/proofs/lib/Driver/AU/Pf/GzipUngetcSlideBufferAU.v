(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcCellsA.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation buffer := GzLeafStateAU.buf_okA.

Lemma source (m:word->option byte) L bid data a (w n:nat) :
  length data=w -> (n<=w)%nat -> buffer m L (Some (bid,data)) a 0 (Z.of_nat n) ->
  exists bytes, length bytes=w /\ rw_cells psegsAUS m a [CB w bytes] /\ firstn n bytes=zbytes (firstn n data).
Proof.
  intros width fits (_ & _ & _ & (pre & tail & cells) & _).
  pose proof (proj1 (proj1 cells)) as wf. cbn [cells_wf cell_wf] in wf.
  destruct wf as (pre_len & live_len & tail_len & _).
  destruct pre as [|x pre];[|cbn in pre_len;lia].
  unfold gz_slice in cells,live_len. rewrite !Z.sub_0_r,!Nat2Z.id in cells,live_len. cbn [Z.to_nat skipn] in cells,live_len. rewrite Nat2Z.id in tail_len.
  change (length (zbytes (firstn n data)) = n) in live_len.
  change (rw_cells psegsAUS m a [CB 0 [];CB n (zbytes (firstn n data));CB (length data-n) tail]) in cells.
  exists (zbytes (firstn n data) ++ tail).
  split;[rewrite length_app;lia|]. split.
  - pose proof (GzUngetcCellsA.gzua_cells_flat _ _ _ _ cells) as whole.
    cbn [cells_bytes cells_size cbytes csize app] in whole;rewrite app_nil_r in whole.
    replace (0 + (n + (length data - n + 0)))%nat with w in whole by lia.
    exact whole.
  - rewrite firstn_app,live_len,Nat.sub_diag,firstn_O,app_nil_r. apply firstn_all2;lia.
Qed.

Theorem represented (m m':word->option byte) L g bid data a bytes (w n:nat) :
  gz_mode g=GZ_READ -> gz_next g=0 -> 0<gz_have g<2*gz_size g -> gz_out g=Some (bid,data) ->
  gz_have g=Z.of_nat n -> 2*gz_size g=Z.of_nat w -> length data=w -> length bytes=w ->
  buffer m L (gz_out g) a (fst (gz_out_live g)) (snd (gz_out_live g)) ->
  firstn n bytes=zbytes (firstn n data) ->
  rw_cells psegsAUS m' a [CB w (firstn (w-n) bytes ++ firstn n bytes)] ->
  GzLeafStateAU.blk_shA m' a (Z.of_nat w) ->
  buffer m' L (gz_out (GzRdOpsM.gz_slide g)) a (fst (gz_out_live (GzRdOpsM.gz_slide g))) (snd (gz_out_live (GzRdOpsM.gz_slide g))).
Proof.
  intros mode offset count stored have cap width length_bytes before live after shadow.
  rewrite stored in before. destruct before as (block & _).
  assert (interval:gz_out_live (GzRdOpsM.gz_slide g)=(Z.of_nat w-Z.of_nat n,Z.of_nat w)).
  { unfold gz_out_live. change (gz_mode (GzRdOpsM.gz_slide g)) with (gz_mode g).
    rewrite GzUngetcRepP.slide_next,GzUngetcRepP.slide_have,mode,Z.eqb_refl,have,cap.
    rewrite (proj2 (Z.ltb_lt 0 (Z.of_nat n)) ltac:(lia));f_equal;lia. }
  rewrite interval,GzUngetcInvP.slide_out,stored;cbn [fst snd].
  set (slid:=GzUngetcInvP.slide_list (2*gz_size g) (gz_have g) data).
  assert (len:length slid=w) by (pose proof (GzUngetcInvP.slide_list_len (2*gz_size g) (gz_have g) data ltac:(lia) ltac:(lia));unfold slid;lia).
  change (buffer m' L (Some (bid,slid)) a (Z.of_nat w-Z.of_nat n) (Z.of_nat w)).
  unfold GzLeafStateAU.buf_okA;rewrite len,width in *. split;[exact block|]. split;[lia|]. split;[lia|]. split;[|exact shadow].
  exists (firstn (w-n) bytes),[]. unfold slid;rewrite <-cap,<-have,GzUngetcRepP.slice_slide by lia.
  rewrite have,Nat2Z.id,<-live. eapply GzUngetcCellsA.gzua_cells_rebytes;[exact after| |].
  - cbn [cells_wf cell_wf length]. rewrite !length_firstn. repeat split;lia.
  - cbn [cells_bytes cbytes app]. now rewrite !app_nil_r.
Qed.
