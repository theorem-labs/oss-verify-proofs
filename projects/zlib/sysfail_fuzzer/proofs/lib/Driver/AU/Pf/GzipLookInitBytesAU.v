(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFacts GzReadRunPf GzipLookCopyModel GzipAvailModel
  GzipLookResetInput GzipLookRawModel SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitCellsAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation count data:=(Z.of_nat (length data)).
Definition first (matches:bool) g sys:=
  (gz_err g=0 \/ gz_err g= -5) /\ gz_eof g=0 /\
  let n:=gz_want g in let '(r,data,_,er):=GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] sys 0 in
  GzipAvailModel.accepted r er data /\ 0<count data<=n /\ (3<count data \/ 0<=r) /\
    ((3<?count data) && GzReadM.gz_magic4 data)%bool=matches.

Lemma received g bi fi bo fo sm r data :
  let h:=GzipLookInitCellsAU.state g bi fi bo fo sm in
  let ii:=GzReadM.init_bytes fi (gz_want g) in let after:=GzipAvailModel.result_flag (r<?0) h bi ii r data in
  0<count data<=gz_want g ->
  gz_avail_in after=count data /\ gz_again after=(if r<?0 then 1 else 0) /\ GzReadM.gz_in_bytes after=data.
Proof.
  intros h ii after len. split;[reflexivity|]. split;[reflexivity|].
  change (firstn (Z.to_nat (count data)) (GzReadM.write_at ii 0 data)=data). rewrite Nat2Z.id.
  assert (room:(0+length data<=length ii)%nat) by
    (pose proof (GzReadRunPf.init_bytes_len fi (gz_want g) ltac:(lia));unfold ii;lia).
  rewrite GzReadFacts.write_at_eq by exact room.
  change (firstn (length data) (data++skipn (length data) ii)=data);apply firstn_app_exact.
Qed.

Lemma selects matches g sys bi fi bo fo sm :
  let h:=GzipLookInitCellsAU.state g bi fi bo fo sm in
  first matches g sys -> if matches then GzipLookResetInput.accepted h sys else GzipLookRawModel.raw h sys.
Proof.
  intros h [errors [eof choice]]. cbv zeta in choice. set (n:=gz_want g) in *.
  destruct (GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] sys 0) as [[[r data] sy] er] eqn:got.
  destruct choice as (accepted & len & retry & header).
  pose proof (received g bi fi bo fo sm r data len) as (amount & again & bytes).
  set (ii:=GzReadM.init_bytes fi n) in *. set (after:=GzipAvailModel.result_flag (r<?0) h bi ii r data) in *.
  assert (picked:GzipLookCopyModel.recognised after=matches).
  { unfold GzipLookCopyModel.recognised;now rewrite amount,bytes. }
  destruct matches.
  - split;[exact errors|].
    change (gz_eof h) with (gz_eof g);rewrite eof;cbn [Z.eqb].
    change (gz_size h-gz_avail_in h) with (n-0);rewrite Z.sub_0_r.
    change (gz_fd h) with (gz_fd g);rewrite got. split;[exact accepted|].
    split;[exact (proj1 len)|intros;exact picked].
  - split;[exact errors|].
    change (gz_eof h) with (gz_eof g);rewrite eof;cbn [Z.eqb].
    change (gz_size h-gz_avail_in h) with (n-0);rewrite Z.sub_0_r.
    change (gz_fd h) with (gz_fd g);rewrite got. split;[exact accepted|].
    change (GzipLookRawModel.suitable after). split;[exact (proj1 len)|]. split;[|exact picked].
    destruct retry as [enough|complete];[left;exact enough|right;rewrite again,(proj2 (Z.ltb_ge _ _) complete);reflexivity].
Qed.
