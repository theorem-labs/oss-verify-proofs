(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzipLookAvailModel GzipLookAvailImmediateModel GzipLookRawModel
  GzipLookResetInput GzipLookCopyModel GzipAvailModel GzipReadFileErrorModel SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP GzReadCopyDP.
Import ListNotations. Local Open Scope Z_scope.

Lemma entry g :
  ((gz_direct g= -1 \/ gz_junk g=0) /\ (gz_junk g<>0 \/ gz_avail_in g<>0)) \/ GzipLookAvailModel.input_call g.
Proof.
  unfold GzipLookAvailModel.input_call;destruct (Z.eq_dec (gz_junk g) 0),(Z.eq_dec (gz_avail_in g) 0),(Z.eq_dec (gz_direct g) (-1));tauto.
Qed.
Definition short g h:=gz_avail_in h=0 \/ (gz_junk g<>0 /\ gz_again h<>0 /\ gz_avail_in h<4).
Lemma returned g h : 0<=gz_avail_in h ->
  short g h \/ (gz_junk g<>0 /\ GzipLookRawModel.suitable h) \/ GzipLookResetInput.suitable g h.
Proof.
  intros range;unfold short,GzipLookRawModel.suitable,GzipLookResetInput.suitable.
  destruct (Z.eq_dec (gz_avail_in h) 0) as [zero|positive];[tauto|].
  assert (more:0<gz_avail_in h) by lia.
  destruct (Z.eq_dec (gz_junk g) 0) as [zero|scan];[right;right;split;[assumption|contradiction]|].
  destruct (GzipLookCopyModel.recognised h) eqn:header;[tauto|].
  destruct (Z_lt_ge_dec 3 (gz_avail_in h)),(Z.eq_dec (gz_again h) 0);intuition lia.
Qed.
Lemma refill g sys : GzReadM.gz_rhinv g -> 0<gz_size g ->
  GzipLookAvailImmediateModel.immediate g sys \/ (gz_junk g<>0 /\ GzipLookRawModel.raw g sys) \/ GzipLookResetInput.accepted g sys.
Proof.
  intros rh size. pose proof rh as (_ & _ & _ & _ & _ & span & _).
  unfold GzipLookAvailImmediateModel.immediate,GzipLookRawModel.raw,GzipLookResetInput.accepted.
  destruct ((gz_err g=?0)||(gz_err g=? -5))%bool eqn:ok;[|now left].
  apply Bool.orb_true_iff in ok;repeat rewrite Z.eqb_eq in ok.
  destruct (gz_eof g=?0);[|pose proof (returned g g ltac:(lia));unfold short in *;tauto].
  destruct (GzReadM.gz_rhinv_bufs g rh ltac:(lia)) as [[bi [ii input]] _]. rewrite input.
  set (n:=gz_size g-gz_avail_in g);destruct (GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] sys 0) as [[[r got] sy] er] eqn:read.
  assert (choices:GzipAvailModel.accepted r er got \/ (r= -1 /\ GzipReadFileErrorModel.report er got)).
  { destruct (Z_le_gt_dec 0 r) as [nonneg|neg];[left;now left|].
    pose proof (GzReadCopyDP.load_run_neg _ _ _ _ _ _ _ _ _ _ read ltac:(change (0<=n);unfold n;lia) ltac:(lia)) as ->.
    destruct (Z.eq_dec er 11),got as [|byte tail];unfold GzipAvailModel.accepted,GzipReadFileErrorModel.report,SysState.EAGAIN;intuition congruence. }
  destruct choices as [yes|report];[|left;now left].
  set (h:=GzipAvailModel.result_flag (r<?0) g bi ii r got) in *.
  assert (count:gz_avail_in h=gz_avail_in g+Z.of_nat (length got)) by reflexivity.
  destruct (returned g h ltac:(rewrite count;lia)) as [[zero|[scan [retry few]]]|other].
  - left;right;split;[exact yes|left;now rewrite <-count].
  - left;right;split;[exact yes|right;split;[exact scan|]]. change ((if r<?0 then 1 else 0)<>0) in retry.
    destruct (Z.ltb_spec r 0);split;rewrite ?count in *;lia.
  - tauto.
Qed.
