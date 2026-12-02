(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGetsM GzReadM GzReadRun GzReadRunL
  GzBoundS GzRdOpsMF SysState GzipBufferedGets GzipGetsFileLoop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_model gzgets_siteP_loop
  gzgets_siteP_inv gzgets_siteP_runW.
Import ListNotations. Local Open Scope Z_scope.
Module M := gzgets_siteP_model.
Module L := gzgets_siteP_loop.
Module B := GzipBufferedGets.
Local Notation count bs := (Z.of_nat (length bs)).

Lemma empty f n passes left acc g h (failed:bool) hk gh :
  gz_have g=0 -> gz_have h=0 -> 1<n ->
  M.gm_kround f n passes left acc g (if failed then -1 else 0,h) hk gh =
    Prog.MRet ((GzipGetsFileLoop.terminated_line acc,if failed then h else gz_set_past 1 h),gh).
Proof.
  intros before after width. unfold M.gm_kround. rewrite before,after.
  destruct failed,acc;unfold ZIface.sbind,ZIface.sret,M.gm_gtail;cbn [fst snd Nat.eqb length andb Prog.mbind];
    try rewrite (proj2 (Z.ltb_lt 1 n) width);reflexivity.
Qed.

Lemma positive f n passes left acc g h code hk gh :
  GzReadM.gz_rhinv h -> 0<gz_have h -> 0<left ->
  let chunk:=B.chunk h left in let line:=B.line chunk in let k:=count line in
  M.gm_kround f n passes left acc g (code,h) hk gh =
  if GzipGetsFileLoop.stopped left h then
     Prog.MRet ((Some ((acc++line)++[0]),GzGetsM.gz_x_consume k h),gh)
  else L.LM f n passes (left-gz_have h) (acc++chunk) (GzGetsM.gz_x_consume (gz_have h) h) hk gh.
Proof.
  intros rh have room chunk line k.
  pose proof (B.copy_window h left rh have room) as [size [_ index]]. fold chunk line k in size,index.
  pose proof (B.line_prefix chunk) as prefix. fold line in prefix.
  assert (take:firstn (Z.to_nat k) chunk=line) by (unfold k;now rewrite Nat2Z.id).
  assert (used: (length (acc++line)=?0)%nat=false).
  { apply Nat.eqb_neq. rewrite length_app;unfold k in size;lia. }
  unfold M.gm_kround. rewrite (proj2 (Z.eqb_neq (gz_have h) 0) ltac:(lia)),andb_false_r. fold (B.chunk h left). fold chunk.
  unfold GzipGetsFileLoop.stopped;fold chunk.
  destruct (GzGetsM.eol_index chunk 0) as [i|] eqn:indexed.
  - replace (i+1) with k by lia. rewrite !orb_true_r. rewrite take.
    unfold ZIface.sbind,ZIface.sret;cbn [Prog.mbind]. unfold M.gm_gtail. cbn [fst snd]. rewrite used. reflexivity.
  - pose proof (B.scan chunk 0) as test;rewrite indexed in test. destruct test as [whole _];fold line in whole.
    rewrite <-index. rewrite take. rewrite orb_false_r.
    destruct (Z.leb_spec left (gz_have h)) as [last|more].
    + rewrite Z.min_r in index by lia. rewrite <-index,Z.sub_diag,Z.eqb_refl.
      unfold ZIface.sbind,ZIface.sret;cbn [Prog.mbind]. unfold M.gm_gtail. cbn [fst snd]. rewrite used;reflexivity.
    + rewrite Z.min_l in index by lia. rewrite (proj2 (Z.eqb_neq (left-k) 0) ltac:(lia)).
      rewrite whole,index. reflexivity.
Qed.

Lemma budget g h code kept tick T :
  M.gm_PDR g (code,h) kept -> tick<=GzReadRunL.gz_fetch_nL g (code,h) ->
  0<gz_have h -> GzReadRunL.gz_psiL g+9<=T ->
  GzReadRunL.gz_psiL (GzGetsM.gz_x_consume (gz_have h) h)+9<=T-tick.
Proof.
  intros (_ & _ & at_end & _) paid remaining enough.
  assert (live:GzReadRun.gz_exitR (code,h)=false).
  { unfold GzReadRun.gz_exitR;cbn [fst snd]. rewrite (proj2 (Z.eqb_neq (gz_have h) 0) ltac:(lia)),andb_false_r;reflexivity. }
  assert (charge:GzReadRun.gz_chg g=0).
  { unfold GzReadRun.gz_chg. destruct (GzReadRun.gz_atE g);[|now rewrite andb_false_r].
    destruct (gz_how g=?GZIP) eqn:kind;[|now rewrite andb_false_r].
    apply Z.eqb_eq in kind. specialize (at_end eq_refl ltac:(rewrite kind;discriminate)). cbn [snd] in at_end;lia. }
  unfold GzReadRunL.gz_fetch_nL in paid. rewrite live,charge in paid;cbn [snd] in paid.
  rewrite gzgets_siteP_runW.gzs43_psiL_consume;lia.
Qed.

Lemma drain_position h left :
  GzReadM.gz_rhinv h ->
  0<=gz_pos h+gz_have h -> gz_pos h+left<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> 0<gz_have h<left ->
  let next:=GzGetsM.gz_x_consume (gz_have h) h in
  0<=gz_pos next /\ gz_pos next+(left-gz_have h)<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP /\
  gz_size next<>0.
Proof.
  intros rh low bound remain next.
  destruct rh as (_ & _ & _ & _ & avail & _). specialize (avail (proj1 remain)).
  change (0<=SysState.s64 (gz_pos h+gz_have h) /\
    SysState.s64 (gz_pos h+gz_have h)+(left-gz_have h)<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP /\ gz_size h<>0).
  rewrite GzRdOpsMF.s64_id by (unfold GzBoundS.GZ_BND,GzBoundS.GZ_STEP in bound;lia). lia.
Qed.

Lemma drained g h left :
  GzReadM.gz_rhinv h -> gz_pos h=gz_pos g -> gz_skip h=0 ->
  0<=gz_pos g -> gz_pos g+left<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> 0<gz_have h<left ->
  let next:=GzGetsM.gz_x_consume (gz_have h) h in
  0<=gz_pos next /\ gz_pos next+(left-gz_have h)<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP /\
  gz_size next<>0.
Proof.
  intros rh same skip low bound remaining. eapply drain_position;try eassumption;lia.
Qed.
