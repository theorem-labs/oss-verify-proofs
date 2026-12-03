(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate InflateSync ZApiInst ZSyncInst.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the 1.4 sync with both free arms removed *)
Definition sync_pure (s : inflate_state) (zc : ZCall) : inflate_state * ZRet :=
  let z := zc_strm zc in
  let input := zc_input zc in
  if Z.eqb (zlength input) 0 && Z.ltb (is_bits s) 8 then (s, mkZRet 0 [] z Z_BUF_ERROR)
  else
    let s := sync_enter s in
    let '(got, len) := syncsearch (is_have s) input in
    let s := iset_have s got in
    let z := zs_set_total_in (wrap64 (zs_total_in z + len)) z in
    if negb (Z.eqb (is_have s) 4) then (s, mkZRet len [] z Z_DATA_ERROR)
    else
      let flags := is_flags s in
      let in_ := zs_total_in z in
      let out := zs_total_out z in
      let '(s, z, _) := inflateReset_tail ivar_ref (iset_wrap s (is_reqwrap s)) z in
      let z := zs_set_total_in in_ (zs_set_total_out out z) in
      let s := iset_flags s flags in
      let s := if Z.eqb flags (-1) then iset_wrap s 0 else iset_wrap s (Z.land (is_wrap s) (Z.lnot 4)) in
      (iset_mode s TYPE, mkZRet len [] z Z_OK).

Lemma sync_drain_keep : forall n s acc,
  is_mode (fst (sync_drain n s acc)) = is_mode s /\ is_wbits (fst (sync_drain n s acc)) = is_wbits s
  /\ is_reqbits (fst (sync_drain n s acc)) = is_reqbits s /\ is_window_blk (fst (sync_drain n s acc)) = is_window_blk s.
Proof.
  induction n as [|n IH]; intros s acc; cbn [sync_drain]; [repeat split; reflexivity|].
  destruct (8 <=? is_bits s); [|repeat split; reflexivity].
  match goal with |- context [sync_drain n ?s1 ?a1] => destruct (IH s1 a1) as (A & B & C & D); rewrite A, B, C, D end.
  repeat split; reflexivity.
Qed.

Lemma sync_enter_keep : forall s,
  (is_mode (sync_enter s) = SYNC \/ is_mode (sync_enter s) = is_mode s)
  /\ is_wbits (sync_enter s) = is_wbits s /\ is_reqbits (sync_enter s) = is_reqbits s
  /\ is_window_blk (sync_enter s) = is_window_blk s.
Proof.
  intros s. unfold sync_enter. destruct (negb (is_mode s =? SYNC)); [|repeat split; [right|..]; reflexivity].
  cbv zeta.
  match goal with |- context [sync_drain ?n ?s1 ?a] =>
    pose proof (sync_drain_keep n s1 a) as K; destruct (sync_drain n s1 a) as [s2 buf] end.
  cbn [fst] in K. destruct K as (KM & KW & KR & KB).
  destruct (syncsearch (is_have (iset_have s2 0)) buf) as [got nx].
  cbn [is_mode is_wbits is_reqbits is_window_blk iset_have iset_bits iset_hold iset_mode] in *.
  rewrite KM, KW, KR, KB. repeat split; [left|..]; reflexivity.
Qed.

Lemma inflateSync_p_pure : forall s zc, inflateStateCheck s = false -> is_wbits s = is_reqbits s -> is_wbits s <> 0 ->
  inflateSync_p s zc = sync_pure s zc.
Proof.
  intros s zc Hc Hw H0. unfold inflateSync_p, inflateSync_m, sync_pure. rewrite Hc.
  destruct (Z.eqb (zlength (zc_input zc)) 0 && Z.ltb (is_bits s) 8); [reflexivity|].
  destruct (sync_enter_keep s) as (KM & KW & KR & KB).
  set (s1 := sync_enter s) in *. clearbody s1.
  destruct (syncsearch (is_have s1) (zc_input zc)) as [got len].
  destruct (negb (is_have (iset_have s1 got) =? 4)); [reflexivity|].
  assert (C1 : inflateStateCheck (iset_have s1 got) = false).
  { unfold inflateStateCheck in *. cbn [is_mode iset_have]. destruct KM as [KM|KM]; rewrite KM; [reflexivity| exact Hc]. }
  unfold inflateReset. rewrite C1.
  assert (EW : (is_wbits (iset_have s1 got) =? is_reqbits (iset_have s1 got)) = true).
  { cbn [is_wbits is_reqbits iset_have]. rewrite KW, KR, Hw. apply Z.eqb_refl. }
  abstract (rewrite EW; cbn [negb]; unfold sbind, sret; cbn [mbind fst snd];
  destruct (inflateReset_tail ivar_ref (iset_wrap (iset_have s1 got) (is_reqwrap (iset_have s1 got)))
              (zs_set_total_in (wrap64 (zs_total_in (zc_strm zc) + len)) (zc_strm zc))) as [[s3 z3] rc3] eqn:ET;
  unfold inflateReset_tail, inflateResetKeep in ET;
  set (sw := iset_wrap (iset_have s1 got) (is_reqwrap (iset_have s1 got))) in ET;
  assert (C2 : inflateStateCheck sw = false) by exact C1; rewrite C2 in ET;
  assert (C3 : inflateStateCheck (iset_wnext (iset_whave (iset_wsize sw 0) 0) 0) = false) by exact C1; rewrite C3 in ET;
  injection ET; intros E3 E2 E1; subst s3 z3 rc3; unfold sw in *; clear sw C2 C3;
  unfold auxp in *; destruct (iv_aux ivar_ref); destruct (is_flags (iset_have s1 got) =? -1);
    cbn [is_wbits iset_wrap iset_flags iset_mode iset_have iset_last iset_havedict iset_head iset_hold iset_bits
         iset_next iset_distcode iset_lencode iset_total iset_wnext iset_whave iset_wsize iset_dmax iset_sane iset_back];
    rewrite KW; (destruct (is_wbits s =? 0) eqn:E0; [apply Z.eqb_eq in E0; contradiction|]);
    unfold sret; cbn [mbind fst snd]; reflexivity).
Qed.

