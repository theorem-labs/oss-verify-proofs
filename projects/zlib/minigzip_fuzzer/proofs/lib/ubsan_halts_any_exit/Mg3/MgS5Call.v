(** * Mg3.MgS5Call — the facts of one S5 deflate call gzio makes, at gz-deflate-arms' invariant (       , minigzip S3,
      2026-11-03)

    [s5_call_facts]: GzW/DSpecsI's and GzDA/Br_dpq's facts about [deflate_core] (the ones GzW/DSpecs takes as section
    hypotheses: CORE, RC4, NO_SE, ALL_IN, BUF_ERR, LIVE, FIN_ALL_IN), stated for [MgS5Sess.s5_call] on a byte input:
    the invariant is kept, the count used and the output fit, the return code is one of four, and a call that left
    room used all its input. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_qz Br_dpq.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DSpecsI.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS5Sess.
Import ListNotations.
Open Scope Z_scope.

Lemma zlength_map_mod : forall l, zlength (map (fun v => v mod 256) l) = zlen l.
Proof. intros l. unfold zlength, zlen. rewrite length_map. reflexivity. Qed.

Lemma bytes_okP_map_mod : forall l, bytes_okP (map (fun v => v mod 256) l).
Proof.
  intros l. unfold bytes_okP. rewrite Forall_forall. intros x Hx. apply in_map_iff in Hx.
  destruct Hx as (v & <- & _). split; [apply Z.mod_pos_bound | apply Z.mod_pos_bound]; lia.
Qed.

Lemma s5_out_len : forall x, zlen (s5_out x) = Z.of_nat (length (cs_out_rev (ds_strm x))).
Proof. intros x. unfold zlen, s5_out. rewrite length_rev. reflexivity. Qed.

Theorem s5_call_facts : forall (x : deflate_state) (inb : list Z) (ao flush : Z),
  dinvq x -> zlen inb < 2 ^ 31 -> 0 <= ao < 2 ^ 31 -> 0 <= flush <= Z_BLOCK ->
  let r := s5_call x inb ao flush in
  dinvq (fst r)
  /\ 0 <= s5_used (fst r) <= zlen inb
  /\ zlen (s5_out (fst r)) + cs_avail_out (ds_strm (fst r)) = ao /\ 0 <= cs_avail_out (ds_strm (fst r))
  /\ (snd r = Z_BUF_ERROR \/ snd r = Z_STREAM_ERROR \/ snd r = Z_OK \/ snd r = Z_STREAM_END)
  /\ ((ds_status x <> FINISH_STATE \/ flush = Z_FINISH) -> snd r <> Z_STREAM_ERROR)
  /\ ((snd r = Z_OK \/ snd r = Z_STREAM_END) -> zlen (s5_out (fst r)) < ao -> s5_used (fst r) = zlen inb)
  /\ (snd r = Z_BUF_ERROR -> ds_status x <> FINISH_STATE -> 0 < ao -> inb = [])
  /\ (ds_status x <> FINISH_STATE -> flush <> Z_FINISH -> ds_status (fst r) <> FINISH_STATE)
  /\ (ds_status (fst r) = FINISH_STATE -> (ds_status x <> FINISH_STATE \/ inb = []) -> s5_used (fst r) = zlen inb).
Proof.
  intros x inb ao flush HQ Hn Hao Hfl. cbv zeta.
  set (zc := dcall (ds_strm x) inb ao).
  assert (Ezc : call_strm (ds_strm x) inb ao = cstrm_of_call zc) by reflexivity.
  assert (Hin : zc_input zc = map (fun v => v mod 256) inb) by reflexivity.
  assert (Hao' : zc_avail_out zc = ao) by reflexivity.
  assert (HL : zlength (zc_input zc) < 2 ^ 31) by (rewrite Hin, zlength_map_mod; exact Hn).
  assert (HA : zc_avail_out zc < 2 ^ 31) by (rewrite Hao'; lia).
  assert (HZ : dcall_wf zc).
  { unfold dcall_wf. split; [exact (dinv_zok x (proj1 HQ))|]. rewrite Hao', Hin, zlength_map_mod.
    split; [lia|]. split; [unfold zlen in *; lia| apply bytes_okP_map_mod]. }
  unfold s5_call. rewrite Ezc.
  destruct (dinvq_core x zc flush HQ HZ Hfl HL HA) as (Q1 & U1 & U2 & O1 & A1 & _).
  rewrite Hin, zlength_map_mod in U1, U2. rewrite Hao' in O1.
  split; [exact Q1|]. split; [unfold s5_used; exact U1|].
  split; [rewrite s5_out_len; exact O1|]. split; [exact A1|].
  split; [exact (dinvq_rc4 x zc flush HQ HZ Hfl HL HA)|].
  split; [intros H; exact (dinvq_no_se x zc flush HQ HZ Hfl HL HA H)|].
  split.
  { intros Hrc Hlt. unfold s5_used. rewrite (dinvq_all_in x zc flush HQ HZ Hfl HL HA Hrc ltac:(rewrite <- s5_out_len, Hao'; exact Hlt)).
    rewrite Hin. apply zlength_map_mod. }
  split.
  { intros Hrc Hst Hpos. pose proof (dinvq_buf_error x zc flush HQ HZ Hfl HL HA Hrc Hst ltac:(rewrite Hao'; exact Hpos)) as E.
    rewrite Hin in E. destruct inb; [reflexivity| discriminate E]. }
  split.
  { intros Hst Hf. exact (dinvq_live x zc flush HQ HZ Hfl HL HA Hst Hf). }
  { intros Hfin Hor. unfold s5_used.
    rewrite (dinvq_fin_all_in x zc flush HQ HZ Hfl HL HA Hfin
               ltac:(destruct Hor as [H|H]; [left; exact H| right; rewrite Hin, H; reflexivity])).
    rewrite Hin. apply zlength_map_mod. }
Qed.
