(** * Mg3.MgS3Fin — S3's session-form Z_FINISH facts, discharged (       , B6, 2026-11-03; note b6-fin-price-2028)

    [fin1T_ok : FIN1T] and [fin2T_ok : FIN2T] (Mg3/MgWClose's statements: at every deflateInit2 state with level 0-9 and
    strategy 0-Z_FIXED, after an S5 session from it, the next Z_FINISH call writes a byte from a live stream, never
    answers Z_BUF_ERROR, and fills the room on Z_OK), from J2Top/S5Fin's [fin1_sess] / [fin2_sess].  Their two J2
    premises that S3 does not state are discharged here:
    - the session's output so far is at most 4294967290 bytes:        's MgTG/TdS5Bud [s5_run_bud] (the proof of its
      [outb_ok], which reads no ended-session premise), for a session fed at most MG_MAXSIZE bytes;
    - every op's added bytes are bytes: from [bytes_ok] of everything fed ([ops_ok_of], MgS3T's [s5_ops_ok] read at
      S5Top's [s5_op_ok]).
    [fin_tail_j2'] reads MgWClose's [fin_tail] as J2Top's (the same text, as MgS3J's [fin_tail_j2]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_qz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS5Sess MgS5Call MgWClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgTG Require Import TdS5Bud.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2Top Require S5Top S5Sess S5Fin.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require ZRepro.
Import ListNotations.
Open Scope Z_scope.

Lemma fin_tail_j2' : forall ops, fin_tail ops -> S5Sess.fin_tail ops.
Proof. induction ops as [|o os IH]; cbn; [trivial|]. intros [H1 H2]. split; [exact H1| exact (IH H2)]. Qed.

Lemma ops_ok_of : forall ops, bytes_ok (s5_fed ops) ->
  Forall (fun o => 0 < op_ao o < 2 ^ 31 /\ (op_flush o = Z_NO_FLUSH \/ op_flush o = Z_FINISH)) ops ->
  Forall S5Top.s5_op_ok ops.
Proof.
  induction ops as [|o os IH]; intros Hb Hf; [constructor|].
  unfold s5_fed, bytes_ok in Hb. cbn [map concat] in Hb. apply Forall_app in Hb as [Hb1 Hb2].
  inversion Hf as [|? ? Hf1 Hf2]; subst. constructor; [exact (conj Hb1 Hf1)| apply IH; [exact Hb2| exact Hf2]].
Qed.

(** The output of a session fed at most MG_MAXSIZE bytes, at any point (       's [outb_ok] proof). *)
Lemma outs_bound : forall (Gj : N -> Z -> Z) (lv st : Z) (ops : list s5op) (x : deflate_state) (u codes outs : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED ->
  s5_run (dinitG2_of Gj cs0 lv st) [] ops = (x, u, codes, outs) ->
  Forall (fun o => 0 < op_ao o < 2 ^ 31 /\ (op_flush o = Z_NO_FLUSH \/ op_flush o = Z_FINISH)) ops ->
  zlen (s5_fed ops) <= 1048576 -> zlen outs <= 4294967290.
Proof.
  intros Gj lv st ops x u codes outs Hlv Hst E Hops Hf.
  assert (Hq : dinvq (dinitG2_of Gj cs0 lv st)) by (unfold dinitG2_of; apply dinvq_init; [exact Hlv| exact Hst]).
  assert (Hops' : Forall (fun o => 0 <= op_ao o < 2 ^ 31 /\ nf_or_fin (op_flush o)) ops).
  { eapply Forall_impl; [| exact Hops]. intros o [H1 H2]. split; [lia| exact H2]. }
  destruct (s5_run_bud ops (dinitG2_of Gj cs0 lv st) [] x u codes outs Hq ltac:(rewrite s5_dinit_bud; lia) Hops'
              ltac:(change (zlen (@nil Z)) with 0; lia) E) as [H1 H2].
  rewrite s5_dinit_bud in H1. change (zlen (@nil Z)) with 0 in H1. pose proof (zlen_nn_b3 u). lia.
Qed.

Theorem fin1T_ok : FIN1T.
Proof.
  intros Gj lv st Hlv Hst ops x u codes outs added ao E Hops Hft HB HL Hao Hs.
  unfold bytes_ok in HB. apply Forall_app in HB as [HBf HBa].
  assert (HLf : zlen (s5_fed ops) <= 1048576) by (unfold zlen in *; rewrite length_app in HL; lia).
  pose proof (outs_bound Gj lv st ops x u codes outs Hlv Hst E Hops HLf) as Hout.
  exact (S5Fin.fin1_sess Gj lv st ops x u codes outs added ao Hlv Hst (ops_ok_of ops HBf Hops) (fin_tail_j2' _ Hft) E
           HBa Hao ltac:(unfold zlength, zlen in *; rewrite length_app in HL; unfold ZRepro.ZR_MAX_INPUT; lia)
           ltac:(unfold zlength, zlen in *; lia) Hs).
Qed.

Theorem fin2T_ok : FIN2T.
Proof.
  intros Gj lv st Hlv Hst ops x u codes outs added ao E Hops Hft HB HL Hao Hpre.
  unfold bytes_ok in HB. apply Forall_app in HB as [HBf HBa].
  assert (HLf : zlen (s5_fed ops) <= 1048576) by (unfold zlen in *; rewrite length_app in HL; lia).
  pose proof (outs_bound Gj lv st ops x u codes outs Hlv Hst E Hops HLf) as Hout.
  exact (S5Fin.fin2_sess Gj lv st ops x u codes outs added ao Hlv Hst (ops_ok_of ops HBf Hops) (fin_tail_j2' _ Hft) E
           HBa Hao ltac:(unfold zlength, zlen in *; rewrite length_app in HL; unfold ZRepro.ZR_MAX_INPUT; lia)
           ltac:(unfold zlength, zlen in *; lia) Hpre).
Qed.
