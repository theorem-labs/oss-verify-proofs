(** * R2.Z5Z1 — Z1 from S2 for sessions whose window answers are all granted (pc-inflate, 2026-11-03; Z1's 5c)

    - [dec_ref_slow]: Z1's one call (zdec31, the ref machine) gives S2's (zsdec31, the slow machine).
    - [Z1_granted]: every Z1 conclusion for a session with every window answer granted, from S2_stmt: the slow session
      has the same unread input, codes and output (Z5Sess.run5), since S2 says no slow code is NEED_DICT / MEM_ERROR /
      STREAM_ERROR. The denied answers are piece (5d). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast
  InflateArms Inflate HarnessFacts InflateGarb InflateInv InflateInvKit InflateInvLoop InflateInvCall InflateInvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.R2 Require Import ZSem ZS2Defs ZS2iH ZS2d ZS2i ZS2e ZRun ZS2m ZS2n
  ZS2Defs3 ZS2Defs4 ZS2Defs5 Z5Dead Z5Dead2 Z5Leave Z5Sess ZRet.
Import ListNotations.
Local Open Scope Z_scope.

Section Z1.
Context {ptr : Type}.

Hypothesis LEAVE : leave_ui_stmt.
Hypothesis H_GZ : forall w, GZ w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> GZ w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> GZ w1).
Hypothesis H_PH : forall w, GZ w -> PH w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PH w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PH w1).
Hypothesis H_PHC : forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w -> GZ w -> PHC w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PHC w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PHC w1).
Hypothesis H_KEEP : forall w, GZ w -> is_wbits (w_s w) = 15 ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1).
Hypothesis UI0h : forall j (p : ptr), UI (ii_x (i0 j p)).

Lemma INV_i0 : forall j (p : ptr), INV (i0 j p) (i0 j p).
Proof.
  intros j p. split; [| split; [| split]].
  - split; [split; [reflexivity | split; reflexivity]|]. split; [reflexivity|]. split; reflexivity.
  - split; [exact (UI0h j p)|]. split; [exact (i0_gz ptr j p) | exact (i0_wbits ptr j p)].
  - exact (UI0h j p).
  - exact (i0_zs ptr j p).
Qed.

Lemma END_not_RCODE : ~ RCODE Z_STREAM_END.
Proof. unfold RCODE. cbv. intros [H | [H | H]]; discriminate H. Qed.

Lemma dec_ref_slow : forall j (p : ptr) F x, zdec31 j p F x -> zsdec31 j p F x.
Proof.
  intros j p F x H a. destruct (H a) as (i1 & msg & E).
  destruct (zs_step (i0 j p) F (zlength x) (Some a)) as [[[[is1 us] os] rcs] ms] eqn:Es.
  destruct (step5 LEAVE H_GZ H_PH H_PHC H_KEEP (i0 j p) (i0 j p) F (zlength x) (Some a) i1 (zlength F) x
              Z_STREAM_END msg is1 us os rcs ms (INV_i0 j p) ltac:(discriminate) E Es) as [(R & E3) | (E1 & E2 & E3 & _)].
  - exfalso. apply END_not_RCODE. rewrite E3. exact R.
  - subst. exists is1, ms. reflexivity.
Qed.

Theorem Z1_granted : (forall (F x : list Z) (j : list Z) (p : ptr) (ops : list ziop) (i' : istate ptr) (u codes outs : list Z),
    zsdec31 j p F x ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < 2 ^ 32 ->
    (exists rest, zi_fed ops ++ rest = F) ->
    Forall (fun o => 0 < zop_ao o < 2 ^ 32) ops ->
    Forall (fun o => zlength x + zop_ao o < 2 ^ 32) ops ->
    Forall (fun o => zop_alloc o <> None) ops ->
    zs_run (i0 j p) [] ops = (i', u, codes, outs) ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ (exists y, outs ++ y = x)
    /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zi_fed ops = F)
    /\ (zi_fed ops = F -> u = [] -> In Z_STREAM_END codes)) ->
  forall (F x : list Z) (j : list Z) (p : ptr) (ops : list ziop) (i' : istate ptr) (u codes outs : list Z),
    zdec31 j p F x ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < 2 ^ 32 ->
    (exists rest, zi_fed ops ++ rest = F) ->
    Forall (fun o => 0 < zop_ao o < 2 ^ 32) ops ->
    Forall (fun o => zlength x + zop_ao o < 2 ^ 32) ops ->
    Forall (fun o => zop_alloc o <> None) ops ->
    zi_run (i0 j p) [] ops = (i', u, codes, outs) ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ (exists y, outs ++ y = x)
    /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zi_fed ops = F)
    /\ (zi_fed ops = F -> u = [] -> In Z_STREAM_END codes).
Proof.
  intros S2 F x j p ops i' u codes outs D HB HL Hf Hao Hx Ha Er.
  destruct (zs_run (i0 j p) [] ops) as [[[is' us] codess] outss] eqn:Es.
  destruct (S2 F x j p ops is' us codess outss (dec_ref_slow j p F x D) HB HL Hf Hao Hx Ha Es)
    as (C1 & C2 & C3 & C4).
  assert (NR : Forall (fun c => ~ RCODE c) codess).
  { eapply Forall_impl; [| exact C1]. intros c Hc. unfold RCODE.
    destruct Hc as [-> | [-> | ->]]; cbv; intros [X | [X | X]]; discriminate X. }
  destruct (run5 LEAVE H_GZ H_PH H_PHC H_KEEP ops (i0 j p) (i0 j p) [] i' u codes outs is' us codess outss
              (INV_i0 j p) Ha Er Es NR) as (-> & -> & ->).
  split; [exact C1|]. split; [exact C2|]. split; [exact C3 | exact C4].
Qed.

End Z1.
