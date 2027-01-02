(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* R2W twin of           (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.Z5Z1 — Z1 from S2 for sessions whose window answers are all granted (pc-inflate,           ; Z1's 5c)

    - [dec_ref_slow]: Z1's one call (zdec31, the ref machine) gives S2's (zsdec31, the slow machine).
    - [Z1_granted]: every Z1 conclusion for a session with every window answer granted, from S2_stmt: the slow session
      has the same unread input, codes and output (Z5Sess.run5), since S2 says no slow code is NEED_DICT / MEM_ERROR /
      STREAM_ERROR. The denied answers are piece (5d). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.HarnessFacts Core.ZlibSpec.zmodel.InflateGarb ubsan_halts.ZlibSpec.zmodel.InflateInv
  Core.ZlibSpec.zmodel.InflateInvKit Core.ZlibSpec.zmodel.InflateInvLoop Core.ZlibSpec.zmodel.InflateInvCall
  ubsan_halts.ZlibSpec.zmodel.InflateInvW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2W.ZS2Defs Core.R2W.ZS2iH
  Core.R2W.ZS2d Core.R2W.ZS2i Core.R2W.ZS2m Core.R2W.ZS2n Core.R2W.Z5Sess.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2.ZSem Core.R2.ZS2e Core.R2.ZRun
  Core.R2.ZS2Defs3 Core.R2.ZS2Defs4 Core.R2.ZS2Defs5 Core.R2.Z5Dead Core.R2.Z5Dead2 Core.R2.Z5Leave Core.R2.ZRet.
Import ListNotations.
Local Open Scope Z_scope.

Section Z1.
Context {ptr : Type}.
(** I4a: the session's window, wbits WB in 1..15. *)
Variable WB : Z.
Hypothesis HWB : 0 < WB <= 15.

Hypothesis LEAVE : leave_ui_stmt.
Hypothesis H_GZ : forall w, GZ w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> GZ w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> GZ w1).
Hypothesis H_PH : forall w, GZ w -> PH w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PH w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PH w1).
Hypothesis H_PHC : forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w -> GZ w -> PHC w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PHC w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PHC w1).
Hypothesis H_KEEP : forall w, GZ w -> is_wbits (w_s w) = WB ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1).
(** I4a: any start handle with i0's facts at wbits WB (ZS2n.HStart), in place of gz_look's handle. *)
Lemma INV_start : forall (i : istate ptr), HStart WB i -> INV WB i i.
Proof.
  intros i (HU & HG & Hwb & Hzs & _). split; [| split; [| split]].
  - split; [split; [reflexivity | split; reflexivity]|]. split; [reflexivity|]. split; reflexivity.
  - split; [exact HU|]. split; [exact HG | exact Hwb].
  - exact HU.
  - exact Hzs.
Qed.

Lemma END_not_RCODE : ~ RCODE Z_STREAM_END.
Proof. unfold RCODE. cbv. intros [H | [H | H]]; discriminate H. Qed.

Lemma dec_ref_slowH : forall (i : istate ptr) F x, HStart WB i -> zdecH i F x -> zsdecH i F x.
Proof.
  intros i F x HS H a. destruct (H a) as (i1 & msg & E).
  destruct (zs_step i F (zlength x) (Some a)) as [[[[is1 us] os] rcs] ms] eqn:Es.
  destruct (step5 WB HWB LEAVE H_GZ H_PH H_PHC H_KEEP i i F (zlength x) (Some a) i1 (zlength F) x
              Z_STREAM_END msg is1 us os rcs ms (INV_start i HS) ltac:(discriminate) E Es) as [(R & E3) | (E1 & E2 & E3 & _)].
  - exfalso. apply END_not_RCODE. rewrite E3. exact R.
  - subst. exists is1, ms. reflexivity.
Qed.

Theorem Z1_grantedH : forall D, @S2W_stmt ptr D WB ->
  forall (i : istate ptr) (F x : list Z) (ops : list ziop) (i' : istate ptr) (u codes outs : list Z),
    HStart WB i -> zdecH i F x -> BaseD D i F x ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < 2 ^ 32 ->
    (exists rest, zi_fed ops ++ rest = F) ->
    Forall (fun o => 0 < zop_ao o < 2 ^ 32) ops ->
    Forall (fun o => zlength x + zop_ao o < 2 ^ 32) ops ->
    Forall (fun o => zop_alloc o <> None) ops ->
    zi_run i [] ops = (i', u, codes, outs) ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ (exists y, outs ++ y = x)
    /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zi_fed ops = F)
    /\ (zi_fed ops = F -> u = [] -> In Z_STREAM_END codes).
Proof.
  intros D S2 i F x ops i' u codes outs HS Dd HBs HB HL Hf Hao Hx Ha Er.
  destruct (zs_run i [] ops) as [[[is' us] codess] outss] eqn:Es.
  destruct (S2 i F x ops is' us codess outss HS (dec_ref_slowH i F x HS Dd) HBs HB HL Hf Hao Hx Ha Es)
    as (C1 & C2 & C3 & C4).
  assert (NR : Forall (fun c => ~ RCODE c) codess).
  { eapply Forall_impl; [| exact C1]. intros c Hc. unfold RCODE.
    destruct Hc as [-> | [-> | ->]]; cbv; intros [X | [X | X]]; discriminate X. }
  destruct (run5 WB HWB LEAVE H_GZ H_PH H_PHC H_KEEP ops i i [] i' u codes outs is' us codess outss
              (INV_start i HS) Ha Er Es NR) as (-> & -> & ->).
  split; [exact C1|]. split; [exact C2|]. split; [exact C3 | exact C4].
Qed.

End Z1.
