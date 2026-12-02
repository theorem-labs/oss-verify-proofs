(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of           (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.Z5Z1 — Z1 from S2 for sessions whose window answers are all granted (pc-inflate,           ; Z1's 5c)

    - [dec_ref_slow]: Z1's one call (zdec31, the ref machine) gives S2's (zsdec31, the slow machine).
    - [Z1_granted]: every Z1 conclusion for a session with every window answer granted, from S2_stmt: the slow session
      has the same unread input, codes and output (UB.R2W.Z5Sess.run5), since S2 says no slow code is NEED_DICT / MEM_ERROR /
      STREAM_ERROR. The denied answers are piece (5d). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2d.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2i.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2m.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2n.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.Z5Sess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2e.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Leave.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRet.
Import ListNotations.
Local Open Scope Z_scope.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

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
(** I4a: any start handle with i0's facts at wbits WB (UB.R2W.ZS2n.HStart), in place of gz_look's handle. *)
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

Theorem Z1_grantedH : forall D, (S2W_stmt (ptr := ptr)) D WB ->
  forall (i : istate ptr) (F x : list Z) (ops : list ziop) (i' : istate ptr) (u codes outs : list Z),
    HStart WB i -> zdecH i F x -> BaseD D i F x ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud ->
    (exists rest, zi_fed ops ++ rest = F) ->
    Forall (fun o => 0 < zop_ao o < 2 ^ 64) ops ->
    Forall (fun o => zlength x + zop_ao o < 2 ^ 64) ops ->
    Forall (fun o => zop_alloc o <> None) ops ->
    zi_run i [] ops = (i', u, codes, outs) ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ (exists y, outs ++ y = x)
    /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zi_fed ops = F)
    /\ (zi_fed ops = F -> u = [] -> In Z_STREAM_END codes).
Proof.
  intros D S2 i F x ops i' u codes outs HS Dd HBs HB HL Hf Hao Hx Ha Er.
  destruct (zs_run i [] ops) as [[[is' us] codess] outss] eqn:Es.
  (* U twin: S2W_stmt takes the sizes below 2^64 *)
  assert (HL' : zlength F < rt_bud) by (clear - rtbud_ge__ HL; lia).
  assert (Hao' : Forall (fun o => 0 < zop_ao o < 2 ^ 64) ops)
    by (eapply Forall_impl; [| exact Hao]; intros o Ho; cbv beta in *; lia).
  assert (Hx' : Forall (fun o => zlength x + zop_ao o < 2 ^ 64) ops)
    by (eapply Forall_impl; [| exact Hx]; intros o Ho; cbv beta in *; lia).
  destruct (S2 i F x ops is' us codess outss HS (dec_ref_slowH i F x HS Dd) HBs HB HL' Hf Hao' Hx' Ha Es)
    as (C1 & C2 & C3 & C4).
  assert (NR : Forall (fun c => ~ RCODE c) codess).
  { eapply Forall_impl; [| exact C1]. intros c Hc. unfold RCODE.
    destruct Hc as [-> | [-> | ->]]; cbv; intros [X | [X | X]]; discriminate X. }
  destruct (run5 WB HWB LEAVE H_GZ H_PH H_PHC H_KEEP ops i i [] i' u codes outs is' us codess outss
              (INV_start i HS) Ha Er Es NR) as (-> & -> & ->).
  split; [exact C1|]. split; [exact C2|]. split; [exact C3 | exact C4].
Qed.

End Z1.

End RtBudS.
