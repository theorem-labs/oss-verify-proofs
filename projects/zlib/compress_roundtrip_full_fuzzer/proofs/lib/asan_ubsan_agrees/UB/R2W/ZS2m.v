(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of           (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZS2m — the state invariant at a call boundary, instantiated (pc-inflate,           ; Z1's S2, piece 4)

    [SIz s := UI s /\ GZs s /\ is_wbits s = 15]:
    - [SIz_chk]: it passes inflateStateCheck;
    - [SIz_entry]: a call from it starts in        's pinv (UB.spec.zmodel.InflateInvCall.ui_entry) with the gzip and phase facts;
    - [SIz_leave]: the exit after a leave lands in it again, from        's leave_ui_stmt (a hypothesis until
             's           item 4 lands), through HarnessFacts.inf_leave_hz with an oracle that answers [ans]. *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvApi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ModelRel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2d.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2f.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsUH.
Import ListNotations.
Local Open Scope Z_scope.

Notation NF := Z_NO_FLUSH.

(** GZ on the state alone *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition GZs (s : inflate_state) : Prop :=
  Z.land (is_wrap s) 1 = 0 /\ is_wrap s <> 0
  /\ is_mode s <> DICTID /\ is_mode s <> DICT
  /\ (is_mode s <> HEAD -> is_mode s <> FLAGS -> is_mode s <> BAD -> is_mode s <> MEM -> is_mode s <> SYNC ->
      is_flags s <> 0).

Definition SIz (WB : Z) (s : inflate_state) : Prop := UI s /\ GZs s /\ is_wbits s = WB.

Lemma SIz_chk : forall WB s, SIz WB s -> inflateStateCheck s = false /\ is_wbits s = WB.
Proof.
  intros WB s ((UR & _) & _ & Hb). split; [| exact Hb]. destruct UR as (SR & _). unfold SRNGq in SR.
  destruct SR as ((M1 & M2) & _). unfold inflateStateCheck.
  destruct (Z.ltb_spec (is_mode s) HEAD) as [X | X]; [exfalso; lia|].
  destruct (Z.ltb_spec SYNC (is_mode s)) as [Y | Y]; [exfalso; lia | reflexivity].
Qed.

Lemma cs_W1M : forall s zc, call_start s zc = W1M s (icall_of_zcall zc).
Proof. intros s zc. reflexivity. Qed.

Lemma SIz_entry : forall WB s zc, WB <> 0 -> SIz WB s -> zcall_ok zc ->
  RI (zlength (zc_input zc)) (zc_avail_out zc) (arr_len (is_window s)) (zs_total_out (zc_strm zc)) (call_start s zc).
Proof.
  intros WB s zc HW0 (HU & (G1 & G2 & G3 & G4 & G5) & Hb) Zc.
  assert (WC : WCL s) by (intros X; rewrite Hb in X; exfalso; exact (HW0 X)).
  pose proof (ui_entry s zc HU Zc WC) as PI. rewrite <- cs_W1M in PI.
  split; [exact PI|]. split; [| split].
  - unfold GZ. unfold call_start, LOAD. cbn [w_s wset_r].
    destruct (Z.eqb_spec (is_mode s) TYPE) as [T | T].
    + change (is_wrap (iset_mode s TYPEDO)) with (is_wrap s). change (is_flags (iset_mode s TYPEDO)) with (is_flags s).
      change (is_mode (iset_mode s TYPEDO)) with TYPEDO.
      split; [exact G1|]. split; [exact G2|]. split; [discriminate|]. split; [discriminate|].
      intros _ _ _ _ _. apply G5; rewrite T; discriminate.
    + split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4 | exact G5].
  - intros _. reflexivity.
  - intros _. change (ir_out (w_r (call_start s zc))) with (zc_avail_out zc).
    change (ir_left (w_r (call_start s zc))) with (zc_avail_out zc).
    change (ir_put (w_r (call_start s zc))) with 0. lia.
Qed.

(** An oracle that answers [ans] at its first query. *)
Lemma oracle_for : forall ans : option (blk * (Z -> Z)), exists o n, hans o n = ans.
Proof.
  intros [[b g]|].
  - exists (mkHO (fun _ => false) (fun _ => g) (fun _ => zstrm0)), (Z.of_N b).
    unfold hans, hgrant. cbn [ho_fail ho_garb]. rewrite N2Z.id. reflexivity.
  - exists (mkHO (fun _ => true) (fun _ _ => 0) (fun _ => zstrm0)), 0. reflexivity.
Qed.

(** The exit keeps wbits, wrap and flags, and keeps the mode or sets MEM. *)
Lemma leave_keep3 : forall ans fl w s1 zr asked, inf_leave_p ans fl w = ((s1, zr), asked) ->
  is_wbits s1 = is_wbits (w_s w) /\ is_wrap s1 = is_wrap (w_s w) /\ is_flags s1 = is_flags (w_s w)
  /\ (is_mode s1 = is_mode (w_s w) \/ is_mode s1 = MEM).
Proof.
  intros ans fl w s1 zr asked H. unfold inf_leave_p in H. cbv zeta in H.
  destruct (leave_need fl _ _ _).
  - destruct (is_window_blk _) as [b|].
    + injection H as H _. destruct (leave_tail_keep _ _ _ _ _ _ H) as (_ & _ & K3 & K4 & K5).
      destruct (leave_tail_fields _ _ _ _ _ _ H) as (_ & _ & _ & A4).
      rewrite K3, K4, K5, A4, uw_core_wbits, uw_core_wrap, uw_core_flags, uw_core_mode.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity | left; reflexivity].
    + destruct ans as [[b g]|].
      * injection H as H _. destruct (leave_tail_keep _ _ _ _ _ _ H) as (_ & _ & K3 & K4 & K5).
        destruct (leave_tail_fields _ _ _ _ _ _ H) as (_ & _ & _ & A4).
        rewrite K3, K4, K5, A4, uw_core_wbits, uw_core_wrap, uw_core_flags, uw_core_mode.
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity | left; reflexivity].
      * injection H as <- _ _. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity | right; reflexivity].
  - injection H as H _. destruct (leave_tail_keep _ _ _ _ _ _ H) as (_ & _ & K3 & K4 & K5).
    destruct (leave_tail_fields _ _ _ _ _ _ H) as (_ & _ & _ & A4).
    rewrite K3, K4, K5, A4. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity | left; reflexivity].
Qed.

Section Leave.
  Variable WB : Z.
  Hypothesis LEAVE : leave_ui_stmt.
  Hypothesis H_GZ : forall w, GZ w ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> GZ w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> GZ w1).
  Hypothesis H_KEEP : forall w, GZ w -> is_wbits (w_s w) = WB ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1).

  Theorem SIz_leave : forall NI NO WN TOT Vm V' ans s1 zr asked, RI NI NO WN TOT Vm -> is_wbits (w_s Vm) = WB ->
    dispatch ivar_slow NF Vm = ALeave V' -> inf_leave_p ans NF V' = ((s1, zr), asked) -> SIz WB s1 /\ zret_ok zr.
  Proof.
    intros NI NO WN TOT Vm V' ans s1 zr asked (PI & G & _ & _) Hwb Ev El.
    pose proof PI as ((HI & HO) & _).
    destruct (dispatch_ok ivar_slow NF NI NO WN TOT HI HO Vm PI) as (_ & AP). rewrite Ev in AP.
    destruct AP as (LR & SI0 & BI & CK & _).
    assert (XP : XPOST NI NO WN TOT V') by (split; [exact LR|]; split; [exact SI0|]; split; [exact BI | exact CK]).
    destruct (oracle_for ans) as (o & k & Ho).
    pose proof (LEAVE hst hz_hooks NF NI NO WN TOT V' HI HO XP (mkHS o k [] false) I) as H.
    rewrite inf_leave_hz, Ho, El in H. cbn [mall fst snd] in H. destruct H as (HU & HZ).
    split; [| exact HZ]. split; [exact HU|].
    destruct (leave_keep3 ans NF V' s1 zr asked El) as (K1 & K2 & K3 & K4).
    pose proof (proj2 (H_GZ Vm G) V' Ev) as (G1 & G2 & G3 & G4 & G5).
    destruct (proj2 (H_KEEP Vm G Hwb) V' Ev) as (KV & _).
    split; [| rewrite K1, KV; exact Hwb].
    unfold GZs. rewrite K2, K3. split; [exact G1|]. split; [exact G2|].
    destruct K4 as [K4 | K4]; rewrite K4.
    - split; [exact G3|]. split; [exact G4 | exact G5].
    - split; [discriminate|]. split; [discriminate|]. intros _ _ _ X. exfalso. apply X. reflexivity.
  Qed.
End Leave.

End RtBudS.
