(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of             (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.Z5Sess — the ref machine's session against the slow machine's (pc-inflate,           ; Z1's 5c)

    [SR]: two handles whose states are [DDb]-related, whose streams agree outside msg, with the same blocks.
    [INV]: [SR], the slow state's SIz, the ref state's UI and the stream's ranges.
    - [step5]: one call of each (zi_step / zs_step) with a granted window answer: the slow call returns one of
      Z_NEED_DICT / Z_MEM_ERROR / Z_STREAM_ERROR, or both give the same consumed count, output and code, at [INV]
      handles.
    - [run5]: so the two sessions give the same unread input, codes and output, when no slow code is one of those
      three. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvApi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ModelRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2a.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2f.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2d.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2i.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2m.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.Z5Loop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.Z5Call.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsUH.
Import ListNotations.
Local Open Scope Z_scope.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section Sess.
Context {ptr : Type}.
(** I4a: the session's window, wbits WB in 1..15. *)
Variable WB : Z.
Hypothesis HWB : 0 < WB <= 15.

Definition SR (ir is : istate ptr) : Prop :=
  DDb (ii_x ir) (ii_x is) /\ zsm (ii_z ir) = zsm (ii_z is) /\ ii_s ir = ii_s is /\ ii_w ir = ii_w is.

Definition INV (ir is : istate ptr) : Prop := SR ir is /\ SIz WB (ii_x is) /\ UI (ii_x ir) /\ zsok (ii_z is).

(**        's traversal facts for the slow machine (TRAV's T_GZ, T_PH, T_PHC, T_KEEP) and the leave's UI. *)
Hypothesis LEAVE : leave_ui_stmt.
Hypothesis H_GZ : forall w, GZ w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> GZ w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> GZ w1).
Hypothesis H_PH : forall w, GZ w -> PH w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PH w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PH w1).
Hypothesis H_PHC : forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w -> GZ w -> PHC w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PHC w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PHC w1).
Hypothesis H_KEEP : forall w, GZ w -> is_wbits (w_s w) = WB ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1).

(** The ref machine's leave keeps UI. *)
Lemma ref_leave_ui : forall NI NO WN TOT vr yr ans s1 zr asked, 0 <= NI < rt_bud -> 0 <= NO < 2 ^ 64 ->
  pinv NI NO WN TOT vr -> dispatch ivar_ref NF vr = ALeave yr -> inf_leave_p ans NF yr = ((s1, zr), asked) ->
  UI s1 /\ zret_ok zr.
Proof.
  intros NI NO WN TOT vr yr ans s1 zr asked HI HO PI Ev El.
  destruct (dispatch_ok ivar_ref NF NI NO WN TOT HI HO vr PI) as (_ & AP). rewrite Ev in AP.
  destruct AP as (LR & SI0 & BI & CK & _).
  assert (XP : XPOST NI NO WN TOT yr) by (split; [exact LR|]; split; [exact SI0|]; split; [exact BI | exact CK]).
  destruct (oracle_for ans) as (o & k & Ho).
  pose proof (LEAVE hst hz_hooks NF NI NO WN TOT yr HI HO XP (mkHS o k [] false) I) as H.
  rewrite inf_leave_hz, Ho, El in H. cbn [mall fst snd] in H. exact H.
Qed.

Lemma ref_steps_pinv : forall NI NO WN TOT w v, 0 <= NI < rt_bud -> 0 <= NO < 2 ^ 64 ->
  Steps ivar_ref NF w v -> pinv NI NO WN TOT w -> pinv NI NO WN TOT v.
Proof.
  intros NI NO WN TOT w v HI HO H. induction H as [w | w u v Ed _ IH]; intros P; [exact P|].
  exact (IH (pinv_step_ref NI NO WN TOT HI HO w u P Ed)).
Qed.

(** The slow call's code at a return is one of the three. *)
Lemma slow_ret_code : forall w rc y, inf_loop ivar_slow NF w = (SRet rc, y) -> RCODE rc.
Proof.
  intros w rc y E. destruct (inf_loop_cases ivar_slow NF w (SRet rc) y E)
    as [(D & _) | [(rc' & D & u & _ & Ed) | (D & _)]]; try discriminate D.
  injection D as D. subst. exact (RETRET_dispatch ivar_slow NF u _ y Ed).
Qed.

Lemma DDb_keep : forall s1 s2, DDb s1 s2 ->
  is_mode s1 = is_mode s2 /\ is_wbits s1 = is_wbits s2 /\ is_window s1 = is_window s2 /\ is_wrap s1 = is_wrap s2
  /\ is_flags s1 = is_flags s2.
Proof.
  intros s1 s2 (E & _ & _). revert E. destruct (dead (is_mode s1)) as [[] [] []]; intros E;
  (split; [exact (f_equal is_mode E) | split; [exact (f_equal is_wbits E) | split; [exact (f_equal is_window E)
   | split; [exact (f_equal is_wrap E) | exact (f_equal is_flags E)]]]]).
Qed.

Lemma cs_wbits : forall s zc, is_wbits (w_s (call_start s zc)) = is_wbits s.
Proof. intros s zc. unfold call_start. destruct (is_mode s =? TYPE); reflexivity. Qed.

Lemma zsok_zsm : forall z1 z2, zsm z1 = zsm z2 -> zsok z2 -> zsok z1.
Proof.
  intros [a b c d e] [a' b' c' d' e'] E Z. unfold zsm in E. cbn in E. injection E as -> -> -> ->. exact Z.
Qed.

(** One inflate_p of each machine from INV-related states. *)
Lemma one5 : forall ans sr ss zcr zcs, DDb sr ss -> ZCm zcr zcs -> SIz WB ss -> UI sr -> zcall_ok zcr -> zcall_ok zcs ->
  (RCODE (zr_rc (snd (fst (inflate_p ivar_slow ans ss zcs NF)))) /\ snd (inflate_p ivar_slow ans ss zcs NF) = None
   /\ snd (inflate_p ivar_ref ans sr zcr NF) = None
   /\ zr_rc (snd (fst (inflate_p ivar_ref ans sr zcr NF))) = zr_rc (snd (fst (inflate_p ivar_slow ans ss zcs NF))))
  \/ (snd (inflate_p ivar_ref ans sr zcr NF) = snd (inflate_p ivar_slow ans ss zcs NF)
      /\ OUT (fst (inflate_p ivar_ref ans sr zcr NF)) (fst (inflate_p ivar_slow ans ss zcs NF))
      /\ UI (fst (fst (inflate_p ivar_ref ans sr zcr NF))) /\ zret_ok (snd (fst (inflate_p ivar_ref ans sr zcr NF)))
      /\ SIz WB (fst (fst (inflate_p ivar_slow ans ss zcs NF))) /\ zret_ok (snd (fst (inflate_p ivar_slow ans ss zcs NF)))).
Proof.
  intros ans sr ss zcr zcs D Z SIs UIr ZCr ZCs.
  destruct (DDb_keep sr ss D) as (Mm & Mwb & Mwin & _ & _).
  destruct (SIz_chk WB ss SIs) as (Cs & Wbs).
  assert (Cr : inflateStateCheck sr = false) by (unfold inflateStateCheck in *; rewrite Mm; exact Cs).
  assert (WCr : WCL sr) by (intros X; rewrite Mwb, Wbs in X; exfalso; lia).
  pose proof (ui_entry sr zcr UIr ZCr WCr) as Pr. rewrite <- cs_W1M in Pr.
  pose proof (SIz_entry WB ss zcs ltac:(lia) SIs ZCs) as RIs. pose proof RIs as (Ps & Gs & _ & _).
  pose proof (zcall_NI zcr ZCr) as HIr. pose proof (zcall_NO zcr ZCr) as HOr.
  pose proof (zcall_NI zcs ZCs) as HIs. pose proof (zcall_NO zcs ZCs) as HOs.
  assert (WNr : arr_len (is_window sr) <= 32768).
  { pose proof Pr as (_ & LR & _). apply LRNGq_iff in LR. destruct LR as (_ & _ & _ & WI & _).
    unfold WINV in WI. destruct WI as (_ & Wb & _ & _).
    assert (P15 : forall k, k = WB -> 2 ^ k <= 32768) by (intros k ->; pose proof (pow_pos_le WB ltac:(lia)); lia).
    destruct Wb as [Wb | Wb]; rewrite Wb; [lia|].
    apply P15. destruct (is_mode sr =? TYPE); exact (eq_trans Mwb Wbs). }
  rewrite (inflate_p_unf ivar_ref ans sr zcr NF Cr), (inflate_p_unf ivar_slow ans ss zcs NF Cs).
  destruct (loops_rel _ _ _ _ _ _ _ _ HIr HOr HIs HOs WNr _ _ Pr Ps (start_DD sr ss zcr zcs D Z))
    as [(yr & ys & vr & vs & Er & Es & Dy & Svr & Evr & Svs & Evs) | (rc & yr & ys & Er & Es & Dy)].
  - right. rewrite Er, Es. cbv beta iota.
    destruct (leave_rel ans NF yr ys Dy) as (A & O).
    destruct (inf_leave_p ans NF yr) as [[s1 zr1] a1] eqn:L1.
    destruct (inf_leave_p ans NF ys) as [[s2 zr2] a2] eqn:L2. cbn [fst snd] in A, O |- *.
    split; [exact A|]. split; [exact O|].
    destruct (ref_leave_ui _ _ _ _ vr yr ans s1 zr1 a1 HIr HOr (ref_steps_pinv _ _ _ _ _ _ HIr HOr Svr Pr) Evr L1)
      as (U1 & Z1).
    split; [exact U1|]. split; [exact Z1|].
    pose proof (RI_steps H_GZ H_PH H_PHC _ _ _ _ _ _ Svs RIs) as RIv.
    assert (Wbv : is_wbits (w_s vs) = WB).
    { pose proof (KEEP_steps WB H_GZ H_KEEP _ _ Svs Gs (eq_trans (cs_wbits ss zcs) Wbs)) as (K1 & _).
      rewrite K1, cs_wbits. exact Wbs. }
    exact (SIz_leave WB LEAVE H_GZ H_KEEP _ _ _ _ vs ys ans s2 zr2 a2 RIv Wbv Evs L2).
  - left. rewrite Er, Es. cbv beta iota. cbn [fst snd zr_rc zret_of_icall].
    split; [exact (slow_ret_code _ _ _ Es)|]. split; [reflexivity|]. split; reflexivity.
Qed.

(** The end of [step5]: the two ifin's of [OUT]-related results. *)
Ltac fin5 O U S Zs Ss :=
  right; destruct O as (Do & Zc & Zo & Zr & Zsm); cbn [fst snd] in Do, Zc, Zo, Zr, Zsm;
  split; [exact Zc|]; split; [exact Zo|]; split; [exact Zr|];
  unfold INV, SR; cbn [ii_x ii_z ii_s ii_w];
  split; [split; [exact Do|]; split; [exact Zsm|]; split; [exact Ss | reflexivity]|];
  split; [exact S|]; split; [exact U | exact (zret_ok_zsok _ Zs)].

Theorem step5 : forall (ir is : istate ptr) inb ao a ir1 ur or rcr mr is1 us os rcs ms, INV ir is -> a <> None ->
  zi_step ir inb ao a = (ir1, ur, or, rcr, mr) -> zs_step is inb ao a = (is1, us, os, rcs, ms) ->
  (RCODE rcs /\ rcr = rcs) \/ (ur = us /\ or = os /\ rcr = rcs /\ INV ir1 is1).
Proof.
  intros ir is inb ao a ir1 ur or rcr mr is1 us os rcs ms ((D & Zm & Ss & Sw) & SIs & UIr & ZSs) Ha Er Es.
  unfold zi_step in Er. unfold zs_step in Es. destruct (izc_ok inb ao) eqn:Hok; cbn [negb] in Er, Es.
  2: { injection Er as <- <- <- <- _. injection Es as <- <- <- <- _. right.
       split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
       split; [split; [exact D|]; split; [exact Zm|]; split; [exact Ss | exact Sw]|].
       split; [exact SIs|]. split; [exact UIr | exact ZSs]. }
  unfold izc_ok in Hok. apply andb_prop in Hok as [Hok H3]. apply andb_prop in Hok as [H1 H2].
  apply Z.ltb_lt in H1. apply Z.leb_le in H2. apply Z.ltb_lt in H3.
  set (zcr := izc ir inb ao) in Er. set (zcs := izc is inb ao) in Es.
  assert (Z : ZCm zcr zcs) by (split; [reflexivity|]; split; [reflexivity | exact Zm]).
  assert (ZCs : zcall_ok zcs).
  { apply zcall_ok_mk; [apply Forall_mod256 | rewrite zlen_map; unfold zlength; lia | lia | exact ZSs]. }
  assert (ZCr : zcall_ok zcr).
  { apply zcall_ok_mk; [apply Forall_mod256 | rewrite zlen_map; unfold zlength; lia | lia | exact (zsok_zsm _ _ Zm ZSs)]. }
  rewrite <- Sw in Es.
  destruct (one5 None (ii_x ir) (ii_x is) zcr zcs D Z SIs UIr ZCr ZCs)
    as [(R0 & Q0 & QR0 & ER0) | (A0 & O0 & U0 & Z0r & S0 & Z0s)];
    destruct (inflate_p ivar_slow None (ii_x is) zcs NF) as [[ss0 zs0] qs0] eqn:Es0;
    destruct (inflate_p ivar_ref None (ii_x ir) zcr NF) as [[sr0 zr0] qr0] eqn:Er0; try rewrite Es0 in *; try rewrite Er0 in *;
    cbn [fst snd] in *.
  - (* the first slow call returned one of the three codes (and asked nothing) *)
    left. subst qs0 qr0. destruct (ii_w ir) as [pw0|]; (unfold ifin in Er, Es; cbv beta iota zeta in Er, Es;
      injection Er as _ _ _ <- _; injection Es as _ _ _ <- _; split; [exact R0 | exact ER0]).
  - subst qs0. destruct (ii_w ir) as [pw0|].
    + unfold ifin in Er, Es. cbv beta iota zeta in Er, Es. injection Er as <- <- <- <- _. injection Es as <- <- <- <- _.
      fin5 O0 U0 S0 Z0s Ss.
    + destruct qr0 as [n|].
      * destruct a as [[pw jw]|]; [| exfalso; exact (Ha eq_refl)].
        destruct (one5 (Some (IB_WINDOW, jorc jw)) (ii_x ir) (ii_x is) zcr zcs D Z SIs UIr ZCr ZCs)
          as [(R1 & Q1 & QR1 & ER1) | (A1 & O1 & U1 & Z1r & S1 & Z1s)];
          destruct (inflate_p ivar_slow (Some (IB_WINDOW, jorc jw)) (ii_x is) zcs NF) as [[ss1 zs1] qs1] eqn:Es1;
          destruct (inflate_p ivar_ref (Some (IB_WINDOW, jorc jw)) (ii_x ir) zcr NF) as [[sr1 zr1] qr1] eqn:Er1; try rewrite Es1 in *; try rewrite Er1 in *;
          cbn [fst snd] in *; unfold ifin in Er, Es; cbv beta iota zeta in Er, Es.
        -- left. injection Er as _ _ _ <- _. injection Es as _ _ _ <- _. split; [exact R1 | exact ER1].
        -- injection Er as <- <- <- <- _. injection Es as <- <- <- <- _. fin5 O1 U1 S1 Z1s Ss.
      * unfold ifin in Er, Es. cbv beta iota zeta in Er, Es. injection Er as <- <- <- <- _.
        injection Es as <- <- <- <- _. fin5 O0 U0 S0 Z0s Ss.
Qed.

Theorem run5 : forall ops (ir is : istate ptr) u ir' ur codes outs is' us codess outss,
  INV ir is -> Forall (fun o => zop_alloc o <> None) ops ->
  zi_run ir u ops = (ir', ur, codes, outs) -> zs_run is u ops = (is', us, codess, outss) ->
  Forall (fun c => ~ RCODE c) codess ->
  ur = us /\ codes = codess /\ outs = outss.
Proof.
  induction ops as [|o ops IH]; intros ir is u ir' ur codes outs is' us codess outss I Ha Er Es Hc.
  - cbn in Er, Es. injection Er as <- <- <- <-. injection Es as <- <- <- <-. repeat split.
  - cbn [zi_run zs_run] in Er, Es. revert Er Es.
    destruct (zi_step ir (u ++ zop_extra o) (zop_ao o) (zop_alloc o)) as [[[[ir1 ur1] or1] rcr1] mr1] eqn:Sr.
    destruct (zs_step is (u ++ zop_extra o) (zop_ao o) (zop_alloc o)) as [[[[is1 us1] os1] rcs1] ms1] eqn:Ss.
    cbv beta iota.
    destruct (zi_run ir1 (skipn (Z.to_nat ur1) (u ++ zop_extra o)) ops) as [[[ir2 ur2] cr2] or2] eqn:Rr.
    destruct (zs_run is1 (skipn (Z.to_nat us1) (u ++ zop_extra o)) ops) as [[[is2 us2] cs2] os2] eqn:Rs.
    intros Er Es. injection Er as <- <- <- <-. injection Es as <- <- <- <-.
    inversion Ha as [|? ? Ha1 Ha2]; subst. inversion Hc as [|? ? Hc1 Hc2]; subst.
    destruct (step5 ir is _ _ _ ir1 ur1 or1 rcr1 mr1 is1 us1 os1 rcs1 ms1 I Ha1 Sr Ss) as [(R & _) | (E1 & E2 & E3 & I1)];
      [exfalso; exact (Hc1 R)|].
    subst us1 os1 rcs1.
    destruct (IH ir1 is1 _ ir2 ur2 cr2 or2 is2 us2 cs2 os2 I1 Ha2 Rr Rs Hc2) as (F1 & F2 & F3).
    subst. repeat split.
Qed.

End Sess.

End RtBudS.
