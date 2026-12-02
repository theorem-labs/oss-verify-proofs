(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I3TopSR — piece (b) of IH3 (iii): the reference call and the slow machine's distance bound on a
    flush-point prefix, at raw windowBits (pc-inflate,           ;       ). As ZL2/I3TopSGen, with the HEAD trip
    first (ZL2/I3Raw): the zmodel's first trip sets TYPEDO ([dispatch_w0R]), then runs in lockstep from
    [w1R] with RT from the TYPEDO start [qT] (I3Raw.entry_invR); the stall may be at TYPE or TYPEDO
    ([disp_td_leave], [loop_td_leave], [loop_len_leave2]); RefW moves back over the HEAD trip
    (ZL2/I3bComp.refW_back); FutOK by ZL2/I3bBaseS2.futS2 (a leave at TYPE, TYPEDO or LEN). *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateInvApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateInvC.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require ZBitsIn.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.BridgeM Require Import IRelArr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeM.IRelInfl.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.BridgeM Require Import S5IFields.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeM.IFuelInflT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IBits.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IFixed.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IArmTypeKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IArmType.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IArmLitKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IArmLen.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IBitsL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IArmTypeL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IArmLenL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.ILoopS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.ILoopSL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees Require Import UB.Spec.PngModel.Inflate14.                                    

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.ZRun.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.ZS2a.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.ZS2f.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.ZS2iH.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.ZS2m.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.ZTrack.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZWinD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Top.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3TopS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3TopS2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Raw.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.J1FrameE2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bS2l31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bComp.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3TopSZ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bFastS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bBaseS2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bBaseW.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bBrAll.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZReproL0E.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZReproQ6I.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZReproQ6A.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.Q6AsmSupport.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.I3bL1.RtEntry.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.I3bL1.RtStall.   (*          UB twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.I3bL1.RtStall2.   (*          UB twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.I3bL1.RtStall3.   (*          UB twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.I3bL1.RtStallTD.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.I3bL1.RtTopZ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.I3bL1.RtInit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** ** The starving exits from TYPE or TYPEDO *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
(* kitfix4 alias stage: Module IAU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU expanded *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma disp_td_leave : forall c q w b', ctx_rel FL c -> inv w q ->
  (RI.q_mode q = RI.M_TYPE \/ RI.q_mode q = RI.M_TYPEDO) ->
  RI.h_last (RI.s_hdr (RI.q_st q)) = 0 -> RI.inf_nb 3 (RI.q_br q) = RI.NBLeave b' -> RB.br_have b' = 0 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.dispatch IS.ivar_ref FL w = IS.ALeave (wbr w b') /\ brel (wbr w b') b'.
Proof.
  intros c q w b' Hc Hi [Hm|Hm] Hl Enb Hv; pose proof (inv_mode w q Hi) as HM; rewrite Hm in HM.
  - destruct (arm_TYPE_leave c w q b' Hc (proj1 Hi) Hl Enb Hv) as (E & Hb).
    assert (D : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.dispatch IS.ivar_ref FL w = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_TYPE IS.ivar_ref FL w) by (dispatch_to RI.M_TYPE; reflexivity).
    rewrite D, E. split; [reflexivity | exact Hb].
  - destruct (arm_TYPEDO_leave c w q b' Hc (proj1 Hi) Hl Enb Hv) as (E & Hb).
    assert (D : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.dispatch IS.ivar_ref FL w = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_TYPEDO IS.ivar_ref FL w)
      by (dispatch_to RI.M_TYPEDO; reflexivity).
    rewrite D, E. split; [reflexivity | exact Hb].
Qed.

Lemma loop_td_leave : forall c q w b' n, ctx_rel FL c -> inv w q ->
  (RI.q_mode q = RI.M_TYPE \/ RI.q_mode q = RI.M_TYPEDO) ->
  RI.h_last (RI.s_hdr (RI.q_st q)) = 0 -> RI.inf_nb 3 (RI.q_br q) = RI.NBLeave b' -> RB.br_have b' = 0 -> 1 <= n ->
  inf_loop_n IS.ivar_ref FL n w = (IA.SLeave, wbr w b') /\ brel (wbr w b') b'.
Proof.
  intros c q w b' n Hc Hi Hm Hl Enb Hv Hn.
  destruct (disp_td_leave c q w b' Hc Hi Hm Hl Enb Hv) as (D & Hb). split; [|exact Hb].
  unfold inf_loop_n. rewrite iterZ_step by lia. rewrite D. reflexivity.
Qed.

Lemma loop_len_leave2 : forall c q w q2 b' n, ctx_rel FL c -> inv w q ->
  Inflate14.inf_step14 c q = RI.InfCont q2 -> RI.q_mode q2 = RI.M_LEN_ -> RB.br_have (RI.q_br q2) < 6 ->
  RI.inf_fetch (RI.tbl_of (RI.q_st q2) (RI.t_lencode (RI.s_tab (RI.q_st q2))))
    (RI.t_lenbits (RI.s_tab (RI.q_st q2))) (RI.q_br q2) = RI.FetchLeave b' -> RB.br_have b' = 0 -> 2 <= n ->
  exists w2 wl, inf_loop_n IS.ivar_ref FL n w = (IA.SLeave, wl) /\ brel wl b' /\ IS.w_c wl = IS.w_c w2
    /\ IS.ir_put (IS.w_r wl) = IS.ir_put (IS.w_r w2) /\ IS.ir_ret (IS.w_r wl) = IS.ir_ret (IS.w_r w2) /\ inv w2 q2
    /\ IS.is_mode (IS.w_s wl) = IS.LEN.
Proof.
  intros c q w q2 b' n Hc Hi Es Hm2 Hv6 Ef Hv Hn.
  pose proof (trip_ok c w q Hc Hi) as T. rewrite Es in T. cbn [step_ok] in T.
  destruct (T ltac:(rewrite Hm2; discriminate)) as (w2 & Ew & Hi2).
  pose proof Hi2 as [H2 Ht2]. unfold imode in Ht2. rewrite Hm2 in Ht2.
  assert (Hi3 : inv (IS.wset_s w2 (IS.iset_mode (IS.w_s w2) IS.LEN)) (RI.qmode q2 RI.M_LEN)).
  { apply inv_blk; [|left; reflexivity].
    apply B_mode; [split; assumption | | reflexivity].
    apply (icore_not_head _ _ H2). rewrite Hm2. discriminate. }
  destruct (arm_LEN_leave _ (RI.qmode q2 RI.M_LEN) b' Hi3 eq_refl Hv6 Ef Hv) as (E3 & Hb3).
  eexists w2, _. split; [| split; [exact Hb3 | split; [reflexivity | split; [reflexivity | split; [reflexivity |
    split; [exact Hi2 | reflexivity]]]]]].
  unfold inf_loop_n. rewrite iterZ_step by lia.
  assert (D : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.dispatch IS.ivar_ref FL w = IS.ARun tt w2) by (rewrite <- Ew; reflexivity).
  rewrite D. cbv beta iota. rewrite iterZ_step by lia.
  pose proof (inv_mode w2 q2 Hi2) as HM2. rewrite Hm2 in HM2.
  assert (D2 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.dispatch IS.ivar_ref FL w2 = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LEN_ IS.ivar_ref w2) by (dispatch_to RI.M_LEN_; reflexivity).
  rewrite D2. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LEN_. cbn [IS.abind IA.set_mode IS.us].
  rewrite E3. reflexivity.
Qed.

Lemma lvs_td : forall c q0 K q' qL0 b', ctx_rel FL c -> Inflate14.inf_iter14 K c q0 = Some q' ->
  Inflate14.inf_step14 c q' = RI.InfLeave qL0 -> (RI.q_mode q' = RI.M_TYPE \/ RI.q_mode q' = RI.M_TYPEDO) ->
  RI.h_last (RI.s_hdr (RI.q_st q')) = 0 -> RI.inf_nb 3 (RI.q_br q') = RI.NBLeave b' -> RB.br_have b' = 0 -> LVSb c q0.
Proof.
  intros c q0 K q' qL0 b' Hc EK Es0 Hm Hl Enb Hv j q'' qL Ej Es r u Hi.
  pose proof (iter_leave_same j c q0 q'' qL K q' qL0 Ej Es EK Es0) as <-.
  rewrite (proj1 (disp_td_leave c q'' r b' Hc Hi Hm Hl Enb Hv)). discriminate.
Qed.

(** ** The zmodel's run from the fresh raw handle *)

Lemma s5_flush_td_raw : forall iwb F room k q' b', iwb_raw iwb ->
  Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud -> 0 <= room < 2 ^ 64 ->
  Inflate14.inf_iter14 k (RI.inf_ctx (rt_argsW iwb F room)) (RI.qmode (RI.inf_st0 (rt_argsW iwb F room)) RI.M_TYPEDO) = Some q' ->
  (RI.q_mode q' = RI.M_TYPE \/ RI.q_mode q' = RI.M_TYPEDO) -> RI.h_last (RI.s_hdr (RI.q_st q')) = 0 ->
  RI.inf_nb 3 (RI.q_br q') = RI.NBLeave b' -> RB.br_have b' = 0 ->
  exists w', inf_loop ivar_ref Z_NO_FLUSH (w0W iwb F room) = (SLeave, wbr w' b') /\ brel (wbr w' b') b' /\ inv w' q'.
Proof.
  intros iwb F room k q' b' Hr Hb Hlen Hn HI Hm Hl Enb Hv.
  assert (Hk : iwb_ok iwb) by (right; left; exact Hr).
  pose proof (entry_invR iwb F room Hr Hb Hlen ltac:(lia)) as Hinv.   (*          the U form's room < 2^64 *)
  pose proof (entry_ctxW iwb F room) as Hc.
  set (fu := inf_loop_fuel (w0W iwb F room)).
  set (m := Z.of_nat k + 2 + Z.abs fu).
  assert (NB : RI.q_mode q' <> RI.M_BAD) by (destruct Hm as [E|E]; rewrite E; discriminate).
  destruct (iter_ok k _ _ _ q' Hc Hinv HI NB (fu + m - 1) ltac:(unfold m; lia)) as (w' & E' & Hi').
  destruct (loop_td_leave _ q' w' b' (fu + m - 1 - Z.of_nat k) Hc Hi' Hm Hl Enb Hv ltac:(unfold m; lia)) as (EL & Hbr).
  exists w'. split; [| split; [exact Hbr | exact Hi']].
  apply (s5_loopS iwb F room m (wbr w' b') Hk Hb Hlen Hn ltac:(unfold m; lia)).
  unfold inf_loop_n at 1. rewrite iterZ_step by lia. rewrite (dispatch_w0R iwb F room Hr).
  exact (eq_trans E' EL).
Qed.

Lemma s5_flush_len_raw : forall iwb F room k q' q2 b', iwb_raw iwb ->
  Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud -> 0 <= room < 2 ^ 64 ->
  Inflate14.inf_iter14 k (RI.inf_ctx (rt_argsW iwb F room)) (RI.qmode (RI.inf_st0 (rt_argsW iwb F room)) RI.M_TYPEDO) = Some q' ->
  (RI.q_mode q' = RI.M_TYPE \/ RI.q_mode q' = RI.M_TYPEDO) ->
  Inflate14.inf_step14 (RI.inf_ctx (rt_argsW iwb F room)) q' = RI.InfCont q2 -> RI.q_mode q2 = RI.M_LEN_ ->
  RB.br_have (RI.q_br q2) < 6 ->
  RI.inf_fetch (RI.tbl_of (RI.q_st q2) (RI.t_lencode (RI.s_tab (RI.q_st q2))))
    (RI.t_lenbits (RI.s_tab (RI.q_st q2))) (RI.q_br q2) = RI.FetchLeave b' -> RB.br_have b' = 0 ->
  exists w2 wl, inf_loop ivar_ref Z_NO_FLUSH (w0W iwb F room) = (SLeave, wl) /\ brel wl b'
    /\ IS.w_c wl = IS.w_c w2 /\ IS.ir_put (IS.w_r wl) = IS.ir_put (IS.w_r w2)
    /\ IS.ir_ret (IS.w_r wl) = IS.ir_ret (IS.w_r w2) /\ inv w2 q2 /\ IS.is_mode (IS.w_s wl) = IS.LEN.
Proof.
  intros iwb F room k q' q2 b' Hr Hb Hlen Hn HI Hm Es Hm2 Hv6 Ef Hv.
  assert (Hk : iwb_ok iwb) by (right; left; exact Hr).
  pose proof (entry_invR iwb F room Hr Hb Hlen ltac:(lia)) as Hinv.   (*          the U form's room < 2^64 *)
  pose proof (entry_ctxW iwb F room) as Hc.
  set (fu := inf_loop_fuel (w0W iwb F room)).
  set (m := Z.of_nat k + 3 + Z.abs fu).
  assert (NB : RI.q_mode q' <> RI.M_BAD) by (destruct Hm as [E|E]; rewrite E; discriminate).
  destruct (iter_ok k _ _ _ q' Hc Hinv HI NB (fu + m - 1) ltac:(unfold m; lia)) as (w' & E' & Hi').
  destruct (loop_len_leave2 _ q' w' q2 b' (fu + m - 1 - Z.of_nat k) Hc Hi' Es Hm2 Hv6 Ef Hv ltac:(unfold m; lia))
    as (w2 & wl & EL & Hbr & Ec & Ep & Er & Hi2 & Hml).
  exists w2, wl. split; [| split; [exact Hbr | split; [exact Ec | split; [exact Ep | split; [exact Er |
    split; [exact Hi2 | exact Hml]]]]]].
  apply (s5_loopS iwb F room m wl Hk Hb Hlen Hn ltac:(unfold m; lia)).
  unfold inf_loop_n at 1. rewrite iterZ_step by lia. rewrite (dispatch_w0R iwb F room Hr).
  exact (eq_trans E' EL).
Qed.

End RtBudS.
