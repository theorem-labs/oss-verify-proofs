(* U twin of                       (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * BridgeW.Infl.ILoopS — piece (b4) of IH3 (iii), part 5: the lockstep loop up to a starving leave
    (pc-inflate,           ;       ).
    - [iter_ok]: RT's k continuing trips to a non-BAD state are S5's k running trips, [inv] kept (IStep.trip_ok);
    - [loop_type_leave]: from TYPE, a starving block header: S5's loop leaves at once, at RT's reader;
    - [loop_len_leave]: from TYPE, the fixed arm, then LEN starving on its root fetch: S5's loop leaves after
      one running trip, at RT's reader. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require InflateArms.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require ZBitsIn.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.BridgeM Require Import IRelArr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeM.IRelInfl.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.BridgeM Require S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees Require Import UB.Spec.PngModel.Inflate14.                                    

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
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
(* kitfix4 alias stage: Module IAU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU expanded *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma iter_ok : forall k c q w q', ctx_rel FL c -> inv w q -> Inflate14.inf_iter14 k c q = Some q' ->
  RI.q_mode q' <> RI.M_BAD -> forall n, Z.of_nat k <= n ->
  exists w', inf_loop_n IS.ivar_ref FL n w = inf_loop_n IS.ivar_ref FL (n - Z.of_nat k) w' /\ inv w' q'.
Proof.
  induction k as [|k IH]; intros c q w q' Hc Hi HI Hb n Hn.
  - cbn [Inflate14.inf_iter14] in HI. injection HI as <-. exists w. split; [f_equal; lia | exact Hi].
  - cbn [Inflate14.inf_iter14] in HI.
    pose proof (trip_ok c w q Hc Hi) as T.
    destruct (Inflate14.inf_step14 c q) as [q1|q1|q1 rc|m|] eqn:Es; try discriminate HI.
    cbn [step_ok] in T.
    assert (Hnb : RI.q_mode q1 <> RI.M_BAD).
    { intros E. destruct k as [|k].
      - cbn [Inflate14.inf_iter14] in HI. injection HI as <-. exact (Hb E).
      - cbn [Inflate14.inf_iter14] in HI. unfold Inflate14.inf_step14 in HI. rewrite E in HI. cbn in HI. discriminate HI. }
    destruct (T Hnb) as (w1 & Ew & Hi1).
    destruct (IH c q1 w1 q' Hc Hi1 HI Hb (n - 1) ltac:(lia)) as (w' & E' & Hi').
    exists w'. split; [| exact Hi'].
    unfold inf_loop_n at 1. rewrite iterZ_step by lia. rewrite Ew.
    replace (n - Z.of_nat (S k)) with (n - 1 - Z.of_nat k) by lia. exact E'.
Qed.

Lemma loop_type_leave : forall c q w b' n, ctx_rel FL c -> inv w q -> RI.q_mode q = RI.M_TYPE ->
  RI.h_last (RI.s_hdr (RI.q_st q)) = 0 -> RI.inf_nb 3 (RI.q_br q) = RI.NBLeave b' -> RB.br_have b' = 0 -> 1 <= n ->
  inf_loop_n IS.ivar_ref FL n w = (IA.SLeave, wbr w b') /\ brel (wbr w b') b'.
Proof.
  intros c q w b' n Hc Hi Hm Hl Enb Hv Hn.
  pose proof (inv_mode w q Hi) as HM. rewrite Hm in HM.
  destruct (arm_TYPE_leave c w q b' Hc (proj1 Hi) Hl Enb Hv) as (E & Hb).
  split; [| exact Hb].
  unfold inf_loop_n. rewrite iterZ_step by lia.
  assert (D : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.dispatch IS.ivar_ref FL w = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_TYPE IS.ivar_ref FL w) by (dispatch_to RI.M_TYPE; reflexivity).
  rewrite D, E. reflexivity.
Qed.

Lemma loop_len_leave : forall c q w q2 b' n, ctx_rel FL c -> inv w q -> RI.q_mode q = RI.M_TYPE ->
  Inflate14.inf_step14 c q = RI.InfCont q2 -> RI.q_mode q2 = RI.M_LEN_ -> RB.br_have (RI.q_br q2) < 6 ->
  RI.inf_fetch (RI.tbl_of (RI.q_st q2) (RI.t_lencode (RI.s_tab (RI.q_st q2))))
    (RI.t_lenbits (RI.s_tab (RI.q_st q2))) (RI.q_br q2) = RI.FetchLeave b' -> RB.br_have b' = 0 -> 2 <= n ->
  exists w2 wl, inf_loop_n IS.ivar_ref FL n w = (IA.SLeave, wl) /\ brel wl b' /\ IS.w_c wl = IS.w_c w2
    /\ IS.ir_put (IS.w_r wl) = IS.ir_put (IS.w_r w2) /\ IS.ir_ret (IS.w_r wl) = IS.ir_ret (IS.w_r w2) /\ inv w2 q2
    /\ IS.is_mode (IS.w_s wl) = IS.LEN.
Proof.
  intros c q w q2 b' n Hc Hi Hm Es Hm2 Hv6 Ef Hv Hn.
  pose proof (trip_ok c w q Hc Hi) as T. rewrite Es in T. cbn [step_ok] in T.
  destruct (T ltac:(rewrite Hm2; discriminate)) as (w2 & Ew & Hi2).
  (* LEN_ falls into LEN with the mode set *)
  pose proof Hi2 as [H2 Ht2]. unfold imode in Ht2. rewrite Hm2 in Ht2.
  assert (Hi3 : inv (IS.wset_s w2 (IS.iset_mode (IS.w_s w2) IS.LEN)) (RI.qmode q2 RI.M_LEN)).
  { apply inv_blk; [|left; reflexivity].
    apply B_mode; [split; assumption | | reflexivity].
    apply (icore_not_head _ _ H2). rewrite Hm2. discriminate. }
  destruct (arm_LEN_leave _ (RI.qmode q2 RI.M_LEN) b' Hi3 eq_refl Hv6 Ef Hv) as (E3 & Hb3).
  eexists w2, _. split; [| split; [exact Hb3 | split; [reflexivity | split; [reflexivity | split; [reflexivity |
    split; [exact Hi2 | reflexivity]]]]]].
  unfold inf_loop_n. rewrite iterZ_step by lia.
  pose proof (inv_mode w q Hi) as HM. rewrite Hm in HM.
  assert (D : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.dispatch IS.ivar_ref FL w = IS.ARun tt w2).
  { rewrite <- Ew. (* trip_ok's S5 side is IAU.dispatch at FL *) reflexivity. }
  rewrite D. cbv beta iota. rewrite iterZ_step by lia.
  pose proof (inv_mode w2 q2 Hi2) as HM2. rewrite Hm2 in HM2.
  assert (D2 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.dispatch IS.ivar_ref FL w2 = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LEN_ IS.ivar_ref w2) by (dispatch_to RI.M_LEN_; reflexivity).
  rewrite D2. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LEN_. cbn [IS.abind IA.set_mode IS.us].
  rewrite E3. reflexivity.
Qed.

End RtBudS.
