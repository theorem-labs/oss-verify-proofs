(* g-residue (inflate() G6 case H-W, the model side,           ): the header-run tie for a call that asks a window.
   Case W's model (A_infwWm.infw_W_modelA) names the hooked header loop's exit only through its result at every hook
   answer (lv_fin over lv_so at wh, record hd1). Against the machine's header run (J6U's padded loop from the
   head-erased twin, the head put back at hp <> 0): its record is hd1, and a live length of any leave result is the
   machine exit's length (InflateIeqHW.hloop_model_j6u, as A_infwH's HD / HLT; InflateHpTie.hm_exit_len with the
   flags, for live_length). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState InflateArms Inflate InflateInv InflateInvC GzHeader InflateHead InflateIeq InflateIeqH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeqHW InflateHmBridge InflateHpTie InflateCarDef
  InflateInvCall InflateInvApi InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiInflHmWU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZHooksD.
Import ListNotations.
Local Open Scope Z_scope.

Module HB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHmBridge.
Module HW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiInflHmWU.

(** the leave keeps the flags (InflateHmBridge.lv_so_mode's proof, for is_flags) *)
Lemma lv_pre_flagsH : forall w, is_flags (fst (HB.lv_pre w)) = is_flags (w_s (RESTORE w)).
Proof.
  intros w. unfold HB.lv_pre. cbv zeta.
  match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end;
    cbv beta iota delta [fst snd]; reflexivity.
Qed.

Lemma lv_so_flagsH : forall flush w a s', HB.lv_so flush w a = Some s' -> is_flags s' = is_flags (w_s w).
Proof.
  intros flush w a s' E. pose proof (lv_pre_flagsH w) as Ef. unfold HB.lv_so in E.
  destruct (HB.lv_need flush w); [| injection E as <-; exact Ef].
  destruct (is_window_blk (fst (HB.lv_pre w))).
  - injection E as <-. edestruct HB.uw_core_fields as (_ & _ & _ & F4 & _). rewrite F4. exact Ef.
  - destruct a as [[b g]|]; [| discriminate E]. injection E as <-.
    edestruct HB.uw_core_fields as (_ & _ & _ & F4 & _). rewrite F4.
    destruct (fst (HB.lv_pre w)); exact Ef.
Qed.

(** InflateHpTie.hm_exit_len off MEM, with the flags: a call's result off MEM is the header loop's exit state at the
    same length, mode and flags *)
Lemma hm_exit_lenW : forall iv {St} (hooks : zhooks St) s zc flush hd st x st',
  inflateStateCheck s = false ->
  inflate_hm iv hooks s zc flush hd st = MRet (x, st') ->
  is_mode (fst (fst x)) <> MEM ->
  exists stop w, inf_loop_h iv flush (HB.went s zc, hd) = (stop, (w, snd x))
    /\ is_length (fst (fst x)) = is_length (w_s w) /\ is_mode (fst (fst x)) = is_mode (w_s w)
    /\ is_flags (fst (fst x)) = is_flags (w_s w).
Proof.
  intros iv St hooks s zc flush hd st x st' Hc H HM.
  rewrite (HB.inflate_hm_went iv hooks s zc flush hd Hc) in H.
  destruct (inf_loop_h iv flush (HB.went s zc, hd)) as [stop [w hd1]] eqn:EL.
  destruct stop as [|rc].
  - unfold sbind in H. destruct (inf_leave_h hooks flush w st) as [[r st1]| | |] eqn:EH; cbn [mbind] in H;
      try discriminate H.
    unfold sret in H. injection H as <- _. cbn [fst snd] in HM |- *.
    destruct (HB.inf_leave_h_ret hooks flush w st r st1 EH) as [a ->].
    destruct (HB.lv_so flush w a) as [s'|] eqn:SO; cbn [HB.lv_fin fst] in HM |- *.
    + exists SLeave, w. split; [reflexivity|].
      split; [exact (InflateHpTie.lv_so_length flush w a s' SO)|].
      split; [exact (HB.lv_so_mode flush w a s' SO) | exact (lv_so_flagsH flush w a s' SO)].
    + exfalso. apply HM. reflexivity.
  - unfold sret in H. injection H as <- _. cbn [fst snd].
    exists (SRet rc), w. split; [reflexivity| split; [reflexivity| split; reflexivity]].
Qed.

(** the tie: the model's record is the machine run's, and a live length of a leave result is the machine exit's *)
Lemma hw_tieA : forall flush ist sT zc hd hp (req garb : Z -> Z -> Z) wh hd1 stop x',
  InflateCarDef.CAR ist -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> SEQ ist sT ->
  is_head ist <> 0 -> hp <> 0 -> inflateStateCheck ist = false ->
  (forall g, exists g', inflate_hm ivar_16 (ZHooksD.hooksD req garb) ist zc flush hd g
                        = MRet ((HB.lv_fin flush wh (HB.lv_so flush wh (HW.hk_ans garb g)), hd1), g')) ->
  inf_loop_h ivar_16 flush
    (InflatePHead.whd (wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall zc))) hp, hd) = (stop, x') ->
  hd1 = snd x'
  /\ (forall a, let s := fst (HB.lv_fin flush wh (HB.lv_so flush wh a)) in
        live_length s = true \/ hlen_live (is_mode s) = true -> is_length s = is_length (w_s (fst x'))).
Proof.
  intros flush ist sT zc hd hp req garb wh hd1 stop x' CARi ZC N4 SQ H0 HP0 Hc EALL EQ.
  pose proof (InflateHpTie.idisp_hl flush) as IDH.
  pose proof (InflateHpTie.seq_hlenq ist sT SQ) as HLq.
  destruct (InflateIeqHW.hloop_model_j6u flush ist sT zc hd hp IDH CARi ZC N4 SQ HLq H0 HP0) as (_ & EG & HWQ).
  rewrite EQ in EG, HWQ. cbn [fst snd] in EG, HWQ.
  (* the hooks at tick 0 of an empty schedule grant *)
  destruct (EALL (ZHooksD.mkG 0 0 [] [])) as (g' & E1).
  assert (EA : HW.hk_ans garb (ZHooksD.mkG 0 0 [] []) = Some (Z.to_N 0, garb 0)) by reflexivity.
  rewrite EA in E1.
  destruct (HB.lv_so flush wh (Some (Z.to_N 0, garb 0))) as [s1|] eqn:SO1.
  2: { exfalso. revert SO1. unfold HB.lv_so. destruct (HB.lv_need flush wh);
       [destruct (is_window_blk (fst (HB.lv_pre wh)))|]; discriminate. }
  try rewrite SO1 in E1. cbn [HB.lv_fin] in E1.
  pose proof (InflateIeqHW.inflate_hm_hd ivar_16 (ZHooksD.hooksD req garb) ist zc flush hd _ _ _ Hc E1) as HD1.
  rewrite HB.went_W1M in HD1. cbn [snd] in HD1.
  split; [rewrite HD1; exact EG|].
  intros a. cbv zeta. intros LV.
  destruct (HB.lv_so flush wh a) as [s'|] eqn:SO; cbn [HB.lv_fin fst] in LV |- *.
  2: { exfalso.
       assert (F1 : live_length (iset_mode (fst (HB.lv_pre wh)) MEM) = false) by reflexivity.
       assert (F2 : hlen_live (is_mode (iset_mode (fst (HB.lv_pre wh)) MEM)) = false) by reflexivity.
       rewrite F1, F2 in LV. destruct LV as [LV|LV]; discriminate LV. }
  pose proof (InflateHpTie.lv_so_length flush wh a s' SO) as L'.
  pose proof (HB.lv_so_mode flush wh a s' SO) as M'.
  pose proof (lv_so_flagsH flush wh a s' SO) as F'.
  pose proof (InflateHpTie.lv_so_length flush wh _ s1 SO1) as L1.
  pose proof (HB.lv_so_mode flush wh _ s1 SO1) as M1.
  pose proof (lv_so_flagsH flush wh _ s1 SO1) as F1.
  assert (HM1 : is_mode s1 <> MEM).
  { intros EM. rewrite M1, <- M' in EM.
    destruct LV as [LV|LV]; unfold live_length, hlen_live in LV; cbv zeta in LV; rewrite EM in LV;
      vm_compute in LV; discriminate LV. }
  destruct (hm_exit_lenW ivar_16 (ZHooksD.hooksD req garb) ist zc flush hd _ _ _ Hc E1 HM1)
    as (stop1 & w & EL & Lw & Mw & Fw).
  cbn [fst snd] in EL, Lw, Mw, Fw.
  rewrite HB.went_W1M in EL. rewrite EL in HWQ. cbn [fst snd] in HWQ.
  (* zlib 1.4 (                 ): hloop_model_j6u relates the exit records at SOME total_in tq (the lead's 1.4
     statement); the length clause does not look at it *)
  destruct HWQ as (tq & HWQ & _).
  destruct HWQ as (_ & _ & _ & (SX & _ & _)).
  destruct SX as (_ & _ & SL & _).
  assert (ETS : forall w0 t0, w_s (wpad (InflatePad.tin_set w0 t0)) = w_s (wpad w0))
    by (intros [? ? ?] ?; reflexivity).
  rewrite ?(ETS w tq) in SL.
  rewrite L', <- L1, Lw. symmetry.
  assert (EM : is_mode (w_s w) = is_mode s') by congruence.
  assert (EF : is_flags (w_s w) = is_flags s') by congruence.
  assert (LVw : live_length (w_s (wpad w)) = true \/ hlen_live (is_mode (w_s (wpad w))) = true).
  { change (live_length (w_s w) = true \/ hlen_live (is_mode (w_s w)) = true).
    unfold live_length. rewrite EM, EF. exact LV. }
  exact (SL LVw).
Qed.
