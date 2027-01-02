(*                      THE ROW FILE (                  the head + the tail's composition; the tail's phases, each its seat's published text: D               Pf/AU_A10_tail         , R                Pf/AU_A10_tailR          over Pf/AU_A10_cutRS         , C           Pf/AU_A10_tailC          over Pf/AU_A10_cutCS         , E           Pf/AU_A10_cutE          over Pf/AU_A10_cutES         ) (row AU_A10,              ;            's rulings        /        /        /       ): THE AU_A10 ROW
   PROOF, arm 10 (def_push) of target_run on the AU image (r2 ASAN+UBSAN pin 82286177), over      ; the head push10_A_r2 :
   arm_stmtA ... 10 at the instance LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA / LibRepA.hpA,
   from the entry (target_run+0x1c38) to the jal deflate (+0x1df4), ending in the cut p10cutD (Pf/AU_A10_cutS.p10cutD_stmt;
   its proof, the tail, is              's Pf/AU_A10_tail). The head is          's AU_A20 head push_A_r2 (published
            l.3840-4329) carried to arm 10: want_def ED.3 (WD3) for want_inf, stage SC_IN K_RAW, dsl_choice 7 over my flushes
   table P10_FLUSHES, hd_get (ds_gzhead ds), the K_DEF stream rep (ZdRepA.srep_defA, as AU_A13_proof), and my walk
   (                .. walkZ) for AU_A20_walk1. Helper lemmas                      (not placed) are marked so, word for word.
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateGz ZApiMisc GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_notemsgS A_minvA A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP MsgsTopA A_hnslotA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_def_siteA_r2 stage_siteAo_r2 dsl_u8_specA_r2
  note_siteA_r2 acct_post_r2 acct_tailK_r2 report_siteGP_r2 note_counters_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKitM2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA StackA ShadowWrA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA A_hsiteA A_zallocA AFpZoneA ArmKit25A A_ksiteA A_cstrWA ASpKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFpZone AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF AU_A16_proof AU_A15_hn AU_A15_exit
  AU_A02_proof AU_A26_frame AU_A13_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A10_base AU_A10_walkP AU_A10_walkZ AU_A10_cutS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A10.   (* the row statement, RA-1 ed.2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BudKeepC.      (* PSd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_nsiteSo A_rsiteSo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_okitA RelroCellsA A_refileIG A_wdsiteA A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2 acct_tailK_r2_proof acct_post_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpPres ArmReadA A_hsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require deflate_push_siteA_r2 hset_siteA_r2_munch.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_kcurDS A_notemsgS ErrMsgsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A10_cutE AU_A10_tailC AU_A10_cutRS AU_A10_tailR AU_A10_tail.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.
Local Notation wz z := (Z_to_bv 64 z).
Local Ltac zlenS := cbv beta delta [ZIface.zlength Prelim.zlength] in *.
(**      inside a sub-proof, drop the context's disjunctions before lia (each one doubles its work) *)
Ltac nodj10h := repeat match goal with H : _ \/ _ |- _ => clear H end.

(** the entry: op-table word 10 *)
Lemma AU10_ENTRY_arm : AU_A10_base.P10_ENTRY = A_ARM_ENTRY 10.
Proof. vm_compute. reflexivity. Qed.

(** dsl.c's flushes[b % 7] (= b % 7) as the walk's register value *)
Lemma flush_eq10 : forall b, 0 <= b < 256 ->
  ZArmsGen.def_flushes (if (7 =? 0)%N then 0%N else (Z.to_N b mod 7)%N) = b mod 7.
Proof.
  intros b H. change (if (7 =? 0)%N then 0%N else (Z.to_N b mod 7)%N) with (Z.to_N b mod Z.to_N 7)%N.
  rewrite <- Z2N.inj_mod by lia.
  assert (C : b mod 7 = 0 \/ b mod 7 = 1 \/ b mod 7 = 2 \/ b mod 7 = 3 \/ b mod 7 = 4 \/ b mod 7 = 5 \/ b mod 7 = 6)
    by (pose proof (Z.mod_pos_bound b 7 ltac:(lia)); lia).
  destruct C as [E|[E|[E|[E|[E|[E|E]]]]]]; rewrite E; reflexivity.
Qed.

(** flushes[fl]'s shadow byte from the 28-byte global's shz (the twin of         's flush_sh20A; the table is 8-aligned:
    entries 0 .. 5 in three full granules, entry 6 in the last, partial one) *)
Lemma flush_sh10A : forall (m : word -> option byte) fl, shz psegs m AU_A10_base.P10_FLUSHES 28 -> 0 <= fl < 7 ->
  exists kf, u8ro psegs m (Z.shiftr (AU_A10_base.P10_FLUSHES + 4 * fl) 3 + SHB) [Z_to_bv 8 kf]
    /\ (kf = 0 \/ (1 <= kf <= 7 /\ (AU_A10_base.P10_FLUSHES + 4 * fl) mod 8 + 3 < kf)).
Proof.
  intros m fl (r & SL & U) FL. unfold shz_bytes in U.
  replace (nshz AU_A10_base.P10_FLUSHES 28) with 4%nat in U by (vm_compute; reflexivity).
  cbn [Nat.pred repeat app] in U. unfold u8ro, shadow_of in *.
  change [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 r]
    with ([Z_to_bv 8 0] ++ [Z_to_bv 8 0] ++ [Z_to_bv 8 0] ++ [Z_to_bv 8 r]) in U.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app in U. destruct U as [U0 U123].
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app in U123. destruct U123 as [U1 U23].
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app in U23. destruct U23 as [U2 U3].
  cbn [length Z.of_nat Pos.of_succ_nat] in U1, U2, U3.
  assert (C : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4 \/ fl = 5 \/ fl = 6) by lia.
  destruct C as [E|[E|[E|[E|[E|[E|E]]]]]]; subst fl.
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (AU_A10_base.P10_FLUSHES + 4 * 0) 3 + SHB) with (Z.shiftr AU_A10_base.P10_FLUSHES 3 + SHB) by reflexivity.
    exact U0.
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (AU_A10_base.P10_FLUSHES + 4 * 1) 3 + SHB) with (Z.shiftr AU_A10_base.P10_FLUSHES 3 + SHB) by reflexivity.
    exact U0.
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (AU_A10_base.P10_FLUSHES + 4 * 2) 3 + SHB) with (Z.shiftr AU_A10_base.P10_FLUSHES 3 + SHB + 1) by reflexivity.
    exact U1.
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (AU_A10_base.P10_FLUSHES + 4 * 3) 3 + SHB) with (Z.shiftr AU_A10_base.P10_FLUSHES 3 + SHB + 1) by reflexivity.
    exact U1.
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (AU_A10_base.P10_FLUSHES + 4 * 4) 3 + SHB) with (Z.shiftr AU_A10_base.P10_FLUSHES 3 + SHB + 1 + 1)
      by reflexivity.
    exact U2.
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (AU_A10_base.P10_FLUSHES + 4 * 5) 3 + SHB) with (Z.shiftr AU_A10_base.P10_FLUSHES 3 + SHB + 1 + 1)
      by reflexivity.
    exact U2.
  - exists r. split.
    + replace (Z.shiftr (AU_A10_base.P10_FLUSHES + 4 * 6) 3 + SHB) with (Z.shiftr AU_A10_base.P10_FLUSHES 3 + SHB + 1 + 1 + 1)
        by reflexivity.
      exact U3.
    + unfold shz_last_ok in SL. destruct SL as [SL|SL]; [left; exact SL| right].
      replace ((AU_A10_base.P10_FLUSHES + 4 * 6) mod 8) with 0 by (vm_compute; reflexivity).
      replace ((AU_A10_base.P10_FLUSHES + 28 - 1) mod 8) with 3 in SL by (vm_compute; reflexivity).
      lia.
Qed.

(** the stream's first five shadow bytes (granules 0 .. 4 of its 112 bytes), as my walk's z5 run *)
Lemma shz5_10 {rc : runConstT} : forall (m : word -> option byte) pv, shz0 psegs m pv 112 -> pv mod 8 = 0 -> 0 <= pv ->
  pv + 112 <= 2 ^ 60 -> u8ro psegs m (Z.shiftr pv 3 + SHB) AU_A10_base.z5.
Proof.
  intros m pv SZ P8 P0 PT.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m pv 112 pv 40 P0
                ltac:(lia) ltac:(lia) ltac:(lia) PT SZ) as S.
  unfold shz0, shadow_of in S.
  replace (nshz pv 40) with 5%nat in S.
  - exact S.
  - unfold nshz. replace (Z.shiftr (pv + 40 - 1) 3 - Z.shiftr pv 3 + 1) with 5; [reflexivity|].
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

                                                                         
Lemma cb_word_headA {rc : runConstT} : forall (m : word -> option byte) A n j, (8 <= n)%nat ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [CB n j] ->
  exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [C8 w].
Proof.
  intros m A n j Hn R.
  pose proof (rw_cells_split_CB psegs m A [] n j [] [8%nat; (n - 8)%nat] R ltac:(cbn [sum_nat]; lia)) as R2.
  cbn [mk_CB_cells app] in R2.
  change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A
            ([CB 8 (firstn 8 j)] ++ [CB (n - 8) (firstn (n - 8) (skipn 8 j))])) in R2.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app in R2. destruct R2 as [R8 _].
  eexists. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.rw_cells_CB8_C8A m A _ R8).
Qed.

                                                                         
Lemma scio_slotA {rc : runConstT} : forall F (m : word -> option byte), pslotsA F m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 424)
    [C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE)]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 440)
    [C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE)].
Proof.
  intros F m (s & SC & R1 & R2 & R3 & R4).
  assert (E1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_sco s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE)
    by (unfold slots_ctxA in SC; cbv zeta in SC; tauto).
  assert (E2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_sci s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE)
    by (unfold slots_ctxA in SC; cbv zeta in SC; tauto).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells in R4.
  cbn [map] in R4.
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_; _; _; _; _; _; _] _) R4) as [_ R4b].
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _) R4b) as [R424 R4c].
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _) R4c) as [_ R4d].
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _) R4d) as [R440 _].
  rewrite E1 in R424. rewrite E2 in R440.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in R424, R440.
  cbn [cells_size csize Nat.add] in R424, R440.
  split; [eapply AU_A02_proof.rw_cells_eqaddrA; [exact R424| lia]
         | eapply AU_A02_proof.rw_cells_eqaddrA; [exact R440| lia]].
Qed.

                                                                         
Lemma shb_slotA {rc : runConstT} : forall F (m : word -> option byte), pslotsA F m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 392) [C8 (wz SHB)].
Proof.
  intros F m (s & SC & R1 & R2 & R3 & R4).
  assert (E : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_shoff s = SHB)
    by (unfold slots_ctxA in SC; cbv zeta in SC; tauto).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells in R4.
  cbn [map] in R4.
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_; _; _] _) R4) as [_ R4b].
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _) R4b) as [R392 _].
  rewrite E in R392. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in R392.
  cbn [cells_size csize Nat.add] in R392.
  eapply AU_A02_proof.rw_cells_eqaddrA; [exact R392| lia].
Qed.

                                                                         
Lemma u8DA_keep20 : forall d : DS,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d))
    = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d))
    = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d))
    = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d))
    = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d))
    = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d.
Proof.
  intros d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d);
    destruct d; cbn; repeat split.
Qed.

                                                                         
Lemma znth_rng20 : forall l i, Forall (fun b => 0 <= b < 256) l -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth l i < 256.
Proof.
  intros l i H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth. destruct (i <? 0); [lia|].
  destruct (Nat.lt_ge_cases (Z.to_nat i) (length l)) as [L|L].
  - rewrite Forall_forall in H. apply H. apply nth_In. exact L.
  - rewrite nth_overflow by exact L. lia.
Qed.

                                                                         
Lemma u8DA_rng20 : forall d : DS, Forall (fun b => 0 <= b < 256) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d) ->
  0 <= fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d) < 256.
Proof.
  intros d H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d);
    cbn [fst]; [lia| apply znth_rng20; exact H].
Qed.

                                                                         
Lemma cap_eq20 : forall x, 0 <= x ->
  Z.of_N ((Z.to_N x) mod ((if (DSL_BUF_MAX Lz <? SC_OUT)%N then DSL_BUF_MAX Lz else SC_OUT) + 1))%N = x mod 16385.
Proof.
  intros x H. change ((if (DSL_BUF_MAX Lz <? SC_OUT)%N then DSL_BUF_MAX Lz else SC_OUT) + 1)%N with 16385%N.
  rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity.
Qed.

                                                                         
Lemma regs_spA : forall F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6, ac_s1 F = ac_sp F ->
  mkR ra (wz (ac_sp F)) gp tp t0 t1 t2 s0 (wz (ac_sp F)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (ac_fr F + 160)) s6
      (wz (shadow_of (ac_fr F))) (wz 1) s9 (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6
  = arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6.
Proof. intros. unfold arm_regsA. rewrite H. reflexivity. Qed.


Section Arm10AI.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  (** the op's model equation (closes by reflexivity at z_stepD_all .. 10,       Z10_refl) *)
  Hypothesis Z10 : zstepD 10%N = ZArmsGen.op_def_push_r2 (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis LR_FRAMEc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIBA.
  Hypothesis GS_FRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis LR_VM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA LIBA.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis STAGE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_siteAo_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis WD3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_def_siteA_r2_stmt3 RESV LIBA HPA AI glob_shzA.
  (** the flushes table's shadow (the twin of AU_A20's GS_FL20: dsl.c's deflate flushes[7], 28 bytes) *)
  Hypothesis GS_FL10 : forall m, glob_shzA m -> shz psegs m AU_A10_base.P10_FLUSHES 28.
  (** the tail's hypotheses (             's Pf/AU_A10_tail.p10cutD takes them in this order; AU_A20's l.580-611 texts with
      arm 10's sites): the call (deflate_push_siteA_r2 ed.2), dsl_hset with its frame (the sibling hset_siteA_r2_munch), the
      note / report / counters / msg sites, the msg texts, HEAPFK, and keep + the cursor clears for K_DEF (A_kcurDS) *)
  Hypothesis DPUSH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2.deflate_push_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis HSETm : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2_munch.hset_siteA_r2_stmtm LIBA HPA AI glob_shzA.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis report_siteGP_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.report_siteGP_r2.report_siteGP_r2_stmt
                                  LIBA HPA AI glob_shzA.
  Hypothesis note_counters_siteA_r2 :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_counters_siteA_r2.note_counters_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis NMSG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.note_msg_siteAo_stmt LIBA HPA AI glob_shzA.
  (** the deflate stream's msg texts (                            ; p10cutR's Section, right after NMSG): the deflate twin of
      AU_A20's MSGB_A / MSGS (inflate ids 10 .. 27), as AU_A03 / AU_A04_tl; closed at the composition by
      ErrMsgsTopA.errmsgs_topA *)
  Hypothesis ERRMSGS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ErrMsgsA.errmsgs_lawA glob_shzA.
  Hypothesis HEAPFK : forall L RNG st LB m p A n,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= A.
  Hypothesis KCUR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_kcurDS.keep_cur_defA_stmt RESV LIBA HPA AI glob_shzA.
  (** the rc map's shadow (                         ; phase E's, the twin of AU_A20's GS_FL20) *)
  Hypothesis GS_RC10 : forall m, glob_shzA m -> shz psegs m AU_A10_base.P10_RCMAP 28.
                                                                         
  Lemma u8_step20A : forall F RNG (d : DS) s m c {B}
      (k : Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj B)
      Q (FR : bvmap 5 word) (fc : bv 32)
      (ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    actx_okA F -> fpA F RNG -> MemInvAc LIBA HPA AI glob_shzA F RNG d s m c -> 0 < zlength (d_prog d) ->
    (forall (m' : mem) (x1' x11' x12' x13' x14' x15' : word),
       MemInvAc LIBA HPA AI glob_shzA F RNG (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)) s m'
         (set_pc c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc c)) ->
       presFA AI F (winVA F) m m' ->
       munch [(V_A F + 16, V_A F + 24); (ac_sp F - 16, ac_sp F)] m m' -> wmono psegs m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
         (k (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d))
            (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d))) s Q
         (MS (mkR x1' (wz (ac_sp F)) x3 x4 x5 x6 x7 x8 x9 (wz (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)))
                  x11' x12' x13' x14' x15' x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             FR (MState.ret_pc ra) fc None m' (seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8 k d) s Q
      (MS (mkR ra (wz (ac_sp F)) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.A_DSL_U8F) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG d s m c B k Q FR fc ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
           x27 x28 x29 x30 x31 AOK FP MC PLP KC.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG d s m c) MC)
      as (LA & LBL & errv & MO).
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA LIBA HPA AI glob_shzA F RNG d s m c
                  (actx_okA_site F AOK) MC PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RV0 & RP0 & VIM0 & PL0).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP
                  (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, IB1, IB3. cbn [fst snd] in BK, BS, BT, IB1, IB3.
    assert (INBL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
        with (to_ablock (pb, Ab, nb)). apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l. apply in_or_app. left.
      exact INB. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.blk_rng_subA AI _ _ _ _ _ pb Ab nb (mv_prog c) (mv_prog_len c) HP INBL)
      as RPG.
    rewrite E1, E2 in RPG. unfold zlength in *.
    (* the model: dsl_u8 = u8DA *)
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA); [intros st0; reflexivity|].
    (* the machine: dsl_u8 (the placed site proof) *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (ac_sp F) (V_A F) c
                (to_bytes (d_prog d)) (ac_lo F) m FR fc);
        [ exact V | exact PB | exact MI | exact PRE | exact STK | lia | lia
        | right; unfold VSIZE in *; lia | rewrite E1, E2; lia | exact PL0 | exact SHB0 | exact SZV0
        | exact SZP0 | exact RV0 | exact RP0 | exact VIM0
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
        | exact FIMG | exact FV | exact FVS
        | rewrite E1, E2; apply RPG; lia | rewrite E1, E2; apply RPG; lia ]. }
    intros ms' POST. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.dsl_u8_postA in POST.
    destruct POST as (x1' & x11' & x12' & x13' & x14' & x15' & m' & -> & MU & WM & MI' & V' & PB' & ST' & _).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    destruct (AU_A15_exit.u8_closeA LIBA HPA AI glob_shzA LR_FRAMEc LR_VM LAWS F RNG d s m m' c MC AOK V' MI' ST' MU WM)
      as (UV & MC' & PR').
    rewrite <- UV.
    exact (KC m' x1' x11' x12' x13' x14' x15' MC' PR' MU WM MI').
  Qed.

  (** separation side goals over the shadow map (in a cleared context; f10e163c's sep20 over P10_FLUSHES) *)
  Ltac sep10h := unfold SHB, AU_A10_base.P10_FLUSHES in *; rewrite ?Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *;
    Z.div_mod_to_equations; lia.

  (** THE HEAD (      its Qed ends in the cut p10cutD at the jal deflate, the tail's statement Pf/AU_A10_cutS) *)
  Theorem push10_A_r2 : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIBA HPA AI glob_shzA 10%N.
  Proof.
    pose proof (AU_A10_tail.p10cutD RESV AI glob_shzA LR_FRAMEc GS_FRAME LAWS DPUSH HSETm note_siteA_r2 HEAPFK (AU_A10_tailR.p10cutR_of RESV AI glob_shzA report_siteGP_r2 note_counters_siteA_r2 NMSG ERRMSGS (AU_A10_tailC.p10cutC_of RESV AI glob_shzA KCUR (AU_A10_cutE.p10cutE RESV AI glob_shzA LR_FRAMEc LR_VM LAWS GS_RC10)))) as CUTD.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK ES1 S1T FP [c MC] PSL PSC DI ROOM ARS NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & SMF3x & U2 & U1 & VR & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (actx_okA_site F AOK) as AOKs.
    unfold ARM_STACK_A in LOS.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FFK & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct ROOM as (ROOM0 & PRG).
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG d s m c) MC)
      as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 10%N d)
      with (zstepD 10%N d).
    rewrite Z10. unfold ZArmsGen.op_def_push_r2.
    change (ZArmsGen.want_def (amallocD RESV) afreeD psa_so set_so_psa)
      with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_defA RESV).
    unfold arm_regsA. rewrite <- AU10_ENTRY_arm.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    (* ---- the scratch statics and their blocks: sc_in's payload A1 + 16, sc_out's A2 + 16 ---- *)
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.sc_bases as (SCB1 & SCB2 & SCB3 & SCB4).
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                       & C1 & C2 & C3 & C4 & J1 & J2 & J3).
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity. }
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; left; reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m _ HP IN1L) as (BK1 & _ & BT1).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m _ HP IN2L) as (BK2 & _ & BT2).
    unfold ab3_addr, ab3_size in BK1, BT1, BK2, BT2. cbn [fst snd] in BK1, BT1, BK2, BT2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK1, BK2.
    assert (BK1' : AddrAU.img_hi <= A1) by (clear - BK1; lia).
    assert (BK2' : AddrAU.img_hi <= A2) by (clear - BK2; lia).
    (* ---- hn's word: the first word of scratch run 4 (s1 + 504) ---- *)
    pose proof PSC as (_ & _ & _ & (j4 & SC4) & _).
    destruct (cb_word_headA m _ 32 j4 ltac:(lia) SC4) as (w504 & S504).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in S504. rewrite ES1 in S504.
    rewrite ES1.
    assert (RSB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ac_sp F) 536)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| nodj10h; lia| nodj10h; lia]).
    (* ==== target_run+0x1c38: hn := 0 (s1 + 504) ; want_def(V, &hn) ==== *)
    eapply (AU_A10_walkP.au10_s0 FR fc _ RNG m (ac_sp F) (V_A F) w504);
      [ nodj10h; lia | nodj10h; lia | exact MI | exact S504
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSB| nodj10h; lia| nodj10h; lia] | ].
    intros m1 MU1 WM1 MI1 H504.
    replace (ac_sp F + 512) with (ac_sp F + 504 + 8) in MU1 by lia.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    (* ---- the invariant across the hn store (A_hnslotA) ---- *)
    assert (MO1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo LIBA HPA AI glob_shzA F RNG d s m1 c LA LBL errv)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.minvo_hnA LIBA HPA AI glob_shzA LR_FRAMEc GS_FRAME
                  F RNG d s m m1 c LA LBL errv (ac_sp F + 504) AOKs MO MU1 WM1 MI1 ltac:(lia) ltac:(lia)).
    pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZS1 & SW1 & _).
    destruct (AU_A16_proof.stk_room_subA m1 (ac_sp F) ARM_STACK_A
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.WD_STACK_A
                ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.WD_STACK_A,
                        KILL_STACK_A in *; lia)
                ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) SZS1 SW1) as (SZWI & SWWI).
    (* hn's zero shadow, from scratch run 4's, across the hn store *)
    assert (SZhn : shz0 psegs m1 (ac_sp F + 504) 8).
    { pose proof PSC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Z4 & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in Z4. rewrite ES1 in Z4.
      assert (Z8 : shz0 psegs m (ac_sp F + 504) 8)
        by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact Z4]; lia).
      unfold shz0 in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact Z8| exact MU1|].
      intros i Hi. cbn [outside].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.shadow_band (ac_sp F + 504) ltac:(lia)) as (SB1 & SB2).
      rewrite repeat_length in Hi. unfold nshz in Hi. rewrite !Z.shiftr_div_pow2 in Hi by lia. change (2 ^ 3) with 8 in Hi.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *. split; [| exact I].
      Z.div_mod_to_equations. lia. }
    (* ==== want_def(V, &hn): ed.3, hn = s1 + A_SCR4 (AU_A13_proof's application) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (WD3 F RNG d s m1 c LA LBL errv (ac_sp F + 504));
        first [ exact AOKs | exact FP | exact MO1 | exact DI | exact SMF0 | exact SMF3x | exact PRG | exact ROOM0 | exact ARS
              | exact ES1 | exact SZWI | exact SWWI | exact FRM
              | (right; split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; rewrite ES1; reflexivity|];
                 split; [exists (wz 0); exact H504|]; split; [exact SZhn|]; split; nodj10h; lia)
              | (apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat (first [left; reflexivity| right])])
              | exact (AU_A13_proof.d2w_free_inA _ ATR)
              | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
    cbv beta. intros [w d2] st2 RNG2 ms2 (FPLE2 & PO2).
    cbv beta iota in PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2
                     & PR2 & DI2 & MF2 & WVW & HNC & HSK & WRES).
    rewrite (MState.ret_pc_even AU_A10_base.P10_RET_WD) by (unfold AU_A10_base.P10_RET_WD; first [lia | reflexivity]).
    (* ==== t <- tget ==== *)
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 _ (fun d0 => (d_t d0, d0)));
      [intros s0'; reflexivity|].
    cbn [fst snd].
    (* ---- the arm's frame chain over winHnA (AU_A15_hn), m -> m1 -> m2 ---- *)
    assert (TOP : ac_s1 F + 536 <= 2^47) by lia.
    assert (PR01 : presFA AI F (AU_A15_hn.winHnA F) m m1).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_weaken AI F _ _ m m1
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.presFA_hnA AI
                   F RNG s LA LBL m m m1 (ac_sp F + 504) AOKs HP MU1 WM1 ltac:(lia) ltac:(lia))).
      intros a Ha. apply (AU_A15_hn.hnwin_hnA F (ac_sp F + 504)); [unfold ASpFrame.A_SCR4; rewrite ES1; reflexivity| exact Ha]. }
    assert (PR12 : presFA AI F (AU_A15_hn.winHnA F) m1 m2).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_weaken AI F _ _ m1 m2 PR2).
      intros a Ha. apply (AU_A15_hn.hnwin_hnA F (ac_sp F + 504)); [unfold ASpFrame.A_SCR4; rewrite ES1; reflexivity| exact Ha]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_trans AI F _ m m1 m2 PR01 PR12) as PR02.
    destruct (HNC ltac:(lia)) as (w2 & HC2 & HW2).
    assert (BK02 : AU_A15_hn.bkeepA m m2 (shadow_of (ac_s1 F + ASpFrame.A_SCR4))).
    { unfold ASpFrame.A_SCR4. rewrite ES1.
      assert (HA1 : ATOP <= ac_sp F + 504) by lia. assert (HA2 : ac_sp F + 504 + 8 <= 2^47) by lia.
      apply (AU_A15_hn.bkeepA_trans m m1 m2);
        [exact (AU_A15_hn.bkeepA_storeA m m1 (ac_sp F + 504) MU1 WM1 HA1 HA2)| exact (HSK ltac:(lia))]. }
    assert (HC2' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m2 (ac_s1 F + ASpFrame.A_SCR4) [C8 w2])
      by (unfold ASpFrame.A_SCR4; rewrite ES1; exact HC2).
    pose proof (AU_A15_hn.pslotsA_presF15 AI F m m2 AOK ES1 TOP PR02 PSL) as PSL2.
    pose proof (AU_A15_hn.pscratchA_hnA AI F m m2 w2 AOK ES1 TOP PR02 HC2' BK02 PSC) as PSC2.
    assert (PRA2 : presFA AI F (winArmA F) m m2)
      by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_weaken AI F _ _ m m2 PR02);
          exact (AU_A15_hn.winHnA_arm F)).
    assert (FP2 : fpA F RNG2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG2 RNG _ _ m1 AOKs
                  (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 MO1)))))) FPLE2 FP).
    pose proof FPLE2 as FPK2.   (* want_def's post: fpk already *)
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 d2 st2 m2 c2) MC2)
      as (LA2 & LBL2 & errv2 & MO2).
    pose proof MO2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & SPC2 & MI2
                       & STK2 & AUX2 & RT2 & SZS2 & SW2 & SZV2 & GS2 & VH2 & PEN2).
    assert (AF2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d2).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame; [exact (AU_A16_proof.mf_of_mfA _ _ _ MF2)|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2_proof.vmc_wf_ofA LIBA HPA AI glob_shzA
                  F RNG2 d2 st2 m2 c2 AOKs MC2) as VWF2.
    (* ---- the scratch statics at m2 (both branches read sc_in) ---- *)
    pose proof SCR2 as (T12 & T22 & T32 & T42 & LA02 & r1 & r2 & r3 & r4 & B1 & B2 & B3 & B4 & k1 & k2 & k3 & ELA2
                        & SI2 & SO2' & SD2 & SW2' & K12 & K22 & K32).
    assert (IN1L2 : In (r1, B1, 8208) (ac_lb F ++ LA2 ++ LBL2)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA2; apply in_or_app; right; right; right; right; left; reflexivity. }
    assert (IN2L2 : In (r2, B2, 16400) (ac_lb F ++ LA2 ++ LBL2)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA2; apply in_or_app; right; right; right; left; reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA2 LBL2 m2 _ HP2 IN1L2) as (BK12 & _ & BT12).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA2 LBL2 m2 _ HP2 IN2L2) as (BK22 & _ & BT22).
    unfold ab3_addr, ab3_size in BK12, BT12, BK22, BT22. cbn [fst snd] in BK12, BT12, BK22, BT22.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK12, BK22.
    assert (BK12' : AddrAU.img_hi <= B1) by (clear - BK12; lia).
    assert (BK22' : AddrAU.img_hi <= B2) by (clear - BK22; lia).
    pose proof FP2 as (FSTK2 & FSTKS2 & FIMG2 & FIMGS2 & FFK2 & FV2' & FVS2 & FFR2 & FFRS2).
    assert (RSB2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG2 (ac_sp F) 536)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| nodj10h; lia| nodj10h; lia]).
    assert (RSI2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG2 AddrAU.d_sc_in 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG2| nodj10h; lia| nodj10h; lia]).
    assert (RSO2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG2 AddrAU.d_sc_out 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG2| nodj10h; lia| nodj10h; lia]).
    destruct (scio_slotA F m2 PSL2) as (SL424 & SL440). rewrite ES1 in SL424, SL440.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    destruct w as [[[[slot hnv] z] ds]|].
    2: { (* ===== want_def gave NULL (pv = 0): the accounting tail with rc 2 ===== *)
      subst pv. cbn [fst]. cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
      change DSL_SKIP with 2.
      eapply (AU_A10_walkP.au10_s1a FR2 fc2 _ RNG2 m2 (ac_sp F) 0 (B1 + 16));
        [ nodj10h; lia | nodj10h; lia | nodj10h; lia | nodj10h; lia | exact MI2 | exact SL440
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSB2| nodj10h; lia| nodj10h; lia]
        | exact SI2 | exact RSI2 | | intros E; exfalso; exact (E eq_refl) | intros E; exfalso; exact (E eq_refl) ].
      intros _.
      unfold AU_A10_base.P10_CLAMP.
      change (addr! (AddrAU.f_target_run + 0x35e4)) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP.
      erewrite regs_spA by exact ES1.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_clamp _ F RNG2 c2 FR2 fc2 VWF2 m2 10 2).
      - lia.
      - lia.
      - exact (conj AOK (conj ES1 (conj S1T (conj FP2 PSL2)))).
      - exact V2.
      - exact MI2.
      - change (Z.min 2 2) with 2.
        exact (AU_A15_exit.exit_hnA LIBA HPA AI glob_shzA LR_FRAMEc LR_VM LAWS 10%N F RNG RNG2 d d2 st2 m m2 c2 2
                 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR2 fc2 AOK ES1 TOP FRM2 ltac:(lia) NOK NLE NSK FPK2 MC2 PSL2 PSC2 PRA2 DI2 AF2). }
    (* ===== want_def gave the slot's stream at pv ===== *)
    destruct WRES as (PVP & SLT & HNR & NTH2 & PWS2).
    cbn [fst]. cbv beta iota. rewrite T12, T22. cbn [andb negb].
    pose proof PSC2 as (_ & _ & (j3s & SC3) & _).
    destruct (cb_word_headA m2 _ 8 j3s ltac:(lia) SC3) as (w360 & S360).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3 in S360. rewrite ES1 in S360.
    (* ==== target_run+0x1c48 .. +0x1c88: s4 := 2 ; s2 := s ; sc_in, sc_out non-NULL ; slot 360 := op ;
            stage_bytes(V, sc_in, 0x2000, K_RAW) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (AU_A10_walkP.au10_s1a FR2 fc2 _ RNG2 m2 (ac_sp F) pv (B1 + 16));
      [ nodj10h; lia | nodj10h; lia | nodj10h; lia | nodj10h; lia | exact MI2 | exact SL440
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSB2| nodj10h; lia| nodj10h; lia]
      | exact SI2 | exact RSI2 | intros E; exfalso; nodj10h; lia | intros _ E; exfalso; nodj10h; lia | intros _ _ ].
    eapply (AU_A10_walkP.au10_s1b FR2 fc2 _ RNG2 m2 (ac_sp F) (V_A F) (B2 + 16) (wz (B1 + 16)) w360);
      [ nodj10h; lia | nodj10h; lia | nodj10h; lia | exact MI2 | exact SL424
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSB2| nodj10h; lia| nodj10h; lia]
      | exact SO2' | exact RSO2 | exact S360
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSB2| nodj10h; lia| nodj10h; lia]
      | intros E; exfalso; nodj10h; lia | intros _ ].
    intros m3 MU3 WM3 MI3 H360.
    replace (ac_sp F + 368) with (ac_sp F + 360 + 8) in MU3 by lia.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* ---- the invariant across the op store (s1 + 360, scratch run 3) ---- *)
    assert (MO3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo LIBA HPA AI glob_shzA F RNG2 d2 st2 m3 c2 LA2 LBL2 errv2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.minvo_hnA LIBA HPA AI glob_shzA LR_FRAMEc GS_FRAME
                  F RNG2 d2 st2 m2 m3 c2 LA2 LBL2 errv2 (ac_sp F + 360) AOKs MO2 MU3 WM3 MI3 ltac:(lia) ltac:(lia)).
    assert (SI3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m3 AddrAU.d_sc_in [C8 (wz (B1 + 16))]).
    { eapply rw_cells_transport; [exact SI2| exact MU3| exact WM3|].
      cbn [cells_size csize Nat.add disjoint_from]. split; [nodj10h; lia| exact I]. }
    (* ==== inb <- stage SC_IN K_RAW (sp = ac_sp F) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (STAGE F RNG2 d2 st2 m3 c2 LA2 LBL2 errv2 0%nat (B1 + 16) K_RAW (ac_sp F));
        [ exact AOKs | exact FP2 | exact MO3 | exact DI2
        | rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_prog _ _ _ MF2); exact PRG
        | nodj10h; lia | exact SI3 | nodj10h; lia | left; reflexivity
        | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A; nodj10h; lia
        | nodj10h; lia
        | clear - A32; Z.div_mod_to_equations; lia
        | vm_compute; reflexivity | exact FRM2 ]. }
    cbv beta. intros [inb d3] st3 RNG3 ms3 (FPLE3 & ES3 & PO3). subst st3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_postAo in PO3. cbv beta iota in PO3.
    destruct PO3 as (y0 & y1 & y2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y3 & y4 & y5 & y6 & FR3 & fc3 & m4 & c3 & -> & FRM3 & MO4
                     & EH3 & EA3 & DK3 & MF23 & DI3 & ILEN & IBY & DICTB3 & PR23 & MU4 & WM4).
    cbn [fst snd].
    rewrite (MState.ret_pc_even AU_A10_base.P10_RET_STAGE) by (unfold AU_A10_base.P10_RET_STAGE; first [lia | reflexivity]).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le (ac_L F) _ _ FPLE3) as FPK23.
    assert (FP3 : fpA F RNG3)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG2 RNG3 RNG2 _ _ m2 AOKs HP2 FPK23 FP2).
    assert (MC4 : MemInvAc LIBA HPA AI glob_shzA F RNG3 d3 st2 m4 c3)
      by (apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG3 d3 st2 m4 c3));
          exists LA2, LBL2, errv2; exact MO4).
    pose proof DK3 as (KP3 & _).
    assert (PRG3 : 0 < zlength (d_prog d3)).
    { rewrite KP3, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_prog _ _ _ MF2). exact PRG. }
    (* ==== oc <- dsl_bounded Lz SC_OUT: two dsl_u8 calls (lo, hi) and the mod ==== *)
    unfold DslPrimD.dsl_bounded, DslPrimD.dsl_u16.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply AU_A10_walkP.au10_r0.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    eapply (u8_step20A F RNG3 d3 st2 m4 c3); [exact AOK| exact FP3| exact MC4| exact PRG3|].
    intros m5 z1 z11 z12 z13 z14 z15 MC5 PR45 MU5 WM5 MI5.
    rewrite (MState.ret_pc_even AU_A10_base.P10_RET_U8A) by (unfold AU_A10_base.P10_RET_U8A; first [lia | reflexivity]).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply AU_A10_walkP.au10_r1.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    assert (PRG5 : 0 < zlength (d_prog (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d3))))
      by (rewrite AU_A02_proof.u8DA_progA; exact PRG3).
    eapply (u8_step20A F RNG3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d3)) st2 m5 _);
      [exact AOK| exact FP3| exact MC5| exact PRG5|].
    intros m6 w1 w11 w12 w13 w14 w15 MC6 PR56 MU6 WM6 MI6.
    (* ret (lo + 256 * hi) ; ret ((lo + 256 hi) mod (cap' + 1)) *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbn [fst snd].
    (* ==== fl <- dsl_choice 7: the third dsl_u8 call (b) and the mod ==== *)
    rewrite (MState.ret_pc_even AU_A10_base.P10_RET_U8B) by (unfold AU_A10_base.P10_RET_U8B; first [lia | reflexivity]).
    unfold DslPrimD.dsl_choice.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply AU_A10_walkP.au10_r2.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    assert (PRG6 : 0 < zlength (d_prog (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA
                                                (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d3))))))
      by (rewrite !AU_A02_proof.u8DA_progA; exact PRG3).
    eapply (u8_step20A F RNG3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA
                                     (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d3)))) st2 m6 _);
      [exact AOK| exact FP3| exact MC6| exact PRG6|].
    intros m7 v1 v11 v12 v13 v14 v15 MC7 PR67 MU7 WM7 MI7.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbn [fst snd].
    (* ==== gzh <- hd_get (ds_gzhead ds) = t <- zget ;; ret (hd_lookup ..) ==== *)
    unfold ZArmsGen.hd_get.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG3 _ (fun d0 => (d_t d0, d0)));
      [intros s0'; reflexivity|].
    cbn [fst snd].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbn [fst snd].
    (* ==== the call (au10_zf, then the cut): the facts at m7 ==== *)
    rewrite (MState.ret_pc_even AU_A10_base.P10_RET_U8C) by (unfold AU_A10_base.P10_RET_U8C; first [lia | reflexivity]).
    (* ---- the three bytes ---- *)
    pose proof (u8DA_keep20 d3) as (KHA & KTA & KNA & KPA & KBA).
    pose proof (u8DA_keep20 (snd (A_hsiteS.u8DA d3))) as (KHB & KTB & KNB & KPB & KBB).
    pose proof (u8DA_keep20 (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d3))))) as (KHC & KTC & KNC & KPC & KBC).
    assert (HB3 : Forall (fun b => 0 <= b < 256) (d_prog d3))
      by (rewrite KP3, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_prog _ _ _ MF2); exact (vw_prog _ WF)).
    pose proof (u8DA_rng20 d3 HB3) as LOR.
    pose proof (u8DA_rng20 (snd (A_hsiteS.u8DA d3)) ltac:(rewrite KPA; exact HB3)) as HIR.
    pose proof (u8DA_rng20 (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d3)))) ltac:(rewrite KPB, KPA; exact HB3)) as BBR.
    (* ---- the frame facts m2 -> m7: pslotsA, pscratchA, presFA over winArmA ---- *)
    pose proof (AU_A16_proof.Vtop_A F AOK) as VT.
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a)
      by (intros a Ha HV; unfold winVA in HV; lia).
    assert (NWf : forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a)
      by (intros a Ha HV; unfold winVA, V_A, A_V_OFF in HV; lia).
    assert (W3 : Forall (AU_A26_frame.win26 F) [(ac_sp F + 360, ac_sp F + 360 + 8)])
      by (constructor; [unfold AU_A26_frame.win26; cbn [fst snd]; right; right; right; lia| constructor]).
    pose proof (AU_A26_frame.pslotsA_munch26 F _ m2 m3 ES1 MU3 WM3 W3 PSL2) as PSL3.
    pose proof PSC2 as ((j1s & SCa) & (j2s & SCb) & _).
    assert (SCa3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m3 (ac_s1 F + ASpFrame.A_SCR1) [CB 64 j1s]).
    { eapply rw_cells_transport; [exact SCa| exact MU3| exact WM3|].
      unfold ASpFrame.A_SCR1. rewrite ES1. cbn [cells_size csize Nat.add disjoint_from]. split; [lia| exact I]. }
    assert (SCb3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m3 (ac_s1 F + ASpFrame.A_SCR2) [CB 8 j2s]).
    { eapply rw_cells_transport; [exact SCb| exact MU3| exact WM3|].
      unfold ASpFrame.A_SCR2. rewrite ES1. cbn [cells_size csize Nat.add disjoint_from]. split; [lia| exact I]. }
    destruct (AU_A26_frame.c8_cb8_26 m3 _ _ H360) as (j3c & SCc3).
    assert (SCc3' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m3 (ac_s1 F + ASpFrame.A_SCR3) [CB 8 j3c])
      by (unfold ASpFrame.A_SCR3; rewrite ES1; exact SCc3).
    pose proof (AU_A26_frame.pscratchA_munch26 F _ m2 m3 j1s j2s j3c AOK ES1 TOP MU3 WM3 W3 SCa3 SCb3 SCc3' PSC2) as PSC3.
    pose proof (AU_A26_frame.presFA_munch26 AI F _ m2 m3 RNG2 (psa_m st2) (ac_lb F ++ LA2 ++ LBL2) AOK ES1 HP2
                  (incl_appl _ (incl_refl _)) MU3 WM3 W3) as PR23a.
    pose proof (AU_A21_libF.pslotsA_presFA AI F (winVA F) m3 m4 ES1 TOP NWs PR23 PSL3) as PSL4.
    pose proof (AU_A21_libF.pslotsA_presFA AI F (winVA F) m4 m5 ES1 TOP NWs PR45 PSL4) as PSL5.
    pose proof (AU_A21_libF.pslotsA_presFA AI F (winVA F) m5 m6 ES1 TOP NWs PR56 PSL5) as PSL6.
    pose proof (AU_A21_libF.pslotsA_presFA AI F (winVA F) m6 m7 ES1 TOP NWs PR67 PSL6) as PSL7.
    pose proof (AU_A21_libF.pscratchA_presFA AI F (winVA F) m3 m4 AOK ES1 TOP NWs NWf PR23 PSC3) as PSC4.
    pose proof (AU_A21_libF.pscratchA_presFA AI F (winVA F) m4 m5 AOK ES1 TOP NWs NWf PR45 PSC4) as PSC5.
    pose proof (AU_A21_libF.pscratchA_presFA AI F (winVA F) m5 m6 AOK ES1 TOP NWs NWf PR56 PSC5) as PSC6.
    pose proof (AU_A21_libF.pscratchA_presFA AI F (winVA F) m6 m7 AOK ES1 TOP NWs NWf PR67 PSC6) as PSC7.
    assert (PRA7 : presFA AI F (winArmA F) m m7).
    { pose proof (fun m' m'' P => ASpPres.presFA_weaken AI F _ _ m' m'' P (AU_A21_libF.winVA_arm F)) as WK.
      eapply ASpPres.presFA_trans; [| exact (WK _ _ PR67)].
      eapply ASpPres.presFA_trans; [| exact (WK _ _ PR56)].
      eapply ASpPres.presFA_trans; [| exact (WK _ _ PR45)].
      eapply ASpPres.presFA_trans; [| exact (WK _ _ PR23)].
      eapply ASpPres.presFA_trans; [exact PRA2| exact PR23a]. }
    (* ---- the munches m4 -> m7 (the three dsl_u8 calls) ---- *)
    pose proof (munch_trans _ _ _ _ (munch_trans _ _ _ _ MU5 MU6) MU7) as MU47.
    pose proof (wmono_trans psegs _ _ _ (wmono_trans psegs _ _ _ WM5 WM6) WM7) as WM47.
    (* ---- V's fake frame block lies apart from sc_in's heap block ---- *)
    destruct VFK as (cfk & INFK & VSZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ IN1L2)
                  (in_or_app _ _ _ (or_intror INFK)) ltac:(intros E; discriminate E)) as DVB.
    cbn in DVB.
    (* ---- the invariant at m7, the slot's stream ---- *)
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG3 _ st2 m7 _) MC7)
      as (LA7 & LBL7 & errv7 & MO7).
    pose proof MO7 as (V7 & REL7 & WF7 & CH7 & SCR7 & HP7 & LR7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37 & ERR7 & SPC7 & MI7'
                       & STK7 & AUX7 & RT7 & SZS7 & SW7 & SZV7 & GS7 & VH7 & PEN7).
    destruct LR7 as (HA7 & LX7).
    pose proof LX7 as ((STA7 & FRA7) & (TR7 & SLOTS7) & LRL7 & PERM7 & SAP7 & LEN47 & HL167 & PL167 & SWA7 & ZTI7 & BTA7).
    pose proof DK3 as (_ & _ & _ & KH3 & KT3 & _ & KB3 & _ & KN3 & _).
    assert (NTHC : nthN slot (d_h (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d3))))))) h_empty
                   = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |})
      by (rewrite KHC, KHB, KHA, KH3; exact NTH2).
    assert (PWS3 : nthN slot (pws c3) 0 = pv) by (unfold pws; rewrite EH3; exact PWS2).
    match type of MC7 with MemInvAc _ _ _ _ _ _ _ _ _ ?cc => set (c7 := cc) in * end.
    assert (PWS7 : nthN slot (pws c7) 0 = pv) by exact PWS3.
    assert (SLTi : (N.to_nat slot < 16)%nat) by lia.
    assert (NTHi : nth (N.to_nat slot) (d_h (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d3))))))) h_empty
                   = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |})
      by (rewrite <- nthN_nth; exact NTHC).
    assert (PWi : nth (N.to_nat slot) (pws c7) 0 = pv) by (rewrite <- nthN_nth; exact PWS7).
    pose proof (SLOTS7 (N.to_nat slot) SLTi) as SR7.
    unfold LibRepA.slot_repA in SR7. rewrite NTHi, PWi in SR7.
    cbn [h_kind h_p h_n LibRepA.kind_ofA] in SR7.
    destruct SR7 as (_ & HPV7 & ILA7 & SRS7).
    destruct ILA7 as (bi & Hbi & Epi & Hni).
    (* ---- the stream block: range, shadow, footprint; the cursors ---- *)
    assert (HbL : In bi (ac_lb F ++ LA7 ++ LBL7))
      by (apply in_or_app; right; apply in_or_app; left; apply A_refileIG.pay_arena_InA; exact Hbi).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA7 LBL7 m7 _ HP7 HbL)
      as (BKs & B1s & BTs).
    destruct bi as [[psb Asb] ksb]. unfold ab3_addr, ab3_size in Epi, Hni, BKs, B1s, BTs. cbn [fst snd] in Epi, Hni, BKs, B1s, BTs.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKs.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m7 psb Asb ksb pv 112 HP7
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ HbL)
                ltac:(clear - Epi; lia) ltac:(clear - Epi Hni; lia) ltac:(lia))
      as (SZP & AWP & RPV & WPV).
    (* the K_DEF stream rep (ZdRepA.srep_defA; AU_A13_proof's unfolding) *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_hz,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA0_hz in SRS7.
    destruct SRS7 as (dsq & _ & (Sq & pq & ghq & AT7) & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz in AT7.
    destruct AT7 as (ZS7 & EPS7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (SZP0 & _)).
    rewrite EPS7 in SZP0.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.zsrepA in ZS7.
    destruct ZS7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZCUR7 & _ & _ & _ & _ & PVP7 & PV87 & PVT7).
    destruct ZCUR7 as (ni0 & ai0 & no0 & ao0 & rs0 & CNI & CAI & CNO & CAO & _).
    rewrite Z.add_0_r in CNI.
    assert (C0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m7 pv
                   [C8 ni0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 ai0])
      by (apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m7 pv [C8 ni0]
                          [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 ai0]));
          split; [exact CNI| exact CAI]).
    assert (C24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m7 (pv + 24)
                    [C8 no0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 ao0])
      by (apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m7 (pv + 24) [C8 no0]
                          [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 ao0]));
          split; [exact CNO| replace (pv + 24 + Z.of_nat (cells_size [C8 no0])) with (pv + 32) by (cbn; lia); exact CAO]).
    (* ---- the slot words and the scratch words at m7 ---- *)
    pose proof (shb_slotA F m7 PSL7) as S392. rewrite ES1 in S392.
    destruct (scio_slotA F m7 PSL7) as (SL424' & SL440'). rewrite ES1 in SL424', SL440'.
    pose proof PSC7 as ((j17 & SC17) & (j27 & SC27) & _).
    unfold ASpFrame.A_SCR1 in SC17. unfold ASpFrame.A_SCR2 in SC27. rewrite ES1 in SC17, SC27.
    destruct (AU_A26_frame.cb64_words26 m7 _ _ SC17) as (w112 & w120 & w128 & w136 & w144 & w152 & w160 & w168
              & Q112 & Q120 & Q128 & Q136 & Q144 & Q152 & Q160 & Q168).
    assert (SPK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m7 (ac_sp F + 136)
                    [C8 w136; C8 w144; C8 w152; C8 w160; C8 w168]).
    { apply AU_A10_walkZ.words5_10;
        [ eapply AU_A02_proof.rw_cells_eqaddrA; [exact Q136| ring]
        | eapply AU_A02_proof.rw_cells_eqaddrA; [exact Q144| ring]
        | eapply AU_A02_proof.rw_cells_eqaddrA; [exact Q152| ring]
        | eapply AU_A02_proof.rw_cells_eqaddrA; [exact Q160| ring]
        | eapply AU_A02_proof.rw_cells_eqaddrA; [exact Q168| ring] ]. }
    pose proof (AU_A26_frame.cb8_c8_26 m7 _ _ SC27) as S232.
    (* ---- sc_in / sc_out cells and the staged bytes at m7 ---- *)
    assert (SI7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m7 AddrAU.d_sc_in [C8 (wz (B1 + 16))]).
    { eapply rw_cells_transport; [| exact MU47| exact WM47|].
      - eapply rw_cells_transport; [exact SI3| exact MU4| exact WM4|].
        cbn [cells_size csize Nat.add disjoint_from]. clear - VIM BK12' LOS ALO AR.
        unfold stage_siteAo_r2.STAGE_STACK_A, ARM_STACK_A in *. repeat split; lia.
      - cbn [cells_size csize Nat.add disjoint_from]. clear - VIM LOS ALO AR. unfold ARM_STACK_A in *. repeat split; lia. }
    assert (SO7' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m7 AddrAU.d_sc_out [C8 (wz (B2 + 16))]).
    { eapply rw_cells_transport; [| exact MU47| exact WM47|].
      - eapply rw_cells_transport; [| exact MU4| exact WM4|].
        + eapply rw_cells_transport; [exact SO2'| exact MU3| exact WM3|].
          cbn [cells_size csize Nat.add disjoint_from]. clear - LOS ALO AR. unfold ARM_STACK_A in *. repeat split; lia.
        + cbn [cells_size csize Nat.add disjoint_from]. clear - VIM BK12' LOS ALO AR.
          unfold stage_siteAo_r2.STAGE_STACK_A, ARM_STACK_A in *. repeat split; lia.
      - cbn [cells_size csize Nat.add disjoint_from]. clear - VIM LOS ALO AR. unfold ARM_STACK_A in *. repeat split; lia. }
    assert (IL : Z.of_nat (length inb) <= 8192)
      by (zlenS; change (Z.of_N (stage_siteAo_r2.scr_capA 0)) with 8192 in ILEN; lia).
    assert (BY7 : bytes_at psegs m7 (B1 + 16) (to_bytes inb)).
    { eapply ASpPres.bytes_at_munchD; [exact DICTB3| exact MU47|].
      unfold to_bytes. rewrite length_map. cbn [disjoint_from].
      clear - IL DVB VSZ BT12 LOS ALO AR. unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *. repeat split; lia. }
    (* ---- the flush entry's shadow byte; the footprint ---- *)
    pose proof (Z.mod_pos_bound (fst (A_hsiteS.u8DA (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d3)))))) 7 ltac:(lia)) as FLR.
    destruct (flush_sh10A m7 _ (GS_FL10 m7 GS7) FLR) as (kf & SHF & KF).
    pose proof FP3 as (FSTK3 & FSTKS3 & FIMG3 & FIMGS3 & FFK3 & FV3' & FVS3 & FFR3 & FFRS3).
    (* ==== target_run+0x1cb0 .. +0x1df4: the cursors, the parked addresses, the cap, the flush ; jal deflate ==== *)
    rewrite cap_eq20 by (clear - LOR HIR; lia).
    rewrite (flush_eq10 _ BBR).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (AU_A10_walkZ.au10_zf FR3 fc3 _ RNG3 m7 (ac_sp F) pv (zlength inb)
              (fst (A_hsiteS.u8DA d3)) (fst (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d3))))
              (fst (A_hsiteS.u8DA (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d3)))))) kf SHB (B1 + 16) (B2 + 16)
              ni0 ai0 no0 ao0 w136 w144 w152 w160 w168 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk j27))).
    - clear - LOS ALO AR. unfold ARM_STACK_A in *. lia.
    - clear - LOS ALO AR SPAB AB47. unfold ARM_STACK_A in *. lia.
    - exact PVP7.
    - clear - Epi Hni BTs AR. lia.
    - exact PV87.
    - clear - BT12 AR BK12'. lia.
    - clear - BT22 AR BK22'. lia.
    - clear - IL. zlenS. split; lia.
    - exact LOR.
    - exact HIR.
    - exact BBR.
    - clear. unfold SHB. lia.
    - clear - PVP7. sep10h.
    - clear - Epi Hni BTs AR. sep10h.
    - clear - Epi Hni BKs. sep10h.
    - left. clear - Epi Hni BTs ALO LOS AR. unfold ARM_STACK_A in *. sep10h.
    - left. clear - Epi Hni BTs ALO LOS AR. unfold ARM_STACK_A in *. lia.
    - right. clear - Epi BKs. lia.
    - right. clear - ALO LOS AR. unfold ARM_STACK_A in *. lia.
    - clear - Epi Hni BKs FLR. sep10h.
    - left. clear - ALO LOS AR FLR. unfold ARM_STACK_A in *. sep10h.
    - exact MI7.
    - exact S392.
    - exact SL440'.
    - exact SI7.
    - exact SL424'.
    - exact SO7'.
    - exact SPK.
    - exact S232.
    - exact C0.
    - exact C24.
    - exact (shz5_10 m7 pv SZP0 PV87 ltac:(clear - PVP7; lia) ltac:(clear - Epi Hni BTs AR; lia)).
    - exact SHF.
    - exact KF.
    - exact FIMG3.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK3| nodj10h; lia| nodj10h; lia].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG3| nodj10h; lia| nodj10h; lia].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG3| nodj10h; lia| nodj10h; lia].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RPV| apply Z.le_refl| clear - RPV; lia].
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in WPV.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact WPV| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PVP7 PV87; Z.div_mod_to_equations; lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMGS3| |];
        unfold shadow_of, AU_A10_base.P10_FLUSHES; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
        clear - FLR; Z.div_mod_to_equations; lia.
    - intros mZ MUz WMz MIz C0' C24' SPK' S232' y12 y13 y14.
      exact (CUTD F RNG d s s0 m AOK ES1 S1T c ROOM0 PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ SMF3x U2 U1 VIM VAB SMF0 SMF32 ATR AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ds d2 st2 RNG2 m2 c2 pv MF2 HSK PVP SLT HNR NTH2 PWS2 TOP w2 HC2 HW2 FPK2 LA2 LBL2 HP2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 IN2L2 BK12 BT12 BK22 BT22 BK12' BK22' m3 MU3 WM3 H360 inb d3 RNG3 y0 y1 y2 b6 b7 y3 y4 y5 y6 FR3 fc3 m4 c3 FRM3 EH3 EA3 MF23 DI3 ILEN IBY PR23 WM4 FPK23 FP3 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 MC7 PR67 WM7 MI7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf PSL7 PSC7 PRA7 WM47 DVB LA7 LBL7 errv7 MO7 SCR7 HP7 HA7 LX7 AEF7 IB17 IB27 IB37 STK7 RT7 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi psb Asb ksb Hbi Epi Hni PVP7 PV87 PVT7 HbL BKs B1s BTs AR SI7 SO7' IL BY7 FLR kf KF mZ MUz WMz MIz C0' C24' SPK' S232' y12 y13 y14 (wz (pv + 32))).
  Qed.

  (* ===================================================================== *)
  (** ** THE ROW (RA-1 edition 2): AU_A10_stmt by ArmBudA.arm_stmtAxB_of at PS := BudKeepC.PSd (                  ; the
         AU_A06_proof edition 2 form): MPSd is arm_stmtAxB_of's first premise at PS := PSd word for word; BK10 / BKK10 the
         keeps at PSd (instances DslSpec/BudConcA.bud_keep_pushA, BlkConcA.blk_keep_pushA) *)
  (* ===================================================================== *)
  Variable exit_kitA : mem -> Prop.
  Hypothesis MPSd : forall F RNG d s m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvA LIBA HPA AI glob_shzA F RNG d s m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.PSd d.
  Hypothesis BK10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.PSd 10%N.
  Hypothesis BKK10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.PSd 10%N.

  Theorem AU_A10_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A10.AU_A10_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
                           AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A10.AU_A10_stmt.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of
      with (PS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.PSd); [exact MPSd| | exact BK10| exact BKK10].
    exact push10_A_r2.
  Qed.
End Arm10AI.
