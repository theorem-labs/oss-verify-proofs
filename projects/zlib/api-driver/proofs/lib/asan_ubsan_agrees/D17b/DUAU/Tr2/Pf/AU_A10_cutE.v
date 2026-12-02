(*                      (             , phase E of the tail;              's split       ): THE PROOF of the cut
   p10cutE (Pf/AU_A10_cutES): back from keep (target_run+0x1ecc) through the four cursor clears (my walk au10_s10a /
   s10b), the rc map for every 32-bit rc (Pf/AU_A10_walkE.au10_s10cA), keep's CLR closing the clears, to the clamp
   (sites/au acct_tailK_r2_proof.tail_clamp) and the exit (Pf/AU_A15_exit.exit_hnA):          's p20cutE proof
   (f10e163c l.1040-1173) carried to arm 10. Section hypotheses LR_FRAMEc LR_VM LAWS (as AU_A20's) and GS_RC10 (the rc
   map's shadow;                          ). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA ZtRepLawsA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP MsgsTopA A_kcurDS A_refileS A_refileA RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require stage_siteAo_r2 note_siteA_r2 acct_post_r2 acct_tailK_r2
  report_siteGP_r2 note_counters_siteA_r2 deflate_push_siteA_r2 hset_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKitM2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA StackA ShadowWrA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA A_hsiteA A_zallocA AFpZoneA ArmKit25A A_ksiteA A_cstrWA ASpKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFpZone AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF AU_A16_proof AU_A15_hn AU_A15_exit AU_A02_proof
  AU_A26_frame AU_A13_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A10_base AU_A10_cutS AU_A10_walkP AU_A10_walkS5
  AU_A10_walkS5c AU_A10_walkS10 AU_A10_walkS10c.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_okitA RelroCellsA A_refileIG A_wdsiteA A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require inflate_push_siteA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2 acct_tailK_r2_proof acct_post_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpPres ArmReadA A_hsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A10_cutES AU_A10_walkE AU_A10_walkZ.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.
Local Notation wz z := (Z_to_bv 64 z).


                                                                         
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

                                                                         
Lemma dlen_slotA {rc : runConstT} : forall F (m : word -> option byte), pslotsA F m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 368) [C8 (wz (ac_fr F + 160))].
Proof.
  intros F m (s & SC & R1 & R2 & R3 & R4).
  assert (E : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_dlen223 s = ac_fr F + 160)
    by (unfold slots_ctxA in SC; cbv zeta in SC; tauto).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells in R4.
  cbn [map] in R4.
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _) R4) as [R368 _].
  rewrite E in R368. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in R368. exact R368.
Qed.

                                                                         
Lemma words5_split20 {rc : runConstT} : forall (m : word -> option byte) A (a b c d e : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [C8 a; C8 b; C8 c; C8 d; C8 e] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [C8 a]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (A + 8) [C8 b]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (A + 16) [C8 c]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (A + 24) [C8 d]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (A + 32) [C8 e].
Proof.
  intros m A a b c d e H.
  destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A [C8 a] _) H) as [H0 R0].
  change (Z.of_nat (cells_size [C8 a])) with 8 in R0.
  destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (A + 8) [C8 b] _) R0) as [H1 R1].
  change (Z.of_nat (cells_size [C8 b])) with 8 in R1. replace (A + 8 + 8) with (A + 16) in R1 by lia.
  destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (A + 16) [C8 c] _) R1) as [H2 R2].
  change (Z.of_nat (cells_size [C8 c])) with 8 in R2. replace (A + 16 + 8) with (A + 24) in R2 by lia.
  destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (A + 24) [C8 d] _) R2) as [H3 H4].
  change (Z.of_nat (cells_size [C8 d])) with 8 in H4. replace (A + 24 + 8) with (A + 32) in H4 by lia.
  split; [exact H0|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3| exact H4].
Qed.

                                                                         
Lemma regs_spA : forall F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6, ac_s1 F = ac_sp F ->
  mkR ra (wz (ac_sp F)) gp tp t0 t1 t2 s0 (wz (ac_sp F)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (ac_fr F + 160)) s6
      (wz (shadow_of (ac_fr F))) (wz 1) s9 (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6
  = arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6.
Proof. intros. unfold arm_regsA. rewrite H. reflexivity. Qed.


(** the arm's result code as the machine computes it (the rc map: 0 for Z_OK / Z_STREAM_END, else 1) *)
Lemma push_res_eq10 : forall rcv,
  (if ((rcv =? Z_OK) || (rcv =? Z_STREAM_END))%bool then DSL_OK else DSL_LIBERR) = AU_A10_walkS10c.au10_res rcv.
Proof. intros rcv. reflexivity. Qed.

(** rcmap[rc + 5]'s shadow byte from the 28-byte table's shz (flush_sh10A's twin over P10_RCMAP; 8-aligned: entries 0 .. 5
    in three full granules, entry 6 in the last, partial one) *)
Lemma rcm_sh10A : forall (m : word -> option byte) rcz, shz psegs m AU_A10_base.P10_RCMAP 28 -> -5 <= rcz <= 1 ->
  exists k, u8ro psegs m (AU_A10_walkS10c.au10_rts rcz SHB) [Z_to_bv 8 k]
    /\ (k = 0 \/ (1 <= k <= 7 /\ (AU_A10_base.P10_RCMAP + 4 * (rcz + 5)) mod 8 + 3 < k)).
Proof.
  intros m rcz (r & SL & U) RR. unfold shz_bytes in U. unfold AU_A10_walkS10c.au10_rts.
  replace (nshz AU_A10_base.P10_RCMAP 28) with 4%nat in U by (vm_compute; reflexivity).
  cbn [Nat.pred repeat app] in U. unfold u8ro, shadow_of in *.
  change [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 r]
    with ([Z_to_bv 8 0] ++ [Z_to_bv 8 0] ++ [Z_to_bv 8 0] ++ [Z_to_bv 8 r]) in U.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app in U. destruct U as [U0 U123].
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app in U123. destruct U123 as [U1 U23].
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app in U23. destruct U23 as [U2 U3].
  cbn [length Z.of_nat Pos.of_succ_nat] in U1, U2, U3.
  assert (C : rcz = -5 \/ rcz = -4 \/ rcz = -3 \/ rcz = -2 \/ rcz = -1 \/ rcz = 0 \/ rcz = 1) by lia.
  destruct C as [E|[E|[E|[E|[E|[E|E]]]]]]; subst rcz.
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (AU_A10_base.P10_RCMAP + 4 * (-5 + 5)) 3 + SHB) with (Z.shiftr AU_A10_base.P10_RCMAP 3 + SHB) by reflexivity.
    exact U0.
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (AU_A10_base.P10_RCMAP + 4 * (-4 + 5)) 3 + SHB) with (Z.shiftr AU_A10_base.P10_RCMAP 3 + SHB) by reflexivity.
    exact U0.
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (AU_A10_base.P10_RCMAP + 4 * (-3 + 5)) 3 + SHB) with (Z.shiftr AU_A10_base.P10_RCMAP 3 + SHB + 1) by reflexivity.
    exact U1.
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (AU_A10_base.P10_RCMAP + 4 * (-2 + 5)) 3 + SHB) with (Z.shiftr AU_A10_base.P10_RCMAP 3 + SHB + 1) by reflexivity.
    exact U1.
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (AU_A10_base.P10_RCMAP + 4 * (-1 + 5)) 3 + SHB) with (Z.shiftr AU_A10_base.P10_RCMAP 3 + SHB + 1 + 1)
      by reflexivity.
    exact U2.
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (AU_A10_base.P10_RCMAP + 4 * (0 + 5)) 3 + SHB) with (Z.shiftr AU_A10_base.P10_RCMAP 3 + SHB + 1 + 1)
      by reflexivity.
    exact U2.
  - exists r. split.
    + replace (Z.shiftr (AU_A10_base.P10_RCMAP + 4 * (1 + 5)) 3 + SHB) with (Z.shiftr AU_A10_base.P10_RCMAP 3 + SHB + 1 + 1 + 1)
        by reflexivity.
      exact U3.
    + unfold shz_last_ok in SL. destruct SL as [SL|SL]; [left; exact SL| right].
      replace ((AU_A10_base.P10_RCMAP + 4 * (1 + 5)) mod 8) with 0 by (vm_compute; reflexivity).
      replace ((AU_A10_base.P10_RCMAP + 28 - 1) mod 8) with 3 in SL by (vm_compute; reflexivity).
      lia.
Qed.

(** the stream's first five shadow bytes as my walk's z5 run, from keep's post (SHC: one byte per granule) *)
Lemma shc_z5_10 {rc : runConstT} : forall (m : word -> option byte) pv, 0 <= pv -> pv mod 8 = 0 ->
  (forall k : Z, 0 <= k < 5 -> u8ro psegs m ((Z.shiftr (pv + 8 * k) 3) + SHB) [Z_to_bv 8 0]) ->
  u8ro psegs m (Z.shiftr pv 3 + SHB) AU_A10_base.z5.
Proof.
  intros m pv P0 P8 SHC.
  assert (E : forall k, 0 <= k -> Z.shiftr (pv + 8 * k) 3 = Z.shiftr pv 3 + k).
  { intros k K. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace (pv + 8 * k) with (pv + k * 8) by lia. rewrite Z.div_add by lia. reflexivity. }
  pose proof (SHC 0 ltac:(lia)) as S0. pose proof (SHC 1 ltac:(lia)) as S1. pose proof (SHC 2 ltac:(lia)) as S2.
  pose proof (SHC 3 ltac:(lia)) as S3. pose proof (SHC 4 ltac:(lia)) as S4.
  rewrite (E 0), (E 1), (E 2), (E 3), (E 4) in * by lia. rewrite Z.add_0_r in S0.
  unfold u8ro in *.
  change AU_A10_base.z5 with ([Z_to_bv 8 0] ++ [Z_to_bv 8 0] ++ [Z_to_bv 8 0] ++ [Z_to_bv 8 0] ++ [Z_to_bv 8 0]).
  repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app; split; cbn [length Z.of_nat Pos.of_succ_nat]);
    first [ exact S0
          | replace (Z.shiftr pv 3 + SHB + 1) with (Z.shiftr pv 3 + 1 + SHB) by lia; exact S1
          | replace (Z.shiftr pv 3 + SHB + 1 + 1) with (Z.shiftr pv 3 + 2 + SHB) by lia; exact S2
          | replace (Z.shiftr pv 3 + SHB + 1 + 1 + 1) with (Z.shiftr pv 3 + 3 + SHB) by lia; exact S3
          | replace (Z.shiftr pv 3 + SHB + 1 + 1 + 1 + 1) with (Z.shiftr pv 3 + 4 + SHB) by lia; exact S4 ].
Qed.


Section Arm10E.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis LR_FRAMEc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIBA.
  Hypothesis LR_VM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA LIBA.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** the rc map's shadow (                         ; the twin of AU_A20's GS_FL20) *)
  Hypothesis GS_RC10 : forall m, glob_shzA m -> shz psegs m AU_A10_base.P10_RCMAP 28.

  Ltac nodjE := repeat match goal with H : _ \/ _ |- _ => clear H end.
  Ltac sepE := unfold AU_A10_walkS10c.au10_rts in *; unfold SHB, AU_A10_base.P10_RCMAP in *; rewrite ?Z.shiftr_div_pow2 in * by lia;
    change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia.

  (** PHASE E: back from keep (P10_RET_KEEP) .. the arm post *)
  Lemma p10cutE : AU_A10_cutES.p10cutE_stmt RESV AI glob_shzA.
  Proof using LR_FRAMEc LR_VM LAWS GS_RC10.
    unfold AU_A10_cutES.p10cutE_stmt.
    intros F RNG d s s0 m AOK ES1 S1T c PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ VIM VAB AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ds d2 RNG2 m2 c2 pv HSK PVP SLT HNR NTH2 PWS2 TOP w2 HW2 FPK2 LA2 LBL2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 BK12 BT12 BK22 BT22 BK12' BK22' m3 WM3 H360 inb d3 RNG3 m4 c3 EH3 EA3 ILEN PR23 WM4 FPK23 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 PR67 WM7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf WM47 DVB LA7 IB17 IB27 IB37 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi Asb ksb LA07 r17 r27 r37 r47 B27 B37 B47 Epi Hni PVP7 PV87 PVT7 BKs B1s BTs AR IL FLR kf KF mZ WMz m8 MU8Z WM78 WM8Z SPK' S232' PR78 BT17 BK17 ELA7 DSI FLB OPR ILZ zr RNG4 FPK4 m9 RCR ds' EDG PRZ9 CNS OLN OBY IB19 IB29 IB39 NTH9i Asb9 ksb9 Epi9 Hni9 CLs SCB2' PC3 PCC PC9 OB9 WBR EWB RNG10 FPLE10 m10 WM10 PRA10 LA10 IB110 IB210 IB310 IN2B HFK2 FKL1 FKL2 DVB2 OWN CAPB LOUT BYO10 SO10 LA010 t1' t2' t3' t4' E1' E3' E4' BT2x BK2x ELA10 OB10 RNG11 FPLE11 m11 PR1011 MU11 WM11 PC10 PC11 OB11 DH11 NTH11 PWi11 RTI RTO RAD RDT RNG12 FPLE12 m12 PR1112 MU12 WM12 OB12 LA12 LBL12 errv12 DH12 NTH12 PWi12 As12 ns12 EPV12 SBSZ12 ma PV0' PV8' MSGN MSGT st13 RNG13 FPLE13 m13 MO13 PR1213 MU13 WM13 HP13 FP13 PSL13 PSC13 MF013 PC13 DI13 OB13 CAR913 FR13 fc13 ra13 xa5 xa6 xa7 xa10 xa11 xa12 xa13 xa14 xa15 xa16 xa17 xa22 xa25 xa28 xa29 xa30 xa31 FRM13 d14 st14 RNG14 FPLE14 ra14 tk0 tk1 tk2 ak0 ak1 ak2 ak3 ak4 ak5 ak6 ak7 tk3 tk4 tk5 tk6 FR14 fc14 m14 c14 FRM14 MC14 PR1314 DI14 MF1314 CURW SHC RPV14 RSH14 CLR.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    rewrite (push_res_eq10 (zr_rc zr)).
    (* ---- back from keep: the invariant, the footprint, the cursors at m14 ---- *)
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG14 d14 st14 m14 c14)
                MC14) as (LA14 & LBL14 & errv14 & MO14).
    pose proof MO14 as (_ & _ & _ & _ & _ & HP14 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI14 & _ & _ & _ & _ & _ & _ & GS14 & _).
    assert (FP14 : fpA F RNG14)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG13 RNG14 _ _ _ _ AOKs HP14 FPLE14 FP13).
    pose proof FP14 as (FSTK14 & _ & FIMG14 & FIMGS14 & _).
    assert (RSB14 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG14 (ac_sp F) 536)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK14| clear - LOS; lia| clear - S1T ES1; lia]).
    destruct CURW as (ni' & ai' & no' & ao' & CNI' & CAI' & CNO' & CAO').
    rewrite Z.add_0_r in CNI'.
    (* ---- the frame cells at m14 (the head's stores at mZ / m3, carried by presFA over the stack slots) ---- *)
    assert (CAR914 : forall A cs, ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + 536 ->
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m9 A cs ->
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m14 A cs).
    { intros A cs H1 H2 R.
      assert (CL : forall a, A <= a < A + Z.of_nat (cells_size cs) -> aclientA AI F (winVA F) a)
        by (intros a Ha; exact (CLs A _ H1 H2 a Ha)).
      apply (AU_A21_libF.rw_cells_presFA AI F _ m13 m14 _ _ PR1314 CL).
      exact (CAR913 A cs H1 H2 R). }
    assert (SPK9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m9 (ac_sp F + 136)
                     [C8 (wz ((Z.shiftr pv 3) + SHB)); C8 (wz (pv + 24)); C8 (wz (pv + 8));
                      C8 (wz ((Z.shiftr (pv + 32) 3) + SHB)); C8 (wz ((Z.shiftr (pv + 8) 3) + SHB))]).
    { eapply (AU_A21_libF.rw_cells_presFA AI F _ mZ m9 _ _ PRZ9); [| exact SPK'].
      intros a Ha; cbn [cells_size csize Nat.add] in Ha; apply (CLs (ac_sp F + 136) 40); clear - Ha; lia. }
    assert (S2329 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m9 (ac_sp F + 232) [C8 (wz (pv + 32))]).
    { eapply (AU_A21_libF.rw_cells_presFA AI F _ mZ m9 _ _ PRZ9); [| exact S232'].
      intros a Ha; cbn [cells_size csize Nat.add] in Ha; apply (CLs (ac_sp F + 232) 8); clear - Ha; lia. }
    assert (CL360 : forall a, ac_sp F + 360 <= a < ac_sp F + 360 + Z.of_nat (cells_size [C8 (wz (Z.of_N 10))]) ->
                    aclientA AI F (winVA F) a)
      by (intros a Ha; cbn [cells_size csize Nat.add] in Ha; apply (CLs (ac_sp F + 360) 8); clear - Ha; lia).
    assert (S3607 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m7 (ac_sp F + 360) [C8 (wz (Z.of_N 10))]).
    { apply (AU_A21_libF.rw_cells_presFA AI F _ m6 m7 _ _ PR67 CL360).
      apply (AU_A21_libF.rw_cells_presFA AI F _ m5 m6 _ _ PR56 CL360).
      apply (AU_A21_libF.rw_cells_presFA AI F _ m4 m5 _ _ PR45 CL360).
      exact (AU_A21_libF.rw_cells_presFA AI F _ m3 m4 _ _ PR23 CL360 H360). }
    assert (S360Z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mZ (ac_sp F + 360) [C8 (wz (Z.of_N 10))]).
    { eapply rw_cells_transport; [exact (AU_A21_libF.rw_cells_presFA AI F _ m7 m8 _ _ PR78 CL360 S3607)| exact MU8Z| exact WM8Z|].
      cbn [cells_size csize Nat.add disjoint_from]. clear - ES1. split; [lia| split; [lia| exact I]]. }
    pose proof (AU_A21_libF.rw_cells_presFA AI F _ mZ m9 _ _ PRZ9 CL360 S360Z) as S3609.
    assert (SPK14 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m14 (ac_sp F + 136)
                      [C8 (wz ((Z.shiftr pv 3) + SHB)); C8 (wz (pv + 24)); C8 (wz (pv + 8));
                       C8 (wz ((Z.shiftr (pv + 32) 3) + SHB)); C8 (wz ((Z.shiftr (pv + 8) 3) + SHB))])
      by (apply CAR914; [clear - ES1; lia| cbn [cells_size csize Nat.add]; clear - ES1; lia| exact SPK9]).
    assert (S23214 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m14 (ac_sp F + 232) [C8 (wz (pv + 32))])
      by (apply CAR914; [clear - ES1; lia| cbn [cells_size csize Nat.add]; clear - ES1; lia| exact S2329]).
    assert (S36014 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m14 (ac_sp F + 360) [C8 (wz (Z.of_N 10))])
      by (apply CAR914; [clear - ES1; lia| cbn [cells_size csize Nat.add]; clear - ES1; lia| exact S3609]).
    pose proof (AU_A21_libF.pslotsA_presFA AI F (winVA F) m13 m14 ES1 TOP NWs PR1314 PSL13) as PSL14.
    pose proof (dlen_slotA F m14 PSL14) as S36814. rewrite ES1 in S36814.
    pose proof (shb_slotA F m14 PSL14) as S39214. rewrite ES1 in S39214.
    destruct (words5_split20 m14 (ac_sp F + 136) _ _ _ _ _ SPK14) as (S136 & S144 & S152 & S160 & S168).
    replace (ac_sp F + 136 + 8) with (ac_sp F + 144) in S144 by (clear; lia).
    replace (ac_sp F + 136 + 16) with (ac_sp F + 152) in S152 by (clear; lia).
    replace (ac_sp F + 136 + 24) with (ac_sp F + 160) in S160 by (clear; lia).
    replace (ac_sp F + 136 + 32) with (ac_sp F + 168) in S168 by (clear; lia).
    assert (E8 : Z.shiftr (pv + 8) 3 = Z.shiftr pv 3 + 1)
      by (clear - PVP7; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (E24 : Z.shiftr (pv + 24) 3 = Z.shiftr pv 3 + 3)
      by (clear - PVP7; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (E32 : Z.shiftr (pv + 32) 3 = Z.shiftr pv 3 + 4)
      by (clear - PVP7; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    replace ((Z.shiftr (pv + 8) 3) + SHB) with (Z.shiftr pv 3 + SHB + 1) in S168 by (clear - E8; lia).
    replace ((Z.shiftr (pv + 32) 3) + SHB) with (Z.shiftr pv 3 + SHB + 4) in S160 by (clear - E32; lia).
    replace ((Z.shiftr (pv + 24) 3) + SHB) with (Z.shiftr pv 3 + SHB + 3) by (clear - E24; lia).
    pose proof (shc_z5_10 m14 pv ltac:(clear - PVP7; lia) PV87 SHC) as USH14.
    assert (RSH5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG14 (Z.shiftr pv 3 + SHB) 5)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSH14| clear; lia| clear; lia]).
    assert (SEPS : Z.shiftr pv 3 + SHB + 5 <= pv \/ pv + 40 <= Z.shiftr pv 3 + SHB) by (clear - Epi Hni BKs; sepE).
    assert (SEPF : Z.shiftr pv 3 + SHB + 5 <= ac_sp F \/ ac_sp F + 536 <= Z.shiftr pv 3 + SHB)
      by (left; clear - Epi Hni BTs ALO LOS AR; unfold ARM_STACK_A in *; sepE).
    assert (SEPP : pv + 112 <= ac_sp F \/ ac_sp F + 536 <= pv)
      by (left; clear - Epi Hni BTs ALO LOS AR; unfold ARM_STACK_A in *; lia).
    (* ==== target_run+0x1ecc: next_in := 0 (s10a) ==== *)
    eapply (AU_A10_walkS10.au10_s10a FR14 fc14 _ RNG14 m14 (ac_sp F) pv SHB (Z.shiftr pv 3 + SHB) ni' (wz (Z.of_N 10)));
      [ clear - LOS ALO AR; unfold ARM_STACK_A in *; lia | clear - SPAB AB47; lia | exact PVP7 | clear - Epi Hni BTs AR; lia
      | clear; unfold SHB; lia | clear - PVP7; sepE | clear - Epi Hni BTs AR; sepE
      | exact SEPS | exact SEPF | exact SEPP | exact MI14
      | exact S136 | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSB14| clear; lia| clear; lia]
      | exact S168 | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSB14| clear; lia| clear; lia]
      | exact S39214 | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSB14| clear; lia| clear; lia]
      | exact S36014 | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSB14| clear; lia| clear; lia]
      | exact S152 | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSB14| clear; lia| clear; lia]
      | exact S144 | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSB14| clear; lia| clear; lia]
      | exact CNI' | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RPV14| clear; lia| clear; lia]
      | exact USH14 | exact RSH5 | ].
    intros m15 MU15 WM15 MI15 C0z USH15.
    (* ==== +0x1f00: avail_in := 0, next_out := 0 (s10b) ==== *)
    eapply (AU_A10_walkS10.au10_s10b FR14 fc14 _ RNG14 m15 (ac_sp F) pv (Z.shiftr pv 3 + SHB) ai' no' (wz (ac_fr F + 160)));
      [ clear - LOS ALO AR; unfold ARM_STACK_A in *; lia | clear - SPAB AB47; lia | exact PVP7 | clear - Epi Hni BTs AR; lia
      | clear - PVP7; sepE | clear - Epi Hni BTs AR; sepE
      | exact SEPS | exact SEPF | exact SEPP | exact MI15
      | eapply rw_cells_transport; [exact S23214| exact MU15| exact WM15| cbn [cells_size csize Nat.add disjoint_from];
          clear - SEPP; repeat split; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSB14| clear; lia| clear; lia]
      | eapply rw_cells_transport; [exact S160| exact MU15| exact WM15| cbn [cells_size csize Nat.add disjoint_from];
          clear - SEPP; repeat split; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSB14| clear; lia| clear; lia]
      | eapply rw_cells_transport; [eapply AU_A02_proof.rw_cells_eqaddrA; [exact S36814| ring]| exact MU15| exact WM15|
          cbn [cells_size csize Nat.add disjoint_from]; clear - SEPP; repeat split; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSB14| clear; lia| clear; lia]
      | eapply rw_cells_transport; [exact CAI'| exact MU15| exact WM15| cbn [cells_size csize Nat.add disjoint_from];
          clear; repeat split; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RPV14| clear; lia| clear; lia]
      | eapply rw_cells_transport; [exact CNO'| exact MU15| exact WM15| cbn [cells_size csize Nat.add disjoint_from];
          clear; repeat split; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RPV14| clear; lia| clear; lia]
      | exact USH15 | exact RSH5 | ].
    intros m16 y11 MU16 WM16 MI16 C8z C24z USH16.
    (* ==== +0x1f2c: avail_out := 0 ; the rc map (s10cA) ; the clamp ==== *)
    pose proof (GS_RC10 m14 GS14) as GSR14.
    assert (KT : exists k, -5 <= zr_rc zr <= 1 ->
                   u8ro psegs m16 (AU_A10_walkS10c.au10_rts (zr_rc zr) SHB) [Z_to_bv 8 k]
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG14 (AU_A10_walkS10c.au10_rts (zr_rc zr) SHB) 1
                   /\ (k = 0 \/ (1 <= k <= 7 /\ (AU_A10_base.P10_RCMAP + 4 * (zr_rc zr + 5)) mod 8 + 3 < k))
                   /\ (AU_A10_walkS10c.au10_rts (zr_rc zr) SHB + 1 <= pv + 32 \/ pv + 36 <= AU_A10_walkS10c.au10_rts (zr_rc zr) SHB)).
    { destruct (Z_le_dec (-5) (zr_rc zr)) as [L1|L1]; [destruct (Z_le_dec (zr_rc zr) 1) as [L2|L2]|].
      - destruct (rcm_sh10A m14 (zr_rc zr) GSR14 (conj L1 L2)) as (k & UK & KC).
        exists k. intros _.
        assert (SEPK : AU_A10_walkS10c.au10_rts (zr_rc zr) SHB + 1 <= pv \/ pv + 40 <= AU_A10_walkS10c.au10_rts (zr_rc zr) SHB)
          by (clear - Epi Hni BKs L1 L2; sepE).
        split; [| split; [| split; [exact KC|]]].
        + unfold u8ro in *.
          eapply ShadowKitA.bytes_at_munch; [| exact MU16| intros i Hi; cbn [length] in Hi; cbn [outside];
            clear - Hi SEPK; repeat split; lia].
          eapply ShadowKitA.bytes_at_munch; [exact UK| exact MU15| intros i Hi; cbn [length] in Hi; cbn [outside];
            clear - Hi SEPK; repeat split; lia].
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMGS14| |];
            unfold AU_A10_walkS10c.au10_rts, shadow_of, AU_A10_base.P10_RCMAP; rewrite ?Z.shiftr_div_pow2 by lia;
            change (2 ^ 3) with 8; unfold SHB; clear - L1 L2; Z.div_mod_to_equations; lia.
        + clear - SEPK. lia.
      - exists 0. intros X; exfalso; clear - X L2; lia.
      - exists 0. intros X; exfalso; clear - X L1; lia. }
    destruct KT as (kR & KT).
    eapply (AU_A10_walkE.au10_s10cA FR14 fc14 _ RNG14 m16 (ac_sp F) pv (zr_rc zr) SHB kR ao' (wz (Z.of_N 10)) (wz (ac_fr F + 160)));
      [ clear - LOS ALO AR; unfold ARM_STACK_A in *; lia | clear - SPAB AB47; lia | exact PVP7 | clear - Epi Hni BTs AR; lia
      | exact RCR | clear; unfold SHB; lia | exact MI16
      | eapply rw_cells_transport; [| exact MU16| exact WM16| cbn [cells_size csize Nat.add disjoint_from]; clear; repeat split; lia];
        eapply rw_cells_transport; [exact CAO'| exact MU15| exact WM15| cbn [cells_size csize Nat.add disjoint_from]; clear; repeat split; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RPV14| clear; lia| clear; lia]
      | exact FIMG14 | exact KT | ].
    intros m17 y10 y11' y12 MU17 WM17 MI17 C32z.
    (* ---- the clears closed (keep's CLR); the frame facts at m17 ---- *)
    assert (CW17 : LibRepA.zs_curwA m17 pv (wz 0) (wz 0) (wz 0) (wz 0)).
    { unfold LibRepA.zs_curwA. rewrite Z.add_0_r.
      split; [| split; [| split]].
      - eapply rw_cells_transport; [| exact MU17| exact WM17| cbn [cells_size csize Nat.add disjoint_from]; clear; repeat split; lia].
        eapply rw_cells_transport; [exact C0z| exact MU16| exact WM16| cbn [cells_size csize Nat.add disjoint_from]; clear; repeat split; lia].
      - eapply rw_cells_transport; [exact C8z| exact MU17| exact WM17| cbn [cells_size csize Nat.add disjoint_from]; clear; repeat split; lia].
      - eapply rw_cells_transport; [exact C24z| exact MU17| exact WM17| cbn [cells_size csize Nat.add disjoint_from]; clear; repeat split; lia].
      - exact C32z. }
    assert (MU1417 : munch [(pv, pv + 12); (pv + 24, pv + 36)] m14 m17).
    { eapply (AU_A10_walkZ.munch3_10 _ _ _ _ m14 m15 m16 m17 MU15 MU16 MU17).
      intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (O1 & O2 & _). repeat split; clear - O1 O2; lia. }
    pose proof (wmono_trans psegs _ _ _ (wmono_trans psegs _ _ _ WM15 WM16) WM17) as WM1417.
    destruct (CLR m17 MU1417 WM1417 MI17 CW17) as (MC17 & PR1317).
    pose proof (AU_A21_libF.pslotsA_presFA AI F (winVA F) m13 m17 ES1 TOP NWs PR1317 PSL13) as PSL17.
    pose proof (AU_A21_libF.pscratchA_presFA AI F (winVA F) m13 m17 AOK ES1 TOP NWs NWf PR1317 PSC13) as PSC17.
    assert (PRA17 : presFA AI F (winArmA F) m m17).
    { pose proof (fun m' m'' P => ASpPres.presFA_weaken AI F _ _ m' m'' P (AU_A21_libF.winVA_arm F)) as WK.
      eapply ASpPres.presFA_trans; [| exact (WK _ _ PR1317)].
      eapply ASpPres.presFA_trans; [| exact (WK _ _ PR1213)].
      eapply ASpPres.presFA_trans; [| exact (WK _ _ PR1112)].
      eapply ASpPres.presFA_trans; [exact PRA10| exact (WK _ _ PR1011)]. }
    assert (AF17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d14).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans;
          [exact MF013| exact (AU_A16_proof.mf_of_mfA _ _ _ MF1314)| lia| lia].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX.
        lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2_proof.vmc_wf_ofA LIBA HPA AI glob_shzA
                  F RNG14 d14 st14 m17 c14 AOKs MC17) as VWF17.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG14 d14 st14 m17 c14)
                MC17) as (LA17 & LBL17 & errv17 & MO17).
    pose proof MO17 as (V17 & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK2
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK23
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK4
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPLE10
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPLE11
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPLE12
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPLE13 FPLE14)))))))
      as FPK14.
    assert (RCB : 0 <= AU_A10_walkS10c.au10_res (zr_rc zr) <= 1)
      by (unfold AU_A10_walkS10c.au10_res; destruct ((zr_rc zr =? 0) || (zr_rc zr =? 1))%bool; lia).
    (* ==== target_run+0x35e4: the clamp, the fold, the counters, the join (sites/au acct_tailK_r2, AU_A15_exit) ==== *)
    unfold AU_A10_base.P10_CLAMP.
    change (addr! (AddrAU.f_target_run + 0x35e4)) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP.
    erewrite regs_spA by exact ES1.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_clamp _ F RNG14 c14 FR14 fc14 VWF17 m17
              (Z.of_N 10) (AU_A10_walkS10c.au10_res (zr_rc zr)));
      [ change (Z.of_N 10) with 10; lia | clear - RCB; lia
      | exact (conj AOK (conj ES1 (conj S1T (conj FP14 PSL17)))) | exact V17 | exact MI17 | ].
    replace (Z.min (AU_A10_walkS10c.au10_res (zr_rc zr)) 2) with (AU_A10_walkS10c.au10_res (zr_rc zr)) by (clear - RCB; lia).
    exact (AU_A15_exit.exit_hnA LIBA HPA AI glob_shzA LR_FRAMEc LR_VM LAWS 10%N F RNG RNG14 d d14 st14 m m17 c14
             (AU_A10_walkS10c.au10_res (zr_rc zr))
             _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR14 fc14 AOK ES1 TOP FRM14 ltac:(clear - RCB; lia) NOK NLE NSK FPK14 MC17
             PSL17 PSC17 PRA17 DI14 AF17).
  Qed.
End Arm10E.
