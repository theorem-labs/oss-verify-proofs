(*                      (row AU_A20,              ;            's plan       , rulings        /        /       ): THE AU_A20
   ROW PROOF, arm 20 (inf_push) of target_run on the AU image, over       alone; the row theorem AU_A20_proof :
   Seg/AU_A20.AU_A20_stmt (RA-1 edition 2), by ArmBudA.arm_stmtAxB_of0 from push_A_r2 : arm_stmtA ... 20 at the instance
   LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA / LibRepA.hpA (the AU_A16_proof form).
   The walk: Pf/AU_A20_walk1 (entry .. inflate) and Pf/AU_A20_walk2 ed.2 (back from inflate .. the clamp entry
   target_run+0x35e4); the inlined report_ihdr: Pf/AU_A20_rih.rih20A (its AU home,    ).
   SECTION HYPOTHESES (Arm20AI; each a published AU statement or law at the instance): Z20 (the op's model equation);
   LR_FRAMEc LR_VM GS_FRAME (acct_post_r2's laws); LAWS (AsanLawsA_r2); STAGE WI3 note_siteA_r2 report_siteGP_r2
   note_counters_siteA_r2 (        ); IPUSH (my placed inflate_push_siteA_r2); NMSG (A_notemsgS); GS_FL20 (the flushes
   table's zero shadow); MSGB_A MSGS (the msg texts); HEAPFK (         's CALL form; AsanLawsAIH.heapfkI); NOTEO RSITEO
   (the opened sites, A_notemsgA's form; Sp/A_nsiteo, Sp/A_rsiteAo); LRA (AU_A26_proof's arena law; LibRepAP.lr_arenaA_ok);
   KCUR (A_kcurS, a Section hypothesis,                   ); BK20 / BKK20 (   , at (fun _ => True)).
         push_A_r2's Qed is split into seven Section lemmas p20cutD / A / R / N / B / C / E, each the proof state at a
   bullet-scope point (dumped by a       build,          's tools/mkcutAU2 with a pruned context, toascii / fix_unit;
   image numerals as AddrAU names, layout constants through addr!). Symbol plus offset only.
   EDITION 2 (      ): over sites/au/note_counters_siteA_r2 EDITION 2 (         ,         ;            's GAP         ed.1's
   pv was free): its one application at target_run+0x16c0 (in p20cutR) passes the push slot's bound, its K_INF entry and its
   pws word. Nothing else changed. SUPERSEDES                                  (never of record). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateHead InflateCarDef InflateCarReq ZApiMisc GzHeader.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A20.   (* the row statement, RA-1 ed.2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP MsgsTopA A_hnslotA A_ipushLA A_kcurS A20_rihS A20_rihcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_inf_siteA_r2 stage_siteAo_r2 dsl_u8_specA_r2
  inflate_push_siteA_r2 note_siteA_r2 acct_post_r2 acct_tailK_r2 report_siteGP_r2 note_counters_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKitM2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA StackA ShadowWrA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA A_hsiteA A_zallocA AFpZoneA ArmKit25A A_ksiteA A_cstrWA ASpKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFpZone AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF AU_A16_proof AU_A20_walk1 AU_A20_walk2 AU_A15_hn AU_A15_exit
  AU_A02_proof AU_A26_frame AU_A13_proof AU_A20_rih.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_nsiteSo A_rsiteSo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_okitA RelroCellsA A_refileIG A_wdsiteA A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require inflate_push_siteA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_ipushL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2 acct_tailK_r2_proof acct_post_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpPres ArmReadA A_hsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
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
Ltac pr20 tag := idtac "PROBE20" tag; match goal with |- ?g => idtac g end; fail 1.
Ltac prh20 H := let T := type of H in idtac "HYP20"; idtac H; idtac T.
(**      inside a sub-proof, drop the context's disjunctions before lia (each one doubles its work) *)
Ltac nodj20 := repeat match goal with H : _ \/ _ |- _ => clear H end.
(** separation side goals over the shadow map (in a cleared context) *)
Ltac sep20 := unfold SHB, AU_A20_walk1.AU20_FLUSHES in *; rewrite ?Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *;
  Z.div_mod_to_equations; lia.

(** the entry: op-table word 20 *)
Lemma AU20_ENTRY_arm : AU_A20_walk1.AU20_ENTRY = A_ARM_ENTRY 20.
Proof. vm_compute. reflexivity. Qed.

(** the first word of a writable byte run, as a C8 cell *)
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

(** slot run 4's words s1 + 424 (sc_out's static base) and s1 + 440 (sc_in's) (slots_ctxA's ta_sco / ta_sci; as AU_A16's
    scd_slotA) *)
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

(** slot run 4's word s1 + 392: the shadow offset SHB (slots_ctxA's ta_shoff) *)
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

(** slot run 4's word s1 + 368: F + 160 (slots_ctxA's ta_dlen223, s5's reload) *)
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

(** the arm's result code as the machine computes it (+0x1868: rc >= 2 unsigned) *)
Lemma push_res_eq20 : forall rcv,
  (if ((rcv =? Z_OK) || (rcv =? Z_STREAM_END))%bool then DSL_OK else DSL_LIBERR)
  = (if ((rcv =? 0) || (rcv =? 1))%bool then 0 else 1).
Proof. intros rcv. reflexivity. Qed.

(** slot run 3's word s1 + 336: &ihdr (slots_ctxA's ta_ihdr) *)
Lemma ihdr_slotA {rc : runConstT} : forall F (m : word -> option byte), pslotsA F m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 336) [C8 (wz AddrAU.d_ihdr)].
Proof.
  intros F m (s & SC & R1 & R2 & R3 & R4).
  assert (E : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_ihdr s = AddrAU.d_ihdr)
    by (unfold slots_ctxA in SC; cbv zeta in SC; tauto).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells in R3.
  cbn [map] in R3.
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_; _; _; _; _; _; _; _; _; _; _; _] _) R3)
    as [_ R3b].
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _) R3b) as [R336 _].
  rewrite E in R336. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3 in R336.
  cbn [cells_size csize Nat.add] in R336.
  eapply AU_A02_proof.rw_cells_eqaddrA; [exact R336| lia].
Qed.

(** dsl_u8's run moves the program counter only *)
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

(** a byte of a byte list, and dsl_u8's value *)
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

(** one munch over two window lists, as two munches through an intermediate memory (Lib/Frame's memory is a function:
    the intermediate one takes m' inside W1 and m elsewhere) *)
Lemma outside_dec20 : forall (W : list (Z * Z)) (x : Z), {outside W x} + {~ outside W x}.
Proof.
  induction W as [|[lo hi] W IH]; intros x; cbn [outside].
  - left; exact I.
  - destruct (IH x) as [H|H].
    + destruct (Z_lt_le_dec x lo) as [L|L]; [left; split; [lia| exact H]|].
      destruct (Z_lt_le_dec x hi) as [L2|L2]; [right; intros [X _]; lia| left; split; [lia| exact H]].
    + right; intros [_ X]; exact (H X).
Qed.

Lemma outside_app20 : forall (W1 W2 : list (Z * Z)) x, outside (W1 ++ W2) x <-> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[lo hi] W1 IH]; intros W2 x; cbn [outside app].
  - tauto.
  - rewrite IH. tauto.
Qed.

Lemma wview_ext20 : forall segs (m1 m2 : word -> option byte) x, m1 x = m2 x -> wview segs m1 x = wview segs m2 x.
Proof. intros segs m1 m2 x H. unfold wview. rewrite H. reflexivity. Qed.

Lemma munch_split20 : forall segs (W1 W2 : list (Z * Z)) (m m' : word -> option byte),
  munch (W1 ++ W2) m m' -> wmono segs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv segs m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv segs m' ->
  exists m1, munch W1 m m1 /\ munch W2 m1 m' /\ munch W2 m' m1 /\ wmono segs m m1 /\ wmono segs m1 m'
             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv segs m1.
Proof.
  intros segs W1 W2 m m' MU WM MI MI'.
  exists (fun x => if outside_dec20 W1 (bv_unsigned x) then m x else m' x).
  split; [| split; [| split; [| split; [| split]]]].
  - intros x Hx. cbv beta. destruct (outside_dec20 W1 (bv_unsigned x)) as [_|N]; [reflexivity| contradiction].
  - intros x Hx. cbv beta. destruct (outside_dec20 W1 (bv_unsigned x)) as [O|_]; [| reflexivity].
    exact (MU x (proj2 (outside_app20 W1 W2 _) (conj O Hx))).
  - intros x Hx. cbv beta. destruct (outside_dec20 W1 (bv_unsigned x)) as [O|_]; [| reflexivity].
    symmetry. exact (MU x (proj2 (outside_app20 W1 W2 _) (conj O Hx))).
  - intros x Hx. destruct (outside_dec20 W1 (bv_unsigned x)) as [O|N] eqn:E.
    + rewrite (wview_ext20 segs _ m x) by (cbv beta; rewrite E; reflexivity). exact Hx.
    + rewrite (wview_ext20 segs _ m' x) by (cbv beta; rewrite E; reflexivity). exact (WM x Hx).
  - intros x Hx. destruct (outside_dec20 W1 (bv_unsigned x)) as [O|N] eqn:E.
    + rewrite (wview_ext20 segs _ m x) in Hx by (cbv beta; rewrite E; reflexivity). exact (WM x Hx).
    + rewrite (wview_ext20 segs _ m' x) in Hx by (cbv beta; rewrite E; reflexivity). exact Hx.
  - intros a b H. cbv beta in H. destruct (outside_dec20 W1 (bv_unsigned a)); [exact (MI a b H)| exact (MI' a b H)].
Qed.

(** flushes[fl]'s shadow byte from the 20-byte global's shz (the ASan A20_kitPA.flush_sh20, at the AU address) *)
Lemma flush_sh20A : forall (m : word -> option byte) fl, shz psegs m AU_A20_walk1.AU20_FLUSHES 20 -> 0 <= fl < 5 ->
  exists kf, u8ro psegs m (Z.shiftr (AU_A20_walk1.AU20_FLUSHES + 4 * fl) 3 + SHB) [Z_to_bv 8 kf]
    /\ (kf = 0 \/ (1 <= kf <= 7 /\ (AU_A20_walk1.AU20_FLUSHES + 4 * fl) mod 8 + 3 < kf)).
Proof.
  intros m fl (r & SL & U) FL. unfold shz_bytes in U.
  replace (nshz AU_A20_walk1.AU20_FLUSHES 20) with 3%nat in U by (vm_compute; reflexivity).
  cbn [Nat.pred repeat app] in U. unfold u8ro, shadow_of in *.
  change [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 r] with ([Z_to_bv 8 0] ++ [Z_to_bv 8 0] ++ [Z_to_bv 8 r]) in U.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app in U. destruct U as [U0 U12].
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app in U12. destruct U12 as [U1 U2].
  cbn [length Z.of_nat Pos.of_succ_nat] in U1, U2.
  assert (C : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4) by lia.
  destruct C as [E|[E|[E|[E|E]]]]; subst fl.
  - exists 0. split; [exact U0| left; reflexivity].
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (AU_A20_walk1.AU20_FLUSHES + 4 * 1) 3 + SHB) with (Z.shiftr AU_A20_walk1.AU20_FLUSHES 3 + SHB) by reflexivity.
    exact U0.
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (AU_A20_walk1.AU20_FLUSHES + 4 * 2) 3 + SHB) with (Z.shiftr AU_A20_walk1.AU20_FLUSHES 3 + SHB + 1)
      by reflexivity.
    exact U1.
  - exists 0. split; [| left; reflexivity].
    replace (Z.shiftr (AU_A20_walk1.AU20_FLUSHES + 4 * 3) 3 + SHB) with (Z.shiftr AU_A20_walk1.AU20_FLUSHES 3 + SHB + 1)
      by reflexivity.
    exact U1.
  - exists r. split.
    + replace (Z.shiftr (AU_A20_walk1.AU20_FLUSHES + 4 * 4) 3 + SHB) with (Z.shiftr AU_A20_walk1.AU20_FLUSHES 3 + SHB + 1 + 1)
        by reflexivity.
      exact U2.
    + unfold shz_last_ok in SL. destruct SL as [SL|SL]; [left; exact SL| right].
      replace ((AU_A20_walk1.AU20_FLUSHES + 4 * 4) mod 8) with 0 by (vm_compute; reflexivity).
      replace ((AU_A20_walk1.AU20_FLUSHES + 20 - 1) mod 8) with 3 in SL by (vm_compute; reflexivity).
      lia.
Qed.

(** five words as one cell list, and back *)
Lemma words5_20 {rc : runConstT} : forall (m : word -> option byte) A (a b c d e : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [C8 a] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (A + 8) [C8 b] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (A + 16) [C8 c] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (A + 24) [C8 d] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (A + 32) [C8 e] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [C8 a; C8 b; C8 c; C8 d; C8 e].
Proof.
  intros m A a b c d e H0 H1 H2 H3 H4.
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A [C8 a] _)).
  split; [exact H0|]. change (Z.of_nat (cells_size [C8 a])) with 8.
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (A + 8) [C8 b] _)).
  split; [exact H1|]. change (Z.of_nat (cells_size [C8 b])) with 8. replace (A + 8 + 8) with (A + 16) by lia.
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (A + 16) [C8 c] _)).
  split; [exact H2|]. change (Z.of_nat (cells_size [C8 c])) with 8. replace (A + 16 + 8) with (A + 24) by lia.
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (A + 24) [C8 d] _)).
  split; [exact H3|]. change (Z.of_nat (cells_size [C8 d])) with 8. replace (A + 24 + 8) with (A + 32) by lia.
  exact H4.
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

(** one granule of a zero-shadow run (the ASan A20_kitPA.shz0_gran20) *)
Lemma shz0_gran20A : forall (m : word -> option byte) P len k, shz0 psegs m P len -> P mod 8 = 0 -> 0 <= P -> P + len <= 2 ^ 60 ->
  0 <= k -> 8 * k + 8 <= len -> u8ro psegs m (Z.shiftr (P + 8 * k) 3 + SHB) [Z_to_bv 8 0].
Proof.
  intros m P len k SZ P8 P0 PT K0 KL.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m P len (P + 8 * k) 8 P0
                ltac:(lia) ltac:(lia) ltac:(lia) PT SZ) as S1.
  unfold shz0 in S1.
  assert (N1 : nshz (P + 8 * k) 8 = 1%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace ((P + 8 * k + 8 - 1) / 8) with ((P + 8 * k) / 8) by (clear - P8 P0 K0; Z.div_mod_to_equations; lia).
    replace ((P + 8 * k) / 8 - (P + 8 * k) / 8 + 1) with 1 by lia. reflexivity. }
  rewrite N1 in S1. exact S1.
Qed.

(** dsl.c's flushes[b % 5] as the walk's register value *)
Lemma flush_eq20 : forall b, 0 <= b < 256 ->
  ZArmsGen.inf_flushes (if (5 =? 0)%N then 0%N else (Z.to_N b mod 5)%N)
  = match b mod 5 with 0 => 0 | 1 => 2 | 2 => 4 | 3 => 5 | _ => 6 end.
Proof.
  intros b H. change (if (5 =? 0)%N then 0%N else (Z.to_N b mod 5)%N) with (Z.to_N b mod Z.to_N 5)%N.
  rewrite <- Z2N.inj_mod by lia.
  assert (C : b mod 5 = 0 \/ b mod 5 = 1 \/ b mod 5 = 2 \/ b mod 5 = 3 \/ b mod 5 = 4)
    by (pose proof (Z.mod_pos_bound b 5 ltac:(lia)); lia).
  destruct C as [E|[E|[E|[E|E]]]]; rewrite E; reflexivity.
Qed.

(** dsl_bounded's cap for sc_out as the walk's (lo + 256 hi) mod 16385 *)
Lemma cap_eq20 : forall x, 0 <= x ->
  Z.of_N ((Z.to_N x) mod ((if (DSL_BUF_MAX Lz <? SC_OUT)%N then DSL_BUF_MAX Lz else SC_OUT) + 1))%N = x mod 16385.
Proof.
  intros x H. change ((if (DSL_BUF_MAX Lz <? SC_OUT)%N then DSL_BUF_MAX Lz else SC_OUT) + 1)%N with 16385%N.
  rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity.
Qed.

(** the four cursor cells as the site reads them *)
Lemma zi_cur20 : forall (m : word -> option byte) pv a b c e,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m pv [C8 (wz a); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz b)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + 24)
    [C8 (wz c); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz e)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.zi_cursorsA m pv a b c e.
Proof.
  intros m pv a b c e H1 H2. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.zi_cursorsA. rewrite Z.add_0_r.
  destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m pv [C8 (wz a)]
                     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz b)]) H1) as [X1 X2].
  destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (pv + 24) [C8 (wz c)]
                     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz e)]) H2) as [X3 X4].
  split; [exact X1|]. split; [exact X2|]. split; [exact X3|].
  replace (pv + 32) with (pv + 24 + Z.of_nat (cells_size [C8 (wz c)])) by (cbn; lia). exact X4.
Qed.

(** the walk's flush value is one of inflate's flush codes *)
Lemma flush_rng20 : forall q, 0 <= q < 5 -> Z_NO_FLUSH <= (match q with 0 => 0 | 1 => 2 | 2 => 4 | 3 => 5 | _ => 6 end) <= Z_TREES.
Proof.
  intros q H. assert (C : q = 0 \/ q = 1 \/ q = 2 \/ q = 3 \/ q = 4) by lia.
  destruct C as [E|[E|[E|[E|E]]]]; subst q; split; vm_compute; discriminate.
Qed.

(** a word cell's low byte as a one-byte cell (lbu of the word's first byte) *)
Lemma c8_lo20 : forall (m : word -> option byte) A v, 0 <= v < 2^64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [C8 (wz v)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [C1 (Z_to_bv 8 (v mod 256))].
Proof.
  intros m A v Hv H.
  assert (H2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A
                 ([C1 (Z_to_bv 8 (bv_unsigned (wz v)))] ++ [CB 7 (Z_to_le_bytes 7 (Z.shiftr (bv_unsigned (wz v)) 8))])).
  { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_recast; [exact H| | |].
    - cbn. split; [exact I| split; [reflexivity| exact I]].
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
    - reflexivity. }
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_app in H2. destruct H2 as [H3 _].
  replace (Z_to_bv 8 (v mod 256)) with (Z_to_bv 8 (bv_unsigned (wz v))); [exact H3|].
  rewrite (MState.unsigned_lit v) by lia. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 8) with 256. rewrite Z.mod_mod by lia. reflexivity.
Qed.

(** two words as one cell list *)
Lemma words2_20 : forall (m : word -> option byte) A (a b : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [C8 a] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (A + 8) [C8 b] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [C8 a; C8 b].
Proof.
  intros m A a b H0 H1.
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A [C8 a] _)).
  split; [exact H0| exact H1].
Qed.

(** the walk's flush value as a small number *)
Lemma flush_rng20b : forall q, 0 <= q < 5 -> 0 <= (match q with 0 => 0 | 1 => 2 | 2 => 4 | 3 => 5 | _ => 6 end) <= 6.
Proof.
  intros q H. assert (C : q = 0 \/ q = 1 \/ q = 2 \/ q = 3 \/ q = 4) by lia.
  destruct C as [E|[E|[E|[E|E]]]]; subst q; cbv; split; discriminate.
Qed.

(** arm 20's note line: its length and bytes (the ASan A20_topTA's ipush_line_lenA / ipush_line_bytesA, with AU_A16's
    decimal lengths) *)
Lemma ipush_line_len20 : forall wb flush inn cap rc left,
  1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength
         (DslBytes.s "inf_push wb=" ++ sdecZ wb ++ DslBytes.s " flush=" ++ sdecZ flush ++ DslBytes.s " in=" ++ udecZ inn
          ++ DslBytes.s " cap=" ++ udecZ cap ++ DslBytes.s " rc=" ++ sdecZ rc ++ DslBytes.s " left=" ++ udecZ left
          ++ DslZlib.nl) <= 239.
Proof.
  intros. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength, DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (AU_A16_proof.sdecZ_lengthSD wb) as L1. pose proof (AU_A16_proof.sdecZ_lengthSD flush) as L2.
  pose proof (AU_A16_proof.udecZ_lengthSD inn) as L3. pose proof (AU_A16_proof.udecZ_lengthSD cap) as L4.
  pose proof (AU_A16_proof.sdecZ_lengthSD rc) as L5. pose proof (AU_A16_proof.udecZ_lengthSD left) as L6.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6.
  generalize dependent (sdecZ wb). generalize dependent (sdecZ flush). generalize dependent (udecZ inn).
  generalize dependent (udecZ cap). generalize dependent (sdecZ rc). generalize dependent (udecZ left). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add String.length]. lia.
Qed.
Lemma ipush_line_bytes20 : forall wb flush inn cap rc left,
  Forall (fun ch => 0 <= ch < 256)
    (DslBytes.s "inf_push wb=" ++ sdecZ wb ++ DslBytes.s " flush=" ++ sdecZ flush ++ DslBytes.s " in=" ++ udecZ inn
     ++ DslBytes.s " cap=" ++ udecZ cap ++ DslBytes.s " rc=" ++ sdecZ rc ++ DslBytes.s " left=" ++ udecZ left ++ DslZlib.nl).
Proof.
  intros. unfold DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

(** note_counters' line length (the ASan A20_topTA.cnt_lineA_len, with AU_A16's decimal and AU_A13's hex lengths) *)
Lemma cnt_line_len20 : forall z : zstrm,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength
    (DslBytes.s "  tin=" ++ udecZ (zs_total_in z) ++ DslBytes.s " tout=" ++ udecZ (zs_total_out z) ++ DslBytes.s " adler="
     ++ DslZlib.hex8 (zs_adler z) ++ DslBytes.s " dtype=" ++ sdecZ (zs_data_type z) ++ DslZlib.nl) <= 239.
Proof.
  intros z. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength, DslZlib.nl, DslZlib.hex8. cbv delta [DslBytes.byte].
  pose proof (AU_A16_proof.udecZ_lengthSD (zs_total_in z)) as L1. pose proof (AU_A16_proof.udecZ_lengthSD (zs_total_out z)) as L2.
  pose proof (AU_A13_proof.hexw_length 8 (zs_adler z)) as L3. pose proof (AU_A16_proof.sdecZ_lengthSD (zs_data_type z)) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ (zs_total_in z)). generalize dependent (udecZ (zs_total_out z)).
  generalize dependent (DslZlib.hexw 8 (zs_adler z)). generalize dependent (sdecZ (zs_data_type z)). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add String.length]. lia.
Qed.

(** a %d argument in a register (the ASan A20_topTA.arg_i20, at the AU note site's arg_staticA) *)
Lemma arg_i20A : forall x i, -2^31 <= i < 2^31 -> x = i ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA (wz x)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i i).
Proof. intros x i R ->. split; [exact R|]. rewrite MState.unsigned_lit_wrap. apply AU_A16_proof.mod64_mod32SD. Qed.

(** the D-state after the call (the grants, at most two), hd_put_sync and the slot's hstore (the ASan A20_topCA.mfA_refile20
    at the AU site's two ticks) *)
Lemma mfA_refile20A : forall (d : DS) nb n' id hd' slot z' st' hn,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d <= n'
    <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + 2 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 2 d
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIS.refile_iA
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIPS.hput_syncA
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d
                (nb ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)) n') id hd')
       slot z' st' hn).
Proof.
  intros d nb n' id hd' slot z' st' hn PC AN.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIS.refile_iA,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIPS.hput_syncA.
  destruct (id =? 0); constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** an empty range's shadow fact, from the first granule's (report of an empty output) *)
Lemma shz_nil20 : forall (m : word -> option byte) P, 0 <= P -> shz psegs m P 8 -> shz psegs m P 0.
Proof.
  intros m P P0 (r & SL & U). exists 0. split; [left; reflexivity|].
  unfold shz_bytes in *.
  destruct (Z.eq_dec (P mod 8) 0) as [A|A].
  - assert (N8 : nshz P 8 = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((P + 8 - 1) / 8 - P / 8 + 1) with 1 by (clear - A P0; Z.div_mod_to_equations; lia). reflexivity. }
    assert (N0 : nshz P 0 = 0%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((P + 0 - 1) / 8 - P / 8 + 1) with 0 by (clear - A P0; Z.div_mod_to_equations; lia). reflexivity. }
    rewrite N8 in U. rewrite N0. cbn [Nat.pred repeat app] in U |- *.
    unfold shz_last_ok in SL. destruct SL as [E| (R1 & R2)]; [subst r; exact U|].
    exfalso. replace ((P + 8 - 1) mod 8) with 7 in R2 by (clear - A P0; Z.div_mod_to_equations; lia). lia.
  - assert (N8 : nshz P 8 = 2%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((P + 8 - 1) / 8 - P / 8 + 1) with 2 by (clear - A P0; Z.div_mod_to_equations; lia). reflexivity. }
    assert (N0 : nshz P 0 = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((P + 0 - 1) / 8 - P / 8 + 1) with 1 by (clear - A P0; Z.div_mod_to_equations; lia). reflexivity. }
    rewrite N8 in U. rewrite N0. cbn [Nat.pred repeat app] in U |- *.
    change [Z_to_bv 8 0; Z_to_bv 8 r] with ([Z_to_bv 8 0] ++ [Z_to_bv 8 r]) in U.
    unfold u8ro in *. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app in U. destruct U as [U _]. exact U.
Qed.

(** the model's table steps after the call (the ASan A20_topCA RunC's implMDA_hd_put_syncA) *)
Lemma implMDA_hd_put_sync20 {rc : runConstT} : forall {B} RNG (id : Z) (h : gz_header)
    (k : unit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj B) (d : DS) s Q ms,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
    (k tt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIPS.hput_syncA d id h)) s Q ms ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (ZArmsGen.hd_put_sync (St:=PStateA) (ptr:=aptrA) id h) k d) s Q ms.
Proof.
  intros B RNG id h k d s Q ms H.
  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG _
           (fun d0 => (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIPS.hput_syncA d0 id h))); [| exact H].
  intros s0. unfold ZArmsGen.hd_put_sync, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIPS.hput_syncA.
  destruct (id =? 0); reflexivity.
Qed.

(** the walks run with one SP for sp and s1 (ac_s1 F = ac_sp F): back to the loop's register file *)
Lemma regs_spA : forall F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6, ac_s1 F = ac_sp F ->
  mkR ra (wz (ac_sp F)) gp tp t0 t1 t2 s0 (wz (ac_sp F)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (ac_fr F + 160)) s6
      (wz (shadow_of (ac_fr F))) (wz 1) s9 (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6
  = arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6.
Proof. intros. unfold arm_regsA. rewrite H. reflexivity. Qed.

Section Arm20AI.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis Z20 : zstepD 20%N = ZArmsGen.op_inf_push (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis LR_FRAMEc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIBA.
  Hypothesis GS_FRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis LR_VM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA LIBA.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis STAGE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_siteAo_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis WI3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_inf_siteA_r2_stmt3 RESV LIBA HPA AI glob_shzA.
  (** the flushes table's shadow (the ASan row's GS_FL20, D17b/DUA/Tr2/Pf/A_A20_proof.v, at the AU address) *)
  Hypothesis GS_FL20 : forall m, glob_shzA m -> shz psegs m AU_A20_walk1.AU20_FLUSHES 20.
  (** the call: inflate() on the slot's stream (my placed site,                                                   ) *)
  Hypothesis IPUSH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflate_push_siteA_r2.inflate_push_siteA_r2_stmt
                       RESV LIBA HPA AI glob_shzA.
  (** the tail's sites, as AU_A16's *)
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis report_siteGP_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.report_siteGP_r2.report_siteGP_r2_stmt
                                  LIBA HPA AI glob_shzA.
  Hypothesis note_counters_siteA_r2 :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_counters_siteA_r2.note_counters_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis NMSG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.note_msg_siteAo_stmt LIBA HPA AI glob_shzA.
  Hypothesis MSGB_A : forall m msg p, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m -> 10 <= msg <= 27 ->
    In p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.MsgA.msgA_addrs msg) ->
    0 < p /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m p (zlength (ZApiMisc.zmsg msg) + 1) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m p (zlength (ZApiMisc.zmsg msg) + 1) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.msg_strA m p (ZApiMisc.zmsg msg)).
  Hypothesis MSGS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.MsgsTopA.msgs_lawA glob_shzA.
  (** a live heap block lies apart from the fake region (         's CALL site proof's HEAPFK; AsanLawsAIH.heapfkI closes it at
      the instance): the output bytes ride through the notes *)
  Hypothesis HEAPFK : forall L RNG st LB m p A n,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= A.
  (** report_ihdr (             ): the opened note and report sites (A_notemsgA's NOTEO / RSITEO; placed proofs
      Sp/A_nsiteo.note_siteAo, Sp/A_rsiteAo.report_siteAo) and the arena law (AU_A26_proof's LRA; at the instance
      LibRepAP.lr_arenaA_ok) *)
  Hypothesis NOTEO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_nsiteSo.note_siteAo_stmt LIBA HPA AI glob_shzA.
  Hypothesis RSITEO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_rsiteSo.report_siteAo_stmt LIBA HPA AI glob_shzA.
  Hypothesis LRA : forall m d ps LA LBL b p A n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d = (p, n) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena b ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t b ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks b -> LIBA m b ps LA LBL -> LIBA m d ps ((p, A, n) :: LA) LBL.
  (** keep(V, K_RAW, sc_out, produced) and the four cursor clears (                    a Section hypothesis, not A_kcurA) *)
  Hypothesis KCUR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_kcurS.keep_cur_infA_stmt RESV LIBA HPA AI glob_shzA.

  (** one dsl_u8 CALL of the inlined arm at sp = ac_sp F, in CPS (AU_A02_proof.ax8A_u8M's form over MemInvAc; the close by
      AU_A15_exit.u8_closeA) *)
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

  (**               (Qed cut of push_A_r2,          's mkcutAU2): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma p20cutE :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (s0 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (ES1 : ac_s1 F = ac_sp F),
    forall (S1T : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (PRG : 0 < zlength (d_prog d)),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (LOS : ac_lo F + 131072 <= ac_sp F),
    forall (SPAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (STOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (cfk : Z),
    forall (INFK : In {| AU_A15_exit.TK.AB.ab_kind := ABase.ABFake cfk; AU_A15_exit.TK.AB.ab_addr := ac_fr F; AU_A15_exit.TK.AB.ab_size := AFake_iface.fk_fsize cfk |} (ac_fk F)),
    forall (VSZ : A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize cfk),
    forall (VIM : AddrAU.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (AOKs : actx_siteA F),
    forall (LA : list (aptrA * Z * Z)),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (SCB1 : ASpFrame.A_SCI_BASE + 1192 = AddrAU.d_sc_in),
    forall (SCB2 : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (SCB3 : ASpFrame.A_SCD_BASE + 1240 = AddrAU.d_sc_dict),
    forall (SCB4 : ASpFrame.A_SCW_BASE + 1264 = AddrAU.d_sc_win),
    forall (T1 : zt_in_ok (d_t d) = true),
    forall (T2 : zt_out_ok (d_t d) = true),
    forall (T3 : zt_dict_ok (d_t d) = true),
    forall (T4 : zt_win_ok (d_t d) = true),
    forall (LA0 : list (aptrA * Z * Z)),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (ELA : LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (C4 : rw_cells psegs m AddrAU.d_sc_win [C8 (wz (A4 + 16))]),
    forall (BK1 : AddrAU.img_hi <= A1 /\ A1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A1 /\ A1 + 8208 <= ATOP),
    forall (BT1 : A1 + 8208 <= ATOP),
    forall (BK2 : AddrAU.img_hi <= A2 /\ A2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A2 /\ A2 + 16400 <= ATOP),
    forall (BT2 : A2 + 16400 <= ATOP),
    forall (BK1' : AddrAU.img_hi <= A1),
    forall (BK2' : AddrAU.img_hi <= A2),
    forall (m1 : mem),
    forall (WM1 : wmono psegs m m1),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    forall (d2 : DS),
    forall (RNG2 : ExecF.footprint),
    forall (m2 : mem),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (HSK : ac_sp F + 504 <> 0 -> m2 (wa (shadow_of (ac_sp F + 504))) = m1 (wa (shadow_of (ac_sp F + 504))) /\ (wview psegs m1 (wa (shadow_of (ac_sp F + 504))) <> None -> wview psegs m2 (wa (shadow_of (ac_sp F + 504))) <> None)),
    forall (PVP : 0 < pv < 2 ^ 64),
    forall (SLT : (slot < 16)%N),
    forall (HNR : 0 <= hnv < 2 ^ 64),
    forall (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWS2 : nthN slot (pws c2) 0 = pv),
    forall (TOP : ac_s1 F + 536 <= 2 ^ 47),
    forall (w2 : word),
    forall (HW2 : w2 = wz hnv),
    forall (FPK2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (LA2 LBL2 : list (aptrA * Z * Z)),
    forall (IB12 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F),
    forall (IB32 : ac_pay F + zlength (d_prog d2) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (T12 : zt_in_ok (d_t d2) = true),
    forall (T22 : zt_out_ok (d_t d2) = true),
    forall (T32 : zt_dict_ok (d_t d2) = true),
    forall (T42 : zt_win_ok (d_t d2) = true),
    forall (LA02 : list (aptrA * Z * Z)),
    forall (r1 r2 r3 r4 : aptrA),
    forall (B1 B2 B3 B4 : Z),
    forall (ELA2 : LA2 = LA02 ++ [(r4, B4, 32784); (r3, B3, 32784); (r2, B2, 16400); (r1, B1, 8208)]),
    forall (BK12 : AddrAU.img_hi <= B1 /\ B1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B1 /\ B1 + 8208 <= ATOP),
    forall (BT12 : B1 + 8208 <= ATOP),
    forall (BK22 : AddrAU.img_hi <= B2 /\ B2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B2 /\ B2 + 16400 <= ATOP),
    forall (BT22 : B2 + 16400 <= ATOP),
    forall (BK12' : AddrAU.img_hi <= B1),
    forall (BK22' : AddrAU.img_hi <= B2),
    forall (m3 : mem),
    forall (WM3 : wmono psegs m2 m3),
    forall (H360 : rw_cells psegs m3 (ac_sp F + 360) [C8 (wz (Z.of_N 20))]),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (RNG3 : ExecF.footprint),
    forall (m4 : mem),
    forall (c3 : vmc),
    forall (EH3 : mv_h c3 = mv_h c2),
    forall (EA3 : mv_arena c3 = mv_arena c2),
    forall (ILEN : zlength inb <= Z.of_N (stage_siteAo_r2.scr_capA 0)),
    forall (PR23 : presFA AI F (winVA F) m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (FPK23 : AFpZone.fpk (ac_L F) RNG2 RNG3),
    forall (KP3 : d_prog d3 = d_prog d2),
    forall (PRG3 : 0 < zlength (d_prog d3)),
    forall (m5 : mem),
    forall (PR45 : presFA AI F (winVA F) m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (PRG5 : 0 < zlength (d_prog (A_hsiteS.u8DA d3).2)),
    forall (m6 : mem),
    forall (PR56 : presFA AI F (winVA F) m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (PRG6 : 0 < zlength (d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2)),
    forall (m7 : mem),
    let c7 : vmc := set_pc (set_pc (set_pc c3 (U_u8.u8_pc c3)) (U_u8.u8_pc (set_pc c3 (U_u8.u8_pc c3)))) (U_u8.u8_pc (set_pc (set_pc c3 (U_u8.u8_pc c3)) (U_u8.u8_pc (set_pc c3 (U_u8.u8_pc c3))))) in
    let dC : DS := (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 in
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    forall (WM7 : wmono psegs m6 m7),
    forall (KHA : d_h (A_hsiteS.u8DA d3).2 = d_h d3),
    forall (KTA : d_t (A_hsiteS.u8DA d3).2 = d_t d3),
    forall (KNA : d_alloc_n (A_hsiteS.u8DA d3).2 = d_alloc_n d3),
    forall (KPA : d_prog (A_hsiteS.u8DA d3).2 = d_prog d3),
    forall (KBA : d_blocks (A_hsiteS.u8DA d3).2 = d_blocks d3),
    forall (KHB : d_h (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_h (A_hsiteS.u8DA d3).2),
    forall (KTB : d_t (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_t (A_hsiteS.u8DA d3).2),
    forall (KNB : d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_alloc_n (A_hsiteS.u8DA d3).2),
    forall (KPB : d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_prog (A_hsiteS.u8DA d3).2),
    forall (KBB : d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_blocks (A_hsiteS.u8DA d3).2),
    forall (KHC : d_h dC = d_h (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KTC : d_t dC = d_t (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KNC : d_alloc_n dC = d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KPC : d_prog dC = d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KBC : d_blocks dC = d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (LOR : 0 <= (A_hsiteS.u8DA d3).1 < 256),
    forall (HIR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1 < 256),
    forall (BBR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 < 256),
    forall (VT : V_A F + A_V_SIZE <= ATOP),
    forall (NWs : forall a : Z, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a),
    forall (NWf : forall a : Z, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a),
    forall (WM47 : wmono psegs m4 m7),
    forall (DVB : B1 + 8208 <= ac_fr F \/ ac_fr F + AFake_iface.fk_fsize cfk <= B1),
    forall (LA7 : list (aptrA * Z * Z)),
    forall (IB17 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB27 : ac_cfg F + zlength (d_cfg dC) <= ac_pay F),
    forall (IB37 : ac_pay F + zlength (d_prog dC) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (LEN47 : (4 <= length LA7)%nat),
    forall (HL167 : length (d_h dC) = 16%nat),
    forall (PL167 : length (pws c7) = 16%nat),
    forall (KH3 : d_h d3 = d_h d2),
    forall (KT3 : d_t d3 = d_t d2),
    forall (KB3 : d_blocks d3 = d_blocks d2),
    forall (KN3 : d_alloc_n d3 = d_alloc_n d2),
    forall (NTHC : nthN slot (d_h dC) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWS3 : nthN slot (pws c3) 0 = pv),
    forall (PWS7 : nthN slot (pws c7) 0 = pv),
    forall (SLTi : (N.to_nat slot < 16)%nat),
    forall (NTHi : nth (N.to_nat slot) (d_h dC) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWi : nth (N.to_nat slot) (pws c7) 0 = pv),
    forall (Asb ksb : Z),
    forall (LA07 : list (aptrA * Z * Z)),
    forall (r17 r27 r37 r47 : aptrA),
    forall (B27 B37 B47 : Z),
    forall (Epi : pv = Asb + 16),
    forall (Hni : 16 + 112 <= ksb),
    forall (PVP7 : 0 < pv),
    forall (PV87 : pv mod 8 = 0),
    forall (PVT7 : pv + 2 ^ 8 <= 2 ^ 64),
    forall (BKs : AddrAU.img_hi <= Asb /\ Asb + ksb <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Asb /\ Asb + ksb <= ATOP),
    forall (B1s : 1 <= ksb),
    forall (BTs : Asb + ksb <= ATOP),
    forall (AR : (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN) <= ATOP <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX)),
    forall (IL : Z.of_nat (length inb) <= 8192),
    forall (FLR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 < 5),
    forall (kf : Z),
    forall (KF : kf = 0 \/ 1 <= kf <= 7 /\ (AU_A20_walk1.AU20_FLUSHES + 4 * ((A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5)) mod 8 + 3 < kf),
    forall (mZ : mem),
    forall (WMz : wmono psegs m7 mZ),
    forall (m8 : mem),
    forall (MU8Z : munch [(ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] m8 mZ),
    forall (WM78 : wmono psegs m7 m8),
    forall (WM8Z : wmono psegs m8 mZ),
    forall (PR78 : presFA AI F (winVA F) m7 m8),
    forall (BT17 : B1 + 8208 <= ATOP),
    forall (BK17 : AddrAU.img_hi <= B1 /\ B1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B1 /\ B1 + 8208 <= ATOP),
    forall (ELA7 : LA7 = LA07 ++ [(r47, B47, 32784); (r37, B37, 32784); (r27, B27, 16400); (r17, B1, 8208)]),
    forall (DSI : Asb + ksb <= B1 \/ B1 + 8208 <= Asb),
    forall (FLB : Z_NO_FLUSH <= match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end <= Z_TREES),
    forall (RMC : d_alloc_n dC + inflate_push_siteA_r2.ZIF_TICKS_A_r2 < 2 ^ 31),
    forall (OPR : 0 <= B2 + 16 < 2 ^ 64),
    forall (ILZ : zlength inb <= 8192),
    forall (ist4 : inflate_state),
    forall (zr : ZRet),
    forall (hd4 : gz_header),
    forall (d4 : DS),
    forall (RNG4 : ExecF.footprint),
    forall (FPK4 : AFpZone.fpk (ac_L F) RNG3 RNG4),
    forall (m9 : mem),
    forall (nb : list (N * (aptrA * Z))),
    forall (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31),
    forall (ED5 : d4 = sd_alloc_n (sd_blocks dC (nb ++ d_blocks dC)) (d_alloc_n d4)),
    forall (AN5 : d_alloc_n dC <= d_alloc_n d4 <= d_alloc_n dC + inflate_push_siteA_r2.ZIF_TICKS_A_r2),
    let d9 : DS := A_refileIS.refile_iA (A_refileIPS.hput_syncA d4 (is_head ist) hd4) slot (zr_strm zr) ist4 hnv in
    forall (PRZ9 : presFA AI F (winVA F) mZ m9),
    forall (CNS : -4 <= zr_consumed zr <= zlength inb),
    forall (OLN : zlength (zr_output zr) <= ((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385),
    forall (IB19 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB29 : ac_cfg F + zlength (d_cfg d9) <= ac_pay F),
    forall (IB39 : ac_pay F + zlength (d_prog d9) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (DH9 : d_h (A_refileIPS.hput_syncA d4 (is_head ist) hd4) = d_h dC),
    forall (NTH9i : nth (N.to_nat slot) (d_h d9) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist4); h_n := hnv |}),
    forall (Asb9 ksb9 : Z),
    forall (Epi9 : pv = Asb9 + 16),
    forall (Hni9 : 16 + 112 <= ksb9),
    forall (CLs : forall A k : Z, ac_sp F <= A -> A + k <= ac_sp F + 536 -> forall a : Z, A <= a < A + k -> aclientA AI F (winVA F) a),
    forall (S1609 : rw_cells psegs m9 (ac_sp F + 160) [C8 (wz ((Z.shiftr (pv + 32) 3) + SHB)); C8 (wz ((Z.shiftr (pv + 8) 3) + SHB))]),
    forall (S2329 : rw_cells psegs m9 (ac_sp F + 232) [C8 (wz (pv + 32))]),
    forall (SCB2' : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (CTXK : forall RNGx : ExecF.footprint, ExecF.rng RNGx (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F) -> ExecF.rng RNGx AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> AU_A20_walk2.au20_ctx2 RNGx (ac_sp F) ASpFrame.A_SCO_BASE (B2 + 16)),
    forall (PC3 : d_pc d3 <= d_fe d3),
    forall (PCC : d_pc dC <= d_fe dC),
    forall (PC9 : d_pc d9 <= d_fe d9),
    forall (OB9 : d_out_bytes d9 + 239 < 2 ^ 63),
    forall (WBR : - 2 ^ 31 <= WB_OF hnv < 2 ^ 31),
    forall (EWB : hnv mod 256 - 64 = WB_OF hnv),
    forall (RNG10 : ExecF.footprint),
    forall (FPLE10 : AFpZone.fpk (ac_L F) RNG4 RNG10),
    forall (m10 : mem),
    let d10 : DS := (tt, note_siteA_r2.vnote_dA true (DslBytes.s "inf_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl) d9).2 in
    let c10 : vmc := U_vnote.vnote_vmc 1 c7 (DslBytes.s "inf_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl) (U_vnote.vnote_emitted c7 (zlength (DslBytes.s "inf_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl))) in
    forall (WM10 : wmono psegs m9 m10),
    forall (Z136 : rw_cells psegs mZ (ac_sp F + 136) [C8 (wz ((Z.shiftr pv 3) + SHB))]),
    forall (Z144 : rw_cells psegs mZ (ac_sp F + 136 + 8) [C8 (wz (pv + 24))]),
    forall (PRA10 : presFA AI F (winArmA F) m m10),
    forall (LA10 : list (aptrA * Z * Z)),
    forall (IB110 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB210 : ac_cfg F + zlength (d_cfg d10) <= ac_pay F),
    forall (IB310 : ac_pay F + zlength (d_prog d10) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (IN2B : In {| AU_A15_exit.TK.AB.ab_kind := ABase.ABHeap r2; AU_A15_exit.TK.AB.ab_addr := B2; AU_A15_exit.TK.AB.ab_size := 16400 |} (A_minvA.LBa F LA2 LBL2)),
    forall (HFK2 : B2 + 16400 <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= B2),
    forall (FKL1 : ABase.AIMG_HI <= ABase.al_fake (ac_L F)),
    forall (FKL2 : ABase.al_fake (ac_L F) + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) <= ATOP),
    forall (DVB2 : B2 + 16400 <= ac_fr F \/ ac_fr F + AFake_iface.fk_fsize cfk <= B2),
    forall (CAPB : 0 <= ((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385 <= 16384),
    forall (LOUT : Z.of_nat (length (to_bytes (zr_output zr))) = zlength (zr_output zr)),
    forall (LA010 : list (aptrA * Z * Z)),
    forall (t1' t2' t3' t4' : aptrA),
    forall (E1' E3' E4' : Z),
    forall (BT2x : B2 + 16400 <= ATOP),
    forall (BK2x : AddrAU.img_hi <= B2 /\ B2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B2 /\ B2 + 16400 <= ATOP),
    forall (ELA10 : LA10 = LA010 ++ [(t4', E4', 32784); (t3', E3', 32784); (t2', B2, 16400); (t1', E1', 8208)]),
    forall (OB10 : d_out_bytes d10 + 239 < 2 ^ 63),
    forall (RNG11 : ExecF.footprint),
    forall (FPLE11 : AFpZone.fpk (ac_L F) RNG10 RNG11),
    forall (m11 : mem),
    let d11 : DS := (tt, report_siteGP_r2.NS.vnote_dA true (report_line (DslBytes.s "inf_push") (zr_rc zr) (zr_output zr)) d10).2 in
    let c11 : vmc := U_vnote.vnote_vmc 1 c10 (report_line (DslBytes.s "inf_push") (zr_rc zr) (zr_output zr)) (U_vnote.vnote_emitted c10 (zlength (report_line (DslBytes.s "inf_push") (zr_rc zr) (zr_output zr)))) in
    forall (PR1011 : presFA AI F (winVA F) m10 m11),
    forall (WM11 : wmono psegs m10 m11),
    forall (PC10 : d_pc d10 <= d_fe d10),
    forall (PC11 : d_pc d11 <= d_fe d11),
    forall (OB11 : d_out_bytes d11 + 239 < 2 ^ 63),
    forall (DH11 : d_h d11 = d_h d9),
    forall (NTH11 : nth (N.to_nat slot) (d_h d11) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist4); h_n := hnv |}),
    forall (PWi11 : nth (N.to_nat slot) (pws c11) 0 = pv),
    forall (RTI : 0 <= zs_total_in (zr_strm zr) < 2 ^ 64),
    forall (RTO : 0 <= zs_total_out (zr_strm zr) < 2 ^ 64),
    forall (RAD : 0 <= zs_adler (zr_strm zr) < 2 ^ 64),
    forall (RDT : - 2 ^ 31 <= zs_data_type (zr_strm zr) < 2 ^ 31),
    forall (RNG12 : ExecF.footprint),
    forall (FPLE12 : AFpZone.fpk (ac_L F) RNG11 RNG12),
    forall (m12 : mem),
    let d12 : DS := note_siteA_r2.vnote_dA true (DslBytes.s "  tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ DslBytes.s " tout=" ++ udecZ (zs_total_out (zr_strm zr)) ++ DslBytes.s " adler=" ++ hex8 (zs_adler (zr_strm zr)) ++ DslBytes.s " dtype=" ++ sdecZ (zs_data_type (zr_strm zr)) ++ nl) d11 in
    let c12 : vmc := U_vnote.vnote_vmc 1 c11 (DslBytes.s "  tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ DslBytes.s " tout=" ++ udecZ (zs_total_out (zr_strm zr)) ++ DslBytes.s " adler=" ++ hex8 (zs_adler (zr_strm zr)) ++ DslBytes.s " dtype=" ++ sdecZ (zs_data_type (zr_strm zr)) ++ nl) (U_vnote.vnote_emitted c11 (zlength (DslBytes.s "  tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ DslBytes.s " tout=" ++ udecZ (zs_total_out (zr_strm zr)) ++ DslBytes.s " adler=" ++ hex8 (zs_adler (zr_strm zr)) ++ DslBytes.s " dtype=" ++ sdecZ (zs_data_type (zr_strm zr)) ++ nl))) in
    forall (PR1112 : presFA AI F (winVA F) m11 m12),
    forall (WM12 : wmono psegs m11 m12),
    forall (OB12 : d_out_bytes d12 + 239 < 2 ^ 63),
    forall (LA12 : list (aptrA * Z * Z)),
    forall (DH12 : d_h d12 = d_h d9),
    forall (NTH12 : nth (N.to_nat slot) (d_h d12) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist4); h_n := hnv |}),
    forall (PWi12 : nth (N.to_nat slot) (pws c12) 0 = pv),
    forall (As12 ns12 : Z),
    forall (EPV12 : pv = As12 + 16),
    forall (SBSZ12 : 16 + 112 <= ns12),
    forall (ma : Z),
    forall (PV0' : 0 < pv),
    forall (PV8' : pv mod 8 = 0),
    forall (MSGN : zs_msg (zr_strm zr) = MSG_NULL -> ma = 0),
    forall (MSGT : zs_msg (zr_strm zr) <> MSG_NULL -> 0 < ma /\ A_notemsgS.msg_strA m12 ma (ZApiMisc.zmsg (zs_msg (zr_strm zr)))),
    forall (RNG13 : ExecF.footprint),
    forall (FPLE13 : AFpZone.fpk (ac_L F) RNG12 RNG13),
    forall (m13 : mem),
    let d13 : DS := (tt, note_siteA_r2.vnote_dA true (A_notemsgS.nm_lineA (zr_strm zr)) d12).2 in
    let c13 : vmc := U_vnote.vnote_vmc 1 c12 (A_notemsgS.nm_lineA (zr_strm zr)) (U_vnote.vnote_emitted c12 (zlength (A_notemsgS.nm_lineA (zr_strm zr)))) in
    forall (PR1213 : presFA AI F (winVA F) m12 m13),
    forall (WM13 : wmono psegs m12 m13),
    forall (PC13 : d_pc d13 <= d_fe d13),
    forall (OB13 : d_out_bytes d13 + 4 * 239 < 2 ^ 63),
    forall (CAR913 : forall (A : Z) (cs : list cell), ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + 536 -> rw_cells psegs m9 A cs -> rw_cells psegs m13 A cs),
    forall (RNG14 : ExecF.footprint),
    forall (m14 : mem),
    forall (FPK14 : AFpZone.fpk (ac_L F) RNG13 RNG14),
    let d14 : DS := A20_rihS.vnotes_dA (A20_rihS.rih_linesA (d_t d13)) d13 in
    let c14 : vmc := A20_rihS.vnotes_vmcA (A20_rihS.rih_linesA (d_t d13)) c13 in
    forall (PR1314 : presFA AI F (winVA F) m13 m14),
    forall (KF14 : forall a : Z, ac_sp F <= a < 2 ^ 64 -> m14 (wa a) = m13 (wa a)),
    forall (FP14 : fpA F RNG14),
    forall (PSL14 : pslotsA F m14),
    forall (PSC14 : pscratchA F m14),
    forall (MF014 : ArmKit25A.mf 11 d d14),
    forall (PC14 : d_pc d14 <= d_fe d14),
    forall (PROG14 : 0 < zlength (d_prog d14)),
    forall (NTH14 : nthN slot (d_h d14) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist4); h_n := hnv |}),
    forall (PWS14 : nthN slot (pws c14) 0 = pv),
    forall (LA013 : list (aptrA * Z * Z)),
    forall (v1' v2' v3' v4' : aptrA),
    forall (G1 G3 G4 : Z),
    forall (BT2y : B2 + 16400 <= ATOP),
    forall (BK2y : AddrAU.img_hi <= B2 /\ B2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B2 /\ B2 + 16400 <= ATOP),
    forall (ELA13 : LA12 = LA013 ++ [(v4', G4, 32784); (v3', G3, 32784); (v2', B2, 16400); (v1', G1, 8208)]),
    forall (LA014 : list (aptrA * Z * Z)),
    forall (w1' w2' w3' w4' : aptrA),
    forall (K1 K3 K4 : Z),
    forall (ELA14 : LA12 = LA014 ++ [(w4', K4, 32784); (w3', K3, 32784); (w2', B2, 16400); (w1', K1, 8208)]),
    forall (d15 : DS),
    forall (st15 : PStateA),
    forall (RNG15 : ExecF.footprint),
    forall (FPLE15 : AFpZone.fpk (ac_L F) RNG14 RNG15),
    forall (ra15 tk0 tk1 tk2 ak0 ak1 ak2 ak3 ak4 ak5 ak6 ak7 tk3 tk4 tk5 tk6 : word),
    forall (FR15 : bvmap 5 word),
    forall (fc15 : bv 32),
    forall (m15 : mem),
    forall (c15 : vmc),
    forall (FRM15 : frm0 fc15),
    forall (MC15 : MemInvAc LIBA HPA AI glob_shzA F RNG15 d15 st15 m15 c15),
    forall (PR1415 : presFA AI F (winVA F) m14 m15),
    forall (DI15 : dinv d15),
    forall (MF1415 : A_ksiteS.mfA 0 d14 d15),
    forall (CURW : exists ni ai no ao : word, LibRepA.zs_curwA m15 pv ni ai no ao),
    forall (SHC : forall k : Z, 0 <= k < 5 -> u8ro psegs m15 ((Z.shiftr (pv + 8 * k) 3) + SHB) [Z_to_bv 8 0]),
    forall (RPV15 : ExecF.rng RNG15 pv 112),
    forall (RSH15 : ExecF.rng RNG15 ((Z.shiftr pv 3) + SHB) 14),
    forall (CLR : forall m'' : mem, munch [(pv, pv + 12); (pv + 24, pv + 36)] m15 m'' -> wmono psegs m15 m'' -> mem_inv psegs m'' -> LibRepA.zs_curwA m'' pv (wz 0) (wz 0) (wz 0) (wz 0) -> MemInvAc LIBA HPA AI glob_shzA F RNG15 d15 st15 m'' c15 /\ presFA AI F (winVA F) m14 m''),
    ExecF.evtF psegs RNG15 (fun ms' : machine_state => ImplA.implMDA RNG15 (accountD (Z.of_N 20) (if (zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END) then DSL_OK else DSL_LIBERR) d15) st15 (fun (r : unit * DS) (s' : PStateA) (RNG' : ExecF.footprint) (ms'0 : machine_state) => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIBA HPA AI glob_shzA F 20 d m (wz (ac_gp F)) (wz RATP_A) s0 r s' RNG' ms'0) ms') (MS (mkR ra15 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) tk0 tk1 tk2 s0 (wz (ac_sp F)) ak0 ak1 ak2 ak3 ak4 ak5 ak6 ak7 (wz pv) (wz (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385)) (wz ((Z.shiftr (pv + 24) 3) + SHB)) (wz (zlength (zr_output zr))) (wz (zr_rc zr)) (wz (shadow_of (ac_fr F))) (wz 1) (wz (pv + 8)) (wz (V_A F)) (wz (V_A F + 576)) tk3 tk4 tk5 tk6) FR15 (wz AU_A20_walk2.AU20_RET_KP) fc15 None m15 (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 m AOK ES1 S1T PRG NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ VIM VAB AOKs LA IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ist d2 RNG2 m2 c2 pv HSK PVP SLT HNR NTH2 PWS2 TOP w2 HW2 FPK2 LA2 LBL2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 BK12 BT12 BK22 BT22 BK12' BK22' m3 WM3 H360 inb d3 RNG3 m4 c3 EH3 EA3 ILEN PR23 WM4 FPK23 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 c7 dC PR67 WM7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf WM47 DVB LA7 IB17 IB27 IB37 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi Asb ksb LA07 r17 r27 r37 r47 B27 B37 B47 Epi Hni PVP7 PV87 PVT7 BKs B1s BTs AR IL FLR kf KF mZ WMz m8 MU8Z WM78 WM8Z PR78 BT17 BK17 ELA7 DSI FLB RMC OPR ILZ ist4 zr hd4 d4 RNG4 FPK4 m9 nb RCR ED5 AN5 d9 PRZ9 CNS OLN IB19 IB29 IB39 DH9 NTH9i Asb9 ksb9 Epi9 Hni9 CLs S1609 S2329 SCB2' CTXK PC3 PCC PC9 OB9 WBR EWB RNG10 FPLE10 m10 d10 c10 WM10 Z136 Z144 PRA10 LA10 IB110 IB210 IB310 IN2B HFK2 FKL1 FKL2 DVB2 CAPB LOUT LA010 t1' t2' t3' t4' E1' E3' E4' BT2x BK2x ELA10 OB10 RNG11 FPLE11 m11 d11 c11 PR1011 WM11 PC10 PC11 OB11 DH11 NTH11 PWi11 RTI RTO RAD RDT RNG12 FPLE12 m12 d12 c12 PR1112 WM12 OB12 LA12 DH12 NTH12 PWi12 As12 ns12 EPV12 SBSZ12 ma PV0' PV8' MSGN MSGT RNG13 FPLE13 m13 d13 c13 PR1213 WM13 PC13 OB13 CAR913 RNG14 m14 FPK14 d14 c14 PR1314 KF14 FP14 PSL14 PSC14 MF014 PC14 PROG14 NTH14 PWS14 LA013 v1' v2' v3' v4' G1 G3 G4 BT2y BK2y ELA13 LA014 w1' w2' w3' w4' K1 K3 K4 ELA14 d15 st15 RNG15 FPLE15 ra15 tk0 tk1 tk2 ak0 ak1 ak2 ak3 ak4 ak5 ak6 ak7 tk3 tk4 tk5 tk6 FR15 fc15 m15 c15 FRM15 MC15 PR1415 DI15 MF1415 CURW SHC RPV15 RSH15 CLR.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
        rewrite (push_res_eq20 (zr_rc zr)).
        (* ---- back from keep (+0x1868): the invariant, the cursors, the parked words at m15 ---- *)
        destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG15 d15 st15 m15 c15)
                    MC15) as (LA15 & LBL15 & errv15 & MO15).
        pose proof MO15 as (_ & _ & _ & _ & _ & HP15 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI15 & _).
        assert (FP15 : fpA F RNG15)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG14 RNG15 _ _ _ _ AOKs HP15 FPLE15 FP14).
        pose proof FP15 as (FSTK15 & _ & FIMG15 & _).
        destruct CURW as (ni' & ai' & no' & ao' & CNI' & CAI' & CNO' & CAO').
        assert (C0x : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m15 pv
                        [C8 ni'; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 ai']).
        { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m15 pv [C8 ni']
                          [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 ai'])).
          split; [rewrite Z.add_0_r in CNI'; exact CNI'| exact CAI']. }
        assert (C24x : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m15 (pv + 24)
                         [C8 no'; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 ao']).
        { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m15 (pv + 24) [C8 no']
                          [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 ao'])).
          split; [exact CNO'|]. replace (pv + 24 + Z.of_nat (cells_size [C8 no'])) with (pv + 32) by (cbn; ring). exact CAO'. }
        assert (CAR915 : forall A cs, ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + 536 ->
                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m9 A cs ->
                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m15 A cs).
        { intros A cs H1 H2 R.
          assert (CL : forall a, A <= a < A + Z.of_nat (cells_size cs) -> aclientA AI F (winVA F) a)
            by (intros a Ha; exact (CLs A _ H1 H2 a Ha)).
          apply (AU_A21_libF.rw_cells_presFA AI F _ m14 m15 _ _ PR1415 CL).
          apply (AU_A20_rih.keep_cells20A m13 m14 (ac_sp F) A cs ltac:(clear - ALO LOS AR; lia) H1 KF14).
          exact (CAR913 A cs H1 H2 R). }
        assert (S1369 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m9 (ac_sp F + 136)
                          [C8 (wz (Z.shiftr pv 3 + SHB)); C8 (wz (pv + 24))]).
        { eapply (AU_A21_libF.rw_cells_presFA AI F _ mZ m9 _ _ PRZ9); [| exact (words2_20 _ _ _ _ Z136 Z144)].
          intros a Ha; cbn [cells_size csize Nat.add] in Ha; apply (CLs (ac_sp F + 136) 16); clear - Ha; lia. }
        assert (CL360 : forall a, ac_sp F + 360 <= a < ac_sp F + 360 + Z.of_nat (cells_size [C8 (wz (Z.of_N 20))]) ->
                        aclientA AI F (winVA F) a)
          by (intros a Ha; cbn [cells_size csize Nat.add] in Ha; apply (CLs (ac_sp F + 360) 8); clear - Ha; lia).
        assert (S3607 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m7 (ac_sp F + 360) [C8 (wz (Z.of_N 20))]).
        { apply (AU_A21_libF.rw_cells_presFA AI F _ m6 m7 _ _ PR67 CL360).
          apply (AU_A21_libF.rw_cells_presFA AI F _ m5 m6 _ _ PR56 CL360).
          apply (AU_A21_libF.rw_cells_presFA AI F _ m4 m5 _ _ PR45 CL360).
          exact (AU_A21_libF.rw_cells_presFA AI F _ m3 m4 _ _ PR23 CL360 H360). }
        assert (S360Z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mZ (ac_sp F + 360) [C8 (wz (Z.of_N 20))]).
        { eapply rw_cells_transport; [exact (AU_A21_libF.rw_cells_presFA AI F _ m7 m8 _ _ PR78 CL360 S3607)| exact MU8Z| exact WM8Z|].
          cbn [cells_size csize Nat.add disjoint_from]. clear - ES1. split; [lia| split; [lia| exact I]]. }
        pose proof (AU_A21_libF.rw_cells_presFA AI F _ mZ m9 _ _ PRZ9 CL360 S360Z) as S3609.
        assert (S13615 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m15 (ac_sp F + 136)
                           [C8 (wz (Z.shiftr pv 3 + SHB)); C8 (wz (pv + 24))])
          by (apply CAR915; [clear - ES1; lia| cbn [cells_size csize Nat.add]; clear - ES1; lia| exact S1369]).
        assert (S16015 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m15 (ac_sp F + 160)
                           [C8 (wz (Z.shiftr (pv + 32) 3 + SHB)); C8 (wz (Z.shiftr (pv + 8) 3 + SHB))])
          by (apply CAR915; [clear - ES1; lia| cbn [cells_size csize Nat.add]; clear - ES1; lia| exact S1609]).
        assert (S23215 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m15 (ac_sp F + 232) [C8 (wz (pv + 32))])
          by (apply CAR915; [clear - ES1; lia| cbn [cells_size csize Nat.add]; clear - ES1; lia| exact S2329]).
        assert (S36015 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m15 (ac_sp F + 360) [C8 (wz (Z.of_N 20))])
          by (apply CAR915; [clear - ES1; lia| cbn [cells_size csize Nat.add]; clear - ES1; lia| exact S3609]).
        pose proof (AU_A21_libF.pslotsA_presFA AI F (winVA F) m14 m15 ES1 TOP NWs PR1415 PSL14) as PSL15.
        pose proof (dlen_slotA F m15 PSL15) as S36815. rewrite ES1 in S36815.
        assert (S36815' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m15 (ac_sp F + 360 + 8) [C8 (wz (ac_fr F + 160))])
          by (eapply AU_A02_proof.rw_cells_eqaddrA; [exact S36815| ring]).
        pose proof (words2_20 _ _ _ _ S36015 S36815') as S360x.
        assert (K5 : forall k, ((0 <=? k) && (k <? 5))%bool = true -> 0 <= k < 5)
          by (intros k Hk; apply andb_prop in Hk as [Hk1 Hk2]; apply Z.leb_le in Hk1; apply Z.ltb_lt in Hk2; clear - Hk1 Hk2; lia).
        (* ==== target_run+0x1868: the four cursors cleared ; s4 := rc status ; s5 := slot 368 ; s6 := op ; j the clamp ==== *)
        eapply (AU_A20_walk2.au20_xc FR15 fc15 (ac_sp F) (V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE (B2 + 16)
                  _ RNG15 m15 pv (zr_rc zr) (ac_fr F + 160) (Z.of_N 20) ni' ai' no' ao');
          [ exact (CTXK RNG15 FSTK15 FIMG15) | exact PVP7 | clear - Epi Hni BTs AR; lia | exact PV87
          | left; clear - Epi Hni BTs ALO LOS AR; unfold ARM_STACK_A in *; lia
          | clear - Epi Hni BKs; sep20
          | left; clear - Epi Hni BTs ALO LOS AR; unfold ARM_STACK_A in *; sep20
          | exact RCR | exact MI15 | exact S13615 | exact S16015 | exact S23215 | exact S360x | exact C0x | exact C24x
          | pose proof (SHC 0 (K5 0 eq_refl)) as X0; rewrite Z.mul_0_r, Z.add_0_r in X0; exact X0
          | exact (SHC 1 (K5 1 eq_refl)) | exact (SHC 3 (K5 3 eq_refl)) | exact (SHC 4 (K5 4 eq_refl))
          | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RPV15| apply Z.le_refl| clear - ES1; lia]
          | exact RSH15 | ].
        intros m16 MU16 WM16 MI16 CZ0 CZ24 zy10 zy11 zy12.
        (* ---- the clears closed (KCUR's continuation); the frame facts at m16 ---- *)
        assert (CW16 : LibRepA.zs_curwA m16 pv (wz 0) (wz 0) (wz 0) (wz 0)).
        { destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m16 pv [C8 (wz 0)]
                             [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz 0)]) CZ0) as [Z0a Z0b].
          destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m16 (pv + 24) [C8 (wz 0)]
                             [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz 0)]) CZ24) as [Z24a Z24b].
          unfold LibRepA.zs_curwA. cbn [cells_size csize Z.of_nat] in Z0b, Z24b.
          split; [rewrite Z.add_0_r; exact Z0a|]. split; [exact Z0b|]. split; [exact Z24a|].
          replace (pv + 32) with (pv + 24 + 8) by ring. exact Z24b. }
        destruct (CLR m16 MU16 WM16 MI16 CW16) as (MC16 & PR1416).
        pose proof (AU_A21_libF.pslotsA_presFA AI F (winVA F) m14 m16 ES1 TOP NWs PR1416 PSL14) as PSL16.
        pose proof (AU_A21_libF.pscratchA_presFA AI F (winVA F) m14 m16 AOK ES1 TOP NWs NWf PR1416 PSC14) as PSC16.
        assert (PRA16 : presFA AI F (winArmA F) m m16).
        { pose proof (fun m' m'' P => ASpPres.presFA_weaken AI F _ _ m' m'' P (AU_A21_libF.winVA_arm F)) as WK.
          eapply ASpPres.presFA_trans; [| exact (WK _ _ PR1416)].
          eapply ASpPres.presFA_trans; [| exact (WK _ _ PR1314)].
          eapply ASpPres.presFA_trans; [| exact (WK _ _ PR1213)].
          eapply ASpPres.presFA_trans; [| exact (WK _ _ PR1112)].
          eapply ASpPres.presFA_trans; [exact PRA10| exact (WK _ _ PR1011)]. }
        assert (AF16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d15).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans;
              [exact MF014| exact (AU_A16_proof.mf_of_mfA _ _ _ MF1415)| lia| lia].
          - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX.
            lia. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2_proof.vmc_wf_ofA LIBA HPA AI glob_shzA
                      F RNG15 d15 st15 m16 c15 AOKs MC16) as VWF16.
        destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG15 d15 st15 m16 c15)
                    MC16) as (LA16 & LBL16 & errv16 & MO16).
        pose proof MO16 as (V16 & _).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK2
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK23
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK4
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPLE10
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPLE11
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPLE12
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPLE13
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK14 FPLE15))))))))
          as FPK15.
        assert (RCB : 0 <= (if ((zr_rc zr =? 0) || (zr_rc zr =? 1))%bool then 0 else 1) <= 1)
          by (destruct ((zr_rc zr =? 0) || (zr_rc zr =? 1))%bool; lia).
        (* ==== target_run+0x35e4: the clamp, the fold, the counters, the join (sites/au acct_tailK_r2, AU_A15_exit) ==== *)
        unfold AU_A20_walk1.AU20_TAIL.
        change (addr! (AddrAU.f_target_run + 0x35e4)) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP.
        erewrite regs_spA by exact ES1.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_clamp _ F RNG15 c15 FR15 fc15 VWF16 m16
                  (Z.of_N 20) (if ((zr_rc zr =? 0) || (zr_rc zr =? 1))%bool then 0 else 1));
          [ change (Z.of_N 20) with 20; lia | clear - RCB; lia
          | exact (conj AOK (conj ES1 (conj S1T (conj FP15 PSL16)))) | exact V16 | exact MI16 | ].
        replace (Z.min (if ((zr_rc zr =? 0) || (zr_rc zr =? 1))%bool then 0 else 1) 2)
          with (if ((zr_rc zr =? 0) || (zr_rc zr =? 1))%bool then 0 else 1)
          by (destruct ((zr_rc zr =? 0) || (zr_rc zr =? 1))%bool; reflexivity).
        exact (AU_A15_exit.exit_hnA LIBA HPA AI glob_shzA LR_FRAMEc LR_VM LAWS 20%N F RNG RNG15 d d15 st15 m m16 c15
                 (if ((zr_rc zr =? 0) || (zr_rc zr =? 1))%bool then 0 else 1)
                 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR15 fc15 AOK ES1 TOP FRM15 ltac:(clear - RCB; lia) NOK NLE NSK FPK15 MC16
                 PSL16 PSC16 PRA16 DI15 AF16).
  Qed.

  (**               (Qed cut of push_A_r2,          's mkcutAU2): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma p20cutC :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (s0 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (ES1 : ac_s1 F = ac_sp F),
    forall (S1T : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (c : vmc),
    forall (PRG : 0 < zlength (d_prog d)),
    forall (ARS : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (LOS : ac_lo F + 131072 <= ac_sp F),
    forall (SPAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (STOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (cfk : Z),
    forall (INFK : In {| AU_A15_exit.TK.AB.ab_kind := ABase.ABFake cfk; AU_A15_exit.TK.AB.ab_addr := ac_fr F; AU_A15_exit.TK.AB.ab_size := AFake_iface.fk_fsize cfk |} (ac_fk F)),
    forall (VSZ : A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize cfk),
    forall (VIM : AddrAU.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (AOKs : actx_siteA F),
    forall (LA : list (aptrA * Z * Z)),
    forall (V : VAT psegs m (V_A F) c),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (SCB1 : ASpFrame.A_SCI_BASE + 1192 = AddrAU.d_sc_in),
    forall (SCB2 : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (SCB3 : ASpFrame.A_SCD_BASE + 1240 = AddrAU.d_sc_dict),
    forall (SCB4 : ASpFrame.A_SCW_BASE + 1264 = AddrAU.d_sc_win),
    forall (T1 : zt_in_ok (d_t d) = true),
    forall (T2 : zt_out_ok (d_t d) = true),
    forall (T3 : zt_dict_ok (d_t d) = true),
    forall (T4 : zt_win_ok (d_t d) = true),
    forall (LA0 : list (aptrA * Z * Z)),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (ELA : LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (C4 : rw_cells psegs m AddrAU.d_sc_win [C8 (wz (A4 + 16))]),
    forall (BK1 : AddrAU.img_hi <= A1 /\ A1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A1 /\ A1 + 8208 <= ATOP),
    forall (BT1 : A1 + 8208 <= ATOP),
    forall (BK2 : AddrAU.img_hi <= A2 /\ A2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A2 /\ A2 + 16400 <= ATOP),
    forall (BT2 : A2 + 16400 <= ATOP),
    forall (BK1' : AddrAU.img_hi <= A1),
    forall (BK2' : AddrAU.img_hi <= A2),
    forall (m1 : mem),
    forall (WM1 : wmono psegs m m1),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    forall (d2 : DS),
    forall (RNG2 : ExecF.footprint),
    forall (m2 : mem),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (HSK : ac_sp F + 504 <> 0 -> m2 (wa (shadow_of (ac_sp F + 504))) = m1 (wa (shadow_of (ac_sp F + 504))) /\ (wview psegs m1 (wa (shadow_of (ac_sp F + 504))) <> None -> wview psegs m2 (wa (shadow_of (ac_sp F + 504))) <> None)),
    forall (PVP : 0 < pv < 2 ^ 64),
    forall (SLT : (slot < 16)%N),
    forall (HNR : 0 <= hnv < 2 ^ 64),
    forall (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWS2 : nthN slot (pws c2) 0 = pv),
    forall (TOP : ac_s1 F + 536 <= 2 ^ 47),
    forall (w2 : word),
    forall (HW2 : w2 = wz hnv),
    forall (FPK2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (LA2 LBL2 : list (aptrA * Z * Z)),
    forall (IB12 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F),
    forall (IB32 : ac_pay F + zlength (d_prog d2) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (T12 : zt_in_ok (d_t d2) = true),
    forall (T22 : zt_out_ok (d_t d2) = true),
    forall (T32 : zt_dict_ok (d_t d2) = true),
    forall (T42 : zt_win_ok (d_t d2) = true),
    forall (LA02 : list (aptrA * Z * Z)),
    forall (r1 r2 r3 r4 : aptrA),
    forall (B1 B2 B3 B4 : Z),
    forall (ELA2 : LA2 = LA02 ++ [(r4, B4, 32784); (r3, B3, 32784); (r2, B2, 16400); (r1, B1, 8208)]),
    forall (BK12 : AddrAU.img_hi <= B1 /\ B1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B1 /\ B1 + 8208 <= ATOP),
    forall (BT12 : B1 + 8208 <= ATOP),
    forall (BK22 : AddrAU.img_hi <= B2 /\ B2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B2 /\ B2 + 16400 <= ATOP),
    forall (BT22 : B2 + 16400 <= ATOP),
    forall (BK12' : AddrAU.img_hi <= B1),
    forall (BK22' : AddrAU.img_hi <= B2),
    forall (m3 : mem),
    forall (WM3 : wmono psegs m2 m3),
    forall (H360 : rw_cells psegs m3 (ac_sp F + 360) [C8 (wz (Z.of_N 20))]),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (RNG3 : ExecF.footprint),
    forall (m4 : mem),
    forall (c3 : vmc),
    forall (EH3 : mv_h c3 = mv_h c2),
    forall (EA3 : mv_arena c3 = mv_arena c2),
    forall (ILEN : zlength inb <= Z.of_N (stage_siteAo_r2.scr_capA 0)),
    forall (PR23 : presFA AI F (winVA F) m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (FPK23 : AFpZone.fpk (ac_L F) RNG2 RNG3),
    forall (KP3 : d_prog d3 = d_prog d2),
    forall (PRG3 : 0 < zlength (d_prog d3)),
    forall (m5 : mem),
    forall (PR45 : presFA AI F (winVA F) m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (PRG5 : 0 < zlength (d_prog (A_hsiteS.u8DA d3).2)),
    forall (m6 : mem),
    forall (PR56 : presFA AI F (winVA F) m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (PRG6 : 0 < zlength (d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2)),
    forall (m7 : mem),
    let c7 : vmc := set_pc (set_pc (set_pc c3 (U_u8.u8_pc c3)) (U_u8.u8_pc (set_pc c3 (U_u8.u8_pc c3)))) (U_u8.u8_pc (set_pc (set_pc c3 (U_u8.u8_pc c3)) (U_u8.u8_pc (set_pc c3 (U_u8.u8_pc c3))))) in
    let dC : DS := (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 in
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    forall (WM7 : wmono psegs m6 m7),
    forall (KHA : d_h (A_hsiteS.u8DA d3).2 = d_h d3),
    forall (KTA : d_t (A_hsiteS.u8DA d3).2 = d_t d3),
    forall (KNA : d_alloc_n (A_hsiteS.u8DA d3).2 = d_alloc_n d3),
    forall (KPA : d_prog (A_hsiteS.u8DA d3).2 = d_prog d3),
    forall (KBA : d_blocks (A_hsiteS.u8DA d3).2 = d_blocks d3),
    forall (KHB : d_h (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_h (A_hsiteS.u8DA d3).2),
    forall (KTB : d_t (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_t (A_hsiteS.u8DA d3).2),
    forall (KNB : d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_alloc_n (A_hsiteS.u8DA d3).2),
    forall (KPB : d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_prog (A_hsiteS.u8DA d3).2),
    forall (KBB : d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_blocks (A_hsiteS.u8DA d3).2),
    forall (KHC : d_h dC = d_h (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KTC : d_t dC = d_t (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KNC : d_alloc_n dC = d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KPC : d_prog dC = d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KBC : d_blocks dC = d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (LOR : 0 <= (A_hsiteS.u8DA d3).1 < 256),
    forall (HIR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1 < 256),
    forall (BBR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 < 256),
    forall (VT : V_A F + A_V_SIZE <= ATOP),
    forall (NWs : forall a : Z, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a),
    forall (NWf : forall a : Z, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a),
    forall (WM47 : wmono psegs m4 m7),
    forall (DVB : B1 + 8208 <= ac_fr F \/ ac_fr F + AFake_iface.fk_fsize cfk <= B1),
    forall (LA7 : list (aptrA * Z * Z)),
    forall (IB17 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB27 : ac_cfg F + zlength (d_cfg dC) <= ac_pay F),
    forall (IB37 : ac_pay F + zlength (d_prog dC) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (LEN47 : (4 <= length LA7)%nat),
    forall (HL167 : length (d_h dC) = 16%nat),
    forall (PL167 : length (pws c7) = 16%nat),
    forall (KH3 : d_h d3 = d_h d2),
    forall (KT3 : d_t d3 = d_t d2),
    forall (KB3 : d_blocks d3 = d_blocks d2),
    forall (KN3 : d_alloc_n d3 = d_alloc_n d2),
    forall (NTHC : nthN slot (d_h dC) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWS3 : nthN slot (pws c3) 0 = pv),
    forall (PWS7 : nthN slot (pws c7) 0 = pv),
    forall (SLTi : (N.to_nat slot < 16)%nat),
    forall (NTHi : nth (N.to_nat slot) (d_h dC) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWi : nth (N.to_nat slot) (pws c7) 0 = pv),
    forall (Asb ksb : Z),
    forall (LA07 : list (aptrA * Z * Z)),
    forall (r17 r27 r37 r47 : aptrA),
    forall (B27 B37 B47 : Z),
    forall (Epi : pv = Asb + 16),
    forall (Hni : 16 + 112 <= ksb),
    forall (PVP7 : 0 < pv),
    forall (PV87 : pv mod 8 = 0),
    forall (PVT7 : pv + 2 ^ 8 <= 2 ^ 64),
    forall (BKs : AddrAU.img_hi <= Asb /\ Asb + ksb <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Asb /\ Asb + ksb <= ATOP),
    forall (B1s : 1 <= ksb),
    forall (BTs : Asb + ksb <= ATOP),
    forall (AR : (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN) <= ATOP <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX)),
    forall (IL : Z.of_nat (length inb) <= 8192),
    forall (FLR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 < 5),
    forall (kf : Z),
    forall (KF : kf = 0 \/ 1 <= kf <= 7 /\ (AU_A20_walk1.AU20_FLUSHES + 4 * ((A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5)) mod 8 + 3 < kf),
    forall (mZ : mem),
    forall (WMz : wmono psegs m7 mZ),
    forall (m8 : mem),
    forall (MU8Z : munch [(ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] m8 mZ),
    forall (WM78 : wmono psegs m7 m8),
    forall (WM8Z : wmono psegs m8 mZ),
    forall (PR78 : presFA AI F (winVA F) m7 m8),
    forall (BT17 : B1 + 8208 <= ATOP),
    forall (BK17 : AddrAU.img_hi <= B1 /\ B1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B1 /\ B1 + 8208 <= ATOP),
    forall (ELA7 : LA7 = LA07 ++ [(r47, B47, 32784); (r37, B37, 32784); (r27, B27, 16400); (r17, B1, 8208)]),
    forall (DSI : Asb + ksb <= B1 \/ B1 + 8208 <= Asb),
    forall (FLB : Z_NO_FLUSH <= match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end <= Z_TREES),
    forall (RMC : d_alloc_n dC + inflate_push_siteA_r2.ZIF_TICKS_A_r2 < 2 ^ 31),
    forall (OPR : 0 <= B2 + 16 < 2 ^ 64),
    forall (ILZ : zlength inb <= 8192),
    forall (ist4 : inflate_state),
    forall (zr : ZRet),
    forall (hd4 : gz_header),
    forall (d4 : DS),
    forall (RNG4 : ExecF.footprint),
    forall (FPK4 : AFpZone.fpk (ac_L F) RNG3 RNG4),
    forall (m9 : mem),
    forall (nb : list (N * (aptrA * Z))),
    forall (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31),
    forall (ED5 : d4 = sd_alloc_n (sd_blocks dC (nb ++ d_blocks dC)) (d_alloc_n d4)),
    forall (AN5 : d_alloc_n dC <= d_alloc_n d4 <= d_alloc_n dC + inflate_push_siteA_r2.ZIF_TICKS_A_r2),
    let d9 : DS := A_refileIS.refile_iA (A_refileIPS.hput_syncA d4 (is_head ist) hd4) slot (zr_strm zr) ist4 hnv in
    forall (PRZ9 : presFA AI F (winVA F) mZ m9),
    forall (CNS : -4 <= zr_consumed zr <= zlength inb),
    forall (OLN : zlength (zr_output zr) <= ((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385),
    forall (OBY : Forall (fun b : Z => 0 <= b < 256) (zr_output zr)),
    forall (IB19 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB29 : ac_cfg F + zlength (d_cfg d9) <= ac_pay F),
    forall (IB39 : ac_pay F + zlength (d_prog d9) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (DH9 : d_h (A_refileIPS.hput_syncA d4 (is_head ist) hd4) = d_h dC),
    forall (NTH9i : nth (N.to_nat slot) (d_h d9) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist4); h_n := hnv |}),
    forall (Asb9 ksb9 : Z),
    forall (Epi9 : pv = Asb9 + 16),
    forall (Hni9 : 16 + 112 <= ksb9),
    forall (CLs : forall A k : Z, ac_sp F <= A -> A + k <= ac_sp F + 536 -> forall a : Z, A <= a < A + k -> aclientA AI F (winVA F) a),
    forall (S1609 : rw_cells psegs m9 (ac_sp F + 160) [C8 (wz ((Z.shiftr (pv + 32) 3) + SHB)); C8 (wz ((Z.shiftr (pv + 8) 3) + SHB))]),
    forall (S2329 : rw_cells psegs m9 (ac_sp F + 232) [C8 (wz (pv + 32))]),
    forall (SCB2' : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (CTXK : forall RNGx : ExecF.footprint, ExecF.rng RNGx (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F) -> ExecF.rng RNGx AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> AU_A20_walk2.au20_ctx2 RNGx (ac_sp F) ASpFrame.A_SCO_BASE (B2 + 16)),
    forall (PC3 : d_pc d3 <= d_fe d3),
    forall (PCC : d_pc dC <= d_fe dC),
    forall (PC9 : d_pc d9 <= d_fe d9),
    forall (OB9 : d_out_bytes d9 + 239 < 2 ^ 63),
    forall (WBR : - 2 ^ 31 <= WB_OF hnv < 2 ^ 31),
    forall (EWB : hnv mod 256 - 64 = WB_OF hnv),
    forall (RNG10 : ExecF.footprint),
    forall (FPLE10 : AFpZone.fpk (ac_L F) RNG4 RNG10),
    forall (m10 : mem),
    let d10 : DS := (tt, note_siteA_r2.vnote_dA true (DslBytes.s "inf_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl) d9).2 in
    let c10 : vmc := U_vnote.vnote_vmc 1 c7 (DslBytes.s "inf_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl) (U_vnote.vnote_emitted c7 (zlength (DslBytes.s "inf_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl))) in
    forall (WM10 : wmono psegs m9 m10),
    forall (Z136 : rw_cells psegs mZ (ac_sp F + 136) [C8 (wz ((Z.shiftr pv 3) + SHB))]),
    forall (Z144 : rw_cells psegs mZ (ac_sp F + 136 + 8) [C8 (wz (pv + 24))]),
    forall (PRA10 : presFA AI F (winArmA F) m m10),
    forall (LA10 : list (aptrA * Z * Z)),
    forall (IB110 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB210 : ac_cfg F + zlength (d_cfg d10) <= ac_pay F),
    forall (IB310 : ac_pay F + zlength (d_prog d10) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (IN2B : In {| AU_A15_exit.TK.AB.ab_kind := ABase.ABHeap r2; AU_A15_exit.TK.AB.ab_addr := B2; AU_A15_exit.TK.AB.ab_size := 16400 |} (A_minvA.LBa F LA2 LBL2)),
    forall (HFK2 : B2 + 16400 <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= B2),
    forall (FKL1 : ABase.AIMG_HI <= ABase.al_fake (ac_L F)),
    forall (FKL2 : ABase.al_fake (ac_L F) + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) <= ATOP),
    forall (DVB2 : B2 + 16400 <= ac_fr F \/ ac_fr F + AFake_iface.fk_fsize cfk <= B2),
    forall (OWN : forall A k : Z, B2 <= A -> A + k <= B2 + 16400 -> forall x : Z, A <= x < A + k -> outside (note_siteA_r2.noteWA F (ac_sp F)) x),
    forall (CAPB : 0 <= ((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385 <= 16384),
    forall (LOUT : Z.of_nat (length (to_bytes (zr_output zr))) = zlength (zr_output zr)),
    forall (BYO10 : bytes_at psegs m10 (B2 + 16) (to_bytes (zr_output zr))),
    forall (SO10 : rw_cells psegs m10 AddrAU.d_sc_out [C8 (wz (B2 + 16))]),
    forall (LA010 : list (aptrA * Z * Z)),
    forall (t1' t2' t3' t4' : aptrA),
    forall (E1' E3' E4' : Z),
    forall (BT2x : B2 + 16400 <= ATOP),
    forall (BK2x : AddrAU.img_hi <= B2 /\ B2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B2 /\ B2 + 16400 <= ATOP),
    forall (ELA10 : LA10 = LA010 ++ [(t4', E4', 32784); (t3', E3', 32784); (t2', B2, 16400); (t1', E1', 8208)]),
    forall (OB10 : d_out_bytes d10 + 239 < 2 ^ 63),
    forall (RNG11 : ExecF.footprint),
    forall (FPLE11 : AFpZone.fpk (ac_L F) RNG10 RNG11),
    forall (m11 : mem),
    let d11 : DS := (tt, report_siteGP_r2.NS.vnote_dA true (report_line (DslBytes.s "inf_push") (zr_rc zr) (zr_output zr)) d10).2 in
    let c11 : vmc := U_vnote.vnote_vmc 1 c10 (report_line (DslBytes.s "inf_push") (zr_rc zr) (zr_output zr)) (U_vnote.vnote_emitted c10 (zlength (report_line (DslBytes.s "inf_push") (zr_rc zr) (zr_output zr)))) in
    forall (PR1011 : presFA AI F (winVA F) m10 m11),
    forall (MU11 : munch (report_siteGP_r2.NS.noteWA F (ac_sp F)) m10 m11),
    forall (WM11 : wmono psegs m10 m11),
    forall (PC10 : d_pc d10 <= d_fe d10),
    forall (PC11 : d_pc d11 <= d_fe d11),
    forall (OB11 : d_out_bytes d11 + 239 < 2 ^ 63),
    forall (DH11 : d_h d11 = d_h d9),
    forall (NTH11 : nth (N.to_nat slot) (d_h d11) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist4); h_n := hnv |}),
    forall (PWi11 : nth (N.to_nat slot) (pws c11) 0 = pv),
    forall (RTI : 0 <= zs_total_in (zr_strm zr) < 2 ^ 64),
    forall (RTO : 0 <= zs_total_out (zr_strm zr) < 2 ^ 64),
    forall (RAD : 0 <= zs_adler (zr_strm zr) < 2 ^ 64),
    forall (RDT : - 2 ^ 31 <= zs_data_type (zr_strm zr) < 2 ^ 31),
    forall (RNG12 : ExecF.footprint),
    forall (FPLE12 : AFpZone.fpk (ac_L F) RNG11 RNG12),
    forall (m12 : mem),
    let d12 : DS := note_siteA_r2.vnote_dA true (DslBytes.s "  tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ DslBytes.s " tout=" ++ udecZ (zs_total_out (zr_strm zr)) ++ DslBytes.s " adler=" ++ hex8 (zs_adler (zr_strm zr)) ++ DslBytes.s " dtype=" ++ sdecZ (zs_data_type (zr_strm zr)) ++ nl) d11 in
    let c12 : vmc := U_vnote.vnote_vmc 1 c11 (DslBytes.s "  tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ DslBytes.s " tout=" ++ udecZ (zs_total_out (zr_strm zr)) ++ DslBytes.s " adler=" ++ hex8 (zs_adler (zr_strm zr)) ++ DslBytes.s " dtype=" ++ sdecZ (zs_data_type (zr_strm zr)) ++ nl) (U_vnote.vnote_emitted c11 (zlength (DslBytes.s "  tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ DslBytes.s " tout=" ++ udecZ (zs_total_out (zr_strm zr)) ++ DslBytes.s " adler=" ++ hex8 (zs_adler (zr_strm zr)) ++ DslBytes.s " dtype=" ++ sdecZ (zs_data_type (zr_strm zr)) ++ nl))) in
    forall (PR1112 : presFA AI F (winVA F) m11 m12),
    forall (MU12 : munch (note_siteA_r2.noteWA F (ac_sp F)) m11 m12),
    forall (WM12 : wmono psegs m11 m12),
    forall (OB12 : d_out_bytes d12 + 239 < 2 ^ 63),
    forall (LA12 LBL12 : list (aptrA * Z * Z)),
    forall (errv12 : word),
    forall (DH12 : d_h d12 = d_h d9),
    forall (NTH12 : nth (N.to_nat slot) (d_h d12) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist4); h_n := hnv |}),
    forall (PWi12 : nth (N.to_nat slot) (pws c12) 0 = pv),
    forall (As12 ns12 : Z),
    forall (EPV12 : pv = As12 + 16),
    forall (SBSZ12 : 16 + 112 <= ns12),
    forall (ma : Z),
    forall (PV0' : 0 < pv),
    forall (PV8' : pv mod 8 = 0),
    forall (MSGN : zs_msg (zr_strm zr) = MSG_NULL -> ma = 0),
    forall (MSGT : zs_msg (zr_strm zr) <> MSG_NULL -> 0 < ma /\ A_notemsgS.msg_strA m12 ma (ZApiMisc.zmsg (zs_msg (zr_strm zr)))),
    forall (st13 : PStateA),
    forall (RNG13 : ExecF.footprint),
    forall (FPLE13 : AFpZone.fpk (ac_L F) RNG12 RNG13),
    forall (m13 : mem),
    let d13 : DS := (tt, note_siteA_r2.vnote_dA true (A_notemsgS.nm_lineA (zr_strm zr)) d12).2 in
    let c13 : vmc := U_vnote.vnote_vmc 1 c12 (A_notemsgS.nm_lineA (zr_strm zr)) (U_vnote.vnote_emitted c12 (zlength (A_notemsgS.nm_lineA (zr_strm zr)))) in
    forall (MO13 : A_minvA.MemInvAo LIBA HPA AI glob_shzA F RNG13 d13 st13 m13 c13 LA12 LBL12 errv12),
    forall (PR1213 : presFA AI F (winVA F) m12 m13),
    forall (MU13 : munch (note_siteA_r2.noteWA F (ac_sp F)) m12 m13),
    forall (WM13 : wmono psegs m12 m13),
    forall (HP13 : AMalloc_iface.AHEAP AI (ac_L F) RNG13 (psa_m st13) (map to_ablock (ac_lb F ++ LA12 ++ LBL12) ++ ac_fk F) m13),
    forall (FP13 : fpA F RNG13),
    forall (PSL13 : pslotsA F m13),
    forall (PSC13 : pscratchA F m13),
    forall (MF013 : ArmKit25A.mf 7 d d13),
    forall (PC13 : d_pc d13 <= d_fe d13),
    forall (OB13 : d_out_bytes d13 + 4 * 239 < 2 ^ 63),
    forall (CAR913 : forall (A : Z) (cs : list cell), ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + 536 -> rw_cells psegs m9 A cs -> rw_cells psegs m13 A cs),
    forall (st14 : PStateA),
    forall (RNG14 : ExecF.footprint),
    forall (m14 : mem),
    forall (FR14 : bvmap 5 word),
    forall (fc14 : bv 32),
    forall (ra14 xa5 xa6 xa7 xa10 xa11 xa12 xa13 xa14 xa15 xa16 xa17 xa28 xa29 xa30 xa31 : word),
    forall (FPK14 : AFpZone.fpk (ac_L F) RNG13 RNG14),
    forall (FRM14 : frm0 fc14),
    forall (MO14 : A_minvA.MemInvAo LIBA HPA AI glob_shzA F RNG14 (A20_rihS.vnotes_dA (A20_rihS.rih_linesA (d_t d13)) d13) st14 m14 (A20_rihS.vnotes_vmcA (A20_rihS.rih_linesA (d_t d13)) c13) LA12 LBL12 errv12),
    forall (PR1314 : presFA AI F (winVA F) m13 m14),
    forall (KF14 : forall a : Z, ac_sp F <= a < 2 ^ 64 -> m14 (wa a) = m13 (wa a)),
    forall (KB14 : forall (b : aptrA * Z * Z) (A : Z) (bs : list byte), In b (ac_lb F ++ LA12 ++ LBL12) -> ab3_addr b <= A -> A + Z.of_nat (length bs) <= ab3_addr b + ab3_size b -> bytes_at psegs m13 A bs -> bytes_at psegs m14 A bs),
    forall (MF1314 : ArmKit25A.mf 4 d13 (A20_rihS.vnotes_dA (A20_rihS.rih_linesA (d_t d13)) d13)),
    forall (DI14 : dinv (A20_rihS.vnotes_dA (A20_rihS.rih_linesA (d_t d13)) d13)),
    ImplA.implMDA RNG14 ((ZArmsD.keepD (amallocD RESV) afreeD K_RAW (zr_output zr);;; ret (if (zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END) then DSL_OK else DSL_LIBERR)) (A20_rihS.vnotes_dA (A20_rihS.rih_linesA (d_t d13)) d13)) st14 (fun (r : Z * DS) (s' : PStateA) (RNG' : ExecF.footprint) (ms' : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 20) r.1 r.2) s' (fun (r0 : unit * DS) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'0 : machine_state) => AFpZone.fpk (ac_L F) RNG RNG'0 /\ arm_postA LIBA HPA AI glob_shzA F 20 d m (wz (ac_gp F)) (wz RATP_A) s0 r0 s'0 RNG'0 ms'0) ms') (MS (mkR ra14 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) xa5 xa6 xa7 s0 (wz (ac_sp F)) xa10 xa11 xa12 xa13 xa14 xa15 xa16 xa17 (wz pv) (wz (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385)) (wz ((Z.shiftr (pv + 24) 3) + SHB)) (wz (zlength (zr_output zr))) (wz (zr_rc zr)) (wz (shadow_of (ac_fr F))) (wz 1) (wz (pv + 8)) (wz (V_A F)) (wz (V_A F + 576)) xa28 xa29 xa30 xa31) FR14 (wz AU_A20_walk2.AU20_KEEP) fc14 None m14 (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 m AOK ES1 S1T c PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ VIM VAB AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ist d2 RNG2 m2 c2 pv HSK PVP SLT HNR NTH2 PWS2 TOP w2 HW2 FPK2 LA2 LBL2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 BK12 BT12 BK22 BT22 BK12' BK22' m3 WM3 H360 inb d3 RNG3 m4 c3 EH3 EA3 ILEN PR23 WM4 FPK23 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 c7 dC PR67 WM7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf WM47 DVB LA7 IB17 IB27 IB37 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi Asb ksb LA07 r17 r27 r37 r47 B27 B37 B47 Epi Hni PVP7 PV87 PVT7 BKs B1s BTs AR IL FLR kf KF mZ WMz m8 MU8Z WM78 WM8Z PR78 BT17 BK17 ELA7 DSI FLB RMC OPR ILZ ist4 zr hd4 d4 RNG4 FPK4 m9 nb RCR ED5 AN5 d9 PRZ9 CNS OLN OBY IB19 IB29 IB39 DH9 NTH9i Asb9 ksb9 Epi9 Hni9 CLs S1609 S2329 SCB2' CTXK PC3 PCC PC9 OB9 WBR EWB RNG10 FPLE10 m10 d10 c10 WM10 Z136 Z144 PRA10 LA10 IB110 IB210 IB310 IN2B HFK2 FKL1 FKL2 DVB2 OWN CAPB LOUT BYO10 SO10 LA010 t1' t2' t3' t4' E1' E3' E4' BT2x BK2x ELA10 OB10 RNG11 FPLE11 m11 d11 c11 PR1011 MU11 WM11 PC10 PC11 OB11 DH11 NTH11 PWi11 RTI RTO RAD RDT RNG12 FPLE12 m12 d12 c12 PR1112 MU12 WM12 OB12 LA12 LBL12 errv12 DH12 NTH12 PWi12 As12 ns12 EPV12 SBSZ12 ma PV0' PV8' MSGN MSGT st13 RNG13 FPLE13 m13 d13 c13 MO13 PR1213 MU13 WM13 HP13 FP13 PSL13 PSC13 MF013 PC13 OB13 CAR913 st14 RNG14 m14 FR14 fc14 ra14 xa5 xa6 xa7 xa10 xa11 xa12 xa13 xa14 xa15 xa16 xa17 xa28 xa29 xa30 xa31 FPK14 FRM14 MO14 PR1314 KF14 KB14 MF1314 DI14.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
        (* ---- at keep's set-up (+0x1850): the invariant, the frame, the meter, the slot at m14 ---- *)
        set (d14 := A20_rihS.vnotes_dA (A20_rihS.rih_linesA (d_t d13)) d13) in *.
        set (c14 := A20_rihS.vnotes_vmcA (A20_rihS.rih_linesA (d_t d13)) c13) in *.
        pose proof MO14 as (_ & _ & _ & _ & SCR14 & HP14 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI14 & _).
        assert (FP14 : fpA F RNG14)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG13 RNG14 _ _ _ _ AOKs HP14 FPK14 FP13).
        pose proof FP14 as (FSTK14 & _ & FIMG14 & _).
        pose proof (AU_A21_libF.pslotsA_presFA AI F (winVA F) m13 m14 ES1 TOP NWs PR1314 PSL13) as PSL14.
        pose proof (AU_A21_libF.pscratchA_presFA AI F (winVA F) m13 m14 AOK ES1 TOP NWs NWf PR1314 PSC13) as PSC14.
        destruct (scio_slotA F m14 PSL14) as (SL42414 & _). rewrite ES1 in SL42414.
        assert (MF014 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 11 d d14).
        { replace 11 with (7 + 4) by reflexivity.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans; [exact MF013| exact MF1314| lia| lia]. }
        assert (PC14 : d_pc d14 <= d_fe d14) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF014).
        assert (PROG14 : 0 < zlength (d_prog d14))
          by (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_prog _ _ _ MF014); exact PRG).
        assert (NTH14 : nthN slot (d_h d14) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist4); h_n := hnv |}).
        { rewrite nthN_nth. unfold d14. rewrite AU_A20_rih.vnotes_dA_dh20A. subst d13. cbn [snd].
          match goal with |- context [d_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true ?l d12)] =>
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.vnote_d_same true l d12) as (_ & E3 & _) end.
          rewrite E3. exact NTH12. }
        assert (PWS14 : nthN slot (pws c14) 0 = pv).
        { rewrite nthN_nth. unfold pws, c14. rewrite AU_A20_rih.vnotes_vmcA_h20A. exact PWi12. }
        (* ---- sc_out's block: its bytes and cell carried m10 -> m13 (the notes' windows), then its LA12 entry ---- *)
        assert (KBY : forall (mA mB : mem), munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA F (ac_sp F)) mA mB ->
                      bytes_at psegs mA (B2 + 16) (to_bytes (zr_output zr)) -> bytes_at psegs mB (B2 + 16) (to_bytes (zr_output zr))).
        { intros mA mB MUab BY. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact BY| exact MUab|].
          intros i Hi. apply (OWN (B2 + 16) 16384); [clear - B2; lia| clear - B2; lia|].
          clear - Hi LOUT OLN CAPB. unfold ZIface.zlength, Prelim.zlength in *. lia. }
        pose proof (KBY _ _ MU13 (KBY _ _ MU12 (KBY _ _ MU11 BYO10))) as BYO13.
        assert (KSO : forall (mA mB : mem), munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA F (ac_sp F)) mA mB ->
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mA AddrAU.d_sc_out [C8 (wz (B2 + 16))] ->
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mB AddrAU.d_sc_out [C8 (wz (B2 + 16))]).
        { intros mA mB MUab RC0. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ mA mB _ _ RC0 MUab).
          intros x Hx. cbn [cells_size csize Nat.add] in Hx.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA. cbn [outside].
          clear - Hx FKL1 FKL2 LOS ALO AR SPAB AB47 VIM.
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ, V_A, A_V_OFF, A_V_SIZE,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, ARM_STACK_A in *.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          Z.div_mod_to_equations. repeat split; try exact I; lia. }
        pose proof (KSO _ _ MU13 (KSO _ _ MU12 (KSO _ _ MU11 SO10))) as SO13.
        pose proof MO13 as (_ & _ & _ & _ & SCR13 & _).
        pose proof SCR13 as (_ & _ & _ & _ & LA013 & v1' & v2' & v3' & v4' & G1 & G2 & G3 & G4 & h1' & h2' & h3' & ELA13 & _ & SO13x & _).
        assert (IN2L13 : In (v2', G2, 16400) (ac_lb F ++ LA12 ++ LBL12)).
        { apply in_or_app; right; apply in_or_app; left; rewrite ELA13; apply in_or_app; right; right; right; left; reflexivity. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA12 LBL12 m13 _ HP13 IN2L13)
          as (BK2y & _ & BT2y).
        unfold ab3_addr, ab3_size in BK2y, BT2y. cbn [fst snd] in BK2y, BT2y.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK2y.
        assert (EG2 : G2 = B2).
        { pose proof (inflate_push_siteA_r2_proof.rw_cells_C8_eqA _ _ _ _ _ SO13x SO13) as E. apply (f_equal bv_unsigned) in E.
          rewrite (MState.unsigned_lit (G2 + 16)) in E by (clear - BK2y BT2y AR; lia).
          rewrite (MState.unsigned_lit (B2 + 16)) in E by (clear - BK22' BT22 AR; lia). exact (proj1 (Z.add_cancel_r _ _ _) E). }
        subst G2.
        assert (BYO14 : bytes_at psegs m14 (B2 + 16) (to_bytes (zr_output zr))).
        { apply (KB14 (v2', B2, 16400) (B2 + 16) _ IN2L13); [unfold ab3_addr; cbn [fst snd]; clear - B2; lia| | exact BYO13].
          unfold ab3_addr, ab3_size; cbn [fst snd]. rewrite LOUT. clear - OLN CAPB. unfold ZIface.zlength, Prelim.zlength in *. lia. }
        pose proof SCR14 as (_ & _ & _ & _ & LA014 & w1' & w2' & w3' & w4' & K1 & K2 & K3 & K4 & l1' & l2' & l3' & ELA14 & _ & SO14x & _).
        assert (EK2 : K2 = B2).
        { clear - ELA13 ELA14. rewrite ELA13 in ELA14. apply (f_equal (@rev (aptrA * Z * Z)%type)) in ELA14. rewrite !rev_app_distr in ELA14.
          cbn [rev app] in ELA14. injection ELA14. intros. lia. }
        subst K2.
        assert (FRM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m14 (ac_sp F) []).
        { destruct PSL14 as (s14 & _ & R1 & _). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1 in R1.
          rewrite ES1, Z.add_0_r in R1.
          exact (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m14 (ac_sp F) [] _) R1)). }
        (* ==== target_run+0x1850: keep(V, K_RAW, sc_out, produced), then the four cursors cleared (KCUR) ==== *)
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
        eapply (AU_A20_walk2.au20_k FR14 fc14 (ac_sp F) (V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE (B2 + 16)
                  _ RNG14 m14);
          [exact (CTXK RNG14 FSTK14 FIMG14)| exact MI14| exact SL42414| rewrite SCB2'; exact SO14x|].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (KCUR F RNG14 d14 st14 m14 c14 LA12 LBL12 errv12 K_RAW (zr_output zr) (B2 + 16) (v2', B2, 16400) (ac_sp F) []
                    slot (zr_strm zr) ist4 hnv pv).
          - exact AOKs.
          - exact FP14.
          - exact MO14.
          - exact DI14.
          - exact PROG14.
          - exact PC14.
          - exact ARS.
          - exact FRM0.
          - cbn [cells_size Z.of_nat]. ring.
          - apply Z.le_refl.
          - clear - A32. Z.div_mod_to_equations. lia.
          - unfold ARM_STACK_A, KILL_STACK_A. clear - ES1. lia.
          - left. reflexivity.
          - exact OBY.
          - clear - OLN CAPB. unfold ZIface.zlength, Prelim.zlength in *. lia.
          - exact BYO14.
          - exact IN2L13.
          - unfold ab3_addr. cbn [fst snd]. clear - B2. lia.
          - unfold ab3_addr, ab3_size. cbn [fst snd]. clear - OLN CAPB. unfold ZIface.zlength, Prelim.zlength in *. lia.
          - vm_compute. reflexivity.
          - exact FRM14.
          - exact SLT.
          - exact NTH14.
          - exact PWS14. }
        cbv beta. intros [u15 d15] st15 RNG15 ms15 (FPLE15 & KPO).
        destruct KPO as (ra15 & tk0 & tk1 & tk2 & ak0 & ak1 & ak2 & ak3 & ak4 & ak5 & ak6 & ak7 & tk3 & tk4 & tk5 & tk6 & FR15 & fc15 & m15
                         & c15 & -> & FRM15 & MC15 & FRMN15 & PR1415 & DI15 & MF1415 & WV15 & CURW & SHC & (RPV15 & RSH15) & CLR).
        cbn [snd fst] in MC15, DI15, MF1415, CLR |- *.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
        rewrite (MState.ret_pc_even AU_A20_walk2.AU20_RET_KP) by (unfold AU_A20_walk2.AU20_RET_KP; first [lia | reflexivity]).
        exact (p20cutE F RNG d s s0 m AOK ES1 S1T PRG NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ VIM VAB AOKs LA IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ist d2 RNG2 m2 c2 pv HSK PVP SLT HNR NTH2 PWS2 TOP w2 HW2 FPK2 LA2 LBL2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 BK12 BT12 BK22 BT22 BK12' BK22' m3 WM3 H360 inb d3 RNG3 m4 c3 EH3 EA3 ILEN PR23 WM4 FPK23 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 PR67 WM7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf WM47 DVB LA7 IB17 IB27 IB37 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi Asb ksb LA07 r17 r27 r37 r47 B27 B37 B47 Epi Hni PVP7 PV87 PVT7 BKs B1s BTs AR IL FLR kf KF mZ WMz m8 MU8Z WM78 WM8Z PR78 BT17 BK17 ELA7 DSI FLB RMC OPR ILZ ist4 zr hd4 d4 RNG4 FPK4 m9 nb RCR ED5 AN5 PRZ9 CNS OLN IB19 IB29 IB39 DH9 NTH9i Asb9 ksb9 Epi9 Hni9 CLs S1609 S2329 SCB2' CTXK PC3 PCC PC9 OB9 WBR EWB RNG10 FPLE10 m10 WM10 Z136 Z144 PRA10 LA10 IB110 IB210 IB310 IN2B HFK2 FKL1 FKL2 DVB2 CAPB LOUT LA010 t1' t2' t3' t4' E1' E3' E4' BT2x BK2x ELA10 OB10 RNG11 FPLE11 m11 PR1011 WM11 PC10 PC11 OB11 DH11 NTH11 PWi11 RTI RTO RAD RDT RNG12 FPLE12 m12 PR1112 WM12 OB12 LA12 DH12 NTH12 PWi12 As12 ns12 EPV12 SBSZ12 ma PV0' PV8' MSGN MSGT RNG13 FPLE13 m13 PR1213 WM13 PC13 OB13 CAR913 RNG14 m14 FPK14 PR1314 KF14 FP14 PSL14 PSC14 MF014 PC14 PROG14 NTH14 PWS14 LA013 v1' v2' v3' v4' G1 G3 G4 BT2y BK2y ELA13 LA014 w1' w2' w3' w4' K1 K3 K4 ELA14 d15 st15 RNG15 FPLE15 ra15 tk0 tk1 tk2 ak0 ak1 ak2 ak3 ak4 ak5 ak6 ak7 tk3 tk4 tk5 tk6 FR15 fc15 m15 c15 FRM15 MC15 PR1415 DI15 MF1415 CURW SHC RPV15 RSH15 CLR).
  Qed.

  (**               (Qed cut of push_A_r2,          's mkcutAU2): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma p20cutB :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (s0 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (ES1 : ac_s1 F = ac_sp F),
    forall (S1T : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (c : vmc),
    forall (ROOM0 : arm_room d),
    forall (PRG : 0 < zlength (d_prog d)),
    forall (ARS : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (LOS : ac_lo F + 131072 <= ac_sp F),
    forall (SPAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (STOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (cfk : Z),
    forall (INFK : In {| AU_A15_exit.TK.AB.ab_kind := ABase.ABFake cfk; AU_A15_exit.TK.AB.ab_addr := ac_fr F; AU_A15_exit.TK.AB.ab_size := AFake_iface.fk_fsize cfk |} (ac_fk F)),
    forall (VSZ : A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize cfk),
    forall (SMF3x : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (VIM : AddrAU.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SMF32 : sm_free2A (ac_L F) (ac_fk F) 3),
    forall (AOKs : actx_siteA F),
    forall (LA : list (aptrA * Z * Z)),
    forall (V : VAT psegs m (V_A F) c),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (SCB1 : ASpFrame.A_SCI_BASE + 1192 = AddrAU.d_sc_in),
    forall (SCB2 : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (SCB3 : ASpFrame.A_SCD_BASE + 1240 = AddrAU.d_sc_dict),
    forall (SCB4 : ASpFrame.A_SCW_BASE + 1264 = AddrAU.d_sc_win),
    forall (T1 : zt_in_ok (d_t d) = true),
    forall (T2 : zt_out_ok (d_t d) = true),
    forall (T3 : zt_dict_ok (d_t d) = true),
    forall (T4 : zt_win_ok (d_t d) = true),
    forall (LA0 : list (aptrA * Z * Z)),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (ELA : LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (C4 : rw_cells psegs m AddrAU.d_sc_win [C8 (wz (A4 + 16))]),
    forall (BK1 : AddrAU.img_hi <= A1 /\ A1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A1 /\ A1 + 8208 <= ATOP),
    forall (BT1 : A1 + 8208 <= ATOP),
    forall (BK2 : AddrAU.img_hi <= A2 /\ A2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A2 /\ A2 + 16400 <= ATOP),
    forall (BT2 : A2 + 16400 <= ATOP),
    forall (BK1' : AddrAU.img_hi <= A1),
    forall (BK2' : AddrAU.img_hi <= A2),
    forall (m1 : mem),
    forall (WM1 : wmono psegs m m1),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    forall (d2 : DS),
    forall (RNG2 : ExecF.footprint),
    forall (m2 : mem),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (HSK : ac_sp F + 504 <> 0 -> m2 (wa (shadow_of (ac_sp F + 504))) = m1 (wa (shadow_of (ac_sp F + 504))) /\ (wview psegs m1 (wa (shadow_of (ac_sp F + 504))) <> None -> wview psegs m2 (wa (shadow_of (ac_sp F + 504))) <> None)),
    forall (PVP : 0 < pv < 2 ^ 64),
    forall (SLT : (slot < 16)%N),
    forall (HNR : 0 <= hnv < 2 ^ 64),
    forall (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWS2 : nthN slot (pws c2) 0 = pv),
    forall (TOP : ac_s1 F + 536 <= 2 ^ 47),
    forall (w2 : word),
    forall (HW2 : w2 = wz hnv),
    forall (FPK2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (LA2 LBL2 : list (aptrA * Z * Z)),
    forall (IB12 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F),
    forall (IB32 : ac_pay F + zlength (d_prog d2) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (T12 : zt_in_ok (d_t d2) = true),
    forall (T22 : zt_out_ok (d_t d2) = true),
    forall (T32 : zt_dict_ok (d_t d2) = true),
    forall (T42 : zt_win_ok (d_t d2) = true),
    forall (LA02 : list (aptrA * Z * Z)),
    forall (r1 r2 r3 r4 : aptrA),
    forall (B1 B2 B3 B4 : Z),
    forall (ELA2 : LA2 = LA02 ++ [(r4, B4, 32784); (r3, B3, 32784); (r2, B2, 16400); (r1, B1, 8208)]),
    forall (BK12 : AddrAU.img_hi <= B1 /\ B1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B1 /\ B1 + 8208 <= ATOP),
    forall (BT12 : B1 + 8208 <= ATOP),
    forall (BK22 : AddrAU.img_hi <= B2 /\ B2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B2 /\ B2 + 16400 <= ATOP),
    forall (BT22 : B2 + 16400 <= ATOP),
    forall (BK12' : AddrAU.img_hi <= B1),
    forall (BK22' : AddrAU.img_hi <= B2),
    forall (m3 : mem),
    forall (WM3 : wmono psegs m2 m3),
    forall (H360 : rw_cells psegs m3 (ac_sp F + 360) [C8 (wz (Z.of_N 20))]),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (RNG3 : ExecF.footprint),
    forall (m4 : mem),
    forall (c3 : vmc),
    forall (EH3 : mv_h c3 = mv_h c2),
    forall (EA3 : mv_arena c3 = mv_arena c2),
    forall (ILEN : zlength inb <= Z.of_N (stage_siteAo_r2.scr_capA 0)),
    forall (PR23 : presFA AI F (winVA F) m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (FPK23 : AFpZone.fpk (ac_L F) RNG2 RNG3),
    forall (KP3 : d_prog d3 = d_prog d2),
    forall (PRG3 : 0 < zlength (d_prog d3)),
    forall (m5 : mem),
    forall (PR45 : presFA AI F (winVA F) m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (PRG5 : 0 < zlength (d_prog (A_hsiteS.u8DA d3).2)),
    forall (m6 : mem),
    forall (PR56 : presFA AI F (winVA F) m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (PRG6 : 0 < zlength (d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2)),
    forall (m7 : mem),
    let c7 : vmc := set_pc (set_pc (set_pc c3 (U_u8.u8_pc c3)) (U_u8.u8_pc (set_pc c3 (U_u8.u8_pc c3)))) (U_u8.u8_pc (set_pc (set_pc c3 (U_u8.u8_pc c3)) (U_u8.u8_pc (set_pc c3 (U_u8.u8_pc c3))))) in
    let dC : DS := (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 in
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    forall (WM7 : wmono psegs m6 m7),
    forall (KHA : d_h (A_hsiteS.u8DA d3).2 = d_h d3),
    forall (KTA : d_t (A_hsiteS.u8DA d3).2 = d_t d3),
    forall (KNA : d_alloc_n (A_hsiteS.u8DA d3).2 = d_alloc_n d3),
    forall (KPA : d_prog (A_hsiteS.u8DA d3).2 = d_prog d3),
    forall (KBA : d_blocks (A_hsiteS.u8DA d3).2 = d_blocks d3),
    forall (KHB : d_h (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_h (A_hsiteS.u8DA d3).2),
    forall (KTB : d_t (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_t (A_hsiteS.u8DA d3).2),
    forall (KNB : d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_alloc_n (A_hsiteS.u8DA d3).2),
    forall (KPB : d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_prog (A_hsiteS.u8DA d3).2),
    forall (KBB : d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_blocks (A_hsiteS.u8DA d3).2),
    forall (KHC : d_h dC = d_h (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KTC : d_t dC = d_t (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KNC : d_alloc_n dC = d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KPC : d_prog dC = d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KBC : d_blocks dC = d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (LOR : 0 <= (A_hsiteS.u8DA d3).1 < 256),
    forall (HIR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1 < 256),
    forall (BBR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 < 256),
    forall (VT : V_A F + A_V_SIZE <= ATOP),
    forall (NWs : forall a : Z, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a),
    forall (NWf : forall a : Z, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a),
    forall (WM47 : wmono psegs m4 m7),
    forall (DVB : B1 + 8208 <= ac_fr F \/ ac_fr F + AFake_iface.fk_fsize cfk <= B1),
    forall (LA7 : list (aptrA * Z * Z)),
    forall (IB17 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB27 : ac_cfg F + zlength (d_cfg dC) <= ac_pay F),
    forall (IB37 : ac_pay F + zlength (d_prog dC) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (LEN47 : (4 <= length LA7)%nat),
    forall (HL167 : length (d_h dC) = 16%nat),
    forall (PL167 : length (pws c7) = 16%nat),
    forall (KH3 : d_h d3 = d_h d2),
    forall (KT3 : d_t d3 = d_t d2),
    forall (KB3 : d_blocks d3 = d_blocks d2),
    forall (KN3 : d_alloc_n d3 = d_alloc_n d2),
    forall (NTHC : nthN slot (d_h dC) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWS3 : nthN slot (pws c3) 0 = pv),
    forall (PWS7 : nthN slot (pws c7) 0 = pv),
    forall (SLTi : (N.to_nat slot < 16)%nat),
    forall (NTHi : nth (N.to_nat slot) (d_h dC) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWi : nth (N.to_nat slot) (pws c7) 0 = pv),
    forall (Asb ksb : Z),
    forall (LA07 : list (aptrA * Z * Z)),
    forall (r17 r27 r37 r47 : aptrA),
    forall (B27 B37 B47 : Z),
    forall (Epi : pv = Asb + 16),
    forall (Hni : 16 + 112 <= ksb),
    forall (PVP7 : 0 < pv),
    forall (PV87 : pv mod 8 = 0),
    forall (PVT7 : pv + 2 ^ 8 <= 2 ^ 64),
    forall (BKs : AddrAU.img_hi <= Asb /\ Asb + ksb <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Asb /\ Asb + ksb <= ATOP),
    forall (B1s : 1 <= ksb),
    forall (BTs : Asb + ksb <= ATOP),
    forall (AR : (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN) <= ATOP <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX)),
    forall (IL : Z.of_nat (length inb) <= 8192),
    forall (FLR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 < 5),
    forall (kf : Z),
    forall (KF : kf = 0 \/ 1 <= kf <= 7 /\ (AU_A20_walk1.AU20_FLUSHES + 4 * ((A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5)) mod 8 + 3 < kf),
    forall (mZ : mem),
    forall (WMz : wmono psegs m7 mZ),
    forall (m8 : mem),
    forall (MU8Z : munch [(ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] m8 mZ),
    forall (WM78 : wmono psegs m7 m8),
    forall (WM8Z : wmono psegs m8 mZ),
    forall (LWfile : AsanLawsA_r2.aci_file_lawA_r2 AI),
    forall (LWbuf : AsanLawsA_r2.aci_buf_lawA_r2 AI),
    forall (DIC : dinv (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2),
    forall (PR78 : presFA AI F (winVA F) m7 m8),
    forall (BT17 : B1 + 8208 <= ATOP),
    forall (BK17 : AddrAU.img_hi <= B1 /\ B1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B1 /\ B1 + 8208 <= ATOP),
    forall (ELA7 : LA7 = LA07 ++ [(r47, B47, 32784); (r37, B37, 32784); (r27, B27, 16400); (r17, B1, 8208)]),
    forall (DSI : Asb + ksb <= B1 \/ B1 + 8208 <= Asb),
    forall (FLB : Z_NO_FLUSH <= match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end <= Z_TREES),
    forall (RMC : d_alloc_n dC + inflate_push_siteA_r2.ZIF_TICKS_A_r2 < 2 ^ 31),
    forall (OPR : 0 <= B2 + 16 < 2 ^ 64),
    forall (ILZ : zlength inb <= 8192),
    forall (ist4 : inflate_state),
    forall (zr : ZRet),
    forall (hd4 : gz_header),
    forall (d4 : DS),
    forall (RNG4 : ExecF.footprint),
    forall (FPK4 : AFpZone.fpk (ac_L F) RNG3 RNG4),
    forall (m9 : mem),
    forall (nb : list (N * (aptrA * Z))),
    forall (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31),
    forall (ED5 : d4 = sd_alloc_n (sd_blocks dC (nb ++ d_blocks dC)) (d_alloc_n d4)),
    forall (AN5 : d_alloc_n dC <= d_alloc_n d4 <= d_alloc_n dC + inflate_push_siteA_r2.ZIF_TICKS_A_r2),
    forall (NBF : forall b : N, In b (map fst nb) -> d_alloc_n dC <= Z.of_N b < d_alloc_n d4),
    forall (NBND : List.NoDup (map fst nb)),
    let d9 : DS := A_refileIS.refile_iA (A_refileIPS.hput_syncA d4 (is_head ist) hd4) slot (zr_strm zr) ist4 hnv in
    forall (PRZ9 : presFA AI F (winVA F) mZ m9),
    forall (CNS : -4 <= zr_consumed zr <= zlength inb),
    forall (OLN : zlength (zr_output zr) <= ((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385),
    forall (OBY : Forall (fun b : Z => 0 <= b < 256) (zr_output zr)),
    forall (WF9 : vm_wf d9),
    forall (IB19 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB29 : ac_cfg F + zlength (d_cfg d9) <= ac_pay F),
    forall (IB39 : ac_pay F + zlength (d_prog d9) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (DH9 : d_h (A_refileIPS.hput_syncA d4 (is_head ist) hd4) = d_h dC),
    forall (NTH9i : nth (N.to_nat slot) (d_h d9) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist4); h_n := hnv |}),
    forall (Asb9 ksb9 : Z),
    forall (Epi9 : pv = Asb9 + 16),
    forall (Hni9 : 16 + 112 <= ksb9),
    forall (CLs : forall A k : Z, ac_sp F <= A -> A + k <= ac_sp F + 536 -> forall a : Z, A <= a < A + k -> aclientA AI F (winVA F) a),
    forall (S1609 : rw_cells psegs m9 (ac_sp F + 160) [C8 (wz ((Z.shiftr (pv + 32) 3) + SHB)); C8 (wz ((Z.shiftr (pv + 8) 3) + SHB))]),
    forall (S2329 : rw_cells psegs m9 (ac_sp F + 232) [C8 (wz (pv + 32))]),
    forall (SCB2' : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (CTXK : forall RNGx : ExecF.footprint, ExecF.rng RNGx (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F) -> ExecF.rng RNGx AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> AU_A20_walk2.au20_ctx2 RNGx (ac_sp F) ASpFrame.A_SCO_BASE (B2 + 16)),
    forall (PC3 : d_pc d3 <= d_fe d3),
    forall (PCC : d_pc dC <= d_fe dC),
    forall (PC9 : d_pc d9 <= d_fe d9),
    forall (OB9 : d_out_bytes d9 + 239 < 2 ^ 63),
    forall (WBR : - 2 ^ 31 <= WB_OF hnv < 2 ^ 31),
    forall (EWB : hnv mod 256 - 64 = WB_OF hnv),
    forall (RNG10 : ExecF.footprint),
    forall (FPLE10 : AFpZone.fpk (ac_L F) RNG4 RNG10),
    forall (m10 : mem),
    let d10 : DS := (tt, note_siteA_r2.vnote_dA true (DslBytes.s "inf_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl) d9).2 in
    let c10 : vmc := U_vnote.vnote_vmc 1 c7 (DslBytes.s "inf_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl) (U_vnote.vnote_emitted c7 (zlength (DslBytes.s "inf_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl))) in
    forall (PR910 : presFA AI F (winVA F) m9 m10),
    forall (WM10 : wmono psegs m9 m10),
    forall (Z136 : rw_cells psegs mZ (ac_sp F + 136) [C8 (wz ((Z.shiftr pv 3) + SHB))]),
    forall (Z144 : rw_cells psegs mZ (ac_sp F + 136 + 8) [C8 (wz (pv + 24))]),
    forall (Z152 : rw_cells psegs mZ (ac_sp F + 136 + 16) [C8 (wz (pv + 8))]),
    forall (PRA10 : presFA AI F (winArmA F) m m10),
    forall (LA10 : list (aptrA * Z * Z)),
    forall (IB110 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB210 : ac_cfg F + zlength (d_cfg d10) <= ac_pay F),
    forall (IB310 : ac_pay F + zlength (d_prog d10) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (IN2B : In {| AU_A15_exit.TK.AB.ab_kind := ABase.ABHeap r2; AU_A15_exit.TK.AB.ab_addr := B2; AU_A15_exit.TK.AB.ab_size := 16400 |} (A_minvA.LBa F LA2 LBL2)),
    forall (HFK2 : B2 + 16400 <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= B2),
    forall (FKL1 : ABase.AIMG_HI <= ABase.al_fake (ac_L F)),
    forall (FKL2 : ABase.al_fake (ac_L F) + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) <= ATOP),
    forall (DVB2 : B2 + 16400 <= ac_fr F \/ ac_fr F + AFake_iface.fk_fsize cfk <= B2),
    forall (OWN : forall A k : Z, B2 <= A -> A + k <= B2 + 16400 -> forall x : Z, A <= x < A + k -> outside (note_siteA_r2.noteWA F (ac_sp F)) x),
    forall (CAPB : 0 <= ((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385 <= 16384),
    forall (LOUT : Z.of_nat (length (to_bytes (zr_output zr))) = zlength (zr_output zr)),
    forall (BYO10 : bytes_at psegs m10 (B2 + 16) (to_bytes (zr_output zr))),
    forall (SO10 : rw_cells psegs m10 AddrAU.d_sc_out [C8 (wz (B2 + 16))]),
    forall (LA010 : list (aptrA * Z * Z)),
    forall (t1' t2' t3' t4' : aptrA),
    forall (E1' E3' E4' : Z),
    forall (BT2x : B2 + 16400 <= ATOP),
    forall (BK2x : AddrAU.img_hi <= B2 /\ B2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B2 /\ B2 + 16400 <= ATOP),
    forall (ELA10 : LA10 = LA010 ++ [(t4', E4', 32784); (t3', E3', 32784); (t2', B2, 16400); (t1', E1', 8208)]),
    forall (OB10 : d_out_bytes d10 + 239 < 2 ^ 63),
    forall (RNG11 : ExecF.footprint),
    forall (FPLE11 : AFpZone.fpk (ac_L F) RNG10 RNG11),
    forall (m11 : mem),
    let d11 : DS := (tt, report_siteGP_r2.NS.vnote_dA true (report_line (DslBytes.s "inf_push") (zr_rc zr) (zr_output zr)) d10).2 in
    let c11 : vmc := U_vnote.vnote_vmc 1 c10 (report_line (DslBytes.s "inf_push") (zr_rc zr) (zr_output zr)) (U_vnote.vnote_emitted c10 (zlength (report_line (DslBytes.s "inf_push") (zr_rc zr) (zr_output zr)))) in
    forall (PR1011 : presFA AI F (winVA F) m10 m11),
    forall (MU11 : munch (report_siteGP_r2.NS.noteWA F (ac_sp F)) m10 m11),
    forall (WM11 : wmono psegs m10 m11),
    forall (PC10 : d_pc d10 <= d_fe d10),
    forall (PC11 : d_pc d11 <= d_fe d11),
    forall (OB11 : d_out_bytes d11 + 239 < 2 ^ 63),
    forall (DH11 : d_h d11 = d_h d9),
    forall (NTH11 : nth (N.to_nat slot) (d_h d11) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist4); h_n := hnv |}),
    forall (PWi11 : nth (N.to_nat slot) (pws c11) 0 = pv),
    forall (RTI : 0 <= zs_total_in (zr_strm zr) < 2 ^ 64),
    forall (RTO : 0 <= zs_total_out (zr_strm zr) < 2 ^ 64),
    forall (RAD : 0 <= zs_adler (zr_strm zr) < 2 ^ 64),
    forall (RDT : - 2 ^ 31 <= zs_data_type (zr_strm zr) < 2 ^ 31),
    forall (RNG12 : ExecF.footprint),
    forall (FPLE12 : AFpZone.fpk (ac_L F) RNG11 RNG12),
    forall (m12 : mem),
    let d12 : DS := note_siteA_r2.vnote_dA true (DslBytes.s "  tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ DslBytes.s " tout=" ++ udecZ (zs_total_out (zr_strm zr)) ++ DslBytes.s " adler=" ++ hex8 (zs_adler (zr_strm zr)) ++ DslBytes.s " dtype=" ++ sdecZ (zs_data_type (zr_strm zr)) ++ nl) d11 in
    let c12 : vmc := U_vnote.vnote_vmc 1 c11 (DslBytes.s "  tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ DslBytes.s " tout=" ++ udecZ (zs_total_out (zr_strm zr)) ++ DslBytes.s " adler=" ++ hex8 (zs_adler (zr_strm zr)) ++ DslBytes.s " dtype=" ++ sdecZ (zs_data_type (zr_strm zr)) ++ nl) (U_vnote.vnote_emitted c11 (zlength (DslBytes.s "  tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ DslBytes.s " tout=" ++ udecZ (zs_total_out (zr_strm zr)) ++ DslBytes.s " adler=" ++ hex8 (zs_adler (zr_strm zr)) ++ DslBytes.s " dtype=" ++ sdecZ (zs_data_type (zr_strm zr)) ++ nl))) in
    forall (PR1112 : presFA AI F (winVA F) m11 m12),
    forall (MU12 : munch (note_siteA_r2.noteWA F (ac_sp F)) m11 m12),
    forall (WM12 : wmono psegs m11 m12),
    forall (MF012 : ArmKit25A.mf 6 d d12),
    forall (OB12 : d_out_bytes d12 + 239 < 2 ^ 63),
    forall (FP12 : fpA F RNG12),
    forall (PSL12 : pslotsA F m12),
    forall (PSC12 : pscratchA F m12),
    forall (LA12 LBL12 : list (aptrA * Z * Z)),
    forall (errv12 : word),
    forall (DH12 : d_h d12 = d_h d9),
    forall (NTH12 : nth (N.to_nat slot) (d_h d12) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist4); h_n := hnv |}),
    forall (PWi12 : nth (N.to_nat slot) (pws c12) 0 = pv),
    forall (As12 ns12 : Z),
    forall (EPV12 : pv = As12 + 16),
    forall (SBSZ12 : 16 + 112 <= ns12),
    forall (ma : Z),
    forall (PV0' : 0 < pv),
    forall (PV8' : pv mod 8 = 0),
    forall (MSGN : zs_msg (zr_strm zr) = MSG_NULL -> ma = 0),
    forall (MSGT : zs_msg (zr_strm zr) <> MSG_NULL -> 0 < ma /\ A_notemsgS.msg_strA m12 ma (ZApiMisc.zmsg (zs_msg (zr_strm zr)))),
    forall (d13 : DS),
    forall (st13 : PStateA),
    forall (RNG13 : ExecF.footprint),
    forall (ms13 : machine_state),
    forall (FPLE13 : AFpZone.fpk (ac_L F) RNG12 RNG13),
    forall (PO13 : A_nsiteSo.note_postAo LIBA HPA AI glob_shzA F d12 c12 (A_notemsgS.nm_lineA (zr_strm zr)) LA12 LBL12 errv12 m12 (ac_sp F) (wz AU_A20_walk2.AU20_RET_NM) s0 (wz (ac_sp F)) (wz pv) (wz (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385)) (wz ((Z.shiftr (pv + 24) 3) + SHB)) (wz (zlength (zr_output zr))) (wz (zr_rc zr)) (wz (shadow_of (ac_fr F))) (wz (zlength inb)) (wz match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end) (wz (V_A F)) (wz (V_A F + 576)) (tt, d13) st13 RNG13 ms13),
    ImplA.implMDA RNG13 ((ZArmsGen.report_ihdr psa_so set_so_psa (DslBytes.s "hdr");;; ZArmsD.keepD (amallocD RESV) afreeD K_RAW (zr_output zr);;; ret (if (zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END) then DSL_OK else DSL_LIBERR)) (tt, d13).2) st13 (fun (r : Z * DS) (s' : PStateA) (RNG' : ExecF.footprint) (ms' : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 20) r.1 r.2) s' (fun (r0 : unit * DS) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'0 : machine_state) => AFpZone.fpk (ac_L F) RNG RNG'0 /\ arm_postA LIBA HPA AI glob_shzA F 20 d m (wz (ac_gp F)) (wz RATP_A) s0 r0 s'0 RNG'0 ms'0) ms') ms13.
  Proof.
    intros F RNG d s s0 m AOK ES1 S1T c ROOM0 PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ SMF3x VIM VAB SMF0 SMF32 AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ist d2 RNG2 m2 c2 pv HSK PVP SLT HNR NTH2 PWS2 TOP w2 HW2 FPK2 LA2 LBL2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 BK12 BT12 BK22 BT22 BK12' BK22' m3 WM3 H360 inb d3 RNG3 m4 c3 EH3 EA3 ILEN PR23 WM4 FPK23 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 c7 dC PR67 WM7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf WM47 DVB LA7 IB17 IB27 IB37 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi Asb ksb LA07 r17 r27 r37 r47 B27 B37 B47 Epi Hni PVP7 PV87 PVT7 BKs B1s BTs AR IL FLR kf KF mZ WMz m8 MU8Z WM78 WM8Z LWfile LWbuf DIC PR78 BT17 BK17 ELA7 DSI FLB RMC OPR ILZ ist4 zr hd4 d4 RNG4 FPK4 m9 nb RCR ED5 AN5 NBF NBND d9 PRZ9 CNS OLN OBY WF9 IB19 IB29 IB39 DH9 NTH9i Asb9 ksb9 Epi9 Hni9 CLs S1609 S2329 SCB2' CTXK PC3 PCC PC9 OB9 WBR EWB RNG10 FPLE10 m10 d10 c10 PR910 WM10 Z136 Z144 Z152 PRA10 LA10 IB110 IB210 IB310 IN2B HFK2 FKL1 FKL2 DVB2 OWN CAPB LOUT BYO10 SO10 LA010 t1' t2' t3' t4' E1' E3' E4' BT2x BK2x ELA10 OB10 RNG11 FPLE11 m11 d11 c11 PR1011 MU11 WM11 PC10 PC11 OB11 DH11 NTH11 PWi11 RTI RTO RAD RDT RNG12 FPLE12 m12 d12 c12 PR1112 MU12 WM12 MF012 OB12 FP12 PSL12 PSC12 LA12 LBL12 errv12 DH12 NTH12 PWi12 As12 ns12 EPV12 SBSZ12 ma PV0' PV8' MSGN MSGT d13 st13 RNG13 ms13 FPLE13 PO13.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
        destruct PO13 as (ta13 & tb13 & tc13 & aa13 & ab13 & ac13 & ad13 & ae13 & af13 & ag13 & ah13 & td13 & te13 & tf13 & tg13
                          & FR13 & fc13 & m13 & ->
                          & FRM13 & Ed13 & MO13 & PR1213 & MU13 & WM13 & KP13).
        cbn [snd] in Ed13 |- *. subst d13.
        match type of MO13 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo _ _ _ _ _ _ ?dd _ _ ?cc _ _ _ =>
          set (d13 := dd) in *; set (c13 := cc) in * end.
        pose proof MO13 as (_ & _ & _ & _ & _ & HP13 & LR13 & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI13 & _).
        assert (FP13 : fpA F RNG13)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG12 RNG13 _ _ _ _ AOKs HP13 FPLE13 FP12).
        pose proof (AU_A21_libF.pslotsA_presFA AI F (winVA F) m12 m13 ES1 TOP NWs PR1213 PSL12) as PSL13.
        pose proof (AU_A21_libF.pscratchA_presFA AI F (winVA F) m12 m13 AOK ES1 TOP NWs NWf PR1213 PSC12) as PSC13.
        pose proof (ihdr_slotA F m13 PSL13) as S33613. rewrite ES1 in S33613.
        pose proof (shb_slotA F m13 PSL13) as S39213. rewrite ES1 in S39213.
        destruct LR13 as (HA13 & LX13).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A20_rihcA.rih_cells_ofA AI F LA12 LBL12 RNG13 _ m13 d13 _ HA13
                      (ac_sp F) AOKs HP13 LX13) as RC13.
        assert (MF013 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 7 d d13).
        { replace 7 with (6 + 1) by reflexivity.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans; [exact MF012| | lia| lia].
          subst d13. match goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true ?l d12] =>
            change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l d12)
              with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l d12) end.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_mf;
            [apply AU_A16_proof.nm_line_lenSD| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF012)]. }
        assert (PC13 : d_pc d13 <= d_fe d13) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF013).
        assert (OB13 : d_out_bytes d13 + 4 * 239 < 2^63).
        { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_out_bytes _ _ _ MF013) as X.
          pose proof ROOM0 as (_ & _ & RM3).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RM3. clear - X RM3. lia. }
        (* ---- the parked words (s1 + 136 .. + 176, + 232, + 360) carried from m9 to m13 (aclient: presFA over V) ---- *)
        assert (CAR913 : forall A cs, ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + 536 ->
                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m9 A cs ->
                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m13 A cs).
        { intros A cs H1 H2 R.
          assert (CL : forall a, A <= a < A + Z.of_nat (cells_size cs) -> aclientA AI F (winVA F) a)
            by (intros a Ha; exact (CLs A _ H1 H2 a Ha)).
          apply (AU_A21_libF.rw_cells_presFA AI F _ m12 m13 _ _ PR1213 CL).
          apply (AU_A21_libF.rw_cells_presFA AI F _ m11 m12 _ _ PR1112 CL).
          apply (AU_A21_libF.rw_cells_presFA AI F _ m10 m11 _ _ PR1011 CL).
          exact (AU_A21_libF.rw_cells_presFA AI F _ m9 m10 _ _ PR910 CL R). }
        assert (S1529 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m9 (ac_sp F + 152) [C8 (wz (pv + 8))]).
        { eapply (AU_A21_libF.rw_cells_presFA AI F _ mZ m9 _ _ PRZ9); [| eapply AU_A02_proof.rw_cells_eqaddrA; [exact Z152| ring]].
          intros a Ha; cbn [cells_size csize Nat.add] in Ha; apply (CLs (ac_sp F + 152) 8); clear - Ha; lia. }
        pose proof (CAR913 (ac_sp F + 152) [C8 (wz (pv + 8))] ltac:(clear - ES1; lia)
                      ltac:(cbn [cells_size csize Nat.add]; clear - ES1; lia) S1529) as S15213.
        (* ---- dinv from want_inf's (DIC) to report_ihdr's entry: inflate's grants, the record, the slot, four notes ---- *)
        assert (DI4x : dinv d4).
        { assert (EAN : d_alloc_n d9 = d_alloc_n d4).
          { subst d9. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIS.refile_iA,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIPS.hput_syncA.
            destruct (is_head ist =? 0); reflexivity. }
          pose proof (vw_alloc_n _ WF9) as AN9. rewrite EAN in AN9.
          rewrite ED5. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIG.dinv_allocGA; [exact DIC| exact AN9|].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIG.ids_ok_growGA;
            [exact (di_ids _ DIC)| exact NBF| exact NBND| exact (proj1 AN5)]. }
        assert (DIH : dinv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIPS.hput_syncA d4 (is_head ist) hd4)).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIPS.hput_syncA. destruct (is_head ist =? 0); [exact DI4x|].
          destruct DI4x as [W L Ar H0 BY ID]. destruct W. constructor; [constructor| | | | |]; cbn; assumption. }
        assert (DI9 : dinv d9).
        { subst d9. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIS.refile_iA.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_dinv; [exact DIH| reflexivity| unfold K_INF; lia| exact HNR]. }
        assert (DIN : forall l (dd : DS), zlength l <= 239 -> d_out_bytes dd + 239 < 2^63 -> dinv dd ->
                      dinv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l dd)).
        { intros l dd L1 O1 D1.
          change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l dd)
            with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l dd).
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_dinv true l dd L1 O1 D1). }
        assert (DI10 : dinv d10) by (subst d10; apply DIN; [exact (proj2 (ipush_line_len20 _ _ _ _ _ _))| exact OB9| exact DI9]).
        assert (DI11 : dinv d11).
        { subst d11. apply DIN; [| exact OB10| exact DI10].
          exact (proj2 (AU_A16_proof.report_line_lenSD (DslBytes.s "inf_push") _ _ ltac:(apply Nat.leb_le; reflexivity))). }
        assert (DI12 : dinv d12) by (subst d12; apply DIN; [apply cnt_line_len20| exact OB11| exact DI11]).
        assert (DI13 : dinv d13) by (subst d13; cbn [snd]; apply DIN; [apply AU_A16_proof.nm_line_lenSD| exact OB12| exact DI12]).
        (* ==== target_run+0x16d8 .. +0x1850: report_ihdr(V, "hdr") (Pf/AU_A20_rih) ==== *)
        eapply (AU_A20_rih.rih20A LIBA HPA AI glob_shzA LR_FRAMEc LR_VM LRA GS_FRAME LWfile LWbuf NOTEO RSITEO HEAPFK
                  F RNG13 d13 st13 m13 c13 LA12 LBL12 errv12);
          [ exact AOKs | exact FP13 | exact MO13 | rewrite <- ES1; exact S1T
          | first [exact SMF0 | exact SMF3x | exact SMF32] | first [exact SMF3x | exact SMF0 | exact SMF32]
          | exact S33613 | exact S15213 | exact S39213 | exact RC13 | exact OB13 | exact PC13 | exact DI13 | exact FRM13 | ].
        intros st14 RNG14 m14 FR14 fc14 ra14 xa5 xa6 xa7 xa10 xa11 xa12 xa13 xa14 xa15 xa16 xa17 xa28 xa29 xa30 xa31
               FPK14 FRM14 MO14 PR1314 KF14 KC14 KB14 MF1314 DI14.
        exact (p20cutC F RNG d s s0 m AOK ES1 S1T c PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ VIM VAB AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ist d2 RNG2 m2 c2 pv HSK PVP SLT HNR NTH2 PWS2 TOP w2 HW2 FPK2 LA2 LBL2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 BK12 BT12 BK22 BT22 BK12' BK22' m3 WM3 H360 inb d3 RNG3 m4 c3 EH3 EA3 ILEN PR23 WM4 FPK23 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 PR67 WM7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf WM47 DVB LA7 IB17 IB27 IB37 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi Asb ksb LA07 r17 r27 r37 r47 B27 B37 B47 Epi Hni PVP7 PV87 PVT7 BKs B1s BTs AR IL FLR kf KF mZ WMz m8 MU8Z WM78 WM8Z PR78 BT17 BK17 ELA7 DSI FLB RMC OPR ILZ ist4 zr hd4 d4 RNG4 FPK4 m9 nb RCR ED5 AN5 PRZ9 CNS OLN OBY IB19 IB29 IB39 DH9 NTH9i Asb9 ksb9 Epi9 Hni9 CLs S1609 S2329 SCB2' CTXK PC3 PCC PC9 OB9 WBR EWB RNG10 FPLE10 m10 WM10 Z136 Z144 PRA10 LA10 IB110 IB210 IB310 IN2B HFK2 FKL1 FKL2 DVB2 OWN CAPB LOUT BYO10 SO10 LA010 t1' t2' t3' t4' E1' E3' E4' BT2x BK2x ELA10 OB10 RNG11 FPLE11 m11 PR1011 MU11 WM11 PC10 PC11 OB11 DH11 NTH11 PWi11 RTI RTO RAD RDT RNG12 FPLE12 m12 PR1112 MU12 WM12 OB12 LA12 LBL12 errv12 DH12 NTH12 PWi12 As12 ns12 EPV12 SBSZ12 ma PV0' PV8' MSGN MSGT st13 RNG13 FPLE13 m13 MO13 PR1213 MU13 WM13 HP13 FP13 PSL13 PSC13 MF013 PC13 OB13 CAR913 st14 RNG14 m14 FR14 fc14 ra14 xa5 xa6 xa7 xa10 xa11 xa12 xa13 xa14 xa15 xa16 xa17 xa28 xa29 xa30 xa31 FPK14 FRM14 MO14 PR1314 KF14 KB14 MF1314 DI14).
  Qed.

  (**               (Qed cut of push_A_r2,          's mkcutAU2): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma p20cutN :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (s0 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (ES1 : ac_s1 F = ac_sp F),
    forall (S1T : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (c : vmc),
    forall (ROOM0 : arm_room d),
    forall (PRG : 0 < zlength (d_prog d)),
    forall (ARS : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (LOS : ac_lo F + 131072 <= ac_sp F),
    forall (SPAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (STOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (cfk : Z),
    forall (INFK : In {| AU_A15_exit.TK.AB.ab_kind := ABase.ABFake cfk; AU_A15_exit.TK.AB.ab_addr := ac_fr F; AU_A15_exit.TK.AB.ab_size := AFake_iface.fk_fsize cfk |} (ac_fk F)),
    forall (VSZ : A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize cfk),
    forall (SMF3x : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (VIM : AddrAU.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SMF32 : sm_free2A (ac_L F) (ac_fk F) 3),
    forall (AOKs : actx_siteA F),
    forall (LA : list (aptrA * Z * Z)),
    forall (V : VAT psegs m (V_A F) c),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (SCB1 : ASpFrame.A_SCI_BASE + 1192 = AddrAU.d_sc_in),
    forall (SCB2 : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (SCB3 : ASpFrame.A_SCD_BASE + 1240 = AddrAU.d_sc_dict),
    forall (SCB4 : ASpFrame.A_SCW_BASE + 1264 = AddrAU.d_sc_win),
    forall (T1 : zt_in_ok (d_t d) = true),
    forall (T2 : zt_out_ok (d_t d) = true),
    forall (T3 : zt_dict_ok (d_t d) = true),
    forall (T4 : zt_win_ok (d_t d) = true),
    forall (LA0 : list (aptrA * Z * Z)),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (ELA : LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (C4 : rw_cells psegs m AddrAU.d_sc_win [C8 (wz (A4 + 16))]),
    forall (BK1 : AddrAU.img_hi <= A1 /\ A1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A1 /\ A1 + 8208 <= ATOP),
    forall (BT1 : A1 + 8208 <= ATOP),
    forall (BK2 : AddrAU.img_hi <= A2 /\ A2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A2 /\ A2 + 16400 <= ATOP),
    forall (BT2 : A2 + 16400 <= ATOP),
    forall (BK1' : AddrAU.img_hi <= A1),
    forall (BK2' : AddrAU.img_hi <= A2),
    forall (m1 : mem),
    forall (WM1 : wmono psegs m m1),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    forall (d2 : DS),
    forall (RNG2 : ExecF.footprint),
    forall (m2 : mem),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (HSK : ac_sp F + 504 <> 0 -> m2 (wa (shadow_of (ac_sp F + 504))) = m1 (wa (shadow_of (ac_sp F + 504))) /\ (wview psegs m1 (wa (shadow_of (ac_sp F + 504))) <> None -> wview psegs m2 (wa (shadow_of (ac_sp F + 504))) <> None)),
    forall (PVP : 0 < pv < 2 ^ 64),
    forall (SLT : (slot < 16)%N),
    forall (HNR : 0 <= hnv < 2 ^ 64),
    forall (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWS2 : nthN slot (pws c2) 0 = pv),
    forall (TOP : ac_s1 F + 536 <= 2 ^ 47),
    forall (w2 : word),
    forall (HW2 : w2 = wz hnv),
    forall (FPK2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (LA2 LBL2 : list (aptrA * Z * Z)),
    forall (IB12 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F),
    forall (IB32 : ac_pay F + zlength (d_prog d2) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (T12 : zt_in_ok (d_t d2) = true),
    forall (T22 : zt_out_ok (d_t d2) = true),
    forall (T32 : zt_dict_ok (d_t d2) = true),
    forall (T42 : zt_win_ok (d_t d2) = true),
    forall (LA02 : list (aptrA * Z * Z)),
    forall (r1 r2 r3 r4 : aptrA),
    forall (B1 B2 B3 B4 : Z),
    forall (ELA2 : LA2 = LA02 ++ [(r4, B4, 32784); (r3, B3, 32784); (r2, B2, 16400); (r1, B1, 8208)]),
    forall (BK12 : AddrAU.img_hi <= B1 /\ B1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B1 /\ B1 + 8208 <= ATOP),
    forall (BT12 : B1 + 8208 <= ATOP),
    forall (BK22 : AddrAU.img_hi <= B2 /\ B2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B2 /\ B2 + 16400 <= ATOP),
    forall (BT22 : B2 + 16400 <= ATOP),
    forall (BK12' : AddrAU.img_hi <= B1),
    forall (BK22' : AddrAU.img_hi <= B2),
    forall (m3 : mem),
    forall (WM3 : wmono psegs m2 m3),
    forall (H360 : rw_cells psegs m3 (ac_sp F + 360) [C8 (wz (Z.of_N 20))]),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (RNG3 : ExecF.footprint),
    forall (m4 : mem),
    forall (c3 : vmc),
    forall (EH3 : mv_h c3 = mv_h c2),
    forall (EA3 : mv_arena c3 = mv_arena c2),
    forall (ILEN : zlength inb <= Z.of_N (stage_siteAo_r2.scr_capA 0)),
    forall (PR23 : presFA AI F (winVA F) m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (FPK23 : AFpZone.fpk (ac_L F) RNG2 RNG3),
    forall (KP3 : d_prog d3 = d_prog d2),
    forall (PRG3 : 0 < zlength (d_prog d3)),
    forall (m5 : mem),
    forall (PR45 : presFA AI F (winVA F) m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (PRG5 : 0 < zlength (d_prog (A_hsiteS.u8DA d3).2)),
    forall (m6 : mem),
    forall (PR56 : presFA AI F (winVA F) m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (PRG6 : 0 < zlength (d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2)),
    forall (m7 : mem),
    let c7 : vmc := set_pc (set_pc (set_pc c3 (U_u8.u8_pc c3)) (U_u8.u8_pc (set_pc c3 (U_u8.u8_pc c3)))) (U_u8.u8_pc (set_pc (set_pc c3 (U_u8.u8_pc c3)) (U_u8.u8_pc (set_pc c3 (U_u8.u8_pc c3))))) in
    let dC : DS := (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 in
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    forall (WM7 : wmono psegs m6 m7),
    forall (KHA : d_h (A_hsiteS.u8DA d3).2 = d_h d3),
    forall (KTA : d_t (A_hsiteS.u8DA d3).2 = d_t d3),
    forall (KNA : d_alloc_n (A_hsiteS.u8DA d3).2 = d_alloc_n d3),
    forall (KPA : d_prog (A_hsiteS.u8DA d3).2 = d_prog d3),
    forall (KBA : d_blocks (A_hsiteS.u8DA d3).2 = d_blocks d3),
    forall (KHB : d_h (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_h (A_hsiteS.u8DA d3).2),
    forall (KTB : d_t (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_t (A_hsiteS.u8DA d3).2),
    forall (KNB : d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_alloc_n (A_hsiteS.u8DA d3).2),
    forall (KPB : d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_prog (A_hsiteS.u8DA d3).2),
    forall (KBB : d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_blocks (A_hsiteS.u8DA d3).2),
    forall (KHC : d_h dC = d_h (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KTC : d_t dC = d_t (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KNC : d_alloc_n dC = d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KPC : d_prog dC = d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KBC : d_blocks dC = d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (LOR : 0 <= (A_hsiteS.u8DA d3).1 < 256),
    forall (HIR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1 < 256),
    forall (BBR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 < 256),
    forall (VT : V_A F + A_V_SIZE <= ATOP),
    forall (NWs : forall a : Z, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a),
    forall (NWf : forall a : Z, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a),
    forall (WM47 : wmono psegs m4 m7),
    forall (DVB : B1 + 8208 <= ac_fr F \/ ac_fr F + AFake_iface.fk_fsize cfk <= B1),
    forall (LA7 : list (aptrA * Z * Z)),
    forall (IB17 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB27 : ac_cfg F + zlength (d_cfg dC) <= ac_pay F),
    forall (IB37 : ac_pay F + zlength (d_prog dC) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (LEN47 : (4 <= length LA7)%nat),
    forall (HL167 : length (d_h dC) = 16%nat),
    forall (PL167 : length (pws c7) = 16%nat),
    forall (KH3 : d_h d3 = d_h d2),
    forall (KT3 : d_t d3 = d_t d2),
    forall (KB3 : d_blocks d3 = d_blocks d2),
    forall (KN3 : d_alloc_n d3 = d_alloc_n d2),
    forall (NTHC : nthN slot (d_h dC) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWS3 : nthN slot (pws c3) 0 = pv),
    forall (PWS7 : nthN slot (pws c7) 0 = pv),
    forall (SLTi : (N.to_nat slot < 16)%nat),
    forall (NTHi : nth (N.to_nat slot) (d_h dC) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWi : nth (N.to_nat slot) (pws c7) 0 = pv),
    forall (Asb ksb : Z),
    forall (LA07 : list (aptrA * Z * Z)),
    forall (r17 r27 r37 r47 : aptrA),
    forall (B27 B37 B47 : Z),
    forall (Epi : pv = Asb + 16),
    forall (Hni : 16 + 112 <= ksb),
    forall (PVP7 : 0 < pv),
    forall (PV87 : pv mod 8 = 0),
    forall (PVT7 : pv + 2 ^ 8 <= 2 ^ 64),
    forall (BKs : AddrAU.img_hi <= Asb /\ Asb + ksb <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Asb /\ Asb + ksb <= ATOP),
    forall (B1s : 1 <= ksb),
    forall (BTs : Asb + ksb <= ATOP),
    forall (AR : (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN) <= ATOP <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX)),
    forall (IL : Z.of_nat (length inb) <= 8192),
    forall (FLR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 < 5),
    forall (kf : Z),
    forall (KF : kf = 0 \/ 1 <= kf <= 7 /\ (AU_A20_walk1.AU20_FLUSHES + 4 * ((A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5)) mod 8 + 3 < kf),
    forall (mZ : mem),
    forall (WMz : wmono psegs m7 mZ),
    forall (m8 : mem),
    forall (MU8Z : munch [(ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] m8 mZ),
    forall (WM78 : wmono psegs m7 m8),
    forall (WM8Z : wmono psegs m8 mZ),
    forall (LWfile : AsanLawsA_r2.aci_file_lawA_r2 AI),
    forall (LWbuf : AsanLawsA_r2.aci_buf_lawA_r2 AI),
    forall (DIC : dinv (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2),
    forall (PR78 : presFA AI F (winVA F) m7 m8),
    forall (BT17 : B1 + 8208 <= ATOP),
    forall (BK17 : AddrAU.img_hi <= B1 /\ B1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B1 /\ B1 + 8208 <= ATOP),
    forall (ELA7 : LA7 = LA07 ++ [(r47, B47, 32784); (r37, B37, 32784); (r27, B27, 16400); (r17, B1, 8208)]),
    forall (DSI : Asb + ksb <= B1 \/ B1 + 8208 <= Asb),
    forall (FLB : Z_NO_FLUSH <= match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end <= Z_TREES),
    forall (RMC : d_alloc_n dC + inflate_push_siteA_r2.ZIF_TICKS_A_r2 < 2 ^ 31),
    forall (OPR : 0 <= B2 + 16 < 2 ^ 64),
    forall (ILZ : zlength inb <= 8192),
    forall (ist4 : inflate_state),
    forall (zr : ZRet),
    forall (hd4 : gz_header),
    forall (d4 : DS),
    forall (RNG4 : ExecF.footprint),
    forall (FPK4 : AFpZone.fpk (ac_L F) RNG3 RNG4),
    forall (m9 : mem),
    forall (nb : list (N * (aptrA * Z))),
    forall (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31),
    forall (ED5 : d4 = sd_alloc_n (sd_blocks dC (nb ++ d_blocks dC)) (d_alloc_n d4)),
    forall (AN5 : d_alloc_n dC <= d_alloc_n d4 <= d_alloc_n dC + inflate_push_siteA_r2.ZIF_TICKS_A_r2),
    forall (NBF : forall b : N, In b (map fst nb) -> d_alloc_n dC <= Z.of_N b < d_alloc_n d4),
    forall (NBND : List.NoDup (map fst nb)),
    let d9 : DS := A_refileIS.refile_iA (A_refileIPS.hput_syncA d4 (is_head ist) hd4) slot (zr_strm zr) ist4 hnv in
    forall (PRZ9 : presFA AI F (winVA F) mZ m9),
    forall (CNS : -4 <= zr_consumed zr <= zlength inb),
    forall (OLN : zlength (zr_output zr) <= ((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385),
    forall (OBY : Forall (fun b : Z => 0 <= b < 256) (zr_output zr)),
    forall (WF9 : vm_wf d9),
    forall (IB19 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB29 : ac_cfg F + zlength (d_cfg d9) <= ac_pay F),
    forall (IB39 : ac_pay F + zlength (d_prog d9) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (DH9 : d_h (A_refileIPS.hput_syncA d4 (is_head ist) hd4) = d_h dC),
    forall (NTH9i : nth (N.to_nat slot) (d_h d9) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist4); h_n := hnv |}),
    forall (Asb9 ksb9 : Z),
    forall (Epi9 : pv = Asb9 + 16),
    forall (Hni9 : 16 + 112 <= ksb9),
    forall (CLs : forall A k : Z, ac_sp F <= A -> A + k <= ac_sp F + 536 -> forall a : Z, A <= a < A + k -> aclientA AI F (winVA F) a),
    forall (S1609 : rw_cells psegs m9 (ac_sp F + 160) [C8 (wz ((Z.shiftr (pv + 32) 3) + SHB)); C8 (wz ((Z.shiftr (pv + 8) 3) + SHB))]),
    forall (S2329 : rw_cells psegs m9 (ac_sp F + 232) [C8 (wz (pv + 32))]),
    forall (SCB2' : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (CTXK : forall RNGx : ExecF.footprint, ExecF.rng RNGx (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F) -> ExecF.rng RNGx AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> AU_A20_walk2.au20_ctx2 RNGx (ac_sp F) ASpFrame.A_SCO_BASE (B2 + 16)),
    forall (PC3 : d_pc d3 <= d_fe d3),
    forall (PCC : d_pc dC <= d_fe dC),
    forall (PC9 : d_pc d9 <= d_fe d9),
    forall (OB9 : d_out_bytes d9 + 239 < 2 ^ 63),
    forall (WBR : - 2 ^ 31 <= WB_OF hnv < 2 ^ 31),
    forall (EWB : hnv mod 256 - 64 = WB_OF hnv),
    forall (RNG10 : ExecF.footprint),
    forall (FPLE10 : AFpZone.fpk (ac_L F) RNG4 RNG10),
    forall (m10 : mem),
    let d10 : DS := (tt, note_siteA_r2.vnote_dA true (DslBytes.s "inf_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl) d9).2 in
    let c10 : vmc := U_vnote.vnote_vmc 1 c7 (DslBytes.s "inf_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl) (U_vnote.vnote_emitted c7 (zlength (DslBytes.s "inf_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl))) in
    forall (PR910 : presFA AI F (winVA F) m9 m10),
    forall (WM10 : wmono psegs m9 m10),
    forall (Z136 : rw_cells psegs mZ (ac_sp F + 136) [C8 (wz ((Z.shiftr pv 3) + SHB))]),
    forall (Z144 : rw_cells psegs mZ (ac_sp F + 136 + 8) [C8 (wz (pv + 24))]),
    forall (Z152 : rw_cells psegs mZ (ac_sp F + 136 + 16) [C8 (wz (pv + 8))]),
    forall (PRA10 : presFA AI F (winArmA F) m m10),
    forall (LA10 : list (aptrA * Z * Z)),
    forall (IB110 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB210 : ac_cfg F + zlength (d_cfg d10) <= ac_pay F),
    forall (IB310 : ac_pay F + zlength (d_prog d10) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (IN2B : In {| AU_A15_exit.TK.AB.ab_kind := ABase.ABHeap r2; AU_A15_exit.TK.AB.ab_addr := B2; AU_A15_exit.TK.AB.ab_size := 16400 |} (A_minvA.LBa F LA2 LBL2)),
    forall (HFK2 : B2 + 16400 <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= B2),
    forall (FKL1 : ABase.AIMG_HI <= ABase.al_fake (ac_L F)),
    forall (FKL2 : ABase.al_fake (ac_L F) + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) <= ATOP),
    forall (DVB2 : B2 + 16400 <= ac_fr F \/ ac_fr F + AFake_iface.fk_fsize cfk <= B2),
    forall (OWN : forall A k : Z, B2 <= A -> A + k <= B2 + 16400 -> forall x : Z, A <= x < A + k -> outside (note_siteA_r2.noteWA F (ac_sp F)) x),
    forall (CAPB : 0 <= ((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385 <= 16384),
    forall (LOUT : Z.of_nat (length (to_bytes (zr_output zr))) = zlength (zr_output zr)),
    forall (BYO10 : bytes_at psegs m10 (B2 + 16) (to_bytes (zr_output zr))),
    forall (SO10 : rw_cells psegs m10 AddrAU.d_sc_out [C8 (wz (B2 + 16))]),
    forall (LA010 : list (aptrA * Z * Z)),
    forall (t1' t2' t3' t4' : aptrA),
    forall (E1' E3' E4' : Z),
    forall (BT2x : B2 + 16400 <= ATOP),
    forall (BK2x : AddrAU.img_hi <= B2 /\ B2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B2 /\ B2 + 16400 <= ATOP),
    forall (ELA10 : LA10 = LA010 ++ [(t4', E4', 32784); (t3', E3', 32784); (t2', B2, 16400); (t1', E1', 8208)]),
    forall (OB10 : d_out_bytes d10 + 239 < 2 ^ 63),
    forall (RNG11 : ExecF.footprint),
    forall (FPLE11 : AFpZone.fpk (ac_L F) RNG10 RNG11),
    forall (m11 : mem),
    let d11 : DS := (tt, report_siteGP_r2.NS.vnote_dA true (report_line (DslBytes.s "inf_push") (zr_rc zr) (zr_output zr)) d10).2 in
    let c11 : vmc := U_vnote.vnote_vmc 1 c10 (report_line (DslBytes.s "inf_push") (zr_rc zr) (zr_output zr)) (U_vnote.vnote_emitted c10 (zlength (report_line (DslBytes.s "inf_push") (zr_rc zr) (zr_output zr)))) in
    forall (PR1011 : presFA AI F (winVA F) m10 m11),
    forall (MU11 : munch (report_siteGP_r2.NS.noteWA F (ac_sp F)) m10 m11),
    forall (WM11 : wmono psegs m10 m11),
    forall (PC10 : d_pc d10 <= d_fe d10),
    forall (PC11 : d_pc d11 <= d_fe d11),
    forall (OB11 : d_out_bytes d11 + 239 < 2 ^ 63),
    forall (DH11 : d_h d11 = d_h d9),
    forall (NTH11 : nth (N.to_nat slot) (d_h d11) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist4); h_n := hnv |}),
    forall (PWi11 : nth (N.to_nat slot) (pws c11) 0 = pv),
    forall (RTI : 0 <= zs_total_in (zr_strm zr) < 2 ^ 64),
    forall (RTO : 0 <= zs_total_out (zr_strm zr) < 2 ^ 64),
    forall (RAD : 0 <= zs_adler (zr_strm zr) < 2 ^ 64),
    forall (RDT : - 2 ^ 31 <= zs_data_type (zr_strm zr) < 2 ^ 31),
    forall (st12 : PStateA),
    forall (RNG12 : ExecF.footprint),
    forall (FPLE12 : AFpZone.fpk (ac_L F) RNG11 RNG12),
    forall (cq0 cq1 cq2 cq3 cq4 cq5 cq6 cq7 cq8 cq9 cq10 cq11 cq12 cq13 cq14 : word),
    forall (FR12 : bvmap 5 word),
    forall (fc12 : bv 32),
    forall (m12 : mem),
    forall (FRM12 : frm0 fc12),
    let d12 : DS := note_siteA_r2.vnote_dA true (DslBytes.s "  tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ DslBytes.s " tout=" ++ udecZ (zs_total_out (zr_strm zr)) ++ DslBytes.s " adler=" ++ hex8 (zs_adler (zr_strm zr)) ++ DslBytes.s " dtype=" ++ sdecZ (zs_data_type (zr_strm zr)) ++ nl) d11 in
    let c12 : vmc := U_vnote.vnote_vmc 1 c11 (DslBytes.s "  tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ DslBytes.s " tout=" ++ udecZ (zs_total_out (zr_strm zr)) ++ DslBytes.s " adler=" ++ hex8 (zs_adler (zr_strm zr)) ++ DslBytes.s " dtype=" ++ sdecZ (zs_data_type (zr_strm zr)) ++ nl) (U_vnote.vnote_emitted c11 (zlength (DslBytes.s "  tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ DslBytes.s " tout=" ++ udecZ (zs_total_out (zr_strm zr)) ++ DslBytes.s " adler=" ++ hex8 (zs_adler (zr_strm zr)) ++ DslBytes.s " dtype=" ++ sdecZ (zs_data_type (zr_strm zr)) ++ nl))) in
    forall (PR1112 : presFA AI F (winVA F) m11 m12),
    forall (MU12 : munch (note_siteA_r2.noteWA F (ac_sp F)) m11 m12),
    forall (WM12 : wmono psegs m11 m12),
    forall (MF012 : ArmKit25A.mf 6 d d12),
    forall (OB12 : d_out_bytes d12 + 239 < 2 ^ 63),
    forall (FP12 : fpA F RNG12),
    forall (PSL12 : pslotsA F m12),
    forall (PSC12 : pscratchA F m12),
    forall (LA12 LBL12 : list (aptrA * Z * Z)),
    forall (errv12 : word),
    forall (MO12 : A_minvA.MemInvAo LIBA HPA AI glob_shzA F RNG12 d12 st12 m12 c12 LA12 LBL12 errv12),
    forall (DH12 : d_h d12 = d_h d9),
    forall (NTH12 : nth (N.to_nat slot) (d_h d12) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist4); h_n := hnv |}),
    forall (PWi12 : nth (N.to_nat slot) (pws c12) 0 = pv),
    forall (As12 ns12 : Z),
    forall (EPV12 : pv = As12 + 16),
    forall (SBSZ12 : 16 + 112 <= ns12),
    forall (ma : Z),
    forall (MSG12 : rw_cells psegs m12 (pv + 48) [C8 (wz ma)]),
    forall (PV0' : 0 < pv),
    forall (PV8' : pv mod 8 = 0),
    forall (SHZ12 : shz0 psegs m12 pv 112),
    forall (RQ48 : ExecF.rng RNG12 (pv + 48) 8),
    forall (RS48 : ExecF.rng RNG12 (shadow_of (pv + 48)) 1),
    forall (MSGN : zs_msg (zr_strm zr) = MSG_NULL -> ma = 0),
    forall (MSGT : zs_msg (zr_strm zr) <> MSG_NULL -> 0 < ma /\ A_notemsgS.msg_strA m12 ma (ZApiMisc.zmsg (zs_msg (zr_strm zr)))),
    ImplA.implMDA RNG12 ((ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr);;; ZArmsGen.report_ihdr psa_so set_so_psa (DslBytes.s "hdr");;; ZArmsD.keepD (amallocD RESV) afreeD K_RAW (zr_output zr);;; ret (if (zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END) then DSL_OK else DSL_LIBERR)) d12) st12 (fun (r : Z * DS) (s' : PStateA) (RNG' : ExecF.footprint) (ms' : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 20) r.1 r.2) s' (fun (r0 : unit * DS) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'0 : machine_state) => AFpZone.fpk (ac_L F) RNG RNG'0 /\ arm_postA LIBA HPA AI glob_shzA F 20 d m (wz (ac_gp F)) (wz RATP_A) s0 r0 s'0 RNG'0 ms'0) ms') (MS (mkR (wz AU_A20_walk2.AU20_RET_NC) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) cq0 cq1 cq2 s0 (wz (ac_sp F)) cq3 cq4 cq5 cq6 cq7 cq8 cq9 cq10 (wz pv) (wz (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385)) (wz ((Z.shiftr (pv + 24) 3) + SHB)) (wz (zlength (zr_output zr))) (wz (zr_rc zr)) (wz (shadow_of (ac_fr F))) (wz (zlength inb)) (wz match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end) (wz (V_A F)) (wz (V_A F + 576)) cq11 cq12 cq13 cq14) FR12 (wz AU_A20_walk2.AU20_RET_NC) fc12 None m12 (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 m AOK ES1 S1T c ROOM0 PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ SMF3x VIM VAB SMF0 SMF32 AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ist d2 RNG2 m2 c2 pv HSK PVP SLT HNR NTH2 PWS2 TOP w2 HW2 FPK2 LA2 LBL2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 BK12 BT12 BK22 BT22 BK12' BK22' m3 WM3 H360 inb d3 RNG3 m4 c3 EH3 EA3 ILEN PR23 WM4 FPK23 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 c7 dC PR67 WM7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf WM47 DVB LA7 IB17 IB27 IB37 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi Asb ksb LA07 r17 r27 r37 r47 B27 B37 B47 Epi Hni PVP7 PV87 PVT7 BKs B1s BTs AR IL FLR kf KF mZ WMz m8 MU8Z WM78 WM8Z LWfile LWbuf DIC PR78 BT17 BK17 ELA7 DSI FLB RMC OPR ILZ ist4 zr hd4 d4 RNG4 FPK4 m9 nb RCR ED5 AN5 NBF NBND d9 PRZ9 CNS OLN OBY WF9 IB19 IB29 IB39 DH9 NTH9i Asb9 ksb9 Epi9 Hni9 CLs S1609 S2329 SCB2' CTXK PC3 PCC PC9 OB9 WBR EWB RNG10 FPLE10 m10 d10 c10 PR910 WM10 Z136 Z144 Z152 PRA10 LA10 IB110 IB210 IB310 IN2B HFK2 FKL1 FKL2 DVB2 OWN CAPB LOUT BYO10 SO10 LA010 t1' t2' t3' t4' E1' E3' E4' BT2x BK2x ELA10 OB10 RNG11 FPLE11 m11 d11 c11 PR1011 MU11 WM11 PC10 PC11 OB11 DH11 NTH11 PWi11 RTI RTO RAD RDT st12 RNG12 FPLE12 cq0 cq1 cq2 cq3 cq4 cq5 cq6 cq7 cq8 cq9 cq10 cq11 cq12 cq13 cq14 FR12 fc12 m12 FRM12 d12 c12 PR1112 MU12 WM12 MF012 OB12 FP12 PSL12 PSC12 LA12 LBL12 errv12 MO12 DH12 NTH12 PWi12 As12 ns12 EPV12 SBSZ12 ma MSG12 PV0' PV8' SHZ12 RQ48 RS48 MSGN MSGT.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
        (* ==== target_run+0x16cc: note_msg(V, s) (the AU A_notemsgS site) ==== *)
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
        eapply (AU_A20_walk2.au20_cm FR12 fc12 (ac_sp F) (V_A F)
                  _ RNG12 m12 AU_A20_walk2.AU20_RET_NC AU_A20_walk2.AU20_RET_NM AddrAU.f_note_msg); [right; reflexivity|].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (NMSG F RNG12 _ st12 m12 c12 LA12 LBL12 errv12 (zr_strm zr) pv ma (ac_sp F));
            [ exact AOKs | exact FP12 | exact MO12
            | first [exact SMF0 | exact SMF3x | exact SMF32] | first [exact SMF3x | exact SMF0 | exact SMF32]
            | clear - LOS; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A in *; lia
            | apply Z.le_refl
            | clear - A32; Z.div_mod_to_equations; lia
            | exact MSG12 | clear - PV8'; Z.div_mod_to_equations; lia | clear - PV0'; lia
            | left; clear - Epi Hni BTs ALO; lia | clear - Epi Hni BTs AR; lia
            | exact (AU_A16_proof.shz0_at48A m12 pv PV8' ltac:(clear - PV0'; lia) SHZ12)
            | exact RQ48 | exact RS48
            | exact MSGN | exact MSGT
            | exact OB12 | exact FRM12 ]. }
        cbv beta. intros [[] d13] st13 RNG13 ms13 (FPLE13 & PO13).
        (* ---- back from note_msg (+0x16d8): the invariant and the frame at m13 ---- *)
        exact (p20cutB F RNG d s s0 m AOK ES1 S1T c ROOM0 PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ SMF3x VIM VAB SMF0 SMF32 AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ist d2 RNG2 m2 c2 pv HSK PVP SLT HNR NTH2 PWS2 TOP w2 HW2 FPK2 LA2 LBL2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 BK12 BT12 BK22 BT22 BK12' BK22' m3 WM3 H360 inb d3 RNG3 m4 c3 EH3 EA3 ILEN PR23 WM4 FPK23 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 PR67 WM7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf WM47 DVB LA7 IB17 IB27 IB37 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi Asb ksb LA07 r17 r27 r37 r47 B27 B37 B47 Epi Hni PVP7 PV87 PVT7 BKs B1s BTs AR IL FLR kf KF mZ WMz m8 MU8Z WM78 WM8Z LWfile LWbuf DIC PR78 BT17 BK17 ELA7 DSI FLB RMC OPR ILZ ist4 zr hd4 d4 RNG4 FPK4 m9 nb RCR ED5 AN5 NBF NBND PRZ9 CNS OLN OBY WF9 IB19 IB29 IB39 DH9 NTH9i Asb9 ksb9 Epi9 Hni9 CLs S1609 S2329 SCB2' CTXK PC3 PCC PC9 OB9 WBR EWB RNG10 FPLE10 m10 PR910 WM10 Z136 Z144 Z152 PRA10 LA10 IB110 IB210 IB310 IN2B HFK2 FKL1 FKL2 DVB2 OWN CAPB LOUT BYO10 SO10 LA010 t1' t2' t3' t4' E1' E3' E4' BT2x BK2x ELA10 OB10 RNG11 FPLE11 m11 PR1011 MU11 WM11 PC10 PC11 OB11 DH11 NTH11 PWi11 RTI RTO RAD RDT RNG12 FPLE12 m12 PR1112 MU12 WM12 MF012 OB12 FP12 PSL12 PSC12 LA12 LBL12 errv12 DH12 NTH12 PWi12 As12 ns12 EPV12 SBSZ12 ma PV0' PV8' MSGN MSGT d13 st13 RNG13 ms13 FPLE13 PO13).
  Qed.

  (**               (Qed cut of push_A_r2,          's mkcutAU2): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma p20cutR :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (s0 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (ES1 : ac_s1 F = ac_sp F),
    forall (S1T : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (c : vmc),
    forall (ROOM0 : arm_room d),
    forall (PRG : 0 < zlength (d_prog d)),
    forall (ARS : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (LOS : ac_lo F + 131072 <= ac_sp F),
    forall (SPAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (STOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (cfk : Z),
    forall (INFK : In {| AU_A15_exit.TK.AB.ab_kind := ABase.ABFake cfk; AU_A15_exit.TK.AB.ab_addr := ac_fr F; AU_A15_exit.TK.AB.ab_size := AFake_iface.fk_fsize cfk |} (ac_fk F)),
    forall (VSZ : A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize cfk),
    forall (SMF3x : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (VIM : AddrAU.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SMF32 : sm_free2A (ac_L F) (ac_fk F) 3),
    forall (AOKs : actx_siteA F),
    forall (LA : list (aptrA * Z * Z)),
    forall (V : VAT psegs m (V_A F) c),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (SCB1 : ASpFrame.A_SCI_BASE + 1192 = AddrAU.d_sc_in),
    forall (SCB2 : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (SCB3 : ASpFrame.A_SCD_BASE + 1240 = AddrAU.d_sc_dict),
    forall (SCB4 : ASpFrame.A_SCW_BASE + 1264 = AddrAU.d_sc_win),
    forall (T1 : zt_in_ok (d_t d) = true),
    forall (T2 : zt_out_ok (d_t d) = true),
    forall (T3 : zt_dict_ok (d_t d) = true),
    forall (T4 : zt_win_ok (d_t d) = true),
    forall (LA0 : list (aptrA * Z * Z)),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (ELA : LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (C4 : rw_cells psegs m AddrAU.d_sc_win [C8 (wz (A4 + 16))]),
    forall (BK1 : AddrAU.img_hi <= A1 /\ A1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A1 /\ A1 + 8208 <= ATOP),
    forall (BT1 : A1 + 8208 <= ATOP),
    forall (BK2 : AddrAU.img_hi <= A2 /\ A2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A2 /\ A2 + 16400 <= ATOP),
    forall (BT2 : A2 + 16400 <= ATOP),
    forall (BK1' : AddrAU.img_hi <= A1),
    forall (BK2' : AddrAU.img_hi <= A2),
    forall (m1 : mem),
    forall (WM1 : wmono psegs m m1),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    forall (d2 : DS),
    forall (RNG2 : ExecF.footprint),
    forall (m2 : mem),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (HSK : ac_sp F + 504 <> 0 -> m2 (wa (shadow_of (ac_sp F + 504))) = m1 (wa (shadow_of (ac_sp F + 504))) /\ (wview psegs m1 (wa (shadow_of (ac_sp F + 504))) <> None -> wview psegs m2 (wa (shadow_of (ac_sp F + 504))) <> None)),
    forall (PVP : 0 < pv < 2 ^ 64),
    forall (SLT : (slot < 16)%N),
    forall (HNR : 0 <= hnv < 2 ^ 64),
    forall (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWS2 : nthN slot (pws c2) 0 = pv),
    forall (TOP : ac_s1 F + 536 <= 2 ^ 47),
    forall (w2 : word),
    forall (HW2 : w2 = wz hnv),
    forall (FPK2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (LA2 LBL2 : list (aptrA * Z * Z)),
    forall (IB12 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F),
    forall (IB32 : ac_pay F + zlength (d_prog d2) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (T12 : zt_in_ok (d_t d2) = true),
    forall (T22 : zt_out_ok (d_t d2) = true),
    forall (T32 : zt_dict_ok (d_t d2) = true),
    forall (T42 : zt_win_ok (d_t d2) = true),
    forall (LA02 : list (aptrA * Z * Z)),
    forall (r1 r2 r3 r4 : aptrA),
    forall (B1 B2 B3 B4 : Z),
    forall (ELA2 : LA2 = LA02 ++ [(r4, B4, 32784); (r3, B3, 32784); (r2, B2, 16400); (r1, B1, 8208)]),
    forall (BK12 : AddrAU.img_hi <= B1 /\ B1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B1 /\ B1 + 8208 <= ATOP),
    forall (BT12 : B1 + 8208 <= ATOP),
    forall (BK22 : AddrAU.img_hi <= B2 /\ B2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B2 /\ B2 + 16400 <= ATOP),
    forall (BT22 : B2 + 16400 <= ATOP),
    forall (BK12' : AddrAU.img_hi <= B1),
    forall (BK22' : AddrAU.img_hi <= B2),
    forall (m3 : mem),
    forall (WM3 : wmono psegs m2 m3),
    forall (H360 : rw_cells psegs m3 (ac_sp F + 360) [C8 (wz (Z.of_N 20))]),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (RNG3 : ExecF.footprint),
    forall (m4 : mem),
    forall (c3 : vmc),
    forall (EH3 : mv_h c3 = mv_h c2),
    forall (EA3 : mv_arena c3 = mv_arena c2),
    forall (ILEN : zlength inb <= Z.of_N (stage_siteAo_r2.scr_capA 0)),
    forall (PR23 : presFA AI F (winVA F) m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (FPK23 : AFpZone.fpk (ac_L F) RNG2 RNG3),
    forall (KP3 : d_prog d3 = d_prog d2),
    forall (PRG3 : 0 < zlength (d_prog d3)),
    forall (m5 : mem),
    forall (PR45 : presFA AI F (winVA F) m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (PRG5 : 0 < zlength (d_prog (A_hsiteS.u8DA d3).2)),
    forall (m6 : mem),
    forall (PR56 : presFA AI F (winVA F) m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (PRG6 : 0 < zlength (d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2)),
    forall (m7 : mem),
    let c7 : vmc := set_pc (set_pc (set_pc c3 (U_u8.u8_pc c3)) (U_u8.u8_pc (set_pc c3 (U_u8.u8_pc c3)))) (U_u8.u8_pc (set_pc (set_pc c3 (U_u8.u8_pc c3)) (U_u8.u8_pc (set_pc c3 (U_u8.u8_pc c3))))) in
    let dC : DS := (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 in
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    forall (WM7 : wmono psegs m6 m7),
    forall (KHA : d_h (A_hsiteS.u8DA d3).2 = d_h d3),
    forall (KTA : d_t (A_hsiteS.u8DA d3).2 = d_t d3),
    forall (KNA : d_alloc_n (A_hsiteS.u8DA d3).2 = d_alloc_n d3),
    forall (KPA : d_prog (A_hsiteS.u8DA d3).2 = d_prog d3),
    forall (KBA : d_blocks (A_hsiteS.u8DA d3).2 = d_blocks d3),
    forall (KHB : d_h (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_h (A_hsiteS.u8DA d3).2),
    forall (KTB : d_t (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_t (A_hsiteS.u8DA d3).2),
    forall (KNB : d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_alloc_n (A_hsiteS.u8DA d3).2),
    forall (KPB : d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_prog (A_hsiteS.u8DA d3).2),
    forall (KBB : d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_blocks (A_hsiteS.u8DA d3).2),
    forall (KHC : d_h dC = d_h (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KTC : d_t dC = d_t (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KNC : d_alloc_n dC = d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KPC : d_prog dC = d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KBC : d_blocks dC = d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (LOR : 0 <= (A_hsiteS.u8DA d3).1 < 256),
    forall (HIR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1 < 256),
    forall (BBR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 < 256),
    forall (VT : V_A F + A_V_SIZE <= ATOP),
    forall (NWs : forall a : Z, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a),
    forall (NWf : forall a : Z, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a),
    forall (WM47 : wmono psegs m4 m7),
    forall (DVB : B1 + 8208 <= ac_fr F \/ ac_fr F + AFake_iface.fk_fsize cfk <= B1),
    forall (LA7 : list (aptrA * Z * Z)),
    forall (IB17 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB27 : ac_cfg F + zlength (d_cfg dC) <= ac_pay F),
    forall (IB37 : ac_pay F + zlength (d_prog dC) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (LEN47 : (4 <= length LA7)%nat),
    forall (HL167 : length (d_h dC) = 16%nat),
    forall (PL167 : length (pws c7) = 16%nat),
    forall (KH3 : d_h d3 = d_h d2),
    forall (KT3 : d_t d3 = d_t d2),
    forall (KB3 : d_blocks d3 = d_blocks d2),
    forall (KN3 : d_alloc_n d3 = d_alloc_n d2),
    forall (NTHC : nthN slot (d_h dC) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWS3 : nthN slot (pws c3) 0 = pv),
    forall (PWS7 : nthN slot (pws c7) 0 = pv),
    forall (SLTi : (N.to_nat slot < 16)%nat),
    forall (NTHi : nth (N.to_nat slot) (d_h dC) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWi : nth (N.to_nat slot) (pws c7) 0 = pv),
    forall (Asb ksb : Z),
    forall (LA07 : list (aptrA * Z * Z)),
    forall (r17 r27 r37 r47 : aptrA),
    forall (B27 B37 B47 : Z),
    forall (Epi : pv = Asb + 16),
    forall (Hni : 16 + 112 <= ksb),
    forall (PVP7 : 0 < pv),
    forall (PV87 : pv mod 8 = 0),
    forall (PVT7 : pv + 2 ^ 8 <= 2 ^ 64),
    forall (BKs : AddrAU.img_hi <= Asb /\ Asb + ksb <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Asb /\ Asb + ksb <= ATOP),
    forall (B1s : 1 <= ksb),
    forall (BTs : Asb + ksb <= ATOP),
    forall (AR : (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN) <= ATOP <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX)),
    forall (IL : Z.of_nat (length inb) <= 8192),
    forall (FLR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 < 5),
    forall (kf : Z),
    forall (KF : kf = 0 \/ 1 <= kf <= 7 /\ (AU_A20_walk1.AU20_FLUSHES + 4 * ((A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5)) mod 8 + 3 < kf),
    forall (mZ : mem),
    forall (WMz : wmono psegs m7 mZ),
    forall (m8 : mem),
    forall (MU8Z : munch [(ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] m8 mZ),
    forall (WM78 : wmono psegs m7 m8),
    forall (WM8Z : wmono psegs m8 mZ),
    forall (LWfile : AsanLawsA_r2.aci_file_lawA_r2 AI),
    forall (LWbuf : AsanLawsA_r2.aci_buf_lawA_r2 AI),
    forall (DIC : dinv (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2),
    forall (PR78 : presFA AI F (winVA F) m7 m8),
    forall (BT17 : B1 + 8208 <= ATOP),
    forall (BK17 : AddrAU.img_hi <= B1 /\ B1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B1 /\ B1 + 8208 <= ATOP),
    forall (ELA7 : LA7 = LA07 ++ [(r47, B47, 32784); (r37, B37, 32784); (r27, B27, 16400); (r17, B1, 8208)]),
    forall (DSI : Asb + ksb <= B1 \/ B1 + 8208 <= Asb),
    forall (FLB : Z_NO_FLUSH <= match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end <= Z_TREES),
    forall (RMC : d_alloc_n dC + inflate_push_siteA_r2.ZIF_TICKS_A_r2 < 2 ^ 31),
    forall (OPR : 0 <= B2 + 16 < 2 ^ 64),
    forall (ILZ : zlength inb <= 8192),
    forall (ist4 : inflate_state),
    forall (zr : ZRet),
    forall (hd4 : gz_header),
    forall (d4 : DS),
    forall (RNG4 : ExecF.footprint),
    forall (FPK4 : AFpZone.fpk (ac_L F) RNG3 RNG4),
    forall (m9 : mem),
    forall (nb : list (N * (aptrA * Z))),
    forall (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31),
    forall (ED5 : d4 = sd_alloc_n (sd_blocks dC (nb ++ d_blocks dC)) (d_alloc_n d4)),
    forall (AN5 : d_alloc_n dC <= d_alloc_n d4 <= d_alloc_n dC + inflate_push_siteA_r2.ZIF_TICKS_A_r2),
    forall (NBF : forall b : N, In b (map fst nb) -> d_alloc_n dC <= Z.of_N b < d_alloc_n d4),
    forall (NBND : List.NoDup (map fst nb)),
    let d9 : DS := A_refileIS.refile_iA (A_refileIPS.hput_syncA d4 (is_head ist) hd4) slot (zr_strm zr) ist4 hnv in
    forall (PRZ9 : presFA AI F (winVA F) mZ m9),
    forall (CNS : -4 <= zr_consumed zr <= zlength inb),
    forall (OLN : zlength (zr_output zr) <= ((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385),
    forall (OBY : Forall (fun b : Z => 0 <= b < 256) (zr_output zr)),
    forall (WF9 : vm_wf d9),
    forall (IB19 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB29 : ac_cfg F + zlength (d_cfg d9) <= ac_pay F),
    forall (IB39 : ac_pay F + zlength (d_prog d9) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (DH9 : d_h (A_refileIPS.hput_syncA d4 (is_head ist) hd4) = d_h dC),
    forall (NTH9i : nth (N.to_nat slot) (d_h d9) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist4); h_n := hnv |}),
    forall (Asb9 ksb9 : Z),
    forall (Epi9 : pv = Asb9 + 16),
    forall (Hni9 : 16 + 112 <= ksb9),
    forall (CLs : forall A k : Z, ac_sp F <= A -> A + k <= ac_sp F + 536 -> forall a : Z, A <= a < A + k -> aclientA AI F (winVA F) a),
    forall (S1609 : rw_cells psegs m9 (ac_sp F + 160) [C8 (wz ((Z.shiftr (pv + 32) 3) + SHB)); C8 (wz ((Z.shiftr (pv + 8) 3) + SHB))]),
    forall (S2329 : rw_cells psegs m9 (ac_sp F + 232) [C8 (wz (pv + 32))]),
    forall (SCB2' : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (CTXK : forall RNGx : ExecF.footprint, ExecF.rng RNGx (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F) -> ExecF.rng RNGx AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> AU_A20_walk2.au20_ctx2 RNGx (ac_sp F) ASpFrame.A_SCO_BASE (B2 + 16)),
    forall (PC3 : d_pc d3 <= d_fe d3),
    forall (PCC : d_pc dC <= d_fe dC),
    forall (PC9 : d_pc d9 <= d_fe d9),
    forall (OB9 : d_out_bytes d9 + 239 < 2 ^ 63),
    forall (WBR : - 2 ^ 31 <= WB_OF hnv < 2 ^ 31),
    forall (EWB : hnv mod 256 - 64 = WB_OF hnv),
    forall (st10 : PStateA),
    forall (RNG10 : ExecF.footprint),
    forall (FPLE10 : AFpZone.fpk (ac_L F) RNG4 RNG10),
    forall (nq0 nq1 nq2 nq3 nq4 nq5 nq6 nq7 nq8 nq9 nq10 nq11 nq12 nq13 nq14 : word),
    forall (FR10 : bvmap 5 word),
    forall (fc10 : bv 32),
    forall (m10 : mem),
    forall (FRM10 : frm0 fc10),
    let d10 : DS := (tt, note_siteA_r2.vnote_dA true (DslBytes.s "inf_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl) d9).2 in
    let c10 : vmc := U_vnote.vnote_vmc 1 c7 (DslBytes.s "inf_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl) (U_vnote.vnote_emitted c7 (zlength (DslBytes.s "inf_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl))) in
    forall (MC10 : MemInvAc LIBA HPA AI glob_shzA F RNG10 d10 st10 m10 c10),
    forall (PR910 : presFA AI F (winVA F) m9 m10),
    forall (WM10 : wmono psegs m9 m10),
    forall (Z136 : rw_cells psegs mZ (ac_sp F + 136) [C8 (wz ((Z.shiftr pv 3) + SHB))]),
    forall (Z144 : rw_cells psegs mZ (ac_sp F + 136 + 8) [C8 (wz (pv + 24))]),
    forall (Z152 : rw_cells psegs mZ (ac_sp F + 136 + 16) [C8 (wz (pv + 8))]),
    forall (PSL10 : pslotsA F m10),
    forall (PSC10 : pscratchA F m10),
    forall (PRA10 : presFA AI F (winArmA F) m m10),
    forall (LA10 : list (aptrA * Z * Z)),
    forall (IB110 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB210 : ac_cfg F + zlength (d_cfg d10) <= ac_pay F),
    forall (IB310 : ac_pay F + zlength (d_prog d10) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (MI10 : mem_inv psegs m10),
    forall (FP10 : fpA F RNG10),
    forall (FSTK10 : ExecF.rng RNG10 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FIMG10 : ExecF.rng RNG10 AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)),
    forall (IN2B : In {| AU_A15_exit.TK.AB.ab_kind := ABase.ABHeap r2; AU_A15_exit.TK.AB.ab_addr := B2; AU_A15_exit.TK.AB.ab_size := 16400 |} (A_minvA.LBa F LA2 LBL2)),
    forall (HFK2 : B2 + 16400 <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= B2),
    forall (FKL1 : ABase.AIMG_HI <= ABase.al_fake (ac_L F)),
    forall (FKL2 : ABase.al_fake (ac_L F) + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) <= ATOP),
    forall (DVB2 : B2 + 16400 <= ac_fr F \/ ac_fr F + AFake_iface.fk_fsize cfk <= B2),
    forall (OWN : forall A k : Z, B2 <= A -> A + k <= B2 + 16400 -> forall x : Z, A <= x < A + k -> outside (note_siteA_r2.noteWA F (ac_sp F)) x),
    forall (CAPB : 0 <= ((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385 <= 16384),
    forall (LOUT : Z.of_nat (length (to_bytes (zr_output zr))) = zlength (zr_output zr)),
    forall (BYO10 : bytes_at psegs m10 (B2 + 16) (to_bytes (zr_output zr))),
    forall (SO10 : rw_cells psegs m10 AddrAU.d_sc_out [C8 (wz (B2 + 16))]),
    forall (LA010 : list (aptrA * Z * Z)),
    forall (t1' t2' t3' t4' : aptrA),
    forall (E1' E3' E4' : Z),
    forall (BT2x : B2 + 16400 <= ATOP),
    forall (BK2x : AddrAU.img_hi <= B2 /\ B2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B2 /\ B2 + 16400 <= ATOP),
    forall (ELA10 : LA10 = LA010 ++ [(t4', E4', 32784); (t3', E3', 32784); (t2', B2, 16400); (t1', E1', 8208)]),
    forall (RDO : ExecF.rng RNG10 (B2 + 16) 16384),
    forall (WDO : CalleeF6a.win_shad_rng RNG10 (B2 + 16) 16384),
    forall (SZP10 : shz psegs m10 (B2 + 16) (zlength (zr_output zr))),
    forall (MF010 : ArmKit25A.mf 4 d d10),
    forall (OB10 : d_out_bytes d10 + 239 < 2 ^ 63),
    ImplA.implMDA RNG10 ((zreport psa_so set_so_psa (DslBytes.s "inf_push") (zr_rc zr) (zr_output zr);;; ZArmsGen.note_counters psa_so set_so_psa (zr_strm zr);;; ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr);;; ZArmsGen.report_ihdr psa_so set_so_psa (DslBytes.s "hdr");;; ZArmsD.keepD (amallocD RESV) afreeD K_RAW (zr_output zr);;; ret (if (zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END) then DSL_OK else DSL_LIBERR)) (note_siteA_r2.vnote_dA true (DslBytes.s "inf_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl) d9)) st10 (fun (r : Z * DS) (s' : PStateA) (RNG' : ExecF.footprint) (ms' : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 20) r.1 r.2) s' (fun (r0 : unit * DS) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'0 : machine_state) => AFpZone.fpk (ac_L F) RNG RNG'0 /\ arm_postA LIBA HPA AI glob_shzA F 20 d m (wz (ac_gp F)) (wz RATP_A) s0 r0 s'0 RNG'0 ms'0) ms') (MS (mkR (wz AU_A20_walk2.AU20_RET_N1) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) nq0 nq1 nq2 s0 (wz (ac_sp F)) nq3 nq4 nq5 nq6 nq7 nq8 nq9 nq10 (wz pv) (wz (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385)) (wz ((Z.shiftr (pv + 24) 3) + SHB)) (wz (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385 - (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385 - zlength (zr_output zr)))) (wz (zr_rc zr)) (wz (shadow_of (ac_fr F))) (wz (zlength inb)) (wz match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end) (wz (V_A F)) (wz (V_A F + 576)) nq11 nq12 nq13 nq14) FR10 (wz AU_A20_walk2.AU20_RET_N1) fc10 None m10 (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 m AOK ES1 S1T c ROOM0 PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ SMF3x VIM VAB SMF0 SMF32 AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ist d2 RNG2 m2 c2 pv HSK PVP SLT HNR NTH2 PWS2 TOP w2 HW2 FPK2 LA2 LBL2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 BK12 BT12 BK22 BT22 BK12' BK22' m3 WM3 H360 inb d3 RNG3 m4 c3 EH3 EA3 ILEN PR23 WM4 FPK23 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 c7 dC PR67 WM7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf WM47 DVB LA7 IB17 IB27 IB37 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi Asb ksb LA07 r17 r27 r37 r47 B27 B37 B47 Epi Hni PVP7 PV87 PVT7 BKs B1s BTs AR IL FLR kf KF mZ WMz m8 MU8Z WM78 WM8Z LWfile LWbuf DIC PR78 BT17 BK17 ELA7 DSI FLB RMC OPR ILZ ist4 zr hd4 d4 RNG4 FPK4 m9 nb RCR ED5 AN5 NBF NBND d9 PRZ9 CNS OLN OBY WF9 IB19 IB29 IB39 DH9 NTH9i Asb9 ksb9 Epi9 Hni9 CLs S1609 S2329 SCB2' CTXK PC3 PCC PC9 OB9 WBR EWB st10 RNG10 FPLE10 nq0 nq1 nq2 nq3 nq4 nq5 nq6 nq7 nq8 nq9 nq10 nq11 nq12 nq13 nq14 FR10 fc10 m10 FRM10 d10 c10 MC10 PR910 WM10 Z136 Z144 Z152 PSL10 PSC10 PRA10 LA10 IB110 IB210 IB310 MI10 FP10 FSTK10 FIMG10 IN2B HFK2 FKL1 FKL2 DVB2 OWN CAPB LOUT BYO10 SO10 LA010 t1' t2' t3' t4' E1' E3' E4' BT2x BK2x ELA10 RDO WDO SZP10 MF010 OB10.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
        (* ==== target_run+0x16a0: dsl_report(V, "inf_push", rc, sc_out, produced) (the AU report site) ==== *)
        pose proof (CTXK RNG10 FSTK10 FIMG10) as CTX10.
        destruct (scio_slotA F m10 PSL10) as (SL42410 & _). rewrite ES1 in SL42410.
        match goal with |- context [wz (?c - (?c - ?l))] => replace (c - (c - l)) with l by ring end.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
        eapply (AU_A20_walk2.au20_n1 FR10 fc10 (ac_sp F) (V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE
                  (B2 + 16) _ RNG10 m10); [exact CTX10| exact MI10| exact SL42410| rewrite SCB2; exact SO10|].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (report_siteGP_r2 F RNG10 d10 st10 m10 c10 (DslBytes.s "inf_push") (zr_output zr) AU_A20_walk2.AU20_W_push (B2 + 16)
                    (zr_rc zr) (ac_sp F) (wz (zr_rc zr))).
          - exact AOKs.
          - exact FP10.
          - exact MC10.
          - first [exact SMF0 | exact SMF3x | exact SMF32].
          - first [exact SMF3x | exact SMF0 | exact SMF32].
          - clear - LOS. unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A in *. lia.
          - apply Z.le_refl.
          - clear - A32. Z.div_mod_to_equations. lia.
          - vm_compute. reflexivity.
          - vm_compute. discriminate.
          - exact RCR.
          - rewrite MState.unsigned_lit_wrap. apply AU_A16_proof.mod64_mod32SD.
          - exact OBY.
          - exact BYO10.
          - exact SZP10.
          - clear - BK22'. lia.
          - clear - BT22 OLN CAPB AR. unfold ZIface.zlength, Prelim.zlength in *. lia.
          - left. clear - BT22 OLN CAPB ALO LOS. unfold ZIface.zlength, Prelim.zlength, ARM_STACK_A in *. lia.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RDO| |];
              clear - OLN CAPB; unfold ZIface.zlength, Prelim.zlength in *; lia.
          - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in WDO.
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact WDO| |];
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
                shadow_of, SHB, nshz; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
              clear - OLN CAPB BK22'; unfold ZIface.zlength, Prelim.zlength in *; Z.div_mod_to_equations; lia.
          - exact OB10.
          - exact FRM10. }
        cbv beta. intros [[] d11] st11 RNG11 ms11 (FPLE11 & PO11).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO11.
        destruct PO11 as (rq0 & rq1 & rq2 & rq3 & rq4 & rq5 & rq6 & rq7 & rq8 & rq9 & rq10 & rq11 & rq12 & rq13 & rq14 & FR11 & fc11 & m11
                          & -> & FRM11 & Ed11 & MC11 & PR1011 & MU11 & WM11 & KP11).
        cbn [snd] in Ed11. subst d11. cbn [fst snd].
        rewrite (MState.ret_pc_even AU_A20_walk2.AU20_RET_REP) by (unfold AU_A20_walk2.AU20_RET_REP; first [lia | reflexivity]).
        match type of MC11 with MemInvAc _ _ _ _ _ _ ?dd _ _ ?cc => set (d11 := dd) in *; set (c11 := cc) in * end.
        (* ---- the meter, the footprint, the frame facts at m11 ---- *)
        assert (PC10 : d_pc d10 <= d_fe d10) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF010).
        assert (MF011 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 5 d d11).
        { replace 5 with (4 + 1) by reflexivity.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans; [exact MF010| | lia| lia].
          subst d11. match goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true ?l d10] =>
            change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l d10)
              with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l d10) end.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_mf; [| exact PC10].
          exact (proj2 (AU_A16_proof.report_line_lenSD (DslBytes.s "inf_push") _ _ ltac:(apply Nat.leb_le; reflexivity))). }
        assert (PC11 : d_pc d11 <= d_fe d11) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF011).
        assert (OB11 : d_out_bytes d11 + 239 < 2^63).
        { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_out_bytes _ _ _ MF011) as X.
          pose proof ROOM0 as (_ & _ & RM3).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RM3. clear - X RM3. lia. }
        assert (FP11 : fpA F RNG11)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG10 RNG11 RNG11 _ st11 m11 _
                      AOKs MC11 FPLE11 FP10).
        pose proof (AU_A21_libF.pslotsA_presFA AI F (winVA F) m10 m11 ES1 TOP NWs PR1011 PSL10) as PSL11.
        pose proof (AU_A21_libF.pscratchA_presFA AI F (winVA F) m10 m11 AOK ES1 TOP NWs NWf PR1011 PSC10) as PSC11.
        (* ---- the slot's stream at m11: its counters (zs_cntA) ---- *)
        destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG11 d11 st11 m11 c11)
                    MC11) as (LA11 & LBL11 & errv11 & MO11).
        pose proof MO11 as (_ & _ & _ & _ & _ & HP11 & LR11 & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI11 & _).
        destruct LR11 as (HA11 & LX11). pose proof LX11 as (_ & (_ & SLOTS11) & _).
        assert (DH11 : d_h d11 = d_h d9).
        { subst d11 d10. cbn [snd].
          match goal with |- d_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true ?l2
                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true ?l1 d9)) = _ =>
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.vnote_d_same true l2
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l1 d9)) as (_ & E2 & _);
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.vnote_d_same true l1 d9) as (_ & E1 & _) end.
          exact (eq_trans E2 E1). }
        assert (NTH11 : nth (N.to_nat slot) (d_h d11) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist4); h_n := hnv |})
          by (rewrite DH11; exact NTH9i).
        assert (PWi11 : nth (N.to_nat slot) (pws c11) 0 = pv) by exact PWi.
        pose proof (SLOTS11 (N.to_nat slot) SLTi) as SR11. unfold LibRepA.slot_repA in SR11. rewrite NTH11, PWi11 in SR11.
        cbn [h_kind h_p h_n LibRepA.kind_ofA] in SR11.
        destruct SR11 as (_ & _ & _ & SRS11).
        unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz, ZiRepA.srep_infA_at_hz in SRS11.
        destruct SRS11 as (ist11' & _ & Sx11 & Wx11 & hx11 & ZS11 & _).
        destruct ZS11 as (_ & _ & _ & _ & CTI & CTO & CDT & CAD & _ & _ & RTI & RTO & RAD & RDT & _).
        assert (ZC11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_counters_siteA_r2.zs_cntA m11 pv (zr_strm zr))
          by exact (conj CTI (conj CTO (conj CDT (conj CAD (conj RTI (conj RTO (conj RAD RDT))))))).
        (* ==== target_run+0x16c0: note_counters(V, s) (the AU site) ==== *)
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
        eapply (AU_A20_walk2.au20_cm FR11 fc11 (ac_sp F) (V_A F)
                  _ RNG11 m11 AU_A20_walk2.AU20_RET_REP AU_A20_walk2.AU20_RET_NC AddrAU.f_note_counters); [left; reflexivity|].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (note_counters_siteA_r2 F RNG11 d11 st11 m11 c11 (zr_strm zr) pv);
            [ exact AOKs | exact FP11 | exact MC11
            | first [exact SMF0 | exact SMF3x | exact SMF32] | first [exact SMF3x | exact SMF0 | exact SMF32]
            | exact ZC11 | exact PV87 | clear - PVP7; lia | clear - Epi Hni BTs ALO; lia
            | exact SLT | right; eexists; rewrite nthN_nth; exact NTH11 | rewrite nthN_nth; exact PWi11
            | exact OB11 | exact FRM11 ]. }
        cbv beta. intros [[] d12] st12 RNG12 ms12 (FPLE12 & PO12).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO12.
        destruct PO12 as (cq0 & cq1 & cq2 & cq3 & cq4 & cq5 & cq6 & cq7 & cq8 & cq9 & cq10 & cq11 & cq12 & cq13 & cq14 & FR12 & fc12 & m12
                          & -> & FRM12 & Ed12 & MC12 & PR1112 & MU12 & WM12 & KP12).
        cbn [snd] in Ed12. subst d12. cbn [fst snd].
        rewrite (MState.ret_pc_even AU_A20_walk2.AU20_RET_NC) by (unfold AU_A20_walk2.AU20_RET_NC; first [lia | reflexivity]).
        cbn [snd] in MC12.
        match type of MC12 with MemInvAc _ _ _ _ _ _ ?dd _ _ ?cc => set (d12 := dd) in *; set (c12 := cc) in * end.
        assert (MF012 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 6 d d12).
        { replace 6 with (5 + 1) by reflexivity.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans; [exact MF011| | lia| lia].
          subst d12. match goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true ?l d11] =>
            change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l d11)
              with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l d11) end.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_mf; [apply cnt_line_len20| exact PC11]. }
        assert (OB12 : d_out_bytes d12 + 239 < 2^63).
        { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_out_bytes _ _ _ MF012) as X.
          pose proof ROOM0 as (_ & _ & RM3).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RM3. clear - X RM3. lia. }
        assert (FP12 : fpA F RNG12)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG11 RNG12 RNG12 _ st12 m12 _
                      AOKs MC12 FPLE12 FP11).
        pose proof (AU_A21_libF.pslotsA_presFA AI F (winVA F) m11 m12 ES1 TOP NWs PR1112 PSL11) as PSL12.
        pose proof (AU_A21_libF.pscratchA_presFA AI F (winVA F) m11 m12 AOK ES1 TOP NWs NWf PR1112 PSC11) as PSC12.
        (* ---- the stream's msg cell at m12: the slot's representation in the reopened invariant (AU_A16 l.803-857) ---- *)
        destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG12 d12 st12 m12 c12)
                    MC12) as (LA12 & LBL12 & errv12 & MO12).
        pose proof MO12 as (_ & _ & _ & _ & _ & HP12 & LR12 & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI12 & _ & _ & _ & _ & _ & _
                            & GLOB12 & _ & _).
        destruct LR12 as (HA12 & LX12). pose proof LX12 as (_ & (_ & SLOTS12) & _).
        assert (DH12 : d_h d12 = d_h d9).
        { rewrite <- DH11. subst d12.
          match goal with |- d_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true ?l d11) = _ =>
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.vnote_d_same true l d11) as (_ & E3 & _) end.
          exact E3. }
        assert (NTH12 : nth (N.to_nat slot) (d_h d12) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist4); h_n := hnv |})
          by (rewrite DH12; exact NTH9i).
        assert (PWi12 : nth (N.to_nat slot) (pws c12) 0 = pv) by exact PWi.
        pose proof (SLOTS12 (N.to_nat slot) SLTi) as SR12. unfold LibRepA.slot_repA in SR12. rewrite NTH12, PWi12 in SR12.
        cbn [h_kind h_p h_n LibRepA.kind_ofA] in SR12.
        destruct SR12 as (_ & _ & ILA12 & SRS12).
        destruct ILA12 as ([[ps12 As12] ns12] & INsblk12 & EPV12 & SBSZ12). unfold ab3_addr, ab3_size in EPV12, SBSZ12.
        cbn [fst snd] in EPV12, SBSZ12.
        assert (INs12 : In (ps12, As12, ns12) (ac_lb F ++ LA12 ++ LBL12))
          by (apply in_or_app; right; apply in_or_app; left; apply A_refileIG.pay_arena_InA; exact INsblk12).
        unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz, ZiRepA.srep_infA_at_hz in SRS12.
        destruct SRS12 as (st12' & _ & S12 & W12 & h12 & ZS12 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (SHZ12 & _ & _)).
        destruct ZS12 as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & ZM & MSG12) & _ & _ & _ & _ & _ & PV0' & PV8' & _).
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m12 ps12 As12 ns12 (pv + 48) 8 HP12
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ INs12)
                    ltac:(clear - EPV12; lia) ltac:(clear - EPV12 SBSZ12; lia) ltac:(lia)) as (_ & _ & RQ48 & RQS48).
        assert (RS48 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG12 (shadow_of (pv + 48)) 1).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in RQS48.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RQS48| |];
            unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PV0' PV8';
            Z.div_mod_to_equations; lia. }
        assert (MSGN : zs_msg (zr_strm zr) = MSG_NULL -> ma = 0).
        { intros E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.zmsg_infA in ZM. rewrite E in ZM.
          destruct ZM as [[_ ->]|[R _]]; [reflexivity| unfold MSG_NULL in R; clear - R; lia]. }
        assert (MSGT : zs_msg (zr_strm zr) <> MSG_NULL ->
                       0 < ma /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.msg_strA m12 ma (ZApiMisc.zmsg (zs_msg (zr_strm zr)))).
        { intros E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.zmsg_infA in ZM.
          destruct ZM as [[X _]|[R IN]]; [contradiction|].
          destruct (MSGB_A m12 _ ma MI12 R IN) as (P0 & K).
          destruct (MSGS m12 MI12 GLOB12 _ ma R IN) as (SZ & AW).
          split; [exact P0| exact (K SZ AW)]. }
        exact (p20cutN F RNG d s s0 m AOK ES1 S1T c ROOM0 PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ SMF3x VIM VAB SMF0 SMF32 AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ist d2 RNG2 m2 c2 pv HSK PVP SLT HNR NTH2 PWS2 TOP w2 HW2 FPK2 LA2 LBL2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 BK12 BT12 BK22 BT22 BK12' BK22' m3 WM3 H360 inb d3 RNG3 m4 c3 EH3 EA3 ILEN PR23 WM4 FPK23 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 PR67 WM7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf WM47 DVB LA7 IB17 IB27 IB37 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi Asb ksb LA07 r17 r27 r37 r47 B27 B37 B47 Epi Hni PVP7 PV87 PVT7 BKs B1s BTs AR IL FLR kf KF mZ WMz m8 MU8Z WM78 WM8Z LWfile LWbuf DIC PR78 BT17 BK17 ELA7 DSI FLB RMC OPR ILZ ist4 zr hd4 d4 RNG4 FPK4 m9 nb RCR ED5 AN5 NBF NBND PRZ9 CNS OLN OBY WF9 IB19 IB29 IB39 DH9 NTH9i Asb9 ksb9 Epi9 Hni9 CLs S1609 S2329 SCB2' CTXK PC3 PCC PC9 OB9 WBR EWB RNG10 FPLE10 m10 PR910 WM10 Z136 Z144 Z152 PRA10 LA10 IB110 IB210 IB310 IN2B HFK2 FKL1 FKL2 DVB2 OWN CAPB LOUT BYO10 SO10 LA010 t1' t2' t3' t4' E1' E3' E4' BT2x BK2x ELA10 OB10 RNG11 FPLE11 m11 PR1011 MU11 WM11 PC10 PC11 OB11 DH11 NTH11 PWi11 RTI RTO RAD RDT st12 RNG12 FPLE12 cq0 cq1 cq2 cq3 cq4 cq5 cq6 cq7 cq8 cq9 cq10 cq11 cq12 cq13 cq14 FR12 fc12 m12 FRM12 PR1112 MU12 WM12 MF012 OB12 FP12 PSL12 PSC12 LA12 LBL12 errv12 MO12 DH12 NTH12 PWi12 As12 ns12 EPV12 SBSZ12 ma MSG12 PV0' PV8' SHZ12 RQ48 RS48 MSGN MSGT).
  Qed.

  (**               (Qed cut of push_A_r2,          's mkcutAU2): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma p20cutA :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (s0 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (ES1 : ac_s1 F = ac_sp F),
    forall (S1T : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (c : vmc),
    forall (ROOM0 : arm_room d),
    forall (PRG : 0 < zlength (d_prog d)),
    forall (ARS : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (LOS : ac_lo F + 131072 <= ac_sp F),
    forall (SPAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (STOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (cfk : Z),
    forall (INFK : In {| AU_A15_exit.TK.AB.ab_kind := ABase.ABFake cfk; AU_A15_exit.TK.AB.ab_addr := ac_fr F; AU_A15_exit.TK.AB.ab_size := AFake_iface.fk_fsize cfk |} (ac_fk F)),
    forall (VSZ : A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize cfk),
    forall (SMF3x : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (VIM : AddrAU.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SMF32 : sm_free2A (ac_L F) (ac_fk F) 3),
    forall (AOKs : actx_siteA F),
    forall (LA : list (aptrA * Z * Z)),
    forall (V : VAT psegs m (V_A F) c),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (SCB1 : ASpFrame.A_SCI_BASE + 1192 = AddrAU.d_sc_in),
    forall (SCB2 : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (SCB3 : ASpFrame.A_SCD_BASE + 1240 = AddrAU.d_sc_dict),
    forall (SCB4 : ASpFrame.A_SCW_BASE + 1264 = AddrAU.d_sc_win),
    forall (T1 : zt_in_ok (d_t d) = true),
    forall (T2 : zt_out_ok (d_t d) = true),
    forall (T3 : zt_dict_ok (d_t d) = true),
    forall (T4 : zt_win_ok (d_t d) = true),
    forall (LA0 : list (aptrA * Z * Z)),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (ELA : LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (C4 : rw_cells psegs m AddrAU.d_sc_win [C8 (wz (A4 + 16))]),
    forall (BK1 : AddrAU.img_hi <= A1 /\ A1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A1 /\ A1 + 8208 <= ATOP),
    forall (BT1 : A1 + 8208 <= ATOP),
    forall (BK2 : AddrAU.img_hi <= A2 /\ A2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A2 /\ A2 + 16400 <= ATOP),
    forall (BT2 : A2 + 16400 <= ATOP),
    forall (BK1' : AddrAU.img_hi <= A1),
    forall (BK2' : AddrAU.img_hi <= A2),
    forall (m1 : mem),
    forall (WM1 : wmono psegs m m1),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    forall (d2 : DS),
    forall (st2 : PStateA),
    forall (RNG2 : ExecF.footprint),
    forall (m2 : mem),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (MF2 : A_ksiteS.mfA 1 d d2),
    forall (HSK : ac_sp F + 504 <> 0 -> m2 (wa (shadow_of (ac_sp F + 504))) = m1 (wa (shadow_of (ac_sp F + 504))) /\ (wview psegs m1 (wa (shadow_of (ac_sp F + 504))) <> None -> wview psegs m2 (wa (shadow_of (ac_sp F + 504))) <> None)),
    forall (PVP : 0 < pv < 2 ^ 64),
    forall (SLT : (slot < 16)%N),
    forall (HNR : 0 <= hnv < 2 ^ 64),
    forall (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWS2 : nthN slot (pws c2) 0 = pv),
    forall (TOP : ac_s1 F + 536 <= 2 ^ 47),
    forall (w2 : word),
    forall (HW2 : w2 = wz hnv),
    forall (FPK2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (LA2 LBL2 : list (aptrA * Z * Z)),
    forall (HP2 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (map to_ablock (ac_lb F ++ LA2 ++ LBL2) ++ ac_fk F) m2),
    forall (IB12 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F),
    forall (IB32 : ac_pay F + zlength (d_prog d2) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (T12 : zt_in_ok (d_t d2) = true),
    forall (T22 : zt_out_ok (d_t d2) = true),
    forall (T32 : zt_dict_ok (d_t d2) = true),
    forall (T42 : zt_win_ok (d_t d2) = true),
    forall (LA02 : list (aptrA * Z * Z)),
    forall (r1 r2 r3 r4 : aptrA),
    forall (B1 B2 B3 B4 : Z),
    forall (ELA2 : LA2 = LA02 ++ [(r4, B4, 32784); (r3, B3, 32784); (r2, B2, 16400); (r1, B1, 8208)]),
    forall (IN2L2 : In (r2, B2, 16400) (ac_lb F ++ LA2 ++ LBL2)),
    forall (BK12 : AddrAU.img_hi <= B1 /\ B1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B1 /\ B1 + 8208 <= ATOP),
    forall (BT12 : B1 + 8208 <= ATOP),
    forall (BK22 : AddrAU.img_hi <= B2 /\ B2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B2 /\ B2 + 16400 <= ATOP),
    forall (BT22 : B2 + 16400 <= ATOP),
    forall (BK12' : AddrAU.img_hi <= B1),
    forall (BK22' : AddrAU.img_hi <= B2),
    forall (m3 : mem),
    forall (WM3 : wmono psegs m2 m3),
    forall (H360 : rw_cells psegs m3 (ac_sp F + 360) [C8 (wz (Z.of_N 20))]),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (RNG3 : ExecF.footprint),
    forall (m4 : mem),
    forall (c3 : vmc),
    forall (EH3 : mv_h c3 = mv_h c2),
    forall (EA3 : mv_arena c3 = mv_arena c2),
    forall (MF23 : A_ksiteS.mfA 0 d2 d3),
    forall (ILEN : zlength inb <= Z.of_N (stage_siteAo_r2.scr_capA 0)),
    forall (PR23 : presFA AI F (winVA F) m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (FPK23 : AFpZone.fpk (ac_L F) RNG2 RNG3),
    forall (KP3 : d_prog d3 = d_prog d2),
    forall (PRG3 : 0 < zlength (d_prog d3)),
    forall (m5 : mem),
    forall (PR45 : presFA AI F (winVA F) m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (PRG5 : 0 < zlength (d_prog (A_hsiteS.u8DA d3).2)),
    forall (m6 : mem),
    forall (PR56 : presFA AI F (winVA F) m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (PRG6 : 0 < zlength (d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2)),
    forall (m7 : mem),
    let c7 : vmc := set_pc (set_pc (set_pc c3 (U_u8.u8_pc c3)) (U_u8.u8_pc (set_pc c3 (U_u8.u8_pc c3)))) (U_u8.u8_pc (set_pc (set_pc c3 (U_u8.u8_pc c3)) (U_u8.u8_pc (set_pc c3 (U_u8.u8_pc c3))))) in
    let dC : DS := (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 in
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    forall (WM7 : wmono psegs m6 m7),
    forall (KHA : d_h (A_hsiteS.u8DA d3).2 = d_h d3),
    forall (KTA : d_t (A_hsiteS.u8DA d3).2 = d_t d3),
    forall (KNA : d_alloc_n (A_hsiteS.u8DA d3).2 = d_alloc_n d3),
    forall (KPA : d_prog (A_hsiteS.u8DA d3).2 = d_prog d3),
    forall (KBA : d_blocks (A_hsiteS.u8DA d3).2 = d_blocks d3),
    forall (KHB : d_h (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_h (A_hsiteS.u8DA d3).2),
    forall (KTB : d_t (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_t (A_hsiteS.u8DA d3).2),
    forall (KNB : d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_alloc_n (A_hsiteS.u8DA d3).2),
    forall (KPB : d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_prog (A_hsiteS.u8DA d3).2),
    forall (KBB : d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_blocks (A_hsiteS.u8DA d3).2),
    forall (KHC : d_h dC = d_h (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KTC : d_t dC = d_t (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KNC : d_alloc_n dC = d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KPC : d_prog dC = d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KBC : d_blocks dC = d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (LOR : 0 <= (A_hsiteS.u8DA d3).1 < 256),
    forall (HIR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1 < 256),
    forall (BBR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 < 256),
    forall (VT : V_A F + A_V_SIZE <= ATOP),
    forall (NWs : forall a : Z, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a),
    forall (NWf : forall a : Z, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a),
    forall (PSL7 : pslotsA F m7),
    forall (PSC7 : pscratchA F m7),
    forall (PRA7 : presFA AI F (winArmA F) m m7),
    forall (WM47 : wmono psegs m4 m7),
    forall (DVB : B1 + 8208 <= ac_fr F \/ ac_fr F + AFake_iface.fk_fsize cfk <= B1),
    forall (LA7 LBL7 : list (aptrA * Z * Z)),
    forall (IB17 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB27 : ac_cfg F + zlength (d_cfg dC) <= ac_pay F),
    forall (IB37 : ac_pay F + zlength (d_prog dC) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (LEN47 : (4 <= length LA7)%nat),
    forall (HL167 : length (d_h dC) = 16%nat),
    forall (PL167 : length (pws c7) = 16%nat),
    forall (KH3 : d_h d3 = d_h d2),
    forall (KT3 : d_t d3 = d_t d2),
    forall (KB3 : d_blocks d3 = d_blocks d2),
    forall (KN3 : d_alloc_n d3 = d_alloc_n d2),
    forall (NTHC : nthN slot (d_h dC) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWS3 : nthN slot (pws c3) 0 = pv),
    forall (PWS7 : nthN slot (pws c7) 0 = pv),
    forall (SLTi : (N.to_nat slot < 16)%nat),
    forall (NTHi : nth (N.to_nat slot) (d_h dC) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWi : nth (N.to_nat slot) (pws c7) 0 = pv),
    forall (Asb ksb : Z),
    forall (LA07 : list (aptrA * Z * Z)),
    forall (r17 r27 r37 r47 : aptrA),
    forall (B27 B37 B47 : Z),
    forall (Epi : pv = Asb + 16),
    forall (Hni : 16 + 112 <= ksb),
    forall (PVP7 : 0 < pv),
    forall (PV87 : pv mod 8 = 0),
    forall (PVT7 : pv + 2 ^ 8 <= 2 ^ 64),
    forall (BKs : AddrAU.img_hi <= Asb /\ Asb + ksb <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Asb /\ Asb + ksb <= ATOP),
    forall (B1s : 1 <= ksb),
    forall (BTs : Asb + ksb <= ATOP),
    forall (AR : (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN) <= ATOP <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX)),
    forall (IL : Z.of_nat (length inb) <= 8192),
    forall (FLR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 < 5),
    forall (kf : Z),
    forall (KF : kf = 0 \/ 1 <= kf <= 7 /\ (AU_A20_walk1.AU20_FLUSHES + 4 * ((A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5)) mod 8 + 3 < kf),
    forall (mZ : mem),
    forall (WMz : wmono psegs m7 mZ),
    forall (SPK' : rw_cells psegs mZ (ac_sp F + 136) [C8 (wz ((Z.shiftr pv 3) + SHB)); C8 (wz (pv + 24)); C8 (wz (pv + 8)); C8 (wz ((Z.shiftr (pv + 32) 3) + SHB)); C8 (wz ((Z.shiftr (pv + 8) 3) + SHB))]),
    forall (S232' : rw_cells psegs mZ (ac_sp F + 232) [C8 (wz (pv + 32))]),
    forall (m8 : mem),
    forall (MU8Z : munch [(ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] m8 mZ),
    forall (WM78 : wmono psegs m7 m8),
    forall (WM8Z : wmono psegs m8 mZ),
    forall (LWfile : AsanLawsA_r2.aci_file_lawA_r2 AI),
    forall (LWbuf : AsanLawsA_r2.aci_buf_lawA_r2 AI),
    forall (DIC : dinv (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2),
    forall (HP8 : AMalloc_iface.AHEAP AI (ac_L F) RNG3 (psa_m st2) (A_minvA.LBa F LA7 LBL7) m8),
    forall (PR78 : presFA AI F (winVA F) m7 m8),
    forall (BT17 : B1 + 8208 <= ATOP),
    forall (BK17 : AddrAU.img_hi <= B1 /\ B1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B1 /\ B1 + 8208 <= ATOP),
    forall (ELA7 : LA7 = LA07 ++ [(r47, B47, 32784); (r37, B37, 32784); (r27, B27, 16400); (r17, B1, 8208)]),
    forall (DSI : Asb + ksb <= B1 \/ B1 + 8208 <= Asb),
    forall (FLB : Z_NO_FLUSH <= match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end <= Z_TREES),
    forall (CAPR : forall x : Z, 0 <= x mod 16385 <= 16384),
    forall (RMC : d_alloc_n dC + inflate_push_siteA_r2.ZIF_TICKS_A_r2 < 2 ^ 31),
    forall (OPR : 0 <= B2 + 16 < 2 ^ 64),
    forall (ILZ : zlength inb <= 8192),
    forall (ist4 : inflate_state),
    forall (zr : ZRet),
    forall (hd4 : gz_header),
    forall (d4 : DS),
    forall (st4 : PStateA),
    forall (RNG4 : ExecF.footprint),
    forall (FPK4 : AFpZone.fpk (ac_L F) RNG3 RNG4),
    forall (e0 e1 e2 e10 e11 e12 e13 : word),
    forall (FR5 : bvmap 5 word),
    forall (fc5 : bv 32),
    forall (m9 : mem),
    forall (nb : list (N * (aptrA * Z))),
    forall (junk5 : list byte),
    forall (FRM5 : frm0 fc5),
    forall (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31),
    forall (ED5 : d4 = sd_alloc_n (sd_blocks dC (nb ++ d_blocks dC)) (d_alloc_n d4)),
    forall (AN5 : d_alloc_n dC <= d_alloc_n d4 <= d_alloc_n dC + inflate_push_siteA_r2.ZIF_TICKS_A_r2),
    forall (NBF : forall b : N, In b (map fst nb) -> d_alloc_n dC <= Z.of_N b < d_alloc_n d4),
    forall (NBND : List.NoDup (map fst nb)),
    let d9 : DS := A_refileIS.refile_iA (A_refileIPS.hput_syncA d4 (is_head ist) hd4) slot (zr_strm zr) ist4 hnv in
    forall (MC9 : MemInvAc LIBA HPA AI glob_shzA F RNG4 d9 st4 m9 c7),
    forall (PRZ9 : presFA AI F (winVA F) mZ m9),
    forall (SO9 : rw_cells psegs m9 AddrAU.d_sc_out [C8 (wz (B2 + 16))]),
    forall (CNS : -4 <= zr_consumed zr <= zlength inb),
    forall (OLN : zlength (zr_output zr) <= ((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385),
    forall (OBY : Forall (fun b : Z => 0 <= b < 256) (zr_output zr)),
    forall (OCL : rw_cells psegs m9 (B2 + 16) [CB (length (zr_output zr)) (to_bytes (zr_output zr)); CB (Z.to_nat (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385 - zlength (zr_output zr))) junk5]),
    forall (WF9 : vm_wf d9),
    forall (IB19 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB29 : ac_cfg F + zlength (d_cfg d9) <= ac_pay F),
    forall (IB39 : ac_pay F + zlength (d_prog d9) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (DH9 : d_h (A_refileIPS.hput_syncA d4 (is_head ist) hd4) = d_h dC),
    forall (NTH9i : nth (N.to_nat slot) (d_h d9) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist4); h_n := hnv |}),
    forall (Asb9 ksb9 : Z),
    forall (Epi9 : pv = Asb9 + 16),
    forall (Hni9 : 16 + 112 <= ksb9),
    forall (CLs : forall A k : Z, ac_sp F <= A -> A + k <= ac_sp F + 536 -> forall a : Z, A <= a < A + k -> aclientA AI F (winVA F) a),
    forall (W160 : rw_cells psegs mZ (ac_sp F + 136 + 24) [C8 (wz ((Z.shiftr (pv + 32) 3) + SHB))]),
    forall (W168 : rw_cells psegs mZ (ac_sp F + 136 + 32) [C8 (wz ((Z.shiftr (pv + 8) 3) + SHB))]),
    forall (S1609 : rw_cells psegs m9 (ac_sp F + 160) [C8 (wz ((Z.shiftr (pv + 32) 3) + SHB)); C8 (wz ((Z.shiftr (pv + 8) 3) + SHB))]),
    forall (S2329 : rw_cells psegs m9 (ac_sp F + 232) [C8 (wz (pv + 32))]),
    forall (FP4 : fpA F RNG4),
    forall (SCB2' : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (CTXK : forall RNGx : ExecF.footprint, ExecF.rng RNGx (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F) -> ExecF.rng RNGx AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> AU_A20_walk2.au20_ctx2 RNGx (ac_sp F) ASpFrame.A_SCO_BASE (B2 + 16)),
    ImplA.implMDA RNG4 ((znote psa_so set_so_psa (DslBytes.s "inf_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl);;; zreport psa_so set_so_psa (DslBytes.s "inf_push") (zr_rc zr) (zr_output zr);;; ZArmsGen.note_counters psa_so set_so_psa (zr_strm zr);;; ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr);;; ZArmsGen.report_ihdr psa_so set_so_psa (DslBytes.s "hdr");;; ZArmsD.keepD (amallocD RESV) afreeD K_RAW (zr_output zr);;; ret (if (zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END) then DSL_OK else DSL_LIBERR)) d9) st4 (fun (r : Z * DS) (s' : PStateA) (RNG' : ExecF.footprint) (ms' : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 20) r.1 r.2) s' (fun (r0 : unit * DS) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'0 : machine_state) => AFpZone.fpk (ac_L F) RNG RNG'0 /\ arm_postA LIBA HPA AI glob_shzA F 20 d m (wz (ac_gp F)) (wz RATP_A) s0 r0 s'0 RNG'0 ms'0) ms') (MS (mkR (wz AU_A20_walk2.AU20_RET_N1) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) e0 e1 e2 s0 (wz (ac_sp F)) (wz (V_A F)) (wz AU_A20_walk2.AU20_FMT_push) (wz (hnv mod 256 - 64)) (wz match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end) (wz (zlength inb)) (wz (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385)) (wz (zr_rc zr)) (wz (zlength inb - zr_consumed zr)) (wz pv) (wz (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385)) (wz ((Z.shiftr (pv + 24) 3) + SHB)) (wz (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385 - (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385 - zlength (zr_output zr)))) (wz (zr_rc zr)) (wz (shadow_of (ac_fr F))) (wz (zlength inb)) (wz match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end) (wz (V_A F)) (wz (V_A F + 576)) e10 e11 e12 e13) FR5 (wz AddrAU.f_dsl_note) fc5 None m9 (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 m AOK ES1 S1T c ROOM0 PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ SMF3x VIM VAB SMF0 SMF32 AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ist d2 st2 RNG2 m2 c2 pv MF2 HSK PVP SLT HNR NTH2 PWS2 TOP w2 HW2 FPK2 LA2 LBL2 HP2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 IN2L2 BK12 BT12 BK22 BT22 BK12' BK22' m3 WM3 H360 inb d3 RNG3 m4 c3 EH3 EA3 MF23 ILEN PR23 WM4 FPK23 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 c7 dC PR67 WM7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf PSL7 PSC7 PRA7 WM47 DVB LA7 LBL7 IB17 IB27 IB37 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi Asb ksb LA07 r17 r27 r37 r47 B27 B37 B47 Epi Hni PVP7 PV87 PVT7 BKs B1s BTs AR IL FLR kf KF mZ WMz SPK' S232' m8 MU8Z WM78 WM8Z LWfile LWbuf DIC HP8 PR78 BT17 BK17 ELA7 DSI FLB CAPR RMC OPR ILZ ist4 zr hd4 d4 st4 RNG4 FPK4 e0 e1 e2 e10 e11 e12 e13 FR5 fc5 m9 nb junk5 FRM5 RCR ED5 AN5 NBF NBND d9 MC9 PRZ9 SO9 CNS OLN OBY OCL WF9 IB19 IB29 IB39 DH9 NTH9i Asb9 ksb9 Epi9 Hni9 CLs W160 W168 S1609 S2329 FP4 SCB2' CTXK.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
        (* ---- the D-state meter d -> d9 (ArmKit25A.mf) ---- *)
        assert (MF02 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 1 d d3).
        { replace 1 with (1 + 0) by reflexivity.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans;
            [exact (AU_A16_proof.mf_of_mfA _ _ _ MF2)| exact (AU_A16_proof.mf_of_mfA _ _ _ MF23)| lia| lia]. }
        assert (PC3 : d_pc d3 <= d_fe d3) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF02).
        assert (MF3C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 0 d3 dC).
        { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep_mf; [| exact PC3].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep_trans;
            [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.u8D_prstep|].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep_trans;
            [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.u8D_prstep
            | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.u8D_prstep]. }
        assert (PCC : d_pc dC <= d_fe dC) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF3C).
        assert (MFC9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 2 dC d9).
        { apply AU_A16_proof.mf_of_mfA. subst d9. rewrite ED5. apply mfA_refile20A; [exact PCC|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflate_push_siteA_r2.ZIF_TICKS_A_r2 in AN5. exact AN5. }
        assert (MF09 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 3 d d9).
        { replace 3 with ((1 + 0) + 2) by reflexivity.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans;
            [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans; [exact MF02| exact MF3C| lia| lia]
            | exact MFC9| apply Z.leb_le; reflexivity| apply Z.leb_le; reflexivity]. }
        assert (PC9 : d_pc d9 <= d_fe d9) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF09).
        assert (OB9 : d_out_bytes d9 + 239 < 2^63).
        { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_out_bytes _ _ _ MF09) as X.
          pose proof ROOM0 as (_ & _ & RM3).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RM3. clear - X RM3. lia. }
        (* ==== dsl_note(V, "inf_push wb=%d flush=%d in=%lu cap=%lu rc=%d left=%lu\n", ..) (the AU note site) ==== *)
        assert (WBR : -2^31 <= DslZlib.WB_OF hnv < 2^31).
        { unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
          pose proof (Z.mod_pos_bound hnv (2^8) ltac:(apply Z.ltb_lt; reflexivity)) as Hm8. clear - Hm8. lia. }
        assert (EWB : hnv mod 256 - 64 = DslZlib.WB_OF hnv).
        { unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. }
        match goal with |- context [znote _ _ (DslBytes.s _ ++ sdecZ ?w ++ DslBytes.s _ ++ sdecZ ?f ++ DslBytes.s _ ++ udecZ ?i
                                              ++ DslBytes.s _ ++ udecZ ?cp ++ DslBytes.s _ ++ sdecZ ?r ++ DslBytes.s _ ++ udecZ ?lf ++ _)] =>
          pose (ARGS := [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i w;
                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i f;
                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu i;
                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu cp;
                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i r;
                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu lf]) end.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (note_siteA_r2 F RNG4 d9 st4 m9 c7 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_push_wb _
                    ARGS AU_A20_walk2.AU20_FMT_push (ac_sp F) []).
          - exact AOKs.
          - exact FP4.
          - exact MC9.
          - first [exact SMF0 | exact SMF3x | exact SMF32].
          - first [exact SMF3x | exact SMF0 | exact SMF32].
          - clear - LOS. unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A in *. lia.
          - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength. cbn [length Z.of_nat]. lia.
          - clear - A32. Z.div_mod_to_equations. lia.
          - cbn [u64s map app]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil.
            clear - SPAB AB47 LOS ALO AR. unfold ARM_STACK_A in *. lia.
          - vm_compute. reflexivity.
          - unfold ARGS. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA app].
            split; [apply arg_i20A; [exact WBR| exact EWB]|].
            split; [apply arg_i20A; [clear - FLR; pose proof (flush_rng20b _ FLR); lia| reflexivity]|].
            split; [split; [clear - IL; unfold ZIface.zlength, Prelim.zlength in *; lia
                           | apply MState.unsigned_lit; clear - IL; unfold ZIface.zlength, Prelim.zlength in *; lia]|].
            split; [split; [match goal with |- 0 <= ?x mod 16385 < _ =>
                              pose proof (Z.mod_pos_bound x 16385 eq_refl) as Hm; clear - Hm; lia end
                           | apply MState.unsigned_lit;
                             match goal with |- 0 <= ?x mod 16385 < _ =>
                               pose proof (Z.mod_pos_bound x 16385 eq_refl) as Hm; clear - Hm; lia end]|].
            split; [apply arg_i20A; [exact RCR| reflexivity]|].
            split; [split; [clear - IL CNS; unfold ZIface.zlength, Prelim.zlength in *; lia
                           | apply MState.unsigned_lit; clear - IL CNS; unfold ZIface.zlength, Prelim.zlength in *; lia]| exact I].
          - unfold ARGS, DslZlib.nl. apply A_ipushL.zline_inf_push.
            + exact WBR.
            + clear - FLR. pose proof (flush_rng20b _ FLR). lia.
            + clear - IL. unfold ZIface.zlength, Prelim.zlength in *. lia.
            + match goal with |- 0 <= ?x mod 16385 < _ =>
                pose proof (Z.mod_pos_bound x 16385 eq_refl) as Hm; clear - Hm; lia end.
            + exact RCR.
            + clear - IL CNS. unfold ZIface.zlength, Prelim.zlength in *. lia.
          - vm_compute. reflexivity.
          - apply ipush_line_len20.
          - apply ipush_line_bytes20.
          - exact OB9.
          - exact FRM5. }
        cbv beta. intros [[] d10] st10 RNG10 ms10 (FPLE10 & PO10).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO10.
        destruct PO10 as (nq0 & nq1 & nq2 & nq3 & nq4 & nq5 & nq6 & nq7 & nq8 & nq9 & nq10 & nq11 & nq12 & nq13 & nq14 & FR10 & fc10 & m10
                          & -> & FRM10
                          & Ed10 & MC10 & PR910 & MU10 & WM10 & KP10).
        cbn [snd] in Ed10. subst d10. cbn [fst snd].
        rewrite (MState.ret_pc_even AU_A20_walk2.AU20_RET_N1) by (unfold AU_A20_walk2.AU20_RET_N1; first [lia | reflexivity]).
        (* ---- the frame facts m7 -> m10 (pslotsA, pscratchA, presFA over winArmA) ---- *)
        pose proof (AU_A21_libF.pslotsA_presFA AI F (winVA F) m7 m8 ES1 TOP NWs PR78 PSL7) as PSL8.
        pose proof (AU_A21_libF.pscratchA_presFA AI F (winVA F) m7 m8 AOK ES1 TOP NWs NWf PR78 PSC7) as PSC8.
        assert (W2z : Forall (AU_A26_frame.win26 F) [(ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)]).
        { constructor; [unfold AU_A26_frame.win26; cbn [fst snd]; right; left; clear - ES1; lia|].
          constructor; [unfold AU_A26_frame.win26; cbn [fst snd]; right; right; left; clear - ES1; lia| constructor]. }
        pose proof (AU_A26_frame.pslotsA_munch26 F _ m8 mZ ES1 MU8Z WM8Z W2z PSL8) as PSLZ.
        pose proof PSC8 as ((j18 & SC18) & _ & (j38 & SC38) & _).
        unfold ASpFrame.A_SCR1 in SC18. rewrite ES1 in SC18.
        destruct (AU_A26_frame.cb64_words26 m8 _ _ SC18) as (u112 & u120 & u128 & u136 & u144 & u152 & u160 & u168
                  & R112 & R120 & R128 & _ & _ & _ & _ & _).
        assert (OWS : forall A k, ac_sp F + 112 <= A -> A + k <= ac_sp F + 136 ->
                      forall x, A <= x < A + k -> outside [(ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] x).
        { intros A k H1 H2 x Hx. cbn [outside]. clear - H1 H2 Hx. split; [lia| split; [lia| exact I]]. }
        assert (Z112 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mZ (ac_sp F + 112) [C8 u112]).
        { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m8 mZ _ _ R112 MU8Z).
          intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply (OWS (ac_sp F + 112) 8); clear - Hx; lia. }
        assert (Z120 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mZ (ac_sp F + 112 + 8) [C8 u120]).
        { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m8 mZ _ _ R120 MU8Z).
          intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply (OWS (ac_sp F + 112 + 8) 8); clear - Hx; lia. }
        assert (Z128 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mZ (ac_sp F + 112 + 16) [C8 u128]).
        { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m8 mZ _ _ R128 MU8Z).
          intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply (OWS (ac_sp F + 112 + 16) 8); clear - Hx; lia. }
        destruct (words5_split20 mZ _ _ _ _ _ _ SPK') as (Z136 & Z144 & Z152 & _ & _).
        destruct (AU_A26_frame.words_cb64_26 mZ (ac_sp F + 112) u112 u120 u128 _ _ _ _ _ Z112 Z120 Z128
                    ltac:(eapply AU_A02_proof.rw_cells_eqaddrA; [exact Z136| ring])
                    ltac:(eapply AU_A02_proof.rw_cells_eqaddrA; [exact Z144| ring])
                    ltac:(eapply AU_A02_proof.rw_cells_eqaddrA; [exact Z152| ring])
                    ltac:(eapply AU_A02_proof.rw_cells_eqaddrA; [exact W160| ring])
                    ltac:(eapply AU_A02_proof.rw_cells_eqaddrA; [exact W168| ring])) as (j1z & SC1Z).
        destruct (AU_A26_frame.c8_cb8_26 mZ _ _ S232') as (j2z & SC2Z).
        assert (SC3Z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mZ (ac_s1 F + ASpFrame.A_SCR3) [CB 8 j38]).
        { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m8 mZ _ _ SC38 MU8Z).
          intros x Hx. unfold ASpFrame.A_SCR3 in Hx. rewrite ES1 in Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside].
          clear - Hx. split; [lia| split; [lia| exact I]]. }
        pose proof (AU_A26_frame.pscratchA_munch26 F _ m8 mZ j1z j2z j38 AOK ES1 TOP MU8Z WM8Z W2z
                      ltac:(unfold ASpFrame.A_SCR1; rewrite ES1; exact SC1Z) ltac:(unfold ASpFrame.A_SCR2; rewrite ES1; exact SC2Z)
                      SC3Z PSC8) as PSCZ.
        pose proof (AU_A21_libF.pslotsA_presFA AI F (winVA F) mZ m9 ES1 TOP NWs PRZ9 PSLZ) as PSL9.
        pose proof (AU_A21_libF.pscratchA_presFA AI F (winVA F) mZ m9 AOK ES1 TOP NWs NWf PRZ9 PSCZ) as PSC9.
        pose proof (AU_A21_libF.pslotsA_presFA AI F (winVA F) m9 m10 ES1 TOP NWs PR910 PSL9) as PSL10.
        pose proof (AU_A21_libF.pscratchA_presFA AI F (winVA F) m9 m10 AOK ES1 TOP NWs NWf PR910 PSC9) as PSC10.
        assert (PRA10 : presFA AI F (winArmA F) m m10).
        { pose proof (fun m' m'' P => ASpPres.presFA_weaken AI F _ _ m' m'' P (AU_A21_libF.winVA_arm F)) as WK.
          eapply ASpPres.presFA_trans; [| exact (WK _ _ PR910)].
          eapply ASpPres.presFA_trans; [| exact (WK _ _ PRZ9)].
          eapply ASpPres.presFA_trans;
            [| exact (AU_A26_frame.presFA_munch26 AI F _ m8 mZ RNG3 (psa_m st2) (ac_lb F ++ LA7 ++ LBL7) AOK ES1 HP8
                        (incl_appl _ (incl_refl _)) MU8Z WM8Z W2z)].
          eapply ASpPres.presFA_trans; [exact PRA7| exact (WK _ _ PR78)]. }
        (* ---- the invariant at m10 ---- *)
        match type of MC10 with MemInvAc _ _ _ _ _ _ ?dd _ _ ?cc => set (d10 := dd) in *; set (c10 := cc) in * end.
        destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG10 d10 st10 m10 c10)
                    MC10) as (LA10 & LBL10 & errv10 & MO10).
        pose proof MO10 as (V10 & REL10 & WF10 & CH10 & SCR10 & HP10 & LR10 & AEF10 & SOx10 & PAY10 & CFG10 & IB110 & IB210 & IB310 & ERR10
                            & SPC10 & MI10 & STK10 & AUX10 & RT10 & SZS10 & SW10 & SZV10 & GS10 & VH10 & PEN10).
        assert (FP10 : fpA F RNG10)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG4 RNG10 RNG10 _ st10 m10 _
                      AOKs MC10 FPLE10 FP4).
        pose proof FP10 as (FSTK10 & FSTKS10 & FIMG10 & FIMGS10 & FFK10 & FV10' & FVS10 & FFR10 & FFRS10).
        (* ---- sc_out's block (B2): apart from the fake region and V's frame; the note keeps its bytes and cell ---- *)
        assert (IN2B : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap r2) B2 16400)
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA2 LBL2))
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ IN2L2).
        pose proof (HEAPFK _ _ _ _ _ _ _ _ HP2 IN2B) as HFK2.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP2)
          as (_ & _ & _ & _ & _ & _ & FKL1 & FKL2).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2 IN2B
                      (in_or_app _ _ _ (or_intror INFK)) ltac:(intros E; discriminate E)) as DVB2.
        cbn in DVB2.
        assert (OWN : forall A k, B2 <= A -> A + k <= B2 + 16400 ->
                      forall x, A <= x < A + k -> outside (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA F (ac_sp F)) x).
        { intros A k H1 H2 x Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA. cbn [outside].
          clear - H1 H2 Hx HFK2 FKL1 FKL2 DVB2 VSZ BT22 BK22 BK22' ALO LOS AR SPAB AB47.
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ, V_A, A_V_OFF, A_V_SIZE,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, ARM_STACK_A in *.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          Z.div_mod_to_equations. repeat split; try exact I; lia. }
        (* ---- the output bytes and sc_out's cell at m10 ---- *)
        pose proof (CAPR ((fst (A_hsiteS.u8DA d3) + 256 * fst (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d3)))))) as CAPB.
        destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m9 (B2 + 16)
                           [CB (length (zr_output zr)) (to_bytes (zr_output zr))] _) OCL) as [OC1 _].
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at psegs m9 (B2 + 16) _ OC1) as BYO9.
        cbn [cells_bytes cbytes] in BYO9. rewrite app_nil_r in BYO9.
        assert (LOUT : Z.of_nat (length (to_bytes (zr_output zr))) = zlength (zr_output zr))
          by (unfold to_bytes, ZIface.zlength, Prelim.zlength; rewrite length_map; reflexivity).
        assert (BYO10 : bytes_at psegs m10 (B2 + 16) (to_bytes (zr_output zr))).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact BYO9| exact MU10|].
          intros i Hi. apply (OWN (B2 + 16) 16384); [clear - B2; lia| clear - B2; lia|].
          clear - Hi LOUT OLN CAPB. unfold ZIface.zlength, Prelim.zlength in *. lia. }
        assert (SO10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m10 AddrAU.d_sc_out [C8 (wz (B2 + 16))]).
        { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m9 m10 _ _ SO9 MU10).
          intros x Hx. cbn [cells_size csize Nat.add] in Hx.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA. cbn [outside].
          clear - Hx FKL1 FKL2 LOS ALO AR SPAB AB47 VIM.
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ, V_A, A_V_OFF, A_V_SIZE,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, ARM_STACK_A in *.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          Z.div_mod_to_equations. repeat split; try exact I; lia. }
        (* sc_out's block in LA10 is B2's (the d_sc_out cell); its footprint and shadow at m10 *)
        pose proof SCR10 as (_ & _ & _ & _ & LA010 & t1' & t2' & t3' & t4' & E1' & E2' & E3' & E4' & i1' & i2' & i3' & ELA10 & _ & SO10x & _).
        assert (IN2L10 : In (t2', E2', 16400) (ac_lb F ++ LA10 ++ LBL10)).
        { apply in_or_app; right; apply in_or_app; left; rewrite ELA10; apply in_or_app; right; right; right; left; reflexivity. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA10 LBL10 m10 _ HP10 IN2L10)
          as (BK2x & _ & BT2x).
        unfold ab3_addr, ab3_size in BK2x, BT2x. cbn [fst snd] in BK2x, BT2x.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK2x.
        assert (EB2 : E2' = B2).
        { pose proof (inflate_push_siteA_r2_proof.rw_cells_C8_eqA _ _ _ _ _ SO10x SO10) as E. apply (f_equal bv_unsigned) in E.
          rewrite (MState.unsigned_lit (E2' + 16)) in E by (clear - BK2x BT2x AR; lia).
          rewrite (MState.unsigned_lit (B2 + 16)) in E by (clear - BK22' BT22 AR; lia). exact (proj1 (Z.add_cancel_r _ _ _) E). }
        subst E2'.
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m10 t2' B2 16400 (B2 + 16) 16384 HP10
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ IN2L10)
                    ltac:(clear - B2; lia) ltac:(clear - B2; lia) ltac:(clear - B2; lia)) as (_ & _ & RDO & WDO).
        assert (SZP10 : shz psegs m10 (B2 + 16) (zlength (zr_output zr))).
        { destruct (Z.eq_dec (zlength (zr_output zr)) 0) as [Z0|NZ].
          - rewrite Z0. apply shz_nil20; [clear - BK22'; lia|].
            exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m10 t2' B2 16400 (B2 + 16) 8 HP10
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ IN2L10)
                            ltac:(clear - B2; lia) ltac:(clear - B2; lia) ltac:(clear - B2; lia))).
          - exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m10 t2' B2 16400 (B2 + 16)
                            (zlength (zr_output zr)) HP10
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ IN2L10)
                            ltac:(clear - B2; lia) ltac:(clear - OLN CAPB; unfold ZIface.zlength, Prelim.zlength in *; lia)
                            ltac:(clear - NZ; unfold ZIface.zlength, Prelim.zlength in *; lia))). }
        (* ---- the meter after the note ---- *)
        assert (MF010 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 4 d d10).
        { replace 4 with (3 + 1) by reflexivity.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans; [exact MF09| | lia| lia].
          subst d10. match goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true ?l d9] =>
            change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l d9)
              with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l d9) end.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_mf; [exact (proj2 (ipush_line_len20 _ _ _ _ _ _))| exact PC9]. }
        assert (OB10 : d_out_bytes d10 + 239 < 2^63).
        { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_out_bytes _ _ _ MF010) as X.
          pose proof ROOM0 as (_ & _ & RM3).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RM3. clear - X RM3. lia. }
        exact (p20cutR F RNG d s s0 m AOK ES1 S1T c ROOM0 PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ SMF3x VIM VAB SMF0 SMF32 AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ist d2 RNG2 m2 c2 pv HSK PVP SLT HNR NTH2 PWS2 TOP w2 HW2 FPK2 LA2 LBL2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 BK12 BT12 BK22 BT22 BK12' BK22' m3 WM3 H360 inb d3 RNG3 m4 c3 EH3 EA3 ILEN PR23 WM4 FPK23 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 PR67 WM7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf WM47 DVB LA7 IB17 IB27 IB37 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi Asb ksb LA07 r17 r27 r37 r47 B27 B37 B47 Epi Hni PVP7 PV87 PVT7 BKs B1s BTs AR IL FLR kf KF mZ WMz m8 MU8Z WM78 WM8Z LWfile LWbuf DIC PR78 BT17 BK17 ELA7 DSI FLB RMC OPR ILZ ist4 zr hd4 d4 RNG4 FPK4 m9 nb RCR ED5 AN5 NBF NBND PRZ9 CNS OLN OBY WF9 IB19 IB29 IB39 DH9 NTH9i Asb9 ksb9 Epi9 Hni9 CLs S1609 S2329 SCB2' CTXK PC3 PCC PC9 OB9 WBR EWB st10 RNG10 FPLE10 nq0 nq1 nq2 nq3 nq4 nq5 nq6 nq7 nq8 nq9 nq10 nq11 nq12 nq13 nq14 FR10 fc10 m10 FRM10 MC10 PR910 WM10 Z136 Z144 Z152 PSL10 PSC10 PRA10 LA10 IB110 IB210 IB310 MI10 FP10 FSTK10 FIMG10 IN2B HFK2 FKL1 FKL2 DVB2 OWN CAPB LOUT BYO10 SO10 LA010 t1' t2' t3' t4' E1' E3' E4' BT2x BK2x ELA10 RDO WDO SZP10 MF010 OB10).
  Qed.

  (**               (Qed cut of push_A_r2,          's mkcutAU2): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma p20cutD :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (s0 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (ES1 : ac_s1 F = ac_sp F),
    forall (S1T : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (c : vmc),
    forall (ROOM0 : arm_room d),
    forall (PRG : 0 < zlength (d_prog d)),
    forall (ARS : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (LOS : ac_lo F + 131072 <= ac_sp F),
    forall (SPAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (STOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (cfk : Z),
    forall (INFK : In {| AU_A15_exit.TK.AB.ab_kind := ABase.ABFake cfk; AU_A15_exit.TK.AB.ab_addr := ac_fr F; AU_A15_exit.TK.AB.ab_size := AFake_iface.fk_fsize cfk |} (ac_fk F)),
    forall (VSZ : A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize cfk),
    forall (SMF3x : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (U2 : In [ABase.AMALLOC_PC; (addr! (AddrAU.f_dsl_zalloc + 0x98))] (ABase.al_U (ac_L F))),
    forall (U1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (VIM : AddrAU.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SMF32 : sm_free2A (ac_L F) (ac_fk F) 3),
    forall (ATR : atraces_okA (ac_L F)),
    forall (AOKs : actx_siteA F),
    forall (LA : list (aptrA * Z * Z)),
    forall (V : VAT psegs m (V_A F) c),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (SCB1 : ASpFrame.A_SCI_BASE + 1192 = AddrAU.d_sc_in),
    forall (SCB2 : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (SCB3 : ASpFrame.A_SCD_BASE + 1240 = AddrAU.d_sc_dict),
    forall (SCB4 : ASpFrame.A_SCW_BASE + 1264 = AddrAU.d_sc_win),
    forall (T1 : zt_in_ok (d_t d) = true),
    forall (T2 : zt_out_ok (d_t d) = true),
    forall (T3 : zt_dict_ok (d_t d) = true),
    forall (T4 : zt_win_ok (d_t d) = true),
    forall (LA0 : list (aptrA * Z * Z)),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (ELA : LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (C4 : rw_cells psegs m AddrAU.d_sc_win [C8 (wz (A4 + 16))]),
    forall (BK1 : AddrAU.img_hi <= A1 /\ A1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A1 /\ A1 + 8208 <= ATOP),
    forall (BT1 : A1 + 8208 <= ATOP),
    forall (BK2 : AddrAU.img_hi <= A2 /\ A2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A2 /\ A2 + 16400 <= ATOP),
    forall (BT2 : A2 + 16400 <= ATOP),
    forall (BK1' : AddrAU.img_hi <= A1),
    forall (BK2' : AddrAU.img_hi <= A2),
    forall (m1 : mem),
    forall (WM1 : wmono psegs m m1),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    forall (d2 : DS),
    forall (st2 : PStateA),
    forall (RNG2 : ExecF.footprint),
    forall (m2 : mem),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (MF2 : A_ksiteS.mfA 1 d d2),
    forall (HSK : ac_sp F + 504 <> 0 -> m2 (wa (shadow_of (ac_sp F + 504))) = m1 (wa (shadow_of (ac_sp F + 504))) /\ (wview psegs m1 (wa (shadow_of (ac_sp F + 504))) <> None -> wview psegs m2 (wa (shadow_of (ac_sp F + 504))) <> None)),
    forall (PVP : 0 < pv < 2 ^ 64),
    forall (SLT : (slot < 16)%N),
    forall (HNR : 0 <= hnv < 2 ^ 64),
    forall (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWS2 : nthN slot (pws c2) 0 = pv),
    forall (TOP : ac_s1 F + 536 <= 2 ^ 47),
    forall (w2 : word),
    forall (HC2 : rw_cells psegs m2 (ac_sp F + 504) [C8 w2]),
    forall (HW2 : w2 = wz hnv),
    forall (FPK2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (LA2 LBL2 : list (aptrA * Z * Z)),
    forall (HP2 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (map to_ablock (ac_lb F ++ LA2 ++ LBL2) ++ ac_fk F) m2),
    forall (IB12 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F),
    forall (IB32 : ac_pay F + zlength (d_prog d2) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (T12 : zt_in_ok (d_t d2) = true),
    forall (T22 : zt_out_ok (d_t d2) = true),
    forall (T32 : zt_dict_ok (d_t d2) = true),
    forall (T42 : zt_win_ok (d_t d2) = true),
    forall (LA02 : list (aptrA * Z * Z)),
    forall (r1 r2 r3 r4 : aptrA),
    forall (B1 B2 B3 B4 : Z),
    forall (ELA2 : LA2 = LA02 ++ [(r4, B4, 32784); (r3, B3, 32784); (r2, B2, 16400); (r1, B1, 8208)]),
    forall (IN2L2 : In (r2, B2, 16400) (ac_lb F ++ LA2 ++ LBL2)),
    forall (BK12 : AddrAU.img_hi <= B1 /\ B1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B1 /\ B1 + 8208 <= ATOP),
    forall (BT12 : B1 + 8208 <= ATOP),
    forall (BK22 : AddrAU.img_hi <= B2 /\ B2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B2 /\ B2 + 16400 <= ATOP),
    forall (BT22 : B2 + 16400 <= ATOP),
    forall (BK12' : AddrAU.img_hi <= B1),
    forall (BK22' : AddrAU.img_hi <= B2),
    forall (m3 : mem),
    forall (MU3 : munch [(ac_sp F + 360, ac_sp F + 360 + 8)] m2 m3),
    forall (WM3 : wmono psegs m2 m3),
    forall (H360 : rw_cells psegs m3 (ac_sp F + 360) [C8 (wz (Z.of_N 20))]),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (RNG3 : ExecF.footprint),
    forall (y0 y1 y2 b6 b7 y3 y4 y5 y6 : word),
    forall (FR3 : bvmap 5 word),
    forall (fc3 : bv 32),
    forall (m4 : mem),
    forall (c3 : vmc),
    forall (FRM3 : frm0 fc3),
    forall (EH3 : mv_h c3 = mv_h c2),
    forall (EA3 : mv_arena c3 = mv_arena c2),
    forall (MF23 : A_ksiteS.mfA 0 d2 d3),
    forall (DI3 : dinv d3),
    forall (ILEN : zlength inb <= Z.of_N (stage_siteAo_r2.scr_capA 0)),
    forall (IBY : Forall (fun b : Z => 0 <= b < 256) inb),
    forall (PR23 : presFA AI F (winVA F) m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (FPK23 : AFpZone.fpk (ac_L F) RNG2 RNG3),
    forall (FP3 : fpA F RNG3),
    forall (KP3 : d_prog d3 = d_prog d2),
    forall (PRG3 : 0 < zlength (d_prog d3)),
    forall (m5 : mem),
    forall (PR45 : presFA AI F (winVA F) m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (PRG5 : 0 < zlength (d_prog (A_hsiteS.u8DA d3).2)),
    forall (m6 : mem),
    forall (PR56 : presFA AI F (winVA F) m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (PRG6 : 0 < zlength (d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2)),
    forall (m7 : mem),
    let c7 : vmc := set_pc (set_pc (set_pc c3 (U_u8.u8_pc c3)) (U_u8.u8_pc (set_pc c3 (U_u8.u8_pc c3)))) (U_u8.u8_pc (set_pc (set_pc c3 (U_u8.u8_pc c3)) (U_u8.u8_pc (set_pc c3 (U_u8.u8_pc c3))))) in
    forall (MC7 : MemInvAc LIBA HPA AI glob_shzA F RNG3 (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 st2 m7 c7),
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    forall (WM7 : wmono psegs m6 m7),
    forall (MI7 : mem_inv psegs m7),
    forall (KHA : d_h (A_hsiteS.u8DA d3).2 = d_h d3),
    forall (KTA : d_t (A_hsiteS.u8DA d3).2 = d_t d3),
    forall (KNA : d_alloc_n (A_hsiteS.u8DA d3).2 = d_alloc_n d3),
    forall (KPA : d_prog (A_hsiteS.u8DA d3).2 = d_prog d3),
    forall (KBA : d_blocks (A_hsiteS.u8DA d3).2 = d_blocks d3),
    forall (KHB : d_h (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_h (A_hsiteS.u8DA d3).2),
    forall (KTB : d_t (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_t (A_hsiteS.u8DA d3).2),
    forall (KNB : d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_alloc_n (A_hsiteS.u8DA d3).2),
    forall (KPB : d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_prog (A_hsiteS.u8DA d3).2),
    forall (KBB : d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_blocks (A_hsiteS.u8DA d3).2),
    forall (KHC : d_h (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 = d_h (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KTC : d_t (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 = d_t (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KNC : d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 = d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KPC : d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 = d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KBC : d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 = d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (LOR : 0 <= (A_hsiteS.u8DA d3).1 < 256),
    forall (HIR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1 < 256),
    forall (BBR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 < 256),
    forall (VT : V_A F + A_V_SIZE <= ATOP),
    forall (NWs : forall a : Z, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a),
    forall (NWf : forall a : Z, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a),
    forall (PSL7 : pslotsA F m7),
    forall (PSC7 : pscratchA F m7),
    forall (PRA7 : presFA AI F (winArmA F) m m7),
    forall (WM47 : wmono psegs m4 m7),
    forall (DVB : B1 + 8208 <= ac_fr F \/ ac_fr F + AFake_iface.fk_fsize cfk <= B1),
    forall (LA7 LBL7 : list (aptrA * Z * Z)),
    forall (errv7 : word),
    forall (MO7 : A_minvA.MemInvAo LIBA HPA AI glob_shzA F RNG3 (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 st2 m7 c7 LA7 LBL7 errv7),
    forall (SCR7 : scratch_okA m7 (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 LA7),
    forall (HP7 : AMalloc_iface.AHEAP AI (ac_L F) RNG3 (psa_m st2) (map to_ablock (ac_lb F ++ LA7 ++ LBL7) ++ ac_fk F) m7),
    forall (HA7 : Z -> option Z),
    forall (LX7 : LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA m7 (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 (pws c7) LA7 LBL7 HA7),
    forall (AEF7 : aef_cells psegs PAEF_BLOCK PAEF_EXT m7 (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2),
    forall (IB17 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB27 : ac_cfg F + zlength (d_cfg (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2) <= ac_pay F),
    forall (IB37 : ac_pay F + zlength (d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (STK7 : stk psegs m7 (ac_lo F) (ac_sp F)),
    forall (RT7 : RtCellsA.rt_cellsA m7),
    forall (LEN47 : (4 <= length LA7)%nat),
    forall (HL167 : length (d_h (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2) = 16%nat),
    forall (PL167 : length (pws c7) = 16%nat),
    forall (KH3 : d_h d3 = d_h d2),
    forall (KT3 : d_t d3 = d_t d2),
    forall (KB3 : d_blocks d3 = d_blocks d2),
    forall (KN3 : d_alloc_n d3 = d_alloc_n d2),
    forall (NTHC : nthN slot (d_h (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWS3 : nthN slot (pws c3) 0 = pv),
    forall (PWS7 : nthN slot (pws c7) 0 = pv),
    forall (SLTi : (N.to_nat slot < 16)%nat),
    forall (NTHi : nth (N.to_nat slot) (d_h (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}),
    forall (PWi : nth (N.to_nat slot) (pws c7) 0 = pv),
    forall (psb : aptrA),
    forall (Asb ksb : Z),
    forall (Hbi : In (psb, Asb, ksb) (A_hsiteS.pay_arenaA LA7)),
    forall (Epi : pv = Asb + 16),
    forall (Hni : 16 + 112 <= ksb),
    forall (PVP7 : 0 < pv),
    forall (PV87 : pv mod 8 = 0),
    forall (PVT7 : pv + 2 ^ 8 <= 2 ^ 64),
    forall (HbL : In (psb, Asb, ksb) (ac_lb F ++ LA7 ++ LBL7)),
    forall (BKs : AddrAU.img_hi <= Asb /\ Asb + ksb <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Asb /\ Asb + ksb <= ATOP),
    forall (B1s : 1 <= ksb),
    forall (BTs : Asb + ksb <= ATOP),
    forall (AR : (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN) <= ATOP <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX)),
    forall (SI7 : rw_cells psegs m7 AddrAU.d_sc_in [C8 (wz (B1 + 16))]),
    forall (SO7' : rw_cells psegs m7 AddrAU.d_sc_out [C8 (wz (B2 + 16))]),
    forall (IL : Z.of_nat (length inb) <= 8192),
    forall (BY7 : bytes_at psegs m7 (B1 + 16) (to_bytes inb)),
    forall (FLR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 < 5),
    forall (kf : Z),
    forall (KF : kf = 0 \/ 1 <= kf <= 7 /\ (AU_A20_walk1.AU20_FLUSHES + 4 * ((A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5)) mod 8 + 3 < kf),
    forall (mZ : mem),
    forall (MUz : munch [(pv, pv + 12); (pv + 24, pv + 36); (ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] m7 mZ),
    forall (WMz : wmono psegs m7 mZ),
    forall (MIz : mem_inv psegs mZ),
    forall (C0' : rw_cells psegs mZ pv [C8 (wz (B1 + 16)); Cells.C4 (wz (zlength inb))]),
    forall (C24' : rw_cells psegs mZ (pv + 24) [C8 (wz (B2 + 16)); Cells.C4 (wz (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385))]),
    forall (SPK' : rw_cells psegs mZ (ac_sp F + 136) [C8 (wz ((Z.shiftr pv 3) + SHB)); C8 (wz (pv + 24)); C8 (wz (pv + 8)); C8 (wz ((Z.shiftr (pv + 32) 3) + SHB)); C8 (wz ((Z.shiftr (pv + 8) 3) + SHB))]),
    forall (S232' : rw_cells psegs mZ (ac_sp F + 232) [C8 (wz (pv + 32))]),
    forall (y12 y13 y14 y15 : word),
    ExecF.evtF psegs RNG3 (fun ms' : machine_state => ImplA.implMDA RNG3 ((' (st', zr, hd') <- ZHooksD.zliftD (amallocD RESV) afreeD ZHooksD.req_fa ZHooksD.G0 (fun hk : zhooks ZHooksD.zghost => InflateHead.inflate_hm ivar_16 hk ist {| zc_input := inb; zc_avail_out := ((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385; zc_strm := z |} match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end (hd_lookup (zt_heads (d_t (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2)) (is_head ist)));; ZArmsGen.hd_put_sync (is_head ist) hd';;; ZArmsGen.hstore slot K_INF (ZO_inf (zr_strm zr) st') hnv;;; znote psa_so set_so_psa (DslBytes.s "inf_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl);;; zreport psa_so set_so_psa (DslBytes.s "inf_push") (zr_rc zr) (zr_output zr);;; ZArmsGen.note_counters psa_so set_so_psa (zr_strm zr);;; ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr);;; ZArmsGen.report_ihdr psa_so set_so_psa (DslBytes.s "hdr");;; ZArmsD.keepD (amallocD RESV) afreeD K_RAW (zr_output zr);;; ret (if (zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END) then DSL_OK else DSL_LIBERR)) (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2) st2 (fun (r : Z * DS) (s' : PStateA) (RNG' : ExecF.footprint) (ms'0 : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 20) r.1 r.2) s' (fun (r0 : unit * DS) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'1 : machine_state) => AFpZone.fpk (ac_L F) RNG RNG'0 /\ arm_postA LIBA HPA AI glob_shzA F 20 d m (wz (ac_gp F)) (wz RATP_A) s0 r0 s'0 RNG'0 ms'1) ms'0) ms') (MS (mkR (wz AU_A20_walk1.AU20_RET_INF) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) y0 y1 y2 s0 (wz (ac_sp F)) (wz pv) (wz match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end) y12 y13 y14 y15 b6 b7 (wz pv) (wz (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385)) (wz ((Z.shiftr (pv + 24) 3) + SHB)) (wz (AU_A20_walk1.AU20_FLUSHES + 4 * ((A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5))) (wz (Z.of_N 20)) (wz (shadow_of (ac_fr F))) (wz (zlength inb)) (wz match (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 5 with | 0 => 0 | 3 => 5 | 2 => 4 | 1 => 2 | _ => 6 end) (wz (V_A F)) (wz (V_A F + 576)) y3 y4 y5 y6) FR3 (wz AddrAU.f_inflate) fc3 None mZ (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 m AOK ES1 S1T c ROOM0 PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ SMF3x U2 U1 VIM VAB SMF0 SMF32 ATR AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ist d2 st2 RNG2 m2 c2 pv MF2 HSK PVP SLT HNR NTH2 PWS2 TOP w2 HC2 HW2 FPK2 LA2 LBL2 HP2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 IN2L2 BK12 BT12 BK22 BT22 BK12' BK22' m3 MU3 WM3 H360 inb d3 RNG3 y0 y1 y2 b6 b7 y3 y4 y5 y6 FR3 fc3 m4 c3 FRM3 EH3 EA3 MF23 DI3 ILEN IBY PR23 WM4 FPK23 FP3 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 c7 MC7 PR67 WM7 MI7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf PSL7 PSC7 PRA7 WM47 DVB LA7 LBL7 errv7 MO7 SCR7 HP7 HA7 LX7 AEF7 IB17 IB27 IB37 STK7 RT7 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi psb Asb ksb Hbi Epi Hni PVP7 PV87 PVT7 HbL BKs B1s BTs AR SI7 SO7' IL BY7 FLR kf KF mZ MUz WMz MIz C0' C24' SPK' S232' y12 y13 y14 y15.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      match type of MC7 with MemInvAc _ _ _ _ _ _ ?dd _ _ _ => set (dC := dd) in * end.
      (* ---- the stores as two steps: the cursors (m7 -> m8), then the parked words (m8 -> mZ) ---- *)
      destruct (munch_split20 psegs [(pv, pv + 12); (pv + 24, pv + 36)]
                  [(ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] m7 mZ MUz WMz MI7 MIz)
        as (m8 & MU78 & MU8Z & MUZ8 & WM78 & WM8Z & MI8).
      assert (OW2 : forall x, pv <= x < pv + 36 ->
                    outside [(ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] x).
      { intros x Hx. cbn [outside]. clear - Hx Epi Hni BTs ALO LOS AR. unfold ARM_STACK_A in *.
        split; [lia| split; [lia| exact I]]. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ mZ m8 _ _ C0' MUZ8
                    ltac:(intros x Hx; apply OW2; cbn [cells_size csize Nat.add] in Hx; lia)) as C08.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ mZ m8 _ _ C24' MUZ8
                    ltac:(intros x Hx; apply OW2; cbn [cells_size csize Nat.add] in Hx; lia)) as C248.
      pose proof LAWS as [LWsf LWff LWgs LWfile LWbuf LWrseg LWbufh LWdslc LWerrno LWrt LWspine LWauxv LWssp].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dinv_u8DA _
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dinv_u8DA _
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dinv_u8DA _ DI3))) as DIC.
      assert (HP8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG3 (psa_m st2)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA7 LBL7) m8).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP7| exact MU78| exact WM78|].
        constructor; [| constructor; [| constructor]]; cbn [fst snd];
          right; left; eexists; (split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ HbL)|]);
          cbn; clear - Epi Hni; lia. }
      assert (AEF8 : aef_cells psegs PAEF_BLOCK PAEF_EXT m8 dC).
      { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsiteA.wd_aef_cells_munch _ m7 m8 dC AEF7 MU78 WM78).
        constructor; [cbn; clear - Epi BKs; lia| constructor; [cbn; clear - Epi BKs; lia| constructor]]. }
      assert (RT8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m8).
      { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch _ m7 m8 RT7 MU78 WM78).
        intros x Hx. cbn [outside]. clear - Hx Epi BKs. split; [lia| split; [lia| exact I]]. }
      assert (ST8 : stk psegs m8 (ac_lo F) (ac_sp F)).
      { eapply ASpPres.stk_munchA; [exact STK7| exact MU78| exact WM78|].
        cbn [disjoint_from]. clear - Epi Hni BTs ALO. split; [lia| split; [lia| exact I]]. }
      assert (CUR8 : exists ni ai no ao : word, LibRepA.zs_curwA m8 pv ni ai no ao).
      { do 4 eexists. unfold LibRepA.zs_curwA. rewrite Z.add_0_r.
        destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m8 pv [C8 _]
                           [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 _]) C08) as [X1 X2].
        destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m8 (pv + 24) [C8 _]
                           [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 _]) C248) as [X3 X4].
        split; [exact X1|]. split; [exact X2|]. split; [exact X3|].
        replace (pv + 32) with (pv + 24 + Z.of_nat (cells_size [C8 (wz (B2 + 16))])) by (cbn; lia). exact X4. }
      assert (ZP : forall a, 0 <= a < 2^64 ->
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA7 LBL7) (ac_sp F) a ->
                   ~ LibRepA.cur_ivlA pv a ->
                   m8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
                   /\ (wview psegs m7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None ->
                       wview psegs m8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)).
      { intros a Ha _ NC. split; [| apply WM78].
        apply MU78. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by (clear - Ha; lia).
        unfold LibRepA.cur_ivlA in NC. cbn [outside]. clear - NC. split; [lia| split; [lia| exact I]]. }
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ipushLA.cur_closeA AI glob_shzA GS_FRAME
                  LWfile LWbuf LWdslc LWerrno OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.got_std_lawA_ok
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.stdc_lawA_ok LWauxv LWssp LWbufh LWrseg
                  F RNG3 dC st2 m7 m8 c7 LA7 LBL7 errv7 HA7 slot z ist hnv pv (ac_sp F)
                  AOKs MO7 LX7 DIC SLT NTHC PWS7 ltac:(clear - LOS; unfold ARM_STACK_A in *; lia) ltac:(lia)
                  ZP HP8 AEF8 MI8 RT8 ST8 CUR8)
        as (MO8 & PR78 & LX8).
      (* ---- the parked words (m8 -> mZ): the invariant by A_okitA.minvc_rfA, [s1 + 136, s1 + 240) ---- *)
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_okitA.minvc_rfA LIBA HPA AI glob_shzA LR_FRAMEc GS_FRAME
                    F RNG3 dC st2 m8 mZ c7 LA7 LBL7 errv7
                    [(ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] (ac_sp F + 136) (ac_sp F + 240)
                    MO8 AOK MU8Z WM8Z MIz
                    ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.win_rf,
                            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.win_in;
                          clear - LOS ALO AR SPAB AB47 ES1;
                          constructor; [cbn; lia| constructor; [cbn; lia| constructor]])
                    ltac:(clear - LOS ALO AR SPAB AB47 ES1; lia) ltac:(clear - LOS ALO AR SPAB AB47 ES1; lia)
                    ltac:(clear - SPAB; lia) VIM ltac:(clear - VT ALO; lia)) as MOZ.
      (* ---- the site's premises at mZ ---- *)
      pose proof MOZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZSZ & SWZ & _).
      destruct (AU_A16_proof.stk_room_subA mZ (ac_sp F) ARM_STACK_A
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.INFW_STACK_A
                  ltac:(clear - LOS; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.INFW_STACK_A in *; lia)
                  ltac:(clear - LOS ALO AR; unfold ARM_STACK_A in *; lia)
                  ltac:(clear - SPAB AB47; lia)
                  SZSZ SWZ) as (SZIF & SWIF).
      assert (SIZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mZ AddrAU.d_sc_in [C8 (wz (B1 + 16))]).
      { eapply rw_cells_transport; [exact SI7| exact MUz| exact WMz|].
        cbn [cells_size csize Nat.add disjoint_from]. clear - Epi BKs LOS ALO AR. unfold ARM_STACK_A in *. repeat split; lia. }
      assert (SOZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mZ AddrAU.d_sc_out [C8 (wz (B2 + 16))]).
      { eapply rw_cells_transport; [exact SO7'| exact MUz| exact WMz|].
        cbn [cells_size csize Nat.add disjoint_from]. clear - Epi BKs LOS ALO AR. unfold ARM_STACK_A in *. repeat split; lia. }
      (* sc_in's block in LA7 is B1's (the d_sc_in cell), apart from the stream's block *)
      pose proof SCR7 as (_ & _ & _ & _ & LA07 & r17 & r27 & r37 & r47 & B17 & B27 & B37 & B47 & k17 & k27 & k37 & ELA7 & SI7x & _).
      assert (IN17 : In (r17, B17, 8208) (ac_lb F ++ LA7 ++ LBL7)).
      { apply in_or_app; right; apply in_or_app; left; rewrite ELA7; apply in_or_app; right; right; right; right; left; reflexivity. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA7 LBL7 m7 _ HP7 IN17)
        as (BK17 & _ & BT17).
      unfold ab3_addr, ab3_size in BK17, BT17. cbn [fst snd] in BK17, BT17.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK17.
      assert (EB17 : B17 = B1).
      { pose proof (inflate_push_siteA_r2_proof.rw_cells_C8_eqA _ _ _ _ _ SI7x SI7) as E. apply (f_equal bv_unsigned) in E.
        rewrite (MState.unsigned_lit (B17 + 16)) in E by (clear - BK17 BT17 AR; lia).
        rewrite (MState.unsigned_lit (B1 + 16)) in E by (clear - BK12' BT12 AR; lia). exact (proj1 (Z.add_cancel_r _ _ _) E). }
      subst B17.
      rewrite ELA7, inflate_push_siteA_r2_proof.pay_arena_tail20 in Hbi.
      pose proof HP7 as HPa. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa in HPa.
      rewrite ELA7, <- app_assoc in HPa.
      pose proof (inflate_push_siteA_r2_proof.blk_apart_split20 AI _ _ _ _ _ _ _ _ _ _ _ HPa Hbi
                    (or_intror (or_intror (or_intror (or_introl eq_refl))))) as DSI.
      unfold ab3_addr, ab3_size in DSI. cbn [fst snd] in DSI.
      assert (BYZ : bytes_at psegs mZ (B1 + 16) (to_bytes inb)).
      { eapply ASpPres.bytes_at_munchD; [exact BY7| exact MUz|].
        unfold to_bytes. rewrite length_map. cbn [disjoint_from].
        clear - IL DSI Epi Hni BT12 LOS ALO AR. unfold ARM_STACK_A in *. repeat split; lia. }
      pose proof (zi_cur20 _ _ _ _ _ _ C0' C24') as ZCZ.
      pose proof (flush_rng20 _ FLR) as FLB.
      assert (CAPR : forall x, 0 <= x mod 16385 <= 16384) by (intros x; pose proof (Z.mod_pos_bound x 16385 ltac:(lia)); lia).
      assert (RMC : d_alloc_n dC + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflate_push_siteA_r2.ZIF_TICKS_A_r2 < 2^31).
      { rewrite KNC, KNB, KNA, KN3. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_alloc_n _ _ _ MF2) as MN.
        pose proof ROOM0 as (_ & RM & _). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX in RM.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflate_push_siteA_r2.ZIF_TICKS_A_r2. clear - MN RM. lia. }
      assert (OPR : 0 <= B2 + 16 < 2^64) by (clear - BK22' BT22 AR; lia).
      assert (ILZ : zlength inb <= 8192) by (cbv beta delta [ZIface.zlength Prelim.zlength]; exact IL).
      (* ==== inflate(s, flush): my placed site ==== *)
      pose proof (IPUSH F RNG3 dC st2 mZ c7 LA7 LBL7 errv7 slot hnv z ist (B1 + 16) (B2 + 16)) as IP.
      rewrite PWS7 in IP.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply IP;
          first [ exact AOKs | exact SMF0 | exact FP3 | exact MOZ | exact DIC | exact SLT | exact NTHC | exact SIZ | exact BYZ
                | exact IBY | exact ILZ | exact SOZ | exact OPR | apply CAPR | exact ZCZ | exact FLB | exact RMC | exact ARS
                | exact U2 | (apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity]) | exact U1 | exact ES1
                | exact SZIF | exact SWIF | (vm_compute; reflexivity) | exact FRM3 ]. }
      cbv beta. intros [[[ist4 zr] hd4] d4] st4 RNG4 ms4 (FPK4 & PO4).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflate_push_siteA_r2.ipushA_postA in PO4.
      cbv beta iota zeta in PO4.
      destruct PO4 as (e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11 & e12 & e13 & FR5 & fc5 & m9 & nb & junk5 & -> & FRM5
                       & RCR & ED5 & AN5 & NBF & NBND & MC9 & PRZ9 & SO9 & CNS & OLN & OBY & CUR9 & OCL).
      cbn [fst snd].
      rewrite (MState.ret_pc_even AU_A20_walk1.AU20_RET_INF) by (unfold AU_A20_walk1.AU20_RET_INF; first [lia | reflexivity]).
      (* ==== hd_put_sync (is_head ist) hd' ; hstore slot K_INF (zr_strm zr, st') hn: the site's state ==== *)
      apply implMDA_hd_put_sync20.
      unfold ZArmsGen.hstore. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_modify_bind. cbv beta.
      match type of MC9 with MemInvAc _ _ _ _ _ _ ?dd _ _ _ => change (sd_h _ _) with dd; set (d9 := dd) in * end.
      (* ---- the invariant at m9; the slot's stream (shadow, footprint) ---- *)
      destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG4 d9 st4 m9 c7) MC9)
        as (LA9 & LBL9 & errv9 & MO9).
      pose proof MO9 as (V9 & REL9 & WF9 & CH9 & SCR9 & HP9 & LR9 & AEF9 & SOx9 & PAY9 & CFG9 & IB19 & IB29 & IB39 & ERR9 & SPC9 & MI9
                         & STK9 & AUX9 & RT9 & SZS9 & SW9 & SZV9 & GS9 & VH9 & PEN9).
      destruct LR9 as (HA9 & LX9).
      pose proof LX9 as (_ & (_ & SLOTS9) & _).
      assert (DH9 : d_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIPS.hput_syncA d4 (is_head ist) hd4) = d_h dC).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIPS.hput_syncA. rewrite ED5.
        destruct (is_head ist =? 0); reflexivity. }
      assert (NTH9i : nth (N.to_nat slot) (d_h d9) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist4); h_n := hnv |}).
      { rewrite <- nthN_nth. subst d9. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIS.refile_iA. cbn [d_h sd_h].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.nthN_set_nthN_sameA.
        rewrite DH9, (vw_h_len _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_wf _ DIC)). clear - SLTi. lia. }
      pose proof (SLOTS9 (N.to_nat slot) SLTi) as SR9. unfold LibRepA.slot_repA in SR9. rewrite NTH9i, PWi in SR9.
      cbn [h_kind h_p h_n LibRepA.kind_ofA] in SR9.
      destruct SR9 as (_ & _ & ILA9 & SRS9).
      destruct ILA9 as ([[psb9 Asb9] ksb9] & Hbi9 & Epi9 & Hni9). unfold ab3_addr, ab3_size in Epi9, Hni9. cbn [fst snd] in Epi9, Hni9.
      assert (HbL9 : In (psb9, Asb9, ksb9) (ac_lb F ++ LA9 ++ LBL9))
        by (apply in_or_app; right; apply in_or_app; left; apply A_refileIG.pay_arena_InA; exact Hbi9).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m9 psb9 Asb9 ksb9 pv 112 HP9
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ HbL9)
                  ltac:(clear - Epi9; lia) ltac:(clear - Epi9 Hni9; lia) ltac:(lia)) as (_ & _ & RPV9 & WPV9).
      unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz, ZiRepA.srep_infA_at_hz in SRS9.
      destruct SRS9 as (ist9' & _ & Sx9 & Wx9 & hx9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SH9).
      destruct SH9 as (SZP9 & _).
      (* ---- the hn word (s1 + 504) and the parked words carried to m9 ---- *)
      assert (CLs : forall A k, ac_sp F <= A -> A + k <= ac_sp F + 536 ->
                    forall a, A <= a < A + k -> aclientA AI F (winVA F) a).
      { intros A k H1 H2 a Ha. apply AU_A21_libF.aclient_stk; [clear - Ha H1 H2 SPAB AB47; lia| apply NWs; clear - Ha H1 H2 ES1; lia]. }
      assert (HN3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m3 (ac_sp F + 504) [C8 w2]).
      { eapply rw_cells_transport; [exact HC2| exact MU3| exact WM3|]. cbn [cells_size csize Nat.add disjoint_from]. split; [lia| exact I]. }
      assert (CL504 : forall a, ac_sp F + 504 <= a < ac_sp F + 504 + Z.of_nat (cells_size [C8 w2]) -> aclientA AI F (winVA F) a)
        by (intros a Ha; cbn [cells_size csize Nat.add] in Ha; apply (CLs (ac_sp F + 504) 8); clear - Ha; lia).
      assert (HN7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m7 (ac_sp F + 504) [C8 w2]).
      { apply (AU_A21_libF.rw_cells_presFA AI F _ m6 m7 _ _ PR67 CL504).
        apply (AU_A21_libF.rw_cells_presFA AI F _ m5 m6 _ _ PR56 CL504).
        apply (AU_A21_libF.rw_cells_presFA AI F _ m4 m5 _ _ PR45 CL504).
        exact (AU_A21_libF.rw_cells_presFA AI F _ m3 m4 _ _ PR23 CL504 HN3). }
      assert (HNZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mZ (ac_sp F + 504) [C8 w2]).
      { eapply rw_cells_transport; [exact (AU_A21_libF.rw_cells_presFA AI F _ m7 m8 _ _ PR78 CL504 HN7)| exact MU8Z| exact WM8Z|].
        cbn [cells_size csize Nat.add disjoint_from]. clear - ES1. split; [lia| split; [lia| exact I]]. }
      pose proof (AU_A21_libF.rw_cells_presFA AI F _ mZ m9 _ _ PRZ9 CL504 HNZ) as HN9.
      rewrite HW2 in HN9.
      pose proof (c8_lo20 m9 _ hnv HNR HN9) as HB9.
      destruct (words5_split20 mZ _ _ _ _ _ _ SPK') as (_ & _ & _ & W160 & W168).
      assert (S160Z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mZ (ac_sp F + 160)
                        [C8 (wz (Z.shiftr (pv + 32) 3 + SHB)); C8 (wz (Z.shiftr (pv + 8) 3 + SHB))]).
      { apply words2_20; [eapply AU_A02_proof.rw_cells_eqaddrA; [exact W160| ring]
                         | eapply AU_A02_proof.rw_cells_eqaddrA; [exact W168| ring]]. }
      assert (S1609 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m9 (ac_sp F + 160)
                        [C8 (wz (Z.shiftr (pv + 32) 3 + SHB)); C8 (wz (Z.shiftr (pv + 8) 3 + SHB))]).
      { eapply (AU_A21_libF.rw_cells_presFA AI F _ mZ m9 _ _ PRZ9); [| exact S160Z].
        intros a Ha; cbn [cells_size csize Nat.add] in Ha; apply (CLs (ac_sp F + 160) 16); clear - Ha; lia. }
      assert (S2329 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m9 (ac_sp F + 232) [C8 (wz (pv + 32))]).
      { eapply (AU_A21_libF.rw_cells_presFA AI F _ mZ m9 _ _ PRZ9); [| exact S232'].
        intros a Ha; cbn [cells_size csize Nat.add] in Ha; apply (CLs (ac_sp F + 232) 8); clear - Ha; lia. }
      rewrite PWS7 in CUR9. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.zi_cursorsA in CUR9.
      destruct CUR9 as (CI1 & CI2 & CI3 & CI4).
      assert (FP4 : fpA F RNG4)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG3 RNG4 RNG4 _ st4 m9 _
                    AOKs MC9 FPK4 FP3).
      pose proof FP4 as (FSTK4 & FSTKS4 & FIMG4 & FIMGS4 & FFK4 & FV4' & FVS4 & FFR4 & FFRS4).
      (*      walk2's frame context at any footprint over the stack and the image, in a cleared context *)
      pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.sc_bases as (_ & SCB2' & _).
      assert (CTXK : forall RNGx, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGx (ac_lo F)
                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) - ac_lo F) ->
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGx OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
                       AU_A20_walk2.au20_ctx2 RNGx (ac_sp F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE (B2 + 16)).
      { intros RNGx RS RI. unfold AU_A20_walk2.au20_ctx2.
        clear - RS RI SCB2' ALO LOS AR S1T ES1 SPAB AB47 BK22' BT22. unfold ARM_STACK_A in *.
        split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RS| lia| lia]
               | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RI| lia| lia]]. }
      pose proof (CTXK RNG4 FSTK4 FIMG4) as CTX4.
      (* ==== target_run+0x1634 (back from inflate): the shadow checks, produced ; note(V, "inf_push wb=..") ==== *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (AU_A20_walk2.au20_r FR5 fc5 (ac_sp F) (V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE
                (B2 + 16) _ RNG4 m9 pv (zr_rc zr) _ (zlength inb) _ _ (hnv mod 256) (zlength inb - zr_consumed zr)
                (((fst (A_hsiteS.u8DA d3) + 256 * fst (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d3)))) mod 16385)
                 - zlength (zr_output zr))).
      + exact CTX4.
      + exact PVP7.
      + clear - Epi Hni BTs AR. lia.
      + exact PV87.
      + left. clear - Epi Hni BTs ALO LOS AR. unfold ARM_STACK_A in *. lia.
      + clear - Epi Hni BKs. sep20.
      + left. clear - Epi Hni BTs ALO LOS AR. unfold ARM_STACK_A in *. sep20.
      + exact RCR.
      + clear - OLN. unfold ZIface.zlength, Prelim.zlength in *. lia.
      + match goal with |- ?x mod 16385 < 16385 => pose proof (Z.mod_pos_bound x 16385 eq_refl) as Hm; clear - Hm; lia end.
      + clear - IL. unfold ZIface.zlength, Prelim.zlength in *. lia.
      + clear - FLR. pose proof (flush_rng20b _ FLR). lia.
      + clear - FLR. unfold AU_A20_walk1.AU20_FLUSHES. lia.
      + pose proof (Z.mod_pos_bound hnv 256 eq_refl) as Hm. clear - Hm. lia.
      + clear - IL CNS. unfold ZIface.zlength, Prelim.zlength in *. lia.
      + exact MI9.
      + exact S1609.
      + exact S2329.
      + exact HB9.
      + exact CI2.
      + exact CI4.
      + exact (shz0_gran20A m9 pv 112 1 SZP9 PV87 ltac:(clear - PVP7; lia) ltac:(clear - Epi Hni BTs AR; lia)
                 ltac:(apply Z.leb_le; reflexivity) ltac:(apply Z.leb_le; reflexivity)).
      + exact (shz0_gran20A m9 pv 112 4 SZP9 PV87 ltac:(clear - PVP7; lia) ltac:(clear - Epi Hni BTs AR; lia)
                 ltac:(apply Z.leb_le; reflexivity) ltac:(apply Z.leb_le; reflexivity)).
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RPV9| lia| lia].
      + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in WPV9.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact WPV9| |];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
          clear - PVP7 PV87; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
      + apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        exact (p20cutA F RNG d s s0 m AOK ES1 S1T c ROOM0 PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ SMF3x VIM VAB SMF0 SMF32 AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ist d2 st2 RNG2 m2 c2 pv MF2 HSK PVP SLT HNR NTH2 PWS2 TOP w2 HW2 FPK2 LA2 LBL2 HP2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 IN2L2 BK12 BT12 BK22 BT22 BK12' BK22' m3 WM3 H360 inb d3 RNG3 m4 c3 EH3 EA3 MF23 ILEN PR23 WM4 FPK23 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 PR67 WM7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf PSL7 PSC7 PRA7 WM47 DVB LA7 LBL7 IB17 IB27 IB37 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi Asb ksb LA07 r17 r27 r37 r47 B27 B37 B47 Epi Hni PVP7 PV87 PVT7 BKs B1s BTs AR IL FLR kf KF mZ WMz SPK' S232' m8 MU8Z WM78 WM8Z LWfile LWbuf DIC HP8 PR78 BT17 BK17 ELA7 DSI FLB CAPR RMC OPR ILZ ist4 zr hd4 d4 st4 RNG4 FPK4 e0 e1 e2 e10 e11 e12 e13 FR5 fc5 m9 nb junk5 FRM5 RCR ED5 AN5 NBF NBND MC9 PRZ9 SO9 CNS OLN OBY OCL WF9 IB19 IB29 IB39 DH9 NTH9i Asb9 ksb9 Epi9 Hni9 CLs W160 W168 S1609 S2329 FP4 SCB2' CTXK).
  Qed.

  Theorem push_A_r2 : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIBA HPA AI glob_shzA 20%N.
  Proof.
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
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 20%N d)
      with (zstepD 20%N d).
    rewrite Z20. unfold ZArmsGen.op_inf_push.
    change (ZArmsGen.want_inf (amallocD RESV) afreeD psa_so set_so_psa)
      with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_infA RESV).
    unfold arm_regsA. rewrite <- AU20_ENTRY_arm.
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
    assert (CTX : AU_A20_walk1.au20_ctx RNG (ac_sp F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE (A1 + 16) (A2 + 16)).
    { unfold AU_A20_walk1.au20_ctx. rewrite SCB1, SCB2.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
      split; [lia|]. split; [lia|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
      split; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG| lia| lia| exact FIMG| lia| lia]. }
    (* ==== target_run+0x1488: hn := 0 (s1 + 504) ; want_inf(V, &hn) ==== *)
    eapply (AU_A20_walk1.au20_e FR fc (ac_sp F) (V_A F) _ _ _ _ _ RNG m w504); [exact CTX| exact MI| exact S504|].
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
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A
                ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A,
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
    (* ==== want_inf(V, &hn): ed.3, hn = s1 + A_SCR4 ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (WI3 F RNG d s m1 c LA LBL errv (ac_sp F + 504));
        first [ exact AOKs | exact FP | exact MO1 | exact DI | exact SMF0 | exact SMF3x | exact PRG | exact ROOM0 | exact ARS
              | exact ES1 | exact SZWI | exact SWWI | exact FRM
              | (right; split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; rewrite ES1; reflexivity|];
                 split; [exists (wz 0); exact H504|]; split; [exact SZhn|]; split; lia)
              | (apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity])
              | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
    cbv beta. intros [w d2] st2 RNG2 ms2 (FPLE2 & PO2).
    cbv beta iota in PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2
                     & PR2 & DI2 & MF2 & WVW & HNC & HSK & WRES).
    rewrite (MState.ret_pc_even AU_A20_walk1.AU20_RET_WI) by (unfold AU_A20_walk1.AU20_RET_WI; first [lia | reflexivity]).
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
    pose proof FPLE2 as FPK2.   (* want_inf's post: fpk already *)
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 d2 st2 m2 c2) MC2)
      as (LA2 & LBL2 & errv2 & MO2).
    pose proof MO2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & SPC2 & MI2
                       & STK2 & AUX2 & RT2 & SZS2 & SW2 & SZV2 & GS2 & VH2 & PEN2).
    assert (AF2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d2).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame; [exact (AU_A16_proof.mf_of_mfA _ _ _ MF2)|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2_proof.vmc_wf_ofA LIBA HPA AI glob_shzA
                  F RNG2 d2 st2 m2 c2 AOKs MC2) as VWF2.
    destruct w as [[[[slot hnv] z] ist]|].
    2: { (* ===== want_inf gave NULL: the accounting tail with rc 2 ===== *)
      subst pv. cbn [fst]. cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
      change DSL_SKIP with 2.
      eapply (AU_A20_walk1.au20_w0 FR2 fc2 (ac_sp F) (V_A F) _ RNG2 m2).
      unfold AU_A20_walk1.AU20_TAIL.
      change (addr! (AddrAU.f_target_run + 0x35e4)) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP.
      erewrite regs_spA by exact ES1.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_clamp _ F RNG2 c2 FR2 fc2 VWF2 m2 20 2).
      - lia.
      - lia.
      - exact (conj AOK (conj ES1 (conj S1T (conj FP2 PSL2)))).
      - exact V2.
      - exact MI2.
      - change (Z.min 2 2) with 2.
        exact (AU_A15_exit.exit_hnA LIBA HPA AI glob_shzA LR_FRAMEc LR_VM LAWS 20%N F RNG RNG2 d d2 st2 m m2 c2 2
                 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR2 fc2 AOK ES1 TOP FRM2 ltac:(lia) NOK NLE NSK FPK2 MC2 PSL2 PSC2 PRA2 DI2 AF2). }
    (* ===== want_inf gave the slot's stream at pv ===== *)
    destruct WRES as (PVP & SLT & HNR & NTH2 & PWS2).
    pose proof SCR2 as (T12 & T22 & T32 & T42 & LA02 & r1 & r2 & r3 & r4 & B1 & B2 & B3 & B4 & k1 & k2 & k3 & ELA2
                        & SI2 & SO2' & SD2 & SW2' & K12 & K22 & K32).
    cbn [fst]. cbv beta iota. rewrite T12, T22. cbn [andb negb].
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
    assert (CTX2 : AU_A20_walk1.au20_ctx RNG2 (ac_sp F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE (B1 + 16) (B2 + 16)).
    { unfold AU_A20_walk1.au20_ctx. rewrite SCB1, SCB2.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
      split; [lia|]. split; [lia|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| lia| lia]|].
      split; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG2| lia| lia| exact FIMG2| lia| lia]. }
    destruct (scio_slotA F m2 PSL2) as (SL424 & SL440). rewrite ES1 in SL424, SL440.
    assert (SCI2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m2
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE + 1192) [C8 (wz (B1 + 16))])
      by (rewrite SCB1; exact SI2).
    assert (SCO2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m2
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE + 1216) [C8 (wz (B2 + 16))])
      by (rewrite SCB2; exact SO2').
    pose proof PSC2 as (_ & _ & (j3s & SC3) & _).
    destruct (cb_word_headA m2 _ 8 j3s ltac:(lia) SC3) as (w360 & S360).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3 in S360. rewrite ES1 in S360.
    (* ==== target_run+0x1498: s2 := s ; sc_in, sc_out non-NULL ; slot 360 := op ; stage_bytes(V, sc_in, 0x2000, 2) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (AU_A20_walk1.au20_w FR2 fc2 (ac_sp F) (V_A F) _ _ _ _ _ RNG2 m2 pv (Z.of_N 20) w360);
      [exact CTX2| lia| lia| exact MI2| exact SL440| exact SCI2| exact SL424| exact SCO2| exact S360|].
    intros m3 MU3 WM3 MI3 H360.
    replace (ac_sp F + 368) with (ac_sp F + 360 + 8) in MU3 by lia.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* ---- the invariant across the op store (s1 + 360, scratch run 3) ---- *)
    assert (MO3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo LIBA HPA AI glob_shzA F RNG2 d2 st2 m3 c2 LA2 LBL2 errv2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.minvo_hnA LIBA HPA AI glob_shzA LR_FRAMEc GS_FRAME
                  F RNG2 d2 st2 m2 m3 c2 LA2 LBL2 errv2 (ac_sp F + 360) AOKs MO2 MU3 WM3 MI3 ltac:(lia) ltac:(lia)).
    assert (SI3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m3 AddrAU.d_sc_in [C8 (wz (B1 + 16))]).
    { eapply rw_cells_transport; [exact SI2| exact MU3| exact WM3|].
      cbn [cells_size csize Nat.add disjoint_from]. split; [lia| exact I]. }
    (* ==== inb <- stage SC_IN K_ZBUF (sp = ac_sp F) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (STAGE F RNG2 d2 st2 m3 c2 LA2 LBL2 errv2 0%nat (B1 + 16) K_ZBUF (ac_sp F));
        [ exact AOKs | exact FP2 | exact MO3 | exact DI2
        | rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_prog _ _ _ MF2); exact PRG
        | lia | exact SI3 | lia | right; reflexivity
        | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A; lia | lia
        | clear - A32; Z.div_mod_to_equations; lia
        | vm_compute; reflexivity | exact FRM2 ]. }
    cbv beta. intros [inb d3] st3 RNG3 ms3 (FPLE3 & ES3 & PO3). subst st3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_postAo in PO3. cbv beta iota in PO3.
    destruct PO3 as (y0 & y1 & y2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y3 & y4 & y5 & y6 & FR3 & fc3 & m4 & c3 & -> & FRM3 & MO4
                     & EH3 & EA3 & DK3 & MF23 & DI3 & ILEN & IBY & DICTB3 & PR23 & MU4 & WM4).
    cbn [fst snd].
    rewrite (MState.ret_pc_even AU_A20_walk1.AU20_RET_ST) by (unfold AU_A20_walk1.AU20_RET_ST; first [lia | reflexivity]).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le (ac_L F) _ _ FPLE3) as FPK23.
    assert (FP3 : fpA F RNG3)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG2 RNG3 RNG2 _ _ m2 AOKs HP2 FPK23 FP2).
    assert (MC4 : MemInvAc LIBA HPA AI glob_shzA F RNG3 d3 st2 m4 c3)
      by (apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG3 d3 st2 m4 c3));
          exists LA2, LBL2, errv2; exact MO4).
    pose proof DK3 as (KP3 & _).
    assert (PRG3 : 0 < zlength (d_prog d3)).
    { rewrite KP3, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_prog _ _ _ MF2). exact PRG. }
    pose proof (fun Q RNG m x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 =>
                  AU_A20_walk1.au20_u8 FR3 fc3 (ac_sp F) (V_A F) Q RNG m x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31) as U8.
    (* ==== oc <- dsl_bounded Lz SC_OUT: two dsl_u8 calls (lo, hi) and the mod ==== *)
    unfold DslPrimD.dsl_bounded, DslPrimD.dsl_u16.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (fun Q RNG m x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 =>
              proj1 (U8 Q RNG m x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31)).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    eapply (u8_step20A F RNG3 d3 st2 m4 c3); [exact AOK| exact FP3| exact MC4| exact PRG3|].
    intros m5 z1 z11 z12 z13 z14 z15 MC5 PR45 MU5 WM5 MI5.
    rewrite (MState.ret_pc_even AU_A20_walk1.AU20_RET_U1) by (unfold AU_A20_walk1.AU20_RET_U1; first [lia | reflexivity]).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (fun Q RNG m x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 =>
              proj1 (proj2 (U8 Q RNG m x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31))).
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
    (* ==== fl <- dsl_choice 5: the third dsl_u8 call (b) and the mod ==== *)
    rewrite (MState.ret_pc_even AU_A20_walk1.AU20_RET_U2) by (unfold AU_A20_walk1.AU20_RET_U2; first [lia | reflexivity]).
    unfold DslPrimD.dsl_choice.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (fun Q RNG m x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 =>
              proj2 (proj2 (U8 Q RNG m x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31))).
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
    (* ==== hd <- hd_get (is_head ist) = t <- zget ;; ret (hd_lookup ..) ==== *)
    unfold ZArmsGen.hd_get.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG3 _ (fun d0 => (d_t d0, d0)));
      [intros s0'; reflexivity|].
    cbn [fst snd].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbn [fst snd].
    (* ==== the call (au20_zf, then inflate_push_siteA_r2): the facts at m7 ==== *)
    rewrite (MState.ret_pc_even AU_A20_walk1.AU20_RET_U3) by (unfold AU_A20_walk1.AU20_RET_U3; first [lia | reflexivity]).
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
                   = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
      by (rewrite KHC, KHB, KHA, KH3; exact NTH2).
    assert (PWS3 : nthN slot (pws c3) 0 = pv) by (unfold pws; rewrite EH3; exact PWS2).
    match type of MC7 with MemInvAc _ _ _ _ _ _ _ _ _ ?cc => set (c7 := cc) in * end.
    assert (PWS7 : nthN slot (pws c7) 0 = pv) by exact PWS3.
    assert (SLTi : (N.to_nat slot < 16)%nat) by lia.
    assert (NTHi : nth (N.to_nat slot) (d_h (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d3))))))) h_empty
                   = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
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
    unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz, ZiRepA.srep_infA_at_hz in SRS7.
    destruct SRS7 as (ist' & SEQ7 & Sx & Wx & hx & ZS7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SH7).
    destruct SH7 as (SZP0 & _).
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
    { apply words5_20;
        [ eapply AU_A02_proof.rw_cells_eqaddrA; [exact Q136| ring]
        | eapply AU_A02_proof.rw_cells_eqaddrA; [exact Q144| ring]
        | eapply AU_A02_proof.rw_cells_eqaddrA; [exact Q152| ring]
        | eapply AU_A02_proof.rw_cells_eqaddrA; [exact Q160| ring]
        | eapply AU_A02_proof.rw_cells_eqaddrA; [exact Q168| ring] ]. }
    pose proof (AU_A26_frame.cb8_c8_26 m7 _ _ SC27) as S232.
    (* ---- sc_in / sc_out cells and the staged bytes at m7 ---- *)
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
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
    pose proof (Z.mod_pos_bound (fst (A_hsiteS.u8DA (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d3)))))) 5 ltac:(lia)) as FLR.
    destruct (flush_sh20A m7 _ (GS_FL20 m7 GS7) FLR) as (kf & SHF & KF).
    pose proof FP3 as (FSTK3 & FSTKS3 & FIMG3 & FIMGS3 & FFK3 & FV3' & FVS3 & FFR3 & FFRS3).
    assert (CTX3 : AU_A20_walk1.au20_ctx RNG3 (ac_sp F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE (B1 + 16) (B2 + 16)).
    { nodj20. unfold AU_A20_walk1.au20_ctx. rewrite SCB1, SCB2.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
      split; [lia|]. split; [lia|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK3| lia| lia]|].
      split; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG3| lia| lia| exact FIMG3| lia| lia]. }
    (* ==== target_run+0x1500: the cursors, the parked addresses, the cap, the flush ; jal inflate ==== *)
    rewrite cap_eq20 by (clear - LOR HIR; lia).
    rewrite (flush_eq20 _ BBR).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (AU_A20_walk1.au20_zf FR3 fc3 (ac_sp F) (V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE (B1 + 16) (B2 + 16) _ RNG3 m7 pv (zlength inb)
              (fst (A_hsiteS.u8DA d3)) (fst (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d3))))
              (fst (A_hsiteS.u8DA (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d3)))))) kf ni0 ai0 no0 ao0
              w136 w144 w152 w160 w168 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk j27))).
    - exact CTX3.
    - exact PVP7.
    - clear - Epi Hni BTs AR. lia.
    - exact PV87.
    - left. clear - Epi Hni BTs ALO LOS AR. unfold ARM_STACK_A in *. lia.
    - clear - Epi Hni BKs. sep20.
    - left. clear - Epi Hni BTs ALO LOS AR. unfold ARM_STACK_A in *. sep20.
    - left. clear - SCB2 Epi BKs. lia.
    - left. clear - SCB2 ALO LOS AR. unfold ARM_STACK_A in *. lia.
    - clear - Epi Hni BKs FLR. sep20.
    - left. clear - ALO LOS AR FLR. unfold ARM_STACK_A in *. sep20.
    - split; [zlenS; lia| zlenS; lia].
    - exact LOR.
    - exact HIR.
    - exact BBR.
    - exact MI7.
    - exact S392.
    - exact SL440'.
    - rewrite SCB1. exact SI7.
    - exact SL424'.
    - rewrite SCB2. exact SO7'.
    - exact SPK.
    - exact S232.
    - exact C0.
    - exact C24.
    - pose proof (shz0_gran20A m7 pv 112 0 SZP0 PV87 ltac:(lia) ltac:(clear - Epi Hni BTs AR; lia) ltac:(lia) ltac:(lia)) as X0.
      rewrite Z.mul_0_r, Z.add_0_r in X0. exact X0.
    - exact (shz0_gran20A m7 pv 112 1 SZP0 PV87 ltac:(lia) ltac:(clear - Epi Hni BTs AR; lia) ltac:(lia) ltac:(lia)).
    - exact (shz0_gran20A m7 pv 112 3 SZP0 PV87 ltac:(lia) ltac:(clear - Epi Hni BTs AR; lia) ltac:(lia) ltac:(lia)).
    - exact (shz0_gran20A m7 pv 112 4 SZP0 PV87 ltac:(lia) ltac:(clear - Epi Hni BTs AR; lia) ltac:(lia) ltac:(lia)).
    - exact SHF.
    - exact KF.
    - exact FIMG3.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RPV| apply Z.le_refl| clear - RPV; lia].
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in WPV.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact WPV| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PVP7 PV87; Z.div_mod_to_equations; lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMGS3| |];
        unfold shadow_of, AU_A20_walk1.AU20_FLUSHES; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
        clear - FLR; Z.div_mod_to_equations; lia.
    - intros mZ MUz WMz MIz C0' C24' SPK' S232' y12 y13 y14 y15.
      exact (p20cutD F RNG d s s0 m AOK ES1 S1T c ROOM0 PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ SMF3x U2 U1 VIM VAB SMF0 SMF32 ATR AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ist d2 st2 RNG2 m2 c2 pv MF2 HSK PVP SLT HNR NTH2 PWS2 TOP w2 HC2 HW2 FPK2 LA2 LBL2 HP2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 IN2L2 BK12 BT12 BK22 BT22 BK12' BK22' m3 MU3 WM3 H360 inb d3 RNG3 y0 y1 y2 b6 b7 y3 y4 y5 y6 FR3 fc3 m4 c3 FRM3 EH3 EA3 MF23 DI3 ILEN IBY PR23 WM4 FPK23 FP3 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 MC7 PR67 WM7 MI7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf PSL7 PSC7 PRA7 WM47 DVB LA7 LBL7 errv7 MO7 SCR7 HP7 HA7 LX7 AEF7 IB17 IB27 IB37 STK7 RT7 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi psb Asb ksb Hbi Epi Hni PVP7 PV87 PVT7 HbL BKs B1s BTs AR SI7 SO7' IL BY7 FLR kf KF mZ MUz WMz MIz C0' C24' SPK' S232' y12 y13 y14 y15).
  Qed.

  (* ===================================================================== *)
  (** ** THE ROW (RA-1 edition 2): AU_A20_stmt by ArmBudA.arm_stmtAxB_of0 (                    BK20 / BKK20 at
         (fun _ => True),    ; as AU_A16_proof) *)
  (* ===================================================================== *)
  Variable exit_kitA : mem -> Prop.
  Hypothesis BK20 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf
                      (fun _ => True) 20%N.
  Hypothesis BKK20 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf
                       (fun _ => True) 20%N.

  Theorem AU_A20_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A20.AU_A20_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
                           AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A20.AU_A20_stmt.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of0; [exact BK20| exact BKK20|].
    exact push_A_r2.
  Qed.
End Arm20AI.
