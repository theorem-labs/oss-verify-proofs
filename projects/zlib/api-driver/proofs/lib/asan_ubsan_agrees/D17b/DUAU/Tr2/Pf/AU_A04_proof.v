(*                        (row AU_A04,              ;         R1, R3,    ,    ,    ,     ,     ): THE AU_A04 ROW PROOF, module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_proof. COMPLETE (Qed throughout; Print Assumptions = the 13
   kernel primitives). Top theorem AU_A04_proof : D17b.DUAU.Tr2.Seg.AU_A04.AU_A04_stmt (RA-1 ed.2, at the AU instance),
   pinned by `Proof using` (           ). Section hypotheses (           's     list): Z4, LRF, LRV, GSF, ACIF, ACIB, WSITE,
   HSITE, DPAR, DPEND, NSITE, RSITE, NMSG, ERRL, ACCT, MPSd, REFILE, HEAPFK (             ; AU_A07 / A17 / A20 / A24's text),
   FKSHW (         's text; deflatePending ED.3 / dpend4A ED.2 take the band's shadow writability), BK4, BKK4. The main path: want_def, the hset, the u16 reads, deflateParams (        's dpar4A), deflatePending (dpend4A),
   dsl_note (note4A), dsl_report for a non-empty output (report4A), note_msg (msg4A), the cursor clears (         's
   Sp/A4_curA.cur_closeA, three times), the skip and the accounting exit. The core is cut into Section lemmas (tail4_msg,
   tail4_m14, tail4_note, tail4_pend, tail4_m7, tail4_some, skip4; statements printed at the cut by                ) so that
   every sentence stays under the     limit.
   ARM 4 (OP_DEF_PARAMS) of the r2 ASan+UBSan target_run; symbol plus offset only.
   Route: the core dparams_AU4 is the AU P FORM ArmBudPA.arm_stmtAxTP 4 (bud_pre last: the deflateParams site's two model
   guards need dsk_blk, which only bud_pre's dblk gives, through BlkSiteA.want_def_site_blk_preA; 11-15 Both A4A.params_AP is
   arm_stmtAxP 4 for the same reason), lifted by ArmBudPA.arm_stmtAxB_ofTP at BudKeepC.PSd with BK4 / BKK4 / MPSd (the keep
   rule of                   ). Machine pieces:                 (evtF form); the reads by the placed AU site proof
   Sites/dsl_u8_specA_r2_proof through Pf/AU_A05_lib.u8_contA (         ); the op word's store and the hn word's store closed
   by Sp/A_hnslotA (         ) as in          's AU_A05_proof and             's AU_A13_proof; the tail by
   Sites/acct_post_r2.acct_post_clamp_r2A_stmt (the accounting tail at target_run+0x35e4). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_ksiteS A_hnslotA LibRepAP AKitDefs LibRepDefA A_refileA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require LibRepDef_r2_proof.   (* set_nth_nth_same, full name *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_pieces Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen ZArmsD DslRunD DslZlibDA DslZlibD BudDef BlkDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A04.   (* the row statement, RA-1 ed.2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_def_siteA_r2 deflateParams_siteO_r2 deflatePending_siteO_r2
  note_siteA_r2 report_siteGP_r2 acct_post_r2 acct_tailK_r2 hset_siteA_r2 deflate_push_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_notemsgS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA ArmBudPA BlkSiteA StackA ShadowWrA ASpFrame LayoutA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA A_hsiteA A_zallocA AFpZoneA ArmKit25A ArmKitM1A ArmKitM2A
  A_ksiteA A_tr_T1 A_cstrWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF AU_A21_lib AU_A05_lib AU_A02_proof AU_A04_walkF AU_A04_dp AU_A04_tl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A16_proof.   (* report_line_lenSD, nm_line_lenSD *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpApiU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_refileS A4_curA A_fkbandA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmBandA ASpKit ASpKitB ArmTopKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_tailK_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BudKeepC BlkKeepC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Module W4 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_walkF.
Module L5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A05_lib.
Module LF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.
Module HS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.
Module IK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.
Module EX := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.
Module K25 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.
Module HN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module WD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.
Module AP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.
Module MA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.
Module ZA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.
Module DSt := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.
Module SF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.

(* ===================================================================== *)
(** ** image-free helpers (    copies, each with its source)               *)
(* ===================================================================== *)
(** the entry: op-table word 4 *)
Lemma AU4_ENTRY_arm : W4.AU4_ENTRY = A_ARM_ENTRY 4.
Proof. vm_compute. reflexivity. Qed.

(** the note's D-state step keeps the slots, the tables and the program, and adds the line to the out count
    (note_siteA_r2.vnote_dA; AU_A20_rih vnote_dA_out_bytes20A's count,    ) *)
Lemma vnote_keep4 : forall l (d : DS),
  DSt.d_h (NS.vnote_dA true l d) = DSt.d_h d /\ DSt.d_t (NS.vnote_dA true l d) = DSt.d_t d
  /\ DSt.d_prog (NS.vnote_dA true l d) = DSt.d_prog d
  /\ DSt.d_out_bytes (NS.vnote_dA true l d) = DSt.d_out_bytes d + zlength l.
Proof.
  intros l d. unfold NS.vnote_dA. destruct d; cbn -[Z.ltb Z.add zlength].
  destruct d_terse; [repeat split; reflexivity|].
  match goal with |- context [if ?c then _ else _] => destruct c end; repeat split; reflexivity.
Qed.

(** want_def's free traces are listed traces of the run's layout (            's AU_A13_proof d2w_free_inA) *)
Lemma d2w_free_in4 {rc : runConstT} : forall L, atraces_okA L ->
  Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; r]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L))
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AKitDefs.D2W_FREE_RAS.
Proof.
  intros L H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AKitDefs.D2W_FREE_RAS.
  repeat apply Forall_cons; try apply Forall_nil; cbv beta; apply (atraces_inA L _ H); unfold ATRACES_A;
    repeat (first [left; reflexivity| right]).
Qed.

(** a site's stack room from the arm's (AU_A13_proof stk_room_subA, from          's AU_A16_proof l.354) *)
Lemma stk_room_sub4 {rc : runConstT} : forall (m : word -> option byte) sp STK STK', 0 < STK' <= STK -> STK <= sp -> sp <= 2^60 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m sp STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw psegs m sp STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m sp STK'
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw psegs m sp STK'.
Proof.
  intros m sp STK STK' H1 H2 H3 Z0 W0.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw in *.
  split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact Z0]
         | eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub psegs); [| | | | | exact W0]]; lia.
Qed.

(** V lies in the arm's fake frame, below ATOP (AU_A13_proof Vtop_A, from AU_A16_proof l.384) *)
Lemma Vtop4 {rc : runConstT} : forall F, actx_okA F -> V_A F + A_V_SIZE <= ATOP.
Proof.
  intros F AOK. pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & (cf & INF & VSZ) & _).
  pose proof (FKA _ INF) as BK.
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
  pose proof (@ATOP_lo rc) as AL. unfold V_A in *. lia.
Qed.

(** bytes and writability kept pointwise (AU_A13_proof bytes_at_keepA / wr_at_keepA) *)
Lemma bytes_at_keep4 : forall (m m' : word -> option byte) A bs,
  (forall i, (i < length bs)%nat -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + Z.of_nat i)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + Z.of_nat i))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m A bs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m' A bs.
Proof.
  intros m m' A bs K (H0 & H1 & H). split; [exact H0|]. split; [exact H1|]. intros i Hi.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd in *. rewrite (K i Hi). exact (H i Hi).
Qed.
Lemma wr_at_keep4 : forall (m m' : word -> option byte) A n,
  (forall i, 0 <= i < n -> wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + i)) <> None ->
                           wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + i)) <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m A n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m' A n.
Proof.
  intros m m' A n K (H0 & H1 & H). split; [exact H0|]. split; [exact H1|]. intros i Hi. apply K; [exact Hi| exact (H i Hi)].
Qed.

(** the scratch run SCR4 (32 bytes at s1 + 504, s1 32-aligned) has four shadow bytes; its first word one (AU_A13_proof) *)
Lemma nshz_scr4_4 : forall s1, s1 mod 32 = 0 -> 0 <= s1 -> nshz (s1 + 504) 32 = 4%nat /\ nshz (s1 + 504) 8 = 1%nat.
Proof.
  intros s1 S32 S0. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  replace ((s1 + 504 + 32 - 1) / 8 - (s1 + 504) / 8 + 1) with 4 by (clear - S32 S0; Z.div_mod_to_equations; lia).
  replace ((s1 + 504 + 8 - 1) / 8 - (s1 + 504) / 8 + 1) with 1 by (clear - S32 S0; Z.div_mod_to_equations; lia).
  split; reflexivity.
Qed.

(** the model's choice reads in u8 terms (AU_A05_lib.u5_choiceA's proof, at any nonzero bound) *)
Lemma choiceDA_u8_4 : forall (n : N) (d : DS), n <> 0%N ->
  HS.choiceDA n d = ((Z.to_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)) mod n)%N,
                     snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)).
Proof.
  intros n d NZ. unfold HS.choiceDA. destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d) as [a d1].
  cbn [fst snd]. destruct (n =? 0)%N eqn:E; [apply N.eqb_eq in E; contradiction| reflexivity].
Qed.

(** the u16 read at SC_OUT: two u8 mod 16385 (AU_A05_lib.u5_boundedA's proof at the cap SC_OUT) *)
Lemma u4_boundedA : forall (d : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.boundedDA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.SC_OUT d =
  ((Z.to_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)
            + 256 * fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d))))
     mod 16385)%N,
   snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)))).
Proof.
  intros d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.boundedDA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.u16DA.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d) as [a d1]. cbn [fst snd].
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d1) as [b d2]. cbn [fst snd]. reflexivity.
Qed.

(** deflatePending's two cells hold the model's values on every path when the arm stored 0 first (my UBSan U_A04 core's
    pend_cells4, 11-15 D17b/DP/Sp/P_dquery.v l.106 pend_cells11) *)
Lemma pend_cells4A : forall ds rcv p b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds = (rcv, p, b) ->
  (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 p) = Z_to_bv 64 p
  /\ (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 b) = Z_to_bv 64 b.
Proof.
  intros ds rcv p b E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m in E.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.deflateStateCheck ds); [injection E as <- <- <-; split; reflexivity|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- <- <-; split; reflexivity.
Qed.

(** a u64 or-ed with a u64 is a u64 *)
Lemma lor_u64_4 : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> 0 <= Z.lor a b < 2^64.
Proof.
  intros a b Ha Hb. split; [apply Z.lor_nonneg; lia|].
  destruct (Z.eq_dec (Z.lor a b) 0) as [E|NE]; [rewrite E; lia|].
  apply Z.log2_lt_pow2; [pose proof (Z.lor_nonneg a b) as H; lia|].
  rewrite Z.log2_lor by lia. apply Z.max_lub_lt.
  - destruct (Z.eq_dec a 0) as [->|NA]; [cbn; lia| apply Z.log2_lt_pow2; lia].
  - destruct (Z.eq_dec b 0) as [->|NB]; [cbn; lia| apply Z.log2_lt_pow2; lia].
Qed.

(** a granule's shadow byte inside a zero-shadow 112-byte run (AU_A13_proof.shz0_at96A at any granule) *)
Lemma shz0_at4 : forall (m : mem) pv (k : nat), pv mod 8 = 0 -> 0 <= pv -> (k < 14)%nat ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m pv 112 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro psegs m (shadow_of (pv + 8 * Z.of_nat k)) [Z_to_bv 8 0].
Proof.
  intros m pv k P8 P0 K Z. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 in Z.
  assert (N14 : nshz pv 112 = 14%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace ((pv + 112 - 1) / 8 - pv / 8 + 1) with 14 by (clear - P8 P0; Z.div_mod_to_equations; lia). reflexivity. }
  rewrite N14 in Z.
  replace 14%nat with (k + (1 + (13 - k)))%nat in Z by lia.
  rewrite !repeat_app in Z. cbn [repeat] in Z.
  pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app _ _ _ _ _) Z)) as ZR.
  pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app _ _ _ _ _) ZR)) as ZM.
  rewrite repeat_length in ZM.
  replace (shadow_of (pv + 8 * Z.of_nat k)) with (shadow_of pv + Z.of_nat k); [exact ZM|].
  rewrite !MA.shadow_of_div. clear - P8 P0. Z.div_mod_to_equations. lia.
Qed.

(** the two levels (b mod 11 - 1, b mod 5) of a byte *)
Lemma lvl_of_u8_4 : forall b, 0 <= b < 256 -> -1 + Z.of_N (Z.to_N b mod 11) = b mod 11 - 1.
Proof. intros b H. rewrite N2Z.inj_mod, Z2N.id by lia. lia. Qed.
Lemma st_of_u8_4 : forall b, 0 <= b < 256 -> Z.of_N (Z.to_N b mod 5) = b mod 5.
Proof. intros b H. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

(* ===================================================================== *)
(** ** the D-state's DEF_USED set (the twin of          's LibRepDefA.minvc_hn_clearA for dsl.c's [hn | DEF_USED]; the
       table agreement by DU A_deffU.dho_set_used, as the DU LibRepDef2_r2_proof.LR_DEF_HN_SET_ok) *)
(* ===================================================================== *)
Section HnSet4.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option (aptrA * Z * Z)) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option (aptrA * Z * Z)) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list (aptrA * Z * Z) -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list (aptrA * Z * Z) -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA).

  Definition def_e_set4 (z : zstrm) (ds : deflate_state) (n : Z) : handle zobj :=
    {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor n DEF_USED |}.

  Theorem lr_def_hn_set4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.rep_lawsA srep_defA srep_infA trepA tfpA ->
    forall (m : mem) (d : DS) ps LA LBL (slot : N) z ds n,
      LIB m d ps LA LBL -> (slot < 16)%N ->
      nthN slot (DSt.d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} ->
      LIB m (DSt.sd_h d (set_nthN slot (DSt.d_h d) (def_e_set4 z ds n))) ps LA LBL.
  Proof.
    intros RL m d ps LA LBL slot z ds n [HA LX] SLT NTH. exists HA.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof NTH as NTHn. rewrite nthN_nth in NTHn.
    pose proof LX as (STC & (TR & SR) & LBLR & PERM & STA & L4 & H16 & PS16 & WA & ZI & BTA).
    set (e' := def_e_set4 z ds n).
    set (i := N.to_nat slot) in *.
    assert (HIN : In (nth i (DSt.d_h d) h_empty) (DSt.d_h d)) by (apply nth_In; lia).
    rewrite set_nthN_set_nth. fold i.
    rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepDef_r2_proof.set_nth_nth_same ps i 0) by lia.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LU_SAME_A_ok srep_defA srep_infA trepA tfpA RL
             m m d ps LA LBL HA i e' (nth i ps 0) LX SLT').
    - rewrite NTHn. apply Permutation_refl.
    - intros a _ _. split; [reflexivity| exact (fun H => H)].
    - pose proof (SR i SLT') as SRi. rewrite NTHn in SRi.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slot_repA in SRi |- *.
      subst e'. unfold def_e_set4. cbn [h_kind h_p h_n] in SRi |- *. exact SRi.
    - intros _ a FS TF. apply (STA i a SLT'); [rewrite NTHn; reflexivity| exact FS| exact TF].
    - intros _ j Hj Nij Pj. intros E. apply (WA j i Hj SLT' Nij Pj); [rewrite NTHn; discriminate| exact E].
    - subst e'. unfold def_e_set4.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileA.zt_slot_ok_refileA d (nth i (DSt.d_h d) h_empty) z ds z ds
               (Z.lor n DEF_USED) ZI HIN); [rewrite NTHn; reflexivity| reflexivity|].
      rewrite NTHn. cbn [h_n]. intros D. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A_deffU.dho_set_used _ n ds D).
    - subst e'. unfold def_e_set4, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bytes_tfp_newA. cbn [h_p]. exact I.
  Qed.

  Theorem minvc_hn_set4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.rep_lawsA srep_defA srep_infA trepA tfpA ->
    forall (hp : option zobj -> Z -> Prop) (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface)
           (glob_shzA : mem -> Prop) (F : actxA) (RNG : EX.footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (slot : N) z ds n,
      MemInvAc LIB hp AI glob_shzA F RNG d s m c -> (slot < 16)%N ->
      nthN slot (DSt.d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2.MemInvAcR LIB hp AI glob_shzA
        (DSt.sd_h d (set_nthN slot (DSt.d_h d) (def_e_set4 z ds n))) F RNG d s m c.
  Proof.
    intros RL hp AI glob_shzA F RNG d s m c slot z ds n (LA & LBL & errv & H) SLT NTH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2.MemInvAcR, MemInvAc.
    exists LA, LBL, errv.
    destruct H as (V & REL & WF & CH & SCR & HP & LR & REST).
    split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact CH|]. split; [exact SCR|]. split; [exact HP|].
    split; [exact (lr_def_hn_set4 RL m d (pws c) LA LBL slot z ds n LR SLT NTH)| exact REST].
  Qed.
End HnSet4.

(* ===================================================================== *)
(** ** arm 4's frame facts: the slot words it reads, the locals band (pend.i at F + 128, bits.i at F + 144) and its
       shadow bytes (shadow_of F + 16 / + 18), the scratch across the stores                                     *)
(* ===================================================================== *)
Module A2P := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.
Module BA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmBandA.

(** four CB bytes as one C4 cell (A_cstrWA.rw_cells_CB8_C8A's proof, 4 bytes) *)
Lemma rw_cells_CB4_C4_4 : forall (m : mem) A bs, rw_cells psegs m A [CB 4 bs] -> rw_cells psegs m A [C4 (le_bytes_to_word bs)].
Proof.
  intros m A bs H. pose proof H as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [HL _].
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le4, le_bytes_to_word.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.bytes_le_to_Z_bound bs) as HR.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.bytes_le_to_Z_nonneg bs) as H0. rewrite HL in HR.
  change (2 ^ (8 * Z.of_nat 4)) with (2^32) in HR.
  rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; lia). rewrite <- HL.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.Z_to_le_bytes_to_Z.
Qed.

(** the skip's two shadow stores inside au4_s3's four (a munch footprint widened) *)
Lemma sub_fp_2_4 : forall a b c d e f g h, sub_fp [(a, b); (c, d)] [(a, b); (e, f); (c, d); (g, h)].
Proof. intros a b c d e f g h x Hx. cbn [outside] in *. tauto. Qed.

Section Help4.
  Context {rc : runConstT}.

  (** the slot words s1 + 200 (bits.i's address) and s1 + 208 (pend.i's), slot run 2's fourth and fifth (AU_A05_lib.slot88A) *)
  Lemma slot200_208_4 : forall F (m : mem), pslotsA F m ->
    rw_cells psegs m (ac_s1 F + 200) [C8 (wz (ac_fr F + 144))] /\ rw_cells psegs m (ac_s1 F + 208) [C8 (wz (ac_fr F + 128))].
  Proof.
    intros F m (sl & SC & _ & R2 & _ & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_skipB m _ _ 3 R2) as K3.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_takeB _ _ _ 1) in K3.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_skipB m _ _ 4 R2) as K4.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_takeB _ _ _ 1) in K4.
    unfold SF.A_SLOT_RUN2 in K3, K4.
    match type of K3 with rw_cells _ _ ?A _ => replace A with (ac_s1 F + 200) in K3 by (cbn; lia) end.
    match type of K4 with rw_cells _ _ ?A _ => replace A with (ac_s1 F + 208) in K4 by (cbn; lia) end.
    cbn [SF.wcells SF.slotsA_run2 map firstn skipn] in K3, K4.
    unfold slots_ctxA in SC. cbv zeta in SC. decompose [and] SC.
    match goal with H : SF.ta_bits sl = _ |- _ => rewrite H in K3 end.
    match goal with H : SF.ta_pend sl = _ |- _ => rewrite H in K4 end.
    split; [exact K3| exact K4].
  Qed.

  (** the slot words s1 + 392 (the shadow offset) and s1 + 424 (sc_out's base), slot run 4's fourth and eighth *)
  Lemma slot392_424_4 : forall F (m : mem), pslotsA F m ->
    rw_cells psegs m (ac_s1 F + 392) [C8 (wz SHB)] /\ rw_cells psegs m (ac_s1 F + 424) [C8 (wz SF.A_SCO_BASE)].
  Proof.
    intros F m (sl & SC & _ & _ & _ & R4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_skipB m _ _ 3 R4) as K3.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_takeB _ _ _ 1) in K3.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_skipB m _ _ 7 R4) as K7.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_takeB _ _ _ 1) in K7.
    unfold SF.A_SLOT_RUN4 in K3, K7.
    match type of K3 with rw_cells _ _ ?A _ => replace A with (ac_s1 F + 392) in K3 by (cbn; lia) end.
    match type of K7 with rw_cells _ _ ?A _ => replace A with (ac_s1 F + 424) in K7 by (cbn; lia) end.
    cbn [SF.wcells SF.slotsA_run4 map firstn skipn] in K3, K7.
    unfold slots_ctxA in SC. cbv zeta in SC. decompose [and] SC.
    match goal with H : SF.ta_shoff sl = _ |- _ => rewrite H in K3 end.
    match goal with H : SF.ta_sco sl = _ |- _ => rewrite H in K7 end.
    split; [exact K3| exact K7].
  Qed.

  (** the slot word s1 + 368 (F + 160, s5's reload), slot run 4's first *)
  Lemma slot368_4 : forall F (m : mem), pslotsA F m -> rw_cells psegs m (ac_s1 F + 368) [C8 (wz (ac_fr F + 160))].
  Proof.
    intros F m (sl & SC & _ & _ & _ & R4).
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.rw_cells_takeB _ _ _ 1) in R4.
    unfold SF.A_SLOT_RUN4 in R4.
    cbn [SF.wcells SF.slotsA_run4 map firstn skipn] in R4.
    unfold slots_ctxA in SC. cbv zeta in SC. decompose [and] SC.
    match goal with H : SF.ta_dlen223 sl = _ |- _ => rewrite H in R4 end.
    exact R4.
  Qed.

  (** the locals band split at pend.i (F + 128) and bits.i (F + 144) (AU_A02_proof.band_splitA's way), and joined back *)
  Lemma band_split4 : forall (m : mem) A j, rw_cells psegs m A [CB 448 j] ->
    exists j0 j1 j2 j3 j4, rw_cells psegs m A [CB 96 j0] /\ rw_cells psegs m (A + 96) [CB 4 j1]
      /\ rw_cells psegs m (A + 100) [CB 12 j2] /\ rw_cells psegs m (A + 112) [CB 4 j3] /\ rw_cells psegs m (A + 116) [CB 332 j4].
  Proof.
    intros m A j H.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_split_CB psegs m A [] 448 j [] [96; 4; 12; 4; 332]%nat) in H; [| reflexivity].
    cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.mk_CB_cells] in H.
    apply A2P.rw_cells_consA in H as [H0 H]. apply A2P.rw_cells_consA in H as [H1 H].
    apply A2P.rw_cells_consA in H as [H2 H]. apply A2P.rw_cells_consA in H as [H3 H4].
    do 5 eexists.
    split; [exact H0|].
    split; [eapply A2P.rw_cells_eqaddrA; [exact H1| cbn [cells_size csize]; lia]|].
    split; [eapply A2P.rw_cells_eqaddrA; [exact H2| cbn [cells_size csize]; lia]|].
    split; [eapply A2P.rw_cells_eqaddrA; [exact H3| cbn [cells_size csize]; lia]|].
    eapply A2P.rw_cells_eqaddrA; [exact H4| cbn [cells_size csize]; lia].
  Qed.

  Lemma band_join4 : forall (m : mem) A j0 c1 j2 c3 j4, csize c1 = 4%nat -> csize c3 = 4%nat ->
    rw_cells psegs m A [CB 96 j0] -> rw_cells psegs m (A + 96) [c1] -> rw_cells psegs m (A + 100) [CB 12 j2] ->
    rw_cells psegs m (A + 112) [c3] -> rw_cells psegs m (A + 116) [CB 332 j4] ->
    exists j, rw_cells psegs m A [CB 448 j].
  Proof.
    intros m A j0 c1 j2 c3 j4 S1 S3 H0 H1 H2 H3 H4.
    assert (J : rw_cells psegs m A [CB 96 j0; c1; CB 12 j2; c3; CB 332 j4]).
    { apply A2P.rw_cells_joinA; [exact H0|].
      apply A2P.rw_cells_joinA; [eapply A2P.rw_cells_eqaddrA; [exact H1| cbn [cells_size csize]; lia]|].
      apply A2P.rw_cells_joinA; [eapply A2P.rw_cells_eqaddrA; [exact H2| cbn [cells_size csize]; rewrite S1; cbn; lia]|].
      apply A2P.rw_cells_joinA; [eapply A2P.rw_cells_eqaddrA; [exact H3| cbn [cells_size csize]; rewrite S1; cbn; lia]|].
      eapply A2P.rw_cells_eqaddrA; [exact H4| cbn [cells_size csize]; rewrite S1, S3; cbn; lia]. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_forget psegs m A _ J) as (junk & J').
    cbn [cells_size csize] in J'. rewrite S1, S3 in J'. cbn in J'. exists junk. exact J'.
  Qed.

  (** the shadow band split at pend.i's shadow byte (+ 16 = band index 12) and bits.i's (+ 18 = index 14), and joined back
      (AU_A02_proof.band_sh_zeroA's way) *)
  #[local] Abbreviation FK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells.
  Lemma fk_split4 : FK = firstn 12 FK ++ [C1 (Z_to_bv 8 248)] ++ firstn 1 (skipn 13 FK) ++ [C1 (Z_to_bv 8 248)] ++ skipn 15 FK.
  Proof. reflexivity. Qed.
  Lemma shband_split4 : forall (m : mem) B, rw_cells psegs m (B + 4) FK ->
    rw_cells psegs m (B + 4) (firstn 12 FK) /\ rw_cells psegs m (B + 16) [C1 (Z_to_bv 8 248)]
    /\ rw_cells psegs m (B + 17) (firstn 1 (skipn 13 FK)) /\ rw_cells psegs m (B + 18) [C1 (Z_to_bv 8 248)]
    /\ rw_cells psegs m (B + 19) (skipn 15 FK).
  Proof.
    intros m B H. rewrite fk_split4 in H.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [H0 H].
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [H1 H].
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [H2 H].
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [H3 H4].
    change (cells_size (firstn 12 FK)) with 12%nat in *.
    change (cells_size [C1 (Z_to_bv 8 248)]) with 1%nat in *.
    change (cells_size (firstn 1 (skipn 13 FK))) with 1%nat in *.
    split; [exact H0|].
    split; [eapply A2P.rw_cells_eqaddrA; [exact H1| cbn; lia]|].
    split; [eapply A2P.rw_cells_eqaddrA; [exact H2| cbn; lia]|].
    split; [eapply A2P.rw_cells_eqaddrA; [exact H3| cbn; lia]|].
    eapply A2P.rw_cells_eqaddrA; [exact H4| cbn; lia].
  Qed.
  Lemma shband_join4 : forall (m : mem) B,
    rw_cells psegs m (B + 4) (firstn 12 FK) -> rw_cells psegs m (B + 16) [C1 (Z_to_bv 8 248)]
    -> rw_cells psegs m (B + 17) (firstn 1 (skipn 13 FK)) -> rw_cells psegs m (B + 18) [C1 (Z_to_bv 8 248)]
    -> rw_cells psegs m (B + 19) (skipn 15 FK) -> rw_cells psegs m (B + 4) FK.
  Proof.
    intros m B H0 H1 H2 H3 H4. rewrite fk_split4.
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)).
    change (cells_size (firstn 12 FK)) with 12%nat.
    split; [exact H0|].
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)).
    change (cells_size [C1 (Z_to_bv 8 248)]) with 1%nat.
    split; [eapply A2P.rw_cells_eqaddrA; [exact H1| cbn; lia]|].
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)).
    change (cells_size (firstn 1 (skipn 13 FK))) with 1%nat.
    split; [eapply A2P.rw_cells_eqaddrA; [exact H2| cbn; lia]|].
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)).
    change (cells_size [C1 (Z_to_bv 8 248)]) with 1%nat.
    split; [eapply A2P.rw_cells_eqaddrA; [exact H3| cbn; lia]|].
    eapply A2P.rw_cells_eqaddrA; [exact H4| cbn; lia].
  Qed.

  (** the arm's three parking words in SCR1 (s1 + 152 / 160 / 168: avail_out's shadow address, next_out's shadow address,
      next_out's address) and SCR2 (s1 + 232: avail_out's address), split out of the scratch runs, and joined back *)
  Lemma scr_words4 : forall F (m : mem), A2P.scrkA F m ->
    exists j0 w152 w160 w168 w232, rw_cells psegs m (ac_s1 F + 112) [CB 40 j0] /\ rw_cells psegs m (ac_s1 F + 152) [C8 w152]
      /\ rw_cells psegs m (ac_s1 F + 160) [C8 w160] /\ rw_cells psegs m (ac_s1 F + 168) [C8 w168]
      /\ rw_cells psegs m (ac_s1 F + 232) [C8 w232].
  Proof.
    intros F m ((j1 & H) & (j2 & H2) & _).
    unfold SF.A_SCR1, SF.A_SCR2 in H, H2.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_split_CB psegs m _ [] 64 j1 [] [40; 8; 8; 8]%nat) in H; [| reflexivity].
    cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.mk_CB_cells] in H.
    apply A2P.rw_cells_consA in H as [H0 H]. apply A2P.rw_cells_consA in H as [H1 H]. apply A2P.rw_cells_consA in H as [H3 H4].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.rw_cells_CB8_C8A in H1, H3, H4, H2.
    do 5 eexists. split; [exact H0|].
    split; [eapply A2P.rw_cells_eqaddrA; [exact H1| cbn [cells_size csize]; lia]|].
    split; [eapply A2P.rw_cells_eqaddrA; [exact H3| cbn [cells_size csize]; lia]|].
    split; [eapply A2P.rw_cells_eqaddrA; [exact H4| cbn [cells_size csize]; lia]| exact H2].
  Qed.
  Lemma scr_join4 : forall F (m : mem) j0 c1 c2 c3 c4, csize c1 = 8%nat -> csize c2 = 8%nat -> csize c3 = 8%nat -> csize c4 = 8%nat ->
    rw_cells psegs m (ac_s1 F + 112) [CB 40 j0] -> rw_cells psegs m (ac_s1 F + 152) [c1]
    -> rw_cells psegs m (ac_s1 F + 160) [c2] -> rw_cells psegs m (ac_s1 F + 168) [c3] -> rw_cells psegs m (ac_s1 F + 232) [c4] ->
    (exists j, rw_cells psegs m (ac_s1 F + SF.A_SCR1) [CB 64 j]) /\ (exists j, rw_cells psegs m (ac_s1 F + SF.A_SCR2) [CB 8 j]).
  Proof.
    intros F m j0 c1 c2 c3 c4 S1 S2 S3 S4 H0 H1 H2 H3 H4. unfold SF.A_SCR1, SF.A_SCR2.
    split.
    - assert (J : rw_cells psegs m (ac_s1 F + 112) [CB 40 j0; c1; c2; c3]).
      { apply A2P.rw_cells_joinA; [exact H0|].
        apply A2P.rw_cells_joinA; [eapply A2P.rw_cells_eqaddrA; [exact H1| cbn [cells_size csize]; lia]|].
        apply A2P.rw_cells_joinA; [eapply A2P.rw_cells_eqaddrA; [exact H2| cbn [cells_size csize]; rewrite S1; cbn; lia]|].
        eapply A2P.rw_cells_eqaddrA; [exact H3| cbn [cells_size csize]; rewrite S1, S2; cbn; lia]. }
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_forget psegs m _ _ J) as (junk & J').
      cbn [cells_size csize] in J'. rewrite S1, S2, S3 in J'. cbn in J'. exists junk. exact J'.
    - destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_forget psegs m _ _ H4) as (junk & J').
      cbn [cells_size] in J'. rewrite S4 in J'. cbn in J'. exists junk. exact J'.
  Qed.

  (** the scratch words through writes INTO SCR1 / SCR2 (the walk's parked words): SCR3 / SCR4 and the scratch shadow off
      the writes, SCR1 / SCR2 from their new words (AU_A02_proof.scrkA_munchA's proof,    , with SCR1 / SCR2 rebuilt) *)
  Lemma scrkA_wr4 : forall F (m m' : mem) W j0 c1 c2 c3 c4, A2P.scrkA F m -> munch W m m' -> wmono psegs m m' ->
    0 <= ac_s1 F -> ac_s1 F mod 8 = 0 -> disjoint_from W (ac_s1 F + 360) 176 -> disjoint_from W (shadow_of (ac_s1 F)) 68 ->
    csize c1 = 8%nat -> csize c2 = 8%nat -> csize c3 = 8%nat -> csize c4 = 8%nat ->
    rw_cells psegs m' (ac_s1 F + 112) [CB 40 j0] -> rw_cells psegs m' (ac_s1 F + 152) [c1]
    -> rw_cells psegs m' (ac_s1 F + 160) [c2] -> rw_cells psegs m' (ac_s1 F + 168) [c3] -> rw_cells psegs m' (ac_s1 F + 232) [c4] ->
    A2P.scrkA F m'.
  Proof.
    intros F m m' W j0 c1 c2 c3 c4 ((j1 & R1) & (j2 & R2) & (j3 & R3) & (j4 & R4) & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4) MU WM S0 S8 DJ DS
      E1 E2 E3 E4 P0 P1 P2 P3 P4.
    destruct (scr_join4 F m' j0 c1 c2 c3 c4 E1 E2 E3 E4 P0 P1 P2 P3 P4) as (R1' & R2').
    unfold A2P.scrkA, SF.A_SCR1, SF.A_SCR2, SF.A_SCR3, SF.A_SCR4 in *.
    split; [exact R1'|]. split; [exact R2'|].
    split; [exists j3; eapply rw_cells_transport; [exact R3| exact MU| exact WM|
            eapply HS.disjoint_from_subA; [exact DJ| | |]; cbn [cells_size csize]; lia]|].
    split; [exists j4; eapply rw_cells_transport; [exact R4| exact MU| exact WM|
            eapply HS.disjoint_from_subA; [exact DJ| | |]; cbn [cells_size csize]; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.shz0_munchA; [exact Z1| exact MU|
            apply A2P.sh_disjA with (n := 68); [lia| exact S8| lia| reflexivity| lia| lia| exact DS]]|].
    split; [eapply A2P.shw_wmonoA; [exact W1| exact WM]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.shz0_munchA; [exact Z2| exact MU|
            apply A2P.sh_disjA with (n := 68); [lia| exact S8| lia| reflexivity| lia| lia| exact DS]]|].
    split; [eapply A2P.shw_wmonoA; [exact W2| exact WM]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.shz0_munchA; [exact Z3| exact MU|
            apply A2P.sh_disjA with (n := 68); [lia| exact S8| lia| reflexivity| lia| lia| exact DS]]|].
    split; [eapply A2P.shw_wmonoA; [exact W3| exact WM]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.shz0_munchA; [exact Z4| exact MU|
            apply A2P.sh_disjA with (n := 68); [lia| exact S8| lia| reflexivity| lia| lia| exact DS]]|].
    eapply A2P.shw_wmonoA; [exact W4| exact WM].
  Qed.

  (** pscratchA from its parts: the scratch words and their shadow (AU_A02_proof.scrkA), the locals band, the shadow band *)
  Lemma pscratchA_of4 : forall F (m : mem), A2P.scrkA F m -> (exists j, rw_cells psegs m (ac_fr F + 32) [CB 448 j]) ->
    rw_cells psegs m (shadow_of (ac_fr F) + 4) FK -> pscratchA F m.
  Proof.
    intros F m (R1 & R2 & R3 & R4 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4) B SB.
    unfold pscratchA. unfold SF.A_TR_LOCALS.
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|]. split; [exact B|]. split; [exact SB|].
    split; [exact Z1|]. split; [exact W1|]. split; [exact Z2|]. split; [exact W2|].
    split; [exact Z3|]. split; [exact W3|]. split; [exact Z4| exact W4].
  Qed.

  (** the slots ride through a band write (L5.pslotsA_store's way; the slot area lies far above both bands) *)
  Lemma pslotsA_band4 : forall F (m m' : mem) W, actx_siteA F -> ac_s1 F = ac_sp F ->
    munch W m m' -> wmono psegs m m' -> BA.bandA F W -> pslotsA F m -> pslotsA F m'.
  Proof.
    intros F m m' W AOK ES1 MU WM BW (sl & SC & R1 & R2 & R3 & R4).
    pose proof (SF.slotsA_runs_size sl) as (Z1 & Z2 & Z3 & Z4).
    pose proof (BA.shbA_bounds F AOK) as (KL & SH60 & IH & FR1128 & ALO & LOS & SPAB & AB47).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.shadow_band (ac_fr F) ltac:(lia)) as (_ & SBd).
    exists sl. split; [exact SC|]. unfold slots_cellsA in *.
    unfold SF.A_SLOT_RUN1, SF.A_SLOT_RUN2, SF.A_SLOT_RUN3, SF.A_SLOT_RUN4 in *.
    split; [| split; [| split]]; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]);
      rewrite ?Z1, ?Z2, ?Z3, ?Z4; apply (BA.band_disjoint F W _ _ BW);
      clear - ES1 SH60 FR1128 ALO LOS SPAB AL SBd; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *; lia.
  Qed.
End Help4.

(* ===================================================================== *)
(** ** the hn word's frame facts (            's AU_A13_proof Section FrameHn,     verbatim; names suffixed 4)        *)
(* ===================================================================== *)
Section FrameHn4.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  #[local] Ltac slot_lia :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *; lia.

  Lemma pslotsA_presFA_hn4 : forall F (W : Z -> Prop) m m', ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (forall a, ac_s1 F <= a < ac_s1 F + 480 -> ~ W a) ->
    presFA AI F W m m' -> pslotsA F m -> pslotsA F m'.
  Proof.
    intros F W m m' S1 TOP NW P (s & SC & R1 & R2 & R3 & R4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_runs_size s) as (Z1 & Z2 & Z3 & Z4).
    exists s. split; [exact SC|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *.
    split; [|split; [|split]].
    - eapply LF.rw_cells_presFA; [exact P| |exact R1]. intros a Ha. rewrite Z1 in Ha.
      apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply LF.rw_cells_presFA; [exact P| |exact R2]. intros a Ha. rewrite Z2 in Ha.
      apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply LF.rw_cells_presFA; [exact P| |exact R3]. intros a Ha. rewrite Z3 in Ha.
      apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply LF.rw_cells_presFA; [exact P| |exact R4]. intros a Ha. rewrite Z4 in Ha.
      apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
  Qed.

  #[local] Ltac scr_lia :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS, A_V_OFF, A_V_SIZE in *; lia.

  (** the scratch through a window that misses the real frame but the hn word [s1 + 504, s1 + 512) (AU_A13_proof
      pscratchA_presFA_hn, verbatim) *)
  Lemma pscratchA_presFA_hn4 : forall F (W : Z -> Prop) m m', actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (forall a, ac_s1 F <= a < ac_s1 F + 504 -> ~ W a) -> (forall a, ac_s1 F + 512 <= a < ac_s1 F + 536 -> ~ W a) ->
    (forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ W a) ->
    presFA AI F W m m' -> pscratchA F m ->
    (exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) [C8 w]) ->
    m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4)))
      = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4))) ->
    (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4))) <> None ->
     wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4))) <> None) ->
    pscratchA F m'.
  Proof.
    intros F W m m' AOK S1 TOP NWs NWs2 NWf P (P1 & P2 & P3 & P4 & P5 & P6 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4) (w & HC) HSH HSW.
    pose proof (actx_okA_site F AOK) as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP' & FKR & FKA & VLOC0 & _).
    destruct VLOC0 as (cf & INF & VSZ). pose proof (FKA _ INF) as BK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    assert (IMG0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL0. unfold ARM_STACK_A in ALS.
    destruct (nshz_scr4_4 (ac_s1 F) ltac:(rewrite S1; exact A32) ltac:(lia)) as (N32 & _).
    destruct P4 as (j & P4).
    assert (P4s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4)
                    ([CB 8 (firstn 8 j)] ++ [CB 24 (skipn 8 j)])).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells_cb_split psegs m _ [CB 32 j] _ 0 8); [exact P4| reflexivity| reflexivity]. }
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [CB 8 (firstn 8 j)] [CB 24 (skipn 8 j)]) P4s)
      as [_ P4b].
    assert (P4b' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m'
                     (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 + Z.of_nat (cells_size [CB 8 (firstn 8 j)])) [CB 24 (skipn 8 j)]).
    { eapply LF.rw_cells_presFA; [exact P| |exact P4b]. intros a Ha.
      cbn [cells_size csize Nat.add] in Ha |- *. change (Z.of_nat 8) with 8 in Ha. change (Z.of_nat 24) with 24 in Ha.
      apply LF.aclient_stk; [scr_lia| apply NWs2; scr_lia]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_T1.rw_cells_app_join m' _ _ [C8 w] [CB 24 (skipn 8 j)] HC P4b' eq_refl) as J4.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_forget psegs m' _ _ J4) as (junk & J4').
    assert (S4 : forall i, 0 <= i < 4 ->
              m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) + i))
                = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) + i))
              /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) + i)) <> None ->
                  wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) + i)) <> None)).
    { intros i Hi. destruct (Z.eq_dec i 0) as [->|NZ]; [rewrite Z.add_0_r; split; [exact HSH| exact HSW]|].
      apply P.
      - rewrite MA.shadow_of_div. unfold SHB.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in *. clear - TOP S1 ALO ALS AL0 Hi.
        Z.div_mod_to_equations. lia.
      - apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 + 8) 24);
          [scr_lia| scr_lia| rewrite S1; clear - A32; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; Z.div_mod_to_equations; lia
          | scr_lia| lia| intros x Hx; apply NWs2; scr_lia|].
        rewrite MA.nshz_val by scr_lia.
        rewrite !MA.shadow_of_div.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in *. rewrite S1 in *.
        clear - A32 Hi NZ ALO ALS. Z.div_mod_to_equations. lia. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
    split; [destruct P1 as (j1 & P1); exists j1; eapply LF.rw_cells_presFA; [exact P| |exact P1]; intros a Ha;
            change (Z.of_nat _) with 64 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [destruct P2 as (j2 & P2); exists j2; eapply LF.rw_cells_presFA; [exact P| |exact P2]; intros a Ha;
            change (Z.of_nat _) with 8 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [destruct P3 as (j3 & P3); exists j3; eapply LF.rw_cells_presFA; [exact P| |exact P3]; intros a Ha;
            change (Z.of_nat _) with 8 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [exists junk; exact J4'|].
    split.
    { destruct P5 as (j5 & P5); exists j5; eapply LF.rw_cells_presFA; [exact P| |exact P5]; intros a Ha.
      change (Z.of_nat _) with 448 in Ha. right; right; left. eexists. split; [exact INF|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      split; [scr_lia| apply NWf; scr_lia]. }
    split.
    { eapply LF.rw_cells_presFA; [exact P| |exact P6]; intros a Ha.
      change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)) with 56 in Ha.
      apply (LF.aclient_shadow_fk AI F W _ (ac_fr F + 32) 448 a INF);
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size];
        try scr_lia.
      - intros x Hx. apply NWf. lia.
      - rewrite MA.nshz_val by lia.
        rewrite !MA.shadow_of_div in *. lia. }
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z1]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.wr_at_presFA; [exact P| |exact W1]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z2]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.wr_at_presFA; [exact P| |exact W2]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z3]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.wr_at_presFA; [exact P| |exact W3]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro.
    change (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) with (ac_s1 F + 504) in Z4, W4, S4 |- *.
    rewrite N32 in Z4, W4 |- *.
    split.
    - eapply bytes_at_keep4; [| exact Z4]. intros i Hi. rewrite repeat_length in Hi.
      exact (proj1 (S4 (Z.of_nat i) ltac:(lia))).
    - eapply wr_at_keep4; [| exact W4]. intros i Hi. cbn [Z.of_nat Pos.of_succ_nat] in Hi. exact (proj2 (S4 i ltac:(lia))).
  Qed.

  (** the scratch words and their shadow (AU_A02_proof.scrkA) through a window that misses the real frame (the scrkA part
      of AU_A21_libF.pscratchA_presFA's proof) *)
  Lemma scrkA_presFA4 : forall F (W : Z -> Prop) m m', actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ W a) -> presFA AI F W m m' -> A2P.scrkA F m -> A2P.scrkA F m'.
  Proof.
    intros F W m m' AOK S1 TOP NWs P ((j1 & P1) & (j2 & P2) & (j3 & P3) & (j4 & P4) & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
    pose proof (actx_okA_site F AOK) as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL0. unfold ARM_STACK_A in ALS.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
    split; [exists j1; eapply LF.rw_cells_presFA; [exact P| |exact P1]; intros a Ha;
            change (Z.of_nat _) with 64 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [exists j2; eapply LF.rw_cells_presFA; [exact P| |exact P2]; intros a Ha;
            change (Z.of_nat _) with 8 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [exists j3; eapply LF.rw_cells_presFA; [exact P| |exact P3]; intros a Ha;
            change (Z.of_nat _) with 8 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [exists j4; eapply LF.rw_cells_presFA; [exact P| |exact P4]; intros a Ha;
            change (Z.of_nat _) with 32 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z1]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.wr_at_presFA; [exact P| |exact W1]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z2]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.wr_at_presFA; [exact P| |exact W2]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z3]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.wr_at_presFA; [exact P| |exact W3]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z4]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 32 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    eapply LF.wr_at_presFA; [exact P| |exact W4]; intros a Ha;
      apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 32 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha].
  Qed.

  (** a cell of target_run's locals band or of its shadow band through a presFA whose window misses the locals band
      (the band parts of pscratchA_presFA_hn4's proof) *)
  Lemma band_presFA4 : forall F (W : Z -> Prop) m m' A cs, actx_okA F ->
    (forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ W a) -> presFA AI F W m m' ->
    ((ac_fr F + 32 <= A /\ A + Z.of_nat (cells_size cs) <= ac_fr F + 480)
     \/ (shadow_of (ac_fr F) + 4 <= A /\ A + Z.of_nat (cells_size cs) <= shadow_of (ac_fr F) + 60)) ->
    rw_cells psegs m A cs -> rw_cells psegs m' A cs.
  Proof.
    intros F W m m' A cs AOK NWf P HA H.
    pose proof (actx_okA_site F AOK) as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP' & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (FKA _ INF) as BK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    assert (IMG0' : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    assert (FR0 : 0 <= ac_fr F) by lia.
    eapply LF.rw_cells_presFA; [exact P| |exact H]. intros a Ha.
    destruct HA as [[H1 H2]|[H1 H2]].
    - right; right; left. eexists. split; [exact INF|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      split; [scr_lia| apply NWf; lia].
    - apply (LF.aclient_shadow_fk AI F W _ (ac_fr F + 32) 448 a INF);
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size];
        first [ scr_lia | (intros x Hx; apply NWf; lia) | (rewrite MA.nshz_val by lia; rewrite !MA.shadow_of_div in *; lia) ].
  Qed.

  (** the slot runs through a munch that misses them (AU_A02_proof.pslotsA_munchA, the runs' own spans) *)
  Lemma pslotsA_munch4 : forall F (m m' : mem) W, pslotsA F m -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (ac_s1 F) 112 -> disjoint_from W (ac_s1 F + 176) 56 -> disjoint_from W (ac_s1 F + 240) 120 ->
    disjoint_from W (ac_s1 F + 368) 112 -> pslotsA F m'.
  Proof.
    intros F m m' W (sl & SC & R1 & R2 & R3 & R4) MU WM D1 D2 D3 D4.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_runs_size sl) as (Z1 & Z2 & Z3 & Z4).
    exists sl. split; [exact SC|]. unfold slots_cellsA in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *.
    rewrite Z.add_0_r in *.
    split; [| split; [| split]]; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]);
      rewrite ?Z1, ?Z2, ?Z3, ?Z4; assumption.
  Qed.

  (** the hn word's shadow byte through a stretch that keeps presFA over V's window (AU_A13_proof hn_sh_eqA) *)
  Lemma hn_sh_eq4 : forall F (m m' : word -> option byte) hn, actx_okA F -> presFA AI F (winVA F) m m' -> ac_sp F <= hn -> hn + 8 <= 2^47 ->
    m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of hn)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of hn))
    /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of hn)) <> None ->
        wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of hn)) <> None).
  Proof.
    intros F m m' hn AOK PR H1 H2.
    pose proof (Vtop4 F AOK) as VB. pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    pose proof AOK as (A32 & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    apply PR; [rewrite MA.shadow_of_div; unfold SHB; clear - H1 H2 ALO ALS AL; Z.div_mod_to_equations; lia|].
    right; right; right; right. exists hn. split; [left; lia|]. split; [unfold winVA; lia| reflexivity].
  Qed.
End FrameHn4.

(* ===================================================================== *)
(** ** ARM 4 at the AU instance                                           *)
(* ===================================================================== *)
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

Section Arm4A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

  (** the arm family's equation (the r2 op 4, dsl.c l.897-930) *)
  Hypothesis Z4 : zstepD 4%N = ZArmsGen.op_def_params_r2 (amallocD RESV) afreeD psa_so set_so_psa.
  (** the laws the accounting tail and the closes take (acct_post_r2) *)
  Hypothesis LRF : AP.lr_frame_lawA LIBA.
  Hypothesis LRV : AP.lr_vm_lawA LIBA.
  Hypothesis GSF : AP.gs_frame_lawA AI glob_shzA.
  Hypothesis ACIF : AP.aci_file_factA AI.
  Hypothesis ACIB : AP.aci_buf_factA AI.
  (** the AU sites at the instance *)
  Hypothesis WSITE : WD.want_def_siteA_r2_stmt3 RESV LIBA HPA AI glob_shzA.
  Hypothesis HSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2.hset_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis DPAR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateParams_siteO_r2.deflateParams_siteO_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis DPEND : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.deflatePending_siteO_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis NSITE : NS.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis RSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.report_siteGP_r2.report_siteGP_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis NMSG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.note_msg_siteAo_stmt LIBA HPA AI glob_shzA.
  (** the deflate texts strm->msg may point at (        's msg4A takes it; the composition closes it by
      Sp.ErrMsgsTopA.errmsgs_topA) *)
  Hypothesis ERRL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ErrMsgsA.errmsgs_lawA glob_shzA.
  Hypothesis ACCT : AP.acct_post_clamp_r2A_stmt LIBA HPA AI glob_shzA.
  (** the budget keep at PSd (                  ) and its MemInvA side *)
  Hypothesis MPSd : forall F RNG d s m, MemInvA LIBA HPA AI glob_shzA F RNG d s m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.PSd d.
  (** the re-file of a deflate stream at the instance (11-15 Both A4A's REFILE, A_refileS;          's Sp/A4_curA.cur_closeA
      takes it) *)
  Hypothesis REFILE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileS.refile_defA_stmt
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA HPA AI glob_shzA.
  #[local] Abbreviation CURC := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A4_curA.cur_closeA AI glob_shzA REFILE GSF).
  (** the tops' allocator law HEAPFK (                  ;        for this row       ): word for word AU_A07_proof's (the
      conclusion of AsanLawsAI.heapfkI): a live heap block lies apart from the fake region. The note before dsl_report
      writes the whole fake region (note_siteA_r2.noteWA), so without it the stream's cursor cells and sc_out's output bytes
      would not survive that note *)
  Hypothesis HEAPFK : forall L RNG st LB m p A n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= A.
  (**          's FKSHW, word for word (Sp/A1_callA,              ;         's Sp/A_fkbandA takes it; the AU top closes it by
      Sp/A_fkshwI.fkshw_I): the fake region's shadow is writable. deflatePending ED.3 /         's dpend4A ED.2 take the
      locals band's shadow writability, given by A_fkbandA.fkband_actxA *)
  Hypothesis FKSHW : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ).

  (** a heap block of the arm's lists lies off every window of a note: the stack below sp and its shadow, the fake region
      (HEAPFK) and its shadow (AU_A20_rih.note_outside_heap20A's proof,    , as a disjointness) *)
  Lemma blk_note4 : forall F RNG (d : DS) s (m : mem) c LA LBL errv sp b A n,
    actx_siteA F -> sp <= ac_sp F -> MA.MemInvAo LIBA HPA AI glob_shzA F RNG d s m c LA LBL errv ->
    In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A -> A + n <= ab3_addr b + ab3_size b -> 0 <= n ->
    disjoint_from (NS.noteWA F sp) A n.
  Proof.
    intros F RNG d s m c LA LBL errv sp [[p B] k] A n AOK SPS MO Hb H1 H2 H3.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    pose proof (HEAPFK _ _ _ _ _ p B k HP (MA.In_LBa_l _ _ _ _ Hb)) as HFK.
    pose proof (MA.blkA_range AI _ _ _ F LA LBL m _ HP Hb) as (BK & _ & BT).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & _ & _ & _ & _ & FKL1 & FKL2).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _ & _ & _ & VIM & _).
    destruct VFK as (cf & INF & VSZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HP) as (_ & ZF).
    pose proof (ZF cf (ac_fr F) _ (MA.In_LBa_fk _ _ _ _ INF)) as (ZF1 & ZF2 & _).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold ab3_addr, ab3_size in H1, H2, BK, BT. cbn [fst snd] in H1, H2, BK, BT.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    unfold NS.noteWA. cbn [disjoint_from]. rewrite !MA.shadow_of_div.
    clear - H1 H2 H3 HFK BK BT FKL1 FKL2 ZF1 ZF2 VSZ ALO ALS AAB AB47 SPS AR VIM.
    unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ, V_A, A_V_OFF, A_V_SIZE,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, ARM_STACK_A in *.
    Z.div_mod_to_equations. repeat split; try exact I; lia.
  Qed.

  (** a K_DEF slot's stream (112 bytes, 16 into its library block) lies off every window of a note *)
  Lemma strm_note4 : forall F RNG (d : DS) s (m : mem) c LA LBL errv (slot : N) z ds hn sp A n,
    actx_siteA F -> sp <= ac_sp F -> MA.MemInvAo LIBA HPA AI glob_shzA F RNG d s m c LA LBL errv -> (slot < 16)%N ->
    nthN slot (DSt.d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 <= A -> A + n <= nthN slot (pws c) 0 + 112 -> 0 <= n ->
    disjoint_from (NS.noteWA F sp) A n.
  Proof.
    intros F RNG d s m c LA LBL errv slot z ds hn sp A n AOKs SPS MO SLT NTH H1 H2 H3.
    pose proof MO as (_ & _ & _ & _ & _ & HP & LR & _).
    destruct LR as (HA & LX). pose proof LX as (_ & (_ & SLR) & _).
    pose proof (SLR (N.to_nat slot) ltac:(lia)) as SL.
    rewrite <- !nthN_nth, NTH in SL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slot_repA in SL. cbn [h_kind h_p h_n] in SL.
    destruct SL as (_ & _ & ILA & _).
    destruct ILA as ([[ps As] ns] & INsblk & EPV & SBSZ).
    unfold ab3_addr, ab3_size in EPV, SBSZ. cbn [fst snd] in EPV, SBSZ.
    assert (INs : In (ps, As, ns) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left.
      apply MA.In_lib_arenaA. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub. exact INsblk. }
    eapply (blk_note4 F RNG d s m c LA LBL errv sp (ps, As, ns) A n AOKs SPS MO INs); unfold ab3_addr, ab3_size; cbn [fst snd];
      clear - H1 H2 H3 EPV SBSZ; lia.
  Qed.

  (** the real frame at / above sp lies off every window of a note (AU_A20_rih.ihdr_keep20A's proof,    , at the stack) *)
  Lemma stk_note4 : forall F sp A n, actx_siteA F -> sp <= ac_sp F -> 0 <= n -> ac_sp F <= A -> A + n <= 2^47 ->
    disjoint_from (NS.noteWA F sp) A n.
  Proof.
    intros F sp A n AOK SPS H0 H1 H2.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RVA & VIM & VAB & _).
    pose proof (BA.shbA_bounds F AOK) as (KL & SH60 & IH & FR1128 & ALO2 & LOS2 & SPAB2 & AB472).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    assert (IMB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI < 2147450880) by (vm_compute; reflexivity).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FKR.
    unfold NS.noteWA. cbn [disjoint_from]. rewrite !MA.shadow_of_div.
    unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ, ARM_STACK_A, V_A, A_V_OFF in *.
    clear - ALO ALS AAB AB47 AR FKR SPS H0 H1 H2 IMB ALO2 LOS2 SPAB2 AB472 FR1128. Z.div_mod_to_equations. repeat split; try exact I; lia.
  Qed.

  (** sc_out's word in the image lies off every window of a note (below the fake region and V, apart from stdout's FILE
      and buffer) *)
  Lemma sco_note4 : forall F sp, actx_siteA F -> sp <= ac_sp F -> disjoint_from (NS.noteWA F sp) AddrAU.d_sc_out 8.
  Proof.
    intros F sp AOK SPS.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RVA & VIM & VAB & _).
    pose proof (BA.shbA_bounds F AOK) as (KL & SH60 & IH & FR1128 & ALO2 & LOS2 & SPAB2 & AB472).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FKR.
    let v := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI with v in FKR.
    let v := eval vm_compute in AddrAU.img_hi in change AddrAU.img_hi with v in IH.
    unfold NS.noteWA. cbn [disjoint_from]. rewrite !MA.shadow_of_div.
    unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ, ARM_STACK_A, V_A, A_V_OFF in *.
    clear - ALO ALS AAB AB47 AR FKR SPS IH ALO2 LOS2 SPAB2 AB472 FR1128. Z.div_mod_to_equations. repeat split; try exact I; lia.
  Qed.

  (** a K_DEF slot's stream: in a payload block of the library arena (16 bytes in), 8-aligned, apart from the shadow
      region, its four cursor cells, its 112 bytes' zero shadow and footprint (AU_A13_proof's extraction at its TAIL,
                  ) *)
  Lemma strm4 : forall F RNG (d : DS) s (m : mem) c LA LBL errv (slot : N) z ds hn,
    actx_siteA F ->
    MA.MemInvAo LIBA HPA AI glob_shzA F RNG d s m c LA LBL errv -> (slot < 16)%N ->
    nthN slot (DSt.d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    let pv := nthN slot (pws c) 0 in
    0 < pv /\ pv mod 8 = 0 /\ ((AddrAU.img_hi <= pv /\ pv + 112 <= 2147446784) \/ (17594333495296 + 16 <= pv /\ pv + 112 <= ATOP))
    /\ (exists ni ai no ao : word, rw_cells psegs m pv [C8 ni] /\ rw_cells psegs m (pv + 8) [C4 ai]
                                   /\ rw_cells psegs m (pv + 24) [C8 no] /\ rw_cells psegs m (pv + 32) [C4 ao])
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m pv 112
    /\ EX.rng RNG pv 112
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG pv 112
    (* the stream's block apart from target_run's fake frame (V, the locals band) *)
    /\ (pv + 112 <= ac_fr F \/ ac_fr F + 1128 <= pv) /\ V_A F + A_V_SIZE <= ac_fr F + 1128.
  Proof.
    intros F RNG d s m c LA LBL errv slot z ds hn AOKs MO SLT NTH pv.
    pose proof MO as (_ & _ & _ & _ & _ & HP & LR & _).
    destruct LR as (HA & LX). pose proof LX as (_ & (_ & SLR) & _).
    pose proof (SLR (N.to_nat slot) ltac:(lia)) as SL.
    rewrite <- !nthN_nth, NTH in SL. fold pv in SL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slot_repA in SL. cbn [h_kind h_p h_n] in SL.
    destruct SL as (_ & _ & ILA & SREP).
    destruct ILA as ([[ps As] ns] & INsblk & EPV & SBSZ).
    unfold ab3_addr, ab3_size in EPV, SBSZ. cbn [fst snd] in EPV, SBSZ.
    assert (INs : In (ps, As, ns) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left.
      apply MA.In_lib_arenaA. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub. exact INsblk. }
    pose proof (MA.blkA_range AI _ _ _ F LA LBL m _ HP INs) as (SB & _ & SB3).
    unfold ab3_addr, ab3_size in SB, SB3. cbn [fst snd] in SB, SB3.
    assert (INB : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap ps) As ns)
                     (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap ps) As ns) with (to_ablock (ps, As, ns)).
      apply in_or_app; left; apply in_map; exact INs. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_hz,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA0_hz in SREP.
    destruct SREP as (dsq & _ & (Sq & pq & ghq & AT) & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz in AT.
    destruct AT as (ZS & EPS & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (SHS & _)).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.zsrepA in ZS.
    destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CUR & _ & _ & _ & _ & PV0 & PV8 & PVH).
    rewrite EPS in SHS.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in SB.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ _ ps As ns pv 112 HP INB
                ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & RQ & RQS).
    split; [exact PV0|]. split; [exact PV8|]. split; [lia|].
    split.
    { destruct CUR as (ni & ai & no & ao & rs & C0 & C8' & C24 & C32 & _). exists ni, ai, no, ao.
      rewrite ?Z.add_0_r in C0. split; [exact C0|]. split; [exact C8'|]. split; [exact C24| exact C32]. }
    split; [exact SHS|]. split; [exact RQ|]. split; [exact RQS|].
    pose proof AOKs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (cf & INF & VSZ) & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                  (MA.In_LBa_l _ _ _ _ INs) (MA.In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as DJ.
    cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
    unfold A_V_OFF, A_V_SIZE in VSZ. unfold V_A, A_V_OFF, A_V_SIZE.
    split; lia.
  Qed.

  (** FIRST for a K_DEF slot (hset_siteA_r2), at the instance (AU_A13_proof first_defA,    ) *)
  Lemma first_def4 : forall m (d : DS) ps LA LBL (slot : N),
    LIBA m d ps LA LBL -> (slot < 16)%N -> h_p (nthN slot (DSt.d_h d) h_empty) <> None ->
    forall j, (j < slot)%N -> h_kind (nthN j (DSt.d_h d) h_empty) = K_DEF -> nthN j ps 0 <> nthN slot ps 0.
  Proof.
    intros m d ps LA LBL slot [HA LX] SLT HPS j Hj Kj.
    pose proof LX as (_ & (_ & SLR) & _ & _ & _ & _ & _ & _ & SWA & _ & _).
    rewrite !nthN_nth in *.
    apply (SWA (N.to_nat j) (N.to_nat slot)); [lia| lia| lia| | exact HPS].
    pose proof (SLR (N.to_nat j) ltac:(lia)) as (KJ & _).
    intros E. rewrite E in KJ. cbn in KJ. rewrite Kj in KJ. unfold K_DEF in KJ. discriminate KJ.
  Qed.

  (** an exit through the accounting tail target_run+0x35e4 (the rc clamp: s4 = rcz any u64, s6 = 4): the arm's post, by
      ACCT (AU_A13_proof acct_exitA13 at 4) *)
  Lemma acct_exit4 : forall F RNG RNG4 (d d4 : DS) m m4 s4 c4 rcz rcv
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) FR fc,
    0 <= rcz < 2^64 -> rcv = Z.min rcz 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG4 ->
    AP.acct_preA LIBA HPA AI glob_shzA F RNG4 4%N d d4 m m4 s4 c4 rcv fc ->
    EX.evtF psegs RNG4
      (fun ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG4
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N 4) rcv d4) s4
                    (fun r s' RNG' ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                       /\ arm_postA LIBA HPA AI glob_shzA F 4%N d m (wz (ac_gp F)) (wz RATP_A) s0 r s' RNG' ms'') ms')
      (MS (arm_regsA F ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz rcz) (wz (Z.of_N 4)) s9 t3 t4 t5 t6)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP) fc None m4 (seg_rom psegs)).
  Proof.
    intros until fc. intros RCZ -> FPK PRE.
    eapply EX.evtF_mono;
      [exact (ACCT LRF LRV GSF ACIF ACIB F RNG4 4%N d d4 m m4 s4 c4 rcz
                ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc RCZ PRE)|].
    intros ms' G. unfold AP.acct_goalA in G.
    apply (HS.implMDA_run RNG4 _
             (fun d0 => (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 4) (Z.min rcz 2) d0)));
      [intros s0'; reflexivity|].
    apply EX.evtF_done. split; [exact FPK| exact G].
  Qed.

  (**      cut (                     ): a tail of dparams_AU4 as one Section lemma, its statement the context and goal
      printed at the cut (cut down to what the tail and the goal name), so the core's Qed does not re-check it *)
  Lemma tail4_msg :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : dstate AsanCtrl.aptr zt zobj),
    forall (s : PStateA),
    forall (s0 : bv 64),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : actx_okA F),
    forall (ES1 : eq (ac_s1 F) (ac_sp F)),
    forall (S1T : Z.le (Z.add (ac_s1 F) 536) (ABase.al_top (ac_L F))),
    forall (c : vmc),
    forall (ROOM0 : arm_room d),
    forall (NOK : Z.lt (d_n_ok d) (d_budget d)),
    forall (NLE : Z.lt (d_n_liberr d) (d_budget d)),
    forall (NSK : Z.lt (d_n_skip d) (d_budget d)),
    forall (LOS : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SMF3x : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (AOKs : actx_siteA F),
    forall (AL : Z.le 140735332483072 ATOP),
    forall (AH : Z.le ATOP 140737479966720),
    forall (V : VAT psegs m (V_A F) c),
    forall (S1T47 : Z.le (Z.add (ac_s1 F) 536) (Z.pow 2 47)),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (C1 : rw_cells psegs m1 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (slot : N),
    forall (hnv : Z),
    forall (d2 : dstate AsanCtrl.aptr zt zobj),
    forall (RNG2 : ExecF.footprint),
    forall (FPLE2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (pv : Z),
    forall (SLT : N.lt slot 16),
    forall (b1 : Z),
    forall (S1 : eq (fst (A_hsiteS.u8DA (L5.u5_dsA d2 1))) b1),
    forall (S1L4 : Z.le 0 (ac_s1 F)),
    forall (S18_4 : eq (Z.modulo (ac_s1 F) 8) 0),
    forall (NWs : forall (a : Z) (_ : and (Z.le (ac_s1 F) a) (Z.lt a (Z.add (ac_s1 F) 536))), not (winVA F a)),
    forall (NWv : forall (a : Z) (_ : and (Z.le (Z.add (ac_fr F) 32) a) (Z.lt a (Z.add (ac_fr F) 480))), not (winVA F a)),
    forall (cf : Z),
    forall (FSZ : Z.le 1128 (BA.AF.fk_fsize cf)),
    forall (FBK : or (and (Z.le 6533120 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) 2147446784)) (and (Z.le 17594333495296 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) ATOP))),
    forall (KL5 : Z.lt 2147446784 (Z.add (shadow_of (ac_fr F)) 4)),
    forall (SH60 : Z.le (Z.add (shadow_of (ac_fr F)) 60) 17594333495296),
    forall (FR1128 : Z.le (Z.add (ac_fr F) 1128) ATOP),
    forall (ALO' : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS' : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SHF : eq (shadow_of (ac_fr F)) (Z.add (Z.div (ac_fr F) 8) SHB)),
    forall (jb0 jb2 jb4 : list (bv 8)),
    forall (FRB : and (Z.le 0 (ac_fr F)) (Z.le (Z.add (ac_fr F) 2048) ATOP)),
    forall (SHF0 : Z.le 0 (shadow_of (ac_fr F))),
    forall (SEPB : or (Z.le (Z.add (shadow_of (ac_fr F)) 60) (Z.add (ac_fr F) 32)) (Z.le (Z.add (ac_fr F) 480) (Z.add (shadow_of (ac_fr F)) 4))),
    forall (SHS1 : Z.le (Z.add (shadow_of (ac_fr F)) 24) (ac_s1 F)),
    forall (FRS1 : Z.le (Z.add (ac_fr F) 480) (ac_s1 F)),
    forall (IMG0 : Z.le 0 6533120),
    forall (WSBAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) nil))),
    forall (PV0 : Z.lt 0 pv),
    forall (PV8 : eq (Z.modulo pv 8) 0),
    forall (PVB : or (and (Z.le 6533120 pv) (Z.le (Z.add pv 112) 2147446784)) (and (Z.le (Z.add 17594333495296 16) pv) (Z.le (Z.add pv 112) ATOP))),
    forall (PVFR : or (Z.le (Z.add pv 112) (ac_fr F)) (Z.le (Z.add (ac_fr F) 1128) pv)),
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (pend pbits : Z),
    forall (PVH : Z.le (Z.add pv 112) (Z.pow 2 47)),
    forall (PVS1 : Z.le (Z.add pv 112) (ac_s1 F)),
    forall (PVSH32 : or (Z.le (Z.add (Z.add (Z.shiftr (Z.add pv 32) 3) SHB) 1) (Z.add pv 24)) (Z.le (Z.add pv 40) (Z.add (Z.shiftr (Z.add pv 32) 3) SHB))),
    forall (RCR : and (Z.le (Z.opp (Z.pow 2 31)) (zr_rc zr)) (Z.lt (zr_rc zr) (Z.pow 2 31))),
    forall (SP16 : eq (Z.modulo (ac_sp F) 16) 0),
    forall (SPN : Z.le (Z.add (Z.sub (ac_sp F) ARM_STACK_A) NS.NOTE_STACK_A) (ac_sp F)),
    forall (RNG3 : ExecF.footprint),
    forall (FPLE3 : AFpZone.fpk (ac_L F) RNG2 RNG3),
    forall (m14 : forall _ : bv 64, option (bv 8)),
    forall (FP3 : fpA F RNG3),
    forall (PVLO : Z.le (Z.add pv 112) (ac_lo F)),
    forall (PSL14 : pslotsA F m14),
    forall (WVA : forall (x : Z) (_ : winVA F x), BA.winArmShA F x),
    forall (WCU : forall (W : list (prod Z Z)) (x : Z) (_ : Forall (fun iv : prod Z Z => or (Z.le (snd iv) (ac_sp F)) (or (and (Z.le (Z.add (ac_s1 F) 112) (fst iv)) (Z.le (snd iv) (Z.add (ac_s1 F) 176))) (and (Z.le (Z.add (ac_s1 F) 232) (fst iv)) (Z.le (snd iv) (Z.add (ac_s1 F) 240))))) W) (_ : or (winVA F x) (ex (fun iv : prod Z Z => and (In iv W) (and (Z.le (ac_sp F) (fst iv)) (and (Z.le (fst iv) x) (Z.lt x (snd iv))))))), BA.winArmShA F x),
    forall (PRA14 : presFA AI F (BA.winArmShA F) m m14),
    forall (S1M8 : eq (Z.modulo (ac_s1 F) 8) 0),
    forall (S1Z : Z.le 0 (ac_s1 F)),
    forall (SHS1x : and (Z.le (Z.add (shadow_of (ac_s1 F)) 68) (ac_lo F)) (and (or (Z.le (Z.add pv 112) (shadow_of (ac_s1 F))) (Z.le (Z.add (shadow_of (ac_s1 F)) 68) pv)) (and (Z.le (Z.add (shadow_of (ac_s1 F)) 68) (ac_s1 F)) (or (Z.le (Z.add (ac_fr F) 1128) (shadow_of (ac_s1 F))) (Z.le (Z.add (shadow_of (ac_s1 F)) 68) (Z.add (ac_fr F) 32)))))),
    forall (SK14 : A2P.scrkA F m14),
    forall (BA0_14 : rw_cells psegs m14 (Z.add (ac_fr F) 32) (cons (CB 96 jb0) nil)),
    forall (BA2_14 : rw_cells psegs m14 (Z.add (Z.add (ac_fr F) 32) 100) (cons (CB 12 jb2) nil)),
    forall (BA4_14 : rw_cells psegs m14 (Z.add (Z.add (ac_fr F) 32) 116) (cons (CB 332 jb4) nil)),
    forall (SB0_14 : rw_cells psegs m14 (Z.add (shadow_of (ac_fr F)) 4) (firstn 12 SF.fkband_cells)),
    forall (SB17_14 : rw_cells psegs m14 (Z.add (shadow_of (ac_fr F)) 17) (firstn 1 (skipn 13 SF.fkband_cells))),
    forall (SB19_14 : rw_cells psegs m14 (Z.add (shadow_of (ac_fr F)) 19) (skipn 15 SF.fkband_cells)),
    forall (SH16_14 : rw_cells psegs m14 (Z.add (shadow_of (ac_fr F)) 16) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (SH18_14 : rw_cells psegs m14 (Z.add (shadow_of (ac_fr F)) 18) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (PP14 : rw_cells psegs m14 (Z.add (ac_fr F) 128) (cons (C4 (Z_to_bv 64 pend)) nil)),
    forall (PB14 : rw_cells psegs m14 (Z.add (ac_fr F) 144) (cons (C4 (Z_to_bv 64 pbits)) nil)),
    forall (C360_14 : rw_cells psegs m14 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    let PRM : MD PStateA AsanCtrl.aptr zt zobj Z := bindD (ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr)) (fun _ : unit => ret (ZArmsD.rc_okZ (zr_rc zr))) in
    let KQ : forall (_ : prod Z (dstate AsanCtrl.aptr zt zobj)) (_ : PStateA) (_ : ExecF.footprint) (_ : machine_state), Prop := fun (r : prod Z (dstate AsanCtrl.aptr zt zobj)) (s' : PStateA) (RNG' : ExecF.footprint) (ms' : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 4) (fst r) (snd r)) s' (fun (r0 : prod unit (dstate AsanCtrl.aptr zt zobj)) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'0 : machine_state) => and (AFpZone.fpk (ac_L F) RNG RNG'0) (arm_postA (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F 4 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) s0 r0 s'0 RNG'0 ms'0)) ms' in
    forall (dk : dstate AsanCtrl.aptr zt zobj) (sk : PStateA) (mk : forall _ : bv 64, option (bv 8)) (ck : vmc) (RNGk : EX.footprint) (FRk : bvmap 5 (bv 64)) (fck : bv 32) (jk : Z) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 : bv 64) (_ : frm0 fck) (_ : MemInvAc (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNGk dk sk mk ck) (_ : AFpZone.fpk (ac_L F) RNG3 RNGk) (_ : K25.mf (Z.add 7 jk) d dk) (_ : and (Z.le 0 jk) (Z.le jk 1)) (_ : dinv dk) (_ : eq (nthN slot (DSt.d_h dk) h_empty) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}) (_ : eq (nthN slot (pws ck) 0) pv) (_ : presFA AI F (winVA F) m14 mk), EX.evtF psegs RNGk (fun ms' : machine_state => ImplA.implMDA RNGk (PRM dk) sk KQ ms') (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) x5 x6 x7 s0 (Z_to_bv 64 (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) (Z_to_bv 64 (zr_rc zr)) (Z_to_bv 64 (Z.add pv 24)) x21 (Z_to_bv 64 (Z.add pv 32)) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 24) 3) SHB)) (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 32) 3) SHB)) (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (Z.add (V_A F) 576)) x28 x29 x30 x31) FRk (Z_to_bv 64 W4.AU4_MSG) fck None mk (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 fc m AOK ES1 S1T c ROOM0 NOK NLE NSK LOS SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 slot hnv d2 RNG2 FPLE2 pv SLT b1 S1 S1L4 S18_4 NWs NWv cf FSZ FBK KL5 SH60 FR1128 ALO' LOS' SHF jb0 jb2 jb4 FRB SHF0 SEPB SHS1 FRS1 IMG0 WSBAND PV0 PV8 PVB PVFR ds' zr pend pbits PVH PVS1 PVSH32 RCR SP16 SPN RNG3 FPLE3 m14 FP3 PVLO PSL14 WVA WCU PRA14 S1M8 S1Z SHS1x SK14 BA0_14 BA2_14 BA4_14 SB0_14 SB17_14 SB19_14 SH16_14 SH18_14 PP14 PB14 C360_14 PRM KQ.
          intros dk sk mk ck RNGk FRk fck jk x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31
                 FRMk MCk FPKk MFk JK DIk NTHk PWSk PRk.
          destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNGk dk sk mk ck) MCk) as (LAk & LBLk & errvk & MOk).
          pose proof (AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG3 RNGk RNGk dk sk mk ck AOKs MCk FPKk FP3) as FPk.
          assert (OBk : DSt.d_out_bytes dk + 239 * 2 < 2^63).
          { pose proof (K25.mf_out_bytes _ _ _ MFk) as OBk. pose proof ROOM0 as (RM1 & RM2 & RM3).
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RM3.
            clear - OBk RM3 JK. lia. }
          (* ==== +0xdbc: note_msg(V, s) (        's msg4A) ==== *)
          eapply proj1.
          eapply W4.au4_s10 with (F := FRk) (fc := fck) (S1 := ac_s1 F) (vA := V_A F) (pv := pv);
            first [exact S1L4 | exact S1T47 | exact S18_4 | idtac].
          apply EX.evtF_done. cbv beta. subst PRM.
          apply HS.implMDA_bindD_cps.
          eapply IK.implMDA_mono.
          { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_tl.msg4A;
              first [ exact NMSG | exact ERRL | exact AOKs | exact FPk | exact MOk | exact SMF0 | exact SMF3x | exact SPN | exact SP16
                    | exact SLT | exact NTHk | exact PWSk | exact FRMk | (clear - OBk; lia) | (clear; lia) ]. }
          cbv beta. intros [um dm] sm RNGm msm (FPLEm & POm).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_nsiteSo.note_postAo in POm.
          destruct POm as (mw0 & mw1 & mw2 & me0 & me1 & me2 & me3 & me4 & me5 & me6 & me7 & mw3 & mw4 & mw5 & mw6 & FRm & fcm & mm & -> & FRMm
                           & EDm & MOm & PRm & MUm & WMm & KPm).
          cbn [snd] in EDm. subst dm.
          cbn [snd] in MOm |- *.
          (* ---- the model after note_msg: dm = the note's step of dk ---- *)
          set (Lm := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.nm_lineA (zr_strm zr)) in *.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A16_proof.nm_line_lenSD (zr_strm zr)) as LLm. fold Lm in LLm.
          destruct (vnote_keep4 Lm dk) as (KHm & KTm & KPRm & KOm).
          set (dm := NS.vnote_dA true Lm dk) in *.
          match type of MOm with MA.MemInvAo _ _ _ _ _ _ _ _ _ ?cc _ _ _ => set (cm := cc) in * end.
          assert (NTHm : nthN slot (DSt.d_h dm) h_empty
                         = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}) by (rewrite KHm; exact NTHk).
          assert (PWSm : nthN slot (pws cm) 0 = pv) by (subst cm; exact PWSk).
          assert (LL0 : 0 <= zlength Lm) by (unfold zlength; clear; lia).
          assert (DIm : dinv dm)
            by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_dinv; [exact LLm| clear - OBk; lia| exact DIk]).
          assert (PCk : DSt.d_pc dk <= DSt.d_fe dk) by exact (K25.mf_pcfe _ _ _ MFk).
          assert (MFm : K25.mf (7 + jk + 1) d dm).
          { eapply K25.mf_trans; [exact MFk| | clear - JK; lia| clear; lia].
            exact (L5.mf_of_mfA _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_mf Lm dk LLm PCk)). }
          assert (MCm : MemInvAc LIBA HPA AI glob_shzA F RNGm dm sm mm cm)
            by (apply (proj2 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNGm dm sm mm cm)); exists LAk, LBLk, errvk; exact MOm).
          pose proof (AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNGk RNGm RNGm dm sm mm cm AOKs MCm FPLEm FPk) as FPm.
          pose proof FPm as (FSTKm & _ & _ & _ & _ & _ & _ & FFRm & FFRSm).
          pose proof MOm as (_ & _ & _ & _ & _ & HPm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIm & STKm & _).
          destruct (strm4 F RNGm dm sm mm cm LAk LBLk errvk slot (zr_strm zr) ds' (Z.lor hnv DEF_USED) AOKs MOm SLT NTHm)
            as (_ & _ & _ & CURm & SHSm & RPVm & RPVSm & _ & _).
          rewrite PWSm in CURm, SHSm, RPVm, RPVSm.
          destruct CURm as (nim & aim & nom & aom & CNm & CAm & COm & CVm).
          assert (PSLm : pslotsA F mm).
          { eapply (LF.pslotsA_presFA AI F (winVA F) mk mm ES1 S1T47 NWs PRm).
            exact (LF.pslotsA_presFA AI F (winVA F) m14 mk ES1 S1T47 NWs PRk PSL14). }
          pose proof (slot368_4 F mm PSLm) as C368m.
          pose proof (shz0_at4 mm pv 3 PV8 ltac:(clear - PV0; lia) ltac:(clear; lia) SHSm) as SHZ24m.
          replace (pv + 8 * Z.of_nat 3) with (pv + 24) in SHZ24m by (clear; lia).
          pose proof (shz0_at4 mm pv 4 PV8 ltac:(clear - PV0; lia) ltac:(clear; lia) SHSm) as SHZ32m.
          replace (pv + 8 * Z.of_nat 4) with (pv + 32) in SHZ32m by (clear; lia).
          assert (RS368m : EX.rng RNGm (ac_s1 F + 368) 8) by (eapply EX.rng_sub; [exact FSTKm| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
          assert (RP24m : EX.rng RNGm (pv + 24) 8) by (eapply EX.rng_sub; [exact RPVm| clear; lia| clear; lia]).
          assert (RP32m : EX.rng RNGm (pv + 32) 4) by (eapply EX.rng_sub; [exact RPVm| clear; lia| clear; lia]).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in RPVSm.
          assert (RSV24m : EX.rng RNGm (Z.shiftr (pv + 24) 3 + SHB) 1)
            by (eapply EX.rng_sub; [exact RPVSm| |]; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
                clear - PV0 PV8; Z.div_mod_to_equations; lia).
          assert (RSV32m : EX.rng RNGm (Z.shiftr (pv + 32) 3 + SHB) 1)
            by (eapply EX.rng_sub; [exact RPVSm| |]; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
                clear - PV0 PV8; Z.div_mod_to_equations; lia).
          (* ==== target_run+0xdc8: back from note_msg: the shadow checks, next_out := 0, avail_out := 0, s5 back from s1 + 368,
                  s4 := (rc != 0) ==== *)
          apply ZA.implMDA_prefix.
          eapply W4.au4_s11 with (F := FRm) (fc := fcm) (S1 := ac_s1 F) (vA := V_A F) (pv := pv) (rcv := zr_rc zr) (F160 := ac_fr F + 160);
            first [ exact MIm | exact COm | exact CVm | exact C368m | exact SHZ24m | exact SHZ32m | exact RS368m | exact RP24m
                  | exact RP32m | exact RSV24m | exact RSV32m | exact RCR | (left; exact PVS1) | (clear - FRB AH; lia)
                  | exact S1L4 | exact S1T47 | exact S18_4 | exact PVSH32 | exact PV0 | exact PVH | exact PV8 | idtac ].
          intros m17 y10 MU17 WM17 MI17 CO17 CV17 C368_17.
          set (W17 := [(pv + 24, pv + 32); (pv + 32, pv + 36)]) in MU17.
          (* ---- the invariant after the cursor clear (         's cur_closeA, the third time) ---- *)
          assert (CN17 : rw_cells psegs m17 pv [C8 nim]).
          { eapply rw_cells_transport; [exact CNm| exact MU17| exact WM17|]. subst W17. cbn [disjoint_from cells_size csize Nat.add].
            clear. repeat split; try exact I; lia. }
          assert (CA17 : rw_cells psegs m17 (pv + 8) [C4 aim]).
          { eapply rw_cells_transport; [exact CAm| exact MU17| exact WM17|]. subst W17. cbn [disjoint_from cells_size csize Nat.add].
            clear. repeat split; try exact I; lia. }
          assert (STK17 : stk psegs m17 (ac_lo F) (ac_sp F)).
          { eapply stk_transport_disjoint; [exact STKm| exact MU17| exact WM17|]. subst W17. cbn [disjoint_from].
            clear - PVLO. repeat split; try exact I; lia. }
          destruct (CURC F RNGm dm sm mm m17 cm LAk LBLk errvk slot (zr_strm zr) ds' (Z.lor hnv DEF_USED) pv (ac_sp F) W17 AOKs MOm DIm SLT NTHm PWSm
                      ltac:(clear - LOS; lia) ltac:(clear; lia) MU17 WM17 MI17) as (MC17 & PR17).
          { subst W17. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.cur_ivlA.
            constructor; [cbn [fst snd]; split; [clear; lia| left; intros a Ha; right; right; left; clear - Ha; lia]|].
            constructor; [cbn [fst snd]; split; [clear; lia| left; intros a Ha; right; right; right; clear - Ha; lia]| constructor]. }
          { exists nim, aim, (wz 0), (wz 0). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.zs_curwA.
            rewrite ?Z.add_0_r.
            split; [exact CN17|]. split; [exact CA17|]. split; [exact CO17| exact CV17]. }
          { exact STK17. }
          (* ---- the frame at m17: the op word, the band's shadow bytes, the footprint ---- *)
          assert (S1Cm : forall A cs, rw_cells psegs m14 A cs -> ac_s1 F <= A -> A + Z.of_nat (cells_size cs) <= ac_s1 F + 536 ->
                           rw_cells psegs m17 A cs).
          { intros A cs R H1 H2.
            eapply rw_cells_transport; [| exact MU17| exact WM17| subst W17; cbn [disjoint_from]; clear - H1 PVS1; repeat split; try exact I; lia].
            eapply LF.rw_cells_presFA; [exact PRm| |].
            { intros a Ha. apply LF.aclient_stk; [clear - Ha H1 H2 ES1 S1T47; lia| apply NWs; clear - Ha H1 H2; lia]. }
            eapply LF.rw_cells_presFA; [exact PRk| |exact R].
            intros a Ha. apply LF.aclient_stk; [clear - Ha H1 H2 ES1 S1T47; lia| apply NWs; clear - Ha H1 H2; lia]. }
          pose proof (S1Cm _ _ C360_14 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear - S1T47; lia)) as C360_17.
          assert (DJ17 : forall A n, (A + n <= pv \/ pv + 112 <= A) -> disjoint_from W17 A n).
          { intros A n H. subst W17. cbn [disjoint_from]. clear - H. repeat split; try exact I; lia. }
          assert (PVBND : forall A n, ((ac_fr F + 32 <= A /\ A + n <= ac_fr F + 480) \/ (shadow_of (ac_fr F) + 4 <= A /\ A + n <= shadow_of (ac_fr F) + 60))
                            -> A + n <= pv \/ pv + 112 <= A).
          { intros A n H. clear - H PVB KL5 SH60 PVFR. lia. }
          assert (BANDm : forall A cs, ((ac_fr F + 32 <= A /\ A + Z.of_nat (cells_size cs) <= ac_fr F + 480)
                             \/ (shadow_of (ac_fr F) + 4 <= A /\ A + Z.of_nat (cells_size cs) <= shadow_of (ac_fr F) + 60)) ->
                             rw_cells psegs m14 A cs -> rw_cells psegs m17 A cs).
          { intros A cs HA R.
            eapply rw_cells_transport; [| exact MU17| exact WM17| apply DJ17; exact (PVBND _ _ HA)].
            eapply (band_presFA4 AI F (winVA F) mk mm); [exact AOK| exact NWv| exact PRm| exact HA|].
            eapply (band_presFA4 AI F (winVA F) m14 mk); [exact AOK| exact NWv| exact PRk| exact HA| exact R]. }
          assert (SH16_17 : rw_cells psegs m17 (shadow_of (ac_fr F) + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 4)])
            by (apply BANDm; [right; cbn [cells_size csize]; clear; lia| exact SH16_14]).
          assert (SH18_17 : rw_cells psegs m17 (shadow_of (ac_fr F) + 18) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 4)])
            by (apply BANDm; [right; cbn [cells_size csize]; clear; lia| exact SH18_14]).
          assert (RS360m : EX.rng RNGm (ac_s1 F + 360) 8) by (eapply EX.rng_sub; [exact FSTKm| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
          assert (RSH16m : EX.rng RNGm (shadow_of (ac_fr F) + 16) 1) by (eapply EX.rng_sub; [exact FFRSm| clear; lia| clear; lia]).
          assert (RSH18m : EX.rng RNGm (shadow_of (ac_fr F) + 18) 1) by (eapply EX.rng_sub; [exact FFRSm| clear; lia| clear; lia]).
          (* ==== target_run+0xdf0: the two locals' shadow back to 0xf8 ; s8 := 1 ; s6 := the op word ; the accounting tail ==== *)
          eapply W4.au4_skip with (F := FRm) (fc := fcm) (S1 := ac_s1 F) (vA := V_A F) (SH := shadow_of (ac_fr F));
            first [ exact MI17 | exact C360_17 | exact SH16_17 | exact SH18_17 | exact RS360m | exact RSH16m | exact RSH18m
                  | exact SHF0 | (left; exact SHS1) | (clear - SHF0 SHS1 ES1 S1T47; lia)
                  | exact S1L4 | exact S1T47 | exact S18_4 | idtac ].
          intros m18 y10' MU18 WM18 MI18 SH16_18 SH18_18 C360_18.
          apply EX.evtF_done. cbv beta iota.
          apply HS.implMDA_retD'. cbv beta. subst KQ. cbv beta. cbn [fst snd].
          replace (wz W4.AU_TAIL_CLAMP) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP)
            by (apply bv_eq; vm_compute; reflexivity).
          (* ---- the arm's frame at m18: the invariant, the slots, the scratch (words, band, shadow band), the window ---- *)
          assert (MC18 : MemInvAc LIBA HPA AI glob_shzA F RNGm dm sm m18 cm)
            by (eapply (BA.minvc_bandA LIBA HPA AI glob_shzA LRF GSF); [exact MC17| exact AOKs| exact MU18| exact WM18| exact WSBAND| exact MI18]).
          assert (PSL18 : pslotsA F m18).
          { eapply (pslotsA_band4 F m17 m18 _ AOKs ES1 MU18 WM18 WSBAND).
            eapply (pslotsA_munch4 F mm m17 W17 PSLm MU17 WM17); subst W17; cbn [disjoint_from]; clear - PVS1; repeat split; try exact I; lia. }
          pose proof (scrkA_presFA4 AI F (winVA F) m14 mk AOK ES1 S1T47 NWs PRk SK14) as SKk.
          pose proof (scrkA_presFA4 AI F (winVA F) mk mm AOK ES1 S1T47 NWs PRm SKk) as SKm.
          assert (SK17 : A2P.scrkA F m17).
          { eapply (A2P.scrkA_munchA F mm m17 W17 SKm MU17 WM17 S1Z S1M8); subst W17; cbn [disjoint_from]; clear - PVS1 SHS1x;
              repeat split; try exact I; lia. }
          assert (SK18 : A2P.scrkA F m18).
          { eapply (A2P.scrkA_munchA F m17 m18 _ SK17 MU18 WM18 S1Z S1M8); cbn [disjoint_from].
            - clear - SEPB SHS1 FRS1 SHF0. repeat split; try exact I; lia.
            - rewrite (MA.shadow_of_div (ac_s1 F)). rewrite SHF. unfold SHB.
              clear - FBK FSZ FRB FR1128 ALO' LOS' ES1 AL S1T47 IMG0. Z.div_mod_to_equations. repeat split; try exact I; lia. }
          assert (BAND18 : forall A cs, ((ac_fr F + 32 <= A /\ A + Z.of_nat (cells_size cs) <= ac_fr F + 480)
                              \/ (shadow_of (ac_fr F) + 4 <= A /\ A + Z.of_nat (cells_size cs) <= shadow_of (ac_fr F) + 60)) ->
                              disjoint_from [(shadow_of (ac_fr F) + 16, shadow_of (ac_fr F) + 17); (shadow_of (ac_fr F) + 18, shadow_of (ac_fr F) + 19)]
                                A (Z.of_nat (cells_size cs)) ->
                              rw_cells psegs m14 A cs -> rw_cells psegs m18 A cs).
          { intros A cs HA D R. eapply rw_cells_transport; [exact (BANDm A cs HA R)| exact MU18| exact WM18| exact D]. }
          assert (BAND18J : exists j, rw_cells psegs m18 (ac_fr F + 32) [CB 448 j]).
          { eapply (band_join4 m18 (ac_fr F + 32) jb0 (C4 (wz pend)) jb2 (C4 (wz pbits)) jb4); [reflexivity| reflexivity| | | | |].
            - apply BAND18; [left; cbn [cells_size csize]; clear; lia| cbn [disjoint_from cells_size csize Nat.add];
                             clear - SEPB; repeat split; try exact I; lia| exact BA0_14].
            - replace (ac_fr F + 32 + 96) with (ac_fr F + 128) by (clear; lia).
              apply BAND18; [left; cbn [cells_size csize]; clear; lia| cbn [disjoint_from cells_size csize Nat.add];
                             clear - SEPB; repeat split; try exact I; lia| exact PP14].
            - apply BAND18; [left; cbn [cells_size csize]; clear; lia| cbn [disjoint_from cells_size csize Nat.add];
                             clear - SEPB; repeat split; try exact I; lia| exact BA2_14].
            - replace (ac_fr F + 32 + 112) with (ac_fr F + 144) by (clear; lia).
              apply BAND18; [left; cbn [cells_size csize]; clear; lia| cbn [disjoint_from cells_size csize Nat.add];
                             clear - SEPB; repeat split; try exact I; lia| exact PB14].
            - apply BAND18; [left; cbn [cells_size csize]; clear; lia| cbn [disjoint_from cells_size csize Nat.add];
                             clear - SEPB; repeat split; try exact I; lia| exact BA4_14]. }
          assert (E248 : Z_to_bv 8 (-8) = Z_to_bv 8 248) by (apply bv_eq; vm_compute; reflexivity).
          rewrite E248 in SH16_18, SH18_18.
          assert (SHB18 : rw_cells psegs m18 (shadow_of (ac_fr F) + 4) SF.fkband_cells).
          { apply shband_join4; [| exact SH16_18| | exact SH18_18|].
            - apply BAND18; [right; change (cells_size (firstn 12 SF.fkband_cells)) with 12%nat; clear; lia|
                             change (cells_size (firstn 12 SF.fkband_cells)) with 12%nat; cbn [disjoint_from]; clear; repeat split; try exact I; lia|
                             exact SB0_14].
            - apply BAND18; [right; change (cells_size (firstn 1 (skipn 13 SF.fkband_cells))) with 1%nat; clear; lia|
                             change (cells_size (firstn 1 (skipn 13 SF.fkband_cells))) with 1%nat; cbn [disjoint_from]; clear; repeat split; try exact I; lia|
                             exact SB17_14].
            - apply BAND18; [right; change (cells_size (skipn 15 SF.fkband_cells)) with 41%nat; clear; lia|
                             change (cells_size (skipn 15 SF.fkband_cells)) with 41%nat; cbn [disjoint_from]; clear; repeat split; try exact I; lia|
                             exact SB19_14]. }
          pose proof (pscratchA_of4 F m18 SK18 BAND18J SHB18) as PSC18.
          assert (PRA18 : presFA AI F (winArmA F) m m18).
          { apply (BA.presFA_band_closeA AI F m m18 AOKs).
            eapply (LF.presFA_trans AI); [exact PRA14|].
            eapply (LF.presFA_trans AI); [exact (LF.presFA_widen AI F _ _ m14 mk WVA PRk)|].
            eapply (LF.presFA_trans AI); [exact (LF.presFA_widen AI F _ _ mk mm WVA PRm)|].
            eapply (LF.presFA_trans AI).
            { eapply (LF.presFA_widen AI F); [| exact PR17]. intros x. apply WCU. subst W17.
              repeat (apply Forall_cons; [cbn [fst snd]; clear - PVS1 PVLO ALO' LOS' ES1; lia|]); apply Forall_nil. }
            exact (BA.presFA_bandA AI F RNGm sm LAk LBLk mm m17 m18 _ HPm AOKs MU18 WM18 WSBAND). }
          assert (FPK18 : AFpZone.fpk (ac_L F) RNG RNGm).
          { eapply AFpZone.fpk_trans; [exact FPLE2|]. eapply AFpZone.fpk_trans; [exact FPLE3|].
            eapply AFpZone.fpk_trans; [exact FPKk| exact FPLEm]. }
          (* ==== the accounting tail +0x35e4 (s4 = rc != 0): the arm's post, by ACCT ==== *)
          assert (RCOK : forall r, ZArmsD.rc_okZ r = Z.min (if r =? 0 then 0 else 1) 2).
          { intros r. unfold ZArmsD.rc_okZ. replace (r =? Z_OK) with (r =? 0) by reflexivity. destruct (r =? 0); reflexivity. }
          eapply (acct_exit4 F RNG RNGm d dm m m18 sm cm (if zr_rc zr =? 0 then 0 else 1) (ZArmsD.rc_okZ (zr_rc zr)));
            [destruct (zr_rc zr =? 0); clear; lia| exact (RCOK (zr_rc zr))| exact FPK18|].
          unfold AP.acct_preA.
          refine (conj AOK (conj ES1 (conj S1T (conj FPm (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC18 (conj PSL18 (conj PSC18
                    (conj PRA18 (conj DIm (conj _ FRMm))))))))))))))); [rewrite RCOK; destruct (zr_rc zr =? 0); clear; lia| cbn; clear; lia|].
          eapply (K25.mf_arm_frame (7 + jk + 1)); [exact MFm|
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX;
            clear - JK; lia].
  Qed.

  (**      cut (                     ): a tail of dparams_AU4 as one Section lemma, its statement the context and goal
      printed at the cut (cut down to what the tail and the goal name), so the core's Qed does not re-check it *)
  Lemma tail4_m14 :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : dstate AsanCtrl.aptr zt zobj),
    forall (s : PStateA),
    forall (s0 : bv 64),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : actx_okA F),
    forall (ES1 : eq (ac_s1 F) (ac_sp F)),
    forall (S1T : Z.le (Z.add (ac_s1 F) 536) (ABase.al_top (ac_L F))),
    forall (c : vmc),
    forall (ROOM0 : arm_room d),
    forall (NOK : Z.lt (d_n_ok d) (d_budget d)),
    forall (NLE : Z.lt (d_n_liberr d) (d_budget d)),
    forall (NSK : Z.lt (d_n_skip d) (d_budget d)),
    forall (A32 : eq (Z.modulo (ac_sp F) 32) 0),
    forall (LOS : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SMF3x : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (AOKs : actx_siteA F),
    forall (AL : Z.le 140735332483072 ATOP),
    forall (AH : Z.le ATOP 140737479966720),
    forall (V : VAT psegs m (V_A F) c),
    forall (S1T47 : Z.le (Z.add (ac_s1 F) 536) (Z.pow 2 47)),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (C1 : rw_cells psegs m1 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (PR01 : presFA AI F (fun a : Z => or (winVA F a) (and (not (eq (Z.add (ac_s1 F) 360) 0)) (and (Z.le (Z.add (ac_s1 F) 360) a) (Z.lt a (Z.add (Z.add (ac_s1 F) 360) 8))))) m m1),
    forall (slot : N),
    forall (hnv : Z),
    forall (d2 : dstate AsanCtrl.aptr zt zobj),
    forall (st2 : PStateA),
    forall (RNG2 : ExecF.footprint),
    forall (FPLE2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (pv : Z),
    forall (SLT : N.lt slot 16),
    forall (b0 : Z),
    forall (b1 : Z),
    forall (S1 : eq (fst (A_hsiteS.u8DA (L5.u5_dsA d2 1))) b1),
    forall (SEP : Z.le (Z.add (Z.add (ac_fr F) 480) 648) (ac_s1 F)),
    forall (S1L4 : Z.le 0 (ac_s1 F)),
    forall (S18_4 : eq (Z.modulo (ac_s1 F) 8) 0),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (NWs : forall (a : Z) (_ : and (Z.le (ac_s1 F) a) (Z.lt a (Z.add (ac_s1 F) 536))), not (winVA F a)),
    forall (NWv : forall (a : Z) (_ : and (Z.le (Z.add (ac_fr F) 32) a) (Z.lt a (Z.add (ac_fr F) 480))), not (winVA F a)),
    forall (PR15 : presFA AI F (WD.hnWinA F (Z.add (ac_s1 F) 504)) m1 m5),
    forall (C360_5 : rw_cells psegs m5 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (LA5 LBL5 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (HP5 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA5 LBL5))) (ac_fk F)) m5),
    forall (cf : Z),
    forall (FSZ : Z.le 1128 (BA.AF.fk_fsize cf)),
    forall (FBK : or (and (Z.le 6533120 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) 2147446784)) (and (Z.le 17594333495296 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) ATOP))),
    forall (KL5 : Z.lt 2147446784 (Z.add (shadow_of (ac_fr F)) 4)),
    forall (SH60 : Z.le (Z.add (shadow_of (ac_fr F)) 60) 17594333495296),
    forall (FR1128 : Z.le (Z.add (ac_fr F) 1128) ATOP),
    forall (ALO' : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS' : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SHF : eq (shadow_of (ac_fr F)) (Z.add (Z.div (ac_fr F) 8) SHB)),
    forall (jb0 jb2 jb4 : list (bv 8)),
    forall (BA0 : rw_cells psegs m5 (Z.add (ac_fr F) 32) (cons (CB 96 jb0) nil)),
    forall (BA2 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 100) (cons (CB 12 jb2) nil)),
    forall (BA4 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 116) (cons (CB 332 jb4) nil)),
    forall (SB0 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 4) (firstn 12 ASpFrame.fkband_cells)),
    forall (SB17 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 17) (firstn 1 (skipn 13 ASpFrame.fkband_cells))),
    forall (SB19 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 19) (skipn 15 ASpFrame.fkband_cells)),
    forall (FRB : and (Z.le 0 (ac_fr F)) (Z.le (Z.add (ac_fr F) 2048) ATOP)),
    forall (SHF0 : Z.le 0 (shadow_of (ac_fr F))),
    forall (SEPB : or (Z.le (Z.add (shadow_of (ac_fr F)) 60) (Z.add (ac_fr F) 32)) (Z.le (Z.add (ac_fr F) 480) (Z.add (shadow_of (ac_fr F)) 4))),
    forall (SHS1 : Z.le (Z.add (shadow_of (ac_fr F)) 24) (ac_s1 F)),
    forall (IS1 : Z.le 6533120 (ac_s1 F)),
    forall (FRS1 : Z.le (Z.add (ac_fr F) 480) (ac_s1 F)),
    forall (IMG0 : Z.le 0 6533120),
    forall (W3BAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil))))),
    forall (WSBAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) nil))),
    forall (PV0 : Z.lt 0 pv),
    forall (PV8 : eq (Z.modulo pv 8) 0),
    forall (PVB : or (and (Z.le 6533120 pv) (Z.le (Z.add pv 112) 2147446784)) (and (Z.le (Z.add 17594333495296 16) pv) (Z.le (Z.add pv 112) ATOP))),
    forall (PVFR : or (Z.le (Z.add pv 112) (ac_fr F)) (Z.le (Z.add (ac_fr F) 1128) pv)),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (MU6 : munch (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil)))) m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (c0 c1 : Z),
    let oc : Z := Z.modulo (Z.add c0 (Z.mul 256 c1)) 16385 in
    forall (pend pbits : Z),
    forall (m7 : forall _ : bv 64, option (bv 8)),
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    forall (SK7 : A2P.scrkA F m7),
    forall (sj0 : list (bv 8)),
    forall (w152 w232 : bv 64),
    forall (SWJ0 : rw_cells psegs m7 (Z.add (ac_s1 F) 112) (cons (CB 40 sj0) nil)),
    forall (SW152 : rw_cells psegs m7 (Z.add (ac_s1 F) 152) (cons (C8 w152) nil)),
    forall (SW232 : rw_cells psegs m7 (Z.add (ac_s1 F) 232) (cons (C8 w232) nil)),
    forall (A2' : Z),
    forall (SOR7 : and (Z.le 0 (Z.add A2' 16)) (Z.lt (Z.add A2' 16) (Z.pow 2 64))),
    forall (PVH : Z.le (Z.add pv 112) (Z.pow 2 47)),
    forall (PVS1 : Z.le (Z.add pv 112) (ac_s1 F)),
    forall (PVSH32 : or (Z.le (Z.add (Z.add (Z.shiftr (Z.add pv 32) 3) SHB) 1) (Z.add pv 24)) (Z.le (Z.add pv 40) (Z.add (Z.shiftr (Z.add pv 32) 3) SHB))),
    forall (m8 : forall _ : bv 64, option (bv 8)),
    let W8 : list (prod Z Z) := cons (pair pv (Z.add pv 8)) (cons (pair (Z.add pv 8) (Z.add pv 12)) (cons (pair (Z.add (ac_s1 F) 160) (Z.add (ac_s1 F) 168)) (cons (pair (Z.add (ac_s1 F) 168) (Z.add (ac_s1 F) 176)) (cons (pair (Z.add pv 24) (Z.add pv 32)) nil)))) in
    forall (MU8 : munch W8 m7 m8),
    forall (WM8 : wmono psegs m7 m8),
    forall (SW160_8 : rw_cells psegs m8 (Z.add (ac_s1 F) 160) (cons (C8 (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 24) 3) SHB))) nil)),
    forall (SW168_8 : rw_cells psegs m8 (Z.add (ac_s1 F) 168) (cons (C8 (Z_to_bv 64 (Z.add pv 24))) nil)),
    forall (PR78 : presFA AI F (fun a : Z => or (winVA F a) (ex (fun iv : prod Z Z => and (In iv W8) (and (Z.le (ac_sp F) (fst iv)) (and (Z.le (fst iv) a) (Z.lt a (snd iv))))))) m7 m8),
    let W10 : list (prod Z Z) := cons (pair (Z.add (V_A F) 16) (Z.add (V_A F) 24)) (cons (pair (Z.sub (ac_sp F) 16) (ac_sp F)) nil) in
    forall (m10 : forall _ : bv 64, option (bv 8)),
    forall (LA8 LBL8 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (HP8 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA8 LBL8))) (ac_fk F)) m8),
    forall (OCR : and (Z.le 0 oc) (Z.le oc 16384)),
    forall (MU810 : munch W10 m8 m10),
    forall (WM810 : wmono psegs m8 m10),
    forall (HW10 : Forall (ArmTopKitA.VSw F) W10),
    forall (DJW10 : forall (A n : Z) (_ : or (Z.le (Z.add A n) (V_A F)) (Z.le (Z.add (V_A F) A_V_SIZE) A)) (_ : or (Z.le (Z.add A n) (Z.sub (ac_sp F) 16)) (Z.le (ac_sp F) A)), disjoint_from W10 A n),
    forall (m11 : forall _ : bv 64, option (bv 8)),
    let W11 : list (prod Z Z) := cons (pair (Z.add (ac_s1 F) 232) (Z.add (ac_s1 F) 240)) (cons (pair (Z.add (ac_s1 F) 152) (Z.add (ac_s1 F) 160)) (cons (pair (Z.add pv 32) (Z.add pv 36)) nil)) in
    forall (MU11 : munch W11 m10 m11),
    forall (WM11 : wmono psegs m10 m11),
    forall (SW232_11 : rw_cells psegs m11 (Z.add (ac_s1 F) 232) (cons (C8 (Z_to_bv 64 (Z.add pv 32))) nil)),
    forall (SW152_11 : rw_cells psegs m11 (Z.add (ac_s1 F) 152) (cons (C8 (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 32) 3) SHB))) nil)),
    forall (PR1011 : presFA AI F (fun a : Z => or (winVA F a) (ex (fun iv : prod Z Z => and (In iv W11) (and (Z.le (ac_sp F) (fst iv)) (and (Z.le (fst iv) a) (Z.lt a (snd iv))))))) m10 m11),
    forall (m12 : forall _ : bv 64, option (bv 8)),
    forall (RCR : and (Z.le (Z.opp (Z.pow 2 31)) (zr_rc zr)) (Z.lt (zr_rc zr) (Z.pow 2 31))),
    forall (OLEN : Z.le (zlength (zr_output zr)) oc),
    forall (OBY : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (zr_output zr)),
    forall (PR1112 : presFA AI F (winVA F) m11 m12),
    forall (BANDC : forall (A : Z) (cs : list cell) (_ : or (and (Z.le (Z.add (ac_fr F) 32) A) (Z.le (Z.add A (Z.of_nat (cells_size cs))) (Z.add (ac_fr F) 480))) (and (Z.le (Z.add (shadow_of (ac_fr F)) 4) A) (Z.le (Z.add A (Z.of_nat (cells_size cs))) (Z.add (shadow_of (ac_fr F)) 60)))) (_ : rw_cells psegs m6 A cs), rw_cells psegs m12 A cs),
    forall (SH16_12 : rw_cells psegs m12 (Z.add (shadow_of (ac_fr F)) 16) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (SH18_12 : rw_cells psegs m12 (Z.add (shadow_of (ac_fr F)) 18) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (m13 : forall _ : bv 64, option (bv 8)),
    forall (PP13 : rw_cells psegs m13 (Z.add (ac_fr F) 128) (cons (C4 (Z_to_bv 64 pend)) nil)),
    forall (PB13 : rw_cells psegs m13 (Z.add (ac_fr F) 144) (cons (C4 (Z_to_bv 64 pbits)) nil)),
    forall (PR1213 : presFA AI F (fun a : Z => or (and (Z.le (Z.add (ac_fr F) 128) a) (Z.lt a (Z.add (Z.add (ac_fr F) 128) 4))) (and (Z.le (Z.add (ac_fr F) 144) a) (Z.lt a (Z.add (Z.add (ac_fr F) 144) 4)))) m12 m13),
    let W13 : list (prod Z Z) := cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) (cons (pair (ac_lo F) (ac_sp F)) nil)) in
    forall (MU13 : munch W13 m12 m13),
    forall (WM13 : wmono psegs m12 m13),
    forall (SP16 : eq (Z.modulo (ac_sp F) 16) 0),
    forall (SPN : Z.le (Z.add (Z.sub (ac_sp F) ARM_STACK_A) NS.NOTE_STACK_A) (ac_sp F)),
    forall (st3 : PStateA),
    forall (RNG3 : ExecF.footprint),
    forall (FPLE3 : AFpZone.fpk (ac_L F) RNG2 RNG3),
    forall (nw0 nw1 nw2 ne0 ne1 ne2 ne3 ne4 ne5 ne6 ne7 nw3 nw4 nw5 nw6 : bv 64),
    forall (FR3 : bvmap 5 (bv 64)),
    forall (fc3 : bv 32),
    forall (m14 : forall _ : bv 64, option (bv 8)),
    forall (FRM14 : frm0 fc3),
    forall (d13 : dstate AsanCtrl.aptr zt zobj),
    forall (c13 : vmc),
    forall (MC14 : MemInvAc (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNG3 d13 st3 m14 c13),
    forall (PR1314 : presFA AI F (winVA F) m13 m14),
    forall (NTH13 : eq (nthN slot (DSt.d_h d13) h_empty) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}),
    forall (PWS13 : eq (nthN slot (pws c13) 0) pv),
    forall (OB13 : Z.lt (Z.add (DSt.d_out_bytes d13) (Z.mul 239 2)) (Z.pow 2 63)),
    forall (DI13 : dinv d13),
    forall (MF013 : K25.mf (Z.add 6 1) d d13),
    forall (FP3 : fpA F RNG3),
    forall (PVLO : Z.le (Z.add pv 112) (ac_lo F)),
    forall (CV14 : rw_cells psegs m14 (Z.add pv 32) (cons (C4 (Z_to_bv 64 (Z.sub oc (zlength (zr_output zr))))) nil)),
    forall (S1C14 : forall (A : Z) (cs : list cell) (_ : rw_cells psegs m11 A cs) (_ : Z.le (ac_s1 F) A) (_ : Z.le (Z.add A (Z.of_nat (cells_size cs))) (Z.add (ac_s1 F) 536)), rw_cells psegs m14 A cs),
    forall (W811 : forall (A : Z) (cs : list cell) (_ : rw_cells psegs m8 A cs) (_ : Z.le (Z.add (ac_s1 F) 160) A) (_ : Z.le (Z.add A (Z.of_nat (cells_size cs))) (Z.add (ac_s1 F) 232)), rw_cells psegs m11 A cs),
    forall (SW152_14 : rw_cells psegs m14 (Z.add (ac_s1 F) 152) (cons (C8 (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 32) 3) SHB))) nil)),
    forall (SW232_14 : rw_cells psegs m14 (Z.add (ac_s1 F) 232) (cons (C8 (Z_to_bv 64 (Z.add pv 32))) nil)),
    forall (SW160_14 : rw_cells psegs m14 (Z.add (ac_s1 F) 160) (cons (C8 (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 24) 3) SHB))) nil)),
    forall (SW168_14 : rw_cells psegs m14 (Z.add (ac_s1 F) 168) (cons (C8 (Z_to_bv 64 (Z.add pv 24))) nil)),
    forall (PSL14 : pslotsA F m14),
    forall (S424_14 : rw_cells psegs m14 (Z.add (ac_s1 F) 424) (cons (C8 (Z_to_bv 64 SF.A_SCO_BASE)) nil)),
    forall (SO14 : rw_cells psegs m14 AddrAU.d_sc_out (cons (C8 (Z_to_bv 64 (Z.add A2' 16))) nil)),
    forall (OLEN' : and (Z.le 0 (zlength (zr_output zr))) (Z.le (zlength (zr_output zr)) 16384)),
    forall (OUT14 : bytes_at psegs m14 (Z.add A2' 16) (to_bytes (zr_output zr))),
    forall (SHZ32_14 : u8ro psegs m14 (shadow_of (Z.add pv 32)) (cons (Z_to_bv 8 0) nil)),
    forall (RS152_3 : EX.rng RNG3 (Z.add (ac_s1 F) 152) 8),
    forall (RS232_3 : EX.rng RNG3 (Z.add (ac_s1 F) 232) 8),
    forall (RS160_3 : EX.rng RNG3 (Z.add (ac_s1 F) 160) 8),
    forall (RS168_3 : EX.rng RNG3 (Z.add (ac_s1 F) 168) 8),
    forall (RS424_3 : EX.rng RNG3 (Z.add (ac_s1 F) 424) 8),
    forall (RP32_3 : EX.rng RNG3 (Z.add pv 32) 4),
    forall (RSCO3 : EX.rng RNG3 AddrAU.d_sc_out 8),
    forall (RSV32_3 : EX.rng RNG3 (Z.add (Z.shiftr (Z.add pv 32) 3) SHB) 1),
    ImplA.implMDA RNG3 (bindD match zr_output zr with | nil => ret tt | cons z0 l => zreport psa_so set_so_psa (DslBytes.s "  out") (zr_rc zr) (cons z0 l) end (fun _ : unit => bindD (ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr)) (fun _ : unit => ret (ZArmsD.rc_okZ (zr_rc zr)))) d13) st3 (fun (r : prod Z (dstate AsanCtrl.aptr zt zobj)) (s' : PStateA) (RNG' : ExecF.footprint) (ms' : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 4) (fst r) (snd r)) s' (fun (r0 : prod unit (dstate AsanCtrl.aptr zt zobj)) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'0 : machine_state) => and (AFpZone.fpk (ac_L F) RNG RNG'0) (arm_postA (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F 4 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) s0 r0 s'0 RNG'0 ms'0)) ms') (MS (mkR (Z_to_bv 64 W4.AU4_RET_NOTE) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) nw0 nw1 nw2 s0 (Z_to_bv 64 (ac_s1 F)) ne0 ne1 ne2 ne3 ne4 ne5 ne6 ne7 (Z_to_bv 64 pv) (Z_to_bv 64 (zr_rc zr)) (Z_to_bv 64 (Z.add (ac_fr F) 128)) (Z_to_bv 64 (Z.modulo (Z.add c0 (Z.mul 256 c1)) 16385)) (Z_to_bv 64 (Z.sub (Z.modulo b0 11) 1)) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 (Z.modulo b1 5)) (Z_to_bv 64 (Z.add (ac_fr F) 144)) (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (Z.add (V_A F) 576)) nw3 nw4 nw5 nw6) FR3 (ret_pc (Z_to_bv 64 W4.AU4_RET_NOTE)) fc3 None m14 (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 fc m AOK ES1 S1T c ROOM0 NOK NLE NSK A32 LOS SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv d2 st2 RNG2 FPLE2 pv SLT b0 b1 S1 SEP S1L4 S18_4 m5 NWs NWv PR15 C360_5 LA5 LBL5 HP5 cf FSZ FBK KL5 SH60 FR1128 ALO' LOS' SHF jb0 jb2 jb4 BA0 BA2 BA4 SB0 SB17 SB19 FRB SHF0 SEPB SHS1 IS1 FRS1 IMG0 W3BAND WSBAND PV0 PV8 PVB PVFR m6 MU6 WM6 ds' zr c0 c1 oc pend pbits m7 PR67 SK7 sj0 w152 w232 SWJ0 SW152 SW232 A2' SOR7 PVH PVS1 PVSH32 m8 W8 MU8 WM8 SW160_8 SW168_8 PR78 W10 m10 LA8 LBL8 HP8 OCR MU810 WM810 HW10 DJW10 m11 W11 MU11 WM11 SW232_11 SW152_11 PR1011 m12 RCR OLEN OBY PR1112 BANDC SH16_12 SH18_12 m13 PP13 PB13 PR1213 W13 MU13 WM13 SP16 SPN st3 RNG3 FPLE3 nw0 nw1 nw2 ne0 ne1 ne2 ne3 ne4 ne5 ne6 ne7 nw3 nw4 nw5 nw6 FR3 fc3 m14 FRM14 d13 c13 MC14 PR1314 NTH13 PWS13 OB13 DI13 MF013 FP3 PVLO CV14 S1C14 W811 SW152_14 SW232_14 SW160_14 SW168_14 PSL14 S424_14 SO14 OLEN' OUT14 SHZ32_14 RS152_3 RS232_3 RS160_3 RS168_3 RS424_3 RP32_3 RSCO3 RSV32_3.
        (* ---- the arm's frame at m14, for the exit: the presFA chain from the entry, the scratch words, the band parts, the
                op word at s1 + 360 ---- *)
        assert (WVA : forall x, winVA F x -> BA.winArmShA F x) by (intros x X; left; left; exact X).
        assert (WCU : forall (W : list (Z * Z)) x,
                   Forall (fun iv : Z * Z => snd iv <= ac_sp F \/ (ac_s1 F + 112 <= fst iv /\ snd iv <= ac_s1 F + 176)
                                             \/ (ac_s1 F + 232 <= fst iv /\ snd iv <= ac_s1 F + 240)) W ->
                   (winVA F x \/ exists iv, In iv W /\ ac_sp F <= fst iv /\ fst iv <= x < snd iv) -> BA.winArmShA F x).
        { intros W x FW [X|(iv & IN & H1 & H2)]; [left; left; exact X|].
          rewrite Forall_forall in FW. destruct (FW iv IN) as [Y|[Y|Y]].
          - exfalso; clear - Y H1 H2; lia.
          - left; right; left. unfold SF.A_SCR1. clear - Y H2; lia.
          - left; right; right; left. unfold SF.A_SCR2. clear - Y H2; lia. }
        assert (PRA5 : presFA AI F (BA.winArmShA F) m m5).
        { eapply (LF.presFA_trans AI).
          - eapply (LF.presFA_widen AI F); [| exact PR01].
            intros x [X|[_ X]]; [left; left; exact X| left; right; right; right; left; unfold SF.A_SCR3; clear - X; lia].
          - eapply (LF.presFA_widen AI F); [| exact PR15].
            intros x [X|[_ X]]; [left; left; exact X| left; right; right; right; right; left; unfold SF.A_SCR4; clear - X; lia]. }
        assert (PR810 : presFA AI F (winVA F) m8 m10).
        { apply (MA.presF_armA AI F RNG2 st2 LA8 LBL8 m8 m10 W10 [] HP8 AOKs MU810 WM810
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.VS_warm F _ HW10)). intros iv []. }
        assert (PRA14 : presFA AI F (BA.winArmShA F) m m14).
        { eapply (LF.presFA_trans AI); [exact PRA5|].
          eapply (LF.presFA_trans AI); [exact (BA.presFA_bandA AI F RNG2 st2 LA5 LBL5 m5 m5 m6 _ HP5 AOKs MU6 WM6 W3BAND)|].
          eapply (LF.presFA_trans AI); [exact (LF.presFA_widen AI F _ _ m6 m7 WVA PR67)|].
          eapply (LF.presFA_trans AI).
          { eapply (LF.presFA_widen AI F); [| exact PR78]. intros x. apply WCU. subst W8.
            repeat (apply Forall_cons; [cbn [fst snd]; clear - PVS1 PVLO ALO' LOS' ES1; lia|]); apply Forall_nil. }
          eapply (LF.presFA_trans AI); [exact (LF.presFA_widen AI F _ _ m8 m10 WVA PR810)|].
          eapply (LF.presFA_trans AI).
          { eapply (LF.presFA_widen AI F); [| exact PR1011]. intros x. apply WCU. subst W11.
            repeat (apply Forall_cons; [cbn [fst snd]; clear - PVS1 PVLO ALO' LOS' ES1; lia|]); apply Forall_nil. }
          eapply (LF.presFA_trans AI); [exact (LF.presFA_widen AI F _ _ m11 m12 WVA PR1112)|].
          eapply (LF.presFA_trans AI); [| exact (LF.presFA_widen AI F _ _ m13 m14 WVA PR1314)].
          eapply (LF.presFA_widen AI F); [| exact PR1213].
          intros x [X|X]; left; right; right; right; right; right; unfold SF.A_TR_LOCALS; clear - X; lia. }
        (* the scratch words (scrkA) from m7 to m14 *)
        assert (S1M8 : ac_s1 F mod 8 = 0) by (rewrite ES1; clear - A32; Z.div_mod_to_equations; lia).
        assert (S1Z : 0 <= ac_s1 F) by (clear - IS1 IMG0; lia).
        assert (SHS1x : shadow_of (ac_s1 F) + 68 <= ac_lo F /\ (pv + 112 <= shadow_of (ac_s1 F) \/ shadow_of (ac_s1 F) + 68 <= pv)
                        /\ shadow_of (ac_s1 F) + 68 <= ac_s1 F
                        /\ (ac_fr F + 1128 <= shadow_of (ac_s1 F) \/ shadow_of (ac_s1 F) + 68 <= ac_fr F + 32)).
        { pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
          rewrite (MA.shadow_of_div (ac_s1 F)). unfold SHB.
          clear - PVB FBK FSZ FRB FR1128 ALO' LOS' ES1 AL AR S1T47 IMG0. Z.div_mod_to_equations. lia. }
        assert (SWJ0_8 : rw_cells psegs m8 (ac_s1 F + 112) [CB 40 sj0]).
        { eapply rw_cells_transport; [exact SWJ0| exact MU8| exact WM8|]. subst W8. cbn [disjoint_from cells_size csize Nat.add].
          clear - PVS1. repeat split; try exact I; lia. }
        assert (SW152_8 : rw_cells psegs m8 (ac_s1 F + 152) [C8 w152]).
        { eapply rw_cells_transport; [exact SW152| exact MU8| exact WM8|]. subst W8. cbn [disjoint_from cells_size csize Nat.add].
          clear - PVS1. repeat split; try exact I; lia. }
        assert (SW232_8 : rw_cells psegs m8 (ac_s1 F + 232) [C8 w232]).
        { eapply rw_cells_transport; [exact SW232| exact MU8| exact WM8|]. subst W8. cbn [disjoint_from cells_size csize Nat.add].
          clear - PVS1. repeat split; try exact I; lia. }
        assert (SK8 : A2P.scrkA F m8).
        { eapply (scrkA_wr4 F m7 m8 W8 sj0 (C8 w152) (C8 (wz (Z.shiftr (pv + 24) 3 + SHB))) (C8 (wz (pv + 24))) (C8 w232)); [exact SK7| exact MU8| exact WM8| exact S1Z| exact S1M8| | | reflexivity| reflexivity| reflexivity| reflexivity
                                          | exact SWJ0_8| exact SW152_8| exact SW160_8| exact SW168_8| exact SW232_8];
            subst W8; cbn [disjoint_from]; clear - PVS1 SHS1x; repeat split; try exact I; lia. }
        assert (SK10 : A2P.scrkA F m10).
        { eapply (A2P.scrkA_munchA F m8 m10 W10 SK8 MU810 WM810 S1Z S1M8); subst W10; cbn [disjoint_from];
            clear - SEP ES1 SHS1x FR1128 ALO' LOS'; unfold V_A, A_V_OFF, A_V_SIZE in *; repeat split; try exact I; lia. }
        assert (SWJ0_11 : rw_cells psegs m11 (ac_s1 F + 112) [CB 40 sj0]).
        { eapply rw_cells_transport; [| exact MU11| exact WM11| subst W11; cbn [disjoint_from cells_size csize Nat.add]; clear - PVS1; repeat split; try exact I; lia].
          eapply rw_cells_transport; [exact SWJ0_8| exact MU810| exact WM810| apply DJW10; cbn [cells_size csize Nat.add]; clear - SEP ES1;
            unfold V_A, A_V_OFF, A_V_SIZE in *; lia]. }
        pose proof (W811 _ _ SW160_8 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia)) as SW160_11.
        pose proof (W811 _ _ SW168_8 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia)) as SW168_11.
        assert (SK11 : A2P.scrkA F m11).
        { eapply (scrkA_wr4 F m10 m11 W11 sj0 (C8 (wz (Z.shiftr (pv + 32) 3 + SHB))) (C8 (wz (Z.shiftr (pv + 24) 3 + SHB))) (C8 (wz (pv + 24)))
                    (C8 (wz (pv + 32)))); [exact SK10| exact MU11| exact WM11| exact S1Z| exact S1M8| | | reflexivity| reflexivity| reflexivity| reflexivity
                                            | exact SWJ0_11| exact SW152_11| exact SW160_11| exact SW168_11| exact SW232_11];
            subst W11; cbn [disjoint_from]; clear - PVS1 SHS1x; repeat split; try exact I; lia. }
        pose proof (scrkA_presFA4 AI F (winVA F) m11 m12 AOK ES1 S1T47 NWs PR1112 SK11) as SK12.
        assert (SK13 : A2P.scrkA F m13).
        { eapply (A2P.scrkA_munchA F m12 m13 W13 SK12 MU13 WM13 S1Z S1M8); subst W13; cbn [disjoint_from];
            clear - SHS1x ES1 FRS1; repeat split; try exact I; lia. }
        pose proof (scrkA_presFA4 AI F (winVA F) m13 m14 AOK ES1 S1T47 NWs PR1314 SK13) as SK14.
        (* the band parts and the shadow-band parts from m5 to m14 *)
        assert (B514 : forall A cs, ((ac_fr F + 32 <= A /\ A + Z.of_nat (cells_size cs) <= ac_fr F + 480)
                          \/ (shadow_of (ac_fr F) + 4 <= A /\ A + Z.of_nat (cells_size cs) <= shadow_of (ac_fr F) + 60)) ->
                          disjoint_from [(shadow_of (ac_fr F) + 16, shadow_of (ac_fr F) + 17); (ac_fr F + 128, ac_fr F + 128 + 4);
                                         (shadow_of (ac_fr F) + 18, shadow_of (ac_fr F) + 19); (ac_fr F + 144, ac_fr F + 144 + 4)]
                                        A (Z.of_nat (cells_size cs)) ->
                          disjoint_from W13 A (Z.of_nat (cells_size cs)) ->
                          rw_cells psegs m5 A cs -> rw_cells psegs m14 A cs).
        { intros A cs HA D6 D13 R.
          eapply (band_presFA4 AI F (winVA F) m13 m14); [exact AOK| exact NWv| exact PR1314| exact HA|].
          eapply rw_cells_transport; [| exact MU13| exact WM13| exact D13].
          apply (BANDC A cs HA). eapply rw_cells_transport; [exact R| exact MU6| exact WM6| exact D6]. }
        assert (BA0_14 : rw_cells psegs m14 (ac_fr F + 32) [CB 96 jb0]).
        { apply B514; [left; cbn [cells_size csize]; clear; lia| | | exact BA0]; try subst W13; cbn [disjoint_from cells_size csize Nat.add];
            clear - SEPB FR1128 ALO' AL; repeat split; try exact I; lia. }
        assert (BA2_14 : rw_cells psegs m14 (ac_fr F + 32 + 100) [CB 12 jb2]).
        { apply B514; [left; cbn [cells_size csize]; clear; lia| | | exact BA2]; try subst W13; cbn [disjoint_from cells_size csize Nat.add];
            clear - SEPB FR1128 ALO' AL; repeat split; try exact I; lia. }
        assert (BA4_14 : rw_cells psegs m14 (ac_fr F + 32 + 116) [CB 332 jb4]).
        { apply B514; [left; cbn [cells_size csize]; clear; lia| | | exact BA4]; try subst W13; cbn [disjoint_from cells_size csize Nat.add];
            clear - SEPB FR1128 ALO' AL; repeat split; try exact I; lia. }
        assert (SB0_14 : rw_cells psegs m14 (shadow_of (ac_fr F) + 4) (firstn 12 SF.fkband_cells)).
        { apply B514; [right; change (cells_size (firstn 12 SF.fkband_cells)) with 12%nat; clear; lia| | | exact SB0];
            try subst W13; change (cells_size (firstn 12 SF.fkband_cells)) with 12%nat; cbn [disjoint_from];
            clear - SEPB FR1128 ALO' AL SH60; repeat split; try exact I; lia. }
        assert (SB17_14 : rw_cells psegs m14 (shadow_of (ac_fr F) + 17) (firstn 1 (skipn 13 SF.fkband_cells))).
        { apply B514; [right; change (cells_size (firstn 1 (skipn 13 SF.fkband_cells))) with 1%nat; clear; lia| | | exact SB17];
            try subst W13; change (cells_size (firstn 1 (skipn 13 SF.fkband_cells))) with 1%nat; cbn [disjoint_from];
            clear - SEPB FR1128 ALO' AL SH60; repeat split; try exact I; lia. }
        assert (SB19_14 : rw_cells psegs m14 (shadow_of (ac_fr F) + 19) (skipn 15 SF.fkband_cells)).
        { apply B514; [right; change (cells_size (skipn 15 SF.fkband_cells)) with 41%nat; clear; lia| | | exact SB19];
            try subst W13; change (cells_size (skipn 15 SF.fkband_cells)) with 41%nat; cbn [disjoint_from];
            clear - SEPB FR1128 ALO' AL SH60; repeat split; try exact I; lia. }
        assert (SH16_14 : rw_cells psegs m14 (shadow_of (ac_fr F) + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 4)]).
        { eapply (band_presFA4 AI F (winVA F) m13 m14); [exact AOK| exact NWv| exact PR1314| right; cbn [cells_size csize]; clear; lia|].
          eapply rw_cells_transport; [exact SH16_12| exact MU13| exact WM13|]. subst W13. cbn [disjoint_from cells_size csize Nat.add].
          clear - SEPB FR1128 ALO' AL SH60; repeat split; try exact I; lia. }
        assert (SH18_14 : rw_cells psegs m14 (shadow_of (ac_fr F) + 18) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 4)]).
        { eapply (band_presFA4 AI F (winVA F) m13 m14); [exact AOK| exact NWv| exact PR1314| right; cbn [cells_size csize]; clear; lia|].
          eapply rw_cells_transport; [exact SH18_12| exact MU13| exact WM13|]. subst W13. cbn [disjoint_from cells_size csize Nat.add].
          clear - SEPB FR1128 ALO' AL SH60; repeat split; try exact I; lia. }
        assert (PP14 : rw_cells psegs m14 (ac_fr F + 128) [C4 (wz pend)])
          by (eapply (band_presFA4 AI F (winVA F) m13 m14); [exact AOK| exact NWv| exact PR1314| left; cbn [cells_size csize]; clear; lia| exact PP13]).
        assert (PB14 : rw_cells psegs m14 (ac_fr F + 144) [C4 (wz pbits)])
          by (eapply (band_presFA4 AI F (winVA F) m13 m14); [exact AOK| exact NWv| exact PR1314| left; cbn [cells_size csize]; clear; lia| exact PB13]).
        (* the op word at s1 + 360 (want_def's hn store kept it) *)
        assert (C360_14 : rw_cells psegs m14 (ac_s1 F + 360) [C8 (wz (Z.of_N 4))]).
        { apply S1C14; [| clear; lia| cbn [cells_size csize]; clear - S1T47; lia].
          eapply rw_cells_transport; [| exact MU11| exact WM11| subst W11; cbn [disjoint_from cells_size csize Nat.add]; clear - PVS1; repeat split; try exact I; lia].
          eapply rw_cells_transport; [| exact MU810| exact WM810| apply DJW10; cbn [cells_size csize Nat.add]; clear - SEP ES1; unfold V_A, A_V_OFF, A_V_SIZE in *; lia].
          eapply rw_cells_transport; [| exact MU8| exact WM8| subst W8; cbn [disjoint_from cells_size csize Nat.add]; clear - PVS1; repeat split; try exact I; lia].
          eapply LF.rw_cells_presFA; [exact PR67| |].
          - intros a Ha. cbn [cells_size csize] in Ha. apply LF.aclient_stk; [clear - Ha ES1 S1T47; lia| apply NWs; clear - Ha; lia].
          - eapply rw_cells_transport; [exact C360_5| exact MU6| exact WM6|]. cbn [disjoint_from cells_size csize Nat.add].
            clear - SEPB SHS1 FRS1 SHF0. repeat split; try exact I; lia. }
        (* ==== THE TAIL from the note_msg call +0xdbc (both report branches): note_msg, the cursor clear, the skip, the
                accounting exit ==== *)
        match goal with |- ImplA.implMDA _ ((_ ;;; ?PR) _) _ ?KK _ => set (PRM := PR); set (KQ := KK) end.
        assert (TAIL : forall (dk : DS) (sk : PStateA) (mk : mem) (ck : vmc) (RNGk : EX.footprint) (FRk : bvmap 5 word) (fck : bv 32) (jk : Z)
                         (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 : word),
          frm0 fck -> MemInvAc LIBA HPA AI glob_shzA F RNGk dk sk mk ck -> AFpZone.fpk (ac_L F) RNG3 RNGk ->
          K25.mf (7 + jk) d dk -> 0 <= jk <= 1 -> dinv dk ->
          nthN slot (DSt.d_h dk) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |} ->
          nthN slot (pws ck) 0 = pv -> presFA AI F (winVA F) m14 mk ->
          EX.evtF psegs RNGk (fun ms' => ImplA.implMDA RNGk (PRM dk) sk KQ ms')
            (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
                     (wz pv) (wz (zr_rc zr)) (wz (pv + 24)) x21 (wz (pv + 32)) (wz (shadow_of (ac_fr F)))
                     (wz (Z.shiftr (pv + 24) 3 + SHB)) (wz (Z.shiftr (pv + 32) 3 + SHB)) (wz (V_A F)) (wz (V_A F + 576)) x28 x29 x30 x31)
                FRk (wz W4.AU4_MSG) fck None mk (seg_rom psegs))).
        { (* CUT1-BEGIN *)
          exact (tail4_msg F RNG d s s0 fc m AOK ES1 S1T c ROOM0 NOK NLE NSK LOS SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 slot hnv d2 RNG2 FPLE2 pv SLT b1 S1 S1L4 S18_4 NWs NWv cf FSZ FBK KL5 SH60 FR1128 ALO' LOS' SHF jb0 jb2 jb4 FRB SHF0 SEPB SHS1 FRS1 IMG0 WSBAND PV0 PV8 PVB PVFR ds' zr pend pbits PVH PVS1 PVSH32 RCR SP16 SPN RNG3 FPLE3 m14 FP3 PVLO PSL14 WVA WCU PRA14 S1M8 S1Z SHS1x SK14 BA0_14 BA2_14 BA4_14 SB0_14 SB17_14 SB19_14 SH16_14 SH18_14 PP14 PB14 C360_14).
          (* CUT1-END *) }
        apply ZA.implMDA_prefix.
        eapply W4.au4_s9 with (F := FR3) (fc := fc3) (S1 := ac_s1 F) (vA := V_A F) (pv := pv) (oc := oc)
                              (ao := oc - zlength (zr_output zr)) (sout := A2' + 16) (rcw := wz (zr_rc zr));
          first [ exact CV14 | exact SW152_14 | exact SW232_14 | exact SW168_14 | exact SW160_14 | exact S424_14 | exact SO14
                | exact SHZ32_14 | exact RS152_3 | exact RS232_3 | exact RS168_3 | exact RS160_3 | exact RP32_3 | exact RS424_3
                | exact RSCO3 | exact RSV32_3
                | (clear - OLEN' OLEN; unfold zlength in *; lia) | (clear - OCR; lia) | exact S1Z | exact PV0 | exact PVH | exact PV8 | exact SOR7 | idtac ].
        * (* no output: avail_out = oc, so the model's output is empty, and the tail *)
          intros GE.
          assert (EO : zr_output zr = []).
          { destruct (zr_output zr) as [|ob0 obs] eqn:EO; [reflexivity|]. exfalso. unfold zlength in GE. cbn [length] in GE. clear - GE; lia. }
          rewrite EO.
          eapply EX.evtF_cut.
          { eapply (TAIL d13 st3 m14 c13 RNG3 FR3 fc3 0);
              [exact FRM14| exact MC14| exact (AFpZone.fpk_refl _ _)| exact MF013| clear; lia| exact DI13| exact NTH13| exact PWS13|
               intros a _ _; split; [reflexivity| exact (fun X => X)]]. }
          intros ms' H. apply EX.evtF_done. apply HS.implMDA_bindD_cps. apply HS.implMDA_retD'. cbv beta.
          apply EX.evtF_done. cbn [snd]. exact H.
        * (* output: dsl_report(V, "  out", rc, sc_out, |out|) (        's report4A), then the tail *)
          intros LT.
          assert (ONE : exists ob0 obs, zr_output zr = ob0 :: obs).
          { destruct (zr_output zr) as [|ob0 obs] eqn:EO; [exfalso; unfold zlength in LT; cbn [length] in LT; clear - LT; lia| eauto]. }
          destruct ONE as (ob0 & obs & EO).
          replace (oc - (oc - zlength (zr_output zr))) with (zlength (zr_output zr)) by (clear; lia).
          rewrite EO in OUT14, OBY, OLEN' |- *.
          unfold W4.AU4_OUT.
          apply EX.evtF_done. cbv beta iota.
          apply HS.implMDA_bindD_cps.
          eapply IK.implMDA_mono.
          { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_tl.report4A;
              first [ exact RSITE | exact AOKs | exact FP3 | exact MC14 | exact SMF0 | exact SMF3x | exact SPN | exact SP16 | exact RCR
                    | exact SO14 | exact OUT14 | exact OBY | exact SOR7 | exact FRM14 | discriminate
                    | (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64);
                       apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_tl.mod64_mod32_4)
                    | (clear - OLEN'; unfold zlength in OLEN'; lia) | (clear - OB13; lia) | (clear; lia) ]. }
          cbv beta. intros [ur dr] sr RNGr msr (FPLEr & POr).
          unfold NS.note_postA in POr.
          destruct POr as (rw0 & rw1 & rw2 & re0 & re1 & re2 & re3 & re4 & re5 & re6 & re7 & rw3 & rw4 & rw5 & rw6 & FRr & fcr & mr & -> & FRMr
                           & EDr & MCr & PRr & MUr & WMr & KPr).
          cbn [snd] in EDr. subst dr. cbn [snd] in MCr |- *.
          set (Lr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.report_line (DslBytes.s "  out") (zr_rc zr) (ob0 :: obs)) in *.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A16_proof.report_line_lenSD (DslBytes.s "  out") (zr_rc zr) (ob0 :: obs)
                        ltac:(apply Nat.leb_le; vm_compute; reflexivity)) as LLr.
          fold Lr in LLr.
          destruct (vnote_keep4 Lr d13) as (KHr & KTr & KPRr & KOr).
          set (d14 := NS.vnote_dA true Lr d13) in *.
          match type of MCr with MemInvAc _ _ _ _ _ _ _ _ _ ?cc => set (c14 := cc) in * end.
          assert (PC13 : DSt.d_pc d13 <= DSt.d_fe d13) by exact (K25.mf_pcfe _ _ _ MF013).
          assert (MF014 : K25.mf (7 + 1) d d14).
          { eapply K25.mf_trans; [exact MF013| | clear; lia| clear; lia].
            exact (L5.mf_of_mfA _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_mf Lr d13 (proj2 LLr) PC13)). }
          rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even by (unfold W4.AU4_MSG; cbn; lia).
          apply ZA.implMDA_prefix.
          eapply (TAIL d14 sr mr c14 RNGr FRr fcr 1);
            [exact FRMr| exact MCr| exact FPLEr| exact MF014| clear; lia
            | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_dinv; [exact (proj2 LLr)| clear - OB13; lia| exact DI13]
            | rewrite KHr; exact NTH13| subst c14; exact PWS13| exact PRr].
  Qed.

  (**      cut (                     ): a tail of dparams_AU4 as one Section lemma, its statement the context and goal
      printed at the cut (cut down to what the tail and the goal name), so the core's Qed does not re-check it *)
  Lemma tail4_note :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : dstate AsanCtrl.aptr zt zobj),
    forall (s : PStateA),
    forall (s0 : bv 64),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : actx_okA F),
    forall (ES1 : eq (ac_s1 F) (ac_sp F)),
    forall (S1T : Z.le (Z.add (ac_s1 F) 536) (ABase.al_top (ac_L F))),
    forall (c : vmc),
    forall (ROOM0 : arm_room d),
    forall (NOK : Z.lt (d_n_ok d) (d_budget d)),
    forall (NLE : Z.lt (d_n_liberr d) (d_budget d)),
    forall (NSK : Z.lt (d_n_skip d) (d_budget d)),
    forall (A32 : eq (Z.modulo (ac_sp F) 32) 0),
    forall (ALO : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SPAB : Z.le (Z.add (ac_sp F) 536) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (SMF3x : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (AOKs : actx_siteA F),
    forall (AL : Z.le 140735332483072 ATOP),
    forall (AH : Z.le ATOP 140737479966720),
    forall (V : VAT psegs m (V_A F) c),
    forall (S1T47 : Z.le (Z.add (ac_s1 F) 536) (Z.pow 2 47)),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (C1 : rw_cells psegs m1 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (PR01 : presFA AI F (fun a : Z => or (winVA F a) (and (not (eq (Z.add (ac_s1 F) 360) 0)) (and (Z.le (Z.add (ac_s1 F) 360) a) (Z.lt a (Z.add (Z.add (ac_s1 F) 360) 8))))) m m1),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ds : deflate_state),
    forall (d2 : dstate AsanCtrl.aptr zt zobj),
    forall (st2 : PStateA),
    forall (RNG2 : ExecF.footprint),
    forall (FPLE2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (FR2 : bvmap 5 (bv 64)),
    forall (pv : Z),
    forall (SLT : N.lt slot 16),
    forall (FP2 : fpA F RNG2),
    forall (b0 b1 : Z),
    forall (S1 : eq (fst (A_hsiteS.u8DA (L5.u5_dsA d2 1))) b1),
    forall (SEP : Z.le (Z.add (Z.add (ac_fr F) 480) 648) (ac_s1 F)),
    forall (S1L4 : Z.le 0 (ac_s1 F)),
    forall (S18_4 : eq (Z.modulo (ac_s1 F) 8) 0),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (NWs : forall (a : Z) (_ : and (Z.le (ac_s1 F) a) (Z.lt a (Z.add (ac_s1 F) 536))), not (winVA F a)),
    forall (NWv : forall (a : Z) (_ : and (Z.le (Z.add (ac_fr F) 32) a) (Z.lt a (Z.add (ac_fr F) 480))), not (winVA F a)),
    forall (PR15 : presFA AI F (WD.hnWinA F (Z.add (ac_s1 F) 504)) m1 m5),
    forall (C360_5 : rw_cells psegs m5 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (LA5 LBL5 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (HP5 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA5 LBL5))) (ac_fk F)) m5),
    forall (cf : Z),
    forall (FSZ : Z.le 1128 (BA.AF.fk_fsize cf)),
    forall (FBK : or (and (Z.le 6533120 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) 2147446784)) (and (Z.le 17594333495296 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) ATOP))),
    forall (KL5 : Z.lt 2147446784 (Z.add (shadow_of (ac_fr F)) 4)),
    forall (SH60 : Z.le (Z.add (shadow_of (ac_fr F)) 60) 17594333495296),
    forall (FR1128 : Z.le (Z.add (ac_fr F) 1128) ATOP),
    forall (ALO' : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS' : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SHF : eq (shadow_of (ac_fr F)) (Z.add (Z.div (ac_fr F) 8) SHB)),
    forall (jb0 jb2 jb4 : list (bv 8)),
    forall (BA0 : rw_cells psegs m5 (Z.add (ac_fr F) 32) (cons (CB 96 jb0) nil)),
    forall (BA2 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 100) (cons (CB 12 jb2) nil)),
    forall (BA4 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 116) (cons (CB 332 jb4) nil)),
    forall (SB0 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 4) (firstn 12 ASpFrame.fkband_cells)),
    forall (SB17 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 17) (firstn 1 (skipn 13 ASpFrame.fkband_cells))),
    forall (SB19 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 19) (skipn 15 ASpFrame.fkband_cells)),
    forall (FRB : and (Z.le 0 (ac_fr F)) (Z.le (Z.add (ac_fr F) 2048) ATOP)),
    forall (SHF0 : Z.le 0 (shadow_of (ac_fr F))),
    forall (SEPB : or (Z.le (Z.add (shadow_of (ac_fr F)) 60) (Z.add (ac_fr F) 32)) (Z.le (Z.add (ac_fr F) 480) (Z.add (shadow_of (ac_fr F)) 4))),
    forall (SHS1 : Z.le (Z.add (shadow_of (ac_fr F)) 24) (ac_s1 F)),
    forall (IFR : Z.le 6533120 (ac_fr F)),
    forall (IS1 : Z.le 6533120 (ac_s1 F)),
    forall (FRS1 : Z.le (Z.add (ac_fr F) 480) (ac_s1 F)),
    forall (IMG0 : Z.le 0 6533120),
    forall (W3BAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil))))),
    forall (WSBAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) nil))),
    forall (PV0 : Z.lt 0 pv),
    forall (PV8 : eq (Z.modulo pv 8) 0),
    forall (PVB : or (and (Z.le 6533120 pv) (Z.le (Z.add pv 112) 2147446784)) (and (Z.le (Z.add 17594333495296 16) pv) (Z.le (Z.add pv 112) ATOP))),
    forall (PVFR : or (Z.le (Z.add pv 112) (ac_fr F)) (Z.le (Z.add (ac_fr F) 1128) pv)),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (MU6 : munch (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil)))) m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (d6 : DSt.dstate AsanCtrl.aptr zt zobj),
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (c7 : vmc),
    forall (c0 c1 : Z),
    let oc : Z := Z.modulo (Z.add c0 (Z.mul 256 c1)) 16385 in
    forall (pend pbits : Z),
    forall (m7 : forall _ : bv 64, option (bv 8)),
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    forall (LA7 LBL7 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (errv7 : bv 64),
    forall (MO7 : MA.MemInvAo (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNG2 d6 st2 m7 c7 LA7 LBL7 errv7),
    forall (HP7 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA7 LBL7))) (ac_fk F)) m7),
    forall (NTH6 : eq (nthN slot (DSt.d_h d6) h_empty) (def_e_set4 z ds hnv)),
    forall (SK7 : A2P.scrkA F m7),
    forall (sj0 : list (bv 8)),
    forall (w152 w232 : bv 64),
    forall (SWJ0 : rw_cells psegs m7 (Z.add (ac_s1 F) 112) (cons (CB 40 sj0) nil)),
    forall (SW152 : rw_cells psegs m7 (Z.add (ac_s1 F) 152) (cons (C8 w152) nil)),
    forall (SW232 : rw_cells psegs m7 (Z.add (ac_s1 F) 232) (cons (C8 w232) nil)),
    forall (p2' : AsanCtrl.aptr),
    forall (A2' : Z),
    forall (IN2L' : In (pair (pair p2' A2') 16400) (app (ac_lb F) (app LA7 LBL7))),
    forall (ZB1 : or (and (Z.le 6533120 A2') (Z.le (Z.add A2' 16400) 2147446784)) (and (Z.le 17594333495296 A2') (Z.le (Z.add A2' 16400) ATOP))),
    forall (SOR7 : and (Z.le 0 (Z.add A2' 16)) (Z.lt (Z.add A2' 16) (Z.pow 2 64))),
    forall (PVH : Z.le (Z.add pv 112) (Z.pow 2 47)),
    forall (PVS1 : Z.le (Z.add pv 112) (ac_s1 F)),
    forall (PVSH32 : or (Z.le (Z.add (Z.add (Z.shiftr (Z.add pv 32) 3) SHB) 1) (Z.add pv 24)) (Z.le (Z.add pv 40) (Z.add (Z.shiftr (Z.add pv 32) 3) SHB))),
    forall (m8 : forall _ : bv 64, option (bv 8)),
    let W8 : list (prod Z Z) := cons (pair pv (Z.add pv 8)) (cons (pair (Z.add pv 8) (Z.add pv 12)) (cons (pair (Z.add (ac_s1 F) 160) (Z.add (ac_s1 F) 168)) (cons (pair (Z.add (ac_s1 F) 168) (Z.add (ac_s1 F) 176)) (cons (pair (Z.add pv 24) (Z.add pv 32)) nil)))) in
    forall (MU8 : munch W8 m7 m8),
    forall (WM8 : wmono psegs m7 m8),
    forall (SW160_8 : rw_cells psegs m8 (Z.add (ac_s1 F) 160) (cons (C8 (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 24) 3) SHB))) nil)),
    forall (SW168_8 : rw_cells psegs m8 (Z.add (ac_s1 F) 168) (cons (C8 (Z_to_bv 64 (Z.add pv 24))) nil)),
    forall (PR78 : presFA AI F (fun a : Z => or (winVA F a) (ex (fun iv : prod Z Z => and (In iv W8) (and (Z.le (ac_sp F) (fst iv)) (and (Z.le (fst iv) a) (Z.lt a (snd iv))))))) m7 m8),
    let W10 : list (prod Z Z) := cons (pair (Z.add (V_A F) 16) (Z.add (V_A F) 24)) (cons (pair (Z.sub (ac_sp F) 16) (ac_sp F)) nil) in
    forall (m10 : forall _ : bv 64, option (bv 8)),
    let c10 : vmc := L5.u5_vsA c7 2 in
    forall (LA8 LBL8 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (HP8 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA8 LBL8))) (ac_fk F)) m8),
    forall (OCR : and (Z.le 0 oc) (Z.le oc 16384)),
    forall (MU810 : munch W10 m8 m10),
    forall (WM810 : wmono psegs m8 m10),
    forall (HW10 : Forall (ArmTopKitA.VSw F) W10),
    forall (DJW10 : forall (A n : Z) (_ : or (Z.le (Z.add A n) (V_A F)) (Z.le (Z.add (V_A F) A_V_SIZE) A)) (_ : or (Z.le (Z.add A n) (Z.sub (ac_sp F) 16)) (Z.le (ac_sp F) A)), disjoint_from W10 A n),
    forall (m11 : forall _ : bv 64, option (bv 8)),
    let W11 : list (prod Z Z) := cons (pair (Z.add (ac_s1 F) 232) (Z.add (ac_s1 F) 240)) (cons (pair (Z.add (ac_s1 F) 152) (Z.add (ac_s1 F) 160)) (cons (pair (Z.add pv 32) (Z.add pv 36)) nil)) in
    forall (MU11 : munch W11 m10 m11),
    forall (WM11 : wmono psegs m10 m11),
    forall (SW232_11 : rw_cells psegs m11 (Z.add (ac_s1 F) 232) (cons (C8 (Z_to_bv 64 (Z.add pv 32))) nil)),
    forall (SW152_11 : rw_cells psegs m11 (Z.add (ac_s1 F) 152) (cons (C8 (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 32) 3) SHB))) nil)),
    forall (PWS10 : eq (nthN slot (pws c10) 0) pv),
    forall (PR1011 : presFA AI F (fun a : Z => or (winVA F a) (ex (fun iv : prod Z Z => and (In iv W11) (and (Z.le (ac_sp F) (fst iv)) (and (Z.le (fst iv) a) (Z.lt a (snd iv))))))) m10 m11),
    forall (LVR : and (Z.le (-1) (Z.sub (Z.modulo b0 11) 1)) (Z.le (Z.sub (Z.modulo b0 11) 1) 9)),
    forall (STR : and (Z.le 0 (Z.modulo b1 5)) (Z.le (Z.modulo b1 5) 4)),
    forall (m12 : forall _ : bv 64, option (bv 8)),
    forall (RCR : and (Z.le (Z.opp (Z.pow 2 31)) (zr_rc zr)) (Z.lt (zr_rc zr) (Z.pow 2 31))),
    forall (d12 : DSt.dstate AsanCtrl.aptr zt zobj),
    forall (DI12 : dinv d12),
    forall (CUR12 : AU_A04_dp.DP.zs_curwA m12 pv (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 (Z.add (Z.add A2' 16) (zlength (zr_output zr)))) (Z_to_bv 64 (Z.sub oc (zlength (zr_output zr))))),
    forall (OLEN : Z.le (zlength (zr_output zr)) oc),
    forall (OBY : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (zr_output zr)),
    forall (OUT12 : bytes_at psegs m12 (Z.add A2' 16) (to_bytes (zr_output zr))),
    forall (SO12 : rw_cells psegs m12 AddrAU.d_sc_out (cons (C8 (Z_to_bv 64 (Z.add A2' 16))) nil)),
    forall (PR1112 : presFA AI F (winVA F) m11 m12),
    forall (NTH12 : eq (nthN slot (DSt.d_h d12) h_empty) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}),
    forall (PSL12 : pslotsA F m12),
    forall (BANDC : forall (A : Z) (cs : list cell) (_ : or (and (Z.le (Z.add (ac_fr F) 32) A) (Z.le (Z.add A (Z.of_nat (cells_size cs))) (Z.add (ac_fr F) 480))) (and (Z.le (Z.add (shadow_of (ac_fr F)) 4) A) (Z.le (Z.add A (Z.of_nat (cells_size cs))) (Z.add (shadow_of (ac_fr F)) 60)))) (_ : rw_cells psegs m6 A cs), rw_cells psegs m12 A cs),
    forall (SH16_12 : rw_cells psegs m12 (Z.add (shadow_of (ac_fr F)) 16) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (SH18_12 : rw_cells psegs m12 (Z.add (shadow_of (ac_fr F)) 18) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (v0 v1 v2 k7 v3 v4 v5 v6 : bv 64),
    forall (fc13 : bv 32),
    forall (m13 : forall _ : bv 64, option (bv 8)),
    forall (FRM13 : frm0 fc13),
    forall (PENDR : and (Z.le 0 pend) (Z.lt pend (Z.pow 2 32))),
    forall (BITSR : and (Z.le (Z.opp (Z.pow 2 31)) pbits) (Z.lt pbits (Z.pow 2 31))),
    forall (MC13 : MemInvAc (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNG2 d12 st2 m13 c10),
    forall (PP13 : rw_cells psegs m13 (Z.add (ac_fr F) 128) (cons (C4 (Z_to_bv 64 pend)) nil)),
    forall (PB13 : rw_cells psegs m13 (Z.add (ac_fr F) 144) (cons (C4 (Z_to_bv 64 pbits)) nil)),
    forall (PR1213 : presFA AI F (fun a : Z => or (and (Z.le (Z.add (ac_fr F) 128) a) (Z.lt a (Z.add (Z.add (ac_fr F) 128) 4))) (and (Z.le (Z.add (ac_fr F) 144) a) (Z.lt a (Z.add (Z.add (ac_fr F) 144) 4)))) m12 m13),
    forall (MU13 : munch (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) (cons (pair (ac_lo F) (ac_sp F)) nil))) m12 m13),
    forall (WM13 : wmono psegs m12 m13),
    forall (MF012 : K25.mf 6 d d12),
    forall (OB12 : Z.lt (Z.add (DSt.d_out_bytes d12) (Z.mul 239 3)) (Z.pow 2 63)),
    ExecF.evtF psegs RNG2 (fun ms' : machine_state => ImplA.implMDA RNG2 (bindD (znote psa_so set_so_psa (app (DslBytes.s "def_params lvl=") (app (sdecZ (Z.sub (Z.modulo b0 11) 1)) (app (DslBytes.s " st=") (app (sdecZ (Z.modulo b1 5)) (app (DslBytes.s " rc=") (app (sdecZ (zr_rc zr)) (app (DslBytes.s " pend=") (app (udecZ pend) (app (DslBytes.s " bits=") (app (sdecZ pbits) nl))))))))))) (fun _ : unit => bindD match zr_output zr with | nil => ret tt | cons z0 l => zreport psa_so set_so_psa (DslBytes.s "  out") (zr_rc zr) (cons z0 l) end (fun _ : unit => bindD (ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr)) (fun _ : unit => ret (ZArmsD.rc_okZ (zr_rc zr))))) d12) st2 (fun (r : prod Z (dstate AsanCtrl.aptr zt zobj)) (s' : PStateA) (RNG' : ExecF.footprint) (ms'0 : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 4) (fst r) (snd r)) s' (fun (r0 : prod unit (dstate AsanCtrl.aptr zt zobj)) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'1 : machine_state) => and (AFpZone.fpk (ac_L F) RNG RNG'0) (arm_postA (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F 4 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) s0 r0 s'0 RNG'0 ms'1)) ms'0) ms') (MS (mkR (Z_to_bv 64 W4.AU4_RET_NOTE) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) v0 v1 v2 s0 (Z_to_bv 64 (ac_s1 F)) (Z_to_bv 64 (V_A F)) (Z_to_bv 64 W4.AU4_FMT) (Z_to_bv 64 (Z.sub (Z.modulo b0 11) 1)) (Z_to_bv 64 (Z.modulo b1 5)) (Z_to_bv 64 (zr_rc zr)) (sx32 (Z_to_bv 64 pend)) (sx32 (Z_to_bv 64 pbits)) k7 (Z_to_bv 64 pv) (Z_to_bv 64 (zr_rc zr)) (Z_to_bv 64 (Z.add (ac_fr F) 128)) (Z_to_bv 64 (Z.modulo (Z.add c0 (Z.mul 256 c1)) 16385)) (Z_to_bv 64 (Z.sub (Z.modulo b0 11) 1)) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 (Z.modulo b1 5)) (Z_to_bv 64 (Z.add (ac_fr F) 144)) (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (Z.add (V_A F) 576)) v3 v4 v5 v6) FR2 (Z_to_bv 64 AddrAU.f_dsl_note) fc13 None m13 (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 fc m AOK ES1 S1T c ROOM0 NOK NLE NSK A32 ALO LOS SPAB AB47 SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv z ds d2 st2 RNG2 FPLE2 FR2 pv SLT FP2 b0 b1 S1 SEP S1L4 S18_4 m5 NWs NWv PR15 C360_5 LA5 LBL5 HP5 cf FSZ FBK KL5 SH60 FR1128 ALO' LOS' SHF jb0 jb2 jb4 BA0 BA2 BA4 SB0 SB17 SB19 FRB SHF0 SEPB SHS1 IFR IS1 FRS1 IMG0 W3BAND WSBAND PV0 PV8 PVB PVFR m6 MU6 WM6 d6 ds' zr c7 c0 c1 oc pend pbits m7 PR67 LA7 LBL7 errv7 MO7 HP7 NTH6 SK7 sj0 w152 w232 SWJ0 SW152 SW232 p2' A2' IN2L' ZB1 SOR7 PVH PVS1 PVSH32 m8 W8 MU8 WM8 SW160_8 SW168_8 PR78 W10 m10 c10 LA8 LBL8 HP8 OCR MU810 WM810 HW10 DJW10 m11 W11 MU11 WM11 SW232_11 SW152_11 PWS10 PR1011 LVR STR m12 RCR d12 DI12 CUR12 OLEN OBY OUT12 SO12 PR1112 NTH12 PSL12 BANDC SH16_12 SH18_12 v0 v1 v2 k7 v3 v4 v5 v6 fc13 m13 FRM13 PENDR BITSR MC13 PP13 PB13 PR1213 MU13 WM13 MF012 OB12.
        assert (SP16 : ac_sp F mod 16 = 0) by (clear - A32; Z.div_mod_to_equations; lia).
        assert (SPR : 0 <= ac_sp F <= 2^64) by (clear - ALO LOS SPAB AB47 AL; lia).
        assert (SPN : ac_sp F - ARM_STACK_A + NS.NOTE_STACK_A <= ac_sp F) by (unfold ARM_STACK_A, NS.NOTE_STACK_A; clear; lia).
        (* ==== target_run+0xd78: dsl_note(V, fmt, level, strategy, rc, pend, bits) (        's note4A) ==== *)
        unfold W4.AU4_FMT.
        apply EX.evtF_done. cbv beta.
        apply HS.implMDA_bindD_cps.
        eapply IK.implMDA_mono.
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_tl.note4A;
            first [ exact NSITE | exact AOKs | exact FP2 | exact MC13 | exact SMF0 | exact SMF3x | exact FRM13
                  | exact RCR | exact PENDR | exact BITSR | exact SPN | exact SPR | exact SP16 | (clear; lia)
                  | (clear - LVR; lia) | (clear - STR; lia) | (clear - OB12; lia) ]. }
        cbv beta. intros [ut13 dn13] st3 RNG3 ms3 (FPLE3 & PO3).
        unfold NS.note_postA in PO3.
        destruct PO3 as (nw0 & nw1 & nw2 & ne0 & ne1 & ne2 & ne3 & ne4 & ne5 & ne6 & ne7 & nw3 & nw4 & nw5 & nw6 & FR3 & fc3 & m14 & -> & FRM14
                         & ED13 & MC14 & PR1314 & MU14 & WM14 & KP14).
        cbn [snd] in ED13. subst dn13.
        cbn [snd] in MC14 |- *.
        (* ---- the model after the note: d13 = the note's step of d12 (slots kept, one line more) ---- *)
        set (L1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_tl.ParamsLine4.params_line (b0 mod 11 - 1) (b1 mod 5) (zr_rc zr) pend pbits) in *.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_tl.ParamsLine4.params_line_len (b0 mod 11 - 1) (b1 mod 5) (zr_rc zr) pend pbits)
          as LL1. fold L1 in LL1.
        destruct (vnote_keep4 L1 d12) as (KH13 & KT13 & KP13 & KO13).
        set (d13 := NS.vnote_dA true L1 d12) in *.
        match type of MC14 with MemInvAc _ _ _ _ _ _ _ _ _ ?cc => set (c13 := cc) in * end.
        assert (NTH13 : nthN slot (DSt.d_h d13) h_empty
                        = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}) by (rewrite KH13; exact NTH12).
        assert (PWS13 : nthN slot (pws c13) 0 = pv) by (subst c13; exact PWS10).
        assert (OB13 : DSt.d_out_bytes d13 + 239 * 2 < 2^63) by (rewrite KO13; clear - OB12 LL1; lia).
        assert (DI13 : dinv d13)
          by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_dinv; [clear - LL1; lia| clear - OB12; lia| exact DI12]).
        assert (PC12 : DSt.d_pc d12 <= DSt.d_fe d12) by exact (K25.mf_pcfe _ _ _ MF012).
        assert (MF013 : K25.mf (6 + 1) d d13).
        { eapply K25.mf_trans; [exact MF012| | clear; lia| clear; lia].
          exact (L5.mf_of_mfA _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_mf L1 d12 ltac:(clear - LL1; lia) PC12)). }
        (* ---- the frame at m14: the invariant opened, the footprint, the stream's shadow ---- *)
        destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG3 d13 st3 m14 c13) MC14) as (LA14 & LBL14 & errv14 & MO14).
        pose proof MO14 as (_ & _ & _ & _ & _ & HP14 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI14 & _).
        pose proof (AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG2 RNG3 RNG3 d13 st3 m14 c13 AOKs MC14 FPLE3 FP2) as FP3.
        pose proof FP3 as (FSTK3 & FSTKS3 & FIMG3 & FIMGS3 & FFK3 & FV3 & FVS3 & FFR3 & FFRS3).
        destruct (strm4 F RNG3 d13 st3 m14 c13 LA14 LBL14 errv14 slot (zr_strm zr) ds' (Z.lor hnv DEF_USED) AOKs MO14 SLT NTH13)
          as (_ & _ & _ & _ & SHS14 & RPV3 & RPVS3 & _ & _).
        rewrite PWS13 in SHS14, RPV3, RPVS3.
        (* ---- the cells the walk reads, carried from m8 / m11 / m12 through deflatePending (munch) and the note (munch,
                HEAPFK for the heap) ---- *)
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateParams_siteO_r2.zs_curwA in CUR12. rewrite ?Z.add_0_r in CUR12.
        destruct CUR12 as (CN12 & CA12 & CO12 & CV12).
        set (W13 := [(ac_fr F + 128, ac_fr F + 128 + 4); (ac_fr F + 144, ac_fr F + 144 + 4); (ac_lo F, ac_sp F)]) in MU13.
        assert (DJ13 : forall A n, (A + n <= ac_lo F \/ ac_sp F <= A) -> (A + n <= ac_fr F + 128 \/ ac_fr F + 148 <= A) -> disjoint_from W13 A n).
        { intros A n H1 H2. subst W13. cbn [disjoint_from]. clear - H1 H2. repeat split; try exact I; lia. }
        assert (PVLO : pv + 112 <= ac_lo F) by (clear - PVB ALO' AL; lia).
        assert (NWS : forall A n, pv <= A -> A + n <= pv + 112 -> 0 <= n -> disjoint_from (NS.noteWA F (ac_sp F)) A n).
        { intros A n H1 H2 H3.
          assert (E7 : nthN slot (pws c7) 0 = pv) by (rewrite <- PWS10; subst c10; rewrite L5.u5_pwsA; reflexivity).
          eapply (strm_note4 F RNG2 d6 st2 m7 c7 LA7 LBL7 errv7 slot z ds (Z.lor hnv DEF_USED) (ac_sp F) A n AOKs (Z.le_refl _) MO7 SLT NTH6);
            rewrite ?E7; clear - H1 H2 H3; lia. }
        assert (CV14 : rw_cells psegs m14 (pv + 32) [C4 (wz (oc - zlength (zr_output zr)))]).
        { eapply rw_cells_transport; [| exact MU14| exact WM14| apply NWS; cbn [cells_size csize Nat.add]; clear; lia].
          eapply rw_cells_transport; [exact CV12| exact MU13| exact WM13| apply DJ13; cbn [cells_size csize Nat.add]; clear - PVLO PVFR; lia]. }
        assert (S1C14 : forall A cs, rw_cells psegs m11 A cs -> ac_s1 F <= A -> A + Z.of_nat (cells_size cs) <= ac_s1 F + 536 ->
                          rw_cells psegs m14 A cs).
        { intros A cs R H1 H2.
          eapply rw_cells_transport; [| exact MU14| exact WM14|
            apply stk_note4; [exact AOKs| clear; lia| clear; lia| clear - H1 ES1; lia| clear - H2 S1T47; lia]].
          eapply rw_cells_transport; [| exact MU13| exact WM13| apply DJ13; clear - H1 ES1 FRS1; lia].
          eapply LF.rw_cells_presFA; [exact PR1112| |exact R]. intros a Ha.
          apply LF.aclient_stk; [clear - Ha H1 H2 ES1 S1T47; lia| apply NWs; clear - Ha H1 H2; lia]. }
        assert (W811 : forall A cs, rw_cells psegs m8 A cs -> ac_s1 F + 160 <= A -> A + Z.of_nat (cells_size cs) <= ac_s1 F + 232 ->
                         rw_cells psegs m11 A cs).
        { intros A cs R H1 H2.
          eapply rw_cells_transport; [| exact MU11| exact WM11| subst W11; cbn [disjoint_from]; clear - H1 H2 PVS1; repeat split; try exact I; lia].
          eapply rw_cells_transport; [exact R| exact MU810| exact WM810| apply DJW10; clear - H1 H2 SEP ES1; unfold V_A, A_V_OFF, A_V_SIZE in *; lia]. }
        pose proof (S1C14 _ _ SW152_11 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia)) as SW152_14.
        pose proof (S1C14 _ _ SW232_11 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia)) as SW232_14.
        pose proof (S1C14 _ _ (W811 _ _ SW160_8 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia))
                      ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia)) as SW160_14.
        pose proof (S1C14 _ _ (W811 _ _ SW168_8 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia))
                      ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia)) as SW168_14.
        assert (PSL14 : pslotsA F m14).
        { eapply (LF.pslotsA_presFA AI F (winVA F) m13 m14 ES1 S1T47 NWs PR1314).
          eapply (pslotsA_munch4 F m12 m13 W13 PSL12 MU13 WM13); subst W13; cbn [disjoint_from]; clear - ES1 FRS1; repeat split; try exact I; lia. }
        destruct (slot392_424_4 F m14 PSL14) as (S392_14 & S424_14).
        assert (IDS13 : AddrAU.d_sc_out + 8 <= ac_fr F + 128).
        { assert (IDS' : AddrAU.d_sc_out + 8 <= AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate). clear - IDS' IFR; lia. }
        assert (SO14 : rw_cells psegs m14 AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A2' + 16))]).
        { eapply rw_cells_transport; [| exact MU14| exact WM14| exact (sco_note4 F (ac_sp F) AOKs (Z.le_refl _))].
          eapply rw_cells_transport; [exact SO12| exact MU13| exact WM13| apply DJ13; cbn [cells_size csize Nat.add];
            clear - IDS13 FR1128 ALO' AL; lia]. }
        assert (OLEN' : 0 <= zlength (zr_output zr) <= 16384) by (clear - OLEN OCR; unfold zlength in *; lia).
        assert (A2FR : A2' + 16400 <= ac_fr F \/ ac_fr F + 1128 <= A2').
        { pose proof AOKs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (cf' & INF' & VSZ') & _).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP7
                        (MA.In_LBa_l _ _ _ _ IN2L') (MA.In_LBa_fk _ _ _ _ INF') ltac:(discriminate)) as DJ.
          cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
          unfold A_V_OFF, A_V_SIZE in VSZ'. clear - DJ VSZ'. lia. }
        assert (OUT14 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m14 (A2' + 16) (to_bytes (zr_output zr))).
        { eapply bytes_at_transport; [| exact MU14|].
          - eapply bytes_at_transport; [exact OUT12| exact MU13|]. apply DJ13; unfold to_bytes; rewrite length_map;
              clear - ZB1 A2FR OLEN' ALO' AL; unfold zlength in OLEN'; lia.
          - unfold to_bytes; rewrite length_map.
            eapply (blk_note4 F RNG2 d6 st2 m7 c7 LA7 LBL7 errv7 (ac_sp F) (p2', A2', 16400) (A2' + 16) _ AOKs (Z.le_refl _) MO7 IN2L');
              unfold ab3_addr, ab3_size; cbn [fst snd]; clear - OLEN'; unfold zlength in OLEN'; lia. }
        pose proof (shz0_at4 m14 pv 4 PV8 ltac:(clear - PV0; lia) ltac:(clear; lia) SHS14) as SHZ32_14.
        replace (pv + 8 * Z.of_nat 4) with (pv + 32) in SHZ32_14 by (clear; lia).
        assert (RS152_3 : EX.rng RNG3 (ac_s1 F + 152) 8) by (eapply EX.rng_sub; [exact FSTK3| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        assert (RS232_3 : EX.rng RNG3 (ac_s1 F + 232) 8) by (eapply EX.rng_sub; [exact FSTK3| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        assert (RS160_3 : EX.rng RNG3 (ac_s1 F + 160) 8) by (eapply EX.rng_sub; [exact FSTK3| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        assert (RS168_3 : EX.rng RNG3 (ac_s1 F + 168) 8) by (eapply EX.rng_sub; [exact FSTK3| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        assert (RS424_3 : EX.rng RNG3 (ac_s1 F + 424) 8) by (eapply EX.rng_sub; [exact FSTK3| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        assert (RS368_3 : EX.rng RNG3 (ac_s1 F + 368) 8) by (eapply EX.rng_sub; [exact FSTK3| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        assert (RP24_3 : EX.rng RNG3 (pv + 24) 8) by (eapply EX.rng_sub; [exact RPV3| clear; lia| clear; lia]).
        assert (RP32_3 : EX.rng RNG3 (pv + 32) 4) by (eapply EX.rng_sub; [exact RPV3| clear; lia| clear; lia]).
        assert (RSCO3 : EX.rng RNG3 AddrAU.d_sc_out 8)
          by (eapply EX.rng_sub; [exact FIMG3| unfold Z.le; vm_compute; discriminate| unfold Z.le; vm_compute; discriminate]).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in RPVS3.
        assert (RSV24_3 : EX.rng RNG3 (Z.shiftr (pv + 24) 3 + SHB) 1)
          by (eapply EX.rng_sub; [exact RPVS3| |]; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
              clear - PV0 PV8; Z.div_mod_to_equations; lia).
        assert (RSV32_3 : EX.rng RNG3 (Z.shiftr (pv + 32) 3 + SHB) 1)
          by (eapply EX.rng_sub; [exact RPVS3| |]; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
              clear - PV0 PV8; Z.div_mod_to_equations; lia).
        (* ==== target_run+0xd78: avail_out's shadow check ; avail_out < oc -> dsl_report(V, "  out", rc, sc_out, oc - avail_out)
                | the note_msg call +0xdbc ==== *)
        (* CUT2-BEGIN *)
        exact (tail4_m14 F RNG d s s0 fc m AOK ES1 S1T c ROOM0 NOK NLE NSK A32 LOS SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv d2 st2 RNG2 FPLE2 pv SLT b0 b1 S1 SEP S1L4 S18_4 m5 NWs NWv PR15 C360_5 LA5 LBL5 HP5 cf FSZ FBK KL5 SH60 FR1128 ALO' LOS' SHF jb0 jb2 jb4 BA0 BA2 BA4 SB0 SB17 SB19 FRB SHF0 SEPB SHS1 IS1 FRS1 IMG0 W3BAND WSBAND PV0 PV8 PVB PVFR m6 MU6 WM6 ds' zr c0 c1 pend pbits m7 PR67 SK7 sj0 w152 w232 SWJ0 SW152 SW232 A2' SOR7 PVH PVS1 PVSH32 m8 MU8 WM8 SW160_8 SW168_8 PR78 m10 LA8 LBL8 HP8 OCR MU810 WM810 HW10 DJW10 m11 MU11 WM11 SW232_11 SW152_11 PR1011 m12 RCR OLEN OBY PR1112 BANDC SH16_12 SH18_12 m13 PP13 PB13 PR1213 MU13 WM13 SP16 SPN st3 RNG3 FPLE3 nw0 nw1 nw2 ne0 ne1 ne2 ne3 ne4 ne5 ne6 ne7 nw3 nw4 nw5 nw6 FR3 fc3 m14 FRM14 d13 c13 MC14 PR1314 NTH13 PWS13 OB13 DI13 MF013 FP3 PVLO CV14 S1C14 W811 SW152_14 SW232_14 SW160_14 SW168_14 PSL14 S424_14 SO14 OLEN' OUT14 SHZ32_14 RS152_3 RS232_3 RS160_3 RS168_3 RS424_3 RP32_3 RSCO3 RSV32_3).
  Qed.

  (* CUT-INSERT-PEND *)
  (**      cut (                     ): a tail of dparams_AU4 as one Section lemma, its statement the context and goal
      printed at the cut (cut down to what the tail and the goal name), so the core's Qed does not re-check it *)
  Lemma tail4_pend :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : dstate AsanCtrl.aptr zt zobj),
    forall (s : PStateA),
    forall (s0 s3 : bv 64),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : actx_okA F),
    forall (ES1 : eq (ac_s1 F) (ac_sp F)),
    forall (S1T : Z.le (Z.add (ac_s1 F) 536) (ABase.al_top (ac_L F))),
    forall (c : vmc),
    forall (ROOM0 : arm_room d),
    forall (NOK : Z.lt (d_n_ok d) (d_budget d)),
    forall (NLE : Z.lt (d_n_liberr d) (d_budget d)),
    forall (NSK : Z.lt (d_n_skip d) (d_budget d)),
    forall (A32 : eq (Z.modulo (ac_sp F) 32) 0),
    forall (ALO : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SPAB : Z.le (Z.add (ac_sp F) 536) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (SMF3x : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (AOKs : actx_siteA F),
    forall (AL : Z.le 140735332483072 ATOP),
    forall (AH : Z.le ATOP 140737479966720),
    forall (V : VAT psegs m (V_A F) c),
    forall (S1T47 : Z.le (Z.add (ac_s1 F) 536) (Z.pow 2 47)),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (C1 : rw_cells psegs m1 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (PR01 : presFA AI F (fun a : Z => or (winVA F a) (and (not (eq (Z.add (ac_s1 F) 360) 0)) (and (Z.le (Z.add (ac_s1 F) 360) a) (Z.lt a (Z.add (Z.add (ac_s1 F) 360) 8))))) m m1),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ds : deflate_state),
    forall (d2 : dstate AsanCtrl.aptr zt zobj),
    forall (st2 : PStateA),
    forall (RNG2 : ExecF.footprint),
    forall (FPLE2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (FR2 : bvmap 5 (bv 64)),
    forall (pv : Z),
    forall (SLT : N.lt slot 16),
    forall (FP2 : fpA F RNG2),
    forall (b0 : Z),
    forall (b1 : Z),
    forall (S1 : eq (fst (A_hsiteS.u8DA (L5.u5_dsA d2 1))) b1),
    forall (SEP : Z.le (Z.add (Z.add (ac_fr F) 480) 648) (ac_s1 F)),
    forall (S1L4 : Z.le 0 (ac_s1 F)),
    forall (S18_4 : eq (Z.modulo (ac_s1 F) 8) 0),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (NWs : forall (a : Z) (_ : and (Z.le (ac_s1 F) a) (Z.lt a (Z.add (ac_s1 F) 536))), not (winVA F a)),
    forall (NWv : forall (a : Z) (_ : and (Z.le (Z.add (ac_fr F) 32) a) (Z.lt a (Z.add (ac_fr F) 480))), not (winVA F a)),
    forall (PR15 : presFA AI F (WD.hnWinA F (Z.add (ac_s1 F) 504)) m1 m5),
    forall (C360_5 : rw_cells psegs m5 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (MF05 : K25.mf (Z.add 6 0) d (L5.u5_dsA d2 2)),
    forall (LA5 LBL5 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (HP5 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA5 LBL5))) (ac_fk F)) m5),
    forall (cf : Z),
    forall (FSZ : Z.le 1128 (BA.AF.fk_fsize cf)),
    forall (FBK : or (and (Z.le 6533120 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) 2147446784)) (and (Z.le 17594333495296 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) ATOP))),
    forall (F8 : eq (ac_fr F) (Z.mul 8 (Z.div (ac_fr F) 8))),
    forall (KL5 : Z.lt 2147446784 (Z.add (shadow_of (ac_fr F)) 4)),
    forall (SH60 : Z.le (Z.add (shadow_of (ac_fr F)) 60) 17594333495296),
    forall (FR1128 : Z.le (Z.add (ac_fr F) 1128) ATOP),
    forall (ALO' : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS' : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SHF : eq (shadow_of (ac_fr F)) (Z.add (Z.div (ac_fr F) 8) SHB)),
    forall (jb0 jb2 jb4 : list (bv 8)),
    forall (BA0 : rw_cells psegs m5 (Z.add (ac_fr F) 32) (cons (CB 96 jb0) nil)),
    forall (BA2 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 100) (cons (CB 12 jb2) nil)),
    forall (BA4 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 116) (cons (CB 332 jb4) nil)),
    forall (SB0 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 4) (firstn 12 ASpFrame.fkband_cells)),
    forall (SB17 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 17) (firstn 1 (skipn 13 ASpFrame.fkband_cells))),
    forall (SB19 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 19) (skipn 15 ASpFrame.fkband_cells)),
    forall (FRB : and (Z.le 0 (ac_fr F)) (Z.le (Z.add (ac_fr F) 2048) ATOP)),
    forall (SHF0 : Z.le 0 (shadow_of (ac_fr F))),
    forall (SEPB : or (Z.le (Z.add (shadow_of (ac_fr F)) 60) (Z.add (ac_fr F) 32)) (Z.le (Z.add (ac_fr F) 480) (Z.add (shadow_of (ac_fr F)) 4))),
    forall (SHS1 : Z.le (Z.add (shadow_of (ac_fr F)) 24) (ac_s1 F)),
    forall (IFR : Z.le 6533120 (ac_fr F)),
    forall (IS1 : Z.le 6533120 (ac_s1 F)),
    forall (FRS1 : Z.le (Z.add (ac_fr F) 480) (ac_s1 F)),
    forall (IMG0 : Z.le 0 6533120),
    forall (RS208 : EX.rng RNG2 (Z.add (ac_s1 F) 208) 8),
    forall (RS200 : EX.rng RNG2 (Z.add (ac_s1 F) 200) 8),
    forall (RPP : EX.rng RNG2 (Z.add (ac_fr F) 128) 4),
    forall (RPB : EX.rng RNG2 (Z.add (ac_fr F) 144) 4),
    forall (W3BAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil))))),
    forall (WSBAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) nil))),
    forall (PV0 : Z.lt 0 pv),
    forall (PV8 : eq (Z.modulo pv 8) 0),
    forall (PVB : or (and (Z.le 6533120 pv) (Z.le (Z.add pv 112) 2147446784)) (and (Z.le (Z.add 17594333495296 16) pv) (Z.le (Z.add pv 112) ATOP))),
    forall (PVFR : or (Z.le (Z.add pv 112) (ac_fr F)) (Z.le (Z.add (ac_fr F) 1128) pv)),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (MU6 : munch (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil)))) m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (SH16_6 : rw_cells psegs m6 (Z.add (shadow_of (ac_fr F)) 16) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (SH18_6 : rw_cells psegs m6 (Z.add (shadow_of (ac_fr F)) 18) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (PP6 : rw_cells psegs m6 (Z.add (ac_fr F) 128) (cons (C4 (Z_to_bv 64 0)) nil)),
    forall (PB6 : rw_cells psegs m6 (Z.add (ac_fr F) 144) (cons (C4 (Z_to_bv 64 0)) nil)),
    let d6 : DSt.dstate AsanCtrl.aptr zt zobj := DSt.sd_h (L5.u5_dsA d2 2) (set_nthN slot (DSt.d_h (L5.u5_dsA d2 2)) (def_e_set4 z ds hnv)) in
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (c7 : vmc),
    forall (c0 c1 : Z),
    let oc : Z := Z.modulo (Z.add c0 (Z.mul 256 c1)) 16385 in
    let d10 : dstate AsanCtrl.aptr zt zobj := L5.u5_dsA d6 2 in
    forall (prc pend pbits : Z),
    forall (EPD : eq (DeflateApi2.deflatePending14_m ds') (pair (pair prc pend) pbits)),
    forall (m7 : forall _ : bv 64, option (bv 8)),
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    forall (LA7 LBL7 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (errv7 : bv 64),
    forall (MO7 : MA.MemInvAo (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNG2 d6 st2 m7 c7 LA7 LBL7 errv7),
    forall (HP7 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA7 LBL7))) (ac_fk F)) m7),
    forall (NTH6 : eq (nthN slot (DSt.d_h d6) h_empty) (def_e_set4 z ds hnv)),
    forall (PSL7 : pslotsA F m7),
    forall (SK7 : A2P.scrkA F m7),
    forall (sj0 : list (bv 8)),
    forall (w152 w232 : bv 64),
    forall (SWJ0 : rw_cells psegs m7 (Z.add (ac_s1 F) 112) (cons (CB 40 sj0) nil)),
    forall (SW152 : rw_cells psegs m7 (Z.add (ac_s1 F) 152) (cons (C8 w152) nil)),
    forall (SW232 : rw_cells psegs m7 (Z.add (ac_s1 F) 232) (cons (C8 w232) nil)),
    forall (p2' : AsanCtrl.aptr),
    forall (A2' : Z),
    forall (IN2L' : In (pair (pair p2' A2') 16400) (app (ac_lb F) (app LA7 LBL7))),
    forall (ZB1 : or (and (Z.le 6533120 A2') (Z.le (Z.add A2' 16400) 2147446784)) (and (Z.le 17594333495296 A2') (Z.le (Z.add A2' 16400) ATOP))),
    forall (SOR7 : and (Z.le 0 (Z.add A2' 16)) (Z.lt (Z.add A2' 16) (Z.pow 2 64))),
    forall (PVH : Z.le (Z.add pv 112) (Z.pow 2 47)),
    forall (PVS1 : Z.le (Z.add pv 112) (ac_s1 F)),
    forall (PVSH32 : or (Z.le (Z.add (Z.add (Z.shiftr (Z.add pv 32) 3) SHB) 1) (Z.add pv 24)) (Z.le (Z.add pv 40) (Z.add (Z.shiftr (Z.add pv 32) 3) SHB))),
    forall (m8 : forall _ : bv 64, option (bv 8)),
    forall (a25 : bv 64),
    let W8 : list (prod Z Z) := cons (pair pv (Z.add pv 8)) (cons (pair (Z.add pv 8) (Z.add pv 12)) (cons (pair (Z.add (ac_s1 F) 160) (Z.add (ac_s1 F) 168)) (cons (pair (Z.add (ac_s1 F) 168) (Z.add (ac_s1 F) 176)) (cons (pair (Z.add pv 24) (Z.add pv 32)) nil)))) in
    forall (MU8 : munch W8 m7 m8),
    forall (WM8 : wmono psegs m7 m8),
    forall (SW160_8 : rw_cells psegs m8 (Z.add (ac_s1 F) 160) (cons (C8 (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 24) 3) SHB))) nil)),
    forall (SW168_8 : rw_cells psegs m8 (Z.add (ac_s1 F) 168) (cons (C8 (Z_to_bv 64 (Z.add pv 24))) nil)),
    forall (PR78 : presFA AI F (fun a : Z => or (winVA F a) (ex (fun iv : prod Z Z => and (In iv W8) (and (Z.le (ac_sp F) (fst iv)) (and (Z.le (fst iv) a) (Z.lt a (snd iv))))))) m7 m8),
    let W10 : list (prod Z Z) := cons (pair (Z.add (V_A F) 16) (Z.add (V_A F) 24)) (cons (pair (Z.sub (ac_sp F) 16) (ac_sp F)) nil) in
    forall (m10 : forall _ : bv 64, option (bv 8)),
    let c10 : vmc := L5.u5_vsA c7 2 in
    forall (LA8 LBL8 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (HP8 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA8 LBL8))) (ac_fk F)) m8),
    forall (MF610 : ArmKit25A.mf 0 d6 d10),
    forall (OCR : and (Z.le 0 oc) (Z.le oc 16384)),
    forall (MU810 : munch W10 m8 m10),
    forall (WM810 : wmono psegs m8 m10),
    forall (HW10 : Forall (ArmTopKitA.VSw F) W10),
    forall (DJW10 : forall (A n : Z) (_ : or (Z.le (Z.add A n) (V_A F)) (Z.le (Z.add (V_A F) A_V_SIZE) A)) (_ : or (Z.le (Z.add A n) (Z.sub (ac_sp F) 16)) (Z.le (ac_sp F) A)), disjoint_from W10 A n),
    forall (m11 : forall _ : bv 64, option (bv 8)),
    let W11 : list (prod Z Z) := cons (pair (Z.add (ac_s1 F) 232) (Z.add (ac_s1 F) 240)) (cons (pair (Z.add (ac_s1 F) 152) (Z.add (ac_s1 F) 160)) (cons (pair (Z.add pv 32) (Z.add pv 36)) nil)) in
    forall (MU11 : munch W11 m10 m11),
    forall (WM11 : wmono psegs m10 m11),
    forall (SW232_11 : rw_cells psegs m11 (Z.add (ac_s1 F) 232) (cons (C8 (Z_to_bv 64 (Z.add pv 32))) nil)),
    forall (SW152_11 : rw_cells psegs m11 (Z.add (ac_s1 F) 152) (cons (C8 (Z_to_bv 64 (Z.add (Z.shiftr (Z.add pv 32) 3) SHB))) nil)),
    forall (PWS10 : eq (nthN slot (pws c10) 0) pv),
    forall (DI10 : dinv d10),
    forall (PR1011 : presFA AI F (fun a : Z => or (winVA F a) (ex (fun iv : prod Z Z => and (In iv W11) (and (Z.le (ac_sp F) (fst iv)) (and (Z.le (fst iv) a) (Z.lt a (snd iv))))))) m10 m11),
    forall (LVR : and (Z.le (-1) (Z.sub (Z.modulo b0 11) 1)) (Z.le (Z.sub (Z.modulo b0 11) 1) 9)),
    forall (STR : and (Z.le 0 (Z.modulo b1 5)) (Z.le (Z.modulo b1 5) 4)),
    forall (u0 u1 u2 n1 n2 n3 n4 n5 n6 n7 u3 u4 u5 u6 : bv 64),
    forall (fc12 : bv 32),
    forall (m12 : forall _ : bv 64, option (bv 8)),
    forall (FRM12 : frm0 fc12),
    forall (RCR : and (Z.le (Z.opp (Z.pow 2 31)) (zr_rc zr)) (Z.lt (zr_rc zr) (Z.pow 2 31))),
    forall (MC12 : MemInvAc (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNG2 (sd_h d10 (set_nthN slot (d_h d10) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |})) st2 m12 c10),
    forall (DI12 : dinv (sd_h d10 (set_nthN slot (d_h d10) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}))),
    forall (CUR12 : AU_A04_dp.DP.zs_curwA m12 pv (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 (Z.add (Z.add A2' 16) (zlength (zr_output zr)))) (Z_to_bv 64 (Z.sub oc (zlength (zr_output zr))))),
    forall (OLEN : Z.le (zlength (zr_output zr)) oc),
    forall (OBY : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (zr_output zr)),
    forall (OUT12 : bytes_at psegs m12 (Z.add A2' 16) (to_bytes (zr_output zr))),
    forall (SO12 : rw_cells psegs m12 AddrAU.d_sc_out (cons (C8 (Z_to_bv 64 (Z.add A2' 16))) nil)),
    forall (PR1112 : presFA AI F (winVA F) m11 m12),
    EX.evtF psegs RNG2 (fun ms' : machine_state => ImplA.implMDA RNG2 (bindD (znote psa_so set_so_psa (app (DslBytes.s "def_params lvl=") (app (sdecZ (Z.sub (Z.modulo b0 11) 1)) (app (DslBytes.s " st=") (app (sdecZ (Z.modulo b1 5)) (app (DslBytes.s " rc=") (app (sdecZ (zr_rc zr)) (app (DslBytes.s " pend=") (app (udecZ pend) (app (DslBytes.s " bits=") (app (sdecZ pbits) nl))))))))))) (fun _ : unit => bindD match zr_output zr with | nil => ret tt | cons z0 l => zreport psa_so set_so_psa (DslBytes.s "  out") (zr_rc zr) (cons z0 l) end (fun _ : unit => bindD (ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr)) (fun _ : unit => ret (ZArmsD.rc_okZ (zr_rc zr))))) (sd_h d10 (set_nthN slot (d_h d10) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}))) st2 (fun (r : prod Z (dstate AsanCtrl.aptr zt zobj)) (s' : PStateA) (RNG' : ExecF.footprint) (ms'0 : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 4) (fst r) (snd r)) s' (fun (r0 : prod unit (dstate AsanCtrl.aptr zt zobj)) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'1 : machine_state) => and (AFpZone.fpk (ac_L F) RNG RNG'0) (arm_postA (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F 4 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) s0 r0 s'0 RNG'0 ms'1)) ms'0) ms') (MS (mkR (Z_to_bv 64 W4.AU4_RET_PARAMS) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) u0 u1 u2 s0 (Z_to_bv 64 (ac_s1 F)) (Z_to_bv 64 (zr_rc zr)) n1 n2 n3 n4 n5 n6 n7 (Z_to_bv 64 pv) (Z_to_bv 64 c0) (Z_to_bv 64 2) (Z_to_bv 64 (Z.modulo (Z.add c0 (Z.mul 256 c1)) 16385)) (Z_to_bv 64 (Z.sub (Z.modulo b0 11) 1)) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 (Z.modulo b1 5)) a25 (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (Z.add (V_A F) 576)) u3 u4 u5 u6) FR2 (ret_pc (Z_to_bv 64 W4.AU4_RET_PARAMS)) fc12 None m12 (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 s3 fc m AOK ES1 S1T c ROOM0 NOK NLE NSK A32 ALO LOS SPAB AB47 SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv z ds d2 st2 RNG2 FPLE2 FR2 pv SLT FP2 b0 b1 S1 SEP S1L4 S18_4 m5 NWs NWv PR15 C360_5 MF05 LA5 LBL5 HP5 cf FSZ FBK F8 KL5 SH60 FR1128 ALO' LOS' SHF jb0 jb2 jb4 BA0 BA2 BA4 SB0 SB17 SB19 FRB SHF0 SEPB SHS1 IFR IS1 FRS1 IMG0 RS208 RS200 RPP RPB W3BAND WSBAND PV0 PV8 PVB PVFR m6 MU6 WM6 SH16_6 SH18_6 PP6 PB6 d6 ds' zr c7 c0 c1 oc d10 prc pend pbits EPD m7 PR67 LA7 LBL7 errv7 MO7 HP7 NTH6 PSL7 SK7 sj0 w152 w232 SWJ0 SW152 SW232 p2' A2' IN2L' ZB1 SOR7 PVH PVS1 PVSH32 m8 a25 W8 MU8 WM8 SW160_8 SW168_8 PR78 W10 m10 c10 LA8 LBL8 HP8 MF610 OCR MU810 WM810 HW10 DJW10 m11 W11 MU11 WM11 SW232_11 SW152_11 PWS10 DI10 PR1011 LVR STR u0 u1 u2 n1 n2 n3 n4 n5 n6 n7 u3 u4 u5 u6 fc12 m12 FRM12 RCR MC12 DI12 CUR12 OLEN OBY OUT12 SO12 PR1112.
        set (d12 := DSt.sd_h d10 (set_nthN slot (DSt.d_h d10)
                      {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |})) in *.
        assert (NTH12 : nthN slot (DSt.d_h d12) h_empty
                        = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}).
        { subst d12. cbn [DSt.d_h DSt.sd_h]. apply HS.nthN_set_nthN_sameA.
          rewrite (vw_h_len _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_wf _ DI10)). clear - SLT; lia. }
        (* ---- the frame carried from m6 / m7 to m12: the slots, the two locals and their shadow bytes ---- *)
        assert (PSL12 : pslotsA F m12).
        { eapply (LF.pslotsA_presFA AI F (winVA F) m11 m12 ES1 S1T47 NWs PR1112).
          eapply (pslotsA_munch4 F m10 m11 W11); [| exact MU11| exact WM11| | | |];
            [| subst W11; cbn [disjoint_from]; clear - PVS1 PVB ALO' AL ES1; repeat split; try exact I; lia ..].
          eapply (pslotsA_munch4 F m8 m10 W10); [| exact MU810| exact WM810| | | |];
            [| subst W10; cbn [disjoint_from]; clear - SEP ES1; unfold V_A, A_V_OFF, A_V_SIZE in *; repeat split; try exact I; lia ..].
          eapply (pslotsA_munch4 F m7 m8 W8); [exact PSL7| exact MU8| exact WM8| | | |];
            subst W8; cbn [disjoint_from]; clear - PVS1 PVB ALO' AL ES1; repeat split; try exact I; lia. }
        destruct (slot200_208_4 F m12 PSL12) as (S200_12 & S208_12).
        assert (SHFR : shadow_of (ac_fr F) + 60 <= ac_fr F + 480 \/ ac_fr F + 1128 <= shadow_of (ac_fr F) + 4).
        { pose proof (MA.fk_fsize_2048 cf FSZ) as F2048'.
          rewrite SHF; unfold SHB; clear - FBK FRB FSZ AL F8 F2048'; Z.div_mod_to_equations; lia. }
        assert (BANDC : forall A cs, ((ac_fr F + 32 <= A /\ A + Z.of_nat (cells_size cs) <= ac_fr F + 480)
                          \/ (shadow_of (ac_fr F) + 4 <= A /\ A + Z.of_nat (cells_size cs) <= shadow_of (ac_fr F) + 60)) ->
                          rw_cells psegs m6 A cs -> rw_cells psegs m12 A cs).
        { intros A cs HA H.
          (* the band and the shadow band sit below the stack (FR1128 / SH60) and apart from the stream (PVB / PVFR) *)
          assert (STKA : ac_fr F + 1128 <= ac_lo F /\ shadow_of (ac_fr F) + 60 <= ac_lo F) by (clear - FR1128 ALO' SH60 AL; lia).
          assert (DJB : forall W, Forall (fun iv : Z * Z => ac_lo F <= fst iv \/ (pv <= fst iv /\ snd iv <= pv + 112)
                                                    \/ (ac_fr F + 480 <= fst iv /\ snd iv <= ac_fr F + 1128)) W ->
                                disjoint_from W A (Z.of_nat (cells_size cs))).
          { intros W HW. induction HW as [|[l h] W' X _ IH]; cbn [disjoint_from]; [exact I|]. cbn [fst snd] in X.
            split; [clear - X HA STKA PVB KL5 SH60 PVFR SHFR; lia| exact IH]. }
          eapply (band_presFA4 AI F (winVA F) m11 m12); [exact AOK| exact NWv| exact PR1112| exact HA|].
          eapply rw_cells_transport; [| exact MU11| exact WM11| apply DJB; subst W11;
            repeat (apply Forall_cons; [cbn [fst snd]; clear - ES1 LOS'; lia|]); apply Forall_nil].
          eapply rw_cells_transport; [| exact MU810| exact WM810| apply DJB; subst W10;
            repeat (apply Forall_cons; [cbn [fst snd]; clear - ES1 LOS'; unfold V_A, A_V_OFF in *; lia|]); apply Forall_nil].
          eapply rw_cells_transport; [| exact MU8| exact WM8| apply DJB; subst W8;
            repeat (apply Forall_cons; [cbn [fst snd]; clear - ES1 LOS'; lia|]); apply Forall_nil].
          eapply (band_presFA4 AI F (winVA F) m6 m7); [exact AOK| exact NWv| exact PR67| exact HA| exact H]. }
        assert (PP12 : rw_cells psegs m12 (ac_fr F + 128) [C4 (wz 0)])
          by (apply BANDC; [left; cbn [cells_size csize Nat.add]; clear; lia| exact PP6]).
        assert (PB12 : rw_cells psegs m12 (ac_fr F + 144) [C4 (wz 0)])
          by (apply BANDC; [left; cbn [cells_size csize Nat.add]; clear; lia| exact PB6]).
        assert (SH16_12 : rw_cells psegs m12 (shadow_of (ac_fr F) + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 4)])
          by (apply BANDC; [right; cbn [cells_size csize Nat.add]; clear; lia| exact SH16_6]).
        assert (SH18_12 : rw_cells psegs m12 (shadow_of (ac_fr F) + 18) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 4)])
          by (apply BANDC; [right; cbn [cells_size csize Nat.add]; clear; lia| exact SH18_6]).
        destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 d12 st2 m12 c10) MC12) as (LA12 & LBL12 & errv12 & MO12).
        pose proof MO12 as (_ & _ & _ & _ & _ & HP12 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI12 & STK12 & _ & _ & SZS12 & _).
        (* ==== target_run+0xd38: s3 := rc ; deflatePending(s, &pend.i, &bits.i) (        's dpend4A) ==== *)
        eapply W4.au4_s7 with (F := FR2) (fc := fc12) (S1 := ac_s1 F) (vA := V_A F) (pv := pv) (PP := ac_fr F + 128) (PB := ac_fr F + 144);
          first [ exact S208_12 | exact S200_12 | (clear - FRB AH; lia) | exact S1L4 | exact RS208 | exact RS200 | idtac ].
        rewrite <- PWS10.
        eapply EX.evtF_cut.
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_dp.dpend4A AI glob_shzA DPEND F RNG2 d12 st2 m12 c10 slot
                    (zr_strm zr) ds' (Z.lor hnv DEF_USED) (wz 0) (wz 0));
            first [ exact AOKs | exact FP2 | exact MC12 | exact SLT | exact NTH12 | exact PP12 | exact PB12 | exact SH16_12 | exact SH18_12
                  | exact SZS12 | exact FRM12
                  | exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fkbandA.fkband_actxA AI FKSHW F RNG2 _ LA12 LBL12 m12 AOKs HP12))
                  | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
        cbv beta. intros ms13 PO13.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.dpd_postA_r2 in PO13.
        rewrite EPD in PO13. cbv beta iota zeta in PO13.
        destruct PO13 as (v0 & v1 & v2 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & v3 & v4 & v5 & v6 & fc13 & m13 & -> & FRM13 & PRCR & PENDR & BITSR
                          & MC13 & PP13 & PB13 & PR1213 & MU13 & WM13).
        rewrite PWS10 in *.
        destruct (pend_cells4A ds' prc pend pbits EPD) as (EP1 & EP2). rewrite EP1 in PP13. rewrite EP2 in PB13.
        (* ==== target_run+0xd54: the two 32-bit loads ; dsl_note(V, fmt, level, strategy, rc, pend, bits) ==== *)
        eapply W4.au4_s8 with (F := FR2) (fc := fc13) (S1 := ac_s1 F) (vA := V_A F) (PP := ac_fr F + 128) (PB := ac_fr F + 144)
                              (pend := pend) (bits := pbits);
          first [ exact PP13 | exact PB13 | (clear - FRB AH; lia) | exact S1L4 | exact PENDR | exact BITSR | exact RPP | exact RPB | idtac ].
        (* ---- the model's output count: d12 is d's arm frame of 6 lines (want_def's), so three more notes fit ---- *)
        assert (MF012 : K25.mf 6 d d12).
        { assert (M6 : K25.mf 6 d d6)
            by (eapply K25.mf_mono; [eapply K25.mf_trans; [exact MF05| subst d6; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_mf0;
                                                           exact MF05| lia| lia]| lia]).
          assert (M10 : K25.mf 6 d d10) by (eapply K25.mf_mono; [eapply K25.mf_trans; [exact M6| exact MF610| lia| lia]| lia]).
          eapply K25.mf_mono; [eapply K25.mf_trans; [exact M10| subst d12; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_mf0;
                                                     exact M10| lia| lia]| lia]. }
        assert (OB12 : DSt.d_out_bytes d12 + 239 * 3 < 2^63).
        { pose proof (K25.mf_out_bytes _ _ _ MF012) as OBk. pose proof ROOM0 as (RM1 & RM2 & RM3).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RM3.
          clear - OBk RM3. lia. }
        (* CUT5-BEGIN *)
        exact (tail4_note F RNG d s s0 fc m AOK ES1 S1T c ROOM0 NOK NLE NSK A32 ALO LOS SPAB AB47 SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv z ds d2 st2 RNG2 FPLE2 FR2 pv SLT FP2 b0 b1 S1 SEP S1L4 S18_4 m5 NWs NWv PR15 C360_5 LA5 LBL5 HP5 cf FSZ FBK KL5 SH60 FR1128 ALO' LOS' SHF jb0 jb2 jb4 BA0 BA2 BA4 SB0 SB17 SB19 FRB SHF0 SEPB SHS1 IFR IS1 FRS1 IMG0 W3BAND WSBAND PV0 PV8 PVB PVFR m6 MU6 WM6 d6 ds' zr c7 c0 c1 pend pbits m7 PR67 LA7 LBL7 errv7 MO7 HP7 NTH6 SK7 sj0 w152 w232 SWJ0 SW152 SW232 p2' A2' IN2L' ZB1 SOR7 PVH PVS1 PVSH32 m8 MU8 WM8 SW160_8 SW168_8 PR78 m10 LA8 LBL8 HP8 OCR MU810 WM810 HW10 DJW10 m11 MU11 WM11 SW232_11 SW152_11 PWS10 PR1011 LVR STR m12 RCR d12 DI12 CUR12 OLEN OBY OUT12 SO12 PR1112 NTH12 PSL12 BANDC SH16_12 SH18_12 v0 v1 v2 k7 v3 v4 v5 v6 fc13 m13 FRM13 PENDR BITSR MC13 PP13 PB13 PR1213 MU13 WM13 MF012 OB12).
        (* CUTEND-PEND *)
  Qed.

  (**      cut (                     ): a tail of dparams_AU4 as one Section lemma, its statement the context and goal
      printed at the cut (cut down to what the tail and the goal name), so the core's Qed does not re-check it *)
  Lemma tail4_m7 :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : dstate AsanCtrl.aptr zt zobj),
    forall (s : PStateA),
    forall (s0 s3 s9 : bv 64),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : actx_okA F),
    forall (ES1 : eq (ac_s1 F) (ac_sp F)),
    forall (S1T : Z.le (Z.add (ac_s1 F) 536) (ABase.al_top (ac_L F))),
    forall (c : vmc),
    forall (ROOM0 : arm_room d),
    forall (PRG : Z.lt 0 (zlength (d_prog d))),
    forall (NOK : Z.lt (d_n_ok d) (d_budget d)),
    forall (NLE : Z.lt (d_n_liberr d) (d_budget d)),
    forall (NSK : Z.lt (d_n_skip d) (d_budget d)),
    forall (A32 : eq (Z.modulo (ac_sp F) 32) 0),
    forall (ALO : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SPAB : Z.le (Z.add (ac_sp F) 536) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (SMF3x : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (AOKs : actx_siteA F),
    forall (AL : Z.le 140735332483072 ATOP),
    forall (AH : Z.le ATOP 140737479966720),
    forall (V : VAT psegs m (V_A F) c),
    forall (S1T47 : Z.le (Z.add (ac_s1 F) 536) (Z.pow 2 47)),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (C1 : rw_cells psegs m1 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (PR01 : presFA AI F (fun a : Z => or (winVA F a) (and (not (eq (Z.add (ac_s1 F) 360) 0)) (and (Z.le (Z.add (ac_s1 F) 360) a) (Z.lt a (Z.add (Z.add (ac_s1 F) 360) 8))))) m m1),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ds : deflate_state),
    forall (d2 : dstate AsanCtrl.aptr zt zobj),
    forall (st2 : PStateA),
    forall (RNG2 : ExecF.footprint),
    forall (FPLE2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (o5 o6 : bv 64),
    forall (FR2 : bvmap 5 (bv 64)),
    forall (fc2 : bv 32),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (FRM2 : frm0 fc2),
    forall (SLT : N.lt slot 16),
    forall (HNR : and (Z.le 0 hnv) (Z.lt hnv (Z.pow 2 64))),
    forall (WK2 : BlkKeepC.WK (fst (pair (Some (pair (pair (pair slot hnv) z) ds)) d2))),
    forall (FP2 : fpA F RNG2),
    forall (FSTK2 : ExecF.rng RNG2 (ac_lo F) (Z.sub (ABase.al_top (ac_L F)) (ac_lo F))),
    let P : list (bv 8) := to_bytes (DSt.d_prog d2) in
    let b0 : Z := u8_val (L5.u5_vsA c2 0) P in
    let b1 : Z := u8_val (L5.u5_vsA c2 1) P in
    forall (S1 : eq (fst (A_hsiteS.u8DA (L5.u5_dsA d2 1))) b1),
    forall (B0R : and (Z.le 0 b0) (Z.lt b0 256)),
    forall (B1R : and (Z.le 0 b1) (Z.lt b1 256)),
    forall (SEP : Z.le (Z.add (Z.add (ac_fr F) 480) 648) (ac_s1 F)),
    forall (S1L4 : Z.le 0 (ac_s1 F)),
    forall (S18_4 : eq (Z.modulo (ac_s1 F) 8) 0),
    forall (LO16 : Z.le (Z.add (ac_lo F) 16) (ac_sp F)),
    forall (VSEP : Z.le (Z.add (V_A F) VSIZE) (Z.sub (ac_sp F) 16)),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (NWs : forall (a : Z) (_ : and (Z.le (ac_s1 F) a) (Z.lt a (Z.add (ac_s1 F) 536))), not (winVA F a)),
    forall (NWv : forall (a : Z) (_ : and (Z.le (Z.add (ac_fr F) 32) a) (Z.lt a (Z.add (ac_fr F) 480))), not (winVA F a)),
    forall (PSC5 : pscratchA F m5),
    forall (PR15 : presFA AI F (WD.hnWinA F (Z.add (ac_s1 F) 504)) m1 m5),
    forall (C360_5 : rw_cells psegs m5 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (DI5 : dinv (L5.u5_dsA d2 2)),
    forall (MF05 : K25.mf (Z.add 6 0) d (L5.u5_dsA d2 2)),
    forall (LA5 LBL5 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (HP5 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA5 LBL5))) (ac_fk F)) m5),
    forall (cf : Z),
    forall (FSZ : Z.le 1128 (BA.AF.fk_fsize cf)),
    forall (FBK : or (and (Z.le 6533120 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) 2147446784)) (and (Z.le 17594333495296 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) ATOP))),
    forall (F8 : eq (ac_fr F) (Z.mul 8 (Z.div (ac_fr F) 8))),
    forall (KL5 : Z.lt 2147446784 (Z.add (shadow_of (ac_fr F)) 4)),
    forall (SH60 : Z.le (Z.add (shadow_of (ac_fr F)) 60) 17594333495296),
    forall (IHF : Z.le 6533120 (ac_fr F)),
    forall (FR1128 : Z.le (Z.add (ac_fr F) 1128) ATOP),
    forall (ALO' : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS' : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SPAB' : Z.le (Z.add (ac_sp F) 536) (ac_ab F)),
    forall (SHF : eq (shadow_of (ac_fr F)) (Z.add (Z.div (ac_fr F) 8) SHB)),
    forall (jb0 jb2 jb4 : list (bv 8)),
    forall (BA0 : rw_cells psegs m5 (Z.add (ac_fr F) 32) (cons (CB 96 jb0) nil)),
    forall (BA2 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 100) (cons (CB 12 jb2) nil)),
    forall (BA4 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 116) (cons (CB 332 jb4) nil)),
    forall (SB0 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 4) (firstn 12 ASpFrame.fkband_cells)),
    forall (SB17 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 17) (firstn 1 (skipn 13 ASpFrame.fkband_cells))),
    forall (SB19 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 19) (skipn 15 ASpFrame.fkband_cells)),
    forall (IMGB : Z.lt 6533120 2147450880),
    forall (FRB : and (Z.le 0 (ac_fr F)) (Z.le (Z.add (ac_fr F) 2048) ATOP)),
    forall (SHF0 : Z.le 0 (shadow_of (ac_fr F))),
    forall (SEPB : or (Z.le (Z.add (shadow_of (ac_fr F)) 60) (Z.add (ac_fr F) 32)) (Z.le (Z.add (ac_fr F) 480) (Z.add (shadow_of (ac_fr F)) 4))),
    forall (SHS1 : Z.le (Z.add (shadow_of (ac_fr F)) 24) (ac_s1 F)),
    forall (IFR : Z.le 6533120 (ac_fr F)),
    forall (IS1 : Z.le 6533120 (ac_s1 F)),
    forall (FRS1 : Z.le (Z.add (ac_fr F) 480) (ac_s1 F)),
    forall (IMG0 : Z.le 0 6533120),
    forall (RS208 : EX.rng RNG2 (Z.add (ac_s1 F) 208) 8),
    forall (RS200 : EX.rng RNG2 (Z.add (ac_s1 F) 200) 8),
    forall (RS424 : EX.rng RNG2 (Z.add (ac_s1 F) 424) 8),
    forall (RPP : EX.rng RNG2 (Z.add (ac_fr F) 128) 4),
    forall (RPB : EX.rng RNG2 (Z.add (ac_fr F) 144) 4),
    forall (RSCO : EX.rng RNG2 AddrAU.d_sc_out 8),
    forall (W3BAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil))))),
    forall (WSBAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) nil))),
    forall (PWS5 : eq (nthN slot (pws (L5.u5_vsA c2 2)) 0) pv),
    forall (PV0 : Z.lt 0 pv),
    forall (PV8 : eq (Z.modulo pv 8) 0),
    forall (PVB : or (and (Z.le 6533120 pv) (Z.le (Z.add pv 112) 2147446784)) (and (Z.le (Z.add 17594333495296 16) pv) (Z.le (Z.add pv 112) ATOP))),
    forall (RPV : EX.rng RNG2 pv 112),
    forall (RPVS : CalleeF6a.win_shad_rng RNG2 pv 112),
    forall (PVFR : or (Z.le (Z.add pv 112) (ac_fr F)) (Z.le (Z.add (ac_fr F) 1128) pv)),
    forall (VFR : Z.le (Z.add (V_A F) A_V_SIZE) (Z.add (ac_fr F) 1128)),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (MU6 : munch (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil)))) m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (SH16_6 : rw_cells psegs m6 (Z.add (shadow_of (ac_fr F)) 16) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (SH18_6 : rw_cells psegs m6 (Z.add (shadow_of (ac_fr F)) 18) (cons (Cells.C1 (Z_to_bv 8 4)) nil)),
    forall (PP6 : rw_cells psegs m6 (Z.add (ac_fr F) 128) (cons (C4 (Z_to_bv 64 0)) nil)),
    forall (PB6 : rw_cells psegs m6 (Z.add (ac_fr F) 144) (cons (C4 (Z_to_bv 64 0)) nil)),
    forall (PSL6 : pslotsA F m6),
    let d6 : DSt.dstate AsanCtrl.aptr zt zobj := DSt.sd_h (L5.u5_dsA d2 2) (set_nthN slot (DSt.d_h (L5.u5_dsA d2 2)) (def_e_set4 z ds hnv)) in
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (ESP : eq (DeflateGz.deflateParams_pm (hd_lookup (zt_heads (DSt.d_t (L5.u5_dsA d6 2))) (ds_gzhead ds)) ds {| zc_input := nil; zc_avail_out := Z.of_N (N.modulo (Z.to_N (Z.add (fst (A_hsiteS.u8DA d6)) (Z.mul 256 (fst (A_hsiteS.u8DA (L5.u5_dsA d6 1)))))) 16385); zc_strm := z |} (Z.sub (Z.modulo b0 11) 1) (Z.modulo b1 5)) (pair ds' zr)),
    forall (prc pend pbits : Z),
    forall (EPD : eq (DeflateApi2.deflatePending14_m ds') (pair (pair prc pend) pbits)),
    forall (r1 r5 r6 r7 r10 r11 r15 r16 r17 r28 r29 : bv 64),
    forall (m7 : forall _ : bv 64, option (bv 8)),
    let c7 : vmc := set_h (L5.u5_vsA c2 2) (set_nth (N.to_nat slot) (mv_h (L5.u5_vsA c2 2)) (pair (pair (h_kind (def_e_set4 z ds hnv)) pv) (h_n (def_e_set4 z ds hnv)))) in
    forall (MC7 : MemInvAc (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNG2 d6 st2 m7 c7),
    forall (PWS7 : eq (pws c7) (pws (L5.u5_vsA c2 2))),
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    EX.evtF psegs RNG2 (fun ms' : machine_state => ImplA.implMDA RNG2 (bindD (znote psa_so set_so_psa (app (DslBytes.s "def_params lvl=") (app (sdecZ (Z.sub (Z.modulo b0 11) 1)) (app (DslBytes.s " st=") (app (sdecZ (Z.modulo b1 5)) (app (DslBytes.s " rc=") (app (sdecZ (zr_rc zr)) (app (DslBytes.s " pend=") (app (udecZ pend) (app (DslBytes.s " bits=") (app (sdecZ pbits) nl))))))))))) (fun _ : unit => bindD match zr_output zr with | nil => ret tt | cons z0 l => zreport psa_so set_so_psa (DslBytes.s "  out") (zr_rc zr) (cons z0 l) end (fun _ : unit => bindD (ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr)) (fun _ : unit => ret (ZArmsD.rc_okZ (zr_rc zr))))) (sd_h (L5.u5_dsA d6 2) (set_nthN slot (d_h (L5.u5_dsA d6 2)) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}))) st2 (fun (r : prod Z (dstate AsanCtrl.aptr zt zobj)) (s' : PStateA) (RNG' : ExecF.footprint) (ms'0 : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 4) (fst r) (snd r)) s' (fun (r0 : prod unit (dstate AsanCtrl.aptr zt zobj)) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'1 : machine_state) => and (AFpZone.fpk (ac_L F) RNG RNG'0) (arm_postA (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F 4 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) s0 r0 s'0 RNG'0 ms'1)) ms'0) ms') (MS (mkR r1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) r5 r6 r7 s0 (Z_to_bv 64 (ac_s1 F)) r10 r11 (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 (h_n (def_e_set4 z ds hnv))) r15 r16 r17 (Z_to_bv 64 pv) s3 (Z_to_bv 64 2) (Z_to_bv 64 (Z.add (ac_fr F) 160)) (Z_to_bv 64 (u8_val (L5.u5_vsA c2 0) P)) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 (u8_val (L5.u5_vsA c2 1) P)) s9 (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (Z.add (V_A F) 576)) r28 r29 o5 o6) FR2 (ret_pc (Z_to_bv 64 W4.AU4_RET_HSET)) fc2 None m7 (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 s3 s9 fc m AOK ES1 S1T c ROOM0 PRG NOK NLE NSK A32 ALO LOS SPAB AB47 SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv z ds d2 st2 RNG2 FPLE2 o5 o6 FR2 fc2 c2 pv FRM2 SLT HNR WK2 FP2 FSTK2 P b0 b1 S1 B0R B1R SEP S1L4 S18_4 LO16 VSEP m5 NWs NWv PSC5 PR15 C360_5 DI5 MF05 LA5 LBL5 HP5 cf FSZ FBK F8 KL5 SH60 IHF FR1128 ALO' LOS' SPAB' SHF jb0 jb2 jb4 BA0 BA2 BA4 SB0 SB17 SB19 IMGB FRB SHF0 SEPB SHS1 IFR IS1 FRS1 IMG0 RS208 RS200 RS424 RPP RPB RSCO W3BAND WSBAND PWS5 PV0 PV8 PVB RPV RPVS PVFR VFR m6 MU6 WM6 SH16_6 SH18_6 PP6 PB6 PSL6 d6 ds' zr ESP prc pend pbits EPD r1 r5 r6 r7 r10 r11 r15 r16 r17 r28 r29 m7 c7 MC7 PWS7 PR67.
        (* ---- the frame at m7: the invariant opened, the stream's facts, the slots, the scratch words, sc_out ---- *)
        destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 d6 st2 m7 c7) MC7) as (LA7 & LBL7 & errv7 & MO7).
        pose proof MO7 as (_ & _ & _ & _ & SCR7 & HP7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI7 & STK7 & _ & _ & SZS7 & _).
        assert (NTH6 : nthN slot (DSt.d_h d6) h_empty = def_e_set4 z ds hnv).
        { subst d6. cbn [DSt.d_h DSt.sd_h]. apply HS.nthN_set_nthN_sameA.
          rewrite (vw_h_len _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_wf _ DI5)). clear - SLT; lia. }
        assert (PWS7' : nthN slot (pws c7) 0 = pv) by (rewrite PWS7; exact PWS5).
        destruct (strm4 F RNG2 d6 st2 m7 c7 LA7 LBL7 errv7 slot z ds (Z.lor hnv DEF_USED) AOKs MO7 SLT NTH6)
          as (_ & _ & _ & CUR7 & SHS7 & _ & _ & _ & _).
        rewrite PWS7' in CUR7, SHS7.
        destruct CUR7 as (ni7 & ai7 & no7 & ao7 & CN7 & CA7 & CO7 & CV7).
        pose proof (LF.pslotsA_presFA AI F (winVA F) m6 m7 ES1 S1T47 NWs PR67 PSL6) as PSL7.
        destruct (slot392_424_4 F m7 PSL7) as (S392_7 & S424_7).
        assert (SK6 : A2P.scrkA F m6).
        { eapply (A2P.scrkA_munchA F m5 m6 _ (A2P.scrkA_of_pscratchA F m5 PSC5) MU6 WM6); [lia| rewrite ES1; clear - A32; Z.div_mod_to_equations; lia| |].
          - cbn [disjoint_from]. clear - SEPB SHS1 FRS1 SHF0. repeat split; try exact I; lia.
          - cbn [disjoint_from]. rewrite (MA.shadow_of_div (ac_s1 F)). rewrite SHF. unfold SHB.
            clear - FBK FSZ FRB FR1128 ALO' LOS' ES1 AL S1T47 IMG0. Z.div_mod_to_equations. repeat split; try exact I; lia. }
        pose proof (scrkA_presFA4 AI F (winVA F) m6 m7 AOK ES1 S1T47 NWs PR67 SK6) as SK7.
        destruct (scr_words4 F m7 SK7) as (sj0 & w152 & w160 & w168 & w232 & SWJ0 & SW152 & SW160 & SW168 & SW232).
        pose proof SCR7 as (_ & T2_7 & _ & _ & LA0' & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & jI' & jO' & jD' & ELA'
                            & _ & SCO7 & _ & _ & _ & SJ27 & _).
        assert (IN2L' : In (p2', A2', 16400) (ac_lb F ++ LA7 ++ LBL7)).
        { apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; right; right; left; reflexivity. }
        pose proof (MA.blkA_range AI _ _ _ F LA7 LBL7 m7 _ HP7 IN2L') as (ZB1 & _ & _).
        unfold ab3_addr, ab3_size in ZB1. cbn [fst snd] in ZB1.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ZB1.
        assert (SOR7 : 0 <= A2' + 16 < 2^64) by (clear - ZB1 IMG0 AH; lia).
        (* the stream's three shadow bytes (zero) and the footprint *)
        pose proof (shz0_at4 m7 pv 0 PV8 ltac:(lia) ltac:(lia) SHS7) as SHZ0. rewrite Z.add_0_r in SHZ0.
        pose proof (shz0_at4 m7 pv 1 PV8 ltac:(lia) ltac:(lia) SHS7) as SHZ8.
        replace (pv + 8 * Z.of_nat 1) with (pv + 8) in SHZ8 by lia.
        pose proof (shz0_at4 m7 pv 3 PV8 ltac:(lia) ltac:(lia) SHS7) as SHZ24.
        replace (pv + 8 * Z.of_nat 3) with (pv + 24) in SHZ24 by lia.
        pose proof (shz0_at4 m7 pv 4 PV8 ltac:(lia) ltac:(lia) SHS7) as SHZ32.
        replace (pv + 8 * Z.of_nat 4) with (pv + 32) in SHZ32 by lia.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in RPVS.
        assert (RSV0 : EX.rng RNG2 (Z.shiftr pv 3 + SHB) 1)
          by (eapply EX.rng_sub; [exact RPVS| |]; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
              clear - PV0 PV8; Z.div_mod_to_equations; lia).
        assert (RSV8 : EX.rng RNG2 (Z.shiftr (pv + 8) 3 + SHB) 1)
          by (eapply EX.rng_sub; [exact RPVS| |]; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
              clear - PV0 PV8; Z.div_mod_to_equations; lia).
        assert (RSV24 : EX.rng RNG2 (Z.shiftr (pv + 24) 3 + SHB) 1)
          by (eapply EX.rng_sub; [exact RPVS| |]; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
              clear - PV0 PV8; Z.div_mod_to_equations; lia).
        assert (RSV32 : EX.rng RNG2 (Z.shiftr (pv + 32) 3 + SHB) 1)
          by (eapply EX.rng_sub; [exact RPVS| |]; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
              clear - PV0 PV8; Z.div_mod_to_equations; lia).
        assert (RP0 : EX.rng RNG2 pv 8) by (eapply EX.rng_sub; [exact RPV| clear; lia| clear; lia]).
        assert (RP8 : EX.rng RNG2 (pv + 8) 4) by (eapply EX.rng_sub; [exact RPV| clear; lia| clear; lia]).
        assert (RP24 : EX.rng RNG2 (pv + 24) 8) by (eapply EX.rng_sub; [exact RPV| clear; lia| clear; lia]).
        assert (RP32 : EX.rng RNG2 (pv + 32) 4) by (eapply EX.rng_sub; [exact RPV| clear; lia| clear; lia]).
        assert (RS392 : EX.rng RNG2 (ac_s1 F + 392) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        assert (RS160 : EX.rng RNG2 (ac_s1 F + 160) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        assert (RS168 : EX.rng RNG2 (ac_s1 F + 168) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        (* the stream's place: in a heap block of an app region, so apart from its shadow and from the real frame *)
        assert (PVA : AddrAU.img_hi <= pv /\ pv + 112 <= 2^47 /\ pv + 112 <= ac_s1 F
                      /\ (Z.shiftr pv 3 + SHB + 5 <= pv \/ pv + 112 <= Z.shiftr pv 3 + SHB)
                      /\ (Z.shiftr pv 3 + SHB + 5 <= ac_s1 F \/ ac_s1 F + 536 <= Z.shiftr pv 3 + SHB)
                      /\ (Z.shiftr (pv + 32) 3 + SHB + 1 <= pv + 24 \/ pv + 40 <= Z.shiftr (pv + 32) 3 + SHB)).
        { rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
          clear - PVB PV0 PV8 IMGB AL AH ALO' LOS' ES1. Z.div_mod_to_equations. lia. }
        destruct PVA as (IPV & PVH & PVS1 & PVSH & PVSS & PVSH32).
        (* ==== target_run+0xbf8: s 8-aligned (UBSan) ; s5 := the shadow offset ; next_in := 0 ; avail_in := 0 ;
                next_out := sc_out (s1 + 160 / + 168: its shadow address and its address) ; dsl_u8(V) (the u16's low byte) ==== *)
        eapply W4.au4_s4 with (F := FR2) (fc := fc2) (S1 := ac_s1 F) (vA := V_A F) (pv := pv) (sout := A2' + 16);
          first [ exact MI7 | exact S392_7 | exact CN7 | exact CA7 | exact CO7 | exact SW160 | exact SW168
                | exact S424_7 | exact SCO7 | exact SHZ0 | exact SHZ8 | exact SHZ24
                | (clear - PV0 PVH PV8 SOR7 IPV IS1 PVS1 PVSH PVSS; lia)
                | exact RS392 | exact RP0 | exact RP8 | exact RP24 | exact RS160 | exact RS168 | exact RS424 | exact RSCO | exact RSV0 | exact RSV8 | exact RSV24 | idtac ].
        intros m8 a11 a25 MU8 WM8 MI8 CN8 CA8 CO8 SW160_8 SW168_8.
        set (W8 := [(pv, pv + 8); (pv + 8, pv + 12); (ac_s1 F + 160, ac_s1 F + 168); (ac_s1 F + 168, ac_s1 F + 176); (pv + 24, pv + 32)]) in MU8.
        assert (DI6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d6).
        { subst d6. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_dinv;
            [exact DI5| reflexivity| unfold K_DEF; lia| cbn [def_e_set4 h_n]; apply lor_u64_4; [exact HNR| unfold DEF_USED; lia]]. }
        assert (CV8 : rw_cells psegs m8 (pv + 32) [C4 ao7]).
        { eapply rw_cells_transport; [exact CV7| exact MU8| exact WM8|]. subst W8. cbn [disjoint_from cells_size csize Nat.add].
          clear - PVS1 PV0. repeat split; try exact I; lia. }
        assert (STK8 : stk psegs m8 (ac_lo F) (ac_sp F)).
        { eapply stk_transport_disjoint; [exact STK7| exact MU8| exact WM8|]. subst W8. cbn [disjoint_from].
          clear - PVB AL ALO' LOS' ES1 PV0. repeat split; try exact I; lia. }
        destruct (CURC F RNG2 d6 st2 m7 m8 c7 LA7 LBL7 errv7 slot z ds (Z.lor hnv DEF_USED) pv (ac_sp F) W8 AOKs MO7 DI6 SLT NTH6 PWS7'
                    ltac:(clear - LOS; lia) ltac:(clear; lia) MU8 WM8 MI8) as (MC8 & PR78).
        { subst W8. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.cur_ivlA.
          constructor; [cbn [fst snd]; split; [clear; lia| left; intros a Ha; left; clear - Ha; lia]|].
          constructor; [cbn [fst snd]; split; [clear; lia| left; intros a Ha; right; left; clear - Ha; lia]|].
          constructor; [cbn [fst snd]; split; [clear; lia| right; right; clear - ES1 SPAB'; lia]|].
          constructor; [cbn [fst snd]; split; [clear; lia| right; right; clear - ES1 SPAB'; lia]|].
          constructor; [cbn [fst snd]; split; [clear; lia| left; intros a Ha; right; right; left; clear - Ha; lia]| constructor]. }
        { exists (wz 0), (wz 0), (wz (A2' + 16)), ao7. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.zs_curwA.
          rewrite ?Z.add_0_r.
          repeat (first [split; [exact CN8|] | split; [exact CA8|] | split; [exact CO8|] | split; [exact CV8|]]);
          first [exact CN8| exact CA8| exact CO8| exact CV8]. }
        { exact STK8. }
        (* ==== target_run+0xc6c .. +0xc7c: the u16's two bytes, dsl_u8(V) twice (the placed AU site proof) ==== *)
        assert (PLP6 : 0 < Z.of_nat (length (DSt.d_prog d6))).
        { subst d6. cbn [DSt.d_prog DSt.sd_h]. rewrite (K25.mf_prog _ _ _ MF05). exact PRG. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.entry_sitesA LIBA HPA AI glob_shzA F RNG2 d6 st2 m8 c7 AOK FP2 MC8 PLP6)
          as ES6. cbv zeta in ES6.
        destruct ES6 as (V8 & PB8 & MI8' & PRE8 & _ & STK8' & _ & ATL8 & _ & PLO8 & PLEN8 & SHB8 & SZV8 & SZP8 & AMV8 & AMP8 & IHV8
                         & RST8 & RIM8 & RV18 & RVS8 & RP18 & RPS8).
        set (P6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (DSt.d_prog d6)) in *.
        eapply (L5.u8_contA _ RNG2 (ac_sp F) (V_A F) (ac_lo F) (VmCells.mv_prog c7) (VmCells.mv_prog_len c7) (L5.u5_vsA c7 0) P6 m8 FR2 fc2);
          [ reflexivity | reflexivity | exact V8 | exact PB8 | exact MI8' | exact (L5.u5_preA _ _ _ 0 PRE8) | exact STK8' | exact LO16 | exact ATL8
          | right; exact VSEP | exact PLO8 | exact PLEN8 | exact SHB8 | exact SZV8 | exact SZP8 | exact AMV8 | exact AMP8
          | exact IHV8 | exact RST8 | exact RIM8 | exact RV18 | exact RVS8 | exact RP18 | exact RPS8 | ].
        intros e1 g11 g12 g13 g14 g15 m9 MU9 WM9 MI9 V9 PB9 ST9 SHB9 SZV9 SZP9.
        change (set_pc (L5.u5_vsA c7 0) (u8_pc (L5.u5_vsA c7 0))) with (L5.u5_vsA c7 1) in V9.
        eapply (W4.au4_s5 FR2 fc2 (ac_s1 F) (V_A F)); first [exact S1L4 | exact S1T47 | exact S18_4 | idtac].
        eapply (L5.u8_contA _ RNG2 (ac_sp F) (V_A F) (ac_lo F) (VmCells.mv_prog c7) (VmCells.mv_prog_len c7) (L5.u5_vsA c7 1) P6 m9 FR2 fc2);
          [ reflexivity | reflexivity | exact V9 | exact PB9 | exact MI9 | exact (L5.u5_preA _ _ _ 1 PRE8) | exact ST9 | exact LO16 | exact ATL8
          | right; exact VSEP | exact PLO8 | exact PLEN8 | exact SHB9 | exact SZV9 | exact SZP9 | exact AMV8 | exact AMP8
          | exact IHV8 | exact RST8 | exact RIM8 | exact RV18 | exact RVS8 | exact RP18 | exact RPS8 | ].
        intros e2 h11 h12 h13 h14 h15 m10 MU10 WM10 MI10 V10 PB10 ST10 SHB10 SZV10 SZP10.
        change (set_pc (L5.u5_vsA c7 1) (u8_pc (L5.u5_vsA c7 1))) with (L5.u5_vsA c7 2) in V10.
        (* ---- the invariant after the reads; the model's u16 in the machine's bytes ---- *)
        destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 d6 st2 m8 c7) MC8) as (LA8 & LBL8 & errv8 & MO8).
        pose proof MO8 as (_ & REL8 & WF8 & _ & _ & HP8 & _).
        pose proof (L5.u5_simA HPA (ac_pay F) (ac_cfg F) d6 c7 0 REL8 WF8) as (_ & _ & _ & _ & _ & S0').
        pose proof (L5.u5_simA HPA (ac_pay F) (ac_cfg F) d6 c7 1 REL8 WF8) as (_ & _ & _ & _ & _ & S1').
        pose proof (L5.u5_simA HPA (ac_pay F) (ac_cfg F) d6 c7 2 REL8 WF8) as (REL10 & WF10 & K610 & MF610 & DI610 & _).
        change (L5.u5_dsA d6 0) with d6 in S0'.
        rewrite S0', S1' in ESP.
        set (c0 := u8_val (L5.u5_vsA c7 0) P6) in *. set (c1 := u8_val (L5.u5_vsA c7 1) P6) in *.
        assert (C0R : 0 <= c0 < 256) by apply u8_val_range. assert (C1R : 0 <= c1 < 256) by apply u8_val_range.
        assert (EOC : Z.of_N (Z.to_N (c0 + 256 * c1) mod 16385) = (c0 + 256 * c1) mod 16385)
          by (rewrite N2Z.inj_mod, Z2N.id by (clear - C0R C1R; lia); reflexivity).
        rewrite EOC in ESP.
        set (oc := (c0 + 256 * c1) mod 16385) in *.
        assert (OCR : 0 <= oc <= 16384)
          by (subst oc; pose proof (Z.mod_pos_bound (c0 + 256 * c1) 16385 ltac:(clear; lia)) as MB; clear - MB; lia).
        pose proof (L5.u5_vsA_keep c7 2) as (EAR10 & EH10 & _ & EP10 & EL10).
        set (W10 := [(V_A F + 16, V_A F + 24); (ac_sp F - 16, ac_sp F)]) in MU9, MU10.
        assert (MU810 : munch W10 m8 m10) by (eapply munch_trans; [exact MU9| exact MU10]).
        assert (WM810 : wmono psegs m8 m10) by (eapply wmono_trans; [exact WM9| exact WM10]).
        assert (HW10 : Forall (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.VSw F) W10).
        { unfold W10, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.VSw. unfold V_A, A_V_OFF, A_V_SIZE in *.
          constructor; [right; cbn [fst snd]; lia|]. constructor; [left; cbn [fst snd]; lia| constructor]. }
        set (d10 := L5.u5_dsA d6 2) in *. set (c10 := L5.u5_vsA c7 2) in *.
        assert (MC10 : MemInvAc LIBA HPA AI glob_shzA F RNG2 d10 st2 m10 c10).
        { eapply (L5.closeVS5 LIBA HPA AI glob_shzA LRF LRV GSF ACIF ACIB F RNG2 d6 d10 st2 m8 m10 W10 c7 c10
                    LA8 LBL8 errv8 MO8 AOKs MU810 WM810 HW10 MI10 ST10 V10 REL10 WF10 EAR10 EH10);
            pose proof K610 as (KP' & KC' & KF' & KH' & KT' & KA' & KB' & KS' & KN' & _); assumption. }
        pose proof K610 as (_ & _ & _ & KH10 & KT10 & _).
        (* the cells carried from m7 to m10 (the reads write V and the stack only) *)
        assert (DJ10 : forall A n, ac_sp F <= A -> A + n <= 2^47 \/ AddrAU.img_hi <= A ->
                         (A + n <= V_A F \/ V_A F + A_V_SIZE <= A) -> A + n <= ac_sp F - 16 \/ ac_sp F <= A -> disjoint_from W10 A n).
        { intros A n _ _ H1 H2. subst W10. cbn [disjoint_from]. clear - H1 H2. unfold V_A, A_V_OFF, A_V_SIZE in *. repeat split; try exact I; lia. }
        assert (VPV : pv + 112 <= V_A F \/ V_A F + A_V_SIZE <= pv) by (clear - PVFR VFR; unfold V_A, A_V_OFF, A_V_SIZE in *; lia).
        assert (DJW10 : forall A n, (A + n <= V_A F \/ V_A F + A_V_SIZE <= A) -> (A + n <= ac_sp F - 16 \/ ac_sp F <= A) ->
                          disjoint_from W10 A n).
        { intros A n H1 H2. subst W10. cbn [disjoint_from]. clear - H1 H2. unfold V_A, A_V_OFF, A_V_SIZE in *. repeat split; try exact I; lia. }
        assert (CN10 : rw_cells psegs m10 pv [C8 (wz 0)])
          by (eapply rw_cells_transport; [exact CN8| exact MU810| exact WM810| apply DJW10; cbn [cells_size csize Nat.add]; clear - VPV PVS1 ES1; lia]).
        assert (CA10 : rw_cells psegs m10 (pv + 8) [C4 (wz 0)])
          by (eapply rw_cells_transport; [exact CA8| exact MU810| exact WM810| apply DJW10; cbn [cells_size csize Nat.add]; clear - VPV PVS1 ES1; lia]).
        assert (CO10 : rw_cells psegs m10 (pv + 24) [C8 (wz (A2' + 16))])
          by (eapply rw_cells_transport; [exact CO8| exact MU810| exact WM810| apply DJW10; cbn [cells_size csize Nat.add]; clear - VPV PVS1 ES1; lia]).
        assert (CV10 : rw_cells psegs m10 (pv + 32) [C4 ao7])
          by (eapply rw_cells_transport; [exact CV8| exact MU810| exact WM810| apply DJW10; cbn [cells_size csize Nat.add]; clear - VPV PVS1 ES1; lia]).
        assert (SW152_10 : rw_cells psegs m10 (ac_s1 F + 152) [C8 w152]).
        { eapply rw_cells_transport; [| exact MU810| exact WM810| apply DJW10; cbn [cells_size csize Nat.add]; clear - SEP ES1; unfold V_A, A_V_OFF, A_V_SIZE in *; lia].
          eapply rw_cells_transport; [exact SW152| exact MU8| exact WM8|]. subst W8. cbn [disjoint_from cells_size csize Nat.add].
          clear - PVS1. repeat split; try exact I; lia. }
        assert (SW232_10 : rw_cells psegs m10 (ac_s1 F + 232) [C8 w232]).
        { eapply rw_cells_transport; [| exact MU810| exact WM810| apply DJW10; cbn [cells_size csize Nat.add]; clear - SEP ES1; unfold V_A, A_V_OFF, A_V_SIZE in *; lia].
          eapply rw_cells_transport; [exact SW232| exact MU8| exact WM8|]. subst W8. cbn [disjoint_from cells_size csize Nat.add].
          clear - PVS1. repeat split; try exact I; lia. }
        assert (SCO10 : rw_cells psegs m10 AddrAU.d_sc_out [C8 (wz (A2' + 16))]).
        { assert (IDS : AddrAU.img_lo <= AddrAU.d_sc_out /\ AddrAU.d_sc_out + 8 <= AddrAU.img_hi) by (split; unfold Z.le; vm_compute; discriminate).
          eapply rw_cells_transport; [| exact MU810| exact WM810| apply DJW10; cbn [cells_size csize Nat.add]; clear - IDS IFR FRS1 ES1; unfold V_A, A_V_OFF, A_V_SIZE in *; lia].
          eapply rw_cells_transport; [exact SCO7| exact MU8| exact WM8|]. subst W8. cbn [disjoint_from cells_size csize Nat.add].
          clear - IDS IPV IS1 PV0. repeat split; try exact I; lia. }
        assert (SHZ32_10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro psegs m10 (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0]).
        { change (Z.shiftr (pv + 32) 3 + SHB) with (shadow_of (pv + 32)).
          assert (SP32 : shadow_of (pv + 32) = (pv + 32) / 8 + SHB) by apply MA.shadow_of_div.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
          eapply bytes_at_transport; [| exact MU810| apply DJW10; cbn [length]; rewrite SP32; unfold SHB;
                                        clear - PVB PV0 FBK FSZ IHF FR1128 VFR AH AL ALO' LOS' ES1; unfold V_A, A_V_OFF, A_V_SIZE in *; Z.div_mod_to_equations; lia].
          eapply bytes_at_transport; [exact SHZ32| exact MU8|]. subst W8. cbn [disjoint_from length]. rewrite SP32. unfold SHB.
          clear - PVB PV0 PVS1 ES1 S1L4 AH AL ALO' LOS'. Z.div_mod_to_equations. repeat split; try exact I; lia. }
        assert (RS152 : EX.rng RNG2 (ac_s1 F + 152) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        assert (RS232 : EX.rng RNG2 (ac_s1 F + 232) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
        (* ==== target_run+0xc7c: avail_out's address and shadow address parked ; avail_out := oc ; the level / strategy / oc
                arithmetic ; deflateParams(s, level, strategy) ==== *)
        eapply W4.au4_s6 with (F := FR2) (fc := fc2) (S1 := ac_s1 F) (vA := V_A F) (pv := pv) (b0 := b0) (b1 := b1) (c0 := c0) (c1 := c1);
          first [ exact MI10 | exact CV10 | exact SW152_10 | exact SW232_10 | exact SHZ32_10
                | (clear - PV0 PVH PV8 B0R B1R C0R C1R PVS1 PVSH PVSS; lia) | exact RP32 | exact RS152 | exact RS232 | exact RSV32 | idtac ].
        intros m11 w5 w6 w8 y13 y14 E6 E8 E5 MU11 WM11 MI11 SW232_11 SW152_11 CV11. subst w5 w6 w8.
        fold oc in CV11.
        set (W11 := [(ac_s1 F + 232, ac_s1 F + 240); (ac_s1 F + 152, ac_s1 F + 160); (pv + 32, pv + 36)]) in MU11.
        assert (DJW11 : forall A n, A + n <= pv + 32 \/ pv + 36 <= A -> (A + n <= ac_s1 F + 152 \/ ac_s1 F + 240 <= A) ->
                          (A + n <= ac_s1 F + 232 \/ ac_s1 F + 160 <= A) -> disjoint_from W11 A n).
        { intros A n H1 H2 H3. subst W11. cbn [disjoint_from]. clear - H1 H2 H3. repeat split; try exact I; lia. }
        assert (CN11 : rw_cells psegs m11 pv [C8 (wz 0)])
          by (eapply rw_cells_transport; [exact CN10| exact MU11| exact WM11| apply DJW11; cbn [cells_size csize Nat.add]; clear - PVS1; lia]).
        assert (CA11 : rw_cells psegs m11 (pv + 8) [C4 (wz 0)])
          by (eapply rw_cells_transport; [exact CA10| exact MU11| exact WM11| apply DJW11; cbn [cells_size csize Nat.add]; clear - PVS1; lia]).
        assert (CO11 : rw_cells psegs m11 (pv + 24) [C8 (wz (A2' + 16))])
          by (eapply rw_cells_transport; [exact CO10| exact MU11| exact WM11| apply DJW11; cbn [cells_size csize Nat.add]; clear - PVS1; lia]).
        assert (SCO11 : rw_cells psegs m11 AddrAU.d_sc_out [C8 (wz (A2' + 16))]).
        { assert (IDS : AddrAU.img_lo <= AddrAU.d_sc_out /\ AddrAU.d_sc_out + 8 <= AddrAU.img_hi) by (split; unfold Z.le; vm_compute; discriminate).
          eapply rw_cells_transport; [exact SCO10| exact MU11| exact WM11| apply DJW11; cbn [cells_size csize Nat.add]; clear - IDS IPV IS1; lia]. }
        assert (ST11 : stk psegs m11 (ac_lo F) (ac_sp F)).
        { eapply stk_transport_disjoint; [exact ST10| exact MU11| exact WM11|]. subst W11. cbn [disjoint_from].
          clear - PVS1 ES1 PVB ALO'. repeat split; try exact I; lia. }
        destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 d10 st2 m10 c10) MC10) as (LA10 & LBL10 & errv10 & MO10).
        assert (NTH10 : nthN slot (DSt.d_h d10) h_empty = def_e_set4 z ds hnv) by (rewrite KH10; exact NTH6).
        assert (PWS10 : nthN slot (pws c10) 0 = pv) by (subst c10; rewrite L5.u5_pwsA; exact PWS7').
        assert (DI10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d10) by exact (DI610 DI6).
        destruct (CURC F RNG2 d10 st2 m10 m11 c10 LA10 LBL10 errv10 slot z ds (Z.lor hnv DEF_USED) pv (ac_sp F) W11 AOKs MO10 DI10 SLT NTH10 PWS10
                    ltac:(clear - LOS; lia) ltac:(clear; lia) MU11 WM11 MI11) as (MC11 & PR1011).
        { subst W11. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.cur_ivlA.
          constructor; [cbn [fst snd]; split; [clear; lia| right; right; clear - ES1 SPAB'; lia]|].
          constructor; [cbn [fst snd]; split; [clear; lia| right; right; clear - ES1 SPAB'; lia]|].
          constructor; [cbn [fst snd]; split; [clear; lia| left; intros a Ha; right; right; right; clear - Ha; lia]| constructor]. }
        { exists (wz 0), (wz 0), (wz (A2' + 16)), (wz oc). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.zs_curwA.
          rewrite ?Z.add_0_r.
          repeat (first [split; [exact CN11|] | split; [exact CA11|] | split; [exact CO11|] | split; [exact CV11|]]);
          first [exact CN11| exact CA11| exact CO11| exact CV11]. }
        { exact ST11. }
        (* ==== +0xd34: deflateParams(s, level, strategy) (        's Pf/AU_A04_dp.dpar4A: the guards from dsk_blk and Pdef) ==== *)
        destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 d10 st2 m11 c10) MC11) as (LA11 & LBL11 & errv11 & MO11).
        pose proof MO11 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZS11 & _).
        pose proof (MPSd F RNG2 d10 st2 m11 (ex_intro _ c10 MC11)) as PSD11.
        assert (PD11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.Pdef (DSt.d_t d10) z ds)
          by (apply (PSD11 slot); rewrite NTH10; reflexivity).
        assert (BLKds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.dsk_blk ds)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.BlkSiteA.wk_someA slot hnv z ds WK2).
        assert (LVR : -1 <= b0 mod 11 - 1 <= 9) by (pose proof (Z.mod_pos_bound b0 11 ltac:(clear; lia)) as MB; clear - MB; lia).
        assert (STR : 0 <= b1 mod 5 <= 4) by (pose proof (Z.mod_pos_bound b1 5 ltac:(clear; lia)) as MB; clear - MB; lia).
        assert (CUR11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateParams_siteO_r2.zs_curwA m11 (nthN slot (pws c10) 0)
                          (wz 0) (wz 0) (wz (A2' + 16)) (wz oc)).
        { rewrite PWS10. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateParams_siteO_r2.zs_curwA. rewrite ?Z.add_0_r.
          split; [exact CN11|]. split; [exact CA11|]. split; [exact CO11| exact CV11]. }
        rewrite <- PWS10.
        eapply EX.evtF_cut.
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A04_dp.dpar4A AI glob_shzA DPAR F RNG2 d10 st2 m11 c10 slot z ds
                    (Z.lor hnv DEF_USED) (b0 mod 11 - 1) (b1 mod 5) oc (A2' + 16));
            first [ exact AOKs | exact FP2 | exact MC11 | exact DI10 | exact SLT | exact NTH10
                  | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdHdrpApiU.used_set hnv)
                  | exact SCO11 | exact CUR11 | exact SOR7 | exact OCR | exact LVR | exact STR | exact BLKds | exact PD11
                  | exact SZS11 | exact FRM2
                  | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
        cbv beta. intros ms12 PO12.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateParams_siteO_r2.dpar_postA_r2 in PO12.
        rewrite ESP in PO12. cbv beta iota zeta in PO12.
        destruct PO12 as (u0 & u1 & u2 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & u3 & u4 & u5 & u6 & fc12 & m12 & -> & FRM12 & RCR & MC12 & DI12
                          & CUR12 & OLEN & OBY & OUT12 & SO12 & PR1112).
        rewrite PWS10 in *.
        (* CUT3-BEGIN *)
        exact (tail4_pend F RNG d s s0 s3 fc m AOK ES1 S1T c ROOM0 NOK NLE NSK A32 ALO LOS SPAB AB47 SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv z ds d2 st2 RNG2 FPLE2 FR2 pv SLT FP2 b0 b1 S1 SEP S1L4 S18_4 m5 NWs NWv PR15 C360_5 MF05 LA5 LBL5 HP5 cf FSZ FBK F8 KL5 SH60 FR1128 ALO' LOS' SHF jb0 jb2 jb4 BA0 BA2 BA4 SB0 SB17 SB19 FRB SHF0 SEPB SHS1 IFR IS1 FRS1 IMG0 RS208 RS200 RPP RPB W3BAND WSBAND PV0 PV8 PVB PVFR m6 MU6 WM6 SH16_6 SH18_6 PP6 PB6 ds' zr c7 c0 c1 prc pend pbits EPD m7 PR67 LA7 LBL7 errv7 MO7 HP7 NTH6 PSL7 SK7 sj0 w152 w232 SWJ0 SW152 SW232 p2' A2' IN2L' ZB1 SOR7 PVH PVS1 PVSH32 m8 a25 MU8 WM8 SW160_8 SW168_8 PR78 m10 LA8 LBL8 HP8 MF610 OCR MU810 WM810 HW10 DJW10 m11 MU11 WM11 SW232_11 SW152_11 PWS10 DI10 PR1011 LVR STR u0 u1 u2 n1 n2 n3 n4 n5 n6 n7 u3 u4 u5 u6 fc12 m12 FRM12 RCR MC12 DI12 CUR12 OLEN OBY OUT12 SO12 PR1112).
  Qed.

  (**      cut (                     ): a tail of dparams_AU4 as one Section lemma, its statement the context and goal
      printed at the cut (cut down to what the tail and the goal name), so the core's Qed does not re-check it *)
  Lemma skip4 :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : dstate AsanCtrl.aptr zt zobj),
    forall (s0 s3 s9 : bv 64),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : actx_okA F),
    forall (ES1 : eq (ac_s1 F) (ac_sp F)),
    forall (S1T : Z.le (Z.add (ac_s1 F) 536) (ABase.al_top (ac_L F))),
    forall (NOK : Z.lt (d_n_ok d) (d_budget d)),
    forall (NLE : Z.lt (d_n_liberr d) (d_budget d)),
    forall (NSK : Z.lt (d_n_skip d) (d_budget d)),
    forall (A32 : eq (Z.modulo (ac_sp F) 32) 0),
    forall (AOKs : actx_siteA F),
    forall (AL : Z.le 140735332483072 ATOP),
    forall (S1T47 : Z.le (Z.add (ac_s1 F) 536) (Z.pow 2 47)),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (C1 : rw_cells psegs m1 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (PR01 : presFA AI F (fun a : Z => or (winVA F a) (and (not (eq (Z.add (ac_s1 F) 360) 0)) (and (Z.le (Z.add (ac_s1 F) 360) a) (Z.lt a (Z.add (Z.add (ac_s1 F) 360) 8))))) m m1),
    forall (d2 : dstate AsanCtrl.aptr zt zobj),
    forall (st2 : PStateA),
    forall (RNG2 : ExecF.footprint),
    forall (FPLE2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (o0 o1 o2 q6 q7 o3 o4 o5 o6 : bv 64),
    forall (FR2 : bvmap 5 (bv 64)),
    forall (fc2 : bv 32),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (FRM2 : frm0 fc2),
    forall (WRES : eq pv 0),
    forall (FP2 : fpA F RNG2),
    forall (hw3 : bv 64),
    let P : list (bv 8) := to_bytes (DSt.d_prog d2) in
    let b1 : Z := u8_val (L5.u5_vsA c2 1) P in
    forall (S1 : eq (fst (A_hsiteS.u8DA (L5.u5_dsA d2 1))) b1),
    forall (a2' v11 v12 v13 v14 v15 : bv 64),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (MI5 : mem_inv psegs m5),
    forall (MC5 : MemInvAc (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNG2 (L5.u5_dsA d2 2) st2 m5 (L5.u5_vsA c2 2)),
    forall (PSL5 : pslotsA F m5),
    forall (PSC5 : pscratchA F m5),
    forall (PR15 : presFA AI F (WD.hnWinA F (Z.add (ac_s1 F) 504)) m1 m5),
    forall (C360_5 : rw_cells psegs m5 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (DI5 : dinv (L5.u5_dsA d2 2)),
    forall (MF05 : K25.mf (Z.add 6 0) d (L5.u5_dsA d2 2)),
    forall (S200 : rw_cells psegs m5 (Z.add (ac_s1 F) 200) (cons (C8 (Z_to_bv 64 (Z.add (ac_fr F) 144))) nil)),
    forall (S208 : rw_cells psegs m5 (Z.add (ac_s1 F) 208) (cons (C8 (Z_to_bv 64 (Z.add (ac_fr F) 128))) nil)),
    forall (S424 : rw_cells psegs m5 (Z.add (ac_s1 F) 424) (cons (C8 (Z_to_bv 64 SF.A_SCO_BASE)) nil)),
    forall (LA5 LBL5 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (HP5 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA5 LBL5))) (ac_fk F)) m5),
    forall (A2 : Z),
    forall (SCO5 : rw_cells psegs m5 AddrAU.d_sc_out (cons (C8 (Z_to_bv 64 (Z.add A2 16))) nil)),
    forall (cf : Z),
    forall (FSZ : Z.le 1128 (BA.AF.fk_fsize cf)),
    forall (FBK : or (and (Z.le 6533120 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) 2147446784)) (and (Z.le 17594333495296 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) ATOP))),
    forall (FR1128 : Z.le (Z.add (ac_fr F) 1128) ATOP),
    forall (ALO' : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS' : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SPAB' : Z.le (Z.add (ac_sp F) 536) (ac_ab F)),
    forall (AB47' : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (SHF : eq (shadow_of (ac_fr F)) (Z.add (Z.div (ac_fr F) 8) SHB)),
    forall (jb0 jb1 jb2 jb3 jb4 : list (bv 8)),
    forall (BA0 : rw_cells psegs m5 (Z.add (ac_fr F) 32) (cons (CB 96 jb0) nil)),
    forall (BAP : rw_cells psegs m5 (Z.add (ac_fr F) 128) (cons (C4 (le_bytes_to_word jb1)) nil)),
    forall (BA2 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 100) (cons (CB 12 jb2) nil)),
    forall (BAB : rw_cells psegs m5 (Z.add (ac_fr F) 144) (cons (C4 (le_bytes_to_word jb3)) nil)),
    forall (BA4 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 116) (cons (CB 332 jb4) nil)),
    forall (SB0 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 4) (firstn 12 ASpFrame.fkband_cells)),
    forall (SB16 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 16) (cons (Cells.C1 (Z_to_bv 8 248)) nil)),
    forall (SB17 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 17) (firstn 1 (skipn 13 ASpFrame.fkband_cells))),
    forall (SB18 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 18) (cons (Cells.C1 (Z_to_bv 8 248)) nil)),
    forall (SB19 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 19) (skipn 15 ASpFrame.fkband_cells)),
    let hnz : Z := bv_unsigned hw3 in
    forall (HC5' : rw_cells psegs m5 (Z.add (ac_s1 F) 504) (cons (C8 (Z_to_bv 64 hnz)) nil)),
    forall (HNZR : and (Z.le 0 hnz) (Z.lt hnz (Z.pow 2 64))),
    forall (FRB : and (Z.le 0 (ac_fr F)) (Z.le (Z.add (ac_fr F) 2048) ATOP)),
    forall (SHF0 : Z.le 0 (shadow_of (ac_fr F))),
    forall (SEPB : or (Z.le (Z.add (shadow_of (ac_fr F)) 60) (Z.add (ac_fr F) 32)) (Z.le (Z.add (ac_fr F) 480) (Z.add (shadow_of (ac_fr F)) 4))),
    forall (SHS1 : Z.le (Z.add (shadow_of (ac_fr F)) 24) (ac_s1 F)),
    forall (ISH : Z.le 6533120 (shadow_of (ac_fr F))),
    forall (IFR : Z.le 6533120 (ac_fr F)),
    forall (IS1 : Z.le 6533120 (ac_s1 F)),
    forall (FRS1 : Z.le (Z.add (ac_fr F) 480) (ac_s1 F)),
    forall (IMG0 : Z.le 0 6533120),
    forall (SOR : and (Z.le 0 (Z.add A2 16)) (Z.lt (Z.add A2 16) (Z.pow 2 64))),
    forall (RS208 : EX.rng RNG2 (Z.add (ac_s1 F) 208) 8),
    forall (RS200 : EX.rng RNG2 (Z.add (ac_s1 F) 200) 8),
    forall (RS424 : EX.rng RNG2 (Z.add (ac_s1 F) 424) 8),
    forall (RS504 : EX.rng RNG2 (Z.add (ac_s1 F) 504) 8),
    forall (RS360 : EX.rng RNG2 (Z.add (ac_s1 F) 360) 8),
    forall (RPP : EX.rng RNG2 (Z.add (ac_fr F) 128) 4),
    forall (RPB : EX.rng RNG2 (Z.add (ac_fr F) 144) 4),
    forall (RSH16 : EX.rng RNG2 (Z.add (shadow_of (ac_fr F)) 16) 1),
    forall (RSH18 : EX.rng RNG2 (Z.add (shadow_of (ac_fr F)) 18) 1),
    forall (RSCO : EX.rng RNG2 AddrAU.d_sc_out 8),
    forall (W3BAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil))))),
    forall (WSBAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) nil))),
    ExecF.evtF psegs RNG2 (fun ms' : machine_state => ImplA.implMDA RNG2 (ret DSL_SKIP (L5.u5_dsA d2 2)) st2 (fun (r : prod Z (dstate AsanCtrl.aptr zt zobj)) (s' : PStateA) (RNG' : ExecF.footprint) (ms'0 : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 4) (fst r) (snd r)) s' (fun (r0 : prod unit (dstate AsanCtrl.aptr zt zobj)) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'1 : machine_state) => and (AFpZone.fpk (ac_L F) RNG RNG'0) (arm_postA (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F 4 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) s0 r0 s'0 RNG'0 ms'1)) ms'0) ms') (MS (mkR a2' (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) o0 o1 o2 s0 (Z_to_bv 64 (ac_s1 F)) (Z_to_bv 64 (u8_val (L5.u5_vsA c2 1) P)) v11 v12 v13 v14 v15 q6 q7 (Z_to_bv 64 pv) s3 (Z_to_bv 64 (Z.add (V_A F) 192)) (Z_to_bv 64 (Z.add (ac_fr F) 160)) (Z_to_bv 64 (u8_val (L5.u5_vsA c2 0) P)) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 1) s9 (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (Z.add (V_A F) 576)) o3 o4 o5 o6) FR2 (ret_pc (Z_to_bv 64 W4.AU4_RET_U8B)) fc2 None m5 (seg_rom psegs)).
  Proof.
    intros F RNG d s0 s3 s9 fc m AOK ES1 S1T NOK NLE NSK A32 AOKs AL S1T47 m1 C1 PR01 d2 st2 RNG2 FPLE2 o0 o1 o2 q6 q7 o3 o4 o5 o6 FR2 fc2 c2 pv FRM2 WRES FP2 hw3 P b1 S1 a2' v11 v12 v13 v14 v15 m5 MI5 MC5 PSL5 PSC5 PR15 C360_5 DI5 MF05 S200 S208 S424 LA5 LBL5 HP5 A2 SCO5 cf FSZ FBK FR1128 ALO' LOS' SPAB' AB47' SHF jb0 jb1 jb2 jb3 jb4 BA0 BAP BA2 BAB BA4 SB0 SB16 SB17 SB18 SB19 hnz HC5' HNZR FRB SHF0 SEPB SHS1 ISH IFR IS1 FRS1 IMG0 SOR RS208 RS200 RS424 RS504 RS360 RPP RPB RSH16 RSH18 RSCO W3BAND WSBAND.
      rename WRES into PV0. subst pv.
      eapply W4.au4_s3 with (F := FR2) (fc := fc2) (S1 := ac_s1 F) (vA := V_A F) (SH := shadow_of (ac_fr F))
                            (PP := ac_fr F + 128) (PB := ac_fr F + 144) (pv := 0) (sout := A2 + 16) (hnv := hnz);
        first [ exact MI5 | exact S208 | exact S200 | exact BAP | exact BAB | exact SB16 | exact SB18 | exact S424
              | exact SCO5 | exact HC5'
              | (clear - SHF0 SHS1 SEPB ISH IFR IS1 FRS1 SOR HNZR FRB AL ES1 S1T47 AB47' SPAB' LOS' ALO'; lia)
              | exact RS208 | exact RS200 | exact RPP | exact RPB | exact RSH16 | exact RSH18 | exact RS424 | exact RSCO | exact RS504 | idtac ].
      + (* the skip: pv = 0 *)
        intros m6 y10 _ MU6 WM6 MI6 SH16_6 SH18_6 PP6 PB6.
        assert (C360_6 : rw_cells psegs m6 (ac_s1 F + 360) [C8 (wz (Z.of_N 4))]).
        { eapply rw_cells_transport; [exact C360_5| exact MU6| exact WM6|]. cbn [disjoint_from cells_size csize Nat.add].
          clear - SEPB SHS1 FRS1 SHF0. repeat split; try exact I; lia. }
        eapply W4.au4_skip with (F := FR2) (fc := fc2) (S1 := ac_s1 F) (vA := V_A F) (SH := shadow_of (ac_fr F));
          first [ exact MI6 | exact C360_6 | exact SH16_6 | exact SH18_6
                | (clear - SHF0 SHS1 SEPB ISH IFR IS1 FRS1 FRB AL ES1 S1T47 AB47' SPAB' LOS' ALO'; lia)
                | exact RS360 | exact RSH16 | exact RSH18 | idtac ].
        intros m7 y10' MU7 WM7 MI7 SH16_7 SH18_7 C360_7.
        apply EX.evtF_done. cbv beta iota.
        apply HS.implMDA_retD'. cbv beta. cbn [fst snd].
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.DSL_SKIP with 2.
        replace (wz W4.AU_TAIL_CLAMP) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP)
          by (apply bv_eq; vm_compute; reflexivity).
        (* the frame at m7 *)
        assert (MC7 : MemInvAc LIBA HPA AI glob_shzA F RNG2 (L5.u5_dsA d2 2) st2 m7 (L5.u5_vsA c2 2)).
        { eapply (BA.minvc_bandA LIBA HPA AI glob_shzA LRF GSF); [| exact AOKs| exact MU7| exact WM7| exact WSBAND| exact MI7].
          eapply (BA.minvc_bandA LIBA HPA AI glob_shzA LRF GSF); [exact MC5| exact AOKs| exact MU6| exact WM6| exact W3BAND| exact MI6]. }
        assert (PSL7 : pslotsA F m7).
        { eapply (pslotsA_band4 F m6 m7 _ AOKs ES1 MU7 WM7 WSBAND). exact (pslotsA_band4 F m5 m6 _ AOKs ES1 MU6 WM6 W3BAND PSL5). }
        assert (MU57 : munch [(shadow_of (ac_fr F) + 16, shadow_of (ac_fr F) + 17); (ac_fr F + 128, ac_fr F + 128 + 4);
                              (shadow_of (ac_fr F) + 18, shadow_of (ac_fr F) + 19); (ac_fr F + 144, ac_fr F + 144 + 4)] m5 m7).
        { eapply munch_trans; [exact MU6|]. eapply munch_weaken; [apply sub_fp_2_4| exact MU7]. }
        assert (WM57 : wmono psegs m5 m7) by (eapply wmono_trans; [exact WM6| exact WM7]).
        assert (SK7 : A2P.scrkA F m7).
        { eapply (A2P.scrkA_munchA F m5 m7 _ (A2P.scrkA_of_pscratchA F m5 PSC5) MU57 WM57); [lia| rewrite ES1; clear - A32; Z.div_mod_to_equations; lia| |].
          - cbn [disjoint_from]. clear - SEPB SHS1 FRS1 SHF0. repeat split; try exact I; lia.
          - cbn [disjoint_from]. rewrite (MA.shadow_of_div (ac_s1 F)). rewrite SHF. unfold SHB.
            clear - FBK FSZ FRB FR1128 ALO' LOS' ES1 AL S1T47 IMG0. Z.div_mod_to_equations. repeat split; try exact I; lia. }
        assert (BAND7 : exists j, rw_cells psegs m7 (ac_fr F + 32) [CB 448 j]).
        { eapply (band_join4 m7 (ac_fr F + 32) jb0 (C4 (wz 0)) jb2 (C4 (wz 0)) jb4); [reflexivity| reflexivity| | | | |].
          - eapply rw_cells_transport; [exact BA0| exact MU57| exact WM57|]. cbn [disjoint_from cells_size csize Nat.add].
            clear - SEPB; repeat split; try exact I; lia.
          - replace (ac_fr F + 32 + 96) with (ac_fr F + 128) by lia.
            eapply rw_cells_transport; [exact PP6| exact MU7| exact WM7|]. cbn [disjoint_from cells_size csize Nat.add].
            clear - SEPB; repeat split; try exact I; lia.
          - eapply rw_cells_transport; [exact BA2| exact MU57| exact WM57|]. cbn [disjoint_from cells_size csize Nat.add].
            clear - SEPB; repeat split; try exact I; lia.
          - replace (ac_fr F + 32 + 112) with (ac_fr F + 144) by lia.
            eapply rw_cells_transport; [exact PB6| exact MU7| exact WM7|]. cbn [disjoint_from cells_size csize Nat.add].
            clear - SEPB; repeat split; try exact I; lia.
          - eapply rw_cells_transport; [exact BA4| exact MU57| exact WM57|]. cbn [disjoint_from cells_size csize Nat.add].
            clear - SEPB; repeat split; try exact I; lia. }
        assert (E248 : Z_to_bv 8 (-8) = Z_to_bv 8 248) by (apply bv_eq; vm_compute; reflexivity).
        rewrite E248 in SH16_7, SH18_7.
        assert (SHB7 : rw_cells psegs m7 (shadow_of (ac_fr F) + 4) SF.fkband_cells).
        { apply shband_join4; [| exact SH16_7| | exact SH18_7|].
          - eapply rw_cells_transport; [exact SB0| exact MU57| exact WM57|].
            change (cells_size (firstn 12 SF.fkband_cells)) with 12%nat. cbn [disjoint_from]. clear - SEPB; repeat split; try exact I; lia.
          - eapply rw_cells_transport; [exact SB17| exact MU57| exact WM57|].
            change (cells_size (firstn 1 (skipn 13 SF.fkband_cells))) with 1%nat. cbn [disjoint_from]. clear - SEPB; repeat split; try exact I; lia.
          - eapply rw_cells_transport; [exact SB19| exact MU57| exact WM57|].
            change (cells_size (skipn 15 SF.fkband_cells)) with 41%nat. cbn [disjoint_from]. clear - SEPB; repeat split; try exact I; lia. }
        pose proof (pscratchA_of4 F m7 SK7 BAND7 SHB7) as PSC7.
        (* the arm window from the entry: the two stores, want_def, the reads (all in winArmA), then the band (winArmShA) *)
        assert (PRA5 : presFA AI F (BA.winArmShA F) m m5).
        { eapply (LF.presFA_trans AI).
          - eapply (LF.presFA_widen AI F); [| exact PR01].
            intros x [X|[_ X]]; [left; left; exact X| left; right; right; right; left; unfold SF.A_SCR3; lia].
          - eapply (LF.presFA_widen AI F); [| exact PR15].
            intros x [X|[_ X]]; [left; left; exact X| left; right; right; right; right; left; unfold SF.A_SCR4; lia]. }
        assert (PRA7 : presFA AI F (winArmA F) m m7).
        { apply (BA.presFA_band_closeA AI F m m7 AOKs).
          eapply (LF.presFA_trans AI); [exact PRA5|].
          eapply (LF.presFA_trans AI);
            [exact (BA.presFA_bandA AI F RNG2 st2 LA5 LBL5 m5 m5 m6 _ HP5 AOKs MU6 WM6 W3BAND)|].
          exact (BA.presFA_bandA AI F RNG2 st2 LA5 LBL5 m5 m6 m7 _ HP5 AOKs MU7 WM7 WSBAND). }
        eapply (acct_exit4 F RNG RNG2 d (L5.u5_dsA d2 2) m m7 st2 (L5.u5_vsA c2 2) 2 2); [lia| reflexivity| exact FPLE2|].
        unfold AP.acct_preA.
        refine (conj AOK (conj ES1 (conj S1T (conj FP2 (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC7 (conj PSL7 (conj PSC7
                  (conj PRA7 (conj DI5 (conj _ FRM2))))))))))))))); [lia| cbn; lia|].
        eapply (K25.mf_arm_frame (6 + 0)); [exact MF05| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia].
  Qed.

  (**      cut (                     ): a tail of dparams_AU4 as one Section lemma, its statement the context and goal
      printed at the cut (cut down to what the tail and the goal name), so the core's Qed does not re-check it *)
  Lemma tail4_some :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : dstate AsanCtrl.aptr zt zobj),
    forall (s : PStateA),
    forall (s0 s3 s9 : bv 64),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : actx_okA F),
    forall (ES1 : eq (ac_s1 F) (ac_sp F)),
    forall (S1T : Z.le (Z.add (ac_s1 F) 536) (ABase.al_top (ac_L F))),
    forall (c : vmc),
    forall (ROOM0 : arm_room d),
    forall (PRG : Z.lt 0 (zlength (d_prog d))),
    forall (NOK : Z.lt (d_n_ok d) (d_budget d)),
    forall (NLE : Z.lt (d_n_liberr d) (d_budget d)),
    forall (NSK : Z.lt (d_n_skip d) (d_budget d)),
    forall (A32 : eq (Z.modulo (ac_sp F) 32) 0),
    forall (ALO : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SPAB : Z.le (Z.add (ac_sp F) 536) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (SMF3x : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (AOKs : actx_siteA F),
    forall (AL : Z.le 140735332483072 ATOP),
    forall (AH : Z.le ATOP 140737479966720),
    forall (V : VAT psegs m (V_A F) c),
    forall (S1T47 : Z.le (Z.add (ac_s1 F) 536) (Z.pow 2 47)),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (C1 : rw_cells psegs m1 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (PR01 : presFA AI F (fun a : Z => or (winVA F a) (and (not (eq (Z.add (ac_s1 F) 360) 0)) (and (Z.le (Z.add (ac_s1 F) 360) a) (Z.lt a (Z.add (Z.add (ac_s1 F) 360) 8))))) m m1),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ds : deflate_state),
    forall (d2 : dstate AsanCtrl.aptr zt zobj),
    forall (st2 : PStateA),
    forall (RNG2 : ExecF.footprint),
    forall (FPLE2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (o0 o1 o2 q6 q7 o3 o4 o5 o6 : bv 64),
    forall (FR2 : bvmap 5 (bv 64)),
    forall (fc2 : bv 32),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (FRM2 : frm0 fc2),
    forall (WRES : and (and (Z.lt 0 pv) (Z.lt pv (Z.pow 2 64))) (and (N.lt slot 16) (and (and (Z.le 0 hnv) (Z.lt hnv (Z.pow 2 64))) (and (eq (nthN slot (d_h d2) h_empty) {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}) (eq (nthN slot (pws c2) 0) pv))))),
    forall (WK2 : BlkKeepC.WK (fst (pair (Some (pair (pair (pair slot hnv) z) ds)) d2))),
    forall (FP2 : fpA F RNG2),
    forall (FSTK2 : ExecF.rng RNG2 (ac_lo F) (Z.sub (ABase.al_top (ac_L F)) (ac_lo F))),
    forall (hw3 : bv 64),
    forall (HW3 : eq hw3 (Z_to_bv 64 hnv)),
    let P : list (bv 8) := to_bytes (DSt.d_prog d2) in
    let b0 : Z := u8_val (L5.u5_vsA c2 0) P in
    let b1 : Z := u8_val (L5.u5_vsA c2 1) P in
    forall (S1 : eq (fst (A_hsiteS.u8DA (L5.u5_dsA d2 1))) b1),
    forall (B0R : and (Z.le 0 b0) (Z.lt b0 256)),
    forall (B1R : and (Z.le 0 b1) (Z.lt b1 256)),
    forall (SEP : Z.le (Z.add (Z.add (ac_fr F) 480) 648) (ac_s1 F)),
    forall (S1L4 : Z.le 0 (ac_s1 F)),
    forall (S18_4 : eq (Z.modulo (ac_s1 F) 8) 0),
    forall (LO16 : Z.le (Z.add (ac_lo F) 16) (ac_sp F)),
    forall (VSEP : Z.le (Z.add (V_A F) VSIZE) (Z.sub (ac_sp F) 16)),
    forall (a2' v11 v12 v13 v14 v15 : bv 64),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (MI5 : mem_inv psegs m5),
    forall (KH : eq (d_h (L5.u5_dsA d2 2)) (d_h d2)),
    forall (MC5 : MemInvAc (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNG2 (L5.u5_dsA d2 2) st2 m5 (L5.u5_vsA c2 2)),
    forall (NWs : forall (a : Z) (_ : and (Z.le (ac_s1 F) a) (Z.lt a (Z.add (ac_s1 F) 536))), not (winVA F a)),
    forall (NWv : forall (a : Z) (_ : and (Z.le (Z.add (ac_fr F) 32) a) (Z.lt a (Z.add (ac_fr F) 480))), not (winVA F a)),
    forall (PSL5 : pslotsA F m5),
    forall (PSC5 : pscratchA F m5),
    forall (PR15 : presFA AI F (WD.hnWinA F (Z.add (ac_s1 F) 504)) m1 m5),
    forall (C360_5 : rw_cells psegs m5 (Z.add (ac_s1 F) 360) (cons (C8 (Z_to_bv 64 (Z.of_N 4))) nil)),
    forall (DI5 : dinv (L5.u5_dsA d2 2)),
    forall (MF05 : K25.mf (Z.add 6 0) d (L5.u5_dsA d2 2)),
    forall (S200 : rw_cells psegs m5 (Z.add (ac_s1 F) 200) (cons (C8 (Z_to_bv 64 (Z.add (ac_fr F) 144))) nil)),
    forall (S208 : rw_cells psegs m5 (Z.add (ac_s1 F) 208) (cons (C8 (Z_to_bv 64 (Z.add (ac_fr F) 128))) nil)),
    forall (S424 : rw_cells psegs m5 (Z.add (ac_s1 F) 424) (cons (C8 (Z_to_bv 64 SF.A_SCO_BASE)) nil)),
    forall (LA5 LBL5 : list (prod (prod AsanCtrl.aptr Z) Z)),
    forall (errv5 : bv 64),
    forall (MO5 : MA.MemInvAo (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F RNG2 (L5.u5_dsA d2 2) st2 m5 (L5.u5_vsA c2 2) LA5 LBL5 errv5),
    forall (HP5 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (app (map to_ablock (app (ac_lb F) (app LA5 LBL5))) (ac_fk F)) m5),
    forall (A2 : Z),
    forall (SCO5 : rw_cells psegs m5 AddrAU.d_sc_out (cons (C8 (Z_to_bv 64 (Z.add A2 16))) nil)),
    forall (cf : Z),
    forall (FSZ : Z.le 1128 (BA.AF.fk_fsize cf)),
    forall (FBK : or (and (Z.le 6533120 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) 2147446784)) (and (Z.le 17594333495296 (ac_fr F)) (Z.le (Z.add (ac_fr F) (BA.AF.fk_fsize cf)) ATOP))),
    forall (F8 : eq (ac_fr F) (Z.mul 8 (Z.div (ac_fr F) 8))),
    forall (KL5 : Z.lt 2147446784 (Z.add (shadow_of (ac_fr F)) 4)),
    forall (SH60 : Z.le (Z.add (shadow_of (ac_fr F)) 60) 17594333495296),
    forall (IHF : Z.le 6533120 (ac_fr F)),
    forall (FR1128 : Z.le (Z.add (ac_fr F) 1128) ATOP),
    forall (ALO' : Z.le (Z.add ATOP 4096) (ac_lo F)),
    forall (LOS' : Z.le (Z.add (ac_lo F) 131072) (ac_sp F)),
    forall (SPAB' : Z.le (Z.add (ac_sp F) 536) (ac_ab F)),
    forall (AB47' : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (SHF : eq (shadow_of (ac_fr F)) (Z.add (Z.div (ac_fr F) 8) SHB)),
    forall (jb0 jb1 jb2 jb3 jb4 : list (bv 8)),
    forall (BA0 : rw_cells psegs m5 (Z.add (ac_fr F) 32) (cons (CB 96 jb0) nil)),
    forall (BAP : rw_cells psegs m5 (Z.add (ac_fr F) 128) (cons (C4 (le_bytes_to_word jb1)) nil)),
    forall (BA2 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 100) (cons (CB 12 jb2) nil)),
    forall (BAB : rw_cells psegs m5 (Z.add (ac_fr F) 144) (cons (C4 (le_bytes_to_word jb3)) nil)),
    forall (BA4 : rw_cells psegs m5 (Z.add (Z.add (ac_fr F) 32) 116) (cons (CB 332 jb4) nil)),
    forall (SB0 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 4) (firstn 12 ASpFrame.fkband_cells)),
    forall (SB16 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 16) (cons (Cells.C1 (Z_to_bv 8 248)) nil)),
    forall (SB17 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 17) (firstn 1 (skipn 13 ASpFrame.fkband_cells))),
    forall (SB18 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 18) (cons (Cells.C1 (Z_to_bv 8 248)) nil)),
    forall (SB19 : rw_cells psegs m5 (Z.add (shadow_of (ac_fr F)) 19) (skipn 15 ASpFrame.fkband_cells)),
    forall (TOK : eq (zt_out_ok (DSt.d_t (L5.u5_dsA d2 2))) true),
    let hnz : Z := bv_unsigned hw3 in
    forall (HC5' : rw_cells psegs m5 (Z.add (ac_s1 F) 504) (cons (C8 (Z_to_bv 64 hnz)) nil)),
    forall (IMGB : Z.lt 6533120 2147450880),
    forall (FRB : and (Z.le 0 (ac_fr F)) (Z.le (Z.add (ac_fr F) 2048) ATOP)),
    forall (SHF0 : Z.le 0 (shadow_of (ac_fr F))),
    forall (SEPB : or (Z.le (Z.add (shadow_of (ac_fr F)) 60) (Z.add (ac_fr F) 32)) (Z.le (Z.add (ac_fr F) 480) (Z.add (shadow_of (ac_fr F)) 4))),
    forall (SHS1 : Z.le (Z.add (shadow_of (ac_fr F)) 24) (ac_s1 F)),
    forall (ISH : Z.le 6533120 (shadow_of (ac_fr F))),
    forall (IFR : Z.le 6533120 (ac_fr F)),
    forall (IS1 : Z.le 6533120 (ac_s1 F)),
    forall (FRS1 : Z.le (Z.add (ac_fr F) 480) (ac_s1 F)),
    forall (IMG0 : Z.le 0 6533120),
    forall (SOR : and (Z.le 0 (Z.add A2 16)) (Z.lt (Z.add A2 16) (Z.pow 2 64))),
    forall (SONZ : not (eq (Z.add A2 16) 0)),
    forall (RS208 : EX.rng RNG2 (Z.add (ac_s1 F) 208) 8),
    forall (RS200 : EX.rng RNG2 (Z.add (ac_s1 F) 200) 8),
    forall (RS424 : EX.rng RNG2 (Z.add (ac_s1 F) 424) 8),
    forall (RS504 : EX.rng RNG2 (Z.add (ac_s1 F) 504) 8),
    forall (RPP : EX.rng RNG2 (Z.add (ac_fr F) 128) 4),
    forall (RPB : EX.rng RNG2 (Z.add (ac_fr F) 144) 4),
    forall (RSH16 : EX.rng RNG2 (Z.add (shadow_of (ac_fr F)) 16) 1),
    forall (RSH18 : EX.rng RNG2 (Z.add (shadow_of (ac_fr F)) 18) 1),
    forall (RSCO : EX.rng RNG2 AddrAU.d_sc_out 8),
    forall (W3BAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (ac_fr F) 128) (Z.add (Z.add (ac_fr F) 128) 4)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) (cons (pair (Z.add (ac_fr F) 144) (Z.add (Z.add (ac_fr F) 144) 4)) nil))))),
    forall (WSBAND : BA.bandA F (cons (pair (Z.add (shadow_of (ac_fr F)) 16) (Z.add (shadow_of (ac_fr F)) 17)) (cons (pair (Z.add (shadow_of (ac_fr F)) 18) (Z.add (shadow_of (ac_fr F)) 19)) nil))),
    ExecF.evtF psegs RNG2 (fun ms' : machine_state => ImplA.implMDA RNG2 ((if negb (zt_out_ok (DSt.d_t (L5.u5_dsA d2 2))) then ret DSL_SKIP else bindD (ZArmsGen.hstore slot K_DEF (ZO_def z ds) (Z.lor hnv DEF_USED)) (fun _ : unit => bindD (dsl_bounded Lz SC_OUT) (fun oc : N => bindD (ZArmsGen.hd_get (ds_gzhead ds)) (fun gzh : GzHeader.gz_header => let 'pair ds' zr := DeflateGz.deflateParams_pm gzh ds {| zc_input := nil; zc_avail_out := Z.of_N oc; zc_strm := z |} (Z.sub (Z.modulo b0 11) 1) (Z.modulo b1 5) in let 'pair (pair _ pending) bits := DeflateApi2.deflatePending14_m ds' in bindD (ZArmsGen.hstore slot K_DEF (ZO_def (zr_strm zr) ds') (Z.lor hnv DEF_USED)) (fun _ : unit => bindD (znote psa_so set_so_psa (app (DslBytes.s "def_params lvl=") (app (sdecZ (Z.sub (Z.modulo b0 11) 1)) (app (DslBytes.s " st=") (app (sdecZ (Z.modulo b1 5)) (app (DslBytes.s " rc=") (app (sdecZ (zr_rc zr)) (app (DslBytes.s " pend=") (app (udecZ pending) (app (DslBytes.s " bits=") (app (sdecZ bits) nl))))))))))) (fun _ : unit => bindD match zr_output zr with | nil => ret tt | cons z1 l => zreport psa_so set_so_psa (DslBytes.s "  out") (zr_rc zr) (cons z1 l) end (fun _ : unit => bindD (ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr)) (fun _ : unit => ret (ZArmsD.rc_okZ (zr_rc zr)))))))))) (L5.u5_dsA d2 2)) st2 (fun (r : prod Z (dstate AsanCtrl.aptr zt zobj)) (s' : PStateA) (RNG' : ExecF.footprint) (ms'0 : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 4) (fst r) (snd r)) s' (fun (r0 : prod unit (dstate AsanCtrl.aptr zt zobj)) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'1 : machine_state) => and (AFpZone.fpk (ac_L F) RNG RNG'0) (arm_postA (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA F 4 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) s0 r0 s'0 RNG'0 ms'1)) ms'0) ms') (MS (mkR a2' (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) o0 o1 o2 s0 (Z_to_bv 64 (ac_s1 F)) (Z_to_bv 64 (u8_val (L5.u5_vsA c2 1) P)) v11 v12 v13 v14 v15 q6 q7 (Z_to_bv 64 pv) s3 (Z_to_bv 64 (Z.add (V_A F) 192)) (Z_to_bv 64 (Z.add (ac_fr F) 160)) (Z_to_bv 64 (u8_val (L5.u5_vsA c2 0) P)) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 1) s9 (Z_to_bv 64 (V_A F)) (Z_to_bv 64 (Z.add (V_A F) 576)) o3 o4 o5 o6) FR2 (ret_pc (Z_to_bv 64 W4.AU4_RET_U8B)) fc2 None m5 (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 s3 s9 fc m AOK ES1 S1T c ROOM0 PRG NOK NLE NSK A32 ALO LOS SPAB AB47 SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv z ds d2 st2 RNG2 FPLE2 o0 o1 o2 q6 q7 o3 o4 o5 o6 FR2 fc2 c2 pv FRM2 WRES WK2 FP2 FSTK2 hw3 HW3 P b0 b1 S1 B0R B1R SEP S1L4 S18_4 LO16 VSEP a2' v11 v12 v13 v14 v15 m5 MI5 KH MC5 NWs NWv PSL5 PSC5 PR15 C360_5 DI5 MF05 S200 S208 S424 LA5 LBL5 errv5 MO5 HP5 A2 SCO5 cf FSZ FBK F8 KL5 SH60 IHF FR1128 ALO' LOS' SPAB' AB47' SHF jb0 jb1 jb2 jb3 jb4 BA0 BAP BA2 BAB BA4 SB0 SB16 SB17 SB18 SB19 TOK hnz HC5' IMGB FRB SHF0 SEPB SHS1 ISH IFR IS1 FRS1 IMG0 SOR SONZ RS208 RS200 RS424 RS504 RPP RPB RSH16 RSH18 RSCO W3BAND WSBAND.
      destruct WRES as (PVP & SLT & HNR & NTH2 & PWS2). cbv beta iota in HW3. subst hw3.
      assert (EHZ : hnz = hnv).
      { subst hnz. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z.mod_small. exact HNR. }
      rewrite EHZ in HC5'.
      assert (NTH5 : nthN slot (DSt.d_h (L5.u5_dsA d2 2)) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |})
        by (rewrite KH; exact NTH2).
      assert (PWS5 : nthN slot (pws (L5.u5_vsA c2 2)) 0 = pv) by (rewrite L5.u5_pwsA; exact PWS2).
      destruct (strm4 F RNG2 _ st2 m5 _ LA5 LBL5 errv5 slot z ds hnv AOKs MO5 SLT NTH5)
        as (PV0 & PV8 & PVB & CUR5 & SHS5 & RPV & RPVS & PVFR & VFR).
      rewrite PWS5 in PV0, PV8, PVB, CUR5, SHS5, RPV, RPVS, PVFR.
      eapply W4.au4_s3 with (F := FR2) (fc := fc2) (S1 := ac_s1 F) (vA := V_A F) (SH := shadow_of (ac_fr F))
                            (PP := ac_fr F + 128) (PB := ac_fr F + 144) (pv := pv) (sout := A2 + 16) (hnv := hnv);
        first [ exact MI5 | exact S208 | exact S200 | exact BAP | exact BAB | exact SB16 | exact SB18 | exact S424
              | exact SCO5 | exact HC5'
              | (clear - SHF0 SHS1 SEPB ISH IFR IS1 FRS1 SOR HNR PVP FRB AL ES1 S1T47 AB47' SPAB' LOS' ALO'; lia)
              | exact RS208 | exact RS200 | exact RPP | exact RPB | exact RSH16 | exact RSH18 | exact RS424 | exact RSCO | exact RS504 | idtac ].
      + (* the skip is impossible: s and sc_out are both there *)
        intros m6 y10 [PZ|SZ]; exfalso; [clear - PZ PVP; lia| clear - SZ SONZ; lia].
      + intros m6 _ _ MU6 WM6 MI6 SH16_6 SH18_6 PP6 PB6.
        assert (MC6 : MemInvAc LIBA HPA AI glob_shzA F RNG2 (L5.u5_dsA d2 2) st2 m6 (L5.u5_vsA c2 2))
          by (eapply (BA.minvc_bandA LIBA HPA AI glob_shzA LRF GSF); [exact MC5| exact AOKs| exact MU6| exact WM6| exact W3BAND| exact MI6]).
        pose proof (pslotsA_band4 F m5 m6 _ AOKs ES1 MU6 WM6 W3BAND PSL5) as PSL6.
        (* ==== the model up to the note: the DEF_USED hstore, the u16 read (dsl_bounded), hd_get, deflateParams_pm,
                deflatePending14_m, the second hstore (all state functions of the D-state) ==== *)
        apply EX.evtF_done. cbv beta.
        rewrite TOK. cbn [negb]. cbv iota.
        unfold ZArmsGen.hstore. apply HS.implMDA_modify_bind. cbv beta.
        set (d6 := DSt.sd_h (L5.u5_dsA d2 2) (set_nthN slot (DSt.d_h (L5.u5_dsA d2 2)) (def_e_set4 z ds hnv))).
        change (DSt.sd_h (L5.u5_dsA d2 2)
                  (set_nthN slot (DSt.d_h (L5.u5_dsA d2 2))
                     {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor hnv DEF_USED |})) with d6.
        apply (HS.implMDA_run_bind RNG2 (DslPrimD.dsl_bounded Lz SC_OUT) (ArmKitM1A.boundedDA SC_OUT));
          [intros st0; apply ArmKitM1A.dsl_bounded_runA|].
        cbv beta.
        rewrite (u4_boundedA d6). cbn [fst snd].
        change (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d6)) with (L5.u5_dsA d6 1).
        change (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA (L5.u5_dsA d6 1))) with (L5.u5_dsA d6 2).
        apply (HS.implMDA_run_bind RNG2 _ (fun d0 => (hd_lookup (zt_heads (DSt.d_t d0)) (ds_gzhead ds), d0)));
          [intros s0'; reflexivity|].
        cbn [fst snd].
        match goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateGz.deflateParams_pm ?g ?s0x ?zc ?l ?t] =>
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateGz.deflateParams_pm g s0x zc l t) as [ds' zr] eqn:ESP end.
        cbv beta iota zeta.
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds') as [[prc pend] pbits] eqn:EPD.
        cbv beta iota zeta.
        unfold ZArmsGen.hstore. apply HS.implMDA_modify_bind. cbv beta.
        apply ZA.implMDA_prefix.
        (* ==== target_run+0xbf4: dsl_hset(V, K_DEF, s, s, hn | DEF_USED) (         's AU site), the n set first (minvc_hn_set4) ==== *)
        pose proof (minvc_hn_set4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibRepFullA.rep_lawsA_full
                      HPA AI glob_shzA F RNG2 (L5.u5_dsA d2 2) st2 m6 (L5.u5_vsA c2 2) slot z ds hnv MC6 SLT NTH5) as MR6.
        destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 _ st2 m6 _) MC6) as (LA6 & LBL6 & errv6 & MO6).
        pose proof MO6 as (_ & _ & _ & _ & _ & HP6 & LR6 & _).
        eapply EX.evtF_cut.
        { eapply (HSITE F RNG2 (L5.u5_dsA d2 2) st2 m6 (L5.u5_vsA c2 2) slot (def_e_set4 z ds hnv) pv).
          all: first [ exact AOKs | exact FP2 | exact MR6 | exact SLT | exact PWS5 | exact PVP | exact FRM2
                  | (rewrite NTH5; reflexivity)
                  | (intros j Hj Kj; rewrite <- PWS5;
                     apply (first_def4 m6 _ _ LA6 LBL6 slot LR6 SLT); [rewrite NTH5; discriminate| exact Hj| exact Kj])
                  | (cbn [def_e_set4 h_n]; apply lor_u64_4; [exact HNR| unfold DEF_USED; lia])
                  | (cbn [def_e_set4 h_kind]; unfold K_DEF; lia)
                  | (clear - PVP; lia)
                  | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
        cbv beta. intros ms7 PO7.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2.hset_postA_r2 in PO7. cbv zeta in PO7.
        destruct PO7 as (r1 & r5 & r6 & r7 & r10 & r11 & r15 & r16 & r17 & r28 & r29 & m7 & -> & MC7 & PWS7 & PR67).
        fold d6 in MC7.
        match type of MC7 with MemInvAc _ _ _ _ _ _ _ _ _ ?cc => set (c7 := cc) in * end.
        (* CUT4-BEGIN *)
        exact (tail4_m7 F RNG d s s0 s3 s9 fc m AOK ES1 S1T c ROOM0 PRG NOK NLE NSK A32 ALO LOS SPAB AB47 SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv z ds d2 st2 RNG2 FPLE2 o5 o6 FR2 fc2 c2 pv FRM2 SLT HNR WK2 FP2 FSTK2 S1 B0R B1R SEP S1L4 S18_4 LO16 VSEP m5 NWs NWv PSC5 PR15 C360_5 DI5 MF05 LA5 LBL5 HP5 cf FSZ FBK F8 KL5 SH60 IHF FR1128 ALO' LOS' SPAB' SHF jb0 jb2 jb4 BA0 BA2 BA4 SB0 SB17 SB19 IMGB FRB SHF0 SEPB SHS1 IFR IS1 FRS1 IMG0 RS208 RS200 RS424 RPP RPB RSCO W3BAND WSBAND PWS5 PV0 PV8 PVB RPV RPVS PVFR VFR m6 MU6 WM6 SH16_6 SH18_6 PP6 PB6 PSL6 ds' zr ESP prc pend pbits EPD r1 r5 r6 r7 r10 r11 r15 r16 r17 r28 r29 m7 MC7 PWS7 PR67).
  Qed.

  (* CUT-INSERT *)
  Theorem dparams_AU4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudPA.arm_stmtAxTP RESV zstepD zkill_def zkill_inf zser_def zser_inf
                          LIBA HPA AI glob_shzA exit_kitA 4%N.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudPA.arm_stmtAxTP.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK ES1 S1T FP [c MC] PSL PSC DI ROOM ARS NOK NLE NSK NB0 -> -> -> -> FRM XK SM2 TRR BPRE.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & SMF3x & U2 & U1 & VR & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (actx_okA_site F AOK) as AOKs.
    unfold ARM_STACK_A in LOS.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FFK & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct ROOM as (ROOM0 & PRG).
    destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    pose proof (Vtop4 F AOK) as VT.
    assert (S1T47 : ac_s1 F + 536 <= 2^47) by lia.
    destruct (nshz_scr4_4 (ac_s1 F) ltac:(rewrite ES1; exact A32) ltac:(lia)) as (N32 & N8).
    apply HS.implMDA_bindD_cps.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 4%N d)
      with (zstepD 4%N d).
    rewrite Z4. unfold ZArmsGen.op_def_params_r2.
    unfold arm_regsA. rewrite <- AU4_ENTRY_arm.
    (* ==== target_run+0xb7c: sd s6,360(s1) (the op word into SCR3) ==== *)
    apply ZA.implMDA_prefix.
    pose proof PSC as (_ & _ & (j3 & C3) & _).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.rw_cells_CB8_C8A in C3. unfold SF.A_SCR3 in C3.
    eapply (W4.au4_s0a FR fc (ac_s1 F) (V_A F));
      first [ lia | exact MI | exact C3 | (eapply EX.rng_sub; [exact FSTK| lia| lia]) | idtac ].
    intros m1 MU1 WM1 MI1 C1.
    assert (MU1' : munch [(ac_s1 F + 360, ac_s1 F + 360 + 8)] m m1)
      by (replace (ac_s1 F + 360 + 8) with (ac_s1 F + 368) by lia; exact MU1).
    pose proof (HN.minvo_hnA LIBA HPA AI glob_shzA LRF GSF F RNG d s m m1 c LA LBL errv (ac_s1 F + 360) AOKs MO MU1' WM1 MI1
                  ltac:(lia) ltac:(lia)) as MO1.
    pose proof (HN.presFA_hnA AI F RNG s LA LBL m m m1 (ac_s1 F + 360) AOKs HP MU1' WM1 ltac:(lia) ltac:(lia)) as PR01.
    pose proof (L5.pslotsA_store F m m1 MU1 WM1 PSL) as PSL1.
    pose proof (L5.pscratchA_store F m m1 _ AOKs ES1 MU1 WM1 C1 PSC) as PSC1.
    (* ==== target_run+0xb80: sd zero,504(s1) (S's first word, the hn word) ; want_def(V, &S) ==== *)
    pose proof PSC1 as (_ & _ & _ & (j4 & P4) & _ & _ & _ & _ & _ & _ & _ & _ & Z4w & W4w).
    assert (P4s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m1 (ac_s1 F + SF.A_SCR4)
                    ([CB 8 (firstn 8 j4)] ++ [CB 24 (skipn 8 j4)])).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells_cb_split psegs m1 _ [CB 32 j4] _ 0 8); [exact P4| reflexivity| reflexivity]. }
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m1 _ [CB 8 (firstn 8 j4)] [CB 24 (skipn 8 j4)]) P4s)
      as [C504 _].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.rw_cells_CB8_C8A in C504. unfold SF.A_SCR4 in C504.
    eapply (W4.au4_s0b FR fc (ac_s1 F) (V_A F));
      first [ lia | exact MI1 | exact C504 | (eapply EX.rng_sub; [exact FSTK| lia| lia]) | idtac ].
    intros m2 MU2 WM2 MI2 C504'.
    replace (ac_s1 F + 512) with (ac_s1 F + 504 + 8) in MU2 by lia.
    apply EX.evtF_done.
    assert (MO2 : MA.MemInvAo LIBA HPA AI glob_shzA F RNG d s m2 c LA LBL errv).
    { eapply HN.minvo_hnA; first [exact LRF | exact GSF | exact AOKs | exact MO1 | exact MU2 | exact WM2 | exact MI2 | lia]. }
    pose proof (HN.presFA_hnA AI F RNG s LA LBL m m1 m2 (ac_s1 F + 504) AOKs HP MU2 WM2 ltac:(lia) ltac:(lia)) as PR12.
    pose proof MO2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & SPC2 & MI2'
                       & STK2 & AUX2 & RT2 & SZS2 & SW2 & SZV2 & GS2 & VH2 & PEN2).
    destruct (stk_room_sub4 m2 (ac_sp F) ARM_STACK_A WD.WD_STACK_A
                ltac:(unfold ARM_STACK_A, WD.WD_STACK_A, KILL_STACK_A in *; lia)
                ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) SZS2 SW2) as (SZWD & SWWD).
    (* the hn word's shadow at m2: SCR4's first shadow byte, which both stores kept *)
    assert (SH2 : m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + 504)))
                  = m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + 504)))).
    { apply MU2. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned
        by (rewrite MA.shadow_of_div; unfold SHB; clear - S1T47 ALO LOS AL ES1; Z.div_mod_to_equations; lia).
      cbn [outside]. split; [| exact I].
      rewrite MA.shadow_of_div; unfold SHB; clear - S1T47 ALO LOS AL ES1; Z.div_mod_to_equations; lia. }
    assert (SHZ2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m2 (ac_s1 F + 504) 8).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
      unfold SF.A_SCR4 in Z4w. rewrite N32 in Z4w. rewrite N8.
      change (repeat (Z_to_bv 8 0) 4) with ([Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 3) in Z4w.
      pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app _ _ _ _ _) Z4w)) as Z40.
      eapply bytes_at_keep4; [| exact Z40]. intros i Hi. cbn [length repeat] in Hi. assert (I0 : i = 0%nat) by lia. subst i.
      change (Z.of_nat 0) with 0. rewrite Z.add_0_r. exact SH2. }
    (* ==== want_def(V, &S) (ED.3), with the model's dsk_blk of the stream (bud_pre's dblk, BlkSiteA) ==== *)
    apply HS.implMDA_bindD_cps.
    eapply IK.implMDA_mono.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.BlkSiteA.want_def_site_blk_preA (amallocD RESV) afreeD psa_so set_so_psa
                RNG d s); [exact BPRE|].
      change (ZArmsGen.want_def (amallocD RESV) afreeD psa_so set_so_psa) with (WD.want_defA RESV).
      eapply (WSITE F RNG d s m2 c LA LBL errv (ac_s1 F + 504));
        first [ exact AOKs | exact FP | exact MO2 | exact DI | exact SMF0 | exact SMF3x | exact PRG | exact ROOM0 | exact ARS
              | exact ES1 | exact SZWD | exact SWWD | exact FRM
              | (apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity])
              | exact (d2w_free_in4 _ ATR)
              | (right; split; [reflexivity| split; [eexists; exact C504'| split; [exact SHZ2| split; lia]]])
              | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
    cbv beta. intros [w d2] st2 RNG2 ms2 [(FPLE2 & PO2) (BLK2 & WK2)].
    cbv beta iota in PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m3 & c2 & pv & -> & FRM2 & MC2
                     & PR23 & DI2 & MF2 & WVW & HNC & HNSH & WRES).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    cbn [fst snd].
    (* ---- the frame from m1 to m3; the invariant at m3, opened ---- *)
    assert (PR12' : presFA AI F (WD.hnWinA F (ac_s1 F + 504)) m1 m2) by exact PR12.
    assert (PR13 : presFA AI F (WD.hnWinA F (ac_s1 F + 504)) m1 m3) by (eapply (LF.presFA_trans AI); [exact PR12'| exact PR23]).
    pose proof (AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG RNG2 RNG2 d2 st2 m3 c2 AOKs MC2 FPLE2 FP) as FP2.
    pose proof FP2 as (FSTK2 & FSTKS2 & FIMG2 & FIMGS2 & FFK2 & FV2 & FVS2 & FFR2 & FFRS2).
    pose proof (L5.mf_of_mfA _ _ _ MF2) as MF2'.
    destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 d2 st2 m3 c2) MC2) as (LA3 & LBL3 & errv3 & MO3).
    pose proof MO3 as (V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & _).
    assert (HN0 : ac_s1 F + 504 <> 0) by lia.
    destruct (HNC HN0) as (hw3 & HC3 & HW3).
    destruct (HNSH HN0) as (SH23 & SW23).
    assert (NW480 : forall a, ac_s1 F <= a < ac_s1 F + 480 -> ~ WD.hnWinA F (ac_s1 F + 504) a)
      by (intros a Ha [HV|[_ HH]]; [unfold winVA in HV; lia| lia]).
    assert (NW504 : forall a, ac_s1 F <= a < ac_s1 F + 504 -> ~ WD.hnWinA F (ac_s1 F + 504) a)
      by (intros a Ha [HV|[_ HH]]; [unfold winVA in HV; lia| lia]).
    assert (NW536 : forall a, ac_s1 F + 512 <= a < ac_s1 F + 536 -> ~ WD.hnWinA F (ac_s1 F + 504) a)
      by (intros a Ha [HV|[_ HH]]; [unfold winVA in HV; lia| lia]).
    assert (NWf : forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ WD.hnWinA F (ac_s1 F + 504) a).
    { intros a Ha [HV|[_ HH]]; [unfold winVA, V_A, A_V_OFF in HV; lia|].
      pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA' & (cf & INF & VSZ) & _).
      pose proof (FKA' _ INF) as BK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
      unfold A_V_OFF, A_V_SIZE in VSZ. lia. }
    pose proof (pslotsA_presFA_hn4 AI F _ m1 m3 ES1 S1T47 NW480 PR13 PSL1) as PSL3.
    assert (PSC3 : pscratchA F m3).
    { eapply (pscratchA_presFA_hn4 AI F _ m1 m3 AOK ES1 S1T47 NW504 NW536 NWf PR13 PSC1); [exists hw3; exact HC3| |].
      - change (ac_s1 F + SF.A_SCR4) with (ac_s1 F + 504). rewrite SH23. exact SH2.
      - change (ac_s1 F + SF.A_SCR4) with (ac_s1 F + 504). intros X. apply SW23. apply WM2. exact X. }
    (* ==== the model: lv <- dsl_choice 11 ;; stc <- dsl_choice 5 ;; t <- zget (rewrites only: u8DA terms stay folded) ==== *)
    apply (HS.implMDA_run_bind RNG2 (DslPrimD.dsl_choice 11) (HS.choiceDA 11)); [intros st0; apply HS.dsl_choice_runA|].
    cbv beta.
    apply (HS.implMDA_run_bind RNG2 (DslPrimD.dsl_choice 5) (HS.choiceDA 5)); [intros st0; apply HS.dsl_choice_runA|].
    cbv beta zeta.
    apply (HS.implMDA_run_bind RNG2 _ (fun d0 => (DSt.d_t d0, d0))); [intros s0'; reflexivity|].
    rewrite (choiceDA_u8_4 11 d2) by discriminate. cbn [fst snd].
    rewrite (choiceDA_u8_4 5) by discriminate. cbn [fst snd].
    change (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d2)) with (L5.u5_dsA d2 1).
    change (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA (L5.u5_dsA d2 1))) with (L5.u5_dsA d2 2).
    pose proof (L5.u5_simA HPA (ac_pay F) (ac_cfg F) d2 c2 0 REL3 WF3) as (_ & _ & _ & _ & _ & S0).
    pose proof (L5.u5_simA HPA (ac_pay F) (ac_cfg F) d2 c2 1 REL3 WF3) as (_ & _ & _ & _ & _ & S1).
    pose proof (L5.u5_simA HPA (ac_pay F) (ac_cfg F) d2 c2 2 REL3 WF3) as (REL5 & WF5 & K25' & MF25 & DI25 & _).
    change (L5.u5_dsA d2 0) with d2 in S0.
    rewrite S0, S1.
    set (P := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (DSt.d_prog d2)) in *.
    set (b0 := u8_val (L5.u5_vsA c2 0) P) in *. set (b1 := u8_val (L5.u5_vsA c2 1) P) in *.
    assert (B0R : 0 <= b0 < 256) by apply u8_val_range. assert (B1R : 0 <= b1 < 256) by apply u8_val_range.
    rewrite (lvl_of_u8_4 b0 B0R), (st_of_u8_4 b1 B1R).
    (* ==== +0xb90 .. +0xba8: s2 := s ; two dsl_u8(V) (the placed AU site proof, AU_A05_lib.u8_contA) ==== *)
    assert (PLP2 : 0 < Z.of_nat (length (DSt.d_prog d2))) by (rewrite (K25.mf_prog _ _ _ MF2'); exact PRG).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.entry_sitesA LIBA HPA AI glob_shzA F RNG2 d2 st2 m3 c2 AOK FP2 MC2 PLP2)
      as ES. cbv zeta in ES.
    destruct ES as (V0 & PB0 & MI0 & PRE0 & FOK0 & STK0 & LO4096 & ATL & VLO & PLO & PLEN & SHB0 & SZV0 & SZP0 & AMV & AMP & IHV
                    & RST & RIM & RV1 & RVS & RP1 & RPS).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK ES1) as SEP.
    unfold V_A, A_V_OFF, A_V_SIZE in SEP.
    assert (S1L4 : 0 <= ac_s1 F) by (clear - ES1 LOS ALO AL; lia).
    assert (S18_4 : ac_s1 F mod 8 = 0) by (rewrite ES1; clear - A32; Z.div_mod_to_equations; lia).
    assert (LO16 : ac_lo F + 16 <= ac_sp F) by (clear - LOS; lia).
    assert (VSEP : V_A F + VSIZE <= ac_sp F - 16) by (clear - VLO LOS; lia).
    apply ZA.implMDA_prefix.
    eapply (W4.au4_s1 FR2 fc2 (ac_s1 F) (V_A F)); first [exact S1L4 | exact S1T47 | exact S18_4 | idtac].
    eapply (L5.u8_contA _ RNG2 (ac_sp F) (V_A F) (ac_lo F) (VmCells.mv_prog c2) (VmCells.mv_prog_len c2) (L5.u5_vsA c2 0) P m3 FR2 fc2);
      [ reflexivity | reflexivity | exact V0 | exact PB0 | exact MI0 | exact (L5.u5_preA _ _ _ 0 PRE0) | exact STK0 | exact LO16 | exact ATL
      | right; exact VSEP | exact PLO | exact PLEN | exact SHB0 | exact SZV0 | exact SZP0 | exact AMV | exact AMP
      | exact IHV | exact RST | exact RIM | exact RV1 | exact RVS | exact RP1 | exact RPS | ].
    intros a1' u11 u12 u13 u14 u15 m4 MU4 WM4 MI4 V4 PB4 ST4 SHB4 SZV4 SZP4.
    change (set_pc (L5.u5_vsA c2 0) (u8_pc (L5.u5_vsA c2 0))) with (L5.u5_vsA c2 1) in V4.
    eapply (W4.au4_s2 FR2 fc2 (ac_s1 F) (V_A F)); first [exact S1L4 | exact S1T47 | exact S18_4 | idtac].
    eapply (L5.u8_contA _ RNG2 (ac_sp F) (V_A F) (ac_lo F) (VmCells.mv_prog c2) (VmCells.mv_prog_len c2) (L5.u5_vsA c2 1) P m4 FR2 fc2);
      [ reflexivity | reflexivity | exact V4 | exact PB4 | exact MI4 | exact (L5.u5_preA _ _ _ 1 PRE0) | exact ST4 | exact LO16 | exact ATL
      | right; exact VSEP | exact PLO | exact PLEN | exact SHB4 | exact SZV4 | exact SZP4 | exact AMV | exact AMP
      | exact IHV | exact RST | exact RIM | exact RV1 | exact RVS | exact RP1 | exact RPS | ].
    intros a2' v11 v12 v13 v14 v15 m5 MU5 WM5 MI5 V5 PB5 ST5 SHB5 SZV5 SZP5.
    change (set_pc (L5.u5_vsA c2 1) (u8_pc (L5.u5_vsA c2 1))) with (L5.u5_vsA c2 2) in V5.
    (* ---- the invariant after the reads (closeVS5), the frame facts at m5 ---- *)
    pose proof (L5.u5_vsA_keep c2 2) as (EAR5 & EH5 & _ & EP5 & EL5).
    pose proof K25' as (KP & KC & KF & KH & KT & KA & KB & KS & KN & KOB & KOW & KD & KTE & KL & KB2).
    set (W5 := [(V_A F + 16, V_A F + 24); (ac_sp F - 16, ac_sp F)]) in MU4, MU5.
    assert (MU35 : munch W5 m3 m5) by (eapply munch_trans; [exact MU4| exact MU5]).
    assert (WM35 : wmono psegs m3 m5) by (eapply wmono_trans; [exact WM4| exact WM5]).
    assert (HW5 : Forall (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.VSw F) W5).
    { unfold W5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.VSw. unfold V_A, A_V_OFF, A_V_SIZE in *.
      constructor; [right; cbn [fst snd]; lia|]. constructor; [left; cbn [fst snd]; lia| constructor]. }
    assert (MC5 : MemInvAc LIBA HPA AI glob_shzA F RNG2 (L5.u5_dsA d2 2) st2 m5 (L5.u5_vsA c2 2)).
    { eapply (L5.closeVS5 LIBA HPA AI glob_shzA LRF LRV GSF ACIF ACIB F RNG2 d2 (L5.u5_dsA d2 2) st2 m3 m5 W5 c2 (L5.u5_vsA c2 2)
                LA3 LBL3 errv3 MO3 AOKs MU35 WM35 HW5 MI5 ST5 V5 REL5 WF5 EAR5 EH5); assumption. }
    assert (PR35 : presFA AI F (winVA F) m3 m5).
    { apply (MA.presF_armA AI F RNG2 st2 LA3 LBL3 m3 m5 W5 [] HP3 AOKs MU35 WM35
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.VS_warm F _ HW5)). intros iv []. }
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a)
      by (intros a Ha Hw; unfold winVA, V_A, A_V_OFF, A_V_SIZE in Hw; lia).
    assert (NWv : forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a)
      by (intros a Ha Hw; unfold winVA, V_A, A_V_OFF in Hw; lia).
    pose proof (LF.pslotsA_presFA AI F (winVA F) m3 m5 ES1 S1T47 NWs PR35 PSL3) as PSL5.
    pose proof (LF.pscratchA_presFA AI F (winVA F) m3 m5 AOK ES1 S1T47 NWs NWv PR35 PSC3) as PSC5.
    pose proof (HN.hn_cell_keepA AI F m3 m5 (ac_s1 F + 504) _ AOKs PR35 ltac:(lia) ltac:(lia) HC3) as HC5.
    assert (PR15 : presFA AI F (WD.hnWinA F (ac_s1 F + 504)) m1 m5).
    { eapply (LF.presFA_trans AI); [exact PR13|]. eapply (LF.presFA_widen AI F (winVA F)); [| exact PR35]. intros x X. left. exact X. }
    assert (C360_5 : rw_cells psegs m5 (ac_s1 F + 360) [C8 (wz (Z.of_N 4))]).
    { eapply LF.rw_cells_presFA; [exact PR15| |exact C1]. intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      change (Z.of_nat 8) with 8 in Ha.
      apply LF.aclient_stk; [lia| intros [HV|[_ HH]]; [unfold winVA, V_A, A_V_OFF, A_V_SIZE in HV; lia| lia]]. }
    assert (DI5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv (L5.u5_dsA d2 2)) by exact (DI25 DI2).
    assert (MF05 : K25.mf (6 + 0) d (L5.u5_dsA d2 2)) by (eapply K25.mf_trans; [exact MF2'| exact MF25| lia| lia]).
    (* the slot words, the scratch statics, the band at m5 *)
    destruct (slot200_208_4 F m5 PSL5) as (S200 & S208).
    destruct (slot392_424_4 F m5 PSL5) as (S392 & S424).
    destruct (proj1 (MA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 _ st2 m5 _) MC5) as (LA5 & LBL5 & errv5 & MO5).
    pose proof MO5 as (_ & _ & _ & _ & SCR5 & HP5 & _).
    pose proof SCR5 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & jI & jO & jD & ELA
                        & SCI5 & SCO5 & SCD5 & SCW5 & SJ15 & SJ25 & SJ35).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA5 ++ LBL5)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; left; reflexivity. }
    pose proof (MA.blkA_range AI _ _ _ F LA5 LBL5 m5 _ HP5 IN2L) as (ZA1 & ZA2 & ZA3).
    unfold ab3_addr, ab3_size in ZA1, ZA2, ZA3. cbn [fst snd] in ZA1, ZA2, ZA3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ZA1.
    destruct (BA.frA_facts F AOKs) as (cf & INF & FSZ & FBK & F8).
    pose proof (BA.shbA_bounds F AOKs) as (KL5 & SH60 & IHF & FR1128 & ALO' & LOS' & SPAB' & AB47').
    assert (SHF : shadow_of (ac_fr F) = ac_fr F / 8 + SHB) by apply MA.shadow_of_div.
    pose proof PSC5 as (_ & _ & _ & _ & (jb & BAND5) & SHBAND5 & _).
    unfold SF.A_TR_LOCALS in BAND5.
    destruct (band_split4 m5 (ac_fr F + 32) jb BAND5) as (jb0 & jb1 & jb2 & jb3 & jb4 & BA0 & BAP & BA2 & BAB & BA4).
    destruct (shband_split4 m5 (shadow_of (ac_fr F)) SHBAND5) as (SB0 & SB16 & SB17 & SB18 & SB19).
    apply rw_cells_CB4_C4_4 in BAP. apply rw_cells_CB4_C4_4 in BAB.
    replace (ac_fr F + 32 + 96) with (ac_fr F + 128) in BAP by lia.
    replace (ac_fr F + 32 + 112) with (ac_fr F + 144) in BAB by lia.
    assert (TOK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_out_ok (DSt.d_t (L5.u5_dsA d2 2)) = true) by exact T2.
    (* the hn word's value at m5, and the stream word *)
    set (hnz := bv_unsigned hw3) in *.
    assert (HC5' : rw_cells psegs m5 (ac_s1 F + 504) [C8 (wz hnz)]) by (subst hnz; rewrite Z_to_bv_bv_unsigned; exact HC5).
    assert (HNZR : 0 <= hnz < 2^64).
    { subst hnz. pose proof (bv_unsigned_in_range 64 hw3) as HR. unfold bv_modulus in HR. change (2 ^ Z.of_N 64) with (2^64) in HR. lia. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FBK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in SH60, KL5.
    assert (IMGB : AddrAU.img_hi < 2147450880) by (vm_compute; reflexivity).
    assert (FRB : 0 <= ac_fr F /\ ac_fr F + 2048 <= ATOP).
    { pose proof (MA.fk_fsize_2048 cf FSZ) as F2048. clear - FBK AL F2048. lia. }
    assert (SHF0 : 0 <= shadow_of (ac_fr F)) by (rewrite SHF; unfold SHB; clear - FRB; Z.div_mod_to_equations; lia).
    assert (SEPB : shadow_of (ac_fr F) + 60 <= ac_fr F + 32 \/ ac_fr F + 480 <= shadow_of (ac_fr F) + 4)
      by (rewrite SHF; unfold SHB; clear - FBK FRB FSZ AL F8; Z.div_mod_to_equations; lia).
    assert (SHS1 : shadow_of (ac_fr F) + 24 <= ac_s1 F) by (clear - SH60 AL ALO' LOS' ES1; lia).
    assert (ISH : AddrAU.img_hi <= shadow_of (ac_fr F)) by (rewrite SHF; unfold SHB; clear - IMGB FRB; Z.div_mod_to_equations; lia).
    assert (IFR : AddrAU.img_hi <= ac_fr F) by exact IHF.
    assert (IS1 : AddrAU.img_hi <= ac_s1 F) by (clear - IHF FR1128 ALO' LOS' ES1; lia).
    assert (FRS1 : ac_fr F + 480 <= ac_s1 F) by (clear - FR1128 ALO' LOS' ES1; lia).
    assert (IMG0 : 0 <= AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    assert (SOR : 0 <= A2 + 16 < 2^64) by (clear - ZA1 ZA2 ZA3 IMG0; lia).
    assert (SONZ : A2 + 16 <> 0) by (clear - ZA1 ZA2 ZA3 IMG0; lia).
    assert (RS208 : EX.rng RNG2 (ac_s1 F + 208) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
    assert (RS200 : EX.rng RNG2 (ac_s1 F + 200) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
    assert (RS424 : EX.rng RNG2 (ac_s1 F + 424) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
    assert (RS504 : EX.rng RNG2 (ac_s1 F + 504) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
    assert (RS360 : EX.rng RNG2 (ac_s1 F + 360) 8) by (eapply EX.rng_sub; [exact FSTK2| clear - ES1 LOS S1T; lia| clear - ES1 LOS S1T; lia]).
    assert (RPP : EX.rng RNG2 (ac_fr F + 128) 4) by (eapply EX.rng_sub; [exact FFR2| clear; lia| clear; lia]).
    assert (RPB : EX.rng RNG2 (ac_fr F + 144) 4) by (eapply EX.rng_sub; [exact FFR2| clear; lia| clear; lia]).
    assert (RSH16 : EX.rng RNG2 (shadow_of (ac_fr F) + 16) 1) by (eapply EX.rng_sub; [exact FFRS2| clear; lia| clear; lia]).
    assert (RSH18 : EX.rng RNG2 (shadow_of (ac_fr F) + 18) 1) by (eapply EX.rng_sub; [exact FFRS2| clear; lia| clear; lia]).
    assert (RSCO : EX.rng RNG2 AddrAU.d_sc_out 8)
      by (eapply EX.rng_sub; [exact FIMG2| unfold Z.le; vm_compute; discriminate| unfold Z.le; vm_compute; discriminate]).
    assert (W3BAND : BA.bandA F [(shadow_of (ac_fr F) + 16, shadow_of (ac_fr F) + 17); (ac_fr F + 128, ac_fr F + 128 + 4);
                                 (shadow_of (ac_fr F) + 18, shadow_of (ac_fr F) + 19); (ac_fr F + 144, ac_fr F + 144 + 4)]).
    { unfold BA.bandA. constructor; [right; cbn [fst snd]; clear; lia|]. constructor; [left; cbn [fst snd]; clear; lia|].
      constructor; [right; cbn [fst snd]; clear; lia|]. constructor; [left; cbn [fst snd]; clear; lia| constructor]. }
    assert (WSBAND : BA.bandA F [(shadow_of (ac_fr F) + 16, shadow_of (ac_fr F) + 17); (shadow_of (ac_fr F) + 18, shadow_of (ac_fr F) + 19)]).
    { unfold BA.bandA. constructor; [right; cbn [fst snd]; clear; lia|]. constructor; [right; cbn [fst snd]; clear; lia| constructor]. }
    (* ==== +0xba8: s8 := the strategy byte ; pend.i / bits.i in scope (shadow 4) and := 0 ; s4 := 2 ; the two NULL tests ==== *)
    destruct w as [[[[slot hnv] z] ds]|].
    - (* ===== a stream at pv: the main path ===== *)
      (* CUT7-BEGIN *)
      exact (tail4_some F RNG d s s0 s3 s9 fc m AOK ES1 S1T c ROOM0 PRG NOK NLE NSK A32 ALO LOS SPAB AB47 SMF3x SMF0 AOKs AL AH V S1T47 m1 C1 PR01 slot hnv z ds d2 st2 RNG2 FPLE2 o0 o1 o2 q6 q7 o3 o4 o5 o6 FR2 fc2 c2 pv FRM2 WRES WK2 FP2 FSTK2 hw3 HW3 S1 B0R B1R SEP S1L4 S18_4 LO16 VSEP a2' v11 v12 v13 v14 v15 m5 MI5 KH MC5 NWs NWv PSL5 PSC5 PR15 C360_5 DI5 MF05 S200 S208 S424 LA5 LBL5 errv5 MO5 HP5 A2 SCO5 cf FSZ FBK F8 KL5 SH60 IHF FR1128 ALO' LOS' SPAB' AB47' SHF jb0 jb1 jb2 jb3 jb4 BA0 BAP BA2 BAB BA4 SB0 SB16 SB17 SB18 SB19 TOK HC5' IMGB FRB SHF0 SEPB SHS1 ISH IFR IS1 FRS1 IMG0 SOR SONZ RS208 RS200 RS424 RS504 RPP RPB RSH16 RSH18 RSCO W3BAND WSBAND).
        (* CUTEND-MAIN *)
    - (* ===== no stream (pv = 0): the skip with rc 2 ===== *)
      (* CUT6-BEGIN *)
      exact (skip4 F RNG d s0 s3 s9 fc m AOK ES1 S1T NOK NLE NSK A32 AOKs AL S1T47 m1 C1 PR01 d2 st2 RNG2 FPLE2 o0 o1 o2 q6 q7 o3 o4 o5 o6 FR2 fc2 c2 pv FRM2 WRES FP2 hw3 S1 a2' v11 v12 v13 v14 v15 m5 MI5 MC5 PSL5 PSC5 PR15 C360_5 DI5 MF05 S200 S208 S424 LA5 LBL5 HP5 A2 SCO5 cf FSZ FBK FR1128 ALO' LOS' SPAB' AB47' SHF jb0 jb1 jb2 jb3 jb4 BA0 BAP BA2 BAB BA4 SB0 SB16 SB17 SB18 SB19 HC5' HNZR FRB SHF0 SEPB SHS1 ISH IFR IS1 FRS1 IMG0 SOR RS208 RS200 RS424 RS504 RS360 RPP RPB RSH16 RSH18 RSCO W3BAND WSBAND).
      (* CUTEND-SKIP *)
  Qed.

  (** the budget keeps at PSd for op 4 (ArmBudA's two lift premises;            's     list for the AU arm rows) *)
  Hypothesis BK4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.PSd 4%N.
  Hypothesis BKK4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.PSd 4%N.

  (** THE ROW: Seg/AU_A04.AU_A04_stmt (arm_stmtAxB 4 at the AU instance), the P form lifted at PSd
      (ArmBudPA.arm_stmtAxB_ofTP) *)
  Theorem AU_A04_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A04.AU_A04_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
                           AI glob_shzA exit_kitA.
  Proof using RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA Z4 LRF LRV GSF ACIF ACIB WSITE HSITE DPAR DPEND
              NSITE RSITE NMSG ERRL ACCT MPSd REFILE HEAPFK FKSHW BK4 BKK4.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudPA.arm_stmtAxB_ofTP RESV zstepD zkill_def zkill_inf zser_def zser_inf LIBA HPA
             AI glob_shzA exit_kitA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.PSd 4%N MPSd dparams_AU4 BK4 BKK4).
  Qed.
End Arm4A.
