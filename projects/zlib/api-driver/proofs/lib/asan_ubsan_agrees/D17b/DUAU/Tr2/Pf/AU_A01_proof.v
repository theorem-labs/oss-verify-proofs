(*                      (             ;         R1, R3,    ,    ,    ,     ,     ; DRAFT): THE PROOF of row AU_A01 (ASan+UBSan arm 1,
   dsl.c OP_COMPRESS, inlined in target_run of the r2 ASAN+UBSAN pin; AU_A01_stmt = ArmStmtA.arm_stmtAxB 1 at the RA-1 instance
   LibRepA.librepA .. / LibRepA.hpA), symbol plus offset. Top theorem: AU_A01_proof (Section ArmAU01I).
   Route (                   ; the split of the     's FINAL word          ): the entry (MemInvAc -> A_minvA.MemInvAo), the model
   split (A1_modelA.op_compressA_split; the scratch test by scratch_okA), then three pieces:
   - Pf.AU_A01_head.head01 (mine): +0x1378 .. compress / compress2's call point AU1_RET_F2 (stage_bytes, compressBound, the first
     dsl_flag, the cap, *destLen := cap, dsl_choice(11), the second dsl_flag), handing on AU_A01_head.callk01;
   - Sp.A1_callA.au01_call2 / au01_call1 (         ): the call and its re-closed invariant, to dsl_note's entry;
   - Pf.AU_A01_tail.tail01 (         ): the notes, the report and keep, destLen's re-poison and the rc clamp to the join.
   Lifted by ArmBudA.arm_stmtAxB_ofT0 with BK1 / BKK1 (   ), as          's Pf/AU_A02_proof.v.
   SECTION HYPOTHESES of the row (                   set, + FKSHW       , + the tail's ED.2 HEAPFK; LR_* closed at the instance):
     LAWS (Sites.AsanLawsA_r2: GS_FRAME and the ACI_* facts are its fields), ACI_GOTSTD, ACI_STDC, HCI, ZCL, GS_TT, GS_CK, VERSC,
     FKSHW, STAGE, note_siteA_r2, report_siteGP_r2, KEEP, acct_post_clamp_r2A, HEAPFK, Z1, BK1 / BKK1. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA StdioFilesA ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit FrameOccA TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState DslRunD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA A_hsiteA A_ksiteS RelroLawsA A1_callA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2 stage_siteAo_r2 note_siteA_r2 report_siteGP_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require A1_modelA ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A01.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A02_proof AU_A01_head AU_A01_tail.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
Local Notation wz z := (Z_to_bv 64 z).

Section ArmAU01.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  Variable INF_IMG : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation HBa p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).
  (** the AU allocator laws (Sites/AsanLawsA_r2 edition 2; GS_FRAME and the client-image facts are its fields) *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  (** the compress call piece's (         's Sp/A1_callA, word for word) *)
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI.
  Hypothesis ZCL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.zc_libDA AI RESV INF_IMG.
  Hypothesis GS_TT : forall L RNG st LB m, AHEAPa L RNG st LB m -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.trees_tab_shz m.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  Hypothesis VERSC : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_C [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_C) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_C vk /\ 0 <= vk < 256.
  (** the free librep's laws (at the instance LibRepFullA.lib_lawsA_full's fields; LR_LBL librepAx's third conjunct) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_FRAMEs : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (AddrAU.d_fa_ready <= a < AddrAU.d_sc_win + 32)
        \/ (AddrAU.d_dsl_alloc_armed <= a < AddrAU.d_dsl_alloc_armed + 32)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_LBL : forall m d ps LA LBL, librep m d ps LA LBL ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (d_blocks d) LBL.
  (** the fake region's shadow is writable (                   option (a); at the composition Sp/A_fkshwI.fkshw_I) *)
  Hypothesis FKSHW : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ).
  (** the sites, as published statements at the free librep / hp *)
  Hypothesis STAGE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_siteAo_r2_stmt librep hp AI glob_shzA.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt librep hp AI glob_shzA.
  Hypothesis report_siteGP_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.report_siteGP_r2.report_siteGP_r2_stmt librep hp AI glob_shzA.
  Hypothesis KEEP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.keep_siteA_stmt RESV librep hp AI glob_shzA.
  Hypothesis acct_post_clamp_r2A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_clamp_r2A_stmt librep hp AI glob_shzA.
  (** a live heap block lies apart from the fake region (the tail's ED.2;          's Sp/A2_tailAU.v l.95-97) *)
  Hypothesis HEAPFK : forall L RNG st LB m p A n, AHEAPa L RNG st LB m -> In (HBa p A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= A.
  (** the arm family has op_compress at index 1 *)
  Hypothesis Z1 : zstepD 1%N = @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_compress PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa.

  Let GS_FRAME := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS.
  Let ACI_FILE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS.
  Let ACI_BUF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS.
  Let ACI_RSEG := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWS.
  Let ACI_BUFH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWS.
  Let ACI_DSLC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS.
  Let ACI_ERRNO := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_errno _ _ LAWS.
  Let ACI_AUXV := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS.
  Let ACI_SSP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWS.

  (** THE ARM: arm_stmtAxT 1 at the free librep / hp *)
  Lemma arm1_T : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxT RESV zstepD zkill_def zkill_inf zser_def zser_inf
                   librep hp AI glob_shzA exit_kitA 1%N.
  Proof.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK ES1 ETOP FP MI PSL PSC DI AR RV NOK NLE NSK NB Egp Etp Es6 Es4 FC XK SM2 TRR.
    subst gp tp s6 s4.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct MI as (c & MC). apply (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m c)) in MC.
    destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & SCR & _).
    pose proof SCR as (ZIN & ZOUT & _).
    (* ==== the model: accountD after op_compress; the scratch test passes ==== *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind RNG _ _ s
              (fun p s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG'
                 (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                    /\ arm_postA librep hp AI glob_shzA F 1 d m (wz (ac_gp F)) (wz RATP_A) s0
                         (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 1) (fst p) (snd p)) s' RNG' ms'') ms')).
    2: { intros p s' RNG' ms' H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.accountD_eqA.
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify. cbv beta.
         apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret. exact H. }
    match goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step ?T 1%N d] =>
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step T 1%N d) with (zstepD 1%N d) end.
    rewrite Z1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A1_modelA.op_compressA_split.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG _
              (fun d0 : DS => (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d0, d0))); [intros s00; reflexivity|].
    cbn [fst snd]. rewrite ZIN, ZOUT. cbn [negb andb].
    unfold arm_regsA. rewrite ES1. rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A01_head.AU1_ENTRY_arm.
    (* ==== the head (Pf.AU_A01_head.head01) to the call point ==== *)
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A01_head.head01 RESV librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME
              ACI_FILE ACI_BUF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_SSP ACI_BUFH ACI_RSEG STAGE F RNG d s m c LA LBL errv);
      [ exact AOK | exact ES1 | exact ETOP | exact FP | exact MO | exact PSL | exact PSC | exact DI | exact AR | exact FC | ].
    (* ==== the call point (AU_A01_head.callk01): the call (Sp.A1_callA) and the tail (Pf.AU_A01_tail.tail01) ==== *)
    intros f2 lv lvb dlen inb d1 RNG1 m1 c1 LA1 LBL1 errv1 A1 A2 j40 x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31
           FR1 fc1 FPK1 FP1 MO1 PR01 MF1 DI1 PCFE1 MI1 CIN1 COUT1 A1R A2R FR01 BY1 FB1 INL1 DLR1 LVB1 LVE1 FC1.
    pose proof FR01 as (PS1 & SK1 & BW1 & BR1 & SB41 & SB51).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.arm2_slotsA F m1 PS1) as (S440 & S424 & _ & _ & _).
    rewrite ES1 in S440, S424.
    destruct OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.sc_bases as (EI & EO & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A01_head.ctx01_of F RNG1 (A1 + 16) (A2 + 16) AOKs ES1 ETOP FP1 A1R A2R)
      as CTX1.
    assert (NN : 0 <= zlength inb) by (unfold zlength; lia).
    destruct f2.
    - (* ==== the flag set: compress2(sc_out, &destLen, sc_in, n, lv - 1) ==== *)
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A1_callA.au01_call2 RESV librep hp AI glob_shzA INF_IMG LAWS ACI_GOTSTD ACI_STDC
                HCI ZCL GS_TT GS_CK VERSC LR_FRAMEs LR_VM LR_LBL FKSHW
                F RNG1 m m1 d d1 s c1 LA1 LBL1 errv1 lv 1 lvb dlen 0
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE
                (A1 + 16) (A2 + 16) inb _ FR1 fc1
                x1 x5 x6 x7 s0 x11 x12 x13 x14 x15 x16 x17 (wz 2) (wz 1) (wz 1) x25 (wz (V_A F + 576)) x28 x29 x30 x31).
      + exact CTX1.
      + lia.
      + lia.
      + exact LVB1.
      + exact MI1.
      + exact S440.
      + rewrite EI. exact CIN1.
      + exact S424.
      + rewrite EO. exact COUT1.
      + reflexivity.
      + reflexivity.
      + exact LVE1.
      + exact AOKs.
      + exact FP1.
      + exact MO1.
      + exact PR01.
      + exact MF1.
      + lia.
      + exact DI1.
      + exact (proj1 AR).
      + exact PCFE1.
      + exact RV.
      + exact SM2.
      + exact FC1.
      + exact BY1.
      + exact FB1.
      + exact INL1.
      + exact DLR1.
      + exact BW1.
      + exact SB41.
      + intros rcv out d' s' RNG' m2 errv2 FR2 fc2 z5 z6 z7 z14 z15 z16 z17 z28 z29 z30 z31
               FC2 FPK2 MO2 PRW PR02 DL2 OUTB SCO2 OUTL OUTR RCR SH2 DI2 MF2 EP2 EPC2 EFE2.
        pose proof (Z.mod_pos_bound lvb 11 ltac:(lia)) as LVM.
        replace (lvb mod 11 - 1) with (-1 + Z.of_N lv) by lia.
        rewrite EO in SCO2.
        replace (0 + 5) with 5 in MF2 by lia.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A01_tail.tail01 RESV librep hp AI glob_shzA note_siteA_r2 report_siteGP_r2
                  KEEP acct_post_clamp_r2A LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF HEAPFK
                  F RNG RNG' d d' s' m m1 m2 c1 LA1 LBL1 errv2 5 (-1 + Z.of_N lv) (zlength inb) rcv (zlength out) (A2 + 16) out j40
                  s0 z5 z6 z7 z14 z15 z16 z17 x25 z28 z29 z30 z31 FR2 fc2).
        * exact AOK.
        * exact ES1.
        * exact ETOP.
        * exact FP.
        * exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK1 FPK2).
        * exact NOK.
        * exact NLE.
        * exact NSK.
        * exact (proj1 AR).
        * exact (proj2 AR).
        * exact RV.
        * exact MO2.
        * exact DI2.
        * exact MF2.
        * lia.
        * exact PS1.
        * exact SK1.
        * exact BR1.
        * exact SB51.
        * exact PRW.
        * exact PR02.
        * exact DL2.
        * exact SH2.
        * exact SCO2.
        * exact OUTB.
        * exact OUTR.
        * lia.
        * reflexivity.
        * exact RCR.
        * lia.
        * lia.
        * exact FC2.
    - (* ==== the flag clear: compress(sc_out, &destLen, sc_in, n) ==== *)
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A1_callA.au01_call1 RESV librep hp AI glob_shzA INF_IMG LAWS ACI_GOTSTD ACI_STDC
                HCI ZCL GS_TT GS_CK VERSC LR_FRAMEs LR_VM LR_LBL FKSHW
                F RNG1 m m1 d d1 s c1 LA1 LBL1 errv1 lv dlen 0
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE
                (A1 + 16) (A2 + 16) inb _ FR1 fc1
                x1 x5 x6 x7 s0 x11 x12 x13 x14 x15 x16 x17 (wz lvb) (wz 2) (wz 1) (wz 1) x25 (wz (V_A F + 576)) x28 x29 x30 x31).
      + exact CTX1.
      + exact MI1.
      + exact S440.
      + rewrite EI. exact CIN1.
      + exact S424.
      + rewrite EO. exact COUT1.
      + reflexivity.
      + reflexivity.
      + exact AOKs.
      + exact FP1.
      + exact MO1.
      + exact PR01.
      + exact MF1.
      + lia.
      + exact DI1.
      + exact (proj1 AR).
      + exact PCFE1.
      + exact RV.
      + exact SM2.
      + exact FC1.
      + exact BY1.
      + exact FB1.
      + exact INL1.
      + exact DLR1.
      + exact BW1.
      + exact SB41.
      + intros rcv out d' s' RNG' m2 errv2 FR2 fc2 z5 z6 z7 z14 z15 z16 z17 z28 z29 z30 z31
               FC2 FPK2 MO2 PRW PR02 DL2 OUTB SCO2 OUTL OUTR RCR SH2 DI2 MF2 EP2 EPC2 EFE2.
        rewrite EO in SCO2.
        replace (0 + 5) with 5 in MF2 by lia.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A01_tail.tail01 RESV librep hp AI glob_shzA note_siteA_r2 report_siteGP_r2
                  KEEP acct_post_clamp_r2A LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF HEAPFK
                  F RNG RNG' d d' s' m m1 m2 c1 LA1 LBL1 errv2 5 Z_DEFAULT_COMPRESSION (zlength inb) rcv (zlength out) (A2 + 16) out j40
                  s0 z5 z6 z7 z14 z15 z16 z17 x25 z28 z29 z30 z31 FR2 fc2).
        * exact AOK.
        * exact ES1.
        * exact ETOP.
        * exact FP.
        * exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK1 FPK2).
        * exact NOK.
        * exact NLE.
        * exact NSK.
        * exact (proj1 AR).
        * exact (proj2 AR).
        * exact RV.
        * exact MO2.
        * exact DI2.
        * exact MF2.
        * lia.
        * exact PS1.
        * exact SK1.
        * exact BR1.
        * exact SB51.
        * exact PRW.
        * exact PR02.
        * exact DL2.
        * exact SH2.
        * exact SCO2.
        * exact OUTB.
        * exact OUTR.
        * lia.
        * reflexivity.
        * exact RCR.
        * split; [apply Z.leb_le| apply Z.ltb_lt]; vm_compute; reflexivity.
        * lia.
        * exact FC2.
  Qed.
End ArmAU01.

(* ===================================================================================================================== *)
(** ** THE ROW: AU_A01 at the LibRepA instance (RA-1 edition 2; the fixed statement D17b/DUAU/Tr2/Seg/AU_A01.v)          *)
(* ===================================================================================================================== *)
Section ArmAU01I.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  Variable INF_IMG : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation HBa p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
  #[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI.
  Hypothesis ZCL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.zc_libDA AI RESV INF_IMG.
  Hypothesis GS_TT : forall L RNG st LB m, AHEAPa L RNG st LB m -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.trees_tab_shz m.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  Hypothesis VERSC : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_C [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_C) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_C vk /\ 0 <= vk < 256.
  Hypothesis FKSHW : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ).
  Hypothesis STAGE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_siteAo_r2_stmt LIB HPA AI glob_shzA.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIB HPA AI glob_shzA.
  Hypothesis report_siteGP_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.report_siteGP_r2.report_siteGP_r2_stmt LIB HPA AI glob_shzA.
  Hypothesis KEEP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.keep_siteA_stmt RESV LIB HPA AI glob_shzA.
  Hypothesis acct_post_clamp_r2A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_clamp_r2A_stmt LIB HPA AI glob_shzA.
  Hypothesis HEAPFK : forall L RNG st LB m p A n, AHEAPa L RNG st LB m -> In (HBa p A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= A.
  Hypothesis Z1 : zstepD 1%N = @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_compress PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa.
  (** the budget and block keeps at 1 (   ; BudConcA / BlkConcA at the composition) *)
  Hypothesis BK1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 1%N.
  Hypothesis BKK1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 1%N.

  Theorem AU_A01_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01.AU_A01_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
                           AI glob_shzA exit_kitA.
  Proof.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibRepFullA.lib_lawsA_full as LL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A01.AU_A01_stmt.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_ofT0; [exact BK1| exact BKK1|].
    eapply (arm1_T RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB HPA AI glob_shzA exit_kitA INF_IMG LAWS ACI_GOTSTD ACI_STDC
              HCI ZCL GS_TT GS_CK VERSC).
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_frameA _ _ LL).
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_frame_sA _ _ LL).
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_vmA _ _ LL).
    - intros m d ps LA LBL (HA & _ & _ & LRL & _). exact LRL.
    - exact FKSHW.
    - exact STAGE.
    - exact note_siteA_r2.
    - exact report_siteGP_r2.
    - exact KEEP.
    - exact acct_post_clamp_r2A.
    - exact HEAPFK.
    - exact Z1.
  Qed.
End ArmAU01I.
