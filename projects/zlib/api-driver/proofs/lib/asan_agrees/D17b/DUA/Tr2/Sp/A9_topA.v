(*           (           )             WHOLE RETARGET to the r2 ASan pin (api r2         , ASan         ,
   lps         ) of 11-15         D17b/DUA/Sp/A9_topA.v (md5                                 ); names kept (   (c)); module paths by                  
   Row A_A09's top (the arm statement from the head, the calls, the join).
   RE-STATED over my r2 walk A9_segA (                 ;        l.501: the FIXED row statement Seg/A_A09 does not
   change; this text's theorem is r2 ArmStmtAS.arm_stmtAxTS at k = 9, which ArmBudAS.arm_stmtAxTSB_of0 lifts to it).
   REGISTER / SLOT MAP, 11-15 -> r2 (symbol plus offset only):
   (a) the row statement's register file (r2 ArmStmtA.arm_regsA, l.745): the op index s5 -> s4 (the premise
       s4 = wz 9); s6 and s10 are no longer free (r2 fixes s6 = SHB, s7 = shadow_of FB, s8 = FB + 160, s9 = V + 576,
       s10 = V, s11 = V + 192); the free registers are ra gp tp t0 t1 t2 s0 a0 .. a7 s2 s3 s4 s5 t3 .. t6;
   (b) the op index is parked in the frame word 424 (11-15: 496), right after the first read (A9_topPA);
   (c) the clamp entry is target_run + 0x5660 (11-15: + 0x58e8), reached by falling through from the arm's end + 0x565c
       (s4 := the op index from 424, s8 = the raw return value); r2 A_tr_closeA.arm_clampQA has no s10 argument;
   (d) the two pieces' register arguments follow (a): A9_topZA.arm9_headA takes ra t0 t1 t2 s0 a0 .. a7 s2 s3 s5
       t3 .. t6 (11-15: .. s2 s3 s4 s6 s10 ..); A9_topKA.p9_callsA takes s0 (11-15: s0 s10);
   (e) at deflatePending's entry (headA's continuation = callsA's conclusion,         's drafts       , headA.stmt
       40f9c916 / callsA.stmt bf7be800): a4 = FB + 192 (&l2, from the frame word 200) is no longer free, so the binder
       y14 goes; s6 SHB, s7 shadow_of FB, s8 = 2, s9 V + 576, s10 V, s11 V + 192 (11-15: s6 = 2, s7 shadow, s8 SHB,
       s9 = 1, s10 free, s11 V).
   Pieces ZA / JA / KA: second writer          (                 ). *)
(*                   (G2 piece 4, the ASan ORIGINAL image, dsl_step inlined in target_run): ARM 9's TOP
   (op_def_prime):       's contract statement ArmStmtAS.arm_stmtAxTS at k = 9, at the CONCRETE representation
   (the     's word of       ).
   THE COMPOSITION: A_tr_closeA.implMDA_bindDA splits the arm's action at the clamp entry;
   the walk to it is two pieces: A9_topZA.arm9_headA (the entry to deflatePending's entry: want_def, the three
   inlined reads, the op index parked in its frame word, the two locals into scope; no stream: SKIP, closed
   there) and A9_topKA.p9_callsA (the first deflatePending, the reset with the inlined dsl_hset when the handle is
   used or bytes are pending, deflatePrime, the second deflatePending, the note, the locals out of scope, the clamp
   entry: over A9_topJA.p9_joinA / p9_exitA); the close is A_tr_closeA.arm_clampQ_closeA (the accounting).
   Section hypotheses: the arm-family equation, the representation's two laws and the shadow law in the contract's
   forms, the sites and library statements not yet proved in the Orig world (want_def, deflatePending,
   deflateReset, deflatePrime, the re-file, the note), the two image ranges of the stdout FILE and its buffer.
   No unproved lemma and no assumed constant (r2 port: the 11-15 sentence reworded for the forbidden-word gate). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader ZApiMisc.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem Nodes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit Callee6a FrameA Segs6a FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_notecntL A10_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_nsiteSo A_rsiteSo RelroLawsA A_zallocA A_hsiteS A_nsiteS A_rsiteS ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A10_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASegKitA A_tr_tailA A_tr_closeA ASpKitS ASpPres AFrameWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
Local Notation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wdsiteS A9_topZA A9_topKA A_refileS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdStmt2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS.

Section DefPrime9A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).

  (** the arm-family equation, at the ASan allocator and stdout *)
  Hypothesis Z9 : zstepD 9%N = ZArmsGen.op_def_prime (amallocD RESV) afreeD psa_so set_so_psa.
  (** the representation's frame and VM laws and the shadow law, in the contract's forms *)
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, LIB m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> LIB m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, LIB m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> LIB m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the sites: want_def ; deflatePending ; deflateReset ; deflatePrime ; the re-file ; the note *)
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIB LibRepA.hpA AI glob_shzA.
  Hypothesis PEND : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflatePending_stmtA.
  Hypothesis RESET : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflateReset_stmtA.
  Hypothesis PRIME : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflatePrime_stmtA.
  Hypothesis REFILE : A_refileS.refile_defA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI
                        glob_shzA.
  Hypothesis NSITE : A_nsiteSo.note_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.

  (** THE STATEMENT:       's ArmStmtAS.arm_stmtAxTS at k = 9 *)
  Theorem defprime9_A :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS RESV zstepD zkill_def zkill_inf zser_def zser_inf
      LIB LibRepA.hpA AI glob_shzA exit_kitA 9%N.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP MCx FSV AF AK DI RP BOK BLE BSK NB0 ARS -> -> -> FRM XK SMF2 TR S0B.
    pose proof RP as [ROOM PLP].
    (* ==== the split: the walk to the clamp entry, then       's close ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (A_tr_closeA.arm_clampQA LIB LibRepA.hpA AI glob_shzA F RNG 9%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A)
                 s0)).
    2: { intros a d' s' RNG' ms' HQ.
         eapply (A_tr_closeA.arm_clampQ_closeA LIB LibRepA.hpA AI glob_shzA LR_FRAMEc LR_VM GS_FRAME ACI_FILE ACI_BUF);
           [ exact AOK | exact ESP | reflexivity | exact BOK | exact BLE | exact BSK | exact HQ ]. }
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 9%N d) with (zstepD 9%N d).
    (* ==== the head: the entry to deflatePending's entry (A9_topZA.arm9_headA) ==== *)
    eapply (@A9_topZA.arm9_headA rc RESV zstepD AI glob_shzA Z9 LR_FRAMEc LR_VM GS_FRAME ACI_FILE ACI_BUF WSITE
              F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m);
      [ exact AOK | exact ESP | exact FP | exact MCx | exact FSV | exact AF | exact AK | exact DI | exact RP | exact ARS
      | exact FRM | ].
    intros RNG1 d1 d3 s1 mZ m5 c1 c3 LA LBL errv slot hn z ds pv b0 b1 b2 FR3 fc3
           y5 y6 y7 y13 y15 y16 y17 y28 y29 y30 y31
           FPK1 FP1 PRZ MF6 DI1 AX REST5 S22 S24 CLP CLB SLT NTH PWSL PVR HNR B0R B1R B2R FC3 MVH.
    (* ==== the calls: to the clamp entry (A9_topKA.p9_callsA) ==== *)
    eapply (@A9_topKA.p9_callsA rc AI glob_shzA GS_FRAME ACI_FILE ACI_BUF PEND RESET PRIME REFILE NSITE
              F RNG RNG1 m mZ m5 d d1 d3 s1 c1 c3 LA LBL errv T X sn st h2 fsv slot hn z ds pv b0 b1 b2 s0 FR3 fc3
              y5 y6 y7 y13 y15 y16 y17 y28 y29 y30 y31);
      [ exact AOK | exact ESP | exact FP | exact FSV | exact ROOM | exact PLP | exact FPK1 | exact FP1 | exact PRZ
      | exact MF6 | exact DI1 | exact AX | exact REST5 | exact S22 | exact S24 | exact CLP | exact CLB | exact SLT
      | exact NTH | exact PWSL | exact PVR | exact HNR | exact B0R | exact B1R | exact B2R | exact FC3 | exact MVH ].
  Qed.
End DefPrime9A.
