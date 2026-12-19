(*                      (api r2          PLAIN, pin            , lps         ): the CORE LEMMA of target_run segment P_A01 =
   ARM 1 (OP_COMPRESS): Tr2/ArmStmtP.arm_stmtP 1 (the arm_stmtP-shaped core of            ; P_A01_proof.v lifts it to the fixed
   statement P_A01_stmt = arm_stmtPxB 1 through the shared ArmBud_r2 lift with BK1 / BKK1).
   PORT of the 11-15 D17b/DP/Sp/P_compressO.v (       r1, Theorem compress_O), the same steps in the same order, over the r2
   vocabulary (Tr2/PSpFrame, Tr2/ArmStmtP: V @520, frame 1328, saves @1224, locals @1168, FOUR pscratch bands: scratch CB 80
   @SPF, hn CB 8 @264, line CB 240 @280, locals CB 56 @1168) and the r2 machine walk src/P_A01_walk.v (oc1_s0 .. oc1_s5k).
   r2 frame changes in the proof text: the dlen word SPF+296 -> SPF+280 = the head of the line band (11-15: the middle word of
   the 248-byte hn + S band @288); the hn word @264 is a separate band the arm never writes (carried like the locals band).
   DRAFT: written against the shared names of                       (sites in D17b.DP.Tr2.Sites, frame libraries in
   D17b.DP.Tr2.Sp, P_fr_lib in D17b.DP.Tr2.Pf); it compiles once those exist. Every            marks a name whose r2 shape
   is not published yet.
   SECTION HYPOTHESES (R1,    , R3,    ,    ), each with its 11-15 source (D17b/DP/Sp/P_compressO.v):
     LR_FRAME, LR_FRAME_S, LR_VM (     arm_machP fields lr_frame / lr_frame_s / lr_vm; 11-15 :87-93 srep_def_frame,
       srep_inf_frame, trep_frame, trep_fp through LibRepP.lr_frame_ok / lr_frame_s_ok / lr_vm_ok, :106-107, :827);
     TW : towrite_stmt (:97;    );
     zc_libDP_r2 : zc_libDP (:99 ZC; site                            );
     STAGE : stage_siteP_stmt librep hp (:101; site                                    ,       );
     keep_siteO_stmt_r2 : keep_siteO_stmt_r2_stmt librep hp (:102 KEEP; site                                   ,       );
     note_siteG_r2, report_siteGP_r2 (11-15 lemmas A_noteGO.v:74 / A_reportGO.v proved from TW, used at :498, :609;
       sites                              , report_siteGP_r2.v,       );
     compressBound_seg_r2 : compressBound_seg_r2_stmt (11-15 lemma P_zmisc.compressBound_seg used at P_compressO_head.v:385;
       site                                     ,         );
     tail_generic_r2, acct_from_tailK_r2 : the accounting tail, row P_H1_ACCT (11-15 lemmas P_tails.tail_generic and
       P_infO_lib.acct_from_tailK, :108; site                              ,       );
     Z1 : zstepD 1 = ZArmsGen.op_compress ... (:104; R4: r2 dsl.c op_compress = the 11-15 model, unchanged).
   Closed proofs only (no open goal, no assumed constant). *)
(* Modified by Theorem Labs, 2026-12. Share the output cells and reported lengths. *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Stream Require Output.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateHead Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs Printf_zlines12.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D A12D.   (* before the Sp libraries: PA_model's flagD must win *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.   (*      the one r2 copy *)
(*                   's Tr2 retargets (    paths), same module names as 11-15 *)
(* the modules whose names arm 1 uses (                         over the 11-15 text): P_arm_lib (implMD_bind_cps), PA_fr_lib,
   PA_hnO, PA_lib, PA_minv, PA_minvR, PA_minvRS, PA_model, PA_mut (u16_pre_next), PA_a26 (bounded_sim ...); P_infO_lib's small helpers are local (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_aflag
     PA_fr_lib PA_lib PA_minv PA_model PA_hnO PA_minvR PA_minvRS.   (* P_arm_lib / PA_mut / PA_a26 / P_infO_lib names: local (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg.A01 Require Import P_A01_walk A01Lib A01Seams A01_C_CALL1 A01_C_CALL2.   (* the r2 walk and its verbatim kit (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zc_libDP_r2 compressBound_seg_r2 stage_consts_r2 stage_siteP_stmt_r2 keep_siteO_stmt_r2 acct_tailK_r2 note_siteG_r2 report_siteGP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen SpinePure ArmKitP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** an address the library call may write (zc_libDP_r2's zcX at slc = 0): the destination, the dlen word, the tick counter *)
Ltac zcx_outC := unfold zcX, PAEF_BLOCK; intros aZ HaZ HXZ; destruct HXZ as [HXZ|[HXZ|[[HXZ0 HXZ]|HXZ]]];
  [ | | exfalso; exact (HXZ0 eq_refl) | ].


Section Arm1O.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (**      the librep laws this arm uses, in Tr2/ArmStmtP.arm_machP's field shapes (lr_frame, lr_frame_s, lr_vm) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).
  (** rl's stdio (__towrite) for the notes and the report (   ) *)
  Hypothesis TW : towrite_stmt.
  (** the one-shot compress entry points (callee level): the r2 site zc_libDP_r2 *)
  Hypothesis zc_libDP_r2 : zc_libDP.
  (** the stage site and the keep site (      's r2 sites) *)
  Hypothesis STAGE : stage_siteP_stmt librep hp.
  Hypothesis keep_siteO_stmt_r2 : keep_siteO_stmt_r2_stmt librep hp.
  (** the two notes and the report (      's r2 sites; 11-15 lemmas A_noteGO.note_siteG / A_reportGO.report_siteGP from TW) *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  (** the callee walk of compressBound (        's r2 site) *)
  Hypothesis compressBound_seg_r2 : compressBound_seg_r2_stmt.
  (** the arm family has gs's op_compress at index 1 *)
  Hypothesis Z1 : zstepD 1%N = ZArmsGen.op_compress raw_malloc raw_free ps_so set_so_ps.
  (** the accounting tail, row P_H1_ACCT:       's site acct_tailK_r2 (11-15 P_tails.tail_generic, P_infO_lib.acct_from_tailK) *)
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.

  Theorem compress_O : @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 1%N.
  Proof.
    unfold arm_stmtP.
    (* r2: s10 is no longer a binder of arm_stmtP (Tr2/ArmStmtP: s10 = cfg_len, handed back) *)
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    (* ---- open the invariant and the scratch bands ---- *)
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    (* r2: librep is opaque (   ), nothing to destruct in LR *)
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (hn & SBH) & (hl & SB1) & (loc & SB2)). unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in SBH, SB1, SB2.
    (* the scratch blocks: sc_in (A1), sc_out (A2) *)
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; inlst).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; inlst).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (G1 & G2 & G3 & G4 & G5). cbn in G1, G2, G3, G4, G5.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC) as [SI0 SCCr]. cbn [cells_size csize Nat.add] in SCCr.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCCr) as [SO0 _]. cbn [cells_size csize Nat.add] in SO0.
    replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO0 by lia.
    clear SCCr.
    (* ---- the model: split off the accounting; the arm's own step is op_compress ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 1%N d) with (zstepD 1%N d).
    rewrite Z1. unfold ZArmsGen.op_compress.
    unfold arm_regsP. rewrite <- P_C1_ENTRY_arm. unfold wz in *.
    (* ==== t <- zget: both scratch buffers present ==== *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_fr_lib.implMD_pure_bind.
    cbn [fst snd]. rewrite T1, T2. cbn [negb andb].
    (* ==== + 0xabc: the two NULL tests (never taken: sc_in / sc_out point into the arena), stage_bytes's call ==== *)
    apply implM_prefix'.
    eapply (oc1_s0 _ (ac_sp F) (A1 + 16) (A2 + 16) m FR fc);
      [lia| lia| clear - B1 B4 AH; lia| clear - G1 G4 AH; lia| exact MEMI| exact SI0| exact SO0| | |].
    - intros Z0. exfalso. clear - Z0 B1. lia.
    - intros _ Z0. exfalso. clear - Z0 G1. lia.
    - intros _ _. apply evt_done.
      (* ==== inb <- stage SC_IN K_RAW (unit-d's A_stageO site, sp = SPF) ==== *)
      eapply implMD_bind.
      { eapply (STAGE F d st m c (ac_sp F) (A1 + 16) 0%nat K_RAW FR fc);
          [ exact AOK | exact MI | exact DI | lia
          | replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with (PDSL_STATICS + 8) by lia; exact SI0
          | clear - B1 B4 AH; lia | left; reflexivity
          | unfold STAGE_DEPTHP; clear - ALO; lia | lia
          | clear - A16; Z.div_mod_to_equations; lia ]. }
      cbv beta. intros inb d3 st3 ms3 PO3. unfold stage_siteP_stmt_r2.stageP_post in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3 & EH3 & EA3 & K03 & MF03 & DI3
                       & ILEN & IBY & SRCB3 & MU3 & WM3 & PR03).
      rewrite (ret_pc_even P_C1_RET_STAGE) by (unfold P_C1_RET_STAGE; cbn; lia).
      change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU3.
      unfold STAGE_DEPTHP in MU3.
      set (n := zlength inb) in *.
      assert (NR : 0 <= n <= 8192) by (subst n; pose proof (zlength_nonneg' inb); zlen; lia).
      pose proof K03 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
      (* ---- re-open at m3 ---- *)
      pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      pose proof (u8_pre_ofA hp F d3 st m3 c3 LA3 LBL3 AOK V3 REL3 WF3 CH3 HP3 IB13 IB23 IB33) as (WFC3 & PRE3 & _ & PTOP3).
      pose proof REL3 as (F31 & F32 & F33 & F34 & F35 & F3rest).
      set (P := to_bytes (d_prog d)) in *.
      assert (PB3 : u8ro psegs m3 (mv_prog c3) P).
      { rewrite F31. unfold u8ro. subst P. rewrite <- J3P. exact PAY3. }
      assert (PRE3' : u8_pre (ac_sp F + 520) c3 P) by (subst P; rewrite <- J3P; exact PRE3).
      assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF03); pose proof (mf_fe _ _ _ MF03); lia).
      assert (FOK3 : flag_ok c3).
      { pose proof REL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
        pose proof (vw_bits _ WF3) as RB. pose proof (vw_nbits _ WF3) as RNB. unfold flag_ok. rewrite EB, ENB. lia. }
      assert (PCLE3 : mv_pc c3 <= mv_frame_end c3) by (destruct PRE3' as (_ & _ & _ & _ & _ & X & _); exact X).
      (* r2: the dlen word SPF + 280 = the head of the line band [SPF+280, +520) (split [8; 232]); the hn word SPF + 264 is its
         own band, never written by the arm, carried whole as SH0 (11-15: h0, the head of the 248-byte hn + S band @288);
         the locals band, carried whole *)
      set (h0 := hn) in *. rename SBH into SH0.
      pose proof (rw_cells_split_CB psegs m (ac_sp F + 280) [] 240 hl [] [8; 232]%nat SB1 ltac:(reflexivity)) as SBs.
      cbn [mk_CB_cells app] in SBs.
      lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?b :: CB 232 ?cc :: _) => set (h1 := b) in SBs; set (h2 := cc) in SBs end.
      pose proof (rw_cells_cb_words m (ac_sp F + 280) [] 1 h1 [CB 232 h2] SBs) as SBw.
      cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
      set (w296 := zjunk _) in SBw.
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [DLW SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
      replace (ac_sp F + 280 + 8) with (ac_sp F + 288) in SH2 by lia.
      clear SBw.
      assert (DLW3 : rw_cells psegs m3 (ac_sp F + 280) [C8 (Z_to_bv 64 w296)]).
      { eapply rw_cells_transport; [exact DLW| exact MU3| exact WM3|]. unfold P_V_OFF. cbn. clear - B1 B4 CE ALO AL AH. lia. }
      assert (LOC3 : rw_cells psegs m3 (ac_sp F + 1168) [CB 56 loc]).
      { eapply rw_cells_transport; [exact SB2| exact MU3| exact WM3|]. unfold P_V_OFF. cbn. clear - B1 B4 CE ALO AL AH. lia. }
      assert (SIN3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SI0| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - B1 B2 B3 B4 B5 CE ALO AL AH. lia. }
      assert (SOU3 : rw_cells psegs m3 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [exact SO0| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - B1 B2 B3 B4 B5 CE ALO AL AH. lia. }
      (* the scratch blocks as m3's invariant names them: the same sc_in / sc_out payloads (the statics' cells) *)
      pose proof SCR3 as (T13 & T23 & T33 & T43 & LA03 & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & j1' & j2' & j3' & ELA3 & SCC3 & J13 & J23 & J33).
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC3) as [SI3' SCC3r]. cbn [cells_size csize Nat.add] in SCC3r.
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC3r) as [SO3' _]. cbn [cells_size csize Nat.add] in SO3'.
      replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO3' by lia. clear SCC3r.
      assert (IN1L3 : In (p1', A1', 8208) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; inlst).
      assert (IN2L3 : In (p2', A2', 16400) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; inlst).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN1L3) as (B1' & B2' & B3' & B4' & B5'). cbn in B1', B2', B3', B4', B5'.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN2L3) as (G1' & G2' & G3' & G4' & G5'). cbn in G1', G2', G3', G4', G5'.
      assert (A1E : A1' = A1).
      { pose proof (rw_cells_C8_lit_eq _ _ _ _ SIN3 SI3' ltac:(clear - B1 B4 AH; lia) ltac:(clear - B1' B4' AH; lia)) as EA. lia. }
      assert (A2E : A2' = A2).
      { pose proof (rw_cells_C8_lit_eq _ _ _ _ SOU3 SO3' ltac:(clear - G1 G4 AH; lia) ltac:(clear - G1' G4' AH; lia)) as EA. lia. }
      subst A1' A2'. clear SI3' SO3'.
      pose proof (scr_last_sep st (ac_lb F) LA3 LBL3 LA03 m3 _ _ _ _ _ HP3 ELA3 ltac:(apply in_or_app; right; right; right; left; reflexivity)) as D12. cbn in D12.
      (* ==== the model up to the first flag: the lets (in_n, the bound), f1 <- dsl_flag ==== *)
      cbv beta zeta.
      eapply (implMD_run_bind OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_model.flagD);
        [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_model.dsl_flag_run|].
      pose proof (flag_sim hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3) as (KF4 & RELf & WFf & K3f).
      rewrite J3P in KF4, RELf. fold P in KF4, RELf.
      pose proof (flagD_mf d3 PC3) as MF3f. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_model.flagD_dinv d3 DI3) as DIf.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_model.flagD d3) as [f1 df1] eqn:EF4. cbn [fst snd] in KF4, RELf, WFf, K3f, MF3f, DIf |- *.
      set (cf1 := flag_vmc c3 P) in *.
      assert (PCf : d_pc df1 <= d_fe df1) by exact (mf_pcfe _ _ _ MF3f).
      assert (PREf : u8_pre (ac_sp F + 520) cf1 P) by exact (flag_pre_next _ c3 P PRE3').
      assert (FOKf : flag_ok cf1) by exact (flag_ok_next c3 P FOK3 PCLE3).
      (* ==== THE JOIN at + 0x3028: the rest of the arm, over any dlen and any V record there ==== *)
      lazymatch goal with
      | |- implM ?sg (bindD _ ?k _) ?stx ?Q
             (MS (mkR _ ?r2 ?r3 ?r4 ?r5 ?r6 ?r7 _ ?r9 _ _ _ _ _ _ _ ?r17 ?r18 ?r19 ?r20 ?r21 ?r22 ?r23 ?r24 ?r25 ?r26 ?r27 ?r28 ?r29 ?r30 ?r31)
                 ?FRx _ ?fcx None _ ?romx) =>
          assert (REST : forall (dl : Z) (d4 : DS) (c4 : vmc) (m4 : mem) (z15' z16' : word),
                     0 <= dl <= 16384 ->
                     vm_rel hp (ac_pay F) (ac_cfg F) d4 c4 -> vm_wf d4 -> dkeep d3 d4 -> mf 0 d3 d4 -> dinv d4 ->
                     VAT psegs m4 (ac_sp F + 520) c4 -> u8ro psegs m4 (mv_prog c3) P -> mem_inv psegs m4 ->
                     munch [(ac_sp F + 520 + 16, ac_sp F + 520 + 24); (ac_sp F + 520 + 576, ac_sp F + 520 + 584)] m3 m4 ->
                     wmono psegs m3 m4 ->
                     u8_pre (ac_sp F + 520) c4 P -> flag_ok c4 ->
                     mv_prog c4 = mv_prog c3 -> mv_prog_len c4 = mv_prog_len c3 -> mv_arena c4 = mv_arena c3 -> mv_h c4 = mv_h c3 ->
                     implM sg (k dl d4) stx Q
                       (MS (mkR (Z_to_bv 64 P_C1_RET_CB) r2 r3 r4 r5 r6 r7 (Z_to_bv 64 n) r9 (Z_to_bv 64 dl)
                                (Z_to_bv 64 (mv_bits c4)) (Z_to_bv 64 (mv_nbits c4)) (Z_to_bv 64 (mv_frame_end c4)) (Z_to_bv 64 (mv_pc c4))
                                z15' z16' r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31)
                           FRx (Z_to_bv 64 P_C1_MID) fcx None m4 romx))
      end.
      { intros dl d4 c4 m4 z15' z16' DLR REL4 WF4 K34 MF34 DI4 V4 PB4 MI4 MU34 WM34 PRE4 FOK4 EPG4 EPL4 EAR4 EHV4.
        cbv beta.
        assert (PC4 : d_pc d4 <= d_fe d4) by exact (mf_pcfe _ _ _ MF34).
        pose proof K34 as (K4P & _).
        (* ==== lv <- dsl_choice 11 (the model) ==== *)
        eapply (implMD_run_bind _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD.A26D.choiceD 11));
          [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD.A26D.dsl_choice_run|].
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d4 c4 REL4 WF4) as (UBV & REL4c & WF4c & K44c).
        rewrite K4P, J3P in UBV. fold P in UBV.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_model.u8D_prstep d4) as PS4c.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD.A26D.choiceD.
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD.A26D.u8D d4) as [bch d4c] eqn:EU8. cbn [fst snd] in UBV, REL4c, WF4c, K44c, PS4c |- *.
        lazymatch goal with |- context [if (11 =? 0)%N then ?xa else ?xb] => change (if (11 =? 0)%N then xa else xb) with xb end.
        set (lv := (Z.to_N bch mod 11)%N) in *.
        set (c4c := set_pc c4 (u8_pc c4)) in *.
        assert (BCH : 0 <= bch < 256) by (rewrite UBV; apply u8_val_range).
        assert (ELV : -1 + Z.of_N lv = u8_val c4 P mod 11 - 1).
        { subst lv. rewrite <- UBV. rewrite N2Z.inj_mod. rewrite Z2N.id by lia. change (Z.of_N 11) with 11. lia. }
        assert (LVB : -1 <= -1 + Z.of_N lv <= 9).
        { rewrite ELV. pose proof (Z.mod_pos_bound (u8_val c4 P) 11 ltac:(lia)) as MB. clear - MB. lia. }
        pose proof (prstep_mf _ _ PS4c PC4) as MF44c. pose proof (prstep_dinv _ _ PS4c PC4 DI4) as DI4c.
        assert (PC4c : d_pc d4c <= d_fe d4c) by exact (mf_pcfe _ _ _ MF44c).
        pose proof K44c as (K4cP & _).
        (* ==== f2 <- dsl_flag (the model) ==== *)
        eapply (implMD_run_bind OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_model.flagD);
          [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_model.dsl_flag_run|].
        pose proof (flag_sim hp (ac_pay F) (ac_cfg F) d4c c4c REL4c WF4c) as (KF5 & REL5 & WF5 & K4c5).
        rewrite K4cP, K4P, J3P in KF5, REL5. fold P in KF5, REL5.
        pose proof (flagD_mf d4c PC4c) as MF4c5. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_model.flagD_dinv d4c DI4c) as DI5.
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_model.flagD d4c) as [f2 d5] eqn:EF5. cbn [fst snd] in KF5, REL5, WF5, K4c5, MF4c5, DI5 |- *.
        set (c5 := flag_vmc c4c P) in *.
        cbv beta zeta.
        assert (K45 : dkeep d4 d5) by (eapply dkeep_trans; [exact K44c| exact K4c5]).
        assert (MF45 : mf 0 d4 d5) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF44c| exact MF4c5| lia| lia]).
        (* the arm's own cells at m4 *)
        assert (DLW4 : rw_cells psegs m4 (ac_sp F + 280) [C8 (Z_to_bv 64 w296)]) by (eapply rw_cells_transport; [exact DLW3| exact MU34| exact WM34| cbn; lia]).
        assert (SIN4 : rw_cells psegs m4 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
        { eapply rw_cells_transport; [exact SIN3| exact MU34| exact WM34|]. unfold PDSL_STATICS. cbn. clear - CE ALO AL AH. lia. }
        assert (SOU4 : rw_cells psegs m4 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
        { eapply rw_cells_transport; [exact SOU3| exact MU34| exact WM34|]. unfold PDSL_STATICS. cbn. clear - CE ALO AL AH. lia. }
        (* ---- the facts the library call needs, at any m5 the head's last segment leaves (its stores: V's cursor, bits and
                nbits words, the dlen word) ---- *)
        assert (IN1 : In (p1', A1, 8208) LA3) by (rewrite ELA3; apply in_or_app; right; inlst).
        set (W45 := [(ac_sp F + 520 + 16, ac_sp F + 520 + 24); (ac_sp F + 520 + 576, ac_sp F + 520 + 584); (ac_sp F + 280, ac_sp F + 288)]).
        assert (SI0' : scr_ivs LA3 []) by (intros iv []).
        assert (M5F : forall m5, munch W45 m4 m5 -> wmono psegs m4 m5 ->
                   RHEAP st (ac_lb F ++ LA3 ++ LBL3) m5 /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m5 d3 /\ rw_cells psegs m5 RERRNO [C4 errv3]
                   /\ rauxv_ok m5 (ac_ab F) /\ stk psegs m5 (ac_lo F) (ac_sp F) /\ prelro_cells0 m5
                   /\ bytes_at psegs m5 (A1 + 16) (to_bytes inb) /\ rw_cells psegs m5 (A2 + 16) [CB 16384 j2']).
        { intros m5 MU45 WM45.
          assert (MU35 : munch W45 m3 m5).
          { eapply munch_trans; [eapply munch_weaken; [| exact MU34]| exact MU45]. unfold sub_fp, W45. cbn [outside]. intros; lia. }
          assert (WM35 : wmono psegs m3 m5) by (eapply wmono_trans; [exact WM34| exact WM45]).
          assert (WA35 : warm W45 (ac_lo F) (ac_sp F + 1224) []).
          { subst W45. apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|]. apply warm_nil. }
          split; [exact (RHEAP_frame_arm W45 (ac_lo F) (ac_sp F + 1224) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35)|].
          split; [exact (aef_cells_frame_arm W45 (ac_lo F) (ac_sp F + 1224) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 d3 AEF3)|].
          split; [exact (errno_frame_arm W45 (ac_lo F) (ac_sp F + 1224) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 errv3 ERR3)|].
          split; [exact (rauxv_ok_frame_arm W45 (ac_lo F) (ac_sp F + 1224) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 (ac_ab F) ltac:(lia) AUX3)|].
          split; [eapply stk_transport_disjoint; [exact ST3| exact MU35| exact WM35| subst W45; cbn; lia]|].
          split; [exact (prelro_cells0_frame_arm W45 (ac_lo F) (ac_sp F + 1224) [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 UR3)|].
          split; [eapply bytes_at_transport; [exact SRCB3| exact MU35|]; subst W45; rewrite to_bytes_length; cbn; zlen;
                  repeat split; try exact I; clear - B1 B4 CE ALO AL AH ILEN; lia|].
          eapply rw_cells_transport; [exact J23| exact MU35| exact WM35| rewrite cs16384O; subst W45; cbn; clear - G1 G4 CE ALO AL AH; lia]. }
        (* ==== + 0x3028: dlen stored, the choice, the second flag, the call's arguments ==== *)
        apply implM_prefix'. unfold wz.
        eapply (oc1_s1b _ (ac_sp F) dl n (A1 + 16) (A2 + 16) c4 P (Z_to_bv 64 w296) m4);
          [ clear - AL AH CE ALO AAB AB47; lia | clear - AL AH CE ALO AAB AB47; lia | clear - DLR; lia | clear - NR; lia | clear - B1 B4 AH; lia | clear - G1 G4 AH; lia
          | exact V4 | rewrite EPG4; exact PB4 | exact MI4 | exact PRE4
          | rewrite EPG4, EPL4, F31, F32; clear - PTOP3 CE ALO AL; unfold zlength in *; lia
          | exact FOK4 | exact DLW4 | exact SIN4 | exact SOU4 | | ].
        + (* ===== the flag clear: compress(sc_out, &dlen, sc_in, n) ===== *)
          intros m5 z14'' z15'' z16'' FV0 V5 PB5 MI5 DLW5 MU45 WM45.
          destruct (M5F m5 MU45 WM45) as (HP5 & AEF5 & ERR5 & AUX5 & ST5 & UR5 & SRC5 & DST5).
          fold c4c in FV0. assert (TW0 : f2 = false) by (rewrite FV0 in KF5; destruct f2; [cbv [Z.b2z] in KF5; discriminate KF5| reflexivity]).
          subst f2. cbv beta iota.
          replace (u8_val c4 P mod 11 - 1) with (-1 + Z.of_N lv) by exact ELV.
          apply evt_done.
          assert (K35 : dkeep d3 d5) by (eapply dkeep_trans; [exact K34| exact K45]).
          pose proof K35 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
          assert (AEF5' : aef_cells psegs PAEF_BLOCK PAEF_EXT m5 d5) by (unfold aef_cells in *; rewrite E5C, E5S, E5N; exact AEF5).
          (* the destination: sc_out's first dl bytes *)
          assert (E16384 : sum_nat [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] = 16384%nat)
            by (cbn [sum_nat]; transitivity (Z.to_nat 16384); [clear - DLR; lia| vm_compute; reflexivity]).
          pose proof (rw_cells_split_CB psegs m5 (A2 + 16) [] 16384 j2' [] [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] DST5 E16384) as DSTs.
          cbn [mk_CB_cells app] in DSTs.
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) DSTs) as [DSTlo DSThi]. clear DSTs.
          pose proof (vw_alloc_n _ WF5) as ALN5.
          (* ==== the library call (M2's statement, callee level, sp = SPF) ==== *)
          eapply implMD_bind.
          { eapply ((zc_compress zc_libDP_r2) d5 st (ac_lb F ++ LA3 ++ LBL3) m5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (ac_lo F) (ac_ab F)
                      (A2 + 16) (ac_sp F + 280) (A1 + 16) dl inb (firstn (Z.to_nat dl) j2') errv3);
              rewrite ?unsigned_lit by (clear - CE AL ALO AAB AB47; lia);
              first [ exact UR5 | exact HP5 | exact AEF5' | exact ERR5 | exact AUX5 | exact MI5 | exact ST5 | exact CE | exact FRM | exact SRC5 | exact IBY
                    | exact DSTlo | exact DLW5 | exact (vw_sched32 _ WF5) | exact (vw_cfg _ WF5) | reflexivity | idtac ].
            all: try (unfold ZC_STACK_P; clear - ALO; lia).
            all: try (clear - AAB AB47; lia).
            all: try (clear - A16; Z.div_mod_to_equations; lia).
            all: try (rewrite E5N, J3N; unfold ZC_TICKS; clear - ALN5 E5N J3N RM2; lia).
            all: try (clear - NR; lia). all: try (clear - B1; lia). all: try (clear - DLR; lia). all: try (clear - G1; lia).
            all: try (clear - LVB; lia).
            all: try (right; right; exists (p1', A1, 8208); split; [exact IN1L3| cbn; clear - NR; lia]).
            all: try (right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]).
            all: try (left; clear; lia).
            all: try (clear - ALO CE AL; lia).
            all: try (clear - D12 NR DLR; lia).
            all: try (right; clear - G4 CE AL ALO DLR; lia). all: try (right; clear - B4 CE ALO NR; lia).
            all: try (destruct G5 as [G5x|G5x]; [left| right]; clear - G5x DLR; lia).
            all: try (clear - G4 DLR CE AL ALO AAB; lia).
            all: try (clear - B4 NR CE AL ALO AAB; lia).
            all: try (destruct B5 as [B5x|B5x]; [left| right]; clear - B5x NR; lia).
            all: fail "zside". }
          cbv beta. intros [[rcv out] dlen'] d6 st6 ms6 PO. cbv beta iota in PO. unfold zc_post in PO.
          destruct PO as (w0 & w1 & w2 & y1 & y2 & y3 & y4 & y5' & y6' & y7' & w3 & w4 & w5 & w6 & FR6 & fc6 & m6 & errv6 & junk6 & -> & FC6 & HP6 & SO6 & ED6 & TK6 & AEF6 & MI6 & ST6 & ERR6 & AUX6
                          & Answer).
          apply Output.receive in Answer.
          destruct Answer as (OL & OB & DST6 & DLC6 & SLC6 & PR6 & RCR & EDL6 & _ & SLR).
          cbn [Output.length_fact] in EDL6.
          rewrite ?unsigned_lit in ST6, PR6 by (clear - CE AL ALO AAB AB47; lia).
          exact (C_CALL1_proof zstepD zkill_def zkill_inf zser_def zser_inf librep hp LR_FRAME LR_FRAME_S LR_VM TW zc_libDP_r2 STAGE keep_siteO_stmt_r2 note_siteG_r2 report_siteGP_r2 compressBound_seg_r2 Z1 tail_generic_r2 acct_from_tailK_r2 F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s11 t3 t4 t5 t6 FR fc m AOK c MI scr SB0 hn SH0 hl SB1 loc SB2 DI ROOM NOK NLE NSK NB0 FRM LA LBL errv V REL WF BAND CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX A16 CE ALO AAB AB47 INB PKC AL AH WFC PRE PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCC J1 J2 J3 IN1L IN2L B1 B2 B3 B4 B5 G1 G2 G3 G4 G5 SI0 SO0 inb d3 y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 m3 c3 MC3 EH3 EA3 K03 MF03 DI3 ILEN IBY SRCB3 MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 errv3 V3 REL3 WF3 BAND3 CH3 SCR3 HP3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 MEMI3 ST3 AUX3 WFC3 PRE3 PTOP3 F31 F32 F33 F34 F35 F3rest PB3 PRE3' PC3 FOK3 PCLE3 DLW SH2 DLW3 LOC3 SIN3 SOU3 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 J23 ELA3 SCC3 J33 IN1L3 IN2L3 B2' B1' B3' B5' B4' G2' G1' G3' G5' G4' D12 f1 df1 EF4 KF4 RELf WFf K3f MF3f DIf PCf PREf FOKf dl d4 c4 m4 z15' z16' DLR REL4 WF4 K34 MF34 DI4 V4 PB4 MI4 MU34 WM34 PRE4 FOK4 EPG4 EPL4 EAR4 EHV4 PC4 K4P bch d4c EU8 UBV REL4c WF4c K44c PS4c BCH ELV LVB MF44c DI4c PC4c K4cP d5 KF5 EF5 REL5 WF5 K4c5 MF4c5 DI5 K45 MF45 DLW4 SIN4 SOU4 IN1 SI0' M5F m5 z14'' z15'' z16'' FV0 V5 PB5 MI5 DLW5 MU45 WM45 HP5 AEF5 ERR5 AUX5 ST5 UR5 SRC5 DST5 K35 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE AEF5' E16384 DSTlo DSThi ALN5 rcv out dlen' d6 st6 w0 w1 w2 y1 y2 y3 y4 y5' y6' y7' w3 w4 w5 w6 FR6 fc6 m6 errv6 junk6 FC6 HP6 SO6 ED6 TK6 AEF6 MI6 ST6 ERR6 AUX6 OL OB DST6 DLC6 SLC6 PR6 RCR EDL6 SLR).
        + (* ===== the flag set: compress2(sc_out, &dlen, sc_in, n, level) ===== *)
          intros m5 z15'' z16'' FV0 V5 PB5 MI5 DLW5 MU45 WM45.
          destruct (M5F m5 MU45 WM45) as (HP5 & AEF5 & ERR5 & AUX5 & ST5 & UR5 & SRC5 & DST5).
          fold c4c in FV0. assert (TW0 : f2 = true) by (rewrite FV0 in KF5; destruct f2; [reflexivity| cbv [Z.b2z] in KF5; discriminate KF5]).
          subst f2. cbv beta iota.
          replace (u8_val c4 P mod 11 - 1) with (-1 + Z.of_N lv) by exact ELV.
          apply evt_done.
          assert (K35 : dkeep d3 d5) by (eapply dkeep_trans; [exact K34| exact K45]).
          pose proof K35 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
          assert (AEF5' : aef_cells psegs PAEF_BLOCK PAEF_EXT m5 d5) by (unfold aef_cells in *; rewrite E5C, E5S, E5N; exact AEF5).
          (* the destination: sc_out's first dl bytes *)
          assert (E16384 : sum_nat [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] = 16384%nat)
            by (cbn [sum_nat]; transitivity (Z.to_nat 16384); [clear - DLR; lia| vm_compute; reflexivity]).
          pose proof (rw_cells_split_CB psegs m5 (A2 + 16) [] 16384 j2' [] [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] DST5 E16384) as DSTs.
          cbn [mk_CB_cells app] in DSTs.
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) DSTs) as [DSTlo DSThi]. clear DSTs.
          pose proof (vw_alloc_n _ WF5) as ALN5.
          (* ==== the library call (M2's statement, callee level, sp = SPF) ==== *)
          eapply implMD_bind.
          { eapply ((zc_compress2 zc_libDP_r2) d5 st (ac_lb F ++ LA3 ++ LBL3) m5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (ac_lo F) (ac_ab F)
                      (A2 + 16) (ac_sp F + 280) (A1 + 16) dl (-1 + Z.of_N lv) inb (firstn (Z.to_nat dl) j2') errv3);
              rewrite ?unsigned_lit by (clear - CE AL ALO AAB AB47; lia);
              first [ exact UR5 | exact HP5 | exact AEF5' | exact ERR5 | exact AUX5 | exact MI5 | exact ST5 | exact CE | exact FRM | exact SRC5 | exact IBY
                    | exact DSTlo | exact DLW5 | exact (vw_sched32 _ WF5) | exact (vw_cfg _ WF5) | reflexivity | idtac ].
            all: try (unfold ZC_STACK_P; clear - ALO; lia).
            all: try (clear - AAB AB47; lia).
            all: try (clear - A16; Z.div_mod_to_equations; lia).
            all: try (rewrite E5N, J3N; unfold ZC_TICKS; clear - ALN5 E5N J3N RM2; lia).
            all: try (clear - NR; lia). all: try (clear - B1; lia). all: try (clear - DLR; lia). all: try (clear - G1; lia).
            all: try (clear - LVB; lia).
            all: try (right; right; exists (p1', A1, 8208); split; [exact IN1L3| cbn; clear - NR; lia]).
            all: try (right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]).
            all: try (left; clear; lia).
            all: try (clear - ALO CE AL; lia).
            all: try (clear - D12 NR DLR; lia).
            all: try (right; clear - G4 CE AL ALO DLR; lia). all: try (right; clear - B4 CE ALO NR; lia).
            all: try (destruct G5 as [G5x|G5x]; [left| right]; clear - G5x DLR; lia).
            all: try (clear - G4 DLR CE AL ALO AAB; lia).
            all: try (clear - B4 NR CE AL ALO AAB; lia).
            all: try (destruct B5 as [B5x|B5x]; [left| right]; clear - B5x NR; lia).
            all: fail "zside". }
          cbv beta. intros [[rcv out] dlen'] d6 st6 ms6 PO. cbv beta iota in PO. unfold zc_post in PO.
          destruct PO as (w0 & w1 & w2 & y1 & y2 & y3 & y4 & y5' & y6' & y7' & w3 & w4 & w5 & w6 & FR6 & fc6 & m6 & errv6 & junk6 & -> & FC6 & HP6 & SO6 & ED6 & TK6 & AEF6 & MI6 & ST6 & ERR6 & AUX6
                          & Answer).
          apply Output.receive in Answer.
          destruct Answer as (OL & OB & DST6 & DLC6 & SLC6 & PR6 & RCR & EDL6 & _ & SLR).
          cbn [Output.length_fact] in EDL6.
          rewrite ?unsigned_lit in ST6, PR6 by (clear - CE AL ALO AAB AB47; lia).
          exact (C_CALL2_proof zstepD zkill_def zkill_inf zser_def zser_inf librep hp LR_FRAME LR_FRAME_S LR_VM TW zc_libDP_r2 STAGE keep_siteO_stmt_r2 note_siteG_r2 report_siteGP_r2 compressBound_seg_r2 Z1 tail_generic_r2 acct_from_tailK_r2 F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s11 t3 t4 t5 t6 FR fc m AOK c MI scr SB0 hn SH0 hl SB1 loc SB2 DI ROOM NOK NLE NSK NB0 FRM LA LBL errv V REL WF BAND CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX A16 CE ALO AAB AB47 INB PKC AL AH WFC PRE PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCC J1 J2 J3 IN1L IN2L B1 B2 B3 B4 B5 G1 G2 G3 G4 G5 SI0 SO0 inb d3 y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 m3 c3 MC3 EH3 EA3 K03 MF03 DI3 ILEN IBY SRCB3 MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 errv3 V3 REL3 WF3 BAND3 CH3 SCR3 HP3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 MEMI3 ST3 AUX3 WFC3 PRE3 PTOP3 F31 F32 F33 F34 F35 F3rest PB3 PRE3' PC3 FOK3 PCLE3 DLW SH2 DLW3 LOC3 SIN3 SOU3 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 J23 ELA3 SCC3 J33 IN1L3 IN2L3 B2' B1' B3' B5' B4' G2' G1' G3' G5' G4' D12 f1 df1 EF4 KF4 RELf WFf K3f MF3f DIf PCf PREf FOKf dl d4 c4 m4 z15' z16' DLR REL4 WF4 K34 MF34 DI4 V4 PB4 MI4 MU34 WM34 PRE4 FOK4 EPG4 EPL4 EAR4 EHV4 PC4 K4P bch d4c EU8 UBV REL4c WF4c K44c PS4c BCH ELV LVB MF44c DI4c PC4c K4cP d5 KF5 EF5 REL5 WF5 K4c5 MF4c5 DI5 K45 MF45 DLW4 SIN4 SOU4 IN1 SI0' M5F m5 z15'' z16'' FV0 V5 PB5 MI5 DLW5 MU45 WM45 HP5 AEF5 ERR5 AUX5 ST5 UR5 SRC5 DST5 K35 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE AEF5' E16384 DSTlo DSThi ALN5 rcv out dlen' d6 st6 w0 w1 w2 y1 y2 y3 y4 y5' y6' y7' w3 w4 w5 w6 FR6 fc6 m6 errv6 junk6 FC6 HP6 SO6 ED6 TK6 AEF6 MI6 ST6 ERR6 AUX6 OL OB DST6 DLC6 SLC6 PR6 RCR EDL6 SLR).
      }
      (* ==== + 0xae8: compressBound, the first flag; then the join ==== *)
      pose proof (compressBound_small n ltac:(clear - NR; lia)) as [_ CBR].
      destruct f1.
      + (* ===== the flag set: dlen = min(compressBound(n), SC_OUT) (the model: ret bound) ===== *)
        apply implMD_ret_bind17.
        apply implM_prefix'. unfold wz.
        eapply (oc1_s1 compressBound_seg_r2 _ (ac_sp F) n c3 P m3 FR fc);
          [ lia | lia | clear - NR; lia | unfold P_V_OFF in V3; exact V3 | exact PB3 | exact MEMI3 | exact PRE3'
          | rewrite F31, F32; clear - PTOP3 CE ALO AL; unfold zlength in *; lia | exact FOK3 | | ].
        * intros m4 z11' z12' z13' z14' z15' z16' FV1 E11 E12 E13 E14 V4 PB4 MI4 MU34 WM34. subst z11' z12' z13' z14'.
          apply evt_done.
          eapply (REST (if 16384 <? Deflate.compressBound_m n then 16384 else Deflate.compressBound_m n) df1 cf1 m4 z15' z16');
            [ | exact RELf | exact WFf | exact K3f | exact MF3f | exact DIf | exact V4 | exact PB4 | exact MI4 | exact MU34 | exact WM34
            | exact PREf | exact FOKf | reflexivity | reflexivity | reflexivity | reflexivity ].
          clear - CBR. destruct (Z.ltb_spec 16384 (Deflate.compressBound_m n)); lia.
        * intros m4 z11' z12' z13' z14' z15' z16' FV0. intros. exfalso.
          rewrite FV0 in KF4. cbv [Z.b2z] in KF4. discriminate KF4.
      + (* ===== the flag clear: dlen <- dsl_bounded Lz SC_OUT (the model), the u16 inline (the machine) ===== *)
        apply implMD_bind_assoc17.
        eapply (implMD_run_bind _ (boundedD SC_OUT)); [intros st0; apply dsl_bounded_run|]. cbv beta zeta.
        pose proof K3f as (KfP & _).
        pose proof (bounded_sim hp (ac_pay F) (ac_cfg F) SC_OUT df1 cf1 RELf WFf) as (BB & RELb & WFb & Kfb).
        rewrite KfP, J3P in BB, RELb. fold P in BB, RELb.
        pose proof (boundedD_prstep SC_OUT df1) as PSb.
        destruct (boundedD SC_OUT df1) as [dlN db] eqn:EBb. cbn [fst snd] in BB, RELb, WFb, Kfb, PSb |- *.
        apply implMD_ret_bind17.
        assert (EDL : Z.of_N dlN = u16_val cf1 P mod 16385) by (rewrite BB; unfold bounded_val, cap_clamp; reflexivity).
        rewrite EDL.
        apply implM_prefix'. unfold wz.
        eapply (oc1_s1 compressBound_seg_r2 _ (ac_sp F) n c3 P m3 FR fc);
          [ lia | lia | clear - NR; lia | unfold P_V_OFF in V3; exact V3 | exact PB3 | exact MEMI3 | exact PRE3'
          | rewrite F31, F32; clear - PTOP3 CE ALO AL; unfold zlength in *; lia | exact FOK3 | | ].
        * intros m4 z11' z12' z13' z14' z15' z16' FV1. intros. exfalso.
          rewrite FV1 in KF4. cbv [Z.b2z] in KF4. discriminate KF4.
        * intros m4 z11' z12' z13' z14' z15' z16' FV0 E11 E12 E13 E14 V4 PB4 MI4 MU34 WM34. subst z11' z12' z13' z14'.
          apply evt_done.
          eapply (REST (u16_val cf1 P mod 16385) db (set_pc cf1 (u16_pc cf1 P)) m4 z15' z16');
            [ pose proof (Z.mod_pos_bound (u16_val cf1 P) 16385 ltac:(lia)) as MB; clear - MB; lia
            | exact RELb | exact WFb | eapply dkeep_trans; [exact K3f| exact Kfb]
            | replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF3f| exact (prstep_mf _ _ PSb PCf)| lia| lia]
            | exact (prstep_dinv _ _ PSb PCf DIf)
            | exact V4 | exact PB4 | exact MI4 | exact MU34 | exact WM34
            | exact (u16_pre_next _ cf1 P PREf) | unfold flag_ok in *; vmcbn; exact FOKf
            | reflexivity | reflexivity | reflexivity | reflexivity ].
  Qed.
End Arm1O.
