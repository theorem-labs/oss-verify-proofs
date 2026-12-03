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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg.A01 Require Import P_A01_walk.   (* the r2 walk and its verbatim kit (   ) *)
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

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg.A01 Require Import A01Lib A01Seams.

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

  Lemma T_REPb_proof : T_REPb_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof using All.
    intros F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s11 t3 t4 t5 t6 FR fc m AOK c MI scr SB0 hn h0 SH0 hl SB1 loc SB2 DI ROOM NOK NLE NSK NB0 FRM LA LBL errv V REL WF BAND CH SCR HP LR AEF SO P PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX A16 CE ALO AAB AB47 INB PKC AL AH WFC PRE PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCC J1 J2 J3 IN1L IN2L B1 B2 B3 B4 B5 G1 G2 G3 G4 G5 SI0 SO0 inb d3 y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 m3 c3 MC3 EH3 EA3 K03 MF03 DI3 n ILEN IBY SRCB3 MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 errv3 V3 REL3 WF3 BAND3 CH3 SCR3 HP3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 MEMI3 ST3 AUX3 WFC3 PRE3 PTOP3 F31 F32 F33 F34 F35 F3rest PB3 PRE3' PC3 FOK3 PCLE3 h1 h2 w296 DLW SH2 DLW3 LOC3 SIN3 SOU3 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 J23 ELA3 SCC3 J33 IN1L3 IN2L3 B2' B1' B3' B5' B4' G2' G1' G3' G5' G4' D12 f1 df1 EF4 KF4 cf1 RELf WFf K3f MF3f DIf PCf PREf FOKf dl d4 c4 m4 z15' z16' DLR REL4 WF4 K34 MF34 DI4 V4 PB4 MI4 MU34 WM34 PRE4 FOK4 EPG4 EPL4 EAR4 EHV4 PC4 K4P bch d4c EU8 UBV c4c REL4c WF4c K44c PS4c lv BCH ELV LVB MF44c DI4c PC4c K4cP d5 KF5 EF5 c5 REL5 WF5 K4c5 MF4c5 DI5 K45 MF45 DLW4 SIN4 SOU4 IN1 W45 SI0' M5F m5 z15'' z16'' FV0 V5 PB5 MI5 DLW5 MU45 WM45 HP5 AEF5 ERR5 AUX5 ST5 UR5 SRC5 DST5 K35 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE AEF5' E16384 DSTlo DSThi ALN5 out dlen' d6 st6 w0 w1 w2 y1 y2 y3 y4 y5' y6' y7' w3 w4 w5 w6 FR6 fc6 m6 errv6 junk6 FC6 HP6 SO6 ED6 TK6 AEF6 MI6 ST6 ERR6 AUX6 OL OB DST6 DLC6 SLC6 PR6 RCR EDL6 SLR DLR6 E6ar E6h E6t E6bl E6pg E6cf E6pc E6fe E6ob E6te E6ow E6sc E6lv W6 R6 DI6 PC5 MF6 EAR5 EHV5 MU35 WM35 S2 TL2 SI2 PR36 V6 SCC6 J16 DSThi6 J36 SCR6 BAND6 MC6 PR3W PR06 SH06 SH26 LOC6 SOU6 OB6 NR64 LVR st7 o0' o1' o2' q0' q1' q2' q3' q4' q5' q6' q7' o3' o4' o5' o6' FR7 fc7 m7 FRM7 ln1 d7 MC7 FRc7 PR7 MU7 WM7 LL1 P7 F7 O7 DI7 MF7 PR07 DL7 SH07 SH27 LOC7 SOU7 OUTB6 OUTB7 MEMI7 ST7 OB7 DLR' DLE.
            destruct ((0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
            2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND.
                change (Z.of_N SC_OUT) with 16384 in CND. clear - CND DLE. lia. }
            apply evt_done. unfold P_C1_OUT.
            apply implMD_bind_assoc17.
            subst dlen'.
            assert (OLR : 0 <= zlength out <= 16384) by (clear - DLR6 DLR; lia).
            eapply implMD_bind.
            { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d7 st7 m7 _ (s"  out") out AddrP.a_target_run_54 (A2 + 16) 0 []);
                [ exact AOK | exact MC7 | apply rw_cells_nil17; first [ (clear - AL AH CE ALO AAB AB47; lia) | lia ] | cbn; first [ (clear - AL AH CE ALO AAB AB47; lia) | lia ] | exact A16 | unfold P_VNOTE_DEPTH_r2; first [ (clear - AL AH CE ALO AAB AB47; lia) | lia ]
                | vm_compute; reflexivity
                | cbn; first [ (clear - AL AH CE ALO AAB AB47; lia) | lia ]
                | first [ (clear - AL AH CE ALO AAB AB47; lia) | lia ]
                | exact OB | exact OUTB7 | clear - G1; lia | clear - G1 G4 G5 AH OLR; zlen; lia
                | exact OB7
                | exact FRM7 ]. }
            cbv beta. intros [] d8 st8 ms8 PO8.
            destruct PO8 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR8 & fc8 & m8 & -> & FRM8 & Ed8 & MC8 & FRc8 & PR8 & MU8 & WM8).
            cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
            rewrite (ret_pc_even P_C1_RET_REP) by (unfold P_C1_RET_REP; cbn; lia).
            set (ln2 := firstn 239 (report_line (s"  out") 0 out)) in *.
            assert (LL2 : zlength ln2 <= 239) by (subst ln2; zlen; rewrite length_firstn; clear; lia).
            set (d8 := vnote_d_r2 true ln2 d7) in *.
            pose proof (vnote_d_pcfeO true ln2 d7) as (P8 & F8 & O8). fold d8 in P8, F8, O8.
            assert (DI8 : dinv d8) by (subst d8; apply vnote_d_dinv; [exact LL2| exact OB7| exact DI7]).
            assert (MF78 : mf 1 d7 d8) by (subst d8; apply vnote_d_mf; [exact LL2| subst d7; rewrite P7, F7, E6pc, E6fe; exact PC5]).
            assert (PR08 : presP F (W2u F) m m8) by (eapply presP_trans; [exact PR07| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR8]]).
            assert (DL8 : rw_cells psegs m8 (ac_sp F + 280) [C8 (Z_to_bv 64 (zlength out))]).
            { eapply rw_cells_transport; [exact DL7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (SH08 : rw_cells psegs m8 (ac_sp F + 264) [CB 8 h0]).
            { eapply rw_cells_transport; [exact SH07| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (SH28 : rw_cells psegs m8 (ac_sp F + 288) [CB 232 h2]).
            { eapply rw_cells_transport; [exact SH27| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (LOC8 : rw_cells psegs m8 (ac_sp F + 1168) [CB 56 loc]).
            { eapply rw_cells_transport; [exact LOC7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (SOU8 : rw_cells psegs m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
            { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (OUTB8 : bytes_at psegs m8 (A2 + 16) (to_bytes out)).
            { eapply bytes_at_transport; [exact OUTB7| exact MU8|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
              clear - G1 G4 G5 CE AL ALO OLR. lia. }
            pose proof MC8 as (LA8 & LBL8 & errv8 & V8 & REL8 & WF8 & BAND8 & CH8 & SCR8 & HP8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38 & ERR8 & UP8 & UR8 & MEMI8 & ST8 & AUX8).
            (* ==== + 0x3134: keep(V, K_ZBUF, sc_out, dlen') ==== *)
            apply implM_prefix'. unfold wz.
            eapply (oc1_s4 _ (ac_sp F) (zlength out) (A2 + 16) m8 FR8 fc8); [first [ (clear - AL AH CE ALO AAB AB47; lia) | lia ]| first [ (clear - AL AH CE ALO AAB AB47; lia) | lia ]| clear - OLR; lia| clear - G1 G4 AH; lia| exact MEMI8| exact DL8| exact SOU8|].
            apply evt_done. unfold P_C1_RET_KEEP.
            (* sc_out's block at m8 *)
            pose proof SCR8 as (_ & _ & _ & _ & LA0'' & pp1 & pp2 & pp3 & pp4 & A1'' & A2'' & A3'' & A4'' & _ & _ & _ & ELA8 & SCC8 & _ & _ & _).
            pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8) as [_ SCC8r]. cbn [cells_size csize Nat.add] in SCC8r.
            pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8r) as [SO8' _].
            replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO8' by lia.
            assert (IN2L8 : In (pp2, A2'', 16400) (ac_lb F ++ LA8 ++ LBL8)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8 IN2L8) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
            assert (EA2 : A2'' = A2).
            { pose proof (rw_cells_C8_eqO _ _ _ _ SOU8 SO8') as E. apply (f_equal bv_unsigned) in E.
              rewrite !unsigned_lit in E by (clear - X1 X4 G1 G4 AH; lia). clear - E; lia. }
            subst A2''. clear X5.
            eapply implMD_bind.
            { eapply (keep_siteO_stmt_r2 F d8 st8 m8 _ LA8 LBL8 errv8 K_ZBUF out (A2 + 16) (pp2, A2, 16400));
                [ exact AOK | exact V8 | exact REL8 | exact WF8 | exact BAND8 | exact CH8 | exact SCR8 | exact HP8 | exact LR8 | exact AEF8 | exact SO8 | exact PAY8 | exact CFG8
                | exact IB18 | exact IB28 | exact IB38 | exact ERR8 | exact UP8 | exact UR8 | exact MEMI8 | exact AUX8 | exact ST8 | exact DI8
                | subst d8 d7; rewrite P8, F8, P7, F7, E6pc, E6fe; exact PC5
                | right; reflexivity | exact OB | clear - OLR; lia | exact OUTB8
                | apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst
                | cbn [blk_addr fst snd]; lia
                | cbn [blk_addr blk_size fst snd]; clear - OLR; zlen; lia
                | vm_compute; reflexivity
                | exact FRM8 ]. }
            cbv beta. intros [] d9 st9 ms9 PO9.
            destruct PO9 as (ra9 & u0'' & u1'' & u2'' & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3'' & u4'' & u5'' & u6'' & FR9 & fc9 & m9 & c9 & -> & FRM9 & MC9 & PR9 & DI9 & MF9 & _).
            cbn [snd] in MC9, DI9, MF9.
            apply implMD_ret. apply evt_done. cbn [fst snd].
            assert (PR09 : presP F (W2u F) m m9) by (eapply presP_trans; [exact PR08| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR9]]).
            destruct (line_band_of_partsA01 (ac_sp F) m8 (Z_to_bv 64 (zlength out)) h2 DL8 SH28) as [hl8 HN8].
            assert (SH09 : rw_cells psegs m9 (ac_sp F + 264) [CB 8 h0]).
            { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact SH08| exact PR9| clear - AAB AB47; lia| cbn; clear - AAB AB47; lia|].
              intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. clear - Ha X; lia. }
            assert (HN9 : rw_cells psegs m9 (ac_sp F + 280) [CB 240 hl8]).
            { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact HN8| exact PR9| clear - AAB AB47; lia| cbn; clear - AAB AB47; lia|].
              intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. clear - Ha X; lia. }
            assert (LC9 : rw_cells psegs m9 (ac_sp F + 1168) [CB 56 loc]).
            { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact LOC8| exact PR9| clear - AAB AB47; lia| cbn; clear - AAB AB47; lia|].
              intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. clear - Ha X; lia. }
            pose proof (pscratch_W2u F m m9 scr AOK SB0 PR09 (ex_intro _ h0 SH09) (ex_intro _ hl8 HN9) (ex_intro _ loc LC9)) as PSCR9.   (*             L4's 4-band shape *)
            assert (PRA9 : presP F (winArmP F) m m9) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR09]).
            assert (MF79 : mf 1 d7 d9) by (replace 1 with (1 + 0) by reflexivity; eapply mf_trans; [exact MF78| exact MF9| lia| lia]).
            assert (MF09 : mf 7 d d9) by (replace 7 with (6 + 1) by reflexivity; eapply mf_trans; [exact MF7| exact MF79| lia| lia]).
            assert (AF9 : arm_frame d d9) by (eapply mf_arm_frame; [exact MF09| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
            assert (RCB0 : 0 <= rc_okZ 0 <= 2) by (unfold rc_okZ, Z_OK, DSL_OK; cbn; lia).
            rewrite accountD_eq. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify. apply implMD_modify.
            destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 1%N d d9 m m9 st9 c9 (rc_okZ 0) AOK NOK NLE NSK RCB0 MC9 PSCR9 PRA9 DI9 AF9)
              as (WFC9 & V9' & MEMI9' & SP0 & SPB & PRM9 & TK).
            rewrite (ret_pc_even P_C1_RET_KEEP) by (unfold P_C1_RET_KEEP; cbn; lia).
            eapply (oc1_s5k _ 0 m9 FR9 fc9); [first [ (clear - AL AH CE ALO AAB AB47; lia) | lia ]|].
            eapply (tail_generic_r2 _ (ac_sp F) _ _ c9 FR9 fc9 WFC9 m9 1 (rc_okZ 0)); [lia| exact RCB0| exact V9'| exact PRM9| exact MEMI9'|].
            eapply TK. exact FRM9.
  Qed.
End Arm1O.
