(*                     (api r2          PLAIN, pin            , lps         ): P_A06 = ARM 6 (def_setdict) of target_run,
   PROVED over the fixed statement Tr2/Seg/P_A06.P_A06_stmt (arm_stmtPxB 6), never edited.
   ROUTE: the 11-15 proof D17b/DP/Sp/A6PO.v (unit-d; Section Arm6O l.88-131, Theorem dsetdict_O l.266) and A6PO_head.v,
   the same steps with the r2 offsets (entry target_run+0xd50), frame (Tr2/PSpFrame: V @SPF+520, op spill @SPF+264) and
   registers (statics pointer reloaded into s8). The machine pieces are ApiArm2.P_A06_head (built, rc 0).
   SECTION HYPOTHESES (        R1,    , R3, R7,    ), each with its 11-15 source:
   - LR_FRAME, LR_VM: the arm_machP fields lr_frame / lr_vm over the free librep (   ); 11-15 Lets A6PO.v l.133-134
     (lr_frame_ok / lr_vm_ok from srep_def_frame l.99, srep_inf_frame l.101, trep_frame l.107, trep_fp l.109).
   - TW : towrite_stmt (A6PO.v l.115;      proved on r2 by       , towrite_proof_r2).
   - want_def_site_stmtO_r2 (WD, A6PO.v l.130; site                                       ).
   - stage_siteP_stmt_r2 (STAGE, A6PO.v l.128; site                                    ,       ).
   - deflateSetDictionary_siteO_r2 (R7: ZD2 l.129 + SREP_DEF_ADLER_P l.120 + SREP_DEF_RDI_P l.126 + the re-file l.411-602;
     site                                              ,         ).
   - note_siteG_r2 (R3: the 11-15 proved lemma A_noteGO.note_siteG, used at A6PO.v l.616; site note_siteG_r2.v,       ).
   - cnt_skip_r2, tail_generic_r2, acct_from_tailK_r2 (R3.5, row P_H1_ACCT: 11-15 P_tails.cnt_skip / tail_generic used through
     tail_rc2 l.361 / tail_3788 l.668, and ACCT = P_infO_lib.acct_from_tailK, Let l.135; site acct_tailK_r2.v,       ).
   - Z6 : zstepD 6 = ZArmsGen.op_def_setdict .. (A6PO.v l.131; R4: dsl.c fa6ddf48 l.957-966 has the same behaviour).
   - LR_PSD : LibRepBud_r2.LR_PSD_stmt (    ,            ; site LibRepBud_r2 PROVED         ; 11-15 MPS of ZdBudLift). r1 (        ) carried BK6 / BKK6 at (fun _ => True); BKK6 does not hold there (zlib 1.4's deflateSetDictionary keeps dsk_blk only with dsk_rdi:       BlkConc.blk_keep_setdict), so r2 PROVES BK6 (BudKeepB.kb_op6) and BKK6 at BudKeepC.PSd (BlkKeepPs.kk_op6) here and lifts by ArmBud_r2.arm_stmtPxB_of PSd 6, as          's U_A06 r2 (        ).
   Not used by the arm 6 proof (so not carried): ZI l.116, WI l.117 (inflate), srep_def_map / srep_inf_map (only in the
   inline re-file, now inside deflateSetDictionary_siteO_r2).
   The r2 walks of the shared tails this arm runs through (target_run+0x2470 rc-2 tail, +0x3964 pre-tail) are proved in
   P_A06_head (og_t2470, og_t3964); the accounting tail itself (+0x3acc..+0x3b28) is row P_H1_ACCT's (R3.5). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Bytes Mem Frame MState Exec Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require A6_line.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD SpinePure ArmKitP BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require BudKeepB BudKeepC BlkKeepPs.   (* kb_op6, PSd, kk_op6: qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2 acct_tailK_r2 want_def_site_stmtO_r2
     stage_consts_r2 stage_siteP_stmt_r2 deflateSetDictionary_siteO_r2 ArmBud_r2. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require LibRepBud_r2.   (* LR_PSD_stmt: qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A06.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P_A06_proof () := KReplay.lz_vm "#$y9I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec7VmCells3vmc00I;!spU4D17b2DP3Tr28PSpFrame6pconst00I45stdpp9bitvector;definitions2bv00K!uS=N02!sD=8positive!sKI3!vc,4Init9Datatypes6option00C!wt:5!wd$7Prelude5bvmap!tAG1C56Stdlib6ZArith6BinInt1Z2le!um>Z02!s`<3add!sC=pow!u]25Logic3and!w0@Z!t{@tC!yyV3Lib3Mem7mem_invC:!ys]5DPImg5psegs!{Ug6vmc_wf00C!|JgVAT!v?[4Step8rw_cellsK!za;4list02I!t4Z5!tv$4cell00K!skf1C!~6@7Z_to_bv!uFB1C!#3vj7PCONSTS!swl=set_digest_rc!s}l;acc!s~'!z9g9mv!st^!xD$!tf$5munch!#5x;4pro!#3F/!sF81!tRbwmono!|W\Exec3ev!v#\6MState2MS!u=a3mkR!#5Ad<PDSL_STATICSC<!z=a3Seg;P_A06_proof;P_CNT_SKIP2K!#;\B2!v,[8PropExec7seg_rom!{Whwf!|Mn4zu64!~;lA!~;-_range!y`a:!}K$_refl!sob!|h$!so%!uck:pk_cfg_len!szl9ZCAP_4010!syr2!syo<cfg_step_max!s|l5pk_c!unncfg_terse!#:Zlcfg_repeats!s{l6pk_pay!zUppay!zUp7pk_see!#HE<4land!t=m!zq$80!w&pcfg!svmP_IHDR!}Zr8!}Zo;P_FMT_SHORT!s{l8!tv$CMP!#;X[StepFast;sf_evt_stepK!#S$C!#H;AD!#H;%_obligation_1K!#R%?5Instr5instr06!sRHmsize04!#D1<bool0!tFB!#SI&4tree02!sSO1!#@7C!sH3!#RX$2eq01I!s@;!#UI;!#Z?A:fetch_wordI!v0A0!vPB2!tPZ8is_ecallI!xXM!#X/BDecodeC:d!s-$_any!{Pd?sf_install_load!{1A6bv_add!#Y~H4sext!v|<3nat02!sEA1I!#QV@0!t|A:bv_extract!#]Z?1!xQK6BvBase@le_bytes_to!yy$K!y9Y>!#a|&resul!ue$!vv?3Sem4core00K!sOJ1!wpI9bvmap_set!yfhload8_direc!#I|g7mv_prog!srg;!sr&_len!svg5mv_pc!#MPgmv_op_off!stg<mv_frame_end!swg6mv_cf!wJh:!sq%_len!#^&f2!tbk!#Gb&!suf8mv!#IT%!zrj!#L>'!z$jbudget!uaksteps!~Ikn_ok!vUkn_liberr!vUkn_skip!stg=mv_saw!tnn:mv_la!#d>$!xFjn_chk!vZmfail!stkfailed!wPkalloc_ba!}gi<mv_out!#>c$!swg>!sw&writt!#:Wh6mv_rng!y@karena!~`klive!#8hf5!vGhh!x5l4mv_h!vCkbi!#:Iln!ssk:mv_scratc!u^X!#Dy/=sf_addr_ztobv!#Z{;6of_natC!#PQ68eq_trans!#JG@;bv_unsign!#3XX!#jl/9b_addsex!#Gs[4StepD!t_'_!#V=&add!vrd6!vr$1!snd7sf!#h}$!w<;ind_r!vjd5v_xor!#`f=xo!t3\7ZBridgeBinr64!xn+_lit!syc6zr!sm$!#NdC5alu64!#Z~Galuop06!vqd7alu_xor!#\oM:!yEd8sf_congT!u5d6!{n$i!vyE2w!#UtA9bv_!~Qa!#z0%6w0_lit!x4N1!u}d8alu!v#$!x5N8!}Egmul!$4L<mul!|Ic7zr_!~4$!xOD7mul_div!#dLHul!w>h5m_mul!w;NB!{Xgxori!vwcA!#57-_lan!#`yA7bv_wrap!zii!u8g;zr!u-$_lit!zB<>pow_pos_nonneg!#h#74True00!sj<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uB$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKin!#j1=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA!smJ5!t_E7!w$<8B!uN&C!yQ@CZ!sT$Checker_sound!sXA=!sX0C!ye<4find!#nsZstore_ok!sfZ<write_to_mem!#jtQ=Z_to_!#jy&!#ArElow3!$4k[3Mem2wa!se_3le4C3!#6B$7tac!uw$f_equal_help!#GC76eq_sym!tG[4Step=wa_of!#J7&!#4v;9add_assoc!tX<ind!tX`D!$FX&_!yP'_a!$@9\!#R:$cell_atI!#ry?0!t3a5csize!uq`>!uh%!#rg$4'!#;n[!#RM-!sy%goa!#?IN7!#~^M3!tud@!#y#,!t}$!vca!yV+bou!zJ]!xC%:!zH&!xHcD!$R/%!wU&c!xQ$K!#?0<1!t<`A!|Q4!u|a6c!#]F[!w]6write!t_a8!~/$up!xL\3TacA!v;%lb_of!yB&!~~;6length!t<fu!t<-!st^5dfact!sh_?!zH&tx_introK!sr^4ib!#CJ$!{663and01!#8|77!#:x%!v#`ib!{E^3Tac9!v#+!sl_@!{E+!#{i$h!$3F8or!#Gp7;ZifyClasses7rew_iff!sMB5mkre!#^k9if!#_1&!si@6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morph!u1Ceq!vB$!#@614Znat5Nat2Z9i!#No&!#M[?2!#K?E6!#I3D3!sIE!#E-_:!#4/$_le4!zd_=!$P,$!#Gy$!za95False!#PMG!#>8[!$Pq$6insid!$ROa;!$Q^$!#9J_!#HH%!#]c\!#@W-store!$3q^!xa58!#C@M!#Bld!#e/&!#l@hbtg!#YP<6modulo!#kS<ones!#KR<land_!sI$!$^zU2DU2Sp6USpTac>!#ow&mod64'!#>F;3app!#;oV!#u&23vmc01!$`2r7P_T2470".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Ltac zlen := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(* ===================================================================== *)
(** ** Part 1: the machine pieces (formerly ApiArm2.P_A06_head)            *)
(* ===================================================================== *)
(*                     (api r2          PLAIN, pin            , lps         ): the machine pieces of ARM 6 (OP_DEF_SETDICT,
   def_setdict) INLINED in target_run on the r2 plain image.                 11-15 text                        (unit-d, plain
   tactic source in w2): the same steps with the r2 offsets, frame (Tr2/PSpFrame: V @SPF+520, op spill word @SPF+264, the
   statics pointer @SPF+256 = the last word of band A, the FNV prime @SPF+272) and registers (the statics pointer is reloaded
   into s8, not s6). Read off the r2 listing (             target_run; 31 + 4 + 14 instructions of the 73):
     +0xd50 sd s3,264(sp) ; add a0,sp,520 ; li a1,0 ; jal want_def                                            (op6_s0)
     +0xd60 bnez a0 ; [j +0x2470] ; mv s0,a0 ; ld a0,256(sp) ; ld a1,24(a0) ; bnez a1 ; [j +0x2470] ;
            add a0,sp,520 ; lui a2,0x8 ; li a3,1 ; jal stage_bytes                                            (op6_s1)
     +0xd8c ld s8,256(sp) ; ld a1,24(s8) ; mv s1,a0 ; sext.w a2,a0 ; mv a0,s0 ; jal deflateSetDictionary      (op6_s2)
     +0xda4 ld a4,96(s0) ; mv s0,a0 ; auipc+add a1 = fmt ; add a0,sp,520 ; mv a2,s1 ; mv a3,s0 ; jal dsl_note  (op6_s3)
     +0xdc4 snez s11,s0 ; j +0x3964                                                                           (op6_s4)
     +0x3964 li s5,1 ; add s4,sp,712 ; ld s3,264(sp) ; j +0x3acc (the accounting tail, row P_H1_ACCT)          (og_t3964)
     +0x2470 the rc = 2 tail: digest fold with rc 2, last_rc := 2, s8/s5/s4 re-established, j +0x3b08          (og_t2470)
   (11-15: op6_s0..op6_s4 = A6PO_head.v l.40-166; og_t3964 = P_infO_lib.og_t3788's r2 twin (P_infO_lib.v l.188);
    og_t2470 = P_infO_lib.og_t26c0 (l.205) + P_tails.tail_rc2 (l.131) up to its counter entry: on r2 the two are one block.) *)

Definition P_D6_ENTRY : Z := (addr! (AddrP.f_target_run + 0xd50)).       (** = P_ARM_ENTRY 6 *)
Definition P_D6_RET_WD : Z := (addr! (AddrP.f_target_run + 0xd60)).      (** ra of the jal want_def *)
Definition P_D6_RET_STAGE : Z := (addr! (AddrP.f_target_run + 0xd8c)).   (** ra of the jal stage_bytes *)
Definition P_D6_RET_DSD : Z := (addr! (AddrP.f_target_run + 0xda4)).     (** ra of the jal deflateSetDictionary *)
Definition P_D6_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0xdc4)).    (** ra of the jal dsl_note *)
Definition P_D6_FMT : Z := AddrP.a_target_run_20.                         (** "def_setdict n=%lu rc=%d adler=%08lx\n" *)
Definition P_T2470 : Z := (addr! (AddrP.f_target_run + 0x2470)).         (** the rc = 2 tail (want_* NULL) *)
Definition P_T3964 : Z := (addr! (AddrP.f_target_run + 0x3964)).         (** li s5,1 ; add s4,sp,712 ; ld s3,264(sp) ; j P_ACCT *)
Definition P_CNT_SKIP2 : Z := (addr! (AddrP.f_target_run + 0x3b08)).     (** the accounting tail's rc = 2 counter entry *)

Lemma P_D6_ENTRY_arm : P_D6_ENTRY = P_ARM_ENTRY 6.
Proof. vm_compute. reflexivity. Qed.

(** +0xd50: the op word saved at sp + 264 ; want_def(V, NULL) *)
Lemma op6_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 264) [C8 x19] -> munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_D6_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_want_def) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_D6_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI OPC K. unfold P_D6_ENTRY, P_D6_RET_WD in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd s3,264(sp) ; add a0,sp,520 ; li a1,0 ; jal want_def *)
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0xd60: back from want_def (a0 = the stream word): the two NULL tests (s, sc_dict), stage_bytes(V, sc_dict, 32768, K_RAW) *)
Lemma op6_s1 : forall (Q : machine_state -> Prop) (SP pv sdict : Z) (k : pconst) (af rp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= sdict < 2^64 -> mem_inv psegs m ->
  PCONSTS m SP k af rp ->
  rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  (* s = NULL: +0x2470 *)
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_T2470) fc None m (seg_rom psegs))) ->
  (* sc_dict = NULL: +0x2470 *)
  (pv <> 0 -> sdict = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 sdict) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_T2470) fc None m (seg_rom psegs))) ->
  (* both live: at stage_bytes's entry *)
  (pv <> 0 -> sdict <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_D6_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 sdict)
                      (Z_to_bv 64 32768) (Z_to_bv 64 1) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_stage_bytes) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_D6_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR SDR MI ST SD KS0 KS1 KC.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF in ST. destruct ST as [ST STp].
  unfold P_D6_RET_WD, P_D6_RET_STAGE, P_T2470, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 24) with AddrP.d_sc_dict in SD by reflexivity.
  (* bnez a0 *)
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. (* j +0x2470 *) zstep. exact (KS0 eq_refl).
  - br_t B0. try clear B0.
    (* mv s0,a0 ; ld a0,256(sp) ; ld a1,24(a0) ; bnez a1 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec sdict 0) as [DZ|DNZ].
    + subst sdict. br_f B1. try clear B1. (* j +0x2470 *) zstep. exact (KS1 PNZ eq_refl).
    + br_t B1. try clear B1.
      (* add a0,sp,520 ; lui a2,0x8 ; li a3,1 ; jal stage_bytes *)
      zstep. zstep. zstep. zstep. exact (KC PNZ DNZ).
Qed.

(** +0xd8c: back from stage_bytes (n in a0): s8 := statics ; a1 := sc_dict ; s1 := n ; a2 := (int) n ; a0 := s ;
    jal deflateSetDictionary (r2: the statics pointer goes to s8, the loop's own s8 value; 11-15 used s6) *)
Lemma op6_s2 : forall (Q : machine_state -> Prop) (SP pv sdict n : Z) (k : pconst) (af rp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= sdict < 2^64 -> 0 <= n <= 32768 -> mem_inv psegs m ->
  PCONSTS m SP k af rp ->
  rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_D6_RET_DSD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 pv) (Z_to_bv 64 sdict)
                   (Z_to_bv 64 n) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_deflateSetDictionary) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_D6_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR SDR NR MI ST SD K.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF in ST. destruct ST as [ST STp].
  unfold P_D6_RET_STAGE, P_D6_RET_DSD, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 24) with AddrP.d_sc_dict in SD by reflexivity.
  (* ld s8,256(sp) ; ld a1,24(s8) ; mv s1,a0 ; sext.w a2,a0 ; mv a0,s0 ; jal deflateSetDictionary *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  replace (n + 0) with n by lia. rewrite (swrap32_id n) by lia. exact K.
Qed.

(** +0xda4: back from deflateSetDictionary (rc in a0): a4 := s->adler ; s0 := rc ; dsl_note(V, fmt, n, rc, adler) *)
Lemma op6_s3 : forall (Q : machine_state -> Prop) (SP pv : Z) (n rc aw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv -> rw_cells psegs m (pv + AddrP.o_z_stream__adler) [C8 aw] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_D6_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 rc n (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_D6_FMT) n rc aw x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) n rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_D6_RET_DSD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros P0 CAD K. unfold P_D6_RET_DSD, P_D6_RET_NOTE, P_D6_FMT in *.
  pose proof (rw_cells_bound _ _ _ _ CAD) as CB. cbn [cells_size csize] in CB.
  (* ld a4,96(s0) ; mv s0,a0 ; auipc a0 ; add a1 = fmt ; add a0,sp,520 ; mv a2,s1 ; mv a3,s0 ; jal dsl_note *)
  do 8 zstep. exact K.
Qed.

(** +0xdc4: back from the note: snez s11,s0 ; j +0x3964 *)
Lemma op6_s4 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x28 x29 x30 x31)
        F (Z_to_bv 64 P_T3964) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_D6_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_D6_RET_NOTE, P_T3964 in *.
  (* snez s11,s0 *)
  zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - (* j +0x3964 *) zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    assert (0 < rcz mod 2 ^ 64).
    { destruct (Z.lt_ge_cases rcz 0).
      - rewrite <- (Z.mod_add rcz 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
      - rewrite Z.mod_small by lia. lia. }
    destruct (Z.ltb_spec 0 (rcz mod 2 ^ 64)); [reflexivity| lia].
Qed.

(** +0x3964: li s5,1 ; add s4,sp,712 ; ld s3,264(sp) ; j +0x3acc (P_ACCT, the shared accounting tail) *)
Lemma og_t3964 : forall (Q : machine_state -> Prop) (SP op : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 op) (Z_to_bv 64 (SP + 712)) (Z_to_bv 64 1) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_T3964) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB OPR MI OPC K. unfold P_T3964, P_ACCT in *.
  (* li s5,1 ; add s4,sp,712 ; ld s3,264(sp) ; j +0x3acc *)
  zstep. zstep. zstep. zstep. exact K.
Qed.

(** +0x2470: the rc = 2 tail (11-15: og_t26c0 + tail_rc2 up to cnt_skip):
      ld a0,680(sp) ; ld a1,264(sp) ; xor a0,a0,a1 ; li a1,2 ; ld a2,272(sp) ; mul a0,a0,a2 ; xori a0,a0,2 ; mul a0,a0,a2 ;
      sw a1,636(sp) ; sd a0,680(sp) ; ld s8,256(sp) ; li s5,1 ; add s4,sp,712 ; j +0x3b08
    V's last_rc (V + 116) and digest (V + 160) are written: [set_digest_rc v (acct_digest (mv_digest v) op 2) 2] *)
Lemma og_t2470 : forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (op : Z) (k : pconst) (af rp : Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m -> vmc_wf v ->
  VAT psegs m (SP + 520) v -> rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 op)] -> PCONSTS m SP k af rp ->
  (forall (m' : word -> option byte) (y10 y11 y12 : word),
     VAT psegs m' (SP + 520) (set_digest_rc v (acct_digest (mv_digest v) op 2) 2) ->
     munch [(SP + 520 + 88, SP + 520 + 120); (SP + 520 + 160, SP + 520 + 168)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17 x18 x19
                      (Z_to_bv 64 (SP + 712)) (Z_to_bv 64 1) x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_CNT_SKIP2) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_T2470) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_P_A06_proof ()) [] "#-\&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000S10p-0pB1000g0017S11g001UQ!s-$2_Q11!s1%41S12g004TS13g0052S14Q!s%1g005WS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g006<S1=Q12Q13Q17!s\%>O1!t]%S1?g006^Q!t=$7JS1@!t4$!t+&AO1S1BQ1<O2!sh'!t0$CO1S1DQ1<!s%zg007oS1Eg008KS1FQ!u|4!s%7@!s+'!s/+!u=&GO1S1HO1!s$AfVO2Q!tB%iS1IfWQ!tG3!t%+4Q!v9%JO1S1K!so22g009F!sc'!tQ&L!s6$!w`$MO2S1N!sM%cS1O!tB%:>S1PfV!s=$:\S1QfVQ1NO2!s7$;8S1Rg00<<S1SfS!s:$=DfYO1g00>QS1TQ1SfUQ1If[!u+1@!wx$!s$'S1UO2fZO4g00?YS1VQ1SfVQ1If\!s]48!s[,WO1S1X!tD$@_S1Yg00A?S1Zg00BDS1[g00CIS1\Q1;fZO2!td$CoS1]Q1ZO1O3!t>$DOfWf]fZfYfXO5Q1?!x_-!u5$3Q1IfbQ1U!t7$E`S1^fag00G7S1_g00HLS1`faO1f`Q1LO3!s'$!t%$IZS1aQ!tf$J^S1b!|^%O2S1cg00K>S1d!s9%Q1IQ1Ifc!t3$S1e!uk4!xD$fO1S1gO1S1hO1S1iO1S1jO2!sc$!sY5@!z$/kO1S1l!vX,mO2O4Q1YQ1cQ!tS0!sn2KO1S1nO1S1oO1S1pO1S1q!tA<!z5$rO1S1s!t7't!t7%]Q1cO1S1uO3O3f]f4O3g00K^S1vQ1Sf^f5O3Q1RQ1Sf6!w,$LbS1wQ1Sfgg00McS1xg00NeS1yf]Q!x@%fO2S1zf\f[!x'%fWfVf6f5f4fRfQfPfOfNfMfL!sU%Q1Iff!u$4!vg${!t{'|O1S1}O2O2!sZ'F!v`%2S1~fIfH!s=%g00OgO2fFfEfDfCfBfAf@OOf_!sE+Q6O2f^g00RRS20Q1<O1S21f7g00S4S22Q1SO1O7O3!#5D$!s+5i203y12pB1120i213y11!s3$1i223y10!s3$2i232m'!s2$3g00T=f^f4!v^$UKQ1`f^O1!{[$VTQ1`f_O1f^!za&OQ1EQ1PQ1_!s@1S23O2Q1QQ23!~E,Wo!yA7Ifa!zn%24Q!zF'24Q!yr<24Q!yR'24Q!y0'!y$$S25f[O2Q1aQ25f[f[!y5$Y8Q1Sf\O2Q!y<%\f\!u1&!~~$]!|A&FQ!z[$26O2!tD$ZQ1[!wP+ZAS27f`O1O2O1!sE2f_O2S28!s>4!|Y:@!#6g0!#6v-GO1S29O1S2:!yb&2;O1!s$82O1S2<!tw5[U!sA%=!sA5\h!sA%>!tv@4!tj-!tT$S2?!s,%@!tK1A!smH2?O1S2B!u25C!seIBO1S2D!tO%E!sh1F!uY5^;S2Gg00_QS2H!wu$!ww7g00``S2IQ!sJAb3S2J!sJBcHS2K!y-:g00dXS2L!sE=elS2M!sE=g=S2N!tO&!v=$!#7/'2OO2!sZ:[!v;%P!sA5hlS2Q!{&;^!su9j<!s>9kL!s>9l_!s>9n4!s>6!xa4!z=/!|2/!#A&-6O1S2R!u|%S!ym0!s$32S2TO1S2UQ!#=@+!s$&S2V!s3,!s$>4!#3&4!tx27!t?,S2WO1S2X!#3F3!x&'!uF8@!uv4!s%R2DO1S2Y!v#>!s$0S2Z!s=9[O2S2\O1S2]!vO,S2^O4Q!#<1$eQ1xQ1yf!yI'dO2!#;x,UfTfS!#;x0fKfJfIfHfG!#;&0f?f>OO!#<o&!#5}6!s2+!s8-!#5j&!t|%_O1S2`!s4'a!sA+2S2bf\Q21f^Q!#;g,f5!x8&_Q1IfeQ!#845Q27fb!|'9a!s;-!#6s'!#6a'!#6O'!#5i'!#53'!#4R3Q2GQ2H!t6$!t87Q!#4C$!sE=J!sEAK!u8:Q2L!s@<M!s@<N!t;&Q!#3u1!#3c3Q2Q!vY;`!s;$!|}R`!#BD$!|Y$2^O4g00oFS2cQ1SfhQ1yf^!t+&gO2S2df]!#CD1!zJLOOf`Q2bf_Q21fa!yG'g010SS2eQ1C!}q44!zj1!#4]:!sS8s!zk%f!s,%g!{5/h!s3,!s9'i!s95jg0116S2kQ1CQ2jO2O3S2lg011iS2mg012US2ng013AS2oQ2eQ1B!u8$JO1S2pQ2k!s7&!t'$!sd$q!sL'L!sD-h!sD%!sA$3Q!#?x$r!s@$gO1S2sQ2kQ2rQ2s!sj%tO5S2u!t7$6O1S2vQ1xg013aS2wQ1<Q!s+@g014N!#FY%xg015;S2yQ1<fAO2Q2xO4Q!s5%QO2S2z!s8/YO2S2{!sr'x!s<&I!s]&S2|O4S2}!s=&]O2S2~!tM1!sY'M!sY'30!s8&UO2S31!sN3E!sN+2O4S33!tX+^O2S34!uX7!sa'O!sa+5!s8&WO2S36!sN3G!sN+7O4S38!s=&[O2S39!t%9K!sY+:!s8&SO2S3;!sN3C!sN+<O4S3=O4S3>O4Q21!wg=!sb'P!sb+?!s8&XO2S3@!sN3H!sN+AO4S3B!s=&\O2S3C!t%9L!sY+D!s8&TO2S3E!sN3D!sN+FO4S3GO4S3H!sB%Q2dO2S3I!u8?N!se+J!s[&!#9s%`ffO1O2S3!vf$!s[1F!s[+L!xZ+ZO2S3M!t39J!sV+N!s8&RO2S3O!sN3B!sN+PO4O4O4S3QO4S3Rf`!#;Z3@Q!#:|/3S!#4[1O7S3Tg015]S3UQ1=Q1DO1S3V!t9$DQ2lO2S3WO2g0167S3XQ3Vg016QS3YQ1SQ2bO2Q3WO3dQ3Ug017SS3Zg0183S3!z4$\Q3XQ!s9%SS3]Q2lO1Q3[!sW%!t>$bg019SS3^!#W;$3_O1S3`Q2yQ3_Q1dQ!s?$Q2uQ2vO4O2S3aO2!s{$`g01:?S3b!s{&aO3dg01;0S3c!tj$!uX%fag01<AS3dQ1;Q2dg01<fS3eQ2r!s7$tO3S3fO3S3gg01=QS3hQ!s%7g01>0S3!#6V'S3j!s1,kg01>OS3lQ1>O1S3mg01>oQ1;g01?X!s-%@6f0O1O4i242bspB0124S3nQ3K!#4v$A6S3o!v-%B>S3pQ1?O2S3q!u{$pQ1?g01BgS3rg01CPS3sQ1B!y-$qf0!}:=!s+$3PQ3O!#5S$3MQ3NO4S3tQ!#3z'!{;'fVO2S3uQ3LO4S3v!zs+_O2S3wQ3HO4S3x!~QC!#6d$S3yQ2{Q2|O4S3zQ2~Q33O4S3{!|N/fhO2O2S3|Q3>!{1$5faQ!wo&b!#>[&vO2S3}O3f`Q21O5fbO4O2i251x!vb$5Q3oQ10Q3!~W$~g01D@S40Q1SfaQ1Ifg!#Uu$4!#Ju41EQS42!}w%!#K<51F]S43!sE=GmS44!sE=I7S45!sE=JES46!sE=KVS47!sE=LaS48!sE1g01N0S49!sJ+O5S4:!si2!sE-PDS4;!t0=QQS4<!sE=RaS4=!sE=SoS4>!sE=U<S4?!sE=VHS4@!sE=WXS4A!uO=XfS4B!sE=Z8S4C!t'=[GS4D!sE=\TS4E!t'=]bS4F!sE=_0S4G!t'=`BS4H!sE=aSS4I!sE53KO1S4J!sV5bfS4K!su=d1S4L!sE=e>S4M!sE1g01fJS4NQ!#5y9!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%1k!#Q|2!s$~!s$$S4O!sKE!s$iS4P!sKE!s$YS4Q!sIER!s95!#d@@!s$~!s$~!s$~!s$~!s$&S4Tg01gOS4Ug01hZS4Vff!sA$2!#?D4icS4W!#?c<joS4X!sE3NQ4Og01l<S4Y!sB%!#ie4!s$WQ4QQ3KQ3gf;!#OO&ZO1Q2y!tD$J!#wy$1mKS4ZQ3g!#Hv$2sO2S4[Q1IQ41g01nZS4\Q4QO1S4]!sV$o:S4^Q1<!sY$\Q1;Q1Ig01oXS4_!#OD$O2S4`!#\I$!#|,&4[O2g020BS4aQ2dQ2rQ2tO3g021MS4b!tG&O6g022_S4c!s7$Q1U!u9$UQ11!tg&dO5O5O:g023gS4eQ3~O1O;Q!#b6&3Rf`Q!#Sf3Q!#a>A@!#a>HW!y%/f!y<5g!s95hQ!#`w$4hO2O3S4iQ2mQ2nQ!#`h/fO1S4j!#`J+!so$!sU$k!#`h5!tH$!#`h%2rQ1X!#`X%1X!sZ%lO5S4mQ2vQ1x!#P'6}Q!#_&'!#^j&!wj%feO2S4nO2Q32O4O4Q34Q!#\L&3QO4!#X#5!v`-2`O1S4oO1S4pO1S4q!u}+2S4r!#X?44sQ3UQ!#X2'4iO2S4t!#VT%VQ!#X$$3SO2Q4tO3dQ!#Wk&Q3]Q4i!#Wf-!#WN4!uu$O4O2S4u!#WN&Q3b!s^%4u!s^$!#WD0!#RN&dQ!#W:'4lO3O3S4vQ3kQ3nQ4n!vQ$oQ!#Uc,Q3rQ!#UY'4k!#UY'!#TN-3{Q3|!#U_05!#]U2!x_$S4wO2Q37O4Q39Q3=O4O4S4x!#T?/3SQ!#T43!#T//4!|4$yQ!#T&0XO2S4z!#J}+4nO1S4{!#3l+Q3iQ4nQ4vf:!#305{!~#$4ZQ4vQ4z!~y$zQ4\Q3iO1O2Q!~l%4v!~l+Q4`!zM%!~\+zO2Q!~W+4lO3Q!~R$!sK$6Q!~M$1XQ1XQ3i!~M&!sA$!~J$Q4eQ4yO1O;g0250S4|Q1<g025NQ3KQ4nO2S4}!vv$XQ1<f0!#6j&26US4~!v}&ffO2O2S50O3i261b!vS$6Q4|!t:$`ffO1Q11!si%!u''~f0Q!#5%$1zO2!uE$!sf%71z!sf$7!sf%fe!sa5!tE'0!s]+!sX&3U!sM3fO1fe!tl%!vl$!t@$!uM$52g0273S53feg028FS54fef>!t[$6!sP&3KO2S55Q53!u>'54!s}'7!sP&!tj255Q5!uF&1O3S56eQ56e!sL&4}!s<$eg029MS57g02:5S58!w3&3S59g02:a!wC'!t,+59Q51Q1<eO3!#76%i!#^D6!#^15!v~$Q3L!#3|$!#]z%5:Q21Q4xO4faQ4r!{Y$fb!#7yA!#yq74!s87@Q1!#7V'S5!$0q3S5<!s95=!#7t%5=O2O3S5>g02;jQ58!#7M%!#qU-!sf$!#q7&!sA2;!sA0!#8I'4jO2O3O4S5?!#7e/!v$%!#3TC50!#3E3!vZ$!#7[2@Q!#7C/5@!vy2O7!#7@/5>O2S5A!#7@14rO2Q5A!#7@25>!#7@@!uP$O4O2S5B!#7@-!s^$5BO3dg02<VS5C!y,$<!#5+%!#:h8!u{/<Q3;!#e2%9Q3:O4S5DQ3w!vB,3I!v:$!#d}'`O2S5EQ3{O4S5F!#d}A!#f6%S5G!#f9'5HQ34Q3vO4S5I!#<5/iO2S5JO2S5K!tr1!#q-&0O2S5LQ3AO4S5MQ3CQ3G!wt&bQ5@faQ21fc!$%1,2i281tpB0128Q57Q58Q4wQ1zO3Q50f0O5Q!#5j&=`S5Ng02>hS5Og02?MS5PQ2r!#>k&L!#>k&L!{$%QO2S5RO2Q!#6=2!sH$S5S!#4f%6S5T!t3%!sE'PO2S5U!s^+Q5Nf0Q!sq$!s[,!sX1IQ1P!sH$O2Q5T!#5_%5S!$AX+I!#5$%5UO2S5V!sR&S5WQ4b!sb+!#3t'W!t7$!#4d&5NQ5U!tN,eQ!uu$@5S5XO6Q57g02A;S5YQ5O!#=y+5QO3S5ZO3S5[g02AgS5\Q5OQ2r!sA$!t:,[Q5S!#50/j!}Q'!yP-5IQ!x`:!#8=/hO1fgO2S5]O2S5^O2!xw$!xt'S5_O4S5`!xz9!#5L<!#5U,!$;j$S5a!#4o4b!#4o&b!xm%cg02C1S5dQ5Y!#4<21FQ!si$!#4W+1P!sA'M!s<$5QO4S5e!#EA;!}82!#4T%SO2S5f!}C'!}9+gQ21Q5`O4S5hfb!#E@6@Q4pO1S5i!#4k-j!|<4!#4k0cO2S5k!#4k15@O2Q5k!#4k3c!#4kAe!#4k'l!#4k/cO1Q5lO3dQ!#4fSFQ3E!#4f%CQ3DO4S5mQ5EQ5M!#4X'aO2S5nQ5I!#~#C!#5Y%S5o!#5\+pQ3wQ38O4S5q!#4U/j!|k%r!t^1y!zp6iO1fhO2S5sO2S5tO2Q2|O4!#sT'5uO4S5vO4fcQ5jfbQ21fd!#4l-!#4g&[Q5Sf0O5!|R+!xX$!x14Q!$1+D!#Nr1!#Nl62!#Nl-5w!{r5x!s95y!|,'y!|,%z!#Nl529O1S5{!|3-x!#Nl%5|!#Nl5!tH$!#Nl+2!#Nl&2!#Nl$5}O5S5~!#>,0g!xU3!#9b$!wh&!#Aj&2\O2S60!#Am&5KQ5_!#9:%!#>04!|C061!|C4S62!|F1zO2S63!|F3jO2Q63!|F4z!|FB~!|F'64!|F0zO1Q64!#NM4c!#L\%5J!#7R,}O3O3S65!#NM%2\!v+$!#NM<5|!#}$7!|m%!vj&?Q5fQ3A!v_%!|q%S66Q21Q5vO4O5!tX,j!#N6$b!#N6$d!#N6362O2S67!#N6%cQ1Ifi!xS$S68Q2^Q3iQ2\Q65f2!#Mv42]!#Mv&65Q68Q1IQ68!#Mv365!#;n3JO2!y_%!#<1&68!#M~$5JQ2r!vQ$Q4b!tW&!#M~$i!zA$!#M~,2!#M~/67O1O;!#?5'C]S69Q5^!z'&:Q1!#M|4DdS6;Q5sQ2[O2S6<O2S6=!#>@/1Q5]!#M826;f0!sX$O2S6>Q!sX+!#M706;Q5]!sM+?!#M4'5^O2S6@Q53Q5]g02EAS6A!#<K'!#Lo%hO1f9O2Q54fgf@O2O4!#Lz36;Q6@!t-&Q6?!#?5+!sE/!#]l%!ux$B!sP46:!s5%g02FIS6C!v3%G3S6D!vW&4S6Eg02G_S6F!vj'!tV+6EQ6?!#?A/k!z[&!zF%!zy0p!#<>/60!#<3%S6GQ5rQ5u!~]$cQ61!#7'1!#MCW!s>2!$0A+6!$h53S6I!s95J!#6K%6JO2O3S6Kg02HfQ6D!#M$5!sf$!#MC8!t<$!sA,!#6x-1!$@2%O4S6L!#6A/!vZ/!v;%!#;'76=!#:j1!v_&!#?c5!#?f$oO1S6MO1S6N!ua+2S6O!#;;3!#6K/6KO2S6PO2S6Q!#6N/61O2Q6P!#6N26K!#6N&S6R!#6Q8!uf$!#6Q$S!#6Q-!sa$6S!sa$T!#?tT2Q31!#?t$2~Q30!#5l$!vS+5f!vK$!#@#'bO2S6UQ5qO4S6V!#@&B!#@u$S6W!#@x'6X!#71/60!#71%S6Y!#@8/k!~]%Z!sy05GQ5LQ3N!#c-%v!x'&dQ6OfcQ21fe!#?i5!}U$Q6DQ5t!}P$Q6=!#MU/IRQ6=Q5RO2S6[Q!#5C2Q4~Q2NQ6!#AN&jO1fiO2!#5O%\!|n-!s%~!s%vl!}s3!s$~!s$2S6]O2S6^!#P}$6_O2S6`!#9312NQ6<Q!sO%a!#`37!sc%bO2Q!sc+!#_O36a!#RS$2S6c!#9>'6=O2S6dg02JZQ6<O1!#^j46d!s^&Q6c!#8n2!sE$g02KlQ1;!#Qe%!sO26[!s5&!#Te$6=Q5ZO3S6eg02L!z+$!#P{26eQ6c!#8`/l!#4x&!|r-6YQ!{w5!#I1-6\O2S6fO2!|2H!#PgB!#8p7!s2$2SO1S6!#oa46!$R,46i!#8a&i!#8a$jQ5d!#^|86h!#8_<!#p+%!#Q5$6k!#8G0!vAI6`!v69!#G_4!#870l!#3a3!#870jO2S6m!#G\16OO2Q6m!#843j!#G\@!uP$!#81$n!#81/jO1Q6n!#P|WLQ3u!#P|%4Q3JO4Q6U!#6N,f!v2$!#8-'cO2S6o!vl'XQ5EQ3B!#7G$p!#8<B!#9=$S6q!#9@&S6r!#9C/60!#9C%S6s!#8</lO2S6tO2S6u!x'1oQ5LQ3:!#gI%8!w{&eQ6lfdQ21ff!#Q&6!}+%f!}+$Q6`!#8<+Q69Q6`!#C]%vQ!#8:36!#8=3kO1fj!#8=%Q6]O2!#3~%w!#Ew'x!#4h16_!#4]+6>Q!sF+!#Fc36_!sj+y!#4K+`O2S6zQ53Q6_Q6AQ6^Q1Lg02M\Q6\Q6]g02NhQ1LQ1MO2S6{Q1QQ1P!td$!$w9&!s?$|!s?'NO2!$xh-S6}!sN'!u?$~g02OPS70g02Ol!t#%f1!u&$000i292Ha!u6$9S71Q6~Q70!sf'!t$/!sF$2Q1]g02PPS73O1Q3lQ73O1g02Q<S74Q11!s3%ZS75!s3'R8S76g02R\S77!s;'SGS78g02SfS79Q79g02TFS7:g02TfS7;Q!sQ&Q78Q!sG$Q!sB$UJS7<Q11g02V5S7=Q11!#c9$7>g02VXS7?Q!s<%6]O2S7@O4g02W?S7AO7Q!s}9Q!sx$Q7@g02W_S7Bg02XF!s9$!t-%LO2S7CQ1;O3S7DO4Q7AO7O7g02Xi!sw,:O2S7Eg02YKf0!#Ou$3ZQ2oO2S7F!~}%g02Z=f0f2O2Q2o!#j3$Zi!u:%f1O3O4S7Gi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<!$}>+!zy%QQ6]!$},%f0i2=7__arith!sT$=i2>6__sat0!s6$>i2?!s6%1!s6$?O3Q54Q1LQ6{Q6}Q71Q!x`$Q!x[/Q!xV&Q!xQ&Q76!vu9!w4@>Q7?Q7C!vl&!sSBCQ7BQ!wA-Q7EQ7G!v@%!v4%!v',6~!{}$L!u{+!up%!uf%!u\&!#PB:z!#PB'y!#PB6zQ!#P7&!sE-6v!s5&!#E['!#4,$4S7HQ6F!#4;&!t<+7HQ6y!#>F/m!#71&!#6|,6sQ!#5~4!#>F/wO2S7IO2!#69GQ6KQ!#Mb2!t<I6x!t19!#Mb5@Q6MO1S7J!#<I,7K!#7k3Q!#MD2l!#MD'6RQ!#LMV7Q36!#;E%wQ35O4Q!#:}'5oQ5f!u6$!#;E'dO2S7L!up'rQ5nQ3zO4O4S7M!#;EB!#<T0S7N!#<W/60!#<W%S7O!#;B/mO2S7PO2S7Q!sy06WQ5LQ3D!#jO%B!v|&fQ7KfeQ21fg!#L[>7I!#L[%x!#;E,5NQ6tQ!#r{/!#A,,!s%+2RO1S7!$?L/S7S!#cK%7SO2O3S7TO2S7UO2S7VQ!#<7%=Q1?O1S7WQ3ZQ7Wg02[HS7XQ1Sfgf0Q3j!w,&?g02\HS7Yfgf0g02]LS7ZQ3jQ4_Q1Cg02^IQ5SO1O2O2S7[O3O2Q20!t'&\n010!s#$2010!$4;$?Q7Yfgg02_1S7]!%2|%m!$\,$7^Q4\Q4PO1S7_O2O1g02`0!t-$S7`O3S7aO2S7b!#uK'7c!#tq1flQ7U!~9$!sA%3mQ7`Q3mQ3XQ!ub'Q!u]&!s[,m!vH%2S7d!up-!tw$Q7df0!uL$!uD47bO3i2@1l!t[$@!t=$ZQ2oQ3Z!t=/f0!su1Q!u@%e!sy;!uQ%g02a0S7fQ3m!sb&fQ!vM+l!vM&gQ7_O2S7hO1S7iO2!sM%!v&/SO2S7jO2S7kO2Q7`!s%$f!xs$mQ1?!#?N%7l!s`$O1!s,+iQ7k!#A;%7l!sL%!sB&O2g02aMS7m!sC$kQ7ig02aiS7nQ7hQ7jQ4^Q11!s2&7jQ7mQ11!u+&IQ1U!u&&oO2Q7hg02c4S7p!uI$Q7_!#<&$q!s[&!sg%!#d6$!u<%rO4O6O3O4O8Q3U!xM%O2O8!{:$!vE'i!w%&s!s6&k!s6$O3g02cW!sM$aQ1?!wj&!wb$f0O2!wl,h!w0,n!w0&t!u+$O1S7u!ss%2O3i2A1o!wt$AQ3U!yo$bO2Q7ef0O6i2B1HpB212B!z-&!tW$3jO4g02d3!s8&g!$[Y1Q42fkO1!$[s5Q43!s@<4!s@<5!s@<6!s@<7!s@<8!s@2!$Fv&Q4:!s@<;!st<<!s@<=!s@<>!s@<?!s@<@!s@<A!u+<B!s@<C!s@'S7v!sw4D!t9<E!sw<F!s@<G!st<H!s@<I!s@;!#M7$!sZ8K!s@<L!s@<M!u+3NQ4TQ4UQ4V!s@$!$MR4Q4W!u`<X!st6OQ4Y!s=%!$MChS7wQ4PQ7vQ3jQ7kf@!#rG47vO2S7x!#T|$!sA&g02eES7yQ!se$O2Q7xO3eQ3Ug02fKS7zQ3j!sW%!s1$g02fjS7{Q7vO1O3eQ!#5~%iQ7kQ7nQ7jQ7h!#5y&!#5v$hQ7r!#5G&!#63$q!#5<'<O6Q7[g02gn!#<U$6!x='!#sk&6tO2!#;:%S7|Q4b!#;I&6!#;:5fQ7|!#;$1!s9$!#=O%!#=G:sO2S7}!#GQ%!sy5V!sy5V!sy<!sn&d!u2%!#y6+7TO3S7~O3S80Q4aQ6tQ2r!s<$!u@'g02i:!tA%80!x3$[O5S81Q!ti/!s5$Q7W!#Hd+!#Wz&!#DC-7OQ!#CH4!#Hd/!#V\3lO1fk!#V\3!#K-%O2!#D'3S82!#D-6!$%s<!s22@!#``3!sG5!s;'!#D--S83!s3/4!#DH-!s$7S85!#a+%85O2O3S86g02jIS87g02k5!$%j5!s{$!$@n51FQ!tK$2O3Q7TO4S88!#Kp%!v&$!zw&!#FD,!#K$/89!vI$Q7!$PT-8:!#`O/86O2S8;!#`O17KO2Q8;!#`O286!#`O@!tl$O4O2S8<!#`O-!s^$8<!#U,$kaS8=!$%2-g!zz&7PQ7~O3!zF%!#?8&!$$|3!#KJ;!s+$3AQ3@!#KP$5EQ3?O4Q!#L?+WQ5f!yl$!#L_'eO2S8>!{%'NQ6UQ5H!sF%!#L\@!#Mk=60!#Mk/!wk%fn!{9$!|-0q!|-BmO1fl!|-?!#t\%!#Na$O4!vg,K!$'A$f!$'A$0!$'A38:O2S8?f0Q4eQ8?!$P7%m3S8@!#I>$7^!#:=32fl!#:W93!s@<4!s@<5!s@<6!s@<7!s@<8!s@2!#A|-!s@;;!st<<!s@<=!s@<>!s@<?!s@<@!s@<A!u+<B!s@<C!st<D!s@<E!st<F!s@<G!st<H!s@<I!s@;!#8T$!sZ8K!s@<L!s@<M!u+3!#Ay,l!#5k$!uF4W!u`<X!st6OQ4Y!s=%!#Ayi8AfAO5!#c1+7^!#iA%IQ7^Q4\g02n?S8BQ8A!u7'!%aO%2oHS8CQ1SfhQ7uQ49!#U+$8DfDg030ZS8Eg0316S8F!sK&t!vO42fm!vi:3!s@<4!s@<5!s@<6!s@<7!s@<8!s@2!~3/!s@;;!st<<!s@<=!s@<>!s@<?!s@<@!s@<A!u+<B!s@<C!s@'S8G!sw4D!t9<E!sw<F!s@<G!st<H!s@<I!s@;!#:\$!sZ8K!s@<L!s@<M!u+3!~6-m!~6<!u`;X!st6!~6$!s=$!~6kHQ4PQ8GQ7{Q8DO1fB!#M348GO2S8I!#M3/Q7yQ!sb$O2Q8I!#M-$Q7z!sm$G!u,$:O7!%qc$!#YO%ug032ES8J!t6$S8KO3O2g033JS8LQ1SfiQ1Ifo!#Ym$8M!v{42fn!w=:3!s@<4!s@<5!s@<6!s@<7!s@<8!s@2!~b/!s@;;!st<<!s@<=!s@<>!s@<?!s@<@!s@<A!u+<B!s@<C!s@'S8N!sw4D!t9<E!sw<F!s@<G!st<H!s@<I!s@;1`!sZ<K!s@<L!s@<M!u+3!~b-n!~b<!u`;X!st6!~b$!s=$!~bkO!~b$NQ8DfC!~]6NO2S8P!~]5O!~]&P!~]1N!ti$8EO;!%a#$Q7Yfi!#e/%8M!#d}%Q8KO3Q8Mg034VS8Q!st%Q8D!&%L$35]S8RQ1Ifp!~o&SQ4\!%4OT!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%24T!#[#6!s$~!s$~!s$~!s$~!s$~!s$XS8TO1S8UQ7_Q4\g036kS8VQ1>Q8KO2S8WO1S8Xf2Q7FO6!$8:&IQ8S!#7F$2g037KS8YQ1Ifq!#7%%ZQ!sv%8Xf3!s^,I!s^$Z!s^$Q8X!#O`%!#xK+rQ7oO!&7s$Ifr!sq$!#xW$8[Q7p!s8$!#xM%g038YS8\Q3XQ11Q8[!se&SO2O3O1Q20!&8/$8]Q1=!s1&^g039[S8_!t/&t!t//`Q8Xftg03:gS8aQ2yQ11!su$!s1&!#bp+p!vT'b!$$T%1!t>&1O1Q8]O5S8cf3f2g03;jS8d!tq'`!tB%7SO2S8e!&3?$!sA%1IQ!tN$O2S8f!sL%8!$qR$8gQ1OQ70!s+&70O2S8hO2S8iO2f1Q8dQ8gQ8i!#mB%!so%2v!vb%8e!%_X$8j!ud&IQ7S!s9&kO2S8lg03<ES8!wE%!&5m%f0!sI$!$,U$S8n!ti$ef1O6!wn&8lQ8jQ7p!uB$Q2vO3O4O6Q8dQ70Q8hQ8E!s2&70!s2$E!#i_$oO4!w}$<bS8pft!s}$fQ8cO4eO7g03=dS8q!u~%ft!s>$g03>jS8rQ1Sfo!wz&u!yv&s!w}&tQ8KfuQ8c!sC%2!vb$uQ2^f0f>Q4|!#p~$Q7zg03@7S8v!zF+fv!sT&wQ4\Q3kO1S8x!z;+v!t6&y!t6&z!#Wi'8zQ4\f0!#@G$wO2O2i2C1n!vN$Cg03@QS8{!sR't!xD&|!{O%!{j,s!$0w04Q1k!}G/}!|-/S8~g03A8S90!wl'EQ11f0!#d/%!s4$Q11g03A]Q1Ef!%37$1i2D1y!sJ$D!sP%S91Q8|!tQ-!sj,8}O1S92O2S93!s>0XO1S94!~C$B;S95!yA-!yJ,!t\0!s19I!sS&3!&O3$3Ba!u'+CDQ1I!u'&4O2i2E1m!s]$E!vs%S96Q8tQ93Q!tM_96Q8sQ8s!$+X%8s!~Y$Q92g03ChS97Q7z!s{,4\Q4\!ss:7z!sj&!xv'!v|'8Q4PQ8}!t0'}O2O<S99OBQ8XQ94!s>&9!$oe%11!s=%O3eS9:OBQ1NQ1N!sK&!yE$!~|&NQ1N!sK$;O<f3O4Q8~Q!yy&PQ!zX+!#7:$y!tE$S9<O2S9=Q!yH=91!sY$P!t>'PO2S9>Q8z!sm&!xz%?!w9dyQ8y!v/'y!w9'Q99OBS9@O<f5O4Q9=!uF$!&D1'Ifw!}5%9AO2S9B!|F&9AQ8!s<$C!{}%9DO2Q1OQ!sG/!$?I11n!|d-9E!#bI'S9Fg03DMS9GQ9BQ9D!sk1!u<,9EO1S9HO2S9I!sb$g03E6S9J!s]$BQ3Up-0Q9!%45$!s1%Q9BO3eO3!wCA9CQ9I!v|c9AQ9A!ym'!vJ$KQ8UQ9HQ!{5N98Q8TQ9E!sn'E!zu%L!zP+9;O<O6f9O4Q!vU$E\S9MQ8WO1S9N!zE'XO2S9O!$J$01!$J'2g03F!v}$1O2S9P!$J2&g03F_S9Q!$J7Sg03GCS9R!u-$R!s7&f!tG$5O2S9S!$NS%!$|V%9T!$Nc&FQ17O1S9!ye$VO3S9WQ7?Q!sp-Q!sc+1U!sc%X!s6&!~6$3S9Y!$KTG!ss&Y!tX'v!sc%Z!t=$T!$KjCi2F4__x1!wr$F!tM$!#:a,0!#:a$9[Q!u@%\!s>+!|M%]!~l&!#kG+9^!#>?$9_Q9[O2O!&O8$Ff0f|O1!$O\&G7__sat32!s7$Gi2H!s7&3!s7$Hi2I4cstr!s4$Ii2J3HB!$MO$Ji2K4dHa!s4%Ki2L4dHl!s4%L!u1,8uQ8xO2Q8t!#<E+tQ4\Q3jO1S9`O2Q8uO2O2eQ!#E_$7`O2S9ag03H!$D8$S9bO6!sw04\Q8BQ2^!~I%c!t+-8|!st'!#Ve-oQ7]Q8t!#V]'uQ2^O4Q!#?U$pQ8zQ8Kfv!#?@%vQ26O2S9d!#Zb227fs!#Z|7fr!s;-!&>%g!&Wi$!#\65!&>%$!sE=J!sEAK!u8:Q2L!s@<M!s@<N!t;&!&>%G!vY:q!s;$!&>%HS9ef1f@!#Cq-!|10w!x$&fQ4\Q4!yP$g!#Cl$9A!#Cb$9h!|+,h!#Cb+9f!|,%012CQ!#CX+z!#5A%i!#CX-9<!#C4,9j!#8HAi!sY$?!#>G$!#<Nbz!sp$@!#?H%!#?-,9;O<f4O4Q9j!#>l+!ub+P!ux&!~~%kO2S9l!#>lF9>Q9h!sb&!#>a$m!#:ch9K!#>Y/nO<f6O4Q9l!#>Y2x!#52%oO2S9p!wG'o!#>Y%q!wJ&r!#>Y%!sG-!#>=/sQ9GQ9pQ9r!sJ1HO2S9t!xJ%9J!sH$p!#={&p!#={+pQ9p!#={FqQ9t!v>doQ9o!#=3&!ul$u!#={&!#=:3:O4Q9sQ9NQ!#<zCQ!#<n+Q!#<iU!#;r826!#:}$v!#<W,!#Bm-!%cv,S9w!sR%xQ7?Q!#<<J!#;~$v!#;~C!#;v;!~k$yQ9wO2S9zQ!#;a&9_Q9y!#;V/}!#;V&!#;K$!#;@$!#;8$!#;1$!#;%$!#:y29dQ9gO2Q!#P@09`O2Q9d!#:q$9aQ!#:\09d!#:\%9e!#7L$!sd+9i!s\'!#:Y-pQ7]Q8z!#:Y&9dQ9e!#:Y'qQ9hQ8Kfw!#:Y%w!%`G$9{!#6d2u!#6y$!&TO'9|f2fJ!#6G;x!sn&}Q!#S,&9o!#6?%~!#5_+~!#6?,}!#6?69h!#6?$:0!#6?/k!#6?,:1!|dA:0!sY$m!#6?g9h!sp$n!#6?95O4Q:1!#6?,~O2S:!#6B-o!#D?$2S:3!#6?J~!#3t&2!u6f!~|$9u!#6<,O<f7O4Q:3!#692y!#69$:4O2S:!#V6$IQ:4!#69$:6!wD&7!#69$!sG/!#69-:8Q9GQ:5Q:7!sJ1HO2S:9!#69':5Q:5!#69%:5!#69'!s=$!#69E:6Q:9!v;c:4Q:!#S}&:4O2!#66;;O4Q:8!#66~!#66@!%q,%::Q9VO3S:;!#5jS::!#5j[!~6$:<!#Jb$:=!#5j-:<!#5j/~!#5jY{!#3:$!#BH0!#5j${!#5j:{!#5j&|!#5j%!sd':0!s\'!#5j-qQ7]Q9h!#5j'{Q9|O4Q8R!#>Z$!#hZ%:!#hZ$:2Q8Y!{`%!s?&;!#hs1:4!#hs;z!#hs-z!#gj,:>Q7p!s8$!#hs%Q!#hn':>!s`&!#hn&8]Q8^Q!#hY'|!sm/?Q8Xf|Q!#gl$Q!#gg':?!sP%7SO2S:@!#gg1!s\$O2S:A!sL%!#gg%:BQ!#gQ+!s3$!#gQ+:?!#gQ':@!#O}$:C!sd&kO2S:DQ!#gA'8nQ:?Q:@!#g-,:DQ:CQ7p!ta$!#g-,oO4O4Q8pf|!sY$A!#fb&Q8qQ!uR,O4g03IPS:EQ1!&wq6}!#4Z%FQ1jO2S:G!tu$FQ1mO2S:H!&ww7:FQ1qO2S:I!s4'tO2S:J!&w}+:Kfwfw!sD&!w4%LQ8Kf}Q8cf0fK!#;D3O!|7,~!t`&M!&yS':!$$0$S:!#:g+:N!#;G'S:O!sK&1mO!$Ke$!sx/:M!&yt$!sc'!sT,t!sT%g03JZS:P!#<46:L!x\&Q!#<4-!uM%!#gc1:R!#6gAQ!sa,92O2S:S!#<Gg:LQ:S!skdFQ:F!#7g&F!#au/!#=G93O4Q:R!#=G+!wb+P!v}&!#=D&T!#=DI:N!s_&!#=Df:MQ:M!uF'M!uF0!#?S&T!#=L1p+01@!z9&!s'$V!xr'U!#=O%W!xW&X!#=O%!sG-!#=O/YQ9GQ:VQ:X!sJ1HO2S:Z!#=O+VQ:V!#=O&V!#=O+VQ:V!#=OFWQ:Z!vFdUQ:U!vF'U!#=O=AO4Q:Y!#=O4p-!tr%!#=RT6!#=i[!#aW&1!&jn$:[!#LGT!so2m!so%\!#=q+!u+~q!t;%]!u+dt!so%^!%4j,3K7!sm7f3O6S:_!#@CDi2M4__p!#d5$M!xK&!#6L-9]!#8v%`!#@M-!s?&mO2S:a!#7$39]!#8}%b!sZ6tO2S:cO2O2f1!#A:+!s+$Mf0Q:Pp+01EO2!#AFQ!tJ$:GQ:LO2S:d!}<'LQ9`O2S:eQ:H!tv1:I!sR&f!s4$eQ:J!sG$!#8f$!#Ao0OQ!sx%:Q!sm1!sb&Q!sb2g03K[S:gQ:K!#9G%3eO:Q1aQ:KfwQ7YfwQ7]Q:L!#B3%O3g03L`S:hQ1Sfxfx!sD$NO1S:iQ8KfKO6!'5/%xQ7YfxQ!s=$O3O3Q7Yfy!$=,%:U!$=,/1?!~E$?f0O2S:jQ3X!s3$Q7Yfz!${h'p+01A!#AY+!t^+!$kC$p+01C!$d3A!$c,+9!%WA%yQ1<fkO2S:k!s8/sO2S:l!sV,6o!%EZ$:m!sI+wO2S:n!t#3!sB%g!&kW&:oQ5f!tE-w!s=&p!$eA,xO2S:q!tv9!sH%i!su+r!s8&!zo$s!sN,5n!sG&t!s}+uO2S:u!sw38>!u]/mO!&nb-~!sA$O4S:v!$fhE!sh%j!ti&!s5&rO2S:w!vV-U!sz+!sX'vO2S:y!st9f!u_+zQ60!vV-4!s=&{!$ge2p+01BO2S:|!$gk1!t$2h!t$+}!se/!$h'4!y{$O1p+01@!$h1:S:~!vW/5!%\}%;0!u~+tO2S;!v]2xQ7L!sO&!$2m$<flO2S;3!u^-C!sG&4!$i/$O4S;5fzQ89fyQ21f1!$r9P4!$qp,@!sG<!'##%;6!#_|,;!'3N,!s$9S;8!$r&%;8O2O3S;9Q87Q2n!$q{5!st$!%T08!tD$!sA$tO4S;:!$q{%!ul$!wh%1!&Ch4!u,%_!tW';O1S;!&5y+2S;=!vM$Q7Yf1!#3D/B!#Ax$;>Q4]O2S;?O1g03MjS;@Q:~O1O3S;A!$rq,;BQ!$rq-;9O2S;C!$rq189O2Q;C!$rq2;9!$rq@!ub$O4O2S;D!$rq-!s^$;DO3dQ!$rl01!$o'%:|Q3fO3S;EQ3kQ7ZQ3k!$}6%:~O2O2Q;A!$s#V;4Q;3!~&%;1Q;2O4Q!#4D':}Q5fQ;0!#4d,yO2S;F!sF'xQ!~1+:z!sH&nO2Q!}g%!#3RC!#6{&:lQ:mO4Q!#6V':oQ60Q!#6,-!~U,CO!$s?2!#5u&!~:?B!~:%A!~:<;GO2Q:tO4Q:uQ:!%Zn&{!wC&89!$sH$z!$sH:;BO2S;Hg03NjQ1Sf1Q;!'F_342!#3l%!#v:643!sC?4!sC?5!sC?6!sC?7!sC?8!sC5!$\],!sC?;!s}?<!sC?=!sC?>!sC??!sC?@!sC?A!uA?B!sC58D!si4D!t-?E!t-?F!sC?G!s}?H!sC?I!sC>!#;3'O2O1S;I!sc4K!t$?L!sC?M!uD6!$],+!sC'!$]07!u~?X!s}9OQ4Y!s@+!$]9i;JQ4QQ;IQ;EQ:~f!$5v$!$]</;IO2O2Q!$\u$3k!&&T$;E!#9a'2sO2S;KQ;?!&&T%;E!w?'!%5g&!#@D$!&]2-;K!&&T$:|Q!&],%Q4b!sv,O6Q4c!s5'!&]%%!&\v%<Q4eQ;HO1O;Q!%$<$1Q;>Q;J!$vE0;>!#[o';>!#e3%;J!wS'N!#JN$CQ1Sf2!#<%/C!#<%%LQ4]!yF%MQ1[Q;GO1S;NfCQ8EQ!$vN$2Q;L!y#42!u'$!yD:3!sC?4!sC?5!sC?6!sC?7!sC?8!sC5!#5H1!sC;;!s}?<!sC?=!sC?>!sC??!sC?@!sC?A!uA?B!sC5!#5H:!t-;E!t-?F!sC?G!s}?H!sC?I!sC>!#>A'O!{$$O!sc4K!t$?L!sC?M!uD6!#5H0B!#5H>!u~;X!s}9!#5H&!s@$!#5HjPQ4QQ;OQ7{Q;N!$w?8;OO2S;Q!$k`3!sb$O2Q;Q!$k`/;O!u0$!$w?/2Q;MQ8J!t1$O3O2Q!$w2$3!#3n%D!#3n%R!w$42p+01C!wE:3!sC?4!sC?5!sC?6!sC?7!sC?8!sC5!#3I1!sC;;!s}?<!sC?=!sC?>!sC??!sC?@!sC?A!uA?B!sC5!#3I:!t-;E!t-?F!sC?G!s}?H!sC?I!sC>!#3I$!sC&S;S!sc4K!t$?L!sC?M!uD6!#3I0C!#3I>!u~;X!s}9!#3I&!s@$!#3IjTQ4QQ;S!uK,!#NB7C!#NB$B!#NB:O1S;U!$xg6;SO2S;V!#4,4T!#4,%V!#4,0SO!$xg43!#@e%;R!#@X%Q8JQ;UO1O3Q;RQ8Q!st%Q;U!#}S$R!#4G%E!#4G%WQ8UQ4]Q4\!$Jt%8J!ueBD!ue%C!ue=!wc%!$j:3;W!tq%2Q8Y!tT&F!tT&X!tTTE!tT%D!tTCS;Y!$k33;X!tW$Q;YO!$%>1p+01G!sL$U!#YJ%ZO2!#Dd+G!#f,$!s@%[Q7p!s;'Q4]!$%R0;[!sY+!'Zf$!$%U3p+0!t6$!sv+\!utNH!ut%G!utE]!t6%!$l+'2sO!$l+4!#_1'rO!#^R/^O!$l;9;_!$'M0;\!uH+!#JF$`!$'P1;\Q;!u\$a!sO+;^!#_O$b!$'S,!s3$!$'S+;\Q9U!wG%;`!$1A$;c!vZ,IQ2s!s<&dO2S;eQ!$k|39U!$k|';f!tT$`!$'t,;eQ;c!x5&!ss'!$'w1!tz&\Q;aQ;_!$'z'!uF$!sB&_!$?M'9!xI,J!{@&g!xL&h!xCEI!xC%H!#Zj<i!w]%j!t/%;_!t:+2XO2S;k!$lQ$C!$'w&k!$@=1p+01K!sR&l!$@@'!s>'!t~%m!t~&n!#Mn+n!$@M+;lO!$'?5;h!zy,;j!z6%oO2S;p!$'O1;g!$+M$;o!}/&S;q!#|g@;p!sa-!sC-qO1S;rO2S;!$kx/;oO1S;t!$$bd;hQ;s!skdgQ;g!#~/%;g!~G$Q;r!$beQ4QQ1q!sk&1qO2O<S;uOBQ;oQ;t!t''t!$j7'!s=$O3e!$+o4;q!$+o+!xM+!#7?$m!#y&$;vO2S;w!$+rI;n!sb&!wN%x!vLdmQ;m!uG'm!vL+;uOBS;y!$+x%;w!$+x5L!zz&zO2S;!zS+z!$+x$;!$sm$S;}O2Q1OQ!sG/!$+x-;~Q9GQ;{Q;}!sJ1HO2S<0!$+x';{Q;{!$+x%;{!$+x'!s=$!$+xE;|Q<0!vIdzQ;!$p~&!ul$<1!$+{;9O4Q;~Q9M!#9RJL!#45$K!#9R@S<2O!uX%PQ4\Q<2O1S<3O2!$DW~11Q!$ha$:]!$h5M:]!$Dn$<4!$h,I!w1$!$DA,9\Q:b!#4u':b!#9i$<5!$gS1p+01Q!$D:X;k!#74$;!$D:+;h!s9&kO!$fq,;@Q;iO1O2g03P<S<6!s5%6!sq09c!sq-;p!si'!#Dd-9Q7]Q;hO1Q;jO3Q;k!$ff-:Q;n!y=EJ!y=%I!#:L;<!+Ie$<8!#9U$!#:L'K!$Vn$<9!#JP227!#;E$!#Jm6p!#@|$!s>+!$gcf!t<'!#L,72I!sHDJ!sHDK!uG=Q2L!sC?M!sC?N!tG,!$gxF!vtAF!s>$!$g~I<:f1!#?F@L!xL&;Q!$gy&;z!#?9$<<!{C+<<!#?9+<;!#?97n!#?9+<8O2O1S<=O2S<>!#?9-;vQ<=!#?1&<?!#6x@<>!sY$x!s@/<=O1S<@!#>nenQ;xQ;yQ<=Q<!%z~$1Q!t#$!#=,$!s=$!#=,34O4Q<?!#=,+!vA+!#=,$z!#=,$<AO2S<B!#=,I<<!sb&;rO2S<C!#9bh<1!#<}-<D!$hX%<B!#<}5M!#<}$<EO2S<F!xa'E!#<}$<G!wt&H!#<}$!sG/!#<}-<IQ9GQ<FQ<H!sJ1HO2S<J!#<}'<FQ<F!#<}%<F!#<}'!s=$!#<}E<GQ<J!vAc<EQ<!$~h&!ul%K!$h[?<I!#<}MM!#6f$L!#<}BL!#<}/LO1S<M!#<}~!#<}$x!#<}M!#<o%!$hvT9z!#<o'<5!$ha1p+01R!#<dX<9!#4R$!#LZ08xO2Q<9!#<d1<7!#4[$6!s0%6!sl0!#s}$<!+;H$!sv,<>!sn'!#<i-:Q7]Q;nO1Q<8O3Q<9Q<:!#<i';Q<<!y%EK!y%%J!#<i<N!#<i$O!#78$!#<i'L!$]m$<P!#8V5J!#8n$!$ip'<Qf2!#89@M!st&R!#PY'<E!#89%S!#89+S!#89,R!#896<<!#89,O!#89$TO2S<U!#89-<AQ<T!#89'V!~4BU!sY$C!#89/TO1S<W!#89d<<Q<CQ<DQ<TQ<W!~U'W!#89+TQ<W!#8935O4Q<V!#89,SO2S<X!s4&!vZ%1q!x+%Y!#89JS!s_&;r!uMfE!s%$K!#86,!$jR%<Y!#835N!#83%ZO2S<[!wk'Z!#83%\!wn&]!#83%!sG-!#83/^Q9GQ<[Q<]!sJ1HO2S<_!#83+[Q<[!#83&[!#83+[Q<[!#83F\Q<_!v>dZQ<Z!x\'Z!$jUA<^!#80MN!~,%M!#80B`!#80/`!|a$!#8,~1Q!$k9$!#8,O!$k9U:=!#8,-!$j|0p+01S!#8,YP!#7r%!#EN/!s9%P!#8,2N!#8,'N!#8,1P!#8,&!'mI$!sv,<U!sn'!#8,-;Q7]Q<<O1Q<OO3Q<PQ<Q!#k>$<E!#i[%<3!$k9&<XQ8Y!|D%!s?$M!$k93<Z!#hy$<MO!#hy5OQ!#hn0O!#gv,<a!#c_%O!#hn6<!#e^&O!#hn>Q!sv/b!#hnMP!{9%O!#hnC<c!t6%!#gw2<b!tQ+2sO2S<d!#gw1<bQ<cO2S<e!sO+!#gw%<f!#gw,!s3$!#gw+<b!#gw'<d!#Tv%g!sg,dO2S<h!#gl+;f!t6$d!#gY,<hQ<g!vx&Q!#gY<Q!s_$e!#gY-!u$$!ud'O4Q!$lS9p+01R!#6[%i!$Z^$<j!u#$i!$ZS$<k!$lV7<i!#JL%l!s4'tO2S<m!$lV+<np+01LfA!sG&!xE%o!x<EQ!x<%P!#?V<p!#?V$q!u3%;_!#hT7!$mM+p+01S!uZ&r!$mP'<r!ta&s!}g,s!$mP+<t!sK&!$mP7<r!uu&uQ!sf'!sW,!$mS%Q!$mN8<o!#?g,q!zU%vO2S<w!#?g/lQ<v!#?g'x!#9hAw!u_%Q<i!#NF%y!#?r/vO1S<z!#=KeoQ<y!skdiQ<!'?Z&<i!#eO/Q<vQ<!#bH&!u#$!}U&vQ<z!#h47<x!#@r,!x7'PQ<uO2S<{!#@gJs!x$&!#@ggrQ<r!u9'r!uU0!#Bv&{!#@o5T!z^&|O2S<}!xs'|!#@o%~!xv%=0O!#@o$!sG-!#@o-=1Q9GQ<}Q=0!sJ1HO2S=2!#@o+}Q<}!#@o&}!#@o+}Q<}!#@oF~Q=!vFe|Q<|!vF'|!$muA=1!#@oMT!#3F$S!#8\>S=3O2S=4!#@r-=4!#@r2!$o$~!$o$3!$nj$!#A4P!$nTx!$n>$!tXQ!$n$+Q!$mcF!s+$!$m[3:`!#By/!$mE1:b!sD0!$m/BY!$m/X<jQ<oO2S=5!|N'oQ8xO2S=6Q<k!t`1<l!sR&7Q1EQ=6Q<m!#8G,!#Cw-p!#Cw'p!#Cw'OQ!t2%<w!t#1!st%<w!st3:gQ<nQ<oQ<v!$m<'!#<S%Q7YfAQ7]Q<oO1Q<qO3O3Q:h!$k_%MfB!sB$sO1S=8!|OER!|O%Q!|OA9fC!$n'&!t3$Q7YfBQ=8Q=9O!$n-%C!$2L%<|Q!$2L+!tJAS!tJ%R!#CQ?3Q1?Q!$ng0D!$MF/U!#Dx+O1Q=3O!$ng/W!$_sA!$^X'!$_1$oO!$k+-p!$hj$S=:!s;2HO2S=!+_O,:!$m+%=<!sL/LO2S==!t79{!t7&S=>!$nw/:l!s=&?!$_p+!w9$O2S=@!u1?}!sx+A!s],FO!$j],:!&{#$S=B!t$/JO2S=!+`23;F!sR&D!sP,BO2S=!+`-,:s!sJ&FO4S=GO4O4S=H!$o4G~!t{+I!t-,GO2S=J!t--y!sJ&KO4S=L!sO,KO2S=!+_q9z!t$+N!$o@/:!$rp%=OO4S=P!$cl4VO2S=QO2S=R!u0?|!t-+S!sh/!{H9U!{H%T!{H<!wd-;!'<+%=T!wd/IO2S=U!tY3:q!sR&V!sP,AO2S=W!t}3p!t}+X!wf%YO4O4p!#OH$=p+01N!$oVI!$m-31@!$oV2!+z'$S=!+y_3S=[!s95\!$o=%=\O2O3S=]!+5=64Q29O1O1!$o/+!sq$!sW$^!$oh5!tJ$!+5?,F!,,_$=_!'%4%=_!sb%`O5S=a!'/Z/!zy;=IQ!zT/!xc%2T!vw+bO4Q=MQ!yj$=RQ!w$/!y1%!%y1-!$pM/=c!wG5O7S=!$o/$!$os&=]O2S=e!$os1;=O2Q=e!$os2=]!$os@!uj$O4O2S=f!$os-!s^$=f!'em4!$os&=Q!&k]+=`O3O3S=g!'em&TQ1!'em?=^!+coC=XQ=W!vp$Q=UQ=VO4Q!#5F'=SQ5fQ=T!{$%h!{Z,NO2S=!+,G&=LQ!~s+=N!sK,CO2S=jQ!~W%k!sj%l!#4TA!#8@%S=mQ=;Q=<O4S=nQ!#7s'=>Q60Q=?O4S=o!#3Q4WO2S=pO2S=!%#T0!#7@&!#39>V!#39$U!#3&%S=rQ6!xo$s!#Rv/=tO2Q=BO4Q=CQ=GO4S=uO4O4O5p+01P!w{&;=Q3}O3!zK%21O5f2!$pV3=dO2S=v!'i;%!#[F&V!#|[$=w!#~337p!#=Q$!#~39RO!$&%tS!|>%!$&%=!sH=J!sHDK!uG=!$&%%!sC;M!sC?N!tG,!$&%J!vt=QO!$&%LQ4RQ2TQ=g!+=,62!'4w$4ZQ=!#]4&VQ=_O2S=xQ1IQ=wQ4\Q4RO1O!'nB&=!'5'+!$jl%=QO2!#6H$!$jl&=x!$jl$=QQ2r!~~$!$jl%!t'%!$jl'VQ=_Q26Q4R!#Ou%!sD$!'nH'=v!'nH+Q5NQ5O!':K35!#8Z$!s4,!#7v$yO2S=zO!+-R0~!'7z'={!s{'!+-<2!s[%~!+-<==z!u_$={!u%$<Q1~O!+-<,5V!sG&S=|!+-1%!s6$!'CX&=|!t+$!+-10!tC+e!uY$!+-+$Q!+-#1=yO3O3S=}Q!+,w'!s9$!t$+}Q1~!'DZ-p+01X!#3q&!#589!#5#%bO4S=~Q==Q=oO4Q=qQ=uO4S>0!#:X$PQ!#:9$OQ21f2!'[vJ!%/%&!,Cw&S>1!#>43>2!#>4%>2!x#$>3Q!+,_-1FQ1r!#>+-!si$!+,d6F!,To$2O3Q=yO4S>4!+,i5=hQ!#8m7!#86'!#75%!#Ee'>5Q!#8y%O4O4S>6Q21Q>0O4S>7!v7%!xg&!%jG0;;O1S>8!#=q,>9!v^5!'\#1>3O2S>:!#=n1=cO2Q>:!#=n2>3!#=n@!uu$O4O2S>;!#=n-!s^$>;!'\#V=FQ=!+,}%=CQ=DO4!vk-AQ5fQ=!'[_$><!#<[+OO2S>!#;m'!#;y,!w9+5!%6Z%>>!s\,DO2S>?Q!#Lc$!%-CC!#>f-bO4S>@!#>i/60!#>i%!#=,2X!}]$>A!u\1I!#=&DW!#=&$V!#=&&>B!#=&$>C!#IC1=K!#D:%kO4S>D!#D7&QQ!x}%PQ21f3!'I+5!~%$!+/L+!~#%!z0'!ya7Q!'f9D!%9J-!s;5!s%%|!}P/E!}c5F!s95G!}v'G!}v%H!}v4K!}v0F!}v1!#Hy,!t?$!#Hy,}!#7~&!&1#$>IO4S>J!~40>!'{e3!#4s$!y72!x?/!#;&$W!s|%2S>!,5L&!#CG&!#5T+O4S>L!~C9@Q!~;,S>MO2S>N!~>EHO2S>O!~>2>9O2Q>O!~>4H!~>BJ!~>+P!~>0HO1Q>P!~>E><Q!}N8>5Q!}0-S>Q!w$3!|l/>>!|l->AQ!{I0N!{I@!#:~$=p!#:~+>IO3O3S>RQ>K!#?Q%>R!#?Q3pO2!x&&Q>KQ5\Q=pQ2r!sc$!#?I%!xJ&6!|L2!x9&!wo7!|L4!'5P-!#RR4!#Rd=!#;6$!,Yb:!|E-S!s95T!|X'T!{V%Ug03QC!#;/5!sc$!|R'3Q1rO1S>V!z]0!s/,{!t53WQ2kQ>VQ>W!t5%XO2S>Y!|e&!{W;!su+!#=s3!s/&!,mL?S>ZO2S>[!|1EUO2S>\!|13NO2Q>\!|14U!|1BY!|1+]!|10UO1Q>]O3dg03Qo!|06!{[A!#3]=X!zY&!#3Z-!|'7!$,D$!|&:D!#Nk%>NQ3eQ>V!s2$XO3O3Q>[g03S9Q>MQ>Z!x3$X!#G^%>ZO2O5O4fgf2Q=tQ5SQ2\!#F;/6;Q4~g03TBS>^Q=r!xL4!s%y!,U|8!s$SS>_O2S>`!#<N+S>a!#IT$!,OP$3!wH,!yZ$b!#Mh2!%$T$W!#Mh$S>c!sF43!sF0!&>$3!%$Z$!sF+e!sF45!sF0f!sF46!sF0!'TB47!sF0h!sF48!sF0i!sF&!%$i1!sF+j!sF4;!sF0k!t-4<!sF0l!sF4=!sF0m!sF4>!sF0n!sF4?!sF0o!sF4@!sF0p!sF4A!sF0q!uV4B!sF0r!sF&!%%+:!sO+s!sF4E!sF0t!t74F!sF0u!sF4G!sF0!'Tn4H!sF0!#YG3!%%;$!sF+x!sF+f0!#VT4!%%'$!sS&!sC4L!sC?M!sC5!%%'1W!}2$!%%'9!s`2!%%'0!s}5!%%'&!s@$!%%'8S>yO3!s$R4!#TT,1Q!#5-%NO2S>zQ!'|d%!s=$>BQ!#3H${f!+jd01Q>zO2Q2NQ=rg03TbQ1MO!$c<$U@!st$MQ!'u%C!#{j>!'tj%!%jy$MO2!#|G'!'tC96|f!'t3%!#U1'1Q>`Q=sO3!u]'C!ss$VQ1Sf4!#5N%Y!#uL$!xS32p+01X!xp:3!sC?4!sC?5!sC?6!sC?7!sC?8!sC5!#561!sC;;!s}?<!sC?=!sC?>!sC??!sC?@!sC?A!uA?B!sC5!#4s:!t-;E!t-?F!sC?G!s}?H!sC?I!sC>6;Q6b!#}['!sa4K!s~?L!sC?M!uB6!#4r0X!#4r>!u|;X!s}9!#4r&!s@$!%6wh!#4o%7fCQ>{f0O6!#@]'!#@P'!#@9'!#?z'!#?c'!#?L'!#?5'!#>v'!#>_'!#>H'!#>1'!#=r'!#=['!#=D'!#=,'!#<n'!#<W'!#<@4!#<%'!#;j'!#;S'!#;<'!#:}'!#:f,!y',4~Q>{!$'h0Q!#8SVf0i2N1VpB212N!s+$B!t3&>^Q>a!#8I%|!#7|$cQ>a!'cj$!w0$2!#Uh+UO2S>}g03W3!tx$!t~142g03WP!#6R%VO1!#6?%!s0$4!s0+5!s0+6!s0+7!s0+8!s0+:!s0+;!s0+<!s0+=!s0+>!s0+?!s0+@!s0+A!s0+B!s0'1L!~|&!s=$E!s0+F!s0+G!s0+H!s0+I!s0'>|!}G&!s=$L!s0+M!s0+V!s0+W!s0+X!s0+Y!s0&OOS>~!}m:3Q!sA<4!sA=5!sA=6!sA=7!sA=8!sA3!#9c,!sA=;!sw=<!sA==!sA=>!sA=?!sA=@!sA=A!u3=B!sA=C!sw=D!sA=E!sw=F!sA=G!sw=H!sA=I!sA<1`!s\=K!sA=L!sA=M!sA-!#87^!uq'!#:4+!t#%!#:27!vO=X!sA4!#:-%!s>&!ts64e!-Cv%2Q>}Q>~!s721^!}_$!-;w$!}j&p!$;E$!-Cz+ef4f3fCO8OBOBOBi2O3sfEpB212OOBi2P4Heqm!s6$Pi2Q2m!$^=$Qi2R2WM!s2$Ri2S2MU!s2$Si2T3dSC!s3$Ti2U9diet_hull!s9$Ui2V3dHd!s3$Vi2W3dH!s@%Wi2X3dHa!s3$Xi2Y3OP!sm%Yi2Z2!s2&Zi2[3PC!+@J$[!t4%!t#%!sx%!sq%!sj'\2C!$CZ$\i2]2M!$C`$]i2^2HB!s2$^O!s-%Pi2_2m!#Hd$_!s+$R!s+$S!t0A!s+$Y!s+$Z!s+$[!sVF\!s+$]!s+$!tN'O!s-=!s890!t:$012Z!'&5$n211100001012!'v#%!sV$!u>&i2`2R!$Fp$`i2a2R!sD%a!-0~%`Q!-0~$VQ28!-0mRf=f<f;f:f9OOfX!{5%g03XZO2fWQ21fY!#^>,3ei2b1K!u1$!,;c$Z!s+$Y!s+$Ni2c2W!$Iu$c!s+$]i2d3OPR!s3$di2e3SP!uu%ei2f3SP!$PE$fi2g3x3!&94$gi2h3x3!s@%hi2i3x29!s3$ii2j3x28!s3$ji2k3x27!s3$ki2l3x26!s3$li2m3x25!s3$mi2n3x2!#CL$ni2o3x2!#Pm$oi2p3x2!#`a$pi2q3x2!tP%qi2r3x2!tP%ri2s3x1!tP%si2t3x1!tP%ti2u3x1!tP%ui2v3x1!tP%vi2w3x1!tP%wi2x3x1!tP%xi2y3x1!tP%yi2z3x1!tP%zi2{3x1!tP%{i2|3x1!tP%|i2}2x!tO%}i2~2x!tN%~i302x!tM$30i312x!tL$31i322x!tK$32i332x!tJ$33i342x!tI$34i352!&zT$35i362f!ww$36i371!x0$3!uN%Ei382rp!s8$8i392af!s2$9i3:1k!s1$:i3;2o!sI%;i3<1v!s1$<i3=2SP!s2$=i3>1Q!s1$>o").
Qed.

(* ===================================================================== *)
(** ** Part 2: small pure lemmas, RULING     (formerly ApiArm2.A6_loc)     *)
(* ===================================================================== *)
(*                     (api r2          PLAIN, lps         ): small PURE lemmas arm 6 needs that have no built r2 twin
   (RULING      proved here under their 11-15 names, each with its 11-15 source). Over the r2 vocabulary (Tr2/ArmStmtP,
   Tr2/PSpFrame) and the published r2 note site's copies of the note definitions (note_siteG_r2: vnote_d_r2). *)

(** 11-15 D17b/DP/Sp/P_arm_lib.v:76 *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** 11-15 D17b/DP/Sp/PA_fr_lib.v:105 *)
Lemma implM_prefix' : forall {A} (c : Monad.M PState A) st Q ms,
  evt psegs (fun ms' => implM psegs c st Q ms') ms -> implM psegs c st Q ms.
Proof. intros A c st Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

(** 11-15 D17b/DP/Sp/P_infO_lib.v:111 *)
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(** 11-15 D17b/DP/Sp/PA_hnO.v:67 *)
Lemma rw_cells_presP_keepO {rc : runConstT} : forall F (Wn : Z -> Prop) m m' A cs,
  rw_cells psegs m A cs -> presP F Wn m m' -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
Proof.
  intros F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
    destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
  - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
Qed.

(** the arm 6 window on r2: V and the op spill word [SPF+264, SPF+272) (the r2 twin of 11-15 P_infO_lib.v:145 W17) *)
Definition W6 {rc : runConstT} (F : actxP) (a : Z) : Prop := winVP F a \/ (ac_sp F + P_HN_OFF <= a < ac_sp F + P_PRIME_OFF).

(** 11-15 A6PO.v:68 presP_W17V, at the r2 op word: a munch of the op spill word keeps what [presP F (W6 F)] protects *)
Lemma presP_W6 {rc : runConstT} : forall F st L m m',
  RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch [(ac_sp F + 264, ac_sp F + 272)] m m' -> wmono psegs m m' ->
  presP F (W6 F) m m'.
Proof.
  intros F st L m m' HP AOK MU WM a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  unfold pclient, W6, winVP, plib_w, GLOBALS_TOP, P_V_OFF, P_HN_OFF, P_PRIME_OFF, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
  cbn. split; [| exact I].
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - lia.
  - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ L)) by (apply in_or_app; left; exact Hb).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5). lia.
  - unfold ralloc_static in NU. lia.
Qed.

(** 11-15 D17b/DP/Sp/PA_model.v:67-79 (udigits_aux_length, udecZ_length, sdecZ_length) *)
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.

(** 11-15 D17b/DP/Sp/P_fr_mut2.v:54-74 (hexdigits_aux_length, hexw_length, bytes_ok_hexdigits_aux, bytes_ok_hexw) *)
Lemma hexdigits_aux_length : forall fuel v acc, (length (DslZlib.hexdigits_aux fuel v acc) <= fuel + length acc)%nat.
Proof.
  induction fuel as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [lia|].
  destruct (v =? 0); [cbn; lia|]. specialize (IH (Z.shiftr v 4) (DslBytes.hexdigit (Z.land v 15) :: acc)). cbn [length] in IH. lia.
Qed.
Lemma hexw_length : forall w v, (w <= length (DslZlib.hexw w v) <= w + 20)%nat.
Proof.
  intros w v. unfold DslZlib.hexw. pose proof (hexdigits_aux_length 20 v []) as L. cbn [length] in L.
  rewrite length_app, KitFacts.repeatN_repeat, repeat_length. lia.
Qed.
Lemma bytes_ok_hexdigits_aux : forall fuel v acc, Forall (fun c => 0 <= c < 256) acc -> Forall (fun c => 0 <= c < 256) (DslZlib.hexdigits_aux fuel v acc).
Proof.
  induction fuel as [|f IH]; intros v acc H; cbn [DslZlib.hexdigits_aux]; [exact H|].
  destruct (v =? 0); [exact H|]. apply IH. constructor; [| exact H]. apply KitFacts.hexdigit_range. apply KitFacts.land15_range.
Qed.
Lemma bytes_ok_hexw : forall w v, Forall (fun c => 0 <= c < 256) (DslZlib.hexw w v).
Proof.
  intros w v. unfold DslZlib.hexw. apply Forall_app. split.
  - generalize (N.of_nat (w - length (DslZlib.hexdigits_aux 20 v []))) as k. intros k. rewrite KitFacts.repeatN_repeat. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. lia.
  - apply bytes_ok_hexdigits_aux. constructor.
Qed.

(** 11-15 A6PO.v:199-214: the note's line, its length and its bytes *)
Definition sdict_lineO (n rcx adler : Z) : list Z :=
  s"def_setdict n=" ++ udecZ n ++ s" rc=" ++ sdecZ rcx ++ s" adler=" ++ DslZlib.hex8 adler ++ nl.
Lemma sdict_lineO_len : forall n rcx adler, 0 <= adler < 2^64 -> 1 <= zlength (sdict_lineO n rcx adler) <= 239.
Proof.
  intros n rcx adler HA. unfold sdict_lineO, zlength, nl, DslZlib.hex8. cbv delta [DslBytes.byte].
  pose proof (udecZ_length n) as L1. pose proof (sdecZ_length rcx) as L2. pose proof (hexw_length 8 adler) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (udecZ n). generalize dependent (sdecZ rcx). generalize dependent (DslZlib.hexw 8 adler). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma sdict_lineO_bytes : forall n rcx adler, Forall (fun ch => 0 <= ch < 256) (sdict_lineO n rcx adler).
Proof.
  intros. unfold sdict_lineO, nl, DslZlib.hex8.
  repeat first [apply bytes_ok_hexw| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** 11-15 A6PO.v:163 *)
Lemma mod64_mod32_sO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof.
  intros x. assert (H64 : 2^64 <> 0) by (vm_compute; discriminate). assert (H32 : 2^32 <> 0) by (vm_compute; discriminate).
  rewrite (Z.div_mod x (2^64) H64) at 2.
  replace (2^64 * (x / 2^64)) with ((x / 2^64 * 2^32) * 2^32) by (change (2^64) with (2^32 * 2^32); ring).
  rewrite Z.add_comm, Z.mod_add by exact H32. reflexivity.
Qed.

(** 11-15 D17b/DslSpec/ArmGrowP.v:38 and :48 (ArmGrowP is not yet built on r2) *)
Lemma hstore_dinv : forall (d : DS) i kind (o' : zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.
Lemma hstore_mf0 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** 11-15 D17b/DP/Sp/PA_model.v:172 and :183, over the published note site's vnote_d_r2 (= PA_model.vnote_d, body word
    for word) *)
Lemma vnote_d_mf : forall fold l d, zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d_r2. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.
Lemma vnote_d_dinv : forall fold l d, zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL OB [W L A H00 HB HI]. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  pose proof (vw_digest _ W) as DG. pose proof (fnv_fold_range l _ DG) as FG.
  unfold vnote_d_r2. destruct W. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
Qed.

(* ===================================================================== *)
(** ** Part 3: the arm (Section Arm6r2) and the closing theorem            *)
(* ===================================================================== *)

(** the W6 window inside the arm's own write set (the r2 twin of 11-15 P_infO_lib.W17_arm) *)
Lemma W6_arm {rc : runConstT} : forall F a, W6 F a -> winArmP F a.
Proof.
  intros F a [X|X]; unfold winArmP, winVP, P_V_OFF, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in *; lia.
Qed.

(** the four pscratch bands across a [presP F (W6 F)], the op word handed in as a word cell (the r2 twin of 11-15
    P_infO_lib.pscratch_W17, P_infO_lib.v:288) *)
Lemma pscratch_W6 {rc : runConstT} : forall F m m' scr hl loc w,
  pactx_ok F -> rw_cells psegs m (ac_sp F) [CB 80 scr] -> rw_cells psegs m (ac_sp F + 280) [CB 240 hl] ->
  rw_cells psegs m (ac_sp F + 1168) [CB 56 loc] -> presP F (W6 F) m m' -> rw_cells psegs m' (ac_sp F + 264) [C8 w] ->
  pscratch F m'.
Proof.
  intros F m m' scr hl loc w AOK S0 S1 S2 PR OW. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME in *.
  unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF. split; [| split; [| split]].
  - exists scr. eapply (rw_cells_presP_keepO F (W6 F) m m'); [exact S0| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W6, winVP, P_V_OFF, P_HN_OFF, P_PRIME_OFF in X. cbn in Ha. lia.
  - exists (le8 w). eapply rw_cells_recast; [exact OW| split; [exact (length_le8 w)| exact I]| reflexivity| reflexivity].
  - exists hl. eapply (rw_cells_presP_keepO F (W6 F) m m'); [exact S1| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W6, winVP, P_V_OFF, P_HN_OFF, P_PRIME_OFF in X. cbn in Ha. lia.
  - exists loc. eapply (rw_cells_presP_keepO F (W6 F) m m'); [exact S2| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W6, winVP, P_V_OFF, P_HN_OFF, P_PRIME_OFF in X. cbn in Ha. lia.
Qed.

Section Arm6r2.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  Hypothesis TW : towrite_stmt.
  Hypothesis WD : want_def_site_stmtO_r2_stmt librep hp.
  Hypothesis STAGE : stage_siteP_stmt librep hp.
  Hypothesis DSD : deflateSetDictionary_siteO_r2_stmt librep hp.
  Hypothesis NOTE : note_siteG_r2_stmt.
  Hypothesis CNT_SKIP : cnt_skip_r2_stmt.
  Hypothesis TAIL_GEN : tail_generic_r2_stmt.
  Hypothesis ACCT : acct_from_tailK_r2_stmt librep hp.
  Hypothesis Z6 : zstepD 6%N = ZArmsGen.op_def_setdict raw_malloc raw_free ps_so set_so_ps.

  Theorem dsetdict_r2 : @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 6%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (hn & SB1) & (hl & SB2) & (loc & SB3)). unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in SB1, SB2, SB3.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 6%N d) with (zstepD 6%N d).
    rewrite Z6. unfold ZArmsGen.op_def_setdict.
    unfold arm_regsP. rewrite <- P_D6_ENTRY_arm. unfold wz in *.
    (* the op spill word [SPF+264, SPF+272) as one word cell *)
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 hn [] SB1) as SBw. cbn [zcells zjunks app] in SBw.
    set (w264 := zjunk _) in SBw.
    (* ==== +0xd50: the op word saved ; want_def(V, NULL) ==== *)
    apply implM_prefix'. eapply (op6_s0 _ (ac_sp F) (Z_to_bv 64 w264) m FR fc); [lia| lia| exact MEMI| exact SBw|].
    intros m1 OPC1 MU1 WM1 MI1. apply evt_done.
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT, P_V_OFF in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; cbn; lia]. }
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1).
    { destruct BAND as (af0 & rp0 & PB0 & PP0). exists af0, rp0. split.
      - eapply rw_cells_transport; [exact PB0| exact MU1| exact WM1| unfold P_BAND_OFF; rewrite const_cells_size; cbn; lia].
      - eapply rw_cells_transport; [exact PP0| exact MU1| exact WM1| unfold P_PRIME_OFF; cbn; lia]. }
    assert (MC1 : MemInvP librep hp F d st m1).
    { eapply (minv_reframe librep hp LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    destruct MC1 as [c1 MC1].
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    (* ==== w <- want_def (hn = NULL) ==== *)
    eapply implMD_bind.
    { eapply (WD F d st m1 c1 LA1 LBL1 errv1 0);
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1| exact SO1| exact PAY1
              | exact CFG1| exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'| exact DI
              | (unfold ZD_TICKS_P_r2; lia)| lia| (left; reflexivity)| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even P_D6_RET_WD) by (unfold P_D6_RET_WD; cbn; lia).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    (* ==== t <- zget ==== *)
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    (* the window from the entry *)
    assert (PR01 : presP F (W6 F) m m1) by (eapply (presP_W6 F st (LA ++ LBL) m m1); [exact HP| exact AOK| exact MU1| exact WM1]).
    assert (PR02 : presP F (W6 F) m m2).
    { eapply presP_trans; [exact PR01|]. eapply presP_mono; [| exact PR2].
      intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity]. }
    (* the op word at m2 *)
    assert (OPC2 : rw_cells psegs m2 (ac_sp F + 264) [C8 (Z_to_bv 64 (Z.of_N 6))]).
    { eapply (rw_cells_presP_keepO F (hnWinO_r2 F 0) m1 m2); [exact OPC1| exact PR2| lia| cbn; lia|].
      intros a Ha [X|[X _]]; [unfold winVP, P_V_OFF in X; cbn in Ha; lia| apply X; reflexivity]. }
    (* the constant band and the sc_dict cell *)
    pose proof BAND2 as (af2 & rp2 & PC2').
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) SCC) as [_ SCC34]. cbn [cells_size csize Nat.add] in SCC34.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC34) as [SD24 _]. cbn [cells_size csize Nat.add] in SD24.
    replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24 by lia.
    clear SCC34.
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN3L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    (* ==== +0xd60: the NULL tests ; stage_bytes(V, sc_dict, 32768, K_RAW) ==== *)
    apply implM_prefix'.
    eapply (op6_s1 _ (ac_sp F) pv (A3 + 16) (ac_k F) af2 rp2 m2 FR2 fc2); [lia| lia| exact PVR| clear - Y1 Y4 AH; lia| exact MEMI2| exact PC2'| exact SD24| | |].
    - (* ===== want_def gave NULL: SKIP (+0x2470, then the rc-2 counter +0x3b08) ===== *)
      intros PV0.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; clear -X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      pose proof (pscratch_W6 F m m2 scr hl loc _ AOK SB0 SB2 SB3 PR02 OPC2) as PSCR2.
      assert (PRA2 : presP F (winArmP F) m m2) by (eapply presP_mono; [exact (W6_arm F)| exact PR02]).
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      destruct (ACCT LR_FRAME LR_VM F 6%N d d2 m m2 st2 c2 DSL_SKIP AOK NOK NLE NSK ltac:(unfold DSL_SKIP; lia) MC2 PSCR2 PRA2 DI2 AF2)
        as (WFC2 & V2'' & MEMI2' & SP0 & SPB & PRM2 & TK).
      eapply (og_t2470 _ (ac_sp F) c2 6 (ac_k F) af2 rp2 m2 FR2 fc2); [lia| lia| lia| exact MEMI2'| exact WFC2| exact V2''| exact OPC2| exact PC2'|].
      intros m' y10 y11 y12 Vm' MUm' WMm' MIm'.
      eapply (CNT_SKIP _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c2 FR2 fc2 WFC2 m' 6); [exact Vm'| | exact WMm'| exact MIm'| eapply TK; exact FRM2].
      unfold tail_fp, P_V_OFF. exact MUm'.
    - (* sc_dict = NULL: impossible (it points into the arena) *)
      intros _ SZ. exfalso. clear - SZ Y1. lia.
    - (* ===== the stream at pv: stage, deflateSetDictionary, the note ===== *)
      intros PNZ _.
      destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      rewrite T3. cbn [negb].
      (* ==== d <- stage SC_DICT K_RAW (the stage site, sp = SPF) ==== *)
      eapply implMD_bind.
      { eapply (STAGE F d2 st2 m2 c2 (ac_sp F) (A3 + 16) 2%nat K_RAW FR2 fc2);
          [ exact AOK | exact MC2 | exact DI2 | lia
          | replace (PDSL_STATICS + 8 + 8 * Z.of_nat 2) with (PDSL_STATICS + 24) by lia; exact SD24
          | clear - Y1 Y4 AH; lia | left; reflexivity | unfold STAGE_DEPTHP; clear - ALO; lia | lia | clear - A16; Z.div_mod_to_equations; lia ]. }
      cbv beta. intros inb d3 st3 ms3 PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3 & EH3 & EA3 & K23 & MF23 & DI3
                       & ILEN & IBOK & IBY & MU3 & WM3 & PR23).
      rewrite (ret_pc_even P_D6_RET_STAGE) by (unfold P_D6_RET_STAGE; cbn; lia).
      change (Z.of_N (scr_cap 2)) with 32768 in ILEN, MU3.
      assert (PWS3 : pws c3 = pws c2) by (unfold pws; rewrite EH3; reflexivity).
      pose proof K23 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
      set (nst := zlength inb) in *.
      assert (NR : 0 <= nst <= 32768) by (subst nst; zlen; lia).
      unfold STAGE_DEPTHP in MU3.
      (* the op word and the statics cell at m3 *)
      assert (OPC3 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 (Z.of_N 6))]).
      { eapply (rw_cells_presP_keepO F (winVP F) m2 m3); [exact OPC2| exact PR23| lia| cbn; lia|].
        intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      assert (SDm3 : rw_cells psegs m3 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
      { eapply rw_cells_transport; [exact SD24| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - Y1 Y2 Y3 Y4 Y5 CE ALO AL AH. lia. }
      pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      pose proof BAND3 as (af3 & rp3 & PC3').
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}) by (rewrite J3H; exact NTH).
      assert (PWSL3 : nthN slot (pws c3) 0 = pv) by (rewrite PWS3; exact PWSL).
      (* ---- the model: deflateSetDictionary (Api14) is pure; then hstore ---- *)
      lazymatch goal with |- context [Api14.deflateSetDictionary14_m ?a ?b ?cc] =>
        destruct (Api14.deflateSetDictionary14_m a b cc) as [ds' zr] eqn:ER end.
      cbv beta iota.
      apply implMD_modify_bind.
      set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |}) in *.
      set (d5 := sd_h d3 (set_nthN slot (d_h d3) e')) in *.
      (* ==== +0xd8c: s8 := statics ; jal deflateSetDictionary(s, sc_dict, n) ==== *)
      apply implM_prefix'.
      eapply (op6_s2 _ (ac_sp F) pv (A3 + 16) nst (ac_k F) af3 rp3 m3 FR2 fc2);
        [lia| lia| exact PVR| clear - Y1 Y4 AH; lia| exact NR| exact MEMI3| exact PC3'| exact SDm3|].
      rewrite <- PWSL3.
      eapply evt_cut.
      { eapply (DSD F d3 st2 m3 c3 slot hnv z ds (A3 + 16) inb);
          [ exact AOK | exact MC3 | exact DI3 | exact SLT | exact NTH3 | exact SDm3 | exact IBY | exact IBOK | exact ILEN
          | unfold P_D6_RET_DSD; vm_compute; reflexivity
          | exact FRM2 ]. }
      intros ms4 PO4. rewrite ER in PO4. cbn beta iota in PO4.
      destruct PO4 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR4 & fc4 & m4 & -> & FRM4 & RCR & MC5 & PR34U & ADL & ADR).
      set (rcv := zr_rc zr) in *.
      assert (DI5 : dinv d5) by (subst d5 e'; apply hstore_dinv; [exact DI3| reflexivity| unfold K_DEF; lia| exact HNR]).
      assert (MF05 : mf 6 d d5).
      { replace 6 with (6 + 0 + 0) by reflexivity.
        eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF23| lia| lia]| subst d5; eapply hstore_mf0; exact MF23| lia| lia]. }
      assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF05); pose proof (mf_fe _ _ _ MF05); lia).
      assert (OB5 : d_out_bytes d5 + 239 * 2 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF05) as OBX; clear - OBX RM3; lia).
      (* ==== +0xda4: a4 := s->adler ; s0 := rc ; dsl_note(V, fmt, n, rc, adler) ==== *)
      rewrite (ret_pc_even P_D6_RET_DSD) by (unfold P_D6_RET_DSD; cbn; lia).
      eapply (op6_s3 _ (ac_sp F) (nthN slot (pws c3) 0) (Z_to_bv 64 nst) (Z_to_bv 64 rcv) (Z_to_bv 64 (zs_adler (zr_strm zr))) m4 FR4 fc4);
        [rewrite PWSL3; clear - PVP; lia| exact ADL|].
      apply evt_done.
      assert (NRU : 0 <= nst < 2^64) by lia.
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F) d5 st2 m4 c3 ZF_def_setdict_n _
                  [PA_lu nst; PA_i rcv; PA_lu (zs_adler (zr_strm zr))] AddrP.a_target_run_20 [] []);
          [ exact AOK | exact MC5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]
          | unfold nl; apply A6_line.zline_def_setdict; [exact NRU| exact RCR| exact ADR]
          | vm_compute; reflexivity
          | apply sdict_lineO_len; exact ADR
          | apply sdict_lineO_bytes
          | unfold zlength; cbn [length Z.of_nat]; lia
          | clear - OB5; lia
          | exact FRM4 ].
        split; [split; [exact NRU| apply unsigned_lit; exact NRU]|].
        split; [split; [clear - RCR; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_sO]|].
        split; [split; [exact ADR| apply unsigned_lit; exact ADR]| exact I]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
      pose (l1 := sdict_lineO nst rcv (zs_adler (zr_strm zr))).
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply sdict_lineO_len; exact ADR).
      assert (DI6 : dinv (vnote_d_r2 true l1 d5)) by (apply vnote_d_dinv; [clear - LL1; lia| clear - OB5; lia| exact DI5]).
      assert (MF06 : mf 7 d (vnote_d_r2 true l1 d5)).
      { replace 7 with (6 + 1) by reflexivity. eapply mf_trans; [exact MF05| apply vnote_d_mf; [clear - LL1; lia| exact PC5]| lia| lia]. }
      set (d6 := vnote_d_r2 true l1 d5) in *.
      set (c6 := vnote_vmc_f_r2 true l1 c3 (zlength l1) (vnote_emitted_r2 c3 (zlength l1))) in *.
      rewrite (ret_pc_even P_D6_RET_NOTE) by (unfold P_D6_RET_NOTE; cbn; lia).
      (* the op word at m6 *)
      assert (OPC6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 (Z.of_N 6))]).
      { eapply (rw_cells_presP_keepO F (winVP F) m3 m6); [exact OPC3| eapply presP_trans; [exact PR34U| exact PR6]| lia| cbn; lia|].
        intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      (* the window: W6 from m to m6 *)
      assert (PR06 : presP F (W6 F) m m6).
      { eapply presP_trans; [exact PR02|].
        eapply presP_mono; [| eapply presP_trans; [exact PR23| eapply presP_trans; [exact PR34U| exact PR6]]].
        intros a X; left; exact X. }
      pose proof (pscratch_W6 F m m6 scr hl loc _ AOK SB0 SB2 SB3 PR06 OPC6) as PSCR6.
      assert (PRA6 : presP F (winArmP F) m m6) by (eapply presP_mono; [exact (W6_arm F)| exact PR06]).
      assert (AF6 : arm_frame d d6) by (eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
      (* ==== ret (rc_okZ rc), the accounting; +0xdc4 snez s11,s0 ; j +0x3964 ; the shared tail ==== *)
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      destruct (ACCT LR_FRAME LR_VM F 6%N d d6 m m6 st6 c6 (rc_okZ rcv) AOK NOK NLE NSK RCB MC6 PSCR6 PRA6 DI6 AF6)
        as (WFC6 & V6' & MEMI6' & SP0 & SPB & PRM6 & TK).
      eapply (op6_s4 _ rcv m6 FR6 fc6); [exact RCR|].
      replace (if rcv =? 0 then 0 else 1) with (rc_okZ rcv) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); reflexivity).
      eapply (og_t3964 _ (ac_sp F) 6 m6 FR6 fc6); [lia| lia| lia| exact MEMI6'| exact OPC6|].
      eapply (TAIL_GEN _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c6 FR6 fc6 WFC6 m6 6 (rc_okZ rcv)); [lia| exact RCB| exact V6'| exact PRM6| exact MEMI6'|].
      eapply TK. exact FRM6.
  Qed.

  (** op 6's step at the instance, through Z6 *)
  Lemma zstep6_all : zstepD 6%N = ZArmsGen.z_stepD_all raw_malloc raw_free ps_so set_so_ps 6%N.
  Proof. rewrite Z6. reflexivity. Qed.

  (** BK6 (   's BK<k>, now proved here): the budget keep at 6 with no stream fact, from       BudKeepB.kb_op6 (as
      D17b/DslSpec/BudConc.bud_keep_df proves it at the instance);          's U_A06 r2 text, plain names *)
  Lemma BK6 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 6%N.
  Proof.
    intros d s B HB _ _ BD. assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
    unfold dtD_step, zlib_targetDP, zlib_targetD, z_stepD. rewrite zstep6_all.
    exact (BudKeepB.kb_op6 raw_malloc raw_free ps_so set_so_ps B H0 d s BD).
  Qed.

  (** BKK6 at the stream facts: from       BlkKeepPs.kk_op6 (as D17b/DslSpec/BlkConc.blk_keep_setdict proves it at the
      instance): zlib 1.4's deflateSetDictionary keeps dsk_blk only for a stream with dsk_rdi *)
  Lemma BKK6 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf BudKeepC.PSd 6%N.
  Proof.
    intros d s B HB DI PS BD KD.
    unfold dtD_step, zlib_targetDP, zlib_targetD, z_stepD. rewrite zstep6_all.
    apply (BlkKeepPs.kk_op6 raw_malloc raw_free ps_so set_so_ps B HB d s).
    split; [split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]]| exact KD].
  Qed.

  (**       the librep field that gives PSd from the memory invariant (site LibRepBud_r2, PROVED e90ebb08) *)
  Hypothesis LR_PSD : LibRepBud_r2.LR_PSD_stmt librep hp.

  (** THE ROW: the x form, then the budget lift at the stream facts (ArmBud_r2.arm_stmtPxB_of BudKeepC.PSd,     /     ) *)
  Theorem P_A06_proof_lemma : P_A06_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A06_stmt.
    apply (arm_stmtPxB_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp BudKeepC.PSd 6%N).
    - exact LR_PSD.
    - exact (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 6%N dsetdict_r2).
    - intros d s B HB DI _ BD. exact (BK6 d s B HB DI I BD).
    - exact BKK6.
  Qed.
End Arm6r2.
