(*                       PROOF of the fixed statement P_A16_stmt (                                  = D17b/DP/Tr2/Seg/P_A16.v,
   md5             ): ARM 16 (OP_INF_SETDICT) of target_run on the r2 PLAIN pin (api r2         ,            , lps         ),
   entry target_run+0x65c, exit target_run+0x3b2c. Port of the 11-15 D17b/DP/Sp/P_setdictO.v (setdict_O, l.206-642) over the
   r2 vocabulary D17b/DP/Tr2/{PSpFrame, ArmStmtP} with the FREE librep / hp (        R1,    , R7), the shared r2 sites as
   Section hypotheses (R3, R5,    ,    ,    ) and the arm's own machine walk P_A16_walk (os16_s0 .. os16_s5, os16_skip).
   Section hypotheses (11-15 source in P_setdictO.v unless named):
   - LR_FRAME, LR_VM, LR_ZSTRM: Tr2/ArmStmtP.arm_machP fields lr_frame, lr_vm, lr_zstrm (   ; carry srep_def_frame l.93,
     srep_inf_frame l.95, srep_def_map l.97, srep_inf_map l.99, trep_frame l.101, trep_fp l.103 and the LibRepP slot_rep use
     l.358-363, l.599);
   - LR_INF_MSG: sites/LibRepMsg_r2 (   ; SREP_INF_MSG_P l.113 + the alignment l.591);
   - TW: towrite_stmt l.109 (   );
   - want_inf_site_stmtO_r2: WI l.111 (A_wantinfO_stmt.v:141);
   - stage_siteP_stmt_r2: STAGE l.115 (A_stageO.v:132);
   - inflateSetDictionary_siteP_r2: ZI_SD l.116 + ZI l.110 + the LibRepP re-file l.415-545 (R7);
   - note_siteG_r2 (A_noteGO.v:74), note_msg_siteO_r2 (PA_notemsg.v:117): proved lemmas in 11-15, sites by R3;
   - acct_from_tailK_r2 (P_infO_lib.v:243), tail_generic_r2 (P_tails.v:150), cnt_skip_r2 (P_tails.v:63): row P_H1_ACCT (R3.5);
   - Z16 l.117 (R4: dsl.c fa6ddf48 l.1253-1263 = ZArmsGen.op_inf_setdict);
   - BK16, BKK16 (   ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmKitP BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A16.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2 note_msg_siteO_r2 LibRepMsg_r2 acct_tailK_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import want_inf_site_stmtO_r2 stage_consts_r2 stage_siteP_stmt_r2 inflateSetDictionary_siteP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P_A16_proof () := KReplay.lz_vm "#$y1I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec7VmCells3vmc00I;!spU4D17b2DP3Tr28PSpFrame6pconst00I45stdpp9bitvector;definitions2bv00K!uS=N02!sD=8positive!sKI3!vc,4Init9Datatypes6option00C!wt:5!wd$7Prelude5bvmap!tAG1C56Stdlib6ZArith6BinInt1Z2le!um>Z02!s`<3add!sC=pow!u]25Logic3and!w0@Z!t{@tC!yyV3Lib3Mem7mem_invC:!ys]5DPImg5psegs!{Ug6vmc_wf00C!|JgVAT!v?[4Step8rw_cellsK!za;4list02I!t4Z5!tv$4cell00K!skf1C!~6@7Z_to_bv!uFB1C!#3vj7PCONSTS!swl=set_digest_rc!s}l;acc!s~'!z9g9mv!st^!xD$!tf$5munchC<!u]a2Pf;P_A16_proof7skip_fp!tibwmono!|n\Exec3ev!v>\6MState2MS!u=a3mkR!y]mP_FNV_PRIME!#6Ud<PDSL_STATICS!xrr<P16_CNT_SKIPK!#<pB2!w&[8PropExec7seg_rom!wsa:!{u$_refl!sob!z{$!so\!~M4wf!#3Cm4zu64!zRl:pk_cfg_len!szl9ZCAP_4010!syr2!syo<cfg_step_max!s|l5pk_c!unncfg_terse!#44lcfg_repeats!s{l6pk_pay!zUppay!zUp7pk_see!#HV<4land!t=m!zq$80!w&pcfg!svmP_IHDR!}Zr8!}Zo;P_FMT_SHORT!s{l8!tv$CMP!#:U[StepFast;sf_evt_stepK!#S9C!#HLAD!#HL%_obligation_1K!#R:?5Instr5instr06!sRHmsize04!#IY<bool0!tFB!#SZ&4tree02!sSO1!#?4C!sH3!#Ri$2eq01I!s@;!#UZ;!#ZPA:fetch_wordI!v0A0!vPB2!tPZ8is_ecall!tN=prod00I!xxM!tz>!sr$1!#Y$ADecodeC:d!s-$_any!|8d?sf_install_load!{qA6bv_add!#ZwH4sext!uh<3nat!#\X-!sE71I!#RO@0!t|A:bv_extract!#^S?1!y9K6BvBase@le_bytes_to!za$K!yyY>!#bu&resul!ue$!vv?3Sem4core00K!sOJ1!wpI9bvmap_set!yfhload8_direc!#H#g7mv_prog!srg;!sr&_len!svg5mv_pc!#KSgmv_op_off!stg<mv_frame_end!swg6mv_cf!wJh:!sq%_len!#^{f2!tbk!#HJ&!suf8mv!#J<%!zrj!#L~'!z$jbudget!uaksteps!~Ikn_ok!vUkn_liberr!vUkn_skip!stg=mv_saw!tnn:mv_la!#e7$!xFjn_chk!vZmfail!stkfailed!wPkalloc_ba!}gi<mv_out!#>c$!swg>!sw&writt!#:Wh6mv_rng!y@karena!~`klive!#8hf5!vGhh!x5l4mv_h!vCkbi!#:Iln!ssk:mv_scratc!u^X!#Dy/=sf_addr_ztobv!#[c;6of_natC!#Q968eq_trans!#JG@;bv_unsign!#3XX!#jQ/9b_addsex!#Gs[4StepD!t_'_!#V}&add!vrd6!vr$1!snd7sf!#kL$!w<;ind_r!vjd5v_xor!#aN=xo!t3\7ZBridgeBinr64!xn+_lit!syc6zr!sm$!#NdC5alu64!#[fGaluop06!vqd7alu_xor!#]WM:!yEd8sf_congT!u5d6!{n$i!vyE2w!#UtA9bv_!~Qa!#zj%6w0_lit!x4N1!u}d8alu!v#$!x5N8!}Egmul!$5E<mul!|Ic7zr_!~4$!xOD7mul_div!#e4Hul!w>h5m_mul!w;NB!{Xgxori!vwcA!#57-_lan!#`yA7bv_wrap!zii!u8g;zr!u-$_lit!zB<>pow_pos_nonneg!#hg74True00!sj<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uB$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKin!#jq=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA!smJ5!t_E7!w$<8B!uN&C!yQ@CZ!sT$Checker_sound!sXA=!sX0C!ye<4find!#o[Zstore_ok!sfZ<write_to_mem!#jtQ=Z_to_!#jy&!#ArElow3!$4P[3Mem2wa!se_3le4C3!#6B$7tac!uw$f_equal_help!#GC76eq_sy!$5g[4Step=wa_of!#J7&!#4v;9add_assoc!tX<ind!tX`D!$GQ&_!yP'_a!$A2\!#R:$cell_atI!#ry?0!t3a5csize!uq`>!uh%!#rg$4'!#;n[!#RM-!sy%goa!#?IN7!$#FM3!tud@!#y#,!t}$!vca!yV+bou!zJ]!xC%:!zH&!xHcD!$S$%!wU&c!xQ$K!#?0<1!t<`A!|Q4!u|a6c!#]F[!w]6write!t_a8!~/$up!xL\3TacA!v;%lb_of!yB&!~~;6length!t<fu!t<-!st^5dfact!sh_?!zH&tx_introK!sr^4ib!#CJ$!{663and01!#8|77!#:x%!v#`ib!{E^3Tac9!v#+!sl_@!{E+!#{i$h!$4-8or!#Gp7;ZifyClasses7rew_iff!sMB5mkre!#^k9if!#_1&!si@6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morph!u1Ceq!vB$!#@614Znat5Nat2Z9i!#No&!#M[?2!#K?E6!#I3D3!sIE!#E-_:!#4/$_le4!zd_=!$RT$!#Gy$!za95False!#PMG!#>8[!$S@$6inside!ska;!$T,$!#9J_!#HH%!#]c\!#@W-store!$3q^!xa58!#C@M!#Bld!#e/&!#l@hbtgt!$\_q8acct2_bv!#=E;3app!#:nV!#t%23vmc01!u5sP16_SKIP".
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
(** ** the arm's own machine walk (target_run+0x65c .. +0x3acc, +0x2470 .. +0x3b08)   *)
(* ===================================================================== *)

Definition P16_ENTRY : Z := (addr! (AddrP.f_target_run + 0x65c)).       (** = P_ARM_ENTRY 16 *)
Definition P16_RET_WI : Z := (addr! (AddrP.f_target_run + 0x66c)).      (** ra of the jal want_inf *)
Definition P16_RET_STAGE : Z := (addr! (AddrP.f_target_run + 0x698)).   (** ra of the jal stage_bytes *)
Definition P16_RET_ISD : Z := (addr! (AddrP.f_target_run + 0x6b0)).     (** ra of the jal inflateSetDictionary *)
Definition P16_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0x6cc)).    (** ra of the jal dsl_note *)
Definition P16_RET_MSG : Z := (addr! (AddrP.f_target_run + 0x6d8)).     (** ra of the jal note_msg *)
Definition P16_SKIP : Z := (addr! (AddrP.f_target_run + 0x2470)).       (** the shared rc = 2 head of the want_* arms *)
Definition P16_CNT_SKIP : Z := (addr! (AddrP.f_target_run + 0x3b08)).   (** the n_skip counter block of the accounting tail *)
Definition P16_FMT : Z := AddrP.a_target_run_14.                         (** .rodata "inf_setdict n=%lu rc=%d\n" *)

(** the V bytes the skip head writes, inside the accounting tail's footprint (P_tails.tail_fp's r2 form): [V+88, V+120)
    (last_rc at V+116) and [V+160, V+168) (digest) *)
Definition skip_fp (SP : Z) : list (Z * Z) := [(SP + P_V_OFF + 88, SP + P_V_OFF + 120); (SP + P_V_OFF + 160, SP + P_V_OFF + 168)].

Lemma P16_ENTRY_arm : P16_ENTRY = P_ARM_ENTRY 16.
Proof. vm_compute. reflexivity. Qed.

(** target_run+0x65c: the op word saved at sp + 264 ; want_inf(V, NULL) *)
Lemma os16_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 264) [C8 x19] -> munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P16_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_want_inf) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P16_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI OPC K. unfold P16_ENTRY, P16_RET_WI in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd s3,264(sp) ; add a0,sp,520 ; li a1,0 ; jal want_inf *)
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** target_run+0x66c: back from want_inf (a0 = the stream word): the two NULL tests (s, sc_dict), stage_bytes(V, sc_dict,
    32768, K_RAW) *)
Lemma os16_s1 : forall (Q : machine_state -> Prop) (SP pv sdict : Z) (k : pconst) (af rp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= sdict < 2^64 -> mem_inv psegs m ->
  PCONSTS m SP k af rp ->
  rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  (* s = NULL: target_run+0x2470 *)
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P16_SKIP) fc None m (seg_rom psegs))) ->
  (* sc_dict = NULL: target_run+0x2470 *)
  (pv <> 0 -> sdict = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 sdict) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P16_SKIP) fc None m (seg_rom psegs))) ->
  (* both live: at stage_bytes's entry *)
  (pv <> 0 -> sdict <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P16_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 sdict)
                      (Z_to_bv 64 32768) (Z_to_bv 64 1) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_stage_bytes) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P16_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR SDR MI ST SD KS0 KS1 KC.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF in ST. destruct ST as [ST STP].
  unfold P16_RET_WI, P16_RET_STAGE, P16_SKIP, PDSL_STATICS in *.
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

(** target_run+0x698: back from stage_bytes (n in a0): s8 := statics ; a1 := sc_dict ; s1 := n ; a2 := (int) n ; a0 := s ;
    jal inflateSetDictionary *)
Lemma os16_s2 : forall (Q : machine_state -> Prop) (SP pv sdict n : Z) (k : pconst) (af rp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= sdict < 2^64 -> 0 <= n <= 32768 -> mem_inv psegs m ->
  PCONSTS m SP k af rp ->
  rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P16_RET_ISD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 pv) (Z_to_bv 64 sdict)
                   (Z_to_bv 64 n) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_inflateSetDictionary) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P16_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR SDR NR MI ST SD K.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF in ST. destruct ST as [ST STP].
  unfold P16_RET_STAGE, P16_RET_ISD, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 24) with AddrP.d_sc_dict in SD by reflexivity.
  (* ld s8,256(sp) ; ld a1,24(s8) ; mv s1,a0 ; sext.w a2,a0 ; mv a0,s0 ; jal inflateSetDictionary *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  replace (n + 0) with n by lia. rewrite (swrap32_id n) by lia. exact K.
Qed.

(** target_run+0x6b0: back from inflateSetDictionary (rc in a0): s2 := rc ; dsl_note(V, fmt, n, rc) *)
Lemma os16_s3 : forall (Q : machine_state -> Prop) (SP : Z) (n rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P16_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 n (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P16_FMT) n rc x14 x15 x16 x17
                   rc x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 n rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P16_RET_ISD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P16_RET_ISD, P16_RET_NOTE, P16_FMT in *.
  (* mv s2,a0 ; auipc a0 ; add a1 = fmt ; add a0,sp,520 ; mv a2,s1 ; mv a3,s2 ; jal dsl_note *)
  do 7 zstep. exact K.
Qed.

(** target_run+0x6cc: back from the note: note_msg(V, s) *)
Lemma os16_s4 : forall (Q : machine_state -> Prop) (SP : Z) (pv : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P16_RET_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 pv x9 (Z_to_bv 64 (SP + 520)) pv x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_note_msg) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 pv x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P16_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P16_RET_NOTE, P16_RET_MSG in *.
  (* add a0,sp,520 ; mv a1,s0 ; jal note_msg *)
  do 3 zstep. exact K.
Qed.

Lemma snez_rc : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? Z.land rcz 18446744073709551615) = (if rcz =? 0 then 0 else 1).
Proof.
  intros rcz RC. destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  assert (0 < rcz mod 2 ^ 64).
  { destruct (Z.lt_ge_cases rcz 0).
    - rewrite <- (Z.mod_add rcz 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite Z.mod_small by lia. lia. }
  destruct (Z.ltb_spec 0 (rcz mod 2 ^ 64)); [reflexivity| lia].
Qed.

(** target_run+0x6d8: back from note_msg: j +0x104c ; snez s11,s2 ; j +0x3964 ; li s5,1 ; add s4,sp,712 ; ld s3,264(sp) ;
    j +0x3acc (the accounting tail P_ACCT with s3 = op, s11 = rc) *)
Lemma os16_s5 : forall (Q : machine_state -> Prop) (SP rcz op : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 op)] ->
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) (Z_to_bv 64 op) (Z_to_bv 64 (SP + 712)) (Z_to_bv 64 1) x22 x23 x24 x25 x26
                   (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P16_RET_MSG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB OPR MI OPC RC K. unfold P16_RET_MSG, P_ACCT in *.
  (* j +0x104c ; snez s11,s2 *)
  zstep. zstep.
  rewrite (snez_rc rcz RC).
  (* j +0x3964 ; li s5,1 ; add s4,sp,712 ; ld s3,264(sp) ; j +0x3acc *)
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

Lemma acct2_bv : forall d op,
  Z_to_bv 64 (Z.lxor (Z.land (Z.lxor d op * 1099511628211) 18446744073709551615) 2 * 1099511628211) = Z_to_bv 64 (acct_digest d op 2).
Proof.
  intros d op. unfold acct_digest, P_FNV_PRIME. rewrite Z_to_bv_mod64'.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. change (2^64) with 18446744073709551616. reflexivity.
Qed.

(** target_run+0x2470 (the want_* arms' shared rc = 2 head): the digest folded with op and 2, last_rc := 2, both stored in V;
    s8 := statics ; s5 := 1 ; s4 := SPF+712 ; then the n_skip counter block (target_run+0x3b08) *)
Lemma os16_skip : forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (op : Z) (k : pconst) (af rp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m -> vmc_wf v ->
  VAT psegs m (SP + 520) v -> rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 op)] -> PCONSTS m SP k af rp ->
  (forall (m' : word -> option byte),
     VAT psegs m' (SP + 520) (set_digest_rc v (acct_digest (mv_digest v) op 2) 2) ->
     munch (skip_fp SP) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (acct_digest (mv_digest v) op 2)) (Z_to_bv 64 2) (Z_to_bv 64 P_FNV_PRIME)
                      x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 (SP + 712)) (Z_to_bv 64 1) x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P16_CNT_SKIP) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P16_SKIP) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_P_A16_proof ()) [] "#-PTp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000S10p-0pB1000g0017S11g001UQ!s-$2_Q11!s1%41S12g004TS13g0052S14Q!s%1g005WS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g006<S1=Q12Q13Q17!s\%>O1!t]%S1?g006^Q!t=$7JS1@!t4$!t+&AO1S1BQ1<O2!sh'!t0$CO1S1DQ1<!s%zg007oS1Eg008KS1FQ!u|4!s%7@!s+'!s/+!u=&GO1S1HO1!s$AfVO2Q!tB%iS1IfWQ!tG3!t%+4Q!v9%JO1S1K!so22g009F!sc'!tQ&L!s6$!w`$MO2S1N!sM%cS1O!tB%:>S1PfV!s=$:\S1QfVQ1NO2!s7$;8S1Rg00<<S1SfS!s:$=DfYO1g00>QS1TQ1SfUQ1If[!u+1@!wx$!s$'S1UO2fZO4g00?YS1VQ1SfVQ1If\!s]48!s[,WO1S1X!tD$@_S1Yg00A?S1Zg00BDS1[g00CIS1\Q1;fZO2!td$CoS1]Q1ZO1O3!t>$DOfWf]fZfYfXO5Q1?Q!u+%0Q1If_Q1U!t-$E`S1^f^g00G7S1_g00HLS1`f^O1f]Q1LO3!s'$!sx$IZS1ag00J^S1bf`O1fZf1O3g00L5S1cQ1Sf[f2O3Q1RQ1Sf3!t/$M9S1dQ1Sfdg00N:S1eg00O<S1ffZQ!u9%cO2S1gfYfXfWfVfUfTfS!sA%Q1_Q1`fbO1fa!tV%2!s?'LO2S1h!s4%g00P>O2fOfNfMfLfKfJfI!sO'Ifc!w24!s/+!yl$iO1S1jO1S1kO1S1l!wM'mO1S1nO2!tC,F!yv%2S1ofFfE!tL+QSO2fCfBfAf@f?f>f=OOf\!sE+RbO2f[g00T>S1pQ1<O1S1qf4g00T`S1rQ1SO1O7O3!#3'$!s+5i202m'pB1120g00UiQ1bf_O1fYO2Q1a!s4+fY!wU$W2Q1SfZO2Q!w\%ZfZ!s>$X;f`f6!w]$YIQ1`f`O1O1Q1OQ!zX%\Q1Ifb!vL-KO1S1sO1S1tO1S1uO2Q1YQ1ZQ1[!uS+ZRS1vf_O1O2O1!sE2f^!s;6!wT4!s%2!~]5GO1S1wO1S1x!wb'yO1!s$82O1S1z!tt5[f!sA%{!sA5]9!sA%|!tv@!yO/:!tR%}!s,%~!tK020!smI}O1S2!u2522!seH21O1S23!tO$24!sh15!uY5^LS26g00_bS27!wr$!wt7g00a1S28Q!sJAbDS29!sJBcYS2:!y':g00diS2;!sE=f=S2<!sE=gNS2=!tO&!v=$!#9p'2>O2!sZ:l!v;%?!sA5i=S2@!{#;]!su9jM!s>9k!sV:m0!s>9nEO!|/C!yN2@!#4o0!s;+6O1S2A!u|%B!ym0!s$32S2CO1S2DQ!#9#+!s$&S2E!s3,!s$>4!#37:!tf+7!t?,S2FO1S2GO!{A8!uF;@!uv4!s%R23O1S2!#?lC!s$?S2IO2S2JO1S2K!vL,S2LO4Q!#:t%Q1eQ!#:j$!#:`1fRfQfP!#:20fHfGfFfEfD!#8|:!#5s6!s2+!s8/x!tu/MO1S2N!s4'O!sA+2S2Pf[Q1qf]Q!#9],f!x-'^Q1IfdQ!#8#5Q1vfa!{y9`!s;/!#6i'!#6W'!#6E&!#5_'!#5%'!#4H3Q26Q27!t6$!t87Q!#49$!sE=9!sEA:!u8:Q2;!s@<<!s@<=!t;&Q!#3k1!#3Y3Q2@!vY;_O2S2QO1Q!|vR_Q1IfeQ!|R$2LO4g00oWS2RQ1SfgQ1ff]!t/&fO2S2Sf\f[!#D#$!zMSOOf_Q2Pf^Q1qf`!yJ'g010dS2TQ1C!}j44!zm1!#4V:!sS>!|m$UO1S2V!z~%W!s,%X!{H/Y!s3,!s9'Z!s95[g011GS2\Q1CQ2[O2O3S2]g012:S2^g012fS2_g013RS2`Q2TQ1B!uH$!tR$aQ2\!s7&!t'$!sd$b!sL'L!sD-Y!sD%!sA$3Q1wO1S2c!s@$XO1S2dQ2\Q2cQ2d!sj%eO5S2f!t7$6O1S2gQ1eg0142S2hQ1<Q!s+@g014_!#Db$2ig015LS2jQ1<f@O2Q2iO4Q!s5%PO2S2k!s8/XO2S2l!sr'i!s<&H!s]&S2mO4S2n!s=&\O2S2o!tM1!sY'L!sY+p!s8&TO2S2q!sN3D!sN+rO4S2s!tX+]O2S2t!uX7!sa'N!sa+u!s8&VO2S2v!sN3F!sN+wO4S2x!s=&ZO2S2y!t%9J!sY+z!s8&RO2S2{!sN3B!sN+|O4S2}O4S2~O4Q1q!wg=!sb'O!sb'30!s8&WO2S31!sN3G!sN+2O4S33!s=&[O2S34!t%9K!sY+5!s8&SO2S36!sN3C!sN+7O4S38O4S39!sB%Q2!sY$:!u8?M!se+;!s[&!#8V%`feO1O2S3<O2!s[3E!s[+=!xZ+YO2S3>!t39I!sV+?!s8&QO2S3@!sN3A!sN+AO4O4O4S3BO4S3Cf_!#;m3@Q!#;7/3D!#4k1O7S3Eg015nS3FQ1=Q1DO1S3G!t9$DQ2]O2S3HO2g016HS3IQ3Gg016bS3JQ1SQ2PO2Q3HO3dQ3Fg017dS3Kg018DS3LO2S3MQ3IQ!s9%dS3NQ2]O1Q3L!sW%Q1=g019dS3Og01:DS3PQ1!tu$QO1S3RQ2jQ3Qg01;0S3SQ!sD$Q2fQ2gO4O2S3TO2!t,$Rg01;PS3U!t,&TO3dg01<AS3VQ1S!ub'f`g01=RS3WQ1;Q2Sg01>7S3XQ2c!s7$eO3S3YO3S3Zg01>bS3[Q!s%7g01?AS3\!#6X'3]!s1,^g01?`S3_Q1>O1S3`g01@@Q1;g01@i!s-%AGf0O1O4i212bspB0121S3aQ3!#\\$1BGS3bQ!v3$COS3cQ1?O2S3dQ3SQ!s4$g01D8S3eg01DaS3fQ1B!y8$bf0!}D=!s+$3AQ3@!#5]$3>Q3?O4S3gQ!#4+'!{E'fUO2S3hQ3=O4S3!#63+^O2S3jQ39O4S3k!~[C!#6n$S3lQ2lQ2mO4S3mQ2oQ2sO4S3n!|X/fgO2O2S3oQ2~!{;$5f`Q!wo&P!#>x&gO2S3pO3f_Q1qO5faO4O2i221x!vb$2Q3bQ10Q3EO2S3qg01EQS3rQ1Sf`Q1IffQ1!uM$s!#?_1g01FbS3t!~%%!#KO51GnS3u!sE=I>S3v!sE=JHS3w!sE=KVS3x!sE=LgS3y!sE=N2S3z!sE1g01OAS3{!sJ+PFS3|!si2!sE-QUS3}!t0=RbS3~!sE=T2S40!sE=U@S41!sE=VMS42!sE=WYS43!sE=XiS44!uO=Z7S45!sE=[IS46!t'=\XS47!sE=]eS48!t'=_3S49!sE=`AS4:!t'=aSS4;!sE=bdS4<!sE53<O1S4=!sV5d7S4>!su=eBS4?!sE=fOS4@!sE1g01g[S4AQ!#5y9!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%1^!#R-2!s$~!s$$S4B!sKE!s$iS4C!sKE!s$YS4D!sIEE!s95FO1!s$~!s$~!s$~!s$~!s$ES4Gg01h`S4Hg01ikS4Ife!sA$2!#?D4k4S4J!#?c<l@S4K!sE24AQ4Bg01mMS4L!sB%!#ix4!s$WQ4DQ3<Q3Zf:!#OY$!sz$Q2j!tD$=!$#:$1n\S4MQ3Z!#Hv$2dO2S4NQ1IQ3sg01okS4OQ4DO1S4PO2g020KS4QQ1<!sY$\Q1;Q1Ig020iS4R!#OD$O2S4S!#\S$!#z@&4N!sb$1SS4TQ2SQ2cQ2eO3g022^S4U!tG&O6g0240S4V!s7$Q1U!u9$FQ11!tg&WO5O5O:g0258S4XQ3qO1O;Q!#bP&3Cf_Q!#Sp3Q!#aXA@!#aXHW!y%/!#a-44!#a-44[Q!#a%$4!#a%$4\Q2^Q2_Q!#`r/iO1S4]!#`T+4!#`r&4^!#`r54!#`r,2cQ1X!#`b%1X!sZ%_O5S4`Q2gQ1e!#P'6nQ!#_4+p!#On/!w#$aO2Q2rO4O4Q2tQ!#\V&3BO4!#X15!v`-2NO1S4bO1S4cO1S4d!u}+2S4e!#XI44fQ3FQ!#X<'4\O2S4g!#VT%GQ!#X2$3DO2Q4gO3dQ!#Wu&Q3NQ4\!#Wp-!#WS&Q!#WN'!uu$O4O2S4h!#WN&Q3U!s^%4h!s^$!#WD0!#RN&SQ!#W:'4_O3O3S4iQ3^Q3aQ4a!{Z$bQ!#Uc,Q3eQ!#UY'4^!#UY'!#TN-3nQ3!#cE1u!#]_2f!vE%jO2Q2wO4Q2yQ2}O4O4S4k!#T?/3DQ!#T43!#T//4fO2S4lQ!#T&0XO2S4m!#J}+4aO1S4n!#3l+Q3\Q4aQ4if9!#305!$,A$4MQ4iQ4mQ1IQ4mQ4OQ3\O1O2Q!~l%4i!~l+Q4S!zM%!~\+mO2Q!~W+4_O3Q!~R$!sK$6Q!~M$1XQ1XQ3\!~M&!sA$!~J$Q4XQ4lO1O;g026AS4oQ1<g026_Q3<Q4aO2S4p!w0$IQ1<f0!#6j&27fS4q!v}&feO2O2S4rO3i231b!vS$3Q4o!t:$`feO1Q11!si%!u''qf0Q!#5%$!|-%eO2S4sO2!v+%!sp$41z!sp$4!sp%fd!sk5!tO'0!s]+!sX&3F!sM3eO1fd!tv%tO2!tJ&!uW%ug028DS4vfdg029WS4wfdf=!t[$6!sP&3<O2S4xQ4v!uH'4w!s}'4!sP&!tj24xQ4u!tg%tO3S4yeQ4ye!sL&4p!s<$eg02:^S4zg02;FS4{!w=&3S4|g02<2!wM'!t,+4|Q4tQ1<eO3!#7@%h!#^N6!#^;5Q4sO2Q3=O4O4Q!#^+&4}Q1qQ4kO4f`Q4e!{c$fa!#8'A!#z@74!s87@Q1j!#7X+~!#7k350!s951!#7~%5!#7O$52g02=;Q4{!#7W%!#qi-!sf$!#qK&!sA1!t<$!sA,!#8S'4]O2O3O4S53!#7o/!v$%!#3^C4r!#3O3!vZ$!#7e2@Q!#7M/54!vy2O7!#7J/52O2S55!#7J14eO2Q55!#7J252!#7J@!uP$O4O2S56!#7J-!s^$56O3dg02=gS57!zo$<!#56%!#:r8!s+/|Q2{!#e<$2yQ2zO4S58Q3j!vB,3:!v:$!#e/'_O2S59Q3nO4S5:!#e/A!#f@%S5;!#fC'5<Q2tQ3!s<$=!#<?/hO2S5>O2S5?!sn0!#qB'0O2S5@Q32O4S5AQ34Q38!wt&aQ5!wy$qfb!$%X,2i251tpB0125Q4zQ4{Q4jQ4sO3Q4rf0O5Q!#5t&?1S5Bg02@9S5Cg02@^S5DQ2c!#>u&L!#>u&L!{$%EO2S5FO2Q!#6G-h!#4[%3S5G!t$%!yZ'PO2S5H!sS+Q5Bf0Q!sf%!s[+!sX1IQ1P!sH$O2Q5G!#5T&h!$?j+I!#4u%5HO2S5I!sR&S5JQ4U!sb+!#3i&5J!t7$!#4Y&5BQ5H!tN,eQ!uj$AFS5KO6Q4zg02BLS5LQ5C!#=x+5EO3S5MO3S5Ng02C8S5OQ5CQ2c!sA$!t:,NQ1h!#4}/i!x7&!yE/5=Q!xU:!#82/gO1ffO2S5!v`$QO2!xl$!xi'S5RO4S5S!xo9!#5A<!#5J,!$;|$S5T!#4d4U!#4d&U!xb%Vg02DBS5WQ5L!#4121FQ!si$!#4L+1P!sA'M!s<$5EO4S5X!#E@;!},2!v%&!{z$Y!}8'!}-+ZQ1qQ5SO4S5[fa!#E?6@Q4cO1S5\!#4`-]!|14!#4`0VO2S5^!#4`154O2Q5^!#4`3V!#4`AX!#4`'_!#4`/VO1Q5_O3dQ!#4[R37Q36!#rq%4Q35O4S5`Q59Q5A!#4M'`O2S5aQ5=!#~0D!#5N$S5b!#5Q+c!wJ$xO4S5d!#4J/i!|k%!tp13l!zp6hO1fgO2S5!zu$gO2Q2mO4!#sS'5hO4S5iO4fbQ5]faQ1qfc!#4a-!#4\%!|T$f0O5!|R+!xX$!x14Q!$1ED!#Nq1!#Nk62!#Y<,S5j!{r5k!s95l!|,'l!|,%m!#Nk6wO1S5n!|3-k!#Nk%5o!#Nk5!tH$!#Nk+2G!$0O&G!sZ%pO5S5q!|Q0!{q%!|W0<!#A_52JO2S5r!#Ab&5?Q5R!#9/%!#=}4!|C1s!|C4S5t!|F1mO2S5u!|F3]O2Q5u!|F4m!|FBq!|F+v!|F0mO1Q5v!#NL4b!#L[%5>!#7R,pO3O3S5w!#NL%2JQ!#NL@5o!#}#7!|m%!vj&0Q5YQ32!v_%!|q%S5xQ1qQ5iO4O5!tX,]!#N5$a!#N5$c!#N535tO2S5y!#N5%bQ1Ifh!xS$S5zQ2LQ3\Q2JQ5wf2!#Mu42K!#Mu&5wQ5zQ1IQ5z!#Mu35w!#;n3>O2!y_%!#<1&5z!#M}$5>Q2c!vQ$Q4U!tW&!#M}$h!zA$G!#M}+!sA$!#M}'5yO1O;!#?&'DnS5{Q5Q!z'&|Q!#M{5F5S5}Q5fQ2IO2S5~O2S60!#>@/1Q5P!#M,25}f0!sX$O2S61Q!sX+!#M+05}Q5P!sM+2!#M%'5QO2S63Q4vQ5Pg02FRS64!#<K'!#Ld%gO1f6O2Q4wfff?O2O4!#Lo35}Q63!t-&Q62!#?5+!sE/!#]k%JO2S65!sP45|!s5%g02GZS66!v3%HDS67!vW&4S68g02I0S69!vj'!tV+68Q62!#?A/!#;x&!zF%!zy0c!#<>/5r!#<3%S6:Q5eQ5h!~]$bQ5s!#7'1!#M8W!s>5kO1S6;!#6,'6<!#6@36=!s95>!#6S%6>O2O3S6?g02J7Q67!#L}5!sf$!#M@8!t<$!sA,!#7$-1!#7$%O4S6@!#6I0!vb-!vC%!#;3760!#:r1!vg&!#?k5!#?n$bO1S6AO1S6!#nf+2S6C!#;C3!#6S/6?O2S6DO2S6E!#6V0sO2Q6D!#6V26?!#6V&S6F!#6Y8!uf$O4O2S6G!#6Y-!sa$6G!sa$H!#?|S2rQ2q!#MY%oQ2p!#5t$!vS+5Y!vK$!#@/'aO2S6IQ5dO4S6J!#MVB!#@}$S6K!#A$'6L!#790r!#79%S6M!#@@/j!~e%N!sy05;Q5@Q3?!#c5$3i!x'&cQ6CfbQ1qfd!#?q5!}]$Q67Q5g!}X$Q60!#MR/JcQ6!#L<$S6OQ!#5K2Q4qQ2=Q5}!#AV%iO1fhO2!#5W$6P!|v-!s%~!s%~!$\a%6QO1S6R!~03!s$~!s$2S6SO2S6T!$j1$6UO2S6V!#9P12=Q5~Q!sO%W!#`O71L!#7Z$V!#_^:6W!sJ&S6X!#9X'60O2S6Yg02KkQ5~O1!#^y46Y!t&+X!#902!sE$g02M=Q1;!#R#%!sO26O!s5&!#Tt$60Q5MO3S6Zg02M!z>$!#Q=26ZQ6X!#8z/k!#52&!}+-6MQ!|15!#IK-6PO2S6[O2!|DH!#Q%B!#927!s2$2BO1S6\!xD5]!s95^!#8s&^!#8s$_Q5W!#_38!sd$!#8q9\!sA&5EO4S6!#oi0!vAJ6V!v69!#Gy4!#8I0a!#3s3!#8I0_O2S6b!#Gv16CO2Q6b!#8F3_!#Gv@6!#oD'6c!#8C/_O1Q6c!#Q>W=Q3h!#8@%tQ3;O4Q6I!#6`,Y!v2$!#8@'bO2S6d!vl'LQ59Q33!#7Y$e!#QZB!#9O$S6f!#9R&S6g!#9U0r!#9U%S6h!#8N/kO2S6iO2S6j!x'1bQ5@Q2z!#gX$2x!w{&dQ6afcQ1qfe!#8Q5!}+&[!}+$Q6V!#8N+Q5{Q6V!#Cw%kQ!#8L3!#8F$!#8O-jO1fi!#8O%Q6SO2!#4`%l!#F9'm!#4e16U!#4Z+61Q!sF+!#F}36U!sj+n!#4K+VO2S6oQ4vQ6UQ64Q6TQ1Lg02NmQ6PQ6Sg02P9Q1LQ1MO2S6pQ1QQ1P!td$Q1E!s1$MO2!s<'NO2!$w9-S6q!sK'!u<$rg02PaS6sg02Q=!s|%f1!u#$000i262Ha!u3$6S6tQ6rQ6s!sf'!t$/!sF$uQ1]g02QaS6vO1Q3_Q6vO1g02RMS6wQ11!s3%kS6x!s3'SIS6yg02SmS6z!s;'TXS6{g02U7S6|Q6|g02UWS6}g02V7S6~Q!sQ&Q6{Q!sG$Q!sB%[S70Q11g02WFS71Q11!#cP$72g02WiS73Q!s<%6SO2S74O4g02XPS75O7Q!s}9Q!sx$Q74g02Y0S76g02YW!s9$!t-%LO2S77Q1;O3S78O4Q75O7O7g02Z:!sw,}O2S79g02Z\f0!#P4$3KQ2`O2S7:!~z%g02[Nf0f2O2Q2`!#j?$\:!u:%f1O3O4S7;i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9Q1O!ws&!zv%QQ6S!%+\%f0i2:7__arith!sT$:i2;6__sat0!s6$;i2<!s6%1!s6$<O3Q4wQ1LQ6pQ6qQ6tQ!x`$Q!x[/Q!xV&Q!xQ&Q6y!vu8!w4A2Q73Q77!vl&!sSB7Q76Q!wA-Q79Q7;!v@%!v4%!v',6r!{}$L!u{+!up%!uf%!u\&!#PY:o!#PY'n!#PY6oQ!#PN&!sE-6k!s5&!#Ej'!#4&$4S7<Q69!#48&!t<+7<Q6n!#>C/!$d6&!#6y-6hQ!#5{4!#>C/lO2S7=O2!#66GQ6?Q!#Mq1!t<J6m!t19!#Mq5@Q6AO1S7>!#<F,7?!#7h3Q!#MS16a!#MS'6FQ!#L\VwQ2v!#eZ%jQ2uO4Q!#:z'5bQ5Y!u6$!#;B'cO2S7!$`f&!#:Y$3!#:M$7A!#LjB!#<Q0S7B!#<T0r!#<T%S7C!#;?/!wr$DO2S7E!sy06KQ5@Q35!#jf%3!v|&eQ7?fdQ1qff!#Lj>7=!#Lj%m!#;B-BQ6iQ!#s//!#A&,!s%+2!wp$!$?O/S7!#cb&7!#cb$7HO2S7IO2S7!#`:$IQ1=Q1?O1S7KQ3KQ7Kg02\YS7LQ1Sfff0Q3]!w,&?g02]YS7Mfff0g02^]S7NQ3]Q4RQ1Cg02_ZQ1hO1O2O2S7O!%5U$p!t'&Pn010!s#$2010!#q:$?Q7Mffg02`BS7QQ1IQ1Ifl!$\C$7RQ4OQ4CO1S7SO2O1g02aA!t-$S7TO3S7!sL$!#KA'S7W!#u01fkQ7!~X%!sA%3`Q7TQ3`Q3IQ!ub'Q!u]&!s[,l!vH%2S7X!up-!tw$Q7Xf0!uL$!uD47VO3i2=1l!t[$=!t=$KQ2`Q3K!t=/f0!su1Q!u@%Y!sy;!uQ%g02bAS7ZQ3`!sb&eQ!vM+k!vM&[Q7SO2S7\O1S7]O2!sM%!v&/GO2S7^O2S7_O2Q7T!s%$Z!xs$`Q1?!#?N%7`!s`$O1!s,+]Q7_!#A8%7`!sL%!sB&O2g02b^S7a!sC$_Q7]g02c:S7bQ7\Q7^Q4QQ11!s2&7^Q7aQ11!u+&IQ1U!u&&cO2Q7\g02dES7d!uI$Q7S!#<&$e!s[&!sg%!#dM$!u<%fO4O6O3O4O8Q3F!xM%O2O8!{:$!vE']!w%&g!s6&_!s6$O3g02dhS7h!sP$UQ1?!wm&!we$f0O2!wo,g!w3,m!w3&i!u/$O1S7j!sv%2O3i2>1o!ww$>Q3F!yr$VO2Q7Yf0O6i2?1HpB212?!z1&!tZ$3]O4g02eD!s8&[!$[r1Q3tf!#nj$!$\42Q3u!s@<v!s@<w!s@<x!s@<y!s@<z!s@2!$G7&Q3|!s@<}!st<~!s@;40!s@<1!s@<2!s@<3!s@<4!u+;45!s@<6!s@'S7k!sw47!t9<8!sw<9!s@<:!st<;!s@<<!s@;!#M7$!sZ8>!s@<?!s@<@!s@24AQ4GQ4HQ4I!s@$!$Mk4Q4J!u`<K!st6BQ4L!s=%!$M\hS7lQ4CQ7kQ3]Q7_f?!#ra47kO2S7m!#T|$!sA&g02fVS7nQ!se$O2Q7mO3eQ3Fg02g\S7oQ3]!sW%!s1$g02h;S7pQ7kO1O3!#4{$<!#6R%7bQ7^Q7\!#5|&!#5y$\Q7f!#5J&!#66$e!#5?'<O6Q7Og02i?!#<X$6!x='!#t,&6iO2!#;=%S7qQ4U!#;L&6!#;=5eQ7q!#;'1!s9$!#=R%!#=J:gO2S7r!#GT%!sy5J!sy5J!sy<!sn&W!u2%!#yP+7HO3S7sO3S7tQ4TQ6iQ2c!s<$!u@'g02jK!tA&t!x3$OO5S7uQ!ti/!s5$Q7K!#Hg+m!#C,%!#DF-7CQ!#CK4!#Hg-!#V\4kO1fj!#V\3!#K1%O2!#D-3S7v!#D16!$&5<!s22@!#``3!sG5!s;'!#D1-S7w!s3/!%<u,!s$9S7y!#a+%7y!#D_$zg02kZS7{g02lF!$&+5!s{$!$@}51FQ!tK$2O3Q7HO4S7|!#Ks%!v&$!zw&!#FG,!#K'0}!vI$Q7U!$%G,7~!#`O/7zO2S80!#`O17?O2Q80!#`O27z!#`O@!tl$O4O2S81!#`O-!s^$81!#U0$m2S82!$%L-f!zz&7DQ7sO3!zF%!#?8&!$%>3!#KM;!s+$32Q31!#KS$59Q30O4Q!#LB+KQ5Y!yl$!#Lb'dO2S83!{%'BQ6IQ5<!sF$!#`{A!#Mn>r!#Mn/!wk%fm!{9$!|-0f!|-BlO1fk!|->!#tn&!#Nd$O4!vg,?!$'[$e!$'[$0!$'[37~O2S84f0Q4XQ84!$PP%nDS85!#IA$7R!#:=23tfk!#:W83u!s@<v!s@<w!s@<x!s@<y!s@<z!s@2!#A|-!s@;}!st<~!s@;40!s@<1!s@<2!s@<3!s@<4!u+;45!s@<6!st<7!s@<8!st<9!s@<:!st<;!s@<<!s@;!#8T$!sZ8>!s@<?!s@<@!s@2!#Ay-k!#5k$!uF4J!u`<K!st6BQ4L!s=%!#Ayi86f@O5!#c4+7R!#iA%IQ7RQ4Og02oPS87Q86!u7'!%i%%30YS88Q1SfgQ7j!u-$hO1S89fCg031kS8:g032GS8;!sK&i!vO33tfl!vi93u!s@<v!s@<w!s@<x!s@<y!s@<z!s@2!~3/!s@;}!st<~!s@;40!s@<1!s@<2!s@<3!s@<4!u+;45!s@<6!s@'S8<!sw47!t9<8!sw<9!s@<:!st<;!s@<<!s@;!#:\$!sZ8>!s@<?!s@<@!s@2!~6/l!~6<!u`;K!st6!~6$!s=$!~6k=Q4CQ8<Q7pQ89O1fA!#M348<O2S8>!#M3/Q7nQ!sb$O2Q8>!#M-$Q7o!sm$!$88$:O7!%p}$!#YO%jg033VS8?!t6$S8@O3!~}$4[S8AQ1SfhQ1Ifn!#Ym$8B!v{33tfm!w=93u!s@<v!s@<w!s@<x!s@<y!s@<z!s@2!~b/!s@;}!st<~!s@;40!s@<1!s@<2!s@<3!s@<4!u+;45!s@<6!s@'S8C!sw47!t9<8!sw<9!s@<:!st<;!s@<<!s@;1`!sZ<>!s@<?!s@<@!s@2!~b/m!~b<!u`;K!st6!~b$!s=$!~bkD!~b$CQ89fB!~]6CO2S8E!~]5D!~]&E!~]1C!ti$8:O;!%aZ$Q7Mfh!#e/%8B!#d}%Q8@O3Q8Bg035gS8F!st%Q89!%}h$36nS8GQ1Ifo!~o&HQ4O!%4hT!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%24G!#[#6!s$~!s$~!s$~!s$~!s$~!s$XS8IO1S8JQ7SQ4Og038<S8KQ1>Q8@O2S8LO1S8Mf2Q7:O6!$8=&IQ8H!#7F$2g038\S8NQ1Ifp!#7%%OQ!sv%8Mf3!s^,I!s^$O!s^$Q8M!#O`%!#xN+qQ7cO2!#vT%q!sq$!#xZ$8PQ7d!s8$!#xP%g039jS8QQ3IQ11Q8P!se&GO2O3O1Q1pQ3O!s|$1O2S8RO1S8SQ1=Q!s1%Tg03:lS8U!t:&s!t:/VQ8Mfsg03<8S8WQ2jQ11!t$$!s1&!$/0/tO1S8!%rC%S8Y!$$j%1!tQ%!s-$8SO5S8Zf3f2g03=;S8[!u+'V!tJ%7GO2S8\O3Q1O!sA&1IQ!tV$O2S8]!sL%8YO2O3S8^Q1OQ6s!s+&6sO2S8_O2S8`O2f1Q8[Q8^Q8`!#mU%!so%2g!vu%8\!%`+$8a!ul&IQ7G!s9&bO2S8cg03=VS8d!vZ%!w^&0!sI$!$,k$S8e!ti$\f1O6!x%&8cQ8aQ7d!uB$Q2gO3O4O6Q8[Q6sQ8_Q8:!s2&6s!s2$:O4O4S8fO4!x8$>3S8gfs!s}$]Q8ZO4eO7g03?5S8h!u~%fs!s>$g03@;S8iQ1Sfn!x&&t!z1&j!x,&kQ8@ftQ8Z!sC%2!v{$lQ2Lf0f>Q4o!#q9$Q7og03AHS8m!zY+fu!sT&nQ4OQ3^O1S8o!zN+u!t6&p!t6&q!#W|'8qQ4Of0!#@Z$nO2O2i2@1n!vN$@g03AbS8r!sR'k!xD&s!{b%!{},j!$1504Q6Q!}Z/t!|A/S8ug03BIS8v!wl'EQ11f0!#dB%!s4$Q11g03BnQ1Ef!%3Y$1i2A1y!sJ$A!sP%S8wQ8s!tQ-!sj,8!{A$xO2S8y!s>0MO1S8z!~V$CLS8{!yA-!yJ,!t\0!s19!{O%1!$'D$g03D2!u'+DUQ1I!u'&4O2i2B1m!s]$B!vs%S8|!vh$yQ!tM_8|Q8jQ8j!$+n%8j!~a$Q8xg03E9S8}Q7o!s{,4OQ4O!ss:7o!sj&!xv'!v|'~Q4CQ8t!t0'tO2O<S90OBQ8MQ8z!s>'z!#GX%1!s=%O3eS91OBQ1NQ1N!sK&!yE$!~|&NQ1N!sK$2O<f3O4Q8uQ!yy&PQ!zX+!#7M$p!tE$S93O2S94Q!yH=8w!sY$P!t>'PO2S95Q8q!sm'xO2S96!w9dpQ8p!uo'p!w9'Q90OBS97O<f5O4Q94!uF$!#ay&1Ifv!}5%98O2S99!|F&98Q8JO2S9:!{}%9;O2Q1OQ!sG/!$?_11s!|d-9<!#b\'S9=g03E^S9>Q99Q9;!sk1!u<,9<O1S9?O2S9@!sb$g03FGS9A!s]$9Q3Fp-0Q99!wt$!s1%Q99O3eO3!wCA9:Q9@!v|c98Q98!v|&!vJ%BQ8JQ9?Q!{5N8~Q8IQ9<!sn'<!zu%C!zP+92O<O6f9O4Q!vU$FmS9DQ8LO1S9E!zE'MO2S9F!$J>01!$JA2g03GRQ11f1O2S9G!$JH&g03H0S9H!$JMSg03HTS9!|5$!s+$g03I7!tG$5O2S9J!$Ni%!$}'%9K!$Ny&FQ17O1S9LO2S9MO3S9NQ73Q!sp-Q!sc+1!%/z$9O!s6&!~6$3S9P!$KjG!ss&P!tX'g!sc%Q!t=$K!$L$Ci2C4__x1!wr$C!tM$!#:a,0!#:a$9RQ!u@%S!s>+!|M%T!~l&U!#9r'9U!#>?$9VQ9RO2O2pB112Cf0f{O1!$Or&D7__sat32!s7$Di2E!s7&3!s7$Ei2F4cstr!s4$Fi2G3HB!$Me$Gi2H4dHa!s4%Hi2I4dHl!s4%I!u1,8lQ8oO2Q8k!#<E+kQ4OQ3]O1S9WO2Q8lO2O2eQ!#Er$7TO2S9Xg03I!$DN$S9YO6!sw04OQ87Q2L!~I%Z!t+-8s!st'!#Vx-nQ7QQ8k!#Vp'lQ2LO4Q!#?U$oQ8qQ8@fu!#?@%uQ1uO2S9!$<K31vfr!#[77fq!s;/!&>rfrO1!#\I8!&>r$!sE=9!sEA:!u8:Q2;!s@<<!s@<=!t;&!&>rG!vY:p!s;$!&>oHS9\f1f@!#Cq-!|10v!x$&]Q4OQ4FO1S9^!#Cl$98!#Cb$9_!|+,_!#Cb+9]!|,%012@Q!#CX+q!#5A%`!#CX-93!#C4,9a!#8HA`!sY$6!#>G$!#<NbqQ96Q97!#?H%!#?-,92O<f4O4Q9a!#>l+!ub+P!ux&!~~%bO2S9c!#>lF95Q9_!sb'xO2S9d!#:ch9B!#>Y/eO<f6O4Q9c!#>Y2w!#52%fO2S9g!wG'f!#>Y%h!wJ&i!#>Y%!sG-!#>=/jQ9>Q9gQ9i!sJ1?O2S9k!xJ%9A!sH$g!#={&g!#={+gQ9g!#={FhQ9k!v>dfQ9f!#=3&!ul$l!#={%!#=:4:O4Q9jQ9EQ!#<zCQ!#<n+Q!#<iU!#;r9u!#:}$m!#<W,!#Bm-i!#Bm-n!sR%oQ73Q!#<<J!#;~$m!#;~C!#;v:!~k%pQ9nO2S9qQ!#;a&9VQ9p!#;V/|!#;V&!#;K$!#;@$!#;8$!#;1$!#;%$!#:y29[Q9^O2Q!#P@09WO2Q9[!#:q$9XQ!#:\09[!#:\%9!$vS$!sd,9`!s\'!#:Y-oQ7QQ8q!#:Y&9[Q9\!#:Y'pQ9_Q8@fv!#:Y%v!%`s$9r!#6d2t!#6y$!&U9'9sf2fI!#6G;w!sn&tQ!#S,&9f!#6?%u!#5_+u!#6?,t!#6?69_!#6?%v!#6?/b!#6?-w!|dBv!sY$d!#6?g9_Q9dQ9e!#6?95O4Q9w!#6?,!yV$x!s4&!#4$%!u_$S9y!#6?Ju!s_'x!u6f!~|$9l!#6<,O<f7O4Q9y!#692x!#69%zO2S9{!wA'z!#69%|!wD&}!#69%!sG-!#69/~Q9>Q9{Q9}!sJ1?O2S:0!#69+{Q9{!#69&{!#69+{Q9{!#69F|Q:0!v;dzQ9!#S}&9!yC$!#669;O4Q9~!#66~!#66A!%qY$:1Q9MO3S:2!#5jS:1!#5j\XO2S:3!#Jb$:4!#5j-:3!#5j/}!#5jYr!#3:$!#BH0!#5j$r!#5j:r!#5j&!#Tq$!sd,9v!s\'!#5j-pQ7QQ9_!#5j'rQ9sO4Q8G!#>Z$!#hm%:!#hm$9xQ8N!{`%!s?&;!#i-19z!#i-;y!#i--y!#gr,:5Q7d!s8$!#i-%Q!#i%':5!s`&!#i%&8SQ8TQ!#ha'{!sm/6Q8Mf{Q!#gl$Q!#gg':6!sP%7GO2S:7!#gg1!s\$O2S:8!sL%!#gg%:9Q!#gQ+!s3$!#gQ+:6!#gQ':7!#O}$::!sd&bO2S:;Q!#gA'8eQ:6Q:7!#g-,:;Q::Q7d!ta$!#g-,fO4O4Q8gf{!sY$8!#fb&Q8hQ!uR,O4g03JaS:<Q1YQ8RQ3SQ!~=,If|!#4Z$:=Q1FQ6;O1S:>O2S:?!t}$=!#?@/!%:&+S:@O2S:AO4!s|6!s\%8XO1S:BO2S:C!sr3!&_u$O1S:DO2S:EO4Q1]!#m\$:FO3O3S:Gfvfv!s^&!wu%HQ8@f|Q8Zf0fL!#<,3O!|x,}!uI&IQ:>!w=&I!sj&J!|#+:J!#<0'S:K!sK&:@O!$La$!sx/:IQ:BO2Q!sc'!sT,D!sT%g03KkS:L!#<u6:H!yE&M!#<u-!uM%!#hL1:N!#7P@:M!sa-xO2S:O!#=0g:HQ:O!skd=Q:=!#8P%:=!#b^/!#>093O4Q:N!#>0+!wb+P!v}&!#>,%:P!#>,I:J!s_'!#>,e:!sp$!uF&I!uF0!#@<%:P!#>52~!z6&QO2S:R!xo'Q!#>5$:!%+D$S:T!#>5$!sG/!#>5-:UQ9>Q:RQ:T!sJ1?O2S:V!#>5':RQ:R!#>5%:R!#>5'!s=$!#>5E:SQ:V!vCdQQ:Q!vC'Q!#>5=AO4Q:U!#>54p-0!t@$!#>8Ty!#>O[!#b=&:!%Rm$:W!#M,T!so2@!so%X!#>W+!u+~B!t;%Y!u+dD!so%Z!%5f,3L!u-8f3O6S:[!#A%Di2J4__p!#ds$J!xK&!#6I-9T!w=$S:\!#A3-!s?&@O2S:]!#6}39T!uk$S:^!sZ6DO2S:_O2O2f1!#Ax+!s+$Jf0Q:Lp+01DO2!#B+Q!tJ$:?Q:HO2S:`!}<'HQ9WO2S:aQ:A!tv1:C!sR&b!s4$aQ:E!sG$!#8c$!#BU0OQ!sx%:M!sm1!sb&M!sb2g03LlS:cQ:G!#9D%3eO:Q1aQ:GfvQ7MfvQ7QQ:H!#Bq%O3g03N1S:dQ1Sfwfw!sD$JO1S:eQ8@fLO6!'6z%wQ7MfwQ!s=$O3O3Q7Mfx!$=~%:Q!$=~/1!$q%$?f0O2S:fQ3I!s3$Q7Mfy!$|a'p+01@!#B?+!t^+!$l<$p+01B!$e+A!$c~+y!%1_%jQ1<fjO2S:g!s8/rO2S:!&-Q'iQ6d!%FS$:!sI,vO2S:j!t#4!sB$fO!&ls%:kQ5Y!sD,3j!s=&l!$f:,wO2S:m!tv:!sH$h!su+!&uI&pO2S:!&+J'iQ5a!sG&p!s}+tO2S:!$f{1iQ83!u]/lO!&o~-o!sA$O4S:r!$gaF!sh$i!ti&!s5&qO2S:s!vV-I!sz+t!sI&uO2S:u!st9e!u_+vQ5r!sD-t!s=&w!$h^2p+01AO2S:x!$hd1!t$2g!t$+y!se/!$h|4!y{$O1f~!$i#:S:z!vT/59!s~&{!u{+sO2S:|!tV37!&,-%:}!sM&kO2S:~!sG,34!sG%;0!$i}$O4S;1fyQ7}fxQ1qf1!$s/P4!$rf,@!sG<!'$@%;2!#`_,;3!s3,!s$9S;4!$rx%;4O2O3S;5Q7{Q2_!$rq5!st$!%T~8!tD$!sA$eO4S;6!$rq%!ul$!#qM%!&Dw4!u,%M!tW'7O1S;!'J_'O2S;9!vM$Q7Mf1!#3A/A!#Au$;:Q4PO2S;;O1g03O;S;<Q:zO1O3S;=!$sg,;>Q!$sg-;5O2S;?!$sg2}O2Q;?!$sg2;5!$sg@!ub$O4O2S;@!$sg-!s^$;@O3dQ!$sb01!$oy%:xQ3YO3S;AQ3^Q7NQ3^!$~+%:zO2O2Q;=!$suV;0Q:~!~#%:|Q:}O4Q!#4A':yQ5YQ:{!#4a,xO2S;!#6k&:tQ!~-+:v!sH&mO2Q!}d%!#3OC!#6x&:hQ:!s-$!#6S&:kQ5rQ!#6&-!~R,BO!$t52:n!~7EAO1!~>%!~:;;CO2Q:pO4Q:qQ!#5]$O4fz!$t>&}!$t>$y!$t>:;>O2S;Dg03P;Q1Sf1Q;:!#v,23t!#3i%!#vu63u!sC?v!sC?w!sC?x!sC?y!sC?z!sC5!$]S,!sC?}!s}?~!sC>40!sC?1!sC?2!sC?3!sC?4!uA>45!sC589!si47!t-?8!t-?9!sC?:!s}?;!sC?<!sC>!#;0'O2O1S;E!sc4>!t$??!sC?@!sC5!$]{,!sC'!$]~7!u~?K!s}9BQ4L!s@+!$^/i;FQ4DQ;EQ;AQ:z!$ii6;!#Gj$!$]k$3^!&'d$;A!#9a'2dO2S;GQ;;!&'d%;A!w?'!%6]&!#@A$!&^A-;G!&'d$:xQ!&^<%Q4U!sv,O6Q4V!s5'!&^8%!&^,%<Q4XQ;DO1O;Q!%%2$1Q;:Q;FfA!$w;-;:!#[i';:!#en%;F!wS'N!#JK$8Q1Sf2!#<%/B!#<%%HQ4P!yF%IQ1[Q;CO1S;JfCQ8:Q!$wD$2Q;H!y#3!#5H$A!yD9!#5H$!sC;v!sC?w!sC?x!sC?y!sC?z!sC5!#5H1!sC;}!s}?~!sC>!#5H$!sC;1!sC?2!sC?3!sC?4!uA>!#5H$!sC1!#5H:!t-;8!t-?9!sC?:!s}?;!sC?<!sC>!#>A'O!{$$K!sc4>!t$??!sC?@!sC5!#5H1A!#5H>!u~;K!s}9!#5H&!s@$!#5HjLQ4DQ;KQ7pQ;JO1!$lV6;KO2S;M!$lV3!sb$O2Q;M!$lV/;K!u0$!$x5/2Q;IQ8?!t1$O3O2Q!$x$$3!#3n%C!#3n%N!w$3!#3I$B!wE9!#3I$!sC;v!sC?w!sC?x!sC?y!sC?z!sC5!#3I1!sC;}!s}?~!sC>!#3I$!sC;1!sC?2!sC?3!sC?4!uA>!#3I$!sC1!#3I:!t-;8!t-?9!sC?:!s}?;!sC?<!sC>!#3I$!sC&S;O!sc4>!t$??!sC?@!sC5!#3I1B!#3I>!u~;K!s}9!#3I&!s@$!#3IjPQ4DQ;O!uK,!#NB7B!#NB$A!#NB:O1S;QfC!#4,5OO2S;R!#4,4P!#4,%R!#4,0OO!$y]43!#@e%;N!#@X%Q8?Q;QO1O3Q;NQ8F!st%Q;Q!#~6$G!#4G%D!#4G%SQ8JQ4PQ4O!$KW%8?!ueBC!ue%B!ue=!wc%!$k03;S!tq%2Q8N!tT&E!tT&T!tTTD!tT%C!tTCS;U!$l%3;T!tW$Q;UO!$%y1p+01F!sL$U!#YJ%VO2!#Dd+F!#f&$!s@%WQ7d!s;'Q4P!$&50;W!sY+!'\#$!$&83p+01H!sv/X!utNG!ut%F!utEY!t6%!$lo'2dO!$lo7!#\s$UO!#^R/ZO!$lv9;[!$+00;X!uH+!#JF$!$lt2;XQ;YO2S;]!sO+;Z!#_O$^!$+6,;!$la0;XQ9L!wG%;\!$1|$;_!vZ,IQ2d!s<&`O2S;aQ!$l_39L!$l_';b!tT$!$l_-;aQ;_!x5&H!ss&!$+Z1!tz&XQ;]Q;[!$+]'!uF$!sB&[!$@0'9!xI,I!{@&c!xL&d!xCEH!xC%G!#Zj<e!w]%f!t/%;[!t:+2GO2S;g!$m4$C!$'q&^!$@x1p+01J!sR&h!$@{'!s>'!t~%i!t~&j!#Mn+j!$A0+;hO!$'95;d!zy,;!'}2$;kO2S;l!$'I1;c!$+G$;k!}/&S;m!#|d@;l!sa,!sC-:BO1S;nO2S;o!s>/;kO1S;p!$$\d;dQ;o!skdcQ;c!#~+%;c!~G$Q;n!$cHQ4DQ:B!#~q&BO2O<S;qOBQ;kQ;!$hN&!uh$!}@&kQ;pO3e!$+i4;m!$+i+!xM+!#7?$i!#y#$;rO2S;s!$+lI;j!sb&!wN%t!vLdiQ;i!uG'i!vL+;qOBS;u!$+r%;s!$+r1p+01K!zz&vO2S;w!zS'v!$+u$;x!z$&yO2Q1OQ!sG/!$+u-;zQ9>Q;wQ;y!sJ1?O2S;{!$+u';wQ;w!$+u%;w!$+u'!s=$!$+uE;xQ;{!vIdvQ;v!vI'!ul$|!$+x;9O4Q;zQ9D!#9RJK!#45$J!#9R@S;}O!uX%PQ4OQ;}O1S;~O2!$E:~11Q!$iD$:Y!$hpM:Y!$EQ$<0!$hhI!w1$!$D|,9SQ:^!#4u':^!#9i$<1!$h61p+01P!$DuX;g!#74$;d!#6t+d!s9&gO!$gT,;<Q;!&#A%3QMS<2!s5%6!sq09Z!sq-;l!si'!#Dd-9Q7QQ;dO1Q;fO3Q;g!$gI-:Q;j!y=EI!y=%H!#:L;<!+4@$<4!#9U$!#:L'J!$WQ$<!$g331v!#;E$!#Jm6p!#@|$!s>,!$hFe!t<'!#L,728!sHD9!sHD:!uG=Q2;!sC?<!sC?=!tG,!$h[F!vtA!+3{$!$haI<6f1!#?F@K!xL&7Q!$h\&;v!#?9$<8!{C+<8!#?9+<7!#?97j!#?9+<4O2O1S<9O2S<:!#?9-;rQ<9!#?1&<;!#6x@<:!sY$t!s@/<9O1S<<!#>nejQ;tQ;uQ<9Q<!$yg&!t#$!#=,$!s=$!#=,34O4Q<;!#=,+!vA+!#=,$v!#=,$<=O2S<>!#=,I<8!sb&;nO2S<?!#9bh;|!#<}-<@!$i;%<>!#<}5L!#<}$<AO2S<B!xa'A!#<}$<C!wt&D!#<}$!sG/!#<}-<EQ9>Q<BQ<D!sJ1?O2S<F!#<}'<BQ<B!#<}%<B!#<}'!s=$!#<}E<CQ<F!vAc<AQ<A!xb'!ul$G!$i>?<E!#<}ML!#6f$K!#<}A<H!#<}-<HO1S<I!#<}~!#<}$o!#<}M!#<o%!$iYT9q!#<o'<1!$iD1p+01Q!#<dX<5!#4R$!#LZ08oO2Q<5!#<d1<3!#4[$2!s0%6!sl0!#s}$<!%l5&!sv'<:!sn'!#<i-:Q7QQ;jO1Q<4O3Q<5Q<6!#<i';Q<8!y%EJ!y%%I!#<i<J!#<i$K!#78$!#<i'K!$^P$<L!#8V5I!#8n$!$jS'<Mf2!#89@L!st&N!#PY'<A!#89%O!#89+O!#89,N!#896<8!#89,K!#89$!sk$Q!#89-<=Q<P!#89'R!~4BQ!sY$?!#89/PO1S<S!#89d<8Q<?Q<@Q<PQ<S!~U'S!#89+PQ<S!#8935O4Q<R!#89,OO2S<T!s4&!vZ%:B!x+%U!#89JO!s_&;n!uMfA!s%$G!#86,!$k5%<U!#835M!#83%VO2S<W!wk'V!#83%X!wn&Y!#83%!sG-!#83/ZQ9>Q<WQ<Y!sJ1?O2S<[!#83+WQ<W!#83&W!#83+WQ<W!#83FXQ<[!v>dVQ<V!x\'VO!$k8@<Z!#80MM!~,%L!#80B\!#80/!'/O$!#8,~1Q!$kt$!#8,O!$ktU:4!#8,-!$k_0p+01R!#8,YL!#7r%!#EN/!s9%L!#8,2J!#8,'J!#8,1L!#8,&!$B?$!sv,<Q!sn'!#8,-;Q7QQ<8O1Q<KO3Q<LQ<M!#k>$<A!#i[%;~!$kt&<TQ8N!|D%Q4PQ<I!$kt3<V!#hy$<IO!#hy5NQ!#hn0N!#gv,<]!#c_%N!#hn6<!#e^&N!#hn>P!sv/^!#hnMO!{9%N!#hnC<_!t6%!#gw2<^!tQ+2dO2S<`!#gw1<^Q<_O2S<a!sO+!#gw%<b!#gw,!s3$!#gw+<^!#gw'<`!#Tv%c!sg,`O2S<d!#gl+;b!t6$`!#gY,<dQ<c!vx&P!#gY<P!s_$a!#gY-!u$$!ud'O4Q!$m69p+01Q!#6[%e!$Z[$<f!u#$e!$ZP$<g!$lr7<e!#JL%h!s4'DO2S<iO4Q!$lP%<jp+01KfA!sG&!xE%k!x<EP!x<%O!#?V<l!#?V$m!u3%;[!#hT7!$mG+p+01R!uZ&n!$mJ'<n!ta&o!}g,o!$mJ+<p!sK&!$mJ7<n!uu&qQ!sf'!sW,!$mM%Q!$mH8<k!#?g,m!zU%rO2S<!%WB/<hQ<r!#?g't!#9hA!%VJ&<e!#NF%u!#?r/rO1S<v!#=KekQ<u!skdeQ<e!#:x&e!#eO/Q<rQ<!#bH&<v!#@r+rQ<v!#h47<t!#@r,!x7'PQ<qO2S<w!#@gJo!x$&!#@ggnQ<n!u9'n!uU0!#Bv&w!#@o5S!z^&xO2S<y!xs'x!#@o%z!xv&{O!#@o$!sG-!#@o/|Q9>Q<yQ<{!sJ1?O2S<}!#@o+yQ<y!#@o&y!#@o+yQ<y!#@oFzQ<}!vFdxQ<x!vF'x!$mrA<|!#@oMS!#3F$R!#8\>S<~O2S=0!#@r-=0!#@r2!$n}~!$n}3!$ng$!#A4P!$nQx!$n;$!tXQ!$m}+Q!$m`F!s+$!$mX3:\!#By/!$mB1:^!sD0!$m+BX!$m+X<fQ<kO2S=1!|N'kQ8oO2S=2Q<g!t`1<h!sR&3Q1EQ=2Q<i!#8G,!#Cw-l!#Cw'l!#Cw'OQ!t2%<s!t#1!st%<s!st3:cQ<jQ<kQ<r!$m9'!#<S%Q7MfAQ7QQ<kO1Q<mO3O3Q:d!$k\%LfB!sB$oO1S=4!|OEQ!|O%P!|O@=5fC!$n$&!t3$Q7MfBQ=4Q=5O!$n'%C!$2L%<xQ!$2L+!tJAR!tJ%Q!#CQ?3Q1?Q!$nd0D!$MF/T!#Dx+O1Q<~O!$nd/V!$_sA!$^X'!$_1$nO!$k%/~O2S=6!s8-p!$%|$S=7!$_:,!$n#%=8!sL/KO2S=9!t49z!t4&S=:!$nq/:!&zq$S=;!$_m+!w6$O2S=!u-@|!sx+=!s],EO!$jZ,:!'89%=>!t$/IO2S=?!sz3;B!sR&@!sP,AO2S=A!sv-!$o$$S=BO4S=CO4O4S=D!$o-G}!t{+E!t-,FO2S=F!t--u!sJ&GO4S=H!sO,JO2S=I!t$9y!t$+J!$o:/:s!s=&KO4S=L!$ci4UO2S=MO2S=N!u0?{!t-+O!sh/!{E9T!{E%S!{E<!wd/|!s~&P!wd/HO2S=Q!tY3:m!sR&R!sP,@O2S=S!t}3o!t}+T!wf%UO4O4p!#OE$9p!#Yb$!$oSG!$m'31@!$oS2!+{J$S=!%7u%!s$,S=W!s95X!$o:%=!%Bc$=Y!'f\64Q1wO1O1!$o++!sq$!sW$Z!$oe5!tJ$!+6K,F!,-~$=[!'&&%=!+7^$=\O5S=]!'0P/!zy;=EQ!zT/!xc%2!+i{'=^O4Q=IQ!yj$=NQ!w$/!y1%!%yi-!$pJ/=_!wG5O7S=`Q!$op-=YO2S=a!$op1;9O2Q=a!$op2=Y!$op@!uj$O4O2S=b!$op-!s^$=b!'fz4!$op&=M!&lP+=\O3O3S=c!'fz&CQ!'fz@=Z!+d{C=TQ=S!vp$Q=QQ=RO4Q!#5F'=OQ5YQ=P!{$%d!{Z,!}e$!x-+HQ!~s+=J!sK,BO2S=fQ!~W%g!sj%h!#4TA!#8@%S=iQ=7Q=8O4S=jQ!#7s'=:Q5rQ=;O4S=k!#3Q4VO2S=lO2S=!%#N0==!#39DU!#39$T!#39:S=nO2Q=>O4Q=?Q=CO4S=oO4O4O5p+01O!wu&;9Q3pO3!zE&qO5f2!$pM3=`O2S=p!'jB%!#[=&U!#|R$=q!#~&2!$%x$RO!#~&:QO!$%xt!%E8$!$%x>!sH=9!sHD:!uG=!$%x%!sC;<!sC?=!tG,!$%xJ!vt=!#@b$!$%xHQ4EQ2CQ=c!+J=62DO2!$jV$=!#]'&UQ=[O2S=rQ1IQ=qQ4OQ4EO1O!'oI&=!'Sn'!$jc&=MO2!#6B$!$jc&=r!$jc$=MQ2c!~x$!$jc%!t'%!$jc'UQ=[Q1uQ4E!#Ol%!sD$!'oO'=p!'oO+Q5BQ5C!';;35!#8T$!s4,!#7p$sO2S=tO!+/N0o!'8j'=u!s{'!+/C2!s[%o!+/C==t!u_$=u!u%$<Q1oO!+/C,5I!sG&S=v!+/8%!s6$!'DH&=v!t+$!+/80!tC+e!uY$!+/3$Q!+/-1=sO3O3S=wQ!+-~'!s9$!t$+wQ1o!'EJ-p+01W!#3k&!#529!#4y%^O4S=xQ=9Q=kO4Q=mQ=oO4S=y!#:R$OQ!#:3$NQ1qf2!'\cJ!%-x'!+<[%S=z!#>-4{!#>-&{!x#%|Q!+-f-1FQ2U!#=~/z!#=`+1!+-k-F!,Qo$2O3Q=sO4S=}!+-p5=dQ!#8g7!#80'!#7/%!#AV+~Q!#8s%O4O4S>0Q1qQ=yO4S>!#b~$!xg'!%jy0;7O1S>!%1E+2S>3!v^5!'\l1=|O2S>4!#=h1=_O2Q>4!#=h3|!#=hA}!#=h&>5!#=h/|O1Q>5!'\lV=BQ=A!#<z%?Q=@O4!vk-=Q5YQ=>!vD%6!#<U+NO2S>!#M&&!#;s-!w9+5!%6Q%>8!s\,CO2S>9Q!#L]$!%-:C!#>`-^O4S>:!#>c0r!#>c%!#=#2W!}]$>;!u\1E!#<|DV!#<|$U!#I7==G!#D-%gO4S><!#D'&PQ!xw%OQ1qf3!'In5!}{$!+0M+!}y%!z&'!y[7Q!'fxD!}A/!s;5!s%%m!}J->!'xn4>>!s95?!}p&>?!}p$>@!}p31K!}p/!si$!}p-!#Hm,>=!#Hm0n!#7x&!%tC$>AO4S>B!~-0!}@%!x#0xQ!#S]9!#7C'!x&$!s|%2S>!#Hz&!#C;&!#5N+O4S>D!~=9@Q!~5,S>EO2S>F!~8D>@O2S>G!~82>3O2Q>G!~83>@!~8A!v#$!~8%H!~8/!s^$>H!~8E>6Q!}H8=~Q!}&-S>I!w$3!|f/>8!|f->;Q!{I0F!{I@!#:x$=l!#:x+>AO3O3S>JQ>C!#?K%>J!#?K3lO2!x&&Q>CQ5OQ=lQ2c!sc$!#?C%!xJ&6!|L2!x9&!wo7!|L4!'67-!#RF4!#RX=!sD%!,Zu:!|E-K!s95L!|X'!+Hs$>Mg03RT!#;%5!sc$!|R'3Q2UO1S>N!z]0!s/,l!t53OQ2\Q>NQ>O!t5%PO2S>Q!|e&!{W;!su+!#=m4!s/%!,QX?S>RO2S>S!|1EMO2S>T!|13FO2Q>T!|14M!|1BQ!|1+U!|10MO1Q>UO3dg03S@!|06!{[A!#3]=W!zY&!#3Z-!#QP$>V!|-2!$,8$!|,:A!#Nh%>FQ3XQ>N!s2$PO3O3Q>Sg03TJQ>EQ>R!x6$!&If&>RO2O5O4!#F'0_!#PJ1Q!,hO$S>W!sK$!#g?&X!ut9!u,%!un/=EQ5@!#:w/!~Q-S!uJ8!#Gk&7!sg%n!tG$V!%#S-W!#uI$>X!#Lp2!%#S$V!#Mc8!%#S$!sC;v!sC?w!sC?x!sC?y!sC?z!sC5!%#S1!sC;}!s}?~!sC>!%#S$!sC;1!sC?2!sC?3!sC?4!uA>!%#S$!sC1!%#S:!t-;8!t-?9!sC?:!s}?;!sC?<!sC7f0!sP6>!sm??!sC?@!sC5!%#@1VO1O!%#@;!uk;K!s}9!%#@&!s@$!%#@hO4!~&%fBQ>Wg03US!#]13S>YO6!~>&2!#BM+UO!,`'3!~;%U!vJ9!~;%!sC;v!sC?w!sC?x!sC?y!sC?z!sC5!~;2!sC;}!s}?~!sC>!~;%!sC;1!sC?2!sC?3!sC?4!uA>!~;%!sC1!~;;!t-;8!t-?9!sC?:!s}?;!sC?<!sC8>W!sQ6>!sn??!sC?@!sC5!~<2U!~<?!ul;K!s}9!~<'!s@$!~<kfgf3f0!#=4'>Xg03Vk!u]$!uc13tg03WH!#=7+!#<|+!#<i+!#<V+!#<C+!#<0+!#;u+!#;b+!#;O+!#;<+!#;%+!#:n+!#:[+!#:H+!#:5+!#9z+Q1L!#9a+!#9N+!#9;+!#9$+!#8m+!#8Z+!#Au+!#UC&Q1LO3S>Z!#8T+!#8A+!#8-+!#7s+!#7`+!#7M+!#7=,OS>[!yd93uQ!sA<v!sA=w!sA=x!sA=y!sA=z!sA3!#5J,!sA=}!sw=~!sA<40!sA=1!sA=2!sA=3!sA=4!u3<45!sA=6!sw=7!sA=8!sw=9!sA=:!sw=;!sA=<!sA<1`!s\=>!sA=?!sA=@!sA-!#4-^!t#&!#6',!t#%!#6%7!vO=K!sA3!#5}&!s>&!ts64e!-8^%3Q>XQ>[!s721^!}_$Q>Z!#MM$4ef5f4fDO5i2K1VpB212KQ=nQ>YO6OBOBOBi2L3sf!$8l$LOBi2M4Heqm!s6$Mi2N2m!$Uj$Ni2O2WM!s2$Oi2P2MU!s2$Pi2Q3dSC!s3$Qi2R9diet_hull!s9$Ri2S3dHd!s3$Si2T3dH!s@%Ti2U3dHa!s3$Ui2V3OP!sm%Vi2W2!s2&Wi2X3PCP!s3$X!t4%!t#%!sx%!sq%!sj'Y2C!$:u$Yi2Z2MI!s2$Zi2[2HB!s2$[O!s-%Mi2\2m!&g<$\!s+$O!s+$P!t0A!s+$!vf%W!s+$X!sVFY!s+$Z!s+$!tN'L!s-=!s890!t:$012W!&zE$n211100001012!'nJ%i2]2R!uJ%]!s+$!uJ&!-%l%`Q!-%l$VQ2Q!-%dTf<f;f:f9OOfX!{$%g03XRO2fWQ1qfY!#SG-ei2^1K!t}$^!u'%!s+$V!s+$Ki2_2WF!s2$_!s+$Zi2`3OPR!s3$`i2a3SP!ui%ai2b3SP!$Gf$bi2c3x3!&0R$ci2d3x3!s@%di2e3x!$B@%ei2f3x28!s3$fi2g3x27!s3$gi2h3x26!s3$hi2i3x25!s3$ii2j3x2!#JL$ji2k3x2!#U]$ki2l3x2!#X6$li2m3x2!tP%mi2n3x2!tP%ni2o3x1!tP%oi2p3x1!tP%pi2q3x1!tP%qi2r3x1!tP%ri2s3x1!tP%si2t3x1!tP%ti2u3x1!tP%ui2v3x1!tP%vi2w3x1!tP%wi2x3x1!tP%xi2y2x!tO%yi2z2x!tN%zi2{2x!tM%{i2|2x!tL%|i2}2x!tK%}i2~2x!tJ%~i302x!tI$30i312!&rX$31i322fc!s2$2i331!x0$3!tr%Bi342rp!s8$4i352af!s2$5i361k!s1$6i372o!sI%7i381v!s1$8i392SP!s2$9i3:1Q!s1$:o").
Qed.

(* ===================================================================== *)
(** ** the arm's small frame lemmas (   )                                 *)
(* ===================================================================== *)

(** the arm's window at / above SPF: V and the op spill word *)
Definition W16 (F : actxP) (a : Z) : Prop := winVP F a \/ (ac_sp F + P_HN_OFF <= a < ac_sp F + P_PRIME_OFF).

Lemma winVP_W16 : forall F a, winVP F a -> W16 F a.
Proof. intros F a H. left. exact H. Qed.
Lemma W16_arm : forall F a, W16 F a -> winArmP F a.
Proof. intros F a [H|H]; unfold winVP, winArmP, P_V_OFF, P_HN_OFF, P_PRIME_OFF, P_SAVES_OFF, P_BAND_OFF, P_S_OFF in *; lia. Qed.

Section W16V.
Context {rc : runConstT}.
(** (P_setdictO.presP_W17V, r2: a munch inside the op word [SPF+264, SPF+272) keeps what a [presP F (W16 F)] protects) *)
Lemma presP_W16V : forall F st LA LBL m m' W,
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => ac_sp F + 264 <= fst iv /\ snd iv <= ac_sp F + 272) W -> presP F (W16 F) m m'.
Proof.
  intros F st LA LBL m m' W HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F + 264 <= x < ac_sp F + 272))) -> outside W x).
  { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. lia. }
  unfold pclient, W16, winVP, plib_w, GLOBALS_TOP, P_V_OFF, P_HN_OFF, P_PRIME_OFF, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT. lia.
  - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
    apply OUT. lia.
  - unfold ralloc_static in NU. apply OUT. lia.
Qed.

(** PA_hnO.rw_cells_presP_keepO, word for word *)
Lemma rw_cells_presP_keepO : forall F (Wn : Z -> Prop) m m' A cs,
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

(** the op word as one CB 8 cell again (P_infO_lib.hn_band_of_op's r2 form) *)
Lemma op_cell_CB8 : forall m A (w0 : word), rw_cells psegs m A [C8 w0] -> exists hn, rw_cells psegs m A [CB 8 hn].
Proof.
  intros m A w0 K.
  assert (X : rw_cells psegs m A ([] ++ [C8 w0] ++ [])) by (cbn [app]; exact K).
  pose proof (rw_cells_merge psegs m _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y.
  eexists. exact Y.
Qed.

(** the four pscratch bands ride across a [presP F (W16 F)]: none meets V or the op word; the op word is handed in at the end *)
Lemma pscratch_W16 : forall F m m' scr hl loc,
  pactx_ok F -> rw_cells psegs m (ac_sp F) [CB 80 scr] -> rw_cells psegs m (ac_sp F + P_S_OFF) [CB 240 hl] ->
  rw_cells psegs m (ac_sp F + P_LOCALS_OFF) [CB 56 loc] ->
  presP F (W16 F) m m' -> (exists hn, rw_cells psegs m' (ac_sp F + P_HN_OFF) [CB 8 hn]) -> pscratch F m'.
Proof.
  intros F m m' scr hl loc AOK S0 S1 S2 PR SH. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME in *.
  unfold pscratch. split; [| split; [exact SH| split]].
  - exists scr. eapply (rw_cells_presP_keepO F (W16 F) m m'); [exact S0| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W16, winVP, P_V_OFF, P_HN_OFF, P_PRIME_OFF in X. cbn in Ha. lia.
  - exists hl. eapply (rw_cells_presP_keepO F (W16 F) m m'); [exact S1| exact PR| unfold P_S_OFF; lia| cbn; unfold P_S_OFF; lia|].
    intros a Ha X. unfold W16, winVP, P_V_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF in X, Ha. cbn in Ha. lia.
  - exists loc. eapply (rw_cells_presP_keepO F (W16 F) m m'); [exact S2| exact PR| unfold P_LOCALS_OFF; lia| cbn; unfold P_LOCALS_OFF; lia|].
    intros a Ha X. unfold W16, winVP, P_V_OFF, P_HN_OFF, P_PRIME_OFF, P_LOCALS_OFF in X, Ha. cbn in Ha. lia.
Qed.

(** (   ) 11-15 D17b/DP/Sp/PA_minv.pconsts_transport in       's r2 form (Tr2/Sp/PA_minv, md5             ): the band A
    [SPF+80, +264) and the prime cell [SPF+272, +280) ride through a footprint that avoids them *)
Lemma pconsts_transport : forall F m m' W, PCONSTS_any F m -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (ac_sp F + P_BAND_OFF) 184 -> disjoint_from W (ac_sp F + P_PRIME_OFF) 8 -> PCONSTS_any F m'.
Proof.
  intros F m m' W (af & rp & PCA & PCB) MU WM DJA DJB. exists af, rp. unfold PCONSTS in *. split.
  - eapply rw_cells_transport; [exact PCA| exact MU| exact WM| rewrite const_cells_size; exact DJA].
  - eapply rw_cells_transport; [exact PCB| exact MU| exact WM| exact DJB].
Qed.
End W16V.

(** (   ) 11-15 D17b/DP/Sp/PA_fr_lib's monadic helpers, as       's r2 text (Tr2/Sp/PA_fr_lib, md5             ) *)
Section MDHelpers.
  Context {rc : runConstT}.
  #[local] Abbreviation DS0 := (dstate bptr DslZlib.zt DslZlib.zobj).
  Lemma implM_prefix' : forall {A} (c : Monad.M PState A) st Q ms,
    evt psegs (fun ms' => implM psegs c st Q ms') ms -> implM psegs c st Q ms.
  Proof. intros A c st Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

  Lemma implMD_modify_bind : forall {B} (f : DS0 -> DS0) (k : unit -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS0) st Q ms,
    implM psegs (k tt (f d)) st Q ms -> implM psegs (bindD (DslPrimD.modify f) k d) st Q ms.
  Proof.
    intros B f k d st Q ms H0. unfold DslPrimD.modify.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = st /\ ms' = ms).
    - apply implMD_modify. apply evt_done. auto.
    - intros [] d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
  Qed.

  Lemma implMD_pure_bind : forall {A B} (f : DS0 -> A * DS0) (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS0) st Q ms,
    implM psegs (k (fst (f d)) (snd (f d))) st Q ms -> implM psegs (bindD (pureD f) k d) st Q ms.
  Proof.
    intros A B f k d st Q ms H0.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = f d /\ s' = st /\ ms' = ms).
    - apply implMD_pure. destruct (f d). apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). destruct (f d) as [a0 d0]. inversion E; subst. exact H0.
  Qed.
End MDHelpers.

(* ===================================================================== *)
(** ** small pure lemmas (RULING    ; sources named)                     *)
(* ===================================================================== *)
(** (11-15 P_arm_lib.v:76) *)
Lemma implMD_bind_cps {rc : runConstT} : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) d st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** (11-15 P_infO_lib.v:111) *)
Lemma rw_cells_nil17 {rc : runConstT} : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
(** (11-15 P_infO_lib.v:101) *)
Lemma mod64_mod32_gdO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Ltac li17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO].

(** the note D-state of note_siteG_r2 (vnote_d_r2, its text = 11-15 PA_model.vnote_d): P_infO_lib.v:119, PA_model.v:172/183 *)
Lemma vnote_d_pcfeO : forall fold l (d : DS), d_pc (vnote_d_r2 fold l d) = d_pc d /\ d_fe (vnote_d_r2 fold l d) = d_fe d
  /\ d_out_bytes (vnote_d_r2 fold l d) = d_out_bytes d + zlength l /\ d_h (vnote_d_r2 fold l d) = d_h d.
Proof.
  intros fold l d. unfold vnote_d_r2. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.
Lemma vnote_d_mf : forall fold l (d : DS), zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d_r2. destruct d; cbn -[Z.ltb Z.add DslBytes.fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add DslBytes.fnv_fold zlength].
  - constructor; cbn -[Z.add DslBytes.fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add DslBytes.fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add DslBytes.fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.

(** (11-15 PA_model.v:183, over note_siteG_r2's vnote_d_r2, the same text as PA_model.vnote_d) *)
Lemma vnote_d_dinv : forall fold l (d : DS), zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d_r2 fold l d).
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

(** (11-15 D17b/DslSpec/ArmGrowP.v:38, :48; ArmGrowP is not built for r2) *)
Lemma hstore_dinv : forall (d : DS) i kind (o' : DslZlib.zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.
Lemma hstore_mf0 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** (11-15 PA_model.v, the renderers' lengths;       's Tr2/Sp/PA_model.v l.69-82 has the same text, not built yet) *)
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

(** P_setdictO.v l.124-145, the note's lines *)
Definition setdict_lineO (n rcx : Z) : list Z := s"inf_setdict n=" ++ udecZ n ++ s" rc=" ++ sdecZ rcx ++ nl.
Lemma setdict_lineO_len : forall n r, 1 <= zlength (setdict_lineO n r) <= 239.
Proof.
  intros n r. unfold setdict_lineO, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (udecZ_length n) as L1. pose proof (sdecZ_length r) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (udecZ n). generalize dependent (sdecZ r). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma setdict_lineO_bytes : forall n r, Forall (fun ch => 0 <= ch < 256) (setdict_lineO n r).
Proof.
  intros n r. unfold setdict_lineO, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma zline_inf_setdictO : forall n rcx, 0 <= n < 2^64 -> -2^31 <= rcx < 2^31 ->
  renders ZF_inf_setdict_n [PA_lu n; PA_i rcx] (s"inf_setdict n=" ++ udecZ n ++ s" rc=" ++ sdecZ rcx ++ [10]).
Proof. intros. pp_zline. Qed.
Lemma nm_lineO_len : forall z, zlength (nm_lineP_r2 z) <= 239.
Proof.
  intros z. unfold nm_lineP_r2. destruct (zs_msg z =? MSG_NULL).
  - vm_compute. discriminate.
  - unfold zlength. rewrite length_firstn. lia.
Qed.

(** P_setdictO.v l.146-182, the grant's D-state facts *)
Lemma nodup_app_intro_sO : forall {A} (l1 l2 : list A), List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) -> List.NoDup (l1 ++ l2).
Proof.
  intros A l1. induction l1 as [|x l1 IH]; intros l2 N1 N2 D; cbn; [exact N2|]. inversion N1 as [|x' l' NI N1']; subst. constructor.
  - intros H. apply in_app_or in H. destruct H as [H|H]; [exact (NI H)| exact (D x (or_introl eq_refl) H)].
  - apply IH; [exact N1'| exact N2| intros y Hy; apply D; right; exact Hy].
Qed.
Lemma ids_ok_grant_sO : forall (nb bl : list (N * (bptr * Z))) n0 n, ids_ok bl n0 -> n0 <= n ->
  (forall b, In b (map fst nb) -> n0 <= Z.of_N b < n) -> List.NoDup (map fst nb) -> ids_ok (nb ++ bl) n.
Proof.
  intros nb bl n0 n [FA ND] Hn HB NDb. split.
  - apply Forall_app. split.
    + apply Forall_forall. intros x Hx. pose proof (HB (fst x) (in_map fst nb x Hx)). lia.
    + eapply Forall_impl; [| exact FA]. cbn. intros x Hx. lia.
  - rewrite map_app. apply nodup_app_intro_sO; [exact NDb| exact ND|].
    intros x Hx Hy. pose proof (HB x Hx) as B1. apply in_map_iff in Hy. destruct Hy as (y & <- & Hy).
    rewrite Forall_forall in FA. pose proof (FA y Hy). lia.
Qed.
Lemma dinv_hook_sO : forall (d : DS) bl n, dinv d -> ids_ok bl n -> d_alloc_n d <= n < 2^31 -> dinv (sd_alloc_n (sd_blocks d bl) n).
Proof.
  intros d bl n [W L A H0 HB HI] IO R. pose proof (vw_alloc_n _ W) as AN.
  constructor; cbn; try assumption.
  destruct W; constructor; cbn; try assumption; lia.
Qed.
Lemma mf_hook_sO : forall k (d : DS) bl n, 0 <= k -> d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + k ->
  mf k d (sd_alloc_n (sd_blocks d bl) n).
Proof. intros k d bl n Hk Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

(* ===================================================================== *)
(** ** ARM 16                                                            *)
(* ===================================================================== *)
Section Arm16.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (**      the arm_machP fields the proof uses *)
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
            
  Hypothesis LR_INF_MSG : LR_INF_MSG_stmt librep.
  Hypothesis TW : towrite_stmt.
  (** R3 sites *)
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.
  Hypothesis stage_siteP_stmt_r2 : stage_siteP_stmt librep hp.
  Hypothesis inflateSetDictionary_siteP_r2 : inflateSetDictionary_siteP_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis cnt_skip_r2 : cnt_skip_r2_stmt.
  (** the model (R4) and the budget keep facts (   ) *)
  Hypothesis Z16 : zstepD 16%N = ZArmsGen.op_inf_setdict raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK16 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 16%N.
  Hypothesis BKK16 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 16%N.

  Theorem setdict_O_r2 : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 16%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    destruct PSCR as ((scr & SB0) & (hn0 & SBH) & (hl & SBL) & (loc & SB2)).
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 16%N d) with (zstepD 16%N d).
    rewrite Z16. unfold ZArmsGen.op_inf_setdict.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with want_inf_mP.
    unfold arm_regsP. rewrite <- P16_ENTRY_arm. unfold wz in *.
    (* the op spill word at m: one C8 cell *)
    pose proof (rw_cells_cb_words m (ac_sp F + P_HN_OFF) [] 1 hn0 [] SBH) as SBw. cbn [zcells zjunks app] in SBw.
    set (w264 := zjunk _) in SBw. unfold P_HN_OFF in SBw.
    (* ==== target_run+0x65c: the op word saved ; want_inf(V, NULL) ==== *)
    apply implM_prefix'. eapply (os16_s0 _ (ac_sp F) (Z_to_bv 64 w264) m FR fc); [lia| lia| exact MEMI| exact SBw|].
    intros m1 OPC1 MU1 WM1 MI1. apply evt_done.
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT, P_V_OFF in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; cbn; lia]. }
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1)
      by (eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
    assert (MI1' : MemInvP librep hp F d st m1).
    { eapply (minv_reframe librep hp LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    destruct MI1' as [c1 MC1].
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB1' & IB2' & IB3' & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    clear V REL CH SCR HP LR ALLOCINJ SO PAY CFG ERR UP UR MEMI ST AUX BAND V1 ST1 BAND1.
    (* ==== w <- want_inf (hn = NULL) ==== *)
    eapply implMD_bind.
    { eapply (want_inf_site_stmtO_r2 F d st m1 c1 LA1 LBL1 errv1 0);
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1| exact SO1
              | exact PAY1| exact CFG1| exact IB1'| exact IB2'| exact IB3'| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'
              | exact DI| exact RM1| (unfold ZI_TICKS_P; lia)| lia| (left; reflexivity)| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even P16_RET_WI) by (unfold P16_RET_WI; cbn; lia).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    (* ==== t <- zget ==== *)
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    (* the window from the entry: W16 *)
    assert (PR01 : presP F (W16 F) m m1).
    { pose proof MI as (LA0 & LBL0 & errv0 & _ & _ & _ & _ & _ & _ & HP0 & _).
      eapply (presP_W16V F st LA0 LBL0 m m1 _); [exact HP0| exact AOK| exact MU1| exact WM1|]. repeat constructor; cbn; lia. }
    assert (PR02 : presP F (W16 F) m m2).
    { eapply presP_trans; [exact PR01|]. eapply presP_mono; [| exact PR2].
      intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity]. }
    (* the op word at m2 *)
    assert (OPC2 : rw_cells psegs m2 (ac_sp F + 264) [C8 (Z_to_bv 64 (Z.of_N 16))]).
    { eapply (rw_cells_presP_keepO F (hnWinO F 0) m1 m2); [exact OPC1| exact PR2| lia| cbn; lia|].
      intros a Ha [X|[X _]]; [unfold winVP, P_V_OFF in X; cbn in Ha; lia| apply X; reflexivity]. }
    (* the statics' sc_dict cell *)
    pose proof BAND2 as (af2 & rp2 & PC2').
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) SCC) as [_ SCC34]. cbn [cells_size csize Nat.add] in SCC34.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC34) as [SD24 _]. cbn [cells_size csize Nat.add] in SD24.
    replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24 by lia.
    clear SCC34.
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN3L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    (* ==== target_run+0x66c: the NULL tests ; stage_bytes(V, sc_dict, 32768, K_RAW) ==== *)
    apply implM_prefix'.
    eapply (os16_s1 _ (ac_sp F) pv (A3 + 16) (ac_k F) af2 rp2 m2 FR2 fc2); [lia| lia| exact PVR| clear - Y1 Y4 AH; lia| exact MEMI2| exact PC2'| exact SD24| | |].
    - (* ===== want_inf gave NULL: SKIP (target_run+0x2470, then the n_skip counter) ===== *)
      intros PV0.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; clear -X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      destruct (op_cell_CB8 m2 (ac_sp F + 264) _ OPC2) as [hn2 HN2].
      pose proof (pscratch_W16 F m m2 scr hl loc AOK SB0 SBL SB2 PR02 (ex_intro _ hn2 HN2)) as PSCR2.
      assert (PRA2 : presP F (winArmP F) m m2) by (eapply presP_mono; [exact (W16_arm F)| exact PR02]).
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 16%N d d2 m m2 st2 c2 DSL_SKIP AOK NOK NLE NSK ltac:(unfold DSL_SKIP; lia) MC2 PSCR2 PRA2 DI2 AF2)
        as (WFC2 & V2'' & MEMI2' & SP0 & SPB & PRIME2 & TK).
      eapply (os16_skip _ (ac_sp F) c2 16 (ac_k F) af2 rp2 m2 FR2 fc2); [lia| lia| lia| exact MEMI2'| exact WFC2| exact V2''| exact OPC2| exact PC2'|].
      intros m' VS MUS WMS MIS.
      eapply (cnt_skip_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c2 FR2 fc2 WFC2 m' (Z.of_N 16));
        [exact VS| exact MUS| exact WMS| exact MIS| apply TK; exact FRM2].
    - (* sc_dict = NULL: impossible (it points into the arena) *)
      intros _ SZ. exfalso. clear - SZ Y1. lia.
    - (* ===== the stream at pv: stage, inflateSetDictionary, the note, note_msg ===== *)
      intros PNZ _.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      rewrite T3. cbn [negb].
      (* ==== d <- stage SC_DICT K_RAW (sp = SPF) ==== *)
      eapply implMD_bind.
      { eapply (stage_siteP_stmt_r2 F d2 st2 m2 c2 (ac_sp F) (A3 + 16) 2%nat K_RAW FR2 fc2);
          [ exact AOK | exact MC2 | exact DI2 | lia
          | replace (PDSL_STATICS + 8 + 8 * Z.of_nat 2) with (PDSL_STATICS + 24) by lia; exact SD24
          | clear - Y1 Y4 AH; lia | left; reflexivity | unfold STAGE_DEPTHP; clear - ALO; lia | lia | clear - A16; Z.div_mod_to_equations; lia ]. }
      cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_post in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3 & EH3 & EA3 & K23 & MF23 & DI3
                       & ILEN & IBY & DICTB3 & MU3 & WM3 & PR23).
      rewrite (ret_pc_even P16_RET_STAGE) by (unfold P16_RET_STAGE; cbn; lia).
      change (Z.of_N (scr_cap 2)) with 32768 in ILEN, MU3.
      assert (PWS3 : pws c3 = pws c2) by (unfold pws; rewrite EH3; reflexivity).
      pose proof K23 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
      assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF23); pose proof (mf_fe _ _ _ MF23); lia).
      set (nst := zlength inb) in *.
      assert (NR : 0 <= nst <= 32768) by (subst nst; pose proof (zlength_nonneg' inb); zlen; lia).
      unfold STAGE_DEPTHP in MU3.
      (* the op word at m3 (stage writes V's two words, the buffer and below SPF) *)
      assert (OPC3 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 (Z.of_N 16))]).
      { eapply rw_cells_transport; [exact OPC2| exact MU3| exact WM3|]. unfold P_V_OFF. cbn. clear - Y1 Y4 CE ALO AL AH. lia. }
      (* ---- re-open at m3 ---- *)
      pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      pose proof SCR3 as (T13 & T23 & T33 & T43 & LA0' & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & j1' & j2' & j3' & ELA3 & SCC3 & J13 & J23 & J33).
      pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) SCC3) as [_ SCC34']. cbn [cells_size csize Nat.add] in SCC34'.
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC34') as [SD24' _]. cbn [cells_size csize Nat.add] in SD24'.
      replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24' by lia.
      clear SCC34'.
      assert (IN3L' : In (p3', A3', 32784) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; cbn; tauto).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN3L') as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
      assert (SDm3 : rw_cells psegs m3 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
      { eapply rw_cells_transport; [exact SD24| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - Y1 Y2 Y3 Y4 Y5 CE ALO AL AH. lia. }
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite J3H; exact NTH).
      assert (PWSL3 : nthN slot (pws c3) 0 = pv) by (rewrite PWS3; exact PWSL).
      (* ==== target_run+0x698: s8 := statics ; inflateSetDictionary(s, sc_dict, (int) n) ==== *)
      apply implM_prefix'.
      pose proof BAND3 as (af3 & rp3 & PC3').
      eapply (os16_s2 _ (ac_sp F) pv (A3 + 16) nst (ac_k F) af3 rp3 m3 FR2 fc2); [lia| lia| exact PVR| clear - Y1 Y4 AH; lia| exact NR| exact MEMI3| exact PC3'| exact SDm3|].
      apply evt_done.
      eapply implMD_bind.
      { rewrite <- PWSL3. subst nst.
        eapply (inflateSetDictionary_siteP_r2 F d3 st2 m3 c3 slot hnv z ist (A3 + 16) inb);
          [ exact AOK | exact MC3 | exact DI3 | exact SLT | exact NTH3 | exact SDm3 | exact DICTB3 | exact IBY | lia
          | unfold ZI2_TICKS_r2; pose proof (vw_alloc_n _ WF3); rewrite J3N; pose proof (mf_alloc_n _ _ _ MF2); lia
          | unfold P16_RET_ISD; vm_compute; reflexivity | exact FRM2 ]. }
      cbv beta. intros [ist' zr] d' st' ms4 PO4. cbv beta iota in PO4.
      destruct PO4 as (u0 & u1 & u2 & p1x & p2x & p3x & p4x & p5x & p6x & p7x & u3 & u4 & u5 & u6 & FRR4 & fc4 & m4 & nb
                       & -> & FRM4 & RCR & ED' & AN4 & NBF & NBND & MC5 & PR34).
      remember (d_alloc_n d') as n4 eqn:EN4. subst d'.
      set (d4h := sd_alloc_n (sd_blocks d3 (nb ++ d_blocks d3)) n4) in *.
      set (rcv := zr_rc zr) in *.
      rewrite (ret_pc_even P16_RET_ISD) by (unfold P16_RET_ISD; cbn; lia).
      set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}) in *.
      set (d5 := sd_h d4h (set_nthN slot (d_h d4h) e1)) in *.
      (* ---- the D-states ---- *)
      assert (DI4h : dinv d4h).
      { subst d4h. apply dinv_hook_sO; [exact DI3| | unfold ZI2_TICKS_r2 in AN4; rewrite J3N in AN4 |- *; pose proof (mf_alloc_n _ _ _ MF2); lia].
        eapply ids_ok_grant_sO; [exact (di_ids _ DI3)| lia| exact NBF| exact NBND]. }
      assert (MF34 : mf 2 d3 d4h) by (subst d4h; apply mf_hook_sO; [lia| exact PC3| unfold ZI2_TICKS_r2 in AN4; lia]).
      assert (DI5 : dinv d5) by (subst d5 e1; apply hstore_dinv; [exact DI4h| reflexivity| unfold K_INF; lia| exact HNR]).
      assert (MF05 : mf 3 d d5).
      { replace 3 with (1 + 0 + 2 + 0) by reflexivity.
        eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF23| lia| lia]| exact MF34| lia| lia]| subst d5; eapply hstore_mf0; exact MF34| lia| lia]. }
      assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF05); pose proof (mf_fe _ _ _ MF05); lia).
      assert (OB5 : d_out_bytes d5 + 239 * 2 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF05) as OBX; clear - OBX RM3; lia).
      assert (OPC4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 (Z.of_N 16))]).
      { eapply (rw_cells_presP_keepO F (winVP F) m3 m4); [exact OPC3| exact PR34| lia| cbn; lia|].
        intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      (* ==== the model: hstore ; the note ==== *)
      apply implMD_modify_bind.
      apply implM_prefix'.
      eapply (os16_s3 _ (ac_sp F) (Z_to_bv 64 nst) (Z_to_bv 64 rcv) m4 FRR4 fc4). apply evt_done.
      unfold P16_FMT.
      assert (NRU : 0 <= nst < 2^64) by lia.
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d5 st' m4 c3 ZF_inf_setdict_n _
                  [PA_lu nst; PA_i rcv] AddrP.a_target_run_14 [] []);
          [ exact AOK | exact MC5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]
          | unfold nl; apply zline_inf_setdictO; [exact NRU| exact RCR]
          | vm_compute; reflexivity
          | apply setdict_lineO_len
          | apply setdict_lineO_bytes
          | unfold zlength; cbn [length Z.of_nat]; lia
          | clear - OB5; lia
          | exact FRM4 ].
        split; [split; [exact NRU| apply unsigned_lit; exact NRU]|].
        split; [li17 RCR| exact I]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
      set (l1 := s"inf_setdict n=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply setdict_lineO_len).
      pose proof (vnote_d_pcfeO true l1 d5) as (P6 & F6 & O6 & EH6).
      assert (DI6 : dinv (vnote_d_r2 true l1 d5)).
      { apply vnote_d_dinv; [clear - LL1; lia| clear - OB5; lia| exact DI5]. }
      assert (MF06 : mf 4 d (vnote_d_r2 true l1 d5)).
      { replace 4 with (3 + 1) by reflexivity. eapply mf_trans; [exact MF05| apply vnote_d_mf; [clear - LL1; lia| exact PC5]| lia| lia]. }
      set (d6 := vnote_d_r2 true l1 d5) in *.
      set (c6 := vnote_vmc_f_r2 true l1 c3 (zlength l1) (vnote_emitted_r2 c3 (zlength l1))) in *.
      assert (PWS6 : pws c6 = pws c3) by (subst c6; unfold pws, vnote_vmc_f_r2; vmcbn; reflexivity).
      assert (OB6 : d_out_bytes d6 + 239 < 2^63) by (subst d6; rewrite O6; clear - OB5 LL1; lia).
      (* ---- the msg cell of the stream at m6 (    LR_INF_MSG), its placement (lr_zstrm) ---- *)
      pose proof MC6 as (LA6 & LBL6 & errv6 & _ & _ & _ & _ & _ & _ & HP6 & LR6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI6 & ST6 & _).
      assert (NTH6 : nthN slot (d_h d6) h_empty = e1).
      { subst d6. rewrite EH6. subst d5. cbn [d_h sd_h]. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same.
        rewrite (vw_h_len _ (di_wf _ DI4h)). lia. }
      destruct (LR_INF_MSG m6 d6 (pws c6) LA6 LBL6 slot (zr_strm zr) ist' hnv st6 (ac_lb F) LR6 HP6 SLT NTH6) as (ma & ZM & MSG6 & PV8).
      rewrite PWS6, PWSL3 in MSG6, PV8.
      destruct (LR_ZSTRM m6 d6 (pws c6) LA6 LBL6 slot (ZO_inf (zr_strm zr) ist') LR6 SLT ltac:(rewrite NTH6; reflexivity) eq_refl)
        as (pz & Az & tz & INz & ZLO & ZHI).
      rewrite PWS6, PWSL3 in ZLO, ZHI.
      assert (INzL : In (pz, Az, tz) (ac_lb F ++ LA6 ++ LBL6)) by (apply in_or_app; right; apply in_or_app; left; apply in_lib_arena; exact INz).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP6 INzL) as (SB1' & SB2' & SB3' & SB4' & SB5'). cbn in SB1', SB2', SB3', SB4', SB5'.
      (* ==== target_run+0x6cc: note_msg(V, s) ==== *)
      rewrite (ret_pc_even P16_RET_NOTE) by (unfold P16_RET_NOTE; cbn; lia).
      rewrite PWSL3.
      apply implM_prefix'.
      eapply (os16_s4 _ (ac_sp F) (Z_to_bv 64 pv) m6 FR6 fc6). apply evt_done.
      eapply implMD_bind.
      { eapply (note_msg_siteO_r2 librep hp LR_FRAME LR_VM TW F d6 st6 m6 c6 (zr_strm zr) pv ma);
          [ exact AOK | exact MC6 | exact ZM | exact MSG6 | exact PV8 | lia
          | clear - SB1' SB2' SB3' SB4' SB5' ZLO ZHI CE AL; lia
          | exact OB6 | exact FRM6 ]. }
      cbv beta. intros [] d7 st7 ms7 PO7.
      destruct PO7 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR7 & fc7 & m7 & -> & FRM7 & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
      cbn [snd] in Ed7. subst d7. cbn [snd] in MC7.
      set (l2 := nm_lineP_r2 (zr_strm zr)) in *.
      assert (LL2 : zlength l2 <= 239) by (subst l2; apply nm_lineO_len).
      assert (DI7 : dinv (vnote_d_r2 true l2 d6)).
      { apply vnote_d_dinv; [exact LL2| exact OB6| exact DI6]. }
      assert (MF07 : mf 5 d (vnote_d_r2 true l2 d6)).
      { replace 5 with (4 + 1) by reflexivity. eapply mf_trans; [exact MF06| apply vnote_d_mf; [exact LL2| subst d6; rewrite P6, F6; exact PC5]| lia| lia]. }
      set (d7 := vnote_d_r2 true l2 d6) in *.
      rewrite (ret_pc_even P16_RET_MSG) by (unfold P16_RET_MSG; cbn; lia).
      (* the op word at m7 (the note and note_msg write below SPF, in V and in stdout) *)
      assert (OPC7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 (Z.of_N 16))]).
      { eapply rw_cells_transport; [| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia].
        eapply rw_cells_transport; [exact OPC4| exact MU6| exact WM6| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
      destruct (op_cell_CB8 m7 (ac_sp F + 264) _ OPC7) as [hn7 HN7].
      (* the window: W16 from m to m7 *)
      assert (PR07 : presP F (W16 F) m m7).
      { eapply presP_trans; [exact PR02|].
        eapply presP_trans; [eapply presP_mono; [exact (winVP_W16 F)| exact PR23]|].
        eapply presP_trans; [eapply presP_mono; [exact (winVP_W16 F)| exact PR34]|].
        eapply presP_trans; [eapply presP_mono; [exact (winVP_W16 F)| exact PR6]|].
        eapply presP_mono; [exact (winVP_W16 F)| exact PR7]. }
      pose proof (pscratch_W16 F m m7 scr hl loc AOK SB0 SBL SB2 PR07 (ex_intro _ hn7 HN7)) as PSCR7.
      assert (PRA7 : presP F (winArmP F) m m7) by (eapply presP_mono; [exact (W16_arm F)| exact PR07]).
      assert (AF7 : arm_frame d d7) by (eapply mf_arm_frame; [exact MF07| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
      (* ==== ret (rc_okZ rcv), the accounting; target_run+0x6d8 .. +0x3acc ; the accounting tail ==== *)
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      set (c7 := vnote_vmc_f_r2 true l2 c6 (zlength l2) (vnote_emitted_r2 c6 (zlength l2))) in *.
      destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 16%N d d7 m m7 st7 c7 (rc_okZ rcv) AOK NOK NLE NSK RCB MC7 PSCR7 PRA7 DI7 AF7)
        as (WFC7 & V7' & MEMI7' & SP0 & SPB & PRIME7 & TK).
      eapply (os16_s5 _ (ac_sp F) rcv 16 m7 FR7 fc7); [lia| lia| lia| exact MEMI7'| exact OPC7| exact RCR|].
      replace (if rcv =? 0 then 0 else 1) with (rc_okZ rcv) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); reflexivity).
      eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c7 FR7 fc7 WFC7 m7 16 (rc_okZ rcv));
        [lia| exact RCB| exact V7'| exact PRIME7| exact MEMI7'| apply TK; exact FRM7].
  Qed.

  (** THE STATEMENT (P_A16.v): the B form, by the shared lift (   ) *)
  Theorem P_A16 : P_A16_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A16_stmt.
    exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 16%N
             (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 16%N setdict_O_r2) BK16 BKK16).
  Qed.
End Arm16.
