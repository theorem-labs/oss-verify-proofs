(* SPEED REPUBLISH (                           ,     /      /      (4); the     's word        after              's RECHECK
   r49b: u10_core's Qed 2.169 s u at load 138.9, over the 2.0 s gate): the Qed of u10_core is split at the deflate call's return
   (target_run+0x1570) into the named lemma u10_tail, whose statement is the proof state there (generated from it,
                   ) and whose proof is the original tactics; u10_core ends with `exact (u10_tail ..)`. No statement changed;
   no hypothesis added or removed. Previous edition               *)
(*                      (api r2         , UBSAN pin                     , lps         ): THE PROOF of target_run segment U_A10
   = ARM 10 (OP_DEF_PUSH) of the r2 UBSan target_run: Theorem U_A10_proof : D17b/DU/Tr2/Seg/U_A10.U_A10_stmt (arm_stmtPxB 10 over
   D17b/DU/Tr2/ArmStmtP), one file in three parts: (1) the machine walk u10_s0 .. u10_s10 (symbol + offset, target_run+0x144c ..
   P_ACCT = target_run+0x2944; the three dsl_u8 calls through the built D17b/DU/Sp/U_u8.dsl_u8_spec; the three UBSan handler
   branches to target_run+0x2c80 shown not taken), (2) local pure lemmas (RULING    , each with its 11-15 source), (3) the core
   u10_core : arm_stmtP 10, its x form, and the budget lift.
   ROUTE: the 11-15 plain arm-10 top w2 D17b/DP/Sp/P_dpushO.v (dpush_O) and head P_dpushO_head.v (        UBSan section: the r2
   UBSan walk has the plain shape), with the r2 UBSan frame (V at SPF+504, hn at SPF+264, op index spilled at SPF+144, statics
   reloaded from band A SPF+136, FNV basis from band B SPF+224) and, where the UBSan pin calls what the plain pin inlined (dsl_u8,
   dsl_hset, note_counters), the 11-15 UBSan D17b/DU/Sp/A10_seg.v / A10_push.v shapes; DU frame idioms after          's
   published UBSan arm 11 (        ).
   MODEL: Z10 names          's r2 ZArmsGen.op_def_push_r2 (         's sites/ops/Op10_r2.v, adopted, CHANGES C5;    ): the
   11-15 op_def_push without the patch-14x guard, which dsl.c fa6ddf48 l.1101-1135 does not have.
   SECTION HYPOTHESES (        R1,    , R3, R7,    ,    ,    ,     ;                ), each with its 11-15 source
   (P_dpushO.v = w2 D17b/DP/Sp/P_dpushO.v, the plain text of the graded package file):
     LR_FRAME, LR_VM            arm_machP lr_frame / lr_vm (   ); 11-15 srep_def_frame l.414, srep_inf_frame l.416,
                                srep_def_map l.418, srep_inf_map l.420, trep_frame l.422, trep_fp l.424 (used as lr_frame_ok /
                                lr_vm_ok, l.452-453)
     LR_ZSTRM                   arm_machP lr_zstrm (   ); 11-15 def_slot_lowO10 l.464-492 (LibRepP.lux_slot_rep)
     LR_KINDS, LR_HP_SOME       arm_machP lr_kinds / lr_hp_some (   ); 11-15 the scan's word facts l.457 (LUX_WORDS10O)
     Z10                        11-15 Z10 l.450 (        ZArmsGen.op_def_push_r2)
     want_def_site_stmtO_r2     11-15 WD l.430 (A_wantdefO_stmt.want_def_site_stmtO); sites/du/want_def_site_stmtO_r2.v
     stage_siteP_stmt_r2        11-15 STAGE l.432 (A_stageO.stage_siteP_stmt); sites/du/stage_siteP_stmt_r2.v
     LibRepCur_def_cells_r2, LibRepCur_def_frame_r2, LibRepCur_def_align_r2, LibRepCur_def_cnt_r2
                                11-15 SDC l.445, SDCF l.446, SREP_DEF_ZS_P l.444 (    sites/du/LibRepCurDef_r2.v)
     deflate_push_site_r2       11-15 ZD2 l.434 with the re-files (PA_refileOG) and LibRepP.lux_slot_blk; sites/du/deflate_push_site_r2.v
     hset_siteA_r2              11-15 the inlined K_DEF scan (H_hsetP.hsetP_rel, P_dpushO_head hsetP_24d4); 11-15 UBSan A_hset.v;
                                sites/du/hset_siteA_r2.v
     LR_WORDS_APART             11-15 LUX_WORDS10O l.457 (LibRepP.lux_words_same);     sites/LibRepDef_r2.v (image free)
     minvc_reframe_h_r2         11-15 A_sitesHP.minvc_reframe_h (P_dpushO.v l.23); sites/du/minvc_reframe_h_r2.v
     TW                         11-15 TW l.428 (   )
     note_siteG_r2              11-15 A_noteGO.note_siteG (l.24); sites/du/note_siteG_r2.v
     report_siteGP_r2           11-15 A_reportGO.report_siteGP (l.25); sites/du/report_siteGP_r2.v
     note_counters_siteA_r2     11-15 UBSan DU/Sp/A_notecnt.note_counters_siteA; sites/du/note_counters_siteA_r2.v (         )
     note_msg_siteO_r2          11-15 PA_notemsg.note_msg_siteO (l.25); sites/du/note_msg_siteO_r2.v
     LR_DEF_MSG                 the msg cell of the stream (11-15 SREP_DEF_ZS_P l.444);     sites/du/LibRepDef2_r2.v
     keep_cur_defO_stmt_r2      11-15 KEEP_CUR l.439 (A_keepcurO_stmt.keep_cur_defO_stmt); sites/du/keep_cur_defO_stmt_r2.v
     acct_from_tailK_r2, tail_generic_r2
                                11-15 ACCT l.454 (P_infO_lib.acct_from_tailK) and P_tails.tail_generic; sites/du/acct_tailK_r2.v
     LR_PSD, BK10, BKK10            /       11-15 BudConc.bud_keep_push (PSd) and its BlkConc twin, ZdBudLiftU.MPS_U;
                                sites/du/LibRepBud_r2.v; lift by sites/du/ArmBud_r2.arm_stmtPxB_of
   No hypothesis names F, lo or sp; none is about the arm's own machine state. *)

(* ======== part: U_A10_walk.v ======== *)
(*                       the MACHINE WALK of target_run segment U_A10 = ARM 10 (OP_DEF_PUSH) on the r2 UBSAN pin (api r2
           ,             ubsan         , lps         ). In the r2 UBSan pin dsl_step is INLINED in target_run, so the arm has
   the PLAIN shape (       , UBSan section): this file ports the 11-15 plain head w2 D17b/DP/Sp/P_dpushO_head.v (dp_s0 ..
   dp_s10, the same steps) with the r2 UBSan values (D17b/DU/Tr2/PSpFrame: V = SPF+504, hn word = SPF+264, the op index s5
   spilled at SPF+144, statics in s8, s10 = the result). Where the r2 UBSan code CALLS a helper the plain 11-15 pin inlined
   (dsl_u8 x3 for dsl_bounded's u16 and dsl_choice 7; dsl_hset; note_counters) the shape is the 11-15 UBSan
   D17b/DU/Sp/A10_seg.v's (a10_s4a .. a10_s9; statement shapes only, its proofs are replay text and were not read).
   The r2 UBSan code, symbol + offset (dis/target_run.dis of the r2 UBSan pin):
     +0x144c sd zero,264(sp) ; a0 = V ; a1 = &hn ; jal want_def                                              (u10_s0)
     +0x145c li s10,2 ; s == NULL / sc_in == NULL / sc_out == NULL -> +0x2570 (li s4,8 ; j P_ACCT) ; s4 := s ;
             sd s5,144(sp) ; stage_bytes(V, sc_in, 8192, K_RAW)                                              (u10_s1)
     +0x1498 s0 := n_in ; dsl_u8 x3 (s1 := b0 ; s2 := b1 ; a0 := b2)                                          (u10_s2)
     +0x14bc UBSan alignment test on s (-> +0x2c80, not taken) ; u16 = b0 | b1 << 8 ; cap = u16 mod 16385 (mul form) ;
             fl = b2 mod 7 (reciprocal form) ; s8 := 136(sp) (= the statics, band A) ; the four cursor stores ;
             s5 := &flushes[fl] (UBSan's overflow test -> +0x2c80, not taken) ; s3 := flushes[fl] ; deflate(s, s3)  (u10_s3)
     +0x1570 s1 := rc ; dsl_hset(V, K_DEF, s, s, hn | DEF_USED)                                               (u10_s4)
     +0x1590 UBSan's null test on s5 (-> +0x2c80, not taken) ; the note's arguments ; s6 := produced ; dsl_note (u10_s5)
     +0x15d4 dsl_report(V, "def_push", rc, sc_out, produced)                                                  (u10_s6)
     +0x15f0 note_counters(V, s)                                                                              (u10_s7)
     +0x15fc note_msg(V, s)                                                                                   (u10_s8)
     +0x1608 keep(V, K_ZBUF, sc_out, produced)                                                                (u10_s9)
     +0x161c the four cursors cleared ; s10 := (rc unsigned >= 2) ; s11, s6, s7 put back ; s3 := 224(sp) (the FNV basis,
             band B) ; s5 := 144(sp) ; +0x2570 li s4,8 ; j P_ACCT (+0x2944)                                     (u10_s10)
   Built w2 modules used (RULING    ): D17b/DU/{AddrU, DUImg}, D17b/DU/Tr2/PSpFrame, D17b/DU/Sp/U_u8 (dsl_u8_spec: the
   dsl_u8 walk of the r2 UBSan pin), DU/Sp/USpTac, Lib/*, DslSpec/{VmCells, KitFacts, VmRep}. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Exec Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_U_A10_proof () := KReplay.lz_vm "#%%gI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00C!v0:5!ux$7Prelude5bvmap!tAG1C56Stdlib6ZArith6BinInt1Z2lt!um>Z!s`@e!sB<3add!s}@2!sa=pow!v?25Logic2eq00!s]<6modulo!s`83and00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib3Mem7mem_invC:!sjU4D17b2DU5DUImg5psegs!uW9or00!t0e<PDSL_STATICS!uk[4Step8rw_cellsK!zo;4list02I!t4Z5Cells4cell00K!skf1C!~D@7Z_to_bv!uFB1!tYg2!wA[5Frame5munch!#30;4prod!#4`-!sF81!tRbwmono!}`=mul!yv\Exec3evt!sg[6MState2MS!uZa3mkRC<!}&]3Tr23Seg;U_A10_proof?U10_RET_DEFLATE!t-s;U10_FLUSHES!t&x!u-&K!#:FB!{J\8PropExec7seg_romK!#8@:1C!s@78eq_ind_r!xka:!|s$_refl!sob!|8$!so`!v1+6v_andi!#4x@9bv_signedK!#@fC!#5kAD!#5k%_obligation_!#>4<4land!swA;bv_un!tl%!v+[7ZBridgeBinr64!su+_lit!syc6zr_litI4!uX&9micromega:ZM!s1';!um%!t,$!#E0-!#8~70K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr03!sIE2!sIE1!tbD3Op2!t;G7K!v`A!t8J5!vgF5!x:<8B!sJ&!sH6!{'-CZ!sT$Checker_sou!xo?bool!#?8>!sF$1!t@A=!t@0!sR6!{_&4fi!#3LB7bv_wrap!#Ly@3Sem5alu64K!sN@5Instr5aluop0:!#MuH4sext!#7uc8alu!#7w$!sp[StepFast;sf_evt_step!udHinstr08K!udItree02!sSO1!#>_C1C!#U1X:fetch_word!zOB2!t0Z8is_ecallI!vhM!#TEBDecodeC:d!s-$_any!xbd8sf_congTK!u]Y>!#Xr&result01!yON5!sRG;branch_cond!x]=!yT16bv_eqb!v;l1!#3&D2w0!#3u@6bv_add!tbd<sf_!v1&pc!#MQ<eqb!#Wq<eqb_eq!#H&dv_slliw!uoA8bv_swrap!t^=shiftl!#7/H32!#7/M3!szFlow32!#7WIz!#7Wf7w!vU%!|8N<!tCd5v_lu!#IjEconca!uZe5b_lui!uXN1!tAd4v_or!{w=lor!#IObA!#JD-_land!zIN9!#Nvdalu_or!vsN:!#P:gd!#?A\4StepD!vU+!#Oo&!#5^]!#Z5%6w0_lit!wFN1!#BGi!v+^!#67-addiw!#3Qf!so$!y&N;!#3Qf!#`#]!|[';zr!|Q$!x5%!#I>:1t0!#<kE7mul_div!u}Hmul!x}h5m_mul!w@NB!vQc6zr_!#4u]!#=N/rliw!#=#Ar!|lN7!{1g!tc%!#4aesrli!~Misrl!#:dN9!u4hl!u4]!yA'9zr_!x3%!u~jl!vpf6v_sub!z5=3sub!z2N!#gCd6w!t_$!xON=!#6<f!#;E]4StepF!#<?6_!~vf!#;#%!v-N6!#6qHsize04!to\!#Lj&?sf_install_loa!#Ti<3nat!$%b-!sE7!#i+A:bv_extrac!$$N>N!#W$L6BvBase@le_bytes_to_wordI!#:}C4core00K!sOJ!#S'I9bvmap_set!w^hload8_direc!swe=sf_addr_ztobv!#:F<of_nat!#qx;trans!{}d9b_add!#`:_!uN'6!uN$1!snd7sf!#rj`!t_14!#3Adv_auipc!soeb!so%!#42M2!#;sb?zb_shl_sh!#Ei$!yf85proj!#kC6!#r3:3!#koC5Psatz06!sOK2!tLN!sRO1!tOK5!sOK7!#IH?!#olE5!$#]scap16385_eq!yrN7!#f|Y<write_to_mem!z^[3Mem2wa!se_3le8!#3'c@!#<e,store!#;9Q=Z_to_!#;>&!t]h!tU$!#9e&I!#=~?0!~,87f_equal!#9R;7add_0!#B4\4Step>!$:?&_boun!#C|[!$7]$:!sp%size!tc`D!$>j%!vc%_c!w\$!$/F74True!#S1\!t<$A!uy+!t=%ok!u|a5c!uw_!sj%7cell_!#cm\!sl%6c!{6`!y72writ!uMb8!uM$up!y~\3TacA!wm%lb_of!zt&!#w';length!t<fu!t<-!st^5dfact!#~T5;ZifyClasses7rew_iff!sMB5mkrel!#E18if!#B]%!siA6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morph!u1Ceq!vB$!#5t14Znat5Nat2Z9is_nonneg!#6A;>pow_po!sN'I!#3i<!$MM<:pow!t6'!u%59SatDivModCZ_mod!sP&!tgC7div_mo!#Co83not!#WI<di!#KU<=mod!uf$!{/%!sM@neg!sM25!xe%PreOmega1Z;div_0_r_ext!sL>mod!sL+!|JZ9LiaTuning9zify_done!$2^E6!#@$^:!#3C$_!#@/]3Tac?!#:c%tx_introK!sr^4ib!$99$!y+7a!$#e$!sA66eq_sym!x^<9add_assoc!#52_ib!#<&]3Tac9!vI+!sl_@!#:P'frame_!#8M_B!ss2!$At]3Tac6wds_okI!w,_wdesc!$UC\!sj-1!uA_>!$Ip$!#Je$w!#Dh\Frame;!$It$!#?I$!#L?X8!#CDb!#KT%4C3!#_\$7tactics<!#HW%_help!#B&_=wa_of!#dB&!}a<in!#eT`D!#FO3!#Dx]!#D3$!so%!#aL$4'!sr[!#^|/!sy%goal!#exM3!#7wh4!$aZV2DU2Sp6USpTac:byte_cases!srd8zforallb!$FwH!#X[K4!#Wl=3Pol!#9?-!$h/53!#<OE3!x&G!$;#/6!#H{;4negb!$;ELltu!$/r=tb!#Bk'4Bool!s'$=negb_true!#Di6!#f3+ltb_g!#46Z=ov_read!#VJ`5Image>ro!~$&image!ssa:ro!}x&b!~k`8!tc'!$fbf5!tY[2FP9bv_lit!$>#]!uF$@!w'+!w}$a!#jcd<!#n+%_goa!#ixd;sf_pair_eq1!sso!#hd[!$4P%;lit_add!$4UK!#c7$3!u:d:sf!#pG$MR!srd7sf_btg!#qX89False_ind!#3S5>negb_f!sH%!#3TBlt!#Pj75!t/$!#Pk=?!$Dg$_mul_pow2!#hCr:u16_lorU1!tR=7eqb_neq!#8]E7!#<Fdland7_mod8!$k^wRET_U8C".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** The r2 UBSan cut points of arm 10 (symbol + offset)                *)
(* ===================================================================== *)
Definition U10_ENTRY : Z := (addr! (AddrU.f_target_run + 0x144c)).        (** = P_ARM_ENTRY 10 *)
Definition U10_RET_WD : Z := (addr! (AddrU.f_target_run + 0x145c)).       (** ra of the jal want_def *)
Definition U10_RET_STAGE : Z := (addr! (AddrU.f_target_run + 0x1498)).    (** ra of the jal stage_bytes *)
Definition U10_RET_U8A : Z := (addr! (AddrU.f_target_run + 0x14a4)).      (** ra of the first jal dsl_u8 *)
Definition U10_RET_U8B : Z := (addr! (AddrU.f_target_run + 0x14b0)).      (** ra of the second jal dsl_u8 *)
Definition U10_RET_U8C : Z := (addr! (AddrU.f_target_run + 0x14bc)).      (** ra of the third jal dsl_u8 *)
Definition U10_RET_DEFLATE : Z := (addr! (AddrU.f_target_run + 0x1570)).  (** ra of the jal deflate *)
Definition U10_RET_HSET : Z := (addr! (AddrU.f_target_run + 0x1590)).     (** ra of the jal dsl_hset *)
Definition U10_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x15d4)).     (** ra of the jal dsl_note *)
Definition U10_RET_REPORT : Z := (addr! (AddrU.f_target_run + 0x15f0)).   (** ra of the jal dsl_report *)
Definition U10_RET_COUNTERS : Z := (addr! (AddrU.f_target_run + 0x15fc)). (** ra of the jal note_counters *)
Definition U10_RET_MSG : Z := (addr! (AddrU.f_target_run + 0x1608)).      (** ra of the jal note_msg *)
Definition U10_RET_KEEP : Z := (addr! (AddrU.f_target_run + 0x161c)).     (** ra of the jal keep *)
Definition U10_WANT_DEF : Z := AddrU.f_want_def.
Definition U10_STAGE : Z := AddrU.f_stage_bytes.
Definition U10_DEFLATE : Z := AddrU.f_deflate.
Definition U10_HSET : Z := AddrU.f_dsl_hset.
Definition U10_NOTE : Z := AddrU.f_dsl_note.
Definition U10_REPORT : Z := AddrU.f_dsl_report.
Definition U10_COUNTERS : Z := AddrU.f_note_counters.
Definition U10_NOTE_MSG : Z := AddrU.f_note_msg.
Definition U10_KEEP : Z := AddrU.f_keep.
Definition U10_FLUSHES : Z := AddrU.d_dsl_step__flushes.   (** dsl.c's OP_DEF_PUSH flushes[7] (rodata, int32) *)
Definition U10_FMT_PUSH : Z := AddrU.a_target_run_41.      (** "def_push wb=%d flush=%d in=%lu cap=%lu rc=%d left=%lu\n" *)
Definition U10_STR_PUSH : Z := AddrU.a_target_run_42.      (** "def_push" *)

Lemma U10_ENTRY_arm : U10_ENTRY = P_ARM_ENTRY 10.
Proof. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(** ** u10_s0: + 0x144c: hn := 0 (the word at SP + 264) ; want_def(V, &hn) *)
(* ===================================================================== *)
Lemma u10_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall m', munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 (SP + 264)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U10_WANT_DEF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold U10_ENTRY, U10_WANT_DEF, U10_RET_WD in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,264(sp) ; add a0,sp,504 ; add a1,sp,264 ; jal want_def *)
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegs mx (SP + 264) _ |- _ => rename H into FR1 end | idtac "noFR"];
    first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact FR1].
Qed.

(* ===================================================================== *)
(** ** u10_s1: + 0x145c: back from want_def (a0 = the stream word): s10 := 2 ; the three NULL tests (the skip exit
       + 0x2570: li s4,8 ; j P_ACCT) ; s4 := s ; the op index spilled at SP + 144 ; stage_bytes(V, sc_in, 8192, K_RAW)  *)
(* ===================================================================== *)
Lemma u10_s1 : forall (Q : machine_state -> Prop) (SP pv sin sout : Z) (w144 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> SP mod 8 = 0 ->
  0 <= pv < 2^64 -> 0 < sin < 2^64 -> 0 < sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  rw_cells psegs m (SP + 144) [C8 w144] ->
  (* s = NULL: the skip exit with s10 = 2 *)
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 8) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* all three live: at stage_bytes's entry *)
  (pv <> 0 -> forall m', munch [(SP + 144, SP + 152)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SP + 144) [C8 x21] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 sin)
                      (Z_to_bv 64 8192) (Z_to_bv 64 1) x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 pv) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U10_STAGE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 PVR SIR SOR MI SI SO W144 KS KC.
  unfold U10_RET_WD, U10_RET_STAGE, U10_STAGE, P_ACCT, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 8) with AddrU.d_sc_in in SI by reflexivity.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* li s10,2 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. (* j + 0x2570 ; li s4,8 ; j P_ACCT *) zstep. zstep. zstep. exact (KS eq_refl).
  - br_t B0. try clear B0.
    (* ld a1,8(s8) ; bnez a1 *)
    zstep. zstep. br_t B1. try clear B1.
    (* mv s4,a0 ; ld a0,16(s8) ; bnez a0 *)
    zstep. zstep. zstep. br_t B2. try clear B2.
    (* sd s5,144(sp) ; add a0,sp,504 ; lui a2,0x2 ; li a3,1 ; jal stage_bytes *)
    pose proof (munch_refl [(SP + 144, SP + 152)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegs mx (SP + 144) _ |- _ => rename H into W1 end | idtac "noW"];
      first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
      first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
      first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
    end.
    eapply KC; [exact PNZ| exact MU1| exact WM1| exact MI1| exact W1].
Qed.

(* ===================================================================== *)
(** ** u10_s2: + 0x1498: back from stage_bytes (a0 = n_in): s0 := n_in ; three dsl_u8 calls (U_u8.dsl_u8_spec):
       s1 := b0, s2 := b1, a0 := b2 (dsl_bounded's u16 bytes, then dsl_choice 7's byte)                          *)
(* ===================================================================== *)
(** one dsl_u8 read: the V record after it *)
Definition v8 (v : vmc) : vmc := set_pc v (u8_pc v).

Lemma v8_prog : forall v, mv_prog (v8 v) = mv_prog v. Proof. reflexivity. Qed.

Lemma u10_s2 : forall (Q : machine_state -> Prop) (SP n : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> u8_pre (SP + 504) v payload ->
  (forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegs m' (SP + 504) (v8 (v8 (v8 v))) -> u8ro psegs m' (mv_prog v) payload ->
     munch [(SP + 504 + 16, SP + 504 + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_U8C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 (u8_val v payload))
                      (Z_to_bv 64 (u8_val (v8 (v8 v)) payload)) y11 y12 y13 x14 x15 x16 x17
                      (Z_to_bv 64 (u8_val (v8 v) payload)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U10_RET_U8C) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros V PB MI PRE K. unfold U10_RET_STAGE in *.
  (* mv s0,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  eapply evt_cut; [unfold U_DSL_U8 in *; eapply dsl_u8_spec; [exact V| exact PB| exact MI| exact PRE]|].
  intros ms1 (z11 & z12 & z13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even U10_RET_U8A) by (unfold U10_RET_U8A; cbn; lia). unfold U10_RET_U8A.
  pose proof (u8_pre_next _ _ _ PRE) as PRE1.
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  eapply evt_cut; [unfold U_DSL_U8 in *; eapply dsl_u8_spec; [exact V1| exact PB1| exact MI1| exact PRE1]|].
  intros ms2 (z11' & z12' & z13' & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite (ret_pc_even U10_RET_U8B) by (unfold U10_RET_U8B; cbn; lia). unfold U10_RET_U8B.
  pose proof (u8_pre_next _ _ _ PRE1) as PRE2.
  (* mv s2,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  eapply evt_cut; [unfold U_DSL_U8 in *; eapply dsl_u8_spec; [exact V2| exact PB2| exact MI2| exact PRE2]|].
  intros ms3 (y11 & y12 & y13 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
  rewrite (ret_pc_even U10_RET_U8C) by (unfold U10_RET_U8C; cbn; lia).
  apply K; [exact V3| exact PB3| | eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3]| exact MI3].
  eapply munch_trans; [eapply munch_trans; [exact MU1| exact MU2]| exact MU3].
Qed.

(* ===================================================================== *)
(** ** small arithmetic (     the 11-15 plain head's names, w2 D17b/DP/Sp/P_dpushO_head.v l.98-151, 154-190) *)
(* ===================================================================== *)
(** a value below 2^n OR'd with a multiple of 2^n is their sum (P_dpushO_head.lor_lowO l.99) *)
Lemma lor_lowO : forall a b n, 0 <= n -> 0 <= a < 2^n -> Z.lor (b * 2^n) a = b * 2^n + a.
Proof.
  intros a b n Hn Ha.
  assert (L : Z.land (b * 2^n) a = 0).
  { replace a with (Z.land (Z.ones n) a) at 1 by (rewrite Z.land_comm, Z.land_ones by lia; apply Z.mod_small; lia).
    rewrite Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_mul by (apply Z.pow_nonzero; lia). apply Z.land_0_l. }
  rewrite <- Z.lxor_lor by exact L. rewrite <- Z.add_nocarry_lxor by exact L. reflexivity.
Qed.

(** clang's "u % 16385" on the r2 UBSan pin (mul by 65533, two shifts by 30, the or of q << 14 and q, the subw, then
    sll 48 ; srl 48), as the stepper renders it, for every u16: an ALGEBRAIC proof (     the 11-15 head's 65536-case
    check u16_casesO / mod16385O took 6.5 s and a 7 s Qed here) *)
Lemma cap16385_eq : forall u, 0 <= u < 65536 ->
  Z.land (Z.land (bv_swrap 32 (u - Z.lor (Z.land (Z.shiftl (Z.shiftr (Z.land (u * 65533) 18446744073709551615) 30) 14) 18446744073709551615)
                                   (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 (Z.land (u * 65533) 18446744073709551615)) 30)) 18446744073709551615)))
                 18446744073709551615) 65535 = u mod 16385.
Proof.
  intros u U.
  assert (A0 : Z.land (u * 65533) 18446744073709551615 = u * 65533).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  rewrite A0.
  assert (W : bv_wrap 32 (u * 65533) = u * 65533).
  { unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with (2^32). apply Z.mod_small. lia. }
  rewrite W.
  pose proof (Z.div_mod u 16385 ltac:(lia)) as E2. pose proof (Z.mod_pos_bound u 16385 ltac:(lia)) as R2.
  assert (Q : Z.shiftr (u * 65533) 30 = u / 16385).
  { rewrite Z.shiftr_div_pow2 by lia. change (2^30) with 1073741824.
    pose proof (Z.div_mod (u * 65533) 1073741824 ltac:(lia)) as E1. pose proof (Z.mod_pos_bound (u * 65533) 1073741824 ltac:(lia)) as R1.
    set (q1 := (u * 65533) / 1073741824) in *. set (r1 := (u * 65533) mod 1073741824) in *.
    set (q2 := u / 16385) in *. set (r2 := u mod 16385) in *. lia. }
  rewrite Q.
  set (q := u / 16385) in *. set (r := u mod 16385) in *.
  assert (QR : 0 <= q <= 3) by lia.
  rewrite (swrap32_id q) by lia.
  assert (L1 : Z.land q 18446744073709551615 = q).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  rewrite L1. rewrite Z.shiftl_mul_pow2 by lia.
  assert (L2 : Z.land (q * 2^14) 18446744073709551615 = q * 2^14).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. change (2^14) with 16384. lia. }
  rewrite L2. rewrite lor_lowO by (try change (2^14) with 16384; lia). change (2^14) with 16384.
  replace (u - (q * 16384 + q)) with r by lia.
  rewrite (swrap32_id r) by lia.
  change 18446744073709551615 with (Z.ones 64). change 65535 with (Z.ones 16). rewrite !Z.land_ones by lia.
  rewrite (Z.mod_small r (2^64)) by lia. rewrite (Z.mod_small r (2^16)) by lia. reflexivity.
Qed.


(** the UBSan u16: sllw a1,s2,8 ; or a1,a1,s1 as the stepper renders it *)
Lemma u16_lorU10 : forall b0 b1, 0 <= b0 < 256 -> 0 <= b1 < 256 ->
  Z.lor (Z.land (bv_swrap 32 (Z.shiftl b1 8)) 18446744073709551615) b0 = b0 + 256 * b1.
Proof.
  intros b0 b1 H0 H1. rewrite Z.shiftl_mul_pow2 by lia. change (2^8) with 256.
  rewrite swrap32_id by lia. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z.mod_small by lia. rewrite <- (lor_bytes b0 b1) by lia. f_equal; lia.
Qed.

(** the stepper's rendering of clang's "u % 16385" (a u16, ending in [sll 48 ; srl 48] = land 65535), rewritten to uu mod 16385
    by cap16385_eq (unification up to conversion, not syntax) *)
Ltac mod16385O uu UR :=
  match goal with |- context [Z_to_bv 64 (Z.land ?e 65535)] =>
    lazymatch e with context [uu] => idtac end;
    let E := fresh "E16" in
    assert (E : Z.land e 65535 = uu mod 16385) by (apply cap16385_eq; exact UR);
    rewrite E; clear E
  end.

(** the stepper's rendering of clang's "b % 7" (a byte, ending in zext.b), rewritten to bb mod 7 (P_dpushO_head.mod7O) *)
Ltac mod7O bb BR :=
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
    lazymatch e with context [bb] => idtac end;
    let Fb := (eval pattern bb in (Z.land e 255)) in
    lazymatch Fb with ?f _ =>
      let E := fresh "E7" in
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 7)) ltac:(vm_compute; reflexivity) bb BR) as E;
      cbv beta in E; apply Z.eqb_eq in E; rewrite E; clear E
    end
  end.

(* ===================================================================== *)
(** ** u10_s3: + 0x14bc: back from the third dsl_u8 (a0 = b2): the alignment test on s ; u16 ; cap = u16 mod 16385 ;
       fl = b2 mod 7 ; s8 := 136(sp) ; the four cursors ; s5 := &flushes[fl] ; s3 := flushes[fl] ; deflate(s, s3)      *)
(* ===================================================================== *)
Lemma u10_s3 : forall (Q : machine_state -> Prop) (SP pv n b0 b1 b2 sin sout : Z) (w0 w8 w24 w32 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pv -> pv + 40 <= 2^64 -> pv mod 8 = 0 -> 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> mem_inv psegs m ->
  (pv + 40 <= PDSL_STATICS \/ PDSL_STATICS + 88 <= pv) ->
  0 <= sin < 2^64 -> 0 <= sout < 2^64 -> 0 <= n < 2^64 ->
  rw_cells psegs m (SP + 136) [C8 (Z_to_bv 64 PDSL_STATICS)] ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  rw_cells psegs m pv [C8 w0] -> rw_cells psegs m (pv + 8) [C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24] -> rw_cells psegs m (pv + 32) [C4 w32] ->
  (forall (m' : word -> option byte) (y12 y13 y14 : word),
     munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' pv [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m' (pv + 8) [C4 (Z_to_bv 64 n)] ->
     rw_cells psegs m' (pv + 24) [C8 (Z_to_bv 64 sout)] -> rw_cells psegs m' (pv + 32) [C4 (Z_to_bv 64 ((b0 + 256 * b1) mod 16385))] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_DEFLATE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 b0) (Z_to_bv 64 pv) (Z_to_bv 64 (b2 mod 7))
                      y12 y13 y14 x15 x16 x17
                      (Z_to_bv 64 ((b0 + 256 * b1) mod 16385)) (Z_to_bv 64 (b2 mod 7)) (Z_to_bv 64 pv) (Z_to_bv 64 (U10_FLUSHES + 4 * (b2 mod 7)))
                      x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U10_DEFLATE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 b0) (Z_to_bv 64 b2) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 b1) x19 (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_U8C) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_U_A10_proof ()) [] "#=$Cp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp%Zp'2p'3g0000S10p-0pB1000g0017S11Q!s%7g001US12g0028S13g002VS14Q!s%1g003;S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<Q!s%-g003`S1=Q12Q13Q!s\%>O1S1?O1!tn%S1@g004BQ!tL$4nS1A!tC$!t;&BO1S1CQ1<O2!sk'!t?$DO1S1EQ!t=1!s%_g005SS1Fg005oS1GfVO2g006MS1Hg006iS1IfWg007FS1J!v<-!tp$KO1S1LO1S1MO1S1N!sb$7dS1OQ!sS&!uF&P!s6$!vM$QO2S1R!sP$8AS1S!wV%8[S1TfX!sM$!vM$UO2Q1GO3g009;S1VQ1HQ1GfWO2Q1FfWQ!t[,:!t1%WO1S1XO2O2S1YQ!s%$g009VS1Zg00:ZS1[fQ!tE$;bS1\!sv$If]Q!u+&<<S1]O2!s=%Q1]Q!ud0A!ug&^!t:%_O1S1`O1S1aO2f]O2O2Q!tq+Y!tq%YQ1R!t\%bQ1b!sE,_!sE%_!sE&g00=KS1cQ1[fVQ1Ifb!tH4!v-$dO1S1eO1S1fO1S1gO1S1h!se$>QS1ig00?1S1jg00@6S1kg00A;S1lQ1;Q1]O2S1mO1g00AaS1nQ1jO1O3O4Q!tF%W!ui'!w;$iQ1jQ1kQ!sc$!uS$1Q!sZ+S1o!s]+X!vH-!{z$pO2Q!sF-Yfd!st+f]!sl1q!sL+ZQ1Ife!tJ-g00BAS1r!sY3s!sY+[Q1Iff!vF4!z&&tO1S1uO1S1vO1S1wO2Q!t=-\Q1Ifg!sb$!|`$xO2Q!t%%@!{{/CFS1yQ!vv$DJS1z!#3?$O2S1{g00DjS1|!s9%flQ1Ifl!sw$!tC$}O2O4!u@${Q!sK'!sI&!tY$!sS'!u,+6O1S1~O1S20!u7$21!sh%nQ1{O1S22O3O3faf3!{s$EJS23Q1[fbf4O3Q1ZQ1[f5O2S2!uX'6fo!x33jO2S25!vm/!v-+7Q1Ifp!xi0r!s\&oO2S26!s\88Q1Ifq!uH&!t:1k!yG1!sY+9Q1IfrQ!w7%!t70Q1T!tS$g00FNS27Q1Xfo!|b%JQ!#5n%!s%/WO1!s$'S28!s,%9O2!tF3g00FkS2:Q1[fug00GlS2;g00HnS2<!tH%g00J0O2!u0&tO2S2=fdfcfbfaf`!s=&rO2S2>!s3&qO2S2?!s3&sO2S2@!u;+fo!u#'!zK+2AO1S2BO2S2CO2S2Df9f8f7f[fZfY!ut0qQ!uo%p!uo$!uF%Q2DQ!t-,Ig00KP!sM$J!yL%2EQ2C!uo$2fVfUQ1mfSfRfQfPfOfNfMOOfg!u_+LlO2ffg00NHS2FQ1<O1S2Gf:g00NjS2HQ1[O1O7O3!#:?$!s+Gi203y14pB1120i213y13!s3$1i223y12!s3$2i232m'!s2$3g00P3S2I!{{%!}y4!s+/A!s21!s/%!|6$JO1S2K!xt,O1S2L!s,%M!s<1N!{?$S2OO2Q1S!tC$J!yc1AQ2MO1S2P!s]/QQ2O!||$PMS2RQ11Q2O!sc$!{0$`f0!{[3fO2S2S!#4^/2TO4i241zpB0124f7Q2Qf0O6!sk&_Q2Q!sl3eO2S2U!|L2!vJ+2NQ1pO2S2V!uC9AQ!u;1WQ2VO3Q!u6&V!u6,b!u65gO2S2X!tH1!u-&8Q2W!u--aQ2WQ2T!|m$Pk!#5>1fmQ1IfmQ!#5[;m!#5['mQ!#5>%!#56$S2YfbO2Q1yQ2Yfbfb!wE$R4Q1[fcO2Q!#5J$cfc!uH&<g00S=S2ZQ26g00TES2[Q13!#7&$2\g00TmS2]Q2\Q2Bg00UPS2^!s4%O2O3S2_O2S2`O2S2aQ1<!vn$<f0!|<+VCS2bfp!sU$S2cO2S2dO3i251b!v6$5!vv%fo!uO$S!si$!}]$2bf0!t3%2Q2dO3!vd%!x4$!sI-o!sI&S2eO2g00VaS2f!sB$6O2S2gg00WKS2hfog00X^S2i!t8&ng00YeS2jO1g00ZQS2kQ!s3&[1S2lQ11f1O2S2mg00[OS2nQ11!sE%mS2og00\QS2p!s;']<S2qg00][S2rQ2rg00^;S2sg00^[S2tQ!sQ&Q2qQ!sG$Q!sB$_?S2u!#C?$_jS2v!s1%`MS2w!tt$5O2S2xg00a0S2y!s9$N!w=%zg00aSS2{g00b:!zX$!sF%PO2S2|Q1;O3S2}!yu$b]S2~O7Q2FQ2rO1Q2o!t]7Q!tt9Q!to$!t+'GO2S30g00c=S31Q2xO4Q2~O7S32!t,'g00cdS33!t2U30Q2{!sz/4!tbBxQ31Q2}!sV&O7S35O8O8g00dH!s^,sO2S36g00djf0f2Q2Ig00e\S37g00f<S38O2S39Q1SQ!s9%\f0f2O2Q38O3dg00gH!ur%f!~,$S3:i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!{%$9!sr$HQ1If0!x<$S3;Q1RO2Q1F!t2%!#G%,2!s=$f2!#Fb%!#901129f0fpfHfIO3i2:7__arith!tD$:O2O2O6!|b2Q2g!|c+eO3e!sE5g00ggS3<!s7$`!#;[$!sR02a!s5%g00hMS3=g00i5S3>!#3G$iaS3?Q2\!se$_O3S3@O3S3Ag00jLS3BQ26Q2\!sA$!tk+3AQ2eQ1<eO3g00kVS3CQ1[frQ2<fbQ2?faf`f_f^f]Q26!#6g%nO2S3D!s3&lO2S3Ef\!#>M$fXfWfV!sA&mO2S3FfU!s5&pO2S3GfT!#=v0fLfKfJOOfd!#>b&!#E--!#<71A!sA-vO1O1S3H!#8},3I!s3,O1O2S3JfcQ2GfeQ!#>Z%Q2]Q1D!#@q,!#=L-!tA24!tD7!#:B$AO1S3KO1S3L!tI'!#=K/!s9%N!s95OQ2^Q1DQ3OO2O3S3Pg00lcS3QQ3>!tj$C!tj$^O1S3R!sR$!s7$!sq$2O3!sI-LO1S3S!sI-M!sI'_O4S3TQ2EQ2;g00mOS3U!xY$!s+?g00n<!#B/$3Vg00niS3WQ1<fJO2Q3VO4Q!s5%XO2S3X!s8/]O2S3Y!sr'V!s<&R!s]&S3Z!sP+aO2S3[!tJ1!sV'U!sV+\!s8%Q2dO2!sL3N!sL+]O4!s~+bO2S3^!uP7!s^'V!s^+_!t+&3DO2S3`!sO3P!sO+a!t,+_O2S3b!t#9T!sV+c!s8&ZO2S3d!sN3L!sN&O4S3e!u1$2G!wW=!s\'W!t++f!v3'6O2S3g!sO3Q!sO+hO4S3i!s=&`O2S3j!t&8Q3GO2S3k!s]&l!sX&[O2S3m!t,3M!t,+n!w=,Q2?O2S3o!u7>Q3FO2S3p!yE-Q3E!xE5O!t-+q!w<+^O2S3r!v69S!sV+s!s8&YO2S3t!sN3K!sN+uO4!s$%S3v!#3p5!~='3IO1S3wO1S3x!}k,yO2S3z!#3P1O7Q2IQ1=Q1EO1S3{!tA$EQ3PO2S3|!#F\$3{g00oKS3}Q1[Q3!|Y$|O3dQ2IQ37g010MS3~O2S40!#;H&10mS41Q3PO1Q3~!sR&1=Q1zg011mS42!#Tq$43O1S4!vK$43Q1|Q!s?$Q!~V$O4O2S45!tR%44g012YS46!s{%45O3dg013JS47Q!#V%%14TS48Q10Q2;!zU=!s+%uQ3t!x?&rQ3sO4S49Q!}5,!|o&f0O2S4:Q3q!}_-cO2S4!t/+iQ!zZ,\Q3mQ!yt%S4<!|,E!#40$S4=Q3kQ!#3i$!#3_4o!sK&>!tM&\O2S4?Q!#3B-Q2>O2S4@!t5:`!u_&pQ!~n%bQ!}t%S4AO4feQ3zfdQ2Gff!y+,O2i2;1tpB012;Q3=Q3>Q3GQ3@O3Q2df0O5Q!#<Q&!zI$!yo4!#:A94!s574Q1`!#9[2!#9e,4B!#9e%4!#JO$4Cg015\S4Dg016H!#9D%!#9_'3R!sL%E!#9]&G!#9U&G!#9s'3!tF$tO1S4FO1S4GQ1UQ2^Q!s/$!se%HO4S4I!#9v$!uZ&7!y|%7:S4JQ1;Q2!}9+GO2S4KO3S4L!}L7AQ!}D$4!#<L'S4NO2S4O!#>k5!}i-4PO2S4Qn010!s#$20000S4R!}z8!}r+4CO2S4S!}r'Q!}m&zO2Q4SO3dQ!}]'Q41Q4C!}X/!}@5!ux$!}@%T!}@'Q46!s^%4T!};%7gS4!z'$!}3>!|l7!#NC+q!#E%%O2!|y'4;Q!|P'!zd%f0!zc8<1y!zc$<!we%Q!w`'g0191S4VO3g019VS4WQ1;Q3zQ3?!xT$;Q4HO3S4XO3Q!sB+!t^&EO2S4YO3!w?-101Q4Rg01:;S4ZQ4LQ3yQ4NQ4PQ2EQ4GQ4H!#Uu%4NO2!s1'PO2O9O4!#UO%1GQ11Q!#^D$s!vDS!#48$[O2S4\!vB<!uz04[Q4KO3Q4OQ!yZ3!vh5!#R{&!sa&K!sa$S4]Q3!ys%7!tN%^!yP']f0O3S4_!s3$_!uK&v!#6vE]Q4?!#4=%[Q3_!#6S'eO2S4`!#4i3!#7J$S4a!v&&4KO2S4bQ3Z!#77,fO2S4c!t<7VQ3d!sh&dQ4@Q3cO4S4eQ!#7e'4=Q3rQ3a!#<E$!#7VBm!sr&!#@V'@O2S4gQ3\!tZ+dO2S4h!s`4!sU%=O2S4i!uu&bQ3h!#7i,!xT%uO2S4jO2S4k!sj04>Q3kQ3sO4!y7-fQ3Y!xz$S4l!u7%fh!xq%f1!xe8gQ2Gfi!xe/i2=2K!#Op$=f1!xL+Q38O3!#^-&GO2S4m!#]~&GQ!#Xm$!wP%nO3S4odS4pQ4o!{N&4n!sO$!#>H%;IS4qf0!yV%r!t#$!#]e%1Q1G!#]e$!tD%q!|0$!t<$s!tO%!#]C%V!sH+f1!sn%t!sF&SQ11f2f1O3S4u!#wu%4v!s>&1!zb%w!sd,2f1O2S4x!sd$S4y!sX%Q4y!sX&3f2O3S4z!#zW&1;f!t@%f1n20!vj'1!vk$000i2>1m!uC$>i2?1n!s1$?S4{!u/&4v!vw$>!s+$?S4|f0!uY%!u#%}!vq,1GO3S4~!#_6&1<FQ2=!w/$C!#:d&U!#:d&!#:>$50O2S51O2S52Q!#^t41=OS53Q1Dg01>6S54fu!s`%2O2S55!wJ&!#^y&tQ!#^y1!sa$Q54f0!s\+Q!s\+!#_%0!sQ+t!t/-6O2!y=&!{Z$57Q2hftQ2i!t9&nQ2jO1Q!#^p%Q2mQ!#^\%!#\H:!#[S9!#Z~I!#\h$XO2S58!#[1+59!#]f'35O8Q36Q3:!#Z/$!#Y{$!#Yr$!#Yj$S5:!zJ'H!zv%2S5;Q1Ff0Q!#{2%5<!sE,!w_$=Q1Ff1!#Yp2!ss$>f0fufMO2!#Y`;!vv'Q57!wJ-6!#Yh2!sM/51!sM65!s5'3?Q1D!y3%>VS5?g01?>S5@g01?jS5AQ2=O1g01@RS5B!z$$DQ50O3S5CO3O3S5Dg01A=Q2=Q50!t}-5DQ56!#Yr$!#DB%z!#6C<!s+%ZQ3j!#5\$4`Q4dO4S5E!#6>%iO2S5F!#6>3Y!#6x$5GQ4bQ3_!#8K,jO2S5H!#7W9r!s]&I!#6c/vO2S5JO2S5KQ4=!sp+gO2S5L!sj3!#:M%S5MQ3^!#97$5NO4S5O!#8~Db!sa&P!tM0w!yD%QQ4aO4S5R!tM&hO2S5S!sj4!s_-xO2S5TO2S5U!t#&VQ4;Q3\!#9=3yO2S5WO2S5X!ti94!#S9$Q4iQ3fO4Q!#<,'4fQ3[Q3s!#Pv%5YO4flQ4OfkQ2Gfm!#IU>!#\R1!#\p1!#Ig-fO1O1S5Z!#Ia35[!s95\!#It%5\!#5O$]g01BFS5^Q5@!#Ir21JQ!si$!#\S/20O1S5_!sI-Z!sI&50O4S5`!#I[&!vG45EQ!zJ+5G!w$&55O2!zA'5HQ!xv'!vH&!#IG4!#Il+O2S5a!vg2!#I315]O2S5b!#I314OO2Q5b!#I325]!#I3@!uP$O4O2S5c!#I3-!s^$5c!su$!#SC%Q!#S>Js!y5$!yQ$cQ4fO4S5dQ!}6+5IQ4:!yh$!|d+kO2S5e!sF'RQ!{I+5G!z{'S5!sn$g!|_E!#3<$S5hQ5U!#3?%iQ!#3545!#S_%5jQ4h!#35/!|-&z!}9%k!t595K!uX&k!~}%5LQ!~Q%lO4S5mO4fmQ5aflQ2Gfn!#KU-!#S5&!#6h%Q5?Q5@Q5AQ4jO1Q!#6F$Q55f0O5!#>%'C2Q54Q!#v1%LO1S5nQ2]Q5nQ1pQ2^!s/%!{`%oO2Q1}O2S5pO1S5qQ!#>62!#Q+/!$&n$!|R%rO2S5s!#>4+I!wG$s!#z\%!#9B'pO2Q5s!#92,q!s5&!#92,D9S5t!}F$nQ2\Q5oQ1lQ2\!#C?$5uO5O3S5vg01DaQ5oO1!#8v+vQ5s!#8v/{!wE6!yd2!w{-!#?P+v!#;W'O2!z''5eQ5gO4S5w!}C$!wk:!#4e3!#4h4!s5+9!v],x!#4D4y!#4D&y!wb%zg01Eh!#3{&}!#3s,x!#3s&oO2S5{!#3s/!t|%!uv0!{6-5j!#3y&sO2S5|!#3|'kQ5lO4!uY$!xf5!s%6AQ!#mw$S5}O1S5~O1S60O1S61O1S62O1S63!uS+2S64!{B4!#4S0zO2S65!#4S15aO2Q65!#4S3z!#4SA{!#4S&66!#4S/zO1Q66!#4SWcQ3^!}y%5LQ5M!y5%!vr&P!yj9w!yj&S67O2S68O2!~Z$O4S69!#4x%lO2S6:!wn7I!#3m&S6;!sZ%<!#4xB!#6C$S6=Q5X!#6F$6>Q!#@V2VQ5!#iQ%6?!#6W2!#4x%{!u'%!#a195Q!u}&KQ4aO4Q5SQ5!t:$A!yU$nQ64fmQ2Gfo!#4u5!}g$!#4Z+Q2ZQ4jQ2[Q2\Q!$'V$!|V0AQ3!$2#'S6BO1S6CQ!$'p$6C!|3$6DO2S6EO2S6FQ!#4j32bfv!sP%2S6G!#Kh1u!#Kh22bf0!sT$S6HO2S6IQ!sZ+!$'i3u!s}+J!#K^'4jO2S6KQ2hfuQ2ifuQ5:Q5>f0fvfN!#He=2bQ6K!sv&Q6J!#{G56KQ!#{B$!u`%L!sP46F!s5&!#e,$4jQ!#{6'6DO3S6MO3S6NQ3B!w6$\!s<$!tU+6NQ6J!#6E/|!x^&!z35!yi/6?Q5|!yX'6@Q6AO4S6O!xt9!#yWE4!#6>3!#Cw36B!#60,6!$5$-6Q!s/'R!s<,!s9'!#x]$DQ6S!yL%TQ!#yO14FO1S6!#Ro'JQ!sl$!#yO0KO1S6V!sI-P!sI%S6WQ6DO4S6X!#C}569Q!~@;!}'%6G!#D''!#@<$!v`&!#C}4!#6P0Y!|u4!#6P/6TO2S6Z!#6P164O2Q6Z!#6P26T!#6P@!uP$!#6P$[!#6P-!s^$6[!#6PW\Q4;!#3Q%SQ5GO4S6\!vI-h!#6S8x!#6S']O2S6^O2Q4a!#5w$!#po&mO2S6`!zn65P!#5H+!#DGD!#8=$S6aQ5kQ5MO4S6b!#8C+!sN+6@!sN&cQ5|!#8/%!#6M/|!t}%d!s_05VQ5QQ4dO4Q5FQ!#81&eO4foQ6YfnQ2Gfp!#D66!~>$5JQ6MO3Q6G!#C~/FTS6fQ68Q5!xj$gQ1!#Zc4GZS6hQ2bQ6]!#6j2!s%~!s%d!~V%S6i!~2,j!s,%kO1S6l!~Q3!s$sS6!yl$nfy!x<%o!#9C0!vo$7Q!sK%p!#9O26hf0!#8r%5W!#E:%!sh+!#l9%fx!s\5Q6nf0!sT4I!sI1pfx!ta%q!#:#'!xm%rQ2hfxQ2ifx!#:#'yfQ!#:#1!sX%68O2S6sg01H7S6tQ67!#H4,!t:,sQ6r!t^%qO3S6ueQ6u!#9y'g!s<$eQ3=g01IIS6v!zI&3S6wg01J5S6x!z\'!#9r+wQ6q!#9r/}!|706_Q!~&;!~~/2bfw!#<1%!#I7'S6y!#6O%!|f:!#:1<!#:'44!#:40!s>'20O1S6zO1S6{!y>%|!yQ5}!s95~!#:/&~O2O3S70g01K=S71Q6v!#W$5!si$!#:++!sA0|!#:G3~O1S72!sI&72O2O3O4S73!#W;;!#6w76o!#6Z'Q6`Q!vk2!#:<2!#:?$2O1S74O1S75!ub&2S76!#4}3!#:G/70O2S77!#:G2YO2Q77!#:G270!#:G@!u[$O4O2S78!#:G-!s^$78!#:GW_Q4h!#:G%FQ5IO4S79!zS-=Q4:Q4d!#8F+fnO2S7!vn'!#9'-!#:s12bfx!zs,!#J:%7;!#:9C!#;~%S7<Q6@!#<%$7=!x0,!sN+6!#tW%7>Q5|!#;m&7?!#:</}O2O2S7!#Ic05jQ5U!#Ja$7A!#<-0`!#<-'S7BO4fpQ76foQ2Gfq!#:M86vQ6^Q5WO3Q6o!#:M/KiS7CQ4V!#Iv2!|]$7D!#I_%7D!|0%EO2S7FO!#nX4!sH$S7!#IU'S7H!#J|%4K!sS+Q7Cf0Q!sf$7!#J#0!wS'1IQ1G!sH$O2Q7!#|i$<Q7GO2!sG,4n!sG&S7Ig01M1S7J!s\+!#5$&7I!t1$!#5n&7CQ4K!tH,eQ4Vg01NCO6!#6$$OIS7KQ4V!#I$+7EO3O3S7Lg01P5S7M!vB$\!s>%!t4+LQ7G!#66/~!yC6!zg2!z;/!#>D$!#B6'y!#B6%Q6mO2!#]c$O2!{='7:Q7;O4S7NQ2GQ!xf;!#IXB!#IL1!s%7!#6C%7O!s,%P!#6737Q!s95!#5c$DQ7!$0t$7SQ3QQ7K!#5g,4!$E/$7TO1S7!#I[,!st$!#6:,G!sA-!#IS%Q7EO4S7V!#6:/!u~%!s2&?Q!|L+!|;2!w5%7GO2S7W!|F+!v[$!#IS474!uJ+2S7X!|b4!#620SO2S7Y!#62176O2Q7Y!#623S!#62AV!#62'Z!#62/SO1Q7Z!#62WfQ4!$81%5HQ5P!yZ%!zF&a!zF?z!zF0{!zF'!#f}-oO2S7!$:3&!#5O-!{H22bfy!#T~$7\O2S7]!#:n'O4S7^!#6cB!#8B$S7_Q6d!#8E%`!|\,!sN+7!#Iv%7aQ5|!|?&S7b!#6c/~!#3:$!$+~06?Q5X!#Jw$7d!#8r/4:!#8[%!yC$qQ7XfpQ2Gfr!#6`5!~f$!#6U/Q?Q5s!#YJ64Q!#Ge$S7eO1S7f!#6_&f!|E%gO2S7hO2S7iQ1!#g+6!si%j!},'jO2S7k!#g#17k!#g#2!xG$1I!#Eq&sO2Q7h!xE&7k!#5~,i!s5&!#ia-7KQ5AQ5sO1!#5u&DQ7gO3!#5w$lg01RHQ5sQ7g!#7#-lQ7k!#5q-p+01!}Y+!xf-7bQ!wZ+!wI27W!#<~'m!wL;Q!#t_A4!s8:!s>17e!#4z-nO!#553o!s95p!#5H&!#l4$7qg01SQ!#gP5!sc$!#57,!sA/n!#57&gO3S7r!#570!|+4!{b/7!}x'7kO2S7s!#8u'cQ!vL+!#DN5!#DQ$!u7$tO1S7u!uI+2S7v!{I4!#5G0qO2S7w!#5G2XO2Q7w!#5G3q!#5GAr!#5G'x!#5G/qO1Q7x!#5GV4=Q4c!#5G%eQ5hO4Q!#4Q+<!#5G>{!#Ww&7y!#PN$7zf|O2S7{O2S7|O2Q5M!zG%}!#5V%pO2S7~!w^6!#6X12bfz!#5V$80O2S81!#=g'O4S82!#5VB!#7f$S83Q7@Q5PO4S8!#7l,!sN+7!um%S85Q4:!#7O/!tU%!}3$!uW$86!sb06cQ5kQ5GO4!#7h/7W!#F$&87!yb$rQ7vfqQ2Gfs!#5V6lQ7k!#5V/T=S88Q7]!#<g$89Q!#4{327Q80!#E/$2S8:!#Ty17\!#g?37f!sU'Q!sU+!#g917Q7\!sy+;!#T9'7]O2S8<Q2hQ7\g01UDS8=fyQ6C!$3x2g01VPS8>!$3>%!$4&%!$h@]yQ11!xm&?!$3h%!s^A8?!$hH1!$4,:!$3Z'!t,$Q1F!uE$RO2O2f0!#V\%3!#i]47Q8<!ve+;!#i]3!sE$!vT&G!#8o%!sM/89!s5%g01VnS8@!#]f$WXS8A!x\&4S8Bg01XDS8C!xo'!tS+8BQ8;!#8d2A!z6&!{t5!{R/85Q7s!{A'86Q87O4S8D!zZ9!#VSE!#8v:4!sY4!%2p$8E!#8K,8F!#8^38G!s95H!#8q%8HO2O3S8Ig01YKS8JQ8A!#8\%!#ie-!si$!#8w+!sA0F!sA0!#Gf-!tg$!#V\$8K!#V\57}Q!#4W@8:!#4B,Q2GQ!vt&!#GE5!#8|-8L!~o4!#8|/8IO2S8M!#8|2vO2Q8M!#8|28I!#8|@!uP$O4O2S8N!#8|-!s^$8N!#8|WaQ5L!#8|$6:Q6=O4!vF-_!#8|>|!#GE/}O2S8OO2S8PO2Q5G!#65$Q!#8v%qO2S8R!{667<!#7Q+!#VkD!#8-&SQ7cQ5hO4S8T!#:{+!sN+86!sN&UQ7s!#:R%!#8V2A!#5u$V!sb07>Q6@Q5I!#\U$!s:%6aQ7W!#Gs&8WO4S8XO4fsQ8LfrQ2Gft!#8Y5!~q$Q8AQ81!~l$Q8:!#ya,88Q7|!#@@$8YQ!#8b7OQ7jO2S8ZO2S8[!#8e2{!#8e8!sX$\O2Q!sX+!#8h4{!sM$O2S8]!#8h+|O2S8^Q2hQ7{g01Z7S8_Q7zf|Q8=Q7yQ6m!$Ek3!#8lsmO2S8`!#8lH`!#8lTm!#8l%m!#8l1S8aO3Q2if|!#hh'}fU!#hh,4!#947^!ve&Q8]!#946^!vx'k!#94&!sM-8Y!s5&!y<+!x|%4S8bQ8C!y2'!#8}+bQ8]!#8}2B!zw08QQ!|m;!#Be/7Q2bf{!#;r$!#;E$!#R0'O4S8cQ2GQ!{E;!#9DB4!#9D<!#9G'!$cO'S8d!#8w4e!s95f!#92&!#P$$8gQ!#9,-!#Jc-!sd$!#hf8!t:$!#KA81_!#9,+h!#9,/!v'%!w'0!#3r,8U!#9,&[!#G='Q8VQ8WO4!v]$!#9,2!#90$tO1S8!#s?'O2S8j!#3K3!#950gO2S8k!#9518LO2Q8k!#953g!#95Ah!#95'l!#95/gO1Q8l!#95WdQ5S!#95%`Q6aO4!zG-3!#95>}!#95/~O2S8m!s6$5I!#7V+frO2S8n!wG6!#::1!{@%|!{@2!w^%O4S8o!#9QA!#;J%S8pQ86Q6=O4S8q!#;P+!sN+8V!sN&rQ4:!#;,%!#9Q2BO2S8sO2S8t!se07aQ6d!#L,%u!}Z07W!};&S8v!yV$tQ8jfsQ2Gfu!#9T?PQ7kO4Q8[!#K=/[>Q8[!$Xn0JQ3LO1S8w!{a&8w!|^%xO2S8yO2S8zQ!#:#3!$Xq&\GS8{Q3<Q1DQ2bQ27Q8m!#9d%|!#7_%}O2!sz%2O2S8~!#z148Z!sP%90Q!$YD7!t/'f0!sp-Q!sp+!$YL6!tb+9!sZ/S91!#:w'8[O2S92Q6tQ8Z!#y=3!sl3!sc$3!tK,91O!$VM78{Q93Q8y!sM68z!s5&!#\$,g01\gS94Q5AQ8[O1Q!$V>'8xO3S95O3O3S96g01]SQ8[Q8x!#8K,96Q91!#8K2C!{w'!{=4!zs/8r!|108|O2S97!#B|+98Q8tQ!z0=!#\CEA!sA14Q!#8f4!%/d&O1O1S99!#8,/9!%Wy$9;O!#8G29<!#8G%9<!zg$9=Q5^Q94!#Ip5!sd$!#8+8!t=$!se$>Q8xO4S9?!#820!v^-!v+%!s>&u!#<158~!#;r,!vP$!#822AQ!#8&/9@!}y4!#8&/9=O2S9A!#8&2jO2Q9A!#8&29=!#8&@!uP$O4O2S9B!#8&-!s^$9B!#8&WfQ5F!#8&$7:Q7<O4Q!#71+S!#8&>~!#8&-!#Yl%S9!$>T$5P!#8,,sO2S9D!zz73!#8,5}!#8,2G!#8,%9E!#8,B!#:B$S9FQ8VQ6aO4S9G!#:H+!sN+8!$p`%9H!tM39C!#5H$9IO2S9J!#:F'S9K!#8N2CO2S9LO2S9M!t-085Q7@!#K}$9N!#:h/4:!#:I'O4fuQ9@ftQ2Gfv!#zf6!#hb,!#3[$97O1Q!#3M$Q8~!#8X/^\S9OQ97Q2fQ13!$}j$9PQ2]Q9PQ!#8[$!s/$!|3%QO2S9RO2S9!#5J$!#8[/8{Q2bQ9I!#7m%T!s\$S9UO2S9V!#8>18}!#8328{f0!#6X%Q!sU+!#7{08{Q8}!sJ&S9W!#7k'97O2S9XQ6tQ8|!#7k38{Q9X!t$+W!#7X2!sE%9R!sE49S!s5&3=Q94Q97Q5BQ9P!t?$QO3S9YO3S9Zg01_dS9[Q97Q9Q!#7>-ZQ9W!#7>2!{0'!zN/9KQ!xv+!xe2!yy/!#:'2T!#:q,!#eO+9\!y8;!#Hl<!#HZ,!#6n&]!#6n4^!#6n&^!xz%_g01`nS9`!#6s+!#6X/]!#6s%9>Q9QO4S9a!#6X/!}H5!|~/!|m+9V!#Cw+9MQ!uU+!#6X2!#9g,60O1S9bO1S9cO1S9d!#6p-e!|F4!#6p0_O2S9f!#6p19@O2Q9f!#6p3_!#6pAa!#6p'g!#6p/_O1Q9g!#6pV5MQ5H!#6p%[Q7_O4Q!#5t+p!#6p=!#s]$!#6s1AO2S9h!yU%!$|:,ftO2S9i!w]6!#7{1!#6s$~!#6s2I!#6s&j!#6sB!#93$S9kQ8tQ7<O4S9l!#99+!sN+9M!sN&mQ4:!#8n/!#6R+!#iD$9!sb18UQ7c!#]J1!#9/1!|e2!#F<$9hQ7j!vG&S9o!|x+S9pO2S9q!#AY,r!zO$vQ9efuQ2Gfw!#786!#3H$JQ9YO3Q9V!#7$/aZS9sQ9VQ2fQ!#6x'!#@M$!s/$!||%!wY$uO2S9vQ!#6x354Q8{Q9o!#6p%w!s\$S9xO2S9y!#6x19U!#H,34f0!t6%2Q!sU+!#Gu14Q9U!sJ&S9z!#6x+VO2S9{Q2hQ9Ug01bbS9|Q9TQ8wQ8=!#8Z$Q8aO3!#[dC!#[MK!wO$!#[J%!#Zs;HQ1G!sP$!#lQ'!#ZC454Q9{!un+z!#I@3!sE$9u!sE49v!s5&3=Q5@Q9V!#8f,tO3S9}O3S9~g01clS:0Q9VQ9t!#8f-~Q9z!#8f2E!|{'!|A4!{w/9m!zy09wO2S:1!#Ai+9nQ!zN=!#8NG!#H{2!s>47TO1S:2O1S:!$TO%S:4!#8{3:5!s956!#96%:6!{8$:7Q9`!$t1+!#91-!sd$!#H~8!t:$!se$8Q9tO4S:9!#9L0!v^I9y!vS9!#9L2AQ!#94/::!~B4!#94/:7O2S:;!#942eO2Q:;!#942:7!#94@!uP$O4O2S:<!#94-!s^$:<!#94WGQ5e!#94%~Q83O4Q!#85+F!#94AA!#942BO2S:=!s9%!$U`,fuO2S:>!wE6!#:?127Q2b!#:6$!#97'S:?O2S:@!we+O4S:A!#9=B!#;X$S:BQ9MQ7_O4S:C!#;^+!sN+9n!sN&DQ4:!#;8/!#9=+EO2S:!s'$!$ul08rQ86!#]U2S!#9@D:=!#9@,:G!#9@+:HO2S:I!#JE+:J!zC$wQ::fvQ2Gfx!#9@85@Q:1Q9}O3Q9y!#mJ,6fQ9yQ9qO2S:!$D:+!#8r'!x?&4Q8{Q:!#5s$!#8u$:L!tk&MQ2bQ:H!s4$!tq%N!#ZD49x!sT&OQ!$UO<:I!#>I%!sh+4!sh-p!sh&P!sh5Q:M!$U[%!s`/!$U[0:OQ:P!tn%Q!#:#+!um$RQ6tQ9pO1!$UB'9yO2S:S!s>$x!$U=6:SQ:!#Ir$:QO3S:TeQ:T!#89&:K!s<$e!$IQ%!v}%3S:UQ6x!w3'!sy+:UQ:Q!#7~2!y['!{&5!z`/:D!y_0:LO2S:V!#Bt+:FQ!y4=!#k<T!s2$!#7\6W!s95X!#7\&X!#6u$YQ!$Te-!#7A/W!#7\%:8!#Yz2!#@S$O4S:Z!#7T/!v4J:N!v%9!#7T2!#7W$cO1S:[O!#7\,\!|^4!#7\0YO2S:]!#7\1::O2Q:]!#7\3Y!#7\AZ!#7\'^!#7\/YO1Q:^!#7\WIQ6:!#7\$8RQ8SO4Q!#6]+k!#7\AB!$6p&:_!},&`!#W$&:aO2S:bO2Q6!$42$:!%b\&vO2S:d!wY6!#8s1!#7h'A!#7h-eO2S:f!wy+O4S:g!#7hB!#:4$S:hQ9nQ8!yA$i!#::+!sN+:!#JO%:jQ4:!#9l/!#7h+!$Qj$:!%,r09HQ8V!#]82p!#7eEa!#7e-l!#7e,!#nI%P!uW%n!zQ$xQ:\fwQ2Gfy!#7b86vQ:VQ:IO3Q:N!#7b,9OQ:@!#Iw/1!#Iw&!x,$3S:oO2S:pO2S:!%-65!#Yq$:e!#zd%!x`&r!#7e4:?!uA&s!#Yv7!#=x%!s`+!#Yv3:s!t++t!#6{':@O2S:uQ6tQ:?!#Yv6:!%F{&Q:t!#Yv5:uQ:p!sE4:q!s5&!#MT$:@!#H6+:oO3S:vO3S:wQ9[Q:@Q:o!#71-wQ:t!#712!z?'!zK5!z%/:j!|_7!#;|$l!#;|-!#;N&y!vu$m!s4&zO2S:{O2S:|!#AM+:kQ:nO4S:}!y:9!#HhBA!#7h0!s55A!&>t$:~O1O1S;0O1S;1!#7r3;2!s953!#8,%;3!y|$;4Q!#Zn-!$5p-!sd$!$638!t:$2O3Q:oO4S;5!$5s5:cQ!#3W@:r!#37,Q2GQ!vK&!#822AQ!#8&/;6!|~4!#8&/;4O2S;!$eF2:\O2Q;!$eF3;4!#8&@!uP$O!sx$!$eF/!s^$;!$eFW5PQ6!$V:%8nQ8pO4S;9!vI-B!#8,AC!#Hc2DO2S;:O2S;;O2Q7<O4O4S;!#n`%fwO2S;=!{]69k!#6O+!$5|C!#:+%S;>Q:FQ8SO4S;?!#:2+!sN+:!%0K%;@!|b<!#6d$;:!#6d,;A!|u,!#4~$!uj+!#7C';A!#70+;B!#F0%S;CO2S;D!#:o'!#8h2GO2S;EO2S;!#IR09mQ8t!#_31!#;01;!&&P$!#:p';GO4fyQ;6fxQ2Gfz!#[;;:fQ:vO3Q:r!#[;/e6S;HQ:bQ:|O2S;!#6c$S!#|I6f>S;JQ;:Q;!$jZ%S;K!#7~1:aQ!#{x7;J!#H`';!#`'%O2Q!se+!#Hb&:{!se;Q;:!#H]$!s]2I!sQ6:aQ:!$]X%S;L!#8j+!uV$MQ2hQ:{Q8_Q:yQ:zQ8=Q:x!#[c'8=!#6@$!s4$!#ZI%!se&bO2S;N!se$a!se$!#@M$!sY$_!sg+2i!s<%!$6_%!{o$f[!$6b?!uZ,NQ;M!u['LO3S;OeQ;O!#9}&;I!s<$!#}G2f[S;PQ5AQ:bO1!s-$|O1O3O3S;Qg01gGS;R!xN'!tH+;QQ;L!#:62!%9j0;<Q!}W;!zN/!|I+!#B^$B!#B^,;S!|V&T!~z$S;!s'$V!#:,'S;W!~@%!{&;Q!#}l;!#:#7!#\%@!s;%:!#9f&XO1S;Y!#9v+ZO1S;[!#:64\!s95]!#:I&]!#:I$^g01hOS;_Q;P!#:3%!$79-!si$!$7T8!t?$!#\N8!tj$!t,$`O4S;a!$y<;!#7L7;K!#6r'Q;=Q!w/2!#:i2!#Kx'bO1S;!s'$c!ug+2S;d!#3b3!#:y0^O2S;e!#:y1;6O2Q;e!#:y3^!#:yA!#ni';f!#:y/^O1Q;f!#:yWhQ7!#K}%9DQ9FO4S;g!{C-hQ4:Q7!%\9-xO2S;!%l&&!#9H-!#;M1!{c2C!{c,!#F~+S;iO2S;j!#LL+;k!#:wD!$[M%;lQ:k!#<|%m!xV,!sN+;!#KM%;n!#:wA!#=G4D!#=G2EO2S;o!#;F-p!#;FEp!#;F,q!#;F'!%--$!z?&!#;C1HO2S;sO2S;!$9&0:DQ9M!#aB2!#3s0;qO!#`s+S;uO4S;vO4fzQ;dfyQ2Gf{!$#mA!#6%$;;!#6%$;D!#6%$Q;K!#Lr,;HQ8sQ;VO2S;wQ!#;V8Q;J!x`%;i!uh%!yI$!#oI1!#5g$!#;XCj!#;X+y!#;X1;U!se;!tL$!#;Z+y!#;Z?!tW%;U!#;\&!#pF+!u\%{Q2hQ;UQ9|Q;TQ1UQ8=Q;S!#pAt!{v%|!#pDH!sS%}!#pG1!$;4%!yV$~Q2h!uQ%!#<e$B!#<e-CfZO!%jsB;JQ;~Q;!$uF&;zO3S<0eQ<0!#<c'w!s<$e!y[68s!y[&V!#<^%<1Q;R!yQ'!t>+<1Q;!#pt3I!~U6!#4B13W!t|7oQ!|j%!|n%!#4b$;hQ;kO4S<2Q2GQ!{w;!#<;B!#`+4!s;/!s+-;XO1S<!%FS+1S<!#`P4<!#q-4<!#q-&<!#q-$<7Q!#;y-!#;C-<!#q-0!%I5-<4!#Od;!tb$!#`m$<8!#;v/<!$bG3!#6L-!#6;';y!#;|,tQ;uO4!vj$!#;v2AQ!#;f/<9!#4&3!#;f/<7O2S<:!#;f2dO2Q<:!#;f2<!#qCA!uP$O4O2S<;!#;f-!s^$<;!#;fV6=Q7!%fI%9iQ9k!yi%!v:&>!zG9!#9F4E!#9F2FO2S<<!#:&5<<!#9[,<=!#9[D<=!#9[+<>!#9[%!{l+83!#=P,yO2S<?!xS6!|`2!#=P1D!#=P7<@O!#:e+O4S<!#r^B!#?M%S<BQ;F!#?P$<C!~4,!sN+;!$<j%<D!#?a2!#;m+I!ue%E!sb0:jQ9n!#eP1!#?z1<>!wL%!#?R$<F!{&${Q<9fzQ2Gf|!#;gG9L!#52%j!#;g&!#r?-9sQ;y!#a[0!|&$:2O1S<GO1S<H!#ak%<!$j#$<IO2S<JO2S<!#rp554!xc,!#:K$DQ!wB%S<!#rr$!sn$S<MO2S<!#rj5;!#^B%<!#rj354f0!tS%2Q<N!$,%:<O!sJ&S<P!#;a+!yb$QQ6tQ;!#qh454Q<Q!t$+P!$';5<QQ<J!sE4<K!s5&!#v?$;y!#b'+<IO3S<RO3S<SQ:0Q;yQ<I!#9@-SQ<P!#9@2J!xt&!zZ5!z8/<!#r60<LO2S<T!#99+<EQ!y@=!#aLB!#N3=!s>-!y-%U!#8]+V!#8p4!#rU4<!#rU&<!#rU$<Y!$'3;<W!#Mc;!t:$2O3Q<IO4S<!#rZ0!vXJ<N!vM9!#8k2!#8n$bO1S<!#aV-<\!}64!#8s0YO2S<!#rZ2<9O2Q<!#rZ3<!#rZA<!#rZ'<!#rZ/!s^$<!#rZW6aQ7~!#8s$:>Q:BO4Q!#6f+l!#8sJF!#8s2GO2S<_!#8s6_!#8s-`!#8sE`!#8s,a!#8s3S!#8s,zO2S<b!x[6!#;41!#8s1E!#8s8cO2S<d!y3+O4S<e!#8vB!%lc%<fQ;tQ9kO4S<g!#<c+!sN+<E!sN&hQ4:!#;//!#8v+J!uh%!#tP0;@Q:FQ8pO4!#;H;<a!#:{,S<j!{5$|Q<\f{Q2Gf}!$'z;<TQ<RO3Q<!#s>1<N!#8a2:3O1S<k!#8Y&k!}x%lO2S<!xD$nQ1!#sF8!#8_4EQ<c!yO+!#8\%o!s3&kO2S<pO2S<q!#8i4<M!yY&rQ!#sn6!tc$2Q!s`+!#sn3<r!sJ&S<s!#8i'<NO2S<tQ6tQ<M!#sn6<t!t$+s!#sn5<tQ<m!sE4<n!s5&!#f/$<N!#8i,lO3S<uO3S<vQ9[Q<NQ<l!#8i-vQ<s!#8i2K!{H'!zM4!z'/<!y,2oO2S<w!#B6+<iQ!y3=!#8iWA!s>3:!#Jk/!%|R4<y!s95z!#8f&z!yl%{Q!$N~:!sd$!#8f9!%}%&<lO4S<|!#8f0!vUI<q!vJ9!#8f2AQ!#8^0}!|v4!#8^0{O2S<~!#8^2\O2Q<~!#8^3{!#8^A|!#8^&=0!#8^/{O1Q=0!#8^V7<Q8R!#8^%dQ:hO4Q!#6Q+B!#8^JG!#8^2HO2S=1!#8^5=1!#8^,=2!#8^D=2!#8^+=3!#8^3pO4O4S=!#8a&{O2S=5!xV6!#:z1!#8a1F!#8a7=6O2S=7!y-+O4S=8!#8aB!#<K$S=9Q<EQ:BO4S=:!#<Q+!sN+<!&O\$S=;Q4:!#:u/!#8a+KO2S=<O2S=!#K@0;nQ:kQ9F!#g;$!s:&!#;90=3!#8d$_!u+%>!{3$}Q<}f|Q2Gf~!#se;<wQ<uO3Q<q!#se/i;S=?Q<qQ<dO2S=!'<>$!#8@/1I!#8C;FQ=6!#8C0!#8@,=A!sD$S=BO2S=C!#8H&S=D!#:1%!t,+<p!#7]&!tR$E!y%%FQ!sP8!#9]$S=G!sE$IQ1<Q=G!|B%!s1$Q=GO3eQ=Fg01jBS=HQ<cQ<p!#72$!sn'!t=&qO2Q!t='IQ7JQ<p!s6%!#7]&=I!su&!s5&@!s5&3=Q7K!vT&3S=Jg01kVS=!s9'!sg-JQ=G!#8F2!&EP&!z25!yh/=;!xg1AO2S=L!#Aa+==Q!xm=!#8F<!#\;C!s>-4!%;[,S=!&y$4=!&y$4=!&y$&=!&y$$=PQ71!%[},!#8',=N!#8F;=M!#\386!$4Q$=QO4S=R!#8\/!vkJ=C!v`&S=S!vc/S=Tf}!#8b3!v315~O1S=UO1S=VO1S=WO1S=X!us+2S=Y!}<4!#9&/=PO2S=!%~{2<}O2Q=!%~{3=P!#9&@!uv$!#9&$!%~{/!s^$=!%~{W7_Q8!$L$$Q;=Q;>O4Q!#6r+f!#9&JH!#9&2IO2S=\!#9&6\!#9&-]!#9&E]!#9&,^!#9&29F!x8%!&$@&|O2S=`!x|6<!#s+?G!#9&8!#H]$!}3%O4S=b!#9#A!#<l%S=cQ<iQ:hO4S=d!#<r+!sN+==!sN&eQ4:!#;>%!#9#2L!uh%f!sb0<DQ;F!#aE2!#;T0=^!u'%3!u%%gO4O4f~Q=Yf}Q2Gp+01@!#9#87KQ=LQ=7O3Q=Cf0!&rc&!#4l$!|9$!{R4!#3y9!#3d:!#Ee:g!#3S-h!#3f4i!s95j!#3y&j!~|%kg01l_S=lg01mKS=mQ3!$JG&1w!#3k,i!#}X%=n!sD'P!sD-h!#41+2\Q1hQ!%`f$1h!sZ%oO5S=p!#41A!s>&9Q!#a]+!&U?/Q2NO2S=q!&~6&=r!#Te$!#4J-S=sO4S=t!#4M5AQ!#4,0u!#4,3S=v!#400kO2S=!%[72=YO2Q=!%[73=k!#40Ap!#40'!%[7/!s^$=x!&s9$n7S=yQ1[!tb'f~!&q<%=<!%qR+=oO3O3S=zg01oHS={Q!s%7g01ogS=|!xd%}O1S=~O1S>0O1S>1O1S>2!sA$>3Q2kQ1?O1S>4g020FS>5Q1;g020oS>6!s1%1MS>7f0O1O4i2@2bs!{d$@S>8Q=qQ!#63%zg022MS>9Q1@O2S>:Q1|Q!s4$g0236S>;g023_S><!yM$<Q=nf0!xe'!#3$3!~^/=e!xw0!#BD=GQ!#4&%!#BD5!sA$S>=O2S>>!#G]%S>?O4Q=fQ!~N%O5!w9,YQ4YO3!~[$O5!~]$O4O2i2A1x!ut$A!#8x%=vO2S>@g024OS>A!%u^$1I!#Qk$1hO2S>B!'KU+=qO1S>C!'KN+Q=|Q=qQ=zfWQ2!'+=$jO1!uf$jQ>CO2O2g025`S>DQ=zQ>BQ1IQ>Bg026oS>EQ!xQ$2g027OS>F!vL$z!#CC2=<O2!}C%!%y@&>B!sZ%mS>GQ=<Q2\!yn$Q7J!u-,O6g0298S>H!s:'Q1hQ=|!tu$1!sI%5O5O:g02:@S>IQ>@O1O;!#5U/tf}Q!|z4!#5UBA!#5R,!#BY7AQ1!$g$'S>J!#5=3>K!s95L!#5P%>LO2O3S>MQ=lQ!#5F-!#v}-!sg$!sM$N!#5d5!t@$!#5F,U!#5F&!#BQ$>OO5S>P!$4T5=!#>c-!#NW0:F!#Mw'Q2GQ=sO4!#BC8AQ=WO1S>!%y}+2S>R!#4|4>S!#4|/>MO2S>T!#4|2uO2Q>T!#4|2>M!#4|@!uS$O4O2S>U!#4|-!s^$>UO3dQ!#4w9q!#4w+>OO3S>VO3S>WQ>3Q>8Q:E!#3S%!#3C,Q>;Q!#39'>N!#39=!s>&cQ<iQ=rO4S>XQ<bQ!~A/S>Y!~D1u!~D8!~?0>SO2S>ZQ!~:'!'W~-:EO1S>[!~,1:EQ>WfN!~,6[!}9$>DQ>W!sm$IQ2QQ!}{+Q!}v%>W!}v4qO2S>!yv&!}y'2OO2Q>GQ=qQ2\!vk$Q7JQ!'[X%!}r$;IS>]Q2QQ=|Q4mO3O5O:Q>IQ>Z!}]$!#cs'=C!#cs0P!#ck%1P!{5%^O2S>_O2S>`Q1!#ck8>=!#D,%PO2S>aO2S>b!#cF4=!$J3$S>c!#cF7!t>$2Q!s`+!#cF3>c!sJ&S>d!#cF'=CO2S>eQ6tQ=B!#cF6>e!t$+d!#cF5>eQ>_!sE4>`!s5&!#Uh$=C!#cF+>^O3S>fO3S>gQ9[Q=CQ>^!#Q~,>gQ>d!#Q~2!%8a0=_Q!#H;::k!#G^+>hQ2GQ>YO4f~Q>R!#E_4!#c9\2KO1S>!#DO4>j!s95k!#68&!#ik$>l!#b};!sd$!#Q]8>!#Dp%Q>^O4S>m!#5t/!u_%!v@/!}q%!#>=1>b!#^+'!#=J+f~!#Cr5!#5t0n!#I96!#5t0lO2S>o!#5t1>RO2Q>o!#5t3l!#5tAm!#5t'p!#5t/lO1Q>p!#P|V83Q9D!#P|%hQ;lO4!yW-9!#P|JI!#P|2JO2S>q!#P|5>q!#P|,>r!#P|D>r!#P|+>s!#P|3k!#Nh+f}O2S>!$@}&!#Cm-<fQ;!#rG$!{d%u!#PDB!$y0%>vQ==!#8@%w!#<O+!sN+=f!sN&xQ4:!#RX%!#PD2M!u0%y!sb0<hQ;t!#xn1!#Rn1>sO!#RI&S>zO4S>{O4O!%7?%>nf~!z7&A!#bK;>>Q>fO3Q>b!#t1,=?Q;E!{V$S>|Q!#6s3!#E5$H!wv&!#G6=H!#T_2H!#T_7>}O!#G[:>!wu$~!xx%?!#7K$S?1!vM$?2!#c0'?3!#b^1p+0!'5+'!u>$?4!sZ%5Q!sR:>a!sG%6!sG$IQ1<Q?6!#c4'?6Q?6O3eQ?5Q=HQ>a!s[$!#c16;EO2Q!t<'7!#FQ%G!s8%!#7J&?7!st&!#7Y%|!s5&!#T}$!wA%3S?8Q=!s4'!sb-8Q?6!#8-2N!y5&!zs5!zQ/>x!yS0?1O2S?9!#Z,+?:Q>yQ!yYC!#c7EAQ!&L,$S?!%Sj4?!%Sj&?!%Sj$?=!#bU/!$?G-?!%Sj0!sA/5}!#899}O!$?]$?>!#810!v7-!u]%!|x2!v7%?2O2!}$+>z!~i%!v%%!#842!#G5'VO1S??O1S?@!#8D,?A!}37!#8D/?=O2S?B!#8D2nO2Q?B!#8D2?!%T8A!uf$O4O2S?C!#8D-!s^$?C!#8DWSQ9!'@g%<?Q<BO4Q!#67+c!#8DJJ!#8D2KO2S?D!#8D5?D!#8D,?E!#8DD?E!#8D+?F!#8D2:B!#8D,~O2S?!|$2vQ=!#di2=9Q;t!{u&O4S?H!#8RA!#;\%S?IQ=f!#8R$?J!#;b+!sN+>y!sN&!%Te/!#6?DI!#6?2I!#6?7?L!#6?;?L!sP+PO2S?MO2S?N!#;['S?O!#:&2N!vn%P!u:0!#uz$!#z:1!#h60?!&O`$8pO4S?Q!|I,AQ?A!|Q%!{u%B!#cN;;sQ?9O3Q?2!$@p0?9!$@p3!++1'?R!#JM%?!&L'$?SO2S?TO2S?!ts$!#:X054Q?M!sQ$S?VO2S?W!#JE1?1!$@E7!t'$2Q!sU+!$@E3?1!sJ&S?X!#J:'?9O2S?YQ2hQ?1Q9|Q?0Q1PQ8=Q>~!$U$o!$TuJ!xp$Z!%y{'?[!$iz64Q?Y!ug+X!$B+5?YQ?T!sE4?U!s5&!$4I$?9!#Ky+?SO3S?\O3S?]Q:0Q?9Q?S!#:q-]Q?X!#:q2O!y|&!}:/?OQ!zV5!zB/!#=c$IQ!{M%^O2S?_O2!zv+?QO4S?`!zXD!#LGW!s>-!#w4$S?aO1S?b!#;I4c!s95d!#;\&d!{,%e!$B;;!sd$!#LT8!t:$2O3Q?SO4S?f!#;I/!#4{4!#4Y-!#4H'?W!#GX+?PQ!vL/!#;I2AQ!#;90g!~E:!#;<0eO2S?h!#;<1?AO2Q?h!#;<3e!#;<Af!#;<'i!#;</eO1Q?i!#;<WpQ:>!#;<%bQ<fO4Q!#9/'>v!#;<JK!#;<2LO2S?j!#;<6j!#;<-k!#;<Ek!#;<,l!#;<3!%EX,p!%iz%?m!xe1IQ=f!#O+2cQ<E!xe&O4S?n!#;?B!$/b%?oQ>y!#;?%p!#>]+!sN+?P!sN&qQ4:!#=%/!#9g+OO2S?rO2S?s!se0!#k>3p+01J!#;{DJ!#;{2J!#;{8t!#;{<t!#;{0uO2S?vO2S?wO2!#>q4!#;L/l!s|$9FO4S?xO4S?y!|O'BQ!|0%A!|0&C!#;O85@Q?NQ?\O3Q?W!$j&0?_!}U$S?!%{}:Q;JQ2bQ?v!ye&!v@'?u!#;;%|!yF-S?}!#^c4?!#}B$S?~Q!$jLB!ug&|O2S@0!z?+!s{+!%Hm,?V!s{%@1!s{;Q?{!$j`'!sh/!%#<6?~Q@1!u9&@2!#<\+WO2S@3Q6tQ?V!%H},?_O2S@4!s>$^!%|}9;JQ@4Q@3!tP&@2O3S@5eQ@5!#:}'z!s<$!$hL6?_!$Z@$?W!$hL%@6Q;R!ws'!t>+@6Q@2!#;+2!#:l&!}#5!|]/?q!yz&@0!#FW'S@7Q?sQ!yuF!#:l6!#}m7!#:f14Q;ZO1S@8!#:L3@9!s95:!#:_%@:O!v\$;!$gy/!#Nz-@9!#O=;!t:$2O3Q;`O4S@<!#:_0!vB-!us%!#347?}!}Z-?x!#E_+B!#:_3!#:b$?O1S@=!u@,>O2S@?!}`:!#:j/@;O2S@@!#:j2gO2Q@@!#:j2@;!#:j@!ud$O4O2S@A!#:j-!s^$@A!#:jV9FQ:!&tq$Q=5Q=9O4Q!#8Z'?I!#:jJL!#:j2MO2S@B!#:j5@B!#:j,@C!#:jD@C!#:j+@D!#4J-@EO2S@F!x9&O4S@G!#:s+AO2S@!%/J0!#:#$<BO4S@I!|H,>vQ<i!|@&O4S@J!#:vA!#>9%S@KQ?P!#:v$@LQ!#PH13V!z;$!sN$M!vd14!#:=DK!#:=2K!#:=7@NO!#:=:@N!#:=/@O!#8'$@!#m}$!#>@$S@Q!#<V2!sR$!sO$!']$0!#bw$!#>N3!uN/@!&Vs$9kO4S@T!|a,CQ!|7%B!|7&D!#:q6!#6/4w!#6/$@0!$iI%?}!$F$-2<QQ@?!vX$[Q!'S@+!}l-!'3u&S@UO1S@VQ!'SZ$@V!#4%$WO!'SZ%@XO2S@!&Ks5!~a2!#5V2!s/$!%Fx$!s$7S@ZO2S@!&LO'S@\!$F=2@XQ@!$ll$@\!#:d%@[O2!sG0!#:=$@?!{X']Q=HQ@>Q@X!#9+-]Q@[!#M|+@Y!s5&!#y7$@?!v}-!'Tp,@WQ!'Te$O3S@^g02=ZQ@?Q@!#:-/^Q@[!#:-2Q!xn&!|7/@QQ!yH5!#3B7!{_$!{9%@O!~T-@P!~9-O2!z&+@TO4S@_!ydD!#:`3!#N69!s8%@U!wq/!+,\3S@a!#:I&a!yF%bg02>c!#Mf5!sc$2O3!vW$S@c!#:,/!#3R4!#30-!~w+@[O2S@d!#Hg&@SQ@_O4S@eO4S@f!um%!zS3AQ!#:-+O2S@g!|r:!#:'0bO2S@!#Mo2@?O2Q@!#Mo3@b!#:'Ac!#:''!#Mo/!s^$@!#MoW9kQ;!$A7$Q=`Q=cO4S@jQ!#7m'?o!#:-JM!#:-2NO2S@k!#:-6k!#:--l!#:-E!%Z+,@m!#:-/nO2S@o!z{&O4S@p!#:-+BO2S@q!xz1KQ?PQ<fO4S@r!y,,?IQ==!xz&!%91C!#=R%S@sQ?s!#:'%tQ!#O413V!}T$!sN$uQ4:!#;v%!#8K2QO2S@vO2S@w!se0!#bp1!~%5L!#:pDL!#:p2L!#:p8x!#:p<x!#:p0y!wi/4Q@yQ?R!s9&!#3K'!#h_0!#TI1@!$fR$!#GQ&z!#3i&DQ!|[%C!|[&E!#:O5@^Q@[!$G00QQ!}a'!}B:!#[xBA!s+4!#4h6!sS/!$wF,@{!#4l-!'@n4@!'@n4@!'@n&@!'@n$A0!'1J3A!'SW$A1O1SA2!#5K,!#pi:JQ@!'@y,!'%M$@{O1SA3Q!$98$A!%[8$A4O4SA!%ZQ6@G!~O,!#C,-!{1+!x2/!#5f-1!$+t4!$J]%SA6!ur2A7O2SA8!$H8&A9!#D1-Q2GQ@e!#9f&!#>L5!t@'=UO1SA:O1SA;O1SA<!t0+2SA=p!#77EA0O2SA>!#772gO2QA>!#772A!'B6AA!%[n'A?!#77-!s^$A?!#77D@pQ!#4Q'!#4@-!wA+4!%/X%A@!#4Q>!#4/-@uQ@d!#3v&@wQ@zO4SAA!|x'!vD%!|x?!#le$@[!$<D+A4O3O3SABQA8!$9G%A!#Nv'!#|Q&@[O2!z&%!#B/-Z!s9'7MQ@[!zM$4!$9L$!sA'6!#mk-@F!#mk34Q1vO1SACO1SAD!#mn%A!'A5$AEO2SAFO2SAGQ1!%/]8@n!#9`$AH!s\$SAIO2SAJ!#Y[4@E!sO&K!#n+7!tA$2Q!s`+!#n+3AK!sJ&SA!%Xd+@!tk$MQ6tQ@E!%/K6AM!t$+L!#lE5AMQAF!sE4AG!s5&!#]0$@F!#lE+AEO3SANO3SAOQ:0Q@FQA!$e%-AOQA!%W@3R!zSHA9!zB,SAP!zE%!ypD!#7'E!#7-7!s>1AC!#3R-!'@}4A!'ce4A!'ce&A!'ce$AT!#l+/!%U~-A!'c]0!sA0!'AC%SAUQAEO4SAV!%V%;!#Ap7AJ!#@,'Q@qQ!vV5!#6V4!#5,0W!}g:!#5,0TO2SAX!#5,1A=O2QAX!#5,3!'c^AA!'A1'AY!#5,/TO1QAY!#E>V:BQ;!'P=%>tQ>vO4SAZ!y}-KQ4:Q<!#hX,!uk$O2SA!&w90!#BT%!#Y'/A9Q=f!#W8&A\!#CHC!#Fo%SA]Q@SQ=rO4Q@!'rn3@w!t|%@d!#E2&A^!#CE2RO2SA_O2SA!$#B0!#aP'!#CE:M!#CEDM!#CE2M!#CE7A!$WA<Aa!#CE/Ab!#CE0Ab!#CE4SAc!#pk1!#]#7!%|%1!#J'4N!#J'2OO2SAd!#In,Ae!#IJ+AfO!#Xq&SAg!w2%h!|+%EQ!{e%D!{e&F!#kd;@oQANO3QAJ!%0D0AJQ!#8o$!'CE52b!w</QAd!#Kt/Ae!#Ka5Af!vO-!uA&jQ1JQ6kO1SA!%/0$Al!#9T4A!&X<%AmQ!$Kn6!#8R&l!#kn4AHQ;JQ1OQ1P!s/$Q!sS'1J!$&N$!s2$!sz'4[!sk0!#:A,!sq%!tq'nO2!u[$m!st$g02?O!sE$Dg02@_SAo!$$,%AHO2Q1FQAH!+th$8=!#<@$!%l0$3!&}cz!+D;'!#=J$pO!&}cFAp!+Ds,Q!&It'!&}kAF!u]$D!u]&D!s`%!&J--!#nr&AJO2SAqQ6tQAI!$O|6Aq!x6+n!$O|5Aq!#=b'!sE-Ai!s5&!$CA$AJ!{-$SArQ9[!s4$!#=T/rQAn!#=T2S!#5=5!#6[1!}z04QAj!#@9's!#Ns%O4QA[QA\O4SAtQ2GQ!}9DQ!$&nD!#=c6!#=S6u!s95v!#=S&v!#<l$w!$P//!+>c-!sd$2O3Q!#=8'x!#=8/!uE%!s2&^Q!#7R1!#8?'!#=D%l!#Kh%Q!#5a,!#4C$!v,'!#=F2!uL%;O1SA!%6F+2SAz!#4g9!#=N0wO2SA{!#=N2WO2QA{!#=N3w!#=NAx!#=N'|!#=N/wO1QA|!#=NWhQ<!+[M%?GQ?IO4SA}Q!#=''@s!yq3!#6O-!#8g4O!#8g2PO2SA~!#[l5A~!#8|,B0!#[lDB!&w`+SB1!#7L2!{V&O2!xC$!#?K-DO2SB2!|K1!#>W$c!#>W-A9Q>y!#>I&B3!#?KD!'Xw%B4Q@w!#?K%q!sK3A`!#?K'!}:%SB5!#?K2SO2SB6O2SB7!ts1@!#?KAN!#?KDN!#?K2N!#?K7B8O!#?K:B8!#?K/B9!#?K0B9!#?K5B:!#uL2!#bD0B!#:q$!#CW$!}-'FQ!|_%E!|_&G!#>H894QAs!#>H%l!#>H'1!v1&OQ27Q1Xp!$AG'B;Q!+fh&p+01T!{w9!{XLf0!{038\!{$&<!{$F<!{$-=!#?N3B>!{'4B2Q!zI1B5Q!y=2!z&+!u+/2bQB>!#>I%!#5F&!w\D=!w\R!#?j&!w&%!s%&iQ2jg02A:SB?g02AfSB@Q11g02BOSBAQ11Q=}O2Q!s1&|O2SBBO3g02C8SBCQ!sT$QBB!sG&>1O2SBD!sG%dSBE!tr$!t4$Q!sT'g02DPSBF!s1%E9SBG!tY$X!t5,~O2SBHO3!t,'!s<%{!$jb%SBIQBBO3O3QBEO2!#A%&!s7$!'Q]'2EbSBJ!yd$lQ11f2O2f!#AD'O4!+^uY!$DVF!,>=$!,[>%2SBK!#AbGBKQ31Q!+_L,!,>1B!+_k-!t{]v!v@$xg02F@SBLQ11Q58QBKO3O3SBM!u1IM!#Cm+5r!#Cm,O8!+aSBi2B4__x!#37$!%y1$1Q1VQ!+a8'!+aW$BNQBN!'C8+1If2!#3@$f3!sF%O!#D\$BO!tO%!,<\5!s+$B!%v%$Pp+01QfgfhO4!#E+$!tB$!+bs%!sh%g02Fc!+i:$Q1S!vD$!#Kd/f!%I'5f!%I&-BP!#3hEP!#3h'!#;g4kO2Q1Tf1!,Rg$!,L3&1Tf!,Ry$SBQQ!#6&-W!#>{D<BQ=!#;$&qQ@s!#<e-FO2SB!'%k3!#?R%SBS!#6d>3!v%63!v%/T!v%F!&{\+SBU!v+5!#6h&>v!#>m0GO2SBV!#6a8<!+a}%BWQB7Q?o!#7H$!sE%A9Q@SQ=9!#6:$SBX!#>~A=5!vW%!#>L1TO2SBYO2SBZ!#?;$!tg+EO2SB!,:L8!se,U!uf%\!#?]'=c!t]%]!sP3VO2SB^O2SB_!to94\!to4!#?k5Q!#?kDQ!#?k2Q!#?k8`O!#?k;`!#?k0a!#?k1a!#?k6bQ?I!#Lc$!wg&!uy0QB!#E~$<fO4SBc!#;8+I!#;8%H!#;8%J!#;85!#NX'V!xP=!s+$;l!xV+@HQ@KO4Q!x1+B4!{i?2!{i62!{i/d!{iFd!{i-e!{i3SBf!{l,!y=%Q!}g2BSQA`!ve39Q?s!#@-%!#GK:!|-%!z}$!#HH13VQBZ!z[,!|<$QB\!v_7!#@`0BQO!#@X'!zPAP!zPEP!zP3P!zP9g!zP=g!zP1h!zP2h!#|%5>v!#JB-!#E>1Be!zM%!#v/%O4SBi!zE%!zM%G!zM&I!#TLA!#TO14!#TO3!s5'?a!#T8%B!$}T3!s$3SB!$}d&B!$}d$Blg02H?SBmQ=m!#jr&!,Ir,B!$}i&=Q!#zS&G!#zK%!,7a$SBnO4SBo!#Tv%!ua'!v%%!#jH/!#Sx-Bp!v$'g02HkSBq!v0$g02IoSBr!xn&T!%/C+SBsO1g02JnSBtQ?rO1O3SB!'AZ,SB!%B]0BlO2SB!%B]2AzO2QB!%B]3B!$}iA!uU$O4O2SB!%B]/!s^$B!%B]$2KnSB!%4d-!xR%!$8v$BY!#wI+BnO3SBzO3SB{Q>3g02M@SB|Q>3!$MG&!&>1$BuQ1@!%4|5!}O&!#:4,B]Q!#8I:!zW/1Tf3!,jY%!#Jh'!#6Y+!#680!u,%AzQ4YO3!#6C&O5f0!%563BvO2SB}g02N=SB~!#6M%!x-&!%5@&p+01M!,f~/C0Q=|!s@-B{Q?rf^Q!%5L3!sI+!u+$2Ig02OOSC1Q>3O2SC2Q>DQB{!t=%Bs!#{:%B!%z''!tW'GO2SC!sX$4QBY!sM5!wB&BYO2!{@%2QC4Q>GQBYQ2\!w{$!$yB%!ss%O6g02OnSC5Q11!w&+O1SC6QC!vP$Tg02PKSC7!s3$O1O6O6Q>]!si%!%6R+<Q>IQB}O1O;g02PlSC8!vb1C0f^O5!#Fa'!st%!,|x%!sH%>Eg02R8SC9QC0!|p%!,|,'2SASC!#D7&JQ!|j+U!|j,O1SC;Q1kQ@RO1SC<fgg02TSSC=g02ToSC>!se'!s_%!xC/N!xC1?!xC,N!}f$V>SC@QC<O1f_!xJ;N!~?$C!$N3%!sH&g02WBSCBQ!sz$O2QCAO3eQ2IQC1QC@!sa-1O2O:O7!,x:$Q!#3P$JQC;g02XHSCC!tL$O3!v'$YMSCD!uD&Kp+01V!uD0O!uD1E!uD,!s@$kQ@vO1SCFf`!uB;O!uB%G!uB0QCBQ!ss$O2QCG!u=6O!w{&C=O;!,m_$!u>&K!ww,V!ww/QCCQCFO1!}R%Vg02ZYSCH!t4%QCF!,x/$2[`SC!sc$WQ>EQ>3O1SCJ!sn'!yM%\nSCKQ1?QCCQ1kQA_!vp&1f2Q39O6!#Mn'!sm+!tR&2g02]NSCLp+01XQ!s~0Q!sy/B6!sy'SCMf3!s|,I!s|&X!%@R,CM!zz&Q!%JE%!sH$Y!#8W,CN!tI$^\SCO!#N=%CN!sN+!#:3$!w[&!,pk,2Q!$3l64Q1AQ2L!#;l3CPO4O2SCQ!x0${O1SCRQ2RQC1Q>3QC1Q!-/G&!tF&\!tn/SQ>Ef0!uD$2Q!}_%CPQCSO2SCT!#6;%?g02_^SCU!sm0[!sm/V!vf4^!vf,WO2SCX!,h/%!sh01GO2QCW!vd&SCYg02`ESCZ!#SH&HQ11f0!#7i%!s4$!#Yd$`jQ1H!#R4$O!,iJ$<!sK%SC[QCX!t20!sg-GO1SC\O2SC]!s>/CWO1SC^!wq$aHSC_Q!#\G+!s%+I!sp0!s19I!x/'I!tu%an!u$+bQQ1I!u$&!#:4&>!v}%SC`QCVQC]Q!tH_C`!uf$!uk%!tO$!s1$O2!{Q+C\g02c5SCa!y+$!s%'>EQ>E!s~:C!uB&!y<+!w+'bQ=|Q1GQ4mO<SCcOBQCWQC!#;X$1QC!&4+%11!s=%O3eOBQ1RQ1R!|9'R!sH+!s=$O3eSCdO<f2O4QCYQ!z'&G!zI$!~50!,#O%CeO2SCfQ!yB=C[!s[$GQ4mQCS!sd+C\O2!w/f\!st%!w/+\!w/0QCcOBO<f4O4QCf!uD$!#;X,]O2SCg!#;[+]QCJO2SCh!{m&iO2Q1VQ!sI11U!#;o'SCjg02cZSCkQCgQCi!sQ3!t~-UO1SClO2SC!'xe$g02dCSCn!s_$gQ2Ip-0QC!'OD$!s1%QCgO3eO3!vyAChQCm!vff]!u%%!vf+!v:$oQCJQClQ!zhObQ>3Q1U!yv'UO2O<SCp!z6+CdO<O6f8O4Q!v]$diSCq!#4b/!#WJ'YO2SCr!#6[$sO2SCtO!u{%GQ>EQCtO1SCu!vi$eNQ1PQ1QO2SCv!#~1%1P!zp,QO!,vR%!wB$!#`\-SCwQ?Zg02f6SCxg02fR!sq%f1O3pB!,J<$C2Ha!uV$CSCyQ?ZQCx!t$'!su/!sF$zg02g6SC{p+01a!yE&!z0'aO2SC|Q;}!se'Tp+01c!#P~$C}!ti1g02ggSC~p+01b!sI$g02hHSD0!}h'U!,K6$D1O1SD!}~&!sw&IQ27Q1Ug02haSD3!t5,O2QC}O2O3!t3+i>SD4!sG,!vG'UO2SD!#Dq+!tz&d!s?&6!sO%D6!s{&!st,eSD7!sP,!st$!tv$2SD!$&o'U!st&!-?J$SD9!vC%D9!#Gm%!st+jLSD:!sP,QD!$/-$1Q!uI%f!t2&G!uE-k2SD;!sC-!sY+!tA%g!s<$!s0$!s['QC=g02kXSD<!sH,SD=eQD=QC~fFQ29O2Q!w>+29!w>&>O1SD?!s<%fG!w;&29QD3fG!-8~&1T!s2&SD@!w=,QD4!s=&!w5&!sH%A!w5/fH!s<&B!w2&B!sz&!si'7!sH&Q1F!tb&2SDC!w&&29Q1TfI!si&D!w#&D!w#0QD:!sH&QD>!vw+fJ!s|&!vt+QD;!s;'!sN+1TfK!s9$fK!vf-QD<!s=&SDEeQDEQ!z~%jQ2B!va0B!va&FO1SDG!zy,k!vd'B!xQ&k!-$3&!x,%!s5'!vg-!s=,!vj'BO2SDH!zy3l!s?&I!vm&I!sq&!vm+!sK,!v_$B!vp&J!vp'B!so&m!so&K!vs&K!vs3!sK,QDF!zo0n!t,&!vy/!s>-!sT+!t7%!-4A$!s0$!w&1!sC,SDLeQDL!sZ$!,T;Rg02ldSDM!#rLT2z!&g{+2NO2SDN!#r9G!#r~$DN!$7'&a!#nH$!-1`,O7SDO!#t8'!tjXv!s+-xQ30O3SDPQ;|O3SDQ!u--QO2SDR!u-I!sX$CPO2SDSQ2{QDP!#tD,!#tB@!u_$\Q1HQ3!%yG$!#>a$Q2N!uv$!%%x$SDT!#J>-f!,`<%DU!#4r$!#J2,D!#6m,!-1o&p+025p!#n|$!#t/&!#K3/24!sv&V!sv5VO2O2ei2D3H1!u5%Di2E3H15!s3$Ei2F3H1!#u/$Fi2G3H13!s3$Gi2H3H1!t@%Hi2I3H11!s3$Ii2J3H1!$;i$Ji2K2H9!s2$Ki2L2H8!s2$Li2M2H!vI%Mi2N2H!tL%Ni2O2H!tK%Oi2P2H!tJ%Pi2Q2H!tI%Qi2R2H!tH%Ri2S2H!tG%Si2T2H!tF%Ti2U1H!s1$Ui2V8__sat13!t?%Vi2W!s8'!t]%Wi2X!s8'!t{%Xi2Y4cstr!s4$Yi2Z3HB!t&%Zi2[4dHa!s4%[i2\4dHl!s4%\!wB,CVQCJ!#O91VO2SDWO2e!#A&%Bt!#Nc$2g02mHSDX!s5%6!sl&CX!sd%DWO2SDYeQCOQDYO1SDZeQDZg02nOSD[QCS!#Oa2!#A}'WO2!#Ok'D!#GV$g02o[SD!#oy$!z&'^!s4'UO2SD_Q2F!{u&!s-&CQO5SD`f4f3g030^SDa!#J{&SQCeO3Q!,f_$!#EQ$CSQD\O2SDb!#JO+!%tZ$DcQ1VQCx!s+'!u^$Db!u^%CTO2SDdO2SDeO2SDfO2f2QDaQDcQDfQ>F!t,,!#>9$IQC!#?+&g!t8,I!#@Q&O2SDhQ!#_W%!#G=%!'Ev%SDi!}X$;SDj!u9%f2O6g0319SDkQ11QDhQDgg031USDl!t$&!s}$3O4O6QDaQCxQDeQC=!s2'dQC=f0!#l3&g0328SDm!sa%CSQDbQD`O4eO7g033:SDn!vF%!sG%D`!sY$4@SDo!$Yp'!#Jk&!#U<+Dp!xP3XO2SDqO1O1SDr!sU%D`!#KM+xO2SDs!-U8'p+01!-M-0Dt!,w;$!#WS<^!sl&uQ>EQ>0O1SDv!wD$!sC%!tk-w!#57'Dw!#W{+Du!#4d$012?!#Pc&IQDp!zs,Dr!z_%!t5$y!#WL4]!zd$QDxO!#WL%Dz!#M0@Dy!sc/C!zJ${!sM/DxO1SD|!#Q=cQDpQD{!#NBlCo!#Qx2QDxQD!&%;&D!$CB%11!s=%!#U'-Cd!#RK%Dz!#Ti+!wY+G!x;,!~O$}O2SD~!#TiIDw!sd+!vj$E0!uhf^!sw%!#Q+'^!#Tl4SE1O<f6O4QD~!#To2_O2SE!#iL,_!#To$E3!y8%E4O2Q1VQ!sI1!~Y$E5!#Tr&E6QCkQE2QE4!sO2ClO2SE7!zI%Cn!sJ$2!#TX%E2O!#TX&!s=$!#TXEE3QE7!vRf_!tl%!vR+!u{$8!#TX&!#So3:O4QE6Q!#Sj:[!#8k$SE9O2SE:!#Sg-E:!}q$1!#E0?!#C$e!#D:%xO2O3SE;!#B}&EO2SE<O3SE=!#BP/!t&A!#Ch$E;!$U2C!vu$!#B{,!#BV$0!#5>$E>!tN&?!s;&GO2SE@!#4A'E!+%8$SEAQE>!#Bn%!#Bh&1bO!#?s$!tC%Y!#>o$!#>g$!#>_2DsQDvO2QDp!#64+p!#>r$DsO2!#>d/Dq!#6H$X!s0%6!sl0>EQC9QDt!#m&%!sv'Dy!sn'!#m:1RQBrQDpO1QDrO3!tV$tO4Q!#9n'SQDwQCs!}U%!#9B'^Q1wO2SEB!#og/!-^\/SECf1ff!#9B>_!sl&D!u_%!s;'!#9:+EE!w/,E!#9:+ED!#9:7wQCuO2SEF!#9&-D}!s<$!~f&G!}PBF!t9$0!s@/CuO1SEH!#8kewQE0QE1QCuQE!-2z&!t#$!#Ar%uQEH!#7j35O4QEG!#7j+!v1+G!vc,!zR$IO2SEJ!#7jIEE!#53+\O2SEK!#4>lE8!#7`4LO<f7O4QEJ!#7`2`O2SEM!ws%!s6$!#7`%N!wx&O!#7`%!sI0!}%%P!#7`'QQCkQEMQEO!sO2!#7`$R!#7`+MQEM!#7`&M!#7`+MQEM!#7`FNQER!vHf!s'%!#7`+!u{$S!#7`;;O4QEQ!#7`;\O2O1SETO1SE!v7$V!#7c/V!#7c~!#7c3w!#7c$W!#Sm$EX!#7XTW!#7X\wO2SEY!y5&ZQ!#7N&EAQEY!#7C2c!#7CLEB!#70%!#FQ/!s9$EB!#7C1Cr!#7C&!s0$6!sl0!#7C$EC!#7C&!sv&EF!sn'!#7C1SQBrQDwO1QCsO3QEBQEC!#7C-TQEE!x|3ZO2SE[O1SE\O1SE]!}K%D`QE5!#Io/W!#7S0^f2fh!#7S8EPQ!#IZ,`!#7F-_!#7F+_!#7F,P!#7F6EE!#IZ+E]!zr%!{_$a!#7V-EIQE`!#7V'b!}FBa!sY$K!s@/E`O1SEc!#7VdEEQEKQELQE`QEc!#7V&c!#7V'!s=$!#7V36O4QEb!#7V,_!#7V1`!#aZ%SEd!#7SJ_!#4~+!#v&h!#4-%ESQ!#ux48O4QEd!#7M%C|Q!#6L'a!#7@%e!wb&f!#7@$!sI11!#uk,EgQCkQC|QEf!so3lO2SEh!#7='C|QC|!#uQ&|!#7='!s=$!#7=FeQEh!v5fa!tl%!#7='aO2!#7:;<O4QEg!#7:;]!#Ya&SEi!#74/i!#74~!#74+!#6|$jQ!#G^$k!#7+Tj!#7+VDi!#GT%l!#6z-Di!#6z2d!#6zM5!#4'$!#D90!#6z$5!#6z1E[!#6z&!s0$!#6z-5!#6z&!$/,%!sv+Ea!sn'!#6z1TQBrQEEO1QE]O3QE5QE^O4g035MSEm!#7#%UQE_QE9!|]%D`Q2W!#6b%E\!#6[-nf3fbQ39!t12U!t1$_O1QE9O3Q2WQEnO4Q!t++V!|?+!#6q,oQEU!s;%D`!&O5+ET!t>/pf4fe!t>5V!t>$oO1QEUO3Q2QQEpO4QDa!#`>'p!#yX$I!s-&GO2SEqO3SEr!#`a-!sD&}O2SEsQEsO3SEt!#`S%CxO2SEuO2SEv!#3#$!s_5wO2SEwQEwO3SEx!sG52!u_$yQEyO3SEzQ!su%{O2SE|!t/$QDaQErQEvQ!#`,$E!uU$bQ!$@|$bO1!uL%EtQEu!#7_&s!s]%!tq$QC=QC=O4SE}O4!sR&|QCx!s/$xQE{!s['w!t:&z!so-yO2Q!s^&C=!#`k%6\SE!#}5&!/&6/!s:%Es!/&O4EwQEyO!/&A&Q1ig037_SF0g038cSF1Q!#e^+}O2SF2!#e^2!sz%F0QF1!sO'wO2SF!+P\$1!ve%F4!s]7nQF!%_d%SF5O3SF6eQF6g039gSF7!u:6c!wc&c!/+m;!sD&w!#>g'c!/+s1F8p+0!$pb$X!sI+!{?,F9!#6B2^!#W8%F:!sR%D`QF5f6f0fdQ39O<Q1yQ!s{&!{G&XQBrQF9O1QF:O3O3g03;2SF;!|^&Y!s'$!$@c+d!tM,O1SF<!tO3_!tO'=fdO6!/-e$!si&!t=$YQF<QF=!$l_$!s8$Z!t',e!t'/!t$3`!#8m%3Q1@!yn$@f0O2SF!#|B$@f0!sv&[!sv,f!sv?a!sv'!$ee%<Q7C!sD,gO2SF?!,QJ%>OO2SF@O2SFAQ1!%4X$=Q1@O1SFBQ37QFBg03<<SFCQ1[f2f0Q>0O4SF!'Gf$@QBq!s;$B|Q>!%xZ$DQ5AQF?!th$2SFEO3O!zj%!sz$F!-^r/0!sk-!uR%!uU&h!#I+$FG!u]/g03=<SFH!t+$SFIO3SFJO2SF!'zN'SFLQ!&H^4gQF!'UH$!sD%>4QFH!v,,fO2SFMO1SFNQ>4Q1SQ!uo'Q!uj&!ss&FGO2SFO!uv$!u-/FOf0!u[$!uS4FKO3i2]1l!tl$]Q2RQ37Q38Q37!t6/f!u}0FOQ!uQ%P!sy;!ub%g03><SFQ!u'$!sb$1!va0!$-,%FR!|d/SO1SFTO2!sU%!uN&RO2SFUO2QFN!s%$QQ1<!s|%!#yE$SFV!sV$O1!s,'FTQF!$71$<QFV!$#h%!sB%O2SFWQDk!sA$UQFTg03>YSFXQFSQFR!#q`%!s2%FR!#7X%!u$+IQ!$Os-SFYO2QFSQ!#pt$g!sC/3O4SFZ!sf&!sr%!#78$!uE%[O4O6O3O4O8Q2I!xb$NO2O8!|`%!uu%FTQFNO3SF\!s6&U!s6$O3g03?dSF]Q1@QFJQ1@!wt'W!}Q+^!wy,3!w=0i!w=&_!#3T0`!z20hO2SFa!$Op$O3i2^1o!xC$^Q2I!z7$KO2QFPf0O!#BB$U!zI&!tr$>0O4g03@@SFb!s;&R!#O2/_!#O2/FcQ=|!s@->0QFUf7!vL$!$PC0!sI'O2SFdO!$PC2!sn$O2QFd!$PC+>!v&$eQ1S!s4%QC@!sm-1O3e!xx'!yG$FX!wp$S!xs'R!s5&F[!x6'!y,%Z!x'+<O6!#3a3!$Yu%SFfg03ARSFg!s:%!&SD3F?O2!~Y&SFh!$Y$%!~k&6!~G61QFh!~<2!s9$Ff!~=9!sL%F\O2SFi!%<H%!sy5A!sy5A!sy<!sn%!$^/$F?Q>VO3SFjQ>GQF?!&j:&!u2'g03B^SFk!t6&j!xH$fO5SFlQ!t^/!s5$QFB!%=S/j!$`16!$`C6@q!$j<,p!%69%Fm!s;2!{Y$n!$`y1p!&_}$!sQ$!sS/YO2SFo!$aT7p!&#8$!$kW5!$o-0F!$o-5F!$o-,F!'{&EF!'{&,Fq!$o-2!$o'+!tp+B!'1Q%Fr!uF1ZO2SFs!$cz=p!%2W$!sd&t!uO&FMO2!sO6H!sO+u!t3/WO2SFv!sV&A!&8v/p+01c!ty2!sj'wO!%msF!t4+!/,y'F!%w|&F?O2SFy!$y+1XO2SFz!sm8QFaO2SF{!$qE'!tc,!'Xm%F|!v^,!u8,iO2SF}O2SF~!ts>!~B'T!$At%O!$quId!$quDd!$qu2d!$qu7G0O!$qu:G0!$qu/G1!$qu0G1!$qu5!v<,!,<F%G2!w//VO2SG3!wv<!/1q'G!uw1Fq!t'1A!wA&G5!$rg'G6p+01\Q!$oe$[Q2Gf2!$rdS!%HM:eO1SG7O1O1SG!&8A3!s$3SG9!$rg%G9O2O3SG:QBmg03CmSG;!$rg5G!&8$&50Q>OO4SG!&8'&!uK'!y<&!&_G3A:O1SG=O1SG>!tO+2SG?!uz'QF!$}0,SG@Q!$q~-G:O2SG!,4]2BpO2QG!,4]3G:!$q~@G!&7I'G!,4]/!s^$GBO3dQ!$qy/f2!#8f&aQ>VO3Q>0QFE!#@-%!$qP:!s+;G5!yZ,!/;\&QG3QG4O4Q!#4z'!#4Y'!#7&7G!#7&5G!#7&,G!&7ZEG!&7Z,GD!#7&<G2!#6q0[O2SG!'vB0FxQFy!|16I!#9x+!#4`'!#6>4d!t5$!#4H$!#6,C!#;E&F{!#5m$!#:k4F~!#5U'!#8|-!t>,jO2SGFO2!t/9!w</D@!#5:Je!#5:De!#5:2e!#5:8G!#5:<G!#5:0H!#5:1H!#5:5FuO4Q!#:['!wi5L!uV7G!%Wy$!#:`&!$x[$]!$zb&p!$x['\!$x[:G@O2SGIf0Q>IQGIO1O;QC8!#O8$FG!#GX/`!#GX/GJf8!$u;,QFG!#bK'!#QG$C9QG!'6h$!#iT&QC:Q1[f3QF`Q1rQFaO1SGKfCQC=QC>!sA&_!tB0a!tB1L!#Ht+aO1QC@QGKO1f9!#Hv:a!#4g$M!#Hv3!sp$O2QGM!$r;0!s\+!$tR2!u+%CC!t?$O3O2QCDQ1[f4!ym&j!y&&N!u50b!u51O!u5,!s@$rQF}O1SGPf:!u8;b!u8%Q!u85O!u8&Q!u86!&^@$!$tM1f4!#NB%GN!#Xf2GPO1O3QGNQCH!t$%QGPO3O4QC!#Nq&k!uW&RQDv!#oi'!$Ft/rQG!'Wz$!$t:5QG!#Sh,O2QCL!s}&l!s}&S!s}>!~n+kO!$Gs+GT!$tH2QG!#qR'O2QGT!z6&!#SD/mQFYO2!#Q?+m!tM&!#SV-GV!#SQ%m!#SQ1Q!$tn'GVQGUO3O1QCQQ!$sp+0!$1#1!t3%2!$Fp%G!$w3,SGX!$s{7GXO2SGY!#xX4!u$+o!ss&Z!ss/[!vQ<nO2SG\!vT,]O2SG^!#y4-1IQGZ!$Cf$G]!vR&SG_!#sE@G^!sa,C\O2SG`!sK/G]O1SGa!#yGdG[QG`!skdZQGZ!#XG%GZ!$@t4QG]QG!#tr%Q!u+$!xT&]QGa!#zL32O4QG_!#zL+GXO!#zL+QGW!#zJ&Gb!#zJIGX!s_&!#zHeQGWQGW!uA'W!$qF;Gb!$2s-!zf&!$Q4%GcO2SGd!y5&GcQDvO2SG!#zb%G!#zb%!sG/2E!#82'SGgQCkQGdQGf!sJ0!tx-2EO1SGhO2SGi!#zn'GdQGd!#zn%G!#YO$!s1%QGd!#znEGeQGi!v[dc!uD$!v[%!u|$jQDvQGh!$q;R0Q2E!sn&2EO2SGkO<SGl!$q>6G!#{W1!}r,2!~9$m!#Is$!}~$o!#{]-GoO1SGpO2QCvQCwQCyQCzQC{p+025!$#;%!$8@%25O2!$o^12!/4~$SGqO!$o^/!$gY$2!$mp$Q!$o>,27Q!$o>&!$d}$!sh&O2QGq!$g92!sB&Q!$o%328!tE&rO2Q1FQGr!sk&!$g--!sK&Q!$nq329!sd&s!uS%Gs!$f{5!sK&!$nl12:!v1&!$f{1!s>'!$ng02;!s<$!s0$!$f{3!sC&SGteQGtQC~fZ!$ke%!$nL&[Q!$nL-[!$nL,!s2%SGu!$nL0!s=%Q!$nA1\!sS&v!vJ&v!$nA3!sH%Q!$n61]!s^&!$5A%Gw!vD3!sH&!$n6/^!$n66^!$n64_!$n6$_!$n61!s=%SGxeQGx!y[&>!$jv%!$mx+2?Q!$mx02?!$mx/!s5+!ye2!s=%Q!$mm32@!$kN$GyO2SGz!vD$y!$mp5!sN&Q!$me32A!sg&{!vJ&{!yh7A!$me62B!$me8!s>'!$me02C!$me&2C!yh5!sC%SG|eQG!#xm$!/BzS!$l#mEj!$l#$G}!$/2$G~Q2{Q!$ktI!$ki$G}!$kiO!$kG0!$kJ%!}e&2SH0!#9X$!#A^,H0O!$kO7Ip!#RV$!$/Q$!#Bj5H!s~/1!s~51O2O2e!se$D!s+$E!s+$F!s+$G!s+$!$iM$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$Ui2_7__sat3!$j}$_i2`!s7&!$kB$`i2a!s7&!$k_$a!s+$!$1y?G[!$1y$!#E1-[O2SH!$1t,FHQG\O1O2g03DYSH3!s5%!$1y&G^!sd%H2O2SH4eQCOQH4O1SH5eQH5QD[QGX!#EN;o!#Hy,H6p+020QD]QD_Q!$&s4!$iS$H7f4f3Q!$iN'GXQGW!$iN1GXQH6O2SH8!#H%+}O2O3SH9Q!$iN4H8!u9%GYO2SH:O2SH;O2SH<!$iN&H9QH<!$iN+GX!#@Y%IQGW!#=P$H=!t8,IQ1U!s<$O2SH>!$iN42E!#I-%;SH?!u6%f2O6!#KG%H>QH=!#Jx$20!sp&!$iA-H;!$iA+H:!$iA/QDm!s\%GXQH8QH7O4eO7QDn!v/%!sB%H7!$E}&f;!#BR%!#J@+H@!#?C20O2SHAO1O1SHBp+021QH7!s-%1!04z/p+01lO!0F30HCf0fJ!#Le7p+022!$V[&!s6+1UO2SHD!t`/!$9S+H!$Vf+!sT$O!$FH5H@!z%,HB!ym%FO2SHG!#L:2c!#L:$HFO!#L:%HH!#Di@HG!sa,C\O2SH!#D_/HFO1SHJ!#HidH@QHI!#EyhGj!#L23HFQHJ!#EJ%!t|$!|C%!s=$!$ht7HH!#L2+H!$X0-QH!%-#$SHKO2SHL!#L5IHE!sb&!vb%M!vMdDQHD!uG'D!$hj5HN!$Ir%HL!#L;53!z2&OO2SHP!y\'O!#L;$HQ!y1&!yQ$VQ!sG/!#L;-HSQCkQHPQHR!sJ0GhO2SHT!#L''HPQHP!#L'%HPO!#L'&!s=$!#L'EHQQHT!vNdO!u4$!vN%!ul$U!#L'%!#K?4:O4QHS!#K?;3!$7'%HVO2SHW!#K<-HWO!$GsxEj!#>v/!sSA!#?x$!%-6,!$GWJDiQ!$GZ$!{G%X!#42+!#8I$SHYf!#?A&!#?;'6!$GaK!#6>$CJO2QH!$i#+H@!z4$!sC$O!#<o0HA!vm$H3!s0%6!sp2!#du$H!$Wc&!sz'HG!sr,!#`o-;QBrQH@O1QHBO3!#7{%!$Wd'f<QHEQGn!#78$H7!#7C+xO2SHZ!#c@/h!#8>0[f1fD!#]}:!|}&!sl$\!$W^&QHO!#8<-!0[Q+H]!#^8+H\!#8:7EQGpO2SH!#]>/HK!s<$!}o&!#]6AH^!sY$M!s@/GpO1SH`!#7oeEQHMQHNQGpQH!$b1%Q!t#$!#@H%pQH`!$g|7H!#[~,!v1+!#6r$O!zQ&aO2SH!#\%JH]!sb&!#6r$c!#3JhHU!#6j4d!$gt%H!#\#64!#6j%eO2SHf!wv'e!#6j%g!wy&h!#6j%!sG-!#6j/iQCkQHfQHh!sJ0!#6j$j!#6j+fQHf!#6j&f!#6j+fQHf!#6jFgQHj!vFde!u4$!xg%!ul$k!#6j;;O4QHi!#6j;4!#6j&lO2SHm!#6j/m!#6jz=!#6jS!$w{UE?Q!#6_&HY!$wQ427!$W8LHZ!#3]$!#Dc0!s9%Z!#6Q1Gm!#6Q&!s0$6!sl0!#6O%[!#6O&!sv&H^!sn'!#6M-<QBrQHEO1QGnO3QHZQH[!#6K'=QH]!x:3!{,$n!x=%o!#5l$!#6e'3!$P8$Hp!$we/j!#6e0qf2!#6e@4!sl&r!#H0'H!$Lc,SHs!v>,s!#6e,r!#6e7]!#Gy,o!#Gy$tO2SHu!#6u/aQHt!#6u'v!|kBu!sY$!#fl/HtO1SHw!#6ue]QHcQHdQHtQHw!}4'w!#6u'!s=$!$gC7Hv!#6u,s!#6u/e!#ku&Hx!#6rJs!s_&!#kuf!#3O$HkQ!#km48O4QHx!#6l5!#f[$SHyO2SHz!wm'y!#6l%{!wp&|!#6l%!sG-!#6l/}QCkQHzQH|!sJ0!#6l$~!#6l+zQHz!#6l&z!#6l+zQHz!#6lF{QH~!vCdy!u4$!x^%yO2!#6i;<O4QH}!#6i;5O2SI!%v,%SI1!#6i-I1!#6izX!#6iT!$w4TEZ!#6i/!$vw228!#6iM!%/%%!#C80!#6i$p!#F<2n!#F<'n!#6i1p!#6i&q!#6i&!sv&Hu!sn'!#6i-=QBrQH]O1QHoO3QHpQHq!$em&f>QHsQHV!#5V$H7!$fp+1kQG\!#6@/I2f3fC!$e]0f>!t'$sO1QHV!$fr$I2!t'+?!{_&!#6C+I3QHl!|w%H7!+6|/HA!t;14f4!t;4?QBrQI3O1QHl!$fo$I4!$fo326!~&&6!#C|$I5O3SI6Q!$em026!$be$I7QI7O3SI8!$em$I9O!$fd526!#8j$I:QI:O3SI;!sG52!uV$<QI<O3SI=!su&>O2SI?!$fd'I6QI9!#]K%I5!s_%C7!s-$!$fd&!tX$!}H&I7!$es+DaQ!so$!s/$;QI>!sJ':!t%&=!s^-<!$fS2QE!#t&&!$d:226QI7!$d04I:QI<!$fN+F!vd$@eQI@Q!$e$62!#<z&7!$e$>27!$e$,27!$e$1IAp+01lfAQ!#=&'!#uB%!yW-B!#4$26O2SICO1O1SID!sZ%H7!$e0&C!$e0'!t'&QBqfA!y]$BO1QID!uS%!$e$&mfB!$XZ-!#v'&!tM+O1SIE!tO37O2SI!'iZ$IGfC!$e0-mQBqfBQIEQIG!$e,%fC!t009!t04!t,38O2SI!0^<$3Q1@Q!$e'/fD!st0:!stD9O2SI!0^}$3!$SU,2=!$>m<!$>W1n!$;0,p!$Nw$SIJ!s;2hO2SIK!$;p5]!$If&ILO4SIM!s@,lO2SIN!$<Q;`!s_+O!$CZ>Y!$CZ5Y!$CZ,I!&OTEI!&OT+SIQ!$CZ<!v2,!0Q8%IR!$Ck0!t?$S!$AX=p!$}+%!sd%T!uO&II!t'/G!,&J%IU!t%/jO2SI!&GM&!$D<'ICO2SIW!th-v!sc&XO4O4SIY!$SPLb!tf+Z!w7/!y}$!v9%[!$SZ1kO2SI\!sw8!sb,;!sb%]!$E5'!tz,z!t>&^!$EF52<!s^%!&<HHY!$SaN27!$EMC!sI+!$EM&27!$EM7I!&N&<I!&N&0I!&N&1I!&N&1SIbO2SIc!y}0!'Y]%Id!w</iO2SIe!x5<^!x5+!+$/0IQ!{&1G3!sM&!&qj%SI!&tv%oQ!$Pk$nQ2Gf1!$SgD!$SI'!'3^-!sJ1;!12[$I!+F14Ij!s95!&GK&I!&GK$Il!+UC2!'3=-!sg$!sM$!&Gg&!+UC-I!+F7&!&Gd%p!&Gd&!/@H$InO5SIo!'3n;IMQ!#4P'!#45'I0O2Q!~X&ISQ!|q'!v],!zT&!&HL,!$Ti/Ip!v|5O7SIqQ!$Th-IlO2SIrO!$Th0G?O2QIr!$Th2I!&GhAI!&Gh'I!0/H%!$Th$!s^$IsO!+UI31!+UI5In!#=K$t!+UF%I0Q!+UF@Im!+UF'!s+;Ig!zw,dO2SIu!}v%IeQIfO4SIvQ!#6N'!#6,'!#8V7Z!#8V5Z!#8V-w!#8VEw!#8V,x!#8V<Id!#8E0nO2SI!+;Z0IZQI[!}T6\!}T+zO4Q!#6;'!#7w+FO2SI{Q!#5j$SI|!#7fC!#<y%SI}QI]!#7G$!#<D4I_!#6}'!zx%SI~!#6o2=!un$J!wy8!#6o3Z!#6o0SJ1!#6rA8!#6rD8!#6r28!#6r7J2!#6r;J2!#6r/J3!#6r0J3!#6r1J4O2SJ5O2QIUO4QIV!ul8p!%&%$!u_&6!#6T0!'U+$IXO4SJ7!vx$J8O4O5p+020!|T&G?!$UR'o!$UR$2!$UR3IqO2SJ9!+]?%1!#NV/I0O1SJ:!#MD+Q=|QI0QItf6Q!$Qb3J:!ta$>DQIt!sm$IQ2!$L\,!&N;%I!-oq'IQ>!#5g%!+]4'VO!+]4,In!+]4+!,,5$>]Q2W!+]/2J9!+]/,2ZQIc!0+]$J;!vL$!'8^5J4!wc%6!0-I$J<O!'7s3Ib!}t%J=Q1!'6w&6IQ!sQ+!'6w3J=!su+>O!'J:&IcO2SJ?Q6tQIb!'3V32bQJ?!s\&QJ>!'3V2!sE&L!sE4J;!s5&!/{[$IcQ6MO3SJ@Q3BQIcQ!0-e2J@QJ>!'3Y12>!||6!#5K1IW!#3w&IyQI|O4SJAQ2GQJ8O4!y|%!#9H$o!$j/F!$j83!0-6'JB!#<x3JC!#<x%J!04\$JD!0-6/!'zY-!sd$2O3Q!0,c&JE!#<D/J!,QR,I~Q!#3l1!#3D'J<!}B-!|^%!u['!#<D2!#<G$=O1SJ!,14+2SJG!v&5!'2i1JDO2SJH!#<I1IpO2QJH!#<I2JD!#<I@!u^$O4O2SJI!#<I-!s^$JI!'2iVIX!#3~+eO2SJ!#N'%IVQJ6!xu%!sO&ZQI{!vM$!#:+-oO2SJK!sx1}QI]QIL!#8j-!#9i+H!#@^'!#9cD!#=6$SJLQI_!#9c%!0TO3J0!#9c+d!#IQ6>O2SJMO2SJN!t59!#6`-Gu!#9\'Q4:Q!#;~0!#P&2!#=f0!#>D$[!#>D+!#=u'!#7[$^O!$f#+21Q!yQ$20Q2Gf3!'/[83>QJ5!0-z$J<f0O5g03E`Q11Q4q!#4`%!#:r,!#;5$f0!#;@@!sF+27Q6H!#;33O!#;3<O!#;30P!#;31P!#;30!#6j+!#68$f0O1Q1T!1CW'!#:+$SJQQ!1<e+3FlQ!,$29!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%w>3!#;F2!s$~!s$~!s$~!s$~!s$~!s$<Q1GQJQO3!1Jr$p+028p+01PO4!#>=%JQ!s;$O1!0vZ$4{Q4|f0!#847p+02:!#LQD:!#LQ2:!#LQ8R!#8D<R!#8D0S!#8D1S!#8D:SJT!$XL%:!$X/$JUf1!0y$&QJTQJU!'4:,p+02;!sN&VQ1!'4=+2B!#@OEdQI!0ag%ISQIZ!#@+,21O2SJW!#>q3!#Q{%JXQI[QI!'JX022O2SJY!#>i=p!%LD$!sj&ZQJNQIOO4Q!#A='A9QI]QIzO!%8jOg!sy+[!#@Q2?O2SJ\O2SJ]!#dC020O2SJ^!sz8!se,@O2SJ_O2SJ!'K_+IL!#Ab6AO2SJaO2SJb!t|>!#TG+^!#d814\!#Dc2}!#AiD^!#Ai;U!#Ai-4!#Ai%3Q2Gf6!'1V5!$ag$;Q2BQ!+`7b!'?o'!zR%c!#}m%SJd!'\b;DHf!/l}'!$'~+JVO2Q1FQJV!$ct'!$`qV!0|m_!u5+!'D<,!$a_Wxg03H6SJeQ30!v0+f!srZQJe!%zd&!'cw'!$&H%!sw^|!sjf!tc$?R!t^gE<!t^k1J!1{~$Jg!tf,!scPtO1SJh!'G}-!s$,!&RiF!'FX+!{/'\!#7t$!&RS$3SJi!s90!xC&3!s;0P!s61?R!s612E!s61Jg!13''1QJhO!+UJ%!s$%!$g%0!#9<%=!}h&jf1!$g1&!s+$U!s}+QJV!t~$!s71!t|4!s<$P!s72!t~0!~2$E!s72!u$,!s4$!u%2!ts&<!$mU%!&r|%!'J;+f0QJj!%b3'9!/`r%f1O2SJkQ>_O2SJlQ!#]w354f!#=7&mO2SJn!#]q0f!$%X$!#\T,!12w$!+KI$!sT+!+%02!wv%2O2SJo!#]s'JkO2SJpQ2hf1Q2if1!$ym%!$rO%1H!$ym%>!s3'!wV&qQGz!ww+000!$zX5!-:h$!si,E!$zX4!&iU%JrO!$zX6!-%\$!$zX/!&f[&!$zX'!,pH'Jr!$sq3!sB%!$zX5!$mP$SJs!#7r%!-oj&!$sn/!$mu%!$zX4!,5a$SJt!uS%Jt!$sn6!sK%!$zX2!+|~$!$sn4J!sT2!t7%!+i>$!s0$!$sn4!sC%SJueQJu!vO&H!$t]%!$wL,IQ!$wL1!&eD&!uC+2!$wL6!s=%!$wL5J!xn&!$zg%Jv!#UV'!vY-!sK%!$wI5K!sd&!$zm%Jw!vY7!sK%!$wI2L!zO&!vY3L!sT2!t7%M!t7&x!s3$!v\5!sF'yeQJyp-!/b@$!s%+!']-/QBD!']7&3H]SJz!s1%I!']?$3Ig!'Zp&J{Q!']3$!'\r-!sq2AQ1!%a<%J|!s:'H!']LBQ!']G$!s+%!#A0%f2Q!']]-4O2f3!']]+O4!']k-SJ}!#?vB!s=:Jd!'\;f!'^8$KO2SJ~!#;1GJ~!#@u1O8SK0Q!1uC_xQJeQ!tN+SK1!suC!ugdt!#=2'g03JESK2!s`7f6O6O7SK3!uU`!#Fa$!'b2'SK4Q!1B%-!s$%!#>S@!s+$Bi2b4__x!#98$bi2c4__x!2$~$ci2d4__p!'3#$d!|D3!#32,f4O2SK5Q1Ff4!~~0SK!#o5$1f1f4O3SK7Q1VQK5f6O2SK8!&s>$!sd%9!s@%!sj%!$LX$!#8q-!s+2!'`X'!s+$b!s+$c!s+$df0Q1Fp+02O!'gr$!#3#$O!tf$!s0$p+02SfBf5fAp+01gp+01lO!&hJ$:!uJ,AO2Q1FfA!t[&!%#?$!$~se!s+$_!s+$`!s+$ai2e!$~c%!wm%eO2!,+X6Jp!#>1'oO!+?94Jp!,QS&!sE/Jl!s5&!+0]$JkQ>fO3SK:Q:0!s4$!,QE-K:QJo!#sz2E!#R[<!#P0$LQI!'\b%J^QJX!#R<-!xH$!#UV1V!#UD&SK<QJ0QIT!#Tm05O2SK!$>n7VQI!/3,%K>QJbQI}O4Q!#U@'A9QJNQJ6!#Q#$SK?!#n[B!%b-%K@!#SK2BO2SKAO2SKB!#T\13O2SKC!sp3!se2!#yG$KD!#TY+O!t`%E!sP3DO2SKFO2SK!tx8!#T\3a!$%}1K!/hR/f!tE$IO2!#Y:$!#Y,'JZ!#TqDa!#Tq;fO4SKJ!#Tt+7!#Tt%6Q2Gf9!#y6R!s++!0^3$!s$'SK!,e\4K!,e\&K!,e\$KM!+Cn/!#yE-KK!$6v+!sA26{!sA&>^O4SKN!#y]/!y:/KEQ!wL2!v|+Jn!vr-!v&1!wa&!$6{,!#yU/KO!vI5!#yU1KMO2SK!$yo$!#yU+JGO2QKP!#yU2K!,eCA!uV$O!}+$!%V5%!#yU$!s^$KQ!#yUWfQIN!~=&WQJZO4Q!}T+K>QJN!v8$O4SKR!|6,6O2SK!#x80K@QKBQJLO4SKTQ!|S+A9QJ]!|0&O4SKU!}lC!#3q$SKVQKD!}T%!#3g4KG!}2,T!s~%W!}23EO2SKXO2SK!#aa>!}2,b!}23ZQ4:!#411!#a/0!|x9b!|x;J6O4SK[!yt,8Q!yU%7Q2Gf:!#yY85@QKI!,Uk$Jn!,Uk0JnQA8O2SK\Q1!-93554f3!#Q&$K]QA7!#4b$^!#Q/&SK_!&2G1QJm!+;v&!s|$`!sX%aQ!sP8!sw'b!sE$IQ1<QKbO2QKaQ=HQA7QJm!,T>6!|x$!t%'cQ7JQJm!s6%!#:A'cQKb!#:}+K\!s5&!+X+$!uj%3SKdQ=!s4'!sb-dQKb!#:}2!/2h&!z8/KWQ!y+2K!#6B0K]O2SKeO2!xo+!x#%SKf!x&?!#5|<A!#5y514!#6<8A1O1SK!+_x&KhO1SKiO1SK!$F[1SKkO!#6S3l!#6S&l!#6S$m!,U#/!+by-!sd$!#6S8Ki!sA0!s\+A2!s{%nO4SK!$Ff6KRQ!~u+!~d/!}'2K!$Jt&!~z/Q2GQKfO4SKp!w$%!#6z2!s%2A!,Vv$1SKqO1SKrO1SKsO1SKtO!#7G,u!|p7!#7G0mO2SKv!#7G1KOO2QKv!#7G3m!#7GA!$GA'Kw!#7G/mO1QKw!#7GVJ6QI!0;f%JYQJ[O4!w&-@!v`$}!zZ%x!#7G+7O2SK!$Dr0!#6P$JXO4SKz!#6S+A@QJ`!#6E%!#orC!#8x&KG!#7A%!-l13KY!#7A+!1sI,!#7>+FO2SK{O!%rWE1Tfc!$T7>4f4!#57%|!#6_$LO4!z1,K<!#7RDc!#AL;!#:N'}!~N%9Q!y`%8Q2Gf;!#7R87KQKeQA8O3QK^!+oY/2FQ!{;'!zO7!&#TNA!sJ6!0YH&SK!,&D;!s$'SL0!#3#%L0!~&$L1Q!'s5:!st$2O3Q!2'p$2\!$Rj%!s/$!sc%2O4SL!10X&!}n;AQ!}I0L!#B9%2GQBqf:!$b_/D!$jF$L5!$f1,L6O1QBtQJMO1O3SL7!$RD,L8!~%0L!sV$9!~%3uO2QL9!~%3L1!~%AL!10K'L:!~%/!s^$L:!&$-4:!$Hn%KF!$RD+L!$hi$L;Q>3Q!'rv-JM!z#$L7!&$LDKxQ!~%+!}p/!|C9IQK|!#=5%!#6c'!~>1!{:,!t~&u!$Jn&!{E$!%yB7L8O2SL<QB~Q1[f:QL5!%%b-2;!$q3/L=!'k2'!s@$L;QJMf@!$Jz4!sI+!tz$!'r]$L;QL5QL6!$Jw%L;!#?&2KFO2!z?%!$K#&L5!$K#$KFQ2\!w9$!&@:$!ye&O6Q>H!s5'Q1w!-3~,w!-3~%<Q>IQL<!%{i,!uY$L=f@!%{O-!t7$!$vD$L!&^A&L!,,3$!%{O1;!{=0E!{=&>!$ly/L?Q1kQJ\O1SL@fK!%{q+;QL>!v}0<!v}1A!v},<!%{q$L@O1fA!w#;<!|V%!&04%!%y_,!sp$O2QLB!'o-4!s\$1!%{q2;QL?QCC!t?$!%{q,<!u_&F!u_&C!u50=!u51D!u5,!s@$kQJ_O1SLEfB!u8;=!u8%F!u85D!u8&F!u86!w`'!%{q0<!wa&LC!$oO2LEO1O3QLCQCH!t$%QLE!%{q/2G!uW&G!'p2=J!&#K&!%{q4L!&T>-!%{q+2H!s}&H!s}>KA!s}'SLI!%{g3LH!$TB,LIO!%{g4!#mQ$1w!tP0!za+I!tP&J!#6x-K!%Wz%!s]0!%{t/LKQLJ!%{t43!%{t8L!t3&L!t3/M!%{t7LMO2SLNO!%{t;2K!ss&!%Eb-LP!vT4X!vT,QO2SLR!%5X-1IQL!%B|$QLQ!vR&SLS!%/_@LR!sa,C\O2SLT!sK/LQO1SLU!%3GdLPQL!%PIcLOQL!%PI&LO!%{g5LQQL!'g<&!u+$!xG&QQLU!%{g7LS!%6p+LMO!%6p,LL!%6p&LV!%6pILM!s_&!%6pfLLQLL!uA'L!%{g;LV!%6x5M!yd&WO2SLX!#83&W!&wK$L!3$/$SLZO2Q1VQ!sG/!#xO$!%6x$L[QCkQLXQLZ!sJ0ClO2SL\!%6x'LXQLX!%6x%L!+xK$!s1%QLX!%6xELYQL\!vKdWQL!&#4&!ul%]!&wD;8O4QL[!&wD:2HO2SL!0x'$L_O2SL`!%6~-L`O1SLaO2!$#,%!#x]%1!$#,&KO2QJq!sV&Jx!#~x2!$#m3R!$#m1R!$#m4!/Xg%Lb!$#m7S!$#m4TQ!$#m1T!$#m&Lb!#|:3T!$#m:!'[[$SLcO2Q1FQLc!$#m6U!$#m:!'[I$SLd!uS%Ld!#|:6V!$#m7W!$#m9W!$#m7X!$#m'X!#|74!sC%SLeeQLe!vO&U!$#m4VQ!$#m1V!$#m0V!$#m8V!$#m:W!#}V$Lf!vY&f!$#m6W!$#m:X!sd&g!vY&g!vY7X!$#m7Y!$#m9Y!$#m7Z!#sl'Z!vY5!sC%SLheQLhQC~f}!%|Q%!%~z&~Q!%~z-~!#R:%Q1T!s2&SLi!vP0!s=&!%~z1p!,r6$!sV$j!vM&j!sr&!vM/!sK&!&#$1p!,_0$!sd$k!vM&k!vM6!sK&!&#--p!,<U$9!vM6!s>'!&#4,p!,-|$!t7$l!s3$!vP4!sF+meQL!+|N$!%{b~!%{bCW!%{b$Ln!''v$Lo!%{bSLn!$$q,!%{bYw!v~%2SL!331%!#AL-pO!$;_3p+02fp!%7P$!t/$!%{b6e!s~/q!s~5qO!%{b~!%{b6!s+$!#{m/!s+$!tR%!%FE?LP!'f<3LPO2SLr!'-=/KXO1O2QDX!s0%!%F@&LR!s_%LrO2SLseQCOQLsO1SLteQLtQD[QLM!#Dt3{!#Dt+up+02LQD]Q!&~Y'1xO2SLv!%{C8Lw!%{C0LMQLL!%{C1LMQLuO2SLx!#GP+!'S~$LyQ!%{C4Lx!u:&NO2SLzO2SL{O2SL|!%{C&LyQL|!%{C+L!,TT$Q!#C&%UO2SL}!t8,IQ1!2&|'L~!%{C+Dj!t{%!%{0,L~QL}!#J4%L!s]&!%{0-L{!%{0+Lz!%{06L!sz$xQLw!%{0'!ut$!sB&w!%Y|'C!#As%!#IT+M0!#?`2GO2SM!#]o$M2p+02MQLw!#CX+UO2SM3!%is'!s^,LO2SM4!#QM/M5f0f!+=o>!357&M6!%i~'!s>+wO2SM7!ty/8O!#K&&M8!#LO+M6O2!#LA4M0!z-,M2!y|$M9O2SM:!#Kr2!&Dp$QM9O!#Kr%M;!#DY@M:!sa,C\O2SM<!sK/M9O1SM=!#HIdM0QM<!#EihL]!#Kj3M9QM=!#F&%!t|$!|G%!s=$!%{G7M;!#Kj+!wQ+G!w2$7!#5[$M>O2SM?!#KmIM8!sb&!vb%@!vMd7QM7!uG'7!%{G5MA!%]v%M?!#Ks5O!z0&BO2SMC!y\'!'M,$SMD!y1&EO2Q1VQ!sG/1!#Ks,MFQCkQMCQME!sJ0ClO2SMG!#Ks'MCQMC!#Ks%M!-Ee$!s1%QMC!#KsEMDQMG!vNdBQMB!vN'!ul$H!'e/?MF!#Ks;J!|n%IO1SM!vM$K!#Ks-MKO!%[syk!#>^/!sSA!#?`$!'C{UElQ1IQE!+Li$SML!#43+!#8E%MM!'D-42R!%\1LM3!#5S$M0!t%,0!#<}$M3O!'D-0M1!#<o&!s0$6!sl0!#dk$M!/iE$!sv,M:!sn'!#`A-CQBrQM0O1QM2O3QM3QM5!#8v'DQM8QL_!#70$Lw!#78%!&4V22IO2SMNO1SMO!#8D-Pf1fL!#8D7!|w%!%kR&MB!#8+-Q!ut,Q!&4O/O!#8-78QLaO2SM!#\j/M>!s<$!}c&!#\bAMR!sY$@!s@/LaO1SMT!#7ce8QM@QMAQLaQMT!|u'T!#6f'!s=$!%{;7M!#[R,!v3+G!#3s&!zB$!z4$!#[UJMQ!#43&\O2SMW!#3>hMH!#6^4X!%{;%M!#[S6P!#6^%YO2SMZ!wv'Y!#6^%[!wy&\!#6^%!sG-!#6^/]QCkQMZQM\!sJ0!#6^$^!#6^+ZQMZ!#6^&Z!#6^+ZQMZ!#6^F[QM^!vFdYQMY!xg'!ul$_!'d,?M]!#6^;K!%{;%M`O2SMa!#6[/a!#6[zj!#6[S!&3#X!#6P&MM!&2i4S!&2iON!#63%!#DV/CJ!#3L$N!#6H1L^!#6H&L^!&2i3N!#6J&P!#6J&!sz&MR!sr,!#6L-DQBrQM8O1QL_!#xE$NQMP!#6N'EQMQQCCQMOO1SMb!#5]$!#G|'O!#L[$Mc!&2q-2E!#Gq0df2!#6S9!|o,!sl$e!#Gq'M!+`e-Mf!v4,f!#Gd,e!#6\7Q!#Gd,b!#=t$gO2SMh!#6l/UQMg!#6l'i!|bBh!sY$W!s@/MgO1SMj!#6leQQMWQMXQMgQMj!}''j!#6l'!s=$!%{27Mi!#6l,f!#6l/!+cs%2SMk!#6iJf!#4>&!#k@e!#3F$M_!#k858O4QMk!#6c5Q!#6c%lO2SMm!wm'l!#6c%n!wp&o!#6c%!sG-!#6c/pQCkQMmQMo!sJ0!#6c$q!#6c+mQMm!#6c&m!#6c+mQMm!#6cFnQMq!vCdlQMl!x^'lO!'cS@Mp!#6`2M4O1SMr!|/%s!#6V/s!#6Vz=!#F3T!&2kW!#6V+!&2k5T!#EuM!&nP$Q!#C#0!#6h$c!#Eu2N!#Eu'N!#Eu1c!#6Q&d!#6Q&!sv&Mh!sn'!#6O-EQBrQMQO1QMbO3QMcQMd!%y{'FQMfQMJ!#5L$Lw!%SP+MI!#61-tf3fK!%yf1F!s~$fO1QMJ!%z{$Mt!s~+!~V%l!#64-uQM`!|h%Lw!%z{+Mr!t6/vf4!t64G!t6$uO1QM`!%zv$Mv!%zv4!+@A%2R!#C_%wO3SM!'ae22R!%zv$MyQMyO3SM!'ae%M{O!%zv6R!~b&|QM|O3SM}!sG52!uQ$~QM~O3SN0!su%N1O2SN2!%zv'MxQM{!#]9%Mw!s_%!%zv$R!%zv&M!'ak,My!%zv/!so$!sJ$}QN!+kX&M|!t%%!tA$!s:'~!%zv9R!%z05RQMy!%y~4M|QM~O!%zv0N3eQN3!%zv8!+jw%2S!%zv?S!vf%N4!s6+!%zy0N5p+02HfIQ1IQN4!yK-N6!#CG2M!#CG%N!v^$SQLw!%zl&K!%zl'!sv&QBqfIQBrQN6O1QN7!%zl/2IfJ!$4t/T!#hR$!tJ+O1SN8!tL3N!tL'9fK!%zi,2IQBqfJQN8QN9!%zi&K!t,0U!t,4!t&3OO!'`u,!%zf0L!sq0V!sqDPO!'`p=2WO2SN:!23<0x!$A1&!#fV$N;O2SN<O2SN=Q!$T-$!'Qq+!'`j@!$:n%Tf!&rS&SN>!tt$2SN?!'S0>!'`t22X!#Be$N@!ua0FHQN>O1SNAO3SNBO2SN!/g,+N!/f[2!uf$QN<O2O2Q!sD%!'`o,Q1Tfu!tu+EO1SNF!'`t@N@O2SNG!'`t3NG!'`t:!tl+!'`oINGQ!uQ%H!st@5Q!'`j;2W!vW&I!|X/JO1SNK!'`j0NIO2SNLO2QNFQNF!'`j%!'`^3NKQNLQ!'`F'NLQNKQFXQNJQNI!#l6%!s2%NI!$7:/!4+}$x!tU/MO2QNJ!#kj%W!sC/3O4SNN!sf&!sr%!#5-$!tt%O!'`A3NF!'`A2NKQNFO3SNP!s6&L!s6$O3Q!'`<$NBQ!'`<'!'`2;2Y!v]&Q!~k1R!yM0w!yM+S!$>j$!w^&!'`2&NCO2QNH!'`25NL!yT%!'`,&NI!#Ks/!,920NT!'<$'!s@$>0QNL!'`,;2M!w'%!$5?&!$?0+!sn$O2QNUO3eQ!'_z6!3{w%!'_z'!xc&X!wQ$J!xT'I!s5&NO!wo'!xf%N!'_z>NE!~_'VQFg!s5%!$^{3N:O2!}_&SNW!$Fa%!}q&!'_u8NW!'^z3NWQNV!#3k>NPO2SNXO!'_u9N=!sy5=!sy<!sn%!$K,$N:!$M,+N;O3SNYO3SNZQ>GQN:Q2\!s<$!u@+!'_~&NZ!xA$VO5SN[Q!tg/!s5$!'_~12Z!$We<!$MK0JY!$VQ,p!%Gk%N\!s;2EO2SN]!$N%1p!&-B$!sQ$!sS/!}<$!%Hz8p!%uh$!$Wl3p!$4o$!&&$-K!-J_%N_!t+1JO2SN!,u[>p!%7=%!sd%a!t53V!t51!sY+!-Bz'Nb!t=/GO2SNc!$PyA54f!/$X%Nd!$Q'1!tL2S!zu%e!u^-!2ZV%N!2n@I!tg'?!t~+!%~+%!|#$SNh!$wr1HO2SNi!u7>p+02XO2SNjO2SNk!$]N'!tp,!-37%Nl!$]_6Y!uH%m!t}>QN>!$]P6Nd!x`2!/3W%Nn!u6/FO2SN!'fd;2;!u}+!1-dDfv!$^#:!tR,C!st&q!#~-&SNrp!#}j$4p!$=M$!']wV!s>8!$i~1u!#D`$sO1!s$'SN!$[x+!s$:SNu!$]`%Nu!#Bp$vQBmQ!'^-7!st$!$iF+!-#l-!tD$2O3QN;O4SNw!$]b%!ur'!{P&!%s,0KsO1SN!3a=+NyO2SNz!vD'QN!/&M,SN{Q!$]9-NvO2SN!+aa%!$]9'L4O2QN|!$]92Nv!$]9@!t}$O4O2SN}O!$]9,!s^$N}O!'^A;NjQNY!'^A$N?!#>3%!'^ARNq!zK,A!{M'NoQNpO4Q!#4W'NaQNeQNn!#4z0KO2SN!'hu0NgQNh!{N69!#6g+!~+@!#4=%H!#4=$O0!#4=@!/5I$!~7%!#4%C!#8d&Nk!#3i$!#824Nm!#3D'N!0Vt62Z!||/!u:7NS!#306O!'jJ$NbO4Q!#739p!&@'$!sb5!~g8w!~g;!#7+&!$aQ$M!y>&L4!$aQ'L!$aQ:N{O2SO1!'[m$!{x$!'[m+N@!#C@/!,P/0O2!'[m0N!&vU+!#L@$C9Q!#Ne%!$_D13QNRQ1rQNSO1SO3!'[m0NQ!tB0!,O,0O4!#D\+O!$^z$O3!'[m=2!,O&$O5!#D^3!sp$O2QO5!'Y[42!,O&%!'[m2NRQCC!t?$!'[m42Z!#G{$O6!u50P!u517!u5,!s@$!4IM+fx!#H>%O1SO8!'[|;2P!uG%9!uG57!uG&9!uG6!#nZ&!'[|8O6!#Sr2O8O1O3QO6QCH!t$%QO8!$_10[!uf&:!'Z}BQ1Tfy!uS+!t2%!$_@3O:!tQ-!$_@,!#T_$SO;!t4Gz!t42SO<!$_O3O;!t7,QO<O!$_O5]QNMO!$8o,!+x9%O=!#OM,O>!#OH%]!#OH1!$_B+O>QO=!'\8K`!t3&?!t3/@!$_B7O@O2SOAO!$_B<_!ss&!$%k-OC!vV<}!#OQ&OD!vY,EO2SO!+f{/1IQO!$#=$QO!&h~&SO!+g'AOF!sa,C\O2SO!sK0OEO1SOI!#oidOCQOH!skdBQO!$4V&OB!$_T5OEQO!#Td&O!&1X%11!s=%!$_T7O!+h;,O!#5w&!{X%?!#s:&O!+h6JO@!s_&!#s:fO?QO?!uA'?!$_T;OJ!#sB5a!yv&KO2SOL!y5&OK!&oN$OM!y0&N!#hB$!sG/!&oN-OOQCkQOLQON!sJ0GhO2SOP!#sB'OLQOL!#sB%OLO!#sB&!s=$!#sBEOMQOP!vKdK!u4$!vK%!ul$Q!&oQ;8O4QOO!&oQ7QLkO2SORO1O1SOSO2SOT!#sP-OTO1SOU!$_R'_!$_R1_!$_R-!$Wy$a!$Y`/!$TP&!$_\3!,H`&!sp'f!$_\4!+Db$!sp3{p!-G,$9!sd-1F!{/+!s>,!$V2%!,GC%OVO!$`J5!sW'!$YI&!sW%!$YL,!sh,O2QOV!$\o2!sB&!$YH5!,Gw%O!4ik$QOW!sk&!$YH/!,Gz&!$YH3!,Gk$SO!&q_%OX!$YH6!,H82!t|%!,G|$!$YH4K!sT2!t7%L!s<$!s0$!$YE4!sC%SOYeQOY!$`J%n!w~%!$cs-oQ!$cs1!'mN$O!$`J&!s5'!$`J1!s=%!$c}43!'o&%OZ!vY&Z!xv0!vY%!sK&!$c}43!'h$%O[!vY&[!vY6!sK&!$c}13!&$m$!vY4!s>'!$c}03!'C|%O\!s3$!v\4!sF+]eQO]!v\%30!$d$331Q!$d$031!$d$/!s5&SO^!v_3!s@&!$d'432!sY&!4nm$QO_!$d'5!sK&!$d'433!sd&`!v_&`!v_73!$d'634!$d'8!s>'!$d'035!t7&a!s3$!v_5!sF'beQOb!s]$!$`\~!$`\C;!$`\$Oc!']@$Od!$`\SOc!$`\dx!v~%2SO!':q%!#Bf-eO!$`\63!#wm&!$%l$!#Cr43:!s~/f!s~5fO!$`\~!$`\Ni2f!%]Q%!vM%!4X^$!$+2?OC!']63OCO2SOg!'$//ODO1!'$/$!s0$!$+,&OF!s_%OgO2SOheQCOQOhO1SOieQOiQD[QO@!#FG8Li!#Ip-j!#G{$D]QLvQ!+`E4!$`j$Ok!$`j0O@QO?!$`j1O@QOjO2SOl!#Hx'21O2O3SOmQ!$`j4Ol!u7&AO2SOnO2SOoO2SOp!$`j&OmQOp!$`j+O@!#AK%IQO?!'Ko$Oq!#J2+IQ1xQ!']/%Or!$`j+H?!t{%!$`j,OrQOq!#K\%`!s]&!$`j-Oo!$`j+On!$`j6`!sz$lQOk!$`j'!ut$!sB&k!'\t0OK!#J|-s!wR1!vP$t!#@v$u!#@6$Ok!#Dl+wO2SOv!$OM5[O!'\}0Ow!'\};!st&!+ix%Ox!']01b!#Ez%!'+n-OzO!#L;&Oz!#Mr+OxO!$@#5Os!y~,Ou!yl%{O2SO|!#M'2!,\W$QO{O!#M'&}!#EjA|!sa,!#M'$~!#M'/{O1SP0!#IZesQO~!#FzhOQ!#L{4{QP0!#G;%P!-Lo+!s=$!$`e7O}!#L{,!wQ'!#L{$y!#5d$P1O2SP2!#L~Jz!sb&!vb$P3!u`dyQO!':+&Oy!$`e5P4!$CQ%P2!#M+5c!z0%P5O2SP!#Vq&P!+vp$SP!,F/$SP8O2Q1VQ!sG/!#M+-P9QCkQP6QP8!sJ0GhO2SP:!#M+'P6QP6!#M+%P!0/B$!s1%QP6!#M+EP7QP:!vNcP5!u4$!xo%!ul$;!']-?P9!#M+9l!#7`$SP<O2SP=!#M%-P=O!$ASyX!#>b/!sSA!#?d$!'=UX1IQE>!{E&!&0E&IQP!,FI%P?!'=k5f!$AiLOv!#5N$O!'J>+O!,F<%OvO!'=k0Ot!#<b't!$Ai0OvQ!#f/%w!#a`%!sv'O|!sn'!'\}3OsO1QOuO3QOvQO!$rX+<QOzQOS!#7'$!#8D'!,v%$SP@!$r-5a!#8D1PA!']'B!,wB%PB!$Q8'P!%PC-PC!w/,C!#87+PB!#877zQO!ss$D!#8#-P1!s<$!}l&E!|]BD!sY$3!#7l/UO1SPF!#7lezQP3QP4QOUQPF!|~'F!#6o+UQPF!$`n7PE!#6o+!v1+G!vL&!zP%!s'$H!#6oIPC!sb&!#6o$I!#3GhP;!#6g4J!$`n%PH!#6g5d!#6g%KO2SP!#\$&P!#\m%P!#\m%P!#\m%!sG/!#6g/OQCkQPLQPN!sJ0!#6g$!#\m+PLQP!#\m&P!#\m+!s=$!#6gFMQP!#\mcPK!u4$!xg%!ul$Q!']'?P!#\m9!#W'$D!#Xj%!#6q$!vJ$S!#6q/S!#6qzk!#6qT!$pSW!#6f&P?!$p=5g!#6[LP!'lM$Q!#Df0!s9$P@!#6[2R!#6['R!#6[0P!#ud&P!%O%%!sv+PD!sn'!%QX3OzO1QOSO3QP@QPA!']3,PC!xB6!-#j&SPT!xE%U!#5|$Ok!#6+%!#H83^!#6r2V!']8;!}&%!#H,&P!#In-PW!#6/+W!$pY/d!#6i6P!#nC,PUO2O1SPXO2SPY!#6y/GQPX!#6y'Z!|oBY!sY$!|Z0PXO1SP[!#6ydPCQPIQPJQPXQP!->6%QP[!#6y'!s=$!$`{7PZ!#6y,W!#6y/!-#~&SP\!#6vJW!s_&!#lgf!#3S$PQ!#l_58O4QP\!#6p5e!#6p%]O2SP^!wm'!'V;$SP!5Mw$SP`!#6p%!sG-!#6p/aQCkQP^QP`!sJ0!#6p$b!#6p+^QP^!#6p&^!#6p+^QP^!#6pF_QPb!vCd]!u4$!x^%]O!']/@Pa!#6m>E!#6m,O2SPc!#6j/c!#6jzj!#6jS!$pbX!#6j+!$pb4h!$pbOc!#3i$!#CB0D!'|M%c!#6m1PT!#6m&!s0$!$pb0!$a7&P!1X[$!sz,PY!sr,!'];3PCO1QPU!$/V$cQPV!']=,PWQP<!#5^$OkQ2WQPV!'\}:PWO1QP<!$a$$!sk-?!{U&!#6;,dQPR!|m%Ok!5E{4p+02`!#7L2e!']/:PdO1QPR!$a7$Pe!$a74f!v;&f!#D$%fO3SPgQ!$`@1f!$a7$PhQPhO3SPi!$`@$PjO!$a76f!#Ys$PkQPkO3SPl!sG52!u`$mQPmO3SPn!su&oO2SPp!$a7'PgQPj!#]^%Pf!s_%!$a7$f!$a7&!tX$!}H'h!$a7/!so$!s/$lQPo!sJ'k!t%&n!s^-m!$a79f!$`I5fQPh!$`?4PkQPm!$a71PqeQPq!$a78!-%3%2g!$a7?g!%Hn%!s3&!$a40Prp+02\!']/-g!#gh$!ya-s!#4$5F!#Co/t!s_%Ok!']44!t0&Q!']4&PsO1QPt!$aF0]!']41h!tR2O1SPu!tT6G!tT0v!']9/2]QBqfBQPuQPv!']98i!t54!t20OVO!$aL;!']40j!soB!-0^&!']//m!$>W<!$>A1]!$<q,p!$L`$SPw!s;2XO2SPx!$=Y5!54j'Py!sV/\O2SPz!$>7;!58V'P{!$?X2!-t#$!tm,!4<o%P|!$Bh0]O2SP}!$@$=p+02Q!t5+!'Hu3!2',$Q0!t8-!1N0%Q1!t6/ZO2SQ2!t08!yC'IQ54fZ!$CF$Q3!&8q&Q4!$CI9f!sE%5!tH-!3TK%Q6O!$P`OR!uU'Q7!t33!3Q_$Q8!$Pj1[O2SQ9!uD>p+02!/Sx$Q:!$DI'!tw,!0H?%Q;!$DZ6l!s^%!u+?!zq'XO!$F_6QQ3O2SQ=!xn0!24h%Q>!u>/YO2SQ?!v7<!,62'Q!/EK6!$E10!$%X$!$PuBN!'c1%QA!#n9&SQBp+02_Q!$MW$^!'[,IA!$P`9!s%$K!1?g3!s$3SQ!'D{&Q!'D{$QDQ4Dg03Ji!&;16!1?;,!&;1-6V!s<$4HO4SQ!'E8&!uF'!53T%3K[SQFg03L9SQG!wd$4QQ=O3O1SQ!-{b4!$Pr'rO1SQIO1SQ!13Z'SQKO2SQ!$QL4AQ!$QD,QMO2SQN!53[1QO!v|5!&:g1QDO2SQ!&K02NzO2QQ!&K03Q!'E_AQ!'E_'QQO!$QQ,!s^$Q!&K0$!y'$!&:dIQA!zU,TO2SQ!1^c%Q?QQ@O4Q!#4r'P~QQ5QQ!/g<$QS!s\,^O2SQT!s{17QQ8!{^6!,&-&SQUO4SQVQ!~J@!#4h%[!#4h%W!$Q0@g!~<%XQ!~[%!#4TC!#99%SQYQQ:!#45$!#8_4Q<!#3k'!#8/$SQ!'jT3!}K$SQ[!t59!uF0T!$4/+!u>+SQ\!#3j0W!sA$Q1O4Q!#8#9p!$wZ$!se&]!#3IGK!#3I:Q6O4SQ!'GJ%p+02`!#K%$_!'Mr1!#Vr%!58}&QH!$XA&zQ!58Z,N!/$[$!58O1QOQ4ZQQHQNyQQKQQMQ!58J1QKO!-t;&QM!58J/27fZ!/f'%!xu%_O2SQ`!sA$!'4Z&n!{M3QSQ!zP+!y|Ff!$W{&SQ!'ql&Q!y_8QZQ!xV2Q\Q4\!ws+!ve0!vG'FQ!#4M%aQ4[O3O1QQLQ!#3N2!w88!&yU&!si+!{}+Q`!u$&!yK'`O!-w8%7Q!59b'!s]527f[Q!v`%b!sg2b!sg%f0O3!$xs%!sh;]!sh&c!vS+!5CT&QcO2SQe!sn+!wg'31!#46DP|!{B,WO2SQ!1+?$QPzQP~!#<I-`O2SQg!x?3!#4e%SQhQQ0QPyO!#Bk/aO2SQi!tJ7!|`-U!|`+jQQ[QQ]O4Q!#5-1!#4N427f^!v-&k!#4N1Q8!y-$O!#AgMVO2SQl!tT&m!#3o2n!w4%n!#Aj1!tK$o!tv>p+02o!sb%p!#4}'Q!'VM,!sM+3!-YR$Qq!tv>!#4z/N!#4z0!#4w0!1yG$!#9<0!#D80!#4\;N!#4\;!/X}-2cQ!5=K&!|a:bQ2Gf5!|a/i2g2K1pB112g!5=N'!{N8\!xF&r!|82r!|8%SQ!5<Z%F]Q11!$yA%!|612EO2SQt!sf$SQu!vz%vQ1!tE,g03LfSQw!0ae1!yl$!sd%!4Y,$QyO2O1SQz!5>E-0QQuQ2h!s+$iQQu!$Jp%j!$Kb1j!$Kb4l!$KbG!$DL&!sp'31!$Kb-O\O!$Jg5!$DR'!$G>+33Q!$G>0!$D@%O2!sj$!$CS13!$G4:!+RO%Q{O2SQ|Q1FQQ{!$G764!$G7:!+CJ%Q}!uI%Q}!$CV65!$G776!$G796!$G77!+4K$!s0$!$CS4!,+2%Q~eQQ~!vR&4!$G445Q!$G415!$G4&Oa!vR45!$G#:6!$Dh$R0O2Q1FQR0!$G#66!$G#:7!sd&1!vO%R1!vO77!$G#78!$G#98!$G#79!t7&!vR$9!vR5!sF'3eQR3p!'+s8?QBBQ!/cW/!'+7-2O2QJzQ11QJ{QJ|O3!'+6'O!'+j4F!s+$!5Q&$EO2SR4!sY$!sE0R4!',Z5!',$+SR5!#h>'!'+CD!'&QD!'%|D!'$fD!'$9-!/bOa!/bG$2x!$Ix$R6!0#B&7O2SR7O3SR8!#j=GR8!3~+1!'%xN!s+$!6$X$c!s+$!'%`3K6QK7QK8Q!'$s$!#q-&Q27f4!xI&9!u'&:!|0&!$7n$!#500!s+2!'%9E3;!'%9,3!'Sg%R!{h$!s'$?fnf5fmp+02Sp+02X!'%<3!tu&m!#rF$!tr%<!tr&<!tr&!'%P}!s+$eO2O2SR=!%2Y$!#;m%wQQu!#:J/Qt!#=1$O1SR>!#;X-Q!'G$$!s`-!uJ%_!wA&?!uM&@!/:l$SRA!#:{1xQ2h!s+$iQQx!#:{%k!#:{1k!#:{4m!#:{H2!#:{12!#:{$Q|!s^1~p!#:3,!#:s,4!#:s24!#:s&Q{!#7G34!#:s4!#9}$FQQ}!#:c65!#:c:!#9h$SR!u{&RB!#7:66!#:c77!#:c97!#:c78!#:c'8!#774!,>P%RCeQRC!vB&5!#:c46!#:c26!#:c&R0!vB46!#:c4!#9p$FQR1!#:V67!#:V:!#9[$SR!/'J%RD!vB78!#:V79!#:V99!#:V7!'_H%RE!s3$!vE5!sF'FeQRF!#4K2!#8p~!#8p~!#8pBR6!#8IH6!#8I~!#8I8R9!yf&9!#84h<!#84-!'Pj$SRG!s3$p+03@fof5fnp+02Tp+02Y!#84427fn!#5e%H!tj&H!#8+~!#8+4I!#8+11IQQxQA7O2QQx!#7>$J!#7|$Ao!sO0R@QR?O2SRKO1SRL!5b6'37!#89+`!uR&M!sw%RMO2SRNQ3~!|:+!sW%RK!s:$SRO!t1,RNO1SRPQ!#4-+g03MCQRKO1f0O4QRO!x]'V!tF+!5cm%RQ!sv$!/MB$!xV+SRRQ1Hf0!67N$!sX'!5ca$RS!tP&T!tg&RTQ1Hf2f3!sd'g03Md!5c[>!#^]$!s+$A!~B'R!yH$<!s+$Af0!v5&a!v5&U!#;H%VQRUf1O3SRWQ1HQRUQRVO!'[-,bQ!'Y-/!6Xm%!'['1b!'['1b!'['1bQ!'['0b!'['-b!'Y$1!#ZY+6!#giE@QP!+Nb$QQiQQm!#WC-eO2SR!5YA1VQQ!/z5%RYQQnQQ7!#ZL0fO2SR!%JN7VQQ!#ZB%R!'kq23!u-$SR\QQh!ss/cO2SR]!#Wp?!wZ$c!#UD$R^!#Zd2pQP{!#ZdGQ9!ti&_!ti3!0$s$R`!#ZW1dO2SRa!ti>p+034O2SRbO2SRc!#hY+~!#ZZ65!t4%d!tl9!#ZZ4S!#ZZ=R!25?$QY!t~/!tT$!+P`3!#`7%SRf!#ZxGS!#Zx;]!#Zx-hQQLp!$'9$!'6B03fc!zr&c!{|%!'ty%!03J$!s?$0QO_!$$D$1<!s%'y!$+p43!%_L%3;!$+p>3;!$+p,3;!$+p0p+030f3O3!$&V'31f4O3Q!6\w+p+03>!$3F439O2SRg!$3I/Rh!6]$/p+03?!#C:%!$TG23>O2SRi!se/!6]-/p+03@!$2a$Rj!tL6:O2SRk!tL1l!6]=/p+03A!$ou%!tL0!yT&`!$FV&Rm!tT2!#3A'DQ2;Q!6\U&!'2N6AQKq!#y712SRn!tu,CO2SRop+03!$z6$!w#$!w;$p!$|#$!sO'AO2SRp!s6,@O2SRq!s6,BO2SR!u7&f<O2SRs!6\t$p+02jp+02i!z4%!uY/!'I+&SRtQRsQ!sf'Q1IQA7Q27Q2Ef<!z|%SRup+02e!~5$Q=q!|=$p+02ap+02`p+02_p+02^p+02]p+02\OOp!#GI$!v<2!#|`0!s557T!vQ2!s$0SRvO2SRwp!#H`$!|J2!#@~=!#A86!s+%!#d[$!$>}$!#lB,:!#8gE7QQg!#3c$RXQR[O4SR!'4z,iO2SRy!#3V2P}!#3V%zQR\QQmO4O4SR{!s],jO2SR|!#5<8QT!sc&}!#5t26O2SR~O2SS!$/y,Px!sU%S1O4SS2!t2,gO2SS3!#6B?IQ27f2!#9+$S4!#9+0SS5QR`QQ!1$PHQ!$'B%S6!u'3!#pn$S7!#9/1hO2SS8!tl>p+038O2SS9O2SS!$/O+Qj!vl$S!1Zn&R!u^$!te:!#9$4W!#zX1S!5$X0S!1qF$S>QRfO4Q!#=Y'R_!#8hGW!#8h;YO4SS?!#8k+l!#8k%kQ2Gf>!#lL0h1K!zh$hi2i3EFL!s3$ii2j2f!-P|$j!#8t$Q1GQO^!#8uF:!#5d%:!#8u?:!#8u-:!#8u32o!#8u00!#8u5=!#7O+S9!#8%7!#8e&>!#8e:=O2SS@!#8e??!#8e$SAQ!#9f,9!#9&+!#8@;_!#5e&SB!#8@:C!#8@%RnQRrp!#7X5p+02nQ!#7@-?O2SSCQRpQ4K!#79+!#74$!}@$QRmQ4KQ!#8+&!#6|-!#U-%!$W}%p+02c!#6z%!#6u<p+02[!#6z$5Q!#5~$4!#5~w!%z[&A8!%zN%BnO2SSDO2SS!7$L$SQ1zQ1=!6S<$SFQ1<O2SSGQ1|Q!s4$Q1=Q>4QSFg03NDSSHQ1[f>!-\W%!|a&!1@#'>5!s+$6Q1DQ!2HV&O3SSIO2SSJQ2Gn10112A00021112@0!+Y\'7Q1GQQ_!xJ%KO4!tO,4b!sJ0!%$}%SLO4SSM!#`9%5SSN!'PW2A7QS!-4T$SNg03OISSO!$^b$A!$HY$?Q2]Q1>Q!5:&%!$q<$O3SSP!sE&!s/9nQ1?!#k#$O3SSQO3SSRfM!+KP-PVSSSQ1[!tQ$R!+=K&Q!+3]b2{QR7!#W~&!+3O:!#U%$A7!0h{+!tFa!#k2$R7QE<O!/ZS$}!tQG!|-%!$Z}&!tY,!sA'!$`v'SRO2!$X3$RO2eO8g03Q_SST!wp0jg03ReSSUQ>0!sX$SSV!#Dd,SW!$0x%=Q>4O1SSXQ3WQ>4QCCQS!//y$SXQ1SQ!{>7f0Q!zY:SSYQ!zI$!y}+^!t4$!0fl$!,^&%SZ!s7$!t&1!{}1!&$i$SS[!st2!'Ye&!5Gb'!si/4:!sT5IQSGQS!-9K%!sS0b!sS,!1]N,SZO3SS\g03SjSS]!s9$\Q!$ak$!#9v$!#jb$S\!#bM%dO4O6!}|2QSRO1O4SS^QS]Q1DQS^!si4DQS^!si0!#3,%QA8!-^O&ToSS_!s;&7QSWQ=|QSVQ>0QA8f!%+V$!%\~/SVO2SS!,Rz&!%\w+!s`$O2QS`!%|x5!x[$!%]6$1!'<x&A7!$Q;/S!-0u&<QA8QSaO3eO<O6i2k5ROimg!zg$k!#3L+K`!#3L%SSbQ7J!#3\'6!yf;!ur&=QSb!#5z$!#5O:!wx-!sqDE!sqL!0<=%8QBzO3SScQ>GQA8!#8I%3!u,4g03V=SSd!t6&cQ>0!tJ$I!z2$@SSeO5!t,$SSf!t{0!s5$QSG!%|N-3!54`0R{Q!#GI'S2Q!#FI'A9!#En+SS!6+f/S;Q!#D81!#Ce'SKO2SSh!#C]'!#BjD!$J><!$JD,!'^6$SS!+~,4S!2ba&S!2ba$SkQ=lQG;!2bW,JQ2JO1SSl!$J++S!2b_&SmQKnQBnO5SSn!+}L;RxQ!#KD44!0V1%So!#KD+QR|QSgO4SSp!vMILO2!vJ4SSq!vM%1!#OV3!$Jg+O2SSr!vl5O7SSs!$J1/SkO2SStO!$J10QLO2QStO3dSSu!$J4/S!2bY'SSv!$J78!vH$O4O2SS!']x/!sa$Sw!sa$x!+~>1>!zu&Se!#6H%!+}}=S!+}}DQYQQ!24z%RZQR_O4SSy!{/,R}QR`!vw$!#L{-!v$$!$HG0S6QS7QRYO4Q!#M='A9QRc!#Lo'{!#NSD!#Qo$SS|QS!$IU%!yD5S<!#Mq+!#Q_$S!#Q/&R!tf$!-`@Gp+01X!#Mq1T0QShQS1O4Q!#Q>4!#eD%ST1!#MoGX!#Mo7ST2O2!~i$ST!2\C%!+z,$m!#4w%QLQ4YO3ST!~F&2GO5f?!%sm3SsO2g03WKST5!#6C%!#5&$!y3,O5ST6!#;p$QSLf0O7!'d[G!xj/So!xj-SzQ!x01S}Q!w12T0Q4:!v^+!uW'ST7!uX%!|t%lQ2Gf?!$Ki3;!tv%g03XXST8!uK&!u82O5!2cL,3:Q!~='!}v7!#5d9!&&X:!s%%!2~]1ST!1rm4T!1rm&T!1rm$T;!1Q6/!'lh-T!1rm0!&&c'3S!s<$BnO4ST!1rh0!#5DCS:!#5<1ST=O4ST>!#5?8!#5B$IO1ST?!#5G,T@!#5G6!#5D/T;O2ST!-b=2SrO2QTAO3dSTB!#5D/T!1rc'STC!#5D8T!-bC'TD!#5D-!sa$TD!sa$E!zd6!yW'!u+%!yW<!'g\$S9!#>I$TFQS9!'^6%TF!#@o'p!$&$$GO2ST!s'$H!sM8!#DX&!%bl%2O2QTHQ7MQS9Q!0Qk/!ss&O6!%P\&<QC6QTG!sA%C7!s-$O1O6O6!'i:,3:Q!wx'!wQ7!zzCA!zz3!2[w0STI!zu5J!zu'J!zu%K!zu0!,<e-!sd$!zu,!#>+'Sl!zu-L!#=yGSoQ4b!#=h1Q2GQT=!#@W&!#=04!zg,STMO2STN!zjEKO2STO!zj2T@O2QTO!ym$P!zj1K!zj,Q!zj:L!zj+R!zj0KO1QTR!sa$S!#6PV4:!#6PPS<!#6P1STT!v[%mQ!v9%!{wB4K!{w&UQ4K!{P'U!{P,4n!{H'!s9+1G!s9'7MQ4K!{X-!sA+!1Vp+!s\+TM!#WS%Q1!+%y+R!+Se,I!y5$nO!&67&TN!#;3%Vg03Ye!sg+6STW!#Kz%TVQR!1=B%STX!|N,!w/Gb!w/&STY!w2/!v]A!}14!#l}4!#Gz14!s;4!sG1!-t$$!s$AST!6Ut4T[!}h'[!}h%\g03[0!#HZ+15O1!}l-Z!}l-3!+%-$T!7[T4!u#1Kg!t\9^Q2^QT]QT!4t+$T_O2ST!6V86TY!#BY&nO2STa!w+0STb!w/%Rw!zf7STc!}|1\O2STd!}|3NO2QTd!}#$e!}|1\!}|,f!}|:!6Uj'T!4rr/!sa$Tg!sa$hg03[\STi!}{9!uX+TVO2STj!y^6!{4+3?QT]!s2$_O3O3STk!}V9!#:y,!v@&!sPBTcO2!+$zSQhQR!4b^%S3QT1O4STlQ!#I,'!|1%S1!|1%mQ4!#R+0!#HR$R[O4STn!#7x+A9QR!#HG'To!#IID!$x+%TpQS<!#II%!#sN1VQS!-tO+!}i'!1UT/!~P$O2STrO2ST!/-[>!#IV/!,V81STtQS~!#Ki1Rz!#IEGY!#p6;jO4STu!u'%v!y$%n!x=&mQ2Gf!39S6TVQR!+97$!$rU=TmQTaQ!w%'!t&+!$lW$!t%:<QTkQRwg03\hQTMQRv!}|$!/|7%QRvO2O5STwO4O5f2f?Q@[QRbQT2fAf@fOfEfFfGfNO;OBi2l3sf!%p:$lOBOBOB!s2%!t7$h!s+$ifdf0fcp+02<O!$>'$U!,4&$!$4_&cQ!$5L5c!$5L1c!$5L1c!$5L1c!$5L-c!$5L2!sM+d!t:7d!t:2d!t:2d!t:2d!t:/d!t:0!#q%+8!$j9E{!#{^&QR]!#Pb1R_QQq!#[W%Q!#yJ1T1QRc!$76$!$7%4!{I0IQ27fe!#{R$Tx!$5X1!|K21!zj%!,BS%!}i9RzQRd!}X&!$7o1VQS!,>6+QY!u-%!1AYE!}=%U!$4b=Tx!|T+Q!$6U'RY!}JHU!}J;!$6i$O!#^k%j!#^k%iQ2Gf<!|A-3f!0N#%fe!yP-!$4I%!#<M%!$4N,!$D`$!+Yi%!#zaE!-R/%3=!#za?=!#za-=!$4X42!#za03!#za5!%a:'kQTr!$2}/Ty!#zd3A!#zd1Rq!#zW?B!#zW$Tz!$4>5<O2ST{!t?1|!#z|3C!#z|=!+I]&ST}!#z|:F!#z|+!tG+EO2ST!$Qv$!wY$p!$3r0QRo!$2V'p+03DO2SU0Q!$3D-lp+02k!y4%!t_/!+;%&SU1QRsQU0Q!$3&$gp+02f!#{-%!#{;$p!$34:!#{-$8!#{-%!+Jn3!$2-o<!#478!#=}/6QRc!#=}&U!$0=,lO2SU!#4A&!#=y-S5!#=y+!#33-TqQ!#<j1TtQS>!#<?'!#;L$!#;I&!}'%!#:F33!$+W$!$+P$!$+J0!}%&O`!|lG!+/K%3<!|l@<!|l/<!|l51!|l12!|l6?Q!$<S,7!$'9+!|T0SC!|T@A!|T%U4Q!}H-9!|q,!|/0Rt!{r;E!{r,U0p!{`6p+030QRrQRpQR!,h{-!+pR$U5!{h,!{c%p+02iQT}QU5!sW-!$'s-!1j=+!$'x$fp+02e!{p&!{k=p+02]!{p%7!{p&6Q!$'x~!ub,!#N?3A6O1SU!s'$7O1SU!6s0+U9O2SU:QSDO2SU!,]c&!#tI=@!$+7&!$'dD!{4&!$'i%U<!$'i-!#:|$U5O2SU=!sZ5!$'y%U>O4SU?!$'y'U@!#Sx2U9!$'y&U@Q!$'t$?QU9!$'t0!#P7,>!x>-3QSQO3SUAfO!$'R'Q!$'M$U9QUA!$'Mn!$n$$!w4%BO!$'XGU9!$'XpUB!$'XSU9!$'X;U9!$'X+UA!$'X0Q!$'S$!wO+jQ!$'N$UAO2SU!3P0,SUDO4Q2RQ!$'F-UC!$'F9SYQ!y[$!y#+!$&{1!~D,E!$'$5S[!sd2!#Z\&U5!{\64:!sT5IQSGQU!26`%!sS/U=!sS,!$&k,UEO3SUFQ!$&f$UF!zG,I!#8<,O2SU!$hK%!#eI%UFO!1w<+!$'$8UAO1O4SUH!$'$%UH!t'+!ss0DQUH!ss5!~$&QU:!~%&_!s6&9QUDQ=|QUC!wu$:!$',6UCO2SU!&Vj&!$',+U!+A1%UI!$',5!xB$!$',1!yX%!$','U!-gp&<QU:QUJ!$',%!$&|2!vA&:O2!$'+&UKQ7J!~g+!$'+B?QUK!#4o@!x9-!sqD;!sqL!#Xp$U:!#bh$ULQ>GQU:!$'+;!#t{%?QUL!#t{&!st$SUM!tj0!s5$!$&s2!#AA0U2Q!#@s7!#Kv1U!'#i&SUN!#X/,UO!#A7C!sf&<O2SUP!#ABMQSkQ!$%_=!#CI-!tz+U!&|2%UQ!#CZ+QU3QUOO4SUR!txI>O2!tu4SUS!tx%!#vH$!#C<2SUTQSuQSvQ!$#t3@!wj+!#3Q%!$#tajQR!%[B%S8QRzO4SUU!x0,S|QRd!u4$!$#t-mO2SU!,x-0!#\]$R_!#\]-UNQS0!#\O&UW!#]QC!#^{%SUXQS~!#Rw$!wY5Ts!#Rw'!#H2&!#ag'{O2SU!$dB9!#S,4!,|e2U[QUPQR[!$%;-R}!#RxGZ!$#c8U\O2!{@$SU!$`F&5p+02oQ!$#U$n!$#U$A!$#U3UTO2Q!$#P1!xg,O5SU^!#8U$QU>!$#PK!xF/UQ!xF-UVQ!wd1UYQ!ve2U[Q4:!v:+!uD'SU_!uE%!{+%nQ2Gf!3Hn6!tv$Q!$#K'!u32!$#K0<Q!|%?QT;Q!#}X1!}=%TvO4SU`!s`%!#x1$!|c3QTBQTCQ!#{87!u?'!s`%!u?<!#r?$Rk!#6U%aQRk!#r?%Ua!#9''p!$RG$GO2SUbO2SUc!sM8!#9R%RkO!#{8'UcQ7MQRk!#{81:!#{86Ub!sA%!#{8$:!#{84<Q!v,?QTKQ!#yJ=!#5d-UQQU=!#5S1!#dP/!#r6%!w65PQTQQ!#w\I!z\24:!z\QTs!z\2SUd!tm%o!tm&!xCBU5!xC&eQU5!wt'e!#>H35!wt,!sA+!#]R'!#wi'U5!#wi/!sF/6O5QTWQ!#vZ-=!v,EU=!v,&SUf!v0/!u[AQT\Q!#sL7UfQTa!sk0SUg!sn%!#sA$!vK3SUhQTeQTfQThQ!#qp:UfQTj!ti7k!wF9!}5-g!sPHUh!#qLVmQRa!#g?%yQR}O4SUiQ!#:]'!v{&!+{#$Uj!#qL2!#:&$T1O4SUk!{z-NQS7!#9w'l!#:yD!#<R$SUmQT!2dn$!xM,!sK+U!1gk+!x['!4gk&S@O2SU!7~E?!#:y-[!#:y2pQUZ!#=41!$dw0!#:y;!,~0;RfO4SUq!tv%r!xZ$30!x0&oQ2Gf!3GD6!#q?GUj!z\$!vt&!t&+!#q?$!t%:!#q?%Q!#py'AQ@[QR~QU\fCfBfQfGfHfIfPO;!#pf&!#pr;ff0fep+02>!#pr8e!#oI1e!#oI1e!#oI1e!#oI-e!#oI0!sK+f!s{2f!s{2f!s{2f!s{/f!s{-!$n;=!$L_:!y`9IQ27fg!#oV$Us!#oV1!$l#7!$Ie=!sz%Us!yQ+!$M9H!#mL/g!vA%!#mG%!5Xn'1f0QR0!#cJF?!$f\+!#cJ7SA!sG+!#c@34!#c@05!#c@5!4$+,!$h,0SUt!#cX3C!#m-2r!#cX?!+xj%Uu!t2,!$zx0SUv!#cp3E!#ly=d!#k@'w!#d,:H!#ly5GO2SUxp+037p+03!un$!#m',QT~QU0!sU,FO2SUy!#ly/np+02mp!$9C-!t_$e!t_+zQRsQUy!#ly%!$yj%!#d/$!#d<$p!#m':!#d/$:!#d/%9Q!#ly~>!#@V9!#9R,TpQS0!#9R'!$wD,nO2SU!#M='!#9N,S5!#9N+!#A&/nQ!#8L1UpQS>!#7y'!#7-$!#7'&!|X%!#6$3!#ly=PQOa!|PG>!yp&>!#lt?>!#lt->!|Z53!|Z14!|Z6AQ!#u1,7!#l$+!|B1p!|B@C!|B&}Q!}6-9!|_,!|&0U1!{m;G!#lt,yp!{[6p+032QU0QRoQT!3vC'PO2SU~!{^,!{Y%p+02kQUwQU~!sR-!#lo-PO!#lj'!$r:%!{a%!{\=p+02_!{a%9!{a&8Q!#lj~!#lj2AQ!#lR,V0O2SV1!#lR$V!$?B&!#]o=B!#lRLP!#lM&V3!#lM5~O2SV4!sU0!#lH%V5O4SV6!#lH'V7!#lH2V0!#lH&V7!#lH%AQV0!#lH0P!#lC&P!#l>+V8fQ!#l>2V0QV8!#l>t!vx%9O!#l>GV0!#l>pV9!#l>SV0!#l>;V!+UK,V8!#l>7!wE+!#l>&V8O2SV!-T$,SV;O!#l>3V:!#l><!yL$!xu+!#l>1PO2SV<!#l98!s_1!#l9'~!{C64:!sT5IQSGQV6!#l94V4!sS,!#l9,V<O3SV=!#l9%V=!z8$!#l4$!tt$!'5l&!#QJ$V=O2Q1P!#l&9V8O1O4SV?!#l&%V?Q1PQ!si0DQV?!si0!}N&QV1!#kx-B!{>$;Q=|QV:!wW$1!#kx6V:O2SV@!#kx3!s`$O2QV@!#kx5!w|$!#kx1!y:%!#kx'V!1{\&<QV1QVA!#kx?V1!#kx+VBQ7J!~?+!#kxBAQVB!#4=@!wx-!sqD2!sqL!#kx$V1!#W+$VCQ>GQV1!#kxBAQVC!#kx'V3O4SVD!tj0!s5$!#kx2!-X70U{Q!#?r7!s+&!#J4&!vq$3VO4SVE!#R[,VF!#@6C!sf&3O2SVG!#@AM!#kxA!#BH-!tz+V4!tr&H!#BY+QU|QVFO4SVI!txI5O2!tu4SVJ!tx%!#bu$!#B;2SVK!#kx:B!wj+!#38%!#kx`RfQR!8Zz%R|QS6O4SVL!x0-XQS7!u4$!#kx-oO2SV!4;A0!#W1$Rz!#W1-VEQS!#__&SVN!#W}D!#YO$SVOQU!2Hi%!wY5Uo!#W}+!#G1$V!7@^&RiO2SVQ!t'9!#W}4\!#W}1VRQVGQT1!#m?-S|!#W}G\!#kx8VSO2!{@$SV!,Cz%O5p+031!#kx$30!#kx$C!#kx3VK!#kx4!xg,O5SVU!#8<$QV5!#kxK!xF/VH!xF-VMQ!wd1VPQ!ve2VRQ4:!v:+!uD'SVV!uE%!{+$!uE$f!3f;6!tv$!#kx+!u32!#kx0>Q!|%?!#kx5!}=%UrO4SVW!s`%!#hq$!|c3!#kx>!u?'!s`$!u?=!#f[$T{!#6U%XQT{!#f[%VX!#9''p!$9p$GO2SVYO2SVZ!sM8!#9R%T{!#g&+VZQ7MQT{!#kx1<!#kx6VY!sA%!#kx$<!#kx4>Q!v,?!#kxA!#5d-VHQV4!#5S1!#_1/!#gT%!w65!#kxN!z\24:!z\QUo!z\2SV[!tm%1!tm%!xCCU~!xC&\QU~!wt'\!wt3U~!#kx6P!#ks-~!#ks/P!#kn;?!u{EV4!u{&SV]!u~/!uQA!#kn;V]QTa!sk0SV^!sn%!#ON$!vA3SV_!#knDV]QTj!ti7k!w<9!}'-^!sPHV_!#knUS1QR!#iw%SzQS|O4SV`Q!#:S'!v{%T!#?[%a!#kn2!#9x$R}O4SVb!{p-EQS<!#9m'c!#:oD!86Y%VdQUo!#:o%!$^<3VQ!#:o+!x[&!3kx&SCO2SVf!t'9!#:o4]!#:o2gQVQ!#=&1Tp!#:oG]!#kn;YO4SV!%4;$Vi!xZ%2!x0&1Q2Gf!3cp6!#knGVa!z\$!vt&!t&+!'O,$!t%:!#kn3CQ@[QS9QVSfEfDfSfIfJfKfR!#knEhf0fgp+02@!#kn8g!#ja1g!#ja1g!#ja-g!#ja-!sI+h!si2h!si2h!si/h!si+!$OW=!$56I!#4t+7fi!#kJ$Vj!#kJ2!$O[K!sz/Vj!y,+!$OkL!#kJ'i!v/%!#kJ$?!#kP$!#kJ&D!#axFA!$My+!#ax7U4!sG+!#an36!#an07!#an5D!#kJ,!$OJ/SVk!#b-3E!#b-1U0!#b-?!,Z>$!#kG,!$Z%/SV!%fZ4G!#kG=f!#if&V!%fZ;J!#kG5IO2SVnp+039p+038p!#kQ0QUxQUy!sU,HO2SVo!#kG-!%U{/!t_/g!t_+pQRsQVo!#kG%!$Ym%!#bd$!#bq$p!#kQ:!#bd$<!#:<%;Q!#kG~@!#?}9!#9',UmQS:!#9''!+1%+30O2SV!8zW&!#9#-S5!#9#+!#@Q/eQ!#7}1VgQS>!#7R'!#6_$!#6\&!|U$!#5Y4!#kG<?RQR1!|MG@!yp&@!|M:Rj!sG+!|M45!|M16!|M6CQ!#sM,7!#jI+!#k=0o!|5@!,f-%VsQ!}%-9!|R,!#k=0z!{c;I!{c,Vop!{Q6p+034QUyQT~QU!6:i&?RO2SVt!#k=+!{O%!#5+$VmQVt!sR,!#k=-!4Cl$!#k=$!$Y\%!{W%!{R=p+02a!{W%;!{W&:Q!$Y%~!$Y%5AQU7O1SV!3>J'SVvO2SVw!#kE%x!y_$!#]<?D!#kEK?R!#kE'y!#kE4VtO2SVz!sU0!#kE&{O4SV|!#kE+}!#kE3v!#kE'}!#kE%CQVv!#kE/!4LN$!s/$!#kE,~fS!#kE3vQV~!#kEuvO2SW0O!#kEHv!#kEpW0!#kETv!#kE<v!#kE,~!#kE7!wE+!#kE'~O2SW!#;7-W2O!#kE3W1!#kE=yO4Q!xu+!#kE0!}n$W3!#kE9!s_0!#kE&Vt!{C64:!sT5!#kE$|!#kE5z!sS,!#kE,W3O3SW4!#kE%W4!z8$I!#7M$O2SW5Q!#kE-W4O2Q?R!#kE:~O1O4SW6!#kE%W6Q?RQ!si0DQW6!si0!}N&QVw!#kE-DQVvQW2Q=|QW1!wW$w!#kE6W1O2SW7!#kE3!s`$O2QW7!#kE5!w|$!#kE2v!#kE/W8!#kE+wQW8!#kE@w!#kE+W9Q7J!~?+!#kEBCQW9!#jRA!wx,!sqCVx!sqL!#kE%w!#VQ$W:Q>GQVw!#kEBCQW:!#kE+yO4SW;!tj0!s5$!#kE2!8/G0VqQ!#?p7!s+&!#kE'w!#P3&W<!#R2,W=!#@4C!sf&yO2SW!#@?N!#kEA!#BF-!tz+V!%S;%W?!#BW+QVrQW=O4SW@!txI{O2!tu4SWA!tx%!#c?$!#B92SWB!#kE:D!wj+!#38%!#kEaYQS!/_T$QU3QTpO4SWC!x0-O!wc$zO!#kE-3!}J$!6p?0!#V`$S6!#V`-W<QS~!#VR&WE!#WTD!#X~$SWFQVQ!#WT$!wY6f!#WT'!#G/%W!8lZ&RqO2SW!8sd:!#WT3!/$]1SWIQW>QR}!#ld-UX!#WTG!/$c8SWJO2!%9y$WKO!#kE,3!#kE%2!#kE$E!#kE3WB!#kE4!xg,O5SWL!#8<$QV{!#kEK!xF/W?!xF-WDQ!wd1WGQ!ve2WIQ4:!v:+!uD'SWM!uE%!{+%2Q2Gf!3yD6!tv$!#kE+!u32!#kE0@Q!|%?!#kE5!}=%ViO4SWN!s`%!#jc$!|c3!#kE>!u?'!s`%!u?<!$X?%i!#6U%OQRi!#f$%W!9=t'!$8A&GO2SWPO2SWQ!sM8!$X?&i!#fO+WQQ7MQRi!#kE1>!#kE6WP!sA%!#kE$>!#kE4@Q!v,?!#kEA!#5d-W?QVz!#5S1!#^`/!#g'%!w65!#kEN!z\24:!z\QVf!z\2SWRO!$Bc&N!xCFVt!xC&SQVt!wt'S!#>H3t!#kE5?R!#kE,Vt!#kE-!sA'!#kE5A!u{EVz!u{&SWT!u~/!uQA!#kE;WTQTa!sk0SWU!sn%!#OV$!vA3SWV!#kEDWTQTj!ti7k!w<9!}'-U!sPHWV!#kEUR[QS8!#:v%VQUXO4SWWQ!#:S'!v{&!-LZ$WX!#kE2!#9x$S|O4SWY!{p-<QTs!#9m'Z!#:oC!#<H%SW[QV!4y;$!xM,!sK+WH!#kE+!x[&!'6[&RpO2SW]!t'9!#kh%B!#:]'^QWH!#<p1Um!#:]G_!#k3;_O4SW!#=W%`!xH%4!wv&3Q2Gf!3w26!#k3GWX!zJ$!vb&!t&+!#k3$!t%:!#k33EQ@[QRkQWJfGfFfUfKfLfMfT!#k3Ejf0fip+02B!#k38i!#j81i!#j8-i!#j8+!sG+j!sW2j!sW/j!sW&!$ME=!$3}I!#4>+7fk!#jg$Wa!#jg1!$MIL!sz/Wa!xa+!$MYL!#jg'k!uu%!#jg$2EQ!#jg-E!#a@FC!$Kl+!#jg8}!sG+!#a@38!#a@09!#a@5F!#i^,!$M=/SWb!#aX3G!#jg2y!#aX?H!#jg2!%FD0Wc!#am3I!#jg=h!#i-&Wd!#b&:L!#jg5KO2SWep!&x<&:p!#jq0QVnQV!&Qs,JO2SWf!#jg/!%<r-!t_/i!t_+gQRsQWf!#jg%!$W[%!#b6$!&R-,!#bE6!#b6$>!#9^%=Q!#jg~!/Ol9!#8M-VdQS~!#8M'h!#LH+!u]$!'<c&!#8I-S5!#8I+!#?s/\Q!#7G1W^QS>!#7-'!#6;$!#68&!#QN$!#553!#jg<2EQR!%NlGB!yp&B!|M:Tz!sG+!|M47!|M18!|M6EQV!%Dt4F!|52T~!|5@!-L]$Q!|~-9!|O,!{u0Vp!{`;K!{`,Wfp!{N6p+036QVoQUxQVnQ4Y!{F,!&Zc-WdQ4YQV!#s8'!#jY,2EO2SWjO!#j\%!$WI%!{L%!{G=p+02c!{L%=!{L&<Q!$Vs~!$Vs4!#jT,WkO2SWl!#jT$Wm!yL$!#\K?F!#jTK2E!#jT&Wn!#jT44YO2SW!%HX&WjO2SWpO4SW!6>4'SWr!#jL2Wk!#jL&Wr!#jL%EQWk!#jL/2E!#jL%2E!#jL+WsfU!#jL2WkQWs!#jLt!vp%tO!#jLGWk!#jLqt!#jLSWk!#jL;Wk!#jL+Ws!#jL7!wE+!#jL&WsO2SWu!#:t-vO!#jL4u!#jL<!yD$!xu+!#jL0!}%%w!#jL8!s_1!&Gk'Y!{;64:!sT5IQSGQWq!#jL4Wo!sS,!#jL-wO3SWx!#jL&xQ2EQGkQ!#jA/xO2Q2E!#jA9Ws!#jA$y!#jA&y!si4DQWy!si0!};&QWl!#jA-F!{3$vQ=|QWu!wL$l!#jA7uO2SWz!#jA4v!#jA%z!#jA6u!#jA4Wk!#jA0{!#jA'WlQW{!#jA?Wl!#jA,|Q7J!~4+!#jABEQW|!#4&@!wm-!sqDm!sqL!#jA$Wl!#UM%}Q>GQWl!#jABEQW}!#jA'WnO4SW~!tj0!s5$!#jA2!8:|0WhQ!#?J7!s+&!#Ia&W!49=&SX0!#Q-,X1!#?fC!sf&nO2SX2!#?qM!#jAA!#Ax-!tz+W!&go%X3!#B1+QWiQX1O4SX!txJpO!tu5SX!$%I%!#a>$!#Ak2SX6!#jA:F!wj+!#3,%!#jAa_QR!,B3$QU|QUmO4SX7!x0-FQTs!u4$!#jA-3O2SX!%p%0!#U\$Tp!#U\-X0QUZ!#UN&X9!#VPD!#Wz$SX:QWH!#VP$!wY6!0QG+!#Fa%X!&kC'rO2SX!t':!sI&m!z5+=QX2QS|!#kN-VO!#VPG`!#j/8X>O2!%2\$X!%$z%!#j/$5!#j/%4!#j/$G!#j/3X6!#j/4!xU,O5SX@!#7w$QWp!#j/K!x4/X3!x4-X8Q!wR1X;Q!vS2X=Q4:!v:+!uD'SXA!uE%!zr%4Q2Gf!49[6!tv$!#j/+!u32!#j/0BQ!{o?!#j/5X!#YI'SXB!s`%!#g$$!|Q3!#j/>!u?'!s`%!u?<!#j/%q!#6C$XCQRq!#dj%X!#Ey'!$7G&GO2SXDO2SXE!sM8!#j/&q!#e9+XEQ7MQRq!#j/1@!#j/6XD!sA%!#j/$@!#j/4BQ!v,?!#j/A!#5R-X3QWo!#5A1!#]\/!#em%!w65!#j/N!z\24:!z\QW]!z\2SXF!tm%5!tm&!xCB4Y!xC&GQ4!3o=&XG!wt34Y!#j/5!&p4'Q7MQ4!3oM-!sA+!#j/5C!u{EW!#yY$O4SXH!u~/!uQA!#j/;XHQTa!sk0SX!zl$!&q\/!vA-SXJ!#j/DXHQTj!ti7k!w<9!}'-I!sPHXJ!#j/UT1QR|!#8f$VMQVOO4SXKQ!#:A'!v{&!'x~$XL!#j/2!#9f$UXO4SXM!{p-0QU!{p'SX!$j?E!,WC%XOQW!0$'%W!,NF3X<!#:]'!x['!$j?'oO2SX!$j??Rt!#:]'RQX<!#<^1Vd!#:]G!/QX;RzO4SXS!td%!&;G$36!wv&5Q2GfH!|^6!#j/GXL!zJ$!vb&!t&+!#j/$!t%:!#j/3GQ@[QT{QX>fIfHfWfMfNfOfV!#j/Elf0fkp+02D!#j/8k!#iF-k!#iF&!sE+l!sE/l!sE$!$Ka=!$2CI!#3W+7fm!#ic$XU!#ic2!$KeK!sz/XU!x=+!$KuL!#ic'm!uc%!#ic$Jg!#ic/G!#`<FE!$J:+!#`<7Vs!sG+!#`<3:!#`<0;!#`<5H!#hZ,!$Kc/SXV!#`T3I!#`T1V!$L=@J!#ic1!$U{9!#`i&K!#i`=!-n#&SXW!#`~:N!#i`5M!'[%$=p+!'Qj%!#ig,QWeQWf!sR,LO2SXX!#i]/!#z=$p!xX$!t\/k!t\&QRsQXX!#iZ%!$Un%!#a4$!&0D,!#aC6!#a4$@!#91%?Q!#iZ~D!#>r9!#7x,W[QUZ!#7x'Y!#Ka+4O2SX!%[8&!#7t-S5!#7t+!#?F/PQ!#6r1XRQS>!#6Y'!#5f$!#5c&!|L%!#4`3!#iZ5SX[!#Xc%JgQR;!|GGD!ym&D!#s+:u!sG+!|G49f3O3SX\!|J,:f4O3SX]!|M2GQWcO4SX^!|82H!#ru2x!zu1SX_!|;2!/4w$QXVO4SX`!|%2J!|%2Wg!su3a!x_,M!{o,XXp!{`6p+038QWfQVnQW!%_O&JgO2SXb!{c,!&8u-XWQXb!sR,!#iz-JgO!$UU'!$V'%!{i%!{d=p+02e!{i%?!{i&>Q!&/X~!&/X8AQU6O1O1SX!5pY'SXdO2SXe!#j+$Xf!ys$!#\6?H!#j+ASX!:}5%Q27QJg!#j/&Xh!#j/4XbO2SXi!sU0!$U]%XjO4SX!9=='SXl!#j72Xd!#j7&Xl!#j7%GQXd!#j7/Jg!#j7%!wz$!#j7%XmfW!#j72XdQXm!#j7t!v{%!-C\'!#j7@Xd!#j7pXn!#j7SXd!#j7;Xd!#j7+Xm!#j77!wE+!#j7&XmO2SXo!#<Q-pO!#j73Xo!#j7<!yL$!xu+!#j70!}v%q!#j78!s_1!#j7&Xb!{F64:!sT5IQSGQXk!#j74Xi!sS,!#j7,XqO3SXr!#j7%Xr!z8$I!#7d$O2SXsQ!#jB-XrO2QJg!#jB9XmO1O4SXt!#jB%XtQJgQ!si0DQXt!si0!}Q&QXe!#jB-H!{>$pQ=|QXo!wW$e!#jB6XoO2SXu!#jB3!s`$O2QXu!#jB5!w|$!#jB1X!2yO0Xv!#jB'XeQXv!#jB?Xe!#jB+XwQ7J!~?+!#jBBGQXw!#iO@!wx-!sqDf!sqL!#jB$Xe!#U`%xQ>GQXe!#jBBGQXx!#jB'XhO4SXy!tj0!s5$!#jB2!#cM0XYQ!#@27!s+&!#J@&!vq$!#OT$z!#QA-{!#@NC!sf&hO2SX|!#@YM!#jBA!#B`-!tz+X!&a;%X}!#Bq+QXZQX{O4SX~!txIjO2!tu4SY0!tx%!#aQ$!#BS2SY1!#jB:H!wj+!#38%!#jBazQS!'jm%VrQVdO4SY2!x0-:QUo!u4$O4SY3!#Eb+5O2SY4!uh1OQW]!#k,$Y5!#[D,zQVQ!#Ug&Y6!#ViD!#X;$SY7QX!&eO%!w_6!%-9+!#GO%Y8!w6&U0O2SY9!t'9!sI%T}!z;'Y:QX|QUX!#kU-WF!#ViG!/wI8SY;O2!%16$Y!7W@%!#jH$7!#jH%6!#jH$I!#jH3Y1!#jH4!x[,O5SY=!#80$QXj!#jHK!x:0}!x:,QY4Q!wR1Y8Q!vS2Y:Q4:!v:+!uD%SY>O4SY?!uH%!z{%6Q2GfI!#Y55!ty$!#jK+!u62!#jK0DQ!{x?!#jK6~!#Ye&SY@!s`%!#gD$!|Z3!#jK>!u?'!s`%!u?<!#jK%r!#6L$YAQRr!#e-%Y!-NG'Ip!$7'$GO2SYBO2SYC!sM8!#jK&r!#eU+YCQ7MQRr!#jK1B!#jK6YB!sA%!#jK$B!#jK$SYD!#jN-DQ!v0?!#jNA!#b:/}QXi!#5M1!#]{/!#f4%!w95!#jNN!zb24:!zbQXQ!zb4E!tm%7!tm&!xFBXb!xF&FQXb!ww'!'/x3Xb!#jN5Jg!#jN,Xb!#jN-!sA'!#jN5E!u{EXi!#6s'G!u~/!uQA!#jN;YGQTa!sk0SYHp!&X22!vA-SYI!#jNDYGQTj!ti7k!w<9!}--H!sPHYI!$UWV}QU!$iO%WDQWFO4SYJQ!#:J'!v{%U!1PY$YK!#jN2!#9l$VOO4SYL!{p-zQVf!#9a'M!#:cC!#<B&X!$iE%X!&nW3Y9!#:`'T!72U-T~O!-81?U!%\m&QY9QUm!#kO-W[!#:WG!/zN;S!0@d&YN!x9%8!wg&7Q2GfJ!|O6!#j?GYK!z;$!vS&!t&+!#j?$!t%:!#j?3IQ@[QRiQY;fKfJfYfOfPfQfXO;SYO!#jBCnf0!+F?$F!#jB0!#g;&h!#g;+hQ!#]s+h!#]s4X\Q!#\e$X^QX_QX`Q!#[3ehO2SYP!#[3;YP!#[39h!#[3~!#[3xAQ!#Z~,YQO2SYR!#Z~$Y!0K/$!#R11!#ZN-h!#ZN&YT!#ZN4YPO2SYU!sU0!#ZN%YVO4SY!6U-'SYX!#ZN2YQ!#ZN&YX!#ZN'YQ!#ZN0h!#ZN&h!#ZN+YY!#ZN4YQQYY!#ZNt!vK%Z!#ZNHYQ!#ZNpYZ!#ZNSYQ!#ZN;Y!/'3,YY!#ZN9!wE&!#ZN&YYO2SY!7$g,SY\!#ZN4Y[!#ZN<!yL$!xu+!#ZN1!}9$]!#ZN8!s_1!#ZN&YPQ!#ZN7!sT4IQSGQYW!#ZN4YU!sS,!#ZN,Y]O3SY!'e\$;QY^!z8$!#ZN$!tt$_!#Yc,;QY^O2QJh!#ZN9YYO1O4SY`!#ZN%Y`QJhQ!si0DQY`!si0!#ZN&YR!#ZN0YQQY\Q=|QY[!wW$R!#ZN6Y[O2SYa!#ZN3!s`$O2QYa!#ZN5!w|$!#ZN1Y!-g=0Yb!#ZN'YRQYb!#ZN?YR!#ZN+YcQ7J!~?+!#ZNDYc!#Y[@!wx-!sqDS!sqL!#ZN$YR!#E`%dQ>GQYR!#ZNDYd!#ZN'YTO4SYe!tj0!s5$!#ZNgY!,55'Yf!#ZN,Yg!#ZNIYTO2SYh!#ZN~3VQY!:v0%Yi!#ZN0YgO4SYj!txIV!#ZN7!#F$%!#ZN:l!#ZN<!wj'!#38%!#ZNNY3!#F7+!#YJ-Yf!#YJ-m!#M:CYh!#M:1!#W<Ll!#W<6!z5,SYn!#4v$QYV!#W<WYi!#W<1!uD&!#Vg$op!#VgF!tL$!#Vg,!ta1!#Vg3!x9>!#Vg5!yM%!#Vg$pp!#VgZ!u?&!#VgA!#VY$!#T|3!tE>!#T|MYiQYU!{{2!#T|~!t@$!#T|0m!#Q|F!#TO3YP!#5m%qQYP!#TO&q!#8C3P!#TO6h!#TO,YP!#TO/h!#TO[!vh%!#TO&r!uQM!#TO<rQTa!sk0SYsp!#TO?t!#TOErQTj!ti7!#TODs!sPHYt!#TOI!#T0-!v\%!#T0&u!#T0+!#Sw-Yf!#Sw-v!#PJ1!#QNhu!w:$v!#QN\Q!#Q1[!+Z1'10211000!s'$!sF~!sFU1!sF7212!+%p$U!s2-!s++012g!#Ly%QsQ3~O3g03^1SYw!#S%+!#Z`EQ;Q!,2v%QQ9QP{O4Q!,2Q'Q!'GI/p!+E6$O2!,2@&!,6&1QhQQ<!,1K1!s+&!#@g&Qd!#YF&Q0!,1#'!#Z|8!,6%$=r!,6%7Qn!#Zn'!,5_$QQp!uX7!%E#6M!'JG7QeO2QPy!,C1-!,S@0!#[$;M!'J?;!3M0%!{Q$2bQQNp!-Tk$Gf4!{R-!+uk'!,1u-z!+d8%!,1D+!+vk,R>!+cJ$!+vK4RA!s^2xQ!+fE,RJ!s^%!+f,'RL!+d;%!s4%N!+e$,!s:'K!s:$SYx!s7'P!+ez,g03^P!+eM+Y!:fA$!+eM,RQ!+f{%F!+d{$!s]%SYyQ1F!5_$+37QRS!t6&!19H%QYzQ1Ff3!+ey+g03_2!+e;C!52^%!tV&YypB!;Ic+QRWQ1FQRVQRUO2!+m,&!#T]1!10`%m!5g8N!#U%E!,%M$BK!,%M$Y{QR7O3Q31QY{!#U7&!+pn&!1,:93O6!+ohG!+oV'FQ!$II$!&L>$SY!0Uy$QY|O2f2!#\@,!+o3$df!w$$RSY}fc!5&O$2!,ls&!#43;!#7N%gn0112501!,Hb$f0!,mY%!sL%5QQ3g03_ofZQ1PQ?[O3O6OBi2m4Heqm!sJ$mi2n2m!s\%ni2o2W!+o2$oi2p2M!tH%pi2q3dW!-M4$qi2r2S!-Lz$ri2s2S!+oW$si2t2C!#6:$ti2u3C8'!s3$ui2v3C2!3&b$vi2w3dSC!s3$wi2x4dHP!+p4$xi2y9diet_hull!s9$yi2z3dHd!s3$zi2{3dH!s@%{i2|3dH!+pD$|i2}2C!-Nc$}i2~2M!tm%~i302HBpB2130!#:T+!ul$312m!t{$3!ur%o!s+$!<#V$q!s+$!4oX$si323C32!sQ$!-Ps$!<#l$u!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~p!tU&!#<9+!s-%!s+$i!s+$ji333FL!v<$33Q2!1]C9!7;ED2!7x?22;!1]C7Y~O2!s7'!1]C1Y~!sP+PO2SZ!3gT'!t>%Z!78%$!#6{%!sB'6CO2f0O6i342E!|0$!30J%!y_$34!ur2!zA%n!s+$!wG<!s+$vp!wF3!w@V!s4$!xo&p!xiF!s+$!xV%!tN/!tHVQ2bQBfQAk!v='53E!4y^$35i362UR!s2$6i372u!t@$37QAdg03`Xp+01Op!6>/$!#644!-[mD!5tB,59!;U/CZ1Q11Q5<QBN!#4X-SZ!&1^$1PfgO!-Yb&Z1Q!s='Off!s='O4O6!{J3!{\5!s-=!sRO!s-~!s--!s+$=!s+$U!s21012=!#<6%4]!#=h$!#D3&fu!#D0D3n!;dt&Q3j!;df$!;d\'4=Q4!;dC'!;g214aQ3o!;d-'!;cu$!#CR2!;fV-!#Br'4!+fx%!;fd'Q4!$b}1lQ3g!;v{2_Q!;v`'O4O4fgQ4QffQ2Gfh!#B+/!;c}9Q4r!#AR-!;co2!#Gh$!#@N24t!s=%D0Q4u!<\K'Z!s7%wO!t%+x!+~a$Z4!#@L%Z4!sH$z!sY'g03b3!+~`QZ!$Tz$!+~`%Q4}!sy$~O1!,9h1!:nx%!#nJ$fy!-rC0!:YT%SZ5O2!#sR-QC~!:h8%!,9q'f{!#>o$!,9n$!:Z5'QZ5O!0Kh/!s?%!,M]1!:Hf%SZ!5?3%Z!5?30QD7!sH&!,9o1!:77%SZ7!u8%Z!07R$!s^,:!sH&!,9i-!9~h%Q!,6J/!s;'!5>b1!'_&$!s0$!sS+!-q4'!4mQ%Z8eQZ8QC~Q1If~!uy$X!:xf$Q2!-ti-!#;?$1@!sH&!:iK$Z9!vU&29QD3QZ9!$]w&1T!s3,!v^-!s;'!-u#1!t&&A!t&%!t~%!t,$:!sT$SZ;!vw&;!sy&!vw+Q!sI&!-u:1!sw&B!sw,!:KC$Z<!sw&=!w8&=!w83Q!sI&!-uM-!st&C!st,B!st%>!sQ%!wQ0Q!s<'!-u`,!sg&D!sg,!1AJ$Z?!sQ%Z?!we1Q!s?&SZ@eQZ@!-yB%C!,>H31D!wE'!5?L&D!,>H&!xo%!s5'!wI-!s=,!,R741E!,6k$Z!1Ib$QZA!,>_5!sK&!,>_4!s1$O2SZ!,A{%Z!,A{6!sK&!5?62G!,>_8!s>'!5?61!1[-$!s0$!{>5!sC%SZCeQZCp-0!#z3D!#=K7g03bT!#L`T30Q!1me-O6!#LIB2!#LICdp-0Q4~QY}!ua%f!#6V%!#L%&QY}fF!#>P'Y}!-pW~!-pW8V!s+$W!s+$X!s+$!#=A5!#MF%=!#MF9!sL%5Q2cg03c8fp!#BIX!<N3+Q34!1lvGF!;pL%Q5=!vv-9f0fqfJ!vu+1!1^U3!,XF'BI!,WW%!,WU1!u+NJf!u++Jf!u+HS!$rj$1GO3QJi!u/1Q1Tf!0XB$fH!#DA'3O6!#an-!#HC1!#H7$!wv%!#HI$U!#Az%k!$3/$f[Q25!<Ji3hO2Q2XQ2UfU!<J_-Q2SfN!sI&iO2!<Jl&fIfHfGfFfEfDfCOOf]!sJ%g03dDO2f\Q2Gf^!#@^-e!uh$hpB013!yU%v!s+$u!s+$!<7t$!8;W$ri384S136!sR$8i392NR!s2$9i3:3SO!s3%:i3;3SI!s3%;i3<3PST!s3$!#?f$~i3=3B2!sF%=i3>3B1!s3%>i3?3B0!s3%?i3@2P!wV$3@i3A2PB!s2$Ai3B2P0!s2$Bi3C3x31!s3$Ci3D3x3!s@%Di3E3x!#WY$3Ei3F3x!xJ%3Fi3G3x27!s3$Gi3H3x2!uH%Hi3I3x25!s3$Ii3J3x24!s3$Ji3K3x23!s3$Ki3L3x2!vJ$3Li3M3x2!tP%Mi3N3x1!tC%Ni3O3x1!t6%Oi3P3x1!t6%Pi3Q3x1!t6%Qi3R3x1!t6%Ri3S3x1!t6%Si3T3x1!t6%Ti3U3x1!t6%Ui3V2x!t$%Vi3W2x!t#%Wi3X2x!s~%Xi3Y2!1_<$3Yi3Z2!1_V$3Zi3[2!<Uk$3[i3\2fc!s2$\i3]1F!s1$]pB012>i3^3w!y%%3^i3_3w!v+&_i3`2w!vl%`i3a2w!w:%ai3b4sou!yJ$3bi3c3sin!s3$ci3d2b!sr%di3e2b!tP%ei3f2b!se%f!tE$?i3g2p!zA$3gi3h2SP!s2$hi3i1Q!s1$io").
Qed.

(* ===================================================================== *)
(** ** u10_s4: + 0x1570: back from deflate (a0 = rc): s1 := rc ; dsl_hset(V, K_DEF, s, s, hn | DEF_USED)          *)
(* ===================================================================== *)
Lemma u10_s4 : forall (Q : machine_state -> Prop) (SP pv hn : Z) (rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hn < 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 hn)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_HSET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rcw (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 3)
                   (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 (Z.lor hn 256)) x15 x16 x17
                   x18 x19 (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_HSET) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rcw x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_DEFLATE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros HR MI HC K. unfold U10_RET_DEFLATE, U10_RET_HSET, U10_HSET in *.
  (* mv s1,a0 ; ld a0,264(sp) ; or a4,a0,256 ; add a0,sp,504 ; li a1,3 ; mv a2,s4 ; mv a3,s4 ; jal dsl_hset *)
  do 8 zstep. exact K.
Qed.

(** [lwu] of a u32 cell; produced = cap - avail_out as [subw ; slli 32 ; srli 32] renders it (avail_out read by lw)
    (P_dpushO_head.zx32_smallO / produced_eqO, restated) *)
Lemma swrap32_modO : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof.
  intros z. unfold bv_swrap, bv_wrap, bv_modulus. change (bv_half_modulus 32) with (2^31). change (2 ^ Z.of_N 32) with (2^32).
  rewrite Zminus_mod, Z.mod_mod by lia. rewrite <- Zminus_mod. f_equal. lia.
Qed.

Lemma zx32_smallO : forall v, 0 <= v < 2^32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma produced_eqO : forall cap ao, 0 <= ao <= cap -> cap < 2^32 ->
  Z.land (Z.land (bv_swrap 32 (cap - bv_unsigned (sx32 (Z_to_bv 64 ao)))) 18446744073709551615) 4294967295 = cap - ao.
Proof.
  intros cap ao H1 H2.
  set (u := bv_unsigned (sx32 (Z_to_bv 64 ao))).
  assert (U : u mod 2^32 = ao).
  { subst u. unfold sx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
    rewrite unsigned_lit by lia. rewrite <- Znumtheory.Zmod_div_mod by (try lia; exists (2^32); reflexivity).
    rewrite swrap32_modO. apply Z.mod_small. lia. }
  change 18446744073709551615 with (Z.ones 64). change 4294967295 with (Z.ones 32). rewrite !Z.land_ones by lia.
  rewrite <- Znumtheory.Zmod_div_mod by (try lia; exists (2^32); reflexivity).
  rewrite swrap32_modO. rewrite Zminus_mod, U. rewrite (Z.mod_small cap) by lia. apply Z.mod_small. lia.
Qed.

(* ===================================================================== *)
(** ** u10_s5: + 0x1590: back from dsl_hset: UBSan's null test on s5 = &flushes[fl] (not taken) ; wb = (u8) hn - 64 ;
       avail_out, avail_in ; s6 := produced = cap - avail_out ; dsl_note(V, fmt, wb, flush, in, cap, rc, left)        *)
(* ===================================================================== *)
Lemma u10_s5 : forall (Q : machine_state -> Prop) (SP pv hn nin cap ao ai fl : Z) (rcw fw : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hn < 2^64 -> 0 < pv -> pv + 40 <= 2^64 -> 0 <= ao <= cap -> cap < 2^31 -> 0 <= ai < 2^32 -> 0 <= fl < 7 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [CB 8 (le8 (Z_to_bv 64 hn))] ->
  rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 ai)] -> rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 ao)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 nin) rcw (Z_to_bv 64 (SP + 504))
                   (Z_to_bv 64 U10_FMT_PUSH) (Z_to_bv 64 (hn mod 256 - 64)) fw (Z_to_bv 64 nin) (Z_to_bv 64 cap) rcw (Z_to_bv 64 ai)
                   (Z_to_bv 64 cap) fw (Z_to_bv 64 pv) (Z_to_bv 64 (U10_FLUSHES + 4 * fl)) (Z_to_bv 64 (cap - ao)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 nin) rcw x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 cap) fw (Z_to_bv 64 pv) (Z_to_bv 64 (U10_FLUSHES + 4 * fl)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_HSET) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros HR P0 PB AOR CPR AIR FLR MI HC AIC AOC K.
  unfold U10_RET_HSET, U10_RET_NOTE, U10_NOTE, U10_FMT_PUSH, U10_FLUSHES in *.
  (* bnez s5 (taken: &flushes[fl] is not NULL) *)
  zstep. br_t K0. try clear K0.
  (* lbu a0,264(sp) ; lw a1,32(s4) ; lwu a7,8(s4) ; add a2,a0,-64 ; subw a0,s2,a1 ; sll a0,a0,32 ; srl s6,a0,32 ; auipc a0 ;
     add a1 = the format ; add a0,sp,504 ; mv a3,s3 ; mv a4,s0 ; mv a5,s2 ; mv a6,s1 ; jal dsl_note *)
  do 15 zstep.
  rewrite (zx32_smallO ai AIR), (produced_eqO cap ao AOR ltac:(lia)). exact K.
Qed.

(* ===================================================================== *)
(** ** u10_s6: + 0x15d4: back from the note: dsl_report(V, "def_push", rc, sc_out, produced)                         *)
(* ===================================================================== *)
Lemma u10_s6 : forall (Q : machine_state -> Prop) (SP sout : Z) (rcw pw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegs m -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_REPORT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rcw (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U10_STR_PUSH)
                   rcw (Z_to_bv 64 sout) pw x15 x16 x17
                   x18 x19 x20 x21 pw x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_REPORT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rcw x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 pw x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros MI SO K. unfold U10_RET_NOTE, U10_RET_REPORT, U10_REPORT, U10_STR_PUSH, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* ld a3,16(s8) ; auipc a0 ; add a1 = "def_push" ; add a0,sp,504 ; mv a2,s1 ; mv a4,s6 ; jal dsl_report *)
  do 7 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** u10_s7: + 0x15f0: back from the report: note_counters(V, s)                                                  *)
(* ===================================================================== *)
Lemma u10_s7 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_COUNTERS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 pv)
                   x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_COUNTERS) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_REPORT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U10_RET_REPORT, U10_RET_COUNTERS, U10_COUNTERS in *.
  (* add a0,sp,504 ; mv a1,s4 ; jal note_counters *)
  zstep. zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** u10_s8: + 0x15fc: back from note_counters: note_msg(V, s)                                                    *)
(* ===================================================================== *)
Lemma u10_s8 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 pv)
                   x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_NOTE_MSG) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_COUNTERS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U10_RET_COUNTERS, U10_RET_MSG, U10_NOTE_MSG in *.
  (* add a0,sp,504 ; mv a1,s4 ; jal note_msg *)
  zstep. zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** u10_s9: + 0x1608: back from note_msg: keep(V, K_ZBUF, sc_out, produced)                                      *)
(* ===================================================================== *)
Lemma u10_s9 : forall (Q : machine_state -> Prop) (SP sout : Z) (pw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegs m -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 2)
                   (Z_to_bv 64 sout) pw x14 x15 x16 x17
                   x18 x19 x20 x21 pw x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_KEEP) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 pw x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_MSG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros MI SO K. unfold U10_RET_MSG, U10_RET_KEEP, U10_KEEP, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* ld a2,16(s8) ; add a0,sp,504 ; li a1,2 ; mv a3,s6 ; jal keep *)
  do 5 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** u10_s10: + 0x161c: back from keep: the four cursors cleared ; s10 := (rc unsigned >= 2) ; s11 := 1 ;
       s6 := SP + 696 ; s7 := 255 ; s3 := 224(sp) (the FNV basis) ; s5 := 144(sp) ; + 0x2570: li s4,8 ; j P_ACCT       *)
(* ===================================================================== *)
(** op_def_push's result: DSL_OK (0) when rc is Z_OK (0) or Z_STREAM_END (1), else DSL_LIBERR (1) (P_dpushO_head.push_resO) *)
Definition push_resO (rcz : Z) : Z := if ((rcz =? 0) || (rcz =? 1))%bool then 0 else 1.

(** [sltiu a0,s1,2 ; xori s10,a0,1] of an int rc: 0 exactly for Z_OK / Z_STREAM_END (the 11-15 UBSan
    D17b/DU/Sp/A10_seg.v push_rc_ok statement, proved here) *)
Lemma push_rc_ok : forall rc, -2^31 <= rc < 2^31 ->
  Z.lxor (Z.b2z (Z.land rc 18446744073709551615 <? 2)) 1 = push_resO rc.
Proof.
  intros rc R. unfold push_resO. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.eqb_spec rc 0) as [->|N0]; [reflexivity|]. destruct (Z.eqb_spec rc 1) as [->|N1]; [reflexivity|]. cbn [orb].
  replace (rc mod 2^64 <? 2) with false; [reflexivity|]. symmetry. apply Z.ltb_ge.
  pose proof (Z.div_mod rc (2^64) ltac:(lia)) as E. pose proof (Z.mod_pos_bound rc (2^64) ltac:(lia)) as B.
  set (q := rc / 2^64) in *. set (r := rc mod 2^64) in *. lia.
Qed.

Lemma u10_s10 : forall (Q : machine_state -> Prop) (SP rcz pv : Z) (w5 w0 w8 w24 w32 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pv -> pv + 40 <= SP -> -2^31 <= rcz < 2^31 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)] -> rw_cells psegs m (SP + 144) [C8 w5] ->
  rw_cells psegs m pv [C8 w0] -> rw_cells psegs m (pv + 8) [C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24] -> rw_cells psegs m (pv + 32) [C4 w32] ->
  (forall (m' : word -> option byte) (y10 : word),
     munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' pv [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 8) [C4 (Z_to_bv 64 0)] ->
     rw_cells psegs m' (pv + 24) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 32) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) y10 x11 x12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) w5 (Z_to_bv 64 (SP + P_VH_OFF)) (Z_to_bv 64 255) x24 x25
                      (Z_to_bv 64 (push_resO rcz)) (Z_to_bv 64 1) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_KEEP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros P0 PLO RCR MI SB SM C0 C8' C24 C32 K. unfold U10_RET_KEEP, P_ACCT, P_VH_OFF in *.
  pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,0(s4) ; sw zero,8(s4) ; sd zero,24(s4) ; sw zero,32(s4) *)
  do 4 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
     first [lazymatch goal with H : rw_cells psegs mx pv _ |- _ => rename H into D0 end | idtac "noD0"];
     first [lazymatch goal with H : rw_cells psegs mx (pv + 8) _ |- _ => rename H into D8 end | idtac "noD8"];
     first [lazymatch goal with H : rw_cells psegs mx (pv + 24) _ |- _ => rename H into D24 end | idtac "noD24"];
     first [lazymatch goal with H : rw_cells psegs mx (pv + 32) _ |- _ => rename H into D32 end | idtac "noD32"];
     first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
     first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
     first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  (* sltiu a0,s1,2 ; xor s10,a0,1 ; li s11,1 ; add s6,sp,696 ; li s7,255 ; ld s3,224(sp) ; ld s5,144(sp) ; j + 0x2570 ;
     li s4,8 ; j P_ACCT *)
  do 10 zstep.
  rewrite (push_rc_ok rcz RCR).
  eapply K; [exact MU1| exact WM1| exact MI1| exact D0| exact D8| exact D24| exact D32].
Qed.

(* ======== part: U_A10_lib.v ======== *)
(*                       small pure lemmas the U_A10 top lemma needs that have no built r2 UBSan twin (            same names
   as their 11-15 sources, proofs restated over the r2 UBSan vocabulary D17b/DU/Tr2/{ArmStmtP, PSpFrame}, D17b/DU/Tr2/Sp/PA_minv):
   - implMD_bind_cps (11-15 D17b/DP/Sp/P_arm_lib.v:76; also r2 plain D17b/DP/Tr2/Pf/P_A00_proof.v:150);
   - presP_weakenO, rw_cells_presP_keepO (11-15 D17b/DP/Sp/PA_hnO.v; r2 plain D17b/DP/Tr2/Sp/PA_hnO.v:44, 69);
   - presP_armA10 (11-15 D17b/DP/Sp/P_dpushO.v:376,        's P_dquery.presP_armA restated): the r2 UBSan arm window
     winArmP = [SPF, +48) + [SPF+64, +96) + [SPF+144, +152) + [SPF+264, +1208) instead of the 11-15 plain one;
   - hn264_arm10, winVP_arm10 (11-15 P_dpushO.v:241, 243: hn296_arm10 / winVP_arm10; the hn word is at SPF+264 on r2 UBSan).
   Switch to       's DU twins when they are built (   ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad SpinePure LibInvD ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require want_def_site_stmtO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require P_aflag PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** (11-15 D17b/DP/Sp/P_arm_lib.v:76) *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** (11-15 D17b/DU/Sp/A_lib.v l.39 implMD_run_bind; as          's U_A11_proof.v l.432) *)
Section Run.
  Context {rc : runConstT}.
  Lemma implMD_run_bind : forall {A B} (f : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : DS -> A * DS)
      (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    (forall st0, f d st0 = mret (g d) st0) ->
    implM psegs (k (fst (g d)) (snd (g d))) st Q ms -> implM psegs (bindD f k d) st Q ms.
  Proof.
    intros A B f g k d st Q ms RUN H.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = g d /\ s' = st /\ ms' = ms).
    - unfold implM. rewrite RUN. apply impl_ret_ok. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). destruct (g d) as [a0 d0]. inversion E; subst. exact H.
  Qed.
End Run.

(** the operand-read precondition from the opened invariant (11-15 D17b/DU/Sp/A_lib.v l.72 u8_pre_ofA; as          's
    U_A11_proof.v l.456, over the r2 UBSan vocabulary) *)
Section Pre.
  Context {rc : runConstT}.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Lemma u8_pre_ofA : forall F (d : DS) st m c LA LBL,
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    vmc_wf c /\ U_u8.u8_pre (ac_sp F + P_V_OFF) c (to_bytes (d_prog d)) /\ 0 < ac_pay F /\ ac_pay F + zlength (d_prog d) <= ATOP.
  Proof.
    intros F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *. pose proof P_V_OFF_val as EVO.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_cur _ WF) as CUR.
    assert (ZL : 0 <= zlength (d_cfg d) /\ 0 <= zlength (d_prog d)) by (unfold zlength; Lia.lia).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try Lia.lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    split; [exact WFC|]. split; [| Lia.lia].
    unfold U_u8.u8_pre, VSIZE. rewrite E1, E2, E3, E5. unfold zlength in *. rewrite to_bytes_length.
    split; [exact WFC|]. split; [Z.div_mod_to_equations; Lia.lia|]. repeat split; try Lia.lia.
  Qed.
End Pre.

(** the model's dsl_bounded SC_OUT and dsl_choice 7 against the machine's three dsl_u8 reads (11-15 P_dpushO.v:280 dp3_simQ,
    restated over U_u8's reads [v8] and DU PA_model.u8_sim / dkeep) *)
Lemma dp3_simU : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
  Z.of_N (fst (A26D.boundedD SC_OUT d))
    = (U_u8.u8_val c (to_bytes (d_prog d)) + 256 * U_u8.u8_val (v8 c) (to_bytes (d_prog d))) mod 16385
  /\ fst (A26D.u8D (snd (A26D.boundedD SC_OUT d))) = U_u8.u8_val (v8 (v8 c)) (to_bytes (d_prog d))
  /\ vm_rel hp PAY CFG (snd (A26D.u8D (snd (A26D.boundedD SC_OUT d)))) (v8 (v8 (v8 c)))
  /\ vm_wf (snd (A26D.u8D (snd (A26D.boundedD SC_OUT d))))
  /\ PA_model.dkeep d (snd (A26D.u8D (snd (A26D.boundedD SC_OUT d)))).
Proof.
  intros hp PAY CFG d c R WF.
  assert (EP : forall v, v8 v = set_pc v (U_u8.u8_pc v)) by reflexivity.
  rewrite !EP.
  destruct (A26D.u8D d) as [a0 d1] eqn:E1.
  pose proof (PA_model.u8_sim hp PAY CFG d c R WF) as S1. rewrite E1 in S1. cbn [fst snd] in S1. destruct S1 as (A1 & R1 & W1 & K1).
  destruct (A26D.u8D d1) as [a1 d2] eqn:E2.
  pose proof (PA_model.u8_sim hp PAY CFG d1 _ R1 W1) as S2. rewrite E2 in S2. cbn [fst snd] in S2. destruct S2 as (A2 & R2 & W2 & K2).
  assert (EB : A26D.boundedD SC_OUT d = ((Z.to_N (a0 + 256 * a1) mod 16385)%N, d2)).
  { unfold A26D.boundedD, A26D.u16D. rewrite E1. cbv beta iota. rewrite E2. reflexivity. }
  rewrite EB. cbn [fst snd].
  destruct (A26D.u8D d2) as [a2 d3] eqn:E3.
  pose proof (PA_model.u8_sim hp PAY CFG d2 _ R2 W2) as S3. rewrite E3 in S3. cbn [fst snd] in S3. destruct S3 as (A3 & R3 & W3 & K3).
  cbn [fst snd].
  assert (P1 : d_prog d1 = d_prog d) by (destruct K1 as (X & _); exact X).
  assert (P2 : d_prog d2 = d_prog d) by (destruct K2 as (X & _); congruence).
  rewrite P1 in A2. rewrite P2 in A3.
  pose proof (U_u8.u8_val_range c (to_bytes (d_prog d))) as G0.
  pose proof (U_u8.u8_val_range (set_pc c (U_u8.u8_pc c)) (to_bytes (d_prog d))) as G1.
  rewrite <- A1, <- A2 in *. rewrite <- A3.
  split; [rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity|].
  split; [reflexivity|].
  split; [exact R3|].
  split; [exact W3|].
  eapply PA_model.dkeep_trans; [exact K1| eapply PA_model.dkeep_trans; [exact K2| exact K3]].
Qed.

(** the three reads move only the cursor, forward inside the frame (11-15 P_dpushO.v:316 prstep_transO, :323 bch_prstepO) *)
Lemma prstep_transO : forall d1 d2 d3, PA_model.prstep d1 d2 -> PA_model.prstep d2 d3 -> PA_model.prstep d1 d3.
Proof.
  intros d1 d2 d3 (p & r & -> & B1 & R1) (q & s & -> & B2 & R2).
  exists q, s. split; [destruct d1; reflexivity|]. destruct d1; cbn in *.
  pose proof (Z.max_spec d_pc d_fe). pose proof (Z.max_spec p d_fe). split; [lia| tauto].
Qed.

Lemma bch_prstepO : forall cap (d : DS), PA_model.prstep d (snd (A26D.u8D (snd (A26D.boundedD cap d)))).
Proof.
  intros cap d.
  destruct (A26D.u8D d) as [a0 d1] eqn:E1. pose proof (PA_model.u8D_prstep d) as P1. rewrite E1 in P1. cbn [snd] in P1.
  destruct (A26D.u8D d1) as [a1 d2] eqn:E2. pose proof (PA_model.u8D_prstep d1) as P2. rewrite E2 in P2. cbn [snd] in P2.
  assert (EB : snd (A26D.boundedD cap d) = d2).
  { unfold A26D.boundedD, A26D.u16D. rewrite E1. cbv beta iota. rewrite E2. reflexivity. }
  rewrite EB.
  pose proof (PA_model.u8D_prstep d2) as P3.
  eapply prstep_transO; [exact P1| eapply prstep_transO; [exact P2| exact P3]].
Qed.

(** (11-15 D17b/DslSpec/ArmGrowP.v:38 hstore_dinv, not built on r2) *)
Lemma hstore_dinv : forall (d : DS) i kind (o' : DslZlib.zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.

(** [ori a4,a0,256] of the u64 hn (11-15 P_dpushO.v:182 lor256_u64O) *)
Lemma lor256_u64O : forall h, 0 <= h < 2^64 -> 0 <= Z.lor h 256 < 2^64.
Proof.
  intros h H.
  assert (E : Z.lor h 256 = Z.land (Z.lor h 256) (Z.ones 64)).
  { rewrite Z.land_lor_distr_l. rewrite (Z.land_ones h 64) by lia. rewrite Z.mod_small by lia.
    change (Z.land 256 (Z.ones 64)) with 256. reflexivity. }
  split; [apply Z.lor_nonneg; lia|]. rewrite E, Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.

(** the push line (11-15 P_dpushO.v:94-114 push_lineO, push_lineO_len, push_lineO_bytes) *)
Definition push_lineO (wb flush inn cap rcx left : Z) : list Z :=
  s"def_push wb=" ++ sdecZ wb ++ s" flush=" ++ sdecZ flush ++ s" in=" ++ udecZ inn ++ s" cap=" ++ udecZ cap
  ++ s" rc=" ++ sdecZ rcx ++ s" left=" ++ udecZ left ++ nl.

Lemma push_lineO_len : forall wb flush inn cap rcx left, 1 <= zlength (push_lineO wb flush inn cap rcx left) <= 239.
Proof.
  intros. unfold push_lineO, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length wb) as L1. pose proof (PA_model.sdecZ_length flush) as L2. pose proof (PA_model.udecZ_length inn) as L3.
  pose proof (PA_model.udecZ_length cap) as L4. pose proof (PA_model.sdecZ_length rcx) as L5. pose proof (PA_model.udecZ_length left) as L6.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6.
  generalize dependent (sdecZ wb). generalize dependent (sdecZ flush). generalize dependent (udecZ inn).
  generalize dependent (udecZ cap). generalize dependent (sdecZ rcx). generalize dependent (udecZ left). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma push_lineO_bytes : forall wb flush inn cap rcx left, Forall (fun ch => 0 <= ch < 256) (push_lineO wb flush inn cap rcx left).
Proof.
  intros. unfold push_lineO, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** the counters line (11-15 P_dpushO.v:116-146 hexdigits_aux_lengthO, hexw_lengthO, nc_lineO, nc_lineO_len) *)
Lemma hexdigits_aux_lengthO : forall f v acc, (length (DslZlib.hexdigits_aux f v acc) <= f + length acc)%nat.
Proof. induction f as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [lia|]. destruct (v =? 0); [lia|]. etransitivity; [apply IH|]. cbn. lia. Qed.
Lemma hexw_lengthO : forall w v, (w <= 20)%nat -> (w <= length (DslZlib.hexw w v) <= 20)%nat.
Proof.
  intros w v Hw. unfold DslZlib.hexw. cbv zeta. rewrite length_app, repeatN_repeat, repeat_length, Nnat.Nat2N.id.
  pose proof (hexdigits_aux_lengthO 20 v []) as L. cbn [length Nat.add] in L. lia.
Qed.
Definition nc_lineO (z : zstrm) : list Z :=
  s"  tin=" ++ udecZ (zs_total_in z) ++ s" tout=" ++ udecZ (zs_total_out z) ++ s" adler=" ++ DslZlib.hex8 (zs_adler z)
  ++ s" dtype=" ++ sdecZ (zs_data_type z) ++ nl.
Lemma nc_lineO_len : forall z, 1 <= zlength (nc_lineO z) <= 239.
Proof.
  intros z. unfold nc_lineO, zlength, nl, DslZlib.hex8. cbv delta [DslBytes.byte].
  pose proof (PA_model.udecZ_length (zs_total_in z)) as L1. pose proof (PA_model.udecZ_length (zs_total_out z)) as L2.
  pose proof (hexw_lengthO 8 (zs_adler z) ltac:(lia)) as L3. pose proof (PA_model.sdecZ_length (zs_data_type z)) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ (zs_total_in z)). generalize dependent (udecZ (zs_total_out z)).
  generalize dependent (DslZlib.hexw 8 (zs_adler z)). generalize dependent (sdecZ (zs_data_type z)). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

(** a note keeps the slots and the cursor (projections of DU PA_model.vnote_d_same) *)
Lemma vnote_d_hU10 : forall f l (d : DS), d_h (PA_model.vnote_d f l d) = d_h d.
Proof. intros. exact (proj1 (proj2 (PA_model.vnote_d_same f l d))). Qed.
Lemma vnote_d_pcfeU10 : forall f l (d : DS), d_pc d <= d_fe d -> d_pc (PA_model.vnote_d f l d) <= d_fe (PA_model.vnote_d f l d).
Proof.
  intros f l d H. pose proof (PA_model.vnote_d_same f l d) as (_ & _ & _ & _ & _ & _ & _ & _ & E1 & E2 & _). rewrite E1, E2. exact H.
Qed.

(** (11-15 D17b/DP/Sp/P_infO_lib.v:111 rw_cells_nil17) *)
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(** (11-15 P_dpushO.v:211 mod64_mod32O) *)
Lemma mod64_mod32O : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** dsl.c's WB_OF(hn) as [lbu ; addi -64] renders it (         's U_A11_proof.v l.660 wb_of_mod11) *)
Lemma wb_of_modO : forall n, 0 <= n -> DslZlib.WB_OF n = n mod 256 - 64.
Proof. intros n Hn. unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

(** dsl.c's flushes[fl] = fl (11-15 P_dpushO.v:161 def_flushes_mod7O) *)
Lemma def_flushes_mod7O : forall b, 0 <= b < 256 -> ZArmsGen.def_flushes (Z.to_N b mod 7) = b mod 7.
Proof.
  intros b Hb. assert (R : (0 <= b mod 7 < 7)) by (apply Z.mod_pos_bound; lia).
  replace (Z.to_N b mod 7)%N with (Z.to_N (b mod 7)) by (rewrite Z2N.inj_mod by lia; reflexivity).
  assert (C : b mod 7 = 0 \/ b mod 7 = 1 \/ b mod 7 = 2 \/ b mod 7 = 3 \/ b mod 7 = 4 \/ b mod 7 = 5 \/ b mod 7 = 6) by lia.
  destruct C as [E | [E | [E | [E | [E | [E | E]]]]]]; rewrite E; reflexivity.
Qed.

(** the header lookup of the model is silent (11-15 P_dpushO.v:219 implMD_hd_get10O) *)
Lemma implMD_hd_get10O {rc : runConstT} : forall {B} (id : Z) (k : GzHeader.gz_header -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k (hd_lookup (zt_heads (d_t d)) id) d) st Q ms -> implM psegs (bindD (ZArmsGen.hd_get id) k d) st Q ms.
Proof.
  intros B id k d st Q ms H. unfold ZArmsGen.hd_get.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (hd_lookup (zt_heads (d_t d)) id, d) /\ s' = st /\ ms' = ms).
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. apply implMD_ret. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
Qed.

(** two adjacent cell runs, and a run re-merged into one junk band (11-15 P_dpushO.v:229, 233) *)
Lemma rw_cat10 : forall m A A2 cs1 cs2, rw_cells psegs m A cs1 -> rw_cells psegs m A2 cs2 -> A2 = A + Z.of_nat (cells_size cs1) ->
  rw_cells psegs m A (cs1 ++ cs2).
Proof. intros m A A2 cs1 cs2 R1 R2 E. subst A2. apply (proj2 (rw_cells_app psegs m A cs1 cs2)). split; assumption. Qed.

Lemma rw_band10 : forall m A cs N, rw_cells psegs m A cs -> cells_size cs = N -> exists bs, rw_cells psegs m A [CB N bs].
Proof.
  intros m A cs N R E.
  assert (R' : rw_cells psegs m A ([] ++ cs ++ [])) by (cbn [app]; rewrite app_nil_r; exact R).
  pose proof (rw_cells_merge psegs m A [] cs [] R') as Y. cbn [app] in Y. rewrite E in Y. eexists. exact Y.
Qed.

(** two literal C8 cells at one address are equal (11-15 D17b/DP/Sp/A_stageO.v:77 rw_cells_C8_lit_eq) *)
Lemma rw_cells_C8_lit_eq : forall m A x y, rw_cells psegs m A [C8 (Z_to_bv 64 x)] -> rw_cells psegs m A [C8 (Z_to_bv 64 y)] ->
  0 <= x < 2^64 -> 0 <= y < 2^64 -> x = y.
Proof.
  intros m A x y H1 H2 Rx Ry.
  pose proof (rw_cells_bytes_at _ _ _ _ H1) as (_ & _ & B1). pose proof (rw_cells_bytes_at _ _ _ _ H2) as (_ & _ & B2).
  cbn [cells_bytes cbytes] in B1, B2. rewrite app_nil_r in B1, B2.
  assert (E : le8 (Z_to_bv 64 x) = le8 (Z_to_bv 64 y)).
  { apply nth_error_ext. intros k. destruct (Nat.lt_ge_cases k 8) as [Hk|Hk].
    - rewrite <- (B1 k ltac:(rewrite length_le8; exact Hk)), <- (B2 k ltac:(rewrite length_le8; exact Hk)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 x)) k)) by (rewrite length_le8; exact Hk).
      rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 y)) k)) by (rewrite length_le8; exact Hk). reflexivity. }
  apply (f_equal bytes_le_to_Z) in E. unfold le8, word_to_le_bytes in E.
  rewrite !unsigned_lit in E by lia. rewrite !bytes_le_to_Z_of_le_bytes in E by lia.
  change (8 * Z.of_nat 8) with 64 in E. rewrite !Z.mod_small in E by lia. exact E.
Qed.

(** the scratch tail of a four-block scratch layer (11-15 P_dpushO.v:365 scr_tail4O) *)
Lemma scr_tail4O : forall (LA LA0 : list block) (b4 b3 b2 b1 : block), LA = LA0 ++ [b4; b3; b2; b1] -> scr_tail LA = [b3; b2; b1].
Proof.
  intros LA LA0 b4 b3 b2 b1 E. unfold scr_tail. rewrite E, length_app. cbn [length]. replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
  rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity.
Qed.

(** a lib_arena block against a scratch-tail block (11-15 P_dpushO.v:352 arena_tail_sepO) *)
Lemma arena_tail_sepO {rc : runConstT} : forall st LB LA LBL m sb bt, RHEAP st (LB ++ LA ++ LBL) m -> In sb (lib_arena LA) -> In bt (scr_tail LA) ->
  blk_addr sb + blk_size sb <= blk_addr bt \/ blk_addr bt + blk_size bt <= blk_addr sb.
Proof.
  intros st LB LA LBL m sb bt HP Hs Hbt.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (H1 : In sb (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hs).
  assert (H2 : In bt (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact Hbt).
  destruct (bptr_eq_dec (blk_id sb) (blk_id bt)) as [E|NE].
  - pose proof (nodup_map_inj blk_id _ sb bt ND H1 H2 E) as <-. exfalso. exact (lib_arena_not_tail st LB LA LBL m sb HP Hs Hbt).
  - exact (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP H1 H2 NE).
Qed.

Section ArmWin10.
  Context {rc : runConstT}.

  (** a [presP] window may grow (11-15 D17b/DP/Sp/PA_hnO.v presP_weakenO) *)
  Lemma presP_weakenO : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
  Proof.
    intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|].
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; exact (H2 (HW a X))]| right; exact HC].
  Qed.

  (** cells at or above SPF outside a [presP] window survive it (11-15 D17b/DP/Sp/PA_hnO.v rw_cells_presP_keepO) *)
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

  (** [presP_arm] with the whole r2 UBSan arm window winArmP allowed (11-15 P_dpushO.v:376 presP_armA10) *)
  Lemma presP_armA10 : forall F st LA LBL m m' W S,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F) \/ (ac_sp F <= fst iv /\ snd iv <= ac_sp F + 48)
                              \/ (ac_sp F + 64 <= fst iv /\ snd iv <= ac_sp F + 96) \/ (ac_sp F + 144 <= fst iv /\ snd iv <= ac_sp F + 152)
                              \/ (ac_sp F + 264 <= fst iv /\ snd iv <= ac_sp F + 1208) \/ In iv S) W ->
    scr_ivs LA S -> presP F (winArmP F) m m'.
  Proof.
    intros F st LA LBL m m' W S HP AOK MU WM FW SI a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI) as SF.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F <= x < ac_sp F + 48) /\ ~ (ac_sp F + 64 <= x < ac_sp F + 96)
                                             /\ ~ (ac_sp F + 144 <= x < ac_sp F + 152) /\ ~ (ac_sp F + 264 <= x < ac_sp F + 1208)))
                            -> (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> outside W x).
    { intros x H1 H4. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. destruct F1 as [F1|[F1|[F1|[F1|[F1|F1]]]]]; try lia. pose proof (H4 _ F1). cbn in *. lia. }
    unfold pclient, winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI,
      PLIB_W_LO, PLIB_W_HI in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT; [right; split; [lia| repeat split; intros X; apply H2; tauto]|].
      intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as RR. unfold rblock_range in RR.
      apply OUT; [lia|]. intros iv Hiv.
      destruct (sf_blk _ _ _ SF iv b Hiv HbL (lb_not_tail st (ac_lb F) LA LBL m b HP Hb)); lia.
    - unfold ralloc_static in NU. apply OUT; [lia|].
      intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). lia.
  Qed.

  (** a caller block (ac_lb) and a lib_arena block are apart (as arena_tail_sepO, over DU PA_minv.nodup_map_split) *)
  Lemma lb_arena_sepU10 : forall st LB LA LBL m b sb, RHEAP st (LB ++ LA ++ LBL) m -> In b LB -> In sb (lib_arena LA) ->
    blk_addr b + blk_size b <= blk_addr sb \/ blk_addr sb + blk_size sb <= blk_addr b.
  Proof.
    intros st LB LA LBL m b sb HP Hb Hs.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (H1 : In b (LB ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
    assert (H2 : In sb (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hs).
    assert (NE : blk_id b <> blk_id sb).
    { apply (nodup_map_split blk_id LB (LA ++ LBL) b sb ND Hb). apply in_or_app. left. apply In_lib_arena. exact Hs. }
    exact (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP H1 H2 NE).
  Qed.

  (** the arm's four cursor stores into a library stream's z_stream (inside a lib_arena block, off the image) keep every client
      cell: presP with the V window (the stores lie below SPF, apart from the caller's blocks and the image) *)
  Lemma presP_curU10 : forall F st LA LBL m m' sb pv, RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> In sb (lib_arena LA) ->
    blk_addr sb + 16 <= pv -> pv + 112 <= blk_addr sb + blk_size sb -> (pv + 112 <= 65536 \/ 458752 <= pv) ->
    munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegs m m' -> presP F (winVP F) m m'.
  Proof.
    intros F st LA LBL m m' sb pv HP AOK Hs S1 S2 PVI MU WM a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hs)) as RR.
    unfold rblock_range in RR.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    unfold pclient, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - cbn [outside]. lia.
    - destruct HC as (b & Hb & Hr).
      pose proof (lb_arena_sepU10 st (ac_lb F) LA LBL m b sb HP Hb Hs) as SEP. cbn [outside]. lia.
    - cbn [outside]. lia.
  Qed.

  (** pscratch rides across a presP whose window is V (the five bands lie outside V) *)
  Lemma pscratch_keepVU10 : forall F m m', pactx_ok F -> pscratch F m -> presP F (winVP F) m m' -> pscratch F m'.
  Proof.
    intros F m m' AOK ((scr & S0) & (sc2 & S1) & (sc3 & S2) & (hl & S3) & (loc & S4)) PR.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    unfold pscratch, P_S_OFF, P_LOCALS_OFF in *.
    split; [exists scr| split; [exists sc2| split; [exists sc3| split; [exists hl| exists loc]]]];
      (eapply rw_cells_presP_keepO; [eassumption| exact PR| lia| cbn; lia| intros a Ha Y; unfold winVP, P_V_OFF in Y; cbn in Ha; lia]).
  Qed.
End ArmWin10.

(** hstore keeps the frame facts of the model state (the slot table is not one of them) *)
Lemma mf_sd_hU10 : forall k d d' hs, mf k d d' -> mf k d (sd_h d' hs).
Proof. intros k d d' hs H. destruct H. constructor; cbn; assumption. Qed.

Section ArmWin10b.
  Context {rc : runConstT}.
  (** want_def's window at hn = SPF + 264 lies in the arm window (11-15 P_dpushO.v:241 hn296_arm10) *)
  Lemma hn264_arm10 : forall F a, want_def_site_stmtO_r2.hnWinO_r2 F (ac_sp F + 264) a -> winArmP F a.
  Proof.
    intros F a [H|[_ H]]; unfold winArmP, winVP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; right; right; right; lia.
  Qed.

  (** (11-15 P_dpushO.v:243 winVP_arm10) *)
  Lemma winVP_arm10 : forall F a, winVP F a -> winArmP F a.
  Proof. intros F a H. unfold winArmP, winVP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. right; right; right; lia. Qed.
End ArmWin10b.

(* ======== part: U_A10_proof.v ======== *)
(*                       THE TOP of target_run segment U_A10 = ARM 10 (OP_DEF_PUSH) on the r2 UBSan pin (api r2         ,
               ubsan         , lps         ): D17b/DU/Tr2/Seg/U_A10.U_A10_stmt. Port of the 11-15 plain arm-10 top
   w2 D17b/DP/Sp/P_dpushO.v (dpush_O;         UBSan section: the r2 UBSan walk has the plain shape), with the r2 UBSan
   machine walk src/v (u10_s0 .. u10_s10), and, for every callee and library fact, the published r2 UBSan site
   statements as Section hypotheses (        R1,    , R3, R5, R7,    ,    ,    ,    ;                ). The frame idioms
   (minvc_stepA, the band tactics) follow          's published UBSan arm 11 (        ), restated here by     
   WORK IN PROGRESS: not complete, not published. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader ZApiMisc DeflateGz.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 ZApiMisc DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Exec Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import A10_zlines A_notecntL.   (* image free: zline_def_push, zline_tin *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD SpinePure ArmKitP BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_def_site_stmtO_r2 acct_tailK_r2 note_siteG_r2 stage_consts_r2 stage_siteP_stmt_r2
     LibRepCurDef_r2 deflate_push_site_r2 hset_siteA_r2 minvc_reframe_h_r2 report_siteGP_r2 note_counters_siteA_r2 note_msg_siteO_r2
     LibRepDef2_r2 keep_cur_infO_stmt_r2 keep_cur_defO_stmt_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require A_sitesHP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require BudKeepC.   (* PSd *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudLift BlkLift.   (* bud_keep, blk_keep *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import ArmBud_r2 LibRepBud_r2.   (* arm_stmtPxB_of, bud_keep, blk_keep; LR_PSD *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A10.   (* the statement, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.   (* image free: LR_WORDS_APART *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** frame facts and tactics (   ;          's U_A11_proof.v l.684-766, restated)                  *)
(* ===================================================================== *)
Section FrU10.
Context {rc : runConstT}.

Lemma rw_cells_C8_CB10 : forall m A w, rw_cells psegs m A [C8 w] -> rw_cells psegs m A [CB 8 (le8 w)].
Proof.
  intros m A w H. pose proof (rw_cells_merge psegs m A [] [C8 w] [] H) as X. cbn [cells_size csize cells_bytes cbytes app Nat.add] in X.
  rewrite app_nil_r in X. exact X.
Qed.

(** band B's FNV basis word (SPF+224) and band A's statics word (SPF+136), which arm 10 reloads into s3 / s8 *)
Lemma bandB_basis : forall F m, PCONSTS_any F m -> rw_cells psegs m (ac_sp F + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)].
Proof.
  intros F m (af & rp & PC & PA & PB). unfold const_cellsB, P_BANDB_OFF in PB.
  pose proof (proj1 (rw_cells_app psegs m _ [_; _; _; _; _; _; _; _; _] _) PB) as [_ H].
  pose proof (proj1 (rw_cells_app psegs m _ [_] _) H) as [H2 _].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H2.
  replace (ac_sp F + 224) with (ac_sp F + 152 + 72) by lia. exact H2.
Qed.
Lemma bandA_statics : forall F m, PCONSTS_any F m -> rw_cells psegs m (ac_sp F + 136) [C8 (Z_to_bv 64 PDSL_STATICS)].
Proof.
  intros F m (af & rp & PC & PA & PB). unfold const_cells, P_BAND_OFF in PA.
  pose proof (proj1 (rw_cells_app psegs m _ [_; _; _; _; _] _) PA) as [_ H].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H.
  replace (ac_sp F + 136) with (ac_sp F + 96 + 40) by lia. exact H.
Qed.
End FrU10.

Ltac tr10 X MU WM := eapply rw_cells_transport; [exact X| exact MU| exact WM| cbn; lia].
Ltac kp10 X PR :=
  eapply rw_cells_presP_keepO; [exact X| exact PR| lia| cbn; lia|
    let a := fresh "a" in let Ha := fresh "Ha" in let Y := fresh "Y" in
    intros a Ha Y; cbn in Ha;
    first [ unfold hnWinO_r2 in Y; destruct Y as [Y|[_ Y]]; try (unfold winVP, P_V_OFF in Y); lia
          | unfold winVP, P_V_OFF in Y; lia ] ].
Ltac clia := first [ (match goal with |- context [ac_sp ?F0] => clear - F0 end); lia | lia ].
Ltac band3 X MU WM := eapply pconsts_transport; [exact X| exact MU| exact WM| unfold P_BANDC_OFF; cbn; clia| unfold P_BAND_OFF; cbn; clia
                                                  | unfold P_BANDB_OFF; cbn; clia].

Section Arm10U.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (**      the arm_machP fields lr_frame / lr_vm over the free librep (11-15 P_dpushO.v l.414-424: the six laws of librepP,
      used only through LR_FRAME := lr_frame_ok, LR_VM := lr_vm_ok, l.452-453) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  (** R4: the r2 op (         's sites/ops/Op10_r2.v, adopted by           into DslSpec/ZArmsGen          as
      op_def_push_r2, CHANGES C5; 11-15 Z10 P_dpushO.v l.450) *)
  Hypothesis Z10 : zstepD 10%N = ZArmsGen.op_def_push_r2 raw_malloc raw_free ps_so set_so_ps.
  (** R3 sites (11-15: WD P_dpushO.v l.430; ACCT l.454 = P_infO_lib.acct_from_tailK; the tail P_tails.tail_generic) *)
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2_stmt librep hp.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  (** 11-15 STAGE (P_dpushO.v l.432, A_stageO.stage_siteP_stmt); sites/du/stage_siteP_stmt_r2.v (         ) *)
  Hypothesis stage_siteP_stmt_r2 : stage_siteP_stmt librep hp.
  (**      the arm_machP field lr_zstrm (a library stream's z_stream lies in a non-scratch arena block); 11-15: from the
      concrete librepP's slot_rep (P_dpushO.v def_slot_lowO10 l.464-492, LibRepP.lux_slot_rep) *)
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
    lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  (**     sites/du/LibRepCurDef_r2.v (11-15 SDC P_dpushO.v l.445, SDCF l.446, SREP_DEF_ZS_P l.444; the UBSan alignment) *)
  Hypothesis LibRepCur_def_cells_r2 : LibRepCur_def_cells_r2_stmt librep hp.
  Hypothesis LibRepCur_def_frame_r2 : LibRepCur_def_frame_r2_stmt librep hp.
  Hypothesis LibRepCur_def_align_r2 : LibRepCur_def_align_r2_stmt librep hp.
  (**       site                           (         's UBSan twin; 11-15 ZD2 P_dpushO.v l.434 composed with the re-files) *)
  Hypothesis deflate_push_site_r2 : deflate_push_site_r2_stmt librep hp.
  (** the handle scan: du/hset_siteA_r2 (11-15 H_hsetP.hsetP_rel + the inlined scan, P_dpushO.v l.23), its first-match premise
      from     sites/LibRepDef_r2.LR_WORDS_APART (11-15 LUX_WORDS10O l.457, LibRepP.lux_words_same) and the arm_machP fields
      lr_kinds / lr_hp_some (   ); the invariant after it by du/minvc_reframe_h_r2 (11-15 A_sitesHP.minvc_reframe_h) *)
  Hypothesis hset_siteA_r2 : hset_siteA_r2_stmt hp.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Hypothesis minvc_reframe_h_r2 : minvc_reframe_h_r2_stmt librep hp.
  (** the notes (11-15 A_noteGO.note_siteG, used P_dpushO.v l.24; TW l.428,    ) *)
  Hypothesis TW : towrite_stmt.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  (** 11-15 A_reportGO.report_siteGP (used P_dpushO.v l.25) *)
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  (** note_counters (UBSan: a call; 11-15 DU/Sp/A_notecnt.note_counters_siteA) with its cells (11-15 SREP_DEF_ZS_P l.444 ->
          du/LibRepCurDef_r2.LibRepCur_def_cnt_r2); note_msg (11-15 PA_notemsg.note_msg_siteO, P_dpushO.v l.25) with the msg
      cell (    du/LibRepDef2_r2.LR_DEF_MSG) *)
  Hypothesis note_counters_siteA_r2 : note_counters_siteA_r2_stmt.
  Hypothesis LibRepCur_def_cnt_r2 : LibRepCur_def_cnt_r2_stmt librep hp.
  Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2_stmt.
  Hypothesis LR_DEF_MSG : LR_DEF_MSG_stmt librep.
  (** keep + the cursor clear (11-15 KEEP_CUR P_dpushO.v l.439, A_keepcurO_stmt.keep_cur_defO_stmt); du/keep_cur_defO_stmt_r2 *)
  Hypothesis keep_cur_defO_stmt_r2 : keep_cur_defO_stmt_r2_stmt librep hp.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** the invariant across a machine-only step (         's U_A11_proof.v l.797 minvc_stepA, after 11-15 PA_fr_lib.minvc_step) *)
  Lemma minvc_stepA : forall F (d d' : DS) st m m' W (c c' : vmc),
    pactx_ok F -> MINVC F d st m c -> PCONSTS_any F m' ->
    munch W m m' -> wmono psegs m m' -> PA_fr_lib.wbelow W (ac_lo F) (ac_sp F + 1208) -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MINVC F d' st m' c'.
  Proof.
    intros F d d' st m m' W c c' AOK MC BAND' MU WM WB MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN.
    destruct MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *. pose proof P_V_OFF_val as EVO.
    exists LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact ET| exact HP| | exact MU| exact WM| eapply wbelow_scratchW; [exact WB| exact CE]].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (LR_FRAME m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply PA_fr_lib.wbelow_outside; [exact WB| lia]. }
    split. { rewrite <- EC in *. unfold allocinj_cells. rewrite EC, ES, EN. eapply allocinj_cells_frame; [exact ALLOCINJ| exact MU| exact WM| exact WB| lia]. }
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { rewrite EP. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply PA_fr_lib.wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.

  (** the core's tail from the deflate call's return (     (4): the Qed split at a call site; the statement is the
      proof state there, its proof the original tactics) *)
  Theorem u10_tail :
    forall (F : actxP),
    forall (d : DS),
    forall (st : PState),
    forall (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : pactx_ok F),
    forall (c : vmc),
    forall (MI : MINVC F d st m c),
    forall (scr : list byte),
    forall (SB0 : rw_cells psegs m (ac_sp F) [CB 48 scr]),
    forall (sc2 : list byte),
    forall (SBc2 : rw_cells psegs m (ac_sp F + 64) [CB 32 sc2]),
    forall (sc3 : list byte),
    forall (SBc3 : rw_cells psegs m (ac_sp F + 144) [CB 8 sc3]),
    forall (hl : list byte),
    forall (SB1 : rw_cells psegs m (ac_sp F + 264) [CB 240 hl]),
    forall (loc : list byte),
    forall (SB2 : rw_cells psegs m (ac_sp F + 1152) [CB 56 loc]),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (FRM : frm0 fc),
    forall (LA LBL : list block),
    forall (errv : word),
    forall (V : VAT psegs m (ac_sp F + P_V_OFF) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (BAND : PCONSTS_any F m),
    forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_ok m d LA),
    forall (HP : RHEAP st (ac_lb F ++ LA ++ LBL) m),
    forall (LR : librep m d (pws c) LA LBL),
    forall (ALLOCINJ : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (ps_so st)),
    forall (PAY : bytes_at psegs m (ac_pay F) (to_bytes (d_prog d))),
    forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB1 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR : rw_cells psegs m RERRNO [C4 errv]),
    forall (UP : stdout_ptr_cells m),
    forall (UR : prelro_cells0 m),
    forall (MEMI : mem_inv psegs m),
    forall (ST : stk psegs m (ac_lo F) (ac_sp F)),
    forall (AUX : rauxv_ok m (ac_ab F)),
    forall (A16 : ac_sp F mod 16 = 0),
    forall (CE : ATOP <= ac_lo F),
    forall (ALO : ac_lo F + 65536 <= ac_sp F),
    forall (AAB : ac_sp F + 1312 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + 64 < 2 ^ 31),
    forall (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62),
    let h1 : list byte := firstn 8 hl in
    let h2 : list byte := firstn 232 (skipn 8 hl) in
    let w264 : Z := zjunk (firstn 8 h1) in
    forall (HN0 : rw_cells psegs m (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
    forall (SH2 : rw_cells psegs m (ac_sp F + 272) [CB 232 h2]),
    forall (m1 : mem),
    forall (MU1 : munch [(ac_sp F + 264, ac_sp F + 272)] m m1),
    forall (WM1 : wmono psegs m m1),
    forall (MI1 : mem_inv psegs m1),
    forall (HN1 : rw_cells psegs m1 (ac_sp F + 264) [C8 Startup_kit.z64]),
    forall (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)),
    forall (BAND1 : PCONSTS_any F m1),
    forall (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c),
    forall (MC1 : MINVC F d st m1 c),
    forall (PR01 : presP F (winArmP F) m m1),
    forall (S0_1 : rw_cells psegs m1 (ac_sp F) [CB 48 scr]),
    forall (SC2_1 : rw_cells psegs m1 (ac_sp F + 64) [CB 32 sc2]),
    forall (SC3_1 : rw_cells psegs m1 (ac_sp F + 144) [CB 8 sc3]),
    forall (SH2_1 : rw_cells psegs m1 (ac_sp F + 272) [CB 232 h2]),
    forall (SB2_1 : rw_cells psegs m1 (ac_sp F + 1152) [CB 56 loc]),
    forall (LA1 LBL1 : list block),
    forall (errv1 : word),
    forall (V1' : VAT psegs m1 (ac_sp F + P_V_OFF) c),
    forall (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF1 : vm_wf d),
    forall (BAND1' : PCONSTS_any F m1),
    forall (CH1 : arena_chain psegs m1 (mv_arena c) (d_arena d) LA1),
    forall (SCR1 : scratch_ok m1 d LA1),
    forall (HP1 : RHEAP st (ac_lb F ++ LA1 ++ LBL1) m1),
    forall (LRX1 : librep m1 d (pws c) LA1 LBL1),
    forall (AEF1 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m1 d),
    forall (SO1 : stdout_file m1 (ps_so st)),
    forall (PAY1 : bytes_at psegs m1 (ac_pay F) (to_bytes (d_prog d))),
    forall (CFG1 : bytes_at psegs m1 (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB11 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB21 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB31 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR1 : rw_cells psegs m1 RERRNO [C4 errv1]),
    forall (UP1 : stdout_ptr_cells m1),
    forall (UR1 : prelro_cells0 m1),
    forall (MEMI1 : mem_inv psegs m1),
    forall (ST1' : stk psegs m1 (ac_lo F) (ac_sp F)),
    forall (AUX1 : rauxv_ok m1 (ac_ab F)),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ds : deflate_state),
    forall (d2 : DS),
    forall (st2 : PState),
    forall (o0 o1 o2 q1 q2 q3 q4 q5 q6 q7 o3 o4 o5 o6 : word),
    forall (FR2 : bvmap 5 word),
    forall (fc2 : bv 32),
    forall (m2 : mem),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (FRM2 : frm0 fc2),
    forall (MC2 : MINVC F d2 st2 m2 c2),
    forall (PR2 : presP F (hnWinO_r2 F (ac_sp F + 264)) m1 m2),
    forall (DI2 : dinv d2),
    forall (MF2 : mf 6 d d2),
    forall (PVP : 0 < pv < 2 ^ 64),
    forall (SLT : (slot < 16)%N),
    forall (HNR : 0 <= hnv < 2 ^ 64),
    forall (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}),
    forall (PWS2 : nthN slot (pws c2) 0 = pv),
    forall (PR12 : presP F (winArmP F) m1 m2),
    forall (PR02 : presP F (winArmP F) m m2),
    forall (S0_2 : rw_cells psegs m2 (ac_sp F) [CB 48 scr]),
    forall (SC2_2 : rw_cells psegs m2 (ac_sp F + 64) [CB 32 sc2]),
    forall (SC3_2 : rw_cells psegs m2 (ac_sp F + 144) [CB 8 sc3]),
    forall (SH2_2 : rw_cells psegs m2 (ac_sp F + 272) [CB 232 h2]),
    forall (SB2_2 : rw_cells psegs m2 (ac_sp F + 1152) [CB 56 loc]),
    forall (HN2 : rw_cells psegs m2 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]),
    forall (PVR : 0 <= pv < 2 ^ 64),
    forall (LA2 LBL2 : list block),
    forall (errv2 : word),
    forall (V2 : VAT psegs m2 (ac_sp F + P_V_OFF) c2),
    forall (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2),
    forall (WF2 : vm_wf d2),
    forall (BAND2 : PCONSTS_any F m2),
    forall (CH2 : arena_chain psegs m2 (mv_arena c2) (d_arena d2) LA2),
    forall (SCR2 : scratch_ok m2 d2 LA2),
    forall (HP2 : RHEAP st2 (ac_lb F ++ LA2 ++ LBL2) m2),
    forall (LR2 : librep m2 d2 (pws c2) LA2 LBL2),
    forall (AEF2 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m2 d2),
    forall (SO2 : stdout_file m2 (ps_so st2)),
    forall (PAY2 : bytes_at psegs m2 (ac_pay F) (to_bytes (d_prog d2))),
    forall (CFG2 : bytes_at psegs m2 (ac_cfg F) (to_bytes (d_cfg d2))),
    forall (IB12 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F),
    forall (IB32 : ac_pay F + zlength (d_prog d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR2 : rw_cells psegs m2 RERRNO [C4 errv2]),
    forall (UP2 : stdout_ptr_cells m2),
    forall (UR2 : prelro_cells0 m2),
    forall (MEMI2 : mem_inv psegs m2),
    forall (ST2 : stk psegs m2 (ac_lo F) (ac_sp F)),
    forall (AUX2 : rauxv_ok m2 (ac_ab F)),
    forall (T1 : zt_in_ok (d_t d2) = true),
    forall (T2 : zt_out_ok (d_t d2) = true),
    forall (T3 : zt_dict_ok (d_t d2) = true),
    forall (T4 : zt_win_ok (d_t d2) = true),
    forall (LA0 : list block),
    forall (p1 p2 p3 p4 : bptr),
    forall (A1 A2 A3 A4 : Z),
    forall (j1 j2 j3 : list byte),
    forall (ELA : LA2 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (SCC : rw_cells psegs m2 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]),
    forall (J1 : rw_cells psegs m2 (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1]),
    forall (J2 : rw_cells psegs m2 (A2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) j2]),
    forall (J3 : rw_cells psegs m2 (A3 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3]),
    forall (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA2 ++ LBL2)),
    forall (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA2 ++ LBL2)),
    forall (C1 : 0 < A1),
    forall (C2 : A1 mod 16 = 0),
    forall (C3 : 0 <= 8208),
    forall (C4' : A1 + 8208 <= ATOP),
    forall (C5 : A1 + 8208 <= 65536 ∨ 458752 <= A1),
    forall (D1 : 0 < A2),
    forall (D2 : A2 mod 16 = 0),
    forall (D3 : 0 <= 16400),
    forall (D4' : A2 + 16400 <= ATOP),
    forall (D5 : A2 + 16400 <= 65536 ∨ 458752 <= A2),
    forall (CI2 : rw_cells psegs m2 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
    forall (CO2 : rw_cells psegs m2 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
    let w144 : Z := zjunk (firstn 8 sc3) in
    forall (SC3w : rw_cells psegs m2 (ac_sp F + 144) [C8 (Z_to_bv 64 w144)]),
    forall (m3 : mem),
    forall (MU3 : munch [(ac_sp F + 144, ac_sp F + 152)] m2 m3),
    forall (WM3 : wmono psegs m2 m3),
    forall (MI3 : mem_inv psegs m3),
    forall (W3 : rw_cells psegs m3 (ac_sp F + 144) [C8 (Z_to_bv 64 (Z.of_N 10))]),
    forall (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)),
    forall (BAND3 : PCONSTS_any F m3),
    forall (V3 : VAT psegs m3 (ac_sp F + P_V_OFF) c2),
    forall (MC3 : MINVC F d2 st2 m3 c2),
    forall (PR23 : presP F (winArmP F) m2 m3),
    forall (PR03 : presP F (winArmP F) m m3),
    forall (S0_3 : rw_cells psegs m3 (ac_sp F) [CB 48 scr]),
    forall (SC2_3 : rw_cells psegs m3 (ac_sp F + 64) [CB 32 sc2]),
    forall (SH2_3 : rw_cells psegs m3 (ac_sp F + 272) [CB 232 h2]),
    forall (HN3 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]),
    forall (SB2_3 : rw_cells psegs m3 (ac_sp F + 1152) [CB 56 loc]),
    forall (CI3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
    forall (CO3 : rw_cells psegs m3 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
    forall (m4 : mem),
    forall (c3 : vmc),
    forall (MC4 : MINVC F d3 st2 m4 c3),
    forall (EH3 : mv_h c3 = mv_h c2),
    forall (EA3 : mv_arena c3 = mv_arena c2),
    forall (K23 : PA_model.dkeep d2 d3),
    forall (MF23 : mf 0 d2 d3),
    forall (DI3 : dinv d3),
    forall (ILEN : zlength inb <= 8192),
    forall (IBY : Forall (λ b : Z, 0 <= b < 256) inb),
    forall (INB4 : bytes_at psegs m4 (A1 + 16) (to_bytes inb)),
    forall (MU4 : munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + P_V_OFF + 168, ac_sp F + P_V_OFF + 176); (A1 + 16, A1 + 16 + 8192); (ac_sp F - 96, ac_sp F)] m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (PR34 : presP F (winVP F) m3 m4),
    forall (PWS3 : pws c3 = pws c2),
    forall (J3P : d_prog d3 = d_prog d2),
    forall (J3C : d_cfg d3 = d_cfg d2),
    forall (J3F : d_fe d3 = d_fe d2),
    forall (J3H : d_h d3 = d_h d2),
    forall (J3T : d_t d3 = d_t d2),
    forall (J3A : d_arena d3 = d_arena d2),
    forall (J3B : d_blocks d3 = d_blocks d2),
    forall (J3S : d_sched32 d3 = d_sched32 d2),
    forall (J3N : d_alloc_n d3 = d_alloc_n d2),
    forall (J3OB : d_out_bytes d3 = d_out_bytes d2),
    forall (J3OW : d_out_written d3 = d_out_written d2),
    forall (J3DG : d_digest d3 = d_digest d2),
    forall (J3TE : d_terse d3 = d_terse d2),
    forall (PC3 : d_pc d3 <= d_fe d3),
    forall (NINR : 0 <= zlength inb <= 8192),
    forall (S0_4 : rw_cells psegs m4 (ac_sp F) [CB 48 scr]),
    forall (SC2_4 : rw_cells psegs m4 (ac_sp F + 64) [CB 32 sc2]),
    forall (SH2_4 : rw_cells psegs m4 (ac_sp F + 272) [CB 232 h2]),
    forall (HN4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]),
    forall (SB2_4 : rw_cells psegs m4 (ac_sp F + 1152) [CB 56 loc]),
    forall (W4 : rw_cells psegs m4 (ac_sp F + 144) [C8 (Z_to_bv 64 (Z.of_N 10))]),
    forall (CI4 : rw_cells psegs m4 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
    forall (CO4 : rw_cells psegs m4 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
    forall (LA4 LBL4 : list block),
    forall (errv4 : word),
    forall (V4 : VAT psegs m4 (ac_sp F + P_V_OFF) c3),
    forall (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
    forall (WF4 : vm_wf d3),
    forall (BAND4 : PCONSTS_any F m4),
    forall (CH4 : arena_chain psegs m4 (mv_arena c3) (d_arena d3) LA4),
    forall (SCR4 : scratch_ok m4 d3 LA4),
    forall (HP4 : RHEAP st2 (ac_lb F ++ LA4 ++ LBL4) m4),
    forall (LR4 : librep m4 d3 (pws c3) LA4 LBL4),
    forall (AEF4 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m4 d3),
    forall (SO4 : stdout_file m4 (ps_so st2)),
    let P3 : list byte := to_bytes (d_prog d3) in
    forall (PAY4 : bytes_at psegs m4 (ac_pay F) P3),
    forall (CFG4 : bytes_at psegs m4 (ac_cfg F) (to_bytes (d_cfg d3))),
    forall (IB14 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F),
    forall (IB34 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR4 : rw_cells psegs m4 RERRNO [C4 errv4]),
    forall (UP4 : stdout_ptr_cells m4),
    forall (UR4 : prelro_cells0 m4),
    forall (MEMI4 : mem_inv psegs m4),
    forall (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)),
    forall (AUX4 : rauxv_ok m4 (ac_ab F)),
    forall (WFC4 : vmc_wf c3),
    forall (PRE4 : u8_pre (ac_sp F + P_V_OFF) c3 P3),
    forall (PPOS4 : 0 < ac_pay F),
    forall (PTOP4 : ac_pay F + zlength (d_prog d3) <= ATOP),
    forall (G1 : mv_prog c3 = ac_pay F),
    forall (G2 : mv_prog_len c3 = zlength (d_prog d3)),
    forall (G3 : mv_pc c3 = d_pc d3),
    forall (G4 : mv_op_off c3 = d_op_off d3),
    forall (G5 : mv_frame_end c3 = d_fe d3),
    forall (Grest : mv_cfg c3 = ac_cfg F ∧ mv_cfg_len c3 = zlength (d_cfg d3) ∧ mv_repeats c3 = d_repeats d3 ∧ mv_terse c3 = zb (d_terse d3) ∧ mv_step_max c3 = d_step_max d3 ∧ mv_budget c3 = d_budget d3 ∧ mv_steps c3 = d_steps d3 ∧ mv_n_ok c3 = d_n_ok d3 ∧ mv_n_liberr c3 = d_n_liberr d3 ∧ mv_n_skip c3 = d_n_skip d3 ∧ mv_saw_liberr c3 = zb (d_saw_liberr d3) ∧ mv_last_rc c3 = d_last_rc d3 ∧ mv_n_chk c3 = d_n_chk d3 ∧ mv_n_fail c3 = d_n_fail d3 ∧ mv_failed c3 = zb (d_failed d3) ∧ mv_alloc_base c3 = d_alloc_base d3 ∧ mv_out_bytes c3 = d_out_bytes d3 ∧ mv_out_written c3 = d_out_written d3 ∧ mv_digest c3 = d_digest d3 ∧ mv_rng c3 = d_rng d3 ∧ mv_live c3 = d_live d3 ∧ hs_rel hp (d_h d3) (mv_h c3) ∧ mv_bits c3 = d_bits d3 ∧ mv_nbits c3 = d_nbits d3),
    let ocN : N := (A26D.boundedD SC_OUT d3).1 in
    let d4 : DS := (A26D.boundedD SC_OUT d3).2 in
    forall (d5 : DS),
    let b2 : Z := u8_val (v8 (v8 c3)) P3 in
    forall (EU5 : A26D.u8D d4 = (b2, d5)),
    let b0 : Z := u8_val c3 P3 in
    let b1 : Z := u8_val (v8 c3) P3 in
    forall (cap : Z),
    forall (ECAP : cap = (b0 + 256 * b1) mod 16385),
    forall (OCV : Z.of_N ocN = cap),
    let c5 : vmc := v8 (v8 (v8 c3)) in
    forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5),
    forall (WF5 : vm_wf d5),
    forall (KD35 : PA_model.dkeep d3 d5),
    forall (PS5 : PA_model.prstep d3 d5),
    forall (E5P : d_prog d5 = d_prog d3),
    forall (E5C : d_cfg d5 = d_cfg d3),
    forall (E5F : d_fe d5 = d_fe d3),
    forall (E5H : d_h d5 = d_h d3),
    forall (E5T : d_t d5 = d_t d3),
    forall (E5A : d_arena d5 = d_arena d3),
    forall (E5B : d_blocks d5 = d_blocks d3),
    forall (E5S : d_sched32 d5 = d_sched32 d3),
    forall (E5N : d_alloc_n d5 = d_alloc_n d3),
    forall (E5OB : d_out_bytes d5 = d_out_bytes d3),
    forall (E5OW : d_out_written d5 = d_out_written d3),
    forall (E5DG : d_digest d5 = d_digest d3),
    forall (E5TE : d_terse d5 = d_terse d3),
    forall (MF35 : mf 0 d3 d5),
    forall (PC5 : d_pc d5 <= d_fe d5),
    forall (DI5 : dinv d5),
    forall (MF05 : mf 6 d d5),
    forall (B0R : 0 <= b0 < 256),
    forall (B1R : 0 <= b1 < 256),
    forall (B2R : 0 <= b2 < 256),
    forall (CAPR : 0 <= cap <= 16384),
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (ECALL : deflate_gm (hd_lookup (zt_heads (d_t d5)) (ds_gzhead ds)) ds {| zc_input := inb; zc_avail_out := cap; zc_strm := z |} (b2 mod 7) = (ds', zr)),
    forall (m5 : mem),
    forall (y11 y12 y13 : word),
    forall (V5 : VAT psegs m5 (ac_sp F + 504) c5),
    forall (PB5 : u8ro psegs m5 (mv_prog c3) P3),
    forall (MU5 : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24)] m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (MI5 : mem_inv psegs m5),
    forall (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)),
    forall (BAND5 : PCONSTS_any F m5),
    forall (MC5 : MINVC F d5 st2 m5 c5),
    forall (PR45 : presP F (winArmP F) m4 m5),
    forall (S0_5 : rw_cells psegs m5 (ac_sp F) [CB 48 scr]),
    forall (SC2_5 : rw_cells psegs m5 (ac_sp F + 64) [CB 32 sc2]),
    forall (SH2_5 : rw_cells psegs m5 (ac_sp F + 272) [CB 232 h2]),
    forall (HN5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]),
    forall (SB2_5 : rw_cells psegs m5 (ac_sp F + 1152) [CB 56 loc]),
    forall (W5 : rw_cells psegs m5 (ac_sp F + 144) [C8 (Z_to_bv 64 (Z.of_N 10))]),
    forall (CI5 : rw_cells psegs m5 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
    forall (CO5 : rw_cells psegs m5 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
    forall (NTH5 : nthN slot (d_h d5) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}),
    forall (HPS5 : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_def z ds)),
    forall (PWS5 : nthN slot (pws c5) 0 = pv),
    forall (PVP' : 0 < pv),
    forall (PVT : pv + 112 <= ATOP),
    forall (ni ai no ao : word),
    forall (NI5 : rw_cells psegs m5 pv [C8 ni]),
    forall (AI5 : rw_cells psegs m5 (pv + 8) [C4 ai]),
    forall (NO5 : rw_cells psegs m5 (pv + 24) [C8 no]),
    forall (AO5 : rw_cells psegs m5 (pv + 32) [C4 ao]),
    forall (PVAL : pv mod 8 = 0),
    forall (LA5 LBL5 : list block),
    forall (errv5 : word),
    forall (V5' : VAT psegs m5 (ac_sp F + P_V_OFF) c5),
    forall (REL5' : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5),
    forall (WF5' : vm_wf d5),
    forall (BAND5' : PCONSTS_any F m5),
    forall (CH5 : arena_chain psegs m5 (mv_arena c5) (d_arena d5) LA5),
    forall (SCR5 : scratch_ok m5 d5 LA5),
    forall (HP5 : RHEAP st2 (ac_lb F ++ LA5 ++ LBL5) m5),
    forall (LR5 : librep m5 d5 (pws c5) LA5 LBL5),
    forall (AEF5 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m5 d5),
    forall (SO5 : stdout_file m5 (ps_so st2)),
    forall (PAY5 : bytes_at psegs m5 (ac_pay F) (to_bytes (d_prog d5))),
    forall (CFG5 : bytes_at psegs m5 (ac_cfg F) (to_bytes (d_cfg d5))),
    forall (IB15 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB25 : ac_cfg F + zlength (d_cfg d5) <= ac_pay F),
    forall (IB35 : ac_pay F + zlength (d_prog d5) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR5 : rw_cells psegs m5 RERRNO [C4 errv5]),
    forall (UP5 : stdout_ptr_cells m5),
    forall (UR5 : prelro_cells0 m5),
    forall (MEMI5 : mem_inv psegs m5),
    forall (ST5' : stk psegs m5 (ac_lo F) (ac_sp F)),
    forall (AUX5 : rauxv_ok m5 (ac_ab F)),
    forall (sp5 : bptr),
    forall (SA5 St5 : Z),
    forall (INS5 : In (sp5, SA5, St5) (lib_arena LA5)),
    forall (SA5a : SA5 + 16 <= pv),
    forall (SA5b : pv + 112 <= SA5 + St5),
    forall (Q1 : 0 < SA5),
    forall (Q2 : SA5 mod 16 = 0),
    forall (Q3 : 0 <= St5),
    forall (Q4 : SA5 + St5 <= ATOP),
    forall (Q5 : SA5 + St5 <= 65536 ∨ 458752 <= SA5),
    forall (PVI : pv + 112 <= 65536 ∨ 458752 <= pv),
    forall (PV40 : pv + 40 <= 2 ^ 64),
    forall (PVS : pv + 40 <= PDSL_STATICS ∨ PDSL_STATICS + 88 <= pv),
    forall (SIN5 : 0 <= A1 + 16 < 2 ^ 64),
    forall (SOUT5 : 0 <= A2 + 16 < 2 ^ 64),
    forall (NIN5 : 0 <= zlength inb < 2 ^ 64),
    forall (m6 : mem),
    forall (y12' y13' y14' : word),
    forall (MU6 : munch [(pv, pv + 12); (pv + 24, pv + 36)] m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (MI6 : mem_inv psegs m6),
    forall (NI6 : rw_cells psegs m6 pv [C8 (Z_to_bv 64 (A1 + 16))]),
    forall (AI6 : rw_cells psegs m6 (pv + 8) [C4 (Z_to_bv 64 (zlength inb))]),
    forall (NO6 : rw_cells psegs m6 (pv + 24) [C8 (Z_to_bv 64 (A2 + 16))]),
    forall (AO6 : rw_cells psegs m6 (pv + 32) [C4 (Z_to_bv 64 cap)]),
    forall (MC6 : MINVC F d5 st2 m6 c5),
    forall (T15 : zt_in_ok (d_t d5) = true),
    forall (T25 : zt_out_ok (d_t d5) = true),
    forall (T35 : zt_dict_ok (d_t d5) = true),
    forall (T45 : zt_win_ok (d_t d5) = true),
    forall (LA05 : list block),
    forall (q1' q2' q3' q4' : bptr),
    forall (B3 B4 : Z),
    forall (k1 k2 k3 : list byte),
    forall (K15 : rw_cells psegs m5 (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) k1]),
    forall (K25 : rw_cells psegs m5 (A2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) k2]),
    forall (ELA5 : LA5 = LA05 ++ [(q4', B4, 32784); (q3', B3, 32784); (q2', A2, 16400); (q1', A1, 8208)]),
    forall (SCC5 : rw_cells psegs m5 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (B3 + 16)); C8 (Z_to_bv 64 (B4 + 16))]),
    forall (K35 : rw_cells psegs m5 (B3 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) k3]),
    forall (IQ1 : In (q1', A1, 8208) (ac_lb F ++ LA5 ++ LBL5)),
    forall (IQ2 : In (q2', A2, 16400) (ac_lb F ++ LA5 ++ LBL5)),
    forall (R12 : A1 mod 16 = 0),
    forall (R11 : 0 < A1),
    forall (R13 : 0 <= 8208),
    forall (R15 : A1 + 8208 <= 65536 ∨ 458752 <= A1),
    forall (R14 : A1 + 8208 <= ATOP),
    forall (R22 : A2 mod 16 = 0),
    forall (R21 : 0 < A2),
    forall (R23 : 0 <= 16400),
    forall (R25 : A2 + 16400 <= 65536 ∨ 458752 <= A2),
    forall (R24 : A2 + 16400 <= ATOP),
    forall (TL5 : scr_tail LA5 = [(q3', B3, 32784); (q2', A2, 16400); (q1', A1, 8208)]),
    forall (SEPz1 : SA5 + St5 <= A1 ∨ A1 + 8208 <= SA5),
    forall (SEPz2 : SA5 + St5 <= A2 ∨ A2 + 16400 <= SA5),
    forall (INB6 : bytes_at psegs m6 (A1 + 16) (to_bytes inb)),
    forall (CI6 : rw_cells psegs m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
    forall (CO6 : rw_cells psegs m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
    forall (LA6 LBL6 : list block),
    forall (errv6 : word),
    forall (V6 : VAT psegs m6 (ac_sp F + P_V_OFF) c5),
    forall (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5),
    forall (WF6 : vm_wf d5),
    forall (BAND6 : PCONSTS_any F m6),
    forall (CH6 : arena_chain psegs m6 (mv_arena c5) (d_arena d5) LA6),
    forall (SCR6 : scratch_ok m6 d5 LA6),
    forall (HP6 : RHEAP st2 (ac_lb F ++ LA6 ++ LBL6) m6),
    forall (LR6 : librep m6 d5 (pws c5) LA6 LBL6),
    forall (AEF6 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m6 d5),
    forall (SO6 : stdout_file m6 (ps_so st2)),
    forall (PAY6 : bytes_at psegs m6 (ac_pay F) (to_bytes (d_prog d5))),
    forall (CFG6 : bytes_at psegs m6 (ac_cfg F) (to_bytes (d_cfg d5))),
    forall (IB16 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB26 : ac_cfg F + zlength (d_cfg d5) <= ac_pay F),
    forall (IB36 : ac_pay F + zlength (d_prog d5) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR6 : rw_cells psegs m6 RERRNO [C4 errv6]),
    forall (UP6 : stdout_ptr_cells m6),
    forall (UR6 : prelro_cells0 m6),
    forall (MEMI6 : mem_inv psegs m6),
    forall (ST6 : stk psegs m6 (ac_lo F) (ac_sp F)),
    forall (AUX6 : rauxv_ok m6 (ac_ab F)),
    forall (NL6 : MemInvPcNL hp F d5 st2 m6 c5 LA6 LBL6 errv6),
    forall (RA6 : bv_unsigned (Z_to_bv 64 U10_RET_DEFLATE) mod 2 = 0),
    forall (CUR6 : zs_curwR m6 (nthN slot (pws c5) 0) (Z_to_bv 64 (A1 + 16)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 (A2 + 16)) (Z_to_bv 64 cap)),
    forall (FLR6 : 0 <= b2 mod 7 <= 6),
    forall (ILN6 : zlength inb <= 8192),
    forall (SIN6 : 0 <= A1 + 16 < 2 ^ 64),
    forall (SOUT6 : 0 <= A2 + 16 < 2 ^ 64),
    forall (m7 : mem),
    forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    forall (fc7 : bv 32),
    forall (FRM7 : frm0 fc7),
    forall (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31),
    forall (CONS : 0 <= zr_consumed zr <= zlength inb),
    forall (OUTL : 0 <= zlength (zr_output zr) <= cap),
    forall (OUTB : Forall (λ b : Z, 0 <= b < 256) (zr_output zr)),
    forall (NL7 : MemInvPcNL hp F d5 st2 m7 c5 LA6 LBL6 errv6),
    forall (LR7 : librep m7 (sd_h d5 (set_nthN slot (d_h d5) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv 256 |})) (pws c5) LA6 LBL6),
    forall (CUR7 : zs_curwR m7 (nthN slot (pws c5) 0) (Z_to_bv 64 (A1 + 16 + zr_consumed zr)) (Z_to_bv 64 (zlength inb - zr_consumed zr)) (Z_to_bv 64 (A2 + 16 + zlength (zr_output zr))) (Z_to_bv 64 (cap - zlength (zr_output zr)))),
    forall (OUT7 : bytes_at psegs m7 (A2 + 16) (to_bytes (zr_output zr))),
    forall (CI7 : rw_cells psegs m7 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
    forall (CO7 : rw_cells psegs m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
    forall (PR67 : presP F (λ _ : Z, False) m6 m7),
    forall (V7 : VAT psegs m7 (ac_sp F + P_V_OFF) c5),
    forall (REL7 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5),
    forall (WF7 : vm_wf d5),
    forall (BAND7 : PCONSTS_any F m7),
    forall (CH7 : arena_chain psegs m7 (mv_arena c5) (d_arena d5) LA6),
    forall (SCR7 : scratch_ok m7 d5 LA6),
    forall (HP7 : RHEAP st2 (ac_lb F ++ LA6 ++ LBL6) m7),
    forall (AEF7 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m7 d5),
    forall (SO7 : stdout_file m7 (ps_so st2)),
    forall (PAY7 : bytes_at psegs m7 (ac_pay F) (to_bytes (d_prog d5))),
    forall (CFG7 : bytes_at psegs m7 (ac_cfg F) (to_bytes (d_cfg d5))),
    forall (IB17 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB27 : ac_cfg F + zlength (d_cfg d5) <= ac_pay F),
    forall (IB37 : ac_pay F + zlength (d_prog d5) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR7 : rw_cells psegs m7 RERRNO [C4 errv6]),
    forall (UP7 : stdout_ptr_cells m7),
    forall (UR7 : prelro_cells0 m7),
    forall (MEMI7 : mem_inv psegs m7),
    forall (ST7 : stk psegs m7 (ac_lo F) (ac_sp F)),
    forall (AUX7 : rauxv_ok m7 (ac_ab F)),
    forall (HN6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]),
    forall (HN7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]),
    evt psegs (λ ms' : machine_state, implM psegs ((ZArmsGen.hstore slot K_DEF (ZO_def (zr_strm zr) ds') (Z.lor hnv DEF_USED);;; znote ps_so set_so_ps (s "def_push wb=" ++ sdecZ (WB_OF hnv) ++ s " flush=" ++ sdecZ (b2 mod 7) ++ s " in=" ++ udecZ (zlength inb) ++ s " cap=" ++ udecZ cap ++ s " rc=" ++ sdecZ (zr_rc zr) ++ s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl);;; zreport ps_so set_so_ps (s "def_push") (zr_rc zr) (zr_output zr);;; ZArmsGen.note_counters ps_so set_so_ps (zr_strm zr);;; ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr);;; keepD raw_malloc raw_free K_ZBUF (zr_output zr);;; ret (if (zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END) then DSL_OK else DSL_LIBERR)) d5) st2 (λ (r : Z * DS) (st' : PState) (ms'0 : machine_state), implM psegs (accountD (Z.of_N 10) r.1 r.2) st' (arm_postP librep hp F 10 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'0) ms') (MS (mkR (Z_to_bv 64 U10_RET_DEFLATE) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0' t1' t2' (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 b0) (Z_to_bv 64 (zr_rc zr)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 cap) (Z_to_bv 64 (b2 mod 7)) (Z_to_bv 64 pv) (Z_to_bv 64 (U10_FLUSHES + 4 * (b2 mod 7))) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 2) (Z_to_bv 64 1) t3' t4' t5' t6') FR2 (Z_to_bv 64 U10_RET_DEFLATE) fc7 None m7 (seg_rom psegs)).
  Proof.
    intros F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 FR fc m AOK c MI scr SB0 sc2 SBc2 sc3 SBc3 hl SB1 loc SB2 DI ROOM NOK NLE NSK NB0 FRM LA LBL errv V REL WF BAND CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX A16 CE ALO AAB AB47 INB AL AH RM1 RM2 RM3 h1 h2 w264 HN0 SH2 m1 MU1 WM1 MI1 HN1 ST1 BAND1 V1 MC1 PR01 S0_1 SC2_1 SC3_1 SH2_1 SB2_1 LA1 LBL1 errv1 V1' REL1 WF1 BAND1' CH1 SCR1 HP1 LRX1 AEF1 SO1 PAY1 CFG1 IB11 IB21 IB31 ERR1 UP1 UR1 MEMI1 ST1' AUX1 slot hnv z ds d2 st2 o0 o1 o2 q1 q2 q3 q4 q5 q6 q7 o3 o4 o5 o6 FR2 fc2 m2 c2 pv FRM2 MC2 PR2 DI2 MF2 PVP SLT HNR NTH2 PWS2 PR12 PR02 S0_2 SC2_2 SC3_2 SH2_2 SB2_2 HN2 PVR LA2 LBL2 errv2 V2 REL2 WF2 BAND2 CH2 SCR2 HP2 LR2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 MEMI2 ST2 AUX2 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCC J1 J2 J3 IN1 IN2 C1 C2 C3 C4' C5 D1 D2 D3 D4' D5 CI2 CO2 w144 SC3w m3 MU3 WM3 MI3 W3 ST3 BAND3 V3 MC3 PR23 PR03 S0_3 SC2_3 SH2_3 HN3 SB2_3 CI3 CO3 inb d3 y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 m4 c3 MC4 EH3 EA3 K23 MF23 DI3 ILEN IBY INB4 MU4 WM4 PR34 PWS3 J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE PC3 NINR S0_4 SC2_4 SH2_4 HN4 SB2_4 W4 CI4 CO4 LA4 LBL4 errv4 V4 REL4 WF4 BAND4 CH4 SCR4 HP4 LR4 AEF4 SO4 P3 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 MEMI4 ST4 AUX4 WFC4 PRE4 PPOS4 PTOP4 G1 G2 G3 G4 G5 Grest ocN d4 d5 b2 EU5 b0 b1 cap ECAP OCV c5 REL5 WF5 KD35 PS5 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE MF35 PC5 DI5 MF05 B0R B1R B2R CAPR ds' zr ECALL m5 y11 y12 y13 V5 PB5 MU5 WM5 MI5 ST5 BAND5 MC5 PR45 S0_5 SC2_5 SH2_5 HN5 SB2_5 W5 CI5 CO5 NTH5 HPS5 PWS5 PVP' PVT ni ai no ao NI5 AI5 NO5 AO5 PVAL LA5 LBL5 errv5 V5' REL5' WF5' BAND5' CH5 SCR5 HP5 LR5 AEF5 SO5 PAY5 CFG5 IB15 IB25 IB35 ERR5 UP5 UR5 MEMI5 ST5' AUX5 sp5 SA5 St5 INS5 SA5a SA5b Q1 Q2 Q3 Q4 Q5 PVI PV40 PVS SIN5 SOUT5 NIN5 m6 y12' y13' y14' MU6 WM6 MI6 NI6 AI6 NO6 AO6 MC6 T15 T25 T35 T45 LA05 q1' q2' q3' q4' B3 B4 k1 k2 k3 K15 K25 ELA5 SCC5 K35 IQ1 IQ2 R12 R11 R13 R15 R14 R22 R21 R23 R25 R24 TL5 SEPz1 SEPz2 INB6 CI6 CO6 LA6 LBL6 errv6 V6 REL6 WF6 BAND6 CH6 SCR6 HP6 LR6 AEF6 SO6 PAY6 CFG6 IB16 IB26 IB36 ERR6 UP6 UR6 MEMI6 ST6 AUX6 NL6 RA6 CUR6 FLR6 ILN6 SIN6 SOUT6 m7 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fc7 FRM7 RCR CONS OUTL OUTB NL7 LR7 CUR7 OUT7 CI7 CO7 PR67 V7 REL7 WF7 BAND7 CH7 SCR7 HP7 AEF7 SO7 PAY7 CFG7 IB17 IB27 IB37 ERR7 UP7 UR7 MEMI7 ST7 AUX7 HN6 HN7.
    (* ==== target_run+0x1570: s1 := rc ; dsl_hset(V, K_DEF, s, s, hn | DEF_USED) ==== *)
    eapply (u10_s4 _ (ac_sp F) pv hnv _ m7 FR2 fc7); [exact HNR| exact MEMI7| exact HN7|].
    pose proof (u8_pre_ofA hp F d5 st2 m7 c5 LA6 LBL6 AOK V7 REL7 WF7 CH7 HP7 IB17 IB27 IB37) as (WFC7 & _ & _ & _).
    set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv 256 |}).
    assert (HN256 : 0 <= Z.lor hnv 256 < 2^64) by exact (lor256_u64O hnv HNR).
    assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d5) h_empty) = h_kind e' -> nthN j (pws c5) 0 <> pv).
    { intros j Hj Hk. rewrite <- PWS5.
      assert (Hjl : (N.to_nat j < length (d_h d5))%nat) by (rewrite (vw_h_len _ WF7); clear - Hj SLT; lia).
      assert (INj : In (nthN j (d_h d5) h_empty) (d_h d5)) by (rewrite nthN_nth; apply nth_In; exact Hjl).
      destruct (LR_KINDS m6 d5 (pws c5) LA6 LBL6 _ LR6 INj) as ((KD & _) & _).
      destruct (KD Hk) as (zj & dsj & Hpj).
      apply (LR_WORDS_APART m6 d5 (pws c5) LA6 LBL6 j slot LR6);
        [clear - Hj SLT; lia| exact SLT| clear - Hj; lia| rewrite Hpj; discriminate| rewrite HPS5; discriminate]. }
    eapply evt_cut.
    { unfold U10_HSET.
      eapply (hset_siteA_r2 (ac_pay F) (ac_cfg F) d5 c5 slot e' (ac_sp F + 504) pv (Z.lor hnv 256) m7 FR2 fc7);
        [ exact V7 | exact REL7 | exact WF7 | exact WFC7 | clear - A16; Z.div_mod_to_equations; lia | clear - CE ALO AL; lia
        | unfold VSIZE; clear - AAB AB47; lia | exact MEMI7 | exact SLT | exact PWS5 | rewrite NTH5; reflexivity | exact FIRST
        | reflexivity | apply LR_HP_SOME; clear - PVP; lia | clear - PVP; lia | exact HN256 | cbn; unfold K_DEF; lia ]. }
    intros ms8 (y5' & y6' & y7' & y10' & y15' & y16' & y17' & m8 & -> & MU8 & WM8 & MI8 & V8 & REL8 & WFC8 & PWS8).
    rewrite (ret_pc_even U10_RET_HSET) by (unfold U10_RET_HSET; cbn; lia).
    (* ---- the model: hstore slot K_DEF (z', ds') (hn | DEF_USED) ---- *)
    apply evt_done.
    unfold ZArmsGen.hstore. apply implMD_modify_bind.
    change (Z.lor hnv DEF_USED) with (Z.lor hnv 256).
    fold e'.
    set (Dt := sd_h d5 (set_nthN slot (d_h d5) e')) in *.
    set (c6 := VmCells.set_h c5 (set_nth (N.to_nat slot) (mv_h c5) (h_kind e', pv, Z.lor hnv 256))) in *.
    assert (DIt : dinv Dt) by (unfold Dt, e'; apply hstore_dinv; [exact DI5| reflexivity| unfold K_DEF; clear; lia| exact HN256]).
    assert (BAND8 : PCONSTS_any F m8) by band3 BAND7 MU8 WM8.
    assert (ST8 : stk psegs m8 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST7| exact MU8| exact WM8| cbn; unfold P_V_OFF; clear - CE ALO; lia]).
    assert (WB8 : Forall (fun iv : Z * Z => ac_lo F <= fst iv /\ snd iv <= ac_sp F + P_LOCALS_OFF) [(ac_sp F + 504 + 192, ac_sp F + 504 + 576)])
      by (clear - CE ALO; unfold P_LOCALS_OFF; repeat constructor; cbn; lia).
    assert (LR7' : librep m7 Dt (pws c6) LA6 LBL6) by (rewrite PWS8; exact LR7).
    assert (MC8 : MINVC F Dt st2 m8 c6).
    { exact (minvc_reframe_h_r2 LR_FRAME LR_VM F d5 Dt st2 m7 m8 _ c5 c6 LA6 LBL6 errv6 V7 REL7 WF7 CH7 SCR7 HP7 LR7' AEF7 SO7
               PAY7 CFG7 IB17 IB27 IB37 ERR7 UP7 UR7 AUX7 AOK BAND8 MU8 WM8 WB8 MI8 ST8 V8 REL8 (di_wf _ DIt) eq_refl
               eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). }
    (* ---- the cursor and hn cells at m8 ---- *)
    rewrite PWS5 in CUR7. unfold zs_curwR in CUR7. rewrite ?Z.add_0_r in CUR7. destruct CUR7 as (NI7 & AI7 & NO7 & AO7).
    assert (TR78 : forall A cs, rw_cells psegs m7 A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F + 504 + 192 -> rw_cells psegs m8 A cs).
    { intros A cs H HX. eapply rw_cells_transport; [exact H| exact MU8| exact WM8| cbn; clear - HX; lia]. }
    assert (AI8 : rw_cells psegs m8 (pv + 8) [C4 (Z_to_bv 64 (zlength inb - zr_consumed zr))]) by (apply TR78; [exact AI7| cbn; clear - PVT CE ALO AL; lia]).
    assert (AO8 : rw_cells psegs m8 (pv + 32) [C4 (Z_to_bv 64 (cap - zlength (zr_output zr)))]) by (apply TR78; [exact AO7| cbn; clear - PVT CE ALO AL; lia]).
    assert (HN8 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (apply TR78; [exact HN7| cbn; clear; lia]).
    assert (CAP31 : cap < 2^31) by (clear - CAPR; lia).
    assert (AOR : 0 <= cap - zlength (zr_output zr) <= cap) by (clear - OUTL; lia).
    assert (AIR : 0 <= zlength inb - zr_consumed zr < 2^32) by (clear - CONS ILN6; lia).
    assert (FL7 : 0 <= b2 mod 7 < 7) by (clear - FLR6; lia).
    (* ==== target_run+0x1590: the null test ; the note's arguments ; produced ; dsl_note ==== *)
    apply implM_prefix'.
    eapply (u10_s5 _ (ac_sp F) pv hnv (zlength inb) cap (cap - zlength (zr_output zr)) (zlength inb - zr_consumed zr) (b2 mod 7)
              _ _ m8 FR2 fc7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HNR (proj1 PVP) PV40 AOR CAP31 AIR FL7 MI8
              (rw_cells_C8_CB10 _ _ _ HN8) AI8 AO8).
    replace (cap - (cap - zlength (zr_output zr))) with (zlength (zr_output zr)) by (clear; lia).
    apply evt_done.
    (* ---- the model: the push line (note_siteG_r2, sp = SPF, frame []) ---- *)
    rewrite (wb_of_modO hnv) by (clear - HNR; lia).
    change (s"def_push wb=" ++ sdecZ (hnv mod 256 - 64) ++ s" flush=" ++ sdecZ (b2 mod 7) ++ s" in=" ++ udecZ (zlength inb)
            ++ s" cap=" ++ udecZ cap ++ s" rc=" ++ sdecZ (zr_rc zr) ++ s" left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl)
      with (push_lineO (hnv mod 256 - 64) (b2 mod 7) (zlength inb) cap (zr_rc zr) (zlength inb - zr_consumed zr)).
    assert (WBR : -2^31 <= hnv mod 256 - 64 < 2^31) by (clear - HNR; pose proof (Z.mod_pos_bound hnv 256 ltac:(lia)); lia).
    assert (FLR7 : -2^31 <= b2 mod 7 < 2^31) by (clear - FL7; lia).
    assert (NINR' : 0 <= zlength inb < 2^64) by (clear - NINR; lia).
    assert (CAPR' : 0 <= cap < 2^64) by (clear - CAPR; lia).
    assert (AIR' : 0 <= zlength inb - zr_consumed zr < 2^64) by (clear - AIR; lia).
    assert (OB8 : d_out_bytes Dt + 239 < 2^63).
    { change (d_out_bytes Dt) with (d_out_bytes d5). pose proof (mf_out_bytes _ _ _ MF05) as OBX. clear - OBX RM3. lia. }
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) Dt st2 m8 c6 ZF_def_push_wb _
                [PA_i (hnv mod 256 - 64); PA_i (b2 mod 7); PA_lu (zlength inb); PA_lu cap; PA_i (zr_rc zr); PA_lu (zlength inb - zr_consumed zr)]
                U10_FMT_PUSH [] []).
      - exact AOK.
      - exact MC8.
      - apply rw_cells_nil17. clear - AAB AB47 CE ALO AL. lia.
      - cbn. clear. lia.
      - exact A16.
      - unfold P_VNOTE_DEPTH_r2. clear - CE ALO. lia.
      - cbn [u64s]. apply bytes_at_nil. clear - AAB AB47 CE ALO AL. lia.
      - vm_compute. reflexivity.
      - cbn [args_static_r2 arg_static_r2 app].
        split; [split; [exact WBR| rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32O]|].
        split; [split; [exact FLR7| rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32O]|].
        split; [split; [exact NINR'| apply unsigned_lit; exact NINR']|].
        split; [split; [exact CAPR'| apply unsigned_lit; exact CAPR']|].
        split; [split; [exact RCR| rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32O]|].
        split; [split; [exact AIR'| apply unsigned_lit; exact AIR']| exact I].
      - unfold push_lineO, nl. apply zline_def_push; assumption.
      - vm_compute. reflexivity.
      - apply push_lineO_len.
      - apply push_lineO_bytes.
      - cbv [ZIface.zlength Prelim.zlength length Z.of_nat]. clear. lia.
      - exact OB8.
      - exact FRM7. }
    cbv beta. intros [] d9 st9 ms9 PO9.
    destruct PO9 as (g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & FR9 & fc9 & m9 & -> & FRM9 & Ed9 & MC9 & FRc9 & PR9 & MU9 & WM9).
    cbn [snd] in Ed9. subst d9. cbn [snd] in MC9.
    rewrite (ret_pc_even U10_RET_NOTE) by (unfold U10_RET_NOTE; cbn; lia).
    set (l9 := push_lineO _ _ _ _ _ _) in *.
    assert (LL9 : 1 <= zlength l9 <= 239) by (subst l9; apply push_lineO_len).
    set (d9 := vnote_d_r2 true l9 Dt) in *.
    set (c9 := vnote_vmc_f_r2 true l9 c6 (zlength l9) (vnote_emitted_r2 c6 (zlength l9))) in *.
    (* ---- sc_out's cell and the output bytes at m9 ---- *)
    assert (CO8 : rw_cells psegs m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]) by (apply TR78; [exact CO7| unfold PDSL_STATICS; cbn; clear - CE ALO AL; lia]).
    assert (CO9 : rw_cells psegs m9 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact CO8| exact MU9| exact WM9|]. unfold noteW_G_r2, PDSL_STATICS, P_V_OFF. cbn. clear - CE ALO AL. lia. }
    assert (OUT9 : bytes_at psegs m9 (A2 + 16) (to_bytes (zr_output zr))).
    { eapply bytes_at_transport; [eapply bytes_at_transport; [exact OUT7| exact MU8|]| exact MU9|].
      - rewrite to_bytes_length. cbn. unfold ZIface.zlength, Prelim.zlength in OUTL. clear - OUTL CAPR D1 D4' CE ALO AL. lia.
      - rewrite to_bytes_length. unfold noteW_G_r2, P_V_OFF. cbn. unfold ZIface.zlength, Prelim.zlength in OUTL. clear - OUTL CAPR D1 D4' D5 CE ALO AL. lia. }
    pose proof MC9 as (LA9 & LBL9 & errv9 & V9 & REL9 & WF9 & BAND9 & CH9 & SCR9 & HP9 & LR9 & AEF9 & SO9 & PAY9 & CFG9 & IB19 & IB29 & IB39 & ERR9 & UP9 & UR9 & MEMI9 & ST9 & AUX9).
    (* ==== target_run+0x15d4: dsl_report(V, "def_push", rc, sc_out, produced) ==== *)
    apply implM_prefix'.
    eapply (u10_s6 _ (ac_sp F) (A2 + 16) _ _ m9 FR9 fc9); [exact MEMI9| exact CO9|].
    apply evt_done.
    assert (OB9 : d_out_bytes d9 + 239 < 2^63).
    { pose proof (PA_model.vnote_d_mf true l9 Dt ltac:(clear - LL9; lia)
                    ltac:(change (d_pc Dt) with (d_pc d5); change (d_fe Dt) with (d_fe d5); exact PC5)) as MFv.
      pose proof (mf_out_bytes _ _ _ MFv) as OBv. pose proof (mf_out_bytes _ _ _ MF05) as OBX.
      change (d_out_bytes Dt) with (d_out_bytes d5) in OBv. unfold d9. clear - OBv OBX RM3. lia. }
    eapply implMD_bind.
    { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d9 st9 m9 c9 (s"def_push") (zr_output zr) U10_STR_PUSH
                (A2 + 16) (zr_rc zr) []).
      - exact AOK.
      - exact MC9.
      - apply rw_cells_nil17. clear - AAB AB47 CE ALO AL. lia.
      - cbn. clear. lia.
      - exact A16.
      - unfold P_VNOTE_DEPTH_r2. clear - CE ALO. lia.
      - vm_compute. reflexivity.
      - cbn. clear. lia.
      - exact RCR.
      - exact OUTB.
      - exact OUT9.
      - clear - D1. lia.
      - cbv [ZIface.zlength Prelim.zlength] in OUTL |- *. clear - OUTL CAPR D1 D4' AL AH. lia.
      - exact OB9.
      - exact FRM9. }
    cbv beta. intros [] d10 st10 ms10 PO10.
    destruct PO10 as (f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & f8 & f9 & f10 & f11 & f12 & f13 & f14 & FR10 & fc10 & m10 & -> & FRM10 & Ed10 & MC10 & FRc10 & PR10 & MU10 & WM10).
    cbn [snd] in Ed10. subst d10. cbn [snd] in MC10.
    rewrite (ret_pc_even U10_RET_REPORT) by (unfold U10_RET_REPORT; cbn; lia).
    set (l10 := firstn 239 (report_line _ _ _)) in *.
    assert (LL10 : zlength l10 <= 239) by (subst l10; unfold ZIface.zlength, Prelim.zlength; rewrite firstn_length; clear; lia).
    set (d10 := vnote_d_r2 true l10 d9) in *.
    set (c10 := vnote_vmc_f_r2 true l10 c9 (zlength l10) (vnote_emitted_r2 c9 (zlength l10))) in *.
    (* ---- the stream's slot after hstore and the two notes ---- *)
    assert (HL5 : (N.to_nat slot < length (d_h d5))%nat) by (rewrite (vw_h_len _ WF5); clear - SLT; lia).
    assert (NTHt : nthN slot (d_h Dt) h_empty = e') by (unfold Dt; cbn [d_h sd_h]; apply A_sitesHP.nthN_set_nthN_same; exact HL5).
    assert (NTH10 : nthN slot (d_h d10) h_empty = e') by (unfold d10, d9; rewrite !vnote_d_hU10; exact NTHt).
    assert (HPS10 : h_p (nthN slot (d_h d10) h_empty) = Some (ZO_def (zr_strm zr) ds')) by (rewrite NTH10; reflexivity).
    assert (PWS10 : nthN slot (pws c10) 0 = pv) by (change (pws c10) with (pws c6); rewrite PWS8; exact PWS5).
    pose proof (LibRepCur_def_cnt_r2 F d10 st10 m10 c10 slot (zr_strm zr) ds' AOK MC10 SLT HPS10) as CNT10. rewrite PWS10 in CNT10.
    assert (PC9 : d_pc d9 <= d_fe d9) by (unfold d9; apply vnote_d_pcfeU10; exact PC5).
    assert (OB10 : d_out_bytes d10 + 239 < 2^63).
    { assert (PCt : d_pc Dt <= d_fe Dt) by exact PC5.
      pose proof (PA_model.vnote_d_mf true l9 Dt ltac:(clear - LL9; lia) PCt) as MFw. pose proof (mf_out_bytes _ _ _ MFw) as OBw.
      change (d_out_bytes Dt) with (d_out_bytes d5) in OBw.
      pose proof (PA_model.vnote_d_mf true l10 d9 LL10 PC9) as MFv. pose proof (mf_out_bytes _ _ _ MFv) as OBv.
      pose proof (mf_out_bytes _ _ _ MF05) as OBX.
      unfold d10. fold d9 in OBw. clear - OBv OBw OBX RM3. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. lia. }
    (* ==== target_run+0x15f0: note_counters(V, s) ==== *)
    apply implM_prefix'. eapply (u10_s7 _ (ac_sp F) pv m10 FR10 fc10). apply evt_done.
    eapply implMD_bind.
    { eapply (note_counters_siteA_r2 librep hp LR_FRAME LR_VM TW F d10 st10 m10 c10 (zr_strm zr) pv);
        [ exact AOK | exact MC10 | exact CNT10 | exact PVAL | clear - PVP; lia | clear - PVT CE; lia | exact OB10 | exact FRM10 ]. }
    cbv beta. intros [] d11 st11 ms11 PO11.
    destruct PO11 as (e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11 & e12 & e13 & e14 & FR11 & fc11 & m11 & -> & FRM11 & Ed11 & MC11 & FRc11 & PR11 & MU11 & WM11).
    cbn [snd] in Ed11. subst d11. cbn [snd] in MC11.
    rewrite (ret_pc_even U10_RET_COUNTERS) by (unfold U10_RET_COUNTERS; cbn; lia).
    change (s"  tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ s" tout=" ++ udecZ (zs_total_out (zr_strm zr)) ++ s" adler="
            ++ DslZlib.hex8 (zs_adler (zr_strm zr)) ++ s" dtype=" ++ sdecZ (zs_data_type (zr_strm zr)) ++ nl)
      with (nc_lineO (zr_strm zr)) in *.
    set (l11 := nc_lineO (zr_strm zr)) in *.
    assert (LL11 : zlength l11 <= 239) by (pose proof (nc_lineO_len (zr_strm zr)) as X; subst l11; clear - X; lia).
    set (d11 := vnote_d_r2 true l11 d10) in *.
    set (c11 := vnote_vmc_f_r2 true l11 c10 (zlength l11) (vnote_emitted_r2 c10 (zlength l11))) in *.
    assert (NTH11 : nthN slot (d_h d11) h_empty = e') by (unfold d11; rewrite vnote_d_hU10; exact NTH10).
    assert (PWS11 : nthN slot (pws c11) 0 = pv) by exact PWS10.
    pose proof MC11 as (LA11 & LBL11 & errv11 & V11 & REL11 & WF11 & BAND11 & CH11 & SCR11 & HP11 & LR11 & AEF11 & SO11 & PAY11 & CFG11 & IB111 & IB211 & IB311 & ERR11 & UP11 & UR11 & MEMI11 & ST11 & AUX11).
    destruct (LR_DEF_MSG m11 d11 (pws c11) LA11 LBL11 slot (zr_strm zr) ds' (Z.lor hnv 256) LR11 SLT NTH11) as (ma & ZM11 & MSG11 & _).
    rewrite PWS11 in MSG11.
    assert (OB11 : d_out_bytes d11 + 239 < 2^63).
    { assert (PC10 : d_pc d10 <= d_fe d10) by (unfold d10; apply vnote_d_pcfeU10; exact PC9).
      pose proof (PA_model.vnote_d_mf true l11 d10 LL11 PC10) as MFv. pose proof (mf_out_bytes _ _ _ MFv) as OBv.
      pose proof (PA_model.vnote_d_mf true l10 d9 LL10 PC9) as MFw. pose proof (mf_out_bytes _ _ _ MFw) as OBw.
      assert (PCt : d_pc Dt <= d_fe Dt) by exact PC5.
      pose proof (PA_model.vnote_d_mf true l9 Dt ltac:(clear - LL9; lia) PCt) as MFz. pose proof (mf_out_bytes _ _ _ MFz) as OBz.
      change (d_out_bytes Dt) with (d_out_bytes d5) in OBz.
      pose proof (mf_out_bytes _ _ _ MF05) as OBX.
      fold d10 in OBw. fold d9 in OBz. unfold d11. clear - OBv OBw OBz OBX RM3. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. lia. }
    (* ==== target_run+0x15fc: note_msg(V, s) ==== *)
    apply implM_prefix'. eapply (u10_s8 _ (ac_sp F) pv m11 FR11 fc11). apply evt_done.
    eapply implMD_bind.
    { eapply (note_msg_siteO_r2 librep hp LR_FRAME LR_VM TW F d11 st11 m11 c11 (zr_strm zr) pv ma);
        [ exact AOK | exact MC11 | exact ZM11 | exact MSG11 | exact PVAL | clear - PVP; lia | clear - PVT CE; lia | exact OB11 | exact FRM11 ]. }
    cbv beta. intros [] d12 st12 ms12 PO12.
    destruct PO12 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FR12 & fc12 & m12 & -> & FRM12 & Ed12 & MC12 & FRc12 & PR12' & MU12 & WM12).
    cbn [snd] in Ed12. subst d12. cbn [snd] in MC12.
    rewrite (ret_pc_even U10_RET_MSG) by (unfold U10_RET_MSG; cbn; lia).
    set (l12 := note_msg_siteO_r2.nm_lineP_r2 (zr_strm zr)) in *.
    assert (LL12 : zlength l12 <= 239).
    { subst l12. unfold note_msg_siteO_r2.nm_lineP_r2. destruct (zs_msg (zr_strm zr) =? MSG_NULL).
      - vm_compute. discriminate.
      - unfold ZIface.zlength, Prelim.zlength. rewrite length_firstn. clear. lia. }
    set (d12 := vnote_d_r2 true l12 d11) in *.
    set (c12 := vnote_vmc_f_r2 true l12 c11 (zlength l12) (vnote_emitted_r2 c11 (zlength l12))) in *.
    assert (PCt : d_pc Dt <= d_fe Dt) by exact PC5.
    assert (PC10 : d_pc d10 <= d_fe d10) by (unfold d10; apply vnote_d_pcfeU10; exact PC9).
    assert (PC11 : d_pc d11 <= d_fe d11) by (unfold d11; apply vnote_d_pcfeU10; exact PC10).
    assert (PC12 : d_pc d12 <= d_fe d12) by (unfold d12; apply vnote_d_pcfeU10; exact PC11).
    assert (NTH12 : nthN slot (d_h d12) h_empty = e') by (unfold d12; rewrite vnote_d_hU10; exact NTH11).
    assert (PWS12 : nthN slot (pws c12) 0 = pv) by exact PWS11.
    assert (DI9 : dinv d9) by (apply PA_model.vnote_d_dinv; [clear - LL9; lia| exact OB8| exact DIt]).
    assert (DI10 : dinv d10) by (apply PA_model.vnote_d_dinv; [exact LL10| exact OB9| exact DI9]).
    assert (DI11 : dinv d11) by (apply PA_model.vnote_d_dinv; [exact LL11| exact OB10| exact DI10]).
    assert (DI12 : dinv d12) by (apply PA_model.vnote_d_dinv; [exact LL12| exact OB11| exact DI11]).
    assert (MF012 : mf 10 d d12).
    { pose proof (mf_sd_hU10 6 d d5 (set_nthN slot (d_h d5) e') MF05) as MF0t. fold Dt in MF0t.
      pose proof (PA_model.vnote_d_mf true l9 Dt ltac:(clear - LL9; lia) PCt) as M9.
      pose proof (PA_model.vnote_d_mf true l10 d9 LL10 PC9) as M10.
      pose proof (PA_model.vnote_d_mf true l11 d10 LL11 PC10) as M11.
      pose proof (PA_model.vnote_d_mf true l12 d11 LL12 PC11) as M12.
      replace 10 with (6 + 1 + 1 + 1 + 1) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF0t| exact M9| lia| lia]| exact M10| lia| lia]| exact M11| lia| lia]| exact M12| lia| lia]. }
    (* ---- sc_out's cell and the output bytes at m12 (the notes write below SPF, in V and in stdout) ---- *)
    assert (TRN : forall (mA mB : mem) A cs, rw_cells psegs mA A cs -> munch (noteW_G_r2 F (ac_sp F)) mA mB -> wmono psegs mA mB ->
                    A = PDSL_STATICS + 16 -> cs = [C8 (Z_to_bv 64 (A2 + 16))] -> rw_cells psegs mB A cs).
    { intros mA mB A cs H MU WM -> ->. eapply rw_cells_transport; [exact H| exact MU| exact WM|].
      unfold noteW_G_r2, PDSL_STATICS, P_V_OFF. cbn. clear - CE ALO AL. lia. }
    assert (CO12 : rw_cells psegs m12 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply TRN; [eapply TRN; [eapply TRN; [exact CO9| exact MU10| exact WM10| reflexivity| reflexivity]| exact MU11| exact WM11| reflexivity| reflexivity]
                  | exact MU12| exact WM12| reflexivity| reflexivity]. }
    assert (BTN : forall (mA mB : mem), bytes_at psegs mA (A2 + 16) (to_bytes (zr_output zr)) -> munch (noteW_G_r2 F (ac_sp F)) mA mB ->
                    bytes_at psegs mB (A2 + 16) (to_bytes (zr_output zr))).
    { intros mA mB H MU. eapply bytes_at_transport; [exact H| exact MU|].
      rewrite to_bytes_length. unfold noteW_G_r2, P_V_OFF. cbn. unfold ZIface.zlength, Prelim.zlength in OUTL. clear - OUTL CAPR D1 D4' D5 CE ALO AL. lia. }
    assert (OUT12 : bytes_at psegs m12 (A2 + 16) (to_bytes (zr_output zr))) by (apply (BTN m11); [apply (BTN m10); [apply (BTN m9); [exact OUT9| exact MU10]| exact MU11]| exact MU12]).
    pose proof MC12 as (LA12 & LBL12 & errv12 & V12 & REL12 & WF12 & BAND12 & CH12 & SCR12 & HP12 & LR12 & AEF12 & SO12 & PAY12 & CFG12 & IB112 & IB212 & IB312 & ERR12 & UP12 & UR12 & MEMI12 & ST12 & AUX12).
    pose proof SCR12 as (_ & _ & _ & _ & LA012 & r1 & r2 & r3 & r4 & E1 & E2 & E3 & E4 & u1 & u2 & u3 & ELA12 & SCC12 & _ & _ & _).
    assert (IR2 : In (r2, E2, 16400) (ac_lb F ++ LA12 ++ LBL12)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA12; apply in_or_app; right; cbn [In]; do 2 right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP12 IR2) as (G21 & G22 & G23 & G24 & G25).
    cbn [blk_addr blk_size fst snd] in G21, G22, G23, G24, G25.
    assert (EE2 : E2 = A2).
    { pose proof (proj1 (rw_cells_app psegs m12 _ [C8 (Z_to_bv 64 (E1 + 16))] [C8 (Z_to_bv 64 (E2 + 16)); C8 (Z_to_bv 64 (E3 + 16)); C8 (Z_to_bv 64 (E4 + 16))]) SCC12) as [_ Y].
      pose proof (proj1 (rw_cells_app psegs m12 _ [C8 (Z_to_bv 64 (E2 + 16))] [C8 (Z_to_bv 64 (E3 + 16)); C8 (Z_to_bv 64 (E4 + 16))]) Y) as [Z' _].
      replace (PDSL_STATICS + 8 + Z.of_nat (cells_size [C8 (Z_to_bv 64 (E1 + 16))])) with (PDSL_STATICS + 16) in Z' by (cbn; lia).
      pose proof (rw_cells_C8_lit_eq _ _ _ _ Z' CO12 ltac:(clear - G21 G24 AH AL; lia) ltac:(clear - D1 D4' AH AL; lia)) as EZ.
      clear - EZ. lia. }
    rewrite EE2 in IR2.
    (* ==== target_run+0x1608: keep(V, K_ZBUF, sc_out, produced), then (keep_cur) the cursor clear ==== *)
    apply implM_prefix'. eapply (u10_s9 _ (ac_sp F) (A2 + 16) _ m12 FR12 fc12); [exact MEMI12| exact CO12|]. apply evt_done.
    assert (RAK : bv_unsigned (Z_to_bv 64 U10_RET_KEEP) mod 2 = 0) by (unfold U10_RET_KEEP; rewrite unsigned_lit by (cbn; lia); vm_compute; reflexivity).
    assert (OBS : zlength (zr_output zr) < 2^63) by (clear - OUTL CAPR; lia).
    assert (PB1 : blk_addr (r2, A2, 16400) + 16 <= A2 + 16) by (cbn; clear; lia).
    assert (PB2 : A2 + 16 + zlength (zr_output zr) <= blk_addr (r2, A2, 16400) + blk_size (r2, A2, 16400)) by (cbn; clear - OUTL CAPR; lia).
    eapply implMD_bind.
    { exact (keep_cur_defO_stmt_r2 F d12 st12 m12 c12 LA12 LBL12 errv12 K_ZBUF (zr_output zr) (A2 + 16) (r2, A2, 16400) slot (zr_strm zr) ds'
               (Z.lor hnv 256) pv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR12 fc12
               AOK V12 REL12 WF12 BAND12 CH12 SCR12 HP12 LR12 AEF12 SO12 PAY12 CFG12 IB112 IB212 IB312 ERR12 UP12 UR12 MEMI12 AUX12 ST12
               DI12 PC12 (or_intror eq_refl) OUTB OBS OUT12 IR2 PB1 PB2 RAK FRM12 SLT NTH12 PWS12). }
    cbv beta. intros [] d13 st13 ms13 PO13.
    destruct PO13 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FR13 & fc13 & m13 & c13 & -> & FRM13 & MC13 & PR1213 & DI13 & MF1213
                      & _ & (ni' & ai' & no' & ao' & CUR13) & CLR13).
    cbn [snd] in MC13, DI13, MF1213, CLR13.
    rewrite (ret_pc_even U10_RET_KEEP) by (unfold U10_RET_KEEP; cbn; lia).
    (* ---- the memory steps from m5 on, all with the V window ---- *)
    assert (PRV56 : presP F (winVP F) m5 m6) by exact (presP_curU10 F st2 LA5 LBL5 m5 m6 (sp5, SA5, St5) pv HP5 AOK INS5 SA5a SA5b PVI MU6 WM6).
    assert (PRV67 : presP F (winVP F) m6 m7) by (eapply (presP_weakenO F (fun _ => False)); [intros a []| exact PR67]).
    assert (PRV78 : presP F (winVP F) m7 m8).
    { eapply (presP_arm F st2 LA6 LBL6 m7 m8 _ []); [exact HP7| exact AOK| exact MU8| exact WM8| | intros iv []].
      apply wpres_cons_V; [unfold P_V_OFF; clear; lia| unfold P_V_OFF; clear; lia| apply wpres_nil]. }
    assert (PRV5_12 : presP F (winVP F) m5 m12).
    { eapply presP_trans; [eapply presP_trans; [eapply presP_trans; [eapply presP_trans; [eapply presP_trans; [eapply presP_trans;
        [exact PRV56| exact PRV67]| exact PRV78]| exact PR9]| exact PR10]| exact PR11]| exact PR12']. }
    assert (PRV5_13 : presP F (winVP F) m5 m13) by (eapply presP_trans; [exact PRV5_12| exact PR1213]).
    assert (W13 : rw_cells psegs m13 (ac_sp F + 144) [C8 (Z_to_bv 64 (Z.of_N 10))]).
    { eapply rw_cells_presP_keepO; [exact W5| exact PRV5_13| clear; lia| cbn; clear - AAB AB47; lia| intros a Ha Y; unfold winVP, P_V_OFF in Y; cbn in Ha; clear - Ha Y; lia]. }
    pose proof MC13 as (LA13 & LBL13 & errv13 & V13 & REL13 & WF13 & BAND13 & CH13 & SCR13 & HP13 & LR13 & AEF13 & SO13 & PAY13 & CFG13 & IB113 & IB213 & IB313 & ERR13 & UP13 & UR13 & MEMI13 & ST13 & AUX13).
    unfold zs_curwR in CUR13. rewrite ?Z.add_0_r in CUR13. destruct CUR13 as (NI13 & AI13 & NO13 & AO13).
    assert (PV40S : pv + 40 <= ac_sp F) by (clear - PVT CE ALO; lia).
    (* ==== target_run+0x161c: the four cursors cleared ; s10 := the result ; the loop registers ; P_ACCT ==== *)
    apply implM_prefix'.
    eapply (u10_s10 _ (ac_sp F) (zr_rc zr) pv (Z_to_bv 64 (Z.of_N 10)) _ _ _ _ m13 FR13 fc13
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 PVP) PV40S RCR MEMI13 (bandB_basis F m13 BAND13) W13
              NI13 AI13 NO13 AO13).
    intros m14 y10 MU14 WM14 MI14 Z0 Z8 Z24 Z32.
    destruct (CLR13 m14) as (MC14 & PR1214).
    { eapply munch_weaken; [| exact MU14]. unfold sub_fp. cbn [outside]. intros q Hq. clear - Hq. lia. }
    { exact WM14. }
    { exact MI14. }
    { unfold zs_curwR. rewrite ?Z.add_0_r. split; [exact Z0| split; [exact Z8| split; [exact Z24| exact Z32]]]. }
    apply evt_done.
    (* ---- the model: ret ; the accounting ---- *)
    apply implMD_ret. apply evt_done. cbn [fst snd].
    change (if ((zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END))%bool then DSL_OK else DSL_LIBERR) with (push_resO (zr_rc zr)).
    assert (PSCR5 : pscratch F m5).
    { unfold pscratch, P_S_OFF, P_LOCALS_OFF. split; [exists scr; exact S0_5|]. split; [exists sc2; exact SC2_5|].
      split; [eexists; exact (rw_cells_C8_CB10 _ _ _ W5)|]. split; [| exists loc; exact SB2_5].
      eapply rw_band10; [eapply rw_cat10; [exact HN5| exact SH2_5| cbn; clear; lia]| reflexivity]. }
    assert (PRV5_14 : presP F (winVP F) m5 m14) by (eapply presP_trans; [exact PRV5_12| exact PR1214]).
    assert (PSCR14 : pscratch F m14) by exact (pscratch_keepVU10 F m5 m14 AOK PSCR5 PRV5_14).
    assert (PR04 : presP F (winArmP F) m m4) by (eapply presP_trans; [exact PR03| eapply presP_weakenO; [exact (winVP_arm10 F)| exact PR34]]).
    assert (PRA14 : presP F (winArmP F) m m14).
    { eapply presP_trans; [eapply presP_trans; [exact PR04| exact PR45]| eapply presP_weakenO; [exact (winVP_arm10 F)| exact PRV5_14]]. }
    assert (MF013 : mf 10 d d13) by (replace 10 with (10 + 0) by reflexivity; eapply mf_trans; [exact MF012| exact MF1213| lia| lia]).
    assert (AF13 : arm_frame d d13) by (eapply mf_arm_frame; [exact MF013| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    assert (RSR : 0 <= push_resO (zr_rc zr) <= 2) by (unfold push_resO; destruct (_ || _)%bool; clear; lia).
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 10%N d d13 m m14 st13 c13 (push_resO (zr_rc zr)) AOK NOK NLE NSK RSR MC14 PSCR14 PRA14 DI13 AF13)
      as (WFC14 & V14 & MEMI14' & SP0' & SPB' & PRIME14 & TK).
    unfold P_ACCT. change (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2944))) with (Z_to_bv 64 P_TAIL_GENERIC).
    eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c13 FR13 fc13 WFC14 m14 (Z.of_N 10) (push_resO (zr_rc zr)));
      [clear; lia| exact RSR| exact V14| exact PRIME14| exact MEMI14'|].
    eapply TK. exact FRM13.
    Unshelve. all: exact (Z_to_bv 64 0).   (* an unconstrained register witness *)
  Qed.

  Theorem u10_core : @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 10%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (sc2 & SBc2) & (sc3 & SBc3) & (hl & SB1) & (loc & SB2)). unfold P_S_OFF, P_LOCALS_OFF in SB1, SB2.
    (* ---- the model ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 10%N d) with (zstepD 10%N d).
    rewrite Z10. unfold ZArmsGen.op_def_push_r2.
    unfold arm_regsP. rewrite <- U10_ENTRY_arm. unfold wz in *.
    (* ---- the line band at SPF + 264 as [C8 hn | CB 232] ---- *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 264) [] 240 hl [] [8; 232]%nat SB1 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h1 := a) in SBs; set (h2 := b) in SBs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 h1 [CB 232 h2] SBs) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
    set (w264 := zjunk _) in SBw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [HN0 SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in SH2 by lia.
    clear SBw.
    (* ==== target_run+0x144c: hn := 0 ; want_def(V, &hn) ==== *)
    apply implM_prefix'. eapply (u10_s0 _ (ac_sp F) (Z_to_bv 64 w264) m FR fc); [lia| lia| clear -A16; Z.div_mod_to_equations; lia| exact MEMI| exact HN0|].
    intros m1 MU1 WM1 MI1 HN1. apply evt_done.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1) by band3 BAND MU1 WM1.
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (MC1 : MINVC F d st m1 c).
    { eapply (minvc_stepA F d d st m m1 _ c c); try first [exact AOK| exact MI| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| exact REL| exact WF| reflexivity].
      unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia. }
    assert (PR01 : presP F (winArmP F) m m1).
    { eapply (presP_armA10 F st LA LBL m m1 _ []); [exact HP| exact AOK| exact MU1| exact WM1| | intros iv []].
      constructor; [cbn; right; right; right; right; left; lia| constructor]. }
    (* the scratch bands' pieces at m1 *)
    assert (S0_1 : rw_cells psegs m1 (ac_sp F) [CB 48 scr]) by tr10 SB0 MU1 WM1.
    assert (SC2_1 : rw_cells psegs m1 (ac_sp F + 64) [CB 32 sc2]) by tr10 SBc2 MU1 WM1.
    assert (SC3_1 : rw_cells psegs m1 (ac_sp F + 144) [CB 8 sc3]) by tr10 SBc3 MU1 WM1.
    assert (SH2_1 : rw_cells psegs m1 (ac_sp F + 272) [CB 232 h2]) by tr10 SH2 MU1 WM1.
    assert (SB2_1 : rw_cells psegs m1 (ac_sp F + 1152) [CB 56 loc]) by tr10 SB2 MU1 WM1.
    (* ==== want_def(V, &hn = SPF + 264) ==== *)
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LRX1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    eapply implMD_bind.
    { pose proof want_def_site_stmtO_r2 as WDs. unfold want_def_site_stmtO_r2_stmt, want_def_mP_r2, P_WANT_DEF_r2, P_V_OFF in WDs.
      unfold U10_WANT_DEF.
      eapply (WDs F d st m1 c LA1 LBL1 errv1 (ac_sp F + 264));
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LRX1| exact AEF1| exact SO1| exact PAY1| exact CFG1
              | exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'| exact DI| exact RM1
              | (unfold ZD_TICKS_P_r2; lia)| lia| (right; split; [unfold P_WDHN_OFF_r2; reflexivity| eexists; exact HN1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even U10_RET_WD) by (unfold U10_RET_WD; cbn; lia).
    unfold wz in *.
    assert (PR12 : presP F (winArmP F) m1 m2) by (eapply presP_weakenO; [exact (hn264_arm10 F)| exact PR2]).
    assert (PR02 : presP F (winArmP F) m m2) by (eapply presP_trans; [exact PR01| exact PR12]).
    assert (S0_2 : rw_cells psegs m2 (ac_sp F) [CB 48 scr]) by kp10 S0_1 PR2.
    assert (SC2_2 : rw_cells psegs m2 (ac_sp F + 64) [CB 32 sc2]) by kp10 SC2_1 PR2.
    assert (SC3_2 : rw_cells psegs m2 (ac_sp F + 144) [CB 8 sc3]) by kp10 SC3_1 PR2.
    assert (SH2_2 : rw_cells psegs m2 (ac_sp F + 272) [CB 232 h2]) by kp10 SH2_1 PR2.
    assert (SB2_2 : rw_cells psegs m2 (ac_sp F + 1152) [CB 56 loc]) by kp10 SB2_1 PR2.
    destruct (HNC ltac:(lia)) as (hw & HN2 & HWE). clear HNC.
    (* ---- the model: t <- zget ---- *)
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    (* the statics' sc_in / sc_out cells (the scratch layer) *)
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn [In]; do 3 right; left; reflexivity).
    assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn [In]; do 2 right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN1) as (C1 & C2 & C3 & C4' & C5).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN2) as (D1 & D2 & D3 & D4' & D5).
    cbn in C1, C2, C3, C4', C5, D1, D2, D3, D4', D5.
    assert (CIO : rw_cells psegs m2 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))] /\ rw_cells psegs m2 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { pose proof (proj1 (rw_cells_app psegs m2 _ [C8 (Z_to_bv 64 (A1 + 16))] [C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]) SCC) as [X Y].
      pose proof (proj1 (rw_cells_app psegs m2 _ [C8 (Z_to_bv 64 (A2 + 16))] [C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]) Y) as [Z' _].
      replace (PDSL_STATICS + 8 + Z.of_nat (cells_size [C8 (Z_to_bv 64 (A1 + 16))])) with (PDSL_STATICS + 16) in Z' by (cbn; lia).
      split; [exact X| exact Z']. }
    destruct CIO as [CI2 CO2].
    (* the op-index spill word SPF + 144 as a word *)
    pose proof (rw_cells_cb_words m2 (ac_sp F + 144) [] 1 sc3 [] ltac:(cbn [app]; exact SC3_2)) as SC3w.
    cbn [zcells zjunks app map firstn skipn] in SC3w. set (w144 := zjunk _) in SC3w.
    destruct w as [[[[slot hnv] z] ds]|].
    2:{ (* ===== want_def gave NULL: DSL_SKIP, the skip exit with s10 = 2 ===== *)
        assert (PV0 : pv = 0) by exact WRES.
        cbv beta iota.
        apply implM_prefix'.
        eapply (u10_s1 _ (ac_sp F) pv (A1 + 16) (A2 + 16) (Z_to_bv 64 w144) m2 FR2 fc2);
          [lia| lia| clear -A16; Z.div_mod_to_equations; lia| exact PVR| lia| lia| exact MEMI2| exact CI2| exact CO2| exact SC3w| |
           intros PNZ; exfalso; exact (PNZ PV0)].
        intros _. apply evt_done.
        apply implMD_ret. apply evt_done. cbn [fst snd].
        assert (PSCR2 : pscratch F m2).
        { unfold pscratch, P_S_OFF, P_LOCALS_OFF. split; [exists scr; exact S0_2|]. split; [exists sc2; exact SC2_2|].
          split; [exists sc3; exact SC3_2|]. split; [| exists loc; exact SB2_2].
          eapply rw_band10; [eapply rw_cat10; [exact HN2| exact SH2_2| cbn; lia]| reflexivity]. }
        assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 10%N d d2 m m2 st2 c2 DSL_SKIP AOK NOK NLE NSK ltac:(unfold DSL_SKIP; lia) MC2 PSCR2 PR02 DI2 AF2)
          as (WFC2 & V2' & MEMI2' & SP0 & SPB & PRIME2 & TK).
        unfold P_ACCT. change (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2944))) with (Z_to_bv 64 P_TAIL_GENERIC).
        eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c2 FR2 fc2 WFC2 m2 (Z.of_N 10) DSL_SKIP);
          [lia| unfold DSL_SKIP; lia| exact V2'| exact PRIME2| exact MEMI2'|].
        eapply TK. exact FRM2. }
    (* ===== want_def gave the stream at pv ===== *)
    destruct WRES as (PVP & SLT & HNR & NTH2 & PWS2).
    subst hw.
    rewrite T1, T2. cbn [negb andb].
    (* ==== target_run+0x145c: s10 := 2 ; the NULL tests ; s4 := s ; sd s5,144(sp) ; at stage_bytes's entry ==== *)
    apply implM_prefix'.
    eapply (u10_s1 _ (ac_sp F) pv (A1 + 16) (A2 + 16) (Z_to_bv 64 w144) m2 FR2 fc2);
      [lia| lia| clear -A16; Z.div_mod_to_equations; lia| exact PVR| lia| lia| exact MEMI2| exact CI2| exact CO2| exact SC3w|
       intros PZ; exfalso; lia| ].
    intros _ m3 MU3 WM3 MI3 W3. apply evt_done.
    assert (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; lia]).
    assert (BAND3 : PCONSTS_any F m3) by band3 BAND2 MU3 WM3.
    assert (V3 : VAT psegs m3 (ac_sp F + P_V_OFF) c2).
    { unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU3| exact WM3| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (MC3 : MINVC F d2 st2 m3 c2).
    { eapply (minvc_stepA F d2 d2 st2 m2 m3 _ c2 c2); try first [exact AOK| exact MC2| exact BAND3| exact MU3| exact WM3| exact MI3| exact ST3| exact V3| exact REL2| exact WF2| reflexivity].
      unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia. }
    assert (PR23 : presP F (winArmP F) m2 m3).
    { eapply (presP_armA10 F st2 LA2 LBL2 m2 m3 _ []); [exact HP2| exact AOK| exact MU3| exact WM3| | intros iv []].
      constructor; [cbn; right; right; right; left; lia| constructor]. }
    assert (PR03 : presP F (winArmP F) m m3) by (eapply presP_trans; [exact PR02| exact PR23]).
    assert (S0_3 : rw_cells psegs m3 (ac_sp F) [CB 48 scr]) by tr10 S0_2 MU3 WM3.
    assert (SC2_3 : rw_cells psegs m3 (ac_sp F + 64) [CB 32 sc2]) by tr10 SC2_2 MU3 WM3.
    assert (SH2_3 : rw_cells psegs m3 (ac_sp F + 272) [CB 232 h2]) by tr10 SH2_2 MU3 WM3.
    assert (HN3 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by tr10 HN2 MU3 WM3.
    assert (SB2_3 : rw_cells psegs m3 (ac_sp F + 1152) [CB 56 loc]) by tr10 SB2_2 MU3 WM3.
    assert (CI3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact CI2| exact MU3| exact WM3|]. unfold PDSL_STATICS. cbn. clear - CE ALO AL AH. lia. }
    assert (CO3 : rw_cells psegs m3 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact CO2| exact MU3| exact WM3|]. unfold PDSL_STATICS. cbn. clear - CE ALO AL AH. lia. }
    (* ==== inb <- stage SC_IN K_RAW (du/stage_siteP_stmt_r2, sp = SPF, buffer 0 = sc_in) ==== *)
    eapply implMD_bind.
    { unfold U10_STAGE.
      eapply (stage_siteP_stmt_r2 F d2 st2 m3 c2 (ac_sp F) (A1 + 16) 0%nat K_RAW FR2 fc2);
        [ exact AOK | exact MC3 | exact DI2 | lia
        | replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with (PDSL_STATICS + 8) by lia; exact CI3
        | lia | left; reflexivity | unfold STAGE_DEPTHP; lia | lia | clear -A16; Z.div_mod_to_equations; lia ]. }
    cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_post in PO3. cbv beta iota in PO3.
    destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m4 & c3 & -> & -> & MC4 & EH3 & EA3 & K23 & MF23 & DI3
                     & ILEN & IBY & INB4 & MU4 & WM4 & PR34).
    rewrite (ret_pc_even U10_RET_STAGE) by (unfold U10_RET_STAGE; cbn; lia).
    change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU4.
    unfold STAGE_DEPTHP in MU4.
    assert (PWS3 : pws c3 = pws c2) by (unfold pws; rewrite EH3; reflexivity).
    pose proof K23 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
    pose proof (PA_model.mf_pcfe _ _ _ MF23) as PC3.
    assert (NINR : 0 <= zlength inb <= 8192) by (pose proof (zlength_nonneg' inb); unfold ZIface.zlength, Prelim.zlength in *; lia).
    assert (S0_4 : rw_cells psegs m4 (ac_sp F) [CB 48 scr]) by kp10 S0_3 PR34.
    assert (SC2_4 : rw_cells psegs m4 (ac_sp F + 64) [CB 32 sc2]) by kp10 SC2_3 PR34.
    assert (SH2_4 : rw_cells psegs m4 (ac_sp F + 272) [CB 232 h2]) by kp10 SH2_3 PR34.
    assert (HN4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by kp10 HN3 PR34.
    assert (SB2_4 : rw_cells psegs m4 (ac_sp F + 1152) [CB 56 loc]) by kp10 SB2_3 PR34.
    assert (W4 : rw_cells psegs m4 (ac_sp F + 144) [C8 (Z_to_bv 64 (Z.of_N 10))]) by kp10 W3 PR34.
    assert (CI4 : rw_cells psegs m4 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact CI3| exact MU4| exact WM4|]. unfold PDSL_STATICS, P_V_OFF. cbn. clear - C1 C2 C3 C4' C5 CE ALO AL AH. lia. }
    assert (CO4 : rw_cells psegs m4 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact CO3| exact MU4| exact WM4|]. unfold PDSL_STATICS, P_V_OFF. cbn. clear - C1 C2 C3 C4' C5 CE ALO AL AH. lia. }
    (* ---- the model: oc <- dsl_bounded Lz SC_OUT ; fl <- dsl_choice 7, against the three dsl_u8 reads (dp3_simU) ---- *)
    pose proof MC4 as (LA4 & LBL4 & errv4 & V4 & REL4 & WF4 & BAND4 & CH4 & SCR4 & HP4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4 & UP4 & UR4 & MEMI4 & ST4 & AUX4).
    pose proof (u8_pre_ofA hp F d3 st2 m4 c3 LA4 LBL4 AOK V4 REL4 WF4 CH4 HP4 IB14 IB24 IB34) as (WFC4 & PRE4 & PPOS4 & PTOP4).
    pose proof REL4 as (G1 & G2 & G3 & G4 & G5 & Grest).
    pose proof (dp3_simU hp (ac_pay F) (ac_cfg F) d3 c3 REL4 WF4) as US.
    pose proof (bch_prstepO SC_OUT d3) as PS5.
    eapply (implMD_run_bind _ (A26D.boundedD SC_OUT)); [intros st0; apply A26D.dsl_bounded_run|]. cbv beta zeta.
    eapply (implMD_run_bind _ (A26D.choiceD 7)); [intros st0; apply A26D.dsl_choice_run|]. cbv beta zeta.
    set (ocN := fst (A26D.boundedD SC_OUT d3)) in *. set (d4 := snd (A26D.boundedD SC_OUT d3)) in *.
    unfold A26D.choiceD. destruct (A26D.u8D d4) as [bch d5] eqn:EU5. cbn [fst snd N.eqb].
    cbn [fst snd] in US, PS5.
    destruct US as (OCV & BV & REL5 & WF5 & KD35). subst bch.
    pose proof KD35 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
    pose proof (PA_model.prstep_mf _ _ PS5 PC3) as MF35.
    pose proof (PA_model.mf_pcfe _ _ _ MF35) as PC5.
    pose proof (PA_model.prstep_dinv _ _ PS5 PC3 DI3) as DI5.
    assert (MF05 : mf 6 d d5).
    { replace 6 with (6 + 0 + 0) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF23| lia| lia]| exact MF35| lia| lia]. }
    set (P3 := to_bytes (d_prog d3)) in *.
    set (b0 := U_u8.u8_val c3 P3) in *. set (b1 := U_u8.u8_val (v8 c3) P3) in *. set (b2 := U_u8.u8_val (v8 (v8 c3)) P3) in *.
    assert (B0R : 0 <= b0 < 256) by (subst b0; apply U_u8.u8_val_range).
    assert (B1R : 0 <= b1 < 256) by (subst b1; apply U_u8.u8_val_range).
    assert (B2R : 0 <= b2 < 256) by (subst b2; apply U_u8.u8_val_range).
    (* ---- the model past the reads: hd_get (silent) ; the flush ; deflate (pure) ---- *)
    apply implMD_hd_get10O. cbv beta.
    rewrite (def_flushes_mod7O b2 B2R).
    rewrite OCV.
    remember ((b0 + 256 * b1) mod 16385) as cap eqn:ECAP.
    assert (CAPR : 0 <= cap <= 16384) by (rewrite ECAP; pose proof (Z.mod_pos_bound (b0 + 256 * b1) 16385 ltac:(lia)); lia).
    lazymatch goal with |- context [DeflateGz.deflate_gm ?g ?s ?cl ?f] => destruct (DeflateGz.deflate_gm g s cl f) as [ds' zr] eqn:ECALL end.
    cbv beta iota zeta.
    (* ==== target_run+0x1498: s0 := n_in ; three dsl_u8 calls ==== *)
    apply implM_prefix'.
    eapply (u10_s2 _ (ac_sp F) (zlength inb) c3 P3 m4 FR2 fc2);
      [ exact V4 | rewrite G1; unfold u8ro; exact PAY4 | exact MEMI4 | exact PRE4 | ].
    intros m5 y11 y12 y13 V5 PB5 MU5 WM5 MI5.
    set (c5 := v8 (v8 (v8 c3))) in *.
    assert (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST4| exact MU5| exact WM5| cbn; unfold P_V_OFF; lia]).
    assert (BAND5 : PCONSTS_any F m5) by band3 BAND4 MU5 WM5.
    assert (MC5 : MINVC F d5 st2 m5 c5).
    { assert (WB5 : PA_fr_lib.wbelow [(ac_sp F + 504 + 16, ac_sp F + 504 + 24)] (ac_lo F) (ac_sp F + 1208))
        by (clear - CE ALO; unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia).
      exact (minvc_stepA F d3 d5 st2 m4 m5 _ c3 c5 AOK MC4 BAND5 MU5 WM5 WB5 MI5 ST5 V5 REL5 WF5 eq_refl eq_refl
               E5A E5H E5T E5B E5P E5C E5S E5N). }
    assert (PR45 : presP F (winArmP F) m4 m5).
    { eapply (presP_armA10 F st2 LA4 LBL4 m4 m5 _ []); [exact HP4| exact AOK| exact MU5| exact WM5| | intros iv []].
      constructor; [cbn; unfold P_V_OFF; right; right; right; right; left; lia| constructor]. }
    assert (S0_5 : rw_cells psegs m5 (ac_sp F) [CB 48 scr]) by (tr10 S0_4 MU5 WM5).
    assert (SC2_5 : rw_cells psegs m5 (ac_sp F + 64) [CB 32 sc2]) by (tr10 SC2_4 MU5 WM5).
    assert (SH2_5 : rw_cells psegs m5 (ac_sp F + 272) [CB 232 h2]) by (tr10 SH2_4 MU5 WM5).
    assert (HN5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (tr10 HN4 MU5 WM5).
    assert (SB2_5 : rw_cells psegs m5 (ac_sp F + 1152) [CB 56 loc]) by (tr10 SB2_4 MU5 WM5).
    assert (W5 : rw_cells psegs m5 (ac_sp F + 144) [C8 (Z_to_bv 64 (Z.of_N 10))]) by (tr10 W4 MU5 WM5).
    assert (CI5 : rw_cells psegs m5 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact CI4| exact MU5| exact WM5|]. unfold PDSL_STATICS, P_V_OFF. cbn. clear - CE ALO AL AH. lia. }
    assert (CO5 : rw_cells psegs m5 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact CO4| exact MU5| exact WM5|]. unfold PDSL_STATICS, P_V_OFF. cbn. clear - CE ALO AL AH. lia. }
    (* ---- the stream's slot at d5 / c5 ---- *)
    assert (NTH5 : nthN slot (d_h d5) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}) by (rewrite E5H, J3H; exact NTH2).
    assert (HPS5 : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_def z ds)) by (rewrite NTH5; reflexivity).
    assert (PWS5 : nthN slot (pws c5) 0 = pv) by (change (pws c5) with (pws c3); rewrite PWS3; exact PWS2).
    destruct (LibRepCur_def_cells_r2 F d5 st2 m5 c5 slot z ds AOK MC5 SLT HPS5) as (PVP' & PVT & (ni & ai & no & ao & CUR5)).
    pose proof (LibRepCur_def_align_r2 F d5 st2 m5 c5 slot z ds AOK MC5 SLT HPS5) as PVAL.
    rewrite PWS5 in PVP', PVT, CUR5, PVAL.
    pose proof MC5 as (LA5 & LBL5 & errv5 & V5' & REL5' & WF5' & BAND5' & CH5 & SCR5 & HP5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5 & UP5 & UR5 & MEMI5 & ST5' & AUX5).
    destruct (LR_ZSTRM m5 d5 (pws c5) LA5 LBL5 slot (ZO_def z ds) LR5 SLT HPS5 eq_refl) as (sp5 & SA5 & St5 & INS5 & SA5a & SA5b).
    rewrite PWS5 in SA5a, SA5b.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 ltac:(apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INS5)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    cbn [blk_addr blk_size fst snd] in Q1, Q2, Q3, Q4, Q5.
    assert (PVI : pv + 112 <= 65536 \/ 458752 <= pv) by (clear - Q5 SA5a SA5b; lia).
    (* ==== target_run+0x14bc: the alignment test ; u16 ; cap ; fl ; s8 := statics ; the four cursors ; deflate's entry ==== *)
    unfold zs_curwR in CUR5. rewrite ?Z.add_0_r in CUR5. destruct CUR5 as (NI5 & AI5 & NO5 & AO5).
    assert (PV40 : pv + 40 <= 2^64) by (clear - PVT AH; lia).
    assert (PVS : pv + 40 <= PDSL_STATICS \/ PDSL_STATICS + 88 <= pv) by (unfold PDSL_STATICS; clear - PVI; lia).
    assert (SIN5 : 0 <= A1 + 16 < 2^64) by (clear - C1 C4' AH AL; lia).
    assert (SOUT5 : 0 <= A2 + 16 < 2^64) by (clear - D1 D4' AH AL; lia).
    assert (NIN5 : 0 <= zlength inb < 2^64) by (clear - NINR; lia).
    eapply (u10_s3 _ (ac_sp F) pv (zlength inb) b0 b1 b2 (A1 + 16) (A2 + 16) ni ai no ao m5 FR2 fc2
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 PVP) PV40 PVAL B0R B1R B2R MI5 PVS SIN5 SOUT5 NIN5
              (bandA_statics F m5 BAND5) CI5 CO5 NI5 AI5 NO5 AO5).
    intros m6 y12' y13' y14' MU6 WM6 MI6 NI6 AI6 NO6 AO6.
    rewrite <- ECAP in AO6 |- *.
    (* ---- the relation across the cursor stores (LibRepCur_def_frame_r2) ---- *)
    assert (MC6 : MINVC F d5 st2 m6 c5).
    { eapply (LibRepCur_def_frame_r2 F d5 st2 m5 m6 c5 slot z ds _ _ _ _ AOK MC5 SLT HPS5); [| exact WM6| exact MI6|].
      - rewrite PWS5. unfold cur_ivlsR. eapply munch_weaken; [| exact MU6]. unfold sub_fp. cbn [outside]. intros x Hx. lia.
      - rewrite PWS5. unfold zs_curwR. rewrite ?Z.add_0_r. split; [exact NI6| split; [exact AI6| split; [exact NO6| exact AO6]]]. }
    (* ---- the scratch layer at m5: sc_in / sc_out are LA5's tail blocks, apart from the stream's block ---- *)
    pose proof SCR5 as (T15 & T25 & T35 & T45 & LA05 & q1' & q2' & q3' & q4' & B1 & B2 & B3 & B4 & k1 & k2 & k3 & ELA5 & SCC5 & K15 & K25 & K35).
    assert (IQ1 : In (q1', B1, 8208) (ac_lb F ++ LA5 ++ LBL5)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA5; apply in_or_app; right; cbn [In]; do 3 right; left; reflexivity).
    assert (IQ2 : In (q2', B2, 16400) (ac_lb F ++ LA5 ++ LBL5)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA5; apply in_or_app; right; cbn [In]; do 2 right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 IQ1) as (R11 & R12 & R13 & R14 & R15).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 IQ2) as (R21 & R22 & R23 & R24 & R25).
    cbn [blk_addr blk_size fst snd] in R11, R12, R13, R14, R15, R21, R22, R23, R24, R25.
    assert (EB12 : B1 = A1 /\ B2 = A2).
    { pose proof (proj1 (rw_cells_app psegs m5 _ [C8 (Z_to_bv 64 (B1 + 16))] [C8 (Z_to_bv 64 (B2 + 16)); C8 (Z_to_bv 64 (B3 + 16)); C8 (Z_to_bv 64 (B4 + 16))]) SCC5) as [X Y].
      pose proof (proj1 (rw_cells_app psegs m5 _ [C8 (Z_to_bv 64 (B2 + 16))] [C8 (Z_to_bv 64 (B3 + 16)); C8 (Z_to_bv 64 (B4 + 16))]) Y) as [Z' _].
      replace (PDSL_STATICS + 8 + Z.of_nat (cells_size [C8 (Z_to_bv 64 (B1 + 16))])) with (PDSL_STATICS + 16) in Z' by (cbn; lia).
      pose proof (rw_cells_C8_lit_eq _ _ _ _ X CI5 ltac:(clear - R11 R14 AH AL; lia) ltac:(clear - C1 C4' AH AL; lia)) as EX.
      pose proof (rw_cells_C8_lit_eq _ _ _ _ Z' CO5 ltac:(clear - R21 R24 AH AL; lia) ltac:(clear - D1 D4' AH AL; lia)) as EZ.
      clear - EX EZ. lia. }
    destruct EB12 as [-> ->].
    pose proof (scr_tail4O LA5 LA05 _ _ _ _ ELA5) as TL5.
    pose proof (arena_tail_sepO st2 (ac_lb F) LA5 LBL5 m5 (sp5, SA5, St5) (q1', A1, 8208) HP5 INS5 ltac:(rewrite TL5; right; right; left; reflexivity)) as SEPz1.
    pose proof (arena_tail_sepO st2 (ac_lb F) LA5 LBL5 m5 (sp5, SA5, St5) (q2', A2, 16400) HP5 INS5 ltac:(rewrite TL5; right; left; reflexivity)) as SEPz2.
    cbn [blk_addr blk_size fst snd] in SEPz1, SEPz2.
    assert (INB6 : bytes_at psegs m6 (A1 + 16) (to_bytes inb)).
    { eapply bytes_at_transport; [eapply bytes_at_transport; [exact INB4| exact MU5|]| exact MU6|].
      - rewrite to_bytes_length. cbn. unfold P_V_OFF. unfold ZIface.zlength, Prelim.zlength in NINR. clear - NINR C1 C4' CE ALO AL. lia.
      - rewrite to_bytes_length. cbn. unfold ZIface.zlength, Prelim.zlength in NINR. clear - NINR SEPz1 SA5a SA5b. lia. }
    assert (CI6 : rw_cells psegs m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact CI5| exact MU6| exact WM6|]. unfold PDSL_STATICS. cbn. clear - PVI. lia. }
    assert (CO6 : rw_cells psegs m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact CO5| exact MU6| exact WM6|]. unfold PDSL_STATICS. cbn. clear - PVI. lia. }
    (* ==== deflate(s, flushes[fl]) at callee level (du/deflate_push_site_r2), sp = SPF, hnL = hn | DEF_USED ==== *)
    pose proof MC6 as (LA6 & LBL6 & errv6 & V6 & REL6 & WF6 & BAND6 & CH6 & SCR6 & HP6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6 & UP6 & UR6 & MEMI6 & ST6 & AUX6).
    rewrite <- PWS5.
    assert (NL6 : MemInvPcNL hp F d5 st2 m6 c5 LA6 LBL6 errv6).
    { unfold MemInvPcNL. repeat (split; [assumption|]). assumption. }
    assert (RA6 : bv_unsigned (Z_to_bv 64 U10_RET_DEFLATE) mod 2 = 0).
    { unfold U10_RET_DEFLATE. rewrite unsigned_lit by (cbn; lia). vm_compute. reflexivity. }
    assert (CUR6 : zs_curwR m6 (nthN slot (pws c5) 0) (Z_to_bv 64 (A1 + 16)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 (A2 + 16)) (Z_to_bv 64 cap)).
    { rewrite PWS5. unfold zs_curwR. rewrite ?Z.add_0_r. split; [exact NI6| split; [exact AI6| split; [exact NO6| exact AO6]]]. }
    assert (FLR6 : 0 <= b2 mod 7 <= 6) by (pose proof (Z.mod_pos_bound b2 7 ltac:(lia)); lia).
    assert (ILN6 : zlength inb <= 8192) by (clear - NINR; unfold ZIface.zlength, Prelim.zlength in *; lia).
    assert (SIN6 : 0 <= A1 + 16 < 2^64) by (clear - C1 C4' AH AL; lia).
    assert (SOUT6 : 0 <= A2 + 16 < 2^64) by (clear - D1 D4' AH AL; lia).
    change (Z_to_bv 64 U10_DEFLATE) with (Z_to_bv 64 P_DEFLATE_R2).
    eapply (deflate_push_site_r2 F d5 st2 m6 c5 LA6 LBL6 errv6 slot z ds hnv inb cap (b2 mod 7) (A1 + 16) (A2 + 16)
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR2 fc2 _ AOK NL6 LR6 DI5 SLT NTH5 CI6 CO6
              SIN6 SOUT6 CUR6 INB6 IBY ILN6 CAPR FLR6 eq_refl eq_refl RA6 FRM2).
    intros m7 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fc7.
    rewrite ECALL. intros FRM7 RCR CONS OUTL OUTB NL7 LR7 CUR7 OUT7 CI7 CO7 PR67.
    change (Z.lor hnv DslZlib.DEF_USED) with (Z.lor hnv 256) in LR7.
    rewrite PWS5.
    rewrite (ret_pc_even U10_RET_DEFLATE) by (unfold U10_RET_DEFLATE; cbn; lia).
    pose proof NL7 as (V7 & REL7 & WF7 & BAND7 & CH7 & SCR7 & HP7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37 & ERR7 & UP7 & UR7 & MEMI7 & ST7 & AUX7).
    assert (HN6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (eapply rw_cells_transport; [exact HN5| exact MU6| exact WM6| cbn; clear - PVT CE ALO AL; lia]).
    assert (HN7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
    { eapply rw_cells_presP_keepO; [exact HN6| exact PR67| clear; lia| cbn; clear - AAB AB47; lia| intros a _ []]. }
    exact (u10_tail F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 FR fc m AOK c MI scr SB0 sc2 SBc2 sc3 SBc3 hl SB1 loc SB2 DI ROOM NOK NLE NSK NB0 FRM LA LBL errv V REL WF BAND CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX A16 CE ALO AAB AB47 INB AL AH RM1 RM2 RM3 HN0 SH2 m1 MU1 WM1 MI1 HN1 ST1 BAND1 V1 MC1 PR01 S0_1 SC2_1 SC3_1 SH2_1 SB2_1 LA1 LBL1 errv1 V1' REL1 WF1 BAND1' CH1 SCR1 HP1 LRX1 AEF1 SO1 PAY1 CFG1 IB11 IB21 IB31 ERR1 UP1 UR1 MEMI1 ST1' AUX1 slot hnv z ds d2 st2 o0 o1 o2 q1 q2 q3 q4 q5 q6 q7 o3 o4 o5 o6 FR2 fc2 m2 c2 pv FRM2 MC2 PR2 DI2 MF2 PVP SLT HNR NTH2 PWS2 PR12 PR02 S0_2 SC2_2 SC3_2 SH2_2 SB2_2 HN2 PVR LA2 LBL2 errv2 V2 REL2 WF2 BAND2 CH2 SCR2 HP2 LR2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 MEMI2 ST2 AUX2 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCC J1 J2 J3 IN1 IN2 C1 C2 C3 C4' C5 D1 D2 D3 D4' D5 CI2 CO2 SC3w m3 MU3 WM3 MI3 W3 ST3 BAND3 V3 MC3 PR23 PR03 S0_3 SC2_3 SH2_3 HN3 SB2_3 CI3 CO3 inb d3 y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 m4 c3 MC4 EH3 EA3 K23 MF23 DI3 ILEN IBY INB4 MU4 WM4 PR34 PWS3 J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE PC3 NINR S0_4 SC2_4 SH2_4 HN4 SB2_4 W4 CI4 CO4 LA4 LBL4 errv4 V4 REL4 WF4 BAND4 CH4 SCR4 HP4 LR4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 MEMI4 ST4 AUX4 WFC4 PRE4 PPOS4 PTOP4 G1 G2 G3 G4 G5 Grest d5 EU5 cap ECAP OCV REL5 WF5 KD35 PS5 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE MF35 PC5 DI5 MF05 B0R B1R B2R CAPR ds' zr ECALL m5 y11 y12 y13 V5 PB5 MU5 WM5 MI5 ST5 BAND5 MC5 PR45 S0_5 SC2_5 SH2_5 HN5 SB2_5 W5 CI5 CO5 NTH5 HPS5 PWS5 PVP' PVT ni ai no ao NI5 AI5 NO5 AO5 PVAL LA5 LBL5 errv5 V5' REL5' WF5' BAND5' CH5 SCR5 HP5 LR5 AEF5 SO5 PAY5 CFG5 IB15 IB25 IB35 ERR5 UP5 UR5 MEMI5 ST5' AUX5 sp5 SA5 St5 INS5 SA5a SA5b Q1 Q2 Q3 Q4 Q5 PVI PV40 PVS SIN5 SOUT5 NIN5 m6 y12' y13' y14' MU6 WM6 MI6 NI6 AI6 NO6 AO6 MC6 T15 T25 T35 T45 LA05 q1' q2' q3' q4' B3 B4 k1 k2 k3 K15 K25 ELA5 SCC5 K35 IQ1 IQ2 R12 R11 R13 R15 R14 R22 R21 R23 R25 R24 TL5 SEPz1 SEPz2 INB6 CI6 CO6 LA6 LBL6 errv6 V6 REL6 WF6 BAND6 CH6 SCR6 HP6 LR6 AEF6 SO6 PAY6 CFG6 IB16 IB26 IB36 ERR6 UP6 UR6 MEMI6 ST6 AUX6 NL6 RA6 CUR6 FLR6 ILN6 SIN6 SOUT6 m7 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fc7 FRM7 RCR CONS OUTL OUTB NL7 LR7 CUR7 OUT7 CI7 CO7 PR67 V7 REL7 WF7 BAND7 CH7 SCR7 HP7 AEF7 SO7 PAY7 CFG7 IB17 IB27 IB37 ERR7 UP7 UR7 MEMI7 ST7 AUX7 HN6 HN7).
    Unshelve. all: exact (Z_to_bv 64 0).   (* an unconstrained register witness *)
  Qed.

  (** the x form (ArmStmtP.arm_stmtPx_of) *)
  Theorem u10_corex : @arm_stmtPx rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 10%N.
  Proof. exact (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 10%N u10_core). Qed.

  (**     /       the budget lift at PSd (11-15 BudConc.bud_keep_push l.107 and its BlkConc twin, ZdBudLiftU.MPS_U), by the
      shared du/ArmBud_r2.arm_stmtPxB_of with LR_PSD (du/LibRepBud_r2) *)
  Hypothesis LR_PSD : LR_PSD_stmt librep hp.
  Hypothesis BK10 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf BudKeepC.PSd 10%N.
  Hypothesis BKK10 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf BudKeepC.PSd 10%N.

  (** THE SEGMENT: D17b/DU/Tr2/Seg/U_A10.U_A10_stmt *)
  Theorem U_A10_proof : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A10.U_A10_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A10.U_A10_stmt.
    exact (arm_stmtPxB_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp BudKeepC.PSd 10%N LR_PSD u10_corex BK10 BKK10).
  Qed.
End Arm10U.

