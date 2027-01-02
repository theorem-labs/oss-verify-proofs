(*                       THE PROOF of segment U_A13 (D17b/DU/Tr2/Seg/U_A13.U_A13_stmt = arm_stmtPxB 13 over the r2 UBSan
   vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP, PSpInv}; api r2         , UBSan pin            , lps         ).
   Route: the 11-15 plain proof of arm 13 (D17b/DP/Sp/P_dresetO.v dreset_walkO, P_dresetO_head.v, P_dresetO_tail.v,
   P_dresetPxP.v), on the r2 UBSan code (dsl_step inlined;         UBSan section), with the 11-15 UBSan dsl_hset site
   (D17b/DU/Sp/A_hset.v) for the out-of-line r2 UBSan dsl_hset. Model:                             (RULING R4).
   The machine walk (symbol + offset): U_A13_walk (in this file below). Shared facts: Section Hypotheses (        R1,    , R3,
      ,    ,    ,    ;                ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Printf_convs.   (* x0w_pieces: qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require A_deffU.   (* image free: reset_m_init *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.   (* image free: implM_prefix, implMD_modify_bind *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec ArmKitP DslMonad DslPrimD DslRunD DslZlibD SpinePure ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Import Op13_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_def_site_stmtO_r2 deflateReset_siteO_r2 hset_siteA_r2
     minvc_reframe_r2 minvc_reframe_h_r2 note_siteG_r2 LibRepCurDef_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require acct_tailK_r2 acct_post_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_A13.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_U_A13_proof () := KReplay.lz_vm "#$Y/I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6DState6dstate00C!srV6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj!v7a7VmCells3vmc!v5Y!sp'5VmRep6vm_relI!sod5vm_wf00!y&,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!ya?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!wOW4!{O$Prelim7zlengthC!|Bg_prog!spf5d_cf!so`!zl'8mv_arena!y482eq!yN49Datatypes3nat00C!sE;6!vW%I45stdpp9bitvector;definitions2bv00!xz>N02!u]g:mv_scratchK!uE@2!sEA1!t[g7mv!xwd!sr';!sr&_len!svg5mv_pc!zaf4d!snb!t`'9mv_op_off!tdf8d!srf!th'<mv_frame_end!vQife!tgg6mv!~~k:!sq%!yuk:mv_repeats!vOf9d!ssg!#5a-ters!wI`!#<a$2zb!uUf7d!t^e!#3--step_max!tif:d!sth!~B/budget!~Bi!sre!y'/steps!x>i!sqd!#9:-n_ok!tef6d!spd!y|/n_liberr!y|i!stg!y|/n_skip!y|i!sre!th'=mv_saw!vXm<d!svj!#7_-last_r!#>[f9d!ssg!}Z/n_chk!}Zi!sqd!z-1fail!z-k!src!th/failed!thi!sre!{p/alloc_ba!#;@`!{p,!svi!tp'<mv_out_byte!#8df;d!sui!tn'>!tn&writt!#C<`!tp&=d!swk!z>/diges!#>-i!sre!th'6mv_rn!#TRi!sob!#>&-liv!{tg6d!spd!#]4%hs_re!#5/f3d_h!vDg4mv!soi7mv_bi!#Kgg6d!spd!#;'/!tej7d!sq%!#cuf6vmc!#b=15Lists7ListDef6Forall!#[+>!#`=+1!#\u8or00I:!t{U6Common3Dsl8Dsl!wZ%handle00C!swl_kind!suk3h_!#7[f9d_sched32!ssi!#<3$n!#3@d=!#3@$_!#aT&!#_U94prod00C4!#gj%9micromega;ZifyClasses7rew_iff!#h9;6of_nat!smB5mkrelC!z:77iff_sym!t034Znat5Nat2Z7inj_iffK!#dq:1!sc>9is_nonneg!u:<>pow_po!sN'!|184True!#l7=:pow!sf9!w9,:comparison!sp>7!sL%e!#dW;4list02I!w95:ZM!wD,!s|$!yX$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#nj?3!t6K2!u\N1!v|B1I!sFA!vp76VarMap1!wb9!sD,!sb75Tauto8GFormula08I!ukC7!sQ'!}y7!su%5eKind!u@=uni!t\?4kind01!t|F4K!t|L1!x{>5PExpr!z@F3Op2!spG!xT>!ur$!sF=6option!tZ8!ut35!t~I3!wn<8B!sq&C!{#@CZ!sT$Checker_sou!xK?boo!#>R/!sF81!t@A=!t@0C!{;<4findK!#@{m1!#8y78eq_ind_r!w7I5!y7E7!#G?gzu64!~n@3!sD@1!tSj32!x\B!#x8g4zi3!~rG3!x186!x1%!#I#gNHANDLESC=!ssU4D17b2DU3Tr23Seg;U_A13_proof7VmRelWf9!#B#%w!#t{g4h_wf!#A]A;!#BL%_rev!#JZV3Lib8RunConst9r!s/&T00I;!vAa8ArmStmtP5actxP!$$B=!#67&0C!tAk8pactx!#j_Y3Lib4Step8rw_cells!#JeV!tf'5DUImg5psegsC!vqn_sp!x][5!ys%cell00K!skf5!$2t<add!t0g1!vYmpresPC<!sua5SitesFwant_def_site_stmtO_r29hnWinO_r2!u+mwinVP!#Mh<moduloC!~^c4ATOP!zdplo!sul;ARM_STACK_!trePSpFrame:P_TR_FRAME!unpab!#7^'!#Yq$4List2I!#T[W!$B:%<!s,%Blocks5block!u&l6ac_buf!xjqb!#7wm!$88%!#>`73not!#T075Fals!$FOZ!#[N$7RunDraw:atop_range!#=$59SatDivModCZ_mod!#U,%!#VDB7div_mod!#6><mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25!uL$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#Yp7!#Xa$1!#4WZ9LiaTuning9zify_done!#E-E7!#ILD3!sIE5!t8F6!ul83and!#du:ex!#N03!s@,1!#:Fb!#E~2D!#@a&_presP_keepOK!#O7?!#XR/!#YOK5!sOK7C!#>]_:!uD%size!#GOA9and_morp!#3J88!#Gj$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#d2Dapp!t~85proj2!$Hw;3app!#5L];Startup_kit<!yJ+!szZ3Lib3Tac>!so+mer!#6E,!#;g,9app_nil_r!y,a;!t6%bytes".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** The machine pieces of arm 13 on the r2 UBSan pin (symbol + offset; 11-15 P_dresetO_head.v op13_s0 .. op13_noted,
    UBSan A13_head.v a13_s5 / a13_s6):
     +0x1294 sd zero,264(sp) ; add a0,sp,504 ; add a1,sp,264 ; jal want_def                          (u13_s0)
     +0x12a4 bnez a0 ; [j +0x2178 ; li s10,2 ; j +0x2944] | mv s1,a0 ; jal deflateReset               (u13_s1)
     +0x12b4 mv s0,a0 ; bnez a0 ; ld a0,264(sp) ; and a4,a0,-257 ; add a0,sp,504 ; li a1,3 ; mv a2,s1 ;
             mv a3,s1 ; jal dsl_hset                                                               (u13_s2)
     +0x12d8 and a0,s1,7 ; beqz a0 (handler +0x2c80 not taken) ; ld a3,96(s1) ; snez s10,s0 ; a1 = fmt ;
             add a0,sp,504 ; mv a2,s0 ; jal dsl_note                                               (u13_s3)
     +0x1300 j +0x1380 ; ld s8,136(sp) ; j +0x18a8 ; li s11,1 ; add s6,sp,696 ; li s7,255 ; li s4,8 ;
             ld s3,224(sp) ; j +0x2944                                                             (u13_s4) *)
(* ===================================================================== *)
Definition U13_ENTRY : Z := (addr! (AddrU.f_target_run + 0x1294)).
Definition U13_RET_WD : Z := (addr! (AddrU.f_target_run + 0x12a4)).     (** ra of [jal want_def] *)
Definition U13_RET_RS : Z := (addr! (AddrU.f_target_run + 0x12b4)).     (** ra of [jal deflateReset] *)
Definition U13_RET_HS : Z := (addr! (AddrU.f_target_run + 0x12d8)).     (** ra of [jal dsl_hset] = the rc <> 0 target *)
Definition U13_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x1300)).   (** ra of [jal dsl_note] *)
Definition U13_FMT : Z := AddrU.a_target_run_38.                       (** "def_reset rc=%d adler=%08lx\n" *)

Lemma U13_ENTRY_arm : P_ARM_ENTRY 13 = U13_ENTRY.
Proof. vm_compute. reflexivity. Qed.

(** the stepper's `and a4, a0, -257` on a u64 is the model's [Z.land hn (Z.lnot DEF_USED)] (P_dresetO_head.land_m257P) *)
Lemma land_m257U : forall a, 0 <= a < 2^64 -> Z.land a 18446744073709551359 = Z.land a (-257).
Proof.
  intros a Ha. replace a with (Z.land a (Z.ones 64)) at 2 by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite <- Z.land_assoc. f_equal.
Qed.

(** (P_dresetO_head.land64_nz13) *)
Lemma land64_nzU : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

(** +0x1294: hn := 0 at sp + 264 ; want_def(V, &hn) *)
Lemma u13_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 0)] -> munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U13_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 (SP + 264)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_want_def) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U13_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI W0 K. unfold U13_ENTRY, U13_RET_WD in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,264(sp) ; add a0,sp,504 ; add a1,sp,264 ; jal want_def *)
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0x12a4: back from want_def (a0 = the stream word): NULL -> s10 = 2, the accounting tail | deflateReset(s) *)
Lemma u13_s1 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (pv <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U13_RET_RS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_deflateReset) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U13_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PVR KS KR. unfold U13_RET_WD, U13_RET_RS, P_ACCT in *.
  (* bnez a0 *)
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.
    (* j +0x2178 ; li s10,2 ; j +0x2944 *)
    zstep. zstep. zstep.
    eapply KS. reflexivity.
  - br_t B0. try clear B0.
    (* mv s1,a0 ; jal deflateReset *)
    zstep. zstep.
    eapply KR. exact PNZ.
Qed.

(** +0x12b4: back from deflateReset (a0 = rc): s0 = rc ; rc <> 0 -> +0x12d8 | dsl_hset(V, K_DEF, s, s, hn & ~DEF_USED) *)
Lemma u13_s2 : forall (Q : machine_state -> Prop) (SP rcz hnv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= hnv < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 hnv)] ->
  (rcz <> 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U13_RET_HS) fc None m (seg_rom psegs))) ->
  (rcz = 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U13_RET_HS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 3)
                      x9 x9 (Z_to_bv 64 (Z.land hnv (-257))) x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_hset) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U13_RET_RS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC HR MI HN K1 K0. unfold U13_RET_RS, U13_RET_HS in *.
  (* mv s0,a0 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_f B0. try clear B0.
    (* ld a0,264(sp) ; and a4,a0,-257 ; add a0,sp,504 ; li a1,3 ; mv a2,s1 ; mv a3,s1 ; jal dsl_hset *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (land_m257U hnv HR). apply K0. reflexivity.
  - br_t_by B0 ltac:(apply (land64_nzU rcz); [lia| exact RNZ| exact B0]). all: try clear B0.
    apply K1. exact RNZ.
Qed.

(** +0x12d8: the UBSan alignment test of s (not taken: s mod 8 = 0) ; a3 = s->adler ; s10 = (rc != 0) ; the format ;
    a0 = V ; a2 = rc ; jal dsl_note *)
Lemma u13_s3 : forall (Q : machine_state -> Prop) (SP pv rcz : Z) (aw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= pv -> pv mod 8 = 0 -> -2^31 <= rcz < 2^31 -> rw_cells psegs m (pv + 96) [C8 aw] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U13_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) (Z_to_bv 64 pv)
                   (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U13_FMT) (Z_to_bv 64 rcz) aw x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U13_RET_HS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PV0 PV8 RC C96 K. unfold U13_RET_HS, U13_RET_NOTE, U13_FMT in *.
  pose proof (rw_cells_bound _ _ _ _ C96) as CB. cbn [cells_size csize] in CB.
  (* and a0,s1,7 ; beqz a0 (taken) *)
  zstep. rewrite (land7_mod8 pv PV0 PV8). zstep. br_t B0. try clear B0.
  (* ld a3,96(s1) ; snez s10,s0 *)
  zstep. zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - (* auipc a0 ; add a1 = fmt ; add a0,sp,504 ; mv a2,s0 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (land64_nzU rcz ltac:(lia) NE). pose proof (Z.land_nonneg rcz 18446744073709551615).
    destruct (Z.ltb_spec 0 (Z.land rcz 18446744073709551615)); [reflexivity| lia].
Qed.

(** +0x1300: back from dsl_note: the shared reload (+0x1380, +0x18a8) of the loop registers, then the accounting tail *)
Lemma u13_s4 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  rw_cells psegs m (SP + 136) [C8 (Z_to_bv 64 PDSL_STATICS)] -> rw_cells psegs m (SP + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 (Z_to_bv 64 (SP + 696)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS)
                   x25 x26 (Z_to_bv 64 1) x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U13_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB C136 C224 K. unfold U13_RET_NOTE, P_ACCT in *.
  (* j +0x1380 ; ld s8,136(sp) ; j +0x18a8 ; li s11,1 ; add s6,sp,696 ; li s7,255 ; li s4,8 ; ld s3,224(sp) ; j +0x2944 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  exact K.
Qed.

(* ===================================================================== *)
(** ** Small pure lemmas (RULING      restated here, each names its 11-15 source) *)
(* ===================================================================== *)

(** (11-15 D17b/DP/Sp/P_arm_lib.v:76 implMD_bind_cps) *)
Lemma implMD_bind_cps {rc : runConstT} : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** (11-15 D17b/DP/Sp/PA_fr_lib.v presP_refl) *)
Lemma presP_refl : forall F W m, presP F W m m.
Proof. intros F W m a _ _. split; [reflexivity| intros X; exact X]. Qed.

(** (11-15 D17b/DP/Sp/P_fr_lib.v:334 presP_trans) *)
Lemma presP_trans : forall F W m1 m2 m3, presP F W m1 m2 -> presP F W m2 m3 -> presP F W m1 m3.
Proof.
  intros F W m1 m2 m3 H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 W1]. destruct (H2 a Ha HC) as [E2 W2]. split; [congruence| auto].
Qed.

(** (11-15 D17b/DP/Sp/PA_hnO.v:42 presP_weakenO) *)
Lemma presP_weakenO : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
Proof.
  intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|].
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; exact (H2 (HW a X))]| right; exact HC].
Qed.

(** (11-15 D17b/DP/Sp/PA_hnO.v:67 rw_cells_presP_keepO) *)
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

(** a munch at/above SPF inside a window keeps the client (11-15 D17b/DP/Sp/P_dresetO.v:85 presP_W17V13, generalised from the
    window W17 to any window [Wn] that covers the footprint) *)
Lemma presP_of_munchU {rc : runConstT} : forall F st L m m' W (Wn : Z -> Prop),
  RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => ac_sp F <= fst iv /\ forall a, fst iv <= a < snd iv -> Wn a) W -> presP F Wn m m'.
Proof.
  intros F st L m m' W Wn HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < ac_sp F \/ (ac_sp F <= x /\ ~ Wn x)) -> outside W x).
  { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst.
    cbn in F1. destruct F1 as [FL FC]. split; [| apply IH; exact F2].
    destruct H1 as [H1|[H1 H2]]; [lia|]. intros [X1 X2]. apply H2. apply FC. lia. }
  unfold pclient, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT. right. split; assumption.
  - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ L)) by (apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & Q2 & Q3 & Q4 & Q5).
    apply OUT. left. lia.
  - apply OUT. left. lia.
Qed.

(** (11-15 D17b/DP/Sp/PA_fr_lib.v:97 VAT_lengths) *)
Lemma VAT_lengths : forall m vA c, VAT psegs m vA c -> length (mv_scratch c) = 64%nat /\ length (hbytes (mv_h c)) = 384%nat.
Proof.
  intros m vA c [[W _] _]. unfold vcells in W. apply cells_wf_app in W. destruct W as [_ W]. cbn in W. tauto.
Qed.

(** (11-15 D17b/DP/Sp/PA_fr_lib.v hs_rel_wf, vm_rel_wf l.215) *)
Section VmRelWf.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Lemma hs_rel_wf : forall hs cs, hs_rel hp hs cs -> Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> Forall h_wf cs.
  Proof.
    induction hs as [|e hs IH]; intros [|c cs] R W; cbn in R; try contradiction; [constructor|].
    destruct c as [[k p] n]. destruct R as [(E1 & E2 & E4 & E3) R']. inversion W as [|e' hs' [W1 W2] W3]; subst.
    constructor; [| apply IH; assumption]. unfold h_wf, zi31, zu64. lia.
  Qed.
  Lemma vm_rel_wf : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
    0 <= PAY < 2^64 -> 0 <= CFG < 2^64 -> zlength (d_prog d) < 2^64 -> zlength (d_cfg d) < 2^64 ->
    0 <= mv_arena c < 2^64 -> length (mv_scratch c) = 64%nat ->
    vmc_wf c.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U_A13_proof ()) [] "#/''p%1p%2p%3p%4p%5p%6p'2p'3g0000S10Q10g000Ng001ZS11g002cS12g003dS13O3g004gg0061Q12Q13p,2hpf3f2f1f0O7g007:S14!sC%f2!sW$8DS15g008_S16g009;S17f5O2g009YS18f5g00:5S19g00:RS1:g00;0S1;g00;US1<O1O1S1=Q1:Q1;!s%4!sE&>O1S1?O1S1@O1S1AO1S1BO1S1CO2S1DO2O2S1EQ1EQ18g00<:S1F!uh%=BS1GQ1!uJ&f5O4O2Q1DO2Q18Q!sK'>LS1H!sK,6!sK-5Q16Q17g00?US1If6O1!sb&!s2$!sL$!ue$@bS1Jg00A<S1Kg00A[S1Lg00B;g00B^S1MQ1?!uD%Ng00C<S1Of7O1!sc$DKS1PQ!s%~!s%~!s%%g00DjS1Q!uX%RO1S1SO1S1TO1S1UO1!s$7S1V!s?9!s$mS1WO3!x4$J!xY%EIS1Xf8O1f;!s?1FUS1Yf8O1!y+%Q!yL/9O4O2!sU1GeS1Zf8O1g00HoS1[!sT1!sR0J7S1\!sR&KES1]!sR>LQS1^!sR&MbS1_!sR>NjS1`!uB$:!s?1P5S1a!uB/H!uB@QDS1b!tB&RSS1c!tB>S`S1d!sR&TmS1eg00V2S1f!sZ11!s\1W=S1g!s\&XMS1h!t0>Y[S1i!sR&ZiS1j!sR>\5S1k!sR&]BS1l!sR>^MS1m!sR&_YS1n!sR>`cS1o!sR&b3S1p!sR>cAS1q!sR&dOS1r!sR>e[S1s!w_%eg00fmS1t!vW@h=S1u!t'&iLS1v!t'>jYS1w!sR&kfS1x!sR>m1S1y!sR&n?S1z!sR>oKS1{!u'+10YS1|!u'?11eS1}!t'%137S1~!t'=14GS20!sR&5XS21!sR>6gS22!sR&8:S23!sR>9KS24!sR&:YS25!sR>;eS26!sR&=0S27!sR>>9S28!sR&?ES29!sR5g01@OS2:!#<2&g01AXS2;!sP0g01B_S2<f8O1O4!t0/ChS2=!t0&E4S2>!t04!sO&F>S2?!sO&GKS2@!sO2O2!s$Wg01HVS2Af9O1f7!t;%Q1Xf:O1f=!v&-Q1Yf;!#6+7<!#3h1Q1Z!sP%[!sJ1!sH/\!sH%]!sH=^!sH%_!sH=`f;!tr4a!tr/H!tr?b!sP%c!t-=d!sH%eQ!#5C-<!{e2Q1g!sM%h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!#3q-!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!#3D+Q!#3?-<O4Q2<f;!#3:/Q2=!so%>!so4!sE%?!sE%@!sE2!~jE!s$7!w0-Yf<O!~_7=!~_6!sP$[!sJ1!sH/\!sH%]!sH=^!sH%_!sH=`f<O1f>!s:0a!tr/H!tr?b!sP%c!t-=d!sH%!~_1=!~_6!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!~_/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!~_:=!~_%<!~_4<!~_2!so&!sE%?!sE%@!sE2!~KE!s$5Q2Af=O1f0!w4'Yf>O!~c7?!~c6?O!~c1@!xO2\!sH%]!sH=^!sH%_!sH=`f?O1fA!s:0a!s\%!~c4@!~c6!sP$c!t-=d!sH%!~c1@!~c6!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!~c/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!~c:@!~c%?!~c4?!~c2!so&!sE%?!sE%@!sE2!~QE!s$5!w--Zf@O!~31A!ww2\!sH%]!sH=^!sH%_!sH=`f@O1fB!s:0a!s\%!~34A!~36!sP$c!t-=d!sH%!~31A!~36!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!~3/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!~3:A!~3%@!~34@!~32!so&!sE%?!sE%@!sE2!}yE!s$3Q2AfA!#=n-ZfBO!~71C!w{2\fCO!~71D!sH2^!sH%_!sH=`fCO1fE!s:0a!s\%!~74D!~76!sP$c!t-=d!sH%!~71D!~76!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!~7/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!~7:D!~7%C!~74C!~72!so&!sE%?!sE%@!sE2!~#E!s$3!w+-\fDO!}g1E!wu2^!sH%_!sH=`fDO1fF!s:0a!s\%!}g4E!}g6!sP$c!t-=d!sH%!}g1E!}g6!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!}g/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!}g:E!}g%D!}g4D!}g2!so&!sE%?!sE%@!sE2!}WE!s$1Q2AfE!#<v-\fFO!}k1G!wy2^fGO!}k1H!sH2`fGO1fI!s:0a!s\%!}k4H!}k6!sP$c!t-=d!sH%!}k1H!}k6!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!}k/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!}k:H!}k%G!}k4G!}k2!so&!sE%?!sE%@!sE2!}]E!s$1!w&-^fH!}C2I!ws2`fHO1fJ!s:0a!s\%!}C4I!}C6H!}C2!t-3d!sH%!}C1I!}C6H!}C2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!}C/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!}C:I!}C%H!}C4H!}C2!so&!sE%?!sE%@!sE2!}5E!s$/Q2AfI!#<--^fJ!}G2K!ww2`fKO1fM!s:0afK!}G8L!}G6K!}G2L!t-2d!sH%!}G1L!}G6K!}G2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!}G/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!}G:L!}G%K!}G4K!}G2!so&!sE%?!sE%@!sE2!};E!s$/!w$-`fLO1fN!w<0afL!|w8M!|w6L!|w2M!xW2d!sH%!|w1M!|w6L!|w2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|w/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|w:M!|w%L!|w4L!|w2!so&!sE%?!sE%@!sE2!|kE!s$,Q2AfM!#;>-`fNO1fP!w@0afO!|{8P!|{6O!|{2P!x[2d!sH%!|{1P!|{6O!|{2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|{/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|{:P!|{%O!|{4O!|{2!so&!sE%?!sE%@!sE2!|qE!s$,!v~-afP!|a8Q!|a6P!|a2Q!xA2d!sH%!|a1Q!|a6P!|a2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|a/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|a:Q!|a%P!|a4P!|a2!so&!sE%?!sE%@!sE2!|WE!s$'Q2AfQ!#:\-afR!|e8S!|e6S!|e2T!xE2d!sH%!|e1T!|e6S!|e2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|e/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|e:T!|e%S!|e4S!|e2!so&!sE%?!sE%@!sE2!|]E!s$'!v|-bfT!|52U!wm2d!sH%!|51U!|56T!|52!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|5/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|5:U!|5%T!|54T!|52!so&!sE%?!sE%@!sE2!|,E!s$%Q2AfU!#9r-bfV!|92W!wq2dfW!|95X!|96W!|92X!so2i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|9/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|9:X!|9%W!|94W!|92!so&!sE%?!sE%@!sE2!|3E!s$%!vz-dfX!{i5Y!{i6X!{i2Y!x:2i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!{i/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!{i:Y!{i%X!{i4X!{i2!so&!sE%?!sE%@!sE2!{cEO!#8z%Y!#8z-dfZ!{m5[!{m6[!{m2\!x>2i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!sH%!{m1\!{m6[!{m2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!{m/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!{m:\!{m%[!{m4[!{m2!so&!sE%?!sE%@!sE2!{iEO!#8V0gf\!{@2]!wi2i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!sH%!{@1]!{@6\!{@2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!{@/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!{@:]!{@%\!{@4\!{@2!so&!sE%?!sE%@!sE2O!{>G2Af]!#8,-gf^!{D2_!wm2if_!{D2`!sH2k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!sH%!{D1`!{D6_!{D2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!{D/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!{D:`!{D%_!{D4_!{D2!so&!sE%?!sE%@!sE2O!{DG!vv,if`!zt2a!zt4`!zt2!sH3m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!sH%!zt1a!zt6`!zt2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!zt/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!zt:a!zt%`!zt4`!zt2a!zt1`!zt2a!ztIQ2Afa!#78-ifb!zx2c!zx4c!zx2d!zx4c!zx2!sH3o!sH%p!sH=q!sH%r!sH=s!sH%!zx1d!zx6c!zx2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!zx/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!zx:d!zx%c!zx4c!zx2d!zx1c!zx2d!zxJ!zP/d!zP2e!zP4d!zP2!sH3o!sH%p!sH=q!sH%r!sH=s!sH%!zP1e!zP6d!zP2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!zP/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!zP:e!zP%d!zP4d!zP2e!zP1d!zP2e!zPGQ2Afe!#6H-kff!zT2g!zT4g!zT2h!zT4g!zT2!sH3q!sH%r!sH=s!sH%!zT1h!zT6g!zT2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!zT/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!zT:h!zT%g!zT4g!zT2h!zT1g!zT2h!zTH!z+/h!z+2i!z+4h!z+2!sH3q!sH%r!sH=s!sH%!z+1i!z+6h!z+2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!z+/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!z+:i!z+%h!z+4h!z+2i!z+1h!z+2i!z+EQ2Afi!#5X-mfj!z02k!z04k!z02l!z04k!z02!sH3s!sH%!z01l!z06k!z02!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!z0/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!z0:l!z0%k!z04k!z02l!z01k!z02l!z0F!y`/l!y`2m!y`4l!y`2!sH3s!sH%!y`1m!y`6l!y`2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!y`/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!y`:m!y`%l!y`4l!y`2m!y`1l!y`2m!y`CQ2Afm!#4h-ofn!yd2o!yd4o!yd2p!yd4o!yd5p!yd6o!yd2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!yd/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!yd:p!yd%o!yd4o!yd2p!yd1o!yd2p!ydD!y</p!y<2q!y<4p!y<5q!y<6p!y<2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!y</!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!y<:q!y<%p!y<4p!y<2q!y<1p!y<2q!y<AQ2Afq!#3x-qfr!y@2s!y@4s!y@5t!y@6s!y@2t!y@4s!y@2!sH3y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!y@/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!y@:t!y@%s!y@4s!y@2t!y@1s!y@2t!y@B!xp/t!xp5u!xp6t!xp2u!xp4t!xp2!sH3y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!xp/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!xp:u!xp%t!xp4t!xp2u!xp1t!xp2u!xp?Q2Afu!#30-sfv!xt5w!xt6w!xt2x!xt4w!xt2!sH3y!sH%z!sH={!sH%!xt1x!xt6w!xt2x!xt4w!xt2!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!xt:x!xt%w!xt4w!xt2x!xt1w!xt2x!xt@!xG/x!xG2y!xG4x!xG2!sH3y!sH%z!sH={!sH%!xG1y!xG6x!xG2y!xG4x!xG2!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!xG:y!xG%x!xG4x!xG2y!xG1x!xG2y!xG=Q2Afy!~;/ufz!xK2{!xK4{!xK2|!xK4{!xK2!sH3{!sH%!xK1|!xK6{!xK2|!xK4{!xK2!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!xK:|!xK%{!xK4{!xK2|!xK1{!xK2|!xK>!w{/|!w{2}!w{4|!w{2!sH3{!sH%!w{1}!w{6|!w{2}!w{4|!w{2!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!w{:}!w{%|!w{4|!w{2}!w{1|!w{2}!w{;Q2Af}!}F/wf~!x#1p+01!%zs3!s;%!x,0p+01!%ol3!sN+!x30!sQ'!x62!sS+~!s{?20!sN'!x?-!sN72!sN+3!sN@4!sN+5!sN@6!sN+7!sN@8!sN+9!sN9!xZ9!sI&Q2<!sf&!x`1!s{+>!s{7!xf&!sK+@!sK5O!}gA!xA$A!xA5B!xA7A!xA8B!xA9A!xA5B!xA7A!xA5B!xA7A!xA5B!xA7A!xA5B!xA7A!xA5B!xA7A!xA5B!xAEB!xA+A!xA7A!xA5B!xA4A!xA5B!xA9Q2A!sD%!~0-!xH$C!xH5D!xH7D!xH8E!xH9D!xH5E!xH7D!xH5E!xH7D!xH5E!xH7D!xH5E!xH7D!xH5E!xH7D!xH5E!xHEE!xH+D!xH7D!xH5E!xH4D!xH5!%e;9!wo3E!wo8F!wo9E!wo5F!wo7E!wo5F!wo7E!wo5F!wo7E!wo5F!wo7E!wo5F!wo7E!wo5F!woEF!wo+E!wo7E!wo5F!wo4E!wo5F!wo7!}7&F!}7/!wv$G!wv8H!wv9H!wv5I!wv7H!wv5I!wv7H!wv5I!wv7H!wv5I!wv7H!wv5I!wv7H!wv5I!wvEI!wv+H!wv7H!wv5I!wv4H!wv5!%Yr7!w@3I!w@5J!w@7I!w@5J!w@7I!w@5J!w@7I!w@5J!w@7I!w@5J!w@7I!w@5J!w@EJ!w@+I!w@7I!w@5J!w@4I!w@5J!w@5!|6&J!|6/!wG$K!wG5L!wG7L!wG5M!wG7L!wG5M!wG7L!wG5M!wG7L!wG5M!wG7L!wG5M!wGEM!wG+L!wG7L!wG5M!wG4L!wG5!%N;5!vn3M!vn5N!vn7M!vn5N!vn7M!vn5N!vn7M!vn5N!vn7M!vn5N!vnEN!vn+M!vn7M!vn5N!vn4M!vn5N!vn3!{5&N!{5-!vu%O!vu5P!vu7P!vu5Q!vu7P!vu5Q!vu7P!vu5Q!vu7P!vu5Q!vuEQ!vu+P!vu7P!vu5Q!vu4P!vu5!%BB3!vD3Q!vD5R!vD7Q!vD5R!vD7Q!vD5R!vD7Q!vD5R!vDER!vD+Q!vD7Q!vD5R!vD4Q!vD5R!vD1!z9&R!z9/!vK$S!vK5T!vK7T!vK5U!vK7T!vK5U!vK7T!vK5U!vKEU!vK+T!vK7T!vK5U!vK4T!vK5!%671!ur3U!ur5V!ur7U!ur5V!ur7U!ur5V!urEV!ur+U!ur7U!ur5V!ur4U!ur5V!ur/!y=&V!y=/!uy$W!uy5X!uy7X!uy5Y!uy7X!uy5Y!uyEY!uy+X!uy7X!uy5Y!uy4X!uy5!%&$/!uH3Y!uH5Z!uH7Y!uH5Z!uHEZ!uH+Y!uH7Y!uH5Z!uH4Y!uH5Z!uH,!xA&Z!xA/!uO$[!uO5\!uO7\!uO5]!uOE]!uO+\!uO7\!uO5]!uO4\!uO5!$uj,!tv3]!tv5^!tvE^!tv+]!tv7]!tv5^!tv4]!tv5^!tv'!wE&^!wE/!t}$_!t}5`!t}Ea!t}+`!t}7`!t}5a!t}4`!t}5!$iM'!tLAb!tL+a!tL7a!tL5b!tL4a!tL5!sK$!vI+b!vI$!tS=d!tS+c!tS7d!tS5e!tS4d!tS5!$\|%!su3e!su5f!su4e!su5!sK%!uH%f!xk/!s|$g!s|5h!s|4h!s|5!$P\%4!s8,j!t2&jO1!t#$g01IcS2BQ10!s%$!'B#%f0O2S2CQ18f0!'Cz,BO1O1S2DO1S2EO2O2S2Fi201bpB0120S2G!&n[-p+02!#]4$!t-%2G!%];-p+02!#Xa%8!&o?4p+02GO4O2Q19Q1=Q1:g01JDS2HQ2HQ1;!s+$<!'>~'2IO1S2JO2S2KO!'Dc+!t>3H!sx$!sI%5!uc+!&C}-p+02IO4S2LO2Q16Q2L!&Z;-!sD+M!#3X'6Q2M!&/^-!sI+N!sg&N!uS9IO4!#99/6!w,$<O!%Mi/p+02JO4S2O!ss&O!sL$>O1S2PO!'2e$JiS2Q!xw&!%'I,p+02KO4S2R!x-,2D!vK%SO1S2TO3Q!s_+!sL0S!sL%UO1S2V!sL<U!sL%WO1S2X!zI,!sI/W!sI%YO1S2Z!#7-/!w=%j!t|0LO4S2[!u_&[!uB3L!vN%!sd-l!sF0MO4S2\!sd&\!t&3M!sd4n!sF0NO4S2]!sd&]!sd3N!sd4p!sF0OO4S2^!sd&^!sd3O!sd4r!sF0PO4S2_!sd&_!sd3P!sd4v!sF0QO4S2`!sd&`Q1:!|$,S2a!sa2!#w#/2RO4S2bO!|=$2b!|w+Q!|r%!s%+!ss'c!s,%dO1S2eO1S2fO2S2g!t12!#l}/2SO4S2h!t1&hQ!sT4!#Z2/2TO4S2i!sT&i!t_,1AO1S2jO2S2k!sg1!#Rd02UO4S2l!sg&l!t=4!#L#02VO4S2m!vY&m!zv-Y!u`%nO1S2o!si2!#FS/2WO4S2p!t?&p!'Pu%!sT-!#Af/2XO4S2q!sT&q!sT5!#=u/2YO4S2r!tm&r!'T$22n!'MU,2s!sp%JQ1KQ1Lg01KCS2tQ13O1!#;V12Z!#6T$!~7$BQ!sK+!s-&1!#5m+g01LTQ13!#8Z$u!tW&uQ1C!u,0g01Mc!sM+v!uT&v!uT&O2i211epB012!tY4[!#@O&!uv&!#;$/2\O4S2w!sv&wQ!#9g$!sT-!#;1/2]O4S2x!ts&x!vL$?O1S2y!t{3No!s^0^O4S2z!t4&zQ!yw2g01P<!sV0_O4S2{!sV&{!|C-!{~$|O2S2}O!#7@$QIQ!#?z82`O4S2~!#?}$2_O1fkO5!x++!wZ,~O2!x<%RYS30Q3!#=9$0O2!s'$S31!sh,O2!#7O-!#6:1aO4S32Q!#8A032Q!#8+032Q!#7o,32Q!#7Z&!v+&2T!s~3bO4S33!w:%33Q2ZO2O2fE!sh'3!t@$g01S9S34!uV6!v31cO4O2S35Q1LQ!uQ+bO1O2S36!tf'g01S`S37Q35O1S38Q37Q36O1S39O3S3:g01T@S3;!t9$!#A{$KO1Q3!'GI%O1!s?$Kg01Te!tv'7f1!sI$f0!#pE$JQ1Kf1f0!u2$UB!s1$2O3i221y!{/$2i231x!s1$3S3<Q35Q38g01UeS3=!sy$8O2Q36Q39Q!s7&9O2O<f2O4Q3:Q!v'/1NQ1O!uu%!u`$>Q!'XZ$!ti&Q3>O1S3?Q1CO3S3@Q!uQ?3<Q3>Q3?!tC'?O2Q1WQ1C!s7&1CO2S3AO<!}3&Q3@Q!w_Fe!w_%B!#3;$!th,BO1S3C!|y$@O1S3DO3S3E!tpDBQ3!t_'3!t_$FQ1VQ3D!s:'DO2S3GO<f:O4Q3Eg01V?S3H!vK0e!vK%IO1S3J!~o&37Q!s7%KO2S3LQ!sY%!uJ:g!uJ%MO1!sd-MO1S3NO2!sa&!zC+g!t<%O!sS0O!'aK$1VdS3PQ1=Q2fO2S3QQ18Q17Q1=O2S3R!#4[&f!#38$17Q2gO2pB1000S3S!s/'T!sN&!s\%Ug01WLS3Vg01WhS3W!t,%f1O3pB0000i242Ha!z?$4S3XQ3UQ3V!t9'!t-+pB1!sF$YQ!to&jO2S3ZQ!td,j!td,k!td,[!s/'\!t#&!tO&j!tO,!tI']!tI1k!tI3^!tI&!z8%_!tI,1C!tI+1D!tI,`!s/'a!tI01C!tI5b!tI0!sk,!tI'c!ul'|O2S3d!ul-|!ul,}O2S3e!tC'f!s/'g!uo1|!tL5h!uo1}!tL3i!tL'JO2S3j!tL-J!tL,K!uo,k!s/'l!tI1J!tI5m!tI1K!tI3nf1Q3=g01XLg01Y2!yn'O2Q3ReS3oO1S3pQ3kf4Q!s3%qQ3ff7!s3&rQ3`f:!s3&sQ3[f=!s3&tQ3S!#7%$YSS3ug01Z3S3vg01Z_S3wg01[KS3x!sI%\4!s-&]!s-%]>!#Dw$2g01]\S3yQ10Q1PQ1Q!|k%zO3Q!s;&QO2S3{O3g01^ES3|!sZ$_1S3}Q3vO1O3S3~g01_QS40!s8$g01`1S41Q10f1O2S42g01`OS43Q10!sE%mS44g01aQS45!s;'b<S46g01b[S47Q47g01c;S48g01c[S49Q!sQ&Q46Q!sG$Q!sB$d?S4:!uK%djS4;!u&$<O2S4<g01eMS4=g01f4S4>Q10Q2TO2S4?O4g01fWS4@O7g01g7S4AQ47!tW$gYS4B!t<7Q!tS9Q!tN$Q4?g01h=S4CQ4<O4Q4@O7!sXB<Q4CQ!tf&ZO2S4D!s^&O7S4EO8g01hd!sg,8O2S4Fg01iFf0f2!ym%j8S4Gg01jXS4HO2Q1JQ!s6$k8f0f2O2Q4HO3dg01kd!v9$7f1O3O4S4Ii254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!{_$8!#9H&0f!vr$!#Df&2Tf1O2Q16f1!uI&JO2S4K!{z-8f!#AH239O4fFO2i297__arith!tA$9i2:7__sat42!s7$:i2;!s7&0!s7$;i2<!s7%38!s7$<i2=!s7&6!s7$=i2>!s7&4!s7$>i2?!s7&3!s7$?!s='@!s=&5!s7$@!se'A!s=&7!s7$A!t5'B!s=&9!s7$B!t]'C!tn&1!s7$C!u,'D5cstr!s;%Di2E!s5$!u:%Ei2F4cstr!s4$Fi2G9vw_h_len!sG%Gi2H3SL!s3%Hi2I3H!s3&Ii2J1X!wW$Jf0O1!#Dl,3!#D}23!#D}/3!#D}+!#E}:cO4S4L!sm24L!sm/4L!sm&!#Ej;dO4S4M!#Ej$4M!#Ej&!#_5&4M!t,%!#A+'3B!#>$/dO1O2S4N!u-,CQ37Q4NO1S4OO3S4P!#@nIFQ4NQ4O!#@c%4OO2O<f4O4Q4P!tL-I!#Ct/K!#Cl$4Q!t2DIQ3K!#Af&K!#Cl+!#Ca%]O4Q4Q!t5-M!#CA/NQ3DO3S4R!t5DM!sS$!t5%NO2S4S!#C1&GO<f<O4Q4RQ!#By1!#Ac$4T!#Ac-4TO1S4U!#B8'!#Bs9iO4O2S4V!sa0VO1S4W!#Bs4i!t6%X!sS0XO1O2Q3QQ3TQ3XQ3YQ3ZQ3\Q3]Q3^Q3_Q3aQ3bQ3cQ3dQ3gQ3hQ3iQ3jQ3lQ3mQ3nQ3pQ3kQ3qQ3fQ3rQ3`Q3sQ3[Q!#;D&Q3~Q!#9m%Q42Q!#9Y%Q44!#7fU<Q4=!#74&VO2!#7i'!#8g$Q4EO8Q4FQ4I!}2$!#3+$!#3k$7!#5j5VO3Q!#5NB;!#5N$!sj$!#3N$:!#3N$!s+$<!s+$=!s+$>!s+$?!s2-@!sD-A!sV-B!sh-C!sz-D!s+$E!s+$F!s+$G!s+$H!s+$I!#3K64M!~K0M!~K'!#38:eO4S4Y!sZ0Y!sZ$!~}<fO4S4Z!~}&Z!~}4Z!sr%!|H0!z2-f!z2%[!|Z07Q4[O1S4\O3S4]!|bI4SQ4[Q4\!~}'\!~}$6O4S4^Q4]!tO,4T!#3$-4U!#3$%_!t5C4TQ4U!t+'U!#3$3_O4S4`Q4_!t8-V!#3'-4W!#3'%a!t8DV!sS$!t8%WO2!#3$->O4S4bQ4a!#3'2!}s&cO1S4d!}v-!#Rc$4e!#3-@k!#3-$fO1S4g!sd-!we&h!#312k!s>%iO1S4j!sV-!tT&k!#37~!#37{X!#37cX!#37E=!#37$S4l!sm$!#3:~!#3:P!}g,ZO3Q!|D%!{8%!z/%4dQ4eQ4gQ4hQ4jQ!xS~!xSyD!xKbZ!xK4Q!x2~!x2Xn2001000010211000!s'$i2K1H!sK$K!sK&1!sK5!sFC!#8N+32!#b~%2!#8;%g01lCp+02ag01mPS4mQ10p+02!#Kt$5Q!#{='!+?W$4ni2L1z!t@$LS4o!#^pFbO4S4pO2S4q!#47/a!#3w$r!#_,-4qO1S4s!s1$rO1S4tO3S4u!#6uCqQ4s!#6u&sO2Q4rQ4t!s7'tO2O<f1O4S4vQ4u!#bP8!#e2$4w!#bP14wO1S4x!#9`%y!tWDwQ4x!tF'x!#9`3ZO4S4zQ4y!vVGd!#8#${!#bH14{O1S4|!#:0%}!t`D{Q4|!t`'|!#:009O4S4~Q4}!#:0&!#~b3!#ct$50O1S5!#E1,50!vL$52Q3JQ!#b<'1!#}n3!#b7$53O1S54!se-3!se%5!#:x@h!sd%6O1S57!sd-6!sd%8!#:x2h!s>%9O1S5:!sV-9!s>%;!#5K~0Q!#Z/%!#5PN!#X5V>!w,$7O2S5!#Wf$!#X;&S5=!#6JBg01mnS5>g01nUS5?!sw-=O2S5@Q1M!$-V$3!#XX+5A!#6t'5A!#6tBS5B!s{$n!#s;'f!wB$CQ18f!+JX&S5D!#71-S5Ef0p+03<p+036!#H_~!#H_$i2M5cstr!#W#$Mi2N!s5$!tF%N!s+$!#7]A!uT+!}^%2Q18!#63%!uW$eQ1X!#58%p+02VO6g01o8S5F!s?,O1eQ4m!wB$!$/86b!{b%GQ4oQ!#4d$!#3>$!}e%51Q!}2+54Q55Q57Q58Q5:Q!{M~!{MZ5=!#=M+!#>AX5>Q!zk%!z`%2IO1O3S5H!#>T25AO8!z`EIQ10!#:v%1!$4m+!zj$!z[$JQ18f2!zj+!#>u+!zp-Lf0Q37!#5K73:O4O2O1S5MfBfbO!y|%!#?N~B212M!s+$!z{QQ5G!#kE$5G!zw,Y!zw-RO6Q5F!s:,!zr-[!#=y35N!zj~!zjY!s%+3uQ3vQ3wQ3x!s5$!#jy$UO2S5O!s:1TO2S5PQ3{O3O3Q3|O2!sc:SO2S5Q!s:1RO2!s7'z!si$S5RO3S5SO3S5T!st&!#k~&O3!|R'g020AS5UQ10Q!s+/!#l2$3O2S5Vf4g020_S5W!|6$O4f4!sL04O2S5Xf4Q!sG+S5YO4f1!sL0!{7$Z!sL/O4!#:DZ!#:[U!#:P%!#m;$?O2S5[!#kpG5[!#;0/O7!#<%X!tL/!$A&$!+_T'5\O1S5]O2S5^!taI^!ss,5\O2S5_!#<v'`!tq%!#5J]5_Q5>Q!#578S5a!#5:Bi2O4__x2!s4$Oi2P4__x3!s4$Pi2Q4__x4!s4$QQ!|4/!$4]$5JQ16f2f0O2S5b!#5t&f!zG$Q16f3!#=h$c!$/3$8f!$D1%!#5~&S5d!#6%-!s+$O!s+$P!s+$Qf0!$Ch13:O4S5e!$Dg1!s<%fQ5M!#3s1!s?%gf`fbO!ul%!#6Z~!#6Z\N!#6Z%N!#6Z+Z!#6Z,N!#6Z%Z!#6Z4]!#6Z4h!#6Z~!#6Zo5PQ5T!#69'!#5C&!#>m'!#5</!#43$f4Q!#4Y/!#4O$V!#4Jt!#GGD!~2,2cO2S5i!#3x`5iQ4CQ!#3X+!~x2!~#E!}w%!}o%!}g<2C!}V%!$J/,f2!}d$!}[&!}HF5eQ5gQ5MQ5f!|g~!|gi!$G$%5h!|g,\!|g-J!|g&\!|g5_!|g5j!|g~!|grO!|p,!s/&Q!#@6%!#@835S!#?S;!}22!}H2Xf2Q!#?I/V!#>a~!#>aA2HQ1>!#Tj$k!#='Hk!|~$!}lh!$+sO!#>;'!~>w!#Ka$3O2S5l!#<o$!~H+5b!~Y%1O2!~HLf!~H'e!~H~!~Hi!$<@%5j!~H,^!~H-F!~H&^!~H3p+02c!~7~!~7V5BQ!#X5&;p+035!#yn~!#yn,!w?W!v]$!#W{'c!wC,`!wC-B!wC&`p!#Wv9H!#Wv6m!w\~!w\WIQ!#Ty1H!#Ty6fDfa!#Tv~!#Tvcm!|7&m!wr,a!wr->!wr&a!wr5c!#;Y4n!#4%%!#li&!$Tt$S5o!#ld%5p!#]$~!#]$~!#]$&!#eO]!$g}$O2S5qQ!$>iYP!#zJ'!#P4-!#F1[!#^[11A!#f=1r!#v$G!ya%!uT%f0!#OP$!tz&!#9`$!#^n&!x{&s!#{p2c!|G3f_!#59~!#59aQ5n!|A&n!uI&eQ1b!|A-:O6g021=S5t!s?,!|F-!'&\/!|I+uO1!|K3}O2O2!|H'vQ5uQ4GQ4G!#r-%1d!#6k$1Q1e!$Y$&!tq'1ef1O!,68&!s2$!st&S5wi2R2E9!wD$R!%B=+!ss$b!%KM$4H!st$!|d0p!|R$!|=2!#Cu%!|B,!#C<[5q!#C+Hq!#fO3d!#fO$x!{~-!zp9!v<-!}@'!v=$!$rL%!v>%f!$B=$9i2S6__sat!$C?$Si2T!s6%!sF%T!s<%!w7/!vT%!w8&!s3$!sy&eS5!$]D$R!w26g022FS5z!w7~!w7:!#4+H5!#3'$!v|P7O2Q3e!vj,!vJ%!vV<!us$!vV'5z!vV/{!vV%n011200002010!|q$7O!w^%!vk'!}0&6!}0$2fS5|!s?,!}0,33!#oy~!#oy~!#oy,4E!#vRM!#7F+2T!#7A,Z!#Ih$D!$3y@:O4S5}fH!#72~!#72b!$il$8Q33!#@M+g!y$-2!#@M%g!#7,4j!#7&4~!y6~!y6Up-!#T}:QQ5R!#^fC!#TT8!s<&2!#^o+!#Td,O4!s41!#ACXg023oS60!sB7f4O6!#?}A!#Tn&5]O1O2S61Q4C!$7,+S62!#j?E!#`S^61!#BA4!#xlF!#T?$i2U4__p!$Xz$U!x1,15f2Q4J!#AH+6f1!#T;%!#xu6!#T-,Uf0!}w%Q5}O2S63Q5}!z|2!}a$64fHf]O!th%!#Ao~!#Ao\~!#Ao%~!}c,i!}c,1n!}c&i!}c5l!}c465!}c~!}cX!x[-!#iQ7S!}ia3!}i,3!}i03!sO;V!sO1!#_u]!~':5O6Q!}F~!}F%!~o+2HQ5\O1!~t%6!#Lv5!uIg6!#4NB66!#3'@!#`FSUi2V4__p!#I`$VS67!yb315f3!#3B3!$~P&f6Q16f4!s6+Q5lQ18f!#;V&!#3a1!#`o<U!s+$VS68!#3v$17Q64O2S69Q63Q64Q5}!}=23:O4fHf\f]O!$eY$!#3{~!#3{[65!#3{$65!#3{+k!#3{,j!#3{%k!#3{4n!#3{4:!#Dp~!#DpT67Q!wv$!wk0n!wk6[!wk~!wkg:!wk&:!wk,m!wk-f!wk&m!wk5p!wk5;!wk~!wkkp!wk6Z!wk~!wkg;!wk&;!wk,o!wk-b!wk&o!wk5r!wk5<!wk~!wkkr!wk6Y!wk~!wkg<!wk&<!wk,q!wk-^!wk&qp!#]-6t!wn5=O1Q5vQ6=!#\k0sp!#\k25wi2W3E16pB112W!#\I+!sQ$!#\I0!#X`%W!sI7!#X[%!#US%W!#US31[!#US+s!uP-ZO6Q5|!s:,!uP-v!uM5>Q5v!z=m!z1/!zI/!z=8`!z=$f!#hZ{!#B5I!#gx$a!#gxt!#[s+!#WEI!$,\%Q!%LU+!#gY'}!#@R/!#WM%v!}M4X!#WJ~!#WJb6>!}I&>!#]p&Q1u!zw-V!zw&u!zw5x!zw5?!#]Z~!#]Z~!#]Z-!#npj2e!#np/!$V+N6@!z<-8f0!%Ps&!$Uw16Af!wN3!z0$W!z0~!z0e?!z0&?!#8S+w!z0-!$Ms&w!z05z!z05B!#=@~!#=@U@Q!w[%z!w[4V!w[~!w[eB!w[&B!w[,y!w[-!$Bt&y!#=07|!w^5C!#=0%C!#=00{!#=07X3E2!{:%X!#=0+{!#=0;X!sI7!#=00X!#=04K!#=0+{!uP-J!#57%{!uP5~!uM5DQ!#~d~!#~d~!#~d+5r!#49+!#|3G5oQ!#{^4~!{G4U!{G~!{Ge!-1]%6D!#{^+}!xu-FO6Q5t!s:,!xu,!%a41!xu$E!#3|~!#3|\!ty1!w[$T!w[~!w[eE!w[&E!#3|'20!w[-!$6J%!s:+!w[-3!w[5F!#?c~!#?c~!#?cg!#G\+o!#G\6!#w5K!#Fn'oO!#w-7!w@1!yz$S!yz~!yzeF!yz&F!yz,2!yf&f}!yw&2!yw55!yw5G!$Aq~!$Aq[!ty2!wX$R!wX~!wXe!$j|%6!$j|+24!wX'y!wX&4!wX57!wX5H!wX~!wX_7!wX4Q!wX~!wXeH!wX&H!wX,6!wX'u!wX&6!wX/!w9~!w9Y1Ip+039O1p+032!w3~!w3d!tx$!vg$!$2v$!s5'!wA+5F!sJ-!{e,9!{e5I!#;8~!#;8~!#;8qs!#;8hs!#;899!~+4P!~+~!~+eI!~+&I!~+,8!~+'q!~+&8!yw,g024SQ1KQ4qQ1K!%5E$f0Q1VO3i2Y1n!vK$Yf7Q4rf1O6!%6^%4rg024oO3S6JeQ6Jeg026<Q4p!%9|+fmf6O4Q2BQ31g027^!%:?,3!{>+>!{>5KQ!$Mb~!$Mb~!$MbC!#\5H!{>&E!{>8!#NrG2F!#Nr4!w11!{/$M!{/~!{/e!&;l%6K!#Nr'2=!yr'i!#No$!s7+!#6$,@!yh5L!yh~!yh~!yhj!#6$+y!yh]!#6$-!&-n$!yw5@!yw4L!yw~!yweL!yw&L!yw,?!yw'h!yw&?!#6$/8g!%E6+!%Fb'a!$1m$MQ1WO3S6N!%E'+6MO1S6OQ1CO3!%E$B6MQ6!%fI&6OO!%Fb-!zy~!zyW!%Vjw1C!zZ+S6P!z[+6P!z[HJ!%QH$!w-$!s3%1!s3$!z`2!$cW%!x#&39O1O2O1!%c4~!%c4/!zdNO4Q6NeQ6NeOQi2Z2S!sb%Zi2[2HL!s2$[i2\:vw_alloc_!#=>$\i2]:vw_sched3!$6u$]i2^8vw_nbits!s8$^i2_7vw_!s7+_i2`4vw_h!s4$`i2a8!%qd&!s8$ai2b7vw_liv!&;m$bi2c6vw_rng!s6$ci2d9vw_digest!s9$di2e>vw_out_writt!sr&ei2f<!s>&byte!tP%fi2g=!uC+bas!t6%gi2h9vw_n_fail!s9$hi2i!uE$_chk!s8$ii2j:vw_last_rc!s:$ji2k!s_%skip!s9$ki2l;!s9$liberr!s;$li2m7!s;$o!ss%mi2n8vw_step!ti%ni2o9vw_budge!uR%oi2p;!sK&_ma!&6e$pi2q:vw_repea!vw&qi2r6vw_cu!t=%ri2s:vw_cfg!v{+si2t;vw_pro!s;,ti2u!s_$f!w#%ui2v7!sK&!s7$vfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4!-q4'Kn30!%Xa%001K112v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]!z@$w3E29!ts$wi2x3E!$>W%x!&:C$!%Z0'0012!s/&!sF$Ki2y3E!~5&y!sSEz3E26!s3$z!sSE{3E25!s3${!sSE|3E2!%7p$|!sS+1!sS;}3E2!%8S$}!sSE~3E2!}L%~!sSD303E21pB0130!sSC!s+$X!syE13E1!wa$31!sSE23E1!x%$32!sSE33E1!x%$33!t{HW!syE43E1!wz$34!sSE53E1!wz$35!sSE63E1!wz$36!sSE73E1!wz$37!sSE83E1!wz%8!sSE93E1!s3$39!vRHR!syE:2E!wy%:!sRE;2E!wx%;!sRE<2E!|z$3<!sRE=2E!w}%=!sRE>2E!w|%>!sRE?2E!w{%?!sRE@2E!wz%@!sREA2E!wy%A!sR=i3B2SL!sL$Bi3C2AR!s2$Ci3D2C!s>%Di3E2P!s2%Ei3F2C!sJ%Fi3G2P!s2%Gi3H1W!s1$Hi3I1!s<%Ii3J1c!s1$Ji3K1d!s1$Ki3L3CFG!s3$Li3M3PAY!s3$Mo").
Qed.
End VmRelWf.

(** (11-15 D17b/DP/Sp/PA_fr_lib.v arena_chain_blocks_of) *)
Lemma arena_chain_blocks_of : forall m head (d : DS) LA, arena_chain psegs m head (d_arena d) LA -> arena_blocks_of d LA.
Proof.
  intros m head d LA. unfold arena_blocks_of. generalize (d_arena d) as ar. intros ar. revert head LA.
  induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH; cbn in CH |- *; try contradiction; [reflexivity|].
  destruct CH as (-> & _ & _ & _ & _ & next & _ & CH'). f_equal. eapply IH. exact CH'.
Qed.

(** the arm's scratch bands back at the end (11-15 D17b/DP/Sp/P_dresetO.v:297-305, the HB4 / pscratch_W17 step, over the
    r2 UBSan bands): the four untouched bands from the entry memory, the S band from the hn word (written by want_def) and its
    untouched rest *)
Lemma pscratch_close {rc : runConstT} : forall F (m m2 mX : mem) scr sc2 sc3 h2 loc w,
  pactx_ok F -> rw_cells psegs m (ac_sp F) [CB 48 scr] -> rw_cells psegs m (ac_sp F + 64) [CB 32 sc2] ->
  rw_cells psegs m (ac_sp F + 144) [CB 8 sc3] -> rw_cells psegs m (ac_sp F + 1152) [CB 56 loc] ->
  rw_cells psegs m2 (ac_sp F + 272) [CB 232 h2] -> rw_cells psegs m2 (ac_sp F + 264) [C8 w] ->
  presP F (hnWinO_r2 F (ac_sp F + 264)) m mX -> presP F (winVP F) m2 mX -> pscratch F mX.
Proof.
  ltac2:(KReplay.run1z (kr_t_U_A13_proof ()) [] "#'%/p%1p%2p%3p%4p%5p%6p%7p'2p'3g029Rg02:_g00B;S10g00B^S11g00;0S12Q!s%1g00;US13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g02<0Q10Q11Q15!sY%;O1pB1000S1<Q!s%$g01_QS1=Q1;O1S1>Q!s%0!sk$RS1?f:f9O2g02=dS1@g02>jS1Af9g02@2S1Bf:O1g01YSS1Cg02AAS1Dg02BFS1Eg00DKS1FQ!s%~!s%Tg00DjS1G!v6%HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1!s$QS1O!sIEPf6O2g01_1S1QQ1DO1O3O4Q1@Q1Af:g02CKS1RQ1Bf;O1g00:RS1SQ!xP%TO2Q1CQ1DQ1EQ1Of6O2Q!sk5;Q!sf%<O1Q1S!y_11JDS1UQ!y[%VO1S1W!tg'XO1S1Y!t00N!t0:<!t0&=!t03X!u^,Z!sp0!wW;P!v?5[f5!tC@>!uM4Q1U!{Q&!sl,\!tMH!s%~!s%~!s%~!s%~!s%~!s%T[!z53!s$~!s$~!s$~!s$bS1]f7!}}8=!}}&?!}}3UQ16!sg/^!}x'g02ChS1_f6O1!sw/g02DmS1`f@g02F<S1af@!t'&@O1Q1^O2O2f?f=O4Q1`fAg02GcS1bfAO1f?f>O4f8Q1?fCfBO2g008DS1cg00@bS1dg0000S1eg02I2S1fQ1BfC!u%&6O1S1g!sZ$9;S1hO3Q!s_$8_S1ig02IRS1jfDO1g02JXS1kfCO1O2Q1cQ1i!tp$!s8$g02KgS1lO2!t'&!sI0B!sI&M<S1mO2g02NPS1n!sN1!s5$g00:5S1o!vm'!#>f%p!s6$U!s%-!sB,q!w''rO1S1sO2S1t!t2$O_S1ug02P6S1vg02QDS1w!tX&RTS1x!tN$3O2!s$%g02ScS1yfDfAO2f0Q1dQ1eQ!vM%EO1Q1gO2Q!v@&!u$$jfGO1Q1kfF!v14FO1Q!v+'!sD3!s8$Q1mO2Q1n!sD1!s5$Q1tO2Q1uQ1vQ1w!s8%x!sN$!tz+!tP,H!tP%G!tP4G!tP-!sD3!s8$!tP+!sD0!s5$!tP2!s8$x!sN$!tP&Q1yfHfE!vE%!tV$J!tV%I!tV4J!tV-J!tV4J!tV-!sD0!s5$!tV2!s8$x!sN$3!u~1!t8$K!t8-K!t84K!t8-!sD0!s5$!t82!s8$x!sN$3!uf'LfI!uf+!t>$M!t>-M!t>4N!t>-N!t>1N!t>4!s8$x!sN$3!uN2BfO!sp-O!sp1O!sp4!s8$x!sN$3!u-%PfM!u-/BfQ!sv-Q!sv1R!sv4!s8$xfR!sv'!sP'S!sP4!s8$xfSO1O3Q1yfTfQ!tF+nfU!sV4V!sV%V!sV%e!s%$iQ1BfYO1f1O2S1zg01JiS1{!u2%f2!s=%|!u>&ZO!#5o$S1}!vP2!s@$ZO2f!vi$iQ!sY1!#7O1!s%%W!#8B2~!|z'S20!tj$cQ1if4f0!#6&$YS21f0Q1Rf4f!zK&S22Q1af]!t:&]!tm'23f1O3S24Q1{Q1bf^!te%cg02U5S25!#3o&!s\$^!s\+6Q1hO3O1!uP&26!s]$21f2Q1RQ26!u?$5O1S27O!#4q+UNS28f0Q1bf_f3!s9%kS29fa!sp+!#EG2!s%\U!s%:!sA>!s%5!#7l$2:!w>&2;!wO1!s;%<!s;5!s$SS2=Q1jfa!{W%i!s2&!v'~!v'&UQ!u4i>!xO%1VdS2?Q1pQ1sO2S2@Q21Q1hQ1pO2S2A!uP$h!sB$!s?'tO2!#S7%2B!s/'C!sN'!s\$Dg01WLS2Eg01WhS2F!t,%f1O3pB0000i202HapB0120S2GQ2DQ2E!si'tO2S2H!t$%pB1!sI$Ig02W9S2JQ1BfcO!#<&&!sW%!s8$!s5,gO2S2K!s4'fQ1Bfe!sX&S2LO2S2M!t'+000g02WjS2NQ1Bfd!t$'!|S,g!|D$S2OO1S2P!s<'!sy&Rg02XKS2QQ1gg02XhS2R!t>1SO2Q2LO2O3!t<+YES2T!sL/!vw'!sW$U!|c'!u2'f!sr+V!sQ%2V!s6$O2S2W!s{,lS2X!sU/!s{$!u3$2S2YQ1c!s7'!s{$g!s{+Z!vW%2Z!sQ$!xI'g02ZSS2[!sR/Q2O!uu&!u[%h!sj+\!vB$!s`+[9S2]!sH/!s`,!tL%i!s`+^!s5&!sd/_S2_g02\;S2`!sT1aeQ2af4g01UeS2bg01XLS2cg01Y2S2d!vc'O2Q2UeS2eO1S2f!vn3j!su+!vD&2g!vn+hf1Q2EQ2Df:f0f1O2i211!zf%1S2i!zf$H!zR$1S2jf;Q2bQ2cQ!tI&p!tI%AeS2kO1S2lQ2BQ!yo%n!v$+!yY-o!yY$Q!yT$!vr&o!tk+mO2!u#&!s:,n!y^,Q!yY%!sB'Q!yN5p!s]+o!u^&o!u^&!sh'X!sM/Q!y;5q!sh+p!y;&p!y;0Q!y6%q!y6:r!s>'!y3,Q!y-%r!y-:s!t?+q!s5&!s_,R!sG1r!s\,t!s;+sQ1ef5Q!xg%t!v/+f0!uw$f0!xV+up-0!s%%!#>g&!s%5Cg01Z3S2vg01Z_S2wg01[KS2xQ1eg01]\S2y!sO$LO2Q!s<$Q!s7&KO2S2z!s4'IO2S2{O3O3g01^ES2|O2Q1CQ2vQ2w!s_1M!sp3JO2S2}Q!se%Q!s`%QQ2vO1O3O3S2~Q1=!s5$g020AS3!uE$!s+-g01`1S31Q1ef7O2f4g020_S32Q1eO1O4f2Q!sC%5O2O4f1!sb/!s@&8O2f8Q!sX,3!s>&6O2O4O4S33g01`OS34!sH$g01`mS35g01aQS36!s;'b<S37g01b[S38Q38g01c;S39Q35Q!sL&Q37Q!sB$Q39g02]G!s?91c[S3:!sB:d?S3;!uo%f4S3<!vd$gO2S3=g01eMS3>Q!s<&hO2S3?O4g01fWS3@O7O6S3Ag01g7S3BQ38O1Q!t79Q!t2'djS3C!st$4O2S3DQ3>g02]kS3E!sG$2^NS3F!vk$=Q!sP&VO2O3!s3'3O2S3GO3O4Q!tP$8S3HQ!tK+!v9:1gYS3I!tg9!t~>!uo&2=O2g01h=S3J!tU'!#R[%2S3K!tX&g023oS3L!su7f:O6O7S3M!txBQ!tsXE!s+$D!wm'!#B,,!#CQ+S3NO2O3S3OQ!u;,5O2S3P!u6&!t3BPg01mnS3Q!t>'O!t>61U!s2-q!tF%R!#A{/3SO2!x',7!v-x!wh+!#FZ'3TO2S3U!uq$!ufKQ!ua,U!sz&2:!vb%V!u6Kg02_1S3W!u;VV!t{$!xI2^O2S3XO3S3Y!u<+!yHfZO2S3ZO3!tA$U!t$+!{19;O6!x$H!tOF!wo%U!|Y+[!yi7!s%88O!#Hr83\!#32$JQ3D!u>+!tw_K!sr$[!srhGQ3>Q3?!sr4!w-9<O6O8!s$'S3]!s/%g01hd!sV,9O2S3^g01iFf0f2Q2bg01j8S3_g01jXS3`O2Q1dQ!s6$k8f0f2O2Q3`O3dg01k!#?0$hf1O3O4S3ai224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<i2=4__p!t>%=i2>4__p!t>%>i2?4__p!t>%?!#@<D2OQ28!#NK%3b!#B3$f4!#E4'f8O2f1!#Dl+S3c!#U\&=f2O2f!w@$d!#XB'f5Q3NO2S3ef8!#Ar$8Q1RQ3eQ3SO!#^g,f7f9!sF%9Q1Rf7f8!sD'!#YY&8!sG$1Rf7!#hB%!t2,7!#YI$8O2f=O!#YO&Rf7Q3\!s=%!t/%!s/$!uF$7Q1hO3fB!#N|-!s+5S3f!sA8125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?f0Q28!tq&OfN!uK$Q1BfwO1Q!#Zz$!sC$jfxO1Q2>O2f3fKfNfO!sK+k!s,%!sH$f2f8fFfGfJfLfYf]faOCi2@7__arith!zO$@i2A2H7!s2$Ai2B1r!s1$Bi2C1q!s1$Ci2D3H10!s3$Di2E2H9!s2$Ei2F2H8!s2$F!sg'G2H6!s2$Gi2H7__sat5!sa%Hi2I!s7%4!sf%Ii2J2z!tU%Ji2K2H!sO%KQ28ei2L2H5!s6$Li2M2H4!s2$Mi2N2H3!s2$Ni2O2H1!s2$O!s`%i2P1H!s1$Pi2Q!t<&!tp%Q!tB%!tY'R5ATOPR!s5$Ri2S1X!{l$Sf0O1Q1cQ!#]w1_O!#]w%3g!#]w03gf3!z[%3!z{$gQ!#]o+!sn6`!sn+h!sn2hf4!sn%!|_$3h!sn+Q28f0!sn3b!sn+i!sn1!sE%c!sE+jf7!s}%7!s}$j!s}-9!#Ur$!}X&Q1jfe!#\U,e!yx&O2Q2@Q2CQ2GQ2IQ!#Xk$!#T\'!#Xk'g!sa$!#X`'2!tK$k!|+/!#Q[%!#T]+!#Q[,iO!#Q[3!#T?&O2!ss$!#QI1!sD'Q2UQ2h!sA'XQ!#T%,!#Pz5k!sA&S3l!u2%3l!#Pz6!sM'!#Pz2l!se+m!#P}4lO!#P}8m!s[+n!s5&!s_,_Q!#V{$!sJ,oeQ3oQ!#VN4!#U1&S3p!x=$Q3p!#Pv&3q!#VN%iQ2jQ!#Uf-r!w17s!w10rO2Q2q!v}4s!v}-!tX+2!#`,%2s!tI&!w=0t!w==u!u3+r!w=&r!w=7u!w=:v!s>'!w:4v!w::w!sX+!s2$!#U61!sD,!sV'x!s8-2tQ!#ThF!#Rt+Q33Q!#QN%!#@r;!#N,BQ!#LUyY!#I5ZY!#O-&7O2S3sO3S3t!#I85!#B@%Q3^Q3apB2122!s+$!#7G$!#@I$!#@A$!#@9$!#@1$!#@%$9!#@K$!#@C$!#@;$!#@3$!#@'$!#?{J3cQ!#?:0!#5N$u!#?:0u!#5N+!#=P~!#=P$SfR!#=P'{O!#=P1|!#=P+OfRfS!sK+k!s,%!sH$!#=P'NfPf]fafeOC!vq$@!s+$A!s+$B!s+$!s>%D!s+$E!s+$F!sJ-G!#;6$!#;B,J!s+$KQ28e!s0$L!s+$M!s+$N!s+$!#<:%!s+$P!s+$!#<&/!s+$R!#;t$i2T2_H!s2$Tf1f0O2n20110!s#$12!s/&!sF$Pf0O1!sD-2!s/$!s'$!sF%Q25Q24O1S3ve!s8$!s>%1i2U3HN'!s3$Ui2V2HA!s2$Vi2W1n!s1$Wi2X1!s<%X!y0'zQ!#uX$22Q3v!xT-1!xf4W!s+$Xg02_US3wg02`0S3x!$B%&@Q1AfVQ!#x1$!$:0,Pf0O!$0,/i2Y3scr!tU$YS3y!#>?$!so5R!sr+TO2S3z!$>O/!sz4Z3sc!#H~$ZS3{O2S3|!s}CYO2S3}!$>D/!s}4[3sc!#Io$[S3~O2S40!s}C^O2S41!$=&E]!#Pr2!tM1S42O4i2\2hl!tO$\O2S43!tI@ZO2S44!tI-[!uH5]3loc!sw$]S45O2S46O2S47O2S48O2g02`JS49Q1>Q3yfTg02`dS4:fXQ1afX!t<&X!u_+;O2S4<fWfU!s>+!xi-T!uG1=fMfGQ29!t|%!#B0,Y!#B0,Y!#B0'S4>!#B35[!#9|%S4?!#B6+[!#B60!#:N$]!sP+@!#<2&!s+%S4A!#>:%\!sI+B!#>=/!sa$!#BH0!st'O2Q4@!#N},4C!#>L%!t=,D!#lq5^!sD+EO2S4FQ21Q4E!#>a/S4G!#>d%!sS,H!#>g5_!sD+I!vT%4I!#>g/S4J!#>j%!sP,K!#>m2`!sA+L!#>p,S4M!#>s%!sF,N!#>v2a!sA+O!s5&!se,P!#C5+!sM,QeS4RQ4Q!#C85b!sK+SO2S4T!v5$S!v5&S4U!#C;:!#w0'4V!x#0g!x#5g!x#,2Z!x#/W!x#&!#w#'4X!x#6!#vY'4Y!#C_$4Y!w|2Z!w|&!sP,[!w|02^!wm%2^!wm2\!wm&!#vT'4]!wm3!#ux'4^!wm0_!wm&!sF,`!sa,3lQ!#Hn$!sV,a!sv&!#IR'4b!x?,!#I$'4cQ!#Cb&!sD$!#oF$!#CI+1Q1ef1O2S4d!#CS+!#]0BJQ3G!#B9'!#A8>!tA$if0f0!vA$125f0Q!#vW$O1S4!#<w$!#=ql1i!z?+!s,$O2!#>%_S4f!#51&!#4f2!$'Y$TO2S4gQ!$'N+TO!$#U'o!sH,h!y6,i!s/'j!$&t%!$'D%T!$'D+!#>A$S4k!$'>/4hO2S4l!#=T,0S4m!#6?%!#4V+n!#6?+]!#6?04IO2S4o!#630p!}2&!#4L+q!}20_!}25_!}2,4I!}2/r!}2&!#4P+s!}26!#43+tO2S4u!}5$t!}52v!}5&!sS,w!}504O!#5|%O!}52x!}5&!#4W+y!}53!#4M+z!}50{!}5&!sF,|!#5|2!$/@&S4}!s5&!se,~!#5|+!sM+50eS51Q50!#5|5!$/2&S52!yJ%52!u{&S53!#5y+DQ!xb$121S54Q2lQ4if4!$%{%?!$%{$!#D[$S55Q2jf@Q2kO1S56!#6V+!~~+57!xJ0l!xJ/3mO2Q4c!x>-58!x>&!#3Q'59!x>03n!#T?%n!x+15:!x+&!#U3'5;!x+03!$$~%3!$$~0S5<!x+&!#UJ'5=!x+-!#Vy-S5>!wu&!$'E'5?!sR-oQ!$&Z$!sV,@!xm&!$'>'5A!sP$p!#5u0!s%+CQ2vg02bI!#~q&}!#~z0FQ1!$Go$!s6&GO2S5B!$#/$!$#^%g02c5!s-&^!sK$gO2Q5BO3!sF'1\4S5C!s1&]!$%0%>!#oI&5DQ2z!sS'!tO-{Q!sZ$Q5D!tK'HO2O3!s$'Q2|!#N4$!$$Y&S5E!#8>+!$#h-!$#\$!$$4'4!$$40!s:$3O2f4!$$-+O4S5F!#UKC!s=:AQ!#~6F!#oa&!#T=$!#}t'UO3Q3K!#}a-5G!#pp`!#sW$qO2S5HQ3Jg01nUS5I!sB$!#s`$pO2S5JQ11Q1r!#H;$!tJ$S5K!#u#fG!#to<UQ!#{P0O1S5L!#t[&5H!tV+M!#t^c!#sj,S5N!wgJ!u6=3T!u#,OO2O3S5P!u&$!vu$5JQ19O3S5Q!x4+!#Y=XQ!}a/!#qG'!#4}+f4!$J'$!~],RQ1if3!$@L$5SQ!#WU$2Q5LO2f4O2S5T!sk&4Q1hO3S5U!sJ&4Q5OO2Q!#=Z+!s+8!#Y:7f0f3Q1nft!|r$!#a`$f8fNfRf^O8S5V!u[$!#A4Si2^!#mu%!vJ%^i2_!s7&!#m%$_!s+$!#AJ$!#A\:R!#9z&!uT+!#A`^!t@%^!s+$R!t-,XO1g01S`S5Wg02dGS5XQ4=!y6$!tB&!#D<$XO1Q5WQ1PO1Q!#BQ;4?Q4AQ4BQ4CQ4DQ4GQ4HQ4JQ4KQ4MQ4NQ4PQ!#KY'!#K+64VQ4WQ4XQ4ZQ4[Q4\Q4]Q4_Q4`Q4aQ!#Gc$!#GTA!#GJ-!$'-U!{r%!|M,XO3S5!$&{fGQ3ZO3S5Z!#Hi1!t[O!~&%~!}k%!$$R&!#c{$!#IXC!#z,&0!ye$S5\!s3%1^O2S5]O!#z4,0!#Wy$5^!#Wm$iQ!sR+~O2S5_O2!#>O%125Q!#J>t{!z[,b!{c&S5`Q3iO!$VP0bO!#Yr%5a!s5&!t|&`!sG/!u%$b!u%%!#K/_O4!ve$!tO%!$X`$!$AK+!#[S'5WQ5X!#Z'/U!#[Q/!|f$!#Rs$5Q1afZQ1}f!s?$S5c!#4Y,1eO;O4Q3wQ3|Q48Q!#[a%{fSQ4:fXQ!#[C&!#[^+TO2S5d!#`=/S!#[N/5efL!#[N+!}p~!}pg!#R<E!{|2T!{|%f!#RRO!{>&!vZ$g!{:~!#RR+!zX,!tC$!#7{aRS5i!x@;gQ4jQ4kQ4mQ4nQ4pQ4qQ4rQ4sQ4vQ4wQ4xQ4yQ4{Q4|Q4~Q!#Ls'!#LI,!#L=055Q2jQ!#K}$57Q58Q59Q5:Q5;Q5<Q5=Q5>Q5?Q5@Q!#I-@!#Fi,!#F#D!#DpD!#CpD!#BbD!#B5P5f!#B5,7O1S5j!z;%kQ3JQ!#App5RQ5SQ5TQ!#@|&!#A#$1TO2Q5j!#A+YQ!#@fZ!s+$!#?&$!#@PI!#@S'!u$1!#@Xr5d!#6y%5e!#@J1!s@%1OO1Q!|:=!#@F~!#@F~!#@F,!z:%!#@8_!#@&$!#6A,!t?F!#?lXQ5g!xz$S5lQ!#?c,5^Q5!$1/%5lQ!#?P~!#?P/5h!t[&m!#?L-5aQ5h!t[&mQ!#?&s3z!#>~/3z!#>z3O!#r#0!#>z,!#>i940Q47!#>i&~fR!#>i:YO2S5n!#w%/R!#>i0ofK!#>i~!#>i~!#>iEY!#7T$p!#>iV!vZ$q!#>i~!#>i5!tC$r!#>ics!#>i~!#>i~!#>i~!#>i~eQ5pQ3sO3S5t!#>Y~!#>Y0YO2Q27!#>Y~!#>Yr!u$0!#>Ysn!#>Y&o!#>Y2!s@$1NO1S5uQ!|,=!#>\~!#>\~!#>\,t!#>\kp!#>\Ht!#>\_q!$=2$5v!#>\2q!#=#%v!#>\~!#>\1r!t[&w!#>\2!$Cw%5w!#>\u}!#>\0}!#>\3N!#U50!#>\E3Q46!#>Q$1bfXO1fVfUQ4;!sz'_!%3o$!#>C+xfHfF!#>C~!#>C~!#>C3!{c-!#>,G5]!#={~!#={&3i!yKb!#=i~!#=i~!#=i~!#=i~eQ5Y!#=i%y!#=i~!#=i0^!#=i~!#=iw^!#=i~4;!#=i&x!#=i-Q!#6='41f0O2S5z!#6@'41Q5u!#5w%1bfZf1O2S5{Q29!$?4$!s]$!$@e$\!$@e,\!$@e+5|g01S9S5}!#hU/\!ud&S5~f3O2S60!$^n'5~!tB$S61O2S6!$^r%!sF127O2S63!t/$64g02ePS65Q60Q62!sQ21ef0i2`1x!yN$`Q27O1S66O2S67O2g02f9S68Q60O1g01T@S69!yl&21!sc$!s^'1!s=&68Q21!$LG$O1i2a1y!sH$!%0{$`S6:f3f3Q2b!$#J%S6;Q61Q67g02fWS6<!zx0!s%&R!t8/!s1:R!te'b!$&W$g=!s7%g02g`Q1R!ta&4O2i2b1m!s]$b!s+$WS6=!vt$~!sc%Q5~O2Q5uQ66g02hDS6>g00A<S6?!tb,5WQ5W!tZ:6?!so'Wf0O!$0w&`S6@Q1NQ27!sD&27O2O<OBO<O6f2O4Q64!$Fa5!$5k&!y2$h!s8&!$7E/OO2S6A!}j/!$1v%!$5[&!$1s/aO!$7?3!$5J'6BO2!sv$O!$]r0!sG'Q2UQ4U!sA'XQ!$5K,!$6d0}!t~%4}!$]K6!%=}'!$6^1!%=;'!$]K3d!sX5LQ!%<W$!sP,!$6C&e!uD+CeQ6CQ2fQ2W!$Di:j!vA7k!vA/4bO2Q3l!v24!$cx+!$50,4cO!$DE$c!sB$!uo,!vJ$l!vJ73n!vJ%3n!vJ7m!vJ:!$5?'6D!vM5n!s[5nQ!$Ar%!sP+m!s>$oQ1!$`N:!$Cv2!$2^,4d!$2Y'2O2!%3u$!$2G&S6E!$2EC!#JF9!$z@84O6S6F!#<2AUQ3QQ!$_V7!tQQ!t3@!%-S$!%$HB5O6O!$|eC6O6O8S6G!#=pM!$`s@cf2Q21!$/0$5]!#8P%H!#:7$!#|q&1Q3N!$/E$f4O2f6!xy%S6I!#>$9!$`<521fJ!#=&+sO!sy%!$yt%!#:]+sO!#:]$fJO2fJ!s8&fFfHO!$v5$!$_z~!$_zIi2c3Ha!$v=$c!s+$!$`/%Q25Q5{O1S6J!$_;/!w,%Q!#><1!#MV-_fPO1!#MS76J!w%-1eO;!$ZP%UQ4;Q5xO4Q4:fYQ1bfYO1fW!$Zh0\O2S6K!#Nc,]!#e/16LfJ!#e/$ZO!#?[0Z!#?[,Z!#?[+6M!#9_5!$XM&!#9_+\!#9_&4F!#9T5]!#696^O!#9T3!$J@&O2Q4E!#6E3^!#6E04oQ21Q4I!#6=6_!#6=64t!#9a%t!#6=6`!#5`36B!#6-4a!sL44SQ!$+'%!#9U3!$I\'6NeQ6N!$Ho/4}!#8M%}!u6&S6O!#9p:g!v]7h!v]0\O2Q4Y!vQ4h!vQ13kQ21Q2^!vQ7i!vQ72!xS&2g!vQ7j!v'5b!vQ5!$x>44cQ!#;%$!sP+3mQ1eQ3nQ!#k:|!|%$PO3S6Q!#k=V!se$R!#T@&!$9I$pO1O!$;T$!#THrcO!#kE&!s0$\O2!#TTeZO1Q!~,2!#TT-!~9%!$TS'6S!~<,^!~<+u!~</S6T!z`&!$T='6U!zc0`!zc/4LO2!};$!$Ah'6V!zf&!$T2'6W!zi&6A!|+$O!zi0S6X!zl&!#E^+Y!~B1S!~B&S!$O]06Z!zr&!}J,[!#A_2!%\B+!$Oi+6\!{+&!$Sv'6!$_R,52Q!#EI$!sV,^!~],!$T+'6_eS6`Q6_!~`&2M!}=$L!~X+a!#XAE!w/%!#DF+!w+-mO!#6H3!$Ru'6bO2Q3!%V44!#D\+UQ3q!~h0!#DB+!~h/!#ER%2!#ER7!%W&+!v9+A!~h5p!sL42pQ!%V<$!sP,RQ!%VN-1!$Xe&!%VH+!#Zr~!#Zr~!#Zr?6Q!%KC;2:O1S6c!$Ne,6dO2S6e!$Nh%!#[F~!#[F'\O2Q6d!$Kjau!$Kj&uO1f8fOfSf_O!%8N$!#[a~!#[a-eO!#A\&f!uF,!#[dr6K!#Cs%6L!#[d8!tZ%Z!tZ+gf0O2S6h!#D]'6gQ5WQ1]O1S6iO!#[{'[f1O2S6jQ29!#B2$!#CF,]!#CF,]!%8l+!#[s1]!tB+k!#YI$l!#[$'6kQ6iO2S6mO2S6!~M$cQ!sF2d!tZ%S6oQ65Q6lQ6n!sI2!#X&-dO1S6pO2S6qO2Q68Q6lO1Q!#[\<!#[7%6;Q6mQ6qQ!#[$^6=!u#$k!#Y7%6kO2Q6iQ6pQ6>Q!#Z<K@Q1]Q6d!sk'd!#Y|2o!#GC5!#Dw'!#<,'`!#<,'T!|=/!#7y%a!#7y6b!#7y-4zO2Q4S!#7j3!#YG+UQ6O!#7j/c!#7j65!#N7%52!#7j6!#Y05S!#7j4e!sL5VQ!$vW$!#G#4!$vl'6reQ6r!#G#/2ZO!%:N$Z!#;M%!#F|4!#lTQ!#W=B!#Vl[!#VQI!#EG$!s+%DQ6PO3Q6e!%[a6!#Tzy6R!}W+Q!#TW\tO!#TW9t!#3A%!#TW+t!#TW~!#TWV!s+$!#TP36jO1S6s!#TP6!#6q3!#{$/]!$Q716t!#TV-s!w$-!#TV,VQ6KQ6LO4g02hi!s;&WQ1}g02iDS6u!t+$!#U\&QO!#{8-6vQ6t!&=b$c!s`&!%/a&[O!#lT%6w!sd,R!sd1x!&>C'!s\$6w!#9}&!#nc&!uQ/!%0206yO4!~n+!tK+WQ1}Q6v!s}+W!t[$!#~I&6v!s}&6tO4O2!tI+6wQ!u\%6xQ6yO3O4!s~%S6zg02ia!t$-Q6tO5O3Q6z!#on&5|!#6Q/6SQ6TQ6UQ6VQ6WQ6XQ6YQ6ZQ6[Q6\Q6]Q6^Q!#H%'!#Gn,!#SH1i!#6b6j!#6b/^O2Q2g!#6b3!#RB+!$tD-l!#4j$3l!#4j%!#6z/k!#6z64c!#K_%c!#6z6!%Ke46!#SP5!#f`43pQ!#I#$!sP+6DQ!#fC%!#SPe6QQ3>Q5y!#S7L!u2%RQ6H!t`$!#S1'r!#S1v!t;%fQ!#Cd0!#xG&O3!#S8`!y>&!}4,\O2!|e&!t,%g01mPS6{!tT$!&8}$!|G'ZQ23!}],T!}]/O4S6|!sM'f0!}J0V!}J1}!|e-[Q26!sx,UO!%;7-]fW!s_/O3S6~!}''i2d1z!wg$df!#VR&\!uD&S70f0O6!u,,YQ5~!t3,S!u,1!sJ+7!u'1!$aV0!u$,!uz56}O3S71!ti'g02k5!sP,!si%Q7!tC+Q6{Q1=!s<,!s1&!v--!#6K%!sU%f0!%?P$e1!%@G$ef0Q3wQ!w3,Q6kQ6}O4f4f3O4O1!se&!t?,O3g02l@!s;%O2O6O7!uB/!t<0!uy,5XQ71O1g02l^S72!s3$!wU1O4!$LB%!%Au'\Q3gQ42O!|I%\Q72Q6~!u9$4i2f2J!%_5$fi2g1!{T%g!zk-gi2h2C!}8%hi2i2C!|h%i!t4&45fP!$MP:ZO2S73!x--[fP!z3074!#gG&!$63~!$63~!$630Z!$63Q^!#`q&!$63~5a!$Lyb75!$66~!$66~!$66~!$66~!$Dn$!#ZB0!#Z4&S76O2O3S77!#Z0~!#Z00ZO2Q76!$6P~!$6Pr!u$0!#Yjr73!#El%74!$M;1!s@%1[O1Q!|D=!$M8~!$M8~!$M8+!z:&!$M8fZ!$M8G!t?&!$M8Z^!xz$S78!$M82!%K|%78!$M8~!$M81a!t[&9!$M82a!t[&9!$M8t44!$M8/44!#Q63[fQO!$M8K!s$'i2j2NW!t=$jQ1yfWfTO2S7:eQ7:ei2k3INB!wV$ki2l4AB4!#3{$l!%aW'01!%aW7i2m3AA!sa%m!sSEn3ALO!s3$n!sSEo2CE!s2$o!sREp3A1!#6+$p!%cZ>2!sS$q3PRV!sS$qi2r3PRW!s3$ri2s2HN!s2$si2t2H!$;~$ti2u2B!zm%ui2v2B!s>%vi2w2B!&'+$wi2x2B!t]%xi2y3AOK!s3$yi2z1w!s1$!#H?$]i2{2h!sh%{!s+$[!s+$Z!s+$Yi2|2m!%zv$|i2}2m!sP%}!s+$bi2~1F!s1$~i302rcpB0130o").
Qed.

(** (11-15 D17b/DP/Sp/PA_model.v:311 sd_h_mf) *)
Lemma sd_h_mf : forall (d : DS) hs, d_pc d <= d_fe d -> mf 0 d (sd_h d hs).
Proof. intros d hs LE. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

(** handle-table helpers (11-15 D17b/DP/Sp/P_dresetO_tail.v:91 set_nth_set_nth13; KitFacts' nth_set_nth_same) *)
Lemma Forall_set_nth : forall {A} (P : A -> Prop) (l : list A) i v, Forall P l -> P v -> Forall P (set_nth i l v).
Proof.
  intros A P l. induction l as [|x l IH]; intros i v FL Pv; [destruct i; exact FL|].
  destruct i; cbn; inversion FL; subst; constructor; auto.
Qed.
Lemma set_nth_twice : forall {A} (l : list A) i a b, set_nth i (set_nth i l a) b = set_nth i l b.
Proof. intros A l. induction l as [|x l IH]; intros i a b; [destruct i; reflexivity|]. destruct i; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.
Lemma set_nthN_twice : forall {A} i (l : list A) a b, set_nthN i (set_nthN i l a) b = set_nthN i l b.
Proof. intros. rewrite !set_nthN_set_nth. apply set_nth_twice. Qed.
Lemma nthN_set_nthN_same : forall {A} i (l : list A) v dflt, (N.to_nat i < length l)%nat -> nthN i (set_nthN i l v) dflt = v.
Proof. intros A i l v dflt H. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. exact H. Qed.
Lemma sd_h_twice : forall (d : DS) h1 h2, sd_h (sd_h d h1) h2 = sd_h d h2.
Proof. intros [] h1 h2. reflexivity. Qed.
Lemma d_h_sd_h : forall (d : DS) h, d_h (sd_h d h) = h.
Proof. intros [] h. reflexivity. Qed.

(** [dinv] across a slot re-filed with a well-formed entry (the shape of 11-15 PA_model.v:183 vnote_d_dinv's proof) *)
Lemma dinv_set_slot : forall (d : DS) i e, dinv d -> 0 <= h_kind e <= 64 -> 0 <= h_n e < 2^64 -> (h_kind e = 0 -> e = h_empty) ->
  hbytes_ok e -> dinv (sd_h d (set_nthN i (d_h d) e)).
Proof.
  intros d i e [W L A H00 HB HI] K N E0 HBe. destruct W. destruct d; cbn in *.
  constructor; [constructor| | | | |]; cbn; try assumption.
  all: try (rewrite length_set_nthN; assumption).
  all: rewrite set_nthN_set_nth; apply Forall_set_nth; [assumption| first [split; assumption| assumption]].
Qed.

(** the note's D-state (the note site's vnote_d_r2, word for word 11-15 PA_model.v:84 vnote_d) is a 1-graded frame and keeps
    [dinv] (11-15 D17b/DP/Sp/PA_model.v:172 vnote_d_mf and l.183 vnote_d_dinv, restated over vnote_d_r2) *)
Lemma vnote_d_r2_mf : forall fold l (d : DS), zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d_r2. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.
Lemma vnote_d_r2_dinv : forall fold l (d : DS), zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d_r2 fold l d).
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

(** the line's pieces (11-15 D17b/DP/Sp/PA_model.v:67-79 udigits_aux_length, udecZ_length, sdecZ_length; P_fr_mut2.v:52-73
    hexdigits_aux_length, hexw_length, bytes_ok_hexdigits_aux, bytes_ok_hexw) *)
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

(** THE r2 NOTE: dsl.c fa6ddf48 l.1190 "def_reset rc=%d adler=%08lx\n" (the 11-15 line Printf_zfmts.ZF_def_reset_full had
    "full=%d"; the r2 format is new text, at image symbol AddrU.a_target_run_38) *)
Definition ZF_def_reset_r2 : list Z := str "def_reset rc=%d adler=%08lx"%string ++ [10] ++ [0].
Definition reset_line_r2 (rcx adler : Z) : list Z :=
  s"def_reset rc=" ++ sdecZ rcx ++ s" adler=" ++ DslZlib.hex8 adler ++ DslZlib.nl.
Lemma zline_def_reset_r2 : forall rcx adler, -2^31 <= rcx < 2^31 -> 0 <= adler < 2^64 ->
  renders ZF_def_reset_r2 [PA_i rcx; PA_lu adler] (s"def_reset rc=" ++ sdecZ rcx ++ s" adler=" ++ DslZlib.hex8 adler ++ [10]).
Proof.
  intros. unfold ZF_def_reset_r2. pp_zline.
  (* in this file's import cone pp_zconcat leaves the %08lx pieces unfolded (the 11-15 note at DU/Sp/A13_line.v): fold the
     right-hand side's hex8 into the same pieces (Printf_zconvs.concat_x8_pieces, Printf_convs.x0w_pieces) *)
  all: rewrite <- (concat_x8_pieces adler) by lia; unfold Printf_convs.x0w_pieces; cbv zeta; rewrite !List.concat_app; cbn [concat app];
       rewrite ?app_nil_r; reflexivity.
Qed.
Lemma reset_line_r2_len : forall rcx adler, 1 <= zlength (reset_line_r2 rcx adler) <= 239.
Proof.
  intros. unfold reset_line_r2, zlength, DslZlib.nl, DslZlib.hex8. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length rcx) as L2. pose proof (hexw_length 8 adler) as L3.
  cbv delta [DslBytes.byte] in L2, L3.
  generalize dependent (sdecZ rcx). generalize dependent (DslZlib.hexw 8 adler). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma reset_line_r2_bytes : forall rcx adler, Forall (fun ch => 0 <= ch < 256) (reset_line_r2 rcx adler).
Proof.
  intros. unfold reset_line_r2, DslZlib.nl, DslZlib.hex8.
  repeat first [apply bytes_ok_hexw| apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma fmt_static_reset_r2 : fmt_static_r2 U13_FMT ZF_def_reset_r2 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fp_calls_reset_r2 : forall rcx adler, fp_calls (length ZF_def_reset_r2) ZF_def_reset_r2 [PA_i rcx; PA_lu adler] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma args_reset_r2 : forall rcx adler (x14 x15 x16 x17 : word), -2^31 <= rcx < 2^31 -> 0 <= adler < 2^64 ->
  args_static_r2 ([Z_to_bv 64 rcx; Z_to_bv 64 adler; x14; x15; x16; x17] ++ []) [PA_i rcx; PA_lu adler].
Proof.
  intros rcx adler x14 x15 x16 x17 R A. cbn [app args_static_r2 arg_static_r2].
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  split; [split; [exact R|]| split; [split; [exact A| apply Z.mod_small; exact A]| exact I]].
  assert (E : rcx mod 2^64 = rcx + (- (rcx / 2^64) * 2^32) * 2^32) by (pose proof (Z.div_mod rcx (2^64) ltac:(lia)); lia).
  rewrite E. rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma rc_okZ_eq : forall r, rc_okZ r = (if r =? 0 then 0 else 1).
Proof. intros r. unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. reflexivity. Qed.

(** the two band words the shared reload (+0x1380, +0x18b8) reads *)
Lemma pconsts_cells : forall F m, PCONSTS_any F m ->
  rw_cells psegs m (ac_sp F + 136) [C8 (Z_to_bv 64 PDSL_STATICS)] /\ rw_cells psegs m (ac_sp F + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)].
Proof.
  intros F m (af & rp & PC1 & PC2 & PC3). unfold P_BAND_OFF, P_BANDB_OFF, const_cells, const_cellsB in *. split.
  - pose proof (proj2 (proj1 (rw_cells_app psegs m (ac_sp F + 96) [_; _; _; _; _] [C8 (Z_to_bv 64 PDSL_STATICS)]) PC2)) as X.
    cbn [cells_size csize Nat.add] in X. replace (ac_sp F + 96 + Z.of_nat 40) with (ac_sp F + 136) in X by lia. exact X.
  - pose proof (proj2 (proj1 (rw_cells_app psegs m (ac_sp F + 152) [_; _; _; _; _; _; _; _; _] ([C8 (Z_to_bv 64 P_FNV_BASIS)] ++ [_; _; _; _])) PC3)) as X.
    pose proof (proj1 (proj1 (rw_cells_app psegs m _ [C8 (Z_to_bv 64 P_FNV_BASIS)] [_; _; _; _]) X)) as Y.
    cbn [cells_size csize Nat.add] in Y. replace (ac_sp F + 152 + Z.of_nat 72) with (ac_sp F + 224) in Y by lia. exact Y.
Qed.

(** (11-15 D17b/DP/Sp/PA_model.v:317 mf_pcfe) *)
Lemma mf_pcfe : forall k (d d' : DS), mf k d d' -> d_pc d' <= d_fe d'.
Proof. intros k d d' M. destruct M. lia. Qed.

(** the empty frame and the empty stack-word list of a call made at sp = SPF (Lib/Mem.v bytes_at_nil, at psegs) *)
Lemma bytes_at_nilU : forall m A, 0 <= A <= 2^64 -> bytes_at psegs m A [].
Proof. intros m A H. split; [lia|]. split; [cbn; lia|]. intros i Hi; cbn in Hi; lia. Qed.
Lemma rw_cells_nilU : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A H. split; [split; [first [constructor| exact I| reflexivity]| apply bytes_at_nilU; exact H]|].
  cbn. split; [lia| split; [lia| intros i Hi; lia]].
Qed.

(** (11-15 D17b/DP/Sp/PA_fr_lib.v arena_head_range) *)
Lemma arena_head_range : forall m head ar LA, arena_chain psegs m head ar LA -> 0 <= head < 2^64.
Proof.
  intros m head ar LA H. destruct ar as [|[b t] ar]; destruct LA as [|[[b' A] sz] LA]; cbn in H; try contradiction.
  - subst. lia.
  - destruct H as (_ & _ & -> & HA & _ & next & RW & _). pose proof (rw_cells_bound _ _ _ _ RW) as RB. cbn in RB. lia.
Qed.

(* ===================================================================== *)
(** ** The core walk: arm_stmtP 13 *)
(* ===================================================================== *)
Section U13.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (**      arm_machP fields over the free librep / hp (11-15: LibRepP.lr_frame_ok / lr_vm_ok over srep_def_frame .. trep_fp,
      P_dresetO.v:116-126, 146-147; lr_hp_some / lr_kinds: LibRepP's hpP and slot_rep) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  (**     (P_dresetO.v:130) *)
  Hypothesis TW : towrite_stmt.
  (** R3 /     sites (sources in each file's header) *)
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2_stmt librep hp.
  Hypothesis deflateReset_siteO_r2 : deflateReset_siteO_r2_stmt librep hp.
  Hypothesis hset_siteA_r2 : hset_siteA_r2_stmt hp.
  Hypothesis minvc_reframe_r2 : minvc_reframe_r2_stmt librep hp.
  Hypothesis minvc_reframe_h_r2 : minvc_reframe_h_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis acct_post_generic_r2 : acct_post_r2.acct_post_generic_r2_stmt librep hp.
  (**     librep facts *)
  Hypothesis LR_DEF_HN_CLEAR : LR_DEF_HN_CLEAR_stmt librep.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.
  Hypothesis LibRepCur_def_cnt_r2 : LibRepCur_def_cnt_r2_stmt librep hp.
  Hypothesis LibRepCur_def_align_r2 : LibRepCur_def_align_r2_stmt librep hp.
  (** R4 (P_dresetO.v:139, op retargeted to                            ) *)
  Hypothesis Z13 : zstepD 13%N = op_def_reset_r2P.

  (**      the budget lift's two model facts at k = 13 (11-15: ArmBudP.arm_stmtPxB_of0's BK / BKK, DslSpec/BudLift.v:59,
      DslSpec/BlkLift.v:44) *)
  Hypothesis BK13 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 13%N.
  Hypothesis BKK13 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 13%N.

  (** the window the arm writes at / above SPF: V and the hn word *)
  #[local] Abbreviation WD13 F := (hnWinO_r2 F (ac_sp F + 264)).

  (** THE TAIL (both rc branches meet at +0x12d8 with the slot re-filed): the alignment test, s->adler, the note
      (dsl.c l.1190), the shared reload, the accounting tail (11-15: P_dresetO_tail.v dr_tail_bothO's note and closing) *)
  Lemma u13_tail : forall F d m (dX : DS) (mX m2 : mem) (cX : vmc) stX (slot : N) (z' : zstrm) (ds' : deflate_state) (n' rcz : Z)
      scr sc2 sc3 h2 loc w (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> arm_room d ->
    MemInvPc librep hp F dX stX mX cX -> dinv dX -> mf 6 d dX ->
    (slot < 16)%N -> nthN slot (d_h dX) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := n' |} ->
    0 < nthN slot (pws cX) 0 < 2^64 -> -2^31 <= rcz < 2^31 ->
    rw_cells psegs m (ac_sp F) [CB 48 scr] -> rw_cells psegs m (ac_sp F + 64) [CB 32 sc2] -> rw_cells psegs m (ac_sp F + 144) [CB 8 sc3] ->
    rw_cells psegs m (ac_sp F + 1152) [CB 56 loc] -> rw_cells psegs m2 (ac_sp F + 272) [CB 232 h2] -> rw_cells psegs m2 (ac_sp F + 264) [C8 w] ->
    presP F (WD13 F) m mX -> presP F (winVP F) m2 mX -> frm0 fc ->
    evt psegs (fun ms' => implM psegs (bindD (znote ps_so set_so_ps (s"def_reset rc=" ++ sdecZ rcz ++ s" adler=" ++ DslZlib.hex8 (zs_adler z') ++ DslZlib.nl))
                                              (fun _ => DslPrimD.ret (rc_okZ rcz)) dX) stX
                 (fun r st' ms'' => implM psegs (accountD (Z.of_N 13) (fst r) (snd r)) st'
                                      (arm_postP librep hp F 13 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'') ms')
      (MS (mkR ra (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 rcz) (Z_to_bv 64 (nthN slot (pws cX) 0))
               a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 (Z.of_N 13)) (Z_to_bv 64 (ac_sp F + P_VH_OFF))
               (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) s10 (Z_to_bv 64 1) t3 t4 t5 t6)
          FR (Z_to_bv 64 U13_RET_HS) fc None mX (seg_rom psegs)).
  Proof.
    intros F d m dX mX m2 cX stX slot z' ds' n' rcz scr sc2 sc3 h2 loc w ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 FR fc
           AOK NOK NLE NSK ROOM MCX DIX MFX SLT NTHX PVR RCR B0 B1 B2 B4 H2 HN PRW PRV FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
    assert (HPX : h_p (nthN slot (d_h dX) h_empty) = Some (ZO_def z' ds')) by (rewrite NTHX; reflexivity).
    pose proof (LibRepCur_def_align_r2 F dX stX mX cX slot z' ds' AOK MCX SLT HPX) as PV8.
    pose proof (LibRepCur_def_cnt_r2 F dX stX mX cX slot z' ds' AOK MCX SLT HPX) as (_ & _ & _ & ADL & _ & _ & ADR & _).
    pose proof (mf_out_bytes _ _ _ MFX) as OBX.
    set (line := s"def_reset rc=" ++ sdecZ rcz ++ s" adler=" ++ DslZlib.hex8 (zs_adler z') ++ DslZlib.nl).
    pose proof (reset_line_r2_len rcz (zs_adler z')) as LL. pose proof (reset_line_r2_bytes rcz (zs_adler z')) as LB.
    (* ==== +0x12d8 .. +0x12fc: alignment test, s->adler, the note's arguments, jal dsl_note ==== *)
    eapply (u13_s3 _ (ac_sp F) (nthN slot (pws cX) 0) rcz (Z_to_bv 64 (zs_adler z')) mX FR fc); [lia| lia| lia| exact PV8| exact RCR| exact ADL|].
    apply evt_done.
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) dX stX mX cX ZF_def_reset_r2 line [PA_i rcz; PA_lu (zs_adler z')] U13_FMT [] []);
        [ exact AOK| exact MCX| | cbn; lia| exact A16| unfold P_VNOTE_DEPTH_r2; lia| | exact fmt_static_reset_r2
        | exact (args_reset_r2 rcz (zs_adler z') a4 a5 a6 a7 RCR ADR)| exact (zline_def_reset_r2 rcz (zs_adler z') RCR ADR)
        | exact (fp_calls_reset_r2 rcz (zs_adler z'))| exact LL| exact LB| unfold zlength; cbn [length]; lia| lia| exact FRM].
      - apply rw_cells_nilU. lia.
      - cbn. apply bytes_at_nilU. lia. }
    intros [] d5 st5 ms5 PO5.
    destruct PO5 as (y0 & y1 & y2 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & y3 & y4 & y5 & y6 & FR5 & fc5 & m5 & -> & FRM5 & ED5 & MC5 & _ & PR5 & _ & _).
    cbn [snd] in ED5. subst d5.
    rewrite (ret_pc_even U13_RET_NOTE) by (unfold U13_RET_NOTE; cbn; lia).
    cbv beta. unfold DslPrimD.ret. apply implMD_ret. cbv beta.
    (* ==== +0x1300: the shared reload, then the accounting tail ==== *)
    pose proof MC5 as (LA5 & LBL5 & errv5 & _ & _ & _ & BAND5 & _).
    destruct (pconsts_cells F m5 BAND5) as [C136 C224].
    eapply (u13_s4 _ (ac_sp F) m5 FR5 fc5); [lia| lia| exact C136| exact C224|].
    apply evt_done. cbn [fst snd]. rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    rewrite <- (rc_okZ_eq rcz).
    assert (PRW5 : presP F (WD13 F) m m5).
    { eapply presP_trans; [exact PRW|]. eapply presP_weakenO; [| exact PR5]. intros a X. left. exact X. }
    assert (PRV5 : presP F (winVP F) m2 m5) by (eapply presP_trans; [exact PRV| exact PR5]).
    assert (PSC5 : pscratch F m5) by exact (pscratch_close F m m2 m5 scr sc2 sc3 h2 loc w AOK B0 B1 B2 B4 H2 HN PRW5 PRV5).
    assert (PRA5 : presP F (winArmP F) m m5).
    { eapply presP_weakenO; [| exact PRW5]. intros a [X|[_ X]]; right; right; right;
        unfold winVP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; lia. }
    assert (DI5 : dinv (vnote_d_r2 true line dX)) by (apply vnote_d_r2_dinv; [exact (proj2 LL)| lia| exact DIX]).
    assert (AF5 : arm_frame d (vnote_d_r2 true line dX)).
    { apply (mf_arm_frame 7); [| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
      replace 7 with (6 + 1) by reflexivity. eapply mf_trans; [exact MFX| | lia| lia].
      apply vnote_d_r2_mf; [exact (proj2 LL)| exact (mf_pcfe _ _ _ MFX)]. }
    refine (acct_post_generic_r2 LR_FRAME LR_VM F 13%N d (vnote_d_r2 true line dX) m m5 st5 _ (rc_okZ rcz) (Z_to_bv 64 U13_RET_NOTE)
              y0 y1 y2 (Z_to_bv 64 rcz) (Z_to_bv 64 (nthN slot (pws cX) 0)) z0 z1 z2 z3 z4 z5 z6 z7 s2 y3 y4 y5 y6 FR5 fc5 _).
    refine (conj AOK (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC5 (conj PSC5 (conj PRA5 (conj DI5 (conj AF5 FRM5)))))))))));
      [rewrite rc_okZ_eq; destruct (rcz =? 0); lia| cbn; lia].
  Qed.

  Theorem u13_core : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 13%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct PSCR as ((scr & SB0) & (sc2 & SB1) & (sc3 & SB2) & (hl & SB3) & (loc & SB4)). unfold P_S_OFF, P_LOCALS_OFF in SB3, SB4.
    (* the model: dtD_step 13 is zstepD 13 = op_def_reset_r2 *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 13%N d) with (zstepD 13%N d).
    rewrite Z13. unfold op_def_reset_r2P, op_def_reset_r2.
    change (ZArmsGen.want_def raw_malloc raw_free ps_so set_so_ps) with want_def_mP_r2.
    unfold arm_regsP. rewrite U13_ENTRY_arm. unfold wz in *.
    (* the S band at m: [264, 272) the hn word | [272, 504) *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 264) [] 240 hl [] [8; 232]%nat SB3 eq_refl) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h0 := a) in SBs; set (h2 := b) in SBs end.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBs) as [SH0 SH2]. cbn [cells_size csize Nat.add] in SH2.
    change (Z.of_nat 8) with 8 in SH2. replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in SH2 by lia.
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 h0 [] SH0) as N0. cbn [zcells zjunks app map firstn skipn] in N0.
    set (w264 := zjunk _) in N0. clear SBs SH0.
    (* ==== +0x1294: hn := 0 ; want_def(V, &hn) ==== *)
    apply implM_prefix. eapply (u13_s0 _ (ac_sp F) (Z_to_bv 64 w264) m FR fc); [lia| lia| exact MEMI| exact N0|].
    intros m1 N1 MU1 WM1 MI1. apply evt_done.
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT, P_V_OFF in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold VSIZE; cbn; lia]. }
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1).
    { destruct BAND as (af & rp & PC1 & PC2 & PC3). exists af, rp. unfold PCONSTS, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *.
      split; [| split].
      - eapply rw_cells_transport; [exact PC1| exact MU1| exact WM1| unfold const_cellsC; cbn; lia].
      - eapply rw_cells_transport; [exact PC2| exact MU1| exact WM1| unfold const_cells; cbn; lia].
      - eapply rw_cells_transport; [exact PC3| exact MU1| exact WM1| rewrite const_cellsB_size; cbn; lia]. }
    pose proof (arena_chain_blocks_of _ _ _ _ CH) as ABO.
    assert (MC1 : MemInvPc librep hp F d st m1 c).
    { eapply (minvc_reframe_r2 LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG
                  | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact ABO
                  | exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
      all: try (repeat constructor; cbn; unfold P_LOCALS_OFF; lia).
      all: unfold zlength in *; lia. }
    assert (SH21 : rw_cells psegs m1 (ac_sp F + 272) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2| exact MU1| exact WM1| cbn; lia]).
    assert (PR01 : presP F (WD13 F) m m1).
    { eapply (presP_of_munchU F st (LA ++ LBL) m m1 _ _ HP AOK MU1 WM1). constructor; [| constructor]. cbn. split; [lia|].
      intros a Ha. right. split; lia. }
    clear V REL CH SCR HP LR ALLOCINJ SO PAY CFG ERR UP UR MEMI ST AUX BAND V1 ST1 BAND1 N0 MI1.
    pose proof MC1 as (LA1 & LBL1 & errv1 & V & REL & WF1 & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1' & IB2' & IB3' & ERR & UP & UR & MEMI & ST & AUX).
    (* ==== w <- want_def (hn = SPF + 264) ==== *)
    eapply implMD_bind.
    { eapply (want_def_site_stmtO_r2 F d st m1 c LA1 LBL1 errv1 (ac_sp F + 264));
        first [ exact AOK| exact V| exact REL| exact WF1| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG
              | exact IB1'| exact IB2'| exact IB3'| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact DI
              | (unfold ZD_TICKS_P_r2; lia)| lia| (right; split; [unfold P_WDHN_OFF_r2; reflexivity| eexists; exact N1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (q0 & q1 & q2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even U13_RET_WD) by (unfold U13_RET_WD; cbn; lia).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    destruct (HNC ltac:(lia)) as (w' & N2 & W'E). clear HNC.
    assert (PR02 : presP F (WD13 F) m m2) by (eapply presP_trans; [exact PR01| exact PR2]).
    assert (SH22 : rw_cells psegs m2 (ac_sp F + 272) [CB 232 h2]).
    { eapply (rw_cells_presP_keepO F (WD13 F) m1 m2); [exact SH21| exact PR2| lia| cbn; lia|].
      intros a Ha [X|[_ X]]; [unfold winVP, P_V_OFF in X; cbn in Ha; lia| cbn in Ha; lia]. }
    assert (MF02 : mf 6 d d2) by exact MF2.
    (* ==== +0x12a4: the NULL test ==== *)
    apply implM_prefix.
    eapply (u13_s1 _ (ac_sp F) pv m2 FR2 fc2); [exact PVR| |].
    - (* ===== want_def gave NULL: SKIP (+0x2178 li s10,2 ; j +0x2944) ===== *)
      intros PV0. destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      assert (PSC2 : pscratch F m2).
      { eapply (pscratch_close F m m2 m2 scr sc2 sc3 h2 loc w');
          [exact AOK| exact SB0| exact SB1| exact SB2| exact SB4| exact SH22| exact N2| exact PR02| apply presP_refl]. }
      assert (PRA2 : presP F (winArmP F) m m2).
      { eapply presP_weakenO; [| exact PR02]. intros a [X|[_ X]]; right; right; right;
          unfold winVP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; lia. }
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF02| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      refine (acct_post_generic_r2 LR_FRAME LR_VM F 13%N d d2 m m2 st2 c2 DSL_SKIP (Z_to_bv 64 U13_RET_WD) q0 q1 q2 s0 s1
                (Z_to_bv 64 pv) b1 b2 b3 b4 b5 b6 b7 s2 q3 q4 q5 q6 FR2 fc2 _).
      refine (conj AOK (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC2 (conj PSC2 (conj PRA2 (conj DI2 (conj AF2 FRM2)))))))))));
        [unfold DSL_SKIP; lia| cbn; lia].
    - (* ===== a stream: deflateReset ===== *)
      intros PNZ. destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; apply PNZ; exact WRES].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). subst pv. unfold wz in W'E. subst w'.
      pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
      apply evt_done. cbn beta iota zeta.
      destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:ER. cbn beta iota zeta.
      (* ==== +0x12b0: deflateReset(s) (the slot re-filed at the old n: the site's post) ==== *)
      apply implM_prefix. eapply evt_cut.
      { eapply (deflateReset_siteO_r2 F d2 st2 m2 c2 slot z ds hnv); [exact AOK| exact MC2| exact DI2| exact SLT| exact NTH| | exact FRM2].
        unfold U13_RET_RS. vm_compute. reflexivity. }
      intros ms3 PO3. unfold dreset_postO in PO3. rewrite ER in PO3.
      destruct PO3 as (r0 & r1 & r2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & r3 & r4 & r5 & r6 & fc3 & m3 & -> & FRM3 & RCR & MC3 & DI3 & PR23).
      rewrite (ret_pc_even U13_RET_RS) by (unfold U13_RET_RS; cbn; lia).
      set (d3 := def_slot_set d2 slot (zr_strm zr) ds' hnv) in *.
      pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      assert (HL2 : length (d_h d2) = 16%nat) by exact (vw_h_len _ WF2).
      assert (N3 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F _ m2 m3); [exact N2| exact PR23| lia| cbn; lia|]. cbn. intros a Ha X. unfold winVP, P_V_OFF in X. lia. }
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |}).
      { unfold d3, def_slot_set. rewrite d_h_sd_h. apply nthN_set_nthN_same. rewrite HL2. lia. }
      assert (MF03 : mf 6 d d3).
      { replace 6 with (6 + 0) by reflexivity. eapply mf_trans; [exact MF02| | lia| lia]. unfold d3, def_slot_set.
        apply sd_h_mf. exact (mf_pcfe _ _ _ MF02). }
      assert (PRW3 : presP F (WD13 F) m m3).
      { eapply presP_trans; [exact PR02|]. eapply presP_weakenO; [| exact PR23]. intros a X. left. exact X. }
      (* ==== +0x12b4: the rc test ==== *)
      eapply (u13_s2 _ (ac_sp F) (zr_rc zr) hnv m3 FR2 fc3); [lia| lia| exact RCR| exact HNR| exact MEMI3| exact N3| |].
      + (* ===== rc <> 0: the slot keeps n (no dsl_hset) ===== *)
        intros RNZ. apply evt_done.
        unfold ZArmsGen.hstore. apply implMD_modify_bind. cbn beta.
        destruct (Z.eqb_spec (zr_rc zr) Z_OK) as [E|_]; [exfalso; unfold Z_OK in E; lia|].
        apply implM_prefix.
        exact (u13_tail F d m d3 m3 m2 c2 st2 slot (zr_strm zr) ds' hnv (zr_rc zr) scr sc2 sc3 h2 loc (Z_to_bv 64 hnv)
                 (Z_to_bv 64 U13_RET_RS) r0 r1 r2 (Z_to_bv 64 (zr_rc zr)) g1 g2 g3 g4 g5 g6 g7 s2 s10 r3 r4 r5 r6 FR2 fc3
                 AOK NOK NLE NSK ROOM MC3 DI3 MF03 SLT NTH3 PVP RCR SB0 SB1 SB2 SB4 SH22 N2 PRW3 PR23 FRM3).
      + (* ===== rc = 0: dsl_hset(V, K_DEF, s, s, hn & ~DEF_USED) (+0x12d4) ===== *)
        intros RZ. apply evt_done.
        unfold ZArmsGen.hstore. apply implMD_modify_bind. cbn beta.
        destruct (Z.eqb_spec (zr_rc zr) Z_OK) as [_|E]; [| exfalso; unfold Z_OK in E; lia].
        set (n4 := Z.land hnv (Z.lnot DEF_USED)).
        set (e4 := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := n4 |}).
        assert (N4R : 0 <= n4 < 2^64).
        { unfold n4. change (Z.lnot DEF_USED) with (-257).
          assert (E : Z.land hnv (-257) = Z.land hnv (-257) mod 2^64).
          { rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc, (Z.land_comm (-257) (Z.ones 64)), Z.land_assoc.
            rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity. }
          rewrite E. apply Z.mod_pos_bound. lia. }
        assert (WFC2 : vmc_wf c2).
        { pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
          pose proof (vw_prog_len _ WF3) as PL. pose proof (vw_cfg_len _ WF3) as CL. pose proof ATOP_hi as AH.
          eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d3 c2 REL3 WF3);
            [unfold zlength in *; lia| unfold zlength in *; lia| unfold zlength in *; lia| unfold zlength in *; lia
            | exact (arena_head_range _ _ _ _ CH3)| exact (proj1 (VAT_lengths _ _ _ V3))]. }
        assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d3) h_empty) = h_kind e4 -> nthN j (pws c2) 0 <> nthN slot (pws c2) 0).
        { intros j Hj Kj. eapply (LR_WORDS_APART m3 d3 (pws c2) LA3 LBL3 j slot LR3); [lia| exact SLT| lia| |].
          - assert (INj : In (nthN j (d_h d3) h_empty) (d_h d3)).
            { rewrite nthN_nth. apply nth_In. rewrite (vw_h_len _ WF3). lia. }
            pose proof (LR_KINDS m3 d3 (pws c2) LA3 LBL3 _ LR3 INj) as ((KD & _) & _).
            destruct (KD Kj) as (zj & dsj & Ej). rewrite Ej. discriminate.
          - rewrite NTH3. discriminate. }
        apply implM_prefix. eapply evt_cut.
        { eapply (hset_siteA_r2 (ac_pay F) (ac_cfg F) d3 c2 slot e4 (ac_sp F + 504) (nthN slot (pws c2) 0) n4 m3 FR2 fc3);
            [ exact V3| exact REL3| exact WF3| exact WFC2| lia| lia| unfold VSIZE; lia| exact MEMI3| exact SLT| reflexivity
            | rewrite NTH3; reflexivity| exact FIRST| reflexivity| apply LR_HP_SOME; lia| lia| exact N4R| unfold e4; cbn; unfold K_DEF; lia]. }
        intros ms4 PO4.
        destruct PO4 as (y5 & y6 & y7 & y10 & y15 & y16 & y17 & m4 & -> & MU4 & WM4 & MEMI4 & V4 & REL4 & WFC4 & PWS4).
        set (c4 := VmCells.set_h c2 (set_nth (N.to_nat slot) (mv_h c2) (h_kind e4, nthN slot (pws c2) 0, n4))) in *.
        rewrite (ret_pc_even U13_RET_HS) by (unfold U13_RET_HS; cbn; lia).
        assert (ED4 : sd_h d3 (set_nthN slot (d_h d3) e4) = sd_h d2 (set_nthN slot (d_h d2) e4)).
        { unfold d3, def_slot_set. rewrite sd_h_twice, d_h_sd_h, set_nthN_twice. reflexivity. }
        rewrite ED4 in REL4.
        assert (STS : ds_status ds' = INIT_STATE \/ ds_status ds' = GZIP_STATE).
        { pose proof (A_deffU.reset_m_init ds (mkZCall [] 0 z)) as RS. rewrite ER in RS. cbn in RS. apply RS. unfold Z_OK. lia. }
        assert (LR4 : librep m3 (sd_h d2 (set_nthN slot (d_h d2) e4)) (pws c4) LA3 LBL3).
        { rewrite PWS4, <- ED4. exact (LR_DEF_HN_CLEAR m3 d3 (pws c2) LA3 LBL3 slot (zr_strm zr) ds' hnv LR3 SLT NTH3 HNR STS). }
        assert (DI4 : dinv (sd_h d2 (set_nthN slot (d_h d2) e4))).
        { apply dinv_set_slot; [exact DI2| unfold e4; cbn; unfold K_DEF; lia| exact N4R| |].
          - unfold e4; cbn. unfold K_DEF. intros X. exfalso. lia.
          - intros bs [Eb|Eb]; unfold e4 in Eb; cbn in Eb; discriminate Eb. }
        assert (BAND4 : PCONSTS_any F m4).
        { destruct BAND3 as (af & rp & PC1 & PC2 & PC3). exists af, rp. unfold PCONSTS, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *.
          split; [| split].
          - eapply rw_cells_transport; [exact PC1| exact MU4| exact WM4| unfold const_cellsC; cbn; lia].
          - eapply rw_cells_transport; [exact PC2| exact MU4| exact WM4| unfold const_cells; cbn; lia].
          - eapply rw_cells_transport; [exact PC3| exact MU4| exact WM4| rewrite const_cellsB_size; cbn; lia]. }
        assert (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; lia]).
        assert (MC4 : MemInvPc librep hp F (sd_h d2 (set_nthN slot (d_h d2) e4)) st2 m4 c4).
        { eapply (minvc_reframe_h_r2 LR_FRAME LR_VM F d3 _ st2 m3 m4 _ c2 c4 LA3 LBL3 errv3);
            try first [exact V3| exact REL3| exact WF3| exact CH3| exact SCR3| exact HP3| exact LR4| exact AEF3| exact SO3| exact PAY3
                      | exact CFG3| exact IB13| exact IB23| exact IB33| exact ERR3| exact UP3| exact UR3| exact AUX3| exact AOK
                      | exact BAND4| exact MU4| exact WM4| exact MEMI4| exact ST4| exact REL4| exact (di_wf _ DI4)| exact V4| reflexivity].
          all: try (repeat constructor; cbn; unfold P_LOCALS_OFF; lia).
          all: try (unfold VAT, P_V_OFF; exact V4). }
        assert (PR34 : presP F (winVP F) m3 m4).
        { eapply (presP_of_munchU F st2 (LA3 ++ LBL3) m3 m4 _ _ HP3 AOK MU4 WM4). constructor; [| constructor]. cbn. split; [lia|].
          intros a Ha. unfold winVP, P_V_OFF. lia. }
        assert (PRW4 : presP F (WD13 F) m m4).
        { eapply presP_trans; [exact PRW3|]. eapply presP_weakenO; [| exact PR34]. intros a X. left. exact X. }
        assert (PRV4 : presP F (winVP F) m2 m4) by (eapply presP_trans; [exact PR23| exact PR34]).
        assert (MF04 : mf 6 d (sd_h d2 (set_nthN slot (d_h d2) e4))).
        { replace 6 with (6 + 0) by reflexivity. eapply mf_trans; [exact MF02| | lia| lia]. apply sd_h_mf. exact (mf_pcfe _ _ _ MF02). }
        assert (NTH4 : nthN slot (d_h (sd_h d2 (set_nthN slot (d_h d2) e4))) h_empty = e4).
        { rewrite d_h_sd_h. apply nthN_set_nthN_same. rewrite HL2. lia. }
        rewrite <- PWS4.
        exact (u13_tail F d m _ m4 m2 c4 st2 slot (zr_strm zr) ds' n4 (zr_rc zr) scr sc2 sc3 h2 loc (Z_to_bv 64 hnv)
                 (Z_to_bv 64 U13_RET_HS) y5 y6 y7 y10 (Z_to_bv 64 K_DEF) (Z_to_bv 64 (nthN slot (pws c4) 0)) (Z_to_bv 64 (nthN slot (pws c4) 0))
                 (Z_to_bv 64 n4) y15 y16 y17 s2 s10 r3 r4 r5 r6 FR2 fc3
                 AOK NOK NLE NSK ROOM MC4 DI4 MF04 SLT NTH4 ltac:(rewrite PWS4; exact PVP) RCR SB0 SB1 SB2 SB4 SH22 N2 PRW4 PRV4 FRM3).
  Qed.

  (** THE SEGMENT: U_A13_stmt = arm_stmtPxB 13 (the x form by ArmStmtP.arm_stmtPx_of, the budget lift by the published
      sites/du/ArmBud_r2.arm_stmtPxB_of0, RULING    ) *)
  Theorem U_A13_proof : U_A13_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A13_stmt. apply ArmBud_r2.arm_stmtPxB_of0; [apply arm_stmtPx_of; exact u13_core| exact BK13| exact BKK13].
  Qed.
End U13.
