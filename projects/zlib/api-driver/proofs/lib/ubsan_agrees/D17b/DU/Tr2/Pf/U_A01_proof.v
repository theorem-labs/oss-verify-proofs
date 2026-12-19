(*                       SEGMENT U_A01 = UBSan arm 1 (OP_COMPRESS) of target_run, r2 UBSan build (api         ,            
   ubsan         , lps         ; built from zero against                         alone).
   TOP: Theorem U_A01_proof : U_A01_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp (the fixed statement
   D17b/DU/Tr2/Seg/U_A01.v: arm_stmtPxB .. 1), in Section U_A01_top (PART D).
   PARTS, in build order (each with its own import block):
   A. the machine walk (target_run+0xdc8 .. +0x23d8, cut at every call; the generic tail +0x2944 .. +0x29a0);
   B. the call chains u1_head / u1_mid (Section Chain: dsl_flag_spec_r2, compressBound_seg_r2);
   C. the core compress_U : arm_stmtP .. 1 (the D-side of the 11-15 route w2 D17b/DP/Sp/P_compressO.v), its two library-call
      branches as the lemmas u1_c2_br (compress2) / u1_c1_br (compress) (     step 4,                 );
   D. the budget lift (   ) U_A01_of_core and the TOP.
   HYPOTHESES of the TOP (Section U_A01_top; 11-15 sources): LR_FRAME LR_FRAME_S LR_VM (pkg D17b/DU/Sp/A1.v:63-79, the r2
   arm_machP fields lr_frame / lr_frame_s / lr_vm,    ); ZC : zc_libDU (A1.v:81; sites/du/zc_libDP_r2); KEEP (A1.v:83;
   sites/du/keep_siteO_stmt_r2); STAGE (A_stageO.stage_siteP_stmt; sites/du/stage_siteP_stmt_r2); TW : towrite_stmt (A1.v:85,
      ); Z1 : zstepD 1 = ZArmsGen.op_compress .. (A1.v:87; R4); BK1 BKK1 (   ); the R3 sites note_siteG_r2 (A_noteGO.note_siteG),
   report_siteGP_r2 (A_reportGO.report_siteGP), dsl_flag_spec_r2 (H_flag.dsl_flag_spec), compressBound_seg_r2
   (U_zmisc.compressBound_seg), tail_generic_r2 and acct_from_tailK_r2 (P_tails.tail_generic, P_infO_lib.acct_from_tailK).
   Section laws the TOP does not use (LR_BYTES LR_KINDS LR_HP_NONE) drop out at End Section. *)

(* ===================================== PART A: the machine walk ===================================== *)
(*                       the MACHINE WALK of ARM 1 (OP_COMPRESS) of target_run on the r2 UBSan pin (api         ,
               ubsan         , lps         ), dsl_step INLINED: entry target_run+0xdc8 (P_ARM_ENTRY 1), exit
   target_run+0x29a0 (P_ARM_EXIT) through the shared accounting tail target_run+0x2944 (P_ACCT). The arm's own
   instructions only, cut at every call (stage_bytes, compressBound, dsl_flag x2, dsl_u8 x3, compress / compress2,
   dsl_note x2, dsl_report, keep); each callee is applied by the arm's top proof from its contract.
   THE ROUTE: the 11-15 plain arm-1 head (w2 D17b/DP/Sp/P_compressO_head.v, oc1_s0 .. oc1_s5k) and tail
   (D17b/DP/Sp/P_tails.v, tail_generic), the same steps with the r2 UBSan offsets, frame (D17b/DU/Tr2/PSpFrame: V at
   SPF+504, statics in s8, rc in s10, op index in s5, the dlen word at SPF+264) and the out-of-line dsl_flag / dsl_u8
   calls of the UBSan build (11-15 UBSan arm 1: D17b/DU/Sp/A1_head, A1_mid statements).
   Symbol plus offset only. Every lemma is closed by Qed; nothing is assumed. *)
(* Modified by Theorem Labs, 2026-12. Share the output cells and reported lengths. *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Stream Require Output.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Cells Step MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_U_A01_proof () := KReplay.lz_vm "#%daI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00C!v0:5!ux$7Prelude5bvmap!tAG1!tA25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!v0>Z01!s`>t!s`@2C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib4Exec3evtC:!sgU4D17b2DU5DUImg5psegs!tW[6MState2MS!sh[5Frame3mkRC!zX@7Z_to_bv!w3<6modulo!sF<3add!sC=mulC<!vj]3Tr22Pf;U_A01_proof6U1_MIDK!{KC!xs\8PropExec7seg_romC!{C78eq_ind_r!t5ev_slliw!wnA;bv_unsignedK!#3rC1!ssAD!xc&_obligation_!}z92eq00!ssA8bv_swrap!yY=shiftlK!t/;1!vb[7ZBridgeBinr64!v>+_lit!syc6zr_lit!y}<4list01I4!uj&9micromega:ZM!s1';!v#%!tM$!#97-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!t8E7!wo<8B!uq&C!z`@CZ!sT$Checker_sou!xL?bool!#@V-!sF81!t@A=!t@0C!{<<4fin!#9O=pow!#@TH4sext!sQA3Sem5alu32K!sN@5Instr5aluop03!szFlow32!tuJzext!#9Bdw!#9B%!so[StepFast;sf_evt_step!v3Hinstr0<K!ucItree02!sSO1!#>/C1C!#I^X:fetch_word!{@B2!t0Z8is_ecall!|h=prod00I!w0M!}<>!sr$1!z5BDecodeC:d!s-$_any!yJd8sf_congTK!vEY>!#N/&result!#>U\!{u+5v_lui!#@M@9bv_!#>u$!sNEconca!}\e5b_lui!|eN!v$e4v_or!#6L<lor!#KqaA!#B[-_wrap!#6rH64!#6rM9!u~d6alu_or!wBN:!#IWfaddiw!u_N1!#8Xf!tCM!u`%;!|~gmul!#HIg!zO]!sm':zr_mod_any!#H$?1!zgE7mul_div!vkHmul!x0h5m_mul!x-NB!zhgsrliw!#O0Ar!#VQAbv!~_$!{VN7!#A0gr!#A0^!#3$'!uz%!snd8alu!sp$!x0N9!u4hl!u4]!|J'9zr_!xY&!u~il!vpf6v_sub!z[=3sub!z2N!#[gd6w!t_$!xON=!#5'db_shl_sh!#MQ69SatDivModCZ_mod_nonneg!s,&!vW<7div_mod!#^#73not!w9=di!#ap<=mod_pos_bou!#O1=!sM$neg!sM25!uH$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#\_74True!#7E\9LiaTuning9zify_done!#WQE!#V4E5!#UlH!#j5<?!#_M$_mul_pow2!x=86!#c>$C3!#7h$7tactics<f_equal_help!v:[5Bytes?lo!#3C%l8_!#gC>8lor_comm!#_KA2K!#VO?!#_K/3!vcD5Psatz06!sOK!#Zk<3nat!sEC1!u2N!u^O1!u5K5!sOK7!#A[?!z~F3!#lWq;u16mod_core!yZ<9mod_small!toE4!#r4V2DU2Sp6USpTac:swrap32_id!t=E6!#64<opp!}|Br_div!}|%!vtq?!#B{%32!vU%!t,r9U1_RET_HI!#3KZ3Mem7mem_inv!#nQ8or00!t+[4Step8rw_cells!#x5d<PDSL_STATICSI!#66ZCells4cell00K!skf1!xDzC!zLs5lvl1!t|s8!t|'!#BwM5!sRG;branch_con!#_GD!#cD%6bv_eqb!#EB[!#_C2!#QdE2w!#wXA6bv_add!tbd<sf_!v1&pc!#5D<eqb!#P_<eqb_eq!wpN6!#T3Hsize04!uYd?sf_install_loa!#aZA:bv_extrac!$,w>N!#hyL6BvBase@le_bytes_to_wordI!xsD4core00K!sOJ!{4J9bvmap_set!vxhload8_direc!swe=sf_addr_zto!$-N>of_nat!$'[;trans!#P%c9b_adds!#r2]4StepD!#e+'!$'8&!}ng6!vH$!|'e7sf_ref!#]:N8!vxd8alu_add!#VN[!#i#%=!vp'plus0!ssb;lit_add!$+a$!v+L3!wId:sf!zp%MR!x=hbtg!|%99False_!#}&>7eqb_neq!sG<>pow_pos!#W6%I!#TM<!$>4<:pow!sf&!#S}E7!t285!uB$!#Ds\!#]$-andi!t{<4land!#]%M:!|+jnd!#_Tg!|tf6w0!$6Lf;zr_lan!$7@_!#nd-!#6D]4!|=$!#7>6!$=bf!#53%!$Eu?3!}W87!#Z`%!#[<;sym!#SM<add_assoc!#S&c=zforallb_spe!sue8!su'!#LAyF2!#NtV7DslSpec7VmCells3vmc00I;!tqa8PSpFrame6pconst00!tjg6vmc_wf!#5EX!ss37mv_n_ok!srg;!sr$liberr!svg9!sv$skip!stg3VATC!x?k7PCONSTS!swl8acct_vmc!#3yZ!$OF$5munch!#T-rtail_fpU!tjbwmono!vPl:P_ARM_EXIT!tfa:!vR$_refl!sob!uW$!so\!{e4wf_digest!stg4zu64!}Lk!tem7wf!#4-l!sr$!#4-m!sv$skip!zsl;P_BANDC_OFF!s{l<const!#d0%!|noBAND!txp;!tx/!vrrB!vr|B!#<Wjprog!#<Wjprog_len!svg5mv_pc!~{kop_off!stg<mv_frame_end!swg6mv_cf!wJh:!sq%_len!#lPf2!tbkrepeats!sug8mv_terse!zrkstep_max!z$kbudget!uakstep!vVh=mv_saw!#:$m:mv_last_rc!udkn_chk!wOkn_fail!stkfailed!wPkalloc_ba!{,i<mv_out!#l+$!swg>!sw&writt!#7uh6mv_rng!y@karena!ssg7mv_live!#6-f5!vGhh!x5l4mv_h!vCkbi!#7gln!ssk:mv_scratc!u^X3!#no4!$Zngx!$Wm=4lx!$U1I!#f,$6!t_d7alu!ta$!#E^lfg!#;~+!s|k5pk_c0!sul9cfg!#>h%!#JHlfg!#@Z'!#_mlk_cfg!svppay!#N1l!sv%_len!#]@lpk_seed!tsp!#Fw%!#O%nFNV_BASIS!s{pMT_SHOR!#a/l6P_IHD!#wB[!#of&7zr_lxor!$mWZstore_ok!sfZ<write_to_mem!$-:Q!#|V$!$-?&!v#[3Mem2wa!se_3le!$%%[4Step=wa_of!#rP&!sq`D!$?$&_!w`'_!$m-\!#@v$7cell_atI!$Jn?0!t3a5csize!uq`>!uh%!$4=$4'!#>Zc=sf!vc&goa!$,aN7!$8WM!$'/d@!$8W,!t}$!vca!yV+!$XC$!xC`:!zH&!xHcD!$HD%!wU&c!~O`!sx$A!|54!u`a6!tbf!wA,write!t_a8!}k$up!x0\3TacA!v;%lb_of!x~&!~b;6length!t<fu!t<-!st^5dfa!$=R\3Tac?!z+&tx_introK!sr^4ib!%8m$!$%y53and!$a,\!ub$ib!{$^3Tac9!ub+!sl_@!{$+!#d[$h!$g05;ZifyClasses7rew_iff!sMB5mkre!$,U88if!$>$$!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morp!vCC6eq!vB$!#Pj14Znat5Nat2Z9is!$9oL!#Pi[3Mem:!~D%_!#A#]3Tac6wds_okI!{Y_wdesc!$W;\!sj-!}1`>!#}J$!#FE$w!#;v\!#JG$!#}N$!#8M_!#Eg%!$FM\!#?>-!~t$!$Lvb!yO18!$Sx>_dec!#E=16Specif7sum!%C'$C5!$9x'!$9p%6PosDef3Pos3eqb!$8$c>!$<%&mod64'!#;:;3app!z>W!#]g23vmc01!t5=orb!$jJJ4!$f|=3Pol01!$\=S2!tg<4negb!#7=75proj!%GU+4Bool!s'$=negb_true!#8F/!sG,>!sG$f!$II$ff!#S5nACCT".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U1_ENTRY : Z := (addr! (AddrU.f_target_run + 0xdc8)).       (** = P_ARM_ENTRY 1 *)
Definition U1_RET_STAGE : Z := (addr! (AddrU.f_target_run + 0xdf4)).   (** ra of the jal stage_bytes *)
Definition U1_RET_CB : Z := (addr! (AddrU.f_target_run + 0xdfc)).      (** ra of the jal compressBound *)
Definition U1_RET_F1 : Z := (addr! (AddrU.f_target_run + 0xe08)).      (** ra of the first jal dsl_flag *)
Definition U1_U16 : Z := (addr! (AddrU.f_target_run + 0x2294)).        (** dsl_bounded(SC_OUT) inlined: two dsl_u8 *)
Definition U1_RET_LO : Z := (addr! (AddrU.f_target_run + 0x229c)).     (** ra of the low byte's jal dsl_u8 *)
Definition U1_RET_HI : Z := (addr! (AddrU.f_target_run + 0x22a8)).     (** ra of the high byte's jal dsl_u8 *)
Definition U1_MID : Z := (addr! (AddrU.f_target_run + 0x22d8)).        (** `sd s1,264(sp)`: dlen in s1 *)
Definition U1_RET_CH : Z := (addr! (AddrU.f_target_run + 0x22e4)).     (** ra of dsl_choice(11)'s jal dsl_u8 *)
Definition U1_RET_F2 : Z := (addr! (AddrU.f_target_run + 0x22f0)).     (** ra of the second jal dsl_flag *)
Definition U1_RET_C2 : Z := (addr! (AddrU.f_target_run + 0x2344)).     (** ra of the jal compress2 *)
Definition U1_RET_C : Z := (addr! (AddrU.f_target_run + 0x2360)).      (** ra of the jal compress *)
Definition U1_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x2380)).   (** ra of the first jal dsl_note *)
Definition U1_RET_REP : Z := (addr! (AddrU.f_target_run + 0x23a8)).    (** ra of the jal dsl_report *)
Definition U1_RET_KEEP : Z := (addr! (AddrU.f_target_run + 0x23bc)).   (** ra of the jal keep = `j + 0x23d8` *)
Definition U1_RET_NOTE2 : Z := (addr! (AddrU.f_target_run + 0x23d8)).  (** ra of the second jal dsl_note = the snez *)
Definition U1_FMT : Z := AddrU.a_target_run_69.                         (** "compress lvl=%d in=%lu\n" *)
Definition U1_FMT2 : Z := AddrU.a_target_run_70.                        (** "  rc=%d dlen=%lu\n" *)
Definition U1_OUT : Z := AddrU.a_target_run_20.                         (** "  out" *)

Lemma U1_ENTRY_arm : U1_ENTRY = P_ARM_ENTRY 1.
Proof. vm_compute. reflexivity. Qed.

(**      a small pure lemma with no built r2 twin, proved here under its 11-15 name
    (11-15                                               , text unchanged) *)
Lemma land64_nz2 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r R NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. exact NZ.
Qed.

Lemma mod64_nz2 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> r mod 18446744073709551616 <> 0.
Proof.
  intros r R NZ. pose proof (land64_nz2 r R NZ) as L. change 18446744073709551615 with (Z.ones 64) in L.
  rewrite Z.land_ones in L by lia. exact L.
Qed.

Lemma snez64 : forall r, -2^63 <= r < 2^63 ->
  Z.b2z (0 <? r mod 18446744073709551616) = (if r =? 0 then 0 else 1) /\
  Z.b2z (0 <? Z.land r 18446744073709551615) = (if r =? 0 then 0 else 1).
Proof.
  intros r R. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change (2 ^ 64) with 18446744073709551616.
  destruct (Z.eqb_spec r 0) as [->|NE]; [split; reflexivity|].
  pose proof (mod64_nz2 r R NE) as L.
  pose proof (Z.mod_pos_bound r 18446744073709551616 ltac:(lia)).
  replace (0 <? r mod 18446744073709551616) with true by (symmetry; apply Z.ltb_lt; lia). split; reflexivity.
Qed.

(** the two pure answers the inlined arithmetic computes *)
Definition cbound16 (cb : Z) : Z := if 16384 <? cb then 16384 else cb.
Definition lvl11 (b : Z) : Z := b mod 11 - 1.

(* ===================================================================== *)
(** ** + 0x0dc8: the two NULL tests, stage_bytes(V, sc_in, 8192, K_RAW)  *)
(* ===================================================================== *)
Lemma u1_s0 : forall (Q : machine_state -> Prop) (SP sin sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (* sc_in = NULL: skip *)
  (sin = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* sc_out = NULL: skip *)
  (sin <> 0 -> sout = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sout) (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* both live: at stage_bytes's entry *)
  (sin <> 0 -> sout <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 sin)
                      (Z_to_bv 64 8192) (Z_to_bv 64 1) x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_stage_bytes) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SIR SOR MI SI SO K0 K1 KC.
  unfold U1_ENTRY, U1_RET_STAGE, P_ACCT, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 8) with AddrU.d_sc_in in SI by reflexivity.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* ld a1,8(s8) ; li s10,2 ; bnez a1 *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec sin 0) as [Z0|NZ0].
  - subst sin. br_f B0. try clear B0. (* j + 0x2944 *) zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0.
    (* ld a0,16(s8) ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec sout 0) as [Z1|NZ1].
    + subst sout. br_f B1. try clear B1. (* j + 0x2944 *) zstep. exact (K1 NZ0 eq_refl).
    + br_t B1. try clear B1.
      (* add a0,sp,504 ; lui a2,0x2 ; li a3,1 ; jal stage_bytes *)
      zstep. zstep. zstep. zstep. exact (KC NZ0 NZ1).
Qed.

(* ===================================================================== *)
(** ** + 0x0df4: back from stage_bytes: s0 = n ; jal compressBound(n)     *)
(* ===================================================================== *)
Lemma u1_s1 : forall (Q : machine_state -> Prop) (n : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_CB) x2 x3 x4 x5 x6 x7 n x9 n x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_compressBound) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 n x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U1_RET_STAGE, U1_RET_CB in *.
  (* mv s0,a0 ; jal compressBound *)
  zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x0dfc: back from compressBound: s1 = bound ; jal dsl_flag(V)    *)
(* ===================================================================== *)
Lemma u1_s2 : forall (Q : machine_state -> Prop) (SP : Z) (cb : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_F1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 cb (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_flag) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 cb x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_CB) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U1_RET_CB, U1_RET_F1 in *.
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_flag *)
  zstep. zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x0e08: the first flag: the bound (capped) or the bounded u16     *)
(* ===================================================================== *)
Lemma u1_s3 : forall (Q : machine_state -> Prop) (SP f cb : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  (f = 0 \/ f = 1) -> 0 <= cb < 2^63 ->
  (* flag set: dlen = min(bound, SC_OUT) in s1, at + 0x22d8 *)
  (f = 1 -> forall (z10 : word),
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (cbound16 cb)) z10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U1_MID) fc None m (seg_rom psegs))) ->
  (* flag clear: dsl_bounded(SC_OUT) inlined: the low byte's dsl_u8(V) *)
  (f = 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_LO) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 cb) (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 cb) (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_F1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros FR CBR K1 K0. unfold U1_RET_F1, U1_MID, U1_RET_LO in *.
  (* bnez a0 *)
  zstep.
  destruct FR as [-> | ->].
  - (* flag clear: j + 0x2294 ; add a0,sp,504 ; jal dsl_u8 *)
    br_f B0. try clear B0. zstep. zstep. zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0.
    (* + 0xe10: lui a0,0x4 ; bgeu s1,a0 *)
    zstep. zstep.
    destruct (Z.lt_ge_cases cb 16384) as [CL|CL].
    + br_f B1. try clear B1. (* j + 0x22d8 *) zstep.
      replace (Z_to_bv 64 cb) with (Z_to_bv 64 (cbound16 cb))
        by (unfold cbound16; destruct (Z.ltb_spec 16384 cb); [exfalso; lia| reflexivity]).
      exact (K1 eq_refl _).
    + br_t B1. try clear B1. (* + 0xe1c: lui s1,0x4 ; j + 0x22d8 *) zstep. zstep.
      replace (Z_to_bv 64 16384) with (Z_to_bv 64 (cbound16 cb))
        by (unfold cbound16; destruct (Z.ltb_spec 16384 cb); [reflexivity| f_equal; lia]).
      exact (K1 eq_refl _).
Qed.

(* ===================================================================== *)
(** ** + 0x229c: back from the low byte: s1 = it ; the high byte's dsl_u8 *)
(* ===================================================================== *)
Lemma u1_s4 : forall (Q : machine_state -> Prop) (SP : Z) (b1 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_HI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 b1 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 b1 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_LO) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U1_RET_LO, U1_RET_HI in *.
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x22a8: the u16 (lo | hi << 8) mod 16385 (the 65533 reciprocal) *)
(* ===================================================================== *)
(** clang's reciprocal for x mod 16385 on [0, 65536): q = (65533 x) >> 30 *)
Lemma u16mod_core : forall X, 0 <= X < 65536 ->
  0 <= X * 65533 / 1073741824 <= 3
  /\ Z.lor (X * 65533 / 1073741824 * 16384) (X * 65533 / 1073741824) = X * 65533 / 1073741824 * 16385
  /\ X - X * 65533 / 1073741824 * 16385 = X mod 16385
  /\ 0 <= X - X * 65533 / 1073741824 * 16385 < 16385.
Proof.
  intros X XR.
  pose proof (Z.div_mod (X * 65533) 1073741824 ltac:(lia)) as DM.
  pose proof (Z.mod_pos_bound (X * 65533) 1073741824 ltac:(lia)) as MB.
  set (q := X * 65533 / 1073741824) in *.
  assert (QR : 0 <= q <= 3) by lia.
  assert (QX : q * 16385 <= X < q * 16385 + 16385).
  { assert (q = 0 \/ q = 1 \/ q = 2 \/ q = 3) as [E|[E|[E|E]]] by lia; rewrite E in DM |- *; lia. }
  assert (XD : X / 16385 = q).
  { symmetry. apply (Z.div_unique X 16385 q (X - q * 16385)); lia. }
  split; [exact QR|]. split.
  { assert (q = 0 \/ q = 1 \/ q = 2 \/ q = 3) as [E|[E|[E|E]]] by lia; rewrite E; reflexivity. }
  split; [| lia].
  rewrite Z.mod_eq by lia. rewrite XD. lia.
Qed.

Lemma bv_wrap32_small : forall z, 0 <= z < 2^32 -> bv_wrap 32 z = z.
Proof. intros z H. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with (2^32). apply Z.mod_small. exact H. Qed.

(** the register s1 at + 0x22d8 as zstep leaves it, rewritten step by step (each sentence small) *)
Ltac u16mod_solve x y :=
  let Y8 := fresh "Y8" in let XR := fresh "XR" in let QR := fresh "QR" in let LQ := fresh "LQ" in
  let QX := fresh "QX" in let QB := fresh "QB" in let X := fresh "X" in let q := fresh "q" in
  assert (Y8 : Z.shiftl y 8 = 256 * y) by (rewrite Z.shiftl_mul_pow2 by lia; lia);
  rewrite Y8;
  rewrite (swrap32_id (256 * y)) by lia;
  rewrite (Z.mod_small (256 * y) 18446744073709551616) by lia;
  replace (Z.lor (256 * y) x) with (x + 256 * y)
    by (rewrite Z.lor_comm, <- (lor_shiftl8_add x y) by lia; rewrite Z.shiftl_mul_pow2 by lia; f_equal; lia);
  assert (XR : 0 <= x + 256 * y < 65536) by lia;
  pose proof (u16mod_core (x + 256 * y) XR) as (QR & LQ & QX & QB);
  set (X := x + 256 * y) in *;
  rewrite (Z.mod_small (X * 65533) 18446744073709551616) by lia;
  rewrite (bv_wrap32_small (X * 65533)) by lia;
  rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 30) with 1073741824;
  set (q := X * 65533 / 1073741824) in *;
  rewrite (swrap32_id q) by lia; rewrite (Z.mod_small q 18446744073709551616) by lia;
  rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 14) with 16384;
  rewrite (Z.mod_small (q * 16384) 18446744073709551616) by lia;
  rewrite LQ;
  rewrite (swrap32_id (X - q * 16385)) by lia;
  rewrite (Z.mod_small (X - q * 16385) 18446744073709551616) by lia;
  rewrite (Z.mod_small (X - q * 16385) 65536) by lia;
  exact QX.

Lemma u1_s5 : forall (Q : machine_state -> Prop) (b1 b2 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= b1 < 256 -> 0 <= b2 < 256 ->
  (forall (z10 z11 z12 : word),
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 ((b1 + 256 * b2) mod 16385)) z10 z11 z12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U1_MID) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 b1) (Z_to_bv 64 b2) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_HI) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_U_A01_proof ()) [] "#'kCp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10p-0pB1000g0017S11Q11g001US12g0028S13g002VS14Q!s%1g003;S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g003`S1=Q12Q13Q!sP%>O1O1!tM+4BQ!t:$4nS1?!t1$!t%&@O1S1AQ1<O2!se'!t,$BO1S1CQ1<!s%wg005SS1Dg005nS1Eg006JS1FfQO2g006hS1GfQg007DS1H!v3':!u$%IO1S1JO2O2S1KQ1K!s|/7bS1Lg008cS1MfWg009kS1Ng00:mS1OfQfPfOfNfMfLfKfJg00;oS1PQ1;g00<US1Qg00=5S1RfVg00=RS1SQ1JfUO2O2Q1HQ!v[&!s%/IO1!s$'S1T!s,%!sV$f2f1f0fGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5OOfSQ!tW'=oO2fRg00?ES1VQ1<O1S1WfTg00?gS1XQ1MO1O7O3i203z12pB1120i213z11!s3$1i223z10!s3$2g00A0S1Y!vB%AN!t7%fSO2S1Zg00BWS1[Q1Ag00CAS1\Q1A!ub$!y^$]g00CdS1^!s<$]O2O3S1_O2S1`O2S1a!s{%DWS1bQ1<f0!u<+E1S1cQ1Bg00EXS1dfT!se%!x#$eO3i231bpB0123Q1YQ11fSQ11Q!sm$!sk%Q!sf$Q1df0!sa&S1fO2Q!sd%41z!sd$4g00F8S1g!s^6S!tA-hO2Q1[!sE$ZO2S1ig00FRS1jfSg00GeS1k!tP$g00HlS1lg00ILS1mO1g00J8S1nQ!s3'XS1oQ11f1O2S1pg00K6S1qQ11!sE$KTS1rg00L8S1s!s;'LcS1tg00MBS1uQ1ug00MbS1vg00NBS1wQ!sQ&Q1tQ!sG$Q!sB%fS1x!sB:OJS1y!u#%P5S1z!v\$FO2S1{g00PXS1|g00Q?S1}!sA$5O2S1~O4g00QbS20O7S21Q!t,9Q!t$$Q1~g00RBS22Q!t-&JO2S23O4Q20O7O7S24Q1VQ1uO1Q!u;9Q!t2EQ!za$RiS25!s7$!t8%H!#4U,26O2S27Q1;O3S28!tM+O8g00SL!t+,vO2S29g00Snf0f2Q1gg00T`S2:g00U@S2;O2Q1bQ!s6%`f0f2O2Q2;O3dg00VL!vb%f1O3O4S2<i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!zV$8S2=!su$DQ1EQ1Ff0O2S2>Q1Gf0Q!#4o%2?!sE,1O2S2@Q1Gf1g00VkS2AQ26!u~$:O1S2BO2S2CO2O2!#7|$!~:$8S2Df0fTf2O2i297__arith!t]$9!{`$6!|`8Q1i!|%+Q1hO3e!sM=`!sM7a!s5%g00WHS2E!sU$;g00X3S2Fg00X[S2Gg00YGS2HQ1Z!{k$YoS2IQ1A!sT$_O3S2JO3O3S2Kg00ZZQ1ZQ1_!u&-2KQ1hQ1<eO3g00[cS2LQ1MfVQ1O!#7o0fI!#5&%UO2S2M!s3&TO2S2NfH!#7%Hf4OOfR!uw'H!#80,?!#8E&?!s%14!#8],?!zi+OO1S2PO1S2Q!#8h+O1S2R!s/'S!s<+2S2TfQQ1WfSQ!#7~%Q1\!v=$H!tF4!t^/4!tO4!s8/8!tC,U!tR/!s9%V!s95WQ1^Q1BQ2WO2O3S2Xg00]0S2YQ2GQ!#8_+4Q1@O1S2ZO1S2[Q!#8b%HQ!sy$2O3!sQ&!sA0U!sA'_O4S2\!sn$6O1S2]Q1Ng00]\S2^!x[$!s+?g00^I!#;P$2_g00_6S2`Q1<f4O2Q2_O4Q!s5%DO2S2a!s8/JO2S2b!sr'_!s<&<!s]&S2c!sP+NO2S2d!tJ1!sV'@!sV+e!s8&HO2S2f!sN38!sN+gO4S2h!t'+PO2S2i!uU7!sa'B!sa+j!s8%Q2MO2!sL3:!sL+k!t&+LO2S2l!s|9>!sV+m!s8&FO2S2n!sN36!sN+oO4S2pO4O4Q1W!w\=!s_'C!s_+q!s8&IO2S2r!sN3;!sN+s!u/+MO2S2t!s~9?!sV+u!s8&GO2S2v!sN37!sN+wO4S2x!t'+OO2S2y!u1?A!sa+z!w8&1e!w859!sL+{!t&+KO2S2|!s|9=!sV+}!s8&EO2S2~!sN35!sN'30O4!s$%!#4,5?Q!#35/31!#351O7Q1gQ1=Q1CO1S32!t'$CQ2XO2S33!#;3$32g00_XS34Q1MQ2TO2Q33O3dQ1g!#;O$`ZS35O2S36!#;b'a:S37Q2XO1Q35!sR&1=g00b:g00bZS38Q1!t`$9O1S3:Q2`Q39g00cFS3;Q!sD$Q2\Q2]O4O2S3<!tY&:g00cfS3=!t&&<!#<h$dWS3>Q!#I=&eaS3?Q10Q1N!z?=!s+$30Q2~!~M&|Q2}O4S3@Q!xe,zQ2rQ2{O4S3A!x++QO2S3B!st1!z{&!#90%VO2S3!{@$!zk$tQ2xO4S3DO4S3E!{}C!#4,$S3FQ2bQ!#3f$dQ2hO4S3GQ!~b3!~J&f0O2S3HQ2kO4S3IQ2lQ!}:%O4fSQ31fRQ1WfT!xd,O2i2:1tpB012:Q!#<o&Q2FQ2GQ2HQ2NO1Q!#<M$Q1ef0O5Q!#Iw&fiQ1dg00h0S3JQ13Q14Q2ZO1O1S3KQ1\Q3K!z?$8O1S3LQ1^Q3KQ3LO2O3S3M!#Lv$2PO1S3NO2S3OO1S3P!vZ$!#Ix-!#<10TO1S3Q!t2%RO1S3SO2S3TO3!#Iw&g!x<$T!y<%!#?n'3OO2Q3T!#?^+3P!s5&!#?Y,hXQ1B!u'$3!tf&UQ3MQ1PQ3UQ1FO2O5O3S3Vg00i@Q3MO1!#?G'3VQ3T!#?G$Q!#?B$!xI'!xU/!w}=!#K62U!#Kn&3WO2S3XO2!x@$!x=,S3Y!x@9!#>53!#>81!s//9!#=O'3Z!#=b33!#<k$BQ3[!wx%\g00j!#=\-?Q1@!sQ%]!#=>+!sp$2O3Q3MO2S3^Q2]!}49!|m3`!x#'S3_!|x$O4Q3BQ3D!#96$!uf&!y%6!#56'!x~$`O1S3aO1S3b!#5E-c!{_4Q1gQ!#5='3\O2S3d!#5=&Q!#58$31O2Q3dO3dQ!#5$&Q37Q3\!#4{-!#4a&Q!#4\'!uk$!#4\$e!#4\&Q3=!s^&e!su$!#4R%Q!#4MI2oQ2n!#4M%lQ2mO4S3fQ2iQ3I!#4<'RO2S3g!w&1F!#4</!yb$hO2!#3S1i!#=8D!#5q$S3j!#5t&Q2yQ3AO4S3kQ!#5Y?!{:,V!{:+lO2S3m!#5l1O4S3nO4fTQ3cfSQ1WfU!#4T-!#4O%!|w$!#44/k3S3oQ3XQ3CO2S3pQ!#3G2g00l9S3qQ1QQ3l!yR7!s%~!s%H3R!}43!s$/S3r!sE?!s$MS3sO2fW!wJ%t!#61+YQ11!v;$WQ2CO2!#Y323qf0!#X?%3h!#O%%!se+4!#Yi%V!s\5!w6&2CO2f0!s\4g!sQ4WQ!tn$V!tn%u!#Y\'!xF%vQ1jfVQ1kfVQ2=Q2Df0fWf5O2!#QY0!sX%XO2S3wg00lVS3xQ3W!#7Q,!tB+3wQ3v!tf%uO3S3yeQ3y!#8n'p!s<$eg00mgS3zg00nOS3{!z#&3S3|g00o;S3}!z:'!#8[+|Q3u!#8[/X!|e6!}v%!s8&jQ3_Q2k!#5K$gQ3iO4S3~Q1WQ!{z;!#OE64!s244!sA7!s+26O1S40!y=-4!yP542!s953!#8n%43O2O3S44g010CS45Q3{!#O#5!si$!#OB8!t?$!sA,1HQ40O1S46!sI&46O2O3O4S47!#9E/!v@%!s2&!#46<3t!#3q3!vr$!#GI4!#9&/48!#453!#9&/44O2S49!#9&2cO2Q49!#9&244!#9&@!uP$O!sx$:!#9&-!s^$4:!#9&WwQ2v!#9&%tQ2uO4S4;!vC-q!z2$s!z2$!#98$SO2S4!zd2!#@//fX!|>$!#8O/4=O4S4>!#98B!#:\$S4?!#:_&!{d02b!#F0$4@O4S4AQ!#:f43HQ2cO4S4B!#:W&!x4$UQ48fTQ1WfV!#8|6zQ3{Q3mQ3hO3Q3t!#9/-10oQ3TQ3JQ3UQ1\!s+$HQ!#A\/!s%8!#Z<$4CO1S4DO1S4E!{{/F!s,%GO1S4HQ1^Q3UQ4H!|/%IO2S4JO2S4!#n&$!#Fd3!tJ4!su%!t-/LO2S4M!#Fm14M!#Fm1!#<b%R!#5f&TO2Q4J!#7b%4M!#G,+4K!s5&!#Io,g0128Q2HQ3TO1Q2E!v8$BQ4IO3O3O3S4Ng012dQ3TQ4I!#5M,4NQ4M!#5M/Y!x,&!y4/!xK8!#>n-!#8\$!#>t'W!#>t&4OQ3sO2S4PfXO2S4QO2S4R!#@[1O4S4S!y,9!#^NB!#5u14!s>94G!wT/T!we1O1S4!#^f44V!#6#&V!xv%Wg013m!#5C%!#Gb-4U!#5^/!sA0T!sA&4IO3S4X!#G};!~A2!vx%4MO2S4Y!~L'4<Q4=!#C{$!vL&!#G}5?Q3aO1S4!#J8+2S4[!|z4!#5i0WO2S4\!#5i148O2Q4\!#5i3W!#5iAX!#5i']!#5i/WO1Q4]!#5iWgQ2f!#5i%dQ2eO4S4^Q3gQ4B!#5['TO2S4_!vr1?!#5[/Y!#5[$!#4r%!#4a$`!#GjD!#72$S4a!#75&!wo1|!wd$S4b!wg%!sd/!#7'0!|03X!|0&!#Au$YO2S4cO2S4d!#7P1O4S4eO4fVQ4[fUQ1WfW!#615!}|$!#5~/4YQ4R!yY&fQ!#4g4SQ4cQ!#4G$gO2S4h!#E014Q!#DJ21Sf0!sX&iO2Q!sX+!#DE01SQ4Q!sM$O2S4j!#D>'4RO2S4kQ1jQ4Qg015`S4lQ4PfXg016gS4mQ4OQ3sQ1lQ1mO1Q!#vo'182S4n!#r@%!#ve$!#ss:!#sp@{Q!#tw'!#4B$oO!#sP$S4p!saA4oQ1|Q!#t$,Q29Q2<!#rv$!#rj$!#ra$Q1DQ1GQ1F!t0&qQ1EQ3sQ!#qp$f0!#Fu$S4rO3Q1kfX!#G;'Yf7!#G;,4!#qp4SQ4k!vu&Q4j!#qh3!sE$!w0&M!#9%&!sM-4f!s5%g018PS4sQ1;g019:S4t!y>&4S4ug019f!yN'!#8q+uQ4j!#8q/Z!|;6!}I%!{a&FQ4YQ2c!#4f$_Q!|w'!{0;!#G=B!#84:!#G=4?!#]b&4v!#7s-w!#8-4x!s95y!#8A&y!#8A$zg01:mQ4t!#8%6x!#G?<w!#8_<v!sA%O4S4{!#8\<!vi1!#8\%!#UY&!vq8!#G<4!#8Q0|!#3B3!#8Q0zO2S4}!#8Q2[O2Q4}!#8Q3z!#8QA{!#8Q'~!#8Q/zO1Q4~!#8QW{Q2r!#8Q%yQ2zO4S50!#6o+3jQ3H!#f~$51!#8b'UO2S52!vx1a!#8b/Z!#8b$!#7|%4bO4S53!#8bD!#:'$S5!#:-+55!wx1l!#Fu$56!ws%!tQ0?!#8e>Y!#8e/ZO2S57!#:W458O4S59O4fWQ4|fVQ1WfX!#8e6s!~o$tQ4d!~A$Q4h!#8s/;YQ4hQ1[!z\$!#x6,4DO1S5:O1S5;!z{&5;!{z$5<O2S5=O2S5!x1%!#9L0!$1h$1<bS5?g01=BS5@!uP$QQ1SQ57!#96$5A!#5u$5BO2!t#%2O2S5C!#X'44g!#X'7!vM%5?Q!t+$f0!sm+S5DO2Q!sp+!#:91!s\0!t,&3s!v}$!tT,E!#:Q+hO2S5FQ3xQ4g!#W23!st25FO2S5G!so+Q5E!$&585?Q5GQ5=!sM65>!s5&!#IN0=hS5HQ2HQ4hO1Q!$%y'5<O3S5IO3O3S5Jg01>TQ4hQ5<!#7a,5JQ5E!#7a/[!{:6!|Y2!z]/5AO2S5K!#?{%O4Q52Q53O4S5LQ1WQ!zB;!#I,B!#X&:!s815:!#7D,5M!s3/N!s/'OO!#7m25P!#7m%5P!zq%QQ2YQ5H!#75&N!#75+!sd$!#7P8!t=$!se$RQ5<O4S5S!#7V/!uv%!vd05!#7\55C!#7\/58O4!vP$!#7V2!#I4'`O1S5TO1S5!#KZ+2S5V!~C4!#7f/5QO2S5W!#7f2|O2Q5W!#7f25Q!#7f@!u`$O4O2S5X!#7f-!s^$5X!#7fWkQ2b!#7f%iQ2jO4S5Y!#5p+!#5j11S!#5m2Z!#5m/[O2S5Z!#3R%!s3$\!#5x%!#8J'VO2S5]!wf14!#8J/[!#6U$e!#`J$56O4S5^O4S5_!#8MB!#:#$S5`!#:&+aQ4<Q51!|-%!sV/!#9g0Q5!#9h6b!y&$XQ5VfWQ1WfY!#7p5!#x1-!~k%5KO1Q!~]%Q5C!#7}/?]S5cQ5KQ1[Q13Q2OO1S5dQ1\Q5dQ!#7x$!s/$!{F%eO2S5fO2S5!#6&$!#7x/5?Q1QQ5[!#7W%h!s\$S5iO2S5j!#7V45A!#7V75?f0!s`&kO2Q!s`+!#7F05?Q5B!#7o'l!#7-'5KO2S5mQ3xQ5A!#7-35?Q5m!s\&Q5l!#6s2!sE&f!sE45g!s5&3zQ5HQ5KQ2IQ5d!sZ$eO3S5nO3S5og01@eS5pQ5KQ5e!#6Y-oQ5l!#6Y/\!z#'!yX4!y6%!s2%3!#y36!#9=+h!#:',!#6t0!yB$q!y@9!#Gg<!#6h0!#66+!#n\3S5s!#66&s!y/%tg01AoS5u!#6;,!#5x-r!#6;%5RQ5eO4S5v!#FP;!~K85j!}l,5]Q5^!#BX$!uZ&!#5x2?Q!#5h0w!|;4!#5h0tO2S5x!#5h15VO2Q5x!#5h3t!#5hAv!#5h'y!#5h/tO1Q5y!#5hWsQ2|!#5h$3BQ2qO4S5z!#3D+4aQ3HQ2u!#5%,WO2S5{!vu1`!#5%/\!yI%z!#W2-3jQ2t!#GA%|O4S5}!#F^D!#7P$S5~!#7S&!#7P<!#B13!#7b4[!#7b/\O2S6!#VF$!#3Z$61!#CD+6!s'$3!y,0!uf0!#7i/Q60!#7j3O4S64O4fYQ5wfXQ1WfZ!#h085HQ5\Q5nO3Q5j!#6</B[S65Q5jQ1[Q!#64'!#G>%CO1S66O1S67!#6D%67!|;$68O2S69O2S6:Q!#6D31dQ5?Q61!#5Z$6;!s\$S6<O2S6=!#6D15i!#Fl3df0!sX&>O2Q!sX+!#F\1dQ5i!t]%2S6?!#6<+jO2S6@Q1jQ5ig01CcQ5hQ5;Q4m!#7~$Q!#W4$!#Ym0Q!#Yh3!#YQA1|!#YQ%!x9$!#Xv$!#Xt<EQ1F!sP$!#Xa'6A!#XD6dQ6@!uJ&Q6?!#Gw3!sE%9!sE46:!s5&3zQ2GQ5j!#8&+68O3S6BO3S6Cg01DmS6DQ5jQ68!tL-6CQ6?!#8&/]!|96!}f2!zX0!xV$E!#>%%O4Q5{Q!}0'!z^;!#7jJ1?!s>?66!#7y,6F!#8436G!s95H!#8G%6!#oY$6IQ5u!$I1+!#8B-!sd$!#GW8!t:$2O3Q68O4S6J!#8Z<!vU76=!vJ?!#8Z2!#8]$TO1S6K!u?+2S6L!~Q4!#8b/6IO2S6M!#8b2wO2Q6M!#8b26I!#8b@!uX$O4O2S6N!#8b-!s^$6N!#8bWcQ2l!#8b%gQ3FO4S6O!#5Z+54Q3HQ2e!#8b,XO2S6P!v}1~!#8b/!#6y$!#7k4d!$3V$6QO4S6R!#8bD!#:J$S6S!#:M&!{b<!#8bF\!#r~&6T!#8T%Uf]O2S6V!#8h-W!#8h,!u`$Y!y;0!ul0!#;P/Q6VO2S6Z!#;T,5|!#8k$[O4fZQ6LfYQ1Wf[!#8k82GQ6EQ6BO3Q6=!#8k+Q3oQ6=Q63O2S6\Q!#853!u[&!#8;$W!u1$!#7^%]!uH&^Q1QQ6X!s4&_O2S6`O2S6a!#Gq46<!$1NB6Y!#DS%!se+4!se-2!se:!sC$]!$1W-!se/!$1W36<!t{$!sy&!#X|$O2S6b!#9W'!v,%cQ3xQ62!#Hm$!s>%=O2S6d!s>$<!$1A66dQ6c!tP%bO3S6eeQ6e!#7i'\!s<$e!#~L%!w=%3S6fQ3}!wK'!#7V+fQ6b!#7V/^!{,6!|Z2!yF0!z;$g!#?3%O4Q6PQ!{|'!yI;!#i'T?!s%-!s>'2PO1S6h!#73+i!#7F4j!s95k!#7Y&k!#7Y$lQ!$18-!#7>/j!#7Y<i!sA1!#Xh&3N!#hr%6m!#7l;!vk86a!v`?!#7l2?Q!#7d0n!}J4!#7d0lO2S6o!#7d16LO2Q6o!#7d3l!#7dAm!#7d'p!#7d/lO1Q6p!#7dW}Q2t!#7d$4<Q3jO4S6q!#4V+5`Q3HQ2z!#7d,YO2S6r!vu1S!#7d/^!#7d$!#6m3y!$28$6sO4S6t!#7dD!#9L$S6u!#9O&!{p<!#7dF]!#IH/^O2S6v!#7^-w!#7^,x!#Hq'O4S6yQ!#:L?Q6vO2S6z!#:P,6Q!s`%{O4f[Q6nfZQ1Wf\!#7^83{Q6gQ6YO3Q6a!#IK/F7Q6Z!z^$S6|Q1!#i/:G?S6}Q6v!#7q0w!#7q+!#5c+x!#5c%S6~!s,$70O2S71!#7o16V!#i286}!#7m'!up&~O2S7!#UM%O2Q!sp+!#7z&6`!sp;Q6v!#7p$!s]2g!sQ7VQ6!$kX%S73!#7j+aO2S74Q1jQ6`Q4lQ6^Q6_Q4mQ6]!#JA'4m!#:Y$!s4$!#H|&!se%ZO2S75!se$V!se$Uf]!sV$T!#K#+kf]!#{5'^f<!#{5@!t~'75Q74!uR'3O3S76eQ76!#8t'|!s<$!#jP2G\S77Q2HQ6ZO1!s-$aO1O!se$8g01HH!x{'!tE+78Q73!#98/_!|Y6!~-2!zx%7!#S{&O4Q6rQ6tO4S79Q1WQ!zs;!#j<<!#Il1!s5+4!s>7!sb/!#jH'S7!#jS-7;O!#9127<!s95=!#9D%7=O2O3S7>g01IPQ77Q!#z|4!sf$!#{?8!t<$!#9a8!td$!#9K$7?!#9K/!vI%!v~&!~~=71!~s4!v{$!#9K2!s%>?Q!$pb0!ur%@O1S7A!s8+2S7B!#3j3!#9~/7>O2S7C!#9~2nO2Q7C!#9~27>!#9~@!v'$O4O2S7D!#9~-!s^$7D!#9~WmQ2d!#9~%_Q4?!#<z$!#6m7!#5<-!#887^!#88/_O2S7E!#88,7F!#5p5!#9817F!#8\+7G!#63&7HO!#K^&!#;U'ZO2S7I!}#1u!#;U/_!tZ%!#:^3i!#|t$7JO4O4S7K!#;UB!#==$S7L!#=@&!~56!v@%7GO!~=,S7MQ!#=F43H!#=7'6s!zV&\Q7Bf[Q1Wf]!#l;A!#4V%z!#4V$72!#4V$Q71!#K=,65Q71!#\}56hO1S7NO1S7O!#\}%7O!}x%PO2S7QO2S7RQ!#;44d!wn,6}Q7EQ!wU%S7S!xF&T!so$S7UO2S7V!#Kc470!#}-8df0!tQ%2Q!s]+!#]=3!sf%!yE$!sR%S7W!#:$'7!}9$XQ3xQ70!#|c4dQ7X!t0+W!#[W57XQ7Q!sE47R!s5&!#OC$71!#[W+7PO3S7YO3S7ZQ6DQ71Q7P!#8h-ZQ7W!#8h/`!xj&!y~/!y08!y_0SO2S7[!#CT,!yC?!#[RB!#8X4!s>77N!#5?-\!#5R4]!s95^!#8Y&^!y_%_!#[R/!#8</]!#8W<\!#|'%7`Q7PO4S7a!#8B0!vXI7V!vM9!#8B2?Q!#7g0b!}14!#7g0_O2S7c!#7g17BO2Q7c!#7g3_!#7gAa!#7g'd!#7g/_O1Q7d!#7gWuQ2y!#7g$52Q4a!#?>$!yl8!#7gC_!#7g/`O2S7e!#7g-f!#7gEf!#7g,!$/W&S7hO!#Ka&O4S7i!#7j%[O2S7j!uE07L!#7j/`!t]%!#6s23B!#|9$7k!sw%l!#7jB!#;%$S7m!#;+C7g!#9b,S7nQ!#9[43H!#9L'!#9;$O4f]Q7bf\Q1Wf^!#[l;7[Q7YO3Q7V!#7U,5cQ7VQ!#6|$oQ!#6|4Q!#6|0eQ!vj%S7p!w[&qQ3S!s8%r!#6y5UQ2CO2S7sQ!#|T6!#5r&r!#[Y47TQ!%7{$6}Q2B!sP&!#7k3f0O2S7t!sh0!#7f-!sn$!tn'uO2Q5?Q7s!st$g01J<Q7TQ7Og01KGS7vQ!#>1%!#la%7G!s1+!ua%w!s4&!z55!{58`!{50aO2S7x!{5/y!zi-z!s:&{!%:Q,000Q7vQ!w0&!tc'pO2Q!tX56}!tL3a!tL0bO2S7|!}967|!$,q$7}!tP&~!|sF~!u0,80!|s'81!t=+S82!u>5!tD%7y!#bI,83!uQ/83!uQ3!#31<b!#ej&84!uW%cO2!vz,!u92!vr6}!vr0}!tG3!t>4c!vl0dO2S85!x:-86!t25!th&!uS'4!w~81dfd!t%/S87!sp1g01L8S88!xV,85!x5086!wwE86!ww+!v/&!s1+g01LY!|a$1Q3sQ1FO3S89O1S8:!s<&!yw/87feO2S8!#7s68;!v//<!tdF<!td7S8=Q1R!wI$sg01M2S8>Q8=!sH&Q1Q!s3,O3!vB+MOS8?!s@'Q4q!%DZ'Q!|1>e!xC0fO2S8@!uO7@!uO/A!uOFA!uO9B!si&CO2Q1GQ8C!sD&!u<+N6S8DQ!sN&Q1G!wX&2S8E!$Ss%3s!uG?f!uG0gO2S8F!uG7F!uG/G!uGFG!uG9H!si&I!{M%8I!%,Z$!uG-]S8JQ!sN&Q89!yi&8>!u9<g!u90hO2S8K!u97K!u9/L!u9FL!u99M!sW&F!yc-OCS8NQ!sA'!u++!w?>h!u+0iO2S8O!u+7O!u+/P!u+FP!u+9Q!ti&Q!u+/iS8Rg01PES8SQ!sI&S8TeQ8TQ!#3G'1dfi!t{/Q!~F21dfj!#6Z'U!}@+Q8>Q8U!tR&Q1Q!s3,!tP'Q8?!s;'!}691dfk!t$+V!tl&W!{q&!$|H$!yP'Q8DQ!sI&Q!{a81dfl!sr+!#tP%8Y!zD&Y!zD0Q8JQ!sI&!z?61dfm!so+Z!wM&!xz+Q8NQ!s<'!xu51dfn!sb+!$>s$Q8[!sb,RQ8SQ!s?&S8\eQ8\!wN$!#:t<o!y]0p!#:q=!w}-!su=p!su0q!su9S8]!xT1!#xM$!xT&!s3'!xT0!s;%!xT4!tW=q!tW0r!tW;^!vI&_!y'&_!tK&!y'-!sI%!y'4!tI=r!tI0s!tI;`!tI&a!yZ&a!yZ5!sI%!yZ1!tF=s!tF0t!tF;b!s8%!z12b!t92!uYAt!t90u!t9;c!s{&c!z`3!s?%S8deQ8d!z`$!t14u!t10v!t10!zH,!s]4v!s]0w!s]&S8e!z01e!sF$!z0&!s3'!z00!s;%!z04!t?4w!t?0x!t?+f!uY&g!yp&!#P$&!yp-!sI%!yp4!t14x!t10y!t1+h!t1&i!yX&i!yX5!sI%!yX1!t-4y!t-0z!t-+j!sc%!y@2j!sy2!u%8z!sy0{!sy+k!sc&k!y$3!s?%S8leQ8l!#92+!#L]@{!t40|!y:/!#:c0!#9i2!s}A|!s}0}!s}8S8m!yh1m!sF'1Q!s3,!yh0!s;%!#:H8!t_A}!t_0~!t_:n!va&o!z0&o!sG&!z0-!sI%!#;#8!tQA~!tQ/p+01@!tT:!#TS%8q!zS&q!zS5!#Pl%!#;a4!tQ@!tC$!tT3A!tT:r!t1%!zy2r!tG2!urI!t6$!tG3B!tG:s!t1&s!{G3!s?%S8teQ8tp-0!tN$!$DC11p!$D>+r!$D>8!s=94p!%lVDg01QQ!sB7f3O6O7S8uO8!sl+21O8!$E5:pB0128i2;4__p!%jl$;!uG&!{B%2@f!x_,2@!s/%!%j/$!s+$;f0Q1G!w%,!#F[3p+01C!w83DO2S8!$#`0!wt%8!$&;-8w!#FaEw!#Fa6!sf&!$$F$Q8xfMO3!#|q$!#O=C!y#$!t~3CO2S8y!t~7y!t~/z!t~Fz!t~<O2ei2<3H28!ty$<i2=3H27!s3$=i2>3H!w|&>i2?3H!x7&?i2@3H24!s3$@i2A3H2!ub%Ai2B3H2!$#b$Bi2C3H21!s3$Ci2D3H2!$Jn$Di2E3H19!s3$Ei2F3H1!tP%Fi2G3H1!tP%Gi2H3H1!tP%Hi2I3H1!tP%Ii2J3H1!tP%Ji2K3H1!tP%Ki2L3H1!tP%Li2M3H1!tP%Mi2N3H1!tP%Ni2O2H!tO%Oi2P2H!tN%Pi2Q2H!tM%Qi2R2H!tL%Ri2S2H!tK%Si2T2H!tJ%Ti2U2H!tI%Ui2V2H!tH%Vi2W2H!tG%Wi2X2H!tF%Xi2Y1H!s1$Yi2Z7__sat3!sZ%Zi2[!s7&!sw%[i2\!s7&!t<%\i2]!s7&!tY%]i2^!s7&!tv%^!$P8D!%&za7OO2S8{!$PR&!s^@8!s^-2B!$Q/'!%'#F7O!#9}$7O!s`%!$QA'O4!$/>'7VO2S8|Q3xQ7U!$bX68|!#f/'u!$bX58|!#t{'!sE-7o!s5&!$W,$7VQ7YO3S8}Q5p!s4$!#tm-8}Q7!%Ju0a!#k^&!#k%,!#j37!$7}/dQ7q!#wU&8~O2!#jN1S90!#jQ8!$QLE!#t~6!#t\591!s952!#t\%92O2O3S93Q!$bL-!%J%'1HQ!sd$2O3Q!#tA&94!$@&57iQ!#n|:7rO!#nu+!#nd$Q1WQ!un&!#tA2!u;%@!t|-2S95!#me3!#tF/93O2S96O!#tF1bO2Q96!#tF293!#tF@!uU$O4O2S97O!#tF,!s^$97!#tFWeQ2i!#tF%]Q54O4!yK,!yE2!#8c$!#hZ&7{O2S98O2S99!yP&!$'{'\O2S9:!w91mQ3H!#r143g!$rW$9;!wB'!tw<_!#v?&S9<!#vBC7zO2S9=!#t{'Q!#tn?Q!$%s2xQ98!#<M+9>!|3'9?!yF4O4f^Q95f]Q1Wf_!$b6;8~!#s[%r!#s[$1!s%$DQ!&&}%!&'D&9@Q9@!#r<&Sf2!#r;%1]O2S9AO!#r6'1f0Q!&8V$!yv$BO!#r5'!#C#@!#66=g01R5S9C!si$~Q!&/_$27Q1>O3O3g01RXQ!sD%23Q1~O3S9D!$`bA!#BS$S9E!u,+!%>/$!u@%!u5$0!#K6%!sN$Ff0f3O!#:^$9Q1df2!up&Gg01S?S9H!s8$!$bvl1]!$bvJ1]!$bv,9IO3!#73%1Q9G!uA&!x-$JO!#w}&9B!ul-Q!#Bg:f0O2S9K!z#&Lf5O2S9M!#B_59M!#B_,9N!#B_D9N!#B_;Q3S!sY&Rf5!u4&4O2S9OO2S9PQ1UO2S9QO!#yd0!uGCf!#u9$S9R!u<%S!u<7S!u</T!u<FT!u<B!tuQf0!tj%U!tj7U!tj/V!tjFV!tjS3qf4Q9B!}~-Q9Pf0!sL'g01ShS9W!sQ+1df3!{i&X!~[13qf5Q!wv%Y!t321Sf3!|q$S9Z!t6,3qf5f0O2Q!sV,g01TD!sH$!t=%O!s,+9Z!ve$g!sC%!#M'%!sB%O2Q9EQ!}a$4!}a'O8Q9XQ9H!t{$Q!|+'R!ub&S9[g01Taf4f3!sw$!#POS2!&=h+24!#OJBQ11Q2?Q9!#O%/f0f5f3O!$J}%!#R$[8u!#P{M!#Ps/1DQ2>f1O2!#Pj<f4Q1JO2f4f2!#O'&O4O6Q3qQ9B!}V%\g01Uo!s5&!#40+[Q9\O3Q!yO%9PQ!{f:!yM$!{\04i!{T&]!{TF]!#3VG6!#3V%5O2O2S9^!#3S%_!#:@/1g01VQS9`Q1mg01W1S9ag01W]S9b!sD%XFS9c!s1&oS9dQ9dg01YNS9e!#DT$fO2S9gQ!sK$Q9eO2S9hO3g01YmS9iQ!sn$Q9h!sG'd!s%'fO1S9jO1S9k!#CG$lO3S9mg01ZYS9n!uJ$!tf$Q!sl'g01[ES9o!s1&nS9p!u;$JO2S9q!t/'jO2S9rO3!tH'!tE+e!t5%sQ9hO3O3Q9nO2!z9'!&&&$!%QK'\WS9t!t&$oQ11!#9G$uf!#:~'O4S9v!#YcC!#N$X1|Q!&Hb%!&F`%2S9w!#N,G9wQ22Q!&HO,!#Zt+!~+D!t{\g01]!#A|$~!#?{+9wO3O3S9x!u-Ix!%Ti,SO2S9y!u9+O8!#\8D_4__x!#Ck$_!tX$1Q!#CD%!#dW'Rf2!#5X%z!#Pf$9z!$5|%!~a+!~g1_f0f5f6f3f4O!#T'$9!su,9P!sk&P!sk&g01]XQ9^f0O2!sM$!sP'!#jO$9^!#:n$1HQ3rO1S9{O2S9|O2Q1EQ9|!#N}&!%i<$9}!{`$1D!#8}'!si$!sL$3QO1S9~O2Q!sd%!s>%UO2S:0O3!sZ,6}Q9^Q:0O2S:1Q9_!sB&!ta$:1!u3%:1!s`$!#3E'!u,51Rf7!#3J%6O2O2S:!#c;%!u6$:3!u6%:3Q!u%9:3Q!ty$!sO%!s6$!ty%4!ty2:2Q:4O2S:5Q1QQ:2!tf%!u%/5!u%&5!u%-!#??81Rf8!u&&!%&J$:6!#?G5:6!#?G,:7!#6qD:7!#6qD:6!u/&f0!vh69!td&!#L<$!ve-8!ve&8!ve:!sh+:!sh&9!uN%9!sk/:!w1&:!w1&:!w1&;!w139Q:;O2S:<!u$$9!w15<!w1&<!w10!ta:;!ta&:!ta%=!ta/>!ta&>!ta&>!ta&?!ta3=Q:?O2S:@!ta$=!ta5@!ta&@!ta+!xj<<!t_&!#jm$:A!xj7A!xj/B!xjFB!xjFA!xj-!vH7=!tg&<!xm3C!vE&C!vE&C!uv/!vB'1Rf!so%Jf=!uP%D!t+,:D!sv,!v@&S:E!td$D!vk5E!vk&E!vk-!t81?!t8&>!sp%F!t8-F!t86G!t8$F!t85G!t8&G!sQ&!w{<@!t?&?!sw%H!w{7H!w{/I!w{FI!w{FH!w{3!t^%A!t^&@!t^%J!uw-J!uw4!so$J!ut4!sp%B!sp&A!sp%K!sp-K!vi6L!vP&L!t&+RfC!si&B!s7%1!#Jy%4!%9>'!#E231!v^-k!vC15D!v';f!#8\$S:M!#L21!t7J?Q1Sf1!uJ$S:!#Rr=k!wV;!tG48>Q4i!#Yl%!x7&!tWC6>!sw%9L!t,?!t#%!w?%!vm&f0!t&<2!u[+f1!uH,S:OQ9R!vf7!x<%S:P!uE1!t0C:O!$s''!u'-P!#P_40!$P4&7!v1@!s{$9Rf1!s{J9~O2S:Q!sv@f0!suL!uz%R!su=!&94&!sn=!xF$:RO2S:S!sn09R!sX:!sN1f0!sMEf0!sE-f3Q1QQ:S!s]$g01_3S:T!s6%!#T/%8>Q:N!#7^%U!#5#&f0Q:UO3S:VeS:WQ:V!#T\&RfF!}r&EO!~=$X!sY+2Q:XO3S:YeS:ZQ:!vV%!#Re4!#K&}g01_VS:[!s7$!#I0&9w!#_t&!x,$\O3O3S:]!#H[%S:^!t#A:]Q22Q:\!#I3'S:_!#K#B!szI!#J//!#UBE!#I}&!#75,f0!#4P$!#6j&`!#6j%`!s8+a!sU0!#ft%!sC'bO2S:c!sX$b!#JX2!#JR-3f4f5O3S:d!#JS$i2`5heq_X!s5$`i2a!s5$q!s5$a!#Z=$!z3%sO2Q!z-&sQ!y_%!y2a!wCk!%|7'!wCR!vo%!vS,s!vS9Q!vI'!v@%!v7/cQ1BQ:!}D%`9S:eQ:S!v9~!v9/!#kfAaEQ11!#k`,3Q4EO1O3S:fO2S:gQ1|Q!|G+!|DHf!w'_1Eg01ah!#nb&H!t\%2S:hO1S:iQ:b!{T&bQ:h!wMO2!#^4$:Qf0O2f7!zl&Q!zl,Q!zl9!#ZV%aQ9h!#Z\'Q9o!s+$!#ZR$UO2Q9hO3S:j!#ZG0kO2S:kQ9r!#ZB'!#[N3!sp0!#:X$lQ:k!#[9+!sE$:lQ9sO3Q:j!#[4?Q!#[/$!#Zx%f!s6'9uf2!#[5+O4S:m!#[7|!#7-%!#[=$@O2S:nQ!#r^'!#7-&o!yeIo!#7'1!#[KB!u+^n!t`In!#7i1!#\cd!v;,!#:N$9~O2O3S:p!t_Ip!#5,3!#9LX:S!|e&S!#I#'!sA&f!s3$Gf!#@k$!s?-!#9L$!zr%q!sd&q!#5r2!#9M44f3f5fB!#\y&!#6%36>Q9Hf0Q67!}C1!#wEj67!#wEJ67!#wE+!tu49RQ:Tf0!#3:6!$?rT!',$[!uL+9}!$3Z,S:r!'-+g!#;vN!yd&2>Q1Ef0!#[G%S:sQ!$#v,!#;~4f0f3f>O2S:t!w-;KQ:ef0!w'e!v2E!|xAg!w3$~!}MH!v\%!#;OM!t0$s!|i&:if!#c_$f1!#;&5Q!vI82O6i2b1!#Bk$bQ5?Q4iQ5;O2g01bE!s3%!#ID+D!#ID%C!wk%u!#Iw-uO3S:veS:wQ:vQ6A!t5%!wR$!#W6$4i!s|%nQ4iQ!sL%1!#;p4aQ9!#;+,!#;`+!#:|$!#;U'!#;W+!#<O1hQ9g!#;{+!#;3,S:x!xd+!#:g~!#:g%!#Jo&:n!#:\'y!#7AHy!#Ja3z!#:_Y!}cI!#:5,S:{!#:8t4!&uq$:|!t5&S:}!uxB|Q22!#E0,BO3!#:FZ!#DJ$!#3N'!$~S$:~!#:&14LO2S;0O2S;1Q1GQ;0!#Du+19O!#UH%!#::<Q8>Q;0Q9{O2f2f3f@O4S;2!||/O2O6Q9]Q:T!#{,$!{f0!zWP!x{E!x2E!wGI!#>\\:aQ!w&%!vm+!#=t@Q!vK23O6i2c1!#P?$ci2d2QB!t/$di2e2QX!s2$ef1f0O2n211100001012!s/$00!sF$Yi2f2LQ!s2$f!sREg2QR!s2$g!sR?!$K;$h2XR!s2$hQ3qQ9Of5O2f0O!v/%YQ1QQ9B!#J>'!s1$Q!#5=+!#I71q!#Hp$9h!#Hn&!#5,;r!#5,8;3!$-;X!~>^D!#4wG9D!#>IU!'C8,!#9b%1O2S;4!#DV$;4!#>J84f2O2S;!sz%9!#S@,9BO2Q:e!$6F%!vI~!vI4!#>6$!vIP!#>6Q!vI+:iQ!v?-!#>85!v7+2O6Q9Xf0O6i2i2Y!$T_$i!#nT83!$YW,9G!#c/%f3O2S;!#yF6;!#yF-;!#yFE;7!$19G3Q9JO!#gx%;8O3ei2j2Hy!u}$ji2k2Hx!s2$ki2l1!s=%li2m1!s<%m!#4@%!$%C%!u^+1!s/'!ud2!$m#$!z2%9!u\79!u\/:!u\F:!u\<!to$4!s+%f3f2!un';8O3!#6$3l!s+$m!#h/&!v9$a!|0&!%?W$1UO!#j&$LQ1Mfc!$MDEzQ3B!$MD%{Q5`!$Jw-!$Jq1!%7M&!%R'-]O!&=_09<!$Q>&tO!$L?54<!$L+%!$M0D!$O%I8!#j^%!$Nk$!$Na4!$M&182!%>O+!$Ny&!$Nh$O4f_Q95f^Q1Wf`!$Ld,!#j4&=Q9?Q99Q9=O3Q1QQ9>!wp$f0faf`f?f>O4O6i2n1E!|_$nOBi2o3sf!s5%oOB!s-y!xY&UQ1NQ1O!'Nn0fHQ2NQ1Z!'NZJf3OOfQ!vL%g01dMO2fPQ1WfR!v-/ei2p1K!v4$pi2q2R!{'%qi2r2R!$hW$ri2s3x3!s3%si2t3x3!#<S$ti2u3x29!s3$ui2v3x!#>v%vi2w3x!#52%wi2x3x26!s3$xi2y3x25!s3$yi2z3x!|A&zi2{3x2!wi%{i2|3x2!t\%|i2}3x2!tP%}i2~3x2!tP%~i303x1!tP$30i313x1!tP$31i323x1!tP$32i333x1!tP$33i343x1!tP$34i353x1!tP$35i363x1!tP$36i373x1!tP$37i383x1!tP$38i392x!t5%9i3:2x!t4%:i3;2x!t3%;i3<2x!t2%<i3=2x!t1%=i3>2x!t0%>i3?2!$7J$3?i3@2!'XV$3@i3A2fc!s2$Ai3B1F!s1$Bi3C1m!s1$Ci3D2b!s`%Di3E2b!s`%Ei3F1Q!s1$Fo").
Qed.

(* ===================================================================== *)
(** ** + 0x22d8: dlen stored at SPF+264 ; dsl_choice(11)'s dsl_u8(V)      *)
(* ===================================================================== *)
Lemma u1_s6 : forall (Q : machine_state -> Prop) (SP dl : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= dl < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 dl)] -> munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_CH) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 dl) (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 dl) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_MID) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DLR MI W K. unfold U1_MID, U1_RET_CH in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd s1,264(sp) *)
  zstep.
  (* add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep.
  eapply K; eassumption.
Qed.

(* ===================================================================== *)
(** ** + 0x22e4: back from the choice byte: s1 = it ; the second dsl_flag *)
(* ===================================================================== *)
Lemma u1_s7 : forall (Q : machine_state -> Prop) (SP : Z) (bch : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_F2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 bch (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_flag) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 bch x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_CH) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U1_RET_CH, U1_RET_F2 in *.
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_flag *)
  zstep. zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x22f0: the second flag: compress2(.., level) or compress(..)     *)
(* ===================================================================== *)
Lemma u1_s8 : forall (Q : machine_state -> Prop) (SP f bch sin sout : Z) (n : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegs m ->
  (f = 0 \/ f = 1) -> 0 <= bch < 256 ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (* flag set: compress2(sc_out, &dlen, sc_in, n, level) *)
  (f = 1 -> forall (z9 z15 z16 : word),
     evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_C2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n z9
                      (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 264)) (Z_to_bv 64 sin) n (Z_to_bv 64 (lvl11 bch)) z15 z16 x17
                      (Z_to_bv 64 (lvl11 bch)) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_compress2) fc None m (seg_rom psegs))) ->
  (* flag clear: compress(sc_out, &dlen, sc_in, n) *)
  (f = 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n (Z_to_bv 64 bch)
                      (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 264)) (Z_to_bv 64 sin) n x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_compress) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n (Z_to_bv 64 bch) (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_F2) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_U_A01_proof ()) [] "#+M-p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2g0000S10p-0pB1000g0017S11Q!s%-g001US12g0028S13g002VS14Q!s%1g003;S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<Q1<g003`S1=Q12Q13Q17!s_%>O1!tY%S1?g004BQ!t@$4nS1@!t7$!t/&AO1S1BQ1<O2!sh'!t3$CO1S1DQ!t1$!s%kg005nS1Eg007DS1FQ!us4!s%C@!s%$!u1&GO1S1HO1S1IO1S1JO1S1KO1!s$;fRO2Q!tK$=5S1LfSQ!tP6@!s/'!v6$M!s`%S1N!so-2g00Vk!sc'!tZ&O!s6$!w`$PO2S1Q!sM$5SS1R!tB%6JS1Sf!s=%6hS1TfQQ1QO2O2S1UQ1Ug01efg008cS1VfPO2g01fjS1Wg00DWS1XQ11fVQ1SO3Q!s3+F!tN%3O2Q!t6$Q1SfVO2Q1T!sD&!uB%!te$YO1S1ZO1S1[O2!t,$gDS1\Q1VfSQ1Lg01hJS1]!s]$!z/$^!sK$VQS1_g01iYS1`g01j^S1ag00;oS1bQ1;fVO2O1g00HlS1cQ1`O1O3S1dO4Q!t'%TQ1LQ!s~&!{&$eO2Q!sF%!u=$Z!u=,!y?/7bS1fQ1Vf`g009kS1gg00:mS1hQ!tF$g01kcO2!s3%f_O2S1ifUfTfSfRfQfZf!sA'[O2S1j!s3%Q1Lf_!xe1@!td&kO1S1l!x;%mO1S1nO2!t,+\O2S1ofZ!tI+m<S1pf]O1O2S1qf1f0fJQ1qfHfGfFfEfD!t>']O2S1rfCfBfAf@f?f>f=OOfX!sF'F!z74!s2/@!s%14!{d/sO1S1t!zV,S1uO!{Z4S1vO2S1wfWg00?ES1xQ1<O1S1yfYg00?gS1zQ1VO1O7O3i203z16pB1120i213z15!s3$1i222z9!s2$2!#3\$!x'&[!zO&!wp$^Q1gQ!wf-nQ!v_+!u}${!wb&Pf!uw$!wZ&fY!sL'Q1Lf]Q!w?0ZO2fXfKfJfI!vz,fCfBQ1r!vo,f<f;OOfV!vs7!vv2!vB8|O2S1}fUQ1yfWQ!v0-!#7s'F8S1~Q11!{2$F!wq4@!wt14!s/46O1S20!t<$2!tO522!s513Q1^O2S24O2!w-%!#4X3@Q22O1S25!s]/6Q24O3g00A0S27Q11Q24!sc$!}>$Yf0Q1_Q1`Q1aQ1oO1Q!}e,28O4i231zpB0123f4Q26f0O6!sa&XQ26!sb-j!sb/O4Q!v8+23Q1eO2S29!u/9@Q!u#1:Q29O3Q!tz&9!tz,[!tz0{!t>1!tr&5Q2:!tr-ZQ2:Q28O4g00[cS2;Q1VfbQ1h!|z'faO2S2<fWfV!#3-%\Q1i!sB&`O2S2=!z\+NfMfL!z5/!yp&23O2S2>!zC'!z@%OO!~w'!#9G?!s8/!s;%sO1S2?!v//@O1S2A!s2%BO1S2CO1S2D!sG,EO2S2FfYQ1yf[!zh'g00CAS2GQ1C!tP$!{\5!#3W4!tq5@Q1YO1S2H!t:'I!th,!s$9S2Jg00CdS2KQ1CQ2JO2O3S2Lg01oig020UQ2GQ1B!tc$MO1S2MQ2K!s7&!t,$2O3!sI'S!sA'P!s<+3Q1tO1S2N!~04AO1S2O!tR%P!s,%QQ2KQ2NQ2Q!tT%RO4S2!#=y$!}3$TQ1gg00]\S2UQ1<Q!s+@g00^I!#6$$2Vg00_6S2WQ1<f?O2Q2VO4Q!s5%NO2S2X!s8/SO2S2Y!sr'V!s<&F!s]&S2Z!sP+WO2S2[!tJ1!sV'J!sV+\!s8&RO2S2]!sN3C!sN&O4S2^!t$+XO2S2_!uR7!s^'L!t-+`!s8%Q1iO2!sL3E!sL+a!t&+UO2S2b!s|9H!sV+c!s8&PO2S2d!sN3A!u+-eO4O4Q1y!wV=!s\'M!t++f!s8&\O2S2g!sN2Q2>!sO+h!u,+VO2S2i!t#9I!sV+j!s8&QO2S2k!sN3B!u,-l!t$'Q2<O2S2m!u0?K!t/+n!s['=O2S2o!sO3D!sO+p!u0+TO2S2q!t#9G!sV+r!s8&OO2S2s!sN3@!sN+tO4!s$%fZg00T`S2u!{U$21GS2vQ1;Q2=!#4z&!{1$wO3S2x!#<G9!s%'2!}F$yO1S2zO1S2{!#3&-|O2S2}!sh6!#5--~O2S30n010!s#$20000S31!#5?1O7Q1~Q1=Q1DO1S32!uU$DQ2LO2S33!#9j$32g00_XS34Q1VQ2FO2Q33O3dQ1~Q2ug00`ZS35O2S36Q1X!s9%a:S37Q2LO1Q35!sR&1=g00b:S38g00bZS39Q11O2S3:O1S3;Q2WQ3:g00cFS3<Q!sD$Q2SQ2TO4O2S3=!t\&;g00cfS3>!t,&=O3dg0224S3?!#3o$eaS3@Q10Q1g!{k=!s+%tQ2s!#3s%qQ2rO4Q!~E,nQ2YQ2p!|]$!xd%YO2S3A!sh1fQ2oQ!#43$iQ2l!}3G!#55$S3B!s}&]O2S3CQ!|k%[Q!#3~+!#<9%bO2S3D!#3T+!s+%`Q2mQ!#3N$bQ!~T%O4S3Ef[f0fZQ1yf\!#BW,2i241ypB0124Q!za$Q!z\'g023>S3FO3g023cS3G!s>$Fg00WHS3HQ2N!s7$RO3O3Q!sD'!#=V&TO2S3IO3!z$-101Q31g024HQ2xQ2EQ2|Q2~Q2TQ2NQ2R!#@m%2|O2!s1'~O2O9O4Q1W!#G,%`!#NV-`!#L?-fQ1VfcQ1gQ3Ef[!uB1<Q2wO3Q2}Q!{a3!v053f9!t,&a!t:%!#Ak$1S!s+$!s?$0!#M_5!tO&i!#Hh-!#K;22{O1S3J!}j+2S3K!x:&hO2S3Lf^f]f\f[fZfc!#Mm'dO2S3M!#I/+h!#I/0eO2S3Nfc!sG'pff!t%%Of1f0fSQ3O!#BJ+Q2>!#BM0OOfaQ1wf`Q1yfb!#H`1120!#K\$!#KV51!#KV-g!ul:!#A+-!#48$@!#46%3PO!#@p-2S3Q!uF&fO2S3R!u|&YfXfaQ3MQ3!#ON'Lff!uw1cO2S3Sfa!#QH'!#E-,Q2>!#L@0OOf_Q1}f^Q1yf`!#KH4!uG/!#3&Ap!~f$V!~z&nO4Q2g!~24!#3L$S3T!}x$cO4S3UO4Q3C!~b:k!sV&!#<R&3MO2Q2\!#3q'ZO2S3W!sW'f!~B$Z!~B%!#3eB]!t%&X!sq&aO2S3YQ!#=R,[O2S3Z!sY&3BQ2iQ2rO4S3[!#4$'3RO2S3\!t1:d!t1&]!#4V/2O2S3^O2Q2jO4Q!#6#+`Q2qQ2a!#;o'_!}k03^!}k=!x+5i252K!zl%5i262K!zr%6i271fpB0127S3_!#MA&S!}w=h!{1&!}P+gO2S3`!}N+Yfbf2Q3S!zM,g!zM'3Mfb!}<,e!{=%a!}<$RQ3a!zV,Q2>!#Sp0OOf`Q1wf_Q1yfa!}<AS3b!}?/!uC$SO3S3c!u8&f!u8'QQ3N!|T+Wf`Q3SQ2<!u/,e!u/+Df`!|J5fJQ2>!#Ud0OOf^Q1}f]Q1yf_!tv/S3d!td&!#6q%w!x+$S3e!xC$~Q2uf0O2S3f!#>J$Q3ef0O3S3g!s3$g!u2&j!}-Fr!zV$VO4Q3ZQ3B!z|+_O2S3h!z|'XQ3W!}L$S3i!sI+`O2S3j!z{:q!z{&k!{Q'`O2Q2f!}d/3]!~J$jO4S3l!#<F$m!},Cb!s}&!#Eh%!#7u$o!},/^O2S3p!t1'V!|0$\O4S3qO4S3r!|Z0iO2S3sO2S3t!t>:!#4B$S3u!s^&2wO2S3vQ2`!#4P$3U!|}&b!|}%f1!|q7S3wfaQ1yfc!|t182B!zL%8f1!x8+g00U@S3xO3!#WH&SO2S3y!z`+g00BWS3z!y0%O2S3{O3S3|dS3}Q3|!#<Q%3{!#<Q%2ug025VS3~f0!yL$40Q3xO3!#W6%1Q1S!#W6$!tN%~!{j&2S41!sN$Q!#lw%R!sH+f1!sn%2!sF&XQ11f2f1O3S4!#8H%S4!#dV&1!zX$45!sd,2f1O2S46!sd$S47!{Q&47!sX&3f2O3S48!#]\&263!t@%f1n20!vw'1!vx$000i291m!uC$9i2:1n!s1$:S4!#Z6$1Q44!w%$!#a=$:S4:f0!uY%!u#%;Q3cQ!#Ym$m!z9=!s+%\!yd$!|;$pQ3VO4S4<!z5&bO2S4=!z5'nQ3C!|\$S4>!zX+cO2S4?!z#:[!z#%4@!z_0jO2O2S4AQ3]O4S4BQ!|~+3uQ3Z!zE$S4CO4S4DO4S4E!|NC_!t5&F!tb&gO2S4G!|N$S4HQ3!#UY&3kQ2g!}f$S4I!#GP1lO2S4JO2S4K!t4:!#3X$S4LQ3vQ3TO4Q3hQ3iO4S4M!|<$eQ2}fdQ1yff!{x'Q!#[O;!#A41!#c/1!sA27!#A>+S4!#oe-!s9&O!s95PQ!#[O$4PO!z7$Qg026SS4Rg027?S4SQ3x!#[X+2?O1S4T!#[X+!sy$!s_$!#[~-4!sO&VO1S4W!sT-N!#\-,3!sK&XQ1^Q2KQ!s/$!sr%YO5S4ZQ2T!#7j+!xL5!wx23t!wx$O4S4[Q4KQ!w3%S4\fe!#D{94Q3PO1S4]O1S4^!v3+2S4_!we2O7S4`Q1~Q!#Qu'4QO2S4aO2S4bQ1XQ32Q!#Qs%}O2Q4aO3dQ!#Qc&Q37Q4Q!#Q^&S4c!sp$!#QD%Q!#Q?'!ug$O4O2S4d!#Q?&Q3>!sa%4d!sa$eg027kS4fQ1V!tk'ff!#MH&>Q3H!ve$;Q4YO3O3S4gg01XoS4hQ!s%7g01YNS4i!y,5jg00J8S4kQ1>O1g029<Q1;g029e!s-%:Cf0O1O4i2;2bspB012;S4lQ3s!wV$@Q38g02;CS4mQ1?O2S4nQ3<Q!s4$g02;lS4og02<US4p!y4$<Q4Uf0!}v=!s+%nQ3W!#43%hQ3XO4S4qQ!#3^'4LQ3p!}&$S4rO4Q3o!yH1F!~%0k!#3f$s!#4{%tQ3YQ4IO4S4uO4S4v!#3UA!#5d%S4w!#3U%hO2S4x!#3U%yQ4=Q!#5V+!tA&mO2S4zO2S4{!th1@Q3vQ3]O4Q3jQ!#5&$|O4O4O5!xM,}Q3IO3feQ1yO5fgO4O2i2<1x!wC$!w:$10Q4`O2S4}g02=ES4~!#CL$!#lx-3sO1S50!#kc+Q4iQ3sQ4gf=!#ZH&`O1!u,$`Q50!#yn$2>VS51Q4g!sr$LQ26g02?eS52Q!yU$2g02@ES53!uD$g!#DH'Q!#=@%>O2S54!~?%!#s@&24!s]%cS55Q2>Q4X!zu$g02AnS56Q!#pa%O6g02C@S57Q26!t{$yO3O5S58O:g02DHS59Q4}O1O;!#:i'!~T$!}}4!#6dE!#ry4!sD2k!|2+5:!|E45;!s95<!#6_%5<O2O3S5=Q4RQ!#6U-!#k#-!sg$!sM$>!sD&!#6=-!t@$!#6=%4XQ1e!#65&e!sZ%?O5S5@!#65;!#5n$!z50L!#Ew&LO2S5A!#:M/O4S5BO4S5C!#6@5@Q!#60/5D!#6045E!#60/5=O2S5FO2S5G!#60/4_O2Q5F!#6025=!#60'5H!#608!ub$O4O2S5I!#60-!sa$5I!sa$JQ!#6'D5?O3O3S5KQ4jQ4lQ3L!v2$@Q!#4b,Q4oQ!#4X'5>!#4X'!#3,4!~Y%!s2%3nQ4AQ3B!vl%LQ4{Q!~644_!~65!~105EO2S5MQ!~++:!~+-LO1S5N!~+2LQ5Kf;!~+6N!}5$51Q5K!sm$LQ2:Q!}z+Q!}u%5K!}u,54!yt%!}j+9O2Q!}e+5?O3Q!}`&eO2O6Q57Q2:!}[/OO:Q59Q5M!}V0!yj$!yK4!}V:!#u_14!}q7!s8/m!}5/P!}H5Q!s95R!}['R!|X%Sg02EQS5Tg0128S5!#@k,2OO1S5V!}L-Q!#uk0O!sA-P!}g1n!}g'n!t5%WO4S5X!}g0!y`0<!y`0!#9?,Q1Lfl!#Sz%S5YO2!yz+ZQ4?Q4D!#Zb$!}v%[!#A88@Q4]O1S5\!v#+2S5]!}~4!}{1SO2S5^O2S5_!}{05DO2Q5^!}{4S!}{,`!}{:X!}{+a!}{0SO1Q5a!sa$bg00dWS5c!uw$!{~'!vR9!#>M0!#=0$0O2S5dQ3TO4!#>T$4u!#]{-!}O%!sl0@Q3t!#<~/O4S5eO4ffQ5]!}a$fg!#ir0=1t!}l$=g00mgS5fQ5UQ4J!#3l,WO3S5gO3S5hQ5Y!|{'h!#;r24JO2S5i!#YH&5Yg02F=S5jQ4J!}'$W!}'$!xn'6O5!|e,[feQ!x24!|eF!#e$$!$#+&5k!|05l!|0'l!zy%mQ5TQ!{~/1tO1!{`-k!{{1^!sA'^!{v/S!{v'S!s{%nO4S5o!{v6!{=%!wb&!#Oo04GQ2`O!#c='5BO4!#:N7!{N,S5pO2S5q!{QBmO2S5rO2S5s!{Q1]O2Q5r!{Q4m!{Q,t!{Q:o!{Q+u!{Q0mO1Q5u!sa$vQ!{L[!~x,m!yR&O2!{Y&S5w!#G2+!#Fg$!v^&kQ5d!#MN%!v^&!{K&q!{K6!{F%Q!{A$fg!{@-nO3S5xO3S5yfg!{?'y!{?2fgO2!xX%2fgQ5jfg!{4$nO3g02GGS5zfgO1!{6%7!uF/Q5pQ2T!#9{$<Q1X!~0$Q3QO3i2>1b!td$>Q1~!uG$QO2!#<F%5qQ3IO3S5{g02HTS5|!so+!w}$1<Q5{Q3QQ1<eO3!|R&n!z51!vU=4x!#P}&5}!vXA!}54!#Tu1!#:k@!s%=4V!}\3!s$9S5~!s9460!~,&60!}0$61g02I_S62!~/-5!~/0~!#Ti/1@!$2<$63O1S64Q!#Sb4!s%+2!tb765Q2KQ64Q65!tO%6O2S67!~Y7!#Mu%!xI$S68Q!w6/S69ffQ1}!zk4S6:!~+061O2S6;!$#U&!~%'qO2Q6;!~%361!$#;-!}~5!tv$!}~$6<!}~/!s^$6<!#~l$JKS6=!}z9!uI+5{O2Q!yV2!z{,HQ64Q1;Q66O3O3S6>!}I6!t/,!v$$!sJ?6:O2!#3cG!s+0`Q3Z!#Sw%jQ3u!#S[-!#`=0Q1Lfn!#4#,]!|'$6?Q5d!sx04wQ4KQ3XO4!#@k4fiO2S6@!#@[&6A!#t9C!#Ud%S6BQ6@!#j$$!#5o-4s!#>3&!#T4-!#Am$6!#v704FQ4AQ3!u`$!#U^$O4S6DO4fgQ6>ffQ1yfh!#5d6{Q3Qf0O5Q3?Q!vw;6?Q68Q!uF'!s|%f0!s{;4Q6>Q1}g02KWS6EQ5pQ1|!|;$6!#j4&|O2O5O4O5f8Q3yO1OBi2?3sfEpB212?OB!s$%!s4$8i2@1H!s1$@!s7%!s2'0128!{]'e!{X$g02L`S6F!$#j-!wE<!s+%Z!#nW&!wS$f!#gF%q!#PW$!sP/3uQ3\!#mS1S6G!xP93k!x7$h!#pB$3lO4S6HQ5!$/A03XQ3v!#{w$3ZQ3[!#:e$faQ30!$#m5Q!#m89Q40!ur$!#m&84!~i%!#lw242!vN&1LYS6IQ43!$Yr'6JQ6IQ45O!t-+6!sR$S6K!#l\%6K!sH$8!sY'g02M?!#lU>!y,%!#O|$S6L!t[&6JpB1!s>$1!s>$MQ4;Q6IQ3cO1g02M`Q1OQ1PO2S6NQ1TQ1SQ1OO2!$V2$!s?$!s<'QO!$&q%!u9'O!sK'OO2S6Pg02NHS6Qg02Nd!s|%f1!vP$000i2A2Ha!tk$AS6RQ6PQ6Q!sf'!t$/!sF$Sp-0Q1cg00ILS6TO1Q4kQ6TO1g0182S6UQ11O1g00K6S6V!s3+TS6Wg00L8S6X!s;'LcS6Yg00MBS6ZQ6Zg00MbS6[g02OHQ!sN&Q6YQ!sD$Q6[g00NfS6\!sB:OJS6]!$`C$P5S6^Q!#t-&6_g01RXS6`Q6_O4g00QbS6aO7O6Q1xQ6Z!u4$QQ!s~7f2O6S6bO8g00SL!sH,[O2S6cg00Snf0f2!#zw$Q3xO2S6d!yO%g00U`f0f2O!#ss$dg00V!xk%Sf1O3O4S6ei2B4__ff!~2$Bi2C8__varmap!s8$Ci2D5__wit!s5$Di2E4__p1!wu$Ep-0Q3cg02OlS6f!wo%f1!ww-Ef0Q6ff3O2S6gi2F7__arith!ss$Fi2G7__sat32!s7$Gi2H!s7&3!s7$H!#3v0!s2,!#5@%8n0112>01!$7:$f0O1!sL->!sJ$5!s+$6fbf0f7f6O8!s6$@f0O!$5[&aQ!$&b+!$5y%!#@M%!$'-+!s7&!sO,!$%22!sG'SO3S6hQ!$#k1!#Jn+5O1O2S6i!$#{$6j!w|$!$#q&6jf0O3S6k!s3$k!$#q4!#}{-3rQ!#|i1!#|X'6iO2S6l!#|X6!#|<7!#|616j!#z;$!#7n6!#6o-!#6P76l!#6P62}!#6P6!#:+%!v5,m!vm2!#R1$!uE%nO3S6odS6pQ6o!wo&6n!#7,+3~f0Q3{O2S6q!#};1!st%!#}@1!t1'!sX$r!uh%!#81:!sV,f0O2S6s!#~DA!x|,2S6t!t&%49Q!#|-$!sC+f1O3S6uQ6hQ6NQ6OQ6RQ!#57&Q!#52-Q!#5,%Q!#5$%Q6W!#326Q!#4I8Q6]!vJ$^!w30Q!#4<%Q6aO7!#45&Q6bO8Q6cQ6e!~o%!~c%!~Z%!~R,6h!~D1Q6g!~0%!}}%!}rA!}~7!z7-5O3Q!xQ;6q!#<X1!xG46r!sh%!x7;6s!#=B=6t!tM&LQ6MQ6uQ6IQ6hO1!#P_$g02PIS6vQ4Jg00h0S6wQ4X!#W2&!#N]1@Q1G!#Kv-xO1S6y!#WV%6y!#K{$zO2S6!z=$|Q!#QQ,1b!#uz$QQS6}fm!sU%2S6~!u-&>!uN%fl!uM&!#Gi'6}f0!sT$S70O2S71Q!sZ+!|z%!sO-l!s}'72O2Q5ig00FRS73flg00GeS74!t-&!zH1g00J!$,q$O2S75!zOBg00NBS76!zkV_g00PXS77g00Q?!tX$5O2S78!zp&S79!shA78g00RBS7:!{`'[O2!sc&O7S7;!{Z+!tn:!t/EQ7:g00Ri!|l-OO2Q1;O3S7<!t:+!|`=i2I4__x!#<<$IS7=!sj$!$qL&0O2Q1Tf0!u0%2S7>!sB,!wE$?Q1Tf1!$rq%!}F-IS7@f0fmfFO!#<G$FO2!#W],!xr'Q5i!xs&Q72O3e!sE5g01=B!s4${O2S7A!sR46|!s5&5fg02QoS7B!#c;/6zO3S7CO3S7Dg02R[S7E!#bf%6zO3!ta+7DQ72!#Y@/p!#IK5!s+0fQ2g!#JV%YQ3k!$2H'eO2S7F!sL&4FQ3j!#}7$7G!sI+fO2S7H!su06BQ4{!#QW$4?Q4rO4O4S7I!#PMB!#R:$S7J!t$&jO2S7K!#K>%!#RG,3h!$3L$7LO4S7M!#P]/o!xK%N!t'04wQ6l!#RE'4>!#<7%hQ30fgQ1yfi!#euJ!#z--4!#4P0!sD-6x!#4\,7!$1_%S7!#oe,S7!#o_47!#o_&7!#o_$7SQ5TQ7B!#z957!#oM1FQ20O1S7!$2',7!$2'&7UQ6zO4S7V!#Zo/!wU/7MQ!vP5!#A3%~O2!vX7!#o&72CO1S7W!uJ+2S7X!w#2!#fW17SO2S7Y!#[Q130O2Q7Y!#[Q27S!#[Q@!uX$O4O2S7Z!#[Q-!s^$7ZO3d!#YiS3BQ3C!|#%4=Q3nO4S7[Q!{U+4w!|>$XO4S7\O4Q4G!sd07JQ6C!|]%3oQ!zm%!zw$^!{qB!}C&S7_!{q&kO2S7`!{q%7FQ7GO4S7a!{`0p!{`%!$gA06BQ5d!}@$S7c!}C,O4fiQ7XfhQ1yfj!#g}87BQ4zQ7CO3Q6~f0!#g0&g02SeS7dQ3FQ!#=J5!{i%!#n{&7eO1S7f!#=@%7f!zO%gO2S7h!#gh0!yf%7fO2S7i!#=1&S7j!#hM%2w!sS+Q7df0Q!sf$!sP,!#ht21S!sH$O2Q7j!#=C%7i!#|#'1LQ3{!sG&S7kQ56!sW+!#6B'k!t+$!#7A&7dQ2w!tC,eQ3Fg02TmS7lO6!#kK$Q3F!#7Q+7gO3O3S7mQ5jQ3F!ut$g!#7I-mQ7i!#7I/!$h0&!y2/7aQ!x>5!#`u-6}fn!#9l%O2!#6o3n!xU9!#}p]!s%-7e!#4i-o!#4|4p!s95q!#57&q!xw%r!#tf/!#}^-!sd$!$tK6FQ!t:$2O3Q7gO4S7s!#}H;!}_2!vV%7iO2S7t!}j$!}g%7]!#a?$!vM&!#5/2@Q!#5#0u!|C4!#5#0rO2S7v!#5#17XO2Q7v!#5#3r!#5#As!#5#'w!#5#/rO1Q7w!#5#WTQ3p!#5#%?Q4LO4S7x!u}$cO4Q4x!v`1_Q7NQ3n!#3{-y!#g,D!#6/$S7z!#4k%lO2S7{!$<:$7|Q7HQ7\!#g+1qO2S7}O2S7~!tP1J!{V3o!#Hb$80O2S81O2!#6]082O4S83O4fjQ7ufiQ1yfk!#565!}6$!#5'+Q!#4~4!zL%!s/$!zk$84O2S85!#4d65VO2S86!#4d'87!#4d:!sf$!sP,!#4d585!~%$8!$pw$<Q86!#4d1!sG%S88!#4d%!s6$!#3]&88!t+$!#4d0!tC+eQ3FQ!#4_984O3O3S89!#4_+!s9$!t$+9Q86!#4_/r!xl6!ya%!s2%6BQ7tQ3u!|v%xQ7yO4S8:Q1yQ!wg;!#B\E4!sA1!s%7!%#~%8;O1S8<!s2%=!#4;38>!s95?!#4N%8?!xa%@!#4N/!$MA-!sd$!#4N8!t:$2O3Q84O4S8A!#4N/!uv%!vQ0|!#4T586O2S8B!#4T&7~Q82O4!vS$!#BW5!#BZ$BO1S8CO1S8!$w}'O2S8E!{k4!#4^/8@O2S8F!#4^2uO2Q8!$=]38@!#4^@!uc$O!|7$G!#4^-!s^$8G!#4^W]Q3h!#K`%oQ4@!#4S-7J!yx$k!vB$6@!vu1zQ7bQ4LO4!#3v&O4S8H!#4iB!#5q$S8I!#4i%mO2S8J!#4i$8K!#5~'!#4i-rO2S8LO2S8M!tP1_!#4i2p!#4i%NO2S8OO2!#6X08P!xP$kQ8EfjQ1yfl!#4f5!}=$!#Bk-14YS8QQ81!#:x$8RQ!#4M2g00=RS8SQ8N!#B>$8TO2S8U!#XN0Q80!#XO28Sf0!#C:$2Q!sU+!#XI08SQ8!sJ'S8VO2!#bB%8!z9$WQ73Q80g02V3foQ6y!#_pC!#X'XQ77!#V0%!v~%X!#_n&!s^@8XQ7:Q!#VX,!#VV:!#U~'!t,$Q1T!u@$QO2O2f0!#Uh%3!#Uh38SQ8W!v]+V!#Uh2!sE%!vL%7i!#CG%!sM/8R!s5%g018PS8Y!%Bp$9:S8Z!x\&4S8[g019fS8\!xo'!#7V+[Q8V!#7V/!%,k&!{k5!{?%!s2%6BQ8B!#7\%S8]Q8MQ!zW=!#7V<!#7b1!#7V4!#SL063O1S8^!#72-_!#7E4`!s95a!#7X&a!#7X$bg01:mS8cQ8Z!#S>5!si$!#7]+!sA0_!sA0!#Ec-!tg$2O3O4S8d!#7u0!vj-!vK%!~`88U!~K2!vo&!#EB4!#7b0e!~g4!#7b0bO2S8f!#7b18EO2Q8f!#7b3b!#7bAd!#7b'g!#7b/bO1Q8g!#7bWVQ3j!#7b$7FQ4F!#7L-7_Q7t!v2$O4Q7!$R$08IQ7~!#8:%!zV-4=!#R#$8h!z[%i!#7sB!#9-$S8!%8d&nO2S8k!$,o%!#9;,8B!#9;%S8l!#8%/s!#5-$!$jl07zQ5d!#9P1O4flQ8efkQ1yfm!#7^6Y!~S$ZQ8O!}q$Q8U!#7l/?]S8nQ8U!~p$3!%E0$8oQ2GQ8o!$BO%!s/$!{L%pO2S8qO2S8rQ!#8=41<bS8sg00<US8tQ8SQ6}fq!#4k$!#8O$u!#>~3!s%~!s%dZ!~U3!s$~!s$&S8vO2S8w!%O,$8xO2S8y!#;w2tQ8TQ1QO2!#<#3sf0!$^\&!s]+!#<#1s!sf&8vO2!sR&S8z!#</+UO2S8{g00lVS8|Q8TO1!#9W2sQ8{!t5+z!#9W3!sE$8q!sE48r!s5&5fg01=hS8}Q8Ug00YoS8~!y}$;Q8pO3S90O3S91g01@eS92Q8UQ8p!#9Z,91Q8z!#9Z/!#|0&!}R/8lQ!|P5!#AP-8uO2S93O2!|cH!#exT!s+/!%[f$94!x_495!s956!#9S%96!},$97g01AoS98Q8}!#985!si$!#9S8!t?$2O3Q8pO4S99!#9;0!vKI8y!v@9!#J/5@Q8CO1S9!$c[+2S9;!#4L3!#9C/97O2S9<!#9C2eO2Q9<!#9C297!#9C@!uX$O4O2S9=!#9C-!s^$9=!#9CWXQ3!%5n%7HQ4wO4S9>!#90+7zQ7t!v=$O4Q7`!sa08jQ8M!#9v$!#8E-4?Q3kO4S9?O4S9@O4S9A!#9IB!#:m$S9!%B&&oO2S9!%B&%!#:z-8B!#:z%S9D!#9I/t!~H$9E!to1IQ5dQ4!tQ$FQ4GQ!#;%$O4fmQ9;flQ1yfn!#e|88}Q93Q90O3Q8y!#9I/F7S9GQ7}!yO$S9HQ!#J75E1S9IQ1Cg01G?S9Jfr!#4H&SQ6}fr!#9'+!#4W+S9K!u:%LO2S9M!#|51q!#5c2!t-$Q9Jf0!#51%!s=&KO2S9N!#Fw$O2Q!so+!$2T&8x!sp<rf0!s\5!#6\-!sP+qQ8x!sQ%S9O!#6[+!v/$PQ73Q8xg01CcS9QQ8wQ1^g016gS9RQ8uQ8v!#Kv{!#|4&8vO2S9S!#KvG9SQ77!#KvKTQ1S!wz&E!u@$!#Kv/S9TO3!$/>D!#N5J1^!#~K'!tc=!$?%$^!#MK,4O2O6!#Lr&}O2S9UQ73fqQ74fqQ7=Q7@f0frfK!#|g=!xY'Q9UQ9P!y,'OO3S9VeQ9V!#;<&9H!s<$eQ3HQ1C!{d%X3S9Wg01G\S9Xg00YGS9YQ7}O1Q9YQ8yO1O3O3S9Zg01HHS9[!|\'!#;H+ZQ9O!#;H/u!~1&!#3Q-9DQ!~O5!~s%9NO2!#Fh'!#FW%9\!~W9!#;@6@!s24!#N+4@!s/:@Q1!#8o%S9]O1S9!#N>-9!#N>49!#N>49!#N>&9!#N>$9bg01IPS9cQ9X!#M`59!#N>0!#zN-9_!#<+<!#N>+9d!#l];!#8\1!v~&M!#;{%!#8d$9@!#i4$!w%&!#N>4!#;y0e!#6y3!#;y0bO2S9!#N>29;O2Q9!#N>39!#N>A9!#N>'9!#N>/!s^$9!#N>XuQ4=!#lZ%GQ6BO4S9h!u}$FO4Q7!$jD09BQ8mQ4w!#:g13o!#{<$9iO4S9j!#lkD!%>f%9!%@}%fpO2S9l!#zX%!wf-8B!w^'!#;e-uO2S9mO2S9!$`K0!#O&&!#Ge0SQ6}fs!#:C8o!~h$!#>3&9?!|i%pO4fnQ9efmQ1yfo!#<B5!~~'Q9WQ9X!~g$L!~o%9N!~o%Q9M!#<W/B[Q9MQ3zQ!#No+FQ1JO1S9q!#Nw%9!#uG$9rO2S9sO2S9tQ!#<}6XS9uQ8t!#:_+sQ!u?%S9v!uS%9qO2S9wO2S9x!#KW49L!#KW79uf0!tR%2Q!s]+!#;y1!tF%L!t4,O2S9y!#;z'9MO2S9zQ8|Q9L!#KR39uQ9z!t0+y!#KR2!sE&s!sE49t!s5&5fg00X[S9{Q9MQ!#KM'9rO3S9|O3S9}g01DmQ9MQ9r!#7$-}Q9y!#7$/v!zW6!{]%!ya&I!ya09vO2S9~!#7,%!{~%!{N'!yE;!#KJB!#701!s>8!&-f'S:0!#6V3:1!s952!#6i%:2!yb$:3Q98Q9{!#6d5!sd$!#]a8!t:$2O3Q9rO4S:4!#6L<!vP79x!vE?!#6L2!s%-2yO1S:5O1S:6O1S:!%@&+2S:8!}C4!#6d/:3O2S:9!#6d2eO2Q:9!#6d2:3!#6d@!uh$O4O2S::!#6d-!s^$::!#6dW!$]s$V!#u<%JO4S:;!#6\+8jQ5dQ4F!vS$8J!w'1kQ9EQ6B!#5q17F!#}/$:<O4S:=!#6rC!#83%S:>!#6r%qO2S:!$_W%!x4/8B!x+'!#6r-vO2S:@O2S:!$PM09B!#6r;t!#6r7:BO2S:CO2!#9='9!%3A$:DO4foQ:8fnQ1yfp!#L989{Q9~Q9|O3Q9x!#}2,8nQ9x!#6^3@Q1IO1S:EO1S:F!#6f%:F!|&%GO2S:HO2S:IQ!#6f2!u?&!#6g1tQ:BO2!uE'9!v`$J!s3%:FO2S:KO2S:L!#6q5w!#[J<!t]$2Q!s]+!#[J69w!t4,O2S:M!#6q+xO2S:NQ8|Q9w!#[E6:N!t0+M!#[E5:NQ:H!sE4:I!s5&!#PK%x!#6l+:GO3S:OO3S:PQ92Q9xQ:G!#6j,:PQ:M!#6j/w!zO6!{c2!yY/:JO2S:Q!#=-%!{v%!{F'!y:;!#6jW!#G=14Q:E!#6I-R!#6\4S!s95T!#6o&T!yk%UQ!#[@-!#6T/S!#6o<R!sA&:GO4S:V!#6o;!vU8:L!vJ?!#6o2@Q!#6W0W!|}4!#6W0UO2S:X!#6W1:8O2Q:X!#6W3U!#6WA!$Ar':Y!#6W/UO1Q:Y!#6WWnQ3o!#6W$6@Q7_O4S:Z!#6A+9BQ5dQ4w!v;%k!vk1>Q9nQ7J!#5V17H!#Y[$:[O4S:\!#6WD!#7~$S:!%hG%frO2S:^!#6W%!wt-8B!wl&S:!#~4/fwO2S:`O2S:a!t'0!#GE&!#6Z5u!#6Z8bO2S:cO2!#8}':<!t?%dO4fpQ:WfoQ1yfq!#[m;:QQ:OO3Q:L!$Bk/W?Q:LQ:CO2S:eQ!#6'31L!#6-8uQ:b!#6-0!#6'-f!sD$S:gO2S:h!$5/':i!$4`2:K!#5C%!tO%!%[+$:kQ!sP8!#7H$S:lQ:i!#6H%:l!z'%!s1$Q:lO3eQ:kg02XFQ:BQ:K!#4m$!sk'!t:&LO2Q!t:'mQ56!t'$j!#5@-m!sr&!s5&e!s5&!$5N$!vN%3S:ng02YZ!v^'!sd,nQ:l!#5~/x!yv6!{22!#5~/fO2S:o!#<7%!{E%:\O4S:p!~]$!xa:!#6%<!#UP4!#B~-!sG%N!#5L$q!#5_4r!s95s!#5r&s!#5r$tg010C!$5B+!#Tm-!sf$!#5t9q!#UK82M!#UF%:u!#6//!uv%!s2&_Q!|c;:h!|64!vP$!#6/2!#62$6O1S:vO!#67,w!|Z4!#670tO2S:x!#672WO2Q:x!#673t!#67Au!#67'y!#67/tO1Q:y!#67V4LQ7F!#jI%KQ7z!#5v-!#4#7!~:2v!#4>/v!#4>8z!~\={!sA$6B!zy$9!%&x0:]Q:AQ7_!#6?14GQ4FO4S:|!#5'$}!#VeB!#8g$S:~!#7@%sO2S;0!#7@$!|e/8B!|R&S;1!#7@/xO2S;2O2S;3!to1>Q5d!#I=$;4Q7`Q:!$pF&qQ:wfpQ1yfr!#6c85UQ:oQ:cO3Q:h!#F?0:h!#F?6!&O/$;5!#F<%;!%5U$;6O2S;7O2S;8Q!#F<91LQ:{Q:zO2S;9!#gm$;:!sg$S;;O2S;<!#F$4:g!#F$<!tI$2Q!s]+!#F$6:g!xS%!sR%S;=!#F$':hO2S;>Q8|Q:g!#F$6;>!t0+=!#F$5;>Q;7!sE4;8!s5&!#:^%h!#F$+;6O3S;?O3S;@Q92Q:hQ;6!#7$,;@Q;=!#7$/!#3<'!yp-;1Q!xk5!|+/;9O2S;AO2!#?1'!x{?!#F$B!#Ez4!s+2!&Tz%S;B!#6o3;C!s95D!#7&%;D!yM%EQ!#z8:!sd$!#e28!t:$2O3Q;6O4S;F!#6m0!vKI;<!v@9!#6m2@Q!#6e/;G!|\4!#6e/;EO2S;H!#6e2wO2Q;H!#6e2;E!#6e@!uP$O4O2S;!%[e/!s^$;I!#6eW@Q7H!#6e%`Q8IO4S;J!#5F+!yb2!#6h7w!#6h/w!#6h7;K!#6h;;L!sA$7J!#6h$l!we1~Q:a!#8L%!#5g,4x!#|'$;MO4S;NO4S;O!#6kA!#9C%S;P!#6k%tO2S;Q!$FT$;R!#9S/8B!#8G%S;S!#6n/!$u6$;T!tr1]Q5d!#IQ$;UQ7{Q!#8N$O4frQ;GfqQ1yfs!#FP;;AQ;?O3Q;<!#6k-QQ;!$Lo%;VQ!#6=4S!#6@+;LQ;K!vo'!#6:$W!$T;$;XO2S;Y!#6B1;;Q!$Fa65V!#4i$Y!$Fa:;!$U9$O2S;Z!#62';<O2S;[Q73Q;;Q9QQ;:Q;5Q9RQ;9Q8vQ!#wHp;5!#wHJ;5!#wH3!uh1Q;[!ui+Z!#7s3!sE$!#|U%6O2!sM4;V!s5&!$:p'!wt%4S;\Q8\!x&'!#7p+\Q;Z!#7p/z!yR&!zu/;SQ!yp5!#7p/WO2S;]O2!#?a':|O4S;^O4S;_!z-9!#GuB!#vn:!#7|,!$V=$!#7U$!#v<4;a!s95b!#7{&b!#7{$cQ!$Eb-!#Gb-!sd$!#7{9!#ve0!$Vw/;!#vJ';!#vJ<!#4v7;Y!#3r/!#3B$eQ1yQ;!}w$ffr!#8A3!#8G'5O1S;gO1S;h!ue+2S;i!~B4!#8Q0cO2S;j!#8Q1;GO2Q;j!#8Q3c!#8QA!#v`';k!#8Q/cO1Q;k!#8QWFQ4G!#8Q%{Q8jO4S;l!v;$UO4Q:!&-a0;PQ;3Q8I!#H]16@!#wA$;mO4S;n!#W;C!#9j%S;o!#74%uO2!#71%p!w|08B!wt'!#7--z!#47$!&VO0!#Gm&!#:J/!#UQ:x!#:S/x!#:S8r!#:S:Q;r!#6q0!#rt$!#:F&!#:5$tO4S;uO4fsQ;ifrQ1yft!#8U5!#3J+]Q86O4Q;Y!#8X$!#3/%!zQ$!yz4Q4QQ!&,#1!{,%!ws0!#:u0:A!#:u'vQ;TQ;^!s3%w!{Z6@Q!{J1x!{J4S;yQ!&+Y1;i!&+Y'4cQ4e!%tX1sQ4g!%t?%:@Q!z_%!%t?:!&%q9!zW%!x^&!#5t08SQ;s!#;@%zO2S;{!#6#%O4S;|Q:?Q;nO4S;}!~K$uO4O5fs!%WC%;i!%t`$r!%t`$tO!%t`2;yO2S;~!%t`%s!&#f/:@O1S<!&#f1:@Q4gfJQ!%t`3<0!yA$58!%sM$;~!%sM,zQ!wR$!w34Q5=Q!%{M1!x[/!x<%!{q0]Q9n!#8t/!#?v%!#515@Q;gO1S<!#7h+2S<2!x]5<3Q!%{-1;x!%{-'5HQ!%z73sQ!%yv'9m!x]B!%yv,;!#S=3!~q2:a!~q&S<4Q;qQ;!&aE$!x<-x!x<B<3O2S<5!x<,!%yv,9mO1S<6!x<19mQ5KfH!x<66!x<%!%xc%<5!x<%7Q1<Q9GQ:`Q;YO2S<!#a=$!#CK/!#49-tQ;zQ8v!#?Q$S<8O2S<9!$?;1wQ!$?;B;{O!$?0&!sd+!$?0'tQ;X!$&68!tV+!$?8'!sd-!$?87w!su&!u$'O2S<:!#DC+!uh$;Q8|Q;XO1!$:|':`O2S<<Q73fwQ74fw!$:|'xfQ!$:|F<<Q<;!tq':O3S<=eQ<=!#Bt&<7!s<$e!$-|5:`!$-|$;Y!$:m%<>Q9[!we'!t>+<>Q<:!#C-/{!zS6!z4%!|}0~Q:A!#8L/O4S<?O4fsQ<2!#8I1!#Bp6@!#Bg6!#cg4!#Bv09]O1S<@!#BW,<A!s3,!s9'!#T54<C!#B}%<CO2O3S<DQ!$:I-!$:--<BO!$:I:!t:$!#d?8!tb$!#B}$<E!#B}5!#74$!s80!#NS%Q<9O2!#?D';mO4!#?0$!vj&!#:C4!#4d0F!#<T3!#Bg/<DO2S<G!#Bg1<!ye$G!#Bg2<D!#Bg@!uP$O4O2S<H!#Bg-!s^$<H!#BgWwQ4x!#Bg$8JQ9BO4S<I!vI,!#@n2S!#@qAy!#@q/y!#@q7<JO!#@q:<J!#@q-!#<G$<!#Tu$7z!{H%LQ:^!x61oQ5dQ8j!#da-:>Q7K!#bj$<M!x?'!v#<V!#Eb&S<N!#DI%vO2S<O!#dD$!#>;-;3!#=u&<P!#DL/{O2S<QO2S<R!y|3:a!yt2S<SO4ftQ<FfsQ1yfu!#C$5!#3V4;2!#3V%{!$;T%<9!#Tl,6vQ<9!%Ew$<TQ!#8G36}!wm3tQ<K!#8M,U!w=%6yO2S<!w=$W!#d74<8!#7t171Q!sN+!%Mr2!sW&!s}+O2S<X!#7W'<9O2S<YQ8|Q<8!#d$36}Q<Y!s\&Q<X!#S32!sE%!%HW%!sE/<T!s5&!%;M$<9Q7CO3S<ZQ7EQ<9!%H?3<ZQ<X!#6{/|!x+0!z+8!{w/<UO2S<[O2!#L2$<\Q9CQ<MO4S<]O4S<^Q1yQ!x];!#c~K!s/$!%E\/<!$JD4<`!#6a&`!#6a$a!%E\/!#4p$20O1S<bO1S<c!#6;,!$Iy&!%EI&<!#R@0<!%:y,<PQ!{I2!|T+!#6M%W!&{z%!{_5O4S<eft!#D@6!s%$2zO1S<fO1S<g!#6b-h!|64!#6b0aO2S<i!#6b2FO2Q<i!#6b3a!#6bA!#RK'<j!#6b/aO1Q<j!#6bV!%vU%V!v%%9kO4S<k!yo,;P!#6bPz!#6b/z!#6b8l!#6b<l!#6b5m!sU%IO4O4Q;!#Lt0!#5k&!#Bp2z!~@$m!#3K,!&6&$!#9;$o!#66/7`!#66'p!#74D!#:/$S<q!#74%wO2S<r!#74$!#:9-;T!#8e's!#74/|!t^%!&e%95!&o=$Q;3!#9,'!#8t$O4S<ufuQ<hftQ1yfv!#dp87BQ<[!%H/$<W!#S>,|Q!{D$!zm4!~FQ!{z0!s>/!s%-!%Q^+S<v!~b/wO!~u4x!s95y!#30&!%_h$<z!%6,/!~x0x!#BP/!sA0w!sA,!%Je$<vO1S<{Q!%<m$<{!t'%|O4S<}!#3V\!#33%LQ<Vg02ZcS<~!%jG&=0O2S=!s0$!#3y0S=3!#<],=!s'$5!#4#5@Q!#3o/=6!#3oAzO2S=7!#3o2hO2Q=7!#3o3z!#3oA}!#3o&=8!#3o/zO1Q=8!#3o8!z]$=6!z]@5UQ<W!%>_+<|O3O3S=9Q=1!&8d%=9!vt,!#<}%WO2Q!vw+O2!sR$jQ<W!x8$|!&K#$<V!sI-!&A$+|Q!vz$!v[4Q5SQ!&G~=!#E==1Lf{!&G~&=:!#D'+=;Q:^Q<!%In%!xE%<!#9F8@Q<fO1S==!xM/>!xM5!&Gh1=6!&Gh'5`Q5b!#8:G!#7s15d!#6G,!#5E0<sQ!#4C:!{S2!#Av%n!#Av+!we/O2S=?!#4s/S=@!#4v+S=AO4fuQ=>!y?DQQ5gO3S=BQ=:!y4'B!y44QO2!&G0&=:!y/$QQ!&G',{!&G'2|Q!w^$!w74Q5mQ!&E17!xH%!vC&\!#I?/<O!#Yq%O4S=C!xg,D!~-8!x_1E!x_6!&Dv0=>!&Dv'5tQ!&D#I!#=T=1Lf|!&6~+!xv%S=F!#<B+!#;_$;UO!#K\%!wq'E!wqBfvQ5xO3S=Gfv!wo'G!wo2fvO!&Cc'vQ5jfvQ!&Cc%Q5zfv!&C^&!wi'DftQ!vA4!#:KH@!#:H2<b!#9]3=H!s95I!#9p%=IO2O3S=J!&L/3HO!&@~,!si$!#9u5<c!s<$5nO4S=K!yf0!y9%!w2&!#9R,!#8`$!s2%9kQ=!$5~&O4O4!#3I7!'7>+S=LO2S=M!#8k@=JO2S=N!#8k1=EO2Q=N!#8k2=J!#8k@!uK$!#8k$O!#8k-!s^$=O!#E\D!z15!|_&]Q<r!#Bj&=PO4S=Q!#4N8!#3W$;!vA'uQ=M!#3TB=1!zb&R!#9b,R!zc,=0!%~J$=!s'$T!sK9!#3y$=1!{1+Q=TQ5jQ=1!{3,6!sq'O6g02[AQ11Q!}9'O1Q=S!#>n$!s+$~!&#k+O2S=Ug02[^!w&$UQ=Sg02\:!#:x,Q1SO3O4O6!&Lq6=LQ!&Lq5K!#S/'!#R_$3KO!&Ll&=M!&Ll$=VQ5|!se+!#Q4&=VQ3K!#Q4/}!wB'!wZ@!x8&>Q=?!#5q,W!wk9!~-4!#a774!~=14!s%:!s_'2!&`_3!s$7S=X!s95Y!~`'Y!~`%ZQ!&L]<!sf$!~]&!&LM/@!s+1!s%$!#404!t?%[Q!&LR$=[!t?%\O2S=]!#9z6!&tG&3KO2S=^Q=P!#7I%WO4S=_fuQ1w!{i4S=!&z20=ZO2S=a!~e3MO2Q=!&z/3=Z!~eB]!~e+b!~e0ZO1Q=bO3dQ!&LM:!uD+=VO2!uA0fu!z\-!&LM&=\!#DT$c!~B6!t/,!u{$!sJ?=`!&LMU7JQ7K!#@\$9CQ:>!#Q9-!#Yf11Lf}!#<M,j!{a%d!&LM2!#PH&!s\&!#Qi'{!#S>%!#Sg@{!#Sg/{!#Sg7=!&kV$!#Sg6=e!#Sg3!#S&+=fO2S=gO2Q9k!#R+1!#RJ$xO2S=h!#Fp'i!#S4C!#VY%S=jQ=h!#S&%!#@',;q!#Ed&!#S#-}!u4$!sv8!#E_7=f!#E_6S=!&}T$=l!#Eb%TQ9B!#d`1=l!#9d%O4S=mO4fvQ=cfuQ1yfw!#9?5=VQ3K!&O/B=dQ=^Q!v:'!s|%f0!s{;4Q=cQ1wQ6EQ=LQ1v!~k$\Q1!&;|$v!&O&&g02\]Q!''&9!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%xj!#;t6!s$~!s$~!s$~!s$~!s$~!s$8S=nQ!']K$3!'y+&!#rt10!#;dG0!#;d+70!#;]3o!#;]<o!#;]<!#9S6!#s[$S=p!&Pr$!s,$!$/z&S=qQ!&TN+2]lQ!uS%=qO3!&TS$fz!uZ$!$I=1!&BICQ!&@_-;!&I;AIQ11Q!&?5$!&?''[O!&?'1f0f{fT!$,A'!#D'&=qfzO1!&LA1!wX4|!wXH|!#@>/|!#@>8!$>V<=r!#@>>s!#>78tQ1pf|O1f1!'MU&Q!s:+O3f0i2J2E!&VE$J!s+$!&Kw$J!sR'p!uu$1!s,$O!&V/'pf{O!&`p$fQ1Vp+01@!#DmE_Q7`!#Dm%lQ:]O4Q;Q!sB&!#nz11Lf~!#Dm+9!$dW$=!#x00=!$|%0=!$A]$:>!#B61!#C4$yO2S=u!#B@%!$DpD!#Fd%=u!#C-$!#Fd-<R!#FM%!#C-/~!#C-G!$5[$S=v!#Be%q!#E34=v!#E%%O4O4fwQ1wfvQ1yfx!#Ae,!#}^%fIQ6mQ=gfjfiO4Q=kf0O6i2K1!&iM$K!&iG%!&iU'!s6,!s>/!s:3!s-i!s+$!&RlA!u<$!&]ja!&f}'10211000!s'$OBi2L2SO!sj$L!t<%i2M2SI!s2$M!s8%!+6R0fTQ!+6=5o!+-g4!+5vEg02_6O2!+5E5e!uG/!s+$L!s+$Mi2N2BR!s2$Ni2O2F!s2%Oi2P2MI!s2$Pi2Q3SO!s?%Qi2R3SI!s3%Ri2S3SPB!s3$Si2T3SP!&i|$Ti2U3x3!&N1$Ui2V3x3!s@%Vi2W3x29!s3$Wi2X3x2!vw%Xi2Y3x27!s3$Yi2Z3x!tz&Zi2[3x!u5&[i2\3x2!zK%\i2]3x2!#8E$]i2^3x2!tC%^i2_3x2!tC%_i2`3x1!tC%`i2a3x1!tC%ai2b3x1!tC%bi2c3x1!tC%ci2d3x1!tC%di2e3x1!&lK$ei2f3x1!tP%fi2g3x1!tP%gi2h3x1!tP%hi2i2x!t$%ii2j2x!t#%ji2k2x!s~%ki2l2x!s}%li2m2x!s|%mi2n2!&Qh%ni2o2fc!s2$oi2p1F!s1$p!s+$!uI%:i2q4sou!'4K$qi2r3si!'[m$ri2s3bch!s3$!'O%$7i2t2SP!s2$ti2u1Q!s1$uo").
Qed.

(* ===================================================================== *)
(** ** back from the library call: the first note                         *)
(* ===================================================================== *)
(** + 0x2344: back from compress2 (a0 = rc; s2 = the level): s1 = rc ; j + 0x2368 ; the fmt ; a0 = V ; a2 = s2 ;
    a3 = n ; jal dsl_note *)
Lemma u1_s9c2 : forall (Q : machine_state -> Prop) (SP : Z) (n lvw rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n rc (Z_to_bv 64 (SP + 504))
                   (Z_to_bv 64 U1_FMT) lvw n x14 x15 x16 x17
                   lvw x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n x9 rc x11 x12 x13 x14 x15 x16 x17
                   lvw x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_C2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U1_RET_C2, U1_RET_NOTE, U1_FMT in *.
  (* mv s1,a0 ; j ; auipc ; add a1 ; add a0,sp,504 ; mv a2,s2 ; mv a3,s0 ; jal dsl_note *)
  do 8 zstep. exact K.
Qed.

(** + 0x2360: back from compress (a0 = rc): s1 = rc ; s2 = -1 ; the fmt ; a0 = V ; a2 = s2 ; a3 = n ; jal dsl_note *)
Lemma u1_s9c : forall (Q : machine_state -> Prop) (SP : Z) (n rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n rc (Z_to_bv 64 (SP + 504))
                   (Z_to_bv 64 U1_FMT) (Z_to_bv 64 (-1)) n x14 x15 x16 x17
                   (Z_to_bv 64 (-1)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n x9 rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_C) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U1_RET_C, U1_RET_NOTE, U1_FMT in *.
  (* mv s1,a0 ; li s2,-1 ; auipc ; add a1 ; add a0,sp,504 ; mv a2,s2 ; mv a3,s0 ; jal dsl_note *)
  do 8 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x2380: the rc and dlen' tests: the report, or the second note   *)
(* ===================================================================== *)
Lemma u1_s10 : forall (Q : machine_state -> Prop) (SP rcz dl sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dl < 2^64 -> 0 < sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 dl)] ->
  rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (* rc <> Z_OK or dlen' > SC_OUT: the second note *)
  (~ (rcz = 0 /\ dl <= 16384) ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_NOTE2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) (Z_to_bv 64 (SP + 504))
                      (Z_to_bv 64 U1_FMT2) (Z_to_bv 64 rcz) (Z_to_bv 64 dl) (Z_to_bv 64 dl) x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs))) ->
  (* rc = Z_OK and dlen' <= SC_OUT: the report *)
  (rcz = 0 -> dl <= 16384 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_REP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) (Z_to_bv 64 (SP + 504))
                      (Z_to_bv 64 U1_OUT) (Z_to_bv 64 0) (Z_to_bv 64 sout) (Z_to_bv 64 dl) x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_report) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC DL SOR MI DLC SO KF KR.
  unfold U1_RET_NOTE, U1_RET_REP, U1_RET_NOTE2, U1_OUT, U1_FMT2, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* ld a4,264(sp) ; bnez s1 *)
  zstep. zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_f B0. try clear B0.
    (* lui a0,0x4 ; bltu a0,a4 *)
    zstep. zstep.
    destruct (Z.lt_ge_cases 16384 dl) as [GT|LE].
    + br_t B1. try clear B1.
      (* + 0x23c0: auipc ; add a1 ; add a0,sp,504 ; mv a2,s1 ; mv a3,a4 ; jal dsl_note *)
      do 6 zstep. apply KF. lia.
    + br_f B1. try clear B1.
      (* ld a3,16(s8) ; auipc a0 ; add a1,"  out" ; add a0,sp,504 ; li a2,0 ; jal dsl_report *)
      do 6 zstep. apply KR; [reflexivity| exact LE].
  - br_t_by B0 ltac:(first [ apply (mod64_nz2 rcz); [lia| exact RNZ| exact B0]
                           | apply (land64_nz2 rcz); [lia| exact RNZ| exact B0] ]). all: try clear B0.
    (* + 0x23c0: auipc ; add a1 ; add a0,sp,504 ; mv a2,s1 ; mv a3,a4 ; jal dsl_note *)
    do 6 zstep. apply KF. lia.
Qed.

(* ===================================================================== *)
(** ** + 0x23a8: keep(V, K_ZBUF, sc_out, dlen')                           *)
(* ===================================================================== *)
Lemma u1_s11 : forall (Q : machine_state -> Prop) (SP dl sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= dl < 2^64 -> 0 < sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 dl)] ->
  rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 2)
                   (Z_to_bv 64 sout) (Z_to_bv 64 dl) x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_keep) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_REP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DL SOR MI DLC SO K.
  unfold U1_RET_REP, U1_RET_KEEP, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* ld a2,16(s8) ; ld a3,264(sp) ; add a0,sp,504 ; li a1,2 ; jal keep *)
  do 5 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x23d8: snez s10,s1 ; j + 0x2944 (and + 0x23bc: j + 0x23d8)       *)
(* ===================================================================== *)
Lemma u1_s12 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_NOTE2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold U1_RET_NOTE2, P_ACCT in *.
  (* snez s10,s1 *)
  zstep.
  pose proof (snez64 rcz ltac:(lia)) as [S1 S2]. rewrite ?S1, ?S2.
  (* j + 0x2944 *) zstep. exact K.
Qed.

Lemma u1_s12k : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_KEEP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold U1_RET_KEEP in *.
  (* j + 0x23d8 *)
  zstep.
  eapply (u1_s12 _ rcz); [exact RC| exact K].
Qed.

(* ===================================================================== *)
(** ** + 0x2944 .. + 0x29a0: the shared accounting tail (P_tails.tail_generic's r2 UBSan twin)  *)
(* ===================================================================== *)
(** the V bytes the tail writes: n_ok .. last_rc ([V+88, V+120)) and digest ([V+160, V+168)) *)
Definition tail_fpU (SPF : Z) : list (Z * Z) := [(SPF + 592, SPF + 624); (SPF + 664, SPF + 672)].

Lemma u_tail_generic : forall (Q : machine_state -> Prop) (SPF : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (op rc : Z) (k : pconst) (af rep : Z)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> vmc_wf v ->
  mv_n_ok v + 1 < 2^64 -> mv_n_liberr v + 1 < 2^64 -> mv_n_skip v + 1 < 2^64 ->
  0 <= op < 256 -> 0 <= rc <= 2 -> VAT psegs m (SPF + 504) v -> PCONSTS m SPF k af rep -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (y10 y11 y12 : word),
     VAT psegs m' (SPF + 504) (acct_vmc v op rc) -> munch (tail_fpU SPF) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17
                      x18 x19 x20 (Z_to_bv 64 op) x22 x23 x24 x25 (Z_to_bv 64 rc) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ARM_EXIT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 (Z_to_bv 64 op) x22 x23 x24 x25 (Z_to_bv 64 rc) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_U_A01_proof ()) [] "#4cjp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip'2p'3g0000S10p-0pB1000g0017S11g02`Og001US12g0028S13g002VS14Q!s%1g003;S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g003`S1=Q12Q13Q17!s\%>O1!tO%S1?g004BQ!t=$4nS1@!t4$!t+&AO1S1BQ1<O2!sh'!t0$CO1S1DQ11Q!u2$aY!s1%Q1<!s%tg005nS1Eg007DS1FQ!v/4!s%C@!s%$!uH&GO1S1HO1!s4%I!s/%!s$7fUO2Q!tE$=5S1JfVQ!tJ6@!s/'!vG$KO1S1LO1S1M!sr02g00Vk!sf'!tW&N!s6$!wq$OO2S1PO2g02bkfVO1g006hS1QQ1Jg02d8S1RfWO1!sX$5O1O2Q1PO2Q!sG'eDS1SfX!sG=fTS1TfY!sG4g005SS1U!u^%6JS1VfVO2S1WQ1Q!uh0:!u'%XO1S1YO2O2Q1UQ1WQ1EfVQ1NO2!u4$gbS1Zg008cS1[f[Q1Jf]!vU1@!s%'G!w41S1\O2f\O4g02hjf\f^fWfVfUO5g01efS1]Q1[f]O2Q1?!y4-ZQ1[f3Q1JfdQ1\!tR$j;S1^fcf_f^O3!sv$kMS1_g02lQS1`feO1fcf4O3g02miS1aQ1[fdf5O3Q!t3%6O2S1bg007bS1cQ1[fig009kS1dg00:mS1ef^g00;oS1fQ1;fhO2S1gf]f\f[fZfYfXfWf6f5f4fSfRfQfPfOfNfMfLQ!sW%cO2S1hfKfJfIfH!s;&bO2S1ifGfFfEfDfCOOfe!sA%g02nmO2fdg00?ES1jQ1<O1S1kf7g00?gS1lQ1[O1O7O3!~4%!s+5i203y12pB1120i213y11!s3$1i223y10!s3$2i232m'!s2$3g030AQ1`faO1f_O2Q1_!s4+f_O3g031JQ1[f`O2Q!ve%`f`!s>$2Sfbf;O2g033aS1mg034jS1nfbO1O1g0368fcf<O2Q1mQ1Rfc!s=&7Dfdf=!s=&Sfd!s=&8Tfef>!s=&TfeO1O1Q1Ug01gDS1oQ1[feQ1Jfgg039bS1p!tH$;7S1qfgO1O4!zk$!sN1<MS1r!sN$=aS1sf`!yG'!sO3?6S1t!sO$@KS1uf`f^O2O4O2Q!y3&Q1dQ1ef^Q!xr4VfUfT!xr5!xh-!x^8!|@-@!|C1!|R2!s8/!#3\%vO1S1w!|f/x!s1,y!s>,O2S1zfdQ1kffQ!yV-f8!uv&gQ1JfiQ1pO2Q1qfi!ve1hQ1JfjQ1rO2Q1sfcfbfa!v[-!sE'tO2Q1ufcfa!vQ'!sg'iQ1Jfk!sg+dfcfb!sg-!sE'!sg&dfbO2O4!w8&m!w8&b!|H&lO2S1{fa!x2%!wJ?!sW&gO2!}H2fO2!w['fGOOfiQ1zfhQ1kfj!v<00!tn&kQ1Jfm!u5+ffefd!u5-lQ1Jfn!u5+gfeO2O4g00[cS1|Q1[fpQ1e!x^'foO2S1}!u{%!u=A!sW&jO2S1~!yn'!s;&iO2S20!uM%fKfJOOflQ1zfkQ1kfm!u='g00CAS21Q1C!y~$!y]/!#:x4!z>/!#;81!sS2!#;8'S22!z=-23!z2-!s9&4!s955g00CdS26Q1CQ25O2O3S27g026SS28g027?S29g00U@S2:Q21Q1B!u5$KO1S2;Q26!s7&!t'$!sd$<!sL'N!sD-3!sD%!sA$3Q1wO1S2=!s@$2O1S2>Q26Q2=Q2>!sj%?O5S2@!t7$6O1S2AQ1dg00]\S2BQ1<Q!s+@g00^I!#7Q$2Cg00_6S2DQ1<fJO2Q2CO4Q!s5%XO2S2E!s8/`O2S2F!sr'C!s<&Q!s]&S2G!sP+dO2S2H!tJ1!sV'T!sV+I!s8&\O2S2J!sN3N!sN+KO4S2L!t'+eO2S2M!uU7!sa'V!sa+N!s8&^O2S2O!sN3O!sN+P!t++bO2S2Q!s~8Q1~!sW+R!sU&ZO2S2S!t#3L!sN+TO4O4O4Q1k!w\=!s\'W!s\+U!s8&_O2S2V!sN3P!sN+WO4S2X!s=&cO2S2Y!t%9S!sY+Z!s8&[O2S2[!sN3M!sN+\!u,$!un&}O2S2]!u2?U!s_+^!s['!#9&$nfnO1O2S2_O2!vn320!s\&!wD+aO2S2`!t19R!t1+a!s8&YO2S2b!sN3K!sN+c!wC%O4fl!#:a3!~}%yO1S2d!~Q+2S2e!#4G1O7S2fg00F8S2gQ1=Q1DO1S2h!t;$DQ27O2S2iO2g00DWS2jQ2hg00_XS2kQ1[Q1zO2Q2iO3dQ2gg00T`S2lg00`ZS2mO2S2nQ2jQ!s9$a:S2oQ27O1Q2m!sW%Q1=g00b:S2pg00bZS2qQ1!tu$rO1S2sQ2DQ2rg00cFS2tQ!sD$Q2@Q2AO4O2S2uO2!t,$sg00cfS2v!t,&uO3dg027kS2w!tt$!ub%fmg023cS2x!vJ$}g00WHS2yQ2=Q1;Q2?O3S2zO3S2{g01XoS2|Q!s%7g01YNS2}!#6G+~!s1+30g00J8S31Q1>O1S32g029<!#D~$9e!s-%:Cf0O1O4i242bspB0124S33Q2_!#4o$eaS34Q2pg02;CS35Q1?O2S36Q2tQ!s4$g02;lS37g02<US38Q1!y:%<f0!}>=!s+%cQ2b!#5L%`Q2aO4S39Q!#3v+!{E&f]O2S3:Q2PO4S3;!{#+fO2S3!sr+XQ!}G:!#;b%kO2S3=!zn'3>Q2[Q!}0%S3?O4S3@!#3?B!#7G$S3AQ2FQ2GO4S3BQ2HQ2LO4S3!t<1pO2S3DO2S3E!sn1NQ2OQ2RO4Q!#5P+ZQ2SQ2TO4S3F!|U&5fmQ!y1&z!|^&2AO2S3GO3flQ1kO5fnO4O2i251x!w|$5Q34Q10Q2!v6$Hg02=ES3I!#Ae%JfoQ1\O2S3Jg01VQS3Kg01iYS3Lg01j^S3M!#K1&3AaS3N!#3R$O1Q3KQ3LQ!sE-BmS3O!sE=D=S3P!sE=EGS3Q!sE=FUS3R!sE=GfS3S!sE=I1S3T!sE1g03J@S3U!sJ+KES3V!si3!sE,LTS3W!t0=MaS3X!sE=O1S3Y!sE=P?S3Z!sE:Q1!un;Q1!ui;Q1T!u@=QLS3[!sE=R^S3\!ty=SmS3]!sE=U:S3^!t'=VHS3_!sE=WVS3`!t'=XhS3a!sE=Z9S3b!sE52_O1S3c!sV5[LS3d!su=\WS3e!sE=]dS3f!sE1g03_0S3gQ!#7;9!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%030!#S72!s$~!s$$S3h!sKE!s$1S3i!s95j!s95k!s95l!s1,m!sD3!s$kS3n!sKE!s$~!s$~!s$~!s$~!s$US3og03`5S3pg03a@S3qf!xC%2!#?J4bIS3r!#?i<cUS3s!sE3gQ3hg03dbS3t!sB%g00HlS3uQ3LO1O3!s$_Q3nQ2_Q2{fA!#P~$!sz$Q2D!tI$c!#pO%>VS3vQ2{!#I%$2>O2S3wQ1JQ3Jg02?eS3xQ3nO1S3y!sV$@ES3zQ1<!sY$!#DB$Jg00BWS3{!#Pi$O2!#]d$2!sF&3w!s_%cS3|Q1}Q2=Q2?O3g02AnS3}!tD&O6g03f1S3~!s7$Q1\!u6$gQ11!td%40O5O5O:g02DHS41Q3HO1O;g00A0S42Q1<g03g9S4!#PZ$~O2S44!tw$jQ1<f0!wP+h@S45Q1nfoO1fkO2O2S46O3i261bpB0126Q42Q11!#X/%!tO$j!#N%'Q45f0Q!ub%3=O2!u_$!sf%71z!sf$7!sf%fj!sa5!tE'0!s]+!sX&2g!sM3nO1fj!tl%7O2!t@&!uM%8g00FRS49fjg00GeS4:!t;%3ug00ILS4;O1Q31Q4;O1g00JXQ11f1O2S4<g00K6S4=Q11!sB$KTS4>g00L8S4?!s;'LcS4@g00MBS4AQ4Ag00MbS4Bg00NBS4CQ!sQ&Q4@Q!sG$Q!sB%fS4D!sB:OJS4EQ11g00P5S4F!w#$VO2S4Gg00PXS4Hg00Q?S4I!sA$5O2S4JO4g00QbS4KO7S4LQ!t,9Q!t$$Q4Jg00RBS4MQ!t-&YO2O4Q4KO7O7Q1jQ4AO1Q!u59Q!t+EQ4Mg00Ri!s4$!t/%NO2S4NQ1;O3S4O!t:+S4PO8g00SL!sw,BO2S4Qg00Snf0f2Q2gQ2lQ2:O2S4R!#[p'U`f0f2O2Q2:O3dg00VL!vH%f1O3O4S4Si284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!y~$;S4T!su$UQ1EQ1Vf0O2S4UQ1Qf0Q!#|T,!sB$1O2Q1Qf1Q1P!zE%V!#x,'!sp$Wf0fkfDO2i2<7__arith!tB$<!{|$6!zq&2_O2S4XQ49!|_'4:!{F';!sP&!|324XQ48!|0%7O3S4YeQ4Ye!sL&44!s<$eg00mgS4Zg03h^S4[!~T&3S4\g03iJS4]!~g'!t0+4\Q47Q1<eO3Q!#o|$q!#Xc%!#Z,-3CQ!#Y=5!#d$0oO!|]$^O2!#YT'!#YC$S4_O4fmQ2eflQ1kfn!#_h&Q!#oh8@!#oY3@!#cN0!s+5KO1S4`O1S4a!#:H'4b!#:[34c!s95dQ!#oW$4dO2O3S4eg010CS4fQ4[!#oJ,@!$,5$4gO1S4h!#o4+!sy$!#o4&BQ!#om-!tO$!sA,1FQ!tq%i!sI&4iO2!{$%jQ2AQ1d!#^45!#_t6Q46O2Q2PO4O4Q3<Q3?!#k9$!w,&!wW&!#z],!#fr/4k!wL2O7!}/$!#fb&4eO2S4l!#dz%hQ!#fX$2eO2Q4lO3dQ!#fC&Q2oQ4e!#f>-!#ey&Q!#et'!uP$O4O2S4m!#et&Q2v!s^%4m!~-%dWS4n!ya$<!#_#%!v%8!s+0TQ2S!#c>%QQ2ZO4S4oQ3!z[3!~'%pQ2W!#k<,gO2S4!{K+!#av$!t%/!#a}'{!#c1&4rQ2JQ2K!{3%s!#oGD!#e%$S4t!#e+'4uQ2MQ3;O4S4v!#c-/qO2S4wO2S4x!sn1U!|o3p!ye$2Q3>O4!#eA,I!#dv&S4y!tp%zO4fnQ4kfmQ1kfo!#|',2i2=1tpB012=Q4ZQ4[Q4^Q3=O3Q46f0O5Q!#>u%2SeS4{g023>S4|g00h0S4!#@7$1Q!#wT$15O1!#wQ%!$4?'O3S4~O2S50O2!tk$!#?O-!sM,S51!#=}%6S52!tB%!sJ'VO2S53!sc+Q4{f0Q!sv$!s[,!sX1JQ1V!sH$O2Q52!#>v%51!#BL'1J!#6v%53O2S54!sR&S55Q3}!sb+!#5g&55!t7$!#6Z'{Q53!tN,eQ4|g02TmO6Q4Zg0128S56Q4|Q!#mO'4~O3S57O3S58g02F=S59!sG$=!sA$!t7,8Q51!#6x/r!ye6!{=7!#AK/pO1flO2S5:O2S5;O2!{T'4qQ4sO4S5<!~{$!y':!#7&<!#6p7XO1S5=!#6<'5>!#6O35?!#6O%5?!x~$5@g02EQS5AQ56!#5|5!si$!#5|,V!sA,19!yj&5BQ4~O4S5C!#6#/!uP%!vF&vQ!|O;5!z0$D!|F+4yO4S5E!|:$5Ffn!#603!$&74xO1S5GO1S5HO1S5IO1S5JO1S5K!#6X,5L!}#4!#6X/5@O2S5M!#6X14kO2Q5M!#6X25@!#6X@!v%$O4O2S5N!#6X-!s^$5NO3dQ!#6SS\Q2[!#6S%YQ2IO4S5OQ!#6%'!#4?1!z<%qO1fmO2S5PO2S5QO2Q2G!#6j,hO2S5R!wi'uQ!$$X2!#qi0!so$!#}S'5TQ!#sy%O4S5UO4S5V!#6wB!#8b$S5W!#8e'5X!|N1O!|,&S5Y!tJ0rO2S5ZO2S5[!s|03AQ4pQ4rO4!#8w,^!#8^&S5\!#|b%oQ5LfnQ1kfp!#6n-!#6i%!~J$f0O5!~H+!z7$!yH4Q!$22D!#AW7!}h-!}T%S5]!s,%^!}W5_!s95`!}j'`!|~%aQ28Q29Q!$1]/wO1S5b!}p-_!}U'c!$1]5!tH$!~6&2=Q1Y!#8z&Y!sZ%dO5S5e!~-<!yI6!$&J1!#DdC!s%[!vY%!v;,f!vN3!sE1g!s=9!{a$iO2S5j!#C2&4xQ!#3}$!#3z5@Q!#3R0!#=S4S5l!#3U0aO2S5m!#3U15LO2Q5m!#3U3a!#3UAe!#3U'n!#3U/aO1Q5n!s^$!$%s/o!#{c%4w!#;@+5dO3O3S5oQ30Q33Q5i!|P$4Q!$$:,Q37Q!$$0'5c!$$0'!~:/5YQ!}<55D!}<+5\O4S5p!#}=%!tX'5LQ3GO3!};$O5fpO4!}5&!#},&5lO2S5qQ!#}$$oQ1JfqQ1!$LG46O1S5rO1S5sO1S5t!x>%uO1S5vO2S5w!#tP4jSS5xg03kiS5yf!#eH$!#ty7m8S5zQ!sJAnKS5{!sJBo`S5|!sG$!sE7410S5}!sE=2@S5~!sE=3TS60!sE<2QQS61!tn&!}='!$F8$62O2!sy94eS63!t@=69O2O1S64!sA57N!sA%5!sA-g!sj78c!t&15iO1S66Q!#ap,S67!#aQ<kQ5iQ5o!#W-$!#aQ066!#HG$vQ5!yM'YO2S68Q1JQ5wQ3xQ3kO1S69O2Q!#aB$5o!~A'!#ET&4wO2!#VP'!sA$68O2Q3|!|R$=!|L$Q3}!t'&O6Q3~!s2$Q5vQ3k!#a-%!sA$5O5O:Q41Q5qO1O;!#I&&14YS6:Q5;Q5iO2S6;!|N$!#`y00=RS6<Q5PQ5hO2S6=O2S6>!#G~/1Q5:!#`526<f0!sX$O2S6?Q!sX+!#`406<Q5:!sM+@!#`1'5;O2S6AQ49Q5:g04:3S6B!#F:'!#XK%pO1f=O2Q4:flQ4TQ4Wf0fmfFO2S6C!#Y;'4!#Xk36<Q6A!tC&Q6@!#I0+!sE/!tV&!v5$D!sP46;!s5%g018PS6E!vH$19:S6F!vl&4S6Gg019fS6H!w#'!tV+6GQ6@!#I?/s!#5'5!s8&!#?u05j!#H|&5[Q5pO4S6I!#?3$k!#?31!#XzW!s>:4g!}d%JO1S6!#9l'S6LO!#:d26M!s95!#=z$CQ6NO2O3S6Og01:mQ6F!#>C%!#Xl-!sf$!#IS+!sA0L!sA0!#??-6J!sA%O4S6P!#Xi;!#Er76>!#EY+5RQ5U!#T[$!vt&!}H&!#8A05!u}$Q!uY+2S6R!#CP3!#<h/6OO2S6SO2S6T!#<k0kO2Q6S!#<k26O!#<k&S6U!#<n8!u^$O4O2S6V!#<n-!sa$6V!sa$W!#IHTKQ2J!#IH%HQ2^O4S6XQ!#H_'!#FZ$2a!#I#,!|0$Y!zk7!s+%!#I#0nO2S6Z!#I#&6[!#H,,6\!#XuD!#K3$S6]!#K6'6^!xB05j!#Jm/!tD&sO2S6!$GG,!s+$4tQ5DQ5TO4!#D`,N!#J`+O4S6`O4fpQ6RfoQ1kfq!#Hv5!~Z$Q6FQ5Q!~U$Q6>!#Xd+Q43Q6>Q1{O2S6a!t/$!#X,/45g00<US6bQ6<!#M6%rO1fnO2!#6l%c!#Ps<!s%p!#Ej8!s$SS6dO2S6efmO2S6fO2S6g!#8x16bQ6=!$hu%!#rr;5SO!#rr$!se+!#rm&l!s\5!sy$c!sy$!#rq%!s\-!#rq1!tL%6dO2fl!#9j$h!#ru+!wl$iQ49fl!#9J$11Q3uQ!#rf-Q4<Q!#rU%Q4>!#oO8!#p$\HQ4N!#oe+6j!#p|+PO8Q4QQ4S!#no$!#nc$!#nZ$!#nR%6k!#nR%4UQ1Ef0!$kd%S6lQ!#n216mQ!#;e,!#mz+6>O2S6ng00lVQ6=O1!#mj46nQ6i!w%%hO3S6oeQ6o!#;Z'a!s<$e!#a\%!{^%3S6pQ4]!{l'!#;H+pQ6h!#;H/t!~Q6!#4%1!#O3-6cO2S6qO2!#4<&6YQ!#3H&!}m;!#mTZ!s>5@Q1vO1S6rO1S6sO1S6t!{j,u!{}5v!s95w!#;[&w!#;[$xQ!#mW-!#;>/v!#;Y<u!sA01FQ!t\%y!sI&6y!#;\&z!#;\;!w'86g!vx?!#;\2@Q!#;T0{!#6-3!#;T0xO2S6|!#Q>16RO2Q6|!#;Q3x!#Q>@!uP$!#;N$}!#;N/xO1Q6}!#]mWPQ3:!#;K%MQ2NO4S6~Q!#;''4tQ4pQ2Z!#;K,jO2S7!#QO&!#:1/!s+%CQ2]!#:Y$71Q2V!#:B%S72!#;9D!#<|$S73!#=#'74!ww05j!#=#/!#;9%tO2S75!#;915WQ5DQ6[!#rd$!s@&U!#<r+O4S76O4fqQ6{fpQ1kfr!#;95!~>&qQ5SO3Q6g!#;6,6:Q6g!#G\$77!t+$!#;6/!#;'$!#;4-sO1fo!#;4%!#7>$nO2S78!#J2&79!#962f!#8P+6?Q!sF+!#Jv36f!sj+:!#82'6gO2S7;Q49Q6fQ6BQ6efmg016gQ6cQ6d!#8>2g0182S7<!#7\%!#8H&!#819!#8-?GQ!$&1'6dO2S7=!#89%!s^A7=Q4HQ!$%M,!#8V:Q1UQ1QQ1V!t,&>Q1EQ6d!$#_%f0!#8@%3Q4:fmQ6kQ6mf0fnfGO2!#MB@7;!#MB&7:!#MB57;Q!#M7%!sE/77!s5&!#AV'!y-%4S7?Q6H!y<'!t<+7?Q7:!#8^/u!{v6!}<2!#8^-78O2S7@O2!}O'70Q!|m'!{:;Q6OQ!#JM=!t<879!t1?!#JM5!#JP$IO1S7AO1S7B!#6#,7C!|t4Q!#J?16{!#J?'6UQ!#IHVW!~>$C!~R&UO4S7DQ!#4['5WQ4pQ2I!#4{,kO2S7!$'B&!#3s-!s+&!$'`$CO4S7FQ2F!#4+%S7G!#4{C!#6T27H!w$05j!#6T/!#4x%uO2S7I!#4x16]Q5DQ71!#td$!s:%3A!#6Y+O4S7JO4frQ7CfqQ1kfs!#I3>7@!#I3$79!#I3-{Q75Q!#zb2!#>T,5tO1S7!#Rm+7L!#i$%7LO2O3S7MO2S7NO2S7O!u1$jQ1=Q1?O1S7PQ2lQ7Pg04;;S7QQ1[fsf0Q2~!ut&?g04<;S7Rfsf0g04=?S7SQ2~Q3{Q1Cg00YGS7TQ1}O1!#5;$UO3O2Q1j!t-&Vn010!s#$20100!sz%Q7Rfsg04><S7WQ1JQ1Jfu!$aY$7XQ3xQ3mO1S7YO2O1g04?;S7Z!t1$S7[O3S7!sO$]!#|w'7^!#|E1ftQ7N!~j%!sA$32Q7ZQ6ZO1S7_Q32Q2jQ!up'Q!uk&!sc,u!vV%2S7`!u~-!u&$Q7`f0!uW$!uO47]O3i2>1l!tc$>Q42!$7y$!s+$!t=,f0!su1Q!uH%a!sy;!uY%g01TDS7bQ32!sb&rQ!vX+t!vX&cQ7YO2S7dO1S7eO2!sM%!v2/LO2S7fO2S7gO2Q7_!s%$b!zr$2Q1?!%<B%7h!s`$O1!s,+eQ7g!#:v%7h!sL'i!sE&O2g02[^S7!#6?$gQ7eg04@;S7kQ7dQ7fQ3zQ11!s2&7fQ7jQ11!u/&JQ1\!u,&lO2Q7dg02\:S7m!uL$Q7YO3O4S7n!s[&!sg%!#b/$!u?%oO4O6O3O4O8Q2g!xX$_O2O8!{K$!vH'eQ7_O3S7p!s6&g!s6$O3g01ShS7q!sP$\Q1?!wp'DQ1?f0O2S7r!wu,t!w9,v!w9&s!u2$O1S7tQ7ZQ3DO1O3O2O3i2?1o!x&$?Q2g!y}$]O2Q7af0O6i2@1HpB212@!z<&!tb$2~O4g04AFS7u!s;&!$b/2Q3Nfs!#hY7Q3O!s@<P!s@<Q!s@<R!s@<S!s@<T!s@3!$L`%Q3V!s@<W!st<X!s@<Y!s@<Z!s@;1!uF<1!uF<1!uF=[!s@<\!s@'S7v!tm4]!u/<^!sw<_!s@<`!st<a!s@<b!uc<n!sZ<d!s@<e!s@<f!s@3gQ3oQ3pQ3q!s@$!$S<4Q3r!u`<s!st6hQ3t!s=%Q!$S$gS7wQ3mQ7vQ2~Q7gfF!#p[47vO2S7x!#OD$!sA&g04BXS7yQ!se$O2Q7xO3eQ2gg04C^S7zQ2~O2S7{Q2jQ!s4$g04D=S7|Q7vO1O3eQ!#67%eQ7gQ7kQ7fQ7d!#62&!#6/$dQ7o!#5X&!#6D$n!#5M'<O6Q!#=$,Q7TQ6Z!vL$2S7}g04EAS7~!s:%6!x['!#r8&75O2!#;q%S80Q3}!#<$&6!#;i5rQ80!#;W1!s9$7}!#;X8!sL&pO2S8!$9N&!sy47O!sy47O!sy<!sn&x!u2%!#}V+7MO3S82O3S83Q3|!sB$=!s<$!u@'g04FMS84!u?&3!xT$}O5S85Q!tl/!s5$Q7P!#Iw+v!#Dr5!#F81!#Iw-!#Pj4tO1fp!#Pj/!#Px&O2O2!#Fr&7EQ!#F8&7JO4S86!#Dc6!$05<!#[r4!s>2!#pm4!#Dn'sO1S87!#Dn'88!#J:'1S89!s3,!s$9S8:!#\2%8:O!wJ$;g04G\S8<g04HHS8=!$0458!$;%%!sA&!#[q'1FQ!tN$2O3Q7MO4S8>!#M0%!v0$!{#&!#G#,!#L8/8?!vO$Q7\!$,U,8@!#[=/8;O2S8A!#[=17CO2Q8A!#[=28;!#[=@!tl$O4O2S8B!#[=-!s^$8BO3dg04I4S8C!$,Z-s!{&'IQ8!uz$~Q7U!#?i%!$,L4!#L8;!s+%GQ2V!#L>$4qQ3A!yb%!#Ke'!zZAuO1fq!zZ0p!zZ0^!#NN,lO2S8D!{h'!#MI,!s+&CQ4x!#Mn%`!#MW%!#\ED!#Oy$S8E!#O|&!|g05j!#Oy/!u=%fvO2S8F!#NH173Q5DQ7FO!#P7,4t!#O~+O4O4!w>,C!$0@$r!$0@$0!$0@38@O2S8Gf0Q41Q8G!$b;$4JFS8H!#JL$7X!#;:3Nft!#;T9O!s@<P!s@<Q!s@<R!s@<S!s@<T!s@3!#By,!s@;W!st<X!s@<Y!s@<Z!s@;1!uF<1!uF<1!uF=[!s@<\!tj<]!s@<^!st<_!s@<`!st<a!s@<b!u`<n!sZ<d!s@<e!s@<f!s@3!#Bv,t!#6B$!uF4r!u`<s!st6hQ3t!s=%!#Bvi8IfGO5!$bi'Q7XO2!s1$J!};$xg04KRS8JQ8!%d=$!%aR$O2g04L[S8K!#r3$7tQ3UQ3DO1S8LfFg01OiS8Mg04MmS8N!sK&s!vO4Nfu!vi:O!s@<P!s@<Q!s@<R!s@<S!s@<T!s@3!~3-!s@;W!st<X!s@<Y!s@<Z!s@;1!uF<1!uF<1!uF=[!s@<\!s@'S8O!tm4]!u/<^!sw<_!s@<`!st<a!s@<b!uc<n!sZ<d!s@<e!s@<f!s@3!~6-u!~6<!u`;s!st6!~6$!s=$!~6kPQ3mQ8OQ7|Q8LO1fH!#N048OO2S8Q!#N0/Q7yQ!sb$O2Q8Q!#N'$Q7z!sm$O!u,$:O7!%j'$!#ZT%tg04O<S8R!t6$O3!~z$PAS8S!#lO$1Jfw!#Zo$8T!vx4Nfv!w::O!s@<P!s@<Q!s@<R!s@<S!s@<T!s@3!~_-!s@;W!st<X!s@<Y!s@<Z!s@;1!uF<1!uF<1!uF=[!s@<\!s@'S8U!tm4]!u/<^!sw<_!s@<`!st<a!s@<b!uc<n!sZ<d!s@<e!s@<f!s@3!~_-v!~_<!u`;s!st6!~_$!s=$!~_kV!~_$UQ3UQ4wO1S8WfI!~b6UO2S8X!~b5V!~b&X!~b1U!tq$8MO;!%iE$Q7Rfu!#f9%8T!#f/%Q8RQ8WO1O3Q8Tg04QMS8Y!sy%Q8W!%vx$4RTS8ZQ1Jfx!~|&[Q3xQ!%;IU!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%03o!#[c6!s$~!s$~!s$~!s$~!s$~!s$XS8\O1S8]Q7Y!#Nf$SbS8^Q1>Q8RQ3UQ5Z!sN$2O1f2Q4RO6!#OH%1JQ8[!#7O$2g04TBS8_Q1Jfy!#7,%`Q!sz'Q!su/6_!su'S8af3!sx,J!sx$`!sx$Q8a!#P0%!#y~+zQ7lO2!#x%%z!t3$!#z2$8bQ7m!s8$!#z$%g04UPS8cQ2!sb$8b!se&LO2O3O1Q1jQ2p!s|$1O2S8dO1S8eQ1=Q!s1%fg04VRS8g!t:&|!t:/h!uF38F!uF,if|g04W^S8jQ2DQ11!#}c$8k!s4&!$1a1!#fK+O1S8lO2S8mQ1j!$7C$!s-'8eO5S8nf3f2g04XaS8o!uN'h!tl%!t2%pO3Q1U!sA&1JQ8hQ8iO2S8q!sL%8l!#ft$rQ1Ug02NHS8sQ1UQ8sQ8sO2S8tO2S8uO2f1Q8oQ8rQ8u!#oF%!st%2A!wD%8p!%gO$8v!v;&JQ7L!s9$O2S8wg02[AS8x!v~%!x&&0!sF$!$/n$S8y!tk$pf1O6!xM&8wQ8vQ7m!uD$Q2AO3O4O6!tV$sQ8tQ8M!s2's!s2$MO4S8zO4S8{O4!x_$Y<S8|f|!t$$qQ8nO4eO7g04Z>S8}!v'%f|!s>$g04[DS8~Q1[f{!xQ&}!zr%90!xT%91!xK&1fQ1;fwO2S92!wl$93f}Q8n!sZ%5vO2S9!$g:2Q5xQ5y!#CU&!#D34!$j~$!sE={!sEA|!#E3:5}!s@<~!s@;60!s@<1!tU&Q!$jS9Q63!sb2!$j<'!$j&-75O1Q!$iM<S95f0f>Q42!#vu$Q7zg01fjS9!~s,f~!w0&7Q3xQ3lO1S98!~h+~!x%&9!x%&:!#\f'9:Q3xf0O1O2Q97O2O2i2A1n!zD$Ag04\QS9;!sR'1!~6,93!~+$9<O2S9!$V<&!#4O&90!$7>0H!}w+9>O2Q9<!#4f%S9?g04]8S9@!{m'EQ11f0!#i7%!s4$Q11g04]]Q1Ef!%J@$1i2B1y!sJ$B!sP%S9AQ9=!tL-!sj,9>O1S9BO2S9C!s>0<O1S9DO2g04^;S9E!}B-!}K,!t\0!s19J!sS&2g!tx%^a!u'+_DQ1J!u'&4O2i2C1m!s]$C!v~%S9FQ91Q9CQ!tM_9FQ90Q90!$2k%90O2Q7YQ9Bg04_hS9GQ7z!s{,3xQ3x!ss:7z!sj&!y%'!v|'HQ3mQ9>!t0'>O2O<S9IOBQ9<Q9D!s>'D!#LH%1!s=%O3eOBQ1PQ1P!sH&!y=$!#6|%PQ1PO3eS9JO<f3O4Q9?Q!z%&VQ!z`+V!uX$9!tB%2S9KQ!yB=9A!sV$V!t;'VO2S9LQ9:!sj'BO2!w0d9Q99!uf'9!w0'Q9IOBO<f5O4Q9K!u=$!#fb&1Jp+01@!}7&MO2S9N!|^'MQ8]O2S9O!{t&!|S$UQ!sG/!$zy24Q1LO1S9Q!|]%R!|f'S!#gS'S9Tg04`MS9!sp$9P!sv1!{h-SO1S9!vC$W!&Jc%4a6S9X!s]$NQ2gp-0Q9!%3`$!s1%Q9NO3eO3!wKA9OQ9W!w/dMQ9M!w/'MO2Q8]Q9VQ!{4N9HQ8\Q9S!sk'S!zt%Y!zR+9JO<O6f9O4Q!vR$a\S9Z!#@F/!#:y$zO!#:v%[O2S9\O!ul%VQ3xQ9\O1!$df$!$bu<g04bAS9]!$QXSg01]5S9^!u4$!s+$4J!$Qf%5vO2O3S9_!%Sx&FQ1IO1S9`O2S9aO3S9bQ4HQ!sc81\!sc%c!s6&!|j$3S9d!$R]G!sy&d!sc&2AO2S9eO3!t=$_!$RsC!wc$;!si$!#:\,0!#:\%fQ!u8%!#E,&0!|F&h!ts$S9i!#:W+i!#BK$9fO2O!&L}$;f0p+01CO1!$SE$i2D4cstr!s4$Di2E3HB!$S{$Ei2F4dHa!s4%Fi2G4dHl!s4%G!tg,94Q98O2Q91!tE,!z2$2~O1S9jO2Q94O2O2e!yL&7ZQ92O1!|Y$beS9k!s5%6!sy03xQ8JQ95!#@L$!t'+9=!ss'!#[5-{Q7WQ91O1Q93O3!t`$5O4Q8o!#FF-f~!$R?514Q5rO1S9lO1S9!%l>'S9nO1S9oO2S9pQ9pO3S9q!ss28lO2S9rQ9rO3S9sQ8tO2S9t!#4L$!sQ12!w]$uQ9uO3S9v!tdA!%TG,9wO1S9xO2S9yQ9yO3S9z!t6&{O2S9|Q8sO2Q8oQ9qQ9t!}z'p!s:&sQ8!s:+rO2Q8zO4!v5%!s`$!s/$vQ9{!sJ'u!s^&z!s^-y!s^-M!#GH%clS9}f~Q3KQ8dQ2t!u@$1Q9pQ9rO4!s=4uQ9yO4Q3u!#M+$9~O3O3Q3Kg04doS:0g04f3S:1!#LI%!w<$:2Q!#L04!t&%:0Q!sR+!vw$:3!s`'xO2S:4!s]7uQ:0!%/@%:5O3S:6eQ:6g04g7S:7!u%3!#:,&9oO2!s3+8lO2!uT5!sD'2>!sQ-9x!sQ$!u`%S:8f}f}!#9Q%7YO2S:9!#69/y!#69%::!t8&nQ:5f2f0fMQ4RO<Q1_Q:8f}Q7Rf}Q7WQ:9O1Q::O3O3g04hBS:;Q1[f~f~!$K9'p+01A!#P}+O1S:<Q9[fMO6!&Wd%~Q7Rf~Q!s=$!wX$7R!tM%!si/B!si/!u'0{!u'%O3Q1?!yC$!$Lo$:=!{A$?f0!sv&A!sv0C!sv<|!sv'!$<7&p+01E!$2j<!s+$8EQ8D!$3J%DQ1<ftO2S:>!$36,M!$36$:?!sI+!y;$@!$3_25R!sO&A!$5X@!#6:%f~!$5[/}!$5['S:BO!&Eg-Q!s}&!&Ed-yO2S:D!$57870!sW&E!sS&rO2S:!&M4-Y!sG&!&M,+vO2S:!%Z::!v{$~O2S:IO!%$M%:J!s_&nO2S:K!sY-F!sG&L!$73G7!&O,/sO2S:M!ss-H!sD$O4S:!%\S&wO2S:O!sm34q!tD&PQ5j!sf-`!s=&Q!$7w2p+01DO2S:R!$7z1!sb+6!vC'SQ5D!v19}O2S:!&PC&!u;+uO2S:U!su33<!su&V!sM&mO2S:W!t#-!$<?$S:X!$91&S:Y!{d%8?!#FY%kf1!$BtP!$Bw'@!$Bt9!s>$!#F\$S:Z!#9+&O1S:[!s3,!s$9S:\!$Bb%:!#@v$:]Q8<Q29!$BX5!st$!$wn8!tD$!sA$?O4S:^!$BX%!ur'!|R%!#Hl17AO1S:!%Mq'S:`O2S:a!vD'Q7Rf1!#3:/D!#@m$:bQ3!|H$cO1g04iLS:dQ:BO1O3S:e!$CE,:fQ!$CE-:]O2S:g!$CE18?O2Q:g!$CE2:]!$CE@!uY$O4O2S:h!$CE-!s^$:hO3dQ!$C@01!$?$%:RQ2zO3S:iQ30Q7SQ3!%+c&:BO2O2Q:e!$CSV:XQ:W!}<%:UQ:VO4Q!#3`':S!#4yDDO1!w?$!#4|/~!#4|,jO2Q:!%WO-zO2S:!~u':NQ!~-5!}`2@O2S:l!|w&!sk&oO2S:mQ!~9%!#3nC!#81%S:nQ:>Q:?O4Q!#7g':AQ5jQ!#6]-!tH,E!$Ej$!vM/EQ5DQ:JO4Q!#6/':PQ:KQ!#5I&O4!#;=$!w|%8?Q3GO3!{4&!$D%8:fO2S:og04jLS:pQ1[f1Q:b!#]{23N!#91%!#^@63O!sC?P!sC?Q!sC?R!sC?S!sC?T!sC6!$,D+!sC?W!s}?X!sC?Y!sC?Z!sC>1!u^?1!u^?1!u^@[!sC8:T!tm6]!u2?^!t3?_!sC?`!s}?a!sC?b!ul?n!sC-S:q!sc4d!t$?e!sC?f!sC6!$,q+!sC'!$,t7!u~?s!s}9hQ3t!s@+!$,}i:rQ3nQ:qQ:iQ:Bf;Q!$,x3:q!#3_$gQ7zQ30O2S:sQ3vQ:i!#:P'!#K_$tQ:c!%RD%:i!wB'!$_2&!#@L$!&4[-:t!%RD$:R!&4V&Q3}!sv,O6Q3~!s5'!&4R%!&4G%<Q41Q:oO1O;Q!$Q$$1Q:bQ:rf;!$G1-:b!#TQ':b!#Si%:r!wV&!#^W$Q!$G#$2!#<p/E!#<p%uQ3y!yI%vQ3MQ:jO1S:wf=Q8MQ!$G:$2Q:u!y&4N!u'$!yG:O!sC?P!sC?Q!sC?R!sC?S!sC?T!sC6!#5P0!sC;W!s}?X!sC?Y!sC?Z!sC>1!u^?1!u^?1!u^@[!sC8:I!tm6]!u2?^!t3?_!sC?`!s}?a!sC?b!ul?n!sC-S:x!sc4d!t$?e!sC?f!sC6!#5P0D!#5P>!u~;s!s}9!#5P&!s@$!#5PjyQ3nQ:xQ7|Q:wO1f<!#5R5xO2S:z!$<L3!sb$O2Q:z!$<L/:x!u0$!$H0/2Q:vQ8R!t1$O3O2Q!$G~$3!#3s%F!#3s%{!w$4Np+01E!wE:O!sC?P!sC?Q!sC?R!sC?S!sC?T!sC6!#3N0!sC;W!s}?X!sC?Y!sC?Z!sC>1!u^?1!u^?1!u^@[!sC8:l!tm6]!u2?^!t3?_!sC?`!s}?a!sC?b!ul?n!sC-S:|!sc4d!t$?e!sC?f!sC6!#3N0E!#3N>!u~;s!s}9!#3N&!s@$!#3Nj}Q3nQ:|!uK,!#Q27E!#Q2$A!#Q2-p!#QC,!vy%~f=!#445|O2S;0!#444}!#44$;0!#440|O!$IZ43!#@q%:{!#@d%Q8RQ:~O1O3Q:{Q8Y!st%Q:~O3O4Q8Z!#4N%G!#4N$;1Q8]Q3y!$7+0!ug@F!ug%B!ug3A!ug-!wg%!$:~3;1!ts%2Q8_!tV&H!tV&2!tVTG!tV%C!tV3B!tV4S;3!$;_3;2!tY$Q;3O!$;_1p+01I!sL$\!t|'!#Dq'I!#fw$3yO2S;4Q7m!s;'Q3y!v~%!$;k&;4!sY+!'3_$O1Q8eQ8fQ!$;N&p+01K!sv/5!usNJ!us%F!us3E!us66!t8%8jQ:3Q!#mo4!$;X$;7f3f2Q!$;S';5!tq+2>O2S;8!$;V1;5Q;6O2S;9!sO+9xO2O3S;:Q!$;>+!s3$!$;>+;5Q1FQ17O1S;;!vx%;8Q;;O2S;<!v3,JQ2>!s<$O2S;=Q!$;D3;;!$;D';>!tY$8!$;D,;=Q;<!wc&K!sp&!$;G%{O4O4Q8|!sA%;5Q;9Q;7O4eO7Q8}!uK%!sB&7O4Q!$:t$9!ww,L!zm&?!wz&@!wqEK!wq%G!wq3F!#]6+;AO1O1S;B!t1%;7!t<+5vO2S;C!#6]25xQ5yp!#6C+!#7#45z!sHD{!sHD|p!#80<5}!sC?~!sC>60!sC?1!td,!$;q=!sh5!$;t7!sU$p!#3+$!$;~@;Df0f=!$;~%30Q7z!$$C-p+01M!wS&EQ!$;t+!s>%!y%%F!y%&G!#QT';G!$;w+;EO2!zr&A!$4j&JQ;@!~R,;B!}e%HO2S;I!$;m1;?!#hO+!$2/$O1S;JO2Q;H!#4o%S;!$5GA;I!ss-!sC,;JO1S;LO2S;!$2R/;HO1S;N!$5^d;@Q;M!skd?Q;!#wH$1Q;?O2Q3yQ;L!$2BQ3nQ;J!sk'JO2O<S;OOBQ;HQ;N!s>'N!$9n'!s=$!$:8-!$9v';K!$9v+!x_+!#;%$F!t$%2S;P!$9vF9LQ;G!s_'L!w3f!s%$!uA&F!vF+;O!$9k';P!$9k5N!{'&QO2S;R!z\'Q!$9k$;S!yw&T!$+E$!sG/!$9D-;UQ9!sD$;T!sJ1VO2S;V!{9%9X!sH$R!$9&%;R!$9&'!s=$!$9&E;SQ;V!vFdQQ;Q!vF'Q!$9&+!$8A7;UQ!$8</!#8>?N!#8>$J!#8>2I!#=1/S;WO2S;X!$8p-;XO!$8pCQ!$8kUQ!$8//!$7q&!ze$3S;Y!$7qM;Y!sc';O2S;Z!$7q[!$7\$9h!tT$S;[!#62+[!t&$!$7R5Q!$7R&!$7J$!$7C$!$7;$!$732;C!#7J$;@!s~,@!~{$0O1S;\O2Q;CO!$73,:dQ;AO!$73$k^S;]!s5%6!sy0!#bH$;!#XN&!t'';I!ss'!#Hf-9Q7WQ;@O1Q;BO3Q;CQ;D!$733!#95$9oO2S;^Q;^O3S;_!sG58lO2S;`Q;`O3S;a!$5R$;bO!$6b2!sT%!#C5$cQ;cO3S;d!t>6xO2S;eQ;eO3S;f!su&gO2S;h!$6I';_Q;b!|-'^!s:&a!$5i+;`!$6I/!s`$!s/$dQ;g!sJ'c!s^&f!s^-e!$6I2Q9}!tf%!$3Z1;^Q;`!$3q4;cQ;e!$3]'Q:5O3S;ieQ;iQ!$4q:N!$4q-N!$4q?N!$4q-N!$4q1;jp+01Lf;!#5-%!#>-$k!~qEM!~q%I!~q3H!~q2l!tD%;7!$5P&=!$5P'!tJ&Q7Rf;!yq$kO1Q;l!uz%;!$3/%Mf<!#ih/O!#J}+O1S;mQ;Wf=!$5Q&!w;%7Rf<Q!s@$!sq$7Rf=!si0P!si/!u`EO!u`%K!u`3J!#K^03Q1?Q!$5{/f>!tE0Q!tEQP!tE%L!tE3K!tE2!$6T-S!#}C<!#|@$nQ:k!#~,,p!#Du$S;n!#}j+:!$6W%;o!sL/GO2S;p!#~>2:!$2h$S;q!$$_DQ!uF%M!uF3L!uF,!'UF2fp!$5/&;r!$#,+p!y|%S;s!$#{8:@!sZ&t!sV,AO2S;u!t,3q!t,+v!t'/EO2S;w!s}3!$$Q1M!t~%!sd$x!sv&|O2S;y!tX-K!sG&z!$&+G:!$&+%;{!tZ,BO2S;|!sJ-!$7o%;}O4S;~!sO,FO2S<0!sy4U!sU%<1!$7$/:m!s=&2!$&|6RO2S<3O2S<4!tw:!%Hz%<5!$7':!xG&S<6!$7-1p+01DO2S<7!s{4>!s{&8!vl&{O2S<9!sG-!$/u$S<:!$+?&S<!t7$OQ!$3k$N!$71L!s5>!%Rp,4`O1S<<O1S<!&\@$<!&fj3!s$3S<!&fz&<!&fz$<@g01oiS<Ag020U!%RC5<!&f|0!&g?'2;!s<+3Q6rO1S<B!#MH&wO1S<CO1S<DQ26Q<BQ<D!t=%EO4S<F!$7U%!v>'2l!&o8$1GS<GQ1;Q<6Q51O3S<!'w\%!$MW6@Q5HO1S<IO1S<JO1S<!%s_+<!xK$M!sc4@Q!$8N,<NO2S<O!%ZX,000S<P!wr5!&0]1<@O2S<Q!$8#1:aO2Q<Q!$8#2<!&gLA!v'$O4O2S<R!$8#-!s^$<R!']o$24S<SQ!%zbL<:Q<9!#6G$<7Q<8O4Q!#4='<5!#5cDR!#5c$N!#5c2M!#5c-;v!|F1IO2S<T!t4&;~Q!~M5!}82!wF$!'e?'<!$@r&}O2S<WQ!~[%!#4DD!#9#$S<XQ;nQ;oO4S<YQ!#8Z';qQ5jQ!#7F-!tN,SO2S<ZO2S<!&]a0;tQ5DQ;xO4Q!#6f'<1Q;yQ!#6$&!$7S$P!#GL$OQ1kf2!%{t3B!{=%Q<H!$<x&aQ2yQ<B!{G$EO3O3!s?,3GO3!%ay/1Q<Pg024HS<\Q<HQ:`Q<LQ<NQ2A!|]$E!#Cc%<L!$,#$11Q<NO2O9O4g04leS<]p!#^{$!&wx&g04mES<^!#Eq$!sC13S<_g01LYS<`Q<_O1O2Q!sP/M!sP/aQ<`Q<aO1!'xv$p+01U!zQE;zQ;y!zQ%;wQ<1O4Q!yC,t!zQES!zQ%O!zQ3N!zQ0}!zQ1JO2S<!'jo&!y,/!yU+!y%2OO2S<cO!$>r/~O2S<d!yZ&!zND!}-&S<e!}185j!|F0!tH,TO2S<fO2S<g!vV1{Q5DQ<VO4!|_,;qQ!|/-!zK%Q!z,'!#6?$UQ51O3Q<MQ!#582!zx$Q1kf3!zq-3f0!x\,N!x\/h!sx'c!#79%iQ2!&i\$lf0O2S<j!#5B%!sM%!uF+PO!&|}$f0O3S<k!&#D%!sN+<3!sD+!y],Z!y]FoQ;|!#50%bQ<X!x\/NO2S<l!wW4!#=-&m!y{EX!y{%T!y{3S!y{/<5!y{1!yJ$n!x|9!sK+@!#5='oQ;sQ;tO4S<p!sF,LO2S<!&@S3<g!#7k+1!z=H;u!t5&rQ<TQ;{!tw/MO2S<s!sX4!}L%S<t!z[$q!z[7YO2S<uO2S<v!tE9<d!sk&w!#BQ/<!&V>%<x!tV/KO2S<!#E^&<eQ;n!|6$!{2,V!{2%f1!z~;UQ1kf8!z~/i2H3Br!+6&$HS<zf1!zU9Q!zU&S<{Q2:O3S<|!#6=%!#6#'!#Tj&!'/f%!&S$%1O2S<}O3S<~dS=0Q<~!&AW%<}Q!&AW$2lg025VS=!sZ'!~,$=2!|5$=3!t=$pB0127f!t++f0O6S=4!tz&!s`,ZO2!t_,S=5!tz%=6Q7qQ11Q=!&T{&!s[$f0!sR/7!t7/!vL$TQ49!s-&:!s-%!&?t%!vi$fm!&?w,2S=8O6S=9!t'+!sW%!t--:!tZ&;!#Tt&U!tW,1!ub%<!sI$!vf%f2f1O3S==!&0]%=>!s>&1!~x$=?!sd,2f!t/$@!t/&A!sX%Q=A!sX&3f2O3S=B!+Hb&263!t@%f1n20!y;'1!y<$00!#b[$!$}b&=C!t}&=>!y:$C!s+$AS=D!u}%V!wX+!t|$E!#5d+V!#5d,=F!xc&!y3'11Q6lQ!+@z8p+01c!#fc$=GQ1^p+01bp+01^f5!+43$_Q1`p+01d!#3}$bf4O3!#V$+c!+@{$b!#5v+hQ1dQ1ep+01]!{9,g!#4R$\p+0!#6E%p+01Yp+01Xp+01W!u<$!+@x$p+0!$1$$Qp+01Pp+01Op+01Np+01Mp+01Lp!#x^$!t+'b!#VL%p+01Ip+01Hp!$$Z$fQ1;f9O2S=!s8$Fp+01Ep+01Dp+01Cp+01BO!t'$d!#I;<!s+$5GO1O1S=!+I\/S=JO2S=Kp!vd%kf7!~M/!+Av:!+Ao$!+Ah$!+Aa$!+A[$!+8?%?!w]&`!w]&L!#u=2!$89$!'%l$1S=M!sF4O!sF0N!sF4P!sF0!%`x4Q!sF0P!sF4R!sF0Q!sF4S!sF0R!sF4T!sF0S!sF'!$8N0!sF+T!sF4W!sF0!%WO4X!sF0V!sF4Y!sF0W!sF4Z!sF0!%tJ31!uv1Y!sF4!uv,S=ZO1S=[!sI4!uy1\!uY4[!sF0]!sF2f!$2]$=^!u14]!s^0_!sF4^!sF0`!tF4_!sF0a!sF4`!sF0!$Zf4a!sF0!&;x4b!sF0d!sF3!#A#7_!#4$$[!#@n%S=eQ6dO2S=ff2!#`W,!t:4d!t:-!sC4e!sC?f!sC6!$9\0_!~_$!$9\9!s`2!$9\0!s}5!$9\&!s@$!$9\8S=gO3!s$R4!#7:+b!#T<EeQ<b!#Jp,p!#][%=h!#Bd,n!#A`$=iO4S=j!sO,VO2S=k!#BN3!$qd%=l!#FSD`!xR%\!xR+m!xR&nf3!#FV/o!#FV0WO2S=o!#Cv8;s!tN&!#FA,PO2S=qQ<rO4S=r!s>,TO2S=!#EM3!#E81\O2S=t!#N7&<qQ<mO4O4S=u!#N0DT!tZ&v!tB,QO2S=w!t~-!#JR$S=!#E_/UO2S=y!uR4w!sR&zQ5jQ<w!tV%{!u$3aO2S=|O2S=}!vB:p!sn&~!$rj;3!#e|'!te/SO2S>!#Y33<7!su%>1Q<yQ<tO4S>2!#GZ+^Q<Mp!#>W$kf@!#GA0I1VpB112Ii2J1K!s1$Ji2K2RB!s2$Ki2L2rcpB012L!$$5,!#G7'1E!#A#+!&P}$!#A$<b!#<I$>3!#A$%a!tc&!#Az&!#A--c!zX%a!#A-0b!#A-3g!#A-+\!wG,f!#@$$!#A%<p+01U!#A-+!#A%Ap+01JQ=|p!#@w0p+01FQ5!tw$!#@m2p+01A!#@r$cQ!#@9$b!#@9j>!vn&_!#qM%!#6E1!u4$^!#6b9O!sC?P!sC?Q!sC?R!sC?S!sC?T!sC6!#?y0!sC;W!s}?X!sC?Y!sC?Z!sC>1!u^?1!u^?1!u^@[!sC851O1S>!%SH3!#?T$!u5;^!t6?_!sC?`!s}?a!sC?b!sC>!#9n7^!~<%Z!#9n&>5!#9n$>6!#3a,!#?H@!tZ;e!sC?f!sC6!#?H0^!#?H>!vX;s!s}9!#?H&!s@$!$Q~hO4!#{y+a!#;@<!s+$<X!#;F&Q=wQ=xO4S>7Q!#:s'=z!#>^5=f!wG4S>8O2!#;2%Q!#?U1=~Q<nQ<oO4S>9Q>!#lDB[O2S>:!#=`'!#:I$O4S>;!#=`4=rQ!#>X'>1Q5j!#>5%!sz3`O2S><O!$|B0=l!#<F/5!#z=%>=O4Q!#B9'=iQ<bQ<e!#;o$S>>!#;t$]!#;t%\Q1kf?!#w:D!#w11@!s514!sS7!s;$!%Bx,>?!#R;,>@!#RJ-!s9%A!s95B!#wS%>BO2O3S>C!'Tc2!%/:-!sg$!sM$D!%/s5!t@$!'T[,FQ>?O1S>E!&ja%>E!sb%FO5S>G!&qZ;!ys8=Z!yS0!xX'>>O4S>Hp!#WU+!#UY,@Q<!'Rl->I!wU5O7S>J!#vx/>CO2S>K!#vx1<MO2Q>K!#vx2>C!#vx@!u\$O4O2S>L!#vx-!s^$>L!'Ro4?!#qf%><!&T?+>FO3O3S>M!'Ro%=ZQ!'Ro@>D!+Sy7=j!},,!#IK7=n!}k6N!#I,+=oQ!#GR0={Q!#Ep1!#E_$!|-$>0Q!#Dk$S>OO4O5p+01^!uU&<M!%,R']!%,R$@!%,R3>JO2S>P!'So%?Q!#Y@'!#Y%'!#Xj'!#XS'!#X<'!#W}'!#Wf'!#WO'!#W8'!#Vy'!#Vb'!#VK'!#V4'!#Uu'!#U['!#UD'!#U,'!#<H'!#T_'!#TH'!#T1'!#Sr'!#S['!#SD->8O1Q!#P2TS>QQ3jQ=ZQ>Mf!%`L$!$b$/=[!x1%RQ3vQ>M!#]/'>EO2S>SQ1J!vs$xQ3jO1S>TO2S>U!$}j%>!#?W'!$}j&><O2!}y%!$}j&>SO2Q3|!zk$=!ze$!$}j%!t1%!$}j'`Q>EQ1\Q3j!#i~%!sD$5O5S>V!'Q9$>PO1O;!#:1-!~2'!}k7!#6B9@!#6B9!s%$<=!#5O2W!#5b4X!#5b&X!#4W$YQ!'n--!#5_/W!#5A+!sA2<<!sA&4~O4S>Z!#5>P!w;+!#\u'!}J,O2S>[!#5]=\!#5]8!#5`$JO1S>]!#5e-^!#5e6!#5b0YO2S>_!#5b1>IO2Q>_!#5b3Y!#5bAZ!#5b'`!#5b/YO1Q>`!'7;J!#4t14p!#4L5>O!#Qg&!u[%!#Qg3!'4e,56Q=ZQ57O3S>aQ>[!{f'a!{f3=!#p?/O2Q>[Q59Q=Z!'w:&Q3}!w|86!'kw&!{@&!wm&!wF7!%F{n!s;+9lO1S>!+-F%S>cO1S>d!{]/e!{p3!s$3S>f!|$'f!|$%g!%G8;!st$!|$9!tD$2O3Q>FO4S>h!|$&!zv;@Q!zn1i!vN'Q7Rf?Q7WQ>UO1Q:dQ>[O1O3S>!+}8,S>k!{11gO2S>!+,g2>^O2Q>!+,g3>g!{1Bh!{1+!+,g/!s^$>m!%Fh4?Q!#=T$!%FZ->[!y\%j!%FZJ!#=V=!#36'`!#362n!#=U7!|/,!#?U%^!#<~2!%CR4>kO2S>oQ!%CM$?Q=LQ!#9v%[Q>MQ>[f0Q>RQ:sQ>V!%6s$>!%6s-!sW&!'tm$!#[F&=L!$T9'!#:$$8JQ>!$cO$!%6s1!%Yq0a!#[H%pQ>TO2O1S>qQ3MQ>nO1S>rfK!%6s+@Q>p!#<W+!#M~%N!vI&!#OB7O!sC?P!sC?Q!sC?R!sC?S!sC?T!sC6!#X$0!sC;W!s}?X!sC?Y!sC?Z!sC>1!u^?1!u^/S>!&[h31!ua@[!sC5!#W{:!u0;^!t-?_!sC?`!s}?a!sC?b!sC8>N!sQ6d!sn?e!sC?f!sC6!#W70`!|d&!uO3r!ul?s!s}9!#W7&!s@$!%&7i>tQ3jQ>sQ7|Q>r!%Ut$!#FO2>sO2S>!+|P%!%%Q,!sb$O2Q>u!%%Q/>!'$x$!%6_/@Q>qQ8R!t1$!%6_,AQ>3!vs4Np+01a!w8:O!sC?P!sC?Q!sC?R!sC?S!sC?T!sC6!#3,0!sC;W!s}?X!sC?Y!sC?Z!sC>1!u^?1!u^/S>!'1r31!ua@[!sC5!#3,:!u0;^!t-?_!sC?`!s}?a!sC?b!sC>!#d&7a!#d&$]!#d&'w!#d&%xQ!#d&J!tZ;e!sC?f!sC6!#3q0a!#3q>!vX;s!s}9!#3q&!s@$!#3qjyQ3jQ>v!yh-J!z3,!#Av-O1S>z!'}b6>vO2S>{!#484y!#48%{!#480!&[2$!%6c0!%r\&>3!#@T%Q8RQ>zO1O3Q>3Q8Y!st%Q>z!%6c&=GQ8]Q>T!%218!u;+b!u;3!vt%!%673=G!tG%!%67,!,RZ$S>|!t7Hc!t79S>}!%5p3>|!t:$Q>}O!%5p5e!sL$\!t]'!#Cn'e!#tH$!#WA$~!%13%e!sP&!%5p/>~!sY+!#bE$!%5p7g!sv-?0!uTBf!uT:?!}-$gQ!&J]'>EO2S?2!s4&!#L/'5uO1O1S?3O1S?4O2S?5!%5|8?6!%5|0?0!t}+!t%%7!%5|1?0Q?1O2S?8!sO+?4O2O3S?9!%5|,!s3$!%5|+?!%58$!s1$7!$wR$?:!v7,JQ>E!%5t&?;!%5t+;>!t>$7!%5a,?;Q?:!wT&g!s]&!%5a5g!s_$8Q?6!%5a'!u0$!sB&6!%5a'G!wh,h!z?%?<!wk&=!wb9g!#LV1?>!w2%?!sj%?6!su+5vO2S?@!#4u2!%5B'!#4[%!#5?4!%5B'!sH={!sHD|p!#6H<!%5B$!sC;~!sC>!%5B$!sC;1!td,!%5BA!sh1!%5B@_O2S?A!%5E@?Bf0fK!%5E>i!wV&C!%5E1i!xe&D!xe&E!#O~'?E!%5E+?CO!%5E5?=!~#,??!}Y%FO2S?G!%5E1?<!}S,<!%eA$1S?HO2Q?F!#4D%S?I!%,=@?G!ss-!sC,?HO1S?JO2S?K!s>0FO1S?!%18e?=Q?K!skd<Q?!%W^$1Q?<O2Q>TQ?J!%5ERjQ?H!sk'HO2O<S?MOBQ?FQ?L!s>'L!$QZ'!s=$!%5E7?I!%5E+!x_+V!vz$D!t$%2S?N!%5EI?E!s_'J!w3fDQ?!&Jr&?D!vF+?M!%5E'?N!%5E5j!{'&OO2S?P!z\'O!%5E$?Q!yw&RO2Q1UQ!sG/!%5E-?SQ9!sD$?R!sJ1VO2S?T!%5E'?PQ?P!%5E%?!&LD$!s1%Q?P!%5EE?QQ?T!vFdOQ?O!vF'O!%5EA?S!%5E8!#7z'j!#<^4S?UO2S?V!%4~-?V!~j$!%4~~!%4~,!zF$3S?W!%4~M?WQ!%4sf?HO2S?!'6`+?X!%4s:m!%4sL?@!#6x$?=!s~,=Q;\O2Q?@O!%4k0?>!w0$;]!s0%6!sl0!#`;$?!'Ig$!sv,?G!sn'!#Fi-GQ7WQ?=O1Q??O3Q?@Q?B!%4f7i!%4f$?YQ?YO3S?Z!sG58lO2S?[Q?[O3S?\!%3o$?]O!%4f6i!%4f$?^Q?^O3S?_!t>6xO2S?`Q?`O3S?!%5]%?bO2S?c!%4f'?ZQ?]!{O'Y!s:&\!%4-+?[!%4f/!s`$!s/$_Q?!%5F&?!%5F%?!%5F,?`!%4f9iQ!%3O1?YQ?[!%3f4?^Q?`!%4f1?deQ?d!%4f;j!%4f-j!%4f?j!%4f-j!%4f1?ep+01hfI!#4O%!#=O$f!~:9i!~:7g!s}%?6!%4G&K!%4G'!t'&Q7RfI!yR$fO1Q?gO!%4G/ifJ!#g</k!#6~%h!#g<&?iQ?UfK!%4J-iQ7RfJQ!s@$O!%4J%K!sl0l!sl&j!#NT,!uG5k!#J;5!%4-5L!t%0m!t%&k!t%@l!t%7O3!'t0+!#Br'nO2S?l!'t=94Q7KO1S?!$2=%S?n!$0U%?n!#5%$!|w$pO2S?qQ1<Q!'[X42f!'\R22f0!']w25!#Fy$2S?r!'\i?R!%{~1!,VE%?sQ98!v&$7Z!$?O$?tO3S?uO2S?v!'s]'?w!'s]1!uu$Q?pO2O2Q!sD%32Q?t!'sX82!s^0o!uy%2S?x!uV3Q?x!'s[:!t\+!'sVG2Q?xQ!uA%y!st@6Q!'sQ-!&=40n!vB&z!vB$S?{O1S?|O2!sP%!v%2!x{$}O2S?~O!v$$?t!'sW%!'sK$1!'sK$1O1Q?|Q?~Q2gQ!'s?$!#7h$!'d%$?~Q?|Q7kQ?{Q?}!#PK%!s2%?}!#Tb/n!tv$\!ti%@0O2Q?{!#Oz%n!s>&3O4S@1!#PC&!sh$!#5N%}O2S@2!'s63?t!'s60!ty%tO3S@3!s6&~!s6$O3Q!'s1$?uQ!'s1'!'s#-3!vg/2!&Zd%@!&YE$O1S@5!sm%2!wL&!'rx&?vO2Q?yf0O6pB!'rs,!tG$!yB$!'rn$1Q?z!#Mj2!#gV$m!#Mj$S@6!sF4O!sF07!sF4P!sF08!sF4Q!sF09!sF4R!sF0:!sF4S!sF0;!sF4T!sF0<!sF'!#gk0!sF+=!sF4W!sF0>!t-4X!sF0?!sF4Y!sF0!#Ta3!#gw$!sF+A!sF31!uv1B!sF4!#6_&m!#6_2!sP4!v$1C!u`4[!sF0D!sF&!#h5:!sO+E!sF4^!sF0F!t74_!sF0G!sF4`!sF0H!t-4a!sF0I!sF4b!sF0J!sF3!#hG7m!#hG$i!#hG&@K!#hG$@L!#hGK!t@&!sC4e!sC?f!sC6!#hG0mO!#hG=!s`2!#hG0!s}5!#hG&!s@$!$em9@MO3!s$QS@NQ3lQ@DQ2~Q?~!&;H6@DO2S@O!#h%3!s`$O2Q@OO3eQ!'ts,Q7|Q@DO!'tn,!#8-$7kQ?}Q?{!#7k&}!s5&@!#eR&!#7}$@1!'tn/?rQ7~!#=l$!'tQ3?lO2!#<b%S@P!$=C%!#<t%!'tT61Q@P!#<P1!s9$!#>i@@3O2S@Q!'tT81Q?q!sy4?q!sy<!sn&x!u5%!$G;+?oO3S@RO3S@SQ3|!sB$=!s<$!u@+!'tO$1Q@S!ws$rO5S@TQ!tg/!s5$!'tO-!#9b$!$114!s+6C!$k7&S@!+am%p+01XO2S@V!$kO1`O2S@!&X`,=!$f|%@XO4S@Y!sO,!}<$Z!t63=!$j#%@[Q!$2R7n!#dz1@\!$Q|+CQ<l!sd&]O!$g$/eO2S@^!uP9=!%@?%@_!sV,^O2S@`!s~-!$md%@aO4S@b!sO,bO2S@c!sy32!$St0jO!$hd&!s_,ZO2S@d!t0-!&^:%@eO4O4S@f!$kmC=o!sX&g!s|,_O2S@!$ol,=!s|'iO4S@!$ol,cO2S@!$ol3>!$ol%@l!%Oe/<!wZ'!$mY$@n!uW3oO2S@!s'$p!tz:!%5&%@q!$MH'!tY+aO2S@r!sX4h!sX&s!sP,YO2S@t!tf-!s|'uO4S@v!$W9%@wp+01lQ!$<1$k!%D;/!$?YN!s/;!s5'!#Kr$S@!->g'O1S@y!s,%z!s:,!s$5S@{!$?G%@{O2O3S@|Q8<Q!'{37!sw$!sJ$}!%OV21FQ!tJ$!sD$~Q?oO4SA0!$?M%!u{'!|L&!%+W14Q=IO1SA1O1SA2!tf+A3O2SA4!vU'Q?u!$?I,A5Q!$?I-@|O2SA6!$?I2iO2QA6!$?I2@|!$?I@!u,$O4O2SA7!$?I-!s^$A7!$?I42!#5{%@oQ@R!'{M$?r!#H,%!&^xR@uQ@t!}T%@rQ@sO4SA8Q!#34'@q!#478o!#471A9O2Q@a!#3~0fO2SA:!sp'jQ!}%5!|X2k!#315[O2SA;Q!}4&A<!~xD!#7:%SA=Q@WQ@XO4Q!#6g'@[Q5jQ!#5v$SA>!tN22!,C,$A?!v@1_!}l+!#5B'@lQ@dQ@eO4SA@O!$v4'!-'G&>i!$BB'l!$BB:A5O2SAA!'{q$AA!$Au,2Q?!'p_5p!#8M$O2O1SA!#GW3!#Kw$!sF+!&+^3!#Kw$!sF+D!sF4Q!sF0!#F|4R!sF0F!sF4S!sF0G!sF4T!sF0H!#Ca3V!sF0I!sF4W!sF0!#F|3!#Kw$!sF+K!sF4Y!sF0!%6h4Z!sF0!%6h31!uv1!%6h,@\!#K[:!sT$SAOO1SAP!uG4[!sw0!$]Z&!#K^:!sO+!%6b4^!sF0!%6b4_!sF0!%6b4`!sF0!%6b4a!sF0!%6b4b!sF0!%6b3!#K^7n!#K^$j!#K^&AX!#K^$AY!#K^K!t@&!sC4e!sC?f!sC6!#K^0nO1O!#K^;!s`2!#K^0!s}5!#K^&!s@$!#K^9AZO3!s$QSA[f<!$Mp-?sO2SA\!#l^&s!#l^%A!&uT$!$Ms13Q@5Q>4f>!$MN+3Q@!z45Np!#84$!xD%]!sF4O!sF0!%:=4P!sF0!%:=4Q!sF0`!sF4R!sF0a!sF4S!sF0!%:=4T!sF0c!wy4V!sF0d!sF4W!sF0e!t-4X!sF0f!sF4Y!sF0g!sF4Z!sF0h!sF31!uv1i!sF,A9!#3v:!sT+j!uD4[!sF0k!sF&!#3s:!sO+l!sF4^!sF0m!t74_!sF0n!sF4`!sF0o!t-4a!sF0!$T}4b!sF0!&kx3!#3s7o!#3s$k!#3s'r!#3s%s!#3sK!t@&!sC4e!sC?f!sC6!#3s0o!#3s>!s`2!#3s0!s}5!#3s&!s@$!#3s:tO3!s$QSAuQ3lQAkQ7|Q>4O1!&Q=6AkO2SAv!#XU3!sb$O2QAv!$AX/Ak!u3$!$Nj/3Q@5Q8R!t1$SAw!$Nm,!&Lu%2!'Dy$SA!&c24N!#CA$!y&&y!sF4O!sF0!#g24P!sF0!&_V4Q!sF0!&X24R!sF0}!sF4S!sF0~!sF4T!sF/B0!x_4V!sF0!y#5W!sF0!%7C4X!sF0!$RZ4Y!sF0!~r5Z!sF0!$9#2!#4Y$!sF,!#jj3!#JR&20!#fJG!sp,7!u`4[!sF0!#k<&!#4u9!sO,!#kE4^!sF0:!t74_!sF0;!sF4`!sF0<!t-4a!sF0=!sF4b!sF0!#kE3!#4u620!#4u$l!#4u&B?!#4u$B@!#4uJ!t@'!sC4e!sC?f!sC6!#4u/!sC$!#4u:!s`3!#4u/!s}6!#4u%!s@%!#4u9BAO3!s$QSBBQ3lQB8!#A1$!#4p3B8O2SBC!#4p3!s]$O2QBC!#4p/B8!tl$!$OJ04!#tu%Ax!#{m&AwO3QAxQ8Y!so%Q>4!&_&/22!#5&$BDQ8]Q98!$@j+AwO2SBEO1SBF!$O23BD!t/%!$O2+23!so&G!so&BF!$NT3BG!$2l$B!$A6&!#xp-24Q@0!$C',24!sw&H!#y&$BI!#x}$!s>$!#x}%!$NO+BI!s\+!$$?$!$NO626!sy&J!sy&KQBF!s>%!$Mt'?nO2SBLQ8k!$MT8BM!$MT0BK!t&+!sa%N!$MT1!t3$O2SBO!sO+!+wC%BP!$MT,!s3$!$MT+BK!'pj'BN!'Vs$BQ!u<,JQ?n!'pm&BR!$MT+8y!t>$N!$MT,BRQBQ!vY&6!s]&!$MT426!s_$OQBM!$MT'!v=-BM!$MT':!vm,7!vm&S!vm&TQAw!s>%BM!sI+5vO2SB!#O:3!$M$&!}p'!~T5!$M$&!sH>{!sHD|p!#3]<5}!sC?~!sC>60!sC?1!td,!$M$@!sh2!$M$7?l!$Ls@BV!'p:2!$Ls128!wI&W!wl&X!sA/!x/%Y!sA&Z!$=<'BZ!$Lv+BWO!$Lv5BT!{>&[!$Lf1BSQ9`!~D/SB\!$DL@B[!sa,!$It-`O1SB]O2SB^!s>/BFO1SB_!$HGdBTQB^!skdSQB!'eJ&BSO2SB`Q98QB]!$LWRlQ9`!sn&9`O2O<SBaOBQBFQB_!t-'_!$LW'!s=$!$LW7B\!$LW+!x@+!#7\$Y!t$%2SBb!$LWIBZ!s_&B]!w6fYQBY!uA'YO2SBc!vI&Ba!$LZ'Bb!$LZ429!zg&dO2SBe!z@'d!$LZ$Bf!y}&g!$Bt$!sG/!$LZ-BhQ9!sD$Bg!sJ1VO2SBi!$LZ'BeQBe!$LZ%Be!$LZ'!s=$!$LZEBfQBi!vIddQBd!vI'd!$LZ@SBjQBhQ9ZQBE!$L%'!}4%!$K|~Q9cQ9aO3SBk!$KtMBkQ!'j\]!$Kt'9`O2SBl!#4^+l!'j=92<!$KtLBU!#5^%mQBT!t%,TQ9jO2QBUO!$Kw,?tO2Q9k!$%1&!sj/!#^:$BV!#:3$SBn!st+B[!sl'!#C<-:Q7WQBT!#C4&BUQBV!$Ku628!$Ku$BoQBoO3SBp!sG58lO2SBqQBqO3SBr!$J~$BsO!$Ku528!$Ku$BtQBtO3SBu!t>6xO2SBvQBvO3SBw!su&!s;$y!$Ku'BpQBs!zj'o!s:&r!$K=+Bq!$Ku/!s`$!s/$uQBx!sJ't!s^&w!s^-v!$Ku828Q!$J^1BoQBq!$Ju4BtQBv!$Ku1BzeSB{QBz!$Kx:29!$Kx,29!$Kx>29!$Kx,29!$Kx1B|p+027f<!#3m&!yq$}!#AZ%9QBM!$KO&>!$KO'!sZ&Q7R!&XT$B}!y+&!$KO,28!&X,02:!#5s%~!$?U&C0QAwf>!$KO,28Q7Rf=Q!s@$O!$KO%!&WT/2;!sl%C1!#JY/!$K%3?!s[0<!s[&2!s[/!$-]->!#u}<!s+$A=QA:!#vm1nO2SC3!#vL,!$#p%C!#x$-22O2SC5!#vx3c!sR&6!#y'72<!#UW-SC7O2SC8O!&W-2p!%q6%C!&?a%C:!#yL/23O2SC;!#xJ9Z!sZ&<!sr,lO2SC=!t36]O2SC!&Rf%C?O4SC@!t4,0O2SCA!t-3!#x~18!#zN5hO2SCB!ta-!&9B%CCO!&;8F@^!sv2mO2SC!%\G,@!'fN%CEO4SCF!u$,!vr$G!sv4r!sU&H!$-S/A;!s=&!+x53p+02=!uN%!tn8!$2N%CJ!$-J4oO2SCK!sX4!&@@%CL!sP,gO2SC!'i[,!$#i%SCNO!&Vl&CO!|m%A4!}h%!&Vl?!%FD-@Q!-/g4SCP!$,K%CPO2O3SCQg02I_SCR!$,M&!-=],!sf$!&Ud+4`O1SCS!t=$8O1SCTQ26QCSQCT!sr%UO2SCV!$,R%!u-'=K!u-5!%MJ1CQO2SCW!$+t1A4O2QCW!$+t2CQ!$+t@!tO$O4O2SCX!$+t-!s^$CXO3dQ!&S{OCNQC!&b{$QCKQCLO4Q!}++CJ!~?9=!~?1!-#a$C?!}v14!yq+CFQ!zo5!zI29!|q6iO2Q!zw%!|]D!#56&C3QC4O4Q!#4c'C6Q5jQ!#3b-!tB,>!{e4C<!{T+!~s+CHQCBQ!~5'O!ze$!#A,%:!&SJ;xQ1;QA4Q2yQCSQ1;QC!$]1$=Kg02KWSCZQA3Q=J!yu$U!#<z%=JO2SC[O5O4fNf1Q51QC8Q5i!$Xv/!#aj7<O1!#4V%Q5!&Ix&SC\!#ag1SC]O!sp%o!$Y8%J!u}$!#9V%!#x'4N!x[&!#;7$!#x'4O!sF0!#x'4P!sF0!#x'4Q!sF0!#x'4R!sF0!&3B4S!sF0!&3B3!#k8$!sF+!#x''!#k80!sF+f!sF4W!sF0!#x'4X!sF0!#x'3!#k8$!sF+i!sF4Z!sF0j!sF31!uv1k!sF32l!+CY$meSClQ15Q15O2SCmQCY!}_,!&KM0O!#Xu5!sm$QCm!#k^%!~;$J!s3/!~H,n!st=U!st4!s]%!#l<%!tX?!#lG:!up&!sC4^!sC6!#lA0!sC;`!s}?a!sC?b!sC7f0!sP6d!sm?e!sC?f!sC6!#kH0=!#kH>!uk;s!s}9!#kH&!s@$!%<5FSCo!sE?!s$&4pB0126f!&Qt%Q6bQC]!#4?%pO2g04nFSCqQC]!$QE$o!$NP$!#49$=!#49%rg04oVSCs!t{$!vE2Ng0503SCt!#4O%<O1!#49%!s0$P!s0+Q!s0+R!s0+!#Ew'!~{%!s0$V!s0+W!s0+X!s0+Y!s0+Z!s0'1!sv+!{T+C7!#F{+!{O1!|n3<!|n/!#GQ1u!sa<!|[0!t25!sF+]!t|+^!s0+_!s0+`!s0+a!s0+b!s0'Cp!z{&!s=$e!s0+f!s0+q!s0+r!s0+s!s0+t!s0&OOSC!+vF:OQ!sA<P!sA=Q!sA=R!sA=S!sA=T!sA4!#8b+!sA=W!sw=X!sA=Y!sA=Z!sA<1!uN=1!uN=1!uN>[!sA=\!tp=]!sA=^!sw=_!sA=`!sw=a!sA=b!ui=n!s\=d!sA=e!sA=f!sA-!%Jz^!t#'!#7h+!t#%!#7f7!vO=s!sA4!#7b%!s>&!ts64e!&@l%1QC!t$$!s72!#67~!#67@!#4~$=!#5J'!+X^$CwQ1J!#6S,!#5g,x!s=,!#5q7!sq/!s\,y!#75Cg051=SCzQCwQCyO2!#75,!#7':y!#7'~!#7'u!xd21!tY%p!#t@$!vJ&3O4ef3f2f<O8OBi2M4HeqmpB212Mi2N2m!#fU$Ni2O2WM!s2$Oi2P2MU!s2$Pi2Q3dW!#fn$Qi2R3PCB!s3$Ri2S3dS!-8O$Si2T9diet_hull!s9$Ti2U3dHd!s3$Ui2V3dH!s@%Vi2W3dHa!s3$Wi2X2C!,kS$Xi2Y2MI!s2$Yi2Z2H!t9%ZOBi2[3sf!#h?$[!u4'\2m!+SC$\!u-%!u$%!ty%!tr%!tk%!t^%!tW%!tP%!tI%!tC%!t=%!t7'OBO!+f\$I!s+$J!s+$Kp+01Wf8fofkfFO!#jt$!,mW%!s2-!s8+012H!#UF%<{Q2mO3SC{g02L`SC|!&J]+Y!&s]E}!&pH&!&pE'!&p8'<!&z<EW!$31$S!#PE-p!&U=$!$3$&2!&pj&!&tQ1<wQ;pQ<5!&;s$!s:&x!&o{-!#T`2<pQ!&s1'<eQ5j!&r{%!#TD11XO2O2SC!&2c0<m!&qX04!ul$!&vM$!sH&XQ;|Q;o!#\G+~p+01UQ<Op!&l{$!&LP1Q!&ou9Q=3!w[$!wo$!&o[2D0!sK'5!x$%D1!&oC67!sh/!&o4%=8O6SD2!sI':!sf&3!#ic&!&nO'<!s@$Q<`Q==!05`'D4!s7$?O!t2+@!sg&5!&n/%D5!sH$B!sY'g02M?!&n$C!+nk&D6!tV&D4pB1!s>$1!s>$7Q=E!t#$FO1SD8g02M`Q1NQ1OO2SD9!-2k%1N!#{J+OO2!s<'PO2!&PK-SD:!sK'NO2SD;Q8sg02Nd!sw%f!-|6$000i2]2Ha!ti$]SD<Q!sP$!sa'!s{/!sF$=g01KGSD>Q!&H{&D?!sS&>5!tf+!s?%@!s4&=n!ti3Ag01L8SDBQ!&b,&DCQ<`!#qc%6dQ1VO3SDDO1SD!&pw%Q=mQ1JQ6<Q6dg01M2SDFQ!&]?%O2!t2$!&SP&SDGg01MOSDH!sH'SDIQ7>!#|t+>x!vW%>x!sg&!s`'Jg01N6SDKQ!%fO&DLQ1Q!tb&2SDM!sk$!s7$!~@2b!~@%^!#[H&DN!sg&!wk$EQDO!si$!t:,Pg01N]SDQQ!sQ+RQDD!uf&DF!t+0!&XX%_!t++S!sY$!vH$!sw'Tg01OCSDUQ!sD&SDV!sw,!t}2!&sY%`!sw+W!sw%DW!sw,XQ8Mg01PESDYQ!sG&SDZeSD[QDZp-0Q11Q3KQ4;g01YmSD\g01W]SD]!+i5$XFSD^!}b$|Q2}O1O2SD_g051ZSD`!#>Y$2C!0>x$Zc!#?9&DaQ!s[&}O2SDbO!-$,$ZYSDc!#Bb$4;O1O3!-=h,\WSDd!vS$!s+$!-=t%f1Q4<O4f!s7+O4SDe!-OTAg02OHSDf!->NU!/B@$vO2SDgg01RXSDh!+kf,!uT&i!#~c%SDjO6SDk!-Oy+!-Q48D!-PC'g01QQSDl!sM7f3O6SDmO8!-PeBi2^4__p!/@G$^!x1&!y7$!&~c,3SDng02OlSDo!#5I%!sI%1!sI/pf!&]Q212;!s+$^f0QDop+01af:fBO4SDq!tS$<QDoei2_2H4!s6$_i2`2H3!s2$`i2a2H!'#P$ai2b2H!#AH$bi2c2H!#?F$c!#=o$i2d7__sat3!sU%di2e!s7&!sr%ei2f!s7&!t7%f!#>V0!#>h2!#gt%Hn0112601!';h$f0!$&J%!sL%6i2g2E!vX%gf0O1Q<`Q<hO1Q!'4a$<jQ!'45$<zf1Q<|Q!#?I3!#;n'M!#;n?=4Q=6Q=9Q=;Q=CQ=DQ=EQ=FQD9QD:QD<QD=QD?QDAQDCQDGQDIQDJQDLQDPQDRQDTQDVQDXQ!}\4QD\Q!}R$Q!}5$QDaQD_O3QDbO3Q!|l9Q!|@D!z`-!sH<!{L,!zbG!zZ0DnQDpQ!zF'SDr!z4=Q!y|/!s0$_!s+$`!s+$!#Fe$b!s+$c!xw-!#G?$!sV%!y=JQC{!wq&D0QD1QD2QD3QD6Q!#=Y$D8!&>p+^!#E-A<5!&qa&Q<lQ<w!&WA/x!#E-D\!#7m$X!#E-2W!#E--!&X+$!&Z82>1Q<qQ<tO4Q=!'8g3C}!#y5$DsQ;sQ;{!#ry>=zQ<sQ<mO4SDtQ!&pd'<rQ5jQ<X!#EP6]O2SDuO2SD!'8>0=i!'SX>WO2SDwO!&ow'!';['<oQ;pQ;t!#Eh'Dxp+01Z!#Eh%YQ1kf<!%&RG!%&a4!s88@!/9O$!#{R&Dy!#{e2!s$3SDz!#{u%DzO2O3SD{Q<Ag052d!#{u%!'Rq-D!%&D%Q5BQ21Q!'RV$9QO1SD|Q!'RN$D|!sm%}O4SD~!#{p%!um'!'RN%53VSE0!':@%DwQ53O3O1SE!%L+'!&C4,!%&U,E2O2SE3!sK4!s%'<IO1SE4O1SE5!s[,6O2SE7!#TV0SE8!wF5!#}I1D{O2SE9!#}I1<OO2QE9!#}I2D{!#}I@!v$$O4O2SE:!#}I-!s^$E:!#}IS;t!&wL&!&ci&!|T,=i!}UE]!}U%Y!}U3X!}U0!zv$!&co+!|S/!{q+<v!}G%E;Q<T!|d&!}G<l!#3S&SE<!#3V/5j!~k'!|i2^O2SE=O2SE!$4Q0>1Q5DQDs!#3'-<r!~r/!%&F$[!#N:$ZQ1kf=!#}=6lQ1<Q!zK/4|O3O!+gk&<O!'Qq+D}O!'Qq+<O!'Qq6E8Q<\QE1Q<NQE2QE6!'Ql%D!%RA&E2O!'Ql&E6!'Ql$Q!'Qg$WQ1V!'Q31!s9$3SE?Q<`QE?O1!sF2X!sF&@!sF$@O!'QN,`!yYF{!'%C&Q!'%3%!&iI/!yY5>6!yI/!y8%!&ik$!&Vo'!xD/!y8+!x@2ZO2SEA!$'p&!&iZ,!yJ3!&kz-=i!y9$t!y9-?AO2SEB!sY0=zQ5DQE;!&mk$!s:&x!zW/!y+%\!xf3<u!#43%QE3Q!#342!y^$Q1kf>!#AK-!'PG-Y!wP&C!sx,EA!#5,'D!#Bd%!#34$!sH+>:!sH&f0O3SEEQ!'P8'!zM,u!sI-!xL,e!'11Ew!%?4&Q=yQ=lO4Q!%=h'=v!#3#8!#N\%p!#P<,!#Q{$i!w=$@!tB1@uQ>0Q>1O4SEFQ!'0>2CQEB!#4N+!'V@?@eQ=sQ=zO4Q@!0Fa&=pQ5jQ=x!~q7d!$1&3@U!#=4/E!$=@%EG!&rr-=~Q<l!&Ql%!xv'aQ!'N-&!xe:`Q1kfC!xe/i2h3Br!#Cf$hSEH!'N-'!w{+=t!xh+I!'IH$EJ!#HB/d!x,Fm!%F#&!v:8!x,5DOp!&=M,!w}%!v\%@t!vJ3=h!xA$!v9,EG!v9/!wl3!xL/=~!}>$!'b47c!w^4=v!w^0Dv!#AW&!&c$+lQ<s!&bY%O4O4SEK!w=%E3p!'+r$kfB!#KQ/9L!#V6%1VQ54O3SELdSEMQEL!#`V%54Q1!wZ-!'Pi'!#36$N!,N%$SEO!'QM1Vf0O6SEP!s`6E=!#Ww$!s^$Q!xA&R!#a'%EN!t=2f0!sR+S!'QH3_!'QH%_!'QH%_!'QH-`fxO!'QH-ETO6SEU!t'/!v3&!t-&V!tZ&Wg0544SEX!sQ3`!#[d$EYO1SEZ!'QS'!'R>'a!sF&[!#c3%!#SY&2lQEY!#b;$E\!s{,E[O1SE]!uL&1000g054OQEYO1f0O4SE^QE\!#K7$!uI%b!/o2%SE_!#_/'!s>'O3SE`O1SEa!#PP0>!#@8/j!#@8$f!#[V&Eb!#[5$Ec!#^r%EbO2Q!#`c'!#@v1l!sd%h!sd+d!sd&e!#a21EfQDB!sa0k!sa%g!sa+g!sa&hQ!#a3'Ed!#a3'QDFQ!t+&O2QEe!#a-,EiQDH!sC'SEj!#a%/@L!#a%$@L!#a%0EkQDKQ!%_+&ElQ!#`q-AY!#`J$AY!#`J0EmQDQQ!%;%&En!#`E/!%-K%!#`%-EoQDU!s?'SEp!sV,B@QB?!sN,qQ8MQDYQ!$y@&EreSEsQErp-0!#Tx&!$]X1!#TOE!#]dUDgQDhQ4G!#]D&EtO6SEu!#U@BEt!#UbM!/0>Q!-w3BHQDg!$_`&Dm!/z9,!#^q94O6O8O8SEv!#W9Ji2i4__p!#FR$i!wY,!#^~'!|z$w!#WT+ExQ!#^w'!sB$y!s6&!&nJ+3!sT+!zj+f3O2f4O2f6!|I1z!#XG:!s+$if0QDoQ!'?&$mQ1N!#?H$mf:fCfNp+01FO7SE{!#5O$!#Xqah!sD-h!s+4!#Xw&h!#5%&I!#5:%|Q!#98;O!#rh1!#8v%}!sF'Q!si&~!#8^6S!#rc3_QETO6SF!#6e'V!sf%F1Q!#7e+Z!#r]$!s4&[!#6n,!#7C,:O3SF!#sR&E]!#7h,g0550!#7;+F3QF2!#`?%E_QE`!'`Y&VQ!'`T<?s!'FE%!#7'$!'`G12!%,8%nf4O3SF4!&&$+of5O3SF5!'FE-24!'FE+i!#>n'23O2SF6p+01hp+01gp+01fp+0!sO%dp+01cp+01b!'FH+!&vv$p!'a'?Q?lp!'G''p+0!%@@$SQ!'`<$Rp!'G75O!%7^$!'FH%oQ!'FHiKQ?!$H_3!%Fl$!%:5$1SF!%x=4O!sF0!%x=4P!sF0!%3v4Q!sF0!%x=4R!sF0!%x=4S!sF0!%3v4T!sF0!%x=4V!sF0>!sF4W!sF0!%x=4X!sF0!%x=4Y!sF0!%x=3!%Fl$!sF+!%x=4!uv1!%Wd31!uv1!%Wd31!uv1E!uV4[!sF0!%Wd&!'_<:!sO+!%Wm4^!sF0!%Wm4_!sF0!%Wm4`!sF0!%Wm4a!sF0!%Wm4b!sF0!$Gj3!#PD'!#AN&FM!'^xE!sv&!sC4e!sC?f!sC6!%F\0kO1O!%F\;!s`2!$LC/!s}6!%F\&!s@$!%8e9FN!s71!s$F4!#F~'f3!$6;,1SFO!#P$+o!#P$D=v!%nO&Q@hQ@iO4SFP!%cv+@!'<16@Lf4!#P$-!%ch$Q!%rs1@qQC>Q@]O4SFQQ!%m@4!#OU1!/H,$!tW%tQ@uO4O4SFR!#PN4@b!%cT,sQ5jQ!%q2%F!,Fm&?lO2SFT!s\1[!'\';4!tH+O4Q!%uY'@XQ@VQ@UO4SFU!#U9+kQE7p!&M]$kfM!#Tx0j2N!#7^$j!s+$I!s+$J!s+$KpB!'[[1VO2QD;O!'[I8?z!#;u%m!v9$Q1V!'[70!%P#%m!'[70n!'[7223!#;p+h!w1+22!#Ai$!#;h<p+01a!#;m+!#;hAp!'x'$!x7'mO2SF!#;u2p+01RQ53p!'\-:!'[D$o!#;z%n!#;zjJQ?!$^C4!t@$!/k#8!#;w%!sC;P!sC?Q!sC?R!sC?S!sC?T!sC6!#;e0!sC;W!s}?X!sC?Y!sC?Z!sC>1!u^?1!u^?1!u^@[!sC853O1SF!'us4]!u5?^!t6?_!sC?`!s}?a!sC?b!sC>!#;@+b!#SW'!#;>B!t6;e!sC?f!sC6!#;>0j!#;>>!v4;s!s}9!#;>&!s@$!'Znk!$;D'1!++},O1!$#o+n!#;0;!s+%=p!&+g&Q@`Q@a!%ur/s!#;35Ee!wW/SFXO2!#9g%!%xd2@[QC9Q@m!#9<-!#9g6p!#\0$!#;4'!#9\$!#:a$Y!#;42!#<%-@XQ5j!#;a'!10?%QFVO2SF!+G`0@l!#;4553!tA&SF\!#>,$!sS&iQ=oQ=vO4SF]!#;0+j!#;0%iQ1kfL!$#<D!$#67!'CC99n!#~q,F^O!$#+2F_!s95!00G&F!00G$F!00G3!&&@-!sg$!sM$b!&&|5!t@$!'Zb+9o!&Q'%9o!sZ%cO5SFd!'LB/!w`/FZQ!w65!yP/!#5\$lO1O2SFeO2Q!w7'!v~'SF!}C%!sV'!$$/,!$#R+O2SFg!wH5O7SFh!$#A/FaO2SFi!$#A1E7O2QFi!$#A2F!0-]A!un$O4O2SFj!$#A-!s^$FjO!'Zl3L!#za%FV!&:W+FcO3O3SFk!'Zl%FeQ!'Zl@Fb!'Zl7!#EaE!}T1l!#Ee/FRO4SFm!x$-SQ!#DF7!wf%WQ!#Cp&!'Zg$k!uP&E7!&%K'j!&%K$M!&%K3FhO2SFn!'Zg%LQ?!$ur3!#?]$!y'$O1SF!%mX4O!sF0!%mX4P!sF0!,ZR4Q!sF0r!sF4R!sF0!&'/4S!sF0t!sF4T!sF0u!#8W3V!sF0v!sF4W!sF0!0292!#?x%!sF+!%jL4Y!sF0!%jL4Z!sF0!%jL,FeO1SF!%j=31!ug1!%j=31!ug1}!uG4[!sF0!%j=&!#?v:!sO'G0!sF4^!sF0!#?|9!sF+!#=64`!sF0!%jF4a!sF0!$zz4b!sF0!%VE,FX!#?h:!sT&!sC4e!sC?f!sC6!#?h0l!#5O$!uX4r!s`6!#?h0!s}5!#?h&!s@$!#T$9G6O3!s$QSG7Q3iQFeQFk!'CE6F{O2O2SG8Q3vQFk!$y=$1m!%HR$G9Q1J!~z$xQ3iO1SG:O2SG;!'Z-%Fk!z9'!&L;&FVO2!#:5$!&aT&G9O2Q3|QFVQ2=QFc!'bn'!t1%!'bn'mQ9oQ1\Q3i!$2?%!sD$5O5SG<!'bn$Fn!'bn0nQ!#:4&!#9m6!#>79!$>569!1YG'SG=!#=_3G>!#=_%G!-;W$G?Q!0Qg:!sd$!+ii51F!-5;$!'b_'G@!#=C]J!#=F+!#E&'!x1$A!#=P6GBp!#=P7!#=S$4O1SGC!#=X,GD!vi5!$=p1G?O2SGEO2SGF!#=X/FgO2QGE!#=X2G?!#=X&SGG!#=[8G!1H9'GH!#=[-!sa$GH!sa$I!'bh;!#;xC4p!#;x3p+01kQ!ud%!#Xj3!'bh0Fe!'bh$GJQGA!{`&GJ!{`4eO!'bh0GAQ59QFe!'bh/!x#6!'bh/nQ!wv'!wO7!&J5K!#FH'!{^84Q>cO1SGK!{L/L!{_3!s$3SGM!{o'M!{o%N!'bN;!st$!{o9!tD$2O3QFcO4SGO!{o&!ze;@Q!z],SGPO2SGQ!v7'Q!&rj&G;!'bQ$GAO1O3SGR!#ER,GS!z{1NO2SGT!#ER1GDO2QGT!zx4N!#ER@!u4$!zu%U!zu0NO1QGU!&J-4LQ!#E9$!'bQ-GA!yE%R!&J3>!{ID!#3$7!&ej1SGV!#3$'!{p3!#Dh$GD!#Dh2!&G54GSO2SGW!'bQ%LQ?kQ!#9Y%{QFkQGAf1QG8Q:sQG<!'bQ$GW!&GZ,!sW&f1!&;_/kO!'%o'k!%\H%G!-fa$!&;\1M!%TG%?zQG:!#>>$XQ3MQGVO1SGYfX!&;t+M!&me+!&mN'!&m7'!&lx'!&la'!&lJ'!&l3'!&kt'!&k]'!&kF'!&k/'!&jp'!&jY'!&jB5Sp!&d<3!&iv'!&i_'!#Bf'!&iH'!&i1'!&hr'!&h['!&hD'!&h,-FlO1Q!&dmUGZQ3iQ@BQ7|QGY!&Qm$!&do3BO2SG[O!%}N2!sb$O2QG[!%}N/@B!ud$!&3@/MQGXQ8R!t1$!&3=,N!&M[+!&MD'!&M,'!&Ln'!&LW'!&L@'!&L%'!&Kj'!&KS'!&K<'!&J}'!&Jf'!&JO'A!+Yz3!&`G'!ym%!+#9&!&J0'!&Iq'!wp+!&IZ'!&IC'!&I+'!&Hm'!&HV'!&H?:!$43%!#_$+!&E?UG]Q3i!uI$M!~b3!&bg1O1SG^f3!xO5ANO2SG_!xO5]!xO&_!&8i0NO!&&w4N!}S's!}S&!x]$^O1O3Q?sQ8Y!st%QG^!&&|&@4Q8]QG:!'O\<!u;$!&Wk1!~w%!'SC5@4!tG%2Q8_QAx!t&G20!t&9SG`!&'`3Ax!t,$QG`O!&'`5!&'[$\!tP'1JQBD!s3$SGa!&$$%2!sF&!&'[/Ga!sg+!#Zo$!&'[1BH!sl&b!u@B3!u@;c!$,\$8jQ:2Q?2!&'y8Gd!&'y0Gb!te&4!#J&%e!&'y1GbQGcO2SGf!sO+!+8[%Gg!&'y,!s3$!&'y+Gb!'RO'Ge!'RO$Gh!sg+1JQ9o!'RO&Gi!'RO/GbQGe!&'y,GiQGh!&/T'!s]%!&'y54!s_$fQGd!&'y'!u0$!sB&d!&'y'TQ!%fo'5!%G+$Gj!w@&k!w794!#<N2l!#@5$!ta$5QGd!su+5vO2SGn!~`3!'RO'!&R'%!#Q:4!'RO'!sH={!sHD|p+!&Sp;!'RO$!sC;~!sC>!'RO$!sC;1!td,!'ROA!sh1!'RO@l!sP$!&+W=Gof0fX!'RL=26!wS&p!&6d$1JQBJ!xU&q!#?l'Gq!&+G+GpO!&+G5Gk!}D,Gm!|v%rO2SGs!&+W1GjQ1FQ6KO1SGtO2QGr!#3C%SGu!%|Q@Gs!si-!sC,GtO1SG!u:$w!s>0rO1SGx!&$OdGkQGw!skdjQG!+8i&GjO2QG:QGv!&+\RiQG!%u~&GtO2O<SGyOBQGrQG!%vR&G!/sv&1!s=%!&+\7Gu!&+\+!xU+V!xk't!}t%z!&+\IGq!s_'v!&+\e!sp$!%xY%J!vF+Gy!&+Y'Gz!&+Y/BSO2SG{!yw&BS!&+L$G|!yj&}O2Q1UQ!sG/!&+L-G~Q9!sD$G}!sJ1VO2SH0!&+L'G{QG{!&+L%G!'jq$!s1%QG{!&+LEG|QH0!&3:hB`!'Qx?G~!'Qx<Rp+027!#;\4SH1O2SH2O!'Qx,H2!~K$!'Qx~!'Qx,!z1$3SH3!&,&MH3!'QxgGtO2SH4!#4Q'H4!'Qx92:!&,&LGn!#6L$G!#O/+Gk!'Qx$GnO!'Qx0G!#cg$;]!s0%6!sl0!#Ob%!&Yf&!sv'Gs!sn'!#EF-TQ7WQGkO1QGmO3QGnQGo!&,%76!#@Q$H5QH5O3SH6!sG58lO2SH7QH7O3SH8!&+2$H9O!&,%66!&,%$H:QH:O3SH;!t>6xO2SH<QH<O3SH=!su&!s\$?!&,%'H6QH!-~u&H5!s:&8!&+I+H7!&,%/!s`$!s/$;QH!/&U&H:!s^&=!s^-<!&,%96Q!&'g1H5QH7!&'~4H:QH<!&,%1H@eQH@!&+~;7!&+~-7!&+~?7!&+~-7!&+~1HAp+025f!#7C$S!#=0$HB!~:96!~:7C!s}%Gd!&,O&X!&,O'!t'&Q7RfVQ7WQHBO1QHCO!&,O/6fW!#L6%BY!#Vc&HDQH1fX!&,B-6Q7RfWQ!s@$O!&,B%X!s_'d!#Lo,!u,58!#Hw5!&,[5Y!st'~!st@9!st7!&,t-!$,4<!#\,%_!&'U&QC=QC?!%vz/L!#zd5!%uR1:!%uR$6!${T-!#R2+SHEO2SHFO2!%wi%!%z%2!&-C&p+01j!%yg%Q!&/@+!s+%!%zM3!0|f$!u'$A:QA=O!$p1=!%|4&p+01kO2QC:O4SHGQ!&%y'C4Q5jQ!&%J$!t73;O!$k^2CH!#_U72:!wO/SHHO2SHI!#_X&!&,0'CEQ@^Q@g!#}P%4SH!{n$8QGQ!zw%!&&^M!#fs2!s%:>!1Qf3!s$,SHK!s95L!#fh%H!&T1$HMQ!&'E7H!#fJ&21Q!&'=$>bO1SHN!&'=%H!0xV$HOO2SH!0T-&!ue'!&'=$!ue1!#n$1HMO2SH!,X?2GQO2QH!,X?3HM!#f'@H!0vF'H!,X?/!s^$HR!%+rS@g!&2a'CDQCE!{?/!y82!|D8;!|D%7!|D9!z3$!&2R%!&&%'!zq/!{~;7!{~,CM!{9&!{~5C@!~A05j!}R'!st2<!{c56!{c9;!#Rj1HS!{`+!~%'C!}a0!&'N$9!#?Q$8Q!&'N?GQ!&'N+HOO!&'N$QCZQGP!&'I%HOQ!&'>%@f1QHIQHF!&'>+HF!u#$!&&R%C!+{\82;!#R$8!%ev$!sC;P!sC?Q!sC?R!sC?S!sC?T!sC6!$-T/!sC<W!s}?X!sC?Y!sC?Z!sC8HS!sQ51!uO?1!uO@[!sC5!$-99!tv<^!t-?_!sC?`!s}?a!sC?b!sC7!&$E<!sm;e!sC?f!sC6!&$E0;O1O!$,~:!uk<s!s}9!&$E&!s@$!$Fhj!~M$!&$B/HE!$^W$HTO2QCqQHE!&$=/C1Q!&$'9!%pm+:O!%pm&!s0$P!s0+Q!s0+!#=O'!}%%!s0$T!s0+V!s0+W!s0+X!s0+Y!s0+Z!s0'HH!{I&:O1!{6&!sG$[!s:+V!zb&!s=$^!s0+_!s0+`!s0+a!s0+b!t-+T!y>&!s=$e!s0+f!s0+q!s0+r!s0+s!s0+t!s0&OOSHU!yd:OQ!sA<P!sA=Q!sA=R!sA=S!sA=T!sA4!#5:+!sA=W!sw=X!sA=Y!sA=Z!sA<1!uN=1!uN=1!uN>[!sA=\!tp=]!sA=^!sw=_!sA=`!sw=a!sA=b!ui=n!s\=d!sA=e!sA=f!sA-!%~`q!t#$!#6%7!vO=s!sA4!%~`&!s>%!%~`A1QHU!s72!#4q~!#4qA!%}m+!$f4$SHVQHH!#LQ+!%~D;!,C@,SH!&XL$!#5a+!s@'!s:,!%}z8zQHVQHWO2!#6<,1J!s3/!t2,X!si8HW!sJ'!#6u+!%~e2!#7'~!#7'N!xd2!%~`$:p!&z\$V!%~[1pB212!%~A$!%|?vj!s+$!%|E3cf9f{fwfRfDO:!s[$!%+SA!sa$h!%da9!sJ%6i2k2E!#fk$k!%da&ECO1Q!%H{'!%H^$EHf1QEJ!%,5%EPQERQEUQEWQ!%;1,QE_Q!%:c1EcQEfQEhQEiQEjQEkQElQEmQEnQEoQEpQEqQEsQErQ!1=QW!%lvWJ!%68/O6!%5hC!t3\!%mc'!t3E!1>z-!u4F!1?\'8!%5rDQ11QExQDr!%4o+2O2Q1Ef2!,O4&!$wv'N!$oW9!+;S+!%4[+!%l$$!0|S$1p+01l!sf$!%4eY!sm,c!sm$!%1S&NQ!%1S<@4!$t\%op+01k!%1S21!$t[$o!$t[/20!$t[35!$t[+!$@F%p!&Yk$p+01ip!%1O?!$t[+!,HD$p!$te?Q@!tx$!$th$p!$tX'!%1J%!$t[$p!$tX0!%1J$1!#ZD%0!$tNj!$[o,!$[X'!$[A'!$[&'!$Zk'!$ZT'!$Z='!$Y~'!$Yg'!$YP'!$Y9'!$Xz'!$Xc'!$X['!$XD'!$X,'!$Wn'!%,:'!$WW'!$W@'!$W%'!$Vj'!$VS'G!'A\3!$je&!%'U0!$T#TO4QFO!%%++4!#8_$!%\S+21!#]:8!'fS=!$9#%sf5!%$]/!'fK$A:Q!'eJ0A>Q!'dO7!#\h6f5!#\e'!$mx$!'d[0E!'dP'fO!%#&0l2N!yD%l!%#0DD!#}X$N!,[S>!%<#1!~2$O4QF4Q!%;[>!%;N~!%;N1!#G9%NO2SH!sU$!}03p!%;Y~!%;Y+!%;B'!%;''!%:l'!%:U'!%:>'!%:#'!%9h'!%9Q'!%9:'!%8{'!%8d'!%8M'!%86'!%7w'!%7`'F!+0,,HYO1SHZ!s@'!$B~&!%6{'!%6d'!%6M'!%66'!%5w:FMQ!-6h-1Q!%3A_Q!-3i-!#@D$!s>,V!$w?/!+#X7@Y!'n_/!}Q6Y!t}/SH[O2!'o&%Q@^Q@fO4SH\!}X,@nQ!'z$1!'yo$!}X2HY!}Q&SH]O!'r\$v!}T,l!}T&kQ1kfN!$uNp?!31U,SH!$uN4H!$uN4H!$uN&H!$uN$H!$uN?H!$uN&H!$uN6H!$uN0?4!$uN%!+jv%HcO5SH!$uN0!v}D!vq%AOO2Q!vl3SH!$g4$!~B'!$^j0A!uT$!&uG+2SHg!w>5O7SH!$uD0HaO2SH!$uD33O2QH!$uD3H!$uDAH!$uD'H!$uD/!s^$H!$uD5N!'yx+!$uD'H!$uD$H!$uD&AOQ!$uD@H!$uD8!#:HE!{u1l!#:L3SHm!#:OD!wn%!#:2+!$uD$!'wi&E3!'wi2O!$WZ3HhO2SH!$uD&!$Q$~!$Q$F!$Pi=!#6<'!$Pi[H[!$PQXHoQ3kQAOQHk!$UV6A!$95$HpQ3vQH!$m=&o!}A$SHqQ!$O\$69O2SHr!$dS%H!$m53@oO2!}t%!$m5&Hq!$m5$@oQ2=!zX$!$m5%!t%%!$m5'oQ?4Q1\!1{5+!sD$5O5SHs!$m5$H!$m5020Q!~,'!}^7QG?Q!$kL1!#3AI!uI+!#>P$!+7O2Ht!#3`7u!#3`8@Q!#3X0v!#3X6Q!$k-1H!$k-+GGQ!$j7=!|kD4p!|k4!|i%!tW%!#Cw3!$j70AO!$j7$HwQHt!xb'w!xb3AOO!$j70HtQ59QAO!$j7/!vj6!$j7-20Q!va'!vB7!$j7N!s;$!+4hAHx!#:c&!/4V$Hy!$ia%@}Q@~QHcO4SH!1e@&!tg'!#Cr$k!$hg%NQ7WQHr!$hg$HtO1O3SH{!#8u-|!#8u0yO2SH}!#8u1HvO2QH}!#8u3y!#8uA!1dZ'H~!#8u/yO1QH~!$hg4NQH!$hg3Ht!wu%{!$hg>!yyD!|C8!+3[2I0!|C+!zH3!#83$Hv!+0vDH|O2SI1!$hg%NQ?sQ!#5'%PQHkQHtf2QHpQ:sQHs!$hg$I1!$hg,!sW&f2!$hg$!'}=4H!$?{&!$h_/O!$7K%@4Q!23q%I2Q3MQI0O1SI3fZ!$h_+O!'}U+!'}>'!'}#'!'|h'!'|Q'!'|:'!'{{'!'{d'!'{M'!'{6'!'zw'!'z`'!'zI'A!'%,3!#V1$!'tH0!'z&'!'yk'!#:&+!'yT&!'y='!'x~'!'xg'!'xP'!'x9-HlO1Q!'tyUI4!w}$jQ7|QI3O1!$c67jO2SI5!$c63!sb$O2QI5!$c60!%C8$!$h_/OQI2Q8R!t1$!$h_,PQ!'ti'!'tR'!'t;'!'s|'!'se'!'sN'!'s7'!'rx'!'ra'!'rJ'!'r3'!'qt'!'q]'!'qF5Sp!'^<3!'pz'!'pc'!wm+!'pL'!'p5'!'ov'!'o_'!'oH'!'o1:B@!#N/1!'l1UI6Q3k!tx$M!~W2!$eC4SI7f4!xL5B7O2SI8!xL56!xL&8!'lU07O!$h\4P!'lU+!}P%!xZ$7O1!'lZ'!tw%I7!$h\&!'lM$69!$e><T!#aW%!u;1!wh%!'lm6!tG$2Q8_Q!'l`$!t&D2!t&9SI9!'m>669O2QI9O!'m>71JQ1\!tP'!$gn$69O2SI:!'m9-69!$h\0I:!sg+!#M}$!$h\2J!sl&;!u@B5!u@;<p!$N/$jQ?5QBL!$h\8I=!$h\0I;!$Mq'?4O2SI>!$h\1I;QI<O2SI?QBNO3SI@!$hR,!s3$!$hR+I;!$hR'I!/J[$SIA!t-+1JQ?4!$hR&IB!$hR/I;QI>!$hR,IBQIA!'mM+4!$hR96!s_$?QI=!$hR'!t~$!sB&=!$hR'!$Ld&!w%%C!vx9!$Ld1SIDO1O1SIEp+027QI=!'Xk$f0fZ!$d75!'iP$BY!t2&FO!$T_&IF!'iCBIC!xb,IE!x<%GO2SIH!'iS4!#Fb$!2%e$SIIO2QIG!zf&SIJ!$\+@IH!sn-!sC,IIO1SIKO2SIL!s>0GO1SIM!$_rdICQIL!$]Lk69QIK!$cwRkQI!0}y$1QIIO2O<SINOBQIGQI!0Qn&I!2`v%11!s=%!$cw7IJ!$cw+!xR+!'iU&!t$$2SIO!$cwIIF!s_'K!'iUjBc!v>&IN!$co'IOQ!'ez'!#3_=!$RN5SI!ym$QO!$`_,IQO!$`_~!$`_1!vq$3SIR!$`_MIR!$`_gIIO2SIS!}~,S!$`_:!'fcJBmQIC!sv,C!$`W$!'fX0:dQI!/qB$;]!s0%!$`W&Bn!sd+IH!'fH6VQ7WQICO1QIE!'fH,!'bN'!'aI&!#4W$d!#4W%T!x|9!$YB5SIU!y>$QI=!$[I&Z!'ar6X!tV$TO1QI!'OB$!'ar,!$Yr,!#IM&VQIPfZ!'ae3YQ!s@$O!$[I%Z!s_&C1!#?\,!u,+HXO!$[5;[!s`'2!s`7!ug+;O!$[57fA!,#d'Cu!#YU'!#C[$C\!#C[+SIWO2SIX!$M4+IXQ!$M4-!#KW&!'P<'!'O}'!'Of'!'OO'!'O8'!'Ny'!'Nb'!'NK'!'N4'!'Mu'!'M^'!'MG'!'M09QClQ1!4/9$Q15O2SIY!'M0WIY!vZ&=O1Q!'LqLI!+QZ'!'LqEHZQ!'H+ZI!&vA%IZ!$Fh$IW!$Fh0r!$FhD<O!'Gh~!'GhFIY!'GhD!wN+<!'7L<!w;4!'7L5N!'7G_IZ!'GLkI[!#N[/!wa,OQ!sA<P!sA=Q!sA=R!sA=S!sA=T!sA4!$Gj,!sA<W!sw=X!sA=Y!sA=Z!sA<1!uN=1!uN=1!uN>[!sA=\!tp=]!sA=^!sw=_!sA=`!sw=a!sA=b!ui=n!s\=d!sA=e!sA=f!sA-!$Gjq!t#$!$Gj8!vO<s!sA4!$Gj&!s>%!'GLCI[!'GL~!'GLZN!$Gj$I\Q!'G0G!$$-+2SI]!'W:EzQI\QI]O!'F~EI]!#6X~!#6Xp!'Fy?N!$G?/pB!$G=~2!28}$!$GC9df0f|fxfSfEf:O;i2m2E!&\1$!'HQ$!$GQGQE|!&b~4!&_o'7p!&_o8!$G9%}QE~QF0QF1Q!&K/4!$G9W!&VQ^!&U>D!&V&,!&SgL!s+$!&S_,EwQEy!&S#+!&R`BQ!&R<~!&R<4!$Li@!yk%f0O1i2n1si2o1en200112n01021112o1112A!sV$n!$O^%!'KTA!'3h@!{%%f0O1!t8F!|Y%N!s+$!|Yh!s|-\!s|r[!s-=!s@7012Ri2p3PCA!s3$p!'H'$!'H%'1012!#5f%!sF$@i2q3PC!/72$q!sS=i2r2R!'8q$ri2s2R!~b%si2t2R!wP%ti2u2R!'9e$u!s+$!u|&!~V%fb!$?u$fW!#;V$faO2!4IV8!4Dv+fFfE!sT&\O2fDfCfBf!0gj%f[O2f@f?f>f=f<OOf^!s>%g055RO2f]Q1kf_!#3W-e!#52,Yi2v2P!um%v!s+$!#5P$Ki2w2!vg&wi2x2B!&YS$xi2y2B!{e%yi2z2B!':m$zi2{2WF!s2${i2|3SP!sc%|i2}3SP!w+%}i2~3x3!sY%~i303x3!s@$30i313x29!s3$1i323x28!s3$2i333x27!s3$3i343x25!s3$4i353x24!s3$5i363x2!tt$36i373x2!tu$37i383x2!t6%8i393x1!t6%9i3:3x1!t6%:i3;3x1!t6%;i3<3x1!|]$3<i3=3x1!tC%=i3>3x1!tC%>i3?3x1!tC%?i3@3x1!tC%@i3A3x1!u`$3Ai3B3x1!tP%Bi3C2x!tO%Ci3D2x!tN%Di3E2x!tM%Ei3F2x!tL%Fi3G2x!tK%Gi3H2x!tJ%Hi3I2x!tI%Ii3J2!3\:$3Ji3K3rep!s3$Ki3L2af!s2$Li3M1k!s1$MpB012Li3N2o!sO%Ni3O2fc!s2$Oi3P1!x9$3P!sO$Ci3Q1!y4$3Qi3R3SP!sD%Ri3S1Q!s1$So").
Qed.

(* ===================================== PART B: the call chains ===================================== *)
(*                              the MACHINE CALL CHAINS of UBSan arm 1 (r2         ,             ubsan         ; built against
                           read only): the walk pieces of src/U_A01_walk.v composed with the callees' machine contracts, so
   the top (the D-side) applies one lemma per stretch, as the 11-15 plain arm 1 applies oc1_s1 / oc1_s1b
   (w2 D17b/DP/Sp/P_compressO_head.v:339, :480) and the 11-15 UBSan arm 1 its a1_head_seg / a1_mid_seg
   (pkg D17b/DU/Sp/A1_head.v:71, A1_mid.v:60).
   u1_head: target_run+0xdf4 (back from stage_bytes, a0 = n) .. target_run+0x22d8 (dlen in s1): compressBound, the first
   dsl_flag, and on a clear flag the two dsl_u8 of the inlined dsl_bounded(SC_OUT).
   Section hypotheses: the R3 sites dsl_flag_spec_r2 (sites/du/dsl_flag_spec_r2.v) and compressBound_seg_r2
   (sites/du/compressBound_seg_r2.v); dsl_u8_spec is BUILT (D17b/DU/Sp/U_u8,    ). Local pure lemmas (   ):
   land1_cases (11-15 w2 D17b/DP/Sp/P_uncompressO_head.v:195), flag_pre_next (11-15 pkg D17b/DU/Sp/H_flag.v:48, its
   statement; the 11-15 proof is replay text, so this proof is new). Every proof is closed by Qed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Cells Step MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_flag_spec_r2 compressBound_seg_r2 compressBound_seg_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_aflag.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(**      11-15 w2 D17b/DP/Sp/P_uncompressO_head.v:195, text unchanged *)
Lemma land1_cases : forall x, Z.land x 1 = 0 \/ Z.land x 1 = 1.
Proof.
  intros x. rewrite Z.land_ones with (n := 1) by lia. change (2 ^ 1) with 2.
  pose proof (Z.mod_pos_bound x 2 ltac:(lia)). lia.
Qed.

Lemma flag_val_cases : forall v P, flag_val v P = 0 \/ flag_val v P = 1.
Proof. intros v P. unfold flag_val. apply land1_cases. Qed.

(* flag_pre_next / flag_ok_next: from the BUILT DU twin                        (     switched to it once built) *)

(** the inlined dsl_bounded's two dsl_u8 reads ARE the u16 of D17b/DU/Sp/H_u16 (value and cursor), so the clear branch of
    u1_head meets the model's boundedD (bounded_val = u16_val mod (cap_clamp cap + 1), H_bounded) *)
Lemma set_pc_set_pc : forall v a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros [] a b. reflexivity. Qed.

Lemma u8_twice_u16 : forall v P,
  u8_val v P + 256 * u8_val (set_pc v (u8_pc v)) P = u16_val v P
  /\ set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v))) = set_pc v (u16_pc v P).
Proof.
  intros v P. rewrite set_pc_set_pc.
  rewrite (u8_val_obyte v P), (u8_pc_obyte v P), (u8_val_obyte (set_pc v _) P), (u8_pc_obyte (set_pc v _) P).
  unfold u16_val, u16_pc, u16_fun. vmcbn.
  destruct (obyte (mv_frame_end v) P (mv_pc v)) as [a pc1]. cbn [fst snd].
  destruct (obyte (mv_frame_end v) P pc1) as [b pc2]. cbn [fst snd]. split; reflexivity.
Qed.

Section Chain.
  Hypothesis dsl_flag_spec_r2 : dsl_flag_spec_stmt_r2.
  Hypothesis compressBound_seg_r2 : compressBound_seg_r2_stmt.

  (** + 0x0df4 .. + 0x22d8 (dlen in s1): compressBound, the first dsl_flag, and on a clear flag the two dsl_u8 *)
  Lemma u1_head : forall (Q : machine_state -> Prop) (SP lo n : Z) (v : vmc) (P : list byte) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= n < 2^20 ->
    VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 504) v P -> flag_ok v ->
    stk psegs m lo SP -> lo + 16 <= SP -> mv_prog v + mv_prog_len v <= lo ->
    (* the flag set: dlen = min(compressBound(n), SC_OUT) *)
    (forall (m' : word -> option byte) (z1 z10 z11 z12 z13 : word),
       flag_val v P = 1 ->
       VAT psegs m' (SP + 504) (flag_vmc v P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' -> stk psegs m' lo SP ->
       munch [(SP + 504 + 16, SP + 504 + 24); (SP + 504 + 576, SP + 504 + 584); (SP - 16, SP)] m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR z1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 (cbound16 (Deflate.compressBound_m n)))
                        z10 z11 z12 z13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U1_MID) fc None m' (seg_rom psegs))) ->
    (* the flag clear: dlen = (lo + 256 hi) mod 16385, the two bytes at the cursor after the flag *)
    (forall (m' : word -> option byte) (z1 z10 z11 z12 z13 : word),
       flag_val v P = 0 ->
       VAT psegs m' (SP + 504) (set_pc (set_pc (flag_vmc v P) (u8_pc (flag_vmc v P))) (u8_pc (set_pc (flag_vmc v P) (u8_pc (flag_vmc v P))))) ->
       u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' -> stk psegs m' lo SP ->
       munch [(SP + 504 + 16, SP + 504 + 24); (SP + 504 + 576, SP + 504 + 584); (SP - 16, SP)] m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR z1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n)
                        (Z_to_bv 64 ((u8_val (flag_vmc v P) P + 256 * u8_val (set_pc (flag_vmc v P) (u8_pc (flag_vmc v P))) P) mod 16385))
                        z10 z11 z12 z13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U1_MID) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U1_RET_STAGE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB NR V PB MI PRE FOK ST LOSP PLO K1 K0.
    pose proof (compressBound_small n NR) as [_ CBR].
    (* mv s0,a0 ; jal compressBound *)
    eapply u1_s1.
    eapply compressBound_seg_r2; [exact NR|]. intros y11 y12 y13.
    rewrite (MState.ret_pc_even U1_RET_CB) by (unfold U1_RET_CB; cbn; lia).
    (* mv s1,a0 ; add a0,sp,504 ; jal dsl_flag *)
    eapply u1_s2.
    eapply evt_cut.
    { eapply dsl_flag_spec_r2; [exact V| exact PB| exact MI| exact PRE| exact FOK| exact ST| lia| lia| exact PLO]. }
    intros ms1 (w1 & w11 & w12 & w13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & ST1).
    rewrite (MState.ret_pc_even U1_RET_F1) by (unfold U1_RET_F1; cbn; lia).
    pose proof (flag_pre_next _ v P PRE) as PRE1.
    eapply (u1_s3 _ SP (flag_val v P) (Deflate.compressBound_m n)); [exact (flag_val_cases v P)| lia| |].
    - intros F1 z10. eapply K1; [exact F1| exact V1| exact PB1| exact MI1| exact ST1| exact MU1| exact WM1].
    - intros F0.
      set (v1 := flag_vmc v P) in *.
      assert (PB1' : u8ro psegs m1 (mv_prog v1) P) by (subst v1; unfold flag_vmc; vmcbn; exact PB1).
      (* the low byte: dsl_u8(V) *)
      eapply evt_cut.
      { eapply dsl_u8_spec; [exact V1| exact PB1'| exact MI1| exact PRE1]. }
      intros ms2 (q11 & q12 & q13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
      rewrite (MState.ret_pc_even U1_RET_LO) by (unfold U1_RET_LO; cbn; lia).
      eapply u1_s4.
      set (v2 := set_pc v1 (u8_pc v1)) in *.
      pose proof (u8_pre_next _ v1 P PRE1) as PRE2. fold v2 in PRE2.
      assert (PB2' : u8ro psegs m2 (mv_prog v2) P) by (subst v2; vmcbn; exact PB2).
      (* the high byte: dsl_u8(V) *)
      eapply evt_cut.
      { eapply dsl_u8_spec; [exact V2| exact PB2'| exact MI2| exact PRE2]. }
      intros ms3 (r11 & r12 & r13 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
      rewrite (MState.ret_pc_even U1_RET_HI) by (unfold U1_RET_HI; cbn; lia).
      eapply (u1_s5 _ (u8_val v1 P) (u8_val v2 P)); [apply u8_val_range| apply u8_val_range|].
      intros z10 z11 z12.
      assert (MU13 : munch [(SP + 504 + 16, SP + 504 + 24); (SP + 504 + 576, SP + 504 + 584); (SP - 16, SP)] m1 m3).
      { eapply munch_trans; eapply munch_weaken; try eassumption; unfold sub_fp; cbn [outside]; intros; lia. }
      assert (ST3 : stk psegs m3 lo SP).
      { eapply stk_transport_disjoint; [| eapply munch_trans; [eapply munch_weaken; [| exact MU2]| exact MU3]|
          eapply wmono_trans; [exact WM2| exact WM3]|].
        - exact ST1.
        - unfold sub_fp; cbn [outside]; intros; lia.
        - cbn; lia. }
      eapply K0; [exact F0| | | exact MI3| exact ST3| | ].
      + exact V3.
      + subst v2 v1. revert PB3. unfold flag_vmc. vmcbn. exact (fun H => H).
      + eapply munch_trans; [exact MU1| exact MU13].
      + eapply wmono_trans; [exact WM1| eapply wmono_trans; [exact WM2| exact WM3]].
  Qed.

  (** the footprint of the middle stretch: V's cursor and reservoir words, dsl_flag's 16 stack bytes, the dlen word *)
  Definition u1_midW (SP : Z) : list (Z * Z) :=
    [(SP + 504 + 16, SP + 504 + 24); (SP + 504 + 576, SP + 504 + 584); (SP - 16, SP); (SP + 264, SP + 272)].

  (** + 0x22d8 (dlen in s1) .. the call of compress2 / compress: dlen stored, dsl_choice(11)'s dsl_u8, the second dsl_flag *)
  Lemma u1_mid : forall (Q : machine_state -> Prop) (SP lo dl sin sout : Z) (c : vmc) (P : list byte) (w0 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= dl < 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 ->
    VAT psegs m (SP + 504) c -> u8ro psegs m (mv_prog c) P -> mem_inv psegs m -> u8_pre (SP + 504) c P -> flag_ok c ->
    stk psegs m lo SP -> lo + 16 <= SP -> mv_prog c + mv_prog_len c <= lo ->
    rw_cells psegs m (SP + 264) [C8 w0] ->
    rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
    (* the flag set: compress2(sc_out, &dlen, sc_in, n, level) *)
    (forall (m' : word -> option byte) (z9 z15 z16 : word),
       flag_val (set_pc c (u8_pc c)) P = 1 ->
       VAT psegs m' (SP + 504) (flag_vmc (set_pc c (u8_pc c)) P) -> u8ro psegs m' (mv_prog c) P -> mem_inv psegs m' ->
       stk psegs m' lo SP -> rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 dl)] ->
       rw_cells psegs m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m' (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
       munch (u1_midW SP) m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_C2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 z9
                        (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 264)) (Z_to_bv 64 sin) x8 (Z_to_bv 64 (lvl11 (u8_val c P))) z15 z16 x17
                        (Z_to_bv 64 (lvl11 (u8_val c P))) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 AddrU.f_compress2) fc None m' (seg_rom psegs))) ->
    (* the flag clear: compress(sc_out, &dlen, sc_in, n) *)
    (forall (m' : word -> option byte),
       flag_val (set_pc c (u8_pc c)) P = 0 ->
       VAT psegs m' (SP + 504) (flag_vmc (set_pc c (u8_pc c)) P) -> u8ro psegs m' (mv_prog c) P -> mem_inv psegs m' ->
       stk psegs m' lo SP -> rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 dl)] ->
       rw_cells psegs m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m' (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
       munch (u1_midW SP) m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (u8_val c P))
                        (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 264)) (Z_to_bv 64 sin) x8 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 AddrU.f_compress) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 dl) x10 x11 x12 x13 x14 x15 x16 x17
                     x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U1_MID) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB DLR SIR SOR V PB MI PRE FOK ST LOSP PLO W0 SI SO K1 K0.
    assert (STB : PDSL_STATICS + 24 <= SP - 16) by (unfold PDSL_STATICS; cbn; lia).
    (* sd s1,264(sp) ; add a0,sp,504 ; jal dsl_u8 *)
    eapply (u1_s6 _ SP dl w0); [exact SP0| exact SPB| exact DLR| exact MI| exact W0|].
    intros m1 DL1 MU1 WM1 MI1.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    assert (V1 : VAT psegs m1 (SP + 504) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|]. rewrite vcells_size. unfold VSIZE. cbn. lia. }
    assert (PB1 : u8ro psegs m1 (mv_prog c) P).
    { unfold u8ro in *. eapply bytes_at_transport; [exact PB| exact MU1|]. cbn. lia. }
    assert (ST1 : stk psegs m1 lo SP) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (SI1 : rw_cells psegs m1 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)]) by (eapply rw_cells_transport; [exact SI| exact MU1| exact WM1| cbn; lia]).
    assert (SO1 : rw_cells psegs m1 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)]) by (eapply rw_cells_transport; [exact SO| exact MU1| exact WM1| cbn; lia]).
    (* dsl_choice(11)'s byte: dsl_u8(V) *)
    eapply evt_cut.
    { eapply dsl_u8_spec; [exact V1| exact PB1| exact MI1| exact PRE]. }
    intros ms2 (q11 & q12 & q13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
    rewrite (MState.ret_pc_even U1_RET_CH) by (unfold U1_RET_CH; cbn; lia).
    assert (ST2 : stk psegs m2 lo SP) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia]).
    assert (DL2 : rw_cells psegs m2 (SP + 264) [C8 (Z_to_bv 64 dl)]) by (eapply rw_cells_transport; [exact DL1| exact MU2| exact WM2| cbn; lia]).
    assert (SI2 : rw_cells psegs m2 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)]) by (eapply rw_cells_transport; [exact SI1| exact MU2| exact WM2| cbn; lia]).
    assert (SO2 : rw_cells psegs m2 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)]) by (eapply rw_cells_transport; [exact SO1| exact MU2| exact WM2| cbn; lia]).
    (* mv s1,a0 ; add a0,sp,504 ; jal dsl_flag *)
    eapply u1_s7.
    set (c2 := set_pc c (u8_pc c)) in *.
    pose proof (u8_pre_next _ c P PRE) as PRE2. fold c2 in PRE2.
    assert (FOK2 : flag_ok c2) by (subst c2; unfold flag_ok in *; vmcbn; exact FOK).
    assert (PB2' : u8ro psegs m2 (mv_prog c2) P) by (subst c2; vmcbn; exact PB2).
    assert (PLO2 : mv_prog c2 + mv_prog_len c2 <= lo) by (subst c2; vmcbn; exact PLO).
    eapply evt_cut.
    { eapply dsl_flag_spec_r2; [exact V2| exact PB2'| exact MI2| exact PRE2| exact FOK2| exact ST2| lia| lia| exact PLO2]. }
    intros ms3 (w1 & w11 & w12 & w13 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & ST3).
    rewrite (MState.ret_pc_even U1_RET_F2) by (unfold U1_RET_F2; cbn; lia).
    assert (DL3 : rw_cells psegs m3 (SP + 264) [C8 (Z_to_bv 64 dl)]) by (eapply rw_cells_transport; [exact DL2| exact MU3| exact WM3| cbn; lia]).
    assert (SI3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)]) by (eapply rw_cells_transport; [exact SI2| exact MU3| exact WM3| cbn; lia]).
    assert (SO3 : rw_cells psegs m3 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)]) by (eapply rw_cells_transport; [exact SO2| exact MU3| exact WM3| cbn; lia]).
    assert (PB3' : u8ro psegs m3 (mv_prog c) P) by (revert PB3; subst c2; vmcbn; exact (fun H => H)).
    assert (MU03 : munch (u1_midW SP) m m3).
    { unfold u1_midW. eapply munch_trans; [eapply munch_weaken; [| exact MU1]|].
      - unfold sub_fp; cbn [outside]; intros; lia.
      - eapply munch_trans; [eapply munch_weaken; [| exact MU2]| eapply munch_weaken; [| exact MU3]];
          unfold sub_fp; cbn [outside]; intros; lia. }
    assert (WM03 : wmono psegs m m3) by (eapply wmono_trans; [exact WM1| eapply wmono_trans; [exact WM2| exact WM3]]).
    eapply (u1_s8 _ SP (flag_val c2 P) (u8_val c P) sin sout x8);
      [exact SP0| exact SPB| exact SIR| exact SOR| exact MI3| exact (flag_val_cases c2 P)| apply u8_val_range| exact SI3| exact SO3| |].
    - intros F1 z9 z15 z16. eapply K1; [exact F1| exact V3| exact PB3'| exact MI3| exact ST3| exact DL3| exact SI3| exact SO3| exact MU03| exact WM03].
    - intros F0. eapply K0; [exact F0| exact V3| exact PB3'| exact MI3| exact ST3| exact DL3| exact SI3| exact SO3| exact MU03| exact WM03].
  Qed.
End Chain.

(* ===================================== PART C: the core ===================================== *)
(*                       the CORE of segment U_A01 (UBSan arm 1, OP_COMPRESS): arm_stmtP .. 1 over the r2 UBSan vocabulary,
   the D-side of the 11-15 route w2 D17b/DP/Sp/P_compressO.v (Theorem compress_O, l.110-1117) over the machine walk
   (PART A) and the call chains (PART B).
   Section hypotheses: as src/U_A01_top.v (same names, same 11-15 sources) plus STAGE (sites/du/stage_siteP_stmt_r2). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs Printf_zlines12.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D A12D.   (* before DU Tr2/Sp: PA_model's flagD must win *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32 USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv PA_lib PA_model PA_minvR PA_minvRS P_aflag PA_hnO PA_a26.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import zc_libDP_r2 keep_siteO_stmt_r2 note_siteG_r2 report_siteGP_r2
     dsl_flag_spec_r2 compressBound_seg_r2 compressBound_seg_r2_proof acct_tailK_r2 stage_consts_r2 stage_siteP_stmt_r2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(**      small pure monad lemmas with no built DU twin, under their 11-15 names, texts unchanged over the DU image:
    implMD_bind_cps (w2 D17b/DP/Sp/P_arm_lib.v:76), implMD_ret_bind17 / implMD_bind_assoc17 (w2 D17b/DP/Sp/P_infO_lib.v:125-136) *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.
Lemma implMD_ret_bind17 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k a d) st Q ms -> implM psegs (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.
Lemma implMD_bind_assoc17 : forall {A B C} (m0 : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : A -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (f : B -> MD PState bptr DslZlib.zt DslZlib.zobj C) (d : DS) st Q ms,
  implM psegs (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegs (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply implM_bind_assoc. exact H. Qed.

(**      11-15 w2 D17b/DP/Sp/A_stageO.v:61-90 (a little-endian encoding read back; a word cell determines its value),
    text unchanged *)
Lemma bytes_le_to_Z_of_le : forall n z, bytes_le_to_Z (Z_to_le_bytes n z) = z mod 2 ^ (8 * Z.of_nat n).
Proof.
  induction n as [|n IH]; intros z.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. change (8 * Z.of_nat 0) with 0. rewrite Z.pow_0_r, Z.mod_1_r. reflexivity.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. rewrite IH.
    rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
    assert (P : 0 < 2 ^ (8 * Z.of_nat n)) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.mod_pos_bound z 256 ltac:(lia)) as M1.
    pose proof (Z.mod_pos_bound (z ≫ 8) (2 ^ (8 * Z.of_nat n)) P) as M2.
    rewrite lor_shiftl8_add by lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
    rewrite Z.rem_mul_r by lia. reflexivity.
Qed.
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
  apply (f_equal bytes_le_to_Z) in E. unfold le8, word_to_le_bytes in E. rewrite !bytes_le_to_Z_of_le in E.
  rewrite !unsigned_lit in E by lia. change (8 * Z.of_nat 8) with 64 in E. rewrite !Z.mod_small in E by lia. exact E.
Qed.

(** an address the library call may write (zcX at slc = 0): the destination, the dlen word, the tick counter
    (11-15 w2 D17b/DP/Sp/P_compressO.v:72, text unchanged) *)
Ltac zcx_outC := unfold zcX, PAEF_BLOCK; intros aZ HaZ HXZ; destruct HXZ as [HXZ|[HXZ|[[HXZ0 HXZ]|HXZ]]];
  [ | | exfalso; exact (HXZ0 eq_refl) | ].

(** the size of a 16384-byte run, without cbn walking the unary nat (11-15 PA_minvRS's cs16384O,    ) *)
Lemma cs16384U : forall j, Z.of_nat (cells_size [CB 16384 j]) = 16384.
Proof. intros j. reflexivity. Qed.
Lemma cs8192U : forall j, Z.of_nat (cells_size [CB 8192 j]) = 8192.
Proof. intros j. reflexivity. Qed.
Lemma cs32768U : forall j, Z.of_nat (cells_size [CB 32768 j]) = 32768.
Proof. intros j. reflexivity. Qed.

(**      small pure pieces of 11-15 w2 D17b/DP/Sp/P_infO_lib.v (l.101, 111, 119, 139-140; DU Tr2/Sp/P_infO_lib not built),
    texts unchanged over the DU image *)
Lemma mod64_mod32_gdO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Lemma vnote_d_pcfeO : forall fold l (d : DS), d_pc (vnote_d fold l d) = d_pc d /\ d_fe (vnote_d fold l d) = d_fe d /\ d_out_bytes (vnote_d fold l d) = d_out_bytes d + zlength l.
Proof.
  intros fold l d. unfold vnote_d. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.
Ltac li17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO].
Ltac lu17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); rewrite mod64_mod32_gdO; apply Z.mod_small; clear - H; lia].

(** three adjacent byte runs read as one, over VARIABLE sizes (the merge kept out of the big proof: its 16384-byte cast
    cost ~80 s of Qed per branch;          's rw_cells_merge3 idea,             's note) *)
Lemma rw_cells_merge3 : forall m A (a b c : nat) (xs ys zs : list byte),
  rw_cells psegs m A [CB a xs; CB b ys; CB c zs] -> rw_cells psegs m A [CB (a + (b + c)) (xs ++ ys ++ zs)].
Proof.
  intros m A a b c xs ys zs H.
  pose proof (rw_cells_merge psegs m A [] [CB a xs; CB b ys; CB c zs] [] ltac:(cbn [app]; exact H)) as X.
  cbn [cells_size csize cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Cells.cbytes app] in X.
  rewrite !app_nil_r, Nat.add_0_r in X. exact X.
Qed.

(** the split of sc_out's 16384 bytes at dl, as a closed fact (its vm_compute cast checked once, not in the big proof) *)
Lemma e16384U : forall dl, 0 <= dl <= 16384 -> sum_nat [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] = 16384%nat.
Proof. intros dl H. cbn [sum_nat]. transitivity (Z.to_nat 16384); [lia| vm_compute; reflexivity]. Qed.

(** sc_out's 16384-byte payload after the call: the output, its junk, the untouched rest (the size by an equation) *)
Lemma sc_out_merge : forall m A (out : list Z) (dl : Z) (junk rest : list byte),
  0 <= zlength out <= dl -> dl <= 16384 ->
  rw_cells psegs m A [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk; CB (Z.to_nat 16384 - Z.to_nat dl) rest] ->
  rw_cells psegs m A [CB 16384 (to_bytes out ++ junk ++ rest)].
Proof.
  intros m A out dl junk rest R1 R2 H.
  pose proof (rw_cells_merge3 _ _ _ _ _ _ _ _ H) as X.
  assert (E : (length out + (Z.to_nat (dl - zlength out) + (Z.to_nat 16384 - Z.to_nat dl)))%nat = 16384%nat).
  { transitivity (Z.to_nat 16384); [zlen; lia| vm_compute; reflexivity]. }
  rewrite E in X. exact X.
Qed.

Section U_A01_core.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis ZC : zc_libDU.
  Hypothesis KEEP : keep_siteO_stmt_r2_stmt librep hp.
  Hypothesis TW : towrite_stmt.
  Hypothesis Z1 : zstepD 1%N = ZArmsGen.op_compress raw_malloc raw_free ps_so set_so_ps.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  Hypothesis dsl_flag_spec_r2 : dsl_flag_spec_stmt_r2.
  Hypothesis compressBound_seg_r2 : compressBound_seg_r2_stmt.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  Hypothesis STAGE : stage_siteP_stmt librep hp.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (*      step 4: the compress2 (flag set) branch of compress_U as its own lemma (statement = the local context at the
     branch bullet, from a Show dump by                 ; AL AH ALO B5 G5 B5' G5' re-derived below) *)
  Lemma u1_c2_br :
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
      forall (SB1 : rw_cells psegs m (ac_sp F + 64) [CB 32 sc2]),
      forall (sc3 : list byte),
      forall (SB2 : rw_cells psegs m (ac_sp F + 144) [CB 8 sc3]),
      forall (hl : list byte),
      forall (SB3 : rw_cells psegs m (ac_sp F + P_S_OFF) [CB 240 hl]),
      forall (loc : list byte),
      forall (SB4 : rw_cells psegs m (ac_sp F + P_LOCALS_OFF) [CB 56 loc]),
      forall (DI : dinv d),
      forall (ROOM : arm_room d),
      forall (NOK : d_n_ok d < d_budget d),
      forall (NLE : d_n_liberr d < d_budget d),
      forall (NSK : d_n_skip d < d_budget d),
      forall (NB0 : d_nbits d = 0),
      forall (FRM : frm0 fc),
      forall (LA LBL : list block),
      forall (errv : word),
      forall (V : VATU m (ac_sp F + P_V_OFF) c),
      forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
      forall (WF : vm_wf d),
      forall (BAND : PCONSTS_any F m),
      forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
      forall (SCR : scratch_ok m d LA),
      forall (HP : RHEAP st (ac_lb F ++ LA ++ LBL) m),
      forall (LR : librep m d (pws c) LA LBL),
      forall (ALLOCINJ : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d),
      forall (SO : stdout_file m (ps_so st)),
      let P : list byte := to_bytes (d_prog d) in
      forall (PAY : bytes_at psegs m (ac_pay F) P),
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
      forall (AAB : ac_sp F + 1312 <= ac_ab F),
      forall (AB47 : ac_ab F <= 2 ^ 47),
      forall (INB : In (ac_buf F) (ac_lb F)),
      forall (WFC : vmc_wf c),
      forall (PRE : u8_pre (ac_sp F + P_V_OFF) c P),
      forall (PPOS : 0 < ac_pay F),
      forall (PTOP : ac_pay F + zlength (d_prog d) <= ATOP),
      forall (RM1 : d_pc d <= d_fe d),
      forall (RM2 : d_alloc_n d + 64 < 2 ^ 31),
      forall (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62),
      forall (T1 : zt_in_ok (d_t d) = true),
      forall (T2 : zt_out_ok (d_t d) = true),
      forall (T3 : zt_dict_ok (d_t d) = true),
      forall (T4 : zt_win_ok (d_t d) = true),
      forall (LA0 : list block),
      forall (p1 p2 p3 p4 : bptr),
      forall (A1 A2 A3 A4 : Z),
      forall (j1 j2 j3 : list byte),
      forall (ELA : LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
      forall (SCC : rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]),
      forall (J1 : rw_cells psegs m (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1]),
      forall (J2 : rw_cells psegs m (A2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) j2]),
      forall (J3 : rw_cells psegs m (A3 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3]),
      forall (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)),
      forall (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)),
      forall (B1 : 0 < A1),
      forall (B2 : A1 mod 16 = 0),
      forall (B3 : 0 <= 8208),
      forall (B4 : A1 + 8208 <= ATOP),
      forall (G1 : 0 < A2),
      forall (G2 : A2 mod 16 = 0),
      forall (G3 : 0 <= 16400),
      forall (G4 : A2 + 16400 <= ATOP),
      forall (SI0 : rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
      forall (SO0 : rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
      forall (inb : list Z),
      forall (d3 : DS),
      forall (y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
      forall (m3 : mem),
      forall (c3 : vmc),
      forall (MC3 : MINVC F d3 st m3 c3),
      forall (EH3 : mv_h c3 = mv_h c),
      forall (EA3 : mv_arena c3 = mv_arena c),
      forall (K03 : PA_model.dkeep d d3),
      forall (MF03 : mf 0 d d3),
      forall (DI3 : dinv d3),
      let n : Z := zlength inb in
      forall (ILEN : n <= 8192),
      forall (IBY : Forall (λ b : Z, 0 <= b < 256) inb),
      forall (SRCB3 : bytes_at psegs m3 (A1 + 16) (to_bytes inb)),
      forall (MU3 : munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + P_V_OFF + 168, ac_sp F + P_V_OFF + 176); (A1 + 16, A1 + 16 + 8192); (ac_sp F - 96, ac_sp F)] m m3),
      forall (WM3 : wmono psegs m m3),
      forall (PR03 : presP F (winVP F) m m3),
      forall (NR : 0 <= n <= 8192),
      forall (J3P : d_prog d3 = d_prog d),
      forall (J3C : d_cfg d3 = d_cfg d),
      forall (J3F : d_fe d3 = d_fe d),
      forall (J3H : d_h d3 = d_h d),
      forall (J3T : d_t d3 = d_t d),
      forall (J3A : d_arena d3 = d_arena d),
      forall (J3B : d_blocks d3 = d_blocks d),
      forall (J3S : d_sched32 d3 = d_sched32 d),
      forall (J3N : d_alloc_n d3 = d_alloc_n d),
      forall (J3OB : d_out_bytes d3 = d_out_bytes d),
      forall (J3OW : d_out_written d3 = d_out_written d),
      forall (J3DG : d_digest d3 = d_digest d),
      forall (J3TE : d_terse d3 = d_terse d),
      forall (LA3 LBL3 : list block),
      forall (errv3 : word),
      forall (V3 : VATU m3 (ac_sp F + P_V_OFF) c3),
      forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
      forall (WF3 : vm_wf d3),
      forall (BAND3 : PCONSTS_any F m3),
      forall (CH3 : arena_chain psegs m3 (mv_arena c3) (d_arena d3) LA3),
      forall (SCR3 : scratch_ok m3 d3 LA3),
      forall (HP3 : RHEAP st (ac_lb F ++ LA3 ++ LBL3) m3),
      forall (LR3 : librep m3 d3 (pws c3) LA3 LBL3),
      forall (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 d3),
      forall (SO3 : stdout_file m3 (ps_so st)),
      forall (PAY3 : bytes_at psegs m3 (ac_pay F) (to_bytes (d_prog d3))),
      forall (CFG3 : bytes_at psegs m3 (ac_cfg F) (to_bytes (d_cfg d3))),
      forall (IB13 : blk_addr (ac_buf F) <= ac_cfg F),
      forall (IB23 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F),
      forall (IB33 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
      forall (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3]),
      forall (UP3 : stdout_ptr_cells m3),
      forall (UR3 : prelro_cells0 m3),
      forall (MEMI3 : mem_inv psegs m3),
      forall (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)),
      forall (AUX3 : rauxv_ok m3 (ac_ab F)),
      forall (WFC3 : vmc_wf c3),
      forall (PRE3 : u8_pre (ac_sp F + P_V_OFF) c3 (to_bytes (d_prog d3))),
      forall (PTOP3 : ac_pay F + zlength (d_prog d3) <= ATOP),
      forall (F31 : mv_prog c3 = ac_pay F),
      forall (F32 : mv_prog_len c3 = zlength (d_prog d3)),
      forall (F33 : mv_pc c3 = d_pc d3),
      forall (F34 : mv_op_off c3 = d_op_off d3),
      forall (F35 : mv_frame_end c3 = d_fe d3),
      forall (F3rest : mv_cfg c3 = ac_cfg F ∧ mv_cfg_len c3 = zlength (d_cfg d3) ∧ mv_repeats c3 = d_repeats d3 ∧ mv_terse c3 = zb (d_terse d3) ∧ mv_step_max c3 = d_step_max d3 ∧ mv_budget c3 = d_budget d3 ∧ mv_steps c3 = d_steps d3 ∧ mv_n_ok c3 = d_n_ok d3 ∧ mv_n_liberr c3 = d_n_liberr d3 ∧ mv_n_skip c3 = d_n_skip d3 ∧ mv_saw_liberr c3 = zb (d_saw_liberr d3) ∧ mv_last_rc c3 = d_last_rc d3 ∧ mv_n_chk c3 = d_n_chk d3 ∧ mv_n_fail c3 = d_n_fail d3 ∧ mv_failed c3 = zb (d_failed d3) ∧ mv_alloc_base c3 = d_alloc_base d3 ∧ mv_out_bytes c3 = d_out_bytes d3 ∧ mv_out_written c3 = d_out_written d3 ∧ mv_digest c3 = d_digest d3 ∧ mv_rng c3 = d_rng d3 ∧ mv_live c3 = d_live d3 ∧ hs_rel hp (d_h d3) (mv_h c3) ∧ mv_bits c3 = d_bits d3 ∧ mv_nbits c3 = d_nbits d3),
      forall (PB3 : u8ro psegs m3 (mv_prog c3) P),
      forall (PRE3' : u8_pre (ac_sp F + 504) c3 P),
      forall (PC3 : d_pc d3 <= d_fe d3),
      forall (FOK3 : flag_ok c3),
      forall (PCLE3 : mv_pc c3 <= mv_frame_end c3),
      let h0 : list byte := firstn 8 hl in
      let h2 : list byte := firstn 232 (skipn 8 hl) in
      let w264 : Z := zjunk (firstn 8 h0) in
      forall (DLW : rw_cells psegs m (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
      forall (SH2 : rw_cells psegs m (ac_sp F + 272) [CB 232 h2]),
      forall (DLW3 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
      forall (LOC3 : rw_cells psegs m3 (ac_sp F + 1152) [CB 56 loc]),
      forall (SIN3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
      forall (SOU3 : rw_cells psegs m3 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
      forall (T13 : zt_in_ok (d_t d3) = true),
      forall (T23 : zt_out_ok (d_t d3) = true),
      forall (T33 : zt_dict_ok (d_t d3) = true),
      forall (T43 : zt_win_ok (d_t d3) = true),
      forall (LA03 : list block),
      forall (p1' p2' p3' p4' : bptr),
      forall (A3' A4' : Z),
      forall (j1' j2' j3' : list byte),
      forall (J13 : rw_cells psegs m3 (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1']),
      forall (J23 : rw_cells psegs m3 (A2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) j2']),
      forall (ELA3 : LA3 = LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)]),
      forall (SCC3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]),
      forall (J33 : rw_cells psegs m3 (A3' + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3']),
      forall (IN1L3 : In (p1', A1, 8208) (ac_lb F ++ LA3 ++ LBL3)),
      forall (IN2L3 : In (p2', A2, 16400) (ac_lb F ++ LA3 ++ LBL3)),
      forall (B2' : A1 mod 16 = 0),
      forall (B1' : 0 < A1),
      forall (B3' : 0 <= 8208),
      forall (B4' : A1 + 8208 <= ATOP),
      forall (G2' : A2 mod 16 = 0),
      forall (G1' : 0 < A2),
      forall (G3' : 0 <= 16400),
      forall (G4' : A2 + 16400 <= ATOP),
      forall (D12 : A2 + 16400 <= A1 ∨ A1 + 8208 <= A2),
      forall (f1 : bool),
      forall (df1 : DS),
      forall (EF4 : flagD d3 = (f1, df1)),
      forall (KF4 : Z.b2z f1 = flag_val c3 P),
      let cf1 : vmc := flag_vmc c3 P in
      forall (RELf : vm_rel hp (ac_pay F) (ac_cfg F) df1 cf1),
      forall (WFf : vm_wf df1),
      forall (K3f : PA_model.dkeep d3 df1),
      forall (MF3f : mf 0 d3 df1),
      forall (DIf : dinv df1),
      forall (PCf : d_pc df1 <= d_fe df1),
      forall (PREf : u8_pre (ac_sp F + 504) cf1 P),
      forall (FOKf : flag_ok cf1),
      forall (dl : Z),
      forall (d4 : DS),
      forall (c4 : vmc),
      forall (m4 : mem),
      forall (z1' z10' z11' z12' z13' : word),
      forall (DLR : 0 <= dl <= 16384),
      forall (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4),
      forall (WF4 : vm_wf d4),
      forall (K34 : dkeep d3 d4),
      forall (MF34 : mf 0 d3 d4),
      forall (DI4 : dinv d4),
      forall (V4 : VATU m4 (ac_sp F + 504) c4),
      forall (PB4 : u8ro psegs m4 (mv_prog c3) P),
      forall (MI4 : mem_inv psegs m4),
      forall (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)),
      forall (MU34 : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 504 + 576, ac_sp F + 504 + 584); (ac_sp F - 16, ac_sp F)] m3 m4),
      forall (WM34 : wmono psegs m3 m4),
      forall (PRE4 : u8_pre (ac_sp F + 504) c4 P),
      forall (FOK4 : flag_ok c4),
      forall (EPG4 : mv_prog c4 = mv_prog c3),
      forall (EPL4 : mv_prog_len c4 = mv_prog_len c3),
      forall (EAR4 : mv_arena c4 = mv_arena c3),
      forall (EHV4 : mv_h c4 = mv_h c3),
      forall (PC4 : d_pc d4 <= d_fe d4),
      forall (K4P : d_prog d4 = d_prog d3),
      forall (bch : Z),
      forall (d4c : DS),
      forall (EU8 : u8D d4 = (bch, d4c)),
      forall (UBV : bch = u8_val c4 P),
      let c4c : vmc := set_pc c4 (u8_pc c4) in
      forall (REL4c : vm_rel hp (ac_pay F) (ac_cfg F) d4c c4c),
      forall (WF4c : vm_wf d4c),
      forall (K44c : dkeep d4 d4c),
      forall (PS4c : prstep d4 d4c),
      let lv : N := (Z.to_N bch mod 11)%N in
      forall (BCH : 0 <= bch < 256),
      forall (ELV : -1 + Z.of_N lv = lvl11 (u8_val c4 P)),
      forall (MF44c : mf 0 d4 d4c),
      forall (DI4c : dinv d4c),
      forall (PC4c : d_pc d4c <= d_fe d4c),
      forall (K4cP : d_prog d4c = d_prog d4),
      forall (f2 : bool),
      forall (d5 : DS),
      forall (EF5 : flagD d4c = (f2, d5)),
      forall (KF5 : Z.b2z f2 = flag_val c4c P),
      let c5 : vmc := flag_vmc c4c P in
      forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5),
      forall (WF5 : vm_wf d5),
      forall (K4c5 : PA_model.dkeep d4c d5),
      forall (MF4c5 : mf 0 d4c d5),
      forall (DI5 : dinv d5),
      forall (K45 : dkeep d4 d5),
      forall (MF45 : mf 0 d4 d5),
      forall (DLW4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
      forall (SIN4 : rw_cells psegs m4 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
      forall (SOU4 : rw_cells psegs m4 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
      ∀ (m' : mem) (z9 z0 z1 : word), flag_val (set_pc c4 (u8_pc c4)) P = 1 → VATU m' (ac_sp F + 504) (flag_vmc (set_pc c4 (u8_pc c4)) P) → u8ro psegs m' (mv_prog c4) P → mem_inv psegs m' → stk psegs m' (ac_lo F) (ac_sp F) → rw_cells psegs m' (ac_sp F + 264) [C8 (Z_to_bv 64 dl)] → rw_cells psegs m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))] → rw_cells psegs m' (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))] → munch (u1_midW (ac_sp F)) m4 m' → wmono psegs m4 m' → evt psegs (λ ms' : machine_state, implM psegs ((' (rc0, out, dlen') <- ZHooksD.zliftD raw_malloc raw_free ZHooksD.req_zc ZHooksD.G0 (λ hk : zhooks ZHooksD.zghost, if f2 then Deflate.compress2_m hk dl inb (-1 + Z.of_N lv) else Deflate.compress_m hk dl inb);; znote ps_so set_so_ps (s (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false true true false true true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))))) ++ sdecZ (if f2 then -1 + Z.of_N lv else Z_DEFAULT_COMPRESSION) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ udecZ n ++ nl);;; (if (rc0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT) then zreport ps_so set_so_ps (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) String.EmptyString)))))) rc0 out;;; ZArmsD.keepD raw_malloc raw_free K_ZBUF out else znote ps_so set_so_ps (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ rc0 ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))) ++ udecZ dlen' ++ nl));;; ret (ZArmsD.rc_okZ rc0)) d5) st (λ (r : Z * DS) (st' : PState) (ms'0 : machine_state), implM psegs (accountD (Z.of_N 1) r.1 r.2) st' (arm_postP librep hp F 1 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'0) ms') (MS (mkR (Z_to_bv 64 U1_RET_C2) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 n) z9 (Z_to_bv 64 (A2 + 16)) (Z_to_bv 64 (ac_sp F + 264)) (Z_to_bv 64 (A1 + 16)) (Z_to_bv 64 n) (Z_to_bv 64 (lvl11 (u8_val c4 P))) z0 z1 z17 (Z_to_bv 64 (lvl11 (u8_val c4 P))) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 (Z.of_N 1)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 2) (Z_to_bv 64 1) z28 z29 z30 z31) FR (Z_to_bv 64 AddrU.f_compress2) fc None m' (seg_rom psegs)).
  Proof.
    intros F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 FR fc m AOK c MI scr SB0 sc2 SB1 sc3 SB2 hl SB3 loc SB4 DI ROOM NOK NLE NSK NB0 FRM LA LBL errv V REL WF BAND CH SCR HP LR ALLOCINJ SO P PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX A16 CE AAB AB47 INB WFC PRE PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCC J1 J2 J3 IN1L IN2L B1 B2 B3 B4 G1 G2 G3 G4 SI0 SO0 inb d3 y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 m3 c3 MC3 EH3 EA3 K03 MF03 DI3 n ILEN IBY SRCB3 MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 errv3 V3 REL3 WF3 BAND3 CH3 SCR3 HP3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 MEMI3 ST3 AUX3 WFC3 PRE3 PTOP3 F31 F32 F33 F34 F35 F3rest PB3 PRE3' PC3 FOK3 PCLE3 h0 h2 w264 DLW SH2 DLW3 LOC3 SIN3 SOU3 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 J23 ELA3 SCC3 J33 IN1L3 IN2L3 B2' B1' B3' B4' G2' G1' G3' G4' D12 f1 df1 EF4 KF4 cf1 RELf WFf K3f MF3f DIf PCf PREf FOKf dl d4 c4 m4 z1' z10' z11' z12' z13' DLR REL4 WF4 K34 MF34 DI4 V4 PB4 MI4 ST4 MU34 WM34 PRE4 FOK4 EPG4 EPL4 EAR4 EHV4 PC4 K4P bch d4c EU8 UBV c4c REL4c WF4c K44c PS4c lv BCH ELV MF44c DI4c PC4c K4cP f2 d5 EF5 KF5 c5 REL5 WF5 K4c5 MF4c5 DI5 K45 MF45 DLW4 SIN4 SOU4.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (_ & _ & ALO & _ & _ & _). unfold P_TR_FRAME, ARM_STACK_P in ALO.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (_ & _ & _ & _ & B5). cbn in B5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (_ & _ & _ & _ & G5). cbn in G5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN1L3) as (_ & _ & _ & _ & B5'). cbn in B5'.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN2L3) as (_ & _ & _ & _ & G5'). cbn in G5'.
          intros m5 q9 q15 q16 FV1 V5 PB5 MI5 ST5 DLW5 SIN5 SOU5 MU45 WM45.
          assert (TW0 : f2 = true) by (rewrite FV1 in KF5; destruct f2; [reflexivity| cbv [Z.b2z] in KF5; discriminate KF5]).
          subst f2. cbv beta iota. rewrite <- ELV.
          assert (LVB : -1 <= -1 + Z.of_N lv <= 9)
            by (rewrite ELV; unfold lvl11; pose proof (Z.mod_pos_bound (u8_val c4 P) 11 ltac:(lia)); lia).
          apply evt_done.
          assert (K35 : dkeep d3 d5) by (eapply dkeep_trans; [exact K34| exact K45]).
          pose proof K35 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
          (* the call-time facts, from m3 through the head's and the middle's footprints *)
          assert (IN1 : In (p1', A1, 8208) LA3) by (rewrite ELA3; apply in_or_app; right; inlst).
          assert (MU35 : munch (u1_midW (ac_sp F)) m3 m5).
          { eapply munch_trans; [eapply munch_weaken; [| exact MU34]| exact MU45]. unfold sub_fp, u1_midW. cbn [outside]. intros; lia. }
          assert (WM35 : wmono psegs m3 m5) by (eapply wmono_trans; [exact WM34| exact WM45]).
          assert (WA35 : warm (u1_midW (ac_sp F)) (ac_lo F) (ac_sp F + P_SAVES_OFF) []).
          { unfold u1_midW, P_SAVES_OFF. apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|].
            apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|]. apply warm_nil. }
          assert (SI0' : scr_ivs LA3 []) by (intros iv []).
          pose proof (RHEAP_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35) as HP5.
          pose proof (allocinj_cells_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 d3 AEF3) as AEF5.
          pose proof (errno_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 errv3 ERR3) as ERR5.
          pose proof (rauxv_ok_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 (ac_ab F) ltac:(unfold P_SAVES_OFF; lia) AUX3) as AUX5.
          pose proof (prelro_cells0_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 UR3) as UR5.
          assert (SRC5 : bytes_at psegs m5 (A1 + 16) (to_bytes inb)).
          { eapply bytes_at_transport; [exact SRCB3| exact MU35|]. unfold u1_midW. rewrite to_bytes_length. cbn. zlen.
            clear - B1 B4 CE ALO AL AH ILEN. lia. }
          assert (DST5 : rw_cells psegs m5 (A2 + 16) [CB 16384 j2']).
          { eapply rw_cells_transport; [exact J23| exact MU35| exact WM35|]. rewrite cs16384U. unfold u1_midW. cbn.
            clear - G1 G4 CE ALO AL AH. lia. }
          assert (AEF5' : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m5 d5) by (unfold allocinj_cells in *; rewrite E5C, E5S, E5N; exact AEF5).
          (* the destination: sc_out's first dl bytes *)
          pose proof (e16384U dl ltac:(clear - DLR; lia)) as E16384.
          pose proof (rw_cells_split_CB psegs m5 (A2 + 16) [] 16384 j2' [] [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] DST5 E16384) as DSTs.
          cbn [mk_CB_cells app] in DSTs.
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) DSTs) as [DSTlo DSThi]. clear DSTs.
          pose proof (vw_alloc_n _ WF5) as ALN5.
          (* ==== the library call (compress_stmtU, callee level, sp = SPF, &dlen = SPF + 264) ==== *)
          eapply implMD_bind.
          { eapply ((zc_compress2 ZC) d5 st (ac_lb F ++ LA3 ++ LBL3) m5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (ac_lo F) (ac_ab F)
                      (A2 + 16) (ac_sp F + 264) (A1 + 16) dl (-1 + Z.of_N lv) inb (firstn (Z.to_nat dl) j2') errv3);
              rewrite ?unsigned_lit by (clear - CE AL ALO AAB AB47; lia);
              first [ exact UR5 | exact HP5 | exact AEF5' | exact ERR5 | exact AUX5 | exact MI5 | exact ST5 | exact CE | exact FRM | exact SRC5 | exact IBY
                    | exact DSTlo | exact DLW5 | exact (vw_sched32 _ WF5) | exact (vw_cfg _ WF5) | reflexivity | idtac ].
            all: try (unfold ZC_STACK_U; clear - ALO; lia).
            all: try (clear - AAB AB47; lia).
            all: try (clear - A16; Z.div_mod_to_equations; lia).
            all: try (rewrite E5N, J3N; unfold ZC_TICKS; clear - ALN5 E5N J3N RM2; lia).
            all: try (clear - LVB; lia).
            all: try (clear - NR; lia). all: try (clear - B1; lia). all: try (clear - DLR; lia). all: try (clear - G1; lia).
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
            all: match goal with |- ?G => idtac "ZSIDE-LEFT:" G end. }
          cbv beta. intros [[rcv out] dlen'] d6 st6 ms6 PO. cbv beta iota in PO. unfold zc_post in PO.
          destruct PO as (w0 & w1 & w2 & y1 & y2 & y3 & y4 & y5' & y6' & y7' & w3 & w4 & w5 & w6 & FR6 & fc6 & m6 & errv6 & junk6 & -> & FC6
                          & HP6 & SO6 & ED6 & TK6 & AEF6 & MI6 & ST6 & ERR6 & AUX6 & Answer).
          apply Output.receive in Answer.
          destruct Answer as (OL & OB & DST6 & DLC6 & SLC6 & PR6 & RCR & EDL6 & DLR6 & SLR).
          cbn [Output.length_fact] in EDL6.
          fold (zlength out) in OL, EDL6.
          rewrite ?unsigned_lit in ST6, PR6 by (clear - CE AL ALO AAB AB47; lia).
          (* ---- the D-state after the call: the tick counter only ---- *)
          pose proof (sd_alloc_n_same d5 (d_alloc_n d6)) as X6. rewrite <- ED6 in X6.
          destruct X6 as (E6ar & E6h & E6t & E6bl & E6pg & E6cf & E6pc & E6fe & E6ob & E6te & E6ow & E6sc & E6lv & _).
          assert (W6 : vm_wf d6) by (rewrite ED6; apply sd_alloc_n_wf; [exact WF5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
          assert (R6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c5) by (rewrite ED6; apply sd_alloc_n_rel; exact REL5).
          assert (DI6 : dinv d6) by (rewrite ED6; apply tick_dinv; [exact DI5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
          assert (PC5 : d_pc d5 <= d_fe d5) by exact (mf_pcfe _ _ _ MF45).
          assert (MF6 : mf 5 d d6).
          { replace 5 with (0 + 0 + 0 + 5) by reflexivity.
            eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF34| lia| lia]| exact MF45| lia| lia]|
                              rewrite ED6; apply tick_mf; [exact PC5| unfold ZC_TICKS in TK6; clear - TK6; lia| lia]| lia| lia]. }
          assert (EAR5 : mv_arena c5 = mv_arena c3 /\ mv_h c5 = mv_h c3) by (subst c5 c4c; unfold flag_vmc; vmcbn; split; [exact EAR4| exact EHV4]).
          destruct EAR5 as [EAR5 EHV5].
          set (S2 := [(A2 + 16, A2 + 16400)]).
          assert (TL2 : In (p2', A2, 16400) (scr_tail LA3)).
          { clear - ELA3. unfold scr_tail; rewrite ELA3, length_app; cbn [length]; replace (length LA03 + 4 - 3)%nat with (length LA03 + 1)%nat by lia;
            rewrite skipn_app, skipn_all2 by lia; replace (length LA03 + 1 - length LA03)%nat with 1%nat by lia; inlst. }
          assert (SI2 : scr_ivs LA3 S2) by (intros iv [<-|[]]; exists (p2', A2, 16400); split; [exact TL2| cbn; lia]).
          assert (PR36 : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F + P_SAVES_OFF) (armXS (ac_lo F) (ac_sp F) S2) m3 m6).
          { eapply rpres_trans.
            - eapply (rpres_frameS st _ (ac_lo F) (ac_sp F) S2 (u1_midW (ac_sp F)) m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
              unfold u1_midW, P_SAVES_OFF. repeat constructor; cbn; lia.
            - eapply rpres_weaken; [exact PR6| unfold P_SAVES_OFF; lia| intros b Hb; exact Hb|].
              unfold zcX, armXS, armX, S2, P_SAVES_OFF. intros a [X|[X|[[X0 X]|X]]].
              + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
              + right. clear - X ALO; lia.
              + exfalso. exact (X0 eq_refl).
              + left. right. right. exact X. }
          (* ---- the facts at m6 (the call's writes: sc_out's first dl bytes, the dlen word, the tick counter) ---- *)
          assert (V6 : VAT psegs m6 (ac_sp F + P_V_OFF) c5).
          { unfold VAT in *. unfold P_V_OFF. eapply rpres_rw_cells; [exact PR6| exact V5| left; clear - ALO; lia|].
            rewrite vcells_size. unfold VSIZE. zcx_outC; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
          assert (SCC6 : rw_cells psegs m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
          { assert (SCC5 : rw_cells psegs m5 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
            { eapply rw_cells_transport; [exact SCC3| exact MU35| exact WM35| unfold u1_midW, PDSL_STATICS; cbn; clear - CE AL ALO AH; lia]. }
            eapply rpres_rw_cells; [exact PR6| exact SCC5| right; left; cbn; unfold PDSL_STATICS, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia|].
            cbn. zcx_outC; unfold PDSL_STATICS in *; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia. }
          assert (J16 : rw_cells psegs m6 (A1 + 16) [CB 8192 j1']).
          { assert (J15 : rw_cells psegs m5 (A1 + 16) [CB 8192 j1']).
            { eapply rw_cells_transport; [exact J13| exact MU35| exact WM35|]. rewrite cs8192U. unfold u1_midW. cbn. clear - B1 B4 CE AL ALO AH. lia. }
            eapply rpres_rw_cells; [exact PR6| exact J15| right; right; exists (p1', A1, 8208); split; [exact IN1L3| rewrite cs8192U; cbn; lia]|].
            rewrite cs8192U. zcx_outC; clear - HaZ HXZ D12 B1 B2 B3 B4 B5 G1 G4 CE AL ALO AH DLR; lia. }
          assert (DSThi6 : rw_cells psegs m6 (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat dl) (firstn (Z.to_nat dl) j2')]))
                             [CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))]).
          { eapply rpres_rw_cells; [exact PR6| exact DSThi| right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]|].
            cbn [cells_size csize Nat.add]. zcx_outC; clear - HaZ HXZ DLR G1 G4 G5 CE AL ALO AH; lia. }
          assert (J36 : rw_cells psegs m6 (A3' + 16) [CB 32768 j3']).
          { assert (IN3L3 : In (p3', A3', 32784) (ac_lb F ++ LA3 ++ LBL3))
              by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; inlst).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN3L3) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
            pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND.
            assert (NE32 : blk_id (p3', A3', 32784) <> blk_id (p2', A2, 16400)).
            { rewrite ELA3 in ND.
              replace (LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)])
                with ((LA03 ++ [(p4', A4', 32784); (p3', A3', 32784)]) ++ [(p2', A2, 16400); (p1', A1, 8208)]) in ND
                by (rewrite <- app_assoc; reflexivity).
              rewrite !map_app in ND. pose proof (nodup_mid _ _ _ _ ND) as ND2. rewrite <- !map_app in ND2.
              exact (nodup_map_split blk_id _ _ _ _ ND2 ltac:(apply in_or_app; right; right; left; reflexivity) (or_introl eq_refl)). }
            pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP3 IN3L3 IN2L3 NE32) as D23. cbn in D23.
            assert (J35 : rw_cells psegs m5 (A3' + 16) [CB 32768 j3']).
            { eapply rw_cells_transport; [exact J33| exact MU35| exact WM35|]. rewrite cs32768U. unfold u1_midW. cbn. clear - Y1 Y4 CE AL ALO AH. lia. }
            eapply rpres_rw_cells; [exact PR6| exact J35| right; right; exists (p3', A3', 32784); split; [exact IN3L3| rewrite cs32768U; cbn; lia]|].
            rewrite cs32768U. zcx_outC; clear - HaZ HXZ D23 DLR Y1 Y4 Y5 G1 G4 CE AL ALO AH; lia. }
          assert (SCR6 : scratch_ok m6 d6 LA3).
          { unfold scratch_ok. rewrite E6t, E5T. split; [exact T13|]. split; [exact T23|]. split; [exact T33|]. split; [exact T43|].
            exists LA03, p1', p2', p3', p4', A1, A2, A3', A4', j1', (to_bytes out ++ junk6 ++ firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2')), j3'.
            split; [exact ELA3|]. split; [exact SCC6|]. split; [exact J16|].
            split; [| exact J36].
            cbn [cells_size csize Nat.add] in DSThi6. rewrite Nat.add_0_r in DSThi6.
            assert (DST6' : rw_cells psegs m6 (A2 + 16) ([] ++ [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk6;
                                                                CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))] ++ [])).
            { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_; _] _)). split; [exact DST6|]. cbn [cells_size csize Nat.add].
              replace (A2 + 16 + Z.of_nat (length out + (Z.to_nat (dl - zlength out) + 0))) with (A2 + 16 + Z.of_nat (Z.to_nat dl))
                by (zlen; clear - OL OB DLR; lia).
              exact DSThi6. }
            cbn [app] in DST6'.
            (* the 16384-byte merge in a closed lemma (sc_out_merge): no 16384-sized cast in this proof term *)
            exact (sc_out_merge m6 (A2 + 16) out dl junk6 _ ltac:(clear - OL OB DLR; zlen; lia) ltac:(clear - DLR; lia) DST6'). }
          assert (BAND6 : PCONSTS_any F m6).
          { pose proof (pconsts_transport F m3 m5 (u1_midW (ac_sp F)) BAND3 MU35 WM35
                          ltac:(unfold u1_midW, P_BANDC_OFF; cbn; lia) ltac:(unfold u1_midW, P_BAND_OFF; cbn; lia)
                          ltac:(unfold u1_midW, P_BANDB_OFF; cbn; lia)) as BAND5.
            eapply (pconsts_rpresO F _ (ac_sp F) _ m5 m6 BAND5 PR6); [unfold P_BANDC_OFF; lia| | |];
              unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; zcx_outC; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
          assert (MC6 : MINVC F d6 st6 m6 c5).
          { eapply (minvc_close_libS librep hp LR_FRAME_S LR_VM F d3 d6 st st6 m3 m6 S2 c3 c5 LA3 LBL3 errv6 (ac_sp F + P_SAVES_OFF));
              first [ exact V3 | exact REL3 | exact WF3 | exact CH3 | exact HP3 | exact LR3 | exact PAY3 | exact CFG3 | exact IB13 | exact IB23 | exact IB33
                    | exact UP3 | exact UR3 | exact SO3 | exact AOK | exact PR36 | exact SI2 | exact MI6 | exact ST6 | exact SO6 | exact HP6 | exact AEF6
                    | exact ERR6 | exact AUX6 | exact SCR6 | exact V6 | exact R6 | exact W6 | exact EAR5 | exact EHV5 | exact BAND6
                    | (rewrite E6ar; exact E5A) | (rewrite E6h; exact E5H) | (rewrite E6t; exact E5T) | (rewrite E6bl; exact E5B)
                    | (rewrite E6pg; exact E5P) | (rewrite E6cf; exact E5C) ]. }
          (* ---- the window from m to m6: the stage (V), the head's and middle's footprints, the call ---- *)
          assert (PR3W : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (armXW F S2) m3 m6).
          { eapply rpres_trans.
            - eapply (rpres_of_munch st _ (ac_sp F) (ac_lo F) _ (u1_midW (ac_sp F)) m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
              unfold u1_midW, armXW, P_S_OFF, P_V_OFF.
              repeat (apply Forall_cons; [left; cbn; intros aZ HaZ; unfold armX;
                clear - HaZ ALO; first [left; left; right; lia | left; left; left; lia | right; left; lia | right; right; left; lia | right; right; right; lia]|]).
              apply Forall_nil.
            - eapply rpres_weaken; [exact PR6| lia| intros b Hb; exact Hb|].
              unfold zcX, armXW, armX, S2, P_S_OFF, P_V_OFF. intros a [X|[X|[[X0 X]|X]]].
              + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
              + right. right. left. clear - X; lia.
              + exfalso. exact (X0 eq_refl).
              + left. right. right. exact X. }
          assert (PR06 : presP F (W2u F) m m6).
          { eapply presP_trans; [eapply presP_weakenO; [exact (winVP_W2u F)| exact PR03]|].
            exact (presP_armXW F st LA3 LBL3 m3 m6 S2 HP3 AOK PR3W SI2). }
          (* the line band's rest, the locals band, sc_out's statics cell, at m6 *)
          assert (SH26 : rw_cells psegs m6 (ac_sp F + 272) [CB 232 h2]).
          { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outC; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
            eapply rw_cells_transport; [| exact MU35| exact WM35| unfold u1_midW; cbn; lia].
            eapply rw_cells_transport; [exact SH2| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
          assert (LOC6 : rw_cells psegs m6 (ac_sp F + 1152) [CB 56 loc]).
          { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outC; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
            eapply rw_cells_transport; [exact LOC3| exact MU35| exact WM35| unfold u1_midW; cbn; lia]. }
          assert (SOU6 : rw_cells psegs m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
          { pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC6) as [_ X]. cbn [cells_size csize Nat.add] in X.
            pose proof (proj1 (rw_cells_app psegs _ _ [_] _) X) as [Y _]. cbn [cells_size csize Nat.add] in Y.
            replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in Y by lia. exact Y. }
          (* ==== back from the library call: the note's arguments; the note ==== *)
          rewrite (MState.ret_pc_even U1_RET_C2) by (unfold U1_RET_C2; cbn; lia).
          apply implM_prefix'.
          eapply (u1_s9c2 _ (ac_sp F) (Z_to_bv 64 n) (Z_to_bv 64 (-1 + Z.of_N lv)) (Z_to_bv 64 rcv) m6 FR6 fc6).
          apply evt_done.
          assert (OB6 : d_out_bytes d6 + 239 * 2 < 2^63) by (rewrite E6ob, E5OB, J3OB; clear - RM3; lia).
          assert (NR64 : 0 <= n < 2^64) by (clear - NR; lia).
          assert (LVR : -2^31 <= -1 + Z.of_N lv < 2^31) by (clear - LVB; lia).
          unfold U1_FMT.
          eapply implMD_bind.
          { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d6 st6 m6 c5 ZF_compress_lvl _ [PA_i (-1 + Z.of_N lv); PA_lu n] AddrU.a_target_run_69 [] []).
            - exact AOK.
            - exact MC6.
            - apply rw_cells_nil17; clear - AAB AB47 CE AL ALO; lia.
            - cbn; lia.
            - exact A16.
            - unfold P_vnote.P_VNOTE_DEPTH; clear - ALO; lia.
            - cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia.
            - vm_compute; reflexivity.
            - cbn [args_static_r2 arg_static_r2 app]; split; [li17 LVR|]; split; [luU NR64| exact I].
            - unfold nl; apply (zline_compress (-1 + Z.of_N lv) n); [exact LVR| exact NR64].
            - vm_compute; reflexivity.
            - clear - n; line_len.
            - clear - n; line_bytes.
            - unfold zlength; cbn [length Z.of_nat]; lia.
            - clear - OB6; lia.
            - exact FC6. }
          cbv beta. intros [] d7 st7 ms7 PO7.
          destruct PO7 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR7 & fc7 & m7 & -> & FRM7
                           & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
          cbn [snd] in Ed7. cbn [snd] in MC7.
          (*          's speed rule: the note's returned D-state d7 stays OPAQUE (no subst); facts are rewritten through Ed7 *)
          lazymatch type of Ed7 with _ = vnote_d true ?l d6 => set (ln1 := l) in * end.
          assert (LL1 : 1 <= zlength ln1 <= 239) by (subst ln1; clear - n; line_len).
          pose proof (vnote_d_pcfeO true ln1 d6) as (P7 & F7 & O7). rewrite <- Ed7 in P7, F7, O7.
          assert (DI7 : dinv d7) by (rewrite Ed7; apply vnote_d_dinv; [clear - LL1; lia| clear - OB6; lia| exact DI6]).
          assert (MF7 : mf 6 d d7).
          { replace 6 with (5 + 1) by reflexivity. rewrite Ed7.
            eapply mf_trans; [exact MF6| apply vnote_d_mf; [clear - LL1; lia| rewrite E6pc, E6fe; exact PC5]| lia| lia]. }
          assert (PR07 : presP F (W2u F) m m7) by (eapply presP_trans; [exact PR06| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR7]]).
          rewrite (MState.ret_pc_even U1_RET_NOTE) by (unfold U1_RET_NOTE; cbn; lia).
          (* the note writes below SPF, in V and in stdout: the arm's own cells at m7 *)
          assert (DL7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 dlen')]).
          { eapply rw_cells_transport; [exact DLC6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SH27 : rw_cells psegs m7 (ac_sp F + 272) [CB 232 h2]).
          { eapply rw_cells_transport; [exact SH26| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (LOC7 : rw_cells psegs m7 (ac_sp F + 1152) [CB 56 loc]).
          { eapply rw_cells_transport; [exact LOC6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SOU7 : rw_cells psegs m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
          { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (OUTB6 : bytes_at psegs m6 (A2 + 16) (to_bytes out)).
          { pose proof (rw_cells_bytes_at _ _ _ _ DST6) as X. cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Cells.cbytes] in X.
            apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [X _]. exact X. }
          assert (OUTB7 : bytes_at psegs m7 (A2 + 16) (to_bytes out)).
          { eapply bytes_at_transport; [exact OUTB6| exact MU7|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
            clear - G1 G4 G5 CE AL ALO OL OB DLR. lia. }
          pose proof MC7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI7 & ST7 & _).
          assert (OB7 : d_out_bytes d7 + 239 < 2^63) by (rewrite O7; clear - OB6 LL1; lia).
          assert (DLR' : 0 <= dlen' < 2^31) by (clear - DLR6 DLR; lia).
          (* ==== + 0x2380: rc <> 0 or dlen' > 16384: the second note | else the report ==== *)
          apply implM_prefix'. unfold wz.
          eapply (u1_s10 _ (ac_sp F) rcv dlen' (A2 + 16) m7 FR7 fc7);
            [clear - CE AL AH ALO; lia| clear - AAB AB47; lia| exact RCR| clear - DLR'; lia| clear - G1 G4 AH; lia| exact MEMI7| exact DL7| exact SOU7| |].
          * (* ===== no report: the second note "  rc=.. dlen=..", then DSL_LIBERR (rc <> 0) or DSL_OK ===== *)
            intros NRZ.
            destruct ((rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
            { exfalso. apply andb_prop in CND. destruct CND as [CN1 CN2]. apply Z.eqb_eq in CN1. apply Z.leb_le in CN2.
              apply NRZ. split; [exact CN1| change (Z.of_N SC_OUT) with 16384 in CN2; exact CN2]. }
            apply evt_done.
            assert (DL64 : 0 <= dlen' < 2^64) by (clear - DLR'; lia).
            unfold U1_FMT2.
            eapply implMD_bind.
            { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d7 st7 m7 _ ZF_rc _ [PA_i rcv; PA_lu dlen'] AddrU.a_target_run_70 [] []).
              - exact AOK.
              - exact MC7.
              - apply rw_cells_nil17; clear - AAB AB47 CE AL ALO; lia.
              - cbn; lia.
              - exact A16.
              - unfold P_vnote.P_VNOTE_DEPTH; clear - ALO; lia.
              - cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia.
              - vm_compute; reflexivity.
              - cbn [args_static_r2 arg_static_r2 app]; split; [li17 RCR|]; split; [luU DL64| exact I].
              - unfold nl; apply zline_rc_dlen; clear - RCR DL64; lia.
              - vm_compute; reflexivity.
              - clear - rcv dlen'; line_len.
              - clear - rcv dlen'; line_bytes.
              - unfold zlength; cbn [length Z.of_nat]; lia.
              - exact OB7.
              - exact FRM7. }
            cbv beta. intros [] d8 st8 ms8 PO8.
            destruct PO8 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR8 & fc8 & m8 & -> & FRM8
                             & Ed8 & MC8 & FRc8 & PR8 & MU8 & WM8).
            cbn [snd] in Ed8. cbn [snd] in MC8.
            lazymatch type of Ed8 with _ = vnote_d true ?l d7 => set (ln2 := l) in * end.
            assert (LL2 : 1 <= zlength ln2 <= 239) by (subst ln2; clear - rcv dlen'; line_len).
            assert (DI8 : dinv d8) by (rewrite Ed8; apply vnote_d_dinv; [clear - LL2; lia| exact OB7| exact DI7]).
            assert (MF8 : mf 7 d d8).
            { replace 7 with (6 + 1) by reflexivity. rewrite Ed8.
              eapply mf_trans; [exact MF7| apply vnote_d_mf; [clear - LL2; lia| rewrite P7, F7, E6pc, E6fe; exact PC5]| lia| lia]. }
            assert (PR08 : presP F (W2u F) m m8) by (eapply presP_trans; [exact PR07| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR8]]).
            assert (DL8 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 dlen')]).
            { eapply rw_cells_transport; [exact DL7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (SH28 : rw_cells psegs m8 (ac_sp F + 272) [CB 232 h2]).
            { eapply rw_cells_transport; [exact SH27| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (LOC8 : rw_cells psegs m8 (ac_sp F + 1152) [CB 56 loc]).
            { eapply rw_cells_transport; [exact LOC7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            (* the op-spill band [SPF+144, +152) (pscratch's third band; inside W2u, so carried by hand: no stretch writes it) *)
            assert (SC3_8 : rw_cells psegs m8 (ac_sp F + 144) [CB 8 sc3]).
            { assert (S3 : rw_cells psegs m3 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact SB2| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]).
              assert (S5 : rw_cells psegs m5 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S3| exact MU35| exact WM35| unfold u1_midW; cbn; clear - ALO; lia]).
              assert (S6 : rw_cells psegs m6 (ac_sp F + 144) [CB 8 sc3]).
              { eapply rpres_rw_cells; [exact PR6| exact S5| left; clear - ALO; lia|].
                cbn. zcx_outC; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia. }
              assert (S7 : rw_cells psegs m7 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]).
              eapply rw_cells_transport; [exact S7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            apply implMD_ret. apply evt_done. cbn [fst snd].
            assert (DL8' : rw_cells psegs m8 (ac_sp F + P_S_OFF) [C8 (Z_to_bv 64 dlen')]) by (unfold P_S_OFF; exact DL8).
            assert (SH28' : rw_cells psegs m8 (ac_sp F + P_S_OFF + 8) [CB 232 h2])
              by (unfold P_S_OFF; replace (ac_sp F + 264 + 8) with (ac_sp F + 272) by lia; exact SH28).
            destruct (hn_band_of_partsU F m8 (Z_to_bv 64 dlen') h2 DL8' SH28') as [hl8 HN8].
            pose proof (pscratch_W2u F m m8 scr sc2 AOK SB0 SB1 PR08 (ex_intro _ sc3 SC3_8) (ex_intro _ hl8 HN8) (ex_intro _ loc LOC8)) as PSCR8.
            assert (PRA8 : presP F (winArmP F) m m8) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR08]).
            assert (AF8 : arm_frame d d8) by (eapply mf_arm_frame; [exact MF8| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
            assert (RCB : 0 <= ZArmsD.rc_okZ rcv <= 2) by (unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
            rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
            destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 1%N d d8 m m8 st8 _ (ZArmsD.rc_okZ rcv) AOK NOK NLE NSK RCB MC8 PSCR8 PRA8 DI8 AF8)
              as (WFC8 & V8' & MEMI8' & SP0' & SPB' & PRIME8 & TK).
            rewrite (MState.ret_pc_even U1_RET_NOTE2) by (unfold U1_RET_NOTE2; cbn; lia).
            eapply (u1_s12 _ rcv m8 FR8 fc8); [exact RCR|].
            eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) _ FR8 fc8 WFC8 m8 1 (ZArmsD.rc_okZ rcv));
              [lia| exact RCB| exact V8'| exact PRIME8| exact MEMI8'|].
            eapply TK. exact FRM8.
          * (* ===== rc = Z_OK, dlen' <= 16384: report "  out", keep(K_ZBUF, sc_out, dlen'), DSL_OK ===== *)
            intros R0 DLE. subst rcv.
            destruct ((0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
            2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND.
                change (Z.of_N SC_OUT) with 16384 in CND. clear - CND DLE. lia. }
            apply evt_done. unfold U1_OUT.
            apply implMD_bind_assoc17.
            subst dlen'.
            assert (OLR : 0 <= zlength out <= 16384) by (clear - DLR6 DLR; lia).
            eapply implMD_bind.
            { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d7 st7 m7 _ _ out AddrU.a_target_run_20 (A2 + 16) 0 []).
              - exact AOK.
              - exact MC7.
              - apply rw_cells_nil17; clear - AAB AB47 CE AL ALO; lia.
              - cbn; lia.
              - exact A16.
              - unfold P_vnote.P_VNOTE_DEPTH; clear - ALO; lia.
              - vm_compute; reflexivity.
              - cbn; lia.
              - clear; lia.
              - exact OB.
              - exact OUTB7.
              - clear - G1; lia.
              - clear - G1 G4 G5 AH OLR; zlen; lia.
              - exact OB7.
              - exact FRM7. }
            cbv beta. intros [] d8 st8 ms8 PO8.
            destruct PO8 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR8 & fc8 & m8 & -> & FRM8
                             & Ed8 & MC8 & FRc8 & PR8 & MU8 & WM8).
            cbn [snd] in Ed8. cbn [snd] in MC8.
            rewrite (MState.ret_pc_even U1_RET_REP) by (unfold U1_RET_REP; cbn; lia).
            lazymatch type of Ed8 with _ = vnote_d true ?l d7 => set (ln2 := l) in * end.
            assert (LL2 : zlength ln2 <= 239) by (subst ln2; zlen; rewrite length_firstn; clear; lia).
            pose proof (vnote_d_pcfeO true ln2 d7) as (P8 & F8 & O8). rewrite <- Ed8 in P8, F8, O8.
            assert (DI8 : dinv d8) by (rewrite Ed8; apply vnote_d_dinv; [exact LL2| exact OB7| exact DI7]).
            assert (MF78 : mf 1 d7 d8) by (rewrite Ed8; apply vnote_d_mf; [exact LL2| rewrite P7, F7, E6pc, E6fe; exact PC5]).
            assert (PR08 : presP F (W2u F) m m8) by (eapply presP_trans; [exact PR07| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR8]]).
            assert (DL8 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 (zlength out))]).
            { eapply rw_cells_transport; [exact DL7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (SH28 : rw_cells psegs m8 (ac_sp F + 272) [CB 232 h2]).
            { eapply rw_cells_transport; [exact SH27| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (LOC8 : rw_cells psegs m8 (ac_sp F + 1152) [CB 56 loc]).
            { eapply rw_cells_transport; [exact LOC7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (SOU8 : rw_cells psegs m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
            { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (OUTB8 : bytes_at psegs m8 (A2 + 16) (to_bytes out)).
            { eapply bytes_at_transport; [exact OUTB7| exact MU8|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
              clear - G1 G4 G5 CE AL ALO OLR. lia. }
            pose proof MC8 as (LA8 & LBL8 & errv8 & V8 & REL8 & WF8 & BAND8 & CH8 & SCR8 & HP8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38
                               & ERR8 & UP8 & UR8 & MEMI8 & ST8 & AUX8).
            (* ==== + 0x23a8: keep(V, K_ZBUF, sc_out, dlen') ==== *)
            apply implM_prefix'. unfold wz.
            eapply (u1_s11 _ (ac_sp F) (zlength out) (A2 + 16) m8 FR8 fc8);
              [clear - CE AL AH ALO; lia| clear - AAB AB47; lia| clear - OLR; lia| clear - G1 G4 AH; lia| exact MEMI8| exact DL8| exact SOU8|].
            apply evt_done. unfold U1_RET_KEEP.
            (* sc_out's block at m8 *)
            pose proof SCR8 as (_ & _ & _ & _ & LA0'' & pp1 & pp2 & pp3 & pp4 & A1'' & A2'' & A3'' & A4'' & _ & _ & _ & ELA8 & SCC8 & _ & _ & _).
            pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8) as [_ SCC8r]. cbn [cells_size csize Nat.add] in SCC8r.
            pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8r) as [SO8' _].
            replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO8' by lia.
            assert (IN2L8 : In (pp2, A2'', 16400) (ac_lb F ++ LA8 ++ LBL8))
              by (apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8 IN2L8) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
            assert (EA2 : A2'' = A2).
            { pose proof (rw_cells_C8_lit_eq _ _ _ _ SO8' SOU8 ltac:(clear - X1 X4 AH; lia) ltac:(clear - G1 G4 AH; lia)) as E. clear - E. lia. }
            subst A2''. clear X5.
            eapply implMD_bind.
            { eapply (KEEP F d8 st8 m8 _ LA8 LBL8 errv8 K_ZBUF out (A2 + 16) (pp2, A2, 16400)).
              all: first [ exact AOK | exact V8 | exact REL8 | exact WF8 | exact BAND8 | exact CH8 | exact SCR8 | exact HP8 | exact LR8 | exact AEF8
                         | exact SO8 | exact PAY8 | exact CFG8 | exact IB18 | exact IB28 | exact IB38 | exact ERR8 | exact UP8 | exact UR8 | exact MEMI8
                         | exact AUX8 | exact ST8 | exact DI8 | exact OB | exact OUTB8 | exact FRM8 | idtac ].
              all: try (rewrite P8, F8, P7, F7, E6pc, E6fe; exact PC5).
              all: try (right; reflexivity).
              all: try (clear - OLR; lia).
              all: try (apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst).
              all: try (cbn [blk_addr fst snd]; lia).
              all: try (cbn [blk_addr blk_size fst snd]; clear - OLR; zlen; lia).
              all: try (vm_compute; reflexivity).
              all: match goal with |- ?G => idtac "KEEP-LEFT:" G end. }
            cbv beta. intros [] d9 st9 ms9 PO9.
            destruct PO9 as (ra9 & u0'' & u1'' & u2'' & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3'' & u4'' & u5'' & u6'' & FR9 & fc9 & m9 & c9 & -> & FRM9
                             & MC9 & PR9 & DI9 & MF9 & _).
            cbn [snd] in MC9, DI9, MF9.
            apply implMD_ret. apply evt_done. cbn [fst snd].
            assert (PR09 : presP F (W2u F) m m9) by (eapply presP_trans; [exact PR08| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR9]]).
            assert (DL8' : rw_cells psegs m8 (ac_sp F + P_S_OFF) [C8 (Z_to_bv 64 (zlength out))]) by (unfold P_S_OFF; exact DL8).
            assert (SH28' : rw_cells psegs m8 (ac_sp F + P_S_OFF + 8) [CB 232 h2])
              by (unfold P_S_OFF; replace (ac_sp F + 264 + 8) with (ac_sp F + 272) by lia; exact SH28).
            destruct (hn_band_of_partsU F m8 (Z_to_bv 64 (zlength out)) h2 DL8' SH28') as [hl8 HN8].
            assert (HN9 : rw_cells psegs m9 (ac_sp F + P_S_OFF) [CB 240 hl8]).
            { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact HN8| exact PR9| unfold P_S_OFF; lia| cbn; unfold P_S_OFF; lia|].
              intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF in *. cbn in Ha. lia. }
            assert (LC9 : rw_cells psegs m9 (ac_sp F + P_LOCALS_OFF) [CB 56 loc]).
            { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [unfold P_LOCALS_OFF; exact LOC8| exact PR9| unfold P_LOCALS_OFF; lia| cbn; unfold P_LOCALS_OFF; lia|].
              intros a Ha X. unfold winVP, P_V_OFF, P_LOCALS_OFF in *. cbn in Ha. lia. }
            assert (SC3_9 : rw_cells psegs m9 (ac_sp F + 144) [CB 8 sc3]).
            { assert (S3 : rw_cells psegs m3 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact SB2| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]).
              assert (S5 : rw_cells psegs m5 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S3| exact MU35| exact WM35| unfold u1_midW; cbn; clear - ALO; lia]).
              assert (S6 : rw_cells psegs m6 (ac_sp F + 144) [CB 8 sc3]).
              { eapply rpres_rw_cells; [exact PR6| exact S5| left; clear - ALO; lia|].
                cbn. zcx_outC; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia. }
              assert (S7 : rw_cells psegs m7 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]).
              assert (S8 : rw_cells psegs m8 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]).
              eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact S8| exact PR9| lia| cbn; lia|].
              intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
            pose proof (pscratch_W2u F m m9 scr sc2 AOK SB0 SB1 PR09 (ex_intro _ sc3 SC3_9) (ex_intro _ hl8 HN9) (ex_intro _ loc LC9)) as PSCR9.
            assert (PRA9 : presP F (winArmP F) m m9) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR09]).
            assert (MF79 : mf 1 d7 d9) by (replace 1 with (1 + 0) by reflexivity; eapply mf_trans; [exact MF78| exact MF9| lia| lia]).
            assert (MF09 : mf 7 d d9) by (replace 7 with (6 + 1) by reflexivity; eapply mf_trans; [exact MF7| exact MF79| lia| lia]).
            assert (AF9 : arm_frame d d9) by (eapply mf_arm_frame; [exact MF09| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
            assert (RCB0 : 0 <= ZArmsD.rc_okZ 0 <= 2) by (unfold ZArmsD.rc_okZ, Z_OK, DSL_OK; cbn; lia).
            rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
            destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 1%N d d9 m m9 st9 c9 (ZArmsD.rc_okZ 0) AOK NOK NLE NSK RCB0 MC9 PSCR9 PRA9 DI9 AF9)
              as (WFC9 & V9' & MEMI9' & SP0' & SPB' & PRIME9 & TK).
            rewrite (MState.ret_pc_even U1_RET_KEEP) by (unfold U1_RET_KEEP; cbn; lia).
            eapply (u1_s12k _ 0 m9 FR9 fc9); [lia|].
            eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c9 FR9 fc9 WFC9 m9 1 (ZArmsD.rc_okZ 0));
              [lia| exact RCB0| exact V9'| exact PRIME9| exact MEMI9'|].
            eapply TK. exact FRM9.
  Qed.

  (*      step 4: the compress (flag clear) branch of compress_U as its own lemma (statement = the local context at the
     branch bullet, from a Show dump by                 ; AL AH ALO B5 G5 B5' G5' re-derived below) *)
  Lemma u1_c1_br :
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
      forall (SB1 : rw_cells psegs m (ac_sp F + 64) [CB 32 sc2]),
      forall (sc3 : list byte),
      forall (SB2 : rw_cells psegs m (ac_sp F + 144) [CB 8 sc3]),
      forall (hl : list byte),
      forall (SB3 : rw_cells psegs m (ac_sp F + P_S_OFF) [CB 240 hl]),
      forall (loc : list byte),
      forall (SB4 : rw_cells psegs m (ac_sp F + P_LOCALS_OFF) [CB 56 loc]),
      forall (DI : dinv d),
      forall (ROOM : arm_room d),
      forall (NOK : d_n_ok d < d_budget d),
      forall (NLE : d_n_liberr d < d_budget d),
      forall (NSK : d_n_skip d < d_budget d),
      forall (NB0 : d_nbits d = 0),
      forall (FRM : frm0 fc),
      forall (LA LBL : list block),
      forall (errv : word),
      forall (V : VATU m (ac_sp F + P_V_OFF) c),
      forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
      forall (WF : vm_wf d),
      forall (BAND : PCONSTS_any F m),
      forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
      forall (SCR : scratch_ok m d LA),
      forall (HP : RHEAP st (ac_lb F ++ LA ++ LBL) m),
      forall (LR : librep m d (pws c) LA LBL),
      forall (ALLOCINJ : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d),
      forall (SO : stdout_file m (ps_so st)),
      let P : list byte := to_bytes (d_prog d) in
      forall (PAY : bytes_at psegs m (ac_pay F) P),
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
      forall (AAB : ac_sp F + 1312 <= ac_ab F),
      forall (AB47 : ac_ab F <= 2 ^ 47),
      forall (INB : In (ac_buf F) (ac_lb F)),
      forall (WFC : vmc_wf c),
      forall (PRE : u8_pre (ac_sp F + P_V_OFF) c P),
      forall (PPOS : 0 < ac_pay F),
      forall (PTOP : ac_pay F + zlength (d_prog d) <= ATOP),
      forall (RM1 : d_pc d <= d_fe d),
      forall (RM2 : d_alloc_n d + 64 < 2 ^ 31),
      forall (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62),
      forall (T1 : zt_in_ok (d_t d) = true),
      forall (T2 : zt_out_ok (d_t d) = true),
      forall (T3 : zt_dict_ok (d_t d) = true),
      forall (T4 : zt_win_ok (d_t d) = true),
      forall (LA0 : list block),
      forall (p1 p2 p3 p4 : bptr),
      forall (A1 A2 A3 A4 : Z),
      forall (j1 j2 j3 : list byte),
      forall (ELA : LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
      forall (SCC : rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]),
      forall (J1 : rw_cells psegs m (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1]),
      forall (J2 : rw_cells psegs m (A2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) j2]),
      forall (J3 : rw_cells psegs m (A3 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3]),
      forall (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)),
      forall (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)),
      forall (B1 : 0 < A1),
      forall (B2 : A1 mod 16 = 0),
      forall (B3 : 0 <= 8208),
      forall (B4 : A1 + 8208 <= ATOP),
      forall (G1 : 0 < A2),
      forall (G2 : A2 mod 16 = 0),
      forall (G3 : 0 <= 16400),
      forall (G4 : A2 + 16400 <= ATOP),
      forall (SI0 : rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
      forall (SO0 : rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
      forall (inb : list Z),
      forall (d3 : DS),
      forall (y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
      forall (m3 : mem),
      forall (c3 : vmc),
      forall (MC3 : MINVC F d3 st m3 c3),
      forall (EH3 : mv_h c3 = mv_h c),
      forall (EA3 : mv_arena c3 = mv_arena c),
      forall (K03 : PA_model.dkeep d d3),
      forall (MF03 : mf 0 d d3),
      forall (DI3 : dinv d3),
      let n : Z := zlength inb in
      forall (ILEN : n <= 8192),
      forall (IBY : Forall (λ b : Z, 0 <= b < 256) inb),
      forall (SRCB3 : bytes_at psegs m3 (A1 + 16) (to_bytes inb)),
      forall (MU3 : munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + P_V_OFF + 168, ac_sp F + P_V_OFF + 176); (A1 + 16, A1 + 16 + 8192); (ac_sp F - 96, ac_sp F)] m m3),
      forall (WM3 : wmono psegs m m3),
      forall (PR03 : presP F (winVP F) m m3),
      forall (NR : 0 <= n <= 8192),
      forall (J3P : d_prog d3 = d_prog d),
      forall (J3C : d_cfg d3 = d_cfg d),
      forall (J3F : d_fe d3 = d_fe d),
      forall (J3H : d_h d3 = d_h d),
      forall (J3T : d_t d3 = d_t d),
      forall (J3A : d_arena d3 = d_arena d),
      forall (J3B : d_blocks d3 = d_blocks d),
      forall (J3S : d_sched32 d3 = d_sched32 d),
      forall (J3N : d_alloc_n d3 = d_alloc_n d),
      forall (J3OB : d_out_bytes d3 = d_out_bytes d),
      forall (J3OW : d_out_written d3 = d_out_written d),
      forall (J3DG : d_digest d3 = d_digest d),
      forall (J3TE : d_terse d3 = d_terse d),
      forall (LA3 LBL3 : list block),
      forall (errv3 : word),
      forall (V3 : VATU m3 (ac_sp F + P_V_OFF) c3),
      forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
      forall (WF3 : vm_wf d3),
      forall (BAND3 : PCONSTS_any F m3),
      forall (CH3 : arena_chain psegs m3 (mv_arena c3) (d_arena d3) LA3),
      forall (SCR3 : scratch_ok m3 d3 LA3),
      forall (HP3 : RHEAP st (ac_lb F ++ LA3 ++ LBL3) m3),
      forall (LR3 : librep m3 d3 (pws c3) LA3 LBL3),
      forall (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 d3),
      forall (SO3 : stdout_file m3 (ps_so st)),
      forall (PAY3 : bytes_at psegs m3 (ac_pay F) (to_bytes (d_prog d3))),
      forall (CFG3 : bytes_at psegs m3 (ac_cfg F) (to_bytes (d_cfg d3))),
      forall (IB13 : blk_addr (ac_buf F) <= ac_cfg F),
      forall (IB23 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F),
      forall (IB33 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
      forall (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3]),
      forall (UP3 : stdout_ptr_cells m3),
      forall (UR3 : prelro_cells0 m3),
      forall (MEMI3 : mem_inv psegs m3),
      forall (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)),
      forall (AUX3 : rauxv_ok m3 (ac_ab F)),
      forall (WFC3 : vmc_wf c3),
      forall (PRE3 : u8_pre (ac_sp F + P_V_OFF) c3 (to_bytes (d_prog d3))),
      forall (PTOP3 : ac_pay F + zlength (d_prog d3) <= ATOP),
      forall (F31 : mv_prog c3 = ac_pay F),
      forall (F32 : mv_prog_len c3 = zlength (d_prog d3)),
      forall (F33 : mv_pc c3 = d_pc d3),
      forall (F34 : mv_op_off c3 = d_op_off d3),
      forall (F35 : mv_frame_end c3 = d_fe d3),
      forall (F3rest : mv_cfg c3 = ac_cfg F ∧ mv_cfg_len c3 = zlength (d_cfg d3) ∧ mv_repeats c3 = d_repeats d3 ∧ mv_terse c3 = zb (d_terse d3) ∧ mv_step_max c3 = d_step_max d3 ∧ mv_budget c3 = d_budget d3 ∧ mv_steps c3 = d_steps d3 ∧ mv_n_ok c3 = d_n_ok d3 ∧ mv_n_liberr c3 = d_n_liberr d3 ∧ mv_n_skip c3 = d_n_skip d3 ∧ mv_saw_liberr c3 = zb (d_saw_liberr d3) ∧ mv_last_rc c3 = d_last_rc d3 ∧ mv_n_chk c3 = d_n_chk d3 ∧ mv_n_fail c3 = d_n_fail d3 ∧ mv_failed c3 = zb (d_failed d3) ∧ mv_alloc_base c3 = d_alloc_base d3 ∧ mv_out_bytes c3 = d_out_bytes d3 ∧ mv_out_written c3 = d_out_written d3 ∧ mv_digest c3 = d_digest d3 ∧ mv_rng c3 = d_rng d3 ∧ mv_live c3 = d_live d3 ∧ hs_rel hp (d_h d3) (mv_h c3) ∧ mv_bits c3 = d_bits d3 ∧ mv_nbits c3 = d_nbits d3),
      forall (PB3 : u8ro psegs m3 (mv_prog c3) P),
      forall (PRE3' : u8_pre (ac_sp F + 504) c3 P),
      forall (PC3 : d_pc d3 <= d_fe d3),
      forall (FOK3 : flag_ok c3),
      forall (PCLE3 : mv_pc c3 <= mv_frame_end c3),
      let h0 : list byte := firstn 8 hl in
      let h2 : list byte := firstn 232 (skipn 8 hl) in
      let w264 : Z := zjunk (firstn 8 h0) in
      forall (DLW : rw_cells psegs m (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
      forall (SH2 : rw_cells psegs m (ac_sp F + 272) [CB 232 h2]),
      forall (DLW3 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
      forall (LOC3 : rw_cells psegs m3 (ac_sp F + 1152) [CB 56 loc]),
      forall (SIN3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
      forall (SOU3 : rw_cells psegs m3 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
      forall (T13 : zt_in_ok (d_t d3) = true),
      forall (T23 : zt_out_ok (d_t d3) = true),
      forall (T33 : zt_dict_ok (d_t d3) = true),
      forall (T43 : zt_win_ok (d_t d3) = true),
      forall (LA03 : list block),
      forall (p1' p2' p3' p4' : bptr),
      forall (A3' A4' : Z),
      forall (j1' j2' j3' : list byte),
      forall (J13 : rw_cells psegs m3 (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1']),
      forall (J23 : rw_cells psegs m3 (A2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) j2']),
      forall (ELA3 : LA3 = LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)]),
      forall (SCC3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]),
      forall (J33 : rw_cells psegs m3 (A3' + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3']),
      forall (IN1L3 : In (p1', A1, 8208) (ac_lb F ++ LA3 ++ LBL3)),
      forall (IN2L3 : In (p2', A2, 16400) (ac_lb F ++ LA3 ++ LBL3)),
      forall (B2' : A1 mod 16 = 0),
      forall (B1' : 0 < A1),
      forall (B3' : 0 <= 8208),
      forall (B4' : A1 + 8208 <= ATOP),
      forall (G2' : A2 mod 16 = 0),
      forall (G1' : 0 < A2),
      forall (G3' : 0 <= 16400),
      forall (G4' : A2 + 16400 <= ATOP),
      forall (D12 : A2 + 16400 <= A1 ∨ A1 + 8208 <= A2),
      forall (f1 : bool),
      forall (df1 : DS),
      forall (EF4 : flagD d3 = (f1, df1)),
      forall (KF4 : Z.b2z f1 = flag_val c3 P),
      let cf1 : vmc := flag_vmc c3 P in
      forall (RELf : vm_rel hp (ac_pay F) (ac_cfg F) df1 cf1),
      forall (WFf : vm_wf df1),
      forall (K3f : PA_model.dkeep d3 df1),
      forall (MF3f : mf 0 d3 df1),
      forall (DIf : dinv df1),
      forall (PCf : d_pc df1 <= d_fe df1),
      forall (PREf : u8_pre (ac_sp F + 504) cf1 P),
      forall (FOKf : flag_ok cf1),
      forall (dl : Z),
      forall (d4 : DS),
      forall (c4 : vmc),
      forall (m4 : mem),
      forall (z1' z10' z11' z12' z13' : word),
      forall (DLR : 0 <= dl <= 16384),
      forall (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4),
      forall (WF4 : vm_wf d4),
      forall (K34 : dkeep d3 d4),
      forall (MF34 : mf 0 d3 d4),
      forall (DI4 : dinv d4),
      forall (V4 : VATU m4 (ac_sp F + 504) c4),
      forall (PB4 : u8ro psegs m4 (mv_prog c3) P),
      forall (MI4 : mem_inv psegs m4),
      forall (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)),
      forall (MU34 : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 504 + 576, ac_sp F + 504 + 584); (ac_sp F - 16, ac_sp F)] m3 m4),
      forall (WM34 : wmono psegs m3 m4),
      forall (PRE4 : u8_pre (ac_sp F + 504) c4 P),
      forall (FOK4 : flag_ok c4),
      forall (EPG4 : mv_prog c4 = mv_prog c3),
      forall (EPL4 : mv_prog_len c4 = mv_prog_len c3),
      forall (EAR4 : mv_arena c4 = mv_arena c3),
      forall (EHV4 : mv_h c4 = mv_h c3),
      forall (PC4 : d_pc d4 <= d_fe d4),
      forall (K4P : d_prog d4 = d_prog d3),
      forall (bch : Z),
      forall (d4c : DS),
      forall (EU8 : u8D d4 = (bch, d4c)),
      forall (UBV : bch = u8_val c4 P),
      let c4c : vmc := set_pc c4 (u8_pc c4) in
      forall (REL4c : vm_rel hp (ac_pay F) (ac_cfg F) d4c c4c),
      forall (WF4c : vm_wf d4c),
      forall (K44c : dkeep d4 d4c),
      forall (PS4c : prstep d4 d4c),
      let lv : N := (Z.to_N bch mod 11)%N in
      forall (BCH : 0 <= bch < 256),
      forall (ELV : -1 + Z.of_N lv = lvl11 (u8_val c4 P)),
      forall (MF44c : mf 0 d4 d4c),
      forall (DI4c : dinv d4c),
      forall (PC4c : d_pc d4c <= d_fe d4c),
      forall (K4cP : d_prog d4c = d_prog d4),
      forall (f2 : bool),
      forall (d5 : DS),
      forall (EF5 : flagD d4c = (f2, d5)),
      forall (KF5 : Z.b2z f2 = flag_val c4c P),
      let c5 : vmc := flag_vmc c4c P in
      forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5),
      forall (WF5 : vm_wf d5),
      forall (K4c5 : PA_model.dkeep d4c d5),
      forall (MF4c5 : mf 0 d4c d5),
      forall (DI5 : dinv d5),
      forall (K45 : dkeep d4 d5),
      forall (MF45 : mf 0 d4 d5),
      forall (DLW4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
      forall (SIN4 : rw_cells psegs m4 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
      forall (SOU4 : rw_cells psegs m4 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
      ∀ m' : mem, flag_val (set_pc c4 (u8_pc c4)) P = 0 → VATU m' (ac_sp F + 504) (flag_vmc (set_pc c4 (u8_pc c4)) P) → u8ro psegs m' (mv_prog c4) P → mem_inv psegs m' → stk psegs m' (ac_lo F) (ac_sp F) → rw_cells psegs m' (ac_sp F + 264) [C8 (Z_to_bv 64 dl)] → rw_cells psegs m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))] → rw_cells psegs m' (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))] → munch (u1_midW (ac_sp F)) m4 m' → wmono psegs m4 m' → evt psegs (λ ms' : machine_state, implM psegs ((' (rc0, out, dlen') <- ZHooksD.zliftD raw_malloc raw_free ZHooksD.req_zc ZHooksD.G0 (λ hk : zhooks ZHooksD.zghost, if f2 then Deflate.compress2_m hk dl inb (-1 + Z.of_N lv) else Deflate.compress_m hk dl inb);; znote ps_so set_so_ps (s (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false true true false true true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))))) ++ sdecZ (if f2 then -1 + Z.of_N lv else Z_DEFAULT_COMPRESSION) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ udecZ n ++ nl);;; (if (rc0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT) then zreport ps_so set_so_ps (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) String.EmptyString)))))) rc0 out;;; ZArmsD.keepD raw_malloc raw_free K_ZBUF out else znote ps_so set_so_ps (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ rc0 ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))) ++ udecZ dlen' ++ nl));;; ret (ZArmsD.rc_okZ rc0)) d5) st (λ (r : Z * DS) (st' : PState) (ms'0 : machine_state), implM psegs (accountD (Z.of_N 1) r.1 r.2) st' (arm_postP librep hp F 1 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'0) ms') (MS (mkR (Z_to_bv 64 U1_RET_C) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 n) (Z_to_bv 64 (u8_val c4 P)) (Z_to_bv 64 (A2 + 16)) (Z_to_bv 64 (ac_sp F + 264)) (Z_to_bv 64 (A1 + 16)) (Z_to_bv 64 n) z14 z15 z16 z17 s2 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 (Z.of_N 1)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 2) (Z_to_bv 64 1) z28 z29 z30 z31) FR (Z_to_bv 64 AddrU.f_compress) fc None m' (seg_rom psegs)).
  Proof.
    intros F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 FR fc m AOK c MI scr SB0 sc2 SB1 sc3 SB2 hl SB3 loc SB4 DI ROOM NOK NLE NSK NB0 FRM LA LBL errv V REL WF BAND CH SCR HP LR ALLOCINJ SO P PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX A16 CE AAB AB47 INB WFC PRE PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCC J1 J2 J3 IN1L IN2L B1 B2 B3 B4 G1 G2 G3 G4 SI0 SO0 inb d3 y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 m3 c3 MC3 EH3 EA3 K03 MF03 DI3 n ILEN IBY SRCB3 MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 errv3 V3 REL3 WF3 BAND3 CH3 SCR3 HP3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 MEMI3 ST3 AUX3 WFC3 PRE3 PTOP3 F31 F32 F33 F34 F35 F3rest PB3 PRE3' PC3 FOK3 PCLE3 h0 h2 w264 DLW SH2 DLW3 LOC3 SIN3 SOU3 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 J23 ELA3 SCC3 J33 IN1L3 IN2L3 B2' B1' B3' B4' G2' G1' G3' G4' D12 f1 df1 EF4 KF4 cf1 RELf WFf K3f MF3f DIf PCf PREf FOKf dl d4 c4 m4 z1' z10' z11' z12' z13' DLR REL4 WF4 K34 MF34 DI4 V4 PB4 MI4 ST4 MU34 WM34 PRE4 FOK4 EPG4 EPL4 EAR4 EHV4 PC4 K4P bch d4c EU8 UBV c4c REL4c WF4c K44c PS4c lv BCH ELV MF44c DI4c PC4c K4cP f2 d5 EF5 KF5 c5 REL5 WF5 K4c5 MF4c5 DI5 K45 MF45 DLW4 SIN4 SOU4.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (_ & _ & ALO & _ & _ & _). unfold P_TR_FRAME, ARM_STACK_P in ALO.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (_ & _ & _ & _ & B5). cbn in B5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (_ & _ & _ & _ & G5). cbn in G5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN1L3) as (_ & _ & _ & _ & B5'). cbn in B5'.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN2L3) as (_ & _ & _ & _ & G5'). cbn in G5'.
          intros m5 FV0 V5 PB5 MI5 ST5 DLW5 SIN5 SOU5 MU45 WM45.
          assert (TW0 : f2 = false) by (rewrite FV0 in KF5; destruct f2; [cbv [Z.b2z] in KF5; discriminate KF5| reflexivity]).
          subst f2. cbv beta iota.
          apply evt_done.
          assert (K35 : dkeep d3 d5) by (eapply dkeep_trans; [exact K34| exact K45]).
          pose proof K35 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
          (* the call-time facts, from m3 through the head's and the middle's footprints *)
          assert (IN1 : In (p1', A1, 8208) LA3) by (rewrite ELA3; apply in_or_app; right; inlst).
          assert (MU35 : munch (u1_midW (ac_sp F)) m3 m5).
          { eapply munch_trans; [eapply munch_weaken; [| exact MU34]| exact MU45]. unfold sub_fp, u1_midW. cbn [outside]. intros; lia. }
          assert (WM35 : wmono psegs m3 m5) by (eapply wmono_trans; [exact WM34| exact WM45]).
          assert (WA35 : warm (u1_midW (ac_sp F)) (ac_lo F) (ac_sp F + P_SAVES_OFF) []).
          { unfold u1_midW, P_SAVES_OFF. apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|].
            apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|]. apply warm_nil. }
          assert (SI0' : scr_ivs LA3 []) by (intros iv []).
          pose proof (RHEAP_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35) as HP5.
          pose proof (allocinj_cells_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 d3 AEF3) as AEF5.
          pose proof (errno_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 errv3 ERR3) as ERR5.
          pose proof (rauxv_ok_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 (ac_ab F) ltac:(unfold P_SAVES_OFF; lia) AUX3) as AUX5.
          pose proof (prelro_cells0_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 UR3) as UR5.
          assert (SRC5 : bytes_at psegs m5 (A1 + 16) (to_bytes inb)).
          { eapply bytes_at_transport; [exact SRCB3| exact MU35|]. unfold u1_midW. rewrite to_bytes_length. cbn. zlen.
            clear - B1 B4 CE ALO AL AH ILEN. lia. }
          assert (DST5 : rw_cells psegs m5 (A2 + 16) [CB 16384 j2']).
          { eapply rw_cells_transport; [exact J23| exact MU35| exact WM35|]. rewrite cs16384U. unfold u1_midW. cbn.
            clear - G1 G4 CE ALO AL AH. lia. }
          assert (AEF5' : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m5 d5) by (unfold allocinj_cells in *; rewrite E5C, E5S, E5N; exact AEF5).
          (* the destination: sc_out's first dl bytes *)
          pose proof (e16384U dl ltac:(clear - DLR; lia)) as E16384.
          pose proof (rw_cells_split_CB psegs m5 (A2 + 16) [] 16384 j2' [] [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] DST5 E16384) as DSTs.
          cbn [mk_CB_cells app] in DSTs.
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) DSTs) as [DSTlo DSThi]. clear DSTs.
          pose proof (vw_alloc_n _ WF5) as ALN5.
          (* ==== the library call (compress_stmtU, callee level, sp = SPF, &dlen = SPF + 264) ==== *)
          eapply implMD_bind.
          { eapply ((zc_compress ZC) d5 st (ac_lb F ++ LA3 ++ LBL3) m5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (ac_lo F) (ac_ab F)
                      (A2 + 16) (ac_sp F + 264) (A1 + 16) dl inb (firstn (Z.to_nat dl) j2') errv3);
              rewrite ?unsigned_lit by (clear - CE AL ALO AAB AB47; lia);
              first [ exact UR5 | exact HP5 | exact AEF5' | exact ERR5 | exact AUX5 | exact MI5 | exact ST5 | exact CE | exact FRM | exact SRC5 | exact IBY
                    | exact DSTlo | exact DLW5 | exact (vw_sched32 _ WF5) | exact (vw_cfg _ WF5) | reflexivity | idtac ].
            all: try (unfold ZC_STACK_U; clear - ALO; lia).
            all: try (clear - AAB AB47; lia).
            all: try (clear - A16; Z.div_mod_to_equations; lia).
            all: try (rewrite E5N, J3N; unfold ZC_TICKS; clear - ALN5 E5N J3N RM2; lia).
            all: try (clear - NR; lia). all: try (clear - B1; lia). all: try (clear - DLR; lia). all: try (clear - G1; lia).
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
            all: match goal with |- ?G => idtac "ZSIDE-LEFT:" G end. }
          cbv beta. intros [[rcv out] dlen'] d6 st6 ms6 PO. cbv beta iota in PO. unfold zc_post in PO.
          destruct PO as (w0 & w1 & w2 & y1 & y2 & y3 & y4 & y5' & y6' & y7' & w3 & w4 & w5 & w6 & FR6 & fc6 & m6 & errv6 & junk6 & -> & FC6
                          & HP6 & SO6 & ED6 & TK6 & AEF6 & MI6 & ST6 & ERR6 & AUX6 & Answer).
          apply Output.receive in Answer.
          destruct Answer as (OL & OB & DST6 & DLC6 & SLC6 & PR6 & RCR & EDL6 & DLR6 & SLR).
          cbn [Output.length_fact] in EDL6.
          fold (zlength out) in OL, EDL6.
          rewrite ?unsigned_lit in ST6, PR6 by (clear - CE AL ALO AAB AB47; lia).
          (* ---- the D-state after the call: the tick counter only ---- *)
          pose proof (sd_alloc_n_same d5 (d_alloc_n d6)) as X6. rewrite <- ED6 in X6.
          destruct X6 as (E6ar & E6h & E6t & E6bl & E6pg & E6cf & E6pc & E6fe & E6ob & E6te & E6ow & E6sc & E6lv & _).
          assert (W6 : vm_wf d6) by (rewrite ED6; apply sd_alloc_n_wf; [exact WF5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
          assert (R6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c5) by (rewrite ED6; apply sd_alloc_n_rel; exact REL5).
          assert (DI6 : dinv d6) by (rewrite ED6; apply tick_dinv; [exact DI5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
          assert (PC5 : d_pc d5 <= d_fe d5) by exact (mf_pcfe _ _ _ MF45).
          assert (MF6 : mf 5 d d6).
          { replace 5 with (0 + 0 + 0 + 5) by reflexivity.
            eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF34| lia| lia]| exact MF45| lia| lia]|
                              rewrite ED6; apply tick_mf; [exact PC5| unfold ZC_TICKS in TK6; clear - TK6; lia| lia]| lia| lia]. }
          assert (EAR5 : mv_arena c5 = mv_arena c3 /\ mv_h c5 = mv_h c3) by (subst c5 c4c; unfold flag_vmc; vmcbn; split; [exact EAR4| exact EHV4]).
          destruct EAR5 as [EAR5 EHV5].
          set (S2 := [(A2 + 16, A2 + 16400)]).
          assert (TL2 : In (p2', A2, 16400) (scr_tail LA3)).
          { clear - ELA3. unfold scr_tail; rewrite ELA3, length_app; cbn [length]; replace (length LA03 + 4 - 3)%nat with (length LA03 + 1)%nat by lia;
            rewrite skipn_app, skipn_all2 by lia; replace (length LA03 + 1 - length LA03)%nat with 1%nat by lia; inlst. }
          assert (SI2 : scr_ivs LA3 S2) by (intros iv [<-|[]]; exists (p2', A2, 16400); split; [exact TL2| cbn; lia]).
          assert (PR36 : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F + P_SAVES_OFF) (armXS (ac_lo F) (ac_sp F) S2) m3 m6).
          { eapply rpres_trans.
            - eapply (rpres_frameS st _ (ac_lo F) (ac_sp F) S2 (u1_midW (ac_sp F)) m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
              unfold u1_midW, P_SAVES_OFF. repeat constructor; cbn; lia.
            - eapply rpres_weaken; [exact PR6| unfold P_SAVES_OFF; lia| intros b Hb; exact Hb|].
              unfold zcX, armXS, armX, S2, P_SAVES_OFF. intros a [X|[X|[[X0 X]|X]]].
              + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
              + right. clear - X ALO; lia.
              + exfalso. exact (X0 eq_refl).
              + left. right. right. exact X. }
          (* ---- the facts at m6 (the call's writes: sc_out's first dl bytes, the dlen word, the tick counter) ---- *)
          assert (V6 : VAT psegs m6 (ac_sp F + P_V_OFF) c5).
          { unfold VAT in *. unfold P_V_OFF. eapply rpres_rw_cells; [exact PR6| exact V5| left; clear - ALO; lia|].
            rewrite vcells_size. unfold VSIZE. zcx_outC; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
          assert (SCC6 : rw_cells psegs m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
          { assert (SCC5 : rw_cells psegs m5 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
            { eapply rw_cells_transport; [exact SCC3| exact MU35| exact WM35| unfold u1_midW, PDSL_STATICS; cbn; clear - CE AL ALO AH; lia]. }
            eapply rpres_rw_cells; [exact PR6| exact SCC5| right; left; cbn; unfold PDSL_STATICS, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia|].
            cbn. zcx_outC; unfold PDSL_STATICS in *; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia. }
          assert (J16 : rw_cells psegs m6 (A1 + 16) [CB 8192 j1']).
          { assert (J15 : rw_cells psegs m5 (A1 + 16) [CB 8192 j1']).
            { eapply rw_cells_transport; [exact J13| exact MU35| exact WM35|]. rewrite cs8192U. unfold u1_midW. cbn. clear - B1 B4 CE AL ALO AH. lia. }
            eapply rpres_rw_cells; [exact PR6| exact J15| right; right; exists (p1', A1, 8208); split; [exact IN1L3| rewrite cs8192U; cbn; lia]|].
            rewrite cs8192U. zcx_outC; clear - HaZ HXZ D12 B1 B2 B3 B4 B5 G1 G4 CE AL ALO AH DLR; lia. }
          assert (DSThi6 : rw_cells psegs m6 (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat dl) (firstn (Z.to_nat dl) j2')]))
                             [CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))]).
          { eapply rpres_rw_cells; [exact PR6| exact DSThi| right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]|].
            cbn [cells_size csize Nat.add]. zcx_outC; clear - HaZ HXZ DLR G1 G4 G5 CE AL ALO AH; lia. }
          assert (J36 : rw_cells psegs m6 (A3' + 16) [CB 32768 j3']).
          { assert (IN3L3 : In (p3', A3', 32784) (ac_lb F ++ LA3 ++ LBL3))
              by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; inlst).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN3L3) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
            pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND.
            assert (NE32 : blk_id (p3', A3', 32784) <> blk_id (p2', A2, 16400)).
            { rewrite ELA3 in ND.
              replace (LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)])
                with ((LA03 ++ [(p4', A4', 32784); (p3', A3', 32784)]) ++ [(p2', A2, 16400); (p1', A1, 8208)]) in ND
                by (rewrite <- app_assoc; reflexivity).
              rewrite !map_app in ND. pose proof (nodup_mid _ _ _ _ ND) as ND2. rewrite <- !map_app in ND2.
              exact (nodup_map_split blk_id _ _ _ _ ND2 ltac:(apply in_or_app; right; right; left; reflexivity) (or_introl eq_refl)). }
            pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP3 IN3L3 IN2L3 NE32) as D23. cbn in D23.
            assert (J35 : rw_cells psegs m5 (A3' + 16) [CB 32768 j3']).
            { eapply rw_cells_transport; [exact J33| exact MU35| exact WM35|]. rewrite cs32768U. unfold u1_midW. cbn. clear - Y1 Y4 CE AL ALO AH. lia. }
            eapply rpres_rw_cells; [exact PR6| exact J35| right; right; exists (p3', A3', 32784); split; [exact IN3L3| rewrite cs32768U; cbn; lia]|].
            rewrite cs32768U. zcx_outC; clear - HaZ HXZ D23 DLR Y1 Y4 Y5 G1 G4 CE AL ALO AH; lia. }
          assert (SCR6 : scratch_ok m6 d6 LA3).
          { unfold scratch_ok. rewrite E6t, E5T. split; [exact T13|]. split; [exact T23|]. split; [exact T33|]. split; [exact T43|].
            exists LA03, p1', p2', p3', p4', A1, A2, A3', A4', j1', (to_bytes out ++ junk6 ++ firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2')), j3'.
            split; [exact ELA3|]. split; [exact SCC6|]. split; [exact J16|].
            split; [| exact J36].
            cbn [cells_size csize Nat.add] in DSThi6. rewrite Nat.add_0_r in DSThi6.
            assert (DST6' : rw_cells psegs m6 (A2 + 16) ([] ++ [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk6;
                                                                CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))] ++ [])).
            { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_; _] _)). split; [exact DST6|]. cbn [cells_size csize Nat.add].
              replace (A2 + 16 + Z.of_nat (length out + (Z.to_nat (dl - zlength out) + 0))) with (A2 + 16 + Z.of_nat (Z.to_nat dl))
                by (zlen; clear - OL OB DLR; lia).
              exact DSThi6. }
            cbn [app] in DST6'.
            (* the 16384-byte merge in a closed lemma (sc_out_merge): no 16384-sized cast in this proof term *)
            exact (sc_out_merge m6 (A2 + 16) out dl junk6 _ ltac:(clear - OL OB DLR; zlen; lia) ltac:(clear - DLR; lia) DST6'). }
          assert (BAND6 : PCONSTS_any F m6).
          { pose proof (pconsts_transport F m3 m5 (u1_midW (ac_sp F)) BAND3 MU35 WM35
                          ltac:(unfold u1_midW, P_BANDC_OFF; cbn; lia) ltac:(unfold u1_midW, P_BAND_OFF; cbn; lia)
                          ltac:(unfold u1_midW, P_BANDB_OFF; cbn; lia)) as BAND5.
            eapply (pconsts_rpresO F _ (ac_sp F) _ m5 m6 BAND5 PR6); [unfold P_BANDC_OFF; lia| | |];
              unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; zcx_outC; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
          assert (MC6 : MINVC F d6 st6 m6 c5).
          { eapply (minvc_close_libS librep hp LR_FRAME_S LR_VM F d3 d6 st st6 m3 m6 S2 c3 c5 LA3 LBL3 errv6 (ac_sp F + P_SAVES_OFF));
              first [ exact V3 | exact REL3 | exact WF3 | exact CH3 | exact HP3 | exact LR3 | exact PAY3 | exact CFG3 | exact IB13 | exact IB23 | exact IB33
                    | exact UP3 | exact UR3 | exact SO3 | exact AOK | exact PR36 | exact SI2 | exact MI6 | exact ST6 | exact SO6 | exact HP6 | exact AEF6
                    | exact ERR6 | exact AUX6 | exact SCR6 | exact V6 | exact R6 | exact W6 | exact EAR5 | exact EHV5 | exact BAND6
                    | (rewrite E6ar; exact E5A) | (rewrite E6h; exact E5H) | (rewrite E6t; exact E5T) | (rewrite E6bl; exact E5B)
                    | (rewrite E6pg; exact E5P) | (rewrite E6cf; exact E5C) ]. }
          (* ---- the window from m to m6: the stage (V), the head's and middle's footprints, the call ---- *)
          assert (PR3W : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (armXW F S2) m3 m6).
          { eapply rpres_trans.
            - eapply (rpres_of_munch st _ (ac_sp F) (ac_lo F) _ (u1_midW (ac_sp F)) m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
              unfold u1_midW, armXW, P_S_OFF, P_V_OFF.
              repeat (apply Forall_cons; [left; cbn; intros aZ HaZ; unfold armX;
                clear - HaZ ALO; first [left; left; right; lia | left; left; left; lia | right; left; lia | right; right; left; lia | right; right; right; lia]|]).
              apply Forall_nil.
            - eapply rpres_weaken; [exact PR6| lia| intros b Hb; exact Hb|].
              unfold zcX, armXW, armX, S2, P_S_OFF, P_V_OFF. intros a [X|[X|[[X0 X]|X]]].
              + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
              + right. right. left. clear - X; lia.
              + exfalso. exact (X0 eq_refl).
              + left. right. right. exact X. }
          assert (PR06 : presP F (W2u F) m m6).
          { eapply presP_trans; [eapply presP_weakenO; [exact (winVP_W2u F)| exact PR03]|].
            exact (presP_armXW F st LA3 LBL3 m3 m6 S2 HP3 AOK PR3W SI2). }
          (* the line band's rest, the locals band, sc_out's statics cell, at m6 *)
          assert (SH26 : rw_cells psegs m6 (ac_sp F + 272) [CB 232 h2]).
          { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outC; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
            eapply rw_cells_transport; [| exact MU35| exact WM35| unfold u1_midW; cbn; lia].
            eapply rw_cells_transport; [exact SH2| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
          assert (LOC6 : rw_cells psegs m6 (ac_sp F + 1152) [CB 56 loc]).
          { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outC; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
            eapply rw_cells_transport; [exact LOC3| exact MU35| exact WM35| unfold u1_midW; cbn; lia]. }
          assert (SOU6 : rw_cells psegs m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
          { pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC6) as [_ X]. cbn [cells_size csize Nat.add] in X.
            pose proof (proj1 (rw_cells_app psegs _ _ [_] _) X) as [Y _]. cbn [cells_size csize Nat.add] in Y.
            replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in Y by lia. exact Y. }
          (* ==== back from the library call: the note's arguments; the note ==== *)
          rewrite (MState.ret_pc_even U1_RET_C) by (unfold U1_RET_C; cbn; lia).
          apply implM_prefix'.
          eapply (u1_s9c _ (ac_sp F) (Z_to_bv 64 n) (Z_to_bv 64 rcv) m6 FR6 fc6).
          apply evt_done.
          assert (OB6 : d_out_bytes d6 + 239 * 2 < 2^63) by (rewrite E6ob, E5OB, J3OB; clear - RM3; lia).
          assert (NR64 : 0 <= n < 2^64) by (clear - NR; lia).
          assert (LVR : -2^31 <= (-1) < 2^31) by lia.
          unfold U1_FMT.
          eapply implMD_bind.
          { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d6 st6 m6 c5 ZF_compress_lvl _ [PA_i (-1); PA_lu n] AddrU.a_target_run_69 [] []).
            - exact AOK.
            - exact MC6.
            - apply rw_cells_nil17; clear - AAB AB47 CE AL ALO; lia.
            - cbn; lia.
            - exact A16.
            - unfold P_vnote.P_VNOTE_DEPTH; clear - ALO; lia.
            - cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia.
            - vm_compute; reflexivity.
            - cbn [args_static_r2 arg_static_r2 app]; split; [li17 LVR|]; split; [luU NR64| exact I].
            - unfold nl; apply (zline_compress (-1) n); [exact LVR| exact NR64].
            - vm_compute; reflexivity.
            - clear - n; line_len.
            - clear - n; line_bytes.
            - unfold zlength; cbn [length Z.of_nat]; lia.
            - clear - OB6; lia.
            - exact FC6. }
          cbv beta. intros [] d7 st7 ms7 PO7.
          destruct PO7 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR7 & fc7 & m7 & -> & FRM7
                           & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
          cbn [snd] in Ed7. cbn [snd] in MC7.
          (*          's speed rule: the note's returned D-state d7 stays OPAQUE (no subst); facts are rewritten through Ed7 *)
          lazymatch type of Ed7 with _ = vnote_d true ?l d6 => set (ln1 := l) in * end.
          assert (LL1 : 1 <= zlength ln1 <= 239) by (subst ln1; clear - n; line_len).
          pose proof (vnote_d_pcfeO true ln1 d6) as (P7 & F7 & O7). rewrite <- Ed7 in P7, F7, O7.
          assert (DI7 : dinv d7) by (rewrite Ed7; apply vnote_d_dinv; [clear - LL1; lia| clear - OB6; lia| exact DI6]).
          assert (MF7 : mf 6 d d7).
          { replace 6 with (5 + 1) by reflexivity. rewrite Ed7.
            eapply mf_trans; [exact MF6| apply vnote_d_mf; [clear - LL1; lia| rewrite E6pc, E6fe; exact PC5]| lia| lia]. }
          assert (PR07 : presP F (W2u F) m m7) by (eapply presP_trans; [exact PR06| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR7]]).
          rewrite (MState.ret_pc_even U1_RET_NOTE) by (unfold U1_RET_NOTE; cbn; lia).
          (* the note writes below SPF, in V and in stdout: the arm's own cells at m7 *)
          assert (DL7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 dlen')]).
          { eapply rw_cells_transport; [exact DLC6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SH27 : rw_cells psegs m7 (ac_sp F + 272) [CB 232 h2]).
          { eapply rw_cells_transport; [exact SH26| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (LOC7 : rw_cells psegs m7 (ac_sp F + 1152) [CB 56 loc]).
          { eapply rw_cells_transport; [exact LOC6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SOU7 : rw_cells psegs m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
          { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (OUTB6 : bytes_at psegs m6 (A2 + 16) (to_bytes out)).
          { pose proof (rw_cells_bytes_at _ _ _ _ DST6) as X. cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Cells.cbytes] in X.
            apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [X _]. exact X. }
          assert (OUTB7 : bytes_at psegs m7 (A2 + 16) (to_bytes out)).
          { eapply bytes_at_transport; [exact OUTB6| exact MU7|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
            clear - G1 G4 G5 CE AL ALO OL OB DLR. lia. }
          pose proof MC7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI7 & ST7 & _).
          assert (OB7 : d_out_bytes d7 + 239 < 2^63) by (rewrite O7; clear - OB6 LL1; lia).
          assert (DLR' : 0 <= dlen' < 2^31) by (clear - DLR6 DLR; lia).
          (* ==== + 0x2380: rc <> 0 or dlen' > 16384: the second note | else the report ==== *)
          apply implM_prefix'. unfold wz.
          eapply (u1_s10 _ (ac_sp F) rcv dlen' (A2 + 16) m7 FR7 fc7);
            [clear - CE AL AH ALO; lia| clear - AAB AB47; lia| exact RCR| clear - DLR'; lia| clear - G1 G4 AH; lia| exact MEMI7| exact DL7| exact SOU7| |].
          * (* ===== no report: the second note "  rc=.. dlen=..", then DSL_LIBERR (rc <> 0) or DSL_OK ===== *)
            intros NRZ.
            destruct ((rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
            { exfalso. apply andb_prop in CND. destruct CND as [CN1 CN2]. apply Z.eqb_eq in CN1. apply Z.leb_le in CN2.
              apply NRZ. split; [exact CN1| change (Z.of_N SC_OUT) with 16384 in CN2; exact CN2]. }
            apply evt_done.
            assert (DL64 : 0 <= dlen' < 2^64) by (clear - DLR'; lia).
            unfold U1_FMT2.
            eapply implMD_bind.
            { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d7 st7 m7 _ ZF_rc _ [PA_i rcv; PA_lu dlen'] AddrU.a_target_run_70 [] []).
              - exact AOK.
              - exact MC7.
              - apply rw_cells_nil17; clear - AAB AB47 CE AL ALO; lia.
              - cbn; lia.
              - exact A16.
              - unfold P_vnote.P_VNOTE_DEPTH; clear - ALO; lia.
              - cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia.
              - vm_compute; reflexivity.
              - cbn [args_static_r2 arg_static_r2 app]; split; [li17 RCR|]; split; [luU DL64| exact I].
              - unfold nl; apply zline_rc_dlen; clear - RCR DL64; lia.
              - vm_compute; reflexivity.
              - clear - rcv dlen'; line_len.
              - clear - rcv dlen'; line_bytes.
              - unfold zlength; cbn [length Z.of_nat]; lia.
              - exact OB7.
              - exact FRM7. }
            cbv beta. intros [] d8 st8 ms8 PO8.
            destruct PO8 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR8 & fc8 & m8 & -> & FRM8
                             & Ed8 & MC8 & FRc8 & PR8 & MU8 & WM8).
            cbn [snd] in Ed8. cbn [snd] in MC8.
            lazymatch type of Ed8 with _ = vnote_d true ?l d7 => set (ln2 := l) in * end.
            assert (LL2 : 1 <= zlength ln2 <= 239) by (subst ln2; clear - rcv dlen'; line_len).
            assert (DI8 : dinv d8) by (rewrite Ed8; apply vnote_d_dinv; [clear - LL2; lia| exact OB7| exact DI7]).
            assert (MF8 : mf 7 d d8).
            { replace 7 with (6 + 1) by reflexivity. rewrite Ed8.
              eapply mf_trans; [exact MF7| apply vnote_d_mf; [clear - LL2; lia| rewrite P7, F7, E6pc, E6fe; exact PC5]| lia| lia]. }
            assert (PR08 : presP F (W2u F) m m8) by (eapply presP_trans; [exact PR07| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR8]]).
            assert (DL8 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 dlen')]).
            { eapply rw_cells_transport; [exact DL7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (SH28 : rw_cells psegs m8 (ac_sp F + 272) [CB 232 h2]).
            { eapply rw_cells_transport; [exact SH27| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (LOC8 : rw_cells psegs m8 (ac_sp F + 1152) [CB 56 loc]).
            { eapply rw_cells_transport; [exact LOC7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            (* the op-spill band [SPF+144, +152) (pscratch's third band; inside W2u, so carried by hand: no stretch writes it) *)
            assert (SC3_8 : rw_cells psegs m8 (ac_sp F + 144) [CB 8 sc3]).
            { assert (S3 : rw_cells psegs m3 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact SB2| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]).
              assert (S5 : rw_cells psegs m5 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S3| exact MU35| exact WM35| unfold u1_midW; cbn; clear - ALO; lia]).
              assert (S6 : rw_cells psegs m6 (ac_sp F + 144) [CB 8 sc3]).
              { eapply rpres_rw_cells; [exact PR6| exact S5| left; clear - ALO; lia|].
                cbn. zcx_outC; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia. }
              assert (S7 : rw_cells psegs m7 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]).
              eapply rw_cells_transport; [exact S7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            apply implMD_ret. apply evt_done. cbn [fst snd].
            assert (DL8' : rw_cells psegs m8 (ac_sp F + P_S_OFF) [C8 (Z_to_bv 64 dlen')]) by (unfold P_S_OFF; exact DL8).
            assert (SH28' : rw_cells psegs m8 (ac_sp F + P_S_OFF + 8) [CB 232 h2])
              by (unfold P_S_OFF; replace (ac_sp F + 264 + 8) with (ac_sp F + 272) by lia; exact SH28).
            destruct (hn_band_of_partsU F m8 (Z_to_bv 64 dlen') h2 DL8' SH28') as [hl8 HN8].
            pose proof (pscratch_W2u F m m8 scr sc2 AOK SB0 SB1 PR08 (ex_intro _ sc3 SC3_8) (ex_intro _ hl8 HN8) (ex_intro _ loc LOC8)) as PSCR8.
            assert (PRA8 : presP F (winArmP F) m m8) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR08]).
            assert (AF8 : arm_frame d d8) by (eapply mf_arm_frame; [exact MF8| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
            assert (RCB : 0 <= ZArmsD.rc_okZ rcv <= 2) by (unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
            rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
            destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 1%N d d8 m m8 st8 _ (ZArmsD.rc_okZ rcv) AOK NOK NLE NSK RCB MC8 PSCR8 PRA8 DI8 AF8)
              as (WFC8 & V8' & MEMI8' & SP0' & SPB' & PRIME8 & TK).
            rewrite (MState.ret_pc_even U1_RET_NOTE2) by (unfold U1_RET_NOTE2; cbn; lia).
            eapply (u1_s12 _ rcv m8 FR8 fc8); [exact RCR|].
            eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) _ FR8 fc8 WFC8 m8 1 (ZArmsD.rc_okZ rcv));
              [lia| exact RCB| exact V8'| exact PRIME8| exact MEMI8'|].
            eapply TK. exact FRM8.
          * (* ===== rc = Z_OK, dlen' <= 16384: report "  out", keep(K_ZBUF, sc_out, dlen'), DSL_OK ===== *)
            intros R0 DLE. subst rcv.
            destruct ((0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
            2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND.
                change (Z.of_N SC_OUT) with 16384 in CND. clear - CND DLE. lia. }
            apply evt_done. unfold U1_OUT.
            apply implMD_bind_assoc17.
            subst dlen'.
            assert (OLR : 0 <= zlength out <= 16384) by (clear - DLR6 DLR; lia).
            eapply implMD_bind.
            { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d7 st7 m7 _ _ out AddrU.a_target_run_20 (A2 + 16) 0 []).
              - exact AOK.
              - exact MC7.
              - apply rw_cells_nil17; clear - AAB AB47 CE AL ALO; lia.
              - cbn; lia.
              - exact A16.
              - unfold P_vnote.P_VNOTE_DEPTH; clear - ALO; lia.
              - vm_compute; reflexivity.
              - cbn; lia.
              - clear; lia.
              - exact OB.
              - exact OUTB7.
              - clear - G1; lia.
              - clear - G1 G4 G5 AH OLR; zlen; lia.
              - exact OB7.
              - exact FRM7. }
            cbv beta. intros [] d8 st8 ms8 PO8.
            destruct PO8 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR8 & fc8 & m8 & -> & FRM8
                             & Ed8 & MC8 & FRc8 & PR8 & MU8 & WM8).
            cbn [snd] in Ed8. cbn [snd] in MC8.
            rewrite (MState.ret_pc_even U1_RET_REP) by (unfold U1_RET_REP; cbn; lia).
            lazymatch type of Ed8 with _ = vnote_d true ?l d7 => set (ln2 := l) in * end.
            assert (LL2 : zlength ln2 <= 239) by (subst ln2; zlen; rewrite length_firstn; clear; lia).
            pose proof (vnote_d_pcfeO true ln2 d7) as (P8 & F8 & O8). rewrite <- Ed8 in P8, F8, O8.
            assert (DI8 : dinv d8) by (rewrite Ed8; apply vnote_d_dinv; [exact LL2| exact OB7| exact DI7]).
            assert (MF78 : mf 1 d7 d8) by (rewrite Ed8; apply vnote_d_mf; [exact LL2| rewrite P7, F7, E6pc, E6fe; exact PC5]).
            assert (PR08 : presP F (W2u F) m m8) by (eapply presP_trans; [exact PR07| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR8]]).
            assert (DL8 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 (zlength out))]).
            { eapply rw_cells_transport; [exact DL7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (SH28 : rw_cells psegs m8 (ac_sp F + 272) [CB 232 h2]).
            { eapply rw_cells_transport; [exact SH27| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (LOC8 : rw_cells psegs m8 (ac_sp F + 1152) [CB 56 loc]).
            { eapply rw_cells_transport; [exact LOC7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (SOU8 : rw_cells psegs m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
            { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (OUTB8 : bytes_at psegs m8 (A2 + 16) (to_bytes out)).
            { eapply bytes_at_transport; [exact OUTB7| exact MU8|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
              clear - G1 G4 G5 CE AL ALO OLR. lia. }
            pose proof MC8 as (LA8 & LBL8 & errv8 & V8 & REL8 & WF8 & BAND8 & CH8 & SCR8 & HP8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38
                               & ERR8 & UP8 & UR8 & MEMI8 & ST8 & AUX8).
            (* ==== + 0x23a8: keep(V, K_ZBUF, sc_out, dlen') ==== *)
            apply implM_prefix'. unfold wz.
            eapply (u1_s11 _ (ac_sp F) (zlength out) (A2 + 16) m8 FR8 fc8);
              [clear - CE AL AH ALO; lia| clear - AAB AB47; lia| clear - OLR; lia| clear - G1 G4 AH; lia| exact MEMI8| exact DL8| exact SOU8|].
            apply evt_done. unfold U1_RET_KEEP.
            (* sc_out's block at m8 *)
            pose proof SCR8 as (_ & _ & _ & _ & LA0'' & pp1 & pp2 & pp3 & pp4 & A1'' & A2'' & A3'' & A4'' & _ & _ & _ & ELA8 & SCC8 & _ & _ & _).
            pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8) as [_ SCC8r]. cbn [cells_size csize Nat.add] in SCC8r.
            pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8r) as [SO8' _].
            replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO8' by lia.
            assert (IN2L8 : In (pp2, A2'', 16400) (ac_lb F ++ LA8 ++ LBL8))
              by (apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8 IN2L8) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
            assert (EA2 : A2'' = A2).
            { pose proof (rw_cells_C8_lit_eq _ _ _ _ SO8' SOU8 ltac:(clear - X1 X4 AH; lia) ltac:(clear - G1 G4 AH; lia)) as E. clear - E. lia. }
            subst A2''. clear X5.
            eapply implMD_bind.
            { eapply (KEEP F d8 st8 m8 _ LA8 LBL8 errv8 K_ZBUF out (A2 + 16) (pp2, A2, 16400)).
              all: first [ exact AOK | exact V8 | exact REL8 | exact WF8 | exact BAND8 | exact CH8 | exact SCR8 | exact HP8 | exact LR8 | exact AEF8
                         | exact SO8 | exact PAY8 | exact CFG8 | exact IB18 | exact IB28 | exact IB38 | exact ERR8 | exact UP8 | exact UR8 | exact MEMI8
                         | exact AUX8 | exact ST8 | exact DI8 | exact OB | exact OUTB8 | exact FRM8 | idtac ].
              all: try (rewrite P8, F8, P7, F7, E6pc, E6fe; exact PC5).
              all: try (right; reflexivity).
              all: try (clear - OLR; lia).
              all: try (apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst).
              all: try (cbn [blk_addr fst snd]; lia).
              all: try (cbn [blk_addr blk_size fst snd]; clear - OLR; zlen; lia).
              all: try (vm_compute; reflexivity).
              all: match goal with |- ?G => idtac "KEEP-LEFT:" G end. }
            cbv beta. intros [] d9 st9 ms9 PO9.
            destruct PO9 as (ra9 & u0'' & u1'' & u2'' & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3'' & u4'' & u5'' & u6'' & FR9 & fc9 & m9 & c9 & -> & FRM9
                             & MC9 & PR9 & DI9 & MF9 & _).
            cbn [snd] in MC9, DI9, MF9.
            apply implMD_ret. apply evt_done. cbn [fst snd].
            assert (PR09 : presP F (W2u F) m m9) by (eapply presP_trans; [exact PR08| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR9]]).
            assert (DL8' : rw_cells psegs m8 (ac_sp F + P_S_OFF) [C8 (Z_to_bv 64 (zlength out))]) by (unfold P_S_OFF; exact DL8).
            assert (SH28' : rw_cells psegs m8 (ac_sp F + P_S_OFF + 8) [CB 232 h2])
              by (unfold P_S_OFF; replace (ac_sp F + 264 + 8) with (ac_sp F + 272) by lia; exact SH28).
            destruct (hn_band_of_partsU F m8 (Z_to_bv 64 (zlength out)) h2 DL8' SH28') as [hl8 HN8].
            assert (HN9 : rw_cells psegs m9 (ac_sp F + P_S_OFF) [CB 240 hl8]).
            { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact HN8| exact PR9| unfold P_S_OFF; lia| cbn; unfold P_S_OFF; lia|].
              intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF in *. cbn in Ha. lia. }
            assert (LC9 : rw_cells psegs m9 (ac_sp F + P_LOCALS_OFF) [CB 56 loc]).
            { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [unfold P_LOCALS_OFF; exact LOC8| exact PR9| unfold P_LOCALS_OFF; lia| cbn; unfold P_LOCALS_OFF; lia|].
              intros a Ha X. unfold winVP, P_V_OFF, P_LOCALS_OFF in *. cbn in Ha. lia. }
            assert (SC3_9 : rw_cells psegs m9 (ac_sp F + 144) [CB 8 sc3]).
            { assert (S3 : rw_cells psegs m3 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact SB2| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]).
              assert (S5 : rw_cells psegs m5 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S3| exact MU35| exact WM35| unfold u1_midW; cbn; clear - ALO; lia]).
              assert (S6 : rw_cells psegs m6 (ac_sp F + 144) [CB 8 sc3]).
              { eapply rpres_rw_cells; [exact PR6| exact S5| left; clear - ALO; lia|].
                cbn. zcx_outC; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia. }
              assert (S7 : rw_cells psegs m7 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]).
              assert (S8 : rw_cells psegs m8 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]).
              eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact S8| exact PR9| lia| cbn; lia|].
              intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
            pose proof (pscratch_W2u F m m9 scr sc2 AOK SB0 SB1 PR09 (ex_intro _ sc3 SC3_9) (ex_intro _ hl8 HN9) (ex_intro _ loc LC9)) as PSCR9.
            assert (PRA9 : presP F (winArmP F) m m9) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR09]).
            assert (MF79 : mf 1 d7 d9) by (replace 1 with (1 + 0) by reflexivity; eapply mf_trans; [exact MF78| exact MF9| lia| lia]).
            assert (MF09 : mf 7 d d9) by (replace 7 with (6 + 1) by reflexivity; eapply mf_trans; [exact MF7| exact MF79| lia| lia]).
            assert (AF9 : arm_frame d d9) by (eapply mf_arm_frame; [exact MF09| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
            assert (RCB0 : 0 <= ZArmsD.rc_okZ 0 <= 2) by (unfold ZArmsD.rc_okZ, Z_OK, DSL_OK; cbn; lia).
            rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
            destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 1%N d d9 m m9 st9 c9 (ZArmsD.rc_okZ 0) AOK NOK NLE NSK RCB0 MC9 PSCR9 PRA9 DI9 AF9)
              as (WFC9 & V9' & MEMI9' & SP0' & SPB' & PRIME9 & TK).
            rewrite (MState.ret_pc_even U1_RET_KEEP) by (unfold U1_RET_KEEP; cbn; lia).
            eapply (u1_s12k _ 0 m9 FR9 fc9); [lia|].
            eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c9 FR9 fc9 WFC9 m9 1 (ZArmsD.rc_okZ 0));
              [lia| exact RCB0| exact V9'| exact PRIME9| exact MEMI9'|].
            eapply TK. exact FRM9.
  Qed.

  Theorem compress_U : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 1%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    (* ---- open the invariant and the scratch bands ---- *)
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (sc2 & SB1) & (sc3 & SB2) & (hl & SB3) & (loc & SB4)).
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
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
    unfold arm_regsP. rewrite <- U1_ENTRY_arm. unfold wz in *.
    (* ==== t <- zget: both scratch buffers present ==== *)
    unfold DslPrimD.tget. apply implMD_pure_bind.
    cbn [fst snd]. rewrite T1, T2. cbn [negb andb].
    (* ==== + 0xdc8: the two NULL tests (never taken), stage_bytes's call ==== *)
    apply implM_prefix'.
    eapply (u1_s0 _ (ac_sp F) (A1 + 16) (A2 + 16) m FR fc);
      [lia| lia| clear - B1 B4 AH; lia| clear - G1 G4 AH; lia| exact MEMI| exact SI0| exact SO0| | |].
    - intros Z0. exfalso. clear - Z0 B1. lia.
    - intros _ Z0. exfalso. clear - Z0 G1. lia.
    - intros _ _. apply evt_done.
      (* ==== inb <- stage SC_IN K_RAW (the DU stage site, sp = SPF) ==== *)
      eapply implMD_bind.
      { eapply (STAGE F d st m c (ac_sp F) (A1 + 16) 0%nat K_RAW FR fc);
          [ exact AOK | exact MI | exact DI | lia
          | replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with (PDSL_STATICS + 8) by lia; exact SI0
          | clear - B1 B4 AH; lia | left; reflexivity
          | unfold STAGE_DEPTHP; clear - ALO; lia | lia
          | clear - A16; Z.div_mod_to_equations; lia ]. }
      cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_post in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3 & EH3 & EA3
                       & K03 & MF03 & DI3 & ILEN & IBY & SRCB3 & MU3 & WM3 & PR03).
      rewrite (MState.ret_pc_even U1_RET_STAGE) by (unfold U1_RET_STAGE; cbn; lia).
      change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU3.
      unfold STAGE_DEPTHP in MU3.
      set (n := zlength inb) in *.
      assert (NR : 0 <= n <= 8192) by (subst n; pose proof (zlength_nonneg' inb); zlen; lia).
      pose proof K03 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
      (* ---- re-open at m3 ---- *)
      pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                         & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      pose proof (u8_pre_ofA hp F d3 st m3 c3 LA3 LBL3 AOK V3 REL3 WF3 CH3 HP3 IB13 IB23 IB33) as (WFC3 & PRE3 & _ & PTOP3).
      pose proof REL3 as (F31 & F32 & F33 & F34 & F35 & F3rest).
      set (P := to_bytes (d_prog d)) in *.
      assert (PB3 : u8ro psegs m3 (mv_prog c3) P).
      { rewrite F31. unfold u8ro. subst P. rewrite <- J3P. exact PAY3. }
      assert (PRE3' : u8_pre (ac_sp F + 504) c3 P) by (subst P; rewrite <- J3P; exact PRE3).
      assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF03); pose proof (mf_fe _ _ _ MF03); lia).
      assert (FOK3 : flag_ok c3).
      { pose proof REL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
        pose proof (vw_bits _ WF3) as RB. pose proof (vw_nbits _ WF3) as RNB. unfold flag_ok. rewrite EB, ENB. lia. }
      assert (PCLE3 : mv_pc c3 <= mv_frame_end c3) by (destruct PRE3' as (_ & _ & _ & _ & _ & X & _); exact X).
      (* the dlen word SPF + 264 (the FIRST word of the UBSan line band), carried from m; the locals band, carried whole *)
      pose proof (rw_cells_split_CB psegs m (ac_sp F + P_S_OFF) [] 240 hl [] [8; 232]%nat SB3 ltac:(reflexivity)) as SBs.
      cbn [mk_CB_cells app] in SBs.
      lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h0 := a) in SBs; set (h2 := b) in SBs end.
      pose proof (rw_cells_cb_words m (ac_sp F + P_S_OFF) [] 1 h0 [CB 232 h2] SBs) as SBw.
      cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
      set (w264 := zjunk _) in SBw.
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [DLW SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
      unfold P_S_OFF in DLW, SH2. replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in SH2 by lia. clear SBw.
      assert (DLW3 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]).
      { eapply rw_cells_transport; [exact DLW| exact MU3| exact WM3|]. unfold P_V_OFF. cbn. clear - B1 B4 CE ALO AL AH. lia. }
      assert (LOC3 : rw_cells psegs m3 (ac_sp F + 1152) [CB 56 loc]).
      { unfold P_LOCALS_OFF in SB4. eapply rw_cells_transport; [exact SB4| exact MU3| exact WM3|]. unfold P_V_OFF. cbn.
        clear - B1 B4 CE ALO AL AH. lia. }
      assert (SIN3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SI0| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - B1 B2 B3 B4 B5 CE ALO AL AH. lia. }
      assert (SOU3 : rw_cells psegs m3 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [exact SO0| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - B1 B2 B3 B4 B5 CE ALO AL AH. lia. }
      (* the scratch blocks as m3's invariant names them: the same sc_in / sc_out payloads (the statics' cells) *)
      pose proof SCR3 as (T13 & T23 & T33 & T43 & LA03 & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & j1' & j2' & j3' & ELA3 & SCC3 & J13 & J23 & J33).
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC3) as [SI3' SCC3r]. cbn [cells_size csize Nat.add] in SCC3r.
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC3r) as [SO3' _]. cbn [cells_size csize Nat.add] in SO3'.
      replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO3' by lia. clear SCC3r.
      assert (IN1L3 : In (p1', A1', 8208) (ac_lb F ++ LA3 ++ LBL3))
        by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; cbn; tauto).
      assert (IN2L3 : In (p2', A2', 16400) (ac_lb F ++ LA3 ++ LBL3))
        by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; cbn; tauto).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN1L3) as (B1' & B2' & B3' & B4' & B5'). cbn in B1', B2', B3', B4', B5'.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN2L3) as (G1' & G2' & G3' & G4' & G5'). cbn in G1', G2', G3', G4', G5'.
      assert (A1E : A1' = A1).
      { pose proof (rw_cells_C8_lit_eq _ _ _ _ SIN3 SI3' ltac:(clear - B1 B4 AH; lia) ltac:(clear - B1' B4' AH; lia)) as EA. lia. }
      assert (A2E : A2' = A2).
      { pose proof (rw_cells_C8_lit_eq _ _ _ _ SOU3 SO3' ltac:(clear - G1 G4 AH; lia) ltac:(clear - G1' G4' AH; lia)) as EA. lia. }
      subst A1' A2'. clear SI3' SO3'.
      pose proof (scr_last_sep st (ac_lb F) LA3 LBL3 LA03 m3 _ _ _ _ _ HP3 ELA3 ltac:(apply in_or_app; right; right; right; left; reflexivity)) as D12.
      cbn in D12.
      (* ==== the model up to the first flag: the lets (in_n, the bound), f1 <- dsl_flag ==== *)
      cbv beta zeta.
      eapply (implMD_run_bind DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
      pose proof (flag_sim hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3) as (KF4 & RELf & WFf & K3f).
      rewrite J3P in KF4, RELf. fold P in KF4, RELf.
      pose proof (flagD_mf d3 PC3) as MF3f. pose proof (flagD_dinv d3 DI3) as DIf.
      destruct (flagD d3) as [f1 df1] eqn:EF4. cbn [fst snd] in KF4, RELf, WFf, K3f, MF3f, DIf |- *.
      set (cf1 := flag_vmc c3 P) in *.
      assert (PCf : d_pc df1 <= d_fe df1) by exact (mf_pcfe _ _ _ MF3f).
      assert (PREf : u8_pre (ac_sp F + 504) cf1 P) by exact (flag_pre_next _ c3 P PRE3').
      assert (FOKf : flag_ok cf1) by exact (flag_ok_next c3 P FOK3 PCLE3).
      (* ==== THE JOIN at + 0x22d8 (11-15 REST, P_compressO.v:226-243): the rest of the arm, over any dlen and V record there ==== *)
      lazymatch goal with
      | |- implM ?sg (bindD _ ?k _) ?stx ?Q
             (MS (mkR _ ?r2 ?r3 ?r4 ?r5 ?r6 ?r7 _ _ _ _ _ _ ?r14 ?r15 ?r16 ?r17 ?r18 ?r19 ?r20 ?r21 ?r22 ?r23 ?r24 ?r25 ?r26 ?r27 ?r28 ?r29 ?r30 ?r31)
                 ?FRx _ ?fcx None _ ?romx) =>
          assert (REST : forall (dl : Z) (d4 : DS) (c4 : vmc) (m4 : mem) (z1' z10' z11' z12' z13' : word),
                     0 <= dl <= 16384 ->
                     vm_rel hp (ac_pay F) (ac_cfg F) d4 c4 -> vm_wf d4 -> dkeep d3 d4 -> mf 0 d3 d4 -> dinv d4 ->
                     VAT psegs m4 (ac_sp F + 504) c4 -> u8ro psegs m4 (mv_prog c3) P -> mem_inv psegs m4 -> stk psegs m4 (ac_lo F) (ac_sp F) ->
                     munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 504 + 576, ac_sp F + 504 + 584); (ac_sp F - 16, ac_sp F)] m3 m4 ->
                     wmono psegs m3 m4 ->
                     u8_pre (ac_sp F + 504) c4 P -> flag_ok c4 ->
                     mv_prog c4 = mv_prog c3 -> mv_prog_len c4 = mv_prog_len c3 -> mv_arena c4 = mv_arena c3 -> mv_h c4 = mv_h c3 ->
                     implM sg (k dl d4) stx Q
                       (MS (mkR z1' r2 r3 r4 r5 r6 r7 (Z_to_bv 64 n) (Z_to_bv 64 dl) z10' z11' z12' z13' r14 r15 r16 r17
                                r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31)
                           FRx (Z_to_bv 64 U1_MID) fcx None m4 romx))
      end.
      { intros dl d4 c4 m4 z1' z10' z11' z12' z13' DLR REL4 WF4 K34 MF34 DI4 V4 PB4 MI4 ST4 MU34 WM34 PRE4 FOK4 EPG4 EPL4 EAR4 EHV4.
        cbv beta.
        assert (PC4 : d_pc d4 <= d_fe d4) by exact (mf_pcfe _ _ _ MF34).
        pose proof K34 as (K4P & _).
        (* ==== lv <- dsl_choice 11 (the model) ==== *)
        eapply (implMD_run_bind _ (choiceD 11)); [intros st0; apply dsl_choice_run|].
        pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d4 c4 REL4 WF4) as (UBV & REL4c & WF4c & K44c).
        rewrite K4P, J3P in UBV. fold P in UBV.
        pose proof (u8D_prstep d4) as PS4c.
        unfold choiceD.
        destruct (u8D d4) as [bch d4c] eqn:EU8. cbn [fst snd] in UBV, REL4c, WF4c, K44c, PS4c |- *.
        lazymatch goal with |- context [if (11 =? 0)%N then ?xa else ?xb] => change (if (11 =? 0)%N then xa else xb) with xb end.
        set (lv := (Z.to_N bch mod 11)%N) in *.
        set (c4c := set_pc c4 (u8_pc c4)) in *.
        assert (BCH : 0 <= bch < 256) by (rewrite UBV; apply u8_val_range).
        assert (ELV : -1 + Z.of_N lv = lvl11 (u8_val c4 P)).
        { subst lv. unfold lvl11. rewrite <- UBV. rewrite N2Z.inj_mod. rewrite Z2N.id by lia. change (Z.of_N 11) with 11. lia. }
        pose proof (prstep_mf _ _ PS4c PC4) as MF44c. pose proof (prstep_dinv _ _ PS4c PC4 DI4) as DI4c.
        assert (PC4c : d_pc d4c <= d_fe d4c) by exact (mf_pcfe _ _ _ MF44c).
        pose proof K44c as (K4cP & _).
        (* ==== f2 <- dsl_flag (the model) ==== *)
        eapply (implMD_run_bind DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
        pose proof (flag_sim hp (ac_pay F) (ac_cfg F) d4c c4c REL4c WF4c) as (KF5 & REL5 & WF5 & K4c5).
        rewrite K4cP, K4P, J3P in KF5, REL5. fold P in KF5, REL5.
        pose proof (flagD_mf d4c PC4c) as MF4c5. pose proof (flagD_dinv d4c DI4c) as DI5.
        destruct (flagD d4c) as [f2 d5] eqn:EF5. cbn [fst snd] in KF5, REL5, WF5, K4c5, MF4c5, DI5 |- *.
        set (c5 := flag_vmc c4c P) in *.
        cbv beta zeta.
        assert (K45 : dkeep d4 d5) by (eapply dkeep_trans; [exact K44c| exact K4c5]).
        assert (MF45 : mf 0 d4 d5) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF44c| exact MF4c5| lia| lia]).
        (* the arm's own cells at m4 *)
        assert (DLW4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]) by (eapply rw_cells_transport; [exact DLW3| exact MU34| exact WM34| cbn; lia]).
        assert (SIN4 : rw_cells psegs m4 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
        { eapply rw_cells_transport; [exact SIN3| exact MU34| exact WM34|]. unfold PDSL_STATICS. cbn. clear - CE ALO AL AH. lia. }
        assert (SOU4 : rw_cells psegs m4 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
        { eapply rw_cells_transport; [exact SOU3| exact MU34| exact WM34|]. unfold PDSL_STATICS. cbn. clear - CE ALO AL AH. lia. }
        (* ==== + 0x22d8: dlen stored, the choice, the second flag, the call's arguments (the chain u1_mid) ==== *)
        apply implM_prefix'. unfold wz.
        eapply (u1_mid dsl_flag_spec_r2 _ (ac_sp F) (ac_lo F) dl (A1 + 16) (A2 + 16) c4 P (Z_to_bv 64 w264) m4);
          [ lia | lia | clear - DLR; lia | clear - B1 B4 AH; lia | clear - G1 G4 AH; lia
          | exact V4 | rewrite EPG4; exact PB4 | exact MI4 | exact PRE4 | exact FOK4 | exact ST4 | lia
          | rewrite EPG4, EPL4, F31, F32; clear - PTOP3 CE ALO AL; unfold zlength in *; lia
          | exact DLW4 | exact SIN4 | exact SOU4 | | ].
        + (* ===== the flag set: compress2(sc_out, &dlen, sc_in, n, level) (made from the compress branch by               ) ===== *)
          exact (u1_c2_br F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 FR fc m AOK c MI scr SB0 sc2 SB1 sc3 SB2 hl SB3 loc SB4 DI ROOM NOK NLE NSK NB0 FRM LA LBL errv V REL WF BAND CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX A16 CE AAB AB47 INB WFC PRE PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCC J1 J2 J3 IN1L IN2L B1 B2 B3 B4 G1 G2 G3 G4 SI0 SO0 inb d3 y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 m3 c3 MC3 EH3 EA3 K03 MF03 DI3 ILEN IBY SRCB3 MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 errv3 V3 REL3 WF3 BAND3 CH3 SCR3 HP3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 MEMI3 ST3 AUX3 WFC3 PRE3 PTOP3 F31 F32 F33 F34 F35 F3rest PB3 PRE3' PC3 FOK3 PCLE3 DLW SH2 DLW3 LOC3 SIN3 SOU3 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 J23 ELA3 SCC3 J33 IN1L3 IN2L3 B2' B1' B3' B4' G2' G1' G3' G4' D12 f1 df1 EF4 KF4 RELf WFf K3f MF3f DIf PCf PREf FOKf dl d4 c4 m4 z1' z10' z11' z12' z13' DLR REL4 WF4 K34 MF34 DI4 V4 PB4 MI4 ST4 MU34 WM34 PRE4 FOK4 EPG4 EPL4 EAR4 EHV4 PC4 K4P bch d4c EU8 UBV REL4c WF4c K44c PS4c BCH ELV MF44c DI4c PC4c K4cP f2 d5 EF5 KF5 REL5 WF5 K4c5 MF4c5 DI5 K45 MF45 DLW4 SIN4 SOU4).
        + (* ===== the flag clear: compress(sc_out, &dlen, sc_in, n) ===== *)
          exact (u1_c1_br F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 FR fc m AOK c MI scr SB0 sc2 SB1 sc3 SB2 hl SB3 loc SB4 DI ROOM NOK NLE NSK NB0 FRM LA LBL errv V REL WF BAND CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX A16 CE AAB AB47 INB WFC PRE PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCC J1 J2 J3 IN1L IN2L B1 B2 B3 B4 G1 G2 G3 G4 SI0 SO0 inb d3 y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 m3 c3 MC3 EH3 EA3 K03 MF03 DI3 ILEN IBY SRCB3 MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 errv3 V3 REL3 WF3 BAND3 CH3 SCR3 HP3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 MEMI3 ST3 AUX3 WFC3 PRE3 PTOP3 F31 F32 F33 F34 F35 F3rest PB3 PRE3' PC3 FOK3 PCLE3 DLW SH2 DLW3 LOC3 SIN3 SOU3 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 J23 ELA3 SCC3 J33 IN1L3 IN2L3 B2' B1' B3' B4' G2' G1' G3' G4' D12 f1 df1 EF4 KF4 RELf WFf K3f MF3f DIf PCf PREf FOKf dl d4 c4 m4 z1' z10' z11' z12' z13' DLR REL4 WF4 K34 MF34 DI4 V4 PB4 MI4 ST4 MU34 WM34 PRE4 FOK4 EPG4 EPL4 EAR4 EHV4 PC4 K4P bch d4c EU8 UBV REL4c WF4c K44c PS4c BCH ELV MF44c DI4c PC4c K4cP f2 d5 EF5 KF5 REL5 WF5 K4c5 MF4c5 DI5 K45 MF45 DLW4 SIN4 SOU4). }
      (* ==== + 0xdf4: compressBound, the first flag; then the join ==== *)
      pose proof (compressBound_small n ltac:(clear - NR; lia)) as [_ CBR].
      destruct f1.
      + (* ===== the flag set: dlen = min(compressBound(n), SC_OUT) (the model: ret bound) ===== *)
        apply implMD_ret_bind17.
        apply implM_prefix'. unfold wz.
        eapply (u1_head dsl_flag_spec_r2 compressBound_seg_r2 _ (ac_sp F) (ac_lo F) n c3 P m3 FR fc);
          [ lia | lia | clear - NR; lia | exact V3 | exact PB3 | exact MEMI3 | exact PRE3' | exact FOK3 | exact ST3 | lia
          | rewrite F31, F32; clear - PTOP3 CE ALO AL; unfold zlength in *; lia | | ].
        * intros m4 q1 q10 q11 q12 q13 FV1 V4 PB4 MI4 ST4 MU34 WM34.
          apply evt_done.
          eapply (REST (cbound16 (Deflate.compressBound_m n)) df1 cf1 m4 q1 q10 q11 q12 q13);
            [ | exact RELf | exact WFf | exact K3f | exact MF3f | exact DIf | exact V4 | exact PB4 | exact MI4 | exact ST4
            | exact MU34 | exact WM34 | exact PREf | exact FOKf | reflexivity | reflexivity | reflexivity | reflexivity ].
          unfold cbound16. clear - CBR. destruct (Z.ltb_spec 16384 (Deflate.compressBound_m n)); lia.
        * intros m4 q1 q10 q11 q12 q13 FV0. intros. exfalso. rewrite FV0 in KF4. cbv [Z.b2z] in KF4. discriminate KF4.
      + (* ===== the flag clear: dlen <- dsl_bounded Lz SC_OUT (needs DU PA_a26: bounded_sim;               ports it) ===== *)
        apply implMD_bind_assoc17.
        eapply (implMD_run_bind _ (boundedD SC_OUT)); [intros st0; apply dsl_bounded_run|]. cbv beta zeta.
        pose proof K3f as (KfP & _).
        pose proof (bounded_sim hp (ac_pay F) (ac_cfg F) SC_OUT df1 cf1 RELf WFf) as (BB & RELb & WFb & Kfb).
        rewrite KfP, J3P in BB, RELb. fold P in BB, RELb.
        pose proof (boundedD_prstep SC_OUT df1) as PSb.
        destruct (boundedD SC_OUT df1) as [dlN db] eqn:EBb. cbn [fst snd] in BB, RELb, WFb, Kfb, PSb |- *.
        apply implMD_ret_bind17.
        apply implM_prefix'. unfold wz.
        eapply (u1_head dsl_flag_spec_r2 compressBound_seg_r2 _ (ac_sp F) (ac_lo F) n c3 P m3 FR fc);
          [ lia | lia | clear - NR; lia | exact V3 | exact PB3 | exact MEMI3 | exact PRE3' | exact FOK3 | exact ST3 | lia
          | rewrite F31, F32; clear - PTOP3 CE ALO AL; unfold zlength in *; lia | | ].
        * intros m4 q1 q10 q11 q12 q13 FV1. intros. exfalso. rewrite FV1 in KF4. cbv [Z.b2z] in KF4. discriminate KF4.
        * intros m4 q1 q10 q11 q12 q13 FV0 V4 PB4 MI4 ST4 MU34 WM34.
          apply evt_done.
          pose proof (u8_twice_u16 cf1 P) as [U16V U16C].
          assert (EDLm : (u8_val cf1 P + 256 * u8_val (set_pc cf1 (u8_pc cf1)) P) mod 16385 = Z.of_N dlN).
          { rewrite BB. unfold bounded_val, cap_clamp. rewrite U16V. reflexivity. }
          rewrite EDLm. rewrite U16C in V4.
          eapply (REST (Z.of_N dlN) db (set_pc cf1 (u16_pc cf1 P)) m4 q1 q10 q11 q12 q13).
          -- rewrite <- EDLm. pose proof (Z.mod_pos_bound (u8_val cf1 P + 256 * u8_val (set_pc cf1 (u8_pc cf1)) P) 16385 ltac:(lia)) as MB.
             clear - MB; lia.
          -- exact RELb.
          -- exact WFb.
          -- eapply dkeep_trans; [exact K3f| exact Kfb].
          -- replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF3f| exact (prstep_mf _ _ PSb PCf)| lia| lia].
          -- exact (prstep_dinv _ _ PSb PCf DIf).
          -- exact V4.
          -- exact PB4.
          -- exact MI4.
          -- exact ST4.
          -- exact MU34.
          -- exact WM34.
          -- exact (H_u16.u16_pre_next _ cf1 P PREf).
          -- unfold flag_ok in *; vmcbn; exact FOKf.
          -- reflexivity.
          -- reflexivity.
          -- reflexivity.
          -- reflexivity.
  Optimize Proof.
  Qed.
End U_A01_core.

(* ===================================== PART D: the budget lift and the TOP ===================================== *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A01.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import zc_libDP_r2 keep_siteO_stmt_r2 note_siteG_r2 report_siteGP_r2
     dsl_flag_spec_r2 compressBound_seg_r2 acct_tailK_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BlkLift BudLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import ArmBud_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section U_A01_top.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the 11-15 UBSan arm 1 laws (pkg D17b/DU/Sp/A1.v:63-79), r2 arm_machP field shapes (   ) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  (** the one-shot zlib entry points (A1.v:81) *)
  Hypothesis ZC : zc_libDU.
  (** the keep site (A1.v:83) *)
  Hypothesis KEEP : keep_siteO_stmt_r2_stmt librep hp.
  (** the stage site (R3 by name: 11-15 A_stageO.stage_siteP_stmt, used at w2 P_compressO.v:101; r2 sites/du/stage_siteP_stmt_r2) *)
  Hypothesis STAGE : stage_siteP_stmt librep hp.
  (** stdio's __towrite (A1.v:85;    ) *)
  Hypothesis TW : towrite_stmt.
  (** the arm family has op_compress at index 1 (A1.v:87, P_compressO.v:104; R4) *)
  Hypothesis Z1 : zstepD 1%N = ZArmsGen.op_compress raw_malloc raw_free ps_so set_so_ps.
  (** the budget lift's two pure model facts at 1 (   ) *)
  Hypothesis BK1 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 1%N.
  Hypothesis BKK1 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 1%N.
  (** the R3 sites, by name *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  Hypothesis dsl_flag_spec_r2 : dsl_flag_spec_stmt_r2.
  Hypothesis compressBound_seg_r2 : compressBound_seg_r2_stmt.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.

  (** PART 1: the budget lift (   ), proved: the segment statement from the arm_stmtP-shaped core *)
  Theorem U_A01_of_core :
    arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 1%N ->
    U_A01_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    intros CORE. unfold U_A01_stmt.
    exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 1%N
             (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 1%N CORE) BK1 BKK1).
  Qed.

  (** THE SEGMENT U_A01: the fixed statement U_A01_stmt (D17b/DU/Tr2/Seg/U_A01.v =                ), from the core
      compress_U (PART C) through the budget lift U_A01_of_core *)
  Theorem U_A01_proof : U_A01_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    apply U_A01_of_core.
    eapply compress_U; eassumption.
  Qed.
End U_A01_top.
