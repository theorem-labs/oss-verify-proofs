(*                          PROOF of the fixed statement U_S07_U0.frag_U0_stmtP (api r2          UBSAN, pin                     ,
   lps         ): target_run+0x2a6c (dsl_unreached inlined, the loop left by the budget) .. target_run+0x2afc.
   Route: the 11-15 D17b/DP/Sp/P_fr_u0.v (frag_U0_proof) with the r2 UBSan frame, register roles and offsets (        UBSan
   section: the r2 UBSan walk has the plain shape). The machine walk of the segment's own 38 instructions is in this file
   (tr_U0_entry .. uloopv_facts, from 11-15 P_tr_U0.v); r2 UBSan changes: no flag test at the entry ([li s0,0] only),
   the UBSan dsl_frame_hdr with its 32-byte frame (site below), clang's pointer guard on the prog[pc] read (the paths to
   target_run+0x2c80 are shown not taken). Only modules of       are imported (   ).
   Section hypotheses (R1, R3,    ,    ; every statement from a published file,                 section 1):
     AMP                   : arm_machP .. librep hp   (11-15 P_fr_u0.v l.60; only the fields lr_frame, lr_vm are used)
     TW                    : towrite_stmt             (11-15 P_fr_u0.v l.61;    , discharged by towrite_proof_r2)
     dsl_frame_hdr_spec_r2 : sites/du/dsl_frame_hdr_spec_r2.v (           , md5         ) for the 11-15 PROVED
                             P_dsl_frame_hdr_spec (P_frame_hdr.v l.102) the 11-15 walk calls at P_tr_U0.v l.159
     note_siteP_r2         : sites/du/note_siteP_r2.v (             , md5         ) for the 11-15 PROVED note_siteP
                             (P_fr_note.v l.423) the 11-15 proof calls at P_fr_u0.v l.227
   The 11-15 PROVED minv_reframe (P_fr_lib.v l.444, called at P_fr_u0.v l.188, l.213) is the BUILT DU P_fr_lib's (   ,    ;
   v1 43a251b5 took it as the site minv_reframe_r2).
   Small pure lemmas of the 11-15 P_fr_loop.v / P_fr_u0.v with no built DU twin are proved here under their own names (   );
   P_fr_lib.v's come from its built DU twin, PA_model.v's udecZ_length from DU PA_model. Symbol + offset only. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec DslMonad DslPrimD DslRunD DslRunDFacts DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.   (* qualified: they shadow DslState names *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_S07_U0.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib.   (*       's DU twin of the 11-15 P_fr_lib,          *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_model.         (* udecZ_length, qualified; 363bff19 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_frame_hdr_spec_r2 note_siteG_r2 note_siteP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Bytes.   (* qualified: the walk's Bytes.lor_lt_pow2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_U_S07_U0_proof () := KReplay.lz_vm "#$hcI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec7VmCells3vmc00I45stdpp9bitvector;definitions2bv00K!tY=N02!sD=8positive!sKI3!ui,4Init9Datatypes6option00C!vz:5!vj$7Prelude5bvmap!tAG1C56Stdlib6ZArith6BinInt1Z2le!um>Z02!s`<3add!sC=pow!s~@!t`?tC!xdf8mv_n_chk!ssg9!ss$fail!stg3VATC:!snU4D17b2DU5DUImg5psegs!|/g6vmc_wf00!uSW3Lib3Mem7mem_inv!{C25Logic2eq!t+]4Exec3evt!sg[6MState2MSC;!w<]3Tr28PSpFrame6plregsC!#3[?7Z_to_bv!tDl9P_TD_HEADK!#3IB2!vK[8PropExec7seg_romC!x?73notC<!uMa2Pf>U_S07_U0_proof9utail_vmc!u4[5!vF$5munch!vB<4list02!#7,;4prod!#8]-!sF81!t-B1!u:bwmono!w&u?P_FMT_UNREACHED!#5#f;mv_step_max!{Sl;P_DSL_VNOTE!via:!x}$_refl!sob!wZ$!so\!#:A3wf!#:Al4zu64!#;2g!td$!#;2j;wf!y1,!#4AZStepFast;sf_evt!sw$!x8a3mkR!#<qd<PDSL_STATICSK!#E7C1!#8}@D!#8}%_obligation_1K!#D8?5Instr5instr05!sRG;branch_cond0!t+B!#E>&4tree02!sSO1!#:?C1!#6}<bool!#G&J6bv_eqbK!#?\:1C!#KmX:fetch_wordK!twA2!t0Z8is_ecallI!xQM!v3CDecodeC:d!s-$_any!}&d8sf_cong!yB<!u]B>!#OV&result!wW=!u9%3Sem2w0!|8A6bv_add!y8I4sext!u}d<sf_!|I&pc!#L&;6eq_dec!{A26Specif7sum!{A%!yhB!#3-A;bv_unsigned!#B{78eq_ind_r!#N]<eqb!sa86!sa%!vM[7ZBridgeBinr64!tt+_lit!syc6zr!sm$!uI;>pow_pos_nonneg!#KM74True00!sj<:pow!sf9!wi,:comparison!sp>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!v+$!#XX-!#D~70K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!#:5$!t|D4K!t|L!su77EnvRing5PExpr02!stD3Op2!spG!#J4=!ur$1!t8I3!uyF5!sqI5!u'E7!x><8B!t<&!sH6!{/-CZ!sT$Checker_sound!sXA=!sX0!sR6!z{&4f!yf5!#Q9%and!}8>6eqb_eq!#5<79False_in!#]W<7eqb_neq!}'@3!sD@!{,G7!sJF3!uu85!u:$!|Z8!#3h:!{LE5Psatz06!sOK2!{T<3nat!sEC1!u2N!}1F3!#GRM6!sRHmsize04!#>{c?sf_install_load!#=v@:bv_extract!#dq=N!#FYL6BvBase@le_bytes_to_wordI!#BhC4cor!yz$!sOI1!#BpH9bvmap_set!vxhload8_directI!#O|Z!#SJ$cell00K!skf1!#SCf7mv_prog!#ZBjprog_len!svg5mv_pc!#Vogmv_op_off!stg<mv_frame_e!#FFX!#j<3mv_cf!wJh:!sq%_len!yzg2!tbkrepeats!sug8mv_terse!y0kbudge!#rpksteps!}Qkn_ok!}Qkn_liberr!vUkn_skip!stg=mv_saw!tnn:mv_last_r!#3Fkfailed!uekalloc_ba!{+i<mv_out!#<j$!swg>!sw&writt!#7th9mv_digest!#61jrng!}kkarena!}kklive!#6{f5!vGhh!y'l4mv_h!vCkbi!#8\ln!ssk:mv_scratc!u^X!#Df/=sf_addr_ztobv!#PS<of_nat!#_L;trans!t[\!#|X&9b_add!#c,^4StepD!#_U'!#m_&add!vHd6!vH$1!snd7sf!#w$_!vL+5!uN`!vH$F!vH7_r!#hhD5alu64!#PJGaluop!#~C\!$&e+alu_add!#R;M:!wsd!#lc&T!tDN7!#onY<write_to_mem!u0[3Mem2wa!se_3le8!vWd@!#U@,store!#TRQ=!zO$!#TW&!t]h!tU$!#R~'!#Z/?0!|d`>rw_cells_bou!#mZ\!#<S$:!sp%size!#5k`!$9M%!u}%_c!vv$K!#m3<1!t<`A!uy+!t=%!#J>X!u|,5c!uw_!sj%7cell_at!sla6c!zP`!y72!~Q$!sr`8!sr'!uMa8!v;$up!zl\3TacA!x[%lb_of!{b&!|u;6length!t<fu!t<<!#wp+sym!#@i;9add_assoc!t[_5dfact!sh_?!}O&tx_introK!sr^4ibn!$<G4!#mE,1!vI87f_equal!v#`ib!~L^3Tac9!v#+!sl_6wds_okI!uA_wdesc!#d5\!sj-1!uA_>!$<e$!#>]$w!#9F\!$>L$!$<i$!#4#_!#Br'6v_addi!#l5@9bv_!$''&!#AOW8!#9:'!#EnDlow3!$I%[!#A4%4C3!uF%7tactics<!{~&_help!#7T_=wa_of!#H<&!sq`D!#<Q3!#:z]!#:5$!so%!#p%$4'!y4\!#Pj-!sy%goal!#soM3!zWd7v_aui!$3g>shiftl!zxEconc!vv]!t_,b!t_%!#JfM2!sRN8!$[j?!vne8!#N;%i!#~f<add_0_r!t9[!$VZ%;lit_add_lit!uvN3!zkd:sf!#Wl$MR!srd7sf_btgt!#A4;3app!#9LV!#[P23vmc01!$XenU0_TAIL".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the 11-15 names of the header functions, read as the dsl_frame_hdr site's [_r2] constants (parsing only) *)
#[local] Abbreviation hbyte := hbyte_r2 (only parsing).
#[local] Abbreviation frame_hdr_fun := frame_hdr_fun_r2 (only parsing).
#[local] Abbreviation hdr_raw := hdr_raw_r2 (only parsing).
#[local] Abbreviation hdr_pc := hdr_pc_r2 (only parsing).
#[local] Abbreviation hdr_fe := hdr_fe_r2 (only parsing).
#[local] Abbreviation hdr_post_vmc := hdr_post_vmc_r2 (only parsing).
#[local] Abbreviation hdr_pre := fetch_pre_r2 (only parsing).

(* ===================================================================== *)
(** ** The r2 UBSan machine walk of target_run+0x2a6c .. target_run+0x2afc (this seat's; 11-15 D17b/DP/Sp/P_tr_U0.v) *)
(* ===================================================================== *)
(** the FAIL line's format string in the r2 UBSan image (the plain twin is                              = AddrP.a_target_run_92) *)
Definition P_FMT_UNREACHED : Z := AddrU.a_target_run_89.   (* .rodata "expect unreached n=%lu budget=%lu FAIL." *)

Local Ltac unf := unfold plregs, P_VH_OFF, P_VH_END, P_FNV_BASIS, P_U0_BODY, P_U0_T98, P_U0_TAIL, P_TD_HEAD, P_UNREACHED,
  P_DSL_VNOTE, P_FMT_UNREACHED in *.

(** ** tr_U0_entry: target_run+0x2a6c [li s0,0], then the loop body target_run+0x2a70 *)
Lemma tr_U0_entry : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_U0_BODY) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_UNREACHED) fc None m (seg_rom psegs)).
Proof. intros until x31. intros K. unf. zstep. exact K. Qed.

(** ** tr_U0_t98: target_run+0x2ab8 — pc := frame_end (a1); loop while frame_end < prog_len *)
Lemma tr_U0_t98 : forall (Q : machine_state -> Prop) (SPF cfg cfgl lo n : Z) (v1 : vmc) (payload : list byte) (m0 m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> VAT psegs m (SPF + 504) v1 -> vmc_wf v1 -> mem_inv psegs m ->
  munch [(SPF + 504 + 16, SPF + 504 + 40); (SPF - 32, SPF)] m0 m -> wmono psegs m0 m -> stk psegs m lo SPF -> lo <= SPF ->
  u8ro psegs m (mv_prog v1) payload -> Z.of_nat (length payload) = mv_prog_len v1 ->
  (mv_prog v1 + mv_prog_len v1 <= SPF + 504 \/ SPF + 504 + VSIZE <= mv_prog v1) ->
  (forall (m' : word -> option byte), mv_frame_end v1 < mv_prog_len v1 ->
     VAT psegs m' (SPF + 504) (set_pc v1 (mv_frame_end v1)) -> u8ro psegs m' (mv_prog v1) payload -> stk psegs m' lo SPF ->
     munch [(SPF + 504 + 16, SPF + 504 + 40); (SPF - 32, SPF)] m0 m' -> wmono psegs m0 m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 (Z_to_bv 64 (mv_prog_len v1)) (Z_to_bv 64 (mv_frame_end v1)) x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U0_BODY) fc None m' (seg_rom psegs))) ->
  (forall (m' : word -> option byte), mv_prog_len v1 <= mv_frame_end v1 ->
     VAT psegs m' (SPF + 504) (set_pc v1 (mv_frame_end v1)) -> u8ro psegs m' (mv_prog v1) payload -> stk psegs m' lo SPF ->
     munch [(SPF + 504 + 16, SPF + 504 + 40); (SPF - 32, SPF)] m0 m' -> wmono psegs m0 m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 (Z_to_bv 64 (mv_prog_len v1)) (Z_to_bv 64 (mv_frame_end v1)) x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U0_TAIL) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 x10 (Z_to_bv 64 (mv_frame_end v1)) x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_U0_T98) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI MU WM ST LOS PB PL SEP K1 K2. unf. unfold VSIZE in SEP.
  pose proof (wf_prog_len v1 WF) as R1. pose proof (wf_frame_end v1 WF) as R2. pose proof (wf_prog v1 WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  vat_open V.
  (* ld a0 = prog_len ; sd a1 -> pc ; bltu a1,a0 *)
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_frame_end v1) (mv_prog_len v1)) as [LT|GE].
  - br_t Br. clear Br. eapply K1; [exact LT| vat_close; exact V| exact PB| exact ST| exact MU| exact WM| exact MI].
  - br_f Br. clear Br. eapply K2; [exact GE| vat_close; exact V| exact PB| exact ST| exact MU| exact WM| exact MI].
Qed.

(** ** tr_U0_tail: target_run+0x2ac4 — n = 0: straight to the teardown; n <> 0: counters, failed := 1, the FAIL line's
    dsl_vnote call (target_run+0x2af8, return to target_run+0x2afc) *)
Definition utail_vmc (v : vmc) (n : Z) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v + n) (mv_n_fail v + n)
      1 (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

Lemma tr_U0_tail : forall (Q : machine_state -> Prop) (SPF cfg cfgl n : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> 0 <= n -> mv_n_chk v + n < 2^64 -> mv_n_fail v + n < 2^64 ->
  VAT psegs m (SPF + 504) v -> vmc_wf v -> mem_inv psegs m ->
  (n = 0 -> evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                               F (Z_to_bv 64 P_TD_HEAD) fc None m (seg_rom psegs))) ->
  (forall (m' : word -> option byte), n <> 0 ->
     VAT psegs m' (SPF + 504) (utail_vmc v n) -> munch [(SPF + 624, SPF + 644)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_TD_HEAD) x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 (Z_to_bv 64 (SPF + 504)) (Z_to_bv 64 P_FMT_UNREACHED) (Z_to_bv 64 n)
                          (Z_to_bv 64 (mv_step_max v)) x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
           F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_U0_TAIL) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_U_S07_U0_proof ()) [] "#,]ep%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10p-0pB1000g0017S11Q!s%'g001Ug002_S12g003BS13g003`S14Q!s%1g004ES15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g004jS1=Q12Q13Q17!s\%>O1!tX%S1?g005LQ!t=$68S1@!t4$!t+&AO1S1BQ1<O2!sh'!t0$CO1S1DQ1<!s%bg006]S1Eg0079S1FQ!ud4!s%C@!s%$!t}&GO1!s/%H!s/%!s$9fMO2Q!tB%WS1IfNQ!tG6@!s/'!uy$JO1S1KO1S1LO1S1M!su-2g0084!si'!tW&!sy%!wN$OO2S1P!t@'8QS1QfL!s\%oS1RQ1Ig009KS1SfL!tj'!sU$!sA&:XS1TfMO1fN!sA&g00;fS!yF$<nS1VfMQ1IfR!u<1@!s%'!v2+W!s/'XO1S1YO2fNO4g00>6fOO1g00?CS1ZQ1VfO!t2$@GS1[Q11fRQ1QO3g00@aS1\Q1VfWg00AbS1]g00BdS1^fVfUfTfNfMfLfKfJfIg00D4S1_Q1;fSO2fHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9OJfPQ!sT$g00DZO2S1`fOg00EmS1aQ1<O1S1bfQg00FOS1cQ1VO1O7O3!{,%Q!{,$GXS1dQ!u'%T!u'$O1Q1UQ1Vf1Q1IfXQ1Y!uQ$H1S1efTfUO2!uy$IMS1fg00JQS1gg00K1S1h!}P%O2S1ig00KQS1j!}f'IfY!yJ4!w7+6!w+%kO1S1l!y='S1mO1S1nO2!sd3!z#+!yu$oO1S1p!s\,q!tp&L1S1rQ1iO1S1sO3fTf2!wY$LQS1tQ1VfUf3O3Q!x-%4O2Q!wo%]Q1]Q1^f\f[fZQ1`fSfRfQfPfO!w3%fYO2S1ufN!s5%Q1If\!vC$O2!wT+MUO2Q1u!s6+O7S1vfXO1O2fI!xF7OJfV!sT+PGO2fUQ1bf5Q!w}4!s+;i202m'pB1120g00Q\Q1gQ1iQ!wH/WQ!vl'WQ!vE%Q1sO3S1wfRO2Q1fQ1wfRfR!vE$ReQ1VfSO2Q!vL%SfS!s>$SnfUf5!y&$U;S1xQ1SfUO1!{u$VDfVf6O2Q1xQ1TfV!s=&WRfWf7!s=&vfW!s=&XbS1y!w9$g00YofT!w#&\O2S1z!w>/u!|5/!v^'!wF'F!y\'4!yt:4!sA7!sG5!s5A!s}2!sG/!sM5@!s+-!sP+oO1!s$~!s$72S1{!vD-7O1S1|O2S1}fD!z|0!#5\7JO1S1~!sw/S20O2O2S21!wB4!xB$S22!tD$23!{2+[!s6$4!t<E8O1S25!t<16!t<%7fC!t>-5!t1%8!|I+O!|I'!#3$3@!s%=!sM+!#9t$29O1S2:O1S2;O!ve2S2<!s3/=O2S2>!}V%W!}V'g00\@S2?Q1C!zO7!s5A!s>/:!t7,@!tW3!s$3S2Ag00\cS2BQ1CQ2AO2O3S2Cg00]Vg00^BQ2?Q1BQ1|Q2B!s/$FQ!s}$2O3!sA'Q!sA,19!sA-3Q1@Q!v5%DO1S2E!sH$HO1S2FQ2BQ2EQ2F!t?%GO4S2H!sF$6O1S2IQ1]g00_4S2JQ1<Q!s+@g00_!#:K%2Kg00`NS2LQ1<f?O2Q2KO4Q!s5%HO2S2M!s8/OO2S2N!sr'K!s<%Q23!s^&S2O!sQ+SO2S2P!tK1!sW'1{!sW+Q!sU&LO2S2R!t$48!sO+SO4!t&+TO2S2T!uU7!s_&fF!s^+U!s8&NO2S2V!t/47!sO&!t&+QO2S2W!s|9D!s|+X!s8&JO2S2Y!sN3A!sN+ZO4!t&$1b!wY=!s\'G!s\+[!vF'uO2!u$44!sM+\!u'+RO2S2]!w3:}!sW+^!sU&KO2S2_!tN3B!sN+`!v-,Q1z!tR,!u+7E!s\+a!s8&MO2S2b!sN3C!sN+c!u,+PO2S2d!u,921!zK1IO2S2e!s|3@!s|+f!w0%O4fVg00a0S2g!{Q%aPS2hQ1;!#>['Q1!xR$iO3S2j!#4u6!#9A1!s%12D!~h'k!~s,l!s,%mO1S2n!s=,oO2S2p!t14!t'$2!}5$q!sS,rO2S2sn010!s#$20000S2t!#5L1O7g00b=S2uQ1=Q1DO1S2v!v'$DQ2CO2S2wO2Q1[Q2vg00bWS2xQ1VQ2>O2Q2wO3dQ2uQ2gg00cYS2yO2S2z!sU$gg00d9S2{Q2CO1Q2y!sR&1=Q1hg00e9S2|!#E@$2}O1S2~Q2LQ2}Q1jQ!s?$Q2HQ2IO4O2S30!tR&~g00eeS31!s{%30O3dg00fVS32!wd%g`S33Q10Q1]!|0=!s+%fQ2e!y$&dQ!#3p$!~b+QQ2bQ!#3&/UO2S34!sh1[Q!#4k4!#;l']Q!#;C$!~o-!ta+aQ2_Q!{}%!~'E!#60$S35!t0/fZ!t$%!}j$!#5m'^Q2RQ2c!|}/!sS$]O2S36!}/3UQ2VQ2XO4Q!#4O9!uC00!uC-Q2YQ!#4:&O4fWf0fVQ1bfX!#Fk,2i211ypB0121Q!|K$Q!|F'g00hhO3g00iMS37Q1;Q2>g00j2S38Q2E!s7$GO3O3Q!sD'!tY&2IO2S39O3!{>-101Q2tg00j]Q2jQ2=Q2oQ2rQ2IQ2EQ2G!z4$1Q2oO2!s1'rO2O9O4g00kkfY!}w$g00lKS3:!#M_%!s;$3S3;Q1dQ3;O1O2Q!sC+Z!sC&<!sC$<O1!#K>%_!z4FZ!vZ$K!w;&OO4Q!yl,Q!wW$!z4/VO2S3=!sh035Q!#5:+!wo4^!z45P!x^-!y4'!z4E!|%%S3>!y_0[O2S3?!z7+!|>+^!|>$X!z74^O2S3@!z73!|F%a!{y0!uF=!z71!|F,O4fX!yo03?Q2iO3Q2pQ!#5O2fWQ1bfY!#NJ-f0!x<&[!x<&A!z^'z!sm$S3BQ2g!#55$f0O2S3C!#5/$!t<'6!sM$f0O3S3D!tW$!sD-!uu%_O2S3E!sN+!y=&d!y=FU!vA$KO4Q3=Q!#A=,ZO2S3F!sL'Q!xL$!yG/!wg$G!xB:b!xB&H!z2-!w84c!yX5!t$$XO2S3I!sz4_!sz&JQ2WQ35!ysIV!s[&!tK0f`O2S3L!ys+!tD$YO2S3M!sa'^Q2]Q3>!y}4c!t}%!t:8R!t:&N!zm-K!};'S3!vy,WO2S3!#E8:!v<-!zN1dQ2[!zN+]!zN%f1!zB8\Q1bf^!zB/i222BrpB1122S3Qf1!yx1@!zG&Rg00lkS3SO3S3T!#4s%1Q!#;[$!s1$g00mKS3UQ1;Q2iO2S3VO3S3WdS3XQ3Wg00n5S3YQ11Q3V!sY$!#=9%nSS3ZQ!s_%!vj%aO2O2S3[!{Z%\Q3SO3i231zpB0123f1Q1Qf0O6S3]!t|&!sg+!x'$1QO2S3^!s^$S3_g00o0S3`!tI$[!tI+Q3Zf0!sR&a!sR$!t,%S3bf0fag00oLS3cfag010_S3d!s0$1fQ1NQ1OO2S3eQ1RQ1QQ1NO2S3fQ1E!s4$O!#a{%QQ1PO2!#fm%3g!s/'h!sN'!s\$ig012NS3jg012j!t&%f1!tZ$000i242Ha!tf$4S3kQ3iQ3j!sf'!t'+!x+$4S3lf1Q2ug013Ng0144!t4'O2Q3feO1S3mQ3g!uw$rg014US3nO1g015AS3oQ!s3'aS3pQ11f1O2S3qg016?S3rQ11!sE$6]S3sg017AS3t!s;'7lS3ug018KS3vQ3vg018kS3wg019KS3xQ!sQ&Q3uQ!sG$Q!sB%oS3yQ11g01:ZS3z!ti$5O2S3{g01;=S3|g01;dS3}!z-'S3~O4g01<GS40O7S41Q1aQ3vO1Q3s!t57Q!tL9Q!tG$Q3~g01<gS42Q3{O4Q!sz%3!sz'g01=NS44!sh843!t&B{g01>2S45g01>!{`%!u>%NO2Q1;O3S46!tB&O7O8S47O8g01?<!s{,wO2S4!s;$^f0f2!#8Z$Q3SO2S49!|Q'1@Pf0f!xU$SO3dg01A<!vN%f1O3O4S4:i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!z8$8!|A&11!|>%3S4;!zB%f1O2g01A[S4<!s8&2O2S4=Q1Rf!#jR$!zb-!zh'8f0fef9fHO3i297__arith!tG$9i2:7__sat33!s7$:i2;!s7&2!s7$;!s=%O!t6$>O6!~&,a!y6%4?!~V%4@!u,$1Q4<!sJ,1f0O2S4A!sI$!uJ&2f1O3S4B!}V&4C!s>&1f0O3S4D!sd,2!{y$4E!t/&F!#iy%4F!sX&3f2O3S4G!#sr&1B6!t@%f1n20!#70&12!s-%0i2<1m!w$$<i2=1n!s1$=S4H!u/'C!vM$<!s+$=S4If0fc!xC&S4J!tC&c!wY&KfAf8O1!v=$2i2>1H!s1$>!s7%!s+->!t6$2!uM'RQ2yO3S4Lg01BVS4M!#>a%c!#>aEa!#<6&Q34!#Dx%!#;o'QQ2]!#>W&!#>m+!s+$!#;O2!#:~0b!#><3!#;Y'3O!#;4-!#=y83H!sw&3E!#=^&!#>r+^!#>a+!#=T/b!#=T33JQ2PQ3>!#A5%!t5/!u$7!#=$0NQ2U!#=$&S4Nf\Q2sf[Q1bf]!#<j-Q3XQ3WQ!#;[3Q3\!w[$!#;524O!sF'^!w{&PQ!#:u5a!sc-S4Qf0faQ!|9-4?!sc&R!|/34A!s@$Q1dQ4B!#zG'4S!s7$DO!t/'4E!sg&T!{g'T!sH$G!sY'g01C5!{`?!#NQ$i2?1x!s1$?S4U!t['S!{U$1!s+$?S4VQ4J!t+$KO1S4WQ3eQ3hQ3kQ3lQ3mQ3gp-0!sa$rQ3nO1Q!#:f+CVS4X!v;$qf1g01D4S4YQ11O1O4S4ZQ!#:q%!#9,9g01DRS4[!#9IU!#:e$!#z2%2S4\Q3|Q3~!#9T']O6S4^!#:UB4]!#:waQ42Q4\!tD&!#:o,E6S4_!s`7f3O6O8S4`O8O8Q48Q4:!#8}$!#8q$!#8h$!#8`$i2@4__p!#8n$@!wI&4;g01EZS4a!yP'b!#6I&!#4R%cQ4=f4!sD'd!#8h4!s+$@f0Q4afhf4f<fKO5S4e!#8k$!#8I$!#8U-!#5,0!#5?2O2!#5A$i2A1bn0112A01!#T]$f0!#6%&!s+$Ai2B2E!zV%Bf0O1Q1dQ3AO1Q!#NA$3CQ!#Mw$3Qf1Q3TQ!#5}0!~A%p!~A>]Q3_!}b,!#E8$Q3cfaQ3dfa!{<=1Q1gQ3ng01F7g01FcS4f!#Ag$GLS4g!s1%H5S4hQ!s%$g01HTS4iO1O1S4jO1S4kO2Q!s[$Q!sV$Q4jO2!s1'iO2O3O3g01I3O2!|S'O3!|U'Q!|P%!|F&f1Q!#DH$2O2O4!|OBQ!|J:41O6!{bD4!{W[!}3&@!}3+l!{g'!{Z:4O6!|+,!|xWg01I_!vC$lQ3{O3Q45Q!#C]'!t#+47O8!|eGC4__x!zu%C!|k011Q4bQ4<Q4=f3!#K#%If3f2O!$-5&EQ1Q!sA$!#Bj'4!sN$f4!#Bg8!}17C!}7+1RQ1SfdO1!t+&!s2$fef9f>fGfHO7!}I;!#Bx$mO6Q4@Q4HQ4IQ4JQ4K!#7`JQ!#7AC!#5qE!#6],!#4}F!#4u1Q4cQ!#4s&Q!#4U<Q!#4FbQ4L!~~&4OQ!#=b-!#=K&!vd$RQ4UQ!#;N$4WQ!$$z$h!#Bl6!#@L-OQ2P!#Bx%FQ2OO4S4n!#Vc%^O2S4o!sU'QQ3!#Z^1_O2S4p!t%7KQ2W!#WZ$4q!#Cp,!#AF3g!#CH2S4r!t'&\O2S4s!s}4!#\W$S4tQ34Q3N!sZ%uO4S4v!#ZgB]!sa&w!#CW/dO2S4x!#Zg0]O2S4y!sa'^Q3=Q3H!t9%z!sc0gO2S4{O2S4|!tC:d!tC&}Q3IQ3!w,$G!sK4!v34!#DS0TQ3JO4S4~!#ZX%aQ2sf`Q1bfb!#98&Q!#~J;!#~+-!$$81!s>/!s%%mO!#~++50O!#~=/O1S51!s952Q!#~M$52O2O3S53g01JBS54g01JnS55Q3S!#~;&F!$'l$56!#~C+!sy$!s_$7!sL'N!sD-0!#~a/2:O1S58Q1nQ2BQ!s/$!sb%9O5S5:Q2I!#KQ+!x~/4zQ!wg24}!w<1SfcO1O2S5;O2!wm+!w7%S5<O4S5=fa!sS'!#v-,!#ts+O2S5>!w\2O7S5?Q2uQ!#tU'53O2S5@!#tU&Q!#tP%sO2Q5@O3dQ!#t@&Q2{Q53!#t;-!#s{4!uh$O4O2S5A!#s{&Q31!s^%5A!#U7$KZS5BQ1V!tb'fb!#nf%4{Q38!vc$;Q59O3S5CO3S5DQ!#>`&!s%'kO1S5E!x`,FQ3oQ1>O1S5Gg01LkQ1;g01MT!s-%N2f0O1O4i2D2bspB012DS5HQ5;Q1<Q33Q1hg0!vM$IQ1?O2S5JQ1jQ!s4$g01O[S5Kg01PDS5L!xu$<Q57f0!~9=!s+$3JQ2T!#4v%G!#4v$5MQ!#4L+QQ3I!#4l0`O2S5N!y+1w!#Q7,!}N4h!#4[35OQ!#3,'4}!#3,,5PO4S5Q!#4@B!#6w$S5R!#3[/eO2S5S!#4@&!#7#+^Q3P!zZ$O4S5T!sY0hO2O2S5U!uD1qQ3MQ4tO4Q!#6G5!uR4!#3z/!#6[%S5V!#QT%5!yN+2sQ39O3faQ1bO5fcO4!#:D%?!xK$0Q5!xC$Wg01Q4S5XQ1Vfb!#5-$1YO2S5YQ1gg01RES5Zg01SJS5[!tX%g01TOS5\!}C%O1Q1gQ5ZQ!sE-U[S5]!sE=VkS5^!sE=X5S5_!sE=YCS5`!sE=ZTS5a!sE=[_S5b!sE1g01\nS5c!sJ+^3S5d!si3!sE,_BS5e!t0:Q1v!#4R&fO1S5g!tP5`OS5h!to=a]S5i!sE=bjS5j!sE=d6S5k!sE=eFS5l!uP=fTS5m!sE=gfS5n!t'55;O1S5o!v$4T!v$'pO1S5q!sv5i5S5r!t==jCS5s!uB=kUS5t!sE=lfS5u!sE=n9S5v!sE=oGS5w!sE<20RS5x!sE=1_S5y!sE1g022kS5z!#7^3!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%75F!#I|2!s$~!s$$S5{!sKE!s$qS5|!s95}!s95~!s93!s$~!s$~!s$~!s$~!s$~!s$<S60g0240S61g025;S62fc!sA$2!#?O326DS63!#?n;27PS64!sE3zQ5{g028]S65!sB%Q1rQ5ZO1O3!s$_S66Q5|Q5;Q5DfD!$Eu%5ZO1Q2L!tG$oO2O2g029lS67Q5D!#I&%nO2S68Q1IQ5Yg02;;S69Q5|O1S6:!sV$;[S6;Q1<!sY$!#C#$I!$03%4{O2S6<!#TV$!$bN%Q68!s]$<9S6=Q4{Q58Q59O3g02=DS6>!tB&O6g02>VS6?!s7$Q1YQ5|!$2m&!tb$@O5O5O:g02?^S6AQ5WO1O;!#^6'5=faQ!#TA3!#XwB@!#XwH!sV/!$g$+6B!y>/C!yQ5D!s95E!#Y6%6EO2O3S6FQ54Q!#Y+2@!$nc$6GO1S6H!#Xn+!sw$!s]$I!#Y45!tP$!#Y4%58!s8$BO1S6J!#Y4%6J!sb%KO5S6L!#Y4/!#PV/n!#Q;,!$Vr%Q5pO2!#SV%S6MQ4pQ4u!#|W$5<O4S6N!#X}5!s%-2lO1S6OO1S6PO1S6Q!v1+2S6R!#Y=46S!#Y=/6FO2S6T!#Y=15>O2Q6T!#Y=26F!#Y=@!uq$O4O2S6U!#Y=-!s^$6UO3dQ!#Y8D6KO3S6VO3S6WQ5FQ5HQ5pQ!#X?$!#X/,Q5KQ!#W}'6I!#W}'!#V&-5TQ!#Tx4!#]D1d!vH%XO2!#U7'!#TY$S6Y!#T\/5>!#T\A6SO2S6ZQ!#TW&5YQ66Q5}Q5pQ6W!#3/7q!~'$67Q6W!#3&$6JO2S6[!#3&$Q69Q5}O1S6\O2Q!~x%6W!~x,6<!z7%!~m+[O2Q!~h+6KO3Q!~c$!sK$6Q!~^$6J!~^$}!~^&!t>%]!~^%Q6AQ6Z!~Y0!z<$!y]4!~YF!~_2!~YD!s%%7O1S6^!~3/_!s3/`O!~S4a!s95b!~f'b!}K%c!~f62DO1!~=-a!~['d!~[7`!~[4_O1S6e!~['e!sb%fO5S6g!~[66!#^},4r!#\1+4t!~a'fO2!#kI%!~X,!#dT7!~=1h!~=6i!~=1cO2S6j!~=26RO2Q6j!~=4c!~=Bg!~=+k!~=0cO1Q6k!~=Jf!#<1$l!~:'f!~:Cd!#c97!#br1!~40T!~4'm!#6Y,nQ5NQ5P!w#%!~:26R!~:CiO2S6o!~:3{Q5fQ6l!~:8g!~:+l!~:&eO2S6p!~:-{O1!~7,l!~71e!~7/p!~70f!~7+e!~7-e!~7${!~7'eO2!~4-o!~4$3YQ1<g02@gS6qQ5;Q4xO2S6r!vY$[Q1<f0!tS,!#yu&O2O2S6s!$4L%AS6t!sn%!sP0cO1!#@7&!sy$u!s\%vQ!sT;fd!sH%wQ6t!u%$<Q6wO2Q6vg02AnS6xfd!#mc'O6!#AE25;O2Q!t4'yQ6>!tS'!s:$6!uD%Q6yQ6wO3e!s5'r!s5%g02CBS6zg02CjS6{!v$&3S6|g02DVS6}!v;'!sq,|Q6wQ1<eO3!#5s%i!~B1!yu$!zY&!#iC0!zY0v!zY%O2!#iW%O4S6~!zP'fbQ6h!zC$fc!#6jA!#6R4!#7,9!$vY$S70O1S7!s0$2!#6/173O!#6B274!#6B%74O2O3S75g02E_S76Q6{!#5y%!#t&-!si$!$sb+!sA01!sA0!$t@+|!t$%7O4S78!#64/!v/%!#=YC6s!#=J3!va$!#Ac5@Q6PO1S79!uZ+2S7:!w02O7!#69/75O2S7;!#692hO2Q7;!#69275!#69@!uX$O4O2S7<!#69-!s^$7<O3dg02FKS7=!yB$!#r<$!$h]E3NQ34!#n#$4s!#qc$7>!zH,!#5o4e!ur%?!#5o'!sG%faO2S7@!t&05R!#|P,!#oN3i!$Cy3!#FY'!#BC2v!tD'A!#xa%O4S7BO4S7C!#r6B!#t7$S7D!sx/ffO2S7!$DY'!#8U+^Q3I!y$$O4S7F!sY0iO2S7GO2S7H!t30!$$R&f0O2S7IQ4}O4!}t,!us>!#rC0!#t^$S7J!zD&cQ7:fbQ1bfd!$iS0E1tpB012EQ6zQ6{Q6XQ5SO3Q6sf0O5!#6&%6qQ6mQ5SO2S7KQ!#7C7!x8$ffO2O2S7L!#7C'7M!#6m3Tfd!#7C'!sy%N!s\%OQ!sT;!#8C%7PQ7M!#7C%7PO2Q7OQ6xfe!#<O'!#7>46mO2Q!t/'QQ6>!tN'!s:$!#6K&7QQ7P!#7>+7K!s5&!v1&!uq$3S7RQ6}!v#'!sb,RQ7P!#7//j!wm&!yd/7FQ!xW:!#:#/!vb-SO2!xk+!x5%S7T!x89!#79B!$wc:@Q!#7+$U!#6n4V!s95W!#7%&W!#6#$XQ!#6|-!#Qr-!sd$!#6a+!sA0U!sA&!#6f$Y!#QQ;!#3<77L!#3,+7@Q7B!#As$7TO4S7Zfc!#6i3@Q!#6a0[!{j4!#6a0XO2S7\!#6a17:O2Q7\!#6a3X!#6aAY!#6a']!#6a/XO1Q7]O3dQ!#6\SHQ3=!#6\%y!#6\%^Q!#5}+QQ7!$%A$S7_!#6H'bO2S7`!v{1D!#~v,!#3S3j!#6H4p!zs:vff!vw%a!#;A%O4S7b!$jXC!#8q'|!#60$!xX,^Q3M!{]$!$Sc1jO!$Sc2!$&90!|N&fO1fg!|N%cO2Q4q!$&E/!uf=!#6;0!$&j&O4S7dO4fdQ7[fcQ1bfe!#6;-!#66/7?Q7EO3Q7Lf0O5!~h+!zT$!z54!#Qf<!#Ak7!#Qf=!~6/!%&X+7eO1S7f!}t/g!~,1!s$5S7h!~?'h!~?%ig02GUS7jQ55!#Q=5!sy$!#BB9f!sA&59O4S7k!~D&!}Y8!u>'6OO1S7lO1S7!$9b+2S7n!vZ$g02HAS7ofdg02IES7p!x`$Ifi!$,Q$7qQ6:O2S7rO1g02JDS7sQ7SO1O3S7t!#QF,7u!~P1iO2S7v!~P3[O2Q7v!~P4i!~PBk!~P+w!~P0iO1Q7w!#B3$KDS7x!#QK-d!#OZ%7GQ5CO3S7yQ5Fg02LVS7zQ5F!#:h%7S!z`$7tQ1?!#QU5!|v5!~x2!|;3T!|;,!#6S,`Q!}u'!{`&!tj&[!#QF$c!#QF$0!#QF37uO2S7{g02MSS7|!$xn$7q!$'f25\!#BY$!$%73Q5]!s@<^!s@<_!s@<`!s@<a!s@<b!s@3!zk'5d!s@<e!st57A!t&6h!tD<i!s@<j!s@<k!s@<l!tx<m!s@<n!st;!#?w$O2O1S7}!uW-?!sk6r!t,<s!t{<t!s@<u!s@<v!s@<w!s@<x!s@<y!s@3zQ60Q61Q62!s@$!#rY4Q63!u`;64!st55{Q65!s=%!#rJi7~Q5|Q7}Q7yQ7SfF!#[047}!~1%ug02NeS80Q5FO2S81Q67Q7y!#64%nO2S82Q7r!#[6%7y!xd'!#Gb&7GO2!#r>082!#[>$7G!#r9&Q6>!ss&!#[>$i!#r/+!#q|%<Q6AQ7{O1O;g02ODS83!~|+7~fFO5!$Vk'Q7qO!$W'$IQ7qQ69g02PPS84Q7~!wS'PO!#ty$QYS85Q1VfeQ!#8Z'j!#8Z$86Q6:!zt$87!zn$cO1S88fEg02RkS89g02SGS8:!se%86!y,4\!#@e$!yG6]!s@<^!s@<_!s@<`!s@<a!s@<b!s@3!#4T,!s@;e!st57a!t&6h!tD<i!s@<j!s@<k!s@<l!tx<m!s@<n!st;!#C}$O!x^$;!sC4T!sw<r!s@<s!u/<t!s@<u!s@<v!s@<w!s@<x!s@<y!s@3!#4`,f!#4`;!u`:64!st5!#4`$!s=$!#4`i8<Q5|Q8;g02TVS8=Q88O1fG!#4g48;O2S8>!#Aq$!sA&g02UZS8?Q!sl$O2Q8>O3eQ2uQ80Q8=Q8;!u7$:O7!%d-$Q7ofeQ87g02V`S8@!t;$O3O2g02WeS8AQ1VffQ1Ifk!#34%B!w&4\fg!wD:]!s@<^!s@<_!s@<`!s@<a!s@<b!s@3!~]-!s@;e!st;1v!t6<h!s@<i!s@<j!s@<k!s@<l!u+<m!s@<n!uF<S!s@'S8C!sC4T!sw<r!s@<s!u/<t!s@<u!s@<!w5=w!s@<x!s@<y!s@3!~i-g!~i<!u`:64!st5!~i%!s=$!~ikD!~i$C!w\-I!w|&!$WP$O1S8EfH!~z6CO2S8F!~z0Q8?Q!sx$O2Q8F!~u1C!u+$89O;g02Y1S8G!~{&f!#>n%8B!#>d%Q8@Q8EO1O3Q8Bg02Z7S8H!s~%Q8EO3O4g02[>S8IQ1Ifl!#3<%JQ69Q!$AYU!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%060!#\P6!s$~!s$~!s$~!s$~!s$~!s$ZS8KQ6:!#O;$\LS8LQ1>Q8@!#8X2hO1fi!#8X$!#:,$f2Q49O6!%K7&IQ8J!#7_$2g02\lS8MQ1Ifm!#7=%NQ!t5'Q!t0;iO1!#gu$!t0'S8Of3!t3,I!t3$N!t3$Q8O!#Q'%g02^:S8PQ11Q1Ifn!sN$Y!#bS$8QO2!#Q9%n!tV$!s=&Rg02^VS8S!s=$Q6:!#9C%_9S8TQ1[Q11Q8R!s]&nO2!&-1$a!&'p$8UQ1=!s1&Vg02`;S8W!t4&p!t4/X!uc?lO1fm!uc1Yfpg02aGS8ZQ2L!$G['8!%p,$!$<1%8\!tW$1!t_&1O1Q8UO5S8]f3f2g02bJS8^!u:'X!tc&!sn$_O3!%=e%!vI$Q8XQ8!wb$`!sL%!$E2%8aQ4<Q3j!s+&3jO2S8bO2S8cO2f1Q8^Q8aQ8cQ6;!so,1|!w0%8_!s1$S8d!tH&IQ1n!s9&eO2S8fg02beS8!%Px$!&+e&0!sI$!#k~$S8h!ti$_f1O6Q!xG%8fQ8dQ8S!uB$Q1|O3O4O6Q8^Q3jQ8bQ89!s2&3j!s2$9O4S8iO4S8jO4!xI$cBS8kfp!t$$`Q8]O4eO7g02dDS8l!v%%fp!s>$Q!#?6$q!zw&m!zwEmO1fn!|%07!|%3m!|%&Q!{|%r!t'&n!t'EnO1fo!y?1of8!{|3n!{|&o!{|&Q!{w+sQ!{l-s!z^/pQ8S!s8$!{g&Q!{b,p!sS&!{b'8UQ8VQ!{M+u!sm/q!u4?qO1fr!u41rfuQ!zl%Q!zg,q!s}&!zg$s!zg3qQ8rO2S8t!sL%!zg'uQ!zQ-u!zQ1q!zQ,s!z>&v!sd%!zF%wQ!zA+8h!t0$s!z-/wQ8vQ8S!ta$!z--!yd$Q8kfu!sY$t!y_'Q8l!tt%!uR$O4Q8^!u8/fv!uP&xQ8xO3S8y!sD3qO2S8zQ8zO3S8{Q!|~%|O2!{7$^Q8yQ8!$SP&8xO!vX$!sM$!s:'zO2Q8i!tl%9!{W$eJS8}fvQ!&6b18xQ8z!&6T%Q1gg02fMS8~g02gQQ!#3q'!t^$90!#3q2O4Q1rQ8~O1O3S9!s'$2eQ92g02hUS93Q!&7w4w!&7w'w!&7w/94frfr!yf&w!yf-95!y]6sO1ft!y]'S96fwQ8]Q91f1f0fOQ49O<Q1fQ94frQ7ofrQ7pQ95O1Q96O3O3g02i`S97Q1Vfsfs!#bw+x!tG,O1S98!tI6tO1fu!tI,9fOO6!&9f%sQ7ofsQ98Q99O3O3Q7oft!t',y!t'/!t$6uO1fv!|&+3Q1?!x<$?f0O2S9!%r'$?f0Q7ofu!s|,z!s|BvO1fw!s|,!$-{'|!#~6<!#|s04o!%42%LQ1<fgO2S9;!s8/nO2S9<!%lc-rO2S9=!#u$>wO1fxO2O2S9>!$8_2sO2S9?!tZ9!sH%e!#~?%S9@!s8&mO2!#~t;{!%m79pO2S9A!t09c!t0+B!su1vfwO1O2S9C!t@/5!%:1%9DO!%mfG!t2$f!t2+E!t2/!v6%!%:%-!}2$!%-R'!&-C&j!tO/7@!sq&G!$&o3{O2S9HO!&-C?d!tY+I!ws4S!ws/J!tC0`!s[&!xz,oO2S9L!t38!wW0!%:{0!sa$hO2S9!%>e,4p!t+&!$QT%O4S9OfuQ7nftQ1bf1!$'&S@!$'&?@Q7eO1S9P!#G0,9!$RS+!s$:S9R!$&k%9RO2O3S9SQ!$&f:!st$!$6+8!tD$2O3Q6!ui$T!$&f%!ug$!vV&!$5A-!$&V-9U!v-$Q7of1!~t,{!#?7$9VQ6\O2S9WO1Q7sQ9>!#7Q$!&%/,S9Y!$&G/9SO2S9ZO!$&G1nO2Q9Z!$&G29S!$&G@!u@$O4O2S9[O!$&G,!s^$9[O3dQ!$&B01!$$V%9HQ6VO3S9\Q5FQ!$&=-9>!yP$9X!$&=J!s+/9NQ9!&=$%9L!#4a$!#3q+!#4W6xO1fy!{b%]!#4W2tO2S9^!t-1EQ9!{_=|!#483!~5+!}/3vfx!xL%_O2Q!~4%!#3]C!#7=/!~\&y!#3S+!#78+!#3I&kO2Q9K!#383|O!$7%2!#6f&!~u0!v9-`O2Q9BO4Q!#6N9!uy0!~Z6iO2Q!#6:&O4fv!$-K&n!$-K$u!$-K:9!{J$aQ!$-F$1Q9V!#eR3\!#7W$!#el5]!s@<^!s@<_!s@<`!s@<a!s@<b!s@3!#m9,!s@;e!st59C!t&6h!tD<i!s@<j!s@<k!s@<l!tx<m!s@<n!u:6J!t&5!#>f$O2O1S9b!sk4r!t,<s!t{<t!s@<u!s@<v!s@<w!s@<x!s@<y!s@3!#ly,w!#7x$!uF363!u`;64!st5!#ly$!s=$!#lyi9cQ5}Q9bQ9\Q9>f?!#la49!%ox$!$-6$9\!#9v$6JO2S9dQ9W!$-6%9\!xF'!$-6&9HO2!$m_09d!$-6$9H!$m_-{!$m_,{!$m_+!$mT%<Q6AQ9aO1O;Q!$-1$!~g$9cf?!$-1-9VO!$-1&9VQ69Q84Q9!$~4'P!u8%5Q1Vf2!#<5+|!#<5%eQ6\!zG%f!zl$]O1S9gfAQ89Q!$,u$2Q9e!x\4\!#7l$!xv6]!s@<^!s@<_!s@<`!s@<a!s@<b!s@3!#4',!s@;e!st59_!t&6h!tD<i!s@<j!s@<k!s@<l!tx<m!s@<n!u:6`!t&5!#>:$O!xb$h!sk4r!t,<s!t{<t!s@<u!s@<v!s@<w!s@<x!s@<y!s@3!#4',x!#4';!u`:64!st5!#4'$!s=$!#4'jiQ5}Q9hQ8=Q9gO1f@!#4,5hO2S9!$sq%!#yh,!sb$O2Q9j!#yh/9h!u,$!$,_/2Q9fQ8@!t1$O3O2Q!$,U$3Q1If}!~b&k!vn4\fy!w0:]!s@<^!s@<_!s@<`!s@<a!s@<b!s@3!~=-!s@;e!st;1v!t6<h!s@<i!s@<j!s@<k!s@<l!u+<m!s@<n!uF<IQ1SfyO1fzO2!sG8T!sa'S9l!s~4r!t@<s!u6<t!s@<u!s@<!w<=w!s@<x!s@<y!s@3!~\-y!~\<!u`:64!st5!~\%!s=$!~\km!~\$l!x$1T!x$/S9nfA!~r6lO2S9o!~r5m!~r&o!~r1lO!$,\&Q!$,W'3!#>F%9k!#><%Q8@Q9!%{9$9kQ8H!st%Q9n!#jL$IQ1If~!#34%pQ8KQ6\!#j&<TfzO1f{O!#v@>9p!tH%!#m=%p+01@!t-&q!t-E{O1!#O2$!t-'S9r!#v>39q!t1$Q9rO!#m@1p+01A!sL$Y!#VC%s!#j_$!sA+YO2!s@&tQ8S!s;'Q6\!#mT09t!sY+!#kp$!#mW3p+01C!sv/u!uN?~O1!v$$!uQ1v!sk%8ZQ8\Q2!#i+$!$\j-!&|]+9wO2S9x!#v689y!#nH09u!tn+!#FP$z!#nK19uQ9vO2S9{!sO+9w!#[Q$|!#nN,!s3$!#nN+9u!#nN'9z!#nN$9}!v$,IQ6J!s<&~O2S:0!#n\/9uQ9z!#n\,:0Q9}!wH&C!s`&!#n_1!tg&uQ9{Q9y!#nb'!u3$!sB&y!{&'p+01D!y}%:1!y}D!wQ%!wX$AO!#uJ>:1!{34E!t4&2!t4HA!t4%B!xf0:3!#uS3:!y\%Q:3!{97FQ!{-1F!z6-:4!vd&F!{-7:4!sY+!{->H!sv/5!uIBD!uI%E!uI16!sn%!zI3:5!t1+!zI$:7!zI2:5Q:6O2S:8!sO+!zI&:9!zI-!s3$!zI,:5!zI+:7!z3%::!sg,!z>$;!z>0:5Q:7!z>/;Q::!vX&H!z>=H!s_$8!z>/!u$$!ud'!#u}3p+01I!#v$$:<Q:<O3S:=!sG6qO2S:>Q:>O3S:?!#v'$:@!#v'':=Q:!#De$1Q:<!#v'$!sM$!s:'>!#v'0Q8}!t#&!#tl0:<Q:>!#v%&91O3S:AeQ:AQ!#u?6p+01J!#uB&!s3&!#uE,:B!xf$f?!yO,J!yO/C!yF9F!yF%G!yF'S:D!sa%9y!#uT&A!#uT'!t2&Q7of?Q7pQ:CO1Q:DO3O3Q97Q1V!sx$f@!#RM'p+01K!tT,O1S:E!tV9G!tV%H!tV,FfA!#u^&!s}$Q7of@Q:EQ:FO!#ua%A!t70L!t7/!t49H!t4%IO!#uj/!#u`0B!s{0M!s{EI!s{%JO!#ui-!%9V&j!&u#%p+01NO2S:Gg02l2S:HQ58!%A}%9w!%Au%!|j'IO2S:!}G$!%%i'=Q1?O1S:LQ2gQ:Lg02lZS:MQ1Vf2f0Q5E!#d%%?Q7o!s8$7zQ5EQ3UQ1Cg02mZQ28!~l$2S:NO3O2Q1a!sy&O!&ly/0!sm-!v$0O!#6Y%PQ69Q5~O1S:QO2O1g02nB!t+$S:RO3S:SO2S:T!%'N':U!%&x1!v%$Q:!#ZD$!sD%5GQ:RQ5GQ1[Q!uY'Q!uT&!s^0O!vB%2S:V!uj3Q:Vf0!uP$!uH4:TO3i2F1l!ta$FQ3YQ2gQ3SQ!&hB$!t@'f!ur0:VQ!uF%W!sy;!uW%g02oBS:X!u5$?!#pD0!ua%!vV%YQ:QO2S:ZO1S:[O2!sP%!v319wO2S:!}f$]O2Q:R!s%$XQ1<!t+%!&ER%:^!sc$O1!s,':[Q:]Q!%-]$:^!&8I%!sB%!#:K%<Q:]Q:[g02o_S:_Q:ZQ:\!#7Y%!s2%:\!#:t/N!u8$!u''`O2Q:Z!#78%N!s>&3O4S:a!#7Y&!sh$!#5V%!u8$bO4O6O3O4O8Q2u!xR%O2O8!|{%!uu%:[!w'&c!s6&]!s6$O3Q3`Q1?Q:SQ1?!wj'L!$$I%!wl,3!w00P!w0&d!u'$O1S:e!st%2O3i2G1o!ww$GQ2u!yu$TO2Q:Wf0O!&<;$>!z/&!tS$5EO4g030j!s8&Y!#Lk3\!~R%!#M08]!sC?^!sC?_!sC?`!sC?a!sC?b!sC6!#Tn+!sC?e!s}>1v!tB?h!sC?i!sC?j!sC?k!sC?l!uA?m!sC?n!u^?IQ1S!sF&p+01KO2!sM;T!sM=!#UD+!t9-S:f!sF4s!uX?t!sC?u!sC?!ws@w!sC?x!sC?y!sC6!#U_+!sC'!#Ub7!wV>64!s}85{Q65!s@+!#Uki:gQ5~Q:fQ5EQ:]!#nN6:fO2S:h!#US3!s`$O2Q:h!#US+5E!sM%!s1$Q8=Q:fO1O3e!#7,&[Q:]Q:_Q:\Q:Z!#7$&\!s5&:b!#6M&!#7:$a!#6B'<O6Q:Ng032<!#=a$!%?W3:GO2!#<E%S:iQ6>p!#<W+6!#<H51Q:i!#<31!s9$!#>^%!#>V9:cO2S:j!%@A%!sy5K!sy5K!sy<!sn%!#}2$:G!%Xh+:IO3S:kO3S:lQ6=Q:GQ58!s<$!u@'g033H!tA&l!x#$NO5S:mQ!ti/!s5$Q:L!%AW'p+01P!$%$<!$%41F!$#8-zO2S:n!s8-p!#PH$S:o!$9`,p+01FO2S:!%Z-:!#3%&K!#3%$L!wt%q!$+81p!#Ha$S:r!ti9!ta%x!$5{&:s!s],AO!$9o;p+01O!$9r8p+01DO2S:t!t99v!t9+u!s{1v!uC&O2S:v!tI/9?!sW&wO!$9xLy!t5+x!t5/!vH+!$9{,p!#RD$S:!&M%,!sk%}!tU0^!sw&z!$,l2!v+$O2S:{O!$:%?w!tb+|!x94S!x95}!wF4fu!sh+~!u4/CO2S;0!tC8!wy3!$-`5{O2S;1!u_-!%B|$S;2!$-t&S;3p+01IQ9Up!#VE$bf2!%>FV!s>2!sS2!%>F'L!#^N';4!s1'O1S;!'QG/!s$7S;!%=W$CQ;6O2O3S;7Q7jg034W!$:S5!sv$!%Y<,!u8$!'CK$!sK-4!sK&:IO4S;!%YK&!v0'!v}&!%Xf07lO1S;!%I''S;:O2S;;!vZ'Q:S!$:B,;<!$:B/;7O2S;=O!$:B09UO2Q;=!$:B2;7!$:B@;!%Xp';!$zp%!$:B$!s^$;>!$:B42!#6A&{Q:kO3!#5e$!#Gb%!$:/R;2Q;1!z#%;0!#50$!#44+!#4{9L!{h%M!{h$;?!#4{5HO2S;!%YJ0:xQ:o!{^?P!#4Y3!~J+!}A3v!tT&O2S;AO2Q!~L%!#3{C!#7v/!~t,M!#3q+!#7n+!#3d&~O2Q:~!#3S6!$'x$!uY0s!#388!vN1BO2Q:uO4Q!#6{9!v33!~k6|O2Q!#6g&O!#Ap$!$@E&UQ39O!{]'!$:S8;<O2S;Cf0Q6AQ;C!$-v,2Q:P!#Cw3\p!#8A&!#D<5]!sC?^!sC?_!sC?`!sC?a!sC?b!sC6!#Lh0!sC;e!s}8:v!t36h!tP?i!sC?j!sC?k!sC?l!u2?m!sC?n!uO9}!s40q!s_6r!s|?s!t{?t!sC?u!sC?v!sC?w!sC?x!sC?y!sC6!#K|0KO1O!#K|;!u{:!#K|$!s}4!#K|'!s@$!#K|i;Df@!$9E-:!&pU&IQ!#`2$84Q;D!u;'!$9E-3Q:eQ5c!#`B$;EfB!$9'+3Q:d!vJ4!~O$L!vg:]!sC?^!sC?_!sC?`!sC?a!sC?b!sC6!~O1!sC;e!s}8;!%Mk7!tP?i!sC?j!sC?k!sC?l!u2?m!sC?n!uO9B!s40!%Mq7!s_-S;F!sF4s!t~?t!sC?u!sC?v!sC?w!sC?x!sC?y!sC6!~R1L!~R?!v|:!~R%!s}4!~R+!s@$!~RkGQ5~Q;FQ8=Q;EO1!$-#6;FO2S;H!#WR3!sb$O2Q;H!$-#/;F!u0$!$9s/3Q:eQ8@!t1$S;I!$9v,!#zO&Q!#eA$;J!w'4\p+01M!wH:]!sC?^!sC?_!sC?`!sC?a!sC?b!sC6!#330!sC;e!s}>!#Ef$!tB;h!sC?i!sC?j!sC?k!sC?l!uA?m!sC?n!u^?!#FO&M!#FO$NO!#dF@!sM9!#3t0!t9&S;K!sF4s!uX?t!sC?u!sC?!ws@w!sC?x!sC?y!sC6!#3t0M!#3t>!wV:!#3t$!s}4!#3t'!s@$!#3tjLQ5~Q;KQ;EfB!#3o5KO2S;M!#3o4L!#3o%M!#3o0!#A3$!$:p04!#qw%;J!#qj%Q;IO3Q;JQ8H!so%Q;E!$:k+p+01R!#4%%NQ8KQ:Q!$/6+;I!yO%O!$:T3;N!t+%!$2G,S!sl&P!sl&;!%1?4;P!s\$Q;!%1?&!#uv/TQ:`O!$1l,T!#~g$:QO2S;Q!#v$%T!#v$+!$1l+;Q!sY+!#~/$!$1l7V!sv/RQ;O!s;%8ZQ9xQ!${?4!$8z$;S!$1W0;R!st+9wO2S;T!$1W1!t$$O2S;U!tE,q!#Yz$V!$1W,!s3$!$1W+;RQ2I!us%;T!'m%$;W!sg,IQ9w!s<&XO2S;YQ!%/s32I!%/s';Z!tT$T!$1u,;YQ;W!va&V!ss&!$1u5V!s_$UQ;S!$1u'!vH-;S!yL/W!x^&[!x^,!$8]2;[!y<4!+<h$S;\!s\,!$8&2;\!y<?Y!y<2Y!xD/]!uY&Y!y<8]!sY+!y<>[!sv/^!ur&[Q!xv4^!sV+!xv%!%6$2!sb$O2S;`!t#,!xv&a!xv/!%5m0;^!xv,_!x`&b!sg+!xk%c!xk,;Z!t6$!%5M-;cQ;b!u}&[!xX=[!s_$`!xX0!ud/!$7O7\!$7O$;dQ;dO3S;e!sG6qO2S;fQ;fO3S;g!$7O$;h!$7O';eQ;h!$$c%;d!$7O$!sM$!s:'f!$7O7!+>63;dQ;f!$7O/;ieQ;i!$7O;]!$7O-]!$7O/;jp+01Xf@!xt,]!xt/kQ;!s;&;S!$7%&B!$7%'!sd&Q7o!$6e$;k!#6r%!$7%-Y!$5p1^!t-,O1S;lQ;IfB!$6[-YQ7ofAQ!s@$O!$6[%!$5^0_!si/!#83$!$683C!sX0`!sX4!$5m+35CQ;;g036LQ:HQ13!+E]$;mQ2?Q;m!#iM,@!#hu,!s%422O!#ha;nO1S;oQ2BQ;mQ;o!{r%pO2Q1F!'7Y$;!yR$rO2S;sQ1!&9O3F!#jD6!s%4!&TP-!tR5tO2S;u!$5`';v!&9Z2;rQ;!%<d$;v!$1u%;uO2!sG0!#xk$;;!#al$S;wQ6xQ;:Q;r!&8Y,;wQ;u!&9=+;s!s5&!#a{$;;Q38Q1CQ1!w:$lQ1CQ;mQ58Q;pQ1_Q58Q1QO2O5!#>u$xg037TQ;;Q;p!t2/xQ;u!&9e-p+01c!#ev<!#f&1y!#vz1NO2S;!s;3UO2S;z!&3f$;{!s>,YO2S;!%3#'!#i=9^!#Eu$_!#e6&!#i:1ZO2S;}!tl9!sK+L!#rJ&;~!s;,TO!#w:?b!#w:<WO2S<0!t<<J!t<'<1!s~1v!uF&!#ha-KQ:r!sT&2O4O4S<3O4S<!#w@Gp+01M!t;+!+///!vQ&S<6O2S<7Q2\O4S<8!s^,XO2S<9!sw'^!s?,QO2S<:!t8,;!%2R%<;!tm%<!t53bO2S<=O2S<>!tzBK!tz+?!xZ4S!xZ7!sh4I!sh+@!wW/VO2S<!%#:A!xB&!#kn4p!#yi%<B!wZ-!%2t%<CO4S<D!#l0+\Q!#t&$[!#w^@!&6E-!#wF-!s+$;n!#3U,<E!#3h3<F!#vw%<!+Du$<Gg038]!&5n5!sc$2O3!~1$S<H!&A4/!yZ/<<Q!wd2!wI+;uO2S<IQ!vp$<AQ!ud%S<JO4S<K!uj%!#6<2@Q;!&A=-<L!v15!&A@1<GO2S<!#K]%!#w1';;O2Q<M!#w12<G!#w1@<!+:a'<NO!#w1,!s^$<N!&A@V<CQ<B!y'%<A!#4X$<OQ!#3_+!#4K9_!zo%`O2S<P!#4N7[O2S<Q!t:15Q;z!ze?!+,B4!}`+!|H3v!tT&!sS$!}Y'R!#vbC!#7I%S<S!~+3`O2O2S<T!#38%UQ!#7G+!#3',RO2!yG$O4S<V!si3c!si%!+;C0;~Q7IQ<1O4Q<!$&=Ec!}`;PO2S<XQ<2O4S<Y!tP%Z!}R%]Q!zG%\Q1bf3!&B85;xQ;u!&B,+!t6%!{J'!{'7!&Lw<!$&G4!#?+1@!s+1!sP/M!~J/[!s3/\O!~j4]!s95^!~}'^!~}%_g039IS<`!&MT8!si$!&B68!t?$!&lh/<[O1S<a!$Qq%<a!t0%bO4S<c!&Mr;;{Q!#=];!#5i-!v+-7!#Ck42S<d!|O&S<eO4Q;}Q!#;S$fQ1bQ!#4?$gp!#4?7!s%$2mO1S<h!sw/ip!#4GC_O2S<!&mW2<LO2Q<!&mW3<_!#4GAc!#4G'!&mW/!s^$<k!#4GJ!#4$$7_O4Q<QQ!~,1<VQ!|h5<!|h,!{z%!{w+i!{w@!&K1$;u!$=:+<bO3O3S<lQ<d!%0_%<!&l#,!#F5%uO2g03:5Q!{z3!s+$6G!xJ3S<m!~%$!sn+;tQ!s9%g03:SS<nQ;u!z/$bO3Q6>!sF+6!}b2!xm&!xF7!}bC!}J2!}b5!s%%X!u+/!+bw3S<p!s95q!}F'!#TJ$<rQ!}A/!|~0p!}A0!$5W-!t:$!}A-Y!}9&1Y!s{%sO4S<t!#=w0f!#=wG!#A70!sv$2S<u!#7h%!#>1&S<v!#6K$w!|p9@Q!|h1x!|hErO2S<y!|h3iO2Q<y!|h4r!|hBt!|h+z!|h0rO1Q<z!|hQ<eO4S<{!|k'S<|Q1bQ!#9=,x!|DF<=!|D-s!|D%}Q<u!|D'}!|D3<=O2!wE&Q<uQ<nQ<=!{Z$s!{Z$!we-!{\3!wY&!w:7!{\F!#:F-:!zv/!'?73S=0!{1&=0!z4$=1!{10;q!zn-~!zn&77!zq'Q!zq'Q!sc%2O4S=3!zq<!s8&8Q!#KM-<7!#@T%Q<>Q!zQ%!#8@:!+Za,=4O2S=5!zQD=1O2S=6!zQ3xO2Q=6!zQ3=1!zQA!uQ$!zQ$=7!zQ/!s^$=7!zQ?!z/%!u}0!#BG07!#H^$O4!#8;5!#Ac61YO2S=8!yr%!#8X,S=9!#8[+!v?%!{=C6!{=,=2!{=$=:Q<6!{=&=:!tH0_!+:>$=;O2S=<!sM8!{d'!w<$!#fH$=<!{d$6Q58!t2$!{d&!ss%O6!#bz&!u[&O1Q=!#R-$g03;]p!#Fo%6!|5$!#Yq1=4Q2I!#9a$!#[B+2p!#ZK&!#Z+%2pO!$B;&=5Q39O3S==g03<>!sg+!#Xm&==Q2p!#Xm2d!x5K<T!x5-=9O4S=>!wT?!#PV6!#Dq4!s%M!sV$!+qn-S=?!~S3!sC/!+pg3S=A!~p'!+pR$=Bg03=I!$Hu,5!$Hp-=!+pR-3Q1~O1S=!uG$=?O1S=DQ2BQ=CQ=D!st%EO2S=F!#E/5<!#[m%!wr$S=G!#A<'=>O4S=H!vb%!#D57!#=}/!vS$!+g&+!uT3IO2S=J!{}7S=K!#3A0BO2S=L!#3A1=5O2Q=L!#3A3B!#3AAF!#3A'M!#3A/BO1Q=MO3dg03>5!#:h8!v9+==O2!v60!v3%!{?,8Q=C!s2$E!}~%N!~^9!t5,!vv'!sPB=KO2!#ShT2Q<X!#Sh%!$KI%<Q!#<y$=OQ7!+XQ0<SQ!#Zn+!#P-6d!#S%3!}-+!#5y2vp+01`!#S%&!#Qk$=P!#S%C!#Ue&!#R;1!+Tv$=Q!$Jh$!#Uw+^Q=QQ<1O!$Ja5dO!#]c,!uU%5!uI8!#>[$O2Q<?!#UJ-!u}A!#S,/<:!#<,%O4S=R!y$%^!x=&]Q1bf4!#8G5==Q2p!&}4$2Q!x?;=OQ=GQ!vV'!t&+f0!t%>1Q=NQ=Jg03?AQ=4Q=I!~Z$E!#q^%=IO2O5O4O5f{f3fsfA!$#i$f3Q=8g03@JQ5Z!$'H3\g03@g!$4A%_O1!$4-%!s0$^!s0+_!s0+`!s0+a!s0+b!s0+d!s0+e!s0'!#YJ'!$23%!s0$i!s0+j!s0+k!s0+l!s0+m!s0+n!sv+!#cd&!#[s+Q<P!#6:'!$/g$!sY$t!s0+u!s0+!t[,w!s0+x!s0+y!s0'!$-:$!s0$3!s0+4!s0+5!s0&OOS=SO!$/A8]Q!sA<^!sA=_!sA=`!sA=a!sA=b!sA4!$7a+!sA=e!sw<1v!t:=h!sA=i!sA=j!sA=k!sA=l!u3=m!sA=n!uN=S!sA=T!sw=r!sA=s!u3=t!sA=u!sA=!w@>w!sA=x!sA=y!sA-!$5c^!t#'!$7`+!t#%!$7^7!vO<64!sA4!$7Z%!s>&!ts64e!,D2%3Q=8Q=S!s721!#44$!#3,%O4ef5f4fBO6OBi2H3sfEpB212HOB!s$%!s4%i2I4Heqm!s4$Ii2J2m0!s2$Ji2K2WM!s2$Ki2L2MU!s2$Li2M3dWD!s3$Mi2N3dSC!s3$Ni2O9diet_hull!s9$Oi2P3dHd!s3$Pi2Q3dH!s@%Qi2R3dHa!s3$R!sf%!sY%!sR%!sK%!sD%i2S2C!+Z]$Si2T2MI!s2$Ti2U2H!u>%U!uF'!s+$Ii2V2m!+L?$V!s+$K!s+$L!s+$M!t<A!sDFS!s+$T!s+$!tH'!tb%J!s+$!t<~!x$,!s-,!s:+!+B@;pB0122!+OYBW3N!+OZ%Wf0O1i2X1si2Y1en200112X01021112Y1112=!s]$XOBi2Z2R!+b}$Zi2[2R!sw%[i2\2R!t1%\!s+$!v5&!+P8%XQ!,II$WfVfUfO!,D{+!|1%fT!,He:!,N,+OJfQ!sT%g03B1O2fPQ1bfR!#?4,3ei2]2K!+TH$]i2^2K!uY%^!s+$Ti2_2WF!s2$_i2`1V!s1$`i2a2B!#?p$ai2b2B!sg%bi2c2N!sg%ci2d3SPB!s3$di2e3SP!s@%ei2f3x3!sY%fi2g3x3!s@%gi2h3x29!s3$hi2i3x!+H<%ii2j3x26!s3$ji2k3x2!sg%ki2l3x1!sM%li2m3x1!+Hv$mi2n3x1!sZ%ni2o3x15!s3$oi2p3x14!s3$pi2q3x1!#Q~$qi2r3x1!uQ%ri2s3x1!t6%si2t3x1!tw%ti2u2x!tv%ui2v2x!tA%vi2w2x!t@%wi2x2x!t?%xi2y2x!t>%yi2z2x!t=%zi2{2!+jV%{i2|2fc!s2$|i2}1!w=%}!s+$<i2~1v!s1$~!s+$=i304cfglpB0130i313cfg!s3$1i323SP!se$32i331Q!s1$3o").
Qed.

(* ------------------------------------------------------------------ *)
(** ** pure facts of the header function (11-15 D17b/DP/Sp/P_frame_hdr.v l.42-76, over the site's definitions) *)
(* ------------------------------------------------------------------ *)
Lemma hbyte_range : forall pl payload pc, 0 <= pc <= pl ->
  0 <= fst (hbyte pl payload pc) < 256 /\ pc <= snd (hbyte pl payload pc) <= pl.
Proof.
  intros pl payload pc H. unfold hbyte. destruct (Z.ltb_spec pc pl); cbn [fst snd].
  - pose proof (zbyte_at_range payload pc). lia.
  - lia.
Qed.

Lemma frame_hdr_fun_bounds : forall pl payload pc0, 0 <= pc0 <= pl ->
  0 <= hdr_raw pl payload pc0 < 256 /\ pc0 <= hdr_pc pl payload pc0 <= hdr_fe pl payload pc0 /\ hdr_fe pl payload pc0 <= pl.
Proof.
  intros pl payload pc0 H0. unfold hdr_raw, hdr_pc, hdr_fe, frame_hdr_fun.
  pose proof (hbyte_range pl payload pc0 H0) as [R1 P1].
  destruct (hbyte pl payload pc0) as [raw pc1]; cbn [fst snd] in R1, P1.
  pose proof (hbyte_range pl payload pc1 ltac:(lia)) as [R2 P2].
  destruct (hbyte pl payload pc1) as [lenb pc2]; cbn [fst snd] in R2, P2.
  destruct (lenb =? 255).
  - pose proof (hbyte_range pl payload pc2 ltac:(lia)) as [R3 P3].
    destruct (hbyte pl payload pc2) as [lo pc3]; cbn [fst snd] in R3, P3.
    pose proof (hbyte_range pl payload pc3 ltac:(lia)) as [R4 P4].
    destruct (hbyte pl payload pc3) as [hi pc4]; cbn [fst snd] in R4, P4.
    destruct (Z.leb_spec (lo + 256 * hi) (pl - pc4)); lia.
  - destruct (Z.leb_spec lenb (pl - pc2)); lia.
Qed.

Lemma hdr_post_wf : forall v payload, vmc_wf v -> mv_pc v <= mv_prog_len v -> vmc_wf (hdr_post_vmc v payload).
Proof.
  intros v payload WF LE. pose proof (wf_pc v WF) as R1. pose proof (wf_prog_len v WF) as R2. unfold zu64 in R1, R2.
  pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as (A & B & C).
  destruct WF; split; cbn; try assumption; unfold zu64; lia.
Qed.

(* ------------------------------------------------------------------ *)
(** ** the loop's counting function (11-15 D17b/DP/Sp/P_tr_U0.v l.20-77) *)
(* ------------------------------------------------------------------ *)
(** one iteration: the count increment *)
Definition ucnt (pl : Z) (payload : list byte) (pc : Z) : Z :=
  let '(raw, pc', fe) := frame_hdr_fun pl payload pc in
  if raw =? 255 then (if fe =? pc' then 1 else if Z.lor (zbyte_at payload pc') 8 =? 8 then 0 else 1) else 0.

Lemma ucnt_range : forall pl payload pc, 0 <= ucnt pl payload pc <= 1.
Proof.
  intros. unfold ucnt. destruct (frame_hdr_fun pl payload pc) as [[raw pc'] fe].
  destruct (raw =? 255); [| lia]. destruct (fe =? pc'); [lia|]. destruct (Z.lor (zbyte_at payload pc') 8 =? 8); lia.
Qed.

(** strict progress of a header read inside the program *)
Lemma hdr_fe_gt : forall pl payload pc, 0 <= pc < pl -> pc < hdr_fe pl payload pc.
Proof.
  intros pl payload pc H. unfold hdr_fe, frame_hdr_fun.
  unfold hbyte at 1. replace (pc <? pl) with true by (symmetry; apply Z.ltb_lt; lia).
  pose proof (hbyte_range pl payload (pc + 1) ltac:(lia)) as [R2 P2]. destruct (hbyte pl payload (pc + 1)) as [lenb pc2]. cbn [fst snd] in R2, P2.
  destruct (lenb =? 255).
  - pose proof (hbyte_range pl payload pc2 ltac:(lia)) as [R3 P3]. destruct (hbyte pl payload pc2) as [lo8 pc3]. cbn [fst snd] in R3, P3.
    pose proof (hbyte_range pl payload pc3 ltac:(lia)) as [R4 P4]. destruct (hbyte pl payload pc3) as [hi8 pc4]. cbn [fst snd] in R4, P4.
    destruct (Z.leb_spec (lo8 + 256 * hi8) (pl - pc4)); lia.
  - destruct (Z.leb_spec lenb (pl - pc2)); lia.
Qed.

(** V after one iteration: the header decode, then pc := frame_end *)
Definition ubody_vmc (v : vmc) (payload : list byte) : vmc :=
  let v1 := hdr_post_vmc v payload in set_pc v1 (mv_frame_end v1).

Lemma ubody_wf : forall v payload, vmc_wf v -> mv_pc v <= mv_prog_len v -> vmc_wf (ubody_vmc v payload).
Proof.
  intros v payload WF LE. pose proof (hdr_post_wf v payload WF LE) as W1. unfold ubody_vmc.
  pose proof (wf_frame_end _ W1) as R. destruct W1; split; cbn in *; try assumption.
Qed.

Local Ltac fix_ret :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?q)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 q)) with (Z_to_bv 64 q) by (symmetry; apply ret_pc_even; [lia| reflexivity])
  end.

Section Body.
  Hypothesis dsl_frame_hdr_spec_r2 : dsl_frame_hdr_spec_r2_stmt.

  (** ** tr_U0_body: target_run+0x2a70 .. +0x2ab4: [jal dsl_frame_hdr], the count test, into the common end +0x2ab8 *)
  Lemma tr_U0_body : forall (Q : machine_state -> Prop) (SPF cfg cfgl lo n : Z) (v : vmc) (payload : list byte) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> 0 <= n -> n + 1 < 2^64 ->
    stk psegs m lo SPF -> lo + 32 <= SPF -> mv_prog v + mv_prog_len v <= lo ->
    VAT psegs m (SPF + 504) v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> hdr_pre (SPF + 504) v payload ->
    mv_pc v < mv_prog_len v ->
    (* exit 1: another header to walk *)
    (forall (m' : word -> option byte) (y1 y10 y11 y12 y13 y14 : word), hdr_fe (mv_prog_len v) payload (mv_pc v) < mv_prog_len v ->
       VAT psegs m' (SPF + 504) (ubody_vmc v payload) -> u8ro psegs m' (mv_prog v) payload -> stk psegs m' lo SPF ->
       munch [(SPF + 504 + 16, SPF + 504 + 40); (SPF - 32, SPF)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg cfgl y1 x3 x4 x5 x6 x7 (Z_to_bv 64 (n + ucnt (mv_prog_len v) payload (mv_pc v))) x9 y10 y11 y12 y13 y14
                    x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
             F (Z_to_bv 64 P_U0_BODY) fc None m' (seg_rom psegs))) ->
    (* exit 2: the walk reached prog_len *)
    (forall (m' : word -> option byte) (y1 y10 y11 y12 y13 y14 : word), mv_prog_len v <= hdr_fe (mv_prog_len v) payload (mv_pc v) ->
       VAT psegs m' (SPF + 504) (ubody_vmc v payload) -> u8ro psegs m' (mv_prog v) payload -> stk psegs m' lo SPF ->
       munch [(SPF + 504 + 16, SPF + 504 + 40); (SPF - 32, SPF)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg cfgl y1 x3 x4 x5 x6 x7 (Z_to_bv 64 (n + ucnt (mv_prog_len v) payload (mv_pc v))) x9 y10 y11 y12 y13 y14
                    x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
             F (Z_to_bv 64 P_U0_TAIL) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_U0_BODY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB N0 N1 ST LO SEPP V PB MI PRE PCLT K1 K2.
    pose proof PRE as (WF & AL & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc v WF) as R3. pose proof (wf_prog_len v WF) as R4. pose proof (wf_prog v WF) as R5. unfold zu64 in R3, R4, R5.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as (HB1 & HB2 & HB3).
    pose proof (hdr_fe_gt (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as HG.
    (* the common end target_run+0x2ab8, reached with the count register = n + ucnt on every path *)
    assert (T98 : forall (c : Z) (mq : word -> option byte) (z1 w10 w12 w13 w14 : word), c = n + ucnt (mv_prog_len v) payload (mv_pc v) ->
      VAT psegs mq (SPF + 504) (hdr_post_vmc v payload) -> mem_inv psegs mq ->
      munch [(SPF + 504 + 16, SPF + 504 + 40); (SPF - 32, SPF)] m mq -> wmono psegs m mq ->
      u8ro psegs mq (mv_prog v) payload -> stk psegs mq lo SPF ->
      evt psegs Q (MS (plregs SPF cfg cfgl z1 x3 x4 x5 x6 x7 (Z_to_bv 64 c) x9 w10 (Z_to_bv 64 (hdr_fe (mv_prog_len v) payload (mv_pc v)))
                           w12 w13 w14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 P_U0_T98) fc None mq (seg_rom psegs))).
    { intros c mq z1 w10 w12 w13 w14 -> Vq MIq MUq WMq PBq STq.
      eapply (tr_U0_t98 Q SPF cfg cfgl lo (n + ucnt (mv_prog_len v) payload (mv_pc v)) (hdr_post_vmc v payload) payload m mq F fc);
        [lia| lia| exact Vq| apply (hdr_post_wf v payload WF); lia| exact MIq| exact MUq| exact WMq| exact STq| lia| exact PBq| exact PL| exact SEP| |].
      - intros m' LT V' PB' ST' MU' WM' MI'. eapply K1; [exact LT| exact V'| exact PB'| exact ST'| exact MU'| exact WM'| exact MI'].
      - intros m' GE V' PB' ST' MU' WM' MI'. eapply K2; [exact GE| exact V'| exact PB'| exact ST'| exact MU'| exact WM'| exact MI']. }
    unfold plregs, P_VH_OFF, P_VH_END, P_FNV_BASIS, P_U0_BODY in K1, K2, T98 |- *.
    (* add a0,sp,504 ; jal dsl_frame_hdr *)
    zstep. zstep.
    eapply evt_cut.
    { eapply (dsl_frame_hdr_spec_r2 SPF (SPF + 504) v payload lo m F fc); [exact V| exact PB| exact MI| exact PRE| exact ST| lia| lia| lia]. }
    intros ms' (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & ST1).
    fix_ret.
    vat_open V1. unfold hdr_post_vmc in V1. vmcbn_in V1.
    set (raw := hdr_raw (mv_prog_len v) payload (mv_pc v)) in *.
    set (pc' := hdr_pc (mv_prog_len v) payload (mv_pc v)) in *.
    set (fe := hdr_fe (mv_prog_len v) payload (mv_pc v)) in *.
    assert (UC : ucnt (mv_prog_len v) payload (mv_pc v) =
                 (if raw =? 255 then (if fe =? pc' then 1 else if Z.lor (zbyte_at payload pc') 8 =? 8 then 0 else 1) else 0)).
    { unfold ucnt. subst raw pc' fe. unfold hdr_raw, hdr_pc, hdr_fe. destruct (frame_hdr_fun (mv_prog_len v) payload (mv_pc v)) as [[a b] c]. reflexivity. }
    (* ld a1 = frame_end ; bne raw,s7(255) -> +0x2ab8 *)
    zstep. zstep.
    destruct (Z.eqb_spec raw 255) as [E255|N255].
    2:{ (* not a VM frame: no count *)
        br_t Br. clear Br.
        apply (T98 n); [rewrite UC; replace (raw =? 255) with false by (symmetry; apply Z.eqb_neq; exact N255); lia
                       | vat_close; exact V1| exact MI1| exact MU1| exact WM1| exact PB1| exact ST1]. }
    br_f Br. clear Br.
    (* ld a0 = pc ; beq fe,pc' -> +0x2ab4 count *)
    zstep. zstep.
    destruct (Z.eqb_spec fe pc') as [EQ|NE].
    { br_t Br. clear Br. (* +0x2ab4: addi s0,s0,1 *) zstep.
      apply (T98 (n + 1)); [rewrite UC; replace (raw =? 255) with true by (symmetry; apply Z.eqb_eq; exact E255);
                             replace (fe =? pc') with true by (symmetry; apply Z.eqb_eq; exact EQ); lia
                           | vat_close; exact V1| exact MI1| exact MU1| exact WM1| exact PB1| exact ST1]. }
    br_f Br. clear Br.
    assert (PCLT' : pc' < mv_prog_len v) by lia.
    (* ld a2 = prog ; add a0 = prog + pc' ; bltu a0,a2 -> UBSan handler (not taken) *)
    zstep. zstep. zstep. br_f K2b. clear K2b.
    (* snez ; seqz ; xor ; beqz -> handler (not taken) ; beqz prog -> handler (not taken) *)
    zstep. zstep. zstep. rewrite (ptr_guard_xor (mv_prog v) (mv_prog v + pc')) by lia.
    zstep. br_f K3. clear K3.
    zstep. br_f K4. clear K4.
    (* lbu a0 = prog[pc'] ; ori ; beq (b|8),s4(8) -> +0x2ab8 no count *)
    destruct (nth_error_in payload pc' ltac:(lia) ltac:(lia)) as (b & NB & ZB).
    pose proof (u8ro_read psegs _ (mv_prog v) payload pc' b (wa (mv_prog v + pc')) PB1 NB ltac:(lia) eq_refl) as RD.
    pose proof (zbyte_at_range payload pc') as BR.
    pose proof (Bytes.lor_lt_pow2 (zbyte_at payload pc') 8 8 ltac:(change (2^8) with 256; lia) ltac:(cbn; lia)) as LR. change (2^8) with 256 in LR.
    zstep. zstep. zstep. rewrite <- ZB.
    destruct (Z.eqb_spec (Z.lor (zbyte_at payload pc') 8) 8) as [B8|NB8].
    - br_t Br. clear Br.
      apply (T98 n); [rewrite UC; replace (raw =? 255) with true by (symmetry; apply Z.eqb_eq; exact E255);
                      replace (fe =? pc') with false by (symmetry; apply Z.eqb_neq; exact NE);
                      replace (Z.lor (zbyte_at payload pc') 8 =? 8) with true by (symmetry; apply Z.eqb_eq; exact B8); lia
                     | vat_close; exact V1| exact MI1| exact MU1| exact WM1| exact PB1| exact ST1].
    - br_f Br. clear Br. (* +0x2ab4: addi s0,s0,1 *) zstep.
      apply (T98 (n + 1)); [rewrite UC; replace (raw =? 255) with true by (symmetry; apply Z.eqb_eq; exact E255);
                            replace (fe =? pc') with false by (symmetry; apply Z.eqb_neq; exact NE);
                            replace (Z.lor (zbyte_at payload pc') 8 =? 8) with false by (symmetry; apply Z.eqb_neq; exact NB8); lia
                           | vat_close; exact V1| exact MI1| exact MU1| exact WM1| exact PB1| exact ST1].
  Qed.

  (** ** the whole do-while: iterate [tr_U0_body] (fuel = any bound on prog_len - pc) — 11-15 P_tr_U0.v l.215-273 *)
  Fixpoint uloopv (fuel : nat) (v : vmc) (payload : list byte) (n : Z) : Z * vmc :=
    match fuel with
    | O => (n, v)
    | S f => let n' := n + ucnt (mv_prog_len v) payload (mv_pc v) in
             let v' := ubody_vmc v payload in
             if hdr_fe (mv_prog_len v) payload (mv_pc v) <? mv_prog_len v then uloopv f v' payload n' else (n', v')
    end.

  Lemma ubody_facts : forall v payload, vmc_wf v -> 0 <= mv_pc v < mv_prog_len v ->
    mv_prog (ubody_vmc v payload) = mv_prog v /\ mv_prog_len (ubody_vmc v payload) = mv_prog_len v
    /\ mv_pc (ubody_vmc v payload) = hdr_fe (mv_prog_len v) payload (mv_pc v)
    /\ mv_frame_end (ubody_vmc v payload) = hdr_fe (mv_prog_len v) payload (mv_pc v)
    /\ mv_pc v < mv_pc (ubody_vmc v payload) <= mv_prog_len v.
  Proof.
    intros v payload WF PC. unfold ubody_vmc, hdr_post_vmc. cbn.
    pose proof (hdr_fe_gt (mv_prog_len v) payload (mv_pc v) PC). pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)).
    repeat split; try reflexivity; lia.
  Qed.

  Lemma tr_U0_loop : forall (fuel : nat) (Q : machine_state -> Prop) (SPF cfg cfgl lo n : Z) (v : vmc) (payload : list byte) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> 0 <= n -> n + Z.of_nat fuel < 2^63 ->
    mv_prog_len v - mv_pc v <= Z.of_nat fuel ->
    stk psegs m lo SPF -> lo + 32 <= SPF -> mv_prog v + mv_prog_len v <= lo ->
    VAT psegs m (SPF + 504) v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> hdr_pre (SPF + 504) v payload ->
    mv_pc v < mv_prog_len v ->
    (forall (m' : word -> option byte) (y1 y10 y11 y12 y13 y14 : word),
       let '(n', v') := uloopv fuel v payload n in
       VAT psegs m' (SPF + 504) v' -> u8ro psegs m' (mv_prog v) payload -> stk psegs m' lo SPF ->
       munch [(SPF + 504 + 16, SPF + 504 + 40); (SPF - 32, SPF)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg cfgl y1 x3 x4 x5 x6 x7 (Z_to_bv 64 n') x9 y10 y11 y12 y13 y14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
             F (Z_to_bv 64 P_U0_TAIL) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 n) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_U0_BODY) fc None m (seg_rom psegs)).
  Proof.
    induction fuel as [|f IH]; intros until x31; intros SP0 SPB N0 NF FU ST LO SEPP V PB MI PRE PCLT K; [exfalso; cbn in FU; lia|].
    pose proof PRE as (WF & _ & _ & _ & PL & PCPL & PP & SEP).
    pose proof (wf_pc v WF) as R3. unfold zu64 in R3.
    pose proof (ucnt_range (mv_prog_len v) payload (mv_pc v)) as C.
    pose proof (ubody_facts v payload WF ltac:(lia)) as (E1 & E2 & E3 & E4 & E5).
    eapply (tr_U0_body Q SPF cfg cfgl lo n v payload m F fc); try assumption; try lia.
    - (* iterate *)
      intros m' y1 y10 y11 y12 y13 y14 LT V' PB' ST' MU' WM' MI'.
      cbn [uloopv] in K. replace (hdr_fe (mv_prog_len v) payload (mv_pc v) <? mv_prog_len v) with true in K by (symmetry; apply Z.ltb_lt; exact LT).
      eapply (IH Q SPF cfg cfgl lo (n + ucnt (mv_prog_len v) payload (mv_pc v)) (ubody_vmc v payload) payload m' F fc);
        [exact SP0| exact SPB| lia| rewrite Nat2Z.inj_succ in NF; lia| rewrite E2, E3; cbn in FU; lia
        | exact ST'| exact LO| rewrite E1, E2; exact SEPP
        | exact V'| rewrite E1; exact PB'| exact MI'| | rewrite E3, E2; exact LT|].
      + destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8). split; [apply ubody_wf; [exact A1| lia]|].
        rewrite E1, E2, E3.
        pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)). repeat split; try assumption; lia.
      + intros m'' z1 z10 z11 z12 z13 z14.
        destruct (uloopv f (ubody_vmc v payload) payload (n + ucnt (mv_prog_len v) payload (mv_pc v))) as [n' v'] eqn:EU.
        intros V'' PB'' ST'' MU'' WM'' MI''. rewrite E1 in PB''.
        eapply K; [exact V''| exact PB''| exact ST''| | eapply wmono_trans; [exact WM'| exact WM'']| exact MI''].
        eapply munch_trans; [exact MU'| exact MU''].
    - (* done *)
      intros m' y1 y10 y11 y12 y13 y14 GE V' PB' ST' MU' WM' MI'.
      cbn [uloopv] in K. replace (hdr_fe (mv_prog_len v) payload (mv_pc v) <? mv_prog_len v) with false in K by (symmetry; apply Z.ltb_ge; exact GE).
      eapply K; [exact V'| exact PB'| exact ST'| exact MU'| exact WM'| exact MI'].
  Qed.
End Body.

(** what the composition needs about the walk's result — 11-15 P_tr_U0.v l.310-336 *)
Lemma uloopv_facts : forall fuel v payload n, vmc_wf v -> 0 <= mv_pc v < mv_prog_len v -> 0 <= n ->
  mv_prog_len v - mv_pc v <= Z.of_nat fuel ->
  n <= fst (uloopv fuel v payload n) <= n + Z.of_nat fuel
  /\ vmc_wf (snd (uloopv fuel v payload n))
  /\ mv_prog (snd (uloopv fuel v payload n)) = mv_prog v /\ mv_prog_len (snd (uloopv fuel v payload n)) = mv_prog_len v
  /\ mv_pc (snd (uloopv fuel v payload n)) = mv_prog_len v
  /\ mv_h (snd (uloopv fuel v payload n)) = mv_h v /\ mv_n_chk (snd (uloopv fuel v payload n)) = mv_n_chk v
  /\ mv_n_fail (snd (uloopv fuel v payload n)) = mv_n_fail v /\ mv_step_max (snd (uloopv fuel v payload n)) = mv_step_max v
  /\ mv_arena (snd (uloopv fuel v payload n)) = mv_arena v /\ mv_budget (snd (uloopv fuel v payload n)) = mv_budget v.
Proof.
  induction fuel as [|f IH]; intros v payload n WF PC N FU; [cbn in FU; lia|].
  pose proof (ubody_facts v payload WF PC) as (E1 & E2 & E3 & E4 & E5).
  pose proof (ucnt_range (mv_prog_len v) payload (mv_pc v)) as C.
  pose proof (ubody_wf v payload WF ltac:(lia)) as WF'.
  assert (EH : mv_h (ubody_vmc v payload) = mv_h v /\ mv_n_chk (ubody_vmc v payload) = mv_n_chk v /\ mv_n_fail (ubody_vmc v payload) = mv_n_fail v
               /\ mv_step_max (ubody_vmc v payload) = mv_step_max v /\ mv_arena (ubody_vmc v payload) = mv_arena v /\ mv_budget (ubody_vmc v payload) = mv_budget v)
    by (unfold ubody_vmc, hdr_post_vmc; cbn; repeat split; reflexivity).
  destruct EH as (H1 & H2 & H3 & H4 & H5 & H6).
  cbn [uloopv]. destruct (Z.ltb_spec (hdr_fe (mv_prog_len v) payload (mv_pc v)) (mv_prog_len v)) as [LT|GE].
  - specialize (IH (ubody_vmc v payload) payload (n + ucnt (mv_prog_len v) payload (mv_pc v)) WF' ltac:(lia) ltac:(lia) ltac:(rewrite E2, E3; rewrite Nat2Z.inj_succ in FU; lia)).
    rewrite E1, E2, H1, H2, H3, H4, H5, H6 in IH. rewrite Nat2Z.inj_succ.
    destruct IH as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11).
    split; [lia|]. split; [exact I2|]. repeat (split; [assumption|]). assumption.
  - cbn [fst snd]. rewrite Nat2Z.inj_succ. rewrite H1, H2, H3, H4, H5, H6, E1, E2, E3.
    split; [lia|]. split; [exact WF'|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
    repeat (split; [reflexivity|]). reflexivity.
Qed.


(* The 11-15 P_fr_lib.v lemmas (wbelow .. spriv_frame, minv_reframe) come from the BUILT DU twin
   D17b/DU/Tr2/Sp/P_fr_lib (      ,         ); udecZ_length from the BUILT DU PA_model (        ). *)

(* ===================================================================== *)
(** ** 11-15 D17b/DP/Sp/P_fr_u0.v l.37-49 (pure) *)
(* ===================================================================== *)
(** "(prog[pc] | 8) != 8" is "prog[pc] is neither      (0) nor ALLOCS (8)" *)
Lemma lor8_cases : forall b, 0 <= b < 256 -> (Z.lor b 8 =? 8) = ((b =? 0) || (b =? 8))%bool.
Proof.
  intros b Hb.
  pose proof (byte_cases (fun c => Bool.eqb (Z.lor c 8 =? 8) ((c =? 0) || (c =? 8))%bool) ltac:(vm_compute; reflexivity) b Hb) as E.
  cbn beta in E. apply Bool.eqb_prop in E. exact E.
Qed.

(** a pure MD step evaluated: continue with its value *)
Lemma implMD_bind_eval : forall {rc : runConstT} {A B} (m0 : MD PState bptr DslZlib.zt DslZlib.zobj A) (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (d : DS) (a : A) (d' : DS) st Q ms,
  m0 d st = Monad.mret (a, d') st -> implM psegs (k a d') st Q ms -> implM psegs (bindD m0 k d) st Q ms.
Proof. intros rc A B m0 k d a d' st Q ms E H. unfold implM, bindD, Monad.mbind in *. rewrite E. cbn [Monad.mret ebind fst snd]. exact H. Qed.

(** the FAIL branch's D-state update keeps [vm_wf] (11-15 P_fr_u0.v l.209-210, as a lemma over a small context:    ) *)
Lemma vm_wf_fail : forall (d : DS) (n : Z), vm_wf d -> 0 <= n -> d_n_chk d + n < 2^63 -> d_n_fail d + n < 2^63 ->
  vm_wf (sd_failed (sd_n_fail (sd_n_chk d (d_n_chk d + n)) (d_n_fail d + n)) true).
Proof. intros d n WF N0 B1 B2. destruct WF; constructor; dvcbn; try assumption; try lia. Qed.

Section FrU0.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis dsl_frame_hdr_spec_r2 : dsl_frame_hdr_spec_r2_stmt.
  Hypothesis note_siteP_r2 : note_siteP_r2_stmt.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).

  (* ------------------------------------------------------------------ *)
  (** ** 11-15 D17b/DP/Sp/P_fr_loop.v l.51-72: everything the walk wants, out of the opened invariant + the context (r2 UBSan:
      frame 1312, AddrU) *)
  (* ------------------------------------------------------------------ *)
  Lemma minv_machine : forall F K (d : DS) st m c LA LBL,
    spctx_ok F K -> dconst K d ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    vmc_wf c
    /\ ATOP + 65536 <= ac_sp F /\ AddrU.img_hi + 65536 <= ac_sp F /\ ac_sp F + 1312 <= 2^47 /\ ac_sp F mod 16 = 0
    /\ ATOP <= ac_lo F /\ ac_lo F + 65536 <= ac_sp F
    /\ 0 < blk_addr (ac_buf F) /\ blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP
    /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ blk_addr (ac_buf F) < ac_cfg F /\ ac_cfg F <= ac_pay F.
  Proof.
    intros F K d st m c LA LBL (AOK & C1 & C2 & C3 & C4 & FB1 & FB2 & KR & KS) (DP & DCF & DR & DT & DSM) V REL WF CH HP.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR.
    rewrite <- DP, <- DCF in *.
    split.
    - eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      exact (proj1 (VAT_lengths _ _ _ V)).
    - unfold zlength in *. repeat split; lia.
  Qed.

  (** the header decoder in the two vocabularies — P_fr_loop.v l.140-160 *)
  Lemma hbyte_fetchZ : forall prog p, Forall (fun b => 0 <= b < 256) prog -> 0 <= p ->
    hbyte (zlength prog) (to_bytes prog) p = fetchZ prog p.
  Proof.
    intros prog p FB Hp. unfold hbyte, fetchZ. destruct (Z.ltb_spec p (zlength prog)); [| reflexivity].
    rewrite zbyte_at_to_bytes by assumption. reflexivity.
  Qed.

  Lemma fetchZ_snd : forall prog p, p <= snd (fetchZ prog p) <= Z.max p (zlength prog).
  Proof. intros prog p. unfold fetchZ. destruct (Z.ltb_spec p (zlength prog)); cbn; lia. Qed.

  Lemma frame_hdr_fun_hdrZ : forall prog pc, Forall (fun b => 0 <= b < 256) prog -> 0 <= pc ->
    frame_hdr_fun (zlength prog) (to_bytes prog) pc = hdrZ prog pc.
  Proof.
    intros prog pc FB Hpc. unfold frame_hdr_fun, hdrZ.
    rewrite (hbyte_fetchZ prog pc) by assumption. pose proof (fetchZ_snd prog pc) as R1. destruct (fetchZ prog pc) as [raw p1]. cbn in R1.
    rewrite (hbyte_fetchZ prog p1) by (try assumption; lia). pose proof (fetchZ_snd prog p1) as R2. destruct (fetchZ prog p1) as [lenb p2]. cbn in R2.
    destruct (lenb =? 255).
    - rewrite (hbyte_fetchZ prog p2) by (try assumption; lia). pose proof (fetchZ_snd prog p2) as R3. destruct (fetchZ prog p2) as [lo p3]. cbn in R3.
      rewrite (hbyte_fetchZ prog p3) by (try assumption; lia). destruct (fetchZ prog p3) as [hi p4]. reflexivity.
    - reflexivity.
  Qed.

  (** what the walk wants besides the V chunk — P_fr_loop.v l.166 (r2 UBSan: V at SPF+504, the dsl_fetch guards) *)
  Lemma l0_pre : forall F K (d : DS) st m c LA LBL,
    spctx_ok F K -> dconst K d ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) ->
    u8ro psegs m (mv_prog c) (to_bytes (d_prog d)) /\ hdr_pre (ac_sp F + 504) c (to_bytes (d_prog d))
    /\ mv_prog c + mv_prog_len c <= ac_lo F /\ mv_budget c <= mv_step_max c.
  Proof.
    intros F K d st m c LA LBL SP DC V REL WF CH HP PAY.
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_budget _ WF) as BUD.
    unfold P_V_OFF in *. split; [| split; [| split]].
    - unfold u8ro. rewrite E1. exact PAY.
    - unfold hdr_pre, fetch_pre_r2. rewrite E1, E2, E3. unfold VSIZE, zlength in *. rewrite to_bytes_length.
      split; [exact WFC|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [lia| lia].
    - rewrite E1, E2. unfold zlength in *. lia.
    - rewrite E10, E11. lia.
  Qed.

  (** the side goals [minv_reframe] leaves, by shape (11-15 P_fr_loop.v l.78) *)
  Ltac reframe_sides :=
    lazymatch goal with
    | |- pactx_ok _ => assumption
    | |- arena_blocks_of _ _ => eapply arena_chain_blocks_of; eassumption
    | |- Forall _ _ => repeat constructor; cbn; lia
    | |- wbelow _ _ _ => unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia
    | |- PCONSTS_any _ _ => idtac
    | |- vm_rel _ _ _ _ _ => idtac
    | |- vm_wf _ => idtac
    | |- _ <= _ => unfold zlength in *; lia
    | |- _ => idtac
    end.

  (* ------------------------------------------------------------------ *)
  (** ** one header step, machine (ubody_vmc / ucnt) vs model (ustep_fun) — 11-15 P_fr_u0.v l.84-119 *)
  (* ------------------------------------------------------------------ *)
  Lemma ustep_sim : forall PAY CFG (d : DS) (c : vmc),
    vm_rel hp PAY CFG d c -> vm_wf d -> 0 <= d_pc d < zlength (d_prog d) ->
    let '(hit, d1) := ustep_fun d in
    let c1 := ubody_vmc c (to_bytes (d_prog d)) in
    vm_rel hp PAY CFG d1 c1 /\ vm_wf d1
    /\ ucnt (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = (if hit then 1 else 0)
    /\ hdr_fe (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = d_pc d1
    /\ mv_pc c1 = d_pc d1 /\ mv_prog_len c1 = zlength (d_prog d1) /\ d_prog d1 = d_prog d /\ mv_prog_len c = zlength (d_prog d).
  Proof.
    intros PAY CFG d c REL WF PC.
    pose proof REL as (E1 & E2 & E3 & Erest).
    pose proof (vw_prog _ WF) as FB.
    pose proof (frame_hdr_fun_hdrZ (d_prog d) (d_pc d) FB ltac:(lia)) as HF.
    pose proof (hdrZ_pc (d_prog d) (d_pc d) PC FB) as HPc.
    unfold ustep_fun. destruct (hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe'] eqn:EH.
    destruct HPc as (HP1 & HP2 & HP3).
    assert (EFE : hdr_fe (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = fe') by (unfold hdr_fe_r2; rewrite E2, E3, HF; reflexivity).
    assert (EPC : hdr_pc (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = pc') by (unfold hdr_pc_r2; rewrite E2, E3, HF; reflexivity).
    assert (ERAW : hdr_raw (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = raw) by (unfold hdr_raw_r2; rewrite E2, E3, HF; reflexivity).
    dvcbn. split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
    - unfold ubody_vmc, hdr_post_vmc_r2. rewrite EPC, EFE. vm_rel_from REL.
    - destruct WF; constructor; dvcbn; try assumption; try lia.
    - unfold ucnt. unfold hdr_raw_r2, hdr_pc_r2, hdr_fe_r2 in ERAW, EPC, EFE.
      destruct (frame_hdr_fun_r2 (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c)) as [[raw0 pc0] fe0]. subst raw0 pc0 fe0.
      unfold DSL_OP_VM, DSL_VOP_SNAP, DSL_VOP_ALLOCS.
      destruct (raw =? 255); [| reflexivity]. cbn [andb].
      destruct (Z.eqb_spec fe' pc') as [->|NE]; [reflexivity|]. cbn [orb].
      rewrite (zbyte_at_to_bytes (d_prog d) pc') by (try exact FB; lia).
      rewrite lor8_cases by (apply znth_range; exact FB).
      destruct ((znth (d_prog d) pc' =? 0) || (znth (d_prog d) pc' =? 8))%bool; reflexivity.
    - exact EFE.
    - unfold ubody_vmc, hdr_post_vmc_r2. dvcbn. exact EFE.
    - unfold ubody_vmc, hdr_post_vmc_r2. dvcbn. exact E2.
    - reflexivity.
    - exact E2.
  Qed.

  (** the whole walk: the closed form [uloop_fun] against the machine's [uloopv] — 11-15 P_fr_u0.v l.122-141 *)
  Lemma uloop_sim : forall fuel n (d : DS) (c : vmc) PAY CFG n' d',
    vm_rel hp PAY CFG d c -> vm_wf d -> 0 <= d_pc d < zlength (d_prog d) -> 0 <= n ->
    uloop_fun fuel n d = Some (n', d') ->
    exists c', uloopv fuel c (to_bytes (d_prog d)) n = (n', c') /\ vm_rel hp PAY CFG d' c' /\ vm_wf d'.
  Proof.
    induction fuel as [|f IH]; intros n d c PAY CFG n' d' REL WF PC N0 E; cbn [uloop_fun] in E.
    - replace (d_pc d <? zlength (d_prog d)) with true in E by (symmetry; apply Z.ltb_lt; lia). discriminate.
    - replace (d_pc d <? zlength (d_prog d)) with true in E by (symmetry; apply Z.ltb_lt; lia).
      pose proof (ustep_sim PAY CFG d c REL WF PC) as S. pose proof (ustep_fun_pc d PC (vw_prog _ WF)) as SP.
      destruct (ustep_fun d) as [hit d1]. destruct S as (REL1 & WF1 & UC & HFE & MPC & MPL & PRG & PL0). destruct SP as (SP1 & SP2 & SP3).
      cbn [uloopv]. rewrite UC, HFE, PL0.
      replace (n + (if hit then 1 else 0)) with (if hit then n + 1 else n) by (destruct hit; lia).
      destruct (Z.ltb_spec (d_pc d1) (zlength (d_prog d))) as [LT|GE].
      + edestruct (IH (if hit then n + 1 else n) d1 (ubody_vmc c (to_bytes (d_prog d))) PAY CFG n' d' REL1 WF1) as (c' & UV & R' & W');
          [rewrite PRG; clear -SP1 LT PC; lia| clear -N0; destruct hit; lia| exact E|].
        rewrite PRG in UV. exists c'. split; [exact UV|]. split; [exact R'| exact W'].
      + assert (E' : Some ((if hit then n + 1 else n), d1) = Some (n', d')).
        { rewrite <- E. destruct f; cbn [uloop_fun]; rewrite PRG; replace (d_pc d1 <? zlength (d_prog d)) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity. }
        inversion E'; subst. exists (ubody_vmc c (to_bytes (d_prog d))). split; [reflexivity|]. split; [exact REL1| exact WF1].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** frag_U0 — 11-15 P_fr_u0.v l.146-244 on the r2 UBSan frame *)
  (* ------------------------------------------------------------------ *)
  Lemma frag_U0_proof : frag_U0_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    pose proof (minv_reframe librep hp) as MR.   (* DU P_fr_lib, 11-15 P_fr_lib.v l.444 *)
    pose proof note_siteP_r2 as NSP. unfold note_siteP_r2_stmt, note_siteP_r2_body in NSP.
    unfold frag_U0_stmtP. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC PCLT ROOM FRM.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (l0_pre F K d st m c LA LBL SP DC V REL WF CH HP PAY) as (PB & PRE & PLO & BUD).
    pose proof (proj1 SP) as AOK. pose proof SP as (_ & _ & _ & _ & _ & FB1 & _).
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_n_chk _ WF) as RCHK. pose proof (vw_n_fail _ WF) as RFAIL.
    pose proof (vw_step_max _ WF) as RSM. pose proof (vw_out_bytes _ WF) as ROB.
    unfold vroom in ROOM. destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    (* the model: the walk is pure and total *)
    unfold dsl_unreachedD. apply implM_getD.
    replace (zlength (d_prog d) <=? d_pc d) with false by (symmetry; apply Z.leb_gt; exact PCLT).
    destruct (uloop_fun_total (length (d_prog d)) 0 d (vw_prog _ WF) ltac:(lia) ltac:(unfold zlength; lia)) as [[n' d'] UL].
    destruct (uloop_fun_frame _ _ _ _ _ (vw_prog _ WF) ltac:(lia) UL) as ([UE UPC UCR] & NB & PCE).
    destruct (uloop_sim (length (d_prog d)) 0 d c (ac_pay F) (ac_cfg F) n' d' REL WF ltac:(lia) ltac:(lia) UL) as (c' & UV & REL' & WF').
    pose proof (uloopv_facts (length (d_prog d)) c (to_bytes (d_prog d)) 0 WFC ltac:(rewrite E2, E3; lia) ltac:(lia) ltac:(rewrite E2, E3; unfold zlength; lia)) as UF.
    rewrite UV in UF. cbn [fst snd] in UF. destruct UF as (UF1 & WFC' & UF3 & UF4 & UF5 & UF6 & UF7 & UF8 & UF9 & UF10 & UF11).
    eapply (implMD_bind_eval _ _ d n' d' st); [rewrite unreached_loopD_eq, UL; reflexivity|].
    (* the machine: target_run+0x2a6c [li s0,0] ; the walk ; the tail *)
    apply implM_prefix. unfold lregsP, wz, P_V_OFF in *.
    apply (tr_U0_entry _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F))).
    eapply (tr_U0_loop dsl_frame_hdr_spec_r2 (length (d_prog d)) _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ac_lo F) 0 c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| lia| unfold zlength in *; lia| rewrite E2, E3; unfold zlength; lia| exact ST| lia| exact PLO| exact V| exact PB| exact MEMI| exact PRE
      | rewrite E2, E3; exact PCLT|].
    intros m' y1 y10 y11 y12 y13 y14. rewrite UV. intros V' PB' ST' MU' WM' MI'.
    (* facts of the walk's end states *)
    assert (EQS : d_n_chk d' = d_n_chk d /\ d_n_fail d' = d_n_fail d /\ d_step_max d' = d_step_max d /\ d_out_bytes d' = d_out_bytes d
                  /\ d_arena d' = d_arena d /\ d_h d' = d_h d /\ d_t d' = d_t d /\ d_blocks d' = d_blocks d /\ d_prog d' = d_prog d
                  /\ d_cfg d' = d_cfg d /\ d_sched32 d' = d_sched32 d /\ d_alloc_n d' = d_alloc_n d /\ d_repeats d' = d_repeats d /\ d_terse d' = d_terse d).
    { rewrite UE. dvcbn. repeat split; reflexivity. }
    destruct EQS as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14).
    pose proof REL' as (E1' & E2' & E3' & E4' & E5' & E6' & E7' & E8' & E9' & E10' & E11' & E12' & E13' & E14' & E15' & E16' & E17' & E18' & E19' & E20' & E21' & E22' & E23' & E24' & Erest').
    eapply (tr_U0_tail _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) n' c' m' FR fc);
      [lia| lia| lia| rewrite E18', Q1; unfold zlength in *; lia| rewrite E19', Q2; unfold zlength in *; lia| exact V'| exact WFC'| exact MI'| |].
    - (* n' = 0: nothing to report, straight to target_run+0x2afc *)
      intros N0. apply evt_done. rewrite N0. cbn [Z.eqb]. apply implMD_ret. apply evt_done.
      exists y1, x5, x6, x7, (Z_to_bv 64 n'), x9, y10, y11, y12, y13, y14, x15, x16, x17, x18, x28, x29, x30, x31, FR, fc, m'.
      rewrite N0. split; [reflexivity|]. split; [exact FRM|].
      split. { eapply (MR (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d d' st m m' _ c c' LA LBL errv);
                 try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                           | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU'| exact WM'| exact MI'| exact ST'| exact V'| exact REL'| exact WF'
                           | exact Q5| exact Q6| exact Q7| exact Q8| exact Q9| exact Q10| exact Q11| exact Q12| exact UF10| exact UF6].
               all: reframe_sides.
               eapply spriv_band. eapply spriv_frame; [exact SPR| exact MU'| exact WM'| unfold P_V_OFF; cbn; lia| unfold P_LOCALS_OFF, P_TR_FRAME; cbn; lia]. }
      split; [eapply spriv_frame; [exact SPR| exact MU'| exact WM'| unfold P_V_OFF; cbn; lia| unfold P_LOCALS_OFF, P_TR_FRAME; cbn; lia]|].
      eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU'| exact WM'| unfold wbelow, P_TR_FRAME; repeat constructor; cbn; lia].
    - (* n' <> 0: counters, failed, the FAIL line *)
      intros m'' NZ V'' MU'' WM'' MI''. apply evt_done.
      replace (n' =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ).
      apply implMD_modify_bind. apply implM_getD.
      set (d2 := sd_failed (sd_n_fail (sd_n_chk d' (d_n_chk d' + n')) (d_n_fail d' + n')) true).
      try change ((fun dd : DS => sd_failed (sd_n_fail (sd_n_chk dd (d_n_chk dd + n')) (d_n_fail dd + n')) true) d') with d2.
      assert (MUall : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 40); (ac_sp F - 32, ac_sp F); (ac_sp F + 624, ac_sp F + 644)] m m'').
      { eapply munch_trans; [eapply munch_weaken; [| exact MU']| eapply munch_weaken; [| exact MU'']]; unfold sub_fp; cbn [outside]; intros; lia. }
      assert (WMall : wmono psegs m m'') by (eapply wmono_trans; [exact WM'| exact WM'']).
      assert (ST'' : stk psegs m'' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST'| exact MU''| exact WM''| cbn; lia]).
      assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (utail_vmc c' n')).
      { subst d2. pose proof REL' as RR. unfold vm_rel, utail_vmc in RR |- *. dvcbn_in RR. dvcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption; try reflexivity; try congruence. }
      assert (WF2 : vm_wf d2).
      { subst d2. apply vm_wf_fail; [exact WF'| lia| rewrite Q1; unfold zlength in *; lia| rewrite Q2; unfold zlength in *; lia]. }
      assert (SPR2 : spriv F s sv m'') by (eapply spriv_frame; [exact SPR| exact MUall| exact WMall| unfold P_V_OFF; cbn; lia| unfold P_LOCALS_OFF, P_TR_FRAME; cbn; lia]).
      assert (MINV2 : MINV F d2 st m'').
      { eapply (MR (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d d2 st m m'' _ c (utail_vmc c' n') LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MUall| exact WMall| exact MI''| exact V''| exact ST''| exact REL2| exact WF2].
        all: try (subst d2; dvcbn; first [exact Q5| exact Q6| exact Q7| exact Q8| exact Q9| exact Q10| exact Q11| exact Q12]).
        all: reframe_sides.
        + eapply spriv_band. exact SPR2.
        + unfold utail_vmc. dvcbn. exact UF10.
        + unfold utail_vmc. dvcbn. exact UF6. }
      assert (DC2 : dconst K d2) by (subst d2; unfold dconst; dvcbn; rewrite Q9, Q10, Q13, Q14, Q3; exact DC).
      assert (SMX : d_step_max d2 = d_step_max d) by (subst d2; dvcbn; exact Q3).
      assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2; dvcbn; rewrite Q4; lia).
      pose proof (PA_model.udecZ_length n') as LN1. pose proof (PA_model.udecZ_length (d_step_max d2)) as LN2.
      eapply implMD_mono.
      { eapply (NSP librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) TW (dtD_limits TGT) eq_refl eq_refl
                  F K d2 st m'' s sv Printf_fmts.FMT_expect_unreached _ [Printf_model.PA_lu n'; Printf_model.PA_lu (d_step_max d2)] P_FMT_UNREACHED []).
        (* the side conditions of the 11-15 call (P_fr_u0.v l.229-236), one sentence each (    speed gate) *)
        - exact SP.
        - exact MINV2.
        - exact SPR2.
        - exact DC2.
        - (* the format string at AddrU.a_target_run_89 in the r2 UBSan image *) vm_compute. reflexivity.
        - cbn [args_static_r2 arg_static_r2 app]. rewrite !unsigned_lit by (rewrite ?UF9, ?E10, ?SMX; unfold zlength in *; lia).
          rewrite UF9, E10, SMX. unfold zlength in *. repeat split; lia.
        - apply Printf_lines.line_expect_unreached; [unfold zlength in *; lia| rewrite SMX; lia].
        - vm_compute. reflexivity.
        - unfold zlength. rewrite !length_app. cbn [length DslBytes.s]. lia.
        - repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil].
        - apply bytes_at_nil. lia.
        - unfold zlength, P_BANDC_OFF. cbn [length Z.of_nat]. lia.
        - exact OB2.
        - exact FRM. }
      cbv beta. intros [[] d3] st3 ms3 PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
      cbn [snd] in MI3, ED3 |- *. unfold P_TD_HEAD. rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x2afc))) by (cbn; lia).
      exists (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2afc))), t0, t1, t2, (Z_to_bv 64 n'), x9, a0, a1, a2, a3, a4, a5, a6, a7, x18, t3, t4, t5, t6, FR3, fc3, m3.
      split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|].
      eapply presP_trans; [| exact PR3].
      eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MUall| exact WMall| unfold wbelow, P_TR_FRAME; repeat constructor; cbn; lia].
  Qed.
End FrU0.
