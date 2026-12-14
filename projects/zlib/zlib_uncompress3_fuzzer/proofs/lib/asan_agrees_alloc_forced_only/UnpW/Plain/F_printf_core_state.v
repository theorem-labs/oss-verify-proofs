(* reloc-zl14c e37f27c7c6015afca96164ee7466fbb9 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import F_memset F_memcpy F_memchr F_strnlen Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.Printf_zfacts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain.F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_printf_core_state () := KReplay.lz_vm "#$WvI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!tA:?!s<2>!tQ$!sE+=machine_state00I!v@=Z00C:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5PlainDF_printf_core_common7ctx_all!uw<4unit!th~!th<4finv!te25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!zF>Z01!s`>tC9!u^tSpec6Prelim7zlength!uM82eq00!tNu6C!vm$<P!w$%model9conv_type!uf~lim4znthK!|jC1!tSu3Lib4Exec3evt!zz~in4PImg5psegs!u=y6MState2MS!t-y5Frame3mkRC!#8/?7Z_to_bv!|L<3add!}/@3!sD@2!y>D2!|'|8PropExec7seg_rom!w1y3Mem7mem_inv!x;~e5munch!#7Y~!#7Y81W!uL~e5wmono!#32yStep8rw_cells!vX~!vX:8hi!tI&!~B~3stk!{?}8bytes_at!#:a|F_fmt_fp_lib2zb!wm~in9F_pop_arg7va_area!t=~in:F_syscalls7got_ssp!#5f;4list02I!yAyCells4cell00K!t1~!t1%1!vt~!vt09ssp_guard!vvB1!~\~!~\:9zb_!#DG7!tj,3nat00C!#;i;!se%!~<zArr;u64s_!t4~!t4$4u64s!u[23Nat3mulK!v9@2!sEA!#E9u!x>%=!#G}%zfacts?!#G~'_range!tD~!tD-<!tD,ty!#Jy8or!yS4!s@%8eq_ind_r!#B:~!#B:$6v_addi!#Tj@3Sem2w0!#Ea@9bv_signedK!#W:C1!sqAD!#FT%_obligation_1K!#N]:!ssB;bv_un!th%!#@6}D!t2'_!u3'add!#KC~e6w0_lit!x%E5alu64K!sN@5Instr5aluop01!#ZiH4sext!za~!za&8alu!zc%!vlx8StepFast;sf_evt_step!vKHinstr08K!vKItree02!sSO!wM<!#]uA:fetch_word!#\0<bool!#aR-!sF82!tPZ8is_ec!#]X?prod!#`O<!w-6!tz>!sr$!zsCDecodeC:d!s-$_any!yf~Fast8sf_congTK!vcY>!#c+&result01!#8z;trans!sD87f_equal!#Uv;7add_0_r!#B>~!#B>8;z!#Kb$read!#Lo|2waC4!ur&9micromega;ZifyClasses7rew_iff!vA<6of_nat!#YY<mul!t2B5mkrel!wh9iff_sym!t,34Znat5Nat2Z7inj!tp$!t3A6mkapp2!so+5!sn$8PeanoNa!#C9'!t7C!sIA9is_nonneg!v-<>pow_po!sND3pow!#AO74True!#gr=:pow!t'&I!v15:ZM!v<,!s_$!yg$!#lT-!#3F2list00K!sr56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!t<<4kind01!t\F5!sJF4K!u$L!tA77EnvRing5PExpr!sI8!st13Op2!wk8!sp2!#KY<!#pb$!t8J5!w+<8B!uN&!sH6!zY-CZ!sT$Checker_sound!#<{A1!sxA=!sx0C!z1<4find!#=nY=ov_read_byte!#_x~!#_x97fmt_rng!#EvIzext!#J;@:bv_extract!#i~=N!#BiL6BvBase@le!vB%_to_wor!#;$}3zxb!t+}Azext!vA'!uI$!voA6!#Lgz!#J429b_add!#KHx!#CM/<sf_load_goal!#J6M6!sRHmsize!#vkz!u:+?sf_install!uB$I!#PBC4core00K!sOJ!#P@I9bvmap_se!w{~!w{$7sf_ref!wvO5!sRG;branch_cond05!ukI6bv_ltu!#K4~!#K4,1!{u~!{u'!u{&pc!#Cb<ltb!#Fm76!#]q$!s_<4lan!#6'y7ZBridgeA!#ZH'lit_!t>$!#Iq;ltb_lt!u@89False!uC$!t}t!#b/7land_M64_neg!#@wD6!sIE7!sIE3!xP=opp!#D6E3!#IX75!vZ$!#IY=!w?$!#f%v!#9=25v_mul!#_&D7mul_div!#7{Hulop!#7{v!u44m_mu!#5;NB!tb~!tb&7v_aui!~z>6shiftl!~Cy4StepF!#eb6_r!#i6Dconca!#cY~!#cY%7b!vB%!x$N2!{r~!{r,!#CA~!#CA'7!#fO%!utN:!#K2~!#K28<states0!#]7$!{3;9add_assocC3!yt%7tactics<!#_a%_help!#PdH1!#;?~geBinr64_!#;E-!t?~dge6zr_litK!#Qn?!#ZC/2!vGD5Psatz!#:}7!sO84!#;'=3Pol!#UHE!sp&2!u>N!#Y=F6!#EGS1!#EGLeqb!#=Q<!sC?6eqb_eq!#A%73no!#d5<7eqb_neq!uLT3!#GmNs!#EI=eb!{5~dge=!tP%_zero_r!#@J=eb_le!#:~yExec6evt_eq!tPAgt!#62~!#6286u8_li!tG~!tG;7S_STATE".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".  (* [comment removed for export] *)
(* [comment removed for export] *)

Section PrintfCore.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Context {St : Type}.
  Variables (Fp B BS : Z) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
            (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Hypothesis SFR : sink_frame_stmt Fp B BS SINK.
  Hypothesis SFL : sink_flags_stmt Fp SINK.
  Hypothesis TOK : topok_stmt TOPOK.
  Hypothesis HOUT : out_stmt Fp B BS SINK TOPOK OUT.
  Variables (ra : word) (q : Z) (gp tp : word) (s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e : word)
            (F : bvmap 5 word) (fc0 : bv 32) (m0 : word -> option byte)
            (lo : Z) (canary : word) (A : Z) (fmt : list Z) (AP VA : Z) (slots : list word) (nla nlt : word).
  Hypothesis HF : Forall (fun c => 0 <= c < 256)%Z fmt.
  Hypothesis LO : (lo <= q - PC_DEPTH)%Z.
  Hypothesis GLO : (GLOBALS_TOP <= lo)%Z.
  Hypothesis QHI : (q < 2^47)%Z.
  Hypothesis TQ : TOPOK q.
  Hypothesis FRM0 : frm0 fc0.
  (* [comment removed for export] *)
  Hypothesis HA : (A + zlength fmt <= 81920)%Z.          (* [comment removed for export] *)
  (* [comment removed for export] *)
  Hypothesis SEP_F : ((138424 <= Fp /\ Fp + 232 <= 602776) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((602784 <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.

  (* [comment removed for export] *)
  Local Notation ctx_all := (F_printf_core_common.ctx_all ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation W := (F_printf_core_common.W Fp B BS q lo AP).
  Local Notation Fok := (F_printf_core_common.Fok F).
  Local Notation Fok_refl := (F_printf_core_common.Fok_refl F).
  Local Notation Fok_trans := (F_printf_core_common.Fok_trans F).
  Local Notation POST := (F_printf_core_common.POST (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary AP).
  Local Notation hi_cells := (F_printf_core_common.hi_cells ra s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e canary).
  Local Notation lo_cells := (F_printf_core_common.lo_cells AP nla nlt).
  Local Notation finv := (F_printf_core_common.finv Fp B BS ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots).
  Local Notation fmt_rng := (F_printf_core_common.fmt_rng fmt HF).
  Local Notation implM_eq_ms := (F_printf_core_common.implM_eq_ms (St:=St)).
  Local Notation sink_store := (F_printf_core_common.sink_store (St:=St) Fp B BS SINK SFR).
  Local Notation sink_call := (F_printf_core_common.sink_call (St:=St) Fp B BS SINK SFR).
  Local Notation arg_ok_W := (F_printf_core_common.arg_ok_W Fp B BS q lo fmt AP slots).
  Local Notation args_ok_W := (F_printf_core_common.args_ok_W Fp B BS q lo fmt AP slots).
  Local Notation lo_cells14 := (F_printf_core_common.lo_cells14 AP nla nlt).
  Local Notation lo_split := (F_printf_core_common.lo_split q AP nla nlt).
  Local Notation lo_join := (F_printf_core_common.lo_join q AP nla nlt).
  Local Notation pop_arg_callq := (F_printf_core_common.pop_arg_callq q gp tp lo fmt AP VA slots LO GLO QHI HAP HVA).
  Local Notation strnlen_callq := (F_printf_core_common.strnlen_callq q gp tp lo LO GLO QHI).
  Local Notation out_postq := (F_printf_core_common.out_postq (St:=St) Fp B BS SINK q gp tp lo canary).
  Local Notation out_callq := (F_printf_core_common.out_callq (St:=St) Fp B BS SINK TOPOK OUT TOK HOUT q gp tp lo canary fmt AP VA slots LO GLO QHI TQ SEP_F SEP_B HAP BS0).
  Local Notation fp_postq := (F_printf_core_common.fp_postq (St:=St) Fp B BS SINK q gp tp lo canary).
  Local Notation fp_callq := (F_printf_core_common.fp_callq (St:=St) Fp B BS SINK TOPOK OUTFP TOK q gp tp lo canary AP VA LO GLO QHI TQ SEP_F SEP_B HAP).
  Local Notation S_EXIT := (F_printf_core_common.S_EXIT (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_SCAN := (F_printf_core_common.S_SCAN Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FLAGS := (F_printf_core_common.S_FLAGS Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WLOOP := (F_printf_core_common.S_WLOOP Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WIDTH := (F_printf_core_common.S_WIDTH Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PLOOP := (F_printf_core_common.S_PLOOP Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PREC := (F_printf_core_common.S_PREC Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_STATE := (F_printf_core_common.S_STATE Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIR := (F_printf_core_common.S_DIR Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_END := (F_printf_core_common.S_END (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_HEAD := (F_printf_core_common.S_HEAD (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CONV := (F_printf_core_common.S_CONV (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation body_loc := (F_printf_core_common.body_loc Fp B BS q lo).
  Local Notation S_TAIL := (F_printf_core_common.S_TAIL (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation tregs := (F_printf_core_common.tregs Fp q gp tp A).
  Local Notation tinv := (F_printf_core_common.tinv (St:=St) Fp B BS SINK TOPOK OUTFP ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T6 := (F_printf_core_common.S_T6 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T5 := (F_printf_core_common.S_T5 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T4 := (F_printf_core_common.S_T4 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T3 := (F_printf_core_common.S_T3 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T2 := (F_printf_core_common.S_T2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T1 := (F_printf_core_common.S_T1 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC2 := (F_printf_core_common.S_INTC2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC := (F_printf_core_common.S_INTC (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation dloop_post := (F_printf_core_common.dloop_post q gp tp).
  Local Notation S_DLOOP := (F_printf_core_common.S_DLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU2 := (F_printf_core_common.S_FMTU2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU := (F_printf_core_common.S_FMTU (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_D := (F_printf_core_common.S_CV_D (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_U := (F_printf_core_common.S_CV_U (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation xloop_post := (F_printf_core_common.xloop_post q gp tp).
  Local Notation S_XLOOP := (F_printf_core_common.S_XLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_X := (F_printf_core_common.S_CV_X (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_S := (F_printf_core_common.S_CV_S (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_FP := (F_printf_core_common.S_CV_FP (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation POST1 := (F_printf_core_common.POST1 ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary).
  Local Notation S_EXIT1 := (F_printf_core_common.S_EXIT1 Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_P1 := (F_printf_core_common.S_P1 Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PRO := (F_printf_core_common.S_PRO Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  (* [comment removed for export] *)
  Notation sfx := (sfx fmt).
  Notation qq := (q + -544)%Z.
  Notation SPv := (Z_to_bv 64 (q + -544)).
  Notation FPv := (Z_to_bv 64 Fp).
  Ltac hush := idtac.
  Ltac seps := idtac.
  Ltac seps_all := idtac.
  Ltac zs := hush; zstep; try (fix_litstore; mem_after_store_opt).
  Ltac zst := hush; seps; zstep; try (fix_litstore; mem_after_store_opt); hush.
  Ltac dest_finv H := let MI := fresh "MI" in let MU := fresh "MU" in let WM := fresh "WM" in let FRhi := fresh "FRhi" in
    let ST := fresh "ST" in let BY := fresh "BY" in let VAA := fresh "VAA" in let SSP1 := fresh "SSP1" in let SSP2 := fresh "SSP2" in
    destruct H as (MI & MU & WM & FRhi & ST & BY & VAA & SSP1 & SSP2); unfold W in MU; unfold hi_cells in FRhi;
    unfold got_ssp, ssp_guard in SSP1, SSP2; unfold va_area in VAA;
    unfold PC_DEPTH, GLOBALS_TOP in LO, GLO;
    try (let LT := fresh "LZB" in pose proof (zb_length fmt) as LT;
         lazymatch goal with _ : length (zb fmt) = length fmt, _ : length (zb fmt) = length fmt |- _ => clear LT | _ => idtac end);
    try (let LT := fresh "LU" in pose proof (u64s_length slots) as LT;
         lazymatch goal with _ : length (u64s slots) = _, _ : length (u64s slots) = _ |- _ => clear LT | _ => idtac end);
    unfold zlength in *; hush.
  Ltac hyp :=
    lazymatch goal with
    | |- rw_cells _ ?m ?A ?cs =>
        match goal with H : rw_cells _ ?m' ?A' ?cs' |- _ => constr_eq m' m; constr_eq A' A; unify cs' cs; exact H end
    | |- ?G => match goal with H : ?T |- _ => constr_eq T G; exact H end
    end.
  Ltac mk_finv := unfold finv, W, hi_cells, got_ssp, ssp_guard, va_area;
    split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | hyp_cells] |]; split; [hyp|]; split; [hyp|]; split; hyp.
  Ltac at_pc p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
  Ltac zsto p := repeat (tryif at_pc p then fail else
                   lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => zs end).
  Ltac fix_u8 i := cbv beta; rewrite (u8_lit (znth fmt i)) by (apply fmt_rng; unfold zlength in *; lia).
  Ltac rd_fmt idx :=
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) =>
      match goal with BYH : bytes_at _ m A (zb fmt) |- _ =>
        let RD := fresh "RD" in let RG := fresh "RG" in
        pose proof (zbytes_read m A fmt idx _ BYH ltac:(unfold zlength in *; lia) eq_refl) as RD;
        pose proof (fmt_rng idx ltac:(unfold zlength in *; lia)) as RG;
        (* [comment removed for export] *)
        repeat match type of RD with context [(?a + (?b + ?c))%Z] =>
          replace (a + (b + c))%Z with (a + b + c)%Z in RD by lia end
      end end.
  Ltac the_mi k := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) => match goal with M : mem_inv _ m |- _ => k M end end.
  Ltac mseq := cbv delta [mkR]; repeat first [ reflexivity | zl | progress f_equal ].
  Tactic Notation "jump" tactic3(tac) := eapply evt_eq; [ | tac ]; [ mseq | .. ].
  Tactic Notation "jumpM" tactic3(tac) :=
    (lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end);
    eapply implM_eq_ms; [ | tac ]; [ mseq | .. ].
  Ltac stmt H := let NX := fresh "NX" in pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.
  Tactic Notation "stmt" constr(H) "as" ident(NX) := pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.
  (* [comment removed for export] *)
  Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ apply (sink_store m st a bs) in H; [ | exact Ha | rewrite Hn; exact Hl | rewrite Hn; tslia | rewrite Hn; tslia ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
  Local Ltac transport_call_extra segs W m m' MU WM ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    end.
  Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
  Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
  Local Ltac mem_after_store ::= mem_after_store_fast.
  Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
  Local Ltac lia ::= lia3.
  Ltac out_call :=
    ileave; eapply implM_bind;
    [ eapply out_callq;
      [ match goal with H : SINK _ _ |- _ => exact H end
      | | |
      | match goal with H : stk _ _ _ _ |- _ => exact H end
      | unfold ssp_cells, got_ssp, ssp_guard; split;
        [ match goal with H : rw_cells _ _ 138416 _ |- _ => exact H end
        | match goal with H : rw_cells _ _ 602776 _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | | | ]
    | cbv beta ].
  Ltac out_ret m :=
    let st' := fresh "st" in intros [] st'; post_call psegs m;
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    ienter;
    try (lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
  Ltac fix_rsegs := cbv delta [psegs psegs] in *; fold psegs in *.
  Ltac mseq ::= cbv delta [mkR tregs]; repeat first [ reflexivity | zl | progress f_equal ].
  Ltac dest_tinv H body prefix :=
    let FI := fresh "FI" in
    destruct H as (FI & LOW & DIG & PAD & HS & APC & Hk & AOK & FPC & BODY & BRNG & BLOC & BHI & Hn & HPFX & PRNG & PF0 & PF1 & Hpl & PL2 & Hi4 & Hfl & HnI & Hnp & Hplp);
    pose proof FI as FI'; dest_finv FI; unfold lo_cells, ssp_guard in LOW; unfold body_loc in BLOC; unfold INT_MAX in *;
    pose proof (zb_length body) as LB; pose proof (zb_length prefix) as LP;
    let BB := fresh "BB" in pose proof (bytes_at_bound _ _ _ _ BODY) as BB; rewrite LB in BB.
  Ltac mk_tinv :=
    lazymatch goal with |- tinv ?m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      unfold tinv, body_loc;
      split; [mk_finv|];
      split; [unfold lo_cells, ssp_guard; first [hyp | hyp_cells] |];
      split; [match goal with H : rw_cells _ m (q + -392)%Z _ |- _ => exact H end |];
      split; [match goal with H : rw_cells _ m (q + -368)%Z _ |- _ => exact H end |];
      split; [match goal with H : SINK m _ |- _ => exact H end |];
      split; [match goal with H : rw_cells _ m AP _ |- _ => exact H end |];
      split; [lia|];
      split; [assumption|];
      split; [assumption|];
      split; [match goal with H : bytes_at _ m _ (zb _) |- _ => exact H end |];
      repeat (split; [first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl] |]); first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl]
    end.


  (* [comment removed for export] *)
  Lemma L_STATE : S_STATE.
  Proof using HF.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_state ()) [] "#,=/p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%^g002;Q!tV$2gS1;!tM$!tE&<O1S1=Q1:O2Q10Q11Q!tI%>O1S1?!sc%3LS1@!sD'!tq$AO1S1BO1pB1!ua$Cg003nS1Dp-0!s:%g0055S1EQ1Eg005Sp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3fmtp,2APp,2VAp,5slotsp,3nla!s+$tOLg007MS1Fg007mS1Gp,2Fpp,1Bp,2B!u8/!u-m!t|Pf4OJg009dS1Hg00:?S1Ig00:[S1Jf3O2g00;9S1Kf3g00;UQ1E!sp%O2S1LO2!sG$=;S1MQ1@Q1EO1g00=Ug00?ES1N!sR%f4O2!s?$@hS1OQ1Ef3O2O3!y_+AJS1Pg00BiS1Qf8g00DQS1Rg00F1S1SfPg00GQS1TQ19g00H7S1Up,1qg00HTS1V!{j2Q1;!yi&WO1!s$-2S1XO2S1Y!yE,fOfNfMQ!t$'I2S1ZQ!{3&;Q!|N%[O1S1\O1S1]!sk%^!sV%Q!sQ&!s%z!|Z&_O1S1`O1S1aO1S1bO1S1c!uK,S1d!s1,e!ue0!s$4S1f!u7%g!u7'V!t5%2S1h!s9%f6O2f1f0fJ!sI-!v&%2Q!tZ%i!sq%j!s^%k!v&-!s9&l!s9-!wL$mO2S1nfIfHfG!sB'UQ!x1$Af7O2!sP$!tV$O2fEfDfCfBfA!sP'JO2S1of?f>f=f<OOf;!t--!x]+;!s/-!s22!s8/!vs&pO1S1qO1S1r!v;,sO1S1tO1S1u!vV3vO2S1wf:g00IPS1xQ1:O1S1yf9g00J2S1zQ1QO1O7O3i202a3pB1120i212a2!s2$1f3Q!~[~!~[[8OJQ!~V$K\S1{Q1Qf9O2!s8%M>S1|g00N`!u+31q!t0&2APO6S1}!tD$f9O3!s`%PTS1~Q1Q!s=2R6S20!t1$!xj%qQ!}p0!yn%2!w:%2S22g00SZ!vB&!v>m!v4&O>S23O4!th%UUS24!th$!uO$Q1X!s@'W5S25!s@&1Ag00XXS26!#5X%1!sL'ZAS27!sc$!vy,!ul$Q!ug&g00\0S28g00]`S29g00^@S2:g00_cS2;!#4/'aFS2<!#6'%c8S2=Q2:O1O3S2>O4!st'Q2<Q29Q2:Q2;!uG,1Q!sT-?O4O2!s$/Q1P!wA&RQ1SfQQ!#5\/PfOfNQ1^Q1gQ1h!#5g&!}Y'8!}O$LfKQ1kQ1lQ1nfJ!~+%fF!}f,f@!}Z%OOf<!}XC2Q1s!|j&2@!|{02S2Af;Q1yf:Q!|d-f4Q!z]%;!z]$Q1|Q!z5'<!w0%!z0-<!wB/<Q22Q!xY&Q!xT%<!xT0Q!xO%<p,1AQ!xJ2Q27!sT$!xE9<Q28Q!w_-<!w_$!wA6!t~0=!t~4=!s{/=!t~5=!t~7=!t~;=!t~<=!t~2=!t~7!y?&=!y?&U!y?1TfSfR!y?,Q!y?1<!y?$PfO!y?,NfMfLfK!yG7OOf@Q2Af?Q1yf>!x\00!vO/?!vO4@!uL/@!vO5@!vO7@!vO;@!vO<@!vO2@!vO9!tj0A!sg/A!tj5A!tj7A!tj;A!tj<A!tj2A!tj5!x9&A!x9&Y!x91XfWfV!x9,U!x91@!x9$TfS!x9,RfQ!#3/$!xA5OOfDQ2AfCQ1yfB!x93!v;,C!u8/D!v;5D!v;7D!v;;D!v;<D!v;2D!v;7!sS'E!tV5E!tV7E!tV;E!tV<E!tV2E!tV3!wi&E!wi&]!wi1\f[fZ!wi,Y!wi1D!wi$XfW!wi,VfU!}Y%!wq5OOfHQ2AfGQ1yfF!wi2!tl%G!v#5H!v#7H!v#;H!v#<H!v#2H!v#5!tA'I!tA7I!tA;I!tA<I!tA2I!tA1!w@&I!w@&a!w@1`f_f^!w@,]!w@1H!w@$\f[!w@,ZfY!|`%!wH5OOfLQ2AfKQ1yfJ!w@3!uj$K!uj7L!uj;L!uj<L!uj2L!uj3!t&'M!t&;M!t&<M!t&2M!t&/!vl&M!vl&e!vl1dfcfb!vl,a!vl1L!vl$`f_!vl,^f]!{c%!vt5OOfPQ2AfOQ1yfN!vl3!uS$O!uS;P!uS<P!uS2P!uS1!sd$Q!sd<Q!sd2Q!sd,!v7&Q!v7&i!v71hfgff!v7,e!v71P!v7$dfc!v7,bfa!zZ%!v?5OOfTQ2AfSQ1yfR!v737fS!u5<T!u52T!u5/!sK'U!sK2U!sK'!uX&U!uX&m!uX1lfkfj!uX,i!uX1T!uX$hfg!uX,ffe!yF%!u`5OOfXQ2AfWQ1yfV!#4q7W!tt2X!tt'g00cX!y#'Q1Mg00eTS2Bg00f3S2CQ1B!yH/2S2DQ2C!#X<-2EO3S2Fg00fS!vd+1Q1MQ2B!sQ$Bg00h9!sA,O2S2Gg00iXg00ioS2HQ!s%7g00jNS2I!#Q&0O1S2J!s}$:!sx+2S2KO2S2LO3S2Mg00jmQ!#YY'YO2S2NfXfT!#Ae%I!#WF&7O1S2OO1S2PQ2NO2Q1IQ2N!#Hk&!#H\$`O1S2QO1S2R!tJ%SO!#Zy$lc!t1,ZO2fYfUO3g00nVS2TQ1MQ1EfY!sr$[O1S2UO3Q!s>22Q1<O1S2VO1S2W!sF5;!sF&XO1S2YO3!sC32Q1pO1S2Z!tg%[O3!#4{$g00o0S2\!#\1$oNS2]g0117S2^g011\S2_Q11Q2ZO1S2`g012DS2aQ2`Q1Jg012gS2b!s4%O2O3S2cO2S2dO2Q1:!tQ$:f0Q1oO3i221bpB0122S2eQ!t?$Q1o!sM+Q2]f0Q!s`%oO3!sP%!sM'!#X;'J!sH$O2Q2eg013ZS2f!sn%O2S2!#Z-'Ug0144S2h!s4$!sB$i!s_&S2jg014^S2k!st+6!tP'j!tI$e!t_+Q1o!t`,eQ!v0$6NS2lO6g0182S2mg018ZS2n!sC%9FS2o!v+$9Q2cO3S2pO3S2qg01:1S2rQ2^Q2`!sA$!tD,q!u}%eS2sO3g01;\S2tQ1Qf]Q1Sfu!~g1tfsfr!~g,q!~g1\O2S2uO2S2vfpfo!~m,nfm!#3J$fi!#6+$!~},OOf`Q2Af_Q1yf^!~m'Q2aQ1>!#`&,2!{M-2Q!y}%wO1S2x!||1yQ2bQ1>Q2y!x~%zg01=GS2{Q2n!s{$=Q2Y!sJ$=Q2Y!sJ%|!s?&1J!s?&!yc%Q2cO4S2}!tT$4O1S2~Q1Rg01>3S30Q1:Q!s+@g01>`!#\Q$31Q1OQ1:faO2Q31O4!s5%Q1kO2S3!s9/frO2S33!sn'!s^'i!s^&S34!sP'!w[$O2S35!tI1!sY'm!sY+6!t<'oO2S37!sO3e!sO+8O4O4S39!s?&uO2S3!uU8!sa&Q1n!sb+;!s9'gO2S3<!t33g!sO+=O4S3>!s=&tO2S3?!u79k!sY+@!s8&!ue$A!sN3c!sN+BO4S3CO!vA$y!wc=!u4+l!s`+D!s9'^O2S3E!t13h!sO+F!wE-t!t^$G!u49!t&,H!t&&2vO2S3I!sO3d!sO+JO!xK+Q1YO2S3K!u5>f!wB,L!s['hO2S3M!sO3f!sO+N!y}+sO2S3O!t#9j!sV+P!s8&!yO$Q!sN3b!sN+RO4!yQ%SO4S3Tf`!#\$3!}u'2@O1S3UO1S3V!}m+2S3W!~^2O7Q2fQ1@Q1?O1S3X!tA$?Q2zO2S3YO2Q1MQ3Xg01?MS3ZQ1QQ2AO2Q3YO3dQ2fg01@OS3[g01@oS3\O2S3]!sZ$[g01AOS3^Q2zO1Q3\!sW%Q1@g01BOS3_g01BoS3`Q1EO2S3aO1S3bQ1OQ3ag01C[S3cQ!sD$Q2}Q2~O4O2S3d!ta&bg01D;S3e!t,&dO3dg01DlS3!#8x$:g01FTS3gQ1DQ1R!zd=!s+%RQ!~}'3OQ3PO4S3hQ!~Q,!xh&f0O2S3iQ3N!yY,f!z,$j!su1;Q3<Q3FO4S3kQ!~:,!za&fqO2S3lQ!zH%!|T<DQ3EQ34O4Q!{c,!#3j'!#8]-]!#Kv%!#3_$Q!{5;3Q!y]&mQ3MQ3=O4Q3?Q!~#%S3nO4faQ3Wf`Q1yf_!#D^,2i231tpB0123!#:e$f0O5Q!#:[&!zF$!yo4!#9OA!#cf+!s;/2Q!#@F%3o!#9`'3p!s,%qO!#Cx23r!#9z%3rO2O3S3sQ!#9u-!tI%2VO1S3tO1S3u!#9l&ZQ!st$2O3!sQ,2ZO1S3v!sI&3v!#:7+3wQ2~!yY49!xE->Q!#6Z43I!ye&AQ3B!xU-SO4!}m6;Q!}],S3xO2S3y!}`8!}X+3sO2S3z!}X'Q!}S%3WO2Q3zO3dQ!}>'Q3^Q3s!}9/!|t'Q!|o+!uY$!|o%{!|o'Q3e!s^&{!su$!|e&Q!|`?!|A137!|7'!|,,!{t/!vI+i!zV&|Q!{{3!zS&y!zS6!zN'm!x`$vQ2pO3S3}Q2vg01G\S3~!t,$}!#E++2u!#uu$40O2S41Q2vQ!sK6hQ19Q2vO2!#@+$2Q41Q2r!t0$!#CX$Q2k!sq'O6g01H:Q1EQ!}J'O1S42Q40Q2ug01HWS43Q2uO1O6O6O5g01I8f^p!#sk'f\g01K6S44!sL$S45f>g01LSS46Q2M!#IT$g01M:S47Q2GO1S48g01MZS49Q1mQ47Q2KO1S4:O2S4;O3S4<g01N7S4=Q2B!ti$MQ2BO1Q47!su%O1Q2BQ2Bg01N\!s9%Q47f1!sI$f0O1!#Jt$2Bf1f0O3g01O9!s1$2O3i241y!wA$4i251x!s1$5S4>Q2GQ48Q2f!st$8O2Q2LQ4;g01O\!t=%!t\'!$,f$1PBQ47!s%'9g01PbQ2JQ1m!sj&1mO2S4?Q2KQ4:!s~':O2OBO<S4@f3O4Q4<Q46Q2F!u;+Q2DO1S4A!s1$EO1S4BO3S4CQ!v'?4>Q2DQ4A!t3'AO2Q2EQ4B!s7'BO2O<S4Df5O4Q4Cg01QES4E!t;&FQ1IQ1J!s^$S4GQ4E!wn&H!s?'8O2S4I!s?$!tb$J!s?'BO2S4K!s?$!x2$L!s?'!x;$Mg01QjS4!#Q3'!#|}$4O!#6T+2X!#3:%4PO2S4QQ1K!sf$OO2S4R!st'PO2!s?%g01RRS4SQ4O!s<$S4TO2!$2K$!$2e%4U!s['!si$Vg01RoS4Wg01SKS4X!s`%f1O3pB0000i262Ha!xt$6S4YQ4VQ4W!si'!t'/!sF$ZQ4NQ!u6&8O1S4[O2S4\Q!ty,[!ty'Q!tt&!sH$]!tt3^!t7&!t_&[!t_,!tY'_!tY1]!tY3`!zJ&2=g01SoS4aO1g01T[S4bQ!s3&U;S4c!zl%UYS4dQ1Ef2O2f1g01V7S4e!yV$O4g01VUS4f!$1G%1W3S4gg01WWS4h!s;'XBS4iQ1FQ1Fg01XaS4jg01YAS4kQ!sL&Q!sG'Q!sB%eS4l!sB:ZIS4m!ti%[4S4n!uD$JO2S4og01[WS4pg01\>S4q!sA$3O2S4r!ty$\aS4sO7S4tQ!t,9Q!t$$Q4rg01]AS4uQ!sk&!zA&2O4Q4sO7O7S4vQ1xQ1FO1Q4vO8g01]h!sy,jO2S4wg01^Jf0f2Q2f!#DF$_<S4x!#9^%!s6$\f0f2O2Q4x!#CM$`H!uF%f1O3O4S4yi274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!x{$:i2;4__x!#9$$;S4z!#45&!}W&f0!z3$f0f1O2S4{!#`V$!sA%!s8$|Q1Kf1f2O2S4}!y_0:!s+$;S4~f0Q4BfgfcO3i2<7__arith!t]$<i2=7__sat32!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&5!s7$@i2A5cstr!sh%Ai2B!s5$1!s5$Bi2C!s5$0!s5$Ci2D4cstr!s4$Di2E4LZB!sB%Ei2F3LU!s3%F!u_,\!uz%\Q!$9]$eQ!#Yh$45O2O8Q!$9f$4bQ1BO1S50O1S51g01`gS52Q1Qf^Q45Q2HQ2I!#gg$OQ50Q29Q1BQ1TQ1A!#^U+\!#Zv$=!sq&3O3O2O3g01alS54!sK%p,2HFf]Q!#;J$4<Q4@f4!#8>-4CQ4Df6O4!s0$FQ4GQ4HQ4IQ4JQ4KQ4LQ4MQ4QQ4UQ4YQ4ZQ4\Q4^Q4_Q4`Q4zQ!wv'hfdO!wI%<!w`%!wU%!wJ%!w?%!w6%!w,%!v|%!vt%!vl%!ve3]!ve%]!ve'!#jk$!#43$!uy+]O2S55!#5@$55!#D5,8O1O1S56O1S57!vF%\Q!#]9%!#Ig-^O2S58O2S59Q2dO2S5!$DU$!$>T$:O1S5;Q1@Q50Q5;Q!wh%af0!wg11:g01cfS5<!wf$9g01dQS5=!s1%e:S5>Q1Ag01eXS5?f0O1O4O3S5@O2S5AQ1yi2G2bsn10112500021112G00!#Ki/2h!t+$!xr1_O2S5BO2S5CO2S5DO2O2S5E!#aE&S5F!#aH258!#aH&!sB&EQ58!#=f%!ub6!s_%f0O2S5G!um-!u-$!u$65EO3i2H1z!tO$HQ2\Q51!{+?^!u%%HQ53O3S5IO2!sW$!t[0f0!t>;S5J!tA&I1o!tA$I!ug%g01fXS5KQ5HO1S5L!xD&5;Q3iQ!v?,Q2f!t7$!w-45H!#Oq$S5M!#6^$!sL+5LO2Q5MO3eQ!x_'Q!xZ$Q!xU$Q5?Q5!vB$!}B$h6S5N!tS$O6!vr&`Q59!vh,f1O6!w^&1JO2Q43Q58!sT$!#Gp159O2!#ej&5OQ2k!x9+6!x&9`Q5O!wxGM!#f@%!sh8:!shKg01ibS5P!ty%!#Jc$5Qg01jGS5R!s9$!#fF-5;g01l3S5S!t7&Q!t7'!tP$@!we$GS5TO5S5U!ts0!s5$Q5;eO3!#SA%`!#MY6!s+/J!#W;+:Q3HO4Q!#bc43A!#MS$5VQ37Q3FO4O4S5W!#Vg%xO2S5X!sZ1!#WB$PO4S5Y!sM&wO2S5Z!t%3!#Vh5_!x6%[O2S5\!tG&]Q3O!#OO%O4S5^!#Wt?@O4S5_!#Ww,mQ5\Q3=!#W_@l!t9&`Q3M!#X`%!#P`'6Q33!#XH%S5aO4O4fcQ3yfbQ1yfa!#W5A!s%2!sA2;Q3t!#Vt35b!s95c!#W/%5cO2O3S5dg01m_S5eg01nKS5fQ3\!#Vi%!#Va'1ZQ!sq$!sW$g!sD'!#WJ&3u!#W#&5S5h!#W#/!w$5!vo2!w~&B!~x/f0O2!#S:%2S5iQ5CO1S5jO2!wB-!v\+1!#b34;Q3UO1S5k!um+2S5l!w'2O7S5m!#WL/5dO2S5n!#WL2yO2Q5n!#WL25d!#WL@!u~$O4O2S5o!#WL-!s^$5o!#Di$o7S5pQ1Q!tb'faQ!~<&[!~<$!}f,TQ5j!vP$gQ3_g020fS5qQ1CO2S5rQ3cQ!s4$g021OS5sg0228S5t!x%$:Q5gf0!zk7!s+/8!}u,jQ36!}u/5`!}d$!|A&u!}=&yO2S5v!sk1!}d%!|E$wQ!~%3!}Z8`!#8Q&x!|D&yQ3?!xU&O4S5z!}W@HO4S5{!yf,5VQ5x!#3^%!}W=3!t9&|!}W$PO4Q!#3U+L!~~,S5}!tT$5fd!w\&3y!zd'~O2S5~O3fcQ1yO5fbO4!zo&5!#\b%5mO2S60f0g022hS61Q60O1O;!#>N&!#U6$P!#>?%!|=+!uf4!uU2!#;f%GO2S62!u`-!tz%fdQ5l!tb$fb!$%z-!#>g&!#7p/!}QK!uh$5BO2S63!}94S6!}<%!|m4!#e%K!#557!$J2-2!sJ4aO1S65!#5+/66!s3/7O!#5L268!s959!#5_%69O2O3S6:!#eh3qO1S6;!#5Z+!sl$!#e`+!#5u-!tB$!sA&2`!s8$6O1S6<Q!$#q$6<!t3%=O4S6>!#e{55W!|@,5Y!zQ,5]!|F2!yR$VQ1;Q!$'W%6?!|Q$6@O2!#:y'Q1yQ64O4S6A!#5z5;Q!#5r+S6!xI$C!#5u3!#5r/6:O2S6D!#5r15lO2Q6D!#5r26:!#5r@!uv$O4O2S6E!#5r-!s^$6E!#f@D5uQ!#4%'!#3p-5yQ3i!#3D'!|YH!v9&!#GQ&`O2S6FO2O!|k3S6G!|n$6C!|n5!#f]063Q!$&N'6=O3O3S6HQ6@!#f>%6H!#EL2!|e$!x3%Q6@Q2r!si$`!sc$Q2kQ5B!sD%6!#o-'`Q!xE$!w{4!#>w<;!|b:!s>2!s;2;Q2w!y:%I!s,%J!|N/K!|_1!s$5S6L!|q'L!{d%Mg024OS6Ng025;S6O!|X&!|s0K!#oU21`O1!sF-J!sF-1!}[&P!{D0!u;,]!t`3QQ2bQ6PQ6Q!t`%RO4S6S!}F&!vt$3[Q1:g025mS6!wo$6@Q1kO3S6U!#?S6!vN1!vW,!v4>VO2S6W!ss:!s%+tO1S6XO1S6YO1S6ZO1S6[!sk,\O2S6]n010!s#$20000S6^!}}BMO2S6_!}}26CO2Q6_!}}4M!}}BS!}}+`!}}0MO1Q6`O3dg026ZS6a!~#W!#5K16F!|1&S6b!#9|'!#5>%!}P$f0!}O;4!xA%Q6U!#=^%6CQ2oQ6!s2%RO3O3!s?,5~O3!vs-101Q6^g028BS6cQ6UQ6BQ6VQ6\Q2~!y^$R!#k?%!xD%d!s4'\O2O9O4Q6UQ3[!#b'$f0O2S6e!w#&!yr&b!yr$f0O3!tt$!sA-!uq+!#4K'b!#3-+!s[+!#?%$d!#~tEF!#Ch'5vQ5V!#N_8?!#AR$6fQ37Q3H!w%%OQ1:f|O2S6g!sW1!#Cv$L!sJ+{O2S6h!s{3!#C}5c!#C}$!t]%!xX2!ue+cO2S6i!xe+jO2Q3PO!$#kDmO!$#k-!uQ+O!uQ&k!t?06i!tW%@!#Db@:!sc&lQ3M!#GE$!uh%zO2S6m!sO&5`Q3j!#GO%O4O4fg!z8%f1Q6WQ!}c3ffQ1yfe!#C--i2J1KpB112Jf1!x{Ba!x{1S6nQ4xO3!#t?&Z!#7y0!#4W<!s%`f!#5;:!s$AS6o!s73p!#3H$1EQ6p!#;^%1kO2S6qO3S6rdS6sQ6r!#Gd%6!#lQ$!#kX$29nS6t!sZ'!vF4d!vF&S6u!y^%v!}>%w!vM$!#G@$f1Q6pf0!#Y,$3[Q!su+!z3$6pO2S6x!sV$g02:KS6y!tT$v!tT+Q6tf0!sO&z!t#/0g02:gS6{Q6u!#=-,!s%-!v%5!|x$}g02;EQ6uO1S6~!th/6}!t7%70!x_%!#m6+!tX'1!uX$71!sF&Kf2f1!#lx&S72!#m7$0!#o:&Q6t!sG%S73!sX$S74!sR%Q74Q1Kf3f2!sd'g02=5!sc%f1n20!{7'1!{8$000i2K1m!ur$Ki2L1n!s1$LS75!tu&7!$uI$!{K%LS76f0Q6{!ww0f!ww&Q!v#$77Q6pf1O3S78Q1KQ!s6$O2g02=US79!#5V%h!#5VEHQ!$AK0}O2S7:Q6fO4S7;!#5c55X!~S%7<Q37Q5V!#5c+p+01AO2S7=!sZ1;Q3<Q5|!sM/@O2S7>!t%3!#5i5g!#5iFgO2S7?!{6%7@!sV%LO4O4S7A!#5l@6k!#5l75Z!uZ&B!tB07!#3_$3m!#5l?5v!sc&CQ3MQ5`!vy+~O2S7D!sO&6lQ6mQ36!#5j$S7EO4S7FfkQ6WfjQ1yfi!#5Y-Q!|j&{Q7@!xp$!yO$K!|l&!|d'Q1UQ7@Q4]O2S7Gg02>4!s6$!#q9,>!#q94@!#q9X1EQ2=Q4aO1Q!#|]%Q!#|M$!|B$HQ!#|:%Q4g!#z?8!#{y7!#zmAn!tD$PO2S7IQ4pQ4r!#zf%!#{MB!sS$!sd%S!#{C,!#{@+!t\Ug02?g!s-%@J!tl,4OO2Q19O3S7JO2Q4pg02@mS7K!tW'!sL$!zi%LO3S7M!u9H7MQ4uQ4o!u1+O8Q4wQ4ypB2127!s+$8!s+$9!x|$:!#5T&IQ2P!#5+$If0!ut%!#{b%g02APQ4]O1Q1Uf1!tb&N!#u&$7N!$5R%!#{p-f0!}&,rO2fHO2!#vwd!#m]$KQ7G!{2$!zl0?!zl5A!zlXp-0p-0!zr8c!w_$!s+%!$+<$f!s<'7Hf1!s;'O4O4!s4/!{FD!x<@K!s+,!$&w$2VO2S7OQ7LO3Q7JO3!x]$!yB%p!zp+!zn,!|cm!|X%7O!t1&g02AmS7P!sX7f3O6S7Q!tV-!sN:4O6O8!z`Ci2M4__p!$'h$Mi2N4__p!#4z$N!wv,1KQ1UQ1Uf0!#;E$4]!#?b%!{D,1O2f2O2f4!$3#-!$'b,M!s+$Nf0g02BQS7!$3p$!{/'sO2S7S!|$$Q7Sf;fIO5!{<e!s+$J!|-&Ji2O1H!s1$O!s7%!s+-O!uh$J!#?\&nQ3\O3Q!#C^9Q6w!sF$!#C#9x!sc&!#Bg4z!s]/0Q6}Q!#Au,70!s^%!#Aj17!#RF$Q1I!$/`$!#Aa&TQ1I!$08$!sO'3!sO$S7U!#AX&UQ1If2f3!#AX,Bn!#AX>!#QI$!s+$5S7V!tY&7T!x%$4!s+$5S7WQ78Q1IQ6pQ77O2!#[>%hQ!#<#$]!#<#1!#eCE!#[%0!$]w$S7X!#EL'7Y!#E]0O1S7Z!#Z\%7ZO2O3S7[!#dO3rO1S7\!#Z:+!sl$2O3Q2|!$Jn$7]!$Jn6!s+$!#BR-!#BA$!#??'37!#??%^O4O4Q7=Q!#@m&7EO4fk!#cW5!#Xi+O2S7_!#?@3!#XU/7[O2S7`!#XU2]O2Q7`!#XU27[!#XU@!uY$O4O2S7a!#XU-!s^$7a!$JnK!s+/6!#F&'7DQ6lO4S7b!vL-C!v@$|!#Eg0BO2S7c!sn1;Q3<!#D%$!#F%2!#EZ7h!#EZFhO2S7d!#Q2%!#DS'S7e!#EWAf!#EW-7<!#EF0!$/U%V!#EF?6m!y,&fQ3M!#H6$!#H%43j!sK&gQ6h!#GD%O4S7hO4flQ7_fkQ1yfj!#f=;1o!$&7$7iQ1o!#f2%7!$tJ+Q2i!$MB&!v9,J!s9'2r!sf$!$MR+!sA'6O5!$/[&2CNQ1oQ1lO2S7jQ2eQ2gQ!$jU$!sx%49Q2i!#R-&l!w+&!$l3-7!$lB%g02E6Q19g02E`S7k!s}&4S7lg02FL!t5'!$k]'7lQ2s!$'Y'i!w+6!y}5!}:'cQ!xP'7hO4S7m!vl7!#47<!#h14!#dp03pO1S7n!#434o!s95p!#4F&p!#4F$qg02H4Q7k!#4H%!$kR'1ZQ!sf$!#gt+!sA0n!#h736!#h7-3oO1S7rO2O3O4S7s!#4x%!up$!#4/2!#42$ZO1S7!$&d'S7uO2S7v!z04!#4:0qO2S7w!#4:17_O2Q7w!#4:3q!#4:As!#4:'x!#4:/qO1Q7x!#4:WL!#4:+>Q7gO4S7y!y;-fQ3i!y;'!#4:'CO2S7z!sn1!#4:$fO4S7{Q!#4W2!#4=7i!#4=,S7|!#4@;iO2S7}!#4@+!#3M$S7~!#4@Al!#4@/C!#4@0}!sq%`!#4@@h!tk%80Q3M!#6g17BQ6g!#5t%O4S81O4fmQ7vflQ1yfk!#4/57l!$bM'!#31%H`Q7vg02JJQ!$zQ$12!$`s$82O1S8!zy$83!#`|3!%T['S84O1S85Q2bQ83Q85!|?$86O2Q3vO2S87O2S88!um$!$zv&!{@7!s23!#]V'W!}T3!s$,S89O2S8:!$@w'8;!$@w287Q7u!w-$8;!$HR%8:!#6X-87!#5^%7v!xJ%S8<g02JjS8=Q7uQ87!#54,8<Q8:!#5|+88!s5&!#lJ$7vQ2oQ1>!#6-$L\Q1>Q83Q2`Q86Q1T!$~,'5O3O3S8>g02MDQ7vQ86!t2/>Q8:Q1:!$:w+j!y06!|/3!#6D&S8?Q7zQ!zW'!y%;!#6D3!#621!#6J084!w:/@!wM5A!#6,%8A!xl%Bg02Nn!#vx5!sc$2O3!ui$S8C!#CA5!u7%!uP&!}}-!}T+!x-$!}7%!u[,S8Dfm!#C;5!#6&+O2S8E!|$4!#6#/8BO2S8F!#6#2vO2Q8F!#6#28B!#6#@!uS$O4O2S8G!#6#-!s^$8G!#6#Wm!#6#+=Q7BO4S8H!xv,80!xv/I!#6&+DO2S8J!sq1!#6&$lO4S8KQ!#6G2!#6&7j!#6&-8LQ3i!#4j%!#5Z@7g!#5Z/f!t%1!#6_&jO2S8MO2S8NO2Q5|!#5j@g!tS&OQ3M!#C}$!y=,<Q7:!y5+S8PO4S8QfnQ8EfmQ1yfl!#5m5!}&$!$q<,jQ!ye$!yF4Q!$39Y!s>8!}/-2Q!|^1R!s3/SO!|~4T!s95U!}9'U!}9%V!#M`/!}:0T!#?{/!sA0S!$3%28RO1S8WQ!$3%$8W!t'%XO4S8Y!}sW!}X51!#8P7!s5%\!uR%Z!ue3!uk'[O2S8\O2S8]!~p4!~m6!t+'6YO1S8^O1S8_!su+2S8`!~}BVO2S8a!~}28EO2Q8a!~}4V!~}BY!~}+b!~}0VO1Q8b!~}9!{/%`!{/=!#K#$8:!$2>+8X!#9d$cQ8\!#K2%8c!#K2,h!sK$:O2!xK%!#;`-9!s9'2r!sy$`!ss$Q2k!sA+!#K:-OZS8dQ8\!%0~$8eQ!#>0,8\!#=9+f!#=93[Q2i!#<h$gQ!sE8!#Li%8f!#=X&\O2Q8gQ8=Q1JQ8[!#<+$!uI2!y,$h!t%+i!u-$!t9&!#<Z'i!ti$!#=f'e!s5&!ve&!uB$3S8jg02QBS8k!uU'!sg,j!s9$!#=C,k!{v1IQ!#6w'!#6f-8LQ8]!#6=%S8l!zt&PO4!xN7!#La\12Q6IO1S8mO1S8!#Li48!#Li48!#Li&8!#Li$8qg02RlS8r!%9@51ZQ8o!#3T<!#Ll'|O4S8s!#ZF;!#:c18]!#Id&8JQ!v;2!#3F4!}y1t!|&4!}y1qO2S8u!}y3`O2Q8u!}y4!#LyA8!#Ly'8v!}y0qO1Q8v!#=xV5V!#=x+cQ7<O4S8w!v;-O!#Ly6EO2S8x!st1;Q3<!#<i$!#>72!#=r7k!#=r,!zX$|!zX%y!#=rAB!#=r-80!#=r8kO2S8zO2S8{O2Q6k!#=r?7!$/-%8|Q3M!#MW$!#9H+CQ7D!#?['S8}O4foQ8tfnQ1yfm!#=o6jQ8\!#L^+Q8dQ8N!~z&~Q!#KZ4UQ8zQ8[O2S90O2S91!#4f'9!%G<38MQ8hO2O2S93Q!sE9[!sE%4!sE$!xy$94O2Q93Q8=Q8[Q8M!#4i7NO2!t%+5Q2k!t9+!#3}&95Q94!#4f,~!s5&!#4f%!uX$3S96Q8k!uf'!sb,6Q94!#4a/l!wP6!z42!}I-xQ!y+'!wF;!#4^Z2Q8mO1S9!$M249!$M249!$M2&9!$M2$9:Q!#4Q:9!$M&<97!#4Q-9;!#4Q<!v-1!{N%91O2!v6=!#?d5;Q8^O1S9<!u?+2S9=!z}4!#4a/9:O2S9>!#4a2tO2Q9>!#4a29!$LFA!uX$O4O2S9?!#4a-!s^$9?!#4aW`!#4a+zQ7C!$=L-8|!#4^6FO2S9@!sq1!#4^$B!vg%!s@0!#4^7l!#4^1!#3[$!#4[A<!#4[/O!#4[8lO2S9A!t'$6f!#4X@D!#4X$9BQ3M!#6j17fQ7>!#6D%O4O4fpQ9=foQ1yfn!#C=<{!}n$Q91f0O5g02SXfmQ8zfjfaffO5Q1MQ51!$k\%mQ44Q1UQ90Q1VQ2OO1S9CO2O1!$y,>fjO2Q!$xr&Q!$uc3Q9A!#5S%DO2S9EQ2_Q2`!#J'+1;!s%3!$X219FO1S9G!#JL%9G!}P%HO2S9IO2S9J!w7$!$m{6o!$vM/!$mz:!wx/!$u`,!w{%KO2S9L!y/$!#7['M!#7<29DQ9I!xL$9Mg02UW!uj%Q9C!%ZZ&!u~&1!$QX=!s;$!#K\;9NO2!t9'C!w/$!#y:$!#b--mO2S9OQ9NO2S9P!#yR%!v45pQ!$vmG!v5;!t4$Q!|9%S9R!$_L'6y!y^,!#4V'U!u&$O!xo&S!u2$S9TO2S9U!tR/!$w=$1f0!tr+!sg,!uU'nO2S9V!uU$O2!sc,S9W!tR&Ig02V:S9XQ2B!tZ/9UO3!tg29PO2S9YO!$h9+!s-'9X!z~$BQ5!&Al&9Z!sc'O2S9[Q9[Q9UQ9Y!#<k&Z!#|B%9[O2!se$EQ1:Q42Q42Q9TQ9PQ!$Er%:!sO&42!$/l1DO4S9\!$/o2FO4S9]!$7`i!$7V-!$-wK!$4{&8[!z0$!s3%!z=%g02VWS9^!sQ3!wd$3!$5H'!$4oC!|''1Uf0!t6$!t-$!s5%!sr%!$4H4xO2O!%/z$!$4F`8O8Q2fQ2B!yc+2O8!#56/9K!#5/%S9_!$|<$MQ51Q9_!yr,Y!zH,!}K%!%#z19Q!%#e$9`!%#e-5J!|n<n!|i%O2S9a!{?'!#3w%5KQ9QO1S9b!#5I+3iQ!sN+!%#Z&9R!#<u$!%#?'9bO2Q9R!%#?>9`!u9&5N!t3$O6Q9Wf0O6!$/&$Q9T!s3-!#E219EO2!#5X%S9cQ2k!#5h'!$~~9nQ9c!#41]k!vA,d!%#H;nQ9J!t2F!sh%!#k2$9E!#X1+9HO3S9eO3S9fQ5R!sB$`!s<$!uK+!%#G$nQ9f!$t_,O5S9gQ!tf/!s5$!%#;/n!#>:6!s+-5|!#A4'8JQ7fO4S9!%N5,9!$F309SO2S9i!#Dd+!#AJ'GO2S9!%W\67<O4S9kQ!#Ag2!#AM7mO2S9lO2S9m!#AS-fO4O4S9n!#AVACO4S9o!#AY,!#`C09O!#AL$l!#AL@>!#AL%pQ3M!#CX180Q7=!#C2%S9qO4S9rO4fqQ9=fpQ1yfo!#JaA!#<y12!#=69!s>'9F!#=,-s!#=@4!%#u49u!#Ju&u!#@K$vQ5eQ!%#X-!#Jx/t!#J]$S9w!sD7s!#J{%9HO5S9x!#J{;!yH85iQ9KO1S9y!yE,9jQ!x4'!vX&1!#K'1;Q!#J{0z!vw2O7S9{!#J~0vO2S9|!#J~19=O2Q9|!#J~3v!#J~Ax!#J~'}!#J~/vO1Q9}O3dQ!%#50o!~-'iQ9eO!%#5/9y!v@$gQ!$~},Q5sQ!$~s'9w!$~sC6k!}U,xQ80O4S9~!w3-p!|T2Q9V!#Td%!}Z6HO2S:!t@2!}Z%CO4S:1Q!}w3!}Z8nO2S:!#L+1!|a$S:3!}WBfO4S:!#L2,!#3d2V!u,%g!}WA=!}W%:5!}W$<O4!#3b+8OQ7c!#36&:6O4S:7O4O5fr!wm'=Q5~O3fq!%#;$p!%#;39{O2S:8f0Q61Q:8!%#6+flQ1!%#5&o!{m:!w`16!wH+:0Q!v:':7O4frQ9z!tQ$fp!#Mc,!%#&0!#7_6!#7@<flO2S:9!xc+S::!|{'S:;!|~-!|_4!#rqB!#4^1!#4p:d!#42,:<!#4E3:=!s95>!#4X%:>O2O3S:?!#rP/!#X4-!sd$!$3h8!t:$!#rP/1dO1S:@!#O&%:@!t'%AO4S:B!#4p/!v6%!v~0!#93<1Ufl!&Yh+O2S:C!#9B/9qO4S:DO4S:E!#5,5!vU-6XO1S:FO1S:GO1S:H!v2+2S:I!#5E3!#5B/:?O2S:J!#5B2zO2Q:J!#5B2:?!#5B@!v,$O4O2S:K!#5B-!s^$:K!#YBJ!#4><fm!#45,S:L!{n/!sh/!~q23i!~a-:6O4!|@$:I!|@5!#V}0:9!#B1+:AO3O3S:MQ:C!#s<%:M!#Dz2!|>$!xB-Q:CQ2r!sn$`!sh$Q2k!xd0!$~]+nQ!xU$!wv4Q2!%neW!s2&q!|#%N!|:5O!s95P!|M'P!{H%Q!|M1!%n\,!sd$!#av,!sA/N!|M43!$=7$!s4,!t,%RO4S:S!#>A5!#3p$!x+&!#CnDQ9l!t#-2S:T!#Cp3!#6$%!|[$U!#>b7!|C,S:VO2S:W!|FBQO2S:X!|F2:IO2Q:X!|F4Q!|FB!$}'':Y!|F0QO1Q:Y!|FE!{p%!s2&!#<d-|!#<;+!|4D!#4K1m!#4K0Z!#<6/!#;P$[!|V%W!|VC9m!|V-R!|V%\Q:T!|V'\!|V39mO!&g+/Q:TQ2r!sn$`!sh$Q2k!xe1!|W0UfqQ!x/4!#Gg<;!s872!|~4!|r;!%H=/S:!%-<,S:^O1!s$AS:_!}+'_!{}%`Q6NQ!%03'!#:S/^!}+01ZQ1W!$Fz-!tI$!sF&!%0'/!t|/c!tN3aQ!%0'$:a!tN%bO4S:c!}M&!vi$!%&h%!wi$:CQ1nO3S:d!%AP+!t70;Q!#9{$!$@]+:fO2S:g!%-t1:h!|oB`O2S:i!|o3WO2Q:i!|o4`!|oBc!|o+j!|o0`O1Q:jO3dQ!%-o=!|l<!#4>9:!zz0!#FT3!#4;%!|K$f0!|J;!%/#&:!%E_&:W!%/#+:b!%/#,:W!%/#6:hQ6cQ:dQ:VQ3xQ:f!%-z%:b!#``%3xO!#w%$EQ:f!%-w%:dQ3[Q!%-m1:Z!xa$!%-m>fo!#;</!sU+!#F[$r!#pAD7g!#K\':0Q9BO!%-g67z!#Hv%!%+</fp!#Ka7KO2S:!#wn1;Q3<Q8O!sM/JO2S:m!x?B!#Kn%qO!xG;7<O!#p{C8|O!$ws67c!uK&n!#7#2p!#7#0oO2Q7CO!#L7>8J!sr&pQ3MQ80!u_/IO2S:q!sR&9pQ8xQ7!&'}%O4fuQ!%-s&3yQ!}b3ftQ1yfs!#Jw-i2P2K!$~U$P!%-t9fn!y&4S:r!%$m$4?Q!#dk%m!$Y&&nO2S:sO3S:tdS:uQ:t!$h-%:sQ!$gO+!%+a2fq!&zS,:v!vH%wf0O2S:x!%+[01m!%+[6!vu$1mO2S:y!tj%!#nY$:w!tD/f0!sJ&!%+V0Q:vg02W>S:{!s1%XoS:|Q:v!#j?/I!$s,4K!$zs\9Q4ag02ZTS:}g02[@S:~!$x6$[iS;0!s1%\R!u4$!v8+;1g02]3S;2!sj$!#gW&S;3O3Q!s;&IO2S;4O3g02]\S;5O2S;6!t>%Q!s/9!#kl$O3!s$%S;7!#kw7!$rj7g02^HS;8!$|TUrQ9^!${t&UO2S;9!#kw&!sudWO2S;:!sulYO2S;;!$~BJ!s^,[O2S;<!$|:+7O7S;=!$~L^Q4oQ4p!#oU2!y6->O3S;?!tyH;?Q4uQ7J!$~&O!&U:'0Q!&Uj00Q!&UZ00Q!&UJ,0Q!&U5+S;@!%tW,Uf1!u5/AO2Q1KQ;AQ4]O!$~U3f|fR!$~Ji2S;B!#3K-:v!~w%;C!#3C$75Q76f0Q1Ufs!to/DQ1mf1O3S;E!tw$D!s]$Q!%4z'v!#;iEf!%4z0p+01LO2S;FQ:k!#;v79!$jt%;G!#;v/t!#;v7OO2S;H!si1;Q3<Q:5!sM/NO2S;I!t83!#;v8u!#;v;8O!#;vD:n!#;v79@!uK&J!#;v2t!#9f-O2Q8!$RQ@:0!so&KQ3MQ9p!u\/MO2S;L!sR&:pQ:qQ80!#;s'yQ3yfxQ1yfw!#;Z-!#8C/L!#8C4N!%+JZQ!#8F&Q:}Q:~!};$3Q;!s>$;1Q;4O3O3Q!#7X$M!#7F&!s/8!#7X2N!%,?2!%,91!s<37H!%,=0O4S;O!%,Be!&15%qO2S;PQ;>!%,7-1m!%,7K!#7XV;PQ9^Q!#9;`!sj&:!sjf!#8}H!sS&!#8r0!%-u+QO8S;Q!#7>B!s+$M!%-G-f0!|Q,!#4O$!#7>'1!#7^11!#7^11!#7^-1!#7^,f3!$,`%;R!%-y4f0Q7Rp+01@f;fUO4!#7Jf!s-$P!s+$O!s2-!s8+012P!#7g%:r!%+q$!#EE::x!%,n-!#Dq1:y!sc%!#D^4:!%-M1:vQ!#9+,;C!s^%7VQ7WQ;EQ1IQ1mQ;D!&/s-2^!$8x/!%'5$!s/$O2O3S;SO2S;TO!&hk0TQ19!sH$S;U!$7W';V!$7W&!&hq2!sf$!sP,!$7~21J!sH$O2Q;V!$2L%;UO!$Wt,2i!sG&S;W!${}%!s6$!$G=&;W!t+$!&hT0!tC+e!uZ$lO6!&LO&^!#[j+;S!#4M$XQ!&h8'!s9$!t$+XQ;U!$H?/w!#826!s+-80!#<'';LQ:p!#;v-;K!#;e/uO2S;Y!#;h5PO2S;!&#j1!#;h$nO4Q!#<&2!#;[:v!#;[<!$@j%S;[!#;^?kO4S;\!#;a+!#=u0Q1Ufu!#;P19B!#;P@q!#;P%]Q3M!#>-$!#=y48!%wS%;^Q:m!#=W%S;_O4O4fzQ:gfyQ1yfx!#rcb!s%2r!#]@,;`O!#^{2;a!s95b!#_6%;b!|9%c!#rc;!sd$!#_6,J!sA-`!sA&;SO4S;d!#ht/!wf5!wU8;UO2S;e!wD-!vM%S;ffz!ws'!#hQ-!#^q+;gO2S;h!vr2!#^`1;cO2S;!#^`3gO2Q;!#^`3;c!#^`@!uY$O4O2S;!#^`/!s^$;j!$L5V8O!}&,IQ;^!}&0!%u7/fvO2S;k!}&6QO2S;!#Zd6:kO4Q;!&20A!}&'w!}&<!wb%O4S;m!}&@pO4S;n!xS-KQ3iQ9p!|fA!%4i%;o!|f$!#3+/;JQ:l!~Q&S;!sn$f{Q;hfzQ1yfy!#ji5;XQ;U!$p`,wQ!y^$!y<4!#i^B!}62!sD4!%>^&S;!&bo3!s$3S;!&c#&;!&c#$;sQ6Ng02^lS;t!#|J5;!&bt0!}C/2xO!#i3-7r!#he%!%1B$S;uO4S;v!}>&!up$!%qj&_^S;wQ19Q;YQ;UO3S;x!|l6!ut,!'T<2;yO2S;!}H5!}N+FO1S;{O1S;|!s[,}O2S;~!#iK1<0!}iBsO2S<1!}i2;hO2Q<1!}i4!&cZA!v+$!}i$<2!}i0sO1Q<2!#iK;!{Q5!{@2;e!{@-!zZ'f0!zY;!#hx&;x!#h_%;h!#hx+;u!#hx,;h!#hx6<0Q6cQ;xQ;gQ;yQ;}!#hx%;u!#hm%;y!#hx';}!#hx%;xQ!#hx-!xo&k!xo$!#hx0!sA%!#3n$x!#?c%!#hk,{!#4wD9p!#4w+lQ;K!#Ss7;F!~K%<3!#50/yO2S<4!#505TO2S<!sl2;Q3<Q;J!sM/SO2S<6!t;3!#5=8z!#5=;:nO!#SvC;G!#Sv7:!&@%%<7Q;eQ:!$h9@;L!sS&8Q3M!#8A$!u@+RO2S<9!sR&;]Q;IQ:5O!#SZ&~Q!#hO&;zQ!|f3f}Q1yf|!#hO0Q2K!$M5$Q!#hO'!xY/w!xY&S<:!%p2-7\!|9%!s1$!#g&%;UO2S<;O3S<<dS<=Q<<!#J'%<;!#IL'g02`KS<>!#hO-fzO2O2S<?f0O2S<@!#h?07\!#JL,!s_+!x{%\O2S<A!#h?-<?!#J_+<>f0!sJ&B!#h?/fzQ:{fzQ:|fz!#Vm/R!#Vm4T!#h2[!#fGNQ!#bwE!&_mC!#b/QS<C!tu$@Q1HQ!&]R%!#a/5S<Df0p+01Ff[!#a5k<E!xA-fz!wl&F!%qL7<>!%qL%<G!sF&MQ1Ef2f1O3S<H!#Rv%<I!s>&1f0O3S<J!sd,!%qX$<K!%qX$<L!$Y9%<L!sX&3f2O3S<M!%W+'`h!%W+CK!s+$LS<N!t}&<I!%qT/<Of0f|Q7\!tt%P!t9&|Q7\O3S<Q!#c:'p+01@!#6;D:p!#c=4!|~$RQ<3!#6H8!%n]%<S!#6H/}O2S<T!#6H5XO2S<U!sl1!#6H$o!sM/WO2S<V!t;3!#6H8~!#6H;;!'$`E<7!#6H7;H!uN&WQ;eQ;G!#6H@!#6u&XQ3MQ;]!u@/VO2S<Y!sR&<8Q<9Q;^!#6H&S<Zp+01CQ;zp+01BQ1yp+01A!#c0;U!#3A4W!#c0^!#3D,!#aRa!#]|$!#a<$7\!#a<4!#]yR!#mj%7\O3Q!#\|?If;f^!#\|mQ!s+$O!s2-!s8+012Q!~O':!#[_$!#9w9Q<@!#\|0!#9V0A!#\|-!#9C/B!#\|/fzQ!#4r-F!s]%!#4h2G!s=$g02aHS<[Q<H!+%}'<\Q<[Q<JO!#<c&<K!sR$S<]!#4M&]!sH$M!sY'g02aa!%dLK<^!#4F&\!%dL/<_Q<P!t#$QO1!#Lq$!#40$!{V+~!{V8!$7]N2!sD4!#WY42Q82!#I|'<!#W9,S<!#W33!s$3S<!#WC&<!#WC$<cQ6NQ!#MA7<!#WC<<`!#MA/1Z!u67!&@S2<d!#Mg%<d!tI%eO4S<f!#Mg%!vc'!#I@%wQ19Q<T!%6k$<gQ!&?_5;Q!#L|,<hO2S<i!#L|2j!#409!#M&/<cO2S<k!#M&2~O2Q<k!#M&2<!#WmA!uG$!#M&$l!#M&-!s^$<l!$7OA!s+5;^!#:\'<YQ<8!#:O-<X!#:>/~O2S<m!#:>5YO2S<!$SC1;Q3<!#8v$!#:X2!#:19!{R$!#:4<G!#:4E3!#:4-<SQ;eQ;K!#9{?<9!#9{%oQ3M!#<=$!#<04;!'7n$S<pQ<6!#;f'O4p+01!#B_%C!xq&B!#PJ<!z0'2^!#P<+~!#PU+<e!#PU-~!#PU7jQ6cQ<gQ;}Q6VQ<h!#PU%<eQ!&B@'<h!#PM%<gQ!#PM4<m!{W$!#PM;!{+$O2!sK,!#A>'!y`GK!y`,nQ<S!#A17<5!vj&q!xt/p!%lW%<r!yt6\O2S<s!so1!yt%!#zp/[O2S<t!t>3!z%<C!z%=o!z%FW!#A77<6!uT&uQ;e!{d$!z:?R!sS&vQ3M!}0%!uC+ZO2S<!#la&<XQ<YQ;]!z6/GQ!&Az,!#4F2p+01F!zP&E!#Pb0R2K!#9f$R!#Pb6!}:+oO3S<x!#Pe-1J!#Pe'1JQ2iO3S<ydS<zQ<y!#=a%2i!#=&,!#PU/!w7&O2S<{!#JN$|!$9q1J!#PX7rO!'<q$S<}!#PX/{Q!#PX0!sJ%~!#PX/!}M%:{!s-&|!s-%!#DF-Z!#DF4\!#PaX<CQ!#NI&Nfc!#NIk=!v2/!u6%!u`$=!&@R%<NQ<O!tE%!'09&S=!wl&!s;'O3S=3!#LA/H!~%E<3!#LA4]O2S=4Q<q!~69U!{3%=5!~63!&[}$!~33`O2S=!#[<1!~3%!#LA/_O2S=7!t;3!~3<G!~3<<p!~3Fu!~39V!uQ&8!~3$W!~3An!sS&9!~3$X!uC/^O2S=!w%+vQ<w!~T$!s$%S=;p+01KQ6Wp+01J!}u&I!#LD;]!z|5_!#LD_N!#LDqo!#L<i1J!#L<BQf;ff!#L<mR!s+$O!s2-!s8+012R!}I'!&0|%!#5Y;|!$&:1!#5:/}!#L</!#5#-~!#L</!~U%!~h-=!&1L%<^Q<_Q=2Q<[Q=3!#JP-HQ!yb'<i!yb8!#pOK!#zw4!s++!%GD'S=!$n93!s$3S==!#J4%==O2O3S=>!#pT$bB!#J6&W!#Is+=<!#J6;17!#J622!t,$?!#Ip%=?!t,%@O4S=A!#Ip%!v''!#p\&c4S=BQ19Q1h!#;/$=CQ1w!#Iu3!#Ix${!u</DO2S=E!#Iz1=F!}f:!#Iz/=>O2S=G!#Iz1<iO2Q=G!#Iz2=>!#Iz@!uQ$O4O2S=H!#Iz-!s^$=H!#IzS<!&{,+=:Q<v!#80-=9!#7w2G!#7w7aO2S=!$&21!#7w$uO4Q=!#lOH!z|$!#7j<W!#7jEq!#7j-=5Q;eQ<S!#7Y@w!#7Y%JQ3M!#9v$!#9i4<Y!sK&KQ<t!#9D'!#Bj$L!}\%K!xq&J!#Iz;!z5+!#Iz,<i!#Iz+=@!#Iz,<i!#Iz6=FQ6cQ=CQ<hQ1vQ=D!#Iz%=@!#C-&v!#sQ'=D!#J&%=CQ!#J&-=Cf0O3S=L!s3$L!#>X+L!yAFS!yA,IQ=5!#>K8s!vK&M!yR3J!yR8dO2!si1!yO$=K!sJ/c!sJ3!yY>K!yY=!#IRE=8!#>E8t!uK&N!yj$u!yj@=4!sS&O!yj$v!u@/bO2S=P!sR&=9!}%$X!yf/OQ!#IR&1wQ!#3v2p+01N!z$&M!#IR0S2K5pB112S!#IR'=C!#G^'!s4%!#O\&f0!#GS+2f0g02caS=Q!'Sy%1Z!$k{$2S=R!#I>&hO2S=SO2S=Tg02d>Q1hO1S=U!#:7+T!#JN-!&WK$M!s1%Q=SO3S=VdS=WQ=!$<^$EQ=S!#;<+=QQ=Rf0O2S=X!#J906|!#;},!sM$!&^A$=Y!#nQ7=Q!#nQ%=Z!sF&I!&`w/=[!&FN$!&`w+=Q!#nE%=\!#nE$=!#`v&=]Q1I!&`w1ej!#n?J!th&=[!#n<-f0!#]d9!s%~!s%Z56O1!s$~!s$6S=^Q6|!#L5$_Q1IQ!s6$O2g02fJ!#4R%P!#4REq!#L+4eO2Q=M!#4\7=6!sR-!#4Y+NO2S=`!#4\5h!#4\8!$$c/g!#4\MO!#4\0S=a!#4_,=K!#4_EN!#4_7=!&JM$Q;eQ=!'rt@=!'ng&MQ=9!u=/f!u=+=OQ=PQ<v!#4V&S=bp+01SQ1wp+01R!#4@%!%<S'O7S=cQ1RQ1S!vR$!+-Y/!v@$!t-$!wa$!+-b'Q=`Q;UQ8\p+01b!+-Q'p+01ap+01`p+01_Q=!s3$]p+01!sP$[p+01Zp+01YQ1op+01Wp+01Vp+01Up+01TOOp!t{C!#_#$DQ=c!#4f%DQ=cQ=dO3ep+01I!tg%O2!%LS%S!#JA,!s22012S!#6}+!#I\&!#6}3!#I['2f0Q=TQ!#6H0!s]$!#6';X!#Jx0!#5y0Y!#oW7=Z!s=%4}!#5_&eQ4{!sC'\!#oH$=f!#5P&f!&p/$!&To-gl!#oIJ!#5P&e!#oF-Q=_Q1KQ6|Q=^O2S=g!#W;/!~5$!yj'=E!wm:!#Ra1e!#Ra4g!#Ra[!&aO3!$Za$!#Rh_!&`O%|O2!$ZL+=^!#x64!&_,92O6!#S8AMp-0Q=gf1!#R|,!#Rv$f;!#\uh!{<'!{T?n0112201!#Ez$f0!%Yu%!sP%2O!t+%!#S[A!sj:R!sj0!#y]A!sj:Q!sj'OBi2T3sf!uS%T!s+$!$XVA!sy:P!sy,OBQ9Lg02hLS=hflQ!%`8$!%`$[!$3a~!$3a;!zX%57!&p%,!$nrF!$3f0!'c5$!#ZE-f0fwfMO!&m;kP!%YG%{O3e!y$&Ti2U3RD!t1%U!s;'!s-,!s85!s-$!&eQ'!&ec8!xd:!sJ%!xd$Q5DQ=hQ5BQ!'i#0_!#4O/6!#4O48O!'i#bjffO!'i#o_O2Q1Kf_!'i#+!w5-`Q5m!w50V2RG!s2$Vi2W2R!sz%W!w0,i2X2TY!s2$Xi2Y2T!}y%Y!sv&Z!#>S$fr!+F'0q!+E[$!+F'&!&0C'!$3t$YO2O2fmfl!+E}+!+Ew7!+Qv$OOf]Q2Af\Q1yf[!#94-ei2Z2LU!t_$Zi2[3LZ!u+%[i2\4SSP!#T^$\i2]4SSP!&nY$]!#;=$!#;;'10121!#;;,Oi2^3VAA!s3$^!sSE_2BY!s2$_!sRE`2ST!s2$`!sR+1!sR;a4FRhi!s4$a!sTEb2WM!s2$b!sREc2MU!s2$c!sREd2MI!s2$d!sR=i2e3FI'!w@$ei2f2H!#MI$fi2g2C!ug%gi2h3Hk!#@s$hi2i2F!s~%ii2j2_!&p\$ji2k2t!+,c$ki2l2!sV&li2m1Q!s1$!'0E'n2fc!s2$ni2o2F!+:'$oi2p3x3!xW%pi2q3x3!uA%qi2r3x!#5D%ri2s3x28!s3$si2t3x27!s3$ti2u3x26!s3$ui2v3x25!s3$vi2w3x!#AI%wi2x3x2!tl%xi2y3x2!z&%yi2z3x2!tP%zi2{3x2!tP%{i2|3x1!tP%|i2}3x1!tP%}i2~3x1!t%%~i303x1!t%$30i313x1!st$31i322x!tv$32i332x!tu$33i342x!tt$34i352!'{l$35g02jE!,%h;!,7W~!,7W^Oeo").
Qed.
End PrintfCore.
