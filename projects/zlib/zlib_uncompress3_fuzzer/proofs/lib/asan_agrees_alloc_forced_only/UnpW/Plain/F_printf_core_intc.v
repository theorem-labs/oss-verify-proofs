(* reloc-zl14c 04c3db40d72b5bf18ce231a9e94656c8 *)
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
Ltac2 kr_t_F_printf_core_intc () := KReplay.lz_vm "#$iDI47Corelib4Init9Datatypes3nat00C:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5PlainDF_printf_core_common6S_HEADI45stdpp9bitvector;definitions2bv00K!u1+7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!w:<6option00I!uQ=Z!sD/!sf24list00I9!w{s6C!wb$<P!wu%model4parg!t[?bool!yX~!yX<7ctx_all!th=uni!{B~!{B=4finvC!wdt3Lib4Step8rw_cells!uQ~in4PImg5psegsC56Stdlib6ZArith6BinInt1Z3add!}V>Z03!wD~!wD:8lo!v<&!#3b?7Z_to_b!wnv4Spec6Prelim7zlength!vC@1K!~HA2I!ybx5Cells4cell00K!t1~!t1%5K!#9z?2!sEA!vBC1!u7~!u7&1!{m=mul!xP@2!sa<2le!|1~in>!|1+iface7args_okC!t|+5Lists7ListDef5skipn!t|<6to_natI!sd:6Forall!#8|>prod!#7:~!ui5;fpcall_stmtC!#;y~!#;y'8fp_ca!#7F~!#5S;3sfx!#9px2FP4frm!#<=~!#<=93Fok!uJy3Mem8bytes_a!y2~F_fmt_fp_lib2zb!|'25Logic3and00!#3,=t!s]82eq00!v;}7mem_!#@[w!v:&5FmtFp7INT_MAX!uY9or!#I{-!#EU72!sFB!#7a=pow!v^y5Frame5munch!|C~!|C:1W!uL~e5wmono!#Cb~!#Cb9hi!#Cb%!uS~3stk!uQ~in9F_pop_arg7va_area!t=~in:F_syscalls7got_ssp!t>~!t>09ssp_guard!#H5y5Monad5implM!t1~ad5mbind!#>~~!#>~,conv_in!#@=~!#@=,;!|v&loop!#S3~!#S39POST!~,y6MState2MS!#35~3mkR!#9U<b2z!sC=sub!#:W;!#[k&2!xs|8PropExec7seg_rom!xk~!xk:9zb_!#S#$C!u~<!sF&!#@rxArr;u64s_!t4~!t4$4u64s!u[23Nat3mul!#4g~d1M!vy<4andb!z\=eqb!#4/~!#4/+9conv_tail!#Sh=a!#LFy7SysStep=impl_from_evt!#YhyNodes4node!#I+z!t1%7at_nodeI:!t2xITree3Exc3exc!#K|=3ltb!{C~ad4munr!tM<4land!sD>no!#<P|!#LG$8ZERO_PAD!x[z!wO$5epost!~D<3f!sC?s!#@cv3Lib4Exec3evtI!#pf9?!s<2>Riscv!sE+=machine_stat!|=}!v`$4implC!#Q368eq_ind_rK!#T+:1!s^86!s^%!#=R~!#=R$6v_slti!#ib@9bv_signedK!#vnC1!sqAD!#jU%_obligation_!#Sd<4lxor!swA;bv_un!tl%!#80yZBridgeA!t5'_lit_!~z$!t>~ge:!wa%_b2z!#yR@3Sem5alu64K!sN@5Instr5aluop04!#zNH4sext!zE~!zE&8alu!zG%!vqx8StepFast;sf_evt_step!vKHinstr08K!vKItree02!sSO1!#I7C1C!#5WX:fetch_word!shZ8is_ecallI!vHM!#_P=prod!uD=!v;&DecodeC:d!s-$_any!y$~Fast8sf_congTK!vCY>!#9^&result01!|;~!|;&5v_!#4'~ridgeBinr64_!#5I-!t?~dge6zr_b2z!#4pM:!w0~!w0&7alu_and!#31M:!sRN5!sRG;branch_cond02!#NK<negb!#7zH6bv_!#N[w!|g81!#:[D2w0!#={@6bv_add!u$~Fast<sf_!w3&pc!waT1!#G-}8evt_done!#YY~!#YY8;implM_eq_ms!#FC73a!us$4!#CI%9micromega;ZifyClasses7rew_iff!#~X<of_nat!smB5mkre!#H887iff_sym!t034Znat5Nat2Z7inj!tS$!t3A6mkapp!$&Q+5!sn$8PeanoNa!#Yl+!t7B!sIA9is_nonneg!v1<>pow_po!sN'!#u374True!#SH=:pow!sf+!ul4:ZM!uw,!s_$!yi$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!sI8!st13Op203!spE!#z3=unit!}&8!uR&B!u#&C!xb@CZ!sT$Checker_sound!sXA=!sX0C!xv<4f!wa9!z/;2!vSD5Psatz06!sOK4!v~>3Pol!wnF!sp&2!u>N1!|G@!xbF3!yTI!t6A!{[G5!t7I5!u%E7!#4';8land_0_l!#X1;!#7V5!#8`+ltb_ge!uBF3!#Ep~!#Ep$lit!tw=modulo!sF<9mod_small!tv~dge<zb_lxor_sign!#\$~!#\$'add!#T_y4StepD!#KD'!#[{&!#D2{!#x9%6w0!#LX|!t2&;lit_ad!#Miy!wl39b_addsext!#K^M6!sRHmsize04!#Hc~ast?sf_install_load!#JG@:bv_extract!$G7=N!#YKL6BvBase@le_!$=?$to_wordI!#LCC4core00K!sOJ1!#NzH9bvmap_set!w>~!w>'load8_direc!t=~!t=$=sf_addr_ztobv!#jj;trans!#Iv8f_equa!#xQ<9add_assoc!uA~Fast6!uA$1!t4~Fast7sf_refl!#Ox~!#Ox9land_bound'!$'y~!$'y9nzmask_eq!tJ~!tJ:6S_INTC".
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

  Hypothesis HS_INTC2 : S_INTC2.

  (* [comment removed for export] *)
  Lemma L_INTC : S_INTC.
  Proof using HS_INTC2.
    ltac2:(KReplay.run1z_chk (kr_t_F_printf_core_intc ()) [] "#,_&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000Op,2Stp,2Fpp,1Bp,2BSp,4SINKp,5TOPOKp,3OUTp,5OUTFPp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3fmtp,2APp,2VAp,5slotsp,3nla!s+$tf0OUg002HS11g002kS12g003IS13Q!s%1g003nS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Rg004SQ!tJ$5?S1<!tA$!t9&=O1S1>Q1;O2S1?Q11Q12Q!t@%@O1S1A!sf%5dS1B!sD'6!sa%CO1pB1!x0$D!x'$g006FS1EQ!s%$g006dS1Fg007DS1GO1Q!sA-91S1H!s4$FQ1EO1!s-,!sJ%!u7/FQ1CO1S1IQ!s%$g009Q!xl~!xljOLS1Jg00;KS1Kg00;kS1L!{F3!u;+!u1m!u#PfFOJg00=bS1Mg00?FS1NfGg00@nS1Op,1qg00AKS1P!zo2Q1<!xw&!s$,S1QO2S1Rg00Ai!t:&!v-,g00CdS1SQ1:f9O2f8f7Q!s4$g00DJS1TQ1Ef<O2O2f6!s?+F0S1UO2S1V!s9%f=O2f5f4O<S1WO4Q1MQ1NfHQ!tz%Q!tu0<!s21!{W&XO1S1YO1S1Z!u2-2S1[g00FNS1\g00FnS1]g00HQS1^g00J4S1_Q!s%gg00JSS1`!t[%a!v]1b!s5/!s$7S1cf4O2g00K2S1dQ1]O1O3S1e!v%+I!v%8!ux%<Q1=!sl%f!sy/gO2S1hQ1\Q1]Q1^!uKV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,cO1!s$QS1i!sKE!s$~!s$~!s$~!s$~!s$5f4O2Q!#5@,jO4!#DD%fJfIO2!#5M%Kp,2AP!#4r$g00KRS1k!#9$$Q1Op,2VAg00M5S1lg00MRS1mQ!#B?$nfHO2!s$$1!t5,O4g00N0S1oQ1UfIO2S1pg00NLS1q!#=X3!#<]'!sB$APg00P@S1r!#Ao$P^S1sfJO1!#<`&O3fHO9g00Q>S1tg00Q_S1uQ!s%,EQ1EO2S1v!s-$!s',S1wg00R?!#GNF!#GH$O7S1xg00T7S1yfcg00UfS1z!#>J$fLO2fIO3O3g00W\S1{fPO1g00Y:S1|p,1FfRO2g00[0S1}Q1NfQfDg00\SS1~fEO1O4Q1t!#CV'^<S20Q!vO%0O2S21g00^WS22f0Q1m!#9|&9O1O1S23O1O2O2i201cpB0120S24fFO3S25g00_3S26!t%$OfFQ!#>X$GO2O2Q1hO3S27!t7$!s=$HO2!t,$ZO1S28O2S29Q1Dg00_MS2:Q1Nf0O2Q!u7%1fIQ1~fLO1O4!#F8$i212m'pB1121S2;!uG&24fKO3S2<Q1p!t8$OfJ!t=&M!tT%m!#<J0!s%A=O1S2!#<g$2>O1S2?!{Q9S2@O2S2A!uS,N!t:,!#@L$2BO2S2CQ!w1+XO2Q1ofX!sW%!xH%O2S2D!tv$!sM+UO2S2EQ22fU!u3B!wa$!te2FO1S2GO1S2H!s}'2EQ1ofUg00`oS2I!t<1Y!tc%YQ!s?%S2Jg00bVS2K!sa$6Q1H!sa$c0S2LO3!s8$EfVQ1P!u^%3!t2&!sO,PS2MO3!t0,V!t0%V!t0&!td-22!sX$d0S2NQ2B!ud$9O1S2OO2S2P!t^%QfIQ!#HZ~!#HZY`OJ!u<$!zu$a!uI$g00dMS2Rg00eo!u#31q!t'&2APO6S2!#4<$fa!vH$g00gcS2TQ1N!s=/!#6-%a!#DU@!z+&UO1S2V!s2%WO1S2XO1O2S2Yg00iE!vP&!vLm!vB&O>S2ZO4!u:%k@S2[!u$$!ub$Q1R!s@$!~0&ap,1AQ1~!{_&1!s\'l`S2\!sY$!v},!uu0g00nOS2]!#Ft&!#8{%g010?S2^!#8]0S2_!#H-'aQ2^!s[+!u%,!sT0`O4!zT'!s$%g0121S2ap,2StQ1NQ1Eg013TS2b!s9&!#6D$157S2c!#8/%3OUTf^f\f[fZfYfXfWfVO:!sN%6fS2d!sN-!#8@&fxQ!#8-'aO2f^f0O7i224cnt'pB0122O5fag018XS2e!#9A>!#Se~,1F!|&82APOJS2fg01:OS2gg01;oS2hfu!#=b&RO2S2i!tc,!w}+=OS2jfYO1O2ftfs!sV'm!#Om&<Q15!{/%kO1S2l!{/%m!sN1!s%s2U!tA%nO1S2oO1!s$SS2pO1S2qO2S2rfrfqfpfofnfmflf!zp,=lS2sQ2qf^!#:;$SQ1:f^O2S2t!s3%!xP$O2S2u!#AI,1Af`!sV-[O2S2v!s3&U!s=+\!s0+ZO2fjfifhfgfffeOOfd!v[-3!#3L3!#3U,2X!uI/wO1S2xO1S2y!s=+2S2zfcg01>IS2{Q1;O1S2|fbg01>kS2}Q1NO1O7O7fJ!#5u%c!#8@%RQ!#5M&d!~?%!#5H,d!~Q/dQ2YQ!#3^%Q!#3Y$d!#3Y6d!#3Y6Q2\!sT$!#3T8dQ2]Q!#3&,dQ2^Q!~d5!t~2e!t~4e!s{/e!t~5e!t~7e!t~;e!t~<e!t~2e!t~7Q!#4]/Q!#4X/Q!#4S0bf`f_f^f]!#4[$O:!sI$!#4N7|!#4N+eO2fbf0O7!#4F'eQ2fQ2gQ2hfyQ!~D5Q2jf]!~?$xfwQ2mQ2rfvfuftfs!|&'!sO'!{u$b!{E-bO2S2~Q!{h3d!sI-_!s0+YO2S30!s3&`O2Q2t!}''fjfiOOfhQ2zfgQ2|ffQ!z\/!xO0g!xO4h!wL/h!xO5h!xO7h!xO;h!xO<h!xO2h!xO9!tj0i!sg/i!tj5i!tj7i!tj;i!tj<i!tj2i!tj5!z9Nffdfcfbfa!zA%!z9>p+01A!z<,iO2ff!z<0i!z<,}!z<:a!z<$|f{!z<&zfyfxfw!zD'!z<0f!yq-fO2S31!z<4h!sI-c!s0+]!s0+dO2Q2~!#8F-OOflQ2zfkQ2|fj!z93!x;,k!w8/l!x;5l!x;7l!x;;l!x;<l!x;2l!x;7!sS'm!tV5m!tV7m!tV;m!tV<m!tV2m!tV3!yiNj!#;%&!yq%!yiBE!yi,mO2fj!yi0m!yi+p+01B!yl:eO1O2!z]$p+01@!yr&~f}f|f{!yz'!yr0j!yO-jO2S32!yr4l!sI-g!s0+a!s0+hO2Q31!#6>-OOfpQ2zfoQ2|fn!yr2!vu%o!x05p!x07p!x0;p!x0<p!x02p!x05!tA'q!tA7q!tA;q!tA<q!tA2q!tA1!yINn!#8i&!yQ%!yIBI!yI,qO2fn!yI0q!yI0F!yI:i!yI'Ep+01D!yI%p+01C!z#$!yc,!y]'!yU0n!y2-nO2S33!yU4p!sI-k!s0+e!s0+lO2Q32!#5W-OOftQ2zfsQ2|fr!#4I2!x#$s!x#7t!x#;t!x#<t!x#2t!x#3!t&'u!t&;u!t&<u!t&2u!t&/!y%Nr!#Hy-fj!y%BM!y%,uO2fr!y%0u!y%0J!y%:m!y%'Ip+01H!y%,G!y_$!yC,!y=7!y50r!xj-rO2S34!y54t!sI-o!s0+i!s0+pO2Q33!#4r-OOfxQ2zfwQ2|fv!#3d2!wt$w!wt;x!wt<x!wt2x!wt1!sd$y!sd<y!sd2y!sd,!xXNv!#EW-fn!xXBQ!xX,yO2fv!xX0y!xX0N!xX:q!xX'Mp+01L!xX,K!y6$!xr,!xl7!xX0v!x5-vO2S35!xX4x!sI-s!s0+m!s0+tO2Q34p!#4%9OOf|Q2zf{Q2|fz!~s3\f{!wb<|!wb2|!wb/!sK'}!sK2}!sK'!x,Nz!#CH-fr!x,BU!x,,}O2fz!x,0}!x,0R!x,:u!x,'Qp+01P!x,,Op+01Np!xG+p!xA6!x,0z!wb-zO2S36!x,4|!sI-wO2S3!$&R%fq!s=+xO2S38Q35p!#33?O!tm$AQ2zp!#@4$|f~!#>c6!sD&!w^/!s_&!wa%g01@U!~A'Q26Q10g01BQS39Q1C!~]/2S3:Q39!#iN-3;O3S3<g01C!#p_+!sl&!sQ$Cg01DWS3=!sD,O2S3>g01F6Q1b!sK$;!sC+2S3?O2S3@O3S3Ap,8HS_INTC!wf$Yp+01XO2!$5|I!s%4?Q1AQ!$51%!z9&1!$4^$!$4z-!s:'!$4rA!$4j%Q1JQ1K!#i3~!#i3ZEOJ!}<&FQ1RQ!$0l,GQ1[Q!$,y,HQ1hQ!#wo-I!#q|$!sC$J!#wo,Q!#wj2Q1lQ1n!#ri$!#wX2!#m0%!sp$!#wKDQ1r!vu$sfI!#wA/GO9Q1tQ1wQ1xQ1yp+02K!~Q,KO2fHO3O3Q1{fOO1Q!#v#%QO!#si&PfDQ!#uu'25Q27Q29Q2;Q!#sS$2AQ!#qt-WO2Q1ofWQ!#qf2TO2S3BQ22fTQ!#q'+3BQ1ofTQ2IO2S3C!sW,!#pF$fTO2Q!s=%JQ2Q!#5Z?1Hg01FM!s9'O2S3Dg01GlS3Eg01HJS3FfVQ1UO2S3GQ3FfW!s3$O2g01HgS3H!#6B-[!#hn%U!wW$EO1O8Q!sH6g01JWS3IfWQ1O!#u9%TO2Q!$=_$3GQ1m!u?$Q1Un010!s#$20000O2O2fUfTO8!s>1!#7Q>2^!w~,^O2f[!#7Q/^!#UC+s!#7N/!#=_$!#NB%!#CG,fifh!#6{/[!w\%v!#6q3]!#6q,X!s0+SO2Q!#\B'WO2!#Pq/Ofa!sj'm!#qB22wO1S3J!#dp,3KO2S3Lf`Q2|f_!#7&-!#zs$!s+~!s+`2000i233padpB1123i244digs!s4$4i254j128!s4$5i263ahi!s3$6i273plp!s3$7i282za!s2$8i293s2!sg%9i2:4PFXA!s4$:i2;2B!s2%;i2<4body!s4$<i2=6prefix!s6$=i2>4arg!t:%>i2?1!t8%?i2@1w!s1$@i2A2fl!s2$Ai2B4ar!u,&B!s+$0i2C1k!s1$Ci2D2i4!s2$Di2E2st!s2$Ei2F1m!s1$Fi2G2fc!s2$Gi2H2F!sI%Hi2I3x31!s3$Ii2J3x30!s3$Ji2K3x29!s3$Ki2L3x!vG&Li2M3x27!s3$Mi2N3x26!s3$Ni2O3x1!s@%Oi2P3x1!s@%Pi2Q3x15!s3$Qi2R3x1!u#%Ri2S3x13!s3$Si2T3x12!s3$Ti2U3x1!tj%Ui2V3x1!tj%Vi2W2x!t5%Wi2X2x!t4%Xi2Y2x!t3%Yi2Z2x!sc%Zg01K4g01L`S3MQ1Ng01NCS3N!{,$g01Og!$/-$!~6$O2S3OO1S3P!#4p3Q3DQ3Ef{g01QMS3Qf|!#4Q+Qj!#51-R!sT+Q3Ffz!#5,%SQ3F!sZ&S3TO2!#4a0!#@C$1HQ1!t1%SLS3Uf~g01SjS3Vg01THS3WO1O2f~i2[2xpn0112[!#4K&S3Xf}f|fy!#5k:!t0%3Xf}Q3If|!#5j+x!#5j+S!#5j@yfx!#5j2!s401S3Y!#5{>1[!#5{'p+01D!#\v%!#6%+S3Z!s?%6g01V0Q3OQ3OQ!#y0~!#y0[g01WRS3[!yP'f0O3g01WoS3\!s:/OL!uQ$?O2S3]!#H}+X!#H}9{!#H}&Wp+01V!#H}+Up+01!x3$Sp+01Rp!#II'p!#IC'!#9$-!vx$!#8j+!s5&S3^!#982p+01C!#9;,}O2S3_Q!#I1'~O2S3`!s3&|O2S3ap!#JS?!#I1$G!#I1%FQ2|p+01E!#90+S3bQ!$0k-{Q!$0f,|!$0f8{Q!$0a0|!#@Z$|Q2q!#B}$g01XLS3c!~@%YkS3dg01[2S3eQ!~V$Q!~Q&Q!~:=}Q3Qf~!~5&Q!}~0TQ3F!sA&S3f!}t7C!}t&}Q3!wr$AQ3VQ!}h%!s5$!}e3gp!#Qm%{!}h?CQ!sO&Q3If~!}k,z!}k,T!}kA{fz!}kA!}h@]!}h0F!uB%C!}h,!s<%6Q3]!$+&$\3ms!$+%$\!{S,Y!{S:|!v;'Xp+01W!{S,Vp!{XE!{S3B!{S1BO2S3h!{S7!#F{$3`Q38!sU,@O2S3iQ3_p!#Rt?!{B%H!{B&G!{B&F!#AL,3fU!zt,|!{@/}!{@9}!sJ/~!sJ,Q!{2$Q3dQ!{$M!u@$Q3!vD$A!{-8fQ3F!sD1!z03!st$1!sq'!wK$C!{11C!{13jp!#Z&'f}!{4?EQ!sR&Q3I!tT&!{7'|!{7,f!{7A}f|!{7^_!{70H!#iN%!{71H!{7+!{03[!{0:~!v:'Zp!{V%!{0'!{@%p!{:@!{03D!{01DO2S3k!{07F!x0%^Q36Q3hQ3ip!#8^0p!{,1!z{%J!z{&I!z{&H!z{/S3lf!zW&p!#YP$LO3g01\SS3mQ1HQ2L!s+$6!y8&C!znaf2!zk&E!zk8F!t1&UO2S3n!s6&!sQ%S3o!z{7I!#7'%2!zx&G!zx1G!zx3pp!#\o/B!z{?IQ!sU&!z{&E!z{+p!#<K$!z~'n!z~>S3q!tY%!|=%!{/^c!{/0L!#kT%!#B&-!z?$L!{2<_!{2:1!vL'^p+01]!{2,\p+01[p!{L+p!{F6!{23HO2O2S3s!{5,HO2S3t!{57J!sR%u!sR,EO2S3vQ!#?e&p!{Z%S3wQ3kp!#8l?!{R%N!{R&M!{R&L!{R1x!#P:&012[!{;,B!{;/m!zn$!s6%!xL$!{LUQ2LQ3Qf1!{J8nQ3F!sA-!z34p!#dU'f1p!zaD!sT,Q3If1Q!z+N0Q!yGZQ2L!#c}$yp!yK[3sQ!y%%3uQ!x^%3!$#i%f!|B$!x3$!x[`!#HS$g01]1S3{!wF$!w^&!xK,!wI$S3|O2!#5X$!sF$|O3g01]KS3}!#5V+!xsSf1!#5/5D!#4w%~Q3F!tS0S40!xy7Jp!#pt'!sU'p!#5v$!y#=!sZ/3I!t4,!#4g,BO2S41!#4j&~!#4j>42!#>?%!s^%!yd2S43!yg2!#4m>d!#4m/M!t#%J!#4m,44!s?%!zL;`!zL2!ya$_p+01^!z<,]p!zAE!#4a2!$U\$45!#3z+IO2S46!#4a6K!sR%7Q3wQ3i!sX,GO2S4!#E5%!#3T'2S49p!#FW?OOS4!sf$O!{2&N!{2&M!{2/i2]1b!v,$]Q3mQ1;g01]gS4;Q49g01_PS4<Q12Q1YO1S4=g01`8S4>Q4=Q1Ug01`[S4?!s4%O2O3S4@O2S4AO2Q1;!{`$;f0!~<,3Q!$K6z!s%/2p!#bM%4BO1!s$;S4C!sC=!sI'DO1S4!#=2$U!$^9Q!s%~Q13Q2G!u4C!s$aS4FO2S4GO2!z'%H!#5M%]S4I!y?%!xD/g01aNS4Jg01alS4KQ1:Q49O2S4LQ!$\{'2oO1S4MO2S4NO2!vs&4NO2S4O!t5'PQ!t,&EQ3U!#3i+!yJ$4D!ti$2!~i$6!tP2Q4Jf0Q4FO2Q!u',QQ4HO3i2^1z!u3$^Q3{Q1;Q4HO2Q4Lg01b!$_a+1O6!s}&4P!s^$eQ!{l$!{@$g01dFS4R!s6'O6g01eoS4Sg01fWS4T!|>%gCS4U!{u$:Q4@O3S4VO3S4Wg01gnS4XQ49Q4@O2!t:,WQ4HQ1;eO3g01iYS4Y!#8]K43Q!#5/9!~WBQ4>Q1@!}A-!yl%!$~t13!sA4<!~e&Z!yD5[!s95\Q4?Q1@Q4\!~x%]g01kDQ4T!tM$>!y%$=O1S4^!sO$!s7$!sn$2O3!sI,4ZO1S4_!sI&4_!sD%@O4S4`!u8$5O1S4aQ2gg01l0S4b!vu$!s+?g01l]!$Sp$4cg01mJS4dQ1;!#65$2Q4cO4Q!s8+XO2S4e!s;2^O2S4f!s{'c!s?%Q3i!sd&!sQ+,2gpO2S4g!tT1!sW'46!sW&S4h!t',\O2S4i!sR2p+01T!sT+jO4S4kO4S4l!sE,`O2S4m!ul7!sj-V!sj+n!tS&2rO2S4o!tj49!sP+p!uF'Q1VO2S4q!uD:7!v[4ZO2S4r!tU6R!t'+sO4S4t!vR$2|!x#=!sb-W!sb+u!u9'mO2S4v!t_48!sP+w!wY-t!wY$x!u;92u!sZ+y!tA,[O2S4z!tZ6S!sT+{O4O4S4|!sn'iO2S4}!uA>Q45!sc+~!s9'HO2S50!t76U!sR'51!w#/_O2S52!t-93w!sZ+3!sX,YO2S54!t06Q!sT+5O4S56O4O4O4p!#^^,!#;H+<Q!$]Y/57p!#?G8Q3{Q1BQ1AO1S58!t:$AQ4]O2S59!#GA$58g01mlS5:Q1NQ2zO2Q59O3dS5;!sc$HQ2LO2S5<!#Gn$g01nnS5=Q4]O1Q2L!sP$>!t5'ug01onS5?!#pL$5@O1S5AQ4dQ5@g020ZS5BQ!sD$Q4`Q4aO4O2S5C!tX&Ag021:S5D!t'%5C!t'$Eg021kS5FQ1;Q1;g023SS5GQ3dQ2g!zn=!s+$55Q54!{y%!wk,!we+^!#34,!#3#9!#D3'JO2S5H!wh+I!w},!vk$JQ51O4S5KO4S5L!sC,aO2S5M!t&1uQ4oQ!~2%q!tD>!#Ep,LO2O2S5N!~=+zQ4{O4S5O!{Z$5P!}pC!#6=$S5QQ!}[53t!uL+RO4Q!}N,yQ4iQ4j!t1%SQ!|ZA!#HF1!#UU$5!#6/'5U!sN%f0O2S5VQ4nO4Q!#6&+wQ4rQ4sO4S5W!t>%X!{`%PQ!{A%O!{A&N!#Gb,2i2_1tpB012_!#=^$f0O5!#Gl&24[S5YQ1V!~2&ZQ!#G733UQ1U!#@M&EQ4FO2S5[O1S5\O2S5!xG$^!#BV&!#AL%5\!#A52!sl$f0O2O2Q!sU+!#@x&5!yz$K!x=$!sT$5\!v8%_g026CS5`Q5\g0284S5aQ5!#<l$6!t-5Q5_!t/+e!sE3!t-&V!t9+4!%,/%!sU05Z!s5&4Sg029YS5b!v<&3S5cg02:ES5d!vO'!tS+5cQ5^!#AW$Q!#ARM!#R~+oQ!#Ra8Kp!$?A,!#Ra+D!#Ra>!sZ/!#Ra9CO2S5e!#Ra&o!#Ra>5f!#Q`$!$?Q$!$2@N1e!#RP/N!sn%K!#RP,5g!s?%!#DG0S5h!{Y&!}j/!|k55UQ50!|3+!{z%!{wB!#E&<<!#E&6!#Np-!#9F$>!#Df%5!%9O3S5j!s95k!#E4%5kO2O3S5lg02;oS5mQ5b!#Dl%!#E/-!si$!#E//1=O1S5n!sI-i!sI0!sd+4^!t0%oO4S5pQ4a!#8F+!vdD!#4K$!}<%!vl8!#<G2!v&%xO1S5q!uc,rO2S5s!w>8!#<R$!#<J'5lO2S5t!#<J&Q!#<E$57O2Q5tO3dS5uQ!#<:&Q5=Q5l!#<5+v!sp$!#;u%Q!#;p'!uj$!#;p$w!#;p&Q5D!sa%5w!sa$xQ!#;f&Q!#;aI4sQ4r!#9E%m!#7t23h!#;aMKO2S5y!#88'zQ4f!w3$S5{O4S5|!#;T+bO2S5!wj2Q!#;TSM!#53%!u2%!#:A$S5~O4O4S60!#;QA!#>M%S61Q4vQ4h!#;81!#=_%O4S62!#;8PK!td-S63Q5VQ4uO4Q!#><'5R!#=N'6!z?$S65!zD%QQ!yr%P!yr&O!#;'-!#:~%5cQ5^!#:~'EQ1UQ!#i7Y!#c7$F!#b|$66!#7D9Lp!#{n'!#7D-E!#7D>!sZ/!#7D9D!#ph'66!#7A>67!#ws%!s[%!#7ANf!#7A/O!sn%L!#7A,68!s?%!#bk4!wo%!yZ/!xt56!#IA%Q3zO2S69!xT+!xC%!x@E!#>_&!#<;$!#8_L4q!#4q3S6!}7$PQ!#4J9!#8b9!#8e:!#V~=3!sb4XO1S6;O1S6<!#8e,6=!s3/>O1!s$AS6?!#9=%6?O2O3S6@g02<[S6Ag02=G!#9?5!s{$!#9?,U!sA-=!sA-2Q!tl%B!#ML/!s+%!u%/O1S6CQ4?Q6BQ6C!tS%DO4S6E!#9`%!w&'1H!#E-$>9S6Fg02>WS6G!#BW$Q1VO3S6HO1S6I!#Nj5!w5;2W!v7=JO2S6K!ss6!#:6,6LO2S6M!#l%16Np!#:GE6@O2S6O!#:G2sO2Q6OO3dS6P!#:G/6@!#:G'6Q!#:G8!vQ$O4O2S6R!#:G-!sa$6R!sa$Sg02?DS6TQ!#:I4!}/Eq!||9f0!|{;2i2`1y!}$$`S6U!x3%Q6FQ!x%'g02@lS6!x-$WO1g02AQS6XQ1:Q5sQ4UQ6BQ1:Q6DO3O3S6YQ!sB+!w`%4aO2S6ZO3S6[!wN-101Q6Ng02B6S6\Q6IQ5rQ6JQ6LQ4a!z%$DQ3{!vS$JO2!s1'LO2O9O4!~y,!z:'6M!~>a<Q!%I0:O1S6]!}:']!{e%^Q!}5$C!#CN&!#C''5n!}08U!s<'!|{&YO1S6_!|b'_!s{%`O4S6a!|b7Q6HQ3L!#Bh63Q3JO1S6!%b;'S6cO2S6d!{X3e!{XH^O2S6f!{X26MO2Q6f!z[$g!{X1^!{X,h!{X:a!{X+i!{X0^O1Q6i!sa$jQ6TQ!z9,W!yX&6M!yt-`!yt%k!sB,!yi%l!yi3eQ6\Q6HQ6LQ3KQ6c!yd'`!yY&3KO2S6m!yg'!vL$nO9O4g02DTS6o!yo&!wJ-3L!v[:S6pg02F8S6q!#?/'!#iw5O5p!#\b$fQ6p!#wy+a!#wy6`p!$#a$mQ2r!s9&!#w|AQ5TQ5HQ2uQ5NQ48Q3^Q3tQ!#vz$!$6D<!$#'$!uR@rQ3{Q3dQ6p!x#%!s1$Q6rO3ef!t+$a!u&1!t|Hp!$@>Ip+!$k5Cp!#~Z2!$v<7!%'20g02H6S6s!%?O$!t3$!$?D%RQ1\Q1vQ5B!x%%!$bq'O4!s@5AP!$c|$APQ1nO2!sI7Fp!sI%Fp!#MR3V!#3c,!sb71B!#IB$!$Ny$!sI%dQ1vO1O3!s$%S6t!$N$$!u7$3S6u!u:$!%3&'!s>+v!$qF'!s9$Q2Y!%LN8!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO!$hW-!s$<S6wO4S6xQ!%-G&!vM$!%%I+S6yQ!%$H&!sA&!${U1S6z!sH32VAQ!$oS/4S6{!wW2!#7t1!#:5+!#:;01<Q17O1!s$=S6|!un+!#Ta8!#B>5!sA12k!t/?!t3%}O2O1S6~!%Rp,70O4S71!uK/6}Q2`O4S72O2S73O2S74O2S75O2S76O2S77O2S78O2fYQ6sQ6uQ78fU!s1$vQ77fQ!s1$xQ76fM!s1$yQ75fI!s1$zQ74fE!s1${Q73fAQ6sQ71Q72f=f<!#A&$!s$,!$qD~!$qDY!}S%Je!%7D+g02HQS79Q3AQ26Q1Eg02I8S7:Q3>O1S7;!$pj$Q7:Q3?O1S7<O2S7=O3S7>g02IXS7?Q1!#O[$6Q10O1Q7:!sp%O1!s?$0g02J=!s9%Q7:f1!sI$f0O1!$Mc%0f1!$Z2$2JZ!s1$2!#NE%`i2a1x!s1$aS7@Q3>Q7!#o^$EQ7;O2Q3@Q7=g02K=!t8%!tW&!s%$g02KcQ7:!s%&1lg02LCQ1bQ1n!sj&1nO2Q3?Q7<!s{'<O2OBO<S7Af:O4S7BQ7>Q79Q3<!u6+Q3:O1S7C!s1$;O1S7DO3S7EQ!u~?7@Q3:Q7C!t6'CO2Q3;Q7!#E>&7DO2O<S7Ff<O4S7GQ7Eg02LfS7H!t>&I!$YE$!sa$S7JQ7H!wg&K!s?';O2S7L!s?$9!#U#%FO2S7MO1S7N!sL':Q7MO1O2S7O!sQ0HO2S7PO1S7Q!sQ-!s7$RO2S7S!sT$!uf$T!sG'DO2S7U!s?$!y1$V!s?'!y:$Wg02MKS7X!%d]&<Q!%~^$S7YO2S7ZQ22Q1UQ2BO2S7[!sb'YO2!s?'NQ2B!s7$S7\O2!$mK-S7]!sV&!sd%^g02N3S7_g02NOS7`!s`%f1!y`$000i2b2Ha!ya$bS7aQ7^Q7_!tA'!t'/!sF$bQ!u+%2OO2S7cQ!tl+2O!tl,P!ta3d!s|&!tL%2O!tL,!tF'e!tF0!sh0!sF$f!zT$dg02O3S7gO1Q1FQ7gO1g02O_S7hQ1Ef!x'$ig02P=S7j!yv$g02P[S7kg02Q?S7l!s;'QjS7mQ1KQ1Kg02RIS7ng02RiS7oQ!sL&Q!sG'Q!sB$SMS7p!|L%T8S7q!t_$UO2S7rg02T[S7sg02UBS7!#E=$4O2S7uO4g02UeS7vO7S7wQ2{Q1KO1Q7wO8g02VE!t<,nO2S7xg02Vgf0f!#Ms$HQ2M!$CQ&g02WYf0f2O2Q2MO3dg02X!~1%Uf1O3O4S7yi2c4__ffpB212ci2d8__varmap!s8$di2e5__wit!s5$ei2f4__x1!wM$fS7z!}\$1!$c#%!vn${!wO-fS7|!#Qk$Xf}O2i2g7__arith!su$gi2h8__sat129!s8$hi2i!s8&30!s8$ii2j!s8'1!s8$ji2k!s8'2!s8$ki2l5cstr4!s5$li2m!s5$3!s5$mi2n!s5$!sS%ni2o!s5$!st%oi2p!s5$!t=%pi2q4cstr!s4$qi2r4LZB!sB%ri2s3LU!s3%s!$zY-Q!#55%GQ7EQ7IQ7JQ7KQ7LQ7NQ7OQ7QQ7SQ7TQ7UQ7VQ7WQ7ZQ7]Q7aQ7bQ7cQ7dQ7eQ!zs&!s%%\Q7gg02XdS7}g02YPS7~!yd%Z9!s-&b!sO$!$BG&g02[CS8!#7]$_Q1`O1O2S81O3Q!s;&`O2S82O3g02[lS83O2Q1d!{{$O3!|,-\XS84Q1EQ!|3%2O2S85f1!s5&3O2O4Q!|<&Q7k!{d7Q!{{9Q!{v']6S8!#8R$uQ!{d&!%v>%2S87O3S88g02]YQ!sL&!sI%!%o[%2Q!|Z&gO2O3O4Q!|9$89!|9+89O8Q7xQ7y!{;%!{/%!z~%!zv%i2t4__x!#hB$ti2u4__x!#;o$uS8:!wL,2!%{%&0!{B$8;Q1Of2!tI&!sD,1!vC%<Q1Of3!sD&!{l/!s+$!$yw$uS8=f0p,1qQ7:!#9&+OO2O1S8>p+01NfvO!{/%g!{z%!{n%!{b%!{V%!{M%!{D%!{;%!{2%!{%%!zy%!zq%!zj%!ty+p+01A!tH0B!tH%?O!%}P$e!sQ241!s?+!{Jo!z5%!z3'Q7i!yh_!y]$s!y,&28!z_%!y'$@!y',@!y'CS8A!ti$of0!sk$Q1of1!s0$!#5#/8Bf0Q8>fuO2!wjr1oQ8?!t?$eQ1oQ4!tK%efgff!wBl7zQ!#78&Mfr!u9t!#5]q!y<2!#4D$85f1g02^@S8C!#qY$4S8D!yV`88!yV-@!yV-E!yV,E!yVC!#3S$S8F!u4'oQ8;!su$!s1$<!s1$!~t5S8Gf0!}H0P!}H%H!wk%qO3!wkr1o!~<&@!tE0C!tE%IO2!tx$e!sN/5e!s<+!~d~!~doBO2S8J!x7+K!x7,K!~gEL!~g,B!~g+B!~g3Mf0Q8Hfp!~gxI!t?$!wK$5e!s2&!|l~O1Q!|RDg02^^S8N!wI9w!wcG87!wX&O7S8O!wZ,O!|kKP!u3&20!#EL$!#=/&QO2S8RQ20Q7{!wv$!#=$$S!}$9Tf0Q7Dp+01Yfo!|nt!%'6&p!$?x$S8UQ1o!s3$!#QS$2eQ20Q!s<-!%E1$!|i~!|iG!xF\g02_BS8V!}0'HO2S8W!xV-X!xV,X!}2EY!xM,22f0!%H&%S8Z!xK&22f1!s;&!}E1[!#:u$Ufn!#:u~!#:uc!w_~!w_2!#5d,qO2S8\!#5d']O7S8^!w],^!w]E_!}+1!%3I%S8`!}&-!t6&a!w`3b!w`%Tfm!w`t!|z/GO2!|a&G!&>s%!|an!#6'2!#?a$!x&+!wk;!wh@!#L5$!$jG'8cQ7sQ8c!wm&!#@AA!sS%!xB'O7!x/;Q!%Q7/!t=/d!s>/!x>%f0!wfu!t62!w_r8_Q!yv'Wfl!yv~01J!yv+J!yvu!~x~!~x68Vg02_iS8e!yb$JQ1:O3S8f!#7\,g!~},g!~}Eh!#7\2PO2!#w9$!#7Y'!&Hg$8i!~z1j!x&%Qfj!x&sOsO9O4!$>9%!#~I0!$$1$2MQ3LQ!$&C2p!$SL93eOB!ss?LQ6KQ!$3j38k!sv@5]g02`LQ5\O1O6OBi2v3sfE!u7$vOB!s-%Q3|f0O6i2w1H!s8$w!$@^U|!$|{5B!#bn$8l!$@j9Hp!%2G'!#}7-A!$@j>!sZ/!$@j9@!$@j'8l!$@j>8m!$?z$!#~@$!%'NA!$@x>b!$@x/K!s|%H!$@x,8n!s?%!$|e:^!$'j0!%'{$!$%Y$!$|e+!$%_F!$G32G!{z%oQ48!$|X6!$}+$8pQ3kQ3_Q3v!$+?%!$&J<!$+?$M!$p_%L!z6&K!z60p!%Ed%6!u]$wp+!%P]$!s5&!#s=$n20!v~%1012!w/&!sF&0O1Q!%C3-!%K%/}!#ME$}!%K%'Q!%C:-!sQ0~!sQ%~!sQ&Q!%<43M!%3Q%HQ2M!s+$!#72,C!#72'C!sf+!%4H1!sT-B!sT+B!sT&g02`nS8q!{y$!vc$!%;y%8rQ2!#Oe$E!u1+Q3Q!v4%!%EL$8S!t7%Q8Q!sF,2f1!sF&!#o&%8sQ8S!sF,3!#kM$!sF+g02aJ!s|%f0!w4+001!{5$!u='`!s+$aS8!~+'8!%]i$`!s+$aS8u!#6=$DQ1UQ!#yp$7>Q7Af8O4S8v!#vq+7EQ7Ff:O4S8w!#:J3!#tj,DO2S8xO1S8y!v]%Q7:Q8x!#>o$z!#:u&!#:oDp-0!#:rqg02ajS8{!sE7f3O6O7S8|!#p=/!#g&Bx4__p!#o0$xS8}!u%&20Q21!#Pc$~Q!#o30!s+$xS90f0!ye&Q!ye$!s0$f>!#PWr!sv&wO4!y]&2LQ3EQ2MQ8rO2O3S91eQ91Q!%6cn~Q66!%6F7!%DJ%H!%DJ+S9!%DM$p!#8?&!%6S@Q!sU&!%D7%FQ!%5oA9!%5o01Q!%52R!$/d'!#Fm$9!se$!%5BW45Q!%4x$!%4b'48Q3vp!%4EB95p+0!%4E@!u;$!%4@%Q4;Q3kQ!%3[>4Jp+01!$kI%96!%+q+9!sr+S98!%-v4Q4J!$ii%3kO2S99Q4NO2Q!%-N'9:Q!s]&!~d%Q!#ob%;Q4QQ!t&+!$ks&!t`5D!%-P19;O2Q99Q5`!sD$g02bNS9<!sQ%!#4F$!#4648yQ!#3iN!#3fY^!#FVN9=Q1EQ8`Q!#F519>!#F5&>!#F5s2!$mk,9:Q9;!%1X%3kQ!$|K$R!s1'O6Q4SQ4T!yL$VO3S9?Q4X!s4$!%11-9?Q9;!$nXT9!%1+;!{>BQ4]!$zT$!$e33lQ!%'}2nQ!%'W43v!$aU&9@!%#%&Q94O2S9AQ!%&`3|!$b]3!%$2&97O2Q51!$zr$!$~e0!$~F<5;Q5>Q5E!$gNA5LQ!$zM753O4Q9AQ!$yh%9BQ2|Q!$wKG!vz$_!x?'v!x?$Q97!$wQ+Q5YQ94!uL$S9CQ!$wL7!#Gs%!}Q/F!#33%!}Y%S9EO1O2O2S9F!$wX1!s[%96!sN&GO1S9H!~g,!t33!$wp%!sm+!~{1!t[-9!#`O$9I!$x01!s>'JQ5`Q9HQ5aQ9GO!$w~8!sq'J!tB%I!$x';94!t4+97!#EX%!sU/9C!s5&4SQ5b!vn&3S9KQ5d!v|'!|G,KQ9I!$wy`!#N#$G!#E2$9L!$x-7!#<I%I!#<I-Mp+!&=t-!$x;@Q!sU&!#<I%GQ!$wWA!$vr8!{-&!zq%!{L&!$s1<!#8R-9D!#8H,N!$sI;!$w7:5lQ!$t]1!tRJ9F!t:=!$t3;5uQ5vQ!$rgC5|Q!$q88w!~?&!$pV$9OQ2|Q!$n_N!z7,NO3Q9F!~?$!#KO$9EQ2LQ8tQ8uf0!}u&G!}E&PQ4F!}_%g02d3!#w@%G!%E-$9QQ2PO2S9R!z>$oQ4Nf0!t@&^S9S!~@&9QQ9S!#JE/;O4S9T!#JE2=O4S9U!#JE>GO2S9VO1S9W!#JE+!s7%XO2S9Y!sT0IO2S9ZO1S9[!sT-Z!yF%\!#>&0XQ2BQ4MO2S9]!$>'+4M!$>''4NO!$>'09^!$>'/4M!$>'39_!$>'/!sh0!sF$`!#L5t!#KQ,!#fE?!#_g'2Q2oO1O3S9aQ7s!$4h&uQ9aO3S9b!#`$&!#u~Fx!u,&8~!xz%Q1Of1!y@&c!#uh5x!#L>'V!#L>'VfC!#L>Bi2y!$<5&!sP%yi2z!s8'!$4/$z!s+$!#eGN9Rg02dSQ!{9$Q!zZ%!zJ59WQ9YQ9[Q!yU29]Q9^Q9_Q!xA=!#Ded!#lYVrQ7sQ!x4+!sSA9bQ8VQ!#ec,!xcC!xZ$`!#X@'Q9c!|<%9c!#eL%!x`/!#F7$VfC!#F7G!tB%!x5TO3O6!#4o+NO2g02e6!s5%!xBS!x6;9=Q!#HU&TfA!#HUu6!#T/69EO3!#Sx_Q3EQ9L!#>W%I!#>W%d!#>W6M!#>W%K!#>W-ep!$d,/F!#>W>MQ!sU&!#>W%I!#e]/E!#e]'9L!#e]=!~m%!#fP$!%#FOg!#eL/P!sn%M!#eL+!s<%!%7^19f!%0`E{Q4z!%EC%!#HR'!%0<3CO2S9g!%0mMLO2S9!%1F&Q52Q4uO4S9iO!%KL,cO2S9j!so061Q4oQ5R!#>U$!t1=!#fU,NO!%0g,!%/p'O4S9k!%E7B!%3P$S9lQ4vQ5I!%Dv2!%2o$O4S9m!%0dPL!ta-S9n!sK0!#Jw/f0!#J^$O2Q5QO4Q5}Q4k!#BX+R!#A8%Q!#A8%P!#X;:g02faQ5sQ4<!$x5$O2S9oO2S9pQ!#LI%u!tQ$;O2S9qQ5B!s4%!tb5!%nA%9rQ!$zS19rQ6VO3O1S9sf0Q!$yn/001O4!s{-VQ6NO4S9t!#Z11!x%'Q5rQ4a!t7%u!to&!td/!tL+9sQ9pf!#n\-100O4Q!t$5V!sm?!u;-f0O3O1Q9pQ9u!s}F!u#-9o!wn$!t5IQ1!vJ&vf0!t810!t84{Q9qQ9tO2!t=,!#N2$5sO2!tE&S9wg02hJS9x!tZ+6!vU=vQ9w!uW;e!s]@!v6<eQ6Vg02j:O6Q6[g02k^!x5+6Q6Yg02mGS9yQ5s!zA&3!tp?sQ6YQ!%$K2O4S9zQ9tQ9q!#P4+9!%^o&!~-/!}H5!|u+9r!|\SQ6@Q!%0G'!t:Kq!t24S9{!t5%!%/1$!}k6Q6PQ6QQ6SQ5F!xc$q!%A-KjQ4i!#59%}!#4+23k!#7?MM!#6'+4m!u:$!#79-dO2S9!#6309lQ4o!%?Z$!#79JO!#79-!#6E'O4S9}!#79B!#:%$S9~Q4vQ5z!%@w2!#9>%:0O4S:1!#7<P!%B`-S:2!v['[!sQ$;!~w$2Q61O4Q9jQ5K!yO,SQ3\!sK,!xR%!xJ%Q!#QI5!{$$f0O5!z~,!y/+M!z>:^Q!%,{'!sR'!#3Y%!#3V$4!%7R$:3!$&B6S:4!z-<gQ6hQ!%+;$!#TJ4!wT/!vk5:2Q4q!v-4S:5!v1$!#DY$!u~=`!u736VO3Q6kQ!%,43:4Q6\Q:3!%,456mQ!%+v$!vi6d!vi9!%3b;3!$wP6!$wh4!s%+ZO1S:!'p~,S:!$xz3S:8!s959!%4E%:9O2O3S::g02o3g02o_Q2M!%>Y5!sk$!sQ$;!sD&2B!sD-7O!%>\'4=!s8$6O1S:<Q!%|/$:<!sb%=O5S:>!#4rQ!}s/!%|OU3Q!%{TDO!v3$?O2S:@O2S:A!#7A9!tT,!wT'!%6>+O2S:B!{I:S:C!%6,/::O2S:DO!%6,1dO2Q:DO3d!%6&/::!%6&&!%6#8!vo$O4O2S:EO!%6#,!s^$:EO3dg030KQ!#^Q+!tl%!%5f$2iQ!%w|':=O3O3S:FQ1bQ1Ig032:Q1:g032c!s-%3Af0O1O4i2{2bs!|R${Q:@!}m&1ug034AS:GQ1DO2Q5BQ!s1$g034jg035S!yF$;Q:;f0Q:5!%55$S!%7@&dQ6Z!#4h+!sC%QO4!}b&a!~w&:CO2S:Hg036C!%#^%PQ1R!%%:+3hO!%+8,+01A!s62@!s6-!xA&!$W{-E!#c]$!sK-f~!sX51!'PR-!%&03!s2b!&'c>!s$H!u4/Q:@O1S:I!%/U-nla!v3/!+$$$!uZ3!'T$$2!ur?!#4@1!s2-2l!tkI1V!s4+6~!%-G<!vwa!%}l4!s$D!ts03w!x|/}!s3,^Q1c!&Mi$!%30D!s$%Q1iQ:@Q:FfwQ!%r8%]O1!~v$]Q:IO2O2g0382Q:F!#@:$!'_s32n!tu,S:JO2S:KQ1OQ1RQ7:Q1iO1!si$9_S:L!|{$F!#I%+1RQ:<O2S:MO2S:!&]_&:KO2Q!sS5!#IV$2iO2!#7g$2Q:NQ9yQ2iQ4=Q:=O3Q9x!sy'O6g03:=Q1E!#7U'O1Q:M!u;+OQ1Q!sn&S:OQ8qQ1EQ:OQ:Mg03:Z!sK%!sH$3O4O6!sv$;=!s=$:JQ1QQ1i!%'5%:JO2O5O5O:g03<cQ:HO1O;!#v0+5HQ!#7m$PQ!#v05p+01KQ!#8;$QO2S:R!#uk0p+01JQ!#uZ3f0!sZ$O2Q!sW+!#uU2!s`%!sL%S:S!#tD'5HO2S:T!$%P%JQ!$%K$J!#k\/<O4!#kY2>O4!#kV3!$J;$!#k-,!xm$UO1S:!%+,':Q:U!#:,$W!$&2}X!$&2MQ1EQ8Z!$&/1!$N?&p!$&+~!wb+Q:T!x-+S!#yA5:T!ws&:@!#HO%!sM/:P!s5&!#r$$!yw%3S:XQ5d!z,'!tA+:XQ:S!#y9^Fp!%qo$UO2S:Y!s6&J!s6&Z!#am6N!z<&L!#am,:[p!%Fy/G!#am>NQ!sU&!#am%J!#am/F!#am':Y!#amC!$8'$!#amOh!#am/Q!sn%N!#am0Q!#zY9!#J<B:A!#J</S:\!#MG+!#C6$!#J=3!%rME!s8/<!sA4!s5$2!%`=-:]!#9W2S:^!s95_!#He&!%U/$:`Q!%rR-28!#H@,^O!%`9-!sA0]!sA&5oO4S:a!#H=0!#R:9!#R%$!s8&!#QQ&:R!#Ta,xQ:0O4Q4}Q!va/!%Ol$!#Mx5!#Fn0`O2S:b!#Fn1:BO2Q:b!#Fn3`!#FnA!%Uo':c!#Fn/`O1Q:c!su$!%qgQ51Q5J!#U_$9jQ!$3I$!#WIBN!#V;+5M!yz$!#WI-eO2S:d!w%4o!#f?$!#WIJP!#WI-!#VU%O!&8\E!#Y{$S:e!xC05V!x;-!s<&y!#YV-!#WNN!#iG/:AQ9lO4Q9|Q5{!#MG+T!y5&S!y5&R!$%R;5yQ:@O3Q:Rf0O5g03>Jp!#=>%!#;m/=O4S:f!#;p2?O4S:g!#sc3!#s]$!#;s,KO2S:hO1S:i!#;s,h!#6,$j!$arH}Q90f0Q!#4C$XQ2!&iP%X!$|cu!u_%!uO;:iQ!u&J!$hWB!#zeE!$hF$:?!%$v'!$ga;!vv%:?!$g?t!'Uu%!t-%Q!%%Y$:Q!xF&O2!$-o%!#;O,1mQ2F!#6W$kO2S:lQ!%w}Y:Z!#<s%L!#n8%!#</4P!tG&N!#<p-mp!%\u/I!#<p>PQ!sU&!#<p%L!#<p/HO2S:n!#<s&Z!#<sC!&~`%!#<sNj!#<s/S!sn%P!#<s0S!#wb2:o!#g<EnQ4f!#6[%|!$@|$!#6[COO2S:p!#5P'}Q9l!#6^0fO!&C_0:eQ4o!#ea$!#6[JQ!#Hv$q!#h73O4S:r!#6aA!#8}%S:s!#6a/69!#6a6!#8n%S:t!#6dRO!tr%u!#6g-~O4Q:dQ9iO4S:v!#6j&U!#6j%T!#6j%S!#w+3^Q3}!|0/!#Lq$wQ!$wK/p!#hQ&!sY%f0Q:lg03@H!sZ%!#72->!#Ky4@!#Ky4:VQ:W!#7+/LO2S:xO1!#7%,xO1O2!#6~HYQ!$}L&YfrO2S:y!#3lq2S:zO6!#3q,l!#3q%l!u3&O2Q!%lZ$!{c/!yG;!y62!xS/!wN%MQ!#4K${O2S:|!#BN0!yE&!xSHS:}Q!%mc;!$,\+d!#4x%K!#4x;O!tg+!#4x,~p!%jj/H!#4x>OQ!sU&!#4x%K!#4x/GO2S;0!#4x%9d!#4xC!$FO$!#4xOi!#4x/R!sn%O!#4x+!#b8$RQ2fQ:}!$[S+f!$[S0!$[C$ep+01d!%pd%:@p+01bp+01ap!%n}'p!&qD'p+01\Q:uQ:pQ2uQ:qQ9hQ3wQ:|Q5yp!$[w?!$kK$!xN?;1Q!%pd$:}O!%pd&:}Q;1O3ef>p!u7$!u&0!t|Hp!%p}gQ:{p!y70!%pv,p+!'h6Cf~f}Q!%pi-S!$ls%RQ!%nm,SO3S;!+$-1!s>+!'aZ+!s9$Q2YQ6wO4S;!'tC+!s?$!%k_,;5Q!%k=-S!%k_4;6!sH3!%k_5;7!tI26|Q70O4S;8!s<0!%iP%;9O2S;:O2S;;O2S;<O2S;=O2S;>O2S;?O2f^Q6sQ;2Q;?fZ!s1$3Q;>fV!s1$4Q;=fR!s1$5Q;<fN!s1$6Q;;fJ!s1$7Q;:fF!s1$8Q;9fBfA!#:r$!s$,!%iP~!%iP]SOJe!'sA+!#9a/?O4S;@!#9d2AO4S;A!#9g3!#G>$!#9g,MO2S;BO1S;C!#9j+;BO1O2S;D!#9mG!%L2,!|F$C!#]Kr!+3u/!ua%!uQ;;CQ!u+J8:Q!%UP7TO2O1S;!s2$Sf{!%UP~1FQ9XO!%U>6FQ;0!s?+!uhlAQ8Bf0Q;EfzO!%GJu9X!%S3+;!%Tb$eflfk!u7l!z#-Rfw!u9t!w-lFQ!%PR3U!yl%F!u2%vO!%PR{EQ7R!%P@4EQ:n!s<+!u^lLQ8Mf0Q;F!%Ysx7R!%N2+:n!s2&!u3lPQ!%K=,^ftO!%K=~QO2S;G!${''!%K=,!s<-!%K=&!uYj!$Yb&!%i2%Q7}Q7~Q1E!%hL&aO2!s7'1Q82O3O3Q!%hR8!%[/&!s+55f2!#Y$&O4!s2<!#YL'O4!%H'~!%hf&7O2S;H!%Bg+!$\#'!tAP!%%P94O6!tYA;HQ8VQ!%N/,!%N+/!%S^H!s+$x!x/,8RQ20f3Q22f2!%O7$;IO!'ob,2O2Q;I!$`V0!%Sh-!$]+,!zO&Z!#Io$Z!#L>%ZQ:kO2f=fsO5!{mr!}gl_Q8bQ!#R0rQ!%UP1I!}9pQ1!$^Z~!$^Z9!%KP$7u!#bk&8]!$^0R!%>b$f1O2Q!%PK2!%y3&EO!%IPy!%@e+K!%8s'K!w^t!%Kl,\fqO!%Kl~O!u=+O!u=uhQ!%I#&VfoO!%I#wi2|3FL!%Fy$|Q:wQ:zO6!s4%!%G7&!%HW'!$\\$!$F>02L!%IL:!$Wz7e!ss:!%I/$!sY;!tV%!#i6W66Q:Y!&b$7!$-4'!#[2+;!&Fg1!&b5@Q;!&b3'!sX$Q!&aTA!&`oB!$us$!s2%!&`o=!$'>'!$\T+!'LM%!#tC$!&a-ReQ3QQ9PQ4FO2!%En$212w!xk,!wC'EQ2M!%CC%D!$\4&;K!sX,!weU;K!%;T/8lQ3~!%M/7!wq&F!wq/Lp!#YN/!%M<@Q!sU&!wq&DQ!%L[M1Q!%KvQ!#i>%jQ2MO!'WM%!%L'W!%Kn'!%KX-9gp+!%KXbi2}2Hp!u<$}p!%KU91!ux$!%KU7!sD-2!s/$!s'$O8!+0,?3YQ3Z!#b\$DQ2fQ3bO7e!+?;L!tu%!&Pd/O:!sx6i2~2NX!zO$~!t+Q@!+Ut0!+@DAZ!#e>/C!xT%@!#e>2C!+@M/W!']c9z!y<'!'Vh%!y<+!#bXAp!xW$!#pD1@!#iP$i!%R>6!'n=$3aQ35Q3_!sE%f{!tJ%!&UC<!yh%F!yh&E!yh&D!yh-7S;MeQ;Mei302LUpB2130i313LZB!s3$1i324SSP2pB0132i334SSP1!s4$3!%R`Bi343VAA!sS$4!sSE52BY!sR$5!sRE62ST!sR$6!{^Ci374FRhi!sT$7!sTE82WM!sR$8!sRE92MU!sR$9!sRE:2MI!sR$:!sR=i3;3FI'!w@$;i3<5H!+1B$013<i3=2XP!s2$=i3>2Hc!s2$>i3?2Hw!s2$?i3@3Hfl!s3$@i3A3Hi4!s3$Ai3B3PL!x4%Bi3C3PF!x3%Ci3D3PF!tu$3Di3E4PRNG!s4$Ei3F4HPFX!s4$Fi3G4BLEN!s4$Gi3H4BEND!s4$Hi3I4B!s^'Ii3J4BOD!x;%Ji3K3FOK!s3$Ki3L3FR!w#%Li3M3FPC!s3$Mi3N3A!sM&Ni3O2Hk!s2$Oi3P3A!sL&Pi3Q2HS!s2$Qi3R3PA!tP%Ri3S3DI!tO%Si3T3LOW!s3$Ti3U2F!wA%Ui3V2_H!v~$VpB012!#y[$!vC$25!s+$!#6M$!~k%8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$[!s+$?!s+$@!s+$!{]$2B!s+$!xs%!u9$2!t~$2E!s+$F!s+$!u'$2H!s+$!tv$2J!s+$!v&$2!+'h$!vP$2!wB$2O!s+$!xy$2Q!s+$R!s+$!v5$2!{}$2!zU$2!uZ%!u~$2!x4$2Zi3W2H!t:$3Wi3X4fue!yF%Xg03B!+Ho$!,\#~!,\#~!,\#7OTeo").
Qed.
End PrintfCore.
