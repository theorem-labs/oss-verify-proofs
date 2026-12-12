(* reloc-zl14c *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import F_memset F_memcpy F_memchr F_strnlen Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import Printf_zfacts F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_printf_core_intc () := KReplay.lz_vm "#$mtI47Corelib4Init9Datatypes3nat00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5PlainDF_printf_core_common6S_HEADI45stdpp9bitvector;definitions2bv00K!u6+7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!w?<6option00I!uQ=Z!sD/!sf24list00I9!x$x6C!wg$<P!wz%model4parg!t`?bool!yb~!ybA7ctx_all!tm=uni!{Q~!{QB4finvC!wsy3Lib4Step8rw_cells!u[~!u[&4PImg5psegsC56Stdlib6ZArith6BinInt1Z3add!}o>Z03!wS~!wS?8lo!vF&!#4$?7Z_to_b!w}{4Spec6Prelim7zlength!vM@1K!~kA2I!yv}5Cells4cell00K!t6~!t6-5K!#:T?2!sEA!vLC1!u<~!u</1!|-=mul!x_@2!sa<2le!|J~!|J&>!|J+iface7args_okC!u%+5Lists7ListDef5skipn!u%<6to_natI!sd:6Forall!#9V>prod!#7g~!#7g&!un2;fpcall_stmtC!#<]~!#<]08fp_ca!#7s~!#7s'!#5{73sfx!#:O}2FP4frm!#<~~!#<~>3Fok!uT~3Mem8bytes_a!yK~!yK$F_fmt_fp_lib2zb!|N25Logic3and00!#3U=t!s]82eq00!vE~3Mem7mem_!#AS|!vD&5FmtFp7INT_MAX!uc9or!#K/-!#F\72!sFB!#8;=pow!vh~5Frame5munch!|a~!|a?1W!uV~!uV&wmono!#Dd~!#Dd>hi!#Dd%!u]~!u]$3stk!u[~!u[&9F_pop_arg7va_area!tB~!tB&:F_syscalls7got_ssp!tC~!tC59ssp_guard!#IK~5Monad5implM!t6~!t6'mbind!#@$~!#@$2conv_in!#AD~!#AD2;!}F&loop!#Tq~!#Tq>POST!~Z~6MState2MS!#3g~!#3g$mkR!#:H<b2z!sC=sub!#;J;!#]j&2!y/~mon8PropExec7seg_rom!y#~!y#?9zb_!#Te$C!v0<!sF&!#Ay}Arr;u64s_!t9~!t9,4u64s!ue23Nat3mul!#5A~!#5A$1M!w0<4andb!zu=eqb!#4\~!#4\19conv_tail!#US=a!#Mu~7SysStep=impl_from_evt!#[g~Nodes4node!#JQ~!t6&7at_nodeI:!t7}ITree3Exc3exc!#MS=3ltb!{a~!{a&4munr!tR<4land!sD>no!#=C~!#Mv'8ZERO_PAD!xo~!w^%5epost!~l<3f!sC?s!#Ae{3Lib4Exec3evtI!#sS9?!s<2>Riscv!sE+=machine_stat!|[~!vj+4implC!#Rq68eq_ind_rK!#Ut:1!s^86!s^%!#>E~!#>E,6v_slti!#l;@9bv_signedK!#yeC1!sqAD!#m-%_obligation_!#UO<4lxor!swA;bv_un!tl%!#8b~ZBridgeA!t:'_lit_lan!tC~!tC+:!wk%_b2z!#|S@3Sem5alu64K!sN@5Instr5aluop04!#}OH4sext!zT~!zT/8alu!zV%!v{}8StepFast;sf_evt_step!vUHinstr08K!vUItree02!sSO1!#JCC1C!#5uX:fetch_word!shZ8is_ecallI!vHM!#aO=prod!uD=!v;&DecodeC:d!s-$_any!y,~!y,+8sf_congTK!vHY>!#:%&result01!|J~!|J/5v_!#4D~!#4D+Binr64_!#5g-!tD~!tD'6zr_b2z!#56M:!w?~!w?/7alu_and!#3JM:!sRN5!sRG;branch_cond02!#OW<negb!#8EH6bv_!#Og|!}$81!#;'D2w0!#>U@6bv_add!u,~!u,+<sf_!w=&pc!wkT1!#Gt~Exec8evt_done!#[0~!#[0=;implM_eq_ms!#G173a!u}$4!#D2%9micromega;ZifyClasses7rew_iff!$%Y<of_nat!smB5mkre!#H~87iff_sym!t034Znat5Nat2Z7inj!tS$!t3A6mkapp!$,W+5!sn$8PeanoNa!#[9+!t7B!sIA9is_nonneg!v1<>pow_po!sN'!#w_74True!#TO=:pow!sf+!ul4:ZM!uw,!s_$!yn$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!sI8!st13Op203!spE!#|_=unit!}&8!uR&B!u#&C!xb@CZ!sT$Checker_sound!sXA=!sX0C!xv<4f!wa9!z/;2!vSD5Psatz06!sOK4!v~>3Pol!wnF!sp&2!u>N1!|G@!xbF3!yTI!t6A!{[G5!t7I5!u%E7!#4';8land_0_l!#Xw;!#7V5!#8`+ltb_ge!uBF3!#F6~!#F6,lit!t|=modulo!sF<9mod_small!t{~!t{'<zb_lxor_sign!#\x~!#\x0add!#UH~4StepD!#Kv'!#\x&!#DU~!#z8'6w0!#M7~!t7,;lit_ad!#NM~!x$39b_addsext!#L=M6!sRHmsize04!#I=~!#I=&?sf_install_load!#J~@:bv_extract!$Je=N!#ZHL6BvBase@le_!$@J$to_wordI!#LzC4core00K!sOJ1!#O^H9bvmap_set!wC~!wC0load8_direc!tB~!tB,=sf_addr_ztobv!#l2;trans!#JP8f_equa!#zF<9add_assoc!uF~!uF+6!uF$1!t9~!t9+7sf_refl!#Pa~!#Pa>land_bound'!$->~!$->>nzmask_eq!tO~!tO?6S_INTC".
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
  Hypothesis SEP_F : ((138296 <= Fp /\ Fp + 232 <= 602648) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((602656 <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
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
        [ match goal with H : rw_cells _ _ 138288 _ |- _ => exact H end
        | match goal with H : rw_cells _ _ 602648 _ |- _ => exact H end ]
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
    ltac2:(KReplay.run1z_chk (kr_t_F_printf_core_intc ()) [] "#,^qp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000Op,2Stp,2Fpp,1Bp,2BSp,4SINKp,5TOPOKp,3OUTp,5OUTFPp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3fmtp,2APp,2VAp,5slotsp,3nla!s+$tf0OUg002MS11g0030S12g003NS13Q!s%1g0043S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Rg004XQ!tJ$5DS1<!tA$!t9&=O1S1>Q1;O2S1?Q11Q12Q!t@%@O1S1A!sf%5iS1B!sD'6!sa%CO1pB1!x0$D!x'$g006KS1EQ!s%$g006iS1Fg007IS1GO1Q!sA-9;S1H!s4$FQ1EO1!s-,!sJ%!u7/FQ1CO1S1IQ!s%$g009[!xl~!xljOLS1Jg00;ZS1Kg00<:S1L!{F3!u;+!u1m!u#PfFOJg00>6S1Mg00?_S1NfGg00ALS1Op,1qg00AiS1P!zo2Q1<!xw&!s$,S1QO2S1Rg00BG!t:&!v-,g00DGS1SQ1:f9O2f8f7Q!s4$g00DmS1TQ1Ef<O2O2f6!s?+FXS1UO2S1V!s9%f=O2f5f4O<S1WO4Q1MQ1NfHQ!tz%Q!tu0<!s21!{W&XO1S1YO1S1Z!u2-2S1[g00G6S1\g00GVS1]g00I>S1^g00JfS1_Q!s%gg00KES1`!t[%a!v]1b!s5/!s$7S1cf4O2g00KdS1dQ1]O1O3S1e!v%+I!v%8!ux%<Q1=!sl%f!sy/gO2S1hQ1\Q1]Q1^!uKV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,cO1!s$QS1i!sKE!s$~!s$~!s$~!s$~!s$5f4O2Q!#5@,jO4!#DD%fJfIO2!#5M%Kp,2AP!#4r$g00LDS1k!#9$$Q1Op,2VAg00MlS1lg00NIS1mQ!#B?$nfHO2!s$$1!t5,O4g00NgS1oQ1UfIO2S1pg00OCS1q!#=X3!#<]'!sB$APg00Q<S1r!#Ao$QZS1sfJO1!#<`&O3fHO9g00R:S1tg00R[S1uQ!s%,EQ1EO2S1v!s-$!s',S1wg00S;!#GNF!#GH$O7S1xg00U8S1yfcg00VlS1z!#>J$fLO2fIO3O3g00XgS1{fPO1g00ZJS1|p,1FfRO2g00\ES1}Q1NfQfDg00]mS1~fEO1O4Q1t!#CV'_[S20Q!vO%0O2S21g00`6S22f0Q1m!#9|&9O1O1S23O1O2O2i201cpB0120S24fFO3S25g00`RS26!t%$OfFQ!#>X$GO2O2Q1hO3S27!t7$!s=$HO2!t,$ZO1S28O2S29Q1Dg00`lS2:Q1Nf0O2Q!u7%1fIQ1~fLO1O4!#F8$i212m'pB1121S2;!uG&24fKO3S2<Q1p!t8$OfJ!t=&M!tT%m!#<J0!s%A=O1S2!#<g$2>O1S2?!{Q9S2@O2S2A!uS,N!t:,!#@L$2BO2S2CQ!w1+XO2Q1ofX!sW%!xH%O2S2D!tv$!sM+UO2S2EQ22fU!u3B!wa$!te2FO1S2GO1S2H!s}'2EQ1ofUg00bSS2I!t<1Y!tc%YQ!s?%S2Jg00d?S2K!sa$6Q1H!sa$dYS2LO3!s8$EfVQ1P!u^%3!t2&!sO+e9S2MO3!t0,V!t0%V!t0&!td-22!sX%YS2NQ2B!ud$9O1S2OO2S2P!t^%QfIQ!#HZ~!#HZY`OJ!u<$!zu$a!uI$g00f6S2Rg00g]!u#31q!t'&2APO6S2!#4<$fa!vH$g00iVS2TQ1N!s=/!#6-%a!#DU@!z+&UO1S2V!s2%WO1S2XO1O2S2Yg00k=!vP&!vLm!vB&O>S2ZO4!u:%m=S2[!u$$!ub$Q1R!s@$!~0&ap,1AQ1~!{_&1!s\'nbS2\!sY$!v},!uu0g010VS2]!#Ft&!#8{%g012KS2^!#8]0S2_!#H-'aQ2^!s[+!u%,!sT0`O4!zT'!s$%g014BS2ap,2StQ1NQ1Eg015jS2b!s9&!#6D$17RS2c!#8/%3OUTf^f\f[fZfYfXfWfVO:!sN%9FS2d!sN-!#8@&fxQ!#8-'aO2f^f0O7i224cnt'pB0122O5!ut$;=S2e!#9A>!#Se~,1F!|&82APOJS2fg01=9S2gg01>^S2hfu!#=b&RO2S2i!tc,!w}+@CS2jfYO1O2ftfs!sV'm!#Om&<Q15!{/%kO1S2l!{/%m!sN1!s%s2U!tA%nO1S2oO1!s$SS2pO1S2qO2S2rfrfqfpfofnfmflf!zp,@`S2sQ2qf^!#:;$SQ1:f^O2S2t!s3%!xP$O2S2u!#AI,1Af`!sV-[O2S2v!s3&U!s=+\!s0+ZO2fjfifhfgfffeOOfd!v[-!#3C-<!s5-!s+$2X!uG,w!uZ22S2xfcg01A=S2yQ1;O1S2zfbg01A_S2{Q1NO1O7O7fJ!#5o%c!#8:%RQ!#5G&d!~9%!#5B,d!~K/dQ2YQ!#3X%Q!#3S$d!#3S6d!#3S6Q2\!sT$!#3N8dQ2]Q!~|-dQ2^Q!~^5!t~2e!t~4e!s{/e!t~5e!t~7e!t~;e!t~<e!t~2e!t~7Q!#4W/Q!#4R/Q!#4M0bf`f_f^f]!#4U$O:!sI$!#4H7|!#4H+eO2fbf0O7!#4@'eQ2fQ2gQ2hfyQ!~>5Q2jf]!~9$xfwQ2mQ2rfvfuftfs!{|'!sO'!{o$b!{?-bO2S2|Q!{b3d!sI-_!s0+YO2S2}!s3&`O2Q2t!|}'fjfiOOfhQ2xfgQ2zffQ!z\/!xO0g!xO4h!wL/h!xO5h!xO7h!xO;h!xO<h!xO2h!xO9!tj0i!sg/i!tj5i!tj7i!tj;i!tj<i!tj2i!tj5!z9Nffdfcfbfa!zA%!z9>p+01A!z<,iO2ff!z<0i!z<,}!z<:a!z<$|f{!z<&zfyfxfw!zD'!z<0f!yq-fO2S2~!z<4h!sI-c!s0+]!s0+dO2Q2|!#8@-OOflQ2xfkQ2zfj!z93!x;,k!w8/l!x;5l!x;7l!x;;l!x;<l!x;2l!x;7!sS'm!tV5m!tV7m!tV;m!tV<m!tV2m!tV3!yiNj!#:{&!yq%!yiBE!yi,mO2fj!yi0m!yi+p+01B!yl:eO1O2!z]$p+01@!yr&~f}f|f{!yz'!yr0j!yO-jO2S30!yr4l!sI-g!s0+a!s0+hO2Q2~!#6>-OOfpQ2xfoQ2zfn!yr2!vu%o!x05p!x07p!x0;p!x0<p!x02p!x05!tA'q!tA7q!tA;q!tA<q!tA2q!tA1!yINn!#8i&!yQ%!yIBI!yI,qO2fn!yI0q!yI0F!yI:i!yI'Ep+01D!yI%p+01C!z#$!yc,!y]'!yU0n!y2-nO2S31!yU4p!sI-k!s0+e!s0+lO2Q30!#5W-OOftQ2xfsQ2zfr!#4I2!x#$s!x#7t!x#;t!x#<t!x#2t!x#3!t&'u!t&;u!t&<u!t&2u!t&/!y%Nr!#Hs-fj!y%BM!y%,uO2fr!y%0u!y%0J!y%:m!y%'Ip+01H!y%,G!y_$!yC,!y=7!y50r!xj-rO2S32!y54t!sI-o!s0+i!s0+pO2Q31!#4r-OOfxQ2xfwQ2zfv!#3d2!wt$w!wt;x!wt<x!wt2x!wt1!sd$y!sd<y!sd2y!sd,!xXNv!#EW-fn!xXBQ!xX,yO2fv!xX0y!xX0N!xX:q!xX'Mp+01L!xX,K!y6$!xr,!xl7!xX0v!x5-vO2S33!xX4x!sI-s!s0+m!s0+tO2Q32p!#4%9OOf|Q2xf{Q2zfz!~s3\f{!wb<|!wb2|!wb/!sK'}!sK2}!sK'!x,Nz!#CH-fr!x,BU!x,,}O2fz!x,0}!x,0R!x,:u!x,'Qp+01P!x,,Op+01Np!xG+p!xA6!x,0z!wb-zO2S34!x,4|!sI-wO2S35!s3&q!s=+xO2S36Q33p!#33?O!tm$AQ2xp!#@4$zf~!#>c6!sD&!w^/!s_&!wa%g01CN!~A'Q26Q10g01EOS37Q1C!~]/2S38Q37!#iH-39O3S3:g01Eo!yL+!sl&!sQ$Cg01GZS3;!sD,O2S3<g01I>Q1b!sK$!sC,2S3=O2S3>O3S3?p,8HS_INTC!wf$Yp+01XO2!$5vI!s%4?Q1AQ!$5'%!z9&1!$4X$!$4t-!s:'!$4lA!$4d%Q1JQ1K!#i,~!#i,ZEOJ!}<&FQ1RQ!$0f,GQ1[Q!$,s,HQ1hQ!#wi-I!#qv$!sC$J!#wi,Q!#wd2Q1lQ1n!#rc$!#wR2!#m&%!sp$!#wEDQ1r!vu$sfI!#w;/GO9Q1tQ1wQ1xQ1yp+02K!~Q,KO2fHO3O3Q1{fOO1Q!#uy%QO!#sc&PfDQ!#uo'25Q27Q29Q2;Q!#sM$2AQ!#qn-WO2Q1ofWQ!#q`2TO2S3@Q22fTQ!#p}+3@Q1ofTQ2IO2S3A!sW,!#p@$fTO2Q!s=%JQ2Q!#5Z?1Hg01IU!s9'O2S3Bg01K9S3Cg01KWS3DfVQ1UO2S3EQ3DfW!s3$O2g01L4S3F!#6B-[!#hh%U!wW$EO1O8Q!sH6g01MiS3GfWQ1O!#u3%TO2Q!$=Y$3EQ1m!u?$Q1Un010!s#$20000O2O2fUfTO8!s>1!#7Q>2^!w~,^O2f[!#7Q/^!#UC+s!#7N/!#=_$!#NB%!#CG,fifh!#6{/[!w\%v!#6q3]!#6q,X!s0+SO2Q!#\B'WO2!#Pq/Ofa!sj'm!#de21<Q2wO1S3HO1O1S3I!#dt'3JO2S3Kf`Q2zf_!#72-!#zu$!s+~!s+`2000i233padpB1123i244digs!s4$4i254j128!s4$5i263ahi!s3$6i273plp!s3$7i282za!s2$8i293s2!sg%9i2:4PFXA!s4$:i2;2B!s2%;i2<4body!s4$<i2=6prefix!s6$=i2>4arg!t:%>i2?1!t8%?i2@1w!s1$@i2A2fl!s2$Ai2B4ar!u,&B!s+$0i2C1k!s1$Ci2D2i4!s2$Di2E2st!s2$Ei2F1m!s1$Fi2G2fc!s2$Gi2H2F!sI%Hi2I3x31!s3$Ii2J3x30!s3$Ji2K3x29!s3$Ki2L3x!vG&Li2M3x27!s3$Mi2N3x26!s3$Ni2O3x1!s@%Oi2P3x1!s@%Pi2Q3x15!s3$Qi2R3x1!u#%Ri2S3x13!s3$Si2T3x12!s3$Ti2U3x1!tj%Ui2V3x1!tj%Vi2W2x!t5%Wi2X2x!t4%Xi2Y2x!t3%Yi2Z2x!sc%Zg01NFg01P7S3LQ1Ng01Q_S3M!{,$g01SH!$/0$!~>$O2S3NO1S3O!#4x3Q3BQ3Cf{g01U3S3Pf|!#4Y+UP!#59-Q!sT+Q3Dfz!#55%RQ3D!sZ&S3SO2!#4i0!#@K$1HQ1E!t1$W7S3Tf~g01WUS3Ug01X3S3VO1O2f~i2[2xpn0112[!#4S&S3Wf}f|fy!#5s:!t0%3Wf}Q3Gf|!#5r+x!#5r+R!#5r@yfx!#5r2!s401S3X!#6'>1[!#6''p+01D!#\~%!#61+S3Y!s?%6g01Y`Q3NQ3NQ!#y2~!#y2[g01[GS3Z!yP'f0O3g01[dS3[!s:/OL!uQ$?O2S3\!#I,+X!#I,9{!#I,&Wp+01V!#I,+Up+01!x3$Sp+01Rp!#IQ'p!#IK'!#90-!vx$!#8r+!s5&S3]!#9@2p+01C!#9C,}O2S3^Q!#I9'~O2S3_!s3&|O2S3`p!#J[?!#I9$G!#I9%FQ2zp+01E!#90+S3aQ!$0m-{Q!$0h,|!$0h8{Q!$0c0|!#@b$|Q2q!#C,$g01\AS3b!~@%]eS3cg01^lS3dQ!~V$Q!~Q&Q!~:=}Q3Pf~!~5&Q!}~0SQ3D!sA&S3e!}t7C!}t&}Q3!|z'UQ!}h%!s5$!}e3fp!#Qu%{!}h?CQ!sO&Q3Gf~!}k,z!}k,S!}kA{fz!}kA!}h@]!}h0F!uB%C!}h,!s<%6Q3\!$++$\3ms!$+'$!{S-Y!{S:|!v;'Xp+01W!{S,Vp!{XE!{S3B!{S1BO2S3g!{S7!#G'$3_Q36!sU,@O2S3hQ3^p!#R|?!{B%H!{B&G!{B&F!#AL,3fU!zt,|!{@/}!{@9}!sJ/~!sJ,Q!{2$Q3cQ!{$M!u@$Q3!#t4&!{-6eQ3D!sD1!z03!st$!#TF$@!{1&C!{11C!{13ip!#Z2'f}!{4?EQ!sR&Q3G!tT&!{7'|!{7,e!{7A}f|!{7^_!{70H!#iV%!{71H!{7+!{03[!{0:~!v:'Zp!{V%!{0'!{@%p!{:@!{03D!{01DO2S3j!{07F!x0%]Q34Q3gQ3!tq$!#8^,p!{,1!z{%J!z{&I!z{&H!z{/S3kf!zW&p!#YX$LO3g01`RS3lQ1HQ2L!s+$6!y8&C!znaf2!zk&E!zk8!#[^$!#6s%m!s6&!sQ%S3n!z{7I!#7'%2!zx&G!zx1G!zx3op!#\w/B!z{?IQ!sU&!z{&E!z{+p!#<K$!z~'m!z~>S3p!tY%!|=%!{/^c!{/0L!#k\%!#B&-!yc$L!{2<_!{2:1!vL'^p+01]!{2,\p+01[p!{L+p!{F6!{23HO2O2S3r!{5,HO2S3s!{57J!sR%t!sR,EO2S3uQ!#?e&p!{Z%S3vQ3jp!#8l?!{R%N!{R&M!{R&L!{R1w!#P:&012[!{;,B!{;/l!zn$!s6%!xL$!{LUQ2LQ3Pf1!{J8mQ3D!sA-!z34p!#d]'f1p!zaD!sT,Q3Gf1Q!z+N0Q!yGZQ2L!#d,$!w1$!yKX3rQ!y%%3tQ!x^%3!$=u&!|B$yp!x[c!#HS$g01a0S3z!wF$!w^&!xK,!wI$S3{O2!#5X$!sF${O3g01aJS3|!#5V+!xsSf1!#5/5D!#4w%}Q3D!tS0S3~!xy7Jp!#p|'!sU'p!#5v$!y#=!sZ/3!s]+!#4g/BO2S40!#4j&}!#4j>4!#>?&!s^%!yd2S42!yg2!#4m>d!#4m/M!t#%J!#4m,43!s?%!zL;`!zL2!ya$_p+01^!z<,]p!zAE!#4a2!$U^$44!#3z+IO2S45!#4a6K!sR%6Q3vQ3h!sX,GO2S4!$s9%!#3T'2S48p!#FW?OOS49p+01O!{2&N!{2&M!{2/i2]1b!v,$]Q3lQ1;g01afS4:Q48g01cTS4;Q12Q1YO1S4<g01d<S4=Q4<Q1Ug01d_S4>!s4%O2O3S4?O2S4@O2Q1;!{`$;f0!~<,3P!$K8z!s%/2p!#bM%4A!$HC1!s$-S4B!sC=!sI'CO1S4D!{I$U!$^;Q!s%~Q13Q2G!u4C!s$aS4EO2S4FO2!z'%G!#5M%]S4H!y?%!xD/g01eRS4Ig01f0S4JQ1:Q48O2S4KQ!$\}'2oO1S4LO2S4MO2!vs&4MO2S4N!t5'OQ!t,&EQ3T!#3i+!yJ$4C!ti$2!~i$6!tP2Q4If0Q4EO2Q!u',PQ4GO3i2^1z!u3$^Q3zQ1;Q4GO2Q4Kg01fZ!|`+1O6!s}&4O!s^$eQ!{l$!{@$g01hOS4Q!s6'O6g01j=S4Rg01jeS4S!|>%kQS4T!{u$:Q4?O3S4UO3S4Vg01l<S4WQ48Q4?O2!t:,VQ4GQ1;eO3g01mlS4X!#8]K42Q!#5/9!~WBQ4=Q1@!}A-!yl%!$~v13!sA4<!~e&Y!yD5Z!s95[Q4>Q1@Q4[!~x%\g01o\Q4S!tM$>!y%$=O1S4]!sO$!s7$!sn$2O3!sI,4!t@$^!sI&4^!sD%?O4S4_!u8$5O1S4`Q2gg020HS4a!vu$!s+?g0215!$Sx$4bg021bS4cQ1;!#65$2Q4bO4Q!s8+XO2S4d!s;2^O2S4e!s{'b!s?%Q3h!sd&!sQ+,2gpO2S4f!tT1!sW'45!sW&S4g!t',\O2S4h!sR2p+01T!sT+iO4S4jO4S4k!sE,`O2S4l!ul7!sj-V!sj+m!tS&2rO2S4n!tj48!sP+o!uF'Q1VO2S4p!uD:6!v[4ZO2S4q!tU6R!t'+rO4S4s!vR$2z!x#=!sb-W!sb+t!u9'mO2S4u!t_47!sP+v!wY-t!wY$w!u;92u!sZ+x!tA,[O2S4y!tZ6S!sT+zO4O4S4{!sn'iO2S4|!uA>Q44!sc+}!s9'GO2S4~!t76U!sR'50!w#/_O2S51!t-93v!sZ+2!sX,YO2S53!t06Q!sT+4O4S55O4O4O4p!#^^,!#;H43HO1S56O1S57!~Z+2S58p!#?W8Q3zQ1BQ1AO1S59!tJ$AQ4\O2S5:!#GQ$59g022DS5;Q1NQ2xO2Q5:O3dS5<!sc$HQ2LO2S5=!#G~$g023FS5>Q4\O1Q2L!sP$?!t5'ug024FS5@!#p\$5!tE$BQ4cQ5Ag0252S5CQ!sD$Q4_Q4`O4O2S5D!tX&Bg025RS5E!t'%5D!t'$Fg026CS5GQ1;!#3S$80S5HQ3cQ2g!z~=!s+$54Q53!|1%!w{,!wu+]!#3D,!#379!#DC'JO2S5I!wx+J!x5,]O2S5KQ50O4S5LO4S5M!sC,aO2S5N!t&1tQ4nQ!~B%p!tD>!#F$,LO2O2S5O!~M+yQ4zO4S5P!{j$5Q!~$C!#6M$S5RQ!}k53s!uL+SO4Q!}^,xQ4hQ4i!t1%TQ!|jA!#HV1!#Ue$5!|S,V!sN%f0O2S5WQ4mO4Q!#6:+vQ4qQ4rO4S5X!t>%Y!{p%PQ!{A%O!{A&N!#Gr,2i2_1tpB012_!#=n$f0O5!#G|&298S5ZQ1V!~B%5[Q!#GG33TQ1U!#@]&DQ4!zq$\O1S5!xB$^O2S5_!#Bf&!#A\%5]!#AE2!sl$f0O2O2Q!sU+!#A0&5_O2Q!#B~$!sT%5]!v8%`g02:eS5aQ5]g02<[S5bQ5\O1!#@:,!tt/5`!t/+e!sE3!t-&V!t9+4!$4m%!sU05[!s5&4Rg02>ES5c!v<&3S5dg02?1S5e!vO'!tS+5dQ5_!#Ag$Q!#AbM!#S6+nQ!#Rq8Kp!$?Y,!#Rq+D!#Rq>!sZ/!#Rq9CO2S5f!#Rq&n!#Rq>5g!#Qp$!#c1$!$2XN1e!#R`/N!sn%K!#R`,5!$H-$!#DW1S5i!{Y&!}j/!|k55VQ4~!|3+!{z%!{wB!#E:<<!#E:6!#O$-!$pJ$>!#Dv%5j!#E135k!s95l!#ED%5lO2O3S5mg02@`S5nQ5c!#D|%!#E?-!si$!#E?/1=O1S5o!sI-j!sI0!sd+4]!t0%pO4S5qQ4`!#8F+!vdEc!}<,!vl8!#<W2<Q!#<G+S5rO2S5s!w68!#<J$!#<B'5mO2S5t!#<B&Q!#<=$58O2Q5tO3dS5uQ!#<2&Q5>Q5m!#<,+v!sp$!#;m%Q!#;h'!ub$!#;h$w!#;h&Q5E!sa%5w!sa$xQ!#;^&Q!#;YI4rQ4q!#9=%l!#7l23g!#;YMKO2S5y!#80'zQ4e!w'$S5{O4S5|!#;L+bO2S5}!wb1R!#;LSM!#5'%!u2%!#:9$S5~O4O4S60!#;IA!#>E%S61Q4uQ4g!#;01!#=W%O4S62!#;0PK!td-S63Q5WQ4tO4Q!#>4'5S!#=F'6!z7$S65!z<%QQ!yr%P!yr&O!#:{-!#:v%5dQ5_!#:v'EQ1UQ!#i?Y!#c?$F!#c+$66!#7<9Lp!#{v'!#7<-E!#7<>!sZ/!#7<9D!#pp'66!#79>67!#w{%!s[%!#79Nf!#79/O!sn%L!#79,6!#67$!#bs5!wo%!yZ/!xt563!|2'yO2S69!xT+!xC%!x@E!#>W&!#<3$!#8WMp!#4i3S6!}7$PQ!#4J9!#8Z9!#8]:!#W-=3!sb4XO1S6;O1S6<!#8],6=!s3/>O1!s$AS6?!#95%6?O2O3S6@g02ALS6Ag02B8!#975!s{$!#97,U!sA-=!sA-2Q!tl%B!#7{/!s+%!u%/O1S6CQ4>Q6BQ6C!tS%DO4S6E!#9X%!w&'1H!#D~$BjS6Fg02CHS6G!#BO$Q1VO3S6HO1S6I!#Nr6<!vi4!#d_$W!v7=JO2S6K!ss956O1S6L!sS,MO2S6N!#l916Op!#:OE6@O2S6P!#:O2sO2Q6PO3dS6Q!#:O/6@!#:O'6R!#:O8!vY$O4O2S6S!#:O-!sa$6S!sa$Tg02D5S6UQ!#:Q4!}7Ep!}+9f0!}';2i2`1y!}0$`S6V!x;%Q6FQ!x1'g02EbS6WO3S6XO1g02FGS6YQ1:Q5sQ4TQ6BQ1:Q6DO3O3S6ZQ!sB+!wh%4`O2S6[O3S6\!wN-101Q6Og02FlS6]Q6IQ5rQ6JQ6MQ4`!z1$DQ3z!vS$JO2!s1'MO2O9O4!#3%+!zB'6N!~Fa<Q!%IB:O1S6^!}B'^!{m%_Q!}=$H]!|z&!#C''5o!}88U!s<'!}'&YO1S6`!|j'`!s{%aO4S6b!|j7Q6HQ3!{X5<Q!{P/cO2S6d!{P3e!{PH_O2S6f!{P26NO2Q6f!zS$g!{P1_!{P,h!{P:b!{P+i!{P0_O1Q6i!sa$jQ6UQ!z1,X!yP&6N!yl-a!yl%k!sB,!ya%l!ya3eQ6]Q6HQ6MQ3JQ6c!y\'a!yQ&3JO2S6m!y_'!vL$nO9O4g02IOS6o!yg&!wB-3K!v[:S6pg02K8S6q!#?/'!#j#5O5p!#\Z$fQ6p!#x%+a!#x%6`p!$#i$mQ2r!s9&!#x+AQ5UQ5IQ2uQ5OQ47Q3]Q3sQ!#w&$!$6L<!$#3$!uR@rQ3zQ3cQ6p!x#%!s1$Q6rO3ef9p!u7$!u&0!t|Hp!$@FIp+!$kECp!#~b2!$vL7!%'B0g02M;S6s!%?_$!t3$!$?L%RQ1\Q1vQ5C!x%%!$c%'O4!s@5AP!$d4$APQ1nO2!sI7Fp!sI%Fp!#::2!%N=$!s$&!sb71B!#IB$!$O%$!sI%dQ1vO1O3!s$%S6t!$N0$!u7$3S6u!u:$!%3:'!s>+v!$qV'!s9$Q2Y!%LX8!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO!$hg-!s$<S6wO4S6xQ!%-W&!vM$!%%Y+S6yQ!%$X&!sA&!${e1S6z!sH32VAQ!$oc/4S6{!wW2!#i/2!#A>91<Q17O1!s$=S6|!un+!#B>K!sA12k!t/?!t3%}O2O1S6~!%Rz,70O4S71!uK/6}Q2`O4S72O2S73O2S74O2S75O2S76O2S77O2S78O2fYQ6sQ6uQ78fU!s1$vQ77fQ!s1$xQ76fM!s1$yQ75fI!s1$zQ74fE!s1${Q73fAQ6sQ71Q72f=f<!#@z$!s$,!$qT~!$qTY!}S%Je!%7T+g02MVS79Q3?Q26Q1Eg02N=S7:Q3<O1S7;!$pz$Q7:Q3=O1S7<O2S7=O3S7>g02N]S7?Q1!#O[$6Q10O1Q7:!sp%O1!s?$0g02OB!s9%Q7:f1!sI$f0O1!$Mk%0f1!$Z:$2O_!s1$2!#NE%`i2a1x!s1$aS7@Q3<Q7;!#<+%7;O2Q3>Q7=g02PB!t8%!tW&!s%$g02PhQ7:!s%&1lg02QHQ1bQ1n!sj&1nO2Q3=Q7<!s{'<O2OBO<S7Af:O4S7BQ7>Q79Q3:!u6+Q38O1S7C!s1$9O1S7DO3S7EQ!u~?7@Q38Q7C!t6'CO2Q39Q7!#E6&7DO2O<S7Ff<O4S7GQ7Eg02QkS7H!${@%!$K,%7IO1S7J!$YZ$!uQ$IO1O2S7KQ!sQ/FO2S7LO1S7M!sQ-!$>D$7N!sQ$!u1$O!sD'!t&$P!s?$!xT$Q!s?'!x]$R!s?$!un$S!s?'CO2S7T!s?$!y?$U!s?';O2S7Vg02RPS7W!%dd&<Q!%~e$S7XO2S7YQ22Q1UQ2BO2S7Z!sb'XO2!s?'NQ2B!s7$S7[O2!$mP-S7\!sV&!sd%]g02S8S7^g02STS7_!s`%f1!y]$000i2b2Ha!y^$bS7`Q7]Q7^!tA'!t'/!sF$aQ!u+%2OO2S7bQ!tl+2O!tl,P!ta3c!s|&!tL%2O!tL,!tF'd!tF0!sh0!sF$e!zQ$dg02T8S7fO1Q1FQ7fO1g02TdS7gQ1Ef!x/$hg02UBS7i!ys$g02U`S7jg02VDS7k!s;'VoS7lQ1KQ1Kg02WNS7mg02WnS7nQ!sL&Q!sG'Q!sB$XRS7o!|I%Y=S7p!t_$UO2S7qg02Y`S7rg02ZGS7s!sA$4O2S7tO4g02ZjS7uO7S7vQ2yQ1KO1Q7vO8g02[J!t<,mO2S7wg02[lf0f!#Mh$HQ2M!$CV&g02\^f0f2O2Q2MO3dg02]J!tU%f1O3O4S7xi2c4__ffpB212ci2d8__varmap!s8$di2e5__wit!s5$ei2f4__x1!wM$fS7y!}Y$1!$c+%!vn$z!wO-fS7{!#Q`$Xf}O2i2g7__arith!su$gi2h8__sat129!s8$hi2i!s8&30!s8$ii2j!s8'1!s8$ji2k!s8'2!s8$ki2l5cstr4!s5$li2m!s5$3!s5$mi2n!s5$!sS%ni2o!s5$!st%oi2p!s5$!t=%pi2q4cstr!s4$qi2r4LZB!sB%ri2s3LU!s3%s!$zf-Q!#52%GQ7EQ7JQ7KQ7MQ7NQ7OQ7PQ7QQ7RQ7SQ7TQ7UQ7VQ7YQ7\Q7`Q7aQ7bQ7cQ7dQ!zs&!s%%\Q7fg02]iS7|g02^US7}!yd%_>!s-&g!sO$!$BL&g02`HS7~!s;$_Q1`O1O2S80O3Q!s;&`O2S81O3g02a1S82O2Q1d!{{$O3!|,-a]S83Q1EQ!|3%2O2S84f1!s5&3O2O4Q!|<&Q7j!{d7Q!{{9Q!{v'b;S85!t0$tQ!{d&!%vE%2S86O3S87g02b^Q!sL&!sI%!%ob%2Q!|Z&gO2O3O4Q!|9$88!|9+88O8Q7wQ7x!{;%!{/%!z~%!zv%i2t4__x!#h?$ti2u4__x!#;l$uS89!wL,2!%{0&0!{B$8:Q1Of2!tI&!sD,1!vC%;Q1Of3!sD&!{l/!s+$!$y|$uS8<f0p,1qQ7:!#9Y+OO2O1S8=p+01NfvO!{/%g!{z%!{n%!{b%!{V%!{M%!{D%!{;%!{2%!{%%!zy%!zq%!zj%!ty+p+01A!tH0BO2S8>O1S8?O!%}Z$e!sT240!s?+!{Mo!z8%!z6'Q7h!yk_!y`$r!y0&28!zb%!y-$@!y-,@!y-CS8A!ti$of0!sk$Q1of1!s0$!#5&/8Bf0Q8=fuO2!wmr1oQ8?!t?$eQ1oQ4!tU%efgff!wBl7yQ!#7;&Mfr!u9t!#5`q!y<2!#4G$84f1g02cES8C!#qY$4S8D!yV`87!yV-@!yV-E!yV,E!yVC!#3V$S8F!u4'oQ8:!su$!s1$;!s1$!~w5S8Gf0!}K0P!~m%H!wk%qO3!wkr1o!~<&@!tE0C!tE%IO2!tx$e!sN/5f!s<+!~d~!~doBO2S8J!x7+K!x7,K!~gEL!~g,B!~g+B!~g3Mf0Q8Hfp!~gxI!t?$!wK$5f!s2&!|l~O1Q!|RDg02ccS8N!wI9v!wcG86!wX&O7S8O!wZ,O!|kKP!u3&20!#EO$!#=2&QO2S8RQ20Q7z!wv$!#='$S!}$9Tf0Q7Dp+01Yfo!|nt!%'>&p!$?p$S8UQ1o!s3$!#QS$2eQ20Q!s<-!%EA$!|i~!|iG!xF\g02dGS8V!}0'HO2S8W!xV-X!xV,X!}2EY!xM,22f0!%H:%S8Z!xK&22f1!s;&!}E1[!#:u$Ufn!#:u~!#:uc!w_~!w_2!#5d,qO2S8\!#5d']O7S8^!w],^!w]E_!}+1!%3Q%S8`!}&-!t6&a!w`3b!w`%Tfm!w`t!|z/GO2!|a&G!&>}%!|an!#6'2!#?a$!x&+!wk;!wh@!#L8$!$jO'8cQ7rQ8c!wm&!#@AA!sS%!xB'O7!x/;Q!%QG/!t=/d!s>/!x>%f0!wfu!t62!w_r8_Q!yv'Wfl!yv~01J!yv+J!yvu!~x~!~x68Vg02dnS8!tH$8JQ1:O3S8f!#7\,g!~},g!~}Eh!#7\2PO2!#w9$!#7Y'!&Hq$8i!~z1j!x&%Qfj!x&sOsO9O4!$>9%!#~I0!$$1$2MQ3KQ!$&C2p!$SD93eOB!ss?LQ6KQ!$3b38k!sv@5^g02eQQ5]O1O6OBi2v3sfE!u7$vOB!s-%Q3{f0O6i2w1H!s8$w!$@^U{!$}'5B!#bq$8l!$@j9Hp!%2O'!#}7-A!$@j>!sZ/!$@j9@!$@j'8l!$@j>8m!$?z$!#~@$!%'VA!$@x>b!$@x/K!s|%H!$@x,8n!s?%!$|m:^!$'j0!%+'$!$%Y$!$|m+!$%_F!$G32G!{z%oQ47!$|`6!$}4$8pQ3jQ3^Q3u!$+?%!$&J<!$+?$M!$pg%L!z6&K!z60p!%El%6!u]$wp+!%Pe$!s5&!#s=$n20!v~%1012!w/&!sF&0O1Q!%C;-!%K1/}!#ME$}!%K1'Q!%CB-!sQ0~!sQ%~!sQ&Q!%<<3M!%3Y%HQ2M!s+$!#72,C!#72'C!sf+!%4P1!sT-B!sT+B!sT&g02f3S8q!{y$!v^$!%<%%8rQ2!#Oe$E!u1+Q3P!v4%!%ET$8S!t7%Q8Q!sF,2f1!sF&!#o,%8sQ8S!sF,3!#kP$!sF+g02fO!s|%f0!w4+001!{5$!u='`!s+$aS8!~+'8!%]q$`!s+$aS8u!#6=$DQ1UQ!#yp$7>Q7Af8O4S8v!#vq+7EQ7Ff:O4S8w!s3$HQ!#a-$x!vD%Q8?O2S8y!#:c&!#:]Pp-0!#:`qg02foS8z!sE7f3O6O7S8{!#p-/!#fsBx4__p!#ny$xS8|!u%&20Q21!#PQ$}Q!#n|0!s+$xS8~f0!yS&Q!yS$!s0$f>!#PEr!sv&wO4!yK&2LQ3CQ2MQ8rO2O3S90eQ90Q!%6Yn}Q66!%6<7!%D@%H!%D@+S91p!%z'/!%6I@Q!sU&!%D,%FQ!%5eA9!%5e01Q!%5$R!$/R'!#F[$9!se$!%58W44Q!%4n$!%4X'47Q3up!%4;B9!$t9%!%4;=!u;$!%46%Q4:Q3jQ!%3Q>4Ip+01E!$k/$95!%+g+96!%-l'97!%-l4Q4I!$iO%3jO2S98Q4MO2Q!%-D'99Q!s]&!$%C$Q!#oS%;Q4PQ!t&+!$kY&!t`5D!%-F19:O2Q98Q5a!sD$g02gSS9;!sQ%!#44$!#3|$8xQ!#3iZ!#3fY^!#FDN9<Q1EQ8`Q!#E{19=!#E{&>!#E{s2!$mQ,99Q9:!%1N%3jQ!$|A$Q!s1'O6Q4RQ4S!yL$UO3S9>Q4W!s4$!%1#-9>Q9:!$n>T9!%0z;!{>BQ4\!$z:$!$dy3kQ!%'s2mQ!%'M43!%$^'9?!$~w&Q93O2S9@Q!%&V3{!$bK3!%$$&96O2Q50!$zX$!$~[0!$~+<5<Q5?Q5F!$g<A5MQ!$z3752O4Q9@Q!$yN%9AQ2zQ!$w1G!vz$_!x?'u!x?$Q96!$w7+Q5ZQ93!uL$S9BQ!$w27!#Ga%!}Q/F!#33%C!s-&DO1O2O2S9E!$w>1!s[%95!sN&FO1S9G!~g,!t33!$wV%!sm+!~{1!t[-9!#FQ$9H!$wn1!s>'IQ5aQ9GQ5bQ9FO!$wd8!sq'!&t+$9H!$wi;93!t4+96!#EF%!sU/9B!s5&4RQ5c!vn&3S9JQ5e!v|'!|G,JQ9H!$w_aDp!$KT$UO2S9K!$wl7!#<I%I!#<I-Lp+!&=r-!$wy@Q!sU&!#<I%GQ!$w=A!$vX8!{-&!zq%!{L&!$ro<!#8R-9C!#8H,M!$s/;!$vu:5mQ!$tC1!tRJ9E!t:=!$sy;5uQ5vQ!$rUC5|Q!$p~8v!~?&!$pD$9NQ2zQ!$nMN!z7,MO3Q9E!~?$!#K=$9DQ2LQ8tQ8uf0!}u&G!}E&OQ4E!}_%g02i=!#w-%G!%D|$9PQ2PO2S9Q!z>$oQ4Mf0!t@&^S9R!~@&9PQ9R!#J3/;O4S9S!#J32=O4S9T!#J3%!#x\'!tU$UO1S9V!#J@%7:Q!s7%WO2S9X!sT0GO2S9YO1S9Z!sT-!s7$[O2S9\!#>,<WQ2BQ4LO2S9]!$=w+4L!$=w'4MO!$=w09^!$=w/4L!$=w39_!$=w/!sh0!sF$`!#L8t!#KT,!#f6?!#_X'2Q2oO1O3S9aQ7r!$4\&tQ9aO3S9b!#_q&!#uoFx!u,&8}!x}%Q1Of1!yC&c!#uY5x!#LA'V!#LA'VfC!#LABi2y!$<%&!sP%yi2z!s8'!$3{$z!s+$!#e8N9Qg02i]Q!{<$Q!z]%!zM%9VQ9XQ9ZQ!yU>9]Q9^Q9_Q!xA=!#Dhd!#lJVqQ7rQ!x4+!sSA9bQ8VQ!#eT,!xcC!xZ$`!#X1'Q9c!|<%9c!#e=%!x`/!#F:$VfC!#F:Gy!s+$!x5TO3O6!#4r+MO2g02j@!s5%!xBS!x6;9<Q!#HX&TfA!#HXu6!#T269DO3!#S{_Q3CQ9K!#>Z%I!#>Z%d!#>Z6M!#>Z%K!#>Z-ep!$cv/F!#>Z>MQ!sU&!#>Z%I!#eN/E!#eN'9K!#eN=!~m%!#fA$!%#7Og!#e=/P!sn%M!#e=+!s<%!%7G19f!%0QEzQ4y!%E+%!#HU'!%0,3CO2S9!%0^NLO2S9!%R0&Q51Q4tO4S9iO!%KE,cO2S9j!so061Q4nQ5S!#>X$!t1=!#fF,NO!%0X,!%/a'O4S9k!%DxB!%3A$S9lQ4uQ5J!%D_2!%2`$O4S9m!%0UPL!ta-S9n!sK0!#Jz/f0!#Ja$O2Q5RO4Q5}Q4j!#B[+R!#A;%Q!#A;%P!#X>:g02l0Q5sQ4;!$wv$O2S9oO2S9pQ!#LL%u!tQ$;O2S9qQ5C!s4%!tb5!%n:%9rQ!$z<19rQ6WO3O1S9sf0Q!$yW/001O4!s{-VQ6OO4S9t!#Z41!x%'Q5rQ4`!t7%u!to&!td/!tL+9sQ9pf!#nM-100O4Q!t$5V!sm?!u;-f0O3O1Q9pQ9u!s}F!u#-9o!wn$!t5IQ1V!vJ%vf0!t810!t84zQ9qQ9tO2!t=,!#N5$5sO2!tE&S9wg02m^S9x!tZ+6!vU=vQ9w!uW;e!s]@!v6<eQ6Wg02oSO6Q6\g031<!x5+6Q6Zg032jS9yQ5s!zA&3!tp?sQ6ZQ!%$42O4S9zQ9tQ9q!#P7+9!#3q&!~-/!}H5!|u+9r!|\SQ6@Q!%08'!t:Kp!t24S9{!t5%!%-r$!}k6Q6QQ6RQ6TQ5G!xc$q!%@wKiQ4h!#59%}!#4+23j!#7?MM!#6'+4l!u:$!#79-dO2S9!uc2lQ4n!%?K$!#79JO!#79-!#6E'O4S9}!#79B!#:%$S9~Q4uQ5z!%@h2!#9>%:0O4S:1!#7<P!%BQ-S:!%]k%Q3Z!sQ$;!~w$2Q61O4Q9jQ5L!yO,SQ3[!sK,!xR%!xJ%Q!#QL5!{$$f0O5!z~,!y/+N!z>:_Q!%,d'!sR'!#3Y%!#3V$3!%7C$:3!$&36S:4!z-<gQ6hQ!%++$!#TM4!wT/!vk5:2Q4p!v-4S:5!v1$!#DY$!u~=`!u736WO3Q6kQ!%+}3:4Q6]Q:3!%+}56mQ!%+g$!vi6d!vi9!%3K;!$w;1!%>n4!sS2ZO1S:!'py,S:!$xk3S:8!s959!%4-%:9O2O3S::g034[g035GQ2M!%>J5!sk$!sQ$;!sD&2B!sD-7O!%>M'4<!s8$6O1S:<Q!%|$$:<!sb%=O5S:>!#4rQ!}s/!%|HU3Q!%{MDO!v3$?O2S:@O2S:A!#7A9!tT,!wH'!&`H+O2S:B!{I:S:C!%5v/::O2S:!%e[&!%5v'dO2Q:DO3d!%5s/::!%5s&!%5p8!vo$O4O2S:EO!%5p,!s^$:EO3dg0363Q!#^T+!tl%!%5W$2iQ!%wu':=O3O3S:FQ1bQ1Ig037gQ1:g038P!s-&nf0O1O4i2{2bs!|R${Q:@!}m&1ug039nS:GQ1DO2Q5CQ!s1$g03:Wg03;@!yF$;Q:;f0Q:5!%4~$S!%71&dQ6[!#4h+!sC%QO4!}b&a!~w&:CO2S:Hg03<0!%#O%PQ1R!%%'+3gO!%+%,+01A!s62@!s6-!xA&9W!&n8$!s<&f~!sI51!'P>-!%%j3!s2b!&'M>!s$H!u4/Q:@O1S:I!%/7-nla!u|/!+#l$!uZ3!'Sl$2!ur?!#411!s2-2l!tkI1V!s4+6~!%-%<!vwa!%}V4!s$D!ts03v!x|/}!s3,^Q1c!&MS$!%2jD!s$%Q1iQ:@Q:FfwQ!%qj%]O1!~g$]Q:IO2O2g03=dQ:F!#@'$!'__32n!tu,S:JO2S:KQ1OQ1RQ7:Q1iO1!si$?VS:L!|l$F!#Hr+1RQ:<O2S:MO2S:!&]I&:KO2Q!sS5!#IG$2iO2!#7X$2Q:NQ9yQ2iQ4<!~|$Q9x!sy'O6g03@4Q1E!#7F'O1Q:M!u;+OQ1Q!sn&S:OQ8qQ1EQ:OQ:Mg03@Q!sK%!sH$3O4O6!sv$A4!s=$:JQ1QQ1i!%&o%:JO2O5O5O:g03B_Q:HO1O;!#u|+5IQ!#7^$PQ!#u|5p+01KQ!#8+$QO2S:R!#u_0p+01JQ!#uN3f0!sZ$O2Q!sW+!#uI2!s`%!sL%S:S!#t8'5IO2S:T!$%D%JQ!$%?$J!#kP/<O4!#kM2>O4!s0$!$Iu$!#jz,HO2S:UO1S:!#kP,!s7%WO2S:X!$&%~!$&%,X!$&%MQ1EQ8Z!$%~1!$M|&p!$%{~!we+Q:T!x1+S!#y85:!#y;&:@!#HC%!sM/:P!s5&!#qw$!yz%3S:YQ5e!z0'!tA+:YQ:S!#y0^D!xV$!#aQ$:Z!s6&J!s6&[!#aa6N!z?&L!#aa,:\p!%F^/G!#aa>NQ!sU&!#aa%J!#aa/F!#aa':Z!#aaC!$7H$!#aaOh!#aa/Q!sn%N!#aa0Q!#zP9!#J0B:A!#J0/S:]!#M;+!#C&$!#J13!%r&E!s8/<!sA4!s5$2!%_z-:^!#9Z2S:_!s95`!#HY&!%Td$:aQ!%r/-28!#H4,_O!%_v-!sA0^!sA&5pO4S:b!#H10!#R-9!#Qu$!s8&!#QE&:R!#TU,wQ:0O4Q4|Q!va/!%OQ$!#Ml5!#Fb0aO2S:c!#Fb1:BO2Q:c!#Fb3a!#FbA!%UT':d!#Fb/aO1Q:d!su$!%qLQ50Q5K!#US$9jQ!$3@$!#W=BN!#V/+5N!yz$!#W=-eO2S:e!w%4n!#f3$!#W=JP!#W=-!#VI%O!&8IE!#Yo$S:f!xC05W!x;-!s<&x!#YJ-!#WBN!#i;/:AQ9lO4Q9|Q5{!#M;+T!y5&S!y5&R!$%I;5yQ:@O3Q:Rf0O5g03D!s_$KQ:?!#;p/=O4S:g!#;s2?O4S:hQ7E!#sQ&!#;v,IO2S:iO1S:j!#;v,i!#5y$k!$aWT|Q8~f0Q!#4C$XQ2!&i=%X!$|Hu!u_%!uO/:jQ!u&V!$h<B!#zYE!$h'$:?!%$['!$gF;!w&%:?!$f|t!'Uj%!t-%Q!%%>$:Qp!%xS&!$-f%!#;O,1mQ2F!#6W$lO2S:mQ!%wbY:[!#<s%L!#n+%!#</4P!tG&N!#<p-np!%\Z/I!#<p>PQ!sU&!#<p%L!#<p/HO2S:o!#<s&[!#<sC!&~M%!#<sNj!#<s/S!sn%P!#<s0S!#wV2:p!#g0EmQ4e!#6[%|!$@s$!#6[COO2S:q!#5P'}Q9l!#6^0fO2!si0:fQ4n!#eU$!#6[JQ!#Hy$r!#h'3O4S:s!#6aA!#8}%S:t!#6a/69!#6a6!#8n%S:u!#6dRO!tr%v!#6g-~O4Q:eQ9iO4S:w!#6j&U!#6j%T!#6j%S!#vx3^Q3|!|0/!#Lt$xQ!$w0/p!#hE&!sY%f0Q:mg03FN!sZ%!#72->!#K|4@!#K|$:VQ:!$7x0JO2S:yO1!#7%,yO1O2!#6~TYQ!$}1&YfrO2S:z!#3lq2S:{O6!#3q,m!#3q%mp!#{o&Q!%l?$!{c/!yG;!y62!xS/!wN%MQ!#4K$|O2S:}!#BN0!yE&!xSHS:~Q!%mH;!$,P+d!#4x%K!#4x;O!tg+!#4x+;!w7$!%jO+H!#4x>OQ!sU&!#4x%K!#4x/GO2S;1!#4x%9d!#4xC!$FF$!#4xOi!#4x/R!sn%O!#4x+!#b+$RQ2fQ:~!$[J+f!$[J0!$[:$ep+01d!%pI%:@p+01bp+01ap!%nb'p!&q1'p+01\Q:vQ:qQ2uQ:rQ9hQ3vQ:}Q5yp!$[n?!$k0$!xN?;2Q!%pI$:~O!%pI&:~Q;2O3ef>p!u7$!u&0!t|Hp!%pbgQ:|p!y70!'b=<p!%p]9Q!%pN-S!$lX%RQ!%nR,SO3S;3Q!%nR3!s>$!#>Z$!%gT&SQ2YQ6wO4S;5Q!%kD-S!%kD,;!~C%}!sA,!%kD2;7!sH3!%kD5;8!tI26|Q70O4S;9!s<0!%i5%;:O2S;;O2S;<O2S;=O2S;>O2S;?O2S;@O2f^Q6sQ;3Q;@fZ!s1$4Q;?fV!s1$5Q;>fR!s1$6Q;=fN!s1$7Q;<fJ!s1$8Q;;fF!s1$9Q;:fBfA!#:r$!s$,!%i5~!%i5]SOJe!'s6+!#9a/?O4S;A!#9d2AO4S;BQ7E!#G>&!#9g,KO2S;CO1S;D!#9j+;C!#4|$E!#9mS!%Ko,!|F$C!#]Kr!+3j/!ua%!uQ/;DQ!u+V89Q!%U87TO2O1S;!}L$Sf{!%U8~1FQ9[O!%T{6FQ;1!s?+!uhlAQ8Bf0Q;FfzO!%G/u9[!%Rp+;!%T=$eflfk!u7l!z#-Rfw!u9t!w-lFQ!%P73U!yl%G!u2%vO!%P7{EQ:W!%O}4EQ:o!s<+!u^lLQ8Mf0Q;G!%YXx:W!%Mo+:o!s2&!u3lPQ!%Jz,^ftO!%Jz~QO2S;H!$zz'!%Jz,!s<-!%Jz&!uYj!$YV&!%hr%Q7|Q7}Q1E!%h4&aO2!s7&80Q81O3O3Q!%h:8!%Zl&!s+54f2!#Y$&O!s2=!#YL'O4!%Gh~!%hN&7O2S;I!%BL+!$[s'!tAP!%%G94O6!tYA;IQ8VQ!%Ml,!%Mi/!%SCH!s+$x!x/,8RQ20f3Q22f2!%Nt$;JO!'oW,2O2Q;J!$`J0!%SM-!$\x,!zO&Z!#Io$Z!#L>%ZQ:lO2f=fsO5!{mr!}gl_Q8bQ!#R0rQ!%U51I!}9pQ1!$^N~!$^N9!%K5$7t!#bk&8]!$]|R!%>G$f1O2Q!%P02!%xs&EO!%I5y!%@J+K!%8X'K!w^t!%KQ,\fqO!%KQ~O!u=+O!u=uhQ!%Hd&VfoO!%Hdwi2|3FL!%F^$|Q:xQ:{O6!s4%!%Ft&!%H<'!$\P$!$F202L!%I1:!$Wn7e!ss:!%Hl$!sY;!tV%!#i6W66Q:Z!&ae7!$-7'!#[2,!#To1!&ar@Q!sU&!#[2%HQ!&a9A!&`TB!$uj$!s2%!&`T=!$'>'!$\H+!'L:%!#tC$!&`kReQ3PQ9OQ4EO2!%ES$212w!xk,!wC'CQ2M!%C$%D!$\$&;L!sX,!weU;L!%;K/8lQ3}!%Ll7!wq&F!wq/Mp!#YN/!%Ly@Q!sU&!wq&DQ!%L@M1Q!%K[Q!#i>%jQ2MO!%<Z%!%KhW!%KS'!%K=-9gp+!%K=bi2}2Hp!u<$}p!%K:91!ux$!%K:7!sD-2!s/$!s'$O8!+/z?3XQ3Y!#b\$DQ2fQ3aO7e!+?0L!tu%!&PI/O:!sx6i2~2NX!zO$~!t+Q@!+Ui0!+@9AZ!#e>/C!xT%@!#e>2C!+@B/W!']P9z!y<'!'VU%!y<+!#bXAp!xW$!#pD1@!#iP$h!%Q{6!'n&$3`Q33Q3^!sE%f{!tJ%!&U$<!yh%F!yh&E!yh&D!yh-7S;NeQ;Nei302LUpB2130i313LZB!s3$1i324SSP2pB0132i334SSP1!s4$3!%REBi343VAA!sS$4!sSE52BY!sR$5!sRE62ST!sR$6!{^Ci374FRhi!sT$7!sTE82WM!sR$8!sRE92MU!sR$9!sRE:2MI!sR$:!sR=i3;3FI'!w@$;i3<5H!+1/$013<i3=2XP!s2$=i3>2Hc!s2$>i3?2Hw!s2$?i3@3Hfl!s3$@i3A3Hi4!s3$Ai3B3PL!x4%Bi3C3PF!x3%Ci3D3PF!tu$3Di3E4PRNG!s4$Ei3F4HPFX!s4$Fi3G4BLEN!s4$Gi3H4BEND!s4$Hi3I4B!s^'Ii3J4BOD!x;%Ji3K3FOK!s3$Ki3L3FR!w#%Li3M3FPC!s3$Mi3N3A!sM&Ni3O2Hk!s2$Oi3P3A!sL&Pi3Q2HS!s2$Qi3R3PA!tP%Ri3S3DI!tO%Si3T3LOW!s3$Ti3U2F!wA%Ui3V2_H!v~$VpB012!#y[$!vC$25!s+$!#6M$!~k%8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$[!s+$?!s+$@!s+$!{]$2B!s+$!xs%!u9$2!t~$2E!s+$F!s+$!u'$2H!s+$!tv$2J!s+$!v&$2!+'U$!vP$2!wB$2O!s+$!xy$2Q!s+$R!s+$!v5$2!{}$2!zU$2!uZ%!u~$2!x4$2Zi3W2H!t:$3Wi3X4fue!yF%Xg03H!,[n~!,[n~!,[n=OTeo").
Qed.
End PrintfCore.
