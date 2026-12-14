(* reloc-zl14c 6ea5d2257e139e833a65c9edbd4546c4 *)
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
Ltac2 kr_t_F_printf_core_cvu () := KReplay.lz_vm "#$}KI47Corelib4Init9Datatypes3nat00C:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5PlainDF_printf_core_common6S_HEADI45stdpp9bitvector;definitions2bv00K!u1+7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!w:<6option00I!uQ=Z!sD/!sf24list00I9!w{s6C!wb$<P!wu%model4parg!t[?bool!yX~!yX<7ctx_all!th=uni!{B~!{B=4finvC!wdt3Lib4Step8rw_cells!uQ~in4PImg5psegsC56Stdlib6ZArith6BinInt1Z3add!}V>Z03!wD~!wD:8lo!v<&!#3b?7Z_to_bv!u5@1K!}:A2I!xTx5Cells4cell00K!t1~!t1%5K!#8l?2!sEA!vBC1!u7~!u7&1!z_=mul!xP@2!sa<2le!z{~in>!z{+iface7args_okC!t|+5Lists7ListDef5skipn!t|<6to_natI!sd:6Forall!#7n>prod!#6+~!ui5;fpcall_stmtC!#:k~!#:k'8fp_ca!#68~!#4E;3sfx!#8bx2FP4frm!#;/~!#;/93Fok!yg25Logic3and00!ueu4Spec6Prelim7zlength!}w>!yl}5FmtFp7INT_MAX!uz82or!|}4!s@&eq!#FU-!#B/72!sFB!#5I=pow!z#y3Mem7mem_!#@m{5Frame5munch!{5~!{5:1W!uL~e5wmono!#AF~!#AF9hi!#AF%!uS~3stk!z3}8bytes_a!#8t}F_fmt_fp_lib2zb!wm~in9F_pop_arg7va_area!t=~in:F_syscalls7got_ssp!t>~!t>09ssp_guard!#8Zy5Monad5implM!t1~ad5mbind!#@4~!#@4,conv_in!#AK~!#AK,:dec_digits!t?~!t?-;!#4S%loop!#TL~!#TL9POST!#4Zx6MState2MS!#6j~3mkR!#><<b2z!sC=sub!#?>;!#]+&2!xs|8PropExec7seg_rom!xk~!xk:9zb_!#De%!u~<!sF&!#:lxArr;u64s_!t4~!t4$4u64s!u[23Nat3mul!tDy7SysStep=impl_from_evt!#XpyNodes4node!#K-v!t1,7at_nodeI:!t2xITree3Exc3exc!u@|!t4$5epost!{]<3f!sC?s!#;Bv3Lib8StepFast;sf_evt_stepI!#kQ9?!s<2>Riscv!sE+=machine_state!vl~ree4implK!#n|C1!#bc@D!#bc%_obligation_1K!#nG?5Instr5instr07!sRHmsize04K!#oGG4tree02!sSO1!#9JC1C!x@Y<write_to_mem!#6&yMem2wa!#_?<of_nat!u7K6BvBase=!xG$le_bytesK!#U\:!v6[:fetch_word!shZ8is_ecallI!z+M!#WZ=prod!uD=!yK&DecodeC:d!s-$_any!#3Z~ast@sf_inst!#bC$ore!}DA6bv_add!#xWH4sext!svA;bv_unsigne!s{B3Sem2w0K!x:Y>!#5N&result01I!t;D4core00K!sOJ1!wo~FastAsf!wg%8_direct0!t?~Fast=sf_addr_ztobvC!}V78eq_trans!#G6~!#G6$9b_add!yg$!umx4StepD!zI'_!#9k&!{R$!up67f_equal!sC86eq_sym!#6-;9add_assoc!x1~Fast6!x1$!zX~!zX$7sf_refl!w_~>!#}e&_bou!#BFz!#v,$:!t6%size!z$~D!#gJ%!~1%_c!#;J<4Tru!#3d{!tZ$A!v{+!t[%ok!v~~s5c!vy}!t0%7cell!#d8w!t2,6!wx%!{Y~!{Y,writ!vO~ls8!vO$updC4!#4`%9micromega;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq!suF5mkre!#6g88if!#4%%!t7Bmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#9+8iff!#8h64Znat5Nat2Z7inj!v3$!sI'5!sH$8PeanoNa!#WF+!siB!sIA9is_nonneg!#:C;>pow_po!sN'I!#4J<0!sj<:pow!sf+!vS4:ZM!v^,!s_$!{>$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01!t\F5!sJF4K!u$L!tA77EnvRing5PExpr!sI8!st13Op203!spE!sIF!#};=unit!vAH3!wL<8B!sJ&C!yu@CZ!sT$Checker_sound!sXA=!sX0C!z1<4f!xt9!vn65!vKE7!#84x3Tac5dfact!#I<;ind_rK!v1@!}Z02!ujD5Psatz06!sOK2!tLN!yK7!~b,3!sD@!|/F4!zRF6!wqzMem3le8!t+}:!#jt$_!t3}Tac?!#FU%tx_introK!t8|4ib!#6g$!{?63and!#G`z!|b$ib!#GS{3Tac9!vd+!t2y9StoreFastF!$+l&!#EC$_other_n!#@xA;!#D>%_rev!sQB8or!#DA$!#6&H1!ug~!ug$@!#H+'frame_n!x4}B!t92lit!#w{~!#w{8:sink!#`o%!vy~Fast=munch!y_&n!#Df75Fals!#n<|Frame6inside!t1~e;wmono!#N^~!vt,;stk!vr'!#odM!#:Ey!#[B'?!#ge,load!#fl@:bv_extract!$P@=N!#lbL!#ma%@!#m\&_to!#l`?!#hn09bvmap_set!vD~!vD'load!#f9&!t=u!$+m3v_auipc!#qj<shiftl!wvA9bv_!#kb%!v?x4!v?$!#eK6_r!thEconca!vj~!vj+b!vj%!},N2!yg~Fast8sf_congT!tbN8!sRHaluop!#tUB3Sem5alu64!wD~!wD&8alu_addi!t9~!t9&6v!t7z3!$:W+6w0_lit!w~N3!yb~!yb/!#m=~!#m=&btg!#qvz!yB$evt_done!#B?~!#B?8;implM_eq_m!$^8~!$^897pfx_sub!#BL2Peano2le00!$:E6add!#aZ=6inj_le!#bg?!shA7inj_!$n}/!$d`81!vO~!vO:6S_CV_U".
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

  Hypothesis HS_FMTU : S_FMTU.

  (* [comment removed for export] *)
  Lemma L_CV_U : S_CV_U.
  Proof using GLO HA HAP HS_FMTU HVA LO QHI SEP_B SEP_F SFR.
    ltac2:(KReplay.run1z_chk (kr_t_F_printf_core_cvu ()) [] "#+vup%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10g000Op,2Stp,2Fpp,1Bp,2BSp,4SINKp,5TOPOKp,3OUTp,5OUTFPp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3fmtp,2APp,2VAp,5slotsp,3nla!s+$tf0OUg002HS11g002kS12g003IS13Q!s%1g003nS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Ug004SQ!tM$5?S1<!tD$!t<&=O1S1>Q1;O2S1?Q11Q12Q!tC%@O1S1A!sf%5dS1B!sD'6!sa%CO1pB1!x3$D!x-$g006FS1EQ!s%$g006dS1Fg007DS1GO1Q!sA-91S1H!s4$!u#5FQ1CO1S1IQ!s%$g009Q!x_~!x_jOLS1Jg00;KS1Kg00;kS1L!{93!u;+!u1m!u#PfDOJg00=bS1Mg00?FS1NfEg00@nS1Op,1qg00AKS1P!zb2Q1<!xg$S1QO1!s$,S1RO2S1Sg00AiS1T!t@&!{m-:f9f8f7f6g00CdS1UQ1:g00DJS1VO2S1WQ!s9$f;O2f5f4O<O4Q1MQ1NfFQ!t`%Q!t[0<!s21!{,&XO1S1YO1S1Z!tk/[O2S1\g00DhS1]g00EHS1^g00FkS1_g00HNS1`Q!s%gg00HmS1a!tG%bO1S1cO1S1dO1S1e!t_'fO1S1g!v`/!s$5S1hf4O2g00ILS1iQ1^O1O3S1j!v8+G!v88!v/%<Q!~2%kO1S1l!s|/mO2S1nQ1]Q1^Q1_!uZV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,hO1!s$~!s$vS1o!sKE!s$QS1p!sKE!s$~!s$vS1qf4O2Q!#5I,rO4!#D5%fHfGO2!#5V%Ip,2AP!#4x$g00IlS1s!#9=$Q1Op,2VAg00KOS1tg00KlS1u!#:Z%vfFO2!s$$1!t5,O4g00LJS1wQ1VfGO2g00LfS1x!#=S3!#<X'1q!tP$g00NZS1y!#AZ$O8S1zfHO1!#<[&O3fFO9g00OXS1{g00P9S1|Q!s%,EQ1EO2S1}!s-$!s',S1~g00PY!#G<F!#G6$O7S20g00RQS21fbg00T@S22!#>E$fJO2fGO3O3g00V6S23fNO1g00WTS24p,1FfP!ul$YJS25Q!u~%MO2Q1wfMg00YeS26Q1E!st%O2S27O2O2Q!sR+JO2S28g00[KS29fJQ1u!#>}3!s%59!xc$2:O1S2;!x}62<!t4'28Q1wfJg00[gS2=!tK1N!tw%NQ!s?%g00]NS2>Q25g00]hS2?Q1H!sc$^BS2@O3Q2?Q1EfKQ1P!#>~$3!t4&!sO,bS2AO3!t2,K!t2%K!t2&!tf-29!sX$_BS2B!um'!#?z$2C!s6$8O1S2DO2S2EO2O2f@Q!#DD~!#DDYUOJ!vN%__S2FQ1NfV!uX$g00aAS2Gg00bc!u+3!{k$lo!su$O6S2H!tD$fV!vW$g00dWS2IQ1N!s=/!}w&V!#@O@!v_&JO1S2K!x|'LO1S2MO2S2Ng00f9!vU&!vQm!vG&O>S2OO4!u:%h4S2P!u$$!ub$Q1S!s@'iTS2Q!s@&1Ag00k7S2R!|1&1!sL'l`S2S!sc$!w4,!v#0g00nOS2T!#Bu&!#4v%g010?S2U!#4X0S2V!#D2'VQ2U!s[+!u3,!sT0WO4!zm'!s$%g0121S2Xp,2StQ1NQ1Eg013TS2!#3r$!#N]&157S2Z!#4,%3OUTfSfQfPfOfNfM!t0$EO1g016fS2[fMO1O:!s^%8WS2\!s^-!#4N&fnQ!#4<'VO2fSf0O7i204cnt'pB0120O5fVg01:IS2]!#5O>!#On~,1F!|I82APOJS2^g01<@S2_g01=`S2`fk!#9m&SO2S2a!tc,!x5+?@S2bfNO1O2fjfi!sV'u!#L8&<Q15O1S2cO1S2dO1S2eO1O2S2f!sQ1!s%s2J!#6q4!#6y+!#KiB2hO1S2iO2S2jfhfgfffefdfcfbfa!uq,]S2kQ2ifSO2O2!#ON%!vG$l!s3%!xP$O2S2m!#=T,1AfU!sV-PO2f`!s2&QO2S2n!s3&OO2S2of_f^f]f\f[fZOOfY!vS-!#3X'3!ur1!s>$!#3U$pO1S2q!uL,r!u[-2S2sfXg01@:S2tQ1;O1S2ufWg01@\S2vQ1NO1O7O7fAQ!#62$X!#8d%GQ!#5b&Y!~J%!#5],Y!~\/YQ2NQ!#3s%Q!#3n$Y!#3n/Q!#3i$Yp,1AQ!#3d1Q2S!sT$!#3_8YQ2TQ!#35,YQ2UQ!~o5!t~2Z!t~4Z!s{/Z!t~5Z!t~7Z!t~;Z!t~<Z!t~2Z!t~7Q!#4h/Q!#4c/Q!#4^0WfUfTfSfRfQ!#4^&Q2[fQ!#4Y%Q!#4T8r!#4T+ZO2S2wfWf0O7!#4O'ZQ2^Q2_Q2`foQ!~M5Q2bfR!yQ%xfnfmQ2fQ2jflfkfjfi!|6'!sR'!|%$WO2O2S2y!{;&WO2S2zQ!{w3Y!sL%{!sL&TO2S2|fd!s5&UO2S2}Q2l!}6%f`f_f^OOf]Q2sf\Q2uf[Q!zn/0!xa/\!xa4]!w^/]!xa5]!xa7]!xa;]!xa<]!xa2]!xa9!tj0^!sg/^!tj5^!tj7^!tj;^!tj<^!tj2^!tj5!zKN[fYfXfWfVfU!zK/U!zKAv!zK,^O2f[!zH0^!zH,s!zH:VO1O2frfq!zE&pfofnfm!zM'!zE0[O!#6p+[O2S2~!zB4]!sI-XO2fh!s2&YO2Q2z!#8Q-OOfaQ2sf`Q2uf_!z93!x;,`!w8/a!x;5a!x;7a!x;;a!x;<a!x;2a!x;7!sS'b!tV5b!tV7b!tV;b!tV<b!tV2b!tV3!yiN_!#;;&fY!yi/Y!yiAz!yi,bO2f_!yi0b!yi,w!yi:Z!yi$vfu!yi&tfsfrfq!yq'!yi0_!yF-_O2S30!yi4a!sI-\O2f!#>U%f]O2Q2~!#64-OOfeQ2sfdQ2ufc!yi2!vl%d!x#5e!x#7e!x#;e!x#<e!x#2e!x#5!tA'f!tA7f!tA;f!tA<f!tA2f!tA1!y@Nc!#8`&f]!y@/]!y@A~!y@,fO2fc!y@0f!y@,{!y@:^!y@$zfy!y@&xfwfvfu!yH'!y@0c!xu-cO2S31!y@4e!sI-`O2f!t8&faO2Q30!#5/-OOfiQ2sfhQ2ufg!#4'2!wj$h!wj7i!wj;i!wj<i!wj2i!wj3!t&'j!t&;j!t&<j!t&2j!t&/!xlNg!#Hf-!xl,a!xl@p+01C!xo,jO2fg!xo0j!xo+p+01@!xr:b!xr$~f}!xr&|f{fzfy!xz'!xr0g!xO-gO2S32!xr4i!sI-dO2ft!s2&eO2Q31!#48-OOfmQ2sflQ2ufk!xr3!wY$l!wY;m!wY<m!wY2m!wY1!sd$n!sd<n!sd2n!sd,!x=Nk!#Du-!x=,e!x=DG!x=,nO2fk!x=0n!x=0D!x=:fO1O2!y1$p+01B!xC%p+01A!xs$f~f}!xQ'!xI0k!w~-kO2S33!xI4m!sI-hO2fx!s2&iO2Q32!#3A-OOfqQ2sfpQ2ufo!xI3Sfp!wG<q!wG2q!wG/!sK'r!sK2r!sK'!wjNo!#BB-!wj,i!wjDK!wj,rO2fo!wj0r!wj0H!wj:j!wj'Gp+01F!wj,E!xH$!x+,!w~1!wv0o!wS-oO2S34!wv4q!sI-lO2f|!s2&mO2Q33!~E/OOfuQ2sftQ2ufs!#=O7t!w:2u!w:'g01BF!}W'Q2?Q10g01DBS35Q1C!}s/2S36Q35!#hr-37O3S38g01DbS39!y$+!so&!sT$Cg01FHS3:!sD,O2S3;g01GgQ1f!sK$;!sC+2S3<O2S3=O3S3>p,7HS_FMTUp+01Op+01NO2!$0[C!s%1?Q1AQ!$/e%!yc&1EQ1FQ!$/V/Q!$/Q%F!yc%1!$/\4!$/Q%Q1JQ1K!#h0~!#h0ZEOJ!xM&FQ1SQ!$+X69f8f7!zH'6Q1Ef;O2O2f6Q!$+S'<!$+S3GQ1\Q!$%Q,HQ1nQ!#s>-IfHO!#s>&J!#s>,Q!#s92Q1tQ1vfG!#=S$!#s#0!#lu%!sp$!#ruDQ1y!w[$zfI!#rk/GO9Q1{Q1~Q20Q21p+02>!~Q,KO2fHO3O3Q23fOO1Q!#qQ%QO2Q1D!#\Q%0O2S3?!#:b%1fFQ2RfGO1O4!$6H$i212m'pB1121!t9$!#4M$!#o,&!sd$@Q29f0Q1uQ2:O1S3AO2O2i221cpB0122S3BfFO3!sY&FO2!s0$OfG!w[&H!~Z%!#r@F!s%+=O1S3CO1S3DO1S3E!#_V%3F!#_a'3G!#b<,3!w/$w!t?&IO2Q2CO!#rQ,S!sE$fSQ!#t72PO2S3IQ29fPQ!#sE+3IQ1wfPQ!#s@2T!sm%T!s?+>Q2!#re&PQ!#s1,Q!#s18PQ!#s+0!wp$wfQ!#s+1!t_+BQ!#rr%9O1S3JO2S3KO!#CUP!#]m,fP!#]gDp+02MQ!#]]>l!#9?02xfkfj!#9,$Q2n!#?T$!|6'uQ!x2%LO2S3MfffeQ2oQ2yQ!#]H$2{Q2|fdQ!#\y8!sj+!y56!#en'<Q2L!#eY,!s$-S3NO2S3O!#]f5!{a%!s+~!s+H2!}5$33pad!}6$3i244digs!s4$4i254j128!s4$5i263ahi!s3$6i273plp!s3$7i282za!s2$8i293s2!sg%9i2:3pfx!s3$:i2;4PFXA!s4$;i2<6prefi!sD%<i2=1!s1%=i2>2x!t%%>i2?1!s1%?i2@1w!s1$@i2A2fl!s2$Ai2B4ar!u%&B!s+$2i2C1k!s1$Ci2D2i4!s2$Di2E2st!s2$Ei2F1m!s1$Fi2G2fc!s2$Gi2H2F!sI%Hi2I3x31!s3$Ii2J3x30!s3$Ji2K3x29!s3$Ki2L3x!vC&Li2M3x27!s3$Mi2N3x26!s3$Ni2O3x23!s3$Oi2P3x1!s@%Pi2Q3x15!s3$Qi2R3x1!sM%Ri2S3x12!s3$Si2T3x1!t]%Ti2U2x!t5%Ui2V2x!sr%Vi2W2x!sJ%Wg01H>g01IjS3PQ1Ng01KMS3Q!zC$g01M1!$'W$!}:$O2S3RO1S3S!~&@u!#Ky+!#DV-oO1O:S3T!~3?1Q!#9-+xO2fu!~=,S3UfxO6g01NWQ3RQ3RQ!#vN~!#vN[g01P9!vP'f0O3g01PV!s7/OL!uH$?O2S3V!#Fy+N!#Fy9p!#CC$Wp+01Mp+01L!#F|+Kp+01Jp+01Ip+01Hp!#GH'p!#GB'!#G&/uO2O2S3X!#?^%uO2S3Y!#G,3w!sL%Z!sL&rO2S3[p+01C!s8&sO2S3\!s3&qO2S3]p!#HL4f|OOS3^f{Q2sfzQ2ufy!#56+S3_g01Q3S3`!z6%R^S3ag01SeS3bQ!zL$Q!zG&Q!z0Bv!#`?+!z0/p!#K`CR!z,,yO2fv!z,,fyO6Q3V!#}e$X3ms!#}d$XQ!uF9g01UFS3cQ1@!#zw,!#8W-!#8f4<Q2cO1S3d!#8h8!#8l$eg01UiS3fQ1@Q3eO2O3S3gg01V\g01WHS3hQ3cQ1>Q2CQ3f!s/%O2O3!s<&1V!s<&1V!s<+2Q1YO1S3i!ty$ZO1S3jQ3fQ3iQ3j!t0%kO4S3l!sF$5O1S3mQ2_g01X4S3nQ1;Q!s+@g01Xa!#yO$3og01YNS3pQ1;f|O2Q3oO4Q!s5$!zf$O2S3q!s;2LO2S3r!sx'o!s?,C!sf&S3s!sV+,2gpO2S3t!tV1!s\&Q3Y!tB4JO2S3u!t,6A!t,+vO4!sX/NO2S3w!ue7!sd-D!sd+x!tJ&2jO2S3y!ta4]!sP&!t1'Q3WO2!u5:Z!u54HO2S3z!sO2f~!tL+{O4!t%$2u!wl=!u,-E!s_+|!u,'fO2S3}!tY4\!sP+~!wD-tpO2S40!u592m!sZ'41!tA,IO2S42!tZ6@!sT+3!v<-2aO2S44!u>>Q3X!vE4KO2S45!t36B!t3+6!sV/MO2S47!t,:[!sZ+8!sX,GO2S49!wO3}!sQ+:!wO%O4f{!#DT6<Q2rO1S4!$=y+2S4<fzQ2ug01Z0S4=fyg01[4Q1OQ1Sg01\QS4>Q1hO1S4?O2S4@O1S4Ag01]1S4BQ1f!~E&S4C!#6h,4Dg01]nS4EQ1BQ1AO1S4F!t}$AQ3gO2S4GO2Q2?Q4Fg01^HS4HQ1NQ2sO2Q4GO3dQ4EQ1HQ2@O2S4I!#JD$g01_JS4JQ3gO1Q2@!sM'BQ1|g01`JS4K!$C;$4LO1S4MQ3pQ4Lg01a6S4NQ!sD$Q3lQ3mO4O2S4O!tR&Mg01aVS4P!t$%4OO3dg01bG!tb$!uK%!v7$d7S4QQ1:Q2ag01d\S4RQ3iQ1:Q3kO3O3S4SQ1fQ!v6$g01eGS4T!$17$f1S4!$0Z$4CQ1Dg01fVS4V!u0%g^S4WQ1DO2S4XQ4NQ!s4$g01hGS4Y!|b=!s+$4:Q49!zH%47Q3xO4Q!#4H:!#<'$v!tU$!sW%5Q46!#4#0O!~v3|Q3yQ48!|&+!#>d'qO1!sp%!t9<!#=s&x!#O$%!tB%2Q!|z%!#37D!#7L&}!u?9tO2S4Z!#50+!~q+41Q3uQ!#6Q%!}}A!#@8-v!tu/3rQ!#8A$!#7''~Q3zQ!#5B&O4f|Q!xz&!#XL&3mO2S4[O3f{Q2uO5f0O4O2pB012=Q4VQ3aQ4!xR$\g01i0Q1NfyQ1S!#Y;'fnO1!s3,m!s3/l!s3/k!s3/j!s3-!~R-<!#Ot0!s2t<Q2!$UR%S4]!#?2:!s$J2O1S4^!u<:!s%P3!sPK!u&i_!$C|,3nla!wQ-!$hW%!wb3!$@N$!sc$`!w}=!#CE1!s2-2!$cE&4a!tc;b!s~-WO1S4c!t773!xI:3!s51!s2$2!#D]5S4!s;2S4e!tN%f!t==<!t'6!s2QY!t9%!$AJA!s$4!tg$h!tg,34!|Q/i!s3,_Q1hfhO!$XH,!s$CS4iQ1h!}M'4Sfc!#:2&^O!#?g$!}j'!#8L$EQ10Q1fO2g01jaS4jQ4S!$j|:8!u9,S4kO2S4lQ4@g01lNS4mQ1;!sb$!#6h%Q1SQ3jO2S4nO2S4o!s?&4lO2Q!sS54T!#:e$O2S4p!#HR$2Q4og01llS4qQ2aQ3iQ3kO3g01nXS4r!t-'O6g020HS4s!#j\&UQ1:O1S4tQ4n!uA+OQ1R!s~&S4ug020eS4vQ1EQ4uQ4ng021AS4w!sS%!sP$3O4O6!t+$1dS4x!s@$4kQ1RQ1h!vV$EQ4kO2O5O5O;g023JS4yQ4\O1!s5$51!#6O'4ifcO5!#b+'!$J1$4z!#eT$!sG$>g026[Q4i!y5%Q!#at$g028BQ1NfzQ4AQ4cfQg02:2S4{g02:N!s@%!#7W-o!y]/!#7dS!#5J'!#3OM!#3='!~F+!~>+!}0+!{P/!#;p$pO2S4|!#9,9!{Z$i!{ZQ}!{Z&lO1g02<;S4~Q4cO1fd!{d8lO1O2S50!#BN$!sE&g02=]S51Q!st$O2Q50O3e!|0&4~!s^'1O2O:O7!#k|$Q4=!wc$g02?A!t@$S52O3!x%$@dQ1Nf{!wg0p!uj/!wtT!wg~!wg+3]!y39!w]%j!w]P53!w]&mO1Q4cfe!wS8m!wS%4!wS0Q51Q!se$O2Q54!wN3m!|5&4{O;!#r_$Q4=f{Q4AQ52O3Q1Sg02BN!sh%Q4cO3O4!}i'>!#xn$Q52O2S55O1S56!tI&EQ56Q1vO3g02D3S57Q25Q!}^1Q1pO1S58O2S59!}]$S5:O2S5;!sR3!#:t-!#X/+S5<!~=&S5=O2S5>g02DZQ4zQ5:!sf1Ef0!#C2%5<O1S5?O2S5@!sb$g02ECQ4z!s%$Ep-0Q4z!u:$!s1%Q4zO3e!u=$EiS5A!#[x%1w!s{/!s4$Q1Eg02FNS5BQ1wf1f0O2S5CO1i2Y1y!sP$Y!sV%S5DQ59Q5@g02FlS5!#z^'!s%/O!t/0!s19O!sS&4!tK&GR!tV+H5Q1O!tS%!#F$'Fi2Z1n!s1$ZS5!#yX$S!x:&1SO2S5GQ58Q5?g02HYS5HQ10!t`,4>!wz$!tX90!y%+f0O1!#G@&S5IQ1pQ5<!sD&5<O2O<OBQ3KQ3K!s;&3K!yI+!s=$O3eS5JO<O6S5Kf3O4Q5>Q57Q3>!sL&4>Q3;O1S5L!#z'$!s7$!xE$MO2S5NO3S5OQ5A!u4&2?Q10O1Q4!sf&O1!s?$0g02I!sy,f1!sI$!u4$!#u#$0!v\$3g02I[!vg&3!x41PQ3;Q5L!uS'LO2Q3=Q5NQ5!#>H$0!v^/g02J>!vc&4>Q1tg02J^Q1f!u8$!sK%vO2S5QQ3<Q5M!s|'MO2OBS5RO<S5Sf6O4Q5O!v,$8!v,-6O1S5T!s1$7O1S5UO3S5V!uz@5PQ36Q5T!t6'TO2Q37Q5U!s7'UO2O<S5Wf8O4Q5Vg02KAS5X!t;&Y!#<n%5TO2S5ZQ5X!w[&[!s?'LO2S5\!s?$!tb$]!s?'UO2S5^!s?$!w|$_!s?'!x,$`Q5XQ!#3R$a!s?'6O2S5bg02KfS5cQ2CQ2DO2S5dQ29Q1VQ2CO2S5e!sU&2DO2!s?'EO2!#t/-S5f!sK'!sY$gg02LNS5hg02LjS5i!t&%f1!xY$000i2[2Ha!x_$[S5jQ5gQ5h!si'!t'/!sF$kQ!tl%!#Ie%lO1S5!s'$mO2S5nQ!tq+5m!tq,BQ2C!s7$S5o!t|3p!t?&!tg%5m!tg,!ta'q!ta0!sh0!sF$r!ta&3JO2S5s!tQ,3J!tQ+3K!tF3t!tF03J!tF5u!tF0!sh0!sF$vp-!{b%ig02MNS5wO1Q1FQ5wO1g02N:S5xQ1Ef1O2S5yg02NXS5z!$ih%2O6S5{g02OZS5|!s;'PES5}Q1KQ1Kg02PdS5~g02QDS60Q!sL&Q!sG'Q!sB%hS61!sB:RLS62!}N%S7S63!t{$VO2S64g02SZS65g02TAS66!sL%TdS67!sL$4O2S68Q!sZ&RO2S69O3S6:O4g02UGS6;O7g02UgS6<!tM7f3O6O7Q2tQ1KO1Q!tr9Q!tm$Q64Q65Q!tS$Q6:!tC&3jO2S6=O3S6>O4Q6;O7O8g02VK!sp,~O2S6?g02Vmf0f!#Ke$HQ2AO2S6@!#_\&2W_f0f2O2Q2AO3dg02XK!v$%f1O3O4S6Ai2\4__ffpB212\i2]8__varmap!s8$]i2^5__wit!s5$^i2_4__x1!y?$_i2`4__p!s4%`!y&&!#I3+Of0!v_&BO2f1!$/l%VQ1OQ1Of1!sB$!uc&C!yx0_!s+$`f0Q5=p,1qf>O3i2a7__arith!tY$ai2b8__sat129!s8$bi2c!s8&30!s8$ci2d!s8'1!s8$di2e!s8'2!s8$ei2f!s8'3!s8$fi2g!s8'4!s8$gi2h5cstr!sG%hi2i!s5$!sh%ii2j!s5$!t1%ji2k!s5$!tR%ki2l4cstr!s4$li2m4LZB!sB%mi2n3LU!s3%ni2o3H!s@&o!vI&4@O2S6DQ57Q6D!s:'nO2S6EQ!#@=<5D!w,$V!#9p&!{_$FQ4@!#Ah43jO1S6GO2S6HQ!#@:^!#?X'5GQ4?Q6GQ!#?HM5IQ1hQ3j!#>s&j!#?0$S6IO<S6Jf0O4Q6EQ57Q5;Q5>Q5Kf5!#>y-5OQ5S!#:i$!#<,&5VQ5Wf:O4!s0$YQ5ZQ5[Q5\Q5]Q5^Q5_Q5`Q5aQ5bQ5dQ5fQ5jQ5kQ5nQ5pQ5qQ5rQ5sQ5tQ5uQ5v!u:$iQ!#5>-Q5yQ!#5&%Q5{!~B9!~Y@8g02XjS6Kg02YQS6L!s<$!~`$2CO2S6MQ12Q5l!$<,%6;!#3[K!#3U$>!#4r&vO2S6NO3S6OQ65Q!t7&MQ1:O3S6P!#3i'Q6?Q6A!z>$\!s+$]!s+$^!~K%!tf$9f0Q5o!$:n&Q6C!t+$!#8p2_f0!$A`%QHIO!|4%a!s+$b!s+$c!s+$d!s+$e!s+$!#4-$g!s+$!~>%i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$oi2p6Ha_st!|D%p!te&4@!uk&Q!#J_$6RQ!#Wh$!#X2/4?!#Y2$@Q!#Wt+4?!#5n$Sg02Z4S6T!#Be&@Q4lO3S6UO1S6VQ3pQ1}Q4N!{E'!$791!#^>'!#eS317O!#]|3S6W!s3/X!$806<Q!#`F36YO4O2S6ZQ1BQ1}O1g02[TS6[!#]?$Q10Q2>!v0,!#I3&Q6X!x-%6Y!#3e%\!#IH%ZQ57Q6R!sY'n!vc&]!vc&^!#3x@6Q!y$$H!y$%!#3Qa4@Q6HQ6IQ1vQ1vQ5Q!#Ju'5JO<S6_f2O4Q6^!#5o%6EQ6Jf4!#3+49!#3+4<!#3+4>!#3+i!#AL&EQ1]Q5wg02\2S6`g02\^S6a!#?P$]GS6b!sJ$bO2S6cQ!s?$Q!s:&`Q1aO1O2S6d!s9'aO2S6eO3O3S6fg02^0S6g!#V]$5wO1O3S6h!#B[,^\S6iQ1EQ!#Ba$2O2f1g02_:S6jQ1EO1O4S6k!#4i`!#3^$!$F=E!#id7!z}&lO2S6mQ65Q!#BX%!%7]%2S6n!#5F2!ttXnQ65g02_XS6o!s7$8!u0@<Q!$G{&!tt/pO2S6qO3S6r!tc2g02`;S6s!tQ9!#DI84O6S6t!v|G6YO2!v:$!#D1'7O8!#7JBi2q4__x!~,%q!#Bu/!}l%6l!#Bf%f2Q2kf1Q!uV%uO2Q2>f4!~u&!#C#$2!#C#-vO2!#Je0!#C/,q!#C5'1wQ6]Q6XO2!$O4,3GLOp,2LOO5!tz$!#8Xw!s+$pi2r6Hl!#8^'r!$WH&2`_Q1WO1O2g02b=!s2%6!#5u/56O2S6w!#5t$6\O2S6xeQ6TQ6xO1S6yeQ6yg02cbS6z!sV%p,1qg02eLS6{Q3pQ!#i]%S6!$/C$EQ1PQ2;O1S6}O2S6~!yN$EO1!s-+6ZO5S70f4f3g02fmS71Q6U!$M2&EQ6w!#:O&6}O2O3S72Q25Q5h!s+&6xO2S73O2S74O2f2Q71Q72Q74Q4m!sf$Q!uR$l!#7n$75!#;E,4k!s;$O2S76Q!#m#%!#7I%f0!sA$i2s1t!yX$sS77!#;G$f2O6!#<8%76Q75!#<#&!st%3O4S78O6Q71Q5hQ73Q4{!s2&6xQ4{f0!#|p&g02gHS79!sc%@Q6wQ70O4eO7g02hhS7:!w$,!s@$g02jLS7;Q1Np+01D!sE$2!$Vq$!$\h-Q1vf6f5f4fBQ!#;N$3=!#;N-!sX%!#;P'4@!#;P%Q!s?$O2S7<!#;R&g02lCS7=!sb4Q3=O1S7>O2S7?!#H[$7@!{`%!sl+A!$Rh$!s^-5NO2S7B!sV&CQ7A!zJ$lnQ7@Q7AQ!s9$!#<O@7?Q7B!#<Ga!$\?%!u@$E!$DW$VAO2Q7>Q5N!#I$Q!#^L%RO<OBQ4n!s%$!s^%nO2O<Q5BQ7A!|v$!#?=$6^Q6_!#=;$!#=N06!#=N4;!#=N4>!#=N4@!#=NtEQ!#<;+Q!#<6$!#;}%f!s632!#<P%!}7$DO4O4!#<C`!#I+$7Q1EQ2JO2S7EQ6NO3Q65Q68!#;Wg!#<U$!%IS%2S7FQ65Q7E!#J{3!#:qO5O6!uOH!s+-7FQ69O3Q6=O3S7G!u]5!#;2F!#;&$i2t4__x!#f:$t!#;83!|X%Of2Q1vO2f0!#;B%f3!#;7$!#WQ$O!#;7%3!#;7,7!#FF$S7If2!#;ACt!#;G'7C!$ej%1q!|y&3H!s+%APO6!u5$!#;E}!s+$rO4Q3;Q!$ku-!#;1,!#4<%L!#5T&7<O2eO<!$d<$Q4=!#6]%!#r}$!#6_4O4Q!#7+'E!#7+&!$xS/Q1vf7f6f5fG!~V05!~V57!~V5<!~V5?!~V5A!~Vw!s%&]Q5wQ6`!#Hd0dO2S7J!s:1cO2S7KQ6fO3O3Q!#H`0!#3H2!#H^,4O2S7Lf2!#3M&O4!#3_'!sG%5O2S7Mf3!sG,!#3_bng02mV!~]'=O2S7N!#3Vg!~1%8Q7!}v'!#cE$HO2S7O!t0h!#J=-!v7$P!s}g7P!s}$oQ!#4:%q!#YW5s!v-^6n!v-%7G!s}'!#6:97O6S7Q!#5D$!#5HJ!#5@$i2u4__x4!s4$ui2v4__x5!s4$v!#5\6!s%$2?Q1Ef1f4!$nY%Of1f5O2Q!$mB&6l!s5$1wf6Q2kf5Q6pO2!#@Y,f4!z\%R!#6/%6!#6/+O2f9!#5|3!#60Bu!s+$v!#J]0p,1AO2Q5U!#Ja'Q5Tp,1Af<p,2HA!#Jo-:!v=$!#6P~B212r!#6<,1A!#vK$!#Di-1AO2!#6D4E!#6D+!%/L1g02n=S7S!#6F%F!$vPDp!$W7$O!$vS1S7T!#7&$Q1v!%}w$fk!#6s/6!#6s48!#6s4=!#6s4@!#6s4B!#6st!#e#1!#W<bn!#Aa8!~%;t!#@ER6n!#@E-UQ6NO3S7V!#@H3!}|L!}Z-5CQ2>f!}M&Q6v!#?d%Wf1!#?d/!#Sy7!yA$AP!sY&XQ4nO2!#?h%AP!#?b%!#o/$!|8~!|842APQ4>Q1f!#N%4AP!|?'!$3Y&!{n$!#?],APQ7TO4Q!|3+GQ!&%m/qfs!$5w-S7Y!{o,!&-j$n!{o07!{o59!{o5>!{o5A!{o5CO!#mj~!#mj'!#9x]!#9~'!#^+$m!#V;$Z!#=6&AO2!#=F%!#\J&!s|BOQ65Q7Z!{I+!#m?E!#YP&!#VN$mO2S7[!tH$!{E$B!#H3%\!#m`'7\!z}&]Q7[!{Y&!#m_'O!#vX$!z|~!z|2Q1n!zz$q!zz2Q1n!zx7G!$;V+nQ7Y!zv/HQ1\!$=o/u!zv1^!zv,!&6d$p!zv08!zv5:!zv5?!zv5B!zv5D!zv~!zvx[!zv%_Q6=!znW_!zn][O2S7`!zc$Q!zc'7]Q7`!zX~!zXK\Q4?!zS2\!zS7H!zS,\Q7^O4g02onS7a!zX&I!#N}'qQ70Q4eQ2Wf5fBQ6@!$Cr,!sP&!sp&!sK$O4Q!sk+J!sk16X!$Fp,!{K,bf6fD!s~5J!s~+6XQ7b!|E/KQ2N!$H7,!%vX,!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!$IhFS7c!#39+=f<f;fU!#39/;!#394=!#394B!#394E!#394G!#39~!#39u2M!#39$d!#rG+2LO1S7e!#;9Xd!#3I[2MO2S7fQ7e!#3I1f!#3I~!#3IH2NQ4>Q1oO1S7g!#3Q02N!#3Q6K!}_+2NQ7cO4g031[!%/7>3SFRp+01L!se&@Q52frf=Q6[!w^$!y$%!t\$4@f0O2S7hQ3KO2i2w1z!vs$wf<Q56f>O6!s[0!u<%7h!%zV%!#ED'Fp!$uI3K!#wn,7iO2S7j!ub$!#lQ%w!|E0<O4S7k!|H3>O4S7l!|K3CO4S7m!|N3FO4S7n!|Q3HO4S7o!#MPj!#U'3!#]E0!#]:'7K!#]C&cQ!#~z%7p!#]='!#]z7eO2!sl-d!#]l5!#]n9!#j-+7LO4f1Q7D!#]Hb8!#[=,XO2S7qO!#[=I!#3P9!$D27!#Z4:6!#iHIn!#3l%7i!#3|$r!#^B+4eO2!#3B,0!#56Z7q!#j;+!$%K'7Q!s|$!#_?d7FO!#_4fF!tm$!$%U2!#7|XO!ua0S7s!tJBrQ!$%Z4!#_0P!#_$$!#T>$i2x4__p!~~%x!|~7wf0!#mS%Q25!#mV&f2!xr$!xd%!%LK'Of4!#n4$2O2f6!s@$!#_J$4!#_J$5Q2kf3!#_J2!#98%4!#nJ-t!sn%5!#5E&f5!t>%7tO2!#_[Y`!s+$x!#V?$7j!#xV&1w!#6D2!$9R-!#6r%!%VY&lo!#8L&q!#Vd$p,5SEP_F!#`1~!#`1:!#8y?1B!#8x+!#:I%O2S7u!#8]0!#8M$!#8=$!#8,$!#7u$!#7e}!#7h,7p!#7D7!#7y/!#7<N!s+$7Mf4!#n$,!#n40!#7Np6O2S7v!#7Nw7Q!#76I7FO3S7wQ65Q!#m@'!#6~`v!#6~5!#9,98O6!#7>c!#nX%!#6JJ!#5uCw!#5u7!#5sW!#mm&!#5q;!#5t%4!#5t'6!#5t&f3O2f4!#5r05!#5r+!%\/$!#5h&2!#5h07I!#6-%Q7RQ7H!#5G;!#mvC!#5G/u!#5G,6Y!#3#$!#5,/BS!#30$!#511B!#5'~!#5':O?!#G~%!#H]%L!#dW'!%>z$Q6SQ6VQ!$9N-Q6{Q6|Q!$9'52tQ1}O1O5S7xf?f>Q!$9''!$8l15hO2S7yO2S7zO2f0!$8l&z!$8l+75Q!$8M-!$85'0O6Q!$7p-y!$7p+5hQ4{Q4!%5c'Q!$7l0xO4eO7Q!$7g0xO4g033!#VZ$!$ML+!#r~'O4!s@5APQ7X!s?7FpQ7j!s?61BQ7uO4Q1i!v>%!#Su'{!%SD$+0!$=~%2Q1vfAf@f?fa!#J`/?!#T#4A!#T#4F!#T#4I!#T#4K!#p{~!#p{g!#8I$!$G>$n!#|1O0!t<[7UO!#TjF!#qH%n!#8N,t!#qMZ1wf0Q!$F]%!#4j$f1Q6v!#4?%W!$2:$f3!#qX?!s`'!#oy%n!#3|%]Q7X!#5>&!sF'Fp!sF0j!sF21B!sE0uO2O2g035!&d?%p!&Zm,LO!#rQ~!#rQ-g035cQ7{Q!$Y+$3eO;Q2GQ!|F&!#4a%O!#4a&O3g037F!&>~&p+01P!sB%f^O6!&?@,!s_&P!s_08n!#aV%Q!&2]&!}I,CfBfAfWO;!&3$$!sf&Q!#s[,!&36&!s@%R!#dN+DQ4EQ1Df!%,}&Df!tM'S!tM,Q3`Q1NQ3aQ!%[9Q!t~%!%z>'p!%^Z'!#Xj$!%[K+!#7u$!%[NBl!%[N'p+01T!&#Q$Q!%[T+!s<%!%[W&!s:$X!%GS<!%FY5p+01WO!%QZ2`O2S7|!s;2fO2S7}!sf6!%V5&S7~!%JuBp+01PO2S80!sZ'8!%T-,dO2S8!%T-6!%RE'83!%KN0hO2S84!uVB^!sd+5Q!%XD4!tf+LO2S86O2S87!%JJ&3!%L:/!wy'!%L=Gp+01RO!%JI-!t]'bO2S88!tv6!%[X&S89!#;v$S8:!%X|J_!sb+;!%Lx:p!%[w%8<!sR+=!%L~2!su'cO2S8>!t66!%M_&S8?!tp%@!%MQL!xk&!v1+S8A!t#,eO2S8B!t@6!%Z|'8C!vd/gO2S8D!tB>p!%Y2$O2S8E!sg&F!se,aO2S8G!t=6!%ZO&S8HO4S8I!wP%p+01VQ4<p+01UQ2uf1!%UH&Q!%e2;!#S^,!s+0!%Go0!&]d&S8!&`n3S8K!s95LQ!%eI$8LO2O3S8Mg03:ZQ3hQ2A!%e1%3L!%e1&uQ!si$!sO$N!%ee21uQ!tB$!%eT%3iQ7e!%eD%!#ja$S8OO5S8PQ3mQ2_!vJ&!zQ/!xk5!x@'!wI,JO2S8QO2Q!x,$8DQ!vq1!%Is4!%\f+S8RO2S8S!w;5O7S8TQ4EQ!%[u'8MO2S8U!#7z$4FQ!%[p$4<O2Q8UO3dQ!%[e&Q4JQ8M!%[`-!%[H&Q!%[C'!ui$O4O2S8V!sx&MQ4P!s^%8VO3dg03;F!%[>-1!%U=&aQ!%[4'8OO3O3S8WQ1fQ1Ig03=5Q1:g03=^!s-%><f0O1O4i2y2bspB012yQ8Q!}D$VQ!%[+,Q4Yg03?<!w~$;Q8Nf0!}'7!wP/HQ8G!#4$$8DQ85O4S8X!#7CDQ!}T-YQ8B!w}$!}-/iO2S8Z!t91;Q3yQ8F!#6/7L!#6/$S8[!tH>!#62,S!#62-8>Q8?O4S8\O4S8]O4S8^!#5hA!#:U%S8_!#5^>OO2S8`!u`+a!#5^182Q!#9`$S8b!#56PQ!#56/cQ7}Q7~O4Q!#:C'8=Q88Q89O4S8d!#M/%5p+01W!yX&4<Q4[!#OU$V!%[g$2!%[g38TO2S8eg03?lQ1Nf1!%FM-p+01I!#yf-+01H!s62G!s6+!%UO,p+01E!s?,!%FU~!%FU%8QO1S8f!tP0D!t,,_Q1hp!%pm%!%F^KQ1oQ8QQ8WfGQ4!%FW28f!wd$4jQ8W!$ch'!&zq7X!#40$!%VB,S8hO2S8iQ!%%N$!#vL$m!xB$W!{,+!s@$eO2S8jO2S8!&su&8i!sS84p!#6i$2Q8kQ!%SV'8OO3Q!%SQ$!sD$!#S|';Q4tQ8j!$z80!sg%S8l!$eC%8lQ8j!$zD,7e!%S:&Q!%S5%8hQ1RQ1o!$_h%8h!%S5%:Q4yQ8eO1O;Q6[Q1;g03A[Q8Sg03CEg03CeS8mQ12Q3DO1S8nQ3cQ8n!%ZY03Q!&t:+S8oO1S8pQ3fQ8nQ8p!#9L$qO!&:,$YO1O2S8rO2S8sQ1;Q2?Q1;f0!#8c5!s%22:O!#;_1O1S8tO2S8uO3i2z1b!|>$zS8v!uA%!w:,8rQ8R!w:%!%Ad$;Q8uO2!sG0!%XF$8!#4:%S8wg03DMQ8RQ8r!wW$!tx$Q8wQ8uO3e!s5's!s5&!~#%8SQ4RQ1@!#89$F?Q1@Q8n!xO$qQ1UQ3i!%o{$5O3O3S8xg03FgQ8SQ8q!t2/xQ8uQ1;e!#K[aRp+01Pp!#K`5!#K[1LO1O:S8y!#K^?m!#K^/U!#K^$R!&/;,8z!s?%!#Ka0S8{!#5]&!#7n,!#6b48c!#7W2!&<f$!#6I&!#68$S8|!#?,$WQ!#>c$VQ2uf2!#Bx;!%c?9!s+%8!'=H,S8}!yt5~!#BW&~!{+$90g03HQ!&$\&uQ1kO1S91!#B;,}!#B;%8qO2S92!#A}/!ud0!#=-,8Y!up&8uO2S93!#<n%S94Q8ZQ8]!%ou$8|O4S9!#9,%!|<3!#EW62!'>{,S96O1S9!%,2+2S98!v]5O7!#B?/90O2S99!#B?18SO2Q99!#B?290!#B?@!v'$O4O2S9:!#B?-!s^$9:!#B?$I=S9!&MF&!#;=$!v\8!vh09Q88!#>y%4Q8;O4S9<!#A'DRO2S9=!#=L&9>!sF%f!uh$?!z3$!#A8-jO2S9@!tF1_Q3yQ8=!#A87M!w%%AO2S9B!tX>!#A;,TO2O2S9!&,,&!#?v&S9!$mP$!#A8@!#C}&3}Q81!#@g2!#CW&S9E!#@gPR!ta%F!ta+7!#E'$9GQ!#D='8a!#C8&!t1%H!}U%XQ!yv%WQ2uf3!&D8,!#@c$s!#5:$f0O5!#58%8{Q!{C'!zX7!#N19!s/5!s25<!s;6!%m>&S9I!|3/!#NM49!#NM49!#NM&9!#NM$9Mg03JeS9Ng03KQS9O!#3#,QO!~|-9K!#N9+1>Q!#3?-9!#NT01uQ9IO1S9P!#N\%9P!t:%QO4S9R!#3]5!#33$!xJD1!%r@C9!ug3!um'SO2S9T!|@+U!#Iw'8[Q8\!zc'!#7F+!#=h4!#4-0V!#4-DMO2S9W!#4-198O2Q9W!#4-3!#OGA!vT$!#4-$X!#4-/MO1Q9XO3dQ!#4%F!#3b-9>Q93!#32%S9YQ!#3$1!wG+9?!}T&!#36%9BQ!~4,!|@-V!|@?g03L=S9ZQ9OQ8u!#Q$+9QO3O3S9[Q9T!#EE%9[!#EE,!#@e$uO2!yZ%!#A'-t!s9&g03LeS9\Q8u!z&$Q!#Eb$!sF'6O5!#DJ'NPS9]Q4UQ8mQ3i!zl&!#V{$!s/$!zd%^O2S9_O2Q!#Cg,3M!%^?%zS9`!#C#&W!sH+Q9]f0Q!s[$!sP,!#CN21V!sH$O2Q9`!#CN%3M!uI/!ud%1WO2!sO&S9aQ4r!s_+!#B@&9a!t4$!#CL&9]Q1W!tK,eQ4Ug03P9O6Q!w7%4U!w7-^!w7%bQ9\Q4U!vP$^O3!t&,bQ3M!#CDeSp!#g~&!#CI2!#CD1M!#gyCn!#CA/V!#CA$S!#gy0V!#C>29c!{_1!{F4!~a&!{80S9d!{;E!#7sB!#Iu,!&\a+S9e!#4B4f!#71&f!z7%gQ9NQ!#7#-2K!#7#/e!#7#/!&D~+uQ3F!sA&9^O4S9h!#6a/!uK%!s2&!#<3,!#;O1!#6g$3MO2S9i!#;Z'O4S9j!v'%!#7&796!uH/kO2S9l!~g7!#5q0gO2S9m!#5q2VO2Q9m!#5q3g!#5qAh!#5q'n!#5q/gO1Q9n!#5qJ!s+/8?Q8>!#>t%ZQ8_!#m;FS!#[K+93Q85!#Ba0kO2!z<7a!#B^7N!#kyNUO!#\m-!#Ad&O4S9o!#BUB8!#BU+Y!#BU1!#[L%O4S9p!#BUP!#^M0E!#FR%q!}5,81Q9?!#]D%O!#e,%YQ!yL%XQ2uf4!#BO59bQ3M!#BO,9cQ!zU'!z-7!#M`6<!#>t3!s%M<Q!#YN+S9r!~%3!{i/s!s95t!~F't!~F%ug03Q]!}}6!sc$!&P&,<Q3C!si%v!sE$rO1S9wQ3fQ9vQ9w!st%xO2S9y!~P&!v3'3O!};7S9z!}>1uO2S9{!}>3lO2Q9{!}>4u!}>By!}>+|!}>0uO1Q9|!#M9$RIQ!}=5!zh/!z,/!yL3i!yL3f0!yK>Y!#W|%9lQ4RQ9v!s2$xO3O3Q3Og03T1Q9kQ3N!vj$x!#\I%3NO2O5O4g03UX!z#'zg03W<!#;5'!#;@08yQ8z!#d?$UQ2^Q9z!&\7+j!&\709!}g$!|4$h!&iw%86Q8up+01ep+01dQ3Mp+01!~d$aQ9TQ9FQ9=Q2mQ9CQ8!sz$_Q80Q8<p+01^p+01]p+01\p+01[p+01Z!v7$O!xm$!xu=}Q4EQ3aQ9!%~,$!s1%Q9}O3efL!u0$!tx-!to/!tl,!tZ$!tTA!tR$!tO$f3p+01Up+01!#>\+Rp!#>a:p!#[+/9!sT$!&_G1!&_B2p+01CQ71!&tt%!&pT&!$'p'f3O3S9~!s;$!'Cf+3O3S:0Q!'&{'!$[I'S:1Q!';x'!$&|,S:!'63,!%%24S:3!sE0!%8o4S:4!t=/!$gA%S:!s9,!$hT%S:6O2S:7O2S:8O2S:9O2S::O2S:;O2S:<O2fJQ71Q9~Q:<f6Q71Q:0Q:;f5!s1$1Q::f:!s1$2Q:9f4!s1$3Q:8f@!s1$4Q:7fA!s1$5Q:6f;f<!|k'!s$'!&}}~!&}}Z3OJefIf=f>f9f?!$9`/MO4S:=!$9c2OO4S:>!$9f?!%iX~!%iX<!%u3$!%&9&S:?!$9R':?!%h=F3@Q1w!%t\$2S:@!$7J-!#5o$!'1>$O!%h0R!$5zA!'0F&Q1DQ3?g03Y:f1Q1aQ1af0Q7=g03[4S:Ag03[N!s>%O2S:BQ1g!$Q]&!%q6$O2S:CQ1u!&eS$:DO2S:E!&'>+:AQ4>Q1wg03[eQ:BQ:C!&,393\G!&,3,Og03\g!tG$VQ6F!s/+OBQ1gQ:!$5d$EQ:D!%NE$!yV-O!$@84Q!$@8A!yPG!$@%2!$QZ$!$m5+!$ObE4Q64!%?'-!u3$!$>l&!y>9Q:Ef0!xhqO4O5i2{3MI!&kI${!s+$1g03]J!zO$BO2Q!}7%!}#f!vU`4!vJ,9SO2S:F!vMC!|Y$!sS$!vUs!v1~!v1O!y`$:F!y`+!%EZ+!v1?OQ9S!}b$Q3H!v9v!t1+!&AF%E!#>4&O2O1S:G!tF&e!sO,26!sL0S:H!sJ+!z9~!z9TM!v{C5g!vkw:GQ2C!vN&:H!s2&!v6l!$N%Z!$M&8:?!$NCG!$LX+S:I!#;i+I!$LaH!u'&25!#;u$f0!%>q$Q25Q:!s7$1!%Wh1!$LP'f0Q5Up!#Fi&CO3!wtr!&2$&p!#pM$S:JQ1w!s3$!&>~$2e!ts$!s<,!'9A$!x=q!#@aT!x:]K!%$U&<!$sD,S:K!xB,K!&&DG!x9$29f0!'</,:!s8$1!s8&!#AA4!'%K$!#AAr!wQ~!wQ~8!#;b+2i!wQ0L!wQ,L!wQCS:M!|g1!ss%!|h/!s8&!wT/S:N!wW%\p!&}}$!wWr!|c/OO2!|J&O!'@~%!|Jm:MQ!u@'_p!&{v$!u@~R!u@+R!u@'fq!~f~!~f~!~f%!&5z'@!$_?'!$_A-!t&`!$p$+!#3TRE!#3T2!&d,$!#3T4Yf}!x^sOlO9O4OBOBi2|3sfE!s=$|OBOB!s0'i2}4Heq!sW%}i2~2m!%5s$~i302STpB2130i312WM!s2$1i322MU!s2$2i333dSC!s3$3i343dH!ty$34i352HS!s2$5i364FRh!t{$36i374SSP!t4$37i384SSP!uo$38i393DIG!s3$9i3:3PAD!s3$:i3;3AP!t8%;i3<2BY!s2$<i3=3VA!wU$3=!tW'>4dHPQ!s4$>i3?9diet_hul!v<$3?!tq'@5Hl_st!s5$@i3A5Ha!s5'Ai3B5Hn!s5'Bi3C2CH!s2$Ci3D2MI!s2$Di3E2H!vl$3EOBO8!'LC?3TQ3UO5fxQ2^Q3_O7ei3F2NX!se$F!'L~Mt!'fs+!#uP,fn!#uMCP!':p+wO2ft!'M6/w!'_R/M!'?W9oO!'_R%!$_s%!'?T'!'?OAp!'>_+!&~B%t!|%$4Z!'?G3!'%l%!#<N$Q3[Q4|p!'eG3OOfzQ2sfyQ2ufx!#f$,7S:OeQ:Oei3G2L!zh%Gi3H3LZ!wo%HpB0138!s+$7!&\8$n200100001012!s/$00i3I1!sQ%I!s+$=!sQ=!sL-<!sLH0!sL+1!sL>6!sLH1!sLH2!sLHD!sL=i3J3FI'!v`$Ji3K2Hu!sY$Ki3L2XP!s2$Li3M2Hc!s2$Mi3N2Hw!s2$Ni3O3Hfl!s3$Oi3P3Hi4!s3$Pi3Q3FOK!s3$Qi3R3FRM!s3$Ri3S3FPC!s3$Si3T3A!sM&Ti3U2Hk!s2$U!s+$;!s+$5!s+$:!s+$9i3V3LOW!s3$Vi3W2F!uX%Wi3X2_!~$%XpB012!$&8$!%lE$!%l=$6!s+$7i3Y2p!u&%!&bA$!yI$29!s+$:i3Z1!ux%Z!s7$>!s+$?!s+$@!s+$A!s+$B!s+$!#mU$!uC$2D!s+$E!s+$F!s+$G!s+$!z'$2!tu$2J!s+$!uf$2!'J/$!v4$2N!s+$Oi3[3x1!}q$3[!s9$!wG$2Qi3\3x1!vz%\!s9$R!s+$S!s+$Ti3]3x1!x`%]!s9$!v_$2V!s+$Wi3^2H!{Z%^i3_4fue!uv%_g03]k!#3[%!+su~!+su~!+su5OTeo").
Qed.
End PrintfCore.
