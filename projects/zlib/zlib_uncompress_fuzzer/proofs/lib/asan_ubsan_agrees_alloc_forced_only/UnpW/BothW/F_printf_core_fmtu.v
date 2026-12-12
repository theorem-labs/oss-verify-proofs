(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import Stdio_kit Stdio_kitI F_syscalls StdioFiles MonadF MonadF2 RtCells Strnlen_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import Printf_zfacts F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_printf_core_fmtu () := KReplay.lz_vm "#%09I47Corelib4Init9Datatypes3nat00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5BothWDF_printf_core_common6S_HEADI45stdpp9bitvector;definitions2bv00K!u6+7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!w?<6option00I!uQ=Z!sD/!sf24list00I9!x$x6C!wg$<P!wz%model4parg!t`?bool!yb~!ybA7ctx_all!tm=uni!{Q~!{QB4finvC!wsy3Lib4Step8rw_cells!u[~!u[&4BImg5bsegsC56Stdlib6ZArith6BinInt1Z3add!}o>Z03!wS~!wS?8lo!vF&!#4$?7Z_to_b!w}{4Spec6Prelim7zlength!vM@1K!~kA2I!yv}5Cells4cell00K!t6~!t6-5K!#:T?2!sEA!vLC1!u<~!u</1!|-=mul!x_@2!sa<2le!|J~!|J&>!|J+iface7args_okC!u%+5Lists7ListDef5skipn!u%<6to_natI!sd:6Forall!#9V>prod!#7g~!#7g&!un2;fpcall_stmtC!#<]~!#<]08fp_ca!#7s~!#7s'!#5{73sfx!#:O}2FP4frm!#<~~!#<~>3Fok!uT~3Mem7mem_!#>4~!t5%8bytes_a!zZ~!zZ$F_fmt_fp_lib2zb!}]25Logic3and00!#4d=!ts~mmon5FmtFp7INT_MAX!tq82or!#3j3!s@&eq!#K/-!#F\72!sFB!#8;=pow!xx~5Frame5munch!|a~!|a?1W!uV~!uV&wmono!#Dd~!#Dd>hi!#Dd%!u]~!u]$3stk!u[~!u[&9F_pop_arg7va_area!tB~!tB&:F_syscalls7got_ssp!tC~!tC59ssp_guard!tE~!tE&6MonadF6implAM!#Jc~5!t8$5mbind!#@0~!#@02conv_in!#AL~!#AL2:dec_digits!tD~!tD3;!~l&loop!#V?~!#V?>POST!#4$}6MState2MS!#55~!#55$mkR!#;n<b2z!sC=sub!#<p;!#_8&2!y/~mon8PropExec7seg_rom!y#~!y#?9zb_!#V3$C!v0<!sF&!#EW}Arr;u64s_!t9~!t9,4u64s!ue23Nat3mul!wM~!wM?<rw_CB!uu'!tR~!tR>A!#5k+!tW&!#F_2Peano2le00!yC<3app!#;[~!#;[/?!#;[$_from_evtK!#UlA!~2{4LibA5ExecF6acc_inK!#V}@1!tW~A5StepF=rng_acc_litZ'K!#Kq:1C4!#5|%9micromega;ZifyClasses7rew_iff!#Z/<of_nat!smB5mkrel!sk34Znat5Nat2Z6inj_leC!tv77iff_sym!se>7inj!tu$!tUA6mkapp!#^O+5!sn$8!{>$Na!~c,!t7B!sIA9is_nonneg!vS<>pow_po!sN'!#PW74True!#Re=:pow!sf+!ul4:ZM!uw,!s_$!y|$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!vZ8!st13Op2!wG8!sp24!sIE!#i'=unit!uuH5!t5E3!wK<8B!sm&!sH6!zX-CZ!sT$Checker_sound!sXA=!sX0C!z0<4f!xs$!#8]@!#7+~!#7+%<sf_evtF_stepI!#~U9?!s<2>Riscv!sE+=machine_state00K!$$wC1!#t@@D!#t@%_obligation_1K!$$B?5Instr5instr06!sRHmsize04K!$%BG4tree02!sSO1!#I9C1C!w7Y:fetch_word!shZ8is_ecallI!vtM0!$+dADecodeC:d!s-$_any!#GM}8!z|$ast?sf_install_load!ypA6bv_add!$-~H4sext!svA:bv_extract!#u9=N!xXM6BvBase@le_!#ig$to!xV$K!xVY>!}Q'result01!x^A3Sem4cor!}{$!sOI1!vjI9bvmap_set!y'~!y'0load8_direc!tB~!tB,=sf_addr_ztobv!#DV78eq_tran!$&oA;bv_unsigned!#U;~!#U;,9b_add!{V$!vI}4StepD!uP'_!#83&!}F$!#G|6f_equal!sC86eq!#H@6!#ES'9add_assoc!xj~!xj+6!xj$1!t9~!t9+7sf_refl!#>Y~!#>Y$Aeff_fp!|W$_intro!~rE3eff!#@E~!#@E&;sf_acc_convK!#Kc<1!}=<ind_r!|k~!|k/6!{J$iC!v\D2w0!~xA9bv_!~v~!#dQ/6w0_lit!u+E5alu64!#BQGaluop!y6|!w>38alu!w@$!#DiM8!}z~!}z+8sf_congT!tgN5!sRG;branch_cond05!#=0H6bv_ltu!un~!un4!#6#~!#6#'<sf_!v,&pc!#4@~!#_>$4evtF!#l@<ltb!#:f;!#t}|3Lib7ZBridgeBinr64!#??'!~:$!tD~!tD&6zr!t8$!#`+;ltb_!$/V{!wf-9evtF_done!#j`~!#j`>!#g2%eq_msC3!#85$7tactics<!#@z%_helpI!#KdHtree!#]M7!#ZU51!#;k73and!#e7,!#W'$4List9app_nil_rK!#X=?!#`I/!#\1D5Psatz06!sOK!#\9>3Pol!#[o7!sp82!u>N!$4L<6eq_dec!#d=16Specif7sum!$U2%!w38not!#i\8or01!zS~!zS@!#pa,0!tl<2!#_uE7!zGI5!sqF3!#h=75False!$W@~!$W@?@!vH-small!#b]D7!#5L@g!#48~!#48>7S_DLOOP!#6s~!#6s$8evtF_cut!u`~!u`?:dloop_pos!#;2~6ExElim9ex_elim_5!$Oa:6firstn!{iF6!t}~3Tac5dfa!#Xe~!t3$>call_ctx!#PL$I!t<~Tac4ibnd!$Yk~!t4-1!vX~3Tac6ibs_!$N8~!t4$8!wf'!t6~!$4y$B!$N;&!#^=$por!#|~B;!#}m%_rev!sQB9and_morph!sOB8or!sN'!#Ul6!t<%fl!slB3inj!sI68ZifyInst7Inj_Z_Z!$#WDapp!~iF1!wd~!wd%=disjoint_from!x{~!x{&!$kE&!x{-!tB~Cells:!t?%size!|c~3TacF!uT5!#N%~!vt+Fstk!tA-!xA'!tF~!tF%;munch!#iM%!t;~!t;$<!t;%weaken!t<~!t<%7outside!t7~!t7%6sub_fp!wr~!wr&wmono!wr&!$Bm~!$Bm=sink_call!$<P<snd!sC=fst!#Qg6:skipn_all!$l|<3max!#7`>@!$88$_!$kH$_eq!sp<8max_spec!$BC7i!$lL<!sC0!$7C7!sc5!$7C3!t->8min!tg&!vB5=!$A'$_!#E\$!xo~!xo?6S_FMTU".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".  (* [comment removed for export] *)
(* [comment removed for export] *)

Section CANSEC1. Context {rc : runConstT}.
Section PrintfCore.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Local Ltac acc_hint ::= lazymatch goal with |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1 end.
  Local Ltac acc_enrich ::=
    repeat match goal with
    | H : nth_error ?l ?k = Some ?x |- _ =>
        lazymatch goal with _ : (k < length l)%nat |- _ => fail | _ => pose proof (nth_error_some_bound l k x H) end
    end;
    rewrite ?u32s_length, ?u64s_length, ?length_app, ?repeat_length, ?zb_length in *; cbn [length] in *; unfold zlength in *.
  Context {St : Type}.
  Variables (Fp B BS : Z) (RB : region) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
            (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Hypothesis SFR : sink_frame_stmt Fp B BS SINK.
  Hypothesis SFL : sink_flags_stmt Fp SINK.
  Hypothesis TOK : topok_stmt TOPOK.
  Hypothesis HOUT : out_stmt Fp B BS RB SINK TOPOK OUT.
  Hypothesis HSTRN : strnlen_a_stmt.
  Variables (RNG : footprint) (rstk rfmt : region).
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
  Hypothesis HA : (A + zlength fmt <= 839680)%Z.          (* [comment removed for export] *)
  (* [comment removed for export] *)
  Hypothesis SEP_F : ((864864 <= Fp /\ Fp + 232 <= 891768) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((6802816 <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis KH : (KHIGH <= lo)%Z.
  Hypothesis RSK : (r_lo rstk <= lo /\ q <= r_hi rstk)%Z.
  Hypothesis RFM : inreg rfmt A (zlength fmt).
  Hypothesis RPF : inreg rfmt 68781 9.
  Hypothesis RBI : inreg RB B BS.
  Hypothesis RG_stk : rng RNG lo (q - lo).
  Hypothesis RG_img : rng_aimg RNG.
  Hypothesis RG_ap : rng RNG AP 8.
  Hypothesis RG_va : rng RNG VA (8 * zlength slots).
  Hypothesis RG_F : rng RNG Fp 232.
  Hypothesis RG_B : rng RNG B BS.
  Hypothesis RG_fmt : rng RNG A (zlength fmt).
  Hypothesis RR_stk : rrng RNG rstk.
  Hypothesis RR_fmt : rrng RNG rfmt.
  Hypothesis RR_B : rrng RNG RB.
  Hypothesis ENV0 : ashenv m0.
  Hypothesis RC_stk : rclean m0 rstk.
  Hypothesis RC_fmt : rclean m0 rfmt.
  Hypothesis RC_B : rclean m0 RB.

  (* [comment removed for export] *)
  Local Notation ctx_all := (F_printf_core_common.ctx_all RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation W := (F_printf_core_common.W Fp B BS q lo AP).
  Local Notation appW_W := (F_printf_core_common.appW_W Fp B BS RB q m0 lo AP VA LO SEP_F HAP KH RBI RC_B).
  Local Notation ashsafe_W := (F_printf_core_common.ashsafe_W Fp B BS q lo AP VA LO GLO SEP_F SEP_B HAP KH).
  Local Notation env_now := (F_printf_core_common.env_now Fp B BS q m0 lo AP VA LO GLO SEP_F SEP_B HAP KH ENV0).
  Local Notation rc_now := (F_printf_core_common.rc_now Fp B BS RB q m0 lo AP VA LO SEP_F HAP KH RBI RC_B).
  Local Notation arg_ok_s_W := (F_printf_core_common.arg_ok_s_W Fp B BS RNG q lo fmt AP slots).
  Local Notation Fok := (F_printf_core_common.Fok F).
  Local Notation Fok_refl := (F_printf_core_common.Fok_refl F).
  Local Notation Fok_trans := (F_printf_core_common.Fok_trans F).
  Local Notation POST := (F_printf_core_common.POST (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary AP).
  Local Notation hi_cells := (F_printf_core_common.hi_cells ra s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e canary).
  Local Notation lo_cells := (F_printf_core_common.lo_cells AP nla nlt).
  Local Notation finv := (F_printf_core_common.finv Fp B BS ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots).
  Local Notation fmt_rng := (F_printf_core_common.fmt_rng fmt HF).
  (* [comment removed for export] *)
  Local Notation sink_store := (F_printf_core_common.sink_store (St:=St) Fp B BS SINK SFR).
  Local Notation sink_call := (F_printf_core_common.sink_call (St:=St) Fp B BS SINK SFR).
  Local Notation arg_ok_W := (F_printf_core_common.arg_ok_W Fp B BS RB RNG q m0 lo fmt AP VA slots LO SEP_F HAP KH RBI RC_B).
  Local Notation args_ok_W := (F_printf_core_common.args_ok_W Fp B BS RB RNG q m0 lo fmt AP VA slots LO SEP_F HAP KH RBI RC_B).
  Local Notation lo_cells14 := (F_printf_core_common.lo_cells14 AP nla nlt).
  Local Notation lo_split := (F_printf_core_common.lo_split q AP nla nlt).
  Local Notation lo_join := (F_printf_core_common.lo_join q AP nla nlt).
  Local Notation pop_arg_callq := (F_printf_core_common.pop_arg_callq RNG q gp tp lo fmt AP VA slots LO GLO QHI HAP HVA RG_stk RG_img RG_ap RG_va).
  Local Notation strnlen_callq := (F_printf_core_common.strnlen_callq Fp B BS RB HSTRN RNG q gp tp m0 lo AP VA LO GLO QHI SEP_F SEP_B HAP KH RBI RG_stk RG_img ENV0 RC_B).
  Local Notation out_postq := (F_printf_core_common.out_postq (St:=St) Fp B BS SINK q gp tp lo canary).
  Local Notation out_callq := (F_printf_core_common.out_callq (St:=St) Fp B BS RB SINK TOPOK OUT TOK HOUT RNG q gp tp m0 lo canary fmt AP VA slots LO GLO QHI TQ SEP_F SEP_B HAP KH RBI RG_stk RG_img RG_F RG_B RR_B ENV0 RC_B).
  Local Notation fp_postq := (F_printf_core_common.fp_postq (St:=St) Fp B BS SINK q gp tp lo canary).
  Local Notation fp_callq := (F_printf_core_common.fp_callq (St:=St) Fp B BS RB SINK TOPOK OUTFP TOK RNG q gp tp m0 lo canary AP VA LO GLO QHI TQ SEP_F SEP_B HAP KH RBI RG_stk RG_img RG_F RG_B RR_B ENV0 RC_B).
  Local Notation S_EXIT := (F_printf_core_common.S_EXIT (St:=St) Fp B BS RB SINK RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_SCAN := (F_printf_core_common.S_SCAN Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FLAGS := (F_printf_core_common.S_FLAGS Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WLOOP := (F_printf_core_common.S_WLOOP Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WIDTH := (F_printf_core_common.S_WIDTH Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PLOOP := (F_printf_core_common.S_PLOOP Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PREC := (F_printf_core_common.S_PREC Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_STATE := (F_printf_core_common.S_STATE Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIR := (F_printf_core_common.S_DIR Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_END := (F_printf_core_common.S_END (St:=St) Fp B BS RB SINK RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_HEAD := (F_printf_core_common.S_HEAD (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CONV := (F_printf_core_common.S_CONV (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation body_loc := (F_printf_core_common.body_loc Fp B BS q lo).
  Local Notation S_TAIL := (F_printf_core_common.S_TAIL (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation tregs := (F_printf_core_common.tregs Fp q gp tp A).
  Local Notation tinv := (F_printf_core_common.tinv (St:=St) Fp B BS RB SINK TOPOK OUTFP RNG ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T6 := (F_printf_core_common.S_T6 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T5 := (F_printf_core_common.S_T5 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T4 := (F_printf_core_common.S_T4 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T3 := (F_printf_core_common.S_T3 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T2 := (F_printf_core_common.S_T2 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T1 := (F_printf_core_common.S_T1 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC2 := (F_printf_core_common.S_INTC2 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC := (F_printf_core_common.S_INTC (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation dloop_post := (F_printf_core_common.dloop_post q gp tp).
  Local Notation S_DLOOP := (F_printf_core_common.S_DLOOP RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU2 := (F_printf_core_common.S_FMTU2 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU := (F_printf_core_common.S_FMTU (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_D := (F_printf_core_common.S_CV_D (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_U := (F_printf_core_common.S_CV_U (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation xloop_post := (F_printf_core_common.xloop_post q gp tp).
  Local Notation S_XLOOP := (F_printf_core_common.S_XLOOP RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_X := (F_printf_core_common.S_CV_X (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_S := (F_printf_core_common.S_CV_S (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_FP := (F_printf_core_common.S_CV_FP (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation POST1 := (F_printf_core_common.POST1 ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary).
  Local Notation S_EXIT1 := (F_printf_core_common.S_EXIT1 Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_P1 := (F_printf_core_common.S_P1 Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PRO := (F_printf_core_common.S_PRO Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  (* [comment removed for export] *)
  Notation sfx := (sfx fmt).
  Notation qq := (q + -544)%Z.
  Notation SPv := (Z_to_bv 64 (q + -544)).
  Notation FPv := (Z_to_bv 64 Fp).
  Ltac hush := idtac.
  Ltac seps := idtac.
  Ltac seps_all := idtac.
  (* [comment removed for export] *)
  Ltac len_norm := unfold zlength, zrepeat; rewrite ?repeat_length, ?zb_length, ?length_map, ?length_firstn, ?length_skipn, ?length_app; cbn [length]; try rewrite !Z2Nat.id by lia.
  Ltac inreg_side := solve [ unfold inreg in *; len_norm; unfold zlength in *; lia ].
  Ltac rng_side :=
    lazymatch goal with |- rng ?RNG0 ?lo' ?len' =>
      first [ assumption
            | match goal with H : rng RNG0 ?lo ?len |- _ => apply (rng_sub' RNG0 lo len lo' len' H); solve [len_norm; unfold zlength in *; lia] end ]
    end.
  Ltac body_reg_stk := exists rstk; split; [ exact RC_stk | split; [ inreg_side | exact RR_stk ] ].
  Ltac hypMU := match goal with H : munch _ m0 _ |- _ => exact H end.
  Ltac hypWM := match goal with H : wmono _ m0 _ |- _ => exact H end.
  (* [comment removed for export] *)
  Ltac memset_pad PADa :=
    eapply (memset_callZ RNG (r_lo rstk) (r_hi rstk) (r_rlo rstk) (r_rhi rstk));
    [ exact PADa | match goal with H : mem_inv _ _ |- _ => exact H end | lia | lia | lia | lia
    | match goal with H : stk _ _ _ _ |- _ => exact H end | lia | exact KH
    | eapply env_now; [ hypMU | hypWM ]
    | apply rclean_shclean; eapply rc_now; [ exact RC_stk | hypMU | hypWM ]
    | lia | lia | lia | lia | exact RG_img | rng_side | rng_side | exact RR_stk ].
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
  Ltac at_pc p := lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
  Ltac zsto p := repeat (tryif at_pc p then fail else
                   lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => zs end).
  Ltac fix_u8 i := cbv beta; rewrite (u8_lit (znth fmt i)) by (apply fmt_rng; unfold zlength in *; lia).
  Ltac rd_fmt idx :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m _) =>
      match goal with BYH : bytes_at _ m A (zb fmt) |- _ =>
        let RD := fresh "RD" in let RG := fresh "RG" in
        pose proof (zbytes_read m A fmt idx _ BYH ltac:(unfold zlength in *; lia) eq_refl) as RD;
        pose proof (fmt_rng idx ltac:(unfold zlength in *; lia)) as RG;
        (* [comment removed for export] *)
        repeat match type of RD with context [(?a + (?b + ?c))%Z] =>
          replace (a + (b + c))%Z with (a + b + c)%Z in RD by lia end
      end end.
  Ltac the_mi k := lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m _) => match goal with M : mem_inv _ m |- _ => k M end end.
  Ltac mseq := cbv delta [mkR]; repeat first [ reflexivity | zl | progress f_equal ].
  Tactic Notation "jump" tactic3(tac) := eapply evtF_eq; [ | tac ]; [ mseq | .. ].
  Tactic Notation "jumpM" tactic3(tac) :=
    (lazymatch goal with |- evtF _ _ _ _ => apply evtF_done | _ => idtac end);
    eapply implAM_eq_ms; [ | tac ]; [ mseq | .. ].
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
  Ltac out_call_with r :=
    ileave; eapply implAM_bind;
    [ eapply (out_callq r);
      [ match goal with H : SINK _ _ |- _ => exact H end
      | | |
      | match goal with H : stk _ _ _ _ |- _ => exact H end
      | unfold ssp_cells, got_ssp, ssp_guard; split;
        [ match goal with H : rw_cells _ _ 860272 _ |- _ => exact H end
        | match goal with H : rw_cells _ _ 6802808 _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | | |
      | hypMU | hypWM
      | first [ assumption | idtac ]
      | first [ inreg_side | idtac ]
      | first [ rng_side | idtac ]
      | first [ assumption | idtac ] ]
    | cbv beta ].
  Tactic Notation "out_call" constr(r) := out_call_with r.
  Tactic Notation "out_call" := out_call_with rfmt.
  Ltac out_ret m :=
    let st' := fresh "st" in intros [] st'; post_call bsegs m;
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    ienter;
    try (lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
  Ltac fix_rsegs := cbv delta [bsegs bsegs] in *; fold bsegs in *.
  Ltac mseq ::= cbv delta [mkR tregs]; repeat first [ reflexivity | zl | progress f_equal ].
  Ltac dest_tinv H body prefix :=
    let FI := fresh "FI" in
    let rb := fresh "rb" in let RCb := fresh "RCb" in let IRb := fresh "IRb" in let RRb := fresh "RRb" in let RGb := fresh "RGb" in
    destruct H as (FI & LOW & DIG & PAD & HS & APC & Hk & AOK & FPC & BODY & BRNG & BLOC & BHI & Hn & (rb & RCb & IRb & RRb) & RGb & HPFX & PRNG & PF0 & PF1 & Hpl & PL2 & PFlo & PFhi & Hi4 & Hfl & HnI & Hnp & Hplp);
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
      split; [assumption|]; split; [assumption|]; split; [assumption|]; split; [first [assumption | reflexivity | lia | zl] |];
      split; [match goal with H : rclean m0 ?r, H2 : inreg ?r _ _, H3 : rrng _ ?r |- _ => exists r; split; [exact H| split; [exact H2| exact H3]] end |];
      split; [assumption|];
      repeat (split; [first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl] |]); first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl]
    end.

  Hypothesis HS_FMTU2 : S_FMTU2.
  Hypothesis HS_DLOOP : S_DLOOP.

  (* [comment removed for export] *)
  Lemma L_FMTU : S_FMTU.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_fmtu ()) [] "#0^`p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4g0000S10g000Op,2Stp,2Fpp,1Bp,2BSp,2RBp,4SINKp,5TOPOKp,3OUTp,5OUTFPp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tf0OYg002MS11g0030S12g003NS13Q!s%1g0043S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Lg004XQ!tD$5DS1<!t;$!t3&=O1S1>Q1;O2S1?Q11Q12Q!t:%@O1S1A!sf%5iS1B!sD'6!sa%CO1pB1!xC$D!x>$g006KS1EQ!s%$g006iS1Fg007IS1GO1Q!sA-9;S1H!s4$FQ1E!sB&!u/2FQ1CO1S1IQ!s%$g009[!y<&!xw~!xw|OPS1Jg00;ZS1Kg00<:S1L!{j4!u;'!u1m!u#PfEOJg00>6S1Mg00?_S1NfFg00ALS1Op,1qg00AiS1P!zz2Q1<!y0&!s$,S1QO2S1Rg00BGS1S!t=&!|&-9f8f7g00DGS1TQ1:g00DmS1UQ1Ef;O2O2S1Vf6Q!sB'FXS1WO2S1X!s9%f<O2f5f4O<O4Q1MQ1NfGQ!tu%Q!tp0<!s21!{c&YO1S1ZO1S1[O1S1\!s<%]!s,%^O2S1_g00G6S1`g00GVS1ag00I>S1bg00JfS1cQ!s%gg00KES1d!tG%eO1S1fO1S1gO1S1h!vj'i!v{1!s$,S1j!s1,kf4O2g00KdS1lQ1aO1O3!v;+H!v;8!v2%<Q!~k%mO1S1nO1S1oO1S1p!t#'qO2S1rQ1`Q1aQ1b!u]V!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,k!|V;!s$'S1s!sIC!s$~!s$8S1t!sKE!s$QS1u!sKE!s$~!s$vS1vf4O2Q!#5O,!#E#%fIfHO2!#5\%Jp,2AP!#4x$g00LDS1w!#9F$Q1Op,2VAg00MlS1xg00NIS1yQ!#Bf$zfGO2!s$$1!t2/g00NgS1{Q1WfHO2g00OCS1|!#=q2!#@B$!#<|+1q!tV$g00Q<S1}!#BG$QZS1~fIO1!#=#&O3fGO:g00R:S20g00R[S21Q!s%+1EQ1EO2S22!s-$!s',S23g00S;!#H9K!#H3$O8S24g00U8S25f`g00VlS26!#>n$fKO2fHO3O3g00XgS27fOO1g00ZJS28p,1FfQO2Q1Dg00\ES29Q1Nf0O2S2:g00]lS2;Q1Nf1fFg00_TS2<fGO1O4!#Dv$i202m'pB1120Q20!#DZ'aBS2=Q!v~%!ss$>g00a]S2?f0Q1y!#:b&9!xq$2@O1S2AO2O2i211cpB0121S2BfFO3!sk&FO2!s0$OfGQ!#?R$HO2O2!sr-!s%A<!#;z,Z!tD%CO1S2D!z[@2E!tE&!t@$I!t>,!#?t$2!td'y!t/13!s+1!s>+7!t,3G!s51H!t1%!u]$J!tC&KO2O2S2I!tH'!t0-!se3JO2Q!w<+U!sp$fU!sm%!xz%O2S2!sv$!sM,RO2S2LQ2?fR!vjB2@!u41!tD'M!sw'2LQ1{fRg00b9S2N!t61V!t]%VQ!s?%g00ceS2OQ2=g00d?S2PQ1H!sc$dYS2QO3Q2PQ1EfSQ1P!w5%3!t4&!sO+e9S2RO3!t2,S!t2%S!t2&!tf-2?!sX%YS2SQ2F!u`$9O1S2TO2S2UO2O2fGQ!#IQ~!#IQY]OJ!u9$!}L$^O2S2V!vQ%f6S2Wg00g]!u&31q!t-&2APO6S2X!tB$f^!vH$g00iVS2YQ1N!s=+S2Z!vb$M!t2$!#EE@!{^&[O1S2\!xp']O1S2!tk$_g00k=!vV&!vRm!vH&O>S2`O4!u=%m=S2a!u$$!ue$Q1RO4S2b!vL$;!s>&1AQ2<!{a&1O4S2c!sb%nbS2d!s_$!w1,!y_&!u{%g010VS2e!#Ga&!#9b%g012KS2f!#9D0S2g!#H|'^Q2f!s[+!u/,!sT0hO4!z]'!s$%g014BS2ip,2St!}c%RNGg0162S2j!s<'Q1Eg017ZS2k!#8n%3OUTf[fYfXfWfVfUfTg019NS2lfUO1O:!sX%;DS2m!sX-!#9+&fsQ!#8r'^O2f[f0O7i224cnt'pB0122O5!v%$=!#:/8!#:&%!#Tr~,1F!|@82APOJS2ng01?7S2og01@\S2pfp!#>S&RO2S2!tc-!x/+BAS2rfVO1O2fofn!sV'!#7h-5O1S2s!{B%tO1O2S2u!sN1!s%s!|_%v!tA%w!#6f6!s$AS2xO1S2yO2S2z!#Sn%UO2fmflfk!u1-3!#P?$2{O1S2|O2S2}fjfi!sX&SO2S2~!vH,^S30Q2yf[!#<X$!sJ$[O2S31!s3%!y#$O2S32!#Bi,1Af]!sV-XO2S33fh!s5&YO2S34!s3&WO2S35fgfffefdfcfbOOfa!t}1!#<34!s82]!uz+3!#Wq%S37O1S38!v?-2S39f`g01C;S3:Q1;O1S3;f_g01C]S3<Q1NO1O7O7fH!#6j%`!#92%WQ!#6?&a!#3$$!#6:,a!#3:-aQ2_Q!#4M%Q!#4H$a!#4H+!#4E+a!#4E3!sB$d!sT$!#4=8aQ2eQ!#3k,aQ2fQ!#3M4!t~2b!t~4b!s{/b!t~5b!t~7b!t~;b!t~<b!t~2b!t~7Q!#5F2Q!#5A/Q!#5<0_f]f\f[fZfYfXQ2lfY!#57%Q!#528w!#52+bO2S3=f_f0O7!#5,'bQ2nQ2oQ2pftQ!#3-4Q2rfZ!yN%>fsfrQ2uQ2zQ34fqfpfoQ2}fnfmQ35!sU&!|6%_O2O2S3?!{E&_O2S3@Q!|+3a!sL%A!sL&\O2S3Bfl!s5&]O2S3CQ31fkfjfifhfgffOOfeQ39fdQ3;fcQ!zn/0!xa/d!xa4e!w^/e!xa5e!xa7e!xa;e!xa<e!xa2e!xa9!tj0f!sg/f!tj5f!tj7f!tj;f!tj<f!tj2f!tj5!zKQcfaf`f_f^f]f\Q2lf]!zKA{!zK,fO2fc!zH0f!zH,x!zH:^O1O2fwfv!zE'CfuftfsQ2}frfqQ!#76&!zE&cO!#6}+cO2S3D!zB4e!sI-`O2S3E!#<$&faO2S3FQ3@fofn!#97$fjOOfiQ39fhQ3;fg!z?3!xA,h!w>/i!xA5i!xA7i!xA;i!xA<i!xA2i!xA7!sS'j!tV5j!tV7j!tV;j!tV<j!tV2j!tV3!yoQg!#;N&faf`Q2lfa!yo@p+01@!yr,jO2fg!yr0j!yr,|!yr:b!yr${fz!yr'FfyfxfwQ2}fvfuQ3@!yr0g!yO-gO2S3G!yr4i!sI-dO2ft!s2&eO2S3HQ3Dfsfr!#6F$fnOOfmQ39flQ3;fk!yo2!vr%l!x,5m!x,7m!x,;m!x,<m!x,2m!x,5!tA'n!tA7n!tA;n!tA<n!tA2n!tA1!yFQk!#8o&fefdQ2lfe!yFDD!yF,nO2fk!yF0n!yF+p+01A!yI:fO1O2!z:$f~!yL'Hf}f|f{Q2}fzfyQ3D!yL0k!y%-kO2S3I!yL4m!sI-hO2fx!s2&iO2S3JQ3Gfwfv!#5M$frOOfqQ39fpQ3;fo!#4=2!wv$p!wv7q!wv;q!wv<q!wv2q!wv3!t&'r!t&;r!t&<r!t&2r!t&/!xxQo!#7P&fifhQ2lfi!xxDH!xx,rO2fo!xx0r!xx0E!xx:j!xx'Dp+01C!x{'Jp+01B!yY$!#4Q%}f~f}Q3G!y+0o!xa-oO2S3K!y+4q!sI-lO2f|!s2&mO2S3LQ3If{fz!#4_$fvOOfuQ39ftQ3;fs!y+3!wk$t!wk;u!wk<u!wk2u!wk1!sd$v!sd<v!sd2v!sd,!xOQs!#60&fmflQ2lfm!xODL!xO,vO2fs!xO0v!xO0I!xO:n!xO'Hp+01G!xO'Lp+01F!y0$!#3Z%}!xo$!xf$Q3I!xU0s!x2-sO2S3M!xU4u!sI-p!t?%!#GE&qO2S3NQ3K!y`$f~!#3n$fzOOfyQ39fxQ3;fw!x[3dfx!wY<y!wY2y!wY/!sK'z!sK2z!sK'!w|Qw!#4`&fqfpQ2lfq!w|DP!w|,zO2fw!w|0z!w|0M!w|:r!w|'!wn$K!w|'Np+01!}R$I!xA$!w|&G!x;$Q3K!w|0w!wY-wO2S3O!w|4y!sI-tO2S3!u6$E!s8&uO2Q3Mp!~{+p!~r1f~OOf}Q39f|Q3;f{!#>97|!wL2}!wL'g01EL!}{'Q2PQ10g01GMS3QQ1C!~?/2S3RQ3Q!#iy-3SO3S3Tg01GmS3U!y:+!so&!sT$Cg01IXS3V!sD,O2S3Wg01K<Q1i!sK$;!sC+2S3XO2S3YO3S3Zg01KS!ua$Q1_Q1kfmfhO5!t+/fmO2Q1kO3g01MWfwO1g01O`S3[!tz%Q2lfwO1O2Q1jO2p,8HS_FMTU!xD$Vp+01UO2!$8VF!s%-?Q1AQ!$7]%!zk&!$72%!$7N-Q!$7I%!sC+EO1!$7W>!$7O%Q1JQ1K!#j`~!#j`ZHOJ!yT&IQ1RQ!$4@;Q!$3|$!$3l&?!$3l3J!x;$!$/q'kg01P:S3\Q1Cf4Q2<f=!#nc%!$1:-2P!vS$UQ1Cf5O2f?!#u#%yQ14O1f@O2Q2OQ2!#o=$EfBQ1W!#Tr%P!w<'f@!sx$EO1O3!s=-Q2lfC!#h#%!sB$!#:-'=!t0/BO2Q1{fBQ1yQ2sO1S3]O2O2S3^!sr7`!t|$O!#_c&[!#_5$_fBO2S3`f@O3!t6&!v1%NQ!$2|/vf7O!#}`7OfN!sZ+P!#}`,Q!#}[2Q1xQ1zfM!#B;$!#}I0!#rC%!sp$!#}?JQ1}!zd$~fO!#}5/MO:Q20Q23Q24Q25p+02K!#6v+QO2fNO3O3Q27fUO1Q!#{n%WO2Q1DQ2:!#?4%1fIQ2<fJ!#{U+!#{O/2BfI!#z^'!#x#%2IQ!#yJ0LO2Q!#y=&2H!s5$!#xN$M!sG&!#vF%!#x&/[!xC%[Q!#wt2XO2S3aQ2?fXQ!#w?+3aQ1{fXQ!#w:2\!sm%\!s?+!zH+HfXQ!#w',Y!#w'8XQ!#v~0Y!sv%Y!#v~1!t_+UO!#FVS!#a--U!#a-Dp+02\Q!#`|M!#`m03!#BC/!~g%TO2Q3?Q!#`W$3AQ3B!zq+Q1_fW!uJ$!#`@8!sN&y!#i69<Q3!$As,S3b!#h}-c!#`{5!yz+!s+~!s+c2000i233pad!{s$3i243pre!s3$4i254j128!s4$5i263ahi!s3$6i273plp!s3$7i282za!s2$8i293s2s!s3$9i2:3pfx!s3$:i2;4PFXA!s4$;i2<6prefi!sD%<i2=1W!s1$=i2>2jj!s2$>i2?1!ti%?i2@1!sS%@i2A2x!tK%Ai2B1!s1%Bi2C1w!s1$Ci2D2fl!s2$Di2E4arg!tb%E!s+$1i2F1k!s1$Fi2G2i4!s2$Gi2H2st!s2$Hi2I1m!s1$Ii2J2fc!s2$Ji2K2F!sI%Ki2L3x31!s3$Li2M3x30!s3$Mi2N3x29!s3$Ni2O3x!ve&Oi2P3x27!s3$Pi2Q3x26!s3$Qi2R3x1!s3%Ri2S3x15!s3$Si2T3x1!tr%Ti2U3x13!s3$Ui2V3x12!s3$Vi2W3x1!t]%Wi2X2x!t5%Xi2Y2x!t#%Yi2Z2x!sJ%Zg01PW!~>M!#D9$!#II%fyfxQ2lfy!#GJCX!#7R'p+01C!#W4&!~Q-!s>$!#GS/U!#GS9z!#GS&!t[$S!~i&!~Z%yO2S3dp+01Rp+01Qp!#Hn$}p+01Op+01NQ3O!#G]-!tV$!#G=+!s5&S3e!#Gc2p+01B!sO,f|O2S3fp+01M!s8&}O2S3g!s3&{O2S3hp!#II'p!#I@0p+01GO!t`$FQ39p+01EQ3;p+01D!#3G+g01RPS3iQ21Q1;Q10O2S3jg01S1S3k!ws%O1g01TZS3l!sI%!u'/!$+B0!#zE+S3mO2S3nO2S3oQ1iO4S3pQ1lQ3jO1S3qg01U:!#=9'loQ30!$,|'O2Q3nQ1iQ1zp,6RG_stkg01VjS3r!yG$zO2S3sQ3rQ1HQ2RO2S3tg01WDS3uQ!#GU-y!#66$vQ1jO2Q1{g01WkS3wQ3vO1S3x!#7-%2{O1S3yO1S3!t%${g01XKS3|!uc$E!sy$w!se%Y0S3}Q3vQ3x!tN$EQ3xO2Q1jQ3z!s7'!sj$~O<f1O4Q3{Q3u!#I]/qO2S40Q1k!#<9&Q3wQ40O1S41!t_$[O1S42O3S43Q!tR+!sh$O1Q3w!s[%O1!s?$0g01YR!sn+f1!sI$f0!#DG'0f1f0O3g01Yo!s1$2O3i2[1y!{|$[!s+$@S44Q40Q41!u9&41O2Q1kQ42!s7'2O2S45O<f3O4Q43Q3uQ3Z!u5,3WO1S46!#C1$!s7$XO1S47O2S48O3S49!u@@44Q3WQ46!t<'6O2Q3YQ48g01ZRS4:!ub%!sg&!s%$g01[8!t8$!s%$1xg01[X!yL%Q3sQ3XQ47!sv'7O2OBS4;O<S4<f5O4Q49!u9$T!u9-RO1S4=!s1$SO1S4>O3S4?!u-DRQ4=!t6'=O2Q3SQ4>!s7'>O2O<S4@f7O4Q4?g01\;S4A!xx&tO2S4BO1!#Aa$!xu$BO1O2Q!sH&E!~O$4C!sH0C!sH+!tt$D!sA&4>O2S4E!sa+Q2lp+01A!{h$4F!si0F!si+!wl$G!si'!wu$H!s?$!v'$I!s?'=O2S4J!s?$!xW$K!s?'6O2S4Lg01\`S4M!$;L&<Q1n!~c$4NO2S4OQ2?Q1WQ2FO2S4P!sb'NO2!s?'SQ2F!s7$S4QO2!#>{-S4R!sV&!sd%Sg01]HS4Tg01]dS4U!s`%f1O3pB0000i2\2Ha!{=$\S4VQ4SQ4T!tA'!t'/!sF$WQ!u+%2TO2S4XQ!tl+2T!tl,UO2S4Y!td1Z!t#&!tO%2T!tO,!tI'[!tI02U!tI3\!{1'lg01^HS4]!#S[$4]O1g01_4S4^!{N%_RS4_Q1Ef!};$`f1g01`0S4a!#OK$4S4bg01`NS4c!s8$g01`lS4dg01aPS4e!s;'b;S4fQ1KQ1Kg01bZS4gg01c:S4hQ!sL&Q!sG'Q!sB%^S4i!tS%dIS4j!t~$4O2S4kg01dlS4lg01eSS4m!{U$!sG%!$FI%2S4ng01f6S4o!s>$!$D87<Q13Q3yO1S4p!$0k,!#9;$4qO2S4r!$Ms$1fYS4sO7Q3:Q1K!uH$g9S4t!u27Q!uI9Q!uD$Q4kQ!u/$g]S4u!s7$nQ!tr%3mO2O3S4vO4Q!t:$!snA!sc%v!sc&1zO2S4wO3Q4l!sB'kQ!v9&nQ4kO3O3!t#&O7O8g01h@!t,,gO2S4xg01hbf0f2Q3t!#Mi$g01iTf0f2O2Q2RO3dg01j@!t?$Wf1O3O4S4yi2]4__ffpB212]i2^8__varmap!s8$^i2_5__wit!s5$_i2`4__x1!zk$`i2a4__x2!s4$a!zV'{f0Q30f1Q!wL%z!#P4&f1Q1Of2!vJ$S4{!#QS&Q4{!ux$Q1Of1Q30f2f1!#OX&!{`-`!s+$af0!$E'-LOO3i2b7__arith!tr$bi2c8__sat129!s8$ci2d!s8&30!s8$di2e!s8'1!s8$ei2f!s8'2!s8$fi2g5cstr5!s5$gi2h!s5$4!s5$hi2i!s5$3!s5$ii2j!s5$!sb%ji2k!s5$!t'%ki2l!s5$!tL%li2m4cstr!s4$mi2n4LZB!sB%ni2o3LU!s3%oi2p4LDS!s4%pi2q4LDX!s4%qO:g01j_S4|Q3jQ!#BR+O2O6Q20!s;1Q1`!s7$pQ3q!$T,$1k@S4}Q1N!$Cg'loS4~!#SXOp!#e]&!#jj,Q2lf{!#HCCZ!#HC/E!#G[$B!#HC2EQ2n!$D7$r3ms!$D6$r!#HQ%V!#HQ9{O1O2S50p+01Up+01T!#HT/zO2S51p+01Sp!#HY'!#HT%!th$!#HQ%fxO2S52!#H^2AO2O2S53!#Ha+AO2S54!#Ha6C!sR%5Q3gp+01N!t#&~O2S56Q!#Ho%p!#HU:!#HP$G!#HP%F!#HP%E!#HP&g01n6S57Q1@!$D6,!#5z4<!#V$0!$@;-!sM'!#6>-S58!#6K359!s95:g01nYS5;Q1@Q5:O2O3S5<g01oLg0208Q2RQ57Q1>Q1yQ2vO1Q5;!s4&!su$!sV$=!sI&2F!sD-8!sD%!sA$2Q1ZO1S5!s@$4pO1S5?Q5;Q5>Q5?!sj%@O5S5A!uy$5O1S5BQ2og020dS5CQ1;Q!s+@g021Q!$B_$5Dg022>S5EQ1!w0$HO2Q5DO4Q!s8$!xK'y!vj:!s2n<Q2x!w,'F!w@3!s$R2S5GO2S5H!uA-p+01TO2S5I!v%'D!s?,N!ul&S5J!sV+,2gpO2S5K!v_1!s\&Q54!sZ+L!so,SO2S5M!t06L!sT+NO4!tb/VO2S5O!wq7!t8+2!wZ12!~'$P!sM33fO2S5Q!sP$!sR+50O2!s|:5!s|0p+01QO2S5R!u36J!u3+SO4!t+$3!yy>!s_-O!s_+T!u3'uO2S5U!t\46!sP+V!wH-t!wH$W!u893!v6'S5X!tA,RO2S5Y!tZ6K!sT+Z!v?-2qO2S5[!wF@3!wF15!yw$\!t16M!t1+]!vv/UO2S5^!u;:g!sZ+_!ta'}O2S5`!t-6I!sR+a!wN%O4p+01G!}]-!#5[,38O1S5!#d@-5cp!#6S6O7S5dQ3rQ1BQ1AO1S5e!tB$AQ5<O2S5fO2Q2PQ5eg022`S5gQ1NQ39O2Q5fO3d!#VW&!yU$h!#Bc&23bS5iQ5<O1Q2Q!sM'BQ21g024bS5jQ1EO2S5kO1S5lQ5EQ5kQ3lQ!s?$Q5AQ5BO4O2S5m!tM&lg025NS5n!s{%5mO3dg026?!t]$!uA%!uN$g0283S5oQ1:Q2qg028XS5pQ5>Q1:Q5@O3O3S5qQ1iQ1Ig029CQ1:g029l!s-%:Jf0O1O4i2s2bspB012sQ5G!#67$;JS5r!u;%<RS5sQ1DO2!u,$sQ1Dg02=;g02=dQ1>!x+$=f0!|8=!s+%aQ5R!yv&^Q5TO4Q!#3z:!#<l'BO2S5t!x|+uQ5IQ5]O4S5v!z7/WO2S5w!{B?3d!{B+PQ5_!#8F12rf|O1O2!#3J:!#>92D!#no%!sw%YQ!|x%S5x!#38LP!uK+yQ!#3,43eO2S5z!sH&{O4Q!~{,XQ5MQ5NO4S5|O4Q!~2A!#@n1B!u/0!t9%hO2Q!#8]$!#7D'VQ5`Q!#5Z$S5}O4S5~O4!#C:$HQ!z-%39!t&&5BO2S60O3!}X%3;O5S6!z^$FO4O!#JZ$@Q5rQ4~Q5dO2S62g02>TQ1N!}S%1R!#x/'fw!#yO%!s3$v!s3/u!s3-!uL'w!#X\%yO2!x+$!sU-t!sU/5GO1S63!#y>3!$_FU3!sPK!#=rdO1S64!$f^,3nla!uL-!%8C%!v43!$c6$!sc$5!ug:!#DP3!s2/2t!t`A6!s{-XO1S67!t473!#A&21<!t7-<!tU1!s%$2C!t4%S6!#Ex/S6!#Et3O1S6:!t[%;!tJ=!t25!s2I!$wK@!s$4!tU$<!z%-1!zD/s!s3,bQ1kfrO!$%%-!s$BQ1sQ5GQ5qfm!#:R&aO1!}l$aQ63O2O2g02@HQ5qQ3nQ1OQ1RQ3wQ1sO1!sA$B:S6=!~-$q!#4p'Q1RQ5?O2S6>O2S6?Q3oQ!sK4g02BXS6@!#9N$O2S6A!#H_$2Q6?g02CBQ2qQ5>Q5@O3g02E3S6B!t$'O6g02FhS6CQ1!#41+O1S6DQ6>!#m4'OQ1Q!s{&S6Eg02GES6FQ1EQ6EQ6>g02GaS6G!sS%!sP$3O4O6O6S6Hg02HD!s@$3mQ1QQ1s!#k%&mO2O5O5O:g02IoQ62O1O;g02K[!#S3/:!ud$;g02MOQ61O1i2t1vpB012tg02N7!#Rz%5qQ3oQ1iQ6Hf0O6!sY%OeS6I!sR%!ub$PAS6J!sA%P_S6Kg02RMS6Lg02S2!vD$7Q!#LQ$1<Q1\O1S6MO1S6N!#LY%6NO2O3S6OO2S6PO2Q1;Q2PQ1;f!#p`&6NO2S6QO3i2u1b!tI$uS6RQ!tE$Q1X!sX+Q6Kf0Q!sk$6QO3!sP%!sM'!xp+W!sH$O2Q6R!vV$;Q6QO!#R>+Q!xg%1XO2!sO&S6SQ6B!s_+6!t;'S!t4$e!tJ+Q1X!tK,eQ!uy%Z!vC$UCS6Tg02UkS6UQ6LQ!#@6'6OO3O3S6Vg02VWS6W!sD$>!s>%!t9+VQ6QQ1;eO3Q!#W|,Q!#WwUCp!$>V,!$PX&lf|!#WzC[!#Wz/F!#Wz$C!#Wz2F!#Wz%!#Ws$S6X!#>L<!s+%aQ!#N}'!#AL,vO4Q5wQ5xO4S6YQ3;Q5~!#G'$HQ!#F\$G!#F\%F!#DA&Q!#V+8!#86-3!s;@!s%$6M!#54+S6Z!#5G2S6[!s95\Q!#V#$6\!{0%]g02XGS6^Q6U!#U}+17!#U}-!sn$!#U_&>Q1W!sA-Z!sA&6OO4S6_Q5BQ2o!vN&!v'&!#B@A!{8%5DO4S6`Q5UQ!#Az'!#Ai&}O4O4S6a!vq%!#944!#Jn+S6bO2S6!w;9O7Q3rQ!#Jf'6]O2S6d!#Jf&Q!#Ja$5cO2Q6dO3dQ!#JV&Q5iQ6]!#JQ-!#J94!up$O4O2S6e!#J9&Q5n!s^%6e!#J4$Y3S6f!~>$;!#BC%!vI+!s+<S!z1,OQ5y!#HWFCO2S6!#O%'6h!zk$J!#U80XO2S6i!w\:\!#HL+V!#HL4}!#HLNE!#FC/!#G2$!x<%j!y2Gf0O2S6k!u@&l!y4$L!#H02!#K,%6m!#H0RC!tk0Q!~0&!#Kb'{Q5`!#JM&6n!#R7&IQ!yu%H!yu&G!$70,2i2v1tpB012v!#5^$f0O5Q6I!#5_/6XQ!{2'6!~}P!#Bm9!s>0!s++!#b$'S6o!~e3!s$3S6p!~u'p!~u%qg02Z`g02[L!#aP&|!~T-o!~o1yQ2\!#37-1o!#ap0<Q1YO1S6rO1S6s!}r,!%$h$O1S6tQ5;Q6sQ6t!tN%uO4S6v!#3T%!~X+H!#=Q$\>S6w!x8$hQ2}O3S6x!#FN5!$;~+S6yO2S6z!#Fs6!vK$37!sM%{!sX,|O2S6}n010!s#$20000S6~!#3_GqO2S70!#3_16cO2Q70!#3_3q!#3_Av!#3_&71!#3_/qO1Q71!#3_$\k!zo$!#3Y0!|p;!#6c%!|U&!|D'!{G-f0!{F<!{A$[!wO%Q6x!#Pn%6cQ5pQ6s!s2$uO3O3!s?,60O3!vd-101Q6~g02^XQ6xQ6bQ6yQ6|Q5B!xl$u!#DK%6yO!$-5&6|O2O9O4Q6IQ6xQ1H!#Zy$f!v~&1HQ!xz&f!xz$f0O3Q1H!sA056!sA+g02`IS72!#?}_Gp!$]x'p!$Wi5!$'=,!#@4@_!#@4/J!#@4$G!#@42J!#@4/!#9%E]Q!#h33Y!#7V+DQ5M!#6N$73!#9DFFO2S7!#g~'75Q!#9,+D!#[k&S76!#9U0[O2S77!t$1_Q5PQ5u!#9G3!vJ'!#9JKH!#7]/OQ5T!#g#>!{U&!uT:DO2S78O2S79!sv$!#9R2wQ5y!s<%!#9ONF!tp0z!sT-Y!vN&:!vL/ZO2S7!t~+hQ5`!#=F%!}I'L!}$%f1Q6zQ!#4D2p+01K!}c&J!}c-4i2w1KpB112wf1!|:1g!#66$7<!$Nh$!|x%2|!|a&EQ2|!#Jx%2}O2S7=O3S7>dS7?Q7>Q6JQ1EQ7=Q!$5g%Hg02b0S7@!sZ&54O2S7Af0O2S7B!t0$i2x1z!{#$xf1Q2|f0!#JM%HQ!s]+3eO2!tR$S7C!s[$g02bMS7D!t<$A!t<+Q7@f0!sO&E!sO$!t#&!v$$Ag02bi!s0'd_!s0$!%90$S7F!tD-!s?$!sm&G!u}%!~M&=!t6,1!u;%H!$R/%?!$%G$!$2_%7IQ2?!sI'J!s[,!sJ$S7K!s[$S7L!sU%Q7LQ2?f3f!$&&'g02fI!sf%f1n20!xD'1!xE$!$3M&Ii2y1n!s1$y!tp&7I!xD$!s+%y!un%CQ2|f1O3S7MQ2?!s8'O2!#NAbKp!$D|0p!$lP2l!s3$!#5BCc!#5B/N!#5B$K!#5B2N!#NP07N!}'7!s+-76!#5B&S7O!|_,]O2S7!#t;-w!sJ&QO4S7R!#5KDJO2S7S!#5K'T!t%,\O2S7!#3V-^!sJ&VO4S7W!~5/_O2S7!#Pb1uQ5PQ75!#5[7EO!yN$Y!#5^JL!{;%Z!#3o&7;Q73O4O4S7[!#5dXHO2S7\!um+]!#5d1!#7x+DQ5I!sK&^!#5uTJ!u/%_!u/+9!sW-O!s~&`!vi/^O2S7a!t'>p+01GO2S7b!u4+cQ5`Q7:!#K6%7dO4S7ep+01PQ6zp+01O!#63%N!#TDJ<!#H633!sJ4!s%2m!#E$'7f!#H>,7g!s/'h!s</!%r53S7j!#Hg%7jO2O3S7kQ!#TY2n!#HH-!si$!#Hh+!$'U-!tB$!sj$l!#]}+7fO1S7m!#]u%7!$;A$7nO4S7o!#Tz/!s+57OQ7P!xX91rO2S7pO2S7q!wT&rO4S7sQ5KQ7WO4S7tQ7XQ7[O4S7uQ3;Q!wf%v!wf%3c!wf8O7S7w!#H9/7kO2S7x!#H92zO2Q7x!#H927k!#H9@!uh$!#H9$y!#H9-!s^$7yO3dQ!#TmR7:!#4N+zQ7aQ6l!#BRFKO2S7{!{0+|Q7PQ7`!#BA0`O2S7}!so06hQ5PQ7c!#3d7F!#3d$~!#3dJM!}[$80!}[+7Q!~J%S81!#3dXIO2S8!#AM&!#3a2UQ7V!#3PT!%cK$8!$%C1!t@+EO2O2Q7QO4Q!#7/'7]!~v$3!~v&8!#BA%Q!z3&P!z3&O!#Le3vQ6TQ6UQ2q!#d?+7nO3O3S85Q7p!#kb%8!%I2&!#l/$7mO2S86O2S87!sK96A!}-%2Q87Q6W!#ku%7nO3Q!#kp$!sD$6Q!#kk'6DQ86!#kc0!sg%S88Q!#k^$88Q86Q!#kY+7m!#kY'89O5Q6Ig02fiS8:!#>[+7NQ7wg02hUS8!%Z7&!s?$1E!#>cBJp!#>^:p!#?o$l!s3$!#>cCb!#>c/M!#>c$J!#>c2MQ2nQ7w!$`Q+_!$>~07Yp+01^p+01]!$>o%78p+01\p+01[p!$@B$}Q5GQ6QQ5tQ7_Q7SQ32Q7ZQ7b!x,-_!$XC$8<O2S8=Q7\Q7!yC$!$|X$p!$aS'p!$?e'!$>%$!#4p>8>g02jYS8?Q1D!#3K%!#5N9O6!#6~S8=O2S8@!#3?$8AO4S8B!#6s'8C!#6s'8D!#6s'8E!tK;!#;]&!s-'!u%%!u+$!#G%%8F!u59O5Q2oQ!t$5!#Cl%!v2%8?Q1B!$=I$8GQ1DQ8F!s}'H!s}6O4!sz6!#48$3;!ss$AQ8GQ8H!sk'I!sk1O3!sf1!$%<$!wv$O!se$;!sh$I!se'J!se-O2!sb-O2Q3cQ3c!s[$!s^$8J!s['K!s[%O1!sV%!$1s$!%16%!sU&?Q8K!sU'L!{'$oQ7vQ8EQ3r!sD$!#JO&2oO2Q8?g02k6!vE&MQ1?!xm'uQ3;O3!s4&!x>$O3Q7dQ7dQ8?!v$$MQ1?!t8'!#Gp&7u!#8O'8DO2!v\,8M!sZ$N!sW'!$,7%O1S8PQ8PQ7u!t3$r!sO$O!tq&8P!tq$!s:$!$>`&7tQ7X!tg,C!s4%7[Q7[!tg,8M!t6'Q!s]+!tg,CO2!zh$X!tg-Q!sW'RQ!t_&tQ8C!t_'R!t_-S8S!tb4sQ5K!tb,B!s4%7WQ7W!tb'!tV+s!tV,BO2Q5KQ5K!sv'!tJ+sQ8BQ!t66OQ7PO3S8TQ8TQ7rQ8A!tp$QQ8T!vH55DQ7q!td+5DQ8@O3!~&$D!td35DO2S8UQ8UQ7qQ8@!s|$RQ8U!s|%1;Q8G!~a%O1S8VQ8VQ7pQ8!$bt$;Q8G!v>'V!sW&!#9@&6DQ1rQ8<!#UZ%1;!sO&6!t?$WQ!$jl0p!#7m%2S8X!$jo&Q3wQ8XO1S8Y!$in$8ZQ!$jU3Q3}Q8XQ8Y!t6&8Y!$jP+~O<f;O4S8[Q8Z!$jH2{O2S8\!$jH18\O1S8]Q42O3S8^!$evB8\Q8]!tG']!$iM'45O<f=O4S8_Q8^!$iE%49Q4<f?O4S8`!$gH+4?Q4@fAO4S8a!s3$!$e8%p!#K=%8bO1S8c!$e6+!s7%dO2S8eQ4DQ!$el4J!ve%fO1S8g!s_-f!s>%hQ4GQ!$e_%QQ!#bB$CO2S8iO1S8j!sW-i!sW%kQ4IQ4JQ4KQ4LQ4OQ4RQ4VQ4WQ4XQ4ZQ4[Q!$bN%lQ!$bF-Q!$b6$!sj$lQ!$au%!$^2Gk!$^2&qO2S8mO3S8ng02kcS8o!sJ'!sP2^O2S8pO3S8q!s9&!#<O$r!$^S'Q4xQ4ypB212]!s+$^!s+$_pB012`!xR'EQ1Of0!tH&sQ1O!s6&!t-$t!s{$O!$zV$`!$\T$O!$Z\$b!s+$c!s+$d!s+$e!s+$!$^r$g!s+$hS8u!s/$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!$_G$q!ti'rQ8<O3S8veQ8veO8O8O8!#4W%5DO2!s7-GQ5KO2!sD+7W!sD%!sB&7X!sB/[!sB03;O2S8w!sE,d!sE,1?!#:F%!s5&;Q3c!s3+A!#;~$2O8Q!se'!#C,$N!sI+!$xj+2O8Q2PQ4~Q7wQ8>O3ef:p+01_p!#B@'p!#B79p!#A^?p!#;]&!${u$p!$Y6?p!#E/9DQ42!%:F&p!%D:7!%#%+g02lJS8x!%q=$p!$R~%2=Q2WQ1`Q22Q3l!x'$E!%88'O4!s@5AP!%9I$AP!$fi$8y!sL7Fp!sL%Fp!#ss0<Q!&$k&O1O1S8!sh${!sh61B!#IV$!%9}$O2S8|O4Q1lQ22O1S8}!$9-&S8~!%:<$!uF$3S90!uI$!%dg'!s>+1Q!%KI&!s9$Q2_!$?C,!&#4,!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!$<}FS92O4S9!%Aa$a!vM'!%[:+S9!%[=+!sA&!&+;295!sH32VAQ!%Ih/4S96!wW2!#z341<!#\E9!s;'6r!y^&9!&7f1!s$1S98!v$&6;!&+],99O4S9:!tR/6:Q2hO4S9;O2S9<O2S9=O2S9>O2S9?O2S9@O2S9AO2f\Q8xQ90Q9AfX!s1$1Q9@fT!s1$3Q9?fP!s1$4Q9>fL!s1$5Q9=fH!s1$6Q9<fD!s1$:Q9;f@f?!#oT&!s$'!%Ih~!%IhY!|Z%JefvQ6JQ1IfzQ1I!v],O!%I=1f0!$D//4i2z1lpB012zfuQ!%IU$z!sG$CO1S9BO3g02leS9C!s@$O2O6Q!#AH$!#@,$!#?u$!#?e$8cQ!#?='8gQ!#>k'8jQ!#>FM`Q4]g02mCS9Dg02moS9!%&4$2nXS9F!s1%oA!sR$!%C,%2S9Gg02obS9!%O5$cQ1d!s>%IO3Q!s;&dO2S9JO3g030KS9K!v#%4]!z6%L!#?`'!#?V-d!$wiW8oQ8r!#>x%S9M!$xe&Q9MO8!#?0If0!#Du$9N!s6&1!s6$!#G,$!#?%&!$Q6&Cp!#\c%1f>O!$r~$!#?9G!s+$!#?6Z!tJ'!y'$!tl%e!#?Q&U!s>&!s<&!yG;!%,E'~O2S9OO1S9P!#Dq+!s7%QO2S9R!#FY/HO2S9SO1S9T!sT-S!x_%U!#FV8K!sD%VO1S9W!s\-V!s>%X!#FV&!zcG!#F$2!%$|$!#E{I!%#W'!zw&YQ4l!yD,!y4;!u$$!s[%Q42O2f!$wI$!xT~g0317p+01DQ1WO2g031WS9!%5o%!s>+3S9[g0327S9\Q9[O1O2Q!sK/E!sK&]Q9\Q9]O1!%UV-p+01F!sG&^Q!%U\/!#Av&!%UF+S9_!sF/!xD%FO!%UhB!sL%2Q1{!t<%!%Uf$!sp:!%Uf&3_!s]+!t'+!t,$f0Q9^!$#P%1W!s+$!#6g&R!$\4-!uq$!#>%-!#QW$!s60C!s6-!#`k%8d!$\1/p+01B!s6+!$\+'!$Z1M!$Yw'!$Y''!$X{'!$W`'!$V:-!tU$f0!tT4A!s6,bQ1kp!%Co$!$VGL!%n7$!}+$f!{\$`Q2?f1!%4/$9aO2S9b!%@m/2O!%aD&Q2?f3!$+3%!%\%,4!%\%'!y-3f4!y'D!&Y9${f4!x}8!sg%!xz,!&Yg'!xw-!$->$i2{3LDX!s3${i2|2H!%Mv$|i2}3LO!%NM$}pB012@!y@,Q!y@3!y0?!xr1!$bW3!zf&O1!wy>!yO~!yO%!$_g,!y0%!yC0f~!y@ZQ1WO2Q4YO2!y1/Q1W!y2/Q1W!y3$g032P!y5+!sd&3S9c!y97!sj$!#3a-dO2S9e!y@6!tR%!#8}%!yB6!sp&!yC,!sW&!yD/Q8xQ9cQ9e!#]c&W!s:&_Q9!$qa$!#5J0!uC%jO4O4!$2c%w!s+${!s+$|!s+$!%o1$f0fyfcf>f3O:i2~1e!sB$~f0O1Q9\Q9^O1g034nS9f!#6s/G!|K<!sD$O!#6SFG!#6S'G!v8&S9g!ss:!#6V0G!v?1S9h!v-&gQ9h!#`h5G!#;o$i!#`h-9iO1S9j!#`h$9k!#`h89iQ9j!w;&9!sb$!#`h+>O4Q9k!#`e+9O!#`[-9Q!#B\%l!#`SB9OQ9Q!t2'QO!#`S/@O4Q9l!#`P/B!%Ho-!#`M$DO4!#AB-!~O%2S9mO!%FW,9mO!%Gd-p!#||%9n!sK0n!sK%!#A66N!vc%o!sV0o!sV%!#A0Jp-!%Kk$!#A61!#GVCg035HS9p!#GrZ!#Aj%WO2S9q!%?L&6!#G|'!#HsXg035lS9r!t+&2|O2S9s!#Be&!t&C!%ByU9qQ4lQ4k!#J6'tg036SS9u!s[7f3O6S9v!tY/!tBWY!tB0!%DjE!%D\&]O2!%CV,O8!#L#Bi304__p1pB0130!y@&!#=A$0Q1WO3g0377S9w!#sL&?f1!#=l%!#>W&2O2f3!s7,!#=A%3!#=A$3!#3k'x!#Lr'!s+/!%B]%30f0!$>g%!%K`%+01Wf@fCfsO!%A]$!#GZ}S9yg037!$Md$Q9yO2O4O3i312NZ!v7$1f0O1i321sn200113201021112~1112!v|$32!&%z$!#ML;9PQ9RQ9TQ!#LZ'9WQ!#L0P!}{VQ9t!#Q~+t!x}CS9z!xo$>Q9`!wj/S9{!$C_$[!#5>%!s[$!wY~!%oG+fk!vp~9zQ!uP'Rfz!#T2~!#T2%!#Yz~!y674b!#Xc`!#q$'nO3S9|!#3p+2EO2S9}!#5l'~!y|,~!y|C!s+$aS:!%^z'{Q1Of0f1O2S:1!%yq+Of1f2O2S:2!s:$!#3;22aS:3!#YD+Ep!%>\$O1S:4!x@%yO!%M[$!x@~!tw%!{|$!tW0C!tW%5O2S:6!u5$e!sQ/!&t]$!#w+%:7O2S:8!sL&!y9~!#3FV!#9rK2FO2S:9!y$'::!y$+::!#3~C:;!xw%f0!&#N&f1!s0$!#44/:<f0Q:4fx!}`~!}`'1{Q:5!tQ$!x#$:7!s2&!#8,~!#8,U!#]LE2HO2!#@R0:=!wb,=!wbE>!}[&2!$cn$!s0%1!wb3?!#6F&w!#6F~!#6F~!#6F|!#68/J!#C&'S:@!wO,@!#65JA!#65+:1!&0B$1{Q:!&0M$!#5{6B!|D$!wc%v!#5i~!#5i+:6!t\$!|I%8!s2&!w{~!w{[t!#Aj:!#5MFn!#H9'S:C!x7,C!x7KD!u-&2=Q2>Q1{!#;I&E!#Gt$9`Q1{!#;I&F!xI9Gf0Q4>p+01\fu!xI~!xI'!#Il&p!$[8$S:H!#VL%L!%sa$2eQ2=Q!s<-!&7b$!#65~!#65X!xg\!#Q1+M!#N&,S:I!xo,I!#6QDJ!xf,2?f0!&:e,!#e:'MO!%hv1S:K!#6a$Xft!#6a~!#6aA!wx~!wxy!#6x+y!wx0L!wx,L!wxEM!}`1!ss%!}^/!s8&!wx1N!wx%Wfs!#x/~!#x/&!}S-!#`v-!&@7$!}:~Q:MQ!ua'Zfr!ua~!ua7J!ua+J!ua'fa!#3w~!#3w~!#3w6g039!tE$:9Q1:!$@''S:OO7S:P!{,,P!{,EQ!#4#2!&F,$9b!zv1R!x;%Tfp!x;~!x;&OtO:O5OD!s4$wi331HpB213!#:l$w!s+,3!#ju%Q2!$u3$<!&I4$!$xV9Q7B!sF$!sZ$!$x74C!sc&!$ww4E!s]/!$wm$Q!$wS-G!s`%1!$wF1H!s=%:!$V5&:SQ:!sz+K!sC$S:T!#_-%:TQ1{f2f3O2S:U!s;%g03:?!$w$C!&57%!tM&:S!wx$[!s+$@Q7MQ1{Q2|!#Ph%!$vm/7NQ!$n0'!&=r$!$n0X!s8'!$mC/:V!$873:!%B7$@Q:WO2O3S:X!$mC3m!$mC-!si$2O3Q7lQ7nO4S:Y!$lb;!$v4-7TQ7q!$f-&!$\@%!$\=&!ue%!$_%%!%BB,!%5r+O2S:Z!v+8!%5^1:XO2S:[O!$lK1}O2Q:[!$lK2:X!$lK@!uQ$O4O2S:\O!$lK,!s^$:\!$lKP!$l:$!$Te'6i!$iI%S:]!vD-|Q6k!$k}&7}Q!$jU&!$h@+!u}%!$h@>!$h#$!$f1%!&`=$DLOOPg03:_!'n~~!'n~~nlt!u8$<^!|9+g03>IS:^!u'2+01`Q7~p!$K8'!$fM%6gQ83Q7{Q32Q80Q7\Q82Q7bp+0!#:>$!$K>EEQ42f{!w>$OM!%%OVLp!$Kk?!$/T+!$ijAd!$ij/O!&k#%!$ij2O!%7kE!z;27q!z;Y!#7#$!w>87!wY$!$OT$!wK5p+01X!wPUOp!wU+f]fv!#zv5!%%O$:_!#zv-:_O1S:`!#zv$:a!#zv8:_Q:`!#yj%:`!#zv0<O4S:bQ:a!$\`2|O2S:c!$\`1:cO1S:d!#{3$:e!#{3B:cQ:d!tG'd!#{30>O4S:fQ:e!#{6/@O4S:g!#{92BO4S:h!#{<2@O2S:iO1S:!$[N,:!$[N$:k!#{B/IO2S:lO1S:m!sQ-l!sQ%n!#{H8L!sD%oO1S:p!s\-o!s>%q!#{N~!#{N$!#ZyAs!#_B1r!#y|Y9vQ:O!#y/D:r!sM$!#x%Dp!#wy-1{!#A5$2Q2=f2Q9a!#wW'2|!&<v$?f2!#D;%!#wI=!#HB'!#wI%UfAfqO!&9o$!#Ie~!|%%!zf%!zV%!zF%:jQ:kQ:mQ!yT+:pQ!y&O!y#v!#|~/z!#Q$'!#~O_!sz%!$D],!sS?8r!sS0O7!$KDF!&AS$!&AI-42!#55$42!$dE$:s!#R;0!#q0,!}a&U!$:-$f?!#Og~!#Og0UQ!#7>0!u+%:sO2e!$mo88W!ycZ!$e]ZO8OSQ4~Q!#?56a!%/:/GO!&`2%`p!%#,$!$~k%!%,=2LO!w`$!%,,&LO2!&={6!&oS$82Q7S!#;T&p!#;NHFQ42f|p+01Pf0ONg03@K!#Eb%1!&{t,D!s:8!#L~$4~f6Q!%%H'g!&AH8p+01M!uj'fp+01e!&AH/!u\+!%%4%30Q42!&s6%1O2S:tO2S:uO!z[$vf4f3!%%~+7S!vT3R!vT1RO2S:w!vW7T!sO1OO2S:xQ:v!s9,PO2S:y!s6,!%D-%!$hP7p+01Y!%&f$X!$~e%WQ3;f0!#H-,!$`n$!$fx2Q1_Q1rO4S:zQ8}O3S:{p+01Vf0!sW&Y!$E/%!s8,:Q!$`U&f0!$[G1!$[&$g03B7S:|Q1CQ1~Q:u!$hy%O3!sF%Q2<f1O1Q1}!sH&42O1S:!'4f$!$C0%!&~91!$H22!#3<$f2!$An'!$OF/!#=j'!$>\-f2O2f1O3!&y=%OQ:t!$S1+!$pM$!s$0S:~pB012!#Ro$=i342xqpB0134i352a3!s2$5i362a2!s2$6Q!%Xsa!w/$!$l}<!uN&H!#H-Cf!#H-/Q!yO%N!#H-2Q!#H-/f1O4f0!||8:~!}#,7!}#,h!}#=N!}#'g!t]&!}#-3!}#>2O2S;0O2S;1!wI$;2f5f4!}#-{!}#3S!|V1SO2S;3!}#7!#\p$:yQ;!sU-QO2S;4Q:xp!$r??!|h%Y!|h&XQ3;f1!|h6!|I%Wf1!|I2!s8,9Q1Nf1!#;E%!|P$1!|P8Q!|K+;1!|K%D!|K/2!|K+!|C%D!|C;9x!|$8M!|$23O2f2!|$-;0!|$>!{KcUp!$um?!tq&O!{KDm!{K0X!#DY&!{K2X!{K18!{K$!{1%9!{1,j!{1=P!{1'ip!{Z%!{1-5!{1>!'Qn'S;5f7f6!{',!z<+MO!&Sg3U!{51U!#<d8!'%_$:wQ;5Q;3Q;4p+01ap!#=k'p!{/1!z}%[!z}&ZQ3;f3!z}<Zf4!z}2!s8,!z}$!'Bz/4!z}B!v0/5O2S;6O2!$OI&!{7-5!{72G!#8TH6!#8T$6!#8T>P!{R26O2f5!{R/6!{R?!v8/[f5!v82!s8,!v8$5!v8/5!v8N6O2S;7!v8'H!v8/6!v82H!v8I7!v8%7!v8?Q!v827O2f6!v8/7!v8<!~bcYp!#DS?!to&S!'3fC1!~b0\!}_%Y!~b3\!~b1<!~b%!xE']f7!xE2^f8!xE/8!xE/8!xEN9O2S;8!xE'K!xE/9!xE2K!xEI:!xE%:!xE?T!xE2:O2f9!xE/8!xE=!u|/_f9!u|/9!u|/9!u|N:O2S;9!u|'L!u|/:!u|2L!u|I;!u|%;!u|?U!u|2;O2f:!u|/9!u|:!{Ac]p!#Hd0p!#M&0!tm&W!{AD5!{A0`!{A%]!{A3`!{A1@!{A%!x1'af;!x1/<!x1/<!x1N=O2S;:!x1'O!x1/=!x12O!x1I>!x1%>!x1?X!x12>O2f=!x1/:!x1;!uh+=!uh/=!uhN>O2S;;!uh'P!uh/>!uh2P!uhI?!uh%?!uh?Y!uh2?O2f>!uh/;!uh8!zqcap!%:=A!tk$[!zqD9!zq0d!zq%a!zq3d!zq1D!zq%!wu$?!wu/@!wuNAO2S;<!wu'S!wu/A!wu2S!wu;3^!wZ8\!wZ+3`fA!wS/<!wS96J!#vH%2pp+028!#E1<^!#E1%27p+026!#E1/C!#E1=!&WL%O2S;=fEfD!#E15[!#E14!'z%,!s5&!#E16e!sL1`O2Q;=!s6,a!sC/_!xP%op+01np+01mp+01!vT$kp+01j!#EO$i!#EO%hQ3;fA!#{?,4~!zxce!u@$p+01bp!#G%5!x1&_!zxD=!zx0h!uN%e!zx3h!zx10O4!s0%Q5E!#YI/9!#<P$3!s%7<Q!&T`7;>O4O2S;?Q1BQ22O1!#rq5!yE$S;@!#rq-;@O1S;A!#rq$;B!#rq8;@Q;A!#qP%;AO!#rq/UO4Q;B!#rn1p!&nN%;C!#rq1;CO1S;D!#rq$;E!#rqB;CQ;D!tG'DO!#rq/WO4Q;E!#rn/YO!$n~3[O!$n~3YO2S;!'6W/;FO1S;G!$o%1bO2S;H!sN0HO!$o%;e!v{%I!sV0IO!$o%W!%8v%Q9DQ9!y#%!%82$eO2S;J!s:'IQ9JO3O3S;KQ!%8>1;!%8>+!$^Yb!%20'3!s%F<!z^$!&{I3!zj3MO2S;N!$J{/!$p>`n!sr$!'1g$kQ4rO3S;O!t$2g03BVS;P!#u+8!$oM84O6S;Q!v@G;>!$V|$8q!#o6,!$M8Hp!#uX/EQ1{Q;Mf1!#>,$2Q!'1w$Of4!s?$>!'1z$1^!#7g$!#u[82a!#ua/rQ98O2S;R!'_6,3GLO!'1w$!$n6~B!%6j%C:Q2OQ;R!u9'!+;c$;SO1S;TeQ;Tg03D_Q1N!#Mi%ifC!%pT$`g03FMS;Ug03H3Q5!v?%^O2!s1'qO2!xO$EO1!s-+;?O5Q1lQ;U!{s%Vf;f7Q8!#]a'!#i&$_O3S;W!s:-rQ1!yO$XQ2=Q4T!s+&;SO2S;YO2S;ZO2S;[O2Q4TQ8xQ;WQ;[!%%l&_O2S;\!s=$XQ;Z!s='r!$~{$4TQ;YQ6I!s2'SQ6If0!%HF'6IO4g03IY!uk$:{Q;VO3eO9g03K?!#HY%!v1';VO5g03LgS;]!vO,jfD!%La4f`f<Q6JQ10Q3YQ1!%Q]$O!#?d$!sT&!'K8$2!u6$!yB%!s?$O2S;^!u_$!$5l%yg03N[S;_!sj7Q3YO1S;`O2S;a!v%&bQ;^O2S;c!sj$!s\54!zP$d!sT&e!sT&f!sT$g03OFQ!sa$Q!s9$g03OoQ!sz$Q!sR$Q3|!|;,1Ef!#k%$@!s4%Q1Eg03PWS;g!$VX$0O2S;hO!';{$!$??&;aQ;dQ4:!sn'!s%/O!sz0!s19O!sS&!xW$g03Q5!tI+QX!$lC$0O2!&qX'!&cW$y!$7C%!vV$rQ1E!w4&Q;`Q48g03R<S;i!'ME-Q!'M=%!tS90!y~&!x6'!s>%S;j!'ND$Q4;O<OB!{U%Q;\O<Q;gQ;^O1O6Q;gQ4T!s0$!#>h4`!#:k$k!#>h/kO1S;l!#>h%m!#>h9kQ;l!#=G&l!#>h0WO4Q;m!#>h5XO2S;n!#>h2nO1S;o!#>h%p!#>hCnQ;o!tG'o!#>h0YO4Q;p!#>h/[!#>h4]!#>h4[O2S;q!#=h/qO1S;r!#>h1dO2S;s!sN0s!#>h<g!v{%t!sV0tO1S;u!#>kYEQ!#>/-^Q1E!%I,&f!s632!%hI%3O2S;vO4O4!$v8fj!uT$!vM$wQ!'Gp'k!#=rg!'Kb$!+bM%2S;xQ4lQ;w!$--I!#>-P5O6S;y!uiG;xQ8m!u^2O7g03Ra!sb7O5S;z!#>QLi374__x!#xp$7!#>_3!$yB&2Q1zO2f0O2Q:U!#6b$f5!sB&3!%ko$;{f!#Pd$!#7q$!#>l=7!#>r';e!$Dw%1q!#4^%3H!s+%APO6!t|$!$S-~4Q3WQ!+'Q-O6!#9656!#:T&!#:G'eg03SES;|Q:{!sK+3eO9!'x0%!#;h5O4Q!#<4-kfE!%b91fef=!#5v5a!zI%}!#5v/}O1S;~!#5v$<0!#5v9}Q;~!#4U&~!#5v0XO4Q<0!#5v+;F!#5i-;G!#5a$<1!#5aCFQ;G!t2'G!#5a0ZO4Q<1!#5a/\!#5a4^!#5a4\O2S<2!#4a-<2O1S<3!#5a1eO2S<4!sN04!#5a<h!vf$<5!sV05O1S<6!#5a[!s%&!#MW7gO2S<7!s:1fO2S<8Q;KO3O3!#M_1!#6S2!s+%_!#wE%S<9f2!#6X&O4!#6j+_!#t\&<:f3!sG,!#6jbnQ8o!#5f&=O2S<;!#6_g!%-{&<;!#4~$!%-m'!s}`!#OF%!t|%!v&$<!s}g<<!#OQ+;xQ4!%zc,!#8XX!$Ft@!$zo$!#8@'p!t<,!#9897O6S<=O7Q!#8=&!#OlO7i384__x4!s4$8i394__x5!s4$9!#8U6!s%$!~Z$f1f4!#b9&f1!#yA$!%3$%;M!$#O${f6Q30f5Q4q!#gh'!#6S%f4!zn%>Q1Of6!#Pm%f9!#9-8!#9:B8!s+$9!#Q:0p,1AO2S<?Q4>!#Q>'Q4=p,1Af<p,2HA!#QL-:!v@$!$B9~!#9I/1A!'ls$1_O2Q<?!#9H&Q!#9C%!sE%!#9B,!#8v2O4g03U4S<@!#9D+lfF!+55Dp+01i!#ee%!+xg-<Ap+01Qf>f:!#9v5b!#66$B!#9v-<BO1S<C!#9v%D!#9v8<BQ<C!#8j%<C!#9v0YO4Q<D!#Hn5ZO2S<E!#Hn1<EO1S<F!#:3%G!#:3B<EQ<F!tG'F!#:30[O4Q<G!#:3/]!#:34_!#:34]O2S<!#`0/<!#`0%!#:0,fO2S<!#_}/<I!#:0<!$U#$<J!sV0J!#`U[!%?Nqn!#G~9!#5HO!#]gC!'jy&!#F_5!#5,%!#]mV;h!#Ex%!#4S&2Q1qO!'h;%!#3m0!#]]78y!}T$!#El%AP!#Ef%!$TD~!$TD$!#ER0AP!|\$i!#Y,4AP!u@+!#3?'!sU%g03VhS<KQ<AO1O1O3eO!%~B%!#3%&<AO4Q!#3C-mfG!+B-1p!&rq%!#3&,Lp+01Tf?f;!#3&5c!{0%M!#3&/MO1S<N!#3&%O!#3&9MQ<N!}a'N!#3&0ZO4Q<O!#Ez,q!#Ez/r!~m&P!#EzCqQ;r!#Ez&r!~m1\O4Q<P!~m0^!~m5`!~m5^O2S<Q!}p0Q!~m4gO2S<R!sK0R!~m=j!vc%S!sV0S!~mQ!~g7!$Ys-!#@=l!}p%8!'uk&2AO2!}x%!#hd'!$YIAn!sS$n!~M1!$YLD!|0-Q8s!tF$Q8t!z4%8sQ8s!~A/!&=uW!s+$!}q`Q1r!{I$v!}o2Q1r!}m3!sQ&<KQ<L!}f3!}L$<L!}d2nfH!%o]2!%n=/!#_9$!s60_!s6-!#|X&!%M/,c!%o]7^!s6+!%v-~!%v-/p!#]v$!tW2]!s6,!%v1&\O!%ooMS<Tp!%]R%<!#4j5!&-]$<U!#4j/UO1S<V!#4j%W!#4j9UQ<V!#4j&V!#4j0[O4Q<W!#4j+<2!#4j-<3!#4j%X!#@YC2Q<!&|m&<3!#4j0]O4Q<X!#4j/_!#4j4a!#4j4_O2S<Y!#3m/YO1S<Z!#4m1hO2S<[!sN0[!#4m<k!vf%\!sV0\O1S<]!#4p~!#4pb!&KH2QO2S<^O3S<_!#z/6<Q2!,ZO,S<`!#5MW<_!#5M^!&L9$!tw$aQ<`!#5W0<a!#5W~!#5WK!'V|$u!#5W3R!#5W4R!#5W&T!#5W2HQ1RQ<TO4g03XTS<b!#tN%ofI!#tN%!&?y$f5f`Q3t!s^+I!&@8&Q!sY'20fJ!sY'98Q99f6fb!sY/J!s=%!#6j021fKQ2_Q92fsfCf?!#3D%;t!#32';u!#3&%c!#_j9t!sI$!#?b$u!#3&0^O4Q<c!#3&,Y!#3&/Z!#3&%d!#3&CYQ<!#xS&!}z$!#3&,`O4Q<d!#3&/b!#3&4d!#3&4bO2S<e!~&0e!#@n3kO2S<f!sK0f!#3#<n!#3#$g!sV0g!#@n~!#@nd!~|22^O!wZ$h!~y,2]O1S<i!~eYh!~ed2^O2S<jQ<i!~e2j!~e~!~eL2_!{q$t!~e32_!~e4!sQ%<KQ92!~e3!}:&!~e$ZJ!}T,2fL!&N7&fpfDf@!}V&<5!}V+<6!}V&!&$g9<5!sI$!|J%6!}V1_O4Q<k!#WJ5`O2S<l!#WJ2lO1S<m!}k&n!}kDlQ<m!tG'm!}k1aO4Q<n!}k0c!}k5e!}k5cO2S<!&$#/<oO1S<p!}n2lO2S<!#yb/<q!}n=!%+E$<r!sV0rO!#WMu!}tt!+AP'!#Ve&<^O3!+A[%!#eD+4n!#eD/;Q!}EH!#Vx8!#cn-0Q30!+@8$1Q!#v9$O!+@H%!#cz%!}X1!#W,41r!+WR%S<sp!+W`'!%\A~!%\A'!#W+,lo!u>$R!tZ+t!~''<sO!#W&2loQ<t!}s%!,4~$!}Y+!}u$\BQ!&]$+23fMf}g03]oQ:{Q8~!s:&!vf&9\Q2=Q1!s|%!%07$?!#4t%!#cH$!sJ1AP!sJ+Q8y!sI8Fp!sI-{!sI71B!sH-|!sH&4T!#dc%2!#3g&\!#3g+]!#3g%u!#3g9\!sI$!~F%]!#3g0bO4S<vQ<u!#>B,o!#>B/p!#3U%w!#3UCoQ<p!t5'p!#3U0dO4S<xQ<w!#3X/fO4S<y!#3[2hO4S<z!#3^2fO2S<{O1S<|!~a-!+At$<}!#3a/!y7$~O1S=0!sQ-~!sQ$=1!#3g722!sD%2O1S=3!s\,=!s>&4!#wC]!#w@0!#w5';JQ9IO!#w&J!$-M'<9O4f1Q;vO4S=5!%V^Zp!sTO!#uN@xQ!$En/!#fOB9r!#e6-O6!#s_:6O6S=6!#x:bk!#w;,YO2S=7!tI&S=8!#x=`!$0e$!$G[&S=9!#hlB!w:n8q!w:T!#]{,O6!#wS,!#wQL!#wI$!#w;82!$_c%!'O}$Q7JO2Q!&8'&!&Mu&!&M~-0f2!+St$=:!#w>%!$`I$Of3!&uv$=;!$uM$?f4Q;{O2!sv-!#wH<!#wB<0f0!#7P4A!t/%A!#7P=!sI,!#7P:!sH,!#7P2!%Pk&lofAp,1qf@!#l0$!#x>$8!w,$!#</}!+`3,@!$BE$_]S=<Q8~f0O2Q=<Q:{!%}D1@eg03aF!#;N$O2efEO6O6Q2W!#;v&fMO3g03bnQ!&qq+24fNfzfBO6!,Wr-N!sO$d[!$[E%!,ob73SFR!#Gl%5fO!sq$p+01[fGfCQ3iQ22!s%$OQ1{g03f\S==!z,%f0O3S=>!,j`%Q1{Q8{g03g9S=?!sH/@O2O2i3:2iv!zu$:S=AQ:zQ8}Q!#;9$!#:0$!#9x$!#9h$<|Q<}Q=0Q!#8v'=3Q!#8LQ!#8OJ<8!#8X,JO3S=BO3S=C!#8`'!$1I7hO2S=!sr/!#9:6!#9<,!#8rD!#5`D!#F|:!#4i8=6!#vnI!#Qv$8zO2O3S=EQ!%GF'1!+6p@!s/2!$`s$rO1S=!+:BCS=G!%rK,!%HCX!u5$=7!$C>+!#7-'<=!s|$!$2ed;x!sy'!srB!#9m,!#KiV!#UY$!u7+S=H!sVA!wk%!$ZR1!#9=\i3;4__p!%<{$;!|I7{f0!&I|$OQ2=!$C2'2!yK$Q!x:$2!#92+4!$Ce$2O2f6!s@$!$2&$!#9m%5Q30f3!$2&'!$2#'!#}+$!$2O$Q1Of5!t'%!sA%!$[}8!#9kI!s+$;!#}d%{!$Qq&1{!$aU6!%jx9!&{|@!#5X%!#9`+!#6h&q!#9a&5SEP_F!$3/~!$3/5!vy$!#7S&Q:zO3S=I!#7T/Q!#7O&!sD&JO2O2eQ4|Q22Q=AO2O6!#8P1Q=>p,1!,Bo$Q8|Q!#8'$!#7}&K!#7}~!#7}:!#8$,=C!#7Y7!#89/!#7NA!#Id/!s+$<:f4!$Ad,!$Ap0;vO4!%W6f!#GA$6O2S=L!#3zI!#8\P<=!#8\I;xO3S=MQ4lQ!$A1'!#7I`L!#7I5!#K498O6!#7ac!$BI$!$jf3!vN;!#6jCM!#6j7!#6hW!$AB&!#6f;!#6i%4!#6i'6!#6i&f3O2f4!#6g05!#6g+7!#6g%f5Q!#IB$!}c$;{!#6t%Q<>Q=;!#6A;!$ADC!#6A/|!#6A,;!~m&!#5R/BS!#E<$!#5V1B!#5P~!#5P5I!#4X0!#530KO2O6O?!,OD'p+02!%C$/P!%&eMQO2S=N!%&e&c!%&e-QO!%&e0c!$#q%!%/\AR!x<%R!%/\>lO!%/\0RO2fQO!%'/+=N!%'/5!%#`a24p+022p+021p+020p!%%?0!#r>,!%#`@L!%#`-27!%+>$4!%#`127!%ty3!%,3$H!%,3<!,fm&2Gp+02F!%,3%!-7y&!%,+5R!v7%O2S=OfUfT!%,+5kO!%,+22!,VA%!sH&23O2S=P!%,/525!sO10O2Q=O!s6,1!sC-1oO2S=Qp+02?p+02>p+02=p+02<p+02;p+02:O!zi$9!%,2$28Q3;fQ!+&h-f?!{#&R!{#NS!ux$!z|$e!z|/S!z|2e!z|I!-N6'!z|>o!z|2UO2fT!z|-!tg%TO2!{'7!t@4!-Mq'!t@=20!t@2VO2fU!t@4U!t@6!|Cc8p+026!x|$p!|R'3p!|W+!#d&,!|CAP!|C0;!{N%8!|C3;!|C:L!|C<!#eM$p+02Kp+02J!,VJ&5!|C<V!|C,R!-:,$!|C'=Q!|937!{h17O2S=S!|979!sO14O2Q=R!s6,5O2Q=!u~$Cp+02Bp+02!s^$@p!|@+!|+%=!|+&<Q3;fU!|+00!yO2X!yO%X!yO?3!yO2YO2fX!yO4X!yO7!su7!'-H2ZO2fY!su4Y!su4!zDc<p+02!vh$9p!zS'!%<0$p!%G^$!tl$6!zDDT!zD0?!yO%<!zD3?!zD:P!zD=6!zD'!x3$N!zD'1!zD<Z!zD,T!-9~$!zD+P!zD3;!ys1;!%=]72=!sL18O2S=UQ=T!s9,9O2Q=Sp!#9W'p+02Ep+02Dp!zX+!zD%A!zD&@Q3;fY!zD3!y+36!y+2\O2f[!y+4\!y+6DQ1I!#7L/oO3!'JM'f]!#8UM!#Sm$!#=o$O3S=V!#8X+^O1f0!#8J4!xL$zf9Q9Bg03gV!tS-!%'I%1kQ10Q3[f0Q:}!%&u&Q;_Q3[Q1k!s:$Q1{Q42g03h5S=WQ1W!uO$S=XO2!#vH8!#u$&Q:}Q=XQ;i!vU$!#Gr'~Q!%#S,3wQ1EQ!s}$f0!%#Q'=Yg03hRS=Z!sp$!#uu$O!$CZ528!#t$$[!$CZ-=[O1S=\!#x=$=]!ts9=[Q=\!#w-%=!w~$!#x=+oO4Q=]!$+~420O2S=^!$+~1=^O1S=_!#xO$=`!#xOB=^Q=_!tG'_O!#xO/qO4Q=`!#xL/sO!$+~3uO!$+~-E!|>&S=a!$'~-=aO!$+V:2>!vS%b!sV0bO!$+V9!#yU+29O2S=cO1S=d!s`-!$Uj$=eg03i?S=f!y9'!#M;$!'9#%!yJ%!'4\$EQ=X!vM$!#ME'42!'-&$=h!sG,1W!'5a%=XQ1E!#VrD!'P]O!#TMP9vQ9M!#SmY!&,$$!'0S'Q;Q!#SJ0!sbE!#xX+!&3|H!#Qv1!#Qa$1Q9!'cm%=h!$}S%!w>$!&mb2!#P`1!wT$f5!':[$=gf5f6!$^[/!#P'/i3<!,GT&3pB213<i3=4z!,H@%3=i3>4H!s4'>!sZ$!$}kc!$%0&oO2fpO6O4O6!#6Y%\!#6YM]!#6Y'1o!#H0-]O1Q9B!#G{5!#7}$!#6~-!sN$!#8#+^!tLN!%?_$=i!#8&$1O3S=jf0!#7s90!t>+C!tK,O2!um+!#9H9=V!sQ'!uA3!+1p-!#@FUAp!#M#?!#3y%;!#@FCY!#@F/D!#?Q$A!#@F2D!#@F9U!#@F<;!#4M$kp+02!u$$!,kH&3E!#@I/=i!wM%lfbfa!#@:,U!#@:2@!sN%m!#?\+@O2S=n!#@@6B!sR%o!sR,=O2S=pQ=l!s9,>O2S=q!s6,<O2S=!u2$Lp!#Il'p+02Ip+02Hp+02!,kR$2F!#@S%EQ3;f^!+2z,=sQ!+6yQ!#Hv$!x28p!%^D$!x7$:!x7D!,pI/2!,pI$2!,pI22CQ2nQ=sQ=sQ3!+o#I!&Sk&!+@G&2G!+=C'!+]<12SO2!sV2Q=lO2S=t!+>q'!+Ap9=n!s{'=t!tA6!,A]&O!+Ax-2U!+AA2!sz2U!tw+!+6e3=r!+@U,!s8%k!+B7:=o!+@+/fa!u\4p+02I!tq-!+B=O=qO!+B07!t;%b!t;8J!v-0!+BO?=m!u40Q3E!sx8L!v-2p+02T!v0<p!sz+!,D@52H!v%0O4p!|A>O2Q!'z~$!zS$O3ef!#3_$p!#3=+!~y2p!}W@p!#KE'f^p!#Rt?p!}%6f`Q=if_p!#Ou:p!#WO0Q=jp+020Q8xQ2VQ2=!$,f-^O3S=u!s;$!-|5/!$N&%S=v!sB$!-z7$c!s+$;Q!-zU%!'t^4=w!sj/!$YB%S=x!s9+!'sB&=yO2S=zO2S={O2S=|O2S=}O2S=~O2S>0O2fNQ8xQ=uQ>0f@!u1$ZQ=~f?!s<$vQ=}fB!s<$bQ=|fA!s1$cQ={!'sB$=wQ=zfI!s1$xQ=yfCf!xX-O!'sB~!'sB^f^OJefEf0!#N?$g03iaS>1!#>Q+!,@-'_!$ks$S>2O1S>3!#HT+!s;$4O2Q10!#KL'f0O1!sg3`!sg'5!&jp%y!#O[/!#L/'!tL%>5O!%P'$1Q!sW-;_!sN0>3Q1kO2S>6O1S>7Q>2!#Lx&g03j8S>8!#O2$Q>2O2S>9!#Im$>:!sO%3!%R~&!#L}&!#Oo,!s9,Q1EQ;!#JG%!,ye$!%S'1>7Q>:Q!%QHM;jQ>6Q>:Q!,xI83jU!se&3wQ>8g03k5Q>3Q>9!#QrC=YQ=ZQ>2Q>!+sk&!uo%;O<!#O>+BO<!sI&!s>$!#Q{4:!wm%<!#Q{-><O1S>=!#Q{$>>!#Q{8><Q>!,x}&>=!#Q{0qO4S>?Q>>!#Q~5!tr$@!#Q~1>@O1S>A!#Q~$>B!#Q~B>@Q>!%kE&>A!#Q~0sO4S>CQ>B!#R%/uO4S>D!#R+2wO4S>E!#R/2=O2S>FO1S>G!#Px+>!+Vx$>H!#R58@!sD%IO1S>J!s\-I!s>%K!#R;%=dQ=e!#RA6EfjO2S>LO1S>M!sf-!&^D$>NQ!#R9$!|t2k!|t'O!#RP1!s7%!#R+$W!s7'S>PQ>O!#RX,>O!'b{$!sO%>P!#RU,W!t<6l!t<%O2!zx%kX!'zS$!tH,!s6+!sv%8!s6&S>Q!#Jp%!#Sw&f0!sL,!'_a$!s}$>8!&V}'!#SzA!#{e0!$'Z0=!$'c7!%m/$>R!$<j:F!s+$GQ<7O3S>SQ=B!sP:>S!sY48O3!t/&!sX2>R!$+}3O!$,%5`!%W;33!$P&73Q;vO4!%Gg0!$,;D!#VmP!%UCCk!%HB+=FO2S>T!$+9`!#Vf$!sl+Q9M!$'nF!$@?p>T!uK$m!t^'nO3S>U!uNa>U!#Yr0!$>ye9!$O|1!$S?_!$1L&9Y!$mj%r!s}4!xvE!vC,!$>eX!#[w%i3?4__p!%Z|$?!~A6!#\6$!#9#%f0f!#`N0f2O2Q9!-Nd,f!-\=$Ef3!#4r$f2O2S>V!#5Q-VQ1W!$?,-1W!'bY%!$>V%!#jh0!st%4!st&5O!+0i-!$/[H!#]m%!s+$?!#]s'7!'qP%?!#6m5tO2O1S>!&Jx$2?f7!tY$f7Q>Wf5f6f8f9fG!$/Z/!$/N,3<i3@!#^O&4!s8$@i3A4z!-#W%3Ai3B4H!s4'B!s+$=!s+$>i3C5cstr6!s5$C!s{$!#^jb>4frO6!#>D$!#\w%>3!#E#$3O2g03l:!s:1!'0D$!+2z%Q=jO2Q=iO3eQ!#?>$!#=x$!#=h$!#=X$>GQ!#=3'>JQ!#<a=>MQ>N!&m/~!&m/2!$m=&!|yZ!'lD%!#4L'k!$m\'!&lOH!%'Q%!{81!#{/+!{;&1O!'?k1!&lV,fpO2O1fCO!&lNE!yGg!tl/=iO2eQ!'zp,f`Q!-a=5_Q1!'yZ&!s=-!#Fc+!sE,!|^%!$+U2`!v2$f`!'n6&>X!sm:!#w/,`O2f_!#?>$Y!%zu$>XQ>Yf7f3O4O3fFf>fG!zoT!#og:;O2S>ZO1S>[!#DO,!/<6$>\!{6<!'hy+2Qp!#zW$pB!$]0~2qp!&bE'p!&8`&dp!&8e'!v/`>[Q!ubIH!#Qd%!ub~!ub$!#4>~!uJ$:0Q!'h|22J!#8i$]p!#[=&1!$wVF!}PlO!y^$!t`09!t`%^O2S>_!'i,128!#n&$!sN&S>`O2S>a!sL&!v^~!v^%;Q:<f0Q!vL%0!#4q~!#4q2>^!'g-+>`!s2&!{d}:>Q!'d{%!{d$1n!{d~!{d~!{d1AQ:B!x++I!uM%!{R~!{R3>_!'bn+>a!s2&!uk~!uk%DQ!'`/+2Sp+01m!uk~!uk1!#;]%Wp!#sH$S>b!'S'$2B!'`8-!s<-!'`8&!{?~JQ!']Y%2Np!$G[$pB!{?~!{?W!uDN!'XB'2Mp+01jO!'XE~!'XE32=O2!x&&=!'[$'!ud~!ud,Pp!%lI$!ud~!ud5@!ud+@!ud'p+01X!ui~:QQ!'XV%2Jp!%_G$!ui~!ui$!'XY$i3D2P!~b$3D!s+%i3E4POSTpB013Ei3F3PC!+6r$F!&<=$!'V,'10121!'V,+3Ei3G3PC!s3%G!sSC!s+$D!sL'11!sL3i3H2HS!tb$Hi3I2WM!s2$Ii3J2MU!s2$Ji3K2ST!s2$Ki3L4FRh!u~$3Li3M4SSP1!s4$Mi3N4SSP!vr$3N!uv$}i3O3PA!uk%Oi3P3A!u~&Pi3Q2BY!s2$Qi3R3VAA!s3$Ri3S3dC!sL%Si3T4dCPQ!s4$Ti3U9diet_hul!w?$3UfGf=O6!v8'V3MI!up%V!v8+1!ve;W3WMc!s3$W!sSB3i3X3MU!sS%X!vl=!sS'Y1!w?%Y!sQBEi3Z2!%{{%Zi3[2!%|=%[i3\2!&5j%\i3]2!-XG$3]i3^2x!sb%^O9!xQ,2rO7i3_2NL!v4$_!'_b&!s4$!'_];n0112u01!,d#$f0!%IU%!sP%uODODi3`3sfE!s[$`ODi3a3sf!wn%aO8i3b2NX!s4$!|Q%{i3c3LD!yf%c!/%iP|!/FP+fuQ2lfv!'$eCU!&\y/@O2f|!&\v2@!-vK/R!-Tx9wO!'$G%!-v%&!&b<,v!s@%!'&P$p!,=v$!&q8$p!,]p$!$K=/f|O2O2Q3f!/>u3~!s?%dp+01JQ51Q5!s~$!+yy<!&aH$C!-TE%B!'SP%!&aK,O7S>ceQ>cei3d2L!}d%di3e3LZ!#[~$e!y8$N!s+$M!#31A!z+%R!sLHQ!sLHK!|dC!s+$L!sLHI!sLHJ!}~Ef2MI!s2$f!sR=i3g3FI'!va$gpB012|i3h2XP!s_$hi3i2H!~j%ii3j2Hw!s2$ji3k3Hfl!s3$ki3l3Hi!~,%li3m4PFhi!s4$mi3n4PFlo!s4$ni3o3PL!~>%oi3p3PF!#8W$pi3q3PF!u0%qi3r4PRNG!s4$ri3s4HPFX!s4$si3t3FOK!s3$ti3u3FRM!s3$ui3v3FPC!s3$vi3w3A!sM&wi3x2Hk!s2$x!s+$!uS%H!s+$Oi3y3DI!t;%!-w,$}i3z2F!vY%zi3{2_!'lB$!+Ws$3i3|4digs!sF$!+X%$5!s+$6!s+$!}J%8!s+$9!s+$:!s+$;!s+$<!s+$@!s+$A!s+$B!s+$!u-$2D!s+$!#5=$!#~2$F!s+$!tl$2!u#$!&Q&%J!s+$!uW$2L!s+$!u}$2!{g$2O!s+$!u]$2Qi3}3x2!yL%!+`g$R!s+$S!s+$U!s+$V!s+$W!s+$!w0$2Y!s+$Zi3~2H!vH%~i404fue!xd$40g03l\!#4\%!0[8~!0[8~!0[8NOXeo").
Qed.
End PrintfCore.
End CANSEC1.
