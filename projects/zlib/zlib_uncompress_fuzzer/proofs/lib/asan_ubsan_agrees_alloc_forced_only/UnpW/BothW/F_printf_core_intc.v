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
Ltac2 kr_t_F_printf_core_intc () := KReplay.lz_vm "#$o5I47Corelib4Init9Datatypes3nat00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5BothWDF_printf_core_common6S_HEADI45stdpp9bitvector;definitions2bv00K!u6+7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!w?<6option00I!uQ=Z!sD/!sf24list00I9!x$x6C!wg$<P!wz%model4parg!t`?bool!yb~!ybA7ctx_all!tm=uni!{Q~!{QB4finvC!wsy3Lib4Step8rw_cells!u[~!u[&4BImg5bsegsC56Stdlib6ZArith6BinInt1Z3add!}o>Z03!wS~!wS?8lo!vF&!#4$?7Z_to_b!w}{4Spec6Prelim7zlength!vM@1K!~kA2I!yv}5Cells4cell00K!t6~!t6-5K!#:T?2!sEA!vLC1!u<~!u</1!|-=mul!x_@2!sa<2le!|J~!|J&>!|J+iface7args_okC!u%+5Lists7ListDef5skipn!u%<6to_natI!sd:6Forall!#9V>prod!#7g~!#7g&!un2;fpcall_stmtC!#<]~!#<]08fp_ca!#7s~!#7s'!#5{73sfx!#:O}2FP4frm!#<~~!#<~>3Fok!uT~3Mem8bytes_a!yK~!yK$F_fmt_fp_lib2zb!|N25Logic3and00!#3U=t!s]82eq00!vE~3Mem7mem_!#AS|!vD&5FmtFp7INT_MAX!uc9or!#K/-!#F\72!sFB!#8;=pow!vh~5Frame5munch!|a~!|a?1W!uV~!uV&wmono!#Dd~!#Dd>hi!#Dd%!u]~!u]$3stk!u[~!u[&9F_pop_arg7va_area!tB~!tB&:F_syscalls7got_ssp!tC~!tC59ssp_guard!tE~!tE&6MonadF6implAM!#Jc~5!t8$5mbind!#@0~!#@02conv_in!#AL~!#AL2;!}N&loop!#Ty~!#Ty>POST!~b~6MState2MS!#3o~!#3o$mkR!#:P<b2z!sC=sub!#;R;!#]r&2!y/~mon8PropExec7seg_rom!y#~!y#?9zb_!#Tm$C!v0<!sF&!#B%}Arr;u64s_!t9~!t9,4u64s!ue23Nat3mul!#5A~!#5A$1M!w0<4andb!zu=eqb!#4\~!#4\19conv_tail!#U[=ax!#:&~!#:&/?!#:&$_from_evt!td=ltb!x5~!x5&4munr!tR<4land!sD>not!#JR~!#JR&8ZERO_PAD!v-{LibA5ExecF4evtFI!#nA9?!s<2>Riscv!sE+=machine_state00C!#LQ68eq_ind_rK!#OT:1!s^86!s^%!#7u~!#7u,6v_slti!#es@9bv_signedK!#sEC1!sqAD!#ff%_obligation_!#O/<4lxor!swA;bv_un!tl%!#7-}7ZBridgeA!t:'_lit_!|D$!tC~!tC&:!wk%_b2z!#v3@3Sem5alu64K!sN@5Instr5aluop04!#w/H4sext!zT~!zT/8alu!zV%!~f~5StepF<sf_evtF_step!vTHinstr08K!vTItree02!sSO1!#CrC1C!#4fX:fetch_word!shZ8is_ecallI!vHM!#[-=prod!uD=!v;&DecodeC:d!s-$_any!}%~8!y'$ast8sf_congTK!vHY>!#8r&resul!#p14!#8;$4True01!|e~!|e/5v_!#4_~!#4_+Binr64_!#6&-!tD~!tD'6zr_b2z!#5QM:!w?~!w?/7alu_and!#3fM:!sRN5!sRG;branch_cond02!#IJ<negb!#8`H6bv_!#IZ|!}D81!#;FD2w0!#>p@6bv_add!u,~!u,+<sf_!w=&pc!wkT1!#G+~!#G+$9evtF_done!#T~~!#T~=<!#M<%eq_msK!#p];1C4!#DQ%9micromega;ZifyClasses7rew_iff!#{X<of_nat!smB5mkrel!#He77iff_sym!t034Znat5Nat2Z7inj!tS$!t3A6mkapp!$#V+5!sn$8PeanoNa!#U0+!t7B!sIA9is_nonneg!v1<>pow_po!sN'I!#:><!#t{<:pow!sf+!ul4:ZM!uw,!s_$!yo$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!sI8!st13Op203!spE!#v^=unit!}&8!uR&B!u#&C!xb@CZ!sT$Checker_sound!sXA=!sX0C!xv<4f!wa9!z/;2!vSD5Psatz06!sOK4!v~>3Pol!wnF!sp&2!u>N1!|G@!xbF3!yTI!t6A!{[G5!t7I5!u%E7!#4';8land_0_l!#Y>;!#7V5!#8`+ltb_ge!uBF3!#F:~!#F:,li!#a[<6modulo!sF<9mod_small!t{~!t{'<zb_lxor_sign!#]?~!#]?0addi!uT~4StepD!#Kz'!#]?&!#DY~!#t/'6w0!#M;~!t7,;lit_ad!#NQ~!x$39b_addsext!#K;;3fs!sC>sn!$Ka,!$?p82!#GQ~!#GQ$6acc_in!t7~!#]$%=rng_acc_litZ'!#5wD4!v;C1!#PYM6!sRHmsize04!#MY~!#MY&?sf_install_load!#OB@:bv_extract!$H|=N!#_$L6BvBase@le_!$>a$to_wordI!#Q>C4core00K!sOJ1!#SzH9bvmap_set!wC~!wC0load8_direc!tB~!tB,=sf_addr_ztobv!#pi;trans!#Nh8f_equa!#xU<9add_assoc!uF~!uF+6!uF$1!t9~!t9+7sf_refl!#4R~!#4R$Aeff_fp!y3$_intro!{NE3eff!#Wz~!tj';sf_acc_conv!#W|~!#W|=;land_bound'!$/O~!$/O>nzmask_eq!tO~!tO?6S_INTC".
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

  Hypothesis HS_INTC2 : S_INTC2.

  (* [comment removed for export] *)
  Lemma L_INTC : S_INTC.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_intc ()) [] "#-'+p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000Op,2Stp,2Fpp,1Bp,2BSp,2RBp,4SINKp,5TOPOKp,3OUTp,5OUTFPp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tf0OYg002MS11g0030S12g003NS13Q!s%1g0043S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Rg004XQ!tJ$5DS1<!tA$!t9&=O1S1>Q1;O2S1?Q11Q12Q!t@%@O1S1A!sf%5iS1B!sD'6!sa%CO1pB1!xI$D!xD$g006KS1EQ!s%$g006iS1Fg007IS1GO1Q!sA-9;S1H!s4$FQ1EO1!s-,!sJ%!u7/FQ1CO1S1IQ!s%$g009[!yJ&!y,~!y,|OPS1Jg00;ZS1Kg00<:S1L!{x4!u;'!u1m!u#PfFOJg00>6S1Mg00?_S1NfGg00ALS1Op,1qg00AiS1P!{02Q1<!y8&!s$,S1QO2S1Rg00BG!t:&!v-,g00DGS1SQ1:f9O2f8f7Q!s4$g00DmS1TQ1Ef<O2O2f6!s?+FXS1UO2S1V!s9%f=O2f5f4O<S1WO4Q1MQ1NfHQ!tz%Q!tu0<!s21!{p&XO1S1YO1S1Z!u+'[!s/$2S1\g00G6S1]g00GVS1^g00I>S1_g00JfS1`Q!s%gg00KES1a!tK%b!v`1c!vq1!s$5S1df4O2g00KdS1eQ1^O1O3S1f!v++I!v+8!u{%<Q1=!sl%g!sy/hO2S1iQ1]Q1^Q1_!uKV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,dO1!s$QS1j!sKE!s$~!s$~!s$~!s$~!s$5f4O2Q!#5@,kO4!#Dt%fJfIO2!#5M%Kp,2AP!#4r$g00LDS1l!#9'$Q1Op,2VAg00MlS1mg00NIS1nQ!#B[$ofHO2!s$$1!t5,O4g00NgS1pQ1UfIO2S1qg00OCS1r!#=[2!#@+$!#<f+1q!tY$g00Q<S1s!#B9$QZS1tfJO1!#<i&O3fHO:g00R:S1ug00R[S1vQ!s%,EQ1EO2S1w!s-$!s',S1xg00S;!#H1K!#H'$O8S1yg00U8S1zfcg00VlS1{!#>X$fLO2fIO3O3g00XgS1|fPO1g00ZJS1}p,1FfRO2g00\ES1~Q1NfQfDg00]mS20fEO1O4Q1u!#C}'_[S21Q!vZ%0O2S22g00`6S23f0Q1n!#:/&9O1O1S24O1O2O2i201cpB0120S25fFO3S26g00`RS27!t%$OfFQ!#>f$GO2O2Q1iO3S28!t7$!s=$HO2!t,$ZO1S29O2S2:Q1Dg00`lS2;Q1Nf0O2Q!u7%1fIQ20fLO1O4!#F_$i212m'pB1121S2<!uG&25fKO3S2=Q1q!t8$OfJ!t=&M!tT%n!#<U0!s%;<!#<s,YO1S2>O1S2?O1S2@!{f?S2AO2S2B!u],N!tD,!#@d$2CO2S2D!sH$n!t813!s+1!s>+7!t33E!s51FfLO2S2G!ui&M!tI&P!ui/!t0-!se3HO2S2IQ!xt+ZO2Q1pfZ!sm%!z3%O2S2J!sv$!sM+WO2S2KQ23fW!vvB!yL$!u92LO1S2MO1S2N!s}'2KQ1pfWg00bSS2O!t<1[!tc%[Q!s?%S2Pg00d?S2Q!sa$7Q1H!sa$dYS2RO3!s8$EfXQ1P!w?%3!t2&!sO+e9S2SO3!t0,X!t0%X!t0&!td-23!sX%YS2TQ2C!ud$9O1S2UO2S2V!t^%WfKQ!#JS~!#JSYbOJ!u<$!|`$c!uI$g00f6S2Xg00g]!u#31q!t'&2APO6S2Y!t?$fc!vH$g00iVS2ZQ1N!s=/!#7|%c!#FK@!{e&[O1S2\!xy+2S2]g00k=!vJ&!vFm!v<&O>S2^O4!u4%m=S2_!tz$!u\$Q1R!s@$!#3m%cp,1AQ20!{Y&1!s\'nbS2`!sY$!vw,!uo0g010VS2a!#Hd&!#:k%g012KS2b!#:M0S2c!#Iv'cQ2b!s[+!u%,!sT0dO4!zN'!s$%g014BS2ep,2St!}X%RNGg0162S2f!s<'Q1Eg017ZS2g!#9t%3OUTf`f^f]f\f[fZfYfXO:!sN%9NS2h!sN-!#:$&fzQ!#9n'cO2f`f0O7i224cnt'pB0122O5!uw$;E!#;'7!#:~%!#UX~,1F!{|82APOJS2ig01=AS2jg01>fS2kfw!#?R&RO2S2l!tc,!w}+@KS2mf[O1O2fvfu!sV'!#7V-5O1S2n!{:%o!{/%p!sN1!s%s2[!t<%qO1S2r!#6Q2!s$ES2sO1S2tO2S2uftfsfrfqfpfofnfm!uq,hS2vQ2tf`!#95$SQ1:f`O2S2!vU&!xP$O2S2x!#C9,1Afb!sV-]O2S2y!s3&W!s=+^!s0+\O2flfkfjfifhfgOOff!v[-!#<s-!#3I-!#;^-[O1S2z!uV1{O1S2|!s:-2S2}feg01AES2~Q1;O1S30fdg01AgS31Q1NO1O7O7fL!#5y%e!#8D%XQ!#5Q&f!~I%!#5L,f!~[/fQ2]Q!#3h%Q!#3c$f!#3c6f!#3c6Q2`!sT$!#3^8fQ2aQ!#34,fQ2bQ!~n5!t~2g!t~4g!s{/g!t~5g!t~7g!t~;g!t~<g!t~2g!t~7Q!#4g2Q!#4b/Q!#4]0dfbfaf`f_!#4e$O:!sI$!#4X7~!#4X+gO2fdf0O7!#4P'gQ2iQ2jQ2kf{Q!~Q5Q2mf_!~L$zfyQ2pQ2ufxfwfvf!|7+!sO'!|&$d!{R-dO2S32Q!{u3f!sI-a!s0+[O2S33!s3&bO2Q2w!}8'flfkOOfjQ2}fiQ30fhQ!z_/0!xR/i!xR4j!wO/j!xR5j!xR7j!xR;j!xR<j!xR2j!xR9!tj0k!sg/k!tj5k!tj7k!tj;k!tj<k!tj2k!tj5!z<Qhfffefdfc!zD%!z<>p+01C!z?,kO2fh!z?0k!z?+p+01@!zB:c!zB$~f}!zB&|f{fzfy!zJ'!zB0h!yw-hO2S34!zB4j!sI-e!s0+_!s0+fO2Q32!#8Y-OOfnQ2}fmQ30fl!z?3!xA,m!w>/n!xA5n!xA7n!xA;n!xA<n!xA2n!xA7!sS'o!tV5o!tV7o!tV;o!tV<o!tV2o!tV3!yoQl!#;?&!yw%!yoBG!yo,oO2fl!yo0o!yo0D!yo:gO1O2!zc$p+01B!yu%p+01A!zM$f~f}!z''!y{0l!yX-lO2S35!y{4n!sI-i!s0+c!s0+jO2Q34!#6M-OOfrQ2}fqQ30fp!y{2!v~%q!x95r!x97r!x9;r!x9<r!x92r!x95!tA's!tA7s!tA;s!tA<s!tA2s!tA1!yRQp!#8{&!yZ%!yRBK!yR,sO2fp!yR0s!yR0H!yR:k!yR'Gp+01F!yR,E!z0$!yl,!yf1!y^0p!y;-pO2S36!y^4r!sI-m!s0+g!s0+nO2Q35!#5i-OOfvQ2}fuQ30ft!#4[2!x0$u!x07v!x0;v!x0<v!x02v!x03!t&'w!t&;w!t&<w!t&2w!t&/!y2Qt!#II-fl!y2BO!y2,wO2ft!y20w!y20L!y2:o!y2'Kp+01J!y2,I!yh$!yL,!yF7!y80t!xm-tO2S37!y84v!sI-q!s0+k!s0+rO2Q36p!#5+3OOfzQ2}fyQ30fx!#3v2!w}$y!w};z!w}<z!w}2z!w}1!sd${!sd<{!sd2{!sd,!xaQx!#E{-fp!xaBS!xa,{O2fx!xa0{!xa0P!xa:s!xa'Op+01N!xa,Mp+01Lp!x{+p!xu6!xa0x!x>-xO2S38!xa4z!sI-u!s0+o!s0+vO2Q37p!#4;?OOf~Q2}f}Q30f|!#3,2`f}!wk<~!wk2~!wk/!sK&!t1$!sN1!s9&!sQ%!x<Q|!#Cu-ft!x<BW!x<+!u_%2f|!x?/!tV&!xB-T!xB:w!xB'Sp+01R!xB,Qp+01!#33$p+0!uQ%!xV3!xB0|!ww-|O2S39!xB4~!sI-yO2S3:!s3&s!s=+zO2S3;Q38p!#3Q?O!tc$CQ2}p+01BQ30p+01A!#?86!sG%!wm4C!wm'g01CV!~\'Q27Q10g01EWS3<Q1C!~x/2S3=Q3<!#j9-3>O3S3?g01F7!y^+!sl&!sQ$Cg01GbS3@!sD,O2S3Ag01IFQ1c!sK$;!sC+2S3BO2S3CO3S3Dp,8HS_INTC!wi$[p+01ZO2!$8yI!s%4?Q1AQ!$8-%!zB&!$7[%!$7w-!s:'!$7oA!$7g%Q1JQ1!#iv~!#iv[EOJ!}s&FQ1RQ!$3P,GQ1\Q!$0Z,HQ1iQ!#zP-I!#tR$!sC$J!#zP,Q!#zK2Q1mQ1o!#u?$!#z92!#ms%!sp$!#z+JQ1s!v{$tfI!#yz/GO:Q1uQ1xQ1yQ1zp+02M!#7v+KO2fHO3O3Q1|fOO1Q!#x[%QO!#vE&PfDQ!#xQ'26Q28Q2:Q2<Q!#v/$2BQ2DQ2GQ!#rk-YO2Q1pfYQ!#r]2VO2S3EQ23fVQ!#qz+3EQ1pfVQ2OO2S3F!sW,!#q=$fVO2Q!s=%PQ2W!#5rB1Hg01I]!s9'O2S3Gg01KAS3Hg01K_S3IfXQ1UO2S3JQ3IfY!s3$O2g01L<S3K!#6Z-]!#ik%W!wf$EO1O8Q!sH6g01N1S3LfYQ1O!#vI%VO2Q!$@k$3JQ1n!uB$Q1Un010!s#$20000O2O2fWfVO8!s>1!#7i>2b!x/,`O2f]!#=#/`!#]L+u!#7`/!#>-$!#U{%!#Cw,fkfj!#75/]!w_%y!#7'3_!#7',Z!s0+UO2Q!#]5'YO2!#Q[/Ofc!sj'n!#en22{O1S3MO1S3N!#ef'3!xs$PfbQ30fa!#7<-!#}[$!s+~!s+l2000i233padpB1123i244digs!s4$4i254j128!s4$5i263ahi!s3$6i273plp!s3$7i282za!s2$8i293s2!sg%9i2:4PFXA!s4$:i2;2B!s2%;i2<4body!s4$<i2=6prefix!s6$=i2>4arg!t:%>i2?1!t8%?i2@1w!s1$@i2A2fl!s2$Ai2B4ar!u,&B!s+$0i2C1k!s1$Ci2D2i4!s2$Di2E2st!s2$Ei2F1m!s1$Fi2G2fc!s2$Gi2H2F!sI%Hi2I3x31!s3$Ii2J3x30!s3$Ji2K3x29!s3$Ki2L3x!vG&Li2M3x27!s3$Mi2N3x26!s3$Ni2O3x1!s@%Oi2P3x1!s@%Pi2Q3x15!s3$Qi2R3x1!u#%Ri2S3x13!s3$Si2T3x12!s3$Ti2U3x1!tj%Ui2V3x1!tj%Vi2W2x!t5%Wi2X2x!t4%Xi2Y2x!t3%Yi2Z2x!sc%!~t$N!#4[AQ3GQ3Hf}g01PGS3Qf~!#4<+Pd!#4t-R!sT+Q3If|!#4p%SQ3I!sZ&S3TO2!#4L0!#@=$1HQ1E!t1$RKS3Up+01Ag01RiS3Vg01SGS3W!#CS&Ai2[2xpn0112[!#4<&S3Xp!#M3%{!#5_:!t9%!sO&Q3Lf~!#5a+z!#5a+S!#5a@{fz!#5a2!s401!#5o>1]!#FZ/F!#]T%!#5u+S3Y!#F`$F!#F`/Z!#F`9}!v3'Yp+01X!#F`+Wp+01Vp+01!vk$!ur$!#G+$p!#F~'!#6Q-!tU$!#6;+!s5&S3Z!#6a2p+01E!sO1@O2S3[Q!#Fo&p+01AO2S3\!#6p%~O2S3]p!#H<?!#Fr$I!#Fr%H!#Fr%G!#6\+S3^Q!$/<-}Q!$/7,~!$/78}Q!$/20~!#>4$~Q2t!#@c$g01U4S3_Q1N!$#U'V[S3`!#=YD!{N%!uu$Q3!vn$A!{}&Q!{n0TQ3I!sD,S3a!{g7!sw$!#It$@Q!{e%CQ3VQ!{[,C!{U3bp!#Ou'f}!{X?EQ!sR&Q3L!tW&!{['|!{[,T!{[A}f|!{[^_!{[0H!uH%E!#O:2HQ2i!$&f$\3ms!$&e$\!{i,[!{i:~!vA'Zp+01Y!{i,!~F$!{nB!{i3D!{@1DO2S3c!{i7F!xX%\Q3;!sU,BO2S3dQ3[p!#Pm?!{R%J!{R&I!{R&H!#?0,4fU!{+,~!{P-p!y8$!{S7!s@%!sP1A!sP,Q!{K-Q!{FQB!{F&C!{F8a!{F&!sD,!z?3G!{C,B!{C&E!{C1E!{C3ep!#XD/@!{F?GQ!sU&!{F&C!{F,~!{F,a!{F@!t3$f~!{I^a!{I0J!#h$%!{I3J!{I&!{B3]!{B9p+01A!vC'\p!{k%!{E'!{U%p!{O@!{E3F!{E1FO2S3f!{E7H!x9%ZQ39Q3cQ3dp!#910p!{B1!{8%L!{8&K!{8&J!{8/S3gf0!zi,B!zi$g01WbS3hQ1HQ2!yl$!zz+E!zzdf2!zw&G!zw8I!t4&UO2S3i!s6&!sQ%S3j!{/7K!#@5%2!{+&I!{+1I!{+3!#n=$p!#[$&D!{+?KQ!sU&!{+&G!{++p!#<y$!{/'i!{/>S3l!tY%!|I%!{5^e!{50N!#j'%!#@5-m!{8%N!{8:a!#7T91!vL'`p+01_!{5,^p+01]p!{O+p!{I6!{53JO2O2S3n!{8,JO2S3o!{87L!sR%p!sR,GO2S3qQ!#@5&p!{]%S3rQ3fp!#9+?!{U%P!{U&O!{U&N!{U1s!#N&&012[!{>,D!{>/hQ!{N,!xL$!{OXQ2RQ3Qf1!{M8iQ3I!sA-!z64p!#bi'f1p!zdD!sT,Q3Lf1Q!z/N0Q!yJZQ2R!#b6$!xb$!yNX3nQ!y+%3pQ!xa%3r!t-%f!|E$!sp$!x^`!uB$?g01X@S3v!wF$!w^&!xN,!wI$S3wO2!#5^$!sF$wO3g01XZS3x!#5\+!xvVf1!#555F!#4}%yQ3I!tV0S3z!x|7Lp!#oH'!sU'p!#5|$!y&=!sZ/3L!t4,!#4m,DO2S3{!#4p&y!#4p?|!#>Q%!s^%!yg2S3}!yj2!#4s>f!#4s/O!t#%L!#4s-~!zO%O!zO:b!zO2!y8$ap+01`!z?,_p!zDE!#4g2K!xx$40!#4$+KO2S41!#4g6M!sR%2Q3rQ3d!sX,IO2S4!#]k%!#3Z'2S44p!#Fu?OOS4!uk$Q!{5&P!{5&O!{5/i2]1b!v,$]Q3hQ1;g01Y6S46Q44g01ZdS47Q12!$[M$48g01[LS49Q48Q1Ug01[oS4:!s4%O2O3S4;O2S4<O2Q1;!{c$;f0!~?,3Q!$J;z!s%/2s!#`O%4=!$GF-!s$1S4>!sC=!sI'?O1S4@!{I$U!$['A!s%~!s%72M!u4C!s$aS4AO2S4BO2!z'%CO3!y<%S4D!y?%!xD/g01\bS4Eg01]@S4FQ1:Q44O2S4GQ!$[z'2rO1S4HO2S4IO2!vs&4!{D$J!t5'KQ!t,&EQ3U!#3i+!yJ$4?!ti$2!~i$7!tP2Q4Ef0Q4AO2Q!u',LQ4CO3i2^1z!u3$^Q3vQ1;Q4CO2Q4Gg01]j!|`+1O6!s}&4K!s^$eQ!{l$!{@$g01__S4M!s6'O6g01aMS4Ng01b5S4O!|>%baS4P!{u$:Q4;O3S4QO3S4Rg01cLS4SQ44Q4;O2!t:,RQ4CQ1;eO3g01e<S4T!#8`N3}Q3~O5S4!~\$!#551!~]BQ49Q1@!}G-!yr%!$Q,1!$ee13Q2!|F4S4V!s95WQ4:Q1@Q4W!~v%Xg01fkQ4O!tE$>!|\'=O1S4YO1S4Z!sW$!s?$!sv$2O3!sQ,2>O1S4[!sI&4[!sD%;O4S4\!sq$5O1S4]Q2jg01gWS4^!v{$!s+?g01hD!$Rq$4_g01i1S4`Q1;!#6;$2Q4_O4Q!s8+ZO2S4a!s;2`O2S4b!s{'_!s?%Q3d!sd&!sQ+,2gpO2S4c!tT1!sW'41!sW&S4d!t',^O2S4e!sR2p+01V!sT+fO4S4gO4S4h!sE,bO2S4i!ul7!sj-X!sj+j!tS&2uO2S4k!tj44!sP+l!uF'Q1VO2S4m!uD:2!v[4\O2S4n!tU6T!t'+oO4S4p!vR$30!x#=!sb-Y!sb+q!u9'!w'$r!t_43!sP+s!wY-t!sT$t!u;92x!sZ+u!tA,]O2S4v!tZ6U!sT+wO4O4S4x!sn'lO2S4y!uA>Q40!sc+z!s9'CO2S4{!t76W!sR+|!w#/aO2S4}!t-93r!sZ+~!sX,[O2S50!t06S!sT'51O4S52O4O4O4p!#_&,!#;N/<Q2|O1S53!~Z+2S5!sU$!#?U5Q3vQ1BQ1AO1S55!tB$AQ4XO2S56!#GR$55g01iSS57Q1NQ2}O2Q56O3dS58!sc$HQ2RO2S59!#H#$g01jUS5:Q4XO1Q2R!sP$;!t5'vg01kUS5<!#nt$5=O1S5>Q4`Q5=g01lAS5?Q!sD$Q4\Q4]O4O2S5@!tX&>g01laS5!tp$1Q5@!t'$Bg01mRS5CQ1;!#3K$o?S5DQ3`Q2j!zv=!s+$51Q50!|%&}!wm4Z!#3<,!#3/9!#DA'LO2S5E!wp+F!x,,_O2S5GQ4|O4S5HO4S5I!sC,cO2S5J!t&1qQ4kQ!~:%m!tD>!#E~,NO2O2S5K!~E+vQ4wO4S5L!{b$5M!}xC!#6E$S5NQ!}c53o!uL+OO4Q!}V,uQ4eQ4f!t1%PQ!|bA!#HT1!#Ui$5Q!t%+R!sN%f0O2S5SQ4jO4Q!#62+sQ4nQ4oO4S5T!t>%U!{h%RQ!{A%Q!{A&P!#Gp,2i2_1tpB012_!#=l$f0O5g020GS5V!#H&&20cS5WQ1V!~B%5XQ!#GM33UQ1U!#@c&@Q4AO2S5YO1S5ZO2S5!}o$\!#Bl&!#Ab%5Z!#AK2!sl$f0O2O2Q!sU+!#A6&5\O2Q!#C+$!sT%5Z!v@%]g022PS5^Q5Zg024FS5_Q5YO1!#@@,!tt/5]!t/+e!sE3!t-&V!t9+4CO2!sU45X!s5&4Ng0260S5`!v<&3S5ag026\S5b!vO'!tS+5aQ5\!#Am$Q!#AhP!#S?+jQ!#Rz8Mp!$=q,!#Rz+F!#Rz>!sZ/!#Rz9EO2S5c!#Rz&j!#Rz>5d!#Qy$!$>%$!$0^N1g!#Ri/P!sn%M!#Ri,5e!#Ri$P!#DZ/S5f!{d&!}u/!|v55RQ4{!|>+!|,%!|&B!#E=<<!#E=6!#O1-!#ER,4YO1O1S5g!s,%hO1S5i!#EL35!%;$3S5k!#E_%5kO2O3S5lg028KS5mQ5`!#E7%!#ER-!si$!#ER/1=O1S5n!sI-i!sI0!sd+4Z!t0%oO4S5pQ4]!#8a+!vtE`!}O,!v|8!#<j2<Q!#<b+S5qO2S5r!wF8!#<e$!#<]'5lO2S5s!#<]&Q!#<X$54O2Q5sO3dS5tQ!#<M&Q5:Q5l!#<H+u!sp$!#<0%Q!#<''!ub$!#<'$v!#<'&Q5!t9$1Q5v!sa$wQ!#;y&Q!#;tI4oQ4n!#9X%i!#8/23c!#;tMMO2S5!#CW'5yQ4b!w'$S5zO4S5{!#;g+dO2S5|!wb1N!#;gS!%/f%!u2&!#:T$S5}!#9A$~!#;dA!#>`%S60Q4rQ4d!#;K1!#=r%O4S61!#;KPM!td-S62Q5SQ4qO4Q!#>O'5O!#=a'63!t1%!z<&SQ!yr%R!yr&Q!#;>-!#;9%5aQ5\f0O5Q!#;4%EQ1UQ!#ia\!#c^$H!#cK$65!#7R9Np!#|['!#7R-G!#7R>!sZ/!#7R9F!#q='65!#7O>66!#xN%!s[%!#7ONh!#7O/Q!sn%N!#7O,67O!#Tn&!#c:1!wu&!y`-!xz562!|8'uO2S68!xZ+!xI%!xFE!#i_$^!#<L/!#8sMm!#4u3S69!t:%!#4V9!#8v9!#8y:!#WM=3!sb4XO1S6:O1S6;!#8i,6<!s3/!#ab=!sI'>!#9A%6>O2O3S6?g0297S6@g029c!#9C5!s{$!#9C,U!sA-<!sA-2Q!tl%A!#8//!s+%!u%/O1S6BQ4:Q6AQ6B!tS%CO4S6D!#9d%!w&'1H!#EE$:US6Eg02;3S6!#Bn%Q1VO3S6GO1S6H!#O96!vu8<Q!%,C0!tb1IO2S6J!ss93MO1S6K!sS,LO2S6M!#l^16Np!#:[E6?O2S6O!#:[2rO2Q6OO3dS6P!#:[/6?!#:['6Q!#:[8!vY$O4O2S6R!#:[-!sa$6!sa%Sg02;`S6TQ!#:]4!}=Em!}29f0!}1;2i2`1y!}6$`S6U!x;%Q6EQ!x1'g02=MS6!x6$WO1g02>2S6XQ1:Q5rQ4PQ6AQ1:Q6CO3O3S6YQ!sB+!wh%4]O2S6ZO3S6[!wN-101Q6Ng02>WS6\Q6HQ5qQ6IQ6LQ4]!z1$CQ3v!vS$IO2!s1'LO2O9O4Q5V!#322!zK'6M!~Oa!s2$5g!z=;O1S6]!}P']!{{%^Q!}K$@H!}0&!#CE'5n!}F8U!s<'!}9&YO1S6_!|x'_!s{%`O4S6a!|x7Q6GQ3P!#C&5!{^/bO2S6c!{^3d!{^H^O2S6e!{^26MO2Q6e!za$f!{^1^!{^,g!{^:a!{^+h!{^0^O1Q6h!sa$iQ6TQ!z?,W!y^&6M!yz-`!yz%j!sB,!yo%k!yo3dQ6\Q6GQ6LQ3OQ6b!yj'`!y_&3OO2S6l!ym'!vL$m!yp&g02A:S6n!yu0!wK-3P!vd:S6og02BfS6p!#<v&RNGQ1EQ!#jP+Q6o!#xX+c!#xX6bp!$$C$pQ2u!s9&!#x[AQ5QQ5EQ2xQ5KQ43Q3ZQ3oQ!#wY$!$7+<!$#e$!uE@qQ3vQ3`Q6o!w{%!s1$Q6qO3ef!v'$c!u&1!t|Hp!$A;Ip+!$j'Cp!$#92!$uP7p!%&X5g02DjS6r!%?/$!t9$!$@D%XQ1]Q1wQ5?!#DS$!$ad'O4!s@5AP!$bu$APQ1oO2!sI7Fp!sI%FpQ!#cR2!%Mo+1!sb81B!#I^$!$cH$!sI%eQ1wO1O3!s$%S6s!$cY$!u7$3S6t!u:$!%2Y'!s>+u!$pQ/PQ2]!%L88!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO!$gP-!s$<S6vO4S6wQ!%,m&!vM$!%$f+S6xQ!%#e&!sA&!$zi1S6y!sH32VAQ!$nL/4S6z!wW2!#AK2<!#:F3!sA/!s/$6:O1!s$CS6{!u}+!#Ah6!#XO7!#;X4<Q2?!t;EO1S6|O2O1S6}!%Rs,6~O4S7!$ry,PQ6|Q2dO4S71O2S72O2S73O2S74O2S75O2S76O2S77O2fYQ6rQ6tQ77fU!s1$uQ76fQ!s1$wQ75fM!s1$xQ74fI!s1$yQ73fE!s1$zQ72fAQ6rQ70Q71f=f<!#AK$!s$,!$pV~!$pVY!}l%Je!%7'+g02EES78Q3DQ27Q1Eg02ElS79Q3AO1S7:!$o|$Q79Q3BO1S7;O2S7<O3S7=g02FLS7>Q1!#P2$7Q10O1Q7!#=X$EO1!s?$0g02G!$Ns$EQ79f1!sI$f0O1!$Ny%0f1f0O3g02GN!s1$2!#ff%`i2a1x!s1$aS7?Q3AQ7:!#<G%7:O2Q3CQ7<g02H!t8&!tW&!s%$g02HWQ79!s%&1mg02I7Q1cQ1o!sj&1oO2S7@Q3BQ7;!s~';O2OBO<S7Af:O4S7BQ7=Q78Q3?!u9+Q3=O1S7C!s1$>O1S7DO3S7EQ!v%?7?Q3=Q7!#EQ&7CO2Q3>Q7D!s7'DO2O<S7Ff<O4S7GQ7Eg02IZS7H!$zE%!$L/%7IO1S7J!$[%$!uT$IO!{S$KQ!sQ/HO2S7LO1S7M!sQ-!s7$NO2S7O!sT$!u4$P!sG'DO2S7Q!s?$!xZ$R!s?'!xc$S!s?$!uq$T!s?'CO2S7U!s?$!yE$V!s?':O2S7Wg02J?S7X!%d]&<Q!&$T$S7YO2S7ZQ23Q1UQ2!sm$[!sb'YO2!s?'TQ2C!s7$S7\O2!$lB-S7]!sV&!sd%^g02JgS7_g02KCS7`!s`%f1!yc$000i2b2Ha!yd$bS7aQ7^Q7_!tA'!t'/!sF$bQ!u+%2UO2S7cQ!tl+2U!tl,V!ta3d!s|&!tL%2U!tL,!tF'e!tF0!sh0!sF$f!zW$eg02KgS7gO1Q1FQ7gO1g02LSS7hQ1Ef!x]$ig02M1S7j!yv$g02MOS7kg02N3S7l!s;'N^S7mQ1KQ1Kg02O=S7ng02O]S7oQ!sL&Q!sG'Q!sB$PAS7p!|O%PlS7q!t_$!u|$rg02QOS7sg02R6S7!#^'$4O2S7uO4g02RYS7vO7S7wQ2~Q1KO1Q7wO8g02S9!t<,nO2S7xg02S[f0f!#N?$HQ2SO2S7y!#Is$g02TMf0f2O2Q2SO3dg02U9!tX%f1O3O4S7zi2c4__ffpB212ci2d8__varmap!s8$di2e5__wit!s5$ei2f4__x1!wP$fS7{!}_$2!$dY%!vq$|!wR-fS7}!#R:$Zp!$fr$i2g7__arith!sx$gi2h8__sat129!s8$hi2i!s8&30!s8$ii2j!s8'1!s8$ji2k!s8'2!s8$ki2l5cstr4!s5$li2m!s5$3!s5$mi2n!s5$!sS%ni2o!s5$!st%oi2p!s5$!t=%pi2q4cstr!s4$qi2r4LZB!sB%ri2s3LU!s3%s!$ye-Q!#5;%GQ7EQ7JQ7KQ7MQ7OQ7PQ7QQ7RQ7SQ7TQ7UQ7VQ7WQ7ZQ7]Q7aQ7bQ7cQ7dQ7eQ!zy&!s%%]Q7gg02UXS7~g02VDS80!yj%Vm!s-%WV!sO$!$CN&g02X7S8!%,t$`Q1aO1O2S82O3Q!s;&aO2S83O3g02X`S8!&#I%7gO1O3!|3-YLS85Q1EQ!|9%2O2S86f1!s5&3O2O4Q!|B&Q7k!{j7Q!|%9Q!{|'YjS8!#8X$uQ!{j&!%w}%2S88O3S89g02ZMQ!sL&!sI%!%oa%2Q!|`&hO2O3O4Q!|?$8:!|?+8:O8Q7xQ7z!{>%!{2%!{%%!zy%i2t4__x!#i$$ti2u4__x!#;x$uS8;!wL,2!%|r&0!{E$8<Q1Of2!tI&!sD,1!vC%=Q1Of3!sD&!{o/!s+$!$xt$uS8>f0p,1qQ79!#9b+QO2O1S8?p+01PfxO!{/%g!{z%!{n%!{b%!{V%!{M%!{D%!{;%!{2%!{%%!zy%!zq%!zj%!ty+p+01C!tH0DO2S8@O1S8AO!&#D$e!sT23{!s?+!{Mo!z8%!z6'Q7i!yk_!y`$s!y0&29!zb%!y-$B!y-,B!y-CS8C!ti$pf0!sk$Q1pf1!s0$!#5,/8Df0Q8?fwO2!wmr1pQ8A!t?$eQ1pQ3{!s2%fifh!wBl7{Q!#7>&Oft!u9t!#5`q!y<2!#4G$86f1g02[4S8E!#r<$4S8F!yV`89!yV-A!yV-G!yV,G!yVC!#3V$S8H!u4'pQ8<!su$!s1$=!s1$!~w5S8If0!}K0R!~m%J!wk%sO3!wkr1p!~<&B!tE0E!tE%KO2S8L!t{$e!sQ/5cO2S8M!s?&!~j~!~joCO2S8N!x=+O!x=,O!~mEP!~m,C!~m+C!~m3Qf0Q8Jfr!~mxK!t?$!wN$5c!s2&!wA~!wAc!w;%FO2!wI$u!w>+R!w>,R!w>ES!|L&2F!&9s$!s0$1!w>3T!#4t&q!#4t~!#4tv!#4ZmH!#4Z,U!w',U!#4ZJV!#4Z0H!#4Z+H!#4Z8W!{T$!w?%p!#4Hv8L!tJ$!{Y$8M!s2&!wW~!wWGg02[RS8X!w\9w!#4>F88!wn&O7S8Y!wp,Y!wpKZ!u3&21!#N3$!#Ek&[O2S8\Q21Q7|Q1p!#Ed&]!x,9^f0Q7Dp+01[fo!x,t!%5O&p!$IU$S8_Q1p!s3$!#Z=$2eQ21Q!s<-!%L|$!#5%~!#5%E!xF\g02\6S8`!}C'!ui$a!xV-b!xV,b!#5MDc!xM,23f0!%Ou%S8d!xK&23f1!s;&!#5`0e!#5`$Wfn!#5`~!#5`c!w_~!w_2!#5w,tO2S8f!#5z'gO7S8h!w],h!w]Ei!}+1!%=b%S8j!}&-!t6&k!w`3l!w`%Vfm!w`t!|z/IO2!|a&I!&G]%!|an!#6'2!#HB$!x&+!wk;!#>fD!$t2+8mQ7sQ8m!wm&!#;FA!sS%!xB'O7!x/;Q!%Y&/!t=/n!s>/!x>%f0!wfu!t62!w_r8iQ!yv'Yfl!yv~01L!yv+L!yvu!~x~!~x68`g02\]S8o!yb$NQ1:O3S8p!#7\,q!~},q!~}Er!#7\2VO2!$$?$!#7Y'!&QQ$8s!~z1t!x&%Sfj!x&sOuO:O5!$GX/!$/N0!$1?$2SQ3PQ!$3Q2p!$]/94eOD!syERQ6JQ!$=+38u!s|@5[g02]@Q5ZO1O6ODi2v3sfE!uC$vOD!s-%Q3wf0O6i2w1H!s8$w!$J1Xw!%-u5D!#kg$8v!$J=9Jp!%<G'!$-R-C!$J=>!sZ/!$J=9B!$J='8v!$J=>8w!$IM$!$/[$!%5KA!$JK>d!$JK/M!s|%J!$JK,8x!$JK$M!%-_9`!$5,0!%5x$!$2t$!%-_+!$2zF!$Pd2I!|1%yQ43!%-R6!%-~$8zQ3fQ3[Q3q!$5Z%!$3e<!$5Z$O!$zS%N!z9&M!z90p!%O|%6!u]$wp+!%Xh$!s5&!#|9$n20!v~%1012!w/&!sF&0O1Q!%MK-!%UQ-p!#oY$!#64%@!%UW'Q!%MU1!sZ3A!sZ+A!sZ&Q!%FF3S!%=`%HQ2S!s+$!sf-E!sf+E!sf+!%>W1!sT-D!sT+D!sT&g02]bS8{!|0$!vh$!#tk%8|Q2RQ!#KI+7!sH%!vC%!%Om$8]!t7%Q8[!sF,2f1!sF&!#x2%8}Q8]!sF,3!#tR$!sF+g02^>!s|%f0!wC+001!{D$!u='`!s+$aS8~!ta&8}pB1!s>$112aS90!#6[$FQ1UQ!$&{$7=Q7Af8O4S91!$#y+7EQ7Ff:O4S92!s3$HQ8@O1S93!vD%Q8AO2S94!#;%&!#:{Pp-0!#:~qg02^^S95!sE7f3O6O7S96!#y3/!#orBx4__p!#w{$xS97!u%&21Q2!x%$S98Q!#w~0!s+$xS99f0!yS&S!yS$!s0$f>!#Pcr!sv&wO4!yK&2RQ3!{a$8|O2O3S9:eQ9:Q!%@]qyQ65!%@@7!%NJ%J!%NJ+S9;p!&&>/!%@M@Q!sU&!%N7%HQ!%?iA9<!s701Q!%?+R!$8j'!#F|$9=p!%?<Z40Q!%>r$!%>\'43Q3qp!%>?B9>p!$\p$!%>?<!u;$!%>:%Q46Q3fQ!%=U>4!vK$G!$u,$9?!%6k+9@!%8p'9A!%8p4Q4E!$sM%3fO2S9BQ4IO2Q!%8H'9CQ!s]&!$2N$Q!#xU%;Q4LQ!t&+!$uW&!t`5F!%8J19DO2Q9BQ5!vy$Fg02_BS9!sQ&!#47$!#4#$93Q!#3lZ!#3iYh!#FeN9!v$$8jQ!#FD19G!#FD&>!#FDs2!$wO,9CQ9D!%;R%3fQ!%/P$M!s1'O6Q4NQ4O!yL$QO3S9HQ4S!s4$!%;'-9HQ9D!$x<W9<!}+;!{ABQ4X!%+C$!$ng3hQ!%5t2jQ!%5N43q!$k1&9I!%0x&Q9=O2S9JQ!%4W3x!$l93!%2%&9@O2Q!%1c$}Q!%0\0!%05<58Q5;Q5B!$q&A5IQ!%+<8~O4Q9JQ!%'W%9KQ30Q!%%:G!vz$_!xB'q!xB$Q9@!$m,-;Q5WQ9=!uO$S9LQ!%%67!#Gy%!}W/H!#39%M!s-&NO1O2O2S9O!%%B1!s[%9?!sN&PO1S9Q!~m,!t33!%%Z%!sm+!#3%0!t[-9Q!t>%R!%%r1!s>'SQ5^Q9QQ5_Q9PO!%%h8!sq'S!tB%R!%%m;9=!t4+9@!#EX%!sU/9L!s5&4NQ5`!vn&3S9TQ5b!v|'!|M,TQ9R!%%cdIp!$U2$UO2S9U!%%p7!#<R%K!#<R-Vp+!&FK-!%%}@Q!sU&!#<R%IQ!%%AA!%$\8!{4&!zw%!{R&!$|c<!#8[-9M!#8Q,W!$|{;!%$y:5lQ!$~71!tRJ9O!t:=!$}m;5tQ5uQ!$|IC5{Q!$zr8s!~E&!$z8$9XQ30Q!$xAN!z:,WO3Q9O!~E'!#KL$9NQ2RQ8~Q90f0!}{&I!}K&YQ4!#=C%g02`l!$$9%I!%O4$9ZQ2VO2S9[!zA$pQ4If0!tC&^S9\!~F&9ZQ9\!#JB/;O4S9]!#JB2=O4S9^!#JB%!$%j'GO2S9_O1S9`!#JO%79Q9_!xg%a!sQ0!tb$bO1S9c!sQ-b!sQ%d!#>3<XQ2CQ4HO2S9e!$G,+4H!$G,'4IO!$G,09f!$G,/4H!$G,39g!$G,/!sh0!sF$h!#LAs!#K]-!#f]?!#`#'2Q2rO1O3S9iQ7s!$=d&uQ9iO3S9j!#`@&!#v>Fx!u,&98!xw%Q1Of1!y=&k!#v$5x!#LJ'X!#LJ'XfC!#LJBi2y!$E1&!sP%yi2z!s8'!$='$!tv%!#e_N9[g02aLQ!{6$Q!zW%!zG%9`Q9aQ9cQ!yU>9eQ9fQ9gQ!xA=!#Dnd!#lqVrQ7sQ!x4+!sSA9jQ8`Q!#e{,!xcC!yY$j!#X:'Q9k!|<%9k!#ed%!x`/!#F@$XfC!#F@Gy!s+$!x5TO3O6!#4l+IO2g02ao!s5%!xBS!x6;9FQ!#H^&VfA!#H^u6!#T;69NO3!#T+bQ3HQ9U!#>Z%K!#>Z%l!#>Z6O!#>Z%M!#>Z-mp!$mT/H!#>Z>OQ!sU&!#>Z%K!#ei/G!#ei'9U!#ei=!~p%!#f\$!%0}Oi!#eX/R!sn%O!#eX+!#?m$R!%AK09n!%:EEwQ4v!%89$!#H[+!%9y3EO2S9o!%:RMNO2S9p!#KJ'qQ4}Q4qO4S9rO!%UO,eO2S9s!sr060Q4kQ5O!#>[$!t4=!#fd,PO!%:O,!%9X'O4S9t!%O2B!%=8$S9uQ4rQ5F!%Nq2!%<W$O4S9v!%:LPN!ta-S9w!sK0!#K$/f0!#Jg$O2Q5NO4Q5|Q4g!#B^+T!#A>%S!#A>%R!#XJ:g02c_Q5rQ47!%%a$O2S9xO2S9yQ!#LR%!#Jv$;O2S9zQ5?!s4%!tb5!%xM%9!%u^$!%+#,9{Q6VO3O1S9|f0Q!%'B/001O4!s{-VQ6NO4S9}!#M4/!x%,Q5qQ4]!t7%~!to&!td/!tL+9|Q9yf!#nk-100O4Q!t$5V!sm?!u;-f0O3O1Q9yQ9~!$~c0!s}8!u#-9!&ih%!t5HQ1!vJ%:0f0!t810!t84vQ9zQ9}O2!t=,!#N;$5rO2!tE&S:1g02eMS:2!tZ+6!tW<:0Q:1!uW;e!s]?!v6=eQ6Vg02gBO6Q6[g02hk!x5+6Q6Yg02jYS:3Q5r!zA&3!tp>9|Q6YQ!%1w2O4S:4Q9}Q9z!#P=29!%eX&!~4/!}N5!|{+9{!|bSQ6?Q!%:%'!t:Km!t24S:5!t5%!%8c$!}q6Q6PQ6QQ6SQ5C!xi$z!%JtKfQ4e!#5?%|!#4223f!#7HMOO2S:6!%I]'i!u=$S:7!#7E-fO2S:8!ui1uQ4k!%IN$!#7EJQ!#7E-!#6Q'O4S:9!#7EB!#:8$S::Q4rQ5y!#7E2!#9J$O4S:;!#7EP!%LQ-S:<!sK%g02lJ!sS$;f0O3O2Q60O4Q9sQ5H!yT,Ug02lg!sM,!xY%!xQ%S!#Q\5!{5$!#QQ&!{62!y?+M!zN:^Q!%7W'!sR'!#3o%!#ZE%!%AD$:=!$&p6S:>!z><fQ6gQ!%5w$!#Tf4!w^/!vx5:<Q4m!v94S:?!v<$!#Du$!v/=`!u736VO3Q6jQ!%6p3:>Q6\Q:=!%6p56lQ!%6Z-mD!#:{&0O2S:@g02meS:A!w/%O1!#4+&0!zY/!'WN32q!%$D,:BO2S:CO2S:DQ1cO4S:EQ1eQ:@O1S:Fg02o!x6&!%+8$2v!'Y2'O2Q:C!$zN$p,6RG_stkQ7@Q7y!#V+/<O4!#V%2>O4!s0$!$4~$!#UY,JO2S:GO1S:H!#UY+!s7%IO2S:J!$P0~!$P0L7uQ7sg031>S:KQ1EQ88!$<a&!%Ho35h!%+T/:L!$ju,!#P/`u!#UK+!tN+:!%K3$:M!$>$H!sc$:M!u3'oO2O3!#VI/!uU,uO3!u-+!#VSI!#L0'pf0Q2vf1Q!ut$!&pz%f1!$l\$!z@%N!$Rw$1OQ:N!tW$!#W$$2v!$%W$!s$%!$N/4!$lZ$!%,6%2LO!#|Ks:g031aQ:@Q!|u,O2O6Q1u!s;1Q1]!s7$EQ:FO3!#g$]I!{o$!#OI$:O!s6&L!s6&P!#OY6P!#OY%N!#OY,:Qp!%>4/I!#OY>PQ!sU&!#OY%L!#OY/H!#OY':O!#OYC!#}{$!#OYOj!#OY/S!sn%P!#OY2S!#hH0!#7+%Q6cp!#7,6!%Kz<!%8Z1!%7]7!sM/ZO1S:R!}x/SO!%7a2:T!s95!%Ky$@Q:!&;v$:Vg032Bg032nQ2S!%W&5!sk$!sQ$W!sD&2C!sD-SO!%W,'48!s8$RO1S:XQ!&=,$:X!sb%YO5S:Z!#Ca/!#;+D!#@\-!&=MU3Q!&<RDO!v3$[O2S:\O2S:]!#?Z8!tT-!wH'!&wO+O2S:^!x]8O7S:_!%NH/:VO2S:`!%NH2cO2Q:`O3d!%NE/:V!%NE&!%NB8!vo$O4O2S:a!%NB-!s^$:aO3dg033ZQ!&J`+!tl%!%N%$2lQ!&8z':YO3O3S:bQ1cQ1Ig035NQ1:g0367!s-&Uf0O1O4i2{2bs!{T${Q:\!#@L%1vg037US:cQ1DO2Q5?Q!s1$g038>g038g!yF$;Q:Wf!#EH=!s+%|Q5G!#F'$9sQ!#|,$!#GsBP!#F_+5J!x1$!#Gm-gO2S:d!yu1:Q4k!#Vo$!#GmJR!#Gm/!#Fy&O4S:e!#GmB!#JP$S:fQ4rQ9q!#Gm2!#Ir&gO4S:h!#GpP!#Yr-S:iQ4mQ9uO4Q:8Q5z!to%!#4W$V!%Sh&cQ6Z!#G]$UQ30O5S:j!z{$O4!#DQ%a!#Ef%:_O2S:kg039W!%Cn%SQ1R!%ET+9oO!%Ha,+01D!s62C!s6-!u/&7N!'1Y$!sL-B!sL51!'}14!s2m4!%f%C!s$B!u7/Q:\O1S:l!%Kr-nla!uY/!+Ez$!uZ3!'p/$2!ur?!#8D1!s2-2o!tkI1V!s4+6}!%JU<!vk[!+&l@!s$4!ti043!xu2A!s6,_Q1dp!$Gp&!%OID!s$%Q1jQ:\Q:bfzQ!&7$%^O1!|D$^Q:lO2O2g03;KQ:bQ:!&l'$RQ79Q1jO1!sA$==S:m!~{$b!#[N+1RQ:XO2S:nO2S:oQ:DQ!sK5!#[s$2lO2!#;7$2Q:oQ:3Q2lQ48Q:YO3Q:2!sq'O6g03=!#z{$!~,&O1Q:n!#M,'OQ1Q!sn&S:pQ8{Q1EQ:pQ:ng03>8!sK%!sH$3O4O6O6S:qg03>[!s@$:BQ1QQ1j!%F]%:BO2O5O5O:g03@FQ:kO1O;g03B2!#DT/:!uG$;g03CfQ:jO1i2|1v!~n$|g03D!#Da&:bQ:DQ1cQ:qf0O6Q1;Q5V!sM%O6!$1X+5xQ!#<?$rQ!$1X5p+01NQ!#<e$sO2S:t!$1;0p+01MQ!$1&3f0!sZ$O2Q!sW+!$0}2!s`%!sL%S:u!$/l'5xO2S:v!$<~%MQ!$<y$M!#Ox/=!#Ox4?!#Ox$!#r5%!#Ox,KO2S:wO1S:x!#Ox,!s7$yO2S:z!$=c~!$=c,b!$=cMQ1EQ8d!$=`1!%BI%!$|;tO2!$4q6:v!x1+u!$4l5:v!wv&:\!#:v%!sM/:r!s5&!$,P$!yz%3S:{Q5b!z0'!tA+:{Q:u!$4d`9l!#LU%M!#LU%|!#LU6Q!z5&O!#LU-!$V|$p!#LZ&J!#LU>QQ!sU&!#LU%M!#LU/I!#u0+l!#LUC!$5~$!#LUOk!#LU/T!sn%Q!#LU2T!$5w6!#A/-!#@F4:iQ:]!#?s/S:~!#Gx&VQ!#GY$U!#GY%T!#M8A<!#;Q0!s8+<!sA4!s5$!&7U$!s$%S;0!#:$2S;1!s952!#M0%;2O2O3S;3Q!&7J-29!#Lc+!sd$!%re+!sA0!#sU$3Q5oO4S;4!#L`0!#DW9!#DF$!#Cn1:t!#gs,tQ:gO4Q4yQ!va/!%lV$!va4!%r[1;3O2S;5!#K91:^O2Q;5!#K92;3!#K9@!uH$O4O2S;6!#K9-!s^$;6!su$!&6gRjQ4b!#G|$:8!$Dk$!#IfCQ!#If,|!yz$!#If-hO2S;7!w%4k!#i8$!#IfJS!#If/!#Hr$O!&UwD!#L&%S;8!xC05S!x;-!s<&u!#Ks-!#IkN!#l@/:]Q::O4Q:dQ9r!#Qj+W!y5&V!y5&U!$<p<pQ:\O3Q:t!#jE%g03F<p!#=:%!#;i/>O4S;9!#;l2@O4S;:Q7EQ:HQ:J!#;o/LO2S;;O1S;<!#;o+;;O1O2S;=!$/QT7Q99f0Q23p!',|$!&~q%[fr!#_JrQ!u_%!uO/;<Q!u&V!$|8B!$6-E!#dt%[!%7\'!${B;!w&%:[!$zxt!'qy%!t-%s!#dF$:sp!$&K&!$B5%!#;R,1nQ2L!#6Z$>O2S;?Q!&<}\:|!#<y%O!$%V%!#<54S!tJ&Q!#<v,;@p+!%yj-L!#<v>SQ!sU&!#<v%O!#<v/KO2S;A!#bP&|!#<yC!'<1%!#<yNm!#<y/V!$e1&!#<y1V!$3'0;B!#6aE!$1v$_!#3+$!&be$!#6aBRO2S;C!#3k&9sQ::!#6d0iO2!si0;8Q4k!#X+$!#6aJTO2O2S;D!#ZZ3O4S;E!#YLB!#9'$S;F!#6g/68!#6g7!#8t$S;G!#6jRR!tr%H!#6m-fO4Q;7Q:7O4S;I!#6p&X!#6p%W!#6p%V!$2J3^Q3x!|3/:[O2S;JQ!%3//p!#Zt&!sY%f0Q;?g03H?!sZ%!#75-?!#Kx4A!#Kx$:xQ:z!#7//MO2S;KO1!#7+,KO1O2!%,VTcQ!%90&\fsO2S;L!#3oq2S;MO6!#3t+;?!#3t$;!uy%!~]$!&1C-!{i/!yM;!y<2!xY/!wT%PQ!#4T$NO2S;O!#BZ/!yK'!xYHS;PQ!&2L3!#5+:P!#5+%N!#5+;R!tm+!#5+,Qp+!&/k-K!#5+>RQ!sU&!#5+%N!#5+/JO2S;R!#5+&P!#5+C!'Rc%!#5+Nl!#5+/U!sn%R!#5+2UQ2iQ;P!$o4+i!$o40!$n|$hp+01g!&5`%:\p+01ep+0!#[t$cp!&3~'p!'7#+;HQ;CQ2xQ;DQ:6Q43Q;OQ9pp!$o]?!%#+$!xT@SQ!&5`$;PO!&5`&;PQ;SO3ef!zf$i!u&1!t|Hp!&5~gQ;!y,$!y7,!&5w2p+!++KCp+01AQ!&5e-V!%$T%XQ!&3i,VO3S;TQ!&3i3!s>$UQ!&/8-VQ2]Q6vO4S;VQ!&0[-V!&0[,;WQ!&09-V!&0[4;X!sH3!&0[5;Y!tI26{Q6~O4S;Z!s<0!&-3%;[O2S;\O2S;]O2S;^O2S;_O2S;`O2S;aO2f_Q6rQ;TQ;af[!s1$UQ;`fW!s1$VQ;_fS!s1$WQ;^fO!s1$XQ;]fK!s1$YQ;\fG!s1$ZQ;[fCfB!#;+$!s$,!&-3~!&-3]VOJe!+?B,!#9s-@O4S;b!#9v2BO4S;cQ7E!#GS&!#9y,NO2S;dO1S;e!#9|,d!#5&$f!#:#S!%ha,!|L$F!#]Yr!+PP-Q!ua%!uQ/;eQ!u+V8;Q!%r&7WO2O1S;g!w<$f~!%r&~1IQ:IO!%qm6IQ;R!s?+!uhlCQ8Df0Q;gf}O!%csu:I!%ob+;R!%ob%ofn!u7l!z#-Ufz!u9t!w-lHQ!%m%3X!yl%h!u2%yO!%m%{HQ:yO2S;i!%lo2HQ;AO2S;j!s?&!udlPQ8Qf0Q;hfx!ylxy!%ja+;A!s2&!u3lSQ!%hV&U!%x_u!tulVQ8W!w&$!tx%v!yVw;i!%f7+;j!s2&!u8lZQ!%cB,afuO!%cB~TO2S;k!$mX%T!%cB-!s<-!%cB&!uYj!$qO&!&1s%Q7~Q8!s8$!&15%bO2!s7'2Q8!#{p$!&1;8!%{m&!#]5$f!s632!s6'!%|;&2!sA'O4!s2/O4O4!%`0~!&1O+2n!#>y$l!%Zq+!$sq'!tFP!%AN94O6!t^A;lQ8`Q!%f9,!%f6/!$D{H!s+$x!x4,8\Q21f3Q23f2!%gA$;mO!+7_,2O2Q;mO!$xH/!$Di-!$tv,!zT&]!#N1$]!#PX%]Q;>O2f=ftO5!{rr!}lliQ8lQ!#VVr!}a0O!%L1'O!%]1'!u5k1!$vV~!$vV9!%cd$!%|%'Q8g!$v+R!%Vg$f1O2Q!%h_2!#:H$[f!#H0s!tJ1p!#JB$!%rD+!w^r!%d$,_!&&Vu!yu/R!u=+R!u=urQ!%a;&YfpO!%a;wi2}3FLB!s9$}Q;JQ;MO6!s4%!%_?&ODi2~3sfA!s5$~!#lH/!$th$!$^102R!%am:!$p'7!%am2!sy1!%aP$!s_;!to%!#n&Z65Q:O!''t7!#6@%L!#_r-np!#YR/!'+%@Q!sU&!#_r%JQ!''HA!'&cB!%63$!s2%!'&c=!$0-'!$tf+!'nk%!#y=$!'&zReQ3QQ9YQ4AO2!%^7$212w!y/,!wF'HQ2S!%[U%F!$tF&;o!sX,!whX;o!%Sx/8vQ3y!%eS7!wt&H!wt/pp!#^4/!%e`@Q!sU&!wt&FQ!%e#M1Q!%dBQ!#n5%mQ2SO!'yq%!%dOW!%d:'!%c|-9op+!%c|bi302HppB01!sD%!%cy61!ux$!%cy7!sD-2!s/$!s'$O8!xcC!+_G/p!wC'!&qt2O:Q!+?7/3^O7ei312NXpB2131!t5TB!t02fy!+`\A\!#i^/E!x1%B!#i^2E!+@}/Y!+#d9|!xq'!'xf%!xq+!&usF!#tp2B!#mp$d!%j?6!+8V$3]Q38Q3[!sE%f}!tJ%!$9u+!#gf2!yE%H!yE&G!yE&F!yE-7S;qeQ;qei322LU!wJ$2i333LZB!s3$3i344SSP2!yg$4i354SSP1!s4$5!%jaBi363VAA!sS$6!sSE72BY!sR$7!sRE82ST!sR$8!{;Ci394FRhi!sT$9!sTE:2WM!sR$:!sRE;2MU!sR$;!sRE<2MI!sR$<!sR=i3=3FI'!w@$=i3>5H!+Q3$013>i3?2XP!s2$?i3@2Hc!s2$@i3A2Hw!s2$Ai3B3Hfl!s3$Bi3C3Hi4!s3$Ci3D4PF!u|&Di3E4PFlo!s4$Ei3F3PL!xP%Fi3G3PF!xO%Gi3H3PF!u9$3Hi3I4PRNG!s4$Ii3J4HPFX!s4$Ji3K4BLEN!s4$Ki3L4BEND!s4$Li3M4B!s^'Mi3N4BOD!xW%Ni3O3FOK!s3$Oi3P3FR!wC%Pi3Q3FPC!s3$Qi3R3A!sM&Ri3S2Hk!s2$Si3T3A!sL&Ti3U2HS!s2$Ui3V3PA!tP%Vi3W3DI!tO%Wi3X3LOW!s3$Xi3Y2F!w]%Yi3Z2_H!wB$ZpB012!$KA$!#~Q$5!s+$!#6F$!#3/$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$[!s+$?!s+$@!s+$!{y$2B!s+$!y7%!u9$2!t~$2E!s+$F!s+$!u'$2H!s+$!tv$2J!s+$!v&$2L!s+$!vP$2!wB$2O!s+$!y=$2Q!s+$R!s+$!v5$2!|A$2!zq$2!$O4$!u~$2!x4$2Zi3[2H!t:$3[i3\4fue!yb%\g03J@!#6O%!-#h~!-#h~!-#hNOXeo").
Qed.
End PrintfCore.
End CANSEC1.
