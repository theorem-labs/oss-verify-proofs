(* reloc-zl14c affd0064ae22ead876bdf5b1f2fd3933 *)
(* [comment removed for export] *)
(* [comment removed for export] *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import Stdio_kit Stdio_kitI F_syscalls StdioFiles MonadF MonadF2 RtCells Strnlen_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import Printf_zfacts F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_printf_core_intc () := KReplay.lz_vm "#$jbI47Corelib4Init9Datatypes3nat00C:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5AsanWDF_printf_core_common6S_HEADI45stdpp9bitvector;definitions2bv00K!u1+7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!w:<6option00I!uQ=Z!sD/!sf24list00I9!w{s6C!wb$<P!wu%model4parg!t[?bool!yX~!yX<7ctx_all!th=uni!{B~!{B=4finvC!wdt3Lib4Step8rw_cells!uQ~nW4AImg5asegsC56Stdlib6ZArith6BinInt1Z3add!}V>Z03!wD~!wD:8lo!v<&!#3b?7Z_to_b!wnv4Spec6Prelim7zlength!vC@1K!~HA2I!ybx5Cells4cell00K!t1~!t1%5K!#9z?2!sEA!vBC1!u7~!u7&1!{m=mul!xP@2!sa<2le!|1~nW>!|1+iface7args_okC!t|+5Lists7ListDef5skipn!t|<6to_natI!sd:6Forall!#8|>prod!#7:~!ui5;fpcall_stmtC!#;y~!#;y'8fp_ca!#7F~!#5S;3sfx!#9px2FP4frm!#<=~!#<=93Fok!uJy3Mem8bytes_a!y2~F_fmt_fp_lib2zb!|'25Logic3and00!#3,=t!s]82eq00!v;}7mem_!#@[w!v:&5FmtFp7INT_MAX!uY9or!#I{-!#EU72!sFB!#7a=pow!v^y5Frame5munch!|C~!|C:1W!uL~e5wmono!#Cb~!#Cb9hi!#Cb%!uS~3stk!uQ~nW9F_pop_arg7va_area!t=~nW:F_syscalls7got_ssp!t>~!t>09ssp_guard!t@~nW6MonadF6implAM!#IHy5!t3$5mbind!#?-~!#?-,conv_in!#@E~!#@E,;!|~&loop!#S;~!#S;9POST!~5y6MState2MS!#3=~3mkR!#9]<b2z!sC=sub!#:_;!#[s&2!xs|8PropExec7seg_rom!xk~!xk:9zb_!#S/$C!u~<!sF&!#@zxArr;u64s_!t4~!t4$4u64s!u[23Nat3mul!#4g~d1M!vy<4andb!z\=eqb!#4/~!#4/+9conv_tail!#Sp=ax!#9A~!#9A&?!#9A$_from_evt!t_=ltb!w~~ad4munr!tM<4land!sD>not!#I2~tFp8ZERO_PAD!u|vLibA5ExecF4evtFI!#kh9?!s<2>Riscv!sE+=machine_state00C!#K+68eq_ind_rK!#M}:1!s^86!s^%!#7C~!#7C$6v_slti!#c[@9bv_signedK!#pgC1!sqAD!#dN%_obligation_!#M]<4lxor!swA;bv_un!tl%!#6^x7ZBridgeA!t5'_lit_!|0$!t>~ge:!wa%_b2z!#sK@3Sem5alu64K!sN@5Instr5aluop04!#tGH4sext!zE~!zE&8alu!zG%!~MzStepF<sf_evtF_step!vJHinstr08K!vJItree02!sSO1!#C#C1C!#4MX:fetch_word!shZ8is_ecallI!vHM!#YH=prod!uD=!v;&DecodeC:d!s-$_any!|ry8!x~$ast8sf_congTK!vCY>!#8T&resul!#mg4!#7u$4True01!|V~!|V&5v_!#4F~ridgeBinr64_!#5d-!t?~dge6zr_b2z!#53M:!w0~!w0&7alu_and!#3MM:!sRN5!sRG;branch_cond02!#HW<negb!#8=H6bv_!#Hgw!}'81!#:vD2w0!#>>@6bv_add!u$~Fast<sf_!w3&pc!waT1!#FC~F9evtF_done!#Sh~!#Sh8<!#L?%eq_msK!#n@;1C4!#Ch%9micromega;ZifyClasses7rew_iff!#xp<of_nat!smB5mkrel!#Gw77iff_sym!t034Znat5Nat2Z7inj!tS$!t3A6mkapp!#|i+5!sn$8PeanoNa!#S|+!t7B!sIA9is_nonneg!v1<>pow_po!sN'I!#9n<!#r^<:pow!sf+!ul4:ZM!uw,!s_$!yj$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!sI8!st13Op203!spE!#tK=unit!}&8!uR&B!u#&C!xb@CZ!sT$Checker_sound!sXA=!sX0C!xv<4f!wa9!z/;2!vSD5Psatz06!sOK4!v~>3Pol!wnF!sp&2!u>N1!|G@!xbF3!yTI!t6A!{[G5!t7I5!u%E7!#4';8land_0_l!#XP;!#7V5!#8`+ltb_ge!uBF3!#Et~!#Et$li!#`Y<6modulo!sF<9mod_small!tv~dge<zb_lxor_sign!#\G~!#\G'addi!uJy4StepD!#KH'!#\B&!#D6{!#rI%6w0!#L\|!t2&;lit_ad!#Mmy!wl39b_addsext!#J\;3fs!sC>sn!$H8,!$<e82!#F|~F6acc_in!t2{StepF=rng_acc_litZ'!#5JD4!v1C1!#OpM6!sRHmsize04!#Lu~ast?sf_install_load!#NY@:bv_extract!$E]=N!#]yL6BvBase@le_!$;e$to_wordI!#PUC4core00K!sOJ1!#S4H9bvmap_set!w>~!w>'load8_direc!t=~!t=$=sf_addr_ztobv!#o?;trans!#N+8f_equa!#vo<9add_assoc!uA~Fast6!uA$1!t4~Fast7sf_refl!#44~FAeff_fp!xw$_intro!{5E3eff!#V}|!te$;sf_acc_conv!#W#~!#W#8;land_bound'!$,7~!$,79nzmask_eq!tJ~!tJ:6S_INTC".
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
  Hypothesis HA : (A + zlength fmt <= 835584)%Z.          (* [comment removed for export] *)
  (* [comment removed for export] *)
  Hypothesis SEP_F : ((860216 <= Fp /\ Fp + 232 <= 887160) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((6798208 <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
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
        [ match goal with H : rw_cells _ _ 855624 _ |- _ => exact H end
        | match goal with H : rw_cells _ _ 6798200 _ |- _ => exact H end ]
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
    let st' := fresh "st" in intros [] st'; post_call asegs m;
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    ienter;
    try (lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
  Ltac fix_rsegs := cbv delta [asegs asegs] in *; fold asegs in *.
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
    ltac2:(KReplay.run1z (kr_t_F_printf_core_intc ()) [] "#-'Lp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000Op,2Stp,2Fpp,1Bp,2BSp,2RBp,4SINKp,5TOPOKp,3OUTp,5OUTFPp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tf0OYg002HS11g002kS12g003IS13Q!s%1g003nS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Rg004SQ!tJ$5?S1<!tA$!t9&=O1S1>Q1;O2S1?Q11Q12Q!t@%@O1S1A!sf%5dS1B!sD'6!sa%CO1pB1!xI$D!xD$g006FS1EQ!s%$g006dS1Fg007DS1GO1Q!sA-91S1H!s4$FQ1EO1!s-,!sJ%!u7/FQ1CO1S1IQ!s%$g009Q!yJ&!y,~!y,|OPS1Jg00;KS1Kg00;kS1L!{x4!u;'!u1m!u#PfFOJg00=bS1Mg00?FS1NfGg00@nS1Op,1qg00AKS1P!{02Q1<!y8&!s$,S1QO2S1Rg00Ai!t:&!v-,g00CdS1SQ1:f9O2f8f7Q!s4$g00DJS1TQ1Ef<O2O2f6!s?+F0S1UO2S1V!s9%f=O2f5f4O<S1WO4Q1MQ1NfHQ!tz%Q!tu0<!s21!{p&XO1S1YO1S1Z!u2-2S1[g00FNS1\g00FnS1]g00HQS1^g00J4S1_Q!s%gg00JSS1`!t[%a!v]1b!s5/!s$7S1cf4O2g00K2S1dQ1]O1O3S1e!v%+I!v%8!ux%<Q1=!sl%f!sy/gO2S1hQ1\Q1]Q1^!uKV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,cO1!s$QS1i!sKE!s$~!s$~!s$~!s$~!s$5f4O2Q!#5@,jO4!#Dq%fJfIO2!#5M%Kp,2AP!#4r$g00KRS1k!#9$$Q1Op,2VAg00M5S1lg00MRS1mQ!#BX$nfHO2!s$$1!t5,O4g00N0S1oQ1UfIO2S1pg00NLS1q!#=X2!#@%$!#<c+!sH$APg00P@S1r!#B6$P^S1sfJO1!#<f&O3fHO:g00Q>S1tg00Q_S1uQ!s%,EQ1EO2S1v!s-$!s',S1wg00R?!#H-K!#H$$O8S1xg00T7S1yfcg00UfS1z!#>U$fLO2fIO3O3g00W\S1{fPO1g00Y:S1|p,1FfRO2g00[0S1}Q1NfQfDg00\SS1~fEO1O4Q1t!#Cz'^<S20Q!vZ%0O2S21g00^WS22f0Q1m!#:/&9O1O1S23O1O2O2i201cpB0120S24fFO3S25g00_3S26!t%$OfFQ!#>c$GO2O2Q1hO3S27!t7$!s=$HO2!t,$ZO1S28O2S29Q1Dg00_MS2:Q1Nf0O2Q!u7%1fIQ1~fLO1O4!#F\$i212m'pB1121S2;!uG&24fKO3S2<Q1p!t8$OfJ!t=&M!tT%m!#<U0!s%A!#<s$YO1S2=O1S2>!uz%?!{f=S2@O2S2A!u],N!tD,!#@a$2BO2S2C!sH$m!#A,&<!s/-!#AB-!s>%7!t33D!s51EfLO2S2F!ui&M!tI&P!ui/!t0-!se3GO2S2HQ!xt+ZO2Q1ofZ!sm%!z3%O2S2I!sv$!sM+WO2S2JQ22fW!vvB!yL$!u92KO1S2LO1S2M!s}'2JQ1ofWg00`oS2N!t<1[!tc%[Q!s?%S2Og00bVS2P!sa$6Q1H!sa$c0S2QO3!s8$EfXQ1P!w?%3!t2&!sO,PS2RO3!t0,X!t0%X!t0&!td-22!sX$d0S2SQ2B!ud$9O1S2TO2S2U!t^%VfKQ!#JP~!#JPYbOJ!u<$!|`$c!uI$g00dMS2Wg00eo!u#31q!t'&2APO6S2X!t?$fc!vH$g00gcS2YQ1N!s=/!#7|%c!#FK@!{e&!~N$[!xy+2S2\g00iE!vJ&!vFm!v<&O>S2]O4!u4%k@S2^!tz$!u\$Q1R!s@$!#3m%cp,1AQ1~!{Y&1!s\'l`S2_!sY$!vw,!uo0g00nOS2`!#Hd&!#:k%g010?S2a!#:M0S2b!#Iv'cQ2a!s[+!u%,!sT0cO4!zN'!s$%g0121S2dp,2St!}X%RNGg013\S2e!s<'Q1Eg015?S2f!#9t%3OUTf`f^f]f\f[fZfYfXO:!sN%6nS2g!sN-!#:$&fzQ!#9n'cO2f`f0O7i224cnt'pB0122O5fcg018`!#;'7!#:~%!#UU~,1F!{|82APOJS2hg01:WS2ig01<7S2jfw!#?R&RO2S2k!tc,!w}+=WS2lf[O1O2fvfu!sV'!#7V-5O1S2m!{:%n!{/%o!sN1!s%s2Z!t<%pO1S2q!#6Q2!s$ES2rO1S2sO2S2tftfsfrfqfpfofnfm!uq+>4S2uQ2sf`!#95$SQ1:f`O2S2v!s3%!xP$O2S2w!#C9,1Afb!sV-]O2S2x!s3&W!s=+^!s0+\O2flfkfjfifhfgOOff!v[-!#3@1!s2/!s8+!s/+ZO1S2y!uW%z!uf1{!s/'|!s<+2S2}feg01>QS2~Q1;O1S30fdg01?3S31Q1NO1O7O7fL!#63%e!#8V%WQ!#5c&f!~[%!#5^,f!~m/fQ2\Q!#3z%Q!#3u$f!#3u6f!#3u6Q2_!sT$!#3p8fQ2`Q!#3F,fQ2aQ!#3$4!t~2g!t~4g!s{/g!t~5g!t~7g!t~;g!t~<g!t~2g!t~7Q!#4y2Q!#4t/Q!#4o0dfbfaf`f_!#4w$O:!sI$!#4j7~!#4j+gO2fdf0O7!#4b'gQ2hQ2iQ2jf{Q!~c5Q2lf_!~^$zfyQ2oQ2tfxfwfvfu!|I'!sO'!|<$d!{d-dO2S32Q!|/3f!sI-a!s0+[O2S33!s3&bO2Q2v!}J'flfkOOfjQ2}fiQ30fhQ!z_/!xR0i!xR4j!wO/j!xR5j!xR7j!xR;j!xR<j!xR2j!xR9!tj0k!sg/k!tj5k!tj7k!tj;k!tj<k!tj2k!tj5!z<Qhfffefdfc!zD%!z<>p+01C!z?,kO2fh!z?0k!z?+p+01@!zB:c!zB$~f}!zB&|f{fzfy!zJ'!zB0h!yw-hO2S34!zB4j!sI-e!s0+_!s0+fO2Q32!#8k-OOfnQ2}fmQ30fl!z?3!xA,m!w>/n!xA5n!xA7n!xA;n!xA<n!xA2n!xA7!sS'o!tV5o!tV7o!tV;o!tV<o!tV2o!tV3!yoQl!#;Q&!yw%!yoBG!yo,oO2fl!yo0o!yo0D!yo:gO1O2!zc$p+01B!yu%p+01A!zM$f~f}!z''!y{0l!yX-lO2S35!y{4n!sI-i!s0+c!s0+jO2Q34!#6M-OOfrQ2}fqQ30fp!y{2!v~%q!x95r!x97r!x9;r!x9<r!x92r!x95!tA's!tA7s!tA;s!tA<s!tA2s!tA1!yRQp!#8{&!yZ%!yRBK!yR,sO2fp!yR0s!yR0H!yR:k!yR'Gp+01F!yR,E!z0$!yl,!yf1!y^0p!y;-pO2S36!y^4r!sI-m!s0+g!s0+nO2Q35!#5i-OOfvQ2}fuQ30ft!#4[2!x0$u!x07v!x0;v!x0<v!x02v!x03!t&'w!t&;w!t&<w!t&2w!t&/!y2Qt!#I[-fl!y2BO!y2,wO2ft!y20w!y20L!y2:o!y2'Kp+01J!y2,I!yh$!yL,!yF7!y80t!xm-tO2S37!y84v!sI-q!s0+k!s0+rO2Q36p!#5+3OOfzQ2}fyQ30fx!#3v2!w}$y!w};z!w}<z!w}2z!w}1!sd${!sd<{!sd2{!sd,!xaQx!#E{-fp!xaBS!xa,{O2fx!xa0{!xa0P!xa:s!xa'Op+01N!xa,Mp+01Lp!x{+p!xu6!xa0x!x>-xO2S38!xa4z!sI-u!s0+o!s0+vO2Q37p!#4;?OOf~Q2}f}Q30f|!#3,2_f}!wk<~!wk2~!wk/!sK&!t1$!sN1!s9&!sQ%!x<Q|!#Cu-ft!x<BW!x<+!u_%2f|!x?/!tV&!xB-T!xB:w!xB'Sp+01R!xB,Qp+01!#33$p+0!uQ%!xV3!xB0|!ww-|O2S39!xB4~!sI-yO2S3:!s3&s!s=+zO2S3;Q38p!#3Q?O!tc$CQ2}p+01BQ30p+01A!#?86!sG%!wm4C!wm'g01@]!~\'Q26Q10g01BYS3<Q1C!~x/2S3=Q3<!#jK-3>O3S3?g01C9!y^+!sl&!sQ$Cg01D_S3@!sD,O2S3Ag01F>Q1b!sK$;!sC+2S3BO2S3CO3S3Dp,8HS_INTC!wi$[p+01ZO2!$90I!s%4?Q1AQ!$8=%!zB&!$7j%!$8--!s:'!$7~A!$7v%Q1JQ1!#j0~!#j0[EOJ!}s&FQ1RQ!$3_,GQ1[Q!$0l,HQ1hQ!#zb-I!#td$!sC$J!#zb,Q!#z]2Q1lQ1n!#uQ$!#zK2!#n,%!sp$!#z>JQ1r!v{$sfI!#z4/GO:Q1tQ1wQ1xQ1yp+02M!#7v+KO2fHO3O3Q1{fOO1Q!#xm%QO!#vW&PfDQ!#xc'25Q27Q29Q2;Q!#vA$2AQ2CQ2FQ!#r}-YO2Q1ofYQ!#ro2VO2S3EQ22fVQ!#r4+3EQ1ofVQ2NO2S3F!sW,!#qO$fVO2Q!s=%OQ2V!#5rB1Hg01FU!s9'O2S3Gg01H4S3Hg01HRS3IfXQ1UO2S3JQ3IfY!s3$O2g01HoS3K!#6Z-]!#i}%W!wf$EO1O8Q!sH6g01J_S3LfYQ1O!#v[%VO2Q!$@z$3JQ1m!uB$Q1Un010!s#$20000O2O2fWfVO8!s>1!#7i>2b!x/,`O2f]!#=#/`!#]L+u!#7`/!#>-$!#U{%!#Cw,fkfj!#75/]!w_%x!#7'3_!#7',Z!s0+UO2Q!#]5'YO2!#Q[/Ofc!sj'm!#rQ52{O1S3M!#ej/3!xu$OfbQ30fa!#7>-!#}o$!s+~!s+l2000i233padpB1123i244digs!s4$4i254j128!s4$5i263ahi!s3$6i273plp!s3$7i282za!s2$8i293s2!sg%9i2:4PFXA!s4$:i2;2B!s2%;i2<4body!s4$<i2=6prefix!s6$=i2>4arg!t:%>i2?1!t8%?i2@1w!s1$@i2A2fl!s2$Ai2B4ar!u,&B!s+$0i2C1k!s1$Ci2D2i4!s2$Di2E2st!s2$Ei2F1m!s1$Fi2G2fc!s2$Gi2H2F!sI%Hi2I3x31!s3$Ii2J3x30!s3$Ji2K3x29!s3$Ki2L3x!vG&Li2M3x27!s3$Mi2N3x26!s3$Ni2O3x1!s@%Oi2P3x1!s@%Pi2Q3x15!s3$Qi2R3x1!u#%Ri2S3x13!s3$Si2T3x12!s3$Ti2U3x1!tj%Ui2V3x1!tj%Vi2W2x!t5%Wi2X2x!t4%Xi2Y2x!t3%Yi2Z2x!sc%Zg01K<!#4]AQ3GQ3Hf}g01M0S3Pf~!#4>+MM!#4v-Q!sT+Q3If|!#4r%RQ3I!sZ&S3SO2!#4N0!#@?$1HQ1E!t1$NoS3!s;$Ag01OMS3Ug01OkS3V!#CU&Ai2[2xpn0112[!#4>&S3Wp!#M5%{!#5a:!t9%!sO&Q3Lf~!#5c+z!#5c+R!#5c@{fz!#5c2!s401!#5q>1]!#F\/F!#]V%!#5w+S3X!#Fb$F!#Fb/Z!#Fb9}!v3'Yp+01X!#Fb+!u[$Vp+01Up+01!ur$!#G-$p!#G$'!#6S-!tU$!#6=+!s5&S3Y!#6c2p+01E!sO1@O2S3ZQ!#Fq&p+01AO2S3[!#6r%~O2S3\p!#H>?!#Ft$I!#Ft%H!#Ft%G!#6\+S3]Q!$/P-}Q!$/K,~!$/K8}Q!$/F0~!#>6$~Q2s!#@e$g01QSS3^Q1N!$#i'S5S3_!#=[D!{N%!uu$Q3!xI$A!{}&Q!{n0SQ3I!sD,S3`!{g7!sw$!#Iv$@Q3!zg'UQ!{[,C!{U3ap!#Ow'f}!{X?EQ!sR&Q3L!tW&!{['|!{[,S!{[A}f|!{[^_!{[0H!uH%E!#O<2HQ2h!$&z$\3ms!$&y$\!{i,[!{i:~!vA'Zp+01Y!{i,Xp!{nE!{i3D!{@1DO2S3b!{i7F!xX%[Q3;!sU,BO2S3cQ3!tX$!#Po<!{R%J!{R&I!{R&H!#?0,4fU!{+,~!{P-p!y8$!{S7!s@%!sP1A!sP,Q!{K-Q!{FQB!{F&C!{F8`!{F&!sD,!z?3G!{C,B!{C&E!{C1E!{C3dp!#XF/@!{F?GQ!sU&!{F&C!{F,~!{F,`!{F@!t3$f~!{I^a!{I0J!#h&%!{I3J!{I&!{B3]!{B9p+01A!vC'\p!{k%!{E'!{U%p!{O@!{E3F!{E1FO2S3e!{E7H!x9%YQ39Q3bQ3cp!#910p!{B1!{8%L!{8&K!{8&J!{8/S3ff!zi-B!zi$g01T<S3gQ1HQ2!yl$!zz+E!zzdf2!zw&G!zw8I!t4&UO2S3h!s6&!sQ%S3i!{/7K!#@5%2!{+&I!{+1I!{+3!#n?$p!#[&&D!{+?KQ!sU&!{+&G!{++p!#<y$!{/'h!{/>S3k!tY%!|I%!{5^e!{50N!#j,%!#@5-l!{8%N!{8:a!#7T91!vL'`p+01_!{5,^p+01]p!{O+p!{I6!{53JO2O2S3m!{8,JO2S3n!{87L!sR%o!sR,GO2S3pQ!#@5&p!{]%S3qQ3ep!#9+?!{U%P!{U&O!{U&N!{U1r!#N&&012[!{>,D!{>/gQ!{N,!xL$!{OXQ2QQ3Pf1!{M8hQ3I!sA-!z64p!#bk'f1p!zdD!sT,Q3Lf1Q!z/N0Q!yJZQ2Q!#b8$!xb$!yNX3mQ!y+%3oQ!xa%3!$4j%f!|E$!sp$!x^`!uB$?g01TZS3u!wF$!w^&!xN,!$M=$3vO2!#5^$!sF$vO3g01U4S3w!#5\+!xvVf1!#555F!#4}%xQ3I!tV0S3y!x|7Lp!#oJ'!sU'p!#5|$!y&=!sZ/3L!t4,!#4m,DO2S3z!#4p&x!#4p?{!#>Q%!s^%!yg2S3|!yj2!#4s>f!#4s/O!t#%L!#4s-}!zO%O!zO:b!zO2!y8$ap+01`!z?,_p!zDE!#4g2K!xx%~!#4$+KO2S40!#4g6M!sR$41Q3qQ3c!sX,IO2S4!#=c%!#3Z'2S43p!#Fu?OOS44p+01Q!{5&P!{5&O!{5/i2]1b!v,$]Q3gQ1;g01UPS45Q43g01W9S46Q12!$[a$47g01WaS48Q47Q1Ug01XDS49!s4%O2O3S4:O2S4;O2Q1;!{c$;f0!~?,3P!$JOz!s%/2r!#`O%4<!#`^-!s$1S4=!sC=!sI'>O1S4?!{I$U!$[?A!s%~!s%72L!u4C!s$aS4@O2S4AO2!z'%BO3!y<%S4C!y?%!xD/g01Y7S4Dg01YUS4EQ1:Q43O2S4FQ!$\6'2qO1S4GO2S4HO2!vs&4HO2S4I!t5'JQ!t,&EQ3T!#3i+!yJ$4>!ti$2!~i$6!tP2Q4Df0Q4@O2Q!u',KQ4BO3i2^1z!u3$^Q3uQ1;Q4BO2Q4Fg01Z?!|`+1O6!s}&4J!s^$eQ!{l$!{@$g01[oS4L!s6'O6g01]XS4Mg01^@S4N!|>%^lS4O!{u$:Q4:O3S4PO3S4Qg01_WS4RQ43Q4:O2!t:,QQ4BQ1;eO3g01aBS4S!#8`N3|Q3}O5S4!~W$!#551!~]BQ48Q1@!}G-!yr%!%$'1!$ey13Q2!|F4S4U!s95VQ49Q1@Q4V!~v%Wg01blQ4N!tE$>!|\'=O1S4XO1S4Y!sW$!s?$!sv$2O3!sQ,2!sN$Z!sI&4Z!sD%:O4S4[!sq$5O1S4\Q2ig01cXS4]!v{$!s+?g01dE!$Rs$4^g01e2S4_Q1;!#6;$2Q4^O4Q!s8+ZO2S4`!s;2`O2S4a!s{'^!s?%Q3c!sd&!sQ+,2gpO2S4b!tT1!sW'40!sW&S4c!t',^O2S4d!sR2p+01V!sT+eO4S4fO4S4g!sE,bO2S4h!ul7!sj-X!sj+i!tS&2tO2S4j!tj43!sP+k!uF'Q1VO2S4l!uD:1!v[4\O2S4m!tU6T!t'+nO4S4o!vR$30!x#=!sb-Y!sb+p!u9'oO2S4q!t_42!sP+r!wY-t!wY$s!u;92w!sZ+t!tA,]O2S4u!tZ6U!sT+vO4O4S4w!sn'kO2S4x!uA>Q3~!sc+y!u$'BO2S4z!t76W!sR+{!w#/aO2S4|!t-:q!sZ+}!sX,[O2S4~!t06S!sT'50O4S51O4O4O!#3O%!#?i%!#;N'<Q!$\\/52p!#?M8Q3uQ1BQ1AO1S53!t:$AQ4WO2S54!#GJ$53g01eTS55Q1NQ2}O2Q54O3dS56!sc$HQ2QO2S57!#Gw$g01fVS58Q4WO1Q2Q!sP$9!t5'ug01gVS5:!#nl$5;O1S5<Q4_Q5;g01hBS5=Q!sD$Q4[Q4\O4O2S5>!tX&<g01hbS5?!t'%5>!t'$@g01iSS5AQ1;!#3C$k;S5BQ3_Q2i!zn=!s+$50Q4~!{y&|!we4Y!#34,!#3#9!#D9'LO2S5C!wh+D!w},_O2S5EQ4{O4S5FO4S5G!sC,cO2S5H!t&1pQ4jQ!~2%l!tD>!#Ev,!$t;$5I!~=+uQ4vO4S5J!{Z$5K!}pC!#6=$S5LQ!}[53n!uL+MO4Q!}N,tQ4dQ4e!t1%NQ!|ZA!#HL1!#Ua$5O!t%+P!sN%f0O2S5QQ4iO4Q!#6&+rQ4mQ4nO4S5R!t>%S!{`%RQ!{A%Q!{A&P!#Gh,2i2_1tpB012_!#=d$f0O5g01lCS5T!#Gz'l_S5UQ1V!~:%5VQ!#GE33TQ1U!#@[&?Q4@O2S5WO1S5XO2S5YO2S5Z!#Bd&!#AZ%5X!#AC2!sl$f0O2O2Q!sU+!#A-&5ZO2Q!#B|$!sT%5X!v@%[g01nGS5\Q5Xg0208S5]Q5WO1!#@8,!tt/5[!t/+e!sE3!t-&V!t9+4BO2!sU45V!s5&4Mg021]S5^!v<&3S5_g022IS5`!vO'!tS+5_Q5Z!#Ae$Q!#A`P!#S7+iQ!#Rr8Mp!$=k,!#Rr+F!#Rr>!sZ/!#Rr9EO2S5a!#Rr&i!#Rr>5b!#Qq$!$={$!$0XN1g!#Ra/P!sn%M!#Ra,5c!#Ra$P!#DR/S5!#?H&!}u/!|v55PQ4z!|>+!|,%!|&B!#E5<<!#E56!#O%-!#EJ,4XO1O1S5e!s,%fO1S5g!#ED35h!s95i!#EW%5iO2O3S5jg0243S5kQ5^!#E/%!#EJ-!si$!#EJ/1=O1S5l!sI-g!sI0!sd+4Y!t0%mO4S5nQ4\!#8a+!vtE_!}O,!v|8!#<b2!s%'3MO1S5oO1S5p!uk,qO2S5r!wV8!#<u$!#<m'5jO2S5s!#<m&Q!#<h$5!}^$sO3dS5tQ!#<]&Q58Q5j!#<X+u!sp$!#<@%Q!#<;'!ur$!#<;$!#^9%5<Q5?!sa%5v!sa$wQ!#<1&Q!#<+I4nQ4m!#9h%h!#8?23b!#<+MMO2S5x!#8['yQ4a!w;$S5zO4S5{!#;w+dO2S5!#B-05L!#;wSO!#5N%!u2%!#:d$S5}!#9Q$~!#;tB!#>p$S60Q4qQ4c!#;[1!#>&%O4S61!#;[PM!td-S62Q5QQ4pO4Q!#>_'5M!#=q'63!t1%!zL&SQ!yr%R!yr&Q!#;N-!#;I%5_Q5Zf0O5Q!#;D%EQ1UQ!#ii\!#cf$H!#cS$65!#7b9Np!#|c'!#7b-G!#7b>!sZ/!#7b9F!#qE'65!#7_>66!#xV%!s[%!#7_Nh!#7_/Q!sn%N!#7_,67!#7_$Q!#cB3!wu&!y`-!xz562!|8'tO2S68!xZ+!xI%!xFE!#ig$^!#<\/!#9'Ml!#5,3S69!t:%!#4V9!#9-9!#91:!#WU=3!sb4XO1S6:O1S6;!#8y,6!#a],S6!#aMD6>!#9Q%6>O2O3S6?g024_S6@g025K!#9S5!s{$!#9S,U!sA-<!sA-2Q!tl%A!#M{/!s+%!u%/O1S6BQ49Q6AQ6B!tS%CO4S6D!#9t%!w&'1HQ1;g026=S6Eg026[S6F!#B~$Q1VO3S6GO1S6H!#OA5!vi3!#=1,!%,R0!s$1S6IO2S6J!sx6!#:G,6KO2S6L!#lc16Mp!#:XE6?O2S6N!#:X2rO2Q6NO3dS6O!#:X/6?!#:X'6P!#:X8!vV$O4O2S6Q!#:X-!sa$6!sa%Rg027HS6SQ!#:Z4!}:El!}/9f0!}-;2i2`1y!}3$`S6T!x8%Q6EQ!x-'g0290S6UO3S6VO1g029US6WQ1:Q5rQ4OQ6AQ1:Q6CO3O3S6XQ!sB+!w`%4\O2S6YO3S6Z!wN-101Q6Mg02::S6[Q6HQ5qQ6IQ6KQ4\!z-$CQ3u!vS$IO2!s1'KO2O9O4Q5T!#3/2!zH'6L!~La!s2$!#D5$!z7;\!}M'\!{x%]Q!}H$;f!},&!#CR'5l!}C8U!s<'!}6&YO1S6^!|u'^!s{%_O4S6`!|u7Q6GQ3O!#C76<Q5oO1S6!%dC'S6bO2S6c!{f3d!{fH]O2S6e!{f26LO2Q6e!zi$f!{f1]!{f,g!{f:`!{f+h!{f0]O1Q6h!sa$iQ6SQ!zG,V!yf&6L!z&-_!z&%j!sB,!yw%k!yw3dQ6[Q6GQ6KQ3NQ6b!yr'_!yg&3NO2S6l!yu'!vL$m!yx&g02<XS6n!y}0!wS-3O!vd:S6og02>?S6p!#<{&RNGQ1EQ!#j]+Q6o!#xe+c!#xe6bp!$$P$oQ2t!s9&!#xhAQ5OQ5CQ2wQ5IQ4!$6+$nQ!#wf$!$79<!$#r$!uE@qQ3uQ3_Q6o!w{%!s1$Q6qO3ef!v'$c!u&1!t|Hp!$AHIp+!$j:Cp!$#F2!$u_7p!%&g5g02@>S6r!%?>$!t9$!$@Q%WQ1\Q1vQ5=!#DX$!$as'O4!s@5AP!$c+$APQ1nO2!sI7Fp!sI%Fp!}j3!%N8,1!sb81B!#Ic$!$cW$!sI%dQ1vO1O3!s$%S6s!$ch$!u7$3S6t!u:$!%2h'!s>+u!$p`/PQ2\!%LY8!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO!$g_-!s$<S6vO4S6wQ!%,|&!vM$!%$u+S6xQ!%#t&!sA&!$zx1S6y!sH32VAQ!$n[/4S6z!wW2!y22!s/6!#:]13Q6:O1!s$CS6{!u}+!#9081!#Xd1<!t>4!s/$!%_W$!s$CS6|O2O1S6}!%S<,6~O4S7!ud06|Q2cO4S71O2S72O2S73O2S74O2S75O2S76O2S77O2fYQ6rQ6tQ77fU!s1$uQ76fQ!s1$wQ75fM!s1$xQ74fI!s1$yQ73fE!s1$zQ72fAQ6rQ70Q71f=f<!#AS$!s$,!$pe~!$peY!}l%Je!%7:+g02@YS78Q3DQ26Q1Eg02A@S79Q3AO1S7:!$p3$Q79Q3BO1S7;O2S7<O3S7=g02A`S7>Q1!#P7$6Q10O1Q79!sp%O1!s?$0g02B!sD%EQ79f1!sI$f0O1!$O-%0f1f0O3g02Bb!s1$2!#f{%`i2a1x!s1$aS7?Q3AQ7:!#<G%7:O2Q3CQ7<g02CE!t8%!tW&!s%$g02CkQ79!s%&1lg02DKQ1bQ1n!sj&1nO2S7@Q3BQ7;!s~';O2OBO<S7Af:O4S7BQ7=Q78Q3?!u9+Q3=O1S7C!s1$>O1S7DO3S7EQ!v%?7?Q3=Q7!#EY&7CO2Q3>Q7D!s7'DO2O<S7Ff<O4S7GQ7Eg02DnS7H!t>&I!$[%$!sa$S7JQ7H!wj&K!s?':O2S7L!s?$<!#U^%HO2S7MO1S7N!sL'9Q!s7%OO2S7P!sT0JO2S7QO1S7R!sT-!s7$SO2S7T!sT$!ui$U!sG'DO2S7V!s?$!y7$W!s?'!y@$Xg02ESS7Y!%e%&<Q!&$x$S7ZO2S7[Q22Q1UQ2BO2S7\!sb'ZO2!s?'SQ2B!s7$S7]O2!$lR-S7^!sV&!sd%_g02F;S7`g02FWS7a!s`%f1!yf$000i2b2Ha!yg$bS7bQ7_Q7`!tA'!t'/!sF$cQ!u+%2TO2S7dQ!tl+2T!tl,U!ta3e!s|&!tL%2T!tL,!tF'f!tF0!sh0!sF$!#\h$dg02G;S7hO1Q1FQ7hO1g02GgS7iQ1Ef1O2S7jg02HES7k!yy$g02HcS7lg02IGS7m!s;'J2S7nQ1KQ1Kg02JQS7og02K1S7pQ!sL&Q!sG'Q!sB%US7q!|R%L@S7r!t_$UO2S7sg02LcS7tg02MJS7!|V%4O2S7vO4g02MmS7wO7S7xQ2~Q1KO1Q7xO8g02NM!t<,oO2S7yg02Nof0f!#NJ$HQ2RO2S7z!#Iv$g02Oaf0f2O2Q2RO3dg02PM!tX%f1O3O4S7{i2c4__ffpB212ci2d8__varmap!s8$di2e5__wit!s5$ei2f4__x1!wP$fS7|!}b$1!$di%!vq$}!wR-fS7~!#RE$Zp!$g&$i2g7__arith!sx$gi2h8__sat129!s8$hi2i!s8&30!s8$ii2j!s8'1!s8$ji2k!s8'2!s8$ki2l5cstr4!s5$li2m!s5$3!s5$mi2n!s5$!sS%ni2o!s5$!st%oi2p!s5$!t=%pi2q4cstr!s4$qi2r4LZB!sB%ri2s3LU!s3%s!$yw-Q!#5>%GQ7EQ7IQ7JQ7KQ7LQ7NQ7PQ7RQ7TQ7UQ7VQ7WQ7XQ7[Q7^Q7bQ7cQ7dQ7eQ7fQ!zy&!s%%\Q7hg02PlS80g02QXS81!yj%RA!s-&j!sO$!$C^&g02SKS82!s;$_Q1`O1O2S83O3Q!s;&`O2S84O3g02T4S85O2Q1d!|%$O3!|3-T`S8!#7Q$!|9$2O2S87f1!s5&3O2O4Q!|B&Q7l!{j7Q!|%9Q!{|'U>S88!t0$vQ!{j&!%xI%2S89O3S8:g02UaQ!sL&!sI%!%p,%2Q!|`&gO2O3O4Q!|?$8;!|?+8;O8Q7yQ7{!{>%!{2%!{%%!zy%i2t4__x!#i0$ti2u4__x!#;{$uS8<!wL,2!%}>&0!{E$8=Q1Of2!tI&!sD,1!vC%>Q1Of3!sD&!{o/!s+$!$y+$uS8?f0p,1qQ79!#90+QO2O1S8@p+01PfxO!{/%g!{z%!{n%!{b%!{V%!{M%!{D%!{;%!{2%!{%%!zy%!zq%!zj%!ty+p+01C!tH0D!tH%AO!&#e$e!sQ23z!s?+!{Jo!z5%!z3'Q7j!yh_!y]$t!y,&28!z_%!y'$B!y',B!y'CS8C!ti$of0!sk$Q1of1!s0$!#5&/8Df0Q8@fwO2!wjr1oQ8A!t?$eQ1oQ3z!s2%fifh!wBl7|Q!#7;&Oft!u9t!#5]q!y<2!#4D$87f1g02VHS8E!#rA$4S8F!yV`8:!yV-@!yV-G!yV,G!yVC!#3S$S8H!u4'oQ8=!su$!s1$>!s1$!~t5S8If0!}H0R!}H%J!wk%sO3!wkr1o!~<&B!tE0E!tE%KO2S8L!t{$e!sQ/5aO2S8M!s?&!~j~!~joBO2S8N!x=+O!x=,O!~mEP!~m,B!~m+B!~m3Qf0Q8Jfr!~mxK!t?$!wN$5a!s2&!wA~!wAc!w;%EO2!wI$v!w>+R!w>,R!w>ES!|L&2E!&:<$!s0$1!w>3T!#4t&q!#4t~!#4tv!#4ZmG!#4Z,U!w',U!#4ZJV!#4Z0G!#4Z+G!#4Z8W!{T$!w?%p!#4Hv8L!tJ$!{Y$8M!s2&!wW~!wWGg02VfS8X!w\9x!#4>F89!wn&O7S8Y!wp,Y!wpKZ!u3&20!#N0$!#Eh&[O2S8\Q20Q7}Q1o!#Ea&]!x,9^f0Q7Dp+01[fo!x,t!%5\&p!$Ij$S8_Q1o!s3$!#Z=$2eQ20Q!s<-!%M3$!#5%~!#5%E!xF\g02WJS8`!}C'MO2S8a!xV-b!xV,b!#5MDc!xM,22f0!%P+%S8d!xK&22f1!s;&!#5`0e!#5`$Wfn!#5`~!#5`c!w_~!w_2!#5w,sO2S8f!#5z'gO7S8h!w],h!w]Ei!}+1!%=o%S8j!}&-!t6&k!w`3l!w`%Vfm!w`t!|z/IO2!|a&I!&G~%!|an!#6'2!#HB$!x&+!wk;!#>fD!$t?+8mQ7tQ8m!wm&!#;FA!sS%!xB'O7!x/;Q!%Y9/!t=/n!s>/!x>%f0!wfu!t62!w_r8iQ!yv'Yfl!yv~01L!yv+L!yvu!~x~!~x68`g02X1S8o!yb$NQ1:O3S8p!#7\,q!~},q!~}Er!#7\2!%/l$!#7Y-!%'[$8s!~z1t!x&%Sfj!x&sOuO:O5!$G]/!$/N0!$1?$2RQ3OQ!$3Q2p!$]D94eOD!syEQQ6JQ!$=438u!s|@5Yg02XTQ5XO1O6ODi2v3sfE!uC$vOD!s-%Q3vf0O6i2w1H!s8$w!$J6Xv!%/&5D!#kd$8v!$JB9Jp!%<T'!$-R-C!$JB>!sZ/!$JB9B!$JB'8v!$JB>8w!$IR$!$/[$!%5XA!$JP>d!$JP/M!s|%J!$JP,8x!$JP$M!%-l9`!$5,0!%6,$!$2t$!%-l+!$2zF!$Pi2I!|1%yQ42!%-_6!%/3$8zQ3eQ3ZQ3p!$5Z%!$3e<!$5Z$O!$z`%N!z9&M!z90p!%P1%6!u]$wp+!%Xu$!s5&!#|9$n20!v~%1012!w/&!sF&0O1Q!%MX-!%U^-p!#oV$!#64%@!%Ud'Q!%Mb1!sZ3A!sZ+A!sZ&Q!%FS3R!%=m%HQ2!}-$!sf/E!sf+E!sf+!%>d1!sT-D!sT+D!sT&g02Y6S8{!|0$!yJ$!#th%8|Q2QQ!#KI+6!sH%!vC%!%Oz$8]!t7%Q8[!sF,2f1!sF&!#x/%8}Q8]!sF,3!#tO$!sF+g02YR!s|%f0!wC+001!{D$!u='`!s+$aS8~!ta&8}pB1!s>$112aS90!#6[$FQ1UQ!$&{$7=Q7Af8O4S91!$#y+7EQ7Ff:O4S92!#:h3!#}o,FO2S93O1S9!%tH%Q79Q93O1O2S95!#;;&!#;5Dp-0!#;8qg02Z2S96!sE7f3O6O7S97!#yB/!#p%Bx4__p!#x2$xS98!u%&20Q21f!uf$9Q!#x50!s+$xS9:f0!ye&S!ye$!s0$f>!#Pur!sv&wO4!y]&2QQ3!{s$8|O2O3S9;eQ9;Q!%@|qxQ65!%@_7!%Ni%J!%Ni+S9<p!&&_/!%@l@Q!sU&!%NV%HQ!%@0A9=!s701Q!%?KR!$8|'!#G6$9>p!%?[Z3~Q!%?9$!%>{'42Q3pp!%>^B9?p!$]/$!%>^<!u;$!%>Y%Q45Q3eQ!%=t>4Dp+01G!$uT$9@!%72+9A!%97'9B!%974Q4D!$st%3eO2S9CQ4HO2Q!%8g'9DQ!s]&!~g%Q!#xd%;Q4KQ!t&+!$u~&!t`5F!%8i19EO2Q9CQ5!vo$Fg02ZVS9F!sQ%!#4I$!#49494Q!#3lN!#3iYh!#FwN9GQ1EQ8jQ!#FV19H!#FV&>!#FVs2!$wv,9DQ9E!%;q%3eQ!%/o$L!s1'O6Q4MQ4N!yL$PO3S9IQ4R!s4$!%;J-9IQ9E!$xcW9=!}+;!{ABQ4W!%+j$!$n~3gQ!%6;2iQ!%5m43p!$kH&9J!%1?&Q9>O2S9KQ!%4v3w!$lP3!%2H&9AO2Q!%2&$|Q!%0{0!%0\<56Q59Q5@!$qAA5GQ!%+c8}O4Q9KQ!%'~%9LQ30Q!%%aG!vz$_!xB'p!xB$Q9A!$mD-;Q5UQ9>!uO$S9MQ!%%]7!#H3%!}W/H!#39%N!s-&OO1O2O2S9P!%%i1!s[%9@!sN&QO1S9R!~m,!t33!%&%%!sm+!#3%0!t[-9R!t>%S!%&A1!s>'TQ5\Q9RQ5]Q9QO!%&78!sq'T!tB%S!%&<;9>!t4+9A!#Ej%!sU/9M!s5&4MQ5^!vn&3S9UQ5`!v|'!|M,UQ9S!%&2dIp!$UD$UO2S9V!%&?7!#<R%K!#<R-Wp+!&Fl-!%&L@Q!sU&!#<R%IQ!%%hA!%%'8!{4&!zw%!{R&!$}2<!#8[-9N!#8Q,X!$}J;!%%H:5jQ!$~^1!tRJ9P!t:=!$~+;5tQ5uQ!$|`C5{Q!${18r!~E&!$zO$9YQ30Q!$xXN!z:,XO3Q9P!~E'!#K^$9OQ2QQ8~Q90f0!}{&I!}K&ZQ4@!}e%g02\;!$$K%I!%OS$9[Q2!yz$\!zA$oQ4Hf0!tC&^S9!~F'9[Q9]!#JT/;O4S9^!#JT2=O4S9_!#JT>IO2S9`O1S9a!#JT,!$<F$9b!sQ0KO2S9cO1S9d!sQ-!s7$eO2S9f!#>60YQ2BQ4GO2S9g!$G?+4G!$G?'4HO!$G?09h!$G?/4G!$G?39i!$G?/!sh0!sF$j!#LDs!#K`-!#fr?!#`<'2Q2qO1O3S9kQ7t!$=v&vQ9kO3S9l!#`U&!#vSFx!u,&99!xz%Q1Of1!y@&m!#v=5x!#LM'X!#LM'XfC!#LMBi2y!$EC&!sP%yi2z!s8'!$==$z!s+$!#etN9\g02\[Q!{9$Q!zZ%!zJ59aQ9bQ9dQ!yU29gQ9hQ9iQ!xA=!#Dqd!#m-VsQ7tQ!x4+!sSA9lQ8`Q!#f8,!xcC!yY$j!#XO'Q9m!|<%9m!#ey%!x`/!#FC$XfC!#FCGy!s+$!x5TO3O6!#4o+HO2g02]>!s5%!xBS!x6;9GQ!#Ha&VfA!#Hau6!#T>69OO3!#T/bQ3HQ9V!#>]%K!#>]%n!#>]6O!#>]%M!#>]-!#nn$p!$mi&H!#>]>OQ!sU&!#>]%K!#e~/G!#e~'9V!#e~=!~p%!#fq$!%1?Oi!#em/R!sn%O!#em+!#?p$R!%Au09p!%:_EvQ4u!%8S$!#H^+!%:;3EO2S9q!%:lMNO2S9r!#KM'sQ4|Q4pO4S9tO!%Uq,eO2S9u!sr060Q4jQ5M!#>^$!t4=!#fy,PO!%:i,!%9r'O4S9v!%:fB!%=R$S9wQ4qQ5D!%OC2!%<q$O4S9x!%:fPN!ta-S9y!sK0!#K'/f0!#Jj$O2Q5LO4Q5|Q4f!#Ba+T!#AA%S!#AA%R!#XM:g02^iQ5rQ46!%%~$O2S9zO2S9{Q!#LU%!#Jy$;O2S9|Q5=!s4%!tb5!%xo%9}Q!%+D19}Q6UO3O1S9~f0Q!%'_/001O4!s{-VQ6MO4S:0!#M7/!x%,Q5qQ4\!t7$:1!to&!td/!tL+9~Q9{f!#o$-100O4Q!t$5V!sm?!u;-f0O3O1Q9{Q:1!$~x0!s}8!u#-9!&ii%!t5HQ1V!vJ$:2f0!t810!t84uQ9|Q:0O!%vF'O!#N>%5rO2!tE&S:3g02`RS:4!tZ+6!tW<:2Q:3!uW;e!s]?!v6=eQ6Ug02bBO6Q6Zg02cf!x5+6Q6Xg02eOS:5Q5r!zA&3!tp>9~Q6XQ!%2<2O4S:6Q:0Q9|!#P@29p!}&&!~4/!}N5!|{+9}!|bSQ6?Q!%:C'!t:Kl!t24S:7!t5%!%9$$!}q6Q6OQ6PQ6RQ5AQ9|!v?$!%K6IeQ4d!#5?%!%`<4e!#7HMOO2S:8!%Iw'h!u=$S:9!#7E-fO2S::!ui1wQ4j!%Ih$!#7EJQ!#7E-!#6Q'O4S:;!#7EB!#:8$S:<Q4qQ5y!#7E2!#9J$O4S:=!#7EP!%Lk-S:>!sK%g02g!&j\%f0O3O2Q60O4Q9uQ5F!yT,Ug02gX!sM,!xY%!xQ%S!#Q_5!{5$!#QT&!{62!y?+L!zN:]Q!%7t'!sR'!#3o%!#3l$>!%A^$:?!$',6S:@!z><fQ6gQ!%64$!#Ti4!w^/!vx5:>Q4l!v94S:!xZ$U!#Du$!v/=`!u736UO3Q6jQ!%7,3:@Q6[Q:?!%7,56lQ!%6o-h5!#:{&0O2S:Bg02hVS:C!w/%O1!#4+&0!zY/!'X+32p!%$Y,:DO2S:EO2S:FQ1bO4S:GQ1dQ:BO1S:Hg02j:!t,%!%+M$2u!'Yh'O2Q:E!$zc$p,6RG_stkQ7@Q7z!#V//<O4!#V+2>O4!#V%3!$5;$!#U\,LO2S:IO1S:J!#U\+:IO1O2S:K!$PB~!$PB@7vQ7tg02keS:LQ1EQ89!$<s&!%[e35f!%+f/:M!$k+,!#P+`v!#UH+!tN+:DO2O3S:N!$>:H!sc$:N!u3'nO2O3!#VF/!uU,vO3!u-+!#VPI!#L,'of0Q2uf1Q:!&qX'1of1!$lk$!z=%O!$S1$1OQ:O!tW$!#V}$2u!$%i$!s$%!$NA4!$li$!%,H%2LO!#|Ks:g02lHQ:BQ!|r,O2O6Q1t!s;1Q1\!s7$GQ:!&uU$!#g$ZIp!%io$UO2S:P!s6&L!s6&Q!#OV6P!#OV%N!#OV,:Rp!%>F/I!#OV>PQ!sU&!#OV%L!#OV/H!#OV':P!#OVC!#}{$!#OVOj!#OV/S!sn%P!#OV2S!#hH0!#7%%Q6cp!#7&6!%L<<!%7x-3!%7u3!%9A-3Q!'Z@$!}p'SO!%7k2:T!s95!%L3$@Q:!&<5$:Vg02lig02mUQ2R!%W95!sk$!sQ$W!sD&2B!sD-SO!%W<'47Q1m!tc$S:XQ!&=D$:X!sb%YO5S:Z!#CV/!#:yD!#@Q-!&=dU3Q!&<iDO!v3$[O2S:\O2S:]!#?O8!tT-!wL'!%Nc+O2S:^!xU8O7S:_!%NR/:VO2S:`!%NR2cO2Q:`O3d!%NO/:V!%NO&!%NL8!vo$O4O2S:a!%NL-!s^$:a!%+4$nAQ!&Jw+!tl%!%N3$2kQ!&99':YO3O3S:bQ1bQ1Ig0300Q1:g030Y!s-%17f0O1O4i2{2bs!{L${Q:\!#@A%1ug0327S:cQ1DO2Q5=Q!s1$g032`g033I!yF$;Q:Wf!#E==!s+%{Q5E!#Ex$9uQ!#{}$!#GhBP!#FT+5H!x1$!#Gb-gO2S:d!yu1<Q4j!#Vd$!#GbJR!#Gb/!#Fn&O4S:e!#GbB!#JE$S:fQ4qQ9s!#Gb2!#Ig&gO4S:h!#GeP!#Yg-S:iQ4lQ9wO4Q::Q5z!to%!#4O$!%T6'cQ6Y!#GR$UQ30O5S:!':S$O4!#DF%a!#E[%:_O2S:kg0349!%Cx%SQ1R!%E^+9qO!%Hk,+01D!s62C!s6-!u/&7O!'1r$!sL-B!sL51!'}\4!s2m!&H|>!s$H!u7/Q:\O1S:l!%K|-nla!uY/!+FJ$!uZ3!'pZ$2!ur?!#8<0!s2/2n!tkI1V!s4+6}!%J_<!vkX!+':>!s$4!td04!xp3A!s6,^Q1cp!$Gu&!%OND!s$%Q1iQ:\Q:bfzQ!&7B%]O1!|?$]Q:lO2O2g035hQ:bQ:EQ1OQ1RQ79Q1iO1!sA$7US:m!~v$b!#[>+1RQ:XO2S:nO2S:oQ:FQ!sK5!#[c$2kO2!#;2$2Q:oQ:5Q2kQ47Q:YO3Q:4!sq'O6g0383Q1E!~$+O1Q:n!#Lu'OQ1Q!sn&S:pQ8{Q1EQ:pQ:ng038P!sK%!sH$3O4O6O6S:qg0393!s@$:DQ1QQ1i!%Fb%:DO2O5O5O:g03:YQ:kO1O;g03<@!#DG/:!uG$;g03=oQ:jO1i2|1v!~i$|g03>W!#D@%:bQ:FQ1bQ:qf0O!&05$T!sM%O6!$1K+5xQ!#<:$rQ!$1K5p+01NQ!#<`$sO2S:t!$1-0p+01MQ!$0u3f0!sZ$O2Q!sW+!$0p2!s`%!sL%S:u!$/_'5xO2S:v!$<q%MQ!$<l$M!#Oh/=!#Oh4?!#Oh4!#q}%!#Oh,MO2S:wO1S:x!#Oh,w!#>R$y!$=S}b!$=SMQ1EQ8d!$=P1!%BH%!$|=tO2!$4a6:v!x-+u!$4\5:v!ws&:\!#:n%!sM/:r!s5&!$,@$!yw%3S:zQ5`!z,'!tA+:zQ:u!$4T`9n!#LE%M!#LE%{!#LE6Q!z2&O!#LE-|p!%cj/J!#LE>QQ!sU&!#LE%M!#LE/I!#tu+n!#LEC!$5n$!#LEOk!#LE/T!sn%Q!#LE2T!$5g6!#A#-!#@>4:iQ:]!#?k/S:}!#Gp&VQ!#GQ$U!#GQ%T!#M$A<!#;I0!s8+<!sA4!s5$!&7l$!s$%S:~!#9}2S;0!s951!#M$%;!#LU$;2Q!&7a-28!#L[+!sd$!%ro+!sA/!t:$2O3Q5mO4S;3!#LX0!#DO9!#D>$!#Cf1:t!#g`,sQ:gO4Q4xQ!va/!%lX$!va4!%r]1;2O2S;4!#K11:^O2Q;4!#K12;2!#K1@!uH$O4O2S;5!#K1-!s^$;5!su$!&6nRiQ4a!#Gt$::!$D[$!#I^CQ!#I^,|!yz$!#I^-hO2S;6!w%4j!#h}$!#I^JS!#I^/!#Hj$O!&V-D!#Kz%S;7!xC05Q!x;-!s<&t!#Kk-!#IcN!#l,/:]Q:<O4Q:dQ9t!#Qb+W!y5&V!y5&U!$<`<rQ:\O3Q:t!#j2%g03@@p!#=7%!#;f/>O4S;8!#;i2@O4S;9!#;l2:JQ:K!#;l/NO2S;:O1S;;!#;l+;:O1O2S;<!$/>H8Q9:f0Q22p!'-3$!$iE%[fr!#_:rQ!u_%!uO;;;Q!u&J!$|:B!$5sE!#dd%[!%7^'!${D;!vv%:[!$zzt!'r2%!t-%s!#d6$:!$&8+!$A}%!#;R,1mQ2K!#6Z$=O2S;>Q!&=+\:{!#<y%O!$%C%!#<54S!tJ&Q!#<v,;?p+!%yl-L!#<v>SQ!sU&!#<v%O!#<v/KO2S;@!#b@&{!#<yC!$3X$!#<yOm!#<y/V!$dy&!#<y1V!$2p0;A!#6aEpQ4|!#34%d!$Hw$!#6aCRO2S;B!#3k&9uQ:<!#6d0iO2!si0;7Q4j!#W|$!#6aJTO2O2S;C!#ZR3O4S;D!#YDB!#9'$S;E!#6g/68!#6g7!#8t$S;F!#6jR!$T=$;G!#6m-fO4Q;6Q:9O4S;H!#6p&X!#6p%W!#6p%V!$273^Q3w!|3/:[O2S;IQ!%31/p!#Zl&!sY%f0Q;>g03B>!sZ%!#75-?!#Ku4A!#Ku4:xQ:y!#7//OO2S;JO1!#7+,JO1O2!%,XHcQ!%92&\fsO2S;K!#3oq2S;LO6!#3t+;>!#3t$;!uy%!~]$!&1E-!{i/!yM;!y<2!xY/!wT%PQ!#4T$MO2S;N!#BZ/!yK'!xYHS;OQ!&2N3!#5+:Q!#5+%N!#5+;R!tm+!#5+,!&/m1K!#5+>RQ!sU&!#5+%N!#5+/JO2S;Q!#5+&Q!#5+C!'Rr%!#5+Nl!#5+/U!sn%R!#5+2UQ2hQ;O!$n|+i!$n|0!$nl$hp+01g!&5b%:\p+01ep+01dp+0!#[v$!&4$$p!'76+;GQ;BQ2wQ;CQ:8Q42Q;NQ9rp!$oM?!%#-$!xT@RQ!&5b$;OO!&5b&;OQ;RO3ef?p!u7$!u&0!t|Hp!&6$gQ;Mp!y70!&5y2p+!++\Cp+01AQ!&5g-V!%$V%WQ!&3k,VO3S;SQ!&3k3!s>$TQ!&/:-VQ2\Q6vO4S;!'PR$!&0]&V!&0],;VQ!&0;-V!&0]4;W!sH3!&0]5;X!tI26{Q6~O4S;Y!s<0!&-5%;ZO2S;[O2S;\O2S;]O2S;^O2S;_O2S;`O2f_Q6rQ;SQ;`f[!s1$TQ;_fW!s1$UQ;^fS!s1$VQ;]fO!s1$WQ;\fK!s1$XQ;[fG!s1$YQ;ZfCfB!#;+$!s$,!&-5~!&-5]VOJe!+?S,!#9s-@O4S;a!#9v2BO4S;b!#9y2!#GS%!#9y,PO2S;cO1S;!$^8,;c!#56$e!#:#G!%hc,!|L$F!#]Yr!+Pa-Q!ua%!uQ;;dQ!u+J8<Q!%r%7WO2O1S;f!w<$f~!%r%~1IQ7SO!%qo6IQ;Q!s?+!uhlCQ8Df0Q;ff}O!%cuu7S!%od+;Q!%od%ofn!u7l!z#-Ufz!u9t!w-lHQ!%m'3X!yl%g!u2%yO!%m'{HQ9eO2S;h!%lq2HQ;@O2S;i!s?&!udlPQ8Qf0Q;gfx!ylw9e!%jc+;@!s2&!u3lSQ!%hX&U!%xau!tulVQ8W!w&$!tx%v!yVw;h!%f9+;i!s2&!u8lZQ!%cD,afuO!%cD~TO2S;j!$mE%T!%cD-!s<-!%cD&!uYj!$q<&!&1r%Q80Q81Q1E!&14&aO2!s7'3Q84O3O3Q!&1:8!%{o&!#]5$f!s632!s6'!%|=&2!sA'O4!s2/O4O4!%`2~!&1N+2m!#>m$k!%Zs+!$s^'!tFP!%A>94O6!t^A;kQ8`Q!%f;,!%f8/!$DkH!s+$x!x4,8\Q20f3Q22f2!%gC$;lO!+7p,2O2Q;lO!$x5/!$DY-!$tc,!zT&]!#N1$]!#PX%]Q;=O2f=ftO5!{rr!}lliQ8lQ!#VVr!}a0O!%L3'O!%]3'!u5k1!$vC~!$vC9!%cf$!%|''Q8g!$uqR!%Vi$f1O2Q!%ha2!#:H$[f!#H0s!tJ1p!#gr$!%rF+!w^r!%d&,_!&&Xu!yu/R!u=+R!u=urQ!%a=&YfpO!%a=wi2}3FLB!s9$}Q;IQ;LO6!s4%!%_A&ODi2~3sfA!s5$~!#lH/!$tU$!$]v02Q!%ao:!$op7!%ao2!sy1!%aR$!s_;!to%!#n&Z65Q:P!''{7!#6@%L!#_r-mp!#YR/!'+0@Q!sU&!#_r%JQ!''OA!'&jB!%5{$!s2%!'&j=!$0-'!$tS+!'nz%!#y=$!''%ReQ3PQ9ZQ4@O2!%^9$212w!y/,!wF'HQ2R!%[W%F!$t3&;n!sX,!whX;n!%Sh/8vQ3x!%eU7!wt&H!wt/op!#^4/!%eb@Q!sU&!wt&FQ!%e%M1Q!%dDQ!#n5%lQ2RO!'z$%!%dQW!%d<'!%c~-9qp+!%c~bi302HppB01!sD%!%c{61!ux$!%c{7!sD-2!s/$!s'$O8!xcC!+_X/p!wC'!&qv2O:Q!+?F/3]O7ei312NXpB2131!t5TB!t02fy!+`mA\!#i^/E!x1%B!#i^2E!+A4/Y!+#s9|!xq'!'xu%!xq+!&uuF!#tp2B!#mp$c!%jA6!+8e$3\Q38Q3Z!sE%f}!tJ%!$9u+!#gf2!yE%H!yE&G!yE&F!yE-7S;peQ;pei322LU!wJ$2i333LZB!s3$3i344SSP2!yg$4i354SSP1!s4$5!%jcBi363VAA!sS$6!sSE72BY!sR$7!sRE82ST!sR$8!{;Ci394FRhi!sT$9!sTE:2WM!sR$:!sRE;2MU!sR$;!sRE<2MI!sR$<!sR=i3=3FI'!w@$=i3>5H!+QB$013>i3?2XP!s2$?i3@2Hc!s2$@i3A2Hw!s2$Ai3B3Hfl!s3$Bi3C3Hi4!s3$Ci3D4PF!u|&Di3E4PFlo!s4$Ei3F3PL!xP%Fi3G3PF!xO%Gi3H3PF!u9$3Hi3I4PRNG!s4$Ii3J4HPFX!s4$Ji3K4BLEN!s4$Ki3L4BEND!s4$Li3M4B!s^'Mi3N4BOD!xW%Ni3O3FOK!s3$Oi3P3FR!wC%Pi3Q3FPC!s3$Qi3R3A!sM&Ri3S2Hk!s2$Si3T3A!sL&Ti3U2HS!s2$Ui3V3PA!tP%Vi3W3DI!tO%Wi3X3LOW!s3$Xi3Y2F!w]%Yi3Z2_H!wB$ZpB012!$K>$!#~Q$5!s+$!#6F$!#3/$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$[!s+$?!s+$@!s+$!{y$2B!s+$!y7%!u9$2!t~$2E!s+$F!s+$!u'$2H!s+$!tv$2J!s+$!v&$2L!s+$!vP$2!wB$2O!s+$!y=$2Q!s+$R!s+$!v5$2!$N}$!zq$2V!s+$!u~$2!x4$2Zi3[2H!t:$3[i3\4fue!yb%\g03D:!#6O%!-$0~!-$0~!-$0NOXeo").
Qed.
End PrintfCore.
End CANSEC1.
