(* reloc-zl14c 1b506e7fb9778aee3c4db323949e9c25 *)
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
Ltac2 kr_t_F_printf_core_cvu () := KReplay.lz_vm "#$}EI47Corelib4Init9Datatypes3nat00C:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5AsanWDF_printf_core_common6S_HEADI45stdpp9bitvector;definitions2bv00K!u1+7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!w:<6option00I!uQ=Z!sD/!sf24list00I9!w{s6C!wb$<P!wu%model4parg!t[?bool!yX~!yX<7ctx_all!th=uni!{B~!{B=4finvC!wdt3Lib4Step8rw_cells!uQ~nW4AImg5asegsC56Stdlib6ZArith6BinInt1Z3add!}V>Z03!wD~!wD:8lo!v<&!#3b?7Z_to_bv!u5@1K!}:A2I!xTx5Cells4cell00K!t1~!t1%5K!#8l?2!sEA!vBC1!u7~!u7&1!z_=mul!xP@2!sa<2le!z{~nW>!z{+iface7args_okC!t|+5Lists7ListDef5skipn!t|<6to_natI!sd:6Forall!#7n>prod!#6+~!ui5;fpcall_stmtC!#:k~!#:k'8fp_ca!#68~!#4E;3sfx!#8bx2FP4frm!#;/~!#;/93Fok!yg25Logic3and00!ueu4Spec6Prelim7zlength!}w>!yl}5FmtFp7INT_MAX!uz82or!|}4!s@&eq!#FU-!#B/72!sFB!#5I=pow!z#y3Mem7mem_!#@m{5Frame5munch!{5~!{5:1W!uL~e5wmono!#AF~!#AF9hi!#AF%!uS~3stk!z3}8bytes_a!#8t}F_fmt_fp_lib2zb!wm~nW9F_pop_arg7va_area!t=~nW:F_syscalls7got_ssp!t>~!t>09ssp_guard!t@~nW6MonadF6implAM!#9my5!t3$5mbind!#@<~!#@<,conv_in!#AS~!#AS,:dec_digits!t?~!t?-;!#4[%loop!#TT~!#TT9POST!#4bx6MState2MS!#6r~3mkR!#>D<b2z!sC=sub!#?F;!#]4&2!xs|8PropExec7seg_rom!xk~!xk:9zb_!#Dm%!u~<!sF&!#:txArr;u64s_!t4~!t4$4u64s!u[23Nat3mul!#7;~!#7;&?!#7;$_from_evtK!#QXA!z5v4LibA5ExecF6acc_inK!#Rd@1!tR{StepF=rng_acc_litZ'K!#J@:1C4!}u&9micromega;ZifyClasses7rew_iff!#Ui<of_nat!smB5mkrelC!tT77iff_sym!t034Znat5Nat2Z7inj!tS$!t3A6mkapp!#Yb+5!sn$8PeanoNa!zN,!t7B!sIA9is_nonneg!v1<>pow_po!sN'!#N\74True00!sj<:pow!sf+!ul4:ZM!uw,!s_$!yU$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!vZ8!st13Op2!wG8!sp24!sIE!#d9=unit!uuH5!t5E3!wK<8B!sm&!sH6!zX-CZ!sT$Checker_sound!sXA=!sX0C!z0<4f!xs$!#81@!#6]~pF<sf_evtF_stepI!#w{9?!s<2>Riscv!sE+=machine_state00K!#zEC1!#n+@D!#n+%_obligation_1K!#yh?5Instr5instr07!sRHmsize04K!#zhG4tree02!sSO1!#DcC1C!w7Y<write_to_mem!#VG|2wa!toK6BvBase=!x#$le_bytes!uTZ:fetch_word!shZ8is_ecallI!yJM0!$$`ADecodeC:d!s-$_any!w?y8!}M$ast@sf_inst!#lb$ore!|BA6bv_add!$&vH4sext!svA;bv_unsigne!s{B3Sem2w0K!wrY>!#3C&result01I!t;D4core00K!sOJ1!wo~FastAsf!wg%8_direct0!t?~Fast=sf_addr_ztobv!#Ec78eq_trans!#QM~!#QM$9b_add!yg$!umx4StepD!zI'_!#8i&!{R$!#HU6f_equa!#Hr86eq!#Hq6!#F+'9add_assoc!x1~Fast6!x1$!zX~!zX$7sf_refl!#?$~FBeff_fp!{i%_intro!}PE3eff!#@h~epF;sf_acc_convK!#L%<1!zt~>!$3A&_bou!#d6v3!$'a':!t6%size!}=~D!#t~%!x[&c!#=}$!t>}A!v_+!t?%ok!vb~s5c!v]}!t0%7cell!#qPw!t2,6!w\~!w\%!{=,writ!vO~ls8!vO$upd!#OrE3!#QsH!#PAE7!uIy3Tac5dfact!#=J;ind_rK!#Pk?!#Xw/!#T_D5Psatz06!sOK2!tLN!#TPF6!vjzMem3le8!t+}:!#h:$_!t3}Tac?!#6G%tx!#<$%!t8|4ib!#\A$!z863and!#;Oz!{[$ib!#7a{3Tac9!vd+!t2y9StoreFastF!$&:&!#5Q$_other_n!#fOA;!#hK%_rev!sQB8or_morph!#3%8!sk%fl!slB3inj!sI68ZifyInst7Inj_Z_Z!#idDapp!#6UH1!wA~!wA$@!#9l'frame_n!yf}B!t92lit!#vs~!#vs8:sink!#UP%!vy~Fast=munch!{9&n!#lV75False0!#R9y!#}9$6inside!t1~e;wmono!#@F~!vt,;stk!vr'!#cCM!#;wy!#O{'?!#\F,load!#[M@:bv_extract!$O@=N!#cQL!#a`%@!#a[&_to!#`y?!#]O09bvmap_set!vD~!vD'load!#Zr&!t=u!#Qa,A!#SI%load!#>F$!t=u!$+|3v_auipc!#{W<shiftl!y5A9bv_!#aZ%!wVx4!v>$!#[C6_r!thEconc!$@U}!vj,b!vj%!~DN2!z~~Fast8sf_congT!tbN8!sRHaluop!~N=!#[&+5alu64!wD~!wD&8alu_addi!t9~!t9&6v!t7z3!$:f+6w0_lit!w~N3!yb~!yb/!#c5~!#c5&btg!#6j{ExecF9evtF_done!#CY~!#CY8<!$7D%eq_m!$^S~!$^S97pfx_sub!#Cg2Peano2le00!$:X6add!$2e=6inj_le!$3r?!shA7inj_add!v-~!v-:6S_CV_U".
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

  Hypothesis HS_FMTU : S_FMTU.

  (* [comment removed for export] *)
  Lemma L_CV_U : S_CV_U.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_cvu ()) [] "#,%lp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10g000Op,2Stp,2Fpp,1Bp,2BSp,2RBp,4SINKp,5TOPOKp,3OUTp,5OUTFPp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tf0OYg002HS11g002kS12g003IS13Q!s%1g003nS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Ug004SQ!tM$5?S1<!tD$!t<&=O1S1>Q1;O2S1?Q11Q12Q!tC%@O1S1A!sf%5dS1B!sD'6!sa%CO1pB1!xL$D!xG$g006FS1EQ!s%$g006dS1Fg007DS1GO1Q!sA-91S1H!s4$!u#5FQ1CO1S1IQ!s%$g009Q!y=&!xx~!xx|OPS1Jg00;KS1Kg00;kS1L!{k4!u;'!u1m!u#PfDOJg00=bS1Mg00?FS1NfEg00@nS1Op,1qg00AKS1P!z{2Q1<!y$$S1QO1!s$,S1RO2S1Sg00AiS1T!t@&!|--:f9f8f7f6g00CdS1UQ1:g00DJS1VO2S1WQ!s9$f;O2f5f4O<O4Q1MQ1NfFQ!t`%Q!t[0<!s21!{F&XO1S1YO1S1Z!tk/[O2S1\g00DhS1]g00EHS1^g00FkS1_g00HNS1`Q!s%gg00HmS1a!tG%bO1S1cO1S1dO1S1e!t_'fO1S1g!v`/!s$5S1hf4O2g00ILS1iQ1^O1O3S1j!v8+G!v88!v/%<Q!~K%kO1S1l!s|/mO2S1nQ1]Q1^Q1_!uZV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,hO1!s$~!s$vS1o!sKE!s$~!s$~!s$kS1pf4O2Q!#5F,qO4!#D_%fHfGO2!#5S%Ip,2AP!#4u$g00IlS1r!#9:$Q1Op,2VAg00KOS1sg00KlS1t!#:W%ufFO2!s$$1!t5,O4g00LJS1vQ1VfGO2g00LfS1w!#=P2!#?y$!#<[+1q!tV$g00NZS1x!#Av$O8S1yfHO1!#<^&O3fFO:g00OXS1zg00P9S1{Q!s%,EQ1EO2S1|!s-$!s',S1}g00PY!#GqK!#Gk$O8S1~g00RQS20fbg00T@S21!#>M$fJO2fGO3O3g00V6S22fNO1g00WTS23p,1FfP!uw$YJS24Q!v1%MO2Q1vfMg00YeS25Q1E!st%O2S26O2O2Q!sR+JO2S27g00[KS28fJQ1t!#?,3!s%59!xn$29O1S2:!y062;!t4'27Q1vfJg00[gS2<!tK1N!tw%NQ!s?%g00]NS2=Q24g00]hS2>Q1H!sc$^BS2?O3Q2>Q1EfKQ1P!#?-$3!t4&!sO,bS2@O3!t2,K!t2%K!t2&!tf-28!sX$_BS2A!um'!#@&$2B!s6$8O1S2CO2S2DO2O2f@Q!#DL~!#DLYUOJ!vN%__S2EQ1NfV!uX$g00aAS2Fg00bc!u+3!{p$lo!su$O6S2!|5%fV!vW$g00dWS2HQ1N!s=/!~&&V!#@W@!v_&IO1S2JO1S2K!s7%LO1S2MO2S2Ng00f9!vX&!vTm!vJ&O>S2OO4!u=%h4S2P!u'$!ue$Q1S!s@'iTS2Q!s@&1Ag00k7S2R!|4&1!sL'l`S2S!sc$!w7,!v&0g00nOS2T!#C$&!#5+%g010?S2U!#4f0S2V!#D='VQ2U!s[+!u3,!sT0WO4!zp'!s$%g0121S2Xp,2St!~3%RNGg013\S2Y!s<'Q1Eg015?S2Z!#48%3OUTfSfQfPfOfNfM!t3$EO1g016nS2[fMO1O:!s^%8_S2\!s^-!#4T&fnQ!#4B'VO2fSf0O7i204cnt'pB0120O5fVg01:Q!#5W7!#5R%!#Oy~,1F!|L82APOJS2]g01<HS2^g01=hS2_fk!#9{&SO2S2`!tc,!x5+?HS2afNO1O2fjfi!sV't!#LC&<Q15O1S2b!{L%cO1O2S2d!sN1!s%s2I!#6q6e!s;5!s$7S2fO1S2gO2S2hfhfgfffefdfcfbfa!un,eS2iQ2gfSO2O2!#OV%!vD$j!s3%!xM$O2S2k!#=_,1AfU!sV-PO2f`!s2&QO2S2l!s3&OO2f_f^f]f\f[fZOOfY!vP-!#3U-!s/23!s;4!#PJ-2m!s,%n!s6'!#CI02S2pfXg01@BS2qQ1;O1S2rfWg01@dS2sQ1NO1O7O7fAQ!#6H$X!#8z%FQ!#5x&Y!~]%!#5s,Y!~o/YQ2NQ!#4-%Q!#4%$Y!#4%/Q!#3|$Yp,1AQ!#3w1Q2S!sT$!#3r8YQ2TQ!#3H,YQ2UQ!#3&4!t~2Z!t~4Z!s{/Z!t~5Z!t~7Z!t~;Z!t~<Z!t~2Z!t~7Q!#4{2Q!#4v/Q!#4q0WfUfTfSfRfQ!#4q&Q2[fQ!#4l%Q!#4g8r!#4g+ZO2fWf0O7!#4_'ZQ2]Q2^Q2_foQ!~`5Q2afR!~[$nfmQ2dQ2hflfkfjfi!|I'!sO'!|<$W!{d-WO2S2tQ!|/3Y!sI-TO2f!#32%fUO2S2uQ2j!}@%f`f_f^OOf]Q2pf\Q2rf[Q!zb/0!xU/\!xU4]!wR/]!xU5]!xU7]!xU;]!xU<]!xU2]!xU9!tj0^!sg/^!tj5^!tj7^!tj;^!tj<^!tj2^!tj5!z?Q[fYfXfWfVfU!z?/U!z?Av!z?,^O2f[!z?0^!z?,s!z?:V!z?$rfq!z?&pfofnfm!zG'!z?0[!yt-[O2S2v!z?4]!sI-XO2fh!s2&YO2S2wQ2t!#8a-OOfaQ2pf`Q2rf_!z?3!xA,`!w>/a!xA5a!xA7a!xA;a!xA<a!xA2a!xA7!sC'b!tV5b!tV7b!tV;b!tV<b!tV2b!tV3!yoQ_!#;Q&fY!yo/Y!yoAz!yo,bO2f_!yo0b!yo,w!yo:Z!yo$vfu!yo&tfsfrfq!yw'!yo0_!yL-_O2S2x!yo4a!sI-\O2f!#>+&]O2Q2v!#64-OOfeQ2pfdQ2rfc!yl2!vo%d!x&5e!x&7e!x&;e!x&<e!x&2e!x&5!tA'f!tA7f!tA;f!tA<f!tA2f!tA1!yCQc!#8l&f]!yC/]!yCA~!yC,fO2fc!yC0f!yC,{!yC:^!yC$zfy!yC&xfwfvfu!yK'!yC0c!xx-cO2S2y!yC4e!sI-`O2f!t8&faO2Q2x!#58-OOfiQ2pfhQ2rfg!#412!wm$h!wm7i!wm;i!wm<i!wm2i!wm3!t&'j!t&;j!t&<j!t&2j!t&/!xoQg!#I#-!xo,a!xo@p+01C!xr,jO2fg!xr0j!xr+p+01@!xu:b!xu$~f}!xu&|f{fzfy!x}'!xu0g!xR-gO2S2z!xu4i!sI-dO2ft!s2&eO2Q2y!#4>-OOfmQ2pflQ2rfk!xu3!w\$l!w\;m!w\<m!w\2m!w\1!sd$n!sd<n!sd2n!sd,!x@Qk!#D~-!x@,e!x@DG!x@,nO2fk!x@0n!x@0D!x@:fO1O2!y4$p+01B!xF%p+01A!xv$f~f}!xT'!xL0k!x%-kO2S2{!xL4m!sI-hO2fx!s2&iO2Q2z!#3G-OOfqQ2pfpQ2rfo!xL3Sfp!wJ<q!wJ2q!wJ/!s;'r!sK2r!sK'!wmQo!#BT-!wm,i!wmDK!wm,rO2fo!wm0r!wm0H!wm:j!wm'Gp+01F!wm,E!xK$!x/,!x%1!wy0o!wV-oO2!wv4q!sF-lO2f|!s2&mO2Q2{!~H/OOfuQ2pftQ2rfs!#=X7t!w:2u!w:'g01BN!}Z'Q2>Q10g01DJS2|Q1C!}v/2S2}Q2|!#i6/~O3S3!sW$jS3!#k{+!so&!sT$Cg01FPS32!sD,O2S33g01GoQ1f!sK$;!sC+2S34O2S35O3S36p,7HS_FMTUp+01Op+01NO2!$1@C!s%1?Q1AQ!$0J%!y`&1EQ1FQ!$0;/Q!$06%F!y`%1!$0A4!$06%Q1JQ1K!#hL~!#hLZEOJ!xM&FQ1SQ!$+|69f8f7!zE'5Q1Ef;O2O2f6Q!$+w'<!$+w3GQ1\Q!$%u,HQ1nQ!#se-IfHO!#se&J!#se,Q!#s`2Q1sQ1ufG!#=Y$!#sN0!#m9%!sp$!#sDJQ1x!wa$yfI!#s:/GO:Q1zQ1}Q1~Q20p+02>!~T,KO2fHO3O3Q22fOO1Q!#qs%QO2Q1D!#\]%0O2S37!#:k%1fFQ2RfGO1O4!$73$i212m'pB1121!t9$!#4P$!u<'!sd$8Q28f0Q1tQ29O1S39O2O2i221cpB0122S3:fFO3!sY&FO2!s0$OfG!wa&H!~`%!#rbF!#lg1YO1O1S3;!s,%<O1!s$;S3=!tE%!t@%IO2Q2B!tW&t!#a'?!s>+7!sx3>!s51?!s|$!uP%J!t6&K!uP/!t,-!sb3@O!#tO,U!sm$fUQ!#v52RO2S3AQ28fRQ!#uC+3AQ1vfRQ!#u>2V!sm%V!s?+=Q2!#tc&RQ!#u/,S!#u/8RQ!#u&0S!sv%S!#u&1!t_+AQ!#tp%!xr$BO2S3CO!#E=SY!#X8$!#_Y$Q2[fS!#;-B2O!{X,\O2fY!#;-/\!#K'+n!#;'9TO1O2fmfl!#:}$Q2j!#X2/!x+&=O1S3DO1S3EO2S3FfhfgQ!#h'&!#;1%!#_M$2w!#;&3!#Xp-VO2ffQ2tQ2u!#Gy+f`OOf_!t@1!z;/!zJ1!#hB$!s$5S3GO2S3Hf^Q2rf]!#;h-!~+%!s+~!s+T2000i233padpB1123i244digs!s4$4i254j128!s4$5i263ahi!s3$6i273plp!s3$7i282za!s2$8i293s2!sg%9i2:3pfx!s3$:i2;4PFXA!s4$;i2<6prefi!sD%<i2=1!s1%=i2>2x!t%%>i2?1!s1%?i2@1w!s1$@i2A2fl!s2$Ai2B4ar!u%&B!s+$2i2C1k!s1$Ci2D2i4!s2$Di2E2st!s2$Ei2F1m!s1$Fi2G2fc!s2$Gi2H2F!sI%Hi2I3x31!s3$Ii2J3x30!s3$Ji2K3x29!s3$Ki2L3x!vC&Li2M3x27!s3$Mi2N3x26!s3$Ni2O3x23!s3$Oi2P3x1!s@%Pi2Q3x15!s3$Qi2R3x1!sM%Ri2S3x12!s3$Si2T3x1!t]%Ti2U2x!t5%Ui2V2x!sr%Vi2W2x!sJ%Wg01HF!~VNu!#N5+!#Fd-o!#FdCQ!~\,xO2fu!~\0x!#Fd/N!~_:p!#Fd&Mp+01L!#Fd+Kp+01Jp+01Ip+01Hp!#G0'p!#G&'!~_0u!~F-uO2S3I!~i4w!sI-rO2S3!t-$C!s8&sO2S3K!s3&qO2S3Lp!#H-4f|OOf{Q2pfzQ2rfy!~G,g01J:S3MQ1{Q1;Q10O2S3Ng01J[S3O!wN%O1g01L?S3P!sI%!tn/!$G'48!#3_$!$H\%S3RO2S3SO2S3TQ1fO4S3UQ1iQ3NO1S3Vg01L_S3W!#@X'loQ2i!$+&'O2S3XQ3SQ1fQ1up,6RG_stkg01NJS3Y!y0$!vV$ZQ3YQ1HQ2@O2S3[g01NdS3\Q36!#:S$g01OKS3]Q33O1S3^!#BO$Q3]Q34O1S3_O2S3`O3S3ag01OkS3b!u`$E!#I$$O1Q3]!sp%O1!s?$0g01PP!s9%Q3]f1!sI$f0O1!#;n%0f1f0O3g01Pm!s1$2O3i2X1y!z'$X!s+$=S3cQ33Q3^!u5$EQ3^O2Q35Q3`g01QPS3d!t;%!tZ&1!$%n%R6!u0$!s%$1sg01RV!v@%Q3ZQ34Q3_!sv'_O2OBS3eO<S3ff1O4Q3aQ3\Q30!u1+Q2}O1S3g!s1$~O1S3hO3S3iQ!uy?3cQ2}Q3g!t6'gO2Q2~Q3h!s7'hO2O<S3jf3O4Q3ig01S9S3k!t;&l!#>b$!s^$S3mQ3k!w_&n!s?'^O2S3oQ3k!tb&p!s?'hO2S3q!sX$!x$$r!s?'!x1$sg01S^S3tQ2BQ2CO2S3uQ28Q1VQ2BO2S3v!sU&2CO2!s?'DO2!#9a-S3w!sK'!sY$xg01TFS3yg01TbS3z!t&%f1O3pB0000i2Y2Ha!x@$YS3{Q3xQ3y!si'!t'/!sF$|Q!tl%!#Dv%lO1S3!v3$~O2S40Q!tq+3~!tq,AQ2B!s7$S41!t|242!t?&!tg%3~!tg,!ta&43!ta0!sh0!sF$4!ta&3BO2S45!tQ-B!tQ+3C!tF36!tF1B!tF57!tF0!sh0!sF$8!{;'ig01UFS49O1Q1FQ49O1g01V2S4!$1h%VPS4;Q1Ef2O2f!sB$nS4<!zJ$O4S4=g01WLS4>!$2Q&WjS4?g01XNS4@!s;'Y9S4AQ1KQ1Kg01YXS4Bg01Z8S4CQ!sL&Q!sG'Q!sB%\S4D!tP%[GS4!t{%4O2S4Fg01[jS4Gg01\QS4HQ1EQ!sG&!$<Q%2S4Ig01]4S4J!s>$!#Kw7!#C0&3DO1S4KO1S4L!#C-34MO2S4N!$DE$1]WS4OO7S4PQ2qQ1K!uS$^7S4Q!u=7Q!uT9Q!uO$Q4FQ!u:$^[S4R!s7$IQ!t}%3RO2O3S4SO4Q4OO7!snB!sc%S!sc&1uO2S4TO3Q4G!sB'FQ!vD&IQ4FO3O3S4U!t&&O7O8g01_>!t0,!zI$Vg01_`f0f2Q3[!#K-$g01`Rf0f2O2Q2@O3dg01a>!tB$Vf1O3O4S4Wi2Z4__ffpB212Zi2[8__varmap!s8$[i2\5__wit!s5$\i2]4__x1!zv$]i2^4__x2!s4$^!za'vf0Q2if1Q!wR%XO2S4Y!#L\$f1Q1Of2!vP$S4Z!#O<&Q4Z!u~$Q1Of1Q2if2f1O2O2S4[O2!{q0]!s+$^f0!$@C-LOO3S4\i2_7__arith!t{$_i2`8__sat129!s8$`i2a!s8&30!s8$ai2b!s8'1!s8$bi2c!s8'2!s8$ci2d!s8'3!s8$di2e!s8'4!s8$ei2f5cstr!sY%fi2g!s5$!sz%gi2h!s5$!tC%hi2i4cstr!s4$ii2j4LZB!sB%ji2k3LU!s3%kO:g01a]S4]Q3NQ!#?M+O2S4^O6Q1z!s>1Q1!sO%UQ3V!$JD$1b>S4_Q1N!$>\'chS4`!#PIPw!#rw-!#Dq+q!#DqCS!#Dq+zO2fw!#Dq/zQ2]!$>u$l3ms!$>t$l!#E#%O!#E#9q!ur%ap+01Np+01M!#E&+Lp!#E/D!#E&/v!yz%b!#DC%vO2S4c!#E,3x!sL%dQ3!t&$!#Em%ftO2S4eQ!#E;%p!#Dy4OOf|Q2pf{Q2rfz!#Dw&g01doS4fQ1@!$>N,!#5:31!#QY02bO1S4!$bT=S4hg01eRS4iQ1@Q4h!#4@$jg01fEg01g1S4kQ4fQ1>Q2BQ4i!s/%O2O3!s<&1V!s<&1V!s<+2Q1YO1S4l!ty$ZO1S4mQ4iQ4lQ4m!t0%nO4S4o!sF$5O1S4pQ2^g01g]S4qQ1;Q!s+@g01hJ!$<h$4rg01i7S4sQ1;f}O2Q4rO4Q!s5$!x2$O2S4t!s;2MO2S4u!sx'r!s?,D!sf&S4v!sV+,2gpO2S4w!tV1!s\&Q4c!tB4KO2S4x!t,6B!t,+yO4!sX/OO2S4z!ue7!sd-E!sd+{!tJ&2hO2S4|!ta33J!sP&!t1'Q4aO2!u5:d!u54IO2S4}!tO6@!tO+~O4!t+$2r!wo=!s_-F!s_'50!u0'dO2S51!t\4e!sP+2!wG-tpO2S53!u892k!sZ+!u;-JO2S55!tZ6A!sT+6!v?-2`O2S57!u>>Q4b!vH4LO2S58!t36C!t3+9!sV/NO2S5:!t,93K!sZ+;!sX,HO2S5<!sR2f~!sQ+=!wO%O4S5>!#q^&!#A=3<Q2oO1S5?O1S5@!~[+2S5Af{Q2!|P$YS5Bfzg01j]S5CQ1OQ1SQ3]Q1hO1S5DO2S5EO1S5Fg01l:S5GQ1f!~Q&S5H!#RM+S5IQ3YQ1BQ1AO1S5J!u%$AQ4jO2S5KO2Q2>Q5Jg01m7S5LQ1NQ2pO2Q5KO3d!#Pq&?O2S5M!#?t'n9S5NQ4jO1Q2?!sM'BQ1{g01o9S5OQ1EO2S5PO1S5QQ4sQ5PQ3PQ!s?$Q4oQ4pO4O2S5R!tM&Qg01oeS5S!s{%5RO3dg020V!t]$!uA%fzg022FS5TQ1:Q2`g022kS5UQ4lQ1:Q4nO3O3S5VQ1fQ!v+$g023VS5WQ1:g024@S5XO2O2Q5HQ1Dg024eS5Y!u'$25mS5ZQ1!vt$[!tx$Z!sJ%6VS5\!|a=!s+$5=Q5<!zG%5:Q4{O4Q!#4J:!#9h$!#X-$!sW%8Q59!#4%0P!~x250Q4|Q5;!|%+!#<2'rO1!sp%!t9<!#;A&y!#h[%!tB%5Q!|y%!#36D!#7N%!~v53I!#5$+!~f+54Q4xQ!#6I%!}rA!#=T-w!tk/4uQ!#89$!#6{&52Q4}Q!#57&O4f}Q!xp&!#?4&4pO2S5]O3S5^f|Q2rO5f0O4O!#FL$=Q5YQ4`Q5IO2S5_g027?Q1NfzQ1S!#tI'fo!#BQ$!s3%n!s3/m!s3/l!s3/k!s3-!~G-!#p71!s2t<Q2f!#>j%5`!#?,:!s$J2O1S5a!u<:!s%P3!sPK!u&ib!$_K,3nla!wQ-!%+1%!wb3!$[u$!sc$c!w}=!#C@1!s2-2c!t`Ad!s{-WO1S5e!t473!x:31!yE2!s;4!#w`%5f!tC1S5!#Ds5S5h!t[%i!tJ=<!ua1!s2I!#y->!s$4!tP$j!tP2f!}[$!|A/fj!s3,_Q1hfiO!$sz,!s$CS5lQ1h!}J'5Vf!#9{'^O1Q4s!}g,O2O2!sB$0Q1fO2g0290S5mQ5VQ3SQ5Eg02:]S5nQ1;Q5V!#66'Q1SQ4mO2S5oO2S5pQ3TQ!sK55W!#:'$O2S5q!#Gr$2Q5pg02;;S5rQ2`Q4lQ4nO3g02<gS5s!s~'O6g02>WS5!#Nh$!#5i%O1S5uQ5o!#h9'OQ1R!s~&S5vg02?4S5wQ1EQ5vQ5og02?PS5x!sS%!sP$3O4S5yO6O6S5zg02@3S5{!sF$3RQ1RQ1!#c7'RO2O5O5O;g02AYS5|Q5_O1!s5$C@!#QC/:Q5VQ5Xg02E0S5}Q5\Q5>f|Q5^f{Q2rO5O1g02EXS5~!#Q<%5VQ3TQ1fQ5zf0!ub$GAS60O7g02G]!#7#'5lfdO5!#|0'Q1S!#VI'1SQ3]g02IGQ5!%/c$2Q!#{u$g02JnQ1Nf{Q5CQ5oO1S61Q5efRQ60g02L^!sC%!#8/-p!z8/!#8<S!#5z'!#4#M!#3m'!~y+!~q+!}V+!|5/3L!#9S9!|'$j!|'P62!|'&m!w_$NKS63Q5eO1fe!|58mO1O2S64!#Bm$!sE&g02OmS65Q!st$O2Q64O3!sf%0Q63!s^'1O2O:O7!$/R$Q5Bf{Q61g02QQ!t@$S66O3!wz$S4Q1Nf|!w]0q!uj/!wjT!w]~!w],J!y%9!w]%k!w]Q7!w]&nO!zn$f!wS8n!wS%8!wS0Q65Q!se$O2Q68!wN3!$j8$2Q60O;!$6;$Q5Bf|Q5FQ66O3Q1Sg02T^!sh%Q5eO3O4!~d']!$<J$Q66O2S69O1S6:!tI&EQ6:Q1uO3Q!#s^$3aQ3ff6!#pa-3iQ3jf8O4!s0$lQ3mQ3nQ3oQ3pQ3qQ3rQ3sQ3kQ!t#%;!~E&6:O2S6<Q3uQ3wQ3{Q3|Q40Q42Q43Q44Q45Q46Q47Q48p-!#rf$iQ!#jI-Q!#j9$!vG$=Q!#i{%Q4?!#f,8!#gKV!#fR$VO2S6>!#fP0!s@%RO2S6?O3S6@O!#fP$g02VCS6A!s|7f3O6O7!#i2&!tIA!t>/6@!t>&4mO2S6BO3S6C!t>&O8Q4VQ4W!#fp$!#fd$!#f[$!#fS&m4__p!#fa$m!vf&!#6h+Of0!u<&DO2f1!#6v%VQ1O!#f<$1RO2!tE&E!#f95mf0!#7O+!#@i-!#]t,!#7W$p,1qfAO!#eH$_!#f>$!#f2$!#e~$!#er$!#ef$!#eZ&n5cstr!sY%n!s+$!#iO$g!s+$!#g=$i!s+$j!s+$k!u3&5oO2!zk07!zk59!zkA6;Q!zXI!zU7!zKF!#nY@g02VgS6Fg02WNS6G!zJ,2BO2S6HQ12Q3}!$@v%4O!ykK!ye&CQ4TO3S6IQ4GQ!t+%6HQ1:O3S6J!ynJ!t[$8f0Q4!yK'OQ6!#of$!#uG2]!#lN&3QHIO!#jq$!xpH!s+$!xgMOQ5o!#q7$6K!tR$Q5yg02X1S6L!#4x%5oQ3SO3S6MO1S6NQ4sQ1|Q3PQ!#oS%!#Hk1!s/5!#G;-!s;+XO1S6OO1O1S6P!#G47!s$+S6Q!#uf9!sq$!#IF76RO4O2S6SQ1BQ1|O1g02YQS6T!#FL$Q10Q2=!ux,!$&l%2Q6Q!w`%6R!{x$S6UO2i2o1n!x0$o!|00:!|05<!|0j!#7b&EQ1]Q49g02YoS6Vg02Z[S6WQ1Eg02[DS6X!sJ$bO2S6YQ!s?$Q!s:&`Q1a!#;V$Z!s9'aO2S6[!#<?$\g02[mS6]!#<v$49O1O3S6^!#8v+!}Gb!#ze=!x7:1<Q!#Nk2!xH7_O2S6`Q4GQ4I!~$4!txW!~1$!#ye%FQ4NO3S6a!t$2g02\YS6b!sn8!#:X94O6S6c!vEG6RO2Q4GQ!#:@+7O8!#3TB!#yi$!#:B/1E!zz$_!#:3%f2Q4XO2Q2=f4!{;&!#:B$2!#:B-d!#yW/!#y]1!#:P-6K!|,$!$Od,3GLO!#yt$5!th$!#4Pr!$Wb%2]=Q1WO1O2g02^[!s2%6!}w0!#AN$e!}v%6UO2S6feQ6LQ6fO1S6geQ6gg02`@S6h!sV%p,1qg02ajS6iQ4sQ!#O>%S6j!s4&1PQ2:O1S6kO2S6l!xx$EO1!s-+6SO5S6mf4f3g02cKS6nQ6M!$Kj&EQ6e!#QB&6kO2O3S6oQ24Q3y!s+&6fO2S6pO2S6qO2f2Q6nQ6oQ6qQ5n!sf$KQ1OQ3S!#7E%r!#R8,3R!s;$O2S6sQ5!$YG-Of0!sA$i2p1t!y2$pS6t!#7j$f2O6Q!#Ra$6sQ6rQ!#R\%!st%3O4S6uO6Q6n!tl$pQ60!s2'fQ60f0!#b#&g02cfS6v!sc$5oQ6eQ6mO4eO7g02eFS6w!w$,!s@$g02fjS6xQ!#zO$E!sE$6!$W3$!$]&-Q1uf6f5f4fCQ!#7P$35!#7P-!sX&!#7R&5o!#7R%K!s?$O2S6y!#cB%og02haS6z!sb4Q35O1S6{O2S6|!#82%}Q6y!$Q;$!sQ/`O2S6~!sI%70!sI$g02iLQ!sV$Q!s9$Q3b!}-,1Ef!$4<$!sn%!$<-$2j4S71Q1v!$=-$S72O!#E-$!$=+%Q6|Q6~Q3d!x3-!x<,!sz0!s19O!sS&3Y!t>&R!tI+k5Q1O!$>N%!#fT&F!v>%!$]K%!u_$YQ1E!v`&Q6{Q3`g02kY!$>E-!$>=&!tP90!#M#'!w_%!s>&35Q3`Q3eO<OBQ5o!zB$!sN$5oO2O<Q71Q6y!~#$!#<C-<!#<C4>!#<CtEQ!#;0-:Q1EQ!$80%f!s632!#MH%3O2S73!#n0$!#;^^!#L|$!tR$2IO2S74Q!$4j'F!#:ng!uY%!%JY%2S75Q4GQ74!t&3!#:kP5O6!uOH!s+-75Q6?O3Q6BO3S76!u]5!#;+Li2q4__x3!s4$q!s+$!#;:-!}5%Of2Q1uO2f0!#;D%f3!#;C$5!#8v%!#;C$3!#;C,77!#6\$78f2!#;MCq!#;S'70!$fT%1q!|W&3H!s+%APO6!u5$!#;QqO4Q33Q!$lM-!#;G,!}~&^!#5j&6yO2eO<!$df$Q5B!#6s$61Q66O3!#6u4O4Q!#7B'F!#7B&!$y-/Q1uf7f6f5fH!}c0=!}c5?!}cw!s%&]Q49Q6V!#Ff0dO2S79!s:1cO2S7:Q6\O3O3Q!#Fb0!~U3!s+%!~A$4O2S7;f2!~Z'O4!~l,!sG$5O2S7<f3!sG,!~lcIg02l>!}j'=O2S7=!~ch!#Yk&7=!}'&!$BF$!t0$>!t0g!#HQ%!u/%!v7$?!s}g7?!#H\+75Q!$E^$!#4gG!v-I4I!v-%76!s}'!#5G97O6S7@!#4Q$!#H[Oqi2r4__x4!s4$ri2s4__x5!s4$s!#4i6!#8Z$>Q1Ef1f4!$nJ%Of1f5O2Q!$m2&6_!s5$1vf6Q2if5Q4MO2!#@C,f4!z\%A!#5<%6!#5<+O2f9!#513!#5=Br!s+$s!#Iv0p,1AO2S7BQ3h!#I}'Q3gp,1Af<p,2HA!#J3-:!v@$!#J3s!#5L'1A!$Uc$5oO2Q7B!#5K4F!#5K+!%/-1g02leS7C!#5M%G!$v/Dp!$;[$O!$v21S7D!#61$Q1u!%}z$fl!#5z/>!#5z4@!#5zt!#fc2!#TkaI!#?u8!#>q:c!#>YR4I!#>Y-E!#_B$7F!#>\3!#R`V72Q2=f!|T&Q6d!#=x%G!$M#$!#RA@!x`$AP!sY&H!yp$!#=|%AP!#=v%!$Ku$!{<}2APQ3]Q1f!#LS4APO2!{L%!#ni&!z{$!#=q,APQ7DO4Q!{@+!$~f$!#q/'pft!#q/-S7I!z|,!&,z$!#]z0?!z|5A!#g+~!#g++!#84]!#n/1!$H6$7J!#;J&9!$Hl$!#Ye,!#;0A!{t$7!#fd'7!#fdE!#WA&!#T?$mO2S7K!tH$!zR$D!#ET%L!#g,'7L!z2&MQ7K!zf&!#g+'O!$Rb$!z1{Q1n!z/$p!z/2Q1n!z,7H!z,'Q1nQ7I!z'/IQ1\!#x4/v!z'1N!z',!&5%$q!z'0@!z'5B!z'~!z'x[!z'%OQ6B!y{WO!y{][O2S7P!yp$Q!yp'7MQ7P!ye~!ye9\Q5D!y`2\!y`7I!y`,\Q7NO4g02nVS7Q!ye&J!#KS'qQ6mQ5hQ2Wf5fCQ3[!#}D,!sP%!sp'!sK$O4Q!sk+K!sk16Q!$$B,!zX,Rf6fE!s~5K!s~+6QQ7R!{R/LQ2N!$%a,!%sw,!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!$':FS7S!~F,=f<f;fV!~F0C!~F5E!~F~!~Fw2M!~F%T!#oO+2LO1S7U!#9SXT!~V\2MO2S7VQ7U!~V2V!~V~!~V82NQ3]Q1oO1S7W!~^12N!~^7L!|l+2NQ7SO4g030C!$d7%!%{373SFRp!%%C+!y|$fsf=Q6T!wL$u!s+$!t\$5o!#eF$XQ3CO2i2t1z!va$tf<Q6:f>O6!s[0!u<%7X!%w,%!#Bk'Fp!#{$22J!#t<,7YO2S7Z!#cZ$!#d$$t!{R0DO4S7[!{U3FO4S7\!#I{j!#P]3!#Xw0!#Xl'7:!#Xu&YQ!#xV%7]!#Xo'!#YT7eO2!sl-Z!#YF5!#YH:!#dm'7;O4f1Q73!#XzbF!#Vo,XO2S7^!#VoI!~T;!$4L8!#Uf96!#d/I!$u%&7Y!#3$$_!#Yt+!$KNA3!s/1!s2$6OO1S7!$Nx%S7aO!#{_<7bO2!#3L,Q!#5@Z7^!#f$+!#|O'7@!s|$!#[wd75!#[lg5Q4GQ!#}<3!#8-W!#7$$!ua+S7!#R+A!x@%!#}A1!#[hP!#[`$!#Qo$i2u4__p!#3B$u!~+7vf0!#i@%Q24!#iC&f2!yx$Q!xd$!%G@'Of4!#iy$2O2f!%H0$!#\&$4!#\&$5Q2if3!#\&2!#9B%4!#j7-!#S=$!#\b%Q1Of5!t>&!#~m6!#\;H!%>T$u!#Sp$7Z!#sy&1v!|#:!$+U9!$2MB!#7h%!%Sb&lo!#9B&q!#To$p,5SEP_F!#]@~!#]@$!#9]?1B!#9\+!#;,%O2S7e!#9A0!#91$!#8y}!#8|,7]!#8X7!#95/!#8PN!s+$7<f4!#jn,!#jz0!#8bp6O2S7f!#8bw7@!#8JI75O3S7gQ4GQ!#j-'!#74`f!#745!#:A98O6!#7Lc!#kF$!#6XK!#6'Cg!#6'7!#6%W!#j[&!#6#;!#6&%4!#6&'6!#6&&f3O2f4!#6$05!#6$+7!#6$%!#5v$2!#5v078!#6<%Q7AQ77!#5U;!#jdC!#5U/e!#5U,6R!~m%!#4a/BS!~v%!#4e1B!#4_~!#4_$O?!#H>%!#Hu%M!#b>'!$x7$Q5yQ6NQ!$5_-Q6iQ6jQ!$5<52qQ1|O1O5S7hf?f>Q!$5<'!$4}13yO2S7iO2S7jO2f0!$4}%7j!$4}+6rQ!$4^-!$4F'0O6Q!$4%,7i!$4%+3y!s2$!$4&'Q!$3}/7hO4eO7Q!$3x/7hO4g032@Q1]!$F$-!#oW'O4!s@5APQ7H!s?7FpQ7Z!s?61BQ7eO4Q1i!v>%!#SB'k!%dQ$+01P!#SL+Af@f?fb!#Jx/G!#SL4I!#mo~!#moJP!#BlC!%>9ZQ7E!#SZG!#m_%I!#6~+6c!#mdZ4Y!#3R$!%<%$6d!~h&G!$+^$f3!#mh?!s`'!y7%!#Rn,7H!#3g&!sF'Fp!sF0Z!sF21B!sE0eO2O2g033nO!$-6$!%<z0!#nawg034KQ7kQ!$OX$3eO;Q2FQ!zo&!#32%P!#32&O3g035n!&:-&p+01Q!sB%f_O6!&:H,!s_&Q!s_07V!#_L%R!&,_&!{r,CfBfAfXO;!&-&$!sf&R!#ok,!&-8&!s@%S!#bD+DQ3YQ1Df0!$_M%Df!tM'T!tM,Q3M!%=i1!%VK>!#NQ$S7lO2S7mO2S7n!%V9$7oQ3VQ!%V+03XQ7m!%Uv1Q3ZQ3[!~80L!~85N!~8A!#^XJ!~/b!}p]!#R{2l!#R{$p!~-H!#A@%p!#A@+!%HZ-!~4G!~'-!%G'-!w|%q!#HW&Q7q!$YC$!%Fs:Q4\!t&$!|hM!$7=B:Q!%Dt>!yZ$!zR$!%Do,Q!%DjQ!{j$!|q$!}W$p!%|s'!#=r$!%D|+!s6$!%E#C!&\e+p+01V!%b;$S!%E,-!s>$!%E0%!s:$l!%-i<!%,y5p+01YO!%8o2bO2S7r!s;2hO2S7s!sf6_!%7}&7tO!%23Ap+01RO2S7u!sZ+v!so,fO2S7w!t06]!sT+x!%2d0jO2S7y!uVB`!sd+zQ!%?\4!tf+NO2S7{O2S7|!%1j&4!%3P/!wy'!%3SGp+01TO!%1i-!t]'dO2S7!%@66[!tv+!%1}%S80!%@9Ja!sb'81!%465!uZ+PO2S8!ta'S83!%4F2!su'eO2S84!t66\!sb+5!tp%6!%4qL!xk&!v1+S87!t#,gO2S8!%?z6^!sT+!%?z/iO2S8:!tB>p!%Ev$O2S8;!sg&<!se,cO2S8=!t=6Z!t=+>O4S8?!wP%p+01XQ5!xD$WQ2rf2!%<^&Q!%LJ;!#YZ-!s+/!#b[62!%Zx,S8@!#Y\2S8A!s95!%LE$@Q8BO2O3S8Cg039BQ4kQ2@!%LS%3E!%LS&tQ!si$!sO$D!%M/21tQ!tB$!%Lv%4lQ7U!%Lf%!#pq$S8EO5S8FQ4pQ2^!vT&!z[/!xu5!xJ'!wS,LO2S8GO2Q!x7$8:Q!v{1!%184!%Cz+S8HO2S8I!wE5O7S8JQ3YQ!%C8'8CO2S8!%C8'Q!%C3$5AO2Q8KO3dQ!%C$&Q5NQ8C!%B{-!%Bc4!ui$O4O2S8L!sx&QQ5S!s^%8LO3dg039n!%B^-2!%<g&`Q!%BT'8EO3O3S8MQ1fQ1Ig03;]Q1:g03<F!s-&df0O1O4i2v2b!#T&$vQ8G!}N$YQ!%BL,Q5\g03=d!w~$;Q8Df0!}57!wP/>Q8=!#42$8:Q7zO4S8N!#7MDS!}^-OQ88!w}$!}8/kO2S8P!t911Q4|Q8<!#697N!#69$S8Q!tH>!#6<,U!#6<-84Q85O4S8RO4S8SO4S8T!#5rA!#:_%S8U!#5h>QO2S8V!u`+W!#5h17wQ!#9j$S8X!#5@PS!#5@/YQ7sQ7tO4Q!#:M'83Q7}Q7~O4S8Z!#S9%5p+01Y!yX&5AQ5]!#U_$XQ2rO5S8[f3!%C938JO2S8\g03>TQ1Nf2!%,Q-p+01K!$#@-+01J!s62I!s6+!%<|,p+0!&=D$!s?%!%,Y~!%,Y%8GO1S8]!tP0F!t,,_Q1!&Cw$O!%,bMQ1oQ8GQ8MfH!%,[48!&aB$5mQ8MQ7mQ!$}{$!#|<$n!wh$M!zS+!s@$UO2S8^O2S8_Q7n!sK65q!#6/$2Q8_Q!%:v'8EO3Q!%:q$!sD$6!#YL&;Q5uQ8^!%:d0!sg%S8`!$f|%8`Q8^Q!%:Z+7UO3O4O6O6S8aQ!%:R%7lQ1RQ1!$`C&7l!%:R%:Q5|Q8\!%:M$3@C!%:M18M!tS$}Q8[O1i2w1v!yp$wQ!%:?'8MQ7nQ1fQ8af0O6Q1;Q6!$b&$w!#k3%;g03B2Q8Ig03C\g03D<S8bQ12Q4KO1S8cQ4fQ8cQ!%Ik;3Q!&wc4S8dO1S8eQ4iQ8cQ8e!#9|$fO!&:b$YO1O2S8gO2S8hQ1;Q2>Q1;f0!#9;51!#oK1<Q3Q!t<3!t@%iO2S8jO3i2x1b!uY$xS8k!uZ%!xQ,8gQ8!#VN$8k!w4$;Q8jO2!sG0!%@}$8I!~`%S8lg03DdQ8HQ8g!xn$!t}$Q8lQ8jO3e!s5'h!s5&!~\%8IQ5UQ1@!#8n$FVQ1@Q8c!yf$fQ1!#9P$V!xU$3O3S8mg03G>Q8IQ8f!t2/mQ8jQ1;e!#LEd!s'$Rp!#LJ5!#LE1N!#LECo!#LE/W!#LE$T!#LE-S8n!sA$!#LH/S8o!#6:&!#8K,!#7?48Y!#842!#h1$!#6~&!#6m$S8p!#?b$YQ!#?@$XQ2rf3!#C_;!#~y4!s8-8d!ya/q!yt5r!#C4&r!{1%sg03Hh!%h[&tQ1kO1S8t!#Bp,q!#Bp%8fO2S8u!#BZ/!ud0!#=c,8O!up&8jO2S8v!#=K%S8wQ8PQ8S!%Wr$8pO4S8x!ur%!|A3!#BY$?O1S8y!u7+2S8z!vA5O7!#BX0sO2S8{!#BX18IO2Q8{!#BX3s!#BXAu!#BX'|!#BX/sO1Q8|!#BX$ITS8}!xW$;!#;S%!v@8!s+/7~Q7}!#?:$7yQ81O4S8~!#ADDTO2S90!#=e&9!#99$;f0O2S9!yo%!#AQ-lO2S9!%fv08UQ4|Q83!#AQ7O!w%$94O2S95!tX>!#AT,VO2O2S96!#AW&!#@7%S97O!%]HD!#D>&51Q7v!#A$1!#Cp'S98!#A$PT!ta%9!ta+|!#ED$9:Q!#DV'8W!#CQ&!t1%;!}9%ZQ!yv%YQ2rf4!&D],!#@y$p!#4v$f0O5Q60!#4w/8oQ!{0'!za7!#N]9!#NB6!s23!~N/!~T2<Q!'=/$!~=+9!%UP,S9=O!~]39>!s95?!~p&9?!~p$9@g03K<S9Ag03KhS9B!~{-QO1!~x,!ss$!%tx+!#3;-!tI$!#O,+1tQ9<O1S9C!#O5%9C!t:%DO4S9E!#3Y5!#3/$!xbD3?O2S9!%p-'9G!#In'8QQ8R!zA'!#6`+!#=/4!#3d/9H!#3dC9@O2S9I!#3d2zO2Q9I!#3d29@!#3d@!ur$O!|~$J!#3d-!s^$9JO3dQ!#3_F!#3@-91Q8v!~h&S9KQ!~^2!ve+9!#[V&!~l&95Q!}j,!{v,!v0%!{v;g03LTS9LQ9BQ8j!#Pw+9DO3O3S9MQ9F!#Ev%9!#Ev-!#@#$jO2!xx%!#@E-i!s9&g03M<S9NQ8j!yH$D!#F;$!sF'6!}9%!#D$&NgS9OQ5XQ8bQ4l!z5&!#Vu$!s/$!z,%PO2S9QO2Q!#C1,3FO!$xp$xS9R!#BD&W!sH+Q9Of0Q!s[$!sP,!#Bk21V!sH$O2Q9R!#Bk%3F!uL/!ug%1WO2!sO&S9SQ5s!s_+!#A]&9S!t4$!#Bi&9OQ1W!tK,eQ5Xg03PPO6Q!w:%5X!w:-P!w:%TQ9NQ5X!vS$PO3!t&,TQ3F!#BahUp!#h,&!#Bf2!#Ba1O!&WRC0!#Ba/X!#Ba$U!#h$2X!#B^09U!{40!{L5!~g&!{>0S9V!{AE!#7NB!#I<1!s%4!&:y&S9W!#6h4X!s95Y!#6{&!$D#$9ZQ9AQ!#6q-2J!#6q/X!#6q/!&+k+tQ!t?$2O3Q9PO4S9[!#6S/!uq%!s2&!#<=,!#;Y1!#6Y$3FO2S9\!#;d'O4S9]!vQ%!#C'5!s%/<Q!'C<&!u\1^O2S9_!#3O6!#6Y0ZO2S9`!#6Y19HO2Q9`!#6Y3Z!#6YA[!#6Y'a!#6Y/ZO1Q9a!#6YJ!s+/85Q84!#[N%PQ8U!#m|FU!#\&,vQ7z!#C#0mO2!zv7W!#B|7P!#lbNWO!#]L-!#B&&O4S9b!#]FB}!#Bs'8O!#\u2s!#9P'c!#BsP!#_+0;!#Fp$9d!}o,7vQ92!#]{%O!#ed%[Q!yL%ZQ2rf5!#Bm59TQ3F!#Bm69UQ!zr'!z77!#Mk6!#TR-3!s%R<Q!$N,&O1S9!'O&=S9!%K33S9g!~c'g!~c%hg03R4!~B7f!~]-2Q1<Q3D!si%i!sE$eO1S9jQ4iQ9iQ9j!st%kO2S9l!~m&!v3'3!#=m7S9m!}G1hO2S9n!}G3_O2Q9n!}G4h!}GBl!}G+o!}G0hO1Q9o!#M`$R`Q!}F5!zq/!z6/!yU3\!yU3f0!yT>X!#X/%9_Q5UQ9i!s2$kO3O3Q3Hg03THQ9^Q3G!vj$!#YZ$EQ3GO2O5O4Q60g03Uo!z01mg03WV!#;0&RNGQ1EQ!#V@+Q9m!&_b+l!&Aa09!u$$kp+01j!&k=%7{Q8jp+01!|O$fQ3Fp+01dp+01cQ9FQ99Q90Q2kQ96Q8Vp+01aQ7uQ82p+01`p+01!t7$^p+01!xe$\!v3$OOp!xq@pQ3!wE$9m!wl%!s1$Q9pO3efN!u0$!tx-!to/!tl,!tZ$!tTA!tR$!tO$f!up$Wp+01!u;$Up!#['&!#?H7p!#[0/3?p!$`h'p!&Dv&!&Dq86n!&x/%!',j%!$45+f4O3S9q!s;$!'G3+!s;$rQ!'-<'4!$bO&S9sQ!'?B'4!$3A+S9tQ!'9R'4!%+l3S9u!sE0!%;X4S9v!t=/!$mT%S9w!s9+!$ng%S9xO2S9yO2S9zO2S9{O2S9|O2S9}O2S9~O2fKQ6nQ9qQ9~f7!s1$rQ9}f6!s1$sQ9|f;!s1$tQ9{f5!s1$uQ9zfA!s1$vQ9yfB!s1$wQ9xf<f!&;0'!s$'!'%>~!'%>Z4OJefJf>f?f:f@!$5u/OO4S:0!$5x2QO4S:1!$5{f!%h$p!%mk%!%-T&S:2!$6M':2!%fpF38Q1v!&V/$2S:3!$4D-!#5k$bp!&C+$!$4Ip!'3c&Q1DQ37g03YUf1Q1aQ1af0Q6zg03[OS:4g03[i!s>%O2S:5Q1g!$6N'1V!%r#$:6Q1t!&MY$:7O2S:8!&f/+:4Q3]Q1vg03\@Q:5Q:6Q!&gq83\b!&gq,Og03]B!tG$V!#7x%!t:%9!s:&:9OBQ1gQ:7!sE&:7O2O<!ya0Q!$<X4S!$<Xe!$<R2!$XA$!y],!$;3D6>Q6>!%BX-!u3$!$;s&!yI9Q:8f0!xsqO4O5i2y3MI!&Us$!&m#$1Q4!zX%:O2Q!}@%!}0f!vS_!|s&!%1V$?O2S::!vKC!|b$!sS$!vSs!v1~!v1N!y^%::!y^$S:;Q4GQ!%I0+!v4?OQ3?!|Z&<Q3=!v?v!t4+!&%:%E!#>C&O2O1S:=O2S:>!tI$e!sR,25!sO0S:!xV$@!sM&!zE~!zES6H!w+C3x!vqw:=Q2B!vQ&:?!s2&!v6~!v6M::Q4GQ!}JH3?!}J~!}J~!}JH!}<%!#4U%@!#7wD1vQ:<!sP$!yFx>!t%$!yF%@!s2&!vFl!$P|Z!$Pq8:2!$PtG!$[9+S:A!#BF+A!$P4O24!#BR$f0!%Ii$Q24Q:3!%kI$!%`t0!$P#'f0Q3hp!#MF&E!&0AN!wtH!&2[&p!#wM$S:BQ1v!s3$!'$L$2e!ts$!s<,!'AU$!x=q!#G>T!x:\6!%5~';!%$c,S:C!xB,C!&/TG!x9$28f0!'DC,:3Q28f1!s8&!#Gv4!'Z;$!#Gvr!wQ~!wQ~F!#4_+2g!wQ0D!wQ,D!wQCS:!|g2!ss%!|h/!s8&!wT/S:F!wW%^p!&g/$!wWr!|c/!&1,$!s0$!'I:%!|Jm:EQ!u@'ap!&nz$!u@~T!u@+T!u@'fs!~f~!~f~!~f$!&;2+@!%fI'!${&-!t&`!%TB+!#3TRD!#3T2!&R@$!#3T4[p!&rN$!xaqOnO:O5ODODi2z3sfE!s=$zODOD!s0'i2{3sfA!s5${i2|4Heqm!s4$|i2}2m!%CT$}i2~2ST!s2$~i302WMpB2130i312MU!s2$1i323dSC!s3$2i333dH!tz$33i342HS!s2$4i354FRh!tv$35i364SSP!t4$36i374SSP!u|$37i383DIG!s3$8i393PA!u,$39i3:3AP!t8%:i3;2BY!s2$;i3<3VA!uD$3<!tW'=4dHPQ!s4$=i3>9diet_hull!s9$>!tq'?5Hl_st!s5$?i3@5Ha!s5'@i3A5Hn!s5'Ai3B2CH!s2$Bi3C2MI!s2$Ci3D2HB!s2$!w%'{O8i3E2NX!s<$E!''VPt!'pV+!#|V,fn!$@6CP!''V+wO2ft!''V/w!'II/M!''H9oO!'II%!#e=$!''E+!'IDAp!'HZ+!&lo%t!#rf$e!''83v!s?$!'Hn%Q3JQ5kp!'o#3OOfzQ2pfyQ2rfx!#lC,7S:GeQ:Gei3F2L!zB%Fi3G3LZ!wI%GpB013!un$36!&,w$n200100001012!s/$00i3H1H!sK$!s+%<!sQ=!sL-;!sLG2~!sL+1!sr>5!sLH0!sLH1!sLHC!sL=i3I3FI'!v`$Ii3J2Hu!sY$Ji3K2XP!s2$Ki3L2Hc!s2$Li3M2Hw!s2$Mi3N3Hfl!s3$Ni3O3Hi4!s3$Oi3P3FOK!s3$Pi3Q3FRM!s3$Qi3R3FPC!s3$Ri3S3A!sM&Si3T2Hk!s2$T!s+$:!s+$!sx%9!s+$8i3U3LOW!s3$Ui3V2FI!s2$Vi3W2_!}Z%!sD$2!$1A$!%v-$!%u~$6!s+$7i3X2p!u&%!&5E$8!s+$!t/$2:i3Y1!ux%Y!s7$>!s+$?!s+$@!s+$A!s+$B!s+$!#sp$!uC$2D!s+$E!s+$!&5#$!zP$2!y1%!tu$2J!s+$!uf$2L!s+$!v4$2N!s+$Oi3Z3x1!{%%Z!s9$!wG$2Qi3[3x1!v$%[!s9$R!s+$S!s+$Ti3\3x1!x`%!#:9$U!s+$V!s+$Wi3]2H!xx%]i3^4fue!uv%^g03]e!#3[%!+~S~!+~S~!+~SNOXeo").
Qed.
End PrintfCore.
End CANSEC1.
