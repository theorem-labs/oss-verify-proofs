(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import Stdio_kit Stdio_kitI F_syscalls StdioFiles MonadF MonadF2 RtCells Strnlen_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import Printf_zfacts F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_printf_core_flags () := KReplay.lz_vm "#$nDI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!tA:?!s<2>!tQ$!sE+=machine_state00I!v@=Z!sD/!tU24list00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5AsanWDF_printf_core_common7ctx_all!tg=uni!tg~!tg<4finvC56Stdlib6ZArith6BinInt1Z2le!zI>Z01!sD@2!s~<3addC9!uasSpec6Prelim7zlength!w625Logic2eq00C!}<@;bv_unsigned!sj83and00!vW>t!xY=prod00!uvt6C!x@$<P!xS%model;parse_flags!yr~!yr93sfx!xq=lorK!vAA1C!w@8notK!~>A1!yr~im4znth!x+~!x+,8flag_bi!uf=!#6U&2!uhuLibA5ExecF4evtF!yT~W4AImg5asegs!u>t3Lib6MState2MS!t,x5Frame3mkR!#3[@7Z_to_bv!#63?3!yp{8PropExec7seg_rom!}Q<6to_nat!}q=sub!#54;3nat!#@O-!#6v1!~23!s_,7nat_indK!t$@!~r96eq_ind!#=m~!#=m8sfx_nilC4!vI&9micromega;ZifyClasses7rew_iff!w8=of!w8$!~E<!#:l$!wX=max!tRB5mkrel!v\87iff_sy!y#44Znat5Nat2Z7inj!u8$!t3Dapp!sK68ZifyInst@!u`%_!yy%_eq!tC>9is_nonneg!uo<8max_spec!#>#8or!#=:=>pow_po!t2D3pow!t,84True!t/>:pow!t'&!#:OA2I!vQ5:ZM!w%,!t#$!{8$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol!#Dj-!~G72!u]N1!sR66VarMap1t03!sD@2!sD@1I!sD?!wQ75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!t<<4kind!u|8!t\36!sJF5!sJF4K!uLL1!xw>5PExpr!sI8!st13Op2!tg8!sp24!sIE2!sIE3!}e=unit!t~K!sMJ3!w6F3!y1<8B!sJ&!sH6!|>-CZ!sT$Checker_sound!#Kh<bool!#=[3!sF31!t@A=!t@0!sR6!|V&4find!#:68f_equa!#:S89False_ind!#98=8inj_succ!#C~w3Mem7mem_inv!#E/}5munch!#@j~!#@j71W!uJ~5wmono!t/x4Step8rw_cell!#RS~!#RS88hi!tH&!#K1}stk!{8|8bytes_at!#RA{F_fmt_fp_lib2zb!wi~W9F_pop_arg7va_area!t<~W:F_syscalls7got_sspI!xtxCells4cell00K!t0~!t0$1!vQ~!vQ/9ssp_guar!#O-~!#O-89zb_!#My%!|exArr;u64s!t3~!t3$4u64s!#;u13Nat3mul!#[hyStepF<sf_evtF_stepK!#oFC1!#Xv@D!#Xv%_obligation_1K!#ni?5Instr5instr08!sRHaluop0!s~B!#oi&4tree02!sSO1!#`CC1C!#orX:fetch_word!#C%A2!t0Z8is_ecallI!w<M0!#sSADecodeC:d!s-$_any!{mx8!zO$ast8sf_congTK!uzY>!#sx&result!wt=!uV%3Sem5alu64!#vSH4sext!#FX78eq_trans!#a@~pExec8alu_addi!#Bg|D!#pT&_!~3'add!#Y$;7add_0_rK!#Ye<1!#8k~!#8k7;z!#AH$read!#BT{2wa!#`l=u!#b@B6mkapp!#vo+5!sh$8PeanoNa!#8R+!#`pA!t7$!#}6Xov!v?$_!vJ$!#e_~!#e_8fmt_rng!|_<ind_r!|_~!|_%6!{E$i!#:}@9bv_!{z%!#30Izext!syA:bv_extract!#ms=N!#9hL6BvBase@le!x?%_to_wor!{f}3zxb!t'|Azext!v?'!uG$!vmA6!#4U%!yE~!yE$9b_addsext!#;Q~st<sf_load_goal!y7,5Lists7ListDef6Forall!#yA~cF6acc_in!#Eb~=rng_acc_litZ'!udC!$3x,!sG90!#EOM6!sRHmsize!$$2u!xa0?sf_install!xi$I!#@KC4core!ueC!sO,1!#4kH9bvmap_se!{I~Fast7sf_ref!#LT~FAeff_fp!|Y%intro!vKE3eff!$,fv!td,;sf!{U$co!#bdu!#4`24v_or!x8x7ZBridgeBinr64!$6;'_lit!t>~ge6zr_lit!#m'D7!#PdM9!#?P~!#?P$alu_or!#4KM:!sRN5!sRG;branch_cond06!$$J;4negb!#33H6bv_ltu!#30~!#O~+1!#<b~!#<b$!v?&pc!$:d=tb!sC<4land!{c~geA!|u/_!t=$!#Gg65proj!#rM+4Bool!s'$=negb_true!$-]@ltb_ge!#J4~=!$;>%zfacts>!$;?&_rangeC5!#G:'!#G2%6IntDef!$Dx%!uj76eq_sym!$+#75False00!vK=2!ub~!ub27sp_test!#oP~!#oP8sfx_cons!ub~!ub2E!$Ee,!tI$_none!#F/~7evtF_eqC3!#JO$7tactics<!#z:%_helpI!#O-Htree!$Na~!vL3;lor_bound17!$5X<lor!x?$!~=6>!~=$f!#|W$!~>Cl!z@~!z@:;land_M64_i!#Nk~!#Nk$6v_sllw!#PH@8bv_swrap!vJ=shiftl!sF=modulo!#bKH32!#?{M3!szFlow32!vi~!vi&w!vi$!#?wM=!tb~!tb%5v_and!vmN:!ta~!ta%7alu!tcK!#Bk/2!#BMLeqb!y,E2w!$@3<3eqb!#@2~e;zr_!~F$lit!#d459SatDivModCZ_mod!$Ag%!$BsB7eqb_neq!#74~!#7409flag_som!#A>~!#A>15flagw!#=6~!#=6B!uf$!#i2@;!$LL%_rev!wU~!wU8none!$<,E!#<,<6eqb_!y]~!#;A:6u8!{w$!#k/~!#k/7S_FLAGS".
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
  Hypothesis SEP_F : ((859352 <= Fp /\ Fp + 232 <= 886264) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((6797312 <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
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
        [ match goal with H : rw_cells _ _ 854760 _ |- _ => exact H end
        | match goal with H : rw_cells _ _ 6797304 _ |- _ => exact H end ]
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


  (* [comment removed for export] *)
  Lemma L_FLAGS : S_FLAGS.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_flags ()) [] "#/yUp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%[g002;Q!tS$2gS1;!tJ$!tB&<O1S1=Q1:O2S1>Q10Q11Q!tI%?O1S1@!sf%3LS1A!sD'!tq$BO1S1CO1pB1!ua$Dg003nS1Ep-0!s:%g0055S1FQ!s%,:Q1Fg005SS1GQ1FO1g0063p,2RBp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tOPg007lS1Hg008LS1Ip,2Fpp,1Bp,2BS!u8-!u-m!t|Pf9OJg00:BS1!s-$^S1Kf8O2S1LQ!s8$;<S1M!x~$f8O2!s:&ZS1Nf:f9O2g00<7Q!vI%mtO2S1O!s;$=\S1P!x=%>6S1QQ19f7O2f8O3g00>`S1RQ1JQ1Kf:!sV$?;S1Sf:Q1MQ!{m4!s%48!z[%TO1!s$5S1UO2O2S1VQ1VQ1Pg00?WS1W!yw$!yl%O2S1Xg00@7S1Yg00AhS1Z!u7%Q1Nf>f=O2!tc$C]S1[f<f;!s6&D:S1\!so-f9f8O4!uH$DZS1]Q1P!sA,g00E3S1^!tA%3O1!{L-!s%%!ux%NfEfDO2f4O2Q1Sf4Q1OO2S1_O2!su/@Q!tq'f5O2S1`O3!sE$Ff5g00ESS1a!sE&6O2O3S1b!sE$A!|U'G5S1cf6!s2$HcS1d!te&S1e!tW'KfD!tQ%DQ!vb%g00IES1fg00JfS1g!}:%fKg00LMS1hg00MlS1ifbg00OKS1jQ19Q1Np,1qg00P1S1k!x&4;!#3#%lO1S1m!x$-2S1nO2S1o!~+,Q!sx&MQ!#4D%2!s/-!s28;Q!#5}$pO1S1qO1S1r!y;7!y?%sO2S1tfaf`!t7-r!tY%u!tJ1!s%z!#6d%vO1S1w!te'xO1S1y!u,;!s$9S1z!u-%{f_!u0%!}{%|Q!w[-Af9!|%%}f7f6f5!uY-3!sd%~!s9-7O1S20O2S21f[fZfYfXfWfV!t+&EO2S22fUfTfSfRfQfPfOOOfN!sg-!w^+!s%%!wp5;!x342!v4-23O1S24O1S25!s7%6!ud+27!s1,8O1S29O1S2:!s;,;O2S2<fMQ1dQ1:O1S2=fLg00POS2>Q1gO1O7O4!#:#$!s+;i202a5pB1120i212a4!s2$1i222a3!s2$2i232c'!s2$3i242k!s2%4g00R8S2?g00RXS2@Q1OQ1NfAf@O2O2!}<$S5S2Ag00STS2BQ2Af0!~P%2Af0Q2?Q!s[+BfA!s[%O3g00SnQ2A!#;z0!s%+J!x:'f6O2S2C!#3f%Lf7O2Q1O!#3X%FQ!#75$5O2f6O3S2D!~`$LQ1Sf8!~Y&S2EQ2E!sU$XQ1YQ!#5v-P!#5f$Q1[!#8Q$S2FO2Q!#5o0KfJO4O3!#5I;VfA!#5I&!#5?1QQ!#52$bQ!#4H-U!#4H$U!tm&Q1fQ!#4>'\Q1hQ1ifsQ!#3B0tfrfqQ1uQ1{fpQ1|Q!{^,~Q21flfkfjfifhfg!{;&VO2fffefdfcfbfaf`OOf_Q2<f^Q2=f]Q!yQL!yK%!yE%!y?%!y9%!y3%!xT&>!xT0R!#9l$O1O3!uT0T!uT&k!uT4jfi!uT&hf:f9f;!~J+!~M'SO2f>O2O2f8!uj&!uP+!#3,'=O2f^f]f\!~C'OOfW!}|42!#4i32Q!};,!}&%G!s1,HO2S2IfVQ2=fU!vU/i253Hkk!u~$5i262HK!s2$6i272PF!s2$7i282Hb!s2$8i293Hfl!s3$9i2:3Hw!vd%:i2;3Hp!sq%;i2<2H!s2%<i2=3x1!}o%=i2>3x1!wE%>i2?3x1!wX%?i2@2!sr&@i2A1!t?%Ai2B2!t>&Bi2C1!s{%CS2Ji2D2kkpB012D!}79!}$+K!}$,2DQ!|Z>O!|Z&!|Q6JfI!|Q@UfAO2S2K!|T8P!|T8T!|T%T!|T7[!y~&r!y~4qfp!y~&o!|T6!|R+ff!yh&UO2!|R/f_OOf^Q2<f]Q2=f\!|Tqg00TOS2L!|Z0Q!|Z,g00TnS2M!v8'!wD0Rf>O2S2NO2!sE,!wl&f0Q1[!#D9$S2O!wc4NfMO4S2PO3i2E1l!y'$Ef2Q!#Cu%g00UJ!t6&2Ng00WCS2Q!u$%Q!t{'g00WjS2Rg00XJS2S!#Gl-2TO1S2UQ2NO2S2VO1S2W!#Cx&Q1Kg00XjS2XQ1KQ2VO2O3S2Yg00YGS2Z!#8n&PQ2AO1Q2R!s]%O1!tK$Ag00Yl!sp&2Rf1!sI$f0!#4#$PQ2Af1f0!vW$ZI!s1$2O3i2F1y!u[$Fi2G1x!s1$GS2[Q2L!tR$B!tf%O2S2\Q2W!t&$XQ1Kf0O2!sS']!wg$Ff0!s7%Q2UO1S2^!uZ&_!vT$ZlS2`!sd$!#;&&2?!sZ0RQ2]g00[QS2aQ2VQ2_!tK&2!{h'F!s=%O3eO<O<f0O4Q!v:$\>S2bQ!vw%c!{w%Q2UO2S2dQ2bQ2SQ1:!#M+&O2S2eO1S2f!sO'RQ!s7%gO2S2hg00\cS2i!sA$@Q2UQ2!ur$jO2g00]ES2k!}+$S!sG$j!th,X!s7'S2lQ2jO3O2!}U&2j!v^$!sO'lQ1KO3!~z%X!t5,1NfVfB!{C$2!#Mt$]_S2m!#7P&!#Ap%n!#F50<O1S2o!#7B&pO2S2q!tj'nO2S2r!u\'pO2!s?%g00^GS2sQ2n!s<$S2tO2!}R/S2u!s['!si$vg00^dS2wg00_@S2x!s`%f1O3pB0000i2H2Ha!x5$HS2yQ2vQ2w!si'!t'/!sF$zQ2mQ!u>&8O1S2{O2S2|Q!ty,{!ty'Q!tt&!sH$}!tt3~!t7&!t_&{!t_,!tY&30!tY1}!tY231p-0Q!#8=+Fg00_dS32g00`DS33g00a0S34g00a\S35!sI%bES36!x8$LO2S37Q!s?+nS38!s1%c!#QK$k!#HM&39Q!sZ$g00d8S3:Q3:Q2L!w|$3;O2S3<O3S3=Q!sf$Q!sT'!sL+2S3>O3O3!}r$dWS3?O2Q1^Q33!~:%G!s0$g00eCS3@!t6%eaS3AQ1Ff2O2S3Bf1Q!s@'f?S3C!#5C$3!s;%!s+'!sV$4O2S3Df4Q!sK&O4S3E!s5/O4O4g00f]S3F!#5j&g;S3Gg00g_S3H!s;'hJS3IQ1HQ1Hg00hiS3Jg00iIS3KQ!sL&Q!sG'Q!sB%mS3L!sB:jQS3M!sB:k5S3N!uT%k`S3OQ!#4b&3Pg00lCS3Qg00ljS3R!sL%mMS3S!sL$3O2S3Tg00n0S3U!u}$!s?%2!x'+V!s9';!s9+WO3S3XO3S3Y!v'$nSS3ZO7Q!tp9Q!tk$!sl-p!sl%[g00o3S3\Q3YO4Q3ZO7O7Q!ux9!t%BYg00oZS3]Q3P!sq&g010AS3^!s]7f6O6S3_!t>$1dQ1HO1Q3G!tFVPQ3\Q3[!tA&!sr,!s[@TQ3]Q3X!ui'8O8g010e!sY,JO2S3`g011Gf0f2Q2Bg0129S3ag012YS3bO2S3cQ1PQ!s9$39f0f2O2Q3bO3dg013e!xq%f1O3O4S3di2I4__ffpB212Ii2J8__varmap!s8$Ji2K5__wit!s5$Ki2L4__x1pB012Li2M4__x!#;6$Mi2N4__x3!s4$Ni2O4__x4!s4$Oi2P4__p!s^%P!#3f1Q!#92/@f0Q1Nf1!}W%eO2S3f!#8t&f3Q3f!#99,3f!{5$f4!#8l$!#>j%f4O3Q1Jf2Q1Nf3!}o%g!#5}0pB112L!s+$M!s+$N!s+$O!s+$Pf0!t=&5Q1KO3S3hf5fHf\Q2Uf6f9O7i2Q7__arith!v6$Qi2R7__sat33!s7$Ri2S!s7&4!s7$Si2T!s7&5!s7$Ti2U!s7&6!s7$Ui2V3z32!s3$Vi2W3H!s3&Wi2X5cstr0!s5$Xi2Y4cstr!s4$Yi2Z4Hkk!sB%ZQ1JQ1OQ2NO2eO3O6!#Ce'!#C/&Q1[f=f<!vO%!#Ch/MfL!#`i$14DS3i!s]$!#DR&XQ!#b-/!sZ+0f0i2[1pi2\1zn200112[00012012\12Ei2]1e!xd$]S3j!t@1Q2O!td'O4Q2Pf0!t~&!t3'!sB%fMO3Q!t^&F!tY6Ff0f1!tJ7!tE'k!tE21[f?f>O2S3l!tN-!v'1OfNO4f1!t_&FQ3lfO!#Ee+[f@f?O2fP!s9&!u#2PO3Q!#HO-^!vS0Q!#de00Q!#d`F^fJ!#V=97!#Lg7]O2Q1Sf]!#Lg6d!#Lg%{!#Lg3zfy!#Lg%x!#Lg5tfsfrfqfpfo!#Lg%^O2fnfm!#VW+OOfgQ2<ffQ2=fe!#Lgl!#NuRfBfAfC!#Uu3ZO2fFO2O2f@!#O352!#O+7I!#O+8126i2^2NE!s2$^i2_2s!#55$_!xO1!xm,!xUF]fI!xU9!sl,!x[6\!x[%\!x[7c!vM&z!vM4yfx!vM&w!x[6!xY+fn!x[&]O2!xY/fgOOffQ2<feQ2=fd!x[kg014aS3m!u<0Z!u<&q!u<4!zK$!u<$nfAf@fB!xc4YO2fE!xc$?!uR&!xa+fe!uR&DO2S3n!xk/f^OOf]Q2If\Q2=f[!uU/f1Q2B!w`3O2O1!#Oa%6!s+$^fQf0fGf6O8i2`1H!s;$`i2a2_!s2%af0O1pB212`!s0,!s+$7!sF$5!ss-!s8%8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$CQ2AQ2JQ1!#Zl?M!#ZlJQ!#Zl<LfK!#Zl?W!#d?;R!{K8V!{K%V!{K7]!y5&t!y54sfr!y5&q!{K6!{5-!xw&WO2!y/%!xz'OOf`Q2<f_Q2=f^!#ZipQ3:f?O1!#Zh/S!#dD,!#Y7'3:f@!sN+!#Rs$T!#:`$oO2S3pO1S3q!#:=+NQ2R!sW$!#oO'!#SY%3pO2O3S3rQ!#Y'?[!t?'!ss$f0!sn,!yZ$GS3s!t0&O1Q2`!#Y\$!xW&3:Q2RQ2RQ3sg015@S3tf@!t^'!#W_%!sa%2O<Q3qQ!#Xt$2^Q!uB%u!sy%!#X_AQ2aQ3pQ3u!sy&3u!#D-'!s=$!#XZ-3rQ2bfAO1!#X$'fA!v2%cQ2dQ2fQ2hQ!#X$-1NfX!#Vq$S3vO2!#Eu/!s7$1!#X%,3vO2S3wQ3v!#En-v!#X%-3w!#X%;YfC!#X%'Q2qQ2uQ2yQ2zQ2|Q2~Q30Q31p-0!#GW21FQ32Q33Q34!#Sm$!#Rw+3;O1S3xO2S3y!sB'<Q!#S-$Q!#S#8!#RK0!s+%!#Rg%5!#Ra/5O2S3zf5!#RR-f2!s4,!#SS&Q!#SN9D!sa/!sm1O4Q!#S<%!#N-;!#R{7!#O|XPQ3QQ3R!s2$WQ!#R=%TQ3VO3S3{O3!#Nu&!#P397O6!#QF=!sZ98O6S3|!#RgG!#n<$<O1S3}O1S3~O2S40Q3\!#Qz+S41!#QZg]!#QZ6!srW!va%[Q!#Vb%!#|O'42O3Q3\Q40!#RiP{!wh$W!ue+3O8O8O8Q3`Q3d!#Qc$!#QW$!#QN$!~z$L!s+$M!s+$N!s+$Oi2b4__x!#<8$b!s+$Pi2c4__p!#4z$c!|l9!#QH12Q1Nf0f!uG$4O2O2f5!~J$f!#J=%f4!#P7$45!~&%J!#Q<$!#QI'Nf5!v2/6f6O3Q1SQ3g!|b$47!#969!#QX:!#qp$P!s+$cf0Q1J!#3Y+_fIO2O2S48!#42,f5Q48O3f5Q2RfKO1Q2UfIf_f6f9f:O:!#Q{$!#Qp$!#Qe$!#QZ$!#QO$!#QH$!#QA&d5cstr!#@<$!wP%X!s+$Y!s+$Z!uM$o!$1I$49eQ49fMQ!$7l~!$7lYWOJQ1Rg015dS4:Q1gfX!xA$g017ES4;g018f!u+31q!t0&2APO6S4<!tD$fXO3!s`%:YS4=Q1g!s=2<:S4>!t1$!$2J%Q!$2E2vO1S4?!#i#%4@!y=%Ag01=]!vJ&!vFm!v<&O>S4BO4!tp%?WS4C!tp$!uW$Q1n!s@'A6S4D!s@&1Ag01BXS4E!#qm%1!sL'D@S4F!sc$!w%,!ut$Q!uo&g01EnS4GQ32g01G]S4Hg01I?S4I!#BX$g01JaS4JO2!#Gy$4HO1O3S4KO4!sj'Q4JQ32Q4HQ4I!u=,!sT0LO!}U$!s$,!#DU/X!#DU%o!#DU3nfm!#DU%lf=f<f>!#Jd3WO2!$,l$f;!#Dk%h!#DW+!#Dk%@O2!#J]+f]f\OOf[Q2IfZQ2=fY!#Ja/NQ!z4%Z!#>s$4;Q!yd'[!vW&!y_,[!vi/[Q4AQ!x$&Q!w{%[!w{0Q!wv%[p,1AQ!wq2Q4F!sT$!wl9[Q4GQ!w8-[Q4JQ!vr7!t~0\!t~4\!s{/\!t~5\!t~7\!t~;\!t~<\!t~2\!t~7!$/`T!#PV9[!#PV3!$/v-3n!$/o6I!$/o5f0!v\/^!v\4_!uY/_!v\5_!v\7_!v\;_!v\<_!v\2_!v\9!tj0`!sg/`!tj5`!tj7`!tj;`!tj<`!tj2`!tj5!xF0`!xF&w!xF4vfu!xF&tfEfDfF!xF4_O2!#;y$fC!xF&pfo!#]m&!~8&HO2!#V4-fdOOfcQ2IfbQ2=fa!xM3!vO,b!uL/c!vO5c!vO7c!vO;c!vO<c!vO2c!vO7!sS'd!tV5d!tV7d!tV;d!tV<d!tV2d!tV3!#bhTfIfHfJ!w}4cO2fM!w}$G!#b~;L!#b~8I!#b~5f0!u$&f!v;5g!v;7g!v;;g!v;<g!v;2g!v;5!tA'h!tA7h!tA;h!tA<h!tA2h!tA1!wT0h!wT%p+01@!wW4~f}!wW&|fMfL!$F6+!wW+gO2fQ!wW$K!wW&xfwfvfuftfs!wW&PO2!#b6+fmflOOfkQ2IfjQ2=fi!wW3!v%$j!v%7k!v%;k!v%<k!v%2k!v%3!t&'l!t&;l!t&<l!t&2l!t&/!w'0l!w',D!w'3p+01Cp+01B!w1%p+01AfQfPfR!w44kO2fU!w4$O!w4&|f{fzfyfxfw!w4&TO2!wF'!w<%OOfoQ2IfnQ2=fm!w43!us$n!us;o!us<o!us2o!us1!sd$p!sd<p!sd2p!sd,!vW0p!vW,H!vW7Gp+01F!vW,EfUfT!$N<&!vW-oO2fY!vW$S!vW%!w+$!{[$f~f}f|f{!v]&XO2!vo'!ve%OOfsQ2IfrQ2=fq!v]3Ffr!u[<s!u[2s!u[/!sK't!sK2t!sK'!u~0t!u~,L!u~7Kp+01J!u~,IfYfXfZ!u~4sO2f]!u~$W!u~,E!zV$!zF,!v:,!v2&\O2!vD'!v:%OOfwQ2IfvQ2=fu!#6P7v!uN2w!uN'g01LR!z#'!#cq%2SQ1C!z>/2S4MQ2TO3S4Ng01NM!v~+!sY0g01P2!sA,O2S4Og01QPQ!$2u$!s%,xO1S4PO1S4QO1S4R!#N2$SQ2eO2S4!t7$Ug01QgS4V!w=,y!w:&Q!w:7Pp+01O!w:,Nf^f]!$JO&!w:-xO2fbO2S4WO2S4Xf\!w@,J!wr$p+01Hp!{4+!wY$!w@&aO2S4Y!wf<f~f}OOS4Zf|Q2If{Q2=fz!wU'g01SPS4[Q1?!$;/,!$[Y4!$Vd,4@!$Kp,4\!s3,!s9']g01T3S4^Q1?Q4]O2O3S4_g01TfS4`g01URS4aQ4[Q1=Q1MQ24O1S4bQ4^!s7&!s{$2O3!sI,4?O1S4c!sI&4c!sz%d!sG$1!sg&eQ1KQ4^Q!s/$!sG%fO4S4g!uO$!sI$hQ1hg01V>S4iQ1:Q!s+@g01Vk!$X@$4jg01WXS4kQ1:f}O2Q4jO4Q!s5%\!s50!x^$O2S4l!sr'j!s?,E!sQ&S4m!sV+,2gpO2S4n!tP1!s\-I!s\+o!tA&^O2!sN6B!sN+pO4!t^/QO2S4q!u^7!sd&Q21!sb+r!s9&1{O2S4s!t66D!sR+t!t4'Q1tO2S4u!u:<G!sZ+v!u:&_O2S4w!sQ6@!sQ+x!#f~%2=!wp=!u8'1~!s]+y!s9'uO2S4z!sP34Y!sP&!wI-t!wI${!u5<H!t'+|!sl'XO2S4}!sR6A!sR+~!t2,Q1oO2S50!u9>p+01J!sb'51!s;,NO2S5!x_7C!sT+3!x]/PO2S54!t2<F!s\+5Q!u74f!ve+56!wD%O4f!$d$'!$bh,!$WI+O2S57!#3]1O7Q2BQ1AQ1@O1S58!t'$@Q4_O2S59O2Q1PQ58g01X:S5:Q1gQ2IO2Q59O3dQ2B!$9Z$Y<S5;O2S5<Q!$9m&Y\S5=Q4_O1Q5;!sR&1AQ1Wg01Z\S5>Q1FO2S5?O1S5@Q4kQ5?Q1\Q!s?$Q4gQ4hO4O2S5A!tR&@g01[HS5B!s{&A!$:l$\9S5C!w}$:g01]`S5DQ1EQ1h!zG=!s+$56!ve&]!ve&Q54Q55O4Q!~>+51Q4wQ53!}Y1RO2S5E!sx1rQ4sQ!#30$!|g+!z=&f`O2Q!yv%!|-<yQ!{b5!#9#$bO2!{i-!{\+!#3d&0O2S5FQ!#3L%!zrDK!yH+GQ4lQ!~s%!#3t'v!tH/!#;7,yO2fc!#H-%!~G'O4f}Q57f|Q2=f{!#>p,2i2e1tpB012eg01^hS5HQ4aQ4Xg01_PS5IQ4eQ19Q4fO3S5JO3S5K!sD%`;S5L!w>$K!tR,4W!$F'$5MO2S5NQ4XQ!sK51Q!sx$XO2!#9F$2Q5Ng01`YS5OQ4XQ4e!t=$g01bCS5P!s{'O6Q3iQ1F!uk+O1S5QQ5MQ4Wg01d2S5RQ4WO1O6O6O5g01dSS5Sg01dofzp!#hh'Q1NfxfbO2S5Tg01flS5U!v[&Q5TO2O1S5Vf;Q2QQ4U!#yo&RQ4OO1S5Wg01hHS5X!}j$5O1S5YQ2gO2S5ZO3S5[!#}}B4OQ5W!#|1%5WO2Q4TQ5Zg01he!#}k%!$jX,g01i!$U-$!s%$5Xg01ikQ4SQ5Y!sj'YO2Q2eQ2g!#~%&gO2OBO<S5\f0O4Q5[!u@$N!u@-MO1S5]Q2UO3S5^!u$DMQ5]!t<']O2Q2TQ2U!t<'UO2O<S5_f2O4Q5^!$%w/f!$%w1zfdO2S5`O2S5aO1S5bO!$%w0f!$%w55aO2O3S5c!$%wEfO1Q!$%_$fO!$%_@Q3tff!tA'!$%Z'f!$%Z%5b!$%Z+!t}%d!$%ZK5aQ5d!vM'dO!#t?&!s=$!$%Z&VO4Q5cQ2bfg!$%Z-g!$%Z4b!wt&e!sL&5]O2S5f!s?$!zO$g!s?'WO2S5!$&42p+01AfjO2S5iO2S5j!$&:15!$[=25!sR$kQ5!$[=-5!$[=/5k!$&::p+01BfkO2S5lO2S5mO2S5nQ!$&F<Q1!$&::<!s/'>Q37!$&#5S5o!$&&2Bf1!$%k%3O2S5pO4S5q!$$qB43!#|s_42Q3]Q3V!#}gg!#~[$T!#|o&5r!su,L!su\{!ti'43!$QV$!#}hNS5s!wi,1SQ44f2O2S5t!z3$!$wm%2O!#|m&!sB$u!yK&1KQ3gO2Q47!$O-3!#|Z7S5vf0Q2Ufqp+01Hfbfjf~O6!#{nNf5cstr!$O5$fi2g!s5$!$NO$g!#|':i2h4LZB!$NJ$hi2i3LU!s3%i!u?,5!$nS$Q5TQ1OO2O2e!~?$:Q5VO2O8!|#$AQ1GQ1CO1S5wO1S5xg01jNS5yQ1gfzQ5V!$^B'4Q4kQ5wQ32Q1!$Fo$BQ!%/@&!#9x$!$kj$!sr$z!|x$3g01kSS5{!sL%p,2HFQ1NfyfcO2S5|!#:K%5[Q5\f1!#8D-5^Q5_f3!#7C4g!#7C1{feO2S5}O2S5~O1S60!#7C1g!#7C6~O2O3S61!#7CEg!#7C'g!#7CEg!tA'!#7C'g!#7C%60!#7C,}O2S62!#7CL~Q62!sy&62!#5%+~Q62!#7C&WO4Q61Q2bfh!#7C-h!#7C35eQ5fQ5gQ!#6u'5m!#6^2m!t2,nQ5m!#6S-m!#6S/n!#6S>CflO2S63O2S64O2S65Q!#6S=5sQ!|Z'rp+01Ifcfk!#Og$!|]N!|T%!|KA!|C%!|<4|!|<&|!|<'!#cX$!sD%!{P,|O2S66!sR%66!yr$TO1S67!u|%!{8-2!{854!{85h!{82|ffO2S68O2S69O1S6:!{82h!{8669!{8%;!{8Fh!{8+h!{8Fh!tA'!{8+h!{8':!{8,!t}%<!{8L69Q6<!{8'<!yf+!s=$!{8'XO4Q6;Q2bfi!{8/i!{8F64!{826!$5z+65Q64!{8-64!{8/65!{8?DfmO2S6=!#5C$!#>_E!#>8%!#>3'!#=q-!$;,E{Q3WO3S6>Q3\!$>|,X!$>w,!#;[K6?!te-!ye'!#;a%6@!$HM$3eO2O3!#;+56Af0fsp+01Jp,1AO!#:L$!}Hz!tk'!#P%%zO2fdO2!#L['`!#9P%mLS6!${c$!s?&}!w[%1PQ5xQ!#:`$~Q5Uf0O1!#:dH68O!v+$CQ5zO3S6DO2S6EO!$h7$\f2!tc-{O2feO2S6F!$b'&!tB+}Q5UQ6F!tCK5}!#P[$!#;y%Q6B!#Vd$mj!#S'3|O2!~{%GO2S6Hg01oR!#Q-%2S6IO2S6JQ1:Q!#=o%:O1S6KQ1AQ5wQ6K!tm%p+01@f0!tj11:g020:S6L!ti$9g020eS6M!s1%1NS6NQ1Bg021lS6Of0O1O4O3S6PO2S6QQ2=i2j2bsn10112G00021112j00!#UD0Q!t+$!uu11Nf}fgO!$#c'O2S6R!w9&AS6S!v-%!v%,6GQ6I!vP$!sB&FQ6G!xe&!uc9!#X4%0O2S6T!un-!u/$!u%6!tM+\Q6BQ5xQ6EQ5x!t-2f0!sf@i2k1o!sk$k!x?'22lQ6CO1S6U!wj&6KQ5F!t=,AQ2BQ6K!vQ66!$Nz%S6V!#4W$!sL+6UO2Q6VO3eQ!x&'Q!w}$Q!wx$Q6OQ6D!wt%g024I!tP$O6!|++6H!v/,!{/%!w$$1KO2Q5RQ6G!sT$!#XR16HO2!wK&S6WQ5P!w[+6!wL8f~Q6W!w?G!u>$!sh;J!shKg0264S6X!ty%Q5JO3S6Yg026YS6ZQ6H!#ZI&!t}'g028D!t4&Y!t4'!tM$P!w_$jS6[O5S6\!tp0!s5$Q6Ke!vy$9oQ1WQ1:Q2AO2S6]g02:PS6^!#rs$O1Q1\!sD%!~34}O2fgO2S6_O2!uY,S6`Q1^Q6]O1S6ag02<3!sq%p,1AQ2UQ6_!tx+!#>K%p,6RG_fmt!#<F%!#>b+3c!#?~/5!#?~47!#?~4k!#?~0!#3>$iO2S6bO2S6cO1S6d!#@%1k!#@%6!#qT$6e!#@%Ek!#@%'k!#@%Ek!tA'!#@%'k!#@%&d!#@%,!t}$f!#@%LcQ6f!#@%&!$x_'!s=%!#@%&[O4Q6eQ2bfl!#@%-l!#@%E!vn/FfoO2S6!xl$h!#@@2hO!#X206hO2S6iQ6h!#@K-h!#@K/i!#@K>GfpO2S6jO2S6kO2S6lQ!#@QGFQ!#W\4!$Y]&!$Z205pO4S6m!$YWC!#A0?XQ3Q!$WG&4O2S6n!#WMf!#XA%W!#XAm!#Y54!#X>VTQ3]Q6>!#CV'!#DDD6>Q4!|`$o!tU$!#DD&6n!#DD'!#Y%T!s+$O!xc01SQ3ef3O2S6p!#Y/-!z;$JQ1Kf!zE+f3Q1N!$Vb&6q!sG&NQ6q!~l-1Nf3f6!#:g$!$W+L!#Ow$vp+01Mp,1Afgfop+01DO7!uB$!#EYwO:g02=]Q6]Q!#7h+O2O6g02>>!s=1Q32!s7$`Q6aO3O3Q!$+:,!#?e$!#p=5!s+/t!#pu%b!#s%&!#pX'UO2S6rQ5GO4S6sQ!#~Q5l!#px$6!sj'dO2S6uQ4|!#sT0WO2S6v!sd1rQ4sQ51!#sT/!#r&3M!#r&&6w!t0&eO2S6xQ55O4O4S6y!#suUgO2S6z!#sx6!sT'5!tD'{!#s49~O2fhO2S6|O2S6}O2S6~Q4v!tb$70!#tR;54!s~%7!#|<,TO2S72Q4oO4S73!s>,VO2S7!#{|<L!v8'75Q6~Q4m!#t_$S76O4p+01CQ57p+01BQ2=p+01A!#tm&Q!$0'8!$/}3!sA0;Q!$ZR&O1S7!%_H+78O!$0=279Q!$08$7!#Ui$7:g02>_g02?KQ5;!$05,oO1S7;!$05+!ss$!sY$<Q4dQ4fO5S7=Q4h!#{-8!zP/!z?'!#LM&!#F7%f0!~K%01!#A-%!#In0~!x2$7>O2S7?O2S7@O1S7AO2!{#'6vQ!yx'!vv,1!$#b1!s%'28O1S7BO1S7C!v-+2S7D!wM8O7S7EQ2BQ!$#s'7:O2S7F!#<;$58Q!$#n$57O2Q7FO3dQ!$#^&Q5=Q7:!$#Y-!$#A4!vV$O4O2S7G!sx&@Q5B!s^%7GO3dg02@7Q1g!t_'!tl%!#F4%}!#F4$7!#Hl'Q6[Q7AQ1:Q5DQ1Wg02AeS7IQ1DO2Q1\Q!s1$g02BNS7Jg02C7S7K!xF$:Q7<f!{v8!s+/m!~=&c!#43&74Q75O4S7L!xT,71Q6x!|8$!#3c-XO2S7M!su1!#3c$G!#3c-!~&'ffO2!}a+N!#3EU!yJ$O!#3E5!zC,!#340p!$2c$fi!#M[%7P!yv$S7QO4S7R!$$`<q!~@&SQ6rQ51O4S7TQ!#6F'6wQ7P!#5_%O4S7UO4S7VO5p+01D!x7&57!t[&4!u+$WO3S7X!{,%2=!sQ%BO4!${4&!xJ$EQ7EO2S7Yf1g02CgQ7YO1O;g02EM!#9m-1BQ7HQ1Cg02G;Q7JQ!x^-!#Or'f0O3Q!tc,!tJ/O1i2l1v!tH$lg02Gc!t%%Q7HQ6}!#Lt+L!sy$H!#T/,|!$%c$7ZO2S7[!zk$!sK4!#P7%}O!$%c'7[Q6ZQ6}!#N;&Q5P!sq'!$%Y-5QQ7ZQ6|Q5RQ6|!$%L$!#QO$CQ5S!t|%O6!#UO%7!#]i$f!#<_/A!#4]8!{/2!y@%6TO2S7\!{:'7MQ!zQ'7U!#3v$DQ!#3G$C!#3G%B!%&w0012\!#>0F!#6'8!vL$!#5Q$]!#5L3S7^!#5O0!#4x9Q!$BLD;!#9b6!%rD:!s%%x!#9I-_!s,%`!s6'aO!#9l3b!s95c!#:#&!#Og$7dQ4`Q!$C/'!$B\'1MQ!sd$!$C#+!#:3/a!sA,4e!s8$_O1S7e!$By%7e!t'%fO4S7g!#:K/!v^%!s2&!#>S,73Q!#=o'75!#3:27?Q1k!%va$7h!#36$iO2!#=w'!#9|:;Q!#9l0j!wr8!$:f$!#9i+dO2S7k!#9i17DO2Q7k!#9i3d!#9iA!$:+'7l!#9i/dO1Q7l!su$!$9z%Q!$9u=!|68!ud&!#dV'bO2S7m!~6$!|I1S7n!w;-!#6Z,!#6815F!#68'!|v+j!|v;!#5u$eQ!$7K$7]Q!$7F'7fO3O3S7oQ7i!#44&o!#442!|j$!x:%!sM$OQ7]!yQ$!#44%7?!sD%6O5Q5S!#`='IKfeQ6zO2S7pQ!#e'%:f0!t+'[!%wQ%fO2S7qf!yA&r!#`Z'6BQ1FfgQ!#X=$!vb,[Q7q!#AN$Q!sT+\!#}-%!t%2eO2S7s!#dK$S7tO2!#6U&!tc$ug02K1S7vfgg02LaS7wfg!#[-/6O4S7x!#[128O4S7y!#[42l!#[4$5jO1S7z!#Zu1l!#Zu/5kO3S7{!#ZmEl!#Zm'lO!#ZmDl!t9'!#Zm'l!#Zm%7z!#|&,iO2S7|!#ZmK5jQ7|!sy&7|!#Xy'!s=$!#Zm&\O4S7}Q7{Q2bfm!#Zp-m!~+%~!#svBkO2S80!#Z_0k!#Z6+lQ6k!#ZT-k!#ZT/!%gw+S81!#ZW5HfqO2S8!#@L$83Q!#ZTA!#sy1!$2{$1O2S8!%4iD!#Wh85r!#WkDQ!%0`&UO2!#W,'S85!#XlB!t&Hg02NE!s4$!t2$2nO2Q19O3S86!#XA,!#X=@!tk$!%C&&0O2Q1Sf0!&&2&87!sB,!vI$8Q1Sf1Q2}!#WU/12Lf0fvfmO!$0n$!#V|x2!#jh&!#3</sQ7u!#3=$tO3S89eQ89e!sL&7p!s<$eQ5Hg02NhS8:!#4k$3S8;g02OT!#4z%!s~+8;Q7tQ1:e!#WX4A!#7Y&!#7qH!#<-2m!#6j%S8<O2!#V#&8=!#87C!#@V<!#@G=!s2-!&3J&S8>!#?r38?!s95@!#@,%8@O2O3S8Ag02Q<S8BQ8:!#S+,5O1S8C!#?w+!sq$!$\;/1;Q23O1S8DO1S8E!sQ->!sQ0!sl+8CO2O3O4S8F!#@?0n!#L{M7r!#Lq/7Q!$Mr$!w//!#S05;Q7BO1S8!&+?+8HO2S8I!#<j9!#@=/8AO2S8J!#@=2jO2Q8J!#@=28A!#@=@!ur$O4O2S8K!#@=-!s^$8K!#@=J!s+/55Q6u!#Qu$6vQ6wO!$S,,7S!#@Y85iO2S8L!|g$51O!#R8/YO2S8!#R8675!#R8/!#_d&gO2S8N!#I=%O4S8O!x>H5F!#R%3!#BW2!#R%-AO2fjO2!#B['S8P!$S]=5E!#Q{$8QQ74!#TA$!#T['!#_E48L!}s+R!#TU+8S!yj'EQ!y@%D!y@&C!#C+88:ffQ7OO3Q7rf0!#B5+!#AF&!#No0B!xH,!vPJ!u+0[f0!#U1&!vf-!v3'!u2I!#O09!#5`6!teMg!#DC$!}]>S8T!t`%!}6:!#ab<!#OP4;!#5f2!s%&!&HV'S8U!#5[2!s$3S8V!#5k&!&-8$8Wg02QhS8Xg02RT!#Ny5!s{$!#5e0lO1S8Y!#5B&Y!sD+1Q!#5x$ZQ1MQ3~O1S8[Q4^Q8ZQ8[!t=%\O4S8]!#5k%!v;'3a!#H_$SFS8^g02SdS8_Q19Q8<Q21O3O1S8`Q2<!#NR5!#5>-aO2S8bn010!s#$20000S8c!#5OGWO2S8d!#5O18IO2Q8d!#5O3W!#5OA]!#5O'e!#5O/WO1Q8e!#aQ$TQS8fQ!#5Q4!|/Yh!|/If0!~:AF!wQ%Q8`!#]u%8IQ5IQ8Z!s2$\O3O3!s?,7WO3!w3-101Q8cg02V8S8gQ8`Q8HQ2;Q8aQ4h!xq$\!#In&;O2S8h!s4&8aO2O9O4Q5SQ8`Q3aQ2BQ3af0O2S8i!w<&8^Q!y$&R!y$&f0O3!t|$!sF1!#6M+!#R%'3!#P'+!sa-!#4Q1!#9sE4oQ8N!#9s$!#97'ZO2S8jQ71!#:$-!wk+7!#mX%8k!#Sl9=O2S8l!ti$6w!#:90\O2S8m!sx1rQ4sQ6t!#:9-8Q!#:9%jO2Q5GO!$f^WQ1[fkfl!yX4!uE2!tj+S!#p%&8n!#:d<DO2fm!sy&75!sy$!#:a:6r!su&oQ8MQ6{!u~/[O2S8p!sR&!#=z2NQ8l!#:n'q!#=w'!{V'H!{5%f1Q2<Q!~x3p+01G!{p&F!#8x-i2m1!&FW$mf1!yvE5l!yv3S8rQ3bO3!{U'0!#Oo'20!#U7%21O2S8sO3S8tdS8uQ8t!#cx%8!$W@$!tD&g02WcS8v!s]&!tL5!#PN$Efn!w-%hO2S8w!v-%xf0O2O1S8y!t\$!#;G$f1Q20!$?w&!uO&!t+'!v`$2!s[&z!u9&M!tc$x!tc/Q8vf0!sO+{!t+/0g02X@S8|Q8w!#:t,!s%~Q1zO1!s$eS8}O2S8~g02X^S90Q8wO1S91!vG28~!un'9!&-H$g02ZMS93!sL1|!#400g!wa&Q8}!w$&S94O1S95!w'%!sb&!s_5j!s_66Q5;O3!#Qg$!s`&94!s:$S97!tU,96O1S98!wc&1000g02ZhS99Q94O1f0O4Q97Q!$+8%R!tR+!&Dd$S9:!sy$Q1J!&-}$!si%S9;Q1J!%\m$!sX,2f1O2S9<!tS&=!tj&9=Q1Jf2f3!sd'g02[!&El%!&%\%!}E%1!}F$00!#Zx$F!#Z~%!th%9;!}@$!&Pk$Gf0!vA382!vA/S9>Q20f1O3S9?Q1JQ20Q9>O2Q1c!|A3Ifr!|5$9@O1S9A!&eD&!}j$!s1%!u~%B!}q$!sC&!sm5JfsO2S9CO2S9D!#9Q&!#^r&!s]=LfuO2S9EO2S9F!s]'!sW+f1Q!&fb'i2n1!%}o$nf1!s~DMfvO2S9GO2S9HO!#K&$F!u?%IO3Q3m!se/!sC%!x9$!t<'g02[i!s{3Nf!#3X$9J!tK29JO!tx-S9KQ5L!sF,d!ts4g02]bp+01OfxO2!|U%L!tU&!t/$Mg02^AS9N!sl+9L!so'f0!&/+,!t229M!#4Y%!tJ3A!s--p-0f0g02^]S9OQ2w!$DL$k00021!z>-]Q5!#9\$Ff3O2f0O6Q9OQ3mQ9Of0O2i2o2H!$dw$oi2p3Heq!s3$p!sc$`Q1]Q9KO1e!#aA'20Q9JO2Q1SQ9JQ2{O2O2g02_:S9PQ1S!{73!w9%!v?$S9QO2S9R!#7}$9S!~d/T!t+,!sa2PfyO2S9UO2S9!%zG$Q9V!tF&!#3<&!tg+R!sG&R!sG&!t_,9V!tE&W!tE,!}}+_US9XQ9RfD!v@$4Q9T!#hf/GO4S9Y!#hf2IO4S9Z!#hf2}!$Dt4Rf{O2S9[O2S9\O1S9]!#h}1}O!$Dt49\O2S9^O3S9_!#i0E}!#i0'}O!#i0D}!tD'!#i0'}!#i0%9]!#i0+!u$%`!#i0K9\Q9`!sy&9`!#>d'!s=$!#i0&mO4S9aQ9_Q2bf~!#i0-~O1O2S9b!$D}MXp!%7\$S9cO2S9dO2S9e!#iJ/9!$x$+!vu&!sK$fQ9d!#iU,9d!#iU-9f!#iU+9g!#iU5Yp+01CO2S9!yh$iO2S9jQ1!%y]>Q!#i^6!%xd5!s<184f1!%xR0!%xl,!s4-!$EV`!$EP$qO2S9k!#j5+!}N%l!$Dmf9lQ3]Q9k!sr4!%wv83O6S9m!$CUI!&F0'S!#CJ%S9n!~l%f1O2f3!$BQ9Pf0Q9O!#4[8_p!%>r$S9o!#<{-f?fFO!&Da$!#jdw!s+$`i2q1!t#%q!#Q{%n!#Eb&O1!#;s@KftO2S9pO2S9q!#:h-!#>C,!s;+!t&&!#9'-112\00!&5F'n!s+$k!tB/9A!s{/!&cN59CO!&cE:sfrO2S9rO!&4<1p!%H\'O4S9s!#HI%EfgQ32!yS$D!&5,-Q9C!#6$+O2O3S9tg02aGS9u!tR+!#7b/AO4S9v!#7b2CO4S9w!#7b2w!#7b-!#@\$xO1S9y!#7V1w!#7V6x!t]%z!#7SEw!#7S'w!#7SEw!tA'!#7S'w!#7S&y!#7S,!t}${!#7SLxQ9{!#7S&{!#5S+xQ9{!#7S&gO4S9|Q9zQ2bfx!#7S-x!#7S$}!#7SA!#:c$~!#790\!t;,^Q9\!#7--\!#7-/^!#7-+:0!#7-5Sf|O2S:1O2S:!sK$!#y`?!$vm+p+!%OK%Yfsf{p+01P!$vp~!$vp+!|,%S!{'$!$vp%!&Oo/9tQ1[frfq!#@J$!|53!%VA$O4!}3&!sY$!|3&q!|31p!|3/S:4O3S:5Q!}3%X!t>%f0!t/5!%Ry$O4S:6!}>&[!sM3Q9rQ:5O4S:7g02cAS:8Q9qQ:4Q9rf1O4!uE+:7Q9s!&P,+!sd&!&Pw31[ftfsO2!u?'F!u?1E!~L2:9O4Q:6!&QF2:9!u0%!&QD,!&Pj6uftO2S::!t;'H!t;1G!t;1O4!v@5!%V@$!&Q6/::!s?$!#3%+[fvfuO2!#9<$!&Q</!tE&R!tE1Q!tE1!s^'!$rI%[fxfwO2S:;!s5$!#`u0R!#`uE!#]+&7!$Or%:<!#_I%tO!$T-2gO2S:=!#^`5!%H\&S:>!#aP7!sO+aO2S:?!sR&@!#a]8!}s%Qfz!z[%A!{S$!sq+8j!sd&BO4S:C!tm/iO2S:D!tJ1!%IZ$!sc+m!sc&EO4S:F!$U@>_!uI+G!v-&w!tU/7M!sD&H!#bbM7\!#bL%S:I!#bO>`!tJ+J!#bO<QO2fzO2S:K!v?2!th'LO4S:MO!%K$EbO2S:!#fj$S:O!s>,fO2S:P!t%-p!sJ&QO4S:R!sO,hO2S:S!t-<^!uF+T!uF3:A!#N6$:U!u<16v!sX&V!#ch-UQ2<p+01T!#cO%S!#uI4S:W!|%%p+01KQ:Wg02eAS:X!|#0Q!|#E8!%Nm&s!{n':PQ:E!{F/!we29VO2S:YO2Q:L!y&$!v13!zK$:Q!#iG-!v0'fvO2Q!uc'S:Z!#iJR!ud$O2S:[!#iI'S:\!y{,!{+'!y`7PO2fyO2S:]O2S:^O2S:_Q:HO4S:`O4S:a!yX3!}p'p+01eO2S:bQ:BO4Q!~z+:>!v71WO2S:cO2Q:<!th%dO4S:eO4S:f!x>&<!x>&!xF$R!$W<,:g!%k=+h!%g%6g!zi$!%g%+eQ:Y!u]+p,1AQ9UO2S:!y}$ifvQ:cfs!%f}+ap+01`p!#IO&^p+01]p+01\Q:[p+01!s'$Zp!#O?&Xp+01Wp+01Vp+01UOOp!u8Cjg02feS:kQ1!#uT&!un:O6!zW,!xs5!x?8:iO2S:l!ww&mO4S:nQ50Q!w&%oO4S:p!t:;!#},&!s-'!tp&DQ1E!#d0%:q!t|9O5!s>$!t$4!$S`$R!uy%:kQ6KQ1DQ:q!su'r!su6O4!sr6!#6Q$2=!tb$@Q6KQ:r!sk's!sk1O3!sf1!#;j$S!ta%:!zF%@Q:s!se't!se-O2!sb-O2Q2<Q2<!s[$>!v{$t!s['u!s[%O1!sV%!#>,$T!tA%!sU&>Q:u!sU'v!zs$hQ:fQ:pQ2B!sD$v!#]#&!zI$wQ:kg02gB!%,o$:xQ1>!xi/O3S:yQ:yQ:eQ:oQ2BQ!sI$!t0'zQ:yO2Q:kQ:xQ:x!s`'aQ50O3!s4'n!s4%:d!s%$!wU$!sT$!sk'!yd+a!#6{':nO2Q50!yY$!t&$6KQ:{!sW'|!sL%O1S:}Q:}Q:aQ:n!tj&:|!uV&:}O2S:~!tj4\Q4{O3S;0Q;0Q:`Q:m!s`${Q;0!u@6GQ:_!u@,GQ:lO3Q:H!s%$!u@%!{r,O2S;1Q;1Q:_Q:l!s|$|Q;1!s|%1:!%+N'O1S;2Q;2Q:^Q:i!w^$:Q6K!u-&;2O2S;3!sZ$!$Ys&5QQ:]Q:!#}U&1:!sR&5QO2S;4Q!#a-$!#`v$!#]O/!#]@=9eQ9gQ!#[Z?Q6?Q6A!$$O$Ip+01_!%8u~!%8u,!uc$O3S;5eQ;5e!$v6%!xO&HO2!s7,6KQ50O2S;6!sG,d!sG/1>!|d&!s5&:Q2<O2S;7!s6&@!~G%2!su+2=O2S;!sd'Dp!%f6$!s5'!#6P'2S;9!%N+%EQ:gQ:jO3eflQ9UQ9V!#8-&!w^{1!$x]'!%?p=!%VcD!${`V{!%Tx6!%@?M;:!u4,5t!#Q,%3eQ3eO2Q6p!$IM0!%@</;;!#Rw'!zK%fy!#^%~Q6B!#M&2V!#M&0U!#O^1;<!#\E/!#NO+Kf0!#[y&Q9N!sK+;<p+01Jf0O4!#]4,UO2Q!#[n+U!yZ|!#Vi0!vp'p!&#=&V!#Vl~!#Vl,!'Pw$!vk$!#Vl,!#[9%VO2f6!$%F%!#Pj$87i2r2F!yj%rS;=g02goS;>fxfw!|~~!|x4!$TeD!$Sl,85!|2CS;?!uU%Q1RQ!$RF&!$Re%;@!{z/S;!#78%Hf~!$RO~!vk|;?Q!u9'Gf}!$Tb~!#Nn$Kf1O6O:O7Q:;!#Xa$[fwfxO2g02ieS;B!s4%O6i2s3E!&|t%si2t3E!y~&t!&vh>2127i2u2NF!s2$u!s+$m!sJ-m!s+4`!s|$mQ!$'T%r!$'}$!$3X;y!$,T%!$2j7z!sc%!$2R5{!s]/0Q8~Q!$0%,92!s^%!$/l'95!$,S%!s4%6!$-C,!s:'4!s:$S;C!s7'8!$/=,g02jGS;D!$-h+;C!#88&!$-h&9:!$0J%S!$->$!#CV%;E!{U$!'_v&3aQ9<!t9&F!#AK&FQ1Sf3!$/<+g02ji!$-V>i2v1m!us$vi2w1!#n_$w!t`&;!$'d$v!s+$wQ9?Q1SQ9>!$8E$93!#}$,@!$2&1!#}^,!'l'$Q9D!#~#:@!sG&@!sG&S;G!t$-D!#Vr$;H!$/l$;I!#~,,Q9XQ9@f>!#~$%;G!xN&;IQ1FQ9!#p|&1Q;Hg02kIQ;HQ!#mV$!#mF$!#j-/!#iw=9~Q:0Q!#ha?!&iW,!#5XS!#?GV!#w-$!%n8'Q9m!#x#E!&pYO4O6!$dgL67!$dg,!#Ap`P!%=o/!t,%7h!#>x$J!%>hG;JQ3QQ!$e4/!#yvIB012cS;K!x<-!ze&!|P%!{?$f!}P$1!uj%2!#=:+1Nf!$@5%;L!{9%;L!$eZ2!#zX1!s+$cS;M!&mt$!%eA-9!so$N!so&N!'Pg$;Nf?fNO!'@&$!$f>z6!t@$H!}~%!$sW&mFQ!'q<+NQ9q!u`&OO2S;PO2S;QQ1!$sn1g02nnS;RQ1?g02oUS;S!#D9&g0305S;T!sr$!xN%S;U!$?g$!~a$VO2S;W!$t?0Q;!$kk$!$h&,!t'$Q!s~,Q;T!$CF&!$Hm$!sj+!$tU0!s^6Q;O!s_-S;XO!$ta&!uV%YQ7vQ;OQ7w!sP$!#z5,B!%Pa4D!%Pa4x!#z//GO2S;ZO1S;[!#z/1x!#z/5;Z!{f%\!#z/ExO!#z/&x!#z/Ex!tA'!#z/'x!#z/%;[!#z/,!t}$]!#z/K;ZQ;!&,V&;]!#xT'!s=$!#z/&hO4Q;\Q2bfy!#z+-yO!%PUD:2!%P>1!s7$!#Rr%3Q:2!#y~,:2!#y~-:3!%P3>Tf}O2S;^O2S;_O2S;!uc%!#C#:KQ!}o7!sq%Zp!$P6$S;aO2S;b!}~&b!}~&bf@fO!}~~!$q>6!{Z8Y!$07$;!&95&;X!%['%!s]6!$Nf$~O2Q!sU8;Q!s5&5IQ1?!~^$30US;dg031=S;eg031iS;fQ1~O1S;gQ;fQ;PO1O3O3S;hg032QQ1~!|~$!u2+;hQ;X!$rJ8!$iT1!s+4!$SY&fo!#m+'NQ:H!#m+/E!#is0F!uL$8oO4O4S;i!#jY+dO2S;j!t31!#m9$VO4S;k!#m<,B!tD&rO2Q8nO!$W][sftO!$W]8:Q!#m7<LO2fu!s^&8kO!$WB5:>Q:?Q:<!#w5-cO2S;!&M|&:L!t,0;UO2S;mO2Q8Q!#oZ%;n!#JR$PQ8!$Fs$!#hv%N!$f{>;!s21!%7+977O1S;o!$Q{3;p!s95q!$fo%;q!#5u$rg0349Q;e!$tc&!$t~,!sf$!$fj06O1!sF-o!sF'dO4S;s!%Iq5;iQ!xq+!x`7Q;W!xa2!vF,!wp&!%I/029O1S;t!uI+2S;u!vm8!$fQ1;rO2S;!';&%!$fQ+bO2Q;v!$fQ2;r!$fQ@!ua$O4O2S;wO!$fQ,!s^$;w!$tzV!$`H'p!}/';lQ:L!}/0!#s|1H!zo$:<O4S;xO4S;yQ:b!t%1!|}%HO4S;z!wC-QQ5F!{P$S;{!|y[t!|A+!|y4E!|y=MO2fvO2S;|O2S;}!#3?,~!}&4TQ:N!#32$<0!y\,!yP+!#B7+H!#AC$<1!}x%!yc&S<2!y`%QQ!y9%P!y9&O!$ts6!#6~%Q;dQ;eQ!#6g%m!#6g$Q;W!$u+-:g034eQ;W!&Vt$<3Q!#CL2Q8|Q8|!#947<1!#C8+<4!#Od$1s!s5%5!#CB18|Q;V!#O&$<6!#CM28|f0!s`&Q!s`+!#C808|Q<6!t++7!#B{+WO2S<8Q90Q;VO1!#;:18|Q<8!t$+7!#:z2!sE&!#:w$!#6l&!sM/<3!s5&5Hg036LS<9!vJ&3S<:g0378!vZ'!tH+<:Q<7!#:P8N!y'0!{J/!{92!y+/<4O2S<;!#7v'S<<!{L%!y&D!%,lB;!#7;3!s543}!#6m'<=!#7$3<!%-+4<?!#7;%<?O2O3S<@Q8BQ<9!#6v,wO1S<A!#6y+<!%,A1!#7\,!tB$!#7\0<O1S<B!sI&<B!$7D$S<C!%ZJ;!s+/!#4H&Q<5!#4I5;xO4Q:bQ<<O4S<D!w&'S<E!w,%!#7k2;Q!#7c/<F!}P:!#7c/<@O2S<G!#7c1;uO2Q<G!#7c2<@!#7c@!um$O!y7$H!#7c-!s^$<H!#7cWn!%'[&Q;j!$+Z$!#7\+!$2209J!#7\$VO4S<I!$0D$!sw0!#7Y$L!$/k/!#6O0!#3]61NQ9J!#5]%J!#3h,!$5S$!#6b%<L!#89Xufv!#89:>!#89<NO2fwO2S<MO2!$/A+<N!#863G!yf$HO4S<O!~<,!~03!vV%!~,%O!$5F%RQ!yV%Q!yV&P!#8$6HQ<9Q<;Q1tO3Q<5!#7p&!#3m3!zp'!zQ:!~w=!%''1!s8/!#@D'o!~G%P!~Z5Q!s95R!~m'R!~m%S!%Rg;!sd$!~J,!&o'-!t:$!%Rg/!yB$!&n_%!#sd'3S<TO4S<U!~j0!~#%!s2%!#=0-!#<w@;|!t#-2S<V!#<|,O4S<W!~q92Q!+H},<XO2S<Y!~tHSO2S<Z!~t2<FO2Q<Z!~t4S!~tBU!~t+[!~t0SO1Q<[!~tZ!v?/!#>R$<K!#>20!&qt'!#3?,!~v'<LO4S<]!wQ,!|K/!|:%!#CF$!{t+Y!{tF4aQ;}!%Rq+<TO3O3S<^Q<V!%Rq%<^!~--!#>p$!u%$!xJ,!sR$OQ;}Q4e!sh$Q5P!xm16!|t;!xs&!xQ:!%4pB!|k2!#=61;Q!%\b'<_!|f3!s$3S<`!|v'`!{o%aQ8Xg038!|x'!#<_/_!#<D0K!sA&!%\>$Q4[Q!%4V$!~Z3!+Tk/S<b!%4o%<b!tA%cO4S<d!}2&!v:'!%0D%^g039SS<!wm%!+TQ'KO2S<fO3O1S<gQ2IQ2<!%4S1<h!|MHaO2S<i!|M3YO2Q<i!|M4a!|MBd!|M+j!|M0aO1Q<jO3dQ!%4N7!{DA!#8X71NQ<M!zK/!#8e4!#xQ$!{n=!%4G'^Q!v|'g03:@O3O1!%4@%<Y!%4Y+<c!%4Y,<Y!%4Y6<hQ8gQ<gQ<XQ2HQ2;!%4T%<c!#a\&HO2Q8h!%4I&<gQ3aQ!%4?-!tW&\Q!xJ%!%4?3!sF%!#3Q-!#>F69W!#>;'!#3n-!s{/!$RbT!$RQ&!tLD:!#h],<k!#5?0l!#\?'=Q!$Re&:CO4Q!$QI'!$Q#-!$H^1<k!#?&$!$P\N!#@S1xfy!#@S3!$Oe0:R!$KX+!$NH5K!z22!$N92!%2{'!}H5p+!$NR9i2x2K!'pN$x!%2|-!x[JS!x[?S<m!%1'%\Q!#jK%K!#7u%<fO2S<nO3S<odS<pQ<o!#Q%%<nQ1!%36-3:eS<q!%36/!t^=!$lz-9[!$lk&!tq0S<r!tt$S<!y,&t!%3]%<u!%3]01K!%3]0!tS+!y_$1K!s[%v!%3]-<t!u2/Q<qf0!sO+w!%3]/Q<sQ7vQ<sg03;BQ!tb$!#n]/I!#n]4K!#n]3p+01!'tk%;_O1S<x!#nU0!sF'!yM+Q;`O3S<y!#nPD!sa'3s!sn,!#nVB!sM$!tE-!#n\&!se'2O<Q<x!#n_+;^O2S<z!#n_L_Q<z!s|&<zO!#n_'_Q<z!#n_&oO4Q<yQ2bp+01!'tG-!s6&O!&@<H;aO2S<{!#np1<!$k,+!#nF$<{O2S<|Q<{!#n{,<{!#n{-<|!#n{>[p!'5'$S<!&Rr$!#nx0g03<kQ!$u74^p!'0`$S<~O2S=0!#N5$=!#Zw$!uh&=1!s1+!s<-!|22!su%`p!'0G$S=2O2S=3!|D/!#{K-!$8E0!${S2!$zj$!$%m+!$#,\!#y#$sO2S=4!#~zG=4!#~z1!#~v:!#~6,sO2!xD$s!#~+%f!%/j$!#r6;i2y!+>R%!$5-$y!s+$!#rGZ3O2S=5!#3e1<s!#34&=!$3i$Q!%<v-<q!#5OI:1!#5O7!ui&KO2S=7O1S=8!%=C-!t+L;^!t+D9!%=h4=7!%<;$=:!uG,=9O1S=;!$6K-99Q=7!$5y%=!$G3'!$5y&<q!%=c%=!%=1$!+7s&Ff2f1O3S==!,'i'=>!sC,1f0O3S=?O1!sn,!%=y$=@!td&A!tN&=A!s],3f2O3S=B!sz'g03=\!%>+Q=>!%>+4!w&F!}M%Uf~!v}$!w3:S=C!+JL%S=D!u,+Q!s<$O3S=EO!%#J6V!#73$!~G$FO1S=G!$~[+!%>YAW!#6A$2S=HO2S=IO1S=J!%>_;;NO1S=K!#Cw6[!#CwEG!#CwI1NQ;b!vA1S=L!#?s-O!$p312!yX$!#y}'jQ:P!$i@$=NO!$p%?j!$jC&=O!tk0;!'8\%!sW';!&Ez%=PO!%R`-2!ti$Q!t,1!$od0:b!s`&RO!&E{6:S!sE&!%PD0=!%g2$:@!#Eq[p!$LG&CO!#_L8!tQ,D!tQ&!#Et3!#_]+Z!$v9$DO2S=!$mK$:OO4!$oMFk!w$+V!s;,oO2S=W!v}-!$sf%=X!v{/!~,$Y!t}4=!sR&Z!t}3=U!#Gs2J!#Gs-^Q2Ip+01]!#GZ%!+E94!%F<7;bO1S=[Q9IO3g03>=!|R,<}O2S=\f1fA!$R3$!#BO%g03@1S=]Q=\O1f1O3Q;@!#?1%!~-%]!}>3\p!'EZ$S=^O2S=_O1f2O3Q1RQ5uQ1Sf2!+<u5!uJ%!},EO!},M!td2]p!'Kk$S=`O2S=a!}J3b!#NK/=c!}M43O2S=dQ=T!}<Am!y:+e!{l1aO2S=fO2Q=N!}-15O2S=g!sw1!}-$=S!|u/!z2'!sv'bO2S=hO2Q=X!y-%S=i!|jZE!wx+j!|mA!u\+!#Qb&S=k!|w=]!|w%!w;$lO2S=mO2S=nQ=RO4S=o!}$GnO2S=!$y'%=qQ=QQ=Z!vZ/4O2S=r!v@'O!|T4l!|T/S=sO2Q!#5M$S=t!|Z'a!|Z&`!|Z&_!|Z/!+Zn&Q=]Q=0O1!+[g$!&$g&5O2Q1Sf5!{8'!%9i6=!{Q$!$\J,!%9i'p!'[B'O2S=uO!%0`5!|Z$[O4S=v!%9o'}!$]i%=3!$]i/=!#b^/O3S=w!$\z+=!'%>0W!#N|4Y!#N|7NO!%JK3bp!$2/$S=xO2S=yO1S=z!#O>4N!$>p5=yO2S={O3S=|!#OIHN!#OI-N!#OIH!tP/!#OI-N!#OI%=!&4j,!u:%}!#OIK=yQ=}!s|&=}O!#M[&!s=$!#OI&}O4Q=|!#OI%O!#OI1OO!&h_Php!$i:%2S=~!#OU1!s7$!#OU-=~O2S>0Q=~!#OU,=~!#OU->0!#OU>ip!$jo$S>!#i;$1!$baJYp+01op!{7'!ua$f!$bd~!$bd+!|n%S!{f$!%:R6=w!|y&!'e8$!uN%!|v3!$}9$!%:X6!#9=1ap!%%^%>2O2S>!}91>!}90S>4O3Q!~6%!%:r=!$~i$O4!%:o-YQ>4Q1[Q=uf7!sq%5g03AaQ>3Q>4!s=$f6O5!u]+>5Q=v!+O\$!~B+Y!~B5[!~B8P!~B5dp!']+%>6O2S>7O1S>8!~B5P!~B6>7O2O3S>9!~?IP!~?/P!~?IP!tM-!~?/!#wv$<Q>8!~?,!u7%:!~?L>7Q>:!s|&>:!|E,7Q>:!~?&p+01@O4Q>9!~B&Q!~B2Q!~BRjp!$u<%2S>;!~B2!s7$!~B/>;O2S><Q>;!~B->;!~B0<!~B?kp!&i?$O2S>=O2S>>!~E?!vK%1!'5Nf!s/%WQ42!'M^$\Q6o!#Y5'!$t2J!t_-!zJ'44!$X4$!zH+S>?O2Q1NQ6@!}F-!'5[5!#ol$[p+021p!'5[~!'5[5p!%;=%>@!w^&L!#3B-!sN%Q>@p!&iP%!u>-!#fK%!sp0cO2S>A!sp&!#rZ,S>B!#7m$!#H:1e!#H:D!#MY1!#H:H!|}%C!#H'1>D!#RO?:!#QT-=M!#EU'!#H33=r!s`-!tf&>C!sx$=e!#G{0<!sz,!s+%!#R$0=W!#E&$>E!#R$7=Q!t76D!t7%!%;i&>F!#H<YL!wj$O!#R$A=d!tQ5!xa0dO2S>!#~r$!sr&=kO4S>H!#G~==g!wA29O2Q=qO4S>I!s;,;O2S>J!sb4Y!vQ&KQ7\Q=O!#QE-h!#Gi%g!#Gi%f!#QE0!'6x&1F!uy/KO2S>L!z[A!w'5!%F7$!u\1>IQ!t~+>!'6m1NQ>G!{~&N!{~/!wG'!u?T!sp%>BQ>Lf!#rP&!#Q9Hc!xg&S>NO2S>O!|43PO2S>!$1t&>OO2!u:-!$IR&S>R!s>+!}I%>P!#s>$>S!#u4&!#>D-ZO4S>T!#>G2\O4S>U!#>J5Q!#>J4ep!'{7%>VO2S>WO1S>X!#>J4Q!#>J6WO2S>YO3S>Z!#>MHQ!#>M-Q!#>MHQ!tP-!#>M-Q!#>M&X!#>M,!u:$[!#>MLWQ>[!#>M&[!#<P+WQ>[!#>M,AO4S>\Q>Z!#>P%R!#>P1R!z2%]!#>SA!#<~$^!#>?0=!tD,>Q>=!#>4-=!#>4/>!#>4'S>_!#>75lp!&|3$!sH%!$a|?1!$s8W!'1dET!%k%3!s[F!$q,&42O3S>a!#pT&!&V\F!'/K+!#sj&!}W&1Nf!zn-S>b!%4'0!#>X$!~J$U!%'/~Q!}R%!}B%!yX3!yF>>^Q>_Q!x3E!#CAC!%8wD!#CcET!s/'V!#Cc%S>c!'7C/S>d!%8wN!u1,!'f`%Nf1Q>?O!&-Z,!#CS6!#QB%\p+022p+01M!%8r~!#:o%>!%tL$PQ1Ff0f:!$%y'4!$&l%>QO2Q90Q>PO1O6Q;>p!#;F'!xk~!%0w-[!sy%!{+~!{+~!u?/Zp+01Q!%3;~O4!uA~!uA'fHfB!#3Z~!#3Z~!#3Z%!%~g8B!%~18!#P+G!+rK&>c!#OyM!t]'!#Op-!#?i'1Nf0Q>bO2S>e!#Oc0!#8'+22!wO~!#OY,>N!tg0p+01cQ>BO2S>f!#O7->6!sN/!uP%!,/_/!#:e$[!#Gm%!#OT$O2!,m:&!#\I2!%\C$!#\I'!'^-$p+01dQ>M!&6&$!tx$`!vg'!,082p!%^1$!s-$R!#QV-!,|/+2!#r&%!%Fs/c!,0U6p!%l/$Q!%Xg$g!#jR%p+01Jf9f8!,0+%!#F;-d!#]Y4f!#]Y7[!#F54op!&af%>gO2S>hO1S>i!#F54[!#F56!%1O$>j!#F2H[!#F2-[!#F2H[!tM-!#F2-[!#F2&i!#F2,!u7$k!#F2LhQ>k!#F2&!&uI+!s=$!#F2,KO4Q>j!~y&\!#F/1\O!#]YO25p!%np$O2S>l!#]Y2lO!#]Y1lO2S>mQ>l!#FK-l!#FK/m!#]Y=26p!%nb$O!#hrA1F!s%-!#4b1!'R3E!$808>d!#5%AWQ3QQ!'RB'S>n!%93b{!'RG0>n!%S}P!s+$!'Op1!w9%e!+%j$S!&Ik$!wQ+!'P3$!%BS$4O2!#BQ<!s+$!'O7%Hp+01fp+02<fC!%+s~f3f2f1f0O:i2z3H!%Hu%zi2{2H!ub%{i2|3Hc'!s3$|i2}3H!%IP%}i2~3Hk!s@%~!s+$!|M%!sE%!$Qr$!#6'$4g03Ca!~W%p!$U;$!#3g&>fO2S>oO1S>p!#3X'!#r='!{K'oO2S>qO3!#3KA!t&&!sd,B!st0O2Q>pQ>q!~ZKoQ>o!~Z'oO2O<O<!#>NZ!#hw4k!s-&!$,r1S>r!~Q3r!~Q3rO2S>sQ>r!~Q/r!~Q0s!#i+>l!s-&V!tI1!~^&!tx4mp!'S'$O2S>t!tk3t!tk3tO2S>uQ>t!tk/t!tk0u!tk?np!'G\$!#4>A!%B_$!,2Q51!,<B94QO2S>v!s:'!,hX04PO2S>wO3!+9a,7!,ha$S>x!+9]$!s|3!sh'>v!s]+>w!sC'=!sf$S>y!+:E+!sf2!sR,y!+:l/!u39RO2Q>x!+;83!s$%Q!,>?=!&D_/6!'/U%6O2O4f6!&D\,2!,>04DO4!,>I56!s65z!#a%$!,>7q!,<RG25O2S>zQ3\!,>E&!s=%3O2S>!#p5'!s:$4?O2S>|!&F@&wO2S>}O3S>~O3S?0!$J,,!#9MU?0Q3!,hi,!%MH:9O6!,>,G!vHQ!t:9:!%N\CV!vU,!vJ+>|!s/'}!#V}%O3S?1!v<b1!v<2!teFP!%NZ+!vND!+AK-!#_5U>aQ3\Q>z!#_53!srW~Q3QQ>{!#`%O3T!ui$!'jP&!%q&$!'hpV!s+$bi304__x6pB013!#:t$!%Qo%i314__p3!s@$!#6A?2k!,AM-5!,As$3gO2S?!%Gb-?!$O,$!$&7$!s[&9!s[&2Q2@f3Q1Nf4Q46O2O2S?3!sb/3!#8c,f!so$3S?!+t[$5u!#8z%1Nf3!#:D+f8O3Q1SQ1Nf7f8O2f6!sf+5f6O!&N~2!s+5!#BR7!s+$bpB1!vL$!%S|+!s8$1f0!#;1%!#G[-4!#:K%^!#<033h!sU7!sR$!sH%f5p!$Z4%24Q2Uf7!#@-%`O1f6f8f=f>!#@=$>!xZ$!#C}$!#Cw4yi323z!,ne$32i333H!s3&!#|f$!#ZS[O?!#Ro%Kp!#{u%;B!s5/O6Q1NQ>!#Qx,!#RY+!s+$!%fI&343Hb'!z%$4i353Hfw!s3$5!$Rv$!$Rt'101!&bb+!%fS'ni362!se&6!&R,>9cO2S?5O!&Qy-!,bT0p+01Z!$FNE!#}:M;N!#sv1?6!#}+6=WQ!$N]$!#|l&!#~F1;N!sR$!$La%!$KY2!$EN$X!$EN/!$Kb0?!|e$!$KU'!#|2YAp!&^W$!u-+!#|2-=S!#{|<Y!#Vp$CO2S?!~`%!$Pf$!#{y2=OQ=pQ=PO4Q!$SR'=N!s~3?7!|[1Q:G!#yD-]!#yD%\!#yD%!,fH/Q9P!#37%8|Q=]Q;NO1!$\T'3S?8!yT/=[!yA,!$\g+!sD+K!y_-!sz0b!sz/!$[-'DLS?9Q;Nf?!%h3%?8!#Yn/Q!#Yn4S!#Yn7H!#Yn-=^O2S?:O1S?;!#Y_4H!#Y_5?:O2O3S?<!#Y_HHO!#Y_,H!#Y_HH!tM-!#Mq-H!#Y_%?;!$CS,!u7$=!#Y_K?:Q?=!s|&?!#wM+!s=$!$CS&wO4Q?<!#N/%I!#Y\1I!#Y\E=y!#L,1!s7$!t8%={Q=y!$C1-y!#Kz-={!#Kz8>!}x%!#Kn?Q!#Kb>=Q3>!,``V1Q3EO4f4!s=24Q3BO4!s?9!s625p!#I-H41!#AHAg03F@!sa:O6!#B,e!+-b5_!#AW]!--63!#?$$!%a/$Q45Q9O!~u'SQ3gf2O2S?>f!,Z{R!&g\+!$Z5->1!,Rx$s!#6:$Sp+01iQ2Uf?fCp+01DO8!u9$!#[5w!s+$nO!&fM11!&fM&1!&fM2!s+$x!s+$`!s2-x!s>1012xQ!$jL%m!$k3$!$};:<u!%|q0!${~/<v!%|q-!${f-<w!%|q0<sQ!$ow,=6!%|q1=8!%|q-=9!%|q4=7!%{^$??!s7';!$nF-;D!$mq+?!+O?'!$mq&=!%|C$Q=!''s%S?@Q=!so+@!t$&!$m=&?AQ=B!#8|'Fd!$m+C!'s{$!%|P&?@!yc$!%|P&=DQ=E!u`&!#:8'=F!#:8-Q!#:k-J!#;1?G!sD,S?B!sz1I!#;44Q?9Q=Ff<!$5,1M!#;$4O!#;$7D!#;$$9dO1S?C!#:u4D!#:u/9fO3S?D!#:mHD!#:m-D!#:mHD!tE-!#:m-D!#:m&C!%oF,cO2S?E!#:mK9dQ?E!#:m&E!#9='!s=$!#:m&sO4Q?D!#:m%E!#:m1E!#mKK<~O2S?F!#:x1?FO!#`#0?FO2S?GQ?F!#NB-F!#;'-?G!#;'89oO2S?HO2S?IQ1!#m9H!#;-'>y!#:{G!#:E;!#\v2!sE02Q5p!#;3$!#]`&O!&z~aT!,qV0?J!#:^_!#\o-8DO2Q>|O3!+B`,<!&%K'!t5+?J!+?BdP!zR$!~l%?>Q?4!#:SF!#}`$Op+01eQ2U!#:W3V!#:W'f?p!+g_~!$+k%?B!$fA8HO!$fA=A!th%2S?!{=$!#}[2Sp+01RO4S?L!$fA't!$fA&I!$fA0H!#KU/3S?M!$fA,H!#5X/N!#5X4P!#5X7E!#5X%iO1S?N!#5X4E!#5X0jO3S?O!#5XHE!#5X-E!#5XHE!tE-!#5X-E!#5X&N!#5X,hO2S?P!#5XLiQ?P!#5X&P!#5X+iQ?P!#5X&tO4Q?O!#5X%F!#5X1F!#5XE?H!#5M2H!#4|+IQ?H!#5B-H!#5B/I!#5B8=!#{OC!$eC0Pp!#wQ%!z9%!$xW$!$eC~!$eC,!ub$S!zh$!$eC6?M!{{&@!%+K%!{u4!w-$Q!$e@6?5!&My0c!{s/S?QO3S?RQ!|s%!$d~=Tp!&`L$S?S!$e%-!&vi/?KQ?!}I$TQ:8Q?5Q?QQ?K!&xm/?TQ?L!&xmFp!%$'&A!&xs';N!u@1h!~53UO4Q?S!&xs2?!xL$S!&xsAp!&~[&BO2S?V!tA'b!tA0;a!tA1!&xy6!t<$T!&xy/?!&gx%!#3''!t<$!+6,$!#J[$V!sB&!v-'!#4u$_!#4u0!#c%03!s^'!$UX-!'/x%2S?!-Mh$!#^y0_!$]5EP!#^yI=!%rn,?X!#^q7rQ=O!#^q/q!t&0=!se$Q=ZO!$\Q/6!$\Q7!$~^$!#^{'!${e0?X!sp%R!#^{8!&w;-!$~}1!#^C/^!wR%HO2S?Y!sx%N!#^C6>EQ=d!%#,$!%#G'!%#,11NQ?Y!#^C1!%#7&!#^C$b!&j/%a!#^C%`!$Xa4S?Z!&uI+XQ?ZQ!&uD1!%'a,!%$3Tp!+Ei%?!&s`,?\Q4{Q=oO4S?]Q50Q=tO4S?^O4S?_!t|&<p!$}k8S?!,rQ%p+025!&r/524p+023!&r/'22Q=f!vN+p,1AQ=`O2S?aO2S?bQ=hQ=sQ=c!&r1+np!$$R&lp!$k9&jp+01iQ?!{e$hp!&s>'p!$YZ&dp!$[j&b!&r1$!u:@cQ!&r+-!uk:O6!w???!&r+,!zg+?bO2S?d!%''$?eO4S?f!w#,gO4S?h!t:;!%bA&!s-'!tp%!&qx$!tp5!&qx$!st5!&qx$!sU$_!&k/&r!si6!&ql$!sf2!&ql1!&q`$!s_,O3!sZ1!#4K$`!tI%!&kp$!&qT$!sY&O2!sV-O!&qT0!&qH$?_O1!sJ%O!&wt+a!sI'!&q<&?_Q?hQ:w!&mz%!&pv'!w[$O3S?iQ?iQ?^Q?gQ2BQ:zQ?i!&nP4!{Q$!&nP'!w^$O3Q=tQ=t!&nP2?]!#4L'?f!&p^1:|Q!&pJ$?]Q?fQ!&p64?!&p6%?jQ?jQ=oQ?e!td${Q?j!td5=kQ=n!td+=kQ?dO3Q=RQ=R!td3=kO2S?kQ?kQ=nQ?d!s|$|Q?k!&p6-!&p-$=mQ?bQ!&or4=lQ?aQ;4!#G3/TO4S?l!#G62VO4S?m!#G95K!#G9$?HO1S?n!#G94K!#G9/?IO3S?o!#G9HK!#G9-K!#G9HK!tE-!#G9-K!#G9&n!#G9,oO2S?p!#G9K?HQ?p!#G9&p!#Ea+HQ?p!#G9&zO4S?qQ?o!#G<%L!#G<1!-uF$?r!$cDBWO2S?s!$6j0W!tA+>YQ>W!$6_-W!#GB->Y!#GB'S?t!$6b5fp+01P!#=^&uQ!#GT=!&th,Vp+01l!$x&~!$x&,!zY$O3S?veQ?v!&th0=R!&tG'!&t],=t!&t]4aO2O8Q!&tR0`!s:%!&tG/_!s:%!&t7+?`Q?cO3efyQ=`Q=a!#:6+!|%%!{q%!xW3!xE>?sQ?tQ!w2A;:Q!&qR,!w5&!'?%$!w6~!&qU3=a!#EX0`!#H@2w!#Tn/!#G'+X!&qU8?wp+01W!&qU0=`!&qU-=`!vv~!#OX1!vv-p!#Y#&c!#OX~!#OX,`!#OX%`!&q[5=a!&q[,?WQ;=!$cg%!,t,%!z7~!$aN,!vA$L!$Zh~!u?~!u?/Tp!${]$!u?}!#II$X!&o|'?Wf1O6Q=j!$0@%!%I@&O!-fy$s!s+$!&oiC!s+$!&oc$!#qpGn0112A01!%x%$!sz+xi372b0pB2137ODODODi383sfE!s9$8OD!s-%!sS$mi392Hc!s8$9!s8%!tI-!&q-;!tI:m!tC'Q7qf`O6!t9'ODQ1QQ1BQ7@O2g03GDQ7?Q!,Qu07>Q!+TB$!+T2$!+Q,/!+Pv=80Q81Q8!'U%Ifwp+01Nfhfp!wn$!~[~!~[-7>!~[%7>!,Lp+!$6M$!#T^0@Q7EO4eODi3:3sfA!v[$:!s+$8i3;2R!vm%;!t-$`i3<2RG!s8$<!s>%OD!-,~/yQ1hQ!-#u8O7O4ei3=2L!uY$3=i3>3LZB!s3$>i3?4SSP2pB013?i3@4SSP1!s4$@!$7i>0!td$A3VAA!sS$A!sSEB2BY!sR$B!sREC2ST!sR$C!sR+1!sR;D4FRhi!sT$D!sTEE2WM!sR$E!sREF2MU!sR$F!sREG2MI!sR$G!sR=i3H3FI'!w@$Hi3I3Hlt!s3$!s`$!-sIxi3J2IH!th$J!s8$Df1fBfAf@f?fWfVfU!$gq+f4f2f0OC!z3$!$]#$D!tb-^p!thFi3K2Hp!t>$Ki3L2F!v4%L!st$!/AW$_!s+$rp!u$:!s+$[i3M1Q!sa$!#pQ$vi3N2fc!s8$Ni3O2Ft!s2$Oi3P3x3!zq%Pi3Q3x!$G5$3Qi3R3x!tr%3Ri3S3x!u,%3Si3T3x!u@%3Ti3U3x!uY%3Ui3V3x!wP%3Vi3W3x!$]t$3Wi3X3x!$^/$3Xi3Y3x!$^B$3Yi3Z3x!$^U$3Zi3[3x1!tC%[i3\3x1!tC%\!u=$!wz0i3]3x1!s_%]i3^2x!ta%^i3_2!$IQ%_i3`2!/7&$3`g03I<!-`+3!/sE~!/sE~OSeo").
Qed.
End PrintfCore.
End CANSEC1.
