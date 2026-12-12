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
Ltac2 kr_t_F_printf_core_intc () := KReplay.lz_vm "#$ikI47Corelib4Init9Datatypes3nat00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5AsanWDF_printf_core_common6S_HEADI45stdpp9bitvector;definitions2bv00K!u0+7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!w9<6option00I!uQ=Z!sD/!sf24list00I9!wzr6C!wa$<P!wt%model4parg!tZ?bool!yV~!yV;7ctx_all!tg=uni!{?~!{?<4finvC!was3Lib4Step8rw_cells!uO~W4AImg5asegsC56Stdlib6ZArith6BinInt1Z3add!}Q>Z03!wA~!wA98lo!v:&!#3\?7Z_to_b!wku4Spec6Prelim7zlength!vA@1K!~AA2I!y^w5Cells4cell00K!t0~!t0$5K!#9p?2!sEA!v@C1!u6~!u6%1!{h=mul!xM@2!sa<2le!|+~W>!|++iface7args_okC!t{+5Lists7ListDef5skipn!t{<6to_natI!sd:6Forall!#8r>prod!#71~!uh4;fpcall_stmtC!#;m~!#;m&8fp_ca!#7=~!#5K:3sfx!#9ew2FP4frm!#<0~!#<083Fok!uHx3Mem8bytes_a!y,}F_fmt_fp_lib2zb!{|25Logic3and00!~}>t!s]82eq00!v9|7mem_!#@Kv!v8&5FmtFp7INT_MAX!uW9or!#Ig-!#EB72!sFB!#7W=pow!v\x5Frame5munch!|=~!|=91W!uJ~5wmono!#CP~!#CP8hi!#CP%!uQ}3stk!uO~W9F_pop_arg7va_area!t<~W:F_syscalls7got_ssp!t=~!t=/9ssp_guard!t?~W6MonadF6implAM!#I1x5!t2$5mbind!#>t~!#>t+conv_in!#@2~!#@2+;!|v&loop!#Ru~!#Ru8POST!~+x6MState2MS!#33~mkR!#9N<b2z!sC=sub!#:P;!#[P&2!xo{8PropExec7seg_rom!xg~!xg99zb_!#Ri$C!u|<!sF&!#@gwArr;u64s_!t3~3Arr4u64s!uY23Nat3mul!#4]~1M!vv<4andb!zW=eqb!#3~~!#3~'9conv_tail!#SQ=ax!#94~!#94%?!#94$_from_evt!t^=ltb!w{~d4munr!tL<4land!sD>not!#Hr~Fp8ZERO_PAD!uzuLibA5ExecF4evtFI!#k;9?!s<2>Riscv!sE+=machine_state00C!#Jk68eq_ind_rK!#Mb:1!s^86!s^%!#79~pExec6v_slti!#c3@9bv_signedK!#p9C1!sqAD!#c~%_obligation_!#MC<4lxor!swA;bv_un!tl%!#6Vw7ZBridgeA!t4'_lit_!|+$!t=~e:!w_%_b2z!#rs@3Sem5alu64K!sN@5Instr5aluop04!#soH4sext!zB~!zB%8alu!zD%!~HyStepF<sf_evtF_step!vHHinstr08K!vHItree02!sSO1!#BpC1C!#4HX:fetch_word!shZ8is_ecallI!vHM!#Y&=prod!uD=!v;&DecodeC:d!s-$_any!|ox8!x}$ast8sf_congTK!vBY>!#8N&resul!#m=4!#7o$4True01!|S~!|S%5v_!#4A~idgeBinr64_!#5^-!t>~ge6zr_b2z!#5,M:!w,~!w,%7alu_and!#3HM:!sRN5!sRG;branch_cond02!#HH<negb!#86H6bv_!#HXv!|~81!#:nD2w0!#>4@6bv_add!u#~ast<sf_!w1&pc!w_T1!#F6~9evtF_done!#SR~!#SR7<!#L-%eq_msK!#mo;1C4!#C[%9micromega;ZifyClasses7rew_iff!#x@<of_nat!smB5mkrel!#Gi77iff_sym!t034Znat5Nat2Z7inj!tS$!t3A6mkapp!#|8+5!sn$8PeanoNa!#Sh+!t7B!sIA9is_nonneg!v1<>pow_po!sN'I!#9f<!#r5<:pow!sf+!ul4:ZM!uw,!s_$!yi$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!sI8!st13Op203!spE!#s|=unit!}&8!uR&B!u#&C!xb@CZ!sT$Checker_sound!sXA=!sX0C!xv<4f!wa9!z/;2!vSD5Psatz06!sOK4!v~>3Pol!wnF!sp&2!u>N1!|G@!xbF3!yTI!t6A!{[G5!t7I5!u%E7!#4';8land_0_l!#XB;!#7V5!#8`+ltb_ge!uBF3!#En~e6zr_li!#`G<6modulo!sF<9mod_small!tu~ge<zb_lxor_sign!#\7~!#\7&addi!uHx4StepD!#K>'!#\1&!#D/z!#r'%6w0!#LQ{!t1&;lit_ad!#Max!wh39b_addsext!#JQ;3fs!sC>sn!$GS,!$<-82!#Fs~6acc_in!t1zStepF=rng_acc_litZ'!#5AD4!v/C1!#OcM6!sRHmsize04!#Li~st?sf_install_load!#NL@:bv_extract!$Dz=N!#]fL6BvBase@le_!$;1$to_wordI!#PHC4core00K!sOJ1!#R~H9bvmap_set!w=~!w=&load8_direc!t<~Fast=sf_addr_ztobv!#n};trans!#Mx8f_equa!#vQ<9add_assoc!u@~ast6!u@$1!t3~ast7sf_refl!#4-~Aeff_fp!xs$_intro!{0E3eff!#Vl{!td$;sf_acc_conv!#Vn~!#Vn7;land_bound'!$+g~!$+g8nzmask_eq!tI~!tI96S_INTC".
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

  Hypothesis HS_INTC2 : S_INTC2.

  (* [comment removed for export] *)
  Lemma L_INTC : S_INTC.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_intc ()) [] "#-'8p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000Op,2Stp,2Fpp,1Bp,2BSp,2RBp,4SINKp,5TOPOKp,3OUTp,5OUTFPp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tf0OYg002GS11g002jS12g003HS13Q!s%1g003mS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Rg004RQ!tJ$5>S1<!tA$!t9&=O1S1>Q1;O2S1?Q11Q12Q!t@%@O1S1A!sf%5cS1B!sD'6!sa%CO1pB1!xI$D!xD$g006ES1EQ!s%$g006cS1Fg007CS1GO1Q!sA-8oS1H!s4$FQ1EO1!s-,!sJ%!u7/FQ1CO1S1IQ!s%$g009O!yJ&!y,~!y,|OPS1Jg00;HS1Kg00;hS1L!{x4!u;'!u1m!u#PfFOJg00=^S1Mg00?AS1NfGg00@hS1Op,1qg00AES1P!{02Q1<!y8&!s$,S1QO2S1Rg00Ac!t:&!v-,g00C]S1SQ1:f9O2f8f7Q!s4$g00DCS1TQ1Ef<O2O2f6!s?+EhS1UO2S1V!s9%f=O2f5f4O<S1WO4Q1MQ1NfHQ!tz%Q!tu0<!s21!{p&XO1S1YO1S1Z!u2-2S1[g00FFS1\g00FfS1]g00HHS1^g00IjS1_Q!s%gg00JIS1`!t[%a!v]1b!s5/!s$7S1cf4O2g00JhS1dQ1]O1O3S1e!v%+I!v%8!ux%<Q1=!sl%f!sy/gO2S1hQ1\Q1]Q1^!uKV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,cO1!s$QS1i!sKE!s$~!s$~!s$~!s$~!s$5f4O2Q!#5@,jO4!#Dq%fJfIO2!#5M%Kp,2AP!#4r$g00KHS1k!#9$$Q1Op,2VAg00LjS1lg00MGS1mQ!#BX$nfHO2!s$$1!t5,O4g00MeS1oQ1UfIO2S1pg00NAS1q!#=X2!#@%$!#<c+!sH$APg00P4S1r!#B6$PRS1sfJO1!#<f&O3fHO:g00Q2S1tg00QSS1uQ!s%,EQ1EO2S1v!s-$!s',S1wg00R3!#H-K!#H$$O8S1xg00SjS1yfcg00UXS1z!#>U$fLO2fIO3O3g00WMS1{fPO1g00XjS1|p,1FfRO2g00Z_S1}Q1NfQfDg00\AS1~fEO1O4Q1t!#Cz']iS20Q!vZ%0O2S21g00^DS22f0Q1m!#:/&9O1O1S23O1O2O2i201cpB0120S24fFO3S25g00^`S26!t%$OfFQ!#>c$GO2O2Q1hO3S27!t7$!s=$HO2!t,$ZO1S28O2S29Q1Dg00_:S2:Q1Nf0O2Q!u7%1fIQ1~fLO1O4!#F\$i212m'pB1121S2;!uG&24fKO3S2<Q1p!t8$OfJ!t=&M!tT%m!#<U0!s%A!#<s$YO1S2=O1S2>!uz%?!{f=S2@O2S2A!u],N!tD,!#@a$2BO2S2C!sH$m!#A,&<!s/-!#AB-!s>%7!t33D!s51EfLO2S2F!ui&M!tI&P!ui/!t0-!se3GO2S2HQ!xt+ZO2Q1ofZ!sm%!z3%O2S2I!sv$!sM+WO2S2JQ22fW!vvB!yL$!u92KO1S2LO1S2M!s}'2JQ1ofWg00`[S2N!t<1[!tc%[Q!s?%S2Og00bAS2P!sa$6Q1H!sa$b[S2QO3!s8$EfXQ1P!w?%3!t2&!sO+c;S2RO3!t0,X!t0%X!t0&!td-22!sX%[S2SQ2B!ud$9O1S2TO2S2U!t^%VfKQ!#JP~!#JPYbOJ!u<$!|`$c!uI$g00d8S2Wg00eY!u#31q!t'&2APO6S2X!t?$fc!vH$g00gLS2YQ1N!s=/!#7|%c!#FK@!{e&!~N$[!xy+2S2\g00hm!vJ&!vFm!v<&O>S2]O4!u4%jgS2^!tz$!u\$Q1R!s@$!#3m%cp,1AQ1~!{Y&1!s\'lFS2_!sY$!vw,!uo0g00n4S2`!#Hd&k!#M$'ocS2a!#:M0S2b!#Iv'cQ2a!s[+!u%,!sT0cO4!zN'!s$%g011TS2dp,2St!}X%RNGg013>S2e!s<'Q1Eg014`S2f!#9t%3OUTf`f^f]f\f[fZfYfXO:!sN%6NS2g!sN-!#:$&fzQ!#9n'cO2f`f0O7i224cnt'pB0122O5fcg018?!#;'7!#:~%!#UU~,1F!{|82APOJS2hg01:5S2ig01;TS2jfw!#?R&RO2S2k!tc,!w}'1=3S2lf[O1O2fvfu!sV'!#7V-5O1S2m!{:%n!{/%o!sN1!s%s2Z!t<%pO1S2q!#6Q2!s$ES2rO1S2sO2S2tftfsfrfqfpfofnfm!uq,PS2uQ2sf`!#95$SQ1:f`O2S2v!s3%!xP$O2S2w!#C9,1Afb!sV-]O2S2x!s3&W!s=+^!s0+\O2flfkfjfifhfgOOff!v[-!#3@1<!#3U3!#:o-ZO1S2y!u[,z!s/'{!s:,|!u|+2S2}feg01=mS2~Q1;O1S30fdg01>OS31Q1NO1O7O7fL!#63%e!#8V%WQ!#5c&f!~[%!#5^,f!~m/fQ2\Q!#3z%Q!#3u$f!#3u6f!#3u6Q2_!sT$!#3p8fQ2`Q!#3F,fQ2aQ!#3$4!t~2g!t~4g!s{/g!t~5g!t~7g!t~;g!t~<g!t~2g!t~7Q!#4y2Q!#4t/Q!#4o0dfbfaf`f_!#4w$O:!sI$!#4j7~!#4j+gO2fdf0O7!#4b'gQ2hQ2iQ2jf{Q!~c5Q2lf_!~^$zfyQ2oQ2tfxfwfvfu!|I'!sO'!|<$d!{d-dO2S32Q!|/3f!sI-a!s0+[O2S33!s3&bO2Q2v!}J'flfkOOfjQ2}fiQ30fhQ!z_/!xR0i!xR4j!wO/j!xR5j!xR7j!xR;j!xR<j!xR2j!xR9!tj0k!sg/k!tj5k!tj7k!tj;k!tj<k!tj2k!tj5!z<Qhfffefdfc!zD%!z<>p+01C!z?,kO2fh!z?0k!z?+p+01@!zB:c!zB$~f}!zB&|f{fzfy!zJ'!zB0h!yw-hO2S34!zB4j!sI-e!s0+_!s0+fO2Q32!#8k-OOfnQ2}fmQ30fl!z?3!xA,m!w>/n!xA5n!xA7n!xA;n!xA<n!xA2n!xA7!sS'o!tV5o!tV7o!tV;o!tV<o!tV2o!tV3!yoQl!#;Q&!yw%!yoBG!yo,oO2fl!yo0o!yo0D!yo:gO1O2!zc$p+01B!yu%p+01A!zM$f~f}!z''!y{0l!yX-lO2S35!y{4n!sI-i!s0+c!s0+jO2Q34!#6M-OOfrQ2}fqQ30fp!y{2!v~%q!x95r!x97r!x9;r!x9<r!x92r!x95!tA's!tA7s!tA;s!tA<s!tA2s!tA1!yRQp!#8{&!yZ%!yRBK!yR,sO2fp!yR0s!yR0H!yR:k!yR'Gp+01F!yR,E!z0$!yl,!yf1!y^0p!y;-pO2S36!y^4r!sI-m!s0+g!s0+nO2Q35!#5i-OOfvQ2}fuQ30ft!#4[2!x0$u!x07v!x0;v!x0<v!x02v!x03!t&'w!t&;w!t&<w!t&2w!t&/!y2Qt!#I[-fl!y2BO!y2,wO2ft!y20w!y20L!y2:o!y2'Kp+01J!y2,I!yh$!yL,!yF7!y80t!xm-tO2S37!y84v!sI-q!s0+k!s0+rO2Q36p!#5+3OOfzQ2}fyQ30fx!#3v2!w}$y!w};z!w}<z!w}2z!w}1!sd${!sd<{!sd2{!sd,!xaQx!#E{-fp!xaBS!xa,{O2fx!xa0{!xa0P!xa:s!xa'Op+01N!xa,Mp+01Lp!x{+p!xu6!xa0x!x>-xO2S38!xa4z!sI-u!s0+o!s0+vO2Q37p!#4;?OOf~Q2}f}Q30f|!#3,2_f}!wk<~!wk2~!wk/!sK&!t1$!sN1!s9&!sQ%!x<Q|!#Cu-ft!x<BW!x<+!u_%2f|!x?/!tV&!xB-T!xB:w!xB'Sp+01R!xB,Qp+01!#33$p+0!uQ%!xV3!xB0|!ww-|O2S39!xB4~!sI-yO2S3:!s3&s!s=+zO2S3;Q38p!#3Q?O!tc$CQ2}p+01BQ30p+01A!#?86!sG%!wm4C!wm'g01@8!~\'Q26Q10g01B3S3<Q1C!~x/2S3=Q3<!#jK-3>O3S3?g01BS!y^+!sl&!sQ$Cg01D8S3@!sD,O2S3Ag01EVQ1b!sK$;!sC+2S3BO2S3CO3S3Dp,8HS_INTC!wi$[p+01ZO2!$90I!s%4?Q1AQ!$8=%!zB&!$7j%!$8--!s:'!$7~A!$7v%Q1JQ1!#j0~!#j0[EOJ!}s&FQ1RQ!$3_,GQ1[Q!$0l,HQ1hQ!#zb-I!#td$!sC$J!#zb,Q!#z]2Q1lQ1n!#uQ$!#zK2!#n,%!sp$!#z>JQ1r!v{$sfI!#z4/GO:Q1tQ1wQ1xQ1yp+02M!#7v+KO2fHO3O3Q1{fOO1Q!#xm%QO!#vW&PfDQ!#xc'25Q27Q29Q2;Q!#vA$2AQ2CQ2FQ!#r}-YO2Q1ofYQ!#ro2VO2S3EQ22fVQ!#r4+3EQ1ofVQ2NO2S3F!sW,!#qO$fVO2Q!s=%OQ2V!#5rB1Hg01Em!s9'O2S3Gg01GKS3Hg01GiS3IfXQ1UO2S3JQ3IfY!s3$O2g01HFS3K!#6Z-]!#i}%W!wf$EO1O8Q!sH6g01J5S3LfYQ1O!#v[%VO2Q!$@z$3JQ1m!uB$Q1Un010!s#$20000O2O2fWfVO8!s>1!#7i>2b!x/,`O2f]!#=#/`!#]L+u!#7`/!#>-$!#U{%!#Cw,fkfj!#75/]!w_%x!#7'3_!#7',Z!s0+UO2Q!#]5'YO2!#Q[/Ofc!sj'm!#ez8!#e[$S3MO!#hW-3!xz$OfbQ30fa!#7C-!#}t$!s+~!s+l2000i233padpB1123i244digs!s4$4i254j128!s4$5i263ahi!s3$6i273plp!s3$7i282za!s2$8i293s2!sg%9i2:4PFXA!s4$:i2;2B!s2%;i2<4body!s4$<i2=6prefix!s6$=i2>4arg!t:%>i2?1!t8%?i2@1w!s1$@i2A2fl!s2$Ai2B4ar!u,&B!s+$0i2C1k!s1$Ci2D2i4!s2$Di2E2st!s2$Ei2F1m!s1$Fi2G2fc!s2$Gi2H2F!sI%Hi2I3x31!s3$Ii2J3x30!s3$Ji2K3x29!s3$Ki2L3x!vG&Li2M3x27!s3$Mi2N3x26!s3$Ni2O3x1!s@%Oi2P3x1!s@%Pi2Q3x15!s3$Qi2R3x1!u#%Ri2S3x13!s3$Si2T3x12!s3$Ti2U3x1!tj%Ui2V3x1!tj%Vi2W2x!t5%Wi2X2x!t4%Xi2Y2x!t3%Yi2Z2x!sc%!~{$R!#4bAQ3GQ3Hf}g01LES3Pf~!#4C+Lb!#4{-Q!sT+Q3If|!#4w%RQ3I!sZ&S3SO2!#4S0!#@D$1HQ1E!t1$NCS3!s;$Ag01NaS3Ug01O?S3V!#CZ&Ai2[2xpn0112[!#4C&S3Wp!#M:%{!#5f:!t9%!sO&Q3Lf~!#5h+z!#5h+R!#5h@{fz!#5h2!s401!#5v>1]!#Fa/F!#][%!#5|+S3X!#Fg$F!#Fg/Z!#Fg9}!v3'Yp+01X!#Fg+!u[$Vp+01Up+01!ur$!#G3$p!#G,'!#6X-!tU$!#6B+!s5&S3Y!#6h2p+01E!sO1@O2S3ZQ!#Fv&p+01AO2S3[!#6w%~O2S3\p!#HC?!#Fy$I!#Fy%H!#Fy%G!#6\+S3]Q!$/U-}Q!$/P,~!$/P8}Q!$/K0~!#>;$~Q2s!#@j$g01PfS3^Q1N!$#n'RGS3_!#=`D!{N%!uu$Q3!xI$A!{}&Q!{n0SQ3I!sD,S3`!{g7!sw$!#I{$@Q3!zg'UQ!{[,C!{U3ap!#O|'f}!{X?EQ!sR&Q3L!tW&!{['|!{[,S!{[A}f|!{[^_!{[0H!uH%E!#OA2HQ2h!$'#$\3ms!$&~$\!{i,[!{i:~!vA'Zp+01Y!{i,Xp!{nE!{i3D!{@1DO2S3b!{i7F!xX%[Q3;!sU,BO2S3cQ3!tX$!#Pt<!{R%J!{R&I!{R&H!#?0,4fU!{+,~!{P-p!y8$!{S7!s@%!sP1A!sP,Q!{K-Q!{FQB!{F&C!{F8`!{F&!sD,!z?3G!{C,B!{C&E!{C1E!{C3dp!#XK/@!{F?GQ!sU&!{F&C!{F,~!{F,`!{F@!t3$f~!{I^a!{I0J!#h/%!{I3J!{I&!{B3]!{B9p+01A!vC'\p!{k%!{E'!{U%p!{O@!{E3F!{E1FO2S3e!{E7H!x9%YQ39Q3bQ3cp!#910p!{B1!{8%L!{8&K!{8&J!{8/S3ff!zi-B!zi$g01SNS3gQ1HQ2!yl$!zz+E!zzdf2!zw&G!zw8I!t4&UO2S3h!s6&!sQ%S3i!{/7K!#@5%2!{+&I!{+1I!{+3!#nD$p!#[/&D!{+?KQ!sU&!{+&G!{++p!#<y$!{/'h!{/>S3k!tY%!|I%!{5^e!{50N!#j2%!#@5-l!{8%N!{8:a!#7T91!vL'`p+01_!{5,^p+01]p!{O+p!{I6!{53JO2O2S3m!{8,JO2S3n!{87L!sR%o!sR,GO2S3pQ!#@5&p!{]%S3qQ3ep!#9+?!{U%P!{U&O!{U&N!{U1r!#N&&012[!{>,D!{>/gQ!{N,!xL$!{OXQ2QQ3Pf1!{M8hQ3I!sA-!z64p!#bp'f1p!zdD!sT,Q3Lf1Q!z/N0Q!yJZQ2Q!#b=$!xb$!yNX3mQ!y+%3oQ!xa%3!$4o%f!|E$!sp$!x^`!uB$?g01SlS3u!wF$!w^&!xN,!$MB$3vO2!#5^$!sF$vO3g01TFS3w!#5\+!xvVf1!#555F!#4}%xQ3I!tV0S3y!x|7Lp!#oO'!sU'p!#5|$!y&=!sZ/3L!t4,!#4m,DO2S3z!#4p&x!#4p?{!#>Q%!s^%!yg2S3|!yj2!#4s>f!#4s/O!t#%L!#4s-}!zO%O!zO:b!zO2!y8$ap+01`!z?,_p!zDE!#4g2K!xx%~!#4$+KO2S40!#4g6M!sR$41Q3qQ3c!sX,IO2S4!#=c%!#3Z'2S43p!#Fu?OOS44p+01Q!{5&P!{5&O!{5/i2]1b!v,$]Q3gQ1;g01TbS45Q43g01VJS46Q12!$[f$47g01W2S48Q47Q1Ug01WUS49!s4%O2O3S4:O2S4;O2Q1;!{c$;f0!~?,3P!$JTz!s%/2r!#`O%4<!#`^-!s$1S4=!sC=!sI'>O1S4?!{I$U!$[DA!s%~!s%72L!u4C!s$aS4@O2S4AO2!z'%BO3!y<%S4C!y?%!xD/g01XHS4Dg01XfS4EQ1:Q43O2S4FQ!$\;'2qO1S4GO2S4HO2!vs&4HO2S4I!t5'JQ!t,&EQ3T!#3i+!yJ$4>!ti$2!~i$6!tP2Q4Df0Q4@O2Q!u',KQ4BO3i2^1z!u3$^Q3uQ1;Q4BO2Q4Fg01Y!#7\'O1O6!s}&4J!s^$eQ!{l$!{@$g01[?S4L!s6'O6g01\gS4Mg01]OS4N!|>%^;S4O!{u$:Q4:O3S4PO3S4Qg01^fS4RQ43Q4:O2!t:,QQ4BQ1;eO3g01`PS4S!#8`N3|Q3}O5S4!~W$!#551!~]BQ48Q1@!}G-!yr%!%$01!$e~13Q2!|F4S4U!s95VQ49Q1@Q4V!~v%Wg01b9Q4N!tE$>!|\'=O1S4XO1S4Y!sW$!s?$!sv$2O3!sQ,2!sN$Z!sI&4Z!sD%:O4S4[!sq$5O1S4\Q2ig01beS4]!v{$!s+?g01cR!$Rx$4^g01d?S4_Q1;!#6;$2Q4^O4Q!s8+ZO2S4`!s;2`O2S4a!s{'^!s?%Q3c!sd&!sQ+,2gpO2S4b!tT1!sW'40!sW&S4c!t',^O2S4d!sR2p+01V!sT+eO4S4fO4S4g!sE,bO2S4h!ul7!sj-X!sj+i!tS&2tO2S4j!tj43!sP+k!uF'Q1VO2S4l!uD:1!v[4\O2S4m!tU6T!t'+nO4S4o!vR$30!x#=!sb-Y!sb+p!u9'oO2S4q!t_42!sP+r!wY-t!wY$s!u;92w!sZ+t!tA,]O2S4u!tZ6U!sT+vO4O4S4w!sn'kO2S4x!uA>Q3~!sc+y!u$'BO2S4z!t76W!sR+{!w#/aO2S4|!t-:q!sZ+}!sX,[O2S4~!t06S!sT'50O4S51O4O4O!#3O%!#?i%!#;N'<Q!$\a/52p!#?M8Q3uQ1BQ1AO1S53!t:$AQ4WO2S54!#GJ$53g01daS55Q1NQ2}O2Q54O3dS56!sc$HQ2QO2S57!#Gw$g01ecS58Q4WO1Q2Q!sP$9!t5'ug01fcS5:!#nl$5;O1S5<Q4_Q5;g01gOS5=Q!sD$Q4[Q4\O4O2S5>!tX&<g01goS5?!t'%5>!t'$@g01h`S5AQ1;!#3C$jGS5BQ3_Q2i!zn=!s+$50Q4~!{y&|!we4Y!#34,!#3#9!#D9'LO2S5C!wh+D!w},_O2S5EQ4{O4S5FO4S5G!sC,cO2S5H!t&1pQ4jQ!~2%l!tD>!#Ev,!$t@$5I!~=+uQ4vO4S5J!{Z$5K!}pC!#6=$S5LQ!}[53n!uL+MO4Q!}N,tQ4dQ4e!t1%NQ!|ZA!#HL1!#Ua$5O!t%+P!sN%f0O2S5QQ4iO4Q!#6&+rQ4mQ4nO4S5R!t>%S!{`%RQ!{A%Q!{A&P!#Gh,2i2_1tpB012_!#=d$f0O5g01kOS5T!#Gz'kkS5UQ1V!~:%5VQ!#GE33TQ1U!#@[&?Q4@O2S5WO1S5XO2S5YO2S5Z!#Bd&!#AZ%5X!#AC2!sl$f0O2O2Q!sU+!#A-&5ZO2Q!#B|$!sT%5X!v@%[g01mRS5\Q5Xg01oBS5]Q5WO1!#@8,!tt/5[!t/+e!sE3!t-&V!t9+4BO2!sU45V!s5&4Mg020fS5^!v<&3S5_g021RS5`!vO'!tS+5_Q5Z!#Ae$Q!#A`P!#S7+iQ!#Rr8Mp!$=p,!#Rr+F!#Rr>!sZ/!#Rr9EO2S5a!#Rr&i!#Rr>5b!#Qq$!$>$$!$0]N1g!#Ra/P!sn%M!#Ra,5c!#Ra$P!#DR/S5!#?H&!}u/!|v55PQ4z!|>+!|,%!|&B!#E5<<!#E56!#O%-!#EJ,4XO1O1S5e!s,%fO1S5g!#ED35h!s95i!#EW%5iO2O3S5jg023;S5kQ5^!#E/%!#EJ-!si$!#EJ/1=O1S5l!sI-g!sI0!sd+4Y!t0%mO4S5nQ4\!#8a+!vtE_!}O,!v|8!#<b2!s%'3MO1S5oO1S5p!uk,qO2S5r!wV8!#<u$!#<m'5jO2S5s!#<m&Q!#<h$5!}^$sO3dS5tQ!#<]&Q58Q5j!#<X+u!sp$!#<@%Q!#<;'!ur$!#<;$!#^9%5<Q5?!sa%5v!sa$wQ!#<1&Q!#<+I4nQ4m!#9h%h!#8?23b!#<+MMO2S5x!#8['yQ4a!w;$S5zO4S5{!#;w+dO2S5!#B-05L!#;wSO!#5N%!u2%!#:d$S5}!#9Q$~!#;tB!#>p$S60Q4qQ4c!#;[1!#>&%O4S61!#;[PM!td-S62Q5QQ4pO4Q!#>_'5M!#=q'63!t1%!zL&SQ!yr%R!yr&Q!#;N-!#;I%5_Q5Zf0O5Q!#;D%EQ1UQ!#ii\!#cf$H!#cS$65!#7b9Np!#|c'!#7b-G!#7b>!sZ/!#7b9F!#qE'65!#7_>66!#xV%!s[%!#7_Nh!#7_/Q!sn%N!#7_,67!#7_$Q!#cB3!wu&!y`-!xz562!|8'tO2S68!xZ+!xI%!xFE!#ig$^!#<\/!#9'Ml!#5,3S69!t:%!#4V9!#9-9!#91:!#WU=3!sb4XO1S6:O1S6;!#8y,6!#a],S6!#aMD6>!#9Q%6>O2O3S6?g023gS6@g024S!#9S5!s{$!#9S,U!sA-<!sA-2Q!tl%A!#M{/!s+%!u%/O1S6BQ49Q6AQ6B!tS%CO4S6D!#9t%!w&'1HQ1;g025ES6Eg025cS6F!#B~$Q1VO3S6GO1S6H!#OA5!v~0!#e1'z!v2;IO2S6J!sn6!#:=,6KO2S6L!#lY16Mp!#:NE6?O2S6N!#:N2rO2Q6NO3dS6O!#:N/6?!#:N'6P!#:N8!vL$O4O2S6Q!#:N-!sa$6!sa%Rg026PS6SQ!#:P4!}0El!|}9f0!||;2i2`1y!}%$`S6T!x-%Q6EQ!w|'g0287S6UO3S6VO1g028\S6WQ1:Q5rQ4OQ6AQ1:Q6CO3O3S6XQ!sB+!w`%4\O2S6YO3S6Z!wN-101Q6Mg029AS6[Q6HQ5qQ6IQ6KQ4\!y|$CQ3u!vS$IO2!s1'KO2O9O4Q5T!~}3!z>'6L!~Ba!s2$!#D'$!z7;\!}C'\!{n%]Q!}>$:l!|{&!#CH'5l!}98U!s<'!}+&YO1S6^!|k'^!s{%_O4S6`!|k7Q6GQ3O!#C,6<Q5oO1S6!%d>'S6bO2S6c!{f3d!{fH]O2S6e!{f26LO2Q6e!zi$f!{f1]!{f,g!{f:`!{f+h!{f0]O1Q6h!sa$iQ6SQ!zG,V!yf&6L!z&-_!z&%j!sB,!yw%k!yw3dQ6[Q6GQ6KQ3NQ6b!yr'_!yg&3NO2S6l!yu'!vL$m!yx&g02;^S6n!y}0!wS-3O!vd:S6og02=DS6p!#<q&RNGQ1EQ!#jS+Q6o!#x[+c!#x[6bp!$$F$oQ2t!s9&!#x^AQ5OQ5CQ2wQ5IQ4!$5z$nQ!#w\$!$7/<!$#h$!uE@qQ3uQ3_Q6o!w{%!s1$Q6qO3ef!v'$c!u&1!t|Hp!$A>Ip+!$j5Cp!$#<2!$uZ7p!%&b5g02?BS6r!%?9$!t9$!$@G%WQ1\Q1vQ5=!#DN$!$an'O4!s@5AP!$c#$APQ1nO2!sI7Fp!sI%Fp!}j3!%N3,1!sb81B!#IY$!$cR$!sI%dQ1vO1O3!s$%S6s!$cc$!u7$3S6t!u:$!%2c'!s>+u!$p[/PQ2\!%LT8!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO!$gZ-!s$<S6vO4S6wQ!%,w&!vM$!%$p+S6xQ!%#o&!sA&!$zs1S6y!sH32VAQ!$nV/4S6z!wW2!y22!#:3+<!s81!#E@,6:O1!s$CS6{!u}+!#908!s%9!#Bp3!%_R$!s$CS6|O2O1S6}!%S7,6~O4S7!ud06|Q2cO4S71O2S72O2S73O2S74O2S75O2S76O2S77O2fYQ6rQ6tQ77fU!s1$uQ76fQ!s1$wQ75fM!s1$xQ74fI!s1$yQ73fE!s1$zQ72fAQ6rQ70Q71f=f<!#AS$!s$,!$p`~!$p`Y!}l%Je!%75+g02?]S78Q3DQ26Q1Eg02@DS79Q3AO1S7:!$p-$Q79Q3BO1S7;O2S7<O3S7=g02@dS7>Q1!#P,$6Q10O1Q79!sp%O1!s?$0g02AI!s9%Q79f1!sI$f0O1!$N|%0f1f0O3g02Af!s1$2!#fq%`i2a1x!s1$aS7?Q3AQ7:!#<G%7:O2Q3CQ7<g02BI!t8%!tW&!s%$g02BoQ79!s%&1lg02COQ1bQ1n!sj&1nO2S7@Q3BQ7;!s~';O2OBO<S7Af:O4S7BQ7=Q78Q3?!u9+Q3=O1S7C!s1$>O1S7DO3S7EQ!v%?7?Q3=Q7!#EY&7CO2Q3>Q7D!s7'DO2O<S7Ff<O4S7GQ7Eg02D2S7H!$zO%!$L2%7IO1S7J!$[+$!uT$IO!{S$KQ!sQ/HO2S7LO1S7M!sQ-!s7$NO2S7O!sT$!u4$P!sG'DO2S7Q!s?$!xZ$R!s?'!xc$S!s?$!uq$T!s?'CO2S7U!s?$!yE$V!s?':O2S7Wg02DWS7X!%dy&<Q!&$p$S7YO2S7ZQ22Q1UQ2BO2S7[!sb'YO2!s?'SQ2B!s7$S7\O2!$lE-S7]!sV&!sd%^g02E?S7_g02E[S7`!s`%f1!yc$000i2b2Ha!yd$bS7aQ7^Q7_!tA'!t'/!sF$bQ!u+%2TO2S7cQ!tl+2T!tl,U!ta3d!s|&!tL%2T!tL,!tF'e!tF0!sh0!sF$f!zW$dg02F?S7gO1Q1FQ7gO1g02FkS7hQ1Ef!x]$ig02GIS7j!yv$g02GgS7kg02HKS7l!s;'I6S7mQ1KQ1Kg02IUS7ng02J5S7oQ!sL&Q!sG'Q!sB%YS7p!|O%KDS7q!t_$UO2S7rg02KgS7sg02LNS7!#]~$4O2S7uO4g02M1S7vO7S7wQ2~Q1KO1Q7wO8g02MQ!t<,!}+$xg02N3f0f!#NG$HQ2RO2S7y!#Is$g02Nef0f2O2Q2RO3dg02OQ!tX%f1O3O4S7zi2c4__ffpB212ci2d8__varmap!s8$di2e5__wit!s5$ei2f4__x1!wP$fS7{!}_$1!$d\%!vq$|!wR-fS7}!#RB$Zp!$fu$i2g7__arith!sx$gi2h8__sat129!s8$hi2i!s8&30!s8$ii2j!s8'1!s8$ji2k!s8'2!s8$ki2l5cstr4!s5$li2m!s5$3!s5$mi2n!s5$!sS%ni2o!s5$!st%oi2p!s5$!t=%pi2q4cstr!s4$qi2r4LZB!sB%ri2s3LU!s3%s!$yo-Q!#5;%GQ7EQ7JQ7KQ7MQ7OQ7PQ7QQ7RQ7SQ7TQ7UQ7VQ7WQ7ZQ7]Q7aQ7bQ7cQ7dQ7eQ!zy&!s%%\Q7gg02P0S7~g02P\S80!yj%Q!#7C%Qn!sO$!$CQ&g02ROS8!%,~$_Q1`O1O2S82O3Q!s;&`O2S83O3g02S8S8!&#e%7gO1O3!|3-SdS85Q1EQ!|9%2O2S86f1!s5&3O2O4Q!|B&Q7k!{j7Q!|%9Q!{|'TBS87!t0$uQ!{j&!%xA%2S88O3S89g02TeQ!sL&!sI%!%o}%2Q!|`&gO2O3O4Q!|?$8:!|?+8:O8Q7xQ7z!{>%!{2%!{%%!zy%i2t4__x!#h{$ti2u4__x!#;x$uS8;!wL,2!%}6&0!{E$8<Q1Of2!tI&!sD,1!vC%=Q1Of3!sD&!{o/!s+$!$xw$uS8>f0p,1qQ79!#9b+QO2O1S8?p+01PfxO!{/%g!{z%!{n%!{b%!{V%!{M%!{D%!{;%!{2%!{%%!zy%!zq%!zj%!ty+p+01C!tH0DO2S8@O1S8AO!&#`$e!sT23z!s?+!{Mo!z8%!z6'Q7i!yk_!y`$s!y0&28!zb%!y-$B!y-,B!y-CS8C!ti$of0!sk$Q1of1!s0$!#5,/8Df0Q8?fwO2!wmr1oQ8A!t?$eQ1oQ3z!s2%fifh!wBl7{Q!#7>&Oft!u9t!#5`q!y<2!#4G$86f1g02ULS8E!#r7$4S8F!yV`89!yV-@!yV-G!yV,G!yVC!#3V$S8H!u4'oQ8<!su$!s1$=!s1$!~w5S8If0!}K0R!~m%J!wk%sO3!wkr1o!~<&B!tE0E!tE%KO2S8L!t{$e!sQ/5aO2S8M!s?&!~j~!~joBO2S8N!x=+O!x=,O!~mEP!~m,B!~m+B!~m3Qf0Q8Jfr!~mxK!t?$!wN$5a!s2&!wA~!wAc!w;%EO2!wI$u!w>+R!w>,R!w>ES!|L&2E!&:7$!s0$1!w>3T!#4t&q!#4t~!#4tv!#4ZmG!#4Z,U!w',U!#4ZJV!#4Z0G!#4Z+G!#4Z8W!{T$!w?%p!#4Hv8L!tJ$!{Y$8M!s2&!wW~!wWGg02UjS8X!w\9w!#4>F88!wn&O7S8Y!wp,Y!wpKZ!u3&20!#N3$!#Ek&[O2S8\Q20Q7|Q1o!#Ed&]!x,9^f0Q7Dp+01[fo!x,t!%5R&p!$I`$S8_Q1o!s3$!#Z=$2eQ20Q!s<-!%M-$!#5%~!#5%E!xF\g02VNS8`!}C'MO2S8a!xV-b!xV,b!#5MDc!xM,22f0!%P#%S8d!xK&22f1!s;&!#5`0e!#5`$Wfn!#5`~!#5`c!w_~!w_2!#5w,sO2S8f!#5z'gO7S8h!w],h!w]Ei!}+1!%=e%S8j!}&-!t6&k!w`3l!w`%Vfm!w`t!|z/IO2!|a&I!&Gy%!|an!#6'2!#HB$!x&+!wk;!#>fD!$t5+8mQ7sQ8m!wm&!#;FA!sS%!xB'O7!x/;Q!%Y4/!t=/n!s>/!x>%f0!wfu!t62!w_r8iQ!yv'Yfl!yv~01L!yv+L!yvu!~x~!~x68`g02W5S8o!yb$NQ1:O3S8p!#7\,q!~},q!~}Er!#7\2!%/b$!#7Y-!%'Q$8s!~z1t!x&%Sfj!x&sOuO:O5!$GS/!$/N0!$1?$2RQ3OQ!$3Q2p!$]:94eOD!syEQQ6JQ!$=438u!s|@5Yg02WXQ5XO1O6ODi2v3sfE!uC$vOD!s-%Q3vf0O6i2w1H!s8$w!$J+Xv!%-x5D!#kg$8v!$J89Jp!%<J'!$-R-C!$J8>!sZ/!$J89B!$J8'8v!$J8>8w!$IH$!$/[$!%5NA!$JF>d!$JF/M!s|%J!$JF,8x!$JF$M!%-b9`!$5,0!%5{$!$2t$!%-b+!$2zF!$P_2I!|1%yQ42!%-U6!%/%$8zQ3eQ3ZQ3p!$5Z%!$3e<!$5Z$O!$zV%N!z9&M!z90p!%P#%6!u]$wp+!%Xk$!s5&!#|9$n20!v~%1012!w/&!sF&0O1Q!%MN-!%UT-p!#oY$!#64%@!%UZ'Q!%MX1!sZ3A!sZ+A!sZ&Q!%FI3R!%=c%HQ2!}-$!sf/E!sf+E!sf+!%>Z1!sT-D!sT+D!sT&g02X:S8{!|0$!yJ$!#tk%8|Q2!#sG$E!u:+Q3P!vC%!%Op$8]!t7%Q8[!sF,2f1!sF&!#x2%8}Q8]!sF,3!#tR$!sF+g02XV!s|%f0!wC+001!{D$!u='`!s+$aS8~!ta&8}pB1!s>$112aS90!#6[$FQ1UQ!$&{$7=Q7Af8O4S91!$#y+7EQ7Ff:O4S92!s3$HQ8@O1S93!vD%Q8AO2S94!#;%&!#:{Pp-0!#:~qg02Y6S95!sE7f3O6O7S96!#y3/!#orBx4__p!#w{$xS97!u%&20Q21f1O2S98Q!#w~0!s+$xS99f0!yS&S!yS$!s0$f>!#Pcr!sv&wO4!yK&2QQ3!{a$8|O2O3S9:eQ9:Q!%@`qxQ65!%@C7!%NM%J!%NM+S9;p!&&H/!%@P@Q!sU&!%N:%HQ!%?lA9<!s701Q!%?/R!$8j'!#F|$9=p!%??Z3~Q!%>u$!%>_'42Q3pp!%>BB9>p!$\k$!%>B<!u;$!%>=%Q45Q3eQ!%=X>4Dp+01G!$u8$9?!%6n+9@!%8s'9A!%8s4Q4D!$sX%3eO2S9BQ4HO2Q!%8K'9CQ!s]&!$2N$Q!#xU%;Q4KQ!t&+!$ub&!t`5F!%8M19DO2Q9BQ5!vo$Fg02YZS9!t&&!#47$!#4#$93Q!#3lZ!#3iYh!#FeN9!v$$8jQ!#FD19G!#FD&>!#FDs2!$wZ,9CQ9D!%;U%3eQ!%/S$L!s1'O6Q4MQ4N!yL$PO3S9HQ4R!s4$!%;--9HQ9D!$xGW9<!}+;!{ABQ4W!%+N$!$nb3gQ!%5w2iQ!%5Q43p!$k+&9I!%0{&Q9=O2S9JQ!%4Z3w!$l43!%2+&9!zT${!%+l$!%0_0!%0@<56Q59Q5@!$p}A5GQ!%+G8}O4Q9JQ!%'b%9KQ30Q!%%EG!vz$_!xB'p!xB$Q9@!$m$-;Q5UQ9=!uO$S9LQ!%%A7!#Gy%!}W/H!#39%M!s-&NO1O2O2S9O!%%M1!s[%9!%%{%9PO1S9Q!~m,!t33!%%e%!sm+!#3%0!t[-9Q!t>%R!%%}1!s>'SQ5\Q9QQ5]Q9PO!%%s8!sq'S!tB%R!%%x;9=!t4+9@!#EX%!sU/9L!s5&4MQ5^!vn&3S9TQ5`!v|'!|M,TQ9R!%%ndIp!$U2$UO2S9U!%%{7!#<R%K!#<R-Vp+!&FU-!%&0@Q!sU&!#<R%IQ!%%LA!%$g8!{4&9!$|nH!#8[-9M!#8Q,W!$}-;!%%+:5jQ!$~B1!tRJ9O!t:=!$}h;5tQ5uQ!$|DC5{Q!$zm8r!~E&!$z3$9XQ30Q!$x<N!z:,WO3Q9O!~E'!#KL$9NQ2QQ8~Q90f0!}{&I!}K&YQ4@!}e%g02[>!$$9%I!%O7$9ZQ2!yz$[!zA$oQ4Hf0!tC&^S9\!~F&9ZQ9\!#JB/;O4S9]!#JB2=O4S9^!#JB%!$%j'GO2S9_O1S9`!#JO%79Q9_!xg%a!sQ0IO2S9bO1S9c!sQ-b!sQ%d!#>3<XQ2BQ4!t7$e!$G,+4G!$G,'4HO!$G,09f!$G,/4G!$G,39g!$G,/!sh0!sF$h!#LAs!#K]-!#f]?!#`#'2Q2qO1O3S9iQ7s!$=d&uQ9iO3S9j!#`@&!#v>Fx!u,&98!xw%Q1Of1!y=&k!#v$5x!#LJ'X!#LJ'XfC!#LJBi2y!$E1&!sP%yi2z!s8'!$='$!tv%!#e_N9[g02[^Q!{6$Q!zW%!zG%9`Q9aQ9cQ!yU>9eQ9fQ9gQ!xA=!#Dnd!#lqVrQ7sQ!x4+!sSA9jQ8`Q!#e{,!xcC!yY$j!#X:'Q9k!|<%9k!#ed%!x`/!#F@$XfC!#F@Gy!s+$!x5TO3O6!#4l+HO2g02\A!s5%!xBS!x6;9FQ!#H^&VfA!#H^u6!#T;69NO3!#T+bQ3HQ9U!#>Z%K!#>Z%l!#>Z6O!#>Z%M!#>Z-mp!$mT/H!#>Z>OQ!sU&!#>Z%K!#ei/G!#ei'9U!#ei=!~p%!#f\$!%0xOi!#eX/R!sn%O!#eX+!#?m$R!%AV09n!%:@EvQ4u!%84$!#H[+!%9t3EO2S9o!%:MMNO2S9!#KJ+qQ4|Q4pO4S9!%Wm++01eO2S9!%Wm060Q4jQ5M!#>[$!t4=!#fd,PO!%:J,!%9S'O4S9t!%:GB!%=3$S9uQ4qQ5D!%N|2!%<R$O4S9v!%:GPN!ta-S9w!sK0!#K$/f0!#Jg$O2Q5LO4Q5|Q4f!#B^+T!#A>%S!#A>%R!#XJ:g02]kQ5rQ46!%%i$O2S9xO2S9yQ!#LR%!#Jv$;O2S9zQ5=!s4%!tb5!%xP%9{Q!%+/19{Q6UO3O1S9|f0Q!%'J/001O4!s{-VQ6MO4S9}!#M4/!x%,Q5qQ4\!t7%~!to&!td/!tL+9|Q9yf!#nk-100O4Q!t$5V!sm?!u;-f0O3O1Q9yQ9~!$~c0!s}8!u#-9!&ir%!t5HQ1V!vJ$:0f0!t810!t84uQ9zQ9}O!%v#'O!#N;%5rO2!tE&S:1g02_SS:2!tZ+6!tW<:0Q:1!uW;e!s]?!v6=eQ6Ug02aBO6Q6Zg02be!x5+6Q6Xg02dMS:3Q5r!zA&3!tp>9|Q6XQ!%2#2O4S:4Q9}Q9z!#P=29n!}&&!~4/!}N5!|{+9{!|bSQ6?Q!%9|'!t:Kl!t24S:5!t5%!%8k$!}q6Q6OQ6PQ6RQ5A!xi$z!%JoKeQ4d!#5?%!%_u4e!#7HMOO2S:6!%IX'h!u=$S:7!#7E-fO2S:8!ui1uQ4j!%II$!#7EJQ!#7E-!#6Q'O4S:9!#7EB!#:8$S::Q4qQ5y!#7E2!#9J$O4S:;!#7EP!%LL-S:<!sK%g02f8!sS$;f0O3O2Q60O4Q9sQ5F!yT,Ug02fU!sM,!xY%!xQ%S!#Q\5!{5$!#QQ&!{62!y?+L!zN:]Q!%7_'!sR'!#3o%!#3l$=!%A?$:=!$&p6S:>!z><fQ6gQ!%5w$!#Tf4!w^/!vx5:<Q4l!v94S:?!v<$!#Du$!v/=`!u736UO3Q6jQ!%6p3:>Q6[Q:=!%6p56lQ!%6Z-g2!#:{&0O2S:@g02gSS:A!w/%O1!#4+&0!zY/!'Wj32p!%$D,:BO2S:CO2S:DQ1bO4S:EQ1dQ:@O1S:Fg02i6!t,%!%+8$2u!'YN'O2Q:C!$zN$p,6RG_stkQ7@Q7y!#V+/<O4!#V%2>O4!s0$!$4~$!#UY,JO2S:GO1S:H!#UY+!s7%IO2S:J!$P0~!$P0L7uQ7sg02j`S:KQ1EQ88!$<a&!%[I35f!%+T/:L!$ju,!#P/`u!#UK+!tN+:!%K-$:M!$>$H!sc$:M!u3'nO2O3!#VI/!uU,uO3!u-+!#VSI!#L0'of0Q2uf1Q!ut$!&q+%f1!$l\$!z@%N!$Rw$1OQ:N!tW$!#W$$2u!$%W$!s$%!$N/4!$lZ$!%,6%2LO!#|Ks:g02kCQ:@Q!|u,O2O6Q1t!s;1Q1\!s7$EQ:FO3!#g$]I!{o$!#OI$:O!s6&L!s6&P!#OY6P!#OY%N!#OY,:Qp!%>4/I!#OY>PQ!sU&!#OY%L!#OY/H!#OY':O!#OYC!#}{$!#OYOj!#OY/S!sn%P!#OY2S!#hH0!#7+%Q6cp!#7,6!%L&<!%7f-!%SI4!%8x0!'Z%+O1S:RO!%7Y2:S!s95T!%LX%:T!}@%Ug02kdg02lPQ2R!%Vu5!sk$!sQ$V!sD&2B!sD-RO!%Vx'47Q1m!tc$S:WQ!&=$$:W!sb%XO5S:Y!#CY/!#:|D!#@T-!&=HU3Q!&<MDO!v3$ZO2S:[O2S:\!#?R8!tT-!wL'!%NQ+O2S:]!xU8O7S:^!%N@/:!|5$_!%N@2cO2Q:_O3d!%N=/:U!%N=&!%N:8!vo$O4O2S:`!%N:-!s^$:`!%'}$m<Q!&J[+!tl%!%My$2kQ!&8u':XO3O3S:aQ1bQ1Ig02njQ1:g02oS!s-$301f0O1O4i2{2bs!{L${Q:[!#@D%1ug0311S:bQ1DO2Q5=Q!s1$g031Zg032C!yF$;Q:Vf!#E@=!s+%{Q5E!#E{$9sQ!#{}$!#GkBP!#FW+5H!x1$!#Ge-gO2S:c!yu1:Q4j!#Vg$!#GeJR!#Ge/!#Fq&O4S:d!#GeB!#JH$S:eQ4qQ9q!#Ge2!#Ij&fO4S:g!#GhP!#Yj-S:hQ4lQ9uO4Q:8Q5z!to%!#4O$!%S|'cQ6Y!#GU$UQ30O5S:i!z{$O4!#DI%a!#E^%:^O2S:jg0333!%Cf%SQ1R!%EL+9oO!%HY,+01D!s62C!s6-!u/&7N!'1[$!sL-B!sL51!'}E4!s2m!&H`>!s$H!u7/Q:[O1S:k!%Kj-nla!uY/!+F3$!uZ3!'pC$2!ur?!%J61!#8H-n!tkI1V!s4+6}!%JM<!vkX!+&{>!s$4!td04!xp3A!s6,^Q1cp!$Gc&!%O<D!s$%Q1iQ:[Q:afzQ!&6~%]O1!|?$]Q:kO2O2g034aQ:aQ:!&ky$RQ79Q1iO1!sA$6MS:l!~v$a!#[A+1RQ:WO2S:mO2S:nQ:DQ!sK5!#[f$2kO2!#;2$2Q:nQ:3Q2kQ47Q:XO3Q:2!sq'O6g036kQ1E!~$+O1Q:m!#Lx'OQ1Q!sn&S:oQ8{Q1EQ:oQ:mg037H!sK%!sH$3O4O6O6S:pg037k!s@$:BQ1QQ1i!%FP%:BO2O5O5O:g039PQ:jO1O;g03;6!#DG/:!uG$;g03<dQ:iO1i2|1v!~i$|g03=L!#D@%:aQ:DQ1bQ:pf0O!&/q$T!sM%O6!$1K+5xQ!#<:$qQ!$1K5p+01NQ!#<`$rO2S:s!$1-0p+01MQ!$0u3f0!sZ$O2Q!sW+!$0p2!s`%!sL%S:t!$/_'5xO2S:u!$<q%MQ!$<l$M!#Ok/=!#Ok4?!#Ok$!#r$%!#Ok,KO2S:vO1S:w!#Ok,!s7$!t8$y!$=V~!$=V,b!$=VMQ1EQ8d!$=S1!%B<%!$|-tO2!$4d6:u!x1+t!$4_5:u!wv&:[!#:q%!sM/:q!s5&!$,C$!yz%3S:zQ5`!z0'!tA+:zQ:t!$4W`9l!#LH%M!#LH%{!#LH6Q!z5&O!#LH-|p!%c[/J!#LH>QQ!sU&!#LH%M!#LH/I!#t{+l!#LHC!$5q$!#LHOk!#LH/T!sn%Q!#LH2T!$5j6!#A&-!#@A4:hQ:\!#?n/S:}!#Gs&VQ!#GT$U!#GT%T!#M'A<!#;L0!s8+<!sA4!s5$!&7S$!s$%S:~!#:$2S;0!s951!#M'%;!#LX$;2Q!&7H-28!#L^+!sd$!%r`+!sA/!t:$2O3Q5mO4S;3!#L[0!#DR9!#DA$!#Ci1:s!#gf,sQ:fO4Q4xQ!va/!%lI$!va4!%rN1;2O2S;4!#K41:]O2Q;4!#K42;2!#K4@!uH$O4O2S;5!#K4-!s^$;5!su$!&6URiQ4a!#Gw$:8!$D^$!#IaCQ!#Ia,|!yz$!#Ia-hO2S;6!w%4j!#i'$!#IaJS!#Ia/!#Hm$O!&UmD!#K}%S;7!xC05Q!x;-!s<&t!#Kn-!#IfN!#l3/:\Q::O4Q:cQ9r!#Qe+W!y5&V!y5&U!$<c<pQ:[O3Q:s!#j8%g03?!sj$NQ:Z!#;i/>O4S;8!#;l2@O4S;9Q7EQ:HQ:J!#;o/LO2S;:O1S;;!#;o+;:O1O2S;<!$/DT7Q99f0Q22p!',r$!$i6%[fr!#_=rQ!u_%!uO/;;Q!u&V!$|'B!$5yE!#dg%Z!%7O'!${5;!w&%:Z!$zkt!'qv%!t-%r!#d9$:rp!$&>&!$B$%!#;R,1mQ2K!#6Z$=O2S;>Q!&<k\:{!#<y%O!$%I%!#<54S!tJ&Q!#<v,;!%Rl$!s_$!zL$!#<v>SQ!sU&!#<v%O!#<v/KO2S;@!#bC&{!#<yC!$3^$!#<yOm!#<y/V!$d|&!#<y1V!$2v0;A!#6aEpQ4|!#34%c!$Hz$!#6aCRO2S;B!#3k&9sQ::!#6d0iO2!si0;7Q4j!#X#$!#6aJTO2O2S;C!#ZU3O4S;D!#YGB!#9'$S;E!#6g/68!#6g7!#8t$S;F!#6jRR!tr%G!#6m-eO4Q;6Q:7O4S;H!#6p&X!#6p%W!#6p%V!$2=3^Q3w!|3/:ZO2S;IQ!%2z/p!#Zo&!sY%f0Q;>g03A1!sZ%!#75-?!#Kx4A!#Kx$:wQ:y!#7//MO2S;JO1!#7+,JO1O2!%,ITcQ!%8{&\fsO2S;K!#3oq2S;LO6!#3t+;>!#3t$;>p!#~m&Q!&16-!{i/!yM;!y<2!xY/!wT%PQ!#4T$!vF$N!#BZ/!yK'!xYHS;OQ!&2?3!#5+:P!#5+%N!#5+;R!tm+!#5+,!&/^1K!#5+>RQ!sU&!#5+%N!#5+/JO2S;Q!#5+&P!#5+C!'RY%!#5+Nl!#5+/U!sn%R!#5+2UQ2hQ;O!$o#+i!$o#0!$no$hp+01g!&5S%:[p+01ep+01dp+0!#[y$!&3q$p!'6u+;GQ;BQ2wQ;CQ:6Q42Q;NQ9pp!$oP?!$~w$!xT@RQ!&5S$;OO!&5S&;OQ;RO3ef?p!u7$!u&0!t|Hp!&5qgQ;Mp!y70!&5j2p+!++HCp+01AQ!&5X-V!%$G%WQ!&3\,VO3S;SQ!&3\3!s>$TQ!&/'-VQ2\Q6vO4S;!'P9$!&0N&V!&0N,;VQ!&0+-V!&0N4;W!sH3!&0N5;X!tI26{Q6~O4S;Y!s<0!&,~%;ZO2S;[O2S;\O2S;]O2S;^O2S;_O2S;`O2f_Q6rQ;SQ;`f[!s1$TQ;_fW!s1$UQ;^fS!s1$VQ;]fO!s1$WQ;\fK!s1$XQ;[fG!s1$YQ;ZfCfB!#;+$!s$,!&,~~!&,~]VOJe!+??,!#9s-@O4S;a!#9v2BO4S;bQ7E!#GS&!#9y,NO2S;cO1S;d!#9|,c!#5&$e!#:#S!%hT,!|L$F!#]Yr!+PM-Q!ua%!uQ/;dQ!u+V8;Q!%qu7WO2O1S;f!w<$f~!%qu~1IQ:IO!%q`6IQ;Q!s?+!uhlCQ8Df0Q;ff}O!%cfu:I!%oU+;Q!%oU%ofn!u7l!z#-Ufz!u9t!w-lHQ!%lt3X!yl%g!u2%yO!%lt{HQ:xO2S;h!%lb2HQ;@O2S;i!s?&!udlPQ8Qf0Q;gfx!ylxx!%jT+;@!s2&!u3lSQ!%hI&U!%xRu!tulVQ8W!w&$!tx%v!yVw;h!%f&+;i!s2&!u8lZQ!%c5,afuO!%c5~TO2S;j!$mK%T!%c5-!s<-!%c5&!uYj!$qB&!&1f%Q7~Q8!s8$!&1$%aO2!s7'2Q8!#{p$!&1-8!%{`&!#]5$f!s632!s6'!%|-&2!sA'O4!s2/O4O4!%_{~!&1B+2m!#>y$k!%Zd+!$sd'!tFP!%AA94O6!t^A;kQ8`Q!%f+,!%f%/!$DnH!s+$x!x4,8\Q20f3Q22f2!%g4$;lO!+7\,2O2Q;lO!$x;/!$D\-!$ti,!zT&]!#N1$]!#PX%]Q;=O2f=ftO5!{rr!}lliQ8lQ!#VVr!}a0O!%K|'O!%\|'!u5k1!$vI~!$vI9!%cW$!%{t'Q8g!$uwR!%VZ$f1O2Q!%hR2!#:H$[f!#H0s!tJ1p!#JB$!%r7+!w^r!%cs,_!&&Iu!yu/R!u=+R!u=urQ!%a-&YfpO!%a-wi2}3FLB!s9$}Q;IQ;LO6!s4%!%_2&ODi2~3sfA!s5$~!#lH/!$t[$!$]|02Q!%a`:!$ov7!%a`2!sy1!%aC$!s_;!to%!#n&Z65Q:O!''b7!#6@%L!#_r-mp!#YR/!''o@Q!sU&!#_r%JQ!''6A!'&QB!%5~$!s2%!'&Q=!$0-'!$tY+!'na%!#y=$!'&hReQ3PQ9YQ4@O2!%^&$212w!y/,!wF'HQ2R!%[H%F!$t9&;n!sX,!whX;n!%Sk/8vQ3x!%eF7!wt&H!wt/op!#^4/!%eS@Q!sU&!wt&FQ!%drM1Q!%d5Q!#n5%lQ2RO!'yg%!%dBW!%d,'!%co-9!u?$!%co`i302HppB01!sD%!%cl61!ux$!%cl7!sD-2!s/$!s'$O8!xcC!+_D/p!wC'!&qg2O:Q!+?,/3]O7ei312NXpB2131!t5TB!t02fy!+`YA\!#i^/E!x1%B!#i^2E!+@s/Y!+#Z9|!xq'!'x\%!xq+!&ufF!#tp2B!#mp$c!%j26!+8L$3\Q38Q3Z!sE%f}!tJ%!$9u+!#gf2!yE%H!yE&G!yE&F!yE-7S;peQ;pei322LU!wJ$2i333LZB!s3$3i344SSP2!yg$4i354SSP1!s4$5!%jTBi363VAA!sS$6!sSE72BY!sR$7!sRE82ST!sR$8!{;Ci394FRhi!sT$9!sTE:2WM!sR$:!sRE;2MU!sR$;!sRE<2MI!sR$<!sR=i3=3FI'!w@$=i3>5H!+Q%$013>i3?2XP!s2$?i3@2Hc!s2$@i3A2Hw!s2$Ai3B3Hfl!s3$Bi3C3Hi4!s3$Ci3D4PF!u|&Di3E4PFlo!s4$Ei3F3PL!xP%Fi3G3PF!xO%Gi3H3PF!u9$3Hi3I4PRNG!s4$Ii3J4HPFX!s4$Ji3K4BLEN!s4$Ki3L4BEND!s4$Li3M4B!s^'Mi3N4BOD!xW%Ni3O3FOK!s3$Oi3P3FR!wC%Pi3Q3FPC!s3$Qi3R3A!sM&Ri3S2Hk!s2$Si3T3A!sL&Ti3U2HS!s2$Ui3V3PA!tP%Vi3W3DI!tO%Wi3X3LOW!s3$Xi3Y2F!w]%Yi3Z2_H!wB$ZpB012!$KA$!#~Q$5!s+$!#6F$!#3/$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$[!s+$?!s+$@!s+$!{y$2B!s+$!y7%!u9$2!t~$2E!s+$F!s+$!u'$2H!s+$!tv$2J!s+$!v&$2L!s+$!vP$2!wB$2O!s+$!y=$2Q!s+$R!s+$!v5$2!$O$$!zq$2V!s+$!u~$2!x4$2Zi3[2H!t:$3[i3\4fue!yb%\g03Bl!#6O%!-#t~!-#t~!-#tNOXeo").
Qed.
End PrintfCore.
End CANSEC1.
