(* reloc-zl14c fa228c1499fe84a6f31d4089b66623d0 *)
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
Ltac2 kr_t_F_printf_core_fmtu () := KReplay.lz_vm "#%&}I47Corelib4Init9Datatypes3nat00C:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5AsanWDF_printf_core_common6S_HEADI45stdpp9bitvector;definitions2bv00K!u1+7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!w:<6option00I!uQ=Z!sD/!sf24list00I9!w{s6C!wb$<P!wu%model4parg!t[?bool!yX~!yX<7ctx_all!th=uni!{B~!{B=4finvC!wdt3Lib4Step8rw_cells!uQ~nW4AImg5asegsC56Stdlib6ZArith6BinInt1Z3add!}V>Z03!wD~!wD:8lo!v<&!#3b?7Z_to_b!wnv4Spec6Prelim7zlength!vC@1K!~HA2I!ybx5Cells4cell00K!t1~!t1%5K!#9z?2!sEA!vBC1!u7~!u7&1!{m=mul!xP@2!sa<2le!|1~nW>!|1+iface7args_okC!t|+5Lists7ListDef5skipn!t|<6to_natI!sd:6Forall!#8|>prod!#7:~!ui5;fpcall_stmtC!#;y~!#;y'8fp_ca!#7F~!#5S;3sfx!#9px2FP4frm!#<=~!#<=93Fok!uJy3Mem7mem_!#=F{3Mem8bytes_a!z<~F_fmt_fp_lib2zb!}525Logic3and00!#47=!tn}5FmtFp7INT_MAX!tl82or!#3=3!s@&eq!#I{-!#EU72!sFB!#7a=pow!xiy5Frame5munch!|C~!|C:1W!uL~e5wmono!#Cb~!#Cb9hi!#Cb%!uS~3stk!uQ~nW9F_pop_arg7va_area!t=~nW:F_syscalls7got_ssp!t>~!t>09ssp_guard!t@~nW6MonadF6implAM!#IHy5!t3$5mbind!#?-~!#?-,conv_in!#@E~!#@E,:dec_digits!t?~!t?-;!~?&loop!#TT~!#TT9POST!#3Nx6MState2MS!#4V~3mkR!#:v<b2z!sC=sub!#;x;!#]4&2!xs|8PropExec7seg_rom!xk~!xk:9zb_!#TH$C!u~<!sF&!#DFxArr;u64s_!t4~!t4$4u64s!u[23Nat3mul!w>~!w>:<rw_CB!uk'!tM~!tM9A!#59+!tR&!#EI2Peano2le00!y/<3app!#:m~!#:m&?!#:m$_from_evtK!#S|A!}gv4LibA5ExecF6acc_inK!#U0@1!tR{StepF=rng_acc_litZ'K!#JL:1C4!#5O%9micromega;ZifyClasses7rew_iff!#X5<of_nat!smB5mkrel!sk34Znat5Nat2Z6inj_leC!tv77iff_sym!se>7inj!tu$!tUA6mkapp!#\P+5!sn$8!{/$Na!~J,!t7B!sIA9is_nonneg!vS<>pow_po!sN'!#O274True!#Q;=:pow!sf+!ul4:ZM!uw,!s_$!yw$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!vZ8!st13Op2!wG8!sp24!sIE!#g#=unit!uuH5!t5E3!wK<8B!sm&!sH6!zX-CZ!sT$Checker_sound!sXA=!sX0C!z0<4f!xs$!#8S@!#7#~pF<sf_evtF_stepI!#{w9?!s<2>Riscv!sE+=machine_state00K!#~AC1!#r$@D!#r$%_obligation_1K!#}d?5Instr5instr06!sRHmsize04K!#~dG4tree02!sSO1!#H_C1C!w7Y:fetch_word!shZ8is_ecallI!vtM0!$&-ADecodeC:d!s-$_any!#G&x8!zw$ast?sf_install_load!ykA6bv_add!$+CH4sext!svA:bv_extract!#s0=N!xSM6BvBase@le_!#h-$to!xQ$K!xQY>!}L'result01!xYA3Sem4cor!}v$!sOI1!vjI9bvmap_set!x~~!x~'load8_direc!t=~!t=$=sf_addr_ztobv!#DB78eq_tran!$$HA;bv_unsigned!#TR~!#TR$9b_add!{G$!v?x4StepD!uF'_!#7r&!}2$!#G^6f_equal!sC86eq!#Gz6!#E5'9add_assoc!x[~Fast6!x[$1!t4~Fast7sf_refl!#>1~FAeff_fp!|9$_intro!~OE3eff!#?p~epF;sf_acc_convK!#K1<1!|w<ind_r!|M~!|M&6!{1$iC!vRD2w0!~UA9bv_!~S{!#c;,6w0_lit!u#E5alu64!#ArGaluop!y#w!w438alu!w6$!#D,M8!}\~Fast8sf_congT!tbN5!sRG;branch_cond05!#<LH6bv_ltu!ui~!ui/!#5W~Fast<sf_!u{&pc!#3uzExecF4evtF!#jn<ltb!#:/;!#s5w3Lib7ZBridgeBinr64!#>Q'!}t$!t?~ge6zr!t3$!#^};ltb_!$+}v!wW-9evtF_done!#i;~!#i;9!#eo%eq_msC3!#7[$7tactics<!#@/%_helpI!#J]Htree!#\<7!#YD51!#;473and!#c~,!#Ur$4List9app_nil_rK!#W+?!#_8/!#ZxD5Psatz06!sOK!#[$>3Pol!#Z^7!sp82!u>N!$1n<6eq_dec!#c+16Specif7sum!$QM%!w38not!#hK8or01!zN~!zN;!#o<,0!tg<2!#^_E7!zBI5!sqF3!#g#75False!$S[~!$S[:@!vC-small!#aBD7!#58@g!#4%~!#4%97S_DLOOP!#6Z~F8evtF_cut!uV~!uV::dloop_pos!#:by6ExElim9ex_elim_5!$L8:6firstn!{PF6!txy3Tac5dfa!#W@z3Tac>call_ctx!#O@$I!t7|4ibnd!$U|z!t/,1!vI}6ibs_!$Jg{Tac8!wR'!t1y!$2R$B!$Jj&!#\W$por!#{+B;!#{s%_rev!sQB9and_morph!sOB8or!sN'!#TL6!t<%fl!slB3inj!sI68ZifyInst7Inj_Z_Z!#}]Dapp!~FF1!w_~e=disjoint_from!xq~eB!$f|&!xq-!t=yCells:!t:%size!|J}F!uJ5!#Lu|!ve%Fstk!t<-!x,'!tA~e;munch!#gI%!t6~<!t6%weaken!t7~e7outside!t2~e6sub_fp!w^~e;wmono!w^&!$?q~!$?q8sink_call!$9h<snd!sC=fst!#PG6:skipn_all!$hL<3max!#7%>@!$5_$_!$fu$_eq!sp<8max_spec!$?Q7i!$gy<!sC0!$4j7!sc5!$4j3!t->8min!tg&!vB5=!$>C$_!#DZ$!xj~!xj:6S_FMTU".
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

  Hypothesis HS_FMTU2 : S_FMTU2.
  Hypothesis HS_DLOOP : S_DLOOP.

  (* [comment removed for export] *)
  Lemma L_FMTU : S_FMTU.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_fmtu ()) [] "#0_vp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4g0000S10g000Op,2Stp,2Fpp,1Bp,2BSp,2RBp,4SINKp,5TOPOKp,3OUTp,5OUTFPp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tf0OYg002HS11g002kS12g003IS13Q!s%1g003nS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Lg004SQ!tD$5?S1<!t;$!t3&=O1S1>Q1;O2S1?Q11Q12Q!t:%@O1S1A!sf%5dS1B!sD'6!sa%CO1pB1!xC$D!x>$g006FS1EQ!s%$g006dS1Fg007DS1GO1Q!sA-91S1H!s4$FQ1E!sB&!u/2FQ1CO1S1IQ!s%$g009Q!y<&!xw~!xw|OPS1Jg00;KS1Kg00;kS1L!{j4!u;'!u1m!u#PfEOJg00=bS1Mg00?FS1NfFg00@nS1Op,1qg00AKS1P!zz2Q1<!y0&!s$,S1QO2S1Rg00AiS1S!t=&!|&-9f8f7g00CdS1TQ1:g00DJS1UQ1Ef;O2O2S1Vf6Q!sB'F0S1WO2S1X!s9%f<O2f5f4O<O4Q1MQ1NfGQ!tu%Q!tp0<!s21!{c&YO1S1ZO1S1[O1S1\!u-,]O2S1^g00FNS1_g00FnS1`g00HQS1ag00J4S1bQ!s%gg00JSS1c!tG%dO1S1eO1S1fO1S1g!t_'h!vx1!s$,S1i!s1,jf4O2g00K2S1kQ1`O1O3!v8+H!v88!v/%<Q!~h%lO1S1mO1S1nO1S1o!t#'pO2S1qQ1_Q1`Q1a!u]V!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,j!|V;!s$'S1r!sIC!s$~!s$8S1s!sKE!s$QS1t!sKE!s$~!s$vS1uf4O2Q!#5O,!#D|%fIfHO2!#5\%Jp,2AP!#4x$g00KRS1v!#9C$Q1Op,2VAg00M5S1wg00MRS1xQ!#Bc$yfGO2!s$$1!t2/g00N0S1zQ1WfHO2g00NLS1{!#=n2!#@?$!#<y+1q!tV$g00P@S1|!#BD$P^S1}fIO1!#<|&O3fGO:g00Q>S1~g00Q_S20Q!s%+1EQ1EO2S21!s-$!s',S22g00R?!#H6K!#H0$O8S23g00T7S24f`g00UfS25!#>k$fKO2fHO3O3g00W\S26fOO1g00Y:S27p,1FfQO2Q1Dg00[0S28Q1Nf0O2S29g00\RS2:Q1Nf1fFg00^5S2;fGO1O4!#Ds$i202m'pB1120Q1~!#DW'_^S2<Q!v~%!ss$=g00`9S2>f0Q1x!#:b&9!xq$2?O1S2@O2O2i211cpB0121S2AfFO3!sk&FO2!s0$OfGQ!#?O$HO2O2!sr-!s%G!#;z$Z!tD%B!s,%C!z[>2D!tE&!t@$I!t>,!#?q$2E!sE&x!#@:&<!s/-!#@O-!s>%7!t,3F!s51G!t1%!u]$J!tC&KO2O2S2H!tH'!t0-!se3IO2Q!w<+U!sp$fU!sm%!xz%O2S2J!vU$!sM+RO2S2KQ2>fR!vjB2?!u41!tD'L!sw'2KQ1zfRg00`US2M!t61V!t]%VQ!s?%g00b<S2NQ2<g00bVS2OQ1H!sc$c0S2PO3Q2OQ1EfSQ1P!w5%3!t4&!sO,PS2QO3!t2,S!t2%S!t2&!tf-2>!sX$d0S2RQ2E!u`$9O1S2SO2S2TO2O2fGQ!#IN~!#INY]OJ!u9$!}L$^O2S2U!vQ%dMS2Vg00eo!u&31q!t-&2APO6S2W!tB$f^!vH$g00gcS2XQ1N!s=+S2Y!vb$M!t2$!#EE@!{^&ZO1S2[!xp'\O1S2]O2S2^g00iE!vV&!vRm!vH&O>S2_O4!u=%k@S2`!u$$!ue$Q1RO4S2a!vL$:!s>&1AQ2;!{a&1O4S2b!sb%l`S2c!s_$!w1,!y_&!u{%g00nOS2d!#Ga&!#9b%g010?S2e!#9D0S2f!#H|'^Q2e!s[+!u/,!sT0gO4!z]'!s$%g!#5E$hp,2St!}c%RNGg013\S2i!s<'Q1Eg015?S2j!#8n%3OUTf[fYfXfWfVfUfTg016nS2kfUO1O:!sX%8_S2l!sX-!#9+&fsQ!#8r'^O2f[f0O7i224cnt'pB0122O5f^g01:Q!#:/7!#:&%!#To~,1F!|@82APOJS2mg01<HS2ng01=hS2ofp!#>S&RO2S2p!tc,!x/+?HS2qfVO1O2fofn!sV'!#7h-5O1S2r!{B%sO1O2S2t!sN1!s%s!|_%u!tA%v!#6f6!s$AS2wO1S2xO2S2y!#Sk%UO2fmflfk!u1-3!#P?$2zO1S2{O2S2|fjfi!sX&SO2S2}!vH,eS2~Q2xf[!#<X$!sJ$[O2S30!s3%!y#$O2S31!#Bi,1Af]!sV-XO2S32fh!s5&YO2S33!s3&WO2S34fgfffefdfcfbOOfa!t}1!#4'-<!s57!s/+[O1S35!v4036O1S3!#<d'S38!sC+2S39f`g01@BS3:Q1;O1S3;f_g01@dS3<Q1NO1O7O7fH!#6|%`!#9D%VQ!#6Q&a!#3:$!#6L,a!#3L-aQ2^Q!#4_%Q!#4Z$a!#4Z+!#4W+a!#4W3!sB$c!sT$!#4O8aQ2dQ!#3},aQ2eQ!#3_4!t~2b!t~4b!s{/b!t~5b!t~7b!t~;b!t~<b!t~2b!t~7Q!#5X2Q!#5S/Q!#5N0_f]f\f[fZfYfXQ2kfY!#5I%Q!#5D8w!#5D+bO2S3=f_f0O7!#5?'bQ2mQ2nQ2oftQ!#3@4Q2qfZ!yN%>fsfrQ2tQ2yQ33fqfpfoQ2|fnfmQ34!sU'!|H$_O2O2S3?!{W&_O2S3@Q!|>3a!sL%A!sL&\O2S3Bfl!s5&]O2S3CQ30fkfjfifhfgffOOfeQ39fdQ3;fcQ!zn/0!xa/d!xa4e!w^/e!xa5e!xa7e!xa;e!xa<e!xa2e!xa9!tj0f!sg/f!tj5f!tj7f!tj;f!tj<f!tj2f!tj5!zKQcfaf`f_f^f]f\Q2kf]!zKA{!zK,fO2fc!zH0f!zH,x!zH:^O1O2fwfv!zE'CfuftfsQ2|frfqQ!#7H&!zE&cO!#77+cO2S3D!zB4e!sI-`O2S3E!#<:&faO2S3FQ3@fofn!#9I$fjOOfiQ39fhQ3;fg!z?3!xA,h!w>/i!xA5i!xA7i!xA;i!xA<i!xA2i!xA7!sS'j!tV5j!tV7j!tV;j!tV<j!tV2j!tV3!yoQg!#;`&faf`Q2kfa!yo@p+01@!yr,jO2fg!yr0j!yr,|!yr:b!yr${fz!yr'FfyfxfwQ2|fvfuQ3@!yr0g!yO-gO2S3G!yr4i!sI-dO2f!#B'%feO2S3HQ3Dfsfr!#6F$fnOOfmQ39flQ3;fk!yo2!vr%l!x,5m!x,7m!x,;m!x,<m!x,2m!x,5!tA'n!tA7n!tA;n!tA<n!tA2n!tA1!yFQk!#8o&fefdQ2kfe!yFDD!yF,nO2fk!yF0n!yF+p+01A!yI:fO1O2!z:$f~!yL'Hf}f|f{Q2|fzfyQ3D!yL0k!y%-kO2S3I!yL4m!sI-hO2fx!s2&iO2S3JQ3Gfwfv!#5M$frOOfqQ39fpQ3;fo!#4=2!wv$p!wv7q!wv;q!wv<q!wv2q!wv3!t&'r!t&;r!t&<r!t&2r!t&/!xxQo!#7P&fifhQ2kfi!xxDH!xx,rO2fo!xx0r!xx0E!xx:j!xx'Dp+01C!x{'Jp+01B!yY$!#4Q%|f~f}Q3G!y+0o!xa-oO2S3K!y+4q!sI-lO2f|!s2&mO2S3LQ3If{fz!#4_$fvOOfuQ39ftQ3;fs!y+3!wk$t!wk;u!wk<u!wk2u!wk1!sd$v!sd<v!sd2v!sd,!xOQs!#60&fmflQ2kfm!xODL!xO,vO2fs!xO0v!xO0I!xO:n!xO'Hp+01G!xO'Lp+01F!y0$!#3Z%|!xo$!xf$Q3I!xU0s!x2-sO2S3M!xU4u!sI-p!t?%!#GE&qO2S3NQ3K!y`$f~!#3n$fzOOfyQ39fxQ3;fw!x[3cfx!wY<y!wY2y!wY/!sK'z!sK2z!sK'!w|Qw!#4`&fqfpQ2kfq!w|DP!w|,zO2fw!w|0z!w|0M!w|:r!w|'!wn$K!w|'Np+01!}R$I!xA$!w|&G!x;$Q3K!w|0w!wY-wO2S3O!w|4y!sI-tO2S3!u6$E!s8&uO2Q3Mp!~{+p!~r1f~OOf}Q39f|Q3;f{!#>97|!wL2}!wL'g01BN!}{'Q2OQ10g01DJS3QQ1C!~?/2S3RQ3Q!#j3-3SO3S3Tg01DjS3U!y:+!so&!sT$Cg01FPS3V!sD,O2S3Wg01GoQ1h!sK$;!sC+2S3XO2S3YO3S3Zg01H!|+$AQ1^Q1jfmfhO5!t+/fmO2Q1jO3g01JEfwO1g01LIS3[!tz%Q2kfwO1O2Q1iO2p,8HS_FMTU!xD$Vp+01UO2!$8eF!s%-?Q1AQ!$7l%!zk&!$7A%!$7]-Q!$7X%!sC+EO1!$7f>!$7^%Q1JQ1K!#jr~!#jrZHOJ!yT&IQ1RQ!$4O;Q!$43$!$3{&?!$3{3J!x;$!$0''jg01LcS3\Q1Cf4Q2;f=!#nu%!$1L-2O!vS$UQ1Cf5O2f?!#u9%xQ14O1f@O2Q2NQ2!#oO$EfBQ1W!#Tr%O!w<'f@!sx$EO1O3!s=-Q2kfC!#h9%!sB$!#:-'<!t0/BO2Q1zfBQ1xQ2rO1S3]O2O2S3^!sr7_!t|$OQ1xQ35O1S3_fBO2S3`f@O3!t1&!v+%NQ!$31/uf7O!#}m7OfN!sZ+P!#}m,Q!#}h2Q1wQ1yf!#r&&!#}V/!#rP%!sp$!#}LJQ1|!z_$}fO!#}B/MO:Q1~Q22Q23Q24p+02K!#6q+QO2fNO3O3Q26fUO1Q!#{{%WO2Q1DQ29!#?/%1fIQ2;fJ!#{b+!#{\/2AfI!#zk'!#x4%2HQ!#yW0LO2Q!#yJ&2G!s5$!#x[$M!sG&N!xA%!#x7/[!x>%[Q!#x%2XO2S3aQ2>fXQ!#wL+3aQ1zfXQ!#wG2\!sm%\!s?+!zC+HfXQ!#w8,Y!#w88XQ!#w30Y!sv%Y!#w31!t_+TO!#FQS!#a%-U!#a%Dp+02\Q!#`wM!#`h02!#B>/!~b%TO2Q3?Q!#`R$3AQ3B!zq+Q1^fW!uJ$!#`;8!sN&!#|Q:<Q3!$A}1!#hu&b!#`s5!yw+!s+~!s+c2000i233pad!{p$3i243pre!s3$4i254j128!s4$5i263ahi!s3$6i273plp!s3$7i282za!s2$8i293s2s!s3$9i2:3pfx!s3$:i2;4PFXA!s4$;i2<6prefi!sD%<i2=1W!s1$=i2>2jj!s2$>i2?1!ti%?i2@1!sS%@i2A2x!tK%Ai2B1!s1%Bi2C1w!s1$Ci2D2fl!s2$Di2E4arg!tb%E!s+$1i2F1k!s1$Fi2G2i4!s2$Gi2H2st!s2$Hi2I1m!s1$Ii2J2fc!s2$Ji2K2F!sI%Ki2L3x31!s3$Li2M3x30!s3$Mi2N3x29!s3$Ni2O3x!ve&Oi2P3x27!s3$Pi2Q3x26!s3$Qi2R3x1!s3%Ri2S3x15!s3$Si2T3x1!tr%Ti2U3x13!s3$Ui2V3x12!s3$Vi2W3x1!t]%Wi2X2x!t5%Xi2Y2x!t#%Yi2Z2x!sJ%Zg01M@!~;M!#D1$!#IA%fyfxQ2kfy!#GBCX!#7O'p+01C!#W+&!~N-!s>$!#GK/U!#GK9z!#GK&!t[$S!~f&!~W%yO2S3cp+01Rp+01Qp!#Hf$|p+01Op+01NQ3O!#GU-!tV$!#G5+!s5&S3d!#G[2p+01B!sO,f|O2S3ep+01M!s8&}O2S3f!s3&{O2S3gp!#IA'p!#I80p+01GO!t`$FQ39p+01EQ3;p+01D!#3G+g01O4S3hQ20Q1;Q10O2S3ig01OUS3j!ws%O1g01Q9S3k!sI%!u'/!$+L0!#zO+S3lO2S3mO2S3nQ1hO4S3oQ1kQ3iO1S3pg01QY!#=6'loQ2~!$--'O2Q3mQ1hQ1yp,6RG_stkg01SDS3q!yG$!wI$rQ3qQ1HQ2QO2S3sg01S^S3tQ!#GM-y!#66$uQ1iO2Q1zg01TES3vQ3uO1S3w!#7'%2zO1S3xO1S3!t%$!sN$eS3{!uc$E!sy$v!se%UJS3|Q3uQ3w!tN$EQ3wO2Q1iQ3y!s7'!sj$}O<f1O4Q3zQ3t!#IU/qO2S3~Q1j!#<6&Q3vQ3~O1S4!$:o$[O1S41O3S42Q!tR+!sh$O1Q3v!s[%O1!s?$0g01Ul!sn+f1!sI$f0!#D?'0f1f0O3g01VI!s1$2O3i2[1y!{|$[!s+$@S43Q3~Q40!u9&40O2Q1jQ41!s7'1O2S44O<f3O4Q42Q3tQ3Z!u5-WO1S45!#C-$!s7$XO1S46O2S47O3S48!u@@43Q3WQ45!t<'5O2Q3YQ47g01VlS49!ub%!sg&!s%$g01WR!t8$!s%$1wg01X2!yL%Q3rQ3XQ46!sv'6O2OBS4:O<S4;f5O4Q48!u9$T!u9-RO1S4<!s1$SO1S4=O3S4>!u-DRQ4<!t6'<O2Q3SQ4=!s7'=O2O<S4?f7O4Q4>g01XUS4@!xx&tO2S4AO1!#A^$Q3vQ4AO1O2Q4@!t]&B!sA&4<O2S4C!s?$!w1$D!s?'5O2S4EQ!sz&E!#3d&4F!s}0F!s}+!uQ$G!sd'=O2S4H!s?$!ww$I!s?'!x$$J!s}+Q2kp+01D!|^$4K!t&0KO1S4LO2g01Y:S4M!$;\&<Q1m!~i$4NO2S4OQ2>Q1WQ2EO2S4P!t7'NO2!s?'RQ2E!s7$S4QO2!#?%-S4R!sV&!sd%Sg01YbS4Tg01Z>S4U!s`%f1O3pB0000i2\2Ha!{C$\S4VQ4SQ4T!tA'!t'/!sF$WQ!u+%2SO2S4XQ!tl+2S!tl,TO2S4Y!td1Z!t#&!tO%2S!tO,!tI'[!tI02T!tI3\!{7'kg01ZbS4]!#SY$4]O1g01[NS4^!{T%[lS4_Q1Ef2O2S4`f1g01\JS4a!#OI$4S4bg01\hS4c!s8$g01]FS4dg01]jS4e!s;'^US4fQ1KQ1Kg01_4S4gg01_TS4hQ!sL&Q!sG'Q!sB$`8S4i!tS%`cS4j!t~$4O2S4kg01aFS4lg01amS4m!{[$!sG%!$FY%2S4ng01bPS4o!s>$!#Fu7<Q13Q3xO1S4p!#Fx2S4qO2S4r!$N'$1c3S4sO7Q3:Q1K!uH$cSS4t!u27Q!uI9Q!uD$Q4kQ!u/$d7S4u!s7$nQ!tr%3lO2O3S4vO4Q!t:$!snA!sc%v!sc&1yO2S4wO3Q4l!sB'kQ!v9&nQ4kO3O3!t#&O7O8g01dZ!t,,gO2S4xg01e<f0f2Q3s!#Ml$g01enf0f2O2Q2QO3dg01fZ!t?$Wf1O3O4S4yi2]4__ffpB212]i2^8__varmap!s8$^i2_5__wit!s5$_i2`4__x1!zk$`i2a4__x2!s4$a!zV'zf0Q2~f1Q!wL%z!#P7&f1Q1Of2!vJ$S4{!#QV&Q4{!ux$Q1Of1Q2~f2f1!#O[&!{`-`!s+$af0!$E;-LOO3i2b7__arith!tr$bi2c8__sat129!s8$ci2d!s8&30!s8$di2e!s8'1!s8$ei2f!s8'2!s8$fi2g5cstr5!s5$gi2h!s5$4!s5$hi2i!s5$3!s5$ii2j!s5$!sb%ji2k!s5$!t'%ki2l!s5$!tL%li2m4cstr!s4$mi2n4LZB!sB%ni2o3LU!s3%oi2p4LDS!s4%pi2q4LDX!s4%qO:g01g9S4|Q3iQ!#BX+O2O6Q1~!s;1Q1_!s7$oQ3p!$T=$1gZS4}Q1N!$Cw'iDS4~!#S[Op!#e[&!#jh,Q2kf{!#HICZ!#HI/E!#Ga$B!#HI2EQ2m!$DG$r3ms!$DF$r!#HW%V!#HW9{O1O2S50p+01Up+01T!#HZ/zO2S51p+01Sp!#H_'!#HZ%!th$!#HW%fxO2S52!#Hd2AO2O2S53!#Hg+AO2S54!#Hg6C!sR%5Q3fp+01N!t#&~O2S56Q!#Hu%p!#H[:!#HV$G!#HV%F!#HV%E!#HV&g01jKS57Q1@!$DF,!#5z4!$@<7!$Us-3Q!#6>-S58!#6K359!s95:g01jnS5;Q1@Q5:O2O3S5<g01kag01lMQ2QQ57Q1>Q1xQ2uO1Q5;!s4&!su$!sV$=!sI&2E!sD-8!sD%!sA$2Q1ZO1S5!s@$4pO1S5?Q5;Q5>Q5?!sj%@O5S5A!uy$5O1S5BQ2ng01m9S5CQ1;Q!s+@g01mf!$B]$5Dg01nSS5EQ1!w0$HO2Q5DO4Q!s8$!xK'x!vj:!s2n<Q2w!w,'F!w@3!s$R2S5GO2S5H!uA-p+01TO2S5I!v%'D!s?,N!ul&S5J!sV+,2gpO2S5K!v_1!s\&Q54!sZ+L!so,SO2S5M!t06L!sT+NO4!tb/VO2S5O!wq7!t8+2!wZ12yO2S5P!sM33eO2S5Q!sP$!sR+50O2!s|:5!s|0p+01QO2S5R!u36J!u3+SO4!t+$3!yy>!s_-O!s_+T!u3'tO2S5U!t\46!sP+V!wH-t!wH$W!u8931!sZ+X!tA,RO2S5Y!tZ6K!sT+Z!v?-2!t0$[!wF@3!wF15!yw$\!t16M!t1+]!vv/UO2S5^!u;:f!sZ+_!ta'|O2S5`!t-6I!sR+a!wN%O4p+01G!}]-!|a'!$N5/5bp!#6K6O7S5cQ3qQ1BQ1AO1S5d!t:$AQ5<O2S5eO2Q2OQ5dg01o5S5fQ1NQ39O2Q5eO3d!#VU&PO2S5g!#B[&207S5hQ5<O1Q2P!sM'BQ20g0217S5iQ1EO2S5jO1S5kQ5EQ5jQ3kQ!s?$Q5AQ5BO4O2S5l!tM&kg021cS5m!s{%5lO3dg022T!t]$!uA%!uN$g024CS5nQ1:Q2pg024hS5oQ5>Q1:Q5@O3O3S5pQ1hQ1Ig025SQ1:g026<!s-&Zf0O1O4i2s2bspB012sQ5GQ1;g027ZS5q!u;%8bS5rQ1DO2!u,$rQ1Dg029Kg02:4Q1>!w|$=f0!|0=!s+%aQ5R!yn&^Q5TO4Q!#3r:!#<d'BO2S5s!xt+tQ5IQ5]O4S5u!z//WO2S5v!{:?3c!{:+PQ5_!#8>12qf|O1O2!#3B:!#>12D!#nj%!sw%YQ!|p%S5w!#30LP!uK+xQ!~}53dO2S5y!sH&zO4Q!~s,XQ5MQ5NO4S5{O4Q!~&A!#@f1B!u/0!t9%gO2Q!#8U$!#7<'VQ5`Q!#5R$S5|O4S5}O4!#C2$HQ!z-%39!t&&5!wj$~O3!}P%3;O5S60!}6$O4O!#JR$@Q5qQ4~Q5cO2S61g02:dQ1N!}S%1R!#x&'fw!#yE%!s3$v!s3/u!s3-!tH&3v!#W%$fyO2!x+$!sU-t!sU/5GO1S62!#y93!$_NU3!sPK!#=jdO1S63!$ff,3nla!uL-!%8H%!v43!$c>$!sc$4!ug:!#DH3!s2/2s!t`A5!s{-XO1S66!t473!#@z21!#B,1!s;4!$v$%6!$tm26!#F#3O1S69!t[%:!tJ=<!ua1!s2I!$wN>!s$4!tP$;!y|-1!z?/s!s3,aQ1jfrO!$$w-!s$BQ1rQ5GQ5pfm!#:M&`O1!}g$`Q6!}y$g02<SQ5pQ3mQ1OQ1RQ3vQ1rO1!sA$>@S6<!~%$!$h{'!sJ$5?O2S6=O2S6>Q3nQ!sK4g02>^S6?!#9I$O2S6@!#HR$2Q6>g02?HQ2pQ5>Q5@O3g02A4S6A!t$'O6g02BdS6BQ1!#4++O1S6CQ6=!#m,'OQ1Q!s{&S6Dg02CAS6EQ1EQ6DQ6=g02C]S6F!sS%!sP$3O4O6O6S6Gg02D@!s@$3lQ1QQ1r!#jz&lO2O5O5O:g02EfQ61O1O;g02GM!#R~/:!ud$;g02I<Q60O1i2t1vpB012tg02Id!#Rm%5pQ3nQ1hQ6Gf0O6!sY%KMS6H!sR%!ub$KiS6I!sA%LGS6Jg02N0S6Kg02NU!vD$7Q!#LD$1<Q1\O1S6LO1S6M!#LL%6MO2O3S6NO2S6OO2Q1;Q2OQ1;f!#pY&6MO2S6PO3i2u1b!tI$uS6QQ!tE$Q1X!sX+Q6Jf0Q!sk$6PO3!sP%!sM'!xp+W!sH$O2Q6Q!vV$;Q6P!#s\&Q1OQ!xg%1XO2!sO&S6RQ6A!s_+6!t;'R!t4$e!tJ+Q1X!tK,eQ!uy$O=!vC$PaS6Sg02QIS6TQ6KQ!#@1'6NO3O3S6Ug02R5S6V!sD$>!s>%!t9+UQ6PQ1;eO3Q!#Wo,Q!#WjUCp!$>G,!$PI&kf|!#WmC[!#Wm/F!#Wm$C!#Wm2F!#Wm%!#Wf$S6W!#>G<!s+%aQ!#Np'!#AG,uO4Q5vQ5wO4S6XQ3;Q5}!#Fv$HQ!#FW$G!#FW%F!#D<&Q!#Uw8!#81-3!s;@!s%$6L!#54+S6Y!#5G2S6Z!s95[Q!#Ur$6[!{0%\g02S`S6]Q6T!#Up+17!#Up-!sn$!#UR&>Q1W!sA-Y!sA&6NO4S6^Q5BQ2n!vN&!v'&!#B;A!{8%5DO4S6_Q5UQ!#Au'!#Ad&|O4O4S6`!vq%!#:S5!vJ-37O1S6a!uc%bO1S6c!us,dO2S6e!wX8O7Q3qQ!#J~'6\O2S6f!#J~&Q!#Jy$5bO2Q6fO3dQ!#Jn&Q5hQ6\!#Ji-!#JQ4!v5$O4O2S6g!#JQ&Q5m!s^%6g!#JL$TLS6h!~[$;!#B[%!vf+!s+<S!zN,OQ5x!#HoFCO2S6i!w7+j!{0$J!#UH0XO2S6k!wy:\!#Hd+V!#Hd4}!#HdNE!#F[/!#GJ$!xY%l!yOGf0O2S6m!u@&n!yQ$L!#HH2!#KE%6o!#HHRC!tk0Q!~M&!#Kz'zQ5`!#Je&6p!#RG&IQ!yu%H!yu&G!$7F,2i2v1tpB012v!#5{$f0O5Q6H!#5|/6WQ!{O'!zh:Q!#b;;!#Aa4!#CK4!s+%o!{z,q!#3&2!s$3S6r!#3:&r!#3:$sg02V4g02V`!#a`&{!~q-q!#340xQ2[!#3T-1n!#b$0<Q1YO1S6tO1S6u!~7,!%%0$O1S6vQ5;Q6uQ6v!tN%wO4S6x!#3q%!~u+H!#=n$WRS6yQ1:Q3gQ2|O3S6z!#EB9!s%$!#31$!ud/{O2S6|!sZ6!#3P-}O2S6~n010!s#$20000S70!#3aGsO2S71!#3a16eO2Q71!#3a3s!#3aAx!#3a&72!#3a/sO1Q72!#3a$X?!zq$!#3[0!|r;!#7&%!|W&!|F'!{I-f0!{H<!{C$[!wQ%Q6z!#Q0%6eQ5oQ6u!s2$wO3O3!s?-~O3!vd-101Q70g02YgQ6zQ6dQ6{Q6}Q5B!xn$!$0w&6{O2!s1'}O2O9O4Q6HQ6zQ1H!#[;$f0!v+%1HQ!x|&e!x|$f0O3Q1H!sA056!sA+g02[SS73!#@D_Gp!$^0'p!$Wy5!$&_%A!#@SC_!#@S/J!#@S$G!#@S2J!#@S/!#9'E]Q!#hE3Y!#7X+DQ5M!#6P$74!#9FFFO2S7!#f$&S76Q!#9/+D!#\,&S77!#9W0[O2S78!t$1_Q5PQ5t!#9I3!vJ'!#9LKH!#7_/OQ5T!#g9>!{U&!uT:DO2S79O2S7:!sv$!#9T2vQ5x!s<%!#9QNF!tp0y!sT-Y!vN&;!vL/ZO2S7<!t~'jQ5`!#=H%!}I'L!}$%f1Q6|Q!#4D2p+01K!}c&J!}c-4i2w1KpB112wf1!|:1f!#68$7=!$N}$!|x%2{!|a&EQ2{!#K?%2|O2S7>O3S7?dS7@Q7?Q6IQ1EQ7>Q!$6#%Hg02]5S7A!sZ&54O2S7Bf0O2S7C!t0$i2x1z!{#$xf1Q2{f0!#Jl%HQ!s]+3dO2!tR$S7D!s[$g02]RS7!}:$7B!t<+Q7Af0!sO&F!sO$!t#&!v$$Ag02]n!s0'__!s0$!%9R$S7G!tD-!s?$!sm&H!u}%!~M&<!t6,1!u;%I!$RD%>!$%Y$!$2q%7JQ2>!sI'K!s[,!sJ$S7L!s[$S7M!sU%Q7MQ2>f3f!$&<'g02aD!sf%f1n20!xD'1!xE$!$3_&Ii2y1n!s1$y!tp&7J!xD$I!s+$y!un%CQ2{f1O3S7NQ2>!s8'O2!#N`bKp!$E<0p!$l`2k!s3$!#5BCc!#5B/N!#5B$K!#5B2N!#No07!#tD7!s+-77!#5B&S7P!|_,]O2S7Q!},-v!sJ&RO4S7S!#5KDJO2S7T!#5K'U!t%,\O2S7V!s_-^!sJ&WO4S7X!~5/_O2S7Y!t81tQ5PQ76!#5[7EO!yN$Z!#5^JL!{;%[!#3o&7<Q7!#H,$7\!#5dXHO2S7]!um+^!#5d1!#7x+DQ5I!sK&_!#5uTJ!u/%`!u/+:!sW-O!s~&a!vi/^O2S7b!t'>p+01GO2S7!#ml&S7dQ5`Q7;!#K8%7eO4S7fp+01PQ6!$O$$!#63%N!#TcJ<!#H833!sJ4!s%2l!#E$'7g!#EZ,7!%rA%S7i!s</!%i#3S7k!#Hi%7kO2O3S7lQ!#Tx2m!#HJ-!si$!#Hj+!$'g-!tB$!sj$m!#^D+7gO1S7n!#^<%7n!sG%oO4S7p!#UA/!s+57PQ!|r0!zb/qO2S7!s'$r!wT&sO4S7tQ5KQ7XO4S7uQ7YQ7\O4S7vQ3;Q!wf%w!wf%3b!wf8O7S7x!#H9/7lO2S7y!#H92|O2Q7y!#H927l!#H9@!uh$!#H9$z!#H9-!s^$7zO3dQ!#ToR7;!#4N+{Q7bQ6n!#BRFKO2S7|!{0+}Q7QQ7a!#BA0`O2S7~!so06jQ5PQ7d!#3d7FO1O2S80!#3dJM!}[$8!$$p&Q78Q!~J%S82!#3dXIO2S8!$$X&!#3a2VQ7W!#3PT!%cm$8!$//&!t@3EO2O2Q7RO4Q!#7/'7^!~v$!#B<%S85!#BA$Q!z3&P!z3&O!#Le3vQ6SQ6TQ2p!#d^+7oO3O3S86Q7q!#l%%86!vi+Q1R!|a$S87O2S88!sK96@!}-%2Q88Q6V!#l<%7oO3Q!#l7$!sD$6Q!#l2'6CQ87!#l&0!sg%S89Q!#k}$89Q87Q!#kx+7n!#kx'8:O5Q6Hg02adS8;!#>[+7OQ7xg02cKS8<!#=\&RNGQ1E!#>cBJp!#>^:p!#?o$!$P`'!#>c@b!#>c/M!#>c$J!#>c2MQ2mQ7x!$`i+_!$?807Zp+01^p+01]!$?%%79p+01\p+01[p!$@T$|Q5GQ6PQ5sQ7`Q7TQ31Q7[Q7c!x,-^!$X[$8=O2S8>Q7]Q7!tP$!$|h$p!$ak'p!$?w'!$>;$!#4p>8?g02eJS8@Q1D!#3K%!#5N9O6!#6~S8>O2S8A!#3?$8BO4S8C!#6s'8D!#6s'8E!#6s'8F!tK;!#;]&!s-'!u%%!u+$!#G%%8G!u59O5Q2nQ!t$5!#Cl%!v2%8@Q1B!$=[$8HQ1DQ8G!s}'I!s}6O4!sz6!#48$3;!ss$AQ8HQ8I!sk'J!sk1O3!sf1!$%V$!wv$O!se$;!sh$J!se'K!se-O2!sb-O2Q3bQ3b!s[$?!w<$K!s['L!s[%O1!sV%!$25$!%1F%!sU&?Q8L!sU'M!{'$nQ7wQ8FQ3q!sD$!#JO&2nO2Q8@g02eg!vE&NQ1?!xm'vQ3;O3!s4&!x>$O3Q7eQ7eQ8@!v$$NQ1?!t8'!#Gp&7v!#8O'8EO2!v\,8N!sZ$O!sW'!$=4%O1S8QQ8QQ7v!t3$q!sO$P!tq&8Q!tq$!s:$N!t0'uQ7Y!tg,D!s4%7\Q7\!tg,8N!t6'!$=D&7u!tg,DO2!zh$Y!tg-R!sW'SQ!t_&uQ8D!t_'S!t_-S8T!tb4tQ5K!tb,C!s4%7XQ7X!tb'!tV+t!tV,CO2Q5KQ5K!sv'!tJ+tQ8CQ!t66PQ7QO3S8UQ8UQ7sQ8B!tp$RQ8U!vH55DQ7r!td+5DQ8AO3!~&$D!td35DO2S8VQ8VQ7rQ8A!s|$SQ8V!s|%1;Q8H!~a%O1S8WQ8WQ7qQ8>!#yJ%8H!v>'W!sW&!#9@&6CQ1qQ8!$cL&1;!sO&6CO2S8XQ!$k+$4K!$ju&Q4L!$il$8YQ!$jS3Q3|Q4K!sI$!$dB$L!$jN+}O<f;O4S8ZQ8Y!$jF2{O2S8[!$jF18[O1S8\Q41O3S8]!$etB8[Q8\!tG&8\!$iK'44O<f=O4S8^Q8]!$iC%48Q4;f?O4S8_!$gF+4>Q4?fAO4S8`!s3$BQ4CQ4DQ!$eK1IO2S8aO1S8b!$dJ+8a!#B?$cQ4GQ4HQ4IQ!$e'+Cp!#\Z%8dO1S8e!s]-d!s]%f!$eV2N!s>%gO1S8h!sV-g!s>%iQ4OQ4RQ4VQ4WQ4XQ4ZQ4[Q!$bC%kQ!$b;-Q!$b'$!s^$jQ!$aj%!$^#Gk!$^#&pO2S8kO3S8lg02fTS8m!sJ'!sP2]O2S8nO3S8o!s9&!#<2$p!$^H'Q4xQ4ypB212]!s+$^!s+$_pB012`!xO'EQ1Of0!tH&!#@v$!s6$!t-$r!s{$O!$zQ$`!$\I$O!$ZQ$b!s+$c!s+$d!s+$e!s+$fS8s!s/$g!s+$!$\a$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!$_<$q!ti'qQ8=O3S8teQ8teO8O8O8!#4:%5DO2!s7-HQ5KO2!sD+7X!sD%!sB&7Y!sB/\!sB03;O2S8u!sE,e!sE,1?!#:%%!s5&;Q3b!s3+A!#;a$2O8Q!se'!#Bh$N!sI+!$xe+2O8Q2OQ4~Q7xQ8?O3ef:p+01_p!#A{'p!#Ar9p!#AA?p!#;@&!${p$p!$Y'?p!#Dj9DQ4!%:9'p!%D,7!$~|+g02g;S8v!%q0$p!$Rs%2<Q2VQ1_Q21Q3k!x'$E!%80'O4!s@5AP!%9A$AP!$f^$8w!sL7Fp!sL%Fp!$$80<Q!&$p&O1O1S8xO2S8y!sh61B!#I9$!%9u$O2S8zO4Q1kQ2!s^${!$90&S8|!%:4$!uF$3S8}!uI$!%dZ'!s>+~Q!%K<&!s9$Q2^!$?@,!&#9,!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!$=#FS90O4S91!ve$`!vM'!%[,+S9!%Z++!sA&!&+@293!sH32VAQ!%I[/4S94!wW2!$A}2!#\L=!s%'6t!y\$95!#[_2!s$1S9!$C:&6:!&+b,97O4S98!tR/69Q2gO4S99O2S9:O2S9;O2S9<O2S9=O2S9>O2S9?O2f\Q8vQ8}Q9?fX!s1$~Q9>fTQ8vQ91Q9=fP!s1$2Q9<fL!s1$3Q9;fH!s1$4Q9:fD!s1$8Q99f@f?!#o7&!s$'!%I[~!%I[Y!|Z%JefvQ6IQ1IfzQ1I!v],O!%I01f0!$D1/4i2z1lpB012zfuQ!%IH$z!sG$CO1S9!$B>$gVS9A!s@$O2O6Q!#AE$!#@&$!#?r$!#?b48bQ!#?=18eQ8fQ8hQ!#>FA_Q4]g02h4S9Bg02h`S9CQ1Eg02iIS9D!s1%j2!sR$!%B}%2S9!s;$SS9F!s>$bQ1c!s>%GO3Q!s;&cO2S9H!uG$k<S9I!v#%4]!z6%J!#?`'!#?V-d!$w^W8mQ8p!#>x%S9K!$xZ&Q9KO8!#?0If0!#Dr$9L!s6&1!s6$!#Fh$!#?%&!$Q3&Cp!#\F%1f>O!$rs$!#?9;!s+$!#?6f!tJ'!y'$!tl%e!#?Q&U!s>&!s<&!yG<!%,@&~O2S9MO1S9N!#De+!s7%OO2S9P!#FV;JO2S9QO1S9R!s`-Q!xk%S!z?1!z9A!#EV2!%$G$!#EQI!$~z'!zM&TQ4l!xr,!xb;!u$$!s[%Q41O2f!$vl$!x&~g02khp+01DQ1WO2g02lHS9U!w~%!s>+3S9Vg02lhS9WQ9VO1O2Q!sK/E!sK&XQ9WQ9XO1!%Tw-p+01F!sG&YQ!%T}/!#AL&!%Tg+S9Z!sF/!#Je$FO!%U1B!sL%2Q1z!t<%!%U/$!sp:!%U/&3_!s]+!t'+!t,$f0Q9Y!#~a%1W!s+$!#6=&R!$[_-!uq$!#=W-!#aW$!s60C!s6-!#_|%!$[h&p!#rN$O!$[k0p+01B!s6+!$[f'!$YkM!$YY'!$Xe'6!#<I-!s/%;!td2f0!tT4A!s6,aQ1jp!%6i$!$V-L!%mg$!};$f!{k$[Q2>f1!%3a$9\O2S9]!%@M/!v%$!#TS$2>f3!$'S%!%[Y,4!%[Y'!y=3f4!y:D!&X{$zf4!y48!sg%!y1,!&YQ'!y--!$,^$i2{3LDX!s3${i2|2H!%MV$|i2}3LO!%N,$}pB012@!yO,Q!yO3!y??!xr1!yO8F!yO8A!yO~!yO2!$_I,!y0%!yC0f~!y@ZQ1WO2Q4YO2!y1/Q1W!y2/Q1W!y3$g02mA!y5+!sd&3S9^!y97!sj$!#3p-_O2S9`!y@6!tR%!#94%!yB6!sp&!yC,!sW&!yD/Q8vQ9^Q9`!#]'&W!s:&ZQ9_!s:$!#5Y0!uC%[O4O4!$2'%w!s+${!s+$|!s+$}p!$;b$fyfcf>f3O:i2~1e!sB$~f0O1Q9WQ9YO1g02oZS9a!#7&/G!|K<!#47$!#6bFG!#6b'G!v8&S9b!ss:!#6e0G!v?1S9c!v-&bQ9cQ!%L60!si&O2S9d!#`B'3vQ9dO1S9e!#`J$9f!#`J89dQ9e!w;&9eO!#`J/>O4Q9f!#`G+9M!#`=-9O!#BA%g!#`5B9MQ9O!t2'OO!#`5/@O4Q9g!#`2/B!%HO-!#`/$DO4!#A#-!~O%2S9hO!%EA,9h!{[$!#@y:MO2S9i!sW0i!sW%!#`K4!vu'!#A?%j!s\0j!s\%!#A?8p-!%KK$!#AE1!#G;Cg0304S9k!#GWZ!#Ay%WO2S9l!%>~&6!#Ga'!#HXXg030XS9!t+'2{O2S9n!#Bt&!t&C!%BSU9lQ4lQ4k!#Is'og031?S9p!s[7f3O6S9q!tY/!tBWT!tB0!%DDE!%D6&]O2!%C0,O8!#KdBi304__p1pB0130!y@&!#=A$0Q1WO3g031cS9r!#rl&>f1!#=l%!#>W&2O2f3!s7,!#=A%3!#=A$3!#3k's!#LW'!s+/!%B7%30f0!$>/%!%K:%+01Wf@fCfsO!%A7$!#Gi}S9tg032@!#5l$9tO2O4O3i312NZ!v7$1f0O1i321sn200113201021112~1112!v|$32!&%R$!#M1;9NQ!#Ld19RQ!#L?P!}{VQ9o!#Qc+o!x}CS9u!xo$=Q9[!wj/S9v!$C#$[!#5>%!s[$!wY~!%n|+fk!vp~9uQ!uP'Rfz!#So~!#So%!#Y_~!y674b!#XH`!#pe'nO3S9w!#3p+2DO2S9x!#5l'y!y|,y!y|C!s+$aS9z!u''zQ1Of0!#K%${!%yN+Of1f2O2S9|!s:$!#3;22aS9}!#Y%+Ep!%>6$O1S9~!x@%yO!%M5$!x@~!tw%!{|$!tW0C!tW$:0O2S:1!u5$e!sQ/!&tG$!$i_%:2O2S:3!sL&!y9~!#3FV!#9rK2EO2S:4!y$':5!y$+:5!#3~C:6!xw%f0!&#'&f1!s0$!#44/:7f0Q9~fx!}`~!}`'1zQ:!t[%!x#$:!&$l$e!#8,~!#8,V!#][E2GO2!#@R0:8!wb,!#>aCS:9!}[&2G!#h:$!s0$1!wb3:!#6F&w!#6F~!#6F~!#6F|!#68/I!#C&'S:;!wO,;!#65I:<!#65+9{!&/w$1zQ9|!s1$!#5{5:=!|D$!wc%v!#5i~!#5i+:1!t\$!|I%3!s2&!w{~!w{[t!#Aj:!#5MF!#K=&O7S:>!x7,>!x7K?!u-&2<Q2=Q1z!#;I%:@!#Gt$9[Q1z!#;I%:A!xI9Bf0Q4=p+01\fu!xI~!xI'!#Il&p!$ZX$S:C!#VL%L!%sA$2eQ2<Q!s<-!&7?$!#65~!#65X!xg\!#Q1+L!#N&,S:D!xo,D!#6QD!xf-2>f0!&:B,!#e:'LO!%hP1S:F!#6a$Xft!#6a~!#6aA!wx~!wxy!#6x+x!wx0G!wx,G!wxEH!}`1!ss%!}^/!s8&!wx1!$y}%Wfs!#wl~!#wl&!}S-!#`v-!&?l$!}:~Q:HQ!ua'Zfr!ua~!ua7J!ua+J!ua'fa!#3w~!#3w~!#3w6g034CQ1EQ:4Q1:!$?h'S:JO7S:!$#s+:!$#sCS:L!#4#2!&Eb$9]!zv1M!x;%Tfp!x;~!x;&OtO:O5OD!s4$wi331HpB213!#:l$w!s+,3!#ju%Q2!$tS$=!&Hi$!$wv9Q7C!sF$!sZ$!$wW4D!sc&!$t:$!$w?-F!s]/!$w5$Q!$vs-H!s`%!#=R+!s=%I!s=%:A!vh%S:NQ:@!sC'L!sC$S:!$QO%Q:OQ1zf2f3O2S:!$Q>%g034f!$vHC!&4o%!tM&:N!wx$[!s+$@Q7NQ1zQ2{!#Ph%!$v5/7OQ!$mP'~p!$mP\!s8'!$lc/:Q!$7t3:R!$lc%:RO2O3S:S!$lc3l!$lc-!si$2O3Q7mQ7oO4S:T!$l&;!$uT-7UQ7r!$eN&!$[`%!$[]&!ue%!$^I%!$:W06b!t|-2S:U!v18!%5'1:SO2S:VO!$kp1~O2Q:V!$kp2:S!$kp@!uV$O4O2S:WO!$kp,!s^$:W!$kpP!$k_$!$T2'6k!$hn%S:X!vI-}Q6m!$kJ&7~Q!$iz&!$ge+!u}%!$ge>!$gL$!$eV%!&_r$DLOOPg035F!'nj~!'nj~nlt!u8$7@!|>+g038fS:Y!u'2+01`Q8!~t$!$Jz$!$er%6iQ84Q7|Q31Q81Q7]Q83Q7cp+0!#:C$!$K$EEQ41f!}q$OOM!%$tVLp!$KU?!$/h+!$i7Ad!$i7/O!&j\%!$i72O!%78E!z;27r!z;Y!#7+$!w>87qp!$O>'!wK5p+01X!wPUOp!wU+f]fv!#z{5!%$t$:Z!#z{-:ZO1S:[!#z{$:\!#z{8:ZQ:[!#yo%:[!#z{0<O4S:]Q:\!$\G2|O2S:^!$\G1:^O1S:_!#{8$:`!#{8B:^Q:_!tG'_!#{80>O4S:aQ:`!#{;/@O4S:b!#{>2BO4S:c!#{A2@O2S:dO1S:!$[\,:!$[\$:f!#{G;KO2S:gO1S:!$[c,:!$[c$:i!#{M>O!sJ%jO1S:k!sb-j!s>%l!#{Sr!#Z~An!#_G1m!#z%Y9qQ:J!#y4D:m!sM$!#x-Dp!#w~-1z!#A:$2Q2<f2Q9\!#w\'2{!&<U$>f2!#D@%!#wN=!#HG'U!~x%UfAfqO!&9N$!#Ij~!|%%!zf%!zV%!zF%:eQ!yy2:hQ!yT2:kQ!y&=!y#v!#}'/y!#Q,'!#~T_!sz%!$Dq,!sS?8p!sS0O7!$K-F1zf0!t}$Q!&A$&41!#55$4!s1%S:n!#R@0!#q5,!}O&U!$:3$f?!#Ol~!#Ol0UQ!#7>0!u+%:nO2e!$m<88X!ycf!$e_fO8OSQ4~Q!#?M6a!%-w/GO!&`/%`p!$~j$!$~P%!%+z2!#\6$!%+j'LO2!&=r6!&pZ$83Q7T!#;l&p!#;fHFQ41f!&?U$f0ONg03:c!#Ez%1!&{i,D!s:8!#MC$4~f6Q!%%,'g!&A?8p+01M!uj'fp+01e!&A?/!u\+!%$q%2~Q41!&s0%!zg$oO2S:pO2O2S:qf4f3!%%c+7T!vT3R!vT1RO2S:r!vW7T!sO1OO2S:sQ:q!s9,PO2S:t!s6,!%Ck%!$hR7p+01Y!%&K$X!$~J%WQ3;f0!#HF,!$`3$!$fz2Q1^Q1qO4S:uQ8{O3S:vp+01Vf0!sW&X!$EL%!s8,9Q!$`W&f0!$[I1!$[+$g03<JS:wQ1CQ1}Q:p!$h{%O3!sF%Q2;f1O1Q1|!sH&41O1S:!%a}%!$CM$!&~-1!$HO2!v[$zf2!$B3'!$Or/!}y%LO!$HU02O2f1O3!&y7%OQ:o!$S]+!$pO$!s$0S:!&`w$!#S4$=i342xqpB0134i352a3!s2$5i362a2!s2$6Q!%XXa!w/$!$m#<!uN&H!#HFCf!#HF/Q!yO%N!#HF2Q!#HF/f1O4f0!||8:y!}#,7!}#,h!}#=N!}#'g!t]&!}#-3!}#>!w=$zO2S:{!wI%|f5f4!}#-|!}#3S!|V1SO2S:}!}#7U!sO$:tQ:|!sU,QO2S:~Q:sp!$rA?!|h%Y!|h&XQ3;f1!|h6!|I%Wf1!|I2!s8,8Q1Nf1!#;]%!|P$1!|P8Q!|K,{!|K%D!|K/2!|K+!|C%D!|C;9s!|$8M!|$23O2f2!|$/z!|$>!{KcUp!$uo?!#He,!{KAm!{K0X!#Dq&!{K2X!{K18!{K$!{1%9!{1,j!{1=P!{1'ip!{Z%!{1-5!{1>!'Qc'S;0f7f6!{',!z<+MO!&S^3U!{51U!#<d8!'%Y$:rQ;0Q:}Q:~p+01ap!#=k'p!{/1!z}%[!z}&ZQ3;f3!z}<Zf4!z}2!s8,!z}$!'Bo/4!z}B!v0/5O2S;1O2!$Of&!{7-5!{72G!#8TH6!#8T$6!#8T>P!{R26O2f5!{R-;1!{R?!v8/[f5!v82!s8,!v8$5!v8/5!v8N6O2S;2!v8'H!v8/6!v82H!v8I7!v8%7!v8?Q!v827O2f6!v8/2!v8<!~bcYp!#DS?!to&S!'3`C1!~b0\!}_%Y!~b3\!~b1<!~b%!xE']f7!xE2^f8!xE/8!xE/8!xEN9O2S;3!xE'K!xE/9!xE2K!xEI:!xE%:!xE?T!xE2:O2f9!xE/3!xE=!u|/_f9!u|/9!u|/9!u|N:O2S;4!u|'L!u|/:!u|2L!u|I;!u|%;!u|?U!u|2;O2f:!u|/4!u|:!{Ac]p!#Hd0p!#M&0!tm&W!{AD5!{A0`!{A%]!{A3`!{A1@!{A%!x1'af;!x1/<!x1/<!x1N=O2S;5!x1'O!x1/=!x12O!x1I>!x1%>!x1?X!x12>O2f=!x1/5!x1;!uh+=!uh/=!uhN>O2S;6!uh'P!uh/>!uh2P!uhI?!uh%?!uh?Y!uh2?O2f>!uh/6!uh8!zqcap!%:?A!tk$[!zqD9!zq0d!zq%a!zq3d!zq1D!zq%!wu$?!wu/@!wuNAO2S;7!wu'S!wu/A!wu2S!wu;3^!wZ8\!wZ+3`fA!wS/7!wS96I!#v`%2op+028!#E1<^!#E1%27p+026!#E1/C!#E1=!&WK%O2S;8fEfD!#E15[!#E14!'yv,!s5&!#E16e!sL1`O2Q;8!s6,a!sC/_!xP%op+01np+01mp+01lp+01!vY$j!#EO$i!#EO%hQ3;fA!#{W,4~!zxce!u@$p+01!t0$!#G%2!x1&_!zxD=!zx0h!uN%e!zx3h!zx10O4!s0%Q5E!#YI/9!}]%3!s%7<Q!&T_7;9O4O2S;:Q1BQ21O1!#s15!yE$S;;!#s1-;;O1S;<!#s1$;=!#s18;;Q;!'6#&;<O!#s1/UO4Q;=!#s-1p!&nE%;>!#s11;>O1S;?!#s1$;@!#s1B;>Q;?!tG'?O!#s1/WO4Q;@!#s-/YO!$oC3[O!$oC3YO2S;!'7a/;AO1S;B!$oF=dO2S;C!sZ0CO!$oFAh!w5%D!s\0DO1S;E!$oID!%8{%Q9BQ9C!y&$F!s;$!tW$F!s:'GQ9HO3O3S;GQ!%8C1;HQ!$^yj!%2_'3!s%I!&=>$7!zd5!zr3IO2S;J!$KH/!$pc`!#uS$!'1f$kQ4rO3S;K!t$2g03<iS;L!#uL8!$or84O6S;M!vEG;9!$WI$8o!#oV,!$M]Hp!#ux/EQ1zQ;If!#o]$f2Q!'1v$Nf4!s?$9!'1y$1]!#7o$!#u{82a!#v%/qQ96O2S;N!'_8,3GLO!'1v$!$n[~B!%7F$3=MQ2NQ;N!u9'^!#9{$OO1S;PeQ;Pg03>mQ1N!#Mq%ifC!%pA$_g03@VS;Qg03B7Q5!v?%]O2!s1'pO2!xO$EO1!s-+;:O5Q1kQ;Q!{x%Rf;f7Q8v!#==&!#i2$^O3S;S!s:-qQ1qO3S;TQ2<Q4!s+';OO2S;UO2S;VO2S;WO2Q4TQ8vQ;SQ;W!%&9&^O2S;X!s=$TQ;V!s='q!%#H$4TQ;UQ6H!s2'OQ6Hf0!%HP'6HO4g03CX!uk$:vQ;RO3eO9g03E9!#Ha%!v1';RO5g03F\S;Y!vO,jfD!%Lk4f`f<Q6IQ10Q3YQ10!ub$!%?s$!'ez%!'K=%2!u6$!yB%!s?$O2S;Z!u_$!$64%yg03HKS;[!sj7Q3YO1S;\O2S;]!v%&^Q;ZO2S;_!sj$!s\547O2S;`!sT&a!sT&b!sT$g03I6Q!sa$Q!s9$g03I_Q!sz$Q!sR$Q3{!|;,1Ef!#k1$@!s4%Q1Eg03JGS;c!$V}$0O2S;dO!';z$!$?d&;]Q;`Q49!sn'!s%/O!sz0!s19!yJ%E!xW%g03Je!tI+KH!$lh$0O2!&q_'I!ve%!$7c%!vV$qQ1E!w4&Q;\Q47g03KlS;e!'MJ-Q!'MB%!tS9!'Oc&!x6'!s>%S;f!'NI$Q4:O<OB!{U%Q;XO<Q;cQ;ZO1O6Q;cQ4T!s0$!#>p4`!#:a$g!#>p/gO1S;h!#>p%i!#>p9gQ;h!#=O&h!#>p0WO4Q;i!#>p5XO2S;j!#>p2jO1S;k!#>p%l!#>pCjQ;k!tG'k!#>p0YO4Q;l!#>p/[!#>p4]!#>p4[O2S;m!#=^/mO1S;n!#>p=fO2S;o!sZ0o!#>pB!$2Q$;p!s\0p!s\%!#>mCEQ!#>1-^Q1E!%I^&f!s632!%hP%3O2S;qO4O4!$vZfj!u?$!}v$rQ!'Gl'k!#=og!'K^$!+bY%2S;sQ4lQ;r!$-KI!#>'P5O6S;t!uiG;sQ8k!u^2O7g03LQ!sb7O5S;u!#>NLi374__x!#xu$7!#>\3!$yd&2Q1yO2f0O2Q:P!#6_$f5!sB&3!%kv$;vf!#Pi$4T!#>iA7!#>o';a!$E<%!#8Y%p,3H!s+%APO6!t|$!$SP~4Q3WQ!+'K-O6!#9355!#:Q&!#:D'eg03M5S;wQ:v!sK+3eO!'x/&!#;e5O4Q!#<1-kfE!%b@1fef=!#5s5!%sg$;x!#5s/xO1S;y!#5s%z!#5s9xQ;!'bP&;y!#5s0XO4Q;!'bV,;A!#5f-;B!#5^%{!#5^CAQ;B!t2'B!#5^0ZO4Q;{!#5^/\!#5^4^!#5^4\O2S;|!#4L/|O1S;}!#5^=gO2S;~!sZ0~!#5^Bk!vx$<0!s\/<0O1S<!#5aJ!s%&!#MY7fO2S<2!s:1eO2S<3Q;GO3O3!#Ma1!#6S2!s+%_!#wJ%S<4f2!#6X&O4!#6j+_!#ta&<5f3!sG,!#6jbnQ8m!#5f&=O2S<6!#6_g!%/E&<6!#4~$!%/7'!s}`!#OC%!t|%!v&$7!s}g<7!#ON+;sQ!'\N$!#8X^!$G9@!${9$!#8@'n!t<,!#9897O6S<8O7Q!#8=&!#OiO7i384__x4!s4$8i394__x5!s4$9!#8U6!s%$!~Z$f1f4!#b>&f1!#yF$!%3J%;I!$#T$zf6Q2~f5Q4q!#gm'!#6S%f4!zn%9Q1Of6!#Pj%f9!#9-8!#9:B8!s+$9!#Q70p,1AO2S<:Q4=!#Q;'Q4<p,1Af<p,2HA!#QI-:!v@$!$BV~!#9I/1A!'lu$1^O2Q<:!#9H&Q!#9C%!sE%!#9B,!#8v2O4g03N_S<;!#9D+lfF!+54Dp+01i!#ej%!+xs-<<p+01Qf>f:!#9v5b!#5|$=!#9v-<=O1S<>!#9v$<?!#9v8<=Q<!&3P$EQ<>!#9v0YO4Q<?!#Hk5ZO2S<@!#Hk1<@O1S<A!#:3$<B!#:3B<@Q<!#L_%Q<A!#:30[O4Q<B!#:3/]!#:34_!#:34]O2S<!#`%/<!#`%%!#:09hO2S<!#_|/<D!#:0Bl!w2%E!s\0E!#HhI!%?pqn!#G~9!#5HO!#]dC!'ju&!#F_5!#5,%!#]jV;d!#Ex%!#4S&2Q1pO!'h7%!#3m0!#]Z78w!}T$!#El%AP!#Ef%!$Ta~!$Ta$!#ER0AP!|\$h!#Y&4AP!u@+!#3?'!sU%g03PNS<FQ<<O1O1O3eO:!#tX%!#3%%<<O4Q!#3C-mfG!+B,1p!&r[%!#3&,Gp+01Tf?f;!#3&5!%xx$<H!#3&/HO1S<I!#3&%J!#3&9HQ<I!}a'I!#3&0ZO4Q<J!#Ez,m!#Ez/n!~m&K!#EzCmQ;n!#Ez&n!~m1\O4Q<K!~m0^!~m5`!~m5^O2S<L!}^0L!~m@iO2S<M!sW0M!~mCm!vu%N!s\0N!~m?!~g7!$Z8-!#@=l!}p%8!%+Y'@O2!}x%!#ha'!$YfAl!sS$l!~M1!$YiD!|0-Q8q!tF$Q8r!z4%8qQ8q!~A/!&=|K!s+$!}qlQ1q!{I$u!}o2Q1q!}m3!sQ&<FQ<G!}f3!}L$<G!}d2nfH!%p#2!%n_/!#_6$!s60_!s6-!#>W%!%MQ-c!%p#7^!s6+!%vP~!%vP/p!#uY$!tW2]!s6,!%vS&\O!%p9MS<Op!%]t%<!#4j5!$k:$<P!#4j/PO1S<Q!#4j%R!#4j9PQ<Q!#4j&Q!#4j0[O4Q<R!#4j,|!#4j/}!#4j%S!#4jC|Q;}!#4j&}!#4j0]O4Q<S!#4j/_!#4j4a!#4j4_O2S<T!#3[/TO1S<U!#4m=jO2S<V!sZ0V!#4mBn!vx%W!s\0W!#4m~!#4mR!&KL2QO2S<XO3S<Y!#z-6<Q2!,ZX,S<Z!#5JW<Y!#5J^!&L=$!tw$[Q<Z!#5T0<[!#5T~!#5TK!'W&$t!#5T3R!#5T4R!#5T&O!#5T2HQ1RQ<OO4g03R5S<\!#tH%ofI!#tH%!&?}$f5f`Q3s!s^+I!&@<&Q!sY'20fJ!sY'96Q97f6fb!sY/J!s=%!#6g021fKQ2^Q90fsfCf?!#3A5!$vv$<]!#3A/]O1S<^!#3A%_!#3A9]Q<^!#3A&^!#3A0^O4Q<_!#3A+<T!#3A-<U!#3A%!$z^C<TQ<U!t2'U!#3A0`O4Q<!$z[0b!#3A4d!#3A4bO2S<a!~/0a!#A,?mO2S<b!sW0b!#3>A21!vu%c!s\0c!#3>~!#3>a2]O2O3S<d!#3;+2\O1S<e!#3#Xd!#3#c2]O2S<fQ<e!#3#1f!#3#~!#3#J2^!{q$s!#3#22^!#3#3!sQ%<FQ90!#3#2!}T&O4g03Sf!}n,2fL!&NU&fpfDf!$6{$[Q;D!}^+;!+MZ%<g!#jY9D!sI$!#<e$E!}V1_O4Q<g!#Wa5`O2S<h!#Wa2hO1S<i!}k&j!}kDhQ<i!}k'i!}k1aO4Q<j!}k0c!}k5e!}k5cO2S<k!|\0kO1S<l!}n>nO2S<!#z&/<m!}nC2!}n%n!s\0nO!#Wdc!}tt!+Ac'!#V|&<XO3!+An%!#e[+4n!#e[/;M!}EH!#W78!#d,-0Q2~!+@K$1Q!#vP$O!+@[%!#d9%!}X1!#WD4!+Wk'S<!+n/&lo!%\z~!%\z+!#WC,lo!u>$R!tZ+p!~''<oO!#WA2loQ<p!}s%!,57$!}Y+!}u$UYQ!&]F+23fMf}g03WAQ:vQ8|!s:&!vf&9WQ2<Q1z!sg$!%0k$>!#4t%!#c_$!sJ1AP!sJ+Q8w!sI8Fp!sI-y!sI71B!sH-z!sH&4T!#dz%!+WR$[Q<0!#3g'<1!#3g%q!#>?90!sI$!~F%1!#3g0bO4S<rQ<q!#>B,k!#>B/l!#3U%s!#3UCkQ<l!t5'l!#3U0dO4S<tQ<s!#3X/fO4S<u!#3[2hO4S<v!#3^2fO2S<wO1S<x!~O-w!~d%y!#3a:2!sE$zO1S<{!s]-z!s]%|!#3g>5!sJ%}O1S<~!sb-}!s>$=0!#wZK!#wW0!#wL';FQ9!#wAL!$-d'<4O4f1Q;qO4S=1!%W?Zk!sTO!#ue@sQ!$F&/!#ffB9m!#eM-O6!#sv:6O6S=2!#xQbk!#wR,YO2S=!%YU'=4!#xT`!$0|$!$Go&S=5!#i'B!w:n8o!w:T!#^:,O6!#wj,!#whL!#w`$!#wR82!$`#%!'O~$Q7KO2Q!&8d&!&NV&!&N_,2~f2!+T/$=6!#wU%!$`e$Of3!&v<$=7!$ui$>f4Q;vO2!sv-!#w_<!#wY<0f0!#7P4A!t/%A!#7P=!sI,!#7P:!sH,!#7P2!%QG&lofAp,1qf@!#lG$!#xU$8!w,$!#</}!+`F,@!$BY$XjS=8Q8|f0O2Q=8Q:v!%}}1@eg03ZN!#;N$O2efEO6O6Q2V!#;v&fMO3g03\1Q!&r7+24fNfzfBO6!,X'-N!sO$]Y!$[a%!,p,73SFR!#Gl%5fO!sq$p+01[fGfCQ3hQ21!s%$NQ1zg03_US=!$Eg%f0O3S=!,k'&Q1zQ8yg03`2S=;!sH/<O2O2i3:2iv!zu$:S==Q:uQ8{Q!#;9$!#:0$!#9x$!#9h$<xQ!#9C1<{Q!#8v1<~Q!#8L?!#8OJ<3!#8X,HO3S=>O3S=?!#8`'!$1`7gO2S=@!sr-!#9:6!#9<,!#8rD!#5`D!#F|:!#4i8=2!#w,I!#Qv$8xO2O3S=AQ!%Gz'1!+73@3!s/1!$a7$tO1S=B!$YH4!s$1S=C!%s+,!%HwX!u5$=3!$CU+!#7-'<8!s|$!$2|d;s!sy'!srB!#9m,!#KiV!#UY$!u7+S=D!sVA!wk%!$Zf1!#9=\i3;4__p!%=?$;!|I7zf0!&J]$NQ2<!$CI'2!yK$Q!x:$2!#92+4!$C|$2O2f6!s@$!$2A$!#9m%5Q2~f3!$2A'!$2>'!#}C$!$2f$Q1Of5!t'%!sA%!$\98!#9kI!s+$;!#}{%y!$R,&1z!{F:!$an9!&|GB!#5]%!#9e+!#6m&q!#9f&5SEP_F!$3K~!$3K5!v~$!#7X&Q:uO3S=E!#7Y/Q!#7T&!sD&FO2O2eQ4|Q21Q==O2O6!#8U1Q=:p,1!,C,$Q8zQ!#80$!#8&&G!#8&~!#8&:!#8,,=?!#7^7!#8>/!#7SA!#Ii/!s+$<5f4!$B$,!$B40;qO4!%Wof!#GF$6O2S=H!#4#I!#8aP<8!#8aI;sO3S=IQ4lQ!$AM'!#7N`H!#7N5!#K998O6!#7fc!$Be$!$k#3!vN;!#6oCI!#6o7!#6mW!$A^&!#6k;!#6n%4!#6n'6!#6n&f3O2f4!#6l05!#6l+7!#6l%f5Q!#IG$!}c$;v!#6y%Q<9Q=7!#6F;!$A`C!#6F/z!#6F,;9!~m%!#5R/BS!#EA$!#5V1B!#5P~!#5P5E!#4X0!#530GO2O6O?!,O_'p+02!%CI/P!%'-MQO2S=J!%'-&c!%'--QO!%'-0c!$$5%!%/}AR!x<%R!%/}>lO!%/}0RO2fQO!%'P+=J!%'P5!%$%a!,Q9$2p+021p+020p!%%`0!#~I,!%$%@L!%$%-27!%+_$4!%$%127!%uZ3!%,T$H!%,T<!,g'&2Gp+02F!%,T%!-8I&!%,M5R!v7%O2S=KfUfT!%,M5kO!%,M22!,V\%!sH&23O2S=L!%,P525!sO10O2Q=K!s6,1!sC-1oO2S=Mp+02?p+02>p+02=p+02<p+02;p+02:O!zi$9!%,S$28Q3;fQ!+&n-f?!{#&R!{#NS!ux$!z|$e!z|/S!z|2e!z|I!-N^'!z|>o!z|2UO2fT!z|-!tg%TO!%H<6!t@5!-NA'!t@=20!t@2VO2fU!t@4U!t@6!|Cc8p+026!x|$p!|R'3p!|W+!#p^,!|CAP!|C0;!{N%8!|C3;!|C:L!|C<!#r%$p+02Kp+02J!,Ve&4!|C<V!|C,N!-:C$!|C'=M!|937!{h17O2S=O!|979!sO14O2Q=N!s6,5O2Q=Lp+02Cp+02Bp+02!s^$@p!|@+!|+%=!|+&<Q3;fU!|+00!yO2X!yO%X!yO?3!yO2YO2fX!yO4X!yO7!su7!'/-2ZO2fY!su4Y!su4!zDc<p+02!vh$9p!zS'!%<Q$p!%H#$!tl$6!zDDT!zD0?!yO%<!zD3?!zD:P!zD=6!zD'!x3$N!zD'0!zD<Z!zD,P!-:<$!zD+L!zD3;!ys1;!%=~72=!sL18O2S=QQ=!#8Z+29O2Q=!to$!#9W$p+02Ep+02Dp!zX+!zD%A!zD&@Q3;fY!zD3!y+36!y+2\O2f[!y+4\!y+6EQ1I!#7L/oO3!'Jp'f]!#8UM^O!#8U&20O3S=R!#8X+^O1f0!#8J4!xL$zf9Q9@g03`O!tS-!%'b%1jQ10Q3[f0Q:x!%'6&Q;[Q3[Q1j!s:$Q1zQ41g03`nS=SQ1W!uO$S=TO2!#vM8!#u,&Q:xQ=TQ;e!vU$!#Gr'}Q!%#l,3vQ1EQ!s}$f0!%#j'=Ug03aKS=V!sp$!#uz$O!$Cv528!#ss$W!$7[-=WO1S=X!#xB$=!'hq9=WQ=X!#w3%=!~{$!#xB+oO4Q=Y!$,'420O2S=Z!$,'1=ZO1S=[!#xT$=\!#xTB=ZQ=!&4q&=[O!#xT/qO4Q=\!#xQ/sO!$,'3uO!$,'$!#wx9=O2S=]!$'}-=]O!$+[AA!ve%^!s\0^!s\%!#yZ+29O2S=_!sK0_O1O2g03b8S=`!y3'!#M5$!'9_%!yD%a!vO&=T!vG$!#M?'4!'8|$S=b!sG,1W!'6A%=TQ1E!#VlD!'PzO!#TGP9qQ9K!#SgY!&,[$!'13'Q;M!#SD0!sbE!#xW+!&4WH!#Qp1!#Q[$1Q9L!w5%=b!$}i%!w>$!&nB2!#PZ1!wT$f5!';;$=af5f6!$^q/!#O}/i3<!,Gf&3pB213<i3=4z!,HR%3=i3>4H!s4'>!sZ$!$~%c!$%/&oO2fpO6O4O6!#6S%\!#6SM]!#6S'1o!#H&-]O1Q9@!#Gu5!#7w$!#6x-!sN$!#7y+^!tLN!-TT$=c!#7|$1O3S=df0!#7m90!t>+A!tK,!,Ig$!#9B>=R!sQ'!uA3!+1p-!#@@UAp!#Ly?!#3a%;!#@@CY!#@@/D!#?K$A!#@@2D!#@@9U!#@@<;!#5+$ep+02!u$$!,k`&3E!#@C/=c!wM%ffbfa!#@4,Q!#@42@!sN%g!#?V+@O2S=h!#@:6B!sR%i!sR,=O2S=jQ=f!s9,>O2S=k!s6,<O2S=lp+02Lp!#If'p+02Ip+02Hp+02!,kj$2F!#@M%EQ3;f^!+2z,=mQ!+6yQ!#Hp$!x28p!%^_$!x7$:!x7D!,pa/2!,pa$2!,pa22CQ2mQ=!s%$3!+o%I!&TF&!+@G&2G!+=C'!+]<12SO2!sV2Q=fO2S=n!+>q'!+Ap9=h!s{'=n!tA6!,Ao&O!+Ax-2U!+AA2!sz2Q!tw+!,F$3=l!+@U,!s8%e!+B7:=i!+@+/fa!u\4p+02I!tq-!+B=O=kO!+B07!t;%b!t;8J!v-0!+BO?=g!u40Q3E!sx8L!v-2p+02T!v0<j!sz+!,DR52H!v%0O4p!|A>O2Q!'{C$!zS$O3efp!xI$p!#3=+!~y2p!}W@p!#K?'f^p!#Rn?p!}%6f`Q=cf_p!#Oo:p!#WI0Q=dp+020Q8vQ2UQ2<!$,e-^O3S=o!s;$!-|W/!$N%%S=p!sB$!'RF$b!s+$:Q!-zw%!'t{4=q!sj/!$Y[%S=r!s9+!'s_&=sO2S=tO2S=uO2S=vO2S=wO2S=xO2S=yO2fNQ8vQ=oQ=yf@!u1$YQ=xf?!s<$pQ=wfB!s<$aQ=vfA!s1$bQ=u!'s_$=qQ=tfI!s1$rQ=sfCf!xX-O!'s_~!'s_^f^OJefEf0!#N9$g03bZS=z!#>Q+!,@H'_!$l1$S={O1S=|!#HN+!s;$}O2Q10!#KF'f0O1!sg3`!sg'~!&kP%y!#OU/!#L%+!tL$=~O!%P>$1Q!sW-;[!sN0=|Q1jO2S>0O1S>1Q={!#Lr&g03c1S>2!#O+$Q={O2S>3!#Im$>4!sO%3!%S9&!#Lw&!#Oi,!s9,Q1EQ;c!#EP%!#R/$!%S>0>1Q>4Q!%Q[M;fQ>0Q>4Q!,xa83cN!se&3vQ>2g03cnQ=|Q>3!#QlC=UQ=VQ={Q={!#O3&!uo$5O<!#O8+BO<!sI&!s>$!#Qu4:!wm$>6!#Qu->6O1S>7!#Qu$>8!#Qu8>6Q>7!tG&>7!#Qu0qO4S>9Q>8!#Qx52O2S>:!#Qx1>:O1S>;!#Qx$><!#QxB>:Q>;!tJ';!#Qx0sO4S>=Q><!#Q{/uO4S>>!#Q~2wO4S>?!#R%>?O2S>@O1S>A!#Q%+>@!vS%B!#R/6!u[$:O2S>CO1S>D!s]-C!s]%!t0,fiO2S>FO1S>G!sN-!+X3$>H!#S&2!&c;$>IO1S>J!sV-I!s>%KQ!#R^$!}A2k!}A&>L!#Ru1!s7%!#RQ$S!s7'S>MQ>L!#R},>L!'d$$!sO%>M!#Rz,S!t<6l!t<%O2!{E%dQ!'{=$!tH,!s6+!sv%2!s6&S>N!#K=%!#TD&f0!sL,N!#Ta%O2Q>2!&W}'!#TGA!#|+0!$'y0!$<N/!$+&'!%ml$>O!$=6:D!s+$EQ<2O3S>PQ=>!sP:>P!sY43O!t/'!sX2>O!$,D3O!$,H5`!%Wv33!$PN73Q;qO4!%HJ0!$,ZD!#W:P!%U~Ck!%H}+=BO2S>Q!$+X`!#W3$!sl+Q9K!$+5F!$@cp>Q!uK$m!t^'nO3S>R!uNa>R!#Z?0!$?Ee9!$>/0!$Sc`!$1k&9T!$n6%p!s}4!xvE!vC,!$?1X!#\D%i3?4__p!%[_$?!~A6!#\[$!#9L%f0f2!#3U02O2Q9!'<U%!$?R%!sP%3!#4r$f2O2S>S!#5Q-SQ1W!$?Q-1W!'c^%!$>z%!#k/0!st%4!st&5!+IP%!$?<N!#^:%!s+$?!#^@'7!'rU%>!#6m5tO2O1S>!-P_%>f7!tY$f7Q>Tf5f6f8f:fG!$/y/!$/m,3<i3@!#^t&4!s8$@i3A4z!-$6%3Ai3B4H!s4'B!s+$=!s+$>i3C5cstr6!s5$C!s{$!#_7b=}frO6!#<4$!#]D%=|!#EL$3O2g03e3!s:1!'1I$!+3d%Q=dO2Q=cO3eQ!#?c$!#>E$!#>5$!#=}4>AQ!#=X1>DQ>EQ>GQ>HQ>JQ>K!&n/~!&n/2!$ma&!|yZ!'mI%!#4L'k!$n$'!&mOH!%+7%!{81!#{N+!{;&1O!'@p1!&mV,fpO2O1fCO!&mNE!yGg!tl/=cO2eQ!'{u,f`Q!-ar5_Q1!'z_&!s=-!#G0+!sE,O!#}3&!#~K/`!v2$f`!'o;&>U!sm:!#wN,`O2f_!#?>$V!%{U$>UQ>Vf7f3O4O3fFf>fG!zoZ!#DN1!#E6%WO1S>X!#DN,W!s>%Y!#Ey/;O2S>ZO1S>[!sQ-!/==$>\!{`<!'jP+2Qp!#{H$pB!$]~~!$6t$!&cW$p!&9r&dp!&9w'!~J[XQ>YQ>[Q!ubIH!#R[%!ub~!ub$!#4h~!uJ%zQ!'jS22J!#9;$]p!#\4&1!$xLF!}zlO!y^$!t`0!,jf$>^O2S>_!'j\128!#ny$!sN&S>`O2S>a!sL&!v^~!v^$:6Q:7f0Q!vL%0!#5C~!#5C2>^!'h]+>`!s2&!{d}:9Q!'fR%!{d$1n!{d~!{d~!{d0:<Q:=!x++I!uM%!{R~!{R3>_!'dE+>a!s2&!uk~!uk%?Q!'a^+2Sp+01m!uk~!uk1!#</%Wp!#t?$S>b!'TZ$2B!'ag-!s<-!'ag&!{?~EQ!'_0%2Np!$HL$pB!{?~!{?^!uDG!'Yq'2Mp!%M0$!uD~!uD%!xC/=O2!x&&=!'\W'!ud~!ud,Pp!%]]$!ud~!ud5@!ud+@!ud'p+01X!ui~:LQ!'Z,%2Jp!&#A$!ui~!ui$!'Z0$i3D2P!~b$3D!s+%i3E4POSTpB013Ei3F3PC!+8I$F!&=G$!'W\'10121!'W\+3Ei3G3PC!s3%G!sSC!s+$!,O{%n211!sL3i3H2HS!tb$Hi3I2WM!s2$Ii3J2MU!s2$Ji3K2ST!s2$Ki3L4FRh!u~$3Li3M4SSP1!s4$Mi3N4SSP!vr$3N!uv$}i3O3PA!uk%Oi3P3A!u~&Pi3Q2BY!s2$Qi3R3VAA!s3$Ri3S3dC!sL%Si3T4dCPQ!s4$Ti3U9diet_hul!w?$3UfGf=O6!v8'V3MI!up%V!v8+1!ve;W3WMc!s3$W!sSB3i3X3MU!sS%X!vl=!sS'Y1!w?%Y!sQBEi3Z2!%}0%Zi3[2!%}J%[i3\2!&6w%\i3]2!-YP$3]i3^2x!sb%^O9!xQ,2rO7i3_2NL!v4$_!'a9&!s4$!'a4;n0112u01!,dv$f0!%JK%!sP%uODODi3`3sfE!s[$`ODi3a3sf!wn%aO8i3b2NX!s4$!|Q%{i3c3LD!yf%c!/&uP|!/GW+fuQ2kfv!'%wCU!&^3/@O2f|!&^02@!-wZ/R!-V%9wO!'%Y%!-w8&!&cN,v!s@%!''b$p!,>m$|p!'4U'Q3P!$2x-f|O2O2Q3e!/?|3~!s?%cp+01JQ51Q5!s~$!+{5<!&bZ$C!-UN%B!'Tz%!&b],O7S>ceQ>cei3d2L!}d%di3e3LZ!#\P$e!y8$N!s+$M!#31A!z+%R!sLHQ!sLHK!|dC!s+$L!sLHI!sLHJ!}~Ef2MI!s2$f!sR=i3g3FI'!va$gpB012|i3h2XP!s_$hi3i2H!~j%ii3j2Hw!s2$ji3k3Hfl!s3$ki3l3Hi!~,%li3m4PFhi!s4$mi3n4PFlo!s4$ni3o3PL!~>%oi3p3PF!#8W$pi3q3PF!u0%qi3r4PRNG!s4$ri3s4HPFX!s4$si3t3FOK!s3$ti3u3FRM!s3$ui3v3FPC!s3$vi3w3A!sM&wi3x2Hk!s2$x!s+$!uS%H!s+$Oi3y3DI!t;%!'>C$}i3z2F!vY%zi3{2_!'mq$!+YJ$3i3|4digs!sF$!+YX$5!s+$6!s+$!}J%8!s+$9!s+$:!s+$;!s+$<!s+$@!s+$A!s+$B!s+$!u-$2D!s+$!#5=$!$#%$F!s+$!tl$2!-6k$!&R4$J!s+$!uW$2L!s+$!u}$2!{g$2O!s+$!u]$2Qi3}3x2!yL%!+b>$R!s+$S!s+$U!s+$V!s+$W!s+$!w0$2Y!s+$Zi3~2H!vH%~i404fue!xd$40g03eU!#4\%!0\N~!0\N~!0\NNOXeo").
Qed.
End PrintfCore.
End CANSEC1.
