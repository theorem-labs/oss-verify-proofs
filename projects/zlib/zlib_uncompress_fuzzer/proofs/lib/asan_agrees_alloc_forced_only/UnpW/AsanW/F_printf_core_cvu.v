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
Ltac2 kr_t_F_printf_core_cvu () := KReplay.lz_vm "#$|>I47Corelib4Init9Datatypes3nat00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5AsanWDF_printf_core_common6S_HEADI45stdpp9bitvector;definitions2bv00K!u0+7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!w9<6option00I!uQ=Z!sD/!sf24list00I9!wzr6C!wa$<P!wt%model4parg!tZ?bool!yV~!yV;7ctx_all!tg=uni!{?~!{?<4finvC!was3Lib4Step8rw_cells!uO~W4AImg5asegsC56Stdlib6ZArith6BinInt1Z3add!}Q>Z03!wA~!wA98lo!v:&!#3\?7Z_to_bv!u4@1K!}4A2I!xQw5Cells4cell00K!t0~!t0$5K!#8c?2!sEA!v@C1!u6~!u6%1!z[=mul!xM@2!sa<2le!zw~W>!zw+iface7args_okC!t{+5Lists7ListDef5skipn!t{<6to_natI!sd:6Forall!#7e>prod!#5|~!uh4;fpcall_stmtC!#:`~!#:`&8fp_ca!#60~!#4>:3sfx!#8Xw2FP4frm!#:{~!#:{83Fok!yb25Logic3and00!uct4Spec6Prelim7zlength!}p>!yg|5FmtFp7INT_MAX!ux82or!|v4!s@&eq!#FD-!#Aw72!sFB!#5A=pow!y{x3Mem7mem_!#@^z5Frame5munch!{0~!{091W!uJ~5wmono!#A6~!#A68hi!#A6%!uQ}3stk!z,|8bytes_a!#8g|F_fmt_fp_lib2zb!wi~W9F_pop_arg7va_area!t<~W:F_syscalls7got_ssp!t=~!t=/9ssp_guard!t?~W6MonadF6implAM!#9_x5!t2$5mbind!#@%~!#@%+conv_in!#A?~!#A?+:dec_digits!t>~!t>,;!#4P%loop!#T5~!#T58POST!#4Ww6MState2MS!#6e~mkR!#>1<b2z!sC=sub!#?3;!#\h&2!xo{8PropExec7seg_rom!xg~!xg99zb_!#DW%!u|<!sF&!#:ewArr;u64s_!t3~3Arr4u64s!uY23Nat3mul!#7/~!#7/%?!#7/$_from_evtK!#Q9A!z0u4LibA5ExecF6acc_inK!#RD@1!tQzStepF=rng_acc_litZ'K!#I~:1C4!}n&9micromega;ZifyClasses7rew_iff!#UH<of_nat!smB5mkrelC!tT77iff_sym!t034Znat5Nat2Z7inj!tS$!t3A6mkapp!#Y@+5!sn$8PeanoNa!zK,!t7B!sIA9is_nonneg!v1<>pow_po!sN'!#NB74True00!sj<:pow!sf+!ul4:ZM!uw,!s_$!yT$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!vZ8!st13Op2!wG8!sp24!sIE!#cn=unit!uuH5!t5E3!wK<8B!sm&!sH6!zX-CZ!sT$Checker_sound!sXA=!sX0C!z0<4f!xs$!#8/@!#6\~F<sf_evtF_stepI!#wO9?!s<2>Riscv!sE+=machine_state00K!#yqC1!#m^@D!#m^%_obligation_1K!#y<?5Instr5instr07!sRHmsize04K!#z<G4tree02!sSO1!#D[C1C!w7Y<write_to_mem!#V2{2wa!tnK6BvBase=!w~$le_bytes!uSZ:fetch_word!shZ8is_ecallI!yIM0!$$3ADecodeC:d!s-$_any!w>x8!}K$ast@sf_inst!#l?$ore!|@A6bv_add!$&HH4sext!svA;bv_unsigne!s{B3Sem2w0K!wqY>!#3A&result01I!t;D4core00K!sOJ1!wn~astAsf!wf%8_direct0!t>~ast=sf_addr_ztobv!#E^78eq_trans!#QA~pExec9b_add!yd$!ukw4StepD!zE'_!#8c&!{N$!#HN6f_equa!#Hk86eq!#Hj6!#E}'9add_assoc!x-~ast6!x-$!zS~Fast7sf_refl!#>w~Beff_fp!{c%_intro!}IE3eff!#@^~pF;sf_acc_convK!#Kv<1!zo}>!$2f&_bou!#cuu3!$'2':!t5%size!}6~!#tW%!xW&c!#=q$!t=|A!v\+!t>%ok!v_~5c!vZ|!t/%7cell!#q+v!t1,6!wX~!wX$!{6,writ!vL~s8!vL$upd!#O^E3!#Q_H!#P,E7!uHx3Tac5dfact!#=:;ind_rK!#PV?!#Xb/!#TJD5Psatz06!sOK2!tLN!#T;F6!viyMem3le8!t'|:!#gw$_!t2|Tac?!#6=%tx!#;r%!t7{4ib!#\$$!z463and!#;Ay!{V$ib!#7Vz3Tac9!va+!t1x9StoreFastF!$%c&!#5H$_other_n!#f3A;!#h/%_rev!sQB8or_morph!~z9!sk%fl!slB3inj!sI68ZifyInst7Inj_Z_Z!#iHDapp!#6MH1!w@~Fast@!#9b'frame_n!yc|B!t82lit!#vO~!#vO7:sink!#U4%!vv~ast=munch!{5&n!#l675False0!#Qux!#|i$6inside!t0~;wmono!#@7}!vq,;stk!vo'!#byM!#;ix!#O`'?!#[},load!#[+@:bv_extract!$NR=N!#c-L!#a>%@!#a9&_to!#`W?!#]-09bvmap_set!vC~!vC&load!#ZQ&!t<t!#QF,A!#S,%load!#>8$!t<t!$+O3v_auipc!#{0<shiftl!y2A9bv_!#a6%!wSw4!v<$!#Zz6_r!tgEconc!$?r|!vh,b!vh%!~>N2!zy~ast8sf_congT!taN8!sRHaluop!~H=!#Zb+5alu64!wB~!wB%8alu_addi!t8~!t8%6v!t6y3!$:1+6w0_lit!w{N3!y^~!y^-!#bg~!#bg%btg!#6`zExecF9evtF_done!#CG~!#CG7<!$6i%eq_m!$][~!$][87pfx_sub!#CU2Peano2le00!$9{6add!$23=6inj_le!$3@?!shA7inj_add!v,~!v,96S_CV_U".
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

  Hypothesis HS_FMTU : S_FMTU.

  (* [comment removed for export] *)
  Lemma L_CV_U : S_CV_U.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_cvu ()) [] "#,&?p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10g000Op,2Stp,2Fpp,1Bp,2BSp,2RBp,4SINKp,5TOPOKp,3OUTp,5OUTFPp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tf0OYg002GS11g002jS12g003HS13Q!s%1g003mS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Ug004RQ!tM$5>S1<!tD$!t<&=O1S1>Q1;O2S1?Q11Q12Q!tC%@O1S1A!sf%5cS1B!sD'6!sa%CO1pB1!xL$D!xG$g006ES1EQ!s%$g006cS1Fg007CS1GO1Q!sA-8oS1H!s4$!u#5FQ1CO1S1IQ!s%$g009O!y=&!xx~!xx|OPS1Jg00;HS1Kg00;hS1L!{k4!u;'!u1m!u#PfDOJg00=^S1Mg00?AS1NfEg00@hS1Op,1qg00AES1P!z{2Q1<!y$$S1Q!y,%RO1!s$%S1SO2S1Tg00AcS1U!tC&!|1-:f9f8f7f6g00C]S1VQ1:g00DCS1WO2S1XQ!s9$f;O2f5f4O<O4Q1MQ1NfFQ!tc%Q!t^0<!s21!{I&YO1S1ZO1S1[!ti'O1S1\O2S1]g00DaS1^g00EAS1_g00FcS1`g00HES1aQ!s%gg00HdS1b!tG%cO1S1dO1S1eO1S1f!t_'gO1S1h!tq,!s$7S1if4O2g00ICS1jQ1_O1O3S1k!v8+G!v88!v/%<Q!~N%lO1S1m!s|/nO2S1oQ1^Q1_Q1`!uZV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,iO1!s$~!s$vS1p!sKE!s$~!s$~!s$kS1qf4O2Q!#5F,rO4!#Db%fHfGO2!#5S%Ip,2AP!#4u$g00IcS1s!#9:$Q1Op,2VAg00KES1tg00KbS1u!#:Z%vfFO2!s$$1!t5,O4g00L@S1wQ1WfGO2g00L\S1x!#=S2!#?|$!#<^+1q!tV$g00NOS1y!#Ay$NmS1zfHO1!#<a&O3fFO:g00OMS1{g00OnS1|Q!s%,EQ1EO2S1}!s-$!s',S1~g00PN!#GtK!#Gn$O8S20g00RES21fbg00T3S22!#>P$fJO2fGO3O3g00UhS23fNO1g00WES24p,1FfP!uw$Y:S25Q!v1%MO2Q1wfMg00YUS26Q1E!st%O2S27O2O2Q!sR+JO2S28g00[:S29fJQ1u!#?03!s%59!xn$2:O1S2;!y062<!t4'28Q1wfJg00[VS2=!tK1N!tw%NQ!s?%g00]<S2>Q25g00]VS2?Q1H!sc$^0S2@O3Q2?Q1EfKQ1P!#?-$3!t4&!sO,PS2AO3!t2,K!t2%K!t2&!tf-29!sX$_0S2B!um'!#@&$2C!s6$8O1S2DO2S2EO2O2f@Q!#DO~!#DOYUOJ!vN%_MS2FQ1NfV!uX$g00`nS2Gg00bO!u+3!{p$lo!su$O6S2H!tD$fV!vW$g00dBS2IQ1N!s=/!~&&V!#@W@!v_&JO1S2K!x|'LO1S2MO2S2Ng00ec!vU&!vQm!vG&O>S2OO4!u:%g]S2P!u$$!ub$Q1T!s@'i<S2Q!s@&1Ag00j^S2R!|1&1!sL'lFS2S!sc$!w4,!v#0g00n4S2T!#B}&!#5%%g00ocS2U!#4c0S2V!#D:'VQ2U!s[+!u3,!sT0WO4!zm'!s$%g011TS2Xp,2St!~0%RNGg013>S2Y!s<'Q1Eg014`S2Z!#45%3OUTfSfQfPfOfNfM!t3$EO1g016NS2[fMO1O:!s^%8>S2\!s^-!#4Q&fnQ!#4?'VO2fSf0O7i204cnt'pB0120O5fVg019o!#5T7!#5O%!#Oy~,1F!|I82APOJS2]g01;eS2^g01=DS2_fk!#9x&TO2S2`!tc,!x5'1>cS2afNO1O2fjfi!sV'u!#L@&<Q15O1S2!#J_$2cO1O2S2d!sN1!s%s2J!#6n6e!s;5!s$7S2fO1S2gO2S2hfhfgfffefdfcfbfa!un+?@S2iQ2gfSO2O2!#OS%SO2S2j!s3%!xM$O2S2k!#=\,1AfU!sV-PO2f`!s2&QO2S2l!s3&OO2f_f^f]f\f[fZOOfY!vP-!#3R-3!#3g3!sD2[!uR1!#MQ%S2nO1S2o!uq02S2pfXg01?]S2qQ1;O1S2rfWg01@?S2sQ1NO1O7O7fAQ!#6E$X!#8w%GQ!#5u&Y!~]%!#5p,Y!~o/YQ2NQ!#4-%Q!#4%$Y!#4%/Q!#3|$Yp,1AQ!#3w1Q2S!sT$!#3r8YQ2TQ!#3H,YQ2UQ!#3&4!t~2Z!t~4Z!s{/Z!t~5Z!t~7Z!t~;Z!t~<Z!t~2Z!t~7Q!#4{2Q!#4v/Q!#4q0WfUfTfSfRfQ!#4q&Q2[fQ!#4l%Q!#4g8r!#4g+ZO2fWf0O7!#4_'ZQ2]Q2^Q2_foQ!~`5Q2afR!~[$nfmQ2dQ2hflfkfjfi!|I'!sO'!|<$W!{d-WO2S2tQ!|/3Y!sI-TO2f!#32%fUO2S2uQ2j!}@%f`f_f^OOf]Q2pf\Q2rf[Q!zb/0!xU/\!xU4]!wR/]!xU5]!xU7]!xU;]!xU<]!xU2]!xU9!tj0^!sg/^!tj5^!tj7^!tj;^!tj<^!tj2^!tj5!z?Q[fYfXfWfVfU!z?/U!z?Av!z?,^O2f[!z?0^!z?,s!z?:V!z?$rfq!z?&pfofnfm!zG'!z?0[!yt-[O2S2v!z?4]!sI-XO2fh!s2&YO2S2wQ2t!#8a-OOfaQ2pf`Q2rf_!z?3!xA,`!w>/a!xA5a!xA7a!xA;a!xA<a!xA2a!xA7!sS'b!tV5b!tV7b!tV;b!tV<b!tV2b!tV3!yoQ_!#;Q&fY!yo/Y!yoAz!yo,bO2f_!yo0b!yo,w!yo:Z!yo$vfu!yo&tfsfrfq!yw'!yo0_!yL-_O2S2x!yo4a!sI-\O2f!#>+&]O2Q2v!#64-OOfeQ2pfdQ2rfc!yl2!vo%d!x&5e!x&7e!x&;e!x&<e!x&2e!x&5!tA'f!tA7f!tA;f!tA<f!tA2f!tA1!yCQc!#8l&f]!yC/]!yCA~!yC,fO2fc!yC0f!yC,{!yC:^!yC$zfy!yC&xfwfvfu!yK'!yC0c!xx-cO2S2y!yC4e!sI-`O2f!t8&faO2Q2x!#58-OOfiQ2pfhQ2rfg!#412!wm$h!wm7i!wm;i!wm<i!wm2i!wm3!t&'j!t&;j!t&<j!t&2j!t&/!xoQg!#I#-!xo,a!xo@p+01C!xr,jO2fg!xr0j!xr+p+01@!xu:b!xu$~f}!xu&|f{fzfy!x}'!xu0g!xR-gO2S2z!xu4i!sI-dO2ft!s2&eO2Q2y!#4>-OOfmQ2pflQ2rfk!xu3!w\$l!w\;m!w\<m!w\2m!w\1!sd$n!sd<n!sd2n!sd,!x@Qk!#D~-!x@,e!x@DG!x@,nO2fk!x@0n!x@0D!x@:fO1O2!y4$p+01B!xF%p+01A!xv$f~f}!xT'!xL0k!x%-kO2S2{!xL4m!sI-hO2fx!s2&iO2Q2z!#3G-OOfqQ2pfpQ2rfo!xL3Sfp!wJ<q!wJ2q!wJ/!sK'r!sK2r!sK'!wmQo!#BT-!wm,i!wmDK!wm,rO2fo!wm0r!wm0H!wm:j!wm'Gp+01F!wm,E!xK$!x/,!x%1!wy0o!wV-oO2!wv4q!sF-lO2f|!s2&mO2Q2{!~H/OOfuQ2pftQ2rfs!#=X7t!w:2u!w:'g01Ah!}Z'Q2?Q10g01CcS2|Q1C!}v/2S2}Q2|!#i3/~O3S30g01DCS3!#kx+!so&!sT$Cg01EhS32!sD,O2S33g01GFQ1g!sK$;!sC+2S34O2S35O3S36p,7HS_FMTUp+01Op+01NO2!$1@C!s%1?Q1AQ!$0J%!y`&1EQ1FQ!$0;/Q!$06%F!y`%1!$0A4!$06%Q1JQ1K!#hI~!#hIZEOJ!xM&FQ1TQ!$+y69f8f7!zE'6Q1Ef;O2O2f6Q!$+t'<!$+t3GQ1]Q!$%r,HQ1oQ!#sb-IfHO!#sb&J!#sb,Q!#s]2Q1tQ1vfG!#=Y$!#sK0!#m6%!sp$!#sAJQ1y!wa$zfI!#s7/GO:Q1{Q1~Q20Q21p+02>!~T,KO2fHO3O3Q23fOO1Q!#qp%QO2Q1D!#\]%0O2S37!#:k%1fFQ2RfGO1O4!$73$i212m'pB1121!t9$!#4P$!#oL&!sd$8Q29f0Q1uQ2:O1S39O2O2i221cpB0122S3:fFO3!sY&FO2!s0$OfG!wa&H!~`%!#r_F3!#_r0ZO1O1S3;!s,%<O1!s$;S3=!tE%!t@%IO2Q2C!tW&!#e--!s/+!#a-47!sx3>!s51?!s|$!uP%J!t6&K!uP/!t,-!sb3@O!#tL,U!sm$fUQ!#v22RO2S3AQ29fRQ!#u@+3AQ1wfRQ!#u;2V!sm%V!s?+>Q2!#t`&RQ!#u+,S!#u+8RQ!#u#0S!sv%S!#u#1!t_+BQ!#tm%9O1S3BO2S3CO!#E=SY!#X8$!#_Y$Q2[fS!#;-B2O!{X,\O2fY!#;-/\!#K'+n!#;'9TO1O2fmfl!#:}$Q2j!#X2/!x+&=O1S3DO1S3EO2S3FfhfgQ!#h'&!#;1%!#_M$2w!#;&3!#Xp-VO2ffQ2tQ2u!#Gy+f`OOf_!t@13!zS4!#kO$m!zG1!yZ'GO2S3Hf^Q2rf]!#;c-!~#%!s+~!s+T2000i233padpB1123i244digs!s4$4i254j128!s4$5i263ahi!s3$6i273plp!s3$7i282za!s2$8i293s2!sg%9i2:3pfx!s3$:i2;4PFXA!s4$;i2<6prefi!sD%<i2=1!s1%=i2>2x!t%%>i2?1!s1%?i2@1w!s1$@i2A2fl!s2$Ai2B4ar!u%&B!s+$2i2C1k!s1$Ci2D2i4!s2$Di2E2st!s2$Ei2F1m!s1$Fi2G2fc!s2$Gi2H2F!sI%Hi2I3x31!s3$Ii2J3x30!s3$Ji2K3x29!s3$Ki2L3x!vC&Li2M3x27!s3$Mi2N3x26!s3$Ni2O3x23!s3$Oi2P3x1!s@%Pi2Q3x15!s3$Qi2R3x1!sM%Ri2S3x12!s3$Si2T3x1!t]%Ti2U2x!t5%Ui2V2x!sr%Vi2W2x!sJ%Wg01G]!~QNu!#N0+!#F_-o!#F_CQ!~W,xO2fu!~W0x!#F_/N!~Z:p!#F_&Mp+01L!#F_+Kp+01Jp+01Ip+01Hp!#G''p!#F}'!~Z0u!~A-uO2S3I!~d4w!sI-rO2S3!t-$C!s8&sO2S3K!s3&qO2S3Lp!#H%4f|OOf{Q2pfzQ2rfy!~G,g01IPS3MQ1|Q1;Q10O2S3Ng01J1S3O!wN%O1g01KTS3P!sI%!tn/!$F{48!#3e-QO2S3RO2S3SQ1gO4S3TQ1jQ3NO1S3Ug01L4S3V!#@P'loQ2i!$'w'O2S3WQ3RQ1gQ1vp,6RG_stkg01M^S3X!y,$vO2S3YQ3XQ1HQ2AO2S3Zg01N8S3[Q36!#:K$g01N_S3\Q33O1S3]!#BG$Q3\Q34O1S3^O2S3_O3S3`g01O?S3a!u]$E!#Hx$O1Q3\!sp%O1!s?$0g01Od!s9%Q3\f1!sI$f0O1!#;f%0f1f0O3g01PA!s1$2O3i2X1y!z$$X!s+$=S3bQ33Q3]!u5$EQ3]O2Q35Q3_g01PdS3c!t;%!tZ&1!$%f%QJ!u0$!s%$1tg01Qj!v@%Q3YQ34Q3^!sv'^O2OBS3dO<S3ef1O4Q3`Q3[Q30!u1+Q2}O1S3f!s1$~O1S3gO3S3hQ!uy?3bQ2}Q3f!t6'fO2Q2~Q3g!s7'gO2O<S3if3O4Q3hg01RMS3j!t0&k!#>Z$!sM$S3lQ3j!wN&m!s?'!wW$nQ3j!tm&o!s?'fO2S3p!sX$!x9$q!s?']O2S3rg01S2S3sQ2CQ2DO2S3tQ29Q1WQ2CO2S3u!sU&2DO2!s?'EO2!#9^-S3v!sK'!sY$wg01SZS3xg01T6S3y!t&%f1O3pB0000i2Y2Ha!x@$YS3zQ3wQ3x!si'!t'/!sF${Q!tl%!#Dn%mO1S3|O1S3}O2S3~Q!tq+3}!tq,BQ2C!s7$S40!t|241!t?&!tg%3}!tg,!ta&42!ta0!sh0!sF$3!ta&3BO2S44!tQ-B!tQ+3C!tF35!tF1B!tF56!tF0!sh0!sF$7!{;'jg01TZS48O1Q1FQ48O1g01UFS49!{X%UdS4:Q1Ef2O2f1g01VBS4;!zJ$O4S4<g01V`S4=!$2I&W>S4>g01WbS4?!s;'XMS4@Q1KQ1Kg01XlS4Ag01YLS4BQ!sL&Q!sG'Q!sB$Z0S4C!tP%Z[S4D!t{$4O2S4Eg01[>S4Fg01[eS4GQ1EQ!sG&!$<F%2S4Hg01\HS4I!s>$!#Ko7!#JL&3DO1S4JO1S4K!#C'34LO2S4M!$D:$1\kS4NO7S4OQ2qQ1K!uS$]KS4P!u=7Q!uT9Q!uO$Q4EQ!u:$]oS4Q!s7$HQ!t}%3QO2O3S4RO4Q4NO7!snB!sc%R!sc&1vO2S4SO3Q4F!sB'EQ!vD&HQ4EO3O3S4T!t&&O7O8g01^R!t0,AO2S4Ug01_4f0f2Q3Z!#J~$g01_ff0f2O2Q2AO3dg01`R!tB$Wf1O3O4S4Vi2Z4__ffpB212Zi2[8__varmap!s8$[i2\5__wit!s5$\i2]4__x1!zv$]i2^4__x2!s4$^!za'wf0Q2if1Q!wR%WO2S4X!#LT$f1Q1Of2!vP$S4Y!#O4&Q4Y!u~$Q1Of1Q2if2f1O2O2S4ZO2!{q0]!s+$^f0!$@8-LOO3S4[i2_7__arith!t{$_i2`8__sat129!s8$`i2a!s8&30!s8$ai2b!s8'1!s8$bi2c!s8'2!s8$ci2d!s8'3!s8$di2e!s8'4!s8$ei2f5cstr!sY%fi2g!s5$!sz%gi2h!s5$!tC%hi2i4cstr!s4$ii2j4LZB!sB%ji2k3LU!s3%kO:g01a1S4\Q3NQ!#?J+O2S4]O6Q1{!s>1Q1^!s7$TQ3U!$J9$1aRS4^Q1N!$>T'c;S4_!#PAPw!#ro-!#Dn+q!#DnCS!#Dn+zO2fw!#Dn/zQ2]!$>m$l3ms!$>l$l!#D|%O!#D|9q!ur%`p+01Np+01M!#E#+Lp!#E+D!#E#/v!yz%!$:}%f!}?$b!#E&3x!sL%cQ3!t&$!#Ej%ftO2S4dQ!#E8%p!#Dv4OOf|Q2pf{Q2rfz!#Dt&g01dBS4eQ1@!$>F,!#5:31!#QQ-<Q2bO1S4f!#5D2!#5N-gg01deS4hQ1@Q4g!#4@$ig01eXg01fDS4jQ4eQ1>Q2CQ4h!s/%O2O3!s<&1W!s<&1W!s<+2Q1ZO1S4k!ty$[O1S4lQ4hQ4kQ4l!t0%mO4S4n!sF$5O1S4oQ2^g01g0S4pQ1;Q!s+@g01g]!$<`$4qg01hJS4rQ1;f}O2Q4qO4Q!s5$!x2$O2S4s!s;2MO2S4t!sx'q!s?,D!sf&S4u!sV+,2gpO2S4v!tV1!s\&Q4b!tB4KO2S4w!t,6B!t,+xO4!sX/OO2S4y!ue7!sd-E!sd+z!tJ&2hO2S4{!ta33J!sP&!t1'Q4`O2!u5:c!u54IO2S4|!tO6@!tO+}O4!t+$2r!wo=!s_-F!s_+~!u0'dO2S50!t\4d!sP'51!wG-tpO2S5!u8:2k!sZ+3!tA,JO2S54!tZ6A!sT+5!v?-2`O2S56!u>>Q4a!vH4LO2S57!t36C!t3+8!sV/NO2S59!t,93K!sZ+:!sX,HO2S5!sR3f~!sQ+<!wO%O4S5=!#qV&!#A=3<Q2oO1S5>O1S5?!~[+2S5@f{Q2rg01hlS5Afzg01j0S5BQ1OQ1TQ3\Q1iO1S5CO2S5DO1S5Eg01kLS5FQ1g!~Q&S5G!#RJ+S5HQ3XQ1BQ1AO1S5I!u%$AQ4iO2S5JO2Q2?Q5Ig01lIS5KQ1NQ2pO2Q5JO3d!#Pq&@O2S5L!#?t'mKS5MQ4iO1Q2@!sM'BQ1|g01nKS5NQ1EO2S5OO1S5PQ4rQ5OQ3PQ!s?$Q4nQ4oO4O2S5Q!tM&Pg01o7S5R!s{%5Q!#@s$oh!t]$!uA%fzg021WS5SQ1:Q2`g022<S5TQ4kQ1:Q4mO3O3S5UQ1gQ!v+$g022gS5VQ1:g023QS5!$CE$5GQ1Dg0246S5X!u'$25>S5YQ1DO2S5Z!tx$Y!sJ%5gS5[!|a=!s+$5<Q5;!zG%59Q4zO4Q!#4J:!#9h$!#X'$!sW%7Q58!#4%0P!~x3~Q4{Q5:!|%+!#<2'rO1!sp%!t9<!#;A&y!#hS%!tB%4Q!|y%!#36D!#7N%!~v53I!#5$+!~f+53Q4wQ!#6I%!}rA!#=T-w!tk/4tQ!#89$!#6{&51Q4|Q!#57&O4f}Q!xp&!#?4&4oO2S5\O3S5]f|Q2rO5f0O4O!#FL$=Q5XQ4_Q5!}p$^g026PQ1NfzQ1!$Zu+fo!#BQ$!s3%n!s3/m!s3/l!s3/k!s3-!~G-!#p/1!s2t<Q2!$zW&5_!#?,:!s$J2O1S5`!u<:!s%P3!sPK!u&ia!$_C,3nla!wQ-!%+%%!wb3!$[m$!sc$b!w}=!#C@1!s2-2c!t`Ac!s{-XO1S5d!t473!x:3!s%33!s/3!#wX%5!$[E%S5!#Dk>5g!t[%h!tJ=<!ua1!s2I!#x~>!s$4!tP$i!tP2fpO2S5j!|N/!s3-`Q1ifiO!$so,!s$CS5kQ1i!}J'5Uf!#9{'_O1Q4r!}g,O2O2!sB$0Q1gO2g028@S5lQ5UQ3RQ5Dg029lS5mQ1;Q5U!#66'Q1TQ4lO2S5nO2S5oQ3SQ!sK55!#4v$`O2S5p!#Gr$2Q5og02:JS5qQ2`Q4kQ4mO3g02<5S5r!s~'O6g02=dS5sQ1E!#5i'O1S5tQ5n!#h6'OQ1S!s~&S5ug02>AS5vQ1EQ5uQ5ng02>]S5w!sS%!sP$3O4S5xO6O6S5yg02?@S5z!sF$3QQ1SQ1i!#c7&QO2O5O5O;g02@eS5{Q5^O1!s5$BK!#QC/:Q5UQ5Wg02D:S5|Q5[Q5=f|Q5]f{Q2rO5O1g02DbS5}!#Q<%5UQ3SQ1gQ5yf0!ub$FJS5~O7g02Ff!#7#'5kfdO5!#|$'Q1T!#VI'1TQ3\g02HOQ5k!yo%Q!#{m$g02J5Q1Nf{Q5BQ5nO1S60Q5dfRQ5~g02Kd!sC%!#8/-p!z8/!#8<S!#5z'!#4#M!#3m'!~y+!~q+!}V+!|5/3L!#9S9!|'$j!|'P61!|'&m!w_$MPS62Q5dO1fe!|58mO1O2S63!#Bm$!sE&g02O1S64Q!st$O2Q63O3!sf%0Q62!s^'1O2O:O7!$/J$Q5Af{Q60g02PT!t@$S65O3!wz$R6Q1Nf|!w]0q!uj/!wjT!w]~!w],J!y%9!w]%k!w]Q6!w]&nO1Q5dff!wS8n!wS%7!wS0Q64Q!se$O2Q67!wN3n!|-&5~O;!$63$Q5Af|Q5EQ65O3Q1Tg02S_!sh%Q5dO3O4!~d'\!$<B$Q65O2S68O1S69!tI&EQ69Q1vO3Q!#s^$3`Q3ef6!#pa-3hQ3if8O4!s0$kQ3lQ3mQ3nQ3oQ3pQ3qQ3rQ3jQ!t#%:!~E&69O2S6;Q3tQ3vQ3zQ3{Q3~Q41Q42Q43Q44Q45Q46Q47p-!#rf$jQ!#jI-Q!#j9$!vG$<Q!#i{%Q4>!#f,8!#gKV!#fR$WO2S6=!#fP0!s@%SO2S6>O3S6?O!#fP$g02UCS6@!s|7f3O6O7!#i2&!tIA!t>/6?!t>&4lO2S6AO3S6B!t>&O8Q4UQ4V!#fp$!#fd$!#f[$!#fS&m4__p!#fa$m!vf&!#6h+Of0!u<&CO2f1!#6v%WQ1O!#f<$1SO2!tE&D!#f95mf0!#7O+!#@i-!#]t,!#7W$p,1qfAO!#eH$_!#f>$!#f2$!#e~$!#er$!#ef$!#eZ&n5cstr!sY%n!s+$!#iO$g!s+$!#g=$i!s+$j!s+$!#v\&5nO2!zk07!zk59!zkA6:Q!zXI!zU7!zKF!#nY@g02UgS6Eg02VNS6F!zJ,2CO2S6GQ12Q3|!$@n%4N!ykK!ye&BQ4SO3S6HQ4FQ!t+%6GQ1:O3S6I!ynJ!t[$9f0Q40!#=C'6D!#lf$!#uG1]!#lN&3QHIO!#jq$!xpH!s+$!xgMOQ5n!#q7$6J!tR$Q5xg02W1S6K!#4x%5nQ3RO3S6LO1S6MQ4rQ1}Q3PQ!#oS%!#Hk1!#Hq-3!s+1!sM/YO1S6N!{U%S6O!#G45!s$+S6P!#uf9!s%2<Q!#IZ?6QO4O2S6RQ1BQ1}O1g02XPS6S!#F`$Q10Q2>!v4,!$'$%2Q6P!wt%6Q!|4$S6TO2i2o1n!xD$o!|D0:!|D5<!|Dj!#7v&EQ1^Q48g02XnS6Ug02YZS6VQ1Eg02ZCS6W!sJ$cO2S6XQ!s?$Q!s:&aQ1b!#;j$Y!s9'bO2S6Z!#<S$[g02ZlS6\!#=2$48O1O3S6]!#92+!}[b!#zy=!x?:1<Q5!%'FCS6^O2S6_Q4FQ4H!~<4!txW!~E$!#yy%EQ4MO3S6`!t$2g02[XS6a!sn8!#:l94O6S6b!vEG6QO2Q4FQ!#:T+7O8!#3hB!#y}$!#:V/1E!zz$^!#:G%f2Q4WO2Q2>f4!{;&!#:V$2!#:V-c!#yk/!#yq1!#:d-6J!|,$!$Op,3GLO!#z0$5!th$!#4dr!$Wn%2\<Q1XO1O2g02]Y!s2%6!}w0!#Ab$d!}v%6TO2S6eeQ6KQ6eO1S6feQ6fg02_=S6g!sV%p,1qg02`fS6hQ4rQ!#OR%S6i!s4&1PQ2;O1S6jO2S6k!xx$EO1!s-+6RO5S6lf4f3g02bFS6mQ6L!$Kv&EQ6d!#QV&6jO2O3S6nQ25Q3x!s+&6eO2S6oO2S6pO2f2Q6mQ6nQ6pQ5m!sf$JQ1OQ3R!#7Y%q!#RL,3Q!s;$O2S6rQ!#Rz%!s%%Of0!sA$i2p1t!y2$pS6s!#7~$f2O6Q!#Ru$6rQ6qQ!#Rp%!st%3O4S6tO6Q6m!tl$oQ5~!s2'eQ5~f0!#b;&g02baS6u!sc$5nQ6dQ6lO4eO7g02d@S6v!w$,!s@$g02ecS6wQ!#zc$E!sE$5!$W?$!$]6-Q1vf6f5f4fCQ!#7P$35!#7P-!sX&!#7R&5n!#7R%J!s?$O2S6x!#cV%og02gYS6y!sb4Q35O1S6zO2S6{!#82%|Q6x!$QG$!sQ/_O2S6}!sI&~!sI$g02hDQ!sV$Q!s9$Q3a!}-,1Ef!$4P$=!s4%!#7L$hlS70Q1w!$=B$S71O!#EB$!$=@%Q6{Q6}Q3c!x3-!x<,!sz0!s19O!sS&3X!t>%iJ!tI+imQ1O!$>b%!#fh&F!v>%!$]W%!u_$XQ1E!v`&Q6zQ3_g02jQ!$>Y-!$>Q&!tP90!#M;'!w_%!s>&35Q3_Q3dO<OBQ5n!zB$!sN$5nO2O<Q70Q6x!~#$!#<C-<!#<C4>!#<CtEQ!#;0-9Q1EQ!$8D%f!s632!#M\%3O2S72!#nD$!#;^^!#M8$DQ1EQ2JO2S73Q!$4~'E!#:ng!$8{$!%Jb%2S74Q4FQ7!#G03!#:kP5O6!uOH!s+-74Q6>O3Q6AO3S75!u]5!#;+Li2q4__x3!s4$q!s+$!#;:-!}5%Of2Q1vO2f!#H@$f2f3!#;C$!#O4$O!#;C%3!#;C,76!#6\$77f2!#;MCq!#;S'6~!$f`%1q!|W&3H!s+%APO6!u5$!#;QqO4Q33Q!$lY-!#;G,!}~&]!#5j&6xO2eO<!$dr$Q5A!#6s$60Q65O3!#6u4O4Q!#7B'F!#7B&!$y:/Q1vf7f6f5fH!}c0=!}c5?!}cw!s%&^Q48Q6U!#Ff0eO2S78!s:1dO2S79Q6[O3O3Q!#Fb0!~U3!s+%!~A$4O2S7:f2!~Z'O4!~l,!sG$5O2S7;f3!sG,!~lcHg02k6!}j'=O2S7<!~ch!#Z#&7<!}'&!$BZ$!t0$=!t0g!#HQ%!u/%!v7$>!s}g7>!#H\+74Q!$Er$!#4gG!v-I4H!v-%75!s}'!#5G97O6S7?!#4Q$!#H[Oqi2r4__x4!s4$ri2s4__x5!s4$s!#4i6!s%$2?Q1Ef1f4!$nV%Of1f5O2Q!$m>&6^!s5$1wf6Q2if5Q4LO2!#@C,f4!z\%@!#5<%6!#5<+O2f9!#513!#5=Br!s+$s!#Iv0p,1AO2S7AQ3g!#I}'Q3fp,1Af<p,2HA!#J3-:!v@$!#J3s!#5L'1A!$Uw$5nO2Q7A!#5K4F!#5K+!%/:1g02k]S7B!#5M%G!$v;Dp!$;o$O!$v>1S7C!#61$Q1v!%~'$fl!#5z/>!#5z4@!#5zt!#fw2!#TkaH!#?u8!#>q:b!#>YR4H!#>Y-D!#_V$7E!#>\3!#R`V71Q2>f!|T&Q6c!#=x%F!$M;$!#RA@!x`$AP!sY&G!yp$!#=|%AP!#=v%!$L1$!{<}2APQ3\Q1g!#LS4APO2!{L%!#n}&!z{$!#=q,APQ7CO4Q!{@+!$~r$!#qC'qft!#qC-S7H!z|,!&-'$!#]z0?!z|5A!#g@~!#g@+!#84]!#nC1nO2O3S7I!#;J&9!$I$$!#Ye,!#;0A!{t$7!#fx'7!#fxE!#WA&!#T?$nO2S7J!tH$!zR$C!#ET%K!#gA'7K!z2&LQ7J!zf&!#g@'O!$Rv$!z1{Q1o!z/$q!z/2Q1o!z,7H!z,'Q1oQ7H!z'/IQ1]!#xH/v!z'1M!z',!&52$q!z'0@!z'5B!z'~!z'x\!z'%NQ6A!y{WN!y{]\O2S7O!yp$Q!yp'7LQ7O!ye~!ye9]Q5C!y`2]!y`7I!y`,]Q7MO4g02mMS7P!ye&J!#KS'qQ6lQ5gQ2Wf5fCQ3Z!#}X,!sP%!sp'!sK$O4Q!sk+K!sk16P!$$V,!zX,Qf6fE!s~5K!s~+6PQ7Q!{R/LQ2N!$%u,!%t',!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!$'NFS7R!~F,=f<f;fV!~F0C!~F5E!~F~!~Fw2M!~F%S!#oO+2LO1S7T!#9SXS!~V\2MO2S7UQ7T!~V2U!~V~!~V82NQ3\Q1pO1S7V!~^12N!~^7L!|l+2NQ7R!~^$o9!$dK%!%{?73SFRp!%%T+!y|$fsf=Q6S!wL$v!s+$!t\$5n!#eF$!$r~$i2t1z!va$tf<Q69f>O6!s[0!u<%7W!%w9%!#Bk'Fp!#{<22!$pU,S7XO2S7Y!#cZ$!#d$$t!{R0DO4S7Z!{U3FO4S7[!#I{j!#P]3!#Xw0!#Xl'79!#Xu&XQ!#xV%7\!#Xo'!#YT7fO2!sl-Y!#YF5!#YH:!#dm'7:O4f1Q72!#XzbE!#Vo,YO2S7]!#VoI!~T;!$4`8!#Uf96!#d/I!$u=&7X!#3$$^!#Yt+!$KbA!$%r66NO1S7!$O4'S7`O!#{_:7aO2!#3L,P!#5@Z7]!#f$+!#|O'7?!s|$!#[wd74!#[lg4Q4FQ!#}<3!#8-W!#7$$!ua+S7!#R+A!x@%!#}A1!#[hP!#[`$!#Qo$i2u4__p!#3B$u!~+7wf0!#i@%Q25!#iC&f2!yx$Q!xd$!%GL'Of4!#iy$2O2f6!s@$!#\&$4!#\&$5Q2if3!#\&2!#9B%4!#j7-!#S=$!#\b%Q1Of5!t>&!#~m6!#\;H!%>e$u!#Sp$7Y!#sy&1w!|#7!$S37<Q!$2\@!#7c%!%Si&lo!#9=&q!#Tj$p,5SEP_F!#];~!#];$!#9X?1B!#9W+!#;$%O2S7d!#9<0!#9+$!#8t}!#8w,7\!#8S7!#90/!#8KN!s+$7;f4!#ji,!#ju0!#8]p6O2S7e!#8]w7?!#8EI74O3S7fQ4FQ!#j%'!#7/`e!#7/5!#:<98O6!#7Gc!#kA$!#6SK!#5~Cf!#5~7!#5|W!#jV&!#5z;!#5}%4!#5}'6!#5}&f3O2f4!#5{05!#5{+!%W9$!#5q&2!#5q077!#67%Q7@Q76!#5P;!#j_C!#5P/d!#5P,6Q!~m%!#4a/BS!~v%!#4e1B!#4_~!#4_$O?!#H9%!#Hp%M!#b9'!$xF$Q5xQ6MQ!$5Z-Q6hQ6iQ!$5752qQ1}O1O5S7gf?f>Q!$57'!$4x13xO2S7hO2S7iO2f0!$4x%7i!$4x+6qQ!$4Y-!$4A'0O6Q!$3|,7h!$3|+3xQ5~Q5~!$3}&Q!$3x/7gO4eO7Q!$3s/7gO4g0315Q1^!$F7-!#oR'O4!s@5APQ7G!s?7FpQ7Y!s?61BQ7dO4Q1j!v>%!#S='j!%dX$+01P!#SG+Af@f?fb!#Js/G!#SG4I!#mj~!#mjJO!#BgC!%>HZQ7D!#SUG!#mZ%H!#6~+6b!#m_Z4X!#3R$!%<8$6c!~h&F!$+Y$f3!#mc?!s`'!y7%!#Ri,7G!#3g&!sF'Fp!sF0Y!sF21B!sE0dO2O2g032bO!$-1$!%=10!#n\wg033?Q7jQ!$Og$3eO;Q2GQ!zo&!#32%P!#32&O3g034a!&:5&p+01Q!sB%f_O6!&:O,!s_&Q!s_06H!#_G%R!&,f&!{r,CfBfAfXO;!&-1$!sf&R!#of,!&-?&!s@%S!#b?+DQ3XQ1Df0!$_\%Df!tM'T!tM,Q3M!%=x1!%VW;7`O1S7kO2S7lO2S7m!%VC$7nQ3UQ!%V603WQ7l!%V$1Q3YQ3Z!~30L!~35N!~3A!#^NJ!~&b!}k]!#Rq2k!#Rq$o!~%H!#A;%o!#A;+!%Hd-!~/G!}~-!%G5-!w|%!#[''Q7p!$YM$!%F}:Q4!t&%!|cM!$73B:Q!%D~>!yZ$!zM$!%Dy,Q!%DtQ!{e$!|l$!}R$p!%|u'!#=m$!%E-+!s6$!%E1C!&\g+p+01V!%bB$S!%E7-!s>$!%E:%!s:$l!%-s<!%-'5p+01YO!%8y2bO2S7q!s;2hO2S7r!sf6_!%8/&7sO!%2=Ap+01RO2S7t!sZ+u!so,fO2S7v!t06]!sT+w!%2n0jO2S7x!uVB`!sd+yQ!%?f4!tf+NO2S7zO2S7{!%1t&4!%3Z/!wy'!%3]Gp+01TO!%1s-!t]'dO2S7!%@@6[!tv+!%2/%S7~!%@CJ!%>,&S80!%4@5!uZ+PO2S81!sR+2!%4P2!su'eO2S83!t66\!sb+!tp%85!%4{L!xk&!v1+S86!t#,gO2S8!%@+6^!sT+!%@+/iO2S89!tB>p!%F$$O2S8:!sg&;!se,cO2S8<!t=6Z!t=+=O4S8>!wP%p+01XQ5@p+01WQ2rf2!%<h&Q!%LT;!#YP-3!#YS9!sJ'2L!#YD+S8?!#YW2S8@!s95AQ!%Lu$8AO2O3S8Bg0383Q4jQ2A!%L]%3E!%L]&uQ!si$!sO$C!%M921uQ!tB$!%M$%4kQ7T!%Lp%!#pg$S8DO5S8EQ4oQ2^!vT&!z[/!xu5!xJ'!wS,LO2S8FO2Q!x7$89Q!v{1!%1B4!%D++S8GO2S8H!wE5O7S8IQ3XQ!%CB'8BO2S8!%CB'Q!%C=$5@O2Q8JO3dQ!%C2&Q5MQ8B!%C,-!%Bm4!ui$O4O2S8K!sx&PQ5R!s^%8KO3dg038_!%Bh-2!%<q&`Q!%B^'8DO3O3S8LQ1gQ1Ig03:MQ1:g03;6!s-&Tf0O1O4i2v2b!#S}$vQ8F!}N$XQ!%BV,Q5[g03<T!w~$;Q8Cf0!}57!wP/=Q8<!#42$89Q7yO4S8M!#7MDS!}^-NQ87!w}$!}8/kO2S8O!t910Q4{Q8;!#697N!#69$S8P!tH>!#6<,U!#6<-83Q84O4S8QO4S8RO4S8S!#5rA!#:_%S8T!#5h>QO2S8U!u`+V!#5h17vQ!#9j$S8W!#5@PS!#5@/XQ7rQ7sO4Q!#:M'82Q7|Q7}O4S8Y!#S4%5p+01Y!yX&5@Q5\!#UZ$XQ2rO5S8Zf3!%CC38IO2S8[g03=DQ1Nf2!%,[-p+01K!$#6-+01J!s62I!s6+!%=-,p+0!&=F$!s?%!%,c~!%,c%8FO1S8\!tP0F!t,,`Q1ip!%VW%!%,lKQ1pQ8FQ8LfH!%,e48\!wg$5lQ8LQ7lQ!$~,$!#|2$m!wh$L!zS+!s@$TO2S8]O2S8^Q7m!sK65p!#6/$2Q8^Q!%;$'8DO3Q!%:{$!sD$6!#YG&;Q5tQ8]!%:n0!sg%S8_!$fr%8_Q8]Q!%:d+7TO3O4O6O6S8`Q!%:\%7kQ1SQ1p!$`9%7k!%:\%:Q5{Q8[!%:W$3?2!%:W18L!tS$|Q8ZO1i2w1v!yp$wQ!%:I'8LQ7mQ1gQ8`f0O6!sU$~!sK%!#k-%;g03@`Q8Hg03BIg03BiS8aQ12Q4JO1S8bQ4eQ8b!#8$&<!#;J5!&we4S8cO1S8dQ4hQ8bQ8d!#9|$eO!&:d$ZO1O2S8fO2S8gQ1;Q2?Q1;f0!#9;51!#x,6!'ID+!tE3hO2S8iO3i2x1b!u^$xS8j!u_%!xV,8fQ8!#VN$8j!w9$;Q8iO2!sG0!%A4$8H!~e%S8kg03CQQ8GQ8f!xs$!u&$Q8kQ8iO3e!s5'g!s5&!~a%8HQ5TQ1@!#8s$EBQ1@Q8b!yk$eQ1VQ4k!%W}$5O3O3S8lg03EjQ8HQ8e!t2/lQ8iQ1;e!#LJd!s'$Rp!#LO5!#LJ1N!#LJCo!#LJ/W!#LJ$T!#LJ-S8m!sA$!#LM/S8n!#6?&!#8P,!#7D48X!#892M!wx$!#7'&!#6r$S8o!#?g$YQ!#?E$XQ2rf3!#Cd;!yg2!s818!%Lu,S8!'A73S8q!#C9&q!{6%rg03GS!%hj&uQ1lO1S8s!#Bu,p!#Bu%8eO2S8t!#B_/!ud0!#=h,8N!up&8iO2S8u!#=P%S8vQ8OQ8R!%X%$8oO4S8w!ur%!|F3!#B^$>O1S8x!u7+2S8y!vA5O7!#B]0rO2S8z!#B]18HO2Q8z!#B]3r!#B]At!#B]'{!#B]/rO1Q8{!#B]$H?S8!&3q$;!#;X%!v@8!s+/7}Q7|!#??$7xQ80O4S8}!#AIDTO2S8!%cU'90!sF%f0O2S91!yo$!#AV-lO2S9!#P808TQ4{Q82!#AV7O!w%$93O2S94!tX>!#AY,VO2O2S95!#A\&!#@<%S96O!%]WD!#DC&50Q7u!#A,1!#Cu'S97!#A,P!#:\$98!ta+{!#EI$99Q!#D['8V!#CV&!t1%:!}9%ZQ!yv%YQ2rf4!&Di,!#@~$p!#4v$f0O5Q5~!#4w/8nQ!{0'!za7!#Nb9!#NG6!s23!#Nz1!s>2!s2$3DO1S9!'CM1S9!%Ul,S9=!sD1O1S9>!s95?!~}&9?!~}$9@g03IfS9Ag03JRS9B!#30,QO1!#3,+!ss$!%u<+!#3H-!tI$!#O?+1uQ9<O1S9C!#OG%9C!t:%DO4S9E!#3f5!#3<$!xoD3?O2S9!%pJ'9G!#J$'8PQ8Q!zN'!#6m+!#=A4!#3q/9H!#3qC9@O2S9I!#3q2yO2Q9I!#3q29@!#3q@9!#OP'9J!#3q-!s^$9JO3dQ!#3lF!#3M-90Q8u!~u&S9KQ!~k2!ve+91!|9%!~y'94Q!}w,!|',!v0%!|';g03K>S9LQ9BQ8i!#Q1+9!#Q1$9MQ9F!#F0%9M!#F0,!#@4$iO2Q1P!{@'!{C-!{>5NO2!#@x/hQ!s9%g03KfS9OQ8i!yn$!#Fs%!sF'6!}l%!#D`&MPS9PQ5WQ8aQ4k!z[&!#WU$!s/$!zS%QO2S9RO2Q!#Ci,3FO!$yF$xS9S!#Bw&X!sH+Q9Pf0Q!s[$!sP,!#CF21W!sH$O2Q9S!#CF%3F!uL/!v5%1XO2!sO&S9TQ5r!s_+!#B8&9T!t4$!#CD&9PQ1X!tK,eQ5Wg03O8O6Q!w`%5W!w`-Q!w`%UQ9OQ5W!vS$QO3!t&,UQ3F!#C<hUp!#he&!#CA2!#C<1O!&X4C0!#C</X!#C<$U!#h`2X!#C909V!{Z0!{r5!#35%!{d0S9W!{gE!#8%B3!{:4!s%1!&;c&S9XO!#763Y!s95Z!#7I&Z!z`%[Q9AQ!#7?-2K!#7?/Y!#7?/!&,U+uQ!t?$2O3Q9QO4S9\!#6y/!uq%!s2&!#<p,!#<41!#7#$3FO2S9]!#<?'O4S9^!vQ%!#C^5!v3'2n!uR3_O2S9`!#3k6!#6u0[O2S9a!#6u19HO2Q9a!#6u3[!#6uA\!#6u'b!#6u/[O1Q9b!#6uJ!s+/84Q83!#[|%OQ8T!#nRFU!#\X,uQ7y!#CP0mO!zl8V!#CM7P!#m8NWO!#]z-!#BS&O4S9c!#]tB|!#CD'8N!#]K2r!#9l'd!#CDP!#_Z0:!#GA$9e!}e,7uQ91!#^Q%O!#f:%[Q!yL%ZQ2rf5!#C>59UQ3F!#C>69VQ!zh'!z77!#N<6<!~2-3!s%R<Q!$NQ,9!%PV>9g!s95h!~Y'h!~Y%ig03P[!~87g!~S-2Q9;O1S9j!s@$fO1S9kQ4hQ9jQ9!#}-$9lO2S9m!~^&!v-'3!#>+7S9n!}B1iO2S9o!}B3`O2Q9o!}B4i!}BBm!}B+p!}B0iO1Q9p!#N+$QGQ!}A5!zl/!z1/!yP3]!yP3f0!yO>X!#XS%9`Q5TQ9j!s2$lO3O3Q3Hg03RnQ9_Q3G!vj$l!#^9%3GO2O5O4Q5~g03TT!z'1ng03V:!#:y&RNGQ1EQ!#Vd+Q9n!&`:+l!&B<093p+01kp+01j!&kh%7zQ8ip+01!|J$fQ3Fp+01dp+01cQ9FQ98Q8~Q2kQ95Q8Up+01aQ7tQ81p+01!{V$!t7$!x`$]p+01\!v3$OOp!xq@qQ3!wE$9n!wl%!s1$Q9qO3efN!u0$!tx-!to/!tl,!tZ$!tTA!tR$!tO$f!wr$Wp+01Vp!#?4&!$$x+!#[T@3?p!$a/'p!&EQ&!&EL86m!&xZ%!'-=%!$4Y+f4O3S9r!s;$!'G^+!s;$sQ!'-g'4!$bn&S9tQ!'?m'4!$3e+S9uQ!'9}'4!%,33S9v!sE0!%;w4S9w!t=/!$ms%S9x!s9+!$o-%S9yO2S9zO2S9{O2S9|O2S9}O2S9~O2S:0O2fKQ6mQ9rQ:0f7!s1$sQ9~f6!s1$tQ9}f;!s1$uQ9|f5!s1$vQ9{fA!s1$wQ9zfB!s1$xQ9yf<f=!|g'!s$'!'%i~!'%iZ4OJefJf>f?f:f@!$6F/OO4S:1!$6I2QO4S:2!$6Lf!%h[p!%nF%!%-s&S:3!$6v':3!%gKF38Q1w!&Vb$2S:4!$4m-!#5k$bp!&C_$!$4rp!'46&Q1DQ37g03X8f1Q1bQ1bf0Q6yg03Z1S:5g03ZK!s>%O2S:6Q1h!$6w'1W!%rZ$:7Q1u!&N4$:8O2S:9!&fb+:5Q3\Q1wg03ZbQ:6Q:7Q!&hL83[D!&hL,Og03[d!tG$W!#7x%!t:%:!s:&::OBQ1hQ:8!sE&:8O2O<!ya0Q!$=%4S!$=%e!$<{2!$Xe$!y],!$;\D6=Q6=!%Bw-!u3$!$<D&!yI9Q:9f0!xsqO4O5i2y3MI!&VN$!&mZ$1Q4\!zX$:O2Q!}@%!}0f!vS_!|s&!%1u$?O2S:;!vKC!|b$!sS$!vSs!v1~!v1N!y^%:;!y^$S:<Q4FQ!%IO+!v4?OQ3?!|Z&=Q3=!v?v!t4+!&%m%E!#>C&O2O1S:>O2S:?!tI$e!sR,26!sO0S:@O2S:A!sM&!zE~!zES6G!w+C3w!vqw:!&\q$!vQ$:@!s2&!v6~!v6M:;Q4FQ!}JH3?!}J~!}J~!}JH!}<%!#4U%@!#7wD1wQ:=!sP$!yFx?!t%$!yF%A!s2&!vFl!$QMZ!$QB8:3!$QEG!$[]+S:B!#BF+B!$P]O25!#BR$f0!%J0$Q25Q:4!%kh$!%a;0!$PP'f0Q3gp!#MF&E!&0tN!wtH!&36&p!#wq$S:CQ1w!s3$!'%#$2e!ts$!s<,!'B$$!x=q!#G>T!x:\6!%6E'<!%%&,S:D!xB,D!&0/G!x9$29f0!'Dn,:4Q29f1!s8&!#Gv4!'Zf$!#Gvr!wQ~!wQ~E!#4_+2g!wQ0E!wQ,E!wQCS:F!|g1!ss%!|h/!s8&!wT/S:G!wW%^p!&gb$!wWr!|c/QO2!|J&Q!'Ie%!|Jm:FQ!u@'ap!&oU$!u@~T!u@+T!u@'fs!~f~!~f~!~f$!&;e+@!%fh'!${N-!t&`!%Ta+!#3TRE!#3T2!&Rs$!#3T4[p!&s%$!xaqOnO:O5ODODi2z3sfE!s=$zODOD!s0'i2{3sfA!s5${i2|4Heqm!s4$|i2}2m!%Cs$}i2~2ST!s2$~i302WMpB2130i312MU!s2$1i323dSC!s3$2i333dH!tz$33i342HS!s2$4i354FRh!tv$35i364SSP!t4$36i374SSP!u|$37i383DIG!s3$8i393PA!u,$39i3:3AP!t8%:i3;2BY!s2$;i3<3VA!uD$3<!tW'=4dHPQ!s4$=i3>9diet_hull!s9$>!tq'?5Hl_st!s5$?i3@5Ha!s5'@i3A5Hn!s5'Ai3B2CH!s2$Bi3C2MI!s2$Ci3D2HB!s2$!w%'{O8i3E2NX!s<$E!'+1Pt!'q%+!#|G,fn!$@ZCP!'+1+wO2ft!'+1/w!'Iy/M!''{9oO!'Iy%!#e=$!''x+!'ItAp!'I2+!&mJ%t!#ra$d!''k3v!s?$!'IF%Q3JQ5jp!'oR3OOfzQ2pfyQ2rfx!#lC,7S:HeQ:Hei3F2L!zB%Fi3G3LZ!wI%GpB013!un$36!&->$n200100001012!s/$00i3H1H!sK$!s+%<!sQ=!sL-;!sLG2~!sL+1!sr>5!sLH0!sLH1!sLHC!sL=i3I3FI'!v`$Ii3J2Hu!sY$Ji3K2XP!s2$Ki3L2Hc!s2$Li3M2Hw!s2$Mi3N3Hfl!s3$Ni3O3Hi4!s3$Oi3P3FOK!s3$Pi3Q3FRM!s3$Qi3R3FPC!s3$Ri3S3A!sM&Si3T2Hk!s2$T!s+$:!s+$!sx%9!s+$8i3U3LOW!s3$Ui3V2FI!s2$Vi3W2_!}Z%!sD$2!$12$!%vM$!%vE$6!s+$7i3X2p!u&%!&5d$8!s+$!t/$2:i3Y1!ux%Y!s7$>!s+$?!s+$@!s+$A!s+$B!s+$!#sp$!uC$2D!s+$E!s+$!&5F$!zP$2!y1%!tu$2J!s+$!uf$2L!s+$!v4$2N!s+$Oi3Z3x1!{%%Z!s9$!wG$2Qi3[3x1!v$%[!s9$R!s+$S!s+$Ti3\3x1!x`%!#:9$U!s+$V!s+$Wi3]2H!xx%]i3^4fue!uv%^g03\G!#3[%!+~~~!+~~~!+~~NOXeo").
Qed.
End PrintfCore.
End CANSEC1.
