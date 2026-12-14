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
Ltac2 kr_t_F_printf_core_cvu () := KReplay.lz_vm "#%&hI47Corelib4Init9Datatypes3nat00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5BothWDF_printf_core_common6S_HEADI45stdpp9bitvector;definitions2bv00K!u6+7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!w?<6option00I!uQ=Z!sD/!sf24list00I9!x$x6C!wg$<P!wz%model4parg!t`?bool!yb~!ybA7ctx_all!tm=uni!{Q~!{QB4finvC!wsy3Lib4Step8rw_cells!u[~!u[&4BImg5bsegsC56Stdlib6ZArith6BinInt1Z3add!}o>Z03!wS~!wS?8lo!vF&!#4$?7Z_to_bv!u:@1K!}XA2I!xc}5Cells4cell00K!t6~!t6-5K!#9A?2!sEA!vLC1!u<~!u</1!zs=mul!x_@2!sa<2le!{7~!{7&>!{7+iface7args_okC!u%+5Lists7ListDef5skipn!u%<6to_natI!sd:6Forall!#8C>prod!#6T~!#6T&!un2;fpcall_stmtC!#;J~!#;J08fp_ca!#6`~!#6`'!#4h73sfx!#9<}2FP4frm!#;k~!#;k>3Fok!z$25Logic3and00!uoz4Spec6Prelim7zlength!~B>!z,~mmon5FmtFp7INT_MAX!v+82or!}H4!s@&eq!#GR-!#C#72!sFB!#5q=pow!z;~3Mem7mem_!#A`~ib5Frame5munch!{N~!{N?1W!uV~!uV&wmono!#B>~!#B>>hi!#B>%!u]~!u]$3stk!zQ~3Mem8bytes_a!#9]~mon<F_fmt_fp_lib2zb!x%~!x%&9F_pop_arg7va_area!tB~!tB&:F_syscalls7got_ssp!tC~!tC59ssp_guard!tE~!tE&6MonadF6implAM!#:[~5!t8$5mbind!#AC~!#AC2conv_in!#B_~!#B_2:dec_digits!tD~!tD3;!#5:%loop!#V?~!#V?>POST!#5A}6MState2MS!#7[~!#7[$mkR!#?K<b2z!sC=sub!#@M;!#_8&2!y/~mon8PropExec7seg_rom!y#~!y#?9zb_!#F'%!v0<!sF&!#;g}Arr;u64s_!t9~!t9,4u64s!ue23Nat3mul!#7w~!#7w/?!#7w$_from_evtK!#SCA!zN{4LibA5ExecF6acc_inK!#TT@1!tW~A5StepF=rng_acc_litZ'K!#Kj:1C4!~@&9micromega;ZifyClasses7rew_iff!#W^<of_nat!smB5mkrelC!tT77iff_sym!t034Znat5Nat2Z7inj!tS$!t3A6mkapp!#[\+5!sn$8PeanoNa!z],!t7B!sIA9is_nonneg!v1<>pow_po!sN'!#P-74True00!sj<:pow!sf+!ul4:ZM!uw,!s_$!yZ$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!vZ8!st13Op2!wG8!sp24!sIE!#f8=unit!uuH5!t5E3!wK<8B!sm&!sH6!zX-CZ!sT$Checker_sound!sXA=!sX0C!z0<4f!xs$!#8;@!#6b~!#6b%<sf_evtF_stepI!#zO9?!s<2>Riscv!sE+=machine_state00K!#|qC1!#p:@D!#p:%_obligation_1K!#|<?5Instr5instr07!sRHmsize04K!#}<G4tree02!sSO1!#E3C1C!w7Y<write_to_mem!#WX~Mem2wa!ttK6BvBase=!x+$le_bytes!uYZ:fetch_word!shZ8is_ecallI!yOM0!$'9ADecodeC:d!s-$_any!wD~8!}W$ast@sf_inst!#na$ore!|LA6bv_add!$,TH4sext!svA;bv_unsigne!s{B3Sem2w0K!wwY>!#3M&result01I!t;D4core00K!sOJ1!wt~!wt+Asf!wl%8_direct0!tD~!tD+=sf_addr_ztobv!#E|78eq_trans!#R1~!#R1,9b_add!yv$!uw}4StepD!z]'_!#9/&!{f$!#Hx6f_equa!#I=86eq!#I<6!#FO'9add_assoc!x@~!x@+6!x@$!zq~!zq,7sf_refl!#?U~!#?U$Beff_fp!|/%_intro!}sE3eff!#AB~!#AB&;sf_acc_convK!#L`<1!{5~!{5$>!$68&_bou!#e[{3!$-D':!t;%size!}`~!}`%!#w9%!xo&c!#>a$!tC~StepA!vn+!tD%ok!vq~!vq%5c!vl~!t5,7cell!#sT|!t7,6!wp~!wp-!{`,writ!v^~!v^&8!v^$upd!#P~E3!#S#H!#QME7!uN~3Tac5dfact!#>B;ind_rK!#Q|?!#Z0/!#UpD5Psatz06!sOK2!tLN!#UaF6!vo~3Mem3le8!t1~3Mem:!#ii$_!t8~!y4&?!#6y%tx!#<n%!t=~Tac4ib!#]f$!zL63and!#<=~!{t%ib!#8@~!t3%9!vs+!t7~9StoreFastF!$+u&!#5~$_other_n!#h'A;!#j#%_rev!sQB8or_morph!#3L8!sk%fl!slB3inj!sI68ZifyInst7Inj_Z_Z!#k@Dapp!#6}H1!wF~!wF,@!#:F'frame_n!yu~3TacB!t>2lit!#xw~!#xw=:sink!#W+%!w0~!w0+=munch!{M&n!#nF75False0!#Sm~!$#Q$6inside!t6~!t6%;wmono!#A9~!w'2;stk!w%'!#e=M!#<e~!#QR'?!#^;,load!#]B@:bv_extract!$S>=N!#ePL!#cZ%@!#cU&_to!#bs?!#_D09bvmap_set!vI~!vI0load!#\g&!tBz!#S8,A!#T}%load!#?4$!tBz!$/U3v_auipc!#}j<shiftl!yDA9bv_!#c^%!we}4!vH$!#]86_r!tmEconc!$Ct~!vt1b!vt%!~bN2!{?~!{?+8sf_congT!tgN8!sRHaluop!~l=!#\r+5alu64!wN~!wN/8alu_addi!t>~!t>/6v!t<~!x9$!$=g%6w0_lit!x5N3!yv~!yv4!#eC~!#eC/btg!#7D~!$7/%9evtF_done!#D[~!#D[=<!$:;%eq_m!$c'~!$c'>7pfx_sub!#Di2Peano2le00!$=Y6add!$5W=6inj_le!$6d?!shA7inj_add!v3~!v3?6S_CV_U".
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

  Hypothesis HS_FMTU : S_FMTU.

  (* [comment removed for export] *)
  Lemma L_CV_U : S_CV_U.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_cvu ()) [] "#,%Lp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10g000Op,2Stp,2Fpp,1Bp,2BSp,2RBp,4SINKp,5TOPOKp,3OUTp,5OUTFPp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tf0OYg002MS11g0030S12g003NS13Q!s%1g0043S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Ug004XQ!tM$5DS1<!tD$!t<&=O1S1>Q1;O2S1?Q11Q12Q!tC%@O1S1A!sf%5iS1B!sD'6!sa%CO1pB1!xL$D!xG$g006KS1EQ!s%$g006iS1Fg007IS1GO1Q!sA-9;S1H!s4$!u#5FQ1CO1S1IQ!s%$g009[!y=&!xx~!xx|OPS1Jg00;ZS1Kg00<:S1L!{k4!u;'!u1m!u#PfDOJg00>6S1Mg00?_S1NfEg00ALS1Op,1qg00AiS1P!z{2Q1<!y$$S1QO1!s$,S1RO2S1Sg00BGS1T!t@&!|--:f9f8f7f6g00DGS1UQ1:g00DmS1VO2S1WQ!s9$f;O2f5f4O<O4Q1MQ1NfFQ!t`%Q!t[0<!s21!{F&XO1S1YO1S1Z!tg'[O1S1\O1S1]O2S1^g00EKS1_g00EkS1`g00GSS1ag00I;S1bQ!s%gg00IZS1c!tQ%dO1S1eO1S1fO1S1g!ti'hO1S1i!vf/!s$5S1jf4O2g00J9S1kQ1`O1O3S1l!v>+G!v>8!v5%<Q!~Q%mO1S1n!s|/oO2S1pQ1_Q1`Q1a!uZV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,jO1!s$~!s$vS1q!sKE!s$~!s$~!s$kS1rf4O2Q!#5F,sO4!#De%fHfGO2!#5S%Ip,2AP!#4u$g00JYS1t!#9@$Q1Op,2VAg00LAS1ug00L^S1v!#:]%wfFO2!s$$1!t5,O4g00M<S1xQ1VfGO2g00MXS1y!#=V2!#@#$!#<a+1q!tV$g00OQS1z!#A|$OoS1{fHO1!#<d&O3fFO:g00POS1|g00Q0S1}Q!s%,EQ1EO2S1~!s-$!s',S20g00QP!#GwK!#Gq$O8S21g00SMS22fbg00UAS23!#>S$fJO2fGO3O3g00W<S24fNO1g00X_S25p,1FfP!uw$ZZS26Q!v1%MO2Q1xfMg00[5S27Q1E!st%O2S28O2O2Q!sR+JO2S29g00\`S2:fJQ1v!#?33!s%59!xn$2;O1S2<!y062=!t4'29Q1xfJg00]<S2>!tK1N!tw%NQ!s?%g00^hS2?Q26g00_BS2@Q1H!sc$_\S2AO3Q2@Q1EfKQ1P!#?4$3!t4&!sO+`<S2BO3!t2,K!t2%K!t2&!tf-2:!sX%\S2C!um'!#@0$2D!s6$8O1S2!xG$!zD$f@Q!#DR~!#DRYUOJ!vN%a9S2GQ1NfV!uX$g00b`S2Hg00dG!u+3!{p$lo!su$O6S2I!tD$fV!vW$g00f@S2JQ1N!s=/!~&&V!#@W@!v_&KO1S2L!x|'MO1S2NO2S2Og00gg!vU&!vQm!vG&O>S2PO4!u:%igS2Q!u$$!ub$Q1S!s@'kLS2R!s@&1Ag00m4S2S!|1&1!sL'nbS2T!sc$!w4,!v#0g010VS2U!#B}&!#5%%g012KS2V!#4c0S2W!#D:'VQ2V!s[+!u3,!sT0XO4!zm'!s$%g014BS2Yp,2St!~0%RNGg0162S2Z!s<'Q1Eg017ZS2[!#45%3OUTfSfQfPfOfNfM!t3$EO1g019NS2\fMO1O:!s^%;DS2]!s^-!#4Q&fnQ!#4?'VO2fSf0O7i204cnt'pB0120O5!v/$=;!#5T7!#5O%!#O|~,1F!|I82APOJS2^g01?7S2_g01@\S2`fk!#9x&SO2S2a!tc,!x5+BAS2bfNO1O2fjfi!sV'v!#LF&<Q15O1S2!#J_$2dO1O2S2e!sN1!s%s2K!#6n6f!s;5!s$7S2gO1S2hO2S2ifhfgfffefdfcfbfa!un,^S2jQ2hfSO2O2!#OY%!vD$!vR&!xM$O2S2l!#=\,1AfU!sV-PO2f`!s2&QO2S2m!s3&OO2f_f^f]f\f[fZOOfY!vP-!#3U1!s2/!s%%\!uD/!#MC%S2o!s<+2S2pfXg01C;S2qQ1;O1S2rfWg01C]S2sQ1NO1O7O7fAQ!#6-$X!#8`%HQ!#5^&Y!~F%!#5Y,Y!~X/YQ2OQ!#3o%Q!#3j$Y!#3j/Q!#3e$Yp,1AQ!#3`1Q2T!sT$!#3[8YQ2UQ!#31,YQ2VQ!~k5!t~2Z!t~4Z!s{/Z!t~5Z!t~7Z!t~;Z!t~<Z!t~2Z!t~7Q!#4d2Q!#4_/Q!#4Z0WfUfTfSfRfQ!#4Z&Q2\fQ!#4U%Q!#4P8r!#4P+ZO2fWf0O7!#4H'ZQ2^Q2_Q2`foQ!~I5Q2bfR!~D$nfmQ2eQ2iflfkfjf!|2+!sO'!{}$W!{M-WO2S2tQ!{p3Y!sI-TO2fd!s2&UO2S2uQ2k!}%%f`f_f^OOf]Q2pf\Q2rf[Q!zb/0!xU/\!xU4]!wR/]!xU5]!xU7]!xU;]!xU<]!xU2]!xU9!tj0^!sg/^!tj5^!tj7^!tj;^!tj<^!tj2^!tj5!z?Q[fYfXfWfVfU!z?/U!z?Av!z?,^O2f[!z?0^!z?,s!z?:V!z?$rfq!z?&pfofnfm!zG'!z?0[!yt-[O2S2v!z?4]!sI-XO2fh!s2&YO2S2wQ2t!#8J-OOfaQ2pf`Q2rf_!z?3!xA,`!w>/a!xA5a!xA7a!xA;a!xA<a!xA2a!xA7!sS'b!tV5b!tV7b!tV;b!tV<b!tV2b!tV3!yoQ_!#;:&fY!yo/Y!yoAz!yo,bO2f_!yo0b!yo,w!yo:Z!yo$vfu!yo&tfsfrfq!yw'!yo0_!yL-_O2S2x!yo4a!sI-\O2f!sE&f]O2Q2v!#64-OOfeQ2pfdQ2rfc!yl2!vo%d!x&5e!x&7e!x&;e!x&<e!x&2e!x&5!tA'f!tA7f!tA;f!tA<f!tA2f!tA1!yCQc!#8l&f]!yC/]!yCA~!yC,fO2fc!yC0f!yC,{!yC:^!yC$zfy!yC&xfwfvfu!yK'!yC0c!xx-cO2S2y!yC4e!sI-`O2f!t8&faO2Q2x!#58-OOfiQ2pfhQ2rfg!#412!wm$h!wm7i!wm;i!wm<i!wm2i!wm3!t&'j!t&;j!t&<j!t&2j!t&/!xoQg!#Hh-!xo,a!xo@p+01C!xr,jO2fg!xr0j!xr+p+01@!xu:b!xu$~f}!xu&|f{fzfy!x}'!xu0g!xR-gO2S2z!xu4i!sI-dO2f!#S0%feO2Q2y!#4>-OOfmQ2pflQ2rfk!xu3!w\$l!w\;m!w\<m!w\2m!w\1!sd$n!sd<n!sd2n!sd,!x@Qk!#D~-!x@,e!x@DG!x@,nO2fk!x@0n!x@0D!x@:fO1O2!y4$p+01B!xF%p+01A!xv$f~f}!xT'!xL0k!x%-kO2S2{!xL4m!sI-hO2fx!s2&iO2Q2z!#3G-OOfqQ2pfpQ2rfo!xL3Tfp!wJ<q!wJ2q!wJ/!sK'r!sK2r!sK'!wmQo!#BT-!wm,i!wmDK!wm,rO2fo!wm0r!wm0H!wm:j!wm'Gp+01F!wm,E!xK$!x/,!x%1!wy0o!wV-oO2!wv4q!sF-lO2f|!s2&mO2Q2{!~H/OOfuQ2pftQ2rfs!#=X7t!w:2u!w:'g01EL!}Z'Q2@Q10g01GMS2|Q1C!}v/2S2}Q2|!#ht/~O3S3!sW$mS3!#ka+!so&!sT$Cg01IXS32!sD,O2S33g01K<Q1h!sK$;!sC+2S34O2S35O3S36p,7HS_FMTUp+01Op+01NO2!$1+C!s%1?Q1AQ!$06%!y`&1EQ1FQ!$0#/Q!$/z%F!y`%1!$0,4!$/z%Q1JQ1K!#h2~!#h2ZEOJ!xM&FQ1SQ!$+h69f8f7!zE'7Q1Ef;O2O2f6Q!$+c'<!$+c3GQ1^Q!$%[,HQ1pQ!#sK-IfHO!#sK&J!#sK,Q!#sF2Q1uQ1wfG!#=Y$!#s40!#lw%!sp$!#s&JQ1z!wa${fI!#rx/GO:Q1|Q20Q21Q22p+02>!~T,KO2fHO3O3Q24fOO1Q!#qY%QO2Q1D!#\]%0O2S37!#:k%1fFQ2SfGO1O4!$6w$i212m'pB1121Q1|!#4P&!#o5&!sd$8Q2:f0Q1vQ2;O1S39O2O2i221cpB0122S3:fFO3!sY&FO2!s0$OfG!wa&H!~`%!#rHF!$1;'!#_d$YO1O1S3!tD$!#rW5!s$,S3=!tE%!t@%IO2Q2D!tW&v!sz13!s+1!s>+7!sx3>!s51?!s|$!uP%J!t6&K!uP/!t,-!sb3@O!#t5,U!sm$fUQ!#us2RO2S3AQ2:fRQ!#u%+3AQ1xfRQ!#t|2V!sm%V!s?+?Q2!#tI&RQ!#tm,S!#tm8RQ!#th0S!sv%S!#th1!t_+CQ!#tV%9O1S3BO2S3CO!#E=SY!#X8$!#_Y$Q2\fS!#;-B2O!{X,\O2fY!#;-/\!#K'+n!#;'9TO1O2fmfl!#:}$Q2k!#X2/!x+&=O1S3DO1S3EO2S3FfhfgQ2!#Qf0!#_M$2w!#;&3!#Xp-VO2ffQ2tQ2u!#Gy+f`OOf_!t@1!zA5!s82[!zP1!yi1GO2S3Hf^Q2rf]!#;r-!~6%!s+~!s+T2000i233padpB1123i244digs!s4$4i254j128!s4$5i263ahi!s3$6i273plp!s3$7i282za!s2$8i293s2!sg%9i2:3pfx!s3$:i2;4PFXA!s4$;i2<6prefi!sD%<i2=1!s1%=i2>2x!t%%>i2?1!s1%?i2@1w!s1$@i2A2fl!s2$Ai2B4ar!u%&B!s+$2i2C1k!s1$Ci2D2i4!s2$Di2E2st!s2$Ei2F1m!s1$Fi2G2fc!s2$Gi2H2F!sI%Hi2I3x31!s3$Ii2J3x30!s3$Ji2K3x29!s3$Ki2L3x!vC&Li2M3x27!s3$Mi2N3x26!s3$Ni2O3x23!s3$Oi2P3x1!s@%Pi2Q3x15!s3$Qi2R3x1!sM%Ri2S3x12!s3$Si2T3x1!t]%Ti2U2x!t5%Ui2V2x!sr%Vi2W2x!sJ%Wg01KS!~`Nu!#N?+!#Fn-o!#FnCQ!~f,xO2fu!~f0x!#Fn/N!~i:p!#Fn&Mp+01L!#Fn+Kp+01Jp+01Ip+01Hp!#G:'p!#G4'!~i0u!~P-uO2S3I!~s4w!sI-rO2S3!t-$C!s8&sO2S3K!s3&qO2S3Lp!#H84f|OOf{Q2pfzQ2rfy!~G,g01MLS3MQ1}Q1;Q10O2S3Ng01MmS3O!wN%O1g01OVS3P!sI%!tn/!$Fy48O1S3!$HP'S3RO2S3SO2S3TQ1hO4S3UQ1kQ3NO1S3Vg01P6S3W!#@b'loQ2j!$'r'O2S3XQ3SQ1hQ1wp,6RG_stkg01QfS3Y!y0$wO2S3ZQ3YQ1HQ2BO2S3[g01R@S3\Q3!#:F$Eg01RgS3]Q33O1S3^!#BY$Q3]Q34O1S3_O2S3`O3S3ag01SGS3b!u`$E!#I2$O1Q3]!sp%O1!s?$0g01Sl!s9%Q3]f1!sI$f0O1!#;x%0f1f0O3g01TI!s1$2O3i2X1y!z'$X!s+$=S3cQ33Q3^!u5$EQ3^O2Q35Q3`g01TlS3d!t;%!tZ&1!$%a%UR!u0$!s%$1ug01V2!v@%Q3ZQ34Q3_!sv'_O2OBS3eO<S3ff1O4Q3aQ3\Q30!u1+Q2}O1S3g!s1$~O1S3hO3S3iQ!uy?3cQ2}Q3g!t6'gO2Q2~Q3h!s7'hO2O<S3jf3O4Q3ig01VUS3k!t0&l!#>l$!sM$S3mQ3k!wN&n!s?'!wW$oQ3k!tm&p!s?'gO2S3q!sX$!x9$r!s?'^O2S3sg01W:S3tQ2DQ2EO2S3uQ2:Q1VQ2DO2S3v!sU&2EO2!s?'FO2!#9a-S3w!sK'!sY$xg01WbS3yg01X>S3z!t&%f1O3pB0000i2Y2Ha!x@$YS3{Q3xQ3y!si'!t'/!sF$|Q!tl%!#E$%nO1S3!uY$~O2S40Q!tq+3~!tq,CQ2D!s7$S41!t|242!t?&!tg%3~!tg,!ta&43!ta0!sh0!sF$4!ta&3BO2S45!tQ-B!tQ+3C!tF36!tF1B!tF57!tF0!sh0!sF$8!{;'kg01XbS49O1Q1FQ49O1g01YNS4!$1[%YlS4;Q1Ef2O2f1g01ZJS4<!zJ$O4S4=g01ZhS4>!$2D&[FS4?g01[jS4@!s;'\US4AQ1KQ1Kg01]4S4Bg01]TS4CQ!sL&Q!sG'Q!sB$^8S4D!tP%^cS4!t{%4O2S4Fg01_FS4Gg01_mS4HQ1EQ!sG&!$<A%2S4Ig01`PS4J!s>$!#L%7!#C1&3DO1S4KO1S4L!#C-34MO2S4N!$D5$1a3S4OO7S4PQ2qQ1K!uS$aSS4Q!u=7Q!uT9Q!uO$Q4FQ!u:$b7S4R!s7$IQ!t}%3RO2O3S4SO4Q4OO7!snB!sc%S!sc&1wO2S4TO3Q4G!sB'FQ!vD&IQ4FO3O3S4U!t&&O7O8g01bZ!t0,!zI$Vg01c<f0f2Q3[!#K8$g01cnf0f2O2Q2BO3dg01dZ!tB$Vf1O3O4S4Wi2Z4__ffpB212Zi2[8__varmap!s8$[i2\5__wit!s5$\i2]4__x1!zv$]i2^4__x2!s4$^!za'xf0Q2jf1Q!wR%XO2S4Y!#Lf$f1Q1Of2!vP$S4Z!#OF&Q4Z!u~$Q1Of1Q2jf2f1O2O2S4[O2!{q0]!s+$^f0!$@3-LOO3S4\i2_7__arith!t{$_i2`8__sat129!s8$`i2a!s8&30!s8$ai2b!s8'1!s8$bi2c!s8'2!s8$ci2d!s8'3!s8$di2e!s8'4!s8$ei2f5cstr!sY%fi2g!s5$!sz%gi2h!s5$!tC%hi2i4cstr!s4$ii2j4LZB!sB%ji2k3LU!s3%kO:g01e9S4]Q3NQ!#?M+O2S4^O6Q1|!s>1Q1_!s7$UQ3V!$J4$1eZS4_Q1N!$>O'gIS4`!#PSPw!#s%-!#Dq+q!#DqCS!#Dq+zO2fw!#Dq/zQ2^!$>h$l3ms!$>g$l!#E#%O!#E#9q!ur%ap+01Np+01M!#E&+Lp!#E/D!#E&/v!yz%b!#DC%vO2S4c!#E,3x!sL%dQ3!t&$!#Em%ftO2S4eQ!#E;%p!#Dy4OOf|Q2pf{Q2rfz!#Dw&g01hPS4fQ1@!$>A,!#5:31!#Q]-<Q2cO1S4gO1!s$;S4hg01i3S4iQ1@Q4h!#4@$jg01ifg01jRS4kQ4fQ1>Q2DQ4i!s/%O2O3!s<&1V!s<&1V!s<+2Q1YO1S4l!ty$ZO1S4mQ4iQ4lQ4m!t0%nO4S4o!sF$5O1S4pQ2_g01k>S4qQ1;Q!s+@g01kk!$<r$4rg01lXS4sQ1;f}O2Q4rO4Q!s5$!x2$O2S4t!s;2MO2S4u!sx'r!s?,D!sf&S4v!sV+,2gpO2S4w!tV1!s\&Q4c!tB4KO2S4x!t,6B!t,+yO4!sX/OO2S4z!ue7!sd-E!sd+{!tJ&2iO2S4|!ta33J!sP&!t1'Q4aO2!u5:d!u54IO2S4}!tO6@!tO+~O4!t+$2r!wo=!s_-F!s_'50!u0'eO2S51!t\4e!sP+2!wG-tpO2S53!u892l!sZ+!u;-JO2S55!tZ6A!sT+6!v?-2aO2S57!u>>Q4b!vH4LO2S58!t36C!t3+9!sV/NO2S5:!t,93K!sZ+;!sX,HO2S5<!sR2f~!sQ+=!wO%O4S5>!#qh&!#]N/!$FA/5?f{Q2rg01m:S5@fzg01n>S5AQ1OQ1SQ3]Q1jO1S5BO2S5CO1S5Dg01o`S5EQ1h!~A&S5F!#R=+S5GQ3YQ1BQ1AO1S5H!tq$AQ4jO2S5IO2Q2@Q5Hg020]S5JQ1NQ2pO2Q5IO3d!#Pa&AO2S5K!#?d&21_S5LQ4jO1Q2A!sM'BQ1}g022_S5MQ1EO2S5NO1S5OQ4sQ5NQ3PQ!s?$Q4oQ4pO4O2S5P!tM&Og023KS5Q!s{%5PO3dg024<!t]$!uA%fzg0261S5RQ1:Q2ag026VS5SQ4lQ1:Q4nO3O3S5TQ1hQ!v+$g027AS5UQ1:g027kS5VO2O2Q5FQ1Dg028PS5W!u'%9XS5XQ1DO2S5Y!tx$X!sJ%:AS5Z!|Q=!s+$5=Q5<!z7%5:Q4{O4Q!#4::!#9X$!#Wv$!sW%8Q59!#3q0P!~h250Q4|Q5;!{q+!#;z'rO1!sp%!t9<!#;1&y!#hU%!tB%5Q!|i%!~~E!#7>%!~f53I!#4p+!~V+54Q4xQ!#69%!}bA!#=D-w!tk/4uQ!#8%$!#6k&52Q4}Q!#5#&O4f}Q!xp&!#>|&4pO2S5[O3S5\f|Q2rO5f0O4O!#F<$=Q5WQ4`Q5GO2S5]g02:jQ1NfzQ1S!#tC'fo!#BA$!s3%n!s3/m!s3/l!s3/k!s3-!~7-!#p11!s2t<Q2!$zB&5^!#>u:!s$J2O1S5_!u<:!s%P3!sPK!u&i`!$_-,3nla!wQ-!%'o%!wb3!$[X$!sc$a!w}=!#C01!s2-2d!t`Ab!s{-WO1S5c!t47!#D/31<!t7-<!tU1!s%$3;!t4%S5!tO0S5e!tX5S5f!t[%g!tJ=!t25!s2I!#y,@!s$4!tU$h!tU2f!}`$i!|S/j!s3,aQ1jfiO!$s_,!s$CS5jQ1j!}O'5Tf!#:$'`O1Q4s!}l,O2O2!sB$0Q1hO2g02<`S5kQ5TQ3SQ5Cg02>RS5lQ1;Q5T!#6;'Q1SQ4mO2S5!s'$nQ3TQ!sK55!#4{$aO2S5o!#Gg$2Q5ng02?0S5pQ2aQ4lQ4nO3g02@aS5q!s~'O6g02BVS5rQ1E!#5n'O1S5sQ5m!#h-'OQ1R!s~&S5tg02C3S5uQ1EQ5tQ5mg02COS5v!sS%!sP$3O4S5wO6O6S5xg02D2S5y!sF$3RQ1RQ1j!#c+&RO2O5O5O;g02E]S5zQ5]O1!s5$GI!#Q8/:Q5TQ5Vg02I>S5{Q5ZQ5>f|Q5\f{Q2rO5O1g02IfS5|!#Q1%5TQ3!#<~$xf0!ub$KTS5}O7g02L0!#7+'5jfdO5!#|/'Q1S!#V>'1SQ3]g02M_Q5!%#2$2Q!#{t$g02OKQ1Nf{Q5AQ5mO1S5~Q5cfRQ5}g02Q@!sC%!#84-p!z8/!#8AS!#6#'!#4+M!#3r'!~~+!~v+!}[+!|5/3L!#9X9!|'$j!|'P60!|'&m!w_$S2S61Q5cO1fe!|58mO1O2S62!#Br$!sE&g02TYS63Q!st$O2Q62O3!sf%0Q61!s^'1O2O:O7!$/Q$Q5@f{Q5~g02VB!t@$S64O3!wz$WjQ1Nf|!w]0q!uj/!wjT!w]~!w],J!y%9!w]%k!w]Q5!w]&nO1Q5cff!wS8n!wS%6!wS0Q63Q!se$O2Q66!wN3!$j3$2Q5}O;!$6:$Q5@f|Q5DQ64O3Q1Sg02YY!sh%Q5cO3O4!~d']!$<I$Q64O2S67O1S68!tI&EQ68Q1wO3Q!#sS$3aQ3ff6!#pV-3iQ3jf8O4!s0$lQ3mQ3nQ!#nz$!ss%9!~9&68O2S6:Q3pQ3qQ3rQ3sQ3uQ3wQ3{Q3|Q40Q42Q43Q44Q45Q46Q47Q48p-!#r[$kQ!#j>-Q!#j-$!vG$;Q!#ip%Q4?!#ez8!#g@V!#fG$VO2S6<!#fE0!s@%RO2S6=O3S6>O!#fE$g02[CS6!tR8f3O6O7!#i#&!tIA!t>/6>!t>&4mO2S6@O3S6A!t>&O8Q4VQ4W!#fe$!#fY$!#fP$!#fH&m4__p!#fV$m!vf&!#6h+Of0!u<&BO2f1!#6v%VQ1O!#f1$1RO2!tE&C!#f-5mf0!#7O+!#@n-!#]i,!#7W$p,1qfAO!#e=$_!#f3$!#f#$!#es$!#eg$!#e[$!#eO&n5cstr!sY%n!s+$!#iD$g!s+$!#g2$i!s+$j!s+$k!u3&5mO2!zk07!zk59!zk569Q!zXU!zU7!zKF!#nN@g02[gS6Dg02\NS6E!zJ,2DO2S6FQ12Q3}!$@u%4O!ykK!ye&AQ4TO3S6GQ4GQ!t+%6FQ1:O3S6H!ynJ!t[$:f0Q4!yK'OQ6C!#l[$!#u<1]!#lC&3QHIO!#jf$!xpH!s+$!xgMOQ5m!#q+$6I!tR$Q5wg02]1S6J!#4x%5mQ3SO3S6KO1S6LQ4sQ1~Q3PQ!#oH%!#tM1<!#G10!sA2!s/+XO1S6M!{U%S6N!#G45!s$+S6O!#u[9!sq$!#IK76PO4O2S6QQ1BQ1~O1g02^VS6R!#FL$Q10Q2?!ux,!$&a%2Q6O!w`%6P!{x$S6SO2i2o1n!x0$o!|00:!|05<!|0j!#7b&EQ1_Q49g02_4S6Tg02_`S6UQ1Eg02`IS6V!sJ$dO2S6WQ!s?$Q!s:&bQ1c!#;V$X!s9'cO2S6Y!#<?$Zg02a2S6[!#<v$49O1O3S6\!#8v+=!}Ga!#zZ=!x471<Q5!#P<<!xC&]O2S6^Q4GQ4I!}{4!tsWI!sr$!#yU$FQ4NO3S6_!t$2g02a^S6`!sn8!#:S94O6S6a!v@G6PO2Q4GQ!#:;+7O8!#3OB!#yY$!#:=/1E!zu$]!#:-%f2Q4XO2Q2?f4!{6&!#:=$2!#:=-b!#yG/!#yM1!#:K-6I!|$$!$O^,3GLO!#yd$5!th$!#4Kr!$W\%2bBQ1WO1O2g02ce!s2%6!}r0!#AU$c!}q%6SO2S6deQ6JQ6dO1S6eeQ6eg02eOS6f!sV%p,1qg02g>S6gQ4sQ!#O9%S6h!s4&1PQ2<O1S6iO2S6j!xx$EO1!s-+6QO5S6kf4f3g02hdS6lQ6K!$Kd&EQ6c!#Q=&6iO2O3S6mQ26Q3y!s+&6!}g$nO2S6oO2f2Q6lQ6mQ6oQ5l!sf$IQ1OQ3S!#7@%p!#R3,3R!s;$O2S6qQ!#Ra%!s%%Of0!sA$i2p1t!y2$pS6r!#7e$f2O6Q!#R\$6qQ6pQ!#RW%!st%3O4S6sO6Q6l!tl$nQ5}!s2'dQ5}f0!#b#&g02i?S6t!sc$5mQ6cQ6kO4eO7g02jdS6u!w$,!s@$g02lMS6vQ!#z?$E!sE$4!$W,$!$\|-Q1wf6f5f4fCQ!#7K$35!#7K-!sX&!#7M&5m!#7M%I!s?$O2S6w!#cB%og02nIS6x!sb4Q35O1S6yO2S6z!#8,%{Q6w!$Q5$!sQ/`O2S6|!sI&}!sI$g02o4Q!sV$Q!s9$Q3b!}-,1Ef!$4+$=!s4%!#7G$o\S6~Q1x!$<v$S70O!#E%$!$<t%Q6zQ6|Q3d!x3-!x<,!sz0!s19O!sS&3Y!t>$30:!tI'30]Q1O!$>>%!#fT&F!v>%!$]E%!u_$YQ1E!v`&Q6yQ3`g031A!$>5-!$>,&!tP90!#Lz'!w_%!s>&35Q3`Q3eO<OBQ5m!zB$!sN$5mO2O<Q6~Q6w!~#$!#<>-<!#<>4>!#<>tEQ!#;'-!vP$!$7x%f!s632!#MC%3O2S71!#n0$!#;Y^!#Lw$!tR$2KO2S72Q!$4Z'F!#:ng!uY%!%J9%2S7!t&$72!t&3!#:kP5O6!uOH!s+-73Q6=O3Q6@O3S74!u]5!#;+Li2q4__x3!s4$q!s+$!#;:-!}5%Of2Q1wO2f0!#;D%f3!#;C$5!#8v%!#;C$3!#;C,75!#6\$76f2!#;MCq!#;S'6}!$fN%1q!|W&3H!s+%APO6!u5$!#;QqO4Q33Q!$lG-!#;G,!}~&^!#5j&6wO2eO<!$d`$Q5@!#6s%~Q64O3!#6u4O4Q!#7B'F!#7B&!$y$/Q1wf7f6f5fH!}c0=!}c5?!}cw!s%&_Q49Q6T!#Fa0fO2S77!s:1eO2S78Q6ZO3O3Q!#F]0!~U3!s+%!~A$4O2S79f2!~Z'O4!~l,!sG$5O2S7:f3!sG,!~lcIg031f!}j'=O2S7;!~ch!#Yf&7;!}'&!$B6$!t0$<!t0g!#HQ%!u/%!v7$=!s}g7=!#H\+73Q!$EN$!#4gG!v-I4I!v-%74!s}'!#5G97O6S7>!#4Q$!#H[Oqi2r4__x4!s4$ri2s4__x5!s4$s!#4i6!#8Z$@Q1Ef1f4!$nD%Of1f5O2Q!$m+&6]!s5$1xf6Q2jf5Q4MO2!#@C,f4!z\%?!#5<%6!#5<+O2f9!#513!#5=Br!s+$s!#Iv0p,1AO2S7@Q3h!#I}'Q3gp,1Af<p,2HA!#J3-:!v@$!#J3s!#5L'1A!$US$5mO2Q7@!#5K4F!#5K+!%/$1g032MS7A!#5M%G!$v%Dp!$;K$O!$v+1S7B!#61$Q1w!%}`$fl!#5z/>!#5z4@!#5zt!#f^2!#TfaI!#?u8!#>q:a!#>YR4I!#>Y-C!#_=$7D!#>\3!#R`V70Q2?f!|T&Q6b!#=x%E!$Lo$!#RA@!x`$AP!sY&F!yp$!#=|%AP!#=v%!$Ke$!{<}2APQ3]Q1h!#LS4APO2!{L%!#nd&!z{$!#=q,APQ7BO4Q!{@+!$~`$!#q&'rft!#q&-S7G!z|,!&,`$!#]u0?!z|5A!#g#~!#g#+!#84]!#n&1oO2O3S7H!#;J&9!$H\$!#Ye,!#;0AGQ4GQ7!#f_'7!#f_E!#WA&!#T?$oO2S7I!tH$!zR$B!#ET%J!#g$'7J!z2&KQ7I!zf&!#g#'O!$RR$!z1{Q1p!z/$r!z/2Q1p!z,7H!z,'Q1pQ7G!z'/IQ1^!#x//v!z'1L!z',!&4g$q!z'0@!z'5B!z'~!z'x]!z'%MQ6@!y{WM!y{]]O2S7N!yp$Q!yp'7KQ7N!ye~!ye9^Q5B!y`2^!y`7I!y`,^Q7LO4g034CS7O!ye&J!#KS'qQ6kQ5fQ2Xf5fCQ3[!#}?,!sP&!sp&!sK$O4Q!sk+K!sk16O!$$=,!zX,Pf6fE!s~5K!s~+6OQ7P!{R/LQ2O!$%\,!%sZ,!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!$'5FS7Q!~F,=f<f;fV!~F0C!~F5E!~F~!~Fw2N!~F%R!#oJ+2MO1S7S!#9SXR!~V\2NO2S7TQ7S!~V2T!~V~!~V82OQ3]Q1qO1S7U!~^12O!~^7L!|l+2OQ7Q!~^$65!$d#%!%zn73SFRp!%%3+!y|$fsf=Q6!we$1w!s+$!t\$5m!#eF$!$rZ$i2t1z!va$tf<Q68f>O6!s[0!u<%7V!%vh%!#Bk'Fp!$Dm22!$p1,S7WO2S7X!#cZ$!#d$$t!{R0DO4S7Y!{U3FO4S7Z!#I{j!#P]3!#Xw0!#Xl'78!#Xu&WQ!#xQ%7[!#Xo'!#YT7gO2!sl-X!#YF5!#YH:!#dm'79O4f1Q71!#XzbF!#Vo,XO2S7\!#VoI!~T;!$4G8!#Uf96!#d/I!$tq&7W!#3$$]!#Yt+!$KNA!$KQ66MO1S7^!z&%_O!#{_>7`O2!#3L,Q!#5@Z7\!#f$+!#|O'7>!s|$!#[wd73!#[lg!#6a$_!#[af!#7$$!ua+S7!#R+A!x@%!#}A1!#[hP!#[`$!#Qo$i2u4__p!#3B$u!~+7xf0!#i@%Q26!#iC&f2!yx$Q!xd$!%G:'Of4!#iy$2O2f6!s@$!#\&$4!#\&$5Q2jf3!#\&2!#9B%4!#j7-!#S=$!#\b%Q1Of5!t>&!#~m6!#\;H!%>D$u!#Sp$7X!#sy&1x!$+P6!$Rh1!{v+!$2C?!#7c%!%SW&lo!#9=&q!#Tj$p,5SEP_F!#];~!#];$!#9X?1B!#9W+!#;$%O2S7c!#9<0!#9+$!#8t}!#8w,7[!#8S7!#90/!#8KN!s+$7:f4!#ji,!#ju0!#8]p6O2S7d!#8]w7>!#8EI73O3S7eQ4GQ!#j%'!#7/`d!#7/5!#:<98O6!#7Gc!#kA$!#6SK!#5~Ce!#5~7!#5|W!#jV&!#5z;!#5}%4!#5}'!#5f&2f3O2f4!#5{05!#5{+7!#5{%!#5q$2!#5q076!#67%Q7?Q75!#5P;!#j_C!#5P/c!#5P,6P!~m%!#4a/BS!~v%!#4e1B!#4_~!#4_$O?!#H9%!#Hp%M!#b9'!$wz$Q5wQ6LQ!$5Z-Q6gQ6hQ!$5752qQ1~O1O5S7ff?f>Q!$57'!$4x13yO2S7gO2S7hO2f0!$4x%7h!$4x+6pQ!$4Y-!$4A'0O6Q!$3|,7g!$3|+3yQ5}Q5}!$3}&Q!$3x/7fO4eO7Q!$3s/7fO4g0387Q1_!$Ev-!#oR'O4!s@5APQ7F!s?7FpQ7X!s?61BQ7cO4Q1k!v>%!#S='i!%dF$+01P!#SG+Af@f?fb!#Js/G!#SG4I!#mj~!#mjJP!#BgC!%=|ZQ7C!#SUG!#mZ%I!#6~+6a!#m_Z4Y!#3R$!%;l$6b!~h&E!$+Y$f3!#mc?!s`'!y7%!#Ri,7F!#3g&!sF'Fp!sF0X!sF21B!sE0cO2O2g039jO!$-1$!%<e0!#n\wg03:GQ7iQ!$ON$3eO;Q2HQ!zo&!#32%P!#32&O3g03;o!&9{&p+01Q!sB%f_O!&?X-!s_&Q!s_0=\!#_G%R!&,T&!{r,CfBfAfXO;!&,w$!sf&R!#of,!&-,&!s@%S!#b?+DQ3YQ1Df0!$_C%Df!tM'T!tM,Q3M!%=T1!%V6A!#NQ&S7jO2S7kO2S7l!%V%$7mQ3VQ!%Ut03XQ7k!%Uf1Q3ZQ3[!~=0L!~=5N!~=5!#^XV!~4b!}u]!#R{2j!#R{$n!~3H!#AE%n!#AE+!%HJ-!~9G!~0-!%Fs-!w|%o!#H\&Q7o!$Y>$!%Fc:Q4\!t&$!|mM!$7=B:Q!%Dd>!yZ$!zW$!%D_,Q!%DZQ!{o$!|v$!}\$p!%|m'!#=w$!%Dl+!s6$!%DoC!&\H+p+01V!%b'$S!%Du-!s>$!%Dx%!s:$l!%-i<!%,y5p+01YO!%8_2bO2S7p!s;2hO2S7q!sf6_!%7m&7!sV$!%23>p+01RO2S7s!sZ+t!so,fO2S7!%@^6]!sT+v!%2d0!yi$w!uVB`!sd+xQ!%?L4!tf+NO2S7yO2S7z!%1j&4!%3P/!wy'!%3SGp+01TO!%1i-!t]'dO2S7{!tv6[!tv+|!#A{$S7}!%@%Ja!sb+~!%465!uZ+PO2S80!sR'81!%4F2!su'eO2S82!t66\!sb+3!tp$8!%4qM!xk&!v1+S85!t#,gO2S86!t@6^!sT+7!vd/iO2S88!tB>p!%Ef$O2S89!sg&:!se,cO2S8!vg7Z!t=+<O4S8!%@#%p+01XQ5?p+01WQ2rf2!%<^&Q!%L:;3!#YH0<!#Y`<3Q2M!#YN+S8>!#Ya2S8?!s95@Q!%L[$8@O2O3S8Ag03?MQ4kQ2B!%LC%3E!%LC&vQ!si$!sO$B!%Lw21vQ!tB$!%Lf%4lQ7S!%LV%!#pq$S8CO5S8DQ4pQ2_!vT&!z[/!xu5!xJ'!wS,LO2S8EO2Q!x7$88Q!v{1!%2\5!vE'!&cO$S8FO1S8G!ux,HO2S8I!wZ5O7S8JQ3YQ!%CM'8AO2S8K!#?u$5HQ!%CH$5?O2Q8KO3dQ!%C=&Q5LQ8A!%C8-!%Bx4!u~$O4O2S8L!sx&OQ5Q!s^%8LO3dg03@9!%Bs-2!%<|&aQ!%Bi'8CO3O3S8MQ1hQ1Ig03AmQ1:g03BV!s-%C4f0O1O4i2v2b!#TD$vQ8E!}c$WQ!%Ba,Q5Zg03D4!x;$;Q8Bf0!}J7!we/<Q8;!#4G$88Q7xO4S8N!#7bDS!}s-OQ86!x:$!}M/kO2S8P!sl07~Q4|Q8:!#6N7N!#6N$S8Q!tH>!#6Q,U!#6Q-82Q83O4S8RO4S8SO4S8T!#6/A!#:t%S8U!#5}>QO2S8V!u`+W!#5}17uQ!#:#$S8X!#5UPS!#5U/YQ7qQ7rO4Q!#:b'81Q7{Q7|O4S8Z!#SS%5p+01Y!yX&5?Q5[!#Uy$XQ2rO5S8[f3!%CN38JO2S8\g03DdQ1Nf2!%,a-p+01K!$#U-+01J!s62I!s6+!%=9,p+0!&=S$!s?%!%,i~!%,i%8EO1S8]!tP0F!t,,aQ1jp!%VR%!%,rKQ1qQ8EQ8MfH!%,k48!&aQ$5kQ8MQ7kQ!$~3$!#|Q$l!wh$M!zS+!s@$SO2S8^O2S8_Q7l!sK65o!#6D$2Q8_Q!%;-'8CO3Q!%;%$!sD$6!#Yf&;Q5sQ8^!%:t0!sg%S8`!$g9%8`Q8^Q!%:j+7SO3O4O6O6S8aQ!%:b%7jQ1RQ1q!$`X%7j!%:b%:Q5zQ8\!%:]$3FX!%:]18M!tS${Q8[O1i2w1v!yp$wQ!%:O'8MQ7lQ1hQ8af0O6!sU$}!sK%!#kM%;g03HLQ8Ig03J;g03J[S8bQ12Q4KO1S8cQ4fQ8c!%BO<3Q!&w[4S8dO1S8eQ4iQ8cQ8e!#:9$fO!&:q$YO1O2S8gO2S8hQ1;Q2@Q1;f0!#9P>!tH,<Q3Q!t?3!tE'iO2S8jO3i2x1b!u^$xS8k!u_%!xV,8gQ8!&>y$8k!w9$;Q8jO2!sG0!%A:$8I!~e%S8lg03KCQ8HQ8g!xs$!u&$Q8lQ8jO3e!s5'h!s5&!~a%8IQ5SQ1@!#8s$M:Q1@Q8c!yk$fQ1UQ4l!%X0$5O3O3S8mg03MbQ8IQ8f!t2/mQ8jQ1;e!#L_d!s'$Rp!#Ld5!#L_1N!#L_Co!#L_/W!#L_$T!#L_-S8n!sA$!#Lb/S8o!#6?&!#8P,!#7D48Y!#892!#hP$!#7'&!#6r$S8p!#?|$YQ!#?E$XQ2rf3!#Cy;!#Cg-!$#D13Q8!${j,S8!'A,3S8r!#CN&r!{6%sg03OQ!%he&vQ1mO1S8t!#C2,q!#C2%8fO2S8u!#Bt/!ud0!#=h,8O!up&8jO2S8v!#=P%S8wQ8PQ8S!%X4$8pO4S8x!ur%!|F3<Q!#B[+O2S8y!v95O7!#BU0sO2S8z!#BU18IO2Q8z!#BU3s!#BUAu!#BU'{!#BU/sO1Q8{!#BU$P=S8|!xO$;!#;P%!v88!s+/7|Q7{!#?7$7wQ7~O4S8}!#AADTO2S8!%cH'9!%g8%f0O2S91!yg$!#AN-lO2S9!#PE08UQ4|Q81!#AN7O!w%$93O2S94!tX>!#AQ,VO2O2S95!#AT&!#@4%S9!%gG$!#AN@!#D;&51Q7t!#@}1!#Cm'S97!#@}PT!ta%8!ta+z!#EA$99Q!#DS'8W!#CN&!t1%:!}1%ZQ!yv%YQ2rf4!&D_,!#@v$p!#4n$f0O5Q5}!#4o/8oQ!{$'!za7!#No9!#NT6!s23!#O/1!s;-4LO1S9;!~3+9!%U],S9=O!~S39!#OI49?!~f&9?!~f$9@g03QjS9Ag03RVS9B!~q-QO1!~n,9!#Nz,1>Q!#31-!tI$!#O=+1vQ9<O1S9C!#OE%9C!t:%DO4S9E!#3O5!~}%!x`D3?O2S9!%p-'9G!#Ii'8QQ8R!z?'!#6V+!#=&5<Q8FO1S9H!v3+2S9I!#3jC9@O2S9J!#3j2yO2Q9J!#3j29@!#3j@!uz$O4O2S9K!#3j-!s^$9KO3dQ!#3eF!#3F-90Q8v!~n&S9LQ!~d2!vm+91!|2%!~r'94Q!}p,!{|,!v0%!{|;g03SBS9MQ9BQ8j!#Pz+9DO3O3S9NQ9F!#Ey%9N!#Ey,!#?}$jO2!y$%!#@C-i!s9&g03SjS9OQ8j!yP$D!#F>$!sF'6!}?%!#D'&UZS9PQ5VQ8bQ4l!z=&!#W5$!s/$!z5%QO2S9RO2Q!#C4,3FO!$y0$xS9S!#BB&W!sH+Q9Pf0Q!s[$!sP,!#Bi21V!sH$O2Q9S!#Bi%3F!uL/!ug%1WO2!sO&S9TQ5q!s_+!#A[&9T!t4$!#Bg&9PQ1W!tK,eQ5Vg03WHO6Q!w:%5V!w:-Q!w:%UQ9OQ5V!vS$QO3!t&,UQ3F!#B_hUp!#hE&!#Bd2!#B_1O!&WdC0!#B_/X!#B_$U!#h@2X!#B\09V!{40!{L5!~o&!{>0S9W!{AE!#7TB!#I6,13!s%3!#77$S9X!#6k4Y!s95Z!#6~&Z!z[%[Q9AQ!#6t-2L!#6t/Y!#6t/!&+n+vQ!t?$2O3Q9QO4S9\!#6V/!ul%!s2&!#<>,!#;Z1!#6\$3FO2S9]!#;e'O4S9^!vL%!#B|4!#68+S9_O2S9`!#316!#6;0[O2S9a!#6;19IO2Q9a!#6;3[!#6;A\!#6;'b!#6;/[O1Q9b!#6;J!s+/83Q8!#[3&PQ8U!#mvFU!#[g,vQ7x!#Bg0mO!zX8W!#Bd7P!#l\NWO!#]1-!#Aj&O4S9c!#]'B{!#B['8O!#\Z2q!#92'd!#B[P!#^i09!#FX$9e!}Q,7tQ91!#]`%O!#e^%[Q!yL%ZQ2rf5!#BU59UQ3F!#BU69VQ!zY'!z77!#MK6!#Az0!s%Q<Q7!%uy'S9!'N_=S9!&8F3S9h!~J'!&87$9ig03Y1!~%7g!~D-2Q1<Q3D!si%j!sE$fO1S9kQ4iQ9jQ9k!st%lO2S9m!~T&!v3'3H!}D7S9n!}G1iO2S9o!}G3`O2Q9o!}G4i!}GBm!}G+p!}G0iO1Q9p!#MH$Y]Q!}F5!zq/!z6/!yU3]!yU3f0!yT>X!#Wg%9`Q5SQ9j!s2$lO3O3Q3Hg03[JQ9_Q3G!vj$l!#]M%3GO2O5O4Q5}g03]6!z01ng03^b!#:j&RNGQ1EQ!#Ux+Q9n!&_L+l!&AK093p+01kp+01j!&k1%7yQ8jp+01gp+01fQ3Fp+01dp+01cQ9FQ98Q8~Q2lQ95Q8Vp+01aQ7sQ8!uk$!t2$_p+01!x`$]p+01\!v3$OOp!xq@qQ3YQ4`Q9n!wl%!s1$Q9qO3efN!u0$!tx-!to/!tl,!tZ$!tTA!tR$!tO$f!wr$Wp+01!u;$Up!#Zc&!#?&7p!#Zh/3?p!$`b'p!&D`&!&D[86l!&w{%!',^%!$44+f4O3S9r!s;$!'G#+!s;$sQ!'-0'4!$bI&S9tQ!'?6'4!$3@+S9uQ!'9F'!%:f2O4S9v!sE0!%;R4S9w!t=/!$mN%S9x!s9+!$na%S9yO2S9zO2S9{O2S9|O2S9}O2S9~O2S:0O2fKQ6lQ9rQ:0f7!s1$sQ9~f6!s1$tQ9}f;!s1$uQ9|f5!s1$vQ9{fA!s1$wQ9zfB!s1$xQ9yf<f!&:r'!s$'!'%2~!'%2Z4OJefJf>f?f:f@!$5o/OO4S:1!$5r2QO4S:2!$5uf!%gup!%m`%!%-N&S:3!$6G':3!%feF38Q1x!&Uq$2S:4!$4>-!#5k$bp!&Bn$!$4Cp!'3W&Q1DQ37g03`ff1Q1cQ1cf0Q6xg03beS:5g03c?!s>%O2S:6Q1i!$6H'1V!%qt$:7Q1v!&MC$:8O2S:9!&eq+:5Q3]Q1xg03cVQ:6Q:7Q!&g[83d8!&g[,Og03dX!tG$V!#7x%!t:%:!s:&::OBQ1iQ:8!sE&:8O2O<!ya0Q!$<R4S!$<Re!$<L2!$X@$!y],!$;,D6<Q6<!%BR-!u3$!$;m&!yI9Q:9f0!xsqO4O5i2y3MI!&U]$!&li$1Q4!zX%:O2Q!}@%!}0f!vS_!|s&!%1P$?O2S:;!vKC!|b$!sS$!vSs!v1~!v1N!y^%:;!y^$S:!v?$!%I&+!v4?OQ3?!|Z&=Q3=!v?v!t4+!&%/%E!#>C&O2O1S:>O2S:?!tI$e!sR,27!sO0S:@O2S:A!sM&!zE~!zES6F!w+C3x!vqw:!&\$$!vQ$:@!s2&!v6~!v6M:;Q4GQ!}JH3?!}J~!}J~!}JH:!#4U-@!#7wD1xQ:=!sP$!yFx?!t%$!yF%A!s2&!vFl!$PvZ!$Pk8:3!$PnG!$[8+S:B!#BF+B!$P-O26!#BR$f0!%Ic$Q26Q:4!%kC$!%`n0!$Oy'f0Q3hp!#MF&E!&06N!wtH!&2P&p!#w5$S:CQ1x!s3$!'$6$2e!ts$!s<,!'AI$!x=q!#G>T!x:\6D!%5x&=!%$],S:D!xB,D!&/IG!x9$2:f0!'D7,:4Q2:f1!s8&!#Gv4_p!%TS$!x2r!wQ~!wQ~!#4_+2h!wQ0E!wQ,E!wQCS:F!|g1!ss%!|h/!s8&!wT/S:G!wW%^p!&fq$!wWr!|c/QO2!|J&Q!'I-%!|Jm:FQ!u@'ap!&nd$!u@~T!u@+T!u@'fs!~f~!~f~!~f$!&;#+@!%fC'!${%-!t&`!%T<+!#3TRF!#3T2!&R5$!#3T4[p!&r8$!xaqOnO:O5ODODi2z3sfE!s=$zODOD!s0'i2{3sfA!s5${i2|4Heqm!s4$|i2}2m!%CN$}i2~2ST!s2$~i302WMpB2130i312MU!s2$1i323dSC!s3$2i333dH!tz$33i342HS!s2$4i354FRh!tv$35i364SSP!t4$36i374SSP!u|$37i383DIG!s3$8i393PA!u,$39i3:3AP!t8%:i3;2BY!s2$;i3<3VA!uD$3<!tW'=4dHPQ!s4$=i3>9diet_hull!s9$>!tq'?5Hl_st!s5$?i3@5Ha!s5'@i3A5Hn!s5'Ai3B2CH!s2$Bi3C2MI!s2$Ci3D2HB!s2$!w%'{O8i3E2NX!s<$E!''@Pt!'pJ+!#|8,fn!$?nCP!''@+wO2ft!''@/w!'I3/M!''29oO!'I3%!#e=$!''/+!'I-Ap!'HD+!&li%t!#rf$e!'&z3v!s?$!'HX%Q3JQ5!'ns5OOfzQ2pfyQ2rfx!#lC,7S:HeQ:Hei3F2L!zB%Fi3G3LZ!wI%GpB013!un$36!&,q$n200100001012!s/$00i3H1H!sK$!s+%<!sQ=!sL-;!sLG2~!sL+1!sr>5!sLH0!sLH1!sLHC!sL=i3I3FI'!v`$Ii3J2Hu!sY$Ji3K2XP!s2$Ki3L2Hc!s2$Li3M2Hw!s2$Mi3N3Hfl!s3$Ni3O3Hi4!s3$Oi3P3FOK!s3$Pi3Q3FRM!s3$Qi3R3FPC!s3$Ri3S3A!sM&Si3T2Hk!s2$T!s+$:!s+$!sx%9!s+$8i3U3LOW!s3$Ui3V2FI!s2$Vi3W2_!}Z%!sD$2!$0{$!%v$$!%ux$6!s+$7i3X2p!u&%!&5?$8!s+$!t/$2:i3Y1!ux%Y!s7$>!s+$?!s+$@!s+$A!s+$B!s+$!#sp$!uC$2D!s+$E!s+$!&4y$!zP$2!y1%!tu$2J!s+$!uf$2L!s+$!v4$2N!s+$Oi3Z3x1!{%%Z!s9$!wG$2Qi3[3x1!v$%[!s9$R!s+$S!s+$Ti3\3x1!x`%!#:9$U!s+$V!s+$Wi3]2H!xx%]i3^4fue!uv%^g03e!+Nd8!+~3~!+~3~!+~3@OXeo").
Qed.
End PrintfCore.
End CANSEC1.
