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
Ltac2 kr_t_F_printf_core_fmtu () := KReplay.lz_vm "#%%yI47Corelib4Init9Datatypes3nat00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5AsanWDF_printf_core_common6S_HEADI45stdpp9bitvector;definitions2bv00K!u0+7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!w9<6option00I!uQ=Z!sD/!sf24list00I9!wzr6C!wa$<P!wt%model4parg!tZ?bool!yV~!yV;7ctx_all!tg=uni!{?~!{?<4finvC!was3Lib4Step8rw_cells!uO~W4AImg5asegsC56Stdlib6ZArith6BinInt1Z3add!}Q>Z03!wA~!wA98lo!v:&!#3\?7Z_to_b!wku4Spec6Prelim7zlength!vA@1K!~AA2I!y^w5Cells4cell00K!t0~!t0$5K!#9p?2!sEA!v@C1!u6~!u6%1!{h=mul!xM@2!sa<2le!|+~W>!|++iface7args_okC!t{+5Lists7ListDef5skipn!t{<6to_natI!sd:6Forall!#8r>prod!#71~!uh4;fpcall_stmtC!#;m~!#;m&8fp_ca!#7=~!#5K:3sfx!#9ew2FP4frm!#<0~!#<083Fok!uHx3Mem7mem_!#=8z3Mem8bytes_a!z6}F_fmt_fp_lib2zb!},25Logic3and00!#4-=!tm|5FmtFp7INT_MAX!tk82or!#343!s@&eq!#Ig-!#EB72!sFB!#7W=pow!xfx5Frame5munch!|=~!|=91W!uJ~5wmono!#CP~!#CP8hi!#CP%!uQ}3stk!uO~W9F_pop_arg7va_area!t<~W:F_syscalls7got_ssp!t=~!t=/9ssp_guard!t?~W6MonadF6implAM!#I1x5!t2$5mbind!#>t~!#>t+conv_in!#@2~!#@2+:dec_digits!t>~!t>,;!~6&loop!#T5~!#T58POST!#3Dw6MState2MS!#4K~mkR!#:f<b2z!sC=sub!#;h;!#\h&2!xo{8PropExec7seg_rom!xg~!xg99zb_!#T%$C!u|<!sF&!#D1wArr;u64s_!t3~3Arr4u64s!uY23Nat3mul!w;~!w;9<rw_CB!ui'!tL~!tL8A!#5/+!tQ&!#E32Peano2le00!y'<3app!#:_~!#:_%?!#:_$_from_evtK!#S\A!}`u4LibA5ExecF6acc_inK!#Tg@1!tQzStepF=rng_acc_litZ'K!#J3:1C4!#5F%9micromega;ZifyClasses7rew_iff!#Wk<of_nat!smB5mkrel!sk34Znat5Nat2Z6inj_leC!tv77iff_sym!se>7inj!tu$!tUA6mkapp!#\,+5!sn$8!{+$Na!~E,!t7B!sIA9is_nonneg!vS<>pow_po!sN'!#Nq74True!#Py=:pow!sf+!ul4:ZM!uw,!s_$!yv$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!vZ8!st13Op2!wG8!sp24!sIE!#f[=unit!uuH5!t5E3!wK<8B!sm&!sH6!zX-CZ!sT$Checker_sound!sXA=!sX0C!z0<4f!xs$!#8Q@!#6~~F<sf_evtF_stepI!#{I9?!s<2>Riscv!sE+=machine_state00K!#}kC1!#qX@D!#qX%_obligation_1K!#}6?5Instr5instr06!sRHmsize04K!#~6G4tree02!sSO1!#HUC1C!w7Y:fetch_word!shZ8is_ecallI!vtM0!$%XADecodeC:d!s-$_any!#F{w8!zv$ast?sf_install_load!yjA6bv_add!$'lH4sext!svA:bv_extract!#rc=N!xRM6BvBase@le_!#gi$to!xP$K!xPY>!}K'result01!xXA3Sem4cor!}u$!sOI1!vjI9bvmap_set!x}~!x}&load8_direc!t<~Fast=sf_addr_ztobv!#D>78eq_tran!$#uA;bv_unsigned!#TE~pExec9b_add!{D$!v=w4StepD!uD'_!#7m&!}-$!#GX6f_equal!sC86eq!#Gt6!#E/'9add_assoc!xX~ast6!xX$1!t3~ast7sf_refl!#>%~Aeff_fp!|3$_intro!~HE3eff!#?g~pF;sf_acc_convK!#K#<1!|q<ind_r!|G~!|G%6!{+$iC!vPD2w0!~NA9bv_!~Lz!#b},6w0_lit!t~E5alu64!#AgGaluop!x|v!w238alu!w4$!#CyM8!}V~ast8sf_congT!taN5!sRG;branch_cond05!#<@H6bv_ltu!uh~!uh-!#5O~ast<sf_!uy&pc!#3nyExecF4evtF!#jT<ltb!#9|;!#rmv3Lib7ZBridgeBinr64!#>C'!}n$!t>~e6zr!t2$!#^j;ltb_!$+Pu!wT-9evtF_done!#hz~!#hz8!#eX%eq_msC3!#7Q$7tactics<!#?x%_helpI!#JJHtree!#\#7!#Y/51!#;%73and!#ci,!#U]$4List9app_nil_rK!#Vo?!#^{/!#ZcD5Psatz06!sOK!#Zk>3Pol!#ZI7!sp82!u>N!$1@<6eq_dec!#bo16Specif7sum!$Pd%!w38not!#h68or01!zM~!zM:!#n{,0!tf<2!#^IE7!zAI5!sqF3!#fi75False!$Rr~!$Rr9@!vB-small!#a'D7!#54@g!#3~~!#3~87S_DLOOP!#6U~8evtF_cut!uT~!uT9:dloop_pos!#:Zx6ExElim9ex_elim_5!$KS:6firstn!{KF6!twx3Tac5dfa!#W#y3Tac>call_ctx!#O+$I!t6{4ibnd!$U9y!t-,1!vF|6ibs_!$J&zTac8!wN'!t0x!$2#$B!$J,&!#\9$por!#zbB;!#{Q%_rev!sQB9and_morph!sOB8or!sN'!#T46!t<%fl!slB3inj!sI68ZifyInst7Inj_Z_Z!#};Dapp!~?F1!w^~=disjoint_from!xo~B!$f/&!xo-!t<xCells:!t9%size!|E|F!uH5!#La{!vb%Fstk!t;-!x%'!t@~;munch!#f}%!t5}<!t5%weaken!t6~7outside!t1~6sub_fp!wZ~;wmono!wZ&!$?=~!$?=7sink_call!$98<snd!sC=fst!#P/6:skipn_all!$gT<3max!#6v>@!$52$_!$e~$_eq!sp<8max_spec!$>w7i!$g&<!sC0!$4=7!sc5!$4=3!t->8min!tg&!vB5=!$=k$_!#DH$!xi~!xi96S_FMTU".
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

  Hypothesis HS_FMTU2 : S_FMTU2.
  Hypothesis HS_DLOOP : S_DLOOP.

  (* [comment removed for export] *)
  Lemma L_FMTU : S_FMTU.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_fmtu ()) [] "#0_Xp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4g0000S10g000Op,2Stp,2Fpp,1Bp,2BSp,2RBp,4SINKp,5TOPOKp,3OUTp,5OUTFPp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tf0OYg002GS11g002jS12g003HS13Q!s%1g003mS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Lg004RQ!tD$5>S1<!t;$!t3&=O1S1>Q1;O2S1?Q11Q12Q!t:%@O1S1A!sf%5cS1B!sD'6!sa%CO1pB1!xC$D!x>$g006ES1EQ!s%$g006cS1Fg007CS1GO1Q!sA-8oS1H!s4$FQ1E!sB&!u/2FQ1CO1S1IQ!s%$g009O!y<&!xw~!xw|OPS1Jg00;HS1Kg00;hS1L!{j4!u;'!u1m!u#PfEOJg00=^S1Mg00?AS1NfFg00@hS1Op,1qg00AES1P!zz2Q1<!y0&!s$,S1QO2S1Rg00AcS1S!t=&!|&-9f8f7g00C]S1TQ1:g00DCS1UQ1Ef;O2O2S1Vf6Q!sB'EhS1WO2S1X!s9%f<O2f5f4O<O4Q1MQ1NfGQ!tu%Q!tp0<!s21!{c&YO1S1ZO1S1[O1S1\!u-,]O2S1^g00FFS1_g00FfS1`g00HHS1ag00IjS1bQ!s%gg00JIS1c!tG%dO1S1eO1S1fO1S1g!t_'h!vx1!s$,S1i!s1,jf4O2g00JhS1kQ1`O1O3!v8+H!v88!v/%<Q!~h%lO1S1mO1S1nO1S1o!t#'pO2S1qQ1_Q1`Q1a!u]V!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,j!|V;!s$'S1r!sIC!s$~!s$8S1s!sKE!s$QS1t!sKE!s$~!s$vS1uf4O2Q!#5O,!#D|%fIfHO2!#5\%Jp,2AP!#4x$g00KHS1v!#9C$Q1Op,2VAg00LjS1wg00MGS1xQ!#Bc$yfGO2!s$$1!t2/g00MeS1zQ1WfHO2g00NAS1{!#=n2!#@?$!#<y+1q!tV$g00P4S1|!#BD$PRS1}fIO1!#<|&O3fGO:g00Q2S1~g00QSS20Q!s%+1EQ1EO2S21!s-$!s',S22g00R3!#H6K!#H0$O8S23g00SjS24f`g00UXS25!#>k$fKO2fHO3O3g00WMS26fOO1g00XjS27p,1FfQO2Q1Dg00Z_S28Q1Nf0O2S29g00\@S2:Q1Nf1fFg00]bS2;fGO1O4!#Ds$i202m'pB1120Q1~!#DW'_JS2<Q!v~%!ss$=g00_eS2>f0Q1x!#:b&9!xq$2?O1S2@O2O2i211cpB0121S2AfFO3!sk&FO2!s0$OfGQ!#?O$HO2O2!sr-!s%G!#;z$Z!tD%B!s,%C!z[>2D!tE&!t@$I!t>,!#?q$2E!sE&x!#@:&<!s/-!#@O-!s>%7!t,3F!s51G!t1%!u]$J!tC&KO2O2S2H!tH'!t0-!se3IO2Q!w<+U!sp$fU!sm%!xz%O2S2J!vU$!sM+RO2S2KQ2>fR!vjB2?!u41!tD'L!sw'2KQ1zfRg00`AS2M!t61V!t]%VQ!s?%g00agS2NQ2<g00bAS2OQ1H!sc$b[S2PO3Q2OQ1EfSQ1P!w5%3!t4&!sO+c;S2QO3!t2,S!t2%S!t2&!tf-2>!sX%[S2RQ2E!u`$9O1S2SO2S2TO2O2fGQ!#IN~!#INY]OJ!u9$!}L$^O2S2U!vQ%d8S2Vg00eY!u&31q!t-&2APO6S2W!tB$f^!vH$g00gLS2XQ1N!s=+S2Y!vb$M!t2$!#EE@!{^&ZO1S2[!xp'\O1S2]O2S2^g00hm!vV&!vRm!vH&O>S2_O4!u=%jgS2`!u$$!ue$Q1RO4S2a!vL$:!s>&1AQ2;!{a&1O4S2b!sb%lFS2c!s_$!w1,!y_&!u{%g00n4S2d!#Ga&v!#L:'ocS2e!#9D0S2f!#H|'^Q2e!s[+!u/,!sT0gO4!z]'!s$%g011TS2hp,2St!}c%RNGg013>S2i!s<'Q1Eg014`S2j!#8n%3OUTf[fYfXfWfVfUfTg016NS2kfUO1O:!sX%8>S2l!sX-!#9+&fsQ!#8r'^O2f[f0O7i224cnt'pB0122O5f^g019o!#:/7!#:&%!#To~,1F!|@82APOJS2mg01;eS2ng01=DS2ofp!#>S&RO2S2p!tc,!x/'1>cS2qfVO1O2fofn!sV'!#7h-5O1S2r!{B%sO1O2S2t!sN1!s%s!|_%u!tA%v!#6f6!s$AS2wO1S2xO2S2y!#Sk%UO2fmflfk!u1-3!#P?$2zO1S2{O2S2|fjfi!sX&SO2S2}!vH+?@S2~Q2xf[!#<X$!sJ$[O2S30!s3%!y#$O2S31!#Bi,1Af]!sV-XO2S32fh!s5&YO2S33!s3&WO2S34fgfffefdfcfbOOfa!t}1!#4'-3!vU1!sA2[O1S35!v-&3!#Wz,S3!#<f%S38!s<+2S39f`g01?]S3:Q1;O1S3;f_g01@?S3<Q1NO1O7O7fH!#6|%`!#9D%VQ!#6Q&a!#3:$!#6L,a!#3L-aQ2^Q!#4_%Q!#4Z$a!#4Z+!#4W+a!#4W3!sB$c!sT$!#4O8aQ2dQ!#3},aQ2eQ!#3_4!t~2b!t~4b!s{/b!t~5b!t~7b!t~;b!t~<b!t~2b!t~7Q!#5X2Q!#5S/Q!#5N0_f]f\f[fZfYfXQ2kfY!#5I%Q!#5D8w!#5D+bO2S3=f_f0O7!#5?'bQ2mQ2nQ2oftQ!#3@4Q2qfZ!yN%>fsfrQ2tQ2yQ33fqfpfoQ2|fnfmQ34!sU'!|H$_O2O2S3?!{W&_O2S3@Q!|>3a!sL%A!sL&\O2S3Bfl!s5&]O2S3CQ30fkfjfifhfgffOOfeQ39fdQ3;fcQ!zn/0!xa/d!xa4e!w^/e!xa5e!xa7e!xa;e!xa<e!xa2e!xa9!tj0f!sg/f!tj5f!tj7f!tj;f!tj<f!tj2f!tj5!zKQcfaf`f_f^f]f\Q2kf]!zKA{!zK,fO2fc!zH0f!zH,x!zH:^O1O2fwfv!zE'CfuftfsQ2|frfqQ!#7H&!zE&cO!#77+cO2S3D!zB4e!sI-`O2S3E!#<:&faO2S3FQ3@fofn!#9I$fjOOfiQ39fhQ3;fg!z?3!xA,h!w>/i!xA5i!xA7i!xA;i!xA<i!xA2i!xA7!sS'j!tV5j!tV7j!tV;j!tV<j!tV2j!tV3!yoQg!#;`&faf`Q2kfa!yo@p+01@!yr,jO2fg!yr0j!yr,|!yr:b!yr${fz!yr'FfyfxfwQ2|fvfuQ3@!yr0g!yO-gO2S3G!yr4i!sI-dO2f!#B'%feO2S3HQ3Dfsfr!#6F$fnOOfmQ39flQ3;fk!yo2!vr%l!x,5m!x,7m!x,;m!x,<m!x,2m!x,5!tA'n!tA7n!tA;n!tA<n!tA2n!tA1!yFQk!#8o&fefdQ2kfe!yFDD!yF,nO2fk!yF0n!yF+p+01A!yI:fO1O2!z:$f~!yL'Hf}f|f{Q2|fzfyQ3D!yL0k!y%-kO2S3I!yL4m!sI-hO2fx!s2&iO2S3JQ3Gfwfv!#5M$frOOfqQ39fpQ3;fo!#4=2!wv$p!wv7q!wv;q!wv<q!wv2q!wv3!t&'r!t&;r!t&<r!t&2r!t&/!xxQo!#7P&fifhQ2kfi!xxDH!xx,rO2fo!xx0r!xx0E!xx:j!xx'Dp+01C!x{'Jp+01B!yY$!#4Q%|f~f}Q3G!y+0o!xa-oO2S3K!y+4q!sI-lO2f|!s2&mO2S3LQ3If{fz!#4_$fvOOfuQ39ftQ3;fs!y+3!wk$t!wk;u!wk<u!wk2u!wk1!sd$v!sd<v!sd2v!sd,!xOQs!#60&fmflQ2kfm!xODL!xO,vO2fs!xO0v!xO0I!xO:n!xO'Hp+01G!xO'Lp+01F!y0$!#3Z%|!xo$!xf$Q3I!xU0s!x2-sO2S3M!xU4u!sI-p!t?%!#GE&qO2S3NQ3K!y`$f~!#3n$fzOOfyQ39fxQ3;fw!x[3cfx!wY<y!wY2y!wY/!sK'z!sK2z!sK'!w|Qw!#4`&fqfpQ2kfq!w|DP!w|,zO2fw!w|0z!w|0M!w|:r!w|'!wn$K!w|'Np+01!}R$I!xA$!w|&G!x;$Q3K!w|0w!wY-wO2S3O!w|4y!sI-tO2S3!u6$E!s8&uO2Q3Mp!~{+p!~r1f~OOf}Q39f|Q3;f{!#>97|!wL2}!wL'g01Ah!}{'Q2OQ10g01CcS3QQ1C!~?/2S3RQ3Q!#j3-3SO3S3Tg01DCS3U!y:+!so&!sT$Cg01EhS3V!sD,O2S3Wg01GFQ1h!sK$;!sC+2S3XO2S3YO3S3Zg01G]!ua$Q1^Q1jfmfhO5!t+/fmO2Q1jO3g01I[fwO1g01K^S3[!tz%Q2kfwO1O2Q1iO2p,8HS_FMTU!xD$Vp+01UO2!$8eF!s%-?Q1AQ!$7l%!zk&!$7A%!$7]-Q!$7X%!sC+EO1!$7f>!$7^%Q1JQ1K!#jr~!#jrZHOJ!yT&IQ1RQ!$4O;Q!$43$!$3{&?!$3{3J!x;$!$0''jg01L8S3\Q1Cf4Q2;f=!#nu%!$1L-2O!vS$UQ1Cf5O2f?!#u9%xQ14O1f@O2Q2NQ2!#oO$EfBQ1W!#Tr%O!w<'f@!sx$EO1O3!s=-Q2kfC!#h9%!sB$!#:-'<!t0/BO2Q1zfBQ1xQ2rO1S3]O2O2S3^!sr7_!t|$OQ1xQ35O1S3_fBO2S3`f@O3!t1&!v+%NQ!$31/uf7O!#}m7OfN!sZ+P!#}m,Q!#}h2Q1wQ1yf!#r&&!#}V/!#rP%!sp$!#}LJQ1|!z_$}fO!#}B/MO:Q1~Q22Q23Q24p+02K!#6q+QO2fNO3O3Q26fUO1Q!#{{%WO2Q1DQ29!#?/%1fIQ2;fJ!#{b+!#{\/2AfI!#zk'!#x4%2HQ!#yW0LO2Q!#yJ&2G!s5$!#x[$M!sG&N!xA%!#x7/[!x>%[Q!#x%2XO2S3aQ2>fXQ!#wL+3aQ1zfXQ!#wG2\!sm%\!s?+!zC+HfXQ!#w8,Y!#w88XQ!#w30Y!sv%Y!#w31!t_+TO!#FQS!#a%-U!#a%Dp+02\Q!#`wM!#`h02!#B>/!~b%TO2Q3?Q!#`R$3AQ3B!zq+Q1^fW!uJ$!#`;8!sN&!#|Q4<!s53!#i20bO!#lX/O2S3c!#a,5!z1+!s+~!s+c2000i233pad!|&$3i243pre!s3$4i254j128!s4$5i263ahi!s3$6i273plp!s3$7i282za!s2$8i293s2s!s3$9i2:3pfx!s3$:i2;4PFXA!s4$;i2<6prefi!sD%<i2=1W!s1$=i2>2jj!s2$>i2?1!ti%?i2@1!sS%@i2A2x!tK%Ai2B1!s1%Bi2C1w!s1$Ci2D2fl!s2$Di2E4arg!tb%E!s+$1i2F1k!s1$Fi2G2i4!s2$Gi2H2st!s2$Hi2I1m!s1$Ii2J2fc!s2$Ji2K2F!sI%Ki2L3x31!s3$Li2M3x30!s3$Mi2N3x29!s3$Ni2O3x!ve&Oi2P3x27!s3$Pi2Q3x26!s3$Qi2R3x1!s3%Ri2S3x15!s3$Si2T3x1!tr%Ti2U3x13!s3$Ui2V3x12!s3$Vi2W3x1!t]%Wi2X2x!t5%Xi2Y2x!t#%Yi2Z2x!sJ%Zg01LU!~MM!#DC$!#IS%fyfxQ2kfy!#GTCX!#7a'p+01C!#W>&!~`-!s>$!#G]/U!#G]9z!#G]&!t[$S!~x&!~i%yO2S3dp+01Rp+01Qp!#Hx$|p+01Op+01NQ3O!#Gg-!tV$!#GG+!s5&S3e!#Gm2p+01B!sO,f|O2S3fp+01M!s8&}O2S3g!s3&{O2S3hp!#IS'p!#IJ0p+01GO!t`$FQ39p+01EQ3;p+01D!#3G+g01NHS3iQ20Q1;Q10O2S3jg01NiS3k!ws%O1g01PLS3l!sI%!u'/!$+^0!#za+S3mO2S3nO2S3oQ1hO4S3pQ1kQ3jO1S3qg01Pl!#=H'loQ2~!$-@'O2Q3nQ1hQ1yp,6RG_stkg01RVS3r!yG$!wI$sQ3rQ1HQ2QO2S3tg01S0S3uQ!#G_-y!#66$vQ1iO2Q1zg01SWS3wQ3vO1S3x!#7=%2zO1S3yO1S3zO2S3{g01T7S3|!uc$E!sy$w!se%T\S3}Q3vQ3x!tN$EQ3xO2Q1iQ3z!s7'!sj$~O<f1O4Q3{Q3u!#Ig/qO2S40Q1j!#<H&Q3wQ40O1S41!t_$[O1S42O3S43Q!tR+!sh$O1Q3w!s[%O1!s?$0g01U>!sn+f1!sI$f0!#DQ'0f1f0O3g01U[!s1$2O3i2[1y!{|$[!s+$@S44Q40Q41!u9&41O2Q1jQ42!s7'2O2S45O<f3O4Q43Q3uQ3Z!u5,3WO1S46!#C@$!s7$XO1S47O2S48O3S49!u@@44Q3WQ46!t<'6O2Q3YQ48g01V>S4:!ub%!sg&!s%$g01Vd!t8$!s%$1wg01WD!yL%Q3sQ3XQ47!sv'7O2OBS4;O<S4<f5O4Q49!u9$T!u9-RO1S4=!s1$SO1S4>O3S4?!u-DRQ4=!t6'=O2Q3SQ4>!s7'>O2O<S4@f7O4Q4?g01WgS4A!xx&tO2S4BO1!#Ap$!xu$BO1O2Q!sH&!{&$~!{&$4C!sM0C!sM0f~O2S4D!sH0D!sH+!uC$E!sA&4>O2S4F!s?$!wi$G!s?'!wr$H!s?$!v$$I!s?'=O2S4J!s?$!xT$K!s?'6O2S4Lg01XLS4M!$;e&<Q1m!~`$4NO2S4OQ2>Q1WQ2EO2S4P!sb'NO2!s?'RQ2E!s7$S4QO2!#>x-S4R!sV&!sd%Sg01Y4S4Tg01YPS4U!s`%f1O3pB0000i2\2Ha!{:$\S4VQ4SQ4T!tA'!t'/!sF$WQ!u+%2SO2S4XQ!tl+2S!tl,TO2S4Y!td1Z!t#&!tO%2S!tO,!tI'[!tI02T!tI3\!{-'kg01Z4S4]!#Sb$4]O1g01Z`S4^!{K%[>S4_Q1Ef!}8$`f1g01[\S4a!#OR$4S4bg01\:S4c!s8$g01\XS4dg01]<S4e!s;']gS4fQ1KQ1Kg01^FS4gg01^fS4hQ!sL&Q!sG'Q!sB$_JS4i!tS%`5S4j!t~$4O2S4kg01`XS4lg01a?S4m!{R$!sG%!$Fb%2S4ng01abS4o!s>$!$DQ7<Q13Q3yO1S4p!#Fm11S4qO2S4r!$N4$1bES4sO7Q3:Q1K!uH$beS4t!u27Q!uI9Q!uD$Q4kQ!u/$cIS4u!s7$nQ!tr%3mO2O3S4vO4Q!t:$!snA!sc%v!sc&1yO2S4wO3Q4l!sB'kQ!v9&nQ4kO3O3!t#&O7O8g01cl!t,,gO2S4xg01dNf0f2Q3t!#Mu$g01e@f0f2O2Q2QO3dg01el!t?$Wf1O3O4S4yi2]4__ffpB212]i2^8__varmap!s8$^i2_5__wit!s5$_i2`4__x1!zk$`i2a4__x2!s4$a!zV'zf0Q2~f1Q!wL%z!#P@&f1Q1Of2!vJ$S4{!#Q_&Q4{!ux$Q1Of1Q2~f2f1!#Od&!{`-`!s+$af0!$ED-LOO3i2b7__arith!tr$bi2c8__sat129!s8$ci2d!s8&30!s8$di2e!s8'1!s8$ei2f!s8'2!s8$fi2g5cstr5!s5$gi2h!s5$4!s5$hi2i!s5$3!s5$ii2j!s5$!sb%ji2k!s5$!t'%ki2l!s5$!tL%li2m4cstr!s4$mi2n4LZB!sB%ni2o3LU!s3%oi2p4LDS!s4%pi2q4LDX!s4%qO:g01fKS4|Q3jQ!#BO+O2O6Q1~!s;1Q1_!s7$pQ3q!$TF$1flS4}Q1N!$D$'hUS4~!#SdOp!#ed&!#jq,Q2kf{!#H@CZ!#H@/E!#GX$B!#H@2EQ2m!$DP$r3ms!$DO$r!#HN%V!#HN9{O1O2S50p+01Up+01T!#HQ/zO2S51p+01Sp!#HV'!#HQ%!th$!#HN%fxO2S52!#H[2AO2O2S53!#H^+AO2S54!#H^6C!sR%5Q3gp+01N!t#&~O2S56Q!#Hl%p!#HR:!#HM$G!#HM%F!#HM%E!#HM&g01i\S57Q1@!$DO,!#5z4<!$@W3!#V@3!#6>-S58!#6K359!s95:g01j?S5;Q1@Q5:O2O3S5<g01k2g01k^Q2QQ57Q1>Q1xQ2uO1Q5;!s4&!su$!sV$=!sI&2E!sD-8!sD%!sA$2Q1ZO1S5!s@$4pO1S5?Q5;Q5>Q5?!sj%@O5S5A!uy$5O1S5BQ2ng01lJS5CQ1;Q!s+@g01m7!$Bf$5Dg01mdS5EQ1!w0$HO2Q5DO4Q!s8$!xK'x!vj:!s2n<Q2w!w,'F!w@3!s$R2S5GO2S5H!uA-p+01TO2S5I!v%'D!s?,N!ul&S5J!sV+,2gpO2S5K!v_1!s\&Q54!sZ+L!so,SO2S5M!t06L!sT+NO4!tb/VO2S5O!wq7!t8+2!wZ12yO2S5P!sM33fO2S5Q!sP$!sR+50O2!s|:5!s|0p+01QO2S5R!u36J!u3+SO4!t+$3!yy>!s_-O!s_+T!u3'tO2S5U!t\46!sP+V!wH-t!wH$W!u8931!sZ+X!tA,RO2S5Y!tZ6K!sT+Z!v?-2!t0$[!wF@3!wF15!yw$\!t16M!t1+]!vv/UO2S5^!u;:g!sZ+_!ta'|O2S5`!t-6I!sR+a!wN%O4p+01G!}]-!|a'!$N>/5bp!#6K6O7S5cQ3rQ1BQ1AO1S5d!t:$AQ5<O2S5eO2Q2OQ5dg01nFS5fQ1NQ39O2Q5eO3d!#VL&PO2S5g!#B['oHS5hQ5<O1Q2P!sM'BQ20g020HS5iQ1EO2S5jO1S5kQ5EQ5jQ3lQ!s?$Q5AQ5BO4O2S5l!tM&kg0214S5m!s{%5lO3dg021e!t]$!uA%!uN$g023SS5nQ1:Q2pg0248S5oQ5>Q1:Q5@O3O3S5pQ1hQ1Ig024cQ1:g025L!s-&jf0O1O4i2s2bspB012sQ5GQ1;g026jS5q!u;%82S5rQ1DO2!u,$rQ1Dg028[g029DQ1>!w|$=f0!|0=!s+%aQ5R!yn&^Q5TO4Q!#3r:!#<d'BO2S5s!xt+tQ5IQ5]O4S5u!z//WO2S5v!{:?3d!{:+PQ5_!#8>12qf|O1O2!#3B:!#>12D!#ns%!sw%YQ!|p%S5w!#30LP!uK+xQ!~}53eO2S5y!sH&zO4Q!~s,XQ5MQ5NO4S5{O4Q!~&A!#@f1B!u/0!t9%hO2Q!#8U$!#7<'VQ5`Q!#5R$S5|O4S5}O4!#C2$HQ!z-%39!t&&5!wj$~O3!}P%3;O5S60!}6$O4O!#JR$@Q5qQ4~Q5cO2S61g02:4Q1N!}S%1R!#x3'fw!#yN%!s3$v!s3/u!s3-!tH&3w!#X&%yO2!x+$!sU-t!sU/5GO1S62!#yB3!$_WU3!sPK!#=jdO1S63!$fo,3nla!uL-!%8Q%!v43!$cG$!sc$4!ug:!#DH3!s2/2s!t`A5!s{-XO1S66!t473!#@z2!s%33!s/3!$v1%6!$_6&68!tV<1S69!t[%:!tJ=<!ua1!s2I!$wW>!s$4!tP$;!y|-1!z?/s!s3,aQ1jfrO!$%$-!s$BQ1rQ5GQ5pfm!#:M&`O1!}g$`Q6!}y$g02;bQ5pQ3nQ1OQ1RQ3wQ1rO1!sA$=NS6<!~%$!$i+'!sJ$5?O2S6=O2S6>Q3oQ!sK4g02=lS6?!#9I$O2S6@!#HR$2Q6>g02>VQ2pQ5>Q5@O3g02@AS6A!t$'O6g02B0S6BQ1!#4++O1S6CQ6=!#l|'OQ1Q!s{&S6Dg02BMS6EQ1EQ6DQ6=g02BiS6F!sS%!sP$3O4O6O6S6Gg02CL!s@$3mQ1QQ1r!#jq&mO2O5O5O:g02E1Q61O1O;g02FW!#R~/:!ud$;g02HEQ60O1i2t1vpB012tg02Hm!#Rm%5pQ3oQ1hQ6Gf0O6!sY%JUS6H!sR%!ub$K1S6I!sA%KOS6Jg02M7S6Kg02M\!vD$7Q!#LD$1<Q1\O1S6LO1S6M!#LL%6MO2O3S6NO2S6OO2Q1;Q2OQ1;f!#pP&6MO2S6PO3i2u1b!tI$uS6QQ!tE$Q1X!sX+Q6Jf0Q!sk$6PO3!sP%!sM'!xp+W!sH$O2Q6Q!vV$;Q6P!#sS&Q1OQ!xg%1XO2!sO&S6RQ6A!s_+6!t;'R!t4$e!tJ+Q1X!tK,eQ!uy$ND!vC$OgS6Sg02POS6TQ6KQ!#@1'6NO3O3S6Ug02Q;S6V!sD$>!s>%!t9+UQ6PQ1;eO3Q!#Wo,Q!#WjUCp!$>P,!$PR&kf|!#WmC[!#Wm/F!#Wm$C!#Wm2F!#Wm%!#Wf$S6W!#>G<!s+%aQ!#Np'!#AG,uO4Q5vQ5wO4S6XQ3;Q5}!#Fv$HQ!#FW$G!#FW%F!#D<&Q!#Uw8!#81-3!s;@!s%$6L!#54+S6Y!#5G2S6Z!s95[Q!#Ur$6[!{0%\g02ReS6]Q6T!#Up+17!#Up-!sn$!#UR&>Q1W!sA-Y!sA&6NO4S6^Q5BQ2n!vN&!v'&!#B;A!{8%5DO4S6_Q5UQ!#Au'!#Ad&|O4O4S6`!vq%!#:S5!vG'!$r;$S6aO1S6!$0;'S6cO2S6d!wP8O7Q3rQ!#Jv'6\O2S6!#Jv'Q!#Jq$5bO2Q6eO3dQ!#Jf&Q5hQ6\!#Ja-!#JI4!v,$O4O2S6f!#JI&Q5m!s^%6f!#JD$SQS6g!~S$;!#BS%!v^+!s+<S!zF,OQ5x!#HgFCO2S6h!w/+i!{$$J!#U@0XO2S6j!wq:\!#H\+V!#H\4}!#H\NE!#FS/!#GB$!xQ%k!yGGf0O2S6l!u@&m!yI$L!#H@2!#K=%6n!#H@RC!tk0Q!~E&!#Kr'zQ5`!#J]&6o!#R?&IQ!yu%H!yu&G!$75,2i2v1tpB012v!#5s$f0O5Q6H!#5t/6WQ!{G'!zh:Q!#b3;!#AY4!#C74!s+%o!{z,!#qS3!s$3S6q!#32&q!#32$rg02U8g02Ud!#aX&{!~i-p!#3+0xQ2[!#3L-1n!#ax0<Q1YO1S6sO1S6t!~/,!%%1$O1S6uQ5;Q6tQ6u!tN%vO4S6w!#3i%!~m+H!#=f$VVS6xQ1:Q3hQ2|O3S6y!#E:9!v+$!$<:2S6zO2S6{!sZ6!#3P-|O2S6}n010!s#$20000S6~!#3aGrO2S70!#3a16dO2Q70!#3a3r!#3aAw!#3a&71!#3a/rO1Q71!#3a$W!zq%!#3[0!|r;!#6z%!|W&!|F'!{I-f0!{H<!{C$[!wQ%Q6y!#Q$%6dQ5oQ6t!s2$vO3O3!s?-~O3!vd-101Q6~g02XjQ6yQ6cQ6zQ6|Q5B!xn$v!#Db%6zO!$-<&6|O2O9O4Q6HQ6yQ1H!#[3$f!v~&1HQ!x|&f!x|$f0O3Q1H!sA056!sA+g02ZUS72!#@<_Gp!$^1'p!$Wz5Q2k!s3$!#@KC_!#@K/J!#@K$G!#@K2J!#@K/!#9'E]Q!#h=3Y!#7X+DQ5M!#6P$73!#9FFFO2S7!#h0'75Q!#9/+D!#[}&S76!#9W0[O2S77!t$1_Q5PQ5t!#9I3!vJ'!#9LKH!#7_/OQ5T!#g1>!{U&!uT:DO2S78O2S79!sv$!#9T2vQ5x!s<%!#9QNF!tp0y!sT-Y!vN&:!vL/ZO2S7!t~+iQ5`!#=H%!}I'L!}$%f1Q6{Q!#4D2p+01K!}c&J!}c-4i2w1KpB112wf1!|:1g!#68$7<!$N~$!|x%2{!|a&EQ2{!#K7%2|O2S7=O3S7>dS7?Q7>Q6IQ1EQ7=Q!$5n%Hg02\6S7@!sZ&54O2S7Af0O2S7B!t0$i2x1z!{#$xf1Q2{f0!#Jd%HQ!s]+3eO2!tR$S7C!s[$g02\SS7D!t<$A!t<+Q7@f0!sO&E!sO$!t#&!v$$Ag02\o!s0'^_!s0$!%9S$S7F!tD-!s?$!sm&G!u}%!~M&<!t6,1!u;%H!$RE%>!$%Q$!$2i%7IQ2>!sI'J!s[,!sJ$S7K!s[$S7L!sU%Q7LQ2>f3f!$&4'g02`C!sf%f1n20!xD'1!xE$!$3W&Ii2y1n!s1$y!tp&7I!xD$!s+%y!un%CQ2{f1O3S7MQ2>!s8'O2!#NXbKp!$E'0p!$la2k!s3$!#5BCc!#5B/N!#5B$K!#5B2N!#Ng07N!}'7!s+-76!#5B&S7O!|_,]O2S7!#tE-v!sJ&QO4S7R!#5KDJO2S7S!#5K'T!t%,\O2S7!#3V-^!sJ&VO4S7W!~5/_O2S7X!t81tQ5PQ75!#5[7EO!yN$Y!#5^JL!{;%Z!#3o&7;Q73O4O4S7[!#5dXHO2S7\!um+]!#5d1!#7x+DQ5I!sK&^!#5uTJ!u/%_!u/+9!sW-O!s~&`!vi/^O2S7a!t'>p+01GO2S7b!u4+cQ5`Q7:!#K8%7dO4S7ep+01PQ6{p+01O!#63%N!#T[J<!#H833!sJ4!s%2l!#E$'7f!#EZ,7!%rK&7!%rK,S7!%r='!s9,j!#Hi%7jO2O3S7kQ!#Tp2m!#HJ-!si$!#Hj+!$'_-!tB$!sj$l!#^<+7fO1S7m!#^4%7!$;K$7nO4S7o!#U9/!s+57OQ7P!xX91qO2S7pO2S7q!wT&rO4S7sQ5KQ7WO4S7tQ7XQ7[O4S7uQ3;Q!wf%v!wf%3c!wf8O7S7w!#H9/7kO2S7x!#H92{O2Q7x!#H927k!#H9@!uh$!#H9$y!#H9-!s^$7yO3dQ!#ToR7:!#4N+zQ7aQ6m!#BRFKO2S7{!{0+|Q7PQ7`!#BA0`O2S7}!so06iQ5PQ7c!#3d7F!#3d$~!#3dJM!}[$80!}[+7Q!~J%S81!#3dXIO2S8!#AM&!#3a2UQ7V!#3PT!%cn$8!$%M1!t@+EO2O2Q7QO4Q!#7/'7]!~v$3!~v&8!#BA%Q!z3&P!z3&O!#Le3vQ6SQ6TQ2p!#dV+7nO3O3S85Q7p!#ky%85!vi+Q1R!|a$S86O2S87!sK96@!}-%2Q87Q6!#l4&7nO3Q!#l/$!sD$6Q!#l&'6CQ86!#kz0!sg%S88Q!#ku$88Q86Q!#kp+7m!#kp'89O5Q6Hg02`cS8:!#>[+7NQ7wg02bIS8;!#=\&RNGQ1E!#>cBJp!#>^:p!#?o$k!s3$!#>cCb!#>c/M!#>c$J!#>c2MQ2mQ7w!$`X+_!$?007Yp+01^p+01]!$>y%78p+01\p+01[p!$@L$|Q5GQ6PQ5sQ7_Q7SQ31Q7ZQ7b!x,-^!$XJ$8<O2S8=Q7\Q7!yC$!$|i$p!$aZ'p!$?o'!$>3$!#4p>8>g02dGS8?Q1D!#3K%!#5N9O6!#6~S8=O2S8@!#3?$8AO4S8B!#6s'8C!#6s'8D!#6s'8E!tK;!#;]&!s-'!u%%!u+$!#G%%8F!u59O5Q2nQ!t$5!#Cl%!v2%8?Q1B!$=S$8GQ1DQ8F!s}'H!s}6O4!sz6!#48$3;!ss$AQ8GQ8H!sk'I!sk1O3!sf1!$%N$!wv$O!se$;!sh$I!se'J!se-O2!sb-O2Q3cQ3c!s[$!s^$8J!s['K!s[%O1!sV%!$2,$!%1G%!sU&?Q8K!sU'L!{'$nQ7vQ8EQ3r!sD$!#JO&2nO2Q8?g02dd!vE&MQ1?!xm'uQ3;O3!s4&!x>$O3Q7dQ7dQ8?!v$$MQ1?!t8'!#Gp&7u!#8O'8DO2!v\,8M!sZ$N!sW'!$,I%O1S8PQ8PQ7u!t3$r!sO$O!tq&8P!tq$!s:$!$>j&7tQ7X!tg,C!s4%7[Q7[!tg,8M!t6'Q!s]+!tg,CO2!zh$X!tg-Q!sW'RQ!t_&tQ8C!t_'R!t_-S8S!tb4sQ5K!tb,B!s4%7WQ7W!tb'!tV+s!tV,BO2Q5KQ5K!sv'!tJ+sQ8BQ!t66OQ7PO3S8TQ8TQ7rQ8A!tp$QQ8T!vH55DQ7q!td+5DQ8@O3!~&$D!td35DO2S8UQ8UQ7qQ8@!s|$RQ8U!s|%1;Q8G!~a%O1S8VQ8VQ7pQ8!$b{$;Q8G!v>'V!sW&!#9@&6CQ1qQ8<!#UZ%1;!sO&6CO2S8WQ!$js0p!#7m%2S8X!$jv&Q3wQ8XO1S8Y!$iu$8ZQ!$j\3Q3}Q8XQ8Y!t6&8Y!$jW+~O<f;O4S8[Q8Z!$jO2{O2S8\!$jO18\O1S8]Q42O3S8^!$e}B8\Q8]!tG']!$iT'45O<f=O4S8_Q8^!$iL%49Q4<f?O4S8`!$gO+4?Q4@fAO4S8a!s3$A!v10H!v1%bO1S8c!$e^+8b!s>%d!sV+!sS%2S8eO1S8f!sQ-e!sQ%gQ4EQ4FQ4GQ4HQ4IQ4JQ4KQ4L!si'Cp!#@f$S8hO1S8i!si-h!si%jQ4OQ4RQ4VQ4WQ4XQ4ZQ4[Q!$bU%kQ!$bM-Q!$b=$!s^$kQ!$a|%!$^9Gk!$^9&pO2S8lO3S8mg02eQS8n!sJ'!sP2]O2S8oO3S8p!s9&!#<L$q!$^Z'Q4xQ4ypB212]!s+$^!s+$_pB012`!xO'EQ1Of0!tH&rQ1O!s6&!t-$s!s{$O!$zZ$`!$\[$O!$Zc$b!s+$c!s+$d!s+$e!s+$fS8!$^[$g!s+$!$\s$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!$_N$q!ti'qQ8<O3S8ueQ8ueO8O8O8!#4T%5DO2!s7-GQ5KO2!sD+7W!sD%!sB&7X!sB/[!sB03;O2S8v!sE,d!sE,1?!#:C%!s5&;Q3c!s3+A!#;{$2O8Q!se'!#C&$N!sI+!$xn+2O8Q2OQ4~Q7wQ8>O3ef:p+01_p!#B='p!#B49p!#A[?p!#;Z&!${y$p!$Y=?p!#E+9DQ42!%:T&p!%DH7!%#,+g02f8S8w!%qK$p!$S,%2<Q2VQ1_Q21Q3!$e,$E!%8K'O4!s@5AP!%9\$AP!$fp$8x!sL7Fp!sL%Fp!$$J0<Q!&%3&O1O1S8!sh$z!sh61B!#IS$!%:8$O2S8{O4Q1kQ2!s^$|!$9B&S8}!%:O$!uF$3S8~!uI$!%du'!s>'90Q!%KW&!s9$Q2^!$?R,!&#T,!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!$=9FS91O4S9!%`=+!vM$!%[H+S9!%B2$:!sA,!&+[294!sH32VAQ!%Iv/4S95!wW2!$B72!#\Z7!#\Q06!$CT%S9!&SO1!s$1S97!v$&6:!&+},98O4S99!tR/69Q2gO4S9:O2S9;O2S9<O2S9=O2S9>O2S9?O2S9@O2f\Q8wQ8~Q9@fXQ8wQ90Q9?fT!s1$2Q9>fP!s1$3Q9=fL!s1$4Q9<fH!s1$5Q9;fD!s1$9Q9:f@f?!#oQ&!s$'!%Iv~!%IvY!|Z%JefvQ6IQ1IfzQ1I!v],O!%IK1f0!$DC/4i2z1lpB012zfuQ!%Ic$z!sG$CO1S9AO3g02fSS9B!s@$O2O6Q!#AE$!#@&$!#?r$!#?b$8cQ8dQ8fQ!#>k=8iQ!#>FA_Q4]g02g1S9Cg02g]S9DQ1Eg02hFS9!%&C$2h!#=O$!%C@%2S9Fg02iPS9G!s>$bQ1c!s>%HO3Q!s;&cO2S9I!uG$j9S9J!v#%4]!z6%K!#?`'!#?V-d!$wpW8nQ8q!#>x%S9L!$xl&Q9LO8!#?0If0!#Dr$9M!s6&1!s6$!#G&$!#?%&!$QE&Cp!#\`%1f>O!$s,$!#?9;!s+$!#?6f!tJ'!y'$!tl%e!#?Q&U!s>&!s<&!yG;!%,I'~O2S9NO1S9O!#De+!s7%PO2S9Q!#FV2I!xL%RO1S9S!sY-R!s>%T!#FV/IO2S9UO1S9V!sQ-U!sQ%W!#FV<!zc;!#F$2!%%'$!#E{I!%#^'!zw&XQ4l!yD,!y4;!u-$!s[%Q42O2f!$wP$!xT~g02jep+01DQ1WO2g02kES9Y!xP%!s>+3S9Zg02keS9[Q9ZO1O2Q!sK/E!sK&\Q9[Q9\O1!%Ud-p+01F!sG&]Q!%Uj/!#Av&!%UT+S9!%U#1!sd$O!%UvB!sL%2Q1z!t<%!%Ut$!sp:!%Ut&3_!s]+!t'+!t,$f0Q9]!$#M%1W!s+$!#6g&R!$\C-!uq$!#>%-!#QT$!s60C!s6-!#`h%!$\L&p!#s:$O!$\O0p+01B!s6+!$\J'!$ZOM!$Z='!$YI'!$YA'!$W~'!$V]-!td$f0!tT4A!s6,aQ1jp!%D&$!$VjL!%nT$!}A$f!{k$_Q2>f1!%4E$9`O2S9a!%A$/!v%$!#U,$2>f3!$+?%!%\F,4!%\F'!y=3f4!y:D!&Yh$zf4!y48!sg%!y1,!&Z>'!y--!$-J$i2{3LDX!s3${i2|2H!%N1$|i2}3LO!%N`$}pB012@!yO,Q!yO3!y??!xr1!yO8F!yO8A!yO~!yO2!$`,,!y0%!yC0f~!y@ZQ1WO2Q4YO2!y1/Q1W!y2/Q1W!y3$g02l>!y5+!sd&3S9b!y97!sj$!#3p-cO2S9d!y@6!tR%!#9:%!yB6!sp&!yC,!sW&!yD/Q8wQ9bQ9d!#]o&W!s:&^Q9!$s0$!#5Y0!uC%XO4O4!$2o%w!s+${!s+$|!s+$}p!$<N$fyfcf>f3O:i2~1e!sB$~f0O1Q9[Q9]O1g02nVS9e!#7&/G!|K<!#47$!#6bFG!#6b'G!v8&S9f!ss:!#6e0G!v?1S9g!v-&fQ9g!#`t5G!#;~$h!#`t-9hO1S9i!#`t$9j!#`t89hQ9i!w;&9!sb$!#`t+>O4Q9j!#`q+9N!#`g-9P!#Bk%k!#`_B9NQ9P!t2'PO!#`_/@O4Q9k!#`\/B!%I&-!#`Y$DO4!#AQ-!~O%2S9lO!%G-,9lO!%Gw1p+01L!v8%m!sP0m!sP0!sM%2S9n!sK0n!sK%!#A?Pp-!%K~$!#AE1!#GeCg02o0S9o!#H%Z!#Ay%WO2S9p!%?b&6!#H3'!#I&Xg02oTS9q!t+&2{O2S9r!#Bt&!t&C!%C7U9pQ4lQ4k!#JE'sg030;S9!sr8f3O6S9u!tY/!tBWX!tB0!%E$E!%Dr&]O2!%Cl,O8!#L6Bi304__p1pB0130!y@&!#=A$0Q1WO3g030_S9v!#sX&>f1!#=l%!#>W&2O2f3!s7,!#=A%3!#=A$3!#3k'w!#M%'!s+/!%Bs%30f0!$>s%!%Kv%+01Wf@fCfsO!%As$!#Gi}S9xg031<!#5l$9xO2O4O3i312NZ!v7$1f0O1i321sn200113201021112~1112!v|$32!&&?$!#M[;9OQ9QQ9SQ9TQ9VQ!#L?V!}{VQ9s!#R5+s!x}CS9y!xo$=Q9_!wj/S9z!$Ck$[!#5>%!s[$!wY~!%oi+fk!vp~9yQ!uP'Rfz!#TA~!#TA%!#Z1~!y674b!#Xr`!#q7'nO3S9{!#3p+2DO2S9|!#5l'}!y|,}!y|C!s+$aS9!&vv%Q1zQ1Of0f1O2S:0!%z;+Of1f2O2S:1!s:$!#3;22aS:2!#YS+Ep!%>r$O1S:3!x@%yO!%Mq$!x@~!tw%!{|$!tW0C!tW%4O2S:5!u5$e!sQ/!&u4$!$jK%:6O2S:7!sL&!y9~!#3FV!#9rK2EO2S:8!y$':9!y$+:9!#3~C::!xw%f0!&#p&f1!s0$!#44/:;f0Q:3fx!}`~!}`'1zQ:4!tQ$!x#$:6!s2&!#8,~!#8,U!#][E2GO2!#@R0:<!wb,<!wbE=!}[&2G!#hd$!s0$1!wb3>!#6F&w!#6F~!#6F~!#6F|!#68/I!#C&'S:?!wO,?!#65I:@!#65+:0!&0d$1zQ:1!s1$!#5{6A!|D$!wc%v!#5i~!#5i+:5!t\$!|I%7!s2&!w{~!w{[t!#Aj:!#5MFn!#H9'S:B!x7,B!x7KC!u-&2<Q2=Q1z!#;I&D!#Gt$9_Q1z!#;I&E!xI9Ff0Q4>p+01\fu!xI~!xI'!#Il&!#QV&:G!#VL%L!%st$2eQ2<Q!s<-!&8+$!#65~!#65X!xg\!#Q1+L!#N&,S:H!xo,H!#6QDI!xf,2>f0!&;/,!#e:'LO!%i41S:J!#6a$Xft!#6a~!#6aA!wx~!wxy!#6x+x!wx0K!wx,K!wxEL!}`1!ss%!}^/!s8&!wx1M!wx%Wfs!#x>~!#x>&!}S-!#`v-!&@Y$!}:~Q:LQ!ua'Zfr!ua~!ua7J!ua+J!ua'fa!#3w~!#3w~!#3w6g033>Q1EQ:8Q1:!$@:'S:NO7S:O!{,,O!{,EP!#4#2!&FO$9a!zv1Q!x;%Tfp!x;~!x;&OtO:O5OD!s4$wi331HpB213!#:l$w!s+,3!#ju%Q2!$u?$<!&IV$!$xb9Q7B!sF$!sZ$!$xC4C!sc&!$x'4E!s]/!$wy$Q!$w_-G!s`%1!$wR1H!s=%:E!vh%S:RQ:D!sC'K!sC$S:S!#_-%:SQ1zf2f3O2S:T!s;%g033a!$w4C!&5J%!tM&:R!wx$[!s+$@Q7MQ1zQ2{!#Ph%!$vy/7NQ!$n<'}p!$n<\!s8'!$mO/:U!$8F3:V!$mO%:VO2O3S:W!$mO3l!$mO-!si$2O3Q7lQ7nO4S:X!$ln;!$v@-7TQ7q!$f:&!$\L%!$\I&!ue%!$_5%!$;%06a!t|-2S:Y!v18!%5o1:WO2S:ZO!$l\1}O2Q:Z!$l\2:W!$l\@!uV$O4O2S:[O!$l\,!s^$:[!$l\P!$lK$!$Tv'6j!$iZ%S:\!vI-|Q6l!$l6&7}Q!$jf&!$hQ+!u}%!$hQ>!$h8$!$fB%!&`_$DLOOPg034A!'oW~!'oW~nlt!u8$6!$h\+g037_S:]!u'2+01`Q7~p!$KL'!$f^%6hQ83Q7{Q31Q80Q7\Q82Q7bp+0!#:C$!$KREEQ42f!$xf$OM!%%`VLp!$L#?!$/h+!$i{Ad!$i{/O!&kI%!$i{2O!%7|E!z;27q!z;Y!#7+$!w>87!wY$!$Oh$!wK5p+01X!wPUOp!wU+f]fv!#z{5!%%`$:^!#z{-:^O1S:_!#z{$:`!#z{8:^Q:_!#yo%:_!#z{0<O4S:aQ:`!$\q2|O2S:b!$\q1:bO1S:c!#{8$:d!#{8B:bQ:c!tG'c!#{80>O4S:eQ:d!#{;/@O4S:f!#{>2BO4S:g!#{A2@O2S:hO1S:!$[V,:!$[V$:j!#{G2J!s>%kO1S:l!sV-k!s>%m!#{M/JO2S:nO1S:o!sQ-n!sQ%p!#{S~!#{S-!#Z~Ar!#_G1q!#z%Y9uQ:N!#y4D:q!sM$!#x-Dp!#w~-1z!#A:$2Q2<f2Q9`!#w\'2{!&=9$>f2!#D@%!#wN=!#HG'U!~x%UfAfqO!&:2$!#Ij~!|%%!zf%!zV%!zF%:iQ:jQ:lQ:mQ:oQ!y&U!y#v!#}'/z!#Q,'!#~T_!sz%!$Dq,!sS?8q!sS0O7!$KXF1zf0!t}$Q!&Ad&42!#55$42!$dY$:r!#R@0!#q5,!~:&!#CL$1f?!#Ol~!#Ol0UQ!#7>0!u+%:rO2e!$n$88W!ycf!$f1fO8OSQ4~Q!#?M6a!%/c/GO!&`b%`p!%#V$!%#<%!%,f2!#\6$!%,V'LO2!&>V6!&qG$82Q7S!#;l&p!#;fHFQ42f!&@9$f0ONg039[!#Ez%1!&|V,D!s:8!#MC$4~f6Q!%%q'g!&A{8p+01M!uj'fp+01e!&A{/!u\+!%%]%2~Q42!&su%1O2S:sO2S:tO!zs$uf4f3!%&O+7S!vT3R!vT1RO2S:v!vW7T!sO1OO2S:wQ:u!s9,PO2S:x!s6,!%DW%!$h|7p+01Y!%'7$X!%#6%WQ3;f0!#HF,!$a#$!$gL2Q1^Q1qO4S:yQ8|O3S:zp+01Vf0!sW&X!$EL%!s8,9Q!$a%&f0!$[s1!$[V$g03;AS:{Q1CQ1}Q:t!$iM%O3!sF%Q2;f1O1Q1|!sH&42O1S:!'5H$!$CM%!&~s1!$HO2!#3T$f2!$B3'!$Or/!$:|'!$>y-f2O2f1O3!&y|%OQ:s!$S]+!$py$!s$0S:!$HH$!#S4$=i342xqpB0134i352a3!s2$5i362a2!s2$6Q!%YDa!w/$!$mQ<!$wI,!#HF@f!#HF/Q!yO%N!#HF2Q!#HF/f1O4f0!||8:}!}#,7!}#,h!}#=N!}#'g!t]&!}#-3!}#>!w=$~O2S;0!wI$;1f5f4!}#-{!}#3S!|V1SO2S;!#4X7U!sO$:xQ;1!sU,QO2S;3Q:wp!$rk?!|h%Y!|h&XQ3;f1!|h6!|I%Wf1!|I2!s8,8Q1Nf1!#;]%!|P$1!|P8Q!|K+;0!|K%D!|K/2!|K+!|C%D!|C;9w!|$8M!|$23O2f2!|$/~!|$>!{KcUp!$vA?!tq&O!{KDm!{K0X!#Dq&!{K2X!{K18!{K$!{1%9!{1,j!{1=P!{1'ip!{Z%!{1-5!{1>!'RP'S;4f7f6!{',!z<+MO!&TB3U!{51U!#<d8!'&F$:vQ;4Q;2Q;3p+01ap!#=k'p!{/1!z}%[!z}&ZQ3;f3!z}<Zf4!z}2!s8,!z}$!'C\/4!z}B!v0/5O2S;5O2!$Of&!{7-5!{72G!#8TH6!#8T$6!#8T>P!{R26O2f5!{R-;5!{R?!v8/[f5!v82!s8,!v8$5!v8/5!v8N6O2S;6!v8'H!v8/6!v82H!v8I7!v8%7!v8?Q!v827O2f6!v8/6!v8<!~bcYp!#DS?!to&S!'4MC1!~b0\!}_%Y!~b3\!~b1<!~b%!xE']f7!xE2^f8!xE/8!xE/8!xEN9O2S;7!xE'K!xE/9!xE2K!xEI:!xE%:!xE?T!xE2:O2f9!xE/7!xE=!u|/_f9!u|/9!u|/9!u|N:O2S;8!u|'L!u|/:!u|2L!u|I;!u|%;!u|?U!u|2;O2f:!u|/8!u|:!{Ac]p!#Hd0p!#M&0!tm&W!{AD5!{A0`!{A%]!{A3`!{A1@!{A%!x1'af;!x1/<!x1/<!x1N=O2S;9!x1'O!x1/=!x12O!x1I>!x1%>!x1?X!x12>O2f=!x1/9!x1;!uh+=!uh/=!uhN>O2S;:!uh'P!uh/>!uh2P!uhI?!uh%?!uh?Y!uh2?O2f>!uh/:!uh8!zqcap!%:iA!tk$[!zqD9!zq0d!zq%a!zq3d!zq1D!zq%!wu$?!wu/@!wuNAO2S;;!wu'S!wu/A!wu2S!wu;3^!wZ8\!wZ+3`fA!wS/;!wS96I!#v`%2op+028!#E1<^!#E1%27p+026!#E1/C!#E1=!&X/%O2S;<fEfD!#E15[!#E14!'zc,!s5&!#E16e!sL1`O2Q;<!s6,a!sC/_!xP%op+01np+01mp+01lp+01!vY$j!#EO$i!#EO%hQ3;fA!#{W,4~!zxce!u@$p+01bp!#G%5!x1&_!zxD=!zx0h!uN%e!zx3h!zx10O4!s0%Q5E!#YI/9!#<P$3!s%C<Q!&UW?;=O4O2S;>Q1BQ21O1!#sE5!yY$S;?!#sE-;?O1S;@!#sE$;A!#sE8;?Q;@!#q|%;@O!#sE/UO4Q;A!#sB1p!&o=%;B!#sE1;BO1S;C!#sE$;D!#sEB;BQ;C!tG'!{L$!#sE+WO4Q;D!#sB/YO!$oW3[O!$oW3YO2S;EO!$n`,;EO1S;F!$oZ4!%7M$;G!sS0GO1S;H!$o]1cO2S;I!sN0IO1S;J!$o`\!%9d%Q9CQ9D!yA$!%8x$dO2S;K!s:'HQ9IO3O3S;LQ!%9+1;MQ!$_8j!%2v'3!s%I<!zo$7!zo=!zu'NO2S;O!$K_/!$pz`n!sr$!'2a$kQ4rO3S;P!t$2g03;`S;Q!#uc8!$p184O6S;R!vEG;=!$W`$8p!#om,!$MtHp!#v7/EQ1zQ;!#[J$1zf2Q!'2q$Nf4!s?$=!'2t$1]!#8-$!#v:82a!#v@/qQ97O2S;S!'`<,3GLO!'2q$!$nr~B!%7]$3<DQ2NQ;S!u9'^!#::$TO1S;UeQ;Ug03=cQ1N!#N0%ifC!%qD$_g03?KS;Vg03@kQ5!v?%]O2!s1'pO2!xO$EO1!s-+;>O5Q1kQ;V!{x%Wf;f7Q8!#^$'!#iI$^O3S;X!s:-qQ1qO3S;YQ2<Q4T!s+&;TO2S;ZO2S;[O2S;\O2Q4TQ8wQ;XQ;\!%&P&^O2S;]!s=$YQ;[!s='q!%#_$4TQ;ZQ6H!s2'TQ6Hf0!%I9'6HO4g03BK!uk$:zQ;WO3eO9g03Ck!#Hx%!v1';WO5g03EMS;^!vO,jfD!%MT4f`f<Q6IQ10Q3YQ10!ub$N!#@'$!sT&!'L/$2!u6$!yB%!s?$O2S;_!u_$!$6K%yg03G;S;`!sj7Q3YO1S;aO2S;b!v%&cQ;_O2S;d!sj$!s\548O2S;e!sT&f!sT&g!sT$g03GfQ!sa$Q!s9$g03HOQ!sz$Q!sR$Q3|!|;,1Ef!#kH$@!s4%Q1Eg03I7S;h!$W<$0O2S;iO!'<u$!$?{&;bQ;eQ4:!sn'!s%/O!sz0!s19!yJ%!%nF$!t>$U!tI+J8!$m#$0O2!&rZ'I!ve%!$7z%!vV$rQ1E!w4&Q;aQ48g03J\S;j!'N<-Q!'N4%!tS90!y~&!x6'!s>%S;k!'O;$Q4;O<OB!{U%Q;]O<Q;hQ;_O1O6Q;hQ4T!s0$!#>s4`!#;I$l!#>s/lO1S;m!#>s%n!#>s9lQ;m!#=R&m!#>s0WO4Q;n!#>s5XO2S;o!#>s2oO1S;p!#>s%q!#>sCoQ;p!tG'p!#>s0YO4Q;q!#>s/[!#>s4]!#>s4!~O$r!#=v/rO1S;s!#>s4!%ha$;t!sS0tO!%/O2eO2S;u!sK0uO1!#>m_EQ!#>1-^Q1E!%Iu&f!s632!%i9%3O2S;vO4O4!$vqfj!u|$ZO2S;wQ!'Hg'k!#=og!'LY$!+c]%2S;xQ4lQ;w!$-bI!#>'P5O6S;y!uiG;xQ8l!u^2O7g03KA!sb7O5S;z!#>NLi374__x!#y4$7!#>\3!$y{&2Q1yO2f0O2Q:T!#6_$f5!sB&3!%l_$;{f!#Q$$4T!#>iA7!#>o';f!$ES%!#8Y%p,3H!s+%APO6!t|$!$Sg~4Q3WQ!++O-O6!#9356!#:Q&!#:D'eg03KeS;|Q:z!sK+3eO!'y3&!#;e5O4Q!#<1-kfE!%c%1fef=!#5s5a!zI%}!#5s/}O1S;~!#5s$<0!#5s9}Q;~!#4R&~!#5s0XO4Q<0!#5s+;E!#5f-;F!#5^$<1!#5^C!sS$!t2&F!#5^0ZO4Q<1!#5^/\!#5^4^!#5^4\O2S<2!#4d-<2O1S<3!#5^4f!v;$<4!sS04!#5^3fO2S<5!sK05!#5^c!s%&!#MV7!t?$6!s:1eO2S<7Q;LO3O3!#M^1!#6P2!s+%_!#w^%S<8f2!#6U&O4!#6g+_!#tu&<9f3!sG,!#6gbnQ8n!#5c&=O2S<:!#6\g!%/Y&<:!#4{$!%/K'!s}`!#O@%!t|%!v&$;!s}g<;!#OK+;xQ!']F$!#8U^!$GM@!${M$!#8='o!t<,!#9597O6S<<O7Q!#8:&!#OfO7i384__x4!s4$8i394__x5!s4$9!#8R6!s%$!~W$f1f4!#bR&f1!#yZ$!%3^%;!#yi$1zf6Q2~f5Q4q!#h%'!#6P%f4!zn%=Q1Of6!#Pg%f9!#9'8!#97B8!s+$9!#Q40p,1AO2S<>Q4>!#Q8'Q4=p,1Af<p,2HA!#QF-:!v@$!$Bj~!#9F/1A!'md$1^O2Q<>!#9E&Q!#9@%!sE%!#9?,!#8s2O4g03MNS<?!#9A+lfF!+65Dp+01i!#e~%!+yt-<@p+01Qf>f:!#9s5!&/L$<A!#9s-<AO1S<B!#9s%C!#9s8<AQ<B!#8g%<B!#9s0YO4Q<C!#Hh5ZO2S<D!#Hh1<DO1S<E!#:0%F!#:0B<DQ<!#M=%Q<E!#:00[O4Q<F!#:0/]!#:04_!#:04]O2S<!#`0/<G!#9[/!vM&g!vM%H!sP0HO1S<I!#:01gO2S<J!sN0J!#:0a!%@/qn!#G~9!#5KO!#]dC!'kp&!#F_5!#50%!#]jV;i!#Ex%!#4V&2Q1pO!'i2%!#3p0!#]Z78x!}W$!#El%AP!#Ef%!$Tx~!$Tx$!#ER0AP!|_$h!#Y&4AP!u@+!#3B'!sU%g03O<S<KQ<@O1O1O3eO:!#to%!#3+%<@O4Q!#3F-mfG!+C11p!&s^%!#3,,Lp+01Tf?f;!#3,%;G!~s+;H!~k&M!#E`9G!sI$!#DT$H!~k1ZO4Q<M!#E`,r!#E`/s!~V&N!#E`CrQ;s!t2's!~V1\O4Q<N!~V0^!~V5`!~V5^O2S<O!}\0O!~V7!$`]$<P!sP0PO1S<Q!~V2hO2S<R!sN0R!~VW!~P7!$Z8-!#@%l!}Y%8m!%+Y&@O2!}a%!#hJ'!$YfAm!sS$m!~61!$YiD!{q-Q8r!tF$Q8!xG$zQ8rQ8r!~&/!&>NK!s+$!}ZlQ1q!{L$u!}X2Q1q!}V3!sQ&<KQ<L!}O3!}5$<L!}M2nfH!%p#2!%n_/!#^w$!s60_!s6-!#>C%;J!%op3^!s6+!%vA~!%vA/p!$&^$!tW2]!s6,!%vD&\O!%p&MS<Sp!%]e%<!#@K5d!}L%T!#@K/TO1S<U!#4^%V!#@K9TQ<U!#?&&U!#4^0[O4Q<V!#4^+<2!#4^-<3!#4^%W!#@6C2Q<!&}4&<3!#4^0]O4Q<W!#4^/_!#4^4a!#4^4_O2S<X!#3d/XO1S<Y!#4a4i!v;%Z!sS0Z!#S@3iO2S<[!sK0[!#4^~!#4^j!&Kg2QO2S<\O3S<]!#y`6<Q2!,[6,S<^!#5;W<]!#5;^!&LX$!tw$_Q<^!#5E0<_!#5E~!#5EK!'WW$t!#5E3R!#5E4R!#5E&S!#5E2HQ1RQ<SO4g03PbS<!&Bm&ofI!#sz%!&@@$f5f`Q3t!s^+I!&@W&Q!sY'20fJ!sY'97Q98f6fb!sY/J!s=%!#6X021fKQ2^Q91fsfCf?!#3A%<H!#3/'<I!#3#%a!#3#9H!sI$!}s%I!#3#0^O4Q<a!#3#,X!#3#/Y!#3#%b!#3#CXQ<!&YI&!}w$!#3#,`O4Q<b!#3#/b!#3#4d!#3#4bO2S<c!~,0c!#@_6l!~|%d!sP0d!~|4lO2S<e!sK0e!~|~!~|{2]O!wZ$f!~y,2\O1S<g!~eYf!~ed2]O2S<hQ<g!~e2h!~e~!~eL2^!{q$s!~e32^!~e4!sQ%<KQ91!~e3!}:&!~e$RR!}T,2fL!&NV&fpfDf@!}V'P!}V,Q!}V&i!}V:P!sI$!|J%Q!}V1_O4Q<i!#V|5`O2S<j!#V|2jO1S<k!}k&l!}kDjQ<k!tG'k!}k1aO4Q<l!}k0c!}k5e!}k5cO2S<!&$b/<mO1S<n!}n5m!}n%o!sS0o!}n4mO2S<p!sK0pO!#V|{!}tt!+Av'!#V<&<\O3!+B%%!#dv+4n!#dv/;R!}EH!#VO8!#cH-0Q2~!+@^$1Q!#uh$O!+@n%!#cT%!}X1!#V\4!+Wu'S<qp!+X''!%\Q~!%\Q'!#V[,lo!u>$R!tZ+r!~''<qO!#VY2loQ<r!}s%!,5S$!}Y+!}u$TDQ!&]G+23fMf}g03UkQ:zQ8}!s:&!vf&9[Q2<Q1!s|%!%0B$>!#4t%!#bz$!sJ1AP!sJ+Q8x!sI8Fp!sI-z!sI71B!sH-{!sH&4T!#d=%2!#JZ5!%6/$<s!#JZ/sO1S<t!#4%%u!#4%9sQ<t!~`'t!#4%0bO4S<vQ<u!#>\,m!#>\/n!#3o%w!#3oCmQ<n!t5'n!#3o0dO4S<xQ<w!#3r/fO4S<y!#3u2hO4S<z!#3x2fO2S<{O1S<|!#3%,!+B\$<}!#3{120!s>%~O1S=0!sV-!+WH$=1!#4%-20O2S=2O1S=3!sQ,=2!sQ%4!#w7c!#w40!#w%';KQ9HO!#vvJ!$->'<8O4f1Q;vO4S=5!%W0Zo!sTO!#uB@xQ!$E\/!#f@B9q!#e#-O6!#sS:6O6S=6!#x-bk!#w/,YO2S=7!tI&S=8!#x1`!$0V$!$GI&S=9!#h]B!w:n8p!w:T!#^',O6!#wG,!#wEL!#w=$!#w/82!$_p%!'P[$Q7JO2Q!&8U&!&NG&!&NP,2~f2!+T\$=:!#w2%!$`V$Of3!&vW$=;!$uZ$>f4Q;{O2!sv-!#w<<!#w6<0f0!#7j4A!t/%A!#7j=!sI,!#7j:!sH,!#7j2!%Q8&lofAp,1qf@!#ky$!#x2$8!w,$!#<I}!+`s,@!$B3$WSS=<Q8}f0O2Q=<Q:z!%}n1@eg03Y6!#;h$O2efEO6O6Q2V!#<8&fMO3g03Z!&rR-24fNfzfBO6!,Xa-N!sO$\?!$[R%!,pc73SFR!#H-%5fO!sq$p+01[fGfCQ3iQ21!s%$NQ1zg03^:S=!&$&$Ef0O3S=>!,ka%Q1zQ8!sH$WS=?!sH/!-&L$3:2iv!zu$:S=AQ:yQ8|Q!#;9$!#:0$!#9x$!#9h$<|Q<}Q=0Q=1Q=3Q!#8LW!#8OJ<7!#8X,IO3S=BO3S=C!#8`'!$1=7gO2S=D!sr-!#9:6!#9<,!#8rD!#5`D!#G>:!#4i8=6!#v_I!#R8$8yO2O3S=EQ!%Gk'1!+7`@!'R-66sO1S=!+;2CS=G!%ru,!%HhX!u5$=7!$C/+!#7-'<<!s|$!$2Yd;x!sy'!srB!#9m,!#L'V!#Us$!u7+S=H!sVA!wk%!$Z@1!#9=\i3;4__p!%=0$;!|I7zf0!&JN$NQ2<!$B{'2!yK$Q!x:$2!#92+4!$CV$2O2f6!s@$!$1v$!#9m%5Q2~f3!$1v'!$1s'!#|u$!$2C$Q1Of5!t'%!sA%!$[k8!#9kI!s+$;!#}U%z!$Q_&1z!{F7!s//!{[-!&|]@!#5X%!#9`+!#6h&q!#9a&5SEP_F!$2{~!$2{5!vy$!#7S&Q:yO3S=I!#7T/Q!#7O&!sD&!&+f%4|Q21Q=AO2O6!#8P1Q=>p,1!,C^$Q8{Q!#8'$!#7}&K!#7}~!#7}:!#8$,=C!#7Y7!#89/!#7NA!#Id/!s+$<9f4!$AX,!$Ad0;vO4!%W[f!#GA$6O2S=L!#3zI!#8\P<<!#8\I;xO3S=MQ4lQ!$@}'!#7I`L!#7I5!#K498O6!#7ac!$B=$!$jT3!vN;!#6jCM!#6j7!#6hW!$A6&!#6f;!#6i%4!#6i'6!#6i&f3O2f4!#6g05!#6g+7!#6g%f5Q!#IB$!}c$;{!#6t%Q<=Q=;!#6A;!$A8C!#6A/{!#6A,;=!~m%!#5R/BS!#E<$!#5V1B!#5P~!#5P5I!#4X0!#530KO2O6O?!,P8'p+02!%C5/P!%&rMQO2S=N!%&r&c!%&r-QO!%&r0c!$$0%!%/iAR!x<%R!%/i>lO!%/i0RO2fQO!%'<+=N!%'<5!%#ma!,Qj$2p+021p+020p!%%L0!ti&n!%#mCL!%#m-27!%+K$4!%#m127!%uF3!%,@$H!%,@<!,g\&2Gp+02F!%,@%!-8z&!%,95R!v7%O2S=OfUfT!%,95kO!%,922!,W5%!sH&23O2S=P!%,<525!sO10O2Q=O!s6,1!sC-1oO2S=Qp+02?p+02>p+02=p+02<p+02;p+02:O!zi$9!%,?$28Q3;fQ!+'F-f?!{#&R!{#NS!ux$!z|$e!z|/S!z|2e!z|I!-O7'!z|>o!z|2UO2fT!z|-!tg%TO2!{'7!t@4!-Nr'!t@=20!t@2VO2fU!t@4U!t@6!|Cc8p+026!x|$p!|R'3p!|W+!tn&2!|CDP!|C0;!{N%8!|C3;!|C:L!|C<!tI$!ss$Kp+02J!,W>&4!|C<V!|C,R!-:t$!|C'=Q!|937!{h17O2S=S!|979!sO14O2Q=R!s6,5O2Q=!u~$Cp+02Bp+02!s^$@p!|@+!|+%=!|+&<Q3;fU!|+00!yO2X!yO%X!yO?3!yO2YO2fX!yO4X!yO7!su7!'-r2ZO2fY!su4Y!su4!zDc<p+02!vh$9p!zS'!%<=$p!%Gk$!tl$6!zDDT!zD0?!yO%<!zD3?!zD:P!zD=6!zD'!x3$N!zD'0!zD<Z!zD,T!-:m$!zD+P!zD3;!ys1;!%=j72=!sL18O2S=UQ=T!s9,9O2Q=Sp!#9W'p+02Ep+02Dp!zX+!zD%A!zD&@Q3;fY!zD3!y+36!y+2\O2f[!y+4\!y+6DQ1I!#7L/oO3!'K-'f]!#8UM^O!#8U&20O3S=V!#8X+^O1f0!#8J4!xL$zf9Q9Ag03_4!tS-!%'7%1jQ10Q3[f0Q:|!%&c&Q;`Q3[Q1j!s:$Q1zQ42g03_SS=WQ1W!uO$S=XO2!#vH8!#u$&Q:|Q=XQ;!#MT$!#Gr'}Q!%#A,3wQ1EQ!s}$f0!%#?'=Yg03`0S=Z!sp$!#uu$O!$Cq528!#t-$[!#x=-=[O1S=\!#x=$=]!ts9=[Q=!%/|&=!w~$!#x=+oO4Q=]!$,@4!#uZ$^!$,@1=^O1S=_!#xO$=`!#xOB=^Q=!&4]&=_O!#xO/qO4Q=`!#xL/sO!$,@3uO!$,@-!v$'<!v$%a!$+K-=aO!$+p12<O2S=b!sK0bO!$+p?!#yU+29O2S=!$9</=cO1O2g03`]S=d!y3'!#M5$!'9K%!yD%!'LO&=X!vG$!#M?'42!'-N$=f!sG,1W!'6,%=XQ1E!#VlD!'Q8O!#TGP9uQ9L!#SgY!&,G$!'0w'Q;R!#SD0!sbE!#xR+!&4CH!#Qp1!#Q[$1Q9M!w5%=f!$}>%!w>$!&n-2!#PZ1!wT$f5!';#$=ef5f6!$^F/!#O}/i3<!,H6&3pB213<i3=4z!,Hz%3=i3>4H!s4'>!sZ$!$}Vc!$%&&oO2fpO6O4O6!#6S%\!#6SM]!#6S'1o!#H&-]O1Q9A!#Gu5!#7w$!#6x-!sN$!#7y+^!tLN!-U,$=g!#7|$1O3S=hf0!#7m90!t>+B!tK,!,J7$!#9B>=V!sQ'!uA3!+2H-!#@@UAp!#Ly?!#4F%;!#@@CY!#@@/D!#?K$A!#@@2D!#@@9U!#@@<;!#5i$ip+02!u$$!,l#&3E!#@C/=g!wM%jfbfa!#@4,U!#@42@!sN%k!#?V+@O2S=l!#@:6B!sR%m!sR,=O2S=nQ=j!s9,>O2S=o!s6,<O2S=pp+02Lp!#If'p+02Ip+02Hp+02!,l1$2F!#@M%EQ3;f^!+3R,=qQ!+7QQ!#Hp$!x28p!%^K$!x7$:!x7D!,q$/2!,q$$2!,q$22CQ2mQ=qQ=qQ3rQ!+AhF!&T2'!+@w&2G!+=s'!+]l12SO2!sV2Q=jO2S=r!+?I'!+BH9=l!s{'=r!tA6!,B?&O!+BP-2U!+Aq2!sz2U!tw+!+7=3=p!+A,,!s8%i!+Bg:=m!+@\/fa!u\4p+02I!tq-!+BmO=oO!+B`7!t;%b!t;8J!v-0!+C#?=k!u40Q3E!sx8L!v-2p+02T!v0<n!sz+!,Dz52H!v%0O4p!|A>O2Q!'{Y$!zS$O3ef!}8$Up!#3=+!~y2p!}W@p!#K?'f^p!#Rn?p!}%6f`Q=gf_p!#Oo:p!#WI0Q=hp+020Q8wQ2UQ2<!$,`-^O3S=s!s;$!-}0/!$N>%S=t!sB$!-{2$b!s+$:Q!-{P%!'u94=u!sj/!$YV%S=v!s9+!'su&=wO2S=xO2S=yO2S=zO2S={O2S=|O2S=}O2fNQ8wQ=sQ=}f@!u1$YQ=|f?!s<$tQ={fB!s<$aQ=zfA!s1$bQ=y!'su$=uQ=xfI!s1$vQ=wfCf!xX-O!'su~!'su^f^OJefEf0!#N9$g03a?S=~!#>Q+!,@p'_O!$AM$>0O1S>1!#HN+!s;$2O2Q10!#KF'f0O1!sg3`!sg'3!&k<%y!#OU/!#L%+!tL$>3O!%Ok$1Q!sW-;`!sN0>1Q1jO2S>4O1S>5Q>0!#Lr&g03aVS>6!#O+$Q>0O2S>7!#Im$>8!sO%3!%Rf&!#Lw&!#Oi,!s9,Q1EQ;h!#EP%!#R/$!%Rk0>5Q>8Q!%Q0M;kQ>4Q>8Q!,y$83b3!se&3wQ>6g03bSQ>1Q>7!#QlC=YQ=ZQ>0Q>!%R;&!uo%9O<!#O8+BO<!sI&!s>$!#Qu4:!wm%:!#Qu->:O1S>;!#Qu$><!#Qu8>:Q>;!tG';!#Qu0qO4S>=Q><!#Qx5!w[$>!#Qx1>>O1S>?!#Qx$>@!#QxB>>Q>?!tJ'?!#Qx0sO4S>AQ>@!#Q{/uO4S>B!#Q~2wO4S>C!#R%5>!v4%DO1S>E!#Pz+>!+?L$>F!#R//>O2S>GO1S>H!sQ-!'^%$>I!#R5G;O2S>JO1S>K!si-!&_9$>!sQ+Ef!{f$MO1S>N!sN-M!sN%OQ!#R^$!}A2k!}A'P!#Ru1!s7%!#RQ$W!s7'S>QQ>P!#R},>P!'cl$!sO%>Q!#Rz,W!t<6l!t<%O2!{E%c6!'{S$!tH,!s6+!sv%!sF'S>R!#K=%!#TD&f0!sL,R!#Ta%O2Q>6!&Wi'!#TGA!#|+0!$'y0!$<I/!$+&'!%mA$>S!$=1:!sp$9FQ<6O3S>TQ=B!sP:>T!sY47O3!t/&!sX2>S!$,D3O!$,H5`!%WK33!$PI73Q;vO4!%Gz0!$,ZD!#W:P!%USCk!%HU+=FO2S>U!$+X`!#W3$!sl+Q9L!$+5F!$@^p>U!uK$m!t^'nO3S>V!uNa>V!#Z?0!$?@e9!$PC1!$S^_!$1k&9X!$nK%q!s}4!xvE!vC,!$?+X!#\D%i3?4__p!%[4$?!~A6!#\[$!#9L%f0f!#`s0f2O2Q9!-Ow,f!-]K$Ef3!#4r$f2O2S>W!#5Q-!'tf$!$?L+1W!'cJ%!$>u%!#k/0!st%4!st&5O!+1i-!$/zH!#^:%!s+$?!#^@'7!'rA%>!#6m5tO2O1S>X!uM%>f!#A+$f7Q>Xf5f6f8f9fG!$/y/!$/m,3<i3@!#^t&4!s8$@i3A4z!-$^%3Ai3B4H!s4'B!s+$=!s+$>i3C5cstr6!s5$C!s{$!#_7b>2frO6!#;\$!#]D%>!#],&O2g03cX!s:1!'15$!+3z%Q=hO2Q=gO3eQ!#?c$!#>E$!#>5$!#=}$>EQ>FQ>HQ!#=-=>KQ>LQ>NQ>O!&ms~!&ms2!$mv&!|yZ!'m5%!#4L'k!$n='!&m;H!%+2%!{81!#{N+!{;&1O!'@\1!&mB,fpO2O1fCO!&m:E!yGg!tl/=gO2eQ!'{a,f`Q!-bK5_Q1!-bK8!#G0%!sE,!|^%!$+t2`!v2$f`!'o#&>Y!sm:!#wN,`O2f_!#?>$Z!%{&$>YQ>Zf7f3O4O3fFf>fG!zof!zi;!'iE+2Qp!#zQ$pB!$]&~!$5}$!&bL$p!&8g&dp!&8l'!ub~!ub-H!#Qd%!ub~!ub$!#3q~!uJ%~Q!'iH22J!#8D$[p!#[=&1!$wjF!}'lO!y^$!t`0!,j?$>\O2S>]!'iQ128!#n&$!sN&S>^O2S>_!sL&!v^~!v^$::Q:;f0Q!vL%0!#4L~!#4L2>\!'gR+>^!s2&!{d}:=Q!'eG%!{d$1n!{d~!{d~!{d0:@Q:A!x++I!uM%!{R~!{R3>]!'c:+>_!s2&!uk~!uk%CQ!'`S+2Sp+01m!uk~!uk1!#;8%Wp!#sH$S>`!'SO$2B!'`\-!s<-!'`\&!{?~IQ!']}%2Np!$GU$pB!{?~!{?i!uD<!'Xf'2Mp+01jO!'Xi~!'Xi32=O2!x&&=!'[L'!ud~!ud,Pp!%NT$!ud~!ud5@!ud+@!ud'p+01X!ui~:PQ!'Xz%2Jp!%jO$!ui~!ui$!'X}$i3D2P!~b$3D!s+%i3E4POSTpB013Ei3F3PC!+7>$F!&;}$!'VQ'10121!'VQ+3Ei3G3PC!s3%G!sSC!s+$D!sL'11!sL3i3H2HS!tb$Hi3I2WM!s2$Ii3J2MU!s2$Ji3K2ST!s2$Ki3L4FRh!u~$3Li3M4SSP1!s4$Mi3N4SSP!vr$3N!uv$}i3O3PA!uk%Oi3P3A!u~&Pi3Q2BY!s2$Qi3R3VAA!s3$Ri3S3dC!sL%Si3T4dCPQ!s4$Ti3U9diet_hul!w?$3UfGf=O6!v8'V3MI!up%V!v8+1!ve;W3WMc!s3$W!sSB3i3X3MU!sS%X!vl=!sS'Y1!w?%Y!sQBEi3Z2!%{i%Zi3[2!%|'%[i3\2!&5U%\i3]2!-Y%$3]i3^2x!sb%^O9!xQ,2rO7i3_2NL!v4$_!'`-&!s4$!'`%;n0112u01!,dW$f0!%Ii%!sP%uODODi3`3sfE!s[$`ODi3a3sf!wn%aO8i3b2NX!s4$!|Q%{i3c3LD!yf%c!/&WP|!/G9+fuQ2kfv!'$lCU!&]$/@O2f|!&\}2@!-w&/R!-UZ9wO!'$N%!-v`&!&bC,v!s@%!'&W$p!,>N$!&q?$p!,^H$!$K7/f|O2O2Q3f!/?^3~!s?%dp+01JQ51Q5!s~$!+zT<!&aO$C!-U#%B!'So%!&aR,O7S>aeQ>aei3d2L!}d%di3e3LZ!#[Y$e!y8$N!s+$M!#31A!z+%R!sLHQ!sLHK!|dC!s+$L!sLHI!sLHJ!}~Ef2MI!s2$f!sR=i3g3FI'!va$gpB012|i3h2XP!s_$hi3i2H!~j%ii3j2Hw!s2$ji3k3Hfl!s3$ki3l3Hi!~,%li3m4PFhi!s4$mi3n4PFlo!s4$ni3o3PL!~>%oi3p3PF!#8W$pi3q3PF!u0%qi3r4PRNG!s4$ri3s4HPFX!s4$si3t3FOK!s3$ti3u3FRM!s3$ui3v3FPC!s3$vi3w3A!sM&wi3x2Hk!s2$x!s+$!uS%H!s+$Oi3y3DI!t;%!-wd$}i3z2F!vY%zi3{2_!'lf$!+X?$3i3|4digs!sF$!+XM$5!s+$6!s+$!}J%8!s+$9!s+$:!s+$;!s+$<!s+$@!s+$A!s+$B!s+$!u-$2D!s+$!#5=$!#~2$F!s+$!tl$2!-6D$!&Pj$J!s+$!uW$2L!s+$!u}$2!{g$2O!s+$!u]$2Qi3}3x2!yL%!'?i$R!s+$S!s+$U!s+$V!s+$W!s+$!w0$2Y!s+$Zi3~2H!vH%~i404fue!xd$40g03d:!#4\%!0\0~!0\0~!0\0NOXeo").
Qed.
End PrintfCore.
End CANSEC1.
