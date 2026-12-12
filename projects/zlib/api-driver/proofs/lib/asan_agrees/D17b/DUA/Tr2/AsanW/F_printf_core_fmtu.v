(*                     (                      ): r2 port of         D17b/AsanW/F_printf_core_fmtu.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows:             's substitution map (                                 FILE window, buffer floor, printf prefix, static split, the guard's .got slot and the guard, by AddrA name or addr! sum), the AddrEval import (for addr!), the guard's .got-slot match pattern matched by its contents (                     addr! is not allowed in a pattern); otherwise statements and proofs as 11-15. *)
(* reloc14 242c96c429ff591a676f86aaa6e64f5e *)
(* lift pass 2 (Proof using / clear lists) by mmap-port                      *)
(* lifted to the three-region sink over PrintfL by mmap-port                     *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import Stdio_kit Stdio_kitI F_syscalls StdioFiles MonadF MonadF2 RtCells Strnlen_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_pop_argL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Pf Require Import Printf_zfacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_printf_iface F_printf_iface3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_F_printf_core_fmtu () := KReplay.lz_vm "#$elI47Corelib4Init9Datatypes3nat00C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr25AsanWDF_printf_core_common6S_HEADI45stdpp9bitvector;definitions2bv00K!tr+7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!v{<6option00I!uQ=Z!sD/!sf24list00I:!wdT6C!wC$7P!wV$L<!s-%_model4parg!tD?bool!y&~on7ctx_all!tQ=uni!zU~mon4finvC9!t-T3Lib4Step8rw_cells!tsi4AImg5asegsC56Stdlib6ZArith6BinInt1Z3add!|3>Z03!vO~8lo!uf&!~$@7Z_to_b!vyW4Spec6Prelim7zlength!ue@1K!|GA2I!xNY5Cells4cell00K!sje5K!#6|?2!sEA!u\C1!tpf1!z2=mul!wK@2!sa<2le!zNi?!zN+iface38args_ok3C!tg+5Lists7ListDef5skipn!tg<6to_natI!sd:6Forall!#5x>prod!#4Mj!uT3<fpcall_stmt3C!#8Ip8fp_ca!#4ck!#3/73sfx!#6WY2FP4frm!#8F~3Fok!tlZ3Mem7mem_!#90\3Mem8bytes_at!sjV!xJ&<F_fmt_fp_lib2zb!zg25Logic3and00!}T>!tO^5FmtFp7INT_MAX!tM82or!|P4!s@&eq!#Cs-!#?d72!sFB!#4_=pow!wdZ5Frame5munch!zA~1W!tnawmono!#>$~hi!#>$%!tu_3stk!tsi9F_pop_arg7va_area!s~i:F_syscalls7got_ssp!t#t9ssp_guard!t%i6MonadF6implAM!#BCZ5!sl$5mbind!#9Xrconv_int!s~r:dec_digits!t$r;!{h&loop!#K7~POST!|`Z6MState2MS!}IamkR!#66<b2z!sC=sub!#78;!#RD&2!tkZ8PropExec7seg_rom!wL~9zb_!#Jx$C!uE<!sF&!#=xYArr;u64s_!smd4u64s!tu23Nat3mul!vA~<rw_CB!u5'!t6}A!~0,!t;&!#>l2Peano2le00!ws<3app!#6Xo?!#6X$_from_evtK!#JCA!{[W4LibA5ExecF6acc_inK!#K0@1!t3\StepF=rng_acc_litZ'K!#Br:1C4!~]&9micromega;ZifyClasses7rew_iff!#Mn<of_nat!smB5mkrel!sk34Znat5Nat2Z6inj_leC!tv77iff_sym!se>7inj!tu$!tUA6mkapp!#Qt+5!sn$8!z2$Na!|w,!t7B!sIA9is_nonneg!vS<>pow_po!sN'!#GX74True!#IB=:pow!sf+!ul4:ZM!uw,!s_$!yX$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!vZ8!st13Op2!wG8!sp24!sIE!#\+=unit!uuH5!t5E3!wK<8B!sm&!sH6!zX-CZ!sT$Checker_sound!sXA=!sX0C!z0<4f!xs$!#7m@!#6`a<sf_evtF_stepI!#mv9?!s<2>Riscv!sE+=machine_state00K!#p@C1!#ea@D!#ea%_obligation_1K!#oc?5Instr5instr06!sRHmsize04K!#pcG4tree02!sSO1!#ENC1C!w7Y:fetch_word!shZ8is_ecallI!vtM0!#t,ADecodeC:d!s-$_any!#G}Z!zX$ast?sf_install_load!yLA6bv_add!#u{H4sext!svA:bv_extract!#gn=N!x4M6BvBase@le_!#_0$to!x2$K!x2Y>!},'result01!x:A3Sem4cor!}W$!sOI1!vjI9bvmap_set!x_gload8_direc!svd=sf_addr_ztobv!#Bv78eq_tran!#r|A;bv_unsigned!#P<b9b_add!z?$!spY4StepD!t]'_!#6+&!{c$!#EQ6f_equal!sC86eq!#Em6!#C$'9add_assoc!wSc6!wS$1!smc7sf_refl!#;>`Aeff_fp!z+$_intro!{{E3eff!#<^b;sf_acc_convK!#GX<1!zj<ind_r!z@c6!yC$iC!uiD2w0!{~A9bv_!{|`!#[h%6w0_lit!t`E5alu64!#=wGaluop01!vKc8alu!vM$!#?hM8!{Lc8sf_congT!tCN5!sRG;branch_cond05!#8/H6bv_ltu!uJk!~ad<sf_!u=&pc!}F\ExecF4evtF!#at<ltb!#64;in!{Z[7ZBridgeBinr64!#9N'!{g$!sxa6zr!sl$!#X7;ltb_!#v>W!vR-9evtF_done!#`[~!#]e%eq_msC3!#42$7tactics<!#:p%_helpI!#CwHtree!#Tp7!#Qx51!#7A73and!#\Z,!#NN$4List9app_nil_rK!#O`?!#Wl/!#STD5Psatz06!sOK!#S\>3Pol!#S:7!sp82!u>N!#zp<6eq_dec!#[`16Specif7sum!$<^%!w38not!#a#8or01!z7~<!#f\,0!tP<2!#V|E7!z'I5!sqF3!#_D75False!$>l~n@!v+-small!#YHD7!#4+@g!#3<~7S_DLOOP!#57`8evtF_cut!tx~:dloop_pos!#8BZ6ExElim9ex_elim_5!$8c:6firstn!y}F6!tYZ3Tac5dfa!#Np[3Tac>call_ctx!#H^$I!sp]4ibnd!$@O[!sh,1!uD^6ibs_!$6p\Tac8!v-'!sjZ!#|%$B!$6s&!#RD$por!#oMB;!#p<%_rev!sQB9and_morph!sOB8or!sN'!#LF6!t<%fl!slB3inj!sI68ZifyInst7Inj_Z_Z!#q~Dapp!{uF1!w@`=disjoint_from!x3a!$N1&!x3-!svZCells:!ss%size!z_^F!td5!#FA]!u`%Fstk!su-!va'!sz`;munch!#[+%!so_<!so%weaken!sp`7outside!sk`6sub_fp!v:awmono!v:&!$-<}sink_call!$%G<snd!sC=fst!#?`D5!#Hj6:skipn_all!$No<3max!#3_>@!#~^$_!$MU$_eq!sp<8max_spec!$-}7i!$NY<!sC0!#}i7!sc5!#}i3!t->8min!tg&!vB5=!$-E$_!#>g$!xv~6S_FMTU".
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
    rewrite ?u32s_length, ?u64s_length, ?length_app, ?repeat_length, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_printf_core_common.zb_length in *; cbn [length] in *; unfold zlength in *.
  Context {St : Type}.
  Variables (Fp B BS D DS : Z) (RB RDst : region) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
            (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Hypothesis SFR : sink_frame_stmt3 Fp B BS D DS SINK.
  Hypothesis SFL : sink_flags_stmt Fp SINK.
  Hypothesis TOK : topok_stmt TOPOK.
  Hypothesis HOUT : out_stmt3 Fp B BS D DS RB RDst SINK TOPOK OUT.
  Hypothesis HSTRN : strnlen_a_stmt.
  Variables (RNG : footprint) (rstk rfmt rpfx : region).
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
  Hypothesis HA : (A + zlength fmt <= (addr! (AddrA.d__ZTVN11__sanitizer17SymbolizerProcessE + 0x30)))%Z.          (* [comment removed for export] *)
  (* [comment removed for export] *)
  Hypothesis SEP_F : ((AddrA.d__ZN6__asanL17kSuppressionTypesE <= Fp /\ Fp + 232 <= AddrA.d___asan_shadow_memory_dynamic_address) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((AddrA.d___abort_lock <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis SEP_D : ((AddrA.d___abort_lock <= D /\ D + DS <= lo) \/ (AP + 8 <= D /\ D + DS <= VA) \/ (AP + 8 <= D /\ VA + 8 * zlength slots <= D /\ D + DS <= 2^47))%Z.
  Hypothesis DS0 : (0 <= DS)%Z.
  Hypothesis KH : (KHIGH <= lo)%Z.
  Hypothesis RSK : (r_lo rstk <= lo /\ q <= r_hi rstk)%Z.
  Hypothesis RFM : inreg rfmt A (zlength fmt).
  Hypothesis RPF : inreg rpfx AddrA.a_printf_core_3 9.
  Hypothesis RBI : inreg RB B BS.
  Hypothesis RDI : inreg RDst D DS.
  Hypothesis RG_stk : rng RNG lo (q - lo).
  Hypothesis RG_img : rng_aimg RNG.
  Hypothesis RG_ap : rng RNG AP 8.
  Hypothesis RG_va : rng RNG VA (8 * zlength slots).
  Hypothesis RG_F : rng RNG Fp 232.
  Hypothesis RG_B : rng RNG B BS.
  Hypothesis RG_D : rng RNG D DS.
  Hypothesis RG_fmt : rng RNG A (zlength fmt).
  Hypothesis RR_stk : rrng RNG rstk.
  Hypothesis RR_fmt : rrng RNG rfmt.
  Hypothesis RR_pfx : rrng RNG rpfx.
  Hypothesis RR_B : rrng RNG RB.
  Hypothesis RR_D : rrng RNG RDst.
  Hypothesis ENV0 : ashenv m0.
  Hypothesis RC_stk : rclean m0 rstk.
  Hypothesis RC_fmt : rclean m0 rfmt.
  Hypothesis RC_pfx : rclean m0 rpfx.
  Hypothesis RC_B : rclean m0 RB.
  Hypothesis RC_D : rclean m0 RDst.

  (* [comment removed for export] *)
  Local Notation ctx_all := (F_printf_core_common.ctx_all RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation W := (F_printf_core_common.W Fp B BS D DS q lo AP).
  Local Notation appW_W := (F_printf_core_common.appW_W Fp B BS D DS RB RDst q m0 lo AP VA LO SEP_F HAP KH RBI RDI RC_B RC_D).
  Local Notation ashsafe_W := (F_printf_core_common.ashsafe_W Fp B BS D DS q lo AP VA slots LO GLO SEP_F SEP_B HAP SEP_D DS0 KH).
  Local Notation env_now := (F_printf_core_common.env_now Fp B BS D DS q m0 lo AP VA slots LO GLO SEP_F SEP_B HAP SEP_D DS0 KH ENV0).
  Local Notation rc_now := (F_printf_core_common.rc_now Fp B BS D DS RB RDst q m0 lo AP VA LO SEP_F HAP KH RBI RDI RC_B RC_D).
  Local Notation arg_ok_s_W := (F_printf_core_common.arg_ok_s_W Fp B BS D DS RNG q lo fmt AP slots).
  Local Notation Fok := (F_printf_core_common.Fok F).
  Local Notation Fok_refl := (F_printf_core_common.Fok_refl F).
  Local Notation Fok_trans := (F_printf_core_common.Fok_trans F).
  Local Notation POST := (F_printf_core_common.POST (St:=St) Fp B BS D DS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary AP).
  Local Notation hi_cells := (F_printf_core_common.hi_cells ra s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e canary).
  Local Notation lo_cells := (F_printf_core_common.lo_cells AP nla nlt).
  Local Notation finv := (F_printf_core_common.finv Fp B BS D DS ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots).
  Local Notation fmt_rng := (F_printf_core_common.fmt_rng fmt HF).
  (* [comment removed for export] *)
  Local Notation sink_store := (F_printf_core_common.sink_store (St:=St) Fp B BS D DS SINK SFR).
  Local Notation sink_call := (F_printf_core_common.sink_call (St:=St) Fp B BS D DS SINK SFR).
  Local Notation arg_ok_W := (F_printf_core_common.arg_ok_W Fp B BS D DS RB RDst RNG q m0 lo fmt AP VA slots LO SEP_F HAP KH RBI RDI RC_B RC_D).
  Local Notation args_ok_W := (F_printf_core_common.args_ok_W Fp B BS D DS RB RDst RNG q m0 lo fmt AP VA slots LO SEP_F HAP KH RBI RDI RC_B RC_D).
  Local Notation lo_cells14 := (F_printf_core_common.lo_cells14 AP nla nlt).
  Local Notation lo_split := (F_printf_core_common.lo_split q AP nla nlt).
  Local Notation lo_join := (F_printf_core_common.lo_join q AP nla nlt).
  Local Notation pop_arg_callq := (F_printf_core_common.pop_arg_callq RNG q gp tp lo fmt AP VA slots LO GLO QHI HAP HVA RG_stk RG_img RG_ap RG_va).
  Local Notation strnlen_callq := (F_printf_core_common.strnlen_callq Fp B BS D DS RB RDst HSTRN RNG q gp tp m0 lo AP VA slots LO GLO QHI SEP_F SEP_B HAP SEP_D DS0 KH RBI RDI RG_stk RG_img ENV0 RC_B RC_D).
  Local Notation out_postq := (F_printf_core_common.out_postq (St:=St) Fp B BS D DS SINK q gp tp lo canary).
  Local Notation out_callq := (F_printf_core_common.out_callq (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT TOK HOUT RNG q gp tp m0 lo canary fmt AP VA slots LO GLO QHI TQ SEP_F SEP_B HAP SEP_D DS0 KH RBI RDI RG_stk RG_img RG_F RG_B RG_D RR_B RR_D ENV0 RC_B RC_D).
  Local Notation fp_postq := (F_printf_core_common.fp_postq (St:=St) Fp B BS D DS SINK q gp tp lo canary).
  Local Notation fp_callq := (F_printf_core_common.fp_callq (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUTFP TOK RNG q gp tp m0 lo canary AP VA slots LO GLO QHI TQ SEP_F SEP_B HAP SEP_D DS0 KH RBI RDI RG_stk RG_img RG_F RG_B RG_D RR_B RR_D ENV0 RC_B RC_D).
  Local Notation S_EXIT := (F_printf_core_common.S_EXIT (St:=St) Fp B BS D DS RB SINK RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_SCAN := (F_printf_core_common.S_SCAN Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FLAGS := (F_printf_core_common.S_FLAGS Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WLOOP := (F_printf_core_common.S_WLOOP Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WIDTH := (F_printf_core_common.S_WIDTH Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PLOOP := (F_printf_core_common.S_PLOOP Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PREC := (F_printf_core_common.S_PREC Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_STATE := (F_printf_core_common.S_STATE Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIR := (F_printf_core_common.S_DIR Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_END := (F_printf_core_common.S_END (St:=St) Fp B BS D DS RB SINK RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_HEAD := (F_printf_core_common.S_HEAD (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CONV := (F_printf_core_common.S_CONV (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation body_loc := (F_printf_core_common.body_loc Fp B BS D DS q lo).
  Local Notation S_TAIL := (F_printf_core_common.S_TAIL (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation tregs := (F_printf_core_common.tregs Fp q gp tp A).
  Local Notation tinv := (F_printf_core_common.tinv (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUTFP RNG ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T6 := (F_printf_core_common.S_T6 (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T5 := (F_printf_core_common.S_T5 (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T4 := (F_printf_core_common.S_T4 (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T3 := (F_printf_core_common.S_T3 (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T2 := (F_printf_core_common.S_T2 (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T1 := (F_printf_core_common.S_T1 (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC2 := (F_printf_core_common.S_INTC2 (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC := (F_printf_core_common.S_INTC (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation dloop_post := (F_printf_core_common.dloop_post q gp tp).
  Local Notation S_DLOOP := (F_printf_core_common.S_DLOOP RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU2 := (F_printf_core_common.S_FMTU2 (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU := (F_printf_core_common.S_FMTU (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_D := (F_printf_core_common.S_CV_D (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_U := (F_printf_core_common.S_CV_U (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation xloop_post := (F_printf_core_common.xloop_post q gp tp).
  Local Notation S_XLOOP := (F_printf_core_common.S_XLOOP RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_X := (F_printf_core_common.S_CV_X (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_S := (F_printf_core_common.S_CV_S (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_FP := (F_printf_core_common.S_CV_FP (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation POST1 := (F_printf_core_common.POST1 ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary).
  Local Notation S_EXIT1 := (F_printf_core_common.S_EXIT1 Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_P1 := (F_printf_core_common.S_P1 Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PRO := (F_printf_core_common.S_PRO Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  (* [comment removed for export] *)
  Notation sfx := (sfx fmt).
  Notation qq := (q + -544)%Z.
  Notation SPv := (Z_to_bv 64 (q + -544)).
  Notation FPv := (Z_to_bv 64 Fp).
  Ltac hush := idtac.
  Ltac seps := idtac.
  Ltac seps_all := idtac.
  (* [comment removed for export] *)
  Ltac len_norm := unfold zlength, zrepeat; rewrite ?repeat_length, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_printf_core_common.zb_length, ?length_map, ?length_firstn, ?length_skipn, ?length_app; cbn [length]; try rewrite !Z2Nat.id by lia.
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
    try (let LT := fresh "LZB" in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_printf_core_common.zb_length fmt) as LT;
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
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_printf_core_common.implAM_eq_ms; [ | tac ]; [ mseq | .. ].
  Ltac stmt H := let NX := fresh "NX" in pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.
  Tactic Notation "stmt" constr(H) "as" ident(NX) := pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.
  (* [comment removed for export] *)
  Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ apply (sink_store m st a bs) in H; [ | exact Ha | rewrite Hn; exact Hl | rewrite Hn; tslia | rewrite Hn; tslia | rewrite Hn; tslia ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
  Local Ltac transport_call_extra segs W m m' MU WM ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil ]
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
        [ match goal with H : rw_cells _ _ _ [C8 (Z_to_bv 64 AddrA.d___stack_chk_guard)] |- _ => exact H end
        | match goal with H : rw_cells _ _ AddrA.d___stack_chk_guard _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | | first [ zl | (unfold zlength, zrepeat in *; rewrite ?repeat_length, ?Z2Nat.id in * by lia; lia) | idtac ] | |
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
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_printf_core_common.zb_length body) as LB; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_printf_core_common.zb_length prefix) as LP;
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
    ltac2:(KReplay.run1z (kr_t_F_printf_core_fmtu ()) [] "#0xYp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4g0000S10g000Op,2Stp,2Fpp,1Bp,2BSp,1Dp,2DSp,2RBp,4RDstp,4SINKp,5TOPOKp,3OUTp,5OUTFPp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tf0O\g0021S11g002TS12g0032S13Q!s%1g003WS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Lg004<Q!tD$4hS1<!t;$!t3&=O1S1>Q1;O2S1?Q11Q12Q!t:%@O1S1A!sf%5MS1B!sD'6!sa%CO1pB1!xS$D!xN$g005oS1EQ!s%$g006MS1Fg006mS1GO1Q!sA-8CS1H!s4$FQ1E!sB&!u/2FQ1CO1S1IQ!s%$g008c!yC&!xw~!xw|OPS1Jg00:FS1Kg00:fS1L!{z=!uD'!u:m!u0PfEOLg00<FS1Mg00=KS1NfFg00>\S1Op,1qg00?9S1P!{'2Q1<!y9$S1Q!y>%RO1!s$%S1SO2S1Tg00?WS1U!tC&!|9-9f8f7g00A;S1VQ1:g00AaS1WQ1Ef;O2O2S1Xf6Q!sB'BhS1YO2S1Z!s9%f<O2f5f4O<O4Q1MQ1NfGQ!t{%Q!tv0<!s21!{r&[O1S1\O1S1]O1S1^O1S1_!u1'`O2S1ag00CFS1bg00CfS1cg00DjS1dg00EnS1eQ!s%gg00FMS1f!tG%gO1S1hO1S1iO1S1j!s<%kO1S1l!vx'!s$3S1m!s1,nf4O2g00FlS1oQ1cO1O3!v>+H!v>8!v5%<Q!~}%pO1S1qO1S1rO1S1s!t#'tO2S1uQ1bQ1cQ1d!u`V!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,n!|V;!s$'S1v!sIC!s$~!s$8S1w!sKE!s$QS1x!sKE!s$~!s$vS1yf4O2Q!#5O,!#E9%fIfHO2!#5\%Jp,2AP!#4x$g00GLS1z!#9I$Q1Op,2VAg00HPS1{g00HmS1|!#;%%}fGO2!s$$1!t2/g00IKS1~Q1YfHO2g00IgS20!#>';!#@]$!#=6+1q!t_$g00KFS21!#Bb$KdS22fIO1!#=9&O3fGO<g00LDS23g00LeS24Q!s%+1EQ1EO2S25!s-$!s',S26g00ME!#Hd[!#H^$O;S27g00NhS28f`g00P@S29!#?8$fKO2fHO3O3g00Q_S2:fOO1g00R^S2;p,1FfQO2Q1Dg00T=S2<Q1Nf0O2S2=g00U@S2>Q1Nf1fFg00VDS2?fGO1O4!#EI$i202m'pB1120Q23!#E,'WNS2@Q!w?%!ss$Ag00WiS2Bf0Q1|!#:{&9!y2$2CO1S2DO2O2i211cpB0121S2EfFO3!sk&FO2!s0$OfGQ!#?n$HO2O2!sr-!#?;4<!s+1!s%+\!tD%F!zqB2G!tB&!t=$I!t;,!#@5$2H!sE&|!#=A0!tA5!s2%7!t,3I!s51J!t1%!uZ$J!tC&KO2O2S2K!t3$!t&1!se3LO2Q!w9+U!sp$fU!sm%!xw%O2S2M!vR$!sM+RO2S2NQ2BfR!vg7!s%-2C!u41!tD'O!sw'2NQ1~fRg00XES2P!t61V!t]%VQ!s?%g00YMS2QQ2@g00YgS2RQ1H!sc$ZAS2SO3Q2RQ1EfSQ1P!w5%3!t4&!sO,aS2TO3!t2,S!t2%S!t2&!tf-2B!sX$[AS2UQ2H!u`$9O1S2VO2S2WO2O2fGQ!#Iy~!#Iyb]OL!uB$!}R$^O2S2X!vZ%[^S2Yg00\a!u3<1q!t7&2APO8S2Z!tK$f^!vZ$g00^>S2[Q1N!s=+S2\!vt$M!t;$!#Em@!{p&]O1S2^O1S2_!s7%`O1S2aO2S2bg00_A!vb&!v^m!vT&O>S2cO4!u@%`eS2d!u'$!uh$Q1TO4S2e!vX$>!s>&1AQ2?!{v&1O4S2f!sb%afS2g!s_$!w=,!yt&!u~%g00c>S2h!#H4&z!#Lk'dWS2i!#9o0S2j!#IO'^Q2i!s[+!u/,!sT0kO4!zr'!s$%g00f2S2lp,2St!}x%RNGg00gFS2m!s<'!#6i$hJS2n!#98%3OUTf[fYfXfWfVfUfTg00ibS2ofUO1O:!sX%k<S2p!sX-!#9>&fsQ!#9+'^O2f[f0O7i224cnt'pB0122O5!v%$lW!#:Q@!#:E%!#U`~,1F!|U82APOLS2qg00n7S2rg00o8S2sfp!#?/&TO2S2t!tc,!x8'109S2ufVO1O2fofn!sV'!#6y-5O1S2v!{K%wO1O2S2x!sN1!s%s!|k%y!tA%z!#7+6!s$AS2{O1S2|O2S2}!#TM%UO2fmflfk!u1-3!#Ps$2~O1S30O2S31fjfi!sX&SO2S32!vH,VS33Q2|f[!#<s$!sJ$[O2S34!s3%!y0$O2S35!#CE,1Af]!sV-XO2S36fh!s5&YO2S37!s3&WO2S38fgfffefdfcfbOOfa!sr+!#:L3!vX5!s>+_O1S39!v?>3:!#=Z3<Q!#X|+!s$$2O2S3;f`g0113S3<Q1;O1S3=f_g011US3>Q1NO1O7O7fH!#7O%`!#9x%YQ!#6s&a!#3Y$!#6n,a!#3k-aQ2bQ!#4~%Q!#4y$a!#4y+!#4v+a!#4v3!sB$g!sT$!#4n8aQ2hQ!#4D,aQ2iQ!#3~4!t~2b!t~4b!s{/b!t~5b!t~7b!t~;b!t~<b!t~2b!t~7Q!#5w2Q!#5r/Q!#5m0_f]f\f[fZfYfXQ2ofY!#5h%Q!#5c8w!#5c+bO2S3?f_f0O7!#5^'bQ2qQ2rQ2sftQ!#3V4Q2ufZO1O2S3@fsfrQ2xQ2}Q37fqfpfoQ31fnfmQ38!sU&!|^%_!z$%A!{m&_O2S3BQ!|T3a!sL%C!sL&\O2S3Dfl!s5&]O2S3EQ34fkfjfifhfgffOOfeQ3;fdQ3=fcQ!zn/0!xa/d!xa4e!w^/e!xa5e!xa7e!xa;e!xa<e!xa2e!xa9!tj0f!sg/f!tj5f!tj7f!tj;f!tj<f!tj2f!tj5!zKQcfaf`f_f^f]f\Q2of]!zKA{!zK,fO2fc!zH0f!zH,x!zH:^O1O2fwfv!zE'EfuftfsQ31frfqQ!#7^&!zE&cO!#7M+cO2S3F!zB4e!sI-`O2S3G!#<P&faO2S3HQ3Bfofn!#9_$fjOOfiQ3;fhQ3=fg!z?3!xA,h!w>/i!xA5i!xA7i!xA;i!xA<i!xA2i!xA7!sS'j!tV5j!tV7j!tV;j!tV<j!tV2j!tV3!yoQg!#;v&faf`Q2ofa!yo@p+01@!yr,jO2fg!yr0j!yr,|!yr:b!yr${fz!yr'HfyfxfwQ31fvfuQ3B!yr0g!yO-gO2S3I!yr4i!sI-dO2ft!s2&eO2S3JQ3Ffsfr!#6F$fnOOfmQ3;flQ3=fk!yo2!vr%l!x,5m!x,7m!x,;m!x,<m!x,2m!x,5!tA'n!tA7n!tA;n!tA<n!tA2n!tA1!yFQk!#8o&fefdQ2ofe!yFDD!yF,nO2fk!yF0n!yF+p+01A!yI:fO1O2!z:$f~!yL'Jf}f|f{Q31fzfyQ3F!yL0k!y%-kO2S3K!yL4m!sI-hO2f!#Hg%fiO2S3LQ3Ifwfv!#5M$frOOfqQ3;fpQ3=fo!#4=2!wv$p!wv7q!wv;q!wv<q!wv2q!wv3!t&'r!t&;r!t&<r!t&2r!t&/!xxQo!#7P&fifhQ2ofi!xxDH!xx,rO2fo!xx0r!xx0E!xx:j!xx'Dp+01C!x{'Lp+01B!yY$!#4Q$31f~f}Q3I!y+0o!xa-oO2S3M!y+4q!sI-lO2f|!s2&mO2S3NQ3Kf{fz!#4_$fvOOfuQ3;ftQ3=fs!y+3!wk$t!wk;u!wk<u!wk2u!wk1!sd$v!sd<v!sd2v!sd,!xOQs!#60&fmflQ2ofm!xODL!xO,vO2fs!xO0v!xO0I!xO:n!xO'Hp+01G!xO'Np+01F!y0$!#3Z$31!xo$!xf$Q3K!xU0s!x2-sO2S3O!xU4u!sI-p!t?%!#Gk&qO2S3PQ3M!y`$f~!#3n$fzOOfyQ3;fxQ3=fw!x[3gfx!wY<y!wY2y!wY/!sK'z!sK2z!sK'!w|Qw!#4`&fqfpQ2ofq!w|DP!w|,zO2fw!w|0z!w|0M!w|:r!w|'!}?$K!w|'!t,$J!x]$!xA$!w|&G!x;$Q3M!w|0w!wY-wO2S3Q!w|4y!sI-tO2S3R!y$$!s8&uO2Q3Op!~{+p!~r1f~OOf}Q3;f|Q3=f{!#>97|!wL2}!wL'g012]!}{'Q2RQ10g014BS3SQ1C!~?/2S3TQ3S!#jg-3UO3S3Vg014bS3W!y:+!so&!sT$Cg015iS3X!sD,O2S3Yg016iQ1l!sK$;!sC+2S3ZO2S3[O3S3\g017@!ua$Q1aQ1nfmfhO5!t+/fmO2Q1nO3g018hfwO1g01:US3]!tz%Q2ofwO1O2Q1mO2p,8HS_FMTU!xD$Vp+01UO2!$9lF!s%-?Q1AQ!$8s%!zk&!$8H%!$8d-Q!$8_%!sC+EO1!$8m>!$8e%Q1JQ1K!#kN~!#kNcHOL!y]&IQ1TQ!$5P;Q!$54$!$4|&?!$4|3J!xD$!$0~'ng01:oS3^Q1Cf4Q2?f=!#oZ%!$2G-2R!v\$WQ1Cf5O2f?!#us%|Q14O1f@O2Q2QQ2!#p4$EfBQ1Y!#T{%R!wE'f@!sx$EO1O3!s=-Q2ofC!#ha%!sB$!#:7'@!t0/BO2Q1~fBQ1|Q2vO1S3!#WU%`!sr7b!t|$!#`9']!#_R$afBO2S3bf@O3!t6&!v1%NQ!$41/yf7O!#~m7OfN!sZ+P!#~m,Q!#~h2Q1{Q1}fM!#BD$!#~V0!#s:%NO2Q!#~LTQ21Q1;Q22fO!#~B/MO<Q23Q26Q27Q28p+02K!#70+QO2fNO3O3Q2:fUO1Q!#|k%WO2Q1DQ2=!#?F%1fIQ2?fJ!#|R+!#|L/2EfI!#{['!#y#%2KQ!#zJ0LO2Q!#z=&2J!s5$!#yN$M!sG&N!xO%!#y&/[!xL%[Q!#xt2XO2S3cQ2BfXQ!#x?+3cQ1~fXQ!#x:2\!sm%\!s?+!zQ+HfXQ!#x',Y!#x'8XQ!#w~0Y!sv%Y!#w~1!t_+WO!#FhS!#a@-U!#a@Dp+02\Q!#a6M!#a#06!#BU/!~p%TO2Q3AQ!#`i$3CQ3D!zz+Q1af!uJ%!#`R8!sN+!#i,2!#i6-Q!#i]3!}^$d!#a55!yz+!s+~!s+c2000i233pad!{s$3i243pre!s3$4i254j128!s4$5i263ahi!s3$6i273plp!s3$7i282za!s2$8i293s2s!s3$9i2:3pfx!s3$:i2;4PFXA!s4$;i2<6prefi!sD%<i2=1W!s1$=i2>2jj!s2$>i2?1!ti%?i2@1!sS%@i2A2x!tK%Ai2B1!s1%Bi2C1w!s1$Ci2D2fl!s2$Di2E4arg!tb%E!s+$1i2F1k!s1$Fi2G2i4!s2$Gi2H2st!s2$Hi2I1m!s1$Ii2J2fc!s2$Ji2K2F!sI%Ki2L3x31!s3$Li2M3x30!s3$Mi2N3x29!s3$Ni2O3x!ve&Oi2P3x27!s3$Pi2Q3x26!s3$Qi2R3x1!s3%Ri2S3x15!s3$Si2T3x1!tr%Ti2U3x13!s3$Ui2V3x12!s3$Vi2W3x1!t]%Wi2X2x!t5%Xi2Y2x!t#%Yi2Z2x!sJ%Zg01;L!~>M!#DK$!#I[%fyfxQ2ofy!#G\CX!#7R'p+01C!#WF&!~Q-!s>$!#Ge/U!#Ge9z!#Ge&!t[$S!~i&!~Z%yO2S3ep+01Rp+01Qp+01P!#Go%Op+01NQ3Q!#Go-!tV$O!#GO'!s5&S3f!#Gu2p+01B!sO,f|O2S3gp+01!#Hg%f}O2S3!#vo&{O2S3ip!#I['p!#IR0p+01GO!t`$FQ3;p+01EQ3=p!#Nl$!#3G&g01<iS3jQ24Q1;Q10O2S3kg01=JS3l!ws%O1g01>OS3m!sI%!u'/!$,00!#{#+S3nO2S3oO2S3pQ1lO4S3qQ1oQ3kO1S3rg01>o!#=9'loQ33!$-j'O2Q3oQ1lQ1}p,6RG_stkg01@;S3s!yG$!u}$tQ3sQ1HQ2TO2S3ug01@US3vQ!#Gg-y!#I&$wQ1mO2Q1~g01A<S3xQ3wO1S3y!#7$%!#{{$zO1S3!vs$|g01A\S3}!uc$E!sy$x!se%BAS3~Q3wQ3y!tN$EQ3yO2Q1mQ3{!s7'{O2S40O<f1O4Q3|Q3v!#Io/qO2S41Q1n!#<9&Q3xQ41O1S4!$9Y$]O1S43O3S44Q!tR+!sh$O1Q3x!s[%O1!s?$0g01Bc!sn+f1!sI$f0!#DP'0f1f0O3g01C@!s1$2O3i2[1y!{|$[!s+$@S45Q41Q42!u9&4!zC$nQ43!s7'3O2S46O<f3O4Q44Q3vQ3\!u5,3YO1S47!#C:$!s7$ZO1S48O2S49O3S4:!u@@45Q3YQ47!t<'7O2Q3[Q49g01CcS4!z4%!s%%!#K`%g01DI!t8$!s%$1{g01Di!yL%Q3tQ3ZQ48!sv'8O2OBS4<O<S4=f5O4Q4:!u9$V!u9-TO1S4>!s1$UO1S4?O3S4@!u-DTQ4>!t6'>O2Q3UQ4?!s7'?O2O<S4Af7O4Q4@g01ELS4B!xx&tO2S4CO1!#Aa$!xu$CO1O2Q!sH&E!~O$4D!sH0D!sH+!tt$E!sA&4?O2S4F!s?$!wB$G!s?'!wK$H!s?$!uY$I!s?'>O2S4J!s?$!x,$K!s?'7O2S4L!tT+Q2op+01!tG$S4M!t\0MO1S4NO2g01F1S4O!$<O&<Q1q!~f$4PO2S4QQ2BQ1YQ2HO2S4R!t7'PO2!s?'UQ2H!s7$S4SO2!#>~-S4T!sV&!sd%Ug01FYS4Vg01G5S4W!s`%f1O3pB0000i2\2Ha!{@$\S4XQ4UQ4V!tA'!t'/!sF$YQ!u+%2VO2S4ZQ!tl+2V!tl,WO2S4[!td1\!t#&!tO%2V!tO,!tI']!tI02W!tI3^!{4'og01GYS4_!#Sp$4_O1g01HES4`!{Q%HcS4aQ1Ef2O2f1g01IAS4b!#OT$4S4cg01I_S4d!s8$g01J=S4eg01JaS4f!s;'KLS4gQ1KQ1Kg01KkS4hg01LKS4iQ!sL&Q!sG'Q!sB%oS4j!tP%MZS4k!t{$4O2S4lg01N=S4mg01NdS4n!{U$!sG%!$GI%2S4og01OGS4p!s>$!$E87<Q13Q3zO1S4q!#Ft2S4rO2S4s!$O1$1OjS4tO7Q3<Q1K!uH$PJS4u!u27Q!uI9Q!uD$Q4lQ!u/$PnS4v!s7$oQ!tr%3nO2O3S4wO4Q!t:$!snA!sc%w!sc&1!}d$xO3Q4m!sB'lQ!v9&oQ4lO3O3!t#&O7O8g01QQ!t,,hO2S4yg01R3f0f2Q3u!#Mi$g01Ref0f2O2Q2TO3dg01SQ!t?$Yf1O3O4S4zi2]4__ffpB212]i2^8__varmap!s8$^i2_5__wit!s5$_i2`4__x1!zh$`i2a4__x2!s4$a!zS'~f0Q33f1Q!wL%{!#P4&f1Q1Of2!vJ$S4|!#QS&Q4|!ux$Q1Of1Q33f2f1!#OX&!{]-`!s+$af0!$Eq-LOO3i2b7__arith!tr$bi2c8__sat129!s8$ci2d!s8&30!s8$di2e!s8'1!s8$ei2f!s8'2!s8$fi2g5cstr5!s5$gi2h!s5$4!s5$hi2i!s5$3!s5$ii2j!s5$!sb%ji2k!s5$!t'%ki2l!s5$!tL%li2m4cstr!s4$mi2n4LZB!sB%ni2o3LU!s3%oi2p4LDS!s4%pi2q4LDX!s4%qO:g01T0S4}Q3kQ!#BR+O2O6Q23!s;1Q1b!s7$qQ3r!$U&$1TQS4~Q1N!$DR&1U\S50!#SXOp!#eo&!#j|,Q2of{!#HCCZ!#HC/E!#G[$B!#HC2EQ2q!$Dz$r3ms!$Dy$!#HQ&V!#HQ9{O1O2S51p+01Up+01T!#HT/zO2S5!t<$Sp!#HY'!#HT%!th$O!sO&xO2S53!#H^2AO2O2S54!#Ha+AO2S55!#Ha6C!sR%6Q3hp+01N!t#&~O2S57Q!#Ho%p!#HU:!#HP$G!#HP%F!#HP%E!#HP&g01VcS58Q1@!$Dp,!#5z4!$@f-!$@o1!sM'!#6>-S5!$A$3S5:!s95;g01WFS5<Q1@Q5;O2O3S5=g01X9g01XeQ2TQ58Q1>Q1|Q2yO1Q5<!s4&!su$!sV$>!sI&2H!sD-9!sD%!sA$2Q1\O1S5?Q1|!tu$S5@Q5<Q5?Q5@!sj%AO5S5B!uy$5O1S5CQ2rg01YQS5DQ1;Q!s+@g01Z>!$Bq$5Eg01ZkS5FQ1!w8$HO2Q5EO4Q!s8$!xK'|!vj:!s2n<Q2{!w,'G!w@3!s$R2S5HO2S5I!uA-p+01TO2S5J!v%'E!s?,N!ul&S5K!sV+,2gpO2S5L!v_1!s\&Q55!sZ+M!so,SO2S5N!t06L!sT+OO4!tb/VO2S5P!wq7!t8+3!wZ12}O2S5Q!sM33gO2S5R!sP$!sR+51O2!s|:6!s|0p+01QO2S5S!u36J!u3+TO4!t+$3=!yy=!s_-O!s_+U!u3'xO2S5V!t\47!sP+W!wH-t!wH$X!u893!wH,Y!tA,RO2S5Z!tZ6K!sT+[!v?-2tO2S5\!wF@4!wF152O2S5]!t16M!t1+^!vv/UO2S5_!u;:h!sZ+`!s9'!{#$a!t-6I!sR+b!wN%O4p+01G!}]-!#5^1!s/5<Q!$OD-S5c!s/'dO1S5e!|R/fp!#7%6O7S5gQ3sQ1BQ1AO1S5h!tp$AQ5=O2S5iO2Q2RQ5hg01[MS5jQ1NQ3;O2Q5iO3d!#W,&!|8$k!#C9'\OS5lQ5=O1Q2S!sM'BQ24g01]OS5mQ1EO2S5nO1S5oQ5FQ5nQ3mQ!s?$Q5BQ5CO4O2S5p!tM&og01^;S5q!s{%5p!#D8$^l!t]$!uA%!uN$g01`<S5rQ1:Q2tg01`aS5sQ5?Q1:Q5AO3O3S5tQ1lQ1Ig01aL!$U&$b5!s-&Sf0O1O4i2s2bspB012sQ5H!#6e$cSS5u!u;%d[S5vQ1DO2!u,$vQ1Dg01e!s'$mQ1>!xZ$>f0!|f=!s+%bQ5S!zL&_Q5UO4Q!#4P:!#=B'BO2S5w!yR+xQ5JQ5^O4S5y!ze/WO2S5z!{p?3e!{p+QQ5`!#8t12uf|!#kA$!t^>!#>g,D!#oE%!sw%ZQ!}N%S5{!#3fLP!uK+|Q!#3[43fO2S5}!sH&~O4Q!#3Q+YQ5NQ5OO4S60O4Q!~`A!#AD1B!u/0!t9%iO2Q!#93$!#7r'WQ5aQ!#60$S61O4S62O4!#Ch$HQ!z-%3!t&'5CO2S63O3!~-%3=O5S6!~;$FO4O!#K0$@Q5uQ50Q5gO2S65g01f]Q1N!}S%1T!#xf'fw!#z-%!s3$v!s3/u!s3-!uL'x!#Y2%yO2!x+$!sU-t!sU/5HO1S66!#yu3!$`VU3!sPK!#>HdO1S67!$gw,3nla!uL-!%:A%!v43!$dF$!sc$8!ug:!#D~3!s2/2w!t`A9!s{-ZO1S6:!t47!#7rC!sG2<Q1^O1S6;O1O1S6<!tN7S6=!s3/>!t^%?!tM=<!tA1!s2O!$y%B!s$4!tZ$@!z1-!zL0s!s3,dQ1nfrO!$%h-!s$BQ1vQ5HQ5tfm!#:Z&cO1!}t$cQ66O2O2g01gmQ5tQ3oQ1OQ1TQ3xQ1vO1!sA$i;S6A!~6$t!#4x'Q1TQ5@O2S6BO2S6CQ3pQ!sK4g01iYS6D!#9V$O2S6E!#I=$2Q6Cg01jCQ2tQ5?Q5AO3g01kMS6F!t$'O6g01l^S6GQ1E!#49'O1S6HQ6B!#mj'OQ1S!s{&S6Ig01m;S6JQ1EQ6IQ6Bg01mWS6K!sS%!sP$3O4O6O6S6Lg01n:!s@$3nQ1SQ1v!#k_&nO2O5O5O:g01oAQ65O1O;g020I!#Si/:!ud$;g021YQ64O1i2t1vpB012tg022A!#SX%5tQ3pQ1lQ6Lf0O6!sY%3KS6M!sR%O6g023gS6N!sA%4ES6Og025LS6Pg0261!vD$8Q!#M/$6;O1S6Q!#M/%6QO2O3S6RO2S6SO2Q1;Q2RQ1;f!#q6&6QO2S6TO3i2u1b!tA$uS6UQ!t=$Q1Z!sX+Q6Of0Q!sk$6TO3!sP%!sM'!xh+Y!sH$O2Q6U!vN$;Q6T!#t9&Q1OQ!x_%1ZO2!sO&S6VQ6F!s_+6!t;'V!t4$e!tJ+Q1Z!tK,eQ!uq%Y!v;$7^S6Wg028FS6XQ6PQ!#@6'6RO3O3S6Yg0292S6Z!sD$?!s>%!t9+YQ6TQ1;eO3Q!#XR,Q!#XMUCp!$?>,!$Q@%2of|!#XPC[!#XP/F!#XP$C!#XP2F!#XP%!#XI$S6[!#>L<!s+%bQ!#OS'!#AL,yO4Q5zQ5{O4S6\Q3=Q62!#GY$HQ!#F\$G!#F\%F!#DA&Q!#VZ8!#6k1!s;>!s%$!#7%$!s$%S6]!#5?2S6^!s95_Q!#VU$6_!{0%`g02:;S6aQ6X!#VS+17!#VS-!sn$!#V5&>Q1Y!sA-]!sA&6RO4S6bQ5CQ2r!vN&!v'%!#B@B!{8%5EO4S6cQ5VQ!#Az&!#Ai&61!#@k$d!vq%!#914!#Jn+S6eO2S6!w;9O7Q3sQ!#Jf'6`O2S6g!#Jf&Q!#Ja$5fO2Q6gO3dQ!#JV&Q5lQ6`!#JQ-!#J94!up$O4O2S6h!#J9&Q5q!s^%6hO3dg02:gS6i!~>$;!#BC%!vI+!s+<T!z1,PQ5|!#HWFCO2S6j!vr+k!zk$K!#Uf0XO2S6l!w\:]!#HL+W!#HL4}!#HLNE!#FC/!#G2$!x<%m!y2Gf0O2S6n!u@&o!y4$M!#H02!#K,%6p!#H0RC!tk0R!~0&!#Kb'~Q5a!#JM&6q!#Re&IQ!yu%H!yu&G!$7^,2i2v1tpB012v!#5^$f0O5Q6M!#5_/6[Q!{2'6!~}P!#A:7<!s>1!s++s!{z,r!~e3!s$3S6s!~u's!~u%tg02<0g02<\!~T&30!~T-r!~o1|Q2^!#37-1r!#bF0<Q1[O1S6uO1S6v!}r,!%%x$O1S6wQ5<Q6vQ6w!tN%xO4S6y!#3T%!~X+!#RN$2=NS6z!x8$iQ31O3S6{!#FN?<Q!#V~&O1S6|!s1,}O2S6~!sb7<Q5dO1S70!sS+71O2S72n010!s#$20000S73!#3qGtO2S74!#3q16fO2Q74!#3q3t!#3qAy!#3q&75!#3q/tO1Q75!#3q$>!#3k6!}&;!#6u%!|g&!|V'!{Y-f0!{X<!{S$[!wa%Q6{!#Q$%6fQ5sQ6v!s2$xO3O3!s?,63O3!vd-101Q73g02?DQ6{Q6eQ6}Q71Q5C!x~$x!#DU%6}O!$/-&71O2O9O4Q6MQ6{Q1H!#[3$f0!v+%1HQ!y4&g!y4$f0O3Q1H!sA057!sA+g02@QS76!#@7_Gp!$^r'p!$Xc5!$'2%A!#@FC_!#@F/J!#@F$G!#@F2J!#@F/!#9;E^Q!#hs3Y!#7h+EQ5N!#6`$77!#9VFFO2S78!#9V&79Q!#9?+E!#[}&S7:!#9g0[O2S7!te2`Q5QQ5x!#9Y3!vJ'!#9\KH!#7o/PQ5U!#gg>!{U&!uT:DO2S7<O2S7=!sv$!#9d2zQ5|!s<%!#9aNF!tp0}!sT-Z!vN&>!vL/ZO2S7?!t~'kQ5a!#=X%!}I'L!}$%f1Q6~Q!#4D2p+01K!}c&J!}c-4i2w1KpB112wf1!|:1h!#6H$7@!$OP$!#NZ%!|a'EQ30!#K2%31O2S7AO3S7BdS7CQ7BQ6N!}N$AQ!$6O%Hg02ATS7D!sZ&55O2S7Ef0O2S7F!t0$i2x1z!{#$xf1Q30f0!#J_%HQ!s]+3fO2!tR$S7G!s[$g02B1S7H!t<$E!t<+Q7Df0!sO&I!sO$!t#&!v$$Ag02BM!s0'C_!s0$!%:R$S7J!tD-!s?$!sm&K!u}%!~M&@!t6,1!u;%L!$Ro%B!$&/$!$3D%7MQ2B!sI'N!s[,!sJ$S7O!s[$S7P!sU%Q7PQ2Bf3f!$&j'g02De!sf%f1n20!xD'1!xE$!$42&Ii2y1n!s1$y!tp&7M!xD$I!s+$y!un%CQ30f!xB$QQ2B!s8'O2!#NSbKp!$Ed0p!$mJ1!#5B$E!#5BCc!#5B/N!#5B$K!#5B2N!#Nb07R!}'7!s+-7:!#5B&S7S!|_,]O2S7T!},-z!sJ&UO4S7V!#5KDJO2S7W!#5K'X!t%,\O2S7Y!s_-_!sJ&ZO4S7[!~5/_O2S7!#3=1xQ5QQ79!#5[7EO!yN$]!#5^JL!{;%^!#3o&7?Q77O4O4S7_!#5dXHO2S7`!um+a!#5d17!ta/J!sK&b!#5uTJ!u/%c!u/+=!sW-P!s~&d!vi/^O2S7e!t'>p+01GO2S7f!u4+gQ5aQ7>!#KH%7hO4S7ip+01PQ6~p+01O!#63%N!#TVJ<!#HH33!sJ4!s%2p!#E$+jO!#HP+7k!s/'!%s~,S7!%sp'!s9,n!#Hy%7!$:t$7oQ!#Tk2q!#HZ-!si$!#Hz+!$+=-!tB$!sj$p!#^/+7jO1S7q!#^/%7q!sG%rO4S7s!#U4/!s+57SQ!|r0!zb/uO2S7tO2S7u!wT&vO4S7wQ5LQ7[O4S7xQ7\Q7_O4S7yQ3=Q!wf%z!wf%!#Hq2<Q!#I>+O2S7{!x,8O7S7|!#HX/7oO2S7}!#HX2~O2Q7}!#HX27o!#HX@!v/$!#HX$~!#HX-!s^$7~O3dQ!#UFR7>!#4m'80Q7eQ6o!#BqFKO2S81!{O'82Q7TQ7d!#B`0`O2S83!so06kQ5QQ7g!#4'7F!vx$84!#4'JM!}z$8!$%e&Q7;Q!~i%S86!#4'XIO2S8!$'9&!#4$2YQ7Z!#3oT!%eR$8!#F<&!t@3EO2O2Q7UO4Q!#7N'7aQ5a!#6F%O4S89!#B`$QQ!z3%P!z3&O!#M+3vQ6WQ6XQ2t!#dp+7rO3O3S8:Q7t!#l3%8:!vi+Q1T!}$$S8;O2S8<!sK96E!}M%2Q8<Q6Z!#lF%7rO3Q!#lA$!sD$6Q!#l<'6HQ8;!#l40!sg%S8=Q!#l/$8=Q8;Q!#l&+7q!#l&'8>O5Q6Mg02EES8?!#>z+7RQ7|g02FMS8@!#={&RN!tD$!#?&AJp!#>}:p!$`]$!$QR'!#?&@b!#?&/M!#?&$J!#?&2MQ2qQ7|!$aX+_!$@,07]p+01^p+01]!$?v%7<p+01\p+01[p+01ZQ31Q5HQ6TQ5wQ7cQ7WQ35Q7^Q7f!x,-a!$YJ$8AO2S8BQ7`Q78p!$}q'p!$bZ'p!$@l'!$?0$PQ3dp!#4p98Cg02H5S8DQ1D!#3K%!#5m&!#5N1O6!#7ES8BO2S8E!#3?%FO4S8G!#7:'8H!#7:'8I!#7:'8J!u%8O6!#;|'!s-'!u%%!u+$!#GH%8K!u59O5Q2rQ!t$5!#D3%!v2%8DQ1B!$>P$8LQ1DQ8K!s}'M!s}6O4!sz6!#48$3=!ss$AQ8LQ8M!sk'N!sk1O3!sf1!$%m$!wv$O!se$;!sh$N!se'O!se-O2!sb-O2Q7{Q3d!s[$?!w<$O!s['P!s[%O1!sV%O!$Fj+P!sU'?Q8!#JP%S8Q!{'$rQ7zQ8JQ3s!sD$Q!#Jn%2rO2Q8Dg02HR!vE&RQ1!#PU&7yQ3=O!#8O&!x>$O3Q7hQ7hQ8D!v$$RQ1?!t8'!$<P&7y!#8O'8IO2!v\,8R!sZ$S!sW'!yq&O1S8UQ8UQ7y!t3$s!sO$T!tq&8U!tq$!s:$!#IA&7xQ7\!tg,H!s4%7_Q7_!tg,8R!t6'!#8~&7x!tg,HO2!zh$\!tg-V!sW'WQ!t_&xQ8H!t_'W!t_-S8X!tb4wQ5L!tb,G!s4%7[Q7[!tb'!tV+w!tV,GO2Q5LQ5L!sv'!tJ+wQ8GQ!t66SQ7TO3S8YQ8YQ7vQ8F!tp$VQ8Y!vH55EQ7u!td+5EQ8EO3!~&$E!td35EO2S8ZQ8ZQ7uQ8E!s|$WQ8Z!s|%1;Q8L!~a%O1S8[Q8[Q7tQ8B!#y\%8L!v>'[!sW&!#9@&6HQ1uQ8A!#Uy%1;!sO&6HO2S8\Q!$ks$4M!$kd&Q4N!$j[$8]Q!$kB3Q3~Q4M!sI$!$e1$N!$k='40O<f;O4S8^Q8]!$k52!sw$_!$k518_O1S8`Q43O3S8a!$fcB8_Q8`!tG&8`!$j:'46O<f=O4S8bQ8a!$j2%4:Q4=f?O4S8c!$h5+4@Q4AfAO4S8d!s3$!$e2%p!#KB%8eO1S8f!$e0+!s7%gO2S8hQ4EQ4FQ4GQ4HQ4IQ4JQ4KQ!$ex+Cp!#\|%8iO1S8j!sl-i!#By$k!$fK2N!s>%lO1S8m!sV-l!s>%nQ4QQ4TQ4XQ4YQ4ZQ4\Q4]Q!$c8%oQ!$c0-Q!$bx$!s^$oQ!$bb%!$^wGl!$^w&tO2S8pO3S8qg02I?S8r!sJ'!sP2`O2S8sO3S8t!s9&!#<5$u!$_@'Q4yQ4zpB212]!s+$^!s+$_pB012`!xR'EQ1Of0!tH&vQ1O!s6&!t-$w!s{$O!${C$`!$]A$O!$[I$b!s+$c!s+$d!s+$e!s+$fS8x!s/$g!s+$!$]Y$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!$`4$q!ti'uQ8AO3S8yeQ8yeO8O8O8!#4=%5EO2!s7-LQ5LO2!sD+7[!sD%!sB&7\!sB/_!sB03=O2S8z!sE,h!sE,1?!#:+%!s5&;Q3d!s3+A!#;d$2O8Q!se'!#Bk$N!sI+!$yW+2O8Q2RQ50Q7|Q8CO3ef:p+01_p!#A~'p!#Au9p!#AD?p!#;C&!$|b$p!$Y{?p!#Dm9DQ43!%;<&p!%E97!%#n+g02IfS8{!%r<$p!$Sk%2@Q2YQ1bQ25Q3m!x'$E!%8}'O4!s@5AP!%:?$AP!$gV$8|!sL7Fp!sL%Fp!#ss22^O1S8}!#U;'8~O2S90!sk61!$6M%!%:v$O2S91!sL7D!sL%!%;;$O2S92O4Q1oQ25O1S9!$9h,S94!%;T$!uq$3S95!ut$!%f9'!s>+6Q!%Ls&!s9$Q2b!$@,,!&%7,!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!$=_FS97O4S98!ve$d!vM'!%\d+S99Q!%[c&!sA&!&->29:!sH32VAQ!%K:/4S9;!wW2!yi2!s%3!#]%66u!z-&9!$Bd7!zM+9=!v$&6?!&-`,9>O4S9?!tR/6>Q2kO4S9@O2S9AO2S9BO2S9CO2S9DO2S9EO2S9FO2f\Q8{Q95Q9FfX!s1$6Q9EfT!s1$8Q9DfP!s1$9Q9CfL!s1$:Q9BfH!s1$;Q9AfD!s1$?Q9@f@f?!#p+&!s$'!%K:~!%K:b!|c%LefvQ6NQ1IfzQ1I!vf,O!%Jg1f0!$Dr/4i2z1lpB012zfuQ!%K#$z!sG$CO1S9GO3g02JAS9H!s@$O2O6Q!#A|$!#@a$!#@Q$!#@A$8fQ!#?q=8jQ8kQ8mQ!#>zAbQ4_g02J_S9Ig02KKS9JQ1Eg02L4S9K!s1&]!sR$!%DN%2S9Lg02M>S9M!s>$eQ1f!s>%NO3Q!s;&fO2S9O!uG$MgS9P!v#%4_!z?%Q!#@<'!#@2-e!$y2W8rQ8u!#?T%S9R!$z-&Q9RO8!#?dIf0!#EQ$9S!s6&1!s6$!#GG$!#?]&!$R%&Cp!#\}%1f>O!$tG$!#?m;!s+$!#?jf!tJ'!y'$!tl%e!#@,&W!s>&!s<&!yG;!%-f'~O2S9TO1S9U!#EA+!s7%VO2S9W!#G5/HO2S9XO1S9Y!sT-X!x_%Z!z?=!z9A!#F22!%%s$!#F,I!%$N'!zM&[Q4m!xr,!xb;!u4$!s[%Q43O2f!$x@$!x&~g02NSp+01DQ1YO2g02O3S9!%6f%!s>+3S9]g02OSS9^Q9]O1O2Q!sK/E!sK&_Q9^Q9_O1!%VV-p+01F!sG&`Q!%V\/!#B$&!%VF+S9a!sF/!#KA$FO!%VhB!sL%2Q1~!t<%!%Vf$!sp:!%Vf&3a!s]+!t'+!t,$f0Q9`!$#_%1Y!s+$!#6=&R!$\U-!uq$!#=`-!#b6$!s60C!s6-!#`[%8g!$\R/p+01B!s6+!$\M'!$ZRM!$Z@'!$YL'!$YD'!$W~'!$VS-!tU$f0!tT4A!s6,dQ1np!%Df$!$V`L!%o@$!}8$f!{\$bQ2Bf1!%4{$9cO2S9d!%Ad/2O!%bM&Q2Bf3!$+B%!%]%,4!%]%'!y-3f4!y'D!&[F$~f4!x}8!sg%!xz,!&[t'!xw-!$-M$i2{3LDX!s3${i2|2H!%Nm$|i2}3LO!%OD$}pB01!#Ak-Q!y@3!y0?!xr1!$bx3!zf&O1!wy>!yO~!yO%!$`0,!y0%!yC0f~!y@ZQ1YO2Q4[O2!y1/Q1Y!y2/Q1Y!y3$g02Ol!y5+!sd&3S9e!y97!sj$!#3a-fO2S9g!y@6!tR%!#91%!yB6!sp&!yC,!sW&!yD/Q8{Q9eQ9g!#]S&Y!s:&aQ9f!s:$!#5J0!uC$PFO4O4!$2r%w!s+${!s+$|!s+$}p!$<Q$fyfcf>f3O:i2~1e!sB$~f0O1Q9^Q9`O1g02QnS9h!#6s/G!|K<!sD$O!#6SFG!#6S'G!v8&S9i!ss:!#6V0G!v?1S9j!v-&iQ9jQ!%MM0!si&O2S9k!#`j'3xQ9kO1S9l!#`r$9m!#`r89kQ9l!w;&9lO!#`r/>O4Q9m!#`o+9T!#`e-9V!#B2%n!#`]B9TQ9V!t2'VO!#`]/@O4Q9n!#`Z/B!%If-!#`W$DO4!#@p-!~O%2S9oO!%F[,9oO!%H[-p!#|l%9p!sK0p!sK%!#`p@!vu'Q!vu%q!sh0q!sh%!#A08p-!%Lb$!#A61!#G+Cg02RHS9r!#GHZ!#Aj%YO2S9s!%@C&6!#GR'!#HIXg02RlS9!#a1&30O2S9!#Be'!t&C!%CpU9sQ4mQ4l!#Id'vg02SSS9w!s[7f3O6S9x!tY/!tBW[!tB0!%EaE!v,'_O2!%DM,O8!#KUBi304__p1pB0130!y@&!#=A$0Q1YO3g02T7S9y!#s<&Bf1!#=l%!#>W&2O2f3!s7,!#=A%3!#=A$3!#3k'z!#LH'!s+/!%CT%30f0!$>v%W!%LT$+01Wf@fCfsO!%BT$!#GZ}S9{g02T!$Ms$Q9{O2O4O3i312NZ!v7$1f0O1i321sn200113201021112~1112ypB2132!&''$!#Lz;9UQ9WQ9YQ!#L0\!}{VQ9v!#QT+v!x}CS9|!xo$AQ9b!wj/S9}!$Cn$[!#5>%!s[$!wY~!%p>+fk!vp~9|Q!uP'Rfz!#S`~!#S`%!#YP~!y674c!#X9`!#q2'oO3S9~!#3p+2GO2S:0!#5l&:1!y|+:1!y|C!s+$aS:2!u''~Q1Of0f1O2S:3!%zh+Of1f2O2S:4!s:$!#3;22aS:5!#Xr+Ep!%?S$O1S:6!x@%yO!%NR$!x@~!tw%!{|$!tW0C!tW%7O2S:8!u5$e!sQ/!&vT$!$j^%:9O2S::!sL&!y9~!#3FV!#9rK2HO2S:;!y$+<!y$,<!#3~C:=!xw%f0!&$E&f1!s0$!#44/:>f0Q:6fx!}`~!}`'1~Q:7!tQ$!x#$:9!s2&!#8,~!#8,U!#]LE2JO2!#@R0:?!wb,?!wbE@!}[&2J!#h'$!s0$1!wb3A!#6F&w!#6F~!#6F~!#6F|!#68/L!#C&'S:B!wO,B!#65JC!#65+:3!&19$1~Q:4!s1$!#5{6D!|D$!wc%v!#5i~!#5i+:8!t\$!|I%:!s2&!w{~!w{[u!#Aj:!#5MFo!#H9'S:E!x7,E!x7KF!u-&2@Q2AQ1~!#;I&G!#Gt$9bQ1~!#;I&H!xI9If0Q4?p+01\fu!xI~!xI'!#Il&p!$[G$S:J!#VL%L!%tX$!'%c$!s<-!&8Y$!#65~!#65X!xg\!#Q1'2O!#N&,S:K!xo,K!#6QDL!xf,2Bf0!&;\,!#e:'OO!%im1S:M!#6a$Xft!#6a~!#6aA!wx~!wxy!#6x+|!wx0N!wx,N!wxEO!}`1!ss%!}^/!s8&!wx1P!wx%Wfs!#w]~!#w]&!}S-!#`v-!&A-$!}:~Q:OQ!ua'Zfr!ua~!ua7J!ua+J!ua'fa!#3w~!#3w~!#3w6g02V@Q1EQ:;Q1:!$@5'S:QO7S:!$#d+:!$#dCS:S!#4#2!&DX$9d!zv1T!x;%Tfp!x;~!x;&OtO:O5OD!s4$wi331HpB213!#:l$w!s+,3!#ju%Q2!$uB$@!&J'$!$xe9Q7F!sF$!sZ$!$xF4G!sc&!$x-4I!s]/!$w|$Q!$wb-K!s`%1!$wU1L!s=%:H!vh%S:UQ:G!sC'O!sC$S:!$P6%Q:VQ1~f2f3O2S:!$P,%g02Vc!$w7C!&6-%!tM&:U!wx$[!s+$@Q7QQ1~Q3!$w9$!$v|17RQ!$n?&72p!$n?\!s8'!$mR/:X!$7n3:!%BX$@Q:YO2O3S:Z!$mR3p!$mR-!si$2O3Q7pQ7rO4S:[!$lq;!$vC-7XQ7u!$ev&!$\0%!$\,&!ue%!$l>4!%6%+O2S:\!v+8!%5m1:ZO2S:]O!$l;072O2Q:]!$l;2:Z!$l;@!uQ$O4O2S:^O!$l;,!s^$:^!$l;P!$l&$!$TU'6l!$i9%S:_!vD,82Q6n!$km&83Q!$jE&!$h0+!u}%!$h0>!$go$!$ey%!&aF$DLOOPg02WC!'qE~!'qE~nlt!u8$Xf!|9+g02YmS:`!u'2+01`Q8!vL$!$KB$!$f=%6jQ88Q81Q35Q85Q7`Q87Q7fp+01Wp!$KHHEQ43f!$b#%M!%%^VLp!$Ku?!$/T+!$iZAd!$iZ/O!&l0%!$iZ2O!%7zE!z;27u!z;Y!#7#$!w>87!tr$!$O^$!wK5p+01X!wPUOp!wU+f]fv!#zv5!%%^$:a!#zv-:aO1S:b!#zv$:c!#zv8:aQ:b!#yj%:b!#zv0<O4S:dQ:c!$\j2|O2S:e!$\j1:eO1S:f!#{3$:g!#{3B:eQ:f!tG'f!#{30>O4S:hQ:g!#{6/@O4S:i!#{92BO4S:j!#{<2@O2S:kO1S:lQ!#z0':k!vD%m!#{B/IO2S:nO1S:o!sQ-n!sQ%p!#{HJO!sV%qO1S:r!sn-q!s>%s!#{Nr!#ZyAu!#_B1t!#y|Y9xQ:Q!#y/D:t!sM$!#x%Dp!#wy-1~!#A5$2Q2@f2Q9c!#wW'3!&=m%Bf2!#D;%!#wI=!#HB'U!~x%UfAfqO!&:f$!#Ie~!|%%!zf%!zV%!zF%:lQ:mQ:oQ!yT>:rQ!y&=!y#v!#|~/{!#Q$'!#~O_!sz%!$D],!sS?8u!sS0O7!$JrF!&BJ$!&B@-4!#}Y$Q43!$dO$:u!#R;0!#q0,!}O&U!$:-$f?!#Og~!#Og0WQ!#7>0!u+%:uO2e!$m_88\!ycf!$f#fO8OSQ50Q!#?M6a!%/B/GO!&aA%`p!%#5$!$~s%!%,E2LO2O!&`p,LO2!&?26!&qo$87Q7W!#;l&p!#;fHFQ43f!t8$Pf0ONg02[S!#Ez%1!&}=,D!s:8!#M>$50f6Q!%%P'g!&BW8p+01M!uj'fp+01e!&BW/!u\+!%%<%33Q43!&tE%1O2S:vO2S:wO2O2S:xf4f3!%&-+7W!vT3R!vT1RO2S:y!vW7T!sO1OO2S:zQ:x!s9,PO2S:{!s6,!%DU%!$hr7p+01Y!%&n$X!$~m%WQ3=f0!#HF,!&|i$!$gB2Q1aQ1uO4S:|Q93O3S:}p+01Vf0!sW&[!$EG%!s8,=Q!$E_&f0!$[51!$Zp$g02\[S:~Q1CQ22Q:w!$iC%O3!sF%Q2?f1O1Q21!sH&43O1S;!#Pv%!$CH$!'#Q1!$HJ2!v[$~f2!$B-'!$O^/!}y%LO!$HP02O2f1O3!&zL%OQ:v!$SI+!$po$!s$0S;!&P\$!#S/$=i342xqpB0134i352a3!s2$5i362a2!s2$6Q!%YBa!w/$!$mG<!uN&H!#HFCf!#HF/Q!yO%N!#HF2Q!#HF/f1O4f0!||8;1!}#,7!}#,h!}#=N!}#'g!t]&!}#-3!}#>!w=$!s'$!wU$S;4f5f4!}#,81!}#3S!|V1SO2S;!&Ld7U!sO$:{Q;!&M;,QO2S;6Q:zp!$ra?!|h%Y!|h&XQ3=f1!|h6!|I%Wf1!|I2!s8,<Q1Nf1!#;]%!|P$1!|P8Q!|K+;3!|K%D!|K/2!|K+!|C%D!|C;9z!|$8M!|$23O2f2!|$-;2!|$>!{KcUp!$v7?!#He,!{KAm!{K0X!#Dq&!{K2X!{K18!{K$!{1%9!{1,j!{1=P!{1'ip!{Z%!{1-5!{1>!'S7'S;7f7f6!{',!z<+M!se+!{5+U!{51U!#<d8!#e<$:yQ;7Q;5Q;6p+01ap!#=k'p!{/1!z}%[!z}&ZQ3=f3!z}<Zf4!z}2!s8,!z}$!'DC/4!z}B!v0/5O2S;8O2!$Oa&!{7-5!{72G!#8TH6!#8T$6!#8T>P!{R26O2f5!{R/8!{R?!v8/[f5!v82!s8,!v8$5!v8/5!v8N6O2S;9!v8'H!v8/6!v82H!v8I7!v8%7!v8?Q!v827O2f6!v8/9!v8<!~bcYp!#DS?!to&S!'4uC1!~b0\!}_%Y!~b3\!~b1<!~b%!xE']f7!xE2^f8!xE/8!xE/8!xEN9O2S;:!xE'K!xE/9!xE2K!xEI:!xE%:!xE?T!xE2:O2f9!xE/:!xE=!u|/_f9!u|/9!u|/9!u|N:O2S;;!u|'L!u|/:!u|2L!u|I;!u|%;!u|?U!u|2;O2f:!u|/;!u|:!{Ac]p!#Hd0p!#M&0!tm&W!{AD5!{A0`!{A%]!{A3`!{A1@!{A%!x1'af;!x1/<!x1/<!x1N=O2S;<!x1'O!x1/=!x12O!x1I>!x1%>!x1?X!x12>O2f=!x1/<!x1;!uh+=!uh/=!uhN>O2S;=!uh'P!uh/>!uh2P!uhI?!uh%?!uh?!$g,1f?O2f>!uh/=!uh8!zqcap!%:_@!tk%[!zqD9!zq0d!zq%a!zq3d!zq1D!zq%!wu$?!wu/@!wuNAO2S;>!wu'S!wu/A!wu2S!wu;3`!wZ8\!wZ+3bfA!wS/>!wS96N!#v`%2sp+028!#E1<^!#E1%27p+026!#E1/C!#E1=!&X,%O2S;?fEfD!#E15[!#E14!'{J,!s5&!#E16e!sL1`O2Q;?!s6,a!sC/_!xP%!vE$np+01mp+01lp+01kp+01j!#EO$i!#EO%hQ3=fA!#{W,50!zxce!u@$p+01bp!#G%5!x1&_!zxD=!zx0h!uN%e!zx3h!zx10O4!s0%Q5F!#YI/9!}]%!%:0,!&U&/;@O4O2S;AQ1BQ25O1!#ru5!y1$S;B!#ru-;BO1S;C!#ru$;D!#ru8;BQ;C!#qT%;!y[$!#ru+UO4Q;D!#rr1p!&oI%;E!#ru1;EO1S;F!#ru$;G!#ruB;EQ;F!tG'FO!#ru/WO4Q;G!#rr/YO!$o&3[O!$o&3YO2S;HO!$ms,;HO1S;I!$o,1bO2S;J!sN0JO!$o,Mh!w5%K!sh0KO1S;L!$o0D!%8S%Q9IQ9J!xn$!%7g$gO2S;M!s:'NQ9OO!vi$NQ!%7s1;OQ!$^`j!%27'3!s%I<Q6!%A6?O1S;PO2S;Q!$K&/!$pE`o!sr$!'2e$lQ4sO3S;R!t$2g02]:S;S!#u38!$oT84O6S;T!v@G;@!$W'$8t!#o=,!$M?Hp!#u_/EQ1~Q;Pf1!#=t$2Q!'2u$Qf4!s?$@!'2x$1`!#7V$!#ub82a!#uh/uQ9=O2S;U!'`4,3GLO!'2u$!$n=~B!%6q%]^Q2QQ;U!u9'!+<M$;VO1S;WeQ;Wg02^_Q1N!#MX%ifC!%pK$bg02_iS;Xg02`kQ5!$Pa$`O2!s1'tO2!xO$EO1!s-+;AO5Q1oQ;X!{s%Yf;f7Q8{!#<|&!#hq$aO3S;Z!s:-uQ1uO3S;[Q2@Q4V!s+&;VO2S;\O2S;]O2S;^O2Q4VQ8{Q;ZQ;^!%%s&aO2S;_!s=$[Q;]!s='u!%#&$4VQ;\Q6M!s2'VQ6Mf0!%H+'6MO4g02am!uk$:}Q;YO3eO9g02bo!#HH%!v1';YO5g02d3S;`!vO,jfD!%LG4f`f<Q6NQ10Q3[Q10!ub$Q!#?S$!sT&!'L6$2!u6$!yB%!s?$O2S;a!u_$!$5s%yg02eCS;b!sj7Q3[O1S;cO2S;d!v%&eQ;!s-$f!sj$!s\549O2S;g!sT&h!sT&i!sT$g02enQ!sa$Q!s9$g02fWQ!sz$Q!sR$Q3}!|;,1Ef!#jp$!#GD$E!%GG$g?S;j!$V_$0O2S;kO!#kC$!$?F&;dQ;gQ4;!sn'!s%/O!sz0!s19O!sS&!xW$g02g]!tI+h!}[$!'Op$!&r$&I!ve%!$7J%!vV$sQ1E!w4&Q;cQ49g02hdS;l!'NC-Q!'N;%!tS90!y~&!x6'!s>%S;m!'OB$Q4<O<OB!{U%Q;_O<Q;jQ;aO1O6Q;jQ4V!s0$!#>k4`!#:\$n!#>k/nO1S;o!#>k%p!#>k9nQ;o!#=J&o!#>k0WO4Q;p!#>k5XO2S;q!#>k2qO1S;r!#>k%s!#>kCqQ;r!tG'r!#>k0YO4Q;s!#>k/[!#>k4]!#>k4[O2S;t!#=Y/tO1S;u!#>k1dO2S;v!sN0v!#>kNj!w5%w!sh0!'z9$!#>hDEQ!#>+-`Q1E!%I1&f!s632!%hW%3O2S;xO4O4!$v<fk!u?$]O2S;yQ!'Hk'l!#=og!'L]$!+d6%2S;zQ4mQ;y!$-2I!#>'P5O6S;{!uiG;zQ8p!u^2O7g02iI!sb7O5S;|!#>NLi374__x!#x\$7!#>\3!$yF&2Q1}O2f0O2Q:W!#6_$f5!sB&3!%k}$;}f!#PP$!#7n$!#>i=7!#>o';h!$D{%1!+<^&3H!s+%APO6!t|$!$S2~4Q3YQ!++^-O6!#9357!#:Q&!#:D'eg02imS;~Q:}!sK+3eO9!'y'%!#;e5O4Q!#<1-kfE!%at1fef=!#5s5a!zI$<0!#5s-<0O1S<1!#5s$<2!#5s8<0Q<1!#4R%<1!#5s0XO4Q<2!#5s+;H!#5f-;I!#5^$<3!#5^CHQ;I!#5^&I!#5^0ZO4Q<3!#5^/\!#5^4^!#5^4\O2S<4!#4L-<4O1S<5!#5^1eO2S<6!sN06!#5^N!$B3$<7!sh07O1S<8!#5aI!s%&!#MT7iO2S<9!s:1hO2S<:Q;!+#^$!#M\0!#6S2!s+%a!#w1%S<;f2!#6X&O4!#6j+a!#tH&<<f3!sG,!#6jboQ8r!#5f&=O2S<=!#6_g!%/#&<=!#4~$!%-q'!s}`!#OC%!t|%!v&$>!s}g<>!#ON+;zQ!']M$!#8X^!$Fx@!$zs$!#8@'!t<-!#9897O6S<?O7Q!#8=&!#OiO7i384__x4!s4$8i394__x5!s4$9!#8U6!s%$!~Z$f1f4!#a}&f1!#y,$!%3+%;P!$#;$~f6Q33f5!'\Z$<@!#Hc0f4!zq%AQ1Of6!%}{$<BO2f9!#948!#9@B8!s+$9!#Q=0p,1AO2S<CQ4?!#QA'Q4>p,1Af<p,2HA!#QO-:!vF$!$BC~!#9O/1A!'mt$1aO2Q<C!#9N&Q!#9I%!sE%!#9H,!#8|2O4g02k8S<D!#9J+lfF!+6?Dp+01i!#eW%!+zS-<Ep+01Qf>f:!#9|5b!#6&$F!#9|/FO1S<G!#9|%H!#9|9FQ<G!#9|&G!#9|0YO4Q<H!#Hq5ZO2S<I!#Hq1<IO1S<J!#:9%K!#:9B<IQ<J!tG'J!#:90[O4Q<K!#:9/]!#:94_!#:94]O2S<L!#9#/L!#9i$!#:6,fO2S<!'pd/<M!#:6N!&1i$<N!sh0N!#HnI!%?Xqo!#H+9!#5NO!#]jC!'kz&!#Fe5!#53%!#]pV;k!#E~%!#4Y&2Q1tO!'i<%!#3m0!#]`78|!}T$!#Er%AP!#El%!$TN~!$TN$!#EX0AP!|\$l!#Y04AP!u@+!#3?'!sU%g02lHS<OQ<EO1O1O3eO:!#tE%!#3%%<EO4Q!#3C-mfG!+C81p!&s2%!#3&,Pp+01Tf?f;!#3&5c!zv%Q!#3&/QO1S<R!#3&%S!#3&9QQ<R!}a'R!#3&0ZO4Q<S!#F$,t!#F$/u!~m&T!#F$CtQ;u!#F$&u!~m1\O4Q<T!~m0^!~m5`!~m5^O2S<U!}^0U!~m4gO2S<V!sK0V!~mOm!vu%W!sh0W!~m?!~g7!$Y}-!#@Cl!}p%8q!%+A&DO2!}x%!#hg'!$YSAq!sS$q!~M1!$YVD!|0-Q8v!tF$Q8w!z4%8vQ8v!~A/!&>1K!s+$!}qlQ1u!{I$y!}o2Q1u!}m3!sQ&<OQ<P!}f3!}L$<P!}d2nfH!%og2!%nG/!#_<$!s60_!s6-!#|J&!%M9,c!%og7^!s6+!%v8~!%v8/p!#]y$!tW2]!s6,!%v;&\O!%oyMS<!$43$f@f<!#4j5d!|s%Y!#4j/YO1S<Z!#4j%[!#4j9YQ<Z!#4j&Z!#4j0[O4Q<[!#4j+<4!#4j-<5!#4j%\!#@YC4Q<5!t2'5!#4j0]O4Q<\!#4j/_!#4j4a!#4j4_O2S<]!#3[/]O1S<^!#4m1hO2S<_!sN0_!#4mN!$nN$<`!sh0`!#4m~!#4mR!&KY2SO2S<aO3S<b!#z/6<Q2!,\c,S<c!#5JW<b!#5J^!&LJ$!tw$dQ<c!#5T0<d!#5T~!#5TK!'WD$x!#5T3T!#5T4T!#5T&X!#5T2HQ1TQ<XO4g02mPS<e!#tN%ofI!#tN%!&?_$f5f`Q3u!s^+I!&?v&Q!sY'20fJ!sY'9=Q9>f6fb!sY/J!s=%!#6g021fKQ2bQ97fsfCf?!#3A5g!{G%f!#3A/fO1S<g!#3A%h!#3A9fQ<!%zm&<g!#3A0^O4Q<h!#3A,]!#3A/^!#3A%i!#3AC]Q<!#y+&!~9$!#3A,`O4Q<i!#3A/b!#3A4d!#3A4bO2S<j!~/0j!#A,3kO2S<k!sK0k!#3>M21!vu%l!sh0l!#3>~!#3>a2aO2O3S<m!#3;+2`O1S<n!#3#Xm!#3#c2aO2S<oQ<n!#3#1o!#3#~!#3#J2b!{q$w!#3#22b!#3#3!sQ%<OQ97!#3#2!}T&O4g02nb!}n,2fL!&N7&fpfDf@!}p&;K!}^+;L!}V&!#yT:K!sI$!#JQ$L!}V1_O4Q<!#yT6`O2S<!#yT2<qO1S<!#yT%<!#yTC<qQ<!#yT&<!#yT1aO4Q<!#yT0c!}k5e!}k5cO2S<!#yT/<tO1S<!#yT2lO2S<!#yT/<!#yTN22!}n%!#yT/<!#yTJ!#Wd=!}tt!+Bh'!#V|&<aO3!+Bs%!#ea+4o!#ea/;T!}EH!#W78!#d0-0Q33!+AP$1S!#vV$O!+A`%!$6'$f!}X1!#WD41u!+Xj%S<xp!+Xx'!%\b~!%\b'!#WC,lo!u>$T!tZ+y!~''<xO!#WA2loQ<y!}s%!,6P$!}Y+O4g0306Q!&]$+23fMf}g031?Q:}Q94!s:&!vf&9^Q2@Q1~!sg$!%0X$B!#4t%!#c_$!sJ1AP!sJ+Q8|!sI8Fp!sI,90!sI71B!sH-1!sH8D!sH-!#e9&4VO!$Ku%O2!#43%<7!#43'<8!#43%z!#>c97!sI$!~j%8!#430bO4S<{Q<z!#>f,!#Xm/<!#Xm&|!#3yCtQ<!#Xm&<!#Xm1dO4S<}Q<|!#3|/fO4S<~!#4#2hO4S=0!#4&2fO2S=1O1S=2!~s,=!#=x$=3!#4,/oO2S=4O1S=5!sQ-!$&n$=6!#43J5!sV%7O1S=8!sn-7!s>%9!#x+K!#x%0!#wv';MQ9!#wkL!$/6'<;O4f1Q;xO4S=:!%WKZr!sTO!#v7@zQ!$FT/!#g2B9t!#eq-O6!#tH:6O6S=;!#x{bl!#w|,[O2S=<!tI&S==!#x~`!$1N$!$HA&S=>!#iOB!w:n8t!w:T!#^^,O6!#x<,!#x:L!#x2$!#w|82!$`8%!'Py$Q7NO2Q!&8p&!&Nb&!&Nk-3f2!#w|$=!$]E%!$@X%Of3!#wp$=@!$uz$Bf4Q;}O2!sv-!#x'<!#w}<0f0!#7t4A!t/%A!#7t=!sI+!#7t;!sH,!#7t:!sH,!#7t4!%Q|&lofAp,1qf@!#m7$!#yE$8!wQ$!#<w}!+b8,@Q1Eg032IS=AQ94f0O2Q=AQ:}!%~U1@eg033N!#<>$O2efEO6O6Q2Y!#<f&fMO3g034RQ!&ra+24fNfzfBO6!,Z4-N!sO$5[!$\>%!,rU@3SFR!#He%5fO!sz$p+01[fGfCQ3jQ25!s%$QQ1~g037@S=B!zZ%f0O3S=C!,mS%Q1~Q90g037]S=D!sH/EO2O2i3:2iv!{J$:S=FQ:|Q93Q!#;f$!#:]$!#:M$!#:=$=2Q=3Q=5Q!#9K==8Q!#8y?!#8|J<:!#9,,OO3S=GO3S=H!#95'!$2_7jO2S=!sr/!#9g6!#9i,!#9GD!#65D!#Gu:!#5>8=;!#w~I!#Ro$8~O2O3S=JQ4m!#_?81!'tF7!sD+!$ZN$u!$ZB4!s$3S=K!%sb,!%IZX!u2$=<!$DQ+!#7X'<?!s|$!$3xd;z!sy'!srB!#:?,!#L_V!#VO$!u7+S=L!sVA!wh%!$[b1!#9g\i3;4__p!%=z$;!|F7~f0!&K;$QQ2@!$DE'2!yH$Q!x:$2!#9\+4!$Dx$2O2f6!s@$!$3=$!#:?%5Q33f3Q4r!s[%!$37'!#~9$!$3b$Q1Of5!t'%!sA%!$]58!#:=I!s+$;!#NS$90!$S%&1~!{C4!{L5!{:'!&|r@!#5U%!#9f+!#6n&q!#9g&5SEP_F!$4<~!$4<5!vy$!#7P&Q:|O3S=M!#7Q/Q!#7L&!sD&NO2O2eQ4}Q25Q=FO2O6!#8M1Q=Cp,1!,E-$Q91Q!#8$$!#7z&O!#7z~!#7z:!#7},=H!#7V7!#86/NO3S=PO3S=Q!#7Q<!#J</!s+$<<f4!$B},!$C10;xO4!%XSf!#Gq$6O2S=!#Fz+S!#8bp<?!#8bI;zO3S=TQ4mQ!$BM'S=U!#7U`RQ4xO3S=V!#5G1W!#Kp:8O6!#7sc!$Cn$!$l03!vW;!#6|CT!#6|3S=X!#6}[!$Bj&!#6{;!#6~%4!#6~'6!#6~&f3O2f4!#6|05!#6|+7!#6|%f5Q!#J%$!}x$;}!#71%Q<AQ=@!#6V;!$BfC!#6V/1!#6V,;@!#3&$!#5g/BS!#EW$!#5k1B!#5e~!#5e5M!#4m0!#5H0O!#5H;D!sY&2!#5H1Y!#5H~!#5H+!y&7!#5T3!#5:$=IQ=P!#F7@lO2!s71k!s7+=IQ=Q!$&o$!sh8=IQ=G!#Fc5!#6:EaQ1E!zQ$4!$RG8!$RM,6O2f8!#Z;18!sB&8O2O4O4!$Rjm!&hA%kQ1EQ8}O2S=Z!#C}I!#3,@ZQ8rg038:!u=$x!#8,&\!#H3$[!t2J!#8+P!#6D9:O6Q=UO7!#J^R!#7=;;O6!#8W<=W!#8q]!$f~%vO2S=\Q=[!#IS2!t_:<!#8v$!#8zc!#:8$=\!#IoJ!#=4+!#8Q$!#HV]9i3<4__x6!s4$<i3=4__x!sH%=i3>4__x!sP%>!#9%-i3?4__p!$f^$?!#36E~Q1Yf7O!+1t%f8!,_^%7O2O3!#9X%:!#9C%3f4!#Hc$!#9r&!s>&6!#9[$3O2S=]f;!#9v$=]!sG,!,DG%!}d$!#:E$<O!#k%&!sH+}O2f8!#:@$4!s/'8Q!$VJ$Q!t8,t!#:i$!s^'!sP$<B!#J-A!#:hN<!s+$=!s+$>!#:z-!s+$?!#;$%2Q4S!#8T&!#;32DO2Q47Q48!$w7&!#;>+D!#Yf%1qf6f=!#;<%D!$i}-!#;H$A!y8$!#;H~!#;H,!#:m,!#;H0YO2O6OB!,f:'p+02!%X^/P!%@CMQO2S=^!%@C&c!%@C-Q!%@C1c!$=]%!%E:AR!y;%R!%E:>lO!%E:0RO2fQO!%@e+=^!%@e5!%=>a24p+022p+021p+02!uJ$!$;d$p!%`X$!$;q'!%=>@L!%=>-27!%At$4!%=>127!&2o3!%Bi$H!%Bi<!,}l&2Gp+02F!,cr&!%Bb<R!}f'S=_fUfT!%Bb5kO!%Bb22!'/0$!sH'23O2S=`!%Be525!sO10O2Q=_!s6,1!sC-!#sy$ap+02?p+02>p+02=p+02<p+02;p+02:O!zi$9!%Bh$28Q3=fQ!+@m-f!'R&%fR!{#NS!ux$!z|$e!z|/S!z|2e!z|I!-e{'!z|>o!z|2UO2fT!z|-!tg%TO!%i76!t@5!-e^'!t@=20!t@2VO2fU!t@4U!t@6!|Cc8p+026!x|$p!|R'3p!|W+!$--,!|CAP!|C0;!{N%8!|C3;!|C:L!|C<!$/Q$p+02Kp+02J!|C'8!|C<!#n:'S=bfYfX!|C,=a!|937!{h17O2S=c!|979!sO14O2Q=b!s6,5O2Q=`p+02Cp+02Bp+02!s^$@p!|@+!|+%=!|+&<Q3=fU!|+00!yO2X!yO%X!yO?3!yO2YO2fX!yO4X!yO7!su7!'D>2ZO2fY!su4Y!su4!zDc<p+02!vh$9p!zS'!%Qf$p!%]<$!tl$6!zDDT!zD0?!yO%<!zD3?!zD:P!zD=6!zD'!x3$N!zD'4!zD<Z!zD,df]f\!zD-`!zD3;!ys1;!%S;72=!sL18O2S=eQ=d!s9,9O2Q=cp!#9W'p+02Ep+02Dp!zX+!zD%A!zD&@Q3=fY!zD3!y+36!y+2\O2f[!y+4\!y+6HQ1I!#7L/oO3!'_q'f]!#8UM^O!#8U&20O3S=f!#8X+^O1f0!#8J4!xL$zf9Q9Gg038]!tS-!%A8%1nQ10Q3]f0Q;0!%;p%yQ;bQ3]Q1n!s:$Q1~Q43g039<S=gQ1Y!uO$S=hO!%+?9!$21&Q;0Q=hQ;l!vU$!$:;'2Q!%=B,3xQ1EQ!s}$f!tN'@S=ig039YS=j!sp$!$2~$O!$YF528!$0w$!'D]/=kO1S=!'D]%=!'D]9=kQ=!'D]&=!'D]1oO4Q=m!$BS420O2S=n!$BS1=nO1S=o!$5X$=p!$5XB=nQ=!%>J&=oO!$5X/qO4Q=p!$5U/sO!$BS3uO!$BS2!#@o$!'Cc/=!'Cc%!$5I+2<O2S=r!sK0rO!$BPMB!w2%s!sh0sO1O2g03:FS=t!y3'!#Nc%!'No$!yD%!,\B$EQ=h!vG$!#aa'43!'Cr$=v!sG,1Y!'KQ%=hQ1E!#kKD!'e{O!#WoQxQ9R!#h:Y!&Bp$!'FC'Q;T!#Um0!sbE!$5[+!&IlH!#f:1!#SK$1Q9S!#Rx%vf!#RY'43!''R2!#d|1!#TD$5!'PK$=uf5f6!$tA/!#O}/i3@!,^;&3pB213@i3A4z!,_#%3Ai3B4H!s4'B!sZ$!%;Wc!$>3&oO2fpO6O4O6!#6S%\!#6SM]!#6S'1o!#H&-]O1Q9G!#Gu5!#7w$!#6x-!sN$!#7y+^!tLN!'Fd$=!&<g$21O3S=xf0!#7m90!t>+H!tK,O2!um+!#9B9=f!sQ'!uA3!+GP-!#@@UAp!#Ly?!#3<%;!#@@CY!#@@/D!#?K$A!#@@2D!#@@9U!#@@<;!#4_$yp+02!u$$!-&/&3G!#@C/=!&Dd$=zfbfa!#@4,e!#@42!,8f$=!&Cs+2@O2S=|!#@:6B!sR%}!sR,=O2S=~Q=!$n>+2>O2S>0!s6,<O2S>!xz$Lp!#If'p+02Ip+02Hp+02!-&9$2F!#@M%EQ3=f^!+HZ,>2Q!+LYQ!#Hp$!x28p!%st$!x7$:!x7D!-/0/2!-/0$2!-/022CQ2qQ>2Q>2Q3sQ!+VpF!&i['!+V#&2G!+R{'!+s;12SO2!sV2Q=zO2S>3!+TQ'!+WP9=|!s{'>3!tA6!,XD&O!+WX-2U!+Vy2!sz2!,ON/!sB1>1!+V5,!sT%y!+Wo:=}!+Ud/fa!u\4p+02I!tq-!+WuO>0O!+Wh7!t;%b!t;8J!v-0!+X/?={!u40Q3G!sx8L!v-2p+02T!v0<~!sz+!,[#52H!v%0O4p!|A>!#hQ$50!zS%O3efp!xI$p!#3=+!~y2p!}W@p!#K?'f^p!#Rn?p!}%6f`Q=wf_p!#Oo:p!#WI0Q=xp+020Q8{Q2XQ2@!$BE-^O3S>!#[H$!/;b/!$cQ%S>!+6H$!/9a$f!s+$>Q!/:#%!+2,4>6!sj/!$o'%S>7!s9+!+0i&>8O2S>9O2S>:O2S>;O2S><O2S>=O2S>>O2fNQ8{Q>4Q>>f@!u1$\Q>=f?!s<$5Q><fB!s<$eQ>;fA!s1$fQ>:!+0i$>6Q>9fI!s1$7Q>8fCfDO!+0i~!+0iqf^OLefEf0!#NB$g03:hS>?!#>Z+!,VH'_!%%b$S>@O1S>A!#If+!s;$BO2Q10!#KO'f0O1!sg3`!sg'C!'$i%y!#O^/!#L2'!tL%>CO!%eu$1Q!sW-;b!sN0>AQ1nO2S>DO1S>EQ>@!#L{&g03;?S>F!#O5$Q>@O2S>G!#Iv$>H!sO%3!%hp&!#M$&!#Or,!s9,Q1EQ;j!#EY%!#R8$!%hu0>EQ>HQ!%g:M;mQ>DQ>HQ!-7983;\!se&3xQ>Fg03<<Q>AQ>G!#QuC=iQ=jQ>@Q>@!#O<%!uo%IO<!#OA+BO<!sI&!s>$!#Q~4:!wm%J!#Q~->JO1S>K!#Q~$>L!#Q~8>JQ>K!tG'K!#Q~0qO4S>MQ>L!#R%52O2S>N!#R%1>NO1S>O!#R%$>P!#R%B>NQ>O!tJ'O!#R%0sO4S>QQ>P!#R+/uO4S>R!#R/2wO4S>S!#R2,Ep!#Ae%>TO1S>!+1s,>T!vG%V!#QkB!u[$:O2S>WO1S>X!si-W!si%Y!t<+fiO2S>ZO1S>[!sN-!/5\$>\!#Rf2!&xY$>]O1S>^!sV-]!s>%_Q!#Rg$!}A2k!}A'`!#R~1!s7%!#RZ$g!s7'S>aQ>`!#S-,>`!'yA$!sO%>a!#S',g!t<6l!t<%O2!{E%<_!+8G$!tH,!s6+!sv%F!s6&S>b!#KF%!#TM&!$h8$!sL%b!#Tj%O2Q>F!&mC'E!$2SN!$1>3!$@j5!&'F$>c!$2]:K!s+$LQ<9O3S>d!$2%-!sP1>d!sY4:O3!t/&!sX2>c!$2l5!$2n?!$21&3!s64!%m\$!$2~2!s2'!#WHp!%kbCl!%^a+2_O2S>eO!$Qh_!#WA$!sl+Q9R!$-lF!$UHp>e!uK$n!t^'oO3S>f!uNa>f!#ZM0!$T,e!$79%!&1Dh!$FO&9!$3R%8!'z^4!xvE!vC,!$2AX!#\R&!$1[:!#\a$!#9I%f0f2!#3R02O2Q9!&g1$!$T2&!sP%3!#4o$f2O2S>g!#5N-gQ1Y!$T1-1Y!'xt%!$SZ%!#k50!st%4!st&5!+_3%!$0`N!$0B2!sx%7!+/k%B!#6j5tO2O1S>h!uM%Bf7!tY$f7Q>hf5f6f8f:fG!$DI/!$/s,3@i3C!#^z&4!s8$Ci3D4z!tX$213Di3E4H!s4'E!s+$A!s+$Bi3F5cstr6!s5$F!s{$!#_=b>BfrO6!#<1$!#]J%>A!#EI$3O2g03=A!s:1!'F_$!+Hk%Q=xO2Q=wO3eQ!#?`$!#>B$!#>2$!#=z$>UQ!#=U=>XQ>YQ>[Q>\Q>^Q>_!''J~!''J2!%'7&!|qZ!+&_%!#4D'l!%'V'!'&jHQ!%Ae$!{81!#{T+!{;&1O!'V-1!'&q,fpO2O1fCO!'&iE!yGg!tl/=wO2eQ!+93,f`Q!-xX5_Q1!-xX8!#G,%!sE,O!#}9&!#~Q/`!v2$f`!++Q&>i!sm:!#wT,`O2f_!#?;$!+95%>iQ>jf7f3O4O3fFf>fG!zo<!#E$-5O2S>kO1S>!':U,>!%wH$>!':U/!#`j$nO1S>!':U,>!%K,$>!':UJ2!-Wc$>qO1S>!':U,>!':U$>!'4Q<!+$3+2Qp!#{s$pB!$s1~2qp!&y?'p!&OZ&dp!&O_'!~o=lQ>mQ>oQ!v4>>rQ!ubIH!#R}%!ub~!ub$!#55~!uJ$:2Q!+$622J!#9`$tp!#\_&1!%6GF!~GlO!y^$!t`09!t`%uO2S>v!+$?128!#oL$!sN&S>wO2S>x!sL&!v^~!v^%=Q:>f0Q!vL%0!#5h~!#5h2>u!'~@+>w!s2&!{d}:@Q!'|5%!{d$1n!{d~!{d~!{d1CQ:D!x++I!uM%!{R~!{R3>v!'z$+>x!s2&!uk~!uk%FQ!'wA+2Sp+01m!uk~!uk1!#<T%Yp!#tj$S>y!'j=$2B!'wJ-!s<-!'wJ&!{?~LQ!'tk%2Np!$Hw$pB!{?~!{?@!uDe!'oT'2Mp+01jO!'oW~!'oW32=O2!x&&=!'r:'!ud~!ud,Pp!&'Q$!ud~!ud5@!ud+@!ud'p+01X!ui~:SQ!'oh%2Jp!%vO$!ui~!ui$!'ok$i3G2PCpB213G!s+%i3H4POSTpB013Hi3I3PC!+N+$I!&SH$!'m?'10121!'m?+3Hi3J3PC!s3%J!sSC!s+$G!sL'11!sL3i3K2HS!tb$Ki3L2WM!s2$Li3M2MU!s2$Mi3N2ST!s2$Ni3O4FRh!u~$3Oi3P4SSP1!s4$Pi3Q4SSP!vr$3Q!uv$}i3R3PAD!s9$Ri3S3A!u~&Si3T2BY!s2$Ti3U3VA!#S;$Ui3V3dC!sL%Vi3W4dCP!st$3Wi3X9diet_hul!w?$3XfGf=O6!v8'Y3MI!up%Y!v8+1!ve;Z3WMc!s3$Z!sSB3i3[3MU!sS%[!vl=!sS'\1E!s1$\!sQBHi3]2!&;1%]i3^2!&;K%^i3_2!&Lx%_i3`2!-pP$3`i3a2x!sb%aO9!xQ,2rO7i3b2NL!v4$b!'vt&!s4$!'vo;n0112u01!,{H$f0!%`F%!sP%uODODi3c3sf!#Wz$cODi3d3sf!wn%dO8i3e2NX!s4$!|?%{i3f3LD!yf%f!/ArP|!/^k+fuQ2ofv!'?_CU!&ss/@O2f|!&sp2@!/6T/R!-m%9wO!'?A%!/62%!&y6-v!s@%!'AJ$p+01M!-l{%!/Wg%3R!$3K-f!++m$3g!/W83~!s?%ep+01JQ52Q53p!,9=?!&xB$C!-lN%B!'jb%!&xE,O7S>zeQ>zei3g2L!}d%gi3h3LZB!s3$h!y8$Q!s+$P!#31A!z+%U!sLHT!sLHN!|dC!s+$O!sLHL!sLHM!}~Ei2MI!s2$i!sR=i3j3FI'!va$jpB012|i3k2XP!s_$ki3l2H!~j%li3m2Hw!s2$mi3n3Hfl!s3$ni3o3Hi!~,%oi3p4PFhi!s4$pi3q4PFlo!s4$qi3r3PL!~>%ri3s3PF!#8W$si3t3PF!u0%ti3u4PRNG!s4$ui3v4HPFX!s4$vi3w3FOK!s3$wi3x3FRM!s3$xi3y3FPC!s3$yi3z3A!sM&zi3{2Hk!s2${!s+$S!s+$!sD%Ri3|3DI!t;%!+na%i3}2F!vY%}i3~2_!+'T$~!sD$3i404digspB014!u%$25!s+$6!s+$!}J%8!s+$9!s+$:!s+$;!s+$<!s+$@!s+$A!s+$B!s+$!u-$2D!s+$E!s+$!$#K$F!s+$!tl$2!#5U$!&h5$J!s+$!u9$2L!s+$!-MF$N!s+$O!s+$!x2$2Qi413x2!yL$4!s{%R!s+$!u|$2U!s+$V!s+$W!s+$!w0$2Y!s+$Zi422H!tG$42i434fue!xd$43g03=c!#4\%!0ty~!0ty~!0ty^O[eo").
Qed.
End PrintfCore.
End CANSEC1.
