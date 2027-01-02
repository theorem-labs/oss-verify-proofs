(*                     (                      ): r2 port of         D17b/AsanW/F_printf_core_flags.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows:             's substitution map (                                 FILE window, buffer floor, printf prefix, static split, the guard's .got slot and the guard, by AddrA name or addr! sum), the AddrEval import (for addr!), the guard's .got-slot match pattern matched by its contents (                     addr! is not allowed in a pattern); otherwise statements and proofs as 11-15. *)
(* reloc14 1e24d5a50e7f99e60a7adf440260ae7b *)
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
Ltac2 kr_t_F_printf_core_flags () := KReplay.lz_vm "#$VHI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!tA:?!s<2>!tQ$!sE+=machine_state00I!v@=Z!sD/!tU24list00C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr25AsanWDF_printf_core_common7ctx_all!tQ=uni!tQ~mon4finvC56Stdlib6ZArith6BinInt1Z2le!yu>Z01!sD@2!s~<3addC9!uKUSpec6Prelim7zlength!vZ25Logic2eq00C!|J@;bv_unsigned!sj83and00!v9>t!w}=prod00C:!uXT6C!y/%P!wo$L<!s-%_model;parse_flags!y$~3sfx!x#=lorK!umA1C!vl8notK!|xA1!y$b4znth!w:r8flag_bi!u2=!#4[&2!u4WLibA5ExecF4evtF!xDi4AImg5asegs!tbV3Lib6MState2MS!sgZ5Frame3mkR!};A7Z_to_bv!#3M?3!tSZ8PropExec7seg_rom!{<<6to_nat!{\=sub!~K<3nat!#<t-!#451!{u3!s_,7nat_indK!t$@!|]96eq_ind!#::~sfx_nilC4!v3&9micromega;ZifyClasses7rew_iff!vz=of!vz$!|N<!#7m$!wB=max!tRB5mkrel!vF87iff_sy!xi44Znat5Nat2Z7inj!u8$!t3Dapp!sK68ZifyInst@!u`%_!yc%_eq!tC>9is_nonneg!uo<8max_spec!#;$8or!#:;=>pow_po!t2D3pow!t,84True!t/>:pow!t'&!#7|A2I!vQ5:ZM!w%,!t#$!zz$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol!#AM-!~172!u]N1!sR66VarMap1t03!sD@!sbA!w_7!sD,!wQ75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!t<<4kind!u@8!t\36!sJF5!sJF4K!uLL1!xw>5PExpr!sI8!st13Op2!tg8!sp24!sIE2!sIE3!}e=unit!t~K!sMJ3!w6F3!y1<8B!sJ&!sH6!|>-CZ!sT$Checker_sound!#Hi<bool!#=E3!sF31!t@A=!t@0!sR6!|V&4find!#:68f_equa!#:S89False_ind!#98=8inj_succ!#ATY3Mem7mem_inv!#Cl_5munch!#?p}1W!tnawmono!siZ4Step8rw_cell!#N4~8hi!t2&!#H@_stk!x~^8bytes_at!sjV!#M\%<F_fmt_fp_lib2zb!vQi9F_pop_arg7va_area!s~i:F_syscalls7got_sspI!wFZCells4cell00K!sje1!uWt9ssp_guar!#JT~9zb_!#IG%!zEZArr;u64s!sme4u64s!#6_13Nat3mul!#T[[StepF<sf_evtF_stepK!#eyC1!#Rc@D!#Rc%_obligation_1K!#eD?5Instr5instr08!sRHaluop0!s~B!#fD&4tree02!sSO1!#XpC1C!#fMX:fetch_word!#=MA2!t0Z8is_ecallI!w<M0!#j-ADecodeC:d!s-$_any!#WmZ!z1$ast8sf_congTK!u\Y>!#j5&result!wV=!u8%3Sem5alu64!#lhH4sext!#@^78eq_trans!#Zgb8alu_addi!#=d^D!#ft&_!}-'add!#RG;7add_0_rK!#S+<1!#6N};z!#=%$read!#=o]2wa!#YW=u!#['B6mkapp!#l=+5!sh$8PeanoNa!#6S+!#Y[A!t7$!#r0Xov!uy$_!v+$!#^4~fmt_rng!{-<ind_r!{-c6!z2$i!#8e@9bv_!zg%!}6Jz!}6$!sy?:bv_extract!#eH=N!#7PL6BvBase@le!w`%_to_wor!zi_3zxb!se^Azext!u['!tc$!v1A6!~^&!x@b9b_addsext!#84b<sf_load_goal!wl,5Lists7ListDef6Forall!#n3b6acc_in!#AC`=rng_acc_litZ'!u$C!#~4,!sG90!#A0M6!sRHmsize!#sdW!w_0?sf_install!wg$I!#<+C4core!uGC!sO,1!~FI9bvmap_se!z%d7sf_ref!#G3aAeff_fp!zs%intro!ugE3eff!#x>X!tF,;sf!z5$co!#Wg[!}u+4v_o!#7|Z7ZBridgeBinr64!$#:'_lit!sxb6zr_lit!#`cD7!#IxM9!#:[calu_or!}]N:!sRN5!sRG;branch_cond06!#sa;4negb!|cI6bv_ltu!|`c!#Hq&1!#8Tf!u[&pc!$&l=tb!sC<4land!z@bA!{4/_!sw$!#AO65proj!#db+4Bool!s'$=negb_true!#xr@ltb_ge!$'BU2DU2Pf=!$'9%zfacts>!$':&_rangeC5!#@x'!#@p%6IntDef!$3M%!uG76eq_sym!#uq75False00!v$=2!u?j7sp_test!#bU~sfx_cons!u%jE!$3j,!s~$_none!#@4`7evtF_eqC3!#CO$7tactics<!#jb%_helpI!#GJHtree!$6WW!uc7;lor_bound17!#}]<lor!w3$!|,6>!|,$f!#l\$!|-Cl!xv~n;land_M64_i!#G2c6v_sllw!#HF@8bv_swrap!uk=shiftl!sF=modulo!#WkH32!#;iM3!szFlow32!vHdw!vH$!#;eM=!tAc5v_and!v'N:!t@c7alu!tBK!#=o/2!#=QLeqb!wzE2w!$-N<3eqb!#;ra;zr_!|T$lit!#YF59SatDivModCZ_mod!$/d%!$0pB7eqb_neq!#4ai9flag_som!#<[j5flagw!#94{!tx$!#]3@;!$98%_rev!vDpnone!$$NE!#8I<6eqb_eq!#7]}6u8!z,$!#^O}S_FLAGS".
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


  (* [comment removed for export] *)
  Lemma L_FLAGS : S_FLAGS.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_flags ()) [] "#/}'p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%[g002;Q!tS$2gS1;!tJ$!tB&<O1S1=Q1:O2S1>Q10Q11Q!tI%?O1S1@!sf%3LS1A!sD'!tq$BO1S1CO1pB1!ua$Dg003nS1Ep-0!s:%g0055S1FQ!s%,:Q1Fg005SS1GQ1FO1g0063p,2RBp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tOPg007VS1Hg0086S1Ip,2Fpp,1Bp,2BSp,1Dp,2DS!uA-!u7m!u,Pf9OLg009VS1Jg00:2S1Kf8O2S1LQ!s8%PS1M!y/$f8O2!s:&nS1Nf:f9O2g00;KQ!vR%mtO2S1O!s;$<RS1P!xF%<lS1QQ19f7O2f8O3g00=VS1RQ1JQ1Kf:!sV$>1S1Sf:Q1MQ!{v4!s%48!zd%TO1!s$5S1UO2O2S1VQ1VQ1Pg00>MS1W!z$$!yu%O2S1Xg00>mS1Yg00@HS1Z!u7%Q1Nf>f=O2!tc$AgS1[f<f;!s6&BDS1\!so-f9f8O4!uH$BdS1]Q1P!sA,g00C=S1^!tA%3O1!{U-!s%%!ux%NfEfDO2f4O2Q1Sf4Q1OO2S1_O2!su/@Q!tq'f5O2S1`O3!sE$Ff5g00C]S1a!sE&6O2O3S1b!sE$A!|^'DaS1cf6!s2$F9S1d!te&S1e!tW'KfD!tQ%DQ!vb%g00F[S1fg00G^S1g!}C%fKg00HoS1hg00J0S1ifbg00K1S1jQ19Q1Np,1qg00KWS1k!x&4;!#30%lO1S1m!x$-2S1nO2S1o!~5,Q!sx&MQ!#4M%2!s/-!s28;Q!#6-$p!xy%q!y87!sA%rO2S1sfaf`!t4-q!tV%t!tG1!s%z!#6j%uO1S1v!te'wO1S1x!u,;!s$9S1y!u-%zf_!u0%!}x%{Q!wX-Af9!{~%|f7f6f5!uY-3!sd%}!s9-7O1S1~O2S20f[fZfYfXfWfV!t+&EO2S21fUfTfSfRfQfPfOOOfN!t>+!}}4!ut5!w|2!sP/!v7%22O1S23O1S24!u`+25!u{<26!#3C6v!sL02O2S27fMQ1dQ1:O1S28fLg00L5S29Q1gO1O7O4!#:G$!s+;i202a5pB1120i212a4!s2$1i222a3!s2$2i232c'!s2$3i242k!s2%4g00M=S2:g00M]S2;Q1OQ1NfAf@O2O2!}S$N:S2<g00NYS2=Q2<f0!~g%2<f0Q2:Q!s[+BfA!s[%O3g00O3Q2<!#<B0!s%+J!xT'f6O2S2>!#3}%Lf7O2Q1O!#3o%FQ!#7L$5O2f6O3S2?!~w$LQ1Sf8!~p&S2@Q2@!sU$XQ1YQ!#65-P!#5}$Q1[!#8h$S2AO2Q!#6-0KfJO4O3!#5`;VfA!#5`&!#5V1QQ!#5I$bQ!#4_-U!#4_$U!tm&Q1fQ!#4U'\Q1hQ1ifsQ!#3Y0sfrfqQ1tQ1zfpQ1{Q!{x,}Q20flfkfjfifhfg!{U&VO2fffefdfcfbfaf`OOf_Q27f^Q28f]Q!yQL!yK%!yE%!y?%!y9%!y3%!xT&>!xT0R!#:'$O1O3!uT0T!uT&k!uT4jfi!uT&hf:f9f;!}L-!~g%SO2f>O2O2f8!uj&!uP+!#3G'=O2f^f]f\!~]'OOfW!sp,!|{0!~5-!}k%B!}'5CfVQ28fU!vK/i253Hkk!ut$5i262HK!s2$6i272PF!s2$7i282Hb!s2$8i293Hfl!s3$9i2:3Hw!vZ%:i2;3Hp!sq%;i2<2H!s2%<i2=3x1!}e%=i2>3x1!w;%>i2?3x1!wN%?i2@2!sr&@i2A1!t?%Ai2B2!t>&Bi2C1!s{%CS2Di2D2kkpB012D!},9!|v+K!|v,2?Q!|P>O!|P&!|G6JfI!|G@UfAO2S2E!|J8P!|J8T!|J%T!|J7[!yt&r!yt4qfp!yt&o!|J6!|H+ff!y^&UO2!|H/f_OOf^Q27f]Q28f\!|Jqg00OTS2F!|P0Q!|P,g00P3S2G!v8'!wD0Rf>O2S2HO2!sE,!wl&f0Q1[!#DF$S2I!wc4NfMO4S2JO3i2E1l!y'$Ef2Q!#D&%g00PO!t6&2Hg00R2S2K!u$%Q!t{'g00RYS2Lg00S9S2M!#Gy-2NO1S2OQ2HO2S2PO1S2Q!#D,&Q1Kg00SYS2RQ1KQ2PO2O3S2Sg00T6S2T!#8d&PQ2<O1Q2L!s]%O1!tK$<g00T[!sp&2Lf1!sI$f0!#3u$PQ2<f1f0!vW$U8!s1$2O3i2F1y!u[$Fi2G1x!s1$GS2UQ2F!tR$=!tf%O2S2VQ2Q!t&$RQ1Kf0O2!sS'W!wg$Ff0!s7%Q2OO1S2X!uZ&Y!vT$U[S2Z!sd$!#:x&2:!sZ0LQ2Wg00V@S2[Q2PQ2Y!tK&2Y!#:s'!s=$O3eO<O<f0O4Q!v:$VmS2\Q!vw%]!{w%Q2OO2S2^Q2\Q2MQ1:!#M9&O2S2_O1S2`!sO'LQ!s7%aO2S2bg00WRS2c!sA$;Q2OQ2EO2S2dO2g00X4S2!}+%S!sG$d!th,R!s7'S2fQ2dO3O2!}U&2d!v^$!sO'fQ1KO3!~z%R!t5,1NfVfB!{C$2!#N%$XNS2g!#7@&!#A}%h!#FE0<O1S2i!#Aj&jO2S2k!tj'hO2S2l!u\'jO2!s?%g00Y6S2mQ2h!s<$S2nO2!}R/S2o!s['!si$pg00YSS2qg00YoS2r!s`%f1O3pB0000i2H2Ha!x5$HS2sQ2pQ2q!si'!t'/!sF$tQ2gQ!u>&8O1S2uO2S2vQ!ty,u!ty'Q!tt&!sH$w!tt3x!t7&!t_&u!t_,!tY'y!tY1w!tY3zp-0Q!#8=+Fg00ZSS2{g00[3S2|g00[_S2}g00\KS2~!sI%]4S3!s]$2FO2S31Q!s?+]S3!x%&^!sx%k!#H]&33Q!sZ$g00^gS34Q34Q2F!w|$35O2S36O3S37Q!sf$Q!sT'!sL+2S38O3O3!}r$_FS39O2Q1^Q2|!~:%G!s0$g00`2S3:!s`$!s+,g00`PS3;!#55$4!s;,nS3<Q1Ff4O2S3=f4Q!sJ&O4O4S3>f2!s7,f1Q!sR%3O2S3?O4g00aLS3@!#5j&ajS3Ag00bNS3B!s;'c9S3CQ1HQ1Hg00cXS3Dg00d8S3EQ!sL&Q!sG'Q!sB%\S3F!sB:e@S3G!sB;dS3H!uM%fOS3IQ!#4b&3Jg00g2S3Kg00gYS3L!sL%h<S3M!sL$!uH$Ng00h_S3O!vT$!s?%2!x'+P!s9';!s9+QO3S3RO3S3S!v'$iBS3TO7Q!tp9Q!tk$!t#-2!}q%3UO1S3VO2S3Wg00ibS3XQ3SO4Q3TO7O7Q!v'9!t4BSg00jIS3YQ3J!sq&g00k0S3Z!s]7f6O6S3[!t>$1dQ1HO1Q3A!tFVJQ3XQ3W!tA&!sr,!s[@NQ3YQ3R!ui'8O8g00kT!sY,DO2S3\g00l6f0f2Q2=g00lhS3]g00mHS3^O2S3_Q1PQ!s9%hf0f2O2Q3^O3dg00nT!x|%f1O3O4S3`i2I4__ffpB212Ii2J8__varmap!s8$Ji2K5__wit!s5$Ki2L4__x1pB012Li2M4__x!#;A$Mi2N4__x3!s4$Ni2O4__x4!s4$Oi2P4__p!s^%P!#3q1Q!#9=/;f0Q1Nf1f2O2S3aO2S3b!#9#&f3Q3b!#9D,3b!{@$f4!#8w$!#>u%f4O3Q1Jf2Q1Nf3!~1%c!#600pB112L!s+$M!s+$N!s+$O!s+$Pf0!t=&5Q1KO3S3df5fHf\Q2Of6f9O7i2Q7__arith!v6$Qi2R7__sat33!s7$Ri2S!s7&4!s7$Si2T!s7&5!s7$Ti2U!s7&6!s7$Ui2V3z32!s3$Vi2W3H!s3&Wi2X5cstr0!s5$Xi2Y4cstr!s4$Yi2Z4Hkk!sB%ZQ1JQ1!#B/$eO3O6!#Cp'!#C:&Q1[f=f<!vO%!#Cs/MfL!#a%%o3S3e!s]$!#D]&XQ!#bF/!sZ+0f0i2[1pi2\1zn200112[00012012\12Ei2]1e!xd$]S3f!t@1Q2I!td'O4Q2Jf0!t~&!t3'!sB%fMO3Q!t^&F!tY6Ff0f1!tJ7!tE'g!tE21[f?f>O2S3h!tN-!v'1OfNO4f1!t_&FQ3hfO!#Ep+[f@f?O2fP!s9&!u#2PO3Q!#HZ-^!vS0Q!#d}00Q!#dxF^fJ!#V>97!#Lr7]O2Q1Sf]!#Lr6d!#Lr%{!#Lr3zfy!#Lr%x!#Lr5tfsfrfqfpfo!#Lr%^O2fnfm!#VX+OOfgQ27ffQ28fe!#Lrl!#O$RfBfAfC!#Uv3ZO2fFO2O2f@!#O>521!#O76C!#O78126i2^2NE!s2$^i2_2s!#55$_!xO1!xm,!xUF]fI!xU9!sl,!x[6\!x[%\!x[7c!vM&z!vM4yfx!vM&w!x[6!xY+fn!x[&]O2!xY/fgOOffQ27feQ28fd!x[kg00oPS3i!u<0Z!u<&q!u<4!zK$!u<$nfAf@fB!xc4YO2fE!xc$?!uR&!xa+fe!uR&DO2S3j!xk/f^OOf]Q2Cf\Q28f[!uU/f1Q2=!w`3O2O1!#Ol%6!s+$^fQf0fGf6O8i2`1H!s;$`i2a2_!s2%af0O1pB212`!s0,!s+$7!sF$5!ss-!s8%8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$CQ2<Q!#ZwCM!#ZwJQ!#Zw<LfK!#Zw?W!#d@;R!{K8V!{K%V!{K7]!y5&t!y54sfr!y5&q!{K6!{5-!xw&WO2!y/%!xz'OOf`Q27f_Q28f^!#ZtpQ34f?O1!#Zs/S!#dE,!#YB'34f@!sN+!#R~$T!#:`$kO2S3lO1S3m!#:=+NQ2L!sW$!#oj'!#Sd%3lO2O3S3nQ!#Y6?U!t?'!ss$f0!sn,!yZ$GS3o!t0&O1Q2Z!#Yg$!xW&34Q2LQ2LQ3og00ooS3pf@!t^'!#Wj%!sa%2O<Q3mQ!#Y#$2XQ!uB%q!sy%!#XjAQ2[Q3lQ3q!sy&3q!#D-'!s=$!#Xe-3nQ2\fAO1!#X3'fA!v2%]Q2^Q2`Q2bQ!#X3-1NfX!#V|$S3rO2!#Eu/!s7$1!#X4,3rO2S3sQ3r!#En-r!#X4-3s!#X4;YfC!#X4'Q2kQ2oQ2sQ2tQ2vQ2xQ2yQ2zp-0!#GW21FQ2{Q2|Q2}!#Sx$!#S&+35O1S3tO2S3u!sB'6Q!#S9$Q!#S28Q!#S,3!#RK&f5!s6'=f5!#Rq-!#Rn2!sa?<Q1Ff5O2S3v!sk23!s4/Q!#SG%!#N-;!#S-7!#O|XJQ3KQ3L!s2$QQ!#RH%NQ3PO3S3wO3!#Nu&!#P397O6!#QF=!sZ98O6S3x!#RrG;Q!#Rj$yO2S3zQ3X!#Qr+!#QOgY!#QO6!srW!vV%WQ!#Vb%!#|_'3{O3!u,$z!#R^Pw!w]$Q!s[&S3|O8O8O8Q3\Q3!#;_$I!#QL$!#QC$!~o$L!s+$M!s+$N!s+$Oi2b4__x!#<,$b!s+$Pi2c4__p!#4o$c!|a:!#Q=02Q1Nf0f!uG$}O2O2f5!~?$f!#J2%f4!#P+%~!}w%J!#Q1$!#Q>'Nf5!v2-40f6O3Q1SQ3c!{t$41!#9'9!#QM:!#qp$P!s+$cf0Q1J!#3N+_fIO2O2S42!#4#,f5Q42O3f5Q2LfKO1Q2OfIf_f6f9f:O:!#Qp$!#Qe$!#QZ$!#QO$!#QD$!#Q=$!#Q6&d5cstr!#@1$d!s+$X!s+$Y!s+$Z!uM$k!$1V$43eQ43fMQ!$8&~!$8&bWOLQ1Rg010SS44Q1gfX!xJ$g011VS45g012Y!u5<1q!t9&2APO8S46!tM$fXO3!si%46S47Q1g!s=259S48!t:$!$2i%Q!$2d2uO1S49!#i9%4:!yO%;g016>!vS&!vOm!vE&O>S4<O4!tp%7bS4=!tp$!uW$Q1n!s@'8cS4>!s@&1Ag019gS4?!#r#%1!sL';1S4@!sc$!w2,!ut$Q!uo&g01<IS4AQ2{g01=bS4Bg01>fS4!#Nk%g01?jS4DO2!#H$$4BO1O3S4EO4!sj'Q4DQ2{Q4BQ4C!u=,!sT0FO4!#<E$!s$'!#D\/X!#D\%o!#D\3nfm!#D\%lf=f<f>!#Jk3WO2!$,t$f;!#Dr%h!#D^+!#Dr%@O2!#Jd+f]f\OOf[Q2CfZQ28fY!#Jh/NQ!z=%Z!#>z$45Q!yd'[!vW&!y_,[!vi/[Q4;Q!x$&Q!w{%[!w{0Q!wv%[p,1AQ!wq2Q4@!sT$!wl9[Q4AQ!w8-[Q4DQ!vr7!t~0\!t~4\!s{/\!t~5\!t~7\!t~;\!t~<\!t~2\!t~7!$/hT!#P]9[!#P]3!$/~-3j!$/w6C!$/w5f0!v\/^!v\4_!uY/_!v\5_!v\7_!v\;_!v\<_!v\2_!v\9!tj0`!sg/`!tj5`!tj7`!tj;`!tj<`!tj2`!tj5!xF0`!xF&w!xF4vfu!xF&tfEfDfF!xF4_O2!#<3$fC!xF&pfo!#]t&!~8&HO2!#V;-fdOOfcQ2CfbQ28fa!xM3!vO,b!uL/c!vO5c!vO7c!vO;c!vO<c!vO2c!vO7!sS'd!tV5d!tV7d!tV;d!tV<d!tV2d!tV3!#boTfIfHfJ!w}4cO2fM!w}$G!#c,;L!#c,8C!#c,5f0!u$&f!v;5g!v;7g!v;;g!v;<g!v;2g!v;5!tA'h!tA7h!tA;h!tA<h!tA2h!tA1!wT0h!wT%p+01@!wW4~f}!wW&|fMfL!$FX/!wW%gO2fQ!wW$K!wW&xfwfvfuftfs!wW&PO2!#b=+fmflOOfkQ2CfjQ28fi!wW3!v%$j!v%7k!v%;k!v%<k!v%2k!v%3!t&'l!t&;l!t&<l!t&2l!t&/!w'0l!w',D!w'3p+01Cp+01B!w1%p+01AfQfPfR!w44kO2fU!w4$O!w4&|f{fzfyfxfw!w4&TO2!wF'!w<%OOfoQ2CfnQ28fm!w43!us$n!us;o!us<o!us2o!us1!sd$p!sd<p!sd2p!sd,!vW0p!vW,H!vW7Gp+01F!vW,EfUfT!$N^&!vW-oO2fY!vW$S!vW%!w+$!{[$f~f}f|f!$P3%fXO2!vo'!ve%OOfsQ2CfrQ28fq!v]3@fr!u[<s!u[2s!u[/!sK't!sK2t!sK'!u~0t!u~,L!u~7Kp+01J!u~,IfYfXfZ!u~4sO2f]!u~$W!u~,E!zV$!zF,!v:,!v2&\O2!vD'!v:%OOfwQ2CfvQ28fu!#6P7v!uN2w!uN'g01AE!z#'!#cx%2MQ1C!z>/2S4GQ2NO3S4Hg01Bj!v~+!sY0g01D1!sA,O2S4Ig01E1Q!$3/$!s%,tO1S4JO1S4KO1S4L!#N2$MQ2_O2S4!t7$Og01EHS4P!w=,y!w:&Q!w:7Pp+01O!w:,Nf^f]!$JW&!w:-xO2fbO2S4QO2S4Rf\!w@,J!wr$p+01Hp!{4+!wY$!w@&aO2S4S!wf<f~f}OOS4Tf|Q2Cf{Q28fz!wU'g01FSS4UQ1?!$;A,!$Vn-!$W=12Q4:!$Kv+S4V!$L',!s9&Wg01G6S4XQ1?Q4WO2O3S4Yg01GiS4Zg01HUS4[Q4UQ1=Q1MQ23O1S4\Q4X!s7&!s{$2O3!sI,49O1S4]!sI&4]!sz%^!sG$1!sg&_Q1KQ4XQ!s/$!sG%`O4S4a!uO$4O1S4bQ1hg01IAS4cQ1:Q!s+@g01In!$XH$4dg01J[S4eQ1:f}O2Q4dO4Q!s5%\!s50!x^$O2S4f!sr'd!s?,E!sQ&S4g!sV+,2gpO2S4h!tP1!s\-I!s\+i!tA&^O2!sN6B!sN+jO4!t^/!yj$k!u^7!sd&Q20!sb+l!s9&1zO2S4m!t66D!sR+n!t4'Q1sO2S4o!u:<G!sZ+p!u:&!|b$q!sQ6@!sQ+rO4!u?$28!wp=!u8'1!w\'S4s!s9'tO2S4t!sP34S!sP&!wI-t!wI$u!u5<H!t'+v!sl'RO2S4w!sR6A!sR+x!t2,Q1oO2S4y!u9>p+01J!sb+z!s;,NO2S4{!sT6C!sT+|!x]/PO2S4}!t2<F!s\+~Q!u74f~!sD'50!wD%O4f|!#4]&!$c/7!s/1!$bS+S5!s,&2O1S53O1S5!$bz'O2S55!#491O7Q2=Q1AQ1@O1S56!t_$@Q4YO2S57O2Q1PQ56g01K=S58Q1gQ2CO2Q57O3dQ2=Q3]g01L?S59O2S5:Q!$:P%1L_S5;Q4YO1Q59!sR&1AQ1Wg01M_S5<Q1FO2S5=O1S5>Q4eQ5=Q1\Q!s?$Q4aQ4bO4O2S5?!tR&>g01NKS5@!s{&?O3dg01O<S5A!xY$:g01PES5BQ1EQ1h!z{=!s+$50!wA&]!wA&Q4}Q4~O4Q!~r,zQ4qQ4|!~51RO2S5C!sx1lQ4mQ!#3d$!}C+!zq&f`O2Q!zR%!|b<sQ!|>5!#9[$bO2!|E-!|8+!#4@&0O2S5DQ!#4$&!{NCK!y|+EQ4fQ!#3O$!#4P'p!tH/!#;k,yO2fc!#Hb%!~{'O4f}Q55f|Q28f{!#?L,2i2e1tpB012eg01QMS5FQ4[Q4Rg01R5S5GQ4_Q19Q4`O3S5HO3S5I!sD&`S5J!wa$I!tR,4Q!$Fq$5!s'$LQ4RQ!sK51Q!sx$RO!#k;$O2Q5Lg01S>S5MQ4RQ4_!t=$g01TGS5!s{+O6Q3eQ1F!uk+O1S5OQ5KQ4Qg01UXS5PQ4QO1O6O6O5g01V9S5Qg01VUfzp!#iM'Q1NfxfbO2S5Rg01X<S5S!v[&Q5RO!}?$Tf;Q2KQ4O!#zR&LQ4IO1S5Ug01Y:S5V!~F$5O1S5WQ2aO2S5XO3S5Y!#~`B4IQ5U!#|l%5UO2Q4NQ5Xg01YW!#~N%!$k<,g01Z=!#~V%2LQ5Vg01Z]Q4MQ5W!sj'WO2Q2_Q2a!#~d&aO2OBO<S5Zf0O4Q5Y!u@$H!u@-GO1S5[Q2OO3S5\!u$DGQ5[!t<'[O2Q2NQ2O!t<'OO2O<S5]f2O4Q5\!$&Z/f!$&Z1zfdO2S5^O2S5_O1S5!$yj'!$&Z%f!$&Z55_O2O3S5a!$&ZEfO1Q!$&B$fO!$&B@Q3pff!tA'!$&='f!$&=%5`!$&=+!t}%b!$&=K5_Q5b!vM'!$Gh'!s=%!$&=&VO4Q5aQ2\fg!$&=-g!$&=4\!wt&c!sL&5[O2S5d!s?$!zO$e!s?'UO2S5f!$&o1p+01AfjO2S5gO2S5h!$&u1!s7$!$&u-5hO2S5iQ5h!$&u,5h!$&u-5i!$&u:p+01BfkO2S5!tA$!s0$lQ!$'%<Q1!$&u:6!s/'8Q31!$&b5S5m!$&e2<Q1Ff2O2S5nf1Q3?O4S5o!$%TC|!#}a`{Q3YQ3P!#~Ug!$#I$N!#}]&5p!su,F!su\w!$&r'|!$R9$!#~VNS5q!wi,1SQ3}!w#%r!z3$!$xQ%2O!#}[&!sB$s!yK&1KQ3cO2Q41!$Oi3!#}H7S5tf0Q2Ofqp+01Hfbfjf~O6!#|\Nf5cstr!$Op$fi2g!s5$!$O2$g!#|q:i2h4LZB!$O,$hi2i3LU!s3%i!u?,5RO2Q1SQ5RQ1OO2O2e!~?$:Q5TO2O8!|#$AQ1GQ1CO1S5uO1S5vg01[@S5wQ1gfzQ5T!$_0'4Q4eQ5uQ2{Q1!#we$BQ!%0;&!#9x$!$lX$!sr$x!|x$3g01\ES5y!sL%p,2HFQ1NfyfcO2S5z!#:K%5YQ5Zf1!#8D-5\Q5]f3!#7C4g!#7C1{feO2S5{O2S5|O1S5}!#7C1g!#7C6|!#7C$~!#7CEg!#7C'g!#7CEg!tA'!#7C'g!#7C&}!#7C,{O2S60!#7CL|Q60!sy&60!#5%+|Q60!#7C&WO4Q5~Q2\fh!#7C-h!#7C35cQ5dQ5eQ!#6u'5k!#6^2k!t2,lQ5k!#6S-k!#6S/l!#6S>CflO2S61O2S62O2S63Q!#6S=5qQ!|Z'rp+01Ifcfk!#PC$!|]N!|T%!|KA!|C%!|<4z!|<&z!|<'!#d4$!sD%!{P,zO2S6!%9[$Q64!yr$TO1S65!u|%!{8-2!{854!{85h!{82|ffO2S66O2S67O1S68!{82h!{8667!{8$69!{8Fh!{8+h!{8Fh!tA'!{8+h!{8&68!{8,!t}%:!{8L67Q6:!{8':!yf+!s=$!{8'XO4Q69Q2\fi!{8/i!{8F62!{82!s7$!t2&3Q62!{8-6!$5[-Q63!{8?DfmO2S6!%1W%!#>_E!#>8%!#>3'!#=q-!$;sEwQ3QO3S6<Q3X!$?_,R!$?Z,!#;[K6=!te-!ye'!#;a%6>!$I0$3aO2O3!#;+56?f0fsp+01Jp,1AO!#:L$!}Hz!tk'!#P%%zO2fdO2!#L['^!#9P%]hS6@!sQ%!s?%{!w[%1PQ5vQ!#:`$~Q5Sf0O1!#:dH66O!v+$AQ5xO3S6BO2S6CO!$hr$\f2!tc-{O2feO2S6D!$bf&!tB+}Q5SQ6D!tCK5{!#P[$!#;y%Q6!%O{$1^!$$C4|O2!~{%EO2S6Fg01_M!#Q-%2S6GO2S6HQ1:Q!#=o%:O1S6IQ1AQ5uQ6I!tm%p+01@f0!tj1!t?$`5S6J!ti$9g01``S6K!s1%aIS6LQ1Bg01agS6Mf0O1O4O3S6NO2S6OQ28i2j2bsn10112G00021112j00!#UD0Q!t+$!uu11Nf}fgO!$$?'O2S6P!w9&AS6Q!v-%!v%,6EQ6G!vP$!sB&FQ6E!xe&!uc9!#X4%0O2S6R!un-!u/$!u%6!tM+\Q6@Q5vQ6CQ5v!t-2f0!sf@i2k1o!sk$k!x?+bgQ6AO1S6S!wj&6IQ5D!t=,AQ2=Q6I!vQ66A!v8'T!#4W$!sL+6SO2Q6TO3eQ!x&'Q!w}$Q!wx$Q6MQ6B!wt%g01cf!tP$O6!|++6!${p+4!{/%!w$$1KO2Q5PQ6E!sT$!#XR16FO2!wK&S6UQ5!w[,6!wL8f~Q6U!w?G!u>$!sh;H!shKg01e3S6V!ty%Q5HO3S6Wg01eXS6XQ6F!#ZI&!t}'g01fb!t4&W!t4'!tM$!$JA$jS6YO5S6Z!tp0!s5$Q6Ie!vy$goQ1WQ1:Q2<O2S6[g01hPS6\!#sO$O1Q1\!sD%!~34}O2fgO2S6]O2!uY,S6^Q1^Q6[O1S6_g01iU!sq%p,1AQ2OQ6]!tx+!#>K%p,6RG_fmt!#<F%!#>b+3_!#?~/5!#?~47!#?~4k!#?~0!#3>$iO2S6`O2S6aO1S6b!#@%1k!#@%6a!#@%$c!#@%Ek!#@%'k!#@%Ek!tA'!#@%'k!#@%&b!#@%,!t}$d!#@%LaQ6d!#@%&!%3l+!s=$!#@%&[O4Q6cQ2\fl!#@%-l!#@%E!vn/FfoO2S6eO2S6f!#@@2fO!#X206fO2S6gQ6f!#@K-f!#@K/g!#@K>GfpO2S6hO2S6!x6$jQ!#@QGFQ!#W\4!$[,&!$Zw1?O4S6k!#WdC!#A0?RQ3K!$X&&4O2S6l!#WMg!#XA$Q!#XAm!#Y54!#X>VNQ3YQ6<!#CV'!#DDD6<Q3{O3S6m!tU$!#DD&6l!#DD'!#Y%T!s+$O!xc01SQ3af3O2S6n!#Y/-!z;$JQ1Kf!zE+f3Q1N!$WP&6o!sG&NQ6o!~l-1Nf3f6!#:g$!$WrL!#Ow$vp+01Mp,1Afgfop+01DO7!uB$!#EYwO:g01jaQ6[Q!#7h+O2O6g01kB!s=1Q2{!s7$^Q6_O3O3Q!$+n,!#?e$!#p=5!s+/n!#pu%b!#s%'!#pX&UO2S6pQ5EO4S6qQ!$#,5f!#px$6r!sj&dO2S6sQ4v!#sT0WO2S6t!sd1!#sT$z!#sT/!#r&3M!#r&&6u!t0&eO2S6vQ4~O4O4S6w!#suUgO2S6x!#sx6!sT+{!tD&y!#s49~O2fhO2S6zO2S6{O2S6|Q4p!tb%}!#tR<}!s~&~!uY,TO2S70Q4iO4S71!s>,VO2S72!v8<L!v8'73Q6|Q4g!#t_$S74O4p+01CQ55p+01BQ28p+01A!#tm&Q!$0_8!#|g7!s;-!$[-&O1S7!#|u+76O!$0q277Q!$0l$7!#Ui$78g01kcg01lOQ59!$0i,iO1S79!$0i+!ss$!sY$:Q4^Q4`O5S7;Q4b!#{-8!zP/!z?'!#LM&!#F7%f0!~K%012A!#In5~!x2$7<O2S7=O2S7>O1S7?O2!{#'6tQ!yx'!vv,1!$$>1;Q!$#b/7@!w=8O7S7AQ2=Q!$#c'78O2S7B!#<'$56Q!$#^$55O2Q7BO3dQ!$#N&Q5;Q78!$#I-!$#14!vF$O4O2S7C!sx&>Q5!t3$1Q7C!$#+$m;Q1g!t_'!tl%!#E|%{!#E|$7D!#CZ'6YQ7?Q1:Q5B!$$]$nKS7EQ1DO2Q1\Q!s1$g01o4S7Fg01o]S7G!x6$:Q7:f0!{f7!s+/g!~,&c!#3{&72Q73O4S7H!xD-~Q6v!|$$!#3S-XO2S7I!su1lQ4mQ5E!#3S-!}r'ffO2!}Q'7J!#35U!y:$K!#355!z3,!~|1p!$3/$fi!#MK%7L!yf$S7MO4S7N!~|=k!~0&OQ6pQ4zO4S7PQ!#66'6uQ7L!#5O%O4S7QO4S7RO!~D$D!x7&5!%l}&4bO2S7SO3S7T!zu%28!sQ%BO4!${_&!xJ$EQ7AO2S7Uf1g020MQ7UO1O;g021U!#9]-1BQ7DQ1Cg022eQ7FQ!x^-!#Ob'f0O3Q!tc,!tJ/O1i2l1v!tH$lg023M!t%%Q7DQ6{!#Ld+J!sy$D!#Sw,z!$%S$7VO2S7W!zk$!sK4!#P#%{O!$%S'7WQ6XQ6{!#N'&Q5!sq+!$%I-5OQ7VQ6zQ5PQ6z!$%<$!#Q?$CQ5Q!t|%O6!#U?%7!#LF$f!#<O/A!#4M8!{/2!y@%6RO2S7X!{:'7IQ!zQ'7Q!#3f$DQ!#3G$C!#3G%B!%'J0012\!#=xF!#5s8!vL$!#5A$Y!#5<3S7Z!#5?0!#4x9Q!$BpD;!#9R6!#9O7!s%+w!#99-[!s,%\!s6']O!#9\3^!s95_!#9o&!$%1$7`Q4ZQ!$CS'!$C$'1MQ!sd$!$CK+!#9{/]!sA,4_!s8$[O1S7a!$CE%7!#P\$7bO4S7c!#:;/!v^%!w:&!#>C,71Q!#=_'73!#3:27=Q1k!%wO$7d!#36$eO2!#=g'!#9l:!#9o$3O1S7f!u{+2S7g!wz8!$:^$!#9q+`O2S7h!#9q17@O2Q7h!#9q3`!#9qAc!#9q'i!#9q/`O1Q7i!su$!$9r%Q!$9m=!|>8!ul&!#dN'!u-$j!~>$!|Q1S7k!wC,!#6b-!#6@15D!#6@'!|~+g!|~;!#5}$eQ!$7C$7YQ!$7>'7bO3O3S7lQ7e!#4<&l!#4<2!|r$!xB%!sM$MQ7Y!yY$b!#4<$7=!sD%6O5Q5!#bF%g024WfeQ6xO2S7mQ!#d{%:f0!t+'[!%x,%fO2S7nfh!yI%o!#`R'6@Q1FfgQ!#X5$!vb,[Q7n!#AF$Q!sT+\!#|~%!t%2eO2S7p!#dC$S7qO2!#6]&!tc$rg025\S7sfgg026nS7tfg!#Z~/6O4S7u!#[%28O4S7v!#[+2l!#[+$5hO1S7w!#Zm1l!#Zm/5iO3S7x!#ZeEl!#Ze'lO!#ZeDl!t9'!#Ze'l!#Ze%7w!#{z,gO2S7y!#ZeK5hQ7y!sy&7y!#Xq'!s=$!#Ze&\O4S7zQ7xQ2\fm!#Zh-m!~+%{!#snBiO2S7|!#ZW0i!#Z-+jQ6i!#ZL-i!#ZL/j!#ZL'S7}!#ZO5HfqO2S7~!sH$8!%d#$!#ZL=!#sq1!$2x$1O2S81!#Z0C!#W`85p!#WcDK!%1F&UO2!#V}'S82!#XdB!t&Hg0284!s4$!t2$2hO2Q19O3S8!#X9-!#X5@!tk$!%C]&0O2Q1Sf0!&&f&8!#}y+!vI%5Q1Sf1Q2w!#WM/12Lf0fvfmO!$0f$!#Vtx2!#j`&!#3</pQ7r!#3=$qO3S86eQ86e!sL&7m!s<$eQ5Fg028WS87!#4k$3S88g029C!#4z%!s~+88Q7qQ1:e!#WP4A!#7Y&!#7qH!#<62j!#6j%S89O2!#Uw&8:!#87C!#@^<!#@O=!$Pm3!&4J+O1S8;!#@+38<!s95=!#@?%8=O2O3S8>g02:JS8?Q87!#S-,4O1S8@!#@1+!sq$!$\q/2BO1S8A!sI-;!sI0!sd+8@O2O3O4S8B!#@I0k!#M,M7o!#L{/7M!$Ml$!w1/!#S&4!#@4+S8CO2S8D!#<d9!#@7/8>O2S8E!#@72gO2Q8E!#@728>!#@7@!uj$O4O2S8F!#@7-!s^$8F!#@7J!s+0~Q6s!#Qw$6tQ6uO!$Rw,7O!#@S85gO2S8!#y9$4zO!#R:/YO2S8H!t11lQ4mQ73!#R:/!#_V&!sq$I!#I?%O4S8J!x6H5D!#R'4~!#R'<AO2fjO2!#BU'S8KO!$SO<5C!#Q}$8LQ72!#TC$!#T]'!#_748G!}m+M!#TW+8N!yb'EQ!y@%D!y@&C!#B~887ffQ7KO3Q7of0!#B/+!#A@&!#Nq0B!xH,!vPJ!u+0[f0!#U3&!vf-!v3'!u2I!#O29!#5Z6!teMg!#D=$!}U>S8O!t`%!}6:!#aT<!#OR4;!#5`6;Q!&IC+S8P!#5K2!s$3S8Q!#5[&Q!#5[$Rg02;6S8Sg02;b!#N{5!s{$!#5U/1lO1S8T!#5:&T!sD+1!#5p%UQ1MQ3VO1S8VQ4XQ8UQ8V!t=%WO4S8X!#5c%!v;'3]!#HY$<TS8Yg02=2S8ZQ19Q89Q20O3O1S8[!#NQ6!v:-!$b@%8\!ue1]O2S8^!sb:2Q8\O1S8_O1S8`!s[,aO2S8bn010!s#$20000S8c!#6@GRO2S8d!#6@18DO2Q8d!#6@3R!#6@AX!#6@'e!#6@/RO1Q8eO3dg02=_S8fQ!#6B4!|xYh!|xIf0!#3'@F!xB%Q8[!#^h%8DQ5GQ8U!s2$WO3O3!s?,7SO3!w3-101Q8cg02>hS8gQ8[Q8CQ8]Q8aQ4b!yb$!$[\&!xL%h!s4'aO2O9O4Q5QQ8[Q3]Q2=Q3]f0O2S8i!w<&8YQ!yq&M!yq&f0O3!t|$!sF1!#7>+!#Rl'1!#Pn+!sa-!#5B1!#:dFiQ8I!#:d$!#:$'ZO2S8jQ6!$fj0!wk'70!#82%k!#TW9;O2S8l!ti$6u!#;&0\O2S8m!sx1lQ4mQ6r!#;&-8L!#;&%jO!#9<$!sl$!yXVkfl!yX4!uE2!tj+!$q5&S8n!#;U<DO2fm!sy&73!sy%!#;R96p!su&oQ8HQ6y!u~/[O2S8p!sR&!#>k2NQ8l!#;_'q!#>h'!{V'H!{5%f1Q8^Q!~x3p+01G!{p&F!#9i-i2m1!&H$$mf1!yvE5j!yv3S8rQ3^O3!{G&1~!#PZ'1~!#Uz%2!{D$sO3S8tdS8uQ8t!#dk%8s!sO$!tD&g02@5S8v!s]&!tL5!#Q9$Efn!w-%dO2S8w!v-%xf0O2O1S8y!t\$!#<8$f1Q1~!$@Z&!uO&!t+'!v`$1~!s[%z!u9&G!tc$x!tc/Q8vf0!sO+{!t+/0g02@RS8|Q8w!#;e,!s%~Q1yO1!s$eS8}O2S8~g02A0S90Q8wO1S91!vG28~!un'9!&/f$g02BAS93!sL1|!#400e!wa&Q8}!w$&S94O1S95!w'%!sb&!s_5h!s_66Q59O3!#RR$!s`&94!s:$S97!tU,96O1S98!wc&1000g02B\S99Q94O1f0O4Q97!xE$!#T#$!tR&!&F5$S9:!sy$Q1J!&0C$!si%S9;Q1J!%^>$!sX,2f1O2S9<!tS&=!tj&9=Q1Jf2f3!sd'g02C=!t-%!&&z%!}E%1!}F$00!#[c$F!#[i%!th%9;!}@$!&R<$Gf0!vA37~!vA/S9>Q1~f1O3S9?Q1JQ1~Q9>O2Q1c!|A3Ifr!|5$9@O1S9A!&fz&!}j$!s1%!u~%B!}q$!sC&!sm5JfsO2S9CO2S9D!#9Q&A!|<&!s]=LfuO2S9EO2S9F!s]'!sW+f1Q!&h@'i2n1!&#5$nf1!s~DMfvO2S9GO2S9HO!$%^$F!u?%IO3Q3i!se/!sC%!x9$!t<'g02C]!s{3Nf!#3X$9J!tK29JO!tx-S9KQ5J!sF,d!ts4g02E3p+01OfxO2!|U%!#:^$!$j:$9Mg02ERS9N!sl+9L!so'f0!&0J,!t229M!#4Y%!tJ3A!s--p-0f0g02EnS9OQ2q!$E/$k00021!z>-]Q5Q!tb&3O2f0O6Q9OQ3iQ9Of0O2i2o2H!$eZ$oi2p3Heq!s3$p!sc$`Q1]Q9KO1e!#b+'1~Q9JO2Q1SQ9JQ2uO2O2g02FKS9PQ1S!{73!w9%!v?$S9QO2S9R!#7}$9S!~d/T!t+,!sa2PfyO2S9UO2S9!%{e$Q9V!tF&!#3<&!tg+!$ga%9R!sG&!t_,9V!tE&W!tE,!}}+FfS9XQ9RfD!v@$4Q9T!#iQ/GO4S9Y!#iQ2IO4S9Z!#iQ2}!$EW4Rf{O2S9[O2S9\O1S9]!#ih1}O!$EW49\O2S9^O3S9_!#isE}!#is'}O!#isD}!tD'!#is'}!#is%9]!#is+!u$%`!#isK9\Q9`!sy&9`!#>d'!s=$!#is&mO4S9aQ9_Q2\f~!#is-~O1O2S9b!$E`MXp!%8s$S9cO2S9!xN$e!#j5/9!&Sw2!sK%fQ9!&Sw-9!&Sw/9!&Sw+S9g!#j@5Yp+01CO2S9hO2S9iO2S9!$El>!%q=&!#jI2!%yA/!s6<!s+$8!s7$!$F3-!%yK+O4!$F9`!&Kq'p!wH%k!#j},!}S$!$FIg9lQ3YQ9k!sr4!%yA83O6S9m!$D=I!&GS'S!#CO%S9!$D'$~f1O2f3!$C99Pf0Q9O!#4`8_p!%@6$S9o!#=$-f?fFO!&F+$!#kTw!s+$`i2q1!t#%q!#R$%n!#Eg&O1!#;x@KftO2S9pO2S9q!#:m-!#>H,!s;+!t&&!#90-112\00!&6i'n!s+$k!tB/9A!s{/!&d|59CO!&ds:sfrO2S9rO!&5_1p!%Ix'O4S9s!#HN%EfgQ2{!yS$D!&6P-Q9C!#6,+O2O3S9tg02H5S9u!tR+!#7g/AO4S9v!#7g2CO4S9w!#7g2w!#7g-!#@a$xO1S9y!#7[1w!#7[6x!t]%z!#7XEw!#7X'w!#7XEw!tA'!#7X'w!#7X&y!#7X,!t}${!#7XLxQ9{!#7X&{!#5X+xQ9{!#7X&gO4S9|Q9zQ2\fx!#7X-x!#36$}!#7XA!#:h$~!#7>0\!t;,^Q9\!#73-\!#73/^!#73+:0!#735Sf|O2S:1O2S:!sK$!$wUIp+!%Pg%Yfsf{p+01P!$wX~!$wX+!|,%S!{'$!$wX%!&Q:/9tQ1[frfq!#@O$!|53!%W]$O4!}3&!sY$!|3&q!|31p!|3/S:4O3S:5Q!}3%X!t>%f0!t/5!%T=$O4S:6!}>&[!sM3Q9rQ:5O4S:7g02IYS:8Q9qQ:4Q9rf1O4!uE+:7Q9s!&QP+!sd&!&RB31[ftfsO2!u?'F!u?1E!~L2:9O4Q:6!&Ri2:9!u0%!&Rg,!&R56uftO2S::!t;'H!t;1G!t;1O4!v@5!%W\$!&RY/::!s?$!#3%+[fvfuO2!#9<$!&R_/!tE&R!tE1Q!tE1!s^'!$s1%[fxfwO2S:;!s5$!#`z0R!#`zE!#]1&7!#^$%:<!#_N%tO!$Tn2gO2S:=!#^e5!%ID&S:>!#aU7!sO+aO2S:?!sR&@!#ab8!}s%Qfz!z[%A!{S$!sq+8j!sd&BO4S:C!tm/iO2S:D!tJ1!$Ul$!sc+m!sc&EO4S:F!$V$>_!uI+G!v-&w!tU/7!#dN$S:H!#bgM7X!#bQ%S:I!#bT>`!tJ+J!#bT<QO2fzO2S:K!v?2H!sb&LO4S:MO!%KhEbO2S:N!s]&O!s>,fO2S:P!t%-!#cD%:QO4S:R!sO,hO2S:S!t-<^!uF+T!uF3:A!#N;$:U!u<16t!sX&V!#cm-UQ8^p+01T!#cT%S!#v?4S:W!|%%p+01KQ:Wg02K6S:X!|#0Q!|#E8o!xf&s!{n':PQ:E!{F/!we29VO2S:YO2Q:L!y&$!v13!zK$:Q!#iL-!v0'fvO2Q!uc'S:Z!#iOR!ud$O2S:[!#iN'S:\!y{,!{+'!y`7PO2fyO2S:]O2S:^O2S:_Q:HO4S:`O4S:a!yX3!}p'p+01eO2S:bQ:BO4Q!~z+:>!v71WO2S:cO2Q:<!th%!xI$eO4S:f!x>%!xF%S!xF&R!$X4,:g!%lY+h!%hE6g!zi$!%hE+eQ:Y!u]+p,1AQ9UO2S:!zc$ifvQ:cfs!%hA+ap+01`p!#IO&!tV$]p+01\Q:[p+01!s'$Zp!#OD&Xp+01Wp+01Vp+01UOOp!zP%7p!u8;jg02L<S:kQ1D!#uY%!un:O6!zW,!xs5!x?8:iO2S:l!ww&mO4S:nQ4yQ!w&%oO4S:p!tp8O6!#}{'!s-'!tp&DQ1E!#d5%:q!t|9O5!s>$!t$4!$TX$R!uy%:kQ6IQ1DQ:q!su'r!su6O4!sr6!#6Q$28!tb$@Q6IQ:r!sk's!sk1O3!sf1!#;j$S!ta%:k!zF$@Q:s!se't!se-O2!sb-O2Q8^Q27!s[$>!v{$t!s['u!s[%O1!sV%!#>,$T!tA%!sU&>Q:u!sU'v!zs$hQ:fQ:pQ2=!sD$v!#]+&!zI$wQ:kg02LY!%-W$:xQ1>!xi/O3S:yQ:yQ:eQ:oQ2=Q!sI$!t0'zQ:yO2Q:kQ:xQ:x!s`'aQ4yO3!s4'n!s4%:d!s%$!wU$!sT$!sk'!%e@&:a!#6{':nO2!~O$y!t&&6IQ:{!sW'|!sL%O1S:}Q:}Q:aQ:n!tj&:|!uV&:}O2S:~!tj4\Q4uO3S;0Q;0Q:`Q:m!s`${Q;0!u@6GQ:_!u@,GQ:lO3Q:H!s%$!u@%!u4+GO2S;1Q;1Q:_Q:l!s|$|Q;1!s|%1:!%,6'O1S;2Q;2Q:^Q:i!w^$:Q6I!u-&;2O2S;3!sZ$!$Zk&5OQ:]Q:!#}Z&1:!sR&5OO2S;4Q!#a3$!#`{$!#]T/!#]E=9eQ9gQ!#[_?Q6=Q6?!$$T$Ip+01_!%9]~!%9],!uc$O3S;5eQ;5e!$vv%!xO&HO2!s7,6IQ4yO2S;6!sG,d!sG/1>!|d&!s5&:Q27O2S;7!s6&@!~G%2!su+28O2S;!sd'Dp!%fv$!s5'!#6P'2S;9!%Nl%EQ:gQ:jO3eflQ9UQ9V!#8-&!w^{1!$yE'!%@X=!%WKD!$|HVw!%U`6!%A#M;:!u4,5r!#Q,%3aQ3aO2Q6!'5t0!%@|0;;!#Rw'!zK%fy!#^%~Q6@!#M&2V!#M&0U!#O^1;<!#\E/!#NO+Kf0!#[y&Q9N!sK+;<p+01Jf0O4!#]4,UO2Q!#[n+U!yZ|!#Vi0!vp'p!&$Y&V!#Vl~!#Vl,!'RC$!vk$!#Vl,!#[9%VO2f6!$%K%!#Pj$84i2r2F!yj%rS;=g02MFS;>fxfw!|~~!|x4!$UUD!$T\,82!|2CS;?!uU%Q1RQ!$S6&!$SU%;@!{z/S;A!#78$Hf~!$S?~!vk|;?Q!u9'Gf}!$UR~!#Nn$Kf1O6O:O7Q:;!#Xa$[fwfxO2g02NYS;B!s4%O6i2s3E!&~?%si2t3E!y~&t!&x3>2127i2u2NF!s2$u!s+$m!sJ-m!s+4`!s|$mQ!$'Y%r!$+&$!$3];y!$,Y%!$2o7z!sc%!$2W5{!s]/0Q8~Q!$0-,92!s^%!$/q'95!$,X%!s4%6!$-H,!s:'4!s:$S;C!s7'8!$/B,g02O;S;D!$-m+;C!#88&!$-m&9:!$0O%S!$-C$!#CV%;E!{U$!'aB&3]Q9<!t9&F!#AK&FQ1Sf3!$/A+g02O]!$-[>i2v1m!us$vi2w1!#n_$w!t`&;!$'i$v!s+$wQ9?Q1SQ9>!$8J$93!#},,@!$2/1!#}c,!'mf$Q9D!#~+:@!sG&@!sG&S;G!t$-D!#Vr$;H!$/q$;I!#~2,Q9XQ9@f>!#~,%;G!xN&;IQ1FQ9!#p|&1Q;Hg02P=Q;HQ!#mV$!#mF$!#j-/!#iw=9~Q:0Q!#ha?!&k,,!#5XS!#?GV!#w-$!%nx'Q9m!#x#E!&q|O4O6!$eWL65!$eW,!#Ap`J!%>W/!t,%7d!#>x$J!%?PG;JQ3KQ!$e|/!#yvIB012cS;K!x<-!ze&!|P%!{?$f!}P$1!uj%!{P+KQ1Nf!$@:%;L!{9%;L!$fJ2!#zX1!s+$cS;M!&oJ$!%f%-9hO2S;N!so&N!'R=$;Nf?fNO!'AM$!$g-z6!t@$H!}~%!$tG&QdQ!'rz+NQ9q!u`&OO2S;PO2S;QQ1!$t^1g02RkS;RQ1?g02SRS;S!#D9&g02T2S;T!sr$!xN%S;U!$?l$!~a$VO2S;W!$u/0Q;!%Ck$!$hr,!t'$Q!s~,Q;T!$CK&!$Hr$!sj+!$uE0!s^6!t+$!s_+S;XO!$uQ&!uV%YQ7sQ;OQ7tQ;O!#z5/B!%QI4D!%QI4x!#z//GO2S;ZO1S;[!#z/1x!#z/5;Z!{f%\!#z/ExO!#z/&x!#z/Ex!tA'!#z/'x!#z/%;[!#z/,!t}$]!#z/K;ZQ;]!sy&;]!#xT'!s=$!#z/&hO4Q;\Q2\fy!#z+-yO!%Q=D:2!%P~1!s7$!#Rr%3Q:!%j@-:!%j@/:!%j@?Tf}O2S;^O2S;_O2S;`Q!#C#>KQ!}o7!sq%Zp!$P;$S;aO2S;b!}~&b!}~&bf@fO!}~~!$r-6!{Z8Y!$07$;!&9u&;X!%[k%!s]6!$Nk$}O2Q!sU8;Q!s5&5GQ1?!~^%TRS;dg02U:S;eg02UfS;fQ1}O1S;gQ;fQ;PO1O3O3S;hg02VNQ1}!|~$!u2+;hQ;X!$s:8M!#eG/!s+5!$S^&f!$nr&Q:NQ:H!#m+/E!#is0F!uL$8oO4O4S;i!#jY+dO2S;j!t31!#m9$VO4S;k!#m<,B!tD&rO2Q8nO!$Wb[sftO!$Wb8:Q!#m7<LO2fu!s^&8kO!$WG5:>Q:?Q:<!#w5-cO2S;l!sG'L!t,0;UO2S;mO2Q8L!#oZ%;n!#JR$PQ8bp+01O!#hv%N!$gq>;!s21!%7|975O1S;o!$R$3;p!s95q!$ge%;q!#5u$rg02WUQ;e!$uQ&!$ul,!sf$!$g`06O1!sF-o!sF'^O4S;s!%JY5;iQ!xq+!x`7Q;W!xa2!vF,!wp&!$uk,!$fb+O2S;t!ve8!$fN1;rO2S;uO!$fN1bO2Q;u!$fN2;r!$fN@!uY$O4O2S;vO!$fN,!s^$;v!$uhV!$`E'p!}#';lQ:L!}#0!#st1H!zg$:<O4S;wO4S;xQ:b!t%1!|u%HO4S;y!w;-QQ5D!{H$S;z!|q[t!|9+!|q4E!|q=MO2fvO2S;{O2S;|!#37,!%Tl3:TQ:N!#3&%~!yT,!yH+!#B/+H!#A;$<!%6d$!y['S<1!yX%QQ!y9%P!y9&O!$ua6!#6v%Q;dQ;eQ!#6_%m!#6_$Q;W!$ur-:g02XAQ;W!&X0$<2Q!#CD2Q8|Q8|!#9+7<!#BA+S<3!#O\%!$Vw$<4!#C:18|Q;V!#Nz$<5!#CE28|f0!s`&Q!s`+!#C008|Q<5!t++6!#Bs+WO2S<7Q90Q;VO1!#;218|Q<7!t$+6!#:r2!sE&!#:o$s!xq&!sM/<!s5'5Fg02YGS<8!vJ&3S<9g02Z3!vZ'!tH+<9Q<6!#:H8N!y'0!{J/!{92!y+/<3O2S<:!#7n'S<;!{L%!y&D!%-TB;!#733!s513!$b[%S<!%-74<=!s95>!#7-%<>O2O3S<?Q8?Q<8!#6i,vO1S<!%-E,!sl$!%,z,!#7O,<!%-`31<O1S<!sI'<A!$77$S<B!%Z};!s+/!#4C&Q<4!#4D5;wO4Q:bQ<;O4S<C!v}'S<D!w$%!#7^2!#7a$_O1S<E!uy+2S<F!}S:!#7f/<?O2S<G!#7f1;tO2Q<G!#7f2<?!#7f@<!%-P'<H!#7f-!s^$<H!#7fWn!%+L&Q;j!$+U$!#7_+!$2,09J!#7_$VO4S<I!$0?$!sw0!#7\$L!$/f/!#6R0!#3`61NQ9J!#5`%J!#3k,!$5N$!#6e%<L!#8<Xufv!#8<:>!#8<<NO2fwO2S<MO2!$/<+<!%Z%3:G!yn$HO4S<O!~?,!~33!vV%!~0%O!$5A%RQ!yV%Q!yV&P!#8'6FQ<8Q<:Q1sO3Q<4!#7s&!#3p3!zx'!zQ:!~z=2!#3-0!s8/!s%'2iO1S<PO1S<Q!~e5R!s95S!~x'S!~x%T!%S];!sd$!~U,!&pE-!t:$!%S]/!yE$!&oy%!#sb'3S<UO4S<V!~u0!~2%!s2%!#=6-!#<}@;{!t#-2S<!#C_-O4S<X!~|9;Q!~t,S<YO2S<Z!~wHTO2S<[!~w2<FO2Q<[!~w4T!~wBV!~w+\!~w0TO1Q<\!~wZ!v?/!#>X$<K!#>80!&fe'!#3B,!~y'<LO4S<^!wQ,!|N/!|=%!#CL$!{w+Z!{wF4[Q;|!%S_+<UO3O3S<_Q<W!%S_%<!&z0-!#>v$|O2!xJ/!sR$MQ;|Q4_!sh$Q5!xm26!|w;!xs&!xQ:!%5dB!|n2!#=<1;Q!%]X'<`!|f3!s$3S<a!|v'!%\P$<bQ8Sg02[;!|]&!#<j/`!#<O0K!sA&!%]4$Q4UQ!%5J$!~]3!+VO/S<c!%5c%<c!tA%dO4S<e!}2&!v:'!%0G%Yg02[mS<f!wm$4!wZ'KO2S<gO3O1S<h!|[6!v3%52!tG1iO2S<jQ8^!%5&1<k!|yHbO2S<l!|y3ZO2Q<l!|y4b!|yBe!|y+m!|y0bO1Q<mO3dQ!%4}7!{pA!#9/71NQ<M!zw/!#9<4!#x{$!|B=!%4v'YQ!wP'g02\ZO3O1!%4o%<Z!%50+<d!%50,<Z!%506<kQ8gQ<hQ<YQ<iQ8]!%5'%<!&3J&<iO2Q8h!%4x&<hQ3]Q!%4n-!tW&]Q!xv%!%4n3!sF%!#3}-!#>u69W!#>j'!#4B-!s{/!$S4T!$R{&!tLD:!#i/,<n!#5k0!#\i+=Q!$S7&:CO4Q!$Qs'!$QQ-!$I01<!%-~$!$Q-O!#A&1xfy!#A&3!$P70:R!$L&+!$Nr5K!z22!$Nc2!%3R&!}H6p+!$N|9i2x2K!'rC$x!%3S-!x[JS!x[?S<p!%1Z%VQ!#ju%K!#8I%<gO2S<qO3S<rdS<sQ<r!#Q[%<!&db$!tV&g02]?S<t!%3e/!t^=!$mL-9[!$m=&!tq0S<u!tt$S<v!y,%w!%44%<x!%441K!%440!tS+!y_$1K!s[%y!%44-<w!u2/Q<tf0!sO+z!%44/Q<vQ7sQ<vg02]\Q!tb$!#o//I!#o/4K!#o/3p+01!'v`%;_O1S<{!#o#0!sF'!yM+Q;`O3S<|!#nzD!sa'3o!sn,!#o$B!sM$!tE-!#o-&!se'2O<Q<{!#o1+;^O2S<}!#o1L_Q<}!#4|&!z+$!#o1$_Q<}!#o1&oO4Q<|Q2\p+01!'v<-!s6&!&ANI;aO2S<~!#oB1<!%;o+!#np$<~O2S=0Q<~!#oM,<~!#oM-=0!#oM>[p!'6q$S=!#A8$!#oJ0g02^gQ!$ua4^p!'2N$S=2O2S=3!#Nd$=4!$'v%!uh$=4!s1+!s<-!|22!su%`p!'25$S=5O2S=6!|D/!#{u-!$8o0!$|&2!${E$!$&?+!$#W\!${/$rO2S=7!$#LG=7!$#L1!$#H:!#~`,rO2!xD$r!#~V%f!%0A$!#r`;i2y!+@G%!$5X$y!s+$!#rqZ3O2S=8!#3e1<v!#34&=9!#3]$!%=M-<t!#5OI:1!#5O7!ui&KO2S=:O1S=;!%=r-!t+L;^!t+D<!%>?4=!%=D$S==!uG,=<O1S=>!$6u-99Q=:!$6K%=!$O_$!$6K,<t!%>:%=?!$7`%!+9h$Ff2f1O3S=@!,-#'=A!sC,1f0O3S=BO1!sn,!%>P$=C!td&D!tN&=D!s],3f2O3S=E!sz'g02_X!%>[Q=A!%>[4!w&F!}M%Uf!w#$!w3;S=!+LA&S=G!u,+Q!s<$O3S=HO!%#t6V!#73$2O2S=IO1S=!%;V+!%?0BW!#6A$2S=!xT$LO1S=M!%?6;;NO1S=N!#Cw6[!#CwEG!#CwI1NQ;b!vA1S=O!#?s-O!$p]12!yX$!$j},:P!$ij$=QO!$pS?j!$jm&=R!tk0;!'9n%!sW';l!sM&SO!%S7-2!ti$T!t,1!$p60:b!s`&UO!&G56:S!sE&V!tN0=O!tN$:@!#Eq[p!$Lq&CO!#_{8!tQ,!#br$S=W!#Et2!#`4+Z!$vc$DO2S=X!ti%OO!%Sd>!w$+k!w$+Y!s;,oO2S=Z!v}-!$t8%=[!v{/!~,$\!t}4=!sR&]!t}3=X!#Gs2J!#Gs-^Q<jp+01]!#GZ%!+G-4!%Fk7;bO1S=^Q9IO3g02`!$v],=!tp$_f1fA!$R]$R!}g%g02aJS=`Q=_O1f1O3Q;@O2!sE+Q=`!}>3\p!'GH$S=aO2S=bO1f2O3Q1RQ5sQ1Sf2!+>j5!uJ%!},EO!},M!td2]p!'MY$S=cO2S=d!}J3e!#NK/=f!}M43O2S=gQ=W!}<Am!y:+h!{l1dO2S=iO2Q=Q!}-15O2S=!$+^6=V!|u/!z2'!sv'eO2S=kO2Q=[!y-%S=l!|jZE!wx+m!|mA!u\+l!u\+!%]W=]!|w%!w;$!|4$pO2S=qQ=UO4S=r!}$GnO2S=!%uP$S=tQ=TQ=]!vZ/4O2S=!tu'!#5N11NQ=!&YO,O2S=vO2Q!#5M$S=w!|Z'a!|Z&`!|Z&_!|Z/f0!{N,=3O1!+]\$!&&%&5O2Q1Sf5!{8'!%:;6=!sK$!$\t,!%:;'p!']0'O2S=xO!%125!|Z$[O4S=y!%:A'}!$^;%=6!$^;/=5!#38/3S=z!$]L+=5!#N|/W!#N|4Y!#N|7NO!%Jz3bp!$2Y$S={O2S=|O1S=}!#O>4N!$?B5=|O2S=~O3S>0!#OIHN!#OI-N!#OIH!tP/!#OI-N!#OI%=!'3$,!u:$>1!#OIK=|Q>!s|'>!%Zb%1F!s=%!#OI&}O4Q>0!#OI%O!#OI1O!#OIK!w4%hp!$id%2S>2!#OU1!s7$!#OU->!sM$3Q>!$?|->!$?|/>!$?|?ip!$kA$S>!'mu%!$c3JYp+01op!{7'Rp+01f!$c6~!$c6+!|n%S!{f$!%:|6=z!|y&!'f~$!uN%!|v3!$}c$!%;&6!#9=1ap!%&0%>5O2S>!}91>!}90S>7O3Q!~6%!%;D=!%#;$O4!%;A-YQ>7Q1[Q=xf7!sq%8g02bWQ>6Q>7!s=$f6O5!u]+>8Q=y!+QQ$!~B+Y!~B5[!~B8P!~B5dp!'^r%>9O2S>:O1S>;!~B5P!~B6>:O2O3S><!~?IP!~?/P!~?IP!tM-!~?/!%}G$<Q>;!~?,!u7%=!~?L>:Q>=!~?'=!|E,:Q>=!~?&p+01@O4Q><!~B&Q!~B2Q!~BRjp!$uf%2S>>!~B3>!~B3>O2S>?Q>>!~B/>!~B0?!~B?kp!&jQ$O2S>@O2S>A!~E?1!$u-F!&qBD3w!s/'QQ3{!'Np$XQ6m!#Y5'!$t\J!t_-!zJ'3}!$X^$!zH+S>BO2Q1NQ6>!}F-!'6m5!#ol$[p+021p!'6m~!'6m5p!%;g%>C!w^&L!#3B-!sN%Q>Cp!&jb%!u>-!#fK%!sp0cO2S>D!sp&!#rZ,S>E!#7m$!#H:1e!#H:D!#MY1!#H:H!|}%F!#H'1>G!#RO?:!#QT-=P!#EU'!#H33=u!s`-!tf&>!$M^$=h!#G{0<O!&nR1!#R$0=Z!#E&$>H!#R$7=T!t76!&;Q$=Y!#H<%>I!#H<YL!wj$O!#R$A=g!tQ5!xa0dO2S>Jp!#7O$!ti%nO4S>!&;:>=j!wA29O2Q=tO4S>L!s;,;O2S>M!sb4\!vQ&NQ7XQ=R!#QE-h!#Gi%g!#Gi%f!#QE0!'82&1F!uy/KO2S>O!z[A!w'5!%Fa$!u\1>LQ!t~+>N!vQ3>J!{~&N!{~/P!vS'!u?S!sp%>EQ>Of!#rP&!#Q9Hc!xg&S>QO2S>R!|43SO2S>T!z,'RO2!u:-D!sb+U!s>+!}I%>!%o=$S>V!#u4&!#>D-ZO4S>W!#>G2\O4S>X!#>J5Q!#>J4ep!'|}%>YO2S>ZO1S>[!#>J4Q!#>J6ZO2S>\O3S>]!#>MHQ!#>M-Q!#>MHQ!tP-!#>M-Q!#>M&!$b<,!u:%^!#>MLZQ>^!#>M&^!#<P+ZQ>^!#>M,AO4S>_Q>]!#>P%R!#>P1R!z2%`!#>SA!#<~$a!#>?0@!tD,AQ>@!#>4-@!#>4/A!#>4'S>b!#>75lp!&}E$!sH%cQ1!%&<q!'2vFN!%kS3!s[F!$qW'{O3S>d!#pT&!&WvF!'0]+0O2!s5-Q1Nf!zn-S>e!%4U0!#>X$!x:$U!%'Y~Q!}R%!}B%!yX3!yF>>aQ>bQ!x3E!#CAC!%9ID!#CcEN!s/'P!#Cc%S>f!'8U/S>g!%9IN!u1,!'gr%Nf1Q>BO!&/1,!#CS6!#QB%\p+022p+01M!%9D~!#:o%>V!ty$PQ1Ff0f:!$%y'4!$&l%>TO2Q90Q>SO1O6Q;>p!#;F'!xk~!%1I-[!sy%!{+~!{+~!u?/!$C-$!%3e~O4!uA~!uA'fHfB!#3Z~!#3Z~!#3Z%!&#>7!'vW$!%~d&!#P+R!+tK%>f!#OyM!t]'!#Op-!#?i'1Nf0Q>eO2S>h!#Oc0!#8'+22!wO~!#OY,>Q!tg0p+01cQ>EO2S>i!#O7->!,u7,!uP'!,1T/!#:e$[!#Gm%!#OT$O2!,o0&!#\I2!%\m$!#\I'!'_@$p+01dQ>P!&6Y$!tx$`!vg'!,2,2p!%^[$!s-$R!#QV-!,~<+2!#x+$1!%GE/c!,2J6p!%lY$Q!%Y9$g!#jR%p+01Jf9f8!,1y%!#F;-d!#]Y4f!#]Y7[!#F54op!&c-%>jO2S>kO1S>l!#F54[!#F56k!#]Y$m!#F2H[!#F2-[!#F2H[!tM-!#F2-[!#F2&l!#F2,!u7$n!#F2LkQ>n!#F2&n!#DN+kQ>n!#F2,KO4Q>m!~y&\!#F/1\O!#]YO25p!%oB$O2S>o!#]Y2oO!#]Y1oO2S>pQ>o!#FK-o!#FK/p!#]Y=26p!%o4$O!#hrA1F!s%-!#4b1!'SEE!$808>g!#5%AQQ3KQ!'ST'S>q!%9]bw!'SY0>q!%TOP!s+$!'Q&1!w9%h!+&|$S!&JB$!wQ+!'QE$!%B}$4O2!#BQ<!s+$!'PI%Hp+01fp+02<fC!%,E~f3f2f1f0O:i2z3H!%IG%zi2{2H!ub%{i2|3Hc'!s3$|i2}3H!%Iz%}i2~3Hk!s@%~!s+$!|M%!sE%!$Qr$!#6'$4g02d!,=h%p!$U;$!#3g&>iO2S>rO1S>s!#3X'!#r='!{K'rO2S>tO3!#3KA!t&&!sd,=!st0O2Q>sQ>t!~ZKrQ>r!~Z'rO2O<O<!#>NZ!#hw4k!s-&!%Xu02S>u!~Q3u!~Q3uO2S>vQ>u!~Q/u!~Q0v!#i+>l!s-&V!tI1!~^&!tx4mp!'T=$O2S>w!tk3w!tk3wO2S>xQ>w!tk/w!tk0x!tk?np!'H~$!#4>A!%C1$!,4Q51!,>794KO2S>y!s:'!,jX04JO2S>zO3!,>N,1!,ja$S>{!+:o$!s|3!sh'>y!s]+>z!sC'7!sf$S>|!+;W+!sf2!sR,u!+;~/!u39LO2Q>{!+<J3!s$%Q!,@4=!s+%vf6!&Dn,!s2/2Q3?!,@/4!s+%!&Eb%6!'1M%6O2!sc26!sP5=!#a6$!,@9q!,>TJ2!#W$%}Q3X!,@L&!sB$2!z|$~Q!,ky/vO2S?0!s4'6O2S?1O3S?2O3S?!$J?-!#9_U?3Q3!,jp,!%N+:9O6!,@?G!vMQ!t:9:!%O@CP!vU,!vJ+?0!s/'1!#W7%O3S?4!v<b4!v<2!teF!,CgN!+Bo-!#_GU>dQ3XQ>}!#_G3!srV?2Q3KQ>~!#`;PN!ui$!'kt&!%qf$!'j<V!s+$bi304__x6pB013!#;-$!%RS%i314__p3!s@$1!#6S?e!,C_-5!,D,$3cO2S?5!#89,?5Q1KO2!$&I$!s[&9!s[&2Q2;f3Q1Nf4Q40O2O2S?6!sb/6!#8u,f2!$Kb$?!sp%5s!#94%1Nf3!#:V+f8O3Q1SQ1Nf7f8O2f6!sf+5f6O!&Ob2!s+5!#Bd7!s+$bpB1!vL$!%T`+!s8$1f0!#;C%!#Gm-4!#:]%^!#<B33d!sU7!sR$!sH%f5p!$ZF%24Q2Of7!#@@%`O1f6f8f=f>!#@O$>!xZ$!#D7$!#D14yi323z!,pl$32i333H!s3&!#|x$!#Ze[O?!#S%%Kp!#|/%;B!s5/O6Q1NQ>!#@W,!#Rk+!s+$!%g,&343Hb'!z%$4i353Hfw!s3$5!$S0$!$S-'101!&cK+!%g7'ni362!se&6!&Ri>9!zS$8O!&R]-!,d[0p+01Z!$F`ET!#}LL;N!#t01?9!#}>6=ZQ!$No$!tJ'!#~X1;N!sR$!$Ls%!$Kk2!$E`$[!$E`/!$Kt0?9!sf%!$Kg%!#|DYAp!&_@$!u-+!#|D-!$P`1!#|6/Y!#W&$CO2S?:!tX%@O!$O55=RQ=sQ=SO4Q!$Sd'=!$v73?:!|[1Q:G!#yV-]!#yV%\!#yV%!,hO/Q9P!#37%8|Q=`Q;NO1!$\f'3S?;!yT/=^!yA,!$\y+!sD+N!y_-!sz0b!sz/!$[@'d_S?<Q;Nf?!%ho%?;!#Z$/Q!#Z$4S!#Z$7H!#Z$-=aO2S?=O1S?>!#Yq4H!#Yq5?!'DQ$??!#YqHHO!#Yq,H!#YqHH!tM-!#N'-H!#Yq%?>!$Ce,!u7$@!#YqK?=Q?@!s|&?!#w_+!s=$!$Ce&wO4Q??!#NA%I!#Yn1I!#YnE=|!#L?1!s7$!t8%=~Q=|!#:=,=|!#L4-=~!#L48>QO!#L$CQ!#Kt>7Q38!,bgO!#gW&4!&gI8f4Q3>!s,%!sb5?!s\0!s2:O!&h1f<PO2!#CN/S?A!#B7Ag02f0!t#8?AO6!#Bt_!#FQ+!#Is$lO2O3!#\Z/!t,,[!#BY]!-1?3!#@&$!$Io$Q3~Q9O!#3w&SQ3cf2O2S?Bf7!#@:Q!&iB+!$[I->4!,Uz$r!#7<$Sp+01iQ2Of?fCp+01DO8!u9$!#\Iw!s+$nO!&h311!&h3&1!&h32!s+$x!s+$`!s2-x!s>1012xQ!$k`%p!$lG$!$~O:<x!%~W1!$}:-<y!%~W-!$|z-<z!%~W0<vQ!$q3,=9!%~W1=;!%~W-=<!%~W4=!%}m$S?!%~W&=>!$oZ-;D!$o,+?!%~R3=?!$q/$=!&-c%S?DQ=B!sC'C!t$&!&I@%Q?EQ=E!#9~'fT!$n@C!'vY$!%~6&?D!yc$!%~6&=GQ=H!u`&!#;:'=I!#;:-Q!#;m-M!#<3?J!sD,S?F!sz1L!#<64Q?<Q=If<O!$6A0M!#<&4O!#<&7D!#<&$9dO1S?G!#;w4D!#;w/9fO3S?H!#;oHD!#;o-D!#;oHD!tE-!#;o-D!#;o&G!%q+,cO2S?I!#;oK9dQ?I!#;o&I!#:?'!s=$!#;o&sO4Q?H!#;o%E!#;o1E!#n_K=2O2S?J!#;z1!s7$!tC%!#?`%JO2S?!s-$!#OD,J!#<,-?K!#<,89oO2S?LO2S?!#ZW$!#nME!#<0'>|!#;}G!#]D%4!s65?O4!#^K,!#<B$!sJ3!#]xJ!#U6E!#;Q+N!#:le!#:i$49O2Q?0!#:l$!#:|%<!&'+'!t5+?N!+AcdP!zM$!~g%?BQ?7!#:NF!#~o$Op+01eQ2!#:R4Y!#:R'f?p!+j$~!$,z%?F!$gP8!zi$!$gP:!+0~&S?OO!#~j5Sp+01RO4S?!+X6&Eft!$gP&L!$gP0!%<W03S?Q!$gP,K!#5S/N!#5S4P!#5S7E!#5S%iO1S?R!#5S4E!#5S0jO3S?S!#5SHE!#5S-E!#5SHE!tE-!#5S-E!#5S&R!#5S,hO2S?T!#5SLiQ?T!#5S&T!#5S+iQ?T!#5S&tO4Q?S!#5S%F!#5S1F!#5SE?L!#5H2L!#4w+MQ?L!#5=-L!#5=/M!#5=8=5!#JDA!$fR1Pp!#x`%!z9%Ip+01]!$fR~!$fR,!uD$S!zh$!$fR6?Q!{{&@!%,Z%!{u4Rp+01Q!$fO6?8!&OZ0c!{s/S?UO3S?VQ!|s%!$f5=Tp!&b,$S?W!$f8-!&xJ/?OQ?VO4S?XQ:8Q?8Q?UQ?O!&zN/?XQ?P!&zNFp!%%:&AO!&zT&;N!u@1h!~53YO4Q?W!&zT2?Y!u1%!&zT@p!'$<&BO2S?Z!tA'b!tA0;a!tA1!&zZ6U!vL$!&zZ/?Z!s?$!#3'+!t<$!'fh$!#JV$V!sB&!t]&!#4u%!tK1=!tK2!s^'!$Vg-!'1Y%2S?[!s;$!#_v0_!$^DES!#_vI!%@+%!y[%\!#_n7uQ=R!#_n/t!t&0=!}i%=]O!$]`/6!$]`7!%#m$!#_x'!$|t0?\!sp%U!#_x8!&xt-!%$41!#_@/^!wR%HO2S?]!sx%Q!#_@6>HQ=g!%$<$!%$V'!%$<11NQ?]!#_@1!%$F&!#_@$b!&k}%a!#_@%`!$Yp4S?^!&w&+XQ?^Q!&v}1!%+p,!%%BTp!+HB%?!&}9&O4S?`Q4uQ=rO4S?aQ4yQ=wO4S?bO4S?c!t|%!u+%!$~z5S?!,pO%p+025!&sh524p+023!&sh'22Q=i!vN+p,1AQ=cO2S?eO2S?fQ=kQ=vQ=f!&sj+np!$%a&lp!$lH&jp+01iQ?_p!$y4&!&tw$p!$Zi&dp!$\y&b!&sj$a!&p&%!u:8gQ!&se-!uk:O6!w??!vc%!zg2?fO2S?h!%+:$?iO4S?j!w#,kO4S?l!tk8!&se;!&sY$!tp5!&sY$!st5!&sY$!vE$_!&lh&r!si6!&sM$!sf2!&sM1!&sA$!s_,O3!sZ1!#4K$`!tI%!&mQ$!&s5$!sY&O2!sV-O!&s50!&s%$?cO1!sJ%!#6T$a!t%%!sI&!&ru&?cQ?lQ:w!&o[%!&rW'!w[$O3S?mQ?mQ?bQ?kQ2=Q:zQ?m!&p14?!&rK/!w^$O3Q=wQ=w!&p12?!&r?+?jO!&r?0:|Q!&r'$?aQ?jQ!&qo4!y/$O3S?nQ?nQ=rQ?i!td${Q?n!td5=nQ=q!td+=nQ?hO3Q=UQ=U!td3=nO2S?oQ?oQ=qQ?h!s|$|Q?o!&qo-!&qg$=pQ?fQ!&qS4=oQ?eQ;4!#G3/TO4S?p!#G62VO4S?q!#G95K!#G9$?LO1S?r!#G94K!#G9/?MO3S?s!#G9HK!#G9-K!#G9HK!tE-!#G9-K!#G9&r!#G9,oO2S?t!#G9K?LQ?!+uf&?t!#Ea+LQ?t!#G9&zO4S?uQ?s!#G<%L!#G<1LO1O2S?v!$dSBZO2S?w!$7y0Z!tA+>\Q>Z!$7n-Z!#GB->\!#GB'S?x!$7q5fp+01!$m2%S?yQ!#GT=!&vI,Vp+01l!$y9~!$y9,!zY$O3S?zeQ?z!&vI0=U!&v$'!&v>,=w!&v>4aO2O8Q!&v30`!s:%!&v$/_!s:%!&up+?dQ?gO3efyQ=cQ=d!#:6+!|%%!{q%!xW3!xE>?wQ?xQ!w2A;:Q!&s3,!w5&!'@b$!w6~!&s63=d!#EX0c!#H@2{!#Tn/!#G'+X!&s68?{p+01W!&s60=c!&s6-=c!vv~!#OX1!vv-p!#Y#&c!#OX~!#OX,c!#OX%c!&s<5=d!&s<,?[Q;=!$dv%!,w&%!z7~!$b],U!sy%!$[w~!u?~!u?-Tp!$|l$!u?}!#II$X!&q]'?[f1O6Q=m!$1=%!%JO&O!-i}$s!s+$!&qJC!s+$!&qD$!#qkGn0112A01!%y8$!sz+xi372b0pB2137ODODODi383sfE!s9$8OD!s-%!sS$mi392Hc!s8$9!s8%!tI-!&rg;!tI:m!tC'Q7nf`O6!t9'ODQ1QQ1BQ7>O2g02g4Q7=Q!,T>07<Q!+Vk$!+V[$!+SV/!+SG=7|Q7}Q!+R4@!,O9,wp+01Nfhf!#_+$!~[~!~[-7<!~[%7<!,O9+!$7J$!#T^0@Q7AO4eODi3:3sfA!v[$:!s+$8i3;2R!vm%;!t-$`i3<2RG!s8$<!s>%OD!-0{/yQ1hQ!-&r8O7O4ei3=2L!uY$3=i3>3LZB!s3$>i3?4SSP2pB013?i3@4SSP1!s4$@!$8f>0!td$A3VAA!sS$A!sSEB2BY!sR$B!sREC2ST!sR$C!sR+1!sR;D4FRhi!sT$D!sTEE2WM!sR$E!sREF2MU!sR$F!sREG2MI!sR$G!sR=i3H3FI'!w@$Hi3I3Hlt!s3$!s`$!-vMxi3J2IH!th$J!s8$Df1fBfAf@f?fWfVfU!$i$+f4f2f0OC!z3$!$^6$D!tb-^p!thFi3K2Hp!t>$Ki3L2F!v4%L!st$!/Df$_!s+$rp!u$:!s+$[i3M1Q!sa$!#pQ$vi3N2fc!s8$Ni3O2Ft!s2$Oi3P3x3!zq%Pi3Q3x!$H2$3Qi3R3x!tr%3Ri3S3x!u,%3Si3T3x!u@%3Ti3U3x!uY%3Ui3V3x!wP%3Vi3W3x!$_'$3Wi3X3x!$_>$3Xi3Y3x!$_Q$3Yi3Z3x!$_d$3Zi3[3x1!tC%[i3\3x1!tC%\!u=$!wz0i3]3x1!s_%]i3^2x!ta%^i3_2!$JN%_i3`2!/:-$3`g02hV!-c;<!/vs~!/vs~OUeo").
Qed.
End PrintfCore.
End CANSEC1.
