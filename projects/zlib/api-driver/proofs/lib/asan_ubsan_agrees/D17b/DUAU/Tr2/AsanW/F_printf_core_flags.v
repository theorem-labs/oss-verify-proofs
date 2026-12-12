(*                      (               VSN helper, owner          ;                   ;                         ): D17b/DUAU/Tr2/AsanW/F_printf_core_flags.v =
   relabel_au r14 (                 , TOOLS         ) of the PLACED DUA r2 text                                          md5
                                    (byte-equal to          's own r14 relabel below this header): paths D17b.DUA.Tr2 -> D17b.DUAU.Tr2,
   AddrA -> AddrAU by name; no hand fix. REVIEW decisions: REVIEW-GOT: AddrAU.a_printf_core_2 / _3 are .rodata tables, not .got slots (the same objects as AddrA's, same comments): _3 (the "-+   0X0x" prefix) is byte-equal on both pins; _2 (the conversion jump table) is shifted by +0x774 in all its entries, the shift of JT1 in the AU F_printf_core_common, so the jump targets are unchanged; this text states no table entry as a literal. d_ word sweep (                        , both
   pins): no DIFFERENT word. The walks are kernel-checked against the AU image by the cold build. The DUA text's own
   header follows. *)
(*                     (                      ): r2 port of         D17b/AsanW/F_printf_core_flags.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows:             's substitution map (                                 FILE window, buffer floor, printf prefix, static split, the guard's .got slot and the guard, by AddrA name or addr! sum), the AddrEval import (for addr!), the guard's .got-slot match pattern matched by its contents (                     addr! is not allowed in a pattern); otherwise statements and proofs as 11-15. *)
(* reloc14 1e24d5a50e7f99e60a7adf440260ae7b *)
(* lift pass 2 (Proof using / clear lists) by mmap-port                      *)
(* lifted to the three-region sink over PrintfL by mmap-port                     *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit Stdio_kitI F_syscalls StdioFiles MonadF MonadF2 RtCells Strnlen_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_pop_argL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Pf Require Import Printf_zfacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_printf_iface F_printf_iface3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_F_printf_core_flags () := KReplay.lz_vm "#$[WI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!tA:?!s<2>!tQ$!sE+=machine_state00I!v@=Z!sD/!tU24list00C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr25AsanWDF_printf_core_common7ctx_all!tX=uni!tX~!tX,4finvC56Stdlib6ZArith6BinInt1Z2le!z'>Z01!sD@2!s~<3addC9!uR[Spec6Prelim7zlength!vg25Logic2eq00C!|^@;bv_unsigned!sj83and00!v?>t!x2=prod00C:!u^Z6C!yB%P!w{$L<!s-%_model;parse_flags!y;~!y;&3sfx!x:=lorK!uzA1C!vy8notK!}AA1!y;h4znth!wMx8flag_bi!u>=!#50&2!u@]LibA5ExecF4evtF!x]p4AImg5asegs!to\3Lib6MState2MS!sm`5Frame3mkR!}mA7Z_to_bv!#4,?3!tY`8PropExec7seg_rom!{g<6to_nat!|/=sub!#3';3nat!#=h-!#4m1!|H3!s_,7nat_indK!t$@!}096eq_ind!#;-~!#;-%sfx_nilC4!v:&9micromega;ZifyClasses7rew_iff!w%=of!w%$!|t<!#8T$!wI=max!tRB5mkrel!vM87iff_sy!xp44Znat5Nat2Z7inj!u8$!t3Dapp!sK68ZifyInst@!u`%_!yj%_eq!tC>9is_nonneg!uo<8max_spec!#;g8or!#:z=>pow_po!t2D3pow!t,84True!t/>:pow!t'&!#8VA2I!vQ5:ZM!w%,!t#$!{%$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol!#B:-!~872!u]N1!sR66VarMap1t03!sD@!sbA!w_7!sD,!wQ75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!t<<4kind!u@8!t\36!sJF5!sJF4K!uLL1!xw>5PExpr!sI8!st13Op2!tg8!sp24!sIE2!sIE3!}e=unit!t~K!sMJ3!w6F3!y1<8B!sJ&!sH6!|>-CZ!sT$Checker_sound!#IP<bool!#=L3!sF31!t@A=!t@0!sR6!|V&4find!#:68f_equa!#:S89False_ind!#98=8inj_succ!#Aa_3Mem7mem_inv!#D,e5munch!#@'~!#@'$1W!t{gwmono!so`4Step8rw_cell!#O4~!#O4%8hi!t9&!#Hyestk!yRd8bytes_at!sp\!#Nb%<F_fmt_fp_lib2zb!vjp9F_pop_arg7va_area!t,p:F_syscalls7got_sspI!wf`Cells4cell00K!spk1!uj{9ssp_guar!#K\~!#K\%9zb_!#JO%!zy`Arr;u64s!ssk4u64s!#7s13Nat3mul!#V=aStepF<sf_evtF_stepK!#h6C1!#T2@D!#T2%_obligation_1K!#gY?5Instr5instr08!sRHaluop0!s~B!#hY&4tree02!sSO1!#ZXC1C!#hbX:fetch_word!#>gA2!t0Z8is_ecallI!w<M0!#lCADecodeC:d!s-$_any!#Y<`!z7$ast8sf_congTK!ubY>!#lP&result!w\=!u>%3Sem5alu64!#o'H4sext!#A~78eq_trans!#\<h8alu_addi!#>qdD!#i/&_!}@'add!#Ss;7add_0_rK!#TX<1!#6y~!#6y$;z!#>&$read!#>vc2wa!#[8=u!#\dB6mkapp!#nc+5!sh$8PeanoNa!#6x+!#[<A!t7$!#tdXov!v#$_!v2$!#_t~!#_t%fmt_rng!{N<ind_r!{Ni6!zL$i!#99@9bv_!{%%!}\Jz!}\$!sy?:bv_extract!#gC=N!#7|L6BvBase@le!wm%_to_wor!z|e3zxb!skdAzext!ug'!to$!v=A6!#3+%!xRh9b_addsext!#8rh<sf_load_goal!x+,5Lists7ListDef6Forall!#p_h6acc_in!#B;f=rng_acc_litZ'!u4C!$%A,!sG90!#B$M6!sRHmsize!#vP]!wq0?sf_install!wy$I!#<|C4core!uMC!sO,1!~pI9bvmap_se!zAj7sf_ref!#H=gAeff_fp!{9%intro!usE3eff!#{<^!tL,;sf!zM$co!#Z3a!~M+4v_o!#8l`7ZBridgeBinr64!$&W'_lit!s~h6zr_lit!#cGD7!#KBM9!#;Wialu_or!~5N:!sRN5!sRG;branch_cond06!#vK;4negb!}5I6bv_ltu!}2i!#JA&1!#9Dl!ug&pc!$-<=tb!sC<4land!zXhA!{R/_!s}$!#Bc65proj!#g^+4Bool!s'$=negb_true!#{n@ltb_ge!$-j[2DU2Pf=!$-a%zfacts>!$-b&_rangeC5!#B4'!#B+%6IntDef!$7<%!uM76eq_sym!#xs75False00!v-=2!uEp7sp_test!#e>~!#e>%sfx_cons!u6pE!$7`,!t+$_none!#ACf7evtF_eqC3!#Dp$7tactics<!#m}%_helpI!#HwHtree!$:Y]!uo7;lor_bound17!$$~<lor!wE$!|R6>!|R$f!#o}$!|SCl!y7~!y7';land_M64_i!#H`i6v_sllw!#Iz@8bv_swrap!ux=shiftl!sF=modulo!#YyH32!#<[M3!szFlow32!vNjw!vN$!#<WM=!tGi5v_and!v7N:!tFi7alu!tHK!#>m/2!#>OLeqb!x4E2w!$26<3eqb!#<dg;zr_!|r$lit!#[S59SatDivModCZ_mod!$3R%!$4^B7eqb_neq!#54o9flag_som!#=Sp5flagw!#9w~ns!u+%!#_R@;!$=8%_rev!vVvnone!$+TE!#9-<6eqb_eq!#8B~!#8B$6u8!zL$!#`{~!#`{$S_FLAGS".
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
    rewrite ?u32s_length, ?u64s_length, ?length_app, ?repeat_length, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_printf_core_common.zb_length in *; cbn [length] in *; unfold zlength in *.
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
  Hypothesis HA : (A + zlength fmt <= (addr! (AddrAU.d__ZTVN11__sanitizer17SymbolizerProcessE + 0x30)))%Z.          (* [comment removed for export] *)
  (* [comment removed for export] *)
  Hypothesis SEP_F : ((AddrAU.d__ZN6__asanL17kSuppressionTypesE <= Fp /\ Fp + 232 <= AddrAU.d___asan_shadow_memory_dynamic_address) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((AddrAU.d___abort_lock <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis SEP_D : ((AddrAU.d___abort_lock <= D /\ D + DS <= lo) \/ (AP + 8 <= D /\ D + DS <= VA) \/ (AP + 8 <= D /\ VA + 8 * zlength slots <= D /\ D + DS <= 2^47))%Z.
  Hypothesis DS0 : (0 <= DS)%Z.
  Hypothesis KH : (KHIGH <= lo)%Z.
  Hypothesis RSK : (r_lo rstk <= lo /\ q <= r_hi rstk)%Z.
  Hypothesis RFM : inreg rfmt A (zlength fmt).
  Hypothesis RPF : inreg rpfx AddrAU.a_printf_core_3 9.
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
  Ltac len_norm := unfold zlength, zrepeat; rewrite ?repeat_length, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_printf_core_common.zb_length, ?length_map, ?length_firstn, ?length_skipn, ?length_app; cbn [length]; try rewrite !Z2Nat.id by lia.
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
    try (let LT := fresh "LZB" in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_printf_core_common.zb_length fmt) as LT;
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
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_printf_core_common.implAM_eq_ms; [ | tac ]; [ mseq | .. ].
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
        [ match goal with H : rw_cells _ _ _ [C8 (Z_to_bv 64 AddrAU.d___stack_chk_guard)] |- _ => exact H end
        | match goal with H : rw_cells _ _ AddrAU.d___stack_chk_guard _ |- _ => exact H end ]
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
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_printf_core_common.zb_length body) as LB; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_printf_core_common.zb_length prefix) as LP;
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
    ltac2:(KReplay.run1z (kr_t_F_printf_core_flags ()) [] "#/}/p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%[g002;Q!tS$2gS1;!tJ$!tB&<O1S1=Q1:O2S1>Q10Q11Q!tI%?O1S1@!sf%3LS1A!sD'!tq$BO1S1CO1pB1!ua$Dg003nS1Ep-0!s:%g0055S1FQ!s%,:Q1Fg005SS1GQ1FO1g0063p,2RBp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tOPg007]S1Hg008=S1Ip,2Fpp,1Bp,2BSp,1Dp,2DS!uA-!u7m!u,Pf9OLg009dS1Jg00:@S1Kf8O2S1LQ!s8%^S1M!y/$f8O2!s:%;<S1Nf:f9O2g00;YQ!vR%mtO2S1O!s;$<fS1P!xF%=@S1QQ19f7O2f8O3g00=jS1RQ1JQ1Kf:!sV$>ES1Sf:Q1MQ!{v4!s%48!zd%TO1!s$5S1UO2O2S1VQ1VQ1Pg00>aS1W!z$$!yu%O2S1Xg00?AS1Yg00@bS1Z!u7%Q1Nf>f=O2!tc$BHS1[f<f;!s6'eS1\!so-f9f8O4!uH$CES1]Q1P!sA,g00C^S1^!tA%3O1!{U-!s%%!ux%NfEfDO2f4O2Q1Sf4Q1OO2S1_O2!su/@Q!tq'f5O2S1`O3!sE$Ff5g00D>S1a!sE&6O2O3S1b!sE$A!|^'EHS1cf6!s2$FfS1d!te&S1e!tW'KfD!tQ%DQ!vb%g00GHS1fg00HQS1g!}C%fKg00IiS1hg00K0S1ifbg00L7S1jQ19Q1Np,1qg00L]S1k!x&4;!#30%lO1S1m!x$-2S1nO2S1o!~5,Q!sx&MQ!#4M%2!s/-!s28;Q!#6-$p!xy%q!y87!sA%rO2S1sfaf`!t4-q!tV%t!tG1!s%z!#6j%uO1S1v!te'wO1S1x!u,;!s$9S1y!u-%zf_!u0%!}x%{Q!wX-Af9!{~%|f7f6f5!uY-3!sd%}!s9-7O1S1~O2S20f[fZfYfXfWfV!t+&EO2S21fUfTfSfRfQfPfOOOfN!t>+!}}-;!xm4;!s;'!s//!sG/!v7%22O1S23O1S24!u`+25!u{<26!#3C6v!sL02O2S27fMQ1dQ1:O1S28fLg00M;S29Q1gO1O7O4!#:G$!s+;i202a5pB1120i212a4!s2$1i222a3!s2$2i232c'!s2$3i242k!s2%4g00NIS2:g00NiS2;Q1OQ1NfAf@O2O2!}S$OFS2<g00OeS2=Q2<f0!~g%2<f0Q2:Q!s[+BfA!s[%O3g00P?Q2<!#<B0!s%+J!xT'f6O2S2>!#3}%Lf7O2Q1O!#3o%FQ!#7L$5O2f6O3S2?!~w$LQ1Sf8!~p&S2@Q2@!sU$XQ1YQ!#65-P!#5}$Q1[!#8h$S2AO2Q!#6-0KfJO4O3!#5`;VfA!#5`&!#5V1QQ!#5I$bQ!#4_-U!#4_$U!tm&Q1fQ!#4U'\Q1hQ1ifsQ!#3Y0sfrfqQ1tQ1zfpQ1{Q!{x,}Q20flfkfjfifhfg!{U&VO2fffefdfcfbfaf`OOf_Q27f^Q28f]Q!yQL!yK%!yE%!y?%!y9%!y3%!xT&>!xT0R!#:'$O1O3!uT0T!uT&k!uT4jfi!uT&hf:f9f;!}L-!~g%SO2f>O2O2f8!uj&!uP+!#3G'=O2f^f]f\!~]'OOfW!sp,!|{0!#5',!}k%B!}'5CfVQ28fU!vK/i253Hkk!ut$5i262HK!s2$6i272PF!s2$7i282Hb!s2$8i293Hfl!s3$9i2:3Hw!vZ%:i2;3Hp!sq%;i2<2H!s2%<i2=3x1!}e%=i2>3x1!w;%>i2?3x1!wN%?i2@2!sr&@i2A1!t?%Ai2B2!t>&Bi2C1!s{%CS2Di2D2kkpB012D!},9!|v+K!|v,2?Q!|P>O!|P&!|G6JfI!|G@UfAO2S2E!|J8P!|J8T!|J%T!|J7[!yt&r!yt4qfp!yt&o!|J6!|H+ff!y^&UO2!|H/f_OOf^Q27f]Q28f\!|Jqg00P`S2F!|P0Q!|P,g00Q?S2G!v8'!wD0Rf>O2S2HO2!sE,!wl&f0Q1[!#DF$S2I!wc4NfMO4S2JO3i2E1l!y'$Ef2Q!#D&%g00Q[!t6&2Hg00SES2K!u$%Q!t{'g00SlS2Lg00TLS2M!#Gy-2NO1S2OQ2HO2S2PO1S2Q!#D,&Q1Kg00TlS2RQ1KQ2PO2O3S2Sg00UIS2T!#8d&PQ2<O1Q2L!s]%O1!tK$<g00Un!sp&2Lf1!sI$f0!#3u$PQ2<f1f0!vW$VK!s1$2O3i2F1y!u[$Fi2G1x!s1$GS2UQ2F!tR$=!tf%O2S2VQ2Q!t&$RQ1Kf0O2!sS'W!wg$Ff0!s7%Q2OO1S2X!uZ&Y!vT$VnS2Z!sd$!#:x&2:!sZ0LQ2Wg00WSS2[Q2PQ2Y!tK&2Y!#:s'!s=$O3eO<O<f0O4Q!v:$X@S2\Q!vw%]!{w%Q2OO2S2^Q2\Q2MQ1:!#M9&O2S2_O1S2`!sO'LQ!s7%aO2S2bg00XeS2c!sA$;Q2OQ2EO2S2dO2g00YGS2!}+%S!sG$d!th,R!s7'S2fQ2dO3O2!}U&2d!v^$!sO'fQ1KO3!~z%R!t5,1NfVfB!{C$2!#N%$YaS2g!#7@&!#A}%h!#FE0<O1S2i!#Aj&jO2S2k!tj'hO2S2l!u\'jO2!s?%g00ZIS2mQ2h!s<$S2nO2!}R/S2o!s['!si$pg00ZfS2qg00[BS2r!s`%f1O3pB0000i2H2Ha!x5$HS2sQ2pQ2q!si'!t'/!sF$tQ2gQ!u>&8O1S2uO2S2vQ!ty,u!ty'Q!tt&!sH$w!tt3x!t7&!t_&u!t_,!tY'y!tY1w!tY3zp-0Q!#8=+Fg00[fS2{g00\FS2|g00]2S2}g00]^S2~!sI%^GS3!s]$2FO2S31Q!s?'_0S3!x%&_Y!sx$k!#H]&33Q!sZ$g00`:S34Q34Q2F!w|$35O2S36O3S37Q!sf$Q!sT'!sL+2S38O3O3!}r$`YS39O2Q1^Q2|!~:%G!s0$g00aES3:!s`$!s+,g00acS3;!#55$4!s;+bAS3<Q1Ff4O2S3=f4Q!sJ&O4O4S3>f2!s7,f1Q!sR%3O2S3?O4g00b_S3@!#5j&c=S3Ag00caS3B!s;'dLS3CQ1HQ1Hg00dkS3Dg00eKS3EQ!sL&Q!sG'Q!sB%oS3F!sB:fSS3G!sB:g7S3H!uM%gbS3IQ!#4b&3Jg00hES3Kg00hlS3L!sL%iOS3M!sL$!uH$Ng00j2S3O!vT$!s?%2!x'+P!s9';!s9+QO3S3RO3S3S!v'$jUS3TO7Q!tp9Q!tk$!t#-2!}q%3UO1S3VO2S3Wg00k5S3XQ3SO4Q3TO7O7Q!v'9!t4BSg00k\S3YQ3J!sq&g00lCS3Z!s]7f6O6S3[!t>$1dQ1HO1Q3A!tFVJQ3XQ3W!tA&!sr,!s[@NQ3YQ3R!ui'8O8g00lg!sY,DO2S3\g00mIf0f2Q2=g00n;S3]g00n[S3^O2S3_Q1PQ!s9$o;f0f2O2Q3^O3dg00og!x|%f1O3O4S3`i2I4__ffpB212Ii2J8__varmap!s8$Ji2K5__wit!s5$Ki2L4__x1pB012Li2M4__x!#;A$Mi2N4__x3!s4$Ni2O4__x4!s4$Oi2P4__p!s^%P!#3q1Q!#9=/;f0Q1Nf1f2O2S3aO2S3b!#9#&f3Q3b!#9D,3b!{@$f4!#8w$!#>u%f4O3Q1Jf2Q1Nf3!~1%c!#600pB112L!s+$M!s+$N!s+$O!s+$Pf0!t=&5Q1KO3S3df5fHf\Q2Of6f9O7i2Q7__arith!v6$Qi2R7__sat33!s7$Ri2S!s7&4!s7$Si2T!s7&5!s7$Ti2U!s7&6!s7$Ui2V3z32!s3$Vi2W3H!s3&Wi2X5cstr0!s5$Xi2Y4cstr!s4$Yi2Z4Hkk!sB%ZQ1JQ1!#B/$eO3O6!#Cp'!#C:&Q1[f=f<!vO%!#Cs/MfL!#a%$10FS3e!s]$!#D]&XQ!#bF/!sZ+0f0i2[1pi2\1zn200112[00012012\12Ei2]1e!xd$]S3f!t@1Q2I!td'O4Q2Jf0!t~&!t3'!sB%fMO3Q!t^&F!tY6Ff0f1!tJ7!tE'g!tE21[f?f>O2S3h!tN-!v'1OfNO4f1!t_&FQ3hfO!#Ep+[f@f?O2fP!s9&!u#2PO3Q!#HZ-^!vS0Q!#d}00Q!#dxF^fJ!#V>97!#Lr7]O2Q1Sf]!#Lr6d!#Lr%{!#Lr3zfy!#Lr%x!#Lr5tfsfrfqfpfo!#Lr%^O2fnfm!#VX+OOfgQ27ffQ28fe!#Lrl!#O$RfBfAfC!#Uv3ZO2fFO2O2f@!#O>521!#O76C!#O78126i2^2NE!s2$^i2_2s!#55$_!xO1!xm,!xUF]fI!xU9!sl,!x[6\!x[%\!x[7c!vM&z!vM4yfx!vM&w!x[6!xY+fn!x[&]O2!xY/fgOOffQ27feQ28fd!x[kg010cS3i!u<0Z!u<&q!u<4!zK$!u<$nfAf@fB!xc4YO2fE!xc$?!uR&!xa+fe!uR&DO2S3j!xk/f^OOf]Q2Cf\Q28f[!uU/f1Q2=!w`3O2O1!#Ol%6!s+$^fQf0fGf6O8i2`1H!s;$`i2a2_!s2%af0O1pB212`!s0,!s+$7!sF$5!ss-!s8%8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$CQ2<Q!#ZwCM!#ZwJQ!#Zw<LfK!#Zw?W!#d@;R!{K8V!{K%V!{K7]!y5&t!y54sfr!y5&q!{K6!{5-!xw&WO2!y/%!xz'OOf`Q27f_Q28f^!#ZtpQ34f?O1!#Zs/S!#dE,!#YB'34f@!sN+!#R~$T!#:`$kO2S3lO1S3m!#:=+NQ2L!sW$!#oj'!#Sd%3lO2O3S3nQ!#Y6?U!t?'!ss$f0!sn,!yZ$GS3o!t0&O1Q2Z!#Yg$!xW&34Q2LQ2LQ3og011BS3pf@!t^'!#Wj%!sa%2O<Q3mQ!#Y#$2XQ!uB%q!sy%!#XjAQ2[Q3lQ3q!sy&3q!#D-'!s=$!#Xe-3nQ2\fAO1!#X3'fA!v2%]Q2^Q2`Q2bQ!#X3-1NfX!#V|$S3rO2!#Eu/!s7$1!#X4,3rO2S3sQ3r!#En-r!#X4-3s!#X4;YfC!#X4'Q2kQ2oQ2sQ2tQ2vQ2xQ2yQ2zp-0!#GW21FQ2{Q2|Q2}!#Sx$!#S&+35O1S3tO2S3u!sB'6Q!#S9$Q!#S28Q!#S,3!#RK&f5!s6'=f5!#Rq-!#Rn2!sa?<Q1Ff5O2S3v!sk23!s4/Q!#SG%!#N-;!#S-7!#O|XJQ3KQ3L!s2$QQ!#RH%NQ3PO3S3wO3!#Nu&!#P397O6!#QF=!sZ98O6S3x!#RrG;Q!#Rj$yO2S3zQ3X!#Qr+!#QOgY!#QO6!srW!vV%WQ!#Vb%!#|_'3{O3!u,$z!#R^Pw!w]$Q!s[&S3|O8O8O8Q3\Q3!#;_$I!#QL$!#QC$!~o$L!s+$M!s+$N!s+$Oi2b4__x!#<,$b!s+$Pi2c4__p!#4o$c!|a:!#Q=02Q1Nf0f!uG$}O2O2f5!~?$f!#J2%f4!#P+%~!}w%J!#Q1$!#Q>'Nf5!v2-40f6O3Q1SQ3c!{t$41!#9'9!#QM:!#qp$P!s+$cf0Q1J!#3N+_fIO2O2S42!#4#,f5Q42O3f5Q2LfKO1Q2OfIf_f6f9f:O:!#Qp$!#Qe$!#QZ$!#QO$!#QD$!#Q=$!#Q6&d5cstr!#@1$d!s+$X!s+$Y!s+$Z!uM$k!$1V$43eQ43fMQ!$8&~!$8&bWOLQ1Rg011fS44Q1gfX!xJ$g012oS45g0148!u5<1q!t9&2APO8S46!tM$fXO3!si%5\S47Q1g!s=26eS48!t:$!$2i%Q!$2d2uO1S49!#i9%4:!yO%;g0180!vS&!vOm!vE&O>S4<O4!tp%9[S4=!tp$!uW$Q1n!s@':bS4>!s@&1Ag01;lS4?!#r#%1!sL'=<S4@!sc$!w2,!ut$Q!uo&g01>[S4AQ2{g01@;S4Bg01AES4!#Nk%g01BOS4DO2!#H$$4BO1O3S4EO4!sj'Q4DQ2{Q4BQ4C!u=,!sT0FO4!#<E$!s$'!#D\/X!#D\%o!#D\3nfm!#D\%lf=f<f>!#Jk3WO2!$,t$f;!#Dr%h!#D^+!#Dr%@O2!#Jd+f]f\OOf[Q2CfZQ28fY!#Jh/NQ!z=%Z!#>z$45Q!yd'[!vW&!y_,[!vi/[Q4;Q!x$&Q!w{%[!w{0Q!wv%[p,1AQ!wq2Q4@!sT$!wl9[Q4AQ!w8-[Q4DQ!vr7!t~0\!t~4\!s{/\!t~5\!t~7\!t~;\!t~<\!t~2\!t~7!$/hT!#P]9[!#P]3!$/~-3j!$/w6C!$/w5f0!v\/^!v\4_!uY/_!v\5_!v\7_!v\;_!v\<_!v\2_!v\9!tj0`!sg/`!tj5`!tj7`!tj;`!tj<`!tj2`!tj5!xF0`!xF&w!xF4vfu!xF&tfEfDfF!xF4_O2!#<3$fC!xF&pfo!#]t&!~8&HO2!#V;-fdOOfcQ2CfbQ28fa!xM3!vO,b!uL/c!vO5c!vO7c!vO;c!vO<c!vO2c!vO7!sS'd!tV5d!tV7d!tV;d!tV<d!tV2d!tV3!#boTfIfHfJ!w}4cO2fM!w}$G!#c,;L!#c,8C!#c,5f0!u$&f!v;5g!v;7g!v;;g!v;<g!v;2g!v;5!tA'h!tA7h!tA;h!tA<h!tA2h!tA1!wT0h!wT%p+01@!wW4~f}!wW&|fMfL!$FX/!wW%gO2fQ!wW$K!wW&xfwfvfuftfs!wW&PO2!#b=+fmflOOfkQ2CfjQ28fi!wW3!v%$j!v%7k!v%;k!v%<k!v%2k!v%3!t&'l!t&;l!t&<l!t&2l!t&/!w'0l!w',D!w'3p+01Cp+01B!w1%p+01AfQfPfR!w44kO2fU!w4$O!w4&|f{fzfyfxfw!w4&TO2!wF'!w<%OOfoQ2CfnQ28fm!w43!us$n!us;o!us<o!us2o!us1!sd$p!sd<p!sd2p!sd,!vW0p!vW,H!vW7Gp+01F!vW,EfUfT!$N^&!vW-oO2fY!vW$S!vW%!w+$!{[$f~f}f|f!$P3%fXO2!vo'!ve%OOfsQ2CfrQ28fq!v]3@fr!u[<s!u[2s!u[/!sK't!sK2t!sK'!u~0t!u~,L!u~7Kp+01J!u~,IfYfXfZ!u~4sO2f]!u~$W!u~,E!zV$!zF,!v:,!v2&\O2!vD'!v:%OOfwQ2CfvQ28fu!#6P7v!uN2w!uN'g01D1!z#'!#cx%2MQ1C!z>/2S4GQ2NO3S4Hg01E]!v~+!sY0g01Fj!sA,O2S4Ig01H0Q!$3/$!s%,tO1S4JO1S4KO1S4L!#N2$MQ2_O2S4!t7$Og01HGS4P!w=,y!w:&Q!w:7Pp+01O!w:,Nf^f]!$JW&!w:-xO2fbO2S4QO2S4Rf\!w@,J!wr$p+01Hp!{4+!wY$!w@&aO2S4S!wf<f~f}OOS4Tf|Q2Cf{Q28fz!wU'g01IXS4UQ1?!$;A,!$W4=2Q4:!$Kv+S4V!$L',!s9&Wg01J;S4XQ1?Q4WO2O3S4Yg01JnS4Zg01KZS4[Q4UQ1=Q1MQ23O1S4\Q4X!s7&!s{$2O3!sI,49O1S4]!sI&4]!sz%^!sG$1!sg&_Q1KQ4XQ!s/$!sG%`O4S4a!uO$4O1S4bQ1hg01LFS4cQ1:Q!s+@g01M3!$XH$4dg01M`S4eQ1:f}O2Q4dO4Q!s5%\!s50!x^$O2S4f!sr'd!s?,E!sQ&S4g!sV+,2gpO2S4h!tP1!s\-I!s\+i!tA&^O2!sN6B!sN+jO4!t^/!yj$k!u^7!sd&Q20!sb+l!s9&1zO2S4m!t66D!sR+n!t4'Q1sO2S4o!u:<G!sZ+p!u:&!|b$q!sQ6@!sQ+rO4!u?$28!wp=!u8'1!w\'S4s!s9'tO2S4t!sP34S!sP&!wI-t!wI$u!u5<H!t'+v!sl'RO2S4w!sR6A!sR+x!t2,Q1oO2S4y!u9>p+01J!sb+z!s;,NO2S4{!sT6C!sT+|!x]/PO2S4}!t2<F!s\+~Q!u74f~!sD'50!wD%O4f|!#4]&!$c/7!$bu-;Q!$bS-S5!s'$2O1S53O1S5!$bz'O2S55!#491O7Q2=Q1AQ1@O1S56!t_$@Q4YO2S57O2Q1PQ56g01NBS58Q1gQ2CO2Q57O3dQ2=Q3]g01ODS59O2S5:Q!$:P%1OdS5;Q4YO1Q59!sR&1AQ1Wg01PdS5<Q1FO2S5=O1S5>Q4eQ5=Q1\Q!s?$Q4aQ4bO4O2S5?!tR&>g01QPS5@!s{&?O3dg01RAS5A!xY$:g01SPS5BQ1EQ1h!z{=!s+$50!wA&]!wA&Q4}Q4~O4Q!~r,zQ4qQ4|!~51RO2S5C!sx1lQ4mQ!#3d$!}C+!zq&f`O2Q!zR%!|b<sQ!|>5!#9[$bO2!|E-!|8+!#4@&0O2S5DQ!#4$&!{NCK!y|+EQ4fQ!#3O$!#4P'p!tH/!#;k,yO2fc!#Hb%!~{'O4f}Q55f|Q28f{!#?L,2i2e1tpB012eg01TXS5FQ4[Q4Rg01U@S5GQ4_Q19Q4`O3S5HO3S5I!sD&kS5J!wa$I!tR,4Q!$Fq$5!s'$LQ4RQ!sK51Q!sx$RO!#k;$O2Q5Lg01VIS5MQ4RQ4_!t=$g01WXS5!s{+O6Q3eQ1F!uk+O1S5OQ5KQ4Qg01XoS5PQ4QO1O6O6O5g01YPS5Qg01Ylfzp!#iM'Q1NfxfbO2S5Rg01[ZS5S!v[&Q5RO!}?$Tf;Q2KQ4O!#zR&LQ4IO1S5Ug01\^S5V!~F$5O1S5WQ2aO2S5XO3S5Y!#~`B4IQ5U!#|l%5UO2Q4NQ5Xg01];!#~N%!$k<,g01]a!#~V%2LQ5Vg01^AQ4MQ5W!sj'WO2Q2_Q2a!#~d&aO2OBO<S5Zf0O4Q5Y!u@$H!u@-GO1S5[Q2OO3S5\!u$DGQ5[!t<'[O2Q2NQ2O!t<'OO2O<S5]f2O4Q5\!$&Z/f!$&Z1zfdO2S5^O2S5_O1S5!$yj'!$&Z%f!$&Z55_O2O3S5a!$&ZEfO1Q!$&B$fO!$&B@Q3pff!tA'!$&='f!$&=%5`!$&=+!t}%b!$&=K5_Q5b!vM'!$Gh'!s=%!$&=&VO4Q5aQ2\fg!$&=-g!$&=4\!wt&c!sL&5[O2S5d!s?$!zO$e!s?'UO2S5f!$&o1p+01AfjO2S5gO2S5h!$&u1!s7$!$&u-5hO2S5iQ5h!$&u,5h!$&u-5i!$&u:p+01BfkO2S5!tA$!s0$lQ!$'%<Q1!$&u:6!s/'8Q31!$&b5S5m!$&e2<Q1Ff2O2S5nf1Q3?O4S5o!$%TC|!#}a`{Q3YQ3P!#~Ug!$#I$N!#}]&5p!su,F!su\w!$&r'|!$R9$!#~VNS5q!wi,1SQ3}!w#%r!z3$!$xQ%2O!#}[&!sB$s!yK&1KQ3cO2Q41!$Oi3!#}H7S5tf0Q2Ofqp+01Hfbfjf~O6!#|\Nf5cstr!$Op$fi2g!s5$!$O2$g!#|q:i2h4LZB!$O,$hi2i3LU!s3%i!u?,5RO2Q1SQ5RQ1OO2O2e!~?$:Q5TO2O8!|#$AQ1GQ1CO1S5uO1S5vg01^dS5wQ1gfzQ5T!$_0'4Q4eQ5uQ2{Q1!#we$BQ!%0;&!#9x$!$lX$!sr$x!|x$3g01_iS5y!sL%p,2HFQ1NfyfcO2S5z!#:K%5YQ5Zf1!#8D-5\Q5]f3!#7C4g!#7C1{feO2S5{O2S5|O1S5}!#7C1g!#7C6|!#7C$~!#7CEg!#7C'g!#7CEg!tA'!#7C'g!#7C&}!#7C,{O2S60!#7CL|Q60!sy&60!#5%+|Q60!#7C&WO4Q5~Q2\fh!#7C-h!#7C35cQ5dQ5eQ!#6u'5k!#6^2k!t2,lQ5k!#6S-k!#6S/l!#6S>CflO2S61O2S62O2S63Q!#6S=5qQ!|Z'rp+01Ifcfk!#PC$!|]N!|T%!|KA!|C%!|<4z!|<&z!|<'!#d4$!sD%!{P,zO2S6!%9[$Q64!yr$TO1S65!u|%!{8-2!{854!{85h!{82|ffO2S66O2S67O1S68!{82h!{8667!{8$69!{8Fh!{8+h!{8Fh!tA'!{8+h!{8&68!{8,!t}%:!{8L67Q6:!{8':!yf+!s=$!{8'XO4Q69Q2\fi!{8/i!{8F62!{82!s7$!t2&3Q62!{8-6!$5[-Q63!{8?DfmO2S6!%1W%!#>_E!#>8%!#>3'!#=q-!$;sEwQ3QO3S6<Q3X!$?_,R!$?Z,!#;[K6=!te-!ye'!#;a%6>!$I0$3aO2O3!#;+56?f0fsp+01Jp,1AO!#:L$!}Hz!tk'!#P%%zO2fdO2!#L['^!#9P%aSS6@!sQ%!s?%{!w[%1PQ5vQ!#:`$~Q5Sf0O1!#:dH66O!v+$AQ5xO3S6BO2S6CO!$hr$\f2!tc-{O2feO2S6D!$bf&!tB+}Q5SQ6D!tCK5{!#P[$!#;y%Q6!%O{$1b1!#S'3|O2!~{%EO2S6Fg01c>!#Q-%2S6GO2S6HQ1:Q!#=o%:O1S6IQ1AQ5uQ6I!tm%p+01@f0!tj1!t?$cfS6J!ti$9g01dQS6K!s1%e:S6LQ1Bg01eXS6Mf0O1O4O3S6NO2S6OQ28i2j2bsn10112G00021112j00!#UD0Q!t+$!uu11Nf}fgO!$$?'O2S6P!w9&AS6Q!v-%!v%,6EQ6G!vP$!sB&FQ6E!xe&!uc9!#X4%0O2S6R!un-!u/$!u%6!tM+\Q6@Q5vQ6CQ5v!t-2f0!sf@i2k1o!sk$k!x?+fXQ6AO1S6S!wj&6IQ5D!t=,AQ2=Q6I!vQ66A!v8'T!#4W$!sL+6SO2Q6TO3eQ!x&'Q!w}$Q!wx$Q6MQ6B!wt%g01g]!tP$O6!|++6!${p+4!{/%!w$$1KO2Q5PQ6E!sT$!#XR16FO2!wK&S6UQ5!w[,6!wL8f~Q6U!w?G!u>$!sh;H!shKg01i0S6V!ty%Q5HO3S6Wg01iUS6XQ6F!#ZI&!t}'g01je!t4&W!t4'!tM$!$JA$jS6YO5S6Z!tp0!s5$Q6Ie!vy$l8Q1WQ1:Q2<O2S6[g01lYS6\!#sO$O1Q1\!sD%!~34}O2fgO2S6]O2!uY,S6^Q1^Q6[O1S6_g01md!sq%p,1AQ2OQ6]!tx+!#>K%p,6RG_fmt!#<F%!#>b+3_!#?~/5!#?~47!#?~4k!#?~0!#3>$iO2S6`O2S6aO1S6b!#@%1k!#@%6a!#@%$c!#@%Ek!#@%'k!#@%Ek!tA'!#@%'k!#@%&b!#@%,!t}$d!#@%LaQ6d!#@%&!%3l+!s=$!#@%&[O4Q6cQ2\fl!#@%-l!#@%E!vn/FfoO2S6eO2S6f!#@@2fO!#X206fO2S6gQ6f!#@K-f!#@K/g!#@K>GfpO2S6hO2S6!x6$jQ!#@QGFQ!#W\4!$[,&!$Zw1?O4S6k!#WdC!#A0?RQ3K!$X&&4O2S6l!#WMg!#XA$Q!#XAm!#Y54!#X>VNQ3YQ6<!#CV'!#DDD6<Q3{O3S6m!tU$!#DD&6l!#DD'!#Y%T!s+$O!xc01SQ3af3O2S6n!#Y/-!z;$JQ1Kf!zE+f3Q1N!$WP&6o!sG&NQ6o!~l-1Nf3f6!#:g$!$WrL!#Ow$vp+01Mp,1Afgfop+01DO7!uB$!#EYwO:g01o6Q6[Q!#7h+O2O6g01oW!s=1Q2{!s7$^Q6_O3O3Q!$+n,!#?e$!#p=5!s+/n!#pu%b!#s%'!#pX&UO2S6pQ5EO4S6qQ!$#,5f!#px$6r!sj&dO2S6sQ4v!#sT0WO2S6t!sd1!#sT$z!#sT/!#r&3M!#r&&6u!t0&eO2S6vQ4~O4O4S6w!#suUgO2S6x!#sx6!sT+{!tD&y!#s49~O2fhO2S6zO2S6{O2S6|Q4p!tb%}!#tR<}!s~&~!uY,TO2S70Q4iO4S71!s>,VO2S72!v8<L!v8'73Q6|Q4g!#t_$S74O4p+01CQ55p+01BQ28p+01A!#tm&Q!$0_8!$0Y3!#|v1!$[-&O1S7!#|u'S76O!$0q277Q!$0l$7!#Ui$78g020!s'$dQ59!$0i,iO1S79!$0i+!ss$!sY$:Q4^Q4`O5S7;Q4b!#{-8!zP/!z?'!#LM&!#F7%f0!~K%012A!#In5~!x2$7<O2S7=O2S7>O1S7?O2!{#'6tQ!yx'!vv,1!$$>1!v=$53O1S7@!u~+2S7A!wE8O7S7BQ2=Q!$#k'78O2S7C!#<3$56Q!$#f$55O2Q7CO3dQ!$#V&Q5;Q78!$#Q-!$#94!vN$O4O2S7D!sx&>Q5!t3$1Q7DO3dg021PQ1g!t_'!tl%!#F+%{!#F+$7E!#Cb'6YQ7?Q1:Q5BQ1Wg022fS7FQ1!t+$\Q!s1$g023OS7Gg0248S7H!x>$:Q7:f0!{n7!s+/g!~5&c!#4'&72Q73O4S7I!xL-~Q6v!|0$!#3[-XO2S7J!su1lQ4mQ5E!#3[-!}z'ffO2!}Y'7K!#3=U!yB$L!#3=5!z;,!#3+0p!$37$fi!#MS%7M!yn$S7NO4S7O!#3+<k!~8&PQ6pQ4zO4S7QQ!#6>'6uQ7M!#5W%O4S7RO4S7SO!~L$D!x7&5!%m,&4bO2S7TO3S7U!z}%28!sQ%BO4!${g&!xJ$EQ7BO2S7Vf1g024hQ7VO1O;g0266!#9e-1BQ7EQ1Cg027LQ7GQ!x^-!#Oj'f0O3Q!tc,!tJ/O1i2l1v!tH$lg0284!t%%Q7EQ6{!#Ll+J!sy$E!#T#,z!$%[$7WO2S7X!zk$!sK4!#P/%{O!$%['7XQ6!sS$!#N3%Q5!sq+!$%Q-5OQ7WQ6zQ5PQ6z!$%D$!#QG$CQ5Q!t|%O6!#UG%7!#LN$f!#<W/A!#4U8!{/2!y@%6RO2S7Y!{:'7JQ!zQ'7R!#3n$DQ!#3G$C!#3G%B!%'R0012\!#>$F!#5{8!vL$!#5I$Z!#5D3S7[!#5G0!#4x9Q!$BxD;!#9Z6!#9W7!s%+w!#9A-\!s,%]!s6'^O!#9d3_!s95`!#9w&`!#9D$aQ4ZQ!$C['!$C0'1MQ!sd$!$CS+!#:'/^!sA,4_!s8$\O1S7b!$CM%7b!t'%cO4S7d!#:C/!v^%!w:&!#>K,71Q!#=g'73!#3:27=Q1k!%wW$7e!#36$fO2!#=o'!#9t:;Q!#9l0g!wr8!$:^$!#9i+aO2S7h!#9i17AO2Q7h!#9i3a!#9iAd!#9i'i!#9i/aO1Q7i!su$!$9r%Q!$9m=!|68!ud&!#dN'`O2S7j!~6$!|I1S7k!w;,!#6Z-!#6815D!#68'!|v+g!|v;!#5u$eQ!$7C$7ZQ!$7>'7cO3O3S7lQ7f!#44&l!#442!|j$!x:%!sM$MQ7Z!yQ$c!#44$7=!sD%6O5Q5!#bF%g029DfeQ6xO2S7mQ!#d{%:f0!t+'[!%x,%fO2S7nfh!yA%o!#`R'6@Q1Ff!%RW$P!vb-[Q7n!#AF$Q!sT+\!#|~%!t%2eO2S7p!#dC$S7qO2!#6U&!tc$rg02:OS7sfgg02;gS7tfg!#Z~/6O4S7u!#[%28O4S7v!#[+2l!#[+$5hO1S7w!#Zm1l!#Zm/5iO3S7x!#ZeEl!#Ze'lO!#ZeDl!t9'!#Ze'l!#Ze%7w!#{z,gO2S7y!#ZeK5hQ7y!sy&7y!#Xq'!s=$!#Ze&\O4S7zQ7xQ2\fm!#Zh-m!~+%{!#snBiO2S7|!#ZW0i!#Z-+jQ6i!#ZL-i!#ZL/j!#ZL'S7}!#ZO5HfqO2S7~!sH$8!%d#$!#ZL=!#sq1!$2x$1O2S81!#Z0C!#W`85p!#WcDK!%1F&UO2!#V}'S82!#XdB!t&Hg02=3!s4$!t2$2hO2Q19O3S8!#X9-!#X5@!tk$!%C]&0O2Q1Sf0!&&f&8!#}y+!vI%5Q1Sf1Q2w!#WM/12Lf0fvfmO!$0f$!#Vtx2!#j`&!#3</pQ7r!#3=$qO3S86eQ86e!sL&7m!s<$eQ5Fg02=VS87!#4k$3S88g02>B!#4z%!s~+88Q7qQ1:e!#WP4A!#7Y&!#7qH!#<-2j!#6j%S89O2!#Uw&8:!#87C!#@V<!#@G=!s222Q!&4J+O1S8;!#?|38<!s95=!#@7%8=O2O3S8>g02?OS8?Q87!#S-,4O1S8@!#@%+!sq$!$\q/2BO1S8A!sI-;!sI0!sd+8@O2O3O4S8B!#@A0k!#L}M7o!#Ls/7N!$Ml$!w1/!#S&5!#S,$2O1S8CO1S8D!u~,EO2S8F!#<t9!#@G/8>O2S8G!#@G2gO2Q8G!#@G28>!#@G@!uz$O4O2S8H!#@G-!s^$8H!#@GJ!s+0~Q6s!#R#$6tQ6uO!$S/,7P!#@c85gO2S8I!#@c$zO!#RB/YO2S8!#RB673!#RB/!#_f&!sq$K!#IG%O4S8L!xFH5D!#R34~!#R3<AO2fjO2!#Be'S8MO!$S_<5C!#R,$8NQ72!#TK$!#Te'!#_G48I!}}+O!#T_+8P!yr'EQ!y@%D!y@&C!#C6887ffQ7LO3Q7of0!#B?+!#AP&!#Ny0B!xH,!vPJ!u+0[f0!#U;&!vf-!v3'!u2I!#O:9!#5j6!teMg!#DM$!}e>S8Q!t`%!}6:!#ad<!#OZ4;!#5p6;Q!&IS+S8R!#5[2!s$3S8S!#5k&S!#5k$Tg02@;S8Ug02@g!#O'5!s{$!#5e/1lO1S8V!#5J&V!sD+1!#6$%WQ1MQ3VO1S8XQ4XQ8WQ8X!t=%YO4S8Z!#5s%!v;'3]!#Hi$AYS8[g02B7S8\Q19Q89Q20O3O1S8]!#NY5!#5N+!uU+!#Qy'S8_O2S8`!s]6!#5r-aO2S8bn010!s#$20000S8c!#6'GTO2S8d!#6'18FO2Q8d!#6'3T!#6'AZ!#6''e!#6'/TO1Q8e!#b7$BdS8fQ!#6,4!|cYh!|cIf0!~nAF!x,%Q8]!#^[%8FQ5GQ8W!s2$YO3O3!s?,7TO3!w3-101Q8cg02D3S8gQ8]Q8EQ8_Q8aQ4b!yM$!&3p&!x<%h!s4'aO2O9O4Q5QQ8]Q3]Q2=Q3]f0O2S8i!w<&8[Q!y\&O!y\&f0O3!t|$!sF1!#7%+!#Rg'1!#Pi+!sa-!#5,1!#:OFiQ8K!#:O$!#9k'ZO2S8jQ6!$fe0!wk'70!#7u%k!#TR9;O2S8l!ti$6u!#:m0\O2S8m!sx1lQ4mQ6r!#:m-8N!#:m%jO!#9#$!sl$!yXVkfl!yX4!uE2!tj+!$q0&S8n!#;@<DO2fm!sy&73!sy%!#;=96p!su&oQ8JQ6y!u~/[O2S8p!sR&!#>V2NQ8l!#;J'q!#>S'!{V'H!{5%f1Q8`Q!~x3p+01G!{p&F!#9T-i2m1!&G{$mf1!yvE5j!yv3S8rQ3^O3!{G&1~!#PU'1~!#Uu%2!{D$sO3S8tdS8uQ8t!#d^%8s!sO$!tD&g02EFS8v!s]&!tL5!#Q4$Efn!w-%eO2S8w!v-%xf0O2O1S8y!t\$!#;{$f1Q1~!$@U&!uO&!t+'!v`$1~!s[%z!u9&G!tc$x!tc/Q8vf0!sO+{!t+/0g02EcS8|Q8w!#;P,!s%~Q1yO1!s$eS8}O2S8~g02FAS90Q8wO1S91!vG28~!un'9!&/a$g02GXS93!sL1|!#400e!wa&Q8}!w$&S94O1S95!w'%!sb&!s_5h!s_66Q59O3!#RM$!s`&94!s:$S97!tU,96O1S98!wc&1000g02H3S99Q94O1f0O4Q97!xE$!#Sz$!tR&!&F0$S9:!sy$Q1J!&0>$!si%S9;Q1J!%^9$!sX,2f1O2S9<!tS&=!tj&9=Q1Jf2f3!sd'g02HT!t-%!&&u%!}E%1!}F$00!#[^$F!#[d%!th%9;!}@$!&R7$Gf0!vA37~!vA/S9>Q1~f1O3S9?Q1JQ1~Q9>O2Q1c!|A3Ifr!|5$9@O1S9A!&fu&!}j$!s1%!u~%B!}q$!sC&!sm5JfsO2S9CO2S9D!#9Q&A!|<&!s]=LfuO2S9EO2S9F!s]'!sW+f1Q!&h;'i2n1!&#0$nf1!s~DMfvO2S9GO2S9HO!$%Y$F!u?%IO3Q3i!se/!sC%!x9$!t<'g02I4!s{3Nf!#3X$9J!tK29JO!tx-S9KQ5J!sF,d!ts4g02J!%5`$fxO2!|U%L!tU&!t/$Mg02JoS9N!sl+9L!so'f0!&0E,!t229M!#4Y%!tJ3A!s--p-0f0g02KKS9OQ2q!$E&$k00021!z>-]Q5Q!tb&3O2f0O6Q9OQ3iQ9Of0O2i2o2H!$eU$oi2p3Heq!s3$p!sc$`Q1]Q9KO1e!#b#'1~Q9JO2Q1SQ9JQ2uO2O2g02KhS9PQ1S!{73!w9%!v?$S9QO2S9R!#7}$9S!~d/T!t+,!sa2PfyO2S9UO2S9!%{`$Q9V!tF&!#3<&!tg+!$g\%9R!sG&!t_,9V!tE&W!tE,!}}+LCS9XQ9RfD!v@$4Q9T!#iL/GO4S9Y!#iL2IO4S9Z!#iL2}!$ER4Rf{O2S9[O2S9\O1S9]!#ic1}O!$ER49\O2S9^O3S9_!#inE}!#in'}O!#inD}!tD'!#in'}!#in%9]!#in+!u$%`!#inK9\Q9`!sy&9`!#>d'!s=$!#in&mO4S9aQ9_Q2\f~!#in-~O1O2S9b!$E[MXp!%8n$S9cO2S9dO2S9e!#j0/9!&Sr2!sK%fQ9!&Sr-9!&Sr/9!&Sr+S9g!#j;5Yp+01CO2S9hO2S9iO2S9!$Eg>!%q8&!#jD2!%y</!s6<!s+$8!s7$!$F--!%yF+O4!$F4`!&Kl'p!wH%k!#jx,!}S$!$FDg9lQ3YQ9k!sr4!%y<83O6S9m!$D8I!&GN'S!#CO%S9!$C~$~f1O2f3!$C49Pf0Q9O!#4`8_p!%@1$S9o!#=$-f?fFO!&F#$!#kOw!s+$`i2q1!t#%q!#R$%n!#Eg&O1!#;x@KftO2S9pO2S9q!#:m-!#>H,!s;+!t&&!#90-112\00!&6d'n!s+$k!tB/9A!s{/!&dw59CO!&dn:sfrO2S9rO!&5Z1p!%Is'O4S9s!#HN%EfgQ2{!yS$D!&6K-Q9C!#6,+O2O3S9tg02MXS9u!tR+!#7g/AO4S9v!#7g2CO4S9w!#7g2w!#7g-!#@a$xO1S9y!#7[1w!#7[6x!t]%z!#7XEw!#7X'w!#7XEw!tA'!#7X'w!#7X&y!#7X,!t}${!#7XLxQ9{!#7X&{!#5X+xQ9{!#7X&gO4S9|Q9zQ2\fx!#7X-x!#36$}!#7XA!#:h$~!#7>0\!t;,^Q9\!#73-\!#73/^!#73+:0!#735Sf|O2S:1O2S:!sK$!$wPIp+!%Pb%Yfsf{p+01P!$wS~!$wS+!|,%S!{'$!$wS%!&Q5/9tQ1[frfq!#@O$!|53!%WX$O4!}3&!sY$!|3&q!|31p!|3/S:4O3S:5Q!}3%X!t>%f0!t/5!%T8$O4S:6!}>&[!sM3Q9rQ:5O4S:7g02OCS:8Q9qQ:4Q9rf1O4!uE+:7Q9s!&QK+!sd&!&R=31[ftfsO2!u?'F!u?1E!~L2:9O4Q:6!&Rd2:9!u0%!&Rb,!&R06uftO2S::!t;'H!t;1G!t;1O4!v@5!%WW$!&RT/::!s?$!#3%+[fvfuO2!#9<$!&RZ/!tE&R!tE1Q!tE1!s^'!$s+%[fxfwO2S:;!s5$!#`z0R!#`zE!#]1&7!#^$%:<!#_N%tO!$Ti2gO2S:=!#^e5!%I?&S:>!#aU7!sO+aO2S:?!sR&@!#ab8!}s%Qfz!z[%A!{S$!sq+8j!sd&BO4S:C!tm/iO2S:D!tJ1!$Ug$!sc+m!sc&EO4S:F!$U{>_!uI+G!v-&w!tU/7J!sD&H!#bgM7Y!#bQ%S:I!#bT>`!tJ+J!#bT<QO2fzO2S:K!v?2!th'LO4S:!#w&>!t>+bO2S:N!s]&O!s>,fO2S:P!t%-!#cD%:QO4S:R!sO,hO2S:S!t-<^!uF+T!uF3:A!#N;$:U!u<16t!sX&V!#cm-UQ8`p+01T!#cT%S!#v&4S:W!|%%p+01KQ:Wg02PfS:X!|#0Q!|#E8o!xf&s!{n':PQ:E!{F/!we29VO2S:YO2Q:L!y&$!v13!zK$:Q!#iL-!v0'fvO2Q!uc'S:Z!#iOR!ud$O2S:[!#iN'S:\!y{,!{+'!y`7PO2fyO2S:]O2S:^O2S:_Q:HO4S:`O4S:a!yX3!}p'p+01!x'$bQ:BO4Q!~z+:>!v71WO2S:cO2Q:<!th%!xI$eO4S:f!x>%!xF%S!xF&R!$X#,:g!%lT+h!%h@6g!zi$!%h@+eQ:Y!u]+p,1AQ9UO2S:!zc$ifvQ:cfs!%h<+ap+01!tL$_p+01^p+01]p+01\Q:[p+01!s'$Zp!#OD&Xp+01Wp+01Vp+01UOOp!zP%7p!u8;jg02R2S:kQ1D!#uY%!un:O6!zW,!xs5!x?8:iO2S:l!ww&mO4S:nQ4yQ!w&%oO4S:p!tp8O6!#}f'!s-'!tp&DQ1E!#d5%:q!t|9O5!s>$!t$4!$TK$R!uy%:kQ6IQ1DQ:q!su'r!su6O4!sr6!#6Q$28!tb$@Q6IQ:r!sk's!sk1O3!sf1!#;j$S!ta%:k!zF$@Q:s!se't!se-O2!sb-O2Q8`Q27!s[$>!v{$t!s['u!s[%O1!sV%!#>,$T!tA%!sU&>Q:u!sU'v!zs$hQ:fQ:pQ2=!sD$v!#]+&!zI$wQ:kg02RO!%-R$:xQ1>!xi/O3S:yQ:yQ:eQ:oQ2=Q!sI$!t0'zQ:yO2Q:kQ:xQ:x!s`'aQ4yO3!s4'n!s4%:d!s%$!wU$!sT$!sk'!%e;&:a!#6{':nO2!~O$y!t&&6IQ:{!sW'|!sL%O1S:}Q:}Q:aQ:n!tj&:|!uV&:}O2S:~!tj4\Q4uO3S;0Q;0Q:`Q:m!s`${Q;0!u@6GQ:_!u@,GQ:lO3Q:H!s%$!u@%!u4+GO2S;1Q;1Q:_Q:l!s|$|Q;1!s|%1:!%,1'O1S;2Q;2Q:^Q:i!w^$:Q6I!u-&;2O2S;3!sZ$!$Z^&5OQ:]Q:!#}Z&1:!sR&5OO2S;4Q!#a3$!#`{$!#]T/!#]E=9eQ9gQ!#[_?Q6=Q6?!$$T$Ip+01_!%9X~!%9X,!uc$O3S;5eQ;5e!$vq%!xO&HO2!s7,6IQ4yO2S;6!sG,d!sG/1>!|d&!s5&:Q27O2S;7!s6&@!~G%2!su+28O2S;!sd'Dp!%fq$!s5'!#6P'2S;9!%Ng%EQ:gQ:jO3eflQ9UQ9V!#8-&!w^{1!$y@'!%@S=!%WFD!$|CVw!%U[6!%@zM;:!u4,5r!#Q,%3aQ3aO2Q6!'5o0!%@w0;;!#Rw'!zK%fy!#^%~Q6@!#M&2V!#M&0U!#O^1;<!#\E/!#NO+Kf0!#[y&Q9N!sK+;<p+01Jf0O4!#]4,UO2Q!#[n+U!yZ|!#Vi0!vp'p!&$T&V!#Vl~!#Vl,!'R>$!vk$!#Vl,!#[9%VO2f6!$%K%!#Pj$84i2r2F!yj%rS;=g02S<S;>fxfw!|~~!|x4!$UPD!$TW,82!|2CS;?!uU%Q1RQ!$S1&!$SP%;@!{z/S;A!#78$Hf~!$S:~!vk|;?Q!u9'Gf}!$UM~!#Nn$Kf1O6O:O7Q:;!#Xa$[fwfxO2g02TUS;B!s4%O6i2s3E!&~:%si2t3E!y~&t!&x->2127i2u2NF!s2$u!s+$m!sJ-m!s+4`!s|$mQ!$'Y%r!$+&$!$3];y!$,Y%!$2o7z!sc%!$2W5{!s]/0Q8~Q!$0-,92!s^%!$/q'95!$,X%!s4%6!$-H,!s:'4!s:$S;C!s7'8!$/B,g02U7S;D!$-m+;C!#88&!$-m&9:!$0O%S!$-C$!#CV%;E!{U$!'a=&3]Q9<!t9&F!#AK&FQ1Sf3!$/A+g02UY!$-[>i2v1m!us$vi2w1!#n_$w!t`&;!$'i$v!s+$wQ9?Q1SQ9>!$8J$93!#},,@!$2/1!#}c,!'ma$Q9D!#~+:@!sG&@!sG&S;G!t$-D!#Vr$;H!$/q$;I!#~2,Q9XQ9@f>!#~,%;G!xN&;IQ1FQ9!#p|&1Q;Hg02V9Q;HQ!#mV$!#mF$!#j-/!#iw=9~Q:0Q!#ha?!&k$,!#5XS!#?GV!#w-$!%ns'Q9m!#x#E!&qwO4O6!$eRL65!$eR,!#Ap`J!%>R/!t,%7e!#>x$J!%?KG;JQ3KQ!$ew/!#yvIB012cS;K!x<-!ze&!|P%!{?$f!}P$1!uj%!{P+KQ1Nf!$@:%;L!{9%;L!$fE2!#zX1!s+$cS;M!&oE$!%e|-9hO2S;N!so&N!'R8$;Nf?fNO!'AH$!$g%z6!t@$H!}~%!$tB&WgQ!'ru+NQ9q!u`&OO2S;PO2S;QQ1!$tY1g02Y4S;RQ1?g02Y[S;S!#D9&g02Z;S;T!sr$!xN%S;U!$?l$!~a$VO2S;W!$u&0Q;!%Cf$!$hm,!t'$Q!s~,Q;T!$CK&!$Hr$!sj+!$u@0!s^6!t+$!s_+S;XO!$uL&!uV%YQ7sQ;OQ7tQ;O!#z5/B!%QD4D!%QD4x!#z//GO2S;ZO1S;[!#z/1x!#z/5;Z!{f%\!#z/ExO!#z/&x!#z/Ex!tA'!#z/'x!#z/%;[!#z/,!t}$]!#z/K;ZQ;]!sy&;]!#xT'!s=$!#z/&hO4Q;\Q2\fy!#z+-yO!%Q8D:2!%Py1!s7$!#Rr%3Q:!%j;-:!%j;/:!%j;?Tf}O2S;^O2S;_O2S;`Q!#C#>KQ!}o7!sq%Zp!$P;$S;aO2S;b!}~&b!}~&bf@fO!}~~!$r%6!{Z8Y!$07$;!&9p&;X!%[f%!s]6!$Nk$}O2Q!sU8;Q!s5&5GQ1?!~^%Z[S;dg02[CS;eg02[oS;fQ1}O1S;gQ;fQ;PO1O3O3S;hg02\WQ1}!|~$!u2+;hQ;X!$s58M!#eG/!s+5!$S^&f!$nm&Q:NQ:H!#m+/E!#is0F!uL$8oO4O4S;i!#jY+dO2S;j!t31!#m9$VO4S;k!#m<,B!tD&rO2Q8nO!$Wb[sftO!$Wb8:Q!#m7<LO2fu!s^&8kO!$WG5:>Q:?Q:<!#w5-cO2S;l!sG'L!t,0;UO2S;mO2Q8N!#oZ%;n!#JR$PQ8bp+01O!#hv%N!$g\>;!s212!s54!s%$75O1S;o!$R$3;p!s95q!$gP%;q!#5u$rg02]dQ;e!$uL&!$ug,!sf$!$gK06O1!sF-o!sF'^O4S;s!%JT5;iQ!xq+!x`7Q;W!xa2!vF,!wp&!%Ij08CO1S;t!uI+2S;u!vm8!$fV1;rO2S;vO!$fV1bO2Q;v!$fV2;r!$fV@!ua$O4O2S;wO!$fV,!s^$;w!$u[V!$`M'p!}/';lQ:L!}/0!#s|1H!zo$:<O4S;xO4S;yQ:b!t%1!|}%HO4S;z!wC-QQ5D!{P$S;{!|y[t!|A+!|y4E!|y=MO2fvO2S;|O2S;}!#3?,~!}&4TQ:N!#32$<0!y\,!yP+!#B7+H!#AC$<1!}x%!yc&S<2!y`%QQ!y9%P!y9&O!$uT6!#6~%Q;!{r$!#6g%m!#6g$Q;W!$ue-:g02^PQ;W!&X3$<3Q!#CL2Q8|Q8|!#947<1!#C8+<4!#Od%!$W#$<5!#CB18|Q;V!#O&$<6!#CM28|f0!s`&Q!s`+!#C808|Q<6!t++7!#B{+WO2S<8Q90Q;VO1!#;:18|Q<8!t$+7!#:z2!sE&!#:w$s!xq&!sM/<3!s5&5Fg02_\S<9!vJ&3S<:g02`H!vZ'!tH+<:Q<7!#:P8N!y'0!{J/!{92!y+/<4O2S<;!#7v'S<<!{L%!y&D!%-WB;!#7;3!s513!$bc%S<=!#6{3<>!s95?!#76%<?O2O3S<@Q8?Q<!%ZP,1vO1S<!#7<,!sl$!%,},!sA/=!#7W3<O1S<B!sI&<B!$7?$S<C!%[$;!s+/!#4C&Q<5!#4D5;xO4Q:bQ<<O4S<D!v}'S<E!w$%!#7f2;Q!#7^/<F!}K:!#7^/<@O2S<!%-;2;uO2Q<!%-;3<@!#7^@!um$O!y2$!%-;/!s^$<!%-;W8n!%+7&Q;j!$+U$!#7W+!$2,09J!#7W$VO4S<I!$0?$!sw0!#7T$L!$/f/!#6J0!#3X61NQ9J!#5X%J!#3c,!$5N$!#6]%<L!#84Xufv!#84:>!#84<NO2fwO2S<MO2!$/<+<N!#813G!yf$HO4S<O!~7,!~'3!vV%!~$%O!$5A%RQ!yV%Q!yV&P!#7{6FQ<9Q<;Q1sO3Q<5!#7k&!#3h3!zp'!zQ:!~r=!%'_1!s8/!s%'2iO1S<PO1S<Q!~]5!%'b3S<!%'R&<!%'R$<T!%SP;<!%'K0!&p@-!t:$!%SP/!yE$!&ot%!#sb'3S<UO4S<V!~m0!~&%!s2%!#=--!#<u@;|!t#-2S<!#C_-O4S<X!~t92Q!%'e,<YO2S<Z!~wHTO2S<[!~w2<FO2Q<[!~w4!%'/A!uw$!~w%\!~w0TO1Q<\!~wZ!v?/!#>P$<K!#>00!&f`'!#3B,!~y'<LO4S<^!wQ,!|N/!|=%!#CD$!{w+Z!{wF4[Q;}!%SZ+<UO3O3S<_Q<W!%SZ%<!&z'-!#>n$!u%$!xJ,!sR$MQ;}Q4_!sh$Q5!xm26!|w;!xs&!xQ:!%5OB!|n2!#=41;Q!%]K'<`!|f3!s$3S<a!|v'!&-%$<bQ8Ug02aV!|]&!#<b/`!#<G0K!sA&!%]#$Q4UQ!%55$!~]3!+VJ/S<c!%5N%<c!tA%dO4S<e!}2&!v:'!%0G%[g02bHS<f!wm$!+V0'KO2S<gO3O1S<h!|[6!&pa+S<iO2S<jQ8`!%4x1<k!|oHbO2S<l!|o3ZO2Q<l!|o4b!|oBe!|o+m!|o0bO1Q<mO3dQ!%4s7!{fA!#8}71NQ<M!zm/!#924!#xq$!|8=!%4l'[Q!wF'g02c5O3O1!%4e%<Z!%4~+<d!%4~,<Z!%4~6<kQ8gQ<hQ<YQ<iQ8_!%4y%<!&3;&<iO2Q8h!%4n&<hQ3]Q!%4d-!tW&]Q!xl%!%4d3!sF%!#3s-!#>k69W!#>`'!#48-!s{/!$S&T!$Rq&!tLD:!#h},<n!#5a0!#\_+=Q!$S,&:CO4Q!$Qi'!$QG-!$H~1<!%-t$!$P|O!#@x1xfy!#@x3!$P,0:R!$Kx+!$Nh5K!z22!$NY2!%3H&!}H6p+!$Nr9i2x2K!'r4$x!%3I-!x[JS!x[?S<p!%1P%VQ!#jk%K!#8?%<gO2S<qO3S<rdS<sQ<r!#QI%<!&dS$!tV&g02cZS<t!%3[/!t^=!$mB-9[!$m3&!tq0S<u!tt$S<v!y,%w!%4&%<x!%4&1K!%4&0!tS+!y_$1K!s[%y!%4&-<w!u2/Q<tf0!sO+z!%4&/Q<vQ7sQ<vg02d7Q!tb$!#n}/I!#n}4K!#n}3p+01!'vQ%;_O1S<{!#nu0!sF'!yM+Q;`O3S<|!#npD!sa'3o!sn,!#nvB!sM$!tE-!#n|&!se'2O<Q<{!#o#+;^O2S<}!#o#L_Q<}!#4|&!z+$!#o#$_Q<}!#o#&oO4Q<|Q2\p+01!'v,-!s6&!&A?I;aO2S<~!#o81<!%;e+!#nf$<~O2S=0Q<~!#oC,<~!#oC-=0!#oC>[p!'6b$S=!#A-$!#o@<g02eHQ!$uc4`p!'1;$S=2O2S=3!#Nf$=4!$'x%!ut$=4!s1+!s<-!|>2!su%bp!#h}$S=5!|M1!#{t-!${u4!${8$!$&2+!$#J\!$zz$rO2S=6!$#?G=6!$#?1!$#;:!#~S,rO2!xA$r!#~I%f!%04$!#rS;i2y!+@5%!$5K$y!s+$!#rdZ3O2S=7!#3b1<v!#31&=!%;P$Q!%=@-<t!#5LI:1!#5L7!ui&KO2S=9O1S=:!%=e-!t+L;^!t+D;!%>24=9!%<]$=<!uG,=;O1S==!$6h-99Q=9!$6>%=!~i'!$6>'<t!%>,%=>!$7S%!+9V$Ff2f1O3S=?!,,m'=@!sC,1f0O3S=!~h$!sn'!%>C$=B!td&C!tN&=C!s],3f2O3S=D!sz'g02f9!%>NQ=@!%>N4!w&F!}>%Uf!w#$!w3;S=E!+L/%S=F!u,+Q!s<$O3S=GO!%#g6V!#70$2O2S=HO1S=I!$~x+!%>{AW!#6>$2S=JO2S=KO1S=L!%?%;;NO1S=M!#Ct6[!#CtEG!#CtI1NQ;b!vA1S=N!#?p-O!$pP12!yX$O!#C&+:P!$i]$=PO!$pF?j!$j`&=!#J&0;!'9\%!sW';l!sM&RO!%S&-2!ti$!$h\6!tX,b!s`&TO!&F{6:S!sE&U!tN0=N!tN$:@!#En[p!$Ld&CO!#_n8!tQ,!#be$S=V!#Eq2!#`#+Z!$vV$DO2S=W!ti%OO!%SW>!w$+k!w$+X!s;,oO2S=Y!v}-!$t'%=Z!v{/!~,$[!t}4=!sR&\!t}3=W!#Gp2J!#Gp-^Q<jp+01]!#GW%!+Ft4!%F^7;bO1S=]Q9IO3g02fZ!|R,=!tp$^f1fA!$RP$R!}g%g02h1S=_Q=^O1f1O3Q;@O2!sE+Q=_!}>3\p!'G6$S=`O2S=aO1f2O3Q1RQ5sQ1Sf2!+>X5!uJ%!},EO!},M!td2]p!'MG$S=bO2S=c!}J3d!#NH/=e!}M43O2S=fQ=V!}<Am!y:+g!{l1cO2S=hO2Q=P!}-15O2S=i!sw1!}-$=U!|u/!z2'!sv'dO2S=jO2Q=Z!y-%S=k!|jZE!wx+l!|mA!u\+l!u\+m!|w=]!|w%!w;$nO2S=!|9$pQ=TO4S=q!}$G!s]$r!t9&sQ=SQ=\!vZ/4O2S=!uR'=!#XR3=n!|T/S=uO2Q!#5M$S=v!|Z'a!|Z&`!|Z&_!|Z/f0!{N<^p!'Qz$S=wO2S=xO1!+]g$!&&4&5O2Q1Sf5!{U'!%:K6=!{n$!$]+,!%:K'p!'];'O2S=yO!%1B5!|w$[O4S=z!%:Q'}!$^K%=3!$^K/=!#cB/O3S={!$]\+=!'&[0W!#O>4Y!#O>7N!$?@-=!{,$|O1S=}!#OI4N!$?C5=|O2S=~O3S>0!#OTHN!#OT-N!#OTH!tP/!#OT-N!#OT%=!'2|,!u:$>1!#OTK=|Q>!s|'>!%Zc%1F!s=%!#OT&}O4Q>0!#OT%O!#OT1O!#OTK!z1%hp!$ie%2S>2!#O`1!s7$!#O`->!sM$3Q>!$?}->!$?}/>!$?}?ip!$kB$S>!'mq%!$c4JYp+01op!{$'Rp+01f!$c7~!$c7+!|_%S!{W$!%:}6={!|j&!'fz$!uN%!|g3!$}d$!%;'6!~a2ap!%&1%>!yP$6!}&0>5!#4'/>7O3Q!~#%!%;E=!%#<$O4!%;B-YQ>7Q1[Q=yf7!sq%8g02iDQ>6Q>7!s=$f6O5!u]+>8Q=z!+QM$!~3+Y!~35[!~38PO!%V?3dp!'^n%>9O2S>:O1S>;!~B5P!~B6>:O2O3S><!~?IP!~?/P!~?IP!tM-!~?/P!~?&>;!~?,!u7%=!~?L>:Q>=!~?'=!|E,:Q>=!~?&p+01@O4Q><!~B&Q!~B2Q!~BRjp!$ug%2S>>!~B3>!~B3>O2S>?Q>>!~B/>!~B0?!~B?kp!&jM$O2S>@O2S>A!~E?1!$u/F!&q>D3w!s/'QQ3{!'Nl$XQ6m!#YC'!$t]J!t_-!zJ'3}!$X_$!zH+S>BO2Q1NQ6>!}F-!'6i5!#ow$[p+021p!'6i~!'6i5p!%;h%>C!w^&L!#3B-!sN%Q>Cp!&j^%!u>-!#fV%!sp0cO2S>D!sp&!#re,S>E!#7m$!#HH1e!#HHD!#Mg1!#HHH!|}%F!#H91>G!#R]?:!#Qb-=O!#Ec'!#HA3=t!s`-!tf&>!$M_$=g!#H10<O!&nN1!#R60=!%Aj$S>H!#R67=S!t76!'5`$=X!#HJ%>I!#HJYL!wj$O!#R6A=f!tQ5!xa0dO2S>Jp!#7O$!ti%mO4S>K!#H4==i!wA29O2Q=sO4S>L!s;,;O2S>M!sb4[!vQ&NQ7YQ=Q!#QS-h!#Gw%g!#Gw%f!#QS0!'8-&1F!uy/KO2S>O!z[A!w'5!%Fb$!u\1>LQ!t~+>N!vQ3>J!{~&N!{~/P!vS'!u?S!sp%>EQ>Of!#r[&!#QGHc!xg&S>QO2S>R!|43SO2S>T!z,'RO2!u:-D!sb+U!s>+!}I%>!%o>$S>V!#u?&!#>D-ZO4S>W!#>G2\O4S>X!#>J5Q!#>J4ep!'|y%>YO2S>ZO1S>[!#>J4Q!#>J6ZO2S>\O3S>]!#>MHQ!#>M-Q!#>MHQ!tP-!#>M-Q!#>M&!$b=,!u:%^!#>MLZQ>^!#>M&^!#<P+ZQ>^!#>M,AO4S>_Q>]!#>P%R!#>P1R!z2%`!#>SA!#<~$a!#>?0@!tD,AQ>@!#>4-@!#>4/A!#>4'S>b!#>75lp!&}A$!sH%cQ1!%&=q!'2rFN!%kT3!s[F!$qX'{O3S>d!#pb&!&WrF!'0Y+0O2!s5-Q1Nf!zn-S>e!%4V0!#>X$!x:$U!%'Z~Q!}R%!}B%!yX3!yF>>aQ>bQ!x3E!#CAC!%9JD!#CcEN!s/'P!#Cc%S>f!'8Q/S>g!%9JN!u1,!'gn%Nf1Q>BO!&/2,!#CS6!#QB%\p+022p+01M!%9E~!#:o%>V!ty$PQ1Ff0f:!$&+'4!$&w%>TO2Q90Q>SO1O6Q;>p!#;F'!xk~!%1J-[!sy%!{+~!{+~!u?/!$C/$!%3f~O4!uA~!uA'fHfB!#3Z~!#3Z~!#3Z%!&#?7!'vS$!%~e&!#P+R!+tG%>f!#OyM!t]'!#Op-!#?i'1Nf0Q>eO2S>h!#Oc0!#8'+22!wO~!#OY,>Q!tg0p+01cQ>EO2S>i!#O7->!,u3,!uP'!,1P/!#:e$[!#Gm%!#OT$O2!,o+&!#\I2!%\n$!#\I'!'_<$p+01dQ>P!&6Z$!tx$`!vg'!,2%2p!%^\$!s-$R!#QV-!,~8+2OO!#be&!tG,c!,2F6p!%lZ$Q!%Y:$g!#jC%p+01Jf9f8!,1u%!#F;-d!#]Y4f!#]Y7[!#F54op!&br%>jO2S>kO1S>l!#F54[!#F56k!#]Y$m!#F2H[!#F2-[!#F2H[!tM-!#F2-[!#F2&l!#F2,!u7$n!#F2LkQ>n!#F2&n!#DN+kQ>n!#F2,KO4Q>m!~y&\!#F/1\O!#]YO25p!%oC$O2S>o!#]Y2oO!#]Y1oO2S>pQ>o!#FK-o!#FK/p!#]Y=26p!%o5$O!#hrA1F!s%-!#4b1!'SAE!$8>8>g!#5%AQQ3KQ!'SP'S>q!%9^bw!'SU0>q!%TPP!s+$!'P~1!w9%h!+&x$S!&JC$!wQ+!'QA$!%B~$4O2!#BQ<!s+$!'PE%Hp+01fp+02<fC!%,F~f3f2f1f0O:i2z3H!%IH%zi2{2H!ub%{i2|3Hc'!s3$|i2}3H!%I{%}i2~3Hk!s@%~!s+$!|M%!sE%!$Q}$!#6'$4g02jg!~W%p!$UF$!#3g&>iO2S>rO1S>s!#3X'!#r='!{K'rO2S>tO3!#3KA!t&&!sd,=!st0O2Q>sQ>t!~ZKrQ>r!~Z'rO2O<O<!#>NZ!#hw4k!s-&!%Xv02S>u!~Q3u!~Q3uO2S>vQ>u!~Q/u!~Q0v!#i+>l!s-&V!tI1!~^&!tx4mp!'T9$O2S>w!tk3w!tk3wO2S>xQ>w!tk/w!tk0x!tk?np!'Hr$!#4>A!%C2$!,4M51!,>394KO2S>y!s:'!,jT04JO2S>zO3!,>J,1!,j]$S>{!+:k$!s|3!sh'>y!s]+>z!sC'7!sf$S>|!+;S+!sf2!sR,u!+;z/!u39LO2Q>{!+<F3!s$%Q!,@0=!s+%vf6!&Do,!s2/2Q3?!,@'4!s+%!&Ec%6!'1I%6O2!sc26!sP5=!#a6$!,@5q!,>PJ2!#W$%}Q3X!,@H&!sB$2!z|$~Q!,ku/vO2S?0!s4'6O2S?1O3S?2O3S?!$JM-!#9_U?3Q3!,jl,!%N,:9O6!,@;G!vMQ!t:9:!%OACP!vU,!vJ+?0!s/'1!#W7%O3S?4!v<b4!v<2!teF!,CcN!+Bk-!#_GU>dQ3XQ>}!#_G3!srV?2Q3KQ>~!#`;PN!ui$!'kp&!%qg$!'j8V!s+$bi304__x6pB013!#;-$!%RT%i314__p3!s@$1!#6S?e!,C[-5!,D%$3cO2S?5!#89,?5Q1KO2!$&I$!s[&9!s[&2Q2;f3Q1Nf4Q40O2O2S?6!sb/6!#8u,f2!$Kp$?!sp%5s!#94%1Nf3!#:V+f8O3Q1SQ1Nf7f8O2f6!sf+5f6O!&Oc2!s+5!#Bd7!s+$bpB1!vL$!%Ta+!s8$1f0!#;C%!#Gm-4!#:]%^!#<B33d!sU7!sR$!sH%f5p!$:n%24Q2Of7!#@@%`O1f6f8f=f>!#@O$>!xZ$!#D7$!#D14yi323z!,ph$32i333H!s3&!#|x$!#Ze[O?!#S%%Kp!#|/%;B!s5/O6Q1NQ>!#@W,!#Rk+!s+$!%g-&343Hb'!z%$4i353Hfw!s3$5!$S>$!$S<'101!&cL+!%g8'ni362!se&6!&Rj>9!zS$8O!&R^-!,dW0p+01Z!$FnET!#}LL;N!#t01?9!#}>6=YQ!$N}$!tJ'!#~X1;!$Nl%!$M%$!$Ky2!$En$Z!$En/!$L&0?9!sf%!$Ku%!#|DY!'ZW$O!#|D8!$Pn1!#|6/Y!#W&$CO2S?:!tX%@O!$OC5=QQ=rQ=RO4Q!$Sr'=!&{V3?:!|[1Q:G!#yV-]!#yV%\!#yV%!,hK/Q9P!#37%8|Q=_Q;NO1!$\t'3S?;!yT/=]!yA,!$]/+!sD+M!y_-!sz0b!sz/!$[N'kRS?<Q;Nf?!%hp%?;!#Z$/Q!#Z$4S!#Z$7H!#Z$-=`O2S?=O1S?>!#Yq4H!#Yq5?!'DM$??!#YqHHO!#Yq,H!#YqHH!tM-!#N'-H!#Yq%?>!$Ce,!u7$@!#YqK?=Q?@!s|&?!#w_+!s=$!$Ce&wO4Q??!#NA%I!#Yn1I!#YnE=|!#L?1!s7$!t8%=~Q=|!#:=,=|!#L4-=~!#L48>QO!#L$CQ!#Kt>7Q38!,bcO!#gW&4!&gJ8f4Q3>!s,%!sb5?!s\0!s2:O!&h2f<PO2!#CN/S?A!#B7Ag02li!t#8?AO6!#Bt_!#FQ+!#Is$lO2O3!#\Z/!t,,[!#BY]!-1;3!#@&$!$Io$Q3~Q9O!#3w&SQ3cf2O2S?Bf7!#@:Q!&iC+!$S/->4!,Uv$r!#7<$Sp+01iQ2Of?fCp+01DO8!u9$!#\Iw!s+$nO!&h411!&h4&1!&h42!s+$x!s+$`!s2-x!s>1012xQ!$kn%p!$lU$!$~Z:<x!%~X1!$}E-<y!%~X-!$},-<z!%~X0<vQ!$qA,=8!%~X1=:!%~X-=;!%~X4=9!%}E$?!%~X&==!$oh-;D!$o;+?!%~S3=>!$q=$=?!sU%S?DQ=A!sC'B!t$&!&IA%Q?EQ=D!#9~'mM!$nNC!'vM$!%~7&?D!yc$!%~7&=FQ=G!u`&!#;:'=H!#;:-Q!#;m-L!#<3?I!sD,S?F!sz1K!#<64Q?<Q=Hf<O!$6A0M!#<&4O!#<&7D!#<&$9dO1S?G!#;w4D!#;w/9fO3S?H!#;oHD!#;o-D!#;oHD!tE-!#;o-D!#;o&G!%q,,cO2S?I!#;oK9dQ?I!#;o&I!#:?'!s=$!#;o&sO4Q?H!#;o%E!#;o1E!#n_K=wO2S?J!#;z1!s7$!tC%!#?`%JO2S?!s-$!#OD,J!#<,-?K!#<,89oO2S?LO2S?!#ZW$!#nME!#<0'>|!#;}G!#]D%4!s65?O4!#^K,!#<B$!sJ3!#]xJ!#U6E!#;Q+N!#:le!#:i$49O2Q?0!#:l$!#:|%<!&','!t5+?N!+A_dP!zM$!~g%?BQ?7!#:NF!#~o$Op+01eQ2!#:R4Y!#:R'f?p!+i|~!$,z%?F!$gA8!{:$!$gA:A!th%2S?OO!#~j5Sp+01RO4S?!+X2&Eft!$gA&K!$gA0J!#LR/3S?Q!$gA,J!#5S/N!#5S4P!#5S7E!#5S%iO1S?R!#5S4E!#5S0jO3S?S!#5SHE!#5S-E!#5SHE!tE-!#5S-E!#5S&R!#5S,hO2S?T!#5SLiQ?T!#5S&T!#5S+iQ?T!#5S&tO4Q?S!#5S%F!#5S1F!#5SE?L!#5H2L!#4w+MQ?L!#5=-L!#5=/M!#5=8=!#|^C!$fR0Pp!#x`%!z9%Ip+01]!$fR~!$fR,!'=G%=J!$fR8?Q!{{&@!%,h%!{u4Rp+01Q!$fO6?8!&O[0c!{s/S?UO3S?VQ!|s%!$f5=Tp!&b-$S?W!$f8-!&xK/?OQ?VO4S?XQ:8Q?8Q?UQ?O!&zO/?XQ?P!&zOFp!%%H&AO!&zU&;N!u@1h!~53YO4Q?W!&zU2?Y!u1%!&zU@p!'$=&BO2S?Z!tA'b!tA0;a!tA1!&z[6U!vL$!&z[/?Z!s?$!#3'+!t<$!,S<$!#JV$V!sB&!t]&!#4u%a!#4u0`!tK1!s^'!$Vg-!'1Z%2S?[!s;$!#_v0_!$^DER!#_vL=x!#_v2\!#_v7tQ=Q!#_v/s!t20=x!sR$=\O!$]h/6!$]h7!%$'$!#`$'!$}20?\!sp%T!#`$8!&x}-!%$J1!#_H/^!wZ%HO2S?]!sx%P!#_H6>HQ=f!%$R$!%$l'!%$R11NQ?]!#_H1!%$\&!#_H$b!&l-%a!#_H%`!$Yx4S?^!&w3+XQ?^Q!&w-1!%,-,!%%XTp!+H>%?!&}B&O4S?`Q4uQ=qO4S?aQ4yQ=vO4S?bO4S?c!t|%!u+%!%#85S?!,pS%p+025!&sq524p+023!&sq'22Q=!%]:'!&sq$=bO2S?eO2S?fQ=jQ=uQ=e!&ss+np!$%i&lp!$lP&jp+01iQ?_p!$y<&!&u$$p!$Zq&dp!$]%&b!&ss$a!&p3%!u:8gQ!&sn-!uk:O6!w??!vc%!zg2?fO2S?h!%+P$?iO4S?j!w#,kO4S?l!tk8!&sn;!&sb$!tp5!&sb$!st5!&sb$!vE$_!&lq&r!si6!&sV$!sf2!&sV1!&sJ$!s_,O3!sZ1!#4S$!ta&!&mZ$!&s>$!sY&O2!sV-O!&s>0!&s2$?cO1!sJ%!#6\$a!t%%!sI&!&r~&?cQ?lQ:w!&od%!&r`'!w[$O3S?mQ?mQ?bQ?kQ2=Q:zQ?m!&p:4?!&rT/!w^$O3Q=vQ=v!&p:2?!&rH+?jO!&rH0:|Q!&r4$?aQ?jQ!&qx4!y/$O3S?nQ?nQ=qQ?i!td${Q?n!td5=mQ=p!td+=mQ?hO3Q=TQ=T!td3=mO2S?oQ?oQ=pQ?h!s|$|Q?o!&qx-!&qp$=oQ?fQ!&q\4=nQ?eQ;4!#G;/!zj$p!#G>2VO4S?q!#GA5K!#GA$?LO1S?r!#GA4K!#GA/?MO3S?s!#GAHK!#GA-K!#GAHK!tE-!#GA-K!#GA&r!#GA,oO2S?t!#GAK?LQ?!+uj&?t!#Ei+LQ?t!#GA&zO4S?uQ?s!#GD%L!#GD1LO1O2S?v!$d[BZO2S?w!$8%0Z!tA+>\Q>Z!$7v-Z!#GJ->\!#GJ'S?x!$7y5fp+01!$m:%S?yQ!#G\=!&vR,Vp+01l!$yA~!$yA,!zY$O3S?zeQ?z!&vR0=T!&v1'!&vG,=v!&vG4aO2O8Q!&v<0`!s:%!&v1/_!s:%!&uy+?dQ?gO3efyQ=bQ=c!#:6+!|%%!{q%!xW3!xE>?wQ?xQ!w2A;:Q!&s<,!w5&!'@k$!w6~!&s?3=c!#E`0b!#HH2{!#Tv/!#G3+X!&s?8?{p+01W!&s?0=b!&s?-=b!vv~!#O`1!vv-p!#Y/&c!#O`~!#O`,!&Q6%=b!&sE5=c!&sE,?[Q;=!$d~%!,w-%!z7~!$be,U!sy%!$\#~!u?~!u?-Tp!$|t$!u?}!#II$X!&qf'?[f1O6Q=l!$1E%!%Je&O!-j%$s!s+$!&qSC!s+$!&qM$!#qsGn0112A01!%yK$!sz+xi372b0pB2137ODODODi383sfE!s9$8OD!s-%!sS$mi392Hc!s8$9!s8%!tI-!&rp;!tI:m!tC'Q7nf`O6!t9'ODQ1QQ1BQ7>O2g02mmQ7=Q!,TB07<Q!+Vo$!+V_$!+SZ/!+SK=7|Q7}Q!+R8@!,O=,wp+01Nfhf!#_4$!~[~!~[-7<!~[%7<!,O=+!$7R$!#Tf0@Q7BO4eODi3:3sfA!v[$:!s+$8i3;2R!vm%;!t-$`i3<2RG!s8$<!s>%OD!-1#/yQ1hQ!-&v8O7O4ei3=2L!uY$3=i3>3LZB!s3$>i3?4SSP2pB013?i3@4SSP1!s4$@!$8n>0!td$A3VAA!sS$A!sSEB2BY!sR$B!sREC2ST!sR$C!sR+1!sR;D4FRhi!sT$D!sTEE2WM!sR$E!sREF2MU!sR$F!sREG2MI!sR$G!sR=i3H3FI'!w@$Hi3I3Hlt!s3$!s`$!-vQxi3J2IH!th$J!s8$Df1fBfAf@f?fWfVfU!$i0+f4f2f0OC!z3$!$^>$D!tb-^p!thFi3K2Hp!t>$Ki3L2F!v4%L!st$!/Dj$_!s+$rp!u$:!s+$[i3M1Q!sa$!#pY$vi3N2fc!s8$Ni3O2Ft!s2$Oi3P3x3!zq%Pi3Q3x!$H:$3Qi3R3x!tr%3Ri3S3x!u,%3Si3T3x!u@%3Ti3U3x!uY%3Ui3V3x!wP%3Vi3W3x!$_3$3Wi3X3x!$_F$3Xi3Y3x!$_Y$3Yi3Z3x!$_l$3Zi3[3x1!tC%[i3\3x1!tC%\!u=$!wz0i3]3x1!s_%]i3^2x!ta%^i3_2!$JV%_i3`2!/:2$3`g02oV!-c?<!/vw~!/vw~OUeo").
Qed.
End PrintfCore.
End CANSEC1.
