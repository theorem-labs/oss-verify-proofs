(*             (            ,    ): walk pcs as printf_common / internal_strnlen + offset (byte-equal functions), one register
   value as AddrAU.a__ZL13printf_commonPvPKcS__3, and FIMG's 11-15 image bound in the approved span form
   `AddrAU.img_lo <= FMT /\ FMT + L + 1 <= AddrAU.img_hi`; FBL's 11-15 image bound as AddrAU.img_hi; the walk's stop pc
   (the callee entry) as AddrAU.f__ZN11__sanitizer15internal_strchrEPKci; the comments' 39 addresses as symbol+offset (they
   named a layout 0x1c8 above the code's pcs: the epilogue's and loop head's comments against the code's +0x8ec / +0x114;
   written at the code's offsets, 23 of them equal to a pc of this text); Require AddrA and Import Lib.AddrEval (the addr!
   notation of the pc forms) added; the one stop pc inside a lazymatch pattern bound first by `let hd10c := eval
   vm_compute in (..)` (addr! is not allowed in a pattern; the form of the AsanW sibling I_pcgWalk);     speed: the SHH
   assert keeps only H6 (`RHI <= KEND`) before its unfold / div_mod / lia (122 s user without it); C2N's and C1N's first
   lias try a cut-down context first (pcgH_keep_arith / `clear - R C2N`), the 11-15 lia the fallback *)
(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 205a9af0408ee28e16c5bf87851ba812 *)
(*         (B7 AFPR gap 5 = (d),           , DEV): mmap-port's AsanW/I_pcgWalk (unchanged there) with a %s argument
   allowed in HighMem:        's D6A/PcgHStmtA.pcg_stmtH, proved as pcg_proofH. Against the original: the read check
   rchk and the %s step L_cstr take 65536 <= S and S + N <= 2^47 in place of the image bound (the shadow reads, the
   overflow test and __asan_region_is_poisoned hold at any application address), L_cstr takes the string's footprint,
   the %s step L_dir takes pc_argH (the image case as before; the HighMem case above the entry sp, so the frame window
   misses it), the loop and the entry take pc_argsH. The rest is the original, word for word. NEW.
   The original's header:
   mmap-port ((d), printf_common on ASan): the walk of ASan's printf_common(ctx, format, aq) (_ZL13printf_commonPvPKcS_+0x0) on any format
   Common/PrintfL models, piece by piece, for I_printf_commonGP: the entry (strlen, the read check of the format and
   its NUL on all three paths: the two shadow words, the shadow bytes, __asan_region_is_poisoned), the loop head
   (memset of the directive), the literal run, the end of the format and the epilogue. Built on u2's
   AsanW/I_printf_common (whose lemmas cover a format of at most 62 bytes with one directive and no flags); this file
   takes any length. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import StrFun Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import RtCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import ShadowTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_irt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_rip. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import I_printf_lib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import I_atoll.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require I_pcgModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import I_printf_commonG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import PcgHStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_I_pcgWalkH () := KReplay.lz_vm "#%;#I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<3nat!sE>4lis!sF0!u?4Z00C>9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr23D6A:I_pcgWalkH7CANSEC13PCW3INVC9!t4Z3Lib4Step8rw_cellsC<!u#h5AsanW4AImg5asegsC56Stdlib6ZArith6BinInt1Z3addC!yF@;bv_unsigned!yM>Z03!y$G1K!x?A2I!vk_5Cells4cell00K!spk2!v?A7Z_to_bv!v;@1!t\l1!t6@2!t6l4!spl5K!~B@2!sEA1C!sE+5Lists7ListDef6repeat!ygB1!~b~!~b'segC!u:<appI!u8;Forall!#5<35Logic3and00!}p<2leC!s]8not!sv82eq00!#3go7I_atoll4dval!#5\[4LibA5ExecF4evtF!#6M_6MState2MS!xf~!xf&5lr!#6Y>6of_nat!wk23Nat!#6s$!yG:6length!{=<!#<$&2!vF`8PropExec7seg_rom!yI:x00C!~fe:cells_size!staFrame3stk!smf5munch!#?G<prod!#A`-!sF81!tWgwmono!so`3Mem7mem_inv!w$gmkR!#>q<sub!|k~!|k'BL_ok!t6~!t6&2BL!#4hf8rng_sub'C4!vU&9micromega;ZifyClasses7rew_iff!sMB5mkrel!#8-77iff_sym!wf34Znat5Nat2Z7inj_iffK!#8U:1!sc>9is_nonneg!xp<>pow_po!sND2lt!y\=pow!#3z74True!#;>=:pow!tG&I!vc5:ZM!vn,!s_$!x?$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#4|<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op2!wg8!sp24!sIE!#KC=!v=$!uuG5!t5E3!wk<8B!sm&!sH6!zx-CZ!sT$Checker_sou!xH?bool!#:F>!sF$1!t@A=!t@0C!{8<4find!#6-f3rng!#8'~!#8'$8seg_cons!uH+!#HO$4List9nth_error!#BJC!#Jc~!#Jc%:fmt0_range!#5m2Peano2le!#Wv~!#Wv&7fmt_rdZC!#\yYov_read_bytes!#@ac2wa!#:H=6inj_le!#3HH1!#<;78eq_ind_r!#Gsh6v_addi!#V-@9bv_!#YE&!#`7B1!sqAD!#Vy%_obligation_1!x%;5!wq$7Prelude4zext!t+A:bv_extract!#Vr=N01!yCK6BvBase@le!y6%_to_word!#>&;9add_assoc!x+86!x+%C3!u<%7tactics<f_equal_help!zBd3zxb!skdAzext!vk'!us$!uj<7add_0!zPb4StepD!#`E&_!y='!#`{C6!sK'!yYHsext!|Gi9b_add!sveStepFast<sf_load_goal!z{,!#Yu82!#:of6acc_in!sqb!u6$=rng_acc_litZ'K!#=O?!#Fc/!#B'D5Psatz06!sOK2!tLN!#AtF3!wRC1!v_g<sf_evtF_stepK!{2@5Instr5instr06!sRHmsiz!#i??bool02K!|RItree!sSQ1!#=2Y:fetch!#6o$!shY8is_ecallI!vrM0!#3RADecodeC:d!s-$_any!~`i?sf_install!~h$K!uiY>!#vZ&result01!uqA3Sem4core00K!sOJ!#=FI9bvmap_se!#5xi7sf_refl!|~gAeff_fp!#6p$intro!usE3eff!~Li;sf_acc_conv!#Ck;trans!#YF8!#>l%!#?H;symK!#WO<!x,B3Sem2w!#dr`!#iJ%6w0_lit!t>E5alu64!#4zGaluop!#cKa!#=['8alu_addi!#6qM8!{4i8sf_congT!tIN5!sRG;branch_cond02!#k{;4negb!~#I6bv_eqb!unq1!#Aml!ug&pc!#`I<!u5c7ZBridgeBinr64!$#D'!{D$!s~g6zr_lit!#P#H!#ZoE7!~z85proj!#YN+4Bool!s'$=negb_true_iff!#I_<eqb_neq!#<{Zstore_ok!sfZ<write_to_mem!#O$Q=Z_to_!#O,&!wz`3Mem3le!{#a4Step=wa_of!#LZ&!sveD!$0c&_!w0'_a!z^a!#uc$7cell!sqi5c!#vQc!ua$>!uX%!#TC$1'!#3Sh=sf!vX&!#NC$!#7?K7!tNi@!#D0,!tV$!#?SfB!#@y%!uO%intro!wEf!z$+bou!#e6]!zy,!#xY%!tu&c!}]e!s}$A!{x4!{&f6!tlk!vd,write!tif8!}`$up!wXa3Tac5dfact!#S#E6!$&f8or!$&fa3Tac?!x|&tx!#Hs%!swc4ib!#s;$!u%63an!$%Tb!vW$ib!y}c3Tac9!uq+!sqdB!y}+frame!#@Cc9StoreFast@!t$2n!tzd6wds_okI!wLdwdesc!$AIa!so-!y-e>munch!~H%_w!}Wa!$-r$;wmono!#3Be!x?,;stk!tq&n!#K3S5!#JmLltu!#H{<ltb!sC<4la!#9ea!#HA&A!#I;-_!s}$!$:v;ltb_!$+H,5!sE$8PeanoNa!$;#+!sF>!#jB&!$-_9x!$-_4!tL1g!$A189False_i!u3>4one!$=I=modulo!#o6<land_!si@7div_mo!tP=3mul!sC=div!sC<=mod_po!#?L&!sM@neg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#gsM3!#hpJ!$'}>3Pol!#he7!sp85!sOK7!#=^E7!#PdD5!#>%75!zB$!#>+]6Common:Stdio_pure=!}R/8!#Qg5>negb_f!{c%!#Qh=6eqb_eq!$#l~!$#l%seg_app!$;+A6mkapp2!t~3!$:h2add!u%~!u%&=fmt_seg!#Rqi8!#NJ$!#P4]!xv&<F_fmt_fp_lib2zb!$Rl:3map!$/L67map!wQ$!uH_!#cH%;lit_ad!zF$!#OvM3!tJ`!#Ov':sf!#g,$MR!swi7sf_btg!wi]!$D--evtF_cut!$Sgw;i!s,$_pos!t/~ll_spec!y@g<!#aJg4Spec6Prelim7z!$Rv$!tlaExElim9ex_elim_7!ubg6ret_pc!#FAe3ivl!#H$dcall!#P3+!#JZc!#P3$!#Qtd6ibs!#Oqf8!uV'!w7fB!#7L&!#3_$port!s|f=disjoint_from!#6wg!yy%_even!#sFElow3!$[e`!#fT%4!sk`!#by44'!$'$M3!u8d:!#39$_le4!$WW~!$WW%L_dl2!#7Do5F_irt9fin!$B/$!t'p<I_printf_lib5B_JZT!$jI~!$jI%lmb!#<]aStepFD!$I2'_some!#LY%!#H^1!$G^%t!#AM6!y1'app!#EU=!$E8$!$;&i7v_aui!#w>=6shiftl!}&eF!$>76_r!$EmDconca!uekb!ue%!#DWM!|Lw<istrchr!#Art!t-2spec!}W}9jz!$Df$s!t2}7jzt_noz!#BAo3!w:v;!w:'r!#Nha!#>D%!#f6'!#>D'!#`|S1!#:wM4!#=1f!$0Gi@!#x3&8_direc!$9Ti=sf_addr_zto!#}ba!sz+6!sz$1!#>Tm8!#WFA;!$ks%_re!$9P9!sC%fl!soB3inj!sI68ZifyInst7Inj_Z_Z!$m+DappC=!|_h!#=<98le1!#\V$!#>K~13PCW!#69'none!#<t=8inj_succ".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(*             (    speed): keep only the Z-arithmetic facts (and their negations / disjunctions) before one lia; the 11-15
   lia stays the fallback of each first [..] *)
Local Ltac pcgH_is_arith T :=
  lazymatch T with
  | ?A /\ ?B => pcgH_is_arith A; pcgH_is_arith B
  | ?A \/ ?B => pcgH_is_arith A; pcgH_is_arith B
  | ~ ?A => pcgH_is_arith A
  | @eq Z _ _ => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac pcgH_keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif pcgH_is_arith T then fail else clear H
         end.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= acc_hint_shadow.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.
Local Ltac solve_load ::= first [ solve_load_guarded | solve_load_image ].
Local Ltac solve_store ::= solve_store_guarded.
Local Ltac mem_after_store ::= cbv beta; try rewrite le1_unsigned8; mem_after_store_fast.
Local Ltac zs ::= zstep; norm_sub.
Local Ltac if_litF := lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota end.

Module PM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.
Module MD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.I_pcgModel.

Section CANSEC1. Context {rc : runConstT}.
Lemma le1_lit8 : forall z, (0 <= z < 256)%Z -> le1 (Z_to_bv 64 z) = [Z_to_bv 8 z].
Proof. intros z Hz. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 z Hz) at 1. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le1_zxb (Z_to_bv 8 z)). Qed.
Local Ltac mem_after_store ::= cbv beta; try rewrite le1_unsigned8; try (rewrite le1_lit8 by lia); mem_after_store_fast.

(** format_get_value_size(c, lm, 1) (_ZL21format_get_value_sizecPKcb+0x0) for c in "diouxXn" and lm[0] = 'l': 8 (u2's fgvs_spec is lm[0] = 0: 4) *)
Definition fgvs_post8 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 8) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).

Lemma fgvs_spec8 : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (c : Z) (idx : nat) (LM : Z),
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte c B_DIOUX = Some idx -> (0 < c < 256)%Z ->
  rw_cells asegs m LM [C1 (Z_to_bv 8 108)] -> (bv_unsigned sp <= LM)%Z -> (LM < 2^64)%Z ->
  rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG LM 1 ->
  evtF asegs RNG (fgvs_post8 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 LM) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f__ZL21format_get_value_sizecPKcb) fc None m (seg_rom asegs)).
Proof.
  intros until LM. intros MI ST LO HF CR LMC SEP LMH RSTK RI RLM.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption).
  assert (RSTK' : rng RNG (bv_unsigned sp + -32) 32) by (eapply rng_sub'; [exact RSTK| lia]).
  carve_frame 32%nat ST.
  do 11 zstep. zstep.
  call istrchr_spec; [ eassumption | apply dioux_bytes; assumption | exact dioux_noz | reflexivity | exact CR
                     | rewrite unsigned_lit by lia; eapply rng_sub'; [exact RI | cbn; lia] | ].
  unfold istrchr_res. rewrite HF. rewrite unsigned_lit by (unfold S_DIOUX; lia).
  zstep. if_cases K1; zify_cond K1.
  { exfalso. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte_Some in HF. destruct HF as [HF _]. cbn in HF.
    change 18446744073709551615%Z with (Z.ones 64) in K1. rewrite Z.land_ones in K1 by lia. rewrite Z.mod_small in K1 by lia. lia. }
  clear K1. zstep. cbv beta. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zstep. zstep. zstep.
  try if_litF.
  do 6 zstep. try if_litF.
  do 7 zstep.
  release_frame FR ST (bv_unsigned sp). finish.
Qed.

(** __sanitizer::internal_strnlen(s, k) (_ZN11__sanitizer16internal_strnlenEPKcm+0x0, a leaf), k >= 1, on a NUL-terminated string: min(|s|, k) *)
Definition istrnlen_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) (v : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists a1 a2 a3,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom asegs)
    /\ munch [] m m /\ wmono asegs m m /\ mem_inv asegs m.

Section Strnlen.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (str rest : list byte) (k : Z).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis STR : bytes_at asegs m (bv_unsigned a0) (str ++ (Z_to_bv 8 0) :: rest).
  Hypothesis NOZ : Forall (fun b : byte => bv_unsigned b <> 0%Z) str.
  Hypothesis A1 : a1 = Z_to_bv 64 k.
  Hypothesis HK : (1 <= k < 2^63)%Z.
  Hypothesis RR : rng RNG (bv_unsigned a0) (Z.min (Z.of_nat (length str) + 1) k).
  Notation A := (bv_unsigned a0).
  Notation len := (Z.of_nat (length str)).
  Notation POST := (istrnlen_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 (Z.min len k) m).

  Lemma istrnlen_loop : forall (j : nat) (i : Z) x2 x3,
    Z.to_nat (Z.min len (k - 1) - i) = j -> (0 <= i <= Z.min len (k - 1))%Z -> x2 = a0 ->
    evtF asegs RNG POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 i) (Z_to_bv 64 k) x2 x3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer16internal_strnlenEPKcm + 0xc))) fc None m (seg_rom asegs)).
  Proof.
    pose proof (bytes_at_bound _ _ _ _ STR) as AB. rewrite length_app in AB. cbn [length] in AB.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
    induction j as [|j IH]; intros i x2 x3 Hj Hi ->.
    - destruct (Z.eq_dec i len) as [Ei|Ei].
      + subst i.
        pose proof (u8ro_read asegs m A _ len (Z_to_bv 8 0) _ STR
                      ltac:(rewrite nth_error_app2, Nat2Z.id, Nat.sub_diag by lia; reflexivity) ltac:(lia) eq_refl) as RD.
        do 2 zstep. cbv beta. zsimp. fold_lits. zstep. if_cases K; zify_cond K; [|exfalso; clear - K; cbv in K; lia].
        zstep. unfold istrnlen_post. replace (Z.min len k) with len by lia. finish.
      + (* i = k - 1 < len: the byte is not NUL, then i + 1 = k *)
        assert (Ei2 : i = k - 1) by lia.
        destruct (nth_error str (Z.to_nat i)) as [b|] eqn:E. 2:{ apply nth_error_None in E. lia. }
        assert (Hb : bv_unsigned b <> 0%Z). { rewrite Forall_forall in NOZ. apply NOZ. eapply nth_error_In; eauto. }
        pose proof (bv_unsigned_in_range 8 b) as Rb. unfold bv_modulus in Rb. change (2 ^ Z.of_N 8)%Z with 256%Z in Rb.
        pose proof (u8ro_read asegs m A _ i b _ STR ltac:(rewrite nth_error_app1 by lia; exact E) ltac:(lia) eq_refl) as RD.
        do 2 zstep. cbv beta. zsimp. zstep. if_cases K; zify_cond K; [exfalso; clear - K Hb Rb; lia|].
        zstep. zstep. if_cases K2; zify_cond K2; [exfalso; clear - K2 Ei2 HK; lia|].
        zstep. zstep. unfold istrnlen_post. replace (Z.min len k) with k by lia. finish.
    - destruct (nth_error str (Z.to_nat i)) as [b|] eqn:E. 2:{ apply nth_error_None in E. lia. }
      assert (Hb : bv_unsigned b <> 0%Z). { rewrite Forall_forall in NOZ. apply NOZ. eapply nth_error_In; eauto. }
      pose proof (bv_unsigned_in_range 8 b) as Rb. unfold bv_modulus in Rb. change (2 ^ Z.of_N 8)%Z with 256%Z in Rb.
      pose proof (u8ro_read asegs m A _ i b _ STR ltac:(rewrite nth_error_app1 by lia; exact E) ltac:(lia) eq_refl) as RD.
      do 2 zstep. cbv beta. zsimp. zstep. if_cases K; zify_cond K; [exfalso; clear - K Hb Rb; lia|].
      zstep. zstep. if_cases K2; zify_cond K2; [|exfalso; clear - K2 Hj Hi HK; lia].
      eapply (IH (i + 1)%Z); [lia | lia | reflexivity].
  Qed.

  Lemma istrnlen_body :
    evtF asegs RNG POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer16internal_strnlenEPKcm) fc None m (seg_rom asegs)).
  Proof.
    pose proof (bytes_at_bound _ _ _ _ STR) as AB. rewrite length_app in AB. cbn [length] in AB.
    subst a1. zstep. if_cases K; zify_cond K; [exfalso; clear - K HK; lia|].
    zstep. zstep. apply (istrnlen_loop (Z.to_nat (Z.min len (k - 1) - 0)) 0); [reflexivity | lia | ].
    try rewrite Z_to_bv_bv_unsigned; reflexivity.
  Qed.
End Strnlen.

Lemma istrnlen_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (str rest : list byte) (k : Z),
  mem_inv asegs m ->
  bytes_at asegs m (bv_unsigned a0) (str ++ (Z_to_bv 8 0) :: rest) ->
  Forall (fun b : byte => bv_unsigned b <> 0%Z) str ->
  a1 = Z_to_bv 64 k -> (1 <= k < 2^63)%Z ->
  rng RNG (bv_unsigned a0) (Z.min (Z.of_nat (length str) + 1) k) ->
  evtF asegs RNG (istrnlen_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6
                    (Z.min (Z.of_nat (length str)) k) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer16internal_strnlenEPKcm) fc None m (seg_rom asegs)).
Proof. intros. eapply istrnlen_body; eassumption. Qed.

Section PCW.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z)
            (FMT : Z) (fmt : list Z) (FRLO FRHI : Z).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2320)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis LAY : rt_layout m.
  Hypothesis A1 : a1 = Z_to_bv 64 FMT.
  Hypothesis FB : bytes_at asegs m FMT (zb fmt ++ [Z_to_bv 8 0]).
  Hypothesis FC : Forall (fun c => 0 < c < 256)%Z fmt.
  Notation L := (Z.of_nat (length fmt)).
  Hypothesis FIMG : (AddrAU.img_lo <= FMT /\ FMT + L + 1 <= AddrAU.img_hi)%Z.
  Hypothesis FSH : shclean m FMT (FMT + L + 1) FRLO FRHI.
  Hypothesis RFS : rng RNG (shad FRLO) (shad FRHI - shad FRLO).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).

  Notation W := [(bv_unsigned sp + -2320, bv_unsigned sp)]%Z.
  Notation SAVES := [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
  Notation PAT := 12297829382473034410%Z.
  Notation POST := (printf_common_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m).

  (** the frame while the loop runs: the saved registers, the low cells (the ctx and the stack-trace buffer pointer),
      the unused stack between, the stack below; memory changed only in W *)
  Definition INV (mc : word -> option byte) : Prop :=
    rw_cells asegs mc (bv_unsigned sp + -104) SAVES
    /\ (exists cs, rw_cells asegs mc (bv_unsigned sp + -2240) cs /\ cells_size cs = 24%nat)
    /\ stk asegs mc (bv_unsigned sp + -2176) (bv_unsigned sp + -104)
    /\ stk asegs mc lo (bv_unsigned sp + -2240)
    /\ munch W m mc /\ wmono asegs m mc /\ mem_inv asegs mc /\ rt_got mc /\ rt_shbase mc /\ rt_layout mc.

  Definition BL : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2320 /\ 17594333495296 <= lo /\ bv_unsigned sp < 2^64
     /\ AddrAU.img_lo <= FMT /\ FMT + L + 1 <= AddrAU.img_hi /\ 0 <= L)%Z.
  Lemma BL_ok : BL.
  Proof.
    unfold BL. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R.
    destruct ST as (L0 & _). unfold KHIGH in KLO. lia.
  Qed.

  Lemma NOZ : Forall (fun b : byte => bv_unsigned b <> 0%Z) (zb fmt).
  Proof.
    unfold zb. apply Forall_map. eapply Forall_impl; [|exact FC]. intros c Hc. cbv beta in *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. lia.
  Qed.

  Ltac hide_sec :=
    change (?P) with (sf_hide P) in MI; change (?P) with (sf_hide P) in ST; change (?P) with (sf_hide P) in GOT;
    change (?P) with (sf_hide P) in SHB; change (?P) with (sf_hide P) in FB; change (?P) with (sf_hide P) in LAY;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO.
  Ltac inv_open H := let cs := fresh "cs" in destruct H as (FRT & (cs & FRL & FRLs) & STM & ST1 & MU1 & WM1 & MI1 & GOT1 & SHB1 & LAY1).
  Ltac prep IV :=
    inv_open IV;
    let B := fresh "B" in pose proof BL_ok as B; unfold BL in B;
    assert (RSTK' : rng RNG (bv_unsigned sp + -2320) 2320) by (eapply rng_sub'; [exact RSTK| lia]);
    hide_sec.
  Ltac inv_close :=
    split; [eassumption|]; split; [eexists; split; eassumption|]; repeat (split; [eassumption|]); eassumption.

  (** a format byte, read in a later memory *)
  Lemma fmt_rd : forall mc (i : Z) b, mem_inv asegs mc -> munch W m mc ->
    nth_error (zb fmt ++ [Z_to_bv 8 0]) (Z.to_nat i) = Some b -> (0 <= i)%Z ->
    ov_read_bytes asegs mc (wa (FMT + i)) 1 = Some [b].
  Proof.
    intros mc i b MIc MUc Hn Hi. pose proof BL_ok as B; unfold BL in B.
    eapply u8ro_read; [| exact Hn | exact Hi | reflexivity].
    eapply bytes_at_transport; [exact FB | exact MUc |]. rewrite length_app, zb_length; cbn [length disjoint_from]. lia.
  Qed.

  Ltac br CC := let K := fresh "K" in if_cases K; zify_cond K; try (exfalso; clear -K CC; lia); [clear K].
  (** a branch side that contradicts its condition K, the masks and the 2^64 wrap undone *)
  Ltac kz K := exfalso; try unfold S_FLAGS in *; try change 18446744073709551615 with (Z.ones 64) in K;
    rewrite ?Z.land_ones in K by lia; try change (2 ^ 64) with 18446744073709551616 in K; Z.div_mod_to_equations; lia.

  Ltac norm_stk H tgt :=
    lazymatch type of H with stk _ _ _ ?hi =>
      replace hi with tgt in H by (cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia) end.

  (** the epilogue, _ZL13printf_commonPvPKcS_+0x8ec: any directive cells *)
  Lemma L_exit : forall mc dcs, INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcs -> cells_size dcs = 40%nat ->
    forall y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31,
    evtF asegs RNG POST (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                              y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                          F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x8ec))) fc None mc (seg_rom asegs)).
  Proof.
    intros mc dcs IV DIR SZ. intros. prep IV.
    do 16 zstep.
    pose proof (stk_release _ _ _ _ _ ST1 FRL ltac:(lia)) as SK1. rewrite FRLs in SK1. norm_stk SK1 (bv_unsigned sp + -2216)%Z.
    pose proof (stk_release _ _ _ _ _ SK1 DIR ltac:(lia)) as SK2. rewrite SZ in SK2. norm_stk SK2 (bv_unsigned sp + -2176)%Z.
    pose proof (stk_merge _ _ _ _ _ SK2 STM ltac:(lia)) as SK3.
    pose proof (stk_release _ _ _ _ _ SK3 FRT ltac:(lia)) as SK4. norm_stk SK4 (bv_unsigned sp).
    replace (bv_unsigned sp + -2320)%Z with (bv_unsigned sp - 2320)%Z in MU1 by lia.
    finish.
  Qed.

  (** the read check of the format and its NUL, [FMT, FMT + L + 1), from _ZL13printf_commonPvPKcS_+0x5c (strlen returned L) to _ZL13printf_commonPvPKcS_+0xa8:
      L >= 64 goes to __asan_region_is_poisoned; otherwise the two shadow words, then (either nonzero) the bytes *)
  Definition FK (Q : machine_state -> Prop) (mc : word -> option byte) : Prop :=
    forall (mc' : word -> option byte) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
      munch [(bv_unsigned sp + -2320, bv_unsigned sp + -2240)] mc mc' -> wmono asegs mc mc' -> mem_inv asegs mc' ->
      stk asegs mc' lo (bv_unsigned sp + -2240) ->
      evtF asegs RNG Q (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp y5 y6 y7 sp s1 y10 y11 y12 y13 y14 y15 y16 y17
                                (Z_to_bv 64 (L + 1)) (Z_to_bv 64 FMT) s4 a2 s6 a0 (Z_to_bv 64 (bv_unsigned sp + -2184))
                                s9 s10 s11 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0xa8))) fc None mc' (seg_rom asegs)).

  Lemma fchk : forall Q (mc : word -> option byte) (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    mem_inv asegs mc -> stk asegs mc lo (bv_unsigned sp + -2240) -> unpoisoned mc FMT (FMT + L + 1) ->
    wr_at asegs mc (shad FRLO) (shad FRHI - shad FRLO) -> rt_got mc -> rt_shbase mc -> rt_layout mc ->
    FK Q mc ->
    evtF asegs RNG Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp x5 x6 x7 sp s1 (Z_to_bv 64 L) x11 x12 x13 x14 x15 x16 x17
                              s2 (Z_to_bv 64 FMT) s4 a2 s6 a0 (Z_to_bv 64 (bv_unsigned sp + -2184)) s9 s10 s11 x28 x29 x30 x31)
                         F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x5c))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 MIc STc UD WRD GOTc SHBc LAYc K. unfold FK in K.
    pose proof BL_ok as B; unfold BL in B.
    destruct FSH as (_ & (R1 & R2 & R3 & R4 & R5 & R6) & _ & ABD).
    unfold KHIGH in KLO.
    pose proof (munch_refl [(bv_unsigned sp + -2320, bv_unsigned sp + -2240)] mc) as MU0. pose proof (wmono_refl asegs mc) as WM0.
    assert (SHB8 : 2147450880 <= shad FRLO) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (RSTKc : rng RNG lo (bv_unsigned sp + -2240 - lo)) by (eapply rng_sub'; [exact RSTK | lia]).
    clear MI ST GOT SHB LAY FB.
    zs. zs. rewrite ?zb_lxor_ones by lia. zs. if_cases K1; zify_cond K1. { exfalso. clear - K1 B. lia. }
    zs. zs. if_cases K2; zify_cond K2.
    - (* L >= 64: __asan_region_is_poisoned(FMT, L + 1) *)
      zs. if_cases K3; zify_cond K3; [|exfalso; clear - K3 B; lia].
      zs. zs. zs.
      remember (Z_to_bv 64 (bv_unsigned sp + -2240)) as spw eqn:Espw.
      assert (Hspw : bv_unsigned spw = bv_unsigned sp + -2240) by (subst spw; apply unsigned_lit; lia).
      assert (ABD2 : app_blk FMT (FMT + (L + 1))) by (replace (FMT + (L + 1)) with (FMT + L + 1) by lia; exact ABD).
      assert (UD2 : unpoisoned mc FMT (FMT + (L + 1))) by (replace (FMT + (L + 1)) with (FMT + L + 1) by lia; exact UD).
      call rip_spec.
      all: rewrite ?Hspw, ?unsigned_lit by lia.
      all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | exact RI
                 | (eapply rng_sub'; [exact RSTK | lia])
                 | (eapply rng_sub'; [exact RFS | rewrite !shad_div; unfold ASHOFF; Z.div_mod_to_equations; lia])
                 | (unfold KHIGH; lia) | lia
                 | match goal with |- ?g => idtac "RIP-OPEN:" g; fail 1 end ].
      zs. if_litF.
      rewrite ?Hspw in *. subst spw. eapply K; eassumption.
    - (* L < 64: the two shadow words *)
      assert (SD1 : 0 <= Z.shiftr FMT 3 < 2^44) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      assert (SD2 : 0 <= Z.shiftr (FMT + L) 3 < 2^44) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      assert (L64 : L < 64) by (clear - K2; lia).
      do 10 zs.
      try replace (L + FMT) with (FMT + L) by lia. zsimp.
      assert (LM2 : Z.land (2147450880 + Z.shiftr (FMT + L) 3) 18446744073709551615 = 2147450880 + Z.shiftr (FMT + L) 3)
        by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
      assert (LM1 : Z.land (2147450880 + Z.shiftr FMT 3) 18446744073709551615 = 2147450880 + Z.shiftr FMT 3)
        by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
      rewrite ?LM1, ?LM2. clear LM1 LM2.
      change 18446744073709551608 with (2^64 - 2^3). rewrite !land_align_down by lia. zsimp.
      destruct (shadow_probe8 asegs mc FRLO FRHI FMT WRD ltac:(apply no_image_asan; lia) R3 R4 R5 ltac:(lia) ltac:(unfold KEND in R6; lia)) as [w1 P1].
      destruct (shadow_probe8 asegs mc FRLO FRHI (FMT + L) WRD ltac:(apply no_image_asan; lia) R3 R4 R5 ltac:(lia) ltac:(unfold KEND in R6; lia)) as [w2 P2].
      unfold ASHOFF in P1, P2.
      assert (AC1 : acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr FMT 3 - (2147450880 + Z.shiftr FMT 3) mod 8), 8%nat))
        by (apply (rng_acc_litZ' RNG _ _ _ 8 8 RFS eq_refl eq_refl); unfold shad, ASHOFF; rewrite !Z.shiftr_div_pow2 by lia;
            change (2^3) with 8; clear - R1 R2 R3 R4 R5 R6 B L64; Z.div_mod_to_equations; lia).
      assert (AC2 : acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr (FMT + L) 3 - (2147450880 + Z.shiftr (FMT + L) 3) mod 8), 8%nat))
        by (apply (rng_acc_litZ' RNG _ _ _ 8 8 RFS eq_refl eq_refl); unfold shad, ASHOFF; rewrite !Z.shiftr_div_pow2 by lia;
            change (2^3) with 8; clear - R1 R2 R3 R4 R5 R6 B L64; Z.div_mod_to_equations; lia).
      do 4 zs.
      if_cases K5; zify_cond K5.
      + (* the bytes *)
        destruct (unpoisoned_check_rd asegs mc FMT (FMT + L + 1) (FMT + L) 1 UD ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(clear - B; Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
        unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
        assert (AC3 : acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr (FMT + L) 3), 1%nat))
          by (apply (rng_acc_litZ' RNG _ _ _ 1 1 RFS eq_refl eq_refl); unfold shad, ASHOFF; rewrite !Z.shiftr_div_pow2 by lia;
              change (2^3) with 8; clear - R1 R2 R3 R4 R5 R6 B L64; Z.div_mod_to_equations; lia).
        zs. rewrite ?sxb_sval. do 5 zs.
        rewrite land7_mod. rewrite (aip_zero ((FMT + L) mod 8) (sval b2)) by (clear - CK2 SR2 B; Z.div_mod_to_equations; lia).
        zs. if_cases K6; zify_cond K6.
        * (* one granule *)
          zs. zs. if_litF. eapply K; eassumption.
        * (* the shadow bytes before the last granule's, all zero *)
          assert (SL : 0 <= Z.shiftr FMT 3 /\ Z.shiftr FMT 3 * 8 <= FMT /\ Z.shiftr (FMT + L) 3 * 8 <= FMT + L)
            by (rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; clear - B; Z.div_mod_to_equations; lia).
          clear P1 P2 AC1 AC2.
          remember (2147450880 + Z.shiftr FMT 3) as c0 eqn:Ec0.
          assert (HC0 : 2147450880 + Z.shiftr FMT 3 <= c0 < 2147450880 + Z.shiftr (FMT + L) 3) by (subst c0; lia).
          clear Ec0 K6.
          generalize (Z_to_bv 64 (sval b2)) as y14.
          remember (Z.to_nat (2147450880 + Z.shiftr (FMT + L) 3 - c0)) as k eqn:Hk.
          revert c0 Hk HC0. induction k as [|k IH]; intros c0 Hk HC0 y14; [exfalso; lia|].
          pose proof (unpoisoned_full_rd asegs mc FMT (FMT + L + 1) c0 UD ltac:(unfold shad, ASHOFF; lia)
                        ltac:(unfold ASHOFF; clear - HC0 SL; lia)) as RDc.
          assert (ACc : acc_in RNG (Z_to_bv 64 c0, 1%nat))
            by (apply (rng_acc_litZ' RNG _ _ _ 1 1 RFS eq_refl eq_refl); unfold shad, ASHOFF;
                clear - HC0 R1 R2 R3 R4 R5 R6 B L64; rewrite !Z.shiftr_div_pow2 in * by lia; change (2^3) with 8 in *;
                Z.div_mod_to_equations; lia).
          zs. zs. zs. zs.
          if_cases K7; zify_cond K7.
          -- apply IH; lia.
          -- zs. zs. if_litF. eapply K; eassumption.
      + (* both words zero *) eapply K; eassumption.
  Qed.

  (** the loop head _ZL13printf_commonPvPKcS_+0x114, the format pointer at FMT + i, the va pointer aq *)
  Definition lregs (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 : word) (p aq : word) (y22 y28 y29 y30 y31 : word) :=
    mkR y1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp y5 y6 y7 sp y9 y10 y11 y12 y13 y14 y15 y16 y17
        (Z_to_bv 64 10) p (Z_to_bv 64 AddrAU.a__ZL13printf_commonPvPKcS__3) aq y22 (Z_to_bv 64 9) (Z_to_bv 64 (bv_unsigned sp + -2184))
        (Z_to_bv 64 PAT) (Z_to_bv 64 (-1)) (Z_to_bv 64 37) y28 y29 y30 y31.

  (** the entry: an empty format ends here; otherwise _ZL13printf_commonPvPKcS_+0x114 at the format's first byte *)
  Lemma L_entryG :
    (0 < L -> forall mc dj, INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) [CB 40 dj] ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG POST (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + 0)) a2 y22 y28 y29 y30 y31)
                             F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x114))) fc None mc (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (Z_to_bv 64 AddrAU.f__ZL13printf_commonPvPKcS_) fc None m (seg_rom asegs)).
  Proof.
    intros KL.
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl asegs m) as WM.
    pose proof BL_ok as B; unfold BL in B.
    assert (RSTK' : rng RNG (bv_unsigned sp + -2320) 2320) by (eapply rng_sub'; [exact RSTK| lia]).
    pose proof MI as MIc. pose proof FB as FBc. pose proof GOT as GOTc. pose proof SHB as SHBc. pose proof LAY as LAYc.
    pose proof ST as ST0.
    assert (FBL : (FMT + Z.of_nat (length (zb fmt ++ [Z_to_bv 8 0])) <= AddrAU.img_hi)%Z) by (rewrite length_app, zb_length; cbn [length]; lia).
    pose proof (zb_length fmt) as FBZ.
    hide_sec.
    subst a1.
    carve_frame 104%nat ST0.
    destruct (stk_split _ _ lo (bv_unsigned sp + -2176) _ ST0 ltac:(lia)) as [ST1 STM]. clear ST0.
    carve_frame 40%nat ST1. carve_frame 24%nat ST1.
    do 8 zstep. do 8 zstep. do 6 zstep. zstep.
    call istrlen_spec; [ exact MIc | rewrite unsigned_lit by lia; exact FBc | exact NOZ
                       | rewrite unsigned_lit, zb_length by lia; eapply rng_sub'; [exact RI| lia] | ].
    rewrite ?zb_length.
    (* the format's read check *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct FSH as (UD0 & HULL0 & WR0 & AB0);
      assert (UD1 : unpoisoned mm FMT (FMT + L + 1))
        by (eapply unpoisoned_munch; [exact UD0 | exact MU |]; destruct HULL0 as (H1 & H2 & H3 & H4 & H5 & H6);
            cbn [disjoint_from]; rewrite !shad_div; unfold ASHOFF, KEND in *; Z.div_mod_to_equations; lia);
      pose proof (wr_at_transport _ _ _ _ _ WR0 WM) as WR1
    end.
    eapply fchk; [eassumption | eassumption | exact UD1 | exact WR1 | eassumption | eassumption | eassumption |].
    unfold FK. intros mc' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU' WM' MI' ST'.
    lazymatch type of MU' with munch _ ?mm _ => transport_after_call asegs mm mc' MU' WM'; clear MU' WM' end.
    clear UD1 WR1.
    (* _ZL13printf_commonPvPKcS_+0x80: the ctx store and the first byte *)
    zs. zs. zs.
    destruct (Nat.eq_dec (length fmt) 0) as [L0|L0].
    - (* the empty format: straight to the epilogue *)
      assert (E0 : nth_error (zb fmt ++ [Z_to_bv 8 0]) (Z.to_nat 0) = Some (Z_to_bv 8 0))
        by (destruct fmt; [reflexivity | cbn in L0; lia]).
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => lazymatch goal with MUc : munch _ m mc, MIc : mem_inv _ mc |- _ =>
        pose proof (fmt_rd mc 0 _ MIc MUc E0 ltac:(lia)) as RD0; rewrite Z.add_0_r in RD0 end end.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_litF.
      eapply L_exit; [ | eassumption | reflexivity].
      split; [eassumption|]. split; [eexists; split; [eassumption | reflexivity]|]. repeat (split; [eassumption|]). eassumption.
    - (* _ZL13printf_commonPvPKcS_+0xec at the first byte *)
      destruct (nth_error fmt 0) as [c0|] eqn:EF; [|apply nth_error_None in EF; lia].
      assert (HC0 : 0 < c0 < 256) by (eapply (proj1 (Forall_forall _ _) FC); eapply nth_error_In; exact EF).
      assert (E0 : nth_error (zb fmt ++ [Z_to_bv 8 0]) 0 = Some (Z_to_bv 8 c0))
        by (rewrite nth_error_app1 by (rewrite zb_length; lia); unfold zb; rewrite nth_error_map, EF; reflexivity).
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => lazymatch goal with MUc : munch _ m mc, MIc : mem_inv _ mc |- _ =>
        pose proof (fmt_rd mc 0 _ MIc MUc E0 ltac:(lia)) as RD0; rewrite Z.add_0_r in RD0 end end.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. br HC0.
      do 17 zs.
      replace (Z_to_bv 64 FMT) with (Z_to_bv 64 (FMT + 0)) by (f_equal; lia).
      eapply KL; [lia | | eassumption].
      split; [eassumption|]. split; [eexists; split; [eassumption | reflexivity]|]. repeat (split; [eassumption|]). eassumption.
  Qed.

  Notation dcells1 :=
    ([C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 18446744073709551615); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
     C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3)]) (only parsing).

  (** _ZL13printf_commonPvPKcS_+0xec -> _ZL13printf_commonPvPKcS_+0x140: the directive memset to zero, argIdx = precisionIdx = -1 (u2's L_head) *)
  Lemma L_head : forall Q mc dcs p aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcs -> cells_size dcs = 40%nat ->
    (forall mc', INV mc' -> rw_cells asegs mc' (bv_unsigned sp + -2216) dcells1 ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x114))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc dcs p aq IV DIR SZ K. intros. unfold lregs. prep IV.
    destruct (rw_cells_forget _ _ _ _ DIR) as [dj DJ]. rewrite SZ in DJ. clear DIR.
    do 5 zs. do 5 zs.
    destruct (u8arr_of_chunk _ _ _ _ DJ) as (dj2 & DA & DL). cbn in DL. clear DJ.
    call imemset_specZ; [ exact MI1 | exact DA | rewrite DL; reflexivity | lia | lia | lia | cbv; discriminate | ].
    match goal with H : u8arr asegs ?mc _ _ |- _ => rewrite ?unsigned_lit in H by lia;
      apply rw_cells_of_u8arr in H; recell H 0%nat 1%nat (zcells0 : list cell); rename H into DIR end.
    zs.
    eapply K. 2:{ exact DIR. }
    split; [exact FRT|]. split; [eexists; split; [exact FRL | exact FRLs]|]. repeat (split; [assumption|]). assumption.
  Qed.

  Lemma fmt_char : forall mc (i : Z), mem_inv asegs mc -> munch W m mc -> (0 <= i < L)%Z ->
    exists c, nth_error fmt (Z.to_nat i) = Some c /\ (0 < c < 256)%Z /\
              ov_read_bytes asegs mc (wa (FMT + i)) 1 = Some [Z_to_bv 8 c].
  Proof.
    intros mc i MIc MUc Hi.
    destruct (nth_error fmt (Z.to_nat i)) as [c|] eqn:E. 2:{ exfalso. apply nth_error_None in E. lia. }
    exists c. split; [reflexivity|]. split.
    { eapply (proj1 (Forall_forall _ _) FC). eapply nth_error_In; exact E. }
    eapply fmt_rd; [exact MIc | exact MUc | | lia].
    rewrite nth_error_app1 by (rewrite zb_length; lia). unfold zb. rewrite nth_error_map, E. reflexivity.
  Qed.

  (** _ZL13printf_commonPvPKcS_+0x118: k bytes, none '%' (nor NUL) *)
  Lemma L_skip : forall Q mc (k : nat) (i : Z) aq,
    mem_inv asegs mc -> munch W m mc -> (0 <= i)%Z -> (i + Z.of_nat k <= L)%Z ->
    (forall j c, (Z.to_nat i <= j < Z.to_nat i + k)%nat -> nth_error fmt j = Some c -> c <> 37%Z) ->
    (forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + (i + Z.of_nat k))) aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + i)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc k. induction k as [|k IH]; intros i aq MIc MUc Hi Hk NP K; intros.
    - specialize (K y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31).
      rewrite Z.add_0_r in K. exact K.
    - pose proof BL_ok as B; unfold BL in B. unfold lregs.
      destruct (fmt_char mc i MIc MUc ltac:(lia)) as (c & Hn & RB & RD).
      assert (NP0 : c <> 37%Z) by (eapply NP; [|exact Hn]; lia).
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_cases K1; zify_cond K1. { exfalso. clear -K1 NP0 RB. lia. }
      zs. if_cases K2; zify_cond K2. { exfalso. clear -K2 RB. lia. }
      zs. zs. zs.
      replace (FMT + i + 1)%Z with (FMT + (i + 1))%Z by lia.
      eapply (IH (i + 1)%Z); [exact MIc | exact MUc | lia | lia | | ].
      { intros j c' Hj Hc'. eapply NP; [|exact Hc']. lia. }
      intros. replace (i + 1 + Z.of_nat k)%Z with (i + Z.of_nat (S k))%Z by lia. apply K.
  Qed.

  (** _ZL13printf_commonPvPKcS_+0x118 at the format's NUL, the directive zero: to the epilogue (u2's L_last) *)
  Lemma L_nul : forall mc aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcells1 ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG POST (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + L)) aq y22 y28 y29 y30 y31)
                          F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc (seg_rom asegs)).
  Proof.
    intros mc aq IV DIR. intros. unfold lregs. pose proof IV as IV0. prep IV.
    assert (HL : nth_error (zb fmt ++ [Z_to_bv 8 0]) (Z.to_nat L) = Some (Z_to_bv 8 0))
      by (rewrite nth_error_app2 by (rewrite zb_length; lia); rewrite zb_length, Nat2Z.id, Nat.sub_diag; reflexivity).
    assert (CC : True) by exact I.
    pose proof (fmt_rd mc L (Z_to_bv 8 0) MI1 MU1 HL ltac:(lia)) as RD.
    zs. cbv beta. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. br CC. zs. br CC.
    zs. cbv beta. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. br CC. zs.
    zs. cbv beta. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. br CC.
    eapply L_exit; [exact IV0 | exact DIR | reflexivity].
  Qed.

  (** _ZL13printf_commonPvPKcS_+0xe4, after a directive, at FMT + i: the NUL ends the walk, any other byte starts the next round at _ZL13printf_commonPvPKcS_+0x114 *)
  Lemma L_next : forall mc dcs (i : Z) aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcs -> cells_size dcs = 40%nat -> (0 <= i <= L)%Z ->
    (i < L ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG POST (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + i)) aq y22 y28 y29 y30 y31)
                             F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x114))) fc None mc (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG POST (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + i)) aq y22 y28 y29 y30 y31)
                          F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x10c))) fc None mc (seg_rom asegs)).
  Proof.
    intros mc dcs i aq IV DIR SZ Hi K. intros. unfold lregs. pose proof IV as IV0. prep IV.
    destruct (Z.eq_dec i L) as [EL|NL].
    - subst i.
      assert (HL : nth_error (zb fmt ++ [Z_to_bv 8 0]) (Z.to_nat L) = Some (Z_to_bv 8 0))
        by (rewrite nth_error_app2 by (rewrite zb_length; lia); rewrite zb_length, Nat2Z.id, Nat.sub_diag; reflexivity).
      pose proof (fmt_rd mc L (Z_to_bv 8 0) MI1 MU1 HL ltac:(lia)) as RD.
      zs. cbv beta. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_litF.
      eapply L_exit; [exact IV0 | exact DIR | exact SZ].
    - destruct (fmt_char mc i MI1 MU1 ltac:(lia)) as (c & Hn & RB & RD).
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. br RB.
      unfold lregs in K. apply K. lia.
  Qed.

  (* ================================================================= *)
  (** ** a directive: the format bytes, by position in fmt ++ [0] *)
  (* ================================================================= *)
  Definition seg (k : nat) (xs : list Z) : Prop :=
    forall j x, nth_error xs j = Some x -> nth_error (fmt ++ [0]) (k + j) = Some x.

  Lemma seg_cons : forall k x xs, seg k (x :: xs) -> nth_error (fmt ++ [0]) k = Some x /\ seg (S k) xs.
  Proof.
    intros k x xs H. split.
    - rewrite <- (Nat.add_0_r k). apply H. reflexivity.
    - intros j y Hy. replace (S k + j)%nat with (k + S j)%nat by lia. apply H. exact Hy.
  Qed.

  Lemma seg_app : forall k xs ys, seg k (xs ++ ys) -> seg k xs /\ seg (k + length xs) ys.
  Proof.
    intros k xs ys H. split.
    - intros j x Hx. apply H. rewrite nth_error_app1; [exact Hx|]. apply nth_error_Some. congruence.
    - intros j y Hy. replace (k + length xs + j)%nat with (k + (length xs + j))%nat by lia. apply H.
      rewrite nth_error_app2 by lia. replace (length xs + j - length xs)%nat with j by lia. exact Hy.
  Qed.

  Lemma fmt0_range : forall j c, nth_error (fmt ++ [0]) j = Some c -> (0 <= c < 256)%Z /\ (j <= length fmt)%nat.
  Proof.
    intros j c H. destruct (Nat.lt_ge_cases j (length fmt)) as [Lt|Ge].
    - rewrite nth_error_app1 in H by lia. split; [|lia].
      pose proof (proj1 (Forall_forall _ _) FC c (nth_error_In _ _ H)) as Hc. cbv beta in Hc. lia.
    - rewrite nth_error_app2 in H by lia. destruct (j - length fmt)%nat as [|n] eqn:E; cbn in H; [|destruct n; discriminate].
      injection H as <-. lia.
  Qed.

  Lemma fmt_rdZ : forall mc (k : nat) c, mem_inv asegs mc -> munch W m mc -> nth_error (fmt ++ [0]) k = Some c ->
    ov_read_bytes asegs mc (wa (FMT + Z.of_nat k)) 1 = Some [Z_to_bv 8 c].
  Proof.
    intros mc k c MIc MUc H. eapply fmt_rd; [exact MIc | exact MUc | | lia]. rewrite Nat2Z.id. apply nth_zb_app. exact H.
  Qed.

  (** the format byte at position k, read in the current memory *)
  Ltac frd k c Hn :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      lazymatch goal with MUc : munch _ m mc, MIc : mem_inv _ mc |- _ =>
        let H := fresh "RD" in pose proof (fmt_rdZ mc k c MIc MUc Hn) as H end end.

  Lemma seg_firstn : forall xs k, seg k xs -> firstn (length xs) (skipn k (fmt ++ [0])) = xs.
  Proof.
    intros xs k H. apply nth_error_ext. intros n. rewrite nth_error_firstn, nth_error_skipn.
    destruct (Nat.ltb_spec n (length xs)) as [Lt|Ge].
    - destruct (nth_error xs n) as [x|] eqn:E; [exact (H _ _ E)|]. apply nth_error_None in E. lia.
    - symmetry. apply nth_error_None. exact Ge.
  Qed.

  Lemma fmt_seg_bytes : forall mc k xs, munch W m mc -> xs <> [] -> seg k xs -> bytes_at asegs mc (FMT + Z.of_nat k) (zb xs).
  Proof.
    intros mc k xs MUc NE H. pose proof BL_ok as B; unfold BL in B.
    assert (FBm0 : bytes_at asegs mc FMT (zb fmt ++ [Z_to_bv 8 0])).
    { eapply bytes_at_transport; [exact FB | exact MUc |]. rewrite length_app, zb_length; cbn [length disjoint_from]. lia. }
    assert (FBm : bytes_at asegs mc FMT (zb (fmt ++ [0]))) by (unfold zb in *; rewrite map_app; exact FBm0).
    destruct xs as [|x xs']; [congruence|].
    assert (Hk : (k < length (fmt ++ [0%Z]))%nat) by (apply nth_error_Some; rewrite (proj1 (seg_cons _ _ _ H)); discriminate).
    rewrite <- (firstn_skipn k (zb (fmt ++ [0]))) in FBm. apply (proj1 (bytes_at_app _ _ _ _ _)) in FBm.
    destruct FBm as [_ F2]. rewrite length_firstn, zb_length in F2. replace (Nat.min k (length (fmt ++ [0]))) with k in F2 by lia.
    rewrite <- (firstn_skipn (length (x :: xs')) (skipn k (zb (fmt ++ [0])))) in F2.
    apply (proj1 (bytes_at_app _ _ _ _ _)) in F2. destruct F2 as [F2 _].
    unfold zb in F2 |- *. rewrite skipn_map, firstn_map, (seg_firstn _ _ H) in F2. exact F2.
  Qed.

  (** the param-index test's digit loop, _ZL13printf_commonPvPKcS_+0x18c: a1 at FMT + k, digits [ds] there, then [c] (neither a digit nor '$') *)
  Lemma L_dl1 : forall Q mc (ds : list Z) (k : nat) c p aq,
    mem_inv asegs mc -> munch W m mc ->
    seg k (ds ++ [c]) -> Forall (fun d => 48 <= d <= 57)%Z ds -> ~ (48 <= c <= 57)%Z -> c <> 36%Z ->
    (forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x1ac))) fc None mc (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 (Z_to_bv 64 (FMT + Z.of_nat k)) y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x18c))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc ds. induction ds as [|d ds IH]; intros k c p aq MIc MUc H DG ND N36 K; intros; unfold lregs;
      pose proof BL_ok as B; unfold BL in B.
    - destruct (seg_cons _ _ _ H) as [H1 _]. destruct (fmt0_range _ _ H1) as [Rc Lk].
      pose proof (fmt_rdZ mc k c MIc MUc H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs.
      if_cases K1; zify_cond K1. { exfalso. clear - K1 ND Rc. change 18446744073709551615 with (Z.ones 64) in K1.
        rewrite ?Z.land_ones in K1 by lia. change (2 ^ 64) with 18446744073709551616 in K1. Z.div_mod_to_equations. lia. }
      zs. zs. if_cases K2; zify_cond K2; [|exfalso; clear - K2 N36; lia].
      apply K.
    - destruct (seg_cons _ _ _ H) as [H1 H2]. destruct (fmt0_range _ _ H1) as [Rd Lk].
      inversion DG as [|? ? Hd DG']; subst.
      pose proof (fmt_rdZ mc k d MIc MUc H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs.
      if_cases K1; zify_cond K1; [|exfalso; clear - K1 Hd; change 18446744073709551615 with (Z.ones 64) in K1;
        rewrite ?Z.land_ones in K1 by lia; change (2 ^ 64) with 18446744073709551616 in K1; Z.div_mod_to_equations; lia].
      rewrite ?unsigned_lit by lia.
      replace (FMT + Z.of_nat k + 1)%Z with (FMT + Z.of_nat (S k))%Z by lia.
      eapply IH; eassumption.
  Qed.

  Notation dcellsB beg :=
    ([C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 18446744073709551615); C8 (Z_to_bv 64 beg); C8 (Z_to_bv 64 0);
     C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3)]) (only parsing).

  (** _ZL13printf_commonPvPKcS_+0x118 at a '%' (FMT + i), the next byte c1 neither '%' nor NUL; ASan's "n$" test: a digit c1 starts a run of
      digits [ds] (worth at most INT_MAX) followed by a byte [c] that is not '$'. To _ZL13printf_commonPvPKcS_+0x1ac at FMT + i + 1. *)
  Lemma L_pct : forall Q mc (i : nat) c1 aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcells1 ->
    seg i [37; c1] -> c1 <> 37%Z -> c1 <> 0%Z ->
    ((48 <= c1 <= 57)%Z -> exists ds c, seg (S i) (ds ++ [c]) /\ ds <> [] /\ Forall (fun d => 48 <= d <= 57)%Z ds
                                 /\ ~ (48 <= c <= 57)%Z /\ c <> 36%Z /\ (dval 0 ds <= 2147483647)%Z) ->
    (forall mc', INV mc' -> rw_cells asegs mc' (bv_unsigned sp + -2216) (dcellsB (FMT + Z.of_nat i)) ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + Z.of_nat i + 1)) aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x1ac))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + Z.of_nat i)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc i c1 aq IV DIR H N37 N0 HD K. intros. unfold lregs. pose proof IV as IV0. prep IV.
    destruct (seg_cons _ _ _ H) as [H0 H1']. destruct (seg_cons _ _ _ H1') as [H1 _].
    destruct (fmt0_range _ _ H1) as [Rc1 Li1].
    pose proof (fmt_rdZ mc i 37 MI1 MU1 H0) as RD0.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_litF.
    zs. frd (S i) c1 H1. replace (FMT + Z.of_nat (S i))%Z with (FMT + Z.of_nat i + 1)%Z in RD by lia.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. br N37. zs. br N0.
    zs. zs. zs. if_cases K1; zify_cond K1.
    - (* not a digit: no "n$" *)
      eapply K; [ | eassumption]. inv_close.
    - (* a digit: internal_atoll, then the digit loop; the byte after the run is not '$' *)
      assert (DG1 : (48 <= c1 <= 57)%Z).
      { clear - K1 Rc1. change 18446744073709551615 with (Z.ones 64) in K1. rewrite ?Z.land_ones in K1 by lia.
        change (2 ^ 64) with 18446744073709551616 in K1. Z.div_mod_to_equations. lia. }
      destruct (HD DG1) as (ds & c & HS & NE & DGs & NDc & N36 & VB).
      pose proof (seg_app _ _ _ HS) as [_ HSc]. destruct (seg_cons _ _ _ HSc) as [HSc0 _].
      destruct (fmt0_range _ _ HSc0) as [Rc Lc].
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => lazymatch goal with MUc : munch _ m mc |- _ =>
        pose proof (fmt_seg_bytes mc (S i) (ds ++ [c]) MUc ltac:(destruct ds; discriminate) HS) as BYS end end.
      unfold zb in BYS. rewrite map_app in BYS. fold (zb ds) in BYS. cbn [map] in BYS.
      replace (FMT + Z.of_nat (S i))%Z with (FMT + Z.of_nat i + 1)%Z in BYS by lia.
      zs. zs.
      call iatoll_spec.
      all: rewrite ?unsigned_lit by lia.
      all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | exact RI
                 | (unfold zlength; eapply rng_sub'; [exact RI | lia])
                 | lia
                 | match goal with |- ?g => idtac "ATOLL-OPEN:" g; fail 1 end ].
      zs.
      replace (FMT + Z.of_nat i + 1)%Z with (FMT + Z.of_nat (S i))%Z by lia.
      eapply (L_dl1 Q _ ds (S i) c); [eassumption | eassumption | exact HS | exact DGs | exact NDc | exact N36 |].
      intros. replace (FMT + Z.of_nat (S i))%Z with (FMT + Z.of_nat i + 1)%Z by lia.
      eapply K; [inv_close | eassumption].
  Qed.

  Lemma istrchr_none : forall A str c, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte c str = None -> istrchr_res A str c = 0%Z.
  Proof. intros A str c H. unfold istrchr_res. rewrite H. reflexivity. Qed.
  Lemma istrchr_some : forall A str c i, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte c str = Some i -> istrchr_res A str c = (A + Z.of_nat i)%Z.
  Proof. intros A str c i H. unfold istrchr_res. rewrite H. reflexivity. Qed.

  (** the premises of the runtime's string calls (u2's prem) *)
  Ltac prem :=
    lazymatch goal with
    | |- evtF _ _ _ _ => idtac
    | |- mem_inv _ _ => first [assumption | eassumption | idtac "prem: mem_inv"; fail]
    | |- context [bv_unsigned (Z_to_bv 64 _)] => rewrite !unsigned_lit by lia; prem
    | |- stk _ _ _ _ => first [assumption | eassumption | idtac "prem: stk"; fail]
    | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte _ _ = _ => first [eassumption | idtac "prem: find_byte"; fail]
    | |- rw_cells _ _ _ _ => first [eassumption | idtac "prem: rw_cells"; fail]
    | |- u8arr _ _ _ _ => first [eassumption | idtac "prem: u8arr"; fail]
    | |- bytes_at _ _ _ _ => first [eassumption | first [apply flags_bytes | apply jzt_bytes | apply ccss_bytes | apply aefg_bytes | apply dioux_bytes | apply cs_bytes | apply csb_bytes | apply ss_bytes | idtac "prem: bytes_at"; fail]; assumption]
    | |- Forall _ _ => first [exact flags_noz | exact jzt_noz | exact ccss_noz | exact aefg_noz | exact dioux_noz | exact cs_noz | exact csb_noz | exact ss_noz | assumption | idtac "prem: Forall"; fail]
    | |- _ = Z_to_bv 64 _ => first [reflexivity | idtac "prem: eq"; fail]
    | |- rng _ _ _ => first [ assumption | eapply rng_sub'; [exact RI | cbn; unfold sf_hide in *; lia] | eapply rng_sub'; [exact RSTK | unfold sf_hide in *; lia] | idtac "prem: rng"; fail ]
    | |- ?g => unfold sf_hide in *; first [lia | cbv; discriminate | cbn; lia | idtac "prem: other" g; fail]
    end.

  (** the flags loop, _ZL13printf_commonPvPKcS_+0x1b0: s3 at FMT + k, a2 = s3 - 1; the flag bytes [fl], then [c] (no flag, not NUL); to _ZL13printf_commonPvPKcS_+0x1cc
      with s3 one past [c], s1 = s3 - 2 and a0 = 0 *)
  Lemma L_flags : forall Q mc dcs (fl : list Z) (k : nat) c aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcs -> cells_size dcs = 40%nat ->
    seg k (fl ++ [c]) -> Forall (fun f => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte f B_FLAGS <> None) fl -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte c B_FLAGS = None -> c <> 0%Z ->
    (forall y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 (Z_to_bv 64 (FMT + Z.of_nat (k + length fl) - 1)) (Z_to_bv 64 0)
                                 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + Z.of_nat (k + length fl) + 1)) aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x1cc))) fc None mc (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 (Z_to_bv 64 (FMT + Z.of_nat k - 1)) y13 y14 y15 y16 y17
                              (Z_to_bv 64 (FMT + Z.of_nat k)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x1b0))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc dcs fl. induction fl as [|f fl IH]; intros k c aq IV DIR SZ H FF NFc N0 K; intros; unfold lregs;
      pose proof IV as IV0; prep IV.
    - destruct (seg_cons _ _ _ H) as [H1 _]. destruct (fmt0_range _ _ H1) as [Rc Lk].
      pose proof (fmt_rdZ mc k c MI1 MU1 H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs.
      call istrchr_spec. all: prem.
      rewrite (istrchr_none _ _ _ NFc).
      zs. zs. zs. if_litF.
      cbn [length] in K. rewrite Nat.add_0_r in K. rewrite ?unsigned_lit by lia.
      apply K.
    - destruct (seg_cons _ _ _ H) as [H1 H2]. destruct (fmt0_range _ _ H1) as [Rf Lk].
      inversion FF as [|? ? HFf FF']; subst.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte f B_FLAGS) as [ix|] eqn:EF; [|congruence].
      assert (N0f : f <> 0%Z) by (intro E; subst f; cbv in EF; discriminate).
      pose proof (fmt_rdZ mc k f MI1 MU1 H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs.
      call istrchr_spec. all: prem.
      rewrite (istrchr_some _ _ _ _ EF).
      assert (IXB : (Z.of_nat ix < 7)%Z) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte_Some in EF; destruct EF as [EF _]; cbn in EF; lia).
      zs. zs. zs. if_cases K1; zify_cond K1; [|clear - K1 IXB; kz K1].
      rewrite ?unsigned_lit by lia.
      replace (FMT + Z.of_nat k + 1)%Z with (FMT + Z.of_nat (S k))%Z by lia.
      replace (FMT + Z.of_nat k - 1 + 1)%Z with (FMT + Z.of_nat (S k) - 1)%Z by lia.
      eapply (IH (S k) c aq); [inv_close | exact DIR | exact SZ | exact H2 | exact FF' | exact NFc | exact N0 |].
      intros. replace (S k + length fl)%nat with (k + length (f :: fl))%nat by (cbn [length]; lia). apply K.
  Qed.

  (** the width's digit loop, _ZL13printf_commonPvPKcS_+0x214: s1 one before FMT + k, digits [ds] there, then [c]; to _ZL13printf_commonPvPKcS_+0x228 with a0 = c and
      s1 = s3 at [c] *)
  Lemma L_dl2 : forall Q mc (ds : list Z) (k : nat) c aq,
    mem_inv asegs mc -> munch W m mc ->
    seg k (ds ++ [c]) -> Forall (fun d => 48 <= d <= 57)%Z ds -> ~ (48 <= c <= 57)%Z ->
    (forall y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 (Z_to_bv 64 (FMT + Z.of_nat (k + length ds))) (Z_to_bv 64 c) y11 y12 y13 y14 y15 y16 y17
                                 (Z_to_bv 64 (FMT + Z.of_nat (k + length ds))) aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x228))) fc None mc (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 p y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 (Z_to_bv 64 (FMT + Z.of_nat k - 1)) y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x214))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc ds. induction ds as [|d ds IH]; intros k c aq MIc MUc H DG ND K; intros; unfold lregs;
      pose proof BL_ok as B; unfold BL in B.
    - destruct (seg_cons _ _ _ H) as [H1 _]. destruct (fmt0_range _ _ H1) as [Rc Lk].
      pose proof (fmt_rdZ mc k c MIc MUc H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. zs.
      if_cases K1; zify_cond K1; [clear - K1 ND Rc; kz K1|].
      cbn [length] in K. rewrite Nat.add_0_r in K. rewrite ?unsigned_lit by lia.
      try replace (FMT + Z.of_nat k - 1 + 1)%Z with (FMT + Z.of_nat k)%Z by lia.
      apply K.
    - destruct (seg_cons _ _ _ H) as [H1 H2]. destruct (fmt0_range _ _ H1) as [Rd Lk].
      inversion DG as [|? ? Hd DG']; subst.
      pose proof (fmt_rdZ mc k d MIc MUc H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. zs.
      if_cases K1; zify_cond K1; [|clear - K1 Hd; kz K1].
      rewrite ?unsigned_lit by lia.
      try replace (FMT + Z.of_nat k - 1 + 1)%Z with (FMT + Z.of_nat (S k) - 1)%Z by lia.
      try replace (FMT + Z.of_nat k)%Z with (FMT + Z.of_nat (S k) - 1)%Z by lia.
      eapply (IH (S k)); [exact MIc | exact MUc | exact H2 | exact DG' | exact ND |].
      intros. replace (S k + length ds)%nat with (k + length (d :: ds))%nat by (cbn [length]; lia). apply K.
  Qed.

  (** the precision's digit loop, _ZL13printf_commonPvPKcS_+0x3bc: s3 one before FMT + k, digits [ds] there, then [c]; to _ZL13printf_commonPvPKcS_+0x288 with s6 = s3
      at [c] *)
  Lemma L_dl3 : forall Q mc (ds : list Z) (k : nat) c aq,
    mem_inv asegs mc -> munch W m mc ->
    seg k (ds ++ [c]) -> Forall (fun d => 48 <= d <= 57)%Z ds -> ~ (48 <= c <= 57)%Z ->
    (forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17
                                 (Z_to_bv 64 (FMT + Z.of_nat (k + length ds))) aq (Z_to_bv 64 (FMT + Z.of_nat (k + length ds))) y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x288))) fc None mc (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + Z.of_nat k - 1)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x3bc))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc ds. induction ds as [|d ds IH]; intros k c aq MIc MUc H DG ND K; intros; unfold lregs;
      pose proof BL_ok as B; unfold BL in B.
    - destruct (seg_cons _ _ _ H) as [H1 _]. destruct (fmt0_range _ _ H1) as [Rc Lk].
      pose proof (fmt_rdZ mc k c MIc MUc H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. zs.
      if_cases K1; zify_cond K1; [clear - K1 ND Rc; kz K1|].
      zs.
      cbn [length] in K. rewrite Nat.add_0_r in K. rewrite ?unsigned_lit by lia.
      try replace (FMT + Z.of_nat k - 1 + 1)%Z with (FMT + Z.of_nat k)%Z by lia.
      apply K.
    - destruct (seg_cons _ _ _ H) as [H1 H2]. destruct (fmt0_range _ _ H1) as [Rd Lk].
      inversion DG as [|? ? Hd DG']; subst.
      pose proof (fmt_rdZ mc k d MIc MUc H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. zs.
      if_cases K1; zify_cond K1; [|clear - K1 Hd; kz K1].
      rewrite ?unsigned_lit by lia.
      try replace (FMT + Z.of_nat k - 1 + 1)%Z with (FMT + Z.of_nat (S k) - 1)%Z by lia.
      try replace (FMT + Z.of_nat k)%Z with (FMT + Z.of_nat (S k) - 1)%Z by lia.
      eapply (IH (S k)); [exact MIc | exact MUc | exact H2 | exact DG' | exact ND |].
      intros. replace (S k + length ds)%nat with (k + length (d :: ds))%nat by (cbn [length]; lia). apply K.
  Qed.

  (** the directive's 40 bytes: field width, precision, argIdx/precisionIdx (-1), begin, end, the two star flags, the
      two length-modifier bytes, the conversion character *)
  Notation dcellsW fw fp beg en lm0 lm1 t :=
    ([C4 fw; C4 fp; C8 (Z_to_bv 64 18446744073709551615); C8 (Z_to_bv 64 beg); C8 (Z_to_bv 64 en);
     C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 lm0; C1 lm1; C1 t; CB 3 (repeat (Z_to_bv 8 0) 3)]) (only parsing).

  (** _ZL13printf_commonPvPKcS_+0x1a4 -> _ZL13printf_commonPvPKcS_+0x228: the byte after the flags (at FMT + p) is not '*'; the width digits [wd] (worth at most
      INT_MAX) through internal_atoll and the digit loop; [c2] after them *)
  Lemma L_wid : forall Q mc (p : nat) (wd : list Z) c2 beg aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) (dcellsB beg) ->
    seg p (wd ++ [c2]) -> Forall (fun d => 48 <= d <= 57)%Z wd -> ~ (48 <= c2 <= 57)%Z -> c2 <> 42%Z ->
    (dval 0 wd <= 2147483647)%Z ->
    (forall mc' fw, INV mc' ->
       rw_cells asegs mc' (bv_unsigned sp + -2216) (dcellsW fw (Z_to_bv 64 0) beg 0 (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 0)) ->
       forall y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 (Z_to_bv 64 c2) y11 y12 y13 y14 y15 y16 y17
                                 (Z_to_bv 64 (FMT + Z.of_nat (p + length wd))) aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x228))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 (Z_to_bv 64 (FMT + Z.of_nat p - 1)) (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                              (Z_to_bv 64 (FMT + Z.of_nat p + 1)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x1cc))) fc None mc (seg_rom asegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_I_pcgWalkH ()) [] "#4z_p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp'2p'3g0000S10p-0pB1000g0017S11g001ZS12g0028S13Q!s%1g002]S14O1O1S15O1S16!s2%7O1S18O1S19O1S1:g003BS1;Q11Q12Q16O1S1<O1S1=O1!tB%S1>g003dS1?g004CS1@g004cS1AO1Q1A!s%$:g005AS1Bf5O1g006gS1Cg0082S1Df6g009JS1Eg009gS1FQ19p,2spO2S1Gg00:QS1H!u5/:oS1I!s4$!s++!ti$JO1S1K!uB%LO1!s$'S1MO2S1Ng00;TS1Og00<4S1Pg00=>S1Qg00>HS1RQ19g00>nS1SO2S1TO1S1UQ1OQ1PQ!s/'g00?LS1VQ!sU'@VS1W!tQ$!s%~!s%~1IQ!xy'XO1S1Y!s2%ZO1S1[!vb/\O1S1]!s4'^!sA,!s$7S1_!sGAO1S1`!sICO!sM$aO2O1S1b!wP'!wB&f2O2O1!s;-!wv$c!wm+A4!sN$<Q!x<%dO1S1e!sU'!s/Eg00B>g00CHS1fQ!s%$g00CgS1g!te%hO1S1ig00DFQ1=Q1dQ1iO3O2g00DeS1jQ1PO1O3!s$/S1k!s3+4g00EES1l!{f$FkS1mQ1Af5!tL$Af4Q1jQ1A!sh&2g00GHS1n!|`%g00GiS1og00HDS1pQ1W!~B1!xB,qO1S1rO1S1sO1S1tO1S1uf0O2Q1pf0Q!zy&!s\%X!w:,vO2O2S1wi201dpB0120S1xf6O3g00H`S1yQ1oQ1pQ1uf6!ss%6Q!s\%O1Q1yg00I9S1zQ1Af7!tm'!}i/!tm&{O1S1|O1S1}O1S1~O1S20O3O1Q1pg00ISS21Q1Sf9O2!sl$_O1S22O2Q1>Q1:Q1Bf1O1Q1CQ1Df2Q1N!x3'Q!s>%!}q0Q!yY5;!t}%!w\-!s|$!s%Qg00JmS23Q1Dp,3RNGfRg00L6S24g00M=S25f@f?f>f=f<!tG&NO2f;f:f9f8f7f6f5!s>%Q1Ep,3FMTg00NeS26g00OES27fPg00O\S28Q1AfO!w-%O2O2fLf4f3f2f1f0ODp,1F!sp'W!x{-3!xT-!s22!s8+IQ15O1S29O1S2:!xy+2;O1S2<!s6,=O!}T/2>O2S2?p,2fcg00P<S2@Q1:O1S2AfDg00P^S2BQ1DO1O7O4i213y31pB1121i223y30!s3$2i233y29!s3$3i243y28!s3$4i253y22!s3$5i263y17!s3$6i273y16!s3$7i283y15!s3$8i293y14!s3$9i2:3y13!s3$:i2;3y1!st%;i2<3y1!t]%<i2=2y!tO%=i2>2y!t4%>i2?2y!t3%?i2@2y!t2%@i2A2y!sb%A!#;S$!s+%i2B2fw!s>$Bi2C3mc'!s3$C!yoSfGQ1BfMO1!|z$!{J$NQ1EQ1GQ!#;V,!x$$qO1S2CO1S2D!w]%EO1S2FO2S2G!{[+p,3s1!{~-!s7%0!s702s9!s628!s627!s626!s625!s624!s623!s622!s62!to12s!tn2raO1Q!#6\7!s$/S2HO4Q1og00QlS2IQ1@!sX$!s-,!vp'O!vp7!vy/JO!#:022JO2S2Kf0O4Q1zQ1?g00RFS2Lf!tz$f!s%aiO1S2MO1S2N!tH3!s$9S2OO3S2PO2i2D2cspB012DO2!uu%STS2Q!yQ<!s%+!#Al$2RO1S2S!t&+2S2TQ2G!vi$Q!sm&p,2loQ2K!v~'T[S2UQ1Og00UdS2V!#:A$O2S2Wg00VDS2X!#D6&!tN8!#4;,!#4&$YO1S2Z!uX1[O1S2\O2S2]Q1!t^$jQ2WO1O3S2^p,1mfNO3!t^%VdS2_Q1D!s<1WmS2`!u6$!v7$!|],W!v+7!th413Q2E!tY%aO!wL8O1S2!#9V2!t+1!#7-'I!s8-!#7=1!sJ+{O1S2c!t9;!s$0!#A<0!tF8!tC>!s;'2CO!u:$d!t<z!s+'2dO1S2e!t2?S2f!t5G3!u?91IQ!t,5S2gO1S2h!s:-!t0C!t|%!s]$i!s]P!t4/S2j!sX%!#4_4S2k!|f%!zI'2f!t^C!s%D!#HdA!u5'!t['S2lO4!tN,j!tN7`!uj1c!s/-!uJ/S2mO4O2!s$1Q!#AK-PQ24g00Y6S2nfA!t0&2KO2S2op,2gpp,2tp!#A`$p,2sp!#My'Z=S2p!#AQ'Q26fN!#4J$q!tp$4!#A@$Q1Tf=f<!#B5+!u;-|O1S2rO2S2s!#BG'Q!se3!sT+!zo1!{86~!xI%t!w$9S2ufJf6!sw,!#5,$vO2S2w!tM,!#=\42R!sm,S2xO2S2yO2S2z!x}1I!s+~!s+k!v::!s$~!w@%{!vI'H!xG&S2|!xH02Y!sQ'}f5!#Ga$OO!#G]7!uD%!#4n0!#G-$S2~!tB'S30!tM-31p,2fcQ2AfOQ!#Ft,fH!|s&PQ2GQ!#@%%Q!#?|>RQ!#?F%2PO2!#=g,!#<s%QQ!#=-3Q!#=-/Q2UQ!#;_%QO3!s7$!#;Z'!s7'`!s]$O2S3!#;X,QQ2bQ!#4H0QQ2fQ!#30,QQ2jQ!~M8!uKBS!uKAR!uK5R!uK;R!uK3R!uK/R!#=z-R!uH5R!uH2R!uH9!#4m/TQ24Q2nfEQ!#4]/DfCfB!#4],Q!#4X1R!y/%3!#4X2A!#Oy+f;Q!#4E-!sR22ufNf:Q2wQ2zQ2{Q2|Q2}!#PF&!zy&!z6-S!z600!wV@U!wV8!sX?V!sX5!ws,V!x-5V!x-;V!x-3V!x-/V!x-/V!x-5V!x-2V!x-FX!x-&I!x-1HfGfF!x->V!x-%4!x-3E!xh%!x6%!x-14!x-3Rf>!x-3!#:G%!x-5W!x-/!#P^$f0!wO5X!wO/!s=,YQ2Kf1O!#K]%Q2Lf1O1Q2O!v{&!wZ$Z!wm5Z!wm;Z!wm3Z!wm/Z!tI/Z!wm5Z!wm2Z!wmF\!wm&M!wm1LfKfJ!wm>Z!wm%5!wm3I!xO%!wu%!wm15!wm3VfB!wm3!}\&!wm5[!wm9!u]$[Q2Kf3!wK/4!wK4]!wK5]!wK;]!wK3]!wK/]!wK/]!wK5]!wK2]!wK:!tV+^!ti5^!ti;^!ti3^!ti/^!ti/^!ti5^!ti2^!ti7!y40`!y4&Q!y41PfOfN!y4>^!y4%6!y43M!yn%!y<%!y416!y43ZfF!y43!~b&!y45_!#7'2!vd$`!vw5a!vw;a!vw3a!vw/a!vw/a!vw5a!vw2a!vw8!tT+b!tT;b!tT3b!tT/b!tT/b!tT5b!tT2b!tT5!xK0d!xK&U!xK1TfSfR!xK>b!xK%7!xK3Q!y,%!xS%!xK17!xK3^fJ!xK3!#3@%!xK5c!xK8d!vb;e!vb3e!vb/e!vb/e!vb5e!vb2e!vb6!t=0f!t=3f!t=/f!t=/f!t=5f!t=2f!t=3!ww0h!ww&Y!ww1XfWfV!ww>f!ww%8!ww3U!xY%!x#%!ww18!ww3bfN!ww3!~'&!ww5g!ww3!vK+h!vK3i!vK/i!vK/i!vK5i!vK2i!vK4!t&0j!t&/j!t&/j!t&5j!t&2j!t&1!wM0l!wM&]!wM1\f[fZ!wM>j!wM%9!wM3Y!x/%!wU%!wM19!wM3ffR!wM3!},&!wM5k!wM3!v8+l!v8/m!v8/m!v85m!v82m!v82!so+n!so/n!so5n!so2n!so/!w#0p!w#&a!w#1`f_f^!w#>n!w#%:!w#3]!wa%!w/%!w#1:!w#3jfV!w#3!|5&!w#5o!w#3!u}$p!u}/q!u}5q!u}2q!u}0!sM+r!s`5r!s`2r!s`,!v]0t!v]&e!v]1dfcfb!v]>r!v]%;!v]3a!w?%!ve%!v]1;!v]3nfZ!v]3!{E&!v]5s!v]2!uK%t!un5u!un2u!un-!sK+v!sK2v!sK'!v90x!v9&i!v91hfgff!v9>v!v9%<!v93e!vs%!vA%!v91<!v93rf^!v93!zW&!v95w!v98x!uY2y!uY'g00ZZg00\Bg00]gS3=!ue%!#;i%pQ1!s1%O2Q2]Q1WQ2[O1S3>p,4RSTKg00_4S3?!#Gf+S!#Gf'zQ1AQ26!s;&O1S3@!uO$sO1S3AO3S3Bg00_[S3CQ1?Q1A!sk%O1Q26!sd%O1!s?$?g00`@!sw+!#M>$6f0O1!t5&?f1f0O3g00`]!s1$2O3i2E1ypB012Ei2F1x!s1$FS3D!ts'3@g00a@S3EQ1AQ3@O2Q2OQ3AQ!s7&AO2S3FO<fNO4Q!ty$aZS3GQ2LfTO1O1Q1pQ1S!uW&!s8$O2Q3GQ28Q1Ap,3fmtO2S3HO1S3I!sS,!s7%JO2S3Kg00b?!v2$!$&D'3L!s6$8O1S3MO2S3Ng00bgS3OQ1SQ3LO2!sq&!sD%PQ!s?$g00cCQ3L!s<&QO2!#{'-S3R!s['LO2S3!sU$`S3Tg00d<!s]%f1O3pB0000i2G2Ha!vM$GS3UQ3SQ3T!sf'!t$/!sF$!#sI%Q1jg00d`S3W!#W2$3WO1g00eLS3X!$/+$ejS3YQ1Af2O2S3Zf1g00fHS3[!$/a$4S3\g00ffS3]!s8$g00gDS3^g00ghS3_!s;'hSS3`g00i2S3aQ3ag00iRS3bg00j2S3cQ!sQ&Q3`Q!sG$Q!sB%VS3d!tX%kAS3e!u'$4O2S3fg00kdS3gg00lKS3h!xm$!sG%!w^&2S3ig00lnS3j!sD$>O2S3k!$29%mQS3lO7Q2@Q3a!tr$n1S3m!tW7Q!tn9Q!ti$Q3fQ!tT$nUS3n!s7$iQ!t?%2\O2S3oO3S3pO4Q!t=$!sqA!sf%pQ3kO3Q3g!s7'fQ!uV&iQ3fO3O3!st&O7O8g00o8!sz,bO2S3qg00oZf0f2Q3Eg010LS3rg010lS3sO2S3tQ1zQ!s9$1Lf0f2O2Q3sO3dg01!{p$Q1Sf1O3O4S3ui2H4__ffpB212Hi2I8__varmap!s8$Ii2J5__wit!s5$Ji2K4__x1!zJ$Ki2L4__x!#]a$L!z5'pf0Q2pf1!wY$!#7{%pf1Q1Ef2!vT&v!|B&EQ3v!sM$Q1Ef1Q2pf2f1!#?p$!{<0K!s+$Lf0!#5R&p,2LOO3i2M7__arith!tn$Mi2N7__sat32!s7$Ni2O!s7&3!s7$Oi2P5cstr0!s5$Pi2Q4cstr!s4$Qi2R5FRLs!sC%RO7g012WS3w!#7$$Q2]Q3>O3Q1@!u`$lf|Q!$9-$0Q1OQ1Afz!$9-0Q!$9%%xf1O3S3xQ1pQ!$6P$2O2Q!$6Hlp+01@!$6Kf!#<M-p+01WQ24Q!$6?4p+01SO2S3y!$6E?Q26Q27p+01U!#7&$fH!xI$!xQ$p+01Q!$6<3!$4z%Q2AfD!#[k112!$2L$!$3C$!$3V$!s>%!$2p$!$47%!s+$!$4j$!$3T$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$!$3N/!s8$B!s+$C!v53C!#?_%s!#?_0rfqfp!#?_<p+0!y1$2S3z!#?b2ofnfmflfkfjfi!#?b0z!#?b2|fh!#?b2gfffefd!#?b3p+01B!vf/i2S1!|\%Si2T2V!uW%Ti2U2DG!s2$Ui2V1H!s1$VfzQ1lf{!{K%!{A'!{Q&y!{Q:!s=,!{T+!s9+!{Zof~!{WwV!{W=RO2S3{!{WJT!{W%!up,!{]/P!{]~!{]og013_S3|p+01@f}!uC'!#et$oQ1zQ1;!#>B%15JS3}!uh$m!#BK'!y@%!xo/3O3S3~!#4]$3g015hS40Q1Af}O2O3Q1lQ1f!sD%1!vY/!t<1Q!t7%!sn%AO3Q!si%~!si1A!si/!xU3D!}w&t!}w1sfrfq!}wAB!}w$41!}w3p!}y/!}w0!sR22uf}fi!}w3h!}y%!}w8C!#J^2!v$9C!v$'!ut%!v'0D!v'/g016JS4!zI$E!s`$f!}d$o!#=A$Q1S!su%2Q3O!tN%1!#}m'8O1O1S43O1S44O2!ss$87S45!ss$Q3H!wu+!sq-D!sq+DQ!s\%Q!sW%F!sW$!wc3I!wc&y!wc1xfwfv!wcAG!wc%!#hx3uft!xJ%fpfo!wc1!#hx2!v-%n!wf3!xG&!wf8H!wf/S47f0!ut0F!ut+F!ut1I!ut$g018QS48p+01Kp+01J!sz$fIfQf6O6!x\'@Q1=O1S49O1S4:g01:;S4;Q1D!s^$g01;@S4<!v/3J!uN$!$AL$gO1O4Q40Q49!}O$=!u|$<!t<$O2!y5$!t0$=O3!yS$3?!tv&K!wl%1p!s{&KO1Q3JO2S4>Q!#P7'45Q26Q1pg01<DS4?!s_%!sW-EQ1A!s6,O2Q3HQ3J!#OA&!su$@O<f!tr$>Q!#Qv-d!#Qv6d!zG%AQ3AO3S4BQ!#Qi>!#Pq$dO1Q4!#P[&4A!#Pl+FO<f_O4Q4BQ!#P\$e!#P\3e!#P\&IQ3KQ3!zf$O!sJ-!s6&O2Q3NQ3RQ3UQ!#NG,Q!#NB-Q3\Q!#Mg%!#JOG!s+/fQ3iO3S4C!#KK%!zz+S4DO3S4E!s>'!$17&O3g01<fS4FQ4C!#Km'qQ3u!#Ih$!#I\$!#IS$!#IK$!#IC$S4G!u4'!w;$1E!s%%f0f!t<$H!tI,!t;,Q4HO!#:?$!#I#%S4If0!v<&SO1!zY%O!#Hi$M!#Ho$!#Hd&W5cstr1!s5$W!#Hj$!#Hb$!#HY$i2X3Lk!#Hf$X!tb2!{X0!yr$S4J!tn9J!v-$=MS4K!sh%!sb0L!sb%!#L8$zQ4:Q!|p+NQ4<!$J~'!|X>KO2S4MQ4=O3S4NO2S4OO3i2Y1z!vv$Yf1!u,&4L!tp7S4Pf0!~S%!tL/MQ4<Q4P!tMEJO2!tJ$O2S4QO3Q4KQ1:g01=kS4R!#5L+!un2M!tI%S!ye/TO2S4Ug01?8S4VQ12Q1rO1S4Wg01?`S4XQ4W!sV$\O1S4Yg01@CS4ZQ4WQ4YO2O3S4[O2S4\O2S4]Q1:!#4w&:O1S4^Q1;Q49Q4^!u[,Of0!uU1!u0$A6S4_Q1<Q19g01AaS4`!s1%BJS4aQ1<g01BhS4bf0O1O4O3S4cO2S4dQ2Ai2Z2bsn10112F00021112Z00!t'%!v,'F!t+$!v`'LO2S4eO2O2O2S4fO3i2[1b!x'$[S4g!vp%!#96,TQ4\!#7z$gg01ChS4hQ!vh,!xH+3!zr,4SQ1SO2!sd&!}`1DKS4i!{B+!wk0!$BS$4j!$e#$4k!zc'!vi7P!#GI%0O2S4l!vt/dQ2A!v/QMO2S4mO2S4n!v2%oO3!{2%S4p!v,$AQ4jQ4pQ4i!zs0O!z-/Q4j!{V9qO2S4r!tq/!y@$4:f0!uF4!v13O!si%sO2S4t!si,S4uO3i2\1o!tv$\g01DgS4vQ1?!to24rO3!u#54jO2S4wO3!sy'!s-+4v!vE$?Q4:!#`V%4x!sf-O2S4yQ4yQ4rQ4wQ3EQ1:Q4x!sQ'zQ4yO2!sk$A!w5+O1S4{Q4{Q4qQ4j!#:;%1!t,&Q4{O2S4|!#<z+N!#<z1N!#<z'}!#<z4Q!#<u$N!sR/!#<u,!yh$!#<u%4@O<f4O4S4~Q4}!#<m/g!#<m6!$kL$50!#<m$51!#<mEgO1Q50!tP&50!#<m0bO4S52Q51!#<p%h!t-%3!#<s/!s;&4O2S55!#<y/R!#<y1!$>6$56!#<|/4GQ!#:-,V!#:->!#9}:!#9v$O8O8!u>$?!z3+2S57O8!#7;/4e!#71&58f1!#7{'58!z@0w!zv,O3!|Q'!sl/m!#9C$59O2!|&'!~Q,f0!~1;S5:!~4?N!#58$O2S5;!~-&\!#8|'EDS5<Q4mO1S5=!#7a%4^!su%f0O2S5>Q!s]+[Q3E!sD$oO2!sO/Q5=O2Q4oO3eQ!#7h&Q4`!s+$aQ1<Q4bQ59!un%g01FIS5?!tB$O6Q4uf0O6i2]2H!#>1$]Q4kg01G\S5@Q4j!sK%qf0O6!sE&!#3q+F!t0$UO2!#7?%S5Ag01H=S5B!#7T'6!#68;NQ5A!#6-W4M!vn'CO3e!t->4]!t-F!sk$g01ITS5D!uG%g01J9S5EQ4W!s7$[O3S5FO3S5Gg01JdS5HQ4UQ4W!sA$!uY'g01L4S5I!uU,G!#4|+9Q4c!x2$ZS5JO5S5KQ!u4/!s5$Q4^eS5L!wj$MGS5MQ2V!#5[$O2S5Ng01MhS5O!#N|$O1Q2X!#5y&!{@-S5PQ1jQ5NO1S5Qg01O3S5R!#e'%1!$Y]<43!$OE'1S5!$dG%S5TO1S5U!s_?!s%0!$^C31sO1S5V!t&,!s$=S5WQ4j!#8W+!#:a$p,2RI!#7R&!#Aj'5XQ3tQ!#6?$!#4z$53Q!#4W5!#4E0p-0!s%/Q!#HD%AQ1OQ3Wg01PES5Yg01Q1S5ZQ1Ag01QZS5[!sJ$iO2S5\Q!s?$Q!s:&!#4A+]!s9'gO2S5^O3S5_!x8$RCS5`O2!t2%Q5Y!sg02MO2S5a!s{1hO2S5bQ5^O3O3Q!sc%!#LF$O3O3S5c!#LM+XQ1AQ3Zf1Q!#sd$3O2S5dO4S5e!#Lg+^!#qBU!#LI$SO2S5fQ3gQ3i!#L@%S5g!#rI&!t$Yi!su$!#sg$I!x>+h!#MG&!t&C!#s_7g01RoS5i!sB7f5O6S5j!s`:Q!s[:6O6S5k!s[R7O6S5l!s[R8O6S5mQ!#v0W!wl$5UO2S5n!vu$f!wl+o!sxY!#R`05hO3Q4D!#vB%!#Re'!~hSIQ!~`KpO2S5q!xz'!vP:9O6S5rO7!s$,!yL,!ujV!vY%!#Ta'S5s!sVA4E!#yH+5n!wK'WO2O3S5t!#yH'S5uO8!#@M$!#UZDi2^4__x!#=}$^i2_4__p!#xI$_i2`4__p!#xI$`i2a4__p!sP%ai2b4__p4!s4$bi2c4__p5!s4$cS5v!#5G<p!#z8$2S5wQ1pf2!#3@$xQ1of5Q1of6Q1of7Q1of8!#_H%5Uf2O2S5!%/6'EQ1Ef2f4O2!#K5,5pO2f9!#A$&!#=<$z!sh+Q1Ef3f4O2S5{O2S5|!so&5{!#Kx-EQ5U!vo$S5}O2!$'T0!#zH4!s+$^!s+$_!s+$`!s+$a!s+$b!s+$cS5~f0Q3KQ3OQ1GQ3QO2S60!tK$!$n7RI!s%Q5S!{]E!s$AS61!$3J%S62Q1p!$3b,!#~5%S6!#I2%!sN+4Q3J!#HJ2f3f7fKO;!#HPS:g01SSQ5NQ!#?b+O2S65O6Q1n!s>1Q1O!s7$PQ5QO3O3g01T4S66!#hC/QQ2np!#v+$!#hC,p+0!#jn$@f~!#hI14s!y5,O2S67Q1Tf}f|f{fzfyfxfw!#h70!sU-S68O2S69!#h=%Kfv!#h=2!#i#%!#h=7P!#h=&Q4XQ12Q17O1S6!$@J$!xP%!y783!sA1I!sS1]!xH,;!x[5<!s95=Q4ZQ6:Q6=O2O3S6>g01UES6?g01V1S6@g01V]S6A!tt'{O1S6BQ2r!s_$BQ1WQ!s~$!sd$CQ4X!s;&2:O1S6D!sL-;!sL'EQ4[O5S6F!ub$5O1S6GQ24g01W=S6HQ1:Q!s+@g01Wj!#\p$6I!#L=%rO2Q6I!#\_&fyO2S6J!s8/~O2S6K!sm'!s]&Q2w!s^&S6L!sQ'!yM$O2S6M!tI1!sZ'69!t:1}O2S6N!t$4}!t$+OO4!t&++01BO2S6P!uS7!uC'!tc,Q!tB'7O2!t04{!sM+R!t-/AO2S6S!t$8p!#ca%6T!u7/{O2S6U!tS3t!t++VO4!u8$2A!w^=!s\'x!s\+W!vl+s!vl$X!u64z!sR+Y!wB-t!sT$Z!wB92u!sZ+[!t@&|O2S6\!tV3!sN,]!wD,Q2oO2S6^!u7>Q2s!s`+_!s9&!#ep%!#P1%f0!#9-$012[S6`!#Sf$6a!wf6|!sp+bO4S6c!wJ,@O2S6d!v`9v!s\+e!s8&zO2S6f!sN3!tv,g!wf%O4p,!%?_7!$v\/6h!#437O7S6iQ3EQ!%Pv$6!|k$jO1S6kQ40Q6jQ6>O2S6l!#Ut$6kg01XWS6mQ1DQ31O2Q6lO3dS6nQ3EQ3rQ6!zE$oQ!$9z&YYS6pQ6>O1Q6A!sP$q!t=&2Vg01ZYS6rQ!zz%sO1S6t!tE$sQ2XQ!s?$Q6FQ6GO4O2S6u!tS&tg01[ES6v!s~&u!s~$wg01\6S6xQ1!$&c'!ub%!#T2$69Q5FO3S6y!#Ov'5JQ6a!#3`$]LS6z!tb%^TS6{Q1!un$|!tW${Q1>g01_=S6}g01_fS6~Q6B!w^$Cf0!|,=!s+%gQ6f!}/%6dQ6LO4S70Q!#3m:1!#lT9P!x5$7!$#t/!xy'72Q6KQ!#3w2CO2S73!t41W!t402pQ!sw5RO4Q!#4V2!#3N,LO2S74!uE&\Q!|v%S75O4S76!#32A!#7A%S77Q6XQ!~]$!~P,[Q6NQ6e!su%8Q!}e3!}L+TO2Q!|h$79Q!#5F+QQ6UQ6VO4S7:!{|%S7;O5!|%$!xn%31!ul&6GO2S7<O3S7=!{{'O5p+01QO4!~A&FQ6zQ10Q6iO2S7>f1g01`VS7?Q7>O1O;g01adS7@!#@6/<Q6yQ1=g01c:S7AQ6}Q!y>-!#_,'f0O3S7BQ!tn+!tU/O1i2d1v!tS$dg01cbS7C!#Ya%6yQ!#jG+g01e2S7D!t'$y!#@80SO2S7EO2S7FQ4tQ!sK568!#l3,7!v-$HQ7F!sP6!#_w$69!#le-O2Q7HQ5HQ69!#]G&Q5B!s{0O6g01ePS7IQ1AQ1:Q4{Q7G!tn'E!z2'!tT/JO2S7Kg01emS7LQ1AQ7KQ7GQ4h!#B\,!#qH+O4O6O6Q!t/0!t+$5@Q4sO1O6O6!#w3$=g01fIS7M!vs%S7NO6!#o`$p+01MQ1A!$-A2RQ24!yo&!{:/!zT>4l!zT+OQ6SQ!zC'!xN$!#6z0Q!$800012Y!#tE%4Rg01feS7PQ4V!vx$XQ4WQ20Q!#w@$20O2O3S7QO2S7RO2Q!#w=%:f0!~/'0O2S7S!#fZ&S7T!#uH&T!sS+Q4Rf0Q!sf$!sP,!#uo21S!sH$O2Q7T!#op%7SO2!y-3!}C$!sO%S7UQ5B!s_+!#mU$:Q7U!t4$e!tJ+Q1T!tK,eQ7Pg01gJS7V!yI$hUS7Wg01i=S7XQ7PQ!#d`'7QO3O3S7Yg01iiS7ZQ7PQ4W!s>%6S7[!t?'YQ7SQ1:eO3S7\Q!#JF1R!xEQ!ue$p!#k7$S7]!xR+^!xR,S7_!xUAQ4XQ!#IV5I!#IA03!#Iq9!s%+~!#I5,7!%`K3S7!%G@3S7b!#I[%7b!yN%cg01k8S7dQ7X!#I$,cO1S7e!#I$+!sq$2O3!sI'S!sA-!%?w$3Q7QO4S7fQ6G!|9,!s+/!#;#-72!vl&7SO2S7g!#:G&73Q75!#E6$7_O4S7h!#@W7!s%/IQ2~O1S7!%DB%S7j!ud,kO2S7l!|x:Q3EQ!#@a'7cO2S7m!#@a&Q!#@\$6hO2Q7mO3dS7nQ!#@Q&Q6pQ7c!#@L'7o!sp$!#@43!v%$O4O2S7p!#@4&Q6v!sa%7p!sa$qg01kdS7r!yp$:!#9X%!v]8!s+0VQ6U!#<^%S!#>}%s!#>}SQ!#6c$t!#>}7uQ5>!#>}3DO2S7v!xD17!#>}3t!#>}6!#?\2!#>},MO2S7w!uE&!#>-+x!#K-C!#Ay%S7y!#>z8KQ6Q!u7$!~&DOO2S7z!~&&!#@y,W!#@^+O4S7{!~5&!yj1R!#7d,2i2e1tpB012e!#3~$f0O5Q7M!#3|4!{B&!z^:!#3%93Q!#Uh8I!s24!s++}O1S7|!~c/}!~v3!s$3S7~!#3-&~O2O3S80g01m3S81g01m_!~e&!#UP-!s{$!#3$+!#3C/|!#UE%82!#V9%2CO1S8!%<F$7O1S84Q4ZQ83Q84!sO%5O4S86!#3Q%!vG&3r!#He$nQS87g01noS88Q19Q7]Q7SO3O1S89!#31<IQ7iO1S8:O1S8;O1S8!%dr+8=O2S8>!#MG5!#3T,8?O2S8@n010!s#$20000S8A!#3eF80O2S8B!#3e17lO2Q8BO3dS8C!#3e/80!#3e'8D!#3e8!v=$O4O2S8E!#3e-!sa$8E!sa$Fg01o\S8G!{3$!#3b<!#3C-7uQ!#76,vQ!}>'!{c'f0!{b<!{]$E!wo%Q89!#H3%7lQ5EQ83Q19Q85O3O3S8H!sB,7<O3S8I!vu-101Q8Ag020kS8JQ89Q7kQ8=Q8?Q6G!y<$5!#wP%!w~%K!s4'!wg$LO9O4Q7MQ89Q3r!#Q9$f!wE$M!v~&87Q!yO&z!yO&f0O3!u,$!sF1!~}+QO2S8N!sS/!$U{6!#4X;!s+%QQ6K!#5;$7vQ6LO4!#7WSTO1O2S8O!#7W5!wz-!#6V'GO2S8!#\L96\!#69$8Q!#7e2!t,5!#\A/FO2S8R!u-8p+01P!t^'6SQ77O!#[tF6N!tY&S!#7l8PQ7y!#7l?3{!#7_&!tU+EO2S8T!t84U!#Sy+WO!#Xx-!zq$f1Q8>Q!~@5U!{W/U!$^z0f2K!#m=$ff1!yU<P!#FY%O1S8VQ3sO3!$6t&0!}p%!s1$!#Gf%7SO2S8WO3S8XdS8YQ8X!$<B%8WQ1A!t3+g022>S8Z!s]&3yO2S8[f0O2O1S8\!t5$!#Ji$f1Q20!$Ds&!to&!s]+{O2!#Jc$1S8]!tj%!$?V$8[!t</Q8Zf0!sO+^!t+-S8_f0p+01Sg022[S8`!s3'43S8a!s3$!$:L+U!$:L1UO!$:L%8b!$:L;U!sR/!$:L,UO!$:L1;O4Q8b!$:I/n!$:I6n!#7v$c!$:I$8d!$:IEnO1Q8c!#3o&c!$:I0iO4Q8d!$:F%oO!$P82!s8$!$P81Y!$:=1YO!$P86!$P52YQ1Af!~b$!$&VD!#zAVf!#}t08f!$uaBg025?S8!#}L&44O2!#z8+8h!#{wB!t/EQ8gg025fQ!$#n'!$|M$9O3S8!$+['8jO7S8k!#{KB!vr$!$Y~%f0O2Q3Of0!$Yx%S8lQ1oQ5wQ3Of1Q3Q!s;%m!#xX-!{N%[fD!$>_U!st$n!}:1!|&%!|c'o!|c$g026IS8p!sN3T!#Tw$8qO1S8r!}_%!sI&Z!|3&!sF$sQ6AO3!$D[%!sG&q!s:$S8t!s{-sO1S8u!}~&1000g026dS8vQ8qO1f0O4Q8tQ!#}]%!#@$&8Z!%'@$S8w!sy$Q1y!|6%f2f1O3S8x!&9='8y!sC,1f0O3S8zO!#5y'Z!$w}$S8{!ti&|!u$&8|!s],3f2O3S8}!sz'g027E!tO%f1n20!#7M&12!s-%0!#?f$!#`;$S8~!u4&8y!x+$E!s+$FS90!x5%VQ20!u'$91!tA+!s>'O3S92O1!#I&2[!#:e<!s+$8QQ7v!#9Y$!#:$'IO2S93!#Nb$9!#>1T!~v$S9!%Rz,S96O2S97!#>7474!#<O9P!#<O$98!#>&2!s~/!#fh,T!tr8!#6q$!tD&!#>A+I!#@e&S99O4O4S9:!#>1C73!sX&;!#>17!#@C+IQ6d!sQ&<!#O0HWO2S9=!#Z4&9>!u2,JO2S9?!v;4S!t-&@Q8TQ8S!#OQ%9AO4S9Bp,1FQ8>!#>?-Z!#ZcS!#N]0!#||59C!s95!#{u$:Q9DO2O3S9EQ!#ZB-!#|<-!sd$2O3Q!#|<$4S9F!#Yz;!z@D95O2S9G!ys8!xG'9A!#sf;!#Mj+O2S9H!vV8!#M119EO2S9I!#M118>O2Q9IO3dS9J!#M1/9E!#M1'9K!#M189!#r~'9L!#M1-!sa$9L!sa$MQ!#YkR8SQ8!#{s%9?!#I7:5>!vW0S9NO4Q7w!wK1;!}>3!~S2ZO1!$4\-!#Y;,4!x&8p+01V!}P+PQ!|:%!}<E!#4Z$S9O!}<8!t%+HO2S9PQ9@!}8IXO2S9Q!#YB'!#3S&98Q8RQ!#3&$!#HF'!y91[!#P[3eQ7WQ7XQ97!#wO$9RQ9G!#nQ%9!$cE,95!#oH$9!s'$T!sK:6!#mr,9UO2S9VQ9T!sP6!#GB$97!#oH19VQ7ZQ97!#oH-!s{/!#n:19U!ti&7JO2S9WQ!#o%$9WQ9UQ4h!#6|,!#o%?9SQ95Q5@Q95!#o%$!#\>$!#m6&Q2z!#m1/!#er$!s/$!#3@$!wV$YO2S9ZQ1!$eK'>O1S9[Q3rQ9[g027fS9\!$Oy%[!$eM-S9]!xO$>g028fS9^!sH&g029jS9_!$Lw+!$RS$!$T},7PO4S9`O2O2S9aO3O2Q2@!tH&b!#UF/!$SE$>Q!t+&Q4<!wL$NQ26!t-$!s%72O!#634c!xI%dO1S9eg02:g!&Jd$9fO3S9gO2S9h!#oE2!#ol&!v''Q!u~,Q9Z!v#,!tq29ZQ!us?f0!%No$S9i!uo$!ug4!tW5!z;'2yQ9Y!sb%j!tj4]!tU1f0!tT@Q1T!tU'k!tUEhQ1GQ2xQ1SO3S9l!#AI$Q2y!tc&!|o%mO3S9n!#P2%2y!ze$!v[7\Q!$h50!u+-!sA$!t_;!sO19eQ!x&%oO2S9p!#Q&&Q4KQ49Q9fQ49!tM;2z!tM<2zf0!v,:pO3i2g1l!t6$gQ4KQ3rQ3sQ!#[c$!t6'f!tv32z!tv&q!s|;!w''v!u%$!y^-eO2!s3+2zO2Q9f!uO$v!~=$9Q1>!#Gx%9r!sN'O1!s0/eQ2z!#w6%9r!sR's!sH,O2Q7LQ1:!ts$eg02;lS9tQ9dQ2y!#TG+Z!#TG1Z!#TG&9u!#TG;Z!sR/!#TG,Z!#TG2@O4S9vQ9u!#TJ/s!#TJ6s!~$%w!#TJ$9x!#TJEsO1Q9!$j{$AQ9w!#TJ0nO4S9yQ9x!#TM%t!t-%z!#TP/t!#@@&{!#TS/^!#TS1!%nu$9|!#TVB!#TL-!$Q}M!$Qp%M!#7]$}!s6&!#j1%9~Q4F!sR32x!sB$:0!$}^G!vc'!$sR%f0!t:$S:1!t2$S:2!s;%2xO2S:3!$}N&f0Q1GO1S:4!#RR4S:5!#RUA3O4!$j8$!}e$O2S:6O8!tT$>Q9g!{_-!|N%:7!#\n%>Q9oQ1>!}'&!|{$f0O2S:8!}00]!#3$&O2!$i&'3E!~h$pO2Q9!$g7/!sq,Q:7O2Q9hO3e!#8=-!#39-g02=<S:9!sC+!%?4+U!%?0>9=O!%?%-S::Q9cQ1e!#7K'2zp+01!$%x$;!&#+$40!sc$eO2S:;O2S:<!#=<&PO1g02>SS:=Q!sp$O2Q:;O3eQ57!|W&!s~&g02?^S:>Q1eO1S:?O3eS:@!~X&!#3&$9tQ2yQ9dQ!}A%!{|%9zQ!{\6!{Jm:0Q4FQ9~!z`R:3Q:2!zA'Q!z:9A!z:F<O6Q9kg02@!#>I%:BO6Q9m!$m?<2zO2S:C!#<r&:DQ5B!#=&&S:E!#Z`$!#9g4ZQ:D!#9g9!sA$!#;6FZ!{4,S:F!$/H%!t97!#?~;!sA$!t9;!sy%7PQ7VO6!#q7%2z!$/u+9XO3S:GO3S:HQ5HQ2zQ4W!s<&I!un'g02B8S:J!um,H!{A+9aO5S:KQ!u2/!s5$Q9[eO3Q5M!$T51!$m1'!}0/S:LQ5QQ!$l|'2]Q3>Q2!$BA+!#G[%fNQ!$j~$!{5s!$bo\fQ3oO3S:MQ3gQ!#7<,!saE:0!$cG+!s7%MQ3kO3S:N!#e#'!#ccKEf0!%Xe$:OQ:3O!%Xh&:!&:#,!s6$O!%]z$:PO!$]U$!|y=Q!|yB:Q!$Y^>!x?$!#5d$R!#_:2]!#QX<!#PE$9Q8R!#qm%T!#v5H!#SR/[O1O2S:SO!#v$>NO2S:!#^409O!s|02pQ:S!#TA7w!t[8p!#\y$!#V,%!#SC&!#TAC!#V_%S:U!#TA793Q98!#T4HYO2S:V!#T4&!#V7'9;!#Uw-O4S:W!#T75\!$,\G3!s%:!&JIAS:X!#]r%:X!#@M$Yg02CLS:ZQ6@!#]w%3A!#]w%3A!$9-7S!s<$9XO4S:[!#^,%!uA&!#]+2!#]/$;O1S:\!tT+2S:]!uh'Q9!%wP,S:^!#]5/:!vg$_!#]519HO2Q:_O3dS:`!#]5/:Y!#]5':a!#]58!u#$O4O2S:b!#]5-!sa$:b!sa$cg02D8S:d!$Q01\!#6n0!#A\%6zQ!$Pe,Q6}!yz=!xt%<Q8!#g;$!y0$!|cT\!v`%e!|c@OO2!sy0:U!|`4e!|`7:!#hM<X!t=&S:f!{r,!|cE!#3F&!|`7?Q9;!|`IZO2S:g!|`+!~V'9O!~>/!#]n%!#<K$9H!$-\$:!$CL'O5!#Uo$!#nb$!#bX%:^O2S:if1Q7?Q:i!$Or$2EOS:j!$Or1:HQ9`Q!$Om$!{T&!t&/O1Q!$O?':H!#<C,!#]y%:H!#fd&mO2S:kQ2z!s@31EQ:C!|m%2Q:kQ:I!#A5%!s9$!#]/1mQ1!&XE$E!#V5%2O2S:l!#]~%:lQ9mQ9l!#]i$f0O6S:mQ7MO7g02FfS:n!#TZ'!#H&JQ!#H&1op+01UO5!#w|'Q!#7q$p!#;8%!#\0$2LQ:!#|r'QO2O2g02H7S:q!tO&]!#\_+!#Lx$rO1S:sQ1ef[Q7Mg02INS:t!sT+!t}J:V!t}2u!#J%%:?p+01VQ!#I^/Q:=Q!sH$!#IY'!%8^$:?O2S:vO:O7!&+p$!#Li':sg02JbS:w!#Ik%x!'#@$2KlS:y!t|&^!t|Lg!t|2z!#L#&ep+01W!t|6z!t|/:vQ7MO;!%eT$!tr&^Q9eQ:xO3Q1Ng02M=S:{Q!t#'!%tE$!#V5%Q28Q1=Q:xO2S:|O1S:}O2S:~!#J,&}!#30'3S;0!#W]+_Q3HO2S;1!#W`+_!#W`&;2!#W`;_!sR/!#W`,_!#W`2EO4Q;2!#W]/x!#W]6xO1O1S;3!#W]$;4!#W]ExO1Q;!$2$&;3!#W]0sO4Q;4!#WZ%yO!$,%2!s8$S;5!$,+1c!#WW1c!uE%GQ!vq$;6!sC&!vz$;7!%3:1Q!#G=A!$,>r9}!%%wA3O6S;8O7S;9!$+w+!s~F!#Pz&!%$bG_S;:!us'!#3K&:1O!$$,$;;!#3]&E!%yF$1MO2S;<!#3,$;=!%yI5_S;>f0!#4-+!#?n+!$Gi&!#43$S;?Q1Gf<O!%y<$Mi2h!%yM$4!s7%hi2i!s7&!#H`$ii2j5cstr!$,R$j!#H`@!u@'rO2S;@!|>,`!#`u1`!|;+A!|;<`!sR/!|;-`!|;3FO4Q;A!|;0y!|;1;5!|/&!%_DFyO1!sW$!|/%5!|/1tO4Q;!%_D&z!|/4z!w1'!|+-d!|+2d!sH$;6Q!{q4!%,a0!{zk;8!%62Q4O6S;C!s[<!%8;;8jQ5k!%3;&S;D!|LI!#Q-$9~Q4DO3S;EQ3gQ!$5y'!|ZI!s+$`!s+$!&2{$bS;F!vn4of1Q1of2Q1of3Q1o!$6E$3QO2f!&H9'S;G!|R&;=!$-z,;H!&3e2K!%/y:S;I!%jU'5U!%NW&!%24-!#FQ%3JO!%292Q3K!tS%JQ62Q63Q64Q1Gf^!#[z%!#R{$!&+O$i!}DLEQ:r!uA/K!~f&L!#Af%!#B&'1M!#fs$2Q:r!#qL%!s9%3O4S;Mg02NIS;N!#;a&rQ2yO3S;OO1S;PQ40Q2WQ!''&'2b!#Ly2!&{D-S;QO4O2S;RQ1;Q2WO1S;!$BL,c!#341c!#34'T!#34;c!sR/!#34,c!#342IO4Q;T!#34/|!#<I6|!tw%U!#3@%V!#3@E|O1Q;U!#3@&U!#3@0wO4Q;V!#3@%}!#3@3}!#3@5g!#3@1g!#3@A!wB&!%G22bQ5_!%Fi3S;W!%Fg2!&;4$f!%Fw,2!s;'O4O4!#4,ZC!#]qX!%FB${O2S;XQ3g!&8j&f!#]6$;Y!#]|'!%Ca[6!{v$ZQ3gQ;X!#>S'j!%A'0g02OPS;[!#5b8k!t6G;!|~$\!#>c0!#51HL!#574S;]!x_4!#5+$!&9T$2pf0!&9h/Q61f1O2f3!#59&^g02P4S;_f5Q1pQ;QQ;=O!&9^7!#5;4S;`!#?M$;KQ2bO2S;aQ1oQ60Q;!}W$bQ64!%<2$1Gfa!#4g[;_!#4j+!#De$c!t=$!t~&:r!u@%deQ;NQ;dO1S;eeQ;eg02PNS;f!s^%Q1Gg02Q_S;gQ4!vK$2xO2S;h!s4&1H!#\N&IQ!'9d+S;iO2S;jQ2@!xF%!s-';RO5S;kf4f3g02RgS;lQ;O!$E=%1AQ;c!#6K%;iO2O3S;mQ1oQ3T!s+&;dO2S;nO2S;oO2f2Q;lQ;mQ;oQ7D!se$KQ!$%$%!#7S+p!#RI0!#W\+S;q!#Rs&!':r%f0!sF,!y@$eS;r!#7M$f2O6!#8<%;qQ;p!$&R,!#LL&O4S;sO6Q;l!ty$nQ7M!s2'dQ7Mf0!#Vf&g02SBS;tQ1GQ:rQ;cQ;kO4eO7S;ug02TIS;v!wD+!sB$S;wg02UTS;x!#P'%!we%x!sG%!&OT$f0f[Q3t!#O/1fQ:s!#O/$!&RT&!sj+g!sj1fQ2lf1f]!sj5g!sj,!&Pu%!sj+h!sj1bQ2kf2fb!sj5h!sj,!&Tt$g02VhS;!#RL&iQ2Kp+0!#;]$:!vu+!&5u%!%il,h!#:x1h!#:x'z!#:x;h!sR/!#:x,h!#:x2NO4Q;z!#:x-p!&1^$!#:{3!s>&O1S;{!#:~%|!#:~D!st';{!#;%&{!#;%0|O4Q;|!#;%$p+01C!#;+2!s;+S;}!#;21l!#;21l!#;28!{U'!&#p=!%Y,X4F!$TW&A!$Uc'S;~!#FB'!#8P9!$&GT2J!~{$<0!&%8$<1!#8f/!swA!#GD$<0!#9;QS<2!vV'zQ1Af1!xb%<3!#6f+!&K=$JO2S<4f2O2S<5Q;=!#6o%HQ<4!#8o8S<6f0!xJ,J!x_%Gf7!#Pn&!#8H\2K!s~,A!#AS%:r!t`&K!'=H$<7O2eO<!}b0i!}b,!}J%O4Q!}_+j!'5O$!}]2:f9f8p!&47$!}`'i!}`2i!}`'<8!}`<i!sR/!}`-i!}`3OO4Q<8!}`3C!#Qk1}!wm&9!}QICO1!sZ$!}Q%}!}Q1}O4Q<9!}Q,D!}Q7D!#EZ5m!}N2m!}N>!#Qh<!|LmF!|L%:!%^o+2EO1S<;!s>%<!|\U:!#{0M!|>/0!t[$S<=Q<;O2S<>Q:2!#{;+!#OB-<!#B=&!#{03!|$&S<?!|'RGQ!$E:=!s%~!s%~!s%,9!'Q#H!s$~!s$62S<@!#4//GO2O2S<A!#4/2j!#4/+!'BC%;MQ;PQ!#El,Q;gQ;hQ!#E:52@!#Rm$<BO5S<Cf;f:Q!#E='!#E#13TO2S<DO2S<EO2f0!#E#%<E!#E#+;pQ!#DW-!#D?'0O6Q!#Cv,<D!#Cv+3TQ7MQ7MO4S<FO4S<GO4O4Q!#Cx-<C!#Cx$<HQ!#Cs-<CO4S<IQ;l!#G:+2]Q2]O3S<J!s:,!#Vm%G!$Hi$<KO3S<LQ!u?%MO2Q3TQ;lQ<JQ<M!#6E&]O2!s:$L!ty$LQ1AQ<KQ1GQ5@Q1GO1O4Q<F!tv$7MO4g02X@Q1GQ2^Q1Og02YHS<Ng02ZQ!#I~&\O2!#I{&S!$OG%!wM-O4Q1jQ<NO1O3S<OO3S<PeS<QQ<Pg02[ZS<R!&~:%p+01n!#Du+<CQ<Of1f0ftQ3tO<!&~c+!y3&n!y3'O3g02\jS<SQ!&z]$p+01o!sD%fqO6!&zv+!s`&o!s`0^9S<T!#:s$20!'+b&!#:u1!&Ti$zO;!',2$!sn%20!sn'!',@,!sq+1!'2z$!so2Af@f?p+01@!sr21!{Q,!'3Y%!s>%2!s>+1>!x1$!$A<$<U!xp$>f0!sN&3!uJ,Q48f1!s:$!t#$fFf5f_!&>?0f1Q!&IO323!}Q%VO!&>QB21!&>Q'!&>N&Q!&>I,!s{0!#N<$<WO2S<X!$<1$<YQ1!&-32!te&3!&=F0!&-E9<Z!$$i0!&-E/23!#b`'<[!%F2'<\!$Sk2<W!$=w%Q!sB&AQ<!$|M&!tg6Q!&;:FS<]Q!tC+!$QZ$:!v`9!tm$^!&1=$<_!&1=-5:!si,!u''5<Q<^O1S<`!vX,5>!sN,!&0>'!v44<^!v&'aO!&0Y0<`O2Q<a!&0Y><_O!&3I$5?!tN$O6!v+&2Q<X!v+,!%#?$!vp$!#45$bQ5@Q<WO1S<cO!'Y+'!$B=&<XO2!$B:&<dQ5B!wQ+!&0Q8f2Q<d!wBE!uB&!sh;Y!shL!$+$$<XQ:GO3S<eQ5HQ<X!$A?&!ts+5I!t$&!$IO+5JO5S<f!tX0!s5$Q4^!$A4@!|I85!|I%gO2!u2,S<h!$AQ/5UQ5WQ<g!tR+!#3o%!&,d$!$AT$!#HW&25!#|Y$<i!#HZ'25!#HZ'j!#HZ:25!sR/!#HZ+!tn%!#HZ,S<kf[O4Q<j!#H]2O!#S?9OO1O1S<l!#Hl%m!#HlHOO1Q<l!tY&<l!#Hl/p+01JO4S<nQ<m!#Hr+P!t7%o!#Hu2!s>&pO2S<q!#H{-29!#H{029!wS%r!&0uG!&-x4!#g=/2Q5dO4f1!#g9+S<s!#S|B!&-MnqO2S<!%~@&S<u!&-KX!#tn=!&,h=!&,M<!&,2;!&+Rh<t!&+R,!&'B,!&'#/S<v!v'+!&%NN!s+$^!#h14!s+$!&OQ$cS<wQ!%}v&60!#tF+!%{I&2=!%{I/r!%{IV!$HT?<h!$HT%!$HQ128!$<'<!$<v9Z!$<v&<x!s;,aO2S<y!$<Y$!s;+fO2S<z!%%5$<{!$?LO26!}'%|O2S<!%uY'<~!$?R6iO2S=0!u+B_O2S=1!sm%=2Q!$?s1<|!#g=-O!%@F2hO2S=!%Q:;22O2S=4!us2cO2S=5!tX6\!uD'=6O4O4S=7O4S=8!%umFp+01`O2S=9!sh&:!$wc@dO2S=;!sk6]!tR+<!tR%=!$A9C24O2S=>O!%Ad2gO2S=?!t}<^!t8+@!s;,bO2S=A!sT6[!sT+BO4S=C!tk%DO4S=E!$A$$!$I/'f4!$KnD!#|#,1!%RF3!+5,+!s$'S=F!s95G!$Kv%=GO2O3S=HQ6?Q6@Q!&$Y$!%R#1!sg$!sM$I!%'326!%'R$=JQ9XO5S=K!%'-/!xn/!wS>6`!#Dv+!wV$LO1S=M!w['=?Q!vR%!%'&;!$Lt/=N!vk5O7S=OQ!$Ls-=HO2S=PO!$Ls0:]O2Q=PO3dS=Q!$Ls/=H!$Ls'=RQ!$Ls7!us$O!u7$SO!$Ls,!sa$=S!sa$TQ!%vx/f4!#B|&}!#B|$=U!#B[,Q=M!v=$!$Ly4!%p>&=I!%vVC=BQ=A!}|%=!%'j$S=V!#4dP7!vv%WO!$M2&S=X!#4a6jO2S=Y!tL1!&Sg02pQ=W!#4C6!#5@2!#46,3O2S=Z!u8&;Q!~:'[O4S=\!#3fA!#7c%S=]!#3Y@eO2S=^Q=@!t&%_!#3>D5!u2%!z^$!#6B&=2Q=5Q=6O4S=`!sp%aO4S=b!%v`/:]!$MY$=c!$MY,5!$MY3=OO2S=d!$MY$=dO1O;Q!%vH3=UQ1=Q!%vC1=IQ7BQ!tD+!t6/O!&@$$d!$Mk+=UQ<}!z2+!$MQ$=U!#Pd,|!#Lr$=!vA$fQ<}!sK6!#Lv%}O2!$M~&=fQ5HQ<}!#K+&Q5B!sq'!$N11=eQ<|Q5@Q<|!%t=,!%t+/24Q1!%t+229!#3m,!xu-!x&/7OQ=3Q!wQ%!#3B%!~{-5!%Qm-!#R?%!#?,3!#7G%!#3Z6!%np]!s>A!+8f0=g!s3/!+2<-!s9&i!s95j!#8+&j!#7D$k!%;p/!%bg-!sd$!$\|+!#8D/h!sA,!&o,$=gO1S=l!%0[%=l!t'%mO4S=n!%<N;!#AY-<~!#3m2!xK%HQ1tO1S=oO2O2S=pO2!#3b&=0Q=7!$X]$!#;w$q!$^O:!$^R$:O1S=rO1S=s!v,,tO2S=u!#8d6!#8a0kO2S=v!#8a1=NO2Q=vO3dS=w!#8a0k!#8a+x!#8a9n!#8a'y!#8a/kO1Q=y!sa$z!%<eG!#7Z-=X!%nH,=YQ=[!v@&a!{L'u!{L8!%970=>!$p6+=mO3S={O3S=|Q=p!~A'|!~A3=>O2Q!wm%!sM$ZQ=>!xz$m!~A$!x=%!sF$6!%lQ628Q!x/&!wU7Q!%lNG!s>5I!|z0!%lF/=!%lFD=!%lF&=!%lF$>0Q81g02_L!$ex&!+0c$cO1O1!|+-!%lK&!%l0$!%l$$2ZO1S>1!%l$%>!#Ak$>2O4S>3!|/&!uv&!%l$%2`>S>4Q19Q2wQ=pO3S>5Q2?!#@q5!{6->6O2S>7!%_z1>8!{GD>0O2S>9!{G3uO2Q>9O3dS>:!{G0>!%k9+>;!{G9!uN$!{G$><!{G/!sa$><!sa$=Q!%k4C!{D2!#3'45!z4&S>>!~{-!{a5!%kQ+!{`6!%kN&>5!#<y%=u!%kN+>2O3O3S>?!sB,7<O3S>@!%kN1>8Q8JQ>5Q=tQ2>Q>6!%kI%>2!#\;&>O2S>!'/j&!wt%B!%kI&>5Q3rQ!%k?'!xk+>>O3!%k:0!sA+!u~/7!u~&!sS&!#;Z1<!%I%D=@Q=^!#B'%Y!$jFT2:O1O2S>C!#D:'!ws68!ws+D!ws,!#BJ'mO2S>E!to7IQ=5!#C6$>F!#De2>C!#R&?lO2S>G!u>8p+026!t{'=?Q=!&3;%!#DiA=;!tY&H!#Di7=3Q=!&F{$!#DYC8!#DY+!t~+kO2S>I!tB4!#Hw$S>JQ<zQ=2O!$kG-!%kW&2?Q!~[5K!{]+8!#@e-i2k2K!'FY$k!%kT'!yo86!yo+S>L!%kW/!#;W%!s1$!%,#&wO2S>MO3S>NdS>OQ>N!#n0%>MQ!#cs$3rg02`kS>Pf!%l5&!t=/9!t=$S>!%b2$>RO2S>S!%kg1v!%kg,>P!tL,>D!s[%T!%kb->R!tG+!sS%f0O2S>U!%k]->Vf0g02aHS>WQ>QQ1aO2S>Xg02afQ>QO1S>Y!t@2>XO2S>Z!%b;%!%a10>P!%a1%>[!vO&O!%`R$!%?X%>\Q3O!sI%!sX,!$_l$>!%mn$S>^!%`s%>^Q3Of3f!$5`'g02c=!%`h>i2l1m!uO$li2m1n!s1$mS>_!tu&>\!xe$l!s+$mS>`f0!uG$W!wH&;!wH$!uz&af1O3S>bQ3O!sK$aO2!vv$?g02c]S>cp+02>Q1gO2Q1?Q!'YFj2?!'Pm/S>d!'Pph2!'Pp<2R!+heAQ26fE!#3l$p+02!'PU~!'PUn!xm%fn!wo$g02d=!s0$O1O6!wum>!wu2e!wujU!wu=Q!wuEp+02S!wx,O!wx~!wxof0f=Q1TQ;l!wZ&=!+MPJ>!+Ey4S>fO2S>g!sa$Q!st&!$&V$S>h!s<-!$'`+S>iQ!+0f/=O3S>jQ!++@/!s:$kQ!+$@'=O2S>l!tY,=!$K|&S>m!s<0!$L~$S>n!s9,!$M}$S>oO2S>pO2S>qO2S>rO2S>sO2S>tO2S>uO2S>vO2fEQ;lQ>gQ>vg02daS>w!v$+>fp+01X!vY0K!s9$O!+?y+!s6%!#wN$fFp+01SO4O4!s|$hQ>uf>!s1$iQ>tf?!s1$jQ>sfA!s1$kQ>rf@!s1$lQ>qfR!s1$mQ>pfG!s1$nQ>ofHfI!#=9&!s$,fQp+02!zI$1p+020p+01o!#@X+!zx2?O1O!%c`/S>x!#;q/=!#;q%y!']n$mp+01lp+01kp+01jp+01ip+01hp+01gp+0!'W4$ep+01dp+01cOEpB212S!s+$k!s+$]!s2-!s8+012k!#:H&L!%t|$!#=r9Q>S!%vS%!#=C7T!sc%!#=05U!s]-S>zf0Q>XQ!#<d-Z!%vD%!#<Y1[!s=&pf1!#;j+S>{Q1p!'MD$!sO']!%v<$>!%v<&>|Q5x!#<A'e;!%v'K>}!#<7&{!}f$!%v'&>~Q>bQ1pQ>aQ2vO2g02e[S?0!#5&2@!#HZD>JQ=0!#po1nO2S?1!#e~$?2!#HjP>O1O2S?3O2S?4!#f%&?5!#Hp5<!yj%?6!#Eq$!#Hp02!sl$7!#G=9?!s}&!%v83?3!#Hp>20O2S?9!uD8p+02:!#Hp&>IQ>HO4O4S?!%v4D=!%v4%?!%v48!#J0+I!#Ld&S?!#gf$?!#rzE<O2S?!#rz4!vX$!#rz3<z!t-&@Q=YQ>FO4S?A!#I5,>7!#9{'<!#9{-!|4'WQ?6g02f:Q3M!~q%!'x5&v!#83%Yf0g02fXS?BQ?6!$py$?Cg02g8!s6$M!$Wa4!$&m$!%QMH!&-i%!$WO$M!$WO'!#~k:Q3Pf!'>v$M!$2c$pQ?C!{x'g[Q>y!#`-3!s%~!s%K5TO1!s$~!s$$S?DO2!&%w'Q?D!%ge$?EO1!s9&!};%>!};&FQ1Eg02h<S?GQ?Dg02hYS?HQ?FQ?D!|X$?B!s3,O!&,s+i6!s='!+/5$!s1$S?IQ!%'}'?B!t:&?!t:&J!sJ&K!sZ%?K!s|&!sz,]Q!sK&!sF$!u2$2Q1o!s4&!sw+@!sw&L!sw&MO2!xq$M!#lp%!sw+jDQ!sK&Q?E!v1'H!sl&A!sl&N!sG%1S!uT-jjQ!s>'!s_,!tM'B!s_&O!sG&O!s_'Q?HQ!s<'!sW/C!#L]$!s>&!'/|3!'>E$2kPS?P!'=>0NO2S?Q!s:%g02l<S?R!s1&!$3B$!%v>'?SQ5aO3S?T!'=X'Y!s^+mF!s-&o!y&%O2!sK$S?U!t=&!t2'Q5aQ5\!#H0$Q5`!xn$!$vt$!th+!sQ+?TQ5]!t80Q!sv9]!sv2!'?;+!#32'!'>vE!$6dU5fQ!&:i'!y?%V!#3^&!&:gA5g!$v-$8!$72C!s=8g02nXS?W!u%U?VQ4FQ5!&=I&O6!%,BN!$\;'=oO2O3S?X!%hr'g02o<!t/&5hO3Q3i!+3M+8!$:jf!$]\$vO2S?Y!w+4!s}9!&?7-!sH9!va;!${a[1uO2Q!&AK/?Z!s^B!#:8,1v!$ja+?[O7S?\!wh-5k!$:@$!$:D]!~x2!#6L,f2!%1E$!#3o&Eg02o_S?]!s7&!#8&&f!#p1$Q1EQ?GQ?Df4!${h%!&?&'pf3!#_>%!t%'3O2Q3Of3!'tk&!s?&u!'<S$pf4!,Dh%Q!t<'f9!#Pf1!';oOf0Q?]!&Bu$?DO2f2!$R~$Ef6f7f8!#VD%O:!#=u$i2n1!+6z$ni2o1q!s1$oi2p2H!$kP$pi2q2H!%<s$qi2r2H!'my$r!#Jw&212V!s+$kQ?]eO!sP%!#KOAn0112[01!#k<$f0O1!sJ-[ODOD!$O8%=LO2g030<S?^p+024!$IV+6!$k/026O!$IS%?_!$IS;6!sR/!$IS,6O!$k/1\O4Q?_!$IP2P!$IP0<p!$IA$?`!$IAHPO1!sZ$!$IA$p!$IA3KO4Q?`!$I>+QO!$k25!s;$!$k202:!$I51:!sH%!%g%L!#3FC8h!}&CS?aQ1AQ!&J50!&JJ%?b!zv/S?cf0p+02<f!yE'!&J8P6!#NM28Q=OO4eODi2s3sf!%p7$si2t3sf!#R}$ti2u3RD!#FR$ui2v4Heqm!s4$vi2w2m!s@%wi2x3ST!t]%xi2y3ST!zY%yi2z3WM!s3%zi2{3MU!s3%{i2|3dWD!s3$|i2}3dSC!s3$}i2~3dHd!s3$~i303FRTpB2130i313FRL!s3$1i324GO!t7%32i334SHB!s4%3i344LAY!s4%!$lp$}i354dHP!v5$35i369diet_hull!s9$6!t?'75Hl_st!s;$7i385Ha!s5'8i395Hn!s5'9i3:2C!xE$3:i3;3MI!tA%;i3<2HB!s2$<!&`U2]!%be,!%b>-^p!&-L&!$[O%d!$[B$?dO3!#M5-eO!vT%s!s+$t!s4&!+G1$]!s2-f!s>1012f!#Ui%8V!#V:$!&[>;\!#Wq1!&Zw/]!#Wq-!&Z_/^!#Wq-?e!&ZP%Q!&QH-o!tH&!&Q1'r!#Wm%!s4%s!&P:,!s:'q!#m/$?!u4+u!t5&!#G<$31US?g!&P_+?f!#:I&!&P_'w!#nK$8!'oy&?hQ8z!sC'{!t,&i!#:c&iQ8}!t'+27!#XmC!&1}$mS?j!#;g&h!}i$!#m~&?kQ91Q92Q!#X`31[Q24Q!&Iw&@!xy'p!&FG0O4!#<m&!%>h0?R!s+$SQ5]O3Q5^!%>s3!%KSN!#?SA!%'6'20!#?S,l!#A`Y?l!#@/,;!#@%J_!u}'z!+L%$20O3S?m!s6&1!s6$!#>K+3!#>99_f0Q?]p+01Xf!'<U$O!$xq%!#6T%!|WH!#<y9!sJ%[OD!}K&tQ4nQ?!~7$M!%${+O!%${1O!#<r'n!%${;O!sR/!%${,O!#<r25O4Q?n!%GW/h!#<o054!#<o%o!%GKEhO1!sW$!tA$54!%$u0cO4Q?o!%GK%i!#<f2!s8%!%$o1S!#<c01S!#<c3?aQ!#;1%1Uf>!#;1g1QQ6i!#673i3=2R!s8$3=!xJ'213=i3>2LkpB013>i3?2Rc!s2$!+aQ$2!~e+1012!~n&i3@1a!sc$@i3A2_H!sW$A!yA$r!s]=!sX%!sL$S!s+$T!s+$U!s+$!#?d$!$v#%!#iT$@!+L?&O!&^-'!s2&!+Fb'O!+LC2O!&^v'O!+LG-O!&^9+?pO!+U&rC!+LQvZ!#uh;1V!#uhD!+LN%X!+LN&!uw$IfHO!$ri$!#v%&1T!+U1~!+U1n!xQ,z!y='f!+RB&7f6O3S?qO3Q47!#5f%2!sO-Q!+Rq05f4O3S?r!#3$%!sJ86f5O3S?!$,4&!sJ3@!s--p-0f0Q3TQ?]!$pO$g!$0c$!$','3B1e!|0$BQ7MQ?qf0O6Q?]Q?0Q47f0!~Q&r!{m$]!#6Z$012]!{w0!#Os&1O2S?t!+`8%vO2S?uO2S?vQ3!v8/Q?p!u>&=f<!{q%!u_-!,pI$f3!|]+>f=!sK$7I!uP1!s-3!w?+0f5f0!uc212Y12g!u^&?r!t%&?f!$:4$6!w~/4f>!t<2A!t73Af0f7f1!t2@s!t2&@f?O3!++%&!x&$@!#8K&f7fAO3!+NK%Af8fB!$}4%AfC!#8V&!tc&9fCO3S?wQ?v!+aF+;!'#|4!,AY%p!+Lp$!'cK1Hp+01!sM$F!+Lq@!,Ah$?!%ML/Q1Tp!+OR&Dp+01Cp+01Bp!'dK,!'cr/!sd2!'cl$Rf}!'cl2!'dZ%!'cl7!,B$/i3C3DG'pB113Ci3D2Hd!s2$D!}F'012Y!vR/!vn$f0Q?w!vs$!s<&D!zu5F!#Wj$F!#Wj&3x!vu3Y!vu,J!vu4I!vz-!vu@W!vu%y!vu6F!vzA!vx1y!vx6Sf~!vx3!vz&!vx8X!#6;23C!vk'012g!v:,E!v:%E!v:'!z;+EO3Q!+Zt$VfG!}P;pB!#HI'g!}lB1!+iv'1f4!+n0$O3i3E2l!|v43@13!#{M$!&Tc%i3F3appp?100013FS?zfF!st%p+01T!#=#,2S?{fE!+\j2!+XR/VO!+[T&GO!+XO/VO1Q?{!#^>'!sd9W!sd+H!sd1WO1Q?zfG!tf,U!tf/O2!#<R8!z3$K!z34Jp!z8,!z3@X!z3%|!z36!~i&!z8;!z31|!z36!sl$@!z63~!z8%!z68Y!z6/!+\u<Y!vc+J!vc1Z!vc%J!vc,X!vc2!+]%$[fL!+\~2fL!#cJ$L!+Y70[!+\^5fM!sQ%M!sQ1\!+\X7_!wm,P!wm4Op+01Np+01M!wmA]!wm%}!wm6Lp!+Zt/!#3u-+01F!wm1}!wm6Yp+01E!wm2p!x`6!wy8^!wy3!vC'O!vC%O!vC';1g032Wp+01`!~%&QfPO3S?~!wu,^!wu,S@0fO!}@&l!s\%?~O2Q1l!#DN%`!#DN%?~!t-$@0!wn+!sU$a!t3&RfQO3S@1!sa/a!sa&@!vg&!tM'_!yD/!x83d!x8,U!x84!wQ$Sp+01R!x8A!,FK$@2!x86Qp+01Pp!y-2!xQ+!x80!sg2!x8%^p!#9x$!x84!y'3!x88!,Fu2!ve%!,l}$AfTfS!#Ku$!vb'd!#Hm/UfT!|p&!vk+b!vk03|!s^&e!s^0VfU!s^%S@3!t=&!s[%!,|j$!#6F7Q@3O!+hV,c!~b,Q@3O!+lDF!tY&f!tY0WfV!tY'4!t-/d!t-/4O!+la=i!y8,Z!y84!|u$Xp+01W!y8Ag!y8%5!y86Vp+01Up!z-2!yQ+!y815!y86cp!#WF$!y84!z'3!y88h!#7ED!vx&h!vx0YfX!#Nz%!vu-f!vu-!s[%i!s[0ZfY!#OW&!w8-42!sS&j!sS0[fZ!x&'!vb$h!+n,6hO!+jD&h!#7`+Q@6!#815!t]$!sU+i!sU-!tL%k!tL0\f[!{c&!#8P6n!y+,_!y+4!}i$]p+01\!y+Al!y+%7!y+6[p+01Zp!yz2!yE+!y+17!y+6hp!'8^$!y+4!yw3!y+8m!#8P9p!$[/$!vb&k!vb4n!vb0_f^!vb/48p!$Dk'f`fnfvfE!%Kz0!sF$!%K}41o!uQ$!%Kz?f`!%Kw-3?!tb+20!tb0af`O3O2S@8O2S@9!#aA'1E!#t5%0!#_m$@8O1S@:O2S@;!#aT$@<!#aT7Q@9Q@;g034AS@=!sF$?!#`d&!$BL$cQ26!s%&1Eg034gS@>!th&!tA+!#x#-0!{}$@8Q@:!s>&@:O2OB!#bF-1O4Q@<!#yO+1!#yO11!#c[&@?!#yO;1!sR/!tN-!#am%!t;,AO4Q@?!#yO2K!%Cy9!-3\$@@!#cm$@A!#y^HKO1Q@@!uf'@!#y^3FO4Q@A!#y^+L!#y^6L!#y^55O!#y^0!%FR%G!y,0gf!&eh$@B!s{/@BO!#dM2!+[T/2:!+[TC!%c'Ai3G3Lc!#bi$G!vg&1!+n_5!y&%S@!$gZ,!$7N+Q@C!#VE&!s]3!v,$S@D!wD&!|w/3!+nZEfcO2S@E!|g+!#Sy$!+nL'@D!t]7S@F!+nL522Q4<Q@F!t?Bb!%Vv?!uU32!t>%G!tU,S@HO2S@IQ4\O2S@JQ1!%W-8p+024!%W1F!$K20!%W-+fdO2S@KO!%W0$!%W'&@L!%W'2@H!+lY&@LQ4hQ!t{,!'2/+!xg,@!%`v$!s_&!'3;+!#x>&1EQ<V!%->$@!$Qs&!uR85Q!+l0^feO2S@NO2S@O!#<q$P!#yO'@Q!%YB&VQ@Q!+l,124!wr/!tz$!y77RO2S@S!tn/!+l,425!%W%/S@TO!%Y%'!+k[224Q@SO3!tU5<VO2S@UO!+k[:!+kO,24O2S@VQ@VQ@SQ@UQ3EQ4zQ@VO!+kC,!+k;$@RQ<VQ!+k#&!#9^%3!#3W/dfc!#3W$WO2S@X!#9^43!#9^%WO1S@YO2S@Z!#7W%[!#9^9XQ@ZQ!#9YEQ!#9T$3!t7-!#8+-3!#39$WQ@Y!#6l&Y!#9T24O4S@\Q@[!#9W+4!#9W14!#9W']!#9W;4!sR/!tQ-!xt&^!tA/DO4S@_Q@]!#9]2N!#9]9N!#9]$`!#9]%a!#9]HNO1Q@`!uo'`!#9]3IO4S@bQ@a!#9`+!%Wi$@c!#8f%<lO2S@d!#9Z/8!#9Z18!uW%e!#9]2jfi!y+%fO1S@g!#9`,!,j~$@h!#9c==!#9cb!#9\$O8O8Q!+n53@K!+n5&@i!+n5,@i!|r0!%Bj'!+n59@N!$/Z$@j!%cv1!#3n:f!#6>%2S@kO!%d@3@NO1S@l!#7j+5>Q!sN+!%d@&@!%F1%!%c}'@lO2Q@P!%c}>@j!%c}+@NO1O6Q@T!&~m,@MQ5@Q<V!s@%R!'#/<@IO!+mH'@mQ5B!#8>'6!#7A;3Q@m!#7AW@E!vJ'n!+mC=23Q@J!t-F!sk%!%+I$@I!'Ga$@oQ5HQ@IQ!+l~1Q!+ly&23Q@o!#6B'5JO5S@pQ!t^/!s5$!%d<C!y`/S@q!%cw6V!#7Y+!#99$!%cw-!#4K$!#36$!}e%@cQ!}K6@eQ@gQ!|e25v!%ZCJ4f8!%ZC=!|}I!%ZO@!ur$O!%ZO56!#Pn%g!#Pn3!$j'-!#Pn0<!%Jh/S@r!#P\%cp+01bp+01ap+01`p+01_p!#Qa'!#P\/!sj/S@sO2S@t!#Pb$!#Ny$\!#Pb5!#Qd2!#Pb62!%4+'Q6>!+H+$!$gvD:fQ!%Zk%Q=;!%1R@@!+PO&Q=5!%5e'!$cZ0=<!sR'r!$fK&<z!st3?!%Yj$Q<yQ<xO!%/~==@!%/m8AQ=BO!%/m>6`!#5/%u!%MF'!sP'=6Q=9!uP2!vu$!$ir&@vO!%/h-!+8I/!w$,O7S@wQ6nQ6qQ6wQ!+Ka22!%8<&@t!~U&x!~1-Q@u!tM$!%Sj<!+KBE@vQ!%]S%!uS$LO4S@y!'c_D<g!{#/!uk+z!xl$!xB&3!wL34!$k|0!sj5R!xy56IQ?7!tn&!ww'S@{O4S@|!x]:2!x]9!%R=$O4S@}!%M~,9!yp,=<!yb'S@~!x&%SA0!+HQ5!~T$!%RT3@wO2SA1!%RT$A1!%RT8@x!%RT56CQ7BQ!t98!%RT4@x!#H<,!%Fl%@!$w]&<bO2SA2Q<X!s@31EQ@s!#IP,A3O2SA4QA2!sP6!#;y%tO!'Y$0A4Q5HQ@t!'Y$-!s{/!%R}1A3!#4U%7JO2SA5!&-`%A5QA3Q4h!#4o,!'Y$?<bQ<WQ<c!%Sg5feQ!%Sd47!#4\+!y9/!xd0OQ<zQ!xS'!}W66!#|r0012YQ7[Q!+D]327!t8B!s+&!$r>/ffO2SA6!#3Z&!tX+SA7!t[AQ7cQ!+B1=!}n/@z!%]|,=3Q@{!#5t$A7O4SA8!y~%l!ui:Q7nQ7oQ7q!%OEG!%m_E!%l=5IO4SA9!%Os-!%S5+!sl%!%iyBfgO2SA:O!%eA2SA;!+=/627!xB-!%P]'!+=&<27Q!vFAQ80Q!+:4'!sQ&!+5C%!++b&A6!++X&A<!+,d7A=!wI;8CQ8DQ8F!%KGD!wF/A9!xe/!vp,!v1'!+7U/!v06!%K,&A<Q8HQ!+7-3A=Q8JQA<!+7%58KQ!+6k+A<Q!%JH-!v-,:!+6aEfi!+0/'!%JG6;!#?sD=<!%G%&Q=0!+6[W!&#I%A>!zu6!w$-!%I,1>J!#;%2!sg5R!%#N$!t[7p!%er$!#@d%!%Gk+!#;,8>F!#;,8!%JD&!|KBjO2SA?!|K+!%iq&=]Q!%gs'!#5r'!+5J/2:!$3f2!+5D;fh!+5A+A@!$Ur%!+4q;!+45+!sc%kO2O2SAA!+4s%AB!%H21!+4s:!uL$!+&e%AC!%H7-AAQ8_f0fkQ8`fkQ8afk!#[_/:!#UY/kfjO3O2SADO2SAE!#[_4:!#W`$ADO1SAFO2SAG!#Y_$AH!#[_8AEQAG!#[_M:!t7-!#Z4-!$do$ADQAF!s>&AF!#[_2;O4QAH!#[\+;!#[\1;!#[\&AI!#[\;;!sR/!tN-;O!#n51KO4QAI!#[V2U!#[V9UO1O1SAJ!#[V$AK!#[VHUO1QA!,aF&AJ!#[V3PO4QAK!#[S+V!#n56V!#n55?!#[Y1!%:t$!#[V1qfp!x{%L!s{/ALO!#n521!$iAV?\!$iA+!+4fHwQ!+4;2fuf_!#\^a!|~$M!|c1fk!|Z+N!}x&!+4</fl!+3q$AOO1SAP!%P|%!sF%Zfm!sC&Q!$b$,!sD&AO!%;5$AR!su,AQO1SAS!$bz-8vQAO!$,h%ARQ8~Q90f0fn!+1f&AT!+3%+n!$]A$AU!+1c32@!#6@5!%:BE!%8h/SAVO2SAW!#8V4?7Q!%8@0!%7IBf!%hV$6bO4Q??Q!%6l$SAXO4SAY!#6r$!+,}-2?!#?['9EQ!++@=!uI/?5!tp9AX!'}E6!t1,O7Q9JQ9KQ!+&4U>FQ=Y!v<%?!+&4+9NO4Q=!sb1?!+%m&>x!#;]&!%=N2!#;],;!w:'>GQ?!+%FH!%@,%SAZ!%<N8EQ?!+%9Efp!wo-!#UG&?8!%>%+O!+%372@!#EC6WQ7XQAW!#Ty$A[Q?4!#N:%A[!z01SO2SA\O2SA]!sK9AV!#O1-^O2SA_QA]!sP6!#;Z%W!#O12_Q7ZQAW!#O1-!s{/!#O12^!ti&!#O1$`!#O1&`QA^Q4h!|5-!#O1?A\Q?3Q5@Q?3!+%34!+$_'!'dR32@!#xN-SAa!wh$!'dT%!sC$!+#w%!'ef>2@!'yv'AbO2SAc!#hm'4!'~zA2@!'ez;!sA%!'~U:!t24!'~B4!uC7k!stD9lQ!'}ME2A!'}M;!sA%!'i=E2A!vU,dO2SAe!#Bb&Q!'}MB2AQ!'}M:!sA$!'}M:!t1+!'}HI!t6%!tq%f!sw@!'}H2!y&$!'}H&2@!'}H4!'}<&2@!'}<&!s0%!'}<&!'}0&2@O1!'}00Q!'}'0!#E8%?!#?;/pfo!#?;$gO2SAh!#E84!#AB%AgO1SAiO2SAj!#C;%k!#E89hQAj!#E8M?!t7-!#Ch-!#A:$AgQAi!#BP&i!#E82@O4SAlQAk!#E;+@!#E;1@!#E;'m!#E;;@!sR/!tQ-@!#E;2PO4SAnQAm!#E>2Z!#E>9Z!#E>$o!#E>%p!#E>HZO1QAo!ul'o!#E>3UO4SAqQAp!#EA+[!t7%r!#ED2!/YW$2SAs!#EG/D!#EG1D!sK%t!#EJ2vfu!y5%uO1SAv!#EM,!s7$wO2SAxQ!'}K%!#ChH!'}W$!'}L,Ab!{c-!|R&y!#MG%>QAdQ!'}L'!'}B02B!'}B;AeO2QAf!'}B9AyO2QAc!'}B-!tJ%!#3-+!'}=&2@!'X<J?>O!'X</Az!'}=629!'XD4A!'XD0!'|Q9!{M%!z;%!xj%ArQ!xD6AtQAvQAxQ!'zl%!w[M!'zx$Q!'zn4:DQ!'zE;2?!'zE;!sA%!#8-F?!'zE,A{!'zE:2?!#;I<?!'zE>!sy%!'zE&:HQ!'ys+Q!'yn&2?!'yn3A|Q!t[/!s5$!'yn:!'yXJs!#z1%!x<UQ!x<N!#y<%!'ur32B!#F+<!s+$>HQ>I!#Gb%9!&$mU@!#3M$}!#]?6=!,Fu0A!&k;02pQA}!#qB74!tN8p!%\O$!#H`%!#Go&!#H`D!#J8$SA~!#H`7?1Q?!'ueEfq!#H`,!#JP&?;!#J8-O4SB0!#Hc5A!#M\':YQ!'so'!sQ&!%80,Ad!#wF,B1Q:`Q:aQ:cQ!'qw22A!'qw1!#6/$!'qwR?<Q>G!xh&7!xhVA!xh$B!#c%7!ww+4O!'qw0A~!xr3B!+Pt7!yQ2!xr/=!t='!x%+!xrD!{H'!xo8?Q?!'qtEfr!xo,!z_+AZ!zG/!#NQ%!'q`AB!vT$3!#wW$B3O1O;Q!'q[?!y@'!'q[0!'om%Q!'oh&2A!#:UJ!uE$!vg&!#:_0B4p+02:!'or$!'og4B4!#]^&Q!v&$!'ob&2BQ:s!'lQ%AQ7MQ!'oM&2B!tb0>eO3SB5!'o#-2;!#;c4!sH$!'m%,!'nt2!t=%!'ng$Q!'nb&2C!t91dO3SB6!'n<-2<!t966!'n<A2C!'n<,Q:{Q!sz'O3O4Q:~Q!'m^&!#H8%D!#B%/uftO3O2SB7O2SB8!#H84D!#D<$B7O1SB9O2SB:!#F8$B;!#H88B8QB:!#H8MD!t7-!#Fe-D!x6$B7QB9!s>&B9!#H82EO4QB;!#H5+E!#H51E!#H5&B<!#H5;E!sR/!tN-E!#3B$=!t>/UO4QB<!#H52_!#H59_O1O1SB>!#H5$B?!#H5H_O1QB>!ui'>!#H53ZO4QB?!#H2+`!#fM6!s;$SB@!#fP1I!#H/1IO!#fP5{fz!y%%A!s~/B!$c0$!'<w4;:Q;>f0Q!'lW$>O3SBBpB!'9h2i3H5cstr3pB213H!#>uLQ!'lE&!z}&EQAuO2SBC!zi5EO1QAwO2SBD!xd&E!za:CQBD!zaN!t//B=QAuQA!+M^&Aw!zR3FO4QBE!zR,F!zR2F!zR+F!zR<F!sR/!zR-F!#Oa2VO4QBF!zO3`!zO1B!$\v%BG!z@I`O1!sZ$!z@%!$\v4[O4QBG!z@,a!z@7a!#mg5J!z=2J!z=7|f{!z=%H!z=0H!z=;FQ;If0Q!'i:0p+01F!'[T:!z=QL!'<=&RQ!'gZ&!zI&H!u-0yfx!u-%IO2SBJ!z]5H!#6H%IO1SBKO2SBL!xw&M!ze:JQBL!zeNH!t7-!yL/!vY%BIQB!,7i&BK!zt3IO4QB!%IX+2I!zt2I!zt+N!zt<I!sR/!tN-I!zt3YO4QBN!zt3c!#6E9c!#4z$O!{'&P!{'IcO1QBO!uf'O!{'4^O4QBP!{',d!{'7d!{'6M!{'2M!{'6p!%8&$!x~%Q!{-0QO1SBR!{19]Q;`f0Q;aQ!'c^/p+01I!{3ideQ!'c?$Q;uQ;w!']1'!'=b+!'^a-p+01A!']432K!'^d;2L!'^d6p+01C!sm5L!'^g;2M!'^g6p+01H!sm5M!'^j2!'T+'2N!&8P%f!'^e6p+01b!~-0M!~-0~f}!x-%SO2SBT!~-5M!~-&SO1SBUO2SBV!|1&W!~-:TQBV!~-NM!t7-!|^/!z0%BSQB!'rZ&BU!~-3NO4QBW!~-,!-L,12!-L,'BX!~-<N!sR/!tN-!-Ro$BY!t>/!|]$X!~13h!~1:!-Jn$BZ!~1&[!~1IhO1QBZ!ui'Z!~14cO4QB[!~1,i!~17!s;$SB\!~42!-L612R!~4:!%8C$!y/%]!~70]!#:?9<2Q!']K/21!te%Gf8O3!~2g!']W6f!#4g%:rO2Q!']L52N!']L1f!|F/O!']L@n!|D0NQBQO2SB^!|05NO1QBRO2SB_!z'&`!|$:^QB_!|$N!zX/BYQBQQBR!y-'R!{q3OO4QB`!{q,!%]S12!%]S'Ba!{q<O!sR/!{q-!%]S3_O4QBa!{n3i!#Bo1\!{_&b!{_IiO1!sZ$!uW%\!{_4dO4QBb!{_,j!{_7j!#:j5!%]b1!&MH$!{\6!%@~$!{\%!+<'-QBc!{\-!'\C$!z{P!'Wt32O!'Wt9<HQ<IQ<QQ<PQ!'Rl-2S!'Rl5p+01Z!'Ro72S!'Oi,!'Rj-2T!s?%p+01W!'Rm4!sE'!s^%!'Qu&U!'Rh>p+01`!'Qw1U!'Rk>V!'Rk@e!sr2V!'Rk9W!'Rk-!'Ra3X!'Ra5Xp+01JfFf5fn!$zT0!'Ra7XO!%,b3QO!'RAB!,<P$BdO2SBe!'RA$BfQ1!$iM&<ZQ4f!$y:'B!-fm3Bd!'Q?&!sB&AQBd!|F&4^Q<]!se,!'Pa'O!$kF0f!$j|44MO1SBh!tU,5>!tU-Q!$j|$5CO!$j|0BhO2!-T^%!$j|:4N!$j|+4M!'O{/B!#q3'!'O{+Bd!${:$5@QBd!&Z=$!$,}0Be!'Ou+BiQ5B!v/+!$k'8f2QBi!wg/!-X=>!sh<f!shL!$_3$Be!'3w$BjQ5HQBe!'Ou;B!-U/+5JO5SBk!tX0BkQ5L!'OqT!/os$BlO!'Oq-Bm!$jx5Bl!#oj2!'Oq3!#:|%Z!#5a2Lp+01K!#5a$nO2SBo!#;>4Z!#DH%nO1SBpO2SBq!#9X%r!#;F9oQBq!#;FMZ!t7-!#:,-!,#8$BnQB!&,E&Bp!#;U2[O4QBr!#;U+[!#;U1[!#;U's!#;U;[!sR/!tN-!+gl$Bt!t>/kO4QBs!#;X125!#DH825!#B}$u!#;g%v!#;gG!st$Bu!ui'u!#;g220O4QBv!#;g'26!#;g5!s;%SBw!#;j1_!#;j1_!#;j9!%>O$!y/%x!#;j/xO1SByO!$FM0!'LUBd!$q8-p+01Z!$q;~Q!|5$!$q;6!+n7B!#oc4?O!&xS-p+02FO2SBz!s;2KO2SB{!$j7$B|!#r6P!y~&}O2SB~!t=&SC0!#r<6NO2SC1!u%BD!sj+!'L^3B!#xN7!s`+MO2SC!'L^<WO2SC!'L^12HO2SC!'L^52A!tU+!$jn$C7O4SC!'L^J2E!se+9!'@$?2IO2SC!sh7B!sh+;!tO%<!&X_C1!ux$!,Op&!sq,LO2SC>!tz<C!t8+?!s;,GO2SC@!sT6@!sT+AO4SC!$nj$CCO4SCD!#zB1!'2Y,=HQ!'JZ1!vj/!uR0cQC>Q!s~%!'=k4!'Ih-CEQ=QQ=RQ!'HD;B~!#;K$CF!#;&,!-@;$!'HDaCAQC@!yb%C>!|G%CG!|GQ!+nP$CH!#{W'SCI!|D7OO2SCJ!tL19!|%3CH!|%7!|{3!x5-XO2SC!,qS%C:Q!y{'!u?$M!{LB!#3F%SCN!{BAJO2SCOQC?!t&%P!$nZ,^Q!}`+C2QC5QC6O4SCQ!sP%RO4SCS!'F^5!'Gn5CEO2SCT!#{g$CT!$t@8CF!'Gn;!t68!$t@4CFQB~!y\+!$KI$CF!#G;,}!$L@$CUO2SCVQB~!sK6!#Do%~O!'Gn'CVQ5HQB~!'Gn-!sq&!$Ju1CUQB}Q5@QB}!'Gn:!-<t62^!}%-!xG-!wT0OQC3Q!wC%!'GnW]Q!~Z&!'Gn7=kQ!'Dn=!#9f-C!%3-1E!uK%!'3t%CWO!&j&'C1QC!$le%!#4&$X!tN%!'D48=wQ=xQ!'BhI!}~/CI!$qs,CJQCL!tB&R!'BhNC=Q={O3SCYQCW!y,'Y!y,3C=!'BZ+CWQ7ZQC=!'BZ0!v%'!'BZ8]Q!u{>Q>0Q!'@2'!sN&!';s%!'34&CWO3SCZ!'4-7C[!vv8>:Q>;Q!'>?F!vs2!xT5N!xT+\!xT-!w85!'>?GCZQ>?Q!'=p3C[Q8JQCZ!'=p5>AQ!'=Z+CZQ3!'=Z6C\!'=ZF1P!uA&!'=Z8a!$\ODC?QCO!#7A%J!$6%U_!#9P$]!#9P'!w66Q!w6+^O!&sh4RO2SC_!to7IQC!'=Z%C`!#9{3]!#B~?QO2SCa!u>8p+02!'dt&QC>QC!,^r%!#:#AC:!tY&b!#:#7C3QCNO!$6j>8N!#Ac3PO2SCc!t84!#>'$SCdQB{QC!'=P0!'=4:pB!'=-C1O!yC+SCe!$h#$!&}j;!'<Y71R!&k1$Cf!x=%gO2SCh!$sM1!'<Y:C^!s[%i!$sH-CgQ>Vf0QCfQ8`!s+$aQCf!#T9/`QBxO2SCj!#Sw4`O1QByO2SCk!#Qr$Cl!#So8CjQCk!#SoM`!t/-!#RG-!+r2$BxQBy!#Q+&y!#So2aO4QCl!#So+a!#So1a!#So&C!$Tr<a!sR/!tN-aO!#hF1qO4QC!$To22;!#Sl9;O1O1SCn!#Sl$Co!#SlH;O1QCn!tV&Cn!#Sl36O4QCo!#Sl+<!#Sl6<!#hU5e!#Si1e!#Si9!%l2$O3SCpO2SCq!t+/CqO1SCrO!$s;p!+}M\?X!+IJG?XQ8!+sF-7!$tSI!%me&!+Rg$!}C%sO2Q3OQCs!$@L%!$tu0p+01\p!-8i$!#VG_!}s$t!~92CfO2SC!-$w$Q>_Q!'DI&!#35$T!tp&vf1O3SCw!'DA%CvO!&Uj52e!#:LEdQC1!#S]1SO2SCx!#:YU!,iE$Cy!#:Y>U!#61&!#:V4VO2SCz!#8{9!,tV$SC{!#:V3y!#:V?UO2SC|!u;8p+02_!#:V'cQCb!#:VH!'/=%C}!#:V8a!sQ-!#>G$SC~O!$JSC!v;$O2!#:q3TO2SD!'q73B{!t$%D1QCJQC`!#:q/!&K-,!'/4/!,#J_!}3@YQ8!}`/!+1WX;8Q?[!sd-;C!&ZmKB!&sd0!{|%1Ef0!#Hb&1of2Q?uO2f4!&Zl:!s+$!&qs%1pQ1up!&Ov$!s,$!$0K$@O!$cQ$M!&pxL!~;&Ce!'=I@Ch!'=I=Ci!&dV-CgQ>z!#=x$!#3D,C!&cQ$Q>}Q>~QCwQ1pQCv!'2Q%35Jf<!}X$!&UN-p!&'t'O3!s8+2a!&/~,3SD2f!0:C$!&A,%D2!&5Y,D!&O$0!t$1!%~\$O3SD4!t',!&1',SD5O3SD6!&B00!&OX$?]Q3T!&OX7pB013BSD7Q7M!&1B,!&O[&?]f0O2SD8!wI$q!vm$]Q1yQD3O!$Q'$SO6g037:SD9Q1Df<QCyg038DSD:QD2!#qX$iQ49g039TSD;!uJ$=!s+$R!-{I%!wk%SD<QD6O4Q49Q!sr%>!#5f2eO1O2SD=f0!#T&%gf0!vE$=Q!t#+D<QD4O4!s715O4O3SD>g03:0!sO/QD5O5O6!t?&=!t?3!,3$$D>O4!#Pn2g!#5$<!s+$CbQCc!#5`%|!#8IFD=O2SD?O2SD@!#8::W!#8:3CK!#6R9!+5=%DA!#8,2D=!#^Z7!$a,<a!#7x'_QD1!#5l$SDB!#7{B!-w=%DC!#7{8xQC{!sp%D!#7m+9>Q!#:N'C}QCaQC~O4SDE!#J}-!'?@+>!#T~'!'z;A!'y{,2!-6<'SD!+2H4D!+2H&D!+2H$DH!'yB/!'y#-D!+2E%Q!+2+$4SDI!#Zt/!v@/!uZ/!s+&_QD@!#:7$CzQ!uW0!x_&!,1j0=rO1SD!19p'SDKO2SDL!v%5!'ok1DHO2SDMO!'ok0>7O2QDMO3d!'oh/D!+1l'Q!'oe7!uX$O4O2SDNO!'oe,!s^$DNO3d!%2\SC~QCa!yu&z!#AXU!%pi$DOO2SDPO2SDQ!|J;X!#U9&DR!|M+SDS!{N,YO2SD!,Vy0DC!|L4!-X'/SDU!|O+K!u+8p+02b!|O+!{[,VO4SDW!|RC!#3G$SDX!|R8D0QC}!su%Y!yv65>!yv&!zP+A!}y'SDZ!z/-!y]-?!#`D;D?!#mS$D[QD?!#`D%D!%3;,D=!#fp$D\O2SD]!sK9!#Sm$D?!#fp+D]Q7ZQD?!#fp-!sq&!#fp1D\QD=Q5@QD=!%2g4!tU,KQ6G!#@/$!-4X$!-zf+!|`,IQ!|X/^O2SD_!$0%-1:QD_O2!#pE%DL!'uq$D`g03:L!t1+!#Q>$:QD`QD_!-xk$!#8s2h!w@'!xX-!wr8DQ!wr+!wa%SDa!wd>!#5F3!+0L-!+A67I!sA7IQ!1@J<!v:%b!s95c!#5x&c!#5x$dg03;\!'~|,4!'~w-!sh$!+/}%12!-mb$De!#540!#7J31!+2P-YO1!s$=SDfQ4ZQDeQDf!t]%gO2SDh!#j~5!~I'!xI$SDiQDV!#K`$DaO4SDj!#6z<!vp6!tr-!1Mv$!tq?kO2SDl!|r7SDm!#7T0dO2SDn!#7T1DLO2QDn!#7T3d!#7TAh!#7T'o!#7T/dO1QDoO3dg03<H!#7P8!vL,`O2!vI0!vF$!|$+5EQDe!s2$g!#F]$p!#3R8!t4,!w0&!sOBDmO2!#9CSD1QC_!#6i%!,iLU2g!#9C$qO2SDrO2SDs!#9C:Y!#Bg2SDtQ5!$#;0DX!#933!1?F/SDu!#93&D!,ih;2c!#93&!#8<,v!#SYD!#<B%!#BY7|QDAO!#SE8Ds!#46%!#:l&DC!#:T+O4SDw!#4D&!x,,!%F66D`QD_f0O5!#or>DtQDiQ!uD'!t%'!#o9,!t$5EQDpQDlg03=YQDKQDk!~Z$g!#a1%DkO2O5O4O5Q7Mg03>g!#75'g03@4SDxQD!&NS1,2spQDUQ2sQDP!%{S%bp!$NI$!%{S0,1F!ti$p!$E/%2Wp+02Vp+02Mp+0!#a|$Kp+02J!&}b%CpO2f?O!s:$hQDmg03AU!#|1%!tV3!s{2!te'DPQDRp+02Tp+02Sp+02!s5$Qp+02Pp!$O$$!u1D!tq6!uE+f?QC!tM$dQ4=f!/7C$AQDO!s+$9Q1Df@!#M|+:!#QF+!%~M%3SDy!$6k$!+oG-e!&C1&3!#{l&f1!#>=&PO2SDzg03C6QDO!#jh/fQC!}4${!#jh4fO1QC!}L$|!#hk$D!0$,8QD{QD|!#jhMf!t/-!#i@-fO1O2QCqQCr!#h$&r!#jh2gO4SD~QD}!#jk+g!#jk1g!#jk&E0!#jk;g!sR/!tQ-g!#jk2wO4SE1QE0!#jn2A!#jn9AO1O1SE2!#jn$E3!#jnHAO1QE!+7G&E2!#jn3<O4SE4QE3!#jq+!,@S$E5!#jt2!s>$O2SE6!#jw/k!#jw1k!sK%7!#jz5^p+01]O3O2SE8O1SE9!t2,E!&<;$E:!+k^R!+k7f!+jWD!+gt,!#kv\!0A[,!sS?4C!#kv3!+i4n!vs=wQ5xQ!/is'1SQ5{!#l]$5{!#l]2!'T^I!s+$!/iO/!$D}<30!$D}2f!$D}a2SE;!#IS%!#_/%Cp!#_L,E<!#`2-DyQ!#^y7!#^o4E<!#^o%Ufhp+02]p+01!#6l0!0fS&f0!&[S$DGSE=!sE$yO!%6g-!$Ud&!0w,&!$Ob%DOQ1EQC!,bB,!$Ob$!#4O$!#3=$!}l%E5Q!}F6E7QE9Q!|ZJ!+u=7Zf!,]Y23!-yj%4O2O4O4!+u<~1!'bt'i!'bP%!+uG'XO2SE>!#jk`!+u&qr!+uD~fQE>O!+uD7!,m~8:O6O!/y]M!/y0B!tT%4C!s/&5h!tX$!tZ&t!#4O[i3I4__x4pB013I!#4]Y!#4`$1p!/w{$3!'cj$!/xX4f9Q1oQ!/xS35O!/xS3:!#I~$!#J+%1oQ!/x</Ef!&qM0!/x8P3I!#5mW!#<02!&Cd$O3SE!+?$$!#6749!#67$<!#67_7!#4o'!#49%!#4k$Cp!#4k0eQDzQE;O6p,2RIO_Q10Q!#Hf;uQ2sQDr!#F[%cp!#Fn$!#Hf<Yp!#Gn/Np!#Fx0!#Hf%DyO2f@f0OLg03E!%fC$!s%J!&yV$0f8Q24Q2n!#I=6ap+02`p+02_!&rB?2o!#@K$@!y80!sS&!'IB+p!&Hi'O3O2O2f6!1c-&f1f0!&Hn+E@!&r?&2k!uw$!#I{5Vp+02Up!#Jm'!&H[$g03FbQD_O1SE!/D|'f!0az-!1<}$UQ1jg03GmSEBO1fHfHO!1Ae+!s5&!+;?$H!{w'SECi3J2a7!}k$Ji3K2a6!s2$Ki3L2a5!s2$Li3M2a!~7%Mi3N2a3!s2$Ni3O2a2!s2$Oi3P2a1!s2$P!$&w2jf1!&t:$!wz7EC!w},9!w}=b!x&-!w}?3!&k5$ED!w}<!|u$2!'Ku$!wp'!wn-D!wn+lp+02X!wn6W!ws2!&MK%!wd-I!wd8Q!w_$IfI!w_/!s5%!w_%I!#4V%!v^133f:!&}x'0f;!vC=dp!}='b!vCA!&kD$EE!{BE!+<d%!{B%!'OM'f4f3!vR-E!vR+np!$gM$!vR4!~Y2V!vR5K!vR>LfL!vR/!s5%!vR%L!#8&+!sW-MfM!sW/!s5%!sW%M!w%77f>!1K3&!si'OfO!si/PfP!si+P!t@+!sA$QfQO3Q3!s{4;fB!1Ga+fSfS!sg+TO2Q4K!#Yl%!x:9!vh$mp!zF$!x:@<!x:%F!x:Enp+01m!x:&!1d<'f>f=!x:-F!x:'38!yi$!x:6!yx&!}G+!x:5!/G,,!u[$!v61?f0O4i3Q3ms'pB013Q!%@4$g03I4Q1D!wI+VfV!u7$jg03JDSEGO1f6f2!#\,$KL!sB%!sQ$!s-$GO1O3eO9g03LTQ1D!sf,!sB%5g03M^!t//WfW!vm3!+?_$EH!#YJ4!'%7%O3!#YG33<!#YG'SEIfIf7Q7MQ3Teg03!,S&$!tr$EH!#>=&=QEIO2!t}&!#Zf%WQEHQEIO4!%i%%EAQD_g03PEQD^!#Y~-3?!#?%1!+Hj%!#T3$JO2SEK!#Z@33!#VL%EJO1SELO2SEM!#XH%!%AP8QEKQEM!#ZHL3?!t7-!#Xu,3!%t%$EJQEL!#WZ&L!#ZH1p!,hN%EN!#ZH'3!%t%13!%t%'EO!#ZH:3@!sR/!tQ-!%t%2p!/w`$QEO!#ZH2!%t%9!24N$SEP!#ZH%Q!#ZHHZO1QEP!ul'P!#ZH3UO4QEQ!#ZE+[O!$F85!%s{%!#Ow-3!%sx13DO!$F87!#`E$6O3SERO2SE!%0F-QE!'g$4!+BRC!#Xu[!'o&$D^O2SET!#Y$GET!#Y$1!+CC;!#X%'D^!#X%$D^!#X%%!+C[&!#GYX!w~&1SO2O!1m6&:QD_QE!$9T&!s4$!'d_33C!#7|;33p+032p+031!#7|@!%g%$EU!#7|C!,[O$2O3SEV!#CZ$W!1pS-fB!#8&,U!#8&'=p+02i!#8&5hp+02gp+02fp+02!1,7%!#le,!'uv0B!&/2,!/3s5!#y?4[O1SEX!#w#,EY!,&b%E!0rd$EZO2SE[O2SE\Q1!&165fZf0Q2M!#rX%>Q9^!s8$9_Q2MQ1FQ6:g03QUSE]QEW!vW%SE^O!%v6?fZ!/3[0!#sr$E_O1SE`g03R=SEa!su$SEbO3SEcO2SEd!%2W'Ee!$$y22yQE[!w{$Ee!-+v,H!/iH$EfO3SEg!#3l%1N!sX'fO2SEh!'+b+N!#3h%!ux2[Q4l!uy2!s9$!uz-QE]!yE94!yJ$!#>C$SEiO1SEj!s2%!%yRAf[QE`QEaQ!s[%lO3SEmO2SEn!&2_1Eb!&2_7f!$,A'NO2SEo!u74Eo!&2_:!t1+!&2_F!sp$Q!tn%p!st@!&2\/fZQE`O2!s0&oO2QEb!uA$!&2V+fZO1!s,'E`QEoQ!&2P&!1zo$!#=O&oQE`Q9tQE_Q1N!#=P/A!#7G%EVO2SEqO2SEr!#=A4A!#=A%qO1SEsO2SEt!#;A%!/0{8QErQEt!#=AMA!t7-!#;n-!%dZ$EqQEs!#:S&s!#=A5CO4SEvQEu!#=D+B!#=D1B!#=D'w!#=D;B!sR/!tT-B!#=D5SO4SExQEw!#=G2\!#=G9\!#3c$y!#=G%z!#=GH\O1QE!$_A&Ey!#=G3WO4SE{QEz!#=J+]!t7%|!#=M2]!#pi&}!#=P/F!#=P1F!sK%~!#=S5!+|_%3O2SF0O1SF!#=S,!s7%2O2SF3!$\hN!#aOD9}Q5fO3SF4Q4F!-Zd,!$[dD!#4z$EQ:1!$8{$F5Q:1O!/'k>!#<zL!/30/EbO2!&4_'Ec!}i'QEbO3SF6!&4\'EmQ!&4\6f\!#4w%!#5v7!'5I$!#5v%F7!'bJ%!&5$0EnO2QEp!&5$9F6O2QEd!&5$'!tk%2M!&4x&fZ!%yFR3>!%yF2F8Q1gQ1UQ2MQEof!$dL$!/360UO2SF9O2SF!$;r$!%wB+!sc$O2QF9O!-hV'2!$Dt%!s1$Q:>Q1UO1SF;O3e!#5,&`QEoQ9tQ1NQE_Q!~_%!}J%!{y%E|Q!{S6E~QF1Q!zdm9}Q4FQF4!zVR:1QF5!zKo<O6QE^g03SB!#?N$6QEh!'356:C!#>H%SF<!-p|%!s6$6!#;i5YQF<!#;^1!s9$!#=oF!+q\$!zw'=!#A0%F>!#=lAY!{s&!sX$3O2SF?!&8B7fYQE\!tj4E\Q!t0;!sn%!/3N4EZ!{$%@!/3K+EZO3SFA!&8V0fYQF@Q2MQF>O5SFBQ!tg/!s5$!/3>C!},&SFC!&8_51NQ2MQ6Gp!+Ms$EQ1AQ6GO2Q3t!{C~!#MZW!/38$!#72,!#7mG!-T+%GO2SF!#sr%!/35U:OQ:1!#@/':1!vB%!/2sC!|\N!%Ch@!x&$!%Ch53D!#My94p!#M~+!#My?!1S`$F!#d3/SFFQEi!2?-:FEO2SFG!#MZ%>p+02j!#MZ5ip!#M_0!#^^%D_!#M['[!$X&A3Q!$I\5!s>8!$Gv1IQ!#Ms+SFH!#M~,FIO1!s$ASFJ!$It%F!-Gb$FKQ:Zg03TSQ!/1,11WQ!sv$!,S48!tF$2O3QEZO4SFL!'8?G!$AS4f!$o}/f!wB$M!s8-!xQ$O2!$D9@FG!sl1IO2SFN!$_G&Di!tR>fC!sa0QFFO!$p=134O2SFO!u8;3>!tJ1!}@$P!u`6h!sN&SF!%9N%Q!%GaEf!%It'FR!%?B<fHO2SFS!tC6i!se+TO!$p}>E!sO$!$ps-33O2SFU!um;2j!t$+V!tS&FO2SFW!sQ6g!sQ+X!up%O4SFY!$Nl:!s%$!2z00O2!|c'QE!'i2,SFZQ!$N:-FKO2SF[O!$N:1_O2QF[!$N:2FK!$N:@!{8$O!xj$\O!$N:,!s^$F\O3d!&DG0f[!#:h%Ek!#Ej%!&D?RFXQFW!ya%FU!$LjT3C!#5A$!%5<2fJ!$LQ'!{q3FR!sv02pQF!%4`?35O2!y#;3!%Sa'FSQ!z+%!{ID!~H'!{?7FNQFV!zr@F7!zr'!}T=2k!td+PQ!}/'!$R`0_!$[b$F^!yz'!&De7FZO2SF_!%G|$F_!&De56:QF@QEj!%G|%!{G&!s}/!/7B-F@!#@G$!$_I%F@!#`M&hO2SF`QEo!s@3!#E<%f!w]$F`QFA!#E?&f!$_P3EhQ1!-cr,!s[%SFa!&l0%FaQEhQEg!/7=+!&FK,f[!#L$S?!#L$3bfo!&FE:F!$]$$!&FE0f\!#`&+!#Pf$cO1SFdQ1QQF7O1SFefq!&FZ'f\!tqT!1zg2SFf!#Ms%:>QFeO1fpQ!#MZ4f!#MZ4F;O2SFg!&G</f\QFdQ:w!so$O!&G>'f]!tuTA!tu4h!tu&1Q!#J086p+025!#J0$O1SFifq!u?6h!u?/Fg!&H70f]QE`!u5$i!'h}$NQ:{!sZ%QFi!/7J7w!t^3ER!tO%O1!tU%j!#Px%AQFjQ6G!'w[03F!#XU28p+027!#Ka$kO2SFl!#^p4F!#Zn$FkO1SFmO2SFn!#\m$Fo!#^p8FlQFn!#^pMF!t7-!#]B-!&@$$FkQFm!s>&Fm!#^p5HO4QFo!#^m+G!#^m1G!#^m&Fp!#^m;G!sR/!tQ-!1-G$Fq!tA2XO4QFp!#^m2a!#^m9a!#D/$r!#^m$Fs!#^mHaO1QF!$SF&Fr!#^m3\O4QFs!#^j+!~=$!#^g2!s;$SFt!#u91K!#^g1!1l2%!#^d3>p+02=O3SFuO2SFv!t//Fv!s[/!zZ7!sm+?!sr$O3SFw!zl'SFxO2SFy!sx0yO!#v31!%2A[!/:UP!#X?'!+eHO!/:@-;!3FY%FzO!-h04_Q!&L+6p!&%NR!t;%FcO2!~20GQF0O2SF!$[?4!{4$!#cN$!$[?%F!$[?9F{QF!$[?M!|=0FqQF0QF!$XB&F2!}Y6IO4QF!$[0+3H!}Y2H!}Y+~!}Y<H!sR/!}Y-!&E`$!t>1YO4QF~!}V3b!}V1Ft!}G%G0!}GIbO1!sZ$!u]%t!}G4]O4QG0!}G,c!}G7c!#<s&!}D-L!}D2L!}D1FwO2SG!sr0G1!}2L@!}7$!#:F&O1SG2O2SG3!su03!}/6!$Ix0!}8U!/;AOF4QFDO3SG4Q!/;Af!u53!/:p'Fz!#ZR$G5!/:kK!&On62H!&Gag!tb&c!tb&!,H9$!/:15!$~0%Fc!/:1+1SO3O4SG7Q!/:+'FcQ1NO3SG8O1SG9!&Pk%4K!{g$MQ1?!&=m+Fc!2N_&2!/,i-FcO2SG:!#HQ%m!#3m/J!#8j2!{Z$;O3SG;O2SG<O2SG=!#424J!|\%G<O1SG>O2SG?!~I%G@!#4:8G=QG?!#4:MJ!t7-!~v/!&U_$G<QG!&^7&G>!#4I5LO4QG!/Ht+3!2%V13!2%V'G!/Ht;3K!sR/!tQ-K!#4I5\O4QGA!#4I2e!#>y9e!}i%B!#4X%C!#4XHeO1QGB!ul'B!#4X3`O4QGC!#4X+f!#4X6f!#4X5!2%[13O!#>v9Bp+02!u$$DO2SGE!#3s/EO1SGF!#4mIC!su$!#4m+O2SGG!su0G!#4j;!yL&!/={-!/&AD!%IF9!/=WYiQ3gQ!/=>`!/=3$!1^\'!/=33Q!/=-Y!/<{$!#A1+!/<{[!w64^Q!/<E,FzO!/<EIf0Q1pQG6!#4@$!&WT22K!#6qg!$Cg%!#z>0G;O2O2SGHO1O2g03U?Q!s2$6!#601!zm0!sH$1!zT$!#6C%G:O2SGIeQ;NQGIO1SGJeQGJQ;f!se6!{T8=p+02<!{T/O1SGK!-vl%4!w$%MO2SGL!s4'H!#i20!3k1-G!sP$NQ!/=Z7GOf4f3Q;lQG8!$U;&A!u`&GKO2SGP!#9z%!sm%QO3SGRQ!/=c/!v;$GP!ut/SO2SGTO2SGU!/=v&GRQGUQ7DQ1AQG6!#Vk%!#;8$V!#;,/!%95$SGW!/=l46G!%%W&SGX!#;0$!/=g,GWQGV!#;b+6G!#;b$Y!-xj'GT!-xj+GS!/=b/!-xc%FcQGPQGOO4eO7Q;v!u}%!uu$O!&\4&feQFc!x,6Fu!#B;+Z!sY%!/=g'q!&\K0feQFdQGZ!&]~2f!y9$Fx!sd'!/=a%!sd3fQFdQF!&]u3fg!t}$2!sd'!/=[%!sd3g!tJ$2!&]l2fh!&T^$2h!uU9!z\+!#D~$O3SG[!ug,\Q6G!$Vz%q!#>o/O!#8c%G[O2SG]O2SG!&T}43O!#>]%]O1SG_O2SG`!#<]%!&S?8QG^QG`!#>]MO!t7-!#=2-!#:Y$G]QG_!#;o&_!#>]5QO4QGa!#>]+P!#>]1P!#>]'!0ok;3P!sR/!tQ-!1I:$Gc!tA2aO4QGb!#>`2j!#>`9j!wM%d!#>`%e!#>`HjO1QGd!uo'd!#>`3eO4QGe!#>`+k!#>`6!s;$SGf!#>c1T!#>c1T!#>c9Gp+02FO3SGgO2SGh!#=l/h!#LOKH!sr$O3SGi!zT,jO2SG!%%`-QGk!#>f2!yO'!/A}S!/AHa!/@|$!$03,!sS?!#M#$!/@|S!uR&!/@l'<5QFz!zv%G5!/@X;!&b0,33O!&b0~!yW%!-P3$2!#Wz$!#>:%KO2!&b80fhQFdQG\!&b5&2h!#4g'i!&b2%!#4e7GD!x},lQ6G!,4x%!#4S0PQGEO2SGm!#4H4PO1QGFO2SG!#cu%G!#cu9GmQG!#cuN!~m/GcQGEQG!'m0&GF!#415RO4QG!#cf,Q!#411Q!#41'!#cf<Q!sR/!#41,Q!#Kh5bO4QG!#cc3k!#4-0Gf!#3w%q!#3wHkO1!sZ$!u]%f!#3w3fO4QGq!#3w+l!#3w6lO!#KY4U!#3t1U!#3t0GiO2SGr!~h0r!#3bKIp+02H!#Y3-sO2SGt!su0t!#3_7!/D6p!/CZ$!#3:P!/CZT<>QF5!{m+F5!$3U$!/C@C!~kZ<@!~W0G!~W4i!~W$l!&f5,G7QG9!#GvM!';%$!#Gv2u!#Gv%GLQ!#GD5<BO5SGv!/?\&!#GD5uO2SGwQ!#G9$xQ!/?_+!s3$!#Fh+GVQ!#FJ-!#F7'0O6QGYO6Q!/?=/FcQGwQGv!#EX/!ty$GvO4!&ht2fm!#C3AFp+02E!zy/y!sr%!/=3&q!&iB4fm!w8$yO!&i?/fn!#vd%!#6_2g!t&,z!/=E3!s\%GzO!&iS'fo!&iP'FcQGjQ6G!$oI%q!&hT,fo!s^$j!&iE4fp!&iB%FcQGsQ6G!$p1%!sd0p!sd$s!&i7/fq!u79!vJ+J!~J$!y=-!&i]4fr!sjB!%IQ$!sj/O3g03VKp+03\!,Ds&p!%&-'O3SG{p+03Zp+03Xp+03VfFf5!sm$Q5!%vN$xp!%JX/6p+025O!#7`$Q1:!s%Pp+02W!3l[+!u41\p+02[O3SG|O2!/E>$!,Kq$A!->&JB!->&5G}O2SG~Q!-=l'A!->&'H0!s<-!->&,H1Q!->&/AO3SH!$wu+!s:,!3@5,AO2SH!38c,A!->&'H5!s<0!->&%H6!s9,!->&%H7O2SH8O2SH9O2SH:O2SH;O2SH<O2SH=O2SH>O2fI!~E$~QH>Q!-=},G}p+03C!vT0!xf$C!-=}03!/X+&fJp+03>!~\%lQH0QH=fB!s1$1QH<f!sq$H2QH;!-?D$H3QH:fD!s1$4QH9fV!s1$5QH8fK!s1$6QH7fLfM!#R5&!s$,fU!,OA0!$4,-!#A<%!+}x&!xk%O1O2!,Oa2!,N~,!,=G$!&Pf$!xW%!$T-$!$h>$!228$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$>!s+$?!s+$!,Tc$AQD_p+03!vO$!vd$J!#3}0{!tm$!3?a0!uP4!|h$!u@%p+03Bp+03Ap+03@p+03?!wE%!$G5$vi3R2m!,h1$!#:F$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~!sV$!+s%$!,jL%!s+$!'D{$4!sP,35!s+$6!s\-7!s+$8!s+$9!s+$:!s+$;!s+$!,iQ23DQFZ!,Y^3QEA!$R/+i3S3BYS!se$Si3T3dCC!s3$!,lQ$6fEf9O6i3U4POSTpB013Ui3V3WM!,Y|$V!,YE10!,YE-0!t/$W3MU!sS%W!sSEX1!y<$3X!sQ'1!sQ83Ui3Y2x!%48$Yi3Z2!%?I%Zi3[2!29b$3[i3\2!32u$3\i3]2!337$3]i3^2x!sn%!%MX$FO!yp$3U!s+$QO7!,af&!s-%3S!s+,!,xce!,bb2!%Y>%[!#RE1!,1a%O3O2SH?O2SH@!%YX4[!#G\$H?O1SHAO2SHB!#II$HC!#K:8H@QHB!%Y`M!&pk-BtQH?QH!-fv&HA!%YQ2\O4QHC!#K7'2\!%YN1\!#K7&HD!#K7:2\!sR/!#K7+!&ac$!t;/lO4QHD!#K426!#K40B!0sZ%HE!#K4H6O1!sZ$!tG$Bw!#K431O4QHE!#K4+7!#K467!#K442`!#K40!&I&%!#X&3!,1E%!xc%!$g|-QHF!#JLQ!+9;E!,{VDH!2qv$wQ!,{D1HH!&CJ$Wp!22P$!s[$!&CJ\!,{S3]QCE!#4h3!s+$!tz%v!s+$w!s+$!#6s~!#6sT2BQ!'h<7!'-o$AQ9eQ!,y8tA@!,y8@AB!,y8=AC!&;`-AAQ?ef0fkQ!+=z,AN!,xv1AP!,xv-AQ!,xv4AO!,wo$HI!s7'S!+=t-?g!+=G+HIQ?jQ?kQATQAUQ!-Px9!+;8&!,w>-!+:,-!&By`!,v;D!#w%9?ZQ;8!&BOg?mQ1oQ?t!-7+$!&B@HfpQ1vO2fpf1fZ!&B7&O!,v8v@OQ?^fe!#:Q/4!#4l-fefd!#4f$JO2SH!%9c424!#:K%JO1SHLO2SH!%9c%H!%9c9HKQH!%9cM!,$-/@^QHJQH!%9T&H!%9T2f5O4QHNQ3?Q<iQ<jQ<kfE!/Wq$!/VH$<oQ!/Uw5<rQ3GQA!%6i+AF!#7<1HGQHHf0fofY!#5nt6Q@w!#5n7!,v22_2L!#BS$!y}$!,v+>!sX$@!sL$Ai3`4HSc!#AR$`!sZCi3a3HS!t5%a!sg%!sYA!z3%3>i3b2Rd!s2$b!tgI!zk$!,wbG3C!s+$Df:!#Fd'!%fP$rf9!s8+!,o3/212r!s0,!s@'!,wL$!s4%!s~/!s8$g!s+$F!#LI'4n2002!&H7$!|Z%4112F!s7&00!%hJ'1!,hk+0Q?s!&j;31H!%8t$fx!$ix/fwfvfu!,J\@!%#Z$H!&:K/Q1T!39j-fn!+xi/!sR2!,JG$Bfm!$is1!3J-&!,J87G!%8G01!#IB&gQ?r!u[$3E!us+?sO2!w,&!#4+$!,|U5i3c3wd!%Iw$!2ml$0!xd&!&L8%!v|$21!,py$!uS$pfoO4i3d5RSTK'!xx$di3e1!-7V$!,u1$!#J<$3!#Jt'1!yW5!xW+2!sLH;!zK+!sL>2z!sLH{!t@G2y!srHx!srCi3f4FRLs!u<$f!s+$1!|g?!t$+D!tN7!'Aw$!sL%!vVH0!sL=i3g3IV!~&%g!|#/fN!{|$5!#W61!{j1f!366$HP!{g3!-#q8Q!sO1fH!-#P3!3jZ,M!#C5/!uD$!#Wn}!s+$!|&&i3h3N4!#Q{$hi3i2ND!s2$i!sE$!|C+j3DIR!s?$ji3k2IV!s2$ki3l2aq!s2$li3m3be!,z<$mi3n2c!s|%ni3o2w!#74$oi3p1p!s1$pi3q2m!#8'$qi3r1Q!s1$ro").
Qed.

  Definition pval (pdo : option (list Z)) : Z := match pdo with Some pd => dval 0 pd | None => 0 end.
  Definition plen (pdo : option (list Z)) : nat := match pdo with Some pd => S (length pd) | None => 0 end.
  Definition pc2 (pdo : option (list Z)) (c4 : Z) : Z := match pdo with Some _ => 46 | None => c4 end.
  Definition pseg (q : nat) (pdo : option (list Z)) (c4 : Z) : Prop :=
    match pdo with
    | None => seg q [c4] /\ c4 <> 46%Z
    | Some pd => seg q (46 :: pd ++ [c4]) /\ Forall (fun d => 48 <= d <= 57)%Z pd /\ (dval 0 pd <= 2147483647)%Z
    end.

  (** _ZL13printf_commonPvPKcS_+0x200 -> _ZL13printf_commonPvPKcS_+0x288: no precision (a0 not '.'), or '.' and its digits [pd] (worth at most INT_MAX, possibly
      none) through internal_atoll and the digit loop; [c4] after, neither a digit nor '*' *)
  Lemma L_prc : forall Q mc (q : nat) (pdo : option (list Z)) c4 fw beg aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) (dcellsW fw (Z_to_bv 64 0) beg 0 (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 0)) ->
    pseg q pdo c4 -> ~ (48 <= c4 <= 57)%Z -> c4 <> 42%Z ->
    (forall mc', INV mc' ->
       rw_cells asegs mc' (bv_unsigned sp + -2216) (dcellsW fw (Z_to_bv 64 (pval pdo)) beg 0 (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 0)) ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq
                                 (Z_to_bv 64 (FMT + Z.of_nat (q + plen pdo))) y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x288))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 (Z_to_bv 64 (pc2 pdo c4)) y11 y12 y13 y14 y15 y16 y17
                              (Z_to_bv 64 (FMT + Z.of_nat q)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x228))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc q pdo c4 fw beg aq IV DIR PS ND N42 K. intros. unfold lregs. pose proof IV as IV0. prep IV.
    destruct pdo as [pd|]; cbn [pc2 pval plen pseg] in *.
    - (* '.' *)
      destruct PS as (H & DG & VB).
      destruct (seg_cons _ _ _ H) as [_ H1]. pose proof (seg_app _ _ _ H1) as [_ HSc]. destruct (seg_cons _ _ _ HSc) as [HSc0 _].
      destruct (fmt0_range _ _ HSc0) as [Rc Lc].
      zs. zs. if_litF.
      destruct pd as [|d pd'].
      + (* no digits: the precision stays 0 *)
        cbn [app] in H1. destruct (seg_cons _ _ _ H1) as [H3 _].
        frd (S q) c4 H3. replace (FMT + Z.of_nat (S q))%Z with (FMT + Z.of_nat q + 1)%Z in RD by lia.
        zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. br N42.
        zs. zs. frd (S q) c4 H3. replace (FMT + Z.of_nat (S q))%Z with (FMT + Z.of_nat q + 1)%Z in RD by lia.
        zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs.
        if_cases K1; zify_cond K1; [|clear - K1 ND Rc; kz K1].
        cbn [length] in K. replace (q + 1)%nat with (S q) in K by lia.
        replace (FMT + Z.of_nat q + 1)%Z with (FMT + Z.of_nat (S q))%Z by lia.
        eapply K; [inv_close | eassumption].
      + (* the digits: internal_atoll, the precision stored, the digit loop *)
        inversion DG as [|? ? Hd DG']; subst.
        destruct (seg_cons _ _ _ H1) as [H3 _]. destruct (fmt0_range _ _ H3) as [Rd Ld].
        frd (S q) d H3. replace (FMT + Z.of_nat (S q))%Z with (FMT + Z.of_nat q + 1)%Z in RD by lia.
        zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. br Hd.
        zs. zs. frd (S q) d H3. replace (FMT + Z.of_nat (S q))%Z with (FMT + Z.of_nat q + 1)%Z in RD by lia.
        zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs.
        if_cases K1; zify_cond K1; [clear - K1 Hd; kz K1|].
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => lazymatch goal with MUc : munch _ m mc |- _ =>
          pose proof (fmt_seg_bytes mc (S q) ((d :: pd') ++ [c4]) MUc ltac:(discriminate) H1) as BYS end end.
        unfold zb in BYS. rewrite map_app in BYS. fold (zb (d :: pd')) in BYS. cbn [map] in BYS.
        replace (FMT + Z.of_nat (S q))%Z with (FMT + Z.of_nat q + 1)%Z in BYS by lia.
        zs. zs.
        call iatoll_spec.
        all: rewrite ?unsigned_lit by lia.
        all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | exact RI | discriminate
                   | (constructor; assumption)
                   | (unfold zlength; eapply rng_sub'; [exact RI | lia])
                   | lia
                   | match goal with |- ?g => idtac "ATOLL-OPEN:" g; fail 1 end ].
        zs.
        replace (FMT + Z.of_nat q)%Z with (FMT + Z.of_nat (S q) - 1)%Z by lia.
        eapply (L_dl3 Q _ (d :: pd') (S q) c4 aq); [eassumption | eassumption | exact H1 | constructor; assumption | exact ND |].
        intros. replace (S q + length (d :: pd'))%nat with (q + S (length (d :: pd')))%nat by lia.
        eapply K; [inv_close | eassumption].
    - (* no '.' *)
      destruct PS as (H & N46). destruct (seg_cons _ _ _ H) as [H3 _]. destruct (fmt0_range _ _ H3) as [Rc _].
      zs. zs. if_cases K1; zify_cond K1; [|clear - K1 N46 Rc; kz K1].
      zs. rewrite Nat.add_0_r in K. eapply K; [inv_close | eassumption].
  Qed.

  Definition lmb (lmn k : nat) : byte := if Nat.leb k lmn then Z_to_bv 8 108 else Z_to_bv 8 0.

  (** _ZL13printf_commonPvPKcS_+0x260 -> _ZL13printf_commonPvPKcS_+0x2bc: [lmn] (at most two) 'l's at FMT + r, then the conversion character [t] (not in "jztLq",
      not 'l', 'h' or NUL): the length modifier, the end pointer and the conversion stored *)
  Lemma L_lenc : forall Q mc (r lmn : nat) t fw fp beg aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) (dcellsW fw fp beg 0 (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 0)) ->
    (lmn <= 2)%nat -> seg r (repeat 108%Z lmn ++ [t]) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte t B_JZT = None -> t <> 108%Z -> t <> 104%Z -> (0 < t < 256)%Z ->
    (forall mc', INV mc' ->
       rw_cells asegs mc' (bv_unsigned sp + -2216)
         (dcellsW fw fp beg (FMT + Z.of_nat (r + lmn + 1)) (lmb lmn 1) (lmb lmn 2) (Z_to_bv 8 t)) ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17
                                 (Z_to_bv 64 (FMT + Z.of_nat (r + lmn + 1))) aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x2bc))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq
                              (Z_to_bv 64 (FMT + Z.of_nat r)) y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x288))) fc None mc (seg_rom asegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_I_pcgWalkH ()) [] "#@<}p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp'2p'3g0000S10p-0pB1000g0017S11g001ZS12g0028S13Q!s%1g002]S14O1O1S15O1S16!s2%7O1S18O1S19O1S1:g003BS1;Q11Q12Q16O1S1<O1S1=O1!tB%S1>g003dS1?Q1?g004cS1@Q1:!s%$@Q!sk$5AS1Af7O1g006gS1Bg0082S1Cf8g009JS1Dg009gS1EQ19p,2spO2S1Fg00:QS1G!u1/:oS1H!s4$!s++!te$IO1S1JO1!s$/S1KO2S1Lg00;TS1Mg00<4S1Ng00=>S1Of4O1Q1MQ1NQ1Of3!s3'g00?LS1Pg00>HS1QQ19g00@VS1R!t>$!s%~!s%~1HQ!xb%O1S1SO1S1T!s4'UO1S1V!vT,WO1S1X!s2%Y!vq1!s$SS1Z!sKEO1O2O1S1[!wS'PQ!w<$f2!s>%\!s>2g00>nS1]O2S1^O1S1_!x#+A4S1`!sL$<Q!sG%aO1S1b!sh'!s/Eg00B>S1cg00CHS1dQ!s%$g00CgS1eO!uJ$fO1S1gg00DFS1hQ1=Q1aQ1gO3O2g00DeS1iQ1NO1O3S1jO3!s$64g0187S1kf7Q1f!s]$EES1lf9g00FkS1m!|L$h!s+$R!{g'!x4%3!x:,S1nO1S1o!s2%pO1S1qO1S1rf8O3!uF$@f7Q1iQ1@O1!tG$2g00I9S1sQ1;Q1?O1g03X3S1tf8g03YPS1u!sJ$P<S1v!sG$O3g00H`S1wQ1sQ1@f9Q1rO!|<$!s8':!tr-3Q1oO1S1x!tb%yO1S1zO3!~[$GiS1{g00bgS1|Q1]f;O2Q1|f;!sf-8!s^%}O1S1~O2O2Q1>Q1Af0O1Q1BQ1Cf1Q1L!}m,=!}z/<!s3,!yc4;O2!sD,!s;&Q1Dp,3FMTg00NeS20g00OES21Q21f@f?O2!xm$e!z`%O2!si/!yX5`g03[0S22f?!s]/!sE+Q!s@%f!s;1!zk$f>!s;%!yD:!#6O&!s%Qg00JmS23Q1Cp,3RNGfUg00L6S24g00M=S25fAf@f?f>f=f<f;f:f9f8f7f6f5!v?2Q20Q!v5%SfR!v55fMf4f3f2f1f0ODp,1F!sf'!y//!#7_1H!sA-!{G/5O1S26O1S27O1S2!y$%29O1S2:!s2%;!s,%<!s,%=!#3O+S2>O2S2?p,2fcQ1vQ1:O1S2@fDg00P^S2AQ1CO1O7O4i203y31pB1120i213y30!s3$1i223y29!s3$2i233y28!s3$3i243y22!s3$4i253y17!s3$5i263y16!s3$6i273y15!s3$7i283y14!s3$8i293y13!s3$9i2:3y1!st%:i2;3y1!t]%;i2<3y1!t]%<i2=2y!t\%=i2>2y!tA%>i2?2y!t@%?i2@2y!t?%@i2A2y!so%A!#=<$!s+%i2B3mc'!s?$B!yeVQ1:fJQ1AfRO1Q1{!}D&SQ1DQ1FQ1GQ!~K$2BO2S2C!|w+p,3s11!}0-!s7$0!s702s9!s628!s627!s626!s625!s624!s623!s622!s62!to12s!tn2raO1Q!#7{'!s$;S2DO4Q1{g00QlS2Eg004CS2F!s]$Q!s-'!vX+T!vX-3!{q7IO1S2GO!#;p/S2HO2S2If0O4Q1s!#BS$RFS2J!#5x$d!s%agO1S2KO1S2L!t>'MO1!s$AS2NO3S2OO2i2C2cspB012CO2!v$%STS2P!y?3!ue5JO1S2QO1S2RO1S2SO1S2!#@/%O2S2UQ2C!vz$Q!ss&p,2loQ2I!w7'T[S2VQ1Mg00UdS2WQ1@Q1@O2S2Xg00VDS2Y!s9%!tT:!#4:,!#4%$ZO1S2[!u^1\O1S2]O2S2^Q1FO4Q1iQ2XO1O3S2_p,1mfSO3!t^%VdS2`Q1C!s<1WmS2a!u6$!v=$!|Q,R!v27!th413!|r$!t]'bO!wT8c!zx+!#7&?H!s8-H!sG1!sJ2!#?Q$2dO1S2eO1S2fO1S2g!t@,h!tW7!s$$!#<a6R!t;4!tY;qO1S2iO1S2jO1S2k!t3r!s++pO1S2lO1S2m!t1:!u]$n!t8G!wx5!tA'!t0%o!s|3!tK$q!s:-!t3C!sv$!s]%r!s]P!t4/S2s!sX%!#5'4S2t!|y%!z\'2n!t^C!s%D!#JeD!t[0S2uO4!tN,s!tN7Z!uj1_!s/-!uJ/S2vO4O2!s$1Q!#AK/Q24g00Y6S2wfC!t0&2IO2S2xp,2gpp,2tpfBfAf@p,2sp!#Ag4!v50!|7%yO1S2zO2S2{f6!sF-!z92!zZ5!xM%!se$|!v:%S2}!vQ9S2~fM!#C/4fS!#Bs$!tD,26!sU$30!sS+!#5Z3HQ2R!t&,S3!sV$2O2S33!xc1H!s+~!s+k!vO:!s$~!v~%4!vI'G!#64$2S35!xj02Z!sQ'6f5!#GY$OO!#GU7!uG+!y5'!#Fs$O!wc$7!tE18!#Fm$2@fTQ!#F`,fK!|Q&UQ2CQ!#@'%Q2EQ!#?y;WQ!#?@%2OO2!#=^,!#<d%VQ!#<w3V!#<w/Q2VQ!#;P%VO3!s7$!#;K'!s7'a!s]$!#;F-VQ2cQ!#3{0VQ2nQ!~c-VQ2sQ!~$8!uHBX!uHAW!uH5W!uH;W!uH3W!uH/W!uH/W!uH5W!uH2W!uH9!#4H/YQ24Q2wfGQ!#48/FfEfD!#48$C!#4E$!#4@+Q2{f:Q2~fQ!~v6W!~v&30Q33Q34Q35Q36!#OZ&!zG&!yd-X!yd00!w/@Z!w/8!sX?[!sX5!wL,[!w_5[!w_;[!w_3[!w_/[!w_/[!w_5[!w_2[!w_F]!w_&K!w_1JfIfH!w_%G!wl%!wg,Q2{f>Q2~fU!w_6[!w_9!#9Z%!w_5\!w_/!#OD$f0!w$5]!w$/!s=,^Q2If1O!#J^%Q2Jf1O1Q2N!vT&!w3$_!wF5_!wF;_!wF3_!wF/_!tI/_!wF5_!wF2_!wFFa!wF&O!wF1NfMfL!wF%K!wS%!wN,Q2{fBQ2~fY!wF6_!wF9!|h&!wF5`!wF8!u6%`Q2If3!v|/4!v|4b!v|5b!v|;b!v|3b!v|/b!v|/b!v|5b!v|2b!v|:!tV+c!ti5c!ti;c!ti3c!ti/c!ti/c!ti5c!ti2c!ti7!xe0e!xe&S!xe1RfQfP!xe%O!xr%!xm,Q2{fFQ2~f]!xe6c!xe9!}n&!xe5d!#5f2!v=$e!vP5f!vP;f!vP3f!vP/f!vP/f!vP5f!vP2f!vP8!tT+g!tT;g!tT3g!tT/g!tT/g!tT5g!tT2g!tT5!w|0i!w|&W!w|1VfUfT!w|%S!x1%!x+,Q2{fJQ2~fa!w|6g!w|9!~L&!w|5h!w|8i!v;;j!v;3j!v;/j!v;/j!v;5j!v;2j!v;6!t=0k!t=3k!t=/k!t=/k!t=5k!t=2k!t=3!wP0m!wP&[!wP1ZfYfX!wP%W!w]%!wX,Q2{fNQ2~fe!wP6k!wP9!}7&!wP5l!wP3!u|+m!u|3n!u|/n!u|/n!u|5n!u|2n!u|4!t&0o!t&/o!t&/o!t&5o!t&2o!t&1!v~0q!v~&_!v~1^f]f\!v~%[!w3%!w-,Q2{fRQ2~fi!v~6o!v~9!|9&!v~5p!v~3!ui+q!ui/r!ui/r!ui5r!ui2r!ui2!so+s!so/s!so5s!so2s!so/!vX0u!vX&c!vX1bfaf`!vX%_!ve%!v`,Q2{fVQ2~fm!vX6s!vX9!{A&!vX5t!vX3!uV$u!uV/v!uV5v!uV2v!uV0!sM+w!s`5w!s`2w!s`,!v60y!v6&g!v61ffefd!v6%c!vC%!v>,Q2{fZQ2~fq!v66w!v69!zQ&!v65x!v62!t|%y!uG5z!uG2z!uG-!sK+{!sK2{!sK'!uj0}!uj&k!uj1jfifh!uj%g!uw%!ur,Q2{f^Q2~fu!uj6{!uj9!yc&!uj5|!uj8}!u22~!u2'g00ZZg00\Bg00]gS39!u>%p,2log00Z=S3:Q1F!s6$O2Q2^Q1RQ2\O1S3;p,4RSTKg00_4S3<Q1kf~!#~O&HDS3=Q20f~O1!#Uo&!#ea$3>O2S3?g00_[S3@Q1?Q1@Q1kQ20Q3=g01<DS3Af~!sc&g00a@S3BQ1@!s8&O2Q1fQ3>Q!s;%!sv%CO<fvO4Q3?Q3<!#F<+T!#F<'s!sg%!s;&O1S3D!#WW,nO1S3EO1S3FO1S3GO3S3HQ!tl,sQ1?O1Q20!so%O1Q!$2R&`@!t&+!#KP$0f0O1!t@&?f1f0O3g00`]!s1$2O3i2D1ypB012Di2E1x!s1$ES3I!t~'3D!uP'DO2Q2NQ3G!s7'GO2S3JO<fOO4Q3Hg00aZS3KQ2JfUO1O1Q3=Q1]!u]&!s8$S3LO2Q3Kg00O\S3MQ1@p,3fmtO2S3NO1S3O!s[,!s7%PO2S3QQ3Kp+01C!s{-!s6&!xN$b?Q3>!v_$8O1S3RO2S3SQ1|Q1]!wX$!s[&3RO2!s<%g00cC!w|$!sR$TO2!#x,-S3U!sX'!x=$Vg00c`S3Wg00d<S3X!s`%f1O3pB0000i2F2Ha!vZ$FS3YQ3VQ3W!si'TO2S3Z!t-+!sI$[!#pP&ig00d`S3\!#U,$3\!yz$eLS3]Q1@g00ejS3^Q1@f2O2S3_f1g00fHS3`!$,_$4S3ag00ffS3b!s8$g00gDS3cg00ghS3d!s;'hSS3eg00i2S3fQ3fg00iRS3gg00j2S3hQ!sQ&Q3eQ!sG$Q!sB%VS3i!tX%kAS3j!u'$4O2S3kg00kdS3lg00lKS3m!y&$!sG%3!#`B'ng00lnS3o!sD$;O2S3p!$1'$0mQS3qO7Q1vQ3f!tr$n1S3r!tW7Q!tn9Q!ti$Q3kQ!tT$nUS3!{c$3nQ!t?%2]O2S3tO3S3uO4Q!t=$!sqA!sf%uQ3pO3Q3l!s7'kQ!uV&nQ3kO3O3!st&O7O8g00o8!sz,gO2S3vg00oZf0f2Q3Bg010LS3wg010lS3xO2S3yQ1sQ!s9$1Lf0f2O2Q3xO3dg0128!vb$]f1O3O4S3zi2G4__ffpB212Gi2H8__varmap!s8$Hi2I5__wit!s5$Ii2J4__x1!zM$Ji2K4__x!#[\$K!z5&3=f0Q3:f1!wY$!#9N$3=f1Q1Df2!vT&{!|E&DQ3{!sM$Q1Df1Q3:f2f1!#D<&!{<-J!s+$Kf0!#7G&p,2LOO3i2L7__arith!tn$Li2M7__sat32!s7$Mi2N!s7&3!s7$Ni2O5cstr1!s5$Oi2P!s5$0!s5$Pi2Q4cstr!s4$Qi2R5FRLs!sC%Ri2S3Hl!s3%SO7g012WS3|!#9>$Q2^Q3;O3Q3<Q1kp+01@Q1f!u^%!#3W$!x0$!~R$}Q!#8\3Q3A!sZ%!sR-!#8X%!s6&!#8[+CO<fwO4Q3}!#8P/U!#8P03LQ!#8+$~!#8+?!#74$UO1!sW$!#6{$L!#74+JO<fPO4Q3~Q!#6|$V!#6|3!$?9$2Q3OQ!#6K'D!#6K1D!sH%SQ3UQ3YQ!#4R%MQ3\g01PES40g01Q1S41!~n$1QZS42Q!va&S43g02l<S44!sD$2le!sA$!#l+'45Q!sT&eO2S46O3S47O3g01RCS48O2S49!t<%Q!s/,0Q!t;$!s`'!$5?&S4:Q47O3Q48O2Q1iQ3\!#tR&!#6C&Q!#63$!sS$;Q!#5r%Q3c!~Z9!#3{Vo!}\%O2S4<g025?S4=Q3k!~w&S4>!#4cC4=!sl'~O2S4?!sa+@O7S4A!#5o&!u+:g02nXS4B!#6-Vg01<fS4C!tN'zO2S4D!tN+EO6S4F!tNBQ!tIYQ!tD,rO2S4G!tD+HO6S4I!tD,!w[94A!s@<IQ4FO7S4JO7O8O8O8Q3vQ3z!#65$!#6%$!#5x$!#5p$!tR${!#>N$f0O2Q1|f0!wR$O2S4K!$B/%1Q1zO3g02o_S4L!#>^%4M!sD&2Q1rO3Q!s?'!sv$!sy'3!sy%3!sy&!s?$!s[$3!s[3!s<'z!s<-!#6\/!s+/12Jf!}f$Gfzf{f|O4!#6U&T8__sat109!s8$Ti2U!s8&1!#5g$U!#6N$!#6E$!#6=$!#64$!#6,$!u40~!u4%~!u4/!$E;&~!$EM3~!u3$!#J<%1?Q1kf0!#6Y$1lp+01DQ!$Gm/rf1O!$G;%p+01B!$G>0!$E=@!#4i&!s6/C!s6,!$EC2!t-$!$EF>!$B,'!vr%4O!$E?PQ22f4!sX/!s@3!$E:6p+01E!$E=u!#Oc-p+01\Q24Q!$E1Vp+01ZfG!v&5p+01T!$E73!$Cl&2@fD!#l>112!$CQ%!s+$!$B@$!$BS$!sD%!$A`$!$Ar$!$B+$!$Cg$!$BD$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!|54B!v+3H!#Rl%u!#Rl0tfsfr!#Rl$qfpfofnfmflfkfjfiQ2{fhQ2~p!#>j$!vK3p+01F!#Rr8!#S_%!#Rr3!y|$!vB/i2V1K!u#$Vi2W1H!s1$Wi2X2Hl!s2$Xp+01AQ1kQ1e!#<Z%N!|e&C!|e2Q1e!|f/A!|fSC!|f2B!|fAA!|fLFQ1e!|gU!ug$!|h9!v&'!|i8D!|i~!|i'[!|i_Y!v,8p+01S!|j~!|jog013_S4!y<$E!zI&!z&%!#{U$!#;2$;!s8$g015JS4P!zb$m!#UJ'!zf%Q1]!zd,S4QO3S4R!s|$O3g015hS4S!{5&CO2O3Q1lQ1d!sG%1!s`+!#<N,!tB%Q!t=%!sq%FO3Q!sl+D!sl1F!sl/!xS3I!#38%v!#380uftfs!#38$r!#3:2Q2{fi!#38%A!#388G!#388h!#3:$!#387H!xh/S4Tf0!ub;HO3S4U!ue,F!ue1I!ue/g018QS4Vp+01Kp+01J!sh$fDfLf1O6!t1&2FQ1=O1S4WO1S4Xg01:;S4YQ1C!s^$g01;@S4Z!u\3JO1O2S4[O1!{N+4Q4SQ4W!xg$=!}e,HO2S4\!te$!t6$]O3O2!xl$=MS4^Q1:g01=kS4_!vn9K!t8%`O2S4ag01?8S4bQ12Q3EO1S4cg01?`S4dQ4cQ1]g01@CS4e!s4%O2O3S4fO2S4gO2S4h!~L$!vy%:O1S4iQ1;Q4WQ4iQ!uj+Mf0!uJ1!tp$A6S4jQ1<Q19g01AaS4k!s1%BJS4lQ1<g01BhS4mf0O1O4O3S4nO2S4oQ2@i2Y2bsn10112E00021112Y00!t'%!um'E!t+$!vU'JO2S4p!#T6$S4qO3i2Z1bpB012ZS4rQ!vX$!vP+Q4`Q4g!z6$!sB&@Q4`!}7$sQ!u\9!sb%f0O2S4s!ug/oQ2@!tz7!tR$[1z!tR$[Q4^Q4X!xa9IO2S4tQ4]O3S4uO2Q4X!tV2f0!t6;S4v!t9&\1o!t9$\Q!y<'EDS4wQ4tO1S4x!x9&4i!vd%!u?%y!sb$!vD%Q3B!sD+!w&04t!vu'zO2!sj/Q4xO2Q4zO3eQ!x['Q!xV$Q!xQ$Q4mQ4u!xM%g01FIS4{!t]$O6!vw,LQ4a!vm,f0O6!wf&1]!}J$G\S4|Q4`!s\$!x-+1E!t4$aO2!x6&S4}g01H=S4~!xK+6!x<<LQ4}!x2G!uQ$!sk>h!skKg01ITS50!u+%g01J9S51!}+$9Q4fO3S52O3S53g01JdS54Q4aQ4c!sA$!u>'g01L4S55!tM+53!tM'!ti$n!x6$YS56O5S57!u40!s5$Q4ie!wP$MGS58Q2W!xX$?O2S59g01MhS5:!#8=$O1Q2Y!sD%!#3l8LO1O2S5;!#=N,4S5<Q1iQ59O1S5=g01O3S5>!#\[%!$NX>!$G;,S5?!s1,@!$O6K!$SA33FO1S5A!sn%B!t-,!s$9S5CQ5;!vk+1RQ14O1p,2RI!#\P%!s9&O2S5DQ3yg03\VS5E!#9`+Lp+01Jf3O5g03]oS5F!wj%3M!sJ%O2S5G!{7$DKS5HQ1?Q5G!s+$!sO$Nf0O2i2]1!x3%]f0Q21Q3N!sf'Q!{J$5Ig03^G!#>s+4QO3S5JO6!sm&MQ5IO2Q3<!s}'!sl&!#[s+5KO2Q1|!x5&NO1Q1DQ3P!uW/LO2S5M!#_j+5FQ20Q1|g03^fS5N!t#&!sg+!#a,-NO1O2Q5KQ5Lg034AS5O!#qE$!#`^&@!#^O$c]S5PQ20!s%&1Dg034gS5Q!uj$P!#`f&P!yv,!tp'Q5DOBS5RO<f0O4Q5MQ3<Q4NQ3V!#c&7Q1eQ1]!x4']O2S5S!#bu,S5Tf<O4S5U!sg$!#b{,c!#tM6c!yD%V!#c/$5W!#c/EcO1Q5V!tO&5V!#c/0^O4S5XQ5W!#c2%d!t-%Y!#c5/!s;$O2S5Z!#c8/SO!#c80SO!#c8,!#qK&5O3S5[Q3Zp-0!s%/!wR+Q!#b;8gO2!s7':Q46O3S5\!#bA'!sX72K!sX,3!sX$!#bp5S5]!#bq+]!xP$_f!#b|&3O2S5!v/$_!#c%C!#_<>4<Q3lQ3n!#_1&5`!#`JB!#`3@nQ4=!#o`&!#r/$H!|9+a!#`L&!|L,bO3S5c!#pn&!tHC!#`K7g01RoS5d!sB7f5O6S5e!#a,:!s[:6O6S5f!s[R7O6S5g!s[R8O6S5h!#gk]5@O2S5i!x2$!#gf'5j!sxYs!s+-kQ5aO3Q5b!#tz%!x#+!#9WRHQ!#9O$!s$CS5kO2S5l!xz'!vP:9O6S5mO7!s$,!#ftB!uj@!vY&!#wP'nO3S5n!#x>M5n!vB$S5o!so,5i!wd'CO2O3S5p!#xA'S5qO8S5r!#h1D!#vs$i2^4__x!#EK$^i2_4__p!#wE$_i2`4__p!#wE$`i2a4__p!sP%ai2b4__p4!s4$bi2c4__p5!s4$c!#53;3=!#y1$2S5sQ1|f2Q1Df3!}e/tO2Q1{f5Q1{f6Q1{f7Q1{f8!#xR$Q5@f!#x_'Q1DQ1Df2!#dC$!sh'Q5kO2f9O!$A|'O2S5u!se+!t>$f4O2S5v!#y9'5v!tP/w!s9$!vy%S5xO!#ia'S5y!#id4!s+$!#^`$^!s+$_!s+$`!s+$a!s+$b!s+$cS5zf0Q3QQ1|Q1F!$&X$5!u?%!$jDRH!s%Q!#CJ+!s$[S5|!$4E%S5}Q3=!$G:$3:!u?$;!w'%~!xL%!sN'60Q3P!#;Q%WO1!#F+$f3f8fGO;!#m'$!s+$M!s+$N!#lk@i2d2H!#}#$d!x:/!#G&/N!x-$61!xF+61!y-/!x8$ei2e2H!#}Q$e!s+%O:g01SSQ59Q!#H=+O2S62O6g00GHS63!sC1Q1M!s7$<Q5=O3O3g01T4S64!#Z</OQ2wf|!#Z90{fzfy!#Z9$xfwfv!#ZJ$!#ZE$Q2{fo!#Z9%G!#I[8M!tf%5O2S66!#Z?2!#[&%!#Z?7N!#Z?&Q4dQ12Q17O1S67!v<$!y;%!yw83!sA0!$wo$S68O1S69!y-&6:O1S6;!yF46<Q4eQ67Q6<O2O3S6=g01UES6>g01V1S6?g01V]S6@!ta&2dO1S6AQ1RQ2eO1S6B!sg$!s7$!t-$!sl$CQ4d!s;&2fO1S6D!sL&6D!sG%EQ4fO5S6F!uR$5O1S6GQ24g01W=S6HQ1:Q!s+@g01Wj!#YS$6I!#TH%kO2Q6I!#YB&frO2S6J!s8/yO2S6K!sm'!s]&Q30!s^&S6L!sQ'!xz$O2S6M!tI1!t9'o!sY+N!#UO&=!#UR-f!#vx%012ZS6O!#WY+KO2S6PO1S6QO2!tX46!s}+RO4!u,+|O2S6S!v$7!t]'!ty$T!sa&!#`E$:fxO2S6V!t244!t2+W!t0+{O2S6X!t&8!{M$O2S6Y!s\&Z!sZ&tO2S6[!tX3mO2S6\!sQ&]O4!u=$2@!x;=!s_'qO2S6^!s_&_!wL+s!uQ$`!u<43!u<+a!wz-t!sT$b!t08Q2~!sZ+c!tC&uO2S6d!tY3n!sN+e!wL,Q2!vn$f!u:>Q2{!s`+g!sr&wO2S6h!u545!sO+i!wK+zO2S6j!t$966!{B1sO2S6k!u/3lO2S6l!t#&m!wC%O4!$t<7!#UC$7O1S6n!~k,oO2S6p!#4@7O7S6qQ3BQ!%Oe$6!sa$rO1S6sQ4SQ6rQ6=O2S6!y,$uQ1sQ6sg01XWS6vQ1CQ38O2Q6tO3dS6wQ3BQ3wQ6@O2S6xQ!$9{&YYS6yQ6=O1Q6@!sP$z!t@&2Wg01ZYS6{Q1!s[$|O1S6}!tH$|Q2YQ!s?$Q6FQ6GO4O2S6~!#_Y$6}g01[ES70!s~&~O3dS71g01\6S72Q1C!uX'!ue%!#\Y$66Q52O3S7!#[p+56Q6Q!#4$$]LS74!tb%^TS75Q1>O2S76Q2YQ!s4$g01_=S77g01_fS78Q6A!wo$Cf0!{p=!s+%mQ6k!xX%6jQ6LO4S79Q!#45+UQ6hQ!~|0}O2S7!sk2_Q6KQ!~>$!#3>2!~4-HO2S7;!yD%7<Q6dQ!{V%S7=!}jD!#6V%S7>Q6`Q!}:$!},,!|l'vO2S7?Q6N!s|%@Q!|L3gQ6VQ!{h$!#4'9!zu&61O2S7A!{i'6[Q6]O4S7B!t#%CO4S7DO5!{O$!x-%38!sa'GO2S7EO3S7F!{>'O5p+01OO4!#7H%EQ74Q10Q6qO2S7Gf1g01`VS7HQ7GO1O;g01adS7I!#?@/<Q73Q1=g01c:S7JQ77Q!xV-!#fU'f0O3S7KQ!tn+!tU/O1i2f1v!tS$fg01cbS7L!#a-%73Q66!z;'g01e2S7MQ1:!tE$!#fL&65!#Z9$7NO2S7OQ66Q!sK5!#fq$66O2!#nh$2Q7OQ54Q66!#dW&Q4~!sq'O6g01ePS7!#vf$!wH&O1S7QQ7NQ65Q4|Q65O1O6O6!#hC$=g01fIS7R!u>%S7SO6!#m1$p+01KQ1@!#ug2PQ24!yn6!{O2!xp%4sO2S7T!{Z'7:Q!z]'7C!#52%!#4`0O!#z}0!#mZ&1:g03_HQ6pg03`VQ!#r:$13!%0h$7UO1S7VQ4dQ7V!#BM,!#BS-X!#Ao/7WO1S7XQ4eQ7VQ7XO2O3S7Y!#LQ$3EO1S7ZO2S7[O2S7\Q!#rn%:f0!#718!t;0HQ2i!#C02!tC%!x[$^!#n8&S7_!#qV27[Q6o!xS%_Q3B!vu$^O2!sG0!y#&!#rS&7`g03a6Q6oQ7[!#ll&1:Q7`Q7^!#j$%1:Q7\!s5&!#5x%pQ51Q67Q19g03bOQ67Q7VQ4cQ7YQ1Q!#un'5O3O3S7ag03c7Q6pQ7YO2O6S7b!s~'aQ7^Q1:eO3S7cQ!#Hl1P!y>K!uW$p+01L!ut$!yE1S7d!yHGQ4dQ!#H</!#H&3!s8/7W!w`/e!ws5f!#H%%7f!y3%gg03dE!#G@%2z!#G^+!sc$2O3!v:$S7hQ6G!|0,!u1%!s2&!#6B6!uv%!xT$6iO4S7iQ6XQ!#5s$O4S7j!#>?7HQ!#>7+O2S7k!|R:Q3BQ!#=y'7gO2S7l!#<I%sQ!#=q$6pO2Q7lO3dS7mQ!#=f&Q6yQ7g!#=a'7n!sp$!#=I3!ud$O4O2S7o!#=I&Q70!sa%7o!sa$pg01kdS7q!xW$:!#7U%!#3J7!s+0]Q6[!#9%%XQ6LO4!yN-_!yN3MO2S7r!yQ+S7s!#:e%~O2S7t!z@1>Q6j!#<O$!#<i2!#<O,IO2S7u!#;o%vQ!#;Q,wO4S7x!#<RB!#>F$S7y!#<R76hQ6U!su%z!y+7y!x|&{!#>B:!#Qr8O!zI$2S7|!#<]'!#>W$S7}!yh'~!#:h$!yI0P!#6u,2i2g1tpB012g!~>%f0O5Q7R!~<5!z\&!z=:!}G43!}G?!s%0H!s+7!s%$!%\-$!}[&80!s3/!}y2O1S82!s953!~6&83!~6$84g01k8S85g01i=S86!~A6!sn$2O3!sA71!sA,4c!s8$0O1S87Q!$,5$87!t5%8O4S89!~zW!~Z,H!v::3Q!%KN2!uc':O2S8;!#3b&8<!#3b-!#Jx:!s%'2<O1S8=O1S8>O1S8!#zA+8@O2S8A!#3zF84O2S8B!#3z17kO2Q8BO3dS8C!#3z/84!#3z'8D!#3z8!vd$O!s~$E!#3z-!sa$8E!sa$FQ!#3u4!{_&!u-1!{_0!{Z%g01hUS8GQ86Q7^Q!$$>'88O3O3S8HQ8;!#C/%8H!#C/27^O2!xb%!#=L-]!s9&g01iiS8IQ7^!y2$8!#CD$!sF'6S8J!|x%!#>V18@Q6G!sz%!#?p<HQ!wi/KO2S8L!$-d-1:Q8LO2!#>@%8AQ7EO3S8Mg03:L!t1+6S8N!#=r%8MQ8L!#=r%8O!~\3Q!zx'!#5`,!#4z-8<Q6SQ!#3}$S8P!z-&!wD:!#=R6!~V11!#3$4!sA5!#3j-y!{x7!s$1S8Q!s95R!~~'R!}o%Sg03;\S8T!#^S+14O1!~`-Q!~`,12Q2|O1S8U!#DQ3!s22!u3/SO1S8VO1S8WO!ty<XQ4eQ8UQ8!#F'$8YO2S8Z!#3W/!wK&!#;A%!x\$S8[Q7w!#HA$8PO4S8\!#VP<13!s%:!tx%x!tk;!tq']O2S8^!|m:S8_!~x1SO2S8`!~x28AO2Q8`!}{$a!~x1S!~x,b!~x:Z!~x+c!~x0SO1Q8c!sa$dg03<HS8e!#?n8!v[,MO2S8f!v[0!#QY,8AQ51Q8U!s2$Y!~w%g!#3_;!t:,!wE&!sRE8_O2Q!#AjSeQ6d!#>6%S!#Aj17>!#Aj2N!#H:,S8hQ4y!v%1yQ6X!#A]%!#Aw0!#A]-JO2S8i!#@z$8j!#@f,8k!#W-D!#Cf$S8l!#AZ8VQ6_O4O4!#3[/!#C99!#AF8P!#AF%8m!#AF&!#CN'O4S8n!#4D&!wU0Q!#8b4!#5b$f0O5g01o\S8oQ!w\;8hQ8[Q!ut'!t1'f0!t0ADQ8gQ8^g03=YS8pQ8@Q8]!~M$Y!$/k%8]O2O5S8qO4O5Q7Rg03>gS8r!#7;'g03e1S8sQ8L!#ov/!#op$zQ2{fq!#o`%IQ7|!#o@1p,1!#X&$f}f|f{!#pB'!$K_%!#:}%8;O2S8tQ1up+01M!w%%Q!uI%8_g03fQS8u!#XS%!tV2!t#%!t\'8;Q7r!#qT-!tnB!tW'!tv+!|G%1uQ4]!tZ$fI!$Eh%8:Q1@g037:S8v!$>4%Qf0Q1mQ1=Q1u!$Dv&a!$Di$8wO3S8x!#Vl&g03h1S8y!t,$fIO2Q8tg03C6S8zQ8:Q!$5I$!$4+$5YQ!$3d+!$3H04O3S8{Q3Z!$2#&!$1x+!$|d$!$1c+!$$|U!$1c%o!ue%O2S8|!$$yG8|Q4=g025fQ!$,P'3>O2S8}Q19O3S8~!$$p'!$$d:!#~U&]!tH$Q1|Q8:Q3TO2O2f!$gI$LS90!#yk3!#ye5O2S91O6g03iUS92!#X?&rO2!w+B!vw&@!vz4!$q]D!$oy,4A!$lLF4K!$iF+1O2S93Q1|f1!$p~$94!$z]0!$js$Tp!#ev$!v'%!v$G!t1+!{0$!vt$!s0$!$jW%e!{@/Q!$z$&f0Q1DQ20Q3!{6%u!$]H$!$&A'95!#D+%[S96Q!%4v&!$&R$Q8:Q95!$C1$!w2H!{'v!$1%$!zxJ!$0_$8|!$1Y&!$45&2dO1S97O2Q5bO3!$4R$!$0u,!{'B5!|M&98!$$Z%8:Q1DQ97!ve,!$$b'!{C,9!xAK!s}220Q2L!wi/!t&+S9:e!sW395!sE-;eO7Q8tQ91O6O\Q10Q!#86:{Q2{fr!#6F%JQ8m!#86;~f}f|!#6~'!$\q%Q!#8''N!#66%ORg03k7S9<Q1!$cZ4!$^n$0f4!$]|$!tb4+0!#7#$Bp+01A!tq$p!$i~+g03lES9=!tD,RO3O2!$cB$fzfyfxfwQ2{fv!uG&N!#=}8T!{W%>O2S9?!#9/2!#9V%!$'9$g03FbQ8LO1S9@!#=%-U!#=%,!%H'$VQ1ig03GmS9A!#sf$U!s'$!%LJ-!s;/2a!s8'O!$5%&9Bi2h2a!}=%hi2i2a!#>,$ii2j2a!$7f$j!#k#2Sf1!%@8$!w+'9B!w/,5!w/=D!w4-!w/'!$au&!w&/S!w&$!$gH${!w+%Q2{fw!w&&O!w&9U!w&%CO2S9D!w&3!y\&!$/=%!vx1V!vx8Q!vs'V!s'$!vs2!s;+!vs+VO!%N_3p+01Xf6!vJ%!v;$7!v;=Fp!$h4&D!v;+C!v;6U!v;$!%r'$!#A@$zQ2{fy!v;&Q!v;9!%kQ%S9E!v83!$3H%!v88X!v8AY!s'$!v82!s;+!v8+YO!%O-+!sf0Z!s'$!sf2!s;+!sf+Z!vv7\f:!%U&&!sx-\!s'$!sx2]!s'$!sx/]!v&%F!sM0^!s'$O3S9G!sP,^O2S9H!tK3`f>!%RO,+01`!s'$!t1/aO2S9!#Cx$0!xc=Pp+0!$t4$N!xc+M!xc6_!xc$?f>f=p+01Hp+01!tX$!yL%Q2{p+01D!xr&[!xr9a!|/%J!$k\3p!#5[1+01@!x~8b!#_',10!v43df0O4i2k3ms'pB012kQ4SQ2XQ!&4z'2c!#U$2!&,%-S9KO4O2S9LQ1;Q2XO1S9Mg03I4S9NQ!$q3$!xW'c!s'$!$pf$g03JDS9OO1f6f2!#K@$KL!$q&%9A!$l{$9OO1O3eS9PO9g03LTS9Q!wq&!sr/!sN%5g03mdS9R!tD2d!s'$!$yG2`O!$yG0_O!$yG?^!&+u7!&OYMQ1cQ1g!#JD+!s/+8wO!${J%!&-W'9SO3S9TO3S9U!$xj$S9VO3S9W!$xz&S9Xp+01[f7f3Q7RQ3Weg03O4S9Y!v^,L!$WZ$Q9!#zD$3eO:!$|M$!v/+9XO4g01emS9ZQ1:Q9@Q8Lg03PES9[Q8K!$Zm+5TfQO4!$Z62x!$Z66!&NS$9\!$Z6$9]!$Z6ExO1Q9\!#QI%9\!$Z60sO4S9^Q9]!$Z6%y!t-%_!$Z6/!#_~$2S9`!#E>~!#E>,!#MC/KO2S9a!#EIG9aQ4=Q!#M$P!$a]%8K!#M$3b!#DcG5SO!%sr&:Q8LQ9@O3S9cQ5!#VY$LQ!%#'4h!#5U<Up!#KT&S!#5U'R!#5U5dO3O2!%p4$p!#U,&Lp!$ww'!#5U%I!#5U%`!#5U8f!xD%dO2S9e!#5X5!#6S2!#5X$!#Xf0g!#;W,!#T>$Z!#Li%1]Q!$,`4!uqT4s!u\N!u<NQ8L!u=A[Q!${h$fp+01ep+01cf_fgfL!$nd%X!$p-+fQ!${N4!%-;'!${K@cO2Q!${@&!#mY%4_Q9eQ4gO2S9fQ1!$t{&!$qM4h!$z-0!$qL:!#_Q-!$yA0e!#Ft+g!$-a'9h!#o129d!$y9&!sB&@Q9d!#3y%!tg9Q!$y/G!tC+!$y&?!z\$i!#[?$9j!$y&-4v!si,!$xZ%Q4wQ9iO1S9k!vX,4y!sN,!$xK<9i!v&'!$&M%!sL+9kO2Q9l!$xK>9j!$xK$Q4{!tN$!$xF-gQ9e!$xF49dQ1]O2Q4|Q9d!$xA69e!$xA+9mQ4~!wN+!$x<<gQ9m!w?Gl!$x<>gQ9f!skL!#jy$9e!$B\$9nQ54!z|$!$ww0Q!$wr'gQ9n!$C$,O5S9o!t^0!s5$!$wf$Q58!$Uu1!$wQ@g!#4}$pO!$wQ-9qQ5=Q!$wD'!#YA$9p!$uY85DQ3yQ!$uD-g!|6$fNO5!$so%gQ5GO2Q!$u/4if0!#g?%]f0Q5IQ!$t\,h!$t\1iQ!$tL0iO1Q5LO2S9r!$t<4Q!$t7$i!sR-!$t7-iO!$t7'Q!$s3'9r!#?D/W!#?D4~!#?D6~!#><$s!#?D%t!#?DE~O1Q9s!#?D&s!#?D0yO4Q9t!#?A$p!%X:%!%V`/!s;+!%Vc1nO!$rQ0nO!$rQ+!$rD@!$q/4!s+%!#?|$f2Q5^O4f!#@5'O4S9u!#b`B!$pgtnO2S9v!$hM$9w!$pR_Q!$p2=!$oo<!st=!$o9;!$nYh9v!$nY,!$mI,!$m-/S9x!v'+5qO8S9y!$k<J!s+$^!s+$_!s+$`!s+$!%k+$!%5=$cS9zQ!$gZ&5{Q5}Q5~Q!$e,,22!$e,/b!$e,T!s+$!$e#<!}j$S9!%dZ+9{!#bA+!$e#&!sj$!$dy'Q62O6Q!$d_99q!$d_%!$'x2j!#BJ9Wp!#ZP&U!#BJ'TQ1^!&Ep%!#T1+!#BT'!#BJ%K!#BJ%b!#7%8h!uO%|O2S9}!#Bj5!~O$Ip!#Bt'!#Bj7i!$,9'6=!$Ux$!#|5EZ!#z~+NO2S9~!$Yt,!u^$O2S:0!$TO$:1Q!$a^9p!$a$%:!$[4%:!%D0$:Q!$aI-fO2S:4O1S:5!$F7+8[!#{w8!s}+LO2S:6!s}&7!s>,TO2S:8Q!$`k+p+01WO2S:9!sr<bO2S::!sr&;!s>%fDO2S:<Q7vO4O4S:=!$`VHp!$B$%:>!su&?!$Uw=EO2S:@Q8j!#}y0!s+&!$:\'!$FX':A!t3,VO2S:B!tR8Q9}!$^l/p+01OO2S:CQ7<!#~7%:D!$^W>8>O1S:E!#Y-':FO2S:G!yl8O7S:HQ!$^1&!$-C&L!$^+':IQ6zQ71Q!$\[3i!#@}&}!#@}$:J!$\[-:5Q!$#G$!$\F,!$Vd1!$\<C7<Q:C!v$%:B!zk&K!zk,!yN'fGO2S:L!z:::?Q:0!yg2XO2S:!{Z=cO2S:N!xp&OQ!xR+S:P!y]D!|y&S:Q!yP'S:R!yS6!wY$SQ:3!yS1:AQ!{P:!#RU&{O2S:T!y84PO2S:U!{V+VO4S:WO4S:X!$\H/8L!$;<$:Y!x|'!$\=$j!$\=3:HO2S:Zf1Q7HQ:ZO1O;Q!$\33:JQ1=Q!$\-47KQ!tG+!t9/O!#mH$fQ!$[o':JQ9!%B2'!$?<%:J!#N,,|!$[j$:[O2S:\Q9}!sK6!#JB%}O!$[j':\Q54Q9}!$[j-!sq&O6Q!$[e'7QQ:[Q9|Q4|Q9|!$[],!$[L0fQ!#Tj4k!#7,8!z_2!$[A+8[Q!yU':W!}t&!}J1j!#S|5!#:`3!t@6!#7f,!#7H'1!#b+&fO2S:]!#7@/!#5c&:DO4S:^!tX6i!$?};!$;X1!$=g1!$;y1!s;47UO1S:_!#4C$`!#fX,:aO1!s$AS:b!$?~%:bO2O3S:cg01m3S:dg03o:S:e!$Kc5!s~$!$K~+1]!sA-`O!$@D-1oO1S:fQ1RQ68O1S:gQ4eQ:fQ:g!t=%hO4S:i!#<m%!vT&3w!$jp$noS:j!zJ$^Q1^O3S:k!#7@3!$C69!'+1$O1S:l!ui5mO2S:n!sq6!#8'-oO2S:pn010!s#$20000S:q!#8<9!$?i/:cO2S:r!$?i1:GO2Q:rO3dS:s!$?i/:c!$?i':t!$?i8!vA$O4O2S:u!$?i-!sa$:u!sa$vQ!$95=!|U8!{;2gO2S:w!{;1PO4S:x!|m'S:y!#`+4j!$9l5!x1$Q!x+'g01feS:zO3!#6-%:GQ51Q:f!s2$hO3!s?/7EO3!w=-101S:{Q:qg020kS:|Q:kQ:FQ:mQ:oQ6G!yc$h!#P&%:mO2!s1'oO2O9S:}O4!$Lh+4_Q:zQ4bQ4c!$S_&r!$SW%1r!zO%~O2S;0!$M%7rO2S;1!#][';2!#][&^!sS+Q4_f0Q!sf$!sP,!#^&21]!sH$O2Q;!$4L&;1O2S;!$kf31^O2S;4!sU&S;5Q4~!se+!$ei&;5!t:$!$ei&4_Q1^!tQ,eQ:zg01gJS;6O6Q!$Q6$:z!$Q6+:~O3O3S;7Q8I!v<$c!s9%6S;8!t0'7Q;1!$Np%;9!#6<2kQ!y+%Q:n!y,8!$ZNE3!}y4!s%'!&}e$S;:!}}4;!%-64;!%-6&;!%-6$;=Q85Q!$Yq'7Z!#4V+;;!#4q;!t:$2O3Q:~O4S;>!#J:/:!$`/3!#?n6!x>&?!#?o,:VO4O4S;@!#E7:!v$-:lO1S;AO1S;BO1S;CO1S;D!u],EO2S;F!}::!#49/;=O2S;G!#492nO2Q;GO3dS;H!#49/;!$|U+;I!#498!v/$O4O2S;J!#49-!sa$;J!sa$K!$K%S7vQ:U!#Ek%9!$K%1:?!#4X2hO2S;L!#M/;:QQ:B!#Es1YO2S;!#Es<dO2S;!#Es%;OQ!#Dr'O4S;P!#EsA!#Gt%S;!#Es+;!y'2yQ:7!#Ei4!t]9!#RT8j!$+y$!#Ex3QO2S;S!#Gq&;TO!$_i&!y71k!#7K3g!~5%!$e[9kQ!zh&!y~:!#@QK!~E45!{9$U!}s3!s$3S;V!~''V!~'%WQ:dQ!#?v'!%8q-!st$!~',!~F+7Z!s`%XQ4dQ:f!s?&!s/$!s?%YO4S;!$X;&!ug&!#:Y-:wQ;1O3S;[!#?_8!}P%\!u&,]O2S;^!sS6!}u/_O2S;`!#?A1;a!~-HWO2S;b!~-2;FO2Q;b!}1$c!~-1W!~-,d!~-:!$X+';e!~-0WO1Q;e!sa$f!#?A8!|$5!{^2;?!{^-!zZ,!#>~0k!#>~;;[!#>U%;F!#>n+;!$Xe$;g!sB,7EO3S;h!#>t0Q;aQ:|Q;[Q;EQ;]Q;_!#>l%;!$RY&!wt%i!s4'!w]$jO9!#>o$;[Q3!%3Y%f0O2S;k!vt&!y0%;L!y0$f0O3!t{$!sA-!#4T'j!#<q%!sK$!#LV1o!#5iD!#Z_-SO2S;l!~Y2ZO2S;m!$tr2!#4D'!#6M$S;n!#6<2kO2S;o!#\ED;S!sh&pQ;M!#6M1\O2S;q!#4n7p!#Dy%;r!t~-fIO2Q:QO!%=RKp+01RO2S;s!tS&t!#[z7;?Q;Q!#6X3!sh+[O2S;u!t/8!#6e8mO1O2S;v!#6h+:8Q:?O!%;=-!z[$f1Q;^Q!}}3!{>/n!#Q/-i2l2K!$O5$lf1!yF9i!yF&S;wQ3xO3!zW&1!#Jh%!s1$!#DG%!#?F$xO3S;ydS;zQ;y!#{|%;x!sO$!%;C$22>S;{!#D{&!t6'l!#D{$|!{>%}!t:$!#Rw$f1Q1r!#y4$!to$!sb+!yE$!#G#$~!tj%5H!t<$|!t<+Q;{f0!sJ%<0!sz/!vv$lg022[S<1!s3'43S<2!s3$!#sL/[!#sL3p!&1s%!#sO2!s>&O1S<3!#sR$<4!#sRD!st'<!v|'<3!#sU0}O4Q<4!#sU+DO!#sU5!#7s$2!$V<u!$48]!%`-'<5!&F$D!$40,S<6O7!#o_BS<7Q!$W]'!%Z]$1!$4;%!$WP-S<8!x^$23!~d&!#o;9!$ZU7O2S<9!z:-!y4%!yh%:!z4%!#w%%{!z1,1!{+$<;!sF&sQ1@f2f1O3S<<!%ZX%<=!s>&1f0O3S<>!sd,2f1O2S<?!sd$S<@!&F5%<!&bJ%f3f2O3S<!&3+%g0327!t@%f1n20!~Y'1!~Z$000i2m1m!vO$!s+%]S<!}y%@Q<!&40$m!s+$]S<C!{~%n!&D`%S<D!tA%!s;'O3S<Eg02e[S<F!#94123!#94D;nQ:9!#9#1^O2S<G!#fq$<H!#9&68!#6k$<I!#9&2oO2S<J!#9&D:0!sh&K!tE,]O2S<LQ6WO4S<M!s>,`O2S<N!#8L;kO2S<O!su&P!#9=%MO2Q;t!#9=G:B!sb&!#He+<!#@,3!sT+!#<L%S<S!#9D<_O2S<T!u#8!#9D721!#I'0:MQ;pO4O4S<UO4S<V!#Hy&!$u3-22!#c7/!$#a+!%rG14!s+$5Q43O3S<WQ4:!%rB%S<X!sS&<XQ!%rN,!#4?NH!#~fZ!%jt83O6S<YQ4J!$#g,!sQ:4O6S<ZO8S<[!#|{G!#|o%S<\!vI-!}r$0!&QB$1{f!&QW,1!&QW14MO2S<]O2f!'6`%S<^!%f`3!%fT%S<_f0Q4LQ!$e,,2!&Sd$!s0$!$e,%!s2$f1f`O5!#5T$!#5\%l!#|U$!s2-!s8+012l!#4C&wQ6@O3Q!#=j9Q;}!sF$!#=F9~!sc%!#=34<0!s]/!#=%$Q!#6l,<:!s`%!#6_1<;!s=&wQ<<!'|}'<`!s7$>O!#@W&<?!sM$S<a!#6?&a!sH$A!sY'g027E!#68>!#In$!s+$ES<b!#63&!%jh$D!s+$ES<cQ<D!t#$EO1!#`a<z!#`a&zO2O3S<dO2S<e!#`a7zO2S<f!#`a'<g!#`a:!sf$!sP,!#`a5<e!~G$<g!#`a%<fO!%0z,;4!sG&S<h!#`S%!s6$!#`S&<h!t+$!#`S0!tC+eQ:zQ!#`N9<dO!~`$i!#`N+!s9$!t$+iQ<f!#`K$!#U;1!#9:DpQ:M!#4i$<T!#9,%j!#9,+!#82&!#8t'20O2S<k!#8t;<QQ<G!#8V%l!#6U+aO2S<m!#6U7!zf$O2S<n!#7D%o!#8V%NO2Q!#7Q$O4S<p!#8YB!#;P$S<q!#8Y+r!#8Y2<I!#8H3!#:<9!#8;82!#8;0;M!#:G%S<sO4S<t!#8;&`!#8;-3!#dTd2bO1S<u!#Y73<v!s95w!#YJ%<w!|%%x!#dO;!sd$!#dO8!t:$2O3Q<dO4S<y!#dO/!wR5!w02!v`%<fO2S<z!w;-<s!vK%{!#dO9!#Y],<|O2S<}!vf8!#Y#1<xO2S<~!#Y#2`O2Q<~O3d!#X|/<x!#X|&!#Xy8!ua$O4O2S=0!#Xy-!s^$=0O3d!#c~S;tQ;!|q'N!|q%=!#yp,<Q!|q31O2S=2!|q=q!}a$WO4S=3Q::!z~8p+01mO2S=4!{}%=5!|d&OO2!wX&O4S=6!|dC!u/%S=7!|d+=8!#c~2<K!|d5!~J9!|d93O!uh$9!|g-m!~X&S=:O!#TB&!x|14!#ct5<iQ<f!#ct824Q!z5&!yk:!#ctBH!}S1!#d-4!#dO9!%<G0S=!#o9,S=<O1!s$AS==!~,&==!~,$=>Q:dg01m_S=?!#dV5!sy$!#dV51RQ=!#ov,!#}F$!t|5!s/&TO1S=@!t[5A!#e3%=A!t[%BO4S=C!~{&!v~&!#}q'QS=D!#XN%<kQ<fO3O1S=E!#dh5!s+%8=O1S=FO1S=!'zJ'S=HO2S=IQ;^!#d{1=J!~zG=>O2S=K!~z2<}O2Q=K!~z3=>!~zA!u`$!~z%L!~z/!s^$=LO3d!#dr8!|t5!|R2<z!|R-!{X,!#dr/!{W6!#dr&=E!#dV%<}!#dr+=B!#|b,<}!#|b5Q=JQ:|Q=EQ<|Q=HQ;]!#dl%=B!#Y/%!wC%MQ;i!#da&=EQ3wQ!#dW'!xO+=!#@S$O1!#d\0!sF+!#52'3O!sP0!#RS18!#6LD<KQ;q!#N&%N!#dG:!#6n%S=N!#6Z2!x+$O!#dGEm!sh&PQ::!#dG1eO2S=Q!#577!#AX%!sb&R!#6r%RO2Q<qO!#R0F;!%[>%=S!#d:7<zQ=!#sl4;!#@RN!'qx$=TO2S=U!#6o&<LQ<!#f8%!#d01!}26!zT/7!#R$/!#d&0!xl52!xl+S=V!#d//z!#d/+z!#bo%<fO2S=WO3S=XdS=YQ=X!#MC%=W!#Ld+=DQ!#d,325O2S=ZO2S=[f0O2O1S=\!#d21z!#Mj,!sj/!y3$1z!s[%]!#d7-=[!tD2f0!sO+^!#d<225Q<1!s-&2!s-%!#d2-d!#d27L!#d29L!#5a$_!#d2$=`!#d2HLO1Q=_!~%'_!#d2/p+01GO4S=aQ=`!#d8+M!t7%b!#d;2!s>&cO2S=d!#dA5<7Q!#aL&<!{i&!#aLQ=e!wT1!vQ%!v}'f!v}$g026IS=g!sN36!#OK$=hO1S=i!#a\'!#b?&27!sF&j!#R~%1!'$E%3wQ=h!#R4$=!#5$,=jO1S=l!x@&!#R9%6dS=mQ=hO1f0O4Q=kQ<bQ<c!uj%8Q1zf1O3S=n!'#;'!s>'O3S=oO1!$l4$!v<%;p+029fuf}fb!$l432<!$l442;!}j%p!$l7C29!$l77!~g8<!s{%qO2S=r!$lW$=sQ1!$lW;2>!$lWa2;O!$lW&=t!#T?'=u!#Sp2=q!$lW&!sB&@Q=q!{T&!tg9!$lWH!tC+!$lW>2:O2S=v!$lW$=w!$lW1!si+!$lW,=vO1S=!&f--y!sN,!$lW<=v!v&'yO!$lW0=xO2Q=y!$lW>=w!$lW+=v!$lW/2=Q=r!$lW4=q!$lW'=q!$lW6=r!$lW+=zQ4~!wN+!$lW;2=Q=z!w?Gy!$lW=2=Q=s!skL!#@^$=r!$RX$={Q54Q=r!$lW;2=Q={!$lW0=|!t^0!s5$!$lWW2=!|O%}O!$lW-=~!$lW5=}!$lWI2=!|6$fd!$lW&2=!$lW92?!$lW<2>!$lW02?!$lW02?!$lW&>0!$lW:2?!sR-!$lW,2?O!$lW5>0!#:}/m!#:}7U!#:}9!'R{$>1!#:}$>2!#:}HUO1Q>!ti'>1!#:}3PO4S>3Q>2!#:}+V!t7%4!#:}2!s>&5O2S>6!$lo-2!'DT12!'DT-5[Q3ZQ!$fBBH!$fB/x!$fBr!wU%S>7!$fB'>!%Ja,S>8!$fEU!{%$!$fE5!#F8>!#EU0<L!#FD$>9Q!$;x%Q<O!#XI$>:!#H~5<!#H<%>;!#H~2<O2S>!s'$=!$=`:;!#Hh+jO2S>>!#H}$=4!#G;7p+028!#Hp&>!$>u%fZO!&G;,<!&FP%>@O4O4S>AO4S>B!#I/8:O!#Hv:!su,!$>r%>C!su%D!#Xx0n!tu8!#3x8>!xC%EO2S>F!#I2&!#KQ+IQ<G!t:&GO4S>H!#IF,=I!#I,-?!#XED!s%'6:O1S>I!#Uc3>J!#W@%>JO2O3S>KQ6>Q6?Q!&Nq$!$Uf1!sg$!sM$LQ!&NC&>M!#b5/!w%/!vC/!s+&!$fU&!$iy,!y4%NO1S>OO!$fj$Q<nQ!un01!#Vl13Q1HQ=FO1S>P!uD+2S>Q!v=8O7S>R!#VP/>KO2S>S!#VP1=IO2Q>SO3dS>T!#VS/>K!$<M'>U!#VV8!u~$O4O2S>V!#VV-!sa$>V!sa$W!$g,32?!#;S%>F!#;S$>X!$g,->OQ!$g,@>L!$g,C>G!ys$!}u$n!}u&Y!$HC,!}d4=O2O2S>Z!}a;O!~e$!#SS/nO2S>[!{j8p!#FN$S>!&O>%>]!}d&[O2Q!|\'^O4S>_!}S9;!}S<>;!sd%`!}B0!#399!yZ&>7O!$H&4fO2S>aQ>@O4S>b!z6%S>c!$fy/=I!$?e$>d!yz'O5p+02@!$fy3>RO2S>e!$fy$>e!$fy8>X!$fy5>LQ7KQ!tG+!t9/!$fy4>XQ>F!$fy1>X!#D?+>E!$fy$>!uT$gQ>F!sK6!#Dd$>FO2S>h!$f|&>gQ54Q>F!$f|-!st&!$f|1>fQ>EQ4|Q>E!$f|:2<Q!$f|32A!#37,!xe-!x8/!s+&gQ7T!$r^$>iQ=4Q!we'!v?%!~N0@!#Wl0!$g#5!t7,!#4TB>=!#471S>j!tC8?!#rvJ!s;12j!#6}$!+W'%S>!$cE4>m!#7A&m!#6r$n!#rb/1RQ27O1S>o!#7F,l!#g^/!&^v'1RQ1p!#7a&p!#|m&!&#o+!s4,!sI%qO4S>r!${r;!#><7!#;70!yF$!%c-+S>s!}''!#>A/>A!#_2$!v{+!#872HQ!#8/0t!#8/9!#8+0nO2S>u!#8+1>QO2Q>uO3dS>v!#8+0n!#8++w!#8+9r!#8+'x!#8+/nO1Q>x!sa$y!#s[G!#6z-!v[,y!#5s%zQ!#6v/>^!#bJ-!|,8>Z!zh%!|&+S>{!zh't!|,;!%z5'GQ86Q>F!$$4+>qO3S>|O3S>}Q>s!#39&}!xH-h!xH/Q>sQ8I!#33%>q!#33+!sI+6!#r$$!#NUD!+dw82!&02/S>~O2S?0O2S?1Q2MO4S?2!#Nj/2^Q3;Q?0Q2M!tS$6O1S?3fm!#K&%?3O2S?4Q3y!#LZ/kO4S?5!#L]5S!#L]9S!t\$?6!#L]$?7!#L]HSO1Q?6!tY'6!#L]3NO4S?8Q?7!#L]+!'|J$?9!#L]2!s>&:O2S?;!$EwT!%6;\kQ3tO3S?<!&{80o!|5$~O2O3S?=!%qKM?!'gi&!wa%>!'tc-?<Q3pO3S??!%SLC!{8$!'d?&3=Q1Df0!'re$?@!s3%!yQ%A!#Mz'?A!tA$!s1$!'x#%?BO!$Fg$12Jf0Q1FO1S?C!#OS$S?D!#OV3!#d76!#NU@!zl$O3O3S?E!#:<2A!#35K!#@_-8O2S?!#Jf'!#3E7>{O4S?G!~s?!#|$?!}H11H!#K,6!s>5!$a1'S?H!}x-?!#KL3!s$3S?!#K\&?!#K\$?Kg02CLS?Lg03ol!#:}%3G!#:}+?I!#;@/!#;[-!tK$!&GH/!u',!,3m+?M!#;O%?M!tA%!}A$O!#;J%!vZ&!#KM53Q2=O1S?!#:D-?!#>`'g028fS?R!w1%4ZQ1D!%`<&!&zf$?SO1S?Tg040XS?UQ?FO1O3S?!%o[,S?W!#:|/?KO2S?X!#:|2tO2Q?XO3dS?Y!#:|/?!#L&+?Z!#:|8!u^$O4O2S?[!#:|-!sa$?[!sa$\g02D8S?]!#L/1@!&dc&3!#9;+?N!{H%^Q2Mg029jS?_Q2M!#ED%?FO2O2Q?VQ1>!#LJ5!{j5!{v0@Q>a!#S9%4!#y0:!#?r1!#T-1@!w@%`!#@//?a!#J4/!#L|+>!sE%b!#L|9;OQ<n!#L|1oO2S?c!tc8p!#hj%?!&;m$S?e!#L|%\O2!#L>%!#yTC!#O4&!#M+9:!sl$!#>h5?b!#>h$!#Ng9!vN&?`!#M7+;r!#N`%!#H@'!#Qc%t!#Lz$?f!#Kg+f0!#Lw3?WO2S?gg041]S?h!#fK%@!%kg12<!%kg02;!%kg?2:O2O1Q!%j@,?iQ2NQ1_Q?^Q?FfKQ3!&sn$NO1!uP$NQ1_O2S?jO2S?k!sD$?Q2MO2S?lg0434!s_$0Q?S!#@|%?!$lG'DQ32Q1G!#?+%mO2S?nO2S?oQ?1!sS6!{F%33O2S?pQ?m!{N%oQ54Q33Q4c!|#$Q4~Q32!sD%!#Md0?n!#A<&DQ31!sf&S?qQ9Z!}\$qQ?ng01ChS?rQ1F!sJ&3O4O6O6S?sg044HQ1FQ>~Q1KQ2N!#e-&~O2O5O5S?tO<Q7HQ?g!&nX$2EOS?u!#:C/9!vd%!#QP%!#5N%!xV/O1!#Q9+?^Q?1Q2MQ?sf0O6S?vQ7RO7g02FfS?w!x_/?ifKO5!%ia+1LO2S?x!#<y%!%o$'?!&i1$2!$\a%g02H7S?y!sp&A!#6A+3GO2S?zO1S?{Q1PQ?aO1S?|fzQ7Rg02INS?}!s\+!z/2=!z/2<!z/A;!z/4~!z/%g02?^S@0Q?|O1fLQ?kQ1s!z9'g02>SS@1Q!sT$O2Q?jO3e!z<&@0Q1_O1O2S@2O:O7!%z7$Q!#8w$AQ?{g02JbS@3!t%$!,A_$2KlS@4!uJ&B!uJ3>!uJ2=!uJ8><!u@1@5!|I&!'oa,!#6,2A!wV$!#6&,O1S@6fM!ue1Q@1Q!st$!u`+@2Q7RO;!%t7$!uQ&BQ?TQ@3Q@6!+Bp$Lg02M=S@7!sb%Q@6!+9M$!#nh%!&9Q%@3!tn?B!tn5!s-$1S@8!$,f'@8Q?3!+5L$!#Ij'p!#oF7X!#Ig9!,KH$@9!#Ig$@:!#IgHXO1Q@9!uG&@9!#Ig3SO4Q@:!#Id+YO!$hT5!s;$S@;!%]-,!v8HG!v83S@!$?R$2S@=!t5/@=O1S@>!%]l3Q1!$i\V!$iQ]!#Jl01KO2O3S@!#Is&Q<YO7S@@!$]J+!syK@?!&ED&GO2S@AO3S@B!#Jq&!$\lH!v+&!#4n'Df0!to$S@CO!$h+$@D!sB+!+>f$!sE%E!tC&FO!+>i4_f0!#5X+1RQ:_!#5S'Q1Ff;O3S@!ta%LS@!td%T!s+$!+/,B!tW%?zO2S@I!{\0q!{\8Y!{\1@;!{M&J!{MIYO1!sZ$!{M%;!{M4TO4Q@J!{M,Z!{M7!,$[%!{JQH!~\9S@K!{G0KO1S@L!%f5<!{Pp<Y!s@<Z!%dgT<6Q5f!%bk'@M!{dI!{^&BQ?>O3S@NQ3l!&#r,!$eGM!s+$!%c8%S@O!vS4{f1!$eQ&f3!$d`$f0!{$$f!+d_'S@P!{M&@F!#U=$@QQ!+Q$/!$eX1!s+$!'M-%S@Rf0!#|$'!xk%O!'OD/!y#&!'bV$!%c@+kO2Q3!'eY$@S!#}k+1Ff|O6!|c%!|`RDQ?z!u6&T!'NY$@U!#B{%!#C?'1K!~N$O2!sR$r!s<$!s9$3O4S@Vg02NIS@W!|w&?zQ?0O3S@XO1S@YQ9LQ9MQ4^!#Ey$Q1?g02P4S@Z!tN,!+Wv%2Q2c!#Wq$9K!~G&[!$+y&S@\!~R0t!~R8\!#;09\!#9e$]!~a&^!~aI\O1Q@!'f1&@]!~a4WO4S@_Q@^!~d,]!t7%`!~g3!s>&aO2S@b!~mQK!~m7S@cO2S@d!~p0dO!%q|:!u`$!$q>43Q!'d{,!$p|&S@e!%rA+a!#36ZZ!#_vXnQ3l!+TC&kQ!+VS$!#_]%!suW!'[q$|O2Q!'e`-Q5e!#4%&f!+WN+2OPS@g!#4x8f!t6G9KO2S@hQ3lQ!#<x+7!%peM!#4M/S@i!x,4!$rm%3=!+T`$0!+U>/Q5|f1O2f3!#4O&jQ@Zf5!|]&@FO!+U/7!#4Q4S@k!#=Y$@T!}F$S@lQ1{Q5{Q@SO2S@mQ60!'XU$!&1g$@!#4$V!{^$?UQ@<O1O2g045US@n!s5%6Q!~z/@>!~v'@[O2S@oeQ@WQ@oO1S@peQ@pg02PNS@q!sS$LQ1Fg02Q_S@rQ4SQ!#P9%S@!&nC$@Q31O2S@tQ1v!x;%!s-'9LO5S@uf4f3g02RgS@vQ@X!$v{'!t['LO2S@wQ32O3S@x!w?$W!s+&!u'%@w!t{/yO2S@zO2S@{O2f2Q@vQ@xQ@{Q7MQ1@Q@T!s~$0!#7#%|!#6q+>~!s:$O2S@}!#SW&!s%%Df!sU%!#oU$S@~!#6o$f2O6!#7^%@}Q@|!#7N%!sn%3O4SA0O6SA1Q@v!t{$zQ7R!s2'yQ7Rf0!#Xc&g02SBSA2Q1F!ui$wQ@uO4eO7g02TISA3!w/+!s?$g02UTSA!#O+&J!sD$!#5#?I!#5#7A5!sx%!+mL$f0fzQ3y!#N&1JQ?{QA5O3!+o}'!tF+K!tFEJ!tF96!tF'nQ2uf1f|!tF5K!tF$6O3!+oI'!tF+L!tF$c!sj'cQ2tf2p+01B!sm5LQ?{Q@cO3!+r|&g02VhSA7!sr&MQ2Ip+01`!uBEL!uB1SA8!uE'9Q?3!+@=$p+01!#;{0y!#;{7a!#;{9a!sw%:!#;{$A;!#;{HaO1QA:!#;{%A:!#;{3\O4SA<QA;!#;{+b!t7%=!#;{2!s>&>O2SA?!#;{PP!v4%@!#Gm5AA!#;{-AA!#;{2!|w'!&G^2a!'x[_3nQ4CQ@A!%9o&AB!#Fs'!#9k9!&'|N!#9w$2HO2O3SAC!'p{$AD!#:%/!swA!#Gu$AC!#:VQSAE!vN's!%,z$!yC%F!#7j+1Df1!ti$SAGf2O2SAHQ@F!#Cn$@QQAG!#:78SAIf0!xz,h!xz%JQ1Ff6O3!#9hS!t]+2I!s{,!%mG$2Q?z!t]&T!,W=$AKO2eO<!}s0M!~b$9O3!}['O4Q!}p+N!,Of$!}nE!'i@$AL!}q/MO2SAN!uV%OQ?3!+K5$!uk$!}t0z!}t8b!}t1A>!wH&P!}eIbO1!sZ$!}e%>!}e4]O4SAQQAP!}e,!+,R$AR!}e3!s>&SO2SAT!}eQQ!#7A8UO2SAV!}e0V!}e8!#RE<!|kmB!|k%WQ4DO3SAX!|kUWO!#~0L!|M/0!tK$SAY!$`~$AZQ1DQ@C!#Y{$A[!#~<'A[!#~<$AYO!#~1'Q!#~&'A\!|=XC!yM$d!s%~!s%~!s%[2!}E$!s$3SA]O1SA^O1SA_!sG7!s$~!s$?2SA`!#4r/CO2O2SAa!#4r2NQ?{QAOO3!,]E'@VQ@YQ!#Gc$!#hkIO!t@%b!#e\/A!~[$O2O1SAdQ1FQ@rQ@sQ!#H751v!&dW$AeO5SAff;f:Q!#H:7AdO2SAg!#H:$Ah!#H:/3WO2SAiO2SAjO2f0Q@vQAhQAj!#H#+@|Q!#Ga-!#GN'0O6Q!#G2$k!#F~%Ai!#G2+3WQ7RQ7RO4SAlO4SAmO4O4Q!#G4'AgQAfO4eO7Q!#G/$!ud%AfO4Q@v!u9,2^Q2^O3SAn!uM-F!#IV&]O2SAoO3SApQ!u<%qO2Q3W!u=$nQAq!#mE&^O2!s:$pQAi!#IT%AoQ1FQ4|Q1FO1O4QAl!tp$7RO4g02X!t5$2_Q1Mg02YHSArg02Z!%0Y$!,%p$!s1&1]O2!wc3O4Q1iQArO1O3SAsO3SAteSAuQAtg02[ZSAv!,D~%p+02R!uv$U!uv%QAsf1!''3%Q3yO<!,ER+!z;&R!z;$UO3O3g02\jSAwQ1C!ss'SQ?{!z7BR!#Fr2x!#8v&yp+01QO6!,Bn+!tB&!s|$Ay!tB&^9SAz!#=H%T!,Kd&!#=JDS!t<%!&D1,SA|!tI'}Q?3!+ab$p+01ZO;!,Ll$!tN&T!tN$}O3!,Lz,!tQ+U!,R5$!tOE!&|z$A~!tO-B0O2SB!~]$SB2Q?3!+c8$p+01_!tR2UQ?{QB2O3!,SL'!s>%V!w8EU!w82B3O2SB4!~I$3Q1!#>u$>f!tZ$5!{L$>f0!t,&W!t,EV!s{%6!#3P/B!,kA$3!$rE-33!%Fd/6G!$4G%6GO2O3SB8O2SB9O2SB!&}v$!#wi$>O1SB;Q3wQB;g027fSB<Q1Cf2!$rM-SB=!{w$>Q?R!s@$?_!sC'!$o6%!$n`-!u@$!u1%2SB>O4!u%%?!&o&$v!tB&@!%,f/0!t--!$5F/A!#{u$BAO1SBBg02:gSBCQB!sj$DO3SBEO2SBF!$sX'BG!$sX232QB9!tR%HQBGQ!$%{'6GO3SBI!#6O+!$Dw/HQ2SO1SBJO1SBK!y[%LO2SBM!s{&6GO2SBNO3SBO!$~d%B!+fU$sQ!vq'Q!vl%3!$tR/SBP!ue,!sA$!vnIWO2SBQO4SBR!uE%S!vq$!vi=3QBBQBCQBQO1SBTO3SBUO2SBV!$ua/WQBDQ4W!u,8!vc%BMO2SBW!u8,!t10Wf0!tV8SBXQBVO3i2n1l!t>$nQ4^Q3wQ3xQ!%2D$!t>'f!u'1WQ!t{%Y!uT7!u4+Zg01DgSBZ!u3$!yR&BBO2SB[!s3&!vP$\QBD!s%$Z!|8$WQ1>!%Q^%B]!sN$O1!s,'BBQBW!}g$:QB]!sL'^!sE&O2SB_Q!&u_$BWQ!zM$;lSB`QBAQB!+QQ,5Tp+01FO4SBa!#KT5m!#VJ9m!y{%b!#Kc$Bc!#KcHmO1QBb!#;S%Bb!#Kc3hO4SBdQBc!#Kc+n!t7%e!#Kc2!s>&fO2SBg!$J:T!#tFE?!';I,[O1SBh!#4K$iQ4C!#Jk2BL!sB%j!#J]'!$I8C!~#'@CQBhO2SBk!#J9$!}o%lO3!#If2Bm!s/$!$HjB3O4O8Q3B!|;%O2O!&4h$>QBE!z$'Q!#4<$n!%2P%>QBUQ1>!{K&!{C$!#8Q$o!{P,4!}U&!~?+XO2SBp!$1o$!%#Q'3B!}G$VO2QBYf0!#go%e!t$/QBnO2QBFO3e!}p&!t`$!#3w,qg02=<SBr!sC%!$2c1U!$2c1T!$5/@SO2O1SB!-/64!#:[3X!|C%t!#:[0uO1Q9V!$3S&O3SBvQA_Q1b!#5['BWfF!$<}5bO2SBwO2SBx!#:^&!$3I%!sh$O2QBw!$6'+!uu'2SBy!}6&!t-'@0Q1bO1SBzO3eSB{!~3'!~]$B`QBM!~1$!}s$!|J%BeQ!{ysBjQ4CQBi!{ERBlQBk!{06|!{0L<O6QB?g02@gSB}QB>O1O6QBN!ys/!x?'?p!#<''~!$?h%B9O2SC!%;G%!#9$11QB~!z6-C1!{T,!sA$!#;/HUO2SC2!#>w%C3!#;+A!#7]$CQC2!|H%SC4!%'h%!tk5:!tk/5!sj0:Q!t8;!sv%!$Ku4B!'jx$C6!$C/+B8O3SC7!v:'g02B8SC8!tL%C!+0%'QC3O5SC9Q!ty/!s5$QB;!%,c@!~60C:!$]Z5BM!w&,!},%p+01H!%,F%!{;f!#y[U!$[<$!#7q,!#8zDBj!&k%'!$ZeU?@QBl!#[;'Bl!#40+Q!$ZK-!|N,C;!|NH!$ZD@!wV$!y'%<!$ZD2[!$NZ<!s+$!%#u&p+02?O2SC=!$st02FO2SC>!$w0$C?!$QuSYO1O2SC!+cE-CAO2SCB!$Qx0BQO2SCC!%LRB!te+=O2SCD!$QM$CE!s>,EO2SCF!%\Y$CG!s>,HO2SCH!su<S!%&}&CIQ6dQ?e!$R:G!se+>O2SC!+=~%CK!%\f'CL!%'$;!sa+;O2SC!%Ob%CN!$Rk9CC!$s\$CO!s_,GO2SCP!wT?C@O!$y432@O2SCQQ>]O4SC!w3$O4SCS!$MP$!$[Q'f3!$_QP!%'L6!#L@+|O1O1SC!$g'$CUO1SCVO1!s$?SCW!$_;%CWO2O3SCXQ?LQ6?!$_45C!&A^0!%+1'2z!s<$B8O4SCY!$^Z%!u`&!zm&!$qp,!$^R+SCZO2SC[!v&'QB!'RM,SC\Q!$]v-CXO2SC]O!$]v0?QO2QC]O3dSC^!$]v/CX!$]v'C!'rA$!$]v3!tz$O4O2SC!'rO&}Q70!sa%C`!sa$aQ!$]q/f3!#85-BS!#D5%!$]ES]QC!$ZM%CP!$]EXZ!~A%!#ba,SCcO2SCd!~N2pO2SCe!~N:CKQC>!$]>02IO2SCf!t\8p+02!&i\&SCgQ7?Q!|Y%!}xD!#5E%SCh!%5jC!t8+<O2SC!'q{%C!&r-:Ce!$]U$!#3z9!}X'b!}X6AO2SCk!#42'O4SCl!$]e,?Q!$]e$Cm!$]e?C\O2SCn!%'^$CnO1O;Q!$Y41<QC6QBR!$Y4%!|$&!s}/!$Y4-C6!#>C,!$\<%C!%H`&BNO2SCoQBW!s@3!#CS$!+&n%CoQC7!#CV%!+%v$!$\@/BN!#X]&D!#Xw%2O2SCp!#e5%CpQBNQBI!$\0$f0O6SCqQ7RO7!#VO%1!%M+0W!%Pf%Q4W!%'X2\!~i$!vt%!~G-!#M4%f0O3SCr!%'#3nQ?w!#WG%!#L80V!#L81U!#L8@TO2O1SC!#L8,CB!#Kc2CtfG!$\p$!$\e4CtO1O1!$N8%O2Q?yQ1Cf4!#]X+BhO2SCuO1SCv!,H6-2XO2SCwO1SCxfIQ7RQ?}!sa%!uG2W!uG2V!uG8C!u=$y!s7-d!u=4z!#Mz%@0QCxO1fHQ!#M\3!sJ$!#M\1BzO2SC{!$\\/f4QCvQ@3!so$O3O2Q@4Q1Cf5!u43X!u42W!u48B!$\s,!#PZ<[!#e>1C|O2SC}!u^4~!#PZ&!w4-YO2SD0O1SD1fI!un6~!un/C{!$\o0f5QBBQ@3QD1!$\l%Q@7!sZ%QD1!$\g:!tL-ZO2SD!$\M+D3O!$\M&D!+tL+3!#\,2K!$$X622!#\&82!#k0$D4!#\&$D5!#\&G!st$D!u5'D4!#\&3mO4SD6QD5!#\&'23!t7%7!#\&1!s>'8O2SD9!$$g6!v/-_!$3-'D:!$$G-D:O1SD;O!$\>h!$[7P!#T6'!$ZvO!$ZZ-@E!~M%D<!$QW6Q!$Z/'D=!s/$!$Z/NCuO2SD>!y93L!y983!y91D8!y&&?!y&I3O1!sZ$!y&%8!y&4nO4SD@QD?!y&,4!xj%A!y&34!xT'B!y#B`!y#,C!y#0CO1SDD!$Yvr!$X[PBi!'@2$DE!$X[hDF!u83!$X5'D<!#57,DG!$X:LDHf0Q!$WT0p+01W!$WW[Cu!tX/I!$W\$DJ!$W\5Bh!#?8$u!$W\+BhO3O4SDKQ!$WW'CuQBMO3SDLO1SDM!$WW%!{62O!{686!#5I9!/=F$DN!{E&O!{EI6O1QD!$u8&DN!{E321O4SDPQDO!{E,7!t7%Q!{E3!s>&RO2SDS!{HBc!#{R%D!vf$U!{K0!#y8$!$VQ=!$V'O!$Su+Q!$SpY!$Se$!#5g+!$Se\DV!uA4!$S7/D<O!$S7JDW!$S7$DI!$S7$DXQ!$S+3Z!{UV!$7''CuQD;!$^]0!#6u$YO2SDZeQ@WQDZO1SD[eQD[Q@q!sY$D!$1?%4SQ!#nr%SD\!s4&1G!#TY%!-~C&SD]O2SD^!$Rx8D_f4f3Q@vQDL!$1_/!t6$O2SD`!}0&!sm%aO3SDb!$R~5D`!u<%!u1%!vL$dO2SDe!$R~&DbQDe!$1}%DIQ1DQBM!~N/f!~@,BL!#l'/Dg!$S04!s_-h!xg$gSDi!~P%!$S8,DgQDf!#3&%!s{-3O4SDjO6SD!$31&Dd!$31+Dc!$S=/!$3&%CuQD`QD_!$3&'!wO+D_!$PF&f=QCu!}<3a!}<'l!sS%!$Rf'I!$PW0f=QCvQDl!$Rc2f>!s{6b!s{'m!s{'!$RC%!s{3>!s{$m!$R@2f?!u6$T!sd'!$R=$!sd4?!sd$T!$R7+!$G@$f@!$GR$2:!ti6d!ti'n!w6'!,k'%I!#6y2T!#6y7;!#6y9!/9p$Do!#6y%p!#6yH;O1QDo!#6y&o!#6y36O4SDqQDp!#6y+!/:z$Dr!#6y2!s>&sO2SDt!#6yAh!#?C+u!#6v/uO!$QLj!$Pwa!$PS$!#rh,!sS?!#?m$!$PSTDv!uU&!$PF'AHQD<!#5C$DG!$P2<Dw!$P2,2BO1O1!$P/n!/@\%DxO2QCu!t]&I!$P2$Dy!$P20f@!{k$n!$P/&2:!{m+A!$P+%!{k5e!{k'z!{k+!,sr$!{k4U!{k8<!#Gv1!'aP%D{!{\I<O1!sZ$!{\%s!{\47O4QD{!{Y,=O!${&4!/Cc%2!{PBi!u`'|O2SD}!{S0}O!$O:~!$O:$!$Nn$!{-Q!$NnTAZQBk!#r9+k!#r9,!$NS8D~!zaTA`!zJ0!$Ib$E0!zJ0A!zJ$z!$I_,DKQDM!#>W%!#Uc:gO!#U`+E1!#>{%D\Q!#>S5AeO5SE2!$I4&!#>S4E1O2SE3QDaO3SE4Q!$Hv+!s3$!#=w+DfQ!#=O-!#=4'0O6QDjO6SE5Q!$HT/CuQE3QE2!#<P-!t|%E2O4QAuQAtQ!$F#'fEQCuQD|!sF%!$E|%!#:_$!$Ey0fE!vR$|O3O3Q!$Eq'fF!#\=%!vF/j!{2&E6fI!$EK1!sV%E!,[|$AzQ1CfG!$E@'!~^5k!sp'!%zz'!-#^%I!$CK,fG!sz$7!$Dt4fH!$Dq%!t$5l!t$'8!t$+!-$b$!t$0H!t$$8!$DJ/fI!ui6m!y1&3Q1>Q!$Cr/fJ!sU6nO2SE!,Fi$!%|]433!#k3<!#k~9P!#k~&E:!s;,WO2SE;!#j61^O2SE<!#z$$E=!#nXR3!#<{$E>!#E/-!%Lt9oO2SE?O2SE@!#z/K!&E-&SE!&pi+2]O2SE!'<b$SEC!s>,`O2SED!sr<!,H+&SEEQ9~!sG6R!sG+FO!#zGOVO2SE!%|_%EH!#zG'EI!#o]2CI!#o?9E@Q!,B#+p!#_=$SEJ!wR?E>!#oL5XO2SEK!tq6Q!uR+L!#og'EM!#kq1f1!#z>G!%ZT4!s55!s;-!,O%$SE!$[i,SEO!s3,!s$9SEP!#zJ%EPO2O3SEQ!'=&/!&#:-!st$!&b^8!tD$!&WR2!/IU$SERQ!&W+$E!+p6$ESO4SET!#zr%!v<&!'=9-E?!'Ur$E!//X'R!ul7!s++!#P>$9!uY=!yO$WQ2?!&W:1EX!wY5!%n_1EQO2SEY!#{i1C[O2QEYO3dSEZ!#{i/EQ!#{i'E[!#{i8!uq$O4O2SE\!#{i-!sa$E\!sa$]!'UOD!s+/ELQEK!zb%EJ!#{BW32!#3h$^!#3hD30O2SE!|H$`!#3h9EHQE<!#{I1aO2SEa!tc8p!#8g$!t;%:C!}v&!~wD!#6c%SEb!#{F:Cg!~g;`!~g%!#4v9!~Z'^!~Z6YO2SEcQ!#4k&!&[A2f2!%qs3D!{D3!'Y,,C[!&[I+ESO3O3SEd!sB,7EO3SEe!&[O1EXQ:|QEUQCZQEVQ2>!&[O%ES!#GZ%!{X%f!#ps&>O2SEg!&[Z&EUQ!&[Z-!td&_!}&$!'A3>32O2SEh!sN,!#z6037!zfECg!vf,[O2SEi!v{2bO2SE!,L>%Ek!{'T5!{'%l!{'F3O2SEmO2SEn!#;mBEc!y~&oQEa!#;V%p!u&,dO2SE!'An;2!,[I'ErQ;sQEH!#;;PZO2SE!'Ag%E!'Ag'SEu!{R3Eb!{R;n!$6>$Ev!s|,cO2SEw!v{?El!{b6\O2SExQEA!{b/Q!&\i&!#6a7y!|#+5!$#z0!'Am=3!x4$z!#8T%{!&Zs%S!#I?&]Q;4O3SE|dSE}QE|!&Q&%;4!#Pf%!'@t-!sy+4O2SE~O2SF0f0O2SF1!&\O1]!'A[6EmO!'p8$SF2!&\J-F0!t:/f0!sJ&3!sz-SF4f!zS$4!&\H$34!&\H$34!#SJ2!&\K72K!#\79!$^V$F5!#SY$F6!#SYHKO1QF5!~o&F5!#SY3FO4SF7QF6!#S\+!&]\$F8!#S_2!s>&9O2SF:!&\K?3;!{g&!#Pd$!s+$!&\KFF;!'>q034!v~&<!wJ%<BQ!'<[%36!-n9%SF!'>P%!s;'O3SF>Q!'<V33;!#4TD!{v+!#<B%SF?QEJ!{q2fO2SF@!#<ZX9O1O2SFA!#g,,FB!#4X;7O2SFCO2SFD!#4XC!';f%F!$DC,eO2SFF!#<{1hO2!u%8!#5p%!sl&GQ:BQE!'=1HE<!u3%!$9@B!#8A%SFH!#4]9FD!#Hr1gO2SFI!w$?FA!v[,EDQEo!#4M/EW!#41'9!#41/!#{U]!#{J@kQ4CQ4<!#Zr&!'<fX!s=:4>Q<YO7!'<g0<Z!+:FI!'<I&FJ!ut-s!'<I%]O!%Ul${Q93f2O2Q!'<3-!#|B:SFK!'<0%|p+038Q1~O2!s0$f!+-{$!';yWE{!':C$!#8-:F1!';y1!#7d-F2!';y-!#7Q-F3!s]-SFL!#7G&!#3w,F<!sc%<bQ<cQF=Q1wQF>O1g046aSF!-ji%QFB!~3/!-Xz'39Q1!}#$!-=i-FOO1SFPO2SFQO3SFR!sj61DQ1D!~},!#5F%S!#3$-TO2SFUO3Q3!#sQ'!#84%1@f!'<\$E!s9-Q1@g047LQ<>!&E$%!'<z&FVQFBQF!&y+&FBO2QFQQFUQ5O!t$'!s%/D!t/0!s19D!sS&!sy$g047j!tQ+8MQ1D!/18%!$C/&!'Mb&FW!uv%!u|&!sd$!s2%O2SFXQFPQFTg0491SFY!#;,&!s%$2!-?~$!t\9?!$8m'!%Yw$!uo'ZQFOQFTQ!-A'6Q!-@~0Q5QQFNQFS!sSJ!xk%!x/,!tO'!#8>,[!-@z%5SOB!$[v2Q5DOBO<OBO<!#>]2g!#>]7N!#>]9!%<_$F!+f$%F]!#>]HNO1QF!+f'&F\!#>]3IO4SF^QF]!#>]+O!t7%_!#>]2!s>&`O2SFa!&`'-3!%o/-!s6&!#sSS!#6v>5o!$o90!s/%!s+%nQ4<!+Ix%!%Yr,!#rbD!ta'!#gi&1Df0f!x<$!$OL-Fc!#}m%D!%me%]!%>513!#r}-f0!uw&A!&bJ&!#AX;!#k;;O4QF!+%9$@!#478:Q!-f34!sS$!-jtA3:!$Do039!$IF?38O!+pS,!0Ag'!+pJF!#en+3!%}N%S!$E'+!s$-!-iyh3RQ!-iyGfEO2SFdp+03J!-iT~!-iTm!#:m$p!+<,$!#EC3:O!$I;/!#;n$!xsC9!xs28!xs8FC!$JdE3<O!%G'3!y=Z:!y=~!y='QQ!-p8J!u^3!%?#$Fe!ua/SFfp+03I!y`~!y`of0f;Q@v!y+&;!#wL&SFgQ1!/v,@<!/qJ4SFhO2SFi!sa$P!sw&!#r,$SFj!s<-!#sE+SFk!s>$!/Z}';O3SFlQ1!/Y|-!s:$mQ!/VK';O2SFn!tY,;!$1d&SFo!s<0!$2`$SFp!s9,!$3p$SFqO2SFrO2SFsO2SFtO2SFuO2SFvO2SFwO2SFxO2SFyfCQ@vQFiQFxg02daSFz!v'+Fhp+02O!v_0I!#;Y$4!#=R/O!#=R%SF{fDp+02JO4!%BG$FjQFwf<!s1$kQFvf=!s1$lQFuf?!s1$mQFtf>!s1$nQFsfP!s1$oQFrfE!s1$pQFqfFfG!#Lr&!s$%SF|O4O4fOQ8Lp+02jp+02ip+02!u'$g!#7w+9O2SF}QF}Q<fp+01Xp+02bp+02ap+02`p+02!',x83!'EG$2p+02]p+02\p+02[p+02ZOEpB212V!#It3!#J$;n0112Z01!#cz$f0O1!sJ-ZODi2o4Heq!%+|$oi2p2m!sH%pi2q3ST!#<5$qi2r3ST!s@%ri2s3WM!s3%si2t3MU!s3%ti2u3dW!&O]$ui2v3dS!$%B$vi2w3dHd!s3$wi2x3FR!$%M$xi2y3FR!#=K$yi2z4GO!t7&zi2{4SHB!s4%{i2|4LAY!s4%|!s}'}4dHP!#=k$}i2~9diet_hul!uX%!$&_$wi305Hl_stpB2130i315Ha!s5'1i325Hn!s5'2i332CH!s2$3i343MI!tA$34i352HB!s2$5QBTg049VSF~p+02W!#EE2G!#EE61n!#EE0Bf!#E6$G0!%5HHnO1!sZ$!%5H$f!$R@3iO4SG1QG0!%5H+!0VZ$G2!#E61!s>%O2SG3!$|5T!'wRZ<5Q4@!'vPEG!'l0$!'vP&!,Ns2SG5!'97$^p!#{N$!sc$!#^VJ6!$fG2[QC\O4eODi363sfA!xN$6i373sf!|}$37!sc$oi382m0!s8$8!s8$q!s+$!/Jr$s!s+$!/Md$u!s+$v!s+$w!s+$x!s+$y!s+$!un%{!s+$|!sP-}!s+$~!s\,3!t:%!z;%!u[$!/LZ$34!s+$5!&m:4?W!u?$!sE$6O!&H,$<Q>NO2g030<SG6p+02<Q!&`G$!&^v$?9Q!&^M7G4Q!w-'Cp+027!w-c@Q>R!tm-!s+$7i393RD!uY%!,Ne$!#4~:!#X-6=V!#Vd$!'Fd;\!#X-1!'F=/]!#X--!'E}/^!s]/!uy$5Q!'BI-f!tE&!'B2'i!s7%!s4&j!'A;,!s:'h!'|7$G7!s7'l!t2&1!'|,$1USG8!'A`+G7!#eu$Q=nQ=o!#eW42=!#eWD=P!',8&!#a<'1hO2SG!+D5$SG!&nT,>G!#d^12!'\F%!#dX7>@Q;r!#qy$G;Q>>!#b47p!'Jp%G!#cY$SG!%Ma$:fW!#dd+I!'QL&SG>!#dN>>C!#qi'G?!&zt39!#d20!'z7-iO2SG@!tn8!#<k%=p!#c|+::Q=!'_#$GA!#d#'!'yz0<!#d&9!&/b0<WQ46!&/b3!#6KNE!#bt+!'x=O!#bo5zO3Q!'wb<!'w_4!,a\$!s0$!'w_,:f1fj!#bdI!#?hO!~o&7!sx@!srR!+>S2jQ!+^C1Q3xQ:nQ!+\v3GB!x[-!+\v-O4e!#6O':4O2QG6!#P9$!%q:-!$HU4f|!#\O5f!%-K$GC!#><%D!#><D!sn$GC!#>9%GC!#>9/fwO4QGD!#>3$f}O!/Zg2!/#_$2!#83?1mp!'sw$!vi$!#83Z1jQ:H!#835:3RD!#:l$:!,@W/cO3g04;=SGE!s;-p+01ZO4O6Q9@!%By+i3;3DI!tJ$3;i3<3dCC!s3$<!sF$~fAf9O6i3=4POSTpB013=i3>3WMc!s3$>!#dk$!'|R/!s/&!ys$ei3?3MU!sS%?!sSE@1E!sQ$@!sQ'1!sQ83=i3A2!/e0$3Ai3B2x!s>%!#Vo$EO7!sL%!s4$kO7!{%'!{3-!z4%6P!z4+!,J\0:!z45!&';6f!&'8$GF!z4&G!z4FaO1QGF!z4'F!z41\O4QGG!z4&b!z44b!z4GRp!/?U$!z4aOQ6q!z46C2R!s8%Ci3D2_H!w/$Di3E2H!wI%E!xT21!x%,i3F1a!sc$!#<i21GQ!/Cg$t!,v+0sfrfq!,fR$!/Ow1fhQ2{fgQ2~f~!#OY71E!#OY$!,\z2!/|U%!-hK7F!#4J/!yT$V!s+$W!s+$X!#k1&kQ1d!#]:$!/YP+F!/Oi3df1O!/YU/DQ!/OmQF!#^&0!/H8$!#^&3!#?E&!/N,&!#^42!#eY41IQ1df!$S+$!#e]/!#^@@!/OV$!s_$!s]/!sE8!/Oy:G!s>%!/Oy~1^Q!/Oy]\Q1dfG!v97p+01V!/Yi~!/Yi}J!|n&w!|n1vfuft!|n%s!/MY2Q2{fj!,4K%B!|q9H!|q9i!/MY$!|q8I!vB4V!s+$W!s+$Xf0!|l%!#t0%fO2SGH!|p&E!|p5!wf%!|q-C!|qSE!|q2D!|qAC!|qLH!yU,!|rV!uv&!|s<!v>,!|t8F!|t~!|t']!|t_[!v<=p+01U!|u~!|up!/Yo$G!zL$!zB'E!zB,SGI!/Y}4!/U}/GO!/Xa%!+PI$GJO!/U{,GO1QGI!|q$!sh2UQ!sP1H!xu&!#:e%!tO-KO!,o>3K!~k&x!~k1wfvfu!~k%t!~m3Q2{fk!~k&C!~k9I!~k9j!~m%!~k8J!x8/SGLf0!vE;JO3!uh$SGM!uk,K!uk/I!~X-2Q4O!sJ&L!%]G$J!sD'f0!wU<!sX,O!/]=,JO2!w/'!sG-!/^0F!sU&M!sv1K!sv4M!sv1!wt3P!wt&}!wt1|f{fz!wt%y!/'%2Q2{fp!wt&HQ7A!wZ3!xC&!wZ8!-gc/!wW9!u-&O!yw%N!uR,M!uR4P!uR23!%kM$?O!$iO$!'ai$GO!t4'!s>$t!|\$uO2!sI+3SGP!,as%Sp!,f>$rfLfTf7!'tc31S!,aq5R!#6B&!#3p%4Q!'p~3!}5&Q!'p|$GRO2SGSO!'tgA!/Fw$SGTO2SGU!'tg$GVQ1!,b@<U!'tgYGQO2SGWO2O2SGX!&$-'GY!&$-2GT!'t`&!sB&@QGT!#KV%!t`9!'t`H!tC+!'t`&GS!'t=/!sF+\SGZ!'t@+GQO1SG[!v1,4y!sQ,!'t@&G!'8V%!'s}'G[O2!sM$!'s}<GRO!'s}'GQO1O6SG\!uL,TQGU!uL,!'t$&GT!'t$'GT!'t$6GU!'t$+G]Q4~!vn+!'t$;1TQG]!v_Je!sk?V!skL!$Y:$GU!'_S$G^Q54QGU!'t$;1TQG^!#>r'56O5SG_!t^0!s5$Q4ieSG`!%mF?9!%u_+4SGa!,a?6>!#@++!$#S$!'sf6!~|&T!#7C$Rf4O5Q5F!s<,!'sp%!,am,UQ1rf:!,ak'U!,ak:W!,ak=V!'t:$!s[1!tC&XO1!s`-2!s`-!sG&WO1!,bR1X!,bR1X!'ty&Gb!#U]+!,bR1X!sR-!$<6,1XO1!'ty01O4QGb!t;%!tP&YO1!t@+!$B0&!s;$!$'\'!tM&c!tM8!sl-1@Q!%6[%ESGd!sp,O1Q!$?r%!$>N'dQ!$>H$Gdg04<lSGe!sR$!tL-!u=/YO1O2O<!u?4cQ3<QGHQ3=!$>T'3>O2SGf!#Y#,!/Y0-!yY1Q5D!/Y/-GgfEO4QGf!#Z>/n!#Z>6!&,[$Gh!#Z>%i!#Z>EnO1QG!,<R&Gh!#Z>0iO4QGi!#Z>%o!#Z>3o!#Z>0Kp+01^O!$>Z/1^O!$>Z+3YQ3[!%I7-!&mQ,!,eP/!/W?D!,e%b!$?3&5bO3SGjQ4=Q!/VJ4!/N&L!s+$!,alA!uo=s!{J%f!%ZA-GkQ5tO2SGlQ!/KdaGm!'{l<1b!'{l/R!/I7U3G2H!#yE$!v<$3GQ!,c<:!&-P$Gn!%->'Gn!~'/!'{u,di3H2H!#zI$H!s+,2d!%y:AGa!,cN9WQ2wp!-7>$!-A8Fp+01@!-Fl%!-@}7!-@]=SGo!#E>5!'P''!,brM7yQ6j!#v|1BO2SGp!$]D:6h!#ua%q!#?A%6O!#?z%rO2SGs!#w3&!su+EO2SGt!tP7IQ6V!ss&u!sV,AO2SGv!'MR1DO2SG!$hR&;Q!-yu,I!-b:&SGxO!$\kF6!$`7%G!-{I8!-`W+IQ7?!sQ&zO!$\n8!tn+@O2SG{!$\{01CO2SG|!tN3!vT%9D!#wu&6XQ8lO!$\s-!/+x0!'UJ-G}Q6w!,a1:V!#@U%9D!#@U%~!#@1,QGrQ!,a1c8lQ6X!u+%G|!#}5$H0!y:,GuQG{!xn4FO2SH1!sn0GyQGp!xP%!y0+;nQ7:Q!w0%SH2!x5E!zu%SH3!x59tQGq!sr%!x#7Gv!wr%G!$o>?!#3c1V!#QS$!x#+SQGxO4SH5!t6%6O4SH7!/<A5p!'/N$O!%s~0G}O2SH8!%s~$H8!'x^8G~Q!,`Y:!t98!'x^4G~Q9D!xw+!%s{$G!#lO+Q9C!$\-$H9O2SH:Q9D!sK6!#IB$!zr$!'x[%H:Q54Q9D!'x[-!sq&!%t[1H9Q9CQ4|Q9C!'x[7Q1rQ1!,`W3X!#4j8!z,2!,`W+H1Q!yK'H6!|V8W!#]{0012[Q7bQ!/8,4X!tFE;?!tF2SH;!tIGQ7gQ!/6I1!s_%!s2&!zi-7iQGwQ!yr%O4SH<!xZ%k!uI:Q7mQ7nQ7p!+hQSGxQ6!,=@$!{t$!#8D/Gy!ua,SH=Q6Y!v413!~f$W!u~%!s:%;p!}2/>O4SH?!~%C!#3Z$SH@!~%8G{QGu!su%A!v>-{QG!-r^8Q9E!}Y'!#3X%SH!/9o&HC!ve6!-RO-!'uY&!/3$>XQ!wTAQ84Q!//{1!xT;8<!xT/!s{$!/#r0!xQ/8CQ8DQ!/+t7!uN&!sb1!uN7!/+V$!/'W&8NQ!/%y4!xR'!w~/!w@/8<QGtQ!vq%SHD!u,8!tI+Q8SQ!-~N7H=Q8[QH>!}j&DO4SHE!sp%^!u;:SHFQ8aQ8bQ8dQ!-{q:H=Q8f!s~0!s{%g!v8<!vd-E!sRJHF!-{MUGzQ7:!|w&t!|w2H3!|w/G!-{;2H@!}R$WO4!}9,;t!|$/H!#;wD!,H]%HI!|t9vQGyO!#@u/8<Q!#=O1!#;f1GnO2SHJ!||+!~V'O4SHK!w?8Y!zQ7!-zc&!%9~>HG!yE$!u]&!t+'!,Op0!t'5!-z^%Q!-z='Q!-z8,!-h{:p+01C!-_D0!-_#3p!-x>-!-HB$p+01D!#IE'!#gf%!$2N$Q1r!y`$!-z2$YQHFQ!-z,:p!-aK;8;Q;1p!#JT0!ttB!tT'!t|0X!-z<$Q1rfQ!#<p%!-qx$!-z5'Yf0Q!-yq+Q!-yl$XfQO2Q8tQ!-yg$!#V|$GfQGgfBO4SHL!#V<2k!#V<6!,ee$HM!#V<$HN!#V<EkO1QHM!#V<%HM!#V<0fO4SHOQHN!#V?%l!t-%P!#VB/!+5[$2SHQ!$1]/!0l8$!-xc6SHR!#Q<4O2SHSO6Q92Q;3Q!uf%!tI%HPQ!t%8!$nZ3!-V5h4=Q!0gB'!sSBG!sS$!0j]'HTO!-V,?!0~U$!,P?$|Q1r!-yE$HUO2SHV!-V3&!vM7W!vM5QHV!-xo,!-x9?!vjG!-u56SHX!tF69:eQ!-tH'HS!-tHA!|t$Q2!|Z$!|U$RQHJ!~K?G!}X,!}>+!#s5%!~K0Yf0ORQ!-tM[!0Q'+I!tv+!/Bu&!$?B&!,I]$HYO2SHZ!#}r$p!-fS5Q2{f~!uT&V!#LH8\!|-%[O2SH\!#3K2!#3r%!-gB7]!#6q,!-mB5!-kK'9FO2O2SH]pB012!#dX$i!s+$!-sn3[!-sn2H]!vP,!-sn=!-Y',!vP+IQHZ!$%,$p!#Y~1+01A!->-%@!v:&W!v:9]!#O\$SH^!v73!xm&!v78^!v7A!-n5&Q1{Q9GQ9HO2!#zF4`!-sLJ!-@R,!uq+KQHZ!-s7$p!#9I1!#:}%p+01B!uq&Y!uq9!1Vp%SH_!-@v5!#]X+!uw8`!uwAa!s'$O!-qj0!s;+9!$'%'!s\1b!s'$!s\2!s;+!-q='b!vl7d!-sB7d!s'$O3SH`!s{0e!s'$!s{/!,B]$Ha!sM0f!s'$!sM/f!tH5h!-s?2h!s'$O3SHb!s_,iO2SHcQ4!-sB@Xp!-FY+!xY'UQHZ!-s,+!-sd-+01M!xY&L!xY&cQ:T!x<6!#3v-+01H!xB8!,mm-!-rh4lf0!#>r%k!&2^%!-qw3k!s'$Q!-q'+f6f2Q9PO9Q!-qO'!sJ4O5Q!-qJ3l!s'$!$912hO!$910gO!$916:]!'{40H!xr$c!-oq,Q!-ol6H!0HI$!-ol0!tQ$HdO4Q!-og,Q!-ob'!#AY'W!#pl3p+01AO!&xx8!0Qa$He!#A\%f!$jVHAO1QHe!#A_&e!#A_0{O4QHf!$jP+BO!'py5B!$L;5!#<m%!-m?5SHg!#<m5!-mB%!-m4?2!{G>]p!-}h&[!{G+ZQHZ!-jA+!-jc-+01R!{G&Q!{G&h!#4z8n!#;%$hO2SHi!{g6!|E3!-lw6o!#5&,!-lwD!u\U!-lw-!u\D!u<N!-Q31!u=5!-lw&np+01mQ1rfgfofR!$2&4nQ4ZQ;v!$1p/!$1L0Hi!$1+$HjQ1!+~m<0!$1+G!$0f,Hk!$0f2Hh!$0f&!sB&@QH!$E^$!tB;!$0f\GZQ!$/2-oQHi!$/24Hh!$/2'Hh!$/26Hi!$/2+HlQ4~!u:+!$/2<oQHl!$/2coQHj!$/2QHi!#m[$HmQ54!xC$!$/2:oQHm!$/20Hn!t^0HnQ!$/'A!}g8o!}g%o!$Ef,4SHp!$/H5Ho!$/HMo!#97$mfO!$/H-o!$/H520Q1rfU!+|\'0!+|\:2!+|\=1!$/H<23!$/HA22!$/H223!+}C13!$/H&Hq!$/H:23!sR-!$,1,!,M1$!$,/2Hq!$/H-24!$/H5!s;$!$/H1Hr!$/H=!sW$!$/<&!&PD$!$/<=QGe!sM$!t;-!u+/4!$/78Hr!#<^/`!#<^7J!#<^9J!#<^$!&2X%Ht!#<^HJO1QH!&2X&H!&2X31EO4QH!-m0,K!#<a6K!$-^429O!$-^/29!$-^V!-la~iQ1@Q!$-P$!-lH'SHu!su+!-iApQ!$,4>2=!$,4/m!,%zX!$,-4=9!$+q'=9!$+q:p!$+kRHp!,%t92!#>f9_p!#P;&]!#>f'\!-i;/!-i]-+01T!#>f%S!#>f%j!#6[720!#6[$vO2SHw!#?-5Rp+01Qp!#?8'!#?-62!&#A+!$,GL;Q!,vW&Q<L!$#%%x!#i~+<SQ!$+q+!,]22!$|6$W!,gu%!#he0>!-fZ$Q:<!,uz&Hy!#j1:<K!#ix7:@!,eH%!$|S/<G!t93!#ix$Hw!$|>'9Q;n!#im&z!#im%!-Yq/!vH,O7SH{Q!-eU;21!#<m&w!#<m%|!$'Jf!,}C-<IQ!-e+5<M!,h{+<P!v%,SH}!vd5!,{M1:SQ!,{<+<UO4SH~O4SI0!-aa5!{R$!$%A3H{O2SI1!$%A$I1!$%A8H|!$%A;!t98!$%A4H|QHw!$%A1H|!#E$,v!$%A$I2O2SI3QHw!sK6!#CQ%w!$%A+I3Q54QHw!$%A-!sq&!$%A1I2QHvQ4|QHv!$%AL!-'4:!xC2!-br/!w|'H~!zM82!#Iw5!#4?3!t@5!}_2!$%;+8[Q!||'HzO4SI!{j@Q:cQ!-_Z'!sQ'q!|=:Q:sQ:tQ!-\LF!v/2!tm1}O4SI5!v2'SI6!#OD32!&&'6:{Q:qQ!-Zd&;8Q!-V~323Q!ss%!-V~0!st,Q;=Q!-Tt1!tW%<VO4SI7!sb$!-LU/!tX/Q;HQ;IQ!-R1I!,v]1!uy0!s<&l!,j^+<o!}r,O4SI8!~G4!,q11y!,p~3!u363!ve4!-OQ?23Q!uzAQ;WQ!-M;'!sQ&!&-b-;1!-@D$I9!-AH6SI:!vx<cQ;dQ!-J{:!v+%!,vu&!y@1!uY5!&0E&I9Q;gQ!-J&2SI;QI:Q:|!sF$!-J,3;iQ;jO9SI<!-ac1!'`B13>!'`B%3>O2O3SI=O2SI>O2SI?!y2$!'FQ2!tz$f!1<@2>!'b<%3!'`8B;1O4SI@O2O2SIA!'H5@!v5%!'`%/]O1O2SIBO1SICQBCQ;1O1SIDO3SIEO2SI!'_|+I!'_|6I!+jB$IHQI!'_|,3>O3SI!'_|7HQB!3%S%SIJO2SIK!sp&3!vB$LO3SIM!%@X%I!%eD$!vP74!#U~1!uX-!sA$!v%G4QICQ!ua%NO2SIO!#VR/WQI!'_98!sa%!u{%IKO2SIP!tX<IP!'_?9Q!t<+!'_7F!ss'!t|&Q!sw@ZQ!'_5,!}s&CO2!s3,PO2QIDQI!'_5&B]!sB'O1!s0-ICQIPQ3BQB^!s<,O2!#ds%IPQICQB`QIBQI!#dv0]O4SIR!#OA5G!#OA9G!x}%S!#OA$IT!#OAHGO1QI!&:?&IS!#OA3BO4SIUQIT!#OD+H!t7%V!#OG2!s>&WO2SIX!#~c6!'^sn1JO1SIY!~|%Z!'^s5I!+{@$I[O!'VTP!'^s$IYO2SI\!%n>$!|q%]O!'Vi2p!#N82PSI^!#N54!'^s/IDO2SI_!'^v'IE!yi-!zX&`!'^y'INQ!'^y'!'^o,p+025!}-'!'^`3IOO2QIQ!%;p'dQ!'^`-I`O2QI!'^`+!tJ+!}4,Br!s>+!#n51o!#n51nO!%$@?m!%h$$!#n?+IaQA]!']v-IPf6!'454!sM$!'45'!']+'!|Z%B`QIK!|?$!|+$!z[%IVQ!z2sI[Q4CQIZ!yVRI]QI\!yAHb!yA:<O6QIAQB}!#9=%cO6QIL!x=/!#91&?p!#91'd!'@R%!#;k$!%QR%!#6q42QId!#6f9!sA$!#8@F2!z8,SIf!'\P7!sM&?!t9=?!t9<!sy%!'\S4I=O3SIgO3SIh!'\V+!s<%i!uf+C8!tM,!1K,'QIAO5SIjQ!t}/!s5$!'\TC!|#/SIk!'\T5IK!#ej2fa!#eg%!z`f!'\Q[!#5O,!#6XDI[!'\QaI]!#\3'I]!#\3,!'\Q7!{s7l!{s6!#\P@!wS$!#3\$m!#H825!#JP5!-8<1!#JP5!-7n-=5Q:L!-7I'!#JM2!-,P1;?!-,P3SIn!#Ia$!%V+/!-,T'!'WiE!'Wf=!&YW&3!//m'O1SI!2z%2Ip!s71!s;%q!&\G%Iq!#;f$r!'Wk;!sw$!sJ$sQ;XQI=O4SIt!#Ke&!uU%!#49%!-|M1HQ;BO1SIuO1SI!-AS+2SIw!v+'QI!0z:-IxQ!&Z}-IrO2SI!,r/%!-?2+^O2QIyO3dSIz!&Z}/Ir!&Z}'I{Q!&Z}7!u/$O4O2SI|O!&Z},!sa$I|!sa$}Q!,6[34!#3L0!#=#%!'WkR<S!-/0&Q<!-m]2<q!zI7!y}&7Q<N!#a>$:!-,s3>!0Gc%I~!#`6$fHO2SJ0!zH&!#aH:=N!#aH7;?!--8%!#aH/!-@d9!#e?8!$p8$J!%3\$!ub$;u!|O+!#SF%!#7|$;^!&Y8$J2!#]Z+!'V,5IxO2SJ3!#^j$J3!'V,8IhQI@!#^j%!zR&!s}/!'V,-Ih!#7t,!#^-%I!$%z&ILO2SJ4QIP!s@3!#<V$3!&h?$J4QIi!#<Y%!s9$!#^51L!#Nf&D!#O$%2O2SJ5!'2X%J5QILQI!'V,-J6!'V,$!,1c'!'RW30!#BR1o!#BR@n!#BR2J7f7!'Te:J!+5U$!'Te0!#6?$!#R?'IYO2SJ8O1SJ9Q1`!$o%$J:fn!'T['!sW%!u,21!u,1!u=/!u,-<J!t{2;!#DO%@0QJ:O1SJ<f8!#DO4!sM$!'Q^,!,1y35QJ9Q@3!sj&=!'TI+p!--h$!tz12!tz21!tz9k!tz2>!tz&J:f9!tr6>!tr1!,1C46QICQJ=O!'SP&!sw%J:!'SP6J=O2SJ?O1SJ@O2SJA!#EE%J!'o,+3SJB!#PQ/b!#xi$!-3d$=bQ!-3;+KQ!sq%C!#O&%!sz%D!#vx1!#@&B!'P|f!#H-'!'P|^!za%EO!'P|>!s+$!'%p5SJF!#?a4!v5'8O2SJG!vs0c!#|^7M!#TC0=c!#T4$JH!#T4HMO1!sZ$!xb$=c!#T43HO4QJH!#T1+NO!#|O5!&E:$JI!#|R'JCQ!xB4!#|90!'P?~1@QIZ!%'Y$JJ!'P?hJK!u83!'P?'J!,^0,SJL!'P?LJM!'P?3fp!'P<[J8!tU/N!'P<$JO!'P<5IY!#9G$8!'P<+IYO3O4SJP!'P<+J8QIKO3SJQO1SJR!'P<+!zN+f!zN8P!#[k9P!y:%!#[k%J!#[kIPO1QJ!#[k&J!#[k4KO4QJ!#[h,Q!z]7Q!#9a&!zZB!t[$!'OQ~!'OQ=!#4<+!'OQ\JU!uA4!'OQ/JEO!'OQJJV!'OQ$JN!'OQ$JW!'OQ0fs!'ON^J8!#8F%X!'OQ-J8!#@B$YeQ@WQJYO1SJZeQJZQ@q!sY%Q!'ON-IJO2SJ[!s4&!'ON$!+I[%J\O2SJ]Q!'OI7J^!'OI&JQ!$W[&@QJX!|2&!sb%_O3SJ`Q!'O>-JYO2SJaO2SJb!'O'&J`QJb!'82%JNQ1DQIK!}=/c!}/,IJ!s?,O2SJd!'8Z/!||$!'Nh,JdQJc!}V&!s`-!}[$eO6!'NY%Ja!'Ne+JY!'Ne6J8QJXQJ^O4eO7SJfQA3!vi,J^O4SJg!+x3+>!sB$=!sB%!'NW'n!+x04>QJ9!#>~$!+z?3?!sj1!'NF%p!sj5?!sj,!+yc2@!sj1!'NL%u!sj5@!sj,!'NO-p!,y^$Ip+01T!sr'!#Xp%!+y%'P!#4{/k!#4{$!-9#$>4Q!-8V'!#353!w{&!'Kh~!'Kh=!#aL,!sS?!#;>$!'KhTJ!$Hl$!'Kh0JE!}Z%JL!'Kh<Jif0Q@]!'K\f?:O2!~k$!#4/&IO2SJj!+tY4A!xl,!xY%!xn/B!'KS%!xl1!+sy'\!xl0l!#:i7V!#:i0>!&va%Jk!#:ZHVO1!sZ$B!sc%!#:Z3QO4QJk!#:Z+W!#:Z6!s;$SJl!#:]<Q1!'Jcy!z%Q!'JcWI\!#`K+\!#`K,!'Jc7!ye;SJm!yh<A`!y`0!'Jc$Jn!y`3B!y`,!'Jf%JPQJR!#9o2J[Q!#9L5AeO5SJo!'JB&!#9L$J`!'J%,!s3$!#8u+JcQ!#8M70O6QJeO6!'I~0!#7i%o!#7i%p!#7i0oO4SJq!'J+2p+02F!#6C,o!+i,,H!+i,8F!uy'SJr!'J8-p+02G!sB%p+01E!+hL5G!sa,s!'J,&p+02H!'J0'!};1!+gm'N!+fA1H!so,t!+gp6I!'I}%!su1!+g8'S!su2I!su,u!+g;1J!x_+!'I^2p+02K!sD'O3Q4Vf1!$M9%K!#`$$IfFf5fk!$Yo0f1!%dp1!sZ,O!%duC!s|$!-ZW-!&s]'A8!sz6!'&O$JvO2SJwO3SJx!sT6!$Op'!0lf/SJyO2SJz!&s<IFVQA8QA!'z%&A8O2QJwQJz!&rx_!&rC1FXQJvQJyQ!&r0MFZ!v&,!sa-!$Qa<L!v+-!$Qa-L!wd$<!&px+!#8b'w!#8b$!,7&$A=Q!,6Y,p!,68$Q!$Og-PO!$Og1!tY'!&n{hGjO3SJ{O!&nhLSJ|Q!xO-Q!&nR+f!y#0}O2SJ~O!&nP/SK0!&nS&2T!&nS_JxQ!%l{1ALO2SK1!$64%>qO2SK2O2SK3Q!$bk9f4!$bhFSK!'/P/!$6&%!|n+!tD$5O!,Ij$K6!$5,'K7!$5,2ALQK!%Iy$K7Q5H!~A,3!#hM4!zD&!-j>$K8O2SK9O2SK!+WK,!%l_&Xf0!uE'!$F$,!#i@0!2<<$!wc,K;O2SK<!#xW,K=!$&R'BZQ1?!tl/K:O3!s3+ANO!1gj+!s-'!$2O$!s\$!#CJ$SK>!sX'O2SK?QK?QK:QA!'}4$:QK!+k-&K@QK?O2SKA!sk$!#hE&7QQK9QA!%1q&1:!&P:%7QO2SKB!#4w+!sL$!#B%'!#4T4M!#4T/KCO2SKD!sY%!#4WIK9QKD!#4FqK8QKC!#4FWMO1!sa-!#4F<M!uv-!#4F-M!#4F+QAM!w$,AMO2!#4W1x!#4W%QQAPQARQ!,9K,p!,9&$!#4W/Q!#4WqJ{Q4CQ5o!#4INK!,AD/QJ~QFc!#402F!#40'U!#40^O8O8QByO8!#<e8KO2SKG!#<h%SKH!2[@&4XQKH!|[-!}9,!$59$!-mT1K5!%{I$KI!-mG1!#4@=MO2SKJO2SKK!#4C$!1Lb&!-mr,K5O1SKM!#5p+4yQKL!%xX1K6!%xX1KMO2QK6!%xX>KIO!%xX'K5O1O6QK=!$1`6!$SR$K1O2!#5l%SKNQ4~!#5|'!$o}8f3QKN!#7ZD!v=6KG!#7J&O!$p=:f3QK3!t'F!sh%!#xH$K1Q>|O3SKPQ54QK1!#9r%!$p:1f3QK!#wO+56O5SKQQ!tX/!s5$!-mEC!#7Y0R!$ov5K!2Q49!$ov62N!#EO$Lfn!$ov,2N!$ov6OQ1rft!$ov'O!$ov:Q!$ov=P!$ov=R!$ovBQ!$ov3R!$ov1R!$ov&KS!$ov;R!sR-!#5m-!,52$!$mn1KS!$ov/S!$ov6S!#9V0T!tP&U!$oy>S!$oy-SO!$oyGS!t>-!u//!3{P$<SKV!u44U!#7t-p+01@O4SKW!#W75i!#jz9i!#?e$X!#WF$KY!#WFHiO1QKX!tt&KX!#WF3dO4SKZQKY!#WI+!-Vy$K[!#WL2j!$04%K\!#9q/X!#9q1!%qp$K]!$p6~!$p6:!$oa,!sH:!0ZK,!$:[V!1>S$!#;N,!#tTD5o!0\1+!1>8+O8SK^!0[noK_!w+=sQGlQ!2F?-5w!#Z2'5w!#Z2,!2F$/K`!%yB_Ka!$s4=\!$s4-p+01M!$s7jAx!uQ+Ax!uQ4!$s7ZKR!$s79Q!$6U;!s+%I~Q!&mi%QCi!'UP?p+!/;B$6IO4SKb!$6v<!s]5!'T+'KcQC!/}9%C!'tP3Cf!tV%!$76$cO2SKdQ=!t1$O4SKeQ!'b<I!2=;'Kf!$7T:!s[51!s[+g!t=%h!$7r/C!'jr?AbO2SKiO!'b926O2SK!0N4'IQ?!'eK%KkO4SKl!$8%,!$=q+!'b1+Q!-umC!'v/1!4<_0SK!4<n3SKn!$@N%KnO2O3SKo!-v->!sg$!sM$pQ>pQ>qO5SKq!$hp/!w\/!vQ/!s+&!-v-,KJO1SKrO!-uy%CDQ!uw01!$AA1HQ!$A1+SKsO2SKt!vA5O7SKu!$A3/KoO2SKv!$A31IwO2QKvO3dSKw!$A3/Ko!$A3'Kx!$A38!ui$O4O2SKy!$A3-!sa$Ky!sa$z!$wI0f5!#Cy&i!#Cy%!/1w-QK!$wFBKp!%{jCKkQK!&&0%CD!}o2Kc!}T=Kf!~G$!}9$=!{;8p+02JO2SK|!}F/dO2SK}Q!|,%O4SK~!}F9G=!}';K!-f^$L0!|h1!+$8?A!+{867O2SL1!~y$SL2!t^&L3!-uF/Iw!$A\$L4!$A\,6!$A\3KuO2SL5!$A\$L5!$yH8K{!$yH5KpQ7KQ!tD+!t6/!$yH4K{QAcQ!$As0K{!#LO3i!#Yo-O2QAcQ54QKiQ!-hk,!,Zk/!-t_6MQ!$xi4R!}h-!w~-!wQ/>iQCJQ!vm'!uJ$!}$-6!$xXD!#9`&!~qJ1!$BQ%2MO2SL6!~v6SL7!tU35!$OhGH!#5o,HQ!$P18!sY5!s;'8!/6H$L!2%`-L!+&g,SL!0Nc3!s$3SL;!#6f%L;O2O3SL<Q:dQ!/^''!#6c-L!0NE&4!/^'3!tD$!/^'<!u,'!/]{5L=!+,u%L!/_X$L>O4SL?!#7a%L!$us-!/R?'L6Q;1O3O1SL@!#7533Q!/]f,LAO2SLB!sK61HQIuO1SLC!sS,DO2SLE!$vl1LF!#7s6!#7p/L<O2SL!0O:2KtO2QLGO3dSL!0O:0L<!#7p'L!0O:9!ux$O4O2SL!0O:/!sa$LJ!sa$K!$x58!|E;!{<;NO2SLL!{<+!|h1!+&8,6!$xq;L!-by&Kt!+&,+L>O3O3SLM!sB,!#5=$N!+&,1LFQ:|QL@QKsQLAQLD!$y=%L!,sF&!x3%O!s4'!wl$P!+&,&L@Q!/^a7L!0D=$!/^aDP!0=z%!/^a8U!%7fDKbQ!/0A%QCQ!#En:!#;G%SLQ!#EdEL1!sS&RQC=!'sA1BO2SL!2OT;!#4Q$T!#;T-gO2QKfO!$V%=>?!#;N:G=O!$V%/!s+&!yY4QO2SLU!yY+k!tm8!#;n&{!#;n+?dQKcO!$V7-!+$[&LBQ!}@3!zG+!'sM0B!/^CAO!xN+SL!/^C%!0+8:!/]s7RO2SLWO2SLX!/]s%LY!+$J1!0+_-!sj/!v1$1r!s[%Z!+$O-LX!tD0<0O1SL[!/]l3R!/]l%R!/]l%RQ!#X7$!#Vf$K[Q!#V@+!#ho,!/[e,Y!y&&!#Ow9!'~@:L\!uF1!tJ%!u@'!/`5%!/[`4S!&c#$L^O1SL_!/[`4T!sF&`!'@Q,!sG&L!'Aq$SLa!s{,L`O1SLb!'AK-=mQL^!&j?%La!/[[-U!0=M&Lc!/[[/U!%rq$LdO1!#>E2Z!}47!s+-LRQ!,AO%QCF!~72CN!&,t,Le!~%3Cj!}I,DO2SLf!'A+$LgQ!,A-'EFQ6lQ>!2dl%SLh!}T9CE!}T;!,6d$SLi!}W<B>!}J&SLjQC!'BM8!}M&BtO2SL!2jz'C=Q>?O4SL!#@p'm!#Dk$!';-'f>!#@pA!#@F3!/6B'Ln!#>E4o!#?m&o!#>E$p!/6B/!/5w-!sd$2O3!#OO%4SL!#OO0!vg/!v:/!uy>Bu!un2!#4@,!/I@+!uh,!#>>2pO2SL!0se2LBO2QLr!/uM2Lp!/uM@L!#O&'Ls!#>8/pO1QLs!0%IJ!,L^-Cj!zk/t!zk,CG!,={+CIQ6\!,J\;!,J,1;!,@4&SLu!w$,CO!{D,>zQ!,Hy%!vj9?!#?43!/5;&Lk!#Q?$LvQBu!#KH%Lv!#KH2!zi$!#KH-BuQ8IQLk!#KH-!,_-/!/55%4Vf>!#i$%X!#m?$VfSfBfx!$3h1>!$3h8!1`G$!$3hEV!$3h7CA!sz6!-hE$LwO2SLxO3SLy!sT6!#kb'!&d|/SLzO2SL{!#~7LCAQCA!#B&%CAO2QLxQL{!#~HqLwQLz!#~HWYO1!sa-!#mP<Y!v+-!#mP-!&f\%!$3h4!$<=$4!s3$1QG0QG2Q!'][+Kp+02]!#kG1]O!#~:2J|Q!$1b,a!$1b_Ly!$1b+C!1TS$SL|Q!$1L:A!&w<YD0!#xp$!$19'L}!$192Cc!%mN&L}Q?rQ!,Lq+!+3\%!zK%c!sR&1]!{:$!#@X$C!0FQ&!u$5B!%mtH!u%62O2SL!3ur$M0!#AI&!$2{/!3^+5!yW&[!|[$M1O2SM!sg$!#{B/!$2{2!'8C+!$2{2!&1w$M4!|z-M5O2SM6!#zK,M7!$2~:AQM3!$2~'AQC}!$2~;!$2r'AO2SM8QM8QM3QC}Q3BQK@QM8O2!$2c2M2QC|Q!$2O-!s8$!$2O=[!#3;/M9O2SM:!sY%!#3>IM2QM:!#3,qM1QM9!#3,W[O!sa/!#3,<[!uv-!#3,-[!u~%;!$2R%C|QC|!#5k&|!$2R2p!'k^%!#yY320!#yY820!zC%<!#yY$M=!#yYG!st$M<!tU&M<!#yY3kO4QM=!+1z+1O!$Qy4!s;%SM>O!%j`0_!#521_!#523KEQ!$2d,c!$2dtD0!$2W&M?f!$/1&XQM?!|4-Q!$2W@D!#<B$SM@!$2WL[!#5V%2SMA!$2Q4D2O1SMBQ!$2Q-!sN+!$2Q&M0!$2Q1MBO2QM0!$2Q>M@!$2Q+D2O1O6QM7!$2Q-DQC!1BG$!$2f<Cd!%{e+MCQ4~!#7Q'!$2f9@QMC!#6qWCw!vB'D!$2f;@QL|!t'F!sh%!+^B%d!%f3$MEQ54QCd!%{z8f@QMEQ!$2f/MFQ!tX/!s5$!$2fC!yU/SMG!$2f5C!%gc+1!$2fC[!#DM$Yf{!$2f-[!$2f6\!&Ey%B!$2i'\!$2i:^!$2i=]!$2i=_!$2iB^!$2i3_!$2i1_!$2i&MH!$2i;_!sR-!#6/-!#36$!$0[1MH!$2i/`!$2i6`O!%{a3MI!$2f>`!$2f-`O!$2fG`!t;-!u+/!1F:$!%{a3MI!#8,2MO4SMJQGfQ!,FI$DQQ!,Ex,p+02e!#6?1e!#6?4_Q!$'0?i!$'02Z!$'0j!#@L4!-=[$M!$p,-ML!$'U'M!,@1,!$'Ua!|u$!$'U6^!#QK5!#P`/NQL!&jC%Cf!%uM$MM!#Qj,h!#dWE!,l`%SMNQCH!#dW1KO2SMO!sR&EHQ6TQCEO4O4SMPO4SMQ!$''AC!2w>%MR!#Yv:CK!su%S!#dODZO2SMT!#dO&K!&z`9M6!#y73CO2SMUQCjO4SM!1?W$MWO4SMX!#SW2B!#Z,'>KQ!/x:1!uc/!t}>6O!#;U%Y!tx-!tD%!#To%!/jq+!t>,O7SMZQ>TQ>UQ!/v72fB!#8W%M!3;p%M[!#86,QMYQ1!/v4bCjQM!1?N%K!&|0%M\!y^,MN!y^=MR!z9$!yM0LO2SM]!sG&EbQ6^!xV+^O4SM_!yMB!{:&SM`!yM<h!su%a!yME[!#jI$iO4Q!{1+!t8+!#=[/!~_4!%h9$M!-X^/!yt'Lf!{q$SMc!tX%dO4SMe!/tz5fC!$#m3M!{1$f!$#m$Mf!$#m8M[Q!/v2:!t68!$#m4M[Q!#N#+!#[K%M!2B-+QM!3:q%MgO2SMhQM6!sK6!#A{$M6O2SMi!%z:&MhQ54QM!3:t/!st&!%C'1Mg!t8$4!sq$!#Rn+2O2SMj!$~x%MjQMgQ?rQ!#P7+Q1]O3!%C@+!$%&1!s\$!#sk1_!}`-!yv-!y8/>iQMOQ!ww%!}B5C!$%&D^Q!#39%!}y7Q>nQ!/sM=!#7>-!z=;M4!%FD&M!#gk'!}/0M!1`c%M!1`c&!/cf+!#3R-Q>vQ>wQ!/qZI!~H/>z!t?'SMl!tB&!/e,%Md!tB5C!#b_;M6!#b_$MmQMk!ym'm!z:1!#<D+nO2SMo!sP:i!#c%/MoQ8I!z9&!#c%&!ss/!z>3n!z>6!su,SM!,yT&MpQMn!zC3!sO&!zH&!/r99!/qI=?3p+01LQ!/q9'!#Ae-HO4SMq!#Ro51!#Ro0M!-rV%Mr!#R`H1O1!sZ$!#R`$!-rV4lO4SMsQMr!#Rc+!,?7$Mt!#B{%D4O2SMu!#um5!/m+6SMv!#BB4!#A$&!/lf4_!zAB!|'<b!|'+w!|'9!zg-SMx!zj<Q?KQ!/ib'!sN&!-4h+Q?RfCQ?TQ?UQMwO1O3SMy!#==-zQ?YQ?ZQ?\!-0R1CQ?^!xc$!/f|,Mw!zs%y!%WpVCEQL!$Fc%MO!+veW2^!|n%{!vY+|!vY8!wR0`QK!'/d%L!&:n&F?Q6J!#<c%!&}hC!#?0&!#=Q9M!-:C:!#=N1\!#=N,]!ulBM{!#=96CF!#?]%!#8='!/fAAMzO2SM}Q?hQ1CfC!%Qp2ZO!%Qp0YO!%Qp6Bp!s=,!2Rp<J:Q!2Q{'M~O3SN0!%RJ'N1Q!/fa'MwfWQ?kQ?lQ!/cV&M}!%Z<69!sT%!#>o%!{='!/cQ0!/c8%!--E%!uV$N1fW!%WW:N!#yO$!-,>1DQ!/bb$M|O1SN2fY!-+v+D!vP3[!vP2ZO!%YE>2YO2O1Q!v$/3!v$&@0QN2O1fX!/_n4!sJ$!/_n,!-+b0D!-hz%N2O!-+b-E!tx3\!tx2[!tx8MT!tn24Q!/b04MK!||&O1SN5fY!u%64Q!/aq=fE!/an%N5O!-+$+!t9%N5O!/aiS`!x2%!ta&!|1$1SN!$kG%1@QN6!/ad$!#Ti<!t5He!t5-SN!%^&%SN8!#e4-N8O1SN9!#UJ1!/[20SN:p!#Tm?Q@!#Vx3N!#h#77!#<60DR!#<6$N!/:MH!se$DR!w2&DR!#<6222O4QN!/:J+!3Fj$!#gp28!|Q'!viOf!wx4SN<!vf0<O1SN=!vf3OQ@R!,}$7[!%L%VU!/#%%!/TT1@\!wD3Q!wD8:!wD2x!wD&>!wDI:O1!sZ$!wD%x!wD45O4SN?QN>!wG,!,m6$N!4&1%QDoO2SNA!wAQi!wA2SNBO2SNC!wD0CO!#]M2@iQ@kf0Q@l!,xn4^!/Lt^!|W$2Q@n!s0%!/Lo0!|X$!/Jr+NDeQ@WQNDO1SNEeQNE!/+,%N=Q1FQ!/L1$Q!/&p7N=O2SNF!/&p$NGQ!,x+4NF!t8/HO2SNIO2SNJ!%P#&NGQNJQ!/Je'NI!%Ng+NH!%Ng6?zQNF!/J`&!/&R%!tx'!,tT'M!-|2Dg!wy4KQ!/JN0Y!,u'1MQ?{QNK!%O22fN!t;Eh!t;4!/L]%!%O^'!t;3N!t;$L!%O[2fO!uf$BQ!/J=/!sd4O!sd$B!%OU2fP!+jv%>!u%Ej!u%4M!/J#'fY!~'3V!~'8?!#wJ9?!sw%N!~:&!-/4I?O1QN!-/4&N!-/44:O4QN!-/1,!2Q36!s;%SNP!#6[Rn!#6[5!%,G-QN!%,E4AEQ!/EJ/2F!tK%R!,tAo>!#8z%?zO2Q!/E?2fP!xx$M!%Oa&2>!xz+Q!/E9Jk!xx4S!/E''!xx5!&~[72@!xx1NP!xi&!%cdH!se$N!4Lj&!x'$!xi1;O4QN!%cd+2A!xi7!'#o$NU!xiSo!uv4VO2SNW!xl0W!xl5!/AU/SNX!xKB!/<L0fQ!x#$SO!/<I_mO!#CK6YQ1FQ!/;p>NYO2SNZ!#7~%[!%N_,!s3$QAkQ!/:f2NZ!/:f1!t4'!,q85U!sF$VQ!/86-!#4q$!,q81U!uz$VO!,q80!/3nD3!&g8$N\!#E/'!/jM$N^fY!,qV2!st$N^O!,qV+W!/7p=E>!sy$SN_O2SN`!s|%a!/7Y'fY!,p[-W!t%$a!,q]5X!/7P;E^!t/&bO2SN!/Lp$Nd!/76'!t/1X!t/$dO!,qd/Y!v=E3!y,+SNeO2SNf!y3$!,r&5Z!ssE!#_s$Ng!sv&hO2SN!03h$!/6q+!/6E'!&?&+!/5|NE~!-uv%Nj!&@J@f2!-uv%E~O1SNkO3SNlO2SNm!$<2'Nn!tb'HQNnQBIQ!/4@>!/4'W35O2SNoO4SNp!u,%q!u,B!/4'&NoO1SNrO3SNsO2SN!1&f0WQNkQ!&Sp'BXQ!sF+!/33L!t'%u!t\7!st+!&Rw,B[QB\QNkQNk!&Rc-!/2f4!/2K0Q!/2F-!#8l-bO4SNvQGfQ!,XB$F8Q!,Wq1!#6;$!/-&6SNw!#654!&N8/Nk!/-,,Nl!y#&!s>$3SN!$Zb&>QN!sG$!&N23!/,{336O2SNy!#UZ$O!&NA0NtO2QNu!&NA9NxO2QNmO3eQBqQ!/,a833!#V<032!#V<7EzO1SNz!#XG1!}?6!1?V$N!#`D'N|O1QM~!#Vu&O3SN}!/,R6!&/=3!sM$!&NZ4!/+`1!x5H!/'/5SN~!x5:<O6QNjQB}!}u$!/',0dQB~Q!/&g3!/&RPEm!#3M%O0!}FB!/&E&Em!xj%SO1O!&Ls1!/&03!s{;!sa%C6Q!/%a+Q!/%\5O0O5SO2Q!t8/!s5$!&L-:!/%FMf!$5|%!wyG!-~Z6S!#F&%!#kr7!-~<339!#ff<!s+$EH!,^n&QEq!,`WX7!{R$O!#uP'O5!#hpCFHQE!'g]%F@!t<8p!,iw$!$#+$O6Q:6QF?!#i3GEx!s[&7!#i6:!,^Y$!#i6;No!#i+&FF!v$BO4!#i+6E<!,nF%O4O4SO8!#n^1!-|H,CXQ!-z6'!sN&!-nK,Ns!#nt,O9QC^QC_Q!-xH@Nq!#6P%!#niREb!,cD'FF!xwY8!xw%:!xw+;!xwDO7!z5$!xw$!,cd8!#73$!xw'<Q:>!,ca'!xw9F!$fh;Et!xfAy!xf+@!uoBO:!xf8J!zb+O4SO=!x>%!-wK@O9O2SO>!$+w$O>!-wK;Np!#m-%!y='!-wK0!-u]>35!-u];3:!z8$=!z83!-uQM34!#<$13!#<$8hO1SO?!s7,!u,$!#;X/O@!-uG<O!%%%$!-uG3!-u4036O2O1SOA!-u1>35!u#24!u#9m!s=,PQO;!t|4B!-u-+OA!-u-8!sJ$!&G^:!-t{'OA!#o?/!&IQ236!t~25!t~9~!t~/!zh+FA!#J&$O!+h]$!u91D!-ta437!va%E!-t^6!sW$O!-t^COE!#o\,!t3%OEO!-t^C!,Y<$!#Rw%OF!#oD'OF!$'M+!#FB2g!#X07!&<}92!&<}$OG!#X?$O!&D\H!st$O!5oh&OG!#X?3KO4QO!&D\+2!&<}6!s;%SOIO!-MbA3=!#]j'OJ!sm/OJO1SOK!#X#1!-r20SO!#]X$!#X#<!-r&$!v`/h!v`8Q!v`1OI!vQ&M!vQIQO1!sZ$!vQ%I!vQ4LO4SONQOM!vT,R!v?%O!vW3!s>&PO2SOQ!vZB>!vZ,R!vZ0RO1SOS!vZ3FQ!-n}825!#l^UDJ!-NE%!&Db3p!$\b%!w+5T!zf:!/;,$OT!w;&U!w;ITO1QO!,mU%QOT!w;4OO4QOU!w8,U!zf7UO!#uD;!w/-A!#_d%OVO2SO!#_d/O!#_d4DVQDWf0Q!-jY528!-jYa!{x$!-hC+OXeQ@WQOXO1SOYeQOY!-Ru%OSQ1FQ!-i`>OSO2SOZ!-R3$O[!#pO5OZ!t8/\O2SO]O2SO^!#pO&O[QO^Q!-gw'O]!#pO+O\!-gw9OZ!-gw1!tx'O!-gw=3?!wG'_Q!-gwEO_O!-gwE3@!s{'`Q!-gwEO`O!-gw7OVQ!-gwEOVO!-gw:X!ti6B!ti'a!#8Z&!-gw-!|x-20!|x8Y!|x:!$y&$O!/cA%O!/cAH!st$O!/cA&O!/cA32TO4QO!/c>+2!0[E6!s;%SOd!|{DF!#5++!$Y4-QO!$Y24DvQ!-dd0!$[?$!#oIn!0g>$Of!-dd&!-dY8Oa!#oL'XO!-dYC3C!xM'g!xM+!-dY,!xM/1!xM8Z!#:M1d!x>&h!x>IZO1!sZ$!x>%d!x>4UO4QOh!x>,[!x>7[!#68GG!u`'iO2SOj!x>0j!x>5!-ax/SOk!wxB!-a`6OgO!-a`O3E!#Be-lQ1FQ!-aB>OlO2SOm!#65%n!#n^,!s3$Q!-`p5Om!-`p1!t4'O!-`p9OiQ!-`pHOiO!-`pC3H!wI'o!-`p9OoO!-`pG3I!sp'p!zu+!-`p:Op!-`pN3J!t$'q!t$+!-`p:OqO!-`pB3K!xA&!-`pH3L!sU'!-`m4!%gEB!#Tk32!4x/'Or!#U$+5O2SO!-H_$!s;,<O2SO!+Do$SOu!#V}DFe!#vM&!t0'v!#\a=!/Zi+3;O2SO!#\n$SOx!s>,>O2SOy!u@;3I!t6+z!2#d,!sG-!2%;'O{O!#]AF!s_+!%hP'O|!#Wc:O6!#VT$}!$G^C3MO2SO~!#Ws%SP0!t6,=O2SP!+Fx9Ff!#Wn&!sU+6O2SP2QEr!#W{'P3!#V%1!-_m,EQQ!-]#'!sN&!'L}-O~!-KQ$P4!-LR7P5!sy5O7QEZQE[Q!-ZiSrQP!uC&P1!yg%P6!#]fS!0P6$P7!y|2P8!#]f=|QOt!yo%P9!vg,?O2SP!xm=!+K/&SP;Q=Q!xY&!yTD!|N&SP<!yJ<<!w{%=!yJENO2SP!%E~'P?Q!{n:!vK,P7!#^B6!uJ+7O2SP@Q!{p'!%Wn3!-[$BO~!-[$$EdQ!-ZY3P5Q:|QP4!-ZY5EfQ!-ZC+P4Q!-ZC4P>!-ZCDPO2!-Z@;!%W2EO<!u~,9O2SPA!v;2@O2!#e9X!,2d$PB!zQ1Q!$rBDP@!yC&CQP!27A13BO!-L6<MO2SP!/jD%PEQG9QO|!#52P!1n6'PF!zf;P!zf$!zcEQO2SPG!zc&!t0,A!u6:!zj-B!zj@:O2QFG!zg/Q!-YiXO!yN&SPH!%S~$!-YQL!051$PIf0O2SPJ!-YNF!v%$1]O2SPK!%W}-PIQ!-Y,&!%Wa%3!%Wa%3R!#Gv2@!#Gv7!&1&9!4{o$SP!6?i%P!#[TIiO1QP!6?l&PL!#H,3dO4SPNQP!#[T,!&1&$P!#[T3!&1&&PP!#v,5!-Y&,Y!zz&!#Lb,!%YhFPQ!w+-!vN%!v~%R!-Y&3T!-Y&&P!-_9%!s;'O3SPT!-Y&5Y!#3>D!z}+!#:[-!zh0D!#3?ZW!vU%U!#g4$PV!#3BNOw!tT2CO2!#3I1FO2SPW!ta8p!}o'!+j'%PYQ<nQP!-zUHOt!tI%!&&uB!#6`%!#3MHUO2SPZ!#3M3E!#3MDU!#3M6OyQP!1Il0!-X{:QFJQ!-U@0V!-U@'Vf1p+02G!,qZ7d!s2-!s8+!,|8,PH!,z`$!#3u:PJ!,|81!#3V-PK!,|8-PIQ!-U%&RQ!{v-PR!sL%!-U%$PSQ1wQPTO1!%F{+PV!z3/!-Gk+!0+#+2SP!,T<,SP\O1SP!|n$^O3SP_!so6!{0$!{&,!wF,SP!1QG,SPaO2SPb!%GnLP!s%$!#4A%VO2QP^QPb!%H#qP]QPa!%H#QP\QPa!-SbJP[QP`!-SbMW!vh-!%7G,!~|%!$-+2Q5D!-SiC!#9A-C!#9A7l!#9A9!+cW$P!'6x%Pd!#9AHlO1QP!'6x&P!'6x32gO4SPeQPd!#9A+!0E4$Pf!#9A2m!#9A&g!%9W-3[!#Z1,!s6&O!&V8n!&A;%nQ8}O3SPh!-St5G!02`$SPiO3SPj!&VbNPk!tm'!#ZA&F!$v3$SPl!-Sd'J}!|H/mO2SPnO!&W/0Po!-Sf'_!%YU_P!5;;$@!~y9!2'C'O!-SkV!/q\13!/q\8!#8E'VO!$=',!-Sk<J:!sA4!#Xi,YO2O1SPp!-MW~+04!+Mx$!,cx>!-Sd$h!-Sd~!-Sdv2B!#@'5!,KY$3>!-S_J!/yS13!/yS8PZ!$%H7!tJ2ZO!$S]-!y+ZX!y+%q!-S]~+03oQ!-S]Z!$V;-p+03g!-SR~!-SRuFgQ!-PE/Q!-P@3mQ!-P@3m!-P@1!0V~&!-P=$hO4O4Q!-O803Hp+03!w2$Fp+03E!#3D+WO2!+'X$p!+VM%3@p+03?p+03>p+03=!wC<Y!#5$$!#Dh+p!-}l%3!#Ux$p+038!-OB/d!#Cp0!#D&8!-5dB!s-$oi3I2m!-Dm$I!s8$!-F5~!-F5FNrQF~p+035!$%[2!'Nj72!2`n1F!1\@%P!%4zILO1!sZ$B!sc%!#>p3GO4QP!%4w,M!#r:6M!#r:0!#>K,!-/3+3!~h$!2`SR!-/3239QO9!-/33!sU$o!s+$!6qw$!-KB~!-KBU_QMz!-KB0L~!-4[$2ZQ!%:@$!%8~$MtQ!%8d7!-K5,ap!/Lz$!t\$!ve[2^QMZ!ve9di3J3RD!uL%J!|5&!|y;!#N'6L!-K=%!&4-:LY!#N'1!&3_-LZ!#N'-!&3G-L[!s]/!v%$RQ!&1y,L!-Kw%!&1g'L_!s7%!s4&`!-K=4L!2k$$SPs!s7'b!&1j-G8!&1=+Ps!-K8%LcQLd!-K85ZQ24Q!&,U&E!#8z'>!#R>/<\Q!3=b6WO!-E%&W!-E%,W!+z[$H!#RPI!#5ROQKK!z>&!'T,0z!#3i61d!#Kj81!69_$Pt!#3x%u!#3xG!st$Pt!#Kj&t!%At3_O4QPu!#3x'1e!#3x5!s;%!#3xA2Tp!0Pf$!v^%!s+$!|9VQQKu!|9:!s2$!,,w$o!s2$!-XH~!-XH[5Q!'u8+!'ta,!':5$4QICQGRO!+@i-!uc3!+K_7!+Bp/3x!+Bb7Pv!t<'p!+H614e!-KU;22Q!+J>+!-K8/!+J>-!-K8$GWQG6Q1!+a:0[!{'8E!{':E!{'%w!{'&x!{'IEO1QPw!{''w!{'4@O4QPx!{',F!{'7F!{'<!,8Py3l!,8P,!,7{B!t{%1rO2QHU!4fz+!s+$!$^q0P!{#%!|XD2QH{!|X83:QHYQ!-LT&Q1rfKO4SPz!-LR0!|}%;!s+$!-LD/p!-JA'!-L5Cdp!-L-F!sL%!-L%C!s+$Ap!-KuP!zq8!#m}4f!#mz6f!#mw%{!zk&|!zkE!sn$P{!zh'{!zh0fdO4QP|!ze%fj!zb3!s8%O2Q!xOJ1WQG}!xO9Ci3K2J!yS$3K!vB$!/87$e!-K&<!sR$Fi3L3H1'!sY$Lp!-K]A!sY%Q4T!-IhA!-Ik%O1SP}!-Ip-H!-?~6!-Is$1SP~O3QGKO!-?sGH!#T101G!#Yr?!-=|&!#T;2!#[Y41!+6]$!-Ii$1SQ0O!-?zTQ0!sY/!sA4!-?p14tO!-?f~p!,8A$!-?f\!-&-$!-I_$1SQ!#^i3!-?m$X!-Id~!-Id}L!v9$wfy!-9%0xfwfv!-9%$u!-=y2Q2{fl!+lt%D!vX&4[O!-=e3!-T'%!-917K!v04!-IR6f!-IM$Q!|M'G!|M4fO3QGI!|AIG!|A2F!|AAE!|ALJ!~A&!|5R1f!|5<!up&!|50\!|5~!|5%_!|5_]!u{8p+01W!-Hp~!-HptI!-Hp'!-Hy/GQ!-GP+Q3O3SQ4!-H~AI!-E_%!6wp0Q!7]u'!-Ev-J!xY&!tB1HQ!-QY0!wv2M!}r&z!}r1yfxfw!}r%v!}t3Q2{fm!}r&EQ4a!}j3!-^q%!}j8L!wq/!-HN<L!um4M!uS8K!uS2!-HV'NO1!sO0L!w@/5!-HdDNO1!tQ0!s=-1QQ5!wE'!sg-GN!sU5O!sU$!tS+M!t|-!wO4!/B4$wp!,Nr$!wR/~f}f|!wR%!-&&%!-HM+!5JXA!wy'!wR8Q!wRE!u>&Q!v+9R!uU1PQ!-M%3!sO&!2a/$Q6!tD%!-M1EQ6O!-L2,QO!-I^+Q6O!-L{I!tJ&!$dv$Q7!sw/R!sw/7O!-L|=WQ24Q!-,g@!v\@!tS&!0zF$!tP-T!tP-!sL+!3X?%!t\-GOQ!-KQ'Zp!,R&$rfSf[f<!&Xr0!sG$!-KQ5Y!#8g&!#6Q%!,@_2!#733p!29K%2SQ8O2SQ9!&Rl$Q!#8=$!&?r5p+01\!,A#RQ;!&RW2Q8!&RW&!sB&@QQ!7Ww$!tB;!,A#k[QQ9!sp,!#`v$!t_$!,A#&Q8!,A#6Q9!&D@+Q<Q4~!u:+6!u'<[QQ<!u'Je!sk?:!skL!&2R$Q9!&2R$Q=Q54QQ9!,A#<[QQ=!t''!&D-$Q>!t^0Q>!,A#W!&OL$Q!8ef-4SQ@!&DG5Q!1@9+!#p}%!&DG9!|D&!&Vd$QA!{U$!-IQ&QA!&DH0!sR&\O1!-IO+!s:-!-Iv3]Q1rf@!-Iv']!-Iv:_!-Iv=^!-Iv=`!-IvB_O!,B;:!sG&aO1!sj04!sj1!t6,!&Eb21a!-Jg1a!&Eb&QB!#TY+!-Jg1a!sR-!$3;,!5MW$!&CZ-2O4QQBQ!-Jg-b!&Eb5!s;$!#vL'!tM&C!tM8!sl-!-J['!-zI$!&EbB1b!t;-!u+/bO1!&Eb2!u-$C!u-+!tC&!%Nn$QD!u6/!u9+c!u90!uC3E!uC9QD!tm$d!sj,O1SQF!uDC!t^,QQF!uoEc!tq-!uo/!86,$<!uq6EQ3<QQ2Q3=Q3!%Rr%Q!/#E-!-MD-!-M1%!-M:-QHfMO4QQGQ!5Jk$9_Q!5JK+Kp!,]U%!$6R,!5#P$!#b--!'RnF!-K^~iQ1@QPi!-KP~!-KPKQG!0P$-5tO2SQI!-KNbQJ!-KN=l!,E@/\!-KNVM2H!#_4$M!s+/Q!&M1'!5Y]$=Q1DQ9!+=j,!&Ld-!&L^%Gi3N2H5!s2$N!s+-!&N+$H!&LvAQ@!-KK9^!#H-%!,t?Ip!,ug0p!,ps5p!,t14!,siB!#Dt0!,si'!,E<MH3QGp!$K=$7u!$Op:7!$MK$SQK!,EJ,:6!$Mx8G{!sS&LQ7;!+cC%!$Lv&<QQGwQH!0>GHGv!so&M!-0U8t!to-:!sQ&!&2#:6Y!$NZ$8i!t43!$NP$H\!$N;&G|QH@!$N;/!-?H0!,wn,SQO!-JC=]!,Ew&\!#Ae%!'j1-!-JCgH@QG!'LP%8!'XH$SQQ!x,,QL!um$!wt&!'%Y0QM!x]$W!x6/<qQGtQ!va%SQR!wfE!yN%SQ!3p38H1QQ!&Mx$QT!wX67;!wX%:!$S&9H^!wX+!yH%SQ!62v$QVO4SQW!-It9^!%FO3QOO2SQX!%FO$QX!&LH8QPQ!,GY:!t98!&LH4QPQH\!xP+!&Db$Q!$>d,H[!$[@$QYO2SQZQH\!sK6!#J'$!zK$!&LE%QZQ54QH\!,GY/[!&LE6QYQH[Q4|QH[!-ItM_!#3%8!y^2!,GY+:>Q!y1'QV!|/8^!#_#00!-It;_!tFE!$\9+!tF&SQ[!tIG!-It5!s_%!s2&!zO-7iQ:2Q!yr%O4SQ!6<N$!-EF0!uI-!-It\HIQG!$^6%:!$_Z2QM!ua,SQ]!0YX,!sE%S!~?$W!}~/=7!|p/^O4SQ!&WjB!#33%SQ!&Wj86YQQL!su%!&QX,7{!#883!$]]2!#NZ/^!#YA$SQb!}v+!#3[$SQ!&RD%SQd!w&6_!yM-!&Nv&!-J9>_Q!wqA!-J95!xq;8<!xq/!s{$!-H20!xn/!-J9=!uN&!sb1!uN7!-J9E!6{:&!xC/!w]/8<Q:6Q!vq%SQe!u,8!tI+!-J9;Q]Q8[QQ!&Kl%QeO4SQf!sp%^!u;:SQg!-J9DQ]Q8f!s~0!s{%g!v8<!vd-f!sRJQg!-J9UQNQG!$g%%:6!}<3!,TX,SQ!6FN3Q`!}o$WO4!}V,=N!|E/i!#;zDw!$hM<7;QQMO!#@N/8<!#=O2!#;f+_!|n'!~e+O4SQj!w18`!zC7!-J'FQh!y7$!uO&!t+'!,~&0!t'5!-J'[!5kK&A!#G$%XQQb!->a>!5l21!#G}6!-I:%!->p/_!-J=$`QQg!-J=?!t,/!tq,!-J='!#IF<!u=F!ti,!uH0_!-JR+!/hP&!-JR1`!-JR6_fX!-JR1Q2QQGQQHfGO4SQkQQG!$0;/r!$0;6r!#V?$l!$0;$Qm!$0;ErO1QQl!#Un%Ql!$0;0mO4SQnQQm!$0>%s!t-%o!$0A/!s;$O2SQpQ!-J'9Qq!-J''!u?%!sz%QoQQpQ!-G8a!sw6!-FiCQq!-FiEK!->73!-=r4!xg/!-?@-!ym:!->F+!{40`!-F~`Rp!,o#+!u3'OQ!-Fe-!#R&%!#Q}'!uP&F!uP&]!#>G8!8jl8p!|<6!-;H7!8j{-3Q1{Q!->u1d!s'$O!->N,dO2!s$%SQr!|'$!-F{?b!-F{2QrQ!-F{F!-3&$p!vR$!vM'P!-F{/!-=w2!vM&G!vM&^!vM9d!vM<!xy3!vM8e!vM3!-B[0!-BC'Ha!#tF4g!-F|J!5|C8!-F|-!5|Co!uX1g!uXA!-Cp&!yA$!-Cs,h!y&%!sW5i!s'$O!-F`0!s;+Hc!vF5k!-FV7!-A|$!sn2!-Al$!z\/l!tT+!sJ'm!s'$!sJ/m!tB5o!-FP2o!s'$!s\-20O!5Ev$!-;K=!,{c8!-FJ-!,{cC!,{CN!x#0!,nb/!-FJ323!-FJC22!$G1$!-FJ>!sJ5!-FJ523p!,W;&Ia!uL$!-E`BI!5S^$!-E`/!sg'!-E`:!#<g'\!#i:$!$Ml1H!#<g0IW!#<[%s!$M]HHO1!sZ$B!sc%!$M]3CO4QQs!$M]+IO!$M]5!3Z_$2Q!-E,\!#3'=!#mr$p+01b!z&+a!-E,/!-Bl%!$#m+!z&%X!z&&o!#5w72!0rd$QtO2SQu!zJ6!{$3!-E,52!'~C4!-E,?!u\T!-E,-!u\D!u<N!-+}1!+$Z6!4Ep$5p!,D1$rfnfvfW!$'^3!,Bw$J1!$'L=Qu!$'+%vQ!$'+<27!$'+Sw!$'+3t!$'+'w!$'+&t!{f&!tB9!$'+j26QQuQ!$'+4t!$'++t!$'+7u!$'+,xQ4~!u:+!$'+;26QQxQ!$'+a26QQvQ!$'+Qu!#hE%yQ54!xC$!4B;:6QQyQ!$'+0z!$'+0z!$'+B=!/Q#,SQ{!4Ar6TQ!$&gN!1br%Q|!{6$!-Dp&Q|!$&g627!$&g$U!'H]-7!$&g528Q1rf[!'HZ'8!'HZ::!'HZ=9!'HZ=;!'HZB:!$&gA!1T=$!$&gB!&g|$!'IK1<!'IK1<!$&g'}!$&g:2<!sR-!#}p,!4Pb$!#}l3}!$&g-2=!$&g5!3W[$!$$J1~!$&g=!sW$!'IK'=!$&gG2=!t;-!u+/=!$&g9~!$&g1!&]k$SR0!$&g6!3Y~$!$&g:R1!uC9R0!$&g-!t/'2!$&gH!tA$R2!uoE>!tq-!uo/>!$&g:R1!#?w/hO4SR3!#?z5!%~51?!3/k%R!5BEITO1!sZ$!ta$?!3/k4OO4SR5QR!5BK,!4JK$R6!#@$%>1O2SR7!$'j-2C!$'j02C!$'jV!-Hj~!$'j,!-Hj+R8!-Hjz!$&P>2G!$&P/w!'POY!$&J9=q!$&J'=q!$&J@p!$&DY{!'P<99!#B]9!6Lv+d!#B]'c!-H|/!#L\%!#Bg'!#B]%Z!#B]$21!#E;8!&Iq$R9O2SR:!#B}5Yp!-m00!#B}78!#k>'!$&fL<Q!4N,&Q;!5#E%R;!#hi+=P!-H|<=SQ:!,fd%>!1B$&KgQ:<!4m{%SR<!#hf:G!7_g8:@Q=!$&$1:AQ!4p;9QR:!#hX&<G!4p/'SR=!#hX%!-@&08!#m`,R>!-Hn=8!#@V%R:!#@V$R!$Bh+!$%ui<q!4N#&!uQ$!w9$@!w9-SQ!6/;;G>!wl$W!3va$!w9&b!vV,SRA!w9;>9!w9'SRB!w<1SQ=P!w<4>!1GC8!z}98!#\3$!wV+T!xq+CO4SRDO4SRE!-JK99!$%p3R>O2SRF!$%p$RF!$%p8R?!$%p;!t98!$%p4R?QR!$Jb'!$%K%R!48d,R9!$%p$RGO2SRHQR:!sK6!#Ho$!zI$!$%p%RHQ54QR:!$%p-!sq&!$%p1RGQR9Q4|QR9!-JKM:!~39!yY2!-JK/!y+'RD!|&89!#O=5!#5f3!t@6!#3-0!%^}/!~Y'R=O4SRI!}G?!-JK/!sQ'q!}r:!-JKM!v/2!tm1AO4SRJ!v2'SRK!#Tb49!#se5!-JKE:Q!ss%!-JK1!st+!-JK5!tW%!u20B!%`o2!}X,R!4Qq$RL!t4$!-Gy0!u&-!-JuP!s+/=7!4]Z&!~c$!/OU0>!%dU<>9Q=Q!#4K$G!yF'K!#3e,O4SRM!#4K9G!#4K+N!uq04y!0W1%!#4K/!#5S'!s+&!#4K?9!#4K1N!#6''OO!$&V&!ve1:!xi4!-LO@:Q!wTA!-LO/!sQ&!-K|0!x#0!-K|?!va5!vP2;?!vP-!uY,!{C1!uX5DQ!-L1$!-Ki0!-K==:!-K=;:f0!-6OG:!-Gi'RPO2SRQ!#ZS'R!tN+HQRRQIIQ!-IMF;!-IM<;!-IMJ;!tb,SO2SRT!#Zr/!-IM?;Q!-IB;;!-IB=!t1+!-IBJ;!-Ah'RU!sw@!-IB3:!-IB-:!-IB=:!-IB':!-IB7!1+4$!-IB:!#O_'bO4SRV!#O_5!18}1J!&Rt%RW!#O_HNO1!sZ$B!sc%!#O_3IO4SRXQRW!#O_+!18V$RY!#ha2!1ha$2SRZQ!-FB=!-F7,RP!v^-!wM&[!&w''R!wn$!&w'3p+02<!-F7;RTO2QRU!%5U&3HQ!&vt-R[O2QRQO!-F7-:!-F79:!'NJ2!&^112!&^18=O!,~`0R\!-F,G!sM$O!-F,B!xo%!wU%RYQRZQ!-D0B!-D$13HQIdQ!-Cb<9!-Cb<9!-CbJ9!-Cb,R]O!-Cb:9!-Cb<9!-Cb>!sy%IhQ!-C869!-C83R^Q!tS/!s5$!&v0:!-BzJh!#cy%!wU6l!wU6!#S>%!-?I4<!#=U5!s+/=N!4ta&Q;r!#>|1>9!#>|=GQ>!1cU$Q!0ng'KfQ:L!#:l%!#LF;@!%{Z:!0pY$!#>v/G!6Sj?!#>v1:!#>v1m!#@V'O4SR_!#>/$!-@u/;!#>/'IrQ!->q'!sQ&!%H_,RS!#QD-`QIzQI{Q!-<v6;!-<v1!#3f$!&tAF!0u+1!w>6!0ta-G=QJ0Q!0t':!0sr1;?!0sr,!0s$,!-:vAR`O2SRa!#O=%a!-:vD!vW&!-:v1!-903;!#5K27!#5K16!#5K8Z!#5K1b!-8~<R!0fC'!-8~1<QJ9QJ:fuQ!-8c-<!t`38!t`27O!%5H>26O2!tj2c!-6q&!-8e7!sE$O!-8e=<!,bq'!-8],=!tt3!1BE128!ttA7!tt4d!-8g?!sE$O!-8g>=!-8g1!sw%!-8g%JAQ!-86$!#?E'g!$$w$!1'F-!-5'7JGQ!#hM$!#g3$R6Q!#fq'!,ov4JKQ!-0%6w!&e5UJO!,lw%!&i@'!u1+k!$'&7W!#AM1!$@_%Re!#AMHWO1!sZ$!#AM$l!#AM3RO4QRe!#AJ+X!$'&,@9O!,s&<JUQJVf0Q!-'N3z!v4WYeQ!-&x%JfQ!-##-E!-##7!,}O5E!-##<F!-##7w!sj/Jr!,~r4G!,~r7!3zC/Js!,~e4H!,y2%[!,~e:W!xd0p!xd%!44<$@`Q!43k'!w96hQJif0QAS!3qBo!&_B&J8O2Q!,{\0Jt!uC'!uX/I!,{O@c!uV0q!{<8]!{<1@a!{<&!/QkI]O1!sZ$!{<$@a!{<4XO4QR!/Qn,^!$3@6^!un'!,x;6!,wx-Ju!,wk1JpQ!,ux8M!,ux9O!,ux8M!,rt,!,uu/N!,uu+L!,uu5N!s^/!,ty&O!,urBU!,t{1O!sl'!,uo6P!,uo@!3_U2P!}4,!,ul/Q!,ul?R!,ul8R!$%z$Ff5fp!$2T0!,uj:!:N]$!%765!,uM+|!s]6!%<,$RgO2SRhO3SRi!sT6KTO2SRj!,u6M|QA!+Y_&A|O2QRhQRj!&;DqRgQKT!+\EWSO1QKTQKV!&9_+!}c+|!}c8h!}c1AJ!}c&!--4IhO1!sZ$!v/%J!}c4cO4QR!--4,i!}c-KXO!+[&0W!#|x1!&{W4!+i60[!&6__RiQ!%=h1A~O2SRlQK2O2SRmQ!$9M'K4!$8p-Rn!$8p2A~!,rb&RnQ!,rbH!%B@$RoO2SRpO2SRq!#Pv-!,rb4B!9XF+4SRr!#VP'!,r53Rq!+f5'3QB1O!+f5=!,qw$RqQB1Q!,q`4RpQB0!+e{/!s8$!yA+!uJ+!$-Q'TO!&E=-RsO2SRt!sY%!|mJRpQRt!|\soQRs!|\XTO1!sa-!$/V<T!uv-!$/V-T!$/V&OBQB0QB0!sD&B0!+ex&!}S+}!}S%!,/?5!,^Y'!,^G0!+cu1\!+cuhGS!,o8,GS!y^-!z<,!+c_'!$@='Rr!#]a-!#v$1l!,ly+RuQ4~!|;+!$?q8f3QR!$A%,!$?nUf3QRm!shL!#~;%l!+Ai$RvQ54QRl!,l^;R!$@m'!$?h$Rw!tX0Rw!$?hB!}~1x!$?h5B3!#Zj2!$?h@!$4Q%yp+02S!,lb&Ry!$?h7V!#<l$t!$?h-V!$?h6WQ1rfz!$?h'W!$?h:Y!$?h=X!$?h=Z!$?hBY!$?hB[O!$?hF!'+o$!$?h0[!$?h1[!$?h&Rz!$?h;!+q>-M;!$:^3z!$?Y/\!$?Y6\O!$?Y3R{!$?Y>\!$?Y-\O!$?YG\!t;-!#48-\O!$?Y7R{!$?Y2!'m9$R|!$?Y7]O!$?Y>!$CE8QR|!$?Y/!t/&~!$?YI]O1QR~!uoE]!tq-!uo/]O!$?Y:}!#6~-p!-bZ%QGQ!34X$DAQ!342,p+02b!#@'1bO!$=}~!$=}=!$=P,!,lgp!%B?>QIQ!,l3`!$>R=f!+g~2W!$>UpC|!$>U'C|!$>UwRx!$>U9!0UO6!#e?/=Q!3QE%QMU!#j[2]!#j[<?eQLS!#j[$C!'^i&E:QKdQLR!#i#%S0!#j^8C!-{_;!,>7$SS1!#ja/L!%:p1!#ja0B6O2SS!#jR'CDQLQO4SS!6zI%!#j#1!,[\,KoQ!,ho1!u#/!tR/!s+&gQGs!%<8$LfQ!t-0!,h=9S4QKwQKxQ!,fq;S2!#>4$S5!#=k,!$=ID!,fqELQQ!3ch%!v^$!xF0?e!xF=CN!xv$!xF$!#kq&ELQK}!,Bt'SS!6A;9Cj!xF<]!s_%7!xF0C!'e9A!#p%/W!#p%0CJ!y~$SS8!tc'9!,e35!,fC5S4O2SS:!#m%$S:!$=@8S5Q!,fC:!t68!$=@4S5QB7!xB+!$<s$S5!#Eq2!zu$!~m+O2QB7Q54QS2!,Ay/!45^-!$<_H!&t^,!ws/!wF/>iQCFQ!v]'!{+3!,fAE!#3_&!|CD;?!',o$S;!|F/SS<!|I<QL<Q!,b_'!sN&!,b_'I9O1SS=!,WF6SS>!}>7QLHQLIQ!,`<:!v@;S;!v@3!,_qGS=QLMQ!,_J3S>Q:|QS=!,_J5LOQ!,_4+!#Ug'!/Y^11!,OB$4O1O1SS?!/Yk%S?O2O3SS@O2SSAO2SS!,0V&!$#00f6!$5Q7!s=$!$$;Bf6!/Y90!+\D$SCO1SSD!$,e$SEO2SS!/Y1+S!/Y16S!2Ps$S!/Y-,S?O3SSH!#T}%J_!sP'?O2SSI!&N%'J_!{P$!uK47!$6<8!s>%!uMD7Q!u5+JO2SSK!$66H!;3:'J_O2SSL!tO9SL!$6;:!t6+!++[G7QSL!ts&M!st@!$68/f6QSDO2!s0&L!$626f6!++i$6O1QSDQSL!$6+'f6O!$6%+SLQSDQB`QSCQJ_!#F/2AO4SSN!#`b5!&s@91!&s@$SO!#`q$S!4\zIlO1QS!,hL&SO!#`q3gO4SSQQS!4\z,!&s@$S!4\z&BbO2SSS!&FL6!/X9n2GO1SST!}J%U!/X95J\!sB%V!&rwG!v6'@Q!/X9$STO2SSW!&rk$J\O2SSXO!/QvDpB!$8rDSE!yC'!z+&Y!$8o'SJQ!+0t78!|N'!$8l3SKO2QSM!$8l9SYO2QS!47_,!tD$!|T,!+0t$!/8H3T!#~i1S!#~i7LW!+`20SZQA^!$8f-SLfJ!#~g4!sM$!$8f4!|#%B`QJ_QSCQ!{Q%!z$%SRQ!yfsSVQ4CQSU!y2RSXQSW!xu]!$:`-SI!#_,6?p!#7b%SS[!/B/%!s6$!$:{5f5QS[!#5h6!s>$!#79C5!yi,SS\!$:r7f5QSB!t0:B!t0<!ss%!/WP4S@!y<%]!/WM+S@O3SS^!$;;0f5QS!1HM'!$;8$S_Q!tq/!s5$!/WJC!{O/SS`!$;N5J!+5P,!#_b%+01G!#_b%!z@f!/WM[!#4c,!#5lDSV!/WMaSX!#S9'SX!#S9,!/WMI!{S6!#SG@!wS$!#SG6!,nb0!,n#-!,ma14SQ1:feO2!,eJ'!#E-+!,i|-S;QC>Q!,lE'Sa!#Jm$!&en+!6Uy'!/VyBHQ!/V77S!7b^&S!7b^$Sc!/V7%!/Ut$S@O4SSd!#H,&!tM%!~K&!-+d,!-&u+O2SSe!$>H'S!1_5,SSfQ!,kM-ScO2SSgO!,kM1EO2QSg!,kM2Sc!,kM@!tq$O4O2SShO!,kM,!s^$ShO3d!+4{17!}Z1!#:W%!$?`@!,kR=!x>%fO2!,kY5!,k:-S;QCPQ!44|&!vl$!#3o$LE!-&N$Si!$?K?SfO2SSj!#QH%j!$?K8S]!$?K+!wy&!s}/!/SC-S]!#3m,!#Q1&!%JX&SIO2SSkQSL!s@3!#87%?!#Hs$kQS^!#8:&?!$g,3SIQ1!/SC,!s[%SSl!,/t%SlQSIQSH!,7%-!+yp+7!#=p2!4NIEBs!#=k/m!5^_&!$A-4S!'8&%!+2L08!#L1+!#A{$nO1SSoQJ:fM!+2M+8!th3!4&yEC!th1p!#?U%J<fL!#?M5p!#?M-!+2328QSo!$A%/f9!t_3!4&9ECy!t_0q!t_':fM!t_6q!t_1!+1L19QSD!$@l-!st%!$@l:p+01F!#i9$!&y$4!/Dt6!#:IB!/Qlf!#B,'!/Ql^!yJ%rO!/QlV!#:$4!t%&Sn!#rq$!v]/G!#lp%6QD5QD7Q!4#}'!/P/~!/P/GSU!'@#$Ss!/P/g!u53!/P+'Sr!$'G,St!/P+K!+{@7V!+v{V!tU%!1S%,SSu!5\U$!/P%4S!#3k$Sn!/P%+STO3O4SSv!/P%+SnQJ_O3SSwO1SSx!$H'4p+01J!$53625!#SO825!#>$$y!#SO%z!#SOG!st$Sy!#SO&y!#SO220O4QSz!'/w+6O!$5B+DNO!/Ox~!/Oxd!~H,!/Ox[!u>4!/Ou/SrO!/OuI!/Or$Su!+{{%!+~R2Y!+4g^Sn!/Or$S{!/Or-Sn!#<q$|eQ@WQS|O1SS}eQS}Q@q!sY%Q!/=%%]QD\Q!/OO7S~!+58&Sw!%`/&@QS{!4%<$T!5\G$!+5,&S|O2ST1O2ST2!+4r&T0QT2!/=M%SuQ1DQJ_!|U-T3!|J,J!/@L,O2ST4!/=u/!|?$!/OD,T4QT3!|q&!s`-3O4ST5!/OD'T1!+62+S|!+626SnQS{QS~!+#g'!v8+S~!+48'A!s<$=!s<%!$O:'M!+481A!#=C&!+5s1B!sd1!$O4%!sd3B!sd,!+5\/C!sd1!$O;%!sd3C!sd,!+5\/D!'A3%9!sl'!$G>%!&e[$!#3x3O!#3x$!,/n$N@Q!,/T'!/O%~!/O%U!#X`,!#Y5?s!/O%W!uR&!/N~-Sr!|f%St!/N~;f0QNU!+5so!-UL$2!#>U%!#3D$IO2!+5x1D!xi,!xY%!xk+E!$RU%!xi1!&kH$!xi4P!#?N%qQDpQDrQ!3z/'!/MD~!/MD0!xDQW!#VBM!/MD'SW!#VB+W!#VB,!/MDO!x-<A`!wr0C!wr4E!wr,!$TN%SvQSx!#78HAeO5ST6!+6;&!#78$T0!+5z,!s3$!#6l+T3Q!#6D70O6QT5!/M;2!#5`$T6!#5`4T6!+6I5I!#4F+T6!+6I&M!+6I5I!#L2'!+6I-J!s<%fM!+622J!sU/zQ1CfK!$U~'!{/1!&s]$M!+4q-K!sc'!+5s3L!$Uu%!si1!&tJ$!si0L!wi,!+5\+M!s;+!+5H3N!t~-!+541!0\K6!s+6!'p$+2O!$$[&!3jr%QEB!$'/1CI!$'/=gQEx!$'/$!3j_9p!3tA$!t&%7:Q!3j1&ST7!$'G8EA!+d,;F!s_%8!#XE/E<!tF8!#VO%N\O2ST9!u[+;QE:!#<~&!#Wg$!#\C'!3kWC!-dp9!4fG-ST!84>4T!-dI&T!-dI$T<!-KZ;T!-dI0!sA/C!$Lt$3!05n$T=!$2R/!vj/!v=JN]!v28ST>!#_q7!uo-;!:Mm1ST?O2ST@!vf5!-LN1T<O2STA!#`#1SeO2QTA!#`#2T<!#`#@!ux$O4O2STB!#`#-!s^$TB!-LNJ!3w+-Cg!{O7EC!3gF+EEQ7t!3fs'STC!{%3!3t41;?!3i<%STD!w\1!|;'>zQEK!{{+!zR&!vj-!+3l4!,hm&T9QIgO3STEQN]!#_-%TE!$1S2!{a$!'_]$QN]Q8IQT9Q!0FF%Q4~Q!,4E&6!%<O632Q!x}&!xL7!|44!-nD1!yO4!s%<!#gr,!-nC-!s$=STF!s95G!|u'!5An$THQ!9dr+!3tS,!sa$!|r&!9de/!u25!9dL5STIQ!9dF$TI!t5%JO2STK!}E&!vM&!,|~,!{s<HO2STL!{s2T@O2QTL!{s4H!{sBK!{s+M!{s0HO1QTM!7Kj;!{#/!z`;!#3>2`!#3>'!zv3!+;cA!#h^$T@!9cO+TJO3O3Q=IQ8pQT?Q=H!vw$JQ=MO5!$3P%!$ii$!$L5$3!'?9$TNp+02nfFf5!#WZ$!$ivAT!3z5$!-Sq:E9!-Sg5N_!$bK1!tP&!xs&OO1STPO2STQO3STR!s\6!$OX,31O!$``-T!3U#-TTO2STU!$`jLN_QN!7Cf&N_O2QTQQTU!$`{qTPQT!$jYRTO!sZ-!$QD>!v,$TS!$QDC31!v]-!$QD,!4/-$O<!-TM-!#Jv-[!#][7F!#][0N!,_1%TV!#]LHFO1!sZ$!w>%!,_14AO4QTV!#]L+GO!$vM4!<ST%!$kt/35O!'~-05O!$kt2PkQ!'{U,9!$kt_T!$=3,N!-D3$ST!:yX$!$ki&!#Au-1!-G&/3!zo$XO!&;~$!$;n&T!2Mo3Nb!%~$&TYQ?r!,Dv$Q!-UZ,Nb!sM&!-UZ/N!;SE$!$bj65!-UZZ!u1+2O2STZO2ST[!#[3$\!$;p'!$n$-4!$I/4!~[,!4k1$T]O1ST^O2ST_O2ST`!tg/!$n025QN!1Eg,STa!$n0:4QT`!$n0'4QNfO!-U?C4O2STbQTbQT`QNfQ!-U?$TbO!-U?3T_QNe!$nB/!s8$!$nB7!#4c'3!#4c0!6y%,STdO2STe!si%!#4fIT_QTe!#4Ur^QTd!#4UR]!sZ-!#4U?3O1QTc!#4UD3!vO-!#4U-3!#4U-QNeQN!1UZ&Ne!$nx2p+01]!#4f7H!#kC9!0oe$T!3Ba%Tg!#4uHHO1QT!3Ba&T!3Ba32CO4QTg!#4u+!&8^6!s;%STh!#4x17!#4x17!#4x3!v`&!+4$YPjQ4CQPh!+3VM!t@'!vY$PnQP!5PY'!#_$'!tz%;!-WNtTX!-WN&Ti!-WN,Ti!~C-!~y,O!-WN6TZ!-WN$Tj!-WNK3!6;$%O2STk!#3s'!#8B%wQTZO1STl!#8?+4yQ!sN+!-WN&T!49H%!-WN'TlO2QT\O!-WN=T!9?',TZO1O6QTa!$<w-DQNeQ!-WN-!$u;4Nc!&6-+TmQ4~!#9@'!$u;;Tm!#8e`0!vL,n!$u`=TW!t5F!sh%!#Fe$Nc!%tu$ToQ54QNc!-WX93QT!1S%+56O5STpQ!tX/!s5$!-WXC!y_/ST!9>s6N!9CL'!#7m&!$ud7T]p+031p+01M!$u3$T]!$uX6!,9&$rp+01S!$u[,!s=$!$u[235!1vw&!$u^&35!$u^937!$u^<36!$u^<38!$u^A37!$u^A39O!$u^E3!,{g$!$u^/39!$u^039!$u^&T!9AF;!3s&/F[!$pc2Tr!$u^-3:!$u^5!3kg$!#gs'!t>%s!$u^=!sW$!$sE&3:O!$u^F3:!t;-!#:x-!#]=$!$rk3Ts!$u^13!,zn$Tt!$u^63;O!$u^=Tu!uC9Tt!$u^-!t/'v!$u^H!tA$Tv!uoE;!tq-!uo/;O!$u^9Tu!#=d2f!#=d$!,84$OOQ!,7c,p+03@!#;s1@O!$u^~!$u^H!/e9~!#=M,!$1^DPh!/e98!$wM~!$wM1!;+L0Q5v!'?>$T!/e>+T!/e>:!$x-x3D!$x-125!$x-pOC!uQ+OC!uQ4!$x-fT!9Cp93!'8%7!s+-CIQ!4F<%QE!%{a$ST!1La,E!/e2=F?QED!#n`%!2Ui&OrQGp!4EV%STyO4STz!#nK9o!#nK;!7I\$T{!#^t0!:vP9N!/cq'EiQCgO4ST|!#fo,!#af,!$mV+!-_f4!tt/!tG/!s+&!-_f,!#Cm$}O!+aY%EjQ!t>0!-Tk,!$x9-T~!-_f:!$x9&N!1n;%U0!#@D,QT}Q1!-_fV!4NZ-F?!#kC7pQ!4M''ErQG|!w>'U1O4SU2!#kF3u!wn4!/_&$U3!wn1!2[dAQEl!+tP1!4Kw%SU!#p7&U5!-^$6!$wR4T~O2SU6!$M0$U6!$wR8U0Q!-^$:!t68!$wR4U0!#Vh,!#l}%U!<vo,N!1uZ$SU7O2SU8QNi!sK6!#HU%iO2SU!&5Q%2QU8Q54QNi!&5o-!st&!$Mh1U7!t8$gQ1D!#[7%2O2SU:!$5W%U:QU7Q?rQNg!#[V&!-]v:3!;K4$!$x_/!4Uq-!xh/!xI/>iQEwQU4!{R9!$x_D!#48'!|yJEh!|q4SU;!|t>!-^aA!#5+-!zY;Ng!$Qb&U<!z\'!|I0T!1[8%!tW,!%'`7!-^aP!}b%!-^P&U1!$VG-!wH/Ev!wH,SU=!tP56!#u$;N!/li%U>QU<!z\'>!{%1!#\q'U?O2SU@!sP9U!1m/,O2QU@Q8I!{$&!%#w&!ss/!{,3?!{,1!sp,SUA!{2'AQU?!{2-!sJ&!-^ead!-^e+!#Dy-^O4SUB!#[b5I!#[b0T!2}R%UC!#[SHIO1!sZ$!#[S$h!#[S3DO4SUDQUC!#[V+!1w7$UE!#[Y2!1U5$2SUFQ!-^JO37!z&<!{lAEl!{l+G!{l8!za'U=O4SUH!zE<!-^J/!sN&!-^J06!-^J%UGO1O3SU!3Mn,SUJ!-^J:6!-^J5U!5`S$UIQ!,n_VA!,r9&QEw!+|3IN{!vD+K!vD8!t/0tQE!:sn%!,rW'O{QGw!,r+'!#A[8FH!#A[:!,l|$!#6<<!,=:&Q!4d$9QN!-`;'EB!4c{'!#3Z%!-]`AUJO2SUL!-]`%!$w02!-$n-!s6$1O!$w06E!:1s,!-]`?!s/+9T!$]M'UMO3SUN!s6,OQ!-]k'UGfJ!-]k1UL!-]k;UG!#>Z%!z^'!-]k>!ua$UOfJ!$b<:U!&6;%!$b<07!-]k%UKO1SUPfL!$b1+!$cs2!-+[FNzQ!uq/QQ!-]\'UPO1fK!-[Y4!sJ$!-]\;7!-7c%UPO!,mC-!$ct2!,qDFO?!ti0RQ!-]W4O4!|F&O1SUS!7C12!t|$RQ!-]W>8!-]W%USO!,ly+!t9%USO!-]WDO:!tO+O1!tU%TO!,m#&UT!7@''!#8u-c!#Vp$!4Mx$F_Q!4MO,!-B?F!4M`%!#36&!,d7%SU!6bA/UVO1SUWO2Q!-]:I!to/d!#oG'F!$TG&F`!#:Q%X!#:QHOO1!sZ$!v[$F`!#:Q3JO4QUX!#:N+P!#n~,OGO!-GTP3>!v0-!v,'Y!v,0YO1SUZ!#oM1!-\t;23!$Y'V!-\t?!v~/g!#sG7R!#>c0O!-Ku%U[!w8IRO1!sZ$!w8$O!-Ku4MO4QU[!w8,S!#s86SO!$%/0!wDHA!wD2SU\O2SU!/Xm-QU!/Xk4!-\w=26!$dzV!ty$?UQ!{y$2Q@n!s0%!-\w0!{z$!-[e+U^eQ@WQU^O1SU_eQU_!-L[%UZQ!-\wAUZO2SU`!-Kw$UaQ!,kN4U`!t8/bO2SUcO2SUd!$]Z&UaQUd!-\w+Uc!$\B+Ub!-\w9U`!-\w1!tx'!$Zv'@!-SeC3?!wy4eQ!-\w0L!$[M1@Q?{QUe!$\q3A!t;E@!t;4fQ!-\w0!t;3A!t;$f!$]H3B!uf$\Q!-\w0!sd3B!sd$\!$]H3C!$Wm%V!u%EB!u%4g!-\w+L!~-3l!~-8W!#~O9!0~s$U!#Iz&i!~=IWO1QU!#Iz&U!#Iz4RO4QUi!~=,!&4'-Of!~1SF!#6O5!,g&/U!,g&4!-\h3!&,@$!$]Mn!<`y&!-\e8C!xf$g!$]E'V!$c2-!-\eG3C!xf4k!-\e+!xf4m!xf8!7Vg1O!$+$%Ul!xWIXO1!sZ$!#7n$!$+$4SO4QUl!xW,!7VX-Ob!xWSG!ug4mO2SU!:51-QU!-bf$!-\;RD!wU$kO!-\;^3E!zG4O1SUoQ!-\;AUoO2SUp!#7B%q!$]_,!s3$!-\;6Up!-\;1!t4'!$]85H!sF$mQ!-\;/L!$]85H!uz$mO!$]80I!-X/DH!w^4rf!&4m2!sn%UrO!$]g+J!-\5=!t02I!t04s!-\A+L!$]N-J!t5$s!$^95K!6lkI3J!t;4t!-\M+!t;0K!t;$t!$^c0L!vOEK!y?3!$_75M!smEL!sm4O!-\>i!t@$!t1%2SUu!-O|%Uv!%E<A!-\K&UuO1SUwO3SUxO2SUy!$Bv'Uz!to'HQUz!-\KoO~O4SU{!tx%|!txB!-\>&O~O1SU}O3SU~O2SV0!%WQ1UwQ!-\>-!sF+!-\>L!t'$V1!t\7!st+!-\>3UwQUw!-\>[!#8E,28O4SV2!#8H5c!#>09!+</$V!9Q\%V!'6=H!st$V!8pQ&V3!#8W3^O4SV5QV!'6=+2!,#-$V6!#IM2!s>&7O2SV8Q!-]iCUw!-]i,Ux!zE&!s>$3SV9!%Ss'U~Q!-]i?P>O!-]\6V0O2QV1!%Sx9V9O2QUyO!-]\?K!#V<1J!#[\7!}%+IO!+ci7!~[3N!~[0QUM!#V{&O3SV:!-]]G!sM$O!-]]B!yT%!x'%V6QV8Q!-]6?UvQB}!~`$!-]6/3H!-]6e!vB+KO2SV;!#4E%V<!~KB!-]C&V;!xQ%SV=O!-]CB!s{;!sa%!-]CCV<O5SV>Q!t8/!s5$!-]Cd2>!$;g%!w_5O!-\tO!-#\6!,~`I!#Zn%V?!#f~=Ox!,uE+OzQ<LQ!,}W4!,|g-P0Q!,|4'OvQ!,{i0V@!#jb1!-ZN9!sN&!-S<,U~!#jx,VA!-ZNGU|!#35%!#jmF!,{JFP7!vQ+B!vQ>P9Q!,zo'P;Q<G!,zT5!,yn-!,yH-P8Q!,xh/SV!3Nc$!-X9AVAO2SVD!$#0$VD!-X9;U{!#gT%!w$'!-X9MM!-X9<R!w{$C!w{3!-X9NL!#6]1K!#6]@J!#6]0V?!#6;3E!-X@<V!2,C$!-X@BNO2O1SVF!-X@?M!u-2L!u-8V;!t|0B!t|4G!-X@+VF!-X@8!sJ$O!-X@BVFO!-X@?N!t~2M!t~8Uu!#:[FQ!#:[>H!-XO5O!vp%I!-XO6!sW$O!-XOCVI!#jT,!t3%VIO!-XODP!#O3,VJ!#jN'V!1d:,!#BS2=!#Sr7h!#BP9!5gr$V!7qV$SVL!#BPHhO1QVK!#BP&K!#BP3cO4QVL!#BM+!&Sd-PLO!-AIBU!ul'SVM!#Sf-VMO1SVNO2Q!-W}I!v6/>!v6%!,z5$POQ!,yg+!tT:V!tT,O!tT0OO1SVPO!-V:JM!#eyU!-V:4!uA/A!uA&eQPdQPfQ!,ig,!uA,PpO1SVQO2SV!-XI/V!13C$!u20!-T==P!%FT^CuQ!wu$!-S'+VSeQ@WQVSO1SVTeQVT!-ER%VPQ!-T=AVPO2SVU!-E-$VV!#gm5VU!t8/WO2SVXO2SVY!#gm&VVQVY!-T=+VX!#gm+VW!-T=9VU!-T=1!tx'O!-T=>W!#Tm%VZQ!-T=EVZO!-T=:PqO1SV[Q!-T-EV[O!-T-7VQQ!-T-EVQO!-T-930!uW6Z!uW'!%I/'!-T--!zl/F!#4?631!#4?8!$yF%V!7|j%V!7|jH!st$V!7|j&V]!#4?3lO4QV!7|g+32O!#r24!s;%SV_!#4NC^!~x,`!|i0`!|i5!-T-1!$Y#%!#fjm!$~B$!-T'@V\!#fj&30O!-T'D[!xJ'!-YR+!-T',!xJ/G!xJ82!xJ1V!9BP%Vb!x;I2O1!sZ$!x;%!9BP32mO4QVb!x;,3!x;73O!#wG;!u`-!6`N%SVcO2SV!8%V/V!8%V$!-ShWVaO!-ShP]!#=~-eQ!-ShAVeO2SVf!#5`%g!#f3,!s3$!-Sh6Vf!-Sh1!t4'O!-Sh9VcQ!-ShHVcO3!-ShC!6^U%SVh!-Sh9V!:QR$!-ShD!6Lg&V!/xQ'!-Sh;Vi!-ShO!6Ll&Vj!t$+!-Sh:VjO!-ShC!6Xv%O!-ShI!6LO%O!$Uc5i!#O_5!s+6IQPW!#OD$!-B}%!#Oo$p+03TO2SVk!-8vX!;&f$V!$?D&!$;{C!s}1p!#Y#$!sZ$SVm!s;,SO2SV!8[>13VO2SVo!so<!8\P'G<!sD6H!t5+pO!$=3=!s_5L!s_+q!-MN;!45,?!vZ%p+03!}O$!19X'!t0+UO2SVs!w>BV!$Sh2!se+NO2SVt!u06!$Co&SVu!#T%+v!#R/1!-T?9!sN&!-Mx-Vr!-F&$Vw!-T?7Vx!sy5!-T?[VuQV!+U^%Vs!zXY!:z=$Vy!zXKVqQVk!z02WO2SVz!tF8p!~r%!s{%Kj!xr&!ym;P!/3';P;!yRIfO2SV{!yR'!{m:!yE-y!yE;OO2SV|Q!{m'!%?2G!xu2!-So;VxQ:|QVw!-SoBVwQ!-So4V{!-SoDhO!-So<m!ymEP;Q!-E,%!v-,XO!-GIYk!yw%}!#5QSV!+fg%V~QVz!z02!9AZ,!tT0!#3E%!t1%>\QVq!#4tP!6Fs'W0!zH<E!zHIiO2SW1!#4t3YO!-G5BV}!zR;RO2QV!<]j0!-SWXg!y6&SW2!-SWRjO2O2SW3f0O2SW4!-SWF!u|$1]O2SW5!-SW-W3!-SW'j!-SW%j!-SW%j!#GJ2V!#GJ7!3d?93!/cN$W!9%M%W!9%MH!st$W!9%M&W!9%M33<O4QW!9%J+3!3dB63!3dB<!-SN+41!zf&!#L&,!&<QB!w<$8!v{-!vE%!vu%9!-SN3l!-SN&W:!u_%!s;'O3SW;!,zg441!~uE!zo+!#9j-!z_0\!#3'Z!3Z[$W<QS?O2SW=!#3-On!tT2[O!-SN2^!#35=!$pR'CDQW0!#35GV!<b|&!#3$9Y!#3$HmO2SW>!#3$3]!#3$CW<!#3$1VoQV~!~v1!-S2Kn!-S2'n!-S2$_!-#`6!0Y#%l!s81!-+,,W2!-S2@W4!-S2=W5!-+,-W3!-S2'jQ!{Z-W9!-S2-W:Q1wQW;O!-S2,W=!yo/!-G7+o!,c8$W!7`T-W@O1SWAO2SWBO3SWC!sj6!zg$!za,!$}C$WD!$gW,WEO2SWF!%EGLW=QW=!#3j&=O2QWBQWF!%EXqWAQWE!%EXQW@QWE!-S$JW?QWD!-S$Mo!vc/!%-x,!/s?$!,A+'!-RvB!#8`-Y!#8`7D!#8`9D!#8`$!/E:%W!/E:H!st$W!/E:&WG!#8`3?O4QW!/E:+!2z$$!#8`2E!#Y;1p+043!sM-!s6&O!-Rmw!&^Z$S?!%b:$!6#h<8}O!6#heFb!t9$!6#W03>O!6#WE47!%V@_WC!#3z%!~^740!,i|5!sS$!,n[A4!2s}13!2s}@3!>{S/!-RjE!-Lm+!#Wk+4!%aL$!-Rg~04!=q7$!-RgC4@!-Rg~!-RgwX!#?D44!8hw$S?!-RgJ!3=713!3=78W!7K-F42O!#{o/!y%Y0!y%~!y%'GQ!-RdY4!$Ld-p+04?!-Rd~!-Rd~!-Rd:3EQ!-Rd23E!-Rd03!-8v&fDp+03@O4!-Rd4`p+03_p+03^p+03]!#3>+o!-Rd,2?p+03Xp+03Wp+03Vp+03U!wC<!#9R%!-W%'Sp+03Rp+03Qp+03P!-R_-!#CK-!#CW<!-R_JO2m!->~$!#7>$!-@L~!-@LFU}!-R_%!#~$39!$'S7!-Et1V7!#>Y%I!$'DHdO1!sZ$!#pn$7!#pn3_O4QWI!$'D+e!#>Y5!s;%O!-Ee@3Tp!#en$!v&$!#P;J!-R_3QQVA!-R_=!-Wl~!-WlM!%6Z3UJ!-R_0T[!-KG$32Q!%-:$!%+x$UEQUF!veA9!#uL$!veb6QT~!-:I8!%E[$J!-=I&!-VV~!-VVbZQ!&hl+!&hM,!''?&!-IMQXQ!'2i26@!1c%?5!t'2!-@j/!$c8-@!}o71k!#IY81!4[2$W!'c&%WK!}~H!st$W!'c&&W!'c&4fO4QWK!}~+!'&E$!}~&SO!-@sL2XQS4!yP?!-Ov~!-Ovg<Q!+-=7!'l?$;!-OvU:Q!+F?+!-OY09!sl2!-OY:9Q!+OL+!-OY08!yzGf`!yw%!38&-!x=K9QR>O!-K[<!-KK1!xR&!-KK_!#=6$!-KKB!sL&!-KK~!-KK$!vc+E!}\4fp!}Y6fp!}V%!/:D%W!/:DE!sn$W!/:A&W!>S/1kO4QW!/:;%fq!#<M2!s8%!-KKM^QQO!x?9!5ug$!-KE-d!-KEDP3H2!-KE$P!sY$!-KxCp!-KqNGL!-Kq:kQ1dQP}O!5nY/I!-Kg5P~O1O3QQ3O3O!-BEEI!#M&0!-Kp-!#Rh5!5lT&!#M42!#TJ41LQ1dQQ0O1SWNO!-BMTW!6bl,!sS,!sA+!-BM2pO!-BM~p!,}n$!-BM\_!v'$!zw%!v$2p!-&k$!-BR~!-BRl3<!-S8'Q1df!&,y$WOO1SWP!zW%!$<1$!#e7&f!&']/!s08!#eR$Q!#3<,!,|/,WP!%kF%Gd!st&O1SWRO1SWS!%kKCWOQWS!%koC!tq$WR!sNAf3!uC'!#cl&f!&&N,!>b1-2O4QWQ!#64/_!#646!;i^$W!/yk%W!/ykE!sn$W!/yh&W!/yh0fZO4QW!/ye%f`!#643`!#c31f!&%u-f!&%r3!&ux9!<2E61Q4;!<2E0!%m<B!&yyE9v!#c4&!+{E^!#d:-9w!%lS$!%lX&8}!t03<Y!6t?K!v<%!v]$f0!{[+Pm!{=2f3!%kc9_f!4c|3UQ!-Ek'C!+yG3!,|1,!-Et$!5H~/fwfvQ2{fu!,<k%MQGU!,|H2!-Ju%!,|H7!?Rf/Q20f;O1f3f7O!>]N%!s+$!%l_I!#:Z2i3Q3lmnpB013Qf0O1n0112]!#W+$1112!4r$$]!sAS!ul$rO3i3R2!64H%Ri3S5RSTK'!s5$Si3T1!6PN$T!so$|!s+${!#Aw'1!#<r4013E!sL$z!sLG34!#=f'!sr?s!sLHt!tfHr!srHq!srCi3U4FRLs!s4$U!sZ$y!#@&>!t$+C!tN7!&,o$p!#@p/!u<@x!sL=i3V3IV!#AE$V!|2/fS!#<nBf4fK!#<r4f!=96$2!#<N1!?/%,R!#Jq/!to$!#v=$!%il$!$7k$3i3W1p!u:$!{@%!=~d$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$!#HM$>!s+$?!s+$@!s+$A!s+$Vi3X2Rt!t-$Xi3Y4N104!s4$Yi3Z4N10!t+$3Zi3[2JZ!s2$[!s`$!|v&!s8$;i3\2I!}6$3\i3]2aq!s2$]i3^3beg!s3$^i3_2f!uA%_i3`2fw!s2$!%zS$!sJ%Qi3a1r!s1$ai3b2m!6=>$bi3c1Q!s1$co").
Qed.

  (** the integer conversions d i u x X *)
  Definition iconvc (t : Z) : Prop := t = 100%Z \/ t = 105%Z \/ t = 117%Z \/ t = 120%Z \/ t = 88%Z.
  Lemma ifacts : forall t, iconvc t ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte t B_CCSS = None /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte t B_AEFG = None /\ (exists ix, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte t B_DIOUX = Some ix)
    /\ (58 <= t < 256)%Z /\ t <> 109%Z /\ t <> 110%Z /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte t B_JZT = None /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte t B_FLAGS = None.
  Proof.
    intros t [-> | [-> | [-> | [-> | ->]]]]; repeat split; try (cbv; reflexivity); try lia; eexists; cbv; reflexivity.
  Qed.

  (** from format_get_value_size's return (_ZL13printf_commonPvPKcS_+0x38c) to _ZL13printf_commonPvPKcS_+0x10c: not 'n', not a string, not a float, the size 4 or 8:
      aq + 8 *)
  Ltac cint_tail CC NF4 K DIR DIR2 DIR3 :=
    repeat (lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 AddrAU.f__ZN11__sanitizer15internal_strchrEPKci) _ _ _ _) => fail | _ => zs; cbv beta; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia; try br CC end);
    call istrchr_spec; [ prem .. | ];
    rewrite (istrchr_none _ _ _ NF4);
    let hd10c := eval vm_compute in (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x10c) in repeat (lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 hd10c) _ _ _ _) => fail | _ => zs; try br CC end);
    chunk_join DIR DIR2; chunk_join DIR DIR3;
    unfold lregs in K; eapply K; [ inv_close | exact DIR | reflexivity ].

  (** _ZL13printf_commonPvPKcS_+0x294 -> _ZL13printf_commonPvPKcS_+0x10c for d i u x X (after 0, 1 or 2 'l's): format_get_value_size gives 4 or 8, the value is
      skipped (aq + 8) *)
  Lemma L_cint : forall Q mc (lmn : nat) t fw fp beg en p aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) (dcellsW fw fp beg en (lmb lmn 1) (lmb lmn 2) (Z_to_bv 8 t)) ->
    (lmn <= 2)%nat -> iconvc t ->
    (forall mc' dcs', INV mc' -> rw_cells asegs mc' (bv_unsigned sp + -2216) dcs' -> cells_size dcs' = 40%nat ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p (Z_to_bv 64 (bv_unsigned aq + 8)) y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x10c))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x2bc))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc lmn t fw fp beg en p aq IV DIR Hl HC K. intros. unfold lregs. prep IV.
    destruct (ifacts _ HC) as (NF3 & NF4 & (ix & HF) & CR & N109 & N110 & _).
    pose proof (conj CR (conj N109 N110)) as CC.
    recell DIR 2%nat 1%nat [C4 (Z_to_bv 64 4294967295); C4 (Z_to_bv 64 4294967295)].
    zs. change (sx32 (Z_to_bv 64 4294967295)) with (Z_to_bv 64 (-1)). zs. try br CC.
    zs. change (sx32 (Z_to_bv 64 4294967295)) with (Z_to_bv 64 (-1)). zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. try br CC. zs. zs. zs.
    call istrchr_spec. all: prem.
    rewrite (istrchr_none _ _ _ NF3).
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. zs. zs. zs. zs.
    chunk_split DIR 8%nat DIR2. chunk_split DIR2 1%nat DIR3.
    destruct (Nat.eq_dec lmn 0) as [L0|L0].
    - (* no 'l': 4 *)
      subst lmn. cbn [lmb Nat.leb] in DIR2, DIR3.
      call_sp fgvs_spec. all: prem.
      cint_tail CC NF4 K DIR DIR2 DIR3.
    - (* 'l' or "ll": 8 *)
      replace (lmb lmn 1) with (Z_to_bv 8 108) in DIR2 by (unfold lmb; destruct (Nat.leb_spec 1 lmn); [reflexivity | lia]).
      call_sp fgvs_spec8. all: prem.
      cint_tail CC NF4 K DIR DIR2 DIR3.
  Qed.

  (** the %s read check of [S, S + N), 1 <= N, from _ZL13printf_commonPvPKcS_+0x530 (s6 = S, s7 = N) to _ZL13printf_commonPvPKcS_+0x10c: N >= 65 goes to
      __asan_region_is_poisoned; otherwise the two shadow words, then (either nonzero) the bytes *)
  Lemma rchk : forall Q (mc : word -> option byte) (S N SRLO SRHI : Z) p aq
                      (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    (1 <= N <= 2^40)%Z -> (65536 <= S /\ S + N <= 2^47)%Z ->
    (SRLO <= S /\ S + N <= SRHI /\ SRLO mod 64 = 0 /\ SRHI mod 64 = 0 /\ 0 <= SRLO /\ SRHI <= KEND)%Z ->
    app_blk S (S + N) -> rng RNG (shad SRLO) (shad SRHI - shad SRLO) ->
    mem_inv asegs mc -> stk asegs mc lo (bv_unsigned sp + -2240) -> unpoisoned mc S (S + N) ->
    wr_at asegs mc (shad SRLO) (shad SRHI - shad SRLO) -> rt_got mc -> rt_shbase mc -> rt_layout mc ->
    (forall (mc' : word -> option byte) (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31 : word),
       munch [(bv_unsigned sp + -2320, bv_unsigned sp + -2240)] mc mc' -> wmono asegs mc mc' -> mem_inv asegs mc' ->
       stk asegs mc' lo (bv_unsigned sp + -2240) ->
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x10c))) fc None mc' (seg_rom asegs))) ->
    evtF asegs RNG Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp x5 x6 x7 sp x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (Z_to_bv 64 10) p (Z_to_bv 64 AddrAU.a__ZL13printf_commonPvPKcS__3) aq (Z_to_bv 64 S) (Z_to_bv 64 N)
                              (Z_to_bv 64 (bv_unsigned sp + -2184)) (Z_to_bv 64 PAT) (Z_to_bv 64 (-1)) (Z_to_bv 64 37) x28 x29 x30 x31)
                         F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x530))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc S N SRLO SRHI p aq x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31
      HN HS (R1 & R2 & R3 & R4 & R5 & R6) ABD RSH MIc STc UD WRD GOTc SHBc LAYc K.
    pose proof BL_ok as B; unfold BL in B.
    unfold KHIGH in KLO.
    pose proof (munch_refl [(bv_unsigned sp + -2320, bv_unsigned sp + -2240)] mc) as MU0. pose proof (wmono_refl asegs mc) as WM0.
    assert (SHB8 : 2147450880 <= shad SRLO) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    clear MI ST GOT SHB LAY FB.
    zs. rewrite ?zb_lxor_ones by lia. zs. if_cases K1; zify_cond K1. { exfalso. clear - K1 HS. lia. }
    zs. zs. zs. if_cases K2; zify_cond K2.
    - (* N >= 65: __asan_region_is_poisoned(S, N) *)
      zs. if_cases K3; zify_cond K3; [|exfalso; clear - K3 HN; lia].
      zs. zs. zs.
      remember (Z_to_bv 64 (bv_unsigned sp + -2240)) as spw eqn:Espw.
      assert (Hspw : bv_unsigned spw = bv_unsigned sp + -2240) by (subst spw; apply unsigned_lit; lia).
      call rip_spec.
      all: rewrite ?Hspw, ?unsigned_lit by lia.
      all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | exact RI
                 | (eapply rng_sub'; [exact RSTK | lia])
                 | (eapply rng_sub'; [exact RSH | rewrite !shad_div; unfold ASHOFF; Z.div_mod_to_equations; lia])
                 | (unfold KHIGH; lia) | lia
                 | match goal with |- ?g => idtac "RIP2-OPEN:" g; fail 1 end ].
      zs. if_litF. zs. zs.
      rewrite ?Hspw in *. subst spw. eapply K; eassumption.
    - (* N <= 64: the two shadow words *)
      assert (N64 : N <= 64).
      { clear - K2 HN. change 18446744073709551615 with (Z.ones 64) in K2. rewrite ?Z.land_ones in K2 by lia.
        change (2 ^ 64) with 18446744073709551616 in K2. Z.div_mod_to_equations. lia. }
      assert (SD1 : 0 <= Z.shiftr S 3 < 2^44) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      assert (SD2 : 0 <= Z.shiftr (S + N + -1) 3 < 2^44) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      do 11 zs. zsimp.
      assert (LM2 : Z.land (2147450880 + Z.shiftr (S + N + -1) 3) 18446744073709551615 = 2147450880 + Z.shiftr (S + N + -1) 3)
        by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
      assert (LM1 : Z.land (2147450880 + Z.shiftr S 3) 18446744073709551615 = 2147450880 + Z.shiftr S 3)
        by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
      rewrite ?LM1, ?LM2. clear LM1 LM2.
      change 18446744073709551608 with (2^64 - 2^3). rewrite !land_align_down by lia. zsimp.
      destruct (shadow_probe8 asegs mc SRLO SRHI S WRD ltac:(apply no_image_asan; lia) R3 R4 R5 ltac:(lia) ltac:(unfold KEND in R6; lia)) as [w1 P1].
      destruct (shadow_probe8 asegs mc SRLO SRHI (S + N + -1) WRD ltac:(apply no_image_asan; lia) R3 R4 R5 ltac:(lia) ltac:(unfold KEND in R6; lia)) as [w2 P2].
      unfold ASHOFF in P1, P2.
      assert (AC1 : acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr S 3 - (2147450880 + Z.shiftr S 3) mod 8), 8%nat))
        by (apply (rng_acc_litZ' RNG _ _ _ 8 8 RSH eq_refl eq_refl); unfold shad, ASHOFF; rewrite !Z.shiftr_div_pow2 by lia;
            change (2^3) with 8; clear - R1 R2 R3 R4 R5 R6 HN HS N64; Z.div_mod_to_equations; lia).
      assert (AC2 : acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr (S + N + -1) 3 - (2147450880 + Z.shiftr (S + N + -1) 3) mod 8), 8%nat))
        by (apply (rng_acc_litZ' RNG _ _ _ 8 8 RSH eq_refl eq_refl); unfold shad, ASHOFF; rewrite !Z.shiftr_div_pow2 by lia;
            change (2^3) with 8; clear - R1 R2 R3 R4 R5 R6 HN HS N64; Z.div_mod_to_equations; lia).
      do 4 zs.
      if_cases K5; zify_cond K5.
      + (* both words zero *) zs. zs. eapply K; eassumption.
      + (* the bytes *)
        destruct (unpoisoned_check_rd asegs mc S (S + N) (S + N + -1) 1 UD ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(clear - HS; Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
        unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
        assert (AC3 : acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr (S + N + -1) 3), 1%nat))
          by (apply (rng_acc_litZ' RNG _ _ _ 1 1 RSH eq_refl eq_refl); unfold shad, ASHOFF; rewrite !Z.shiftr_div_pow2 by lia;
              change (2^3) with 8; clear - R1 R2 R3 R4 R5 R6 HN HS N64; Z.div_mod_to_equations; lia).
        zs. rewrite ?sxb_sval. do 5 zs.
        rewrite land7_mod. rewrite (aip_zero ((S + N + -1) mod 8) (sval b2)) by (clear - CK2 SR2 HS; Z.div_mod_to_equations; lia).
        zs. if_cases K6; zify_cond K6.
        * (* one granule *)
          zs. zs. if_litF. zs. zs. eapply K; eassumption.
        * (* the shadow bytes before the last granule's, all zero *)
          assert (SL : 0 <= Z.shiftr S 3 /\ Z.shiftr S 3 * 8 <= S /\ Z.shiftr (S + N + -1) 3 * 8 <= S + N + -1)
            by (rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; clear - HS HN; Z.div_mod_to_equations; lia).
          clear P1 P2 AC1 AC2.
          remember (2147450880 + Z.shiftr S 3) as c0 eqn:Ec0.
          assert (HC0 : 2147450880 + Z.shiftr S 3 <= c0 < 2147450880 + Z.shiftr (S + N + -1) 3) by (subst c0; lia).
          clear Ec0 K6.
          generalize (Z_to_bv 64 (sval b2)) as y14.
          remember (Z.to_nat (2147450880 + Z.shiftr (S + N + -1) 3 - c0)) as k eqn:Hk.
          revert c0 Hk HC0. induction k as [|k IH]; intros c0 Hk HC0 y14; [exfalso; lia|].
          pose proof (unpoisoned_full_rd asegs mc S (S + N) c0 UD ltac:(unfold shad, ASHOFF; lia)
                        ltac:(unfold ASHOFF; clear - HC0 SL; lia)) as RDc.
          assert (ACc : acc_in RNG (Z_to_bv 64 c0, 1%nat))
            by (apply (rng_acc_litZ' RNG _ _ _ 1 1 RSH eq_refl eq_refl); unfold shad, ASHOFF;
                clear - HC0 R1 R2 R3 R4 R5 R6 HN HS N64; rewrite !Z.shiftr_div_pow2 in * by lia; change (2^3) with 8 in *;
                Z.div_mod_to_equations; lia).
          zs. zs. zs. zs.
          if_cases K7; zify_cond K7.
          -- apply IH; lia.
          -- zs. zs. if_litF. zs. zs. eapply K; eassumption.
  Qed.

  Lemma sfactsG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte 115 B_CCSS = Some 2%nat /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte 115 B_CS = None /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte 115 B_CSB = Some 1%nat
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte 115 B_SS = Some 0%nat.
  Proof. repeat split; cbv; reflexivity. Qed.

  Lemma NOZ_of : forall s, Forall (fun c => 0 < c < 256)%Z s -> Forall (fun b : byte => bv_unsigned b <> 0%Z) (zb s).
  Proof.
    intros s H. unfold zb. apply Forall_map. eapply Forall_impl; [|exact H]. intros c Hc. cbv beta in *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. lia.
  Qed.

  Lemma sx32_small : forall v, (0 <= v < 2^31)%Z -> sx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
  Proof. intros v Hv. unfold sx32. rewrite unsigned_lit by lia. rewrite SysStep.swrap32_small by lia. reflexivity. Qed.

  (** _ZL13printf_commonPvPKcS_+0x294 -> _ZL13printf_commonPvPKcS_+0x10c for %s: the pointer [w] from the va cell at aq (aq + 8), a string there (its bytes, NUL and
      shadow clean); its length by internal_strlen, or by internal_strnlen when the precision is positive; then the
      read check of what printf will read *)
  Lemma L_cstr : forall Q mc fw (fpv : Z) beg en p aq (w : word) (s : list Z) SRLO SRHI,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) (dcellsW fw (Z_to_bv 64 fpv) beg en (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 115)) ->
    (0 <= fpv <= 2147483647)%Z ->
    bytes_at asegs mc (bv_unsigned aq) (le8 w) -> rng RNG (bv_unsigned aq) 8 ->
    bytes_at asegs mc (bv_unsigned w) (zb s ++ [Z_to_bv 8 0]) -> Forall (fun c => 0 < c < 256)%Z s ->
    (65536 <= bv_unsigned w /\ bv_unsigned w + Z.of_nat (length s) + 1 <= 2^47)%Z ->
    rng RNG (bv_unsigned w) (Z.of_nat (length s) + 1) -> (Z.of_nat (length s) + 1 <= 2^40)%Z ->
    shclean mc (bv_unsigned w) (bv_unsigned w + Z.of_nat (length s) + 1) SRLO SRHI ->
    rng RNG (shad SRLO) (shad SRHI - shad SRLO) ->
    (forall mc' dcs', INV mc' -> rw_cells asegs mc' (bv_unsigned sp + -2216) dcs' -> cells_size dcs' = 40%nat ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p (Z_to_bv 64 (bv_unsigned aq + 8)) y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x10c))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x2bc))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc fw fpv beg en p aq w s SRLO SRHI IV DIR Hfp VAB RVA BYS FCs SA RWS LNS SHs RSs K. intros. unfold lregs.
    pose proof IV as IV0. prep IV.
    destruct sfactsG as (F3 & F4 & F5 & F6).
    assert (CC : True) by exact I.
    pose proof (bytes_at_bound _ _ _ _ VAB) as VB. rewrite length_le8 in VB.
    pose proof (bytes_at_ov_read _ _ _ _ 0 8 VAB ltac:(rewrite length_le8; lia)) as RDQ0.
    change (firstn 8 (skipn (0 : nat) (le8 w))) with (le8 w) in RDQ0. rewrite Z.add_0_r in RDQ0.
    assert (RDQ : ov_read_bytes asegs mc aq 8 = Some (le8 w)).
    { rewrite <- RDQ0. f_equal. unfold wa. rewrite Z_to_bv_bv_unsigned. reflexivity. }
    clear RDQ0.
    pose proof (NOZ_of _ FCs) as NOZs.
    recell DIR 2%nat 1%nat [C4 (Z_to_bv 64 4294967295); C4 (Z_to_bv 64 4294967295)].
    zs. change (sx32 (Z_to_bv 64 4294967295)) with (Z_to_bv 64 (-1)). zs. try br CC.
    zs. change (sx32 (Z_to_bv 64 4294967295)) with (Z_to_bv 64 (-1)). zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. try br CC. zs. zs. zs.
    call istrchr_spec. all: prem. rewrite (istrchr_some _ _ _ _ F3). rewrite ?unsigned_lit by (unfold S_CCSS; lia).
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. zs. zs. zs. call istrchr_spec. all: prem. rewrite (istrchr_none _ _ _ F4).
    zs. zs. zs. try br CC.
    zs. zs. zs. zs. call istrchr_spec. all: prem. rewrite (istrchr_some _ _ _ _ F5). rewrite ?unsigned_lit by (unfold S_CSB; lia).
    zs. zs. try br CC. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. zs.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. call istrchr_spec. all: prem. rewrite (istrchr_some _ _ _ _ F6).
    rewrite ?unsigned_lit by (unfold S_SS; lia).
    zs. try br CC. zs.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. try br CC.
    zs. zs. try br CC. zs. try br CC.
    (* the pointer, aq + 8, not NULL, the precision not starred *)
    destruct SHs as (US & (H1 & H2 & H3 & H4 & H5 & H6) & WRs & ABs).
    zs. zs. zs. if_cases K1; zify_cond K1; [exfalso; clear - K1 SA; lia|].
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. rewrite sx32_small by lia. zs.
    (* the read check, its continuation: INV and the directive back *)
    assert (KR : forall (Nr : Z) mc0 (x9 x10 x11 x12 x13 x14 x15 x16 x17 x1 x5 x6 x7 x28 x29 x30 x31 : word),
      (1 <= Nr <= Z.of_nat (length s) + 1)%Z -> munch W m mc0 -> mc0 = mc ->
      evtF asegs RNG Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp x5 x6 x7 sp x9 x10 x11 x12 x13 x14 x15 x16 x17
                                (Z_to_bv 64 10) p (Z_to_bv 64 AddrAU.a__ZL13printf_commonPvPKcS__3) (Z_to_bv 64 (bv_unsigned aq + 8)) (Z_to_bv 64 (bv_unsigned w))
                                (Z_to_bv 64 Nr) (Z_to_bv 64 (bv_unsigned sp + -2184)) (Z_to_bv 64 PAT) (Z_to_bv 64 (-1)) (Z_to_bv 64 37)
                                x28 x29 x30 x31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x530))) fc None mc0 (seg_rom asegs))).
    { intros Nr mc0 ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? HNr MU0 ->.
      eapply (rchk Q mc (bv_unsigned w) Nr SRLO SRHI p).
      all: first [ lia | eassumption | exact RI
                 | (split; lia)
                 | (repeat split; lia)
                 | (eapply app_blk_sub; [exact ABs | lia | lia | lia])
                 | (eapply unpoisoned_sub; [exact US | lia | lia])
                 | idtac ].
      intros mc' y1' y5' y6' y7' y9' y10' y11' y12' y13' y14' y15' y16' y17' y22' y28' y29' y30' y31' MU' WM' MI' ST'.
      lazymatch type of MU' with munch _ ?mm _ => transport_after_call asegs mm mc' MU' WM'; clear MU' WM' end.
      unfold lregs in K. eapply K; [inv_close | eassumption | reflexivity]. }
    if_cases K2; zify_cond K2.
    - (* precision 0: internal_strlen; the string and its NUL *)
      assert (E0 : fpv = 0%Z) by (clear - K2 Hfp; lia). subst fpv.
      zs. zs.
      call istrlen_spec. all: rewrite ?unsigned_lit by lia.
      all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption
                 | (rewrite zb_length; eapply rng_sub'; [exact RWS | lia])
                 | match goal with |- ?g => idtac "STRLEN-OPEN:" g; fail 1 end ].
      rewrite zb_length.
      zs. rewrite <- (Z_to_bv_bv_unsigned w).
      eapply KR; [lia | eassumption | reflexivity].
    - (* precision > 0: internal_strnlen(s, precision) *)
      zs. zs.
      call istrnlen_spec. all: rewrite ?unsigned_lit by lia.
      all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | reflexivity | lia
                 | (rewrite zb_length; eapply rng_sub'; [exact RWS | lia])
                 | match goal with |- ?g => idtac "STRNLEN-OPEN:" g; fail 1 end ].
      rewrite zb_length.
      zs. rewrite sx32_small by lia. zs. zs. zs.
      rewrite <- (Z_to_bv_bv_unsigned w).
      eapply KR; [ | eassumption | reflexivity].
      destruct (Z.ltb_spec (Z.min (Z.of_nat (length s)) fpv) fpv); cbn [Z.b2z]; lia.
  Qed.

  (* ================================================================= *)
  (** ** one directive, as Common/PrintfL parses it *)
  (* ================================================================= *)
  Lemma flag_find_all : forallb (fun c => Bool.eqb (MD.is_flagc c) (match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte c B_FLAGS with Some _ => true | None => false end))
                                (map Z.of_nat (seq 0 256)) = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma flag_find : forall c, (0 <= c < 256)%Z -> (MD.is_flagc c = true <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte c B_FLAGS <> None).
  Proof.
    intros c Hc. pose proof (proj1 (forallb_forall _ _) flag_find_all c) as H.
    assert (Hin : In c (map Z.of_nat (seq 0 256))).
    { replace c with (Z.of_nat (Z.to_nat c)) by lia. apply in_map. apply in_seq. lia. }
    specialize (H Hin). apply Bool.eqb_prop in H.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte c B_FLAGS); rewrite H; split; intros; try congruence; reflexivity.
  Qed.

  Lemma skipn_nth_cons : forall (l : list Z) i x, nth_error l i = Some x -> skipn i l = x :: skipn (S i) l.
  Proof.
    induction l as [|y l IH]; intros [|i] x H; cbn in H |- *; try discriminate.
    - injection H as ->. reflexivity.
    - exact (IH i x H).
  Qed.

  Lemma seg_of_skipn : forall k xs r, skipn k (fmt ++ [0]) = xs ++ r -> seg k xs.
  Proof.
    intros k xs r H j x Hx. rewrite <- nth_error_skipn, H. rewrite nth_error_app1; [exact Hx|].
    apply nth_error_Some. congruence.
  Qed.

  Lemma tconv_facts : forall t, MD.sconvc t \/ iconvc t ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte t B_JZT = None /\ t <> 108%Z /\ t <> 104%Z /\ (0 < t < 256)%Z /\ t <> 42%Z /\ t <> 46%Z /\ t <> 36%Z
    /\ ~ (48 <= t <= 57)%Z.
  Proof.
    unfold MD.sconvc, iconvc. intros t [-> | [-> | [-> | [-> | [-> | ->]]]]]; repeat split; try (cbv; reflexivity); lia.
  Qed.

  Lemma conv_ok_shape : forall u ty n t sr, MD.conv_ok u ty n t -> sr = skipn n u ->
    (1 <= n <= 3)%nat /\ u = repeat 108%Z (n - 1) ++ t :: sr.
  Proof.
    intros u ty n t sr C ->. destruct C as [(-> & r & -> & _) | [(-> & r & -> & _) | (-> & r & -> & _)]];
      (split; [lia | reflexivity]).
  Qed.

  Lemma L_dir : forall Q mc (i : nat) d sr cnt a pr w aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcells1 ->
    nth_error (fmt ++ [0]) i = Some 37%Z ->
    (match skipn (S i) (fmt ++ [0]) with [] => true | c2 :: _ => (c2 =? 37)%Z end) = false ->
    PM.parse_dir (skipn (S i) (fmt ++ [0])) = Some (d, sr) ->
    PM.conv_pieces cnt d a = Some pr ->
    pc_argH RNG m (bv_unsigned sp) w a ->
    bytes_at asegs m (bv_unsigned aq) (le8 w) -> (bv_unsigned aq + 8 <= lo \/ bv_unsigned sp <= bv_unsigned aq)%Z ->
    rng RNG (bv_unsigned aq) 8 ->
    (forall mc' dcs', INV mc' -> rw_cells asegs mc' (bv_unsigned sp + -2216) dcs' -> cells_size dcs' = 40%nat ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17
                                 (Z_to_bv 64 (FMT + Z.of_nat (length (fmt ++ [0%Z]) - length sr))) (Z_to_bv 64 (bv_unsigned aq + 8))
                                 y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x10c))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + Z.of_nat i)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc i d sr cnt a pr w aq IV DIR H37 N3737 PD CP PA VB VSEP VR K. intros.
    pose proof BL_ok as B; unfold BL in B.
    remember (skipn (S i) (fmt ++ [0])) as sd eqn:ES2.
    assert (SK : forall k, skipn (S i + k) (fmt ++ [0]) = skipn k sd) by (intros; subst sd; rewrite skipn_skipn; f_equal; lia).
    assert (Li : (S i <= length (fmt ++ [0%Z]))%nat) by (pose proof (proj1 (nth_error_Some (fmt ++ [0%Z]) i) ltac:(congruence)); lia).
    assert (LS2 : length sd = (length (fmt ++ [0%Z]) - S i)%nat) by (subst sd; apply length_skipn).
    pose proof (MD.parse_dir_shape _ _ _ PD) as SH. unfold MD.dir_shape in SH. cbv zeta in SH.
    destruct SH as ((c1 & r1 & ES1 & N42) & VW & EW & c2 & r2 & ES2' & ALT).
    set (fl := MD.flag_run sd) in *.
    set (sx1 := skipn (length fl) sd) in *.
    set (wd := MD.dig_run sx1) in *.
    assert (EFL : sd = fl ++ sx1) by apply MD.flag_run_app.
    assert (EWD : sx1 = wd ++ c2 :: r2) by (rewrite <- ES2'; apply MD.dig_run_app).
    assert (FLF : Forall (fun c => MD.is_flagc c = true) fl) by apply MD.flag_run_flags.
    assert (WDD : Forall (fun d => 48 <= d <= 57)%Z wd) by apply MD.dig_run_digits.
    assert (NDc2 : PM.is_digit c2 = false) by (eapply MD.dig_run_stop; exact ES2').
    (* the precision and the type suffix, both cases at once *)
    set (q := (S i + length fl + length wd)%nat).
    assert (SKq : skipn q (fmt ++ [0]) = c2 :: r2).
    { unfold q. replace (S i + length fl + length wd)%nat with (S i + (length wd + length fl))%nat by lia.
      rewrite SK, <- skipn_skipn. change (skipn (length fl) sd) with sx1. rewrite EWD, skipn_app, Nat.sub_diag, skipn_all. reflexivity. }
    assert (EXT : exists pdo c4 u n, pseg q pdo c4 /\ skipn (q + plen pdo) (fmt ++ [0]) = u /\ u <> [] /\ c4 = hd 0%Z u
                              /\ MD.conv_ok u (PM.d_ty d) n (PM.d_t d) /\ sr = skipn n u /\ (0 <= pval pdo <= 2147483647)%Z
                              /\ c2 = pc2 pdo c4).
    { destruct ALT as [(E46 & (c3 & r3 & ER2 & N42b) & VP & XP & EP & n & CO & ESR) | (N46 & XP & EP & n & CO & ESR)].
      - exists (Some (MD.dig_run r2)), (hd 0%Z (skipn (length (MD.dig_run r2)) r2)), (skipn (length (MD.dig_run r2)) r2), n.
        assert (Eu : r2 = MD.dig_run r2 ++ skipn (length (MD.dig_run r2)) r2) by apply MD.dig_run_app.
        assert (UNE : skipn (length (MD.dig_run r2)) r2 <> []) by (destruct CO as [(_ & ? & -> & _)|[(_ & ? & -> & _)|(_ & ? & -> & _)]]; discriminate).
        subst c2. cbn [plen pseg pval pc2].
        split; [|split; [|split; [exact UNE|split; [reflexivity|split; [exact CO|split; [exact ESR|split; [|reflexivity]]]]]]].
        + split; [|split; [apply MD.dig_run_digits | exact VP]].
          apply (seg_of_skipn _ _ (tl (skipn (length (MD.dig_run r2)) r2))). rewrite SKq. cbn [app].
          destruct (skipn (length (MD.dig_run r2)) r2) as [|c4 u'] eqn:EU; [congruence|]. cbn [hd tl]. rewrite <- app_assoc. cbn [app].
          rewrite <- Eu. reflexivity.
        + replace (q + S (length (MD.dig_run r2)))%nat with (length (MD.dig_run r2) + (1 + q))%nat by lia.
          rewrite <- skipn_skipn, <- skipn_skipn, SKq. reflexivity.
        + split; [apply dval_mono; [apply MD.dig_run_digits | lia] | exact VP].
      - rewrite ES2' in CO, ESR. exists None, c2, (c2 :: r2), n. cbn [plen pseg pval pc2]. rewrite Nat.add_0_r.
        split; [split; [apply (seg_of_skipn _ _ r2); rewrite SKq; reflexivity | exact N46]|].
        split; [exact SKq|]. split; [discriminate|]. split; [reflexivity|]. split; [exact CO|]. split; [exact ESR|]. split; [lia|reflexivity]. }
    clear ALT.
    destruct EXT as (pdo & c4 & u & n & PS & SKr & UNE & Ec4 & CO & ESR & PV & Ec2).
    destruct (conv_ok_shape _ _ _ _ _ CO ESR) as [Hn Eu].
    set (t := PM.d_t d) in *.
    pose proof (MD.conv_ok_char _ _ _ _ _ _ _ _ CO eq_refl CP) as CLS.
    assert (TC : MD.sconvc t \/ iconvc t) by (unfold MD.sconvc, MD.iconvc, iconvc in *; tauto).
    destruct (tconv_facts t TC) as (JZt & N108 & N104 & Rt & N42t & N46t & N36t & NDt).
    (* the byte after the precision: 'l' or the conversion *)
    assert (C4F : (c4 = 108 \/ c4 = t)%Z) by (rewrite Ec4, Eu; destruct (n - 1)%nat as [|[|]]; cbn; tauto).
    assert (C4N : ~ (48 <= c4 <= 57)%Z /\ c4 <> 42%Z /\ c4 <> 0%Z /\ c4 <> 36%Z) by (destruct C4F as [->| ->]; lia).
    assert (C2N : ~ (48 <= c2 <= 57)%Z /\ c2 <> 42%Z /\ c2 <> 0%Z /\ c2 <> 36%Z)
      by (rewrite Ec2; destruct pdo; cbn [pc2]; first [ (pcgH_keep_arith; lia) | lia ]).
    (* the byte after the flags: a width digit or c2 *)
    assert (SK1 : skipn (S i + length fl) (fmt ++ [0]) = c1 :: r1) by (rewrite SK; exact ES1).
    assert (NC1 : nth_error (fmt ++ [0]) (S i + length fl) = Some c1)
      by (rewrite <- (Nat.add_0_r (S i + length fl)), <- nth_error_skipn, SK1; reflexivity).
    assert (HS1 : MD.is_flagc c1 = false) by exact (MD.flag_run_stop sd c1 r1 ES1).
    assert (Ewd : MD.dig_run sx1 = wd) by reflexivity.
    assert (ESX : sx1 = c1 :: r1) by exact ES1.
    clearbody fl sx1 wd.
    assert (C1N : c1 <> 0%Z /\ c1 <> 36%Z /\ c1 <> 42%Z /\ (0 <= c1 < 256)%Z).
    { destruct (fmt0_range _ _ NC1) as [R _].
      rewrite EWD in ESX. destruct wd as [|d0 wd'].
      - cbn in ESX. injection ESX as <- _. first [ (clear - R C2N; lia) | lia ].
      - cbn in ESX. injection ESX as <- _. inversion WDD; lia. }
    assert (NF1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte c1 B_FLAGS = None).
    { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte c1 B_FLAGS) eqn:EF; [|reflexivity]. exfalso.
      pose proof (proj2 (flag_find c1 ltac:(lia)) ltac:(rewrite EF; discriminate)) as HF. congruence. }
    (* the byte after the '%', and ASan's n$ test *)
    assert (HSD : exists c1h sdr, sd = c1h :: sdr) by (destruct sd as [|c1h sdr]; [rewrite ESX in EFL; destruct fl; cbn in EFL; discriminate EFL | eauto]).
    destruct HSD as (c1h & sdr & ESD).
    assert (C1H : c1h <> 37%Z /\ c1h <> 0%Z /\ (0 <= c1h < 256)%Z /\ ((48 <= c1h <= 57)%Z -> fl <> [] -> c1h = 48%Z) /\ (fl = [] -> c1h = c1)).
    { rewrite ESD in N3737. apply Z.eqb_neq in N3737. rewrite ESD, ESX in EFL.
      destruct fl as [|f fl'].
      - cbn in EFL. injection EFL as <- _. clear - N3737 C1N. repeat split; try lia; intros; congruence.
      - cbn in EFL. injection EFL as <- _. inversion FLF as [|? ? Hf _]; subst.
        pose proof (MD.flagc_cases _ Hf) as FC0. clear - N3737 FC0. repeat split; try lia; intros; congruence. }
    assert (SEGP : seg i [37%Z; c1h]).
    { apply (seg_of_skipn _ _ sdr). rewrite (skipn_nth_cons _ _ _ H37), <- ES2, ESD. reflexivity. }
    assert (NDS : (48 <= c1h <= 57)%Z -> exists ds c, seg (S i) (ds ++ [c]) /\ ds <> [] /\ Forall (fun d => 48 <= d <= 57)%Z ds
                                    /\ ~ (48 <= c <= 57)%Z /\ c <> 36%Z /\ (dval 0 ds <= 2147483647)%Z).
    { intros DG. exists (MD.dig_run sd).
      pose proof (MD.dig_run_app sd) as EDS.
      destruct (skipn (length (MD.dig_run sd)) sd) as [|c rr] eqn:ER.
      - exfalso. rewrite app_nil_r in EDS.
        assert (Hin : In c2 (MD.dig_run sd)) by (rewrite <- EDS, EFL, EWD; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
        pose proof (proj1 (Forall_forall _ _) (MD.dig_run_digits sd) c2 Hin) as Hc. cbv beta in Hc.
        unfold PM.is_digit in NDc2. rewrite (proj2 (Z.leb_le 48 c2) ltac:(clear - Hc; lia)), (proj2 (Z.leb_le c2 57) ltac:(clear - Hc; lia)) in NDc2. discriminate.
      - exists c. split; [apply (seg_of_skipn _ _ rr); rewrite <- ES2, <- app_assoc; exact EDS|].
        split; [rewrite ESD; cbn [MD.dig_run]; unfold PM.is_digit;
                rewrite (proj2 (Z.leb_le 48 c1h) ltac:(clear - DG; lia)), (proj2 (Z.leb_le c1h 57) ltac:(clear - DG; lia)); cbn; discriminate|].
        split; [apply MD.dig_run_digits|].
        split. { pose proof (MD.dig_run_stop _ _ _ ER) as Hd. unfold PM.is_digit in Hd. intros [H1 H2].
                 rewrite (proj2 (Z.leb_le 48 c) H1), (proj2 (Z.leb_le c 57) H2) in Hd. discriminate. }
        split.
        + rewrite EFL in ER. destruct (MD.dig_run_flags_stop _ _ _ _ FLF ER) as [HF|HF].
          * exact (MD.flagc_not36 _ HF).
          * rewrite Ewd, EWD, skipn_app, Nat.sub_diag, skipn_all in HF. cbn in HF. injection HF as <- _. clear - C2N. lia.
        + rewrite EFL. pose proof (MD.dval_dig_run_flags fl sx1 FLF) as HB. rewrite Ewd in HB.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.FmtFp.INT_MAX in VW. clear - HB VW. lia. }
    (* where the directive ends *)
    assert (PE : (q + plen pdo + (n - 1) + 1 = length (fmt ++ [0%Z]) - length sr)%nat).
    { pose proof (length_skipn (q + plen pdo) (fmt ++ [0%Z])) as LK. rewrite SKr, Eu, length_app, repeat_length in LK.
      cbn [length] in LK. clear - LK Hn. lia. }
    assert (SEGF : seg (S i) (fl ++ [c1])).
    { apply (seg_of_skipn _ _ r1). rewrite <- ES2, EFL, ESX, <- app_assoc. reflexivity. }
    assert (FLB : Forall (fun f => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte f B_FLAGS <> None) fl).
    { eapply Forall_impl; [|exact FLF]. intros f Hf. apply flag_find; [pose proof (MD.flagc_range _ Hf); lia | exact Hf]. }
    assert (SEGW : seg (S i + length fl) (wd ++ [c2])).
    { apply (seg_of_skipn _ _ r2). rewrite SK1, <- ESX, EWD, <- app_assoc. reflexivity. }
    assert (SEGL : seg (q + plen pdo) (repeat 108%Z (n - 1) ++ [t])).
    { apply (seg_of_skipn _ _ sr). rewrite SKr, Eu, <- app_assoc. reflexivity. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.FmtFp.INT_MAX in VW.
    eapply (L_pct Q mc i c1h aq); [exact IV | exact DIR | exact SEGP | clear - C1H; lia | clear - C1H; lia | exact NDS | ].
    intros mc1 IV1 DIR1. intros. unfold lregs. zs.
    replace (FMT + Z.of_nat i + 1)%Z with (FMT + Z.of_nat (S i))%Z by lia.
    replace (Z_to_bv 64 (FMT + Z.of_nat i)) with (Z_to_bv 64 (FMT + Z.of_nat (S i) - 1)) by (f_equal; lia).
    eapply (L_flags Q mc1 _ fl (S i) c1 aq); [exact IV1 | exact DIR1 | reflexivity | exact SEGF | exact FLB | exact NF1 | clear - C1N; lia |].
    intros.
    eapply (L_wid Q mc1 (S i + length fl) wd c2 (FMT + Z.of_nat i) aq);
      [exact IV1 | exact DIR1 | exact SEGW | exact WDD | clear - C2N; lia | clear - C2N; lia | exact VW |].
    intros mc2 fw IV2 DIR2. intros. rewrite Ec2.
    eapply (L_prc Q mc2 q pdo c4 fw (FMT + Z.of_nat i) aq); [exact IV2 | exact DIR2 | exact PS | clear - C4N; lia | clear - C4N; lia |].
    intros mc3 IV3 DIR3. intros.
    eapply (L_lenc Q mc3 (q + plen pdo) (n - 1) t fw (Z_to_bv 64 (pval pdo)) (FMT + Z.of_nat i) aq);
      [exact IV3 | exact DIR3 | clear - Hn; lia | exact SEGL | exact JZt | exact N108 | exact N104 | exact Rt |].
    intros mc4 IV4 DIR4. intros.
    rewrite <- PE in K.
    destruct CLS as [(Ept & En1 & St) | (Npt & It)].
    - (* %s: the string, from the va cell *)
      destruct (MD.conv_pieces_arg _ _ _ _ CP) as [[_ (s & ->)] | [Hty _]]; [| exfalso; unfold MD.int_ty in Hty; rewrite Ept in Hty; unfold PM.T_PTR, PM.T_INT, PM.T_UINT, PM.T_LONG, PM.T_LLONG, PM.T_ULONG, PM.T_ULLONG in Hty; clear - Hty; lia].
      cbn [pc_argH] in PA.
      (* both cases of pc_strH as one fact: below 2^47, off the frame window, its footprint *)
      assert (PAX : bytes_at asegs m (bv_unsigned w) (zb s ++ [Z_to_bv 8 0]) /\ Forall (fun c => 0 < c < 256)%Z s
                    /\ (65536 <= bv_unsigned w)%Z /\ (bv_unsigned w + zlength s + 1 <= 2^47)%Z
                    /\ (bv_unsigned w + zlength s + 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.StdioFiles.GLOBALS_TOP \/ bv_unsigned sp <= bv_unsigned w)%Z
                    /\ rng RNG (bv_unsigned w) (zlength s + 1) /\ (zlength s + 1 <= 2^40)%Z
                    /\ exists RLO RHI, shclean m (bv_unsigned w) (bv_unsigned w + zlength s + 1) RLO RHI
                                     /\ rng RNG (shad RLO) (shad RHI - shad RLO)).
      { destruct PA as [(BY & FC' & A0' & AH' & X)|(BY & FC' & KH' & SPC & AH' & LN' & RW' & X)].
        - split; [exact BY|]. split; [exact FC'|]. split; [exact A0'|].
          split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.StdioFiles.GLOBALS_TOP in AH'; lia|]. split; [left; exact AH'|].
          split; [eapply rng_sub'; [exact RI| unfold zlength, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.StdioFiles.GLOBALS_TOP in *; lia]|].
          split; [unfold zlength, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.StdioFiles.GLOBALS_TOP in *; lia| exact X].
        - split; [exact BY|]. split; [exact FC'|]. split; [unfold KHIGH in KH'; lia|].
          split; [exact AH'|]. split; [right; exact SPC|]. split; [exact RW'|].
          split; [lia| exact X]. }
      destruct PAX as (BYs & FCs & A0s & AHs & SEPs & RWs & LNs & RLO & RHI & SHs & RRs).
      unfold MD.sconvc in St. subst n. cbn [Nat.sub lmb Nat.leb] in DIR4 |- *.
      pose proof IV4 as IV4'. destruct IV4' as (_ & _ & _ & _ & MU4 & WM4 & _).
      pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
      unfold zlength, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.StdioFiles.GLOBALS_TOP in *. unfold KHIGH in KLO.
      assert (VB4 : bytes_at asegs mc4 (bv_unsigned aq) (le8 w)).
      { eapply bytes_at_transport; [exact VB | exact MU4 |]. rewrite length_le8. cbn [disjoint_from]. clear - VSEP B. lia. }
      assert (BY4 : bytes_at asegs mc4 (bv_unsigned w) (zb s ++ [Z_to_bv 8 0])).
      { eapply bytes_at_transport; [exact BYs | exact MU4 |]. rewrite length_app, zb_length. cbn [length disjoint_from]. clear - SEPs B. lia. }
      assert (SH4 : shclean mc4 (bv_unsigned w) (bv_unsigned w + Z.of_nat (length s) + 1) RLO RHI).
      { eapply shclean_transport; [exact SHs | exact MU4 | exact WM4 | | lia].
        destruct SHs as (_ & (H1 & H2 & H3 & H4 & H5 & H6) & _).
        assert (SHH : (shad RHI <= 17594333495296)%Z) by (clear - H6; unfold shad, ASHOFF, KEND in *; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
        cbn [disjoint_from]. clear - SHH B. lia. }
      rewrite St in DIR4.
      eapply (L_cstr Q mc4 fw (pval pdo) (FMT + Z.of_nat i) _ _ aq w s RLO RHI);
        [exact IV4 | exact DIR4 | exact PV | exact VB4 | exact VR | exact BY4 | exact FCs | clear - A0s AHs; lia | exact RWs | exact LNs
        | exact SH4 | exact RRs |].
      intros. eapply K; eassumption.
    - (* d i u x X *)
      eapply (L_cint Q mc4 (n - 1) t fw (Z_to_bv 64 (pval pdo)) (FMT + Z.of_nat i) _ _ aq);
        [exact IV4 | exact DIR4 | clear - Hn; lia | unfold MD.iconvc, iconvc in *; exact It |].
      intros. eapply K; eassumption.
  Qed.

  (* ================================================================= *)
  (** ** the whole format: induction over printf_pieces_loop *)
  (* ================================================================= *)
  Variables (VA : Z) (slots : list word).
  Hypothesis VAB : bytes_at asegs m VA (u64s slots).
  Hypothesis SEPV : (VA + 8 * Z.of_nat (length slots) <= lo \/ bv_unsigned sp <= VA)%Z.
  Hypothesis RVA : rng RNG VA (8 * Z.of_nat (length slots)).

  Lemma slot_bytes : forall j w rest, skipn j slots = w :: rest ->
    bytes_at asegs m (VA + 8 * Z.of_nat j) (le8 w) /\ (j < length slots)%nat.
  Proof.
    intros j w rest H.
    assert (Lj : (j < length slots)%nat).
    { destruct (Nat.lt_ge_cases j (length slots)) as [L0|G]; [exact L0|]. rewrite skipn_all2 in H by lia. discriminate. }
    split; [|exact Lj].
    pose proof VAB as V. rewrite <- (firstn_skipn j slots), u64s_app, H in V. cbn [u64s] in V.
    apply (proj1 (bytes_at_app _ _ _ _ _)) in V. destruct V as [_ V].
    apply (proj1 (bytes_at_app _ _ _ _ _)) in V. destruct V as [V _].
    rewrite u64s_length, length_firstn in V. replace (Nat.min j (length slots)) with j in V by lia.
    replace (VA + Z.of_nat (8 * j))%Z with (VA + 8 * Z.of_nat j)%Z in V by lia. exact V.
  Qed.

  Lemma skipn_cons_S : forall (l : list word) j w rest, skipn j l = w :: rest -> skipn (S j) l = rest.
  Proof.
    induction l as [|x l IH]; intros [|j] w rest H; cbn in *; try discriminate.
    - injection H as _ ->. reflexivity.
    - exact (IH _ _ _ H).
  Qed.

  Lemma LOOP : forall fuel (i j : nat) (args : list PM.parg) cnt ps r,
    PM.printf_pieces_loop fuel (skipn i (fmt ++ [0%Z])) args cnt = Some (ps, r) ->
    (i <= length fmt)%nat -> pc_argsH RNG m (bv_unsigned sp) (skipn j slots) args ->
    forall mc, INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcells1 ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG POST (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + Z.of_nat i))
                              (Z_to_bv 64 (VA + 8 * Z.of_nat j)) y22 y28 y29 y30 y31)
                          F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc (seg_rom asegs)).
  Proof.
    induction fuel as [|fuel IH]; intros i j args cnt ps r HP Hi HA mc IV DIR; intros; [discriminate|].
    cbn [PM.printf_pieces_loop] in HP.
    destruct (skipn i (fmt ++ [0%Z])) as [|c s'] eqn:ES; [discriminate|].
    assert (NC : nth_error (fmt ++ [0%Z]) i = Some c) by (rewrite <- (Nat.add_0_r i), <- nth_error_skipn, ES; reflexivity).
    pose proof IV as IV0. destruct IV0 as (_ & _ & _ & _ & MU0 & _ & MI0 & _).
    destruct (c =? 0)%Z eqn:E0.
    - (* the NUL: the end of the format *)
      apply Z.eqb_eq in E0. subst c.
      assert (Ei : i = length fmt).
      { destruct (Nat.lt_ge_cases i (length fmt)) as [Lt|Ge]; [|lia]. exfalso.
        rewrite nth_error_app1 in NC by lia. pose proof (proj1 (Forall_forall _ _) FC _ (nth_error_In _ _ NC)) as H0.
        cbv beta in H0. lia. }
      subst i. eapply L_nul; [exact IV | exact DIR].
    - cbv zeta in HP.
      pose proof (MD.lit_run_app (c :: s')) as ELR.
      pose proof (MD.lit_run_chars (c :: s')) as LITC.
      set (lit := PM.lit_run (c :: s')) in *.
      destruct (skipn (length lit) (c :: s')) as [|cx sx] eqn:ES1; [discriminate|].
      destruct ((cx =? 37)%Z && match sx with [] => true | c2 :: _ => (c2 =? 37)%Z end)%bool eqn:EPP; [discriminate|].
      assert (SEGL : seg i lit) by (apply (seg_of_skipn _ _ (cx :: sx)); rewrite ES; exact ELR).
      destruct (0 <? zlength lit)%Z eqn:EL.
      + (* a literal run, then the rest *)
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.FmtFp.INT_MAX - cnt <? zlength lit)%Z; [discriminate|].
        destruct (PM.printf_pieces_loop fuel (cx :: sx) args (cnt + zlength lit)) as [[ps' r']|] eqn:HP'; [|discriminate].
        assert (SKL : skipn (i + length lit) (fmt ++ [0%Z]) = cx :: sx)
          by (rewrite Nat.add_comm, <- skipn_skipn, ES; exact ES1).
        assert (Hil : (i + length lit <= length fmt)%nat).
        { destruct (Nat.le_gt_cases (i + length lit) (length fmt)) as [Le|Gt]; [exact Le|exfalso].
          destruct (nth_error lit (length fmt - i)) as [x|] eqn:EX; [|apply nth_error_None in EX; lia].
          pose proof (SEGL _ _ EX) as HX. replace (i + (length fmt - i))%nat with (length fmt) in HX by lia.
          rewrite nth_error_app2, Nat.sub_diag in HX by lia. cbn in HX. injection HX as <-.
          pose proof (proj1 (Forall_forall _ _) LITC _ (nth_error_In _ _ EX)) as H0. cbv beta in H0. lia. }
        eapply (L_skip POST mc (length lit) (Z.of_nat i) (Z_to_bv 64 (VA + 8 * Z.of_nat j))); [exact MI0 | exact MU0 | lia | lia | |].
        { intros j0 c0 Hj Hc0.
          destruct (nth_error lit (j0 - i)) as [x|] eqn:EX; [|apply nth_error_None in EX; lia].
          pose proof (SEGL _ _ EX) as HX. replace (i + (j0 - i))%nat with j0 in HX by lia.
          rewrite nth_error_app1 in HX by lia. rewrite Hc0 in HX. injection HX as ->.
          pose proof (proj1 (Forall_forall _ _) LITC _ (nth_error_In _ _ EX)) as H0. cbv beta in H0. lia. }
        intros. replace (Z.of_nat i + Z.of_nat (length lit))%Z with (Z.of_nat (i + length lit)) by lia.
        eapply (IH (i + length lit)%nat j args (cnt + zlength lit) ps' r'); [rewrite SKL; exact HP' | exact Hil | exact HA | exact IV | exact DIR].
      + (* a directive: the '%' *)
        assert (LIT0 : lit = []).
        { destruct lit as [|x l']; [reflexivity|]. exfalso. unfold zlength in EL. cbn [length] in EL. apply Z.ltb_ge in EL. lia. }
        rewrite LIT0 in ES1. cbn [length skipn] in ES1. injection ES1 as <- <-.
        assert (C37 : c = 37%Z) by (destruct (MD.lit_run_nil _ _ LIT0) as [Ec|Ec]; [apply Z.eqb_neq in E0; congruence | exact Ec]).
        subst c.
        destruct (PM.parse_dir s') as [[d sr]|] eqn:PD; [|discriminate]. destruct args as [|a args']; [discriminate|].
        destruct (PM.conv_pieces cnt d a) as [[ps1 cnt']|] eqn:CP; [|discriminate].
        destruct (PM.printf_pieces_loop fuel sr args' cnt') as [[ps' r']|] eqn:HP'; [|discriminate].
        cbn [pc_argsH] in HA. destruct (skipn j slots) as [|w rest] eqn:ESJ; [destruct HA|]. destruct HA as [PA HA'].
        destruct (slot_bytes j w rest ESJ) as [VBj Lj].
        assert (SS : skipn (S i) (fmt ++ [0%Z]) = s') by (rewrite <- MD.skipn_tl, ES; reflexivity).
        pose proof (bytes_at_bound _ _ _ _ VBj) as VBb. rewrite length_le8 in VBb.
        assert (VSj : bv_unsigned (Z_to_bv 64 (VA + 8 * Z.of_nat j)) = (VA + 8 * Z.of_nat j)%Z) by (apply unsigned_lit; lia).
        cbn [andb] in EPP. rewrite Z.eqb_refl in EPP. cbn [andb] in EPP.
        eapply (L_dir POST mc i d sr cnt a (ps1, cnt') w (Z_to_bv 64 (VA + 8 * Z.of_nat j)));
          [exact IV | exact DIR | exact NC | rewrite SS; exact EPP | rewrite SS; exact PD | exact CP | exact PA
          | rewrite VSj; exact VBj | rewrite VSj; clear - SEPV Lj; lia | rewrite VSj; eapply rng_sub'; [exact RVA | clear - Lj; lia] | ].
        intros mc' dcs' IV' DIR' SZ'. intros.
        rewrite VSj.
        (* the end of the directive *)
        destruct (MD.parse_dir_skipn _ _ _ PD) as [k Ek].
        assert (S3NE : sr <> []) by (intros ->; destruct fuel; discriminate).
        assert (Ls3 : length sr = (length (fmt ++ [0%Z]) - (k + S i))%nat) by (rewrite Ek, <- SS, skipn_skipn; apply length_skipn).
        assert (Lk : (k + S i <= length (fmt ++ [0%Z]))%nat) by (destruct sr; [congruence|]; cbn in Ls3; lia).
        assert (Ei' : (length (fmt ++ [0%Z]) - length sr = k + S i)%nat) by lia.
        assert (SKi' : skipn (length (fmt ++ [0%Z]) - length sr) (fmt ++ [0%Z]) = sr) by (rewrite Ei', <- skipn_skipn, SS; symmetry; exact Ek).
        assert (Hi' : (length (fmt ++ [0%Z]) - length sr <= length fmt)%nat).
        { destruct sr; [congruence|]. cbn [length] in *. rewrite length_app in *. cbn [length] in *. lia. }
        replace (VA + 8 * Z.of_nat j + 8)%Z with (VA + 8 * Z.of_nat (S j))%Z by lia.
        eapply (L_next mc' dcs' (Z.of_nat (length (fmt ++ [0%Z]) - length sr)) _); [exact IV' | exact DIR' | exact SZ' | lia | ].
        intros Hlt. intros. eapply L_head; [exact IV' | exact DIR' | exact SZ' | ].
        intros mc'' IV'' DIR''. intros.
        eapply (IH _ (S j) args' cnt' ps' r'); [rewrite SKi'; exact HP' | exact Hi' | rewrite (skipn_cons_S _ _ _ _ ESJ); exact HA' | exact IV'' | exact DIR''].
  Qed.

  (** printf_common from its entry *)
  Variables (args0 : list PM.parg) (ps0 : list (list Z)) (r0 : Z).
  Hypothesis PP : PM.printf_pieces (fmt ++ [0%Z]) args0 = Some (ps0, r0).
  Hypothesis PA0 : pc_argsH RNG m (bv_unsigned sp) slots args0.
  Hypothesis A2 : a2 = Z_to_bv 64 VA.

  Lemma PCG_main :
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (Z_to_bv 64 AddrAU.f__ZL13printf_commonPvPKcS_) fc None m (seg_rom asegs)).
  Proof.
    apply L_entryG. intros HL mc dj IV DIR. intros.
    eapply L_head; [exact IV | exact DIR | reflexivity |]. intros mc' IV' DIR'. intros.
    rewrite A2. replace (Z_to_bv 64 VA) with (Z_to_bv 64 (VA + 8 * Z.of_nat 0)) by (f_equal; lia).
    replace (FMT + 0)%Z with (FMT + Z.of_nat 0)%Z by lia.
    eapply (LOOP (length (fmt ++ [0%Z])) 0 0 args0 0 ps0 r0); [exact PP | lia | exact PA0 | exact IV' | exact DIR'].
  Qed.
End PCW.

(** D6A/PcgHStmtA's contract of printf_common: a %s string in the image or in HighMem *)
Theorem pcg_proofH : pcg_stmtH.
Proof.
  unfold pcg_stmtH. intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m lo A VA fmt slots args ps r A1 A2 PSTR P1 PP FPC VAB PCA SEPV VA0 VAHI MI ST LO KH ENV RI RSTK RVA.
  destruct PSTR as (FB & FC & A0 & AH & FRLO & FRHI & FSH & RFS).
  destruct ENV as (GOT & _ & SHB & _ & LAY & _).
  unfold PCG_STK, zlength, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.StdioFiles.GLOBALS_TOP in *.
  eapply PCG_main.
  all: first [ eassumption | (split; lia) | lia ].
Qed.
End CANSEC1.
