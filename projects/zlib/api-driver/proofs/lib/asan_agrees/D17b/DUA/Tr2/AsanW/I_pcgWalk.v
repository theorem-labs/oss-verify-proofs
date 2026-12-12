(*                        (                   ,                C3; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/AsanW/I_pcgWalk.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/AsanW/I_pcgWalk.v (0 replay
   lines), with r2 names for the 11-15 image literals the relabel left (                             , pairs in my asanw/):
   the image top         = AddrA.img_hi (five "inside the image" bounds); the flag string         (UNMAPPED-NOSYM) =
   addr! S_FLAGS (my I_printf_lib, by content); the pc        of a stop pattern = AddrA.f_<internal_strchr> (its entry);
   one stop pattern's pc printf_common + 0x10c evaluated once by vm_compute (a relabelled sum never matches the stepped pc).
   Then                  (38 sums under addr!) and                  (five `do 6..16 zstep.` -> runs of <= 4); three whole-context
   lias prefixed by `clear -` of the facts they use (     item 2: SHH, C2N, C1N), same assertions.
   printf_common and internal_strnlen are "equal" in                      Same names. *)
(* reloc14 9985d28dc5a204cac3609ab160ffef55 *)
(* mmap-port ((d), printf_common on ASan): the walk of ASan's printf_common(ctx, format, aq) ([a1115]) on any format
   Common/PrintfL models, piece by piece, for I_printf_commonGP: the entry (strlen, the read check of the format and
   its NUL on all three paths: the two shadow words, the shadow bytes, __asan_region_is_poisoned), the loop head
   (memset of the directive), the literal run, the end of the format and the epilogue. Built on u2's
   AsanW/I_printf_common (whose lemmas cover a format of at most 62 bytes with one directive and no flags); this file
   takes any length. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import StrFun Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import RtCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AsanW Require Import ShadowTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_irt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_rip. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import I_printf_lib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import I_atoll.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require I_pcgModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import I_printf_commonG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_I_pcgWalk () := KReplay.lz_vm "#%aMI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib3Mem7mem_invC<!siT4D17b3DUA3Tr25AsanW4AImg5asegs!tbZ5Frame3stkC56Stdlib6ZArith6BinInt1Z3addC!we@;bv_unsigned!wl>Z03!wGG1!uAV4LibA6Shadow:unpoisoned!uJ<6of_natC!xY<lengthI!uC?!zO?Z02!y;^5wr_at!u}WSpec9AsanEmbed4sha!uz=3sub!tsZ4Step8rw_cellsK!vd;4list02I!zYZCells4cell00K!sje1!{'A7Z_to_bv!uDB1!xd@1C>!~6g9I_pcgWalk7CANSEC13PCW2FK!t,~W5BL_ok!u7~W2BL!#6[15Logic3and00!#5ih9Stdio_kit6hull64!#3Ta7app_blk!sm[5ExecF4evtF!|{Z6MState2MS!#82`mkRK!#:yB!#4dZ8PropExec7seg_rom!#3|;2le!xr82eq00!#7V<modulo!x:b4KEND!vc`:munch_refl!#>e;4prod!#8l-!sF81!tV`5!tV$!uAawmono!uA$!tYa!sn$C!xB78eq_ind_r!#9z<div!sC=pow!sC<7div_mod!tG83not!s}=mul!sC<=mod_pos_boun!#<&<2lt!siAneg!si25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL4!tA&4Znat5Nat2Z9is_nonneg!tf<>pow!uQ$!sN%!}<84True!}>>:pow!sf+!sJ&9micr!u,$:ZM!s1';!s_%!yc$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK2!~2<3nat!sEC!t5L5!sOK7!vvN2!sRN1I!#A:@!x>76VarMap1t!x08!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!v[C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x^8!t|37!sJF4K!uHL1!{Q>5PExpr!zDF3Op2!#Fe-!us8!t8F2!sIE3!sIE5!t~I5!spE!w2G!t<J3!yP<8B!sq&!sH6!|}-CZ!sT$Checker_soundK!#AM:!}E>bool!#?Q>!sF$1!tZA=!tZ0!sR6!}7&4f!{z5!ts%5Fals!#9,>6shift!#>E<?!sF%_div_pow2!tS69SatDivModCZ_mod!#9|%!#;;&!#Hl_8rng_sub'!y[E4!t8a3rn!tz]StepF<sf_evtF_stepK!#^tC!#RSAD!#RS%_obligation_1K!#`a95Riscv5Instr5instr08!sRHaluop0!s~B7Prelude4tree02!sSO1!#LFC1C!#c,X:fetch_word!|sB2!t0Z8is_ecallI!w<M0C!v;ADecodeC:d!s-$_any!#O=Z!z1$ast8sf_congTK!u\Y>!#fm&result!wV=!u8%3Sem5alu64C!xuIsext!#KI;trans!#R7b8alu_addi!#^q^D!#dT&_!}-'ad!#8F8!#HW$1!u+c6v_xori!~cA9bv_!te%!#7G;4lxor!t[Z7ZBridgeBinr64!#gO'_lit!sxb6zr_lit!#=nE3!#a2Abv_wrap!#4|M6!yghxori!#6mM5!sRG;branch_cond05!|OI6bv_ltu!#3,j!#9lA6!{_%!t<c<sf_!ub&pc!~\86!#W#$!#Ua<ltb!#@C<ltb_l!#3]89False!t&@!se$ge!}xfaddi!#6-D2w!#tFZ!#b?%6w0!|\%!yyR6!#pT;4negb!v^85proj!#En+4Bool!s'$=negb_true_iff!tZT2!{UMeq!xi=3!sC?7eqb_neq!uO87f_equa!#\O<7add_0_r!zn<sy!#dk<9add_assoc!xYa;lit_add!x^K!#4,%3!}hc:sf!#<|$MR!sqc7sf_btgt!v#a<!#:+a!#Jc-evtF_cut!#o-h5F_rip8rip_pos!s{uspe!y[W!#yX16ASHOFF!vX[!#k^%8shad_div!x;[ExElim:ex_elim_15!#5`aret_p!|r[9LiaTuning9zify_done!#@1E6!#o}8or!$,F\Tac5dfact!sg^>call_ctx_introI!sp]4ibnd!#}`[!sh,1!#GW73an!#pc\3Tac6ibs_ok!sh^8!vI'!sjZ!#p^$?wr_at!#5}$por!x&_F!$'$&!st,!#HD]!tm%;!#uX$!#Mj^!so%<!so%weaken!|-F!#v/`7outside!sk`6sub_fp!v^a!#vu$!v^_!#=[&!#4T$_even!#A_S!#BZ6>negb_f!#FX$ff!#FX<eqb_eq!u4Z!#~i+v_auipc!#alA!#z<Z4StepF!#Sw6_r!#RnDconcat!uYdb!uY%!#BBM!#sK,5Lists7ListDef6Forall02!#g4;3nat!#8{W!#@T,6acc_in!sk\!w;$=rng_acc_litZ'!uGC!#iU,!sG90!v]N6!sRHmsize!#fJW3!#EZ-?sf_install_loa!$@tA:bv_extract!$8R=N!#c2L6BvBase@le_bytes_to_wordI!#P:C4core!vvC!sO,1!#MlH9bvmap_set!vwgload8_direc!svd=sf_addr_ztobv!~4c9b_addsex!tfd7sf!$0OZ!|}-Aeff_fp!vP$!#C+$!xGE3eff!$GP\!tF%;sf!~D$conv!v$c6!wh$4!wac5!#\G_!#7]'!#fj%!#3~M:!tBc6v_srli!#b`M7!#j:Iz!zg^!#c3/!tnL!v1%9!v1fandi!#hc=and!vON:!u|h!ta$!soY!#i-&A!#Vt-_la!#a|=9mod_smal!#\@<4ones!sg=land_!sI$!~KZ!#TS%=s!s,$_probe8!#W6h7RtCells=no_image_asan!$Cf9x!#uN<!$[sBov_read!#;m$!x'Z3Mem2wa!sd^3le8!#hY=eb!t&^8load_u6!#@bc<!#<i%_goal!|?c4v_o!$CC=lor!}uN!#3Vdalu_!#tuc6zr_l!sld7zr_word!}KbC!$]B+_check_!syd4sval!sjb:sval_ran!#of[!|>$sx!{y_Asext!#H@&!~Y$!#J:M!#|hfsltu!{c=b2z!yZb:!t1%_b2z!|UN5!uPc!#>J$!#x|]!#C3,sl!#~Bb;zr_lan!$#5f9!t^$!vmR!#F1c7!vm&!#4Ee!yi]!#Gg/nd!#53e!$+_]!#HV1!#|R>to!$kM?7nat_ind!$>N5;ZifyClasses7rew!#^0?3max!sjB5mkrel!#xb8iff!#w}6!$T,,7inj!tP$!t3Dapp!sK68ZifyInst@!$nW$_!v7%_eq!uJ<8max!#rd[!#8:,B!#9y,full_rd!u_>8inj_succ!#8f^z!#8f`z!#8f2!yV<3snd!sC=fst!wvB;!yo&_re!#S$V!$h`&!w-$Tac8aip_zer!$cNb9land7_mo!#>jb8sxb_!#>nY6Common6StrFun?land_align_down!#40a<zb_lxor!#Lg$!$nQ}3INV!$sbe2!sjf4!sjf5C!#eb:repeat!#NY2Peano2le00!w'~W3seg!}==app!$%Tkirt9fin!#P8$!s|i<I_printf_lib5B_JZT!uB23Nat3add!va~W3lmb!$xK~5lr!%+s]!z@$:!#zI$size!#97=6inj_le!uB~W8seg_cons!#8+'!{r%4List9nth_error!tQ~W7fmt_rdZ!#7FZ!#ew$D!tz+_some!$mg%!}y9t!uc7:!%-E$_app!wYD!#;RB6mkapp2!sn+5!sm$8!tM$Na!{k,!#A[Aadd!~Lo<istrchr!$5{p!t#/!#BAY!#@<&8!#r9$at!#4<u9jz!#A7$s!t'v7jzt_no!#KXZ!$7:%9!$7:&3!wco;!wc're!%:Waiv!${D`B!$0q4!sv`=disjoint_from!#ktM7!#e2Y<write_to_mem!#OWZ!#b[&@!#|?,store!#{QQ=Z_to_!#{V&!t\g!tT$!#y}j!#u;$!#vtaB!#x<%!th$!#x=$!tfZ4Step>!z?+!#8l$!sq^D!%E2%!ti&c!wK_!sw$A!tj+!sx%!$<L[!#?G$5csize!si`7cell_!$27[!sk%6!v8e!w|,!}5$!t]`8!uJ$up!xj[3Mem!#>g&le8!sl[Tac?!yO&!$D[&!sq^5ib!$Bk`9!tZ+!sk^!#8++frame!#c&]9StoreFast@!sz2n!tn^6wds_ok!$Hc]5wdesc!$Hd_!si&!$HJ^>!$D:%rite_w!{/[!$B?/!|f_!ws,;stk!te&n!$r?Z!#5Ra!#yp%1C3!$9S$7tactics<!$\X%_help!#4:^=wa_of!$AW&!sp_D!#8>3!#6i\!#5}$!sn%!#Gi$1'!sqZ!$8U/!sx%goa!#fj88!#`|$fl!#L|A3inj!#fF>7Inj_Z_Z!%'[9x01C=!uCT!#Q5G8le1_lit!#7oV!#`b%:!%Lr$pure=!$-i-8!#S9~!#N/'none".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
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

Module PM := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.
Module MD := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.I_pcgModel.

Section CANSEC1. Context {rc : runConstT}.
Lemma le1_lit8 : forall z, (0 <= z < 256)%Z -> le1 (Z_to_bv 64 z) = [Z_to_bv 8 z].
Proof. intros z Hz. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 z Hz) at 1. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.le1_zxb (Z_to_bv 8 z)). Qed.
Local Ltac mem_after_store ::= cbv beta; try rewrite le1_unsigned8; try (rewrite le1_lit8 by lia); mem_after_store_fast.

(** format_get_value_size(c, lm, 1) ([a1115]) for c in "diouxXn" and lm[0] = 'l': 8 (u2's fgvs_spec is lm[0] = 0: 4) *)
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
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte c B_DIOUX = Some idx -> (0 < c < 256)%Z ->
  rw_cells asegs m LM [C1 (Z_to_bv 8 108)] -> (bv_unsigned sp <= LM)%Z -> (LM < 2^64)%Z ->
  rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG LM 1 ->
  evtF asegs RNG (fgvs_post8 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 LM) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f__ZL21format_get_value_sizecPKcb) fc None m (seg_rom asegs)).
Proof.
  intros until LM. intros MI ST LO HF CR LMC SEP LMH RSTK RI RLM.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption).
  assert (RSTK' : rng RNG (bv_unsigned sp + -32) 32) by (eapply rng_sub'; [exact RSTK| lia]).
  carve_frame 32%nat ST.
  do 4 zstep. do 4 zstep. do 3 zstep. zstep.
  call istrchr_spec; [ eassumption | apply dioux_bytes; assumption | exact dioux_noz | reflexivity | exact CR
                     | rewrite unsigned_lit by lia; eapply rng_sub'; [exact RI | cbn; lia] | ].
  unfold istrchr_res. rewrite HF. rewrite unsigned_lit by (unfold S_DIOUX; lia).
  zstep. if_cases K1; zify_cond K1.
  { exfalso. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte_Some in HF. destruct HF as [HF _]. cbn in HF.
    change 18446744073709551615%Z with (Z.ones 64) in K1. rewrite Z.land_ones in K1 by lia. rewrite Z.mod_small in K1 by lia. lia. }
  clear K1. zstep. cbv beta. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zstep. zstep. zstep.
  try if_litF.
  do 4 zstep. do 2 zstep. try if_litF.
  do 4 zstep. do 3 zstep.
  release_frame FR ST (bv_unsigned sp). finish.
Qed.

(** __sanitizer::internal_strnlen(s, k) ([a1115], a leaf), k >= 1, on a NUL-terminated string: min(|s|, k) *)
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
          F (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer16internal_strnlenEPKcm + 0xc))) fc None m (seg_rom asegs)).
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
          F (Z_to_bv 64 AddrA.f__ZN11__sanitizer16internal_strnlenEPKcm) fc None m (seg_rom asegs)).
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
        F (Z_to_bv 64 AddrA.f__ZN11__sanitizer16internal_strnlenEPKcm) fc None m (seg_rom asegs)).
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
  Hypothesis FIMG : (65536 <= FMT /\ FMT + L + 1 <= AddrA.img_hi)%Z.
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
     /\ 65536 <= FMT /\ FMT + L + 1 <= AddrA.img_hi /\ 0 <= L)%Z.
  Lemma BL_ok : BL.
  Proof.
    unfold BL. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R.
    destruct ST as (L0 & _). unfold KHIGH in KLO. lia.
  Qed.

  Lemma NOZ : Forall (fun b : byte => bv_unsigned b <> 0%Z) (zb fmt).
  Proof.
    unfold zb. apply Forall_map. eapply Forall_impl; [|exact FC]. intros c Hc. cbv beta in *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. lia.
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

  (** the epilogue, [a1115]: any directive cells *)
  Lemma L_exit : forall mc dcs, INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcs -> cells_size dcs = 40%nat ->
    forall y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31,
    evtF asegs RNG POST (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                              y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                          F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x8ec))) fc None mc (seg_rom asegs)).
  Proof.
    intros mc dcs IV DIR SZ. intros. prep IV.
    do 4 zstep. do 4 zstep. do 4 zstep. do 4 zstep.
    pose proof (stk_release _ _ _ _ _ ST1 FRL ltac:(lia)) as SK1. rewrite FRLs in SK1. norm_stk SK1 (bv_unsigned sp + -2216)%Z.
    pose proof (stk_release _ _ _ _ _ SK1 DIR ltac:(lia)) as SK2. rewrite SZ in SK2. norm_stk SK2 (bv_unsigned sp + -2176)%Z.
    pose proof (stk_merge _ _ _ _ _ SK2 STM ltac:(lia)) as SK3.
    pose proof (stk_release _ _ _ _ _ SK3 FRT ltac:(lia)) as SK4. norm_stk SK4 (bv_unsigned sp).
    replace (bv_unsigned sp + -2320)%Z with (bv_unsigned sp - 2320)%Z in MU1 by lia.
    finish.
  Qed.

  (** the read check of the format and its NUL, [FMT, FMT + L + 1), from [a1115] (strlen returned L) to [a1115]:
      L >= 64 goes to __asan_region_is_poisoned; otherwise the two shadow words, then (either nonzero) the bytes *)
  Definition FK (Q : machine_state -> Prop) (mc : word -> option byte) : Prop :=
    forall (mc' : word -> option byte) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
      munch [(bv_unsigned sp + -2320, bv_unsigned sp + -2240)] mc mc' -> wmono asegs mc mc' -> mem_inv asegs mc' ->
      stk asegs mc' lo (bv_unsigned sp + -2240) ->
      evtF asegs RNG Q (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp y5 y6 y7 sp s1 y10 y11 y12 y13 y14 y15 y16 y17
                                (Z_to_bv 64 (L + 1)) (Z_to_bv 64 FMT) s4 a2 s6 a0 (Z_to_bv 64 (bv_unsigned sp + -2184))
                                s9 s10 s11 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0xa8))) fc None mc' (seg_rom asegs)).

  Lemma fchk : forall Q (mc : word -> option byte) (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    mem_inv asegs mc -> stk asegs mc lo (bv_unsigned sp + -2240) -> unpoisoned mc FMT (FMT + L + 1) ->
    wr_at asegs mc (shad FRLO) (shad FRHI - shad FRLO) -> rt_got mc -> rt_shbase mc -> rt_layout mc ->
    FK Q mc ->
    evtF asegs RNG Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp x5 x6 x7 sp s1 (Z_to_bv 64 L) x11 x12 x13 x14 x15 x16 x17
                              s2 (Z_to_bv 64 FMT) s4 a2 s6 a0 (Z_to_bv 64 (bv_unsigned sp + -2184)) s9 s10 s11 x28 x29 x30 x31)
                         F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x5c))) fc None mc (seg_rom asegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_I_pcgWalk ()) [] "#:ISp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3p'4p'5g0000S10p-0pB1000g0017S11g001ZS12g0028S13Q!s%1g002]S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g003BS1<Q11Q12Q!sP%=O1S1>O1!tE%S1?Q1;!s%Mg003dS1@g004gS1Af?O2S1Bg0068S1CQ1Af@p,2log0079S1Dg007VS1EQ1:p,2spO2S1Fg008@S1GQ!uV78^S1HQ1H!t~&IO1!uc%J!s/%!s3%KO2S1LO4g009CS1MfAp,3FMTQ1DQ1D!s2%g00:MS1Ng00:mg00;MS1Op,3fmtO2S1PO1S1QO2S1Rg00;kS1SQ!vw$2S1TO3g00<IS1UQ1AfBg00=JS1Vp,4FRLOO1g00>QS1WQ!s:&HIO1Q!sF-O2S1X!tm$>nS1YQ1AfCQ1S!ug4!u_%3!s+'!s8+H!sA-!s;%!xa&ZO1S1[!u}'\!s,%]!v9,O1S1^!s51_g00@3S1`g00@SS1ag00AWS1bg00B[S1cQ1:!tj1H!s+7!td2H!u61!tm&dO1S1eO1S1fO1S1g!s<%h!t_/!s$42O1Q1`Q1aQ1bQ!t\9!tG2H!s>:!v;$iO1S1jO1S1kO1S1lO1S1m!tMv!vI2iO!ua$nO1S1o!t=>1S1!{k$qO1S1r!tHC!t?5!sA+!t34S1sO1S1t!s:-!uRC!sp%!s]$u!s]Q!t4-S1vO2!{y$CAS1wQ1aO1O3!s$,S1xO4Q!{k%DQ1p!t%C!s%DH!s%O!zW&yO1S1z!s2%{O1S1|O1S1}O1S1~!u=&20O1S2!uK'22!v/-!s$8S23O2S24O1S25Q!uo+S26!ue+EQ1v!ue7H!s%~!u/E!s$AS27!xq8g00CaS28O2S29O1S2:!sG&2:Q!xd0S2;O4S2<g00D?fGfFO2g00E^g00G@p,3FSHg00H_S2=Q1Mp,1m!#7b&TO3S2>Q2=g00I:!s<+!#6T%!#6g&4S2?Q2=Q1UQ1Ap,1m!#6w-Q1XO4S2@g00JQS2!#8e'TO2S2BO2S2CO2S2DO2Q2=Q2>Q2Dg00KXS2E!st$3RNGfKg00L[S2Fg00M\S2GfI!x''LO2S2Hp,2gpp,2tpfHfGfFp,2spp,2s1!sN'QO2S2IfEfDfCfBfAf@f?p,2s2!sG%!te%O2S2Jp,2s4p,2a2p,2s6p,2a0!sl'DQ1FQ!#;n/!~i/I!x'42O2S2Kp,2s9p,3s10!s+$1f>f=f<f;OOp,1F!},4H!t$4!|v5!s5%5O1S2LO1S2MO1S2N!yN1OO1S2P!s2%Q!td/S2Rp,2fcg00N]S2SQ1;O1S2TfJg00O?S2UQ1AO1O7O4f0!w[%!wd$?Q2CQ!w_/OQ2FQ2GfMQ!wJ0LfKfJ!wJ-2IfI!w_%!wG%!w?%!w1:!vN7!ww&!vN&!u4&Q2TfNQ!tz2?!zl%PGS2!zC'!xJ,W!u<$V!{%'HIO2S2X!sX&cS2YQ1Og00Q=S2Z!sc&!w]$!|m$[O2S2\Q28O3S2]!sp$YQ1OQ!sQ&HIQ!sI%^!sI&_!t;&28!{s'2S2`Q!te&HIg00Q]O2S2aO2S2bO2S2cO2S2dO2S2e!w03S!w0&Q!w01PfOfN!w01M!wE%!w8%!w0T!wh&!w05R!w0/!#F'$f0Q2WQ2e!u_$XQ2d!u'3W!u'&U!u'1TfSfR!u'1Q!u@%!u3%!u'T!uc&!u'5V!u'9!tz%=Q2]Q2c!u'3[!u'&Y!u'1XfWfV!u'1U!u@%!u3%!u'T!uc&!u'5Z!u'9!tz%=Q2_Q2b!u'3_!u'&]!u'1\f[fZ!u'1Y!u@%!u3%!u'T!uc&!u'5^!u'9!tz%=Q2`Q2a!u'3c!u'&a!u'1`f_f^!u'1]!u@%!u3%!u'T!uc&!u'5b!u'9!tz+=Q2@Q2B!u'0g!u'&e!u'1dfcfb!u'1a!u@%!u3%!u'T!uc&!u'5f!#5I2@Q2Bg00RaQ1`g00SiS2fQ1OQ1OO2S2gg00TIS2h!s9%!#:b6!#9c,!#9>$iO1S2j!#9A-kO1S2lO2S2mQ1LO4Q1wQ2gO1S2nO3S2ofiO2g00TiS2pQ2ofifiO3g00UlQ1Afj!sC$W4S2q!s5$fj!sC$X7S2r!#6q$XUS2s!#5~%g00Y2S2t!#;X&!#D`$2u!#C0&!s6&vO2S2wO2S2xQ1OQ2VQ23Q1DQ23f0O2S2yO2i201zpB0120g00YOS2z!#7}&2w!tb$Z0S2{!#7o&w!#7`%|O1S2}!s<%!#8U'Dg00ZIS2~!sN$xO2Q!#8r+!tU$30O2O3!#V<'ZfS31!t<2[MS32Q28!sW&3!#8p'Q30O2Q32Q30!sB$O2!sn+[iS34!sn/Q32!ty&2S35Q2=!s7&!si$2V!si$8!si0\PS36!si02|!uj'x!uj$!sQ+]6S37!sQ930!#:f&!sU&Q!w?%30!so$z!#;L/38Q!vv,[!vv%39O1S3:!vv-HI!ww$~!sI$s!sg1;O2Q2^!vq,S3<Q!vo&!sJ+!uq%8!s4&>!vm,2^O2S3?!sE$^!sE$!v,'S3@Q!vn&!sm+A!sN$[!vq&B!vq'[!sm$!sx$^!vq0S3CQ!vo&!sj+DQ39!vG';!vr-S3EQ!vp&!sR+F!sR,2^!sA&!sV,GQ3;!sA%!vv-LO!sb&HQ!v`0!zX$!v`1!sQ+IO2Q2\!v`/JQ!zQ-!sJ$KQ!vU0\O2S3L!ut$\!vU2MQ!zE-!sb$NQ!vJ0\!vJ&\!vJ2OQ!z;-!s_$P!vJ-I!vJ0QQ!z<-!sR$R!vJ-\!z?2S3SQ3I!sA%!#3M$]\S3TQ1PO1S3U!uK&1QO2S3Vg00^AS3WQ2uQ2vO2S3X!yT'uO2S3Y!uz'!sB$ZQ3!t3&!t9'[!sF'!sT$\g00^iS3]g00_ES3^!s}%f1O3pB0000i212HapB0121S3_Q3\Q3]!si'w!v<'pB1!sF$`Q!tg&!uj$aQ!t\,!s7$b!tx't!sK,cO2S3d!tr1e!t5&!t]&[!t],!tW'f!tW03c!tW3g!#8t&!s%+`g00_iS3hg00`US3ig00aAS3j!w8%ajS3k!s1%bSS3l!sZ$G!#`G&3mg00c4S3n!sI%c]S3oQ!s%1g00d<S3pO1O1S3qO1S3rO1S3sO1S3tO1S3!w8$vO3S3wQ!tF$Q!sv$Q3sO2S3x!s:1rO2S3yQ!tc$Q3m!s='oQ!t0$2S3z!#XV&Q3i!sa1oQ3uO1S3{O2S3|!sB'v!s/'!sx+xO3S3}!sb1qO2S3~g00d[S40!ud%eDS41!v/$S!#dk$42O2S43Q3zO3S44!tW'g00emS45!sx&!se$Q!s`,7!u-$46!s]$!sJ16!tM'pO2S47!sE+!uG,{O1S48O2S49!sB'xQ3yO3S4:!tL+fYS4;O2O2O2Q1wQ3hO1!s>$gES4<!s5$g00geS4=!tD$!s+,g00hCS4>Q1Of3O2S4?f5g00haS4@Q1OO1O4f5Q!sF%!ur$AO4f1!sh/Q!sO&!sM+5O2S4BO4S4Cf5!sJ'!s@$4O2S4Df5!sY'O4S4EO4O4g00i?S4F!s<$g00i]S4Gg00jAS4H!s;'jlS4Ig00kKS4JQ4Jg00kkS4KQ4GQ!sL&Q4IQ!sB$Q4Kg00lKS4L!sB;oS4M!sB:mSS4N!v;%n>S4!|U$!}j$4Pg00naS4QQ!s<&!w_$R!u8$oHS4SO7O6S4TQ2SQ4JO1Q!t29Q!t,'ohS4U!y=$ZO2S4VQ4Qg010KS4W!sG$10nS4X!v`$PQ!sP&iO2S4YO3!s6'6O2S4ZO3O4Q!tN$8!tK,!v78!s=<!ty>Q4Rg011QS4[g0128S4\!s<$!u{%uO2S4]Q12!#Cd+O3S4^!t`&S4_!ta'g012[S4`!tOZ3?S4a!un'eO2S4b!t2+c!sfBbQ4[Q!tb+!vF_L!u4V^Q4QQ4R!tL'6S4d!y:HQ!y&$Q!x}$Q!xx&^!ux'!|^$eO3S4fQ4b!xpO!w0AQ4aQ4V!vx+g!suaZ!uq0!ulJ!yo%3O2S4h!t]$!uw%hQ!uf%i!ua+!s$'g013f!sx,KO2S4jg014Hf0f2g015:S4kg015TS4lg0164S4mO2S4nQ2YQ!s9%Tf0f2O2Q4mO3dg017@!tU$8f1O3O4S4oi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9Q!#=h139g017_S4p!#>u%4q!#B?$f2!#Dz'f5O2f3!#Di+Q!#Kr,!#7H$rQ32f5!#Ks/S4sQ2|Q!s~,t!s~&4!s~'wf3O2f6O2S4u!#CK'4v!s~&!zN$w!sZ&6Q28O3!#O</!tF$x!#@@,!s+;125!s+$6!s+$7!s+$8!s+$9f0f7fDf!#Eg&fEf<fIfJfSf[O:i2:7__arith!wG$:i2;7__sat32!s7$;i2<!s7&3!s7$<i2=!s7&4!s7$=i2>!s7&5!s7$>i2?4cstr!s4$?i2@2r1!s2$@i2A2q!s2%Ai2B3H1!s{%Bi2C3H1!tA%Ci2D3H1!sM%Di2E3H10!s3$Ei2F2H9!s2$Fi2G2r!s>%Gi2H2q!s2%Hi2I2H8!s2$Ii2J2H7!s2$Ji2K2H6!s2$Ki2L2H!t|%Li2M2H!uA%Mi2N1!u,%Ni2O1q!s1$Oi2P2H!tw%Pi2Q2H!tv%Qi2R2H!tu%Ri2S2H!tP%Si2T1H!s1$Tg018<S4y!#IX'vO2S4zg018\S4{!s=,Q3UQ3Vg019ES4|!#J/+f9O3Q3bQ3L!yR'}Q3aQ3eQ3fQ3gQ!sR&!#N#&4~Q!#eV+HIO2!sb$?!#GZ/50!#A$&Q!#@y%!#?E&Q!#?7%!#5EG!#3w$vO2S51!#5P&52Q4jQ4o!us$!vD%!vV%4Q3Zf!v=%:S5!s:%;!s+$<!s+$=S5!wI%>!s+$?O3O6!{p'!$$a/55eQ55g01:6S56!#]7$p,2loQ1WQ1F!s1$O2!s8,L!s8&S57p,4RSTK!w0%Q!w'0:O3Q!vw3~Q50!#3I&!vM3!#C%$Af1!#Bw,58!v],!#=EVe!vt$e!#8D&!sSA!#8'$eg01;=S59!s:-!#;/$!#\2%2S5:!wp&1KO2S5;O3S5<Q4eO3O3!#8u,eQ!sk%5:!sB&!#>4'!x?;!#7H$!#7@$!vE&2=Q2Vf0f!#Z4%1Df0!wJ$Df1!tM&=f0!#H@$!sA%f1!s6%!#6O%!#4s'f0!x9-!yJ$!yG5!yD07g01;`S5>!y#/57O3g01<bS5?!#cS+nQ2Gfl!#cP0kfjfi!#cP0hfgfffe!#ck+!#cPO!#d6%!#cP4m!#cP&g01=mS5@Q12Q18O1S5A!#},,!#vg4!s;8!s5+dO1S5BO1S5CO1S5DO1O1S5EO1S5F!#cZ,5G!s3,!s9'Hg01>PS5IQ5AQ5HO2O3S5Jg01?CS5Kg01?oS5LQ!tx&!t7$MQ1S!#de$5NQ5IQ!s7%!t'$2O3Q5@!s8'!t`$O!sI-D!sI%S5P!sw'[O1S5Q!uq$4O1!sQ$!s4+!sQ%RO4S5S!s:$5O1S5TQ2Fg01@[S5UQ1;Q!s+@g01AH!#x:$5Vg01B5S5WQ1;f^O2Q5VO4Q!s5%dO2S5X!s8/iO2S5Y!sr'V!s<%!x`$!s`&S5Z!sS'!ya$O2S5[!tP1!s\&Q2JO2S5\!s]&]!t0&hO2S5^!t043s11!t1+_O4!t`+lO2S5`!u`7!sb&fb!s^+a!tg+s!~d$b!u?5s9!sT+c!t2+kO2S5d!t+8!{^$!sY+e!sW&fO2S5f!tW3`O2S5g!sQ&hO4!u<$2T!wr=!s_'c!t/+i!tw,!vy$j!vs4K!sR+k!wO-t!sT$l!u9;s4!s\+m!tB&gO2S5n!tX3aO2S5o!sQ&p!wM,Q2HO2S5q!u<>!$%q,!{2-S5rO2S5sO2S5t!s~&u!sz'IO2S5v!t}43s1!z,,wO4S5x!tm&jO2S5y!u\<6!s\+z!sW&eO2S5{!u\3_!sN+|!wl%O4!$&~73Q1HQ2QO1S5}!#3D'2S5~!#504O7Q4kQ!$C9$5AO1S60O1S61Q5WQ60Q5JO2S62O2Q2YQ61g01BWS63Q1AQ2RO2Q62O3dQ4k!#K#$CYS64O2S65!#K:'D9S66Q5JO1Q64!sR&1<Q2fg01E9S67Q1OO2S68O1S69!tD$8Q2hQ!s?$Q5SQ5TO!sy$:!tR&9g01EeS6;!s{&:!#L9$FVS6<Q!$Da%1G_S6=Q10Q2F!{+=!s+%|Q5{!#3P%yQ5ZO4S6>Q!~y,]Q5YQ!~70mO2S6?!sk1iQ5bQ!}O%!~Q+eQ5nQ!zJ%S6@O4S6A!|cC!#5%$S6BQ5jQ!|6%!|%+mQ5^Q5a!su%CQ!{9@f0O2S6D!uM&vQ5wO4Q!#3/+zQ5fQ5hO4S6E!y\-!y5-n!#wi,2i2U1tpB012Ug01HgS6FQ5LQ2Ig01IOS6GQ5QQ1:Q5RO3S6HO3S6IQ5sg01J:S6JQ1;Q6I!|t-EQ1:!|R%6K!#93,2!sZ&XS6LQ2IQ5Q!sx$g01KaS6M!}T0O6O5g01M2S6NQ2r!xc%MNS6OQ2Jg01NUS6P!sh$@!#:@%2!{=$Q!#:Q%6QO2O3S6RO2S6SO2S6TQ1;Q2Y!v[$!$9u&1O=S6U!$7w&!$<4W27!#=Z2!#=f/6V!s1,WO2S6XO2S6YO3i2V1b!w:$V!uV$!$2B%Q1O!ts%!vm&6Uf0Q6W!v\$6YO!#Ss$0!|r$;Q6YO2!w4'!}}$Zg01O[S6[!$Ku&1PmS6\!t%&!#H75;!#H79p-!s%6Q!#Tr+`Q3hQ!#gU'!#iw+~Q47O3S6]O3Q4;!#fJ-S6^!#H~2!#I+&3Q4?!#ek$!#I3'6_!#I3+!#[H\!#HJ$5O2S6`!#M%&6a!#[S`W!s+-eQ6`O3!#IG&!#9O'6bO3S6c!#\s06d!tFD!#Kl7g01R3S6e!sB7f5O6S6f!#LN:!s[:6O6S6g!s[R7O6S6h!s[R8O6S6i!s[R9O6S6j!#NrW!w:&!wU+3!s%I!$M'-!s2%[!}g%kO1S6l!s2%mO1S6nO!~J@oO2S6p!#P@&!uV::O6S6qO7!s$,S6r!y2Y!#baF!u~E9O1S6sO1S6tO1S6u!uB%v!s,%w!s,%xO1S6yO1S6zO2S6{!#Rz/S6|!uc;;O6S6}O7S6~!uY,!#j[W!t@170!#TlD[Q!#lR%]Q1:O3S7!#Xe'72O7S73!#eN$S74O8!#S\F!#cn&W4__p!#d@$Wi2X4__p!#d@$Xi2Y4__p!#7K$Yi2Z4__p!sj%Zi2[4__p!sr%[i2\4__p!sz%\i2]4__p7!s4$]S75!#6}A!#c3$1O2S76!#U0$Q1Df1f2O2S77!#48,78f3O2S79Q2=f5Q2=f6Q2=f7Q2=f8Q2=f9!$D}&!sh$2!sT%:!sh/;Q6oO2f:!#Un&O!t3$<!s^&6z!sY%=f<O2S7>Q2=Q4wQ32f4Q3c!#eo+!#^//7?!#dV?W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]S7@f0!u0$T!to$S7AQ3V!ta%!$GT'7BQ32Q1F!tY$S7C!sV$!$Uq~1HQ!|@%!s$_S7D!#^c&7EQ2V!#_5,Q1SQ2kO1S7F!wN%G!#b=&!sV&H!#b\&1Q!u|%f5fLf[p,4FIMGO>!#Z\G2O2O6!#?l1Q6Z!#?m-e!sE5g01RWS7I!s7$S!y?%!sR06T!s5&6Fg01S=S7JQ2JQ!#E4'6RO3O3S7Kg01SiS7LQ2JQ5Q!s>%!t^'7KQ6YQ1;eO3Q!#\5-o!#Fy%!#HQ-!#Gk/xQ5dQ!#G4$S7M!#G7=Q5@Q!#[C>!s;+H!y;7!s5$2!x:-N!xM5O!s95PQ!#[7$7PO2O3S7QQ5KQ7J!#ZZ+1eO1S7R!#ZZ+!sl$!#Z}/1HQ2LO1S7SO1S7T!sQ-N!sQ&6RO4S7UQ5T!#MM8!#M-2W!#E;'!#M6%6?Q6@!#V9$!vb+!$UQ4!#QI+S7VO2S7W!#K=6Q4kQ!#Q<'7QO2S7X!#Q<&Q!#Q7$5~O2Q7XO3dQ!#Q#&Q66Q7Q!#Pz-!#Pb4!uX$O4O2S7Y!#Pb&Q6;!s^%7Y!su$!#PX%Q!#PSJhQ5f!#N+%d!#PS$7Z!vK06D!vC$S7[!#PV'nO2S7\!w$1B!#PV'!#Pp+e!#O_,7]!#Z8D!#R+$S7^!#PS8YQ5i!#R+$!{c/!#Ql'z!#Ql+O4S7_!x5&!wk-o!#P&-!#O}$!}-%f0O5Q!#NN%OQ1WQ6W!#6j+`Q1O!$K,/p!vu9!vV2!#Z@,f0O2S7aO2S7b!z0'7\Q!v1'!tyC!#<W$0!~u8!wJ0>!tO;Q7`O2S7c!{W&S7d!{Z5S7e!tS3!#3AB!~~4!#3S2!#3Y4!s/%jO1S7f!|W%g!#35-!$od@!sI$i!#3X&i!#3X$jg01U2S7kg01U^!#3<%!#3W/h!#3W/!#gq-!tK$!sA&12Q1iO1S7l!#<90HQ!$vM/7mQ5IQ7lQ7m!tN%nO4S7o!#4%%!vb&4l!#U-$VPS7p!wF$cQ5sO3S7q!$b09!vi>3Q!#5O$r!tN%s!s,%t!v<9uO2S7v!#_=6!s|'2PO1S7wO1S7xO1S7y!sc,zO2S7{n010!s#$20000S7|!#5;DjO2S7}!#5;17WO2Q7}!#5;3j!#5;Ao!#5;'~!#5;/jO1Q7~!#^r$W=S80Q!#5=@!}F%!{Q$!|{6f0!~u9i2^1y!}#$^!x5%Q7qg01XFS81!x8$WQ6GQ7l!s2$nO3O3Q!s?+!w<%5TO2S82O3!vg-101Q7|g01XkS83Q7qQ7VQ7uQ7zQ5T!yd$nQ4k!uu$uO2!s1'zO2O9O4Q6NQ7qQ4l!#c4$f0O2S84!vp&7qf0O3S85Q4lQ85!#4W/s!#8NEiQ5Y!#8N$7\Q!#n$$!vS&!#8:$qO2S86!s`7VQ5n!#7W$87!#a{+!s[$pO2S88!sO'eQ5dQ7^O!#kdG^!sy&9!#8R8`!sQ-!#:V$S8:!#8c4!tT$oO2S8!t&+zQ5yQ6BO!#hL-!xO$f1Q7vQ!{^3!y4+r!#70-i2_2K1pB112_f1!wI+Q4mO3g01Z8S8<Q1O!#]R%7cO2S8=Q!#^9$4lg01ZTS8>f0!sG&5sO2S8?O2S8@!sj$!#88$f0Q7`Q6[!s+$\Q7`!#]x6?!#]xX!#]D,!#\zD!#\BD!#[DD!#UZD!#SIg!$$&%!uZ%WO2S8A!$9H$8B!$$xG8BQ4[Q!#SQ'!$9w+!#SHL!#S@$!#S8$!#S0$!#S$$!#Rx$!#Rp$!#Rh$!wjB76Q79Q7<Q7!$UW,1WQ6Wf4O2S8C!$\X$8C!#QA;!#Q>df0Q!#Q0$7BQ7CQ7EQ7GQ!#NE7Pf_!#NESS8D!#Lh$4lQ8>Q7`Q!{l%E!{l$Q!|S%8?!|H+!sK%!#5P$F!|815rQ6[!s+$\Q5r!|87@!|8FQ!#g%;yQ!#fs68G!|UN!#eOK6`!zr$Q6bO3S8H!#e?08I!#_3Y!#dw=!#d\<!#dA<i!#cIX{Q4aQ!#h}+8J!smX!v3%!#bj'S8KQ70!#bR/8L!#_wf!#i~'!wP$M!#3IHM!#3I1S8N!#3HhS8O!zk9!#^b,!|&$P!#]x+f!|u$QQ2=f4!#^d4!#]z%!sJ$R!#^j11O2!#^g,8S!#\v$8TQ76!#^k/8U!#4L,Df!s[0V!#4Q%V!#4Q8!#4EIS8Wf0!#4,5!#sY&QfQf`O9!#3|LX!#3|15rO2S8Y!#3|$!vq&=!sH+!vt'Z!sF%32!v;%S8[!#a#%8\Q32!sL%!s[,!sJ&]!s[$S8^!sR%Q8^Q32f3f!$ll,1[1!sc%f1n20!#?e&12!s-%0i2`1m!xo$`i2a1n!s1$aS8_!tx&8!#7Q$`!s+$aS8`!#>v$5rf1O3S8aQ32!uZ'g01[QS8b!#DM/v!#DMD8:Q5`!#DM$86!#DM6tO2S8c!#CR9y!#C#%d!#DM1sO2S8e!sO'eQ7\Q89!#DMHd!sy&f!#DM78!sQ/!#FU$S8g!#DM9!xi$h!s<'zQ6?Q87!#DM/7v!#D4'u!#D4-!#9[$!#=[?!$Bg8!#xg&2!#x`+f2!$_%%!yK$iO4!#9C_!#A<$8A!#xq&H!}G+jO3Q4[!#9^+!#5/$k!#5/&!#9PY!#p'84O6S8l!#:,~!#:,c!#<d-8j!#{5$!v1%m!#9W/Q6j!#9T-!vF+6q!#8$O!#DDc32!#D/%0!$El$1!#6k-nO2Q2=f3!#8:=78!#oU$8!#7h-f:!#7=?!#DVJ4p!#DV4!#DO+2f_O;!#7H,?!$GQ%_!s+$T!s2-_!u}$_!#Ml+64!#D:+!#M\+Q8@!s@$!sT$!#MB%!#D}-E!s^0!#Dr-F!s^15rQ!#8_-Y!s^%!#8T2Z!s=%2V!#t6$!#8H&o!$Ja$1!#8H+]!sO$S8!$YZ%Q8pQ2V!#t%%8q!#8B'\0!#8B>!tk$^i2b1x!s1$bS8!#br$OQ8o!w8$^!s+$bS8sQ8aQ2VQ5rQ7`O2!$2k'\PS8tg01]WS8uQ!$2k-2[!$2c%2[O2O3S8vO2S8wO2Q!$2`2!$TS$8x!vL&VS8y!t-%Q29!sS+Q8tf0Q!sf$!sP,!sM&!$5J'28!sH$O2Q8y!$1T%8xO2!$5k39O2S8z!sR&S8{Q6M!sb+!#p2&8{!t7$!#q-&8tQ29!tN,eQ8ug01^<S8|O6Q!$7Q$8u!#q>+8vO3O3S8}Q6!s?$5Q!s9%!t,+}Q8x!#q95w!#:0<!s+$87Q6?!#;k%h!#jb$8~!#;n1uO2S90!s]1f!#;]'!#<0+eQ8;Q!#:Q$S91!#;VD!#=3$S92!#;V88Q8d!#;E3!#<i+z!#<i-S93!#;>&{!#;>'v!#sDU6x!#b1'94!#c%395!#f?%95!zC$96Q5KQ!$Nx$!#f8194!#f8/28!sA,6v!sA&8vO4S97!#rY;!wP%!s8&!#j3&!z@$5_O4S98O4Q90Q!w2'93O4S99!#r_9!#d[,9:O2S9;!vG5!#dJ196O2S9<!#dJ2{O2Q9<!#dJ296!#dJ@!u^$O4O2S9=!#dJ-!s^$9=!#r_V89Q7!$OW$!y-$ZO4S9>!z{$!#rN+vO2S9!$C~092!z{+!{=,e!z/,S9@!z{D!|C&S9A!z{96Q8f!z{5!|9+z!|9,O4S9B!z{&!wZ-w!#rN5!~C$!#rN&!~D1!xe&!xC7!#ogHH!s81!s;2!|3-!%O4&S9C!|$/D!|;3!s$3S9E!|K'E!|K%FQ7kg01_AS9G!#oG&!$Wo,9D!|P0!|k0C!sA,!#oZ/!ty-2i!tN3H!#od%9!$Yw$9IO4S9J!}4&!v_&!#od&`3S9KQ!#og$2IQ8xO3O1S9L!$Ns8!vG27tO1S9M!tD%!vM+!$#H'S9PO2S9Q!sr97xO1S9R!sS,SO2S9T!#o@19U!}tEFO2S9V!}t29;O2Q9V!}t4F!}tBJ!}t+W!}t0FO1Q9WO3dQ!#o;C!}R%!#4d$?Q!|s'!{c'!#o;,!{b5!#o6&9L!#np%9;!#o1+9I!#o1,9;Q!#n~59UQ83Q9LQ9:Q9PQ9S!#ny%9I!#nn%9P!#ny'9S!#ny+9LQ4lQ!#no'9Lf0O3S9X!s3$X!#QH/{!#4^EfQ86!#4^$9?!#QH'!v/$!#4[$yO2S9Y!#3x88;!$$y%!#QE/xO2S9Z!sL'eQ8eQ9A!#QEG88!#4p%[!#4p8!#4Z'V!#6c&!#QB9wO2S9!$&0'zQ8hQ92O!#ni69QQ!{/3!xb+z!#ni0c2K!$h|$c!#ni'9L!#Wq$!wl%2[!zE%!s1$!#Bg%8!v+$]O3S9^dS9_Q9^!$%M%9]!#Gq+9KQ8>Q6Kf0O2O1S9`!#ej-1Q2[f0!#H#'!sR'!#EL$1S9a!#fc-6K!s|2f0!sO+b!#fh01QQ6[!s+$\Q1Q!#fh6I!#fhO!#fBO!#eTD!#bW,!$Ay$!#mPe!u-9QQ!#_a,f2O2S9cQ32f2!#_S_!#_PAZfi!#_PM9d!xn21!#K<$S9eO1S9f!#^[$9gg01`QS9hQ9g!sU'e!#M^$9i!#M^%9iQ9g!#MU'`lS9jQ9eO1f0O4Q9iQ8rQ8s!y5%!%AM$S9k!v9$[Q1QO2!#={-p+01A!~/=!s+$9[Q9!#ID%!}R%{O2S9l!#3q6~O2S9m!~y:c!~y&n!#3t1}O2S9!$15'eQ!#4$+VQ8h!s[&p!#4,G90!sU&q!#4,7!#5\+VQ8e!sQ&r!#409|O2S9s!s<'zQ!#4<+V!#6o&S9t!#4A&S9u!#Ab$Q!#4'&p+01@!#AeJ!#Aq1!sG2!s/+8!#?`-vO1!s$AS9w!#AS&w!#@'$x!#AS$aMS9y!$1t59v!#J};!tI$!#AS6z!t:'z!#A?&z!t:%{O4S9|!#A?&u!#7Z+Q9Kg01b?S9}!#~1$Q29!#A?$~!$2&9!uy-!#A7%:0O1S:!s0$2O1S:3!uj+:4O2S:5!sp6!#Ab,:6O2S:7!#A51:8!x&8!#A82xO2S:9!#A82QO2Q:9!#A83x!#A8A|!#A8&::!#A8/xO1Q::!#A8G!s+/9t!zf$VO4Q9s!}X6!uO$O2S:!s]2q!#L'+!}u+eQ9YQ!|,%!}/E!#L$%:<!$,|8!|`$zO2S:=Q9n!}$4!~],zQ9ZQ!~L'!#CJ2!#4\$!#CM;KQ!yh+8uO3O1!#CD&Q!#C],{!#C]-Q!#C]6:8Q83Q9~Q9PQ:4Q:6!#C]&{!#>d%!yy%>!s4'6!#C`,~!#C`0~f0O3S:?Q4lQ:?!#C`-p+01E!x>FnQ:=!x>%:;!#QC$:@!xA5CO2S:A!wa:Z!wa&B!#6v0p+01BO2S:C!x_-sQ:<O4O4S:D!xbE!#mf%:E!#6k8o!sQ-!$|0%:F!#6k8!xG$O2S:G!s?'zQ9lQ9q!#6[%:HO4S:I!#C~/:5Q!}x3!y>/D!#D%0d2K3pB112d!#D%+~!#D%/8O2S:J!#D+&8Q8zO3S:KdS:LQ:K!#Cy%8z!#B{-g01blS:MQ8?!#C~%:N!#C~18!#C~0!sR$!%[z$1S:O!$'c:!sP$f0!sO+P!s|-S:Q!$'kGR!%50:8OQ!#y<Ccfr!#@jM:R!uZ25r!vn&SO1S:T!#@j$:UQ9hQ:U!sP&:S!#@e$:V!#@e%:VQ:U!#@q&jQ:S!#@`%:VQ!#hQ1:M!#z#%:W!#hZ%!%eU%f2f1O3S:X!&>a':Y!sC,1!}D%ZO1!sn,!#z:$:[!tZ&\!tZ'\!s],3f2O3S:]!sz'g01cI!#i%D!s+$bS:^!u4&:Y!#h|/:_!x4%!%GX$S:`!%gj+!v\%3S:aO1!#C32J!}H=!s+$:EQ:;!#C3,p+01EO2S:b!#3D%c!#3D4HO2S:d!~C:!%&#%:e!#3D&S:f!sa,GO2S:g!sU'eQ!#3S+VQ9l!sa&h!}z%iO4S:j!#3[Bm!s[&k!#3[&S:l!#3^/!#5>+VQ9s!sT&m!t1%n!#3a8FO2S:!#9Y,!#3m+V!#6]&S:pO4S:!#3w'rp,1FQ:5!#3Y-I!#fyJ!#@G0!$K#$!#?`&!s3-!s9't!#C+%:tO!z$$u!#f~/!#]T-!sd$!#]T,!$ZY&7T!s`%v!#o>&8!#o>&8!s?%wO4S:x!#g:/!wQ/!vW0!s+%uQ5\Q5!s^$yQ:oQ!v9%S:zO4S:{!#g57!ug$!#Bn$|!uV+2S:}!vc8!#B51:uO2S:~!#B51:5O2Q:~!#B52:u!#B5@!ua$O4O2S;0!#B5-!s^$;0!#g=V:p!yM$VO4Q:o!|Z%;1!|Z5IO2S;2!s`1k!|I+;3Q!|w,eQ:AQ!zx&;!#BAD!~5&S;5!|$+;6!#BD4p+01DO2S;7Q:e!t&%8!xK66D!xK%;9Q!}v,zQ:CQ:hO4S;:!#B^+Q!x/1J!#gj5!%+4%!$ey,:wO3S;;O3S;<!s?$JQ1;Q;<!#u='!#9b%28O2S;=O2S;>!sN8Q6Z!%pr%Q;>Q6!$fi&:wO3Q6M!sl-O6g01cjS;?Q1OQ!#vp&O1S;@Q;=!%$u'dGS;A!$\z%1O6O6!#io3!u[%!{J&!z{:!#r[M!s8%!&#H+S;B!s,%C!~h4;D!~h&;D!}m$;E!#rh;;C!$Yz85N!s<$!~O$;F!#rc;!#8U$!s8&]Q5t!#r[$;GO4Q:dQ:i!zM%:z!$f9;!~A,S;HO2S;I!~DG;EO2S;J!~D3}O2Q;J!~D3;E!~DA!uV$!~D%K!~D/!s^$;K!~DK!}}%7[O4Q;2Q!}@1!|J/:yQ:gQ!|$%S;L!v8&!un1!|'=5sQ!{u%MQ5s!{M'M!{M,!#Ai&;NO2S;O!sK9!#Dj&2Q;OQ6!s{$!{r,!si'O6Q!{j+;@Q;N!%?v&DQ!$/I%!sk&S;Pg01dhS;Q!vm$PQ;Ng01e!%@L-Q28O3O4!|7,!$$\1;HQ5T!t`$!$%h31!$^k6:0!yK'!#nK+;SO2S;T!$%g'!$%K$;TO2!#Nf%;IQ8!{v$Ug01eg!tC+!$$6&;UQ;T!$$64p+01K!x_<;GO4S;V!xb/!xCC!~T4!~E/!#ZU13!s>=!~x/\!~c3!s$5S;W!s95X!#30&X!#30$Yg01g!to%M!x&+!#34+W!$em/5CO1S;Z!#Y^6!#\}73Q1yO1S;!%-k$;!u&:S;]Q5IQ;ZQ;]!tc%^O2S;_!#435;!%GV&;TO2S;`!wH0S;a!#?E:3!w&:!s+%!&ZO$;b!s,%c!td'd!tu3eO2S;f!}m:S;g!#4`0YO2S;h!#4`1;IO2Q;h!#4`3Y!#4`A_!#4`'i!#4`/YO1Q;i!$ea$g]!#4\8!vS,UO!zr6!|9+6GQ;Z!s2$^O3O3S;j!#4P;!t7,!w:&!sRE;gO2!#AsThQ:C!#As%g!#As%k!};,lQ6D!ua15!#Ai+mQ!#B-+eQ!#@e,n!#AiD!#C7$S;o!#Ai+p!#Jk0bQ:k!#W:0:y!#C&,z!#C&&S;!#F~$;r!#3%&!vH0K!#8F5;UQ;Tf0O5!#`Q>;lQ;`Q!uB'!t+'!#^10!t'5^Q;jQ;fg01hhQ;HQ;e!},$^!#Wr%;eO2O5O4!#7X%HQ1;!#6S$!$Mn&1;f0Q2HO3!$9z&!sI$!&jmQQ1;Q2pQ2op+01^f@O3Q2qQ1Ap+01_fAO3Q1@Q1AfBO2S;sQ!&k#$C!%,z%!~F$t!#^P2!&Fc&CfE!%`3,Bf!&k_$!%`3%f?!&Ui&f:f9f8Q5s!%`0N7f6f5f4!&VM9!#7`02OO1S;u!#3G2vO2S;w!wi'f!#\Y,S;x!&GC&!s+5i2e3y3!$ic$ei2f3y3!#t<$fi2g3y29!s3$gi2h3y!%qz%hi2i3y1!#tQ$ii2j3y1!#td$ji2k3y1!#tw$ki2l3y14!s3$li2m3y1!#^,$mi2n3y1!#{=$ni2o3y1!tP%oi2p3y1!tP%pi2q2y!t5%qi2r2y!t4%ri2s2y!t3%si2t2y!sc%ti2u3mc'!s3$u!#W^%1EQ1:!$X;$LO3S;yi2v1K!sI$vi2w3spw!z|$w!z$`]!z$1^!z$$;sQ!yd5b!yd'!%fr0!ye~Q!y+;z!y+=!v>$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$!$FD$p!s+$q!s+$r!s+$s!s+$t!s+$ug01j0S;{Q1L!#ac6ZO3S;|!#~i=Q!#~`3!%o\-!$RBO!$R#<!$T8@:!$nT,e!$nW%7FO2S;}!%nt'!$QqX!sq%DO2!t0$:!$d9&;~!su;72Q6f!$Qy3!$dLe5;O3S<0!$dLG<0!$po3!$SES!xJ/2=f!&g~$Vf1Q1Wf0!v|$O!s:&Q7D!$NZ$=Q32f0Q3c!&%l%2!sJ-28Q5=!$c/$5=!$&Z2!$Rj7f0Q2=Q7B!s+$AQ3VO2S<1O2S<2Q7H!#8{%FfzO5!#h\H!uN$vf1f0ftO7Q;y!{T&!{C:!uq&!$\L2!{B/!$XCJ4eQ5:O3S<!$XF%<4!&3T,e!s/&5:!sC&5!zq-!%veL!#6e$DQ1D!$S0$S<6!#Ic&O2S<7!%v]$8nO!&-K$!%vU/Q!%6?'<8!vj;S<9!vm/!t?'T!#ZN+5rO2S<!u^$;!#nw%1!%\9$!#YK%f0!wK&0fTQ<:f0O!&&X$T!sH+Q<:O2!#436[!#np$!tR2!t621Mp+01P!t;+!#pz&|!t;1!sM%N!t@,3g01k;!#8n'g01lBS<<Q;Tf4!#8k+!#8e+!#8UPp,1Fp,2fc!zp$p+01OOD!tw$!#GCD;5Q:o!#ky1KO2S<=!#GP$<>!#GP&Q;!%rc9;7!#Fg$<?!#G^'<@!st,MO2S<!#jU'e!#F^,V!#Hf&S<!%'O%!#GyBb!sU&C!#Gy'<D!#Gy/!#H|+VQ:A!sT&E!#H2$WQ1;f4O2S<!#hT'y!tu,LO2S<!#xP,:gQ;oO!$=J-!#Nt0O!#<P+g01mW!xH%!x@3+0!xz%L!vv$!xO-2JQ5sp+01Ip+01Hp+01Gp+01Fp+01Ep+01D!xsR+01Cp+01Bp+0!#@+$@!y/,+01O!y4$f~!%@e&L!s+$C!#@X%P!sD%0!%?E&f}!#B0%!vO$Hf2O6!s_0!%Nn+f0!#F@/5BO1S<IO1S<JO1S<KO1S<L!#72$0120!}27\O3S<M!#5zZ!$}<Ve!#=e+5:Q!#=Z-!&@EH!sf/<!#=Z%<!yY$N!&B}-!#6\MV!&,q%!#;>'!#;O$!$w1%!}I$!t1%!#:s6!&-8+p,2!&Ym$!#:ND!%Sz/L!t&&eQ!x[%p,3KLOfzfyfx!%l#3Af0!#8;%?O2S<P!xJ+!y8%5!s+$!'#$+D!#7C+S<Q!#7H'1Q8?Q;{!$#$+!xq;!#~rFmf|!#~rJS<RO6Q6ZQ;{!sf&!tM@!$l6>!%6@R!ykAP!%&2/!$EU+4!%3}~!%3};2V!$B_$2Q!%]_f!%3GJEfmf|!%3GQS<S!#4L&!zc,!#=A%f0Q<P!%sV'!z^/!#=b/Q<Q!$Ka,8?Q!y:'!t%,!{='Vf0!&`m%1SQ!#5:$TO2S<U!#581!&a^$<TO2!&a[+!s4%2!s1$U!$IP0!&aG/<T!&aG2!&aD/!sb0121!#6L0^O3S<V!{2G!x[,!%5=2~!s/'z!%u@$<WO3S<X!%5N1!$N/o!$yV~!$yVE!%40<8K!$y,:!%2^Ca!%kb,2!yC$!#8l,!~4n!xE;!%2O<!%2E$8T!$y90Q2VQ8V!zZ4!~WSf0!~H$!#7U=of~O:!~<Ai2x!&N^%!#G}$xi2y!s7&!&M1$y!~^%!$v3%<UO2e!}p'p,2RI!#@>/!&BB01Wf0!%gs%!~U+QQ!#@u-!#3O+!s`'Q1Vf0O!#=&%Q1VQ1WQ<!%6`,O!$}[,!sR&!t+,!#3I/!sx-!#M,%!s|2Q!s|<!sV'!t$-!&Jm&!'<z1!t'<!%o]-<YO1S<Z!s8/[!t40S<\p,3RFS!vk'Dg01nlS<]!&ts,42O2S<^O2S<_Q1!&Gw'!so0!%9H&!tc,<\!&Gx+!'O3-f!&H&,!vY-1DQ!tC&!w_$!tB%`O2S<a!tB+Q<_f!&I<1<[f!&I2&Q<_!t92Q<_O!sn$b!t=<Q<Y!t:&cO2S<d!t:/Q<aO2S<e!uR&<a!#C6%0!vn/f!sL$O2Q!t3>!#;L&!t7%gO2S<h!t7&!t+4Q<d!y$-!t&%S<i!uV+f0!uL&!t</z!wq1j!$=E+42!$=E$<kO1S<l!s<%!sT'!&[S$42Q<^O!'%|-!sl%mO!&zO+<n!&zO,!sE%o!#;/%!s4%p!#ZC+<m!#;K$<m!sB$!#3q&S<q!&zW,!s\%rQ32!tq&2S<s!#[F$!t_$m!xU%<mQ!&zb/<t!&zb,!sj%uQ<k!uc&<!'=H$!sR'v!&zb,!sR%w!sR-m!|\'!sV+xQ<^!sA%!wc$z!zI0yQ!v\,!#3A$!v[+`!v[&!sT-z!vZ/{!vZ$!sD-|Q!vN0z!vN&z!vN2}!vN$!s^-~Q!vB0z!vB&z!vB1=0!vB$!s^,=1!um-`!vA/=2!vA$!sQ-3!sQ-!%yx&!sT+4Q<`!s@%!v?%!|K'!v9+Q<Y!v6-c!v6$!|p+=5!v3,Q31!sc,!v&-=5!v&%=5!v&0Q34!sU,!uy-!sU$2VQ=5!uy0Q36!sU,!uE+c!up-Q37!sH5=5Q<Y!sH+<c!s:&1!'/z-!u@%6Q!|Y0!'/d'42Q<g!|Y,!sV+7!x}-=8!'/d,!sE%9!uz17!uz&7!x~1=:!'/V,!s_%;!v+17!v+&7!y#2<!'/K,!s_%=!v6-g!y$0>!'/K,!sR%?!v@-!sA'!sV,@Q<g!sA%Q1OQ38Q3<Q3=Q3@Q3AQ3CQ3DQ3EQ3FQ!'/u13HQ3JQ3KQ3MQ3NQ3OQ3PQ3QQ3RQ!'+{0!#H=&!#Fj+!#LG7!#Fs6!s%D`Q3h!'#c,!'$84!s%148O1S=AO1S=BO1S=CO1S=DO1S=EO1S=FO2S=GO3S=H!&~</=EO2S=I!s:1DO2S=JQ3}!'%9;=FO1S=KO2S=L!sB&=J!ty9=CO2S=MO3S=N!sm1tO2S=OQ3x!'$q&!#I{,z!'$Q&7Q3~!sB%;O2S=PO2O2!#JQ3!t7%AO2S=Q!s_'!'$X'!''&'!'+F'~!'%P&3!#K$$=RO3S=S!tU,!#K0/!#K2,!'$i3!'#a/:O2S=Tf6!%Gy,4!sG0>O2S=Uf9!sG,!%HD$!sp4<O2S=Vf8!sp->!s[01!tS<!vD$Wf7!sa9f3!sY6=O2S=X!sM0!'%u,O4!%J$E!s=:!'$2H!%JA%5BO2S=Y!&z%3!'#{&<IO2O!'#x'[O2S=!'#x~!'#x$Q4[!#_I%!#3w$[!#uz&=\!#uUB!%KY9@O6S=]!v/G7SO2S=^Q4[Q!tF+!'#:~!'#:5=[!'#:2=_!xBI!x75=[Q6`O3S=`Q=^!x#e!wGE!#yvF!w/$2MO2S=a!%N#'!x#9AO6S=bO7O8S=c!u'[!v\J!&n^5yO2S=d!s:'Z!#vM$=!%ez&!w368jO3S=fQ=a!w3~!w3+!vS:BO6S=g!{TG1IO2S=h!{T4S=i!w3~!vJ$d!v\65:O3S=jQ=h!zi~!ziU17O2S=k!ziBCO6S=l!u$__!#7`N2LO2S=m!vd64eO3S=nQ=k!vdO!#4WVe!#4W1!t3D!st@!'2n0S=o!su`!$%d-=dQ4ZO3S=p!}n&aQ=Y!t6+q!u,am!su$d!su+!&QkZ!ym:DO6S=s!s[REO6!sXRF!sXTG!sXTH!sXTIO6!}]HZ!wD+t!#f78!~`Wi!$5C,h!#4J%u!t7+v!z=G=u!#9L0!ss'!#8u$w!zL%=uO!'$t0i!s[1h!&_5%iO3O3S=x!#7N,!s$=!#h9Q8!s+$9i2z4__x!s@%zi2{4__x!sH%{i2|4__x!sP%|i2}4__x9!s4$}i2~5__x1!#n{$~i30!s5$1pB0130i31!s5$2!s5$1i32!s5$3!s5$2i33!s5$!ti$3!#cl$!#t~Gi344__p!t_$34i354__p!t_$35i365__p!t_%36!#P0k!'<@'8Q!'<@'>O2f9!#Wq,<pQ2=f@Q32f>!#F@%y!#W0'<k!'<5+=z!ss&:!#V,'f6O2S={f?!sv3!#Ub$f?O2S=|fC!sv+!sj'!#bi%9Q1Df!#fp-=}!%wu-!t6,7O2S=~f@!u-4FQ32f@!u-%>0!t64f;!sj,8O2S>1fA!tz:AO2fI!sg5?!sg,9O2S>2fBO2S>3!sj+!uF&Df>!u>->4Q28O3!v[+!ss&BQ!'?3&!$9_$?f@!uf/fB!$&8$B!s=$2=fOQ2=fPQ2=fQQ2=fRQ2=fSQ2=fT!u'&!tZ$5O!#p2/!%{e&23f>O2S>6!s3&?O2S>7!#ib'>7!#k?&!sD$@O2S>8!wB->7!#SN$DQ>6!sP&23fAO2S>9Q>!%|K'!uV%!s+t!#r/6!'Aq%!s+$z!s+${!s+$|!s+$}!s+$~pB11!$Oa$!$Ot$32!s+$3pB!#~JJ!sV$4!s+$!tR$36!#~\$!%mJ132fW!z6&:!wT&PO2S>;Q32f!#\k$Q>5f<fBfIfPfWf;!#\k%!#i5'!$#;&CfJfQfXfAfGfHfNfOfUfVf\f]fdp+01Np+01Vp+01Zp+01eOV!#tH9?i372r4pB2137i382q!s2%8i393H28!s3$9i3:3H27!s3$:i3;3H26!s3$;i3<3H25!s3$<i3=3H2!sg%=i3>2r3!s2$>i3?2q!s2%?i3@3H!#7R$3@i3A3H!#7e$3Ai3B3H21!s3$Bi3C3H20!s3$Ci3D3H19!s3$Di3E2r!sY%Ei3F2q!s2%Fi3G3H1!u$%Gi3H3H1!u$%Hi3I3H1!u$%Ii3J3H1!u$%Ji3K3H1!u$%KpB212@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!'DM$I!s+$J!s+$!sn%L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!#p%+!#oa,Q<h!#ob,e!#rH-g0205S><!s7+O6Q<ZQ><Q<Y!s3$!#tG,><!#te'6!#vS/!se&LOO1O6O7!$+U2OaQ10Q!$Bt$5!$BtvPf0OEg021=Q!$V|M!$WTO?Q!%3n$10f@!$W#$Q;T!$]f/>f=f<!$?o-9!$Vz&!$VL$!$W$Q4f3f2f1!$W$$g022FQ;TO1S>=!$W2'0!$ax,!'QS$pQ1`Q2gQ!'{1+W!$?T%EO2S>>Q<LO2Q>>O4Q2nO3p+01`f0!sc&!$Yr&!s8+!$`w$0O2!$`t%!#~X$!se$!yb'S>?i3L2m'pB013Li3M2t6!s2$Mi3N2t5!s2$Ni3O2t!#@F$Oi3P2t!#@a$Pi3Q2a7!s2$Qi3R2a!sb%Ri3S2a!sb%Si3T2a!sb%Ti3U2a!sb%Ui3V2a!#A`$Vi3W2a!#A{$Wi3X2t!s>%Xi3Y2t!s>%Yi3Z2t!#@u$Z!$\B2Rf1O4f0!y#Q>!y&-A!y&,F!y&-?f>f=!y&1<!y+/!y&R5!y+%!$]+%!xx-1!xxNFO2S>@!xx&@!xx-af1!xx2!s8+!xx%1!xx+1!xx&@!xx'!$fq3fB!+&x$!v<$C!v<,!$`A-!+?$'!v<,!$`Bl!v<-3!v<NIO2S>A!v<&A!v<-df4!v<2!s8+!v<%4!v<+4!v<&A!v<,!tB@JO2S>B!tB&B!tB-ef5!tB2!s8+!tB%5!tB+5!tB&B!tB%!wV3gfF!wV%!tT=LO2S>C!tT&C!tT-gf7!tT2hf8!tT/8!tT+!&sO$!sw&MO2!t['!sb-if9!sb/9!sb+9!sb/NO2S>DO4!u@5kfJ!u@%!sw'kf;!sw/<!sw+<!sw/Q!t[%!sN,=!sN+=!sN/RO2O4!tB3ofN!~}%BQ!+[W-!sY&U!sY%r!$rf%!{N%V!{N-OfNfM!{N1!+?F,fF!{NR!+HO%!{N5!%Rc,!tZ$!u;023f0O4i3[3ms!#7T$[Q5W!xy1_!$Q#/1HQ!+SI-S>EO4O2S>FQ1<Q2gO1!$Q$5p+01!&On:!#{&A6Ng023KS>G!#|4&2[O2S>HeS>IQ>H!#{?A6NQ!s`&!+%o&>JeS>KQ>J!#Qv6!#wJ1!#xd'yO3S>LQ<X!#vh3!'[47?O4S>M!$S9c!#by&8jQ5;!$S95!#^^Pf!#ZeW!$kP-8jQ!$kEE;~Q6g!#\/0g024VS>N!tg9h!v$B!wa$>E!$kx%!$m&&<NO3S>O!#Zl/!$Cg_!x}5!#S&$0Q<OO!&=t'Q2Vf2Q1Wf3!$jP32O2f!#RY%g025:S>Pf7Q2VQ>EQ1Wf2!$UI%O!$CrS!',i%EQ1:fiO2S>QQ1_!tH%7CQ<2O2Q7H!$W8&Q>Qfgp+01lO!$fy%Q>P!sf,hO2S>R!sf&!ti&Q>R!tj+e!sZ$!#KQ-!#KE@!#K9;!s+$!$PT;g025T!tg0WO2S>S!tg3S!tg+O1S>TeQ>Tg026UQ1A!#:Q;XO2S>U!$[f$>VQ>U!#:T%S>W!#5H$CQ>UQ1`g027_S>Xg028!'XX$OQ1GQ<KO1S>YO2!s9&28O2Q2S!z]%!s-'>FO5Q1wQ>XO1O3S>Zf;f7g029cS>[Q!#D/%OQ>!#X$$UQ>YO2S>\O3S>!+R@,>U!sE&28O2S>^O3S>_Q2=Q3]!s+&!v@%>U!v6/>V!#H2$`O2S>aO2S>bO2S>cO2!sX$[Q>]Q>c!%+M%>\O2!s:$_Q>bQ!%=S$>^Q>UQ;AQ>UO1O4Q>[!s_$aQ6N!s2'`Q6Nf0!$ef&Q6NO4g02:>!uB$WQ>ZO3eO9g02;@!#<_$!vu'>ZO5g02<D!s=&4fD!$GP1!#Dq$8O7!+]n$!sF4!t8$=QS>d!si&5fE!xH&ZO2Q>ZQ1vQ2;f1p+01_Q4nO:Q2<Q!sU+6fF!sU&[!sU&pQ26f2!tF$!sU%!+c:$F!s@%O4!sb,7fG!sb&\!sb&_Q1xf3p+01c!sb/G!s@%!tz$>c!%$<$28!s'$fHf}g02?l!z_<]O2S>e!#B2%e!z\+f!sm'fHQ!$Fu%{!#3d%2mf!+FF$f0Q1!{w%1Q3]!$pi7p+01HO3S>g!#<^V!#<CF!#<,0!#g-?!#<?1!+8A&=OQ47!$3~,!sM:!#<o'=OO3S>h!+8-$>i!$4^Q>Q1Of6O2S>jf3!&US0B!$3_-D!$4v-O4!%%%Y!#xY:!#pRVWQ!&hf%!#:-$l!$2l$!%$F,!#=SD!&Vt,5;O3S>k!#;y+6Q6i!#?7E!#@6D>!&WqK!sr@PQ!&k:-!#z^k!$#m%dO2S>lQ4V!$,V'!#uQ->m!#B7Z!'O|;6q!s@<}!#wpQ<O6S>n!y[X!&lj$>l!u_+o!t3;=O6S>p!#xNM!{Pm>O!{=U!'N5'>qO7O6g02A6!s\7O5!#x:-!#x$X!s+$z!#Dd5B!#v[3!#5nF2=!#8#%1Df2!~6$f1!#8-$1Q<OO2O2!#q`'f6O!&8u%f1Q1Df3Q1K!~e$!$mG$6!#pN'1Df6f7O2S>r!#qx,8O2S>sQ2=f;Q2=f<Q2=f=Q2=f!&z{&6zf7O2f!'H-$!#W>+!tl%Wf5Q<L!+3a$Q32f6!#F_$!#sM+3]!#q$E!#pJH!#orAf0Q<1!#oW0]!#Oy&!#nx&Q1FfC!#<S%qO2fBfof|p+01ep+024O!#k@$:!#<I/!#=+'pO2S>t!ue%B!ue%BQ>t!#<[,!#GB$!#ks4!#GHX!#GB;!$nF,bQ1Og02AZS>uQ2of0O2Q>u!#??;_O2S>v!#??%v!#??%f1!wi-12beg02B_Q>fQ2oO2ef@O6O6!%Ai'28fHO3g02Cc!#AJ%9!s'$fIf}f=O6!#YX'29fIO3Q;QQ1;Q>=Q;Tg02DlQ;S!#?z%!#?f:!+2tC!#;oV!+33,;SO2S>w!#3PG>w!%;]1!+3_;!#Bf%8!t,$Q32!u^$cO2O2!+3w&!xCAQ:JO3O4!~$$;Q;TQ>=!%}d%!s4$1;!#Z72=!#[|+a!#[|,ZfYfX!#[|0!+n3'fRfQ!#[|Q!+r{%!#[|$!&L/,L!#dK,!#5q$V!%^l12<!tl&`!tl-!+m]'!tl,!tj-fP!tlR!+tg%!%GV&T!tm+K!%_L;!%NR0!%Ng2!%Ns13!sJ<!%]N$S>!&_3+>y!#^3-!&:$&>{O1!s$;S>|!%__%>|O2O3S>}Q7kg02F6S>~!%wX5!s|$2O3S?0!&;\5!tO$!sD$1!&;_3!u,+b!tO0?2!&;n%?2!s`%3O4S?4!%lX;!%7l7!%7/$LO!+/0/RO2S?5!s8/WO2S?!&zD+!se&!+-D&VO2S?7!'MU&;!+,v?PO2S?!&OB%?9!&CG1YO2S?:!sY'!+,6&TO2S?!so4NO2S?<!so&=!%:QG!s_%Q!+$~&?>!&9Y=UO2S??!sb3OO2S?@!se&A!%:i$g!t51!+'V'9O2S?B!%v[$?C!sg&XO2S?!%]y'!+&w&SO2S?E!t;3M!tw+F!#TZ&S?G!|<$!&:F%}Q1:Q29Q29O3S?HQ;w!%qV5!%j~,?IO2S?J!&@<1?K!}15!%qd1>}O2S?LO!%d&1TO2Q?L!%d&2>}!%d&@!zb$O4O2S?MO!%d&,!s^$?M!&@9S?FQ?E!zl%?D!zb5?6!zX:?>!z=2ZO2S?N!sJ'eQ??Q?!&WTH!|<&S?O!yi8?7Q?9!yD%!&,S&?CQ!{P,zQ?;Q!{''!&\^3L!%a+5!xo28uO3S?P!%fy&T!&@5+?3!&@5,;T!&@56?KQ83Q?HQ;SQ;vQ?I!&@5%?!&:p&;vO2S?Q!s4&?I!&@5+!'Gy,f`O2!s3$CQ1Af!+GZ$!%@Q,:Q1Lf^O6!sF&K!#p\%L!#pU%!%bXe2N!%[V/2O!%[V;2SQ!%`+>pB!%Y~~!%Y~&Q;y!te3@!{RF9Q?7!#7@-[O2!{Y6N!#73B?!&+r$!{g2]O!%k#,?DQ?O!{dI!&U'&!{a7:!sN-!}\%O!%Ix+2!t?+!#5x'\!tR,zQ?6Q?>!{}/!%_>-!%Il,O4i3\4HspwpB113!$;b$v!z9$!%bB_2M!yj1N!yj=RQ!%`j~!%`jH!$Ce&E!~u$HO!%eV$f1fNQ;T!,2'$Q29!,4;0!,3c&f5f4f>f2OEpB0!va$012vfaf`!$#k$_O8i3]4POSTpB213]!uw3<Q2FQ!#:>/4mQ;wQ!#9f2!#9c6O4eODQ>=!%Tf+i3^3WM!$<t$^i3_3MU!s3%_i3`4GOTc!s4$`i3a4SHB!s4%ai3b4LAY!s4%bi3c3WRD!s3$ci3d3dCC!s3$di3e4dCPQ!s4$ei3f9diet_hull!s9$ffQf=O!$3`$]i3g2MI!s2$g!&C4$!&C2/!s/&!sR'h3WMc!s3$h!sSA2Ti3i3MU!sS%i!sS'1!sS<j1!wa%j!sQ+1!tS;k3x!#XC$3ki3l3x2!$5W$li3m3x2!$5@$mi3n3x2!$5A$ni3o3x2!sg%oi3p3x1!$OU$pi3q3x1!$Op$qi3r3!$QA%3ri3s2!$Q\$3si3t2!$Qv$3ti3u2!+e+$3ui3v2!+eF$3vi3w2!+e`$3wi3x2x!sn%!'0]%OC!u4%!s+$[O7i3y3UD!$BA$yi3z4AB!s4&z!s+$\i3{4E!~Q$213{!yM$wODi3|3sfE!s;$|ODO!#U$$d!s+$T!s2-d!s>1012dQ!&O5'64O3Q!&Nm::N!'4[-!&NY1:O!sc%!&NI4:P!s]-S?R!&I+$!&L`,:T!&JZ$?SQ9hQ?S!s='S!&Ld$?T!#Z5%?TQ?S!s2%g02FhS?U!&LR+?!%H?$!&LR-W!&P'$:X!sZ%S?VQ:Z!sC'[!t'&W!t''WQ:]!t'+GJ!&KeC`!s+$aS?X!tG&?VpB!'Fz,?YQ:`Q:aQ!'Fa0p!&#<$FQ!&GG&7!%Zo-!&8D,!'CZD!'CW=8i!+=9-!s2/!$'F_8k!+pm9!$bsf3O6S?Z!s[;!'CC~!'CC16a!$`~76j!#e@I!%RW`!#:i$<f!$W'%!%nQ$!'B#9!'R\1?[f9!#c+9!'AoM!$SK41Qf2fr!%GR/!'Ai&!#3fGn0112V01!#HF$f0O1!sJ-V!#4X%c!sp-c!s+4!sp%c!#4X&L!#3s$!&yB;`!#4X1!&y3/a!#4X-!&x{/b!s]/0Q1QQ!&s{-f!#4U%\Q9hQ?\!s='e!#3P%!#3D%Q?]Q?!&XT&?U!&s^+?]Q8_Q8`Q9kQ32!&tl'?!u7'!%E,'2wO2S?!%FD+!#6g$2S?`!#{r$!%UO'13Q1fO1S?aO1S?bO2S?c!xw%d!#6l&e!%>a+!,B>$!,E?'!%>^,2wQ?_O!%>^,!tP%f!%;Q/!sl/!,Dz-?f!#aq$?f!+x,/!%>U+!sX%!,Di,!sX$2V!sX$!%;W0!tx0!,D8&?_!%;Z0!sK9f!%>F0Q!v^%?fQ1!%8?~3XQ3[Q3_Q!,<B'!wM%g!%Ye+?b!%Ye'?c!#mn0S?h!%Yh/?b!,<13?i!%Yk/?!,<12?j!%9k=Q1!$$D=!+On'yQ!%5H$S?k!$$G@=O!s/&>!%89&3zQ=RO3S?l!sg%m!$$RQ!#:3$f2Q4DO4S?nf4!#:S0!sL%?!s=/!#:`a!#jr$!#y-+?!$x_D!s=:_!$rg`!tV$=!#}?'?p!sVA=Z!,2pk!,2&I6`!$~E,fQ!%6aP!#<~o!s@;!$$1;!'l7Y!$&<-6`Q>lO3S?q!%0n$?rQ!'lS/?sQ!+P#0!x|C!+LtR2Q?a!%`8-7S?tO8S?u!#~/]!%`JT1OQ9cQ4sQ4vQ!+KS3f:!#|\+4O2S?v!#~>'Q1Df4f5O2S?w!$q#,?x!'[9$;!#@E-Q!+KN,?!&/W,S?y!#@[1!#@a0!#|g4!%aBLfF!$lG+Gf7fKfLp+01EO!#u5$!#uM@x!s+$!%a0%!s+$!$i9~!$i9@4y!#;U&vO2S?zQ4!%sV&!,/>&!%k^0M!$Q#$!,+`6!#=g'zO2S?{Q32Q?z!wX$S?|O2!#@4'Q1R!#>_%}Q?eQ2z!s7'!#?C'Q1R!#?@,}O2Q2Z!s\,~!%Sh0!sc'!#?:/~!#?:%~!#?:2!sU,!#?7-~!#?7%~!%Sh3!ti+!#>g'}!%Sh1!sH5~Q1R!#?-+}!s:'!#?-~!#?--?gQ?hQ?iQ!#=r\vQ?k!$?,3?m!#=2IA!#<u8!#=I/3Q4D!%LE$!#=/L!#<Z~!#<ZD4!%6['@!#71BY!#<Z~!#<Z6?q!#<Z/4Y!#<Z6!#8I~!#8I?!,B7%Q?wQ!,B#+Q!#7D~!#7D8F!#7D~!#7DyQ1R!#7A$@1Q4{!s4%!~R&!~F/!#7J/P!#7J5!uL0!#7V0@!$;k$Q@1!#7S$@2!$Lp'!#[l58i!$_hc[Q4P!|Z+3!z^+@3!zZCQ1O!#Qx%[!$=n&2[!#L?/5f0Q1Qf4!#V\%!#Vj%Q!#S&%;g02GjQ9Tg02I2Q6PQ12Q<IO1S@4Q5@Q@4!#~?/1!+x=%S@5O1S@6Q5IQ@4Q@6O2O3S@7O!%1K$[O1S@8O2S@9O2S@:Q!&kN@!$007HQ!-A|0!$-//@;O2S@<!#VW%VS@=!#xI%!&lr'@9!'WE$2Q@=!&l'%@<O2!sG0!#oC$9T!#[2%@>g02IRS@?Q9SQ@9!&l;,@>Q@<!'nR+@:!s5&!'<a%TQ6GQ5AQ1:g02JeQ5AQ@4Q5QQ@7Q1c!'%&'5O3O3S@@g02KMQ9TQ@7!t2/@Q@<!&mG8EQ!'8v%9T!#ca-D!$4L;!vp2!s81@5!vh/A!v{5B!$3U%@B!xE%Cg02LU!&x?5!sc$2O3!u?$S@D!&x%<@!$1b4!wV%5_O4S@EO4Q:AQ!'=7&:H!&x1;!'`~+O2S@F!v,8!$,H1@CO2S@G!$,H19TO2Q@G!$,H2@C!$,H@!u[$O4O2S@H!$,H-!s^$@H!''LV9q!'3]&Q:G!&H,$@I!&xM+7!vh1E!#|W'!'3;+eQ9oQ!'?n$S@J!#|S::p!'@b8mQ:B!#|7$!'3n,!'5K+z!'Ax+O4S@K!wa&!wB1E!$,/3U!{7%!'kK%g02MAS@LQ2f!#3{$MbS@MO2S@Ng02NAS@O!{U%O1Q2hQ1;Q@M!&p{<!-Mf0@PO2S@QQ48O4S@RQ1wQ@NO1S@Sg02OFS@T!t%%Q6z!$:i5!s%<!|@-6k!|33!s$7S@UQ@PQ48Q42!&-$$!$-d$42O2S@VQ4n!#:EBS!$tj:!$FJv!+ze%O!{<$!va$W!$FJG!#B2$@WQ=[O!%L=,6{!sr'U!#3<$X!$FkJ6z!tN$!#RE%@P!%>A$1D!s?$UO2S@YO!$F~,i3}!&2N$6!%:^$}i3~!s7&!%:|$~i40!s7&7pB2140i41!s7&8!s7$1i42!s7&9!s7$2i43!s7%7!t4$4!tp%?O:g02PRQ@NQ!z_,O2S@ZO6g02Q3S@[!sC1Q1`!s7$RQ@SO3!#7q4!~k7!~L%@E!~L%!}w'!|xC!$Ei<!z~+H!{/1H!s>7!{V23Q1kO1S@!&|>,S@!#<w,S@^!{^5_!s95`!#9:&`!x|%ag02QTS@bg02R@S@cQ4m!#9H6_!$ES%@d!sD7^O!'3#+Q!s8$]O1S@e!sI$QQ@e!sb%fO5S@g!#:+;!w6%!s8&!+iy'q!#:+'h!wO:!#4>:7wO1S@iO1S@!-62+2S@k!#5x9S@l!#:?0aO2S@m!#:?1@FO2Q@m!#:?3a!#:?Ag!#:?'n!#:?/aO1Q@nO3dg02RlS@oQ!'Vv+!to%!#@\$@<!';8+@f!#@A$pQ48Q4<Q1>O1S@qg02T<S@r!#A#$TeS@s!s1%UCS@tf0O1O4S@ui442bspB0144S@vQ1qQ!#;\$2fg02VCS@wQ1?O2S@xQ2hQ!s4$g02VlS@yg02WUS@z!xh$;Q@df0!x86!#:}/<!'Ga&Q:C!#<5%{!|g+:b!sS1p!#<5'!#<O+e!#;R+S@|!#<5;h!#<57:;Q:E!#<54!#=:'z!#=:+O4S@}O4O5!yl$!w<&FQ82O3!yH'O5S@~!#N`$4!#<?%b!#?6%@lO2SA0g02XESA1!$8]$1E!$s/$Q3oQ=KO1SA2Q1qQ@pfpQ4!,L-$aO!z-$1aQ1rO!$~z$YUSA3Q@pQ@PQ1D!sh$NQA2O1O2!'7O%@p!#GX+!#GU$!#Gl$!-R`1HQ5!'>8/SA!%69$!#H<+;Q!s9%g02ZcSA5Q@<!}h$f!'85$!sF'6SA6!#;}%@PO2O5O:g02[mSA7QA0O1O;g02]5SA8!#6r/:!tw$;g02^ESA9Q@~O1i451v!z;$5g02^mSA:!#>F%@pQ@QQ48QA6f0O6Q1;Q6N!sP%SA;O6Q@L!#7{1!#?y+q!#?M$A<Q@SQ!#?@-@UQ1p!#>;-!#>0GT!#>0~!#>0>1pO2SA=!#>0MA=!#>0'!#=rO1p!#=r'1p!#=r$!#=g0!#=\$!#=Q$!#=F$!#=;$!#=0$!#<}0Q@ZO6Q!#<c9!w[$!#<c6G!}}6!~z&h!~z%!~M'@}!#<c&!#7c/F!#<cO!'7M$SA>!#;]3A?!#;]%A?O2O3SA@Q@bQ!#;S:!sg$!sM$A!sD37R!s?%BQ:wO5SAC!#;3<{!#;3524!#;3&AD!uw:!#N94!#:{/AE!v>8O7SAF!#:{/A@O2SA!#N<2@kO2QA!#N<3A@!#:{@!u^$O4O2SA!#N</!s^$AHO3dQ!#:v3!#6`&1q!'F'$AIQ48Q@vQ24!~X$=Q!#9u,Q@yQ!#9k'AA!#9kDF!'\<&Q:A!#9k$AJ!yo,!,&_0:h!#Nz+!#:,'e!#90+SAK!#9k;m!&oA'AL!#9n0GQ:p!#9n3!#:s+z!#:s,AMO4SAN!#9q2k!#9q2AO!|D$!#9q3AFO2SAPQ!#9l'!%-Y%Q3pQ24QAI!#9d62!$r%$A3QAIQ1p!~f&1N!-<~%!#9_%A!,XP31qO!&IX$!#9>-1p!s9'A5Q1q!'JH-!sA'6SAQg02`7Q1pQ3p!$j/$5O:QA7QAPO1O;Q!#943AI!tR$9QAOO1!#8X$Q!#8}'AI!#8E$QAQf0O6QA;!&Ud%;g02a>SARQ2I!,VA$ASQ!#^%4D!&{--A!s'$U!#]P'A!+Lz31QQ6ZO2O2SAWQ!sE+AUQA!'Jd&AUO2QAWQ@?!$3:&QO2O6!si,6K!si+X!v9$!sy&!#\Y&AXQAU!#]e+AS!s5&!,]O&Q2JO3SAYg02bDSAZ!uV'!sg,YQAU!#]B8H!z|6!{y%!#3q$oQAKO4SA[Q2TQAN!#3t%!#3U0G!#6mA!$kIF!#LR&!,/8$!#6|$!'I[3SA!#bB3SA^!#7J&^!#6b$_g02cLSA`!'W\+@!$jN,!si$!'W\,!$k/,!t?$2O3Q:vO4SAa!#7K/!ux%!vE0L!$f|4!x[$SAb!~C-AMO!,iO?@iO1SAc!uI+2SAd!v|8!#^f1A_O2SAe!#7P1AEO2QAe!#7P3_!#7PAa!#7P'f!#7P/_O1QAf!#^fV:B!'jh&Q;7!$\X'!yl%!$ip0:m!#6g+!+0S,!#6%'O4SAg!#6g9e!#6g+h!wU06DQ!'ld$!#IW0!#7o'z!#7o&SAiO4SAj!wl+!wE1H!#^i5!|^$!,>^-;g02d8SAkQ2JQ1EQ12!/&'$AlQ5@QAlQ2vQ5I!s/%!zd%mO2SAnO2SAoQ!#423?zO2SAp!#3|&!$#_$!#3C&!,da04yf0!#pn$AqO2SArQ!s^+!,dg&ApO2Q6ZQ!,dW&Q!,dR1!#Fl;V!#Fl:75Q7@!&rjJ7fgfvp!&rj4!#DrI2!,N^34yQ6Z!vg%2!ud$e!sE6An!sE4Ao!s5&6Fg02e?SAsQ2Jg02ekSAtQAlQ1:QAmO3SAuO3SAvg02fVSAwQ2JQAm!#6N-vQAp!#6N8I!~{'!zo4!z^2Ab!z^&SAxQ5qQ!z?E!#6\<!#6D3!s+0!sS';!/4e&Ay!#6D4z!s95{!#6W&{!zq%|g02g_SA}QAs!#6<6zO!'rw71SQA!$zB%QAmO4SA~!#6W0!vH-!v%%!~E0!$ul&!{+$5wO4SB0Q:bQAiO4!#6W;HQ!#6O/B1!~0:!#6O0|O2SB2!#6O2dO2QB2!#6O3|!#6OA~!#6O&B3!#6O/|O1QB3!#6OJ!'jC$ADO4SB!'j5'SB5!ys3!'z?1Ab!'r4&B6!vp,;9!'vD+!vW&!v81I!#5B6vQAp!#5B/QAkQAU!|p$SB7Q!#4l34yQA!$6M%B8O2SB9!#4w0QA!#4t,ArQ!sF+!#4_&B9O!,rH&AUO2SB:Q6[QATQ6\QA!#4dCWO!,;JJQ!$'n'!,qe:!$H,+?!$[KP70!$/WC!$B#J!-:t%SB;!$B#$B<!%FMP!$[:~!$[:,!#X0\!'L\+B=!&}:/!uQ[q!tDA!v_%!$E`'!'MTg<3!#Z9G<3!,2l2B>!%DpY!%D^]?`Q2VQ8Sf3O2Q!,jJ8Q7=f9O!$E8-f;!$Eo-3O!&9v-6o!sK&!$?d&!-uM%?w!,?swf0Q7B!%C=1!#?]%!#Mx'f7fhfw!#?]&=!#?]hB:!#?]&B9!#?]5B:!#?]&!sE/B7!s5&6FQAsQAUQAuO3SB?QAw!s4$!#?@-B?QB9!#?@8!+65&!#8K-!#8+-B0!+/J,B@!#8/@!#?2B!#>{-!#?81nO1SB!$,]4BB!s95C!#?$%BCO2O3SBDQ!#>{-1S!,YS$BE!#>h+!sl$!#?'+!#Nw-BA!#?'-B!+#?6!#;i$!#;X%f!#K,,!%7w%QB9O2SBG!#BX%!#Z\$!vI+!#N\5!s%';uO1SBHO1SBIO1SB!,[C+2SBK!#<19!#?C/BDO2SB!%4v2B1O2QB!%4v3BD!#?C@B!+#\'B!%4v/!s^$BMO!+#\O!#?C$N!'MK+!+2@16D!#?2%!#^'4!+1s1Ab!'p#&BO!zV1!+$B'BP!zV'!vT0!+$B6!{q$!#?_1RQ24QApO2SBQQ!#ZY623!#MS$BRO2SBS!#ZV'BT!#ZV223!#?I&!su$UO2O2SBVQ!sP+BSQBT!#?x&S!w,%!s=&SO3eQBVQ@?Q?zQ23!#Zm0!%%{%!we$WQ!t$'XQ6MQ23!s6%!~M+X!ss&!s5&Q!s5&!#Zx%!ub$3SBYQAZ!up'!sb,YQBS!+#XF!xJ>BG!xJ+SBZ!{t$!wgB!#[%E!#33-3!sG4HQ<!/G^'SB[!#3;4!#[<4B]!#3N&!'}k$B^Q!#Z|-!#KK-B\!#KK0!#ke,!t:$!#[?55O!s{%_O4SB`!#3\/!v1%!s2&O!#Ka;!y4$!#Ka$a!{R,!#Ka;!#3D0b!{n:!#3D0^O2SBc!#3D2KO2QBc!#3D3^!#3DA`!#3D'd!#3D/^O1QBd!#3DKk!#Zn'!u}$!u6$O2SB!,,`&!'{}1BG!~|+fO4SB!#S#3!'{^1A!'{^&SBh!#L20dQ;!#L2/!va0!'{M6!|9$!#3Q6!#8^$iQ!#3Q9!#L,$jO2SBk!#3Q+l!#3Q;!su%m!~O%nQ!sP+BkQBl!#3Q&k!#3Q+kQBkO3eQBnQ@?QB8!#3Q3BWQ!su'o!#3F&!#>m/o!sh&!s5&i!s5&!#3F'B9O3SBp!#3F%B!$Fc-BpQBk!#3F8L!{Z'!wj-!wK/Ba!wK,SBq!wNA!#38BH!#38>!$4G$SBr!~s5!+KL4B!+KL&B!+KL$Bu!#3-/!~k0s!#3-<r!sA0!#@+'B!,&|$BvO4SBw!#wg;!{}%!s8&!#wg&!xc$5_O4SBxO4QBeQBf!#?d%q!#gB>!#?T$!#ZM+2SBz!{S:!#360uO2SB{!#362bO2QB{!#363!+KPA!uc$!#36$|!#36/uO1QB|!#gBWm!'en&Q:!-#H%B}!$G&'<=!vp1o!'gx'B~QB!,P2,BG!#3%&C0!#w1:<!-PL8AbQ;5O!#gE/Ba!#4^,z!+1]+O4SC1!{J'!wE0L!#3r6pQBk!#gB2hKSC2QBSQ!-NE1!xZ,~O1SC3!{,$C4O1SC!,;X$QQC!,;X$C6O2SC7O2SC8Q!#4]2g02iRSC9QBR!s|0!-Mf,C:O2O2SC;!#Z&1BRQ!#gx1C9f0Q!sU'<Q!sX+!#Z<&C;!#Z<'BSO2SC=Q6[QBRQ6\QBR!#Z<5!'uN>!$YRS?t!$cPfi!$/oHi!'z|QSC>Q1OQ?d!#Ri+!&aE$1O2SC?!#Rs$C?!'z45SC@f0Q?zfB!$ZW-!#Qb[C9QC=!x3&!x0$e!sE6!-9t$!yj%A!sP4C8!s5&6Fg02j0SCB!{#$!$>j&C6O3SCCO3SCDg02j\SCEQBS!zq$6!,Gg,CDQC;!#9]8M!}e6!~e%BxO4SCFQ<=Q!~8'!}9C!#R0T!#R<6C4!|@,GO1SCHO!#9\2C!/fu3SCJ!#9o%CJ!}c%KQ5KQCB!#9921SQ!sd$!#yu8!t:$2O3QC6O4SCL!#9Y5!v1%!vH&!#5b0!#9_$C;O2SCM!#5m%!vX2!#Ea5!#9Q-CN!#529!#9Q/CKO2SCO!#9Q2zO2QCO!#9Q2CK!#9Q@!u[$O4O2SCP!#9Q-!s^$CP!#9QWe!'z%&Q;!%WG+!yg%QQ<!$8j0<!+sW'SCR!#9n,eQ6D!#8n%!#9N;E!#9N;o!#9&$S!#9Q/!wr,z!+C9+O4SCT!wd&!wE1M!#9Q5!|Y$!#FE0C2QBk!}z&!t+$!#FE0C9QC9QBj!,{D$CV!#7~'W!#8U1CV!#8U+C<Q!sF+!#8C'W!#8C+kO2SCXg02keQBjO1!#4&5X!#4&'W!#4&6XQ!#3w&!sE-CU!s5&6FQCB!uM$CO3SCYQCEQBk!#3_4YQCW!#3_8N!wp0!xe/!xT2CM!xT+SCZ!|;$!wUB!#3mB!#3a4!s%'!#3V$!#RO4C!#RO4C!#RO&C!#RO$C^!#3V/1SQ;[O1SC_!#3C,!#RW<C[!#3^/!#RA0C!#RA,!zp>!#3d%WO2!zx+!#^t?HQBHO1SCaO1SC!%sD+2SCc!{L:!#3k0^O2SCd!#3k1CNO2QCd!#3k3!#RNAC!#RN'Ce!#3k/^O1QCe!#3kWk!+,\&!vD$ZO4SCf!#3n&Q<!,$U0<!$fB+!#4,+!z:%!#30%g!#3k;?!$-]'C!#~}3<B!#F>3!{B,z!#4p-!{9'!wB0N!#3h6YQCW!#3h&!#CP4!+&|\!#o{BQQB;!#Br'!+9CQ<6Q8PO3!#mb-Q!+8n-!#A|H!ss&1RQAT!%Kb'1!#GD$!%V;0!+5f9<!-GP<!#Uz$AqO2SCiO2O2!-vA/!wS$O2SC!-~d&<@!yY-!y?$!+50:!+4f17bQ<E!y'5!+4>,!td/!#8k$CiQ6WO2!#7W%O2!+4^2!yK1!%ip/!#8p%!#98$2Z!u]&@!~E$kQ3c!%qM$2!&WU%C!#Y9&0g02m6SClQ!sL$!#}fB]O3SCm!z79C>QC@f0Q@1fD!#G_U3!uw$kg02mYQ2[O1SCnO2g02n7SCoQCkQ2[!tm6!t\;!$TsC!#K`EP!{lBQ3b!$SO<SCp!ub=!#<#%O!uj%!#>P%q!w]$!x1,BR!w~4BRO3SCr!x[&Cl!sJ%!~|7V!wkA?zfF!wk[BRQCnO2QCoQBR!w\9!tM%!uxKBR!{]%BR!uu+Ck!~K6R!#8[D<BQ:!-#i$!}m$!&-$7!}%'kO2SCs!#[S&CtO4SCu!~e,PO2SCv!t87V!+B?&SCw!#F2+!,+O,OO2SCy!#3<0?O!#F?=!t#,!/4Z%Cz!&,l<!#4w&RO2SC{O2SC|Q<C!#:\$}!#3t/!#4t'!#>t+<O2!#4F%!#3\9Q!#3\;1W!x^$!zW$!%?o$SC~!wmGCuQ!vg+CxQ!v8/7b!v86!u<D!#62+kQ1WQ3c!%B'$D0O2SD1O2!uZ`CkQ2Z!s+$!uZ%D2!uZb!u&0~!sz%3!umQ!#9C'!uGMg02nZSD4!$V,%P!#7l%!$&z/f|g02ogSD5!&_G0!'|~,!#8_A_O3SD6!#\Bm!#7>@!/\?$e!$6,3!$4G?p!s[0!#[~CD7!x^$V!0$[%Q2VQ6o!&GH15SD8f0!vS/f[!#6MVfdf`f\!w'6!vr:!%@->!%]i=!&_//!&tE9?n!&tE%!whDg!$;Uo!&Ya-8j!$;OJ!t0@e!$:$0D9!%Z@~!%Z@eB=!%Y5/SD:!#e-BD9!uyA!&XM$!vm+O7!&X%_!%GUW!%kp$3O2SD!$9d,2!'-l$!&Vz'3O2Q8q!%YD:?v!%Xk-SD!-}S%!%YC$Q32f5f6O!$:1T!%HPD!&VE11Q!#65/!~S&f7fpftp+01@!$:3T!~RMQ1!%F6w!/35U!s%X6!$QW3!s$QSD=O1SD>O2!#8DO!uY%!#mF+!#8DC!&'&$Vf0QD>O2!+T[$!0'&15SD@f!06H$HIfc!#8?U<g031CSDAQ!#X1$2YQ1<Q@qO1SDBg031]SD!+Z^&Qg032bSDD!'Q@%<]!$5e$DEQ2ZQDE!%:;$DFO2O1SDGQ4!,D#%@qg033`SDH!+@?$SDIO3i461wpB0146O2Q!tN/DBQ!tA+RQ!sn'DI!#P/$46!#A02S!#HSEEQ;!&Oq%Cj!#HS'Ct!#Sk-QO2SD!,PL0Cz!#Z:'!#HF+!#Au0!#EY-!uu%KO2SDLO2SDMO2SDN!#G0%!#H7D!-K/%D!&H:8C|QCwO!#Tl2!#C\+z!te3!#Dd'!te%PO2SD!uZ$RO2SDS!#Cu'!#CE7!0N^/!'D<$!w`2T!w`0Q!#C]'U!#C]0Q1Rp+01BQ!#CXC4|!yY,!'YP%QDE!#@}$!+=y&D!07,&DF!#6b0SD!#DA=eO3SDW!#4y8D7Q!#Ao3a!|VOi47!%>'%!s=%!+JV$?O3fifefa!uS&DTQ!tp2!t_:!#:_>!$VF:D!-OD/!#AjI!#VlD!#=C'SDX!#B?n8jO3SDY!$Vn$DZQ!+]#7!t6:!#ApD!#@9D!#7LEDY!#~AGDYQ4[!u3,!#@c~!#@c:9cQ2VQ7;f4!#@F$!#?x+Q1D!#?t$SD!%Zm$QD[f7!#@'~!#@'%!~X+Q!#@'08fvfzp!%a_2!#:FF!|c'!|[SQD?Q!#;g-i!#;gR!~++<!#:@;VQ!#;V-@1O2SD\Q2ZQD\Q4!#DV$1SD]!#:c2!#;:=WQ!sU5!#;:2X!#;:DDOQCj!&SY,p+01SO2SD^!#;G9VO2SD_!#:;8<G!&S^5p+01UO2SD!/_m,D!#v\'VQBe!&Rv'!#;DC<!$7W%!#;A9!sN,=!sz+!#;O/!t_+TO2SDa!sW'zQDS!sc,!#>B%!#;>=W!#;>CY!wd0!%=L+!'7v0QDL!%=U&3RFSQ!%?l$1NQ48!#A8$bQ!/fF%34_SDc!#KG&!yI&SDd!#eL&!0W5$!$2O$yQDLO!%;F&DL!#;Z%eQ1DQ2y!zC&23Q!0&2%HI!$jE$DfO2SDgQ2y!t%%h!~b%!#\R,!&:'-!si%2xO2SDiQ1WQ2yQ2ZQ2y!ti+j!tQ,j!%Se'!sR%DgQDi!sL%k!t4,SDl!uD'!0TE+wO2SDm!tF,!sg%!$Sk%_O2SDn!|T$n!tF+o!tF,o!tF22y!tF+p!uT-<jQ<nQ<oQ<qQ<rQ<tQ<uQ<vQ<wQ!+So1<yQ<{Q<|Q<}Q<~Q=0Q=1Q=2Q=3Q!+Q$1=6Q=8Q=9Q=:Q=;Q=<Q==Q=>Q=?Q!+KN12z!$7F%8O2SDq!wt&r!+Q_+!sD%9O2SDs!s3$~Q42Q2sQDs!uk&!ux$!s3'O!+L^&DtQ31!s>'SDu!+Nx/!#px&f:O2SDv!sJ&!$da%Dw!sr&!sp'xQ34Q!sL+y!+O1/!sp+;O2SD!+Uo$SD{!wL%D{!+OF0D|Q36Q!sL+}!+Nn+2!uR%3f<O2SD~!x$%!+OT,E0Q37Q!s?&SE!+U~,!tO+=O2SE2!s`%E!u~,E3Q2sQ!s?&SE4!sZ&>6!s7&!%o7$!+Ot~!+Ot0Q!#=/-!s%H!+Ob1!+N4&A2O1SE6O2SE7!&=3&L!'>]0!0Ry'6O1O2SE8Q=JO3SE!+L|&!+M6'!'T~+|O3SE:!#_s,~O!1'L'!+Oc$47!+Q?5E!0Oo+!+PN'=JQ3wO!+PC14!tz/y!sz-!#a8'=R!#a8+!+R>-E6O1SE;O1SE<O2SE=O3SE>!#aV%!s$,!vN9A!xZ$?!s:&!uw+!&@e'>h!tC,=R!ug4!0S/72[O2Q!0R`-!+RI0E;O2SE@!0SF23Q=L!s:6G!0SO1=BO2SEA!v2'Q!tv-y!wX/!uv-Q!+Q[N=X!+QQ1=T!+Q59?O2!+Q2-SEBf@Q=WO!+Q0:=U!+P~/@!s2-!+P~6@O2!+Rb-f5Q=!#<l%SEC!#KgB=t!#K:C!s=:!+QCI!+@V44PQ=^O3!0L,0SED!tW~!tW$!+Ri6=aO3SEE!&Bv0SEF!tZZ!+EpDDX!ttA8j!+I$4EG!t][!+I$Ju!+EB5=hO3Q8j!v60H!v6|!+LCB=k!v60SEI!t`%J!v9~!v9$!yL-=`!+HG0SEK!v-|!#V7E!'KA%zO2SEL!v6+M!saAEL!vf2N!u@%O!vf~!vf$!+O{,=jQELO3SEP!#e{+!vf~!vfI;[O2SEQ!v6+RQ!+OX~!+OX'!#5u-=nQEQ!&P-M!+M]bb!+NT0ES!t?D!+MfC!+M9-!wWWiQ!'kN'=u!#]Y$ET!#[kG!va%ET!%cw'!+Gt7SEU!s3,!s$,!'Nwc{!s+$|!s+$}!s+$~pB013!&tQ$!&u{$!&ti$3i485__x1!s}$48i49!s5$!t-$4!sz%!,Xd6!s%M4r!+FJ7AO2SEVf:!#LP,EW!sP,:Q1DQEVf<!sF/X!+C|/6O2SEYQ32f6!#LN0EZ!+F',DQ23!sQ%[!#N+'fBO2f!+up-E\!+Ej-B!#Jh%!'OW'SE^!+E++>!sm,:O2SE_fC!sp/`!tr0!/Lp$fC!to2a!su,=!u_$_fDO2SEb!sn'!sk0!sA$cfK!sf'!sc,A!tZ,;O2fE!tW,!sG&DQ28O3SEdQEd!#{D+AfB!#{D/D!#so$D!+FC$!tE$!+E9$>8!wn%e!#T3'Ee!#NO$!+E\-23fBO2SEf!+EO%O!#bL@!ux$g!sGA!s+D!'SoH!+E;Q4!sh$4!sh%!,_p+!+DS'IO2SEhf5f<fC!+DH&f!+{_&!#n9&!%Ps'JfBfQfXf3f:!+DN4p+01Yp+01!s0$ap+01eOQ!#c-8!&Fp$!,9R$3!+D9%!s+$!sP%;!s+$<!s+$=!s+$>!s+$!s\%@!s+$A!s+$B!s+$!'+d$!'+w$!'#@$F!s+$G!s+$H!s+$I!s+$J!s+$!+Bo~!+BoFDfQ!0`g%HI!&XO-!#u<'Ei!#XT%CkO2Q!#s4+PO2SEj!z61k!#s7<j!%Hs5|!#x0'El!s}&BR!t30KO2SEm!t31n!#hW%!0_~$!#hA6SEop!#hD3i4:!#s[%!s=%!xM$2?SEpO3O6Q!&[N1!s<&4zQ!0c}/!s=&!#`e%!#b},!#a{&!#ap$!'t712SEqO2O2eO:!%iN'!%zQ+DM!%zQ$ErO2!#d&<Q!#d&/DbQ!#cU;Q!#`b+Q!v|&sQ!#c$6}Q!#a{'!#al;}O2SEtQ2ZQEt!#6e%SEu!#4_+u!#4_$!#aYY!&^G$!tr%v!#`S,!&^J&!#`I$!sI+wO!&^U&!s6%x!#8i-y!&^X%!sA%z!#`O/ExO2SE{Q32QEx!#8|1|!&^a%!s^%}!#`=/Ex!u`%Ex!#`$0E~!&^g%!s[$F0!#_F+Ew!#_n-F1!&^m%!sN%!,3Z,Ex!&^p,SF3QEw!s='!#d>NDrQDtQDuQDxQDyQD|QD}QE0QE1QE3Q!#`M$!#`B~!#`B4Q1!#@PQ!,0{:E?!#^b+!,/E&=M!,0#5!#^b+GQ!12Z$!#_^2E=!t'0E8!t'0!#_g'!,01'|Q=O!#[x-5!t8344QE=!#\</O!#_25E@!sU'!#]N'I!tE,!,0;6>iO!#as;!u;5!#^X,!st+!#bk'=!tE-3~O3SF4!t&=!,587E<O1!$hV%!t&&!#_F,E:!v;@>!v;4!#_W9!#]Kf!#\<D!#[&D!#YmD!#X^D!#WFD!#VBD!#TJ~!#TJ$pQ4QQ!#T<~!#T<&ER!#WDAQ!#^<4F5!s|+!#N{~!#N{HpB014!sh$!#Ni'!#N`XEWQEXQEZQE\QE^QE`Q!#Kj,Q1Df=f>O2Q!#Kg3EcQ32fD!#:O/Q!#IS~!#ISjf0Q!#I@mZp+01^p+01bp+01fO!#FL$!#I@~!#I@~!#I@~!#I@4EiQ!#He>k!#He$!#GW6p!#GL-F!$}_$!&kY-!s9&!#GI2!s=&!#GI5!#Eo%EsQ!#G5?R!#G5$F7O!/Wt%Q8tQDM!%<8%:wO2SF8O2SF!/W&'<!0v1$F:!$GN$QF:!$,2+]f0!$Fs'1;Q@uO2SF;Q2Tn10112b00021014400!sI%f9O2SF!&hI+F!&hI3DLQF!&4R$!sB&OQD!,{c$YQ!tR9Q7a!tS%!tH;!t>+0Q2rQDB!$Hq$QDHf8O1O2QDB!t'2f0!sr;SF>!su$i4;1opB014;!u7%f!%?,&F:Q6D!tA,VQ4kQF:!ut&!vx$?O2Q@rQ1:Q@s!s+$t!tY'1O4g035<SF@!s6$6!u\,\!#L8&f7O6!vF&2!su$AQ;AQDLO1SFB!%Y-4DMO2SFC!vr&SFDQ6M!w&+6!vs<\QFD!vsB?!%-&%!sf;9!sfG!&<2$DM!&?C$FEQA5QDM!&:7&SFF!tr'g036@SFG!t-,E!&?o$O5SFH!t\0!s5$QF:eO3!&KR4ErQ@Sf2!&G0?!sJ$O3!%/o4_!$7w<!$8'0C!/qM$QD`!$:-1ZO2SFI!$:-/SFJ!sF,]O2SFK!s{9D!06v%FL!$oX'FM!sa,\O2SF!'o[,!$:7-DJ!sa&!'g-HDa!sU&P!$:=C!tM+R!'u;&FQ!$:J<[O2SFR!sd'!$:J0Cv!sf&S!#|a%FT!$:P7^!%3BA!s%+!%@11lO1SFU!$Wz'FV!$X53FW!%3-%FWO2O3SFX!&J~2!%?a-!sg$!sM$YQBv!&Jh$FZ!%?L5FJQ!xA+FMQ!wj/!~t%:O2Q!w`/!uo+!%?H4!%2[/F[!v68O7SF\!%2^/FXO2SF]O!%2^1cO2QF]!%2^2FX!%2^@!uZ$O4O2SF^O!%2^,!s^$F^O!&Jd6^!}e+f:Q!&JU@FY!&JUCFSQD_!|g%FR!$Cb9^O2SF!}f1FP!$CT'!|q,!|6$!zq%!{}E!/g0%F`!{};FL!{b4!x],!{U$!xV'!&Jd1Cc!&Jd2Fap+01_!&Jd3F!~F$bf1QA7QFb!&H`8FEQ1;QA9QFa!&H`4FE!#9B$!&JZ%FE!y~&FAO2SFcQDM!s@31DQFC!&JY&FcQFF!#9<%!&JQ$!-ms/FAQDLQFBO6O6!&Ig1Q8tQDRQ!#?F$dQ!#;v'!#954_!#?>&!#?3@6O2SFe!#?3+f!#?33Q!#?3'f!#?3&Q!#?3>_!#?3De!#?3:5!#?30F>!sR+!#>c'5Q!#>c/e!#>c75O2SFg!#>c7!'#b$4QF@!s1$!#>^,^!#Ca&f4!#>^%!'%m$SFhQ;AQDQO1SFi!#>^5RO2SFj!#>^'k!xH$Q!#>^B^QFk!vFBg!#>^>^QFd!sfG!#>^%R!#>^%lQA5QDR!#>^+m!tr+!#>Y'^QFl!#>Y+n!tW0!s5$!#>Y:F7Q@Sf3!#>Y?!sJ$!#>Y6a!#4bBO!#4J+WO2SF!&XF%FN!#4o9_O2SFp!sj1`!#4o+!#51'!#9;&<O2SFq!#40%O4SFr!#4|B!#6A$SFs!#4|;P!sp%t!#5#0K!#5#0!#6:%!#:Q%!#:20`!#=BJ!%I^0!&AH-SFu!#=?4v!#=?&!&I5$Fw!#=?2!%IB-!sg$!sM$x!sD3C_O2!/%R$5SFy!#=R/!v^/!ux>!wC%7O2!v#3!%I?5HQCaO1SFz!#=Z-{!vN8O7SF|!#=Z0wO2SF!0Z_2F[O2QF!0Z_3Fw!#=ZAy!#=Z'!0Z_/!s^$F~!#=Z7`!|f+f7Q!#=ZAx!#=ZDQ!{Q,XO2SG!/Y^$!vz$!#GC-G1!sN,`O2SG!/5`0Fs!#G2'G3Q!|>,!{|'=O2!{,&O4SG!#=wB!}K&SG5!{y<`!sp%6!y#1!}D+!{y%L!#=z7F[!#=z2G7p+01a!#=z4|O2SG8!#=z$G8!#=z9lQ!#=z$G7!#=z5l!#8^$!#=`&l!#=z&hO2SG9QDR!s@31DQFj!#=z&G9QFm!#8X%!#=z6hQDQQFi!#=z5g037MSG:f7f<O2SG!$vb'!%j|,38RSG<!+8|%8!%XX&f=O2SG=O2O2SG>!#;`-!#=h'!s[+7!s[+!t3$!/JR$G@O!%xY&G@QG@!%XZ+G;!s5&6Fg038oSGA!tn$3SGBg039[SGC!u#%!%X]'GBQG@!%X]8!&WZ&!ye/!y#>F?!#7;+GD!#5}&!~U0a!%X]D!%e11!sA5mO1SGE!#6%3GF!s95G!#6<%GGO2O3SGHQA`QGA!#LR5!sd$!%XU+!#6T-!t:$2O3QBvO4SGI!#Lg5G1Q!}e+!}T7QG>!}U-Q2TQGDO4SGJ!#Lk9!#67+SGKO2SGL!vc8!%XK1GHO2SGM!#672{O2QGM!#672GH!#67@!u^$O4O2SGN!#67-!s^$GN!%XKVFL!#58+YO2SGO!#5`%_!#5`1P!sN,aO2SGQ!w31!/%W+GR!w>,!%eR$!#4e$!#LOC!#7'%SGS!#5V;sO!#LO3!xE+zQF<!#6l,!#Q|&!wm1b!%Xv56FQGAf8f=O3QG>!0+h5!s_%!y/&!xe:!#?I<H!|P4!s/5!sG$6!#?Q'SGU!|F3!s$3SGV!|V'V!|V%WQ7kQ!/i}'!|V0U!|V0!05|/t!sA,!+UD'!/CW%GXQ!+U0$G!/7:$GYO4SG!#Vb&!v,&!/c11G>!/is&G[!#?k6!uk'9NO1SG\O1SG]O1SG!'9O'SG_O2SG`Q;w!+P-1Ga!|~HWO2SGb!|~2GLO2QGb!|~4W!|~B!#Vk'Gc!|~0WO1QGcO!+P1@GPQ!|4+!{{2!#4/$!#9M1!&X7'f>O2SGd!#9M$eO2!|O0!{?'!/0a0!{>5^!wa6!/gl/GL!+N]+GYO3!+N]'GL!+N]6GaQ83QG[QGKQG_Q;v!+N]%GY!$p|%G_O2Q?Q!+NR&G[Q!/ga/!tU+e!y8&f0O3Q4l!sF3!v32!&$-'f@O2SGfO2O2!sg/!$wO1f!#5HEsQFN!#5;$GQ!#Lm9dO2SGg!#4U8FI!#e+%!$wB2cO2SGh!xS<G?!u?&AO2SG!$pM$GjO2QGS!#5uGFR!tF&!#dBA!#7h%O!#d5;bO2SGk!sW'zQFqQG!%h&0!/ha&!}=6!z3/e!$wd-i4<2K5pB114<!/ha+!xD::!xD+?O2SGl!xD-SGm!+>g%!/hu;Q:M!#V>%!v{,=!sv&BO2SGnO2SGo!w$%pf!/i@$Gq!/i@C!sz%!wZ$28!s[%r!/iH-GpQ:Qf0QGoQ6[QGog03:bQG=QGng03;hSGsf=O1QGsfBO1!#3>$t!t22Go!t&+u!t&%9h!sG1<QGd!uC&CO2SGv!t]&SGwO1SGx!s\%!sY%!sV&l!sV&D!vf%!sS$y!+6;%1!$KZ%4lQGw!+61$Gz!t@,GyO1SG{!v:&!sS$9jQGw!+5|%GzQ:^Q:_f0!t7$fQ>>O2SG|!/fe&G}!-PF+!s<$O3SG~O1g03<o!#Xa%j!&Y~&TQ1R!$Lk&p+01X!#zfHzO3SH0!$DP2ElQ!$Cu&!%1#1!$'P,!%o'=!$/89!$-n8!0]B~!0]BH6j!$]YF!%Qj+H1!%Ov+!%FqP<!$\g,!$0`J!&b^Z?[!%GN$77O2!$-C9!&a5EA!0\I:p+01\!-rb-!%3KL!$%T&!za<!zP@!z>F!wO?<4!wO$4!$^/'!%vCLVQ<7Q<!vm%!%v@\!uzi!%pP^6bQ4aQ6b!uyBQ2V!#3X&Q!$YM+0!ud`EvQEyQEzQE|QE}QE~QF0QF1QF2Q!$H[1!$Fc;!%StT!$<8Z?Z!~2E!$lV-H2!$=o0!sb?!-nm$!$<t+!+N+H!uy%!$`d$!'tE%42O2SH3!$:F'2VQ8!%3/$!~S4Wf0Q4wf4f9O!t'%:i4=6__sat4!wl$=i4>!s6%5!s6$!,-O'!$5cJO;QDAQ1>Q1!,3e$!%8~0kQD!-j5$RO1O1SH4!2V<'!%Rz%Q1`Q1>f!{E$1>O1SH5O3O2SH6O3Q>P!#;R$g03>BSH7f0!/bP%!t8$!2c8&!s>%!$5H$!sJ&1S!/]%$H!#^@$!0l;$1D!y~$!-'`+!+7`'H9!sk+O!vz$:!#Il%V!%@7%!uT:lQ!uG0!u&$!sb,!#Gs2m!#GsD!#Et+K!#Gy%!0@/$!#ED+hO2SH;!#H69kO2SH<!sx9GQ!#Ue$H=!#H94jO2SH>!sR'!#H94v!#AG%HO!$K#&!tw,p!#GE'!#W8Dk!tQ&?!#HDD2!#HDAiO2SH@!sW'!#l%&C!ti0_!ti-!#We&`!#H@-l!%@~2!xS7n!xS:!sQ6oQ!{G<1Q!{?%!{<-QH7f1!{7:1!{7-1O1Q!{/,!zj%1!zj'!+kv21!y{EH=!ve,gO2!yw2lO2SHA!yw:oO2SHB!xL9!sK+e!sz+!y~3nO2SH!08^,!#Tf7G!,n5$!y~2!{o&!y~H!t>+f!tX+!z,Cg!z,BmO2SH!,'h3GO2QH?!yw=20!yw2!yF121!yF=3!yF94!yF:4!yF-4!yF64!yF'g03?Ff5O1!$De&GQ6sO1QH7!$%%%!sj%5!#6C%|!s^%!$d[;Ck!u6'!#KP'!%Ii1!uU'1O2SHE!%In$Q!%Ii,!#7+'O2SHF!$e?8CkO!$d5&Ck!#7^-G!$eD9!$e8-2y!sc+2y!#8M,!%Hr-!$er8Et!s`+Et!s`/!$eYX!#A?L!$btL!%Cf~!%CfW!$_~0!$`w'!$]g->LO!$b61!$bT+!$_C,!2jr&Q!-j+8!-kO+!2mt3!+Zi'3}Q!+Z[$O!%?7+!%?3PV!%?3-SHHf<!%=h,!%?;'!':%%!%?R$!%>|4>Q1Of7O2SHIf<!s5&9O2SHJ!%>y-!s=$8O2SHKf5!%?n%O!%cPf!-S0+HL!$\qY!%?<`k!%?<2!$^G{!+q39>O6SHMQ!%6S$!$a+~!uy2=fQEL!unN!$_z,!tky!w`&VQ=dO3SHN!%8K0Q!wi~!wi+@0!wl;?O6SHO!wi~!wi'!2i~%!%8'&!+KW8!t2:!%74D!wGFHN!-^T+m!}S+P!t$aZQ!'EQ-SHQ!wPC!-YGK!,dh'!yT%!-X{&=w!-Xp&HRO!%7z4!$gr~!$gr6!%7EU4w!%797=!-V]7?Q32f=!$gH0!-VN0={f>O!-TH8>O2Q!-W:,!$h`-9!#l,$DQ=~!-W'5=|!&N<$!t=1=Q1DQ>1!-VK/!s@%?Q!-TM0<!-4N$!#Zj'?O2Q2Vf?!s=$!#@x%zQD~!#@x'D~!#S%-DQDzQ1WQE2QDz!#Dp$O!%5&A!s+J!$j:k!%4O,32f!+:Q%!-Ql,!-QjA3!$j$0p+01lp+024p+028O!$gU$!$iw:!$iM~!$iM~!$iMlp+01E!$iPIHS!$iP3!s9&!$iP2!s=&!$iP4!#J$&HG!$iP?Cs!#Mm+SHTO!$iU,Cs!$Q&$HUQ!$Q&<26f0!#NW01;Q6GQ1=Q1:!$NI,=Q!+6b'HVO3SHWO2SHX!$L311!$Q],g03@PSHY!$h<$SHZ!$Qg'H[!$Qg2Ck!$Qg&!sB&!&SN'!u+;Q7a!#WQ-!tW:!tC+!$Ql0!#Q/$7QH5O3SH\!$j&9!s{C!$R=&QHYf7O1Q!$RB-!ud,!$RB-!sP&O2SH]O2!w,;QH\O1O4O3g03AO!sW$!$RP+25!xa0f3!$RU$Ck!#wd$H^Q;AQCkO1SH_!$RU4CsO2SH`!$RU&HaQ6M!wC+!$RU;25QH!w4H]!$RZ=25QHU!skL!$[e%!0Ia%HbQA!un$!$R_&Hc!$R_325QHb!#TQ'@qQHW!wk$4SHdO5SHe!tm0!s5$!$Rp:HTQ@Sf1!$Rp?!sJ$!$Rp528!#ZN<!#ZZ0H;!#ZP$HC!#]-023O2SHf!$;L0Hg!sF,6O2SHh!s{:!/sn%H!2^;'SHj!sa,5O2SH!$'H'!#],3>!y>&f!2>J%!#],-H>!t$&l!#]0GH!2^#$SHm!#]%CH!,cL%Hn!#]+;24O2SH!0bW,?<!sf-!,bo%H!'wM&Hq!#]977!$j`Y3!+}Y$!$;H+H!'>F4Hs!$;[%HsO2O3SHtQ@bg03B\SHu!$jg8H!'=x%SHvQ!+6Q&H!'=h6HgQ!x]+HjQ!x-5HYf9O1O2Q!wb/H!'=i:HQ!$;;+O2SHx!vB8O7SHy!$;#/HtO2SHzO!$;#1`O2QHz!$;#2Ht!$;#@H!'=d'H!'>^&9Q6;!s^%H{!$T8627!~?/Hd!um&Q!$TB@Hv!$TBCHpQHB!}B&o!},2|!zA,7O2SH}!s`1!'~q'SH~!wk,!#fn:O!$4''T!|n+!{[%!|]E!0$'%I0!&wq'I1!|`3Hi!|O4!yC,zQ?@!y7&SI2O4SI3O4SI!$TZ0G`!0Uv$I!0ku'O5!#DL$!$TZ2HyO2SI6!$TZ$I6!$TZ6=QHbQ1>QA9!wX2!#;?'f0O3Q!tQ+!tC/!$U14Hb!#;?,!$Tt%H!3|<&H^O2SI7QCs!s@31DQH`!$U6&I7QHc!#;9%!$U65H^QCkQH_!$U6'1>!+Hr+I8!$l>'!tB&7!}+&1!,z}39!}y4|Q!yQ+!y@26D!xr0I!1X8&!}N18!#j}-!#??%2!'12&C{!'CX/H!0nr&H8O!x;$9O2SI:O2SI!$W=4QC9Q1R!sQ$SI<O2SI=!#@H'!#Bg$1!'Bz8!#k>%!sU+!'1Z&I=!{L'QC{O2SI>Q6[Q1RQ6\Q1R!#H8;!-&/4!$6f?!#RY9!,%v3!2%W5!#d98C!'v],!#cq/5Q!3OU$!#b}BH1!#W{C!$&g9pQ6h!'sm[4c!-@5d!$2T$!'wrc!->%o!-=f<6|Q!-<v8!t|PHM!v2G!'wE6!'v&+!#[6a!,UvHB0134!{gK76Q2=Q4r!-;@$!s0$8!#X>'1Df3!&cK0SI?f5O!'vV&!-;G3?v!-;@1fA!#Y1&[!#Y1,!'vv2>r!#w6$>r!'vvD!#XvN!/+>M!'wB6Q?|Q@!,&=$!/dP'!#Xp'9fofpp!%C^&ip!'wX%!#W6$!$7vY!vU$!'?|3I>!#69-e!sE6!'M$$I!'/p&!sM/I;!s5&!'@+$C{!'Lx+I9O3O3SI@QCEQC{Q5Q!s9%!tO'I@QI=!$fX729!#:JJ!#@d-H7f:!yZ%A!#@U,SIB!#:dF!$fo<!#HV1!#HY-HQ!-3x+!#HG'I!0xK4I!0xK&I!0xK$IE!'@F/!'wt-I!0xK0!sA/!t:$2O3QI9O4SI!'x70!u\%!vT/!#Bl1!vH%I=O2SIG!#Bw,I2O!$v$?G]O1SI!'OU+2SII!#>F9!#Hk/IEO2SI!0x]2HxO2QI!0x]3I!0x]AI!'x#'I!0x]/!s^$IK!$flVHl!#Go+0O2SIL!#H?%k!$0N828O2SI!'TI0I0!$06'!#HV+!zS4;!vT%NO2!w=&O4SIO!#H,B!#Iv$SI!%=P'SIQ!x?06DQHm!#H,4!20s,?8!{l&SIR!xS+!x+19!$g'5!}N$!'`813CHSISQ8uQ!|k$!$sQ5DOSITQ8>!$/;%!uk$!uo%!+U<+I!#DQ&!1{_-ISf0Q!v<$!sP,!#FU/!s}%8z!#CJ%IAO2SIW!t+'XQ!s|&OQ28Q!#DF1!sa$f!2Oh&INO2SIY!s`%!t<,!$,X&!#3F$!si8!,co%!s^3!$ui-!us/:!us,ZO2QIWQ6[!t,'6\!s0'!&td4!#E[$!#fa2IO3SI[Q4}Q4|!%jD'I\!#:z%1!%ri%E{!#:[-SI]!$KS;!-b0F2z!%s{'I^!%n1+B!%n10!sI+_O2QDK!#ow+SI`Q31!sF,a!%ZI&mQ32QDK!%ms0IbQ34!sS,c!%ms/D!~O$VQDKQ!%ms/IdQ36!s[,e!%mK+I!,em-SIfQ37!sN,g!sN,DKQB!%ms+Ih!-yt$!sQ,ieSIjQIi!$2[A!s\%!w^+keSIlQIk!-ekFQ2z!%y7'Im!w,,Ck!w,0!sI+nO2QDP!w,/oQ31!sF,p!w,'j!w,$P!w,2qQ34!sS,r!w,1!,,Q%DP!w,2sQ36!s[,t!w,-n!w,0uQ37!sN,v!w,-P!'Fa%!sN%w!vO&!sQ+xeSIyQIx!#MiK!#Mr:w!&Lf$!#MrF!#Mf/2Q>jO4f8!sC0HK!&J~/Iz!s51{!$304Bf3QHI!so%D!#N^F!s=;!$1fJ!&>=,EEQ=m!$&$M!,ROD!-~<9!$SgC!&;D-I|!#P2;`!t+VR!-a}/!tYE!'&t&!#VH$}!#MN'SI~!'2B%!#NhY@0Q6}!sd\?pQ>n!#R~a!$4W%!-$}K!sr?!,gg$!$9_+J0!uOZ>p!#R9>!s@:O!$/H;]!s@;8JQ=b!#Su5!36J&!$-yy!#R{MSJ1!#4|S!$/3'!3s+'[f8!/,y%!$,=&D;!$Jo'f!0?@%J!-f~&32Q!1u6$!/-q$!#O8$!360$!$/1+9O2SJ3f<!s:%J3f>!#Gt$1Of9!$-;17!%7w$!#TG'J4f9!#Sy$BQ2=fCQ2=fDQ2=fE!t,&6z!t~$F!#TN/!tF&8O2SJ5Q32f8!#T0P!$-4`!#TNMSJ6!'9b4!#TN$!$NG'cO1O2Q3;!#T`$!4?Z+!-iG+!sK%fNfXf^p+01Pp+01Qp+022p+02:p+02IO!$+d$:!#WF+H7fb!t&%2!s2&!vD&epB!%qUC!$-z@!$-n@!$-b@!/2i]!#WBNi4?!&9%%!s=%!$cG$!#WS&8zQ6[Q28Q6\Q28!#f+;!#GG$!$kF[!#:-Ya!#7&,!#:[E!-i0O28O2Q3d!$l2bO!#[:-IXQIZO3eQISQ29QIAO2g03Dl!s3'O6Q8uQ!2II%g03F6SJ7!#O\%3SJ8g03Fb!#Ol&!s|+J8QIZ!#Zg8!-P:&!#RN4!#R+1IG!#R+%SJ9Q5qQ!#QhD!%BAB!%8~4!#Zk0!3/:$O1SJ:!#ZO3J;!s95<!#Zb%J<O2O3SJ=QA`QJ7!%B05!sd$!%8s8!t:$!%BK'J>!#Zb0!vC-!u|%!#U,7!#Zh%U!#]{,!#|G;!#ZW/J?!#UQ9!#ZW/J=O2SJ@!#ZW1IIO2QJ@!#ZW2J=!#ZW@!uX$O4O2SJA!#ZW-!s^$JA!#ZWWn!#Z2+!uL$!#{p&h!#ZW99O2SJC!z;1!%gh+!#Zq+!#ZW3<!vT%DO2!zZ&O4SJE!#ZWA!#\6%SJF!#ZW'JG!{Q3I0!ss%H!xS1!#\2'zQ6D!#[s'!xK&!x+1:!%B\8!}d&NO3QI!+|823GkQI=!#XT$JIQ!#vv3!#Wh$6UQI<!#a;0!s%ID=!|B3!s$5SJJO2SJKQ6U!w#&QJJO2O2SJLO1SJMO2SJN!#[v'JO!#[O56U!#Zm&!zg$P!->t,{!ww%QO2!u=$YQJQO2!#Z$%JRQ!su&O!uW$!#[+66Uf0!t_$SJS!t6,!xo$!tu%O1O2Q!to+!#\#,;!#\#:JKQJS!s_5!#\$4!v3+;!v3+!u-%TO2QIY!#\0%;!#\0';!#\0MJO3SJUQ4}QI\Q!#[`aI^QI`QIaQIbQIcQIdQIeQIfQIgQIhQ!#Y#F!#XmLImQIoQIpQIqQIrQIsQItQIuQIvQIwQIyQIxQJ1Q!#CAEd!#CAFd!#CA%_!#C<&1Rp+023p+02;p+02J!#CA7c!#CA,c!#CA~!#CA~!#CAXp!#C64JPQ6[QI<g03I1!$'O$!#C;;!zR%!#C;~!#C;8!#Uc'!sSAI}!#C;SH8!xy&8!/,E5!#CCU3!#BE-RQJTO3eQJIg03J<!#7s&!#C3&KESJV!s;&3SJWg03L1!sK-!sl&WQJ!1d?82!#:d&!#;&-!#:A=!#;t-!#it-<!#it&!#oW'SJX!#:eB!#CTE!#Cc4!s/$FUO1SJY!#9a4Z!s95[!#CJ&!2kZ$J\QA`QJV!#vk5!sd$!#w-8!t:$!#CJ+]!#CJ/!#>^4!#><1!vT%JNO2!#>D%Q5qQ!v>-!#w'5!#w-$\O1SJ^O1SJ!,gN+2SJ`!#>T9!#CZ0\O2SJa!#CZ1J?O2QJa!#CZ3\!#CZA]!#CZ'b!#CZ/\O1QJb!#CZWi!#C5+2O2SJ!2IG$!z,$!#CZ7:O2SJ!2,n0JF!#CZ'J!%$69H7f=!zW&!wB%O4SJe!#CWA!#E6%SJ!3%='SJg!#w02IPO!#w02!#E/+!|9=!t\$SJhO1SJiO2SJj!#EB'SJk!|B,!xS0;!#D%9!~Z$JDO3QJN!+FL06OQJN!$<@&RO2SJlO2SJmQ!#D236U!#?u2=!#C&,nO1SJo!#[[-pO2SJq!$<N1JM!#AB26Uf!0w],O2Q!sZ+!#AA06U!sc$!%#=,Jr!$<k'JNO2SJsQ6[QJMg03M9SJtQJL!sP$!$-T06UQJs!t?1r!$-Y2!sJ%!$-Y$JlO2!sM4Jm!s5&6FQ7J!v`$HO3SJuQ7LQJN!vk&!$-N+JuQJr!#6X8!$OB&!z'5!ya2!y?/JoO2SJvO2!yt-!y'E!$-GQ!s5'!$Ow0!#6+$!3m[3SJx!#6?&x!#6?$y!3gI/!#5|/w!#6?8?b!s<%RO4SJz!#6:0!v<IJq!v1;!#6:2HQ!#6&0{!|U:!#6&0yO2SJ|!#6&2`O2QJ|!#6&3y!#6&Az!#6&'}!#6&/yO1QJ}!#6&WmQH!3g+%IM!#5u9;O2SJ~!vi1!2{H+!#67+!#5u3>!#5u&!%lk&K0!#5uB!2Yr%K1!#5u'K2!#5u2JF!#5u3!#7J+!#5u<!t\%1SK3O2SK4!#7]'SK5!{m,!xC0<!#5r87JQJv!}u$QJq!#Ru2N?QJj!yl$SK6Q!$Jm6K3!#5o5>!#5o%SK7O!12g/SK!$bj$K!,B>2JiQ!$K>6!#54$!s7%K8O2SK!$;o&!sh+!#Px&Jp!sh5QK3!10S%K9!#6S7C9QJiQJp!tc%!+h4+!uh%<Q6[QJpg03OEQ!#8'+QJtQJn!#P|$!s9'!$mjJLO3!#IN~!#IN<!%RB,!sS?6b!#INS!xK+Q3!#o{'!#IXh!0/E$6!wZ'jO2SK=!wZ$i!wJ$h!#:}5C9QK=QK<!xd%;O3SK>eQK>!#:X&K6!s<$!$B3&!{D%3SK?g03PL!{T'!s{+K?QK!+gq82!+RV&!~e5!~C2!}y%K:O2!~K-!}]E!#ImQ!s/$!44o2SK@!#:G3KA!#:G%KAO2O3SKBQA`!$Ah8!sd$!&%Q86m!#:b8@!$W,$KCO4SK!-BM0!vGK9!vG;!#:b2!#:e$^O1SK!&+C'SKFO2SKG!#5P9!#:m/KBO2SKH!#:m2{O2QKH!#:m2KB!#:m@K!-BU'KI!#:m-!s^$KI!#:mVI0QH!&A9%JC!#:m9<O2SK!+$/0K1!#:m+!#;/'!#:m3?!#D+&!-+_&KK!$AnB!3hw%KL!#:m+M!#:m3f!#:m4!4K}-!#:m9?!#:m&N!#<R,SKO!xj+!x@1=!#:j8CBQK4QK:O3QK!,<v/!%Dp&!$`I1>!z[-!ut4!uR2!u0/C9QKN!#;>,S!#;>%?!#b~,!#H1-!w/%!v8+!uMH!+I#0!$B^%!u5]7b!tO[!#5MZ?B!}|4SKP!tC6!#5HB!#X'7H!s%-3Q1hO1SKQ!#5B2!s$3SKR!#5R&!-$l$KSQ7kQ!33y7!st$2O3QABQ!&-5'<IO1SKTQ!&-0$K!2UV$KUO4SKV!#5B%!uY&!&%M'!33>$BSQCsO3O1SKW!#HZ5!u<%:!tq$XO1SK!#ZR'SKZO2SK!&-e4HQ!#5K-\O2SK]!&-J1K^!#5\GSO2SK_!#5\1KGO2QK_!#5\3S!#5\AV!#5\'`!#5\/SO1QK`O!&-J:!z~D?B!z~8!&,v/!~u6!&,v&KW!$o[%KG!&,f+KU!&,f,KG!&,f6K^Q83QKWQKFQKZQK\!&,f%KUQ!%Ty$!we%a!s4'!wN$b!&,t&KWQ!&,t-KWf0O3SKc!s3$c!~,3A!#8`DJfQH}!#8`$KJ!#8`9?O2SK!2b69H!%bI$!%\q32>O!&2V9H7f!,R>$2QK!&C$%!#8uB!2~{%Ke!$~K7?B!sQ-!#:|$!#9$3!te+=O2SK!4id'!#95<!tq%!tu&!19m%!#57%!&,<&K[Q!|/3!yQ/!2yn,O4i4@2K6pB114@!&,<'KW!&'+-C=!#K5%4!32N+H`!#:b$g!&+2-0QBR!,3t5!#JIDP!#JI@!+ci,xO2!#H6a2SKh!&+q-8>QBR!uF+i!uo/H`!uo2QBR!&-{%Kj!uo1CkQ6[!s+$\QCk!uoLQ!uoI@1!uoik!uo5CkO2SKlO1SK!&2E$SKnQ9hQK!56H%QKl!&-b$Ko!$>}%KoQKn!s2&9jQKl!&-X%Ko!326'!s~$f1O3SKpQ2VQCk!'JJ$2!$x$&29!,<Z3}O1SKqQ5IQ5QQKq!#9e$rO2SKsO2SKtQ!#TA,2!#SZ'SKu!#RD%29O2SKvQ!#M818z!#`k%Ks!#@'%2!,a4,Kt!s5&!#B0$29!$hF+KrO3O3SKwQCEQ29!td$rO3O6SKx!sd'w!$\q$eSKyO3SKz!#?#2!#5:BKeQK!&w1$!~f,AO2SK{!#5G9DO2SK|!#4;8J!+F~%K}!#5J4CO2SK!#GG<!-Y>$L0!%5--IM!su%L!#3j%SL2!#[JB~!sX&3!#5dCJ!%'}%L!t%&5!#5j8BO2SL!448'!#5j<G!#5j&SL7!%7B/!#97$SL8O4SL9!#6%,K!&bv-2E!#deMH!#Bx6!#CA1!4tv+1SL!$8f4L!$8f4L!$8f&L!$8f$L=!$lJ/!#C4-L;!#QE81SQL!$8f&KrO4SL!$8f0!x-/!w7/?CQL6Q!v<'SL?!#Q79!34q,L@O2SLA!va8!#BQ1L=O2SLB!#BQ2[O2QLBO3dSLC!#BT/L!$8Y'SLD!#BW8L!$8\'LE!#BW-!sa$LE!sa$F!#Q8SL8QK!#e#%L6!}5:EO2SL!,:B0L3!||+!}O,!|o4!,>z$2Q!{V%O4SLH!|[B!~v+!|X9K}!sm%I!x6,;9Q!~A,!|:=H!#>~,L1O4SLJ!{~-!xC1F!#Q25KwQ29!&TB82FQ!yT&!y2:!#LdH!s8'!0&E?LK!|?'K!|?%LQ7kQ>~Q?0Q!0%b-;dO1SLM!#L5%LM!sS%NO4SLO!|,&!u&&!#Gd$!/{t$:5!#J~1LP!{SHLO2SLQ!{S2LAO2QLQ!zV$R!{S1L!{S,S!{S:O!{S+T!{S0LO1QLT!sa$U!#K/8!yz/!y?/?CQK~Q!xe/!#Jy0F!#Jy;!/y@'LA!#Jy+LN!#Jy,LA!#Jy5SLVQLP!/yC%L@Q;vQ:4!#J|%LNQ?QQ:>O9SLWO4Q6Np+01n!w+$p+02Dp+02Cp+02Bp!#JW$9QCsQ29QL0QL7p+02<p!$6X&:p!09q&8p+02!sD$6p+01Kp+01Jp+025p+024OE!#KX2F!xx4!/nd$!xx5X!xx:O4e!/g}&3|pB214!%Zf$T!s2,!s+,014@!#H;+64!#H;7Kg!&JQ%!#H++!#F:,Ki!s^/!#F&-Kj!s^1CkQ!#D%,Km!#CW$LYQ9hQLY!#Cn+4mO3SLZ!#Cb%LZQLY!s2&?U!#Cn+LZ!/ZF%KpQ32!#Dr'L!%WG&!+G3'?`!#jX&~f0!$km$L!-@&%O2!s>%Q@!&:&$!,%1$L]O!%}`>28!/Y}%!s{&Q?_!sc$!sy/L\!sq$!sn-!+EpL!&?M`!$`0E!/V69>h!0W~?!+xD'!'[>'~O3SL^!s[@y!s/'~!%{F%!%{@3!$o;?>j!/@r/!+^]1!$o^/3Q4BO4SL_!$ni[!+3JEtQ6i!%ru~!%ru&WQ!+_I$6`O3SL`!%wn/!5emf!uaEHL!$qfD!1cmh!1_IK:!%v&/=d!/X7e!%AI~!%AI,B=Q!0WAN70!#ylX!&$u$e!+-_'!0W8I!s^%8j!s^+L!+d7,!0V{~!0V{V!$~Q%Yf!&Uo'!%tq/3!1+n$!+&a&4O2SLa!+,/-!%ub/7O2SLbQ32f!1{e0!%u5+5Q1DQLaf8!sh-!0W5?5O2SLc!0W824r!#9y+!2#t$!0XJ&2~!tJ&!0XQ$8!s\'!$mVi!0W>T2f4!to%4f;Q1Qf5!%B`%<f9f:f@fAp+02>!0W4&i4A!&N2$!//Y$Ai4B!$it$!5bm$4!$O>$!$Mj$!%s'r!/Hy4!#^#DU!%s#ILd!'}w6!s<&2=Q?{!#>=,z!#>=/SLeQ!#?$$Q!,pE$4kQ1Of0O2QCr!#?5%!s?%32!,L_$!#?1&BR!0_/+CkO2O2SLf!#dA$i4C2c0pB014CQL!,FW6!u`3XO!-y;:!|Y%!&d0T!#3J?iQ4[Q!1]y+Lg!#5;B!suD!,q7-Lg!&bTJ!uU&32Q2yQC?!vz+C?Q!,pi,!+59$!w#$h!||0!|d+f0!$YS$f8O!t4%!#cwK2?!wm$@f1f0f3O7QLfg03QTSLi!+}e$f!#zK$@MQ4kQ@M!,=a$Y!s0$Q!sJ+3O2SLjO1SLkO3g03R4Q@!$E_&@Mf1!sP,!#g/$LlO3QLfQ!%^'4!2eoE!#UD'!#V`'@!'XE&L!3GT+2FO2SLn!#a^1KO2SLo!#WO9NO2SLp!#VX9|!t0&q!#a^4MO2SLr!sR'e!3/\,VQL!3mi%LsO!#p&FL!3/A%Lt!#aDCK!#ao&uO!#p,/!s+&u!#Wr-!2rp$!-76$Lv!u0,LO2SL!4=M'!#XM<Q!#XM,!tO,!5#m%LxO!#p^-K]!#OQ-!,YS1112li4D3HC!z~$4Di4E2Hk!s2$E!s+$CSLyi4F1k!zV$F!y[+Q3pQ!yM-!04n32O!yPNK!,R:%!w5&!v/,JO2SLz!y61!xI,!s+$Lu!xp+!vY,!xc$!v#'!xR9Lq!xA;L!'2-1LvQLo!w[EP!#]&-m!wJ>!6[g/g03RUSL{!vt-k!&w/$1OQ28g03S<SL|Q28QLjO2SL}O3SL~g03SYSM0!~6/O1Q1N!s`%!#3$$@Mg03T>!#@o&Nf1!sI$f0O1!t1%@!3`p$3g03T[!0:k$!#Sx%!3_>&M1Q3pQ28Q:JQLkQ1OQ!tZ$f!2tm&bSM2QLjO1SM3g03U>SM4Q1O!te&1OQLiQ1Of!0lB'NQM2g03UcSM5QLjQLj!#|x%LjO2O<SM6O<f2O4QL~!#:E$g03VPSM7Q!4ma$Ckf5O2SM8O2Q>PQ!&UR'!s7$!u^%!vK%M8O2SM9QM8O3!#7n'M!%#1%!sO%M!%1^$!ww%|!t/,6O2SM:O2SM;Q1O!#;n?aO!-`WJ!#SWK~!#SW+!&P0$!%BdF?nf6QL_O4f6!#R81!#RH26Q>j!{}&!#=IA!%@E:!$EiY[!1sb2=ZO3SM<QEQO3SM!/8FHELQ4QQ!sS+O!3-HXM=!%-,06i!%@PF!5VgbRQ4QQ!+^I'!#Q']!v?@QQ4[QM<!v?,!u&_!4\C$!%mRc!#Rmo!%AQ<!$LW@{Q!,T8/HM!#SY5HO!%A%o!%lru1O!#5M/!+Sw'3O2SM>f4O2SM?!#58&f5QM?!#5U-!3W~$!,Pk$Q9c!#9\'!1W7%f:!#R+$E[!#Q1$VQ?x!%n'%!#Qa+f?Q2=f@Q2=QLcfA!#Qa+fC!#Q,C!#Q3m!s+$!%m#+4p!#QB2!#M%$!%Bs+7!%Ck$M@f7f>Q@1!%m<38f9f:f<p!%?H&A!0EJ%:!#I+D47i4G3z!/[E$4Gi4H3H!s3&!#Qh$?i4I3Hk!se%I!#<&%lpB014D!s+$E!s+$CQ@MQLyQ!#BC+of2O1!#BG,g03W2Q!&:r$!2rp&1Tf3p+02>Q!#?,+of5O1!#?1-1DQ1N!&iF'!$Tn$L}O3SMAQ!#?,>M1!ss'1OQ<fp!#>3%B!st&O1QM4!#?R$!z]&3oQ1NQ1NQMBg03XDSMCf5!tJ'!&j,&!&k'$O<QLkQM3Q!#>4'MA!#he&Tf7O1!#jO%1N!&AO$Q!#>E$M:!#>;2:!#=j+;QM:!{Y/:!#>0/;!#>08!1{f%!#>&@d!#>&<!}S'!'8#j!#R=E!'6R+MDQ8l!#4s,MD!'5yO!u4+!#W9%yf!4|s%!#RW$f2O2SME!}s:W!&P|$?QCkO2f?Q?zf=O4!|EM!|>%!|7%i4J5cst!6>q$4!#Z|$?!|?%Q!&Lm%3FMTO1f3O2e!y>%!#5~9!#B10F4Q<W!#A~CA!1FL-!1Fj,O!1FLZ6!2FGB!/|T$!#AE&>l!0=^,!#<XZ!'=Y?!#fED>l!#fE'!,L''O!'=?L!&if,=[!3Jb,hO3O3!t$,Z!t$'!,LRh!xq82=f4!#^a$M>!#:k$!-y5+VQ2~!#c-%Q7!$h-&!&up%~Q42!1\a$2!#3,$!sL$I?!#e&3!#:c<!1\o2LeQ?{!#:,%5O2Q@1!#9j+5f3f=!32,/?!tX33Q<]!tX,1TO2eO8Q!&|01PQDDf3O1!&|48Q1cQ1=!&Oj$MF!&R7$MGO2SMH!,ES<f4!&zq9HEQ!&z?9!#NY$!}d%Df5!#9`,!&z=/!#~&$?!'MS$=QMIQ32f5!#c;%!sJ%f2Q?_!0@55!6Ep%?SMJ!&Xh,Dnf4!#d%$4!sl&!tm&!&zg0!1Cx+f!3IF,!&ze0!tj%@1!s^-n!1CI'!,F{%!tq&0Q?}!#gj+!t_3!,l8&QEt!t_$!&{fL!&{<L!#~Tw!2in~!2in6Q1O!s%O!&|G1!2hn&!+]3-!&|G'!,>q4!2hN+G!$#w2!+^$,!+^<+OO3SMK!$$S3yQ!6jH+O!&|B+!$$Q4=M!s/&!&~7'!2h/4MK!&}4[HHf?!&|w6!s+$=U!sC0!&}+:!sR%X!,=&/?Q!&}&/EB!&|xM!+]rD!2^N~N!v5$NQ!,8?4EQO3!2]tP!2\9~!#;w$V!tv64YO3!2\6~!2\6,=lQ!,9_$!u^~!uL$!&~J0!2Z}P!uS[EMQ=s!&|4~!&|48!'$wO!#IuW!#D_&4YO3SMLQ!1c[X4h!#__%M!#EKK!&~2D!&}RD!&|}DMD!u;A<5Q4aQ!&|YCO!+eQ~!+eQ?!#[=7!#;7[!%tz'7!%tz+?!5:o%!&{i3A!$-U4>r!$-O+<O2!2S>5DQ!2S468!s],=O2!2S14fGQ32fA!$-x9=Q!2Ru,!tm%>5fJ!sO5>Q1DQ>2!,5J-!#Az%>!&~O$32f:QE!'po%!sY$A!%v\1>f?!%v\-fAO2Q2VfAf!#}V+E2!#[O$VQ>4Q1DQE2Q1WQ>7QE!#]T'!#]F=!s+Y!&}ok!+i'4!#^Z6!,3^$>;QEhQE]!2Pz,CfJ!&~:<Qfd!2P|7^p+02Rp+02Zp+02^!+i7~!+i7~!+i7~!$LB%D!&~n3!#J%$!sC&!&}i2!#JF/!,~n-4!#Kc'4!{3,SMN!&}w?!$#4$4O2!#O_+O!&}{,!sE%5O2SMO!&~,$MPQ!&~,=S!&~,5At!&y~%HVO3SMQO2SMR!&}p=!$^s&EQ1=QM!64E$MSO2SM!4>y'SMU!tr&!sR&Df5!&}y&!sA&Of!39e$!tw;!&}x0!t_;!tA+!&}x&MH!&}c7!sfC!&}c&g03XhQMFO1SMVQ!&}i-M!4AN/F:Q!$NJ$Y!&}t+MVO2!sM$e!vq,!&}q1MG!&}q'Yg!t5$!&}r-RQM!78C+4f1O6!vW%28O2Q;A!+Qs%!vp'!%;K%MOO2!&}g&MWQ6M!w0'!&}f<RQMW!vzJe!sk?P!skL!$Y+$MO!&}f$MXQA5QMO!&}f&O!&}c3RQMX!&}c-MQ!wk$4SMYO5SMZ!tj0!s5$!&}c:!|W26!|W/SM[!&~$D!sJ$O!&~$5U!$-tALtQL!3t=12PO2SM\!&sk0M]!sF,!|T$^!sy7!$6;,I!$6;&M_!&t-'M`!sF,RO2SM!+S`'eQ!3s&'!sk/G!sk+bO!$5>Gz!sU&c!$5>C!t2+H!t2+!5Hy2!s+%!$5H07O2SMe!$5K%!sk,QO2SM!$~oEV!$5H6!$9E%SM!5B'&Mh!$1#7T!$f9D!$o}1HQ5!%0{+Mi!$f73Mj!$f7%MjO2O3SMkQ@bQHuQ64!$o8%!&~K-!sg$!sM$lQB_!&~K$Mm!&~K5M]Q!y6+M`Q!xU/!v7&>!#7E-!%LZ$!#4e%!#5+$nO2SMoQ!xe/!v3+!$ot413QKXO1SMp!uR+2SMq!vZ8O7SMr!$gO/MkO2SMsO!$o|1]O2QMs!%3O2Mk!%3O@!v-$O4O2SMtO!$gI,!s^$MtO!&~r6T!#4$&e!#4$%u!#3\'MYQMnQ!&~|@Ml!&~|CMgQLw!~D%M!'1'1M!$=N,TO2SM!5Su0Mc!}t,x!xD,5eQFgQ!|@%!}LE!+T%%My!}L;M_!{^%z!}4B8O2SM{!}4'!yn,!}#=W!}#-MbO4SM|!t9%}O4SM~!'#?/K]!'#?$N!$kH'!'#?$U!'#?3MrO2SN1!'#?$N1!'#?8Mu!'#?5Ml!#<e'f0O3Q!tQ+!tC/!'#?4MuQMe!'#?1Mu!#@F+!3Po$SN2O2SN3QMe!sJ5!#<x&eO2SN4!&U%%QN3QA5QMeQ!08>+!ss&!'#^1N2f7Q;A!'=@$!'#a%!'#U,8tQMeQJlO2SN!+j$&2f!wZ$;O2SN6!#;&%1;f0QMSO4!s6+!u;,!%TB,SN7O2SN8Q29O4SN!%,9+N:!#C927!%fi%QN:Q4kQ!t8-!sJ/!t$-;O2!s}&!0nu/N4!so&SN=!u|%!s5$6Q2Y!s{0N=!u6%N!0nu&!sC05!sC/!/P&$Me!%h4$N>Q6L!w1&!%h4+!sd0>!sd'QN6!%Ti5V!}Q1vQ!}c+!}R2Mo!}R0M!0EQ&!#5j0U!%&HX!7+Y/N?!#9K3N@!#9K%N@O!|]$A!4tP;!sd$2O3Q5P!%ge$NB!#9E6!u_=?B!#435!#3M=N8!#3C,!~i%!#9L9HQ!#9D/NC!vX8!$yj1NAO2SND!#9A1MqO2QND!#9A2NA!#9A@!v&$O4O2SN!%&9/!s^$NE!%TH%N6QN6!%&6JMbQLr!#8V%a!#8V0NF!#8V+UO2SN!%&90My!#8V'NH!wU,!#=h&g03[4Q!~>&O3O2!#7y%!#8jD!#:5$SNI!#8j;cO4O4SNJ!xC;g03[Q!tJ0!xO%!y=+!#8l<X!#8l-dO4SNK!y%-!xb1V!%&^5!}p+!~H&{!%h_$!}{%!/jp1G!1}\&2SNLQKuQ!%:~1G<Q8zQ8z!#\Q$!%:v,NL!%:v+GA!1~I'NMQGC!sy'!%a/'NMQKy!#3@4W!vX0NFQ!xM+!x<2!#<{'!x$/!wB=!#6a+9!#6a+O2SNN!wM-!vs'SNO!vv?Q5!&+^U!s5'!6ou%NP!#4=4!%Se3SN!%SU&N!%SU$NS!+dT/!%7+-N!%SU&!#G54!t:$2O3QKCO4SNT!#4h%N!4[q:!%R{,N!|p$V!yu:!#3Y0SO2SNW!#3Y1NCO2QNW!#3Y3!%REA!ts$!#3Y$X!#3Y/SO1QNX!%`{VMdQL!+2S$!}$$!$^@7VO2SN!5[Z0NI!$X='!#3p+e!~N,O4SNZ!#3BB!#4y$SN!5[E'SN\!%`g2MyO!#O<CQ=}O2SN]!zr+!$]REY!#3A-!#F=$N^!#3A+!xJ0W!#3A5NM!%6y<W!y['!y9:!%6yB!#=C,!sG6!sA5!s+%|!|0/!0t#,SN`O1!s$ASNa!|`'a!|`%b!+d^/!#>2/`!|`0!/Ge-N_!sA,!5j21C!%@?+Nc!%8O%Nc!t:%dO4SNe!}51!+`,1NN!%]^&NfQK]QK[!%2h1Ng!}CHbO2SN!4r=2NVO2QN!4r=3Nb!}CBe!}C+!4r=/!s^$Ni!%\b;!{~5!{\2?B!{\-!zS,!%8g0W!%8g;Nf!#L~%NV!%8g+NdO!%8g+NV!%\b6NgQ83QNfQNUQK\QKZ!%8d%NdQKbQKa!%\L&NfQ!+cB7N]!wj&!+cB?1Df<!#ID-jO2SNk!s`/!$f?1[!#4rEyQM!%D]%NY!#4r9YO2!#448!sH+OO!+;/92X!sb,eQ?BQN[!#ARGM!5L6%Nl!#]dCL!+BV+!#=AD=!v^/m!#\z$!#]d/WO2SN!7F$'!#5Z<\!#5Z,NI!tM%!%]U2!|z5!zD/!8<?/i4K2K7pB114K!+ck:1Df;!#?P-!~5+o!%[3-!#RI$NkO2SN!&&>&!+a:&!%^/+N!+c;/0QNjQ6[!s+$\QNj!$Q</>O!$ss,<O2SNrO1SNs!$QN1>!$QN0|Q28QNr!#4T$t!$QVE>O1Q!$QJ$>O!$QJ@QMCf>!tA'!$QE'!&0+$<QNsQM2QNr!si%!$i>AQM5QNrQNr!sn&!u#$<O<f;O4QNt!$R$+@!$R$-@O!$R$+!v5%?O2SNu!$R21!s7$!vA%!v,&uO2SNvQNu!$R=,Nu!$R=-Nv!$R=8@O2SNwO2SNxQ!$RCAm!$iGQ!','M!$<D+Q!$<X449!s:53|!-RR+y!$;j,!%>'8!2o`'x!3}=$Ny!$<:P!'-A+4BO4f8Q!',o6!$<d$I!3|Z/3!'-r'!'-%G!$juP!0I_B=aQ4Q!$N%%ML!0M\$Nz!$21+!$3hVNz!$j=1}!$goc!+<0%hO!$goI!$5WD=h!3tx'!3w2+!$6muM!0QA$!'/QL[QMLO!$Tva?p!$j6>!$TvD4Y!$St'?qO!$Tv6!t]9!'--~!'--g=b!vQ<sQ=g!$lA+!ub-!6\{$!$8dy!$lQNB0135!#6GV>PQ!/>C$!$8W&WQ4xf0O2SN{!#8[-!-jl$!0R3$QLb!#8d&7!3Ch&!$VX%3f7!/?I%32f3QDq!#Y0$=QJ5!$lS%VQ2~f9!$Vp$D[O!$Xp$!2or$AQ!'-5<J4!1qp$!'-6,!tk+28QN;!%5Y$N;!'-7V!'-1~!3`q%!1bB%!+ql0LeQM@!$p}+Ck!+`M$f7Q1NfJO1!'[z9Hf8f9f;fFfPp+02>p+02M!&ij&pB!$dIPp!$d@3O2O2SN|!%ty-:MQNj!#C%'}!%wj=:MQ>4!%7a%N~!%wj?!#CR-?!#CR-=O2SO0O1S!%+z&1!#CR&?!#CR5O0O2O3SO2!#CRE?!#CR'?!#CRE?!tA'!#CR'!#j9$<QO1QM2QO0!#CRKO0QO!&Ie$O!u#%<O<f<O4QO2!#CR+A!#CR-A!#CR,Nw!#CH2w!#Bw+xQNw!}`/w!#C=/x!#C=8AO2SO3O2SO!u5$!#C=>n!#C=9!%|',!%EW$2!z?pO5!z?3m!$_g$1SO6!,+v7>!$`0$SO7O1SO8!,+d11Df?!yR-!sP%9!%`V%10!,+a'O7!%`L$O:!t',O9O1SO;!,+a1O7!%`?%O:!,+a'1Df@!#O0,O<!%}>&O=!,+e+!s<$O3SO>O1fBQ1DfA!sZ/?g03[n!{'%fC!{}+QO?O2SO@O1SOA!{~,NfCO1!{q'@O2SOBO3!{qBfC!s^'!{@+C!tJ%CQOAQOB!{<K@QO@!{<'@!{<%!~50!ti$iQO3O1SOD!~'2C!~'0O!w;$E!}{FC!}{+C!}{F!ua+OCO<QOD!}o$3!}oM3QO!2d}&!|V$<O<f@O4SOFQOE!}r,E!}r/E!vk%G!#NI-Q1DfD!#S+-SOH!~42OH!#NV1OHO2SOIQOH!~?-OH!~?/OI!~?8Q1DfE!t</!$yz$!#P%-FO2SOJ!tQ3J!tQ3JO2SOKQOJ!tQ/J!tQ0K!#3j8G!tD'!#3d=24!#O{|!$eU'!#Og,!$dQ+}!%f]%!#OZ9!-Dw'E:QNyO3O3SOL!sP8=QQOL!#PH:!+d#,!/aH7O!%gOB!#O}'!4L7,!#P1/!+ch4!%<3$!#Pm1Iz!3A[/8!$y{N!#Peqh!#Pe,MQ=kO3SOM!#Pe`OM!#PeV!uNQ!#M5B!%fE$!uN+!#PY%kQ6b!yT%N!uYbNQ!'E^L!%gy%R!#N^M!0|aE!/hT`8MQ4Q!#TVM!#Ot<!yt@kQ4[Q!$bXM!3DP[!#Q4~!#Q4->o!#Q4/!t|,!#V+BQ!$f:+!$cD~!#Q^~!#Q^B6O2SOO!#:8-O!#Q^-!s[%!&?}$Of2Q1WQE[QN;O2SOP!s\/!'j+$QJ!#;o$9cQEY!#:{%MN!3n1%!49r$;QD!0z`$!$aY'8!,W+$!$aY'!,,M$!#Qx1fF!t8&6zf9O2!#;a$!#=,%!tk%8!,7e$1!$aA~!$aA$!#QqV!%@N7O!#Sy$!#?Y-O!#?Y1!#R<1OO2O2f7fO!%@r69Q1NfQO1f8f:f;f<f=fMp!&,|&T!+`t-!'VhDL3z!1u5$4Li4M3H!s3&Mp!#K>@4Q!#C\5!#CM0fDO2SOQ!#Am2Q!#Am2QO2SORQ!#Dc$!y}'Q!#Am/R!#Am8E!#AmF2!#Am$!'Cn4!'ChL!'CDj!}\,!%?I1!3p:E!4R~U<5Q4QQ=!3D8&O6!#7eY!$rjB!$u#$!t6,!#6w,!#=TU!%AO$<5!#=TG<5!tI2!#7YP!wX,!z#%8nQLhO!4Cl-=QMEQ32f2!%9x+Q2VQLhQ!3QA$!#QB+!3G=%OS!#`l%!4$s%!#43@!&Ro$`Q?zfOf^!5ZV&!t3&BRQ1Df_!t3/!5<~%OT!%5x%!'Gz$!'G2~!'G22!'G+L!#3C;Q29!%E4$4K!t#,!s2%!s+,014KQ!#VU$No!&8l-!#{X-Nq!&8l0NjQ!#_t,N}!&9L:N~!&9L3!#Y;,O6!s^%!#Y''O8!s7%!s4&9!#X+-!#XY'4mO3SO!6H?&O;!#X~-?U!#XQ,UQ?XQ?YQO=QO>QKxQ!&Ss4`!$&6<!s+$NlQNY!$c=1!35<-!$+&0^O2SOV!$''9!$EW%OW!$'~4]O2SOX!sR'e!$'8/M!-Lv%OY!$%l$SO!$:MBN!%q;%O[!$+=CM!-O5%O\!t%%]!$+CDB!#<=1!$+@0\O2SO!$G7EaO!$+@%SO_!$c%-!$0,%SO`O4SOa!$+W,!&T'0_!$:A'L=Q!&Qj1!v?/!uH/?CQO^Q!s{'SOb!s~$!&K<0_!$77,LCQLDQ!&O|UO`QN!%w`%O!$@9:_!$2E1O[!y,+!yX,!xx$!wb%O4SOc!xgC!zh'!xd9OW!sm%d!&Oe/!z6,!wt=bO!$16+OYO4SOe!w`-!v`1`!$?j5!&Oe>`Q!wOAQLLQ!&N4'!sQ'P!wz<RQLSQ!&LK:!v`/!u}/?CQOXQ!uK/!$:b0!uJ5^Q!&Ke$!&KE+2H!tZ$!~e$!~2$!{u$p!$8g$!&KE&29QO!sI$Vp+02Up+0!t/%Sp!%#f&Qp+02Pp!3b$%1dp+02Op+02N!&KE4`!v1/X!v1:!&K$4!#8ZA!3#?8!s\&V!sr,!s-,i4N3sfA!sM$N!s;%i4O3ACc!s9$Oi4P3RD!s3%P!v]$!%`Y5i4Q2IH!s2$!$u5$Ff1f4f0f2O!#;2$E!s+$!$L_&H7fJ!zT%!s=$Di4R3Ec!#;t$R!s+$Ci4S2SL!s2$S!s+$!&MqA!uo:!s\%VOD!'<}26UQExQJJO2Q!'<v2O2g03\YQExQ!'=E%!&JF]!#FF6!,bj}70QH2O7SOf!%=#,!s3$!#Ct?Q!&>-'76QH3O2SO!-tv%QOg!#Bt-f0f4f9!#qP-4=!s+$!,a:S!vsd!#eu3L^!96`$4;O2SOh!sE&Oh!$5j7!%c5D!#`[9!+9S<I~!#IwA9!w,$5!$2&%!+9J,!#J+/!tFW>!0Di$!&7^N!+2/'0Q!,Us2!0La%!+iQ+!,d:$8n!#W<,!5O5%!sm,!,Vb4!5}r$Vf!,VX'8[O!&8P9f4QH7fIO1fDO3!yreO4O6!'gq$]e!,gm$6!#5O4!s-9!+vJ%g03^nf9!s`,!#5r+T3AC!#I=$Ti4U3SR!#IP$Ui4V3CK2pB014Vi4W3RD!s3%W!3H411!3H_34X2b!sR%X!3I`'!sR-!%,^$i4Y1e!t9$Y!s+$!2fg$T!s2,!s+/!38,$4<!#H6%G!&[H$!-'W;G!#J@/!-&x1Gr!#J?-GpQ?R!-&`$!-&8,Gu!#J'1Gx!#J'-Gy!#J'4Gw!#J'%i!s7'{!#J'1!-%9'Oi!#J'%G}QG~p+01Sp+01jp+01ip+01hp+01gp+01f!'3T$QC{!$d`+GiQ>@O2O2fAp!/JO&`p+01_p!/$I&]p+01\p+01[fofnp!+d-&YOE!w3M!#9z9!sJ%!#<k3!yh'!yv3Z3AC!yi%Zi4[3AC!sl%[i4\2P!y<%\i4]2w!s2%]!yH=!s^$Yi4^2P!$xz$^i4_2w!s2%_!s^C!,nI2Q!#GbD;o!0cC&Q<G!#Gb0C!8m50<C!#GX'!0]z+eQD3!0]z'!#GU8Cw!#GG7C|!0B;%!#DE+Ba!0qk,!#GD0D!#4i$<!8+V0!-s'0P!#Bc/QD1g03`6SOjQCkQ!2np7!0Ny:!''Y,!0k5U!t7N!'R~Y52!#:UA1Q4!0oo,O!'RT?3ZQ2VQ2v!7=u$!2DRUSOkO4O6!0m%%D0O2QOjQBR!w:Y?zfG!w:V!tR'qf1O6i4`3LM!sM%`i4a3LM!sT%a!|03!&CL9!1#p$!{l$<AQ!1#C6!1#21C|!1#2B!{4/C9QCq!0x},!1#JJ4eQAT!3^e+!#;gJ!s-94N!s-13|i4b3L6!#]W$bi4c3S!3Yj$4ci4d3SD!vo%!3Kx$!3KpG!3Lb9!sJ%V!#M=0!7hG<!sl:_!sl'Q6Xg03aG!%qC%!z1%!-:j/<O!2/lf5fMf\p!8/yQ!#@T,i4e5RSTK!#NW$ei4f4SHB!2dN$f!sK$^!s+$_i4g3AB!#Nl$gi4h3_H!&X+$!3b32!#?}5i2R!/iB$ii4j2R5!s2$j!s^Ek2R4!sR$k!sREl2R!%K=$l!sREm2R!#;;$m!sREn2R!#;/$n!#;/6!sR/!srEo2_!#R;$o!sR=i4p1s!wE$pi4q1B!s1$q!sh$vpB013b!s+$a!s+$`!s+$ci4r2U!wa%ri4s3STc!s3$si4t3MI!s3%ti4u3x!%_g$4ui4v3x!%_z$4vi4w3x!#|5$4wi4x3x!#|H$4xi4y3x17!s3$yi4z3!/nT&zi4{3!/np&{i4|3!57:%4|i4}3!57V%4}i4~3!57r%4~i503!586%50i512!58|$51i522!59>$52i532!9Kz$53i542!9Lf$54i552m!uA$55i561Q!s1$6o").
Qed.

  (** the loop head [a1115], the format pointer at FMT + i, the va pointer aq *)
  Definition lregs (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 : word) (p aq : word) (y22 y28 y29 y30 y31 : word) :=
    mkR y1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp y5 y6 y7 sp y9 y10 y11 y12 y13 y14 y15 y16 y17
        (Z_to_bv 64 10) p (Z_to_bv 64 (addr! S_FLAGS)) aq y22 (Z_to_bv 64 9) (Z_to_bv 64 (bv_unsigned sp + -2184))
        (Z_to_bv 64 PAT) (Z_to_bv 64 (-1)) (Z_to_bv 64 37) y28 y29 y30 y31.

  (** the entry: an empty format ends here; otherwise [a1115] at the format's first byte *)
  Lemma L_entryG :
    (0 < L -> forall mc dj, INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) [CB 40 dj] ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG POST (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + 0)) a2 y22 y28 y29 y30 y31)
                             F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x114))) fc None mc (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (Z_to_bv 64 AddrA.f__ZL13printf_commonPvPKcS_) fc None m (seg_rom asegs)).
  Proof.
    intros KL.
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl asegs m) as WM.
    pose proof BL_ok as B; unfold BL in B.
    assert (RSTK' : rng RNG (bv_unsigned sp + -2320) 2320) by (eapply rng_sub'; [exact RSTK| lia]).
    pose proof MI as MIc. pose proof FB as FBc. pose proof GOT as GOTc. pose proof SHB as SHBc. pose proof LAY as LAYc.
    pose proof ST as ST0.
    assert (FBL : (FMT + Z.of_nat (length (zb fmt ++ [Z_to_bv 8 0])) <= AddrA.img_hi)%Z) by (rewrite length_app, zb_length; cbn [length]; lia).
    pose proof (zb_length fmt) as FBZ.
    hide_sec.
    subst a1.
    carve_frame 104%nat ST0.
    destruct (stk_split _ _ lo (bv_unsigned sp + -2176) _ ST0 ltac:(lia)) as [ST1 STM]. clear ST0.
    carve_frame 40%nat ST1. carve_frame 24%nat ST1.
    do 4 zstep. do 4 zstep. do 4 zstep. do 4 zstep. do 6 zstep. zstep.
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
    (* [a1115]: the ctx store and the first byte *)
    zs. zs. zs.
    destruct (Nat.eq_dec (length fmt) 0) as [L0|L0].
    - (* the empty format: straight to the epilogue *)
      assert (E0 : nth_error (zb fmt ++ [Z_to_bv 8 0]) (Z.to_nat 0) = Some (Z_to_bv 8 0))
        by (destruct fmt; [reflexivity | cbn in L0; lia]).
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => lazymatch goal with MUc : munch _ m mc, MIc : mem_inv _ mc |- _ =>
        pose proof (fmt_rd mc 0 _ MIc MUc E0 ltac:(lia)) as RD0; rewrite Z.add_0_r in RD0 end end.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_litF.
      eapply L_exit; [ | eassumption | reflexivity].
      split; [eassumption|]. split; [eexists; split; [eassumption | reflexivity]|]. repeat (split; [eassumption|]). eassumption.
    - (* [a1115] at the first byte *)
      destruct (nth_error fmt 0) as [c0|] eqn:EF; [|apply nth_error_None in EF; lia].
      assert (HC0 : 0 < c0 < 256) by (eapply (proj1 (Forall_forall _ _) FC); eapply nth_error_In; exact EF).
      assert (E0 : nth_error (zb fmt ++ [Z_to_bv 8 0]) 0 = Some (Z_to_bv 8 c0))
        by (rewrite nth_error_app1 by (rewrite zb_length; lia); unfold zb; rewrite nth_error_map, EF; reflexivity).
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => lazymatch goal with MUc : munch _ m mc, MIc : mem_inv _ mc |- _ =>
        pose proof (fmt_rd mc 0 _ MIc MUc E0 ltac:(lia)) as RD0; rewrite Z.add_0_r in RD0 end end.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. br HC0.
      do 17 zs.
      replace (Z_to_bv 64 FMT) with (Z_to_bv 64 (FMT + 0)) by (f_equal; lia).
      eapply KL; [lia | | eassumption].
      split; [eassumption|]. split; [eexists; split; [eassumption | reflexivity]|]. repeat (split; [eassumption|]). eassumption.
  Qed.

  Notation dcells1 :=
    ([C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 18446744073709551615); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
     C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3)]) (only parsing).

  (** [a1115] -> [a1115]: the directive memset to zero, argIdx = precisionIdx = -1 (u2's L_head) *)
  Lemma L_head : forall Q mc dcs p aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcs -> cells_size dcs = 40%nat ->
    (forall mc', INV mc' -> rw_cells asegs mc' (bv_unsigned sp + -2216) dcells1 ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x114))) fc None mc (seg_rom asegs)).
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

  (** [a1115]: k bytes, none '%' (nor NUL) *)
  Lemma L_skip : forall Q mc (k : nat) (i : Z) aq,
    mem_inv asegs mc -> munch W m mc -> (0 <= i)%Z -> (i + Z.of_nat k <= L)%Z ->
    (forall j c, (Z.to_nat i <= j < Z.to_nat i + k)%nat -> nth_error fmt j = Some c -> c <> 37%Z) ->
    (forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + (i + Z.of_nat k))) aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + i)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc k. induction k as [|k IH]; intros i aq MIc MUc Hi Hk NP K; intros.
    - specialize (K y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31).
      rewrite Z.add_0_r in K. exact K.
    - pose proof BL_ok as B; unfold BL in B. unfold lregs.
      destruct (fmt_char mc i MIc MUc ltac:(lia)) as (c & Hn & RB & RD).
      assert (NP0 : c <> 37%Z) by (eapply NP; [|exact Hn]; lia).
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_cases K1; zify_cond K1. { exfalso. clear -K1 NP0 RB. lia. }
      zs. if_cases K2; zify_cond K2. { exfalso. clear -K2 RB. lia. }
      zs. zs. zs.
      replace (FMT + i + 1)%Z with (FMT + (i + 1))%Z by lia.
      eapply (IH (i + 1)%Z); [exact MIc | exact MUc | lia | lia | | ].
      { intros j c' Hj Hc'. eapply NP; [|exact Hc']. lia. }
      intros. replace (i + 1 + Z.of_nat k)%Z with (i + Z.of_nat (S k))%Z by lia. apply K.
  Qed.

  (** [a1115] at the format's NUL, the directive zero: to the epilogue (u2's L_last) *)
  Lemma L_nul : forall mc aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcells1 ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG POST (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + L)) aq y22 y28 y29 y30 y31)
                          F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc (seg_rom asegs)).
  Proof.
    intros mc aq IV DIR. intros. unfold lregs. pose proof IV as IV0. prep IV.
    assert (HL : nth_error (zb fmt ++ [Z_to_bv 8 0]) (Z.to_nat L) = Some (Z_to_bv 8 0))
      by (rewrite nth_error_app2 by (rewrite zb_length; lia); rewrite zb_length, Nat2Z.id, Nat.sub_diag; reflexivity).
    assert (CC : True) by exact I.
    pose proof (fmt_rd mc L (Z_to_bv 8 0) MI1 MU1 HL ltac:(lia)) as RD.
    zs. cbv beta. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. br CC. zs. br CC.
    zs. cbv beta. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. br CC. zs.
    zs. cbv beta. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. br CC.
    eapply L_exit; [exact IV0 | exact DIR | reflexivity].
  Qed.

  (** [a1115], after a directive, at FMT + i: the NUL ends the walk, any other byte starts the next round at [a1115] *)
  Lemma L_next : forall mc dcs (i : Z) aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcs -> cells_size dcs = 40%nat -> (0 <= i <= L)%Z ->
    (i < L ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG POST (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + i)) aq y22 y28 y29 y30 y31)
                             F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x114))) fc None mc (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG POST (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + i)) aq y22 y28 y29 y30 y31)
                          F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x10c))) fc None mc (seg_rom asegs)).
  Proof.
    intros mc dcs i aq IV DIR SZ Hi K. intros. unfold lregs. pose proof IV as IV0. prep IV.
    destruct (Z.eq_dec i L) as [EL|NL].
    - subst i.
      assert (HL : nth_error (zb fmt ++ [Z_to_bv 8 0]) (Z.to_nat L) = Some (Z_to_bv 8 0))
        by (rewrite nth_error_app2 by (rewrite zb_length; lia); rewrite zb_length, Nat2Z.id, Nat.sub_diag; reflexivity).
      pose proof (fmt_rd mc L (Z_to_bv 8 0) MI1 MU1 HL ltac:(lia)) as RD.
      zs. cbv beta. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_litF.
      eapply L_exit; [exact IV0 | exact DIR | exact SZ].
    - destruct (fmt_char mc i MI1 MU1 ltac:(lia)) as (c & Hn & RB & RD).
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. br RB.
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

  (** the param-index test's digit loop, [a1115]: a1 at FMT + k, digits [ds] there, then [c] (neither a digit nor '$') *)
  Lemma L_dl1 : forall Q mc (ds : list Z) (k : nat) c p aq,
    mem_inv asegs mc -> munch W m mc ->
    seg k (ds ++ [c]) -> Forall (fun d => 48 <= d <= 57)%Z ds -> ~ (48 <= c <= 57)%Z -> c <> 36%Z ->
    (forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x1ac))) fc None mc (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 (Z_to_bv 64 (FMT + Z.of_nat k)) y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x18c))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc ds. induction ds as [|d ds IH]; intros k c p aq MIc MUc H DG ND N36 K; intros; unfold lregs;
      pose proof BL_ok as B; unfold BL in B.
    - destruct (seg_cons _ _ _ H) as [H1 _]. destruct (fmt0_range _ _ H1) as [Rc Lk].
      pose proof (fmt_rdZ mc k c MIc MUc H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs.
      if_cases K1; zify_cond K1. { exfalso. clear - K1 ND Rc. change 18446744073709551615 with (Z.ones 64) in K1.
        rewrite ?Z.land_ones in K1 by lia. change (2 ^ 64) with 18446744073709551616 in K1. Z.div_mod_to_equations. lia. }
      zs. zs. if_cases K2; zify_cond K2; [|exfalso; clear - K2 N36; lia].
      apply K.
    - destruct (seg_cons _ _ _ H) as [H1 H2]. destruct (fmt0_range _ _ H1) as [Rd Lk].
      inversion DG as [|? ? Hd DG']; subst.
      pose proof (fmt_rdZ mc k d MIc MUc H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs.
      if_cases K1; zify_cond K1; [|exfalso; clear - K1 Hd; change 18446744073709551615 with (Z.ones 64) in K1;
        rewrite ?Z.land_ones in K1 by lia; change (2 ^ 64) with 18446744073709551616 in K1; Z.div_mod_to_equations; lia].
      rewrite ?unsigned_lit by lia.
      replace (FMT + Z.of_nat k + 1)%Z with (FMT + Z.of_nat (S k))%Z by lia.
      eapply IH; eassumption.
  Qed.

  Notation dcellsB beg :=
    ([C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 18446744073709551615); C8 (Z_to_bv 64 beg); C8 (Z_to_bv 64 0);
     C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3)]) (only parsing).

  (** [a1115] at a '%' (FMT + i), the next byte c1 neither '%' nor NUL; ASan's "n$" test: a digit c1 starts a run of
      digits [ds] (worth at most INT_MAX) followed by a byte [c] that is not '$'. To [a1115] at FMT + i + 1. *)
  Lemma L_pct : forall Q mc (i : nat) c1 aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcells1 ->
    seg i [37; c1] -> c1 <> 37%Z -> c1 <> 0%Z ->
    ((48 <= c1 <= 57)%Z -> exists ds c, seg (S i) (ds ++ [c]) /\ ds <> [] /\ Forall (fun d => 48 <= d <= 57)%Z ds
                                 /\ ~ (48 <= c <= 57)%Z /\ c <> 36%Z /\ (dval 0 ds <= 2147483647)%Z) ->
    (forall mc', INV mc' -> rw_cells asegs mc' (bv_unsigned sp + -2216) (dcellsB (FMT + Z.of_nat i)) ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + Z.of_nat i + 1)) aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x1ac))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + Z.of_nat i)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc i c1 aq IV DIR H N37 N0 HD K. intros. unfold lregs. pose proof IV as IV0. prep IV.
    destruct (seg_cons _ _ _ H) as [H0 H1']. destruct (seg_cons _ _ _ H1') as [H1 _].
    destruct (fmt0_range _ _ H1) as [Rc1 Li1].
    pose proof (fmt_rdZ mc i 37 MI1 MU1 H0) as RD0.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_litF.
    zs. frd (S i) c1 H1. replace (FMT + Z.of_nat (S i))%Z with (FMT + Z.of_nat i + 1)%Z in RD by lia.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. br N37. zs. br N0.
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

  Lemma istrchr_none : forall A str c, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte c str = None -> istrchr_res A str c = 0%Z.
  Proof. intros A str c H. unfold istrchr_res. rewrite H. reflexivity. Qed.
  Lemma istrchr_some : forall A str c i, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte c str = Some i -> istrchr_res A str c = (A + Z.of_nat i)%Z.
  Proof. intros A str c i H. unfold istrchr_res. rewrite H. reflexivity. Qed.

  (** the premises of the runtime's string calls (u2's prem) *)
  Ltac prem :=
    lazymatch goal with
    | |- evtF _ _ _ _ => idtac
    | |- mem_inv _ _ => first [assumption | eassumption | idtac "prem: mem_inv"; fail]
    | |- context [bv_unsigned (Z_to_bv 64 _)] => rewrite !unsigned_lit by lia; prem
    | |- stk _ _ _ _ => first [assumption | eassumption | idtac "prem: stk"; fail]
    | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte _ _ = _ => first [eassumption | idtac "prem: find_byte"; fail]
    | |- rw_cells _ _ _ _ => first [eassumption | idtac "prem: rw_cells"; fail]
    | |- u8arr _ _ _ _ => first [eassumption | idtac "prem: u8arr"; fail]
    | |- bytes_at _ _ _ _ => first [eassumption | first [apply flags_bytes | apply jzt_bytes | apply ccss_bytes | apply aefg_bytes | apply dioux_bytes | apply cs_bytes | apply csb_bytes | apply ss_bytes | idtac "prem: bytes_at"; fail]; assumption]
    | |- Forall _ _ => first [exact flags_noz | exact jzt_noz | exact ccss_noz | exact aefg_noz | exact dioux_noz | exact cs_noz | exact csb_noz | exact ss_noz | assumption | idtac "prem: Forall"; fail]
    | |- _ = Z_to_bv 64 _ => first [reflexivity | idtac "prem: eq"; fail]
    | |- rng _ _ _ => first [ assumption | eapply rng_sub'; [exact RI | cbn; unfold sf_hide in *; lia] | eapply rng_sub'; [exact RSTK | unfold sf_hide in *; lia] | idtac "prem: rng"; fail ]
    | |- ?g => unfold sf_hide in *; first [lia | cbv; discriminate | cbn; lia | idtac "prem: other" g; fail]
    end.

  (** the flags loop, [a1115]: s3 at FMT + k, a2 = s3 - 1; the flag bytes [fl], then [c] (no flag, not NUL); to [a1115]
      with s3 one past [c], s1 = s3 - 2 and a0 = 0 *)
  Lemma L_flags : forall Q mc dcs (fl : list Z) (k : nat) c aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcs -> cells_size dcs = 40%nat ->
    seg k (fl ++ [c]) -> Forall (fun f => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte f B_FLAGS <> None) fl -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte c B_FLAGS = None -> c <> 0%Z ->
    (forall y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 (Z_to_bv 64 (FMT + Z.of_nat (k + length fl) - 1)) (Z_to_bv 64 0)
                                 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + Z.of_nat (k + length fl) + 1)) aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x1cc))) fc None mc (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 (Z_to_bv 64 (FMT + Z.of_nat k - 1)) y13 y14 y15 y16 y17
                              (Z_to_bv 64 (FMT + Z.of_nat k)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x1b0))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc dcs fl. induction fl as [|f fl IH]; intros k c aq IV DIR SZ H FF NFc N0 K; intros; unfold lregs;
      pose proof IV as IV0; prep IV.
    - destruct (seg_cons _ _ _ H) as [H1 _]. destruct (fmt0_range _ _ H1) as [Rc Lk].
      pose proof (fmt_rdZ mc k c MI1 MU1 H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs.
      call istrchr_spec. all: prem.
      rewrite (istrchr_none _ _ _ NFc).
      zs. zs. zs. if_litF.
      cbn [length] in K. rewrite Nat.add_0_r in K. rewrite ?unsigned_lit by lia.
      apply K.
    - destruct (seg_cons _ _ _ H) as [H1 H2]. destruct (fmt0_range _ _ H1) as [Rf Lk].
      inversion FF as [|? ? HFf FF']; subst.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte f B_FLAGS) as [ix|] eqn:EF; [|congruence].
      assert (N0f : f <> 0%Z) by (intro E; subst f; cbv in EF; discriminate).
      pose proof (fmt_rdZ mc k f MI1 MU1 H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs.
      call istrchr_spec. all: prem.
      rewrite (istrchr_some _ _ _ _ EF).
      assert (IXB : (Z.of_nat ix < 7)%Z) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte_Some in EF; destruct EF as [EF _]; cbn in EF; lia).
      zs. zs. zs. if_cases K1; zify_cond K1; [|clear - K1 IXB; kz K1].
      rewrite ?unsigned_lit by lia.
      replace (FMT + Z.of_nat k + 1)%Z with (FMT + Z.of_nat (S k))%Z by lia.
      replace (FMT + Z.of_nat k - 1 + 1)%Z with (FMT + Z.of_nat (S k) - 1)%Z by lia.
      eapply (IH (S k) c aq); [inv_close | exact DIR | exact SZ | exact H2 | exact FF' | exact NFc | exact N0 |].
      intros. replace (S k + length fl)%nat with (k + length (f :: fl))%nat by (cbn [length]; lia). apply K.
  Qed.

  (** the width's digit loop, [a1115]: s1 one before FMT + k, digits [ds] there, then [c]; to [a1115] with a0 = c and
      s1 = s3 at [c] *)
  Lemma L_dl2 : forall Q mc (ds : list Z) (k : nat) c aq,
    mem_inv asegs mc -> munch W m mc ->
    seg k (ds ++ [c]) -> Forall (fun d => 48 <= d <= 57)%Z ds -> ~ (48 <= c <= 57)%Z ->
    (forall y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 (Z_to_bv 64 (FMT + Z.of_nat (k + length ds))) (Z_to_bv 64 c) y11 y12 y13 y14 y15 y16 y17
                                 (Z_to_bv 64 (FMT + Z.of_nat (k + length ds))) aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x228))) fc None mc (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 p y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 (Z_to_bv 64 (FMT + Z.of_nat k - 1)) y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x214))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc ds. induction ds as [|d ds IH]; intros k c aq MIc MUc H DG ND K; intros; unfold lregs;
      pose proof BL_ok as B; unfold BL in B.
    - destruct (seg_cons _ _ _ H) as [H1 _]. destruct (fmt0_range _ _ H1) as [Rc Lk].
      pose proof (fmt_rdZ mc k c MIc MUc H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. zs.
      if_cases K1; zify_cond K1; [clear - K1 ND Rc; kz K1|].
      cbn [length] in K. rewrite Nat.add_0_r in K. rewrite ?unsigned_lit by lia.
      try replace (FMT + Z.of_nat k - 1 + 1)%Z with (FMT + Z.of_nat k)%Z by lia.
      apply K.
    - destruct (seg_cons _ _ _ H) as [H1 H2]. destruct (fmt0_range _ _ H1) as [Rd Lk].
      inversion DG as [|? ? Hd DG']; subst.
      pose proof (fmt_rdZ mc k d MIc MUc H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. zs.
      if_cases K1; zify_cond K1; [|clear - K1 Hd; kz K1].
      rewrite ?unsigned_lit by lia.
      try replace (FMT + Z.of_nat k - 1 + 1)%Z with (FMT + Z.of_nat (S k) - 1)%Z by lia.
      try replace (FMT + Z.of_nat k)%Z with (FMT + Z.of_nat (S k) - 1)%Z by lia.
      eapply (IH (S k)); [exact MIc | exact MUc | exact H2 | exact DG' | exact ND |].
      intros. replace (S k + length ds)%nat with (k + length (d :: ds))%nat by (cbn [length]; lia). apply K.
  Qed.

  (** the precision's digit loop, [a1115]: s3 one before FMT + k, digits [ds] there, then [c]; to [a1115] with s6 = s3
      at [c] *)
  Lemma L_dl3 : forall Q mc (ds : list Z) (k : nat) c aq,
    mem_inv asegs mc -> munch W m mc ->
    seg k (ds ++ [c]) -> Forall (fun d => 48 <= d <= 57)%Z ds -> ~ (48 <= c <= 57)%Z ->
    (forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17
                                 (Z_to_bv 64 (FMT + Z.of_nat (k + length ds))) aq (Z_to_bv 64 (FMT + Z.of_nat (k + length ds))) y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x288))) fc None mc (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + Z.of_nat k - 1)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x3bc))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc ds. induction ds as [|d ds IH]; intros k c aq MIc MUc H DG ND K; intros; unfold lregs;
      pose proof BL_ok as B; unfold BL in B.
    - destruct (seg_cons _ _ _ H) as [H1 _]. destruct (fmt0_range _ _ H1) as [Rc Lk].
      pose proof (fmt_rdZ mc k c MIc MUc H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. zs.
      if_cases K1; zify_cond K1; [clear - K1 ND Rc; kz K1|].
      zs.
      cbn [length] in K. rewrite Nat.add_0_r in K. rewrite ?unsigned_lit by lia.
      try replace (FMT + Z.of_nat k - 1 + 1)%Z with (FMT + Z.of_nat k)%Z by lia.
      apply K.
    - destruct (seg_cons _ _ _ H) as [H1 H2]. destruct (fmt0_range _ _ H1) as [Rd Lk].
      inversion DG as [|? ? Hd DG']; subst.
      pose proof (fmt_rdZ mc k d MIc MUc H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. zs.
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

  (** [a1115] -> [a1115]: the byte after the flags (at FMT + p) is not '*'; the width digits [wd] (worth at most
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
                           F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x228))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 (Z_to_bv 64 (FMT + Z.of_nat p - 1)) (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                              (Z_to_bv 64 (FMT + Z.of_nat p + 1)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x1cc))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc p wd c2 beg aq IV DIR H DG ND N42 VB K. intros. unfold lregs. pose proof IV as IV0. prep IV.
    destruct wd as [|d wd'].
    - (* no width *)
      destruct (seg_cons _ _ _ H) as [H1 _]. destruct (fmt0_range _ _ H1) as [Rc Lk].
      frd p c2 H1. try replace (FMT + Z.of_nat p)%Z with (FMT + Z.of_nat p + 1 + -1)%Z in RD by lia.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. br N42.
      zs. zs. frd p c2 H1.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs.
      if_cases K1; zify_cond K1; [|clear - K1 ND Rc; kz K1].
      cbn [length] in K. rewrite Nat.add_0_r in K.
      eapply K; [inv_close | eassumption].
    - (* the width digits: internal_atoll, the field width stored, the digit loop *)
      inversion DG as [|? ? Hd DG']; subst.
      destruct (seg_cons _ _ _ H) as [H1 _]. destruct (fmt0_range _ _ H1) as [Rd Lk].
      pose proof (seg_app _ _ _ H) as [_ HSc]. destruct (seg_cons _ _ _ HSc) as [HSc0 _].
      destruct (fmt0_range _ _ HSc0) as [Rc Lc].
      frd p d H1. try replace (FMT + Z.of_nat p)%Z with (FMT + Z.of_nat p + 1 + -1)%Z in RD by lia.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. br Hd.
      zs. zs. frd p d H1.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs.
      if_cases K1; zify_cond K1; [clear - K1 Hd; kz K1|].
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => lazymatch goal with MUc : munch _ m mc |- _ =>
        pose proof (fmt_seg_bytes mc p ((d :: wd') ++ [c2]) MUc ltac:(discriminate) H) as BYS end end.
      unfold zb in BYS. rewrite map_app in BYS. fold (zb (d :: wd')) in BYS. cbn [map] in BYS.
      zs. zs.
      call iatoll_spec.
      all: rewrite ?unsigned_lit by lia.
      all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | exact RI | discriminate
                 | (constructor; assumption)
                 | (unfold zlength; eapply rng_sub'; [exact RI | lia])
                 | lia
                 | match goal with |- ?g => idtac "ATOLL-OPEN:" g; fail 1 end ].
      zs.
      eapply (L_dl2 Q _ (d :: wd') p c2 aq); [eassumption | eassumption | exact H | constructor; assumption | exact ND |].
      intros. eapply K; [inv_close | eassumption].
  Qed.

  Definition pval (pdo : option (list Z)) : Z := match pdo with Some pd => dval 0 pd | None => 0 end.
  Definition plen (pdo : option (list Z)) : nat := match pdo with Some pd => S (length pd) | None => 0 end.
  Definition pc2 (pdo : option (list Z)) (c4 : Z) : Z := match pdo with Some _ => 46 | None => c4 end.
  Definition pseg (q : nat) (pdo : option (list Z)) (c4 : Z) : Prop :=
    match pdo with
    | None => seg q [c4] /\ c4 <> 46%Z
    | Some pd => seg q (46 :: pd ++ [c4]) /\ Forall (fun d => 48 <= d <= 57)%Z pd /\ (dval 0 pd <= 2147483647)%Z
    end.

  (** [a1115] -> [a1115]: no precision (a0 not '.'), or '.' and its digits [pd] (worth at most INT_MAX, possibly
      none) through internal_atoll and the digit loop; [c4] after, neither a digit nor '*' *)
  Lemma L_prc : forall Q mc (q : nat) (pdo : option (list Z)) c4 fw beg aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) (dcellsW fw (Z_to_bv 64 0) beg 0 (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 0)) ->
    pseg q pdo c4 -> ~ (48 <= c4 <= 57)%Z -> c4 <> 42%Z ->
    (forall mc', INV mc' ->
       rw_cells asegs mc' (bv_unsigned sp + -2216) (dcellsW fw (Z_to_bv 64 (pval pdo)) beg 0 (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 0)) ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq
                                 (Z_to_bv 64 (FMT + Z.of_nat (q + plen pdo))) y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x288))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 (Z_to_bv 64 (pc2 pdo c4)) y11 y12 y13 y14 y15 y16 y17
                              (Z_to_bv 64 (FMT + Z.of_nat q)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x228))) fc None mc (seg_rom asegs)).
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
        zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. br N42.
        zs. zs. frd (S q) c4 H3. replace (FMT + Z.of_nat (S q))%Z with (FMT + Z.of_nat q + 1)%Z in RD by lia.
        zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs.
        if_cases K1; zify_cond K1; [|clear - K1 ND Rc; kz K1].
        cbn [length] in K. replace (q + 1)%nat with (S q) in K by lia.
        replace (FMT + Z.of_nat q + 1)%Z with (FMT + Z.of_nat (S q))%Z by lia.
        eapply K; [inv_close | eassumption].
      + (* the digits: internal_atoll, the precision stored, the digit loop *)
        inversion DG as [|? ? Hd DG']; subst.
        destruct (seg_cons _ _ _ H1) as [H3 _]. destruct (fmt0_range _ _ H3) as [Rd Ld].
        frd (S q) d H3. replace (FMT + Z.of_nat (S q))%Z with (FMT + Z.of_nat q + 1)%Z in RD by lia.
        zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. br Hd.
        zs. zs. frd (S q) d H3. replace (FMT + Z.of_nat (S q))%Z with (FMT + Z.of_nat q + 1)%Z in RD by lia.
        zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs.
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

  (** [a1115] -> [a1115]: [lmn] (at most two) 'l's at FMT + r, then the conversion character [t] (not in "jztLq",
      not 'l', 'h' or NUL): the length modifier, the end pointer and the conversion stored *)
  Lemma L_lenc : forall Q mc (r lmn : nat) t fw fp beg aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) (dcellsW fw fp beg 0 (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 0)) ->
    (lmn <= 2)%nat -> seg r (repeat 108%Z lmn ++ [t]) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte t B_JZT = None -> t <> 108%Z -> t <> 104%Z -> (0 < t < 256)%Z ->
    (forall mc', INV mc' ->
       rw_cells asegs mc' (bv_unsigned sp + -2216)
         (dcellsW fw fp beg (FMT + Z.of_nat (r + lmn + 1)) (lmb lmn 1) (lmb lmn 2) (Z_to_bv 8 t)) ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17
                                 (Z_to_bv 64 (FMT + Z.of_nat (r + lmn + 1))) aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x2bc))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq
                              (Z_to_bv 64 (FMT + Z.of_nat r)) y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x288))) fc None mc (seg_rom asegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_I_pcgWalk ()) [] "#@=Hp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp'2p'3g0000S10p-0pB1000g0017S11g001ZS12g0028S13Q!s%1g002]S14O1O1S15O1S16!s2%7O1S18O1S19O1S1:g003BS1;Q11Q12Q16O1S1<O1S1=O1!tB%S1>g02MbS1?Q1?g00;MS1@Q1:!s%$@Q1:g03bSS1Af7O1g00>nS1Bg004gS1Cf8g0079S1Dg007VS1EQ19p,2spO2S1Fg008@S1G!u1/8^S1H!s4$!s++!te$IO1S1JO1!s$/S1KO2S1Lg00@3S1Mg00@SS1Ng03d3S1Of4O1Q1MQ1NQ1Of3!s3'g00AWS1Pg00B[S1QQ19g00;kS1R!t>$!s%~!s%~1HQ!xb'SO1S1TO1S1U!vG'VO1S1W!vW,XO1S1Y!s2%Z!vt1!s$SS1[!sKEO1O2O1S1\!wV'PQ!w?$f2!s>%]!s>2g00CaS1^O2S1_O1S1`!x&'3e7S1a!sL$<Q!sG%bO1S1c!sh'!s/Eg03f;S1dg00c]S1eQ!s%$g00d<S1fO!uJ$gO1S1hg03g?S1iQ1=Q1bQ1hO3O2g00CAS1jQ1NO1O3S1kO3!s$64g03g^S1lf7Q1gO2g03h8S1mf9g03iXS1n!|O$i!s+$R!{j'!x7%3!x=/oO1S1p!s2%qO1S1rO1S1sf8O3!uF$@f7Q1jQ1@O1!tG$2g00PcS1tQ1;Q1?O1g03j5S1uf8g03kKS1v!sJ$N]S1w!sG$O3g00Z0S1xQ1tQ1@f9Q1sO!|?$!s8':!tr-3Q1pO1S1y!tb%zO1S1{O3!~^$H_S1|g00[MS1}Q1^f;O2Q1}f;!sf-8!s^%~O1S20O2O2Q1>Q1Af0O1Q1BQ1Cf1Q1L!}p,=!}}/<!s3,!yc4;O2!sD,!s;&Q1Dp,3FMTg00:MS21g03ldS22Q22f@f?O2!xm$f!z`%O2!si/!yX5ag03m;S23f?!s]/!sE+Q!s@%g!s;1!zk$f>!s;%!yD:!#6R&!s%Qg00KXS24Q1Cp,3RNGfUg00L[S25g03n[S26fAf@f?f>f=f<f;f:f9f8f7f6f5!v?2Q21Q!v5%SfR!v55fMf4f3f2f1f0ODp,1F!sf'!z{/3!#4=,3!s51!{A/5O1S27O1S28O1S29!#3+&S2:!s/';O1S2<!s2%=!sF,>O2S2?p,2fcQ1wQ1:O1S2@fDg00O?S2AQ1CO1O7O4i203y31pB1120i213y30!s3$1i223y29!s3$2i233y28!s3$3i243y22!s3$4i253y17!s3$5i263y16!s3$6i273y15!s3$7i283y14!s3$8i293y13!s3$9i2:3y1!st%:i2;3y1!t]%;i2<3y1!t]%<i2=2y!t\%=i2>2y!tA%>i2?2y!t@%?i2@2y!t?%@i2A2y!so%A!#=<$!s+%i2B3mc'!s?$B!ybVQ1:fJQ1AfRO1Q1|!}A&SQ1DQ1FQ1GQ!~H$2BO2S2C!|t+p,3s11!},-!s7$0!s702s9!s628!s627!s626!s625!s624!s623!s622!s62!to12s!tn2raO1Q!#7x'!s$;S2DO4Q1|g031CS2Eg00gES2F!s]$Q!s-'!vX+T!vX-!#C'2!{k$IO1S2GO!#;m/S2HO2S2If0O4Q1tQ1?g040=S2J!#5u$e!s%ahO1S2KO1S2L!t>'M!tO1!s$5S2NO3S2OO2i2C2cspB012CO2!v$$068S2P!y?3!ue5JO1S2QO1S2RO1S2SO1S2T!t0&2S2UQ2C!vz$Q!ss&p,2loQ2I!w7&0TiS2VQ1Mg00SiS2WQ1@Q1@O2S2Xg00TIS2Y!s9%!tT:!#4=&!#3v$!#A%/S2[O1S2\O2S2]Q1FO4Q1jQ2XO1O3S2^p,1mfSO3!tV%W4S2_Q1C!s<13dS2`!u-$!v5$!|I,RQ!xf6!#F^-!#5w7oO1S2a!tj%bO1!s$?S2!#::'P!#7633!t:1H!t=:H!tg1!#?]$2dO1S2eO1S2fO1S2gO1S2h!t[A!#<m7R!us4H!tA4!s>/yO1S2i!tR%j!t:v!sD+qO1S2kO1S2l!sy%S2m!t87S2n!t;G!t25!sA'2k!sy5!xQ$p!s:-!t0C!sp%!s]$q!s]P!t4/S2r!sX%!#5A4S2s!}7%!zz'2n!t^C!s%D!#JxD!t[0S2tO4!tN,r!tN7[!uj1`!s/-!uJ/S2uO4O2!s$1Q!#A^/Q25g00M\S2vfC!t0&2IO2S2wp,2gpp,2tpfBfAf@p,2sp!#Az4!v50!|>%xO1S2yO2S2zf6!sF-!{YA!vL%HQ!se%{O1S2|!vQ=S2}fM!#CB4fS!#C-$!tD,27!sU%~!sS+!#5p3HQ2R!t&,S30O2S31O2S32!xc1H!s+~!s+q!vY>!s$~!w0$33!vS'G!#6E$2S34!wV-9!s9%5f5!#Gq$OO!#Gm7!s%-2;O1S36O1S37O1S38!t</9!#G+$2@fTQ!#Fw,fK!|R&UQ2CQ!#@B%Q2EQ!#@8;WQ!#?W%2OO2!#=u,!#<{%VQ!#=63V!#=6/Q2VQ!#;o%VO3!s7$!#;j'!s7'`!s]$!#;e-VQ2cQ!#3|0VQ2nQ!~d-VQ2rQ!~%8!uHBX!uHAW!uH5W!uH;W!uH3W!uH/W!uH/W!uH5W!uH2W!uH9!#4I/YQ25Q2vfGQ!#49/FfEfD!#49$C!#4F$!#4A+Q2zf:Q2}fQ!~w6W!~w&2~Q32Q33Q34Q35!#On&!zC&!yd-X!yd00!w/@Z!w/8!sX?[!sX5!wL,[!w_5[!w_;[!w_3[!w_/[!w_/[!w_5[!w_2[!w_F]!w_&K!w_1JfIfH!w_%G!wl%!wg,Q2zf>Q2}fU!w_6[!w_9!#9[%!w_5\!w_/!#O[$f0!w$5]!w$/!s=,^Q2If1O!#Ju%Q2Jf1O1Q2N!vT&!w3$_!wF5_!wF;_!wF3_!wF/_!tI/_!wF5_!wF2_!wFFa!wF&O!wF1NfMfL!wF%K!wS%!wN,Q2zfBQ2}fY!wF6_!wF9!|h&!wF5`!wF8!u6%`Q2If3!v|/4!v|4b!v|5b!v|;b!v|3b!v|/b!v|/b!v|5b!v|2b!v|:!tV+c!ti5c!ti;c!ti3c!ti/c!ti/c!ti5c!ti2c!ti7!xe0e!xe&S!xe1RfQfP!xe%O!xr%!xm,Q2zfFQ2}f]!xe6c!xe9!}n&!xe5d!#5f2!v=$e!vP5f!vP;f!vP3f!vP/f!vP/f!vP5f!vP2f!vP8!tT+g!tT;g!tT3g!tT/g!tT/g!tT5g!tT2g!tT5!w|0i!w|&W!w|1VfUfT!w|%S!x1%!x+,Q2zfJQ2}fa!w|6g!w|9!~L&!w|5h!w|8i!v;;j!v;3j!v;/j!v;/j!v;5j!v;2j!v;6!t=0k!t=3k!t=/k!t=/k!t=5k!t=2k!t=3!wP0m!wP&[!wP1ZfYfX!wP%W!w]%!wX,Q2zfNQ2}fe!wP6k!wP9!}7&!wP5l!wP3!u|+m!u|3n!u|/n!u|/n!u|5n!u|2n!u|4!t&0o!t&/o!t&/o!t&5o!t&2o!t&1!v~0q!v~&_!v~1^f]f\!v~%[!w3%!w-,Q2zfRQ2}fi!v~6o!v~9!|9&!v~5p!v~3!ui+q!ui/r!ui/r!ui5r!ui2r!ui2!so+s!so/s!so5s!so2s!so/!vX0u!vX&c!vX1bfaf`!vX%_!ve%!v`,Q2zfVQ2}fm!vX6s!vX9!{A&!vX5t!vX3!uV$u!uV/v!uV5v!uV2v!uV0!sM+w!s`5w!s`2w!s`,!v60y!v6&g!v61ffefd!v6%c!vC%!v>,Q2zfZQ2}fq!v66w!v69!zQ&!v65x!v62!t|%y!uG5z!uG2z!uG-!sK+{!sK2{!sK'!uj0}!uj&k!uj1jfifh!uj%g!uw%!ur,Q2zf^Q2}fu!uj6{!uj9!yc&!uj5|!uj8}!u22~!u2'g00E^g00G@g01:6S3:!u>%p,2log00>QS3;Q1F!s6$O2Q2]Q1RQ2[O1S3<p,4RSTKg03RUS3=Q1lf~!#~c%0PGS3>Q21f~O1!#Uk&!#ei$3?O2S3@g03SYS3AQ1?Q1@Q1lQ21Q3>g041ES3Bf~!sc&g015:S3CQ1@!s8&O2Q1gQ3?Q!s;%!sv%DO<fvO4Q3@Q3=!#F<+T!#F<'t!sg%!s;&O1S3E!#^2&aO1S3FO1S3GO3S3HQ!td,tQ1?O1Q21!sg%O1Q!$2a%3T>!sz+!#KH$1f0O1!t8&?f1f0O3g03T[!s1$2O3i2D1ypB012Di2E1x!s1$ES3I!tv'3E!uH'EO2Q2NQ3G!s7'GO2S3JO<fOO4Q3Hg00]\S3KQ2JfUO1O1Q3>Q1^!uU&!s8$S3LO2Q3Kg00:mS3MQ1@p,3fmtO2S3NO1S3O!s[,!s7%PO2S3QQ3Kp+01C!s{-!s6&!xF$^AQ3?!vW$8O1S3RO2S3SQ1}Q1^!wP$!s[&3RO2!s<%g00Y2!wt$!sR$TO2!#x<-S3U!sX'!x5$Vg00^iS3Wg00_ES3X!s`%f1O3pB0000i2F2Ha!vZ$FS3YQ3VQ3W!si'TO2S3Z!t-+!sI$[!#p_&jg00_iS3\!#T}$3\O1g00geS3]Q1@g00hCS3^Q1@f2O2S3_f1g00haS3`!$,k$4S3ag00i?S3b!s8$g00i]S3cg00jAS3d!s;'jlS3eg00kKS3fQ3fg00kkS3gg00loS3hQ!sQ&Q3eQ!sG$Q!sB$mSS3i!tX%ohS3j!u'$4O2S3kg013?S3lg01;=S3m!y&$!sG%3!#`1'ng00n>S3o!sD$<O2S3p!$17$0oHS3qO7Q1wQ3f!|a$2[S3r!tW7Q!tn9Q!ti$Q3kQ!tT$0KS3s!s7$nQ!t?%2\O2S3tO3S3uO4Q!t=$!sqA!sf%uQ3pO3Q3l!s7'kQ!uV&nQ3!$,;$!st%O7O8g013f!sz,gO2S3vg014Hf0f2Q3Cg015TS3wg0164S3xO2S3yQ1tQ!s9%Tf0f2O2Q3xO3dg017!y0%^f1O3O4S3zi2G4__ffpB212Gi2H8__varmap!s8$Hi2I5__wit!s5$Ii2J4__x1!zM$Ji2K4__x!#[T$K!z5&3>f0Q3;f1!wY$!#9F$3>f1Q1Df2!vT&{!|E&DQ3{!sM$Q1Df1Q3;f2f1!#D4&!{<-J!s+$Kf0!#7?&p,2LOO3i2L7__arith!tn$Li2M7__sat32!s7$Mi2N!s7&3!s7$Ni2O5cstr1!s5$Oi2P!s5$0!s5$Pi2Q4cstr!s4$Qi2R5FRLs!sC%Ri2S3Hl!s3%SO7g01;`S3|!#96$Q2]Q3<O3Q3=Q1lp+01@Q1g!u^%!#3W$!x0$!~R$}Q!#8T3Q3B!sZ%!sR-!#8P%!s6&!#8S+DO<fwO4Q3}!#8H/U!#8H03LQ!#8+$~!#8+?!#74$UO1!sW$!#6{$L!#74+JO<fPO4Q3~Q!#6|$V!#6|3!s8$O2Q3OQ!#6K'D!#6K1D!sH%SQ3UQ3YQ!#4R%MQ3\g00emS40g00aAS41!~n%c4S42Q!va&S43g00ajS44!sD%bS!sA$!#ks'45Q!sT&fO2S46O3S47O3g00fYS48O2S49!t<%Q!s/,0Q!t;$!s`'!$5K&S4:Q47O3Q48O2Q1jQ3\!#tK&!#6C&Q!#63$!sS$;Q!#5r%Q3c!~Z9!#3{Vo!}\%O2S4<g011QS4=Q3k!~w&S4>!#4cC4=!#4U&0O2S4?!sa+@O7S4A!#5o&!u+:g00lKS4B!#6-Vg00naS4C!u<'{O2S4D!tN+EO6S4F!tNBQ!tIYQ!tD,sO2S4G!tD+HO6S4I!tD,!w[94A!s@<IQ4FO7S4JO7O8O8O8Q3vQ3z!#65$!#6%$!#5x$!#5p$!tR$|!#>N$f0O2Q1}f0!wR$O2S4K!$B;%1Q1{O3g017_S4L!#>^%4M!sD&2Q1sO3Q!s?'!sv$!sy'3!sy%3!sy&!s?$!s[$3!s[3!s<'{!s<-!#6\/!s+/12Jf0p+01Gfzf{f|O4!#6U&T8__sat109!s8$Ti2U!s8&1!#5g$U!#6N$!#6E$!#6=$!#64$!#6,$!u40~!u4%~!u4/!$EG&~!$EY3~!u3$!#J4%1?Q1lf0!#6Y$1mp+01DQ!$Gy/sf1O!$GG%p+01B!$GJ0!$EI@!#4i&!s6/C!s6,!$EO2!t-$!$ER>!$B9'!vr%4O!$EKPQ23f4!sX/!s@3!$EF6p+01E!$EIu!#O[-p+01\Q25Q!$E=Vp+01ZfG!v&5p+01T!$EC3!$C{&2@fD!#l6112!$C`%!s+$!$BO$!$Bb$!sD%!$Ao$!$B%$!$B;$!$Cv$!$BS$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!|54B!v+3H!#Rd%u!#Rd0tfsfr!#Rd$qfpfofnfmflfkfjfiQ2zfhQ2}p!#>j$!vK3p+01F!#Rj8!#SW%!#Rj3!y|$!vB/i2V1K!u#$Vi2W1H!s1$Wi2X2Hl!s2$Xp+01AQ1lQ1f!#<Z%N!|e&C!|e2Q1f!|f/A!|fSC!|f2B!|fAA!|fLFQ1f!|gU!ug$!|h9!v&'!|i8D!|i~!|i'[!|i_Y!v,8p+01S!|j~!|jog041gS4!y<$E!zI&!z&%!#{M$!#;2$;!s8$g043LS4P!zb$n!#UJ'!zf%Q1^!zd,S4QO3S4R!s|$O3g01B5S4S!{5&CO2O3Q1mQ1e!sG%1!s`+!#<N,!tB%Q!t=%!sq%FO3Q!sl+D!sl1F!sl/!xS3I!#38%v!#380uftfs!#38$r!#3:2Q2zfi!#38%A!#388G!#388h!#3:$!#387H!xh/S4Tf0!ub;HO3S4U!ue,F!ue1I!ue/g043jS4Vp+01Kp+01J!sh$fDfLf1O6!t1&2FQ1=O1S4WO1S4Xg031]S4YQ1C!s^$g032bS4Z!u\3JO1O2S4[O1!{N+4Q4SQ4W!xg$=!}e,HO2S4\!te$!t6$]O3O2O3g00X7S4^Q1:g01\PS4_!vn9K!t8%`O2S4ag01NUS4bQ12!#_&$4cg01=mS4dQ4cQ1^g01>PS4e!s4%O2O3S4fO2S4gO2S4h!~L$!vy%:O1S4iQ1;Q4WQ4iQ!uj+Mf0!uJ11:g02ekS4jQ1<Q19g02T<S4k!s1&eS4lQ1<g02UCS4mf0O1O4O3S4nO2S4oQ2@i2Y2bsn10112E00021112Y00!t'%!um'E!t+$!vU'JO2S4p!#T6$S4qO3i2Z1bpB012ZS4rQ!vX$!vP+Q4`Q4g!z6$!sB&@Q4`!}7$tQ!u\9!sb%f0O2S4s!ug/oQ2@!tz7!tR$[1z!tR$[Q4^Q4X!xa9IO2S4tQ4]O3S4uO2Q4X!tV2f0!t6;S4v!t9&\1o!t9$\!ub%g03XhS4wQ4tO1S4x!x9&4i!vd%!u?%y!sb$!vD%Q3C!sD+!w&04t!vu'zO2!sj/Q4xO2Q4zO3eQ!x['Q!xV$Q!xQ$Q4mQ4u!xM%g03YgS4{!t]$O6!vw,LQ4a!vm,f0O6!wf&1^O2g01dGS4|Q4`!s\$!x-+1E!t4$aO2!x6&S4}g01KaS4~!xK+6!x<<LQ4}!x2G!uQ$!sk>h!skKg01XFS50!u+%g01IOS51!}+$9Q4fO3S52O3S53g02ZcS54Q4aQ4c!sA$!u>'g036@S55!tM+53!tM'!ti$n!x6$YS56O5S57!u40!s5$Q4ieO3g02MAS58Q2W!xX$?O2S59g02NAS5!#mr%O1Q2Y!sD%!#3l8LO1O2S5;!#=N,4S5<Q1jQ59O1S5=g02OFS5>!#\[%!$NQ>~!$Er+S5?!s1,@!$O/N!$H&03FO1S5A!sn%BO1!s$AS5CQ5;!vk+1RQ14O1p,2RI!#\P%!s9&O2S5DQ3yg045NS5E!#9`+Lp+01Jf3O5g046aS5F!wj%3M!sJ%O2S5G!{7$Z8S5HQ1?Q5G!s+$!sO$Nf0O2i2]1!x3%]f0Q22Q3N!sf'Q!{J$5Ig0479!#>s+4QO3S5JO6!sm&MQ5IO2Q3=!s}'!sl&!#[s+5KO2Q1}!x5&NO1Q1DQ3P!uW/LO2S5M!#_j+5FQ21Q1}g047XS5N!t#&!sg+!#a,-NO1O2Q5KQ5Lg048:S5O!#qE$!#`^&@Q1@g048`S5PQ21!s%&1Dg049@S5Q!uj$P!#`f&P!yv,!tp'Q5DOBS5RO<f0O4Q5MQ3=Q4NQ3V!#c&7Q1fQ1^!x4'^O2S5S!#bu,S5Tf<O4S5U!sg$!#b{,c!#tE6c!yD%V!#c/$5W!#c/EcO1Q5V!tO&5V!#c/0^O4S5XQ5W!#c2%d!t-%Y!#c5/!s;$O2S5Z!#c8/SO!#c80SO!#c8,!#qK&5O3S5[Q3Zp-0!s%/!wR+Q!#b;8hO2!s7':Q46O3S5\!#bA'!sX72K!sX,3!sX$!#bp5S5]!#bq+]!xP$_f!#b|&3O2S5!v/$_!#c%C!#_<>4<Q3lQ3n!#_1&5`!#`JB!#`3@nQ4=!#o`&!#r/$H!|9+a!#`L&!|L,bO3S5c!#pn&!tHC!#`K7g01R3S5d!sB7f5O6S5e!#a,:!s[:6O6S5f!s[R7O6S5g!s[R8O6S5h!#gk]5@O2S5i!x2$!#gf'5j!sxYs!s+-kQ5aO3Q5b!#tz%!x#+!#9WRHQ!#9O$!s$CS5kO2S5l!xz'!vP:9O6S5mO7!s$,!#ftB!uj@!vY&!#wP'nO3S5n!#x>M5n!vB$S5o!so,5i!wd'CO2O3S5p!#xA'S5qO8S5r!#h1D!#vs$i2^4__x!#EK$^i2_4__p!#wE$_i2`4__p!#wE$`i2a4__p!sP%ai2b4__p4!s4$bi2c4__p5!s4$c!#53;3>!#y1$2S5sQ1}f2Q1Df3!}e/tO2Q1|f5Q1|f6Q1|f7Q1|f8!#xR$Q5@f!#x_'Q1DQ1Df2!#dC$!sh'Q5kO2f9O!$At'O2S5u!se+!t>$f4O2S5v!#y9'5v!tP/w!s9$!vy%S5xO!#ia'S5y!#id4!s+$!#^`$^!s+$_!s+$`!s+$a!s+$b!s+$cS5zf0Q3QQ1}Q1F!$&X$5{!tQ$!$j=RH!s%Q!#CJ+!s$[S5|!$4=%S5}Q3>!$G2$3;!u?$<!w'%~!xL%!sN'60Q3P!#;Q%WO1!#F+$f3f8fGO;!#m'$!s+$M!s+$N!#lk@i2d2H!#}#$d!x:/!#G&/N!x-$61!xF+61!y-/!x8$ei2e2H!#}Q$e!s+%O:g02PRQ59Q!#H=+O2S62O6g02Q3S63!sC1Q1M!s7$<Q5=O3O3g01<bS6!#Z<0OQ2vf|!#Z90{fzfy!#Z9$xfwfv!#ZJ$!#ZE$Q2zfo!#Z9%G!#I[8M!tf%5O2S66!#Z?2!#[&%!#Z?7N!#Z?&Q4dQ12Q17O1S67!v<$!y;%!yw8!#6c'3Q2hO1S68O1S6!%0A%S6:O1S6;!yA46<Q4eQ67Q6<O2O3S6=g02QTS6>g03B\S6?g01CYS6@!t\&2dO1S6AQ1RQ2eO1S6B!sg$!s7$!t-$!sl$CQ4d!s;&2fO1S6D!sL&6D!sG%EQ4fO5S6F!uM$5O1S6GQ25g01@[S6HQ1:Q!s+@g01AH!#YN$6I!#TC%kO2Q6I!#Y=&frO2S6J!s8/yO2S6K!sm'!s]&Q2~!s^&S6L!sQ'!xu$O2S6M!tI1!t9'o!sY+N!#UJ&=!#UM-f!#vs%012ZS6O!#WT+KO2S6PO1S6QO2!tX335!s}+RO4!u,+|O2S6S!v$7!t]'!ty$T!sa&!#`@$:fxO2S6V!t243!t2+W!t0+{O2S6X!t&8!{H$O2S6Y!s\&Z!sZ&tO2S6[!tX3mO2S6\!sQ&]O4!u=$2@!x;=!s_'qO2S6^!s_&_!wL+s!uQ$`!u<42!u<+a!wz-t!sT$b!t08Q2}!sZ+c!tC&uO2S6d!tY3n!sN+e!wL,Q2wO2S6f!u:>Q2z!s`+g!sr&!s[$h!u544!sO+i!wK+zO2S6j!t$966!{B1sO2S6k!u/3lO2S6l!t#&m!wC%O4!$t'7HQ!$sk+S6nO2S6o!#437O7S6pQ3CQ!%Og$67O1S6qO1S6rQ4SQ6qQ6=O2S6!t`$tQ1tQ6rg01BWS6uQ1CQ39O2Q6sO3dS6vQ3CQ3wQ6@O2S6wQ!$9n&D9S6xQ6=O1Q6@!sP$y!t@&2Wg01E9S6zQ1!s[${O1S6|!tH${Q2YQ!s?$Q6FQ6GO4O2S6}!#_L$6|g01EeS6~!s~&}O3dS70g02RlS71Q1C!uX'!ue%!#\L$66Q52O3S7!#S@+56Q6Q!#3x$G_S73!tb$2VCS74Q1>O2S75Q2YQ!s4$g02VlS76g02WUS77Q6A!wg$Cf0!{h=!s+%mQ6k!xP%6jQ6LO4S78Q!#4,+UQ6hQ!~t0}O2S79!sk1_Q6KQ!~6$!#362!~+-HO2S7:!y<%7;Q6dQ!{N%S7<!}bD!#6N%S7=Q6`Q!}2$!|},!|d'vO2S7>Q6N!s|%?Q!|D3gQ6VQ!{`$!#3{9!zm&61O2S7@!{a'6[Q6]O4S7A!t#%BO4S7CO5!{G$!x-%39!sa'GO2S7DO3S7E!{>'O5p+01OO4!#7@%EQ73Q10Q6pO2S7Ff1g02[mS7GQ7FO1O;g02]5S7H!#?3/<Q72Q1=g02^ES7IQ76Q!xV-!#fH'f0O3S7JQ!tn+!tU/O1i2f1v!tS$fg02^mS7K!#`y%72Q66!z;'g01J:S7LQ1:!tE$!#f?&65!#Z+$7MO2S7NQ66Q!sK5!#fd$66O2!#n[$2Q7NQ54Q66!#dJ&Q4~!sq'O6g01cjS7OQ1@!wH+O1S7PQ7MQ65Q4|Q65O1O6O6!#h6$=g01M2S7Q!u>%S7RO6!#l|$p+01KQ1@!#uZ2PQ25!yn6!{O2!xp%4sO2S7S!{Z'79Q!z]'7B!#5&%!#4`0O!#zp0!#mM&1:g02GjQ6og02I2Q!#r,$13!%0T$7TO1S7UQ4dQ7U!#B@,!#BF-Y!#Ag/7VO1S7WQ4eQ7UQ7WO2O3S7X!#LD$2aO1S7YO2S7ZO2S7[Q!#ra%:f0!#7%5!#CI/!#C@$!%:i7S7\O2S7]!#n'&S7^!#qI27ZQ6n!xS%!#`>$:Q7]O2!sG0!y#&o!#N#%7_g02IRQ6nQ7Z!#l_&1:Q7_Q7]!#is%1:Q7[!s5&!#5x%oQ51Q67!#t>$JeQ67Q7UQ4cQ7XQ1Q!#ua'5O3O3S7`g02KMQ6oQ7XO2O6S7a!s~'`Q7]Q1:eO3S7bQ!#H_1P!y>K!uW$p+01L!ut$!yE1S7c!yHGQ4dQ!#H//H!wg:!s+$7V!w`/d!ws5e!#Gy%7e!y3%fg02LU!#G8%2y!#GV+!sc$2O3!v:$S7gQ6G!|0,!u1%!s2&!#6B6!uv%!xT$6iO4S7hQ6XQ!#5s$O4S7i!#>77!#>:$7O1S7!z&,2S7k!|Z:Q3CQ!#>%'7fO2S7l!#<Q%rQ!#=y$6oO2Q7lO3dS7mQ!#=n&Q6xQ7f!#=i'7n!sp$!#=Q3!ul$O4O2S7o!#=Q&Q6~!sa%7o!sa$pg01FVS7q!x_$:!#7]%!#3R7!s+0]Q6[!#91%XQ6LO4!yV-_!yV3MO2S7r!yY+S7s!#:m%~O2S7t!zH1=Q6j!#<W$!#<q2!#<W,IO2S7u!#;w%vQ!#;Y,wO4S7x!#<ZB!#>N$S7y!#<Z76hQ6U!su%z!y47y!y+&{!#>J:!#Qm8O!zQ$2S7|!#<e'!#>_$S7}!yp'~!#:p$!yI0P!#6},2i2g1tpB012g!~F%f0O5Q7Q!~D5!zd&!z=:!}O43!}O?!s%0!}y;!s2/S!}r480!s3/1!sF52!s953!~M&83!~M$84g01?CS85g01?oS86!~X6!sn$2O3!sA71!sA,4c!s8$0O1S87Q!$,?$87!t5%8O4S89!#39V!~q8!s20HQ!%L[&!uc3:O2S8;!#3y&8<!#3y-!#K/9!#3n+S8=O2S8>!#3qF84O2S8?!#3q17kO2Q8?O3dS8@!#3q/84!#3q'8A!#3q8!vL$O!s~$B!#3q-!sa$8B!sa$CQ!#3l4!{V&!u-1!{V0!{Q%g01HgS8DQ86Q7]Q!$$0'88O3O3S8EQ8;!#C-%8E!#C-27]O2!xJ%!#=K-\!s9&g01JXS8FQ7]!xr$8!#CC$!sF'6S8G!|o%!#>U18=Q6G!sz%!#?o<!wo'36O1S8HO1S8I!wy,JO2S8K!$-f-1:Q8KO2!#>O%8>Q7DO3S8Lg01eg!tA+6S8!$QQ$:Q8LQ8K!#>%%8N!~c3Q!zp'!#5g,!#5%-8<Q6SQ!#4+$S8O!y~&!wT:!#=a6!~i+!#^|=HQ!#328HQ1z!{p7!s$1S8P!s95Q!~v'Q!}g%Rg01g1S8S!#^Z+14O1!~X-P!~X,12Q2{O1S8T!}_@!uN2TO1S8UO1S8VO!ty<WQ4eQ8TQ8!#F:$8XO2S8Y!#3O/!wK&!#;H%!x\$S8ZQ7w!#HP$8OO4S8[!~N:!ti3!w,/3Q!%ZR$!tl=\O2S8]!|x:S8^!#3'0RO2S8_!#3'18>O2Q8_!~-$`!#3'0R!#3'+a!#3'9Y!#3''b!#3'/RO1Q8b!sa$cg01g]S8d!#?p8!vV,LO2S8e!vV0!#Qc,8>Q51Q8T!s2$X!#3&$f!#3j;!t:,!w@&!sRE8^O2Q!#AlSeQ6d!#>8%S!#Al17=!#Al2N!#HD,S8!#?]$!v%/yQ6X!#A_%!#Ay0!#A_-JO2S8h!#@|$8i!#@h,8j!#W8D!#Ch$S8k!#A\8VQ6_O4O4!#3V/!#C;9!#AH8!}L%2S8l!#AH&!#CP'O4S8m!#4?&!wU0Q!#8m4!#5]$f0O5g01W=S8nQ!w\;8gQ8ZQ!ut'!t1'f0!t0ADQ8fQ8]g01hhS8oQ8=Q8\!~H$X!$/h%8\O2O5S8pO4O5Q7Qg01k;S8q!#76'g049cS8rQ8!%L'0!#om$zQ2zfq!#o]%IQ7|!#o=1p,1F!tq$f}f|f{!#p?'!$K\%!#;0%8;O2S8sQ1vp+01M!w%%Q!uI%8^g04;<S8t!#X]%!tV2!t#%!t\'8;Q7r!#qQ-!tnB!tW'!tv+!|G%1vQ4]!tZ$fI!$Ee%8:!$6$$<US8u!$>1%Qf0Q1nQ1=Q1v!$Ds&b!$Df$8vO3S8w!#Vv&g04=YS8x!t,$fIO2Q8sg01j0S8yQ8:Q!$5F$!$4%$5YQ!$3a+!$3E04O3S8zQ3Z!$1|&!$1u+!$|a$!$1`+!$$yU!$1`%o!ue%O2S8{!$$vG8{Q4=g0128Q!$,M'3?O2S8|Q19O3S8}!$$m'!$$a:!#~R&^!tH$Q1}Q8:Q3TO2O2f!$gF$LS8~!#yh3!#yb5O2S90O6g04?6S91!#XI&rO2!w+B!vw&@!vz4!$qZD!$ov,4A!$lIF4K!$iC+1O2S92Q1}f1!$p{$93!$zZ0!$jp$Tp!#f$$!v'%!v$G!t1+!{0$!vt$!s0$!$jT%e!{@/Q!$y}&f0Q1DQ21Q3!{6%v!$]E$!$&>'94!#D#%[S95Q!%4k&!$&O$Q8:Q94!$C-$!w2H!{'v!$0~$!zxJ!$0\$8{!$1V&!$42&2dO1S96O2Q5bO3!$4O$!$0r,!{'B5!|M&97!$$W%8:Q1DQ96!ve,!$$_'!{C+98!xAK!s}221Q2L!wi/!t&+S99e!sW394!sE-:eO7Q8sQ90O6O\Q10Q!#86:{Q2zfr!#6F%JQ8l!#86;~f}f|!#6~'!$\n%Q!#8''N!#66%ORg04@QS9;Q1!$cW4!$^k$0f4!$]y$!tb4+0!#7#$Bp+01A!tq$p!$i{+g04AYS9<!tD,RO3O2!$c?$fzfyfxfwQ2zfv!uG&N!#=}8T!{W%=O2S9>!#9/2!#9V%!$'6$g022FQ8KO1S9?!#=%-U!#=%,!%Gx$VQ1jg04C1S9@!#sp$U!s'$!%L?-!s;/2`!s8'O!$4~&9Ai2h2a!}=%hi2i2a!#>,$ii2j2a!$7c$j!#k12Sf1!%@,$!w+'9A!w/,5!w/=D!w4-!w/'!$ar&!w&/S!w&$!$gE${!w+%Q2zfw!w&&O!w&9U!w&%BO2S9C!w&3!y\&!$/:%!vx1V!vx8Q!vs'V!s'$!vs2!s;+!vs+VO!%NT3p+01Xf6!vJ%!v;$7!v;=Fp!$h1&D!v;+C!v;6U!v;$!%qt$!#A@$zQ2zfy!v;&Q!v;9!%kF%S9D!v83!$3E%!v88X!v8AY!s'$!v82!s;+!v8+YO!%N{+!sf0Z!s'$!sf2!s;+!sf+Z!vv7\f:!%Tw&!sx-\!s'$!sx2]!s'$!sx/]!v&%E!sM0^!s'$O3S9F!sP,^O2S9G!tK3`f>!%RD,+01`!s'$!t1/aO2S9HQ4^!#HP%!xc9Pp+0!$t1$N!xc+M!xc6_!xc$?f>f=p+01Hp+01!tX$!yL%Q2zp+01D!xr&[!xr9a!|/%I!$kY3p!#5[1+01@!x~8b!#_6,10!v43df0O4i2k3ms'pB012kQ4SQ2XQ!&5-'2c!#Vo2!&+w-S9JO4O2S9KQ1;Q2XO1S9Lg026US9MQ!$q0$!xW'c!s'$!$pc$g027_S9NO1f6f2Q7Qg02:>!$q#%9@!$lx$9NO1O3eS9OO9g02;@S9P!wq&!sr/!sN%5g04D2S9Q!tD2d!s'$!$yD2`O!$yD0_O!$yD?^!&+k7!&ObMQ1dQ1h!#JD+!s/+8vO!${G%!&-M'9RO3S9SO3S9T!$xg$S9UO3S9V!$xw&S9Wp+01[f7f3Q7QQ3Weg04EBS9X!v^,L!$WW$Q9!&T-$3eO:!$|J$!v/+9WO4g01dhS9YQ1:Q9?Q8Kg02DlS9ZQ8J!$Zj+5TfQO4!$Z32x!$Z36x!y,%[!$Z3$9\!$Z3ExO1Q9[!#QI%9[!$Z30sO4S9]Q9\!$Z3%!&Od$9^!$Z3/!s;$O2S9_!#E>~!#E>,!#MC/JO2S9`!#EIG9`Q4=Q!#M$PJ!#M$%J!#M$29a!#DcG5SO!%sg&:Q8KQ9?O3S9bQ5!#VY$KQ!%#$4h!#5U<Up!#KT&S!#5U'R!#5U5dO3O2!%p%$p!#U,&Lp!$wt'!#5U%I!#5U%`!#5U8!$dT$9cO2S9d!#5X5!#6S2!#5X$!#Xf0g!#;W,!#T>$Z!#Li%1!s+$!uqc4s!u\N!u<NQ8K!u=A[Q!${e$fp+0!$|0$cf_fgfL!$na%X!$p'+fQ!${K4eO!%-8%!${H@cO2Q!${=&!#md%4_Q9dQ4gO2S9eQ1!$tx&!$qJ4h!$z'0!$qI:!#_Q-!$y>0e!#Ft+f!$-k'9g!#o<29c!$y6&!sB&@Q9c!#3y%!tg9Q!$y+G!tC+!$y#?dO2S9h!#[?$9i!$y#-4v!si,!$xW%Q4wQ9hO1S9j!vX,4y!sN,!$xH<9h!v&'kO!$xH09jO2Q9k!$xH>9i!$xH$Q4{!tN$!$xC-gQ9d!$xC49!$1/$Q4|Q9c!$x>69d!$x>+9lQ4~!wN+!$x9<gQ9l!w?Gk!$x9>gQ9e!skL!#jy$9d!$Bf$9mQ54!z|$!$wt0Q!$wo'gQ9m!$C2,O5S9n!t^0!s5$!$wc$Q58!$Ur1!$wN@g!#4}$oO!$wN-9pQ5=Q!$wA'!#YA$9o!$uV85DQ3yQ!$uA-g!|6$fNO5!$sl%gQ5GO2Q!$u+4if0!#g?%]f0Q5IQ!$tY,h!$tY1iQ!$tI0iO1Q5LO2S9q!$t94Q!$t4$i!sR-!$t4-iO!$t4'Q!$s0'9q!#?D/W!#?D4~!#?D6~!#><$r!#?D%s!#?DE~O1Q9r!#?D&r!#?D0yO4Q9s!#?A$p!%X7%!%V]/!s;+!%V`1nO!$rN0nO!$rN+!$rA@!$q+4!s+%!#?|$f2Q5^O4f!#@5'O4S9t!#b`B!$pdtoO2S9u!$hJ$9v!$pO_Q!$p/=!$ol<!st=!$o6;!$nVh9u!$nV,!$mF,!$m'/S9w!v'+5qO8S9x!$k9J!s+$^!s+$_!s+$`!s+$!%k%$!%5:$cS9yQ!$gW&5{Q5}Q5~Q!$e&,22!$e&/b!$e&T!s+$!$d|<!}j$S9z!$d|'9z!#bA+!$d|&!sj$!$dv'Q62O6Q!$d\99p!$d\%!$'s2j!#BJ9Wp!#ZP&U!#BJ'TQ1_!&Ee%!#T1+!#BT'!#BJ%K!#BJ%b!#7%8h!uO%{O2S9|!#Bj5!~O$Ip!#Bt'!#Bj7i!$,4'6=!$V&$!#|5EZ!#z~+NO2S9}!$Yv,!u^$O2S9~!$TY$:0Q!$a`9p!$a&%:1!#{,$:2!#>B%!$aK-fO2S:3O1S:4!$FA+8Z!#{w8!s}+LO2S:5!s}&6!s>,TO2S:7Q!$`m+p+01WO2S:8!sr<bO2S:9!sr&:!s>%fDO2S:;Q7vO4O4S:<!$`XHp!$B&%:=!su&>!$V%=EO2S:?Q8i!#}y0!s+&!$:O'_!$9g&:@!t3,VO2S:A!tR8Q9|!$^n/p+01OO2S:BQ7;!#~7%:C!$:P;!$5U,:!u{$E!yd8O7S:FQ!$^3&!$-;&K!$^-':GQ6yQ70Q!$\]3i!#@u&|!#@u$:H!$\]-:4Q!$#?$!$\H,!$Vf1!$\>C7;Q:B!ux%:A!zc&I!zc,!yF'fGO2S:J!z2::>Q9~!y_2XO2S:K!xh<cO2S:L!xh&MQ!xJ+S:N!yUD!|q&S:O!yH'S:P!yK6FO2S:QQ:2!yK1:@Q!{H:!#RM&zO2S:R!y04PO2S:S!{N+TO4S:UO4S:V!$\J/8K!$;/$:W!x|'!$\?$j!$\?3:!tp$Xf1Q7GQ:XO1O;Q!$\53:HQ1=Q!$\047JQ!tG+!t9/O!#m@$fQ!$[q':HQ9|!yO+!$??$:H!#M},{!$[l$:YO2S:ZQ9|!sK6!#J:%|O!$[l':ZQ54Q9|!$[l-!sq&O6Q!$[g'7PQ:YQ9{Q4|Q9{!$[_,!$[N0fQ!#Tb4k!#6}8!z_2!$[C+8ZQ!yU':U!}l&!}J1j!#St5!#:X3!t@6!#7^,!#7@'1!#a|&fO2S:[!#78/!#5[&:CO4S:\!tX6i!$?p;!$?X1!$;u43!s;?7TO1S:]!#4C$^!#fP,:_O1!s$AS:`!$?q%:`O2O3S:ag01U2S:bg02F6S:c!$KN5!s~$!$Ki+1^!sA-^O!$@7-1pO1S:dQ1RQ68O1S:eQ4eQ:dQ:!$XO$:fO4S:!$X+&!vT&3w!$jr$b?S:h!zJ$_Q1_O3S:i!#783!v@7!'+0':jO1S:k!s2%!$K|'S:mO2S:n!sr98HO1S:o!sS,pO2S:qn010!s#$20000S:r!#8E9!$?j/:aO2S:s!$?j1:EO2Q:!#8U$t!$?j/:a!$?j':u!$?j8:!$Xb':v!$?j-!sa$:v!sa$wQ!$96=!|^8!{D2gO2S:x!{D1NO4S:y!|v'S:z!#`,4j!$9m5!x:$Q!x5'g01]WS:{O3!#67%:EQ51Q:d!s2$fO3!s?/7DO3!w=-101S:|Q:rg01XkS:}Q:iQ:DQ:mQ:pQ6G!yl$f!#P'%:mO2!s1'pO2O9S:~O4!$Lt+4_Q:{Q4bQ4c!$SS&s!$SK%1s!zX$;0O2S;1!$M57sO2S;2!#]\';!#_4&1_!sS+Q4_f0Q!sf$!sP,!#^'21^!sH$O2Q;3!$4M%;2O2S;4!#7'21_O2S;5!sU&S;6Q4~!se+!$et&;6!t:$!$et&4_Q1_!tQ,eQ:{g01^<S;7O6Q!$QB$:{!$QB+;0O3O3S;8Q8F!v<$c!s9%6S;9!t0'8Q;2!$Nl%;:!#6E2kQ!y+%Q:n!y,8!$ZQE3!#5h3!s%5r!}N$;!%-/%S;<O!#5'2;=!s95>!#5>%;>!xM%?Q85Q!$Yw'7Y!#4q+!sd$!#548!t:$2O3Q;0O4S;@!#JM/!|+%!|t0!#@15!xP&A!#@2,:TO4O4S;B!#EJ9!#4i,;CO2S;D!}+:!#4'/;?O2S;E!#4'2nO2Q;EO3dS;F!#4'/;?!#4'';G!#4'8!ug$O4O2S;H!#4'-!sa$;H!sa$I!$JtS7vQ:S!#Ef%8!$Jt1:>!#4J2hO2S;J!#Lz;:OQ:A!#En1YO2S;!#En<dO2S;!#En%;MQ!#Dm'O4S;N!#EnA!#Go%S;!#En+;!xc2yQ:6!#Ed4!t]9!#RG8j!$+l$!#Es3QO2S;Q!#Gl&;!v-$!yY$!y71k!#7=3g!~#%!$eP9kQ!zH&!y~:!#@LK!~745BO1S;!$e13!s$3S;T!}c'T!}c%UQ:bQ!#?q'!%8f-!st$!}c,!}~+7Y!s`%VQ4dQ:d!s?&!s/$!s?%WO4S;X!}w&!ug&!#:K-:xQ;!sO$Y!#?Z9HQ:kO1S;ZO1S;!'Q7'S;\O2S;]!s[73Q!sS%!#C%'S;_O2S;`!#?C1;a!~>HUO2S;b!~>2;DO2Q;b!}A$c!~>1U!~>,d!~>:X!~>+e!~>0UO1Q;e!sa$f!#?C8!|85!{n2;A!{n-!zj,!#?$0k!#?$;;Y!#>W%;D!#>p+;W!#:P$g!sB,7DO3S;h!#>v0Q;aQ:}Q;YQ;CQ;\Q;_!#>n%;W!#>c%!w|%i!s4'!w]$jO9!#>q$;YQ3wQ3CQ3wf0O2S;k!vt&!y@%;J!y@$f0O3!t{$!sA-!#4d'j!#<s%!sK$!#La1o!#5yD!#Zb-SO2S;l!~i2ZO2S;m!$tw2!#4T'!#6]$S;n!#6L2kO2S;o!#\HD;Q!sh&pQ;K!#6]1!vY$q!#4~7p!#D{%;r!t~-fIO2Q:OO!%=WKp+01RO2S;s!tS&t!#[}7;AQ;O!#6h3!sh+[O2S;u!t/8!#6u8mO1O2S;v!#6x+:7Q:>O!%;B-!z[$f1Q;]Q!}}3!{>/n!#Q:-i2l2K!$O8$lf1!yF9i!yF&S;wQ3xO!#DL$!&?3$Q!#pS$1s!#DI%!#?6$xO3S;ydS;zQ;y!#|#%;x!sO$!%;P%blS;{!#D}&!t6'l!#D}$|!{>%}!t:$!#S&$f1Q1s!#y7$!to$!sb+!yE$!#G%$~!tj%5H!t<$|!t<+Q;{f0!sJ%<0!sz/0!tB$g01O[S<1!s3'PmS<2!s3$!#sO/[!#sO3p!&1s%!#sR2!s>&O1S<3!#sU$<4!#sUD!st'<!v|'<3!#sX0}O4Q<4!#sX+DO!#sX5!s;$!#sX+!$V?m!$4;]!%`-'<5!&F$D!$43,S<6O7!#obBS<7Q!$W`'!%Z]$1!$4>%!$WS-S<8!x^$23!~d&!#o>9!$ZX7O2S<9!z:-!y4%!yh%:!z4%!#w+%|!z1,1!{+$<;!sF&!&F9$f1O3S<<!%ZX%<!yc%@!&aZ$S<>!sd,2f1O2S<?!sd$S<@!&F5%<!yW%@f3f2O3S<!&3+%g02GJ!t@%f1n20!~Y'1!~Z$000i2m1m!vO$!s+%]S<B!u&&<!&40$m!s+$]S<C!{~%n!&D`%S<D!tA%!s;'O3S<Eg01[QS<F!#94123!#94D;nQ:8!#9#1^O2S<G!#f|$<H!#9&67!#6k$<I!#9&2oO2S<J!#9&D9~!sh&K!tE,]O2S<LQ6WO4S<M!s>,`O2S<N!#8L;kO2S<O!su&P!#9=%MO2Q;t!#9=G:A!sb&Q!#Hu'<R!#932!sT+!#<L%S<S!#9D<_O2S<T!u#8!#9D721!#I;0:KQ;pO4O4S<UO4S<V!#I1&!$u6-22!#cB/!$#d+!%rG14!s+$5Q43O3S<WQ4:!%rB%S<X!sS&<XQ!%rN,!#4?NH!#~iZ!%jt83O6S<YQ4J!$#j,!sQ:4O6S<ZO8S<[!#|~G!#|r%S<\!vI-!}r$0!&QB$1|f!&QW,1!&QW14MO2S<]O2f!'6X%S<^!%f`3!%fT%S<_f0Q4LQ!$e0,2!&Sd$!s0$!$e0%!s2$f1f`O5!#5T$!#5\%l!#|X$!s2-!s8+012l!#4C&wQ6@O3Q!#=j9Q;}!sF$!#=F9~!sc%!#=34<0!s]/!#=%$Q!#6l,<:!s`%!#6_1<;!s=&xQ<<!'}4'<`!s7$>O!#@W&<?!sM$S<a!#6?&a!sH$A!sY'g01cI!#68>!#In$!s+$ES<b!#63&!%jh$D!s+$ES<cQ<D!t#$EO1!#`c<{!#`c&{O2O3S<dO2S<e!#`c7{O2S<!$?A+<g!#`c:!sf$!sP,!#`c5<e!~G$<g!#`c%<fO!%10,;5!sG&S<h!#`U%!s6$!#`U&<h!t+$!#`U0!tC+eQ:{Q!#`P9<dO!~`$i!#`P+!s9$!t$+iQ<f!#`M$!#UK124!#6=<!s+$;pQ:K!#4i$<T!#9,%j!#9,+!#82&!#8t'20O2S<k!#8t;<QQ<G!#8V%l!#6U+aO2S<m!#6U7!zf$O2S<n!#7D%o!#8V%NO2Q!#7Q$O4S<p!#8YB!#;P$S<q!#8Y+r!#8Y2<I!#8H3!#:<9!#8;82!#8;0;K!#:G%S<sO4S<t!#8;&`!#8;-3!#dVq!%3c,S<uO!#Y[2<v!s95w!#Yn%<w!|=%x!#dS;!sd$!#dS8!t:$2O3Q<dO4S<y!#dS/!wf5!wD2!vt%<fO2S<z!wO-<s!v_%{!#dS9!#YL,<|O2S<}!vz8!#Y;1<xO2S<~!#Y;2`O2Q<~O3d!#Y8/<x!#Y8&!#Y58!ua$O4O2S=0!#Y5-!s^$=0O3d!#dJS;tQ;!},'N!},%=1!},-Q!},31O2S=2!},=q!}u$WO4S=3Q:!%K#<mO2S=4!|9%=5!|x&OO2!wX&O4S=6!|xC!u/%S=7!|x+=8!#dJ2<K!|x5!~^9!|x93O!uh$9!|{-m!~l&S=:O!#TV&!x|14!#d@5<iQ<f!#d@824Q!z5&!yk:!#d@BH!}g1!#dR4!#ds9!%<Y0S=!%vb,S=!#o]3!s$3S==!~,&==!~,$=>Q:bg01aMS=?!#dz5=<!#dz81RQ=;!sA,!#}e$!t|5!s/&UO1S=@!t[5A!#eW%=A!t[%BO4S=C!~{&!v~&!#~8&`3S=D!#Xb%<kQ<fO3O1S=E!#e+813Q2<O1S=FO1S=!'zm'S=HO2S=IQ;]!#e71=J!~zG=>O2S=K!~z2<}O2Q=K!~z3=>!~zA!u`$!~z%L!~z/!s^$=LO3d!#e-8!|t5!|R2<z!|R-!{X,!#e-/!{W6!#e-&=E!#dj%<}!#e-+=B!#|x,<}!#|x5Q=JQ:}Q=EQ<|Q=HQ;\!#e$%=B!#YC%!wC%MQ;i!#du&=EQ3wQ!#dk'!xO+=!#@g$O1!#dp0!sF+!#52'3O!sP0!#Rg18!#6LD<KQ;q!#N>%L!#d[:!#6n%S=N!#6Z2!x+$O!#d[Em!sh&PQ:9!#d[1eO2S=Q!#577!#Al%!sb&R!#6r%RO2Q<qO!#RDF;!%[W%=S!#dN7<zQ=7!#6l3;L!t[8!#6l86!#6l$TO2S=U!#6o&<LQ<QO!#dD6!}26!zT/7!#R</!#d>0!xl52!xl+S=V!#dC/{!#dC+!#c'&<fO2S=WO3S=XdS=YQ=X!#MW%=W!#Lx+=DQ!#dA325O2S=ZO2S=[f0O2O1S=\!#dF1{!#M~,!sj/!y3$1{!s[%]!#dK-=[!tD2f0!sO+^!#dP225Q<1!s-&2!s-%!#dF-d!#dF7L!#dF9L!#5a$_!#dF$=`!#dFHLO1Q=_!~%'_!#dF/p+01GO4S=aQ=`!#dL+M!t7%b!#dO2!s>&cO2S=d!#dU5<7Q!#a`&<!{i&!#a`Q=e!wT1!vQ%!v}'f!v}$g01`QS=g!sN36!#O_$=hO1S=i!#ap'!#bS&27!sF&j!#S:%1!'$Y%3wQ=h!#RH$=!#5$,=jO1S=l!x@&!#RM%`lS=mQ=hO1f0O4Q=kQ<bQ<c!uj%8Q1{f1O3S=n!'#O'!s>'O3S=oO1!$lK$!v<%;p+029fuf}fb!$lK32<!$lK42;!}j%p!$lNC29!$lN7!~g8<!s{%qO2S=r!$ln$=sQ1!$ln;2>!$lna2;O!$ln&=t!#TS'=u!#T+2=q!$ln&!sB&@Q=q!{T&!tg9!$lnH!tC+!$ln>2:O2S=v!$ln$=w!$ln1!si+!$ln,=vO1S=!&fB-y!sN,!$ln<=v!v&'yO!$ln0=xO2Q=y!$ln>=w!$ln+=v!$ln/2=Q=r!$ln4=q!$ln'=q!$ln6=r!$ln+=zQ4~!wN+!$ln;2=Q=z!w?Gy!$ln=2=Q=s!skL!#@^$=r!$Rw$={Q54Q=r!$ln;2=Q={!$ln0=|!t^0!s5$!$lnW2=!|O%}O!$ln-=~!$ln5=}!$lnI2=!|6$fd!$ln&2=!$ln92?!$ln<2>!$ln02?!$ln02?!$ln&>0!$ln:2?!sR-!$ln,2?O!$ln5>0!#:}/m!#:}7U!#:}9!'S7$>1!#:}$>2!#:}HUO1Q>!ti'>1!#:}3PO4S>3Q>2!#:}+V!t7%4!#:}2!s>&5O2S>6!$m--2!'Dh12!'Dh-5[Q3ZQ!$fYBH!$fY/x!$fYr!wU%S>7!$fY'>7!yz'O2S>8!$f\U!{%$!$f\5!#F8>!#EU0<!$<9%>9Q!$<D%Q<O!#XI$>:!#H~5<!#H<%>;!#H~2<O2S>!s'$=!$>+::!#Hh+jO2S>>!#H}$=4!#G;7p+028!#Hp&>?!#Hp%ZO!&GT,<!&Fi%>@O4O4S>AO4S>B!#I/8:M!#Hv:!su,N!su&C!su%D!#Xx0n!tu8!#3x8>!xC%EO2S>F!#I2&!#KQ+IQ<G!t:&GO4S>H!#IF,=I!#I,-?!#XED!s%'6:O1S>I!#Uc3>J!#W@%>JO2O3S>KQ6>Q6?Q!&O2$!$V,1!sg$!sM$LQ!&N\&>M!#b5/!w%/!vC/!s+&!$fl&!$j8,!y4%NO1S>OO!$g%$Q<nQ!un01!#Vl1HQ!#V\+O2S>P!v58O7S>Q!#VH/>KO2S>R!#VH1=IO2Q>RO3dS>S!#VK/>K!$<Y'>T!#VN8!uv$O4O2S>U!#VN-!sa$>U!sa$V!$gD32?!#;K%>F!#;K$>W!$gD->OQ!$gD@>L!$gDC>G!yk$!}m$n!}m&X!$H_,:!}\3=O2O2S>Y!}Y;M!~]$!#SK/nO2S>Z!{b8p!#FF$S>!%l&%>\!}\&[O2Q!|T']O4S>^!}K9;!}K<>;!sd%_!}:0!#319!yR&>7O!$HF4fO2S>`Q>@O4S>a!z-%S>b!$g8/=I!$?q$>c!yz'O5p+02@!$g83>QO2S>d!$g8$>d!$g88>W!$g85>LQ7JQ!tG+!t9/!$g84>WQ>F!$g81>W!#D7+>E!$g8$>eO2S>fQ>F!sK6!#D\$>FO2S>g!$g;&>fQ54Q>F!$g;-!st&!$g;1>eQ>EQ4|Q>E!$g;:2<Q!$g;32A!#3/,!xe-!x8/!s+&gQ7S!$rm$>hQ=4Q!we'!v?%!~N0@!#Wd0!$g>5!t7,!#4LB>=!#4/1S>i!tC8?!#s&J!s;1!$X;$S>!&/U%S>!+T~4>l!#79&l!#6j$m!#rZ/!t7%27O1S>nO1S>o!#7F,k!#g^/!&_7'1RQ1q!#7a&p!#}%&!&$%+!s4,!sI%qO4S>r!$|1;!#><7!#;70!yN$!%cE+S>s!}3'!#>A/>A!#_2$!w'+!#872!#8:$FO1S>t!#8?-u!#8?9!#8<0mO2S>v!#8<1>PO2Q>vO3dS>w!#8<0m!#8<+x!#8<9r!#8<'y!#8</mO1Q>y!sa$z!#scG!#72-!vc,y!#6'%{Q!#7-/>]!#bR-!|=8>Y!zx%!|:+S>|!zx'u!|=;!%zT'DQ86Q>F!$$P+>qO3S>}O3S>~Q>s!#3I&!+UV,>g!xP/Q>sQ8F!#3C%>q!#3C+!sI+6!#r0$!#N]D!+eJ82Q!|40?0O2S?1O2S?2Q2MO4S?3!#Nr/2]Q3<Q?1Q2M!tS$6O1S?4fm!#K2%?4O2S?5Q3y!#Lb/kO4S?6!#Le5S!#Le9S!t\%7!#Le$?8!#LeHSO1Q?7!tY'7!#Le3NO4S?9Q?8!#Le+!'|^$?:!#Le2!s>&;O2S?<!$F;T!%6Z\kQ3tO3S?=!&{T0o!uI$0O2O3S?>!%qjM?>!sc'!wa$?!'u#-?=Q3pO3S?@!%SkC!{8$!'d[&3>Q1Df0!'s%$?A!s3%!yQ%B!#N&'?B!tA$!s1$A!'xC$?CO!$G'$12Jf0Q1FO1S?D!#O[$S?E!#O^3!#d?6!#N]@!zl$O3O3S?F!#:L2A!#35K!#@o-8O2S?G!#6e'!#3E6>|O4S?H!~s?!#|0?!}H11HQ!#K55!s>5!#|&'S?!#KG,S?!,6A1!s$5S?K!#;Q%?K!yf%Lg04FMS?Mg02R!#Kh&3G!#;,+!s{$!#;H+!#;c-?I!sA,4!%d/1!,4=+?N!#;W%?N!tA%OO4S?P!#;R%!vZ&!#KU4!#:</?Q!vy'g04G9S?R!w%%4ZQ1D!%`S&!&zz$?SO1S?Tg033`S?UQ?GO1O3S?!%or,S?W!#:t/?LO2S?X!#:t2uO2Q?XO3dS?Y!#:t/?L!#:t'?Z!#:t8!uV$O!},$[!#:t-!sa$?[!sa$\g04H=S?]!#L71@!&e+&2!#93+?O!{@%^Q2Mg04INS?_Q2M!#EL%?!&EC$?VQ1>!#LR5!{b5!{n0@Q>`!#S9%4!#y0:!#?r1!#T-1@!w@%`!#@//?a!#J</!#M++>!sE%b!#M+9;MQ<n!#M+1oO2S?c!tc8p!#hj%?!&<+$S?e!#M+%\O2!#LF%!#yTC!#O<&!#M49::O!#yQ/!s+&gQ?b!#>`$!#No9!vN&?`!#M?+;r!#Nh%!#HH'!#Qk%u!#M&$?!&:m'O5f0!#M#3?WO2S?gg04JKS?h!#fK%@!%k~12<!%k~02;!%k~?2:O2O1Q!%jW,?iQ2NQ1`Q?^Q?GfKQ3!&t7$NO1!uP$NQ1`O2S?jO2S?k!sD$?Q2MO2S?lg02YU!s_$1Q?S!#@t%?^!yR,31Q1G!#>|%mO2S?nO2S?oQ?2!sS6!{F%3!yG$pQ?m!{N%oQ54Q32Q4c!|#$Q4~Q31!sD%!#Ml0?n!#A4&DQ30!sf&S?qQ9Y!}\$qQ?ng01eDS?rQ1F!sJ&3O4O6O6S?sg04K\Q1FQ?0Q1KQ2N!#?G&0O2O5O5S?tO<Q7GQ?g!&ny$4LcS?u!#:;/9!vd%!#QX%!#5F%!xV/O1!#QA+?^Q?2Q2MQ?sf0O6S?vQ7QO7g04N4S?w!x_/?ifKO5!%ix+1LO2S?x!#<q%!%o?'?!&Ip$2!$\u%g04O?S?y!sp&A!#6A+3GO2S?zO1S?{Q1PQ?aO1S?|fzQ7Qg04PPS?}!s\+!z/2=!z/2<!z/A;!z/4~!z/%g04Q^S@0Q?|O1fLQ?kQ1t!z9'g04RaS@1Q!sT$O2Q?jO3e!z<&@0Q1`O1O2S@2O:O7!%zN$Q!#8w$AQ?{g04SfS@3!t%$!,B#$4TjS@4!uJ&B!uJ3>!uJ2=!uJ8><!u@1@5!|I&!'ou,!#6,2A!wV$!#6&,O1S@6fM!ue1Q@1Q!st$!u`+@2Q7QO;!%tN$!uQ&BQ?TQ@3Q@6!+C+$Lg04V5S@7!sb%Q@6!+9a$!#nh%!&9h%@3!tn?B!tn5!s-$1S@8!$,f'@8Q?4!+5`$!#Ib'p!#oF7X!#I_9XO1O1S@9!#I_$@:!#I_HXO1Q@9!uG&@9!#I_3SO4Q@:!#I\+YO!$hh5!,M3$@;!%]E,!v8HG!v83S@!$?R$2S@=!t5/@=O1S@>!%^'3Q1!$ipV!$ie]!#Jd01!#C|$@!+30&Q<YO7S@@!$]^+!syK@?!&E[&GO2S@AO3S@B!#Ji&!$]$H!v+&!#4n'Df0!to$S@CO!$h@$@D!sB+!+>z$!sE%E!tC&FO!+>}4_f0!#5X+1RQ:]!#5S'Q1Ff;O3S@!ta%LS@!td%T!s+$!+/AB!tW%?zO2S@I!{\0q!{\8Y!{\1@;!{M&J!{MIYO1!sZ$!{M%;!{M4TO4Q@J!{M,Z!{M7Z!#8I&!{JOH!~\9S@K!{G0KO1S@L!%fL<!{Pp<Y!s@<Z!%d~T<6Q5f!%c&'@M!{dI!{^&BQ??O3S@NQ3l!&$1,!$e[M!s+$!%cO%S@O!vS4|f1!$ee&f3!$dt$f0!{$$f!+dk'S@P!{M&@F!#U5$@QQ!+Q</!$el1!s+$!'MB%S@Rf0!#|$'!xk%O!'OX/!y#&!'bj$!%cW+kO2Q3!'em$@S!#}k+1Ff|O6!|c%!|`RDQ?z!u6&T!'Nm$@U!#B{%!#C?'1K!~N$O2!sR$r!s<$!s9$3O4S@Vg025TS@W!|w&?zQ?1O3S@XO1S@YQ9KQ9LQ4^!#Ey$Q1?g025:S@Z!tN,!+X2%2Q2c!#Wi$9J!~G&[!$+y&S@\!~R0t!~R8\!#;09\!#9e$]!~a&^!~aI\O1Q@]!~a']!~a4WO4S@_Q@^!~d,!%Q_$@`!~g3!s>&aO2S@b!~mQK!~m7S@cO2S@d!~p0dO1!~m:!u`$!$qR43Q!'e7,!$q8&S@e!%rX+a!#36ZZ!#_nXnQ3l!+TW&kQ!+Vg$!#_U%!suW!'\,$|O2Q!'et-Q5e!#4%&f!+Wb+24VS@g!#4x8f!t6G9JO2S@hQ3lQ!#<x+7!%p|M!#4M/S@i!x,4!$s%%3>!+Tt$0!+UR/Q5|f1O2f3!#4O&jQ@Zf5!|]&@FO!+UC7!#4Q4S@k!#=Y$@T!}F$S@lQ1|Q5{Q@SO2S@mQ60!'Xi$!&1~$@!#4$V!{^$?UQ@<O!+/+$W;S@n!s5%6Q!~z/@>!~v'@[O2S@oeQ@WQ@oO1S@peQ@pg04XAS@q!sS$LQ1Fg028aS@rQ4SQ!#P9%S@!&nZ$@Q3!s4$tQ1w!x;%!s-'9KO5S@uf4f3g029cS@vQ@X!$w7'!t['LO2S@wQ3!|6$x!w?$W!s+&!u'%@w!t{/yO2S@zO2S@{O2f2Q@vQ@xQ@{Q7LQ1@Q@T!s~$1!#7#%|!#6q+?0!s:$O2S@}!#SW&!s%%Df!sA%!#oM$S@~!#6o$f2O6!#7^%@}Q@|!#7N%!sn%3O4SA0O6SA1Q@v!t{$zQ7Q!s2'yQ7Qf0!#Xc&g04YLSA2!se$zQ@wQ@uO4eO7g04ZMSA3!w/+!s?$g04[RSA!#O+&J!sD$!#5#?I!#5#7A5!sx%!+mX$f0fzQ3y!#N&1JQ?{QA5O3!+p1'!tF+K!tFEJ!tF96!tF'nQ2tf1f|!tF5K!tF$6O3!+oU'!tF+L!tF$c!sj'cQ2sf2p+01B!sm5LQ?{Q@cO3!+s0&g04\`SA7!sr&MQ2Ip+01`!uBEL!uB1SA8!uE'9Q?4!+@Q$p+01!#;{0y!#;{7a!#;{9!,Xq$A:!#;{$A;!#;{HaO1QA:!#;{%A:!#;{3\O4SA<QA;!#;{+b!t7%=!#;{2!s>&>O2SA?!#;{PP!v4%@!#Gm5AA!#;{-AA!#;{2!|w'!&Gu2a!'xo_3nQ4CQ@A!%:'&AB!#Fs'!#9k9!&+;N!#9w$2HO2O3SAC!'q7$AD!#:%/!swA!#Gu$AC!#:VQSAE!vN't!%-6$!yC%F!#7j+1Df1!ti$SAGf2O2SAHQ@F!#Cn$@QQAG!#:78SAIf0!xz,h!xz%JQ1Ff6O3!#9hS!t]+2I!s{,`!#N]%?!&+o%@T!,WJ$AKO2eO<!}s0M!~b$9O3!}['O4Q!}p+N!,Or$!}nE!'iT$AL!}q/MO2SAN!uV%OQ?4!+KI$!uk$!}t0z!}t8b!}t1A>!wH&P!}eIbO1!sZ$!}e%>!}e4]O4SAQQAP!}e,!+,f$AR!}e3!s>&SO2SAT!}eQQ!#7A8UO2SAV!}e0V!}e8!#RE<!|kmB!|k%WQ4DO3SAX!|kUWO!#~$L!|M/0!tK$SAY!$`~$AZQ1DQ@C!#Y{$A[!#~4'A[!#~4$AYO!#~%'Q!#}z'A\!|=XC!yM$e!s%~!s%~!s%[2!}E$!s$3SA]O1SA^O1SA!%ytC!s$~!s$32SA`!#4r/CO2O2SAa!#4r2NQ?{QAOO3!,]Q'@VQ@YQ!#Gc$!#hkIO!t@%b!#e\/A!~[$O2O1SAdQ1FQ@rQ@sQ!#H751w!&dn$AeO5SAff;f:Q!#H:7AdO2SAg!#H:$Ah!#H:/3WO2SAiO2SAjO2f0Q@vQAhQAj!#H#+@|Q!#Ga-!#GN'0O6Q!#G2$k!#F~%Ai!#G2+3WQ7QQ7QO4SAlO4SAmO4O4Q!#G4'AgQAfO4eO7Q!#G/$!ud%AfO4Q@v!u9,2]Q2]O3SAn!uM-F!#IV&^O2SAoO3SApQ!u<%qO2Q3W!u=$nQAq!#mE&]O2!s:$pQAi!#IT%AoQ1FQ4|Q1FO1O4QAl!tp$7QO4g04^!tw$2^Q1Mg04_4SArg04`7!#Ll%2\O!&'u$!+?=$!wc3O4Q1jQArO!w9$sO3SAteSAuQAtg04a:SAv!,E2%p+02R!uv$U!uv%QAsf1!''J%Q3yO<!,E^+!z;&R!z;$UO3O3g04bDSAwQ1C!ss'SQ?{!z7BR!#Fr2x!#8v&yp+01QO6!,Bz+!tB&!s|$Ay!tB&cMSAz!#=H%T!,Kp&!#=JDS!t<%{!tI/|!tI'}Q?4!+av$p+01ZO;!,Lx$!tN&T!tN$}O3!,M-,!tQ+U!,RA$!tOE!&}9$A~!tO-B0O2SB!~]$SB2Q?4!+cL$p+01_!tR2UQ?{QB2O3!,SX'!s>%V!w8EU!w82B3O2SB4!~I$3Q1!#>u$>f!tZ$5!{L$>f0!t,&W!t,EV!s{%!'+`/SB7!t,%!$rE-32!%Fx/6G!$4?%6GO2O3SB8O2SB9O2SB!&~5$!#wi$>O1SB;Q3wQB;g04dZSB<Q1Cf2!$rM-SB!'Bz$>Q?R!s@$?_!sC'!$o6%!$n`-!u@$!u1%2SB>O!#TQ$B?!&oA$w!tB&@!%,f/0!t--!$5F/A_!uv%AO1SBBg04eZSBCQB!sj$DO3SBEO2SBF!$sX'BG!$sX231QB9!tR%HQBGQ!$%{'6GO3SBI!#6O+!$Do/HQ2SO1SBJO1SBK!y[%LO2SBM!s{&6GO2SBNO3SBO!$~d%B!+fi$tQ!vq'Q!vl%3!$tR/SBP!ue,!sA$!vnIWO2SBQO4SBR!uE%S!vq$!vi=3QBBQBCQBQO1SBTO3SBUO2SBV!$ua/WQBDQ4W!u,8!vc%BMO2SB!$\X'!$4b%!t1'Wf0!tV8SBXQBVO3i2n1l!t>$nQ4^Q3wQ3xQ!%2D$!t>'f!u'1WQ!t{%Y!uT7!u4+Zg04fYSBZ!u3$!yR&BBO2SB[!s3&!vP$\QBD!s%$Z!|8$WQ1>!%Qr%B]!sN$O1!s,'BBQB!%rp$:QB]!sL'^!sE&O2SB_Q!&uv$BWQ!zM$g6SB`QBAQB!+Qe,5Tp+01FO4SBa!#KT5m!#VJ9m!y{%b!#Kc$Bc!#KcHmO1QBb!#;S%Bb!#Kc3hO4SBdQBc!#Kc+n!t7%e!#Kc2!s>&fO2SBg!$J2T!#tFE?!';`,ZO1SBh!#4K$iQ4C!#Jk2BL!sB%j!#J]'!$I0C!~#'@CQBhO2SBk!#J9$!}o%lO3!#If2Bm!s/$!$HbB3O4O8Q3C!|;%O2O8!#7o$QBE!z$'Q!#4<$n!%2P%>QBUQ1>!{K&!{C$!#8Q$o!{P,4!}U&!~?+XO2SBp!$1o$!%#Q'3C!}G$VO2QBYf0!#go%e!t$/QBnO2QBFO3e!}p&!t`$!#3w,qg04h@SBr!sC%!$2c1U!$2c1T!$5/@SO2O1SBs!sA2!#:[5X!|C%t!#:[0uO1Q9U!$3S&O3SBvQA_Q1c!#5['BWfF!$<}5cO2SBwO2SBx!#:^&!$3I%!sh$O2QBw!$6'+!uu'2SBy!}6&!t-'@0Q1cO1SBzO3eSB{!~3'!~]$B`QBM!~1$!}s$!|J%BeQ!{ysBjQ4CQBi!{ERBlQBk!{06|!{0L<O6QB?g04iQSB}QB>O1O6QBN!ys/!x?'?p!#<''~!$?h%B9O2SC!%;G%!#9$11QB~!z6-C1!{T,!sA$!#;/HUO2SC2!#>w%C3!#;+A!#7]$CQC2!|H%SC4!%'h%!tk5:!tk/5!sj0:Q!t8;!sv%!$Ku4B!'kB$C6!$C/+B8O3SC7!v:'g04j\SC8!tL%C!+0J'QC3O5SC9Q!ty/!s5$QB;!%,c@!~60C:!$]R5BM!w&,!},%p+01H!%,F%!{;f!#y[U!$[4$!#7q,!#8zDBj!&k@'!$Z]U?AQBl!#[;'Bl!#40+Q!$ZC-!|N,C;!|NH!$Z<@!wV$!y'%<!$Z<2[!$NZ<!s+$!%#u&p+02?O2SC=!$s|02FO2SC>!$w8$C?!$QuSYO1O2SC!+cY-CAO2SCB!$Qx0BQO2SCC!%LRB!te+=O2SCD!$QM$CE!s>,EO2SCF!%\Y$CG!s>,HO2SCH!su<S!%&}&CIQ6dQ?e!$R:G!se+>O2SC!+>G%CK!%\f'CL!%'$;!sa+;O2SCM!sa&N!$Rk9CC!$sd$CO!s_,GO2SCP!wT?C@O!$y<32@O2SCQQ>\O4SC!w3$O4SCS!$MP$!$[Q'f3!$_IP!%'L6!#L@+{O1O1SC!$f{$CUO1SC!'r+;!s$%SCW!$_3%C!'r2$CXQ?MQ6?!$_+5CUO1!$_+,!%+1'2y!s<$B8O4SC!'rl&!u`&!zm&!$_<,!-^i,CZO2SC[!v&'QB!'Rd,SC\Q!$]v-CXO2SC]O!$]v0?QO2QC]O3dSC^!$]v/CX!$]v'C_Q!$]v7C!'qf'C`O!$]v,!sa$C`!sa$aQ!$]q/f3!#85-BS!#D5%!$]ES\QC!$ZM%CP!$]EXZ!~A%!#ba,SCcO2SCd!~N2pO2SCe!~N:CKQC>!$]>02IO2SCf!t\8p+02T!}x+gQ7>Q!|Y%!}xD!#5E%SCh!%5jC!t8+<O2SCi!s^&j!}h;e!$]U$!#3z9!}X'b!}X6AO2SCk!#42'O4SCl!$]e,?Q!$]e$Cm!$]e?C\O2SCn!%'f$CnO1O;Q!$Y41<QC6QBR!$Y4%!|$&!s}/!$Y4-C6!#>C,!$\<%C!%H`&BNO2SCoQBW!s@3!#CS$!+'8%CoQC7!#CV%!+&0$!$\@/BN!#X]&D!#Xw%2O2SCp!#e5%CpQBNQBI!$\0$f0O6SCqQ7QO7!#VO%1!%M+0W!%Pf%Q4W!%'`2\!~i$!vt%!~G-!#M4%f0O3SCr!%'/3nQ?w!#WG%!#L80V!#L81U!#L8@TO2O1SC!#L8,CB!#Kc2CtfG!$\p$!$\e4C!$l,$!$\e&Q?yQ1Cf4!#]X+BhO2SCuO1SCv!,HJ-2XO2SCwO1SCxfIQ7QQ?}!sa%!uG2W!uG2V!uG8C!u=$y!s7-d!u=4z!#Mz%@0QCxO1fHQ!#M\3!sJ$!#M\1BzO2SC{!$\\/f4QCvQ@3!so$O3O2Q@4Q1Cf5!u43X!u42W!u48B!$\s,!#PZ<[!#e>1C|O2SC}!u^4~!#PZ&!w4-YO2SD0O1SD1fI!un6~!un/C{!$\o0f5QBBQ@3QD1!$\l%Q@7!sZ%QD1!$\g:!tL-ZO2SD!$\M+D3O!$\M&D!+t`+3!#\,2K!$$X622!#\&82!#k0$D4!#\&$D5!#\&G!st$D!u5'D4!#\&3mO4SD6QD5!#\&'23!t7%7!#\&1!s>'8O2SD9!$$g6!v/-_!$3-'D:!$$G-D:O1SD;O!$\>h!$[7P!#T6'!$ZvO!$ZZ-@E!~M%D<!$QW6Q!$Z/'D=!s/$!$Z/NCuO2SD>!y93L!y983!y91D8!y&&?!y&I3O1!sZ$!y&%8!y&4nO4SD@QD?!y&,4!xj%A!y&34!xT'B!y#B`!y#,C!y#0CO1SDD!$Yvr!$X[PBi!'@I$DE!$X[hDF!u83!$X5'D<!#57,DG!$X:LDHf0Q!$WT0p+01W!$WW[Cu!tX/I!$W\$DJ!$W\5Bh!#?8$u!$W\+BhO3O4SDKQ!$WW'CuQBMO3SDLO1SDM!$WW%!{62O!{686!#5I9!/=i$DN!{E&O!{EI6O1QD!$u8&DN!{E321O4SDPQDO!{E,7!t7%Q!{E3!s>&RO2SDS!{HBc!#{R%D!vf$U!{K0!#y8$!$VQ=!$V'O!$Su+Q!$SpY!$Se$!#5g+!$Se\DV!uA4!$S7/D<O!$S7JDW!$S7$DI!$S7$DXQ!$S+3Z!{UV!$7''CuQD;!$^]0!#6u$YO2SDZeQ@WQDZO1SD[eQD[Q@q!sY$D!$1?%4SQ!#nr%SD!%Q%$!,}m$HQ1HQ!-~f&SD]O2SD^!$Rx8D_f4f3Q@vQDL!$1_/!t6$O2SD`!}0&!sm%aO3SDb!$R~5D`!u<%!u1%!vL$dO2SDe!$R~&DbQDe!$1}%DIQ1DQBM!~N/f!~@,BL!#l'/Dg!$S04!s_-h!xg$gSDi!~P%!$S8,DgQDf!#3&%!s{-3O4SDjO6SD!$31&Dd!$31+Dc!$S=/!$3&%CuQD`QD_!$3&'!wO+D_!$PF&f=QCu!}<3a!}<'l!sS%!$Rf'I!$PW0f=QCvQDl!$Rc2f>!s{6b!s{'m!s{'!$RC%!s{3>!s{$m!$R@2f?!u6$T!sd'!$R=$!sd4?!sd$T!$R7+!$G@$f@!$GR$2:!ti6d!ti'n!w6'!,k?%I!#6y2T!#6y7;!#6y9!%P\$Do!#6y%p!#6yH;O1QDo!#6y&o!#6y36O4SDqQDp!#6y+!/;C$Dr!#6y2!s>&sO2SDt!#6yAh!#?C+u!#6v/uO!$QLj!$Pwa!$PS$!#rh,!sS?!#?m$!$PSTDv!uU&!$PF'AHQD<!#5C$DG!$P2<Dw!$P2,2BO1O1!$P/n!';s$SDxO2QCu!t]&I!$P2$Dy!$P20f@!{k$n!$P/&2:!{m+A!$P+%!{k5e!{k'!'Vu'!,t-%!{k4U!{k8<!#Gv1s!{\&{!{\I<O1!sZ$!{\%s!{\47O4QD{!{Y,=O!${&4!#dA%2!{PBi!u`'|O2SD}!{S0}O!$O:~!$O:$!$Nn$!{-Q!$NnTAZQBk!#r9+k!#r9,!$NS8D~!zaTA`!zJ0!$Ib$E0!zJ0A!zJ$z!$I_,DKQDM!#>W%!#Uc:gO!#U`+E1!#>{%D\Q!#>S5AeO5SE2!$I4&!#>S4E1O2SE3QDaO3SE4Q!$Hv+!s3$!#=w+DfQ!#=O-!#=4'0O6QDjO6SE5Q!$HT/CuQE3QE2!#<P-!t|%E2O4QAuQAtQ!$F#'fEQCuQD|!sF%!$E|%!#:_$!$Ey0fE!vR$|O3O3Q!$Eq'fF!#\=%!vF/j!{2&E6fI!$EK1!sV%E!,\8$AzQ1CfG!$E@'!~^5k!sp'!%zz'!-#r%I!$CK,fG!sz$7!$Dt4fH!$Dq%!t$5l!t$'8!t$+!-$v$!t$0H!t$$8!$DJ/fI!ui6m!y1&3Q1>Q!$Cr/fJ!sU6nO2SE!,G&$!%|]433!#k3<!#k~9P!#k~&E!%{[+2WO2SE;!#j61^O2SE<!#z$$E=!#nXR3!#<{$E>!#E/-!%Lt9oO2SE?O2SE@!#z/K!&E-&SEA!s;,]O2SEB!#z+$EC!s>,`O2SED!sr<!,HE&SEEQ9}!sG6!'ZP&SEFO!#zGOVO2SE!%|_%EH!#zG'EI!#o]2CI!#o?9E@Q!,B@+p!#_=$SEJ!wR?E>!#oL5XO2SEK!tq6Q!uR+L!#og'EM!#kq1f1!#z>G!%ZL4!s55!s;-!,OB$SE!$[i,SEO!s3,!s$9SEP!#zJ%EPO2O3SEQ!'=N/!&#:-!st$!&b^8!tD$!&WR6!#|5'g!tD1RQ!&W@$ER!tD%SO4SET!#{-%!vP&!'=q-E?!'VM$E!//x'!&W63!vO>>nO!uz>O1SE!yr$WQ2?!&W]1EX!w|5!%nz1EQO2SEY!#|41C[O2QEYO3dSEZ!#|4/EQ!#|4'E[!#|48!v$$O4O2SE\!#|4-!sa$E\!sa$]!'V0D!s+/ELQE!&c\%EJ!#{eW32!#43$^!#43D30O2SE!|k$`!#439EHQE<!#{l1aO2SEa!tc8p!#92$!t;%:B!~A&!#3BC!#7-%SEb!#{i:Cg!#32:`!#32$!#5A9!~}'^!~}6YO2SEcQ!#56&!&[d2f2!%r63D!{S3!'Yf,C[!&[l+ESO3O3SEd!sB,7DO3SEe!&[r1EXQ:}QEUQCZQEVQ2>!&[r%ES!#G}%!{X%!'Yr&2>O2SEg!&[}&EUQ!&[}-!td&!'``$!'Aj>32O2SEh!sN,!#zY037!zfECg!vf,[O2SEi!v{2bO2SE!,M&%Ek!{'T5!{'%l!{'F3O2SEmO2SEn!#<8BEc!y~&oQEa!#;y%p!u&,dO2SE!'BM;2!,\,'ErQ;sQEH!#;^PZO2SE!'BF%E!'BF'SEu!{R3Eb!{R;n!$6a$Ev!s|,cO2SEw!v{?El!{b6\O2SExQEA!{b/Q!&]4&!#6a7y!|#+5!$$E0!'BL=3!x4$z!#8c%{!&[>%S!#Ib&^Q;5O3SE|dSE}QE|!&QM%;5!#Q1%!'AS-!sy+4O2SE~O2SF0f0O2SF1!&\r1^!'B:6EmO!'pz$SF2!&\m-F0!t:/f0!sJ&3!sz-SF4f0!tH$!&\k$34!&\k$34!#Sm2!&\n72K!#\Z9!$^y$F5!#S|$F6!#S|HKO1QF5!~o&F5!#S|3FO4SF7QF6!#T#+!&^#$F8!#T&2!s>&9O2SF:!&\n?3;!{g&!#Q/$!s+$!&\nFF;!'?P034!v~&<!wJ%<BQ!'=:%36!-np%SF!'?/%!s;'O3SF>Q!'=533;!#4TD!{v+!#<B%SF?QEJ!{q2fO2SF@!#<ZX!/UK$FA!#gP,FB!#4X;7O2SFCO2SFD!#4XC!'^<%F!$Df,eO2SFF!#<{1hO2!u%8!#5p%!sl&GQ:AQE!'=hHE<!u3%!$9cB!#8A%SFH!#4]9FD!#I=1gO2SFI!w$?FA!v[,EDQEo!#4M/E!'}/'f9!#41/!#{x]!#{m@kQ4CQ4<!#[=&!'=EX!s=:4>Q<YO7!'=F0<Z!+;$I!'=$&FJ!ut-t!'=$%^O!%V7$|Q92f2O2Q!'<j-!#|e:SFK!'<g%}p+038Q20O2!s0$f1p+01i!'<XWE{!':z$!#8-:F1!'<X1!#7d-F2!'<X-!#7Q-F3!s]-SFL!#7G&!#3w,F<!sc%<bQ<cQF=Q1xQF>O1g03[nSF!-kH%QFB!~3/!-YY'39Q1!~x$!->H-FOO1SFPO2SFQO3SFR!sj61DQ1D!~},!#5F%S!#3$-TO2SFUO3Q3AQ1!%:]+O1!x,$!uJ$E!s9-!,/;$kjQ<>!&ES%!'=Y&FVQFBQF!&yO&FBO2QFQQFUQ5!#ty-!#u&+!t/0!s19D!sS&!sy$g04lH!tQ+lkQ1D!/1o%!$CR&!'NA&FW!uv%!u|&!sd$!s2%O2SFXQFPQFTg03U>SFY!#;,&!s%$2!#;-$!t\9!/4}&!%ZB&!uo'ZQFOQFTQ!-Ab6Q!-A]0Q5QQFNQFS!sSJ!xk%!x/,!tO'!#8>,[!-AY%5SOB!$\A2Q5DOBO<OBO<!#>]2g!#>]7N!#>]9!%=&$F\!#>]%]!#>]HNO1QF\!y#'\!#>]3IO4SF^QF]!#>]+O!t7%_!#>]2!s>&`O2SFa!&`N-3!%oR-!s6&!#svS!#6v>5o!$o\0!%;X-nQ4<!+JZ%!%Z=,!#s,D!ta'!#h4&1Df0f!x<$!$Oo-Fc!#~8%D!%n0%^!%>X13!#sH-f0!uw&A!&bm&!#AX;!#k^;O4QFR!#5o%!#477:Q!-fj4!sS$!-kSA3:!$E:039!$Ii?38O!+q5,!0BR'!+q+F!#f9+3!%}q%R!$EN+!s$-!-jXh3RQ!-jXGfEO2SFdp+03J!-j3~!-j3m!#:m$p!+<o$!#EC3:O!$I^/!#;n$!xsC9!xs28!xs8FC!$K/E3<O!%GN3!y=Z:!y=~!y='QQ!-poJ!u^3!%?J$Fe!ua/SFfp+03I!y`~!y`of0f;Q@v!y+&;!#wo&SFgQ1!/v\@<!/qy4SFhO2SFi!sa$P!sw&!#rP$SFj!s<-!#sh+SFk!s>$!/[T';O3SFlQ1!/ZS-!s:$mQ!/Vz';O2SFn!tY,;!$2/&SFo!s<0!$3'$SFp!s9,!$4;$SFqO2SFrO2SFsO2SFtO2SFuO2SFvO2SFwO2SFxO2SFyfCQ@vQFiQFxg04mOSFz!v'+Fhp+02O!v_0I!#;Y$4!#=R/O!#=R%SF{fDp+02JO4!%Bj$FjQFwf<!s1$kQFvf=!s1$lQFuf?!s1$mQFtf>!s1$nQFsfP!s1$oQFrfE!s1$pQFqfFfG!#Lr&!s$%SF|O4O4fOQ8Kp+02jp+02ip+02!u'$g!#7w+9O2SF}QF}Q<fp+01Xp+02bp+02ap+02`p+02!'-C83!'Ej$2p+02]p+02\p+02[p+02ZO!&N'$V!#It3!#J$;n0112Z01!#cz$f0O1!sJ-ZODi2o4Heq!%,G$oi2p2m!sH%pi2q3ST!#<5$qi2r3ST!s@%ri2s3WM!s3%si2t3MU!s3%ti2u3dW!$%X$ui2v3dSC!s3$vi2w3dHd!s3$wi2x3FR!$%p$xi2y3FR!#=K$yi2z4GO!t7&zi2{4SHB!s4%{i2|4LAY!s4%|!s}'}4dHP!#=k$}i2~9diet_hul!uX%!$'&$wi305Hl_stpB2130i315Ha!s5'1i325Hn!s5'2i332CH!s2$3i343MI!tA$34i352HB!s2$5QBTg04miSF~p+02W!#EE2G!#EE61n!#EE0Bf!#E6$G0!%5kHnO1!sZ$!%5k$f!$Rc3iO4SG1QG0!%5k+oO1O1SG2!#E61!s>%O2SG3!$|XT!'x1Z<5Q4@!'w/EG!'lg$!'w/&!,OU2SG5!'9Z$^p!#{q$!sc$!#^VJ6!$fj2[QC\O4eODi363sfA!xN$6i373sf!|}$37!sc$oi382m0!s8$!,KR$q!s+$!/KQ$s!s+$!/NC$u!s+$v!s+$w!s+$x!s+$y!s+$!un%{!s+$|!sP-}!s+$~!s\,3!t:%!z;%!u[$!/M9$34!s+$5!&me4?W!u?$!sE$6O!&HP$<Q>NO2g04oJSG6p+02<Q!&`b$!&_9$?:Q!&^h7G4Q!w-'Cp+027!w-c@Q>Q!tm-!s+$7i393RD!uY%!/@G$!#4~:!#X-6=V!#Vd$!'G/;\!#X-1!'F`/]!#X--!'FH/^!s]/!'F9%!'Bl-f!tE&!'BU'i!s7%!s4&j!'A^,!s:'h!'|n$G7!s7'l!t2&1!'|d$FhSG8!'B'+G7!#eu$Q=nQ=o!#eW42=!#eWD=P!',[&!#a<'1hO2SG9!#rx$G!&nw,>G!#d^12!'\i%!#dX7>@Q;r!#qy$G;Q>>!#b47p!'K;%G!#cY$SG!,j$%fW!#dd+I!'Qo&SG>!#dN>>C!#qi'G?!&{G39!#d20!'zn-iO2SG@!tn8!#<k%=p!#c|+:9Q=!'_J$GA!#d#'!'zY0<!#d&9!&0,0<WQ46!&0,3!#6KNE!#bt+!'xtO!#bo5{O3Q!'xA<!'x>4!,b>$!s0$!'x>,:f1fj!#bdI!#?hO!~o&7!sx@!srR!+?22jQ!+_,1Q3xQ:nQ!+]W3GB!x[-!+]W-O4e!#6O':3O2QG6!#P9$!%q]-!$Hx4f|!#\O5f|!#='$C!#><%D!#><D!sn$GC!#>9%GC!#>9/fwO4QGD!#>3$f}O!/[F2!s8$O2!#83?!/E%$a!#83a1jQ:F!#835:3RD!#:l$:!,A9/cO3g050]SGE!s;-p+01ZO4O6Q9?!%CD+i3;3DI!tJ$3;i3<3dCC!s3$<!sF$~fAf9O6i3=4POSTpB013=i3>3WMc!s3$>!#dk$!'}1/!s/&!ys$ei3?3MU!sS%?!sSE@1E!sQ$@!sQ'1!sQ83=i3A2!/eg$3Ai3B2x!s>%!#Vo$EO7!sL%!s4$kO7!{%'!{3-!z4%6P!z4+K!z40:!z45!&'^6f!&'[$GF!z4&G!z4FaO1QGF!z4'F!z41\O4QGG!z4&b!z44b!z4GRp!/@4$!z4aOQ6p!z46C2R!s8%Ci3D2_H!w/$Di3E2H!wI%E!xT21!x%,i3F1a!sc$!#<i21GQ!/DF$t!,vf0sfrfq!,g4$!/PV1fhQ2zfgQ2}f~!#OY71E!#OY$!,]\2!/}+%!-i&7F!#4J/!yT$V!s+$W!s+$X!#k1&lQ1e!#]:$!/Z/+F!/PH3ef1O!/Z4/DQ!/PLQF!#^&0!/Ho$!#^&3!#?E&!/Nd&!#^42!#eY41IQ1ef!$SO$!#e]/!#^@@!/P5$!s_$!s]/!sE8!/PX:G!s>%!/PX~1^Q!/PX]\Q1efG!v97p+01V!/ZH~!/ZH}J!|n&w!|n1vfuft!|n%s!/N82Q2zfj!,5,%B!|q9H!|q9i!/N8$!|q8I!vB4V!s+$W!s+$Xf0!|l%!#t0%gO2SGH!|p&E!|p5!wf%!|q-C!|qSE!|q2D!|qAC!|qL!,/r'!|rX!uv&!|s<!v>,!|t8F!|t~!|t']!|t_[!v<=p+01U!|u~!|up!/ZN$G!zL$!zB'E!zB,SGI!/Z\4!/V\/GO!/Y@%!+Q$$GJO!/VZ,GO1QGI!|q$!sh2UQ!sP1H!xu&!#:e%!tO-KO!,ox3K!~k&x!~k1wfvfu!~k%t!~m3Q2zfk!~k&C!~k9I!~k9j!~m%!~k8J!x8/SGLf!/Y{;JO3!uh$SGM!uk,K!uk/I!~X-2Q4O!sJ&L!%]j$J!sD'f0!wU<!sX,O!/]t,JO2!w/'!sG-!/^gF!sU&M!sv1K!sv4M!sv1!wt3P!wt&}!wt1|f{fz!wt%y!/'`2Q2zfp!wt&HQ7@!wZ3!xC&!wZ8!-hO/!wW9!u-&O!yw%N!uR,M!uR4P!uR23!%kp$?O!$ir$!'b4$GO!t4'!s>$u!|\$vO2!sI+3SGP!,bU%Sp!,fx$sfLfTf7!'u-31S!,bS5R!#6B&!#3p%4Q!'qI3!}5&Q!'qG$GRO2SGSO!'u2A!/GV$SGTO2SGU!'u2$GVQ1!,bz<U!'u2YGQO2SGWO2O2SGX!&$Q'GY!&$Q2GT!'u'&!sB&@QGT!#KV%!t`9!'u'H!tC+!'u'&GS!'t`/!sF+\SGZ!'tc+GQO1SG[!v1,4y!sQ,!'tc&G!'8y%!'tH'G[O2!sM$!'tH<GRO!'tH'GQO1O6SG\!uL,TQGU!uL,!'tK&GT!'tK'GT!'tK6GU!'tK+G]Q4~!vn+!'tK;1TQG]!v_Je!sk?V!skL!$Y:$GU!'_~$G^Q54QGU!'tK;1TQG^!#>r'56O5SG_!t^0!s5$Q4ieSG`!%mi?9>!ts,SGa!,ay6=!#@++!$#S$!'t16!~|&T!#7C$Rf4O5Q5F!s<,!'t;%!,bO,UQ1sf:!,bM'U!,bM:W!,bM=V!'t]$!s[1!tC&XO1!s`-2!s`-!sG&WO1!,c41X!,c41X!'uD&Gb!#U]+!,c41X!sR-!$<6,1XO1!'uD01O4QGb!t;%!tP&YO1!t@+!$B0&!s;$!$'\'!tM&c!tM8!sl-1@Q!%6~%ESGd!sp,O1Q!$?r%!$>N'eQ!$>H$Gdg03XDSG!sk%!tL-!u=/YO1O2O<!u?4cQ3=QGHQ3!$rh'!-H;$Gf!#Y#,!/Yg-!yY1Q5D!/Yf-GgfEO4QGf!#Z>/n!#Z>6!&,~$Gh!#Z>%i!#Z>EnO1QGh!#Z>&h!#Z>0iO4QGi!#Z>%o!#Z>3o!#Z>0Kp+01^O!$>Z/1^O!$>Z+3YQ3[!%IZ-!&mt,!,f2/!/WvD!,ecb!$?3&5bO3SGjQ4=Q!/W%4!/NaL!s+$!,bNA!uo=s!{J%f!%Zd-GkQ5tO2SGlQ!/LCaGm!'|7<1b!'|7/R!/InU3G2H!#yE$!v<$3GQ!,cv:!&-s$Gn!%-a'Gn!~'/!'|@,di3H2H!#zI$H!s+,2d!%y]AGa!,d09WQ2vp!-7x$!-ArFp+01@!-GN%!-A_7!-A?=SGo!#E>5!'PN'!,cTM7yQ6j!#v|1BO2SGp!$]D:6!-_v%Gq!#?A%6O!#?z%rO2SGs!#w3&!su+EO2SGt!tP7IQ6V!ss&u!sV,AO2SGv!'Mu1DO2SG!$hR&;O!-zY,I!-bt&SGxO!$\kF6!$`7%G!-|,8!-a9+IQ7>!sQ&zO!$\n8!tn+@O2SG{!$\{01CO2SG|!tN3!vT%9C!#wu&6XQ8kO!$\s-!/,d0!'Um-G}Q6v!,as:V!#@U%9C!#@U%~!#@1,QGrQ!,asc8kQ6X!u+%G|!#}5$H!,Xx,GuQG{!xn4FO2SH1!sn0GyQGp!xP%!y0+;nQ79Q!w0%SH2!x5E!zu%SH3!x59tQGq!sr%!x#7Gv!wr%G!$o>?!#3c1V!#QS$!x#+SQGxO4SH5!t6%6O4SH7!/=,5p!'/q$O!%tI0G}O2SH8!%tI$H8!'y18G~Q!,aC:!t98!'y14G~Q9C!xw+!%tF$G!'lA,9B!$\-$H9O2SH:Q9C!sK6!#IB$!zr$!'y-%H:Q54Q9C!'y--!sq&!%t~1H9Q9BQ4|Q9B!'y-7Q1sQ1!,aA3X!#4j8!z,2!,aA+H1Q!yK'H6!|V8W!#]{0012[Q7aQ!/8q4X!tFE;A!tF2SH;!tIGQ7fQ!/751!s_%!s2&!zi-7hQGwQ!yr%O4SH<!xZ%k!uI:Q7mQ7nQ7p!+htSGxQ6!,N@%Gw!#8D1Gy!ua,SH=Q6Y!v413!~f$W!u~%!s:%;p!}2/>O4SH?!~%C!#3Z$SH@!~%8G{QGu!su%A!v>-{QG!-s@8Q9D!}Y'!#3X%SHB!ve'C!ve6!-S1-!'ut&!/3d>XQ!wTAQ84Q!/0P1!xT;8<!xT/!s{$!/$O0!xQ/8@Q8AQ!/,a7!uN&!sb1!uN7!/,C$!/+D&8MQ!/&V4!xR'!w~/!w@/8<QGtQ!vq%SHD!u,8!tI+Q8RQ!/#'7H=Q8ZQH>!}j&DO4SHE!sp%]!u;:SHFQ8`Q8aQ8cQ!-|S:H=Q8e!s~0!s{%f!v8<!vd-E!sRJHF!-|/UGzQ7!,|9$!zx$!|w0H3!|w/G!-{u2H@!}R$WO4!}9,;t!|$/H!#;wD!,I~%HI!|t9vQGyO!#@u/8<Q!#=O1!#;f1GnO2SHJ!||+!~V'O4SHK!w?8Y!zQ7!-{E&!%9~>HG!yE$!u]&!t+'!,PO0!t'5!-{@%Q!-zw'Q!-zr,!-i]:p+01C!-_~0!-_a3p!-xx-!-H|$p+01D!#IE'!#gf%!$2N$Q1s!y`$!-zl$YQHFQ!-zg:p!-b,;8;Q;2p!#JT0!ttB!tT'!t|0X!-zv$Q1sf!,j/$!-rZ&!-zo'Yf0Q!-zS+Q!-zN$XfQO2Q8sQ!-zI$!#V|$GfQGgfBO4SHL!#V<2k!#V<6!,qE$HM!#V<$HN!#V<EkO1QHM!#V<%HM!#V<0fO4SHOQHN!#V?%l!t-%P!#VB/!,dp$2SHQ!$1]/!0lo$!-yE6SHR!#Q<4O2SHSO6Q91Q;4Q!uf%!tI%HPQ!t%8!$nZ3!-Voh4=Q!0gy'!sSBG!sS$!0k<'HTO!-Vg?!1#4$!,Pv$}Q1s!-z#$HUO2SHV!-Vm&!vM7W!vM5QHV!-yQ,!-xs?!vjG!-uo6SHX!tF699eQ!-u&'HS!-u&A!|t$Q2zfz!|U&RQHJ!~K?G!}X,!}>+!#s5%!~K0Yf0ORQ!-u/[!0Qb+I!tv+!-&|&!$?B&!,J<$HYO2SHZ!#}r$p!-g55Q2zf~!uT&V!#LH8\!|-%[O2SH\!#3K2!#3r%!-g|7]!#6q,!-m|5!-l,'9EO2O2SH]pB012!#dX$i!s+$!-tP3[!-tP2H]!vP,!-tP=!-Ye,!vP+IQHZ!$%,$p!#Y~1+01A!->h%@!v:&W!v:9]!#O\$SH^!v73!xm&!v78^!v7A!-no&Q1|Q9FQ9!&C`$!v$2`!-t-J!-A4,!uq+KQHZ!-sq$p!#9I1!#:}%p+01B!uq&Y!uq9!1WG%SH_!-AX5!#]X+!uw8`!uwAa!s'$O!-rL0!s;+9H!#~D&!s\1b!s'$!s\2!s;+!-qw'b!vl7d!-s|7!-m,$O3SH`!s{0e!s'$!s{/!,C<$Ha!sM0f!s'$!sM/f!tH5h!-sy2h!s'$O3SHb!s_,iO2SHcQ4!-s|@Xp!-G;+!xY'UQHZ!-sg+!-tF-!/1^$!xY$L!xY&cQ:R!x<6!#3v-+01H!xB8!,nL-!-sJ4lf0!#>r%k!&3%%!-rY3k!s'$Q!-qe+f6f2Q9OO9Q!-r1'!sJ4O5Q!-r+3l!s'$!$912hO!$910gO!$916:[!'{W0H!xr$c!-pS,Q!-pN6H!/eh$!-pN0!tQ$HdO4Q!-pI,Q!-pD'!#AY'W!#pl3p+01AO!&yC8!0R@$He!#A\%f!$jVHAO1QHe!#A_&e!#A_0{O4QHf!$jP+BO!'qD5B!$L;5!#<m%!-my5SHg!#<m5!-m|%!-mn?2!{G>]p!-~J&[!{G+ZQHZ!-j{+!-kE-+01R!{G&Q!{G&h!#4z8n!#;%$hO2SHi!{g6!|E3!-mY6o!#5&,!-mYD!u\U!-mY-!u\D!u<N!-Qm1!u=5!-mY&np+01mQ1sfgfofR!$2&4nQ4ZQ;v!$1p/!$1L0Hi!$1+$H!-iN,!+xI40!$1+G!$0f,Hk!$0f2Hh!$0f&!sB&@QHhQ!$0f<20!$0f\GZQ!$/2-oQHi!$/24Hh!$/2'Hh!$/26Hi!$/2+HlQ4~!u:+!$/2<oQHl!$/2coQHj!$/2QHi!#m[$HmQ54!xC$!$/2:oQH!-jG1Hn!t^0HnQ!$/'A!}g8o!}g%!-jC0H!-jC6Ho!$/HMo!#97$mfO!$/H-o!$/H520Q1sfU!+}#'0!+}#:2!+}#=1!$/H<23!$/HA22!$/H223!+}f13!$/H&H!-kV;23!sR-!$,1,!,MT$!$,/2Hq!$/H-24!$/H5!s;$!$/H1Hr!$/H=!sW$!$/<&!&Pg$!$/<=QG!sZ%!t;-!u+/4!$/78Hr!#<^/`!#<^7J!#<^9J!#<^$!&2{%Ht!#<^HJO1QH!&2{&H!&2{31EO4QHt!#<a+K!#<a6K!$-^429O!$-^/!21-$!$-^R!-mC~iQ1@Q!$-P$!-m&'SHu!su+!-i{pQ!$,4>2=!$,4/m!,&EX!$,-4=9!$+q'=9!$+q:p!$+kRH!-iu922!#>f9_p!#P;&]!#>f'\!-iu/!-j?-+01T!#>f%S!#>f%j!#6[720!#6[$vO2SHw!#?-5Rp+01Qp!#?8'!#?-62!&#d+!$,GL;O!,w6&Q<!,ND$SHx!#i~+<SQ!$+q+!,]U2!$|6$W!,hT%!#he0>!$'1$Q:;!,vY&Hy!#j1:<K!#ix7:?!,f#%!$|S/<G!t93!#ix$Hw!$|>'8Q;n!#im&z!#im%!-Z[/!vH,O7SH{Q!-f?;21!#<m&w!#<m%|!$'Jf!,}z-<IQ!-en5<M!,iZ+<P!v%,SH}!vd5!,|+1:QQ!,{s+<UO4SH~O4SI0!-bK5!{R$!$%A3H{O2SI1!$%A$I1!$%A8H|!$%A;!t98!$%A4H|QHw!$%A1H|!#E$,v!$%A$I2O2SI3QHw!sK6!#CQ%w!$%A+I3Q54QHw!$%A-!sq&!$%A1I2QHvQ4|QHv!$%AL!-'k:!xC2!-c\/!w|'H~!zM82!#Iw5!#4?3!t@5!}_2!$%;+8ZQ!||'HzO4SI!{j@Q:aQ!-`D'!sQ'r!|=:Q:tQ:uQ!-],F!v/2!tm1}O4SI5!v2'SI6!#OD32!&&'6:|Q:rQ!-[E&;9Q!-W_323Q!ss%!-W_0!st,Q;?Q!-UC1!tW%<VO4SI7!sb$!-MD/!tX/Q;FQ;GQ!-RxI!,w<1!uy0!s<&l!,k%+<o!}r,O4SI8!~G4!,qT1y!,qI3!u363!ve4!-P@?23Q!uzAQ;UQ!-N&'!sQ&!&-b-;!-@{%I9!-B#6SI:!vx<cQ;dQ!-KZ:!v+%!,wT&!y@1!uY5!&0E&I9Q;gQ!-Ja2SI;QI:Q:}!sF$!-Jd3;iQ;jO9SI<!-bD1!'`e13?!'`e%3?O!uh$=O2SI>O2SI?!y2$!'Ft2!tz$f!1<w2>!'b_%3!'`[B;2O4SI@O2O2SIA!'HX@!v5%!'`L/]O1O2SIBO1SICQBCQ;2O1SIDO3SIEO2SI!'`G+I!'`G6I!+je$IHQI!'`G,3?O3SI!'`G7HQB!+r~%SIJO2SIK!sp&3?O2SILO3SIM!%@X%I!%eD$!vP74!#U~1!uX-!sA$!v%G4QICQ!ua%NO2SIO!#VR/WQI!'_\8!sa%!u{%IKO2SIP!tX<IP!'_b9Q!t<+!'_ZF!ss'!t|&Q!sw@ZQ!'_X,!}s&CO2!s3,PO2QIDQI!'_X&B]!sB'O1!s0-ICQIPQ3CQB^!s<,O2!#ds%IPQICQB`QIBQIK!#O>/]O4SIR!#OA5G!#OA9G!x}%S!#OA$IT!#OAHGO1QI!&:?&IS!#OA3BO4SIUQIT!#OD+H!t7%V!#OG2!s>&WO2SIX!#~c6!'_>n1JO1SI!-];$IZ!'_>5I!,HA$I[O!'VwP!'_>$IYO2SI\!%n>$!|q%]O!'W42p!#N82PSI^!#N54!'_>/IDO2SI_!'_A'IE!yi-!zX&`!'_D'INQ!'_D'!'_:,p+025!}-'!'_'3IOO2QIQ!%;p'dQ!'_'-I`O2QI!'_'+!tJ+!}4,Br!s>+!#n51o!#n51nO!%$@?m!%h$$!#n?+IaQA]!'^A-IPf6!'4X4!sM$!'4X'!']O'!|Z%B`QIK!|?$!|+$!z[%IVQ!z2sI[Q4CQIZ!yVRI]QI\!yAHb!yA:<O6QIAQB}!#9=%cO6QIL!x=/!#91&?p!#91'd!'@u%!#;k$!%QR%!#6q42QId!#6f9!sA$!#8@F2!z8,SIf!'\s7!sM&?!t9=?!t9<!sy%!'\v4I=O3SIgO3SIh!'\y+!s<%i!uf+C8!tM,!1Kd'QIAO5SIjQ!t}/!s5$!'\wC!|#/SIk!'\w5IK!#ej2fa!#eg%!z`f!'\t[!#5O,!#6XDI[!'\taI]!#\3'I]!#\3,!'\t7!{s7l!{s6!#\P@!wS$!#3\$m!#H82!#JP6!-8_1!#JP5!-89-=5Q:J!-7l'!#JM2!-,s1;A!-,s3SIn!#Ia$!%V+/!-,w'!'X4E!'X1=3Q!3#T&SI!/0Q'!s7'p!s71!s;%q!&\`%Iq!#;\$r!'X+;!sw$!sJ$sQ;VQI=O4SIt!#K[&!uK%!#4/%!-?=-!3DI+2SI!,;C'QI!0zd-IvQ!&Zc-IrO2SIwO!&Zc0;]O2QIwO3dSIx!&Zc/Ir!&Zc'IyQ!&Zc7!tw$O4O2SI!1ZJ%!&Zc$!sa$Iz!sa${Q!,6d34!#320!#<e%!'WtR<S!-/9&Q<!-mz2<q!z/7!yc&7Q<N!#`|$:!-,|3>Z!$KR$I!ub$1:fHO2SI}!z-&!#a-:=N!#a-7;A!--A%!#a-/:!0HYM!#nS$SI~O!$`k';u!|5+!#S+%!#7b$;]!&Xv$J!#P_'!'V67IvO2SJ!#^P%J1!'V68IhQI@!#^P%!zB&!s}/!'V6-Ih!#7Z,!#]l%I!$%`&ILO2SJ2QIP!s@3!#<<$3?!uN$J2QIi!#<?%!s9$!#]s1L!#NL&D!#Nf%2O2SJ3!'2a%J3QILQI!'V6-J4!'V6$!,1l'!'R`30!#B81o!#B8@n!#B82J5f7!'Tn:J5!}O%!'Tn/!#5}$!#Q}'IYO2SJ6O1SJ7Q1a!$ng$J8fn!'Td'!sW%!u,21!u,1!u=/!u,-<J!t{29!#D5%@0QJ8O1SJ:f8!#D54!sM$!'Qg,!,2&35QJ7Q@3!sj&;!'TR+p!--q$!tz12!tz21!tz9k!tz2<!tz&J8f9!tr6<!tr1!,1L46QICQJ;O!'SY&!sw%J8!'SY6J;O2SJ=O1SJ>O2SJ?!#E'%J!&t4+3SJ@!#P7/b!#xO$!-3m$=bQ!-3D+KQ!sq%!'Kx&!sz%B!#v^1!#?hB!'Q,f!#Gl'!'Q,^!za%CO!'Q,>!s+$!'%y5SJD!#?G4!v5'6O2SJE!vs0c!#|D7M!#T%0=c!#Sr$JF!#SrHMO1!sZ$!xb$=c!#Sr3HO4QJF!#So+NO!#|55!&Dx$JG!#|8'JAQ!xB4!#{w0!'PH~1@QIZ!%'?$JH!'PHhJI!u83!'PH'JC!%&s,JJ!'PHLJK!'PH3fp!'PE[J!+E>,SJL!'PE$JM!'PE5IY!#9G$6!'PE+IYO3O4SJN!'PE+J6QIKO3SJOO1SJP!'PE+!zN+f!zN8P!#[Q9P!y:%Q!z]&R!z]IPO1QJQ!z]&JQ!z]4KO4QJR!z],Q!z]7Q!#9a&!zZB!t[$!'OZ~!'OZ=!#4<+!'OZ\JS!uA4!'OZ/J!#Lg&!%2C6!'OZ0JT!'OZ$JL!'OZ$JU!'OZ0fs!'OW^J6!#8F%V!'OZ-J6!#@B$WeQ@WQJWO1SJXeQJXQ@q!sY%Q!'OW-IJO2SJY!s4&!'OW$!+Id%JZO2SJ[Q!'OR7J\!'OR&JO!$WA&@QJV!|2&!sb%]O3SJ^Q!'OG-JWO2SJ_O2SJ`!'O4&J^QJ`!'8;%JLQ1DQIK!}=/a!}/,IJ!s?,O2SJb!'8c/!||$!'Nq,JbQJa!}V&!s`-!}[$cO6!'Nb%J_!'Nn+JW!'Nn6J6QJVQJ\O4eO7SJdQA3!vi,J\O4SJe!+x<+>!sB$;!sB%!'N`'n!+x94>QJ7!#>~$!+zH3?!sj1!'NO%p!sj5?!sj,!+yl2@!sj1!'NU%u!sj5@!sj,!'NX-p!,yo$Ip+01T!sr'!#XV%!+y2'P!#4{/k!#4{$!-90$>4Q!-8_'!#353!w{&!'Kq~!'Kq=!#a2,!sS?!#;>$!'KqTJf!uU&!'Kq-JC!}Z%JJ!'Kq<Jgf0Q@]!'Kef?;O2!~k$!#4/&IO2SJh!+tb4A!xl,!xY%!xn/B!'K\%!xl1!+t&'\!xl0l!#:i7V!#:i0>!&vG%Ji!#:ZHVO1!sZ$C!sc%!#:Z3QO4QJi!#:Z+W!#:Z6!s;$SJj!#:]<Q1!'Jly!z%Q!'JlWI\!#`1+\!#`1,!'Jl7!ye;SJk!yh<A`!y`0!'Jl$Jl!y`3B!y`,!'Jo%JNQJP!#9o2JYQ!#9L5AeO5SJm!'JK&!#9L$J^!'J2,!s3$!#8u+JaQ!#8M70O6QJcO6!'J/0!#7i%m!#7i%n!#7i0mO4SJo!'J52p+02F!#6C,m!+i6,H!+i68F!uy'SJp!'JA-p+02G!sB%p+01E!+hU5G!sa,q!'J6&p+02H!'J9'!};1!+gv'N!+fJ1H!so,r!+gy6I!'J-%!su1!+gA'S!su2I!su,s!+gD1J!x_+!'Ig2p+02K!sD'O3Q4Vf1!$Lw%K!#`$$IfFf5fk!$YU0f1!%dV1!sZ,O!%d[C!s|$!-Z`-!&sC'A8!sz6!'&5$JtO2SJuO3SJv!sT6!$OV'!0m-/SJwO2SJx!&rzIFVQA8QA!'z2&A8O2QJuQJx!&r^_!&r%1FXQJtQJwQ!&qnMFZ!v&,!sa-!$QG<L!v+-!$QG-L!wd$<!&p^+!#8b'w!#8b$!,73$A=Q!,6b,p!,6A$Q!$OM-PO!$OM1!tY'!&nahGjO3SJyO!&nNLSJzQ!xO-Q!&n8+f!y#0{O2SJ|O!&n6/SJ}!&n9&2T!&n9_JvQ!%la1ALO2SJ~!$5r%>qO2SK0O2SK1Q!$bQ9f4!$bNFSK!/}A/!$5h%!|n+LO2SK!,Is&K!0z_&ZSK5!$4k2ALQK!2g9$K5Q5H!~A,3!#hM4!zD&!-jG$K6O2SK7O2SK8!t~/!%lE$Xf0!uE'!$Ef,!#i@0!2<Y$!wc,K9O2SK!+XI-K;!$&8'BZQ1?!tl/K8O3!s3+ANO!&%/3!$25%!s\$!#CJ$SK<!sX'O2SK=QK=QK8QA!'}=$:QK!/MT&K>QK=O2SK?!sk$!#hE&7PQK7QA!%1W&1:!&Ox%7PO2SK@!#4w+!sL$!#B%'!#4T4M!#4T/KAO2SKB!sY%!#4WIK7QKB!#4FqK6QKA!#4FWMO1!sa-!#4F<M!uv-!#4F-M!#4F+QAM!w$,AMO2!#4W1x!#4W%QQAPQARQ!,9T,p!,93$!#4W/Q!#4WqJyQ4CQ5o!#4INKCQ!xA-QJ|QFc!#401KD!#40'U!#40^O8O8QByO8!#<e8KO2SKE!#<h%SKF!2[]&4XQKF!|[-!}9,!$4w$!-m]1K3!%{/$KG!-mP1!#4@=MO2SKHO2SKI!#4C$J!~9+!%x>'K3O1SKK!#5p+4yQ!sN+!%x>&K4!%x>1KKO2QK4!%x>>KGO!%x>'K3O1O6QK;!$1F6!$S8$J~O2!#5l%SKLQ4~!#5|'!$oc8f3QKL!#7ZD!v=6KE!#7J&M!$o{:f3QK1!t'F!sh%!#xH$J~Q>}O3SKNQ54QJ~!#9r%!$ox1f3QK!xY+!$ou$KOQ!tX/!s5$!-mNC!#7Y0P!$o\5K9!$0p2!$o\<2N!#EO$Lfn!$o\,2N!$o\6OQ1sft!$o\'O!$o\:Q!$o\=P!$o\=R!$o\BQ!$o\3R!$o\1R!$o\&KQ!$o\;R!sR-!#5m-!,5;$!$mT1KQ!$o\/S!$o\6S!#9V0R!tP&S!$o_>S!$o_-SO!$o_GS!t>-!u//!/zJ$<SKT!u44S!#7t-p+01@O4SKU!#W75i!#jz9!4-/$K!2Qy%KW!#WFHiO1QK!2Q|&KV!#WF3dO4SKXQKW!#WI+j!t7%Y!#WL2!-WC$2SK!2R,/2X!#9q1!%qV$K[!$ot~!$ot:!$oG,!sH:!0Zk,!$:AV!1>s$!#;N,!#tTD5o!0\Q+!1>X+O8SK\!0\6oK]!w+=sQGlQ!2F\-5w!#Z2'5w!#Z2,!2FE/K^!%y$_K_!$rr=\!$rr-p+01M!$rujAx!uQ+Ax!uQ4!$ruZKP!$ru9Q!$6U;!s+%I|Q!&mO%QCi!'U6?p+!/;K$6IO4SK`!$6v<!s]5!'Sj'KaQCM!$79$C!'tY3Cf!tV%!$76$cO2SKbQ=!t1$O4SKcQ!'azI!298'Kd!$7T:!s[51!s[+!22P$Kf!$7r/C!'jX?AbO2SKgO!'aw26O2SK!2;%,?!'e1%KiO4SKj!$8%,!$=q+!'ao+Q!-uvC!s;%!4<c&SK!-em4K!-em&K!-em$Km!-v$>K!-e`%SKnQ>pQ>qO5SKo!$hG/!wM/!vB/!s+&!-v$,KHO1SKpO!-us%CDQ!uh01!$@z1!uJ-:!#81%qO1SKr!uB,sO2SKt!vG5O7SKu!$A9/KmO2SK!-dr2IuO2QKvO3dSK!-dr0K!-dr+K!-dr9!u~$O4O2SK!-dr/!sa$Ky!sa$z!$w50f5!#D#%Kg!#D#%!/2--QKpQ!$w2@Kn!%{VCKiQK!&%E$!za$!}u0Ka!}Z=Kd!~M$!}?$=!{A8p+02JO2SK|!}L/dO2SK}Q!|3%O4SK~!}L9G=!}1;K`!s_$L0!|n1!+$G?A!+{G67O2SL1Q=RO4SL!0A$&L3!-u]/I!-OY%L4!$Ab,6!$Ab3KuO2SL5!$Ab$L5!$y48K{!$y45KnQ7JQ!tD+!t6/!$y44K{QA!$ZA+!$A_$K{!#LU2Kg!#Yu-O2QAcQ54QKgQ!-hr,!,Zz/!-tv6MQ!$xU4R!}}-!w~-!wQ/>hQCJQ!vm'!uJ$!}$-6!$xDD!#9f&!#3-I1!$BW%2MO2SL6!#335SL7!tU35!$OTG!s8+!-a&7!+,J3!sV03Q8!/8$$L!4>n+1SL9!s3/:O1!s$ASL;!#6{%L;O2O3SL<Q:bQ!/^:'!#6x-!st$!/^:8!tD$!/^:<!u,'!/^25L=!+,p%L!/_g$L>O4SL?!#7v%L!$u_-!/RN'L!0T3$O1SL@!#7J3HQ!0\H,LAO2SLB!sK6!#7Z,LCO2SLD!$vP1LE!#7k6!#7h/L<O2SLF!#7h1KtO2QLFO3dSLG!#7h/L<!#7h'LH!#7h8!up$O4O2SLI!#7h-!sa$LI!sa$J!$wq8!|=;!{4;NO2SLK!{4+!|`1!+%t,6!$xU;L!-c$&Kt!+%i+L>O3O3SLL!sB,!#55$M!+%i1LEQ:}QL@QKsQLAQLC!$xy%L!,sM&!x'%!+cO&!wl%O!+%i&L@Q!/^h7LK!y2&!/^hBP!0>=%!/^h8U!%7JDK`Q!/0P%QCQ!#El:!#;?%SLP!#EbEL!0zD%LQQC=!'r}1BO2SLR!sX3!sE+MO2SLS!#;L-gO2QKdO!$V#=>?!#;F:G=O!$V#/!s+&!yY4QO2SLT!yY+k!tm8!#;f&{!#;f+?dQK!/,L%!#7g%!+$?&LBQ!}@3!zG+!'s10B!/^JAO!xN+SLU!'zC$!0+S:!/]z7RO2SLVO2SLW!/]z%LX!+$-1!0+z-!sj/!v1$1s!s[%Y!+$3-L!/_@0<0O1SLZ!/]s3R!/]s%R!/]s%RQ!#X5$!#Vd$KYQKZ!$gt5!/[l,Y!y&&!#Ou9!'}|:L[!uF1!tJ%!u@'!/`q$Q!/[g4S!&bc$L]O1SL^!/[g4T!sF&_!'@5,!sG&L!'Ao$SL`!s{,L_O1SLa!'A/-=mQL]!&i{%L`!/[b-U!0=h&Lb!/[b/U!%rU$LcO1!#>=2!}48!s+-LQQ!,AV%QCF!~72CN!&,X,Ld!~%3Cj!}I,DO2SLe!'@h$LfQ!,A5'EFQ6lQ>\!#>y&g!}T9CE!}T;!,6k$SLh!}W<B>!}J&SLiQC!'B18!}M&BtO2SLj!}P'C=Q>?O4SL!&GR%SL!,4#$L!':j'f>!#@hA!#@>3!/6Q'L!4eP3SLn!#?e&n!#>=$o!/6Q/!/5~-!sd$2O3!#O\%4SLp!#O\/!vg/!v:/!uy>Bu!un2!#4@,!/IG+!uh,!#>>2oO2SLq!#>>1LBO2QLq!/uT2Lo!/uT@!uD$!#>8$r!#>8/oO1QLr!0%PJ!,Le-Cj!zk/s!zk,CG!,>&+CIQ6\!,Jc;!,J41;A!,@;%SLt!w$,CO!{D,>{Q!,I$%!vj9?!#?43!/5:&Lj!#Q7$LuQBu!#K@%Lu!#K@2!zi$!#K@-BuQ8FQLj!#K@-!,_5/!/54%4Vf>!#h~%X!#m=$VfSfBfx!$3f1>!$3f8X!zo$!$3fEV!$3f7CA!sz6!-hL$LvO2SLwO3SLx!sT6!#k`'!&d`/SLyO2SLz!#~5LCAQCA!#B&%CAO2QLwQLz!#~FqLvQLy!#~FWYO1!sa-!#mN<Y!v+-!#mN-!&f@%!$3f4!$<;$4!s3$1QG0QG2Q!']?+Kp+02]!#kE1!-gQ%!#<I,JzQ!$1`,a!$1`_Lx!$1`+C!1Zw%L{Q!$1J:A!&vxYD0!#xn$!$17'L|!$172C!1Zg'L|Q?rQ!,Lx+!+3@%!zK%c!sR&1^!{:$!#@X$C!0Fl&!u$5B!%mXH!u%62O2SL}!#?q$~!#AI&!$2y/!3^G5!yW&[!|[$M0O2SM1O2SM!%j/,!$2y4!'8#+!$2y2!&1[$M!35?-M4O2SM5!#zI,M6!$2|:AQM2!$2|'AQC}!$2|;!$2p'AO2SM7QM7QM2QC}Q3CQK>QM7O2!$2a2M1QC|Q!$2M-!s8$!$2M=[!#3;/M8O2SM9!sY%!#3>IM1QM9!#3,qM0QM8!#3,W[O1!sa-!#3,<[!uv-!#3,-[!u~%:!$2P%C|QC|!#5k&|!$2P2p!'kB%!#yW320!#yW820!zC%!-rB%M<!#yWG!st$M!-rB&M!-rB4kO4QM<!+1^+1O!$Qw4!s;%SM=O!%jD0_!#521_!#523KCQ!$2b,c!$2btD0!$2U&M>f!$//&XQM>!|4-Q!$2U@D!#<B$SM?!$2UL[!#5V%2SM@!$2O4D2O1SMAQ!$2O-!sN+!$2O&L~!$2O1MAO2QL~!$2O>M?!$2O+D2O1O6QM6!$2O-DQC|Q1^!+'~$!s;'!#@s0C!1fj,MBQ4~!#7Q'!$2d9@QMB!#6qWCw!vB'C!$2d;@QL{!t'F!sh%!+]~%!1g#%MDQ54QC!1g#9f@QMDQ!$2d/MEQ!tX/!s5$!$2dC!yU/SMF!$2d5C!%gG+1!$2dC[!#DM$Yf{!$2d-[!$2d6\!&E]%B!$2g'\!$2g:^!$2g=]!$2g=_!$2gB^!$2g3_!$2g1_!$2g&MG!$2g;_!sR-!#6/-!#36$!$0Y1MG!$2g/`!$2g6`O!%{E3MH!$2d>`!$2d-`O!$2dG`!t;-!u+/`!#D<$!u-4H!#8,2MO4SMIQGfQ!,FP$DQQ!,F#,p+02e!#6?1e!#6?4]Q!$'-?i!$'-2Z!$'-j!#@L4!-=b$M!$oj,SMK!$'S'M!$pC,!$'Sa!|u$!$'S6^!#QK5!#P`/NQLR!#S{%f!%u1$ML!#Qj,h!#dWE!,lg%SMMQCH!#dW1KO2SM!%q[&EHQ6TQCEO4O4SMOO4SMP!$'%AC!2w^%MQ!#Yv:CK!su%R!#dODZO2SMS!#dO&K!&zD9M5!#y/3CO2SMTQCjO4SM!2_4$MVO4SMW!#SW2B!#Z,'>KQ!/xA1!uc/!t}>6O!#;U%X!tx-!tD%!#To%!/k$+!t>,O7SMYQ>SQ>TQ!/vF2fB!#8W%M5!#8W%Z!#86,QMXQ1!/vCbCjQM!0#/$!vv$!y^$[!y^,MM!y^=MQ!z9$!yM0LO2SM\!sG&EbQ6^!xV+]O4SM^!yMB!{:&SM_!yM<h!su%`!yME[!#jI$iO4QM!0dBA!~_3!%gu$Ma!#Xr-!yt'Le!{q$SMb!tX%cO4SMd!/u15fC!$#e3MYO2SMe!$#e$Me!$#e8MZQ!/vA:!t68!$#e4MZQ!#N#+!#[K%MZ!ud,M!+g^%MfO2SMgQM5!sK6!#A{$M5O2SMh!%yv&MgQ54QM5!%yv-!st&!%C%1Mf!t8$3!sq$!#Rn+2O2SM!-XM&MiQMfQ?rQ!#P7+Q1^O3!%C>+!$$z1ZQ!$$z4_!}`-!yv-!y8/>hQMNQ!ww%!}B5C!$$zD^Q!#39%!}y7Q>mQ!/sT=!#7>-!z=;M3!%FB&M!#gk'!}/0MO!#b4$M!0|m&!/ce+!#3R-Q>wQ>xQ!/qYI!~H/>{!t?'SMk!tB&!/e+%Mc!tB5C!#b_;M5!#b_$MlQMj!ym'l!z:1!#<D+mO2SMn!sP:h!#c%/MnQ8F!z9&!#c%&!ss/!z>3m!z>6!su,SMo!zC'oQMm!zC3!sO&!zH&!/r89!/qH=?4p+01LQ!/q8'!#Ae-HO4SMp!#Ro51!#Ro0M=!#R`%q!#R`H1O1!sZ$!#R`$=!#R`3lO4SMrQMq!#Rc+!,?>$Ms!#B{%D4O2SMt!#um5!/m'6SMu!#BB4!#A$&!/le4_!zAB!|'<a!|'+v!|'9!zg-SMw!zj<Q?LQ!/ia'!sN&!-4o+Q?RfCQ?TQ?UQMvO1O3SM!4x',SMyQ?YQ?ZQ?\!-0Y1CQ?^!xc$!/g',M!1B+$Mx!%WnVCEQLe!u_%MN!+vIW2^!|n%z!vY+{!vY8!wR0_QK!'/H%L!'?Y&F?Q6J!#<c%!&}LC!#?0&!#=Q9MMO!$%FG\!#=N,\!ulBMz!#=96CF!#?]%!#8='!/fHAMyO2SM|Q?hQ1CfC!%Qn2ZO!%Qn0YO!%Qn6Bp!s=,!2S6<J8Q!2RA'M}O3SM~!%RH'N0Q!/fh'MvfWQ?kQ?lQ!/c]&M|!%Z:69!sT%!#>o%!{='!/cX0!/c?%!--L%!uV$N0fW!%WU:N!3=X$!-,E1DQ!/bi$M{O1SN1fY!-+}+D!vP3[!vP2ZO!%YC>2YO2O1Q!v$/2!v$&@0QN1O1fX!/_u4!sJ$!/_u,!-+i0D!-i%%N1O!-+i-E!tx3\!tx2[!tx8MS!tn23Q!/b74MJ!||&O1SN4fY!u%63Q!/ax=fE!/au%N4O!-+/+!t9%N4O!/apS`!x2%!ta&!|1$1SN5O!-+D&N5!/ak$!#Ti<!t5He!t5-SN6!t8%SN7!#e4-N7O1SN8!#UJ1!/[90SN!+JN$!%;~=I!#<92N!#h#77!#<60DR!#<6$N!/c[H!se$DR!w2&DR!#<6222O4QN!/c[+28!#gp68!|Q'!viOf!wx4SN;!vf0;O1SN<!vf3OQ@R!,}/7[!%L#VU!/#0%!/T[1@\!wD3Q!wD8:!wD2x!wD&=!wDI:O1!sZ$!wD%x!wD45O4SN>QN=!wG,!,m=$N?!#@T&oO2SN@!wAQi!wA2SNAO2SNB!wD0!/kR$!wA0iQ@kf0Q@l!,xu4^!/L{^!|W$2Q@n!s0%!/Lv0!|X$!/Jy+NCeQ@WQNCO1SNDeQND!/+4%N<Q1FQ!/L8$Q!/&w7N<O2SNE!/&w$NFQ!,x34NE!t8/GO2SNHO2SNI!%O}&NFQNIQ!/Jl'NH!%Ne+NG!%Ne6?zQNE!/Jg&!/&Y%!tx'!,t['M!-|9Dg!wy4JQ!/JU0Y!,u21MQ?{QNJ!%O02fN!t;Eh!t;4KQ!/JJ0!t;3N!t;$K!%OY2fO!uf$AQ!/JD/!sd4O!sd$A!%OS2fP!+jZ%>!u%Ej!u%4L!/J-'fY!~'3V!~'8?!#wJ9?!sw%!':{%NN!~:I?O1QN!%+K&NM!~:4:O4QNN!~7,!2QQ6!s;%SNO!#6[Rn!#6[5!%:v-QN!%:t4AEQ!/EQ/2F!tK%Q!,tHo>!#8z%?zO2Q!/EF2fP!xx$L!%O_&2>!xz+Q!/E@Jk!xx4R!/E2'!xx5!&~?72@!xx1NO!xi&S!xiI@O1!sZ$!xi%O!xi4;O4QNS!xi,A!xi7!'#S$NT!xiSo!uv4UO2SN!/D|/NV!xl5!/A\/SNW!xKB!/<S0fQ!x#$RO!/<P_mO!#CK6XQ1FQ!/;w>NXO2SNY!#7~%Z!%N],!s3$QAkQ!/:m2NY!/:m1!t4'!,q?5U!sF$!/8=0!#4q$!,q?1U!uz$UO!,q?0!/3uD3!&ft$N[!#E/'!/k}$N]fY!,q]2!st$N]O!,q]+W!/7w=E>!sy$SN^O2SN_!s|%`!/7`'fY!,pb-W!t%$`!,qd5X!/7W;E!5DV%NaO2SN!/W^$Nc!/7='!t/1X!t/$cO!,qk/Y!v=E3!y,+SNdO2SNe!y3$!,r15Z!ssE!#_s$Nf!sv&gO2SN!63F$!/6x+!/6L'!&>f+!/6'NE~!-u}%Ni!&@-@f2!-u}%E~O1SNjO3SNkO2SNl!$<2'Nm!tb'HQNmQBIQ!/4G>!/42W35O2SNnO4SNo!u,%p!u,B!/42&NnO1SNqO3SNrO2SNsO!&ST0NjQ!&ST'BXQ!sF+!/3:L!t'%t!t\7!st+!&R[,B[QB\QNjQNj!&RG-!/2m4!/2R0Q!/2M-!#8l-bO4SNuQGfQ!,W~$F8Q!,WU1!#6;$!/-16SNv!#654!&Mt/Nj!/-4,Nk!y#&!s>$3SNw!&Mn'NrQ!&Mn6!/-&336O2SN!-[E%O!&M}0NsO2QNt!&M}9NwO2QNlO3eQBqQ!/,h833!#V<032!#V<7EzO1SNy!#XG1!}?6!1?]$N!#`D'N{O1QM}!#Vu&O3SN|!/,Y6!&/;3!sM$!&N>4!/+g1!x5H!/'65SN}!x5:<O6QNiQB}!}u$!/'40dQB~Q!/&n3!/&YPEm!#3M&~!}FB!/&L&Em!xj%SO0O!&LW1!/&73!s{;!sa%C6Q!/%h+Q!/%c5N~O5SO1Q!t8/!s5$!&Kj:!/%MMf!$5|%!wyG!-~a6S!$?0%!#kr7!-~C339!#ff<!s+$EH!,^R&QEq!,`;X!6;8$O!#uP'O4!#hpCFHQE!'gA%F@!t<8p!,i[$!$#+$O5Q:5QF?!#i3GEx!s[&6!#i6:!,^=$!#i6;Nn!#i+&FF!v$BO3!#i+6E<!,n&%O4O4SO7!#n^1!-|O,CXQ!-z='!sN&!-nR,N!-nF,SO8QC^QC_Q!-xO@Np!#6P%!#niREb!,c$'FF!xwY8!xw%9!xw+:!xwDO6!z5$!xw$!,cH8!#73$!xw';Q:=!,cE'!xw9F!$fh;Et!xfAx!xf+@!uoBO9!xf8J!zb+O4SO!'vm$!-wRAO8O2SO=!$+w$O=!-wR;No!#m-%!y='!-wR0!-ud>35!-ud;3:!z8$<!z83!-uXM34!#<$13!#<$8hO1SO>!s7,O4!#;X2O?!-uN<O!4`V$!-uN3!-u;036O2O1SO@!-u8>35!u#24!u#9m!s=,PQO:!t|4A!-u5+O@!-u58!sJ$!&G\:!-u&'O@O!-u&>36!t~25!t~9~!t~/!zh+FA!#J&$O!5MB$!u91C!-th437!va%D!-te6!sW$O!-teCOD!#o\,!t3%ODO!-teC!,Xx$!#Rw%OE!#oD'O!0v[+3!#FB2g!#X07!&<{92!&<{$O!+|U%OG!#X?HPO1QO!+|X&OF!#X?3KO4QOG!#X?+!&<{6!s;%SOHO!-MiA3=!#]j'OI!sm/OIO1SOJ!#X#1!-r90SOK!s/$!#X#<!-r1$!v`/h!v`8Q!v`1OH!vQ&L!vQIQO1!sZ$!vQ%H!vQ4LO4SOMQOL!vT,R!v?%N!vW3!s>&OO2SOP!vZB>!vZ,!%ge-QOQO1SOR!vZ3FQ!-o+825!#l^UDJ!-NL%!&D`3p!$\b%!w+5T!zf:!/;4$O!&y6%O!&y6H!st$O!&y6&O!&y632OO4QO!&y3+2U!zf7UO!#uD;!w/-A!#_d%OUO2SO!#_d/O!#_d4DVQDWf0Q!-j`528!-j`a!{x$!-hJ+O!&A|$OWO1SOXeQOX!-R|%ORQ1FQ!-ig>ORO2SOY!-R:$OZ!#pO5OY!t8/[O2SO\O2SO]!#pO&OZQO]Q!-g~'O\!#pO+O[!-g~9OY!-g~1!tx'O!-g~=3?!wG'^Q!-g~EO^O!-g~E3@!s{'_Q!-g~EO_O!-g~7OUQ!-g~EOUO!-g~:X!ti6B!ti'!0t{'!-g~-!|x-20!|x8Y!|x:!$y&$Oa!|x&b!|xIYO1QOa!|x'a!|x4TO4QOb!|x,!0[L6!s;%SOc!|{DF!#5++!0O@/Od!|x5vQ!-dk0!$[?$!#oIn!0gE$Oe!-dk&!-d`8O`!#oL'XO!-d`C3C!xM'f!xM+!-d`,!xM/1!xM8Z!#:M1!&[T%Og!x>IZO1!sZ$!x>%!&[T32UO4QOg!x>,[!x>7[!#68GG!u`'hO2SOi!x>0i!x>5!-b#/SOj!wxB!-ag6OfO!-agO3E!#Be-kQ1FQ!-aI>OkO2SOl!#65%m!#n^,!s3$Q!-`w5Ol!-`w1!t4'O!-`w9OhQ!-`wHOhO!-`wC3H!wI'n!-`w9OnO!-`wG3I!sp'o!zu+!-`w:Oo!-`wN3J!t$'p!t$+!-`w:OpO!-`wB3K!xA&!-`wH3L!sU'!-`t4!%gCB!#Tk32!4xO'Oq!#U$+5O2SO!2dQ-p+03<O2SOs!$\k$Ot!#V}DFe!#vM&!t0'u!#\a=!/Zp+3;O2SO!+_T$SOw!s>,>O2SOx!u@;3I!t6+y!2#k,!sG-!2%B'OzO!#]AF!s_+!%hN'O{!#Wc:O!+Yg$O|!$G^C3MO2SO}!#Ws%SO~!t6,=O2SP0!vu9Ff!#Wn&!sU+6O2SP1QEr!#W{'P2!#V%1!-_t,EQQ!-\r'!sN&!'La-O}!-K5$P3!-L67P4!sy5O7QEZQE[Q!-ZMSrQP!%N|$QP0!yg%P5!#]fS!0P=$P6!y|2P7!#]f={QOs!yo%P8!vg,?O2SP!2?a;3!+Jk&SP:Q=Q!xY&!yTD!|N&SP;!yJ<!1[F$P<!yJENO2SP=!yJ'P>Q!{n:!vK,P6!#^B6!uJ+7O2SP?Q!{p'!%Wn3!-ZdBO}!-Zd$EdQ!-Z=3P4Q:}QP3!-Z=5EfQ!-Z#+P3Q!-Z#4P=!-Z#DPO2!-Y|;!%W2EO;!u~,9O2SP@!v;2@O2!#e9X!,2H$PA!zQ1Q!$rBDP?!yC&BQP!27H13BO!-Kr<MO2SPC!sb&DQG9QO{!#52P!1n='P!#eo;P!zf$!zcEQO2SPF!zc&!t0,A!u6:!zj-A!zj@:O2QFG!zg/Q!-YMXO!yN&SPG!%S~$!-Y5L!058$PHf0O2SPI!-Y2F!v%$1^O2SPJ!%W}-PHQ!-Xi&!%Wa%3!%Wa%3R!#Gv2@!#Gv7!&1$9!781%P!0x5$SP!#[TIiO1QP!1?T$@QPK!#H,3dO4SPMQP!#[T,!%wu$P!#[T3!&1$&PO!#v,5!-Xf,Y!zz&!#Lb,!%YhFPP!w+-!vN%!v~%Q!-Xf3T!-Xf&P!-K4%!s;'O3SPS!-Xf5Y!#3>D!z}+!#:[-!zh0D!#3?ZW!vU%T!#g4$PU!#3BNOv!tT2CO2!#3I1FO2SPV!ta8p!}o'W!~e&XQ<nQPE!#;&H!-eo$!&&sC!#6`%!#3MHUO2SPY!#3M3E!#3MDT!#3M6OxQPB!#3C0!-X_9QFJQ!-T|0V!-T|'Vf1p+02G!,q>7d!s2-!s8+!,{t,PG!,zD$!#3u:PI!,{t1!#3V-PJ!,{t-PHQ!-Te&RQ!{v-PQ!sL%!-Te$PRQ1xQPSO1!%F{+PU!z3/!-GO+!0+-+2SPZ!s3/[O1SP\O2SP]O3SP^!so6!{0$!{&,!wF,SP_!s3/`O2SPa!%GnLPUQPU!#4A&UO2QP]QPa!%H#qP\QP`!%H#QP[QP`!-SFJPZQP_!-SFMW!vh-!%7G,!~|%!$-+2Q5D!-SMC!#9A-C!#9A7l!#9A9!+c;$P!0D&%P!0D&H!st$P!0D&&P!0D&32gO4SPdQP!0D&+!&4Y$SP!0D&2!&4q%2SPf!%9W-3[!#Z1,!s6&O!&V6n!&A9%nQ8|O3SPg!-SX5G!02g$SPhO3SPi!&V`NPj!tm'!#ZA&Fb!#8A%k!-SH'J!0W[-PlO2SPmO!&W,0Pn!-SJ'_!%YU_P!5;c$@!~y9X!~l,!s0,!s4%!-SOE!/qc13!/qc8!#8E'VO!$=',!-SO<J8!sA4!#Xi,YO2O1SPo!-M;~+04!+M\$!,c\>!-SH$h!-SH~!-SHv2B!#@'5!,K=$3?!-SCJ!/yZ13!/yZ8PY!$%H7!tJ2ZO!$S]-!y+ZX!y+%p!-SA~+03oQ!-SAZ!$V;-p+03g!-S6~!-S6uFgQ!-P%/Q!-O|3mQ!-O|3m!-O|1!0W,&!-Oy$hO4O4Q!-Nt03Hp+03!w2$Fp+03E!#3D+WO2!+'<$p!+V1%3@p+03?p+03>p+03=!wC<Y!#5$$!#Dh+p!-}P%3!#Ux$p+038!-N~/d!#Cp0!#D&8!-5HB!s-$oi3I2m!-DQ$I!s8$!-Eq~!-EqFNqQF~p+035!$%[2!'Nh72!2`u1F!1\G%P!%4zILO1!sZ$C!sc%!#>p3GO4QP!%4w,M!#r:6M!#r:0!#>K,!--o+3!~h$!2`ZR!--o239QO8!--o3!sU$o!s+$!6r:$!-J~~!-J~U_QMy!-J~0L}!-4?$2ZQ!%:@$!%8~$MsQ!%8d7!-Jq,ap!/M%$!t\$!ve[2^QMY!ve9di3J3RD!uL%J!|5&!|y;!#N'6LU!#Lx$!&4-:LX!#N'1!&3_-LY!#N'-!&3G-LZ!s]/!&3?%!&1y,L!-Kx$!&1g+L!-KR$!s4'_!-Jy4L!2kX$SPr!s7'a!&1j-G8!&1=+Pr!-Jt%LbQLc!-Jt5ZQ25Q!&,U&!+:S'!&&k-O4Q<\Q!3=}6WO!-De&W!-De,W!+z?$H!#RPI!#5ROQKI!z>&!$]M/fz!#3i61d!#Kj81!69z$P!+Xq%P!+XqIdO1QP!+Xq&P!+Xq4_O4QP!+Xq,e!#3x5!s;%!#3xA2Tp!0Pm$!v^%!s+$!|9VQQKu!|9:!s2$!%0[$o!s2$!-X+~!-X+[5Q!'t~+!'t_,!':3$4QICQGRO!+@M-!uc3!+KC7!+BT/3x!+BF7P!22:/2!t12!-K9922Q!+Iz+!-Jt/21!sh2QGWQG6Q1s!{'0[!{'8E!{':E!{'%v!{'&w!{'IEO1QPv!{''v!{'4@O4QPw!{',F!{'7F!{'<!,84y3l!,84,!,7_B!t{%1sO2QHU!4g@+!s+$!$^q0P!{,%!|XD2QH{!|X83:QHYQ!-L8&Q1sfKO4SPy!-L60!|}%;!s+$!-L$/p!-I}'!-KqCdp!-KjF!sL%!-KeC!s+$Ap!-KYP!zq8!#m}4f!#mz6f!#mw%z!zk&!/t`E!sn$Pz!zh'z!zh0fdO4QP!/tZ%fj!zb3!s8%O2Q!xOJ1WQG}!xO9Ci3K2J!yS$3K!vB$!/7s$e!-Jf<!sR$Fi3L3H1'!sY$Lp!-KAA!sY%Q4T!-ILA!-IO%O1SP|!-IT-H!-?b6!-IW$1SP}O3QGKO!-?WGH!#T101G!#Yr?!-=`&!#T;2!#[Y41!+6A$!-IM$1SP~O!-?^TP~!sY/!sA4!-?T14tO!-?J~p!,7}$!-?J\!-%j$!-IC$1SQ0O!-?Q7X!-IH~!-IH}L!v9$vfy!-8e0xfwfv!-8e$u!-=]2Q2zfl!+lX%D!vX&4[O!-=I3!-Sg%!-8m7K!v04!-I66g!-I1$Q1!|M&G!|M4gO3QGI!|AIG!|A2F!|AAE!|ALJ!~A&!|5R1g!|5<!up&!|50\!|5~!|5%_!|5_]!u{8p+01W!-HT~!-HTtI!-HT'!-H]/GQ!-G4+Q2O3SQ3!-HbAI!-EC%!6x30Q3O2O2Q1|Q!-EZ-J!xY&!tB1HQ!-Q=0!wv2M!}r&z!}r1yfxfw!}r%v!}t3Q2zfm!}r&EQ4a!}j3!-^U%!}j8L!wq/!-H2<L!um4M!uS8K!uS2!-H:'NO1!sO0L!w@/4!-HHDNO1!tQ0!s=-1QQ!7bO+!sg,GN!sU5O!sU$!tS+M!t|-!wO4!/Ap$vp!,NV$!wR/~f}f|!wR%!-%f%!-H1+!5JvA!wy'!wR8Q!wRE!u>&Q!v+9R!uU1PQ!-Le3!sO&!2a-$Q5!tD%!-LmEQ5O!-Kn,QO!-IB+Q5O!-L_I!tJ&!$dv$Q6!sw/R!sw/6O!-L`=WQ25Q!-,K@!v\@!tS&!0zM$!tP-T!tP-!sL+!2YO%!t\-GOQ!-K5'Zp!,Qf$sfSf[f<!&Xr0!sG$!-K55Y!#8g&!#6Q%!,@C2!#733p!29R%2SQ7O2SQ8!&Rl$Q9Q1!-Ji<\!,@cRQ:!&RW2Q7!&RW&!sB&@QQ7!~M$!tB;!,@ck[QQ!']J,!#`v$!t_$!,@c&Q7!,@c6Q8!&D@+Q;Q4~!u:+6!u'<[QQ;!u'Je!sk?9!skL!&2R$Q8!&2R$Q<Q54QQ8!,@c<[QQ<!t''!&D-$Q=!t^0Q=!,@cW!&OL$Q>!#=u,4SQ?!&DG5Q!-IO'!#p}&!&DG9!|D&!&Vd$Q!|e$Y!-I5&Q@!&DH0!sR&\O1!-I3+!s:-!-IZ3]Q1sf@!-IZ']!-IZ:_!-IZ=^!-IZ=`!-IZB_O!,Aw:!sG&aO1!sj04!sj1!t6,!&Eb21a!-JK1a!&Eb&QA!#TY+!-JK1a!sR-!$3;,!5Mu$!&CZ-2O4QQAQ!-JK-b!&Eb5!s;$!#vL'!tM&B!tM8!sl-!-J?'!-z,$!&EbB1b!t;-!u+/bO1!&Eb2!u-$B!u-+!tC&!1tg$QC!u6/!u9+c!u90!uC3D!uC9QC!tm$d!sj,O1SQE!uDC!t^,QQE!uoEc!tq-!uo/!86@$<!uq6DQ3=QQ1Q3>Q3?!$34$Q!+G--!-M$-!-Lm%!-Lv-QGfMO4QQFQ!5K1$9^Q!5Ji+Kp!,]9%!$6R,!5#n$!#b--!'RlF!-KB~iQ1@QPh!-K4~!-K4KQG!0P/-5tO2SQH!-K2bQI!-K2=l!,D|/\!-K2VM2H!#_4$M!s+/Q!&M1'9IO!&Ld&9I!uU/!&Ld+!&L^%Gi3N2H5!s2$N!s+-!&N+$H!&LvAQ?!-K/9^!#H-%L!,s{Hp!,uK0p!,pW5p!,sm4!,sMB!#Dt0!,sM'!,DxMH3QGp!$K=$7u!$Op:7t!$N$$QJ!,E-,:!t%8IQG{!sS&KQ7:!+cA%!--~&<QQGwQH!0>'HG!$P4$SQL!-098t!to-!5/C%Q!&2#:6!30r%8h!t43!$NP$H\!$N;&G|QH@!$N;/!-?+0!,wR,SQN!-J#=]!,E[&\!#Ae%O!#AA,!-J#gH@QG!'LH%8h!$hc$QP!x,,QK!um$!wt&!'M80QL!x]$W!x6/<qQGtQ!va%SQQ!wfE!yN%SQR!wf8H1QQJ!sr%S!wX67:!wX%:!-529H^!wX+!yH%SQ!4kj$QUO4SQV!-IX9^!%FO3QNO2SQW!%FO$QW!&LH8QOQ!,G=:!t98!&LH4QOQH\!xP+!&Db$Q!5pw+QH[!$[@$QXO2SQYQH\!sK6!#J'$!zK$!&LE%QYQ54QH\!,G=/[!&LE6QXQH[Q4|QH[!-IXM_!#3%8!y^2!,G=+:=Q!y1'QU!|/8^!#_#00!-IX;_!tFE!$\9+!tF&SQZ!tIG!-IX5!s_%!s2&!zO-7hQ:1Q!yr%O4SQ!6<l$!-E&0!uI-!-IX\HIQGw!{8%:1!#6h1QL!ua,SQ\!0Y_,!sE%R!~?$W!}~/=7!|p/]O4SQ!&WjB!#33%SQ!&Wj86YQQ!&Xa$Q!&QX,7{!#883!$]]2!#NZ/!5,S$2SQ!3']'!#3[%SQ!%W%%SQc!w&6_!yM-!&Nv&!-Iu>_Q!wqA!-Iu5!xq;8<!xq/!s{$!-Gn0!xn/!-Iu=!uN&!sb1!uN7!-IuE!6{Z&!xC/!w]/8<Q:5Q!vq%SQd!u,8!tI+!-Iu;Q\Q8ZQQ!&Kl%QdO4SQe!sp%]!u;:SQf!-IuDQ\Q8e!s~0!s{%f!v8<!vd-e!sRJQf!-IuUQMQG!#@\$!{=$!}<1R!}</!6Fl3Q_!}o$WO4!}V,=N!|E/h!#;zDw!$hM<7:QQLO!#@N/8<!#=O2!#;f+_!|n'!~e+O4SQi!w18`!zC7!-IgFQg!y7$!uO&!t+'!,}f0!t'5!-Ig[!5ki&A!#G$%XQQa!->E>!5lP1!#G}6!-Hv%!->T/_!-Iy$`QQf!-Iy?!t,/!tq,!-Iy'!#IF<!u=F!ti,!uH0_!-J6+!/h4&!-J61`!-J66_fX!-J61Q1QQFQQGfGO4SQjQQF!$0;/r!$0;6!51M$Qk!$0;$Ql!$0;ErO1QQ!37A$@QQk!$0;0mO4SQmQQl!$0>%s!t-%n!$0A/!s;$O2SQoQ!-Ig9Qp!-Ig'!u?%!sz%QnQQoQ!-Fta!sw6!-FMCQp!-FMEK!-=s3!-=V4!xg/!->|-!ym:!->&+!{40`!-Fb`Rp!,nc+!u3'OQ!-FI-!#R&%!#Q}'!uP&F!uP&]!#>G8!8k#8p!|<6!-;+7!8k6-3Q1|Q!->Y1!->q&!-=Q+dO2!s$%SQq!|'$!-F_?b!-F_2QqQ!-F_F!-2f$p!vR$!vM'P!-F_/!-=[2!vM&G!vM&^!vM9d!vM<!xy3!vM8e!vM3!-B?0ep!-B#%Ha!#tF4g!-F`J!5|a8!-F`-!5|ao!uX1g!uXA!-CT&!yA$!-CW,!5wM%!sW5i!s'$O!-FD0!s;+Hc!vF5k!-F:7!-A`$!sn2!-AP$!z\/l!tT+!sJ'm!s'$!sJ/m!tB5o!-F42o!s'$!s\-20O2Q4!-F-@!,{G8!-F--!,{GC!,{#N!x#0!$KJ-Q!-F-323!-F-C22!$G1$!-F->!sJ5!-F-523p!,Vw&Ia!uL$!-EDBIa!#|Z$!-ED-!sg'!-ED:!#<g'\!#i:$!$Ml1H!#<g0IW!#<[%r!$M]HHO1!sZ$C!sc%!$M]3CO4QQr!$M]+IO!$M]5!3Zk$2Q!-Di\!#3'=!-I>$p+01b!z&+a!-Di/!-BP%!$#m+!z&%X!z&&o!#5w72!0rH$QsO2SQt!zJ6!{$3!-Di52!'~;4!-Di?!u\T!-Di-!u\D!u<N!-+a1!+$R6!4Ew$5p!,D/$sfnfvfW!$'^3!,Bu$I~!$'L=Qt!$'+%uQ!$'+<27!$'+Sv!$'+3s!$'+'v!$'+&s!{f&!tB9!$'+j26QQtQ!$'+4s!$'++s!$'+7t!$'+,wQ4~!u:+!$'+;26QQwQ!$'+a26QQuQ!$'+Qt!#hE%xQ54!xC$!4BB:6QQxQ!$'+0y!$'+0y!$'+B=!/Pc,SQz!4Ay6TQ!$&gN!1by%Q{!{6$!-DT&Q{!$&g627!$&g$U!'H]-7!$&g528Q1sf[!'HZ'8!'HZ::!'HZ=9!'HZ=;!'HZB:!$&gA!1TD$!$&gB!&g|$!'IK1<!'IK1<!$&g'|!$&g:2<!sR-!#}p,!4Pi$!#}l3|!$&g-2=!$&g5!3Wb$!$$J1}!$&g=!sW$!'IK'=!$&gG2=!t;-!u+/=!$&g9}!$&g1!&]k$SQ~!$&g6!3Z,$!$&g:R!4H>8QQ~!$&g-!t/&R1!$&gH!tA$R!uoF>!tq-!uo/>!$&g:R0!#?w/hO4SR2!#?z5!%~51?!']6%R3!#?zHTO1!sZ$!ta$?!']64OO4SR4QR3!#?}+!+9P$R5!#@$%>1O2SR!4I20C!$'j02C!$'jV!-HN~!$'j,!-HN+R7!-HNz!$&P>2G!$&P/w!'POY!$&J9=q!$&J'=q!$&J@p!$&DYz!'P<99!#B]9!6M<+d!#B]'c!-H`/!#L\%!#Bg'!#B]%Z!#B]$21!#E;8!&Iq$R8O2SR9!#B}5Yp!-ll0!#B}78!#k>'!$&fL<Q!4N4&Q;!-H`%R!0Fr,=P!-H`<=SQ:!5Bn$Q>!#mM&KeQ:;!4n&%SR;!#hf:G!6148:?Q=!2HM1:@Q!4pB9QR9!#hX&<G!4p6'SR<!#hX%!-?f08!#m`,R=!-HR=8!#@V%R9!#@V$R!$Bh+!$%ui<q!4N-&!uQ$!w9$!+%T,=SQ!6/a;G>!wl$W!3vh$!w9&`!vV,SR@!w9;>9!w9'SRA!w<1QQ=P!w<4!xA+!w<2!z}88!#\3$!wV+T!xq+BO4SRCO4SRD!-J/99!$%p3R=O2SRE!$%p$RE!$%p8R>!$%p;!t98!$%p4R>QR!+q<+!$%K$R>!#HJ+R8!$%p$RFO2SRGQR9!sK6!#Ho$!zI$!$%p%RGQ54QR9!$%p-!sq&!$%p1RFQR8Q4|QR8!-J/M:!~39!yY2!-J//!y+'RC!|&89!#O=5!#5f3!t@6!#3-0!%^}/!~Y'R<O4SRH!}G?!-J//!sQ'r!}r:!-J/M!v/2!tm1@O4SRI!v2'SRJ!#Tb49!#se5!-J/E:Q!ss%!-J/1!st+!-J/5!tW%!u20A!%`o2!}X,R!/Ga$RK!t4$!-G]0!u&-!-JYP!s+/=7!4]a&!~c$!/O90>!%dU<>9Q=Q!#4K$G!yF'Ka!#3e+O4SRL!#4K9G!#4K+M!uq04y!0Vm%!#4K/!#5S'!s+&!#4K?9!#4K1N!#6''!s,$!ve6:!xi4!-L3@:Q!wTA!-L3/!sQ&!-K`0!x#0!-K`?!va5!vP2;A!vP-!uY,!{C1!uX5DQ!-Km$!-KM0!-Jy=:!-Jy;:f0!-63G:!-GM'ROO2SRP!#ZS'R!tN+HQRQQIIQ!-I1F;!-I1<;!-I1J;!tb,RO2SRS!#Zr/!-I1?;Q!-H~;;!-H~=!t1+!-H~J;!-AL'RT!sw@!-H~3:!-H~-:!-H~=:!-H~':!-H~7!1'p$!-H~:!#O_'bO4SRU!#O_5!18a1JG!#O_%V!#O_HNO1!sZ$C!sc%!#O_3IO4SRWQRV!#O_+!18:$RX!#ha2!1hh$2SRYQ!-E~=!-Es,RO!v^-!wM&Z!&w''RRQ!-Es:<!-Es;RSO2QRT!%5U&3HQ!&vt-RZO2QRPO!-Es-:!-Es9:!'NJ2!&^112!&^18=O!,~^0R[!-EiG!sM$O!-EiB!xo%!wU%RXQRYQ!-ClB!-Cd13HQIdQ!-CF<9!-CF<9!-CFJ9!-CF,R\O!-CF:9!-CF<9!-CF>!sy%IhQ!-Bt69!-Bt3R]Q!tS/!s5$!&v0:!-B^Jh!#cy%!wU6l!wU6!#S>%!-?,4<!#=U5!s+/=N!4th&Q;r!#>|1>9!#>|=GQ>`!#>|%!#:~&KdQ:J!#:l%!#LF;@!%{Z:!0p=$!#>v/G!-7}N:!#>v1m!#@V'O4SR^!#>/$!-@Y/;!#>/'IrQ!->_'!sQ&!%H_,RR!#QD-_QIxQIyQ!-<t6;!-<t1!#3f$!&tAF!0th1!w>6!0tE-G=QI}Q!0sg:!0sV1;A!0sV,!0rd,!-:tAR_O2SR`!#O=%`!-:tD!vW&!-:t1!-9-3;!#5K27!#5K16!#5K8Z!#5K1a!-8|<R!#|~$!-8|4<QJ7QJ8fuQ!-8a-<!t`38!t`27O!%5H>26O2!tj2b!-6o&!-8c7!sE$O!-8c=<!,bo'!-8[,=!tt3!1B%128!ttA7!tt4c!-8e?!sE$O!-8e>=!-8e1!sw%!-8e%J?Q!-84$!#?E'g!$$w$!1'&-!-5%7JEQ!#hM$!#g3$R5QR!,wD<JIQ!-0#6w!&e5UJM!,lu%!&i@'!u1+k!$'&7W!#AM1j!#AM%d!#AMHWO1!sZ$!#AM$j!#AM3RO4QRd!#AJ+X!$'&,@9O!,s$<JSQJTf0Q!-'L3z!v4WWeQ!-&v%JdQ!,~}-E!,~}7!,}M5E!,~}<F!,~}7w!sj/Jp!,~p4G!,~p7!3zJ/Jq!,~c4H!,y0%[!,~c:W!xd0p!xd%!44C$@`Q!43r'!w96fQJgf0QAS!3qIo!&_B&J6O2Q!,{Z0Jr!uC'!uX/I!,{M@c!uV0q!{<8]!{<1@!&gJ%Re!{<I]O1!sZ$!{<$@!&gJ31XO4QRe!{<,^!$3@6^!un'!,x96!,wv-Js!,wi1JnQ!,uv8M!,uv9O!,uv8M!,rr,!,us/N!,us+L!,us5N!s^/!,tw&O!,upBU!,ty1O!sl'!,um6P!,um@!3_\2P!}4,!,uj/Q!,uj?R!,uj8R!$%z$Ff5fp!$2T0!,uh:!:Nq$!%765!,uK+|!s]6!%<,$RfO2SRgO3SRh!sT6KRO2SRi!,u4M|QA!+Y_&A|O2QRgQRi!&;DqRfQKR!+\EWSO1QKRQKT!&9_+!}c+|!}c8h!}c1AJ!}c&j!}cIhO1!sZ$!v/%J!}c4cO4QRj!}c,i!}c-KVO!+[&0W!#|x1W!#|x2!+i61[!&6__RhQ!%=h1A~O2SRkQK0O2SRlQ!$9M'K2!$8p-Rm!$8p2A~!,r`&RmQ!,r`H!%B@$RnO2SRoO2SRp!#Pv-!,r`4B!9Xa+4SR!9<_&!,r35Rp!+f5'3QB1O!+f5=!,qu$RpQB1Q!,q^4RoQB0!+e{/!s8$!yA+!uJ+!$-Q'TO!&E=-RrO2SRs!sY%!|mJRoQRs!|\snQRr!|\XTO1!sa-!$/V<T!uv-!$/V-T!$/V&OBQB0QB0!sD&B0!+ex&!}S+}!}S%!,/?5!,^W'!,^E0!+cu1\!+cuhGS!,o6,GS!y^-!z<,!+c_'!$@='Rq!#]a-!#v$1k!,lw+RtQ4~!|;+!$?q8f3QR!$A%,!$?nUf3QR!/^CL!#~;%k!+Ai$RuQ54QRk!,l\;R!$@m'!$?h$Rv!tX0Rv!$?hB!}~1w!$?h5B3!#Zj2!$?h@!$4Q%xp+02S!,l`&Rx!$?h7V!#<l$t!$?h-V!$?h6WQ1sfz!$?h'W!$?h:Y!$?h=X!$?h=Z!$?hBY!$?hB[O!$?hF!'+o$!$?h0[!$?h1[!$?h&Ry!$?h;!+q>-M:!$:^3y!$?Y/\!$?Y6\O!$?Y3Rz!$?Y>\!$?Y-\O!$?YG\!t;-!#48-\O!$?Y7Rz!$?Y2!4Xg$R{!$?Y7]O!$?Y>!$CE8QR{!$?Y/!t/&}!$?YI]O1QR}!uoE]!tq-!uo/]O!$?Y:|!#6~-p!-bX%QFQ!34_$DAQ!349,p+02b!#@'1bO!$=}~!$=}=!$=P,!,lep!%B?>QHQ!,l1`!$>R=f!+g~2W!$>UpC|!$>U'C|!$>UwRw!$>U9!0U36!#e?/=Q!3QL%QMT!#j[2\!#j[<?eQLR!#j[$C!'^i&E:QKbQL!6&=%SR!,`|9C!-{];!,>7$SS!,`|0Le!sk1!#ja0B6O2SS1!#jR&CDQLPO4SS!,]'-!,jN7KmQ!,h|1!u#/S!,Tf6Gs!%<8$LeQS!,^39!,h5-S3QKwQKxQ!,fi;S1!#>4$S4!#=k,!$=ID!,fiELPQ!3co%!v^$!xF0?e!xF=CN!xv$!xF$!#kq&ELQK}!,Bt'SS5!xF:j!xF<\!s_%6!xF0C!'e9A!#p%/W!#p%0CJ!y~$SS7!tc'8!,e'5!,f;5S3O2SS9!#m%$S9!$=@8S4Q!,f;:!t68!$=@4S4QB7!xB+!$<s$S!74W3S!#:d/O2QB7Q54QS1!,Ay/!''3-!$<_H!&t^,!ws/!wF/>hQCFQ!v]'!{+3!,f9E!#3_&!|CD;A!',o$S:!|F/SS;!|I<QL<Q!,bW'!sN&!,bW'I9O1SS<!,WF6SS=!}>7QLGQLHQ!,`<:!v@;S:!v@3!,_qGS<QLLQ!,_J3S=Q:}QS<!,_J5LNQ!,_4+!#Ug'!/YB11!,OB$4O1O1SS>!/YO%S!77F$S?O2SS@O2SS!,0V&!$#00f6!$5Q7!s=$!$$;Bf6!/Xu0!+\D$SBO1SS!$4#%SDO2SSE!#WF'SF!#WF231QS!,qM$SF!/Xj+S>O3SSG!#T}%J]!sP'>O2SSH!&N%'J]!{P$!uK47!$6<8!s>%!uMD7Q!u5+IO2SSJ!$66H!;3N'J]O2SSK!tO9SK!$6;:!t6+!++[G7QSK!ts&L!st@!$68/f6QS!$65$f6QSK!$626f6!++i$6O1QSCQSK!$6+'f!+K;$!$0$$SKQSCQB`QSBQJ]!#F/2AO4SSM!#`b5!&s@91!&s@$SN!#`q$S!3LuH!st$S!,hL&S!3Lu31gO4SSPQS!3Lu+!49U%S!3Lu&BbO2SSR!&FL6!/Wun2GO1SSS!}J%T!/Wu5JZ!sB%U!&rwG!v6'@Q!/Wu$SSO2SSV!&rk$JZO2SSWO!/QZDpB!$8rDSD!yC'!z+&X!$8o'SIQ!+0t78!|N'!$8l3SJO2QSL!$8l9SXO2QSE!$8l'!tD%!|T,!+0t$!/8F3T!#~i1S!#~i7LV!+`20SYQA^!$8f-SKfJ!#~g4!sM$!$8f4!|#%B`QJ]QSBQ!{Q%!z$%SQQ!yfsSUQ4CQST!y2RSWQSV!xu]!$:`-SH!#_,6?p!#7b%SSZ!/B,%!s6$!$:{5f5QSZ!#5h6!s>$!#79C5!yi,SS[!$:r7f5QSA!t0:A!t0<!ss%!/W44S?!y<%\!/W1+S?O3SS]!$;;0f5QS!%\a+IAO5SS^Q!tq/!s5$!/W-C!{O/SS_!$;N5J!1I@'!#_b'+01G!#_b%!z@f!/W1[!#4c,!#5lDSU!/W1aSW!#S9'SW!#S9,!/W1I!{S6!#SG@!wS$!#SG6!#M50!,n#-!,ma14SQ1:feO2!,eJ'!#E-+!,i|-S:QC>Q!,lE'S`!#Jm$!&en+!6V$'!/V]BHQ!/U}7Sa!,l8%Sa!#9d$b!/U}%!/Ub$S?O4SSc!#H,&!tM%!~K&!5yJ0KqO1SS!9<G+2SSe!$>P'S!1jf,SSfQ!,kU-SbO2SSgO!,kU1DO2QSg!,kU2Sb!,kU@!ty$O4O2SShO!,kU,!s^$ShO3d!+5'17!}b1!#:_%!$?h@!,kZ=!xF%fO2!,ka5!,kB-S:QCPQ!453&!vt$!#3w$L!7H7%Si!$?S?SfO2SSj!#QP%j!$?S8S\!$?S+!x%&!s}/!/SI-S\!#3u,!#Q9&\!xX&SHO2SSkQSK!s@3!#8?%!3<k$SkQS]!#8B&>!$g53SHQ1!/SI,!s[%SSl!,/|%SlQSHQSG!,71-!+yx+7!#=x2!4NXEBs!#=s/m!5^n&!$A64S!'82%!+2T08!#L9+!#B'$nO1SSoQJ8fM!+2U+8!th3!4'0EC!th1p!#?]%J:fL!#?U5p!#?U-!+2;28QSo!$A1/f9!t_3!4&HECy!t_0q!t_'8fM!t_6q!t_1!+1T19QS!$@t/!st%!$@t:p+01F!#iA$!&y04!/Dz6!#:QB!/Qrf!#B5'!/Qr^!yJ%rO!/QrV!#:04!t%&Sn!#ry$!v]/G!#lx%6QD5QD7Q!4$4'!/P5~!/P5GST!'@/$Ss!/P5g!u53!/P2'Sr!$'O,St!/P2K!+{H7V!+w'V!tU%!1Rm,SSu!5\d$!/P/4SS!#6,$n!/P/+SSO3O4SSv!/P/+SnQJ]O3SSwO1SSx!$H34p+01J!$5;625!#SW825!#>0$y!#SW%z!#SWG!st$Sy!#SW&y!#SW220O4QSz!'0#+6O!$5J+DNO!/O~~!/O~d!~H,!/O~[!u>4!/O{/SrO!/O{I!/Ox$Su!+|'%!+~Z2Y!+4o^Sn!/Ox$S{!/Ox-Sn!#<q$|eQ@WQS|O1SS}eQS}Q@q!sY%Q!/=/%[QD\Q!/OU7S~!+5@&Sw!%`7&@QS{!4%K$T!5\V$!+55&S|O2ST1O2ST2!+4z&T0QT!5xI$@QSuQ1DQJ!/yD,ST3!|J,JZ!#iv-ST4!/={/!|?$!/OJ,T4QT3!|q&!s`-3O4ST5!/OJ'T1!+6:+S|!+6:6SnQS{QS~!+#o'!v8+S~!+4@'A!s<$;!s<%!$OB'M!+4@1A!#=C&!+5{1B!sd1!$O<%!sd3B!sd,!+5d/C!sd1!$OC%!sd3C!sd,!+5d/D!'A;%9!sl'!$GF%!&ec$M!#3x2O!#3x$!,/v$N?Q!,/\'!/O/~!/O/U!#Xh,!#Y=?s!/O/W!uR&!/O+-Sr!|f%St!/O+;f0QNT!+5{o!-UL$2!#>U%!#3D$IO2!+6$1D!xi,!xY%!xk+E!$R]%!xi1!&kP$!xi4P!#?N%qQDpQDrQDt!xi@!/MJv!xDQW!#VJM!/MJ'SV!#VJ+V!#VJ,!/MJO!x-<A`!wr0C!wr4E!wr,!$TV%SvQSx!#78HAeO5ST6!+6C&!#78$T0!+6&,!s3$!#6l+T3Q!#6D70O6QT5!/MA2!#5`$T6!#5`4T6!+6Q5I!#4F+T6!+6Q&M!+6Q5I!#L2'!+6Q-J!s<%fM!+6:2J!sU/zQ1CfK!$V-'!{/1!&se$M!+4y-K!sc'!+5{3L!$U}%!si1!&tR$!si0L!wi,!+5d+M!s;+!+5P3N!t~-!+5<1!0\76!s+6!'p0+2O!$$c&!3k%%QEB!$'71CI!$'7=gQEx!$'7$!3jn9p!3tP$!t&%79Q!3j@&ST7!$'O8EA!+d5;F!s_%8!#XE/E<!tF8!#VO%N[O2ST!%F8'E;QE:!#<~&!#Wg$!#\C'!3kfC!-dp9!4fV-ST!-dY3ST!-dI&T!-dI$T<!-Kb;T!-dI0!sA/C!$L|$3!05d$T=!$2Z/!vj/!v=JN\!v28ST>!#_y7HQ!#_q+ST?O2ST@!vW5!-LG1T<O2STA!#_p1SeO2QTA!#_p2T<!#_p@!ui$O4O2ST!9f6/!s^$TB!-LGJ!3w+-Cg!{@7EC!3f{+EEQ7t!3fP'STC!zr3!3t41;A!3hq%STD!wM1!|+'>{QEK!{l+!zC&!vj-!+3e4!,hf&T9QIgO3STEQN!&J3&T!9gh3!{R$!'_V$QN\Q8FQT9Q!0E{%Q4~Q!,4>&6!%<H632Q!xn&!xL7!{}4!-n513!s%1H!s%=!#gk,!-n4-!s$=STF!s95G!|f'!5An$THQ!9e++!3tS,!sa$!|c&!9dw/!u25X!tH7IQ!9dX$TI!t5%JO2STK!}6&!vM&!,|w,!{s<HO2STL!{s2T@O2QTL!{s4H!{sBK!{s+M!{s0HO1QTM!7Kj;!{#/!z`;!#3/2!&?#'!zv4!+;\A!#hO$T@!9cf+TJO3O3Q=IQ8oQT?Q=H!vw$JQ=MO5!$3I%!$ib$!$L-$3!'?2$TNp+02nfFf5!#WK$!$ioAT!3z5$!-Sj:E9!-S`5N^!$bD1!tP&!xs&OO1STPO2STQO3STR!s\6!$OQ,31O!$`Y-T!3T\-TTO2STU!$`cLN^QN!:j\&N^O2QTQQTU!$`tqTPQTT!$`tQTO!sZ-!$Q=>!v,$TS!$Q=C31!v]-!$Q=,!4/-$O<!-TF-!#Jg-[!#]L7F!#]L0N!0-I%T!%A'H!se$N!0-I&N!0-I32AO4QT!%A$+!<Sb$Q!$vF0!<Sw%!$km/35O!$Rh/!3tI$!#L\/PjQ!'{N,9!$km_TR!$=++Nb!%~1$T!:yl$!$kb&!#Af-1!-F{/3!zo$XO!&;w$!$;g&T!2ML3Na!%}y&TYQ?r!,Do$Q!-US,Na!sM&!-US/Nd!wK&!$bc45!-USZ!u1+2O2STZO2ST[!#Z|$\!$;i'!$my-!$FU+!~[6!4k1$T]O1ST^O2ST_O2ST`!tg/!$n%25QN!;#x,STa!$n%:4QT`!$n%'4QNeO!-U8C4O2STbQTbQT`QNeQ!-U8$TbO!-U83T_QNd!$n;/!s8$!$n;7!#4c'3!#4c0!6y%,STdO2STe!si%!#4fIT_QTe!#4Ur^QTd!#4UR]!sZ-!#4U?3O1QTc!#4UD3!vO-!#4U-3!#4U-QNdQNd!#3F&d!$nq2p+01]!#4f7H!#k49!0oB$T!3B>%T!+gIIHO1QT!3B>&T!3B>32CO4QT!+gI,!&8W6!s;%STh!#4x17!#4x17!#4x3!v`&!+3yYPiQ4CQPg!+3OM!t@'!vY$PmQP!5HO'!#^q'!tz%;!-WGtTX!-WG&Ti!-WG,Ti!~C-!~y,O!-WG6TZ!-WG$Tj!-WGK3!/p3%O2STk!#3s'!#8B%wQTZO1ST!$|{,4yQ!sN+!-WG&T!48}%!-WG'TlO2QT\O!-WG=TjO!-WG'TZO1O6QTa!$<p-DQNdQ!-WG-!$u44Nb!&6#+TmQ4~!#9@'!$u4;Tm!#8e`0!vL,n!$uY=TW!t5F!sh%!#Fe$Nb!%tn$ToQ54QNb!-WQ93QT!1R^+56O5STpQ!tX/!s5$!-WQC!y_/STq!$u]5N!%TR'!#7m&!$u]7T]p+031p+01M!$u+$T]!$uQ6!,8{$sp+01S!$uT,!s=$!$uT235!1vT&!$uW&35!$uW937!$uW<36!$uW<38!$uWA37!$uWA39O!$uWE!:ce$!$uW039!$uW039!$uW&Tr!$uW:!3r_/F[!$p\2Tr!$uW-3:!$uW5!3kD$!#gd'!t>%s!$uW=!sW$!$s>&3:O!$uWF3:!t;-!#:x-!#]-$!$rd3Ts!$uW13!,zg$Tt!$uW63;O!$uW=Tu!uC9Tt!$uW-!t/'v!$uWH!tA$Tv!uoE;!tq-!uo/;O!$uW9Tu!#=d2f!#=d$!,8,$ONQ!,7\,p+03@!#;s1@O!$uW~!$uWH!/e0~!#=M,!$1ODPg!/e08!$wF~!$wF1!;+`0Q5v!'?7$T!/e5+T!/e5:!$x#x3D!$x#125!$x#pO!758+OB!uQ4!$x#fTq!$K^83!-D-CIQ!4Eq%QEa!&1&$T!1L>,Eb!#nQ<F?QED!#nQ%!2UF&OqQGp!4E3%STyO4STz!#n<9o!#n<;!7Id$T{!#^t0!:vi9Nh!#^t'iQCgO4ST|!#fo,!#af,!$mO+!-__4!tt/!tG/!s+&!-__,!#Cm$!+|&&QEjQ!t>0!-Td,!$x2-T~!-__:!$x2&Nh!#@e$U0!#@D,QT}Q1!-__V!4N7-F?!#kC7pQ!4L`'ErQG|!w>'U1O4SU2!#kF3u!wn4!'$z$U3!wn1!2[AAQEl!+tI1!4KT%SU!#p$&U5!-]y6!$wK4T~O2SU6!$Ly$U6!$wK8U0Q!-]y:!t68!$wK4U0!#Vh,!#l}%U0!#Z2,!7Td$SU7O2SU8QNh!sK6!#HU%hO2SU9!&5h&U8Q54QNh!&5h-!st&!$MY1U7!t8$fQ1D!#[7%2O2SU:!$5H%U:QU7Q?rQNf!#[V&!-]o:3!;KH$!#3+0!4UN,!xh/!xI/>hQEwQU4!{R9!$xXD!#48'!|yJEh!|q4SU;!|t>!-^ZA!#5+-!zY;Nf!$QS&U<!z\'!|I0T!1Zm%!tW,!%+a5!-^ZR!}b%!-^I&U1!$V8-!wH/Ev!wH,SU=!tP56!#u$;Nh!%+o$U>QU<!z\'>!{%1!#\q'U?O2SU@!sP9U!,bv/QU@Q8F!{$&!%#p&!ss/!{,3?!{,1!sp,SUA!{2'AQU?!{2-!sJ&!-^^ad!-^^+!#Dy-^O4SUB!#[b5I!#[b0T!2}/%UC!#[SHIO1!sZ$!#[S$h!#[S3DO4SUDQUC!#[V+!1vl$UE!#[Y2!1Tj$2SUFQ!-^CO37!z&<!{lAEl!{l+G!{l8!za'U=O4SUH!zE<!-^C/!sN&!-^C06!-^C%U!7H:$U!$ac-UJ!-^C:6!-^C5U!2Cq$U!$`SE!v46A!,r2&QEw!+|+INz!vD+K!vD8!t/0tQE!:t/%!,rP'OzQGw!,q}'!#A[8FH!#A[:!,lu$!#6<<~!#6<'!4c]8QN!-`4'EB!4cX'!#3Z%!-]YAUJO2SUL!-]Y%!$w%2!-$g-!s6$1O!$w%6E!:22,!-]Y?!s/+9S!$]>'UMO3SUN!s6,OQ!-]d'UGfJ!-]d1UL!-]d;U!7B>&U!7B>7!-]d0!ua$UOfJ!$b,:U!&64%!$b,07!-]d%UKO1SUPfL!$az+!$cd2!-+TFNyQ!uq/QQ!-]U'UPO1fK!-[R4!sJ$!-]U;7!-7\%UPO!,m<-!$ce2!,q=FO>!ti0RQ!-]P4O3!|F&O1SUS!7C12!t|$RQ!-]P>8!-]P%USO!,lr+!t9%USO!-]PDO9!tO+O1!tU%TO!,lx&UT!7@''!#8u-c!#Vp$!4MU$F_Q!4M+,!-B8F!4M=%!#36&!,d0%SU!,c]/UVO1SUWO2Q!-]3I!to/d!#oG'F{!uA&F`!#:Q%X!#:QHOO1!sZ$!v[$F`!#:Q3JO4QUX!#:N+P!#n~,OFO!-GMP3>!v0-!v,'Y!v,0YO1SUZ!#oM1!-\m;23!$XtV!-\m?!v~/g!#sG7R!#>c0O!-Kn%U[!w8IRO1!sZ$!w8$O!-Kn4MO4QU[!w8,S!#s86SO!$%/0!wDHA!wD2SU\O2SU!/Xf-QU!/Xd4!-\p=26!$dkV!ty$?UQ!{y$2Q@n!s0%!-\p0!{z$!-[^+U^eQ@WQU^O1SU_eQU_!-LT%UZQ!-\pAUZO2SU`!-Kp$UaQ!,kG4U`!t8/bO2SUcO2SUd!$]K&UaQUd!-\p+Uc!$\3+Ub!-\p9U`!-\p1!tx'!$Zg'@!-S^C3?!wy4eQ!-\p0L!$[>1@Q?{QUe!$\b3A!t;E@!t;4fQ!-\p0!t;3A!t;$f!$]93B!uf$\Q!-\p0!sd3B!sd$\!$]93C!$W^%V!u%EB!u%4g!-\p+!$j]3l!~-8W!#~O9!0~j$U!#Iz&!1$5H!st$U!#Iz&U!#Iz4RO4QU!1$5+2!&3|-Oe!~1SF!#6O5j!~-0j!~-4!-\a3!&,9$!$]>n!<a5&!-\^8C!xf$g!$]6'V!$b{-!-\^G3C!xf4k!-\^+!xf4m!xf8!7Vg1O!2[h%Ul!xWIXO1!sZ$!#7n$e!xW4SO4QUl!xW,!7VX-Oa!xWSG!ug4mO2SU!:5H-QU!-b_$!-\4RD!wU$kO!-\4^3E!zG4O1SUoQ!-\4AUoO2SUp!#7B%q!$]P,!s3$!-\46Up!-\41!t4'!$]%5H!sF$mQ!-\4/L!$]%5H!uz$mO!$]%0I!-X$DH!w^4rf!&4f2!sn%UrO!$]X+J!-\-=!t02I!t04s!-\:+L!$]?-J!t5$s!$^&5K!6lkI3J!t;4t!-\F+!t;0K!t;$t!$^T0L!vOEK!y?3!$_$5M!smEL!sm4O!-\7i!t@$!t1%2SU!=2$%SUv!%E5A!-\D&UuO1SUwO3SUxO2SUy!$Bv'Uz!to'HQUz!-\DoO}O4SU{!tx%|!txB!-\7&O}O1SU}O3SU~O2SV0!%WJ1UwQ!-\7-!sF+!-\7L!t'$V1!t\7!st+!-\73UwQUw!-\7[!#8E,28O4SV!'6#52c!#>09!+<$$V!9Qp%V!9QpH!st$V!8pQ&V3!#8W3^O4SV5QV!9Qv+2!,##$V6!#IM2!s>&7O2SV8Q!-]bCUw!-]b,Ux!zE&!s>$3SV9!%Sl'U~Q!-]b?P=O!-]U6V0O2QV1!%Sq9V9O2QUyO!-]U?K!#V<1J!#[\7!}%+IO!+cb7!~[3N!~[0QUM!#V{&O3SV:!-]VG!sM$O!-]VB!yT%!x'%V6QV8Q!-]/?UvQB}!~`$!-]//3H!-]/e!vB+KO2SV;!#4E%V<!~KB!-]<&V;!xQ%SV=O!-]<B!s{;!sa%!-]<CV<O5SV>Q!t8/!s5$!-]<d2>!$;g%!w_5!$DV%!#jD7!-\m4!-#U6!,~YI!#Zn%V?!#f~=Ow!,u>+OyQ<LQ!,}P4!,|`-O~Q!,|,'OuQ!,{b0V@!#jb1!-ZG9!sN&!-S5,U~!#jx,VA!-ZGGU|!#35%!#jmF!,{CFP6!vQ+B!vQ>P8Q!,zh'P:Q<G!,zM5!,yg-!,yA-P7Q!,xa/SV!3N@$!-X2AVAO2SVD!$#0$VD!-X2;U{!#gT%!w$'!-X2MM!-X2<R!w{$C!w{3!-X2NL!#6]1K!#6]@J!#6]0V?!#6;3E!-X9<VEO!#i\5!-X93NO2O1SVF!-X9?M!u-2L!u-8V;!t|0B!t|4G!-X9+VF!-X98!sJ$O!-X9BVFO!-X9?N!t~2M!t~8Uu!#:[FQ!#:[>H!-XH5O!vp%I!-XH6!sW$O!-XHCVI!#jT,!t3%VIO!-XHDP!#O3,VJ!#jN'V!1d1,!#BS2=!#Sr7h!#BP9!7S/$V!,xG%V!,xGIhO1QV!,xG&V!,xG4cO4QV!,xD,!&S]-PKO!-ABBU!ul'SVM!#Sf-VMO1SVNO2Q!-WvI!v6/>!v6%!,z-$PNQ!,y`+!tT:V!tT,O!tT0OO1SVPO!-V3JM!#eyU!-V34!uA/A!uA&dQPcQPeQ!,i`,!uA,PoO1SVQO2SVR!u50!13:$!u20!-T6=P!%FE^CuQ!wu$!-R|+VSeQ@WQVSO1SVTeQVT!-EK%VPQ!-T6AVPO2SVU!-E#$VV!#gm5VU!t8/WO2SVXO2SVY!#gm&VVQVY!-T6+VX!#gm+VW!-T69VU!-T61!tx'O!-T6>W!#Tm%VZQ!-T6EVZO!-T6:PpO1SV[Q!-T#EV[O!-T#7VQQ!-T#EVQO!-T#930!uW6Z!uW'!1c-'!-T#-!zl/F!#4?631!#4?8!$yF%V!7|j%V!7|jH!st$V!7|j&V!7|j32lO4QV!7|g+32O!#r24!s;%SV_!#4NC^!~x,`!|i0`!|i5!-T#1!$Y#%!#fjm3!/_q&!-S|=V\!#fj&30O!-S|D[!xJ'!/z}'!-S|-!xJ/G!xJ82!xJ1V!9BP%V!-Y<H!se$V!9BP&V!9BP32mO4QV!-Y<+!$t4$!x;33O!#wG;!u`-!6`N%SVcO2SV!-Y</V!-Y<$!-SaWVaO!-SaP]!#=~-eQ!-SaAVeO2SVf!#5`%g!#f3,!s3$!-Sa6Vf!-Sa1!t4'O!-Sa9VcQ!-SaHVcO3!-SaC!6^U%SVh!-Sa9V!-TO%!-SaC!6Lg&Vi!zZ+!-Sa:Vi!-SaO!6Ll&Vj!t$+!-Sa:VjO!-SaC!6Xv%O!-SaI!6LO%O!$Uc5i!#O_5!s+6IQP!42_$Q!-Bv%!#Oo$p+03TO2SVk!-8oX!;&}$V!$?D&!$;{C!s}1p!#Y#$!sZ$SVm!s;,SO2SV!8[>13VO2SVo!so<!+Wq+<!sD6H!t5+pO!$=3=!s_5L!s_+q!-MG;!3rk1!s+&!-983!}O$rO!-982UO2SVs!w>BV!$Sh2!se+NO2SVt!u06!$Co&SVu!#T%+v!#R/1!-T89!sN&!-Mq-Vr!-E{$Vw!-T87Vx!sy5!-T8[VuQV!+UW%Vs!zXY!:zT$Vy!zXKVqQVk!z02WO2SVz!tF8p!~r%!s{%Kh!xr&!ym;PD!-L3;:!yRIfO2SV{!yR'!{m:!yE-y!yE;OO2SV|Q!{m'!%?2G!xu2!-Sh;VxQ:}QVw!-ShBVwQ!-Sh4V{!-ShDhO!-Sh<m!ymEP:Q!-D~%!v-,XO!-GBYk!yw%}!#5QSV!+f`%V~QVz!z02!9AZ,!tT0!#3E%!t1%>[QVq!#4tP!6Fs'W0!zH<D!zHIiO2SW1!#4t3YO!-G-BV}!zR;RO2QV!<^'0!-SPXg!y6&SW2!-SPRjO2O2SW3f0O2SW4!-SPF!u|$1^O2SW5!-SP-W3!-SP'j!-SP%j!-SP%j!#GJ2V!#GJ7!3ct93!/cG$W6!#GY$W7!#GYHAO1QW6!#GY%W6!#GY23<O4QW7!#GY+!3cw63!3cw<!-SG+41!zf&!#L&,!&<JB!w<$8!v{-!vE%!vu%9!-SG3l!-SG&W:!u_%!s;'O3SW;!,z`441!~uE!zo+!#9j-!z_0\!#3'Z!3Z8$W<QS>O2SW=!#3-On!tT2[O!-SG2^!#35=i!t8'CDQW0!#35GV!<cE&!#3$9X!#3$HmO2SW>!#3$3]!#3$CW<!#3$1VoQV~!~v1!-S'Kn!-S''n!-S'$_!-#Y6!0Xx%l!s81!-'~,W2!-S'@W4!-S'=W5!-'~-W3!-S''jQ!{Z-W9!-S'-W:Q1xQW;O!-S',W=!yo/!-G0+o!,c1$W!7`T-W@O1SWAO2SWBO3SWC!sj6!zg$!za,!$}C$WD!$gW,WEO2SWF!%EGLW=QW!0D'&W=O2QWBQWF!%EXqWAQWE!%EXQW@QWE!-RyJW?QWD!-RyMo!vc/!%-x,!/s8$!,@}'!-RoB!#8`-Y!#8`7D!#8`9D!#8`$!'mj%WH!#8`HDO1QW!'mj&W!'mj33?O4QWH!#8`+E!#8`6E!#Y;1p+043!sM-!s6&O!-Rfw!&^S$S>!%b:$!6#E<8|O!6#EeFb!t9$!6#403?O!6#4E47!%V@_WC!#3z%!~^740!,iu5!sS$!,nTA4!2st13!2st@3!>{]/!-RcE!-Lf+!#Wk+4!%aL$!-R`~04!=qK$!-R`C4@!-R`~!-R`wX!#?D44!8hw$S>!-R`J!3<l13!3<l8W!7K-F42O!#{o/!y%Y0!y%~!y%'GQ!-R]Y4!$Ld-p+04?!-R]~!-R]~!-R]:3EQ!-R]23E!-R]03!-8o&fDp+03@O4!-R]4`p+03_p+03^p+03]!#3>+o!-R],2?p+03Xp+03Wp+03Vp+03U!wC<!#9R%!-Vz'Sp+03Rp+03Qp+03P!-RX-!#CK-!#CW<!-RXJO2m!->w$!#7>$!-@E~!-@EFU}!-RX%!$G$39!$'S7!-Em1V!9RZ%WI!$'DHdO1!sZ$!#pn$!9RZ32_O4QWI!$'D+!-E^62!-E^F3Tp!#en$!v&$!#P;J!-RX3QQVA!-RX=!-We~!-WeM!%6Z3UJ!-RX0T[!-K@$32Q!%-:$!%+x$UEQUF!veA9!#uL$!veb6QT~!-:B8!%E[$J!-=B&!-VO~!-VObZQ!&he+!&h>,!''8&!-IFQXQ!'2b26@!1bz?5!t'2!-@c/!}o-1@!}o71k!#IY81!4Zg$W!'b{%WK!}~H!st$W!'b{&W!'b{4fO4QWK!}~+!'&>$!}~&SN!-@lL2XQS3!yP?!-Oo~!-Oog<Q!+-67!'l8$;!-OoU:Q!+F8+!-OR09!sl2!-OR:9Q!+OE+!-OR08!yzGf`!yw%!37y-!x=K9QR=O!-KT<!-KD1!xR&!-KD_!#=6$!-KDB!sL&!-KD~!-KD$!vc+E!}\4fp!}Y6f!?eG$W!>SC%WM!}VE!sn$W!>SC&W!>SC1kO4QWM!}P%fq!#<M2!s8%!-KDM^QQN!x?9!5uD$!-K>-d!-K>DP3H2!-K>$P!sY$!-KqCp!-KjNGL!-Kj:lQ1eQP|O!5n6/I!-K`5P}O1O3QQ2O3O!-B>EI!#M&0!-Ki-!#Rh5!5l1&!#M42!#TJ41L!t[$~O1SWNO!-BFTW!6bI,!sS,!sA+!-BF2pO!-BF~p!,}g$!-BF\_Q1eQQ!#Qf$!v$2p!-&d$!-BK~!-BKl3=!-S1'Q1ef!&,y$WOO1SWP!zW%!$<1$!#e7&f!&']/!s08!#eR$!2TL,!,|$-WP!%kF%Gd!st&O1SWRO1SWS!%kKCWOQWS!%koC!tq$WR!sNAf3!uC'!#cl&f!&&N,!>bE-2O4QWQ!#64/_!#646!0RX$WT!#64%U!#64E_O1QW!6gt%QWT!#640ZO4QWU!#64%`!#643`!#c31f!&%u-f!&%r3!&ui9!<2\61Q4;!<2\0!%m<B!&yjE9!>m7'!+{>^!#d:-9v!%lS$!%lX&8|!t03<Y!6stK!v<%!v]$f0!{[+Pl!{=2f3!%kc9_f!4cY3UQ!-Ed'C!+y@3!,|&,!-Em$!5H[/fwfvQ2zfu!,<d%MQGU!,|A2!-Jn%!,|A7!?Rr/Q21f;O1f3f7O!>]b%!s+$!%l_I!#:Z2i3Q3lmnpB013Qf0O1n0112]!#W+$1112!4q]$]!sAS!ul$rO3i3R2!63}%Ri3S5RSTK'!s5$Si3T1!6P'$T!so$|!s+${!#Aw'1!#<r4013E!sL$z!sLG34!#=f'!sr?s!sLHt!tfHr!srHq!srCi3U4FRLs!s4$U!sZ$y!#@&>!t$+C!tN7!&,o$p!#@p/!u<@x!sL=i3V3IV!#AE$V!|2/fS!#<nBf4fK!#<r4fQ!#<U$!#<N1!?/5,R!#Jq/!to$!#v=$!%il$!$7k$3i3W1p!u:$!{@%!=~x$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$!#HM$>!s+$?!s+$@!s+$A!s+$Vi3X2Rt!t-$Xi3Y4N104!s4$Yi3Z4N10!t+$3Zi3[2JZ!s2$[!s`$!|v&!s8$;i3\2I!}6$3\i3]2aq!s2$]i3^3beg!s3$^i3_2f!uA%_i3`2fw!s2$!%zS$!sJ%Qi3a1r!s1$ai3b2m!6<s$bi3c1Q!s1$co").
Qed.

  (** the integer conversions d i u x X *)
  Definition iconvc (t : Z) : Prop := t = 100%Z \/ t = 105%Z \/ t = 117%Z \/ t = 120%Z \/ t = 88%Z.
  Lemma ifacts : forall t, iconvc t ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte t B_CCSS = None /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte t B_AEFG = None /\ (exists ix, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte t B_DIOUX = Some ix)
    /\ (58 <= t < 256)%Z /\ t <> 109%Z /\ t <> 110%Z /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte t B_JZT = None /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte t B_FLAGS = None.
  Proof.
    intros t [-> | [-> | [-> | [-> | ->]]]]; repeat split; try (cbv; reflexivity); try lia; eexists; cbv; reflexivity.
  Qed.

  (** from format_get_value_size's return ([a1115]) to [a1115]: not 'n', not a string, not a float, the size 4 or 8:
      aq + 8 *)
  Ltac cint_tail CC NF4 K DIR DIR2 DIR3 :=
    repeat (lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 AddrA.f__ZN11__sanitizer15internal_strchrEPKci) _ _ _ _) => fail | _ => zs; cbv beta; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia; try br CC end);
    call istrchr_spec; [ prem .. | ];
    rewrite (istrchr_none _ _ _ NF4);
    let hd10c := eval vm_compute in (AddrA.f__ZL13printf_commonPvPKcS_ + 0x10c) in repeat (lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 hd10c) _ _ _ _) => fail | _ => zs; try br CC end);
    chunk_join DIR DIR2; chunk_join DIR DIR3;
    unfold lregs in K; eapply K; [ inv_close | exact DIR | reflexivity ].

  (** [a1115] -> [a1115] for d i u x X (after 0, 1 or 2 'l's): format_get_value_size gives 4 or 8, the value is
      skipped (aq + 8) *)
  Lemma L_cint : forall Q mc (lmn : nat) t fw fp beg en p aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) (dcellsW fw fp beg en (lmb lmn 1) (lmb lmn 2) (Z_to_bv 8 t)) ->
    (lmn <= 2)%nat -> iconvc t ->
    (forall mc' dcs', INV mc' -> rw_cells asegs mc' (bv_unsigned sp + -2216) dcs' -> cells_size dcs' = 40%nat ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p (Z_to_bv 64 (bv_unsigned aq + 8)) y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x10c))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x2bc))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc lmn t fw fp beg en p aq IV DIR Hl HC K. intros. unfold lregs. prep IV.
    destruct (ifacts _ HC) as (NF3 & NF4 & (ix & HF) & CR & N109 & N110 & _).
    pose proof (conj CR (conj N109 N110)) as CC.
    recell DIR 2%nat 1%nat [C4 (Z_to_bv 64 4294967295); C4 (Z_to_bv 64 4294967295)].
    zs. change (sx32 (Z_to_bv 64 4294967295)) with (Z_to_bv 64 (-1)). zs. try br CC.
    zs. change (sx32 (Z_to_bv 64 4294967295)) with (Z_to_bv 64 (-1)). zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. try br CC. zs. zs. zs.
    call istrchr_spec. all: prem.
    rewrite (istrchr_none _ _ _ NF3).
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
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

  (** the %s read check of [S, S + N), 1 <= N, from [a1115] (s6 = S, s7 = N) to [a1115]: N >= 65 goes to
      __asan_region_is_poisoned; otherwise the two shadow words, then (either nonzero) the bytes *)
  Lemma rchk : forall Q (mc : word -> option byte) (S N SRLO SRHI : Z) p aq
                      (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    (1 <= N <= 2^40)%Z -> (65536 <= S /\ S + N <= AddrA.img_hi)%Z ->
    (SRLO <= S /\ S + N <= SRHI /\ SRLO mod 64 = 0 /\ SRHI mod 64 = 0 /\ 0 <= SRLO /\ SRHI <= KEND)%Z ->
    app_blk S (S + N) -> rng RNG (shad SRLO) (shad SRHI - shad SRLO) ->
    mem_inv asegs mc -> stk asegs mc lo (bv_unsigned sp + -2240) -> unpoisoned mc S (S + N) ->
    wr_at asegs mc (shad SRLO) (shad SRHI - shad SRLO) -> rt_got mc -> rt_shbase mc -> rt_layout mc ->
    (forall (mc' : word -> option byte) (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31 : word),
       munch [(bv_unsigned sp + -2320, bv_unsigned sp + -2240)] mc mc' -> wmono asegs mc mc' -> mem_inv asegs mc' ->
       stk asegs mc' lo (bv_unsigned sp + -2240) ->
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x10c))) fc None mc' (seg_rom asegs))) ->
    evtF asegs RNG Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp x5 x6 x7 sp x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (Z_to_bv 64 10) p (Z_to_bv 64 (addr! S_FLAGS)) aq (Z_to_bv 64 S) (Z_to_bv 64 N)
                              (Z_to_bv 64 (bv_unsigned sp + -2184)) (Z_to_bv 64 PAT) (Z_to_bv 64 (-1)) (Z_to_bv 64 37) x28 x29 x30 x31)
                         F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x530))) fc None mc (seg_rom asegs)).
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

  Lemma sfactsG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte 115 B_CCSS = Some 2%nat /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte 115 B_CS = None /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte 115 B_CSB = Some 1%nat
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte 115 B_SS = Some 0%nat.
  Proof. repeat split; cbv; reflexivity. Qed.

  Lemma NOZ_of : forall s, Forall (fun c => 0 < c < 256)%Z s -> Forall (fun b : byte => bv_unsigned b <> 0%Z) (zb s).
  Proof.
    intros s H. unfold zb. apply Forall_map. eapply Forall_impl; [|exact H]. intros c Hc. cbv beta in *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. lia.
  Qed.

  Lemma sx32_small : forall v, (0 <= v < 2^31)%Z -> sx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
  Proof. intros v Hv. unfold sx32. rewrite unsigned_lit by lia. rewrite SysStep.swrap32_small by lia. reflexivity. Qed.

  (** [a1115] -> [a1115] for %s: the pointer [w] from the va cell at aq (aq + 8), a string there (its bytes, NUL and
      shadow clean); its length by internal_strlen, or by internal_strnlen when the precision is positive; then the
      read check of what printf will read *)
  Lemma L_cstr : forall Q mc fw (fpv : Z) beg en p aq (w : word) (s : list Z) SRLO SRHI,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) (dcellsW fw (Z_to_bv 64 fpv) beg en (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 115)) ->
    (0 <= fpv <= 2147483647)%Z ->
    bytes_at asegs mc (bv_unsigned aq) (le8 w) -> rng RNG (bv_unsigned aq) 8 ->
    bytes_at asegs mc (bv_unsigned w) (zb s ++ [Z_to_bv 8 0]) -> Forall (fun c => 0 < c < 256)%Z s ->
    (65536 <= bv_unsigned w /\ bv_unsigned w + Z.of_nat (length s) + 1 <= AddrA.img_hi)%Z ->
    shclean mc (bv_unsigned w) (bv_unsigned w + Z.of_nat (length s) + 1) SRLO SRHI ->
    rng RNG (shad SRLO) (shad SRHI - shad SRLO) ->
    (forall mc' dcs', INV mc' -> rw_cells asegs mc' (bv_unsigned sp + -2216) dcs' -> cells_size dcs' = 40%nat ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p (Z_to_bv 64 (bv_unsigned aq + 8)) y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x10c))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x2bc))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc fw fpv beg en p aq w s SRLO SRHI IV DIR Hfp VAB RVA BYS FCs SA SHs RSs K. intros. unfold lregs.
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
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. try br CC. zs. zs. zs.
    call istrchr_spec. all: prem. rewrite (istrchr_some _ _ _ _ F3). rewrite ?unsigned_lit by (unfold S_CCSS; lia).
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. zs. zs. zs. call istrchr_spec. all: prem. rewrite (istrchr_none _ _ _ F4).
    zs. zs. zs. try br CC.
    zs. zs. zs. zs. call istrchr_spec. all: prem. rewrite (istrchr_some _ _ _ _ F5). rewrite ?unsigned_lit by (unfold S_CSB; lia).
    zs. zs. try br CC. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. zs.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. call istrchr_spec. all: prem. rewrite (istrchr_some _ _ _ _ F6).
    rewrite ?unsigned_lit by (unfold S_SS; lia).
    zs. try br CC. zs.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. try br CC.
    zs. zs. try br CC. zs. try br CC.
    (* the pointer, aq + 8, not NULL, the precision not starred *)
    destruct SHs as (US & (H1 & H2 & H3 & H4 & H5 & H6) & WRs & ABs).
    zs. zs. zs. if_cases K1; zify_cond K1; [exfalso; clear - K1 SA; lia|].
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. rewrite sx32_small by lia. zs.
    (* the read check, its continuation: INV and the directive back *)
    assert (KR : forall (Nr : Z) mc0 (x9 x10 x11 x12 x13 x14 x15 x16 x17 x1 x5 x6 x7 x28 x29 x30 x31 : word),
      (1 <= Nr <= Z.of_nat (length s) + 1)%Z -> munch W m mc0 -> mc0 = mc ->
      evtF asegs RNG Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp x5 x6 x7 sp x9 x10 x11 x12 x13 x14 x15 x16 x17
                                (Z_to_bv 64 10) p (Z_to_bv 64 (addr! S_FLAGS)) (Z_to_bv 64 (bv_unsigned aq + 8)) (Z_to_bv 64 (bv_unsigned w))
                                (Z_to_bv 64 Nr) (Z_to_bv 64 (bv_unsigned sp + -2184)) (Z_to_bv 64 PAT) (Z_to_bv 64 (-1)) (Z_to_bv 64 37)
                                x28 x29 x30 x31)
                           F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x530))) fc None mc0 (seg_rom asegs))).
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
                 | (rewrite zb_length; eapply rng_sub'; [exact RI | lia])
                 | match goal with |- ?g => idtac "STRLEN-OPEN:" g; fail 1 end ].
      rewrite zb_length.
      zs. rewrite <- (Z_to_bv_bv_unsigned w).
      eapply KR; [lia | eassumption | reflexivity].
    - (* precision > 0: internal_strnlen(s, precision) *)
      zs. zs.
      call istrnlen_spec. all: rewrite ?unsigned_lit by lia.
      all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | reflexivity | lia
                 | (rewrite zb_length; eapply rng_sub'; [exact RI | lia])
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
  Lemma flag_find_all : forallb (fun c => Bool.eqb (MD.is_flagc c) (match OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte c B_FLAGS with Some _ => true | None => false end))
                                (map Z.of_nat (seq 0 256)) = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma flag_find : forall c, (0 <= c < 256)%Z -> (MD.is_flagc c = true <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte c B_FLAGS <> None).
  Proof.
    intros c Hc. pose proof (proj1 (forallb_forall _ _) flag_find_all c) as H.
    assert (Hin : In c (map Z.of_nat (seq 0 256))).
    { replace c with (Z.of_nat (Z.to_nat c)) by lia. apply in_map. apply in_seq. lia. }
    specialize (H Hin). apply Bool.eqb_prop in H.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte c B_FLAGS); rewrite H; split; intros; try congruence; reflexivity.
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
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte t B_JZT = None /\ t <> 108%Z /\ t <> 104%Z /\ (0 < t < 256)%Z /\ t <> 42%Z /\ t <> 46%Z /\ t <> 36%Z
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
    pc_arg RNG m w a ->
    bytes_at asegs m (bv_unsigned aq) (le8 w) -> (bv_unsigned aq + 8 <= lo \/ bv_unsigned sp <= bv_unsigned aq)%Z ->
    rng RNG (bv_unsigned aq) 8 ->
    (forall mc' dcs', INV mc' -> rw_cells asegs mc' (bv_unsigned sp + -2216) dcs' -> cells_size dcs' = 40%nat ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17
                                 (Z_to_bv 64 (FMT + Z.of_nat (length (fmt ++ [0%Z]) - length sr))) (Z_to_bv 64 (bv_unsigned aq + 8))
                                 y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x10c))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + Z.of_nat i)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc (seg_rom asegs)).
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
      by (rewrite Ec2; destruct pdo; cbn [pc2]; clear - C4N; lia).   (* r2 (     item 2): clear - first (2.37 s u at load 157) *)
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
      - cbn in ESX. injection ESX as <- _. clear - C2N R. lia.   (* r2 (     item 2): clear - first (3.49 s u at load 157) *)
      - cbn in ESX. injection ESX as <- _. inversion WDD; lia. }
    assert (NF1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte c1 B_FLAGS = None).
    { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte c1 B_FLAGS) eqn:EF; [|reflexivity]. exfalso.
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
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.FmtFp.INT_MAX in VW. clear - HB VW. lia. }
    (* where the directive ends *)
    assert (PE : (q + plen pdo + (n - 1) + 1 = length (fmt ++ [0%Z]) - length sr)%nat).
    { pose proof (length_skipn (q + plen pdo) (fmt ++ [0%Z])) as LK. rewrite SKr, Eu, length_app, repeat_length in LK.
      cbn [length] in LK. clear - LK Hn. lia. }
    assert (SEGF : seg (S i) (fl ++ [c1])).
    { apply (seg_of_skipn _ _ r1). rewrite <- ES2, EFL, ESX, <- app_assoc. reflexivity. }
    assert (FLB : Forall (fun f => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_irt.find_byte f B_FLAGS <> None) fl).
    { eapply Forall_impl; [|exact FLF]. intros f Hf. apply flag_find; [pose proof (MD.flagc_range _ Hf); lia | exact Hf]. }
    assert (SEGW : seg (S i + length fl) (wd ++ [c2])).
    { apply (seg_of_skipn _ _ r2). rewrite SK1, <- ESX, EWD, <- app_assoc. reflexivity. }
    assert (SEGL : seg (q + plen pdo) (repeat 108%Z (n - 1) ++ [t])).
    { apply (seg_of_skipn _ _ sr). rewrite SKr, Eu, <- app_assoc. reflexivity. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.FmtFp.INT_MAX in VW.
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
      cbn [pc_arg] in PA. destruct PA as (BYs & FCs & A0s & AHs & RLO & RHI & SHs & RRs).
      unfold MD.sconvc in St. subst n. cbn [Nat.sub lmb Nat.leb] in DIR4 |- *.
      pose proof IV4 as IV4'. destruct IV4' as (_ & _ & _ & _ & MU4 & WM4 & _).
      pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
      unfold zlength, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.StdioFiles.GLOBALS_TOP in *. unfold KHIGH in KLO.
      assert (VB4 : bytes_at asegs mc4 (bv_unsigned aq) (le8 w)).
      { eapply bytes_at_transport; [exact VB | exact MU4 |]. rewrite length_le8. cbn [disjoint_from]. clear - VSEP B. lia. }
      assert (BY4 : bytes_at asegs mc4 (bv_unsigned w) (zb s ++ [Z_to_bv 8 0])).
      { eapply bytes_at_transport; [exact BYs | exact MU4 |]. rewrite length_app, zb_length. cbn [length disjoint_from]. clear - AHs B. lia. }
      assert (SH4 : shclean mc4 (bv_unsigned w) (bv_unsigned w + Z.of_nat (length s) + 1) RLO RHI).
      { eapply shclean_transport; [exact SHs | exact MU4 | exact WM4 | | lia].
        destruct SHs as (_ & (H1 & H2 & H3 & H4 & H5 & H6) & _).
        assert (SHH : (shad RHI <= 17594333495296)%Z) by (clear - H1 H2 H3 H4 H5 H6; unfold shad, ASHOFF, KEND in *; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).   (* r2 (     item 2): clear - first; the 11-15 whole-context lia ran for minutes at load 187 *)
        cbn [disjoint_from]. clear - SHH B. lia. }
      rewrite St in DIR4.
      eapply (L_cstr Q mc4 fw (pval pdo) (FMT + Z.of_nat i) _ _ aq w s RLO RHI);
        [exact IV4 | exact DIR4 | exact PV | exact VB4 | exact VR | exact BY4 | exact FCs | clear - A0s AHs; lia | exact SH4 | exact RRs |].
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
    (i <= length fmt)%nat -> pc_args RNG m (skipn j slots) args ->
    forall mc, INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcells1 ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG POST (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + Z.of_nat i))
                              (Z_to_bv 64 (VA + 8 * Z.of_nat j)) y22 y28 y29 y30 y31)
                          F (Z_to_bv 64 (addr! (AddrA.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc (seg_rom asegs)).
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
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.FmtFp.INT_MAX - cnt <? zlength lit)%Z; [discriminate|].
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
        cbn [pc_args] in HA. destruct (skipn j slots) as [|w rest] eqn:ESJ; [destruct HA|]. destruct HA as [PA HA'].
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
  Hypothesis PA0 : pc_args RNG m slots args0.
  Hypothesis A2 : a2 = Z_to_bv 64 VA.

  Lemma PCG_main :
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (Z_to_bv 64 AddrA.f__ZL13printf_commonPvPKcS_) fc None m (seg_rom asegs)).
  Proof.
    apply L_entryG. intros HL mc dj IV DIR. intros.
    eapply L_head; [exact IV | exact DIR | reflexivity |]. intros mc' IV' DIR'. intros.
    rewrite A2. replace (Z_to_bv 64 VA) with (Z_to_bv 64 (VA + 8 * Z.of_nat 0)) by (f_equal; lia).
    replace (FMT + 0)%Z with (FMT + Z.of_nat 0)%Z by lia.
    eapply (LOOP (length (fmt ++ [0%Z])) 0 0 args0 0 ps0 r0); [exact PP | lia | exact PA0 | exact IV' | exact DIR'].
  Qed.
End PCW.

(** AsanW/I_printf_commonG's contract of printf_common *)
Theorem pcg_proof : pcg_stmt.
Proof.
  unfold pcg_stmt. intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m lo A VA fmt slots args ps r A1 A2 PSTR P1 PP FPC VAB PCA SEPV VA0 VAHI MI ST LO KH ENV RI RSTK RVA.
  destruct PSTR as (FB & FC & A0 & AH & FRLO & FRHI & FSH & RFS).
  destruct ENV as (GOT & _ & SHB & _ & LAY & _).
  unfold PCG_STK, zlength, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.StdioFiles.GLOBALS_TOP in *.
  eapply PCG_main.
  all: first [ eassumption | (split; lia) | lia ].
Qed.
End CANSEC1.
