(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/MallocP/RF_free_C.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Malloc Require Import F_malloc_free F_free_C.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.MallocP Require Import RMallocRep RMallocTree RMallocKit_B RMallocKit_B3 RF_get_meta RF_mm_syscalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import STree Malloc MallocCtrl.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_RF_free_C () := KReplay.lz_vm "#$OzC99OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit6Malloc7CeilWinAceil_window_holds!t+o;!t+-I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00!sH<4list!sF/!uq4Z00I!wZ_4Spec!w_&6mstate!t^45Logic2eq00C!wn@7Z_to_bv!y<`7!t[%P:R!s/%Rep4RATP!s{s5rmrep!s|`3Lib3Mem7mem_inv!ssd5Image5psegs!ssd4Step8rw_cellsC56Stdlib6ZArith6BinInt1Z3add!xEA;bv_unsigned!}<>Z03K!{/A2I!v?dCells4cell00K!sto5!u2<3nat!#3B-!sE71!tZp1!vfB1!zth3le4!u,p2!{feFrame3stk!zm<2le!t5d7Ceiling=!~j$_c!s4%!|0=sub!{^@2!|NAD!|N-_in_range!#6b73and!#;0?Z01!v8>t!tVA:bv_modulus!wpj:munch_refl!#:b<pro!uK0!sF81!t`j5!t`$!uUkwmono!uU$!tmk!sx$C!xj78eq_ind_r!#8GdExec3evtC:!#;ye9RF_free_C<With!|I&0:rffin_post!u#d6MState2MS!#3HjmkRK!#BUB!#4]`6Common8PropExec7seg_rom!xJ86!xJ%!vGk<!#3T'lit!~n<>pow_pos_nonne!#55=pow!#4<74True00!s_<:pow!t'&I4!sJ&9micromega:ZM!s1';!s_%!uh$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!#5&<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#C->!uO$!smJ5!t_E7!w$<8B!uN&C!yQ@CZ!sT$Checker_soundK!zk72eq!#N%=4bool!#9{>!sF$1!tZA=!tZ0C!zg<4f!~Jc!#3c26v_addi!#=u@9bv_!#Hs&!#STB1!#@@A!#O/%_obligation_1!#Rw:?!s<2>Riscv!sE+8store_ok!#77C!t0[<write_to_mem!sjK6BvBase=!u`$le_bytes!#UR@3Sem5low32!#HNg2wa!#6Y;6of_nat!#OjhD!#Oj&_!wQ'_!t%f!#Ip$7cell_at!}0<3nat00!t<j5csize!v4i>!v'%!xf$_4'!w1j!#=0'!|P'!#SdC6!sK'!#\eF4sext!#3ao9b_add!s}d3Lib8StepFast=sf!z%&goal!s~m;sf_evt_stepK!vN@5Instr5instr07!sRHmsize03K!wNItree02!sSO!#54Z:fetch_word!#:]A2!#7HZis_ecallI!vrM0!znBDecodeC:d!s-$_any!xum@sf_install!y}%K!unY>machine_result01I!#8MC4core00K!sOJ!sx<!thB=!th'!#eg%!vZm7sf!#R-h!#6B$!#9P'bou!#LNe!#84$:!#:K%!#89kD!#ev%!#4C%cbytesK!#La<1!tEiA!#<f3!v?j6!u8%!x2swrite!tqj8cell_upd!#GM5;ZifyClasses;rew_iff_rev!sQB5mkrel!#Y28!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB7!uv&!sMB9and_morph!uXCeq_iff!#NXD3C!#H];lengt!#_&d3Mem:!sr%_le4!sveTac5dfact!sqh?!~k&tx_introK!s{g4ib!#UO$!zc63and01!#a2;trans!sD87f_equal!#\I;sym!#Jh;9add_assoc!sI<7le!#8bh!wh$ib!#5?f3Tac9!wh+!#5@h7zhandl!#9Ki5z!#:?g3Tac@!#7%'frame_!xu95proj1!sA=2!#}M8or!#]~7!#3;-8or!#3c%!y924Znat5Nat2Z9i!#b#&K!#Xs?!#`z/2!#\7C5Psatz06!sOK2!tLN1!#bH?3!sD@2!#`JE8!#6dD2!sIE4!t8F3!sJF6!zIh6wds_okI!~ihwdesc!#}>e!ss-1!u\h>!#tf$!#[~$w!#F6eFrame;!#s5$!#A}h3Tac;stk!ts&h!#RNM3!tKd!#JM'8sf_cong1!sym7sf_btgt!uGN6!#ToM4!txm?!#Pv,load!#|LDextract!#}W=N!#U^L!#c$%@!#b{&_to_wor!#[pI9bvmap_set!v/qload8_direc!#[xqaddr_ztobv!s~m6!s~$1!z&N8!sRHaluop01!|wuT!#hQEalu6!{Ma!#a;28alu!#mx$!#DR;add_0!$$'fStep@!#dL&lit_self!#dQEn!#dvEnot!v^E2w!w~e!#|w%6ret_pc!yuN4!$&r~Krmrep!#Jh$port!#D}%errno!#;&jstk_release!#xtH!#YCe!za$evt_done!#xL9x!#xL3!s@,!#^~`!$F\%=F_m!$8>$free!#Y++congr!#SS;3ap!$DRd!#YI$;!#_P%!#tW$!#P66and!$,=g!#Za,s_wf".
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Definition rffin_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (W : list (Z * Z)) (m : word -> option byte) (st : mstate) (errv : word) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (errno_addr tp) [C4 errv]
    /\ rmrep st m'.

Lemma rfree_fin0 : forall (sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 ra bw q0 q1 : word) F fc
    (m : word -> option byte) (junk : list byte) (lo : Z) (st : mstate) (errv : word),
  tp = Z_to_bv 64 RATP ->
  rmrep st m -> mem_inv psegs m ->
  rw_cells psegs m (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells psegs m (errno_addr tp) [C4 errv] ->
  stk psegs m lo (bv_unsigned sp + -48) -> alloc_ceiling <= lo -> lo <= bv_unsigned sp - 48 ->
  evt psegs (rffin_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m st errv)
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 q0 q1 bw (wz 0) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x24ad0) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until errv. intros TP MR MI FR ERR ST LO LOLE.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof MR as (WF & CX & GL & AR & GR & SH). destruct GL as (LK & NL & _).
  unfold RMLOCK, RNEED_LOCKS, RATP, OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. subst tp.
  rewrite (unsigned_lit 256720) in ERR by lia. change (256720 + -164) with 256556 in ERR.

  st1. st1. st1. st1.

  st1.
  eapply evt_cut.
  { eapply runlock_spec; rewrite unsigned_lit by lia; [reflexivity| exact LK]. }
  intros ms' ->.
  replace (ret_pc (Z_to_bv 64 0x24ae4)) with (Z_to_bv 64 0x24ae4) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]).

  st1. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. }
  st1. st1. st1. st1. st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR2 : rmrep st mX)
      by (eapply rmrep_transport_high; [exact MR | exact MU | exact WM | intros l h [E|[]]; inversion E; subst; unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec.Malloc.MCEIL; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; lia]) end.
  release_frame FR ST (bv_unsigned sp).
  apply evt_done. unfold rffin_post. do 16 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [| exact MR2].
  rewrite (unsigned_lit 256720) by lia. change (256720 + -164) with 256556. exact ERR.
Qed.

Definition rfmun_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (junk : list byte) (m : word -> option byte) (st : mstate) (errv bw lw : word) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (Z_to_bv 64 0x24b00) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 bw lw bw lw a2 a3 a4 a5 a6 a7
                  (Z_to_bv 64 (errno_addr tp)) (sx32 errv) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 rmunmap_entry) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp + -48)
    /\ rw_cells psegs m' (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ rw_cells psegs m' (errno_addr tp) [C4 errv]
    /\ rmrep st m'.

Lemma rfree_tomunmap : forall (sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 ra bw q0 q1 : word) F fc
    (m : word -> option byte) (junk : list byte) (lo len : Z) (st : mstate) (errv : word),
  tp = Z_to_bv 64 RATP ->
  rmrep st m -> mem_inv psegs m -> 0 < len < 2^64 ->
  rw_cells psegs m (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells psegs m (errno_addr tp) [C4 errv] ->
  stk psegs m lo (bv_unsigned sp + -48) -> alloc_ceiling <= lo -> lo <= bv_unsigned sp - 48 ->
  evt psegs (rfmun_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo junk m st errv bw (wz len))
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 q0 q1 bw (wz len) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x24ad0) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until errv. intros TP MR MI HL FR ERR ST LO LOLE.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof MR as (WF & CX & GL & AR & GR & SH). destruct GL as (LK & NL & _).
  unfold RMLOCK, RNEED_LOCKS, RATP, OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. subst tp.
  rewrite (unsigned_lit 256720) in ERR by lia. change (256720 + -164) with 256556 in ERR.

  st1. st1. st1. st1.

  st1.
  eapply evt_cut.
  { eapply runlock_spec; rewrite unsigned_lit by lia; [reflexivity| exact LK]. }
  intros ms' ->.
  replace (ret_pc (Z_to_bv 64 0x24ae4)) with (Z_to_bv 64 0x24ae4) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]).

  st1. if_cases K; zify_cond K. { exfalso. rewrite wz_unsigned in K by lia. lia. }

  st1. st1. st1. st1.
  replace (ret_pc (Z_to_bv 64 0x24aec)) with (Z_to_bv 64 0x24aec) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]).

  st1. st1. st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ ?mX _) =>
    assert (MR2 : rmrep st mX)
      by (eapply rmrep_transport_high; [exact MR | exact MU | exact WM | intros l h [E|[]]; inversion E; subst; unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec.Malloc.MCEIL; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; lia]) end.
  apply evt_done. unfold rfmun_post. do 14 eexists. split; [rewrite (unsigned_lit 256720) by lia; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
  split; [rewrite (unsigned_lit 256720) by lia; change (256720 + -164) with 256556; exact ERR| exact MR2].
Qed.

Lemma rerrno_avoids_repfoot : forall st m a, rmrep st m -> 256556 <= a < 256560 -> ~ rrepfoot st a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m a MR Ha. pose proof MR as (WF & _). pose proof WF as (Hres & WR & DJ & WA & WG).
  intros [C|[C|[C|[C|[C|[C|[C|[C|C]]]]]]]].
  - unfold RCTX in C. lia.
  - unfold RMLOCK in C. lia.
  - unfold RNEED_LOCKS in C. lia.
  - unfold RPAGE_SIZE in C. lia.
  - destruct C as (ak & ar & Hak & Hin).
    destruct (rarea_conc st ak ar WF Hak) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC).
    destruct (WR _ _ Hra) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [D1 D2]. pose proof (round_up_pg_ge (r_len ra)). lia.
  - destruct C as (b & gh & Hb & Hin).
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Krb & Sb0 & Sb1 & SbA & RB0 & RBC).
    destruct (WR _ _ Hrb) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [D1 D2]. pose proof (round_up_pg_ge (r_len rb)). lia.
  - destruct C as (rid & r & v & Hr & Hk & Hin & HC).
    destruct (WR _ _ Hr) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [D1 D2]. lia.
  - unfold RGOT_SSP in C. lia.
  - unfold RSSP_GUARD in C. lia.
Qed.

Lemma rmrep_transport_frame_errno : forall st m m' (sp : Z),
  rmrep st m -> munch [(sp - 48, sp); (256556, 256560)]%Z m m' -> wmono psegs m m' -> alloc_ceiling <= sp - 48 -> rmrep st m'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m m' sp MR MU WM HS. eapply rmrep_transport_unowned; [exact MR | exact MU | exact WM |].
  apply ivs_avoid_cons; [| apply ivs_avoid_cons; [| apply ivs_avoid_nil]].
  - intros a Ha. pose proof MR as (WF & _). pose proof WF as (Hres & WR & DJ & WA & WG). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec.Malloc.MCEIL in HS; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    intros [C|[C|[C|[C|[C|[C|[C|[C|C]]]]]]]].
    + unfold RCTX in C. lia.
    + unfold RMLOCK in C. lia.
    + unfold RNEED_LOCKS in C. lia.
    + unfold RPAGE_SIZE in C. lia.
    + destruct C as (ak & ar & Hak & Hin).
      destruct (rarea_conc st ak ar WF Hak) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia.
    + destruct C as (b & gh & Hb & Hin).
      destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Krb & Sb0 & Sb1 & SbA & RB0 & RBC). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia.
    + destruct C as (rid & r & v & Hr & Hk & Hin & HC).
      destruct (WR _ _ Hr) as (_ & _ & _ & RBC & _). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia.
    + unfold RGOT_SSP in C. lia.
    + unfold RSSP_GUARD in C. lia.
  - intros a Ha. eapply rerrno_avoids_repfoot; [exact MR | exact Ha].
Qed.

Lemma rfree_fin1 : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 ra ew bw lw e' : word) F fc
    (m : word -> option byte) (junk : list byte) (lo : Z) (st : mstate) (errv : word),
  tp = Z_to_bv 64 RATP ->
  rmrep st m -> mem_inv psegs m ->
  rw_cells psegs m (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  le4 ew = le4 errv ->
  rw_cells psegs m (errno_addr tp) [C4 e'] ->
  stk psegs m lo (bv_unsigned sp + -48) -> alloc_ceiling <= lo -> lo <= bv_unsigned sp - 48 ->
  evt psegs (rffin_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo [(bv_unsigned sp - 48, bv_unsigned sp); (256556, 256560)]%Z m st errv)
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 bw lw a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 (errno_addr tp)) ew s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x24b00) fc None m (seg_rom psegs)).
Proof. ltac2:(KReplay.run1z (kr_t_RF_free_C ()) [] "#'ZKp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000p,4CE__O1g001N!s4/2fS10g003IS11g003gS12Q!s%1g004LS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%~!s%0g0051Q!u'$5]S1;!tz$!tr&<O1S1=Q1:O2Q10Q11Q!tv%>O1S1?!sc%6BS1@!sD'5!s^%AO1pB1000S1Bg006dS1CQ1AO1S1Dg007DS1Eg007b!si%94S1FQ1:fXg009NS1GQ19g00:4O2O3g00;IS1H!w5&p,4RN__f2f5O4g00<_S1Ig00=lS1Jf6O2S1Kg00?9S1LQ1Jf7g00@HS1Mg00@eS1NQ19f]O2S1Og00AOS1P!wn1;!uu&O1S1QO1S1RO1S1SO1S1TO2g00AmS1Ug00BMS1Vg00C[S1Wg00DiS1XQ!s%7g00EHS1Y!s{%ZO1S1[O1S1\!t6%O1S1]f6O2Q1UQ!sy$EgS1^fLO1!s8%Q1^fM!s3/V!s3/W!s3/>!zM$G5S1_Q1VO1O3!s$-4Q1FQ!wI$GUS1`f>O1Q1`f4O1O3Q!vM%9Q1MQ1OQ!v4,;!s/'!x|$aO1S1b!u-,c!u+-H^S1df<O1Q!tK,4g00IlS1eQ1Jf:f8!t,$!wJ$`O2Q1TO2!sI$K7S1fg00KSS1g!|g+f9O2Q1ff:g00LjS1h!sa&b!wN$MGS1iQ!w`%jO2!s:%eQ19fc!s2$NXS1kQ!s}$O3S1l!sc&cO2S1m!sH$OQS1nQ1mg00OmQ19O1!sm&PVQ!xQ$QhS1oQ1EQ1EO2S1pg00RHS1q!s9%Q!t_+dO2S1rQ1jO2Q1rO4!v1$pQ!sO,i!vl-;!vu12!s81;!s%-3!w-,s!s1'O1S1t!s/'u!s<,O1S1v!t7-!t$+!sJ2wO4!we$pO1O3S1xO3S1yf>!um$RhS1zQ1yf>f>!}/$T5Q1Jf?!sC$UGS1{!s5$f?!sC$VTS1|Q1:Q!}f$!tI7!uE+t!tR/!tX'}O2S1~!sg$!z9$A!y2,0O2Q!yq,Q1dfD!yl/S20!yL$W2S21Q1Jg00X<S22fIfhfgf1fbfafXfWfVfUfTfSfRfQfPfOfDfCf@!wc4!x4'hO2S23!x4%2!|<$xO3fBf?f>OGg00YcS24g00ZnS25fJ!un'MQ23!{0%2!tK$efdfcfGfFf`f_f^f]f\f[fZfY!sW,!t>%1!u\&O2fH!ty4NfMfLfKOOfD!w#:!w32!ym2;Q14O1S26O1S27!wB228O1S29O1S2:O1S2;!sB+2S2<fCg00\9S2=Q1!sE$>fBg00\[S2?Q1JO1O7O3i203ERRpB1120i212tppB0121!x<&@!u^+Q1~O2S2@!ub$S2A!xC,C!#313^0S2BQ1EQ2@!wa$!sq$BQ1Mf0!se&C!se,E!y&1DO4i221z!tU$2f0Q1}g00^L!s-%_a!v_'!#:{$2!}L%!v#$FO2S2GQ1nQ1lQ2EO2Q1f!s1$FO2!s<%g00`IQ2E!s9$S2HO2!#;#$!#;,%2I!sX'EO2S2Jg00`fS2Kg00aB!s]%f1O3pB0000i232Ha!tt$3S2LQ2JQ2K!sf'!t$/!sF$MQ1_g00afS2NO1Q1CQ2NO1g00bRS2OQ1E!s3$c0S2P!s3+NS2Qg00d2S2R!s;'d]S2Sg00e<S2TQ2Tg00e\S2Ug00f<S2VQ!sQ&Q2SQ!sG$Q!sB%`S2WQ1Eg00gKS2X!w\$lO2S2Yg00gnS2ZQ!s<&}O2S2[!x5$hUS2\O7Q!s}9Q!sx$Q2[g00i5g00i\!s6$!sm$!wE%9O3S2]O4Q2\O7O7g00j?!sq,UO2S2^g00jaf0f2g00kSS2_g00kmS2`g00lMS2aO2S2bQ1FQ!s9%mf0f2O2Q2aO3dg00mY!uC%f!z;$S2ci244__ffpB2124i258__varmap!s8$5i265__wit!s5$6Q1k!w|&1}!y>&}!x/$O2f0i277__arith!sT$7i287__sat12!s7$8i29!s7&3!s7$9O2S2dO6!#5d/}!#5]$20O4Q1|!w,%!vD$1Q1JQ22fJfifhQ1~fcfbfY!#5K5EfDfA!#5I;iO2S2e!#5I%e!#5I&Cf@f?OGS2fQ24Q25fK!#5B,e!#5B%S2g!tH%ffefdfHfGfa!#5H0!s[&2CO2fI!#745NfMfLOOfEQ2<fDQ2>fCQ!#3h,!}~%!um$:g00n8S2h!tV'vO2S2ig00oLQ11Q1QO1S2jg0104S2kQ2j!}j$10WS2l!s4%O2O3S2mO2S2nO2Q1:Q1FQ1@Q1BO1S2oQ2`Q2og011JS2pQ1JfCf0Q1\O4g012JS2qQ1Bg012lS2rfCf0g0140S2sQ1\!vj$>g014mS2tfI!#?,$S2uO3O2Q2=!t2&vn010!s#$20100Q!sy$Q2rfCg015U!x^$vg016]S2wQ1Y!#74$xO1S2yQ1`!s~$3S2zO2S2{O3i2:1b!vB$:S2|Q!#<y/MQ1vQ2nO!{U$!sB%DQ1`fHO1!s0$FQ!uh'Q!uc&Q2i!ud$!td-Q2if0!u9%!u14!tN$;1l!tN$;Q1|!st$aQ2`!t'/f0!su1!u<-}!s};!uH%Q2_!s^&B!s^&H!s^%~O2!x#$!sB'y!sB,30Q2~O3Q2B!sE$zQ1B!t['qQ1Bf0O2!t],D!sa&JO1O3O2O3i2<1o!tK$<Q2_!s\${O2Q2}f0O6i2=1H!}\$=!vO&B!vO'g017=!#:D%vQ2DQ1Y!#::'\!va$!uB$@Q1VO1!tN$!#:Z&O2S31!uE&!sE%g018XS32!sm%O2Q31O3eQ2_g019gS33Q1\!sW%!s1$g01:FS34!sv'!sS&Q1:Q2y!t#&:Q2iQ2yO3eO<O6Q!zn-Q2t!vW$2O2S35g01;S!s6$6!#@51Q2iO2!yc&g01<hS36!yu+6g01>CS37!sO%g01>hS38!}%$9Q2mO3S39O3S3:g01?SS3;!t^$j!sA$O6!wf%g01@j!va%3:Q1\Q35O5S3<!wt&30O2S3=O3e!x=&3<Q3=Q2oeO3g01BBS3>Q1JQ2f!#4Y$!#4FD2i!#4>RQ2kQ1>Q1i!#BI,2!#BO0!#Bp4!s/5;Q26O1S3?!#Bj,3@!#B{0!s$5S3AQ2lQ1>Q3AO2O3S3Bg01CXg01DD!th$=Q1iQ27O1S3C!sQ$!s7$!t$$2O3!sI,3?O1S3D!sI&3D!sD%mO4S3!#AE$4O1S3FQ24g01E0S3GQ1:Q!s+@g01E]!#DV$3H!wx$:fLO2S3IQ3H!#3V%:f\O2S3J!s8/dO2S3K!sp'!s`'TO2!sK$S3L!sP+hO2S3M!tH1!sV'IO2S3N!s~/`O2S3O!sN3P!s~+PO4!sR+KO2!uM7!s['Z!s[&!s5&G!sT,!sH'R!s}+Q!sM+fO2S3R!sx9V!sx1^O2S3S!sK3N!sK&O4S3T!t|%>!wJ=!s\'[O2S3U!t+/H!t~5S!t%-V!s:%!#Hl$3W!s|9W!u#1_O2S3X!sK3O!s|-Y!sR'Q2g!v|@!#3]$!v[%Z!so&aO2S3[!t,3Q!sN+!#:>&:feO2S3]!u&9U!sV+^!s8&]O2S3_!sN3M!sN+`O4!s$%fE!#N&3;Q!#M4+S3!tp$b!~{$Q2z!#@<+S3c!#85&!|q$d!t2$?Q3BO2S3e!#7[%dg01FJS3fQ1JQ2<O2Q3eO3dQ2_Q2`g01GLS3gO2S3h!#F4&1GlS3iQ3BO1Q3g!sR&1@Q1og01HlS3j!#WA$3kO1S3lQ2qQ3kQ1qQ!s?$Q3EQ3FO4O2S3m!tR&lg01IXS3n!s{&mO!te$JI!tb$!uF%fC!#7/%2u!#<6$g01KdS3o!tF%LlS3pQ1!uQ$q!t;$p!sJ%MUS3r!zi=!s+%`Q3_!yj%3]Q3^!xA+iO2S3s!xA9J!zE'3[Q3\!{z$3I!sK'!{/&f!vX$tQ3Y!|BF!#4:&3NQ3LO4Q!{f;X!tG+OQ!#3A-!#Ty2jO!#]c%2!{[3!{B'bO2S3uQ3QO4Q3RQ!~8%O4fFQ!#<'%<!sz&3FO2S3vO3fEQ2>O5f0O4O2i2>1xpB012>Q3og01N>S3wQ3cO2S3xf0g01OES3yQ3xO1O;g01PW!#C_$1v!#S8+F!#S8/3zf1O5!#L5,vO2S3{!s4$!#Dp$wg01QlS3|Q3z!{i$2!#LO%g01S>Q1J!#A~%dfJO1f=g01TYS3}g01U5!sD%!tL/G!tL1~!#Aa%GO1Q!#@S$JO1O1f2!#Ag7GO1O2S40!#Ag/Q32Q!sn$O2Q40!#A5%33!su&G!u%%O:O7Q1!{F%!#D#$g01VMS41!tB+O3!uI$W[Q1JfE!u'0H!u'042!u'&!s=$dfKO1f3!t~8H!t~%3!t~4!si$O2Q43!t~3H!w%&3}O;!#Ol$Q2rfEQ2yQ4!t<'!#f%$vg01Y0Q!t\+K!#Y7&1Z@S44!#VK&xO2S45!xL'!xA$1lO2S46O2S47g01ZkS48!#O{&fQ1Ef0!y{&!s4$Q1Eg01[PS49Q1ff1f0O2O1i2?1y!sM$?!sS%S4:!t0$l!v$$!#Uw%4;Q2xQ46g01[nS4<!t4'!s%/M!t@0!s19M!sS&!t%$g01\T!tg+]7Q1M!td&!|2$@1m!s]$@i2A1n!s1$AS4=!uo$v!tk'vO2S4>Q!#Mz%!#P7$][S4?Q33!tj,2w!sH$!tb83!xa%EQ2wf0O1O2!u}'@!wV$lQ4;O<S4AOBS4BO<S4Cg01^@S4DQ1kQ!|p1Q1\O1S4EO2S4F!|l$S4GO2S4H!sR3!~w$4I!}8&S4Jg01^gQ3{Q4G!sO0!tx/FO1S4KO2S4L!s_$g01_PQ3{Q3{Q2_p-0Q3{!za$!s1%Q3{O3eO3Q!y+=4:Q4FQ4LQ!xA_!wZ+4>Q4EQ4KQ!wEN4@Q1\Q3F!wK&!v6%MO<S4NOBQ2H!s%$!wf%!vm$O!}8$E!s@%O3eS4PO<O6S4Qf2O4Q4JQ2GQ2IQ2LQ2MQ1_Q!#_P-Q!#_K%Q!#_F%!#]jAYQ2Zg01`6S4RQ!#]k'1vO2Q2YO3S4SO!#]k$Q2^Q2c!#\Y$!#\M$!#\D%47f0!#[y$!#[n$!#[c$S4Ti2B3HB!sB%BO4Q45Q1|!#Op$!s+$!xm$2x!zS+!#b'%!{j%UQ!~u&!sI$!z,%V!v>&W!s?&46!vj&X!s?&Y!xuBVQ4X!xuc2xQ46Q4BQ4EQ3FQ!x1-4OO<S4ZQ4DQ45Q47!t[A!#4-$!#3{$!{m41lO1S4[O2S4\!zvl!#3G&4[Q!~I%]O<S4^f0O4S4_!u#$DQ4HQ4JQ4Qf4!z$r!yu%4S!yx&3FO2O3S4`Q2ZQ!#dh'!y{=Y!y{9a!yt%i2C4dHa!sI%CO4Q4Weg01`YS4bQ1AQ1`fMO1O2g01a9S4c!s4$6!zA/Q!sO%!#:V$M!#<w%!zS'S4deQ4d!}['xO2S4eg01bI!}`'xQ46O3S4fO1S4gg01cTS4h!t%6O!t%'S4i!#;^$diQ2!#cn$lO2S4j!s4&3F!#[E%!#8P&k!s4'wO2S4lQ2=!#uk$5S4mf2f1g01f5S4nQ4fQ1k!tg&!|M&iO2S4oQ4IO3S4p!#Ax&v!uA&q!s7&4o!t'&rQ2KO2S4sO2S4tO2f0Q4nQ4pQ4tg01fPS4u!t',!}9%vQ4X!{-'MQ1l!xO%2S4wg01fnS4x!zz/f0!sF$i2D1t!zk$D!va%f0O6g01gKS4y!yE$wQ4Xg01ggS4z!#>M$Q3FO3O4O6S4{!td$qQ4sg01hJS4|Q1vO1S4}!s?$rQ2KQ4|Q1wO1S4~Q3}!#MM&g01hkS50!uy%Q4oQ4mO4eO7g01j6S51!vS%!|F$m!sU$kEQ1C!#AI$!#BH%WQ1]fIO!#xA'^f_!sC,^f`!s3/i!s3/j!s3/Q!#C4-!s$-2!t=+!#>C%jO2S52g01lS!tX,!#ID&q!#ID%f0Q2wQ3|f0O1O1Q1jO5g01m_Q1JfL!uJ$!zB$RO1O1S53Q3F!sj,r!sj&S54f1Q1jQ4Mg01o5S55Q4!#HC'!|<153!{0$56O2S57!|9%58Q!vw+57!v^$S59O2S5:f2O3Q55Q58Q59g01oPQ45Q!s>%O3f0fDQ44g01okS5;!t=&54!ur&<!zk%5=!zh$vQ54O2S5>O2Q!sR%5<Q4!tV$?!sG$X!sG&@O2g020EQ5=Q5>Q5?Q5@!#7?@5<Q5<!w=&5<O2!#8@'O<!#9UAv!#9Un3FQ3FQ4MOBQ54Q54!t`'4O2O<O6Q4DQ58Q!#;O'56!#4Z&5A!uVB7!sY$\!s@/56O1S5BO2!u5g\Q4]Q56Q5B!u&'B!#Js%E!s=%O3e!#;{+PO<f4O4Q5A!#<#,^f6O4!#:02:O4Q4Jg020m!#6Q/U!#6Q$S5CO1!uh$lQ2wQ5C!#7e$!#:^+p-0p-0!uL-UQ2Ng021RS5Dg022>S5EQ1Eg022gS5!#6>$[O2Q!s<$Q!s7&Z!s73X!#oa%!s6'YO!{5$S5GO3g023PS5HO2!#<'&O3!#{Y+24<S5I!t@%4ZS5JQ1Ef2O2S5Kf1Q!s5%3O2O4S5L!#<S&g0258S5M!#<X8!#<o=g025\S5N!tr$!$0z%2S5OQ2Zg026?S5P!uK$!sG%3O2S5Q!#D<&!}7$RO3!#=<'=Q2TO1Q!tUV!t/'2!tP+SQ2ZQ5O!t&KQ!tAU!u<&!$,e=!s%P;!s%:!sA>!s%%!$5&,!s$,S5T!s=7!s$QS5UO2!vf$!#H}&g026bS5!v58f5O6!w0,g027F!v\8!sd:6O6!#CqA`Q2Z!#Cw%!y[,TO2S5WO3S5X!tr&O7O8O8O8!#C|:i2E4__x1pB012Ei2F4__x!#J@$Fi2G4__x!#v}$Gi2H4__p!sP%Hi2I4__p!sP%I!~U4ff2Q1hf0!{>$O2!s7$f3O2!#;&%5Uf3O2f5O2Q5;f7!#9D%1Mf!$5K&!$/r0!$-|,E!s+$F!s+$G!s+$H!s+$If0!#7O%!#<\'yO2S5Y!sw$!$$[$46!tX$Q!$>L,!zp~!zp&;Q!z;gO2S5ZfQ!u105YfFfGfzO8!#I+4i2J4cstr!s4$J!#I7$!#I/$i2K4dHl!#I=$KO4O>!#\E+LQ2yQ53O3Q54f1O4Q44!#8|&C!#8u/9!#L#$4T!t$%!#Q/1!#Pg$4WQ4YQ4ZQ!#Lf4;!se&a!tg/!#Jp$Q!#Jk'TO1O2Q4c!s/$!#Jf<!v{%!#Jf,5[eQ5[Q4eQ4gQ!#J>7V!sY'S5\!#EV$f2f1Q!#IM75\O2S5]!#IM$5^Q1kQ!#IB'5]!#IB$5_!#IB$5`O2S5a!#IB&5^Q5aQ!#Gh'5`Q!#G[$!sU$Q!#GS/!#CU,]!#GN&Q!#GI$!tq'O4Q4nQ1kQ2K!s+0!tH%bO2S5c!|n&!u8+v!#MH$5d!sX,!s@+1vO3S5e!s7'wQ1wO3S5fO2S5gO2S5hO2S5i!t-$Q4nQ2KQ5cQ3}!s2'b!s2,2KQ3}!uD$S5j!uE$4nQ!sa$!s/$dQ5h!#@4%!}8$!sg&g!sg&5eQ5fQ4>!#HT&wO2!v3&!v>%g027jQ!#eU%!$3v6!wI$k!~A%5k!$3v%Q1Ug0296S5lg02:CS5mQ2=!#6L%!s-9!$H1$5lQ5mQ4j!sD+4kQ4l!$F_$5l!#Ja$S5nO3S5oeQ5og02;P!tj<xO2S5p!tj&p!tj&S5qfRfR!#JK+XO1O1S5r!xX%Q5nf1f0fCQ2bO<Q1zQ5qfRQ2rfR!}V$rO3O3g02<dQ1JfSfS!#g3+!$Ot$5sfCO6Q!$H$$SQ2r!sI%5s!s_&>7Q1JfTfR!#6&+z!#K`'t!te,Z!st%u!|2&3fIO:Q1e!#33%T!sz$uO3fRQ5tO4Q2rfU!tY,[!|s$3Q1!#Ex$!$09$1F!s0$Q2rfV!sQ,!$Qi$3O3Q!$';%2f^f}f|Q1~fwfvfmflfkfjfifhfg!$'I%YfXfU!w=<}O2S5v!w=&v!$9y&WfTfSOGS5w!#t>B!#rq'O!#{0-pO2S5x!s8/!xM$y!sV-M!#y4$5zO4S5{!sL&|O2S5|!t&4_!sp/tO2S5}!sD-K!sp&~O4O4S60Q!#|R+!#tC6nO2S61!sZ%62Q3U!sq-R!s=&3!t<+zO2S64!sp9jO2S65!sY&6!s;&rO2S67!sz-u!sG&8O4S69O4S6:O!$#{HoO2S6;!se&<Q3J!s|-t!s=&=O4S6>!#w$;kO2S6?!sR&@!s;&sO2S6A!sQ3cO2S6B!sQ$O4S6C!#wS45v!{`%6DO2S6EO2S6F!tE1!#wU&uO2S6G!t}-]!tQ&!x5,yO2S6I!u+33s!sO&J!sM&qO2S6!$-g,3[!sG&LO4S6MO4S6NO4S6OO4S6PfYQ3bfXQ2>f1!$3C;!s%%!$Nu-!s%>8O1S6QO1S6R!#?P2S6S!s95T!$32%6TO2O3S6Ug02?H!$2b&l!$2}+!sc$!$2}&1!tX$a!si%V!tz$5O1S6WQ2lQ6VQ6W!st%XO2S6YQ3FQ24Q!ue$!$&O41;Q2:!ta/ZO2S6[!v42O7Q2_Q!$&H'6UO2S6!$:}&dQ!$&C$3bO2Q6\O3dQ!$&3&Q3iQ6U!$&--!$%n4!tp$O4O2S6]!sx&lQ3n!s^%6]O3dg02@4!x@$oQ3wQ24!{s=!s+$6LQ6!~E%Q6IQ6JO4S6!$,u&}O2S6_!y_4S!sU&GQ6!{8&`Q!$4H'6>!sc&{O2S6aQ6CO4S6b!}ND!#5&%S6cQ3_Q5z!$%2=lO2S6d!sU&eQ5}Q5~O4S6f!$%;:~O2S6g!#IL'S6h!t#1!|j'vO2S6iQ63O4Q64Q!#3Y$jO4S6kO4S6lfZf0fYQ2>f2!$IF,!#KE$?!$%e%3bQ38Q6VQ19Q6XO3O3Q6[g02AGQ3aQ6Z!z2$X!#?N%6ZO2O5O4!#9j%5w!z8%!yi4!$=<<!zY+!s52;!sA:bO1S6m!{&/n!|x5o!s95p!}3'p!|=%qg02BYS6rg02CES6sQ2a!$<}+13O1!}F-o!}F%S6t!sI&2E!sD-n!}d,2j!s8$mO1S6uQ!$LP$6u!sb%vO5S6w!}W&!{$00Q3SQ6:O4S6xQ2>Q!#4`$y!}y6!v1'29O1S6zO1S6{!u\+2S6|!~%4S6}!~+1qO2S6~!~+26[O2Q6~!~+4q!~+Bw!~+'70!~+0qO1Q70!~+%D1S71!$4r-1!z$&6EQ!$Eg'6vO3O3S72Q1]Q1Dg02EKQ19g02F4!s-&Rf0O1O4i2L2bs!zq$LS73f^Q!#32%!$5G+Q3rg02GRS74!wj$:Q6tf0Q6lO5fZ!tK'[Q3vO3!{t$O5f2O4!$#S&!#4#%6}O2S75g02HBS76Q1Jf1Q6Df<Q!$mb9!s%m]!z}477!s958!s959!s95:f^Q72f!$Nv$!$/q0^f^O!$jv%2I\S7;Q72!#=b&P!#9\$7<O2S7=Q1MQ6DQ2wQ7:!#P_$uQ1:!sU$!#4W&6D!{O$S7>O2S7?!s?&7=!sS8!$L,$6EO2S7@!|/%2Q7?Q3;Q6E!|B$vO3Q36!s|'O6Q!#qM%!#5q%O1S7AQ7>!t}'MQ1T!sn&S7BQ!#qJ$7BQ7>Q4z!#@'$Q6u!#qE$O6g02K4S7CQ5vQ7<Q1TQ7!v>%EQ7<O2O5O5O:Q3yQ75O1O;!#53,yfYQ!|s4!#53B2!#4y0!#5306RO1S7DO1S7E!x+5F!s95G!#4w%7GO2O3S7HQ6rQ!#4m-!#>X$!#4J$!sg$!sM$I!#4h5!t@$!#4h/17O1S7J!#4h%7J!sb%KO5S7L!#4h/!#4W$!#;O46!$P&$:fwO2S7MQ6=O4S7NQ3W!#<7$7OQ6FQ6NO4S7PO4S7Q!#@77!#5+/7R!#5+47S!#5+/7HO2S7T!#5+2|O2Q7T!#5+27H!#5+@!ua$!#5+$U!#5+-!s^$7UO3dQ!#5#D7K!#5#$VQ1]Q73fw!#4U7Q!#4P'7If0!vh1`Q3XQ6bO4S7WQ2>Q6kO4!#4o-|!#4oA7SO2S7XQ!#4j/79fwQ7V!~n:w!~n%Q7;Q7V!~i-6O1S7YO2S7Z!~i-9!~i/V!~i07JO2S7[O2S7\!~i'Z!sS87@!y}%2Q7\!~^,7K!~^+!sD$!~^-7AQ7[!~V0!sf%S7]!~V']Q7[!~V,7J!~V'Q!~Q&Y!s=$9!~Q'Y!~Q0X!~Q1!z_$!z@4!#@^K!~Q7!s/&S!~-%^!s,%_!~H5`!s95a!~['a!}P%b!~[31iQ26!#@J-!sl$!sR$c!~`7_!~`4RO1S7d!~`'d!sb%eO5S7f!#@J;!s802Q!#EY%S7g!#E\'7hO4S7iQ2>Q!~V%j!#@l8;Q6zO1S7kO!~^-l!~^6m!~^1bO2S7n!~^27RO2Q7n!~^4b!~^Bf!~^+o!~^0bO1Q7o!~^Je!~^%p!~^&v!~^Cc!~^+!~M%!#6Z5cQ5yQ5zO4S7qQ3WQ6fO4S7rQ6hQ6jO4S7s!#3$/7R!#3$BmO2S7t!#3$18fvQ7p!#3$9v!#3$,p!#3$,!yL$uO2S7v!#3$,8!#3$-p!#3$0dO2S7wO2S7x!#3$&v!sS87@!zE%2Q7x!#3$,e!#3$+d!#3$4w!#3$0!sf$S7y!#3$&yQ7w!#3$,d!#3$2u!s=$8!#3$&u!#3$/t!#3$1jfYQ!zb4!#>SE!~q/!#>S1Q!~M%z!~`5{!s95|!~s'|!}c%}!~s3!$bY-!sg$!sM$~!~n7z!~n46O1S80!~n&80!sb$81O5S82!~n0!~;%!s2&OQ!#[E2!s+%!#R`&mO2S83!#R`$8!#T8'S85Q6IQ6MO4S86O4S87O4S88!#>a7!#3%/89!#3%48:!#3%0}O2S8;!#3%2lO2Q8;!#3%3}!#3%@!ur$O4O2S8<!#3%/}O1Q8<!#3%H8!#i}$8=!#3%%m!#3%B~!#>a7!w9&NQ!#WS&8>O4S8?Q2>Q!~p3l!~pB8:O2S8@!~p27fmQ8=!~p:m!~p,8=!~p-7O1S8AO2S8B!~p-7!~p-8=!~p080O2S8CO2S8!%0#&8B!sS87@!zG%2Q8D!~p,81!~p+!sD$!~p18C!~p0!sf%S8E!~p&8EQ8C!~p,80!~p28A!~p$7!~p&8A!~p/8@!~p1!zp$!zQ4!#>rE!~p=18!~J$8!#J/48G!s95H!~p&8H!}e%I!~p4D!~R,!sg$!sM$J!~p68F!~p0!#J{$!s/$!sZ%KO5S8L!#>X5!s+%5{Q5|Q6fO4Q3SQ7hO4S8MQ2>Q!~9%N!#X2;!ul$2!#RB%S8OO!~K-P!~K6Q!~K08IO2S8R!~K289O2Q8R!~K38I!~KB!#J-'8S!~K/!s^$8S!~KJ!#J-$8T!~K&l!~KB8J!~K+!~%%!~E&rQ6h!vf$!~7089!~7CQO2S8U!~711]flQ8T!~7:l!~7-T!~7,6mO1S8VO2S8W!~7,1]!~7/T!~706WO2S8XO2S8!x\'8W!sS87@!yn%2Q8Y!~7-!#J'+!sD$!~72X!~70!sf%S8Z!~7'ZQ8X!#U[,W!~73VQ1!wZ$!~7&V!~70U!~72NfYQ!z=4!~7:;!~:12!s%7!s>$!#Iy$O1S8[!~%5\!s95]!~<']!}9%^g02LEg02M1S8_!}z7\!}z,!sA3[!#>/0j!~=&1j!t&%`O4S8a!~=0!}v%!#>#+_Q86O4O4!#=<7!}o1b!#n$@8^O2S8c!}l3PO2Q8c!}l4^!}lBa!}l+d!}l0^O1Q8d!#bz$M]S8eQ!%S8$!#n-=6^!u]$5O4Q3XQ!#<N$f!}K0!#@e$0O2!}R&fZQ8b!#k1:Dg02O0Q8_!#3$0`!#3$$gf}!|%'g!vp&5vO2S8h!s?5!{`&lO2S8iO2S8jQ8h!sK66D!$@j$8kO2S8lQ8j!sK67@!$8w&8lg02OX!}6'`!}6+!sF$!}62k!}60!sh%S8m!}6'mQ8k!}6,1j!}6+!sk0iQ5vg02PnS8nQ5vO1!#`6%QOS8of}!s6$5!%5a%2hf^Q!%8:-:g02RfS8pQ19f0g02SKS8q!#g]$T0O2S8rO3g02TUS8sf_O1!%4;'!%<h%NQ19f!z;$t!s6$F!v9$p!v6$G!%K}&!sx$!{I-3!#5v$S8uO3Q!s~0!%:y%!#hi$!ss-f0Q!sS5!#6{$:Q8s!#ee$!#5x&tO2Q8o!s:$6Q1MQ8t!xV$Q8nQ8t!s;$37!u,$Q39O3S8vQ3;f^Q!%18/!u<+8vQ8r!tH%^O1Q1:e!$+V-_f~f}Q1~fxfwfn!$+X5ZfYfV!$+V56g!ym&wQ6g!$+O&XfUfTO!#}x&!|68~O2S8x!|9&S8y!|<7!#6T3!#6W,7D!#5j2z!#5j&z!#4f${g02Ud!#Xc&!#|J-R!#5b/1!#rJ2!xE&3!%59$8|!#5Q%!tr%!w~$!~44!#4r0{O2S8}!#4r2bO2Q8}!#4r3{!#4rA|!#4r'~!#4r/{O1Q8~O3dQ!#4mF!#4y/8Q67!#{F%4Q66O4Q8xQ7g!$|8%!wn%q!#C;&!#{<C!#|i%S90!#|l'91Q3W!#6'$!x\$p+01@O2S92Q8>O4O4f[f0fZQ2>f3!#5q4!zo&!{B%_!{B$!zy+_O1f0O5g02VPfUfXf2Q6gfRf5f4!$f=0!$RW/Q5DQ5GQ!$QR8Q!$Q#+!$OKXOQ2ZQ!$P`%SQ5RO3S9!$PMhQ!$P=8!s[F!tO+S94!$K=>!w8$E!s+$F!s+$G!vY-!$J[%1!~@%95O2!$y_$3!s/%!sC$!%YI$!$JE3!$J?1f0fY!#6b$p+01BO2S96!$Gj-fNfOO5!$Ge4!$JD28wO2S97eQ97eO8Q!%g_3Uf2O4g02XHQ1Jf3fWQ!#sq&!zA&!$3i$98!$c`/XO!$c`,n!$c9-o!s3/x!s3/y!$d/3!$c`4S99f4f<!zW7!$mt15I!x%$Kf!$n#'O4!zSC94!y#O!$QX%SQ5W!$X&'!y,I!x|,0Q!xr+Q1Mf!%/|&!xc5f0!w;,CO2S9:fZfOO3!xO5O8!$@W$!wr'98!$fT$Q9!#zg$2!$Lk$!$GC%!sz'AO2S9;!xJ$MQ9;!xC&<Q2w!#|@;7:O!#Gl29=O1S9>O2S9?O3S9@!t5&!t$%9<!{]&A!$|`/F!w,%!$aC-!s9+Q1EQ49!s7%f1f0O3O!$TT$!%&i%Q9;Q9;!#K,%9;O2Q9?Q9A!$bfb9<Q9!$fC&9<O2Q9>Q1j!$}KQ9=Q1jQ52O<OBO!zq5!zn3J!uY$O2!$ufH5Qg02Y[!zC'XQ!$_G/!zA?Q!w:'f0!x]%f0!$VG+O3!z3%!z,/DO2S9BO1!z%64Q9@!#Cu&!yP%6!sr%9>O2!s<$!zH$6fZf0O4!tN$2f1Q96f0O6!sC&5fYQ96O4g02ZB!#Ar%c!{M$p+01BQ1~f|f{frfqfpfo!#B$/^f]fZ!#Ax59:!$GF$9:!$K]&9Cf\fYfXOG!#=cEHQ6G!#=c%_Q84!#<a-BO2S9DQ91O4Q6B!#=T9A!#=T%EQ6aQ6@O4S9FQ92Q7NO4S9G!$:SD}!sg&HQ5|Q6eO4S9IQ3WQ7q!tZ/!~e$J!tR:!#?t$S9K!#?w&S9L!#?z&O4O4f^Q8sfcO1f]Q2>f6!#[<,9Mg02[QS9NQ!%{9%2[kS9O!s4%Q!s/~!s/AB!s%$kQ1F!#BrG!v&,!x;%S9P!vZ,FO2S9Q!xS%!s;+NO2S9R!s_-!$L5$S9S!sL/RO2S9T!t339D!ss2JO2S9!$Kq,6!%OG$S9VO4S9WO4Q!$IH+!sq1!si+!}/$X!s~2LO2S9Y!s~-a!s~&ZO4S9[!sO,PO2S9\!tv42!sv2HO2S9!%J9'HQ7!$ON%9^O4S9_O!%MgIp+01EO2S9`!t-2MO2S9a!sT,5|!t-&b!$Bj<!#:/'c!ss2IO2S9d!ss-y!ss&!|2$f!sQ/S!%Me:9J!s{2KO2S9g!vp-4!s{&hO4S9i!sO,OO2S9j!sv38x!sv2GO2S9k!sv-i!sv&lO4S9mO4S9n!}9$nQ8sfsO1fmQ2>fF!#Lj-4Q25fs!u>$!z2$Q1~f?f>f=!vq$!xv$f<f;f:f9f8f7f6f5p!#61'!v]$p+01@f~f}f|f{fzfyf4f3f2f1OO!tG20!#JN,3!|o$z!$V|:!vw&S9o!#6_%o!#QV&lf0!sc&{Q1J!s5-IQ1Jf0O2S9!%+g$e!s6$fj!sb&k!%l-%0Q!%u@-h!#D+/4!#El4i!%I]$!s$,i2M2m'pB012MO2i2N2t!#;6$NO2i2O2t5!s4$OO2i2P2t!#:&$PO2i2Q2t!#V2$QO2i2R2a7!s4$RO2i2S2a!sl%SO2i2T2a!sl%TO2i2U2a!sl%UO2i2V2a!sl%VO2i2W2a!#N8$WO2i2X2a!#@C$XO2i2Y2a!#>c$YO2i2Z2t!sP%ZO2i2[2t!sP%[O2i2\2t!sP%\!x;$Q!#77&!#7%~!#7%o9HQ!~n'9aQ!~P$!|4+QO2S9qQ!}k$67Q9n!#3n49[Q3WQ9_O4Q!#6o'9WQ!#7I'9SQ9QQ9PO4S9rO4S9s!|e$mQ8sfrO1flQ2>fE!|e4r!|`$!tR$Q1~!~7$!|h'Lp+01K!|h7!|c;x!|e-!tG1!|eRRO2S9t!|e&t!|e'k!|e1!s5+!|[1i!sX&!|[9g!|[Ch!|[3!|U'!|O'!|I'!|C'!|='!|7'!|1'!|''!{}'!{w'!{q'!{k'!{e'!{_'!{Y%f~!{H~!{HB!{?SEQ!#=/&9YQ9ZO4Q9\!zh%6KQ9s!{26i!{2$mO4Q9q!s:'fQ!#;`'9bQ9`Q9HO4S9uO4S9v!{2$lQ8sfqO1fkQ2>fD!{24q!{,$p+01P!{2&Np+01M!{5%Kp+01J!{57!{08w!{2-!tG1!{2R!~:$w!{2&w!{2'j!{21j!{29h!sX&!{29f!{2Cg!{2~!{2Ff}!{&~!{&9!zySK!#A8'9gQ9hO4Q9j!zW%5xQ9v!zy6W!zy$r!{K%!s:&_Q!#E['9ZQ9XQ9EO4S9xO4S9y!zy$kQ8sfpO1fjQ!&$90!zy&p!zt$p+01O!zy&!#@f$!zw,p+01I!z|7!zw5v!zy-!tG1!zyRPO2S9z!zy&z!zy'i!zy1i!zy9g!sX&!zy9e!zyCf!zy~!zy>fz!zq~!zq0!zhS0!#Ml'9UQ9VO4Q9R!zF%6;Q9y!zh6f!zh$u!{:%!s:&mQ!#IS'9hQ9JQ9KO4S9{O4S9|!zh$jQ8sfoO1fiQ2>fB!zh4o!zc$p+01N!zh&!zc3p+01Hp+01G!zk1!zf6u!zh-!tG1!zhROO2S9}!zh&}!zh'h!zh1h!zh9f!sX&!zh9d!zhCe!zh~!zh6fy!z`~!zWV6cQ!#QP&9dQ9e!#F]%uO4Q61Q9|!zW6_!zW$x!{%%!s:&rQ!#Uv'9VQ9DQ90O4S9~O4S:0!zW$iQ8sfnO1fhQ2>fA!zW4np!#>/'!zW&!zR8p+01Fp+01E!zZ0!zX5t!zZ-!tJ1!zZRNO2S:!#oK$Q:1!zZ'g!zZ1g!zZ9e!sX&!zZ9c!zZCd!zZ~!zZ-fx!zRy!zIS<!#Zp'9]Q9^!#Eg%xO4Q83Q:0!zI6m!zI${!zs%!s:&uQ!#YL'9eQ9cQ6cO4S:2O4S:3!zI$hQ8sfmO1fgQ2>f@!zI4mp!#=W'!zI&!zD=p+01Dp+01C!zL-!zJ5s!zL-!tM1!zLRMO2S:!%Tw$Q:4!zL'f!zL1f!zL9d!sX&!zL9b!zL/S:5!zO7c!zO~12Vfw!zGp!z>S2!#^>'9kQ9l!#E+%{O4Q6dQ:3!z>6r!z>$~!zh%!s:&xQ!#ba'9^Q92Q6<O4S:6O4S:7!z>$gQ8sflO1ffQ2>f?!z>4lp!#=,'!z>&!z9Bp!#U''!zA+!z?5r!zA-!tP1!zARLO2S:8!zA&8!zA'e!zA1e!zA9c!sX&!zA9a!#5gBb!z>yfv!z6g!z,R84!#k[&!#[@&Q9U!yc%6?Q:7!z,6uQ3WQ:2!zW%!s:&{Q!#ev'9lQ8xQ62O4S:9O4S::!z,$fQ8sfkO1feQ2>f>!z,4kp!#<['!z,&!z$Gp!#L&%!z,%!z'5q!z,-!tP1!z,RKO2S:;!z,&;!z,'d!z,1d!z,9b!sX&!z,9`!z,Ca!z,qfu!y}^!#4{Re!#n\&!#Z&&Q9d!yR%65Q:!%=\59x!yt$6!zF%!s:&~Q9Q!s2'P!#y9&S:<O4S:=!yt$eQ8sfjO1fdQ2>f=!yt4jp!#<-'!yt&!yoJ}f|!yq$!yo5p!yq-!tM1!yqRJO2S:>!yq&>!yq'c!yq1c!yq9a!sX&!yq9_!yqC`!yqift!yiU!y`S@!#w>&!#Xi&Q9]!y>%3sQ:=!y`6{!y`$9!z2%!s:%:2!zF$IO4S:?!yO$dQ8sfiO1fcQ2>f<!yO4ip!#;?'!yO&!yJI{fzf5!yJ6o!yL-!tJ1!yLRIO2S:!$L8$Q:@!yL'b!yL1b!yL9`!sX&!yL9^!yLC_!yLafs!yDL!y;S6!#ya&!#W<&Q9k!xq%3MQ:?!y;6~!y;$<!ye%!y;&6!yy$FO4S:A!y;$cQ8sfhO1fbQ2>f;!y;4hp!#:M'!y;&!y6H!#3Z6ofn!y8-!tG1!y8RHO2S:B!y8&B!y8'a!y81a!y89_!sX&!y89]!y8C^!y8Yfh!y0C!y#SJ!$+T&!#Ud&Q9Q!x]%3tQ:A!y#5:2Q3WQ9I!yQ%!s:&9!ye$LO4S:C!y#$bQ8sfgO1faQ2>f:!y#4gp!#9X'!y#&!xz[mfl!x|+!tD1!x|RGO2S:!$X$$Q:D!x|'`!x|1`!x|9^!sX&!x|9\!x|C]!x|Qfg!xt:!xkR5z!$-L&!#T-&!#8K&Q3RQ:C!xk66!xk$F!y=%!s:&<Q!$9U%S:E!xk$aQ8sffO1f`Q2>f9!xk4fp!#8t'!xk&!xfZkfj!xh&!tA1!xhRFO2S:F!xh&F!xh'_!xh1_!xh9]!sX&!xh9[!xhC\!xhIff!x`1!~DS=!$5z&!#RG&!#7g&Q3]Q:E!xW69!xW$L!y%%!s:%9IQ9cQ7qO4S:G!xW$`Q8sfeO1f_Q2>f8!xW4ep!#88'!xW&!xRYifh!xT$!t>1!xTREO2S:H!xT&H!xT'^!xT1^!xT9\!sX&!xT9Z!xTC[!xTAfe!xL$!xCS3!$7M&!#P]&!#7'&Q3KQ:!$C:5:<!xC$1!xm&!x2%_Q8sfdO1f^Q2>f7!x24dp!#7C'!x2&!x,XgffOO!t;2!x/I9!#=8%9!#=8']!wz1]!wz9[!sX&!wz9Y!#_,0I!w}7Z!w}9f6Q4n!wl&9M!vE&!$Iu0!v@ZfeOO!$Fd=:J!vE+9Cf\f6O3S:K!v#,!s8&L!s8$K!v&,6fZQ9:O4S:M!v,,6!v,0X!v,1NO4S:O!v05Yf6O4S:PO2S:QO2S:RO2S:SO2S:TO2Q2_Q3wQ:J!%s]$:KQ:Tf9!s1$LQ:Sf8!vV$KQ:RfG!s<$MQ:Q!%wD$:OQ:P!'%6/!tt%7Q2CQ:I!$NG&g02\E!tb&!u;%1vQ:5Q:N!&{H+!uA$DQ1!'@V$2]fS:UQ1Af0!uW$AO1S:VO3Q!s;$Q1`!xx$:VO3!$kM%!$TH$D!sF,X!sF'2Q1`fbO1fS!$js%Dg02^CS:WQ:5O1Q:WQ:NO1!&[:,|!s7%2g02_VS:X!&&K$!$]b-O2S:YQ5ZQ5bQ!s/%!sL%1lQ:HO2S:ZQ1nQ:HQ2HO2!sK$!s7%!&VF$Q5ji2]2H!zW%]i2^2H!$<{$^fPO5i2_2H!$<}$_!s+$=!~&$O5g02`3!tj$efFO:Q2@Q2dO6f3O4!s$M!$RSS!$R/&Q9MOHeO4i2`2S!&$B$`!s+$=i2a2FR!s2$ai2b3MR!'/p$bOBi2c3sfE!s5$cOB!s$/i2d4Heqm!sB$di2e2m!&&-$e!t&%i2f2WM!s2$fi2g2MU!s2$gi2h3dWD!s3$hi2i3dSC!s3$ii2j3dHd!s3$ji2k3dHl!s3$ki2l3dH!&%`$l!tw'm3zhS!s3$mi2n3zhL!s3$n!ss%!sl%!se%!s^%i2o2C!'#S$oi2p2MI!s2$pi2q2H!&&^$qO!s-%c!wb'!s4$!x:%0fdf;f6O7!'2B+G!%w-%`f_!&{:7BfAf>!#;c:ffO2S:[!#;`%[!#6d&@f=f<!$V{$25fH!$xm+:[!'@Z&!'@V$bfafEfD!'@V-fXfW!sW,1r!'@S&F!'@O6fJfIOOfBQ2<fAQ!#rI0O3S:\eQ:\!x:%!'6w$gi2r3SP!y?%ri2s4LOL!$c-$si2t2LO!s2$!&M>$`!vR%i2u2EW!s2$u!s+$!'<M$pi2v2MR!s2$vi2w2TP!s2$wi2x4errv!s4$xi2y2s!sv%yi2z2l!'+v$zi2{4junk!s4${!s+$@i2|2fc!s2$|i2}1!$jp$}i2~2e!$Id$~i302lwpB0130i312b!s2%1i322e!s2%2i332r!ts$33i342!&7{$3!#5_$N!s+$!u]%!u#%Qi353s1!sK%5i363s1!yE$36i372s9!s2$7i382s8!s2$8i392s7!s2$9i3:2s6!s2$:i3;2s5!s2$;i3<2s!tB$3<i3=2s3!s2$=i3>2s2!s2$>!tN$!va%S!s+$T!s+$U!s+$V!s+$!w?%X!s+$Yi3?2s!tw%?i3@2s!tv%@!sD$Z!s+$[!s+$\!s+$1i3A2gp!sJ$Ai3B2s!s2%Bi3C<CEIL_RANGE__pB213Co").
Qed.
End WithCeiling0.
