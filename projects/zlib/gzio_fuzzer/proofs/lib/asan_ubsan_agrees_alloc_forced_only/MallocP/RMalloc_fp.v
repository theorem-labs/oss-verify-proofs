(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/MallocP/RMalloc_fp.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocKit_A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Export Malloc_fp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RF_enframe RMallocKit_A.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMalloc_fp () := KReplay.lz_vm "#$:1C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t;~;!t;-!t5v=!s,%Facts_A9mf_active!t9o7!t2%P:R!s/%Rep<ref_reserved!uM~!uM%;fact!uOv4Spec!t@&5stripI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z01!s`>t!s`@2!sD=8positive!sKI1!sKG3!ut82eq00I!tu?0!wZ{;m_sizeclass!t2{<get_meta_recC!xm8not!tL{4optr!{9|m_memK!uJ19Datatypes6option02!uS|aptr!yj:x00I!tEz6region!t/q!t&&9!s,%_fp7slot_ok!~w>3sub!sC=add!w?{6r_baseC!xh;3snd!~0>N!uJ?mul!u,{:get_strideC!x%~p>free_!x-$addr!|/D1I!sHC0C35stdpp4base6lookupI!s:'gma!s'%00C4!s:%7n!w:%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!xQ=fs!#4c{9s_!|q%sK!#9#:1!#>R~cts_A8mf_gmeta!t8~!t8%:fact!t:%!#4az4meta!#<6p!{\1Rep9meta!{\$!y-{7m_avail!#3C<p!#G&p!tK2free!#6R{:m_last_idx!t1~freeable!#;|8or!#BJ|8m_maplen!{J|ghdr!#6$+9decidable;prod_!#5]%!#5v2Z!#5v;>!s]$!#5y3!#6?,Z!sD-!vT{s_groupsK!vT~r!#9x=4bool!#=F=7testbitK!sgA1!xd{5rkind!zu}6r_kindK!u5~nd03!v~<6modulo!#9{~!#U0$sstart_of!vh{;round_up_pg!t2{5r_len!t+{4UNIT!#7C{size_!#QAs!t+&!#Es,lowbit_!}n&C4!z7&9micromega9SatDivModCZ_mod_nonneg!s,&!zh<>pow_pos!sN&!#9X74True!#3T=:pow!sf9!#3W+:comparison!#4F>!sL%e!#4F<list02I!uv5:ZM!s1';!s|%!wJ$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!#8{=!sF$!vF76VarMap1t03!sD@1!sD@!wt7!sD,!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKi!#R?-!u|3uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!zRF3Op203K!uOA!t8F!uRG5!sJF3!u$I5!wp<8B!sq&!sH6!{e-CZ!sT$Checker_sound!sXA=!sX0C!zU<4find!#Q|73and!#Q}xF_m!sB&ast;!#8=%pow2!#6';4land!#Ml<opp!#c?76eq_ind!sB88!sB%_r!x1I!#T~~!#T~$=mf_free_clearK!#Ln:1!#=vz2IB!#38<prod!#TMw<!s,%Blocks5block!zk+5Lists4List2In!tK~!tK$8blk!#Uts!t7<addr!uH~!uH-iz!#P%'!#`<%;from_!s2%!#^~;2idK!x}A!#pa=1N!|?~!|?'7mf_hdr0!#8=D3!#OCz7cellval!#OE|9cell_rea!#Zv|get_shadowK!vE~!vE$1!#d^9x01C;!tJm!#}F2_fp<WithCeiling09FASTFACTSAr!#uT-_st!#rj{;m_set!#aV$K!#MV~!#qN'!#A>E5!#;CC!#IS%!sOL7!tCE7!#3>?2!sgE4!#>H<div!sC<Dmul_le_mono!#PA&!#f%<Bdiv_lt_upper_boun!}8|7s_slots!#60~cts_AAmf!t8%_complete!xEK4!w\>3Pol!#8[?Z!#GN7!#Gr26!#VT~p7az!~E$!#D:79False_i!#E:=7div_mo!sG==mod_pos!yA%!#<%;!#Us-2!#5d7!#W%$!#<,o3Lib9LiaTuning9zify_don!#k'85!v'$!#W`==add!|V+r!sM<Amul!#Z80".
Open Scope Z_scope.

Notation RMFACTS := (@MFACTS_g ref_reserved).

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma rreserved_disjoint2 : forall b n, ranges_free ref_reserved b n = true -> 0 < n ->
  (b + n <= 0x10000 \/ 0x2d000 <= b) /\ (b + n <= 0x2d000 \/ 0x60000 <= b).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros b n H Hn. pose proof (rreserved_disjoint b n H). lia. Qed.

Lemma wr8_comm p q v w st : fst p = fst q -> snd p <> snd q -> wr8 p v (wr8 q w st) = wr8 q w (wr8 p v st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hf Hs.
  assert (E : forall (a b : aptr) x y s, fst a = fst b -> snd a <> snd b ->
     wr8 a x (wr8 b y s) = set_shadow (<[fst a := mkShadow (<[snd a := (Z.land x 255, s_tick s)]> (<[snd b := (Z.land y 255, s_tick s)]> (r_cells (get_shadow s (fst a))))) (r_hav (get_shadow s (fst a))) (r_havp (get_shadow s (fst a)))]> (s_shadow s)) s).
  { intros a b x y s Ef Ns. unfold wr8 at 1. unfold upd_shadow. rewrite Ef, get_shadow_wr8_same. cbn [r_cells r_hav r_havp].
    rewrite s_shadow_wr8, <- Ef. change (s_tick (wr8 b y s)) with (s_tick s). rewrite insert_insert_eq. reflexivity. }
  rewrite (E p q), (E q p) by (congruence || (symmetry; congruence) || auto). rewrite Hf.
  rewrite (insert_insert_ne _ (snd p) (snd q)) by exact Hs. reflexivity.
Qed.

Section ENFRAME.
Variables (st2 : mstate) (m4 : mem) (g b : aptr) (r : region) (k n off : Z).
Let mr := get_meta_rec st2 g.
Let stride := get_stride mr.
Let B := conc st2 b.
Let P0 := B + 16 + stride * k.

Hypothesis MR : rmrep st2 m4.
Hypothesis TK : ticks_ok st2.
Hypothesis Hmem : m_mem mr = Some b.
Hypothesis Hr : (s_regions st2) !! (fst b) = Some r.
Hypothesis Hk : r_kind r = RKGroup.
Hypothesis B0 : 0 <= snd b.
Hypothesis K0 : 0 <= k < 32.
Hypothesis SPAN : snd b + 16 + stride * (k + 1) <= round_up_pg (r_len r).
Hypothesis S16 : 16 <= stride.
Hypothesis S31 : stride - 4 - n < 2^31.
Hypothesis NOGRP : forall b' gh, (s_groups st2) !! b' = Some gh -> fst b' = fst b ->
  snd b' + 9 <= snd b + 16 + stride * k - 4 \/ snd b + 16 + stride * k + stride - 4 <= snd b'.
Hypothesis OFF0 : 0 <= off.
Hypothesis N0 : 0 <= n.
Hypothesis FIT : 16 * off + n + 4 <= stride.
Hypothesis Q16 : (stride * k + 16 * off) / 16 < 65536.

Lemma rconc_b : B = r_base r + snd b.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold B. apply (conc_region' st2 b r Hr). Qed.

Lemma rsk_nonneg : 0 <= stride * k.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply Z.mul_nonneg_nonneg; lia. Qed.

Lemma rwr8_rep : forall stx mx (o v : Z),
  rmrep stx mx -> ticks_ok stx ->
  s_regions stx = s_regions st2 -> s_groups stx = s_groups st2 ->
  snd b + 16 + stride * k - 4 <= o < snd b + 16 + stride * k + stride - 4 ->
  0 <= v < 256 ->
  rmrep (wr8 (fst b, o) v stx) (write_to_mem mx (wa (r_base r + o)) [b8 v]) /\ ticks_ok (wr8 (fst b, o) v stx).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros stx mx o v MRx TKx ER EG Ho Hv. pose proof rsk_nonneg.
  split; [|apply ticks_ok_wr8; exact TKx].
  apply (rmrep_wr8 stx mx (fst b, o) v r MRx TKx); cbn [fst snd]; [rewrite ER; exact Hr| exact Hk| lia| |exact Hv].
  intros b' gh Hb' Hf. rewrite EG in Hb'. destruct (NOGRP b' gh Hb' Hf); lia.
Qed.

Lemma rwr16_rep : forall stx mx (o v : Z),
  rmrep stx mx -> ticks_ok stx ->
  s_regions stx = s_regions st2 -> s_groups stx = s_groups st2 ->
  snd b + 16 + stride * k - 4 <= o -> o + 2 <= snd b + 16 + stride * k + stride - 4 ->
  0 <= v < 65536 ->
  rmrep (wr16 (fst b, o) v stx) (write_to_mem mx (wa (r_base r + o)) (le2 (wz v))) /\ ticks_ok (wr16 (fst b, o) v stx).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros stx mx o v MRx TKx ER EG Ho Ho2 Hv. pose proof rsk_nonneg.
  split; [|apply ticks_ok_wr16; exact TKx].
  apply (rmrep_wr16 stx mx (fst b, o) v r MRx TKx); cbn [fst snd]; [rewrite ER; exact Hr| exact Hk| lia| lia| |exact Hv].
  intros b' gh Hb' Hf. rewrite EG in Hb'. destruct (NOGRP b' gh Hb' Hf); lia.
Qed.

Lemma rwr32_rep : forall stx mx (o v : Z),
  rmrep stx mx -> ticks_ok stx ->
  s_regions stx = s_regions st2 -> s_groups stx = s_groups st2 ->
  snd b + 16 + stride * k - 4 <= o -> o + 4 <= snd b + 16 + stride * k + stride - 4 ->
  0 <= v < 2^32 ->
  rmrep (wr32 (fst b, o) v stx) (write_to_mem mx (wa (r_base r + o)) (le4 (wz v))) /\ ticks_ok (wr32 (fst b, o) v stx).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros stx mx o v MRx TKx ER EG Ho Ho4 Hv. pose proof rsk_nonneg.
  apply (rmrep_wr32 stx mx (fst b, o) v r MRx TKx); cbn [fst snd]; [rewrite ER; exact Hr| exact Hk| lia| lia| |exact Hv].
  intros b' gh Hb' Hf. rewrite EG in Hb'. destruct (NOGRP b' gh Hb' Hf); lia.
Qed.

Lemma wr16_wr8_comm p q v w st : fst p = fst q -> snd q <> snd p -> snd q <> snd p + 1 ->
  wr8 q w (wr16 p v st) = wr16 p v (wr8 q w st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hf H0 H1. unfold wr16.
  rewrite (wr8_comm q (aadd p 1)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q p) by (auto || lia). reflexivity.
Qed.

Lemma wr32_wr8_comm p q v w st : fst p = fst q -> snd q + 1 = snd p ->
  wr8 q w (wr32 p v st) = wr32 p v (wr8 q w st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hf H1. unfold wr32.
  rewrite (wr8_comm q (aadd p 3)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q (aadd p 2)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q (aadd p 1)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q p) by (auto || lia). reflexivity.
Qed.

Lemma renframe_mrep :
  let res := enframe_at st2 g k n off in
  rmrep (fst res) (renframe_tail_mem (renframe_off_mem m4 P0 off) (P0 + 16 * off) (P0 + stride - 4) n k ((P0 + 16 * off - B - 16) / 16))
  /\ ticks_ok (fst res)
  /\ conc st2 (snd res) = P0 + 16 * off /\ fst (snd res) = fst b /\ snd (snd res) = snd b + 16 + stride * k + 16 * off.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  pose proof rconc_b as CB. pose proof rsk_nonneg as SK.
  cbv zeta. unfold enframe_at. fold mr. fold stride. rewrite Hmem. cbn [default from_option id fst snd].
  unfold aadd. cbn [fst snd].

  set (stC := if negb (off =? 0) then _ else _).
  assert (PRE : rmrep (fst stC) (renframe_off_mem m4 P0 off) /\ ticks_ok (fst stC)
                /\ snd stC = (fst b, snd b + (UNIT + stride * k) + UNIT * off)
                /\ s_regions (fst stC) = s_regions st2 /\ s_groups (fst stC) = s_groups st2
                /\ (forall q, conc (fst stC) q = conc st2 q)).
  { subst stC. unfold renframe_off_mem. destruct (Z.eqb_spec off 0) as [E|NE]; cbn [negb fst snd].
    - subst off. rewrite Z.mul_0_r, Z.add_0_r.
      split; [exact MR|]. split; [exact TK|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros; reflexivity.
    -
      rewrite (wr16_wr8_comm (fst b, snd b + (UNIT + stride * k) + -2) (fst b, snd b + (UNIT + stride * k) + -3)) by (cbn; lia || reflexivity).
      destruct (rwr8_rep st2 m4 (snd b + (UNIT + stride * k) + -3) 224 MR TK eq_refl eq_refl) as [M1 T1]; [unfold UNIT; lia| lia|].
      destruct (rwr16_rep _ _ (snd b + (UNIT + stride * k) + -2) off M1 T1 eq_refl eq_refl) as [M2 T2]; [unfold UNIT; lia| unfold UNIT; lia| lia|].
      destruct (rwr8_rep _ _ (snd b + (UNIT + stride * k) + UNIT * off + -4) 0 M2 T2 eq_refl eq_refl) as [M3 T3]; [unfold UNIT; lia| lia|].
      unfold UNIT in *.
      replace (P0 - 2) with (r_base r + (snd b + (16 + stride * k) + -2)) by (unfold P0; lia).
      replace (P0 - 3) with (r_base r + (snd b + (16 + stride * k) + -3)) by (unfold P0; lia).
      replace (P0 + 16 * off - 4) with (r_base r + (snd b + (16 + stride * k) + 16 * off + -4)) by (unfold P0; lia).
      split; [exact M3|]. split; [exact T3|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros; reflexivity. }
  clearbody stC. destruct stC as [stc p']. cbn [fst snd] in PRE. destruct PRE as (MC & TC & -> & ERc & EGc & CONCc).
  cbn [fst snd].
  unfold renframe_tail_mem. cbv zeta.

  set (po := snd b + (UNIT + stride * k) + UNIT * off).
  assert (Epo : P0 + 16 * off = r_base r + po) by (unfold po, P0, UNIT; lia).
  assert (Eq : (P0 + 16 * off - B - 16) / 16 = (po - (snd b + UNIT)) / UNIT).
  { unfold po, P0, UNIT. f_equal; lia. }
  rewrite Eq.
  assert (QB : 0 <= (po - (snd b + UNIT)) / UNIT < 65536).
  { unfold po, UNIT. replace (snd b + (16 + stride * k) + 16 * off - (snd b + 16)) with (stride * k + 16 * off) by lia.
    split; [apply Z.div_pos; lia| exact Q16]. }

  rewrite (wr16_wr8_comm (fst b, po + -2) (fst b, po + -3)) by (cbn; lia || reflexivity).
  destruct (rwr8_rep _ _ (po + -3) k MC TC ERc EGc) as [MD TD]; [unfold po, UNIT; lia| lia|].
  destruct (rwr16_rep _ _ (po + -2) ((po - (snd b + UNIT)) / UNIT) MD TD ERc EGc) as [ME TE]; [unfold po, UNIT; lia| unfold po, UNIT; lia| lia|].
  replace (P0 + 16 * off - 2) with (r_base r + (po + -2)) by lia.
  replace (P0 + 16 * off - 3) with (r_base r + (po + -3)) by lia.

  unfold set_size, aadd. cbn [fst snd id].
  set (rsv := snd b + (UNIT + stride * k) + (stride - IB) - po - n).
  assert (Ersv : P0 + stride - 4 - (P0 + 16 * off) - n = rsv) by (unfold rsv, po, P0, UNIT, IB; lia).
  rewrite Ersv.
  assert (RSV : 0 <= rsv <= stride - 4 - n) by (unfold rsv, po, UNIT, IB; lia).
  set (stF := if negb (rsv =? 0) then _ else _).
  set (mF := if rsv =? 0 then _ else _).
  assert (PF : rmrep stF mF /\ ticks_ok stF /\ s_regions stF = s_regions st2 /\ s_groups stF = s_groups st2).
  { subst stF mF. destruct (Z.eqb_spec rsv 0) as [E|NE]; cbn [negb].
    - split; [exact ME|]. split; [exact TE|]. split; assumption.
    - destruct (rwr8_rep _ _ (snd b + (UNIT + stride * k) + (stride - IB) + - rsv) 0 ME TE ERc EGc) as [MF TF]; [unfold rsv, po, UNIT, IB; lia| lia|].
      replace (P0 + stride - 4 - rsv) with (r_base r + (snd b + (UNIT + stride * k) + (stride - IB) + - rsv)) by (unfold P0, UNIT, IB; lia).
      split; [exact MF|]. split; [exact TF|]. split; assumption. }
  clearbody stF mF. destruct PF as (MF & TF & ERf & EGf).
  set (stG := if 5 <=? rsv then _ else _).
  set (mG := if 5 <=? rsv then _ else _).
  assert (PG : rmrep (fst stG) (fst mG) /\ ticks_ok (fst stG) /\ snd stG = snd mG /\ 0 <= snd mG <= 5
                /\ s_regions (fst stG) = s_regions st2 /\ s_groups (fst stG) = s_groups st2).
  { subst stG mG. destruct (Z.leb_spec 5 rsv) as [LE|GT]; cbn [fst snd].
    -
      rewrite (wr32_wr8_comm (fst b, snd b + (UNIT + stride * k) + (stride - IB) + -4) (fst b, snd b + (UNIT + stride * k) + (stride - IB) + -5)) by (cbn; lia || reflexivity).
      destruct (rwr8_rep _ _ (snd b + (UNIT + stride * k) + (stride - IB) + -5) 0 MF TF ERf EGf) as [M1 T1]; [unfold UNIT, IB; lia| lia|].
      destruct (rwr32_rep _ _ (snd b + (UNIT + stride * k) + (stride - IB) + -4) rsv M1 T1 ERf EGf) as [M2 T2]; [unfold UNIT, IB; lia| unfold UNIT, IB; lia| lia|].
      replace (P0 + stride - 4 - 4) with (r_base r + (snd b + (UNIT + stride * k) + (stride - IB) + -4)) by (unfold P0, UNIT, IB; lia).
      replace (P0 + stride - 4 - 5) with (r_base r + (snd b + (UNIT + stride * k) + (stride - IB) + -5)) by (unfold P0, UNIT, IB; lia).
      split; [exact M2|]. split; [exact T2|]. split; [reflexivity|]. split; [lia|]. split; assumption.
    - split; [exact MF|]. split; [exact TF|]. split; [reflexivity|]. split; [lia|]. split; assumption. }
  clearbody stG mG. destruct stG as [stg r1]. destruct mG as [mg r2]. cbn [fst snd] in PG |- *.
  destruct PG as (MG & TG & -> & R2 & ERg & EGg).
  assert (KV : 0 <= Z.land k 31 + Z.shiftl r2 5 < 256).
  { rewrite Z.shiftl_mul_pow2 by lia. change (2^5) with 32.
    assert (0 <= Z.land k 31 <= k) by (split; [apply Z.land_nonneg; lia| apply land_le_l; lia]). lia. }
  destruct (rwr8_rep _ _ (po + -3) (Z.land k 31 + Z.shiftl r2 5) MG TG ERg EGg) as [MH TH]; [unfold po, UNIT; lia| exact KV|].
  split; [exact MH|]. split; [exact TH|].
  split; [|split; [reflexivity| unfold po, UNIT; lia]].
  rewrite (conc_region' st2 (fst b, po) r Hr). cbn [snd]. exact (eq_sym Epo).
Qed.
End ENFRAME.

Lemma rpres_enframe : forall (C : Z -> Prop) m0 m4 P0 stride off n k B,
  rpres_except C m0 m4 ->
  0 <= off -> 0 <= n -> 16 * off + n + 4 <= stride -> 4 <= P0 -> P0 + stride <= 2^64 ->
  (forall x, P0 - 4 <= x < P0 + stride - 4 -> C x) ->
  rpres_except C m0 (renframe_tail_mem (renframe_off_mem m4 P0 off) (P0 + 16 * off) (P0 + stride - 4) n k ((P0 + 16 * off - B - 16) / 16)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros C m0 m4 P0 stride off n k B HP OFF0 N0 FIT P4 PS HC.
  assert (L2 : forall w, length (le2 w) = 2%nat) by (intros; reflexivity).
  assert (L4 : forall w, length (le4 w) = 4%nat) by (intros; reflexivity).
  assert (HO : rpres_except C m0 (renframe_off_mem m4 P0 off)).
  { unfold renframe_off_mem. destruct (off =? 0); [exact HP|].
    apply rpres_write; [| lia | cbn; lia | cbn; intros; apply HC; lia].
    apply rpres_write; [| lia | rewrite L2; lia | rewrite L2; intros; apply HC; lia].
    apply rpres_write; [exact HP| lia | cbn; lia | cbn; intros; apply HC; lia]. }
  unfold renframe_tail_mem. cbv zeta.
  set (mE := write_to_mem (write_to_mem (renframe_off_mem m4 P0 off) _ _) _ _).
  assert (HE : rpres_except C m0 mE).
  { subst mE. apply rpres_write; [| lia | rewrite L2; lia | rewrite L2; intros; apply HC; lia].
    apply rpres_write; [exact HO| lia | cbn; lia | cbn; intros; apply HC; lia]. }
  clearbody mE.
  set (rsv := P0 + stride - 4 - (P0 + 16 * off) - n).
  set (mF := if rsv =? 0 then _ else _).
  assert (HF : rpres_except C m0 mF).
  { subst mF. destruct (Z.eqb_spec rsv 0); [exact HE|]. apply rpres_write; [exact HE| lia | cbn; lia | cbn; intros; apply HC; lia]. }
  clearbody mF.
  set (mG := if 5 <=? rsv then _ else _).
  assert (HG : rpres_except C m0 (fst mG) /\ 0 <= snd mG <= 5).
  { subst mG. destruct (Z.leb_spec 5 rsv); cbn [fst snd].
    - split; [|lia]. apply rpres_write; [| lia | rewrite L4; lia | rewrite L4; intros; apply HC; lia].
      apply rpres_write; [exact HF| lia | cbn; lia | cbn; intros; apply HC; lia].
    - split; [exact HF| lia]. }
  clearbody mG. destruct mG as [mg r2]. cbn [fst snd] in HG |- *. destruct HG as [HG R2].
  apply rpres_write; [exact HG| lia | cbn; lia | cbn; intros; apply HC; lia].
Qed.

Lemma rrdv_agree : forall st (m1 o : mem) (q : aptr) r (x : byte),
  rmrep st m1 -> unk_agree st o m1 ->
  (s_regions st) !! (fst q) = Some r -> r_kind r = RKGroup -> 0 <= snd q < round_up_pg (r_len r) ->
  ~ grp_hdr_cov st (fst q) (snd q) ->
  bytes_at psegs m1 (r_base r + snd q) [x] ->
  rdv pans_mem o st q = bv_unsigned x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m1 o q r x MR UA Hr Hk Ho NG Hb.
  unfold rdv. destruct (cell_read (get_shadow st (fst q)) (snd q)) as [v|h] eqn:E.
  - destruct (rmrep_shadow_read st m1 (fst q) r (snd q) v MR Hr Hk Ho E) as [RD Hv].
    pose proof (bytes_at_read psegs m1 _ [x] 0 1 Hb ltac:(lia) ltac:(cbn; lia)) as RD'. cbn [firstn skipn Z.to_nat] in RD'.
    rewrite Z.add_0_r in RD'. rewrite RD in RD'. inversion RD'. rewrite b8_unsigned by lia. reflexivity.
  - unfold pans_mem. rewrite (conc_region' st q r Hr).
    destruct Hb as (_ & _ & HB). specialize (HB 0%nat ltac:(cbn; lia)). cbn in HB. rewrite Z.add_0_r in HB.
    unfold mrd in HB |- *. rewrite <- (UA (fst q) r (snd q) h Hr Hk Ho E NG).
    destruct (m1 (wa (r_base r + snd q))) as [b|] eqn:EMX; [inversion HB; subst; reflexivity|].
    exfalso. pose proof MR as ((_ & WR & _) & _). destruct (WR _ _ Hr) as (RB0 & _ & _ & RBC & RF). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    pose proof (rreserved_disjoint1 _ _ RF ltac:(lia)) as D.
    rewrite ref_seg_rom_none in HB; [discriminate|]. rewrite wa_unsigned by lia. lia.
Qed.

Lemma rmeta_chunk_facts : forall st m g,
  rmrep st m -> meta_slot st g ->
  let G := conc st g in
  rw_cells psegs m G (meta_cells st (get_meta_rec st g))
  /\ 0 < G /\ G + 40 <= alloc_ceiling
  /\ (G + 40 <= 0x10000 \/ 0x2d000 <= G) /\ (G + 40 <= 0x2d000 \/ 0x60000 <= G)
  /\ (forall rid' r', (s_regions st) !! rid' = Some r' -> r_kind r' = RKGroup ->
        G + 40 <= r_base r' \/ r_base r' + round_up_pg (r_len r') <= G)
  /\ (exists rid0 r0, (s_regions st) !! rid0 = Some r0 /\ r_kind r0 <> RKGroup
        /\ lr_lo r0 <= G /\ G + 40 <= r_base r0 + round_up_pg (r_len r0)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m g MR MS G.
  split; [apply rmrep_meta_chunk; assumption|].
  pose proof MR as (WF & _). pose proof WF as (_ & WR & DISJ & _).
  destruct MS as (a & ara & kk & Ha & Hkk & Eg).
  destruct (rarea_conc st a ara WF Ha) as (rga & Hra & Ca & Sa0 & Sa1 & SaL & NK & RaB0 & RaAL & RaC).
  pose proof (rarea_lr_lo st a ara rga WF Ha Hra) as LRa.
  destruct (WR (fst a) rga Hra) as (_ & _ & _ & _ & RFa). pose proof (rreserved_disjoint2 _ _ RFa ltac:(pose proof (round_up_pg_ge (r_len rga)); lia)) as [DA1 DA2].
  assert (HG : G = r_base rga + snd a + (AREA_HDR + META_SIZE * kk)).
  { subst G. rewrite Eg, conc_aadd by (rewrite Hra; eauto). rewrite (conc_region' st a rga Hra). reflexivity. }
  unfold AREA_HDR, META_SIZE, NSLOTS in HG, Hkk. clearbody G.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split.
  - intros rid' r' Hr' Hk'. pose proof (lr_lo_group r' Hk') as LR'.
    assert (NE : rid' <> fst a) by (intros ->; rewrite Hra in Hr'; inversion Hr'; subst; congruence).
    destruct (DISJ rid' r' (fst a) rga Hr' Hra NE); lia.
  - exists (fst a), rga. split; [exact Hra|]. split; [exact NK|]. lia.
Qed.

Lemma rregion_facts : forall st m rid r,
  rmrep st m -> (s_regions st) !! rid = Some r ->
  4096 <= r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x2d000 <= r_base r)
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x2d000 \/ 0x60000 <= r_base r).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m rid r (WF & _) Hr. pose proof WF as (_ & WR & _).
  destruct (WR rid r Hr) as (RB0 & RBAL & RL0 & RBC & RFr).
  split; [|split; [exact RBAL| split; [exact RBC| split; intros Hn; destruct (rreserved_disjoint2 _ _ RFr Hn); assumption]]].
  clear RFr. Z.div_mod_to_equations. lia.
Qed.

Section SLOT.
Variables (st : mstate) (m1 o : mem) (g b : aptr) (r : region) (idx n : Z).
Let mr := get_meta_rec st g.
Let stride := get_stride mr.
Let B := conc st b.
Let P0 := B + 16 + stride * idx.

Hypothesis MR : rmrep st m1.
Hypothesis UA : unk_agree st o m1.
Hypothesis Hmem : m_mem mr = Some b.
Hypothesis Hr : (s_regions st) !! (fst b) = Some r.
Hypothesis Hk : r_kind r = RKGroup.
Hypothesis B0 : 0 <= snd b.
Hypothesis IDX : 0 <= idx.
Hypothesis SPAN : snd b + 16 + stride * (idx + 1) <= round_up_pg (r_len r).
Hypothesis S16 : 16 <= stride.
Hypothesis B16 : snd b mod 16 = 0.
Hypothesis SMOD : stride mod 16 = 0.
Hypothesis NOGRP : forall b' gh, (s_groups st) !! b' = Some gh -> fst b' = fst b ->
  snd b' + 9 <= snd b + 16 + stride * idx - 4 \/ snd b + 16 + stride * idx + stride - 4 <= snd b'.
Hypothesis HDR0 : cell_read (get_shadow st (fst b)) (snd b + 16 + stride * idx - 4) = Known 0.

Lemma rslot_facts :
  exists x3 x2 x1 : byte,
    wr_at psegs m1 (P0 - 4) stride
    /\ bytes_at psegs m1 (P0 - 4) [b8 0; b8 (bv_unsigned x3); b8 (bv_unsigned x2); b8 (bv_unsigned x1)]
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -3) = bv_unsigned x3
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -2) = bv_unsigned x2
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -2 + 1) = bv_unsigned x1
    /\ B = r_base r + snd b /\ 4096 <= r_base r
    /\ P0 + stride <= r_base r + round_up_pg (r_len r) /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling
    /\ (r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x2d000 <= r_base r).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  pose proof (rregion_facts st m1 (fst b) r MR Hr) as (R4 & RAL & RC & RI1 & RI2). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RC |- *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  assert (CB : B = r_base r + snd b) by (apply conc_region'; exact Hr).
  assert (SK : 0 <= stride * idx) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite Z.mul_add_distr_l, Z.mul_1_r in SPAN.
  pose proof MR as (_ & _ & _ & _ & _ & SH). destruct (SH (fst b) r Hr Hk) as [HWr HB].
  assert (WRs : wr_at psegs m1 (P0 - 4) stride) by (eapply wr_at_sub; [exact HWr| unfold P0; lia| unfold P0; lia]).
  destruct (HB (snd b + 16 + stride * idx - 4) 0 ltac:(lia) HDR0) as [Y4 _].
  assert (WR3 : wr_at psegs m1 (P0 - 3) 3) by (eapply wr_at_sub; [exact WRs|lia|lia]).
  destruct (rwr_at_bytes_exist m1 (P0 - 3) 3 WR3 ltac:(lia) ltac:(unfold P0; lia)) as (bs & Lbs & Ybs).
  destruct bs as [|x3 [|x2 [|x1 [|? ?]]]]; try discriminate. clear Lbs.
  exists x3, x2, x1.
  assert (NG : forall d, 1 <= d <= 3 -> ~ grp_hdr_cov st (fst b) (snd b + 16 + stride * idx - d)).
  { intros d Hd (b' & gh & Hb' & Hf & Hc).
    pose proof MR as (WF' & _). destruct WF' as (_ & _ & _ & _ & WG). destruct (WG b' gh Hb') as (r' & _ & _ & _ & _ & AL').
    clear - Hd Hc AL' B16 SMOD IDX S16.
    destruct (Z.mod_divide stride 16 ltac:(lia)) as [D _]. destruct (D SMOD) as [q Hq].
    assert (E : stride * idx = 16 * (q * idx)) by (rewrite Hq; ring).
    set (w := q * idx) in E. clearbody w. Z.div_mod_to_equations. lia. }
  pose proof Ybs as (_ & _ & YB).
  assert (Y3 : bytes_at psegs m1 (r_base r + (snd b + 16 + stride * idx - 3)) [x3]).
  { split; [lia|]. split; [change (Z.of_nat (length [x3])) with 1; lia|]. intros i Hi. destruct i; [|cbn in Hi; lia].
    pose proof (YB 0%nat ltac:(cbn; lia)) as YB0. cbn [nth_error Z.of_nat] in YB0 |- *.
    replace (r_base r + (snd b + 16 + stride * idx - 3) + 0) with (P0 - 3 + 0) by (unfold P0; lia). exact YB0. }
  assert (Y2 : bytes_at psegs m1 (r_base r + (snd b + 16 + stride * idx - 2)) [x2]).
  { split; [lia|]. split; [change (Z.of_nat (length [x2])) with 1; lia|]. intros i Hi. destruct i; [|cbn in Hi; lia].
    pose proof (YB 1%nat ltac:(cbn; lia)) as YB1. cbn [nth_error Z.of_nat Pos.of_succ_nat Pos.succ] in YB1 |- *.
    replace (r_base r + (snd b + 16 + stride * idx - 2) + 0) with (P0 - 3 + 1) by (unfold P0; lia). exact YB1. }
  assert (Y1 : bytes_at psegs m1 (r_base r + (snd b + 16 + stride * idx - 1)) [x1]).
  { split; [lia|]. split; [change (Z.of_nat (length [x1])) with 1; lia|]. intros i Hi. destruct i; [|cbn in Hi; lia].
    pose proof (YB 2%nat ltac:(cbn; lia)) as YB2. cbn [nth_error Z.of_nat Pos.of_succ_nat Pos.succ] in YB2 |- *.
    replace (r_base r + (snd b + 16 + stride * idx - 1) + 0) with (P0 - 3 + 2) by (unfold P0; lia). exact YB2. }
  split; [exact WRs|].
  split.
  { rewrite !b8_of_byte. change [b8 0; x3; x2; x1] with ([b8 0] ++ ([x3] ++ ([x2] ++ [x1]))).
    apply bytes_at_app. split; [eapply (bytes_at_at _ _ _ _ _ Y4); unfold P0; lia|]. cbn [length Z.of_nat Pos.of_succ_nat].
    apply bytes_at_app. split; [eapply (bytes_at_at _ _ _ _ _ Y3); unfold P0; lia|]. cbn [length Z.of_nat Pos.of_succ_nat].
    apply bytes_at_app. split; [eapply (bytes_at_at _ _ _ _ _ Y2); unfold P0; lia|]. cbn [length Z.of_nat Pos.of_succ_nat Pos.to_nat].
    eapply (bytes_at_at _ _ _ _ _ Y1); unfold P0; lia. }
  split.
  { apply (rrdv_agree st m1 o (fst b, _) r x3 MR UA Hr Hk); cbn [fst snd]; [lia| |].
    - replace (snd b + (16 + stride * idx) + -3) with (snd b + 16 + stride * idx - 3) by lia. apply NG; lia.
    - eapply bytes_at_at; [exact Y3| lia]. }
  split.
  { apply (rrdv_agree st m1 o (fst b, _) r x2 MR UA Hr Hk); cbn [fst snd]; [lia| |].
    - replace (snd b + (16 + stride * idx) + -2) with (snd b + 16 + stride * idx - 2) by lia. apply NG; lia.
    - eapply bytes_at_at; [exact Y2| lia]. }
  split.
  { apply (rrdv_agree st m1 o (fst b, _) r x1 MR UA Hr Hk); cbn [fst snd]; [lia| |].
    - replace (snd b + (16 + stride * idx) + -2 + 1) with (snd b + 16 + stride * idx - 1) by lia. apply NG; lia.
    - eapply bytes_at_at; [exact Y1| lia]. }
  split; [exact CB|]. split; [exact R4|]. split; [unfold P0; lia|]. split; [exact RC| apply RI1; unfold P0 in *; lia].
Qed.
End SLOT.

Definition rmalloc_fp (st st' : mstate) (lo sp : Z) (a : Z) : Prop :=
  ralloc_fp (fun k => k <> RKGroup) st' lo sp a \/ new_reg_addr st st' a \/ free_slot_addr st a \/ grp_hdr_addr st a
  \/ fresh_addr st a.

Lemma rmalloc_fp_mono st sta stb lo sp a :
  (forall rid r, (s_regions sta) !! rid = Some r ->
     exists r', (s_regions stb) !! rid = Some r' /\ r_kind r' = r_kind r /\ r_base r' = r_base r /\ r_len r <= r_len r') ->
  rmalloc_fp st sta lo sp a -> rmalloc_fp st stb lo sp a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros HR [H|[H|H]]; [| right; left | right; right; exact H].
  - destruct H as [H|[H|[H|(rid & r & Hr & Hk & Ha)]]]; [left; left; exact H| left; right; left; exact H| left; right; right; left; exact H|].
    destruct (HR rid r Hr) as (r' & Hr' & K' & B' & L').
    left. right. right. right. exists rid, r'. split; [exact Hr'|]. split; [congruence|].
    assert (LRE : lr_lo r' = lr_lo r) by (unfold lr_lo; rewrite K', B'; reflexivity).
    pose proof (round_up_pg_mono (r_len r) (r_len r') L'). lia.
  - destruct H as (rid & r & Hr & Hn & Ha). destruct (HR rid r Hr) as (r' & Hr' & K' & B' & L').
    exists rid, r'. split; [exact Hr'|]. split; [exact Hn|].
    assert (LRE : lr_lo r' = lr_lo r) by (unfold lr_lo; rewrite K', B'; reflexivity).
    pose proof (round_up_pg_mono (r_len r) (r_len r') L'). lia.
Qed.

Section FASTFACTS.
Variables (st : mstate) (LB : list block) (sc n : Z) (g : aptr) (k : Z) (t : N).
Let st1 := set_tick t st.
Let mr := get_meta_rec st g.
Let st2 := upd_meta g (m_set_avail (m_avail mr - 2 ^ k)) st1.
Hypothesis MF : RMFACTS st LB.
Hypothesis ACT : active st sc = Some g.
Hypothesis AV : 0 < m_avail mr.
Hypothesis K0 : 0 <= k.
Hypothesis LBK : lowbit (m_avail mr) = 2 ^ k.
Hypothesis N0 : 0 <= n.
Hypothesis NFIT : n + 4 <= 16 * size_class sc.

Lemma rget_meta_rec_st2 : get_meta_rec st2 g = m_set_avail (m_avail mr - 2 ^ k) mr.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold st2. rewrite get_meta_rec_upd_same. reflexivity. Qed.

Lemma rfast_slot_ok : exists b r,
  slot_ok st2 g b r k n
  /\ (forall a, r_base r + snd b + 16 + get_stride mr * k - 4 <= a < r_base r + snd b + 16 + get_stride mr * k + get_stride mr - 4 ->
        free_slot_addr st a)
  /\ k < 32 /\ m_mem mr = Some b /\ (s_regions st) !! (fst b) = Some r.
Proof. ltac2:(KReplay.run1z (kr_t_RMalloc_fp ()) [] "#+|jp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000p,4CE__O1g001]!s4/3Dg004oS10p,2stp,2LBp,2MFO4g006[g008HS11!sD$O1O1f!sO$cp,1gp,3ACTO3g009fS12Q12g00:AS13g00:]S14!sR$O2S15g00;;S16!s8$g00;WS17g00<5S18Q!s%'g00<ZS19g00=?S1:O1O1S1;O1S1<O1!s4%=O2O2S1>!t=%=dS1?g00>>S1@g00>\S1Ag00@@S1B!uJ&1gO2S1CO!u<$cO3S1Dg00AeS1EQ!sc$B>S1Fg00C[S1GQ1CO1S1Hg00E9S1Ig00E[S1JO1O3O1S1KO2S1LO2Q12Q1>Q1Lg00G8S1MQ1J!s%$Mg00GRS1NQ1N!ts%I3S1Op,3st2p,1gf!vd$1kp,1nO6S1P!sq$@!s+$3g00JZS1Qg00K7S1RQ!s%$g00KTS1Sf1!w}$M3S1Tg00MPS1UQ1@f2O3O2Q17Q!vk-Q!v^'VO1S1WO1S1XO1S1YO2g00MnS1Zg00NKS1[p,2mrO1p,1kO2S1\O2S1]!su$!sb$^O2f0O2Q16f0Q1Q!ta$]Q!s]+O2Q1^O2O2!t#$On!w=$f1O2S1_pB1000i201apB1120S1`!u_$6p,1k!u$'!tf$aO1S1bO2S1c!sH$?Q1FQ1G!t3&g00QZS1dQ1J!t%%eO3!x+%R<S1fQ1N!sJ$R^S1gQ1UQ1Ng00S2S1hQ1Ug00SFS1ig00S_S1jQ1NO4S1kg00T=S1l!sW$iQ!s?+mg00TVS1n!s?$@f1!{L$U3S1o!{p'6Q1dQ1Nf0O2S1pO3S1q!uy%O2i211rpB0121O2i221b!s3$!zu$rf0!yL%!uY$DQ1KQ!s:%!s1%!ud'Q!zN$VUS1sQ1F!wC%!v-1f0O3S1tQ1f!z3$tQ!{3$Q1Ff1Q1IQ!zn'Q!zV-Q!zQ'Q!z1&!wP%!w4,f4Q!vu%!uA+!u<'!u7'i235MEMnn!x;$3i244Hmem!s4$4f1!t6$!tv1!vE$Jf0O2O3!tr+Q1e!ts/g00VoQ!#428XYQ!#4,11gf3f!st$Cg00ZES1u!|u%[dS1v!~R0w!uQ$2Q13Q14g00]KS1xf0!zq%6Q!s2%g00^kS1y!zK'!|D&zQ!zK%{!#3v$|!sq2_HS1}!sq-!s2$Q!sT'~!sT2`hS20!sT'3Q!s2%!t?$9!s%-!tH%2!s'$2O1S23O1S24O2!#3t%?Q1@g00bKS25!sg+:O1O3!uw%cnS26!tH/Q1A!tq-!s2$Q1=O2S27O2S28!tq/dHS29!sT%S2:Q16Q!s5%Q1yQ1z!tz-VO1S2;O1S2<O1S2!su$>!yE%!tt+!t;+!s\$23!uO%?!tw$!sH&!uz'4O3!tl$4!t>&!sp%S2@!su%2:!sY$M!s{$@!se'fg00eiS2AO1Q1gQ1JQ2AQ1hQ1Jg00gH!~-'@g00gfS2BO4S2Cg00h?!~I-@Q2Bg00h`O6S2DQ2AO4S2EQ1l!sv$CQ!s:+Ff5g00i>S2G!~]02Ag00j_S2H!{L%!z5&2I!{U$2S2JO3S2K!wX/f0O2S2LQ13f0Q20f1!ug%!t[$L!#4~$l>S2Mg00l^S2NQ1xf3O1f1O2g00m?S2OO3S2PQ13f2f3O2S2Q!#6b$!#6h&51i!}E$5!#49$62ai!}t$6!we&!~e/?Q!#68%Q!#63&Q1kQ1mQ!#5P'5O3Q!#5K/pO3S2R!sd%g00m_S2Sg00o?S2T!|\%10^S2UO3S2V!zG-T!sw,S2WO2S2X!{:-12>S2YQ2WQ1YO2!y'$S2ZQ13g012^S2[f1Q1R!vO&!{]+2S2\O2g014IS2]g015mS2^!y[$1S2_!#4s&!#4u+!t^%g017KS2`Q1[!|+'!zS+Y!s;&Q2`!tV&!zC$7!za$[!tL%!{v$24O2S2aO2!w>%!sL'!x5$!we$Q1ZQ2`g018hS2bQ1Af4O!x\$Q1[!s1$2!w~/!wy%!sr&!t=&Z!t@'2\O2!}=-!#=s$9!#4[,2cO1S2dO1S2eO1S2fO2S2g!t0'!u~,!s$3i272mrpB2127!u{$!#6//Q1x!#=x'S2h!#60$!#7}'!#5@$2i!sX1}!#>R,6!s5,!sU+j!sU020!t/-k!#5p$!sX'!w#%lO2S2m!wg-5!sx+!#5R&S2n!wD$!#5P2!tX1!s5'!#5V%oO2S2p!tX-9!tX-q!#5T$!tX+>!u2%rO2S2s!tZ,!sz,2?O3S2t!tu-!u=+!#56/!t2+O2S2uO2S2vO2S2!w<$2q!se$!#5?,!#3@'!#36+!sg-!#39'Q2MQ2N!wa,f1O2Q!#3,$xQ!~|1!~w'S2y!{{&!~t6!~<%!}s%!}[%!}@$Q2!#Cv$!}>%!wL32S2zO2S2{Q2_O2S2|O!}18Q!}+$!w1-}!vR-Y!sA,!}5,S2~!tQ$o!}8%!sF+aO2S3!uM&S31!sJ'!}6%x!}6+Q!}1$!t?'1S3!vX$!tP,!}:;S33!tB'Z!tE/zO2S34Q2gO2S3!sR+6O2S37O2S38O2S39O2S3:!|{3!#BiO!#Am%7O2!#BqBf0!}m&!}A%!|p%!|A%!|#&!yu:!#8L$!#<102EQ2Ff8Q!#;/-2JO3Q!yG?!#9=E8!#9=5Q!y|+!#8q18O3S3;!#7=13;!#8i+Q!yu6!w67!v2o9!v2t9!v2O9O3S3<!v23<!v2Q!z@W;!z@H!w-m<!w-t<!w-O<O3S3=!w-3=!w-S!v&i=!v&t=!v&O=O3S3>!v&3>!v&O!z0W?!z0I!v~f@!v~t@!v~O@O3S3?!v~3?!v~Q!uzcA!uztA!uzOAO3S3@!uz3@!uzM!yxWC!yxI!vv`D!vvtD!vvODO3S3A!vv3A!vvO!ur]E!urtE!urOEO3S3B!ur3B!urK!yhWG!yhI!vnZH!vntH!vnOHO3S3C!vn3C!vnM!ujWI!ujtI!ujOIO3S3D!uj3D!ujI!yXWK!yXI!vfTL!vftL!vfOLO3S3E!vf3E!vfK!ubQM!ubtM!ubOMO3S3F!ub3F!ubG!yHWO!yHI!v^NP!v^tP!v^OPO3S3G!v^3G!v^I!uZKQ!uZtQ!uZOQO3S3H!uZ3H!uZE!y8WS!y8H!vVIS!vVC!slHT!sl?!wBVU!wBOUO3S3I!wB3I!wByW!wBE!#\+$f0!vTDV!vT9!s[AW!s[01d!s@$HQ2If!#pq$!vF$!vC'f1O2S3JQ13f1!#bE72x!#n0$4O!#^q5!|EXY!x%OYO3S3K!x%3K!x%y[!x%O!wF<Y!wF<3!wF64O2S3LQ13f4!wF@7!wF>!sr'5O2S3MQ13f5!sr@8!sr7!x8V]!x8O]O3S3N!x83N!x8y_!x8O!v]'7O2S3OQ13f7!v]@;!v]j`!v]O`O3S3P!v]3P!v]G!tgTa!tgOaO3S3Q!tg3Q!tgC!xDWcO!#:uJ!ucNc!ucOcO3S3R!uc3R!ucA!t_Rd!t_OdO3S3S!t_3S!t_>!wBZg!|`O!uaKf!uaOfO3S3T!ua3T!ua8!tNJg!tN3dQ1N!#;Y$U!tX%1?Q2SQ2T!#|}$UO3S3!tj7gO3S3W!tj3!$$c,Q13Q2{Q2]Q2^f!$?w$3X!t|+!wYYkO!#:MR!v'@i!v'83!#:P'!v$'4!v$&!u}6jO3S3Y!u}3Y!u}:!$%M%!wx0!t1%5!t1=kO3S3Z!t13Z!t1:5!t1,!w'Zo!w'Q!u6%7!u6=nO3S3[!u63[!u6:8!u6-!sr5oO3S3\!sr3\!sr:9!sr'!v$Zs!v$O!tw1q!$E<$!tt-!sA+rO3!t~:<!t~+!s_8s!s_<=!$0=%!u]Yw!x_Q!td2u!td<@!td-2Q2}Q39!tmW{O!#USG!t,%2Q2~Q38!t6Vp+01@!t9I!t0%2Q31Q37!t9ZD!t9H!t0&2Q33Q36!t9ZH!t9I3Q36g01:K!$RT%!$05+!$N@$2K0p,3LBKO5Q!$0Y4!$M#$!$0[$3]fZ!sZ+f0!y,$p,1kfcO2g01<7S3^!yW+p+01K!yZ$!#f%$!|V%YO2S3_!s4&!z,-p+01LO3S3`!sJ$!zX'g01<hS3aQ!$Eb&3b!$3P%1zO2S3c!s~'bO2!s?'{!sc'S3d!s/'e!sN'!s\$fg01=PS3gg01=lS3h!t,%f1O3pB0000i282Ha!vc$8S3iQ3fQ3g!si'{O2S3j!#GX,8S3kQ3^!$02,!u]%l!sX'!$P4,!ur0!sV2mO2S3n!#H_-S3oQ!us$!$QM%3pQ!ui'!s8'q!um'y!sM-rO2S3s!sj't!s/'u!u?&!ug$!x#$!uh+!ub'v!ub0!so%w!ub1xf1Q1sg01>PS3yg01?!wW+O2Q3ceS3zO1S3{Q3tf5Q!s3%|Q3dp-0p-!#V%$!s%&g01?WS3}g01@7S3~g01@cS40g01AOS41!sI%B8S42!s1&aS43Q!s%'g01C@S44O1O1S45O1S46O1S47O2S48Q!sf$Q!sa$Q45O2S49!s:13Q!sb$2S4:!s9'4O2S4;O3O3O!t,$_S4<!{C$DKS4=Q3~O1!s?$DkS4>!s5$g01EKS4?!se$?!tu%EiS4@Q1@O1f4Q!sA1FGS4AQ1@f!t8$Bf2Q!sP&O4S4Cf4!s5,O4f1!sc/Q!sy-!sh$3O2S4DO4!s[/S4EO4g01FeS4F!s:$g01GCS4Gg01GgS4H!s;'HRS4Ig01I1S4JQ4Jg01IQS4Kg01J1S4LQ!sQ&Q4IQ!sG$Q!sB%US4M!uA%K@S4N!x7$:O2S4Og01KcS4PQ!s<&9Q1;!v}%Q!tb$LJS4RO7S4SQ1IQ4JO1Q4G!t57Q!tL9Q!tG'LjS4T!t1$YO2S4UQ!tB,8Q2!tB$O4Q!t:%V!t:Bg01MMS4W!sB:N1S4X!sB7f6O6S4Y!ty@Q4Q!ti,2dO2S4Z!tg&O7!uzD!ta8Q!t\:7O6S4[!t\BZ!t\$!vX$2!z=$\!t\6!sh@Og01NUS4]!sm&1b!w1-^O8!s$%g01O<!sm,KO2S4_g01O^f0f2Q1sQ2MQ2OO!#GN$Mg01PPf0f2!#9^%dg01Q<!t,$4f1O3O4S4`i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#;]$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__p!s^%@i2A4__p!s^%A!#4n4Q13!u-%S4aQ13Q1Y!~5%bQ12f6Q13f4!#^i$S4cQ12f8!#^\%!$Wv%6f!#:X$!#Yz1!#Z-0<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q!$JU$14fmO!$C_,fm!#[A+p,1kf9fHfep+01AO:i2B7__arith!vN$Bi2C7__sat53!s7$Ci2D!s7&0!s7$Di2E!s7%49!s7$E!s='F!sN&1!s7$Fi2G!s7&2!s7$G!sv'H!s=&4!s7$HQ1cg01Q[S4dQ3sQ13Q3r!$N,/4e!#;B+Q3^Q3`Q1YfIO3S4fQ!#?&:MO3S4g!#?&/S4hQ3bQ3eQ3iQ3kQ3lQ3oQ3pQ3uQ3vQ3xQ3{Q3tQ3|Q3dQ!#83%Q!#8+%!#6X&Q!#6L%!|-B!{{%!xr$iQ!|4,zO2S4j!|7&Q4_Q4`!{-%!zz%!zq%Q3cf!w2%B!vQ%!w#%!w3/!w$%!vu/!vj&4fQ!u\P1@!u_5AQ1@f!w?$k!ud,!#7FTQ4iQ4PQ4O!~v+l!#3c+lO8!uu;!}`%S4mQ!#c&$3J!{k/S4n!$mH&2K0O!yq%BS4o!vISO4g01R6!#G252AVO3Q1!#rc,2L!#HD&@g01Sc!sT,g01TA!zl-!vU$p!#Bc$f0O2S4q!#Fr$4q!{:/!~i%ri2I1k!uf$IS4sO!#t$&4sQ4e!#pZ$4rQ12Q3J!tN+Q!t++!t9$t!t+&t!t+1!sf&!~k$3O2S4u!sg6!z\$v!sg&v!sg2!sU55O2S4w!sU&w!sU/!t<&!sU17!#Y\$3!s5&8O2!sY/g01T^S4x!sY'@!se%f0!sU&:O2S4yO3i2J1z!v@$Jf1Q3r!#Kg%6!t<&3r!sV&9O2O3g01U:S4z!s{$yQ!#7=%!tE/!sp-f0O6i2K2E'!x~$Ki2L3LE'!sH$L!s+$Kf1f0O2n20010!s#$12!s/&i2M1H!sK$Mi2N2_!s2%N!sW=!sR'O2k!t1%O!sR%i2P1x!sW112P!t0$Q1e!th$QO4!xr$sQ4eO2Q3^Q4gQ1YfJO3!#5T;N!#Tb%!#5Q&!~pM!#:w23}Q3~Q40!#GW06O2S4{!s:'9Q4;O3S4|O3Q4<O2!#3Y&O3!#3[+!#F=-!s+%D!#F,-!#GE0Q4B!#FJ0}!s51~!#G9$AQ1@f2O2S50O4!#4YCV!#EC^!#A$$UXS51!#E8&WO2S5!#A'&!#CKZ!#DfA52!#93,=O2S53!#6L&54!tDF!#7EE!#Hq'!$]Q$55!t/+6!#D:JQ4]Q!tg-7!#D,&!#80@!#Bb$!#BZ$!#BR$!#BJ$!#B94Q1Yf3O2S58!#3+%1f3O3!#B9%6f4!v9&9O2Q3LQ59!#A}Xf0Q15!#Am+p!%'b%k!$^r+fJp+01[p+01_!#9u$!uM%!#==T2of:f0O1Q30Q26Q2sQ2v!#[CYR!#[CEsQ!$f&$2pQ2r!t6ZT!t6ES5:f0!t3%g01V?!$ze4p,1gp+01Up,1k!s|$!vf$g01WnS5;Q3]!#\h,}Q1B!${7+!$sW%5<!#\y/f;O3O:Q5<Q1uQ1QQ2[!#>\$O2g01XHS5=O!%+~$QQ1RQ2[f!sc'!$me$O2Q!sH+2g01YcS5>!#6E$O2S5?Q2A!u~$!$%M+!s:%!$%M$1Q2G!$}$-!$%R&f0O2S5@O3S5!se%U!#nQ+2O3S5B!s6+!yg$O3S5CO3S5DQ26!{V$R!#eU+3O3S5EQ17!#R/%S5Ff5O2!#J_$5E!#82+!s+%i2R2gh!{8$Ri2S2b'!s2$Sg01ZCS5Gg01[iQ5Gf0!w\$O3S5H!tr2g01\@!v<$3S5I!ty0ZO3S5J!#AT%!#xOLp+01\O3S5KQ1o!vP/S5L!#uz&!up'g01]iS5Mf3O1g01_Rf3!um%N!v5$Sf0O1f5!#@2$3!s9-4O2Q!s\%!z[3!v;/T3blk!v0$TO2i2U2hi!}I$Ui2V2l!#Ds$V!s+$7Q12!x\&!x4+!x#2YO3!u/+5F!z=%Q5<!#_c%5O!yr$S5P!ty&!zA$5OQ1[Q5<!z:+S5Q!x5&S5R!#4\3R!x+%Q5GQ!wn+!wZ2X!tT$!wWI5JQ!w83!vv/Q5P!vw4Q5Q!vx0S5S!v{9!vt%!#3dYY!#4tE0!wU,5DQ!vKM5C!zoX]O3S5T!vN-!uoB4x!uH$G!#fJ'FQ!#3GF!#z<+!#38$U!z&9^!z&4!%:n%T!}k+a;S5VQ5?Q5?g01aVQ5?O1S5Wg01b2S5X!sO+bRQ14O4S5Yf4O5O3!$sh%\O2S5Z!zS$!zp0Z!#i//5=O2!#3~5!wG/i2W1o!vH$Wf1!xR,ZO2!xY%6!x7'!ub-5T!uU@Q!uP'Q5WQ5Y!s{,^O2!u93[!u95[!u9Sg01c0!#:^<[!#:^&ZQ!#oP1[!#oP$X!#Hk=\!#HkEa!%&6'5\!#lY'!s7$!$|/&!%&M'S5]!s/'^!#lF-Q24!#lE35_!#lE/2aO2S5`!uu-8S5a!tL'=O2S5b!tL-=!tL,>!tL,c!s/'d!tL1=!tL5e!tL1>O2S5f!tL1g!#K_4f4!#mR$5hQ5cf7!s3&iQ5]f;!s3&j!#L$E8Q4|O3S5k!#Kj1S5l!#Km8!#K6$f2Q!#K6&E!#K+E!#iIDV!#JJy!#h2-!%/5&2S5m!#fY'S5n!tID!#ZA,!tT:l!#J+DPg01dYS5o!}o$m!#L-&!%%U'5pO3S5q!tg+!#JNp4aQ4bQ4cQ!#XC$!$Dx&1Rf5!tR/r!~]6!~i1!#JH?3Q14p!#}}&!#JR'+01D!#eD1Of^f{!#JL/i2X!#d0%7!s7$X!#J3$!#JE,!#JcGi2Y!sm&5!s7$Yi2Z!s7&6!s7$Z!t+%i2[!s=&8!s7$[O9Q1?g01e<S5sg01f^S5tg01h@S5up,2stQ5CO2!#@^%1C!#@^&v!#6V%g01icS5wQ14!#U:$!#;?41?Q5sQ5tQ!sw+T!sw%!#7|?f0!#7q'S5x!%,D$!%PQ$5y!tS'zO2S5{!#80&!tS+!#9d%0!#8g+\O2S5|!#79$6!t_6K!t_FQ5|!#9S+5z!#91%!tF/!us83Q1RQ5xQ34O2!$/Q%g!#aR$!tu&U!tu,]O2S5}!u#%!#Ir'!t_>}!t_,!t,-f!t,%g01kES5~!#B`V`!#B`Bp+01^Q5~!sz-!%T7,p+01_!%T:-!sG$!$T{$3!w/-RQ!%T$$!#;X/`O3S60O2!$3-%\O2S61Q!%S2661!%S27Q!%R|&!}W$0!u[<_O2S62Q62O3S63!#D7I_O!$>D/S64Q1pO3!vD1fgg01k_!sy$uQ1B!v8,O2S65g01mg!u:$!%>4'3rO2!s2%2S66O3Q4d!vp6h!vpIiO1Q!v`37!v`97!v`8S68!vc2S69!vf,!vK164!vq$NfhO!vh$:O2S6;O2S6<O2fGfA!#kg'fEO4!t}$ZQ1YQ!%9$2!|L$!%>;-!#[5%!sS$2b!%MX%6=!%9\0012J!%^z&+01e!|F&!s[&!s>$!s^%>!s^/fHfCO1Q35g01oK!w,1bfk!w,'Q4zQ1uQ66!x5$!yT%G!%Mt$!y['cO2S6?O3i2\1m!t]$\p+01a!sU+Q66!sV/bO2S6@O3eQ65f3O6fg!z7JbO3S6A!z:$3st2!$EY,kO2S6BO3efcQ!$BA'k!$H^&6Ce!#Em2!sq$DQ1Yf_O3S6E!#Es;cO3S6F!#v606G!#Ey<fO2S6H!#DS,f!#DS+!%G\'S6I!s/'J!#DS0f!#DS36K!#DS0!|N$L!#DS/6MQ5\Q5^Q5_Q5aQ5bQ5dQ5eQ!#Dk6Q5hQ5cQ!#D]$:!#D]$6NQ6If>!s3&OQ3dQ4mQ4nf0!v%/24O3S6PfqO!#sk%i2]!#<7%!#=_$]!#<T,!#=TS!#=I$!#=>-!#=3$!t$%i2^!t9%6!#xW$^!v+&6DO2eQ6EQ!wY86HQ6JQ6KQ!v?[Q!v8$Q!v1%1!#xi5!#x_D!#hW\U!#ji3lO8!#kzaQ51Q4i!#hh&6Q!su+6Q!#EGDQ1@Q3_!#yv'!}k$@f!%KM&!s3$!$FS$!#Dh4f0Q2YQ6!$\z$S6RfAfmO!$&/$!#gS$!yR~!s+$^!to%!tT$!$}@,e!#5502Q3q!$BY%!%\2%!#:o'\!y|~!y|-!#I32!#NJ:~!$:~/6S!#NM%S6T!#NPe!yZ@!$8c-XO2S6!zf'S6!#O0C!#N/~!#N//Q!#OM'S6W!#Mg~!#Mg+f5O2S6X!#MZfNO!#MZ1N!#MZ1Yfhp+01F!#q'4!|V~!|V%S6Y!|63Q66O1S6ZO2O2!#=j&!|f16!%eh'b!|]~!|]=!#7^U!$>cO!ug$!zSE!$>U7^!zUH!zC+2f1!%ZO%!$;2'1!$;20!y{'@!$:`$!yP,+01a!#6s~!#6s66Q6Z!tm$!y/9!#OE&!#B@%S6[!%by%!yC$R!%o3-:O!$]|&!#OI$l!#PP,\!#>A~!#>A0!~d,!yj3!#7?$Cf1Q4D!#^WE!$$u?o!s+,4OQ4UO3g0212S6\!s?$m!sH'5Q5p!$Mj$!#7<,VO2S6]!#5V'^!#={+^!#5YT!uj0!wv'f0!#<1%Zf1Q1Rf2!wh1f3O!#pB'Rf1!sR+2Q1Rf3!#\c,6_!sU$4!z|6!#5y/f0!xc&}O1O!%#k,!$U@,6PfFO!#[?$!{C~!{C1!z|+!#?8$S6`!#ZB%!#5g$a!sB$Z!z|8kO1O1S6!|#?!%mE&!{J~!{J:!#6,U!#>qE!$@F'6c!zP,c!#EKF!v+$f0O2S6d!s3&!yT$e!#E91!$Hq+h!#Kj&!ww-!xy~!xy$YQ6a!x=;!#ER&!#50&!#EV&!xH%fR!#Et,a!#Et-!#<;81Q!s%$!sr&^O2p,1nO2!#oj%!#F'~!#F'@!#mx0g021US6f!xq$8Q4{O3!$[l37O1S6gO2S6h!sB&!sV$g022>!s{$YO2!s`&|!#5>&!$;WED!#GD0i!$[6+!s;%f4Q4}O4!#7La!#73$4O!#7O&!$8H&2!#Ye%j!#7C%Q4]g022gS6k!sN$jg023JS6lQ2eO1O3S6m!$;<I!|H-!#@FQ!#P~D6!$M]+Y!$;Pg!#HQ,n!suf!#:p,o!su,!s^>g023hS6p!wq$p!wq&!#q1%^O2S6qO3Q5m!wf$Q!wa'Q6l!&,%$!$<m&!#JY&!$<lk6Q1Zf0Q6_O2Q2gO2Q6eQ12Q3Mf6!$<^$13Q14f6O2S6r!~L+f5!#cC$6!~E+!#K';!#K1F2l!#Jp0p,1n!#6=,B!#J~$ap,2N0!#K'$!uc%!#Df~!#Df1!#5;$6a!#572!#5k&!tj$!#MJ%!sD$e!#E14!uM%!x[$s!#<<~!#<<?!s%+!#Tz3!#4G8B!#4GjU!$dO&1O2S6tO3S6u!}O0!#U_e!sri!#Fh'6qO3S6v!~N$u!#5kJ!~mIQ!s}%!#~>+!~5Z!xA01!#k-%f3O2S6wf1!#Fw%Yf2O2S6!%~j$Rf!#mm$!sQ&!$<Z$3M!sB&4!~7%5!#V7Tf0!#lM+p,1k!$H:-1nfCfhp,4NFI!$DB$O!#{4$!#AH~!#AH16s!#AH<!$7pH!#lT'5@O3S6yQ!$7q7fO3S6z!$5E?p+01gO3S6{!#KS&!&5@%!#|5$O2S6|!#rY%!w]$!#rx$|!&5e'!x-%!$59@!#CR%7!u>&!t|;eO3S6}!t|D!uK$~!t|+6a!#~/%70O2S71!t{471!w3$!twG!#Ey:!#~O+3st2!u'0cO3S7!t>$!v8%!#TU,!v`+73!tc'!$#l0\f5!t+66A!st,`Q!uL%4!sg4!ty9!&3c$!#~Y'Z!#J/&75!#8v%1^O2S76Q1[f2!x,%6g024KS77!sX'[f3!$Lg'!sh%!u:$8O!#y%&!&Qf1!s%8aO1!s$9S79!wF1i2_3off!wG$_!#9x%!u>+76!#xS/!#tY1eO3S7:Q1Yfb!$;K1!y6&O!$;><!#:k~!#:k150!#:k33Q4BO4S7;!#X]m!#:z'55O3S7<Q6tO3Q6q!#XP%!#Ps'7=!#Gse!#ElEt!t?+>!t?Dn!#:GH!u_0O!#Ey$7<O3S7?Q4]!s?-qO3S7@!#:nr!|c$78!#Zc$!$%g&6eQ3MQ3LQ16!|P%!#ig%7A!|L&6!#4=$Zf4Q!$8YXf0p,1nfD!#:h0fBfk!#E\,!#:b~!#:b5!ub%\Q!~u%!&<[-1Rp!&[j&!#]a$7BO2S7CO2g024hS7DQ7BQ2z!sY-3^!}g%fcO3S7!$#X0!#:6%!vT'S7F!#[-~!#[-\!|B/!$syD7G!{/$d!$sy27H!#ZK/l!#ZK~!#ZK57EQ!v~~!v~&!#wo=!#wJf!#vjr!#HlG5p!#6d$!$EA+!#vV|!#GB&!|o,IQ5rO!#v\eRO!#v\1R!#v\1]flp+01J!#v\~!#v\9O5Q13Q7CQ34O2g025V!#40%!#6c$!#rQ%YQ79Q3^!#3<$fdO3S7J!$4/;h!$R|1S7K!#3b~O!%'rd!%'g$!$-}'!%'\:!%B=%YO2S7L!%'g/!#3I~!#3I%JQ!ve~!ve'!#=0/!$y1:3Q6gO1S7MO2S7N!#dt&hQ5k!#d]K!#C;/5!$xV%5O2S7OO4!#dy-f1Q!#CSc7@Q4P!#dj9<O2!#db%S7P!#UUI!#CoD!t]APQ4]Q!#eXm!#D6l!#Cu/U!#cA%79O2!#b{5!#7&Ti2`4__x5!s4$`Q!z&213!#c,$!#wf$!#to+!s<%7I!#Q3'!#uW$wf4!#D\&!#N,$!#x='6!sd02gO2Q58Q3OQ!#cc%RQ1Zf6f7O2S7Q!#5=%8!t8&!#5@$!#D{A!#8PH`f0!#84/nfF!#E?3DfGfm!#EC,;!v_$!#8H~!#8H/i2a2H!#4u$a!s+$Mi2b2OF!wg$bi2c2O!$CZ$c!s+$_Q!#PN-!#UR$6Q!#R?$70Q!#R$+!#QA2!#Q:$!#tV;fQ5>Q1JQ1@O2S7RO1S7S!#Z<%7R!&o-$!&n?%7RO4S7T!&nS/!s:%UQ!$j<&Q72Q73O4g026BS7V!$HH07R!sO$JQ1@!''<$1kO4O2S7W!#V:&g027b!$g^<bp!$g^%aQ6YO9Q1?Q!t|/7TQ!tZ/6AQ5OO4Q7V!$v2/7XO6Q7W!$Yp;!sx>!#Xr-dO!$WN&1\O2O4Q!s~+!uA$Wf0Q6?!u'$!$Y6$!s}>72Q1!$W]?6?!$kk0!t</f0i2d2S!z:%d!s+%!v7E74!v7$!wf-7W!#Yv+p+01[Q1v!$T4-!#k61|!ww%!#yp~!#yp/!$hmA6hQ!%5VD!$A-$!$0|F!#H29!%1IJiQ4]!#hI-!#:QC!%4MYm!#XS/!#:mE!$j[[!%R1BO!#vT21aO1O3S7Y!#Y#'Z!tnE!w#/!#zx\!#xK&5mO3S7[!#E/'!#<k?[Q4]Q!t|+!#xWeB!%Qa;Q14!#b\$\!#FS$f!#`a+12f5!&+A$1O2S7]!#<d%Y!%-1$2f8Q16f3!&tq%Q6r!$]d&4Q1Qf5f6O2S7^!#8i%^!sM&!#<5]!%R:,hQ3s!#n0/k!%P6/f5fW!#y<$i!#<<~!#<<9!u}-x!$6L$7_!u|&_!u|&!#;G8~!#4t~!#4t2!zU$!$E1klQ7ZO7S7`!|A+7`!$5tG!%Mf$6f0!y]'!%LP%6f1!yH3!$5~%}!#SD,e!#Z\~!#Z\5!xH,}!xH&!#A1&a!xH@!s]'!'3e$!sY%!'3q&zO!$TU~!$TU5Q!#:U9g029US7b!s1%:>!s-&_!#XS'cQ49O3Q4;!#OAO!$5+&3!#O1,!s2-S7d!sA01Q!%I7F6!%I7bQ51Q5p!#N7I!#8XE!$U/E]Q!%[4'!#7x&!#7tL!w{,6x!$]S+!':E'!$T|$4u!#78%z!#6i;!#6]1!#d:-!$Rp$!'+v&!#6>$]!#6>$!$yz$!|t~!|t925!|t&e!|t&e!uQ&!|t;!'<N98Q2eO1S7fO1S7gO2S7h!}'AaQ1zQ7gO2!$j&+!s4$!#[=$7h!#]f+i!#;r%!$j#-7g!$j#2!$i|/!se,!wJ$8!~Bu7ifAQ3zO1!#86u!#BXQ2<!$:--7!|Vi!t//7f!t/0!#9kQ!'41$!#9k-!y1'!#9k/!'3h'fR!#9h&i2e!$lD%!%iY$e!{%-!|'~!s+$ei2f!tK&!t\%f!|B-9!|B&j!|B&j!uI&!|B826Q28Q2@O2!#MX~!#MX?!$W28!#}h$!#8d&!zm]57O7S7k!#K0Y6n!$^t:4O6!{4,g02;=S7l!sj87k!sj;5O6S7m!#8Z$!#8XK!#IB7!#A|,!%@|%2Q7\f3O!'=U&7\Q16f2!sE&!$7W5!#8f0!#H9,v!$BN/!%XN,Pp+01a!#8i~!#8i5!&^K%!#Bb$A!{P&n!{P&n!ut-!$QJ$7nQ!'M306Z!$rP%!#7o$jO!%'~%!|'7g02;aS7o!#9C$!%'2'!$$1$:!$72-2!$3P-p!%''27p!$2&,!%-b'!$3[4z!#cG%!$40,!wc+W!s2'!}[$7o!up&qg02=FS7r!tn3!#q;-dO3S7s!#nk%t!%+~$7u!tt4u!$1~/!tw?}!tw3S7v!tz/!%+86!%U$%=!tE&!$^;-=!#<z'!%+8-hO6!s[+!$>f$!s^3!#7a$3^Q!uS$fa!$3g1!wi&O!$3gkg02=eS7w!$&h-!xr$!'Ys$@Q1Y!ys$O1S7!#C&%!$';/!#g{&7!sg2O2Q3mO2!x^'g02>FS7y!sL0Q1sQ3yg02>mO2Q7LeS7z!{>%3nQ16Q3m!sq&g02?SS7{g02?oS7|!t:2S7}eQ7}Q7w!%%T/3!#wN%Q!u/+6P!u$0!${D%O2Q6R!ty,Q7y!s@%Q!t\'!wD%6R!ws%6R!s\'7{Q7|!tA05!tA&S7~eQ7~f0Q3gQ3ff8f0f!$LW&!#B5$w!yl$0f9!#@a%tf3!sR&=!sR35!$:C$0Q6OQ5cf6!sN&B!sN4`!sz&C!sz%5]f9!sR&G!sR36L!sR&H!sR%6If<!sR&M!tz4j!sR&N!#B]&!#Yj2!$k@9!#4\$df3Q4k!#M6$!#un/3Q50!$MpF!#9y9!#`F@3!$8Z/!sSA6U!#ru0!#v9$;O2S80O3S81!#a4K!t5@81!tb$U!#N^I!#=T97m!uCBt!%nk/!t6/Y!#_TW!#_N9!#5R'!#UP$f!$C;&!'V?%Q13Q75!$:Q$2f5!#O%%!#=?$7!#O'F!#=I0g02ASS82!%o#4!$N0+fRfUp+02O!$:35[i2g2z!&1x$g!#<},Y!s8-!#=C$C!s8-!#=a$F!s8-!#>3-gQ82ei2h2H!&1^$hi2i2H!$wu$ii2j2H!#FF$ji2k2H!#Gw$k!s+$!#t<%!sr-!#?#_i2l4AZ__!s4$l!}q&lQ7qQ!#</-7t!$IK$83!#;l283!$Kp+!#5/$v!#=<4!#?3&ONi2m3S2!#vV$mi2n1U!s1$n!s+%Q4dQ69Q6<!zK$8Q!%Hz/!%I'1M!ye'!%FE'GQ!'w/%f3O2S84O!'m%&2O2S85!#A++!%f|9B!&]d/3UO3S86Q12Q!&`P$!&-e$26Q!&N|,Q84O1!v1$2O!%5M$!%qT'!s@0!{0$!vm'Sf1!%kk$Q16f5Q1!%Ik'3XO2S87O!#C8&!%FF'!sE%2[Q84!|2%S88Q5=!#F6$!sl&!wT%8Q1[!tI$!%NL'!s$1!xM$5!s-&!%ge,i2o1g!s3$op,1gQ!%M<5!w75HQ!vt'!vFD1CO1S89!vI9!sC%:!vL-S8;!vO4!%`l$f4Q!v@@1Cf!zg$<O2S8=!%mZ$8>!sc,!vF&=Q5y!vA&S8?!vDI!#zx$!%OI+!v/76?!y}C72!y}4!vZ3!us6!yX$6f3!us18>!s?-!u<Bfj!u1$!u$5@!u$C!%H3%!u$'6B!sW%6C!u$<kO1f2!#8%'R!s9&Q6b!tg%S8!%Nf1!sE%!wz%A!{?%!se,!ww%A!ww,!u^9p,1kQ4d!uO,!%K$'aO2S8B!u\C!#~{-!&t~3dQ1NfjO2O3S8C!sn&!%Ju$j!%Ju&8DQ!%5`%!{c189p!&Zz,8E!s@-:!s@0FO2S8G!vf0j!'e:%!#lk$R!s9&!%#[%j!%/Y$!vo%H!vo3jO1Q5vO2S8I!vo%!sn,!vo%I!vo3S8JO2S8KO2S8LO2S8M!%nP$`Q4dQ8CQ8Mff!s1$DQ8LfbQ4dQ3qQ8Kp,2K0!s?$GQ8JQ5;Q8EQ8FfGO3Q4zQ1FQ8B!wY$2Q!xf95{O2S8N!xf9N!tu3!x\$W!#?2+12Q7]!#:E$f3!u\%R!#wG$O!#br&8O!sF&!%UE%R!&8l$O2Q13f3!#8m$P!#I7%8!'p`$Rf4!tY%R!sG%!sr'g02B0f2!sg$3f1!&9R/!s-%0i2p1p!tt$!s+%\i2q1n!s1$q!u,,8OpB1!sI$112\!s+$qf0!$DK&!#Ki'!'#=,S8Q!s?-7!$Sa$!%/c7!#]H9!#]<X5jQ3dQ7GQ!$ON1!#sp0X!#?X,!#X1eS8R!u=w!$O,~!$O,t6WO!$NP{6X!#Gn7!#Gt<!$N95KO!$N91K!$N91V!&Rg$C!$N94!yErO5O!#Gm$!$q=%!|U$!#ZZ-RQ!|K/O!#Um$BW!#J,-1kQ!z3yQ!&MT%!ujs!%ap$4Q1\!#[;$6FQ1Yf`!#[;2s!#[;B!uQ_!yu/!s%+!$LH:43Q7MO1S8S!w[$!sD%7N!%2'%!#|/$!sb88S!sU+!%2x'4{Q!&gg&!#|i1!#|k:Bf2!$L{%6O2!&ft,7O!#V\37!sO&7O2O4!$}Wc!$4f%!#Uy$!$}Z$cO2S8TQ!#Uy$!#U'K!#W[?o!vH$UQ8T!$Zu%!$hF,8T!tG'2O2S8VO3!sM$!#VK`!#VH@pQ!$lY1!$~T+]O3Q4UO3Q8UO3S8W!$l^'!%#e+!$;^C]!t008W!um%6q!#vX7!wzWUQ4PQ8T!wam!wV&]!uq$S8X!wa,!u:&V!%I4/!&JH'!#9kCo!u_a!z[$80!t<4W!xzO6W!wyG!$bY+5!wn/!yvc!$Vv'8X!yi$O3S8Y!ykfY!yk6!$TT0!#=0Y`i2r4__x6!s4$ri2s4__x7!s4$sQ!#6R7!#7v$7AO!#o9'Z!$>O$!#UX$!s6&7!s6%O!#R{1R!#Fz$!sP$YO2Q7QO2S8Z!$U8$!#PO'!#H?%Zf6O!#oT-3Q1Y!++L$!#pY%f7!#rH&f8Q1Rf:!%OU16!sR&4!&]+$!s0$!+&B&2Q13f7!s?%6!se%7f9!t9'!u&,f!$}p$!t'$!t:&;f<!sN%S8[!u0%!sl,!u0%[!t5%!u0&O!$VeJ!#A&B!#j8$r!s+$s!$Vw1!$Vq,!#l:/2O3!#Nd%{O1O1fBQ1Sf{O1f?f@fAfffDfo!#AL$>!yF$!#ALw!s+$!#ae%Q12Q!#P381!#uu3aO3S8!'7{%5z!w9%]!$[U-!#PS+]!#N\$!w:,e!t7C8\!&+^+O2S8^!#QT8^!#O]2e!u8K!$Sc28B!&,{0O2S8_!tC9_!tC6G!#F^,`O6Q8Je!#>Q$!s$/!}p$8!s+$0Q4dQ1cQ6;fCQ4dQ63Q6:Q1sQ1FQ62O2fd!s['i2t2E!#MZ$t!s6%u4SPAN!s8$ui2v2K!#FS$v!s+%i2w5NOGRP!s5$w!t<$N!s+$w!&dH&11100001!&dy-x2F!y>%xi2y3MP!&eT$yi2z3GS!#|-$z!&e011!&e02f0O1Q2vQ12Q2tQ2uQ!&W1$!s1$!%-^1UO3Q1YfR!&C$=VO3!#EjN!#E^8]f8!#sX,Q!#ES;{Q7bQ1@Q7cQ4:!$jbP50!$A~17d!$BH0!#DDB54!#=1C!$BT`52Q51!'#Q&?O!&d]J!$i%,7m!#:hY!#Pl1!|T$=!$g5$!$B'$3!$,?$4u!#qi9!#6u<@f0!&RFP6?!&R<B!#7M-A!#QY-CfUf=!%,d/i2{!$8X$7!#nd${i2|!$8i%!&?7$|i2}!s7&!%b@$}i2~!s7&!}g%~!s=&30!s=&6pB213!sv%|i31!s=&!t@$31i32!s7&!w?$3!~r%{i33!tW&1!s=$!$bW$Ni343E6!s3$34!}oG!sD-2!~~$!s'$i353S3!t$%5i365GSC4!t_%6i373P!#su$37i383K!tb%38i393KAI!s3$9i3:3TB!sM%:!&W@Y!'z'Ee!s/$mi3;3UND!un$;!unC!sL$5!sL+1!sL9i3<4SMO!sz%<!sTE=3S16!sS$=!sSC!s+$ui3>3B!sY&>!u&Ci3?2B!s2$3?!sRE@2Hk!sR$@!sREA2Hr!sR$A!vVG21!uS7!&v6$!sL%!#9e<!t@'B4AVAI!tB$Bi3C2!s2&C!tzED3Hgh!sS$D!t{H6!t{eE3ML!w>%E!xrEF3SC!vk%F!t$EG2FB!sR$G!t#EH2L!vC%H!sREI3FR!tS%I!sSEJ3AV!sS%J!sSEK3MSL!sS$K!sS=i3L2FG!~V$L!s+'012!#4O$!#AC$2!$=z$?!$q81!+jh&!+j~,!s9%Q!+lx/sQ1f!s=1!#qp'!s;-!su-7!&q-R!sh'!&dCA1!$\L$i3M3Heq!ub$M!ub/n10112W!#6Y$12001!'9_$pB2!v$$212W!sV%i3N3GSC!vy$N!{mEO4!#75$013O!sT?2120i3P2FA!tk$Pi3Q<CEIL_RANGE!$']$3Qo").
Qed.
End FASTFACTS.
End WithCeiling0.
