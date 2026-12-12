(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/MallocP/RMallocKit_A2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free MallocTree MallocKit_A MallocKit_AB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Export MallocKit_A2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require KStepLite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RMallocKit_B RMallocKit_B2 RMallocKit_B3 RMallocKit_A RMalloc_fp.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMallocKit_A2 () := KReplay.lz_vm "#$evC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t6y;!t6-!t0j7!t0%P:R!s/%Rep5rmrepI47Corelib4Init5Logic3and00!tI};rregions_wf!t4}9!uW$_ctx!t2}=!t2%globals!vP~!t6%area!t4~<!uD&roup!t5~!t5&shadow!z?82eq00!s@29Datatypes4list!sF?prod!sF/7Numbers7BinNums1Z!{Dl4Spec!}v&:s_reserved!v[~ref!t5+!uY>N00I!uYu6!}o%!wC>6opt!sH$C35stdpp4base6lookupI!s:'gma!s'%00C4!s:%7n!u8%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!xGv9s_!#4_%K!umC1C56Stdlib6ZArith6BinInt1Z2ltK!zP?1!u/v6r_base!tb<6modulo!tf@2!sD=8positive!sKI3!v:>e!utv5r_len!tC<3add!tDv;round_up_pg!t,j3Lib7Ceiling=!sD%c!s4%!#5Z<bool!#5<w;ranges_freeK!tMA1C!#?D7not!#8D8or!u$l!}p'!#66'5lr_lo!#5iu4area!w0x4aptr!#5\'decidable;prod_!#5z%!#6;2Z!#6;;>!s]$!#6>3!#6\,Z!sD-!uDu7s!#@M$!#>/9x00C!yd;3fst!sC=snd!xEv5rki!#G+m!#7<1kindK!u'|3!{Mwghdr!v,x8s!#EH&4!#7P%5Lists4List2InK!#Cn@1!#38p:!s,%Tree>!#5@,_In!#6Jvlive_!t5%!ut79in_or_app!{e,!sE%7ListDef3ma!#A$vA!#@~$_!tn,!#36&8fin_maps;map_to_list!#Bk/9gmap_foldK!#84:!#8g88eq_ind_r!#?3F1!y,=list!#?x-!sF81!tk9eq!s@;or02!#:;z>!#>r,_geC:!t5h!#J\&=!#J\%Kit_A2<With!#?3%0!#Pf&gree!#Kz|6RMLOCK!zfv:s_next_rid!|N+9micromega;ZifyClasses7rew_iff!#D=;4of_N!skB5mkrel!z{87iff_sym!t-34Znat3N2Z7inj!tO7!sG+9is_nonneg!tT69SatDivModCZ_mod!sP&!sW'!uK;>pow_pos!sNC3p!#T894True00!s_<:pow!t'&!#Eb;:comparison!sp>7!sL%eI!us5:ZM!wT,!s\$!yT$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Hw<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#7T=!v>$!t8J5!t8E3!#TqC2!skE7!#S8=N02!xz<8B!v|&!sH6!{K-CZ!sT$Checker_sound!sXA=!sX0!sR6!{_&4find!}9=div_mo!sG=3mul!sC=div!sC<=mod_pos_boundK!#31F2K!#4?<1!#S`m9LiaTuning9zify_doneK!w4@!#43/2!zYD5Psatz06!sOK!{s=3nat!sEC1!u2N1!#6??3!#3WE6!#AIp;!#@8+B8!sR$_on!#@#|5RLIBC!t-}8RGOT_SSP!t1}:RSSP_GUARD!#W%vconc!u3~rarea_concI!#Wp%9bitvector;definitions2bv!#Q2k3Lib3Mem2wa!uP};!uP%lr_loC;!#IE~!#IE-9NEWREGION@rnr_old_disjoint!#4'J4!#;D=3Pol!#M5-!#gT53!#3X?!#=]I!#@|F3!x&~rgroup_!{bn!#OX3;!y0$!#XG$!y6~!y6<8rnr!uW$!#<S73and01!tf~!tf<>rnr_!#~\,!#Rh~!#Rh/>!#~l'_extP!#_$vmctx!#_$w3ctx!vH~!vH4area_rep!vH}et!#jqx7s_metas!vL~!vL2?!#3S%!vM'!|c~!|cA!#{d$_inv!#68~!$'[$_rep!#=Dq5wr_at!s{n5Image5psegs!{&v7cellva!#w&x9cell_rea!#z_v:get!$0k%K!v6~1!y7r8bytes!y:m!#=I32b8C4ELinuxProcessSemantics?!s<2>Riscv!sE+5wviewI!scJ<Mem!zZ$Type7Segment00!tJZ<find_s!sl%C!#H3?;bv_unsignedC!t{W<seg_wri!#y9$!t~Y?!ty&_byte_at!tWX9seg!sg$s!#fm<to_N!#Wr<sub!tHX8!tH$ase!#gK76!#oH$!#e@75False!#{L3!sC%9!sC$!sb$!}Iu6!~K%00!#::~!#::::rnr!#3t%!#4zu8s!t&'!#tP%!#`s%;from_!s2%!$#@;2i!#6]v7!w4&!#4Up<!w1/A!#8m'!ut&!yk97f_equa!#``<6of_na!$&Y<6lengthI!#\~?!tJ4Peano2lt!#8Nq3mrd!#|27nth_error!#r;A;!#s$%_rev!#z>8!sC%fl!soB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#tADap!#BKj6Common8PropExec7seg_ro!#u'85Nat2Z6inj_lt!sH>!#u-,!#hG;add_0_r!sl>8inj_suc!#\|}?!#F<,_ext!#6ivmstate!#]bo4Step8rw_cell!#FIj3Lib5Cells4cell00K!s~y1!#C4{pw!u%z4!#?:<lan!#9%v9put!#[q%!$M'/decide!s:0:!s:%_rel!#7=16Specif7sum!$Cb%!sr0insert!$1\3:map_!sB14gmapBgmap_partial_alter!#JKu!$9'$1!td4@!#R''sert_eq!$3G6map!s=0:!s=$empty!sU6o!sU9merg!$P:6finmap!$2b9x!u%En!#DO<sym!#5:|:!#W5+!zgv6g_meta!t$v<g_active_idx".
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Section PEXT.
Variables (st st' : mstate) (P : N -> Prop).
Hypothesis HP : ptrs_in P st.
Hypothesis Hconc : forall q, P (fst q) -> conc st' q = conc st q.
Hypothesis Hctx : ctx st' = ctx st.
Hypothesis Hmetas : s_metas st' = s_metas st.

Lemma rpw_extP p : optr_in P p -> pw st' p = pw st p.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). destruct p as [q|]; cbn; intros H; unfold pw, oconc; [rewrite Hconc by exact H|]; reflexivity. Qed.

Lemma rget_meta_rec_extP g : get_meta_rec st' g = get_meta_rec st g.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold get_meta_rec. rewrite Hmetas. reflexivity. Qed.

Lemma rmeta_cells_extP g : meta_cells st' (get_meta_rec st g) = meta_cells st (get_meta_rec st g).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  destruct HP as (_ & _ & _ & _ & _ & _ & _ & H8 & _). destruct (H8 g) as (X1 & X2 & X3).
  unfold meta_cells. rewrite !rpw_extP by assumption. reflexivity.
Qed.

Lemma rmrep_ctx_extP m : rmrep_ctx st m -> rmrep_ctx st' m.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros H. destruct HP as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & _).
  assert (E1 : rctx_head_cells st' = rctx_head_cells st).
  { unfold rctx_head_cells. rewrite Hctx. rewrite !rpw_extP by assumption. reflexivity. }
  assert (E2 : actives st' = actives st).
  { unfold actives. apply map_ext. intros a. unfold active. rewrite Hctx. apply rpw_extP. apply (H6 (Z.of_nat a)). }
  assert (E3 : usages st' = usages st). { unfold usages. apply map_ext. intros. unfold usage. rewrite Hctx. reflexivity. }
  assert (E4 : unmap_seqs st' = unmap_seqs st). { unfold unmap_seqs. apply map_ext. intros. unfold unmap_seq. rewrite Hctx. reflexivity. }
  assert (E5 : bouncess st' = bouncess st). { unfold bouncess. apply map_ext. intros. unfold bounces. rewrite Hctx. reflexivity. }
  assert (E6 : ctx_tail_cells st' = ctx_tail_cells st).
  { unfold ctx_tail_cells, brk_word. rewrite Hctx. destruct (c_brk (ctx st)) as [| |rid off]; try reflexivity.
    rewrite (Hconc (rid, off)) by exact H7. reflexivity. }
  unfold rmrep_ctx in *. rewrite E1, E2, E3, E4, E5, E6. exact H.
Qed.

Lemma rarea_rep_extP m a ar : (s_areas st) !! a = Some ar -> rarea_rep st m a ar -> rarea_rep st' m a ar.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Ha (A1 & A2 & A3). destruct HP as (_ & _ & _ & _ & _ & _ & _ & H8 & H9 & _).
  destruct (H9 a ar Ha) as [Pa Pn].
  unfold rarea_rep. rewrite (Hconc a Pa). rewrite (rpw_extP _ Pn). split; [exact A1|]. split; [|exact A3].
  intros k Hk. rewrite rget_meta_rec_extP, rmeta_cells_extP. apply A2. exact Hk.
Qed.

Lemma rgroup_rep_extP m b gh : (s_groups st) !! b = Some gh -> rgroup_rep st m b gh -> rgroup_rep st' m b gh.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hb (w8 & R & Hw8). destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H10).
  destruct (H10 b gh Hb) as [Pb Pg]. exists w8. rewrite (Hconc b Pb), (rpw_extP _ Pg). auto.
Qed.
End PEXT.

Lemma rbytes_at_agree m m' A bs : bytes_at psegs m A bs -> agree_on m m' A (Z.of_nat (length bs)) -> bytes_at psegs m' A bs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros (H0 & H1 & HB) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  unfold mrd. rewrite (AG (A + Z.of_nat i)) by lia. apply HB. exact Hi.
Qed.

Lemma rwr_at_agree m m' A n : wr_at psegs m A n -> agree_on m m' A n -> wr_at psegs m' A n.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros (H0 & H1 & HW) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  unfold wview. rewrite (AG (A + i)) by lia. apply HW. exact Hi.
Qed.

Lemma rrw_cells_agree m m' A cs : rw_cells psegs m A cs -> agree_on m m' A (Z.of_nat (cells_size cs)) -> rw_cells psegs m' A cs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros [[Hwf HB] HW] AG. split; [split; [exact Hwf|]|].
  - eapply rbytes_at_agree; [exact HB|]. rewrite cells_bytes_length by assumption. exact AG.
  - eapply rwr_at_agree; eauto.
Qed.

Lemma ru64arr_agree m m' A ws : u64arr psegs m A ws -> agree_on m m' A (8 * Z.of_nat (length ws)) -> u64arr psegs m' A ws.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros [HB HW] AG. split.
  - eapply rbytes_at_agree; [exact HB|]. rewrite u64s_length. replace (Z.of_nat (8 * length ws)) with (8 * Z.of_nat (length ws)) by lia. exact AG.
  - eapply rwr_at_agree; [exact HW|]. exact AG.
Qed.

Lemma ru8arr_agree m m' A bs : u8arr psegs m A bs -> agree_on m m' A (Z.of_nat (length bs)) -> u8arr psegs m' A bs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros [HB HW] AG. split; [eapply rbytes_at_agree; eauto| eapply rwr_at_agree; eauto]. Qed.

Lemma rmrep_agree : forall st m m',
  rmrep st m ->
  agree_on m m' RMLOCK 4 -> agree_on m m' RLIBC 0x418 -> agree_on m m' RGOT_SSP 8 -> agree_on m m' RSSP_GUARD 8 ->
  (forall a ar, (s_areas st) !! a = Some ar -> agree_on m m' (conc st a) 4096) ->
  (forall b gh, (s_groups st) !! b = Some gh -> agree_on m m' (conc st b) 9) ->
  (forall rid r, (s_regions st) !! rid = Some r -> r_kind r = RKGroup -> agree_on m m' (r_base r) (round_up_pg (r_len r))) ->
  rmrep st m'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m m' (WF & CX & GL & AR & GR & SH) AGL AGC AGS1 AGS2 AGA AGG AGR.
  split; [exact WF|]. split; [|split; [|split; [|split]]].
  - destruct CX as (C1 & C2 & C3 & C4 & C5 & C6). unfold rmrep_ctx.
    assert (L1 : length (actives st) = 48%nat) by (unfold actives; rewrite map_length, seq_length; reflexivity).
    assert (L2 : length (usages st) = 48%nat) by (unfold usages; rewrite map_length, seq_length; reflexivity).
    assert (L3 : length (unmap_seqs st) = 32%nat) by (unfold unmap_seqs; rewrite map_length, seq_length; reflexivity).
    assert (L4 : length (bouncess st) = 32%nat) by (unfold bouncess; rewrite map_length, seq_length; reflexivity).
    unfold RLIBC, RCTX in *.
    split; [|split; [|split; [|split; [|split]]]].
    + eapply rrw_cells_agree; [exact C1|]. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru64arr_agree; [exact C2|]. rewrite L1. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru64arr_agree; [exact C3|]. rewrite L2. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru8arr_agree; [exact C4|]. rewrite L3. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru8arr_agree; [exact C5|]. rewrite L4. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply rrw_cells_agree; [exact C6|]. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
  - destruct GL as (G1 & G2 & G3 & G4 & G5). unfold rmrep_globals, RMLOCK, RNEED_LOCKS, RPAGE_SIZE, RLIBC, RGOT_SSP, RSSP_GUARD in *.
    split; [|split; [|split; [|split]]].
    + eapply rrw_cells_agree; [exact G1|]. eapply agree_on_sub; [exact AGL| lia| cbn; lia].
    + eapply rrw_cells_agree; [exact G2|]. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply rrw_cells_agree; [exact G3|]. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply rrw_cells_agree; [exact G4|]. eapply agree_on_sub; [exact AGS1| lia| cbn; lia].
    + eapply rrw_cells_agree; [exact G5|]. eapply agree_on_sub; [exact AGS2| lia| cbn; lia].
  - intros a ar Ha. destruct (AR a ar Ha) as (A1 & A2 & A3). pose proof (AGA a ar Ha) as AG.
    split; [|split].
    + eapply rrw_cells_agree; [exact A1|]. eapply agree_on_sub; [exact AG| lia| cbn; lia].
    + intros k Hk. eapply rrw_cells_agree; [apply A2; exact Hk|]. unfold meta_cells. cbn [cells_size csize Nat.add length].
      unfold AREA_HDR, META_SIZE, NSLOTS in *. eapply agree_on_sub; [exact AG| lia| lia].
    + eapply rrw_cells_agree; [exact A3|]. eapply agree_on_sub; [exact AG| lia| cbn; lia].
  - intros b gh Hb. destruct (GR b gh Hb) as (w8 & R & Hw8). exists w8. split; [|exact Hw8].
    eapply rrw_cells_agree; [exact R|]. cbn. exact (AGG b gh Hb).
  - intros rid r Hr Hk. destruct (SH rid r Hr Hk) as [HWr HB]. pose proof (AGR rid r Hr Hk) as AG. split.
    + eapply rwr_at_agree; eauto.
    + intros o v Ho Hc. destruct (HB o v Ho Hc) as [Bt Hv]. split; [|exact Hv].
      eapply rbytes_at_agree; [exact Bt|]. cbn. eapply agree_on_sub; [exact AG| lia| lia].
Qed.

Section NEWREGION.
Variables (st : mstate) (m m' : mem) (x len : Z) (k : rkind).
Let rid := s_next_rid st.
Let L := round_up_pg len.
Let r0 := mkRegion k x len.
Let st' := fst (new_region k x len st).

Hypothesis MR : rmrep st m.
Hypothesis PT : ptrs_in (fun r => r <> rid) st.
Hypothesis FRr : (s_regions st) !! rid = None.
Hypothesis FRs : (s_shadow st) !! rid = None.
Hypothesis X0 : 0 < x.
Hypothesis XA : x mod 4096 = 0.
Hypothesis LEN : 0 <= len.
Hypothesis XC : x + L <= alloc_ceiling.
Hypothesis RF : ranges_free (live_ranges st) x L = true.

Hypothesis AG : forall a, 0 <= a < 2^64 -> (a < x \/ x + L <= a) -> m' (wa a) = m (wa a).
Hypothesis ZF : k = RKGroup -> forall a, x <= a < x + L -> m' (wa a) = Some (b8 0).

Lemma rnr_regions : s_regions st' = <[rid := r0]> (s_regions st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.
Lemma rnr_lookup_new : (s_regions st') !! rid = Some r0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). rewrite rnr_regions. apply lookup_insert_eq. Qed.
Lemma rnr_lookup_old q : q <> rid -> (s_regions st') !! q = (s_regions st) !! q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. rewrite rnr_regions. rewrite lookup_insert_ne by congruence. reflexivity. Qed.
Lemma rnr_lookup_inv q r : (s_regions st') !! q = Some r -> (q = rid /\ r = r0) \/ (q <> rid /\ (s_regions st) !! q = Some r).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros H. destruct (N.eq_dec q rid) as [->|NE].
  - left. rewrite rnr_lookup_new in H. inversion H. auto.
  - right. rewrite rnr_lookup_old in H by exact NE. auto.
Qed.
Lemma rnr_conc q : fst q <> rid -> conc st' q = conc st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. unfold conc, get_region. rewrite rnr_lookup_old by assumption. reflexivity. Qed.

Lemma rnr_shadow q : get_shadow st' q = get_shadow st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.
Lemma rnr_lr_lo_new : x <= lr_lo r0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold lr_lo, r0. cbn. destruct k; lia. Qed.

Lemma rnr_old_disjoint q r : (s_regions st) !! q = Some r ->
  x + L <= lr_lo r \/ r_base r + round_up_pg (r_len r) <= x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hr. pose proof (In_live_ranges st q r Hr) as HI.
  unfold region_live_range in HI. unfold lr_lo. unfold PGSZ in HI.
  destruct (r_kind r); (pose proof (ranges_free_In _ _ _ _ _ RF HI); lia).
Qed.

Lemma rnr_regions_wf : rregions_wf st'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  pose proof MR as (WF & _). pose proof WF as (RS & WR & DJ & WA & WG).
  assert (RFimg : ranges_free ref_reserved x L = true).
  { apply ranges_free_intro. intros b n HI. apply (ranges_free_In _ _ _ _ _ RF). unfold live_ranges. apply in_or_app. left. rewrite RS. exact HI. }
  split; [exact RS|]. split; [|split; [|split]].
  - intros q r Hq. destruct (rnr_lookup_inv q r Hq) as [[-> ->]|[NE H]].
    + unfold r0. cbn. fold L. repeat split; try lia. exact RFimg.
    + exact (WR q r H).
  - intros q1 r1 q2 r2 H1 H2 NE.
    destruct (rnr_lookup_inv q1 r1 H1) as [[-> ->]|[NE1 H1']]; destruct (rnr_lookup_inv q2 r2 H2) as [[-> ->]|[NE2 H2']].
    + congruence.
    + cbn [r_base r_len r0]. fold L. pose proof (rnr_old_disjoint q2 r2 H2'). pose proof rnr_lr_lo_new. lia.
    + cbn [r_base r_len r0]. fold L. pose proof (rnr_old_disjoint q1 r1 H1'). pose proof rnr_lr_lo_new. lia.
    + exact (DJ q1 r1 q2 r2 H1' H2' NE).
  - intros a ar Ha. destruct (WA a ar Ha) as (r & Hr & REST).
    destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _). destruct (P9 a ar Ha) as [Pa _].
    exists r. rewrite rnr_lookup_old by exact Pa. auto.
  - intros b gh Hb. destruct (WG b gh Hb) as (r & Hr & REST).
    destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P10). destruct (P10 b gh Hb) as [Pb _].
    exists r. rewrite rnr_lookup_old by exact Pb. auto.
Qed.

Lemma rmrep_new_region : rmrep st' m'.
Proof. ltac2:(KReplay.run1z (kr_t_RMallocKit_A2 ()) [] "#'k,p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000p,4CE__O1g001X!s4+p,2MRg003:S1!sJ'p,4RN__p,2stp,1mO4g004ZS11g0055S12!sO+2stO2S13Q!sB$6[S14!sd43S15!sF%8?S16!sF+1mO2S17!sA%9gS18!sa79!sF%;MS1:!s?,2S1;g00=4S1<!s<0=O2S1>O2S1?O2S1@O2S1AQ!uQ53st'p,2m'O4S1Bf0Q13Q1AQ11Q15Q1@Q!s:%!s1%1Q17Q1?!s:&!s1%1Q19Q1>!s:&!s1%1Q1;Q1=!s:&;Q1=fAQ!v:'>[S1Cg00?5S1Dg00?US1Eg00@5S1FQ1FO2S1GO1S1Hg00@SS1I!v|%1g00B1S1JO3S1K!sr%CXS1Lg00D6S1MQ!s}$ERS1NQ1M!sV$F4S1OQ1LQ1Mg00FHS1PQ!sW$F\S1Qg00G5S1RQ1MO4S1Sg00GSS1T!sW$QQ!s?+Uf1g00GlS1V!tY&O6g00IIS1WQ1Mf0O2S1XO3S1Y!te%IkS1Zg00JGS1[g00JeS1\f1O1O2S1]!v>$CQ1Fg00L?S1^Q!sC%g00L_S1_g00M=S1`Q!s%Cg00MbS1aO1O1S1bO1S1cO1S1dO1S1eO1S1f!sA%gO1!s$%S1hO1S1iO2Q1[O3S1j!u#%NGS1kQ!tz$NcS1l!tz%!tw$kg00P<S1m!tt,PYS1nQ!sL&1S1oO2g00R8S1p!|]+O2S1q!wX%SYS1rg00T9S1sQ1J!so&Q1oO3g00UXS1tO3O2!s$%pB1000i201rpB1120i213rid!s3$1S1u!td$LQ1M!s+'CQ!x_&Q!xZ'Q1SQ1Uf3Q!ww-Q!wr%2O2O3S1v!s]>2!s]6!uF$w!t~$V8S1x!se$Lf5f3O3!v2$VQS1yQ1kQ!vG%5O1Q!vB%5!vB%zO2S1{g00VkS1|f3!v~%!sU'3!sU+3O!y=&}Q1|!sc$!v2+!s+/i222r2!v2$2i234rid!s4%3i242r1!s2$4i254rid!s4%5S1~!vZ$E!ud$FO2S20g00XIS2!zO%NQ2!w^$OQ20Q21Q1Pg00YcS22g00[;!{}'Fg00[YS23O4S24g00\2!|@-FQ23g00\SO6S25Q21O4S26Q1TQ22Q24Q!s:+7!|d$]1S28!w4021!|_$29!w4$^LS2:!wb$M!|F'!w|8g00^fS2!ts%Ff3O!xk2XO3S2<!{8%!{O%_CS2=!sU,S2>O2S2?!sI'mQ2>Q!|8%!w_$0!x6$2@!{}&CQ1FQ1^!sK,[O3!s?$x!{[%_`S2Ag00a;S2Bf0!y:$bUS2CO3S2DO1S2E!t5$|f0O1!xt&0O1Q2>!{o'!{u'0120!{},62a!{~%6i271a!s1$7S2FQ!x:$d0S2G!x:'G!x:,GQ1P!wF-GO4S2H!wZ1!s:$I!wZ$eJS2J!wZ1G!wZ%KO3Q!wU/!vp%2D!s+$!vY2_Q1dO1S2LO2Q!vU%!vR-!s<$1[!~U/!u^182gh!uS$8i291b!s1$9S2MO2S2NO2S2OO2S2P!#9Y%KQ2P!tL$uQ2O!s:&!s1%1Q1~Q2N!s:&!s1%1Q2FQ2M!s:%!s1&F!{>%ffS2QQ1Gg00g=S2!{6$1Ff1f0O4Q1JO3S2Sg00g]!#5?%g00iES2T!vL&p,1xp,1Lf2f1p,2RFg00jdQ1GQ!#:d-kB!};'!uE$UQ1GQ2Ug00k^Q!zQ&Mf0O3O1i2:2kr!v:$:g00mC!{Y+g00m`!#:G0!{W-5O4S2VQ!u6+2f!}%$Wg00n7S2XQ!u[$Q2W!tf,O3!s;,2V!}2$nQS2YQ1HQ1JQ1H!sE'!sz'3f2O4f0O3i2;1l!tr$;f0!sw,f@O6O3O5!s}-!vE'O3eO8i2<2HI!s^$<i2=1n!s1$=!s+$9!t2%Q2SQ!#6T&!vy'O2S2Zf2!#6<&!uQ$2p,1x!#6#/!so$1129f0!zH$!#;~-h!#;T&O1S2[!sE4!#<]>noS2\Q!#<`%2]O1S2^!st,!s$1S2_Q2X!{\$!vT,Q2[Q2_O4S2`Q2`!w:,`g00oTS2a!sS0!tiLQ2\Q2\!s2$!tj&bO1S2cO1S2d!to;O1!t/K2\Q!sr%e!sp;S2fO!yy$gQ!u:Y2\Q!tx%S2h!t3=iQ1iO4S2j!t49!tS$1S2k!vXR!x2<!tF'lO4S2mg0104S2nQ1GO1S2oO3S2pO3S2qO3S2rO3g010TS2s!xA%O2O3O3!{#&2ZQ2[!#>1'!xt%!zu+f1Q!uQ$g010nS2t!yK'`Q2j!y:,jQ2rO3Q!sE,g!sE3qO3!z1-j!sE3pO3Q!tk&j!tk%!to2i!to,!w0$2S2u!tr+2Q2kQ2lQ!tm0m!t/,m!tm6!sE1q!sE0j!sE3p!u40m!sE3o!u4,m!u4,!u60k!u6,kQ2lO2S2v!u6'g011H!#Lk'3len!sS$!s1%Q1n!s:&1!sP$2o!#Mb'p,2m'p,2M!z%%!#G8$14eS2wf0O2Q1Zf0!t@$w!z3$!}-$x!#:r%,2AGf1!u+$F!t10!#;R$p,1L!s=/3S2yeS2zQ2y!sZ$Lg016FS2{!#65&!s^%Lp,3ridQ!s>,3S2|eS2}Q2|g017dS2~Q2|!t3%g018KS30!s[%O1Q30!s`-1S31O3S32g018iS33!#AG$!t6%!sS%!sl$O!#HB$Lg019N!#=`%30f1!sI$f0O1O3!sZ%f1f0!{o$9k!s1$2O3i2>1ypB012>i2?1x!s1$?!u;&!tg-!vE%!s7,O2!tw,Q3!sF+1O2O<f0O4S34Q!u/$:LS35!uK16!#Cm$!sT$S37Q35!t5+!s?&!t5-S38g01:oS39p,1x!{`%3:!sP%!yV%S3;!s_&!sC%<!s4'^!sX-=O2S3>!#Hu-S3?g01;`!#4>&!#7C$3@!s6$fO1S3AO2S3BQ1Z!tc$@O2S3C!tq'A!yu$Q1[g01<HQ3@!s9$S3D!#;/&S3E!s/'F!s['!si$Gg01<eS3Hg01=A!s`%f1O3pB0000i2@2Ha!wM$@S3IQ3GQ3H!sf'D!#<4/@S3J!{$$g01=eS3Kg01>K!t7'O2Q3CeS3LO1S3MQ3EQ1FQ2ng01>lS3NO1Q1DQ3NO1g01?XS3OQ1Ff!w7$Pg01@6S3Q!yr$g01@TS3Rg01A8S3S!s;'AcS3Tg01BBS3UQ3Ug01BbS3Vg01CBS3WQ!sQ&Q3TQ!sG$Q!sB%fS3X!sB:DJS3Y!{}%E5S3Z!#:A2!#<4%!#<@&!s5%!s/0!#;J/S3[!#8~53\O2S3]g01EXS3^g01F?S3_!t:$aO2S3`O4g01FbS3aO7Q!t{9Q!tv$Q3`g01GBS3bg01GiS3c!s<$]Q!u2%2xO2O3O4Q3aO7O7S3dg01HLS3eQ3UO1Q!vC9!tAB!v4%[O2S3fQ3^Q3`!t/&S3g!t|CQ!tw$Hn!so,3@O2g01IQS3h!{\&iO3S3j!u+-kO8g01Io!t%,VO2S3lg01JQf0f2!~\$rQ1t!#5[%rg01KCf0!#D8$tO!un$Ko!u/%f1O3O4S3mi2A4__ffpB212Ai2B8__varmap!s8$Bi2C5__wit!s5$Ci2D4__x1!|%$DQ!#8>&Q3\!#89/3\Q!#81&S3n!#Pb'!{@%oQ1Zf1!|V$O2S3p!|[-Df0f;f:O2S3qi2E7__arith!tJ$Ei2F6__sat2!s6$Fi2G!s6%1!s6$G!s<'H!s<%3!s6$Hi2I5cstr0!s5$Ii2J4cstr!s4$Ji2K8heq_rid!sF%Ki2L7!s8&!s7$Li2M5heq_L!s5$MQ3peQ!#9w%}Q2|Q34Q32Q36Q!#6B038Q3:Q3?g01LNS3r!#5[,s!#Ra$!v[$i!#OI$1S3t!#;8'xQ1mg01LoS3u!#A%$MLS3v!sh+O2Q3=O2O3!#50&wg01MiS3x!sI&Q2sQ3Kg01NPO2S3y!#6:%1iO2eS3zO3S3{Q11Q3>Q1ZQ3=!s|&S3|g01O6S3}g01ORS3~!u+,40eS41Q40Q!#D}%FQ2aQ3Ng01Q1S42g01Q]S43!#3?$RFS44!s1&oS45Q!s%-g01SNS46!~f$47O1S48O1S49O1S4:O2S4;Q!sn$Q!si$Q48O2S4<!s4'6O2S4=O3O3g01SmS4>O2!tY%Q42!s_19O2S4?!s:'!sh+5Q!tK$2S4@O3O3Q!sh%nQ3NO1O3O3S4A!#7<,TYS4B!}[$OQ1Ff2O2S4Cf1!s5&3O2S4DO4S4EQ!#7Q%Q3R!~]9dQ!#3y'R!#6z9U7S4F!#4=U!#5H$!#6=$!#<3%2S4G!s9&!#NO&2S4HO3S4IQ3^!#5s&kO2S4J!#3n%!t4G4J!sa'lO2O3Q3^Q4G!#4V+4K!u\B!t2BfQ3b!sw,S4L!su+!v7X`!su0!sSA!v6&!#7p&O7O8S4MO8S4NO8Q3lQ3m!#5|$!#5p$!#5g$!#5_$i2N4__x!#ZB$Ni2O4__x3!s4$OQ!|?+3n!#TZ'f2!yQ%O!#Ha'2vf2!~:$!}c$!sD%P!sV$Zf3f4!#T|'4f5O2S4Qf3!#T}+S4R!s/'S!#6L-!s+$N!s+$Of0p,1Lp,1xf;f:f=p,2X0O6S4T!#6\$!t9&:!#CT$!#JN$f:!~v$4Uei2P2H!#6f$Pi2Q2H!#6,$Qi2R1H!s1$Ri2S!#6w$4!s6$S!#6n$!#6f$!#6Z$!#6O$!#6F%!t=%1!t=01!t=%VeO!vZ%@!s+$7g01U[S4W!#K3'Q2wQ2xO4eQ!#K7,W>S4X!#9|/4X!#@G22\Q1!#@+04Y!#KP1!#8%LQ3BQ3FQ3IQ3JQ!#Cc,Q!#C^-Q3P!~wD!#?g\!uT5!#B~&3[O1S4Z!#BW34[O2S4\!{P0!|RG!~[&\!tH&!vU$!#B3,4]!~U,k!|<C!w|+Q4[!ww1[Q!wV'S4^Q!#>Y0Q3q!zh%!s+$F!s+$G!s2-H!z/B!#=OQQ3sQ3wQ3{Q3|Q!#;@1!#8o+Q!#8FD!v9-!#3OD!#3G$!#3?24^Q!~7=Q!}x+4Ue!s0$P!s+$Q!s+$R!s+$!}CC!}%4Q!||/4XQ4Y!||2X^S4_!x'1_!zN$cO1S4`!|c~!|c~!|cC!#L`'!#_h=4aO2S4b!|o[b!|o'`O2S4c!|r0d!|rYa!wm1aQ!we'S4e!|r~!|r~!|r5!#B:B!#>|W!#A_/iO2S4f!#A_Nf!yg'!sa$g!#Ab3!~u,MO8S4h!~zZe!#?;%4O!#b}'2u!#?2%!#>V&!#>SI>!#>S%!xr%!#3V|_Q4`!#3V1ZAS4i!zg1iQ!#3N~!#3N~!#3N9!#3K$!#='6jO2S4k!#3:ZkQ!#3/1l!#3/Xj!wF1j!#3/,m!#3/~!#3/~!#3/2l!#<{dm!#<{~!#<{Di!|K&22Q!$,l4!s:$26Q27f1Q!$+e-29O3!|~/[fS4n!sE$!#K1$of0O2S4p!xm,o!#Um%O2g01]>!$<v-f4f3f\f2O6Q!$,QGQ!$,L'5!$,L64q!sd'FQ!tc'5O2!$'z-=!sf,S4rO2O3S4s!#\F'Q4rO2S4t!s7'mQ4r!$,K$!$,d3!s?'!$,d&2E!sE$!#Xo$!t;$O2S4u!sZ0!tS&!s^-k!tj/!t1$!$7>/4v!|F'w!s/%O!$'F,!vQS6!vQ8x!vQ56!vQ96O3S4y!vQ%z!vQ-yO2S4{!vQ-y!vQ;y!uq-!uH5!u:%g01^cQ3hQ1c!#5%$|O1S4}!zr$g01_FS4~!$6y$p,1mQ!s3'O3S50f0!v+M8!v+751!v+58!v+98O3S52!v+$53!v+,52O2S54!v+,52!v+:!s?'!v+4!u7J9!u73wO3S55!u759!u7+1!u7/9O3S56!u7%7!u7-6O2S58!u7-6!tv&o!u736!{h1!#bk$2AQ2B!t8%CO3S59O!vr%!$B&$jQ1q!u`,!ud%CQ!xM&Q4~f7!xH/7!xH':f0!v1G;O!$?-63O2S5;O3S5<!v;5<!v;+4!v;/<O3S5=!v;%>!v;-=O2S5!$6<,5!#cz$!$9o%4!zp$5!xX4=!vG=4!vG+A!vG&!#3H&4!~`$5B!sq0!tv&!su+S5C!#3K+4O1Q5!#3K45D!w83!u{3=!u{+5!u{/=O3S5E!u{%F!u{-EO2S5G!u{-E!t_&z!uo3E!uo=5!uo+H!uo25!u+%I!uo35!uo1J!tL${!uc3K!ys>;!ys/;!ys'L!ys&!v-,?!v-+7!v-/?O3!v'%M!v',!sC+@O3S5NO2S5O!v8-N!y5/8!y5%P!vD3N!vD=8!vD+Q!vD28!ue%R!vD38!vD1S!y5,8O1Q!tK%!vP1T!y34!uP1AO3S5UO2S5V!uP-U!uP/9!uP%W!uP3U!uP=9!uP+X!uP29!te%Y!uP39!uP1Z!uP,9O1Q!tK%!uP1[!xx<?!xx/?!xx'\f0!us3CO3!v3,m!s>,DO3S5]!uz/<!uz%^!uz3]!uz=<!uz&!uw2<!u4%_!uw3<!#>z8<O1Q!tE%!ut1`!xD5!u7-EO3S5a!u7/=!u7%b!u73a!u7==!u79=!tO%c!u73=!u79=O1Q!tE%!u71d!x':C!x'/C!x''e!x'&!uZ-GO3S5f!uZ/!xY%!$J61!sU'HO3S5g!ud=@!ud9@!t|%h!ud3@!ud9!s=$!t[$@!w7%i!up5j!x#0!tw4IO3S5k!tw=A!tw9A!t'%l!tw3A!tw9A!tw+A!tw%m!tw5n!wg8G!wg/G!wg'o!#6f'!uB/KO3S5p!uB=D!uB9D!tN%q!uB3D!uB9D!uB+D!uB%r!uB5s!w9-!tO-E!tO9E!s[%t!tO3E!tO9E!tO+E!zA'!tL1u!vf6K!vf/K!vf'vf0!to0G!to9H!s~%w!to3H!to9H!to+H!to9x!v;+!t0'I!s?%y!t03I!t09I!t0+I!t09z!uw4O!uw/O!uw'{f0!tS,K!sb%|!tS3L!tS9L!tS+L!tS9}O2!sq3M!sq9M!sq+M!sq7!uA2S!uA/!s3$O3!{w/1\fO!t69P!t6+P!t67g01`!$j:&!#@M$YfXfQp+01BfWfMO8!sq$|fQO!$Wd&Q!#@d-Y!$U0$g01b>S5~!#Gt+ZO3fRfNO!$C=,1|fRO!$^M/R!tk+R!tk%!$OF',2AGfX!#Z;J9!t_,`O3Q1ifLO3S60Q!$=V,!sI,aO3S6!vK%!#zY'62!#`?69Q1\f\!vw+!sp%!s8$O2!t&01\f^O!sy1!s+%f2Q3LO1Q3Ep-!#[t,!s%/!$+d8!$-$':O1S63O1S64O1S65O2S66!sR063O2S67Q!$-u&dCS68!s1&l!s-%eM!$&Z&69Q4;O3!sg'?Q4=O3S6:!$H2%!$-F=5Q65O1S6;O2S6<!tP14O2S6=!s:';!$-k,!sh/7O2S6>!t@$O3S6?!tB0!$-x,6@!#_2+B!s`$!s+-!$-p$!u}$Af7g01ekS6BQ1FO1O4f2!sL0!t?$Cf3Q!sG+O4f1!su66O2S6Df7!sO,f7!sA&!uQ$EO4O4S6F!#e~C!$/FKcO2S6G!$/T+2b!we%HO3S6!#l`$!$/\$]O2S6!$/A&S6!$-Wf6!$-W'6L!sua!uH-2\!$M'$6MO2S6NQ!#n%&6H!t;+O!u2d^Q6N!su+P!sua!u+'!$[/+6QO2S6Rg01fIS6S!uU&6GQ6NO3S6T!tH+U!tHD!#kvU6R!$Ba06V!#kCL6R!w6$!#kC+6W!tqYg01g0S6!tF8f9O6!u9BJ!#tY+!$Z8L!s%A!#{4+!s%X6QO1!s$9S6Y!sA;!s$MS6ZO2S6[!w{+\!#vP,!#ll:L!#p#/S6]O8S6^O8!s$,!#m$Li2T4__x4!s4$Ti2U4__x5!s4$Ui2V4__x6!s4$Vi2W4__x7!s4$Wi2X4__p!$G%$X!#:;;1k!$7T$6O2S6_f2O2S6`!$8'%5O2S6a!sI&7Q1iO2!#cv$kQ1[f8O2S6b!#@1$f7Q1mf8f9O2S6cO3S6dQ11Q1kf8!sl%eQ1Zf5!sK$!sn$S6fO!t:$gQ11f=!sP$Q6ZO!$9P+!t,$hQ11Q6bQ1Zf8!$HX%!#<k-S6i!#yo1!s+;!#pN1!s+$T!s+$U!s+$V!s+$W!s+$X!#P9%!{F~Q!#wJ$!z_g!#Ex16j!#BO%_O!#fN/gO3Q1\f_O1!#]^'g!#DZ0p,1xfdf>fCfOfSfWfcp+01T!#}B$@!#su$!#s_,!#w#-Si2Y!$<C$5!s6$Yi2Z!s6%!#}z$Z!#t9A!#D4H60Q!#CL+9Q1\fZ!#C@3Z!#C@6!#Cg&S6kO2S6l!y2/Q3rQ1\f[!sp'!$LO&!s^+mQ3uQ1iQ3v!sq/O2Q6k!$LK+Q3x!sD,Q3z!#Q_$6lQ1ZQ6k!sX'3}Q3~Q1\f]!t_+meQ6m!#ym53r!x%,iO3!tj2!sA+jO3S6n!ts06n!t='1^!s3'S6o!tz1!s>$!tv+!vJ%6o!}2%6o!t~1!t;+k!tV&S6peQ6p!#3V9!#Fn4?!#D\3@!#Ek%q!#DM'S6r!#GN>6;O1S6s!{H%t!sG&!#GL'!#Eo/@!$gu'!s~%u!s~&!t/+!s8+!t8+!sx+!#Fk%sO2S6v!sC'8!s+$9Q6=!#G|'67!#Fb%!t6-w!t,'!s/8!#F{+!s$/!#G+=6Af8Q!#Fu46C!s=/S6x!#Fn36Df8!#FX%8O2S6yO4f3Q!#F_$!$$EC!$4+\!#BK']!wk%z!$,6G!#G/$!$M^+6{!#<LD!swAzQ3^Q!#CP'!srC!#GED!#FRD!#D[D!#C2D!$QE,4h!#>f-!#>hN!#>`$!#>X$!#>P$!#>H&[4__x8!s4$[Q!}m;!$OZ'1!#>D$|f7!#6X$6_!$L`%6}!#=>$1mf5!#>o$~!#=E'6!sR&ff9O2Q6dQ6g!sx,7!zI$70!$PT-7!#4R$!sI$6c!$8b-8!#>D,9!sJ&Zf9f:!#VX&f:f;O2f9O!%5h7!#>Pu[f0Q1|fe!#Wt'e!#<K0m!#<K$e!#<K,mO2!$:R'jfBfCfIfUf]fifofp!#<B$!x=%!$R0&i!$Pq/iO2O2ei2\2H9!sM$\i2]2H8!s2$]i2^2H7!s2$^i2_2H!#<U$_i2`2H!#<q$`i2a2H!$RB$ai2b2H!$bG$bi2c2H!$by$c!s+$!$2X$!#=k$Y!s+$!#=EAO3!#]S1XO!#]S,!s3$O3!$3\$!$3V%i2d3RB!zq%di2e4RBAL!s4$e!$sb$n20010!s#$12!s/&!sF$Ri2f3RB!s3%f!sSEg2NK!s2$g!sREh3Sa!tT%h!sS+1!sS;i3Sa!#Gr$i!sSEj3Sa!s3%j!sSEk2C!$qy$k!sREl3Hr!sS%l!sSEm2!sR&m!sR712?000i2n1!wq%ni2o3H!u,&oi2p2!s2&p!$7~0!{F&2O2S71Q1iO4e!sM$!$8S$!#KQ$7Q22Q!%9v4!s:$2HQ2If1Q!%9O-2KO3Q1FQ11Q!$8%1_Q6MO1S7!#oW%g01gT!#cT/!$818!$7Q$!$6y$!%:3$!$6t1!%:',!#fL,!s?'!#n$&4uQ4vO2S7!%:<'O!$5x:!$5@$!$4h$!t@&!$4c0!t@:y!t@-!t57Q!$3~,!$3F$!$2n$!t2%!$2i1!t29!s?'!t26!sj$5!s+$7!s+$9!s+$!$1V0!sc%!$1V5!vJ01]!$131Q5:f0Q!$/|$!$/L$5A!s+$!$/G0!sk$!$/;6!t+05BQ!$-#0!s;$!yH$5H!s+$!$,H0!sc%!$,H5!s|1IQ!$+@-Q5Lf0Q!$'F$5Q!s+$!$'40!tz%!$'$5!s|1RQ!$%l-!s9$X!s+$!$%X0!st%!$%L5!st1YQ!$$8+Q!$#k$!#r:&;!#r:%!s}'[Q5]!su&!t3%]!t3&!$#]5!t31_Q!#~O+!st-a!st0a!st&!#~B5!st1cQ!#}4&Q!#|g'[Q5f!st0g!st&i!st3g!st2hQ!#{8&!sd-k!sd&m!sd3k!sd2lQ!#y}$Q!#yX$!sd%p!sK&nQ1l!#~b$S74!sp2!#=t'LO3!sz2qQ!#x]$!sV9M!sV4tQ5uO2Q!#wB$!sV4O!sV4wQ5x!t+%5yQ5zQ5{f0Q5|Q5}g01i:S75!#5Z%fMfA!#<}$1FQ1|!#s{$\fMO1O3Q!#qd-VO3fNfJO!#qd0N!#qd0N!#@n'NO1!#qd4T!#qdU\!uR$fDO3S7!%1A&!ub%!#ql3]!u}&!#qi'77!$S&:!#]d;!#mo,!#l:D!#k1D!#j\g6N!$Z:&L!$t8&!#jQ+78!tRDP!#KGd!#h|9!#hOQ!u<%72!$jq079!tL+!#ciZ!s+$!#L#5!s+$!#cA<6`Q!#b|,2L!#b|$S7:Q6bQ!#b_$!#bV/!#?'&S7;Q!#ao{!#_f'Z!#JA0bO3S7<!#]K&!#A|&!$4E1p,1xf_f=f>fFfJfRf^p+01O!#_i4!#_]$!#_i/!s+$!#I6$!#_Ob76Q!}2,!#]1661!}{&!%+O&2LQ1[!$,:$!s6$7<!#]&%2LQ3vQ7<!~8&Q1^!s3'S7=!#]&0!s>$Q!%+5'2LO2e!#:y-7=O2Q1ZQ7=!ss'!#]61c!#3G%S7>eQ7>!yK9!#]64!#[0+6!#Z},!#]Q'@O3S7!#zh-S7@!si&!s/+!sr6<!#]22!#\6+7!#}4+;!#^G$7A!#\;07B!t0'B!#\%2!#[yCyO4f2Q!#[_:!#\@+!#[Z~!#[Z/^O2S7C!#Z/&!#[$c7CQ6S!#{$+!srC!#6_~!#6_+!#5[,!#Z^0!#5[i!#ZT<6}!}%%f8f5O3Q!#5S'7;!#>$%70!#YR-!#Yl$6h!#Vs%8!#YW$kQ1m!#YW$!#Ys$!#YE~!#YE+]!#?U']!#6&0!~U$!#jD$!#6#&e!#YE,bf>f?fIfMfUfafh!#5t/!uN&a!#YC/aO2O2!#RD$_!s+$`!s+$a!s+$b!s+$!#XY:!#XSLT!#XS-T!#XS5!x7$d!s+$!#WoEq3SbA!s3$q!sSEr3Sb!#WC$r!sSEs3Sb!s3%s!#VBDt2Kb!s2$t!sREu2C!sR%u!sREv3Hr!sS%v!sSEw2!sR&w!#Wo<!w&$!%ap$o!s+$!#W]071Q72O4ei2x2H!ss%!%Q5$!#dD$9!z8$MQ1YQ5!%bQ$!#9l$\f3O!tA$!#W;%}O2O2fDf5f4!%mp$1Q!$Y9$5C!#:G+!$ZI%!#I6$D!}U$rQ!%uG'!$Y=%3Q!%uB-!sQ$I!s+$J!so05!so+K!so35O1Q1z!so0!#V'%!$@K&7!sc+S!s{08!s>+T!s{3!$Tt%!s{011Q5Z!sg09!sg+[!sg3!$S3%!sg,Q!$_E'!$?o&;O!$?o/!s~-<!s~+`!s~3!$Q=%!s~-!s_/=!s_+d!s_3!$Oe%!s_'!#U:$!s_+?!s_+j!s_3@O1Q5i!s_,11Q5n!sK3AO1Q5m!sK&Q!$U9'mQ1\fCO1Q!#Pd$!$C?2!sh/DO1Q5r!sh'!#O@+EfCO!#O@,E!#O@$E!#O@%fGfFfEO!#O50F!#O50F!#6^'F!#O56D!$zF`!#He5!#AC27Q6?!$>q:;Q6:!$=q5!#@m@5!#uh0D!#@r,!s?&f5!#@eI!#NwFRQ6GO3S7DQ3^Q!$<Q'!#Oy`!$<N$R!srK!#Nw^7D!#Nd,E!t9[!$8887O6Q6\O7S7F!#Oe+]!#A+e!#OU7kQ1m!%DL$S7G!%U?$ZQ1[f!#ZQ&kf5!s<&f2Q6~O2O2S7HQ11f8!sC$!$2x&6a!#3<'!$w`$Zf5!$2u5!#@oW!#Oc/Q!#\A$IQ!$L}%!#OJ2Nf=fIfMf~!#@K$;!v=$!%$3Z!%$/i!}}<=Q7!}}'S7J!#K`&J!sN6!~V+!#L?$!sY&K!sY'K!#L;P6!~L0!s2,!#LE36!#LE~!#LE3!$E7'!#KnAD!%5^:!#3>V6NQ6S!#3>L!~M-!#KV&!#KP^Q!y;5!#}O%|!|V%kQ7G!#~c$!#KT%6f4O3Q7H!%7[&Q!#KK-4!}C+y!}9$!#~{&1mf6f7O2f5!}HhV!#K,$QO1Q!}@+!#Jc'Nf:f;fMfU!}80!t`&M!#J]/MO!#J]'!#JK:!#JE=!s-$!#Iy%!#JQ1B!#JQ-B!#JQ%i2y3_H!#ID$yi2z2!#{~%z!#IPD{3_H!s3%{!sSE|2_H!s2$|!sRE}2!#|p%}!#H{>212!$Dj$!#HO61\f2!#?v'2!ub$4ei2~2Hk!sT$~i302HqpB013!t:%0i311!s7%1O;Q!&Gr9!&EF$7Lf0Q7LQ11!&DL$Q!&G[22m'O3S7!$vY$!&GW+2m'O2S7N!s=$8!sY8!#r`$:!s;-2S7PQ!&GK'!s8&QO2S7RO2S7SO2S7TO2S7U!&33%3Q7UQ11Q7MQ7T!s:%!s1&1Q7NQ7S!s:&!s1%1Q7OQ7R!s:&!s1%1Q7PQ7Q!s:&!s1$2!$e}&1L!#lU+0O3S7V!#8E%3O1g01j^!wz%!vx,31!sc$L!sf+f0!sX,!wA%S7WQ7V!#`]'4n!&IU$f1O2!#TA'1!#`M+pB1131g01l[S7XQ!&L<,3st'!#=;%4!&JH53S7Y!u|&!wH1!sI0Z!wI'!s<,2S7[!wJ$!s90\O2S7]O2S7^O2S7_O2g01m6Q7XQ7YQ7_g01o9!w~&3st'Q7Wp,2PTf0Q2sg0212g022L!u,&1O2!t$$f>O8!si$NQ7^f:!s1$ZQ7]!%:9I!sr&!%::$g023c!tP7!&$a$!&<J+g025\O4g0276!t^32f1f0f9!s-%O3O;!w{$!$&_07Ze!tw$[Q7\!$&lI!tw,K!tw$8Q!tw8!tR/5!tR+:!tF$!#SZ07[e!#S^&!&GJ;1Q1V!tI-1XO3Q59g02:Kf3f2f1!#LR%!w-%Lf3!zi'S7!#P2$Mf2p,2r0!$|8'xQ7`O1Q1v!#:,$!sb-4!sb,a!sb&3!sb4a!{\&!t}9!&;b-6Q5;O3O2g02<NS7b!zK-f5f4O4f0!tJ,5!tJ,c!tJ&4!tJ1!sM$6!sM,!#R$$Mf5!sM&Q!t017f6O4S7e!#Sc%Lf8!sa,fQ2Y!&+M+1L!uG>0!wF2WQ1Mf9O2!#Q2%Mf:!tM92f;O4!~\-!#3`&!t8<!t['!t<-S7g!t?&8O2S7h!tB+9!tB'2YQ1M!s3$!y\27g!yA'!tf1!t4%f2!tj$12~!tj,20!sf3W!t&'!ud'2AQ2B!s8%!$&6%7Xg02>4S7ig02?IS7j!t4&!&?%%4!#AD&1Q!%x>%!&?@$O2S7kQ1Cg02@`S7lg02B=S7mg02CZS7!#6M%!ww&2S7of2!y^$E8S7pf1O1O3S7qQ11g02FUS7rQ!tH&!&@N%f3O2S7sQ2aQ4|g02GmS7tf2O1Q2nQ4|O1S7uO3S7vO!$2?'[!#M8+1_Q1gO1S7w!tx%x!#|a+y!s/%i321v!vZ$2i331o!s1$3Q7XQ3;!sw&2ZQ3DO2S7z!uw&!t3%0O2S7{Q1Z!%Sz$!t/%|!#9a%4}g02IH!uC+4~!uF'1O2S7}O1S7~O3Q3e!u;%80O3O1S81!td'41i!tY$4S82O2!#LhNp,2ZFf6O1!t|+!tF$!#`i'2!$\&%!#C#/!$Xo%WQ4|Q7tQ1[O1O2S83!#;>-27S8!xu$!%S{U!#V$D!$fl+85!#Ik+g!%RLGZ!wV&Q3o!#GZ-!w_$x!#Fu$!$CN$Ei352ZFpB213!$D+$G!#FT@Q7XQ7zQ82!#\1a!wZ$9O1Q84!#UM/!#Ph'6?!#[h1!#P@2C!#Ot+D!$q}0!%X@Y!#X>95!$iPB!#uC%bO2S86Q3^Q!$fq'!#[xb!$pQ$`Q4GO3S87Q3^Q86!#OnI!yK/!t3?!s}%!&0W+!#P@V!#ZX11f3Q1kf2!$el'kQ6|f3O!#ZZ&!s:&7G!&8x0!#OGB!#Y]&!#YG/L!{8$+01Lp,2XC!{B%!$LN$E!{<-!#YQT1FQ7|Q2YQ4}Q83Q4}!#4w'Q1NQ4|Q4}f0!#3#$f0O2S88Q1Ng02JE!#5B$KDQ7jg02LHS89Q3i!#5H,2O2!#f,$_!$sd$3Q1r!s[%M2!&[,$2N4g02O;!s4&P:g02PXQ!so+7s!sg$30g02Q5!&\F$!s{&80n!#O3&20000Q80i363segn10!#p@%21113600!s8/012901Q!#6v$pB013!#u=%Q83!s<$S8:g02R3S8;!v2-NQ4|p-0f0Q3Hg02ROS8<!s}$33!s}%!#P\+nQ3}Q80f0O6Q8<g02RlQ8<f!#49&Q!sK$RQ1xQ8:O1e!#71$7~O1!#33$2Q7}!#8ET8O1Q84!#3f,!#7Q1!&-TEW!#7hX!$]3-8=!#\MAGQ3bQ4H!#3>5!tLW`Q3^Q87!#]CG87!$7P+3`Q4H!$7H,!~gOS8!$0E-!#AK'f2O2S8?!#Fg%kf1Q6|!~g%6|!$[x$!#sr%!~Y;S8@!#?6$f9!|K$8O4!~<4!#:RAO3O6Q81ei372Hi!{B$7!s+$4O4!#CN'7kQ7qQ8;g02SKS8AQ7oQ8AQ1CQ7lQ7mf0f4O2Q7pf3O1O3i381s!sj$8f0Q7n!#ME&!#C[$8Bg02TgS8C!zT'O6!sp+Q8Bf3!sq%2!~[$8;Q1NQ8A!#G^'8AQ1PQ1!&_~&8AO4Q!&sX-8AO!#L>%g02Vf!#K[+!sm+!t9&g02XBS8DQ8AQ8Ag02X]S8E!sJ$g02Y9S8Ff0O5f5!t]%4O!&IU$133f0Q3e!sO$p,3FRs!u60!sv&Q!sq&Q8F!sS'O5!vD0Q8;!sZ'F!t3%l!sm%f0Q7pf5!vh%91c!tC$9!s<$Q1[!tl$Z!$T[&f5O2!tM,!sF%!t|+!s=2!t'%!sE$7!sE%1Q!#Gh49!#tC$4|Q7tf8O1Q7u!{[$!$y#,!#GF$!zT'!#N#$!tM15!tM67pf6O1O3g02\A!uc$F!sE$lQ1Ff!sl$[i3:4hintn01139!#6x%3!s'$!#SN$n!st/7O1f0!us%1FQ1[f7!#xg+[f8!%=?-[f9!yb&FQ1!$2S$!ur7<O2S8G!uu,0!uu0!#I5%!uu+i3;1z!wc$;!t%1!um30!w4==!w4-!sV&uO3S8H!#Kg,Q1[!#>\&!tJ&S8IO2i3<2HcpB113<!tT$2!tH4!#Hh$3Q7X!tI/8GQ!t-$8IQ7X!t1&8G!#43&Q1mQ8Gg02\^S8Jg02]>Q4|Q8HO2S8KO1S8LO2!#LQ$8Mg02]^S8Ng02^=S8Of0Q8KO2S8PQ!#LE&^US8Q!#LH0!us'>O2S8RQ8Jf!#=8&3g02_hS8S!tA%f1O3S8T!#_5/4S8U!#LQVC!#Gu1!#q\2>Q6q!#|g3!#G}6!#Gr'!#;bY8=!#Gs:4O6!#F9l!#<T$!#;-'!#F7O!#F1-1Q3o!#yQ,!$&$&[Q4O!#Eu3!#:<0Xf0Q1ZfD!#RN$!s-$xfB!#E[$5!#:ERQ7XQ8MQ8U!xh/g02`!#{M%Q!y_$!&Hl'1S8VO2S8W!zh$!sI,!#E+&2S8X!sA%33!u`'kQ1Ff!#Bl$?!s4%Q1Fg02a!#=2$f0O2!#g-%>!sK&8WQ8Xg02a!%xn,!s%,m!sv0!s19m!zL's!t:%b5!tE+bX!#>A$0O2O4O2i3=1m!~F$!&qx$=!uh$R!&`C%8RO2Q8V!uV'g02c<S8YQ8N!t_,8JQ8J!tW:8N!so'J!%u[$!s>&!vn&!s~'!&e@&!vd,ZO<OBQ3DQ3D!&av&DO2O<!#RTZF!}]'!$$~2!$/O2?!$/k-!}f;!$/%/2Q6E!#{m-Df4!#Rw|6!#RwB!#FT$!#Qh'!#zZEF!#S6h86!$X{%J!#S3q!t0%87!%?n,!y;&[!t@%!#SN1!#|jYXi3>4__p!#qp$>!yA611f4Q!#G}%f6Q1kf4!#St,1mf2f4!#|<$Q4P!~z&4Q!u#,!#T$<!#T-<!#|O$XpB113>!#T:%kQ1[fGO!$W12LfGp,1xfEp+01Y!#TH,:!#5k3!#THG!#Ij%!#6#&8MeQ8NQ8P!s+&!#Q^%!#<r9@O2S8\!#<r/Q!#<`%137f1Q8OQ46!#=l%]Q2!xX$!sb&?O2S8^!s7$!#UQ/!#a^'0O1O1Q88g02caS8_Q7j!s='2!#Se30Q!#aw$013;!#VY0!#VV288Q!sr'Q8\!ssC3Q2s!ss%!#s-%!s]$^!$#J$2ZFf@Q8^!#?652~Q8]!#BU%8LO2S8`Q33!#6P%8OQ8JQ1Zg02e@S8aQ46Q1[!#5u&[O2Q8KQ8L!#6S&LO2O<f3O4Q8`!#5j6g02ebS8bQ8KO!#C|&!#BF$!#@O+H!#T[$8>Q!#O['I!wM$G!#O[5Fi3?5cstr1!s;$?!yL/i3@3Hi0!s?$!$OE$!#Ow41mQ8^!u?$g02fG!vN%6!yb;8^Q8J!&^U%O1O3S8c!wF$e!sW'cQ!#CY&Q46O3O3e!wa$7!za$OQ45f0O1!y{$!wO:!sJ$4O1!&_e+!w`$mQ8J!%|I$!}r+!#3},d!wv5Q8a!sp'!{-$f0!sW,!#;9$S8e!s{&O1Q!#<0$!#<3'45!#<3%8eg02fhf4!tN'!#<''4!uz$<!#<#38Z!xo'dQ8b!$K'$!xU%J!$KS%!#F>AJ!#F>-!#ZG3!#;55!s<'3P!#F3-O4!#FAO!#E8D!$k:'!#:<e6HQ!#8z$bQ8[!s}3!#<W93O6!#9AI!#FT&7{!yR%f!yM8f3!#8<9X!#P]$!#6J=KO2!#EZ$!&$4%!#6L%!{`+!s>%3O3Q8Jf;O1f5f6!}r7!}i5!}b;p!#ZM,f0O1n0112=0102011112=f0!#c6%!#Zr-!#MRY!z44!y]&!y[,!#aC[3!&M0I!#rZ$!$p>$wO2!#Ar,!xl9Q8If0!w#4!#^PB4!vJ$<f:f1f5O7f:f!&LC&P!y_$Q!vt%!#em+!w+'2Rn2002!#Wb$010101!#Zt16!#Ua<8!#Yo-7!#Vx/!#?0$7O2Q1Zf7!#Yv1!t{$9!#Yl&1f0Q2s!#U]$f!#77%!ty$R!uw$<!s+1013<i3A2Ho!s2$A!s+$!#B7$!#XC&iQ!#}s,!'/s-!#}z4!'0P/O2Q!#{|&pB1!s|$1133O2e!s}1Q1\!$#A&1nQ1l!s3&O1S8f!t278f!t&%q!vd4!sp,!#ay$vO4Q!#}Z+!tY9!$%[5!sj%!%6<%~!v&$0f:f0f1f8O!$19$R!s<&9f0f7O!$=3$R!$>,Bf!uY$!$/s$cO!$/s>5!&:m54O2!$0\-d!sg@6!sg65O2O3Q!$/>$xQ7f!sg@9!sg07hO3g02gL!%80-!$-s-:f9Q8Cf:O1f<f:!v5&4!vK'i3B2NE!vQ$B!vC60!vC-!|h$!sD-21100!$AJ$!zq$3!w[/!s2$!$0-&7\eO4!s$'i3C5Hconc!s[$Ci3D3S!$D%$3Di3E3GR!s3%E!$C%C3F3A!sS&F!sSEG3GL!sS%G!sSEH3CX!sS%H!sSC!s+$!$D~?2!sy$I3MR!#Cw$IQ1Bei3J2LG!s6$Ji3K3RI3!s3$Ki3L3RI2!s3$Li3M3RI!s]%Mi3N2RI!s2$Ni3O2WG!tp$Oi3P2W!~}%P!tV'1!$h#:3Q2DJ!sR$Q!sRER2W!|]%R!sRES2RS!sR$S!v&+1!v&;T2SH!sR$Ti3U2G!t2%U!w]EV2A!sR%V!sREW2GL!sR$W!sREX2CX!sR$X!sREY2WF!sR$Y!xbEZ<CEIL_RANGE__!x$$Zo").
Qed.

End NEWREGION.

Section DROPREGION.
Variables (st : mstate) (m m' : mem) (rid : N) (r : region).
Let st' := drop_region rid st.
Hypothesis MR : rmrep st m.
Hypothesis Hr : (s_regions st) !! rid = Some r.
Hypothesis PT : ptrs_in (fun q => q <> rid) st.
Hypothesis AG : forall a, 0 <= a < 2^64 -> (a < lr_lo r \/ r_base r + round_up_pg (r_len r) <= a) ->
  (RMLOCK <= a < RMLOCK + 4 \/ RLIBC <= a < RLIBC + 0x418 \/ RGOT_SSP <= a < RGOT_SSP + 8 \/ RSSP_GUARD <= a < RSSP_GUARD + 8
   \/ exists q rq, (s_regions st) !! q = Some rq /\ lr_lo rq <= a < r_base rq + round_up_pg (r_len rq)) ->
  m' (wa a) = m (wa a).

Lemma rdr_regions : s_regions st' = delete rid (s_regions st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.
Lemma rdr_lookup_inv q rq : (s_regions st') !! q = Some rq -> q <> rid /\ (s_regions st) !! q = Some rq.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros H. rewrite rdr_regions in H. destruct (N.eq_dec q rid) as [->|NE].
  - rewrite lookup_delete_eq in H. discriminate.
  - rewrite lookup_delete_ne in H by congruence. auto.
Qed.
Lemma rdr_lookup_old q : q <> rid -> (s_regions st') !! q = (s_regions st) !! q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. rewrite rdr_regions. rewrite lookup_delete_ne by congruence. reflexivity. Qed.
Lemma rdr_conc q : fst q <> rid -> conc st' q = conc st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. unfold conc, get_region. rewrite rdr_lookup_old by assumption. reflexivity. Qed.
Lemma rdr_shadow q : q <> rid -> get_shadow st' q = get_shadow st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. unfold get_shadow. unfold st', drop_region. cbn [s_shadow set_shadow set_regions]. rewrite lookup_delete_ne by congruence. reflexivity. Qed.

Lemma rmrep_drop_region : rmrep st' m'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  pose proof MR as (WF & CX & GL & AR & GR & SH). pose proof WF as (RS & WR & DJ & WA & WG).
  assert (Hconc : forall q, (fun q => q <> rid) (fst q) -> conc st' q = conc st q) by (intros q Hq; apply rdr_conc; exact Hq).
  destruct (WR rid r Hr) as (B0 & _ & RL0 & BC & RFr). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in BC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  assert (OTHER : forall q rq, (s_regions st) !! q = Some rq -> q <> rid ->
            r_base rq + round_up_pg (r_len rq) <= lr_lo r \/ r_base r + round_up_pg (r_len r) <= lr_lo rq)
    by (intros q rq Hq NE; exact (DJ q rq rid r Hq Hr NE)).
  split; [|split; [|split; [|split; [|split]]]].
  -
    split; [exact RS|]. split; [|split; [|split]].
    + intros q rq Hq. destruct (rdr_lookup_inv q rq Hq) as [_ H]. exact (WR q rq H).
    + intros q1 r1 q2 r2 H1 H2 NE. destruct (rdr_lookup_inv _ _ H1) as [_ H1']. destruct (rdr_lookup_inv _ _ H2) as [_ H2']. exact (DJ _ _ _ _ H1' H2' NE).
    + intros a ar Ha. destruct (WA a ar Ha) as (ra & Hra & REST).
      destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _). destruct (P9 a ar Ha) as [Pa _].
      exists ra. rewrite rdr_lookup_old by exact Pa. auto.
    + intros b gh Hb. destruct (WG b gh Hb) as (rb & Hrb & REST).
      destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P10). destruct (P10 b gh Hb) as [Pb _].
      exists rb. rewrite rdr_lookup_old by exact Pb. auto.
  -
    eapply (rmrep_ctx_extP st st' _ PT Hconc eq_refl).
    destruct CX as (C1 & C2 & C3 & C4 & C5 & C6). unfold rmrep_ctx.
    assert (L1 : length (actives st) = 48%nat) by (unfold actives; rewrite map_length, seq_length; reflexivity).
    assert (L2 : length (usages st) = 48%nat) by (unfold usages; rewrite map_length, seq_length; reflexivity).
    assert (L3 : length (unmap_seqs st) = 32%nat) by (unfold unmap_seqs; rewrite map_length, seq_length; reflexivity).
    assert (L4 : length (bouncess st) = 32%nat) by (unfold bouncess; rewrite map_length, seq_length; reflexivity).
    pose proof (round_up_pg_ge (r_len r)). pose proof (lr_lo_ge r).
    assert (DD : ((r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x2d000 <= r_base r) /\ (r_base r + round_up_pg (r_len r) <= 0x2d000 \/ 0x60000 <= r_base r)) \/ round_up_pg (r_len r) = 0).
    { destruct (Z.eq_dec (round_up_pg (r_len r)) 0); [right; lia| left; apply rreserved_disjoint2; [exact RFr| lia]]. }
    assert (AGC : agree_on m m' RLIBC 0x418).
    { intros a Ha. unfold RLIBC in Ha. apply AG; [lia| lia| right; left; unfold RLIBC; lia]. }
    unfold RLIBC, RCTX in *.
    split; [|split; [|split; [|split; [|split]]]].
    + eapply rrw_cells_agree; [exact C1|]. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru64arr_agree; [exact C2|]. rewrite L1. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru64arr_agree; [exact C3|]. rewrite L2. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru8arr_agree; [exact C4|]. rewrite L3. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply ru8arr_agree; [exact C5|]. rewrite L4. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
    + eapply rrw_cells_agree; [exact C6|]. eapply agree_on_sub; [exact AGC| lia| cbn; lia].
  - destruct GL as (G1 & G2 & G3 & G4 & G5). pose proof (round_up_pg_ge (r_len r)). pose proof (lr_lo_ge r).
    assert (DD : ((r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x2d000 <= r_base r) /\ (r_base r + round_up_pg (r_len r) <= 0x2d000 \/ 0x60000 <= r_base r)) \/ round_up_pg (r_len r) = 0).
    { destruct (Z.eq_dec (round_up_pg (r_len r)) 0); [right; lia| left; apply rreserved_disjoint2; [exact RFr| lia]]. }
    unfold rmrep_globals, RMLOCK, RNEED_LOCKS, RPAGE_SIZE, RLIBC, RGOT_SSP, RSSP_GUARD in *.
    split; [|split; [|split; [|split]]].
    + eapply rrw_cells_agree; [exact G1|]. intros a Ha. cbn in Ha. apply AG; [lia|lia|left; lia].
    + eapply rrw_cells_agree; [exact G2|]. intros a Ha. cbn in Ha. apply AG; [lia|lia|right; left; lia].
    + eapply rrw_cells_agree; [exact G3|]. intros a Ha. cbn in Ha. apply AG; [lia|lia|right; left; lia].
    + eapply rrw_cells_agree; [exact G4|]. intros a Ha. cbn in Ha. apply AG; [lia|lia|right; right; left; lia].
    + eapply rrw_cells_agree; [exact G5|]. intros a Ha. cbn in Ha. apply AG; [lia|lia|right; right; right; left; lia].
  - intros a ar Ha. cbn [s_areas drop_region set_shadow set_regions] in Ha.
    eapply (rarea_rep_extP st st' _ PT Hconc eq_refl); [exact Ha|].
    destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC).
    pose proof (rarea_lr_lo st a ar ra WF Ha Hra). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    assert (NE : fst a <> rid) by (destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _); exact (proj1 (P9 a ar Ha))).
    pose proof (OTHER _ _ Hra NE). pose proof (lr_lo_ge r). pose proof (lr_lo_ge ra).
    assert (AGA : agree_on m m' (conc st a) 4096).
    { intros a0 Ha0. apply AG; [lia| lia|]. right; right; right; right. exists (fst a), ra. split; [exact Hra|]. lia. }
    destruct (AR a ar Ha) as (A1 & A2 & A3). split; [|split].
    + eapply rrw_cells_agree; [exact A1|]. eapply agree_on_sub; [exact AGA| lia| cbn; lia].
    + intros k0 Hk0. eapply rrw_cells_agree; [apply A2; exact Hk0|]. unfold meta_cells. cbn [cells_size csize Nat.add length].
      unfold AREA_HDR, META_SIZE, NSLOTS in *. eapply agree_on_sub; [exact AGA| lia| lia].
    + eapply rrw_cells_agree; [exact A3|]. eapply agree_on_sub; [exact AGA| lia| cbn; lia].
  - intros b gh Hb. cbn [s_groups drop_region set_shadow set_regions] in Hb.
    eapply (rgroup_rep_extP st st' _ PT Hconc); [exact Hb|].
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & SbA & RB0 & RBC).
    assert (NE : fst b <> rid) by (destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P10); exact (proj1 (P10 b gh Hb))).
    pose proof (OTHER _ _ Hrb NE). pose proof (lr_lo_ge r). pose proof (lr_lo_group rb Kb). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    destruct (GR b gh Hb) as (w8 & R & Hw8). exists w8. split; [|exact Hw8].
    eapply rrw_cells_agree; [exact R|]. intros a0 Ha0. cbn in Ha0. apply AG; [lia| lia|].
    right; right; right; right. exists (fst b), rb. split; [exact Hrb|]. lia.
  - intros q rq Hq Hk. destruct (rdr_lookup_inv q rq Hq) as [NE H].
    eapply rshadow_rep_ext; [apply rdr_shadow; exact NE|].
    destruct (WR q rq H) as (Bq & _ & _ & BCq & _). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in BCq; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    pose proof (OTHER _ _ H NE). pose proof (lr_lo_ge r). pose proof (lr_lo_group rq Hk).
    assert (AGR : agree_on m m' (r_base rq) (round_up_pg (r_len rq))).
    { intros a0 Ha0. apply AG; [lia| lia|]. right; right; right; right. exists q, rq. split; [exact H|]. lia. }
    destruct (SH q rq H Hk) as [HWr HB]. split.
    + eapply rwr_at_agree; eauto.
    + intros o v Ho Hc. destruct (HB o v Ho Hc) as [Bt Hv]. split; [|exact Hv].
      eapply rbytes_at_agree; [exact Bt|]. cbn. eapply agree_on_sub; [exact AGR| lia| lia].
Qed.

Lemma rticks_ok_drop_region : ticks_ok st -> ticks_ok st'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros [T1 T2]. split.
  - intros q sh u hl ch Hq Hu Hin. unfold st', drop_region in Hq. cbn [s_shadow set_shadow set_regions] in Hq.
    destruct (N.eq_dec q rid) as [->|NE]; [rewrite lookup_delete_eq in Hq; discriminate|].
    rewrite lookup_delete_ne in Hq by congruence. exact (T1 q sh u hl ch Hq Hu Hin).
  - intros q sh pg t Hq Hp. unfold st', drop_region in Hq. cbn [s_shadow set_shadow set_regions] in Hq.
    destruct (N.eq_dec q rid) as [->|NE]; [rewrite lookup_delete_eq in Hq; discriminate|].
    rewrite lookup_delete_ne in Hq by congruence. exact (T2 q sh pg t Hq Hp).
Qed.
End DROPREGION.

Lemma rmrep_put_group_new : forall st m b g ai r (w8 : byte),
  rmrep st m -> (s_groups st) !! b = None ->
  (s_regions st) !! (fst b) = Some r -> r_kind r = RKGroup -> 0 <= snd b -> snd b + 16 <= round_up_pg (r_len r) -> snd b mod 16 = 0 ->
  rw_cells psegs m (conc st b) [C8 (pw st (Some g)); C1 w8] -> Z.land (bv_unsigned w8) 31 = Z.land ai 31 ->
  rmrep (put_group b (Some g) ai st) m.
Proof. ltac2:(KReplay.run1z (kr_t_RMallocKit_A2 ()) [] "#$ilp%1p%2p%3p'2g0000p,4CE__O1g001X!s4-2i6g01^cS10g01IQS11g00M=S12Q!s%1g00MbS13O1O1O1S14O1S15!s2%6O1!t%$ERS17Q10Q11Q!sG%8O1S19O1pB1000g00?US1:g00CXS1;g00@5S1<O2S1=g00YcS1>Q1<g00D6S1?Q19g003:S1@!u&&p,4RN__f6f5O4g004ZS1Ag0055S1B!sJ&f7O2Q!s<$6[S1C!sY'7f6O3!s>%8?S1D!sq+!sT'9gS1E!sT6;MS1F!s7$2g00=4S1G!s4%!s$'g00>[S1HQ17g00d0S1I!v,$F4S1JQ1=Q1Ig00FHS1KQ1>g00[;Q!us$F\S1L!uf%[YS1MO4S1Ng00\2Q1;Q1Lg00G5S1OQ1<Q1Mg00\SO6S1PQ1IO4S1Qg00GSS1RQ1>Q1NQ!s?+Sf6g00eJS1Tf8O1O6g01HLS1UQ1IO1O3Q!tz$Q1?O1Q1J!t:$?Q1K!tC%Q1OQ1?O4S1VQ1R!s:3Wg00^fS1X!s?$<f7O3g00GlS1Yf9!t9%0IIS1ZQ1?f4O2!t;$g00_`S1[g00a;S1\f5!v>$bUS1]!sf$NGS1^g00JGS1_g00_CS1`!t0&9O3O2Q!sE$P<S1aQ!s@+:!sb$L_S1bQ15O1S1c!wS$PYS1dg00NcS1ef7!zp$2!uj$<g00L?S1f!sk,;O3Q1cO2Q1_O3g02jRS1gg02?IS1hf=g01[fS1if>f<!t'$oTS1jg02kkS1kg02mCS1lg02n[S1mf>Q1ZQ1>f;!y0$1Q1jQ1kg0306S1nf8O1g0104S1oQ1kO1O3O3O4!th'31NS1pg02LHS1qQ18f9O2Q1bg00noS1rQ!s%,!}<&!}4%sO2Q1pf;Q1s!w6%!|;2g031lS1t!tk+=O2f<f@O4f?O4!}P%!s+Mf0Q!|x,!to$AQ!|s,:f9!|E$Q!|n,!sJ'E!sJ5F!s2$2Q1G!s/%!s$'!sz1;f:!sz3:!sz3!sJ,F!s2$!sz$!s/$!sx'!{X%I!{X&=Q1IQ1QQ1Sf:Q1Tf<O1O6Q!|/BVQ1WQ!{`+!yO$Yf=!s`%!{V$8!{V&Q1[Q1\f9O1Q1]O3Q1^Q1_!z1,=!{8&Q!{3/>!zF+dQ1ef;!zt/Q!zo/?!zo/Q1gQ1hfAQ1ifBf@O2!z0%Q1lQ1mfB!x_&?!zL/Q1nf<O1Q!zB6Q1pQ!z8%=O2Q!yo'?!yo;Q1t!t1+AO2f@fDO4fC!yjY!x]+=f<!x]3=!x]3>f=!x]+!{6$Q1G!s/%!yW-!se+>!se3?!w4%!se$?!sE%G!s/%!yBB>Q1Tf@!yBU!wz$YfA!yB-<!yB1=!yB:A!yB7B!yB1?!yB<C!yB6EQ1ifFfD!yB2F!x7&C!yB3@!yBCA!yB-C!yB?!t1'EO2fDfHO4fG!yBY!xH+@!xH3BfA!xH+B!th%G!s/%!y,+!sR+C!vf%!sR$CfB!sR%!s/$!xr@BQ1TfD!xrU!wR$YfE!xr-@!xr1A!xr:E!xr7F!xr1C!xr<G!xr6IQ1ifJfH!xr2J!wg&G!xr3D!xrCE!xr-G!xr?!t1'IO2fHfLO4fK!xrY!x5+EfD!x5+F!tW%G!s/%!x_&FfGfF!s=%!s/&!xJ<FQ1TfH!xJU!w&$YfI!xJ-D!xJ1E!xJ:I!xJ7J!xJ1G!xJ<K!xJ6MQ1ifNfL!xJ2N!w?&K!xJ3H!xJCI!xJ-K!xJ?!t1'MO2fLfPO4fO!xJYFfI!zZ%GfJ!tM%!wx<IQ1TfK!wxU!w%$YfL!wx-G!wx1H!wx:L!wx7M!wx1J!wx<N!wx6PQ1ifQfO!wx2Q!vm&N!wx3K!wxCL!wx-N!wx&fI!#C>,SO!|%%Hg00?5Q1:!se$<O2O1S1ug00@SS1vfTO1g00B1S1w!|q&!vi%!v};f1Q1YfV!vr-0O2S1xO!#M`%IkQ1_g00JeS1yf!vA&A!vD-!s;$Q1bQ!#Q53Q!#Ps$!#Fv-z!vd+A!wj'e!s{-!wg%!sx&d!sB'1S1{O2g00R8!#Re'!wo$g00SYg00T9Q1w!s^+{O3g00UXO3!#?A&S1|!zg%i201rpB1120i213rid!s3$1!vF-!vLB!z@$X!vL-!t,$}!{#?f2Q1YfY!sZ-1O2S1~!tu$V8S20!sb$;f5f3O3!x,$VQ!v&,5!v&+5!z`%g00VkS21f3!u}%!sO'3!sO+!#K1$2Q21!sZ$2O2!uu%S22!}m/i222r2!ux$2i234rid!s4%3i242r1!s2$4i254rid!s4%5!vH$=g00XIS2!uk'23!~C+23Q1K!#R:+23O4S24Q!#RN-!s:%5f1g00]1S26!z<,23!z<$2!#QX$^LS28!ve$?!z1'!#3$A3O3S29!wi-xO3S2:!z+-`!sP/;O2S2<!z8,2;Q!z`%!vd$0!z9$2=!{W2!sK+!{,&!x,&[Q1\f0!#4-%S2>O1Q1^Q21!s:%!wg$0O1Q2;!zS'!zW$2?O2pB0120!wj'i262a!zb%6i271a!s1$7!#6?&!#6S;1Q1T!}}-I!vg%@O3Q!vb/!v&%2>!s+$!up2cO2Q!ud%!ua/!#5N&!u#'A!u#582gh!tt$8i291b!s1$!#P$%!#9j7S!#5{%RO2fQfUO4fTO4f!ve%uQ1vfVO1Q!#4mOY!x\+Q!~I'!~D%!~=X[!st%!~3F\!sP%~O3Q!|i1!|c%!|[%!|U%!|M/Q!|H:24Q25f1Q26!uH&27!x-2!{j=!{]%[!{]-BQ!yt5!yn%!yiO!tW&!y_4BQ!xy5!xs%!xn1!x0JZ!x0p\!x0L]!x0|Z!x0Y\!x0-C!x0hZ!x0:C!x0F!}v8W!}v&VO2fUfYO4fX!}v%!xWG\!xWp_!xWL`!xW|]!xWY_!xW-D!xWh]!xW:D!xWH!w>P`!w>La!w>|^!w>Y`!w>-E!w>h^!w>:E!w>D!|m8[!|m&ZO2fYf]O4f\!|m/!weGb!weLc!we|a!weYc!we-F!weha!we:F!weF!ubJb!ubYd!ub-G!ubhb!ub:G!ubB!zG8_!zG&^O2f]faO4f`!zG%!v1Gd!v1Yf!v1+!v-he!v-9!tTCg!tT-!vV@g01l[S2H!#TV+Q1tfb!vW&aO2f`fdO4S2IO!#p00Q2IfcO3S2J!s=$!#dL'cO2S2K!s:$E!sQ3L!s=$F!s6%2S2MQ1G!s3+NO2S2OO2S2PO2S2QO2Q2H!u_$uQ1vQ2!v@$!#GzMQ1tfd!u>&cO2fbffO4S2R!v8,!#=U6S2SQ!#9@OQ1tff!t5&eO2fdfhO4O1S2T!#4oHQ1tfg!sf&fO2fefiO4S2U!#5,RS2V!~LKQ!u{&!{BQ!uG%!~I$W!{ABS2X!{DH!tW$S2Y!{H&S2Z!~S1W!z{BS2[O2S2\O2S2]O2f=Q2HQ2SQ2]f9!s1$VQ2\f5!s1$XQ2[f1!tQ&2Zg033IS2^!tp$=f2feO3S2_g033]S2`!sN$=!sC%O1Q1N!sH$6O2g0345S2aQ2_Q20Q2!#Zh$2a!sn&3ffO3S2b!sB$bO1!v}J!#UV'5O!yj'h!y&&gO2S2cfffjO4!zy-!#Rb&!#Ul15O3S2d!#\{-2d!#Rw7d!#Rw2!w-,!#R#%=f4fgO3S2eg00nQS2fQ1=fh!v5'!xD90g034US2gQ1>!s<%g034iS2h!s7/5ES2i!$+n12jO4S2kfig035eS2l!uv&hO2Q1pfg!#b0$2S2mQ1TfkO1O7S2nO!#V'&5O2S2o!{6L!w7+2!w7+k!t?&jO2S2pfifm!w7G2O3S2q!w70q!w78q!w7=i2:3Hb'!{:$:i2;2b'!sA$;!w/>hQ!w&-Q2kfhQ2lQ2cQ1pff!vJ+rQ1Tfj!vJ%s!vJ+4O2S2tO3g02R3S2u!t2;i!t2$!s7'2h!s2-!ws$vfiQ!wU-O6!so,!u-+f0!tC&6O2S2wO3i2<1o!uU$<S2x!sE'Q2mO2S2yg037?S2z!t9$!#_m+O3S2{g037a!s90|!#_}-O3S2}g0388!s90~Q!z%-O3S30g038P!s901g038g!s902g00m`!s903Q1Ng039?!s<04!v1$!uy$!v,$O?O6!w~/2yQ2oO3S35!x<0!uk%!{K'iO2S36Q1pfh!x&&O2S37!vf/!sZ&f8O2S38O3S39!{RSn!{R+n!tF&mO2S3:flfp!{RGnO3S3;!{R/3!#_\73;!{R=!#7k$!#3i%!v'&37Q2wO3S3<!vA82pQ1pfi!v7+!v#&7O2S3=O3S3>g02\A!s_,I!s1,7!s4$If0f0!w4,lO2S3?Q1pfk!|8'3@i2=1gn10112<00021012=00i2>1e!u3$>!w{3kO2S3AQ1pfj!sm+BO2Q38f0O6S3C!uD$IQ3Bf!wv$D!s6'@f9O3S3E!u|&!sy$3:Q1pfl!so&f:O3S3FQ2u!t@0n!#5b$m!t=+G!sE$!xtQq!xt+q!s}&pO2S3HfofsO4S3I!xwEqO3S3J!xw0J!xw8J!xw;S3K!s1&=!u[&!uB%!|1=oO2S3LQ1pfn!uu$S3MO2S3NO2!#>z$3O!v#Sr!v#+r!t2&qO2fpft!{rGrO3S3P!uy0P!uy8P!{r@12:!s4$8!up53GO2S3QQ3QO3S3Rg039XS3SQ1?Q3Kfm!#GC&!u[Bp!u[+pQ3LfnfrO4S3T!uW%ZQ1?fm!#yx$!vQ%[Q1\fmO!#ls%3U!up6pO3S3VO2S3W!us-V!#z$-m!#qu$S3X!v#-V!v#,S3YO2S3ZO2S3[O2fUQ2HQ3UQ3[fT!s1$WQ3ZfS!s1$XQ3YfRfQO4!s$'!vO$:f;f1f5O7f;f0O6i2?2H1pB212?i2@2H0!sL$@f0O!s<%@i2A1H!s;$A!s;%012An2002!~O%010101!#:`8!#3m$\!ywSm!wB+mQ3?fkfoO4S3]!ysEmO3S3^!ys0^!ys8^!#6gB!#<W$Q2wO1f0g010T!#6t+=O2O1S3_!v>$A!s+$!zK%:f5f0f3O7!#5N$!#rU$0Q2eO1Q!#>l<5!#>l0vfhQ!#?f,!#>[:2oO3!#>L%3`f3!s{5!sg&6S3ag03:2S3bQ1=Q2{Q2|Q2}Q2~Q30Q31Q32Q33Q1NQ!#=%'jO1fhf5!tU$HQ1=fhf5O3S3cg03:TS3dQ1=fif6f0!$$\%=f6fi!#AN$lg02ROf2f0!{0%ei2B3Heq!vE$B!yT%Q20Q3cO1eOA!#>203aQ2tO3f7f6f5f0O3!v{%i2C2NE!sb$Cf0O1i2D1si2E1nn200112D01021112>1112E!s\$D!wY%!#3+$!s+$;!{o'Q2HQ2JQ2QfV!s1$KQ2PfR!s1$LQ2OfN!s1$MQ2N!#DX&H!x'0>!w-,1Q!#ND'Q!#M'%>!#M'%3fQ2!#A?$>!s>%O!#L~-Q2aQ3f!v$$f!#Ly->!#Ly%3g!sB$gO1g03;0S3hQ2Ufhf4f3!#v1'>!#K0%3iQ2fQ1>fh!t:'!t{90Q2nO6!yQ$Q3hQ1tfjQ36fhflO4fkf1f6O4!#6Z,;!sq>hQ2sO6!wt$!{A3!sL-i!t?&xf0Q2yQ2zQ1>!z@H!#DC/!#D0037Q39Q3hQ3]fnfmf9!$3|&f0Q3<Q3>Q3CQ3DQ3Ef0Q!#>I'!#;l$3hQ3Tfqfpf0!#5e%!#<403O!sI$IfrfqQ2lQ3HQ1pfo!#>u'j!v>08Q3RQ3SQ19!s%$A!$2?%rQ1iQ3IfqO!$2@/Q3Ig03<US3kQ3jO1!$2D00O!$2DA0O!$2D$g03=oS3l!sj%3O2i2F2w!{G%FflQ2H!tU&q!tU$T!#@3$m!tX1TQ3L!tN1l!tN/S3n!tQ7l!tQ&S3oQ3MO3fPfOO4!uo,qQ!t66kQ3N!uc&!s|03oQ3l!sB%3O2e!#:<8!#:6$!s@$!#:0,!#3K$!#:'80!#:'/3\!{N&lQ3AfjfnO4fmflf8!$:H+!#85'Q!#7wL3i!#7w4>!#7w/sO6Q!#7='>!#7=8pQ3b!{vK!#781>!#78&qQ3dQ1>!#73/>!#73$Q3e!#6r3q!#6r6p!#6r$Q!#6r0!#6l+!#6b'0!#6bFQ2MefI!#?[+i2G2WG!sB$Gi2H2WA!s2$Hf1f0O2n2111!w~&2!s/&!t~%i2I2DJ!s2$I!sREJ2WR!s2$J!sREK2RS!s2$K!sR'0!sR62!sR$L3H!|j&Li2M1!t2%Mi2N2B!u>%Ni2O3B16!s3$Oi2P2B!t7%Pi2Q2Hk!s2$Qi2R2Hr!s2$Ri2S2Hb!s2$Si2T2S!#B;$Ti2U2G!t/%U!tg+0!t^$1!u;5V2A!sR%V!sREW2GL!s2$W!sREX2CX!s2$X!sREY2WF!s2$Y!sRC!s+$!sR%0i2Z2ai!s2$Z!s+$=!s+$9i2[1m!s1$[i2\2st!s2$\i2]<CEIL_RANGE_!}Z%]o").
Qed.

Lemma rmrep_set_mmap_counter : forall st m v,
  rmrep st m -> 0 <= v < 2^32 ->
  rmrep (upd_ctx (set_mmap_counter v) st) (write_to_mem m (wa (RCTX + 12)) (le4 (wz v))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m v MR Hv. pose proof MR as (_ & (X1 & X2 & X3 & X4 & X5 & X6) & _).
  pose proof (length_le4 (wz v)) as L4.
  pose proof (munch_write [(RCTX + 12, RCTX + 16)] m m (RCTX + 12) (le4 (wz v)) (munch_refl _ m)
                ltac:(unfold RCTX; lia) ltac:(rewrite L4; unfold RCTX; lia) ltac:(rewrite L4; cbn [inside]; lia)) as MU.
  pose proof (wmono_write psegs m m (wa (RCTX + 12)) (le4 (wz v)) (wmono_refl psegs m)) as WM.
  eapply (rmrep_ctx_frameW st (upd_ctx (set_mmap_counter v) st) m _ _ MR MU WM); try reflexivity.
  - intros lo hi [E|[]]; inversion E; subst. unfold RCTX. lia.
  - left.
    pose proof (rw_cells_write psegs m RCTX (rctx_head_cells st) 12 (C4 (wz (c_mmap_counter (ctx st)))) (C4 (wz v)) X1 eq_refl eq_refl I) as W.
    replace (RCTX + Z.of_nat 12) with (RCTX + 12) in W by reflexivity.
    unfold rctx_head_cells, ctx in *. cbn [s_ctx upd_ctx set_mmap_counter c_secret c_init_done c_mmap_counter c_free_meta_head c_avail_meta
      c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head c_meta_area_tail c_avail_meta_areas].
    cbn [cell_upd csize Nat.eqb Nat.sub cbytes] in W. exact W.
  - right. split; [| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
    unfold actives, active, ctx. cbn [s_ctx upd_ctx set_mmap_counter c_active]. reflexivity.
  - right. split; [| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
    unfold usages, usage, ctx. cbn [s_ctx upd_ctx set_mmap_counter c_usage]. reflexivity.
  - right. split; [| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
    unfold unmap_seqs, unmap_seq, ctx. cbn [s_ctx upd_ctx set_mmap_counter c_unmap_seq]. reflexivity.
  - right. split; [| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
    unfold bouncess, bounces, ctx. cbn [s_ctx upd_ctx set_mmap_counter c_bounces]. reflexivity.
  - right. split; [| intros lo hi [E|[]]; inversion E; subst; unfold RCTX; lia].
    unfold ctx_tail_cells, brk_word, ctx. cbn [s_ctx upd_ctx set_mmap_counter c_seq c_brk]. reflexivity.
Qed.
End WithCeiling0.
