(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/MallocU/RMallocKit_A2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_gzio_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import F_malloc_free MallocTree MallocKit_A MallocKit_AB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Export MallocKit_A2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require KStepLite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMallocTree RMallocKit_B RMallocKit_B2 RMallocKit_B3 RMallocKit_A RMalloc_fp.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RMallocKit_A2 () := KReplay.lz_vm "#$MCC99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit6Malloc7CeilWinAceil_window_holds!t+o;!t+-!s~`7!s~%U:R!s/%Rep5rmrepI47Corelib4Init5Logic3and00!t?s;rregions_wf!t&s9!uC$_ctx!t$s=!t$%globals!v2u!t+$area!t&t<!u0&roup!t'{shadow!y[82eq00!s@29Datatypes4list!sF?prod!sF/7Numbers7BinNums1Z!z`b4Spec!|~&:s_reserved!vGuef!t'+!uE>N00I!uEk6!|w%!v}>6opt!sH$C35stdpp4base6lookupI!s:'gma!s'%00C4!s:%7n!u-%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!x%l9s_!#3]%K!ucC1C56Stdlib6ZArith6BinInt1Z2ltK!z$?1!t}l6r_base!tX<6modulo!t\@2!sD=8positive!sKI3!v0>e!ujl5r_len!t9<3add!t:l;round_up_pg!s{`3Lib7Ceiling=!t%$_c!s4%!#4b<bool!#4Dm;ranges_freeK!tCA1C!#=^7not!#7B8or!tvb!}4'!#5>'5lr_lo!#4qk4area!vjn4aptr!#4Z'decidable;prod_!#4x%!#592Z!#59;>!s]$!#5<3!#5Z,Z!sD-!u:k7s!#>g$!#<]9x00C!y<;3fst!sC=snd!x#l5rki!#Dlc!#601kindK!tor3!zimghdr!ugn8s!#C:&4!#60%5Lists4List2InK!#Aj@1!~6g:!s,%Tree>!#44,_In!#54llive_!t'%!u`79in_or_app!zw,!sE%7ListDef3ma!#?-lA!#?+$_!td,!~4'8fin_maps;map_to_list!#@g/9gmap_foldK!#6l:!#7G88eq_ind_r!#=CF1!xg=list!#>0-!sF81!tk9eq!s@;or02!#8sp>!#=4,_geC:!t'^!#H:&=!#H:%Kit_A2<With!#=M%0!#Mt&gree!#INr6RMLOCK!z>l:s_next_rid!{t+9micromega;ZifyClasses7rew_iff!#B/;4of_N!skB5mkrel!zS87iff_sym!t-34Znat3N2Z7inj!tO7!sG+9is_nonneg!tT69SatDivModCZ_mod!sP&!sW'!uK;>pow_pos!sNC3p!#QF94True00!s_<:pow!t'&!#Ch;:comparison!sp>7!sL%eI!us5:ZM!wT,!s\$!yJ$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#F}<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#7+=!v>$!t8J5!t8E3!#ROC2!skE7!#Px=N02!xz<8B!v|&!sH6!{K-CZ!sT$Checker_sound!sXA=!sX0!sR6!{_&4find!}9=div_mo!sG=3mul!sC=div!sC<=mod_pos_boundK!#31F2K!#4?<1!#Q\c9LiaTuning9zify_doneK!w&@!#4%/2!zOD5Psatz06!sOK!{i=3nat!sEC1!u2N1!#65?3!#3ME6!#@of;!#?h+B8agree_on!#?Wr5RLIBC!s|s8RGOT_SSP!t#s:RSSP_GUARD!#Tslconc!twtrarea_concI!#UX%9bitvector;definitions2bv!#OLa3Lib3Mem2wa!u<s;!u<%lr_loC;!#G}~g09NEWREGION@rnr_old_disjoint!#3%J4!#:8=3Pol!#KY-!#d053!~V@!#<QI!#?pF3!wnugroup_!{0d!#Mr3;!xj$!#V9$!xp~!xp28rnr!uC$!#;%73and01!t\~!t\2>rnr_!#y\,!#Pn~ng0>!#yl'_extP!#\@lmctx!#\@m3ctx!v&~!v&&area_rep!v&set!#g/n7s_metas!v-~!v-$?!~G&!v/'!{k~!{k7!#vd$_inv!#4pt!#~3$_rep!#;Tg5wr_at!sqd5Image5usegs!z<l7cellva!#r4n9cell_rea!#uKl:get!$&i%K!upt1!xSh8bytes!xVc!#;;32b8C4ELinuxProcessSemantics?!s<2>Riscv!sE+5wviewI!scJ<Mem!yv$Type7Segment00!tJZ<find_s!sl%C!#EK?;bv_unsignedC!t{W<seg_wri!#t9$!t~Y?!ty&_byte_at!tWX9seg!sg$s!#c?<to_N!#TD<sub!tHX8!tH$ase!#cu76!#kJ$!#aj75False!#vV3!sC%9!sC$!sb$!}'k6!}{%00!#8|~!#8|0:rnr!#3B%!#4>k8s!sx'!#p4%!#]#%;from_!s2%!#z+;2i!#5ol7!vn&!#3{f<!vk/A!#7k'!u`&!y997f_equa!#\X<6of_na!#}1<6lengthI!#Y$?!tJ4Peano2lt!#7`g3mrd!#wF7nth_error!#n%A;!#nn%_rev!#u\8!sC%fl!soB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#p/Dap!#@o`6Common8PropExec7seg_ro!#pg85Nat2Z6inj_lt!sH>!#pj,!#d';add_0_r!sl>8inj_suc!#YDs?!#DL,_ext".
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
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

Lemma rbytes_at_agree m m' A bs : bytes_at usegs m A bs -> agree_on m m' A (Z.of_nat (length bs)) -> bytes_at usegs m' A bs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros (H0 & H1 & HB) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  unfold mrd. rewrite (AG (A + Z.of_nat i)) by lia. apply HB. exact Hi.
Qed.

Lemma rwr_at_agree m m' A n : wr_at usegs m A n -> agree_on m m' A n -> wr_at usegs m' A n.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros (H0 & H1 & HW) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  unfold wview. rewrite (AG (A + i)) by lia. apply HW. exact Hi.
Qed.

Lemma rrw_cells_agree m m' A cs : rw_cells usegs m A cs -> agree_on m m' A (Z.of_nat (cells_size cs)) -> rw_cells usegs m' A cs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros [[Hwf HB] HW] AG. split; [split; [exact Hwf|]|].
  - eapply rbytes_at_agree; [exact HB|]. rewrite cells_bytes_length by assumption. exact AG.
  - eapply rwr_at_agree; eauto.
Qed.

Lemma ru64arr_agree m m' A ws : u64arr usegs m A ws -> agree_on m m' A (8 * Z.of_nat (length ws)) -> u64arr usegs m' A ws.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros [HB HW] AG. split.
  - eapply rbytes_at_agree; [exact HB|]. rewrite u64s_length. replace (Z.of_nat (8 * length ws)) with (8 * Z.of_nat (length ws)) by lia. exact AG.
  - eapply rwr_at_agree; [exact HW|]. exact AG.
Qed.

Lemma ru8arr_agree m m' A bs : u8arr usegs m A bs -> agree_on m m' A (Z.of_nat (length bs)) -> u8arr usegs m' A bs.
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
Proof. ltac2:(KReplay.run1z (kr_t_RMallocKit_A2 ()) [] "#'j\p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000p,4CE__O1g001N!s4+p,2MRg002fS1!sJ'p,4RN__p,2stp,1mO4g004<S11g004WS12!sO+2stO2S13Q!sB$63S14!sd43S15!sF%7MS16!sF+1mO2S17!sA%8kS18!sa79!sF%:GS1:!s?,2S1;g00;dS1<!s<0=O2S1>O2S1?O2S1@O2S1AQ!uQ53st'p,2m'O4S1Bf0Q13Q1AQ11Q15Q1@Q!s:%!s1%1Q17Q1?!s:&!s1%1Q19Q1>!s:&!s1%1Q1;Q1=!s:&;Q1=fAQ!v:'=AS1Cg00=[S1Dg00>;S1Eg00>[S1FQ1FO2S1GO1S1Hg00?9S1I!v|%1g00@MS1JO3S1K!sr%AjS1Lg00BHS1MQ!s}$CZS1NQ1M!sV$D<S1OQ1LQ1Mg00DPS1PQ!sW$DdS1Qg00E=S1RQ1MO4S1Sg00E[S1T!sW$QQ!s?+Uf1g00F4S1V!tY&O6g00GGS1WQ1Mf0O2S1XO3S1Y!te%GiS1Zg00HES1[g00HcS1\f1O1O2S1]!v>$CQ1Fg00J3S1^Q!sC%g00JSS1_g00K1S1`Q!s%Cg00KVS1aO1O1S1bO1S1cO1S1dO1S1eO1S1f!sA%gO1!s$%S1hO1S1iO2Q1[O3S1j!u#%L;S1kQ!tz$LWS1l!tz%!tw$kg00MfS1m!tt,NCS1nQ!sL&1S1oO2g00OXS1p!|]+O2S1q!wX%PoS1rg00QOS1sQ1J!so&Q1oO3g00RdS1tO3O2!s$%pB1000i201rpB1120i213rid!s3$1S1u!td$LQ1M!s+'CQ!x_&Q!xZ'Q1SQ1Uf3Q!ww-Q!wr%2O2O3S1v!s]>2!s]6!uF$w!t~$SDS1x!se$Lf5f3O3!v2$S]S1yQ1kQ!vG%5O1Q!vB%5!vB%zO2S1{g00T7S1|f3!v~%!sU'3!sU+3O!y=&}Q1|!sc$!v2+!s+/i222r2!v2$2i234rid!s4%3i242r1!s2$4i254rid!s4%5S1~!vZ$E!ud$FO2S20g00UKS2!zO%NQ2!w^$OQ20Q21Q1Pg00V[S22g00Wi!{}'Fg00XGS23O4S24g00X`!|@-FQ23g00YAO6S25Q21O4S26Q1TQ22Q24Q!s:+7!|d$Y_S28!w4021!|_$29!w4$[0S2:!wb$M!|F'!w|8g00[JS2;!uR%f3O!xk2XO3S2<!{8%!{O%[gS2=!sU,S2>O2S2?!sI'mQ2>Q!|8%!w_$0!x6$2@!{}&CQ1FQ1^!sK,[O3!s?$x!{[%\DS2Ag00]US2Bf0!y:$^eS2CO3S2DO1S2E!t5$|f0O1!xt&0O1Q2>!{o'!{u'0120!{},62a!{~%6i271a!s1$7S2FQ!x:$`6S2G!x:'G!x:,GQ1P!wF-GO4S2H!wZ1!s:$I!wZ$aFS2J!wZ1G!wZ%KO3Q!wU/!vp%2D!s+$!vY2_Q1dO1S2LO2Q!vU%!vR-!s<$1[!~U/!u^182gh!uS$8i291b!s1$9S2MO2S2NO2S2OO2S2P!#9Y%KQ2P!tL$uQ2O!s:&!s1%1Q1~Q2N!s:&!s1%1Q2FQ2M!s:%!s1&F!{>%bXS2QQ1Gg00boS2!{6$1Ff1f0O4Q1JO3S2Sg00cO!#5?%g00dmS2T!vL&p,1xp,1Lf2f1p,2RFg00fBQ1GQ!#:d-f`!};'!uE$UQ1GQ2Ug00g<Q!zQ&Mf0O3O1i2:2kr!v:$:g00hW!{Y+g00i4!#:G0!{W-5O4S2VQ!u6+2f!}%$Wg00iKS2XQ!u[$Q2W!tf,O3!s;,2V!}2$ieS2YQ1HQ1JQ1H!sE'!sz'3f2O4f0O3i2;1l!tr$;f0!sw,f@O6O3O5!s}-!vE'O3eO8i2<2HI!s^$<i2=1n!s1$=!s+$9!t2%Q2SQ!#6T&!vy'O2S2Zf2!#6<&!uQ$2p,1x!#6#/!so$1129f0!zH$!#;~-h!#;T&O1S2[!sE4!#<]>jCS2\Q!#<`%2]O1S2^O1S2_O1S2`!s~,!t-,aO1S2bQ2X!{e$!v],Q2[Q2bO4S2cQ2c!wC,cg00jhS2d!sS0!trLQ2\Q2\!s2$!ts&e!td5!s$/!t%R!ui$f!sy@4S2gQ!u6>2a!sQ'S2hQ1iO4S2iQ!ugY2\Q2_!ss'jO1S2k!tb7S2l!u^R^!sm7!sw/mO4S2ng00kHS2oQ1GO1S2pO3S2qO3S2rO3S2s!|T$khS2t!xJ%O2O3O3!{9&2ZQ2[!#>C'!x}%!{/+f1Q!v;$g00lBS2u!yT'cQ2i!yC,iQ2sO3Q!sE,g!sE3rO3!z:-i!sE3qO3Q!tk&i!tk%!to2h!to,!wr$2S2v!tr+2Q2lQ2mQ!tm0n!t/,n!tm6!sE1r!sE0i!sE3q!u40n!sE3p!u4,n!u4,!u60l!u6,lQ2mO2S2w!u6'g00l\!#L}'3len!sS$!s1%Q1n!s:&1!sP$n9!#Mt'p,2m'p,2M!zk%!#GJ%oeS2xf0O2Q1Zf0!t@$x!z3$bO1S2y!#;+%,2AGf1!u+$F!t10!#;d$p,1L!s=/3S2zeS2{Q2z!sZ$Lg011<S2|!#6G&!s^%Lp,3ridQ!s>,3S2}eS2~Q2}g012PS30Q2}!t3%g0137S31!s[%O1Q31!s`-1S32O3S33g013US3!#9[$F!t6%!sS%!sl$O!#HT$Lg014:!#=r%31f1!sI$f0O1O3!sZ%f1f0O3g014W!s1$2O3i2>1ypB012>i2?1x!s1$?!u;&!tg-!vE%!s7,O2!tw,Q32!sF'2O2O<f0O4S35Q!u/$58S36!uK17!#D#$!sT$S38Q36!t5+!s?&!t5-S39g015[S3:p,1x!{`%3;!sP%!yV%S3<!s_&!sC%=!s4'^!sX->O2S3?!#I/-S3@g016L!#4>&!#7L$3A!s6$fO1S3BO2S3CQ1Z!tc$AO2S3D!tq'B!yu$Q1[g0174Q3A!s9$S3E!#;A&S3F!s/'G!s['!si$Hg017QS3Ig017m!s`%f1O3pB0000i2@2Ha!wM$@S3JQ3HQ3I!sf'E!#<F/@S3K!{$$g018QS3Lg0197!t7'O2Q3DeO1S3MQ3!#;-$og019XS3NO1Q1DQ3NO1g01:DS3OQ1Ff!w4$Pg01:bS3Q!yo$g01;@S3Rg01;dS3S!s;'<OS3Tg01<nS3UQ3Ug01=NS3Vg01=nS3WQ!sQ&Q3TQ!sG$Q!sB$>RS3X!sB:?6S3Y!{z%?aS3Z!#:K3\Q!#<C/!#8o'j!#8i;3[O2S3\g01@DS3]g01@kS3^!t$$aO2S3_O4g01ANS3`O7Q!ti9Q!td$Q3_g01AnS3ag01BUS3b!s<$\Q!tx%2yO2O3O4Q3`O7O7S3cg01C8S3dQ3UO1Q!v19!tAB!uz%!u;$eQ3]Q3_!t/&S3f!t|CQ!tw$CZ!so,3AO2g01D=S3g!{G&hO3S3i!u+-jO8g01D[!t%,VO2S3kg01E=f0f!~G%rQ1t!#5F%rg01Eof0!#D5$tO3dg01F[!u/%f1O3O4S3li2A4__ffpB212Ai2B8__varmap!s8$Bi2C5__wit!s5$Ci2D4__x1!{l$DQ!#8%&Q3[!#7|/3[Q!#7t&S3m!#P_'!{-%nQ1Zf1!|A$O2S3o!|F-Df0f;f:O2S3pi2E7__arith!tJ$Ei2F6__sat2!s6$Fi2G!s6%1!s6$G!s<'H!s<%3!s6$Hi2I5cstr0!s5$Ii2J4cstr!s4$Ji2K8heq_rid!sF%Ki2L7!s8&!s7$Li2M5heq_L!s5$MQ3oeQ!#9b%~Q2}Q35Q33Q37Q!#6,039Q3;Q3@g01G:S3q!#5F,r!#R^$!v[$i!#OF$1S3s!#:{'xQ1mg01G[S3tQ1ig01H8S3u!sh+O2Q3>O2O3!#4s&vg01HUS3w!sI&Q2tQ3Lg01I<O2S3x!#5}%1iO2eS3yO3S3zQ11Q3?Q1ZQ3!#TK$O2S3{g01IbS3|g01J>S3}!u+-~eS40Q3~Q!#ER%FQ2dQ3Ng01KSS41g01L?S42!#3,$LhS43!s1%MQS44Q!s%-g01N0S4!#[9$46O1S47O1S48O1S49O2S4:Q!sn$Q!si$Q47O2S4;!s4'5O2S4<O3O3g01NOS4=O2!tY%Q41!s_18O2S4>!s:'!sh+4Q!tK$2S4?O3O3Q!sh%oQ3NO1O3O3S4@!#7&,O;S4A!}[$OQ1Ff2O2S4Bf1!s5&3O2S4CO4S4DQ!#7?%Q3R!~]9cQ!#3y'R!#6h9OYS4E!#4=U!#5H$!#6=$!#;v%2S4!s9'!#NL&2S4GO3S4HQ3]!#5s&lO2S4I!#3n%!t4G4I!sa'mO2O3Q3]Q4F!#4V+4J!u\B!t2BeQ3a!sw,S4K!su+!v7X_!su0!sSA!v6&!#7p&O7O8S4LO8S4MO8Q3kQ3l!#5|$!#5p$!#5g$!#5_$i2N4__x!#Z?$Ni2O4__x3!s4$OQ!|?+3m!#TW'f2!yQ%N!#HL'2wf2!~:$!}c$!sD%O!sV$Zf3f4!#Ty'4f!{h$Pf3!#Tz+S4Q!s/'R!#6L-!s+$N!s+$Of0p,1Lp,1xf;f:f=p,2X0O6S4S!#6\$!t9&:!#C?$!#J9$f:!~v$4Tei2P2H!#6f$Pi2Q2H!#6,$Qi2R1H!s1$Ri2S!#6w$4!s6$!s}%I!#6f$!#6Z$!#6O$!#6F%!t=%1!t=01!t=%UeO!vZ%@!s+$7g01P=S4V!#Jv'Q2xQ2yO4eQ!#Jz+1QVS4W!#9|/4W!#@522\Q1!#UB/S4X!#K;1!#8%LQ3CQ3GQ3JQ3KQ!#CQ,Q!#CL-Q3P!~wD!#?g\!uT4!s%3!#U@'S4Y!#Ba14ZO2S4[!{Z0!|\G!~e&[!tR&!v_$!#B=,4\!~_,j!|FC!x-+Q4Z!x%1ZQ!w`'S4]Q!#>c0Q3!#@'$E!s+$F!s+$G!s2-H!z9B!#=YQQ3rQ3vQ3zQ3{Q!#;J1!#8y+Q!#8PD!v9-!#3YD!#3Q$!#3I24]Q!~A=Q!~&+4Te!s0$P!s+$Q!s+$R!s+$!}MC!}34Q!}-/4WQ4X!}-2RlS4^!x'1^!zX$cO1S4_!|m~!|m~!|mF!s;,!#cZ5!|t,`O2S4a!|t[a!|t'_O2S4b!|w0c!|wY`!wr1`Q!wj'S4d!|w~!|w~!|w5!#BIB!#?3W!#An/hO2S4e!#AnNe!yl'iO2S4f!#Aq3!~z,LO8S4g!#3#Yd!#?J%4N!#bw'2v!#?A%!#>e&!#>bI>!#>b%!xr%!#3[|^Q4_!#3[1TES4h!zg1hQ!#3S~!#3S~!#3S91`Q!#='4!y3$j!#35ZjQ!#3&1k!#3&Xi!wA1i!#3&,l!#3&~!#3&~!#3&2k!#<{dl!#<{~!#<{Dh!|F&22Q!$,s4!s:$26Q27f1Q!$+l-29O3!|y/U`S4m!sE$!#K;$nf0O2S4o!xm,n!#Uw%O2g01Vn!$<}-f4f3f\f2O6Q!$,XGQ!$,S'5!$,S64p!sd'FQ!tc'5O2!$+%-=!sf,S4qO2O3S4r!#\P'Q4qO2S4s!s7'mQ4q!$,R$!$,k3!s?'!$,k&2E!sE$!#Xy$!t;$O2S4t!sZ0!tS&!s^-k!tj/!t1$!$7E/4u!|F'v!s/%O!$'M,!vQS6!vQ8w!vQ56!vQ96O3S4x!vQ%y!vQ-xO2S4z!vQ-x!vQ;x!uq-!uH5!u:%g01XIQ3gQ1c!#5%${O1S4|!zr$g01XlS4}!$7$$p,1mQ!s3'O3S4~f0!v+M8!v+750!v+58!v+98O3S51!v+$52!v+,51O2S53!v+,51!v+:51!v+:!u7J9!u73wO3S54!u759!u7+1!u7/9O3S55!u7%6!u7-5O2S57!u7-5!tv&o!u735!{h1!#bu$2AQ2B!t8%CO3S58O1!sC$!$B1$jQ1q!u`,!ud%CQ!xM&Q4}f7!xH/7!xH&59f0!v1G;O!$?563O2S5:O3S5;!v;5<!v;+4!v;/<O3S5<!v;%=!v;-<O2S5>!v;-<!uz&nQ1lf4!zp$5?!vG3<!vG=4!vG+@!vG&!#3H&4!~`$5A!sq0!tv&!su+S5B!#3K+4O1Q!tK%!#3K/5C!w83!u{3=!u{+5!u{/=O3S5D!u{%E!u{-DO2S5F!u{-D!t_&z!uo3D!uo=5!uo+G!uo2!#e4$5H!uo35!uo1!#v:${!uc3J!ys>;!ys/;!ys'K!ys&!v-,?!v-+7!v-/?O3!v'%L!v',!sC+@O3S5MO2S5N!v8-M!y5/8!y5%O!vD3M!vD=8!vD+P!vD28!ue%Q!vD38!vD1R!y5,8O1Q!tK%!vP1S!y34!uP1AO3S5TO2S5U!uP-T!uP/9!uP%V!uP3T!uP=9!uP+W!uP29!te%X!uP39!uP1Y!uP,9O1Q!tK%!uP1Z!xx<?!xx/?!xx'[f0!us3CO3!v3,m!s>,DO3S5\!uz/<!uz%]!uz3\!uz=<!uz&!uw2<!u4%^!uw3<!#>z8<O1Q!tE%!ut1_!xD5!u7-EO3S5`!u7/=!u7%a!u73`!u7==!u79=!tO%b!u73=!u79=O1Q!tE%!u71c!x':C!x'/C!x''d!x'&!uZ-GO3S5e!uZ/!xY%!uW1!sU+HO3S5f!ud=@!ud9@!t|%g!ud3@!ud9!s=$!t[$@!w7%h!up5i!x#0!tw4IO3S5j!tw=A!tw9A!t'%k!tw3A!tw9A!tw+A!tw%l!tw5m!wg8G!wg/G!wg'n!#6f'!uB/KO3S5o!uB=D!uB9D!tN%p!uB3D!uB9D!uB+D!uB%q!uB5r!w9-!tO-E!tO9E!s[%s!tO3E!tO9E!tO+E!zA'!tL1t!vf6K!vf/K!vf'uf0!to0G!to9H!s~%v!to3H!to9H!to+H!to9w!v;+!t0'I!s?%x!t03I!t09I!t0+I!t09y!uw4O!uw/O!uw'zf0!tS,K!sb%{!tS3L!tS9L!tS+L!tS9|O2!sq3M!sq9M!sq+M!sq7!uA2S!uA/!s3$O3!{w/1\fO!t69P!t6+P!t67g01Z4!s6&!#@M$YfXfQp+01BfWfMO8!sq$|fQO!$Wk&Q!#@d-Y!$U7$g01[PS5}!#Gt+ZO3fRfNO!$C2,1|fRO!$^T/R!tk+R!tk%!$OM',2AGfX!#Z;J:!t_,`O3Q1ifLO3S5~Q!$=K,!sI,aO3S60!vK$!#zc'61Q3:Q1\fY!ve&S62!sa'!s;$O2!ss01\f[!sP&!$`L0S63!#a+:p-0!wu$!s%4!$+p8!$-4'9O1S64O1S65O1S66O2S67!sR064O2S68Q!$/%&]KS69!s1%^4!s-&U!$&f&6:Q4:O3!sg'>Q4<O3S6;!$H%%!$-R=4Q66O1S6<O2S6=!tP15O2S6!$-n':!$-w,!sh/!u2$?!t@$O3S6@!tB0!$/+,6A!#_4+A!s`$!s+-!$-|$!t?$Bf7g01_3S6CQ1FO1O4f2!sL07O2S6Df3Q!sG+O4f1!su6!th$Ef7!sO,f7!sA&!v{$FO4O4S6G!#e{C!$/RKcO2S6H!$/`+2e!we%IO3S6JQ3]!$/h&]O2S6K!$,l&6L!$-ce6H!su+M!sua!uH-2\!$Lz$6NO2S6OQ!#m~&6!$1Y&S6P!u2d]Q6O!su+Q!sua!u+'!$[8+6RO2S6Sg01_QS6T!uU&6HQ6OO3S6U!tH+V!tHD!#ksU6S!$Bm06W!#kEL6S!w6$!#kE+6X!tqYg01`8S6Y!sB7f9O6!u9BK!#tV+!$Z/L!s%A!$,48!s%L6!#9R$!s$6S6Z!sA;!s$MS6[O2S6\!w{+]!#vM,!#ln:K!#p%/S6^O8S6_O8!s$,!#m&Li2T4__x4!s4$Ti2U4__x5!s4$Ui2V4__x6!s4$Vi2W4__x7!s4$Wi2X4__p!$G5$X!#:;;1k!$7`$6O2S6`f2O2S6a!$87%5O2S6b!sI&7Q1iO2!#cx$kQ1[f8O2S6c!#@3$f7Q1mf8f9O2S6dO3S6eQ11Q1kf8!sl%fQ1Zf5!sK$!#<n%gO!t:$hQ11f=!sP$Q6[O!$9\+!t,$iQ11Q6cQ1Zf8!$Hd%!#<|0j!#yl1!s+;!#pP1!s+$T!s+$U!s+$V!s+$W!s+$X!#P;%!{F~Q!#wJ$!z_g!#Ez16k!#BQ%_O!#fP/gO3Q1\f_O1!#]`'g!#D\0p,1xfdf>fCfOfSfWfcp+01T!#}?$@!#sw$!s+$!#vu$!#w%-Si2Y!$<O$5!s6$Yi2Z!s6%!#}w$Z!#t;A!#D6H5~Q61Q62Q!#Bb+!#wW33qQ1\f^!#GS&!$L%&!uq'1mQ3tQ1iQ3u!s9+!$K}$!#C{$!s7'S6l!$L4+Q3w!sB,Q3yO!#l0'[Q6l!zo%6l!so'3|Q3}Q1\f`!sr+meQ6mQ3q!wT,iO3!to2!sA+jO3S6n!tx06n!tt-!s3&S6o!tp1!s>$!tl3o!tl&o!tl1!t;+k!tV&S6peQ6p!#3%9!#FA4>!#D/3!#C|$S6q!#Cx'S6r!#Fy>6<O1S6s!zs%t!sG&!#Fw'!#EB/?!$g?'!s~%u!s~&!t/+!s8+!t8+!sx+!#F>%sO2S6v!sC'9!s+$:Q6>!#GO'68!#F5%!t6-w!t,'!s/8!#FN+!s$/!#FW=6Bf8Q!#FH46D!s=/S6x!#FA36Ef8!#F'%8O2S6yO4f3Q!#F2$!$#rC!$3T\!#Av$fO2S6z!$+^G!#FU$!$M8+6{!#;rD!swAzQ3]Q!#Bv'!srC!#FkD!#ExD!#D%D!#BXD!$Pw,4g!#>4-!#>6N!#>-$!#=~$!#=v$!#=n&[4__x8!s4$!$^q$!s%8!$O4&1!#=j$|f7!#=P$6`!$L:%6}!#<d$1mf5!#>=$~!#<k'6!sR&gf9O2Q6eQ6h!sx,7!zD$70!$P--7!#4M$!sI$6d!$8,-8!#=j,9!sJ&Zf9f:!#V$&f:f;O2f9O!%5?7!#=vu[f0Q1|fe!#WD'e!#;q0m!#;q$e!#;q,mO2!$9u'jfBfCfIfUf]fifofp!#;h$!x=%!$Qb&i!$PK/iO2O2ei2\2H9!sM$\i2]2H8!s2$]i2^2H7!s2$^i2_2H!#;{$_i2`2H!#<?$`i2a2H!$Qt$ai2b2H!$ay$bi2c2H!$bS$c!s+$!$2$$!$1t$Y!s+$!#<kAO3!#\{1XO!#\{,!s3$O3!$3+$!$2~%i2d3RB!zq%di2e4RBAL!s4$e!$s#$n20010!s#$12!s/&!sF$Ri2f3RB!s3%f!sSEg2NK!s2$g!sREh3Sa!tT%h!sS+1!sS;i3Sa!#G@$i!sSEj3Sa!s3%j!sSEk2C!$q>$k!sREl3Hr!sS%l!sSEm2!sR&m!sR712?000i2n1!wq%ni2o3H!u,&oi2p2!s2&p!$7N0!{F&2O2S71Q1iO4e!sM$!$7{$!#Jw$7Q22Q!%9M4!s:$2HQ2If1Q!%8~-2KO!$7l&!$7Q1_Q6NO1S7!#o#%g01`\!#b|/!$7Y8!$6y$!$6I$!%9b$!$6D1!%9Z,!#et,!s?'!#mP&4tQ4uO2S7!%9k'O!$5H:!$4h$!$48$!t@&!$430!t@:x!t@-!t57Q!$3N,!$2n$!$2>$!t2%!$291!t29!s?'!t26!sj$4!s+$6!s+$8!s+$!$0~0!sc%!$0~5!vJ01]!$0[1Q59f0Q!$/L$!$-t$5@!s+$!$-o0!sk$!$-c6!t+05AQ!$,O0!s;$E!s+$G!s+$!$+p0!sc%!$+p5!s|1HQ!$'h-Q5Kf0Q!$&n$5P!s+$!$&\0!tz%!$&P5!s|1QQ!$%<-!s9$W!s+$!$%$0!st%!$$t5!st1XQ!$#`+Q!$#;$!#qb&;!#qb%!s}'[Q5\!su&!t3%\!t3&!$#,5!t31^Q!#}w+!st-`!st0`!st&!#}j5!st1bQ!#|\&Q!#|7'[Q5e!st0f!st&h!st3f!st2gQ!#z`&!sd-j!sd&l!sd3j!sd2kQ!#yM$Q!#y$$!sd%o!sK&nQ1l!#~2$S74!sp2!#=t'LO3!sz2pQ!#x,$!sV9M!sV4sQ5tO2Q!#vj$!sV4O!sV4vQ5w!t+%5xQ5yQ5zf0Q5{Q5|g01b8S75!#5Z%fMfA!#<}$1FQ1|!#sK$\fMO1O3Q!#q4-VO3fNfJO!#q40N!#q40N!#@n'NO1!#q44T!#q4U\!uR$fDO3S76!xv&!ub%!#q<3]!u}&!#q9'77!#pGS!#m=,!#k`D!#jWD!#j&g6O!$Y]&L!$sj&!#iw+78!tRDQ!#KGd!#hJ9!#guQ!u<%72!$jA079!tL+!#c7Z!s+$!#L#5!s+$!#bg<6aQ!#bJ,2L!#bJ$S7:Q6cQ!#b,$!#a|/!#?'&S7;Q!#a={!#_4'Z!#JA0bO3S7<Q1\fZ!#JD,bO!#_74_f=f>fFfJfRf^p+01O!#_7G!s+$!#I6$!#^ub76Q!}2,!#^o660!}{&!%+%&2LQ1[!$+b$!s6$7<!#\}%2LQ3uQ7!#=d$O2Q1^!s3'S7=!#\}0!s>$Q!%'g'2LO2e!#:y-7=O2Q1ZQ7=!ss'!#]11c!#3G%S7>eQ7>!yK9!#]14!#['+7!#Zx,!#]L'?O3S7?!#[+-7@!si&!s/+!sr6=!#],2!#\1+8!#|Z+:!#^B$7A!#\607B!t0'B!#[|2!#[tCyO4f2Q!#[Z:!#\;+!#[U~!#[U/^O2S7C!#Z/&!#[$c7CQ6T!#zN+!srC!#6_~!#6_+!#5[,!#Z^0!#5[i!#ZT<6!%Hq%f8f5O3Q!#5S'7;!#>$%70!#YR-!#Yl$6i!#Vs%8!#YW$kQ1m!#YW$!#Ys$!#YE~!#YE+]!#?U']!#6&0!~U$\!sF$!#6#&e!#YE,bf>f?fIfMfUfafh!#5t/!uN&a!#YC/aO2O2!#RD$_!s+$`!s+$a!s+$b!s+$!#XY:!#XSLT!#XS-T!#XS5!x7$d!s+$!#WoEq3SbA!s3$q!sSEr3Sb!#WC$r!sSEs3Sb!s3%s!#VBDt2Kb!s2$t!sREu2C!sR%u!sREv3Hr!sS%v!sSEw2!sR&w!#Wo<!w&$!%aG$o!s+$!#W]071Q72O4ei2x2H!ss%!%PR$!#dD$9!z8$MQ1YQ58!|h$!#9l$\f3O!tA$!#W;%}O2O2fDf5f4!%mG$1Q!$Xa$5B!#:G+!$Yq%!#I6$C!}U$rQ!%tv'!$Xe%3Q!%tq-!sQ$H!s+$I!so05!so+J!so35O1Q1z!so0!#V'%!$?s&7!sc+R!s{08!s>+S!s{3!$TD%!s{011Q5Y!sg09!sg+Z!sg3!$R[%!sg,Q!$^m'!$??&;O!$??/!s~-<!s~+_!s~3!$Pe%!s~-!s_/=!s_+c!s_3!$O5%!s_'!#U:$!s_+?!s_+i!s_3@O1Q5h!s_,11Q5m!sK3AO1Q5l!sK&Q!$Ta'mQ1\fCO1Q!#Pd$!$Bg2!sh/DO1Q5q!sh'!#O@+EfCO!#O@,E!#O@$E!#O@%fGfFfEO!#O50F!#O50F!#6^'F!#O56D!$yi`!#He5!#AC28Q6@!$>?::Q6;!$=?5!#@m@5!#uc0C!#@r,!s?&f5!#@eI!#NwFSQ6HO3S7DQ3]Q!$;w'!#Oy`!$;t$S!srK!#Nw^7D!#Nd,E!t9[!$7^87O6Q6]O7S7F!#Oe+^!#A+e!#OU7kQ1m!%C~$S7G!%Tq$ZQ1[f!#ZQ&kf5!s<&f2Q6~O2O2S7HQ11f8!sC$!$2F&6b!#3<'!$w0$Zf5!$2C5!#@oW!#Oc/Q!#\A$IQ!$LM%!#OJ2Nf=fIfMf~!#@K$;!v=$!%#[Z!%#Wi!}}<>Q7?!#K`'J!#K`&J!sN6!~V+!#L?$!sY&K!sY'K!#L;P6!~L0!s2,!#LE36!#LE~!#LE3!$D]'!#KnAD!%5%:!#3>V6OQ6T!#3>L!~M-!#KV&!#KP^Q!y;5!#}O%|!|V%kQ7G!#~c$!#KT%6f4O3Q7H!%6~&P!#KK-4!}C+y!}9$!#~{&1mf6f7O2f5!}HhV!#K,$QO1Q!}@+!#Jc'Nf:f;fMfU!}80!t`&M!#J]/MO!#J]'!#JK:!#JE=!s-$!#Iy%!#JQ1B!#JQ-B!#JQ%i2y3_H!#ID$yi2z2!#{~%z!#IPD{3_H!s3%{!sSE|2_H!s2$|!sRE}2!#|p%}!#H{>212!$D8$!#HO61\f2!#?v'2!ub$4ei2~2Hk!sT$~i302HqpB013!t:%0i311!s7%1O;Q!&GI9!&Du$7Lf0Q7!$u_$!#E%$4!sM53S7!%&m$!&G-+2m'O2S7!#rD$8!sY8!&20$:!s;-2S7PQ!&Fz'!s8&QO2S7RO2S7SO2S7TO2S7U!&2b%3Q7UQ11Q7MQ7T!s:%!s1&1Q7NQ7S!s:&!s1%1Q7OQ7R!s:&!s1%1Q7PQ7Q!s:&!s1$2!$eM&1L!#lU+0O3S7V!#8E%3O1g01cR!wz%!vx,31!sc$L!sf+f0!sX,!wA%S7WQ7V!#`]'4m!&I+$f1O2!#TA'1!#`M+pB1131g01eES7XQ!&Kk,3st'!#=;%4!&Iw53S7Y!u|&!wH1!sI0Z!wI'!s<,2S7[!wJ$!s90\O2S7]O2S7^O2S7_O2g01e`Q7XQ7YQ7_g01gY!w~&3st'Q7Wp,2PTf0!%tL$iHg01jX!u,&1O2!t$$f>O8!si$NQ7^f:!s1$ZQ7]!%9aI!sr&!%9b$g01ke!tP7!&#~$!&;y+g01mTO4g01nd!t^32f1f0f9!s-%O3O;!w{$!$&_07Ze!tw$[Q7\!$&lI!tw,KO3g0205!tw8!tR/5!tR+:!tF$!#SZ07[e!#S^&!&Fy;1Q1V!tI-1XO3Q58g021ef3f2f1!#LR%!w-%Lf3!zi'S7`!s9$Mf2p,2r0!${`'xQ7`O1Q1v!#:,$!sb-4!sb,a!sb&3!sb4a!{\&!t}9!&;9-6Q5:O3O2g023^S7b!zK-f5f4O4f!%6~'Lf5!tJ,!#QY$Mf4!tJ1!sM$6!sM,d!sM&5!sM&Q!t017f6O4S7e!#Sc%Lf8!sa,fQ2Y!&'j+1L!uG>0!wF2WQ1Mf9O2!#Q2%Mf:!tM92f;O4!~\-!#3`&!t8<!t['!t<-S7g!t?&8O2S7h!tB+9!tB'2YQ1M!s3$!y\27g!yA'!tf1!t4%f2!tj$12~!tj,20!sf3W!t&'!ud'2AQ2B!s8%!$&6%7Xg025:S7ig026ES7j!t4&!&>X%4!#AD&1Q!%wp%!&>o$O2S7kQ1Cg027RS7lg028eS7mg02:8S7n!u$'!ww$2S7of2!y^$;LS7pf1O1O3S7qQ11g02<_S7rQ!tH&!&?}%f3O2S7sQ2dQ4{g02=mS7tf2O1Q2oQ4{O1S7uO3S7vO!%<0$kQ1[!#M8+1_Q1gO1S7w!tx%x!#|a+y!s/%i321v!vZ$2i331o!s1$3Q7XQ3!&L@&2ZQ3EO2S7z!uw&!t3%0O2S7{Q1Z!%SE$!t/%|!#9a%4|g02?>!uC+4}!uF'1O2S7}O1S7~O3Q3d!u;%80O3O1S81!td'41i!tY$4S82O2!#LhNp,2ZFf6O1!t|+!tF$!#`i'2Z!#F<&!#C#,!$X=%WQ4{Q7tQ1[O1O2S83!#;>-27S8!xu$!%SFU!#V$D!$f:+85!#Ik+f!%QtGZ!wV&Q3n!#GZ-!w_$x!#Fu$!$CN$Ei352ZFpB213!$D+$G!#FT@Q7XQ7zQ82!#\1a!wZ$9O1Q84!#UM/!#Ph'6@!#[h1!#P@2B!#Ot+C!$qK0!%WcY!#X>95!$hvB!#uC%eO2S86Q3]Q!$f?'!#[xb!$ow$_Q4FO3S87Q3]Q86!#OnI!yK/!t3?!s}%!&01+!#P@V!#ZX11f3Q1kf2!$e:'kQ6|f3O!#ZZ&!s:&7G!&8=0!#OGB!#Y]&!#YG/L!{8$+01Lp,2XC!{B%!$LN$E!{<-!#YQT1FQ7|Q2YQ4|Q83Q4!#4w+Q1NQ4{Q4|f0!#3#$f0O2S88Q1Ng02@;!#5B$A:Q7jg02B>S89Q3h!#5H,2O2!#f,$_!$s2$3Q1r!s[%Bh!&Z\$2Cjg02E1!s4&F0g02FNQ!so+7s!sg$3!sC$k!&[u$!s{&80n!#O3&20000Q80i363segn10!#p@%21113600!s8/012901Q!#6v$pB013!#u=%Q83!s<$S8:g02GiS8;!v2-NQ4{p-0f0Q3Ig02HES8<!s}$33!s}%!#P\+nQ3|Q80f0O6Q8<g02HbQ8<f!#49&Q!sK$RQ1xQ8:O1e!#71$7~O1!#33$2Q7}!#8ET8O1Q84!#3f,!#7Q1!&--EW!#7hX!$]3-8=!#\MAFQ3aQ4G!#3>5!tLW_Q3]Q87!#]CG87!$7P+3_Q4G!$7H,!~gOS8!$0E-!#AK'f2O2S8!$Hr&kf1Q6|!~g%6|!$[x$!#sr%!~Y;S8@!#?6$f9!|K$8O4!~<4!#:RAO3O6Q81ei372Hi!{B$7!s+$4O4!#CN'7kQ7qQ8;g02IAS8AQ7oQ8AQ1CQ7lQ7mf0f4O2Q7pf3O1O3i381s!sj$8f0Q7n!#ME&!#C[$8Bg02JSS8C!zT'O6!sp+Q8Bf3!sq%2!~[$8;Q1NQ8A!#G^'8AQ1PQ1!&_U&8AO4Q!&s/-8AO!#L>%g02LH!#K[+!sm+!t9&g02MZS8DQ8AQ8Ag02N5S8E!sJ$g02NQS8Ff0O5f5!t]%4O!&Hr$133f0Q3d!sO$p,3FRs!u60!sv&Q!sq&Q8F!sS'O5!vD0Q8;!sZ'F!t3%l!sm%f0Q7pf5!vh%91c!tC$9!s<$Q1[!tl$Ob!#ue&5O2!tM,!sF%!t|+!s=2!t'%!sE$7!sE%1Q!#Gh49!#tC$4{Q7tf8O1Q7u!{[$!$xM,!#GF$!zT'!#N#$!tM15!tM67pf6O1O3g02QE!uc$F!sE$lQ1Ff!sl$[i3:4hintn01139!#6x%3!s'$!#SN$n!st/7O1f0!us%1FQ1[f7!#xg+[f8!%<g-[f9!yb&FQ1!$2S$!ur7<O2S8G!uu,0!uu0!#I5%!uu+i3;1z!wc$;!t%1!um30!w4==!w4-!sV&uO3S8H!#Kg,Q1[!#>\&!tJ&S8IO2i3<2HcpB113<!tT$2!tH4!#Hh$3Q7X!tI/8GQ!t-$8IQ7X!t1&8G!#43&Q1mQ8Gg02QbS8Jg02RBQ4{Q8HO2S8KO1S8LO2!#LQ$8Mg02RbS8Ng02SAS8Of0Q8KO2S8PQ!#LE&SYS8Q!#LH0!us'>O2S8RQ8Jf!#=8&3g02TbS8S!tA%f1O3S8T!#_5/4S8U!#LQVC!#Gu1!#q\2?Q6q!#|g3!#G}6!#Gr'!#;bY8=!#Gs:4O6!#F9l!#<T$!#;-'!#F7O!#F1-1Q3n!#yQ,!$&$&[Q4N!#Eu3!#:<0Xf0Q1ZfD!#RN$!s-$xfB!#E[$5!#:ERQ7XQ8MQ8U!xh/g02U@!zr'RQ8J!&HF'1S8VO2S8W!zh$!sI,!#E+&2S8X!sA%3!#A6'kQ1Ff!#Bl$?!s4%Q1Fg02UkQ1!$gj%!#g-%>!sK&8WQ8Xg02VI!sj'!s%/m!sv0!s19m!zL't!t:%Vo!tE+WR!#>A$0O2O4O2i3=1m!~F$!&qO$=!uh$R!&_`%8RO2Q8V!uV'g02X6S8YQ8N!t_,8JQ8J!tW:8N!so'J!%u'$!s>&!vn&!s~'!&d]&!vd,ZO<OBQ3EQ3E!&a;&EO2O<!#RTZF!}]'!$$~2!$/O2>!$/k-!}f;!$/%/2Q6F!#{m-Cf4!#Rw|6!#RwB!#FT$!#Qh'!#zZEF!#S6h86!$X{%K!#S3q!t0%87!%?<,!y;&[!t@%!#SN1!#|jYXi3>4__p!#qp$>!yA611f4Q!#G}%f6Q1kf4!#St,1mf2f4!#|<$Q4O!~z&4P!u#,!#T$<!#T-<!#|O$XpB113>!#T:%kQ1[fGO!$W12LfGp,1xfEp+01Y!#TH,:!#5k3!#THG!#Ij%!#6#&8MeQ8NQ8P!s+&!#Q^%!#<r9@O2S8\!#<r/Q!#<`%137f1Q8OQ45!#=l%]Q2!xX$!sb&?O2S8!%M+$!#UQ/!#a^'0O1O1Q88g02X[S8_Q7j!s='2!#Se30Q!#aw$013;!#VY0!#VV288Q!sr'Q8\!ssC3Q2t!ss%!#s-%!s]$^!$#J$2ZFf@Q8^!#?660Q8]!#BU%8LO2S8`Q34!#6P%8OQ8JQ1Zg02Z0S8aQ45Q1[!#5u&[O2Q8KQ8L!#6S&LO2O<f3O4Q8`!#5j$g02ZRS8bQ8KO!#Cn&!#B8$!#@O:H!#T[$8>Q!#O['I!wM$G!#O[5Fi3?5cstr1!s;$?!yL/i3@3Hi0!s?$!$OE$!#Ow41mQ8^!u?$g02[7!vN%6!yb;8^Q8J!&^/%O1O3S8c!wF$e!sW'cQ!#CY&Q45O3O3e!wa$7!za$OQ44f0O1!y{$!wO:!sJ$4O1!&_?+!w`$mQ8J!%{q$!}r+!#3},d!wv5Q8a!sp'!{-$f0!sW,!#;9$S8e!s{&O1Q!#<0$!#<3'44!#<3%8eg02[Xf4!tN'!#<''4!uz$<!#<#38Z!xo'dQ8b!$K'$!xc%J!$KS%!#F>AJ!#F>-!#ZG3!#;55!s<'3P!#F3-O4!#FAO!#E8D!$k:'!#:<e6IQ!#8z$aQ8[!s}3!#<W93O6!#9AI!#FT&7{!yR%f!yM8f3!#8<9X!#P]$!#6J=KO2!#EZ$!&#\%!#6L%!{`+!s>%3O3Q8Jf;O1f5f6!}r7!}i5!}b;p!#ZM,f0O1n0112=0102011112=f0!#c6%!#Zr-!#MRY!z44!y]&!y[,!#aC[3!&LSI!#rZ$!$p>$wO2!#Ar,!xl9Q8If0!w#4!#^PB4!vJ$<f:f1f5O7f:f!&Kf&P!y_$Q!vt%!#em+!w+'2Rn2002!#Wb$010101!#Zt16!#Ua<8!#Yo-7!#Vx/!#?0$7O2Q1Zf7!#Yv1!t{$9!#Yl&1f0Q2t!#U]$!t<$2!ty&R!uw$<!s+1013<i3A2Ho!s2$A!s+$!#B7$!#XC&iQ!#}s,!'/8-!#}z4!'/m/O2Q!#{|&pB1!s|$1133O2e!s}1Q1\!$#A&1nQ1l!s3&O1S8f!t278f!t&%q!vd4!sp,!#ay$vO4Q!#}Z+!tY9!$%[5!sj%!%6<%~!v&$0f:f0f1f8O!$19$R!s<&9f0f7O!$=3$R!$>,Bf!uY$!$/s$cO!$/s>5!&:=54O2!$0\-d!sg@6!sg65O2O3Q!$/>$xQ7f!sg@9!sg07hO3g02\<!%80-!$-s-:f9Q8Cf:O1f<f:!v5&4!vK'i3B2NE!vQ$B!vC60!vC-!|h$!sD-21100!$AJ$!zq$3!w[/!s2$!$0-&7\eO4!s$'i3C5Hconc!s[$Ci3D3S!$D%$3Di3E3GR!s3%E!$C%C3F3A!sS&F!sSEG3GL!sS%G!sSEH3CX!sS%H!sSC!s+$!$D~?2!sy$I3MR!#Cw$IQ1Bei3J2LG!s6$Ji3K3RI3!s3$Ki3L3RI2!s3$Li3M3RI!s]%Mi3N2RI!s2$Ni3O2WG!tp$Oi3P2W!~}%P!tV'1!$h#:3Q2DJ!sR$Q!sRER2W!|]%R!sRES2RS!sR$S!v&+1!v&;T2SH!sR$Ti3U2G!t2%U!w]EV2A!sR%V!sREW2GL!sR$W!sREX2CX!sR$X!sREY2WF!sR$Y!xbEZ<CEIL_RANGE__!x$$Zo").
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
  destruct (WR rid r Hr) as (B0 & _ & RL0 & BC & RFr). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in BC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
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
    assert (DD : ((r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x30000 <= r_base r) /\ (r_base r + round_up_pg (r_len r) <= 0x30000 \/ 0x63000 <= r_base r)) \/ round_up_pg (r_len r) = 0).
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
    assert (DD : ((r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x30000 <= r_base r) /\ (r_base r + round_up_pg (r_len r) <= 0x30000 \/ 0x63000 <= r_base r)) \/ round_up_pg (r_len r) = 0).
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
    pose proof (rarea_lr_lo st a ar ra WF Ha Hra). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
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
    pose proof (OTHER _ _ Hrb NE). pose proof (lr_lo_ge r). pose proof (lr_lo_group rb Kb). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    destruct (GR b gh Hb) as (w8 & R & Hw8). exists w8. split; [|exact Hw8].
    eapply rrw_cells_agree; [exact R|]. intros a0 Ha0. cbn in Ha0. apply AG; [lia| lia|].
    right; right; right; right. exists (fst b), rb. split; [exact Hrb|]. lia.
  - intros q rq Hq Hk. destruct (rdr_lookup_inv q rq Hq) as [NE H].
    eapply rshadow_rep_ext; [apply rdr_shadow; exact NE|].
    destruct (WR q rq H) as (Bq & _ & _ & BCq & _). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in BCq; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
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
  rw_cells usegs m (conc st b) [C8 (pw st (Some g)); C1 w8] -> Z.land (bv_unsigned w8) 31 = Z.land ai 31 ->
  rmrep (put_group b (Some g) ai st) m.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m b g ai r w8 (WF & CX & GL & AR & GR & SH) Hb Hr Hk B0 B16 BA R Hw8.
  pose proof WF as (RS & WR & DJ & WA & WG).
  split; [|split; [exact CX|split; [exact GL|split; [exact AR|split; [|exact SH]]]]].
  - split; [exact RS|]. split; [exact WR|]. split; [exact DJ|]. split; [exact WA|].
    intros b' gh Hb'. unfold put_group in Hb'. cbn [s_groups set_groups] in Hb'.
    destruct (decide (b' = b)) as [->|NE].
    + rewrite lookup_insert_eq in Hb'. inversion Hb'; subst. exists r. auto.
    + rewrite lookup_insert_ne in Hb' by congruence. exact (WG b' gh Hb').
  - intros b' gh Hb'. unfold put_group in Hb'. cbn [s_groups set_groups] in Hb'.
    destruct (decide (b' = b)) as [->|NE].
    + rewrite lookup_insert_eq in Hb'. inversion Hb'; subst. exists w8. cbn [g_meta g_active_idx]. split; [exact R| exact Hw8].
    + rewrite lookup_insert_ne in Hb' by congruence. exact (GR b' gh Hb').
Qed.


Lemma rmrep_set_mmap_counter : forall st m v,
  rmrep st m -> 0 <= v < 2^32 ->
  rmrep (upd_ctx (set_mmap_counter v) st) (write_to_mem m (wa (RCTX + 12)) (le4 (wz v))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m v MR Hv. pose proof MR as (_ & (X1 & X2 & X3 & X4 & X5 & X6) & _).
  pose proof (length_le4 (wz v)) as L4.
  pose proof (munch_write [(RCTX + 12, RCTX + 16)] m m (RCTX + 12) (le4 (wz v)) (munch_refl _ m)
                ltac:(unfold RCTX; lia) ltac:(rewrite L4; unfold RCTX; lia) ltac:(rewrite L4; cbn [inside]; lia)) as MU.
  pose proof (wmono_write usegs m m (wa (RCTX + 12)) (le4 (wz v)) (wmono_refl usegs m)) as WM.
  eapply (rmrep_ctx_frameW st (upd_ctx (set_mmap_counter v) st) m _ _ MR MU WM); try reflexivity.
  - intros lo hi [E|[]]; inversion E; subst. unfold RCTX. lia.
  - left.
    pose proof (rw_cells_write usegs m RCTX (rctx_head_cells st) 12 (C4 (wz (c_mmap_counter (ctx st)))) (C4 (wz v)) X1 eq_refl eq_refl I) as W.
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
