(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]



 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
(* tablify: table AddrP.v md5                                 , map                *)
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import F_malloc_free MallocTree MallocKit_A MallocKit_AB.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Export MallocKit_A2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require KStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RMallocRep RMallocTree RMallocKit_B RMallocKit_B2 RMallocKit_B3 RMallocKit_A RMalloc_fp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_RMallocKit_A2 () := KReplay.lz_vm "#$E$C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DP:RMallocRep5rmrepI47Corelib4Init5Logic3and00!t6j;rregions_wf!syj9!u1$_ctx!swj=!sw%globals!uol!s{$area!syk<!tv&roup!szrshadow!szj8rstatics!yu,7Numbers7BinNums1N00I9!t<VSpec6!t8%6!yp%00!{+82eq!s@49Datatypes6opt!sb$C35stdpp4base6lookupI!s:'gma!s'%00C4!s:%7n!u?%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%C!usb9s_!|g&K!uZC1C56Stdlib6ZArith6BinInt1Z2ltK!wi=Z01!ttc6r_base!xv>Z00!tm<6modulo!tq@2!sD=8positive!sKI3!vE>e!v#c5r_len!t0<3add!t1c;round_up_pg!srW3Lib8RunConst4ATOP!|L<4bool00!u$eanges_free!#4}kef_reservedK!u6A1C!#;D7not!#3W8or!uiY!}h'!#<j+lr_lo!v|=prod!#5ud4area!wke4aptr!#5;'decidable;prod_!#5Y%!#5r2Z!#5r;>!s]$!#5u3!#6;,Z!sD-!u1b7s!#<m$!#8n9x00C!wJ;3fst!sC=snd!wdc5rkind!wee6r_kindK!t]i3!z3dghdr!uLe8s!#@t&4!#60%5Lists4List2InK!|JA1!}]^:!s,%Tree>!#4N,_In!#5Eclive_!sz%!uN79in_or_ap!#>[c:s!#5Z'!{',!t8%7ListDef3ma!t5dA!#?h$_!uN,!~-'8fin_maps;map_to_list!#AB/9gmap_fol!#7L2!#6k+!#7F88eq_ind_r!#6><list!#L/kA!#FK&!#9M5!#?3<1K!tlA2!sFB1!v49eq!s@;or02!#:;g>!#?,,_g!#7&W6Common7RunDraw:atop!y6&;!wZ]=!wZ&Kit_A27CANSEC1!#M}&g!#?&l6RMLOCK!};fnext_rid!~L+9micromega;ZifyClasses7rew_iff!#DM;4of_N!skB5mkrel!|A87iff_sym!t-34Znat3N2Z7inj!tO7!sG+9is_nonneg!tT69SatDivModCZ_mod!sP&!sW'!uK;>pow_pos!sNC3pow!#=X74True!#J]=:pow!t'&!#32;:comparison!sp>7!sL%eI!us5:ZM!wT,!s\$!yA$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#6G<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#7Q=!v>$!t8J5!t8E3!#TyC2!skE7!#S5=N02!xz<8B!v|&!sH6!{K-CZ!sT$Checker_sound!sXA=!sX0!sR6!{_&4find!}9=div_mo!sG=3mul!sC=div!sC<=mod_pos_b!uC$!sM@neg!sM25!u:$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#54<1!#TxZ9LiaTuning9zify_doneK!wn@!#4m/2!{;D5Psatz06!sOK!|U=3nat!sEC1!u2N1!#6y?3!#49E6!#B$];!#@4+B8!s@$_on!#k{jRLIBC!#e|jRGOT_SSP!svj:RSSP_GUARD!#Vrcconc!tekrarea_concI!#WN%9bitvector;definitions2bv!#QoX3Lib3Mem2wa!#mRk!u&$lr_loC<!#GYr9NEWREGION@rnr_old_disjoint!~'K4!#9~=3Pol!#Kl-!#f353!}X@!#<?I!#?^F3!wWlgroup!y\$!#M|g;!xJ$!#X3$!xP~N8rnr!u+$!#9Z73and01!tN~N>rnr_!#xP,!#Ofs>!#x['_extP!#]Vcmctx!#]Vd3ctx!ubw!~u$rep!ubjet!#gGe7s_metas!ufu?!}+&!ug'!zg~!zg%!#wA$_inv!#3>k!#|G$_rep!#9Q^5wr_at!tc_5DPImg5psegs!yOc7cellva!#r`e9cell_rea!#uTc:get!$$T%K!uUk1!wy_8bytes_at!#8~g2b8C4ELinuxProcessSemantics?!s<2>Riscv!sE+5wviewI!scJ<MemImageType7Segment00!tJZ<find_s!sl%C!#B\?;bv_unsignedC!t{W<seg_wri!#s@$!t~Y?!ty&_byte_at!tWX9seg!sg$s!#`^<to_N!#Qc<sub!tHX8!tH$ase!#a<76!#jW$!#_175False!#uf3!sC%9!sC$!sb$!|hb6!}W%00!#7p~:rnr!$4>&!t~b8s!so'!#ny%!#Y~%;from_!s2%!#xt;2i!#5'c7!vN&!#3I]<!vK/A!#6m'!uN&!x_97f_equa!#YE<6of_na!#{g<6lengthI!#U%?!tJ4Peano2lt!#6t^3mrd!#vZ7nth_error!t+[8PropExec7seg_ro!#jl85Nat2Z6inj_lt!sH>!#jo,!#^0;add_0_r!#lfDapp!t9>8inj_suc!#SWj?!#@b,_ext".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* ====================================================================== *)
(** ** §1 Pointer-restricted extensionality of the representation: two
    states with the same ctx / metas whose [conc] agree on every STORED
    pointer ([ptrs_in P st]) have the same cells. *)
Section CANSEC1. Context {rc : runConstT}.
Section PEXT.
Variables (st st' : mstate) (P : N -> Prop).
Hypothesis HP : ptrs_in P st.
Hypothesis Hconc : forall q, P (fst q) -> conc st' q = conc st q.
Hypothesis Hctx : ctx st' = ctx st.
Hypothesis Hmetas : s_metas st' = s_metas st.

Lemma rpw_extP p : optr_in P p -> pw st' p = pw st p.
Proof. destruct p as [q|]; cbn; intros H; unfold pw, oconc; [rewrite Hconc by exact H|]; reflexivity. Qed.

Lemma rget_meta_rec_extP g : get_meta_rec st' g = get_meta_rec st g.
Proof. unfold get_meta_rec. rewrite Hmetas. reflexivity. Qed.

Lemma rmeta_cells_extP g : meta_cells st' (get_meta_rec st g) = meta_cells st (get_meta_rec st g).
Proof.
  destruct HP as (_ & _ & _ & _ & _ & _ & _ & H8 & _). destruct (H8 g) as (X1 & X2 & X3).
  unfold meta_cells. rewrite !rpw_extP by assumption. reflexivity.
Qed.

Lemma rmrep_ctx_extP m : rmrep_ctx st m -> rmrep_ctx st' m.
Proof.
  intros H. destruct HP as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & _).
  assert (E1 : rctx_head_cells st' = rctx_head_cells st).
  { unfold rctx_head_cells, rsecw. rewrite Hctx. rewrite !rpw_extP by assumption. reflexivity. }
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
Proof.
  intros Ha (A1 & A2 & A3). destruct HP as (_ & _ & _ & _ & _ & _ & _ & H8 & H9 & _).
  destruct (H9 a ar Ha) as [Pa Pn].
  unfold rarea_rep. rewrite (Hconc a Pa). rewrite (rpw_extP _ Pn). split; [exact A1|]. split; [|exact A3].
  intros k Hk. rewrite rget_meta_rec_extP, rmeta_cells_extP. apply A2. exact Hk.
Qed.

Lemma rgroup_rep_extP m b gh : (s_groups st) !! b = Some gh -> rgroup_rep st m b gh -> rgroup_rep st' m b gh.
Proof.
  intros Hb (w8 & R & Hw8). destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H10).
  destruct (H10 b gh Hb) as [Pb Pg]. exists w8. rewrite (Hconc b Pb), (rpw_extP _ Pg). auto.
Qed.
End PEXT.

Lemma rbytes_at_agree m m' A bs : bytes_at psegs m A bs -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc.MallocKit_B.agree_on m m' A (Z.of_nat (length bs)) -> bytes_at psegs m' A bs.
Proof.
  intros (H0 & H1 & HB) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  unfold mrd. rewrite (AG (A + Z.of_nat i)) by lia. apply HB. exact Hi.
Qed.

Lemma rwr_at_agree m m' A n : wr_at psegs m A n -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc.MallocKit_B.agree_on m m' A n -> wr_at psegs m' A n.
Proof.
  intros (H0 & H1 & HW) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  unfold wview. rewrite (AG (A + i)) by lia. apply HW. exact Hi.
Qed.

Lemma rrw_cells_agree m m' A cs : rw_cells psegs m A cs -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc.MallocKit_B.agree_on m m' A (Z.of_nat (cells_size cs)) -> rw_cells psegs m' A cs.
Proof.
  intros [[Hwf HB] HW] AG. split; [split; [exact Hwf|]|].
  - eapply rbytes_at_agree; [exact HB|]. rewrite cells_bytes_length by assumption. exact AG.
  - eapply rwr_at_agree; eauto.
Qed.

Lemma ru64arr_agree m m' A ws : u64arr psegs m A ws -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc.MallocKit_B.agree_on m m' A (8 * Z.of_nat (length ws)) -> u64arr psegs m' A ws.
Proof.
  intros [HB HW] AG. split.
  - eapply rbytes_at_agree; [exact HB|]. rewrite u64s_length. replace (Z.of_nat (8 * length ws)) with (8 * Z.of_nat (length ws)) by lia. exact AG.
  - eapply rwr_at_agree; [exact HW|]. exact AG.
Qed.

Lemma ru8arr_agree m m' A bs : u8arr psegs m A bs -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc.MallocKit_B.agree_on m m' A (Z.of_nat (length bs)) -> u8arr psegs m' A bs.
Proof. intros [HB HW] AG. split; [eapply rbytes_at_agree; eauto| eapply rwr_at_agree; eauto]. Qed.

(** the whole representation, from agreement on: the image statics, every
    area page, every group header, and every group region *)
Lemma rmrep_agree : forall st m m',
  rmrep st m ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc.MallocKit_B.agree_on m m' RMLOCK 4 -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc.MallocKit_B.agree_on m m' RLIBC 0x418 -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc.MallocKit_B.agree_on m m' RGOT_SSP 8 -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc.MallocKit_B.agree_on m m' RSSP_GUARD 8 ->
  (forall a ar, (s_areas st) !! a = Some ar -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc.MallocKit_B.agree_on m m' (conc st a) 4096) ->
  (forall b gh, (s_groups st) !! b = Some gh -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc.MallocKit_B.agree_on m m' (conc st b) 9) ->
  (forall rid r, (s_regions st) !! rid = Some r -> r_kind r = RKGroup -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc.MallocKit_B.agree_on m m' (r_base r) (round_up_pg (r_len r))) ->
  rmrep st m'.
Proof.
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
Hypothesis XC : x + L <= ATOP.
Hypothesis RF : ranges_free (live_ranges st) x L = true.
(** the memory: unchanged outside the new range; zero inside it if it becomes a group region *)
Hypothesis AG : forall a, 0 <= a < 2^64 -> (a < x \/ x + L <= a) -> m' (wa a) = m (wa a).
Hypothesis ZF : k = RKGroup -> forall a, x <= a < x + L -> m' (wa a) = Some (b8 0).

Lemma rnr_regions : s_regions st' = <[rid := r0]> (s_regions st).
Proof. reflexivity. Qed.
Lemma rnr_lookup_new : (s_regions st') !! rid = Some r0.
Proof. rewrite rnr_regions. apply lookup_insert_eq. Qed.
Lemma rnr_lookup_old q : q <> rid -> (s_regions st') !! q = (s_regions st) !! q.
Proof. intros. rewrite rnr_regions. rewrite lookup_insert_ne by congruence. reflexivity. Qed.
Lemma rnr_lookup_inv q r : (s_regions st') !! q = Some r -> (q = rid /\ r = r0) \/ (q <> rid /\ (s_regions st) !! q = Some r).
Proof.
  intros H. destruct (N.eq_dec q rid) as [->|NE].
  - left. rewrite rnr_lookup_new in H. inversion H. auto.
  - right. rewrite rnr_lookup_old in H by exact NE. auto.
Qed.
Lemma rnr_conc q : fst q <> rid -> conc st' q = conc st q.
Proof. intros. unfold conc, get_region. rewrite rnr_lookup_old by assumption. reflexivity. Qed.
(* unused in this slice, removed at assembly: rnr_conc_new *)
Lemma rnr_shadow q : get_shadow st' q = get_shadow st q.
Proof. reflexivity. Qed.
Lemma rnr_lr_lo_new : x <= lr_lo r0.
Proof. unfold lr_lo, r0. cbn. destruct k; lia. Qed.

(** the old regions' live ranges are clear of the new range *)
Lemma rnr_old_disjoint q r : (s_regions st) !! q = Some r ->
  x + L <= lr_lo r \/ r_base r + round_up_pg (r_len r) <= x.
Proof.
  intros Hr. pose proof (In_live_ranges st q r Hr) as HI.
  unfold region_live_range in HI. unfold lr_lo. unfold PGSZ in HI.
  destruct (r_kind r); (pose proof (ranges_free_In _ _ _ _ _ RF HI); lia).
Qed.

Lemma rnr_regions_wf : rregions_wf st'.
Proof.
  pose proof MR as (WF & _). pose proof WF as (RS & WR & DJ & WA & WG).
  assert (RFimg : ranges_free ref_reserved x L = true).
  { apply ranges_free_intro. intros b n HI. apply (ranges_free_In _ _ _ _ _ RF). unfold live_ranges. apply in_or_app. left. rewrite (rstatics_reserved _ RS). exact HI. }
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
Proof.
  ltac2:(KReplay.run1z (kr_t_RMallocKit_A2 ()) [] "#'t?p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3p,2MRg0000S10p,2rcp,2stp,1mO3g001=S11g001XS12!sF,O2S13Q!s@$2kS14!s`3S15!sD%4<S16!sD&1mO2S17!s?%5QS18!s]59!sD%6dS1:!s?,2S1;g0088S1<!s<0=O2S1>O2S1?O2S1@O2S1AQ!u@+3st'p,2m'O3S1Bf0Q13Q1AQ11Q15Q1@Q!s:%!s1%1Q17Q1?!s:&!s1%1Q19Q1>!s:&!s1%1Q1;Q1=!s:&;Q1=fAQ!v''9L!vB1C!s=%:\S1Dg00;:S1Eg00<CS1Fg00<]S1GQ1EO1g00=?S1HQ1DQ!sI$=SS1IQ!s\$=gS1Jg00>@S1KQ1EO4S1Lg00>^S1M!sW$JQ!s?+Nf1g00?7S1O!tT%1O6g00@AS1PQ1Ef0O2S1QO3S1R!tj%@cS1Sg00A?S1Tg00A]S1Uf1O1O2S1V!uf$Fg00BdS1Wg00CBS1XQ!sH%g00CbS1Yg00D@S1ZQ!s%Cg00DeS1[O1O1S1\O1S1]O1S1^O1S1_O1S1`!sA%aO1!s$%S1bO1S1cO2Q1TO3S1d!u+%EJS1eQ!u#$EfS1f!u#%!t|$eg00FlS1g!tt,GIS1hQ!sL&1S1iO2g00HUS1j!wv$!uc%k!u`%I[S1lg00J;S1mg00KGS1n!sr&Q1i!{}$L[S1oO3O2!s$%pB1000i201rpB1120i213rid!s3$1S1p!tg$DQ1E!s+'FQ!xg&Q!xb'Q1LQ1Nf3Q!x#-Q!wz%2O2O3S1q!s]>2!s]6!uK$r!t~$M;S1s!se$Df5f3O3!v5$MTS1tQ1eQ!vJ%5O1Q!vE%5!vE%uO2S1vg00MnS1wf3!w%%!sU'3!sU+3O!yE&xQ1w!sc$!v2+!s+/i222r2!v2$2i234rid!s4%3i242r1!s2$4i254rid!s4%5S1y!x_%O9S1z!ui$WO2S1{g00OYS1|!v2'|!v2&{Q1|Q1Ig00P`S1}g00Qe!|2'Wg00RCS1~O4S20g00R\!|M-WQ1~g00S=O6S21Q1|O4S22Q1MQ1}Q20Q!s:+3!|q$S[S24!w91|!|l$25!w9$TcS26!wg$E!|S%!x%:g00U=S27!uR%f3O!xp2QO3S28!{@%!{W%UZS29!sU,S2:O2S2;!sI'gQ2:Q!|@%!wd$0!x;$2<!|,&F!u`$X!sK,TO3!s?$s!{e%V7S2=g00W?S2>f0!y?$XFS2?O3S2@O1S2A!t5$wf0O1!xy&0O1Q2:!{t'!{z'0120!|&,62a!|'%6i271a!s1$7S2BQ!x:$YNS2C!vC&2C!x:+2CQ1I!wF,2CO4S2D!wZ0!s:%E!wZ$ZUS2F!wZ02C!wZ%GO3Q!wU/!vp%2@!s+$!vY2YQ1^O1S2HO2Q!vU%!vR-!s<$1T!~Z/!u^182gh!uS$8i291b!s1$9S2IO2S2JO2S2KO2S2L!#96%CQ2L!tL$pQ2K!s:&!s1%1Q1yQ2J!s:&!s1%1Q2BQ2I!s:%!s1&W!{>%[^S2MQ1z!s7%O2S2Ng00\5S2O!s9%f1f0O4Q1nO3S2Pg00\Ug00]jS2Q!vP&p,1xp,1Lf2f1p,2RFg00_6Q!so$_TS2R!sN&g00`_Q!}D&EO2S2SQ2NQ2Sg00a;Q!zZ&Ef0O3O1i2:2kr!vC$:g00bM!{b+g00bj!#:]0!{`-5O4S2TQ!u4+2f1O4S2Ug00cAS2VQ2M!tC$UQ!tf+O3!s;-T!};$c[S2Wg00d9S2XQ2NO1S2YQ1nQ2Y!sR'!t/'3f2O4f0O3i2;1l!u#$;f0Q!ul/dY!#=t+f@O3O6O3O5!tC-!vh'O3eO7i2<2HI!so$<i2=1n!s1$=!s+$9!tC%Q2PQ!#7$&!wD'O2S2Zf2!#6h&!uo$2p,1x!#6S/!so$1129f0!zo$!#<U-bO1S2[!#<0'2\!sH4!#=7>f2S2]Q!#=:%2!{o$_O1S2`!sw'!s$1S2aQ2VQ1F!vk/Q2\Q2aO4S2bQ2b!w^,bg00fWS2c!sS0!tlLQ2]Q2]!s2$!tm&d!tc9!s$'!t%K!s~%!uc%e!sc'S2f!s|84S2gQ!u9Y2]Q!vf;!s$%S2hQ1YQ2[O1S2iO4S2j!t9^]Q!x%%k!tAAl!wHQ!wN,!wK&m!t,?!sI%nO4S2og00g7S2p!}?&qO3S2rO3S2sO3S2t!}h$gWS2u!yC%O2O3O3!|/&2ZQ2\!#?e'!yv%!{}+f1Q2hQ2ig00h1S2v!zM'bQ2j!z<,jQ2tO3Q!sE,g!sE3sO3!{3-j!sE3rO3Q!tk&j!tk%!to2h!to,hQ2iO2S2w!tr+2Q2lQ2nQ!tm0o!t/,o!tm6!sE1s!sE0j!sE3r!u40o!sE3q!u4,o!u4,!u60l!u6,lQ2nO2S2x!u6'g00hKp,3lenO1Q1e!s1%Q1h!s:'!sI$i_!#Gw%!#<A&!ypL!s%A!{5&!s%4!sA>!s%0!zb<S2y!sA;!s$MQ!#Jf-2z!uo$!s8'!uy~!uy%2]Q!u:gS2{!xU&jm!#Sj'p,2m'p,2MRQ1W!#Mt'lKS2|f0O2Q1Sf0!yE$|!u]$\O1S2}!#AN%,2AGf1Q2u!sa$!y=-!#B-$p,1L!s=/3S2~eS30Q2~!sZ$Dg00mYS31!#<B&!s^%Dp,3ridQ!s>,3S32eS33Q32g00ndS34Q3!t3&g00oKS35!s[%O1Q35!s`-1S36O3S37g00oiS38!#G{$!t6%!sS%!sl$O!#N{$Dg010N!#D<%35f1!sI$f0O1O3!sZ%f1f0O3g010k!s1$2O3i2>1ypB012>i2?1x!s1$?!u;'!tg,!vE%!s7,O2!tw,Q36!sF'6O2O<f0O4S39Q37g011LS3:!uK1;!#JI$!sT$S3<Q3:!t5+!s?&!t5-S3=g011oS3>p,1xQ1cO2S3?!sP%!~[%S3@!s_&!sC%A!s4'X!sX-BO2S3C!#OV-S3Dg012`!{h'!#8}$3E!s6$`O1S3FO2S3GQ1S!tc$EO2S3H!tq'F!yu$Q1Tg013HQ3E!s9$S3I!#A<&S3J!s/'K!s['!si$Lg013eS3Mg014A!s`%f1O3pB0000i2@2Ha!wM$@S3NQ3LQ3M!sf'I!#BA/@S3O!{$$g014eS3Pg015KS3Q!t:'O2Q3HeO1S3RQ3JQ1WQ2pg015lS3SO1Q2XQ3SO1g016XS3TQ1Wf!w7$Ug0176S3V!yr$g017TS3Wg0188S3X!s;'8cS3Yg019BS3ZQ3Zg019bS3[g01:BS3\Q!sQ&Q3YQ!sG$Q!sB%fS3]!sB:;JS3^!{}$1<5S3_!#?62!#3T$!#=}-!s;&f!x%%!#@J7S3aO2S3bg01<XS3cg01=?S3d!t'$[O2S3eO4g01=bS3fO7Q!tl9Q!tg$Q3eg01>BS3gg01>iS3h!s<$bQ!t{%2}O2O3O4Q3fO7O7S3ig01?LS3jQ3ZO1Q!v49!tAB!u}%TO2S3kQ3cQ3e!t/&S3l!t|CQ!tw$?n!so,3EO2g01@QS3m!{M&nO3S3o!u+-pO8g01@o!t%,!vF$qg01AQf0f2!~M$lQ1o!#5L%lg01BCf0!#J6$oO3dg01Bo!u/%f1O3O4S3ri2A4__ffpB212Ai2B8__varmap!s8$Bi2C5__wit!s5$Ci2D4__x1!{r$!#5O$1Q1eQ3a!#8&/3aQ!#7z&S3s!#W/'!{1%tQ1Sf1!|G$O2S3u!|L-Df0f;f:O2S3vi2E7__arith!tJ$Ei2F6__sat2!s6$Fi2G!s6%1!s6$G!s<'H!s<%3!s6$Hi2I5cstr0!s5$Ii2J4cstr!s4$Ji2K8heq_rid!sF%Ki2L7!s8&!s7$Li2M5heq_L!s5$MQ3ueQ!#9h$33Q32Q39Q37Q3;Q!#6303=Q3?Q3Dg01CNS3w!#5L,x!#Y-$!v[$c!#c%$3yO1S3z!#;+'xQ1gg01CoS3{Q1cg01DLS3|!sk-}O2Q3BO2O3!#5#&~g01DiS40!sL,41!#5~%!s4%2Q11Q3CQ1SQ3B!s:$O2S4!sg'44g01EPS45!sg-6!sg$!tt$2S47!x8$!s7$3B!#C~$3B!sB$!#6_'48g01F7S49!sl-:Q3y!#;J&}!uh$!sT';g01F]S4<!sT-=!sT-Bp,1x!sU,>g01GCS4?g01G_S4@!s]-AeS4BQ4Af4Q2uQ3PQ!#6r$!u]%Q42eS4CO1S4DQ43Q!#M-%WQ2cQ3Sg01HkS4Eg01IWS4!#>D$1J@S4G!s1&iS4HQ!s%-g01KHS4IO1O1S4JO1S4KO1S4LO1S4MO2S4NQ!sn$Q!si$Q4KO2S4O!s4'IO2S4PO3O3g01KgS4QO2!tY%Q4E!s_1LO2S4R!s:'!sh+HQ!tK$2S4SO3O3Q!sh%pQ3SO1O3O3S4T!#9B,LSS4U!vo$TQ1Wf!xf$Vf1!s5&3O2S4WO4S4XQ!#9W%Q3W!#4r8iQ!#66'W!#9$9M1S4Y!#6RU!#7]$!#8R$!#>9%2S4Z!s9&!#PK&2S4[O3S4\Q3c!#80&lO2S4]!#6'%!t4G4]!sa'nO2O3Q3cQ4Z!#6k+4^!u\B!t2BkQ3g!sw,S4_!su+!v7Xe!su0!sSA!v6&!#:,&O7O8S4`O8S4aO8Q3qQ3!#5Q$A!#8,$!#7|$!#7t$i2N4__x!#b|$Ni2O4__x3!s4$!#VG'WQ3s!#\m'f2!yQ%b!#Ol'2xf2!|}$1SQ1T!sD%c!sV$Sf3f4!#]7'4f5O2S4df3!#3A-e!s/'f!#8a-!s+$N!s+$Of0p,1Lp,1xf?f>fBp,2X0O6S4g!#8q&P2H!#7p$!#^d$Sf=!#Ef$!tl$Zf=!#5J$hei2Q2H4!sP$Qi2R2H!#8}$Ri2S2H!#9W$Si2T2H!#9S$T!sz%i2U1H!s1$Ui2V!#9^$!sk%V!s+$I!s+$J!s+$K!s+$!#9,&!t[%1!t[01!t[%ieO!w+%@!s+$7g01MUS4j!#Mc'Q2|Q2}O4eQ!#Mg+1NeS4k!#<c/4k!#Bw6_!#BV/4l!#N$0!#:hMQ3GQ3KQ3NQ3OQ!#F;,Q!#F6-Q3U!#3IC!#BN\!uT1!#R>-1ZQ!#E@&S4!#Tg1S4nO2S4o!|#0!}%G!#32%o!tM&!vZ$!#Dw,4p!#3++p!|kC!x%+Q4n!w|1nQ!w['S4qQ!#AE0Q3v!sk$E!s+$F!s+$G!s2-H!z4B!#@;QQ3xQ3~Q41Q44Q46Q48Q4:Q4;Q4=Q4>Q4BQ4AQ!#</1!#9^+Q!#95D!vQ-!#4>D!#46$!#4-24qQ!~~=Q!~g'!s+$PQ4he!s0$Q!s+$R!s+$S!s+$!~/&!s+$U!s+$!}xC!}^4Q!}Y/4kQ4l!}Y2P2S4r!x[1r!{'$]O1S4s!}@~!}@~!}@F!#\p/!#go@4tO2S4u!}Q[u!}Q'sO2S4v!}T0w!}TYt!ww1tQ!wo'S4x!}T~!}T~!}TMw!#A,B!#@MV!#C0/hO2S4y!#C0Ny!sa'i!#C05!#3T+`O8S4z!#3YYx!#@a%4b!#kV'2w!#@X%!#?|&!#?yIC!#?y%!y/-!#45~!#453rQ4s!#451QBS4{!{<1{Q!#4,~!#4,~!#4,91ZQ!#>54|O2S4}!#3bZ}Q!#3W1~!#3WX!#il04|!#3W+50!#3W~!#3W~!#3WJ~!#>,c50!#>,~!#>,\{!|v'}Q!$8_4!s:$22Q23f1Q!$7X-25O3!}Q/RTS5!#kL$f3O2S52f0O2S53!yE+52!#Wg%O2g01S!$+{-4f3f]f2O6Q!$8BGQ!$8='5!$8=654!sd'WQ!ta'5O2!$6k-9!sf,S55O2O3S56!#`j'Q55O2S57!s7'gQ55!$8<$!$8U3!s?'!$8U&2A!#\F&T!t;&O2S58!sZ0!tS&!s^-e!tj/!t1$!#vO,59!|r'!$8q,!x6$0O2!vOS6!vO8;!vO56!vO96O3S5<!vO%=!vO-<O2S5>!vO-<!vO;<!uo-!uH5!u:%g01TkQ3mQ1]O1O1S5?O1S5@!zn$g01UNS5A!$Am$p,1mQ!s3'O3S5Bf0!v+M8!v+8C!v+58!v+98O3S5D!v+%E!v+-DO2S5F!v+-D!v+;D!v+:!u7J9!u73rO3S5G!u759!u7+1!u7/9O3S5H!u7%I!u7-HO2S5J!u7-H!tv&i!u73H!{f1!#g5$2=Q2>!t8%?O3S5K!$%G%!$L~$dQ1k!u`,!ud%FQ!xM&Q5Af7!xH/7!xH'Lf0!v1G;O!$Iz63O2S5MO3S5N!v;5<!v;+4!v;/<O3S5O!v;%P!v;-OO2S5Q!v;-O!uz&hQ1ff4!zp%R!vG3O!vG=4!vG+S!vG&!#3F&4!~`%T!sq0!tv&!su+S5U!#3I+4O1Q!tK%!#3I-V!w63!uy3=!uy+5!uy/=O3S5W!uy%X!uy-WO2S5Y!uy-W!t]&u!um3W!um=5!um+Z!um25!u+%[!um35!um1\!tL$v!ua1]!yo>;!yo/;!yo'^!yo&!v+,?!v++7!v+/?O3!v%%_!v%,!sC+@O3S5`O2S5a!v6-`!y1/8!y1%b!vB3`!vB=8!vB+c!vB28!ue%d!vB38!vB1e!y1,8O1Q!tK%!vN/f!y/4!uN1AO3S5gO2S5h!uN-g!uN/9!uN%!~z4g!uN=9!uN+j!uN29!te%k!uN39!uN1l!uN,9O1Q!tK%!uN/m!xt<?!xt/?!xt'nf0!uq3CO3!v1,g!s>,DO3S5o!ux/<!ux%p!ux3o!ux=<!ux&!uu2<!u4%q!uu3<!#>p8<O1Q!tE%!ur/r!x@5!u5-EO3S5s!u5/=!u5%t!u53s!u5==!u59=!tO%u!u53=!u59=O1Q!tE%!u5/v!x#:C!x#/C!x#'w!x#&!uX-GO3S5x!uX/!xU%!uU1!sU+HO3S5y!ub=@!ub9@!t|%z!ub3@!ub9!s=$!t[$@!w5%{!un3|!w{0!tu4IO3S5}!tu=A!tu9A!t'%~!tu3A!tu9A!tu+A!tu$60!tu261!wc8G!wc/G!wc&62!#6Z'!u@/KO3S63!u@=D!u@9D!tN%4!u@3D!u@9D!u@+D!u@%5!u@36!w5-!tM-E!tM9E!s[%7!tM3E!tM9E!tM+E!z;'!tJ/8!vb6K!vb/K!vb'9f0!tm0G!tm9H!s~%:!tm3H!tm9H!tm+H!tm7;!v7+!t-'!#}:$6<!t-3I!t-9I!t-+I!t-7=!us4O!us/O!us'>f0!tQ,K!sb%?!tQ3L!tQ9L!tQ+L!tQ7@O2!so3M!so9M!so+M!so5!u=2S!u=/!s3$O3!{k/1UfO!t49P!t4+P!t45g01VM!s4$!#@1$YfXfQp+01CfWfMO8!sm$wfQO!$b3&Q!#@H-Y!$_W$g01W`S6A!#GT+ZO3fRfNO!$L5,1wfRO!$hy/R!tg+R!tg%p!$YF&,2AGfX!#ZGJ>!t_,`O3Q1cfLO3S6BQ!$AI,!sI,a!sI$O!#|C+6C!#[2&>Q1UfZ!vd&S6D!sd'!s;$O2!sv01Uf\!sP+E!$jw0S6F!#a84p-0!wq$!s%4!$-S8!$/o'MO1S6GO1S6HO1S6IO2S6J!sR06GO2S6KQ!$0d&YMS6L!s1%Z6!s-&W!$+I&6MQ4NO3!sg'RQ4PO3S6N!$Q+%!$05=HQ6IO1S6OO2S6P!tP1HO2S6Q!s:'N!$0Z,!sh/JO2S6!t@%O3S6S!tB0!$0g,6!#_$,U!s`$!s+-!$0_$5O2S6Uf7g01[5S6!#_K$O4f2!sL07O2S6Wf3Q!sG+O4f1!su66O2S6Xf7!sO,f7!sA&4O2S6YO4O4S6Z!#f/C!$15K]O2S6[!$1C+2!$Im$6\O3S6]Q3c!$1K&^O2S6^!$/O&6_!$0Fe6[!su+`!sua!uH-2]!$Px$6aO2S6!$DI&!|-%c!#nU$6\!tF+d!u=dcQ6b!su+e!sua!u7%mO2S6fg01[SS6!#i[&6[Q6bO3S6h!t;+!$7GB!#k}W6f!$Fc06j!#kOL6fQ6c!#kO-6k!tqYg01\:S6l!sB7f9O6!u9B^!#tu,{O2S6m!uD+n!#t8,!#j%:_!#mT/S6oO8S6pO8!s$,!#j=Li2W4__x4!s4$Wi2X4__x5!s4$Xi2Y4__x6!s4$Yi2Z4__x7!s4$Zi2[4__p!$HL$[!#7Z;1e!$6b$6O2S6qf2O2S6r!$79%5O2S6s!sI&7!{h$!#`w$eQ1Tf8O2S6t!#=N$f7Q1gf8f9O2S6uO3S6vQ11Q1ef8!sl%wQ1Sf5!sK$!|X&xO!t:$yQ11f=!sP$!w1$O!$8^&!t,$zQ11Q6tQ1Sf8!$I{%!#:=0{!#wW1!s+;!#mc1!s+$W!s+$X!s+$Y!s+$Z!s+$[f0Q2z!#=g%_O!#aF/gO3S6|Q1Uf_O1!#X]'g!#?q-p,1xfdf>fCfOfSfWfcfh!#xw$@!xR$!#o#$!#r=$!#rI-Vi2\!$8t$5!s6$\i2]!s6%!#yW$]!#o'A!#?JH6BQ!#>e'6DQ6FQ3wQ1Uf[!#BQ&!$Jx&!#>V'gQ3{Q1cQ3|!#>i-O2Q6E!$Jq+Q40!sD/Q4!#Xx,!#?J$]!#?J'}!xR%6}!#@L/Q45!sM/Q!$J_-!sh%^!sh+~!zC%6~Q!$Jn-Q49!sM/!$J8,!ww+!#E''!sX'<!s@0!sX+!t?%`!sX+!s2$!s\,?Q4@!sG/S70eQ70!#vbG3w!yd,o!#CH%!w;,!sA+pO3S7!wD17!w@+1X!s3,!wH/7!wD9!s{+qO3S7!#sl$S73!wM%73!wM4!sI&!wI3!sm+rO3S74!sm&5!wR%75!wR4!sI&!wN0!sj+sO3S76!wW7!s<'!wS/!s]+tO3S7!#49$Q77!wX2!s?&S78eQ78Q4D!u|9u!w<&S79!uy&9!uy&f;Q4CO1S7:Q43fB!s3$!{-3o!xb+;!sd&;!w]+!#6_7!#G>?6OO1S7!#]j$7=!sG&!#G<'!#E_/S!$p_'4QO2S7>!s~&!s/+!t/,R!#F53S!#GD$7?!#GB2!sd5!tU+!tv%7<O2S7@!t`'L!s+$MQ6Q!#HI'6K!#G/%!tk-A!t,'!s/8!#GH+!s$/!#GQ=6Uf8Q!#GB46W!s=/S7B!#G;36Xf8!#F}%8O2S7CO4f3Q!#G+$!$$`C!$4o\!#Be$eO2S7D!$,dG!#GO$!$Om+7E!#?MD!sw@7DQ3cQ!#Cr'!srC!#GeD!#FgD!#D}D!#CTD!$ST,4z!#Ag-!#AiN!#Aa$!#AY$!#AQ$!#AI&^4__x8!s4$!vD$!s%9!$Qi&1f2O2S7Ff7!#9f%q!$NE%7G!#@?$1gf5f6O2S7H!#@F'6!sR&xf9O2Q6vQ6y!sx,7!zD%I!$Rc-7!#3B$!sI$6u!$9K-8!#AE,9!sJ&Sf9f:O!$Rz&:f;O2f9!#AN2!s+P!#AQN^f0Q1wfqO!#X>&q!#AU0yO3Q1U!sF$!#AR&yO2!$;;'vfNfOfUfafifuf|f}!#AN$A!#AN,Si2_2H8!s2$_i2`3H1!$S;$`!uu&r!$Ru/rO2O2ei2a3H1!s[%ai2b3H17!s3$bi2c3H1!#Aw$ci2d3H1!#B<$!$f0$`i2e3H1!$T~$ei2f3H1!$U#$fi2g3H1!$U$$gi2h3H1!$V'$hi2i2H9!s2$i!tv'j2H!t@%ji2k2H!t?%ki2l2H!t>%l!s+$!$3s:!$3g$\!s+$!#CnAO!t{%!$4M%i2m3RB!{j%mi2n4RBAL!s4$n!$xp$n20010!s#$12!s/&!sF$Ui2o3RB!s3%o!sSEp2NK!s2$p!sREq3Sa!tT%q!sS+1!sS;r3Sa!#Kl$r!sSEs3Sa!s3%s!sSEt2C!$w/$t!sREu3Hr!sS%u!sSEv2!sR&v!sR712?000i2w1!$9X$wi2x3H!u,&xi2y2!s2&y!$8u/!|?'2O2S7JQ1cO4e!sM$!$9J$!#OK$7Q1}Q!%E`4!s:$2DQ2Ef1Q!%E9-2GO!$9;&!$8x1YQ6aO1S7KO2O!#d$$\^!#dm,!$9$8!$8H$!$7p$!%Es$!$7k1!%Ek,!#u~-5!%En+!s[$8Q59O2S7LO!#w-'!$6q9!$69$!$5a$!t@&!$5\0!t@:<!t@-!t57Q!$4w,!$4?$!$3g$!t2&!$3b0!t2:D!t2<!sj$G!s+$I!s+$K!s+$!$2O0!sc%!$2O5!vJ01V!$2+1Q5Lf0Q!$0u$!$0E$5S!s+$!$0@0!sk$!$046!wP1TQ!$-z0!s;$X!s+$Z!s+$!$-C0!sc%!$-C5!s|1[Q!$,=-Q5^f0Q!$+C$5c!s+$!$+10!tz%!$'}5!s|1dQ!$&k-!s9$j!s+$!$&W0!st%!$&K5!st1kQ!$%9+Q!$$l$!#sG&;!#sG%!s}'TQ5oO2!t3-o!t3&!$$^5!t31qQ!$#R+!st-s!st0s!st&!$#E5!st1uQ!#~9&Q!#}l'TQ5x!st0y!st&{!st3y!st2zQ!#|?&!sd-}!sK%!#zs$!sd/}!sd2~Q!#{-$Q!#za$!sd$63!sK&hQ1f!$#g$S7M!sp2!#>k'LO3!sz164Q!#yh$!sV9M!sV47Q68O2Q!#xO$!sV4O!sV4:Q6;!t+%6<Q6=Q6>f0Q6?Q6@g01^1S7NfMfAO!%SX'w!#u/$UfMO1O3Q!#rv-VO3fNfJO!#rv0N!#rv0N!#A^'N!#rv6T!#rvU\!uK$fDO3S7O!xo&!u[%!#RF3]!uv&!#r~'7P!$TC:!#aU;!#o#,!#mJD!#lAD!#klg!#kY'!uS$!#kV17Q!tRDe!#L7d!#j69!#iaQ!u<%7K!$mA07R!tL+!#gZZ!s+$!#Lo5!s+$!#g2<6rQ!#fm,2H!#fm$S7SQ6tQ!#fP$!#fG/!#>z&S7TQ!#e`~!#e`$Z!#K10bO3Q!#{'%!#Ap&!$<i/p,1xf_f=f>fFfJfRf^fc!#e]G!s+$!#HY$!#eCb7OQ!}&,!#aRQd!#4l'!%1w&2HQ1TO3S7UO!#5u&!sT+eO3S7V!#ae%2HQ3|Q7V!~\&Q1X!s3,!#ae/!s;%!$+m%2HO2S7!$\y&!#3R1fO3S7X!sJ&Y!sZ%7Y!#3e/Q45Q!sI&Q1S!t|&!#7q$!s4%XQ6|!sh&Z!#4_$7ZQ!#ak2!sI&Q7U!uY&!#ak-hO3S7[!#7{+!s]'<Q!s<'!s]+!u3/iO3S7\!sG&\!#ak2!s?%S7]eQ7]!%2/1!v_&7We!#a?1!t&+j!wm&S7^!v4&^!s\+:!$^L/!s%2!#_\2@!#a33K!#`],SO3S7_!#_I/`!#_7&`!sr=P!#b#2!#`N+K!$%q+N!#aS%a!#`S1b!t0'b!#`A2!#`9B7CO4f2Q!#_w:!#`X+!#_r~!#_r/_O2S7c!#^L&!#_EdcQ6!$#e,!srC!#:4~!#:4+!#90,!#^{0!#90i!#^q<7G!},%f8f5O3Q!#9$'7T!#AU%7I!#]o-!#^1$6z!#Zq%8!#]t$eQ1g!#]t$!#^8$!#9GI!#9SZ!#]b%e!#C&'e!#9W0m!#9W$e!#9W,m!#]b,jfFfGfQfUf]fifq!#9Q4!#Z~$_!uZ&g!#]M/gO2O2!#Ut$!%G4$!$hj$!%ES$!#\C%!s+$j!s+$k!s+$!#\1L!#\'I!xC$m!s+$!#[GEz3SbA!s3$z!sSE{3Sb!#Zs${!sSE|3Sb!s3%|!#YrD}2Kb!s2$}!sRE~2C!sR%~!sRD303Hr!sS$30!sSE12!sR&1!#[G<!w&$w!sX$!%YL$!#[507JQ7KO4ei322H!ss%!#WA$!#hm$!zD%EQ1RQ5!%~;$!#9t$Uf3O!tA$!#Zk%!%f:$Ef5f4!%}2$1Q!$]d$5U!#:O,!$^t$!#S9$V!}a$lQ1mQ!&+f$!$]h%3Q!&+a-!sQ$[!s+$\!so05!so+]!so35O1Q1u!so0!#Y]%!$E6&7!sc+e!s{08!s>+f!s{3!$YK%!s{011Q5l!sg09!sg+m!sg3!$Wd%!sg,Q!$cp'WQ!#wz$;!#~Y-!s~0<!s~+r!s~3!$Up%!s~-!s_/=!s_+v!s_3!$TB%!s_'!#Xl$!s_+?!s_+|!s_3@O1Q5{!s_,11Q61!sK3AO1Q60!sK&Q!$Yl'gQ1UfCO1Q!#T>$!$H+0!sf/DO1Q65!sf'7NfEfCO!#Rp,E!#Rp$E!#Rp%fGfFfE!#Re1F!#Re0F!#6a'F!#Re6D!%#7`!#L=5!#AF16KQ6S!$CY:NQ6N!$BY5!#@p@5!#z'0W!#@u,!s?&f5!#@hI!#ROFfQ6[O3S7dQ3cQ!$A9'!#SQ`!$A6$f!srK!#RO^7d!#R<,e!t9[!$<z87O6Q6nO7S7f!#S=+o!#A/e!#S,7eQ1g!%J{$S7g!%^'$SQ1T!%K4$1Q1ef5!s<&f2Q7HO2O2S7hQ11f8!sC$!$:A&6!%]>,5!sV%5!$:>5!#@rW!#S;/QO1!}f%QO1!#Rz1Nf=fIfMfS!#@I$;!v8$!%+|[!%+x~!~8>QQ7_!#Kv'i!#Kv&i!sN6!~i+!#LU$!sY&j!sY'j!#LQP6!~_0!s2,!#L[36!#L[~!#L[3!$J#'!#L+Ad!%:z:!#3QV6bQ6!#3QM!~`-!#Kl&!#Kf^Q!y;5!#K9%Ff!$9R&g!$'>$!#Kj%6f4O3Q7h!%<w&d!#Ka-4!}V+t!}L$!$'V&1gf6f7O2f5!}[hY!#KC$U!#;`'U!}_'U!}U$!#K&$Rf>f?fQfZ!}Y5S!to&P!#Jv/PO!#Jv'!#JRL!$#QJ333_H1pB0133i342!$#]$34!#IWC353_H!s3$35!sSE62_H!sR$6!sRE72!$$O$37!#I&>212!$LC$!#HV61Uf2!wL+2O1O1O4ei382Hk!t$$8i392Hq!s2$9!sf$0i3:1!s7%:O;Q!&VV0!&T;$7kf0Q7!$va$!#E#$4!sK6!#FA$!&V=&2m'O2S7m!s;$8!sU6n!s@$:!s;-2S7oQ!&V1'!s8&pO2S7qO2S7rO2S7sO2S7t!&BE%3Q7tQ11Q7lQ7s!s:%!s1&1Q7mQ7r!s:&!s1%1Q7nQ7q!s:&!s1%1Q7oQ7p!s:&!s1%{!#c&&D!#p-+0O3S7u!#8K%3O1g01_B!wk%!vi,3:!sc$D!sf+f0!sX,!w2%S7vQ7u!#cw'51!&XD$f1O2!#TE'1!#c]+pB113:g01`gS7wQ!&Zr'3st'!#=:%4!s9-!vz+x!ux&!wB/!sG0y!wC'!s<,2S7z!wD$!s90{O2S7|O2S7}O2S7~O2g01aBQ7wQ7xQ7~g01b!&-?&3st'Q7vp,2PTf0!%}_$dNg01eU!u%&1O2!t$$f>O8!si$mQ7}f:!s1$yQ7|!%>RI!sr&!%>S$g01fY!tP73Q2u!&KV-g01h:O4g01iA!t^32f1f0f9!s-%O3O;!wu$!$-%07ye!tw$zQ7{!$-6I!tw,G!tw$jI!tw8!tR/5!tR+:p!#SL47ze!#SP&!&V[;1Q1O!tI-1QO3Q5Kg01kkf3f2f1!#LM%!zC%Df3!zc'S8!#PV$Ef!y~$0!%$]'sQ80O1Q1q!#9m$!sb-4!sb,!s9%E!uD$!sb11!{V&!t}9!&Je-6Q5MO3!yz$mVS82!zK-f5f4O4f0!tJ,5!tJ,!&2/$Ef4!tJ1!sM$6!sM,4!sM&5!sM&Q!t017f6O4S85!#SU%Df8!sa,6Q2W!&4}+1D!uG>0!wF2PQ1Ef9O2O!tt':!tM92f;O4!~V-!#3Z'!t8;!t['!t<-S87!t?&8O2S88!tB+9!tB'2WQ1E!s3$!y\287!yA'!tf1!t4%f2!tj$138!tj,20!sf3P!t&'!ud'2=Q2>!s8%!$,Z%7wg01niS89g01okS8:!t4&!&Mf%4!#A+&1Q3!%lg'LO2O2S8;Q1Fg0213S8<g022=S8=g023GS8>!u$'!ww$2S8?f2O2g024RS8@f!$xl$8AQ11g025\S8BQ!tH&!&O3%f3O2S8CQ2cQ5?g026aS8Df2O1Q2pQ5?O1S8EO3S8FO!%#6$eQ1T!#M3+1YQ1aO1S8G!tx%H!$$4'8I!s/%i3;1v!vZ$;i3<1o!s1$<Q7wQ3!&iE$eQ2ZQ3IO2S8J!uw&!t3%0O2S8KQ1S!%X~$!t/%L!#9[%5@g027i!uC+5A!uF'1O2S8MO1S8NO3Q3j!u;&OO3O1S8P!td'=1i!tY$=S8QO2!#LhNp,2ZFf6O1!t|+!tF$!#`['2Z!#E|&!${5,1!#DG$PQ5?Q8DQ1TO!tv$R!#;8-27S8SQ!%XgX!#U{D!$kQ+8T!#IS+l!%W=GS!wV&Q3t!#GB-!w_$x!#FT$!$GV$Ei3>2ZFpB213>!s8$G!#Es@Q7wQ8JQ8Q!#\+a!wZ$9O1Q8S!#UH/!#PP'6S!#[c1!#P$2V!#O\+!$v`1!%]+Y!#X995!$n5B!#uA%!~+$UQ3cQ!$n5'!#[sb!$u4$eQ4ZO3S8VQ3cQ8U!#OVI!yK/!t3?!s}%!&9>+!#P$V!#ZS11f3Q1ef2!$m0'eQ7Ff!$c?%!#4<&eQ7g!&AP0!#O/B!#YX&!#YE,!#Nn$`p,2X!%el%!$O5$E!{7-!#YLT1WQ8LQ2WQ5@Q8RQ5@!#4r'Q1GQ5?Q5@f0!~z%!#5K$WQ1Gg028f!#5=$9eQ8:g02:iS8XQ3n!#5C,2O2!#e{$Y!%%F$3Q1l!s[%;S!&j4$2<Ug02=\!s4&>[g02?9Q!so+8C!sg$35g02?V!&kM$!s{&8On!#Nq&20000Q8Oi3?3segn10!#p,%21113?00!s8/012901Q!#6q$pB013<!ue&8R!s<$S8Yg02@TS8Z!v2-GQ5?p-0f0Q3Mg02A0S8[!s}$3<!s}%!#PB+wQ4?Q8Of0O6Q8[g02AMQ8[f!#44&P!sK$UQ1sQ8YO1e!#7+$8NO1!#3-$2Q8M!#8@T8O1Q!#7F$!#3a%!#7L1!&4yE\!#7cX!$aI-8\!#\0AZQ3gQ4[!#395!tLWeQ3cQ8V!#\~G8V!$:v+3eQ4[!$:n,!~bOS8]!~\/!#AF&f2O2S8^!#Fb%ef1Q7!&N<%7F!$`6$!#s_%!~T;S8_!#?1$f9!|K$8O4!~<4!#:MAO3O6Q8Pei3@2Hi!{B$@!s+$=O4!#CI'8;Q8AQ8Zg02AlS8`Q8?Q8`Q1FQ8<Q8=f0f4O2Q8@f3O1O3i3A1s!sj$Af0Q8>!#M@&!#CV%ag02C5S8b!zT'O6!sp+Q8af3!sq%2!~[$8ZQ1GQ8`!#GY'8`Q1IQ1!&n|&8`O4Q!'&l-8`O!#L9%g02D\!#KV+!sm+!t9&g02EeS8cQ8`Q8`g02F@S8d!sJ$g02F\S8ef0O5f5!t]%4!$u~$013<f0Q3j!sO$p,3FRs!u60!sv&Q!sq&Q8e!sS'O5!vD0Q8Z!sZ'e!t3%<!sm%f0Q8@f5!vh%B1c!tC$B!s<$Q1T!tl$Gd!sF$!tF+!s?%!tu+!s=2!s|%!sE$7!sE%1Q!#G\49!#t2$5?Q8D!~x%E!{T$!%$7,!#G:$!zM'!#Ms$!tM15!tM68@f6O1O3g02I>!u\$W!sE$<Q1Wf!sl$Ti3C4hintn0113B!#6q%3;1013!|\%w!st/7O1f0!us%1WQ1Tf7!#M3%!s3$8!%Al-Tf9!y[&WQ1T!}4&!ur5<O2S8f!uu,0!uu0!#I%%!uu+i3D1z!w\$D!t%1!um30!w4==!w4-!sV&EO3S8g!#K[,!$?N%SQ1T!tJ&S8hO2i3E2HcpB113E!tT$;!tH4!#H\$3Q7w!tI/8fQ!t-$8hQ7w!t1&8f!#4+&Q1gQ8fg02I[S8ig02J;!tm$gO2S8jO1S8kO2!#LE%lg02J[S8mg02K:S8nf0Q8jO2S8oQ!#L9&KRS8p!#L<0!us'>O2Q8if!#=-&3g02LRS8q!t>%f1O3S8r!#^x/=S8s!#LBVC!#Gf1!#q52RQ7?!#|S3!#Gn6!#Gc'!#;XY8\!#Gd:4O6!#F&l!#<J$!#:|'!#F$O!#Ez-1Q3t!#y=,!$%l&TQ4b!#Ef3!#:20[f0Q1SfD!#R?$!s-$x!&E:&5!#:;R!{#$lQ8s!#MbfF!xz'!#|/2!$&X2R!$&t-!y';!$&2/2Q6Y!#vc-Wf4!#N,|6!#N,B!#Ag$!#Lv'!#uPEf!#NDh8U!$W\%^!#NAq!t0%8V!&-y,!%LZ$8t!t@%!#N\1!#w`Y[i3F4__p!#lx$F!yA611f4Q!#C8%f6Q1ef4!#O&,1gf2f4!#w2$Q4c!#6S%4d!u#,!#O6<!#O<<!#wE$[pB113F!#OH%eQ1TfGO!$Um0LfG!||$Efm!#OV,:!}'4!#OVT8leQ8mQ8o!s+&!#Lj%!#8,9@O2S8u!#80/Q!#7v%13@f1Q8nQ4I!#9#%vQ2!vx%!sb%?O2S8w!s7$!#P]/!#\e'0O1O1Q8Wg02M0S8xQ8:!s='2!#Nq30Q!#\~$013D!#Qe0!#Qb28WQ!sr'Q8u!ssC<Q2u!ss%!#n5%!s]$wO1!#NN&@Q8w!#4b64Q8v!#=h&kO2S8yQ38Q8m!{E$nQ8iQ1Sg02N9S8zQ4IQ1T!&wn&TO2Q8jQ8k!s7&8kO2O<f3O4Q8y!#5c6g02N[S8{Q8jO!#?7&!#=Y$!#;e+H!#Og$8]Q!#Jg'I!wM$G!#Jg5Fi3G5cstr1!s;$!#7a/i3H3Hi0!s?$H!yW5O3O6Q1gQ8w!u?$g02O@!vN%6!yb;8wQ8i!&`-%O1O3S8|!wF$e!sW'|Q!#>o&Q4IO3O3e!wa$@!za$nQ4H!#CL$j!#>u84!sJ&4O1!&a>+!w`$gQ8i!%{m$!}k+!#3v,}!wv5Q8z!sp'!{-$f0!sW,pB012?S8~!s{&O1g02Oa!tr$m!#3Z%4HQ8i!s%$~g02PFf4!tP'!xX&!s`%2O<!tx'!t-'!y2'!t<'!x~'}Q8{!$F3$!xd%i!$F[%!#AcAJ!#Ac-!#Ub3!#;=5!s<'3U!#AX-O4!#AfO!#@]D!$i{'!#:De6\Q!#9&$gQ8t!s}3!#<_93O6!#9II!#Ay&8K!ya%f!y\8f3!#8D9[!#L#$!#6Y=KO2!{}$H!&#k%!#6[%!{o+!s>%3O3Q8if;O1f5f6!~%7!}x5!}q;p!#Uh,f0O1n0112=0102011112!s;$p!#V52!#HwY!z44!y]&!y[,!#\^[3k!#[8G!#mp%_!x4$GO2!#Az,!xl9Q8hf0!w#4!#YkB4!vJ$Ef:f1f5O7f:f!&L]&T!y_$P!vt%!#a0+!w+'2Un2002!#S+$010101!#V716!#Q'<8!#U9-7!#RB/!#?8$7O2Q1Sf7!#U@1!t{$B!#U6&1f0Q2u!#Q#$!t<$2!ty&U!uw$E!s+1013Ei3I2Ho!s2$I!s+$;!s+$<!#Se%9Q!#y1,!'3a-!#y84!'4>/O2Q!#w:&pB1!s|$113<O2e!s}1Q1U!#zW&1hQ1f!s3&O1S90!t2790!t&%A!vd4!sp,!#]<$FO4Q!#xp+!tY9!#|q5!sj%!%4t$38!s+$9f:f0f1f8O!$+O$U!s<&9f0f7O!$84$U!$9-B!&Cd$!$'1$3!$'1?5!&:H54O2!$'r-4!sg@6!sg65O2O3Q!$&T$sQ86!sg@9!sg088O3g02Pj!$/|,!vO$f:f9Q8bf:O1f<f:!v-&4!v0'i3J2N!y|%J!v<60!v<-!|a$!sD-21100!$<D$!zj$<!wT/!sX$!{^%:Q7{eO4!s$'i3K5Hconc!s[$Ki3L3S!$>{%Li3M3GR!s3%M!$={DN3A!sS&N!sSEO3GL!sS%O!sSEP3CX!sS%P!sSC!sL$!$?x?!$AZ$Q3MR!#D#$Qi3R5ATOPR!s5$Ri3S2LG!s2$Si3T3RI3!s3$Ti3U3RI2!s3$Ui3V3RI!sh%Vi3W2RI!s2$Wi3X2WG!tU$Xi3Y2WA!s2$Y!ta'1!$c3;Z2DJ!sR$Z!sRE[2WR!sR$[!sRE\2RS!sR$\!$B[AUi3]2S!$C[$]i3^2G!t2%^!whE_2A!sR%_!sRE`2GL!sR$`!sREa2CX!sR$a!sREb2WF!sR$b!xmCo").
Qed.

(* unused in this slice, removed at assembly: rticks_ok_new_region *)

(* unused in this slice, removed at assembly: rptrs_in_new_region *)
End NEWREGION.

(* ====================================================================== *)
(** ** §4 Dropping a region again (the big path's failure munmap): nothing
    points into it, no group or area lives there; memory may have changed
    only inside it (and in places the caller re-establishes separately). *)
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
Proof. reflexivity. Qed.
Lemma rdr_lookup_inv q rq : (s_regions st') !! q = Some rq -> q <> rid /\ (s_regions st) !! q = Some rq.
Proof.
  intros H. rewrite rdr_regions in H. destruct (N.eq_dec q rid) as [->|NE].
  - rewrite lookup_delete_eq in H. discriminate.
  - rewrite lookup_delete_ne in H by congruence. auto.
Qed.
Lemma rdr_lookup_old q : q <> rid -> (s_regions st') !! q = (s_regions st) !! q.
Proof. intros. rewrite rdr_regions. rewrite lookup_delete_ne by congruence. reflexivity. Qed.
Lemma rdr_conc q : fst q <> rid -> conc st' q = conc st q.
Proof. intros. unfold conc, get_region. rewrite rdr_lookup_old by assumption. reflexivity. Qed.
Lemma rdr_shadow q : q <> rid -> get_shadow st' q = get_shadow st q.
Proof. intros. unfold get_shadow. unfold st', drop_region. cbn [s_shadow set_shadow set_regions]. rewrite lookup_delete_ne by congruence. reflexivity. Qed.

Lemma rmrep_drop_region : rmrep st' m'.
Proof.
  pose proof MR as (WF & CX & GL & AR & GR & SH). pose proof WF as (RS & WR & DJ & WA & WG).
  assert (Hconc : forall q, (fun q => q <> rid) (fst q) -> conc st' q = conc st q) by (intros q Hq; apply rdr_conc; exact Hq).
  destruct (WR rid r Hr) as (B0 & _ & RL0 & BC & RFr). atop_facts.
  assert (OTHER : forall q rq, (s_regions st) !! q = Some rq -> q <> rid ->
            r_base rq + round_up_pg (r_len rq) <= lr_lo r \/ r_base r + round_up_pg (r_len r) <= lr_lo rq)
    by (intros q rq Hq NE; exact (DJ q rq rid r Hq Hr NE)).
  split; [|split; [|split; [|split; [|split]]]].
  - (* rregions_wf *)
    split; [exact RS|]. split; [|split; [|split]].
    + intros q rq Hq. destruct (rdr_lookup_inv q rq Hq) as [_ H]. exact (WR q rq H).
    + intros q1 r1 q2 r2 H1 H2 NE. destruct (rdr_lookup_inv _ _ H1) as [_ H1']. destruct (rdr_lookup_inv _ _ H2) as [_ H2']. exact (DJ _ _ _ _ H1' H2' NE).
    + intros a ar Ha. destruct (WA a ar Ha) as (ra & Hra & REST).
      destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _). destruct (P9 a ar Ha) as [Pa _].
      exists ra. rewrite rdr_lookup_old by exact Pa. auto.
    + intros b gh Hb. destruct (WG b gh Hb) as (rb & Hrb & REST).
      destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P10). destruct (P10 b gh Hb) as [Pb _].
      exists rb. rewrite rdr_lookup_old by exact Pb. auto.
  - (* ctx: cells unchanged (restricted ext), memory agrees on the statics *)
    eapply (rmrep_ctx_extP st st' _ PT Hconc eq_refl).
    destruct CX as (C1 & C2 & C3 & C4 & C5 & C6). unfold rmrep_ctx.
    assert (L1 : length (actives st) = 48%nat) by (unfold actives; rewrite map_length, seq_length; reflexivity).
    assert (L2 : length (usages st) = 48%nat) by (unfold usages; rewrite map_length, seq_length; reflexivity).
    assert (L3 : length (unmap_seqs st) = 32%nat) by (unfold unmap_seqs; rewrite map_length, seq_length; reflexivity).
    assert (L4 : length (bouncess st) = 32%nat) by (unfold bouncess; rewrite map_length, seq_length; reflexivity).
    pose proof (round_up_pg_ge (r_len r)). pose proof (lr_lo_ge r).
    assert (DD : ((r_base r + round_up_pg (r_len r) <= AddrP.img_lo \/ AddrP.seg2_lo <= r_base r) /\ (r_base r + round_up_pg (r_len r) <= AddrP.seg2_lo \/ AddrP.img_hi <= r_base r)) \/ round_up_pg (r_len r) = 0).
    { destruct (Z.eq_dec (round_up_pg (r_len r)) 0); [right; lia| left; apply rreserved_disjoint2; [exact RFr| lia]]. }
    assert (AGC : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc.MallocKit_B.agree_on m m' RLIBC 0x418).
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
    assert (DD : ((r_base r + round_up_pg (r_len r) <= AddrP.img_lo \/ AddrP.seg2_lo <= r_base r) /\ (r_base r + round_up_pg (r_len r) <= AddrP.seg2_lo \/ AddrP.img_hi <= r_base r)) \/ round_up_pg (r_len r) = 0).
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
    pose proof (rarea_lr_lo st a ar ra WF Ha Hra). atop_facts.
    assert (NE : fst a <> rid) by (destruct PT as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _); exact (proj1 (P9 a ar Ha))).
    pose proof (OTHER _ _ Hra NE). pose proof (lr_lo_ge r). pose proof (lr_lo_ge ra).
    assert (AGA : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc.MallocKit_B.agree_on m m' (conc st a) 4096).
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
    pose proof (OTHER _ _ Hrb NE). pose proof (lr_lo_ge r). pose proof (lr_lo_group rb Kb). atop_facts.
    destruct (GR b gh Hb) as (w8 & R & Hw8). exists w8. split; [|exact Hw8].
    eapply rrw_cells_agree; [exact R|]. intros a0 Ha0. cbn in Ha0. apply AG; [lia| lia|].
    right; right; right; right. exists (fst b), rb. split; [exact Hrb|]. lia.
  - intros q rq Hq Hk. destruct (rdr_lookup_inv q rq Hq) as [NE H].
    eapply rshadow_rep_ext; [apply rdr_shadow; exact NE|].
    destruct (WR q rq H) as (Bq & _ & _ & BCq & _). atop_facts.
    pose proof (OTHER _ _ H NE). pose proof (lr_lo_ge r). pose proof (lr_lo_group rq Hk).
    assert (AGR : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc.MallocKit_B.agree_on m m' (r_base rq) (round_up_pg (r_len rq))).
    { intros a0 Ha0. apply AG; [lia| lia|]. right; right; right; right. exists q, rq. split; [exact H|]. lia. }
    destruct (SH q rq H Hk) as [HWr HB]. split.
    + eapply rwr_at_agree; eauto.
    + intros o v Ho Hc. destruct (HB o v Ho Hc) as [Bt Hv]. split; [|exact Hv].
      eapply rbytes_at_agree; [exact Bt|]. cbn. eapply agree_on_sub; [exact AGR| lia| lia].
Qed.

Lemma rticks_ok_drop_region : ticks_ok st -> ticks_ok st'.
Proof.
  intros [T1 T2]. split.
  - intros q sh u hl ch Hq Hu Hin. unfold st', drop_region in Hq. cbn [s_shadow set_shadow set_regions] in Hq.
    destruct (N.eq_dec q rid) as [->|NE]; [rewrite lookup_delete_eq in Hq; discriminate|].
    rewrite lookup_delete_ne in Hq by congruence. exact (T1 q sh u hl ch Hq Hu Hin).
  - intros q sh pg t Hq Hp. unfold st', drop_region in Hq. cbn [s_shadow set_shadow set_regions] in Hq.
    destruct (N.eq_dec q rid) as [->|NE]; [rewrite lookup_delete_eq in Hq; discriminate|].
    rewrite lookup_delete_ne in Hq by congruence. exact (T2 q sh pg t Hq Hp).
Qed.
End DROPREGION.

(* ====================================================================== *)
(** ** §5 A NEW group header record ([put_group] at a key not yet present) *)
Lemma rmrep_put_group_new : forall st m b g ai r (w8 : byte),
  rmrep st m -> (s_groups st) !! b = None ->
  (s_regions st) !! (fst b) = Some r -> r_kind r = RKGroup -> 0 <= snd b -> snd b + 16 <= round_up_pg (r_len r) -> snd b mod 16 = 0 ->
  rw_cells psegs m (conc st b) [C8 (pw st (Some g)); C1 w8] -> Z.land (bv_unsigned w8) 31 = Z.land ai 31 ->
  rmrep (put_group b (Some g) ai st) m.
Proof.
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

(* ====================================================================== *)
(** ** §7 ctx.mmap_counter store *)

Lemma rmrep_set_mmap_counter : forall st m v,
  rmrep st m -> 0 <= v < 2^32 ->
  rmrep (upd_ctx (set_mmap_counter v) st) (write_to_mem m (wa (RCTX + 12)) (le4 (wz v))).
Proof.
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
    unfold rctx_head_cells, rsecw, ctx in *. cbn [s_ctx upd_ctx set_mmap_counter c_secret c_init_done c_mmap_counter c_free_meta_head c_avail_meta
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

End CANSEC1.
