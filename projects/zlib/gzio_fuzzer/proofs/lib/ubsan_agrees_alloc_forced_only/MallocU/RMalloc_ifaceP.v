(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/MallocU/RMalloc_ifaceP.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free MallocHINV MallocFacts_A Malloc_iface InitMem F_malloc_top Malloc_ifaceP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.MallocU Require Import RMallocRep RMallocTree RMallocKit_B RMalloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MallocFacts_inv2.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMalloc_ifaceP () := KReplay.lz_vm "#$D$C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t6y;!t6-!t0q:!s,%Tree3memI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!tm>Z!tHI1C!u{@;bv_unsigned!tW>t!u682eq00!s@29Datatypes6option!w&/!sH:2!xtj3Lib4Step8rw_cells!t#n5Image5usegs!uH<4list02I!tEnCells4cell00K!s~y4!y:A7Z_to_bv!zK@1!tjz2!w2B!tF{!s~{5!uF<3nat!ue>!sE$1C!sE+5Lists7ListDef6repeat!{Vj1P3Rnd8rr_guard!|Tn3Mem7mem_inv!s}j4Spec!#8O%5mini!u|k7!sz%U:R!s/%Rep<ref_reservedI!u6u6mstate00!#<hqInitMem?!#5n&_recastC!#7@;lengthK!#</C!#9UAD!#3A%_obligation_1!we}?rctx_head!#8Mo!vd<image!#=W<3ad!#<C<6of_na!#<G,!#6S50I4!sd&9micromega:ZM!s1';!sy%!uO$!#<w=!#6#$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#;Y=!v>$!t8J5!t8E3!wo<8B!uq&C!z`@CZ!sT$Checker_soundK!#Dy:1!xf=bool!#Dw=!sF%1!tZA=!tZ0C!{V<4find!#3@x:rw_bytes_b!}D@1!#3<;>pow_pos_nonneg!#4%<pow!#I&74True!#K;=:pow!t'&!y6E7!x:83a!};%!tL<1C!#B:r8!#76$wf!t$t;!t$%!w|$I!#Bz?0!tJt:!tJ%size!#BanArr4u64!#;dq9!#<t'2wz!t%{5zero!u/|>ctx_tail!#>|%!{$75proj1!#Ao;3app!tmq=!s,%_ifaceP<!#?b'!t7m!#B#&=R!t9/5RHEAP!#Hrn4Prog7ps_!#Hrm!t#,9!#He&Z!wFq<!s,%Blocks5block!#F?|:RAUXV_CELL!#;m9x!#;m3!s@,!#D]+7Sorting;Permutation!s2/!#4[k!#N;/strip!xGt4ps_m!w9}5rmre!}jr!#bf%HINV9HINV_from!v7t6ps_brkC!xc?@!s2-_refl!#5'78eq_ind_r!#B`<prod!yLl!wM'>!#3x/P=!}y+_refK!vNtPState!#@%3!u\31!wpo5Stdio;stdout_!#WD~ep;rregion!#A?m!t469!|?$_ctx!t2}=!t2%globa!#Tuk!vP8!t6$area!t4~<!uD&roup!t5~!t5&sha!#pgl!#8--:s!#^9+!|P+!#pE50!#^Wv!{@%00C3!#\^$4base6lookupI!s:'gma!s'%00!#]-&7n!tn%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!vnv9s_!}f&!#p0C1!tMv6r_base!#]7<modulo!#>gvr_len!t#v;round_up_pg!t,j3Lib7Ceiling=!sD%c!s4%!u6xanges_free!#=?73no!#w19or!#g[r!#N4,lr_lo!~4v4area!#Ebw4aptr!~I+decid!~I$prod_!~g&!#3$2Z!#3$;>!s]$!#3'3!#3I,Z!sD-!uDu7s!#:A%!#Q,;f!#l;=3sn!#njv5rkind!x+x6r_kindK!u'|3!{3wghdr!v,x8s!#>z&!~Y76!#I3$!#;_/5empty!#:k/:gmap_!s>08fin_maps<!#;&$_!s\59!s\$fmap!s=0B!s=$partial_alter!s]6o!s]3!tR%merge!t47old!#<n5finmap!#5L75False00!v689!sC$_!#fKl!#^{&6u64arr!#6lz7active!#]|{6usages!v3r5u8!v2~:unmap_seq!v5|8bounces!#Hor!#RB1C!yS%_of_!#`Y&'!z}23Nat3mul!whrA!wh$!tG/!vi{2b8!vcr!#Q5/area_!#ZRl!#_m6rgroup!t3~Rep;r!#Nh$_!#\m~>!#\m'_init".
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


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
Lemma rregion_addr_facts : forall st m rid r,
  rmrep st m -> (s_regions st) !! rid = Some r ->
  4096 <= r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x63000 <= r_base r).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m rid r (WF & _) Hr. pose proof WF as (_ & WR & _).
  destruct (WR rid r Hr) as (RB0 & RBAL & RL0 & RBC & RFr).
  split; [|split; [exact RBAL| split; [exact RBC| intros Hn; exact (rreserved_disjoint1 _ _ RFr Hn)]]].
  clear RFr. Z.div_mod_to_equations. lia.
Qed.

Lemma rblock_inside st LB m blk :
  MFACTS_g (resv:=ref_reserved) st LB -> rmrep st m -> In blk LB ->
  exists r g idx, (s_regions st) !! (fst (blk_slot blk)) = Some r /\ r_kind r = RKGroup
    /\ (s_slots st) !! (blk_slot blk) = Some (g, idx)
    /\ r_base r <= blk_addr blk /\ blk_addr blk + blk_size blk <= r_base r + round_up_pg (r_len r)
    /\ 0 <= blk_size blk
    /\ 4096 <= r_base r /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling
    /\ (r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x63000 <= r_base r).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros MF MR IN.
  pose proof (proj1 (List.Forall_forall _ _) (mf_blocks _ _ MF) blk IN) as [BS BR BZ].
  destruct BS as (g & idx & SL & _ & _ & IDX & (off & OFF0 & EA & FIT)).
  destruct BR as (r & Hr & Hk).
  pose proof (mf_slots _ _ MF (blk_slot blk) g idx SL) as (b & Hm & Efst & Esnd & _).
  change (get_meta_rec (strip st) g) with (get_meta_rec st g) in Hm, Esnd.
  pose proof (mf_gmeta _ _ MF g b Hm) as FG. change (get_meta_rec (strip st) g) with (get_meta_rec st g) in FG. cbv zeta in FG.
  destruct FG as (_ & _ & _ & LI & _ & _ & _ & _ & (r' & Hr' & _ & B0 & _ & SPAN) & S16 & _).
  change (s_regions (strip st)) with (s_regions st) in Hr'. rewrite <- Efst in Hr'. rewrite Hr in Hr'. inversion Hr'; subst r'. clear Hr'.
  pose proof (rregion_addr_facts st m _ r MR Hr) as (R4 & _ & RC & RI1).
  exists r, g, idx. split; [exact Hr|]. split; [exact Hk|]. split; [exact SL|].
  pose proof (round_up_pg_ge (r_len r)) as RU.
  rewrite (conc_region' st (blk_slot blk) r Hr) in EA.
  unfold sstart_of in Esnd, SPAN. rewrite Hm in Esnd, SPAN. cbn [default from_option id snd] in Esnd, SPAN. unfold UNIT, IB in *.
  assert (SK : 0 <= get_stride (get_meta_rec st g) * idx) by (apply Z.mul_nonneg_nonneg; lia).
  assert (SKL : get_stride (get_meta_rec st g) * idx + get_stride (get_meta_rec st g) <= get_stride (get_meta_rec st g) * (m_last_idx (get_meta_rec st g) + 1)).
  { rewrite Z.mul_add_distr_l, Z.mul_1_r. apply Z.add_le_mono_r. apply Z.mul_le_mono_nonneg_l; lia. }
  rewrite Esnd in EA. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  assert (RP : 0 < round_up_pg (r_len r)) by lia. specialize (RI1 RP). lia.
Qed.

Lemma RHEAP_blocks_nodup_proof : forall s LB m, RHEAP s LB m -> List.NoDup (map blk_id LB).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros s LB m (st & LB0 & HP & _ & _ & [_ AR]). pose proof (mf_nodup _ _ (MallocFacts_inv2.areach_facts_proof _ _ AR)) as ND.
  eapply Permutation_NoDup; [apply Permutation_map; exact HP|].
  clear -ND. induction LB0 as [|b LB0 IH]; cbn in *; [constructor|].
  inversion ND; subst. constructor; [|apply IH; assumption].
  intros HI. apply H1. apply in_map_iff in HI. destruct HI as (b' & E & HI'). apply in_map_iff. exists b'. split; [|exact HI'].
  unfold blk_slot, blk_id in *. rewrite E. reflexivity.
Qed.

Lemma RHEAP_block_range_proof : forall s LB m b, RHEAP s LB m -> In b LB -> rblock_range (blk_addr b) (blk_size b).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros s LB m b (st & LB0 & HP & _ & MR & [_ AR]) HIN. pose proof (MallocFacts_inv2.areach_facts_proof _ _ AR) as MF.
  assert (IN0 : In b LB0) by (eapply Permutation_in; [apply Permutation_sym; exact HP| exact HIN]).
  destruct (rblock_inside st LB0 m b MF MR IN0) as (r & g & idx & Hr & Hk & SL & LOB & HIB & BZ & R4 & RC & RI1).
  pose proof (proj1 (List.Forall_forall _ _) (mf_blocks _ _ MF) b IN0) as [BS BR _].
  destruct BS as (g' & idx' & SL' & _ & _ & _ & (off & OFF0 & EA & FIT)). rewrite SL in SL'. inversion SL'; subst g' idx'. clear SL'.
  pose proof (mf_slots _ _ MF (blk_slot b) g idx SL) as (bb & Hm & Efst & Esnd & IDX).
  change (get_meta_rec (strip st) g) with (get_meta_rec st g) in Hm, Esnd, IDX.
  pose proof (mf_gmeta _ _ MF g bb Hm) as FG. change (get_meta_rec (strip st) g) with (get_meta_rec st g) in FG. cbv zeta in FG.
  destruct FG as (_ & _ & _ & LI & _ & _ & _ & _ & (r' & Hr' & _ & B0 & B16 & SPAN) & S16 & SMOD & _).
  change (s_regions (strip st)) with (s_regions st) in Hr'. rewrite <- Efst in Hr'. rewrite Hr in Hr'. inversion Hr'; subst r'. clear Hr'.
  pose proof MR as (WF & _). pose proof WF as (_ & WR & _). destruct (WR _ _ Hr) as (RB0 & RAL & _ & RC' & RF).
  unfold sstart_of in SPAN. rewrite Hm in SPAN. cbn [default from_option id snd] in SPAN. unfold UNIT in SPAN, S16.
  assert (32 <= round_up_pg (r_len r)) by nia.
  unfold rblock_range. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. split; [lia|]. split; [|lia].
  rewrite EA. rewrite (conc_region' st (blk_slot b) r Hr). rewrite Esnd. unfold sstart_of. rewrite Hm. cbn [default from_option id snd].
  replace (r_base r + (snd bb + UNIT + get_stride (get_meta_rec st g) * idx) + UNIT * off)
    with (r_base r + snd bb + 16 + get_stride (get_meta_rec st g) * idx + 16 * off) by (unfold UNIT; lia).
  apply (mod16_slot (r_base r) (snd bb) (get_stride (get_meta_rec st g)) idx off); try assumption; lia.
Qed.

Lemma RHEAP_blocks_disjoint_proof : forall s LB m b1 b2,
  RHEAP s LB m -> In b1 LB -> In b2 LB -> blk_id b1 <> blk_id b2 ->
  blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros s LB m b1 b2 (st & LB0 & HP & _ & MR & [_ AR]) I1 I2 NE. pose proof (MallocFacts_inv2.areach_facts_proof _ _ AR) as MF.
  assert (IN1 : In b1 LB0) by (eapply Permutation_in; [apply Permutation_sym; exact HP| exact I1]).
  assert (IN2 : In b2 LB0) by (eapply Permutation_in; [apply Permutation_sym; exact HP| exact I2]).
  destruct (decide (blk_slot b1 = blk_slot b2)) as [ES|NS].
  - exfalso. apply NE. pose proof (mf_nodup _ _ MF) as ND.
    clear -ND IN1 IN2 ES. induction LB0 as [|b LB0 IH]; [destruct IN1|]. cbn in ND. inversion ND; subst.
    destruct IN1 as [->|IN1], IN2 as [->|IN2]; [reflexivity| | | apply IH; assumption].
    + exfalso. apply H1. rewrite ES. apply in_map_iff. exists b2; auto.
    + exfalso. apply H1. rewrite <- ES. apply in_map_iff. exists b1; auto.
  - destruct (N.eq_dec (fst (blk_slot b1)) (fst (blk_slot b2))) as [EF|NF].
    + exact (mf_blocks_disjoint _ _ MF b1 b2 IN1 IN2 EF NS).
    + destruct (rblock_inside st LB0 m b1 MF MR IN1) as (r1 & g1 & i1 & Hr1 & Hk1 & _ & LO1 & HI1 & _).
      destruct (rblock_inside st LB0 m b2 MF MR IN2) as (r2 & g2 & i2 & Hr2 & Hk2 & _ & LO2 & HI2 & _).
      pose proof MR as (WF & _). pose proof WF as (_ & _ & DJ & _).
      pose proof (lr_lo_group r1 Hk1). pose proof (lr_lo_group r2 Hk2).
      destruct (DJ _ _ _ _ Hr1 Hr2 NF); lia.
Qed.


Lemma rrepfoot_where st m a : rmrep st m -> rrepfoot st a ->
  a < alloc_ceiling /\ (RCTX <= a < RCTX + 928 \/ RMLOCK <= a < RMLOCK + 4 \/ RLIBC <= a < RLIBC + 0x38
                        \/ RGOT_SSP <= a < RGOT_SSP + 8 \/ RSSP_GUARD <= a < RSSP_GUARD + 8 \/ a < 0x10000 \/ 0x63000 <= a).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros MR RF. pose proof MR as (WF & _). pose proof WF as (_ & WR & _).
  destruct RF as [R1|[R2|[R3|[R4|[(ak & ar & Hak & Rak)|[(b & gh & Hb & Rb)|[(q & rq & v & Hq & Kq & Rq & Cq)|[R8|R9]]]]]]]];
    unfold RCTX, RMLOCK, RLIBC, RNEED_LOCKS, RPAGE_SIZE, RGOT_SSP, RSSP_GUARD, OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  - lia. - lia. - lia. - lia.
  - destruct (rarea_conc st ak ar WF Hak) as (ra & Hra & Ca & Sa0 & Sa1 & _ & NK & RB0 & RBAL & RBC).
    destruct (WR _ _ Hra) as (_ & _ & _ & _ & RFa). pose proof (rreserved_disjoint1 _ _ RFa) as D. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    pose proof (round_up_pg_ge (r_len ra)). lia.
  - destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & _ & RB0 & RBC).
    destruct (WR _ _ Hrb) as (_ & _ & _ & _ & RFb). pose proof (rreserved_disjoint1 _ _ RFb) as D. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    pose proof (round_up_pg_ge (r_len rb)). lia.
  - destruct (WR _ _ Hq) as (_ & _ & _ & RC & RFq). pose proof (rreserved_disjoint1 _ _ RFq) as D. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia.
  - lia. - lia.
Qed.

Lemma RHEAP_frame_proof : forall s LB m m' W,
  RHEAP s LB m -> munch W m m' -> wmono usegs m m' -> Forall (rclient_write_ok LB) W -> RHEAP s LB m'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros s LB m m' W (st & LB0 & HP & Hst & MR & HI) MU WM FW. exists st, LB0. split; [exact HP|]. split; [exact Hst|].
  split; [|exact HI].
  destruct HI as [_ AR]. pose proof (MallocFacts_inv2.areach_facts_proof _ _ AR) as MF.
  pose proof MR as (WF & _). pose proof WF as (RS & WR & DJ & WA & WG).
  eapply (rmrep_transport_unowned st m m' W MR MU WM).
  intros lo hi a Hin Ha RF.
  pose proof (proj1 (List.Forall_forall _ _) FW _ Hin) as CW. cbn [fst snd] in CW.
  destruct (rrepfoot_where st m a MR RF) as [AC AW].
  destruct CW as [CW|[CW|(b & Hb & B1 & B2)]]; cbn [fst snd] in *.
  - unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia.
  - unfold RMLOCK, RLIBC, RCTX, RERRNO, RATP, RGOT_SSP, RSSP_GUARD, OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia.
  -
    assert (INb : In b LB0) by (eapply Permutation_in; [apply Permutation_sym; exact HP| exact Hb]).
    destruct (rblock_inside st LB0 m b MF MR INb) as (r & g & idx & Hr & Hk & SL & LOB & HIB & BZ & R4 & RC & RI1).
    destruct RF as [R1|[R2|[R3|[R4'|[(ak & ar & Hak & Rak)|[(b' & gh & Hb' & Rb)|[(q & rq & v & Hq & Kq & Rq & Cq)|[R8|R9]]]]]]]].
    + unfold RCTX in R1. lia.
    + unfold RMLOCK in R2. lia.
    + unfold RNEED_LOCKS in R3. lia.
    + unfold RPAGE_SIZE in R4'. lia.
    + destruct (rarea_conc st ak ar WF Hak) as (ra & Hra & Ca & Sa0 & Sa1 & _ & NK & _).
      assert (NEr : fst ak <> fst (blk_slot b)) by (intros E; rewrite E, Hr in Hra; inversion Hra; subst; congruence).
      pose proof (rarea_lr_lo st ak ar ra WF Hak Hra). pose proof (lr_lo_group r Hk).
      destruct (DJ _ _ _ _ Hra Hr NEr); lia.
    + destruct (rgroup_conc st b' gh WF Hb') as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & _).
      destruct (N.eq_dec (fst b') (fst (blk_slot b))) as [E|NEr].
      * rewrite E, Hr in Hrb. inversion Hrb; subst rb.
        pose proof (mf_hdr_clear _ _ MF b' gh b r Hb' INb (eq_sym E) ltac:(change (s_regions (strip st)) with (s_regions st); rewrite E; exact Hr)) as HC. rewrite Cb in Rb. lia.
      * pose proof (lr_lo_group rb Kb). pose proof (lr_lo_group r Hk). destruct (DJ _ _ _ _ Hrb Hr NEr); lia.
    + destruct (N.eq_dec q (fst (blk_slot b))) as [->|NEr].
      * rewrite Hr in Hq. inversion Hq; subst rq.
        destruct (mf_blk_unknown _ _ MF b r INb Hr a ltac:(lia)) as [h Hh]. rewrite Hh in Cq. discriminate.
      * pose proof (lr_lo_group rq Kq). pose proof (lr_lo_group r Hk). destruct (DJ _ _ _ _ Hq Hr NEr); lia.
    + unfold RGOT_SSP in R8. lia.
    + unfold RSSP_GUARD in R9. lia.
Qed.


Lemma reservedZ_ref : reservedZ usegs = ref_reserved.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). vm_compute. reflexivity. Qed.

Lemma u64arr_of_rw_cells' : forall m A n bs k, rw_cells usegs m A [CB n bs] -> bs = u64s (repeat (wz 0) k) -> (n = 8 * k)%nat ->
  u64arr usegs m A (repeat (wz 0) k).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros m A n bs k [[Hwf HB] HW] -> Hn. cbn [cells_bytes cbytes app] in HB. rewrite app_nil_r in HB.
  split; [exact HB|]. cbn [cells_size csize] in HW. rewrite repeat_length. replace (8 * Z.of_nat k) with (Z.of_nat (n + 0)) by lia. exact HW.
Qed.

End WithCeiling0.
Ltac rimg_chunk NONE m A cs H :=
  let bs := eval vm_compute in (cells_bytes cs) in
  let nbs := eval vm_compute in (Z.of_nat (length bs)) in
  assert (H : rw_cells usegs m A cs);
  [ apply (rw_cells_recast usegs m A [CB (length bs) bs] cs);
    [ apply (rw_cells_image0 usegs m A bs);
      [ intros a Ha; apply NONE; change (Z.of_nat (length bs)) with nbs in Ha; lia | vm_compute; reflexivity | lia | change (Z.of_nat (length bs)) with nbs; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  | ].

Section WithCeiling1. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma RHEAP_init_proof : forall (m : mem) (auxv : word),
  (forall a : word, 0x62468 <= bv_unsigned a < 0x62810 -> m a = None) ->
  rw_cells usegs m 0x623f8 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)] ->
  rw_cells usegs m 0x62400 [C8 auxv; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 0);
                            C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)] ->
  rw_cells usegs m 0x30df8 [C8 (Z_to_bv 64 0x623d8)] ->
  rw_cells usegs m 0x623d8 [C8 rr_guard] ->
  mem_inv usegs m ->
  RHEAP (ps_init (reservedZ usegs)) [] m
  /\ rw_cells usegs m RAUXV_CELL [C8 auxv].
Proof. ltac2:(KReplay.run1z (kr_t_RMalloc_ifaceP ()) [] "#&$yp%1p%2p%3p%4p%5p%6p'2g0000p,4CE__O1g001X!s4/3:g004WS10g005:S11g005XS12Q!s%1g006=S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q1:g006bS1;g007=S1<g007YS1=!sw/87S1>!s4$>Q!s/&2!s5'!s/2!s2%!tL&?!s,%@!s,%AO1S1BO1!s$%S1C!s,%D!s8'!s5%Eg008\S1FQ19f0O2S1GO2S1Hg009FS1IQ1GQ!tl-!tL4!s;/A!t%/!s$1S1JO2O2g009bS1Kg00:<S1LQ10Q11Q!vQ%MO1S1NO1f3f1!wK$:^S1OQ1NO1O3pB1000i201apB1120g00;@S1Pg00<YS1Qf2!tv1>!s%72Q!v0,O1S1R!s1,S!s/'Tg00>0S1Ug00>PS1Vg00?hS1Wg00A@S1XQ1M!t9$3O1O2O1S1YQ1UQ1VQ1WQ!sD$g00AfS1ZO2S1[O1S1\!sG'!s/3g00BDS1]!s^$9Q!sY%^!us$C\S1_Q1VO1O3S1`O3S1aO3!s$$4Q1PQ1Qf3!w`4!s%+CO1S1b!wJ3c!tD+D<S1df2O1!t_'dQ1^O1S1e!s7-!tb%=!xY7!z3'O1S1fO1S1g!t6+!v1$h!sm7!xT$i!sG%j!sG'!t?G2Q18!uB3k!sn%l!uI+ETS1mg00FlS1nQ!s%~!s%Tg00GK!u63oO1S1p!s<1!s$ES1q!sIErg00GjS1sQ1NQ1[Q1rO3O2Q!ye-tO3S1u!ye&3S1v!yl-4!|VC!#4F-@O1S1w!t[?x!xN@!so+R!s^3yO!z\$!u&'!tm+5Q1y!sy+g00HIp,4RN__O1!sV/S1zO4g00I_Q1Qf6O2g00K6S1{Q1Zg00LOS1|O2S1}g00N6S1~g00ORS2!#8b&Q1Qf8!#5P6!#6>02!|O+mg00Q8S22!w;$UQ1Ng00Q!#33$Zg00R;!s1%O2O3S23!sI%Q!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/h_!#=7%!#3Q%24!s1'!s$3S25!sA;!sI,6!sIC!s$cS27O2S28Q27!#5i/29g00RnS2:!#3U%f0O2S2;g00TXS2<!~u021Q27Q1:Q1;Q1<Q21Q1GO2Q1IQ1Gg00V>S2=Q21g00V[S2>Q28O1O2O2O2f8f1g00W;S2?Q1_g00WYS2@O1g00XES2AQ!s3'eQ2?f1O2S2Bg00YCS2CQ2?!sB$YaS2Dg00ZES2E!s;'[0S2Fg00[OS2GQ2Gg00[oS2Hg00\OS2IQ!sQ&Q2FQ!sG$Q!sB$]3S2J!sB;WS2KQ2?g00^BS2LQ2?Q2!ta$Mg00^eS2Ng00_!s>$13O2S2OO4g00_oS2PO7Q!t#9Q!sz$Q2Og00`OS2Qg00a6S2R!s<$MQ!t6%!#EJ83!#8t12S!#6M$TO4Q2PO7O7Q1OQ2GO1Q!uh9!tbB!tI%EO2S2UQ2NQ2O!t#&S2V!uECQ2Q!sg'JO2!t_+S2WO8g00aY!sd,HO2S2Xg00b;f0f2g00bmS2Yg00cGS2Zg00cgS2[O2S2\Q1KQ!s9$dGf0f2O2Q2[O3dg00e3!t;$Zf1O3O4S2]i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124!sr$!{5&f0!{4$f0Q!{-$Q2SO2S2^O2O2!sJ&1Ef1!sJ%1!ue%2S2_!#Hr$pB1124f0Q!#Jr$2O2!{,%`i257__arith!tO$5O2i262Ha!tO$6!s+$0Q!uh-eRS2aQ1Q!|~%O3!up%Q1_!|3$Q!|;,g3S2b!vz&!|4%!xVHZO2S2c!xV$M!wv&Q2XQ2]!v_%!vS%!vJ%!uj$Z!{d$f0!u4%g00gQ!zf'!#N@$2d!s6$8O1S2eO2S2f!~r$ZQ2dO2!si'e!#30%Zg00h9Q2d!s9$S2gO2!v_+000S2h!sX'dO2S2ig00hVS2jg00i2!s]%f1O3pB0!sZ$0126S2kQ2iQ2j!s`'!sz/!sF$l!v\3Q!vWQTQ!~R$iV!ve,!uR%9O3S2m!vdF2^!te$!vd'i276__sat!sO%7i28!s6%!sY%8O9g00j9S2n!uM$;!s+]2jO2S2oO2S2pO2S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2g00jTS2xQ!tJ%2wQ!s2,v!s2-u!s2-t!s2-s!s2-r!s2-q!s2-p!s2-o!s2-j!s2$xO4S2yO4!s$5g00k0S2zQ2;O1eQ2YQ2AQ1NO1S2{!#:y%KQ2{g00lJS2|!sM$Q2|Q29O1O3dQ2Yg00mgS2}g00nFS2~!sA%2O:!#H6%!#;+$;O4Q!#G:/9Q2^Q1!#Fq%Q!#Fl,!#?z~!#?zR!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/N27!#[nD!s$~!s$~!s$~!s$~!s$~!s$~!s$?S30O2S31Q30!#bD/32!zD$VQ1m!#sNU!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Tr!#i30!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$8S33g00obQ1sQ1:g0116S34Q1ZO1Q1rO3S35O1S36!#:q07Q!#ut/9Q2^Q30!#ut,^!#ut,Q2=Q2^Q2>Q3!t?$8!#um%9f1Q2?!#hk4B!#hf+D!#hf8!#rEVT!#r:/!#r7GR!s_'!#tL4!$-}'S39O2S3:O3S3;!#t@5WO8!#j8:!#q:3^!#q:0^Q!t&%<O2O2Q!#py0Q2`!#p^&!#pX7Q!#pS%^Q30!#pS:!#luQ!#pC$T!#pCI^!#l]+Q2fQ2hQ2kQ!#nIb3;!tR$!#n1F3<!#n1/!#n#$!#mu&Q2n!vE$}Q33Q33O3Q2jQ2Y!s7%O2Q2xO4Q2zQ37O1eS3=!sB${!#C_%KQ2{Q2|!sC$!s-$2O1O3dS3>!si&2~!s:%2S3?!#jy'!|1%7!#jy2:!#vl%!#{A5f!}]1@O2S3AQ32Q!}43:Q3A!}403A!}423AQ!}++:!}+~!}+5!#}w03@O2O3S3B!}BZ3BQ!|x%C!|xa3A!|x03A!|x&D!|x]!wI$!|xo3B!|xI3A!|xxC!|xMD!|x?3=Q3>Q!{o-!zl%!{o4;!{o=!s+%?O1S3E!#:[2FO2S3G!#Mw+!#tK$26O2S3H!s-$!#:U-I!#NH,qg012QQ1qO1S3J!sN1K!|o1;Q3GQ26!|o-G!|o3GQ2>Q3HO1S3L!|w&;!|w~!|wDF!|w%M!|w[!$0a-7O1S3NO2S3OO3S3P!}2bG!}21GQ!t&%Q!}2^GQ26!}2p!$+II3G!}2xP!}2MQ!#;+G1qQ1q!#;+-1q!#;+-KO1eS3R!#;+%!|C%!#;+'KO!#;+$I!#;+%S!#;+,I!#;+$T!~;+!|8$3K!~;3<!~;=>Q!~35UO2S3VQ3IQ!}@3<Q3V!}@1V!}@3VQ!}8+<!}8~!}8DU!}8%W!}8[WQ!|}%X!|}bV!|}1V!|}&Y!|}^V!|}sW!|}JV!|}xX!|}MY!#;1?RQ3SQ!{t-!z]$!{t5=!{t=g!{o1ZO2S3[!#:|35O2S3\!s-$!#:T-]g013oS3^f5O1!|F1=Q3[Q25!|F-[!|F3[Q2>Q3\!$EK'=!|K~!|KD!$RP$3_!|K[_!#:],6O1S3`!sw%a!|[b[!|[1[Q3`O2S3b!|[^[Q25!|[p_!|[J[!|[xa!|[Mb!#:ZA!$<t$!#:`%oQ1oO3S3cQ2oO2!$;<%!s4$!#:q&!s=$yO4!#:s%!{l$!$;-&{!|;&!#:t'!sD&!s2$]!$:}&!#:u&]!$:s/!xV%!sW%!~$2>Q1E!}T44O2S3d!s-$!}T/!$c:']Q!#YV%!$\i/3f!}h1!t%$24!}h'H!}`,1E!}`$d!}`+>!}`sV!|xM2U!|x-4O1S3g!|x%h!|xa1E!|x01EQ3gO2S3i!|x]!vn$!#XZoU!|xI1E!|xxh!|xMi!|x@y!|>$f!|:-4!|:0fO!|6%e!|63e!|60!zp$3fO4g015VS3j!s>&?Q1Tg0161S3k!{g$!{m%!$og'!$oF-!{u,l!#vQ$mQ1aO3S3nO4!y0$!sx$@Q1TQ3mO4S3o!s9+2=Q1TQ2>!th$mO1!#Eq$pQ1aO4S3q!$LC&!sl,?!sl'!s6+!sT&O2S3r!t90nO4!sd%g016NS3s!}_-!sm&Q1aO6f<O4Q3rQ1;Q3oQ3qQ1;g0187S3t!sX&!$[o%g019Zg01;3S3uQ1Q!#>,$vQ1_g01<NS3wO1fAO5!tT&Ag01=oS3!$j6+f@!$i_0O2f0!sS&B!uN2C!uN'Q!wY+D!vL&1=Q1!$qL'2S3yQ!wi%3lQ1`O3S3z!w=/EQ3yQ3lO4S3{!s9+2=Q3y!w='l!so'|Q1`O4S3}!w=5D!sl'!s6,!sT%O2S3~!t90z!w='Q!w80!sh&Q1`O6f0O4Q3~!w8${Q3}!s/$!w32Q!vw$Q!vr$F!vr+FQ!vm/E!vm<G!t~2H!t~'!vm,IQ1cQ!{C0dfH!#8+/40Q!$p>&!u~'JQ!$vY&Q1dfI!sU11O4S42!sP+2=Q1c!w'&4!#DL$2Q1vO4S43!w$5!t]$40!u$+I!sf10!sf-O2S44!t_/!u<%41!t}&!wE7!t,&Q1vO6fEO4Q4!uL$42Q43!wECK!wE+K!wE0J!wE<L!vE0K!$r=7M!uW0!sS+L!sS0!uk,!x#,N!s_&1iO2S45!x21!#=G'!$z6'!$yv-!s~+!$+&$46Q1uO3S47!xR/OQ45Q46O4S48!s9+2=Q45!wS'6!|@&49Q1uO4S4:!x>5N!sl'!s6,!sT%O2S4!t917!wy9!sh&Q1u!|@&4;!wy$8Q4:!wyCP!wy+P!wy0O!wy<Q!t~2R!t~'!w?,S!u|,1q!uw%<!wD1l!{u/=Q1tO3S4>!v{/TQ4<Q4=O4S4?!s9+2=Q4<!v{'=!v{'@Q1tO4S4A!v{5S!sl'!s6,!sT%O2S4B!t90>!v{9!sh&Q1t!v{'B!v{$?Q4A!v{CU!v{+U!v{0T!v{<V!t~2W!t~'Q2n!t9@X!t9+X!t90W!t91S4Cg01?TS4DQ1~Q1~g01?nS4EQ2A!so$!s-+1;g01@HS4FQ3wf0!t7'O3S4G!v~$K!sd%A3S4H!%0l$1BLS4IQ3vO1S4JO3!sj%CbS4K!u/1f1fZO4g01EBS4LQ1|f1g01FeS4M!sd&Nf0O4!#G#$i293LB!$cU$9O2i2:2st!s4$:fPQ4D!u06Q!tq-Q4HfQO1Q!t_&Q!tZ4QfYO4Q!tU%QQ!tH/!tA%!up'Q2nQ!v'$!s7+!v1+!t;0P!t;&S4O!t>8PfXO4S4P!tA&PQ4N!sp+4S4QO2S4RO2g01H=!t<-O2!tO$OQ4Rg01HkQ2Ag01IIS4SQ2?Q2?O2O1S4TQ1|Q4T!ur2HQ1{Q1Zf0O2O1O3i2;1l!uT$;Q2Y!sO%Q1}!t3$!#@?%g01Ii!u0&O1O6!uV2Ig01KU!t#+!s\'!%'#$Zg01Lo!td%Q1ZQ1!x[%MOO4S4UO1O3eQ4Oe!uF$PQ4QQ2ng01Nm!t=&fPO2!yQ%PS!vS/3S4V!s>%R7!s>'XO2S4W!s<%S_!sT2X!s>%UE!s7$2S4Yg01Vl!s4'ZO2S4[O2S4\O2S4]!w$%1KQ4Tg01XS!u`$1|!{-'Z1S4^g01ZOS4_!v,$LQ4_!vH$[kS4`Q4^Q4_g01\?S4aQ!sR$\SS4bg01\lS4cQ4_O4S4dg01]JS4e!sW$bQ!s?+f!{l$]cS4gfRO1O6g01_@S4hQ4!$yq$4iO3S4!#S=$!$mD$1_bS4kf!#;C%!#ST$?g01a<S4lQ!s@%Q1kO2Q1Z!ze&<!s_%a\S4m!s_-<Q2=!sW&g01c5S4nQ!sG&1S4o!zN$dTS4p!y&,!#Jc$Zg01f5S4q!z7$!t@%4o!#NG%!|V%!#7=&i2<1rpB112<i2=3rid!s3$=S4r!|8$^Q4_!s+&!v},Q!vx'Q4dQ4ff3Q4gfT!zQ$!v8%2O2S4sO3S4t!s]>2Q4gfU!s]-1O2S4uO3g01gTS4v!xg$^f5f3O3!uz$gmS4w!v7,5O1Q!v2%5!#9n&xg01hGS4yf3!v,%!sR'3!sR+!$rc$4zO2S4{Q4y!sc$2!$r50!v;'>2r2!v/$>i2?4rid!s4%?i2@2r1!s2$@i2A4rid!s4%AS4|!vW$SQ4^!~`$S4}g01ieS4~!v&'~!v&&}Q4~Q4ag01k?S50g01lW!z@&!yI$m5S51O4S52g01mN!z[,2?Q51g01moO6S53Q4~O4S54Q4eQ50Q52Q!s:+5!{#$nMS56!{#%!w1$~!zz$57O3S58Q4E!wZ$_!#61&!wt8g01ohS59!uM%f3O!xc/iO3S5:!{2-20ES5;!sR,S5<O2S5=!{>,5<!{k%!wZ%0!wZ$5>!|A-Q4l!sK+!|8'!y%$g020bS5?g022=S5@f0O1g023WS5AO3S5BO1S5CQ1<Q4yf0O1!xo&0O1Q5<!{d'!#9D,<!{r,B2a!{s%B!%ET$S5DQ4}g0252S5E!v;&5E!x,+5EQ4a!w9,5EO4S5F!wM0!s:%Gf1g026LS5H!wM,5E!wM%IO3S5J!wM0!vk%5B!s+$!vT13`O2Q!vH%!vE-!s<$1Z!~=/!uQ1C2gh!uK$Ci2D1b!s1$DS5KO2S5LO2S5MO2Q2YQ4TQ1|!#:w%rQ5M!xr'jg027hS5N!~+<g028DS5OQ4dg028WS5P!#6M0O2S5QO6!sg+!z&,f0Q4sO3i2E1o!u/$Ef0Q1O!#7r%28oS5R!sr$a!sx+O3S5Sg029MS5T!s<0UQ!#7n,O3S5VQ!tX-O3S5Wg029dS5X!s<0Yg02:DS5Z!s<0[g02:[S5\!s<0]g02;3S5^!s<0_Q4bg02;JS5`!s?0a!#5k$=O6S5b!|r/!uZ&Q4uO3S5cQ!v}-!sA'!s6+LQ4_p-0f0g02;cS5dQ2jn10112E000210!s#$i2F1e!vb$FS5eQ2xQ4sf0O6Q5dg02<@S5f!#:K'!#5n%!}'2!#6'%!#:A4!#6;&!#:<&4{Q!#9r5Q!#9m'3O1Q4z!#9m1f0O2i2G2H!#^Y$Gi2H1H!s1$H!u+$!s+%<!s+$=!zD$|Q5L!z$'!s+%tQ!zE=4Q!yz>hQ4_f!zF$gO3!z#3Q!yz%5SQ5UQ5VQ5WQ5YQ5[Q5]Q!xI$Q!x6%4O=!#BZ%!x33!t,$3O2S5hO3!#;vBV!~e%sO3Q!#;0'6f4O3O1!uU>5Q4gfX!sa$!xL%5gf!s3$dQ5fQ!#;c-7!#;7'7!#T8%!#;1&!x&$xQ4y!s@$!wZ+I2H!#cH$Ii2J2H!%37$J!s+$G!wg4>!s+$?!s+$@!s+$AQ2nQ5DQ5K!#:w%58!u>'!#;6/54Q55f2Q5O!s1$P!#:P0O2S5i!x-&~!x-,~!x-+~f2O2S5j!x-'S5k!x1&~!x1&}!#7:-O3S5lQ5T!s70m!#7H-O3S5n!tV/O3S5oQ5X!s70pQ5Z!s70qQ5\!s70rQ5^!s70s!s1$`!s:0t!u7%!yW-~!yW&~!yW&~f1O2O3S5u!v\/!sH'!s6+LQ4~!~k$Q!~f:!~a%!y8$jf0O6S5v!y;'!#>,FQ!#>$'5O!zm/iO3S5w!~q,!#={'5O3S5xO2S5y!#:M,x!#3M$!#=o4x!#3f0!#=F:x!#=F8f0O!zi%!zW5B!s+$0!#=4%5J!vd&!#=K05FQ5G!zB&F!zB05E!zB%z!zB%!s]$!#>5+!zB%5E!zB%{!zB,|!zB%!sU$!zB%5lQ5mQ5nQ5oQ5pQ5qQ5rQ!y&&t!si%!xt,!t5%!sf&!t0%!xt&}!u6/!sH'!s6+LQ5E!xtK{!xt%~!xt6!x?%!#?T%!x,1!#?T6x!#?T<!w_>C!s+$D!%51&Q2nQ4VQ4]Q2n!#Xt'21Q!%Hh+PO2O4Q1;g02<_S60!sI&^g02>5S61fPO1O4S6!yp$!sE'3Ag02?US63!sE'!si&A4S65!sJ&Gg02BIS66!sJ'7!si$!sE'Vg02ClS68!sE'9!#Ze+[Q3^!s=':O2S6;O2S6<O2S6=O2fOQ2nQ62Q6=!%7S&:O1S6>Q!t}&!ve$6>Q35!s8'3Q5N!s8'>!u=&Z!$Pg$4!vP$;g02EMS6?!#T9&YQ2^Q33Q36Q1rfO!$LX&6O2S6@!#s2$g02G?Q1pQ1rO2O2S6AO9Q61fQO1f0O6!wb%!ty$4Q6<Q2Y!tJ$3!tq43!tq>3A!tq,Q!tl/3A!tl,NQ6@Q!tL%3!tL67Q6;!u6&!wS&!#u\&3J!s8'!tL$!s8%2{!wk&Z!$?z$!v?,GVS6BQ1QfYQ3GQ1qQ3JfMO6Q66!tD69Q6:!tD'8!tD48!tD?V!uj/!t?'V!t?&LO6Q68!t?1fJ!%=d+Q4V!#YW$WQ4\!{]/!#wl%!}/$!s9'=!%^t&!%i$&6C!#ax&Wg02I7!$$_46DO4S6E!sm3!$Hg4!%gX26F!#b{'Q34Q1k!t#3GO4S6H!t#0x!sY1y!sY1O4S6I!sS,yQ1zO4S6JO2S6KO2S6LO2fI!wT$EQ6L!wT$?Q6C!#3n'3yQ6C!wL&!s4$2!#h@&Zf0Q6DO4i2K1z!wQ$KfAQ6C!xS2HQ6K!s}'F!#4m+<Q6F!s}+4<!s}2G!xK&Kf2Q6F!sx2IQ6JfSfR!x=,W!x=%XQ4[Q50Q!#U73!s:%!#A#$1Q!#T0'57!tP%!sP:2Q5iO6Q!#@f250!#9JA!#?@'5uQ!#>'&g02JR!#6O&Uf]f4f3O5!#<,FX!uR%YQ4!#A-$!#R\2!s:%!#<7$1Q!#R5'5I!uR+!sP72Q5zO6Q!#;v2!uRD!#;v'5}Q!#:a&g02L6!uK+4!#9qDQ4Ye!#@r&jQ5bQ5cQ1KQ5?Q5@f2O1Q5A!w_,!#IO-!#H8%h!#H8+g02M[fVf^f5f4!tJ-!#GU:!#L>&4Ze!%IT-2OA!#o='|!#AC$!#hP'MQ4UO!#iG+4eQ4Q!sc-f;Q4CeO4i2L2_!t3%Li2M2PS!s2$Mf1f0O2n211!#>I%1!#>R+212Hi2N4LC48!sT$N!sf%!sZEO4LC1!$1d$Oi2P4AUX!v{%P!sb'0!sb:!tp'Q2NL!s2$Q!t<ER3LC!#BA$R!toKS2ML!s2$Si2T3CXT!s3$Ti2U3CXB!s3$Ui2V3CXS!s3$Vi2W3CXU!s3$Wi2X3CXA!s3$Xi2Y3CX!#QR$Yi2Z3st!t5%Zi2[2MI!ta$[i2\5GUARD!s5$\i2]3GOT!s3$]i2^3LC!#AS$^i2_2L!vK%_i2`4NONE!s4$`i2a4auxv!s4$ai2b1m!s1$bi2c<CEIL_RANGE__!tL$co").
Qed.
End WithCeiling1.
