(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/simdjson/fuzz_ondemand/proofs/lib/MallocP/RMalloc_ifaceP.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed. *)
(* reloc-zl14g5 26670778d6592a36fb1115e6901c2e3c *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free MallocHINV MallocFacts_A Malloc_iface InitMem F_malloc_top Malloc_ifaceP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RMallocKit_B RMalloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require MallocFacts_inv2.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMalloc_ifaceP () := KReplay.lz_vm "#$HDC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t;~;!t;-!t5v:!s,%Tree3memI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!tm>Z!tHI1C!u{@;bv_unsigned!tW>t!u682eq00!s@29Datatypes6option!w&/!sH:2!xyo3Lib4Step8rw_cells!t+s5Image5psegs!uR<4list02I!tJsCells4cell00K!t'~4!yNA7Z_to_bv!z_@1!to~!{d/!wA8!tK~l!t'~ll05!uP<3nat!uo>!sE$1C!sE+5Lists7ListDef6repeat!{to1P3Rnd8rr_guard!|ws3Mem7mem_inv!t&o4Spec!#9%%5mini!v3p7!t#%P:R!s/%Rep<ref_reservedI!u@z6mstate00!#=VvInitMem?!#6R&_recastC!#8%;lengthK!#<pC!#:>AD!#3n%_obligation_1!wt~cRep?rctx_head!#96t!vn<image!#>J<3ad!#=6<6of_na!#=:,!#7250I4!sd&9micromega:ZM!s1';!sy%!uT$!#=j=!#6Y$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#<3=!v>$!t8J5!t8E3!wo<8B!uq&C!z`@CZ!sT$Checker_soundK!#El:1!xf=bool!#Ej=!sF%1!tZA=!tZ0C!{V<4find!#3E}:rw_bytes_b!}I@1!#3A;>pow_pos_nonneg!#4-<pow!#Iz74True!#L3=:pow!t'&!y;E7!x?83a!}@%!tL<1C!#Blw8!#7@$wf!t,y;!t,%!x-$I!#CY?0!tOy:!tO%size!#C@sArr4u64!#<&v9!#=?'2wz!t-~ep5zero!u9~Rep>ctx_tail!#?Q%!{K75proj1!#BI;3app!trv=!s,%_ifaceP<!#@7'!t<r!#B^&=R!t>/5RHEAP!#Ijs4Prog7ps_!#Ijr!t+,9!#I]&Z!wZv<!s,%Blocks5block!#G2~Rep:RAUXV_CELL!#<[9x!#<[3!s@,!#EK+7Sorting;Permutation!s2/!#5:p!#OG/strip!x[y4ps_m!wH~cRep5rmre!~?w!#d[%HINV9HINV_from!vFy6ps_brkC!x|?@!s2-_refl!#5b78eq_ind_r!#Cg<prod!yeq!w\'>!#4R/P=!~I+_refK!vXyPState!#A53!uf31!x#t5Stdio;stdout_!#Xs~!#Xs%;rregion!#BPr!t969!|b$_ctx!t7~cRep=!t7%globa!#VGp!v_8!t;$area!t9~!t9$<!uN&roup!t:~!t:/sha!#s;q!#8t-:s!#`-+!|x+!#rq50!#`L{!{c%00C3!#^N$4base6lookupI!s:'gma!s'%00!#^v&7n!ts%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!vx{9s_!~6&!#rfC1!tR{6r_base!#_#<modulo!#?i{r_len!t+{;round_up_pg!t2o3Lib7Ceiling=!sD%c!s4%!u@}anges_free!#><73no!#z$9or!#inw!#Or,lr_lo!~\{4area!#G&|4aptr!~v+decid!~v$prod_!#3<%!#3U2Z!#3U;>!s]$!#3X3!#3v,Z!sD-!uIz7s!#;/%!#Ru;f!#n]=3sn!#q>{5rkind!x;}6r_kindK!u5~nd03!{Q|ghdr!v<}8s!#?|&!#3-66!#J]$!#<R/5empty!#;^/:gmap_!s>08fin_maps<!#;u$_!s\59!s\$fmap!s=0B!s=$partial_alter!s]6o!s]3!tR%merge!t47old!#=a5finmap!#5y75False00!v689!sC$_!#h|q!#a@&6u64arr!#7F~p7active!#`<~ep6usages!vBw5u8!vA~!vA$:unmap_seq!vD~Rep8bounces!#J7w!#T21C!yq%_of_!#c$&'!{H23Nat3mul!w|wA!w|$!tL/!vx~ep2b8!vrw!#Rx/area_!#\`q!#b76rgroup!t8~!t8';r!#PI$_!#_,~cHINV>!#_,'_init".
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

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
Lemma rregion_addr_facts : forall st m rid r,
  rmrep st m -> (s_regions st) !! rid = Some r ->
  4096 <= r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x60000 <= r_base r).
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
    /\ (r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x60000 <= r_base r).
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
  rewrite Esnd in EA. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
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
  unfold rblock_range. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. split; [lia|]. split; [|lia].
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
                        \/ RGOT_SSP <= a < RGOT_SSP + 8 \/ RSSP_GUARD <= a < RSSP_GUARD + 8 \/ a < 0x10000 \/ 0x60000 <= a).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros MR RF. pose proof MR as (WF & _). pose proof WF as (_ & WR & _).
  destruct RF as [R1|[R2|[R3|[R4|[(ak & ar & Hak & Rak)|[(b & gh & Hb & Rb)|[(q & rq & v & Hq & Kq & Rq & Cq)|[R8|R9]]]]]]]];
    unfold RCTX, RMLOCK, RLIBC, RNEED_LOCKS, RPAGE_SIZE, RGOT_SSP, RSSP_GUARD, OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  - lia. - lia. - lia. - lia.
  - destruct (rarea_conc st ak ar WF Hak) as (ra & Hra & Ca & Sa0 & Sa1 & _ & NK & RB0 & RBAL & RBC).
    destruct (WR _ _ Hra) as (_ & _ & _ & _ & RFa). pose proof (rreserved_disjoint1 _ _ RFa) as D. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    pose proof (round_up_pg_ge (r_len ra)). lia.
  - destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & _ & RB0 & RBC).
    destruct (WR _ _ Hrb) as (_ & _ & _ & _ & RFb). pose proof (rreserved_disjoint1 _ _ RFb) as D. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    pose proof (round_up_pg_ge (r_len rb)). lia.
  - destruct (WR _ _ Hq) as (_ & _ & _ & RC & RFq). pose proof (rreserved_disjoint1 _ _ RFq) as D. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia.
  - lia. - lia.
Qed.

Lemma RHEAP_frame_proof : forall s LB m m' W,
  RHEAP s LB m -> munch W m m' -> wmono psegs m m' -> Forall (rclient_write_ok LB) W -> RHEAP s LB m'.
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
  - unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia.
  - unfold RMLOCK, RLIBC, RCTX, RERRNO, RATP, RGOT_SSP, RSSP_GUARD, OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia.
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

Lemma reservedZ_ref : reservedZ psegs = ref_reserved.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). vm_compute. reflexivity. Qed.

Lemma u64arr_of_rw_cells' : forall m A n bs k, rw_cells psegs m A [CB n bs] -> bs = u64s (repeat (wz 0) k) -> (n = 8 * k)%nat ->
  u64arr psegs m A (repeat (wz 0) k).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros m A n bs k [[Hwf HB] HW] -> Hn. cbn [cells_bytes cbytes app] in HB. rewrite app_nil_r in HB.
  split; [exact HB|]. cbn [cells_size csize] in HW. rewrite repeat_length. replace (8 * Z.of_nat k) with (Z.of_nat (n + 0)) by lia. exact HW.
Qed.

End WithCeiling0.
Ltac rimg_chunk NONE m A cs H :=
  let bs := eval vm_compute in (cells_bytes cs) in
  let nbs := eval vm_compute in (Z.of_nat (length bs)) in
  assert (H : rw_cells psegs m A cs);
  [ apply (rw_cells_recast psegs m A [CB (length bs) bs] cs);
    [ apply (rw_cells_image0 psegs m A bs);
      [ intros a Ha; apply NONE; change (Z.of_nat (length bs)) with nbs in Ha; lia | vm_compute; reflexivity | lia | change (Z.of_nat (length bs)) with nbs; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  | ].

Section WithCeiling1. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma RHEAP_init_proof : forall (m : mem) (auxv : word),
  (forall a : word, 0x5edc8 <= bv_unsigned a < 0x5f170 -> m a = None) ->
  rw_cells psegs m 0x5ed58 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m 0x5ed60 [C8 auxv; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 0);
                            C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)] ->
  rw_cells psegs m 0x2d758 [C8 (Z_to_bv 64 0x5ed38)] ->
  rw_cells psegs m 0x5ed38 [C8 rr_guard] ->
  mem_inv psegs m ->
  RHEAP (ps_init (reservedZ psegs)) [] m
  /\ rw_cells psegs m RAUXV_CELL [C8 auxv].
Proof. ltac2:(KReplay.run1z (kr_t_RMalloc_ifaceP ()) [] "#&%0p%1p%2p%3p%4p%5p%6p'2g0000p,4CE__O1g001]!s4/3Dg004fS10g005IS11g005gS12Q!s%1g006LS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q1:g0071S1;g007LS1<g007hS1=!sw/8FS1>!s7'>!s%'2!s/4!s5+!tL&?O1S1@!s2%AO1!s$'S1BO1S1C!s2%D!s?,O1S1Eg008kS1FQ19f0O2S1GO2S1Hg009US1IQ1GQ!tl-!ta7!s>/!tE-!s$5S1JO2O2g00:1S1Kg00:KS1LQ10Q11Q!vV%MO1S1NO1f3f1!wP$:mS1OQ1NO1O3pB1000i201apB1120g00;OS1Pg00<mS1Qf2!t{1!tu2!u~$RO1S1S!tb,T!s/'Ug00>IS1Vg00>iS1Wg00@FS1Xg00AcS1YQ1M!t,$3O1O2O1S1ZQ1VQ1WQ1XQ!sD$g00BIS1[O2S1\O1S1]!sG'!s/3g00BgS1^!s^$9Q!sY%!z9%DDS1`Q1WO1O3S1aO3S1bO3!s$$4Q1PQ1Qf3!wY4!uY%S!w63c!t<+DdS1df2O1!tW'dQ1_O1S1e!s7-!tZ%!t%8>!y|&O1S1fO1S1g!t6+!v%$h!sm7!x@$i!sG%j!sG'!t?G2Q18!uB3k!sn%l!uI+FAS1mg00G^S1nQ!s%~!s%Tg00H=!u63oO1S1p!s<1!s$ES1q!sIErg00H\S1sQ1NQ1\Q1rO3O2Q!y]-tO3S1u!y]&3S1v!yd-4!|B@!~K5@!t]Cw!xP@!sw/R!sc5xO!zc$!u1'!tt+5Q1x!s~+g00I;p,4RN__O1!sV/S1yO4g00JVQ1Qf6O2g00L2S1zQ1[g00MPS1{O2S1|g00O<S1}g00P]S1~!#8L%Q1Qf8!#5H6!#66020!tZ'mg00RHS21!wB$VQ1Ng00RhQ1M!t@%SK!s1%O2O3S22!sI%Q!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/h`!#=&%!#3X%2!s/&!s$5S24!sA;!sI,5!sIC!s$cS26O2S27Q26!#5p/28g00T>S29!#3U%f0O2S2:g00UmS2;!~u020Q26Q1:Q1;Q1<Q20Q1GO2Q1IQ1Gg00WXS2<Q20g00X5S2=Q27O1O2O2O2f8f1g00XUS2>Q1`g00Y3S2?O1g00Y_S2@Q!s3&Z?Q2>f1O2S2Ag00Z]S2BQ2>!sB$[;S2Cg00[_S2D!s;'\JS2Eg00\iS2FQ2Fg00]IS2Gg00]iS2HQ!sQ&Q2EQ!sG$Q!sB$^MS2I!sB:_1S2JQ2>g00_\S2KQ2>Q2!v5$Lg00`?S2Mg00`fQ2>Q13O2S2NO4g00aIS2OO7Q!t#9Q!sz$Q2Ng00aiS2Pg00bPS2Q!s<$LQ!t6%!#6x2?!#6s-R!#6C$SO4Q2OO7O7Q1OQ2FO1Q!u^9!tXB!t?%EO2S2TQ2MQ2N!t#&S2U!u;CQ2P!sg'JO2!t_+S2VO8g00c3!sd,GO2S2Wg00cUf0f2g00dGS2Xg00daS2Yg00eAS2ZO2S2[Q1KQ!s9%af0f2O2Q2ZO3dg00fM!t;$[f1O3O4S2\i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124!sr$!{'&f0!{&$f0Q!z|$Q2RO2S2]O2O2!sJ&1Ef1!sJ%1!ue%2S2^!#H[$pB1124f0Q!#J`$2O2!z{%_i257__arith!tO$5O2i262Ha!tO$6!s+$0Q!uh-flS2`Q1Q!|t%O3!up%Q1`!|%$Q!|1,hRS2a!vz&!|&%!xVH[O2S2b!xV$L!wv&Q2WQ2\!v_%!vS%!vJ%!uj$[!{Z$f0!u4%g00i0!z\'!#N-$2c!s6$8O1S2dO2S2e!~h$[Q2cO2!si'd!~~&[g00iXQ2c!s9$S2fO2!v_+000S2g!sX'cO2S2hg00j5S2ig00jQ!s]%f1O3pB0!sZ$0126S2jQ2hQ2i!s`'!sz/!sF$k!v\3Q!vWQSQ!~H$k5!ve,!uR%9O3S2l!vdF2]!te$!vd'i276__sat!sO%7i28!s6%!sY%8O9g00kXS2m!uM$;!s+]2iO2S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2g00l3S2wQ!tJ%2vQ!s2,u!s2-t!s2-s!s2-r!s2-q!s2-p!s2-o!s2-n!s2-i!s2$wO4S2xO4!s$5g00lOS2yQ2:O1eQ2XQ2@Q1NO1S2z!#:o%KQ2zg00mnS2{!sM$Q2{Q28O1O3dQ2Xg00oPS2|g00ooS2}!sA%2O:!#H+%!#:z$:O4Q!#G0/9Q2!#Qp'mQ!#Fb,!#?p~!#?pR!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/N26!#[dD!s$~!s$~!s$~!s$~!s$~!s$~!s$?S2~O2S30Q2~!#b:/3!#vk'm!#sKU!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%TrO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$DS32g011PQ1sQ1:g012iS33Q1[O1Q1rO3S34O1S35!#:q06Q!#uj/9Q2]Q2~!#uj,]!#uj,Q2!#g$$=Q30O1S37!#uc%9f1Q2>!#hk4A!#hf+C!#hf8!#rEVS!#r:/!#r7GQ!s_'!#tB7!$+E-!#ly$3!$3t239O2S3:O3S3;!#t\5VO8!#jT:!#qV3]!#qV0]Q!t&%<O2O2Q!#q=0Q2_!#pz&!#pt7Q!#po%]Q2~!#po:!#m9Q!#p_$S!#p_I]!#ly+Q2eQ2gQ2jQ!#neb3;!tR$!#nMF3<!#nM/!#nC$!#n9&Q2m!vE$|Q32Q32O3Q2iQ2X!s7%O2Q2wO4Q2yQ36O1eS3=!sB$z!#C{%K!s1${!sC$!s-$1O1O3dS3>!si&2}!s:%2S3?!#k='!|M$36!#k=2:!#w0%!$3M5f!y}1@O2S3AQ31Q!}P3:Q3A!}P03A!}P23AQ!}H+:!}H~!}H5!#~103@O2O3S3B!}^Z3BQ!|x%C!|xa3A!|x03A!|x&D!|x]!wI$!|xo3B!|xI3A!|xxC!|xMD!|x?3=Q3>Q!{o-!zl$!{o5;!{o=!s+$38O1S3E!#6{2FO2S3G!#N;+!#tg$25O2S3H!s-$!#:q-I!#Nd,qg014IQ1qO1S3J!sN1K!|o1;Q3GQ25!|o-G!|o3GQ2=Q3HO1S3L!|w&;!|w~!|wDF!|w%M!|w[M!#;W,7O1S3NO2S3OO3S3P!}2bG!}21GQ!t&%Q!}2^GQ25!}2pM!}2JG!}2xP!}2MQ!#;+G1qQ1q!#;+-1q!#;+-KO1eS3R!#;+&5!#;+/KO!#;+$I!#;+%S!#;+,I!#;+$T!~;+!|8$3K!~;3<!~;=>Q!~35UO2S3VQ3IQ!}@3<Q3V!}@1V!}@3VQ!}8+<!}8~!}8DU!}8%W!}8[WQ!|}%X!|}bV!|}1V!|}&Y!|}^V!|}sW!|}JV!|}xX!|}MY!#;1?RQ3SQ!{t-!w5%!{t4=!{t=g!{o1ZO2S3[!#:|34O2S3\!s-$!#:T-]g015lS3^f5O1!|F1=Q3[Q24!|F-[!|F3[Q2=Q3\!$E]'=!|K~!|KDZ!|K%_!|K[_!#:],6O1S3`!sw%a!|[b[!|[1[Q3`O2S3b!|[^[Q24!|[p_!|[J[!|[xa!|[Mb!#:ZA!$=8$!#:`%oQ1oO3S3cQ2nO2!$;X%!s4$!#:q&oO2Q!$;[$Q2yQ!{l%!$;J&z!|;&!#:t'!sD&!s2$]!$;A&!#:u&]!$;7/!|J$!sW&!~$2>Q1E!}T43O2S3d!s-$!}T/!$cS'^Q!#Yr%!$\{/3f!}h1!t%$23!}h'H!}`,1E!}`$d!}`+>!}`sU!|xM2T!|x-4O1S3g!|x%h!|xa1E!|x01EQ3gO2S3i!|x]!vn$!#XZoT!|xI1E!|xxh!|xMi!|x@x!|>$f!|:-3!|:0fO!|6%e!|63e!|60!zp$3fO4g017XS3j!s>&?Q1Ug0183S3k!{g$!{m%!$ox'!$oW-!{u,lO3O3S3mQ1bO3S3nO4!y0$!sx$@Q1UQ3mO4S3o!s9+2<Q1UQ2=!th$mO1!#Eq$pQ1bO4S3q!$L_&!sl,?!sl'!s6+!sT&O2S3r!t90nO4!sd%g018PS3s!}_-!sm&Q1bO6f<O4Q3rQ1;Q3oQ3qQ1;g01:>S3t!sX&!$\%%g01;fg01=DS3uQ1Q!#>,$vQ1`g01>dS3wO1fAO5!tT&Ag01@JS3!$iM+f@!$iq0O2f0!sS&B!uN2C!uN'Q!wY+D!vL&1=!#c`+O2S3yQ!wi%3lQ1aO3S3z!w=/EQ3yQ3lO4S3{!s9+2<Q3y!w='l!so'|Q1aO4S3}!w=5D!sl'!s6,!sT%O2S3~!t90z!w='Q!w80!sh&Q1aO6f0O4Q3~!w8${Q3}!s/$!w32Q!vw$Q!vr$F!vr+FQ!vm/E!vm<G!t~2H!t~'!vm,IQ1cQ!{C0dfH!#8+/40Q!$pW&!u~'JQ!$vr&Q1dfI!sU11O4S42!sP+2<Q1c!w'&4!#DL$2Q1vO4S43!w$5!t]$40!u$+I!sf10!sf-O2S44!t_/!u<%41!t}&!wE7!t,&Q1vO6fEO4Q4!uL$42Q43!wECK!wE+K!wE0J!wE<L!vE0K!$rO7M!uW0!sS+L!sS0!uk,!x#,N!s_&1iO2S45!x21!#=G'!$zO'!$z7-!s~+!$+F$46Q1uO3S47!xR/OQ45Q46O4S48!s9+2<Q45!wS'6!|@&49Q1uO4S4:!x>5N!sl'!s6,!sT%O2S4!t917!wy9!sh&Q1u!|@&4;!wy$8Q4:!wyCP!wy+P!wy0O!wy<Q!t~2R!t~'!w?,S!u|,1q!uw%<!wD1l!{u/=Q1tO3S4>!v{/TQ4<Q4=O4S4?!s9+2<Q4<!v{'=!v{'@Q1tO4S4A!v{5S!sl'!s6,!sT%O2S4B!t90>!v{9!sh&Q1t!v{'B!v{$?Q4A!v{CU!v{+U!v{0T!v{<V!t~2W!t~'Q2m!t9@X!t9+X!t90W!t91S4Cg01B4S4DQ1}Q1}g01BNS4EQ2@!so$!s-+1;g01BhS4FQ3wf0!t7'O3S4G!v~$K!sd%CSS4H!%0q$1E1S4IQ3vO1S4JO3!sj%FLS4K!u/1f1fZO4g01H1S4LQ1{f1g01IYS4M!sd&Nf0O4!#G#$i293LB!$cq$9O2i2:2st!s4$:fPQ4D!u06Q!tq-Q4HfQO1Q!t_&Q!tZ4QfYO4Q!tU%QQ!tH/!tA%!up'Q2mQ!v'$!s7+!v1+!t;0P!t;&S4O!t>8PfXO4S4P!tA&PQ4N!sp+4S4QO2S4RO2g01K6!t<-O2!tO$OQ4Rg01KdQ2@g01LBS4SQ2>Q2>O2O1S4TQ1{Q4T!ur2HQ1zQ1[f0O2O1O3i2;1l!uT$;Q2X!sO%Q1|!t3$!#@?%g01Lb!u0&O1O6!uV2Ig01NS!t#+!s\'!%'9$[g01P2!td%Q1[Q1[!x[$PRO4S4UO1O3eQ4Oe!uF$PQ4QQ2mg01R5!t=&fPO2!yQ%S`!vS/3S4V!s>%UI!s>'XO2S4W!s<%W6!sT2X!s>%Xa!s7$2S4Yg01ZM!s4'ZO2S4[O2S4\O2S4]!w$%1KQ4Tg01\9!u`$1{!{-']\S4^g01^:S4_!v,$LQ4_!vH$_[S4`Q4^Q4_g01_oS4aQ!sR$`CS4bg01`\S4cQ4_O4S4dg01a:S4e!sW$bQ!s?+f!{l$aSS4gfRO1O6g01c5S4hQ4!$z'$4iO3S4j!z+$!$m`$1cWS4kf!#;C%!#ST$>g01e6S4lQ!s@%Q1kO2Q1[!ze&<!s_%eVS4m!s_-<Q2<!sW&g01g4S4nQ!sG&1S4o!zN$hXS4p!y&,!#Jc$Yg01j>S4q!z7$!t@%4o!#NG%!|V%!#7=&i2<1rpB112<i2=3rid!s3$=S4r!|8$^Q4_!s+&!v},Q!vx'Q4dQ4ff3Q4gfT!zQ$!v8%2O2S4sO3S4t!s]>2Q4gfU!s]-1O2S4uO3g01kbS4v!xg$^f5f3O3!uz$l;S4w!v7,5O1Q!v2%5!#9n&xg01lUS4yf3!v,%!sR'3!sR+!$,+$4zO2S4{Q4y!sc$2!$rQ0!v;'>2r2!v/$>i2?4rid!s4%?i2@2r1!s2$@i2A4rid!s4%AS4|!vW$SQ4^!~`$S4}g01n8S4~!v&'~!v&&}Q4~Q4ag01oWS50g0214!z@&2>g021RS51O4S52g021k!z[,2>Q51g022LO6S53Q4~O4S54Q4eQ50Q52Q!s:+5f!sN$jS56!{#%!w1$~!zz$57O3S58Q4E!wZ$_!#61&!wt8g024JS59!uM%f3O!xc/iO3S5:!{2-24gS5;!sR,S5<O2S5=!{>,5<!{k%!wZ%0!wZ$5>!|A-Q4l!sK+!|8'!y%$g025DS5?g026dS5@f0O1g028CS5AO3S5BO1S5CQ1<Q4yf0O1!xo&0O1Q5<!{d'!#9D,<!{r,B2a!{s%B!%EY$S5DQ4}g029cS5E!v;&5E!x,+5EQ4a!w9,5EO4S5F!wM0!s:%G!wM$;BS5H!wM,5E!wM%IO3S5J!wM0!vk%5B!s+$!vT13`O2Q!vH%!vE-!s<$1[!~=/!uQ1C2gh!uK$Ci2D1b!s1$DS5KO2S5LO2S5MO2Q2XQ4TQ1{!#:w%rQ5M!xr'jg02<cS5N!~+<g02=?S5OQ4dg02=RS5P!#6M0O2S5QO6!sg+!z&,f0Q4sO3i2E1o!u/$Ef0Q1O!#7r%2=jS5R!sr$a!sx+O3S5Sg02>HS5T!s<0UQ!#7n,O3S5VQ!tX-O3S5Wg02>_S5X!s<0Yg02??S5Z!s<0[g02?VS5\!s<0]g02?nS5^!s<0_Q4bg02@ES5`!s?0a!#5k$=O6S5b!|r/!uZ&Q4uO3S5cQ!v}-!sA'!s6+LQ4_p-0f0g02@^S5dQ2in10112E000210!s#$i2F1e!vb$FS5eQ2wQ4sf0O6Q5dg02A;S5f!#:K'!#5n%!}'2!#6'%!#:A4!#6;&!#:<&4{Q!#9r5Q!#9m'3O1Q4z!#9m1f0O2i2G2H!#^Y$Gi2H1H!s1$H!u+$!s+%<!s+$=!zD$|Q5L!z$'!s+%tQ!zE=4Q!yz>hQ4_f!zF$gO3!z#3Q!yz%5SQ5UQ5VQ5WQ5YQ5[Q5]Q!xI$Q!x6%4O=!#BZ%!x33!t,$3O2S5hO3!#;vBV!~e%sO3Q!#;0'6f4O3O1!uU>5Q4gfX!sa$!xL%5gf!s3$dQ5fQ!#;c-7!#;7'7!#T8%!#;1&!x&$xQ4yf!%:a%!wZ%I2H!#cH$Ii2J2H!%3S$J!s+$G!wg4>!s+$?!s+$@!s+$AQ2mQ5DQ5K!#:w%58!u>'!#;6/54Q55f2Q5O!s1$P!#:P0O2S5i!x-&~!x-,~!x-+~f2O2S5j!x-'S5k!x1&~!x1&}!#7:-O3S5lQ5T!s70m!#7H-O3S5n!tV/O3S5oQ5X!s70pQ5Z!s70qQ5\!s70rQ5^!s70s!s1$`!s:0t!u7%!yW-~!yW&~!yW&~f1O2O3S5u!v\/!sH'!s6+LQ4~!~k$Q!~f:!~a%!y8$jf0O6S5v!y;'!#>,FQ!#>$'5O!zm/iO3S5w!~q,!#={'5O3S5xO2S5y!#:M,x!#3M$!#=o4x!#3f0!#=F:x!#=F8f0O!zi%!zW5B!s+$0!#=4%5J!vd&!#=K05FQ5G!zB&F!zB05E!zB%z!zB%!s]$!#>5+!zB%5E!zB%{!zB,|!zB%!sU$!zB%5lQ5mQ5nQ5oQ5pQ5qQ5rQ!y&&t!si%!xt,!t5%!sf&!t0%!xt&}!u6/!sH'!s6+LQ5E!xtK{!xt%~!xt6!x?%!#?T%!x,1!#?T6x!#?T<!w_>C!s+$D!%5M&Q2mQ4VQ4]Q2m!#Xt'20Q!%Hz+PO2O4Q1;g02AZS60!sI&]g02C5S61fPO1O4S6!yp$!sE'3Ag02DZS63!sE'!si&F>S65!sJ&Gg02GXS66!sJ'7!si$!sE'Vg02I@S68!sE'9!#Ze+[Q3^!s=':O2S6;O2S6<O2S6=O2fOQ2mQ62Q6=!%7o&:O1S6>Q!t}&!ve$6>Q34!s8'3Q5N!s8'>!u=&Z!$Pg$4!vP$;g02JfS6?!#T9&YQ2]Q32Q35Q1rfO!#sH%35O2S6@!#s2$g02L]Q1pQ1rO2O2S6AO9Q61fQO1f0O6!wb%!ty$4Q6<Q2X!tJ$3!tq43!tq>3A!tq,Q!tl/3A!tl,NQ6@Q!tL%3!tL67Q6;!u6&!wS&!#u\&3J!s8'!tL$!s8%2z!wk&Z!$?z$!v?,M4S6BQ1QfYQ3GQ1qQ3JfMO6Q66!tD69Q6:!tD'8!tD48!tD?V!uj/!t?'V!t?&LO6Q68!t?1fJ!%>$+Q4V!#YW$WQ4\!{]/!#wl%!}/$!s9'=!%_0&!%i9&6C!#ax&Xg02NZ!$$_46DO4S6E!sm3!$Hg1!s%%C!s|%!s$,S6F!#c$'Q33Q1k!t+3GO4S6H!t+0w!sY1x!sY1O4S6I!sS,xQ1yO4S6JO2S6KO2S6LO2fI!wY$EQ6L!wY$>Q6C!#3s'3yQ6C!wQ&!s4$2>!su&Zf0Q6DO4i2K1z!wV$KfAQ6C!xX2HQ6K!s}'F!#4r+<Q6F!s}+4<!s}2G!xP&Kf2Q6F!sx2IQ6JfSfR!xB,W!xB%XQ4[Q50Q!#U<3!s:%!#A+$1Q!#T5'57!tP%!sP:2Q5iO6Q!#@k250!#9OA!#?E'5uQ!#>0&g02P:!#6T&Uf]f4f3O5!#<2FX!uR%YQ4!#A3$!#Ra2!s:%!#<<$1Q!#R:'5I!uR+!sP72Q5zO6Q!#;{2!uRD!#;{'5}Q!#:f&g02Qc!uK+4!#9vDQ4Ye!#@w&jQ5bQ5cQ1KQ5?Q5@f2O1Q5A!w_,!#IT-!#H=%h!#H=+g02SMfVf^f5f4!tJ-!#GZ:!#LC&4Ze!%Iu-2U8!#oB'{!#AH$!#hU'MQ4UO!#iL+4eQ4Q!sc-f;Q4CeO4i2L2_!t3%Li2M2PS!s2$Mf1f0O2n211!#>N%1!#>W+212Hi2N4LC48!sT$N!sf%!sZEO4LC1!$1i$Oi2P4AUX!v{%P!sb'0!sb:!tp'Q2NL!s2$Q!t<ER3LC!#BF$R!toKS2ML!s2$Si2T3CXT!s3$Ti2U3CXB!s3$Ui2V3CXS!s3$Vi2W3CXU!s3$Wi2X3CXA!s3$Xi2Y3CX!#QW$Yi2Z3st!t5%Zi2[2MI!ta$[i2\5GUARD!s5$\i2]3GOT!s3$]i2^3LC!#AX$^i2_2L!vK%_i2`4NONE!s4$`i2a4auxv!s4$ai2b1m!s1$bi2c<CEIL_RANGE_!$67$co").
Qed.
End WithCeiling1.
