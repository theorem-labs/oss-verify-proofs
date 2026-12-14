(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import SysStep SFModel. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_example_large_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import F_malloc_free MallocHINV MallocFacts_A Malloc_iface InitMem F_malloc_top Malloc_ifaceP.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MallocP Require Import RMallocRep RMallocTree RMallocKit_B RMalloc_iface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocFacts_inv2.
Import ListNotations.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMalloc_ifaceP () := KReplay.lz_vm "#$N#C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t?~lWin;!t?-C:!t9q4UnpW!t>&:!s,%Tree3memI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!tm>Z!tHI1C!u{@;bv_unsigned!tW>t!u682eq00!s@29Datatypes6option!w&/!sH:2!z=s3Lib4Step8rw_cells!z4x3Lib5Image5psegs!u_<4list02I!u]v5Cells4cell00K!t/~ell04!ycA7Z_to_bv!zt@1!ts~!ts$2!wMB!tO~!tO%!t/~!t/%5!uX<3nat!uw>!sE$1C!sE+5Lists7ListDef6repeat!}Cs1P3Rnd8rr_guard!~Jw3Mem7mem_inv!t-s4Spec!#9V%5minit!#3Rw7!t0%P:R!s/%Rep<ref_reservedI!uM~6mstate00!#=2~7InitMem?!#79&_recastC!#8l;lengthK!#=[C!#;%AD!#4D%_obligation_1!x2~!x20?rctx_head!#9~}!w$<image!#?G<3ad!#>3<6of_na!#>7,!#7r50I4!sd&9micromega:ZM!s1';!sy%!u]$!#>g=!#7=$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#<o=!v>$!t8J5!t8E3!wo<8B!uq&C!z`@CZ!sT$Checker_soundK!#Fi:1!xf=bool!#Fg=!sF%1!tZA=!tZ0C!{V<4find!#3N~!#3N&:rw_bytes_b!}R@1!#3J;>pow_pos_nonneg!#47<pow!#K$74True!#M9=:pow!t'&!yDE7!xH83a!}I%!tL<1C!#CU{8!#7M$wf!t1};!t1%!x6$I!#DF?0!tS}:!tS%size!#D,wArr4u64!#<L~c9!#=j'2wz!t7~!t7-5zero!uK~!uK/>ctx_tail!#@6%!{v75proj1!#C7;3app!t{~c=!s,%_ifaceP<!#@t'!tE{!#CU&=R!tG/5RHEAP!t?x4Spec4Prog7ps_!#K1{!t5,9!#J|&Z!w~~c<!s,%Blocks5block!#HM~!#HM-:RAUXV_CELL!#=m9x!#=m3!s@,!#F]+7Sorting;Permutation!s2/!#6;t!#Q,/strip!xz~Prog4ps_m!w^~!w^05rmre!#33~!#g1&HINV9HINV_from!va~Prog6ps_brkC!yL?@!s2-_refl!#6h78eq_ind_r!#EI<prod!#T`y!ww'>!#5O/P=!#34'_refK!vj~rog6PState!#Bx3!ux31!}/x5Stdio;stdout_!#[;~!#[;2;rregions_wf!tB~!tB09!}D$_ctx!t@~!t@0=!t@%globa!#Xcy!vz8!tD$area!tB~!tB1<!u`&roup!tC~!tC8shadow!#:8~:s!#c#+!}^+!#vH50!#cE~6!|@%00C3!#a>$4base6lookupI!s:'gma!s'%00!#af&7n!tw%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!w$~c9s_!~o&!#vEC1!tV~c6r_base!#ae<modulo!#A=~5r_len!t0~c;round_up_pg!#Q_v7Ceiling=!sD%c!s4%!uH~c;ranges_free!#?P73no!#}s9or!#m#~!#RF/lr_lo!#3%~4area!#Hs~oc4aptr!#3G'decidable;prod_!#3e%!#3~2Z!#3~;>!s]$!#4%3!#4G,Z!sD-!uM~7s!#;v%!#UL;f!#qz=3sn!#th~c5rkind!xG~!#5P$kindK!u=~!u=&3!{i~c4ghdr!vH~loc8s!#@v&!#3W66!#LB$!#=;/5empty!#<G/:gmap_!s>08fin_maps<!#<^$_!s\59!s\$fmap!s=0B!s=$partial_alter!s]6o!s]3!tR%merge!t47old!#>J5finmap!#6J75False00!v689!sC$!v9$!#9iu3Arr6u64arr!#7s~!#7s+7active!#c=~!#c=,6usages!vX{5u8!vW~!vW1:unmap_seq!vZ~!vZ/8bouncess!#VC~!#VC2C!zJ%_of_!#f?&'!{}23Nat3mul!xC{A!xC$!tP/!w6~!w6-2b8!#U$~!#U$0area_!#_Jz!#e@6rgroup!tA~!tA4;r!#R?$_!#b%~!#b%0>!#b%'_init".
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* [comment removed for export] *)
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma rregion_addr_facts : forall st m rid r,
  rmrep st m -> (s_regions st) !! rid = Some r ->
  4096 <= r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x5c000 <= r_base r).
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
    /\ (r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x5c000 <= r_base r).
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
  rewrite Esnd in EA. unfold OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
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
  unfold rblock_range. unfold OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. split; [lia|]. split; [|lia].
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

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rrepfoot_where st m a : rmrep st m -> rrepfoot st a ->
  a < alloc_ceiling /\ (RCTX <= a < RCTX + 928 \/ RMLOCK <= a < RMLOCK + 4 \/ RLIBC <= a < RLIBC + 0x38
                        \/ RGOT_SSP <= a < RGOT_SSP + 8 \/ RSSP_GUARD <= a < RSSP_GUARD + 8 \/ a < 0x10000 \/ 0x5c000 <= a).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros MR RF. pose proof MR as (WF & _). pose proof WF as (_ & WR & _).
  destruct RF as [R1|[R2|[R3|[R4|[(ak & ar & Hak & Rak)|[(b & gh & Hb & Rb)|[(q & rq & v & Hq & Kq & Rq & Cq)|[R8|R9]]]]]]]];
    unfold RCTX, RMLOCK, RLIBC, RNEED_LOCKS, RPAGE_SIZE, RGOT_SSP, RSSP_GUARD, OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  - lia. - lia. - lia. - lia.
  - destruct (rarea_conc st ak ar WF Hak) as (ra & Hra & Ca & Sa0 & Sa1 & _ & NK & RB0 & RBAL & RBC).
    destruct (WR _ _ Hra) as (_ & _ & _ & _ & RFa). pose proof (rreserved_disjoint1 _ _ RFa) as D. unfold OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    pose proof (round_up_pg_ge (r_len ra)). lia.
  - destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & _ & RB0 & RBC).
    destruct (WR _ _ Hrb) as (_ & _ & _ & _ & RFb). pose proof (rreserved_disjoint1 _ _ RFb) as D. unfold OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    pose proof (round_up_pg_ge (r_len rb)). lia.
  - destruct (WR _ _ Hq) as (_ & _ & _ & RC & RFq). pose proof (rreserved_disjoint1 _ _ RFq) as D. unfold OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia.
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
  - unfold OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia.
  - unfold RMLOCK, RLIBC, RCTX, RERRNO, RATP, RGOT_SSP, RSSP_GUARD, OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *. lia.
  - (* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma reservedZ_ref : reservedZ psegs = ref_reserved.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). vm_compute. reflexivity. Qed.

Lemma u64arr_of_rw_cells' : forall m A n bs k, rw_cells psegs m A [CB n bs] -> bs = u64s (repeat (wz 0) k) -> (n = 8 * k)%nat ->
  u64arr psegs m A (repeat (wz 0) k).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros m A n bs k [[Hwf HB] HW] -> Hn. cbn [cells_bytes cbytes app] in HB. rewrite app_nil_r in HB.
  split; [exact HB|]. cbn [cells_size csize] in HW. rewrite repeat_length. replace (8 * Z.of_nat k) with (Z.of_nat (n + 0)) by lia. exact HW.
Qed.

(* [comment removed for export] *)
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
  (forall a : word, 0x5aae8 <= bv_unsigned a < 0x5ae90 -> m a = None) ->
  rw_cells psegs m 0x5aa78 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m 0x5aa80 [C8 auxv; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 0);
                            C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)] ->
  rw_cells psegs m 0x29468 [C8 (Z_to_bv 64 0x5aa58)] ->
  rw_cells psegs m 0x5aa58 [C8 rr_guard] ->
  mem_inv psegs m ->
  RHEAP (ps_init (reservedZ psegs)) [] m
  /\ rw_cells psegs m RAUXV_CELL [C8 auxv].
Proof. ltac2:(KReplay.run1z (kr_t_RMalloc_ifaceP ()) [] "#&$tp%1p%2p%3p%4p%5p%6p'2g0000p,4CE__O1g001a!s4/3Lg0057S10g005ZS11g0068S12Q!s%1g006]S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q1:g007BS1;g007]S1<g0089S1=!sw/8WS1>!s4$>!s%'2!s+:!s/%!tL&?O1!s$'S1@!s/'AO1S1B!s2%C!sH,O1S1Dg009<S1EQ19f0O2S1FO2S1Gg009fS1HQ1FQ!ti-!tI-!tR2@!s~/!t21IO2O2g00:BS1Jg00:\S1KQ10Q11Q!vI%LO1S1MO1f3f1!wC$;>S1NQ1MO1O3pB1000i201apB1120g00;`S1Og00=BS1Pf2!tq1>!vT1A!tT%Q!t_,R!s/'Sg00>gS1Tg00?GS1Ug00@hS1Vg00BIS1WQ1L!t&$3O1O2O1S1XQ1TQ1UQ1VQ!sD$g00BoS1YO2S1ZO1S1[!sG'!s/3g00CMS1\!s^$9Q!sY%]!ud$DnS1^Q1UO1O3S1_O3S1`O3!s$$4Q1OQ1Pf3!wL4!s%+BO1S1a!w;3b!tD+ENS1cf2O1!t_'cQ1]O1S1d!s7-!tb%!t15!vd%3!s|'eO1S1f!t6+!v1$g!sm7!xE$h!sG%i!sG'!t?G2Q18!uB3j!sn%k!uI+FoS1lg00HPS1mQ!s%~!s%Tg00Ho!u63nO1S1!s<2!s$ES1p!sIEqg00INS1rQ1MQ1ZQ1qO3O2Q!ye-sO3S1t!ye&3S1u!yl-4!|G4!#3Z-!s;2!s5%?!tF%v!teAw!xX@!t0+Q!s^3xO!zf$!u4'!tw+5Q1x!sy+g00Imp,4RN__O1!sV/S1yO4g00KLQ1Pf6O2g00LlS1zQ1Yg00NNS1{O2S1|g00PCS1}g00QhS1~!#8G%Q1Pf8!#5F6!#64020!tZ'lg00S\S21!wE$TQ1Mg00T<Q1L!t@%T_!s1%O2O3S22!sI%Q!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/h^!#=2%!#3[%2!s/&!s$5S24!sA;!sI,5!sIC!s$cS26O2S27Q26!#5s/28g00URS29!#3U%f0O2S2:g00WJS2;!~u020Q26Q1:Q1;Q1<Q20Q1FO2Q1HQ1Fg00Y>S2<Q20g00Y[S2=Q27O1O2O2O2f8f1g00Z;S2>Q1^g00ZYS2?O1g00[ES2@Q!s3'eQ2>f1O2S2Ag00\CS2BQ2>!sB$\aS2Cg00]ES2D!s;'^0S2Eg00^OS2FQ2Fg00^oS2Gg00_OS2HQ!sQ&Q2EQ!sG$Q!sB$`3S2I!sB;WS2JQ2>g00aBS2KQ2>Q2!v5$Lg00aeS2Mg00bLQ2>Q13O2S2NO4g00boS2OO7Q!t#9Q!sz$Q2Ng00cOS2Pg00d6S2Q!s<$LQ!t6%!#6x+!#9V%S2R!#69$SO4Q2OO7O7Q1NQ2FO1Q!uT9!tNB!t5%DO2S2TQ2MQ2N!t#&S2U!u1CQ2P!sg'IO2!t_+S2VO8g00dY!sd,GO2S2Wg00e;f0f2g00emS2Xg00fGS2Yg00fgS2ZO2S2[Q1JQ!s9$gGf0f2O2Q2ZO3dg00h3!t;$Yf1O3O4S2\i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124!sr$!zy&f0!zx$f0Q!zr$Q2RO2S2]O2O2!sJ&1Df1!sJ%1!ue%2S2^!#HY$pB1124f0Q!#JT$2O2!zq%_i257__arith!tO$5O2i262Ha!tO$6!s+$0Q!uh-hRS2`Q1P!|j%O3!up%Q1^!{w$Q!|#,jAS2a!vz&!{x%!xVHYO2S2b!xV$L!wv&Q2WQ2\!v_%!vS%!vJ%!uj$Y!{P$f0!u4%g00j_!zR'!#Mw$2c!s6$8O1S2dO2S2e!~^$YQ2cO2!si'd!~t&Yg00kGQ2c!s9$S2fO2!v_+000S2g!sX'cO2S2hg00kdS2ig00l@!s]%f1O3pB0!sZ$0126S2jQ2hQ2i!s`'!sz/!sF$k!v\3Q!vWQSQ!~>$ld!ve,!uR%9O3S2l!vdF2]!te$!vd'i276__sat!sO%7i28!s6%!sY%8O9g00mGS2m!uM$;!s+]2iO2S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2g00mbS2wQ!tJ%2vQ!s2,u!s2-t!s2-s!s2-r!s2-q!s2-p!s2-o!s2-n!s2-i!s2$wO4S2xO4!s$5g00n>S2yQ2:O1eQ2XQ2@Q1MO1S2z!#:e%JQ2zg00oaS2{!sM$Q2{Q28O1O3dQ2Xg011GS2|g011fS2}!sA%2O:!#Gz%!#:p$:O4Q!#F~/9Q2]Q1!#F]%Q!#FX,!#?f~!#?fR!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/N26!#[ZD!s$~!s$~!s$~!s$~!s$~!s$~!s$?S2~O2S30Q2~!#b0/3!#vd'l!#sDU!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Tq!#zm0!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$8S32g013KQ1rQ1:g014hS33Q1YO1Q1qO3S34O1S35!#:q06Q!#u`/9Q2]Q2~!#u`,]!#u`,Q2!#g$$=Q30O1S37!#uY%9f1Q2>!#hk4A!#hf+C!#hf8!#rEVS!#r:/!#r7GQ!s_'!#t812!$+;3!#ly$3!$3m239O2S3:O3S3;!#t\5VO8!#jT:!#qV3]!#qV0]Q!t&%<O2O2Q!#q=0Q2_!#pz&!#pt7Q!#po%]Q2~!#po:!#m9Q!#p_$S!#p_I]!#ly+Q2eQ2gQ2jQ!#neb3;!tR$!#nMF3<!#nM/!#nC$!#n9&Q2m!vE$|Q32Q32O3Q2iQ2X!s7%O2Q2wO4Q2yQ36O1eS3=!sB$z!#C{%J!s1${!sC$!s-$1O1O3dS3>!si&2}!s:%2S3?!#k='!|M$36!#k=2:!#w0%!$3C5e!y}1@O2S3AQ31Q!}P3:Q3A!}P03A!}P23AQ!}H+:!}H~!}H5!#~#03@O2O3S3B!}^Z3BQ!|x%C!|xa3A!|x03A!|x&D!|x]!wI$!|xo3B!|xI3A!|xxC!|xMD!|x?3=Q3>Q!{o-!zl$!{o5;!{o=!s+$38O1S3E!#6{2FO2S3G!#N;+!#tg$25O2S3H!s-$!#:q-I!#Nd,pg016QQ1pO1S3J!sN1K!|o1;Q3GQ25!|o-G!|o3GQ2=Q3HO1S3L!|w&;!|w~!|wDF!|w%M!|w[M!#;W,7O1S3NO2S3OO3S3P!}2bG!}21GQ!t&%Q!}2^GQ25!}2pM!}2JG!}2xP!}2MQ!#;+G1pQ1p!#;+-1p!#;+-KO1eS3R!#;+&5!#;+/KO!#;+$I!#;+%S!#;+,I!#;+$T!~;+!|8$3K!~;3<!~;=>Q!~35UO2S3VQ3IQ!}@3<Q3V!}@1V!}@3VQ!}8+<!}8~!}8DU!}8%W!}8[WQ!|}%X!|}bV!|}1V!|}&Y!|}^V!|}sW!|}JV!|}xX!|}MY!#;1?RQ3SQ!{t-!w5%!{t4=!{t=f!{o1ZO2S3[!#:|34O2S3\!s-$!#:T-]g018=S3^f5O1!|F1=Q3[Q24!|F-[!|F3[Q2=Q3\!$ES'=!|K~!|KDZ!|K%_!|K[_!#:],6O1S3`!sw%a!|[b[!|[1[Q3`O2S3b!|[^[Q24!|[p_!|[J[!|[xa!|[Mb!#:ZA!$=8$!#:`%nQ1nO3S3cQ2nO2!$;X%!s4$!#:q&!s=$xO4!#:s%!{l$!$;J&z!|;&!#:t'!sD&!s2$]!$;A&!#:u&]!$;7/!|J$!sW&!~$2>Q1D!}T43O2S3d!s-$!}T/e!sO'\Q!#Yr%!$\q/3f!}h1!t%$23!}h'G!}`,1D!}`$d!}`+>!}`sU!|xM2T!|x-4O1S3g!|x%h!|xa1D!|x01DQ3gO2S3i!|x]!vn$!#XZoT!|xI1D!|xxh!|xMi!|x@x!|>$f!|:-3!|:0fO!|6%e!|63e!|60!zp$3fO4g01:2S3j!s>&?Q1Sg01:MS3k!{g$!{m%!$oy'!$oX-!{u,lO3O3S3mQ1`O3S3nO4!y0$!sx$@Q1SQ3mO4S3o!s9+2<Q1SQ2=!th$mO1!#Eq$pQ1`O4S3q!$L_&!sl,?!sl'!s6+!sT&O2S3r!t90nO4!sd%g01:jS3s!}_-!sm&Q1`O6f<O4Q3rQ1;Q3oQ3qQ1;g01<aS3t!sX&!$[w%g01>Rg01@9S3uQ1P!#>,$vQ1^g01AbS3wO1fAO5!tT&Ag01CQS3!$iC+f@!$ig0O2f0!sS&B!uN2C!uN'Q!wY+D!vL&1=!$q^,2S3yQ!wi%3lQ1_O3S3z!w=/EQ3yQ3lO4S3{!s9+2<Q3y!w='l!so'|Q1_O4S3}!w=5D!sl'!s6,!sT%O2S3~!t90z!w='Q!w80!sh&Q1_O6f0O4Q3~!w8${Q3}!s/$!w32Q!vw$Q!vr$F!vr+FQ!vm/E!vm<G!t~2H!t~'!vm,IQ1bQ!{C0cfH!#8+/40Q!$pP&!u~'JQ!$vk&Q1cfI!sU11O4S42!sP+2<Q1b!w'&4!#DL$2Q1uO4S43!w$5!t]$40!u$+I!sf10!sf-O2S44!t_/!u<%41!t}&!wE7!t,&Q1uO6fEO4Q4!uL$42Q43!wECK!wE+K!wE0J!wE<L!vE0K!$rE7M!uW0!sS+L!sS0!uk,!x#,N!s_&1hO2S45!x21!$ym'!$zH'!$z0-!s~+!$+F$46Q1tO3S47!xR/OQ45Q46O4S48!s9+2<Q45!wS'6!|@&49Q1tO4S4:!x>5N!sl'!s6,!sT%O2S4!t917!wy9!sh&Q1t!|@&4;!wy$8Q4:!wyCP!wy+P!wy0O!wy<Q!t~2R!t~'!w?,S!u|,1p!uw%<!wD1k!{u/=Q1sO3S4>!v{/TQ4<Q4=O4S4?!s9+2<Q4<!v{'=!v{'@Q1sO4S4A!v{5S!sl'!s6,!sT%O2S4B!t90>!v{9!sh&Q1s!v{'B!v{$?Q4A!v{CU!v{+U!v{0T!v{<V!t~2W!t~'Q2m!t9@X!t9+X!t90W!t91S4Cg01EDS4DQ1}Q1}g01E^S4EQ2@!so$!s-+1;g01F8S4FQ3wf0!t7'O3S4G!v~$J!sd%FcS4H!%0o$1HES4IQ3vO1S4JO3!sj%IiS4K!u/1f1fZO4g01KWS4LQ1{f1g01MHS4M!sd&Nf0O4!#G#$i293LB!$cq$9O2i2:2st!s4$:fPQ4D!u06Q!tq-Q4HfQO1Q!t_&Q!tZ4QfYO4Q!tU%QQ!tH/!tA%!up'Q2mQ!v'$!s7+!v1+!t;0P!t;&S4O!t>8PfXO4S4P!tA&PQ4N!sp+4S4QO2S4RO2g01Nn!t<-O2!tO$OQ4Rg01O\Q2@g01P:S4SQ2>Q2>O2O1S4TQ1{Q4T!ur2HQ1zQ1Yf0O2O1O3i2;1l!uT$;Q2X!sO%Q1|!t3$!#@?%g01PZ!u0&O1O6!uV2Ig01RT!t#+!s\'!%'/$Yg01T<!td%Q1YQ1Y!x[$T\O4S4!zG$eQ4Oe!uF$PQ4QQ2mg01VC!t=&fPO2!yQ%X7!vS/3S4V!s>%Yi!s>'XO2S4W!s<%[_!sT2X!s>%]S!s7$2S4Yg01_H!s4'ZO2S4[O2S4\O2S4]!w$%1JQ4Tg01a=!u`$1{!{-'bdS4^g01cBS4_!v,$KQ4_!vH$dgS4`Q4^Q4_g01e;S4aQ!sR$eOS4bg01ehS4cQ4_O4S4dg01fFS4e!sW$bQ!s?+f!{l$f_S4gfRO1O6g01hES4hQ4!$yy$4iO3S4j!z+$!$m`$1hgS4kf!#;C%!#ST$>g01jJS4lQ!s@%Q1jO2Q1Y!ze&<!s_%jjS4m!s_-<Q2<!sW&g01lLS4nQ!sG&1S4o!zN$n4S4p!y&,!#Jc$Yg01o^S4q!z7$!t@%4o!#NG%!|V%!#7=&i2<1rpB112<i2=3rid!s3$=S4r!|8$^Q4_!s+&!v},Q!vx'Q4dQ4ff3Q4gfT!zQ$!v8%2O2S4sO3S4t!s]>2Q4gfU!s]-1O2S4uO3g021FS4v!xg$^f5f3O3O1g021_S4w!v7,5O1Q!v2%5!#9n&xg0229S4yf3!v,%!sR'3!sR+!$,+$4zO2S4{Q4y!sc$2!$rQ0!v;'>2r2!v/$>i2?4rid!s4%?i2@2r1!s2$@i2A4rid!s4%AS4|!vW$SQ4^!~`$S4}g023eS4~!v&'~!v&&}Q4~Q4ag025HS50g026i!z@&2>g027GS51O4S52g027`!z[,2>Q51g028AO6S53Q4~O4S54Q4eQ50Q52Q!s:+5f!sN$_S56!{#%!w1$~!zz$57O3S58Q4E!wZ$_!#61&!wt8g02:CS59!uM%f3O!xc/iO3S5:!{2-2:`S5;!sR,S5<O2S5=!{>,5<!{k%!wZ%0!wZ$5>!|A-Q4l!sK+!|8'!y%$g02;=S5?g02<aS5@f0!y2$>DS5AO3S5BO1S5CQ1<Q4yf0O1!xo&0O1Q5<!{d'!#9D,<!{r,B2a!{s%B!%EW$S5DQ!x,$?hS5E!v;&5E!x,+5EQ4a!w9,5EO4S5F!wM0!s:%G!wM$AKS5H!wM,5E!wM%IO3S5J!wM0!vk%5B!s+$!vT13`O2Q!vH%!vE-!s<$1Y!~=/!uQ1C2gh!uK$Ci2D1b!s1$DS5KO2S5LO2S5MO2Q2XQ4TQ1{!#:w%rQ5M!xr'jg02C0S5N!~+<g02CLS5OQ4dg02C_S5P!#6M0O2S5QO6!sg+!z&,f0Q4sO3i2E1o!u/$Ef0Q1N!#7r%2D7S5R!sr$a!sx+O3S5Sg02DUS5T!s<0UQ!#7n,O3S5VQ!tX-O3S5Wg02DlS5X!s<0Yg02ELS5Z!s<0[g02EcS5\!s<0]g02F;S5^!s<0_Q4bg02FRS5`!s?0a!#5k$=O6S5b!|r/!uZ&Q4uO3S5cQ!v}-!sA'!s6+KQ4_p-0f0g02FkS5dQ2in10112E000210!s#$i2F1e!vb$FS5eQ2wQ4sf0O6Q5dg02GHS5f!#:K'!#5n%!}'2!#6'%!#:A4!#6;&!#:<&4{Q!#9r5Q!#9m'3O1Q4z!#9m1f0O2i2G2H!#^Y$Gi2H1H!s1$H!u+$!s+%<!s+$=!zD$|Q5L!z$'!s+%tQ!zE=4Q!yz>hQ4_f!zF$gO3!z#3Q!yz%5SQ5UQ5VQ5WQ5YQ5[Q5]Q!xI$Q!x6%4O=!#BZ%!x33!t,$3O2S5hO3!#;vBV!~e%sO3Q!#;0'6f4O3O1!uU>5Q4gfX!sa$!xL%5gf!s3$dQ5fQ!#;c-7!#;7'7!#T8%!#;1&!x&$xQ4yf!%:W%!wZ%I2H!#cH$Ii2J2H!%3S$J!s+$G!wg4>!s+$?!s+$@!s+$AQ2mQ5DQ5K!#:w%58!u>'!#;6/54Q55f2Q5O!s1$P!#:P0O2S5i!x-&~!x-,~!x-+~f2O2S5j!x-'S5k!x1&~!x1&}!#7:-O3S5lQ5T!s70m!#7H-O3S5n!tV/O3S5oQ5X!s70pQ5Z!s70qQ5\!s70rQ5^!s70s!s1$`!s:0t!u7%!yW-~!yW&~!yW&~f1O2O3S5u!v\/!sH'!s6+KQ4~!~k$Q!~f:!~a%!y8$jf0O6S5v!y;'!#>,FQ!#>$'5O!zm/iO3S5w!~q,!#={'5O3S5xO2S5y!#:M,x!#3M$!#=o4x!#3f0!#=F:x!#=F8f0O!zi%!zW5B!s+$0!#=4%5J!vd&!#=K05FQ5G!zB&F!zB05E!zB%z!zB%!s]$!#>5+!zB%5E!zB%{!zB,|!zB%!sU$!zB%5lQ5mQ5nQ5oQ5pQ5qQ5rQ!y&&t!si%!xt,!t5%!sf&!t0%!xt&}!u6/!sH'!s6+KQ5E!xtK{!xt%~!xt6!x?%!#?T%!x,1!#?T6x!#?T<!w_>C!s+$D!%5M&Q2mQ4VQ4]Q2m!#Xt'20Q!%Hp+PO2O4Q1;g02GgS60!sI&]g02IFS61fPO1O4S6!yp$!sE'3Ag02K4S63!sE'!si&LaS65!sJ&Gg02N?S66!sJ'7!si$!sE'Vg02P0S68!sE'9!#Ze+[Q3^!s=':O2S6;O2S6<O2S6=O2fOQ2mQ62Q6=!%7o&:O1S6>Q!t}&!ve$6>Q34!s8'3Q5N!s8'>!u=&Z!$Pg$4!vP$;g02Q_S6?!#T9&YQ2]Q32Q35Q1qfO!#sH%35O2S6@!#s2$g02S_Q1oQ1qO2O2S6AO9Q61fQO1f0O6!wb%!ty$4Q6<Q2X!tJ$3!tq43!tq>3A!tq,Q!tl/3A!tl,NQ6@Q!tL%3!tL67Q6;!u6&!wS&!#u\&3J!s8'!tL$!s8%2z!wk&Z!$?z$!v?,T6S6BQ1PfYQ3GQ1pQ3JfMO6Q66!tD69Q6:!tD'8!tD48!tD?V!uj/!t?'V!t?&LO6Q68!t?1fJ!%>$+Q4V!#YW$WQ4\!{]/!#wl%!}/$!s9'=!%^|&!%i:&6C!#ax&Vg02U`!$$_46DO4S6E!sm3!$Hg3!%gj36F!#b{'Q33Q1j!t#3GO4S6H!t#0w!sY1x!sY1O4S6I!sS,xQ1yO4S6JO2S6KO2S6LO2fI!wT$EQ6L!wT$>Q6C!#3n'3yQ6C!wL&!s4$2>!su&Zf0Q6DO4i2K1z!wQ$KfAQ6C!xS2HQ6K!s}'F!#4m+<Q6F!s}+4<!s}2G!xK&Kf2Q6F!sx2IQ6JfSfR!x=,W!x=%XQ4[Q50Q!#U73!s:%!#A#$1Q!#T0'57!tP%!sP:2Q5iO6Q!#@f250!#9JA!#?@'5uQ!#>'&g02WI!#6O&Uf]f4f3O5!#<,FX!uR%YQ4!#A-$!#R\2!s:%!#<7$1Q!#R5'5I!uR+!sP72Q5zO6Q!#;v2!uRD!#;v'5}Q!#:a&g02Y;!uK+4!#9qDQ4Ye!#@r&jQ5bQ5cQ1JQ5?Q5@f2O1Q5A!w_,!#IO-!#H8%h!#H8+g02ZnfVf^f5f4!tJ-!#GU:!#L>&4Ze!%Ip-2\b!#o='{!#AC$!#hP'MQ4UO!#iG+4eQ4Q!sc-f;Q4CeO4i2L2_!t3%Li2M2PS!s2$Mf1f0O2n211!#>I%1!#>R+212Hi2N4LC48!sT$N!sf%!sZEO4LC1!$1d$Oi2P4AUX!v{%P!sb'0!sb:!tp'Q2NL!s2$Q!t<ER3LC!#BA$R!toKS2ML!s2$Si2T3CXT!s3$Ti2U3CXB!s3$Ui2V3CXS!s3$Vi2W3CXU!s3$Wi2X3CXA!s3$Xi2Y3CX!#QR$Yi2Z3st!t5%Zi2[2MI!ta$[i2\5GUARD!s5$\i2]3GOT!s3$]i2^3LC!#AS$^i2_2L!vK%_i2`4NONE!s4$`i2a4auxv!s4$ai2b1m!s1$bi2c<CEIL_RANGE_!$62$co").
Qed.
End WithCeiling1.
