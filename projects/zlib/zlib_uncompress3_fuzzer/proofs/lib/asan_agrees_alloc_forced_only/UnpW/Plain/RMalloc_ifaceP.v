(* reloc-zl14c ed3d55d2e9168af430ccd95f7d7124d9 *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free MallocHINV MallocFacts_A Malloc_iface InitMem F_malloc_top Malloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import RMallocRep RMallocTree RMallocKit_B RMalloc_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require MallocFacts_inv2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMalloc_ifaceP () := KReplay.lz_vm "#$bMC99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only6M!s9$:!s,%Tree3memI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!tm>Z!tHI1C!u{@;bv_unsigned!tW>t!u682eq00!s@29Datatypes6option!w&/!sH:2!y#u3Lib4Step8rw_cellsC:!t2s4UnpW5Plain4PImg5psegs!ud<4list02I!ubx5Cells4cell00K!t1~!t1%4!ylA7Z_to_bv!z}@1!tu~!tu&2!wSB!tQ~!tQ'!t1~!t1'5!u\<3nat!u{>!sE$1C!sE+5Lists7ListDef6repeat!}Ry8RunConst3CAN!t1y3Mem7mem_inv!t0u4Spec!#9m%5minit!#3g~n:R!t9%Rep<ref_reserved!wd~onst4ATOPI!v[~oc6mstate00!uAy7InitMem?!#8V&_recastC!#:3;lengthK!#>zC!#<HAD!#5Z%_obligation_1!#A0{9!y5+>ctx_head!#;=%!vt~!vt/image!#@Z<3ad!#?F<6of_natC4!sF&9micromega;ZifyClasses7rew_iff!sMB9and_morphI!#9t>0!smB6eq_iffK!#A-:1!sfB5mkrelC!se78iff_refl!tQCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#8y?0I!sj5:ZM!su,!xE$!y{$!#DF=!#<i$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'!xy7!su%5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#BC=!v>$!t8J5!t8E3!wo<8B!uq&C!z`@CZ!sT$Checker_sou!xL?bool!#L+=!sF%1!t@A=!t@0C!{<<4find!#7R~em:rw_bytes_b!}2@!ySF7!#86<pow!#6273and01!#PU74True!w/4!sB/1C!#Gk}8!#:_$wf!t3~s;!t3%!wF$!t6~s:!t6%size!#9r8eq_ind_r!#?p~!#?p%2wz!#HF~oc>c_mmap_counter!t;~loc3ctx!vS~!vS+pw!u>~loc@c_free_meta_head!t=~loc<c_avail!t>$!t9~locB!t9/!y'%!t?~locG!t?0are!tD~!tD,Bc!t>&!sK$shift!yH~!yH%!uW,!yH~!yH&!t=0tail!yL~!yL4areas!#:|<mul!#7dx!#Sx'6SECRET!tQ<7mul_0_r!#Vl~!#Vl-?r!#P^~!#P^&3Arr4u64s!#6`~!#6`%5zero!t7~!t7+>ctx!{#$!vX&!#<~65proj1!#W3;3app!tx|=!s,%_ifaceP<!#Ty'app!yt~in=R!tG/5RHEAP!~B{PState7ps_ini!#cRy5Image9!#_y&Z!ww|<!#4`%locks5block!#o<~!#o<$:RAUXV_CELL!#X[9x!#IN92ex!#V1,7Sorting;Permutation!s2/!#a7v!#e{/strip!y~~ate4ps_m!#7@~!#7@-5rmre!~|}!#|:%HINV9HINV_from!v]~ate6ps_brkC!yI?@!s2-_refl!#Tn<prod00!wU~in>!#4y/P=!~b+_refK!vK~te!s,&!#Rzv!t5$5Stdio;stdout_!#oG~!#oG2;rregions_wf!tB~!tB09!|[$_ctx!t@~!t@0=!t@%globa!$$+~!vz3!tD$!#Fe$!#t_~!#t_/!u`%roup!tC~!tC8shadow!tC~!tC08rstatics!#n9=N00!#vO~oc6!|L%00C3!#tN$4base6lookupI!s:'gma!s'%00!#tv&7n!ty%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!#=^~oc9s_!~}&!$2vC1!tX~!w/$_base!#u,<modulo!#@e~oc5r_len!t2~loc;round_up_pg!t8~!t8$anges_fre!#cF83no!$9B9or!#Dpv!#PL4lr_lo!}x~loc4area!#G6~!t3%ptr!~@+decid!~@$prod_!~^&!~w3Z!~w<>!s]$!~z4!#3@,Z!sD-!uO~oc7s!#:}%!#S[;f!$+,=3snd!xL~!}h$kind!xM~!xM$6r_kindK!uA~!uA+3!{u~loc4ghdr!vN~!vN$8s!#@/&!t5~oc:s!$6y}!xn0s_atop!vS~!vS%secret!#7R76!#sr$!#?m/5empty!#>y/:gmap_!s>08fin_maps<!#?8$_!s\59!s\$fmap!s=0B!s=$partial_alter!s]6o!s]3!tR%merge!t47old!#@|5finmap!#:+75False00!v689!sC$_!#~/{3Arr6u64ar!#x4~!#x4&7active!#e#~!#e#&6usage!#hQ}5u8!vS~!vS-:unmap_seq!vV~!vV+8bouncess!#XZ~!#XZ2C!z@%_of_!#h$&'!{u23Nat!#pa|3ArrA!x?$!tR/!w5~!w5'2b8!#W]~!#W]0area_rep!t@~!t@0:rgroup!tA~!tA4;r!#Tt$_!#cu~!#cu,>!#cu'_init".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)

Section CANSEC1. Context {rc : runConstT}.
Lemma rregion_addr_facts : forall st m rid r,
  rmrep st m -> (s_regions st) !! rid = Some r ->
  4096 <= r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <= ATOP
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x94000 <= r_base r).
Proof.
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
    /\ 4096 <= r_base r /\ r_base r + round_up_pg (r_len r) <= ATOP
    /\ (r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x94000 <= r_base r).
Proof.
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
  rewrite Esnd in EA. atop_facts.
  assert (RP : 0 < round_up_pg (r_len r)) by lia. specialize (RI1 RP). lia.
Qed.

Lemma RHEAP_blocks_nodup_proof : forall s LB m, RHEAP s LB m -> List.NoDup (map blk_id LB).
Proof.
  intros s LB m (st & LB0 & HP & _ & _ & [_ AR]). pose proof (mf_nodup _ _ (MallocFacts_inv2.areach_facts_proof _ _ AR)) as ND.
  eapply Permutation_NoDup; [apply Permutation_map; exact HP|].
  clear -ND. induction LB0 as [|b LB0 IH]; cbn in *; [constructor|].
  inversion ND; subst. constructor; [|apply IH; assumption].
  intros HI. apply H1. apply in_map_iff in HI. destruct HI as (b' & E & HI'). apply in_map_iff. exists b'. split; [|exact HI'].
  unfold blk_slot, blk_id in *. rewrite E. reflexivity.
Qed.

Lemma RHEAP_block_range_proof : forall s LB m b, RHEAP s LB m -> In b LB -> rblock_range (blk_addr b) (blk_size b).
Proof.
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
  assert (32 <= round_up_pg (r_len r)) by (clear - IDX B0 SPAN S16; nia).
  unfold rblock_range. atop_facts. split; [lia|]. split; [|lia].
  rewrite EA. rewrite (conc_region' st (blk_slot b) r Hr). rewrite Esnd. unfold sstart_of. rewrite Hm. cbn [default from_option id snd].
  replace (r_base r + (snd bb + UNIT + get_stride (get_meta_rec st g) * idx) + UNIT * off)
    with (r_base r + snd bb + 16 + get_stride (get_meta_rec st g) * idx + 16 * off) by (unfold UNIT; lia).
  apply (mod16_slot (r_base r) (snd bb) (get_stride (get_meta_rec st g)) idx off); try assumption; lia.
Qed.

Lemma RHEAP_blocks_disjoint_proof : forall s LB m b1 b2,
  RHEAP s LB m -> In b1 LB -> In b2 LB -> blk_id b1 <> blk_id b2 ->
  blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1.
Proof.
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
  a < ATOP /\ (RCTX <= a < RCTX + 928 \/ RMLOCK <= a < RMLOCK + 4 \/ RLIBC <= a < RLIBC + 0x38
                        \/ RGOT_SSP <= a < RGOT_SSP + 8 \/ RSSP_GUARD <= a < RSSP_GUARD + 8 \/ a < 0x10000 \/ 0x94000 <= a).
Proof.
  intros MR RF. pose proof MR as (WF & _). pose proof WF as (_ & WR & _).
  destruct RF as [R1|[R2|[R3|[R4|[(ak & ar & Hak & Rak)|[(b & gh & Hb & Rb)|[(q & rq & v & Hq & Kq & Rq & Cq)|[R8|R9]]]]]]]];
    unfold RCTX, RMLOCK, RLIBC, RNEED_LOCKS, RPAGE_SIZE, RGOT_SSP, RSSP_GUARD in *. atop_facts.
  - lia. - lia. - lia. - lia.
  - destruct (rarea_conc st ak ar WF Hak) as (ra & Hra & Ca & Sa0 & Sa1 & _ & NK & RB0 & RBAL & RBC).
    destruct (WR _ _ Hra) as (_ & _ & _ & _ & RFa). pose proof (rreserved_disjoint1 _ _ RFa) as D. atop_facts.
    pose proof (round_up_pg_ge (r_len ra)). lia.
  - destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & _ & RB0 & RBC).
    destruct (WR _ _ Hrb) as (_ & _ & _ & _ & RFb). pose proof (rreserved_disjoint1 _ _ RFb) as D. atop_facts.
    pose proof (round_up_pg_ge (r_len rb)). lia.
  - destruct (WR _ _ Hq) as (_ & _ & _ & RC & RFq). pose proof (rreserved_disjoint1 _ _ RFq) as D. atop_facts. lia.
  - lia. - lia.
Qed.

Lemma RHEAP_frame_proof : forall s LB m m' W,
  RHEAP s LB m -> munch W m m' -> wmono psegs m m' -> Forall (rclient_write_ok LB) W -> RHEAP s LB m'.
Proof.
  intros s LB m m' W (st & LB0 & HP & Hst & MR & HI) MU WM FW. exists st, LB0. split; [exact HP|]. split; [exact Hst|].
  split; [|exact HI].
  destruct HI as [_ AR]. pose proof (MallocFacts_inv2.areach_facts_proof _ _ AR) as MF.
  pose proof MR as (WF & _). pose proof WF as (RS & WR & DJ & WA & WG).
  eapply (rmrep_transport_unowned st m m' W MR MU WM).
  intros lo hi a Hin Ha RF.
  pose proof (proj1 (List.Forall_forall _ _) FW _ Hin) as CW. cbn [fst snd] in CW.
  destruct (rrepfoot_where st m a MR RF) as [AC AW].
  destruct CW as [CW|[CW|(b & Hb & B1 & B2)]]; cbn [fst snd] in *.
  - atop_facts. lia.
  - unfold RMLOCK, RLIBC, RCTX, RERRNO, RATP, RGOT_SSP, RSSP_GUARD in *. atop_facts. lia.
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
Proof. vm_compute. reflexivity. Qed.

Lemma u64arr_of_rw_cells' : forall m A n bs k, rw_cells psegs m A [CB n bs] -> bs = u64s (repeat (wz 0) k) -> (n = 8 * k)%nat ->
  u64arr psegs m A (repeat (wz 0) k).
Proof.
  intros m A n bs k [[Hwf HB] HW] -> Hn. cbn [cells_bytes cbytes app] in HB. rewrite app_nil_r in HB.
  split; [exact HB|]. cbn [cells_size csize] in HW. rewrite repeat_length. replace (8 * Z.of_nat k) with (Z.of_nat (n + 0)) by lia. exact HW.
Qed.

(* [comment removed for export] *)
End CANSEC1.
Ltac rimg_chunk NONE m A cs H :=
  let bs := eval vm_compute in (cells_bytes cs) in
  assert (H : rw_cells psegs m A cs);
  [ apply (rw_cells_recast psegs m A [CB (length bs) bs] cs);
    [ apply (rw_cells_image0 psegs m A bs);
      [ intros a Ha; apply NONE; cbn [length] in Ha; lia | vm_compute; reflexivity | lia | cbn [length]; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  | ].

Section CANSEC2. Context {rc : runConstT}.
Lemma RHEAP_init_proof : forall (m : mem) (auxv : word),
  (forall a : word, 0x93328 <= bv_unsigned a < 0x936d0 -> m a = None) ->
  rw_cells psegs m 0x932b8 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m 0x932c0 [C8 auxv; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 0);
                            C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)] ->
  rw_cells psegs m 0x21cb0 [C8 (Z_to_bv 64 0x93298)] ->
  rw_cells psegs m 0x93298 [C8 CAN] ->
  mem_inv psegs m ->
  RHEAP (ps_init (reservedZ psegs) ATOP) [] m
  /\ rw_cells psegs m RAUXV_CELL [C8 auxv].
Proof.
  ltac2:(KReplay.run1z (kr_t_RMalloc_ifaceP ()) [] "#&Jlp%1p%2p%3p%4p%5p%6p%7p'2g0000g001XS10g002;S11g002YS12Q!s%1g003>S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q1:g003cS1;g004>S1<g004ZS1=!sw/58S1>!s4$>!s='>!s2=4O1!s$,S1?!s,%@!s8,A!sG1Bg005]S1CQ19f0O2S1DO2S1Eg006GS1FQ1DQ!t^-!tV->!s/1?!s~/!t21GO2O2g006cS1Hg007=S1IQ10Q11Q!v>%JO1S1KO1f3f1O1g007_S1LQ1KO1O3pB1000i201apB1120g008AS1Mg009eS1Nf2!tq1>!tk12Q!uv%S1OO1S1P!tg,Q!s/'Rg00;MS1Sg00;mS1Tg00=PS1Ug00?3S1VQ1J!t2$3O1O2O1S1WQ1SQ1TQ1UQ!sD$g00?YS1XO2S1YO1S1Z!sG'!s/3g00@7S1[!s^$9Q!sY%\!ul$AZS1]Q1TO1O3S1^O3S1_O3!s$$4Q1MQ1Nf3!wT4!uj+!uT$`!wC3a!tD+B:S1bf2O1!t_'bQ1\O1S1c!s7-!tb%=!t-7>!uu%!s|$dO1S1e!t6+!v1$f!sm7!xM$g!sG%h!sG'!t?G2Q18!uB3i!sn%j!uI+C]S1kg00E@S1lQ!s%~!s%Tg00E_!u0,m!s/'nO1S1o!uO1O1S1p!s93!sI5q!sIErg00F>S1sQ1KQ1YQ1rO3O2Q!yk-tO3S1u!yk&3S1v!yr-4!~H7!#4%7>Q16!tXAw!xQ@!s~+P!s^3xO!z_$!u#'!tj+5Q1x!sy+g00F]p,2rcO1!sT/S1yO4g00H@Q1Nf6O2g00IbS1zQ1Xg00KFS1{g00M;S1|!se'3S1}g00N_S1~g00PFS20Q1Nf8!v'7!#6;02!|X+kg00R4S22!w>$SQ1Kg00RTQ1J!tH%S7!s1%O2O3S23!sI%Q!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/h]!#=9%!#3T%24!s1'!s$3S25!sA;!sI,6!sIC!s$cS27O2S28Q27!#5l/29g00SjS2:f0O1g00U\S2;!~d%21Q27Q1:Q1;Q1<Q21Q1DO2Q1FQ1Dg00WJS2<Q21g00WgS2=Q28O1O2S2>O2O2f8f1g00XGS2?!sg-CQ19f!sL$@O2S2AQ1FQ2@Q!so$Q2=!#9eU!s%RrO1!s$aS2BO1S2CO2S2DO2S2EO2Q1;Q!uB2!#Dh83!sr3FO2S2GO2O2S2Hg00XnS2IQ2AQ2E!sx2g00YWS2Jf0i211xpB0121Q2FO1S2KO2S2LO2g00Z5S2M!sg$Ag00Z[S2Np-0Q2AO2Q1H!s1%Q2AO3eO3g00[5S2OQ2JQ2J!t;$Jf0!t$&!s4$Q2Jg00[ZQ1Ff1f0O2O1i221y!sJ$2!sP%S2P!ts$@Q2N!sY$!xH$QQ2DQ2Lg00\8S2R!t1&!s%0<!t=/!s1:<!sS'N!tY%\^!td+]AQ2<!td&4O2i231m!s]$3i241n!s1$4S2S!yp$1!tk'1O2Q2CQ2Kg00]eS2Tg00^JS2U!tg-=!s%$!t_9U!so'=f0O1O!uz+VQ2BQ2F!sD'FO2O<OBO<O6f0O4Q2HQ2JQ1]g00^iS2W!|z$_US2XQ!s3&`5Q2J!|%%Yg00`SS2ZQ2J!sB$a1S2[g00aUS2\!s;'b@S2]g00b_S2^Q2^g00c?S2_g00c_S2`Q!sQ&Q2]Q!sG$Q!sB$dCS2a!sB;gS2b!v|%eRS2c!vP'S2dg00f5S2eg00f\!uB$3O2S2fO4g00g?S2gO7Q!t#9Q!sz$Q2fg00g_S2hg00hFS2i!s<$dQ!t6&F!#>a$jO4Q2gO7O7Q1LQ2^O1Q!uB9!t<B!s{$1BO2S2kQ2eQ2f!t#&S2l!twCQ2h!sg'GO2!t_+S2mO8g00hi!sd,_O2S2ng00iKf0f2Q2Ng00j=S2og00j]S2pO2S2qQ1HQ!s9$k=f0f2O2Q2pO3dg00k!u}$1Xf1O3O4S2ri254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!zG$8!sr$!#6l%f0O2Q1Ff0Q!#3h$!s?&1Bf1!s?%1!uU%2S2s!#Px$pB1128f0!#7N%3O2!zO%ti297__arith!tD$9i2:3Ha0!s3$:O2i2;2Ha!tQ$;!s+$0Q!uj-lHS2uQ1N!#9H$O3!ur%Q1]!{b$Q!{j,n1S2v!vw&!{c%!xSHXO2S2w!xS$d!ws&Q2nQ2r!va%!vU%!vL%!uw$X!{;$f!u4%9!tV3Q!tQQjQ!{{$nO!t_-=!#8;+S2xO2Q19O3S2y!tkF2Gg00o2Q2x!sm$!#<A%z!t}/<Q2>Q2zO2e!zL$oOS2{g00ojS2|Q1;Q!s+\2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2g010FS37Q2{Q2|Q36Q!s2,5!s2-4!s2-3!s2-2!s2-1!s2-0!s2,2~!s2-}!s2-|Q37Q37O4S38O4!s$5g010bS39Q!#@i$O1eQ2NQ2XQ1KO1S3:!#A@%HQ3:g012GS3;!sQ+Q3;Q29O1O3d!s[$Ug013oS3<!s<%2O9!#NZ%!#A[$!s\%4g015VS3=!zR%!s+$H!t?$T!#Vw,g0164S3>!t7&!s=&[Q3>Q1X!yG$3?!s</g017Zg019GS3@f2!#>x&!sv/:iS3Af2g01<OQ!sK+!#X</!sF&>>!sF;>g01?iQ!t18!sD%AZ!sD?CP!sD;!tH%EA!thAG0!sFAH_!sF2!#S,'!s$6Q2:!sQ$3i2<1zpB012<!xk'TO!ww$!sn$g01JPg01JmS3B!#Rt%Q1X!s?$LSQ!s:+O1O6!x:-g01M4S3C!sD$f1O2!sw'3S3DeQ3DQ3=!t:/2!#3b$!xu%!yM$;!#7D$4i2=1l!tn$=f1Q!sx'!|{$Ef0O6!sU&:Q21Q3EO4Q!#TO$;Q2G!v@'kQ!#T%,!#M7~!#M7R!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/N27!#I28!s$~!s$~!s$~!s$~!s$~!s$~!s$KS3FO2S3GQ3F!#oY/3H!zD$TQ1k!#mUT!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%O2B!#\0&!s$~!s$~!s$~!s$~!s$~!s$~!s$YS3Ig01NlQ1sQ1:!#eM&Q1rO3S3JO1S3K!#8|0LQ!$%F$;Q2GQ3F!$%F,G!$%F,Q2!s7$2=Q3GO1S3MO2S3NO2O2f;f1Q!$%:+G!#{f$3O!#}r,!s^%IO1S3PO2S3QO2S3R!#qg$!sO2!$>,82!$?I+S3S!ug3TO2S3UO2O2S3VQ2IQ3OQ3R!t$3!#{',3TO1S3WO2S3XO2Q2M!sX$OQ!$#1$3O!$#1'!s=$O3eO3Q!$#+=!#~]'QQ3QQ3XQ!#~M_S!t{$G!#|W&G!#l3$!s1$Q2GO3eQ3PQ3WQ2TQ!#}kKVQ3IQ3T!sz&3TO2O<S3Y!#}V,3V!uR$!#s02Y!#s'+[!#s'8!#zYVj!#zN/!#zKGi!s_'c!u8'S3ZO3S3[!#|=5mO8!#t1:!#y<3G!#y<+!yZ%Q!#x{0Q2!#y~$9!#xY&!#xS7Q!#xN%GQ3F!#xN:!#vvQ!#x>$j!#x>IG!#x>j3[!tF$!#wqF3UQ!#w_23N!#w_&Q2{!v9$U!z9$IO3Q2|!#sr$Q3IO2Q37O4Q39Q3LO1eS3\Q2NQ3:!#FJ%H!s1$;!sC$!s-$HO1O3dS3]!si'<!s:%2S3^!#t['!#4p$L!#m]'<!$3q<d!#3H0_O2S3`Q3HQ!#5e'<Q3`!#5e/3`!#5e13`Q!#5]$aO2O2f<!#5]-3`!#5]%b!#42+3`Q!#5U$cO2S3d!#5U%!sG2!{?$e!#4z$fQ2IQ3bQ3d!sM4WO2S3g!#4j%bQ3b!#4j&b!#4j+bQ3b!#4jOcQ3g!#4jb3`!ur$!#3n$`!#4j'!s=$!#4j+!#4%0fQ!#4%~!#4%0!$0b03_O2O3S3h!#4?Y3hQ!#44$i!#44`3`!#44,e!#44b!zw$!#44n3h!#44H3`!#44ki!#44Le!#444a!#44'3\Q3]Q!#3',!|N%!#3'+=Q!$?v>>Q3SO1S3j!#?Z2kO2S3l!#So+!#zC$26O2S3m!s-$!#BB-n!#T@,qg01PKQ1qO1S3o!sN1p!#4'%=Q3lQ26!#4',l!#4'2lQ2=Q3mO1S3qO2S3rO2O2f=!#43/l!#43%s!#3C,!s^$!tK%tO2S3uO2S3v!#4;%!sO11=Q17O1S3wO2S3x!#4C$yQ2IQ3sQ3v!sU3!#B?-wO1S3zO2S3{!#4S%sQ3s!#4S&s!#4S+sQ3s!#4SOuQ3{!#4Scl!t~$!#4S$l!#4S+lQ3lO3eQ3tQ3z!#B?Q1qQ3w!sz'w!#B?$|!#5<-yQ!#5<~!#5<?k!#5<$}!#5<Z}!so'!xw$~O3S40!#5Gal!#5G,x!#5GclQ26!#5Go}!#5GIl!#5Gj40!#5GLx!#5G4r!#BU41qQ1q!#BU-1q!#BU-pO1eS41!#BU%!#4_$!#BU'p!#BU%n!#BU$42!#BU,nO1O2S43!#6P'=!|G$p!#6P'>!#6P<>Q!#6H344O2S45Q3nQ!#5U'>Q45!#5U/45!#5U145Q3qO2S46O2O2f>!#5M-45!#5M$47!#4M+45Q3tO2S48O2S49!#5E$!sG3wO2S4:O2O2S4;Q2IQ47Q49!sM4zO2S4<!#5,$47Q47!#5,%47!#5,'!s=$!#5,N48Q4<!#5,b45!ur$N!yf$5!#5,'!s=$!#5,+!#4D/4;Q!#4D~!#4D>44O2O3S4=!#4DY4=Q!#49$>!#49`45!#49+!xl%!#49^!zw$!#49n4=!#49H45!#49k>!#49K4:!#49346!#49'41Q42Q!#30,!~6$!#30,?!#30<e!#3'0?O2S4@!#BM35O2S4A!s-$!#A},4Bg01R4S4Cf7O1!#3Z%?Q4@Q25!#3Z,@!#3Z2@Q2=Q4A!#56$DO2O2f?!#3_/@!#3_%E!~o-!s[$1pO1S4FO2S4GO2S4H!#3g%!sO11=Q16O1S4IO2S4J!#3o$KQ2IQ4EQ4H!sU3!~>-4IO1S4LO2S4M!#4#%EQ4E!#4#&E!#4#+EQ4E!#4#OGQ4M!#4#c@!t~$!#4#$@!#4#+@Q4@O3eQ4FQ4L!#B-RpQ4I!sz'I!$[t14KQ!#4e~!#4e??!#4e$N!#4eZN!so'I!so%O!#4ma@!#4m,J!#4mc@Q25!#4moN!#4mI@!#4mkO!#4mLJ!#4m4D!#B$-!$UP$!#B-%nQ1nO3S4PQ2}O!$TH&!s4$!#B?&nO2Q!$Ss$Q39Q!#4,$!$S^%3:!#4T%!#BB&!sD'!s2$B!$SQ,Q3<!s7%!$SL+?!|Y$!sW%!#6:&@Q1B!#5f34O2S4Q!s-$!#5f-R!sO&3?!s</S!#5p%!sp$24!#5p&E!#5h+1BQ2=Q4Q!#5h$TO2O2f@!#5h-1B!#5h%U!#4h+!s[%1mO1S4VO2S4WO2S4X!#5h%!sO11=Q14O1S4YO2S4Z!#5h$[Q2IQ4UQ4X!sU3!#5h-YO1S4\O2S4]!#5h%UQ4U!#5h&U!#5h+UQ4U!#5hOWQ4]!#5hb1B!t~$N!t<$BO2Q4VQ4\!#5YRmQ4Y!#5Y&Y!#5Y2[Q!#5Yol!#4qL2k!#4q&Y!#4q$^!#4q`1B!#4q,Z!#4qb!{3$!#kJok!#4qH1B!#4qk^!#4qLZ!#4q4T!#^<+8Q39Q4S!#43,4!#43/S!#4/%R!#4/2R!#4//@Q1BQ4SO4g01SfS4_!s>&AQ1Rg01TAS4`Q1T!#4>&!%:`'!%:?-!#4#+aO3O3S4bQ1_O3S4cO4!xw$!sx$BQ1RQ4bO4S4d!s9+2<Q1RQ2=!th$bO1!#4>$eQ1_O4S4fO2!yC%!sl,A!sl'!s6+!sT&O2S4g!t90cO4!sd%g01T^S4h!sf-Q1_O5f>O4Q4gQ1;Q4dQ4fQ1;g01VRS4ip,2rcg01XCg01YiS4jQ1NO1Q!%2a+2S4kQ1]g01[OS4lO1fC!tc+Cg01];S4m!vC'bfB!$`H/4O2f0!sS&D!uH2E!uH'Q!wS+F!vF&1=!#{t+O2S4nQ!wc%4aQ1^O3S4o!w7/GQ4nQ4aO4S4p!s9+2<Q4n!w7'a!so'qQ1^O4S4r!w75F!sl'!s6,!sT%O2S4s!t90o!w7'Q!w2%!sa&Q1^O5!#50$s!w2$pQ4r!s/$!w,%Q!vg$Q!vb$H!t6+HQ!v]/G!v]<I!tn2J!tn'!v],KQ1aQ!{,0bfJ!sw/S4tQ!%:s&!un'LQ!%A<&Q1bfK!sU1uO4S4v!sP+2<Q1a!vs'u!vs%Q1vO4S4w!vp5!t]%t!u$+K!sf1t!sf-O2S4x!t_/!x^&u!t}&!w50!s~&Q1vO5fGO4Q4x!w+$vQ4w!w5:M!tS+M!w50L!w5<N!v50MO!%<e6O!uG0!sS+N!sS0!u[,!wo,P!s_&1gO2S4y!wz1!%D-'!%Da'!%DI-!$j30S4zQ1uO3S4{!xB/QQ4yQ4zO4S4|!s9+2<Q4y!wC'z!{x'}Q1!xS$~!x-5P!sl'!s6,!sT%O2S50!t90{!wi2!sa&Q1u!{x&5!s~$4|Q4~!wi:R!t6+R!wi0Q!wi<S!tn2T!tn'!w/,U!ul&3tO2S51!w/1j!{P-52Q1tO3S5!|&0VQ51Q52O4S5!t3'VQ2<Q51!vf&5!$nm%S55Q1tO4S56!vf5U!sl'!s6,!sT%O2S57!t90!{Q3!sa&Q1t!vf'7Q1;Q54Q56!vf:W!t6+W!vf0V!vf<X!tn2Y!tn'Q2{!t07Z!sP+Z!t00Y!t01S58g01^hS59Q1~Q1~g01_BS5:Q2X!so$!s-+1;g01_\S5;Q4lf0!t7'O3S5<!ve$H!sd%`GS5=!%Rb$1akS5>Q4kO1S5?O3!sj%cNS5@!$qj%f\O3g01e<S5A!u9%1{f1g01fjS5B!s`&Cf0O5O2O2O2i2>3LB!#F:$>O2i2?2st!s4$?fRQ59!u+6Q!tm-Q5=fSO1Q!t[&Q!tV'Sf[O3Q!tQ-SQ!tD/!t=%!uh'Q2{Q!u{$!s7+!v%+!t70R!t7&S5D!t:/RfZO3S5E!t=/RQ5C!sl+5S5FO2S5GO2g01hO!t8-O2!tK$DQ5G!$u2$g01i=S5!$6v$JO2O1S5IQ1{Q5I!uh2=Q1zQ1Xf0!#>t,3O1O3!uS$=Q2N!sT%Q1}!t6$!#?J%g01i]!$vt$!uL->g01kW!s{+Q!#?w43O1Q1XQ2gg01m>O4S5JO1O3eQ5De!u:$EQ5FQ2{g01ng!v7&O2!y7$20[!vH0K!s<%2M!s<%ZO2S5L!s:%4C!sP0M!s<%67!s7$2S5Ng027l!s4'OO2S5PO2S5QO2S5R!vl$g029a!tO2;RS5Sg02<0S5T!uq$IQ5TO1g02=WS5UQ5SQ5Tg02=kS5VQ!sR$>?S5Wg02>XS5XQ5TO4S5Yg02?6S5Z!sW$WQ!s?+[f1g02?OS5\fTO1O6g02A7S5]Q5Tf0O2S5^O3S5_!yf$FQ1Xg02AYS5`!${v$!y}&2Jg02C>S5aQ!s@%Q1iO2Q1X!zG&<!s_%C^S5b!s_-<Q2<!sW&g02EBS5cQ!sG&1S5dO2!#E--!#La$g02FlS5e!yp$!t9%5d!#Lj%!|1%!#6O&i2@1rpB112@i2A3rid!s3$AS5f!{k$SQ5T!s+&!vv,Q!vq'Q5YQ5[f3Q5\fVO1O6Q!v1%2O2S5gO3S5h!s]>2Q5\fW!s]-1O2S5iO3g02HVS5jQ1HQ5Sf5f3O3!us$HoS5k!v0,5O1Q!v'%5!#9$&lg02IIS5mf3!v,%!sR'3!sR+!$Cu$5nO2S5oQ5m!sc$!v/+!s+/i2B2r2!v/$Bi2C4rid!s4%Ci2D2r1!s2$Di2E4rid!s4%ES5p!vW$HQ5S!~A$S5qg02K2S5r!v&'r!v&&qQ5rQ5Vg02LWS5sg02N:!z9&!yB$NXS5tO4S5ug02O1!zT,2JQ5tg02ORO6S5vQ5rO4S5wQ5ZQ5sQ5uQ!s:+x!zx$P0S5y!zx%!w1$r!zs%zO3S5{Q5:!wZ$T!#5d&!wt8g02QVS5|!uM%f3O!xc/!{d$}!{'/R3S5~!sR,S60O2S61!{7,60!{d%!wZ%0!wZ$62!|:-Q5a!sK+!|1'!y%$g02RPS63g02T6S64!%MW$2U[S65O3S66O1S67Q1<Q5mf0O1!xo&0O1Q60!{d'!#8w,@!{r,F2a!{s%F!%fu$S68Q!x,$WAS69!v;&69!x,+69Q5V!w9,69O4S6:!wM0!s:%;!wM$XfS6<!wM,6!%iu$6=O3S6>!wM0!vk%66!s+$!vT14IO2Q!vH%!vE-!s<$1X!~=/!uQ1G2gh!uK$Gi2H1b!s1$HS6?O2S6@O2S6A!#:K$1HQ5Ig02ZMfRO1Q1{!#;l'!zQ$\6!s=%!%]c,6B!sD+][!sD%XO3S6CO2Q2NQ5IQ1{!t&%6BQ6C!#^<&!#4b,!s8&XO2O4!#AW$5fQ6A!z='_g02_BS6D!#3O;g02_^S6EQ5Yg02`1S6F!#7i0O2S6GO6!sg+!{M,f0Q5gO3i2I1o!vR$If0Q1L!#96&`IS6!~%$5V!sx+O3S6Ig02`gS6J!s<0KQ!#92,O3S6LQ!tX-O3S6Mg02a>S6N!s<0Og02a^S6P!s<0Qg02b5S6R!s<0Sg02bMS6T!s<0UQ5Wg02bdS6!tw1W!#76$=O6S6X!~=/!uZ&Q5iO3S6YQ!v}-!sA'!s6+IQ5Tp-0f0g02c=S6ZQ2|n10112I000210!s#$i2J1e!vb$JS6[Q37Q5gf0O6Q6Zg02cZS6\!#;g'!#79%!~N2!#7N%!#;]4!#7^&!#;X&5o!#;;4Q!#;6'3O1Q5n!#;61f0O2i2K2H!#^Q$Ki2L1H!s1$L!u&$!s+%@!s+$A!zB$pQ6@!y~'!s+%hQ!zC=4Q!yx>]Q5Tf!zD$]!#CH%!y}-Q!yx%6IQ6KQ6LQ6MQ6OQ6QQ6SQ!xG$Q!x4%4O=!#C`%!x13!t,$3O2S6^O3Q!#=?AX!#4-$gO3Q!#<Q'6f4O3O1!uU>5Q5\fZ!sa$!xJ%6]f!s3$ZQ6\Q!#=+-7!#<X'7!#TV%!#<R&!x$$lQ5m!s@$!wZ+M2H2!wO$Mi2N2H!%Mh$N!s+$K!wg4B!s+$C!s+$D!s+$EQ2{Q68Q6?!#<@&{!u>'!#<W0wQ5xf2Q6EQ5w!}N$!#;q-O2S6_!x-&r!x-,r!x-+rf2O2S6`!x-'S6a!x1&r!x1&q!#8[-O3S6bQ6J!s70c!#8i-O3S6d!tV/O3S6eQ6N!s70fQ6P!s70gQ6R!s70hQ6T!s70iQ5uQ6!tY1j!u7%!yW-r!yW&r!yW&rf1O2O3S6k!v\/!sH'!s6+IQ5r!~i$Q!~d:!~_%!y8$`f0O6S6l!y;'!#?NFQ!#?I'5O!zm/^O3S6m!~o-~!sM,S6nO2S6o!#;n,n!#3K$!#?84n!#3d0!#>g:n!#>g8f0O!zi%!zW5F!s+$0!#>U%6>!vd&!#>l06:Q6;!zB%6:!zB069!zB%p!zB%!s]$!#?V+!zB%69!zB%q!zB,r!zB%!sU$!zB%6bQ6cQ6dQ6eQ6fQ6gQ6hQ!y&&j!si%!xt,!t5%!sf&!t0%!xt&s!u6/!sH'!s6+IQ69!xtKq!xt%t!xt6!x?%!#@u%!x,1!#@u6n!#@u<!w_>G!s+$H!%QV&Q2{Q5KQ5RQ2{!#Yh'2!%I|+RO2O4!#Pf$d9S6u!sG&Gg02eZS6vfRO1O4S6w!u'$!sE&3`g02gES6x!sE'y!si%hoS6z!sJ&lg02jOS6{!sJ'|!si$!sE&45g02l=S6}!sE'~!#[W+@Q4C!s=&70O2S71O2S72O2S73O2fOQ2{Q6wQ73Q2!%N,$:O1S74Q!t}&!vc$74Q3J!s8'3Q6D!s8&74!u=&\!$c<$4!vN$=g02miS75f[Q2GQ3IQ3KQ1rfO!#s7%3KO2S76!#ry$g02oiQ1oQ1rO!tc$7O8Q6vfSO1f0O!#tE$L!tr$yQ72Q2N!tC$x!tj4x!tj>3`!tj,Q!te$3`!te,NQ76Q!tE%x!tE6|Q7!$Ei&!wE&!#uD'o!s8'!tE$!s8%3:!w]&\!$Jp$!v1+30@S78Q1Nf[Q3lQ1qQ3ofMO6Q6{!tD6~Q70!tD'}!tD4}!tD>45!uc/!t?&45!t?&LO6Q6}!t?1fJ!%Yy+Q5K!#ZS$LQ5Q!{M/!#wT%!|w$!s9'=!&%R&!&3a&79!#b\&Ug031l!%Xn%!#fV,7:O4S7;!sm3!$X23!&2937!#l?+Q3>Q1i!t#3=O4S7>!t#0w!sY1x!sY1O4S7?!sS,xQ1yO4S7@O2S7AO2S7BO2fIQ2{Q7;Q7!$&Y&79!#3^'4nQ79!wL%!s4%2J!su&\f0Q7:!wL&<fAQ79!xN17>Q7A!sx'<!#4X+1Q7<!sx+51!sx2=!sx+2Q7<!sx2?Q7@fUfT!x8,L!x8%MQ5!#>E$!#VC3s!#@j+1Q!#U<+z!tP%!sP:2Q6_O6Q!#@Q3s!#95A!#?''6kQ!#=n&g033R!#6:$Wf_f4f3O5!#;nFM!uP%NQ5O!tG$!#Sf3s!#;x+1Q!#S?'6=!uP+!sP72Q6pO6Q!#;_3s!#;_J6sQ!#:J&g035D!uK+4!#9ZDQ5Ne!#@[&_Q6XQ6YQ1HQ63Q64f2O1Q65!w],!#I8-!#Gy%^!#Gy+g0377fXf`f5f4!tJ-!#G>:!#L#&5Oe!%eb-38k!#i+&!#A&$!#i<0BQ5!#zj%!#iA$eQ5F!sf-f;Q58eO4i2O2_H!t0$Oi2P2PS!s2$P!%xT$n211!#>5%1!#>>+212Li2Q4LC48!sT$Q!sf%!sZER4LC16!sT$Ri2S4AUX!#If$S!sb'0!sb:!tp'T2N!s2%T!t<EU3LC!#B,$U!toKV2ML!s2$Vi2W3CXT!s3$Wi2X3CXB!s3$Xi2Y3CXS!s3$Yi2Z3CXU!s3$Zi2[3CXA!s3$[i2\3CX!#Q>$\!u;'212\i2]3st!tA%]i2^2MI!tm$^i2_5GUAR!#Lk$_i2`3GOT!s3$`i2a3LC!#AK$ai2b2L!vW%bi2c4NONE!s4$ci2d4auxv!s4$d!s+$3o").
Qed.
End CANSEC2.
