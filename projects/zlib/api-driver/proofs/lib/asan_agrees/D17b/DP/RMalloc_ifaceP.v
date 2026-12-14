(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]




 *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrP.v md5                                 , map                *)
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require Import F_malloc_free MallocHINV MallocFacts_A Malloc_iface InitMem F_malloc_top Malloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require Import RMallocRep RMallocTree RMallocKit_B RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require MallocFacts_inv2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_RMalloc_ifaceP () := KReplay.lz_vm "#$B3C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees6Malloc:!s,%Tree3memI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!tm>Z!tHI1C!u{@;bv_unsigned!tW>t!u682eq00!s@29Datatypes6option!w&/!sH:2!x`V3Lib4Step8rw_cellsC:!skT4D17b2DP5DPImg5psegs!t|<4list02I!tzY5Cells4cell00K!sje4!xFA7Z_to_bv!yW@1!tVf2!vNB!t2g!sjg5!tv<3nat!u=>!sE$1C!sE+5Lists7ListDef6repeat!{#Z8RunConst3CAN!sjZ3Mem7mem_inv!siV4Spec!#6=%5minit!|V^:R!so%Rep<ref_reserved!v=c4ATOPI!uSa6mstate00!t[Z7InitMem?!#3v&_recastC!#54;lengthK!#9{C!#7IAD!~%&_obligation_1!#;j\9!wi+>ctx_head!#6>%!v6kimage!#:u<3ad!#9a<6of_natC4!sF&9micromega;ZifyClasses7rew_iff!sMB9and_morphI!#5]>0!smB6eq_iffK!#;I:1!sfB5mkrelC!se78iff_refl!tQCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#5g?0I!sj5:ZM!su,!xE$!y\$!#>a=!#8q$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'!xy7!su%5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#>K=!v>$!t8J5!t8E3!wo<8B!uq&C!z`@CZ!sT$Checker_sou!xL?bool!#FG=!sF%1!t@A=!t@0C!{<<4find!#73a:rw_bytes_b!|k@!y4F7!#7o<pow!#5k73and01!#JQ74True!vh4!sB/1C!#Cs^8!#9y$wf!sl`;!sl%!v`$!so`:!so%size!#8N8eq_ind_r!#=ff2wz!#D/a>c_mmap_counter!stb3ctx!uNhpw!tXb@c_free_meta_head!svb<c_avail!sw$!srbB!sr/!w@%!sxbG!sx0are!s}iBc!sw&lloc_shift!w]e!tq,!w]f!sv0tail!wapareas!#5c<mul!#31Y!#LU'6SECRET!t2<7mul_0_r!#N`h?r!#Ivg3Arr4u64s!~Ig5zero!sph>ctx!xr$!uS&!#6|65proj1!#O#;3app!tY]=!s,%_ifaceP<!#M4'app!x-^=R!s}/5RHEAP!{L\PState7ps_ini!#WjZ5Image9!#UA&Z!vP]<!}+&locks5block!#`bc:RAUXV_CELL!#N~9x!#@892ex!#LT,7Sorting;Permutation!s2/!#VUW!#Yr/strip!x9b4ps_m!~|i5rmre!{e^!#kQ%HINV9HINV_from!uUb6ps_brkC!w[?@!s2-_refl!#IK<prod00!vM^>!}C0P=!{j+_refK!ubb!s,%!#G5W!sn$5Stdio;stdout_!#`gl;rregions_wf!sxi9!z%$_ctx!svi=!sv%globa!#m,_!ul0!sz$!#>B$!#dOi!tt%roup!syqshadow!syi8rstatics!#_$=N00!#erb!yi%00C3!#d8$4base6lookupI!s:'gma!s'%00!#d`&7n!tZ%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!#7ca9s_!{{&!#uBC1!t9b6r_base!#do<modulo!#:+br_len!skb;round_up_pg!sqdanges_fre!#SO83no!#zB9or!#=2W!#Eq4lr_lo!{Ob4area!#>jc4aptr!{P+decid!{P$prod_!{n&!|/3Z!|/<>!s]$!|24!|P-Z!sD-!u0a7s!#6A%!#HB;f!#p`=3snd!wGb5rkind!wHd6r_kindK!t[h3!ykcghdr!uId8s!#:&&!sna:s!#xE^!w'0s_atop!uNesecret!#3>76!#_g$!#9n/5empty!#8z/:gmap_!s>08fin_maps<!#99$_!s\59!s\$fmap!s=0B!s=$partial_alter!s]6o!s]3!tR%merge!t47old!#:}5finmap!#5p75False00!v689!sC$_!#hX\3Arr6u64ar!#cbg7active!#Uqg6usage!#X>^5u8!uNj:unmap_seq!uQh8bouncess!#LDlC!x3%_of_!#Wj&'!yI23Nat!#^>]3ArrA!vp$!t3/!v,g2b8!#Kijarea_rep!svi:rgroup!swm;r!#Il$_!#Tcj>!#Tc'_init".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ====================================================================== *)
(** ** regions and blocks *)

Section CANSEC1. Context {rc : runConstT}.
Lemma rregion_addr_facts : forall st m rid r,
  rmrep st m -> (s_regions st) !! rid = Some r ->
  4096 <= r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <= ATOP
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= AddrP.img_lo \/ AddrP.img_hi <= r_base r).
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
    /\ (r_base r + round_up_pg (r_len r) <= AddrP.img_lo \/ AddrP.img_hi <= r_base r).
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

(* ====================================================================== *)
(** ** client writes keep the heap *)

Lemma rrepfoot_where st m a : rmrep st m -> rrepfoot st a ->
  a < ATOP /\ (RCTX <= a < RCTX + 928 \/ RMLOCK <= a < RMLOCK + 4 \/ RLIBC <= a < RLIBC + 0x38
                        \/ RGOT_SSP <= a < RGOT_SSP + 8 \/ RSSP_GUARD <= a < RSSP_GUARD + 8 \/ a < AddrP.img_lo \/ AddrP.img_hi <= a).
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
  - (* inside a live block *)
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

(* ====================================================================== *)
(** ** the heap at [main] *)

Lemma reservedZ_ref : reservedZ psegs = ref_reserved.
Proof. vm_compute. reflexivity. Qed.

Lemma u64arr_of_rw_cells' : forall m A n bs k, rw_cells psegs m A [CB n bs] -> bs = u64s (repeat (wz 0) k) -> (n = 8 * k)%nat ->
  u64arr psegs m A (repeat (wz 0) k).
Proof.
  intros m A n bs k [[Hwf HB] HW] -> Hn. cbn [cells_bytes cbytes app] in HB. rewrite app_nil_r in HB.
  split; [exact HB|]. cbn [cells_size csize] in HW. rewrite repeat_length. replace (8 * Z.of_nat k) with (Z.of_nat (n + 0)) by lia. exact HW.
Qed.

(** an image-valued writable chunk of a memory whose overlay is [None] there *)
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
  (forall a : word, AddrP.d___malloc_lock <= bv_unsigned a < AddrP.d_dummy_file -> m a = None) ->
  rw_cells psegs m AddrP.d___libc [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m (addr! (AddrP.d___libc + 0x8)) [C8 auxv; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 0);
                            C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)] ->
  rw_cells psegs m AddrP.a___init_ssp_1 [C8 (Z_to_bv 64 AddrP.d___stack_chk_guard)] ->
  rw_cells psegs m AddrP.d___stack_chk_guard [C8 CAN] ->
  mem_inv psegs m ->
  RHEAP (ps_init (reservedZ psegs) ATOP) [] m
  /\ rw_cells psegs m RAUXV_CELL [C8 auxv].
Proof.
  ltac2:(KReplay.run1z (kr_t_RMalloc_ifaceP ()) [] "#&Jmp%1p%2p%3p%4p%5p%6p%7p'2g0000g0019S1!s-$\S11g002:S12Q!s%1g002_S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q1:g003DS1;g003_S1<g004;S1=!sw/4YS1>Q1>!s7$!s+52!s2'!s;+!tL&?O1S1@O1S1A!s7%BO1!s/%C!s,%DO1S1E!s;%!s$'S1Fg005>S1GQ19f0O2S1HO2S1Ig005hS1JQ1HQ!to-!s%4>!s/-B!t'1!t71KO2O2g006DS1Lg006^S1MQ10Q11Q!vT%NO1S1OO1f3f1O1g007@S1PQ1OO1O3pB1000i201apB1120g007bS1Qg008gS1Rf2!tv1>!vG-!s2%C!tY'SO1S1T!s4'U!s/'Vg009nS1Wg00:NS1Xg00;RS1Yg00<VS1ZQ1N!t2$3O1O2O1S1[Q1WQ1XQ1YQ!sD$g00=<S1\O2S1]O1S1^!sG'!s/3g00=ZS1_!s^$9Q!sY%`!ul$>^S1aQ1XO1O3S1bO3S1cO3!s$$4Q1QQ1Rf3!wY4>Q!uG'!uD'd!t7+?>S1ef2O1!tR'eQ1`O1S1f!s7-!tU%=!xN7!yz'O1S1gO1S1h!t6+!u|$i!sm7!x@$j!sG%k!sG'!t?G2Q18O!yR2l!sn%m!uI+@BS1ng00AFS1oQ!s%~!s%Tg00Ae!u0,p!s/'qO1S1r!uO1O1S1s!s93!sI5t!sIEug00BDS1vQ1OQ1]Q1uO3O2Q!y^-wO3S1x!y^&3S1y!ye-4!|HC2!sD4?O1S1z!teC{!x^@!t&+S!s^3|O!zl$!u4'!tw+5Q1|!sy+g00Bcp,2rcO1!sT/S1}O4g00CgQ1Rf6O2g00DjS1~Q1\g00EoS20g00GBS21!se'3S22g00HGS23g00IOS24Q1Rf8!{y:!#6E225!te'ng00J^S26!wP$WQ1Og00K>Q1N!tM%Ka!s1%O2O3S27!sI%Q!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/ha!#=>%!#3f%28!s1'!s$3S29!sA;!sI,:!sIC!s$cS2;O2S2<Q2;!#5~/2=g00LTS2>f0O1g00MgS2?!~i%25Q2;Q1:Q1;Q1<Q25Q1HO2Q1JQ1Hg00O6S2@Q25g00OSS2AQ2<O1O2S2BO2O2f8f1g00P3S2C!sg-GQ19f!sL$DO2S2EQ1JQ2DQ!so$Q2A!#9wU!s%Ru!#4x0!s$US2FO1S2GO2S2HO2S2IO2Q1;Q!uB2!#@?52!#?>'!sr,JO2S2KO2O2S2Lg00PZS2MQ2EQ2I!sx2g00QCS2Nf0i211xpB0121Q2JO1S2OO2S2PO2g00QaS2Q!sg$Eg00RGS2Rp-0Q2EO2Q1L!s1%Q2EO3eO3g00RaS2SQ2NQ2N!t;$Nf0!t$&!s4$Q2Ng00SFQ1Jf1f0O2O1i221y!sJ$2!sP%S2T!ts$DQ2R!sY$!xH$UQ2HQ2Pg00SdS2V!t1&!s%0@!t=/!s1:@!sS'R!tY%T!td,TmQ2@!td&4O2i231m!s]$3i241n!s1$4S2W!yp$5!tk'5O2Q2GQ2Og00UQS2Xg00V6S2Y!tg-A!s%$!t_9Y!so'Af0O1O!uz+ZQ2FQ2J!sD'JO2O<OBO<O6f0O4Q2LQ2NQ1ag00VUS2[!|z$WAS2\Q!s3'aQ2N!|%%]g00X?S2^Q2N!sB$X]S2_g00YAS2`!s;'YlS2ag00ZKS2bQ2bg00ZkS2cg00[KS2dQ!sQ&Q2aQ!sG$Q!sB%oS2e!sB:\SS2f!v|%]>S2g!vP'S2hg00]aS2ig00^H!uB$3O2S2jO4g00^kS2kO7Q!t#9Q!sz$Q2jg00_KS2lg00`2S2m!s<$hQ!t6&J!#>a$nO4Q2kO7O7Q1PQ2bO1Q!uB9!t<B!s{$1FO2S2oQ2iQ2j!t#&S2p!twCQ2l!sg'KO2!t_+S2qO8g00`U!sd,cO2S2rg00a7f0f2Q2Rg00aiS2sg00bIS2tO2S2uQ1LQ!s9%if0f2O2Q2tO3dg00cU!t6$\f1O3O4S2vi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!zG$8!sr$!#6l%f0O2Q1Jf0Q!#3h$!s?&1Ff1!s?%1!uU%2S2w!#P}$pB1128f0!#7N%3O2!zO%xi297__arith!tD$9i2:3Ha0!s3$:O2i2;2Ha!tQ$;!s+$0Q!uj-d4S2yQ1R!#9H$O3!ur%Q1a!{b$Q!{j,e>S2z!vw&!{c%!xSH\O2S2{!xS$h!ws&Q2rQ2v!va%!vU%!vL%!uw$\!{;$f!u4%9!tV3Q!tQQnQ!{{$e\!t_-=!#8;+S2|O2Q19O3S2}!tkF2Kg00f?Q2|!sm$8!#<A$~!t}/<Q2BQ2~O2e!zL$f\S30g00g7S31Q1;Q!s+\31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2g00gSS3;Q30!sf$:Q!s2,9!s2-8!s2-7!s2-6!s2-5!s2-4!s2-3!s2-2!s2-1!s2$;O4S3<O4!s$5g00goS3=Q!#@i$O1eQ2RQ2\Q1OO1S3>!#A@%LQ3>g00i5S3?!sQ+Q3?Q2=O1O3d!s[$Yg00j>S3@!s<%2O9!#N_%!#A[$!s\%4g00kFS3A!zR%!s+$L!t?$X!#W1,g00kdS3B!t7&!s=&_Q3BQ1\!yG$3C!s</g00lkg00n9S3Df2!#>x&!sv/o<S3Ef2g010CQ!sK+!#XN/!sF&1S!sF;Bg012_Q!t18!sD%41!sD?5H!sD;!tH%6Z!thA7j!sFA9:!sF2!#S2'!s$6Q2>!sQ$3i2<1zpB012<!xk'XO1Q2>f!sn$g01:Lg01:iS3F!#Ry%Q1\!s?$<0Q!s:+O1O6!x:-g01<QS3G!sD$f1O2!sw'3S3HeQ3HQ3A!t:/2!#3b$!xu%!yM$;!#7D$4i2=1l!tn$=f1Q!sx'!}7$If0O6!sU&:Q25Q3IO4Q!#TT$;Q2K!v@'nQ!#T%,!#M7~!#M7R!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/N2;!#I28!s$~!s$~!s$~!s$~!s$~!s$~!s$KS3JO2S3KQ3J!#oY/3L!zD$XQ1n!#mUT!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%O2F!#\0&!s$~!s$~!s$~!s$~!s$~!s$~!s$YS3Mg01=gQ1vQ1:!#eM&Q1uO3S3NO1S3O!#8|0PQ!$%F$;Q2KQ3J!$%F,K!$%F,Q2@Q2KQ2AQ3KO1S3QO2S3RO2O2f;f1Q!$%:+K!#{f$3S!#}r,!s^%MO1S3TO2S3UO2S3V!#qg$!sO2!$6]5!$9L/S3WO2S3XO2O2S3YQ2MQ3SQ3V!sn3!#zq,3WO1S3ZO2S3[O2Q2Q!sX$SQ!#~w$3S!#~w'!s=$O3eO3Q!#~r=!#~K'UQ3UQ3[Q!#~;_W!t{$K!#|E&K!#ky$!s1$Q2KO3eQ3TQ3ZQ2XQ!#}YKZQ3MQ3W!sz&3WO2O<S3\!#}D,3!sq$!#rv3]!#rq+_!#rq8!#zGVn!#z</!#z9Gm!s_'g!u8'S3]O3S3^!#|'5qO8!#sw:!#y&3K!#y&+!yZ%Q!#xi0Q2x!#t4$!#xG&!#xA7Q!#x<%KQ3J!#x<:!#vdQ!#x+$n!#x+IK!#x+j3^!tF$!#w_F3XQ!#wM23R!#wM&Q30!v9$Y!z9$MO3Q31!#s`$Q3MO2Q3;O4Q3=Q3PO1eS3_Q2RQ3>!#F8%L!s1$?!sC$!s-$LO1O3dS3`!si'@!s:%2S3a!#tI'!#4^$P!#mK'<!$3_<g!#3H0bO2S3cQ3LQ!#5S'<Q3c!#5S/3c!#5S13cQ!#5K$dO2O2f<!#5K-3c!#5K%e!#42+3cQ!#5C$fO2S3g!#5C%!sG2!{?$h!#4z$iQ2MQ3eQ3g!sM4ZO2S3j!#4j%eQ3e!#4j&e!#4j+eQ3e!#4jOfQ3j!#4jb3c!ur$!#3n$c!#4j'!s=$!#4j+!#4%0iQ!#4%~!#4%0!$0P03bO2O3S3k!#4?Y3kQ!#44$l!#44`3c!#44,h!#44b!zw$!#44n3k!#44H3c!#44kl!#44Lh!#444d!#44+_Q3`Q!#3',!~6%!#3'+=Q!$?d>@!#B%2mO2S3n!#SU+!#z%$2:O2S3o!s-$!#B$-p!#S~,tg01>gQ1tO1S3q!sN1r!#3{%=Q3nQ2:!#3{,n!#3{2nQ2AQ3oO1S3sO2S3tO2O2f=!#4'/n!#4'%u!#3;,!s^$!tK%vO2S3wO2S3x!#43%!sO11=Q17O1S3yO2S3z!#4;${Q2MQ3uQ3x!sU3!#B7-yO1S3|O2S3}!#4K%uQ3u!#4K&u!#4K+uQ3u!#4KOwQ3}!#4Kcn!t~$!#4K$n!#4K+nQ3nO3eQ3vQ3|!#B7Q1tQ3y!sz'y!#B7$~!#54-{Q!#54~!#54?mO2O3S40!#54Y40!so'yO2S41O3S42!#5?an!#5?,z!#5?cnQ2:!#5?n40!#5?In!#5?j42!#5?Lz!#5?4t!#BM41tQ1t!#BM-1t!#BM-rO1eS43!#BM%!#4_$!#BM'r!#BM%p!#BM$44!#BM,pO1O2S45!#6H'=!|G$r!#6H'>!#6H<A!#6C/46O2S47Q3pQ!#5P'>Q47!#5P/47!#5P147Q3sO2S48O2O2f>!#5H-47!#5H$49!#4H+47Q3vO2S4:O2S4;!#5@$!sG3!{?$<O2O2S4=Q2MQ49Q4!sM5|O2S4>!#5$$49Q49!#5$%49!#5$'!s=$!#5$N4:Q4>!#5$b47!ur$R!ya$7!#5$'!s=$!#5$+!#4?/4=Q!#4?~!#4?>46!#4?$?!#4?Z?Q!#44$@!#44`47!#44+!xl%!#44^!zw$!#44o?!#44H47!#44k@!#44K4<!#44348!#44'43Q44Q!#3',!~6$!#3',?!#3'<h!#3'0AO2S4B!#BH39O2S4C!s-$!#Ax,4Dg01@1S4Ef7O1!#3Z%?Q4BQ29!#3Z,B!#3Z2BQ2AQ4C!#51$FO2O2f?!#3_/B!#3_%G!~o-!s[$1sO1S4HO2S4IO2S4J!#3g%!sO11=Q16O1S4KO2S4L!#3o$MQ2MQ4GQ4J!sU3!~>-4KO1S4NO2S4O!#4#%GQ4G!#4#&G!#4#+GQ4G!#4#OIQ4O!#4#cB!t~$!#4#$B!#4#+BQ4BO3eQ4HQ4N!#B%RsQ4!#^6&4K!$[U14MQ!#4e~!#4e?A!#4e$P!#4eZP!so'K!so%Q!#4maB!#4m,L!#4mcBQ29!#4moP!#4mIB!#4mkQ!#4mLL!#4m4F!#A{-!$U1$!#B%%qQ1qO3S4RQ32O!$SQ&!s4$!#B:&qO2Q!$ST$Q3=Q!#4,$!$S?%3>!#4T%!#B=&!sD'!s2$D!$S2,Q3@!s7%!$S,+?!|Y$!sW%!#6:&@Q1F!#5f38O2S4S!s-$!#5f-T!sO&3C!s</U!#5p%!sp$28!#5p&I!#5h+1FQ2AQ4S!#5h$VO2O2f@!#5h-1F!#5h%W!#4h+!s[%1pO1S4XO2S4YO2S4Z!#5h%!sO11=Q14O1S4[O2S4\!#5h$]Q2MQ4WQ4Z!sU3!#5h-[O1S4^O2S4_!#5h%WQ4W!#5h&W!#5h+WQ4W!#5hOYQ4_!#5hb1F!t~$R!t<$FO2Q4XQ4^!#5YRpQ4[!#5Y&[!#5Y2]Q!#5Yop!#4qL2o!#4q&[!#4q$`!#4q`1F!#4q,\!#4qb!{3$!#k=oo!#4qH1F!#4qk`!#4qL\!#4q4V!#4q+<Q3=Q4U!#43,8!#43/U!#4/%T!#4/2T!#4//!}4$4UO4g01ADS4a!s>&AQ1Vg01A_S4bQ1X!#4>&!%:F'!%9}-!#4#+cO3O3S4dQ1cO3S4eO4!xw$!sx$BQ1VQ4dO4S4f!s9+2@Q1VQ2A!th$dO1!#4>$gQ1cO4S4hO2!yC%!sl,A!sl'!s6+!sT&O2S4i!t90eO4!sd%g01B<S4j!sf-Q1cO5f>O4Q4iQ1;Q4fQ4hQ1;g01CQS4kp,2rcg01D`g01EgS4lQ1RO1Q!%2G+2S4mQ1ag01FnS4nO1fC!tc+Cg01H;S4o!vC'efB!%450O2f0!sS&D!uH2E!uH'Q!wS+F!vF&1=!%<2,2S4pQ!wc%4cQ1bO3S4q!w7/GQ4pQ4!vg$r!s9+2@Q4p!w7'c!so'sQ1bO4S4t!w75F!sl'!s6,!sT%O2S4u!t90q!w7'Q!w2%!sa&Q1bO5!#50$u!w2$rQ4t!s/$!w,%Q!vg$Q!vb$H!t6+HQ!v]/G!v]<I!tn2J!tn'!v],KQ1dQ!{,0efJ!sw/S4vQ!%:f&!un'LQ!%A/&Q1efK!sU1wO4S4x!sP+2@Q1d!vs'w!vs%Q1yO4S4y!vp5!t]%v!u$+K!sf1v!sf-O2S4z!t_/!x^&w!t}&!w50!s~&Q1yO5fGO4Q4z!w+$xQ4y!w5:M!tS+M!w50L!w5<N!v50MO!%<K6O!uG0!sS+N!sS0!u[,!wo,P!s_&1jO2S4{!wz1!%Cy'!%DT'!%D<-!$il0S4|Q1xO3S4}!xB/QQ4{Q4|O4S4~!s9+2@Q4{!wC'|!{x&50Q1xO4S51!x-5P!sl'!s6+!sT&O2S52!t90}!wi2!sa&Q1x!{x&5!#Ar$~Q51!wi:R!t6+R!wi0Q!wi<S!tn2T!tn'!w/,U!ul&3vO2S53!w/1m!{P-54Q1wO3S55!vf/VQ53Q54O4S5!$kP&VQ2@Q53!vf&54!vf'7Q1wO4S58!vf5U!sl'!s6,!sT%O2S59!t905!vf2!sa&Q1w!vf'9Q1;Q56Q58!vf:W!t6+W!vf0V!vf<X!tn2Y!tn'Q30!t07Z!sP+Z!t00Y!t01S5:g01IGS5;Q23Q23g01IaS5<Q2\!so$!s-+1;g01J;S5=Q4nf0!t7'O3S5>Q!#L+%3g01JfS5?!%RH$1KkS5@Q4mO1S5AO3!sj%LoS5B!$qK%f\O3g01N;S5C!u9%20f1g01OJS5D!s`&Ef0O5O2O2O2i2>3LB!#F:$>O2i2?2st!s4$?fRQ5;!u+6Q!tm-Q5?fSO1Q!t[&Q!tV'Sf[O3Q!tQ-SQ!tD/!t=%!uh'Q30Q!u{$!s7+!v%+!t70R!t7&S5F!t:/RfZO3S5G!t=/RQ5E!sl+5S5HO2S5IO2g01PP!t8-O2!tK$FQ5I!$tk$g01Q>S5!%6+%O2O1S5KQ20Q5K!uh2?Q1~Q1\f0!#>t,3O1O3!uS$=Q2R!sT%Q22!t6$!#?J%g01Q^!$vU%!uL,@g01S6!s{+Q!#?w43O1Q1\Q2kg01T>O4S5LO1O3eQ5Fe!u:$GQ5HQ30g01UH!v7&O2!y7%VZ!vH0M!s<%Wj!s<%ZO2S5N!s:%Y>!sP0O!s<%ZP!s7$2S5Pg01[c!s4'QO2S5RO2S5SO2S5T!vl$g01]6!tO2^ES5Ug01^cS5VQ1LQ1MQ5V!v'$_kS5WQ5UQ5Vg01`?S5XQ!sR$`SS5Yg01`lS5ZQ5VO4S5[g01aJS5\!sW$YQ!s?+]!{J$acS5^fTO1O6g01blS5_Q5Vf0O2S5`O3S5a!yf$JQ1\g01cNS5b!${W$!y}'Ng01dTS5cQ!s@%Q1lO2Q1\!zG&<!s_%e4S5d!s_-<Q2@!sW&g01f9S5eQ!sG&1S5fO2!#E--!#La$g01gDS5g!yp$!t9%5f!#Lj%!|1%!#6O&i2@1rpB112@i2A3rid!s3$AS5h!{k$UQ5V!s+&!vv,Q!vq'Q5[Q5]f3Q5^fVO1O6Q!v1%2O2S5iO3S5j!s]>2Q5^fW!s]-1O2S5kO3g01hOS5lQ1LQ5Uf5f3O3!us$hhS5m!v0,5O1Q!v'%5!#9$&ng01iBS5of3!v,%!sR'3!sR+!%2^$5pO2S5qQ5o!sc$!v/+!s+/i2B2r2!v/$Bi2C4rid!s4%Ci2D2r1!s2$Di2E4rid!s4%ES5r!vW$JQ5U!~A$S5sg01jLS5t!v&'t!v&&sQ5tQ5Xg01kRS5ug01l!w3%Y!yB%m4S5vO4S5wg01mM!zT,2NQ5vg01mnO6S5xQ5tO4S5yQ5\Q5uQ5wQ!s:+z!zx$nLS5{!zx%!w1$t!zs%|O3S5}Q5<!wZ$V!ze&!wt9g01oSS5~!uM%f3O!xc/`O3S60!{'-200S61!sR,S62O2S63!{7,62!{d%!wZ%0!wZ$64!|:-Q5c!sK+!|1'!y%$g020MS65g021TS66!%M8$22ZS67O3S68O1S69Q1<Q5of0O1!xo&0O1Q6!{b&!{j,012@!{r,F2a!{s%F!%f[$S6:Q5sg023aS6!v;'6;!x,+6;Q5X!w9,6;O4S6<!wM0!s:%=f1g024gS6>!wM,6;!wM$6?O3S6@!wM0!vk%68!s+$!vT14KO2Q!vH%!vE-!s<$1\!~=/!uQ1G2gh!uK$Gi2H1b!s1$HS6AO2S6BO2S6C!#:K$1LQ5Kg025ofRO1Q20!#;l+Ng0279f!#9/1S6D!sD+8!#9f$1\O3S6EO2Q2RQ5KQ20!t&%6DQ6E!#]O%!#4b-!#^N%\O2!#dR$0Q5hQ6C!z='ag029GS6F!#3O;g029cS6GQ5[g02:6S6H!#7i0O2S6IO6!sg+!{M,f0Q5iO3i2I1o!vR$If0Q1P!#96%2:NS6!~%$5X!sx+O3S6Kg02:lS6L!s<0MQ!#92,O3S6NQ!tX-O3S6Og02;CS6P!s<0Qg02;cS6R!s<0Sg02<:S6T!s<0Ug02<RS6V!s<0WQ5Yg02<iS6!tw1Y!#76$=O6S6Z!~=/!uZ&Q5kO3S6[Q!v}-!sA'!s6+MQ5Vp-0f0g02=BS6\Q31n10112I000210!s#$i2J1e!vb$JS6]Q3;Q5if0O6Q6\g02=_S6^!#;g'!#79%!~N2!#7N%!#;]4!#7^&!#;X&5q!#;;4Q!#;6'3O1Q5p!#;61f0O2i2K2H!#^Q$Ki2L1H!s1$L!u&$!s+%@!s+$A!zB$rQ6B!y~'!s+%jQ!zC=4Q!yx>_Q5Vf!zD$_!#CH%!y}-Q!yx%6KQ6MQ6NQ6OQ6QQ6SQ6UQ!xG$Q!x4%4O=!#C`$!x14!t,$3O2S6`O3Q!#=?AX!#4-$iO3Q!#<Q'6f4O3O1!uU>5Q5^fZ!sa$!xJ%6_f!s3$\Q6^Q!#=+-7!#<X'7!#TV%!#<R&!x$$nQ5o!s@$!wZ+M2H2!wO$Mi2N2H!%MI$N!s+$K!wg4B!s+$C!s+$D!s+$EQ30Q6:Q6A!#<@&}!u>'!#<W0yQ5zf2Q6GQ5y!}N$!#;q-O2S6a!x-&t!x-,t!x-+tf2O2S6b!x-'S6c!x1&t!x1&s!#8[-O3S6dQ6L!s70e!#8i-O3S6f!tV/O3S6gQ6P!s70hQ6R!s70iQ6T!s70jQ6V!s70kQ5wQ6!tY1l!u7%!yW-t!yW&t!yW&tf1O2O3S6m!v\/!sH'!s6+MQ5t!~i$Q!~d:!~_%!y8$bf0O6S6n!y;'!#?NFQ!#?I'5O!zm/`O3S6o!~o,!#?D'5O3S6pO2S6q!#;n,p!#3K$!#?84p!#3d0!#>g:p!#>g8f0O!zi%!zW5F!s+$0!#>U%6@!vd&!#>l06<Q6=!zB%6<!zB06;!zB%r!zB%!s]$!#?V+!zB%6;!zB%s!zB,t!zB%!sU$!zB%6dQ6eQ6fQ6gQ6hQ6iQ6jQ!y&&l!si%!xt,!t5%!sf&!t0%!xt&u!u6/!sH'!s6+MQ6;!xtKs!xt%v!xt6!x?%!#@u%!x,1!#@u6p!#@u<!w_>G!s+$H!%Q7&Q30Q5MQ5TQ3!#ZJ&ZQ25!%I]'RO2O4Q1;g02>>S6w!sG&Kg02?@S6xfRO1O4S6y!u'$!sE&3cg02@LS6z!sE'{!si%AWS6|!sJ&ng02BXS6}!sJ'~!si$!sE&47g02CgS70!sE&71!#[W+BQ4E!s='2O2S73O2S74O2S75O2fOQ30Q6yQ7!%d~$\Q1:O1S76Q!t}&!vc$76Q3N!s8'3Q6F!s8&76!u=&\!$c/$4!vN$=g02E4S77f[Q2KQ3MQ3OQ1ufO!#s7%3OO2S78!#ry$g02FRQ1rQ1uO!tm$9O8Q6xfSO1f0O!#tE$L!tr${Q74Q2R!tC$z!tj4z!tj>3c!tj,Q!te$3c!te,NQ78Q!tE%z!tE6~Q7!$Ed&!wE&!#uD'q!s8'!tE$!s8%3>!w]&\!$Jk$!v1,FiS7:Q1Rf[Q3nQ1tQ3qfMO6Q6}!tD571Q72!tD&!xD&!tD-!s8&!tD947!uc/!t?&47!t?&LO6Q70!t?1fJ!%YZ+Q5M!#ZS$NQ5S!{M/!#wT%!|w$!s9'=!&&?&!&3G&7;!#b\&Yg02H6!%XO%!#fV,7<O4S7=!sm3!$<V-!&&3'D!s|%!s$,S7>!#cd'Q3BQ1l!t+3?O4S7@!t+0{!sY1|!sY1O4S7A!sS,|Q1}O4S7BO2S7CO2S7DO2fI!wY$=Q7!%ow&7;!#3c'4pQ7;!wQ%!s4%2N!su&\f0Q7<!wQ&<fAQ7;!xS2@Q7C!sx'>!#4]+3Q7>!sx+53!sx2?!sx+2Q7>!sx2AQ7BfUfT!x=,N!x=%OQ5!#>J$!#VH3u!#@o+1Q!#UA+|!tP%!sP:2Q6aO6Q!#@V3u!#9:A!#?0'6mQ!#=s&g02I=!#6?$Wf_f4f3O5!#;sFO!uP%PQ5Q!tG$!#Sk3u!#;}+1Q!#SD'6?!uP+!sP72Q6rO6Q!#;d3u!#;dJ6uQ!#:O&g02JM!uK+4!#9_DQ5Pe!#@`&aQ6ZQ6[Q1LQ65Q66f2O1Q67!w],!#I=-!#G~%`!#G~+g02K^fXf`f5f4!tJ-!#GC:!#L+&5Qe!%eH-2M0!#i1&!#A/$!#iA0DQ5!#wY%!#iF$eQ5H!sf-f;Q5:eO4i2O2_H!t0$Oi2P2PS!s2$P!%x:$n211!#>:%1!#>C+212Li2Q4LC48!sT$Q!sf%!sZER4LC16!sT$Ri2S4AUX!#Ik$S!sb'0!sb:!tp'T2N!s2%T!t<EU3LC!#B2$U!toKV2ML!s2$Vi2W3CXT!s3$Wi2X3CXB!s3$Xi2Y3CXS!s3$Yi2Z3CXU!s3$Zi2[3CXA!s3$[i2\3CX!#QC$\!u;'212\i2]3st!tA%]i2^2MI!tm$^i2_5GUAR!#Lp$_i2`3GOT!s3$`i2a3LC!#AP$ai2b2L!vW%bi2c4NONE!s4$ci2d4auxv!s4$d!s+$3o").
Qed.
End CANSEC2.
