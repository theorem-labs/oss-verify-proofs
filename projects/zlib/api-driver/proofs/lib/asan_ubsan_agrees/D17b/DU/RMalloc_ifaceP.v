(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]




 *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import F_malloc_free MallocHINV MallocFacts_A Malloc_iface InitMem F_malloc_top Malloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMallocRep RMallocTree RMallocKit_B RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require MallocFacts_inv2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_RMalloc_ifaceP () := KReplay.lz_vm "#$H?C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees6Malloc:!s,%Tree3memI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!tm>Z!tHI1C!u{@;bv_unsigned!tW>t!u682eq00!s@29Datatypes6option!w&/!sH:2!xf\3Lib4Step8rw_cellsC:!sqZ4D17b2DU5DUImg5psegs!u0<4list02I!u-_5Cells4cell00K!spk4!x^A7Z_to_bv!yo@1!t\l2!v`B!t8m!spm5!u&<3nat!uI>!sE$1C!sE+5Lists7ListDef6repeat!{Q`8RunConst3CAN!sp`3Mem7mem_inv!so\4Spec!#6y%5minit!}4d:R!su%Rep<ref_reserved!vUi4ATOPI!ueg6mstate00!tg`7InitMem?!#4l&_recastC!#60;lengthK!#:wC!#8EAD!~e&_obligation_1!#<lb9!x%+>ctx_head!#7:%!vBqimage!#;}<3ad!#:i<6of_natC4!sF&9micromega;ZifyClasses7rew_iff!sMB9and_morphI!#6M>0!smB6eq_iffK!#<Q:1!sfB5mkrelC!se78iff_refl!tQCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#6E?0I!sj5:ZM!su,!xE$!yb$!#?i=!#9[$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'!xy7!su%5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#?5=!v>$!t8J5!t8E3!wo<8B!uq&C!z`@CZ!sT$Checker_sou!xL?bool!#GO=!sF%1!t@A=!t@0C!{<<4find!#79g:rw_bytes_b!|q@!y:F7!#7u<pow!#5q73and01!#K_74True!vn4!sB/1C!#D]d8!#:,$wf!srf;!sr%!vl$!suf:!su%size!#8f8eq_ind_r!#>2l2wz!#Dwg>c_mmap_counter!szh3ctx!u`npw!tdh@c_free_meta_head!s|h<c_avail!s}$!sxhB!sx/!w^%!s~hG!s~0are!t'oBc!s}&lloc_shift!w{k!t},!w{l!s|0tail!x#vareas!#6e<mul!#4#_!#M{'6SECRET!t8<7mul_0_r!#P:n?r!#K8m3Arr4u64s!#39l5zero!svn>ctx!y>$!ue&!#8265proj1!#PY;3app!t_c=!s,%_ifaceP<!#N`'app!xLd=R!t'/5RHEAP!{|bPState7ps_ini!#Z$`5Image9!#WE&Z!vhc<!}h&locks5block!#cPi:RAUXV_CELL!#Pp9x!#A|92ex!#NF,7Sorting;Permutation!s2/!#XY]!#\6/strip!xWh4ps_m!#3ln5rmre!|Cd!#nc%HINV9HINV_from!ugh6ps_brkC!wy?@!s2-_refl!#K[<prod00!v_d>!~#0P=!|B+_refK!unh!s,%!#IK]!st$5Stdio;stdout_!#cUr;rregions_wf!s~o9!zS$_ctx!s|o=!s|%globa!#pce!u~0!t$$!#?t$!#gUo!u$%roup!t#wshadow!t#o8rstatics!#at=N00!#h~h!z;%00C3!#g>$4base6lookupI!s:'gma!s'%00!#gf&7n!t`%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!#8kg9s_!|S&!#yJC1!t?h6r_base!#gu<modulo!#;@hr_len!sqh;round_up_pg!swjanges_fre!#VO83no!#~b9or!#>X]!#Go4lr_lo!{yh4area!#@Di4aptr!|$+decid!|$$prod_!|F&!|_3Z!|_<>!s]$!|b4!}$-Z!sD-!u6g7s!#77%!#JL;f!#tD=3snd!wYh5rkind!wZj6r_kindK!tgn3!z7ighdr!u[j8s!#;8&!stg:s!#|_d!wI0s_atop!u`ksecret!#4-76!#cW$!#:|/5empty!#:0/:gmap_!s>08fin_maps<!#:G$_!s\59!s\$fmap!s=0B!s=$partial_alter!s]6o!s]3!tR%merge!t47old!#<35finmap!#6`75False00!v689!sC$_!#l`b3Arr6u64ar!#gXm7active!#Xem6usage!#[Dd5u8!u`p:unmap_seq!ucn8bouncess!#N`rC!xW%_of_!#Zp&'!ys23Nat!#ahc3ArrA!w0$!t9/!v?m2b8!#N#parea_rep!s|o:rgroup!s}s;r!#Kv$_!#WWp>!#WW'_init".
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
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= AddrU.img_lo \/ AddrU.img_hi <= r_base r).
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
    /\ (r_base r + round_up_pg (r_len r) <= AddrU.img_lo \/ AddrU.img_hi <= r_base r).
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
                        \/ RGOT_SSP <= a < RGOT_SSP + 8 \/ RSSP_GUARD <= a < RSSP_GUARD + 8 \/ a < AddrU.img_lo \/ AddrU.img_hi <= a).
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
  (forall a : word, AddrU.d___malloc_lock <= bv_unsigned a < AddrU.d_dummy_file -> m a = None) ->
  rw_cells psegs m AddrU.d___libc [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m (addr! (AddrU.d___libc + 0x8)) [C8 auxv; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 0);
                            C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)] ->
  rw_cells psegs m AddrU.a___init_ssp_1 [C8 (Z_to_bv 64 AddrU.d___stack_chk_guard)] ->
  rw_cells psegs m AddrU.d___stack_chk_guard [C8 CAN] ->
  mem_inv psegs m ->
  RHEAP (ps_init (reservedZ psegs) ATOP) [] m
  /\ rw_cells psegs m RAUXV_CELL [C8 auxv].
Proof.
  ltac2:(KReplay.run1z (kr_t_RMalloc_ifaceP ()) [] "#&JTp%1p%2p%3p%4p%5p%6p%7p'2g0000g001?S1!s-$bS11g002@S12Q!s%1g002eS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q1:g003JS1;g003eS1<g004AS1=Q!t$74_S1>Q!s%&2!s/4!s2+!tL&?O1S1@!s2%AO1S1BO1!s$%S1CO1S1D!s4'E!s?'O1S1Fg005DS1GQ19f0O2S1HO2S1Ig005nS1JQ1HQ!to0!t[5!sA/A!t&,!s$5S1KO2O2g006JS1Lg006dS1MQ10Q11Q!vY%NO1S1OO1f3f1O1g007FS1PQ1OO1O3pB1000i201apB1120g007hS1Qg0093S1Rf2Q!vl3!tu/!u~$S!t['T!s,%U!s6'Vg00:@S1Wg00:`S1Xg00;jS1Yg00=4S1ZQ1N!t,$3O1O2O1S1[Q1WQ1XQ1YQ!sD$g00=ZS1\O2S1]O1S1^!sG'!s/3g00>8S1_!s^$9Q!sY%`!ug$?BS1aQ1XO1O3S1bO3S1cO3!s$$4Q1QQ1Rf3!wY4T!w+/d!t2+?bS1ef2O1!tM'eQ1`O1S1f!s7-!tP%!zC5>!yu,O1S1gO1S1h!t6+!uw$i!sm7!x6$j!sG%k!sG'!t?G2Q18O!yH2l!sn%m!uI+@lS1ng00B6S1oQ!s%~!s%Tg00BU!u0,p!s/'qO1S1r!uO1O1S1s!s93!sI5t!sIEug00C4S1vQ1OQ1]Q1uO3O2Q!yY-wO3S1x!yY&3S1y!y`-4!|>@>!s;12Q1@O1S1z!t`A{!xYC!#3C'S!sc5|O!zl$!u4'!tw+5Q1|!s~+g00CSp,2rcO1!sT/S1}O4g00D]Q1Rf6O2g00EfS1~Q1\g00G1S20g00HJS21!se'3S22g00IUS23g00JcS24Q1Rf8!|r4!#66-25!t['ng00L8S26!wF$WQ1Og00LXQ1N!tC%M;!s1%O2O3S27!sI%Q!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/ha!#=&%!#3\%28!s1'!s$3S29!sA;!sI,:!sIC!s$cS2;O2S2<Q2;!#5t/2=g00MnS2>f0O1g00OGS2?!~_%25Q2;Q1:Q1;Q1<Q25Q1HO2Q1JQ1Hg00P\S2@Q25g00Q9S2AQ2<O1O2S2BO2O2f8f1g00QYS2C!sg-GQ19f!sL$DO2S2EQ1JQ2DQ!so$Q2A!#9mU!s%Ru!#6r2!s$SS2FO1S2GO2S2HO2S2IO2Q1;Q!uB2!#9N83!sr3JO2S2KO2O2S2Lg00R@S2MQ2EQ2I!sx2g00RiS2Nf0i211xpB0121Q2JO1S2OO2S2PO2g00SGS2Q!sg$Eg00SmS2Rp-0Q2EO2Q1L!s1%Q2EO3eO3g00TGS2SQ2NQ2N!t;$Nf0!t$&!s4$Q2Ng00TlQ1Jf1f0O2O1i221y!sJ$2!sP%S2T!ts$DQ2R!sY$!xH$UQ2HQ2Pg00UJS2V!t1&!s%0@!t=/!s1:@!sS'R!tY%V0!td+VSQ2@!td&4O2i231m!s]$3i241n!s1$4S2W!yp$5!tk'5O2Q2GQ2Og00W7S2Xg00W\S2Y!tg-A!s%$!t_9Y!so'Af0O1O!uz+ZQ2FQ2J!sD'JO2O<OBO<O6f0O4Q2LQ2NQ1ag00X;S2[!|z$XgS2\Q!s3&YGQ2N!|%%]g00YeS2^Q2N!sB$ZCS2_g00ZgS2`!s;'[RS2ag00\1S2bQ2bg00\QS2cg00]1S2dQ!sQ&Q2aQ!sG$Q!sB%US2e!sB:^9S2f!v|%^dS2g!vP'S2hg00_GS2ig00_n!uB$3O2S2jO4g00`QS2kO7Q!t#9Q!sz$Q2jg00a1S2lg00aXS2m!s<$hQ!t6&J!#>a$nO4Q2kO7O7Q1PQ2bO1Q!uB9!t<B!s{$1FO2S2oQ2iQ2j!t#&S2p!twCQ2l!sg'KO2!t_+S2qO8g00b;!sd,cO2S2rg00b]f0f2Q2Rg00cOS2sg00coS2tO2S2uQ1LQ!s9$dOf0f2O2Q2tO3dg00e;!t6$\f1O3O4S2vi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!zG$8!sr$!#6l%f0O2Q1Jf0Q!#3h$!s?&1Ff1!s?%1!uU%2S2w!#Pi$pB1128f0!#7N%3O2!zO%xi297__arith!tD$9i2:3Ha0!s3$:O2i2;2Ha!tQ$;!s+$0Q!uj-eZS2yQ1R!#9H$O3!ur%Q1a!{b$Q!{j,fjS2z!vw&!{c%!xSH\O2S2{!xS$h!ws&Q2rQ2v!va%!vU%!vL%!uw$\!{;$f!u4%9!tV3Q!tQQnQ!{{$gH!t_-=!#8;+S2|O2Q19O3S2}!tkF2Kg00gkQ2|!sm$8!#<A$~!t}/<Q2BQ2~O2e!zL$hHS30g00hcS31Q1;Q!s+\31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2g00i?S3;Q30!sf$:Q!s2,9!s2-8!s2-7!s2-6!s2-5!s2-4!s2-3!s2-2!s2-1!s2$;O4S3<O4!s$5g00i[S3=Q!#@i$O1eQ2RQ2\Q1OO1S3>!#A@%LQ3>g00jgS3?!sQ+Q3?Q2=O1O3d!s[$Yg00l6S3@!s<%2O9!#NU%!#A[$!s\%4g00mDS3A!zR%!s+$L!t?$X!#W#,g00mbS3B!t7&!s=&_Q3BQ1\!yG$3C!s</g00nog010CS3Df2!#>x&!sv-11LS3Ef2g012YQ!sK+!#XD/!sF&3o!sF;Bg015AQ!t18!sD%6Y!sD?86!sD;!tH%9N!thA:d!sFA<:!sF2!#S$'!s$6Q2>!sQ$3i2<1zpB012<!xk'XO1Q2>f!sn$g01=Rg01=oS3F!#Ro%Q1\!s?$?<Q!s:+O1O6!x:-g01?]S3G!sD$f1O2!sw'3S3HeQ3HQ3A!t:/2!#3b$!xu%!yM$;!#7D$4i2=1l!tn$=f1Q!sx'!}7$If0O6!sU&:Q25Q3IO4Q!#TJ$;Q2K!v@'nQ!#T%,!#M7~!#M7R!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/N2;!#I28!s$~!s$~!s$~!s$~!s$~!s$~!s$KS3JO2S3KQ3J!#oY/3L!zD$XQ1n!#mUT!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%O2F!#\0&!s$~!s$~!s$~!s$~!s$~!s$~!s$YS3Mg01A9Q1vQ1:!#eM&Q1uO3S3NO1S3O!#8|0PQ!$%F$;Q2KQ3J!$%F,K!$%F,Q2@Q2KQ2AQ3KO1S3QO2S3RO2O2f;f1Q!$%:+K!#{f$3S!#}r,!s^%MO1S3TO2S3UO2S3V!#qg$!sO2!$>58?!uZ3WO2S3XO2O2S3YQ2MQ3SQ3V!ss3!#zv,3WO1S3ZO2S3[O2Q2Q!sX$SQ!#~|$3S!#~|'!s=$O3eO3Q!#~w=!#~P'UQ3UQ3[Q!#~@_W!t{$K!#|J&K!#k~$!s1$Q2KO3eQ3TQ3ZQ2XQ!#}^KZQ3MQ3W!sz&3WO2O<S3\!#}I,3!sq$!#r{3]!#rv+_!#rv8!#zLVn!#zA/!#z>Gm!s_'g!u8'S3]O3S3^!#|05qO8!#s|:!#y/3K!#y/+!yZ%Q!#xn0Q2x!#t9$!#xL&!#xF7Q!#xA%KQ3J!#xA:!#viQ!#x1$n!#x1IK!#x1j3^!tF$!#wdF3XQ!#wR23R!#wR&Q30!v9$Y!z9$MO3Q31!#se$Q3MO2Q3;O4Q3=Q3PO1eS3_Q2RQ3>!#F=%L!s1$?!sC$!s-$LO1O3dS3`!si'@!s:%2S3a!#tN'!#4c$P!#mP'<!$3d<g!#3H0bO2S3cQ3LQ!#5X'<Q3c!#5X/3c!#5X13cQ!#5P$dO2O2f<!#5P-3c!#5P%e!#42+3cQ!#5H$fO2S3g!#5H%!sG2!{?$h!#4z$iQ2MQ3eQ3g!sM4ZO2S3j!#4j%eQ3e!#4j&e!#4j+eQ3e!#4jOfQ3j!#4jb3c!ur$!#3n$c!#4j'!s=$!#4j+!#4%0iQ!#4%~!#4%0!$0U03bO2O3S3k!#4?Y3kQ!#44$l!#44`3c!#44,h!#44b!zw$!#44n3k!#44H3c!#44kl!#44Lh!#444d!#44+_Q3`Q!#3',!~6%!#3'+=!#3'<!$Qq/S3mO2S3n!#SU+!#z%$2:O2S3o!s-$!#B$-p!#S~,tg01B?Q1tO1S3q!sN1r!#3v%=Q3nQ2:!#3v,n!#3v2nQ2AQ3oO1S3sO2S3tO2O2f=!#3~/n!#3~%u!#36,!s^$!tK%vO2S3wO2S3x!#4-%!sO11=Q17O1S3yO2S3z!#46${Q2MQ3uQ3x!sU3!#B2-yO1S3|O2S3}!#4F%uQ3u!#4F&u!#4F+uQ3u!#4FOwQ3}!#4Fcn!t~$!#4F$n!#4F+nQ3nO3eQ3vQ3|!#B2Q1tQ3y!sz'y!#B2$~!#5/-{Q!#5/~!#5/?mO2O3S40!#5/Y40!so'yO2S41O3S42!#5:an!#5:,z!#5:cnQ2:!#5:n40!#5:In!#5:j42!#5:Lz!#5:4t!#BH41tQ1t!#BH-1t!#BH-rO1eS43!#BH%!#4_$!#BH'r!#BH%p!#BH$44!#BH,pO1O2S45!#6C'=!|G$r!#6C'>!#6C6!$mj+46O2S47Q3pQ!#5F'>Q47!#5F/47!#5F147Q3sO2S48O2O2f>!#5>-47!#5>$49!#4>+47Q3vO2S4:O2S4;!#56$!sG3!{5$<O2O2S4=Q2MQ49Q4!sM5|O2S4>!#4v$49Q49!#4v%49!#4v'!s=$!#4vN4:Q4>!#4vb47!ur$R!yW$7!#4v'!s=$!#4v+!#45/4=Q!#45~!#45>46!#45$?!#45Z?Q!#4&$@!#4&`47!#4&+!xl%!#4&^!zw$!#4&o?!#4&H47!#4&k@!#4&K4<!#4&348!#4&'43Q44Q!~y-!~6$!~y-?!#B><h!#B>/4AO2S4B!#B>39O2S4C!s-$!#An,4Dg01COS4Ef7O1!#3Z%?Q4BQ29!#3Z,B!#3Z2BQ2AQ4C!#5#$FO2O2f?!#3_/B!#3_%G!~o-!s[$1sO1S4HO2S4IO2S4J!#3g%!sO11=Q16O1S4KO2S4L!#3o$MQ2MQ4GQ4J!sU3!~>-4KO1S4NO2S4O!#4#%GQ4G!#4#&G!#4#+GQ4G!#4#OIQ4O!#4#cB!t~$!#4#$B!#4#+BQ4BO3eQ4HQ4N!#AwRsQ4!#^#&4K!$[K14MQ!#4e~!#4e?A!#4e$P!#4eZP!so'K!so%Q!#4maB!#4m,L!#4mcBQ29!#4moP!#4mIB!#4mkQ!#4mLL!#4m4F!#Aq-!$U#$!#Aw%qQ1qO3S4RQ32O!$SG&!s4$!#B0&qO2Q!$SJ$Q3=Q!#4,$!$S5%3>!#4T%!#B3&!sD'!s2$D!$S$,Q3@!s7%!$R{+?!|Y$!sW%!#6:&@Q1F!#5f38O2S4S!s-$!#5f-T!sO&3C!s</U!#5p%!sp$28!#5p&I!#5h+1FQ2AQ4S!#5h$VO2O2f@!#5h-1F!#5h%W!#4h+!s[%1pO1S4XO2S4YO2S4Z!#5h%!sO11=Q14O1S4[O2S4\!#5h$]Q2MQ4WQ4Z!sU3!#5h-[O1S4^O2S4_!#5h%WQ4W!#5h&W!#5h+WQ4W!#5hOYQ4_!#5hb1F!t~$R!t<$FO2Q4XQ4^!#5YRpQ4[!#5Y&[!#5Y2]Q!#5Yop!#4qL2o!#4q&[!#4q$`!#4q`1F!#4q,\!#4qb!{3$!#k-oo!#4qH1F!#4qk`!#4qL\!#4q4V!#4q+<Q3=Q4U!#43,8!#43/U!#4/%T!#4/2T!#4//!}4$4UO4g01DhS4a!s>&AQ1Vg01ECS4bQ1X!#4>&!%:,'!%9d-!#4#+cO3O3S4dQ1cO3S4eO4!xw$!sx$BQ1VQ4dO4S4f!s9+2@Q1VQ2A!th$dO1!#4>$gQ1cO4S4hO2!yC%!sl,A!sl'!s6+!sT&O2S4i!t90eO4!sd%g01E`S4j!sf-Q1cO5f>O4Q4iQ1;Q4fQ4hQ1;g01G;S4kp,2rcg01HPg01I]S4lQ1RO1Q!%23+2S4mQ1ag01JjS4nO1fC!tc+Cg01L=S4o!vC'efB!%3y0O2f0!sS&D!uH2E!uH'Q!wS+F!vF&1=!%;v,2S4pQ!wc%4cQ1bO3S4q!w7/GQ4pQ4!vg$r!s9+2@Q4p!w7'c!so'sQ1bO4S4t!w75F!sl'!s6,!sT%O2S4u!t90q!w7'Q!w2%!sa&Q1bO5!#50$u!w2$rQ4t!s/$!w,%Q!vg$Q!vb$H!t6+HQ!v]/G!v]<I!tn2J!tn'!v],KQ1dQ!{,0efJ!sw/S4vQ!%:R&!un'LQ!%@s&Q1efK!sU1wO4S4x!sP+2@Q1d!vs'w!vs%Q1yO4S4y!vp5!t]%v!u$+K!sf1v!sf-O2S4z!t_/!x^&w!t}&!w50!s~&Q1yO5fGO4Q4z!w+$xQ4y!w5:M!tS+M!w50L!w5<N!v50MO!%<76O!uG0!sS+N!sS0!u[,!wo,P!s_&1jO2S4{!wz1!%Ce'!%D@'!%D$-!$ib0S4|Q1xO3S4}!xB/QQ4{Q4|O4S4~!s9+2@Q4{!wC'|!{x&50Q1xO4S51!x-5P!sl'!s6+!sT&O2S52!t90}!wi2!sa&Q1x!{x&5!#Ar$~Q51!wi:R!t6+R!wi0Q!wi<S!tn2T!tn'!w/,U!ul&3vO2S53!w/1m!{P-54Q1wO3S55!vf/VQ53Q54O4S5!$kF&VQ2@Q53!vf&54!vf'7Q1wO4S58!vf5U!sl'!s6,!sT%O2S59!t905!vf2!sa&Q1w!vf'9Q1;Q56Q58!vf:W!t6+W!vf0V!vf<X!tn2Y!tn'Q30!t07Z!sP+Z!t00Y!t01S5:g01MOS5;Q23Q23g01MiS5<Q2\!so$!s-+1;g01NCS5=Q4nf0!t7'O3S5>Q!#L+%3g01NnS5?!%R&$1P9S5@Q4mO1S5AO3!sj%QCS5B!$qA%f\O3g01RUS5C!u9%20f1g01SjS5D!s`&Ef0O5O2O2O2i2>3LB!#F:$>O2i2?2st!s4$?fRQ5;!u+6Q!tm-Q5?fSO1Q!t[&Q!tV'Sf[O3Q!tQ-SQ!tD/!t=%!uh'Q30Q!u{$!s7+!v%+!t70R!t7&S5F!t:/RfZO3S5G!t=/RQ5E!sl+5S5HO2S5IO2g01U6!t8-O2!tK$FQ5I!$ta$g01UdS5!%7`%O2O1S5KQ20Q5K!uh2?Q1~Q1\f0!#>t,3O1O3!uS$=Q2R!sT%Q22!t6$!#?J%g01VD!$vK%!uL,@g01Wb!s{+Q!#?w43O1Q1\Q2kg01Y0O4S5LO1O3eQ5Fe!u:$GQ5HQ30g01Z@!v7&O2!y7%[X!vH0M!s<%\n!s<%ZO2S5N!s:%^H!sP0O!s<%_`!s7$2S5Pg01a9!s4'QO2S5RO2S5SO2S5T!vl$g01bR!tO2cgS5Ug01dES5VQ1LQ1MQ5V!v'$eSS5WQ5UQ5Vg01egS5XQ!sR$f;S5Yg01fTS5ZQ5VO4S5[g01g2S5\!sW$YQ!s?+]!{J$gKS5^fTO1O6g01hZS5_Q5Vf0O2S5`O3S5a!yf$JQ1\g01i<S5b!${M$!y}'Ng01jHS5cQ!s@%Q1lO2Q1\!zG&<!s_%jhS5d!s_-<Q2@!sW&g01l3S5eQ!sG&1S5fO2!#E--!#La$g01mDS5g!yp$!t9%5f!#Lj%!|1%!#6O&i2@1rpB112@i2A3rid!s3$AS5h!{k$UQ5V!s+&!vv,Q!vq'Q5[Q5]f3Q5^fVO1O6Q!v1%2O2S5iO3S5j!s]>2Q5^fW!s]-1O2S5kO3g01nUS5lQ1LQ5Uf5f3O3!us$nnS5m!v0,5O1Q!v'%5!#9$&ng01oHS5of3!v,%!sR'3!sR+!%2T$5pO2S5qQ5o!sc$!v/+!s+/i2B2r2!v/$Bi2C4rid!s4%Ci2D2r1!s2$Di2E4rid!s4%ES5r!vW$JQ5U!~A$S5sg020XS5t!v&'t!v&&sQ5tQ5Xg021dS5ug022n!z9&2Ng023LS5vO4S5wg023e!zT,2NQ5vg024FO6S5xQ5tO4S5yQ5\Q5uQ5wQ!s:+zf1g024dS5{!zx%!w1$t!zs%|O3S5}Q5<!wZ$V!ze&!wt9g0261S5~!uM%f3O!xc/`O3S60!{'-26NS61!sR,S62O2S63!{7,62!{d%!wZ%0!wZ$64!|:-Q5c!sK+!|1'!y%$g026kS65g0288S66!%M-$29DS67O3S68O1S69Q1<Q5of0O1!xo&0O1Q6!{b&!{j,012@!{r,F2a!{s%F!%f=$S6:Q!x,$:QS6!v;'6;!x,+6;Q5X!w9,6;O4S6<!wM0!s:%=!wM$;]S6>!wM,6;!wM$6?O3S6@!wM0!vk%68!s+$!vT14KO2Q!vH%!vE-!s<$1\!~=/!uQ1G2gh!uK$Gi2H1b!s1$HS6AO2S6BO2S6C!#:K$1LQ5Kg02<kfRO1Q20!#;l+Ng02>;f!#9/1S6D!sD+?G!sD$1\O3S6EO2Q2RQ5KQ20!t&%6DQ6E!#]O%!#4b-!#^N%\O2!#dR$0Q5hQ6C!z='ag02@US6F!#3O;g02A1S6GQ5[g02ADS6H!#7i0O2S6IO6!sg+!{M,f0Q5iO3i2I1o!vR$If0Q1P!#96%2A\S6!~%$5X!sx+O3S6Kg02B:S6L!s<0MQ!#92,O3S6NQ!tX-O3S6Og02BQS6P!s<0Qg02C1S6R!s<0Sg02CHS6T!s<0Ug02C`S6V!s<0WQ5Yg02D7S6!tw1Y!#76$=O6S6Z!~=/!uZ&Q5kO3S6[Q!v}-!sA'!s6+MQ5Vp-0f0g02DPS6\Q31n10112I000210!s#$i2J1e!vb$JS6]Q3;Q5if0O6Q6\g02DmS6^!#;g'!#79%!~N2!#7N%!#;]4!#7^&!#;X&5q!#;;4Q!#;6'3O1Q5p!#;61f0O2i2K2H!#^Q$Ki2L1H!s1$L!u&$!s+%@!s+$A!zB$rQ6B!y~'!s+%jQ!zC=4Q!yx>_Q5Vf!zD$_!#CH%!y}-Q!yx%6KQ6MQ6NQ6OQ6QQ6SQ6UQ!xG$Q!x4%4O=!#C`$!x14!t,$3O2S6`O3Q!#=?AX!#4-$iO3Q!#<Q'6f4O3O1!uU>5Q5^fZ!sa$!xJ%6_f!s3$\Q6^Q!#=+-7!#<X'7!#TV%!#<R&!x$$nQ5o!s@$!wZ+M2H2!wO$Mi2N2H!%M?$N!s+$K!wg4B!s+$C!s+$D!s+$EQ30Q6:Q6A!#<@&}!u>'!#<W0yQ5zf2Q6GQ5y!}N$!#;q-O2S6a!x-&t!x-,t!x-+tf2O2S6b!x-'S6c!x1&t!x1&s!#8[-O3S6dQ6L!s70e!#8i-O3S6f!tV/O3S6gQ6P!s70hQ6R!s70iQ6T!s70jQ6V!s70kQ5wQ6!tY1l!u7%!yW-t!yW&t!yW&tf1O2O3S6m!v\/!sH'!s6+MQ5t!~i$Q!~d:!~_%!y8$bf0O6S6n!y;'!#?NFQ!#?I'5O!zm/`O3S6o!~o,!#?D'5O3S6pO2S6q!#;n,p!#3K$!#?84p!#3d0!#>g:p!#>g8f0O!zi%!zW5F!s+$0!#>U%6@!vd&!#>l06<Q6=!zB%6<!zB06;!zB%r!zB%!s]$!#?V+!zB%6;!zB%s!zB,t!zB%!sU$!zB%6dQ6eQ6fQ6gQ6hQ6iQ6jQ!y&&l!si%!xt,!t5%!sf&!t0%!xt&u!u6/!sH'!s6+MQ6;!xtKs!xt%v!xt6!x?%!#@u%!x,1!#@u6p!#@u<!w_>G!s+$H!%Q,&Q30Q5MQ5TQ3!#ZJ&ZQ25!%IS'RO2O4Q1;g02ELS6w!sG&Kg02FTS6xfRO1O4S6y!u'$!sE&3cg02GfS6z!sE'{!si%I7S6|!sJ&ng02J>S6}!sJ'~!si$!sE&47g02KSS70!sE&71!#[W+BQ4E!s='2O2S73O2S74O2S75O2fOQ30Q6yQ7!%dt$\Q1:O1S76Q!t}&!vc$76Q3N!s8'3Q6F!s8&76!u=&\!$bx$4!vN$=g02LfS77f[Q2KQ3MQ3OQ1ufO!#s7%3OO2S78!#ry$g02NJQ1rQ1uO!tm$9O8Q6xfSO1f0O!#tE$L!tr${Q74Q2R!tC$z!tj4z!tj>3c!tj,Q!te$3c!te,NQ78Q!tE%z!tE6~Q7!$EZ&!wE&!#uD'q!s8'!tE$!s8%3>!w]&\!$Ja$!v1,NaS7:Q1Rf[Q3nQ1tQ3qfMO6Q6}!tD571Q72!tD&!xD&!tD-!s8&!tD947!uc/!t?&47!t?&LO6Q70!t?1fJ!%YP+Q5M!#ZS$NQ5S!{M/!#wT%!|w$!s9'=!&$~&!&3-&7;!#b\&Yg02P4!%XE%!#fV,7<O4S7=!sm32!s%7!&7<%!s$,S7>!#cd'Q3BQ1l!t+3?O4S7@!t+0{!sY1|!sY1O4S7A!sS,|Q1}O4S7BO2S7CO2S7DO2fI!wY$=Q7!%om&7;!#3c'4pQ7;!wQ%!s4%2N!su&\f0Q7<!wQ&<fAQ7;!xS2@Q7C!sx'>!#4]+3Q7>!sx+53!sx2?!sx+2Q7>!sx2AQ7BfUfT!x=,N!x=%OQ5!#>J$!#VH3u!#@o+1Q!#UA+|!tP%!sP:2Q6aO6Q!#@V3u!#9:A!#?0'6mQ!#=s&g02QA!#6?$Wf_f4f3O5!#;sFO!uP%PQ5Q!tG$!#Sk3u!#;}+1Q!#SD'6?!uP+!sP72Q6rO6Q!#;d3u!#;dJ6uQ!#:O&g02RW!uK+4!#9_DQ5Pe!#@`&aQ6ZQ6[Q1LQ65Q66f2O1Q67!w],!#I=-!#G~%`!#G~+g02SnfXf`f5f4!tJ-!#GC:!#L+&5Qe!%e>-2UF!#i1&!#A/$!#iA0DQ5!#wY%!#iF$eQ5H!sf-f;Q5:eO4i2O2_H!t0$Oi2P2PS!s2$P!%x0$n211!#>:%1!#>C+212Li2Q4LC48!sT$Q!sf%!sZER4LC16!sT$Ri2S4AUX!#Ik$S!sb'0!sb:!tp'T2N!s2%T!t<EU3LC!#B2$U!toKV2ML!s2$Vi2W3CXT!s3$Wi2X3CXB!s3$Xi2Y3CXS!s3$Yi2Z3CXU!s3$Zi2[3CXA!s3$[i2\3CX!#QC$\!u;'212\i2]3st!tA%]i2^2MI!tm$^i2_5GUAR!#Lp$_i2`3GOT!s3$`i2a3LC!#AP$ai2b2L!vW%bi2c4NONE!s4$ci2d4auxv!s4$d!s+$3o").
Qed.
End CANSEC2.
