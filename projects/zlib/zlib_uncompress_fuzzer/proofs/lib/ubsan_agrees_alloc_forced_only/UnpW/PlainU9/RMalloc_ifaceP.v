(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require RunHit.  (* a worker (A1) miss kit *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM12. Import MM12. Import MM12.MallocHINV. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_A. Import MM12.Malloc_iface. Import MM15.InitMem. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM01. Import MM01. Import MM01.F_malloc_top. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM02. Import MM02. Import MM02.Malloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require Import RMallocRep RMallocTree RMallocKit_B RMalloc_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM01. Import MM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU9 Require PM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMalloc_ifaceP () := KReplay.lz_vm "#$j~C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW6M!s>$:!s,%Tree3memI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!tm>Z!tHI1C!u{@;bv_unsigned!tW>t!u682eq00!s@29Datatypes6option!w&/!sH:2C9!y+s3Lib4Step8rw_cellsC4ELinuxProcessSemantics?!s<23Run<run_segments!zqz7PlainU94PImg5psegsC8!t8s6RunCtx6rc_inp!t-|5rc_s!t,~rc_mb!y]<4list02I!y[x5Cells4cell00K!t1~!t1%4!}eA7Z_to_bv!~v@1!tu~!tu&2!wSB!tQ~!tQ'!t1~!t1'5!u\<3nat!u{>!sE$1C!sE+5Lists7ListDef6repeat!#5Kx8RunConst3CAN!t1y3Mem7mem_inv!t0u4Spec!#=f%5minit!#7#~nU9:R!t;%Rep<ref_reserved!wf~onst4ATOPI!v]~oc6mstate00!uAy7InitMem?!#<Q&_recastC!#>-;lengthK!#BuC!#@CAD!#5\%_obligation_1C;!y<x!vi&4MM159!y?+>ctx_head!#?B%!v~~!v~/image!#D_<3ad!#CK<6of_natC4!sF&9micromega;ZifyClasses7rew_iff!sMB9and_morphI!#:$>0!smB6eq_iffK!#E3:1!sfB5mkrelC!se78iff_refl!tQCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#9,?0I!sj5:ZM!su,!xE$!y{$!#HK=!#<u$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'!xy7!su%5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#BO=!v>$!t8J5!t8E3!wo<8B!uq&C!z`@CZ!sT$Checker_sou!xL?bool!#P1=!sF%1!t@A=!t@0C!{<<4find!#7R~em:rw_bytes_b!}2@!#50B;!#7-%_rev!#8><pow!sC<>pow_pos_nonneg!#To74True!#W$=:pow!sf&!yOE7!#7m73a!}T%!tL<1C!#I>}8!#;~$wf!t3~s;!t3%!xe$!t6~s:!t6%size!#;98eq_ind_r!#AA~!#AA32wz!#I{~oc>c_mmap_counter!t;~loc3ctx!v]~!v]6pw!uH~loc@c_free_meta_head!t=~loc<c_avail!t>$!t9~locB!t9/!y5%!t?~locG!t?0are!tD~!tD,Bc!t>&!sK$shift!yH~!yH%!uW,!yH~!yH&!t=0tail!yL~!yL4areas!#<O<mul!#7xx!#U]'6SECRET!tQ<7mul_0_r!#XS~!#XS0?r!#R;~!#R;&3Arr4u64s!#6l~!#6l35zeros!#V%~!#V%8tail!#nE&!#=P55proj1!#Y-;3app!u&~!u&%02=!s2%_ifaceP<!#Vt'app!z<~inU9=R!tI/5RHEAP!~d{PState7ps_init!#K_<prod!#^xz5Image9!#bH&Z!#pHxHit:vdso_resvZ!{[~!{[&3<!#6`%locks5block!#v;~!#v;&:RAUXV_CELL!#\89x01!#z_9x!#Yf,7Sorting;Permutation!s2/!x|w!#id/strip!{^~ate4ps_m!#9B~!#9B05rmre!#4j~!#4j$12!$+$%HINV9HINV_from!vi~ate6ps_brkC!yU?@!s2-!#bl$!wA~nU9>!#6G/P=!#3h'_refK!v,~te!s,&!#T~v!t5$5Stdio;stdout_!#rv~!#rv4;rregions_wf!tD~!tD29!|K$_ctx!tB~!tB2=!tB%globals!w$~!w$4!tF$!#H]$!#x>~!#x>1!ud%roup!tE~!tE:shadow!tE~!tE28rstatics!#qj=N00!#z2~oc6!|X%00C3!#x1$4base6lookupI!s:'gma!s'%00!#xY&7n!ty%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!#=Z~oc9s_!#31%!$:TC1!tX~!w/$_base!#x^<modulo!#@a~oc5r_len!t2~loc;round_up_pg!t8~!t8$anges_fre!#eX83no!$@x9or00!#RH~!#RH4lr_lo!~&~loc4area!#G<~!t3%ptr!~J+decid!~J$prod_!~h&!#3%2Z!#3%;>!s]$!#3+3!#3J,Z!sD-!uO~oc7s!#;5%!#UM;f!$/r=3snd!xL~!}r$kind!xM~!xM$6r_kindK!uA~!uA+3!{u~loc4ghdr!vN~!vN$8s!#@=&!t5~oc:s!$:f}!xn0s_atop!vS~!vS%secret!#7\76!#v6$!#?w/5empty!#?'/:gmap_!s>08fin_maps<!#?B$_!s\59!s\$fmap!s=0B!s=$partial_alter!s]6o!s]3!tR%merge!t47old!#A-5finmap!#:675False00!v689!sC$_!$%j{3Arr6u64ar!#zP~!#zP47active!#g,~!#g,46usage!#jk}5u8!vg~!vg8:unmap_seq!vj~!vj68bouncess!#YD~!#YD4C!zj%_of_!#j:&'!|G23Nat!#s;|3ArrA!xU$!tR/!$$=~!$$=4b8!#XO~!#XO2area_rep!tB~!tB2:rgroup!tC~!tC6;r!#Ub$_!#d[~!#d[7>!#d['_init".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache. Import PM01. Import PM01.RunDraw.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)

Section CANSEC1.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *) Context {rc : runConstT}.
Lemma rregion_addr_facts : forall st m rid r,
  rmrep st m -> (s_regions st) !! rid = Some r ->
  4096 <= r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <= ATOP
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x95000 <= r_base r).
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
    /\ (r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x95000 <= r_base r).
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
                        \/ RGOT_SSP <= a < RGOT_SSP + 8 \/ RSSP_GUARD <= a < RSSP_GUARD + 8 \/ a < 0x10000 \/ 0x95000 <= a).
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
  RHEAP s LB m -> munch W m m' -> wmono (run_segments psegs rc_inp rc_sp rc_mb) m m' -> Forall (rclient_write_ok LB) W -> RHEAP s LB m'.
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

Lemma reservedZ_ref : reservedZ psegs ++ RunHit.vdso_resvZ rc_inp rc_sp rc_mb = ref_reserved.
Proof. unfold ref_reserved. f_equal; vm_compute; reflexivity. Qed.

Lemma u64arr_of_rw_cells' : forall m A n bs k, rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m A [CB n bs] -> bs = u64s (repeat (wz 0) k) -> (n = 8 * k)%nat ->
  u64arr (run_segments psegs rc_inp rc_sp rc_mb) m A (repeat (wz 0) k).
Proof.
  intros m A n bs k [[Hwf HB] HW] -> Hn. cbn [cells_bytes cbytes app] in HB. rewrite app_nil_r in HB.
  split; [exact HB|]. cbn [cells_size csize] in HW. rewrite repeat_length. replace (8 * Z.of_nat k) with (Z.of_nat (n + 0)) by lia. exact HW.
Qed.

(* [comment removed for export] *)
End CANSEC1.
Ltac rimg_chunk NONE m A cs H :=
  let bs := eval vm_compute in (cells_bytes cs) in
  assert (H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m A cs);
  [ apply (rw_cells_recast (run_segments psegs rc_inp rc_sp rc_mb) m A [CB (length bs) bs] cs);
    [ apply (rw_cells_image0 (run_segments psegs rc_inp rc_sp rc_mb) m A bs);
      [ intros a Ha; apply NONE; cbn [length] in Ha; lia | vm_compute; reflexivity | lia | cbn [length]; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  | ].

Section CANSEC2.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *) Context {rc : runConstT}.
Lemma RHEAP_init_proof : forall (m : mem) (auxv : word),
  (forall a : word, 0x94548 <= bv_unsigned a < 0x948f0 -> m a = None) ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m 0x944d8 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)] ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m 0x944e0 [C8 auxv; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 0);
                            C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)] ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m 0x22ed0 [C8 (Z_to_bv 64 0x944b8)] ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m 0x944b8 [C8 CAN] ->
  mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m ->
  RHEAP (ps_init (reservedZ psegs ++ RunHit.vdso_resvZ rc_inp rc_sp rc_mb) ATOP) [] m  (* a worker (B1) *)
  /\ rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m RAUXV_CELL [C8 auxv].
Proof.
  ltac2:(KReplay.run1z (kr_t_RMalloc_ifaceP ()) [] "#&__p%1p%2p%3p%4p%5p%6p%7p'2g0000g001]S10g002@S11g002^S12Q!s%1g003CS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q1:g003hS1;g004CS1<g004_S1=!sw/5=S1>!s7'>!s+4!s>24O1!s$'S1?!s/'@!s,%A!s,%B!sJ,O1S1Cg005bS1DQ19f0O2S1EO2S1Fg006LS1GQ1EQ!ta-!t8'!s%+!s;/?!t%/!s$1S1HO2O2g006hS1Ig007BS1JQ10Q11Q!vF%KO1S1LO1f3f1O1g007dS1MQ1LO1O3pB1000i201apB1120g008FS1Ng009jg00:cS1Og00<MS1Pp,4RCa!sl%=mS1Q!s7/?LS1R!s7+O4S1Sf2!u[1>!vs-!s/%!vc&TO1S1U!uL,V!s/'Wg00@kS1Xg00AKS1Yg00BnS1Zg00DQS1[Q1K!t2$3O1O2O1S1\Q1XQ1YQ1ZQ!sD$g00E7S1]O2S1^O1S1_!sG'!s/3g00EUS1`!s^$9Q!sY%a!uR$G8S1bQ1YO1O3S1cO3S1dO3!s$$4Q1NQ1Sf3!x>4!u^%U!wx3e!t<+GXS1ff2O1!tW'fQ1aO1S1g!s7-!tZ%!t%8>!um%!s|$hO1S1i!t6+!v%$j!sm7!y&$k!sG%l!sG'!t?G2Q18!uB3m!sn%n!uI+I;S1og00J^S1pQ!s%~!s%Tg00K=!u0,q!s/'rO1S1s!uO1O1S1t!s93!sI5u!sIEvg00K\S1wQ1LQ1^Q1vO3O2Q!yc-xO3S1y!yc&3S1z!yj-4!#3&6!|V5!s2+5!t]C{!xV@!st/T!sc5|O!zi$!u1'!tt+5Q1|!s~+g00L;p,2rcO1!sT/S1}O4g00M^Q1Sf6O2g00O@S1~Q1]g00PdS20!#3T-R[S21!sn'3S22g00T?S23g00UfS24Q1Sf8!v>7!#70025!ti'og00WTS26!wQ$XQ1Lg00X4Q1K!tQ%XW!s1%O2O3S27!sI%Q!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/hb!#>%%!#3g%28!s1'!s$3S29!sA;!sI,:!sIC!s$cS2;O2S2<Q2;!#6#/2=g00YJS2>f0O1g00[FS2?!~d%25Q2;Q1:Q1;Q1<Q25Q1EO2Q1GQ1Eg00]4S2@Q25g00]QS2AQ2<O1O2S2BO2O2f8f1g00^1S2C!sg-DQ19f!sL$DO2S2EQ1GQ2DQ!so$Q2A!#9xU!s%Rv!#7$2!s$SS2FO1S2GO2S2HO2S2IO2Q1;Q!uB2!#9Y83!sr3JO2S2KO2O2S2Lg00^XS2MQ2EQ2I!sx2g00_AS2Nf0i211xpB0121Q2JO1S2OO2S2PO2g00__S2Q!sg$Eg00`ES2Rp-0Q2!x$$I!s1%Q2EO3eO3g00`_S2SQ2NQ2N!t;$Nf0!t$&!s4$Q2Ng00aDS2TQ1Gf1f0O2O1i221y!sM$2!sS%S2U!tv$DQ2R!s\$!xK$VQ2HQ2Pg00abS2W!t4&!s%0@!t@/!s1:@!sS'R!t\%bH!tg+bkQ2@!td&4O2i231m!s]$3i241n!s1$4S2X!ys$5!tk'5O2S2YQ2GQ2Og00cOS2Zg00d4S2[!tj-A!s%$!tb9[!sr'Af0O1O!u}+\Q2FQ2J!sD'JO2O<S2]OBO<O6f0O4Q2LQ2NQ1bg00dSS2^!}'$e?S2_Q!s3'_Q2N!|2%`g00f=S2aQ2N!sB$f[S2bg00g?S2c!s;'gjS2dg00hIS2eQ2eg00hiS2fg00iIS2gQ!sQ&Q2dQ!sG$Q!sB%mS2h!sB:jQS2i!w&%k<S2j!vV,kg00k_S2lg00lF!uB$3O2S2mO4g00liS2nO7Q!t#9Q!sz$Q2mg00mIS2og00n0S2p!s<$kQ!t6&J!#>j$qO4Q2nO7O7Q1MQ2eO1Q!uB9!t<B!s{$1CO2S2rQ2lQ2m!t#&S2s!twCQ2o!sg'HO2!t_+S2tO8g00nS!sd,fO2S2ug00o5f0f2Q2Rg00ogS2vg010GS2wO2S2xQ1IQ!s9%gf0f2O2Q2wO3dg011!}>$1]f1O3O4S2yi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!zJ$8!sr$!#6u%f0O2Q1Gf0Q!#3q$!s?&1Cf1!s?%1!uU%2S2z!#Qq$pB1128f0!#7W%3O2!zO%{i297__arith!tD$9i2:3Ha0!s3$:O2i2;2Ha!tQ$;!s+$0Q!uj-22S2|Q1S!#9Q$O3!ur%Q1b!{b$Q!{j+13[S2}!vw&!{c%!xSH]O2S2~!xS$k!ws&Q2uQ2y!va%!vU%!vL%!uw$]!{;$f!u4%9g0149S30!vS$Hg014d!#7m&!#Xu$31!s6$8O1S32O2S33O2!sS$KQ33O2S34Q!#6K+<!#6K/<!s=&2TQ1<!#6F&!#6A/35Q2HQ2KQ!#6$_!#5A'!#56$JQ2]OBQ33Q33!#4C%!tx%6O<g015AQ31Q!uB%7Q1GQ1]Q3!y&$!v;$32!#>,%]!s\$!y1+000S38!sK'1O2S39g015iS3:g016E!s|%f1O3pB0!sZ$012;S3;Q39Q3:!s`'!sz/!sF$<!xy3Q!xtQqQ2lg016!y&-!uE%9O3S3=!y%C34!xy'i2<6__sat!s6%<i2=!s6%1!s6$=O4!xA$B!u:$eO8g017LS3>!uS$;!s+]3:O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3FO2S3GO2g017gS3HQ!tJ%3GQ!s2,F!s2-E!s2-D!s2-C!s2-B!s2-A!s2-@!s2-?!s2-:!s2$HO4S3IO4!s$5g018CS3JQ!#E3$O1e!zA$_Q1LO1S3K!#Eb%IQ3Kg019hS3L!sQ+Q3LQ2=O1O3d!s[$[g01;PS3M!s<%2O9!#S,%!#E}$!s\%4g01=7S3!}7%]!s+$I!t?$Y!#[T,g01=US3O!t7&!s=&`Q3OQ1]!~F%P!s</g01?Eg01A2S3Qf2!#CB&!sv/BTS3Rf2g01DDQ!sK+!#\q/!sF&F3!sF;Og01G^Q!t18!sD%IO!sD?KE!sD;!tH%M6!thANe!sFAPT!sF2!#WX'!s$6Q2>!sQ$3i2>1z!~]$>!xk'YO1Q2>f!sn$g01REg01RbS3S!#W>%Q1]!s?$THQ!s:+O1O6!x:-g01TiS3T!sD$f1O2!sw'3S3UeQ3UQ3N!t:/2!#3X$!xu%!yM$;!#;]$4i2?1l!tn$?f1Q!sx'2O2S3Vf0O6!sU&:Q25Q3VO4Q!#Xq$;Q2K!v@'oQ!#XK,!#QY~!#QYR!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/N2;!#I28!s$~!s$~!s$~!s$~!s$~!s$~!s$KS3WO2S3XQ3W!#s{/3Y!zD$YQ1o!#qwT!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%O2F!#\0&!s$~!s$~!s$~!s$~!s$~!s$~!s$YS3Zg01VcQ1wQ1:!#eM&Q1vO3S3[O1S3\!#8|0]Q!$,h$;Q2KQ3W!$,h,K!$,h,Q2@Q2KQ2AQ3XO1S3^O2S3_O2O2f;f1Q!$,\+K!$$,$3`!$&<,!s^%ZO1S3aO2S3bO2S3c!#v$$!sO2!$Bb82!$C~+S3d!ug3eO2S3fO2O2S3gQ2MQ3`Q3c!t$3!#r%,3eO1S3hO2S3iO2Q2Q!sX$`Q!$'S$3`!$'S'!s=$O3eO3Q!$'N=!$&|'VQ3bQ3i!#sjcK!s%$!$$s$KO2S3jQ1I!s4%Q2KO3eQ3aQ3hQ2ZQ!$&2K\Q3ZQ3e!#tU&eO2O<S3k!$%r,3g!uU$!#s%2`!#r|+b!#r|8!#~uVq!#~j/!#~gGp!s_'j!u8'S3lO3S3m!$$Y5tO8!#t7:!v0$!#}X-K!#}X+!y]%Q!#}?0Q2{!#tf$!#|u&!#vo$!s+$!#|o+Q!#|j%KQ3W!#|j:!#voQ!#|Z$q!#|ZIK!#|Z+Q!#|U$3bQ!#|3&3f!#z9%n!#|3=35!sY$f!{#i3j!ze$eQ3k!#{k'36O<Q37Q38Q3;Q!#z0b3mQ2lQ!#ypEn!v7'!#yf$!#y\-3_!#y\&Q3>!x8$[!|8$ZO3Q3:!#ut$Q3ZO2Q3HO4Q3JQ3]O1eS3oQ2RQ3K!#HL%I!s1$L!sC$!s-$YO1O3dS3p!si'M!s:%2S3q!#v]'!#6r$]!#o_'<!$:=<h!#5J0rO2S3sQ3YQ!#7g'<Q3s!#7g/3s!#7g13sQ!#7_$tO2O2f<!#7_-3s!#7_%u!#64+3sQ!#7W$vO2S3w!#7W%!sG2!}>$x!#6|$yQ2MQ3uQ3w!sM4hO2S3z!#6l%uQ3u!#6l&u!#6l+uQ3u!#6lOvQ3z!zkc3s!ur$!#5m$sO2S3{!#6l%!s@$!#6l+!#6'0yQ!#6'~!#6'0!$7$03rO2O3S3|!#6AY3|Q!#66$}!#66`3s!#66,x!#66b!zz$!#66n3|!#66H3s!#664v!#66+x!#66%~!#66AvQ3x!zIi3{!#66~!xp$}!#66I~!#66=t!#66+oQ3pQ!#5,,!#48$!#5,+=!#5,<!s+$3dO1S40!#C^141O2S42!#Ws+!#~G$2:O2S43!s-$!#FF,44!#XD,ug01XBQ1uO1S45!sN16!#6,%=Q42Q2:!#6,+42!#6,142Q2AQ43O1S47O2S48O2O2f=!#65-42!#65$49!#5E+!s^%!tK%!t{$;O2S4<!#6=$!sO21=Q17O1S4=O2S4>O2O2S4?Q2MQ49Q4<!sU3!yI-4=O1S4@O2S4A!#6U$49Q49!#6U%49!#6U'!s=$!#6UN4;Q4A!{2c42!t~$RQ2NQ4!uL$B!#6U%!s@$O3eQ4:Q4@!#FCQ1uQ4=!s}'=O2O<S4C!#7>,4?Q!#7>~!#7>>41O2O3S4D!#7>Y4D!so'!xz$EO3S4F!#7I`42!#7I+!ys%!#7I^!|>$!#7In4D!#7IH42!#7I34;!#7I'4>!#7I$4G!#7I@4;Q4>!{=i4B!z{$=Q4C!#7Iy4F!#7IH4G!#7I<48!#FY41uQ1u!#FY-1u!#FY,46O1eS4H!#FY%!#6a$!#FY&46!#FY$44!#FY$4I!#FY+!s:$2S4J!#8R'=!vF$6!#8R'>!#8R<>Q!#8J4KO2S4LQ44Q!#7W'>Q4L!#7W0L!#7W2LQ!#7O$MO2O2f>!#7O/L!#7O%N!#6O,LQ!#7G$OO2S4P!#7G%!sG2!}C$Q!#7?$RQ2MQ4NQ4P!sM4@O2S4S!#7/%NQ4N!#7/&N!#7/+NQ4N!#7/OOQ4S!zpdL!ur$!#60$LO2S4T!#7/&LQ4L!#7/+!#6F0!sV$!#6F~!#6F<K!#6F$U!#6FZUQ!#6;$V!#6;aL!#6;,Q!#6;cL!#6;rU!#6;IL!#6;4O!#6;+Q!#6;%W!#6;AOQ4Q!zIi4T!#6;~!xp$V!#6;IW!#6;=M!#6;'4HQ4IQ!#52,>!u=$!#52+?!#52<i!#5,0XO2S4Y!#FQ39O2S4Z!s-$!#F%-[g01Z5S4\f7O1!#5\%?Q4YQ29!#5\,Y!#5\2YQ2AQ4Z!#78$]O2O2f?!#5a/Y!#5a%^!#4q,!s[$1tO1S4_O2S4`O2S4a!#5i%!sO11=Q16O1S4bO2S4c!#5q$dQ2MQ4^Q4a!sU3!xu-4bO1S4eO2S4f!#6%%^Q4^!#6%&^!#6%+^Q4^!#6%O`Q4!#]Nc4Y!t~$!#6%$YO2S4g!#6%&YQ4YO3eQ4_Q4e!#F2RtQ4b!s}'b!#F2$h!#6j-dQ!#6j~!#6j?X!#6j$i!#6jZi!so'b!so%j!#6raY!#6r,c!#6rcYQ29!#6roi!#6rIY!#6r4`!#6r+c!#6r%k!#6rA`Q4c!{:i4g!zx$bQ4h!#6rzj!#6rIk!#6r=]!#F/-!$_]$!#F5%rQ1rO3S4lQ3?O2!$]}%!s4$!#FF&rO2Q!$^$$Q3JQ!#62$!$]k%3K!#6Y%!#FI'!sD&!s2$[!$]^,Q3M!s7%!$]Y+?!v^$!sW%!#8?&@Q1C!#7k38O2S4m!s-$!#7k-!%86%Q3P!s</o!#7u%!sp$28!#7u&F!#7m+1CQ2AQ4m!#7m$pO2O2f@!#7m-1C!#7m%q!#6m+!s[%1qO1S4rO2S4sO2S4t!#7m%!sO11=Q14O1S4uO2S4v!#7m$wQ2MQ4qQ4t!sU3!#7m-uO1S4xO2S4y!#7m%qQ4q!#7m&q!#7m+qQ4q!#7mOsQ4y!{Yc1C!t~$!#F@$CO2S4zQ4rQ4x!#7^RqQ4u!#7^&u!#7^${!#7^-wQ!#7^os!#6vL2r!#6v&u!#6v$|!#6v`1C!#6v,v!#6vb!{9$!#uZor!#6vH1C!#6v4s!#6v+!#fU$S4}!#6vAsQ4v!zCi!z8&uQ4{!#6vz|!#6vI}!#6v=p!#6v+IQ3JQ4o!#68,8!#68/o!#64%n!#642n!#64/@!ut$oO4g01\1S4~!s>&AQ1Wg01\LS50Q1!#G0'!%KG'!%J~-!#6+'51O3O3S52Q1dO3S53O4!zv$!sx$BQ1WQ52O4S5!%B;&BQ2@Q1WQ2AQ3MQ5!$j4%S55Q1dO4S56!$u0&!sl,A!sl'!s6+!sT&O2S57!t903O4!sd%g01\iS58!sf-Q1dO5f>O4Q57Q1;Q54Q56Q1;g01^gS59!%C4%p,2rcg01`ZQ50g01b@S5:!yy%O2S5;g01b`Q1OO1g01dFQ!%PT,Q!%PO,Q!%PJ-!v@$<Q!%D/+2S5=Q1bg01ejS5>O1fCO5!u@&Cg01g`S5?!w5'ffB!$mL/4O2f0!sS&D!v:2E!v:'Q!xE+F!w8&1=!$0x+O2S5@Q!xU%51Q1cO3S5A!x%/GQ5@Q51O4S5B!s9+2@Q5@!x%'1!so'CQ1cO4S5D!x%5F!sl'!s6,!sT%O2S5E!t90A!x%'Q!w|%!sa&Q1cO5f0O4Q5E!w|$BQ5D!s/$!ww0Q!vn$Q!vi$H!vi+HQ!vd/G!vd<I!tu2J!tu'!vd,KQ1eQ!{~0ffJ!sw/S5FQ!%L[&!uu'LQ!%R|&Q1ffK!sU1GO4S5H!sP+2@Q1e!vz'G!vz%Q1zO4S5I!vw5!t]%F!u$+K!sf1F!sf-O2S5J!t_/!xe&G!t}&!w<0!s~&Q1zO5fGO4Q5J!w3$HQ5I!w<AM!w<+M!w<0L!w<<N!v<0MO!%NJ6O!uN0!sS+N!sS0!ub,!wv,P!s_&1kO2S5K!x%1!%Uu'!%VP'!%V8-!$wE0S5LQ1yO3S5M!xI/QQ5KQ5LO4S5N!s9+2@Q5K!wJ'L!|-'OQ1yO4S5P!x55P!sl'!s6,!sT%O2S5Q!t90M!wp2!sa&Q1y!|-'Q!wg$NQ5P!wpAR!wp+R!wp0Q!wp<S!tu2T!tu'!w6,U!us&4:O2S5R!w61n!{^/SQ1xO3S5T!vm/VQ5RQ5SO4S5U!s9+2@Q5R!vm'S!vm'VQ1xO4S5W!vm5U!sl'!s6,!sT%O2S5X!t90T!vm2!sa&Q1x!vm'X!vd$UQ5W!vmAW!vm+W!vm0V!vm<X!tu2Y!tu'Q3>!t7>Z!t7+Z!t70Y!t71S5Yg01iOS5ZQ23Q23g01iiS5[Q2_!so$!s-+1;g01jCS5\Q5>f0!t7'O3S5]Q!#OF%3g01jnS5^!%eC$1lRS5_Q5=O1S5`O3!sj%n5S5a!u,/f1f\O4g01oeS5b!u@%!%X^,f1g021]S5c!sp&df0O5O2O2O2i2@3LB!#C7$@O2i2A2st!s4$AfRQ5Z!u<6Q!t}-Q5^fSO1Q!tk&Q!tf2Sf[O4Q!ta7SQ!tT/!tM%!v0'!w^$\Q5>!s7+!vI+!tG0R!tG&S5e!tJ6RfZO4S5f!tM8RQ5d!s|+5S5gO2S5hO2g023B!tH-O2!t[$eQ5h!%'1%5;O1S5i!st/Q5i!v+2^Q1~Q1]f0!#?k,3O!%8u$12!#TW$3Q5^Q22!t2$5<g024!sx,!%+s%!u\,_g025l!t#+Q!#@m/3O1Q1]Q2ng027!~3$jO1O3eQ5ee!u5$fQ5gQ3>g029<!vB1!yi&2;2!vZ7k!sC%<f!sC0ZO3S5l!sA%>^!s^7m!sC%@T!sC&!s>$3S5ng02BK!s;2oO2S5pO2S5qO2S5r!w9$g02DB!ty9F5S5sg02FSS5tQ1IQ1JQ5tO1g02H:S5uQ5sQ5tg02HNS5vQ!sR$HbS5wg02I;S5xQ5tO4S5yg02IYS5z!sW$wQ!s?+{!|>$J2S5|fTO1O6g02KZS5}Q5tf0O2S5~O3S6!#5_$GQ1]g02L<S61!%2I$!za'Ng02MaS62Q!s@%Q1mO2Q1]!{'&<!s_%NAS63!s_-<Q2@!sW&g02OeS64Q!sG&1S65O2!#FU-!#Py$g02QOS66!zQ0!tB&65!#Q3%!|v%!#7j&i2B1rpB112Bi2C3rid!s3$CS6!#Hz$sQ5t!s+&!w#,Q!vz'Q5yQ5{f3Q5|fV!zk$!v:%2O2S68O3S69!s]>2Q5|fW!s]-1O2S6:O3g02S9S6!v\$5sf5f3O3!u|$SRS6<!v9,5O1Q!v4%!%i#$2S6=g02SlS6>f3!v6%!sR'3!sR+!$RQ$6?O2S6@Q6>!sc$2!%Cs0!v;'D2r2!v/$Di2E4rid!s4%Ei2F2r1!s2$Fi2G4rid!s4%GS6A!vW$:Q5s!#L%$6Bg02U_S6C!v&&6C!v&%6BQ6CQ5vg02WDS6Dg02Xg!zB&!yK$YES6EO4S6Fg02Y^!z],2NQ6Eg02Z?O6S6GQ6CO4S6HQ5zQ6DQ6FQ!s:+I!{%$Z]S6J!{%%Q5}Q6C!z|$6KO3S6LQ5[!wZ$t!zn&!wt9g02\CS6M!uM%f3O!xc/!{m$N!{4/\`S6O!sR,S6PO2S6Q!{@-P!{m%!wZ%0!wZ%R!|C-Q62!sK+!|:'!y%$g02]=S6Sg02^cS6T!%`U$2`HS6UO3S6VO1S6WQ1<Q6>f0O1!xo&0O1Q6P!{d'!#9d,B!{r,H2a!{s%H!%zc$S6XQ!x,$anS6Y!x,'Y!x,,YQ5v!w9-YO4S6Z!wM1!s:$[!wM$cSS6\!wM-Y!wM%]O3S6^!wM0!vk%6V!s+$!vT14bO2Q!vH%!vE-!s<$1]!~=/!uQ1I2gh!uK$Ii2J1b!s1$JS6_O2S6`O2S6a!#;$$1IQ5ig02e:fRO1!#3P-!#<b+Ng02fc!sF%!#9r+S6b!sD+hH!sD$1!uQ$cO2Q2RQ!#;q0!t<%6bQ6c!#b,%!#4}-!#c/%]O2!#i3$>Q67Q6a!zO&60g02ioS6d!#3a;g02jKS6eQ5yg02j^S6f!#8+0O2S6gO6!sg+!{_,f0Q68O3i2K1o!vd$Kf0Q1M!#9Q&k6S6h!sr$v!sx+O3S6ig02kTS6j!s<0kQ!#9M,O3S6lQ!tX-O3S6mg02kkS6n!s<0og02lKS6p!s<0qg02lbS6r!s<0sg02m:S6t!s<0uQ5wg02mQS6!tw1w!#7H$=O6S6x!~O/!uZ&Q6:O3S6yQ!v}-!sA'!s6+JQ5tp-0f0g02mjS6zQ3:n10112K000210!s#$i2L1e!vb$LS6{Q3HQ68f0O6Q6zg02nGS6|!#<&'!#7K%!~`3!#7`$!#;x4!#7p&!#;s&6@!#;V4Q!#;Q43O1Q6?!#;Q1f0O2i2M2H!#aD$Mi2N1H!s1$N!u3$!s+%B!s+$C!zK$AQ6`!z/'!zQ%9Q!zL=4Q!z%=!#;@$!zM$}!#DD%!z--Q!z%%6iQ6kQ6lQ6mQ6oQ6qQ6sQ!xP$Q!x=%4O=!#DX$!ww3!t,%3O2S6~O3Q!#=ZAXO1O6!{d$Q!#<l'6f4O!vT$!uU<5Q5|fZ!sa%!xS%}f!s3$zQ6|Q!#=G-7!#<s'7!#V;%!#<m&!x1$=Q6>!s@$!wZ+O2H2!wO$Oi2P2H!%\-$P!s+$M!wg4D!s+$E!s+$F!s+$G!ws$XQ6_!#<[%6L!u>&!#<r06HQ6If2Q6e!s1$f!#<40O2S70!x-%!s]$!#=\+!x-%6Cf2O2S7!#IL&KS72!x1%!sU$6hQ6B!#8v-O3S73Q6j!s704!#9+-O3S75!tV/O3S76Q6n!s707Q6p!s708Q6r!s709Q6t!s70:!s1$!tY1;!u7%!yW,!u[%!u4&!uV%!$HU$7<!v\/!sH'!s6+JQ6C!~r$Q!~m:!~h%Q3HQ71f0O6S7=!y;&!#?iGQ!#?d'5O!zm-5~O3S7>!~x-O!sM,S7?O2S7@!#<1+7?!#?_%!#?S2!s?'!#?S'!#?&87?!#?&8f0O!zi%!zW5H!s+$0!#>p%6^!vd'!#?//6ZQ6[!zB&Z!zB1Y!zB%A!zB&Y!zB,Y!zB+Y!zB%B!zB,C!zB&Y!zB+73Q74Q75Q76Q77Q78Q79Q!y&%7;!si%!xt-Y!xR&Y!xt&Y!xt'D!u6/!sH'!s6+JQ6Y!xtKB!xt%E!xt6!x?%!#A8$!x,2!#A85!s<'!#A86!w_>I!s+$J!%`M&Q3>Q5kQ5rQ3>!#[8'25!%Xs'RO2O4!#Q2$nfS7F!sG&Kg030GS7GfRO1O4S7H!u'$!sE&3sg032<S7I!sE'J!si$340S7K!sJ%42g035PS7L!sJ'M!si$!sE'Lg037HS7N!sE'O!tm+!$&g$!s=&PO2S7QO2S7RO2S7SO2fOQ3>Q7HQ7SQ2!%\|$:O1S7TQ!t}&!vc$7TQ3[!s8'3Q6d!s8'T!u=&\!$r0$4!vN$?g039>S7U!#Tn&[Q2KQ3ZQ3\Q1vfO!#u{%3\O2S7V!#ue$g03;@Q1sQ1!$&3$7WO9Q7GfSO!~h$!w`%!ty$JQ7RQ2R!tJ$I!tq4I!tq>3s!tq,Q!tl/3s!tl,NQ7VQ!tL%I!tL6MQ7Q!u6&!wS&!#x7&45!s8'!tL$!s8%3K!wk&\!$Un$!v?,;WS7XQ1Sf[Q42Q1uQ45fMO6Q7L!tD6OQ7P!tD'N!tD4N!tD?L!uj/!t?'L!t?&LO6Q7N!t?1f!{U+O4Q5k!#[^$lQ5q!{[/!#zG%!},$!s9'=!&=+&!&G;&7!#h6'Zg03=C!%gs%!#hB,7ZO4S7[!sm3!$c31!s%%A!s|%!s$,S7!#{H'fQ3OQ1m!t+3]O4S7^!t+0{!sY1|!sY1O4S7_!sS,|Q1}O4S7`O2S7aO2S7bO2fI!wY$[Q7!$?F&7Y!#3q'5@Q7Y!wQ%!s4%2!#nC&\f0Q7Z!wQ&>fAQ7Y!xS2^Q7a!sx'\!sx,RQ7\!sx,R!sx2]!sx+2Q7\!sx2_Q7`fUfT!x=,l!x=%mQ5!#>X$!#Vq3D!#@}+1Q!#Uj'6K!tP%!sP:2Q70O6Q!#@d3D!#9HB!#?>&7<Q!#>%&g03?3!#`^/Wf_f4f3O6!#<0E5m!uW%nQ5o!tq$!#TC3D!#<:+1Q!#St'6]!uW,!sP62Q7AO6Q!#;y3D!#;yJ7DQ!#:d&g03@g!#4&&!uR'5!#9{DQ5ne!#Jk&0Q6xQ6yQ1IQ6SQ6Tf2O1Q6U!u:+!#Nm0!#HB$~!#HB+g03B\!tQ'Xf`f5f4!tQ-!#Gf:!#LO&5oe!%u%-3DR!#jU3!#A[$!#jn9cQ5jO!#kq+5eQ5g!sx-f;Q5YeO4i2Q2_!xG%Qi2R2PS!s2$R!%~j$n211!#>o%1!#>x+212Ni2S4LC48!sT$!sZ%Q!sZET4LC16!sT$Ti2U4AUXC!s4$U!sbC!tp'V2NL!s2$V!t<EW3LC!#Bg$W!toKX2ML!s2$Xi2Y3CXT!s3$Yi2Z3CXB!s3$Zi2[3CXS!s3$[i2\3CXU!s3$\i2]3CXA!s3$]i2^3CX!#Qx$^!u;'212^i2_3s!%}x%_i2`2M!z;%`i2a5GUAR!#MY$ai2b3GOT!s3$bi2c3LC!#B,$ci2d2L!vW%di2e4NON!#N/$ei2f4auxv!s4$f!s+$3o").
Qed.
End CANSEC2.
