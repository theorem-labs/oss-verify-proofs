(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate AFreeRecSR to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/ASF_refill.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASecFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASecFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AProto. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ABytes. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AQConst. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AKitQ. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ADepot_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARepQ. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARepQP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ALayout. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AHeapP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARepKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARepFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AKit2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AsanW Require Import AFreeModel. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFreeModelR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFreeRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFreeGeo. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFreeRead. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARefill_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_apoison. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_aalloc_s. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_aalloc1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_afree_tail. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_afree_icpt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_aenqueueR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_afree_tailR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_afree_icptR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_afree_arep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_afree_arepR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASF_kit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASF_read. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASF_fast. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASF_refill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARecycleS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFreeStoreRec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFreeRec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFreeRecR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFreeRecFR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require F_afreeC_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require F_afree_icptRC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import FrameShA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import LiaTier0U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ImgShKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ImgShKeepFrameSA.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.StoreFast.lia3 ::= lia3_u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Local Ltac wf_split_hyps := repeat match goal with H : _ /\ _ |- _ => destruct H end.
Local Ltac wf_prune_atoms L := repeat match goal with H : ?P \/ ?Q |- ?G => match constr:(P \/ Q) with context [?f L] => lazymatch G with context [f L] => fail | _ => clear H end end end.
Local Ltac wf_prune_atoms_r L := repeat match goal with H : ?P \/ ?Q |- ?G => match constr:(P \/ Q) with context [?f L] => lazymatch f with al_res => fail | _ => lazymatch G with context [f L] => fail | _ => clear H end end end end.
Local Ltac wf_lia L := first [ solve [wf_prune_atoms L; lia] | solve [wf_prune_atoms_r L; lia] | lia ].

Local Lemma sclr_int : forall a n, sclr a n -> 0 <= a -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ a + n <= (addr! KLS) + k * 18446744073709551616 /\ (addr! LibA.Shadow.KHIGH) * k <= a.
Proof. intros a n H G1 G2. unfold sclr, KLS in H. destruct H; [exists 0 | exists 1]; lia. Qed.
Local Lemma iclr_int : forall a n, iclr a n -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ 4096 <= a /\ a + n <= (addr! AIMG_LO) + k * 18446744073709551616 /\ (addr! AIMG_HI) * k <= a.
Proof. intros a n H G2. unfold iclr, AIMG_LO, AIMG_HI in H. destruct H as [? [?|?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma ablk_int {rc : runConstT} : forall lo hi, ablk lo hi ->
  exists k, 0 <= k <= 1 /\ (addr! AIMG_HI) <= lo /\ (addr! LibA.Shadow.KHIGH) * k <= lo /\ hi <= (addr! KLS) + k * 18446744073709551616 /\ hi <= ATOP.
Proof. intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Ltac band_int H :=
  let k := fresh "k" H in let A := fresh "KA" H in let B := fresh "KB" H in let C := fresh "KC" H in let D := fresh "KD" H in
  let G1 := fresh "G" in let G2 := fresh "G" in
  lazymatch type of H with
  | sclr ?a ?n =>
      assert (G1 : 0 <= a) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia); assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (sclr_int a n H G1 G2) as (k & A & B & C); clear G1 G2
  | iclr ?a ?n =>
      assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (iclr_int a n H G2) as (k & A & B & C & D); clear G2
  | 4096 <= ?a /\ (?a + ?n <= _ \/ _ <= ?a) =>       
      assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (iclr_int a n H G2) as (k & A & B & C & D); clear G2
  | ablk ?lo ?hi => let E := fresh "KE" H in destruct (ablk_int lo hi H) as (k & A & B & E & C & D)
  end.

Section CANSEC1. Context {rc : runConstT}.
Local Lemma aobj_int : forall a n, aobj a n -> AddrAS.img_lo <= n ->
  (addr! AIMG_HI) <= a /\ a + n <= ATOP /\ exists k, 0 <= k <= 1 /\ a + n <= (addr! KLS) + k * 18446744073709551616 /\ (addr! LibA.Shadow.KHIGH) * k <= a.
Proof.
  intros a n H Hn. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in H. pose proof atop_range. destruct H as (H1 & H2 & H3 & H4 & H5).
  split; [lia|]. split; [lia|]. destruct H4; [exists 0 | exists 1]; lia.
Qed.
Local Lemma aobj4_int : forall a, aobj a 4096 ->
  4096 <= a /\ a + 4096 <= ATOP
  /\ (exists k, 0 <= k <= 1 /\ a + 4096 <= (addr! KLS) + k * 18446744073709551616 /\ (addr! LibA.Shadow.KHIGH) * k <= a)
  /\ (exists j, 0 <= j <= 1 /\ a + 4096 <= (addr! AIMG_LO) + j * 18446744073709551616 /\ (addr! AIMG_HI) * j <= a).
Proof.
  intros a H. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in H. pose proof atop_range. destruct H as (H1 & H2 & H3 & H4 & H5).
  split; [lia|]. split; [lia|]. split; [destruct H4; [exists 0 | exists 1]; lia | destruct H5 as [_ [H5|H5]]; [exists 0 | exists 1]; lia].
Qed.


Section S.
Variable DI : ADepotIface.
Variable AFK : alayout -> list ablock -> amem -> Prop.
Notation AHSm := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ASF_refill.AHSm DI AFK).
Hypothesis HL : ahole_laws (AHQ DI ASEC_of AFK).
Hypothesis HDM : adepot_mframe (AHQ DI ASEC_of AFK).
Variable CI : list (Z * Z).
Hypothesis CI_OK : Forall (fun iv => AddrAS.img_lo <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI
  /\ (snd iv <= AINSTANCE + 728 \/ AINSTANCE + 920 <= fst iv)
  /\ (snd iv <= AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE \/ AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE + (AddrAS.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16) <= fst iv)
  /\ (snd iv <= AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE \/ AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE + 4 <= fst iv)) CI.
Hypothesis CI_OK2 : Forall (fun iv => snd iv <= AINSTANCE \/ AINSTANCE + 728 <= fst iv) CI.
Hypothesis HFM : afake_mframe AFK.
Hypothesis RECY : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ARecycleS.rec_stmtA.
Hypothesis MID : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ASF_refill.mid_stmtS DI AFK CI.
Hypothesis REFILL : forall cs Q1, refill_stmt (AHSm cs Q1).

 
   
  Local Lemma afree_recy_refillS_fkr :
    forall (L : alayout),
    forall (RNG : footprint),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : bv 64),
    forall (F : bvmap 5 (bv 64)),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (st : astate),
    forall (LB : list ablock),
    forall (p : aptr),
    forall (A n lo : Z),
    forall (tr : list Z),
    forall (mb ms : Z),
    forall (K : forall (_ : astate) (_ : bool), AM astate),
    forall (KREC : forall (s : astate) (_ : @eq bool (enq_is_app s) false) (_ : Z.lt 1048576 (a_qloc_bytes (st_enq s (CSec mb ms n)))) (_ : Z.lt 268435456 (Z.add (a_qglob_bytes (st_enq s (CSec mb ms n))) (a_qloc_bytes (st_enq s (CSec mb ms n))))), @eq (AM astate) (K (apop K_BATCH_CLASS s) true) (@recycle astate (st_after (st_enq s (CSec mb ms n))) Q_MIN (fun st3 : astate => @aret astate st3))),
    forall (LIVE : @eq (option achunk) (@lookup aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_lookup N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk (CSec mb ms n))),
    forall (NQM : Z.le n 268435456),
    forall (EA : @eq bool (enq_is_app st) false),
    forall (CNT0 : @eq Z (c_count (get_cls st K_BATCH_CLASS)) 0),
    forall (QC0 : Z.lt 1048576 (Z.add (a_qloc_bytes st) (Z.add n 8192))),
    forall (REC0 : Z.lt 268435456 (Z.add (a_qglob_bytes st) (Z.add (a_qloc_bytes st) (Z.add n 8192)))),
    forall (ALO : @alayout_ok rc L),
    forall (ARNG : arng L RNG st),
    forall (X : aconc),
    forall (AR : @AREP rc (@AHQ rc DI (@ASEC_of rc) AFK) L st X m),
    forall (BL : @ablocks rc L st X LB),
    forall (HFK : ah_fake (@AHQ rc DI (@ASEC_of rc) AFK) L LB m),
    forall (HIN : @In ablock {| ab_kind := ABHeap p; ab_addr := A; ab_size := n |} LB),
    forall (MI : mem_inv asegs m),
    forall (ST : stk asegs m lo (@bv_unsigned 64 sp)),
    forall (BOT : Z.le (Z.add (@ATOP rc) 4096) lo),
    forall (LO : Z.le lo (Z.sub (@bv_unsigned 64 sp) 8192)),
    forall (TP : @eq (bv 64) tp (Z_to_bv 64 ATP)),
    forall (Ha0 : @eq (bv 64) a0 (Z_to_bv 64 A)),
    forall (AUNW : aunw m L RNG lo AFREE_PC sp s0 ra tr),
    forall (S0NE : not (@eq Z (@bv_unsigned 64 s0) (Z.add (@bv_unsigned 64 sp) 8))),
    forall (RA4 : Z.le 4096 (@bv_unsigned 64 ra)),
    forall (RANE : not (@eq Z (@bv_unsigned 64 ra) AFREE_PC)),
    forall (SP16 : @eq Z (Z.modulo (@bv_unsigned 64 sp) 16) 0),
    forall (RSTK : rng RNG lo (Z.sub (@bv_unsigned 64 sp) lo)),
    forall (LOR : Z.le lo (Z.sub (@bv_unsigned 64 sp) AFREE_REC_STACK)),
    forall (trt : list Z),
    forall (FUNW : afree_unw RNG lo m (al_top L) sp s0 ra trt),
    forall (TRU : @In (list Z) (@cons Z AFREE_PC trt) (al_U L)),
    let st1 : astate := set_live (@delete aptr (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st in
    forall (WF : @awf rc L st X),
    forall (RT : arep_rt L m),
    forall (INST : ainstance L st m),
    forall (T0 : rw_cells asegs m (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell))))),
    forall (T40 : rw_cells asegs m (Z.add (al_t L) 40) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (CACHES : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), acache_cells L st X m c),
    forall (CSTATS : junk_at m (Z.add (al_t L) 2768) 32),
    forall (sj : list (bv 64)),
    forall (STATS : u64arr asegs m (Z.add (al_t L) 2800) sj),
    forall (LSJ : @eq nat (@length (bv 64) sj) ASTATS_WORDS),
    forall (UNW : rw_cells asegs m (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (TFS : @ex Z (fun fs : Z => and (rw_cells asegs m (Z.add (al_t L) 72) (@cons cell (C8 (Z_to_bv 64 fs)) (@nil cell))) (or (@eq Z fs 0) (@eq Z fs (al_fake L))))),
    forall (TSH : wr_at asegs m (shad (@ATOP rc)) (shlen (Z.sub (al_top L) (@ATOP rc)))),
    forall (CLS : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), and (aregion_cells L st m c) (and (afreearray L st X m c) (and (aslots L st X m c) (aslot_shadow L st X m c)))),
    forall (Q : qconc),
    forall (AQ : AQUAR_at L st X Q m),
    forall (HS : @ASEC_of rc L st X m),
    forall (HD : @ADEPOT rc DI L m),
    forall (HRO : arelro m),
    forall (HRT2 : arep_rt2 m),
    forall (AVL : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), ashadow_avail L st m c),
    forall (RT3 : arep_rt3 m),
    forall (SBE : @eq Z (a_space_beg st) (al_space_beg L)),
    forall (PAE : @eq Z (a_ptr_array st) (al_ptr_array L)),
    forall (SAL : @eq Z (Z.modulo (al_space_beg L) K_ALIGN) 0),
    forall (SLO : Z.le Shadow.KHIGH (al_space_beg L)),
    forall (SHI : Z.le (Z.add (Z.add (al_space_beg L) K_SPACE_SIZE) K_SPACE_EXTRA) (@ATOP rc)),
    forall (PERC : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), and (and (Z.le 0 (c_allocated_user (get_cls st c))) (Z.le (c_allocated_user (get_cls st c)) (c_mapped_user (get_cls st c)))) (and (and (Z.le (c_mapped_user (get_cls st c)) K_FREEARR_OFF) (Z.le (Z.add (c_mapped_user (get_cls st c)) 64) UWIN)) (and (@eq Z (Z.modulo (c_allocated_user (get_cls st c)) (size_of_class c)) 0) (and (@eq Z (Z.modulo (c_mapped_user (get_cls st c)) K_USER_MAP) 0) (and (Z.le 0 (c_num_freed (get_cls st c))) (and (and (Z.le (Z.mul 4 (c_num_freed (get_cls st c))) (c_mapped_free_array (get_cls st c))) (Z.le (c_mapped_free_array (get_cls st c)) K_FREEARR_MAX)) (and (@eq Z (Z.modulo (c_mapped_free_array (get_cls st c)) K_FREEARR_MAP) 0) (and (@eq Z (Z.of_nat (@length Z (xc_free (x_cls X c)))) (c_num_freed (get_cls st c))) (and (@eq Z (Z.of_nat (@length Z (xc_cache (x_cls X c)))) (c_count (get_cls st c))) (and (and (Z.le 0 (c_count (get_cls st c))) (Z.le (c_count (get_cls st c)) (max_count st c))) (and (@List.NoDup Z (@app Z (xc_free (x_cls X c)) (@app Z (xc_cache (x_cls X c)) (busy_slots X c)))) (forall (k : Z) (_ : @In Z k (@app Z (xc_free (x_cls X c)) (@app Z (xc_cache (x_cls X c)) (busy_slots X c)))), and (Z.le 0 k) (Z.lt k (ndist st c)))))))))))))),
    forall (OUTC : forall (c : Z) (_ : not (and (Z.le 1 c) (Z.lt c K_NUM_CLASSES))), @eq aclass (get_cls st c) aclass0),
    forall (BUSY : forall (b : xbusy) (_ : @In xbusy b (x_busy X)), and (and (Z.le 1 (xb_class b)) (Z.lt (xb_class b) K_NUM_CLASSES)) match xb_st b with | BLive p => and (and (Z.le 1 (xb_n b)) (Z.le (xb_n b) (Z.sub (Z.pow 2 29) (Z.pow 2 16)))) (and (Z.le (Z.add (rounded_size (xb_n b)) (rz_size (xb_n b))) (size_of_class (xb_class b))) (and (and (Z.le 0 (xb_b1 b)) (Z.lt (xb_b1 b) 256)) (and (@eq Z (Z.land (xb_b1 b) 3) 1) (and (and (Z.le 0 (xb_ctx b)) (Z.lt (xb_ctx b) (Z.pow 2 31))) (@eq (option achunk) (@lookup aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_lookup N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk (CPrim (xb_class b) (xb_n b)))))))) | BQuar => and (and (Z.le 1 (xb_n b)) (Z.le (xb_n b) (Z.sub (Z.pow 2 29) (Z.pow 2 16)))) (and (Z.le (Z.add (rounded_size (xb_n b)) (rz_size (xb_n b))) (size_of_class (xb_class b))) (and (and (Z.le 0 (xb_b1 b)) (Z.lt (xb_b1 b) 256)) (and (@eq Z (Z.land (xb_b1 b) 3) 1) (and (Z.le 0 (xb_ctx b)) (Z.lt (xb_ctx b) (Z.pow 2 31)))))) | BBatch => @eq Z (xb_class b) K_BATCH_CLASS end),
    forall (LIVEB : forall (p : aptr) (c n : Z) (_ : @eq (option achunk) (@lookup aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_lookup N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk (CPrim c n))), @ex xbusy (fun b : xbusy => and (@In xbusy b (x_busy X)) (and (@eq bstate (xb_st b) (BLive p)) (and (@eq Z (xb_class b) c) (@eq Z (xb_n b) n))))),
    forall (FRESH : forall (p : N) (ch : achunk) (_ : @eq (option achunk) (@lookup N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_lookup N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk ch)), N.lt p (a_next st)),
    forall (UNIQ : forall (b1 b2 : xbusy) (_ : @In xbusy b1 (x_busy X)) (_ : @In xbusy b2 (x_busy X)) (_ : @eq bstate (xb_st b1) (xb_st b2)) (_ : @ex aptr (fun p : aptr => @eq bstate (xb_st b1) (BLive p))), @eq xbusy b1 b2),
    forall (CINIT : forall _ : not (@eq (list xbusy) (x_busy X) (@nil xbusy)), @eq bool (a_cinit st) true),
    forall (EAu : @eq Z A (Z.add mb SEC_UOFF)),
    forall (WFch : @sec_wf1 rc L (CSec mb ms n)),
    forall (MAL : @eq Z (Z.modulo mb 4096) 0),
    forall (MLO : @ablk rc mb (Z.add mb ms)),
    forall (MCE : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (MSE : @eq Z ms (sec_map_size n)),
    forall (NB : and (Z.lt 64512 n) (Z.le n (Z.sub (Z.pow 2 29) (Z.pow 2 16)))),
    forall (RZ : @eq Z (rz_size n) 2048),
    forall (MSAL : @eq Z (Z.modulo ms 4096) 0),
    forall (NMS : Z.le (Z.add (needed_size n) 4096) ms),
    forall (NS0 : Z.le 0 (needed_size n)),
    forall (SCL : sec_clear L mb ms),
    forall (NPR : @eq bool (is_primary n) false),
    forall (N6 : Z.le (Z.add n 6144) (Z.add (needed_size n) 4096)),
    forall (ML1 : Z.le AddrAS.img_hi mb),
    forall (ML2 : Z.le 0 mb),
    forall (ML3 : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (ML4 : Z.le (Z.add (Z.add mb ms) 8) (Z.pow 2 47)),
    forall (kM : Z),
    forall (KAM : and (Z.le 0 kM) (Z.le kM 1)),
    forall (KBM : Z.le AddrAS.img_hi mb),
    forall (KEM : Z.le (Z.mul 17594333495296 kM) mb),
    forall (KCM : Z.le (Z.add mb ms) (Z.add 2147446784 (Z.mul kM 18446744073709551616))),
    forall (KDM : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (SC_t : boxed (or (Z.le (Z.add mb ms) (al_t L)) (Z.le (Z.add (al_t L) 4096) mb))),
    forall (SC_c : boxed (or (Z.le (Z.add mb ms) (al_ctx L)) (Z.le (Z.add (al_ctx L) 65536) mb))),
    forall (SC_r : boxed (or (Z.le (Z.add mb ms) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) mb))),
    forall (SC_p : boxed (or (Z.le (Z.add mb ms) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) mb))),
    forall (SC_n : boxed (or (Z.le (Z.add mb ms) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) mb))),
    forall (SC_st : boxed (or (Z.le (Z.add mb ms) (al_store L)) (Z.le (Z.add (al_store L) 8388608) mb))),
    forall (SC_f : boxed (or (Z.le (Z.add mb ms) (al_fake L)) (Z.le (Z.add (al_fake L) 11571200) mb))),
    forall (SC_d : boxed (or (Z.le (Z.add mb ms) (al_dtls L)) (Z.le (Z.add (al_dtls L) 4096) mb))),
    forall (order : list achunk),
    forall (i : nat),
    forall (b1 cx : Z),
    forall (uw : bv 64),
    forall (PO : @Permutation achunk order (sec_chunks_of st)),
    forall (NTH : @eq (option achunk) (@nth_error achunk order i) (@Some achunk (CSec mb ms n))),
    forall (IL : lt i (@length achunk order)),
    forall (LENO : @eq Z (Z.of_nat (@length achunk order)) (a_nsec st)),
    forall (WF1o : @Forall achunk (@sec_wf1 rc L) order),
    forall (WDo : sec_disjoint order),
    forall (U64 : u64arr asegs m (al_ptr_array L) (@map achunk (bv 64) (fun ch : achunk => Z_to_bv 64 (sec_mb ch)) order)),
    forall (JK : junk_at m (Z.add (al_ptr_array L) (Z.mul 8 (a_nsec st))) (Z.mul 8 (Z.sub (a_nres st) (a_nsec st)))),
    forall (PER : forall (j : nat) (ch : achunk) (_ : @eq (option achunk) (@nth_error achunk order j) (@Some achunk ch)), @ex bool (fun lv : bool => and (iff (@eq bool lv true) (sec_live st ch)) (asec_chunk m ch (Z.of_nat j) lv))),
    forall (CH : asec_chunk m (CSec mb ms n) (Z.of_nat i) true),
    forall (H1 : rw_cells asegs m mb (@cons cell (C8 (Z_to_bv 64 mb)) (@cons cell (C8 (Z_to_bv 64 ms)) (@cons cell (C8 (Z_to_bv 64 (needed_size n))) (@cons cell (C8 (Z_to_bv 64 (Z.of_nat i))) (@nil cell)))))),
    let hm : Z := Z.add mb 6128 in
    forall (H5 : rw_cells asegs m hm (@cons cell (C1 (Z_to_bv 8 2)) (@cons cell (C1 (Z_to_bv 8 b1)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 cx)) (@nil cell))))))),
    forall (B1 : and (Z.le 0 b1) (Z.lt b1 256)),
    forall (B3 : @eq Z (Z.land b1 3) 1),
    forall (CX : and (Z.le 0 cx) (Z.lt cx (Z.pow 2 31))),
    forall (HUW : rw_cells asegs m (Z.add hm 16) (@cons cell (C8 uw) (@nil cell))),
    forall (UJ : junk_at m (Z.add hm 24) (Z.sub (Z.sub ms SEC_UOFF) 8)),
    forall (S1 : fill_at m (shad mb) 768 250),
    forall (S2 : rw_cells asegs m (shad (Z.add hm 16)) (@cons cell (CB (Z.to_nat (shlen (rup n 8))) (block_shadow_bytes n)) (@nil cell))),
    forall (S3 : fill_at m (Z.add (shad (Z.add hm 16)) (shlen (rup n 8))) (Z.sub (Z.sub (Z.div ms 8) 768) (shlen (rup n 8))) 250),
    forall (RIMG : rng RNG 65536 (Z.sub AddrAS.img_hi 65536)),
    forall (RT4 : rng RNG (al_t L) 4096),
    forall (RCTX : rng RNG (al_ctx L) 65536),
    forall (RNO : rng RNG (al_nodes L) 1048576),
    forall (RSTO : rng RNG (al_store L) 8388608),
    forall (RRI : rng RNG (Z.add (al_space_beg L) K_SPACE_SIZE) K_SPACE_EXTRA),
    forall (RFK : rng RNG (al_fake L) 11571200),
    forall (RSFK : rng RNG (shad (al_fake L)) (shlen 11571200)),
    forall (RDT : rng RNG (al_dtls L) 4096),
    forall (RCLS : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), and (rng RNG (aregion L c) (c_mapped_user (get_cls st c))) (and (rng RNG (shad (aregion L c)) (shlen (c_mapped_user (get_cls st c)))) (and (rng RNG (afreearr L c) (c_mapped_free_array (get_cls st c))) (rng RNG (shad (afreearr L c)) (shlen (c_mapped_free_array (get_cls st c))))))),
    forall (RPA : rng RNG (al_ptr_array L) (Z.mul 8 (a_nres st))),
    forall (RSECS : RSEC (sec_chunks_of st) RNG),
    forall (RPSH : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), rng RNG (Z.sub (shad (aregion L c)) 4096) (Z.add (shlen UWIN) 4096)),
    forall (TL1 : sclr (al_t L) 4096),
    forall (TL2 : Z.le (Z.add (al_t L) 4096) (@ATOP rc)),
    forall (TL3 : @eq Z (Z.modulo (al_t L) 4096) 0),
    forall (TL4 : iclr (al_t L) 4096),
    forall (TL1u : or (Z.le (Z.add (al_t L) 4096) 2147446784) (Z.le 17594333495296 (al_t L))),
    forall (TL4u : and (Z.le 4096 (al_t L)) (or (Z.le (Z.add (al_t L) 4096) 65536) (Z.le AddrAS.img_hi (al_t L)))),
    forall (CL1 : sclr (al_ctx L) 65536),
    forall (CL2 : Z.le (Z.add (al_ctx L) 65536) (@ATOP rc)),
    forall (CL3 : Z.le AddrAS.img_hi (al_ctx L)),
    forall (CL4 : Z.lt 0 (al_ctx L)),
    forall (CL5 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_t L)) (Z.le (Z.add (al_t L) 4096) (al_ctx L)))),
    forall (DL1 : sclr (al_nodes L) 1048576),
    forall (DL2 : Z.le (Z.add (al_nodes L) 1048576) (@ATOP rc)),
    forall (DL3 : Z.le AddrAS.img_hi (al_nodes L)),
    forall (DL4 : sclr (al_store L) 8388608),
    forall (DL5 : Z.le (Z.add (al_store L) 8388608) (@ATOP rc)),
    forall (DL6 : Z.le AddrAS.img_hi (al_store L)),
    forall (DL7 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_t L)))),
    forall (DL8 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_t L)))),
    forall (DL9 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_ctx L)))),
    forall (DL10 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_ctx L)))),
    forall (STK1 : @eq Z (Z.add (al_bot L) 8388608) (al_top L)),
    forall (STK2 : Z.le (al_top L) (Z.pow 2 47)),
    forall (STK3 : and (Z.le (Z.sub (@ATOP rc) 160) (al_bot L)) (Z.le (al_bot L) (Z.add (@ATOP rc) 3936))),
    forall (SP1 : Z.le 17594333495296 (al_space_beg L)),
    forall (SP2 : Z.le (Z.add (Z.add (al_space_beg L) K_SPACE_SIZE) K_SPACE_EXTRA) (@ATOP rc)),
    forall (SP3 : @eq Z (Z.modulo (al_space_beg L) K_ALIGN) 0),
    forall (SP4 : and (Z.le 0 (al_space_beg L)) (Z.lt (al_space_beg L) (Z.pow 2 47))),
    forall (RSP : and (Z.le (Z.add (al_res L) 4096) (al_space_beg L)) (Z.le (al_space_beg L) (Z.add (al_res L) 65536))),
    forall (RES : and (@eq Z (Z.modulo (al_res L) 4096) 0) (and (Z.le 4096 (al_res L)) (and (Z.le (Z.add (al_res L) 137439023104) (@ATOP rc)) (and (or (Z.le (Z.add (al_res L) 137439023104) 2147446784) (Z.le 17594333495296 (al_res L))) (and (Z.le 4096 (al_res L)) (or (Z.le (Z.add (al_res L) 137439023104) 65536) (Z.le AddrAS.img_hi (al_res L)))))))),
    forall (RHI : Z.le 17594333495296 (al_res L)),
    forall (SP47 : Z.lt (@bv_unsigned 64 sp) (Z.pow 2 47)),
    forall (RUP : and (Z.le n (rup n 8)) (Z.le (rup n 8) (Z.add n 7))),
    forall (RUP8 : @eq Z (Z.modulo (rup n 8) 8) 0),
    forall (RUPS : @eq Z (shlen (rup n 8)) (Z.div (rup n 8) 8)),
    forall (SHE : @eq Z (shad (Z.add hm 16)) (Z.add (shad mb) 768)),
    forall (SHL : Z.le (shlen (rup n 8)) (Z.sub (Z.div ms 8) 768)),
    forall (SHP : Z.lt 0 (shlen (rup n 8))),
    forall (UBS : Z.le (Z.add (Z.add hm 16) (rup n 8)) (Z.add mb ms)),
    forall (SHLO : Z.le 2148429312 (shad mb)),
    forall (SHHI : Z.le (Z.add (shad mb) (Z.div ms 8)) 17594332446720),
    forall (MAL8 : @eq Z (Z.modulo mb 8) 0),
    forall (HM0' : @ablk rc hm (Z.add hm 24)),
    forall (HMSEPg : forall (s : astate) (Xs : aconc) (_ : @awf rc L s Xs) (kk : Z) (_ : and (Z.le 0 kk) (Z.lt kk (ndist s K_BATCH_CLASS))), or (Z.le (Z.add hm 24) (abatch_addr L kk)) (Z.le (Z.add (abatch_addr L kk) 8192) hm)),
    forall (HMSEP : forall (kk : Z) (_ : and (Z.le 0 kk) (Z.lt kk (ndist st K_BATCH_CLASS))), or (Z.le (Z.add hm 24) (abatch_addr L kk)) (Z.le (Z.add (abatch_addr L kk) 8192) hm)),
    forall (IN : @In achunk (CSec mb ms n) (sec_chunks_of st)),
    forall (RMB : rng RNG mb ms),
    forall (RSH : rng RNG (shad mb) (Z.div ms 8)),
    forall (GPG : rw_cells asegs m GOT_PGSZ (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer14PageSizeCachedE)) (@nil cell))),
    forall (GF : rw_cells asegs m (Z.add GOT_CFLAGS 8) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE)) (@nil cell))),
    forall (GOT80 : rw_cells asegs m (Z.add AddrAS.sec_got_lo 128) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN14__interception11real_memsetE)) (@nil cell))),
    forall (RIC : rw_cells asegs m AddrAS.a___asan_memcpy_1 (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan21replace_intrin_cachedE)) (@nil cell))),
    forall (LS1 : rw_cells asegs m AddrAS.a__ZN6__lsan18EnableInThisThreadEv_1 (@cons cell (C8 (Z_to_bv 64 16)) (@nil cell))),
    forall (REAL : rw_cells asegs m AddrAS.d__ZN14__interception11real_memcpyE (@cons cell (C8 (Z_to_bv 64 AddrAS.f_memcpy)) (@cons cell (C8 (Z_to_bv 64 AddrAS.f_memset)) (@nil cell)))),
    forall (IMAX4 : rw_cells asegs m (Z.add AddrAS.d__ZN6__asanL8instanceE 3616) (@cons cell (C8 (Z_to_bv 64 (Z.pow 2 40))) (@cons cell (C2 (Z_to_bv 64 16)) (@cons cell (C2 (Z_to_bv 64 2048)) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell)))))),
    forall (FLG5 : rw_cells asegs m AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE (@cons cell (C4 (Z_to_bv 64 4294967295)) (@cons cell (C4 (Z_to_bv 64 256)) (@cons cell (C4 (Z_to_bv 64 1024)) (@cons cell (C4 (Z_to_bv 64 16)) (@cons cell (C4 (Z_to_bv 64 2048)) (@nil cell))))))),
    forall (FLG : rw_cells asegs m (Z.add AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE 44) (@cons cell (C4 (Z_to_bv 64 4096)) (@cons cell (C4 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 190)) (@nil cell))))),
    forall (HPP : rw_cells asegs m (Z.add AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE 85) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (SHB : rw_cells asegs m AddrAS.d___asan_shadow_memory_dynamic_address (@cons cell (C8 (Z_to_bv 64 Shadow.KLOW)) (@nil cell))),
    forall (CANP : rw_cells asegs m AddrAS.d__ZN6__asanL17can_poison_memoryE (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (TI : rw_cells asegs m AddrAS.d__ZN6__asanL14tsd_key_initedE (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (TK : rw_cells asegs m AddrAS.d__ZN6__asanL7tsd_keyE (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (INI2 : rw_cells asegs m AddrAS.d__ZN6__asanL11asan_initedE (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell)))),
    forall (LAY : rw_cells asegs m AddrAS.d__ZN6__asan11kHighMemEndE (@cons cell (C8 (Z_to_bv 64 (Z.sub Shadow.KEND 1))) (@cons cell (C8 (Z_to_bv 64 0)) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell))))),
    forall (MCS : rw_cells asegs m AddrAS.d__ZN6__asanL19malloc_context_sizeE (@cons cell (C4 (Z_to_bv 64 30)) (@nil cell))),
    forall (OOM3 : rw_cells asegs m AddrAS.d__ZN11__sanitizerL23allocator_out_of_memoryE (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))))),
    forall (PGC : rw_cells asegs m AddrAS.d__ZN11__sanitizer14PageSizeCachedE (@cons cell (C8 (Z_to_bv 64 4096)) (@nil cell))),
    forall (HK2 : rw_cells asegs m AddrAS.d__ZN11__sanitizerL7MFHooksE (@cons cell (C8 (Z_to_bv 64 0)) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell)))),
    forall (CF8 : rw_cells asegs m (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 32) (@cons cell (C8 (Z_to_bv 64 128849084416)) (@nil cell))),
    forall (CF34 : rw_cells asegs m (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 34) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (CSMT : rw_cells asegs m (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 120) (@cons cell (C8 (Z_to_bv 64 18446744073709551615)) (@nil cell))),
    forall (T88 : rw_cells asegs m ATP88 (@cons cell (C8 (Z_to_bv 64 ATSD)) (@nil cell))),
    forall (TSD : rw_cells asegs m ATSD (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@nil cell))),
    forall (LS2 : rw_cells asegs m (Z.add ATP 16) (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (CT8 : rw_cells asegs m (Z.add (al_ctx L) 8) (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (CT : rw_cells asegs m (Z.add (al_ctx L) 152) (@cons cell (C8 (Z_to_bv 64 (al_t L))) (@nil cell))),
    forall (INI1 : rw_cells asegs m AddrAS.d__ZN6__asanL11asan_initedE (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (RSS0 : rw_cells asegs m (Z.add AddrAS.d__ZN11__sanitizerL23allocator_out_of_memoryE 2) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (IMAX3 : rw_cells asegs m (Z.add AddrAS.d__ZN6__asanL8instanceE 3616) (@cons cell (C8 (Z_to_bv 64 (Z.pow 2 40))) (@cons cell (C2 (Z_to_bv 64 16)) (@cons cell (C2 (Z_to_bv 64 2048)) (@nil cell))))),
    forall (HK1 : rw_cells asegs m AddrAS.d__ZN11__sanitizerL7MFHooksE (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell))),
    forall (HKF : rw_cells asegs m (Z.add AddrAS.d__ZN11__sanitizerL7MFHooksE 8) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell))),
    forall (GOT6 : rw_cells asegs m GOT_CFLAGS (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer21common_flags_dont_useE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d___asan_shadow_memory_dynamic_address)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan10kMidMemBegE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan10kMidMemEndE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan11kHighMemEndE)) (@nil cell)))))))),
    forall (tail : list (bv 64)),
    forall (CR : rw_cells asegs m (Z.add (al_t L) 2128) (@cons cell (C4 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 (max_count st K_BATCH_CLASS))) (@cons cell (C8 (Z_to_bv 64 (if a_cinit st then size_of_class K_BATCH_CLASS else 0))) (@nil cell))))),
    forall (CHc : u32arr asegs m (Z.add (acache_addr L K_BATCH_CLASS) 16) (@app (bv 64) (@map Z (bv 64) (fun k : Z => Z_to_bv 64 (acompact K_BATCH_CLASS k)) (xc_cache (x_cls X K_BATCH_CLASS))) tail)),
    forall (LCH : @eq nat (Init.Nat.add (@length Z (xc_cache (x_cls X K_BATCH_CLASS))) (@length (bv 64) tail)) 16%nat),
    forall (QK : rw_cells asegs m AQ_MAX (@cons cell (C8 (Z_to_bv 64 268435456)) (@cons cell (C8 (Z_to_bv 64 Q_MIN)) (@cons cell (C8 (Z_to_bv 64 1048576)) (@nil cell))))),
    forall (MX : rw_cells asegs m AQ_MUTEX (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    let lst : Z := qlast L (q_loc Q) in
    forall (QC : rw_cells asegs m (aq_tcache L) (@cons cell (C8 (Z_to_bv 64 (Z.of_nat (@length abatch (a_qloc st))))) (@cons cell (C8 (Z_to_bv 64 (qfirst L (q_loc Q)))) (@cons cell (C8 (Z_to_bv 64 lst)) (@cons cell (C8 (Z_to_bv 64 (a_qloc_bytes st))) (@nil cell)))))),
    forall (ABL : abatches L m (a_qloc st) (q_loc Q)),
    forall (GCQ : rw_cells asegs m AQ_GCACHE (@cons cell (C8 (Z_to_bv 64 (Z.of_nat (@length abatch (a_qglob st))))) (@cons cell (C8 (Z_to_bv 64 (qfirst L (q_glob Q)))) (@cons cell (C8 (Z_to_bv 64 (qlast L (q_glob Q)))) (@cons cell (C8 (Z_to_bv 64 (a_qglob_bytes st))) (@nil cell)))))),
    forall (ABG : abatches L m (a_qglob st) (q_glob Q)),
    forall (FL : rw_cells asegs m AIA_FLAG (@cons cell (C1 (Z_to_bv 8 (if q_ia Q then 1 else 0))) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (IAS : stk asegs m AIA_BASE (Z.add AIA_BASE AIA_SIZE)),
    forall (IAM : forall (_ : @eq bool (q_ia Q) true) (j : Z) (_ : and (Z.le 0 j) (Z.lt j (Z.div AIA_MAP1_LEN 8))), bytes_at asegs m (Z.add AIA_MAP1 (Z.mul 8 j)) (le8 (Z_to_bv 64 0))),
    forall (CP : qcoupled L st X Q),
    forall (NB1 : @eq Z (a_qloc_bytes st) (batches_bytes (a_qloc st))),
    forall (NB2 : @eq Z (a_qglob_bytes st) (batches_bytes (a_qglob st))),
    forall (NF : @Forall abatch (fun b : abatch => Z.le Q_BATCH_BYTES (b_size b)) (@app abatch (a_qloc st) (a_qglob st))),
    forall (NC : Z.le (a_qloc_bytes st) 1048576),
    forall (NM : Z.le (a_qglob_bytes st) 268435456),
    forall (LLB : Z.le (Z.mul Q_BATCH_BYTES (Z.of_nat (@length abatch (a_qloc st)))) (a_qloc_bytes st)),
    let full : bool := match a_qloc st with | @nil _ => false | @cons _ _ _ => true end in
    let bsz : Z := b_size (@last abatch (a_qloc st) dummy_batch) in
    let hs : list (bv 64) := @map Z (bv 64) (Z_to_bv 64) (qhdrs L (b_chunks (@last abatch (a_qloc st) dummy_batch)) (qb_ks (@last qbatchc (q_loc Q) dummy_qb))) in
    forall (FULL : if full then and (Z.lt 0 (Z.of_nat (@length abatch (a_qloc st)))) (and (rw_cells asegs m lst (@cons cell (C8 (Z_to_bv 64 0)) (@cons cell (C8 (Z_to_bv 64 bsz)) (@cons cell (C8 (Z_to_bv 64 1021)) (@nil cell))))) (and (Z.le 17594333495296 lst) (and (Z.le (Z.add lst 8192) (@ATOP rc)) (and (u64arr asegs m (Z.add lst 24) hs) (and (@eq nat (@length (bv 64) hs) 1021%nat) (and (rng RNG lst 8192) (and (Z.le 0 bsz) (Z.lt bsz (Z.pow 2 64))))))))) else and (@eq Z (Z.of_nat (@length abatch (a_qloc st))) 0) (@eq Z lst 0)),
    forall (DTL : boxed (or (Z.le (Z.add (al_t L) 4096) lst) (or (Z.le (Z.add lst 8192) (al_t L)) (@eq Z lst 0)))),
    forall (DHL : boxed (or (Z.le (Z.add hm 24) lst) (Z.le (Z.add lst 8192) hm))),
    forall (DNL : boxed (or (Z.le (Z.add (al_nodes L) 1048576) lst) (Z.le (Z.add lst 8192) (al_nodes L)))),
    forall (DSL : boxed (or (Z.le (Z.add (al_store L) 8388608) lst) (Z.le (Z.add lst 8192) (al_store L)))),
    forall (LST64 : and (Z.le 0 lst) (Z.lt lst (Z.pow 2 64))),
    forall (FULL' : if full then and (Z.lt 0 (Z.of_nat (@length abatch (a_qloc st)))) (and (rw_cells asegs m lst (@cons cell (C8 (Z_to_bv 64 0)) (@cons cell (C8 (Z_to_bv 64 bsz)) (@cons cell (C8 (Z_to_bv 64 1021)) (@nil cell))))) (and (Z.le 17594333495296 lst) (and (Z.le (Z.add lst 8192) (@ATOP rc)) (and (u64arr asegs m (Z.add lst 24) hs) (and (@eq nat (@length (bv 64) hs) 1021%nat) (rng RNG lst 8192)))))) else and (@eq Z (Z.of_nat (@length abatch (a_qloc st))) 0) (@eq Z lst 0)),
    forall (AB64 : forall (q : qbatchc) (_ : @In qbatchc q (@app qbatchc (q_loc Q) (q_glob Q))), and (Z.le 0 (abatch_addr L (qb_slot q))) (Z.lt (abatch_addr L (qb_slot q)) (Z.pow 2 64))),
    forall (LF64 : and (Z.le 0 (qfirst L (q_loc Q))) (Z.lt (qfirst L (q_loc Q)) (Z.pow 2 64))),
    forall (CEIL : Z.le (@ATOP rc) lo),
    forall (id : Z),
    forall (t0a t1a t2a a4a a5a a6a a7a t3a t4a t5a t6a : bv 64),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (sj1 tb1 : list (bv 64)),
    forall (junk2 j0 : list (bv 8)),
    forall (WMf : wmono asegs m m1),
    forall (MIf : mem_inv asegs m1),
    forall (STf : stk asegs m1 lo (Z.add (@bv_unsigned 64 sp) (-2272))),
    forall (IDR : and (Z.lt 0 id) (Z.lt id (Z.pow 2 31))),
    forall (m' : forall _ : bv 64, option (bv 8)),
    forall (HD1 : rw_cells asegs m' hm (@cons cell (C1 (Z_to_bv 8 3)) (@cons cell (C1 (Z_to_bv 8 b1)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 cx)) (@nil cell))))))),
    forall (FC1 : rw_cells asegs m' (Z.add hm 16) (@cons cell (C8 (Z_to_bv 64 id)) (@nil cell))),
    forall (SH1 : rw_cells asegs m' (shad (Z.add hm 16)) (@cons cell (CB (Z.to_nat (shlen (rup n 8))) (@repeat (bv 8) (Z_to_bv 8 253) (Z.to_nat (shlen (rup n 8))))) (@nil cell))),
    forall (FL1 : rw_cells asegs m' AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (SS1 : rw_cells asegs m' (Z.add (@bv_unsigned 64 sp) (-2128)) (@cons cell (C8 (Z_to_bv 64 (Z.add (Z.add (@bv_unsigned 64 sp) (-2128)) 16))) (@cons cell (C4 (Z_to_bv 64 (Z.add 1 (Z.of_nat (@length Z trt))))) (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))))),
    forall (TB1 : u64arr asegs m' (Z.add (Z.add (@bv_unsigned 64 sp) (-2128)) 16) tb1),
    forall (LTB1 : @eq nat (@length (bv 64) tb1) 255%nat),
    forall (FRS1 : rw_cells asegs m' (Z.add (@bv_unsigned 64 sp) (-72)) (@cons cell (C8 sp) (@cons cell (CB 8 junk2) (@cons cell (C8 s5) (@cons cell (C8 s4) (@cons cell (C8 s3) (@cons cell (C8 s2) (@cons cell (C8 s1) (@cons cell (C8 s0) (@cons cell (C8 ra) (@nil cell))))))))))),
    forall (FRP1 : rw_cells asegs m' (Z.add (@bv_unsigned 64 sp) (-2208)) (@cons cell (C8 (Z_to_bv 64 (Z.add (al_t L) 208))) (@cons cell (C8 (Z_to_bv 64 (Z.add (@bv_unsigned 64 sp) (-2128)))) (@cons cell (C8 s6) (@cons cell (C8 (Z_to_bv 64 (Z.add (@bv_unsigned 64 sp) (-81)))) (@cons cell (C8 (Z_to_bv 64 (Z.add (@bv_unsigned 64 sp) (-2128)))) (@cons cell (C8 (Z_to_bv 64 1)) (@cons cell (C8 (Z_to_bv 64 (Z.add AddrAS.f___interceptor_free 312))) (@cons cell (C8 (Z_to_bv 64 (Z.add hm 16))) (@cons cell (C8 sp) (@cons cell (C8 (Z_to_bv 64 (Z.add AddrAS.f___interceptor_free 424))) (@nil cell)))))))))))),
    forall (FRE1 : rw_cells asegs m' (Z.add (@bv_unsigned 64 sp) (-2272)) (@cons cell (CB 8 j0) (@cons cell (C8 (Z_to_bv 64 hm)) (@cons cell (C8 (Z_to_bv 64 (Z.add (al_t L) 208))) (@cons cell (C8 (Z_to_bv 64 (Z.add (@bv_unsigned 64 sp) (-2128)))) (@cons cell (C8 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 (Z.add (al_t L) 80))) (@cons cell (C8 (Z_to_bv 64 (Z.add AddrAS.d__ZN6__asanL8instanceE 728))) (@cons cell (C8 (Z_to_bv 64 (Z.add AddrAS.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m 420))) (@nil cell)))))))))),
    forall (LBS1 : if full then and (rw_cells asegs m1 lst (@cons cell (C8 (Z_to_bv 64 0)) (@cons cell (C8 (Z_to_bv 64 bsz)) (@cons cell (C8 (Z_to_bv 64 1021)) (@nil cell))))) (u64arr asegs m1 (Z.add lst 24) hs) else True),
    forall (DEP1 : @ADEPOT rc DI L m1),
    let Q1 : qconc := {| q_loc := q_loc Q; q_glob := q_glob Q; q_ia := true; q_pend := q_pend Q |} in
    forall (ARm : @AREP rc (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ASF_refill.AHSm rc DI AFK (sec_chunks_of st) Q1) L (set_live (@delete aptr (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) X m1),
    forall (BLm : @ablocks rc L (set_live (@delete aptr (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) X (lb_remove p LB)),
    forall (HPm : @aheap_pres rc CI (lb_remove p LB) (@bv_unsigned 64 sp) m m1),
    forall (FKm : AFK L (lb_remove p LB) m1),
    forall (PD1 : @Permutation achunk (@cons achunk (CSec mb ms n) (sec_chunks_of st1)) (sec_chunks_of st)),
    forall (st_r : astate),
    forall (X' : aconc),
    forall (RNG' : footprint),
    forall (FPLE : fp_le RNG RNG'),
    forall (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : bv 64),
    forall (MUr : munch (@cons (prod Z Z) (@pair Z Z (Z.sub (Z.add (@bv_unsigned 64 sp) (-2272)) 1536) (Z.add (@bv_unsigned 64 sp) (-2272))) (@cons (prod Z Z) (@pair Z Z (Z.add (al_t L) 208) (Z.add (al_t L) 3168)) (@cons (prod Z Z) (@pair Z Z AINSTANCE (Z.add AINSTANCE 728)) (@cons (prod Z Z) (@pair Z Z (aregion_info L K_BATCH_CLASS) (Z.add (aregion_info L K_BATCH_CLASS) 128)) (@cons (prod Z Z) (@pair Z Z (Z.add (aregion L K_BATCH_CLASS) (c_mapped_user (get_cls st K_BATCH_CLASS))) (Z.add (aregion L K_BATCH_CLASS) K_REGION)) (@cons (prod Z Z) (@pair Z Z (shad (Z.add (aregion L K_BATCH_CLASS) (c_mapped_user (get_cls st K_BATCH_CLASS)))) (Z.add (shad (aregion L K_BATCH_CLASS)) (shlen K_REGION))) (@nil (prod Z Z)))))))) m1 m'),
    forall (WMr : wmono asegs m1 m'),
    forall (MIr : mem_inv asegs m'),
    forall (STr : stk asegs m' lo (Z.add (@bv_unsigned 64 sp) (-2272))),
    forall (ARr : @AREP rc (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ASF_refill.AHSm rc DI AFK (sec_chunks_of st) Q1) L st_r X' m'),
    forall (ARNGr : arng L RNG' st_r),
    forall (CINr : @eq bool (a_cinit st_r) true),
    forall (CNTr : @eq Z (c_count (get_cls st_r K_BATCH_CLASS)) (Z.div (max_count st_r K_BATCH_CLASS) 2)),
    forall (MAXr : Z.lt 0 (Z.div (max_count st_r K_BATCH_CLASS) 2)),
    forall (XBr : @eq (list xbusy) (x_busy X') (x_busy X)),
    forall (XCr : forall (c' : Z) (_ : not (@eq Z c' K_BATCH_CLASS)), @eq xclass (x_cls X' c') (x_cls X c')),
    forall (LIVEr : @eq (@gmap N numbers.N.eq_dec N_countable achunk) (a_live st_r) (a_live st1)),
    forall (NEXTr : @eq N (a_next st_r) (a_next st1)),
    forall (QLr : @eq (list abatch) (a_qloc st_r) (a_qloc st1)),
    forall (QBr : @eq Z (a_qloc_bytes st_r) (a_qloc_bytes st1)),
    forall (QGr : @eq (list abatch) (a_qglob st_r) (a_qglob st1)),
    forall (QGBr : @eq Z (a_qglob_bytes st_r) (a_qglob_bytes st1)),
    forall (NSECr : @eq Z (a_nsec st_r) (a_nsec st1)),
    forall (NRESr : @eq Z (a_nres st_r) (a_nres st1)),
    forall (GCr : forall (c' : Z) (_ : not (@eq Z c' K_BATCH_CLASS)), @eq aclass (get_cls st_r c') (get_cls st1 c')),
    forall (EAr : @eq bool (enq_is_app st_r) false),
    forall (NG1 : @eq (list abatch) (a_qglob (enq_new st_r (CSec mb ms n))) (a_qglob st_r)),
    forall (NG2 : @eq Z (a_qglob_bytes (enq_new st_r (CSec mb ms n))) (a_qglob_bytes st_r)),
    forall (NL1 : @eq (list abatch) (a_qloc (enq_new st_r (CSec mb ms n))) (@app abatch (a_qloc st_r) (@cons abatch {| b_count := 1; b_size := Z.add n Q_BATCH_BYTES; b_chunks := @cons achunk (CSec mb ms n) (@nil achunk) |} (@nil abatch)))),
    forall (NL2 : @eq Z (a_qloc_bytes (enq_new st_r (CSec mb ms n))) (Z.add (Z.add (a_qloc_bytes st_r) n) Q_BATCH_BYTES)),
    forall (ENr : @eq astate (st_enq st_r (CSec mb ms n)) (enq_new st_r (CSec mb ms n))),
    forall (QCX : Z.lt Q_CACHE (a_qloc_bytes (st_enq st_r (CSec mb ms n)))),
    forall (RCX : Z.lt Q_MAX (Z.add (a_qglob_bytes (st_enq st_r (CSec mb ms n))) (a_qloc_bytes (st_enq st_r (CSec mb ms n))))),
    forall (D_t_res : or (Z.le (Z.add (al_t L) 4096) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_t L))),
    forall (A24a : and (Z.le 0 (c_allocated_user (get_cls st K_BATCH_CLASS))) (Z.le (c_allocated_user (get_cls st K_BATCH_CLASS)) (c_mapped_user (get_cls st K_BATCH_CLASS)))),
    forall (A24b : and (Z.le (c_mapped_user (get_cls st K_BATCH_CLASS)) K_FREEARR_OFF) (Z.le (Z.add (c_mapped_user (get_cls st K_BATCH_CLASS)) 64) UWIN)),
    forall (ERI : @eq Z (aregion_info L K_BATCH_CLASS) (Z.add (Z.add (al_space_beg L) 137438953472) 3072)),
    forall (ER24 : @eq Z (aregion L K_BATCH_CLASS) (Z.add (al_space_beg L) (Z.mul 24 4294967296))),
    forall (W6LO : Z.le 2199023255552 (shad (Z.add (aregion L K_BATCH_CLASS) (c_mapped_user (get_cls st K_BATCH_CLASS))))),
    forall (W6HI : Z.le (Z.add (shad (aregion L K_BATCH_CLASS)) (shlen K_REGION)) 17594333495296),
    forall (SLW5 : or (Z.le (Z.add mb ms) (Z.add (aregion L K_BATCH_CLASS) (c_mapped_user (get_cls st K_BATCH_CLASS)))) (Z.le (Z.add (aregion L K_BATCH_CLASS) K_REGION) mb)),
    forall (SLW6 : or (Z.le (Z.add (shad (Z.add hm 16)) (shlen (rup n 8))) (shad (Z.add (aregion L K_BATCH_CLASS) (c_mapped_user (get_cls st K_BATCH_CLASS))))) (Z.le (Z.add (shad (aregion L K_BATCH_CLASS)) (shlen K_REGION)) (shad (Z.add hm 16)))),
    forall (SPR : and (Z.le 0 (@bv_unsigned 64 sp)) (Z.lt (@bv_unsigned 64 sp) (Z.pow 2 64))),
    forall (KHI : forall (Ad sz : Z) (_ : Z.le (Z.add (@bv_unsigned 64 sp) (-2272)) Ad) (_ : Z.le 0 sz), disjoint_from (@cons (prod Z Z) (@pair Z Z (Z.sub (Z.add (@bv_unsigned 64 sp) (-2272)) 1536) (Z.add (@bv_unsigned 64 sp) (-2272))) (@cons (prod Z Z) (@pair Z Z (Z.add (al_t L) 208) (Z.add (al_t L) 3168)) (@cons (prod Z Z) (@pair Z Z AINSTANCE (Z.add AINSTANCE 728)) (@cons (prod Z Z) (@pair Z Z (aregion_info L K_BATCH_CLASS) (Z.add (aregion_info L K_BATCH_CLASS) 128)) (@cons (prod Z Z) (@pair Z Z (Z.add (aregion L K_BATCH_CLASS) (c_mapped_user (get_cls st K_BATCH_CLASS))) (Z.add (aregion L K_BATCH_CLASS) K_REGION)) (@cons (prod Z Z) (@pair Z Z (shad (Z.add (aregion L K_BATCH_CLASS) (c_mapped_user (get_cls st K_BATCH_CLASS)))) (Z.add (shad (aregion L K_BATCH_CLASS)) (shlen K_REGION))) (@nil (prod Z Z)))))))) Ad sz),
    forall (KIM : forall (Ad sz : Z) (_ : Z.le AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE Ad) (_ : Z.le (Z.add Ad sz) AddrAS.d__ZN11__sanitizer17sealed_init_frameE) (_ : Z.le 0 sz), disjoint_from (@cons (prod Z Z) (@pair Z Z (Z.sub (Z.add (@bv_unsigned 64 sp) (-2272)) 1536) (Z.add (@bv_unsigned 64 sp) (-2272))) (@cons (prod Z Z) (@pair Z Z (Z.add (al_t L) 208) (Z.add (al_t L) 3168)) (@cons (prod Z Z) (@pair Z Z AINSTANCE (Z.add AINSTANCE 728)) (@cons (prod Z Z) (@pair Z Z (aregion_info L K_BATCH_CLASS) (Z.add (aregion_info L K_BATCH_CLASS) 128)) (@cons (prod Z Z) (@pair Z Z (Z.add (aregion L K_BATCH_CLASS) (c_mapped_user (get_cls st K_BATCH_CLASS))) (Z.add (aregion L K_BATCH_CLASS) K_REGION)) (@cons (prod Z Z) (@pair Z Z (shad (Z.add (aregion L K_BATCH_CLASS) (c_mapped_user (get_cls st K_BATCH_CLASS)))) (Z.add (shad (aregion L K_BATCH_CLASS)) (shlen K_REGION))) (@nil (prod Z Z)))))))) Ad sz),
    forall (KCH : forall (Ad sz : Z) (_ : Z.le mb Ad) (_ : Z.le (Z.add Ad sz) (Z.add mb ms)) (_ : Z.le 0 sz), disjoint_from (@cons (prod Z Z) (@pair Z Z (Z.sub (Z.add (@bv_unsigned 64 sp) (-2272)) 1536) (Z.add (@bv_unsigned 64 sp) (-2272))) (@cons (prod Z Z) (@pair Z Z (Z.add (al_t L) 208) (Z.add (al_t L) 3168)) (@cons (prod Z Z) (@pair Z Z AINSTANCE (Z.add AINSTANCE 728)) (@cons (prod Z Z) (@pair Z Z (aregion_info L K_BATCH_CLASS) (Z.add (aregion_info L K_BATCH_CLASS) 128)) (@cons (prod Z Z) (@pair Z Z (Z.add (aregion L K_BATCH_CLASS) (c_mapped_user (get_cls st K_BATCH_CLASS))) (Z.add (aregion L K_BATCH_CLASS) K_REGION)) (@cons (prod Z Z) (@pair Z Z (shad (Z.add (aregion L K_BATCH_CLASS) (c_mapped_user (get_cls st K_BATCH_CLASS)))) (Z.add (shad (aregion L K_BATCH_CLASS)) (shlen K_REGION))) (@nil (prod Z Z)))))))) Ad sz),
    forall (KSH : disjoint_from (@cons (prod Z Z) (@pair Z Z (Z.sub (Z.add (@bv_unsigned 64 sp) (-2272)) 1536) (Z.add (@bv_unsigned 64 sp) (-2272))) (@cons (prod Z Z) (@pair Z Z (Z.add (al_t L) 208) (Z.add (al_t L) 3168)) (@cons (prod Z Z) (@pair Z Z AINSTANCE (Z.add AINSTANCE 728)) (@cons (prod Z Z) (@pair Z Z (aregion_info L K_BATCH_CLASS) (Z.add (aregion_info L K_BATCH_CLASS) 128)) (@cons (prod Z Z) (@pair Z Z (Z.add (aregion L K_BATCH_CLASS) (c_mapped_user (get_cls st K_BATCH_CLASS))) (Z.add (aregion L K_BATCH_CLASS) K_REGION)) (@cons (prod Z Z) (@pair Z Z (shad (Z.add (aregion L K_BATCH_CLASS) (c_mapped_user (get_cls st K_BATCH_CLASS)))) (Z.add (shad (aregion L K_BATCH_CLASS)) (shlen K_REGION))) (@nil (prod Z Z)))))))) (shad (Z.add hm 16)) (shlen (rup n 8))),
    forall (IAM2 : forall (j : Z) (_ : and (Z.le 0 j) (Z.lt j 32768)), bytes_at asegs m' (Z.add (Z.add AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE 8) (Z.mul 8 j)) (le8 (Z_to_bv 64 0))),
    forall (WFr : @awf rc L st_r X'),
    forall (RTr : arep_rt L m'),
    forall (INSTr : ainstance L st_r m'),
    forall (T0r : rw_cells asegs m' (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell))))),
    forall (T40r : rw_cells asegs m' (Z.add (al_t L) 40) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (CACHESr : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), acache_cells L st_r X' m' c),
    forall (CSTATSr : junk_at m' (Z.add (al_t L) 2768) 32),
    forall (sjr : list (bv 64)),
    forall (STATSr : u64arr asegs m' (Z.add (al_t L) 2800) sjr),
    forall (LSJr : @eq nat (@length (bv 64) sjr) ASTATS_WORDS),
    forall (UNWr : rw_cells asegs m' (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (TFSr : @ex Z (fun fs : Z => and (rw_cells asegs m' (Z.add (al_t L) 72) (@cons cell (C8 (Z_to_bv 64 fs)) (@nil cell))) (or (@eq Z fs 0) (@eq Z fs (al_fake L))))),
    forall (TSHr : wr_at asegs m' (shad (@ATOP rc)) (shlen (Z.sub (al_top L) (@ATOP rc)))),
    forall (CLSr : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), and (aregion_cells L st_r m' c) (and (afreearray L st_r X' m' c) (and (aslots L st_r X' m' c) (aslot_shadow L st_r X' m' c)))),
    forall (HQr : AQUAR_at L st_r X' Q1 m'),
    forall (HSr : @ASECc rc (sec_chunks_of st) L st_r X' m'),
    forall (HDr : @ADEPOT rc DI L m'),
    forall (HROr : arelro m'),
    forall (HRT2r : arep_rt2 m'),
    forall (AVLr : and (forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), ashadow_avail L st_r m' c) (arep_rt3 m')),
    forall (CSa : junk_at m' (Z.add (al_t L) 2768) 16),
    forall (CSb : junk_at m' (Z.add (Z.add (al_t L) 2768) 16) 16),
    forall (CS8 : junk_at m' (Z.add (al_t L) 2784) 8),
    forall (CSc : junk_at m' (Z.add (Z.add (Z.add (al_t L) 2768) 16) 8) 8),
    forall (stj' : bv 64),
    forall (STSr : rw_cells asegs m' (Z.add (al_t L) 2784) (@cons cell (C8 stj') (@nil cell))),
    forall (POSr : Z.lt 0 (c_count (get_cls st_r K_BATCH_CLASS))),
    forall (HMSEPr : forall (kk : Z) (_ : and (Z.le 0 kk) (Z.lt kk (ndist st_r K_BATCH_CLASS))), or (Z.le (Z.add hm 24) (abatch_addr L kk)) (Z.le (Z.add (abatch_addr L kk) 8192) hm)),
    forall (k24 : Z),
    forall (chunks : list (bv 64)),
    let ek : enq_kind := ek_of L st_r X' Q1 n k24 stj' chunks in
    forall (EK : @ek_pre rc ek RNG' (al_t L) (Z.of_nat (@length abatch (a_qloc st_r))) (qlast L (q_loc Q1)) n hm m'),
    forall (ES : ek_seps ek L hm (qlast L (q_loc Q1))),
    forall (ED : @eq Z (ek_delta ek n) (Z.add n 8192)),
    forall (EB : @eq Z (ek_b ek (qlast L (q_loc Q1))) (abatch_addr L k24)),
    forall (NK : @eq (option Z) (@nth_error Z (xc_cache (x_cls X' K_BATCH_CLASS)) (Z.to_nat (Z.sub (c_count (get_cls st_r K_BATCH_CLASS)) 1))) (@Some Z k24)),
    forall (NBk : @eq (option xbusy) (busy_of X' K_BATCH_CLASS k24) (@None xbusy)),
    forall (KK : and (Z.le 0 k24) (Z.lt k24 (ndist st_r K_BATCH_CLASS))),
    forall (NIB : not (@In Z k24 (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q1) (q_glob Q1))))),
    forall (JKb : junk_at m' (abatch_addr L k24) 8192),
    forall (FSH : fill_at m' (shad (abatch_addr L k24)) (shlen 8192) 250),
    forall (CIN : @eq bool (a_cinit st_r) true),
    forall (EKE : @eq enq_kind ek (EkNew match a_qloc st_r with | @nil _ => false | @cons _ _ _ => true end 0 (b_size (@last abatch (a_qloc st_r) dummy_batch)) (c_count (get_cls st_r K_BATCH_CLASS)) (Z_to_bv 64 (max_count st_r K_BATCH_CLASS)) (Z_to_bv 64 (if a_cinit st_r then size_of_class K_BATCH_CLASS else 0)) stj' (Z_to_bv 64 (acompact K_BATCH_CLASS k24)) chunks (al_space_beg L) (abatch_addr L k24) (@map Z (bv 64) (Z_to_bv 64) (qhdrs L (b_chunks (@last abatch (a_qloc st_r) dummy_batch)) (qb_ks (@last qbatchc (q_loc Q1) dummy_qb)))))),
    forall (QKr : rw_cells asegs m' AQ_MAX (@cons cell (C8 (Z_to_bv 64 Q_MAX)) (@cons cell (C8 (Z_to_bv 64 Q_MIN)) (@cons cell (C8 (Z_to_bv 64 Q_CACHE)) (@nil cell))))),
    forall (MXr : rw_cells asegs m' AQ_MUTEX (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (QCr : rw_cells asegs m' (aq_tcache L) (@cons cell (C8 (Z_to_bv 64 (Z.of_nat (@length abatch (a_qloc st_r))))) (@cons cell (C8 (Z_to_bv 64 (qfirst L (q_loc Q1)))) (@cons cell (C8 (Z_to_bv 64 (qlast L (q_loc Q1)))) (@cons cell (C8 (Z_to_bv 64 (a_qloc_bytes st_r))) (@nil cell)))))),
    forall (ABLr : abatches L m' (a_qloc st_r) (q_loc Q1)),
    forall (GCQr : rw_cells asegs m' AQ_GCACHE (@cons cell (C8 (Z_to_bv 64 (Z.of_nat (@length abatch (a_qglob st_r))))) (@cons cell (C8 (Z_to_bv 64 (qfirst L (q_glob Q1)))) (@cons cell (C8 (Z_to_bv 64 (qlast L (q_glob Q1)))) (@cons cell (C8 (Z_to_bv 64 (a_qglob_bytes st_r))) (@nil cell)))))),
    forall (ABGr : abatches L m' (a_qglob st_r) (q_glob Q1)),
    forall (FLr : rw_cells asegs m' AIA_FLAG (@cons cell (C1 (Z_to_bv 8 (if q_ia Q1 then 1 else 0))) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (IASr : stk asegs m' AIA_BASE (Z.add AIA_BASE AIA_SIZE)),
    forall (IAMr : forall (_ : @eq bool (q_ia Q1) true) (j : Z) (_ : and (Z.le 0 j) (Z.lt j (Z.div AIA_MAP1_LEN 8))), bytes_at asegs m' (Z.add AIA_MAP1 (Z.mul 8 j)) (le8 (Z_to_bv 64 0))),
    forall (CPr : qcoupled L st_r X' Q1),
    forall (NUMr : qnum st_r),
    let g : gqd := g_of L st_r Q1 (Z.add n 8192) in
    forall (DK : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_afreeC_iface.dk_preC rc ek g RNG' (al_t L) (qlast L (q_loc Q1)) hm (Z.add (a_qloc_bytes st_r) (Z.add n 8192)) m'),
    forall (DS : dk_seps g L hm),
    forall (GD : @eq bool (g_drain g) true),
    forall (RIMGr : rng RNG' 65536 (Z.sub AddrAS.img_hi 65536)),
    forall (RT4r : rng RNG' (al_t L) 4096),
    forall (RCTXr : rng RNG' (al_ctx L) 65536),
    forall (RNOr : rng RNG' (al_nodes L) 1048576),
    forall (RSTOr : rng RNG' (al_store L) 8388608),
    forall (RSECSr : RSEC (sec_chunks_of st_r) RNG'),
    forall (RSTKr : rng RNG' lo (Z.sub (@bv_unsigned 64 sp) lo)),
    forall (RMBr : rng RNG' mb ms),
    forall (RSHr : rng RNG' (shad mb) (Z.div ms 8)),
    forall (BLr : @ablocks rc L st_r X' (lb_remove p LB)),
    forall (FKO : and (@eq Z (Z.modulo (al_fake L) 4096) 0) (and (Z.le 4096 (al_fake L)) (and (Z.le (Z.add (al_fake L) 11571200) (@ATOP rc)) (and (sclr (al_fake L) 11571200) (iclr (al_fake L) 11571200))))),
    forall (FKi : Z.le AddrAS.img_hi (al_fake L)),
    forall (FKa : Z.le (Z.add (al_fake L) 11571200) (@ATOP rc)),
    forall (kF : Z),
    forall (FBND : and (and (Z.le 0 kF) (Z.le kF 1)) (and (Z.le (Z.add (al_fake L) 11571200) (Z.add 2147446784 (Z.mul kF 18446744073709551616))) (Z.le (Z.mul 17594333495296 kF) (al_fake L)))),
    forall (DTO : and (@eq Z (Z.modulo (al_dtls L) 4096) 0) (and (Z.le 4096 (al_dtls L)) (and (Z.le (Z.add (al_dtls L) 4096) (@ATOP rc)) (and (sclr (al_dtls L) 4096) (iclr (al_dtls L) 4096))))),
    forall (kD : Z),
    forall (DBND : and (and (Z.le 0 kD) (Z.le kD 1)) (and (Z.le (Z.add (al_dtls L) 4096) (Z.add 2147446784 (Z.mul kD 18446744073709551616))) (Z.le (Z.mul 17594333495296 kD) (al_dtls L)))),
    forall (jD : Z),
    forall (DIMG : and (and (Z.le 0 jD) (Z.le jD 1)) (and (Z.le (Z.add (al_dtls L) 4096) (Z.add 65536 (Z.mul jD 18446744073709551616))) (Z.le (Z.mul AddrAS.img_hi jD) (al_dtls L)))),
    forall (D_f_res : or (Z.le (Z.add (al_fake L) 11571200) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_fake L))),
    forall (D_t_f : or (Z.le (Z.add (al_t L) 4096) (al_fake L)) (Z.le (Z.add (al_fake L) 11571200) (al_t L))),
    forall (D_d_res : or (Z.le (Z.add (al_dtls L) 4096) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_dtls L))),
    forall (D_t_d : or (Z.le (Z.add (al_t L) 4096) (al_dtls L)) (Z.le (Z.add (al_dtls L) 4096) (al_t L))),
    AFK L (lb_remove p LB) m'.
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st LB p A n lo tr mb ms K KREC LIVE NQM EA CNT0 QC0 REC0 ALO ARNG X AR BL HFK HIN MI ST BOT LO TP Ha0 AUNW S0NE RA4 RANE SP16 RSTK LOR trt FUNW TRU st1 WF RT INST T0 T40 CACHES CSTATS sj STATS LSJ UNW TFS TSH CLS Q AQ HS HD HRO HRT2 AVL RT3 SBE PAE SAL SLO SHI PERC OUTC BUSY LIVEB FRESH UNIQ CINIT EAu WFch MAL MLO MCE MSE NB RZ MSAL NMS NS0 SCL NPR N6 ML1 ML2 ML3 ML4 kM KAM KBM KEM KCM KDM SC_t SC_c SC_r SC_p SC_n SC_st SC_f SC_d order i b1 cx uw PO NTH IL LENO WF1o WDo U64 JK PER CH H1 hm H5 B1 B3 CX HUW UJ S1 S2 S3 RIMG RT4 RCTX RNO RSTO RRI RFK RSFK RDT RCLS RPA RSECS RPSH TL1 TL2 TL3 TL4 TL1u TL4u CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RSP RES RHI SP47 RUP RUP8 RUPS SHE SHL SHP UBS SHLO SHHI MAL8 HM0' HMSEPg HMSEP IN RMB RSH GPG GF GOT80 RIC LS1 REAL IMAX4 FLG5 FLG HPP SHB CANP TI TK INI2 LAY MCS OOM3 PGC HK2 CF8 CF34 CSMT T88 TSD LS2 CT8 CT INI1 RSS0 IMAX3 HK1 HKF GOT6 tail CR CHc LCH QK MX lst QC ABL GCQ ABG FL IAS IAM CP NB1 NB2 NF NC NM LLB full bsz hs FULL DTL DHL DNL DSL LST64 FULL' AB64 LF64 CEIL id t0a t1a t2a a4a a5a a6a a7a t3a t4a t5a t6a m1 sj1 tb1 junk2 j0 WMf MIf STf IDR m' HD1 FC1 SH1 FL1 SS1 TB1 LTB1 FRS1 FRP1 FRE1 LBS1 DEP1 Q1 ARm BLm HPm FKm PD1 st_r X' RNG' FPLE t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c MUr WMr MIr STr ARr ARNGr CINr CNTr MAXr XBr XCr LIVEr NEXTr QLr QBr QGr QGBr NSECr NRESr GCr EAr NG1 NG2 NL1 NL2 ENr QCX RCX D_t_res A24a A24b ERI ER24 W6LO W6HI SLW5 SLW6 SPR KHI KIM KCH KSH IAM2 WFr RTr INSTr T0r T40r CACHESr CSTATSr sjr STATSr LSJr UNWr TFSr TSHr CLSr HQr HSr HDr HROr HRT2r AVLr CSa CSb CS8 CSc stj' STSr POSr HMSEPr k24 chunks ek EK ES ED EB NK NBk KK NIB JKb FSH CIN EKE QKr MXr QCr ABLr GCQr ABGr FLr IASr IAMr CPr NUMr g DK DS GD RIMGr RT4r RCTXr RNOr RSTOr RSECSr RSTKr RMBr RSHr BLr FKO FKi FKa kF FBND DTO kD DBND jD DIMG D_f_res D_t_f D_d_res D_t_d.
    pose proof (sec_wf1_facts' L mb ms n WFch) as (_ & _ & _ & _ & _ & _ & MSB & _).
    eapply (hf_frame _ HL L (lb_remove p LB) m1 m'); [exact FKm | exact MUr | exact WMr |].
    unfold fake_untouched. unfold AINSTANCE, K_REGION.
    assert (SHF : (shad (al_fake L) + shlen 11571200 <= shad (aregion L K_BATCH_CLASS + c_mapped_user (get_cls st K_BATCH_CLASS))
                   \/ shad (aregion L K_BATCH_CLASS) + shlen K_REGION <= shad (al_fake L))).
    { destruct D_f_res as [D|D].
      - left. apply shad_sep; [| generalize FKO FKi FBND; clear; intros; Z.div_mod_to_equations; lia]. rewrite ER24. generalize D RSP A24a; clear; intros; lia.
      - right. apply shad_sep; [| pose proof (aregion_mod L K_BATCH_CLASS SAL) as RM; generalize RM; clear; intros; Z.div_mod_to_equations; lia].
        rewrite ER24. unfold K_REGION. generalize D RSP RES RHI; clear; atop_facts; intros; lia. }
    unfold K_REGION in SHF.
    

    repeat apply Forall_cons. all: try apply Forall_nil.
    1: (cbn [fst snd];
      generalize LO CEIL TL1 TL2 TL1u TL4u SP1 SP2 ERI ER24 A24a A24b W6LO W6HI SPR FKO FKi FBND DTO DBND DIMG D_f_res D_t_f D_d_res D_t_d RES RHI RSP SHF; clear;
      unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_FREEARR_OFF, K_REGION; change (2^37) with 137438953472; change (2^32) with 4294967296;
      rewrite ?shad_div, ?shlen_div; unfold ASHOFF; intros; wf_split_hyps; Z.div_mod_to_equations; repeat split; wf_lia L).
    1: (cbn [fst snd];
      generalize LO CEIL TL1 TL2 TL1u TL4u SP1 SP2 ERI ER24 A24a A24b W6LO W6HI SPR FKO FKi FBND DTO DBND DIMG D_f_res D_t_f D_d_res D_t_d RES RHI RSP SHF; clear;
      unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_FREEARR_OFF, K_REGION; change (2^37) with 137438953472; change (2^32) with 4294967296;
      rewrite ?shad_div, ?shlen_div; unfold ASHOFF; intros; wf_split_hyps; Z.div_mod_to_equations; repeat split; wf_lia L).
    1: (cbn [fst snd];
      generalize LO CEIL TL1 TL2 TL1u TL4u SP1 SP2 ERI ER24 A24a A24b W6LO W6HI SPR FKO FKi FBND DTO DBND DIMG D_f_res D_t_f D_d_res D_t_d RES RHI RSP SHF; clear;
      unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_FREEARR_OFF, K_REGION; change (2^37) with 137438953472; change (2^32) with 4294967296;
      rewrite ?shad_div, ?shlen_div; unfold ASHOFF; intros; wf_split_hyps; Z.div_mod_to_equations; repeat split; wf_lia L).
    1: (cbn [fst snd];
      generalize LO CEIL TL1 TL2 TL1u TL4u SP1 SP2 ERI ER24 A24a A24b W6LO W6HI SPR FKO FKi FBND DTO DBND DIMG D_f_res D_t_f D_d_res D_t_d RES RHI RSP SHF; clear;
      unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_FREEARR_OFF, K_REGION; change (2^37) with 137438953472; change (2^32) with 4294967296;
      rewrite ?shad_div, ?shlen_div; unfold ASHOFF; intros; wf_split_hyps; Z.div_mod_to_equations; repeat split; wf_lia L).
    1: (cbn [fst snd];
      generalize LO CEIL TL1 TL2 TL1u TL4u SP1 SP2 ERI ER24 A24a A24b W6LO W6HI SPR FKO FKi FBND DTO DBND DIMG D_f_res D_t_f D_d_res D_t_d RES RHI RSP SHF; clear;
      unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_FREEARR_OFF, K_REGION; change (2^37) with 137438953472; change (2^32) with 4294967296;
      rewrite ?shad_div, ?shlen_div; unfold ASHOFF; intros; wf_split_hyps; Z.div_mod_to_equations; repeat split; wf_lia L).
    all: (cbn [fst snd];
      generalize LO CEIL TL1 TL2 TL1u TL4u SP1 SP2 ERI ER24 A24a A24b W6LO W6HI SPR FKO FKi FBND DTO DBND DIMG D_f_res D_t_f D_d_res D_t_d RES RHI RSP SHF; clear;
      unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_FREEARR_OFF, K_REGION; change (2^37) with 137438953472; change (2^32) with 4294967296;
      rewrite ?shad_div, ?shlen_div; unfold ASHOFF; intros; wf_split_hyps; Z.div_mod_to_equations; repeat split; wf_lia L).
  Qed.

Theorem afree_recy_refillS_keep : forall (L : alayout) (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (p : aptr) (A n lo : Z) (tr : list Z) (mb ms : Z)
    (K : astate -> bool -> AM astate),
  (forall s, enq_is_app s = false -> Q_CACHE < a_qloc_bytes (st_enq s (CSec mb ms n)) ->
     Q_MAX < a_qglob_bytes (st_enq s (CSec mb ms n)) + a_qloc_bytes (st_enq s (CSec mb ms n)) ->
     K (apop K_BATCH_CLASS s) true = recycle (st_after (st_enq s (CSec mb ms n))) Q_MIN (fun st3 => aret st3)) ->
  (a_live st) !! p = Some (CSec mb ms n) -> n <= Q_MAX ->
  enq_is_app st = false -> c_count (get_cls st K_BATCH_CLASS) = 0 ->
  Q_CACHE < a_qloc_bytes st + (n + 8192) -> Q_MAX < a_qglob_bytes st + (a_qloc_bytes st + (n + 8192)) ->
  AHEAP_P (AHQ DI ASEC_of AFK) L RNG st LB m -> In (HB p A n) LB ->
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 A ->
  aunw m L RNG lo AFREE_PC sp s0 ra tr ->
  bv_unsigned s0 <> bv_unsigned sp + 8 -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AFREE_PC ->
  bv_unsigned sp mod 16 = 0 ->
  rng RNG lo (bv_unsigned sp - lo) ->
  implS asegs RNG (aembed ATOP (cache_refill_tree (set_live (delete p (a_live st)) st) K_BATCH_CLASS K))
        (epostF (fun r RNG' ms' => afree_post CI (AHEAP_P (AHQ DI ASEC_of AFK)) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB p lo m r RNG' ms' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA m (ms_mem ms')))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AFREE_SYM) fc None m (seg_rom asegs)).
Proof.
  intros until K. intros KREC LIVE NQM EA CNT0 QC0 REC0 AH HIN MI ST BOT LO TP Ha0 AUNW S0NE RA4 RANE SP16 RSTK.
   
  assert (LOR : lo <= bv_unsigned sp - AFREE_REC_STACK)
    by (generalize LO; clear; unfold AFREE_REC_STACK, REC_STK, DORC_STK, AFREE_STACK; intros; lia).
  unfold AFREE_STACK in LO.
  assert (UNWX : exists trt, afree_unw RNG lo m (al_top L) sp s0 ra trt /\ In (AFREE_PC :: trt) (al_U L)).
  { destruct AUNW as [(BT & UC & LTR & TRU & RTOP)|(TOPLE & SPLT & TRU)]; [exists (bv_unsigned ra :: tr); split; [left; exists tr; split; [reflexivity|]; split; [exact UC|]; split; [exact LTR|]; split; [exact BT| exact RTOP]| exact TRU] | exists (@nil Z); split; [right; auto| exact TRU]]. }
  destruct UNWX as (trt & FUNW & TRU).
  set (st1 := set_live (delete p (a_live st)) st).
  destruct AH as (ALO & ARNG & [X [AR BL]] & HFK).
  pose proof AR as AR0. destruct AR0 as (WF & RT & INST & THR & CLS & HQ & HS & HD & HRO & HRT2 & AVL & RT3).
  cbn [ah_quar ah_sec ah_depot OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_afree_arep.AHQ] in HQ, HS, HD. destruct HQ as [Q AQ].
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVEB & FRESH & UNIQ & CINIT).
   
  destruct (freed_block_sec L st X LB p mb ms n A n WF BL HIN LIVE) as (EAu & _ & WFch).
  destruct (sec_wf1_facts' L mb ms n WFch) as (MAL & MLO & MCE & MSE & NB & RZ & MSB & MSAL & NMS & NS0 & SCL & NPR & N6).
  pose proof (ablk_lin _ _ MLO) as (ML1 & ML2 & ML3 & ML4). unfold AIMG_HI in ML1. pose proof (ablk_int _ _ MLO) as (kM & KAM & KBM & KEM & KCM & KDM).    
  pose proof SCL as (SC_t & SC_c & SC_r & SC_p & SC_n & SC_st & SC_f & SC_d).
  destruct (read_chunk_sec _ L st X m p mb ms n HS (Permutation_refl _) LIVE)
    as (order & i & b1 & cx & uw & PO & NTH & IL & LENO & WF1o & WDo & U64 & JK & PER & CH & H1 & H5 & B1 & B3 & CX & HUW & UJ & S1 & S2 & S3).
  cbv zeta in H5, HUW, UJ, S2, S3.
  set (hm := mb + 6128) in *.
   
  pose proof ARNG as ARNG0. destruct ARNG0 as (RIMG & RT4 & RCTX & RNO & RSTO & RRI & RFK & RSFK & RDT & RCLS & RPA & RSECS & RPSH).
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4).
  pose proof TL1 as TL1u. pose proof TL4 as TL4u. unfold sclr, iclr, KLS, AIMG_LO, AIMG_HI in TL1u, TL4u.    
  pose proof (alayout_ctx L ALO) as (CL1 & CL2 & CL3 & CL4 & CL5).
  pose proof (alayout_depot L ALO) as (DL1 & DL2 & DL3 & DL4 & DL5 & DL6 & DL7 & DL8 & DL9 & DL10).
  pose proof (alayout_stack L ALO) as (STK1 & STK2 & STK3).
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (ao_space L ALO) as RSP. pose proof (ao_res L ALO) as RES. unfold aobj in RES. pose proof (ao_res_hi L ALO) as RHI. unfold sclr, iclr, KLS, AIMG_LO, AIMG_HI in RES.    
  assert (SP47 : bv_unsigned sp < 2^47) by (eapply afree_unw_sp47; [exact FUNW| exact STK2]).
  pose proof (rup8_facts n ltac:(clear -NB; lia)) as (RUP & RUP8 & RUPS).
  assert (SHGEO : shad (hm + 16) = shad mb + 768 /\ shlen (rup n 8) <= ms / 8 - 768 /\ 0 < shlen (rup n 8) /\ hm + 16 + rup n 8 <= mb + ms
                  /\ (addr! (shad AIMG_HI)) <= shad mb /\ shad mb + ms / 8 <= 17594332446720).    
  { subst hm. rewrite !shad_div, RUPS. unfold ASHOFF. pose proof (sec_facts n ltac:(clear -NB; lia) NPR) as (_ & _ & _ & RS1 & _ & NSE & _).
    unfold K_HIGH_MEM in *. pose proof atop_range as AR8. clear -MAL RUP RUP8 RS1 NSE NMS N6 NB ML1 ML3 MCE MSAL AR8. Z.div_mod_to_equations. lia. }
  destruct SHGEO as (SHE & SHL & SHP & UBS & SHLO & SHHI).
  assert (MAL8 : mb mod 8 = 0) by (clear -MAL; Z.div_mod_to_equations; lia).
  assert (HM0' : ablk hm (hm + 24)) by (subst hm; eapply ablk_sub; [exact MLO| clear; lia| clear -NMS MSB; lia]).    
   
  assert (HMSEPg : forall s Xs, awf L s Xs -> forall kk, 0 <= kk < ndist s K_BATCH_CLASS -> hm + 24 <= abatch_addr L kk \/ abatch_addr L kk + 8192 <= hm).
  { intros s Xs WFs kk KK. destruct WFs as (_ & _ & _ & _ & _ & PERCs & _).
    destruct (PERCs K_BATCH_CLASS (K24)) as (Q1' & Q2' & _).
    pose proof (slot_in_region L s K_BATCH_CLASS kk ltac:(rewrite size_of_class_24; lia) (proj1 Q1') KK) as (P5 & P4 & _).
    rewrite size_of_class_24 in P4. subst hm. unfold abatch_addr, aregion, K_REGION, K_FREEARR_OFF, K_BATCH_CLASS in *.
    clear -P5 P4 Q1' Q2' RSP SC_r MSB. lia. }
  pose proof (HMSEPg st X WF) as HMSEP.
   
  assert (IN : In (CSec mb ms n) (sec_chunks_of st)) by (eapply Permutation_in; [exact PO| eapply nth_error_In; exact NTH]).
  pose proof (proj1 (Forall_forall _ _) RSECS _ IN) as [RMB RSH]. cbn [sec_mb sec_ms] in RMB, RSH.
   
  pose proof RT as RT0.
  destruct RT0 as (GPG & GOT & GOT80 & RIC & LS1 & REAL & IMAX4 & FLG5 & FLG & HPP & SHB & CANP & TI & TK & INI2 & LAY & MCS & OOM3
                    & PGC & HK2 & CF8 & CF34 & CSMT & T88 & TSD & LS2 & CT8 & CT).
  pose proof INI2 as INI. rw_split INI 1%nat INI1 INIx. clear INIx.
  pose proof OOM3 as OOM. rw_split OOM 2%nat OOMx RSS0. clear OOMx.
  pose proof IMAX4 as IMAX. rw_split IMAX 3%nat IMAX3 IMAXx. clear IMAXx.
  pose proof HK2 as HK. rw_split HK 1%nat HK1 HKF.
  pose proof GOT as GOT6. rw_split GOT 1%nat GOTa GOTr. rw_split GOTr 1%nat GF GOTx. clear GOTa GOTx.
  destruct THR as (T0 & T40 & CACHES & CSTATS & [sj [STATS LSJ]] & UNW & TFS & TSH).
  destruct (CACHES K_BATCH_CLASS (K24)) as [tail (CR & CHc & LCH)].
  replace (acache_addr L K_BATCH_CLASS) with (al_t L + 2128) in CR by (unfold acache_addr, K_BATCH_CLASS; lia).
  rewrite CNT0 in CR.
   
  pose proof AQ as AQ0. destruct AQ0 as ([QK MX] & [QC ABL] & [GCQ ABG] & (FL & IAS & IAM) & CP & NUM).
  destruct NUM as (NB1 & NB2 & NF & NC & NM).
  pose proof (batches_bytes_lb (a_qloc st) ltac:(apply Forall_app in NF; exact (proj1 NF))) as LLB. rewrite <- NB1 in LLB.
   
  pose proof (read_lastS (AHQ DI ASEC_of AFK) L st X Q m RNG hm ALO ARNG AR AQ HM0' HMSEP EA) as (FULL & DTL & DHL & DNL & DSL & LST64).
  cbv zeta in FULL.
  set (full := match a_qloc st with [] => false | _ :: _ => true end) in *.
  set (lst := qlast L (q_loc Q)) in *.
  set (bsz := b_size (List.last (a_qloc st) dummy_batch)) in *.
  set (hs := map (Z_to_bv 64) (qhdrs L (b_chunks (List.last (a_qloc st) dummy_batch)) (qb_ks (List.last (q_loc Q) dummy_qb)))) in *.
  assert (FULL' : if full then 0 < Z.of_nat (length (a_qloc st)) /\ rw_cells asegs m lst [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)]
             /\ (addr! LibA.Shadow.KHIGH) <= lst /\ lst + 8192 <= ATOP /\ u64arr asegs m (lst + 24) hs /\ length hs = 1021%nat /\ rng RNG lst 8192
           else Z.of_nat (length (a_qloc st)) = 0 /\ lst = 0).
  { destruct full; [| exact FULL]. destruct FULL as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & _). repeat (split; [assumption|]). exact F7. }
   
   
  assert (AB64 : forall q, In q (q_loc Q ++ q_glob Q) -> 0 <= abatch_addr L (qb_slot q) < 2^64).
  { intros q Hq. pose proof (bslot_geo L st X ALO WF (qb_slot q) (bslot_range L st X Q WF CP q Hq)) as (B0 & B1' & _).
     
    clear - B0 B1'. atop_facts. lia. }
  assert (LF64 : 0 <= qfirst L (q_loc Q) < 2^64).
  { destruct (qfirst_cases L (q_loc Q)) as [-> |(q & Hq & ->)]; [lia| apply AB64; apply in_or_app; left; exact Hq]. }
  assert (CEIL : ATOP <= lo) by (generalize BOT STK3; clear; intros; lia).
   
  unfold AIMG_HI, AFREE_STACK, UDEPTH, Q_MAX, Q_CACHE, K_HIGH_MEM, AREQMAX in *.
   
  box SC_t. box SC_c. box SC_r. box SC_p. box SC_n. box SC_st. box SC_f. box SC_d. box CL5. box DL7. box DL8. box DL9. box DL10. box DTL. box DHL. box DNL. box DSL.
  eapply implF_evtF.
  { eapply (free_to_refill_spec DI L (q_ia Q) full RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m
              (al_t L) (al_ctx L) hm n b1 cx lo (al_top L) (al_bot L)
              (Z.of_nat (length (a_qloc st))) (qfirst L (q_loc Q)) lst (a_qloc_bytes st) 0 bsz uw _ _ sj hs (block_shadow_bytes n) trt).
    all: try lazymatch goal with
         | |- stk _ _ _ _ => first [exact ST | exact IAS]
         | |- ablk _ (_ + 16 + rup _ 8) => first [assumption | exact HM0' | (try subst hm; eapply ablk_sub; [exact MLO| clear; lia| clear -NMS MSB MSAL N6 NB; unfold rup; Z.div_mod_to_equations; lia])]    
         | |- mem_inv _ _ => exact MI
         | |- allocA_cells _ _ _ => unfold allocA_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => idtac | |- _ /\ _ => split end)
         | |- poison_cells _ => unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => idtac | |- _ /\ _ => split end)
         | |- ADEPOT _ _ _ => exact HD
         | |- afree_unw _ _ _ _ _ _ _ _ => exact FUNW
         | |- In _ _ => exact TRU
         | |- u64arr _ _ _ _ => exact STATS
         | |- if _ then _ else _ => exact FULL'
         | |- _ = true -> _ => exact IAM
         | |- rw_cells _ _ _ [C1 _; C1 _; C2 _; C4 _; C8 _] => exact H5
         | |- rw_cells _ _ (shad _) _ => exact S2
         | |- rw_cells _ _ (_ + 80) _ => exact QC
         | |- rw_cells _ _ (_ + 2128) _ => exact CR
         | |- rw_cells _ _ (_ + 16) [C8 _] => exact HUW
         end.
    all: try lazymatch goal with
         | |- rw_cells _ _ _ [C8 _; C8 _; C8 _] => first [exact T0 | exact QK]
         | |- rw_cells _ _ _ _ => assumption
         | |- @eq word _ _ => first [exact TP | rewrite Ha0, EAu; subst hm; unfold SEC_UOFF; f_equal; clear; lia | reflexivity]
         | |- _ \/ _ => first [unboxed CL5 | unboxed DL7 | unboxed DL8 | unboxed DL9 | unboxed DL10 | unboxed DTL | unboxed DHL | unboxed DNL | unboxed DSL
                             | ub SC_t; clear -Y MSB; subst hm; lia | ub SC_c; clear -Y MSB; subst hm; lia | ub SC_n; clear -Y MSB; subst hm; lia | ub SC_st; clear -Y MSB; subst hm; lia]
         | |- rng _ (shad _) _ => rewrite SHE; eapply rng_sub; [exact RSH| clear; lia| clear -SHL; lia]
         | |- rng _ _ 24 => subst hm; eapply rng_sub; [exact RMB| clear; lia| clear -MSB; lia]
         | |- rng _ (al_ctx _) _ => eapply rng_sub; [exact RCTX| clear; lia| clear; lia]
         | |- rng _ _ _ => assumption
         | |- rng _ AddrAS.img_lo _ => exact RIMG    
         end.
    all: try assumption.
    all: subst hm; unfold AIMG_HI, Q_MAX, Q_CACHE, Q_BATCH_BYTES, UDEPTH in *.
    all: try (generalize NB N6 NMS NQM MLO ML1 ML3 KAM KBM KEM KCM KDM MCE MAL MSAL RUP8 LO BOT SP47 STK1 STK2 STK3 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 DL1 DL2 DL3 DL4 DL5 DL6
                         B1 CX LLB NC NM LF64 LST64 RA4 RUP; clear; intros; Z.div_mod_to_equations; lia).
    all: match goal with |- ?G => idtac "REMF" G end. }
  cbv beta. intros ms1 PTR.
  pose proof (MID L RNG full ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st LB X Q p mb ms n b1 cx A lo lst 0 bsz hs trt
              ALO ARNG AR AQ BL HFK LIVE HIN NQM H5 B1 B3 CX CEIL ltac:(generalize LO; clear; unfold AFREE_STACK; intros; lia) ms1 PTR)
    as (ARm & BLm & FKm & HPm).
  unfold free_to_refill_post in PTR.
  destruct PTR as (id & t0a & t1a & t2a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & m1 & sj1 & tb1 & junk2 & j0
                   & -> & MUf & WMf & MIf & STf & IDR & HD1 & FC1 & SH1 & STATS1 & LSJ1 & UW1 & FL1 & IAS1 & IAM1 & SS1 & TB1 & LTB1 & FRS1 & FRP1 & FRE1 & LBS1 & DEP1).
  cbn [ms_mem MS] in ARm, FKm, HPm.
   
  set (Q1 := mkQConc (q_loc Q) (q_glob Q) true (q_pend Q)) in *.
  assert (PD1 : Permutation (CSec mb ms n :: sec_chunks_of st1) (sec_chunks_of st)).
  { apply (sec_chunks_of_delete_sec st st1 p mb ms n LIVE); [reflexivity| apply Permutation_refl]. }
  eapply (REFILL (sec_chunks_of st) Q1 _ K _ L RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m1 st1 X K_BATCH_CLASS lo).
  all: try lazymatch goal with
       | |- alayout_ok _ => exact ALO
       | |- arng _ _ _ => apply (arng_sub L RNG st st1); [intros; reflexivity| reflexivity| intros cc Hcc; eapply Permutation_in; [exact PD1| right; exact Hcc]| exact ARNG]
       | |- AREP _ _ _ _ _ => exact ARm
       | |- mem_inv _ _ => exact MIf
       | |- stk _ _ _ _ => rewrite unsigned_lit by lia; exact STf
       | |- @eq word _ _ => first [exact TP | reflexivity | unfold acache_addr, K_BATCH_CLASS; f_equal; clear; lia | unfold AINSTANCE; reflexivity]
       | |- _ <= K_BATCH_CLASS < _ => exact (K24)
       | |- c_count _ = 0 => exact CNT0
       | |- _ <= _ => first [exact CEIL | rewrite ?unsigned_lit by lia; lia]
       | |- rng _ _ _ => rewrite unsigned_lit by lia; eapply rng_sub; [exact RSTK| lia| lia]
       end.
  all: match goal with |- forall _ _ _ _, refill_ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ -> _ => idtac | |- ?G => idtac "REMR" G end.
  intros st_r X' RNG' ms' RR. unfold refill_ret in RR.
  destruct RR as (FPLE & t0c & t1c & t2c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & m' & -> & MUr & WMr & MIr & STr & ARr & ARNGr
                  & CINr & CNTr & MAXr & XBr & XCr & LIVEr & NEXTr & QLr & QBr & QGr & QGBr & NSECr & NRESr & GCr).
  rewrite ?unsigned_lit in MUr by lia. rewrite ?unsigned_lit in STr by lia.
   
  assert (EAr : enq_is_app st_r = false) by (unfold enq_is_app; rewrite QLr; exact EA).
  pose proof (enq_new_core (CSec mb ms n) st_r) as (_ & NG1 & NG2 & _ & NL1 & NL2 & _). cbn [chunk_size] in NL1, NL2.
  assert (ENr : st_enq st_r (CSec mb ms n) = enq_new st_r (CSec mb ms n)).
  { unfold st_enq. destruct (enq_app st_r (CSec mb ms n)) as [s'|] eqn:E; [| reflexivity]. exfalso.
    assert (EA1 : enq_is_app st_r = true) by (apply (proj2 (enq_is_app_spec st_r (CSec mb ms n))); eexists; exact E). congruence. }
  assert (QCX : Q_CACHE < a_qloc_bytes (st_enq st_r (CSec mb ms n))).
  { rewrite ENr, NL2, QBr. change (a_qloc_bytes st1) with (a_qloc_bytes st). unfold Q_CACHE, Q_BATCH_BYTES. generalize QC0; clear; intros; lia. }
  assert (RCX : Q_MAX < a_qglob_bytes (st_enq st_r (CSec mb ms n)) + a_qloc_bytes (st_enq st_r (CSec mb ms n))).
  { rewrite ENr, NG2, NL2, QBr, QGBr. change (a_qloc_bytes st1) with (a_qloc_bytes st). change (a_qglob_bytes st1) with (a_qglob_bytes st).
    unfold Q_MAX, Q_BATCH_BYTES. generalize REC0; clear; intros; lia. }
  rewrite (KREC st_r EAr QCX RCX).
  replace (ret_pc (Z_to_bv 64 (AddrAS.f__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm + 0x154))) with (Z_to_bv 64 (AddrAS.f__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm + 0x154)) by (symmetry; apply ret_pc_even; [lia|reflexivity]).
   
  pose proof (ad_t_res L ALO) as D_t_res. unfold adisj in D_t_res.
  destruct (PERC K_BATCH_CLASS (K24)) as (A24a & A24b & _).
  assert (ERI : aregion_info L K_BATCH_CLASS = al_space_beg L + 137438953472 + 3072) by (unfold aregion_info, K_SPACE_SIZE, ARI_STRIDE, K_BATCH_CLASS; lia).
  assert (ER24 : aregion L K_BATCH_CLASS = al_space_beg L + 24 * 4294967296) by (unfold aregion, K_REGION, K_BATCH_CLASS; lia).
  assert (W6B : 2199023255552 <= shad (aregion L K_BATCH_CLASS + c_mapped_user (get_cls st K_BATCH_CLASS))
             /\ shad (aregion L K_BATCH_CLASS) + shlen K_REGION <= (addr! LibA.Shadow.KHIGH)).
  { rewrite !shad_div, shlen_div. unfold ASHOFF, K_REGION. rewrite ER24. generalize SP1 SP2 A24a A24b. clear. unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_FREEARR_OFF. change (2^37) with 137438953472. change (2^32) with 4294967296. change (2^41) with 2199023255552. intros. Z.div_mod_to_equations. lia. }
  destruct W6B as [W6LO W6HI].
   
  assert (SLW5 : mb + ms <= aregion L K_BATCH_CLASS + c_mapped_user (get_cls st K_BATCH_CLASS) \/ aregion L K_BATCH_CLASS + K_REGION <= mb).
  { rewrite ER24. unfold K_REGION. ub SC_r. destruct Y as [D|D]; [left| right]; generalize D RSP RES RHI A24a A24b; clear; unfold K_FREEARR_OFF; intros; lia. }
  assert (SLW6 : shad (hm + 16) + shlen (rup n 8) <= shad (aregion L K_BATCH_CLASS + c_mapped_user (get_cls st K_BATCH_CLASS))
              \/ shad (aregion L K_BATCH_CLASS) + shlen K_REGION <= shad (hm + 16)).
  { pose proof (aregion_mod L K_BATCH_CLASS SAL) as RM. destruct SLW5 as [D|D].
    - left. rewrite SHE. pose proof (shad_sep _ _ _ D MAL8) as HH. rewrite shlen_div in HH. generalize HH SHL; clear; intros; lia.
    - right. apply (Z.le_trans _ (shad mb)); [apply shad_sep; [exact D| generalize RM; clear; intros; Z.div_mod_to_equations; lia]| rewrite SHE; clear; lia]. }
  word_range sp SPR.
  change (get_cls st1 K_BATCH_CLASS) with (get_cls st K_BATCH_CLASS) in MUr.
   
  lazymatch type of MUr with munch ?W _ _ =>
    assert (KHI : forall Ad sz, bv_unsigned sp + -2272 <= Ad -> 0 <= sz -> disjoint_from W Ad sz);
    [ intros Ad sz Y1 Y2; cbn [disjoint_from fst snd]; unfold AINSTANCE, K_REGION;
      generalize Y1 Y2 LO CEIL TL1 TL2 TL1u TL4u SP1 SP2 ERI ER24 A24a A24b W6LO W6HI; clear; unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_FREEARR_OFF, K_REGION; change (2^37) with 137438953472; change (2^32) with 4294967296; intros; repeat split; lia |];
    assert (KIM : forall Ad sz, AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE <= Ad -> Ad + sz <= AddrAS.d__ZN11__sanitizer17sealed_init_frameE -> 0 <= sz -> disjoint_from W Ad sz);
    [ intros Ad sz Y1 Y2 Y3; cbn [disjoint_from fst snd]; unfold AINSTANCE, K_REGION;
      generalize Y1 Y2 Y3 LO CEIL TL1 TL2 TL1u TL4u SP1 SP2 ERI ER24 A24a A24b W6LO W6HI SPR; clear; unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_FREEARR_OFF, K_REGION; change (2^37) with 137438953472; change (2^32) with 4294967296; intros; repeat split; lia |];
    assert (KCH : forall Ad sz, mb <= Ad -> Ad + sz <= mb + ms -> 0 <= sz -> disjoint_from W Ad sz);
    [ intros Ad sz Y1 Y2 Y3; cbn [disjoint_from fst snd]; unfold AINSTANCE, K_REGION; pose proof SLW5 as SL5; pose proof SC_t as SCT; unbox SCT; pose proof SC_r as SCR; unbox SCR;
      generalize Y1 Y2 Y3 LO CEIL TL1 TL2 TL1u TL4u SP1 SP2 ERI ER24 A24a A24b W6LO W6HI SPR SCT SCR RSP RES RHI SL5 MLO ML1 ML3 KAM KBM KEM KCM KDM MCE; clear; unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_FREEARR_OFF, K_REGION; change (2^37) with 137438953472; change (2^32) with 4294967296; intros; repeat split; lia |];
    assert (KSH : disjoint_from W (shad (hm + 16)) (shlen (rup n 8)));
    [ cbn [disjoint_from fst snd]; unfold AINSTANCE, K_REGION; pose proof SLW6 as SL6;
      generalize LO CEIL TL1 TL2 TL1u TL4u SP1 SP2 ERI ER24 A24a A24b W6LO W6HI SPR SL6 SHLO SHHI SHE SHL SHP; clear; unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_FREEARR_OFF, K_REGION; change (2^37) with 137438953472; change (2^32) with 4294967296; intros; repeat split; lia |]
  end.
   
  eapply (cells_frame _ m1 m') in HD1; [| exact MUr | exact WMr | apply KCH; cbn [cells_size csize Nat.add]; subst hm; generalize NMS N6 NB; clear; intros; lia].
  eapply (cells_frame _ m1 m') in FC1; [| exact MUr | exact WMr | apply KCH; cbn [cells_size csize Nat.add]; subst hm; generalize NMS N6 NB; clear; intros; lia].
  eapply (cells_frame _ m1 m') in SH1; [| exact MUr | exact WMr | match goal with |- disjoint_from _ _ ?z => replace z with (shlen (rup n 8)) by (cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id; [reflexivity| generalize SHP; clear; intros; lia]) end; exact KSH].
  clear STATS1 LSJ1 UW1.
  eapply (cells_frame _ m1 m') in FL1; [| exact MUr | exact WMr | apply KIM; cbn [cells_size csize Nat.add]; clear; lia].
  eapply (stk_transport_disjoint _ _ m1 m') in IAS1; [| exact MUr | exact WMr | apply KIM; clear; lia].
  eapply (cells_frame _ m1 m') in SS1; [| exact MUr | exact WMr | apply KHI; cbn [cells_size csize Nat.add]; clear; lia].
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ARepFrame.u64arr_frame _ m1 m') in TB1; [| exact MUr | exact WMr | apply KHI; rewrite ?LTB1; clear; cbn; lia].
  eapply (cells_frame _ m1 m') in FRS1; [| exact MUr | exact WMr | apply KHI; cbn [cells_size csize Nat.add]; clear; lia].
  eapply (cells_frame _ m1 m') in FRP1; [| exact MUr | exact WMr | apply KHI; cbn [cells_size csize Nat.add]; clear; lia].
  eapply (cells_frame _ m1 m') in FRE1; [| exact MUr | exact WMr | apply KHI; cbn [cells_size csize Nat.add]; clear; lia].
  assert (IAM2 : forall j, 0 <= j < 32768 -> bytes_at asegs m' ((AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x8) + 8 * j) (le8 (Z_to_bv 64 0))).
  { intros j Hj. eapply bytes_at_agree; [exact (IAM1 j Hj)|].
    intros ii Hi. apply MUr. rewrite length_le8 in Hi. rewrite wa_unsigned by lia.
    eapply disjoint_outside; [apply (KIM ((AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x8) + 8 * j) 8); generalize Hj; clear; intros; lia| generalize Hi; clear; intros; lia]. }
  clear IAM1.
   
  pose proof ARr as AR0. destruct AR0 as (WFr & RTr & INSTr & THRr & CLSr & HQr & HSr & HDr & HROr & HRT2r & AVLr).
  cbn [ah_quar ah_sec ah_depot OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ASF_refill.AHSm] in HQr, HSr, HDr.
  destruct THRr as (T0r & T40r & CACHESr & CSTATSr & [sjr [STATSr LSJr]] & UNWr & TFSr & TSHr).
  destruct (junk_split m' (al_t L + 2768) 16 16 CSTATSr ltac:(lia) ltac:(lia)) as [CSa CSb].
  destruct (junk_split m' (al_t L + 2768 + 16) 8 8 CSb ltac:(lia) ltac:(lia)) as [CS8 CSc].
  replace (al_t L + 2768 + 16) with (al_t L + 2784) in CS8 by lia.
  destruct (c8_of_junk m' _ CS8) as [stj' STSr].
  assert (POSr : 0 < c_count (get_cls st_r K_BATCH_CLASS)) by (rewrite CNTr; exact MAXr).
  pose proof (HMSEPg st_r X' WFr) as HMSEPr.
  destruct (read_ek_newS (AHSm (sec_chunks_of st) Q1) L st_r X' Q1 m' RNG' hm n ALO ARNGr ARr HQr HM0' HMSEPr stj' EAr POSr STSr)
    as (k24 & chunks & EK & ES & ED & EB & NK & NBk & KK & NIB & JKb & FSH & CIN & _ & EKE).
  pose proof HQr as AQr. destruct AQr as ([QKr MXr] & [QCr ABLr] & [GCQr ABGr] & (FLr & IASr & IAMr) & CPr & NUMr).
  destruct (read_dkSC (AHSm (sec_chunks_of st) Q1) L st_r X' Q1 m' RNG' hm ALO ARNGr ARr HQr HMSEPr
              (abatch_addr L k24) (n + 8192) (ek_of L st_r X' Q1 n k24 stj' chunks) ltac:(lia)
              ltac:(generalize NQM; clear; unfold Q_MAX; intros; lia)
              ltac:(right; exists k24; split; [reflexivity|]; split; [exact KK| exact NIB])
              ltac:(rewrite ENr, NL2 in QCX; generalize QCX; clear; unfold Q_CACHE, Q_BATCH_BYTES; intros; lia)
              ltac:(rewrite ENr, NG2, NL2 in RCX; generalize RCX; clear; unfold Q_MAX, Q_BATCH_BYTES; intros; lia) EB) as (DK & DS & GD).
  set (ek := ek_of L st_r X' Q1 n k24 stj' chunks) in *.
  set (g := g_of L st_r Q1 (n + 8192)) in *.
   
  pose proof ARNGr as AG0. destruct AG0 as (RIMGr & RT4r & RCTXr & RNOr & RSTOr & _ & _ & _ & _ & _ & _ & RSECSr & _).
  pose proof (rng_fp_le _ _ _ _ FPLE RSTK) as RSTKr. pose proof (rng_fp_le _ _ _ _ FPLE RMB) as RMBr. pose proof (rng_fp_le _ _ _ _ FPLE RSH) as RSHr.
  assert (BLr : ablocks L st_r X' (lb_remove p LB)) by (apply (ablocks_xbusy L st1 st_r X); [exact XBr | exact LIVEr | exact BLm]).
  pose proof (ao_fake L ALO) as FKO. pose proof (aobj_int _ _ FKO ltac:(clear; lia)) as (FKi & FKa & [kF FBND]). unfold aobj in FKO.     pose proof (ao_dtls L ALO) as DTO. pose proof (aobj4_int _ DTO) as (_ & _ & [kD DBND] & [jD DIMG]). unfold aobj in DTO.    
  pose proof (ad_fake_res L ALO) as D_f_res. pose proof (ad_t_fake L ALO) as D_t_f. pose proof (ad_dtls_res L ALO) as D_d_res. pose proof (ad_t_dtls L ALO) as D_t_d.
  unfold adisj in D_f_res, D_t_f, D_d_res, D_t_d.
  assert (FKr : AFK L (lb_remove p LB) m').
  {
    exact (afree_recy_refillS_fkr L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st LB p A n lo tr mb ms K KREC LIVE NQM EA CNT0 QC0 REC0 ALO ARNG X AR BL HFK HIN MI ST BOT LO TP Ha0 AUNW S0NE RA4 RANE SP16 RSTK LOR trt FUNW TRU WF RT INST T0 T40 CACHES CSTATS sj STATS LSJ UNW TFS TSH CLS Q AQ HS HD HRO HRT2 AVL RT3 SBE PAE SAL SLO SHI PERC OUTC BUSY LIVEB FRESH UNIQ CINIT EAu WFch MAL MLO MCE MSE NB RZ MSAL NMS NS0 SCL NPR N6 ML1 ML2 ML3 ML4 kM KAM KBM KEM KCM KDM SC_t SC_c SC_r SC_p SC_n SC_st SC_f SC_d order i b1 cx uw PO NTH IL LENO WF1o WDo U64 JK PER CH H1 H5 B1 B3 CX HUW UJ S1 S2 S3 RIMG RT4 RCTX RNO RSTO RRI RFK RSFK RDT RCLS RPA RSECS RPSH TL1 TL2 TL3 TL4 TL1u TL4u CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RSP RES RHI SP47 RUP RUP8 RUPS SHE SHL SHP UBS SHLO SHHI MAL8 HM0' HMSEPg HMSEP IN RMB RSH GPG GF GOT80 RIC LS1 REAL IMAX4 FLG5 FLG HPP SHB CANP TI TK INI2 LAY MCS OOM3 PGC HK2 CF8 CF34 CSMT T88 TSD LS2 CT8 CT INI1 RSS0 IMAX3 HK1 HKF GOT6 tail CR CHc LCH QK MX QC ABL GCQ ABG FL IAS IAM CP NB1 NB2 NF NC NM LLB FULL DTL DHL DNL DSL LST64 FULL' AB64 LF64 CEIL id t0a t1a t2a a4a a5a a6a a7a t3a t4a t5a t6a m1 sj1 tb1 junk2 j0 WMf MIf STf IDR m' HD1 FC1 SH1 FL1 SS1 TB1 LTB1 FRS1 FRP1 FRE1 LBS1 DEP1 ARm BLm HPm FKm PD1 st_r X' RNG' FPLE t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c MUr WMr MIr STr ARr ARNGr CINr CNTr MAXr XBr XCr LIVEr NEXTr QLr QBr QGr QGBr NSECr NRESr GCr EAr NG1 NG2 NL1 NL2 ENr QCX RCX D_t_res A24a A24b ERI ER24 W6LO W6HI SLW5 SLW6 SPR KHI KIM KCH KSH IAM2 WFr RTr INSTr T0r T40r CACHESr CSTATSr sjr STATSr LSJr UNWr TFSr TSHr CLSr HQr HSr HDr HROr HRT2r AVLr CSa CSb CS8 CSc stj' STSr POSr HMSEPr k24 chunks EK ES ED EB NK NBk KK NIB JKb FSH CIN EKE QKr MXr QCr ABLr GCQr ABGr FLr IASr IAMr CPr NUMr DK DS GD RIMGr RT4r RCTXr RNOr RSTOr RSECSr RSTKr RMBr RSHr BLr FKO FKi FKa kF FBND DTO kD DBND jD DIMG D_f_res D_t_f D_d_res D_t_d).
  }
  clear D_f_res D_t_f D_d_res D_t_d D_t_res.
  pose proof EK as EK0. pose proof ES as ES0. pose proof DK as DK0.
  rewrite EKE in EK, ES, DK. cbn [ek_pre] in EK.
  destruct EK as (FULLr & SBr & CRr & CHr & LCHr & CNTr' & NTHr & IXSr & STSr' & HBr & BJr & SBPr & B0r & BL1r & DTBr & DTLr & DBLr & DHBr & DHLr & RBr).
  box DTBr. box DTLr. box DBLr. box DHBr. box DHLr.
  pose proof ES as ES1. cbn [ek_seps] in ES1. destruct ES1 as (SB1r & SB2r & SB3r & SLr).
  assert (DHL24 : hm + 24 <= qlast L (q_loc Q1) \/ qlast L (q_loc Q1) + 8192 <= hm).
  { destruct (a_qloc st_r); [destruct FULLr as [_ E0]; rewrite E0; right; generalize HM0'; clear; intros HB; pose proof (ablk_lin _ _ HB) as (HB1 & HB2 & HB3 & HB4); unfold AIMG_HI in HB1; lia | exact (proj1 (SLr eq_refl))]. }    
  box SB1r. box DHL24.
  assert (NBr : 0 <= Z.of_nat (length (a_qloc st_r)) < 2^62) by (rewrite QLr; change (a_qloc st1) with (a_qloc st); generalize LLB NC; clear; unfold Q_BATCH_BYTES; intros; lia).
  assert (QB0r : 0 <= a_qloc_bytes st_r) by (rewrite QBr; change (a_qloc_bytes st1) with (a_qloc_bytes st); generalize LLB; clear; unfold Q_BATCH_BYTES; intros; lia).
   
  eapply implF_evtF.
  { lazymatch type of EKE with _ = EkNew ?fu ?nx ?bs ?cn ?mx ?cz ?sj0 ?ix ?chs ?sb ?bb ?hs0 =>
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_afree_icptRC.free_from_refill_torec_spec DI L fu g RNG' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m'
                (al_t L) hm n b1 cx lo (Z.of_nat (length (a_qloc st_r))) (qfirst L (q_loc Q1)) (qlast L (q_loc Q1)) (a_qloc_bytes st_r)
                nx bs cn sb id bb mx cz sj0 ix sjr tb1 chs hs0 junk2 j0 trt)
    end.
    all: try lazymatch goal with
         | |- stk _ _ _ _ => first [exact STr | exact IAS1]
         | |- ablk _ (_ + 16 + rup _ 8) => first [assumption | exact HM0x | (try subst hm; eapply ablk_sub; [exact MLO| clear; lia| clear -NMS MSB MSAL N6 NB; unfold rup; Z.div_mod_to_equations; lia])]    
         | |- mem_inv _ _ => exact MIr
         | |- ADEPOT _ _ _ => exact HDr
         | |- u64arr _ _ (_ + 2800) _ => exact STATSr
         | |- u64arr _ _ _ _ => first [exact TB1 | exact CHr]
         | |- if _ then _ else _ => exact FULLr
         | |- forall j, _ -> bytes_at _ _ _ _ => exact IAM2
         | |- ek_seps _ _ _ _ => exact ES
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_afreeC_iface.dk_preC _ _ _ _ _ _ _ _ => exact DK
         | |- dk_seps _ _ _ => exact DS
         | |- rw_cells _ _ _ [C1 _; C1 _; C2 _; C4 _; C8 _] => exact HD1
         | |- rw_cells _ _ (shad _) _ => exact SH1
         | |- rw_cells _ _ (aq_tcache _) _ => exact QCr
         | |- rw_cells _ _ (_ + 80) _ => exact QCr
         | |- rw_cells _ _ (_ + 2128) _ => exact CRr
         | |- rw_cells _ _ (_ + 2784) _ => exact STSr'
         | |- rw_cells _ _ (_ + 3168) _ => exact UNWr
         | |- rw_cells _ _ (_ + -72) _ => exact FRS1
         | |- rw_cells _ _ (_ + -2128) _ => exact SS1
         | |- rw_cells _ _ (_ + -2208) _ => exact FRP1
         | |- rw_cells _ _ (_ + -2272) _ => exact FRE1
         | |- rw_cells _ _ (_ + 16) [C8 _] => exact FC1
         | |- rw_cells _ _ _ [C8 _; C8 _; C8 _] => exact QKr
         | |- nth_error _ _ = _ => exact NTHr
         | |- @eq Z _ _ => exact HBr
         | |- ex _ => exact BJr
         | |- _ + 24 <= al_t _ \/ _ => ub SC_t; clear -Y MSB; subst hm; lia
         | |- _ \/ _ => first [unboxed DTBr | unboxed DTLr | unboxed DBLr | unboxed SB1r | unboxed DHL24 | unboxed DL7 | unboxed DL8]
         | |- rng _ (shad _) _ => rewrite SHE; eapply rng_sub; [exact RSHr| clear; lia| clear -SHL; lia]
         | |- rng _ _ 24 => subst hm; eapply rng_sub; [exact RMBr| clear; lia| clear -MSB; lia]
         | |- rng _ _ _ => first [assumption | eapply rng_sub; [exact RSTKr| clear; lia| clear -LO; lia]]
         | |- rng _ AddrAS.img_lo _ => exact RIMGr    
         end.
    all: try assumption.
    all: try (subst hm; unfold Q_MAX, Q_BATCH_BYTES; rewrite ?QLr, ?QBr; change (a_qloc st1) with (a_qloc st); change (a_qloc_bytes st1) with (a_qloc_bytes st);
              generalize NB N6 NMS NQM MLO ML1 ML3 KAM KBM KEM KCM KDM MCE MAL MSAL RUP8 LO BOT SP47 STK1 STK2 STK3 TL1 TL2 TL3 TL4 DL1 DL2 DL3 DL4 DL5 DL6
                         B1 CX LLB NC NM LF64 LST64 RA4 IDR RUP; clear; intros; Z.div_mod_to_equations; lia).
    all: match goal with |- ?G => idtac "REMT" G end. }
  cbv beta. intros msf PF.
  assert (KM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA m (ms_mem msf)).
  { pose proof PF as KMf. hnf in KMf. repeat match type of KMf with exists _, _ => destruct KMf as [? KMf] end. cbv zeta in KMf.
    destruct KMf as (Ek & _ & WMk & _). rewrite Ek. cbn [ms_mem]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepFrameSA.imgsh_keep_of_wmono. eapply wmono_trans; [eapply wmono_trans; [exact WMf | exact WMr] | exact WMk]. }
  rewrite <- EKE in PF.
  pose proof ARm as ARm0. destruct ARm0 as [WFm _].
  assert (GD1 : g_drain (g_of L st_r Q1 (ek_delta ek n)) = true) by (rewrite ED; exact GD).
  assert (PF1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_afreeC_iface.free_torec_post DI L ek (g_of L st_r Q1 (ek_delta ek n)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                  (al_t L) hm n (Z.of_nat (length (a_qloc st_r))) (qfirst L (q_loc Q1)) (qlast L (q_loc Q1)) (a_qloc_bytes st_r)
                  b1 cx lo m' msf) by (rewrite ED; exact PF).
  assert (PDr : Permutation (sec_chunks_of st) (CSec mb ms n :: sec_chunks_of st_r)).
  { rewrite (sec_chunks_of_eq st1 st_r LIVEr QLr QGr). apply Permutation_sym. exact PD1. }
  assert (NOTLr : ~ sec_live st_r (CSec mb ms n)).
  { intros [q Hq]. destruct HS as (WFS & _). apply (sec_not_live_after L st _ p mb ms n st1 WFS (Permutation_refl _) LIVE eq_refl). exists q. rewrite <- LIVEr. exact Hq. }
  assert (RSCSr : RSEC (sec_chunks_of st) RNG') by (eapply RSEC_mono; [exact FPLE| exact RSECS]).
   
  pose proof (store_recRS DI AFK HL CI CI_OK L RNG' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m' st_r (lb_remove p LB) X' Q1
                (sec_chunks_of st) mb ms n b1 cx lo k24 stj' chunks
                ALO ARNGr ARr BLr FKr PDr RSCSr NOTLr NQM B1 B3 CX EAr NK NBk KK NIB JKb FSH CIN POSr GD1 QCX EK0 CEIL
                ltac:(generalize LO; clear; unfold AFREE_STACK; intros; lia) msf PF1) as RE.
   
  assert (HP' : aheap_pres CI (lb_remove p LB) (bv_unsigned sp) m m').
  { eapply aheap_pres_trans; [exact HPm|].
    eapply (aheap_pres_refill CI CI_OK CI_OK2 L st1 X (lb_remove p LB) sp (bv_unsigned sp + -2272) lo m1 m');
      [exact ALO | exact WFm | exact BLm | exact MUr | exact WMr | exact CEIL | generalize LO; clear; intros; lia | clear; lia]. }
   
  eapply implF_mono.
  { exact (rec_tail_keep DI AFK HL HDM CI CI_OK CI_OK2 HFM RECY L RNG' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB p lo m
             (st_after (st_enq st_r (CSec mb ms n))) msf (rec_entry_pres HP' RE) TP CEIL LOR RSTKr (st_after_qglob_ne st_r (CSec mb ms n) QCX)). }
  intros x RNGf msx HX. unfold epostF in HX |- *.
  destruct x; try exact I. destruct HX as ((FP & REST) & HKK).
  split; [split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_le_l; [exact FPLE| exact FP]| exact REST]| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA_trans _ _ _ KM HKK)].
Qed.

Theorem afree_recy_refillS : forall (L : alayout) (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (p : aptr) (A n lo : Z) (tr : list Z) (mb ms : Z)
    (K : astate -> bool -> AM astate),
  (forall s, enq_is_app s = false -> Q_CACHE < a_qloc_bytes (st_enq s (CSec mb ms n)) ->
     Q_MAX < a_qglob_bytes (st_enq s (CSec mb ms n)) + a_qloc_bytes (st_enq s (CSec mb ms n)) ->
     K (apop K_BATCH_CLASS s) true = recycle (st_after (st_enq s (CSec mb ms n))) Q_MIN (fun st3 => aret st3)) ->
  (a_live st) !! p = Some (CSec mb ms n) -> n <= Q_MAX ->
  enq_is_app st = false -> c_count (get_cls st K_BATCH_CLASS) = 0 ->
  Q_CACHE < a_qloc_bytes st + (n + 8192) -> Q_MAX < a_qglob_bytes st + (a_qloc_bytes st + (n + 8192)) ->
  AHEAP_P (AHQ DI ASEC_of AFK) L RNG st LB m -> In (HB p A n) LB ->
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 A ->
  aunw m L RNG lo AFREE_PC sp s0 ra tr ->
  bv_unsigned s0 <> bv_unsigned sp + 8 -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AFREE_PC ->
  bv_unsigned sp mod 16 = 0 ->
  rng RNG lo (bv_unsigned sp - lo) ->
  implS asegs RNG (aembed ATOP (cache_refill_tree (set_live (delete p (a_live st)) st) K_BATCH_CLASS K))
        (epostF (afree_post CI (AHEAP_P (AHQ DI ASEC_of AFK)) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB p lo m))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AFREE_SYM) fc None m (seg_rom asegs)).
Proof.
  intros. eapply implF_mono; [eapply afree_recy_refillS_keep; eassumption |].
  intros [|rk] RNGk msk HK; [exact I | exact (proj1 HK)].
Qed.
End S.
End CANSEC1.
