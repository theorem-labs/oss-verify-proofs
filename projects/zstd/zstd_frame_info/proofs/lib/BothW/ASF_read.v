(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.LibA Require Import ExecF ITreeA.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib Require Import BothW.BImg BothW.ABase BothW.ABytes BothW.AQConst BothW.ARep BothW.ARepQ BothW.ARepQP BothW.ARepFrame BothW.ARepKit BothW.ALayout BothW.AHeapP
     AsanW.AModelFacts AsanW.AFreeModel BothW.AFreeRep BothW.AFreeGeo BothW.F_afree_tail BothW.F_afree_icpt BothW.AFreeRead BothW.F_afreeC_iface.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Common Require Import RunDraw.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
Section VariantS.
Variables (H : aholes) (L : alayout) (st : astate) (X : aconc) (Q : qconc) (m : amem) (RNG : footprint) (hm n : Z).
Hypothesis ALO : alayout_ok L.
Hypothesis ARNG : arng L RNG st.
Hypothesis AR : AREP H L st X m.
Hypothesis AQ : AQUAR_at L st X Q m.
Hypothesis N1 : 1 <= n.
Hypothesis NQM : n <= Q_MAX.
Hypothesis HM0 : ablk hm (hm + 24).      (* [comment removed for export] *)
(* [comment removed for export] *)
Hypothesis HMSEP : forall kk, 0 <= kk < ndist st K_BATCH_CLASS -> hm + 24 <= abatch_addr L kk \/ abatch_addr L kk + 8192 <= hm.

#[using="H m AR"] Lemma WFS' : awf L st X. Proof. exact (proj1 AR). Qed.
#[using="m AQ"] Lemma CPS' : qcoupled L st X Q. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 AQ))))). Qed.
(* [comment removed for export] *)
#[using="H ALO ARNG AR AQ NQM HMSEP"] Lemma read_ek_appS : forall stj chunks k24,
  enq_is_app st = true ->
  let ek := ek_of L st X Q n k24 stj chunks in
  forall (maxc csz : word) (cnt24 : Z),
  rw_cells bsegs m (al_t L + 2128) [C4 (Z_to_bv 64 (c_count (get_cls st K_BATCH_CLASS))); C4 (Z_to_bv 64 (max_count st K_BATCH_CLASS));
                                     C8 (Z_to_bv 64 (if a_cinit st then size_of_class K_BATCH_CLASS else 0))] ->
  rw_cells bsegs m (al_t L + 2784) [C8 stj] ->
     ek_pre ek RNG (al_t L) (Z.of_nat (length (a_qloc st))) (qlast L (q_loc Q)) n hm m
  /\ ek_seps ek L hm (qlast L (q_loc Q))
  /\ ek_delta ek n = n /\ ek_b ek (qlast L (q_loc Q)) = qlast L (q_loc Q)
  /\ (exists l bl ql qz, a_qloc st = l ++ [bl] /\ q_loc Q = ql ++ [qz] /\ length ql = length l /\ b_count bl <> Q_BATCH
        /\ ek = EkAppend 0 (b_size bl) (b_count bl) (map (Z_to_bv 64) (qhdrs L (b_chunks bl) (qb_ks qz)))
                        (c_count (get_cls st K_BATCH_CLASS)) (Z_to_bv 64 (max_count st K_BATCH_CLASS))
                        (Z_to_bv 64 (if a_cinit st then size_of_class K_BATCH_CLASS else 0)) stj).
Proof.
  intros stj chunks k24 EA ek maxc csz cnt24 CR STS. subst ek. unfold ek_of. rewrite EA. cbv zeta.
  pose proof CPS' as CP0. destruct CP0 as (LN1 & LN2 & _ & _ & ND2 & _).
  destruct AQ as (GC & [QC ABL] & GL & IA & _ & NUM). destruct NUM as (NB1 & NB2 & NF & NC & NM).
  (* [comment removed for export] *)
  pose proof EA as EA0. unfold enq_is_app in EA0.
  destruct (rev (a_qloc st)) as [|blr rl] eqn:RV; [discriminate|].
  assert (QL : a_qloc st = rev rl ++ [blr]) by (rewrite <- (rev_involutive (a_qloc st)), RV; reflexivity).
  destruct (Z.eqb_spec (b_count blr) Q_BATCH) as [|NFULL]; [discriminate|]. clear EA0.
  set (l := rev rl) in *. set (bl := blr) in *.
  Local Ltac2 Set LiaHints.tbl := fun () => "00:0>17383744994.8126081781553.4927554473184.5 30120740296.8135221494026.8138456419895.474107525985.54 44097281513.8153519168914.8161896002731.8100000G00S00W00j01K01T01`02<02O02eS3LN13LN22Z52LQ3LNl3SZ1S3LN13LN22LQS2DHS3LN13LN22Z52LQ3LNlS3NQM3LN13LN22Z52NC2LQ3LNl2B03SZ2S3LN13LN2S3LN13LN22LQS3LN13LN22Z52Z65NFULL2LQ3LNlS3LN13LN22Z52LQ3LNlS3LN13LN22Z52LQ3LNl2B0".
assert (LQ : (0 < length (q_loc Q))%nat) by (rewrite LN1, QL, length_app; cbn; lia).
  destruct (q_loc Q) as [|q0 qs0] eqn:QQ0; [cbn in LQ; lia|]. rewrite <- QQ0 in *.
  assert (QQ : q_loc Q = removelast (q_loc Q) ++ [List.last (q_loc Q) dummy_qb]).
  { apply app_removelast_last. rewrite QQ0. discriminate. }
  set (ql := removelast (q_loc Q)) in *. set (qz := List.last (q_loc Q) dummy_qb) in *.
  assert (LNl : length ql = length l) by (rewrite QQ, QL, !length_app in LN1; cbn in LN1; lia).
  rewrite QL, last_app1.
  (* [comment removed for export] *)
  unfold abatches in ABL. rewrite QL, QQ in ABL. apply abatches_to_app in ABL; [| exact LNl]. destruct ABL as [ABl ABz].
  cbn [abatches_to qaddrs map hd] in ABz. destruct ABz as [(Z1 & Z2 & Z3 & Z4 & Z5 & Z6) _].
  assert (QLST : qlast L (q_loc Q) = abatch_addr L (qb_slot qz)) by (rewrite QQ; apply qlast_app1).
  (* [comment removed for export] *)
  assert (INz : In qz (q_loc Q ++ q_glob Q)) by (apply in_or_app; left; rewrite QQ; apply in_or_app; right; left; reflexivity).
  pose proof (bslot_range L st X Q WFS' CPS' qz INz) as KZ.
  pose proof (bslot_geo L st X ALO WFS' (qb_slot qz) KZ) as (B0 & B1 & BAL & BT & BN & BS & BR).
  destruct (bslot_busy L st X Q CPS' qz INz) as (yz & Hyz & Syz & Cyz & Kyz).
  pose proof (HMSEP (qb_slot qz) KZ) as DH.
  (* [comment removed for export] *)
  assert (INbl : In bl (a_qloc st ++ a_qglob st)) by (apply in_or_app; left; rewrite QL; apply in_or_app; right; left; reflexivity).
  pose proof (batches_bytes_In _ bl NF INbl) as [SZ1 _].
  assert (SZ2 : b_size bl <= a_qloc_bytes st).
  { rewrite NB1. apply Forall_app in NF. destruct NF as [NFl _]. exact (proj2 (batches_bytes_In _ bl NFl ltac:(rewrite QL; apply in_or_app; right; left; reflexivity))). }
  rewrite QLST. unfold fhm in *.
  split; [| split; [| split; [reflexivity| split; [reflexivity|]]]].
  - (* [comment removed for export] *)
    cbn [ek_pre]. unfold Q_BATCH, Q_BATCH_BYTES, Q_CACHE, Q_MAX in *.
    split; [rewrite ?QL, length_app; cbn; lia|]. split; [exact Z1|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [exact Z2|]. split; [rewrite length_map, qhdrs_length by exact Z5; rewrite Z4; lia|].
    split; [exact Z3|]. split; [exact B0|]. split; [exact B1|]. split; [exact BT|]. split; [generalize DH; clear; intros; lia|].
    split; [exact CR|]. split; [exact STS|]. apply BR. exact ARNG.
  - cbn [ek_seps]. split; [exact DH|]. split; [exact BN| exact BS].
  - exists l, bl, ql, qz. split; [first [exact QL| reflexivity]|]. split; [exact QQ|]. split; [exact LNl|]. split; [exact NFULL|]. reflexivity.
Qed. Local Ltac2 Set LiaHints.tbl := fun () => "".

(* [comment removed for export] *)
#[using="Type"] Lemma max_count_24S : max_count st K_BATCH_CLASS <= 2.
Proof. unfold max_count, max_cached. rewrite size_of_class_24. change (1024 / 8192) with 0. destruct (a_cinit st); lia. Qed.

#[using="rc H L X m AR"] Lemma cnt24_le16S : c_count (get_cls st K_BATCH_CLASS) <= 16.
Proof.
  pose proof max_count_24S as MC. pose proof WFS' as WF0. destruct WF0 as (_ & _ & _ & _ & _ & PERC & _).
  destruct (PERC K_BATCH_CLASS K24) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CNTB & _). Local Ltac2 Set LiaHints.tbl := fun () => "0010>64478269771.21000009S2MC4CNTB".
lia.
Qed. Local Ltac2 Set LiaHints.tbl := fun () => "".

#[using="H ALO ARNG AR AQ HM0 HMSEP"] Lemma read_ek_newS : forall stj,
  enq_is_app st = false -> 0 < c_count (get_cls st K_BATCH_CLASS) ->
  rw_cells bsegs m (al_t L + 2784) [C8 stj] ->
  exists k24 chunks, let ek := ek_of L st X Q n k24 stj chunks in
     ek_pre ek RNG (al_t L) (Z.of_nat (length (a_qloc st))) (qlast L (q_loc Q)) n hm m
  /\ ek_seps ek L hm (qlast L (q_loc Q))
  /\ ek_delta ek n = n + 8192 /\ ek_b ek (qlast L (q_loc Q)) = abatch_addr L k24
  /\ nth_error (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (c_count (get_cls st K_BATCH_CLASS) - 1)) = Some k24
  /\ busy_of X K_BATCH_CLASS k24 = None /\ 0 <= k24 < ndist st K_BATCH_CLASS
  /\ ~ In k24 (map qb_slot (q_loc Q ++ q_glob Q))
  /\ junk_at m (abatch_addr L k24) 8192 /\ fill_at m (shad (abatch_addr L k24)) (shlen 8192) 0xfa
  /\ a_cinit st = true
  /\ ((a_qloc st = [] /\ q_loc Q = [])
      \/ (exists l bl ql qz, a_qloc st = l ++ [bl] /\ q_loc Q = ql ++ [qz] /\ length ql = length l /\ b_count bl = Q_BATCH
            /\ qlast L (q_loc Q) = abatch_addr L (qb_slot qz) /\ 0 <= qb_slot qz < ndist st K_BATCH_CLASS /\ qb_slot qz <> k24))
  /\ ek = EkNew (match a_qloc st with [] => false | _ => true end) 0 (b_size (List.last (a_qloc st) dummy_batch))
               (c_count (get_cls st K_BATCH_CLASS)) (Z_to_bv 64 (max_count st K_BATCH_CLASS))
               (Z_to_bv 64 (if a_cinit st then size_of_class K_BATCH_CLASS else 0)) stj
               (Z_to_bv 64 (acompact K_BATCH_CLASS k24)) chunks (al_space_beg L) (abatch_addr L k24)
               (map (Z_to_bv 64) (qhdrs L (b_chunks (List.last (a_qloc st) dummy_batch)) (qb_ks (List.last (q_loc Q) dummy_qb)))).
Proof.
  intros stj EA POS STS.
  pose proof (ablk_lin _ _ HM0) as (HML1 & HML2 & HML3 & HML4). unfold AIMG_HI in HML1.   (* [comment removed for export] *)
  pose proof CPS' as CP0. destruct CP0 as (LN1 & LN2 & _ & _ & ND2 & BS & _).
  pose proof AQ as AQ0. destruct AQ0 as (GC & [QC ABL] & GL & IA & _ & NUM). destruct NUM as (NB1 & NB2 & NF & NC & NM).
  destruct (kit_cache_pop H L st X m K_BATCH_CLASS (c_count (get_cls st K_BATCH_CLASS)) AR K24 eq_refl POS)
    as (k24 & chunks & NK & NB & KK & CR & CH & LCH & NTH & JK & FSH).
  rewrite size_of_class_24 in JK, FSH.
  assert (CIN : a_cinit st = true).
  { pose proof max_count_24S as MC. pose proof WFS' as WF0. destruct WF0 as (_ & _ & _ & _ & _ & PERC & _).
    destruct (PERC K_BATCH_CLASS K24) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CNTB & _).
    unfold max_count in CNTB |- *. Local Ltac2 Set LiaHints.tbl := fun () => "00J0?13603613790.67 1695795422.68  17457910062.4  17623401202.10818928845742.1082349660814.67  27556570340.5  30120740296.11332512973749.68 38466999691.80 39211784724.1083929641732.73  39734619059.2  4107644610.84  42942248012.11347310395054.4  53519168914.1135403876400.113 5403876400.73  54963487554.11354963487554.73 59308579027.55 60914848865.5  68595451513.81 7325964862.69  9519687189.73  00000=00W00[01501L01Y01^02502L02Y03303C03D03[04H04M04d05N05j06E06V06l07107A07N07`S3LN13LN23LCHS3LN13LN22KK3LCH2B03SP12KBS2ZTS3LN13LN22Z52KK3LCH2LQ3LNlS3LN13LN22Z53LCH2LQ3LNlS3LN13LN23LCHS3DHLS3LN13LN22Z53LCH2LQ3LNlS3LN13LN23LCH2B03SP12KBS3LN13LN23LCHS3LN13LN22Z53LCH2LQ3LNl2KZS3LN13LN23LCH2B0SS3LN13LN23LCH2B03SP12LQS3LN13LN22Z52NC3LCH2B03SP12LQ3LNl3Z0'3SZ13SZ2S3DHBS3LN13LN22Z53LCH2LQ3LNlS3LN13LN22Z53LCH2B03SP13IX13IX22LQ3LNl3Z0'S3LN13LN23LCH2B03SP13IX13IX2S3LN13LN22Z53LCH3SP12LQ3LNlS3LN13LN23LCH3SP1S3POS3LN13LN23LCH4CNTBS3DBLS3LN13LN23LCH2LQS3LN13LN23LCHS4HML13LN13LN23LCH".
destruct (a_cinit st); [reflexivity| exfalso; lia]. }
  exists k24, chunks. cbv zeta. unfold ek_of. rewrite EA. cbv zeta.
  (* [comment removed for export] *)
  assert (NIB : ~ In k24 (map qb_slot (q_loc Q ++ q_glob Q))).
  { intros Hin. apply (BS k24) in Hin. destruct Hin as (y & Hy & Sy & Cy & Ky).
    enough (E : busy_of X K_BATCH_CLASS k24 <> None) by (apply E; exact NB).
    intros E. unfold busy_of in E. destruct (List.find _ _) eqn:FE; [discriminate|].
    apply (List.find_none _ _ FE) in Hy. rewrite Cy, Ky, !Z.eqb_refl in Hy. discriminate. }
  (* [comment removed for export] *)
  pose proof (bslot_geo L st X ALO WFS' k24 KK) as (B0 & B1 & BAL & BT & BN & BSR & BR).
  pose proof (HMSEP k24 KK) as DHB.
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  destruct AR as (_ & _ & INST & _). destruct INST as (I32 & _).
  replace (acache_addr L K_BATCH_CLASS) with (al_t L + 2128) in CR, CH by (unfold acache_addr, K_BATCH_CLASS; lia).
  replace (al_t L + 2128 + 16) with (al_t L + 2128 + 16) in CH by lia.
  assert (IXS : bv_unsigned (Z_to_bv 64 (acompact K_BATCH_CLASS k24)) = k24 * 512 /\ k24 * 512 < 2^32).
  { unfold acompact. rewrite size_of_class_24. change (8192 / 16) with 512.
    assert (KB : k24 < 2^19).
    { pose proof (slot_geo L st X K_BATCH_CLASS k24 ALO WFS' K24 KK) as (_ & _ & _ & SG1 & SG2 & SG3 & SG4 & _).
      rewrite size_of_class_24 in SG2. unfold aslot_addr, K_FREEARR_OFF in *. rewrite size_of_class_24 in SG2. generalize SG1 SG2 SG3 SG4 KK. clear. intros. nia. }
    rewrite unsigned_lit by lia. lia. }
  destruct IXS as [IX1 IX2].
  assert (HBq : abatch_addr L k24 = al_space_beg L + 24 * 2 ^ 32 + 16 * bv_unsigned (Z_to_bv 64 (acompact K_BATCH_CLASS k24))).
  { rewrite IX1. unfold abatch_addr, aslot_addr, aregion. rewrite size_of_class_24. unfold K_REGION, K_BATCH_CLASS. lia. }
  (* [comment removed for export] *)
  pose proof EA as EA0. unfold enq_is_app in EA0.
  destruct (a_qloc st) as [|b0 bs0] eqn:QL0.
  - (* [comment removed for export] *)
    assert (QQ0 : q_loc Q = []) by (destruct (q_loc Q); [reflexivity| cbn in LN1; discriminate]).
    rewrite QQ0. cbn [qlast last qaddrs map List.last b_chunks qb_ks qhdrs dummy_batch dummy_qb b_size length Z.of_nat].
    unfold fhm in *.
    split; [| split; [| split; [reflexivity| split; [reflexivity|]]]].
    + cbn [ek_pre]. atop_facts. rewrite CIN.
      split; [split; reflexivity|]. split; [exact I32|]. split; [rewrite ?CIN in CR; exact CR|]. split; [exact CH|]. split; [exact LCH|].
      split; [split; [exact POS| exact cnt24_le16S]|]. split; [exact NTH|]. split; [lia|]. split; [exact STS|].
      split; [exact HBq|]. split; [exact JK|]. split; [lia|]. split; [exact B0|]. split; [exact B1|].
      split; [exact BT|]. split; [generalize (proj1 (alayout_t L ALO)); clear; intros; lia|]. split; [lia|].
      split; [generalize DHB; clear; intros; lia|]. split; [lia|]. apply BR. exact ARNG.
    + cbn [ek_seps]. split; [exact DHB|]. split; [exact BN|]. split; [exact BSR|]. intros; discriminate.
    + split; [exact NK|]. split; [exact NB|]. split; [exact KK|]. split; [rewrite QQ0 in NIB; exact NIB|]. split; [exact JK|]. split; [exact FSH|].
      split; [exact CIN|]. split; [left; split; [reflexivity| first [exact QQ0| reflexivity]]|]. rewrite CIN. reflexivity.
  - (* [comment removed for export] *)
    rewrite <- QL0 in *.
    destruct (rev (a_qloc st)) as [|blr rl] eqn:RV; [exfalso; rewrite <- (rev_involutive (a_qloc st)), RV in QL0; discriminate|].
    assert (QL : a_qloc st = rev rl ++ [blr]) by (rewrite <- (rev_involutive (a_qloc st)), RV; reflexivity).
    destruct (Z.eqb_spec (b_count blr) Q_BATCH) as [FULL|]; [| discriminate]. clear EA0.
    set (l := rev rl) in *. set (bl := blr) in *.
    assert (LQ : (0 < length (q_loc Q))%nat) by (rewrite LN1, QL, length_app; cbn; lia).
    assert (QQ : q_loc Q = removelast (q_loc Q) ++ [List.last (q_loc Q) dummy_qb]).
    { apply app_removelast_last. destruct (q_loc Q); [cbn in LQ; lia| discriminate]. }
    set (ql := removelast (q_loc Q)) in *. set (qz := List.last (q_loc Q) dummy_qb) in *.
    assert (LNl : length ql = length l) by (rewrite QQ, QL, !length_app in LN1; cbn in LN1; lia).
    unfold abatches in ABL. rewrite QL, QQ in ABL. apply abatches_to_app in ABL; [| exact LNl]. destruct ABL as [ABl ABz].
    cbn [abatches_to qaddrs map hd] in ABz. destruct ABz as [(Z1 & Z2 & Z3 & Z4 & Z5 & Z6) _].
    assert (QLST : qlast L (q_loc Q) = abatch_addr L (qb_slot qz)) by (rewrite QQ; apply qlast_app1).
    assert (INz : In qz (q_loc Q ++ q_glob Q)) by (apply in_or_app; left; rewrite QQ; apply in_or_app; right; left; reflexivity).
    pose proof (bslot_range L st X Q WFS' CPS' qz INz) as KZ.
    pose proof (bslot_geo L st X ALO WFS' (qb_slot qz) KZ) as (Z0' & Z1' & ZAL & ZT & ZN & ZS & ZR).
    destruct (bslot_busy L st X Q CPS' qz INz) as (yz & Hyz & Syz & Cyz & Kyz).
    pose proof (HMSEP (qb_slot qz) KZ) as DHL.
    assert (NEz : qb_slot qz <> k24) by (intros E; apply NIB; rewrite <- E; apply in_map; exact INz).
    pose proof (slots_disjoint L K_BATCH_CLASS (qb_slot qz) k24 ltac:(lia) ltac:(lia) NEz ltac:(rewrite size_of_class_24; lia)) as DBL.
    rewrite size_of_class_24 in DBL.
    assert (INbl : In bl (a_qloc st ++ a_qglob st)) by (apply in_or_app; left; rewrite QL; apply in_or_app; right; left; reflexivity).
    pose proof (batches_bytes_In _ bl NF INbl) as [SZ1 _].
    assert (SZ2 : b_size bl <= a_qloc_bytes st).
    { rewrite NB1. apply Forall_app in NF. destruct NF as [NFl _]. exact (proj2 (batches_bytes_In _ bl NFl ltac:(rewrite QL; apply in_or_app; right; left; reflexivity))). }
    assert (LST : List.last (a_qloc st) dummy_batch = bl) by (rewrite QL; apply last_app1).
    rewrite QLST, !LST. fold qz. unfold fhm in *.
    split; [| split; [| split; [reflexivity| split; [reflexivity|]]]].
    + cbn [ek_pre]. unfold Q_CACHE, Q_BATCH, Q_BATCH_BYTES in *. rewrite CIN.
      split.
      { split; [rewrite QL, length_app; cbn; lia|]. split; [rewrite <- FULL; exact Z1|]. split; [lia|]. split; [lia|]. split; [exact Z0'|]. split; [exact Z1'|].
        split; [exact Z2|]. split; [rewrite length_map, qhdrs_length by exact Z5; apply Nat2Z.inj; rewrite <- Z4, FULL; reflexivity|]. apply ZR. exact ARNG. }
      split; [exact I32|]. split; [rewrite ?CIN in CR; exact CR|]. split; [exact CH|]. split; [exact LCH|].
      split; [split; [exact POS| exact cnt24_le16S]|]. split; [exact NTH|]. split; [lia|]. split; [exact STS|].
      split; [exact HBq|]. split; [exact JK|]. split; [lia|]. split; [exact B0|]. split; [exact B1|].
      split; [exact BT|]. split; [clear -ZT; lia|]. split; [generalize DBL; clear; unfold abatch_addr; intros; lia|].
      split; [generalize DHB; clear; intros; lia|]. split; [generalize DHL; clear; intros; lia|]. apply BR. exact ARNG.
    + cbn [ek_seps]. split; [exact DHB|]. split; [exact BN|]. split; [exact BSR|]. intros _. split; [exact DHL|]. split; [exact ZN| exact ZS].
    + split; [exact NK|]. split; [exact NB|]. split; [exact KK|]. split; [exact NIB|]. split; [exact JK|]. split; [exact FSH|]. split; [exact CIN|].
      split; [right; exists l, bl, ql, qz; repeat (split; [first [assumption| reflexivity]|]); exact NEz|].
      rewrite CIN. reflexivity.
Qed. Local Ltac2 Set LiaHints.tbl := fun () => "".

(* [comment removed for export] *)
#[using="H X ALO ARNG AR AQ HM0 HMSEP"] Lemma read_lastS : enq_is_app st = false ->
  let lst := qlast L (q_loc Q) in
  let bl := List.last (a_qloc st) dummy_batch in
  let hs := map (Z_to_bv 64) (qhdrs L (b_chunks bl) (qb_ks (List.last (q_loc Q) dummy_qb))) in
     (if match a_qloc st with [] => false | _ :: _ => true end
      then 0 < Z.of_nat (length (a_qloc st))
           /\ rw_cells bsegs m lst [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (b_size bl)); C8 (Z_to_bv 64 1021)]
           /\ 0x10007fff8000 <= lst /\ lst + 8192 <= ATOP /\ u64arr bsegs m (lst + 24) hs /\ length hs = 1021%nat /\ rng RNG lst 8192
           /\ 0 <= b_size bl < 2^64
      else Z.of_nat (length (a_qloc st)) = 0 /\ lst = 0)
  /\ (al_t L + 4096 <= lst \/ lst + 8192 <= al_t L \/ lst = 0) /\ (hm + 24 <= lst \/ lst + 8192 <= hm)   (* [comment removed for export] *)
  /\ (al_nodes L + 1048576 <= lst \/ lst + 8192 <= al_nodes L) /\ (al_store L + 8388608 <= lst \/ lst + 8192 <= al_store L)
  /\ 0 <= lst < 2^64.
Proof.
  intros EA. cbv zeta.
  pose proof CPS' as CP0. destruct CP0 as (LN1 & LN2 & _ & _ & ND2 & BS & _).
  pose proof AQ as AQ0. destruct AQ0 as (GC & [QC ABL] & GL & IA & _ & NUM). destruct NUM as (NB1 & NB2 & NF & NC & NM).
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4).
  pose proof (ao_nodes L ALO) as ON. pose proof (ao_store L ALO) as OS. unfold aobj in ON, OS.
  pose proof EA as EA0. unfold enq_is_app in EA0.
  destruct (a_qloc st) as [|b0 bs0] eqn:QL0.
  - assert (QQ0 : q_loc Q = []) by (destruct (q_loc Q); [reflexivity| cbn in LN1; discriminate]).
    rewrite QQ0. cbn [qlast last qaddrs map length Z.of_nat]. unfold fhm in *.
    split; [split; reflexivity|]. generalize TL1 HM0 ON OS. clear. intros HA HB HC HD. pose proof (ablk_lin _ _ HB) as (HB1 & HB2 & HB3 & HB4). unfold sclr, iclr, KLS, AIMG_LO, AIMG_HI in *. Local Ltac2 Set LiaHints.tbl := fun () => "0090>16723496567.1217457910062.4 30120740296.8138466999691.503974629988.5  4107644610.54 42942248012.8156377108710.8168595451513.5100000;00?00R00[00`00l01N01l028S2HC2HD3HB1S2ZTS3LN13LN22Z52LQ3LNlS3LN13LN2S3DHLS3LN13LN22LQS3LN13LN22Z52NC2LQ3LNl3Z0'3SZ13SZ2S3LN13LN22Z52LQ3LNl3Z0'3Z1'2H0S3LN13LN22LQ".
lia.   (* [comment removed for export] *)
  - rewrite <- QL0 in *.
    destruct (rev (a_qloc st)) as [|blr rl] eqn:RV; [exfalso; rewrite <- (rev_involutive (a_qloc st)), RV in QL0; discriminate|].
    assert (QL : a_qloc st = rev rl ++ [blr]) by (rewrite <- (rev_involutive (a_qloc st)), RV; reflexivity).
    destruct (Z.eqb_spec (b_count blr) Q_BATCH) as [FULL|]; [| discriminate]. clear EA0.
    set (l := rev rl) in *. set (bl := blr) in *.
    assert (LQ : (0 < length (q_loc Q))%nat) by (rewrite LN1, QL, length_app; cbn; lia).
    assert (QQ : q_loc Q = removelast (q_loc Q) ++ [List.last (q_loc Q) dummy_qb]).
    { apply app_removelast_last. destruct (q_loc Q); [cbn in LQ; lia| discriminate]. }
    set (ql := removelast (q_loc Q)) in *. set (qz := List.last (q_loc Q) dummy_qb) in *.
    assert (LNl : length ql = length l) by (rewrite QQ, QL, !length_app in LN1; cbn in LN1; lia).
    unfold abatches in ABL. rewrite QL, QQ in ABL. apply abatches_to_app in ABL; [| exact LNl]. destruct ABL as [ABl ABz].
    cbn [abatches_to qaddrs map hd] in ABz. destruct ABz as [(Z1 & Z2 & Z3 & Z4 & Z5 & Z6) _].
    assert (QLST : qlast L (q_loc Q) = abatch_addr L (qb_slot qz)) by (rewrite QQ; apply qlast_app1).
    assert (INz : In qz (q_loc Q ++ q_glob Q)) by (apply in_or_app; left; rewrite QQ; apply in_or_app; right; left; reflexivity).
    pose proof (bslot_range L st X Q WFS' CPS' qz INz) as KZ.
    pose proof (bslot_geo L st X ALO WFS' (qb_slot qz) KZ) as (Z0' & Z1' & ZAL & ZT & ZN & ZS & ZR).
    destruct (bslot_busy L st X Q CPS' qz INz) as (yz & Hyz & Syz & Cyz & Kyz).
    pose proof (HMSEP (qb_slot qz) KZ) as DHL.
    assert (INbl : In bl (a_qloc st ++ a_qglob st)) by (apply in_or_app; left; rewrite QL; apply in_or_app; right; left; reflexivity).
    pose proof (batches_bytes_In _ bl NF INbl) as [SZ1 _].
    assert (SZ2 : b_size bl <= a_qloc_bytes st).
    { rewrite NB1. apply Forall_app in NF. destruct NF as [NFl _]. exact (proj2 (batches_bytes_In _ bl NFl ltac:(rewrite QL; apply in_or_app; right; left; reflexivity))). }
    assert (LST : List.last (a_qloc st) dummy_batch = bl) by (rewrite QL; apply last_app1).
    rewrite QLST, !LST. fold qz. unfold fhm, Q_CACHE, Q_BATCH, Q_BATCH_BYTES in *.
    split.
    + split; [rewrite QL, length_app; cbn; lia|]. split; [rewrite <- FULL; exact Z1|]. split; [exact Z0'|]. split; [exact Z1'|].
      split; [exact Z2|]. split; [rewrite length_map, qhdrs_length by exact Z5; apply Nat2Z.inj; rewrite <- Z4, FULL; reflexivity|].
      split; [apply ZR; exact ARNG| lia].
    + split; [clear -ZT; lia|]. split; [generalize DHL; clear; intros; lia|]. split; [exact ZN|]. split; [exact ZS| lia].
Qed. Local Ltac2 Set LiaHints.tbl := fun () => "".

(* [comment removed for export] *)
#[using="Type"] Lemma qfirst_casesS : forall qs, qfirst L qs = 0 \/ exists q, In q qs /\ qfirst L qs = abatch_addr L (qb_slot q).
Proof. intros [|q qs]; [left; reflexivity| right; exists q; split; [left; reflexivity| reflexivity]]. Qed.
#[using="Type"] Lemma qlast_casesS : forall qs, qlast L qs = 0 \/ exists q, In q qs /\ qlast L qs = abatch_addr L (qb_slot q).
Proof.
  intros qs. destruct qs as [|q0 qs0] eqn:E; [left; reflexivity| right]. rewrite <- E.
  assert (NE : qs <> []) by (subst; discriminate).
  exists (List.last qs dummy_qb). pose proof (app_removelast_last dummy_qb NE) as D. split.
  - rewrite D at 2. apply in_or_app. right. left. reflexivity.
  - rewrite D at 1. apply qlast_app1.
Qed.

#[using="H X ALO ARNG AR AQ HMSEP"] Lemma read_dkS : forall (eb delta : Z) (ek : enq_kind),
  0 <= delta ->
  (eb = qlast L (q_loc Q) \/ exists kk, eb = abatch_addr L kk /\ 0 <= kk < ndist st K_BATCH_CLASS /\ ~ In kk (map qb_slot (q_loc Q ++ q_glob Q))) ->
  (Q_CACHE < a_qloc_bytes st + delta -> a_qglob_bytes st + (a_qloc_bytes st + delta) <= Q_MAX) ->
  ek_b ek (qlast L (q_loc Q)) = eb ->
  let g := g_of L st Q delta in
     dk_pre ek g RNG (al_t L) (qlast L (q_loc Q)) hm (a_qloc_bytes st + delta) m
  /\ dk_seps g L hm
  /\ g_lst g = qlast L (q_glob Q) /\ dk_glst g (qlast L (q_loc Q)) = (if Q_CACHE <? a_qloc_bytes st + delta then qlast L (q_glob Q) else qlast L (q_loc Q)).
Proof.
  intros eb delta ek D0 EB NOREC EKB g. subst g. unfold g_of. cbv beta iota zeta delta [dk_pre dk_seps g_drain g_full g_nb g_fst g_lst g_qb g_nx dk_glst].
  pose proof CPS' as CP0. destruct CP0 as (LN1 & LN2 & _ & _ & ND2 & BS & _).
  pose proof AQ as AQ0. destruct AQ0 as ([QK MX] & [QC ABL] & [GC ABG] & IA & _ & NUM). destruct NUM as (NB1 & NB2 & NF & NC & NM).
  apply Forall_app in NF. destruct NF as [NFl NFg].
  pose proof (batches_bytes_lb _ NFg) as GLB0. rewrite <- NB2 in GLB0.
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4).
  (* [comment removed for export] *)
  assert (AB64 : forall q, In q (q_loc Q ++ q_glob Q) -> 0 <= abatch_addr L (qb_slot q) < 2^64).
  { intros q Hq. pose proof (bslot_geo L st X ALO WFS' (qb_slot q) (bslot_range L st X Q WFS' CPS' q Hq)) as (B0 & B1 & _). atop_facts. Local Ltac2 Set LiaHints.tbl := fun () => "00D0>18703868551.8218928845742.7918928845742.822222196628.79 2222196628.82 23594246186.5226824536632.592776615390.4  30120740296.7831107190854.5531401198848.534233294143.79 50493776900.7753519168914.4953519168914.5056059496286.4 56377108710.5258526899146.526410093513.53 68595451513.5400000C00S00c01601I01Z01f01j02:02C02O02b03503>03G03K03]03k04=04IS3LN13LN22LQ3LNg2KQS3LN13LN22LQ3LNgS3LN13LN22LQ3LNgS3LN13LN22LQ3LNg2KZS3LN13LN22LQ3LNg2KZS3LN13LN22NM4GLB0S3LN13LN22LQS2F6S3LN13LN22LQ3LNgS3LN13LN2S3LN13LN22GES2KK3LN13LN22LQ3LNgS3LN13LN22LQ3LNg2B0S3LN13LN2S3LN13LN2S2F6S3LN13LN22B02B12H0S3LN13LN24GLB0S5NOREC3LN13LN22LTS3LN13LN22LQ".
lia. }
  assert (GF64 : 0 <= qfirst L (q_glob Q) < 2^64).
  { destruct (qfirst_casesS (q_glob Q)) as [-> |(q & Hq & ->)]; [lia| apply AB64; apply in_or_app; right; exact Hq]. }
  assert (GL64 : 0 <= qlast L (q_glob Q) < 2^64).
  { destruct (qlast_casesS (q_glob Q)) as [-> |(q & Hq & ->)]; [lia| apply AB64; apply in_or_app; right; exact Hq]. }
  (* [comment removed for export] *)
  assert (GFULL : a_qglob st <> [] ->
      0 < Z.of_nat (length (a_qglob st))
   /\ rw_cells bsegs m (qlast L (q_glob Q)) [C8 (Z_to_bv 64 0)]
   /\ 0x10007fff8000 <= qlast L (q_glob Q) /\ qlast L (q_glob Q) + 8192 <= ATOP
   /\ (al_t L + 4096 <= qlast L (q_glob Q) \/ qlast L (q_glob Q) + 8192 <= al_t L)
   /\ (hm + 24 <= qlast L (q_glob Q) \/ qlast L (q_glob Q) + 8192 <= hm)
   /\ (qlast L (q_loc Q) + 8192 <= qlast L (q_glob Q) \/ qlast L (q_glob Q) + 8192 <= qlast L (q_loc Q))
   /\ (eb + 8192 <= qlast L (q_glob Q) \/ qlast L (q_glob Q) + 8192 <= eb)
   /\ (al_nodes L + 1048576 <= qlast L (q_glob Q) \/ qlast L (q_glob Q) + 8192 <= al_nodes L)
   /\ (al_store L + 8388608 <= qlast L (q_glob Q) \/ qlast L (q_glob Q) + 8192 <= al_store L)
   /\ rng RNG (qlast L (q_glob Q)) 8192).
  { intros GNE.
    assert (QG : a_qglob st = removelast (a_qglob st) ++ [List.last (a_qglob st) dummy_batch]) by (apply app_removelast_last; exact GNE).
    assert (LQ : (0 < length (q_glob Q))%nat) by (rewrite LN2; destruct (a_qglob st); [congruence| cbn; lia]).
    assert (QQ : q_glob Q = removelast (q_glob Q) ++ [List.last (q_glob Q) dummy_qb]).
    { apply app_removelast_last. destruct (q_glob Q); [cbn in LQ; lia| discriminate]. }
    set (lg := removelast (a_qglob st)) in *. set (blg := List.last (a_qglob st) dummy_batch) in *.
    set (qg := removelast (q_glob Q)) in *. set (qgz := List.last (q_glob Q) dummy_qb) in *.
    assert (LNg : length qg = length lg) by (rewrite QQ, QG, !length_app in LN2; cbn in LN2; lia).
    unfold abatches in ABG. rewrite QG, QQ in ABG. apply abatches_to_app in ABG; [| exact LNg]. destruct ABG as [_ ABz].
    cbn [abatches_to qaddrs map hd] in ABz. destruct ABz as [(Z1 & _) _].
    assert (QLST : qlast L (q_glob Q) = abatch_addr L (qb_slot qgz)) by (rewrite QQ; apply qlast_app1). rewrite QLST.
    assert (INz : In qgz (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; rewrite QQ; apply in_or_app; right; left; reflexivity).
    pose proof (bslot_range L st X Q WFS' CPS' qgz INz) as KZ.
    pose proof (bslot_geo L st X ALO WFS' (qb_slot qgz) KZ) as (B0 & B1 & BAL & BT & BN & BSR & BR).
    destruct (bslot_busy L st X Q CPS' qgz INz) as (yz & Hyz & Syz & Cyz & Kyz).
    pose proof (HMSEP (qb_slot qgz) KZ) as DH.
    (* [comment removed for export] *)
    assert (DL : qlast L (q_loc Q) + 8192 <= abatch_addr L (qb_slot qgz) \/ abatch_addr L (qb_slot qgz) + 8192 <= qlast L (q_loc Q)).
    { destruct (qlast_casesS (q_loc Q)) as [E0 |(q & Hq & Eq)]; [rewrite E0; left; lia| rewrite Eq].
      assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; left; exact Hq).
      pose proof (bslot_range L st X Q WFS' CPS' q INq) as KQ.
      assert (NEq : qb_slot q <> qb_slot qgz).
      { apply in_split in Hq. destruct Hq as (qs1 & qs2 & EQl).
        apply (bslots_nodup_split L st X Q CPS' qs1 q (qs2 ++ qg) qgz []). rewrite EQl, QQ. rewrite <- ?app_assoc. cbn [app]. rewrite <- ?app_assoc. reflexivity. }
      pose proof (slots_disjoint L K_BATCH_CLASS (qb_slot q) (qb_slot qgz) ltac:(lia) ltac:(lia) NEq ltac:(rewrite size_of_class_24; lia)) as DD.
      rewrite size_of_class_24 in DD. unfold abatch_addr. exact DD. }
    assert (DE : eb + 8192 <= abatch_addr L (qb_slot qgz) \/ abatch_addr L (qb_slot qgz) + 8192 <= eb).
    { destruct EB as [-> |(kk & -> & KK & NIK)]; [exact DL|].
      assert (NEq : kk <> qb_slot qgz) by (intros ->; apply NIK; apply in_map; exact INz).
      pose proof (slots_disjoint L K_BATCH_CLASS kk (qb_slot qgz) ltac:(lia) ltac:(lia) NEq ltac:(rewrite size_of_class_24; lia)) as DD.
      rewrite size_of_class_24 in DD. unfold abatch_addr. exact DD. }
    split; [rewrite QG, length_app; cbn; lia|].
    split; [pose proof Z1 as Z1'; rw_split Z1' 1%nat ZN ZR; exact ZN|].
    split; [exact B0|]. split; [exact B1|]. split; [exact BT|]. split; [exact DH|]. split; [exact DL|]. split; [exact DE|].
    split; [exact BN|]. split; [exact BSR|]. apply BR. exact ARNG. }
  (* [comment removed for export] *)
  unfold Q_CACHE, Q_MAX, Q_BATCH_BYTES in *.
  split; [| split; [| split; [reflexivity| reflexivity]]].
  - split; [exact MX|]. split; [exact GC|].
    split; [lia|]. split; [lia|]. split; [exact GF64|]. split; [exact GL64|].
    destruct (Z.ltb_spec 1048576 (a_qloc_bytes st + delta)) as [LT|GE]; [| lia].
    split; [exact LT|]. split; [lia|].
    destruct (a_qglob st) as [|bg lg0] eqn:QG0.
    + split; [reflexivity|]. assert (QQ0 : q_glob Q = []) by (destruct (q_glob Q); [reflexivity| cbn in LN2; discriminate]). rewrite QQ0. reflexivity.
    + rewrite <- QG0 in *. destruct (GFULL ltac:(rewrite QG0; discriminate)) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
      rewrite EKB. unfold fhm in *.
      split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|]. split; [exact F5|]. split; [generalize F6; clear; intros; lia|].
      split; [exact F7|]. split; [exact F8|]. exact F11.
  - intros DR FU. destruct (a_qglob st) as [|bg lg0] eqn:QG0; [discriminate|]. rewrite <- QG0 in *.
    destruct (GFULL ltac:(rewrite QG0; discriminate)) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
    unfold fhm in *. split; [generalize F6; clear; intros; lia|]. split; [exact F9| exact F10].
Qed. Local Ltac2 Set LiaHints.tbl := fun () => "".

(* [comment removed for export] *)
#[using="H X ALO ARNG AR AQ HMSEP"] Lemma read_dkSC : forall (eb delta : Z) (ek : enq_kind),
  0 <= delta -> delta <= Q_MAX + 8192 ->
  (eb = qlast L (q_loc Q) \/ exists kk, eb = abatch_addr L kk /\ 0 <= kk < ndist st K_BATCH_CLASS /\ ~ In kk (map qb_slot (q_loc Q ++ q_glob Q))) ->
  Q_CACHE < a_qloc_bytes st + delta -> Q_MAX < a_qglob_bytes st + (a_qloc_bytes st + delta) ->
  ek_b ek (qlast L (q_loc Q)) = eb ->
  let g := g_of L st Q delta in
     dk_preC ek g RNG (al_t L) (qlast L (q_loc Q)) hm (a_qloc_bytes st + delta) m
  /\ dk_seps g L hm
  /\ g_lst g = qlast L (q_glob Q) /\ dk_glst g (qlast L (q_loc Q)) = qlast L (q_glob Q) /\ g_drain g = true.
Proof.
  intros eb delta ek D0 DMAX EB REC1 REC2 EKB g. subst g. unfold g_of. cbv beta iota zeta delta [dk_preC dk_seps g_drain g_full g_nb g_fst g_lst g_qb g_nx dk_glst].
  pose proof CPS' as CP0. destruct CP0 as (LN1 & LN2 & _ & _ & ND2 & BS & _).
  pose proof AQ as AQ0. destruct AQ0 as ([QK MX] & [QC ABL] & [GC ABG] & IA & _ & NUM). destruct NUM as (NB1 & NB2 & NF & NC & NM).
  apply Forall_app in NF. destruct NF as [NFl NFg].
  pose proof (batches_bytes_lb _ NFg) as GLB0. rewrite <- NB2 in GLB0.
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4).
  (* [comment removed for export] *)
  assert (AB64 : forall q, In q (q_loc Q ++ q_glob Q) -> 0 <= abatch_addr L (qb_slot q) < 2^64).
  { intros q Hq. pose proof (bslot_geo L st X ALO WFS' (qb_slot q) (bslot_range L st X Q WFS' CPS' q Hq)) as (B0 & B1 & _). atop_facts. Local Ltac2 Set LiaHints.tbl := fun () => "00C0>18703868551.8418928845742.8118928845742.842222196628.81 2222196628.84 23594246186.5726824536632.612776615390.4  30120740296.8031107190854.574233294143.81 50493776900.7953519168914.5153519168914.5256059496286.4 56377108710.5458526899146.5766076581942.5768595451513.5600000C00S00c01601I01[01g01k02;02D02W02j03303<03@03R03`04604BS3LN13LN22LQ3LNg2KQS3LN13LN22LQ3LNgS3LN13LN22LQ3LNgS3LN13LN22LQ3LNg2KZS3LN13LN22LQ3LNg2KZS3LN13LN24GLB03NM'S3LN13LN22LQS2F6S3LN13LN22LQ3LNgS3LN13LN2S2KK3LN13LN22LQ3LNgS3LN13LN22LQ3LNg2B0S3LN13LN2S3LN13LN2S2F6S3LN13LN22B02B12H0S3LN13LN24GLB0S4DMAX3LN13LN23NC'3NM'S3LN13LN22LQ".
lia. }
  assert (GF64 : 0 <= qfirst L (q_glob Q) < 2^64).
  { destruct (qfirst_casesS (q_glob Q)) as [-> |(q & Hq & ->)]; [lia| apply AB64; apply in_or_app; right; exact Hq]. }
  assert (GL64 : 0 <= qlast L (q_glob Q) < 2^64).
  { destruct (qlast_casesS (q_glob Q)) as [-> |(q & Hq & ->)]; [lia| apply AB64; apply in_or_app; right; exact Hq]. }
  (* [comment removed for export] *)
  assert (GFULL : a_qglob st <> [] ->
      0 < Z.of_nat (length (a_qglob st))
   /\ rw_cells bsegs m (qlast L (q_glob Q)) [C8 (Z_to_bv 64 0)]
   /\ 0x10007fff8000 <= qlast L (q_glob Q) /\ qlast L (q_glob Q) + 8192 <= ATOP
   /\ (al_t L + 4096 <= qlast L (q_glob Q) \/ qlast L (q_glob Q) + 8192 <= al_t L)
   /\ (hm + 24 <= qlast L (q_glob Q) \/ qlast L (q_glob Q) + 8192 <= hm)
   /\ (qlast L (q_loc Q) + 8192 <= qlast L (q_glob Q) \/ qlast L (q_glob Q) + 8192 <= qlast L (q_loc Q))
   /\ (eb + 8192 <= qlast L (q_glob Q) \/ qlast L (q_glob Q) + 8192 <= eb)
   /\ (al_nodes L + 1048576 <= qlast L (q_glob Q) \/ qlast L (q_glob Q) + 8192 <= al_nodes L)
   /\ (al_store L + 8388608 <= qlast L (q_glob Q) \/ qlast L (q_glob Q) + 8192 <= al_store L)
   /\ rng RNG (qlast L (q_glob Q)) 8192).
  { intros GNE.
    assert (QG : a_qglob st = removelast (a_qglob st) ++ [List.last (a_qglob st) dummy_batch]) by (apply app_removelast_last; exact GNE).
    assert (LQ : (0 < length (q_glob Q))%nat) by (rewrite LN2; destruct (a_qglob st); [congruence| cbn; lia]).
    assert (QQ : q_glob Q = removelast (q_glob Q) ++ [List.last (q_glob Q) dummy_qb]).
    { apply app_removelast_last. destruct (q_glob Q); [cbn in LQ; lia| discriminate]. }
    set (lg := removelast (a_qglob st)) in *. set (blg := List.last (a_qglob st) dummy_batch) in *.
    set (qg := removelast (q_glob Q)) in *. set (qgz := List.last (q_glob Q) dummy_qb) in *.
    assert (LNg : length qg = length lg) by (rewrite QQ, QG, !length_app in LN2; cbn in LN2; lia).
    unfold abatches in ABG. rewrite QG, QQ in ABG. apply abatches_to_app in ABG; [| exact LNg]. destruct ABG as [_ ABz].
    cbn [abatches_to qaddrs map hd] in ABz. destruct ABz as [(Z1 & _) _].
    assert (QLST : qlast L (q_glob Q) = abatch_addr L (qb_slot qgz)) by (rewrite QQ; apply qlast_app1). rewrite QLST.
    assert (INz : In qgz (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; rewrite QQ; apply in_or_app; right; left; reflexivity).
    pose proof (bslot_range L st X Q WFS' CPS' qgz INz) as KZ.
    pose proof (bslot_geo L st X ALO WFS' (qb_slot qgz) KZ) as (B0 & B1 & BAL & BT & BN & BSR & BR).
    destruct (bslot_busy L st X Q CPS' qgz INz) as (yz & Hyz & Syz & Cyz & Kyz).
    pose proof (HMSEP (qb_slot qgz) KZ) as DH.
    (* [comment removed for export] *)
    assert (DL : qlast L (q_loc Q) + 8192 <= abatch_addr L (qb_slot qgz) \/ abatch_addr L (qb_slot qgz) + 8192 <= qlast L (q_loc Q)).
    { destruct (qlast_casesS (q_loc Q)) as [E0 |(q & Hq & Eq)]; [rewrite E0; left; lia| rewrite Eq].
      assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; left; exact Hq).
      pose proof (bslot_range L st X Q WFS' CPS' q INq) as KQ.
      assert (NEq : qb_slot q <> qb_slot qgz).
      { apply in_split in Hq. destruct Hq as (qs1 & qs2 & EQl).
        apply (bslots_nodup_split L st X Q CPS' qs1 q (qs2 ++ qg) qgz []). rewrite EQl, QQ. rewrite <- ?app_assoc. cbn [app]. rewrite <- ?app_assoc. reflexivity. }
      pose proof (slots_disjoint L K_BATCH_CLASS (qb_slot q) (qb_slot qgz) ltac:(lia) ltac:(lia) NEq ltac:(rewrite size_of_class_24; lia)) as DD.
      rewrite size_of_class_24 in DD. unfold abatch_addr. exact DD. }
    assert (DE : eb + 8192 <= abatch_addr L (qb_slot qgz) \/ abatch_addr L (qb_slot qgz) + 8192 <= eb).
    { destruct EB as [-> |(kk & -> & KK & NIK)]; [exact DL|].
      assert (NEq : kk <> qb_slot qgz) by (intros ->; apply NIK; apply in_map; exact INz).
      pose proof (slots_disjoint L K_BATCH_CLASS kk (qb_slot qgz) ltac:(lia) ltac:(lia) NEq ltac:(rewrite size_of_class_24; lia)) as DD.
      rewrite size_of_class_24 in DD. unfold abatch_addr. exact DD. }
    split; [rewrite QG, length_app; cbn; lia|].
    split; [pose proof Z1 as Z1'; rw_split Z1' 1%nat ZN ZR; exact ZN|].
    split; [exact B0|]. split; [exact B1|]. split; [exact BT|]. split; [exact DH|]. split; [exact DL|]. split; [exact DE|].
    split; [exact BN|]. split; [exact BSR|]. apply BR. exact ARNG. }
  (* [comment removed for export] *)
  pose proof NC as NC'. pose proof NM as NM'.
  unfold Q_CACHE, Q_MAX, Q_BATCH_BYTES in *.
  assert (GDT : (1048576 <? a_qloc_bytes st + delta) = true) by (apply Z.ltb_lt; exact REC1).
  rewrite GDT.
  split; [| split; [| split; [reflexivity| split; reflexivity]]].
  - split; [reflexivity|]. split; [exact MX|]. split; [exact GC|].
    split; [lia|]. split; [lia|]. split; [exact GF64|]. split; [exact GL64|].
    split; [exact REC1|]. split; [exact REC2|]. split; [lia|].
    destruct (a_qglob st) as [|bg lg0] eqn:QG0.
    + split; [reflexivity|]. assert (QQ0 : q_glob Q = []) by (destruct (q_glob Q); [reflexivity| cbn in LN2; discriminate]). rewrite QQ0. reflexivity.
    + rewrite <- QG0 in *. destruct (GFULL ltac:(rewrite QG0; discriminate)) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
      rewrite EKB. unfold fhm in *.
      split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|]. split; [exact F5|]. split; [generalize F6; clear; intros; lia|].
      split; [exact F7|]. split; [exact F8|]. exact F11.
  - intros _ FU. destruct (a_qglob st) as [|bg lg0] eqn:QG0; [discriminate|]. rewrite <- QG0 in *.
    destruct (GFULL ltac:(rewrite QG0; discriminate)) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
    unfold fhm in *. split; [generalize F6; clear; intros; lia|]. split; [exact F9| exact F10].
Qed. Local Ltac2 Set LiaHints.tbl := fun () => "".
End VariantS.
End CANSEC1.
