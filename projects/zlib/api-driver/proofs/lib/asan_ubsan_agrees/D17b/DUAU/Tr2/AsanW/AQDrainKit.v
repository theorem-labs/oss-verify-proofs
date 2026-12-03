(*                      (                  helper, owner          ;                   , the AInstanceF chain): D17b/DUAU/Tr2/AsanW/AQDrainKit.v =
   relabel_au r14 (                 , TOOLS         ) of the PLACED DUA r2 text                                 md5
   32b9fe53f03b817b9a187db942f6afcd: paths D17b.DUA.Tr2 -> D17b.DUAU.Tr2, AddrA -> AddrAU by name. REVIEW decisions: none (r14 printed no REVIEW line).
   Hand fixes: none.
   The walks are kernel-checked against the AU image by the cold build. The DUA text's own header follows. *)
(*                         (                             ; W4-freechain, handed over by                    ): D17b/DUA/Tr2/AsanW/AQDrainKit.v, the r2 port of         D17b/AsanW/AQDrainKit.v (md5                                 , 0 replay lines) by           's relabel_a1 + repath_a1 + declines_a1. By hand: nothing (relabel_a1 made no change). Statements otherwise as          *)
(* mmap-port (Q,                  REFACTOR): the shared pieces of the drain branch of the four store theorems (AFreeStore,
   AFreeStoreR, ASF_store, ASF_storeR) and of the store_rec theorems. After Drain's transfer the quarantine's
   representation is rebuilt from the cells: the local cache is empty, the global cache holds the old global batches
   (the last one relinked to the old local list) followed by the local ones. The pieces are parameterised by the
   recycle mutex byte (0: Drain returned; 1: Drain took the recycle mutex and jumps to Recycle) and by the bound on the
   state (ARepQ.qnum, or ARecycleS.qnumR on the recycle branch). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg ABase ABytes ARep ARepQ ARepFrame AHeapP AKit ARepQP AFreeRep ARecycleS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

(** ARepQ.aquar_glob_const with the recycle mutex byte [mb] *)
Definition aquar_glob_const_mb (mb : Z) (m : amem) : Prop :=
     rw_cells asegs m AQ_MAX [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64 Q_CACHE)]
  /\ rw_cells asegs m AQ_MUTEX [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 mb); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)].

(** ARepQ.AQUAR_at with the recycle mutex byte [mb] and the bound [B] *)
Definition AQUAR_mb (mb : Z) (B : astate -> Prop) (L : alayout) (st : astate) (X : aconc) (Q : qconc) (m : amem) : Prop :=
     aquar_glob_const_mb mb m
  /\ aqcache L m (aq_tcache L) (a_qloc st) (q_loc Q) (a_qloc_bytes st)
  /\ aqcache L m AQ_GCACHE (a_qglob st) (q_glob Q) (a_qglob_bytes st)
  /\ aintal (q_ia Q) m
  /\ qcoupled L st X Q
  /\ B st.

Lemma AQUAR_mb_at : forall L st X Q m, AQUAR_mb 0 qnum L st X Q m = AQUAR_at L st X Q m.
Proof. reflexivity. Qed.

Lemma AQUAR_mb_r : forall L st X Q m, AQUAR_mb 1 qnumR L st X Q m = AQUARr_at L st X Q m.
Proof. reflexivity. Qed.

Lemma abatch_addr_inj : forall L k1 k2, abatch_addr L k1 = abatch_addr L k2 -> k1 = k2.
Proof. intros L k1 k2 E. unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. lia. Qed.

Lemma nodup_map_inj_Z : forall (f : Z -> Z) (l : list Z), (forall a b, f a = f b -> a = b) -> List.NoDup l -> List.NoDup (map f l).
Proof.
  intros f l INJ ND. induction ND as [|x l NI ND IH]; cbn; constructor; [| exact IH].
  intros Hin. apply in_map_iff in Hin. destruct Hin as (y & Ey & Hy). apply INJ in Ey. subst y. contradiction.
Qed.

(** the global list's batch addresses are distinct when the coupling's batch slots are *)
Lemma qaddrs_nodup_r : forall L ql qg, List.NoDup (map qb_slot (ql ++ qg)) -> List.NoDup (qaddrs L qg).
Proof.
  intros L ql qg ND. rewrite map_app in ND. apply List.NoDup_app_remove_l in ND.
  unfold qaddrs. replace (map (fun q => abatch_addr L (qb_slot q)) qg) with (map (abatch_addr L) (map qb_slot qg)) by (rewrite map_map; reflexivity).
  apply nodup_map_inj_Z; [exact (abatch_addr_inj L) | exact ND].
Qed.

(** the old global batches after Drain's transfer: each batch's cells framed, except the last one's next word, which
    now points at [nx] (the old local list's first batch) *)
Lemma abatches_relink : forall (L : alayout) (W : list (Z * Z)) (m m' : amem) (gb : list abatch) (gq : list qbatchc) (nx : Z),
  munch W m m' -> wmono asegs m m' -> length gq = length gb ->
  abatches_to L m gb gq 0 -> List.NoDup (qaddrs L gq) ->
  (forall q, In q gq -> abatch_addr L (qb_slot q) <> qlast L gq -> disjoint_from W (abatch_addr L (qb_slot q)) Q_BATCH_BYTES) ->
  (gq <> [] -> forall A8 kk, qlast L gq + 8 <= A8 -> A8 + kk <= qlast L gq + Q_BATCH_BYTES -> 0 <= kk -> disjoint_from W A8 kk) ->
  (gq <> [] -> rw_cells asegs m' (qlast L gq) [C8 (Z_to_bv 64 nx)]) ->
  abatches_to L m' gb gq nx.
Proof.
  intros L W m m' gb gq nx MU WM LN AB ND FR FRz GLN.
  destruct gb as [|b0 gb0] eqn:GB0.
  - destruct gq; [exact I| cbn in LN; discriminate].
  - rewrite <- GB0 in *.
    assert (GNE : gb <> []) by (rewrite GB0; discriminate).
    assert (QG : gb = removelast gb ++ [List.last gb (mkABatch 0 0 [])]) by (apply app_removelast_last; exact GNE).
    assert (QNE : gq <> []) by (destruct gq; [rewrite GB0 in LN; cbn in LN; discriminate| discriminate]).
    assert (QQg : gq = removelast gq ++ [List.last gq (mkQB 0 [])]) by (apply app_removelast_last; exact QNE).
    specialize (FRz QNE). specialize (GLN QNE).
    set (lg := removelast gb) in *. set (blg := List.last gb (mkABatch 0 0 [])) in *.
    set (qg := removelast gq) in *. set (qgz := List.last gq (mkQB 0 [])) in *.
    assert (LNg : length qg = length lg) by (rewrite QQg, QG, !length_app in LN; cbn in LN; clear -LN; lia).
    assert (QGLST : qlast L gq = abatch_addr L (qb_slot qgz)) by (rewrite QQg; apply qlast_app1).
    rewrite QGLST in GLN, FRz, FR. unfold Q_BATCH_BYTES in FRz.
    rewrite QQg, qaddrs_app in ND. cbn [qaddrs map] in ND.
    rewrite QG, QQg in AB. apply abatches_to_app in AB; [| exact LNg]. destruct AB as [ABg ABgz].
    cbn [abatches_to qaddrs map hd] in ABgz. destruct ABgz as [(Y1 & Y2 & Y3 & Y4 & Y5 & Y6) _].
    rewrite QG, QQg. apply abatches_to_app; [exact LNg|]. split.
    + cbn [qaddrs map hd]. eapply abatches_to_frame; [exact MU | exact WM | exact ABg |].
      intros q Hq. apply FR; [rewrite QQg; apply in_or_app; left; exact Hq|].
      intros E. apply (List.NoDup_remove_2 _ _ _ ND). rewrite app_nil_r, <- E.
      unfold qaddrs. apply in_map_iff. exists q. split; [reflexivity| exact Hq].
    + cbn [abatches_to]. split; [| exact I].
      unfold abatch_cells. cbv zeta.
      pose proof Y1 as Y1'. rw_split Y1' 1%nat YN YR.
      eapply cells_frame in YR; [| exact MU | exact WM | cbn [cells_size csize Nat.add]; apply FRz; clear; lia].
      rw_join GLN YR YH.
      split; [exact YH|]. split; [| split; [| split; [exact Y4| split; [exact Y5| exact Y6]]]].
      * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u64arr_frame; [exact Y2 | exact MU | exact WM |]. rewrite length_map, qhdrs_length by exact Y5. rewrite <- Y4.
        apply FRz; unfold Q_BATCH in Y6; clear -Y6; lia.
      * eapply junk_frame; [exact Y3 | exact MU | exact WM |]. intros Hp. apply FRz; unfold Q_BATCH, Q_BATCH_BYTES in *; clear -Y6 Hp; lia.
Qed.

(** the quarantine after Drain's transfer, from the cells: the local cache empty, the global cache = old global ++ old
    local, the coupling carried over (AFreeRep.qcoupled_drain), at mutex byte [mb] and bound [B]. [s] is the state
    before the transfer (after the enqueue), [Q] its coupling, [s'] the state after it *)
Lemma aquar_drain : forall (mb : Z) (B : astate -> Prop) (L : alayout) (s s' : astate) (X : aconc) (Q : qconc) (m : amem),
  a_qloc s' = [] -> a_qloc_bytes s' = 0 -> a_qglob s' = a_qglob s ++ a_qloc s -> a_qglob_bytes s' = a_qglob_bytes s + a_qloc_bytes s ->
  length (q_glob Q) = length (a_qglob s) ->
  aquar_glob_const_mb mb m ->
  rw_cells asegs m (aq_tcache L) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ->
  rw_cells asegs m AQ_GCACHE [C8 (Z_to_bv 64 (Z.of_nat (length (a_qglob s ++ a_qloc s)))); C8 (Z_to_bv 64 (qfirst L (q_glob Q ++ q_loc Q)));
                              C8 (Z_to_bv 64 (qlast L (q_glob Q ++ q_loc Q))); C8 (Z_to_bv 64 (a_qglob_bytes s + a_qloc_bytes s))] ->
  abatches_to L m (a_qglob s) (q_glob Q) (hd 0 (qaddrs L (q_loc Q))) -> abatches L m (a_qloc s) (q_loc Q) ->
  aintal (q_ia Q) m -> qcoupled L s X Q -> B s' ->
  AQUAR_mb mb B L s' X (mkQConc [] (q_glob Q ++ q_loc Q) (q_ia Q) (q_pend Q)) m.
Proof.
  intros mb B L s s' X Q m QL QB QG QGB LN2 KC TC GC ABG ABL IA CP NUM.
  pose proof (qcoupled_drain L s s' X Q (q_ia Q) CP QL QG) as CPD.
  unfold AQUAR_mb. cbn [q_loc q_glob q_ia].
  refine (conj KC (conj _ (conj _ (conj IA (conj CPD NUM))))).
  - rewrite QL, QB. split; [exact TC| exact I].
  - rewrite QG, QGB. split; [exact GC|]. unfold abatches. apply abatches_to_app; [exact LN2|]. split; [exact ABG| exact ABL].
Qed.

End CANSEC1.
