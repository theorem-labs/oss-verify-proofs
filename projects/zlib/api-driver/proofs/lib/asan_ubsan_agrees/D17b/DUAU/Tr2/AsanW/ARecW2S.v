(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ARecW2S.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                              (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                           (                     , bundle W5-recw2 of                           ; api r2          ASAN,
   pin         , lps         ): D17b/DUA/Tr2/AsanW/ARecW2S.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARecW2S
   = the r2 port of         D17b/AsanW/ARecW2S.v (replay 0) by           's relabel_a1 + repath_a1 (symbol plus offset; module
   moves D17b.AsanW -> D17b.DUA.Tr2.AsanW etc.); no decimal pre-pass (declines_a1: no image address in decimal; any decimal it lists is a size, kept). Names and statements are the 11-15 ones. *)
(*            (W2, Quarantine::Recycle;          ): the model's list facts for W2. S17 port (mmap-port,          ):
   the local statement copies are gone; W2 is stated against ARecycleS r8's rec_stmtA / dorec_stmtA, which are
   their texts token for token.
   - deq_q: dequeue_while over (batch, slot record) pairs; merge_bq's invariants: the bytes it extracts, and the
     slots / chunks / entries it keeps (as permutations). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr RunConst ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase ARep ARepQ AHeapP ASec ARecycleS ADorecS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrlSt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

(** ** dequeue_while over (batch, slot record) pairs *)
Fixpoint deq_q (l : list (abatch * qbatchc)) (bytes min_size : Z) {struct l}
    : list (abatch * qbatchc) * list (abatch * qbatchc) * Z :=
  match l with
  | [] => ([], [], bytes)
  | b :: l' => if min_size <? bytes
               then let '(t, r, b2) := deq_q l' (bytes - b_size (fst b)) min_size in (b :: t, r, b2)
               else ([], l, bytes)
  end.

Lemma deq_q_fst : forall l bytes min_size,
  let '(t, r, b2) := deq_q l bytes min_size in dequeue_while (map fst l) bytes min_size = (map fst t, map fst r, b2).
Proof.
  induction l as [|b l IH]; intros bytes min_size; cbn [deq_q dequeue_while map]; [reflexivity|].
  destruct (min_size <? bytes); [| reflexivity].
  specialize (IH (bytes - b_size (fst b)) min_size). destruct (deq_q l _ _) as [[t r] b2]. rewrite IH. reflexivity.
Qed.

Lemma deq_q_split : forall l bytes min_size,
  let '(t, r, b2) := deq_q l bytes min_size in t ++ r = l /\ b2 = bytes - batches_bytes (map fst t).
Proof.
  induction l as [|b l IH]; intros bytes min_size; cbn [deq_q]; [cbn; split; [reflexivity| lia]|].
  destruct (min_size <? bytes); [| cbn; split; [reflexivity| lia]].
  specialize (IH (bytes - b_size (fst b)) min_size). destruct (deq_q l _ _) as [[t r] b2]. destruct IH as [E1 E2].
  cbn [app map batches_bytes fold_right]. split; [rewrite E1; reflexivity|]. unfold batches_bytes in E2 |- *. cbn. lia.
Qed.

(** ** merge_bq's invariants *)
Definition qslots (l : list (abatch * qbatchc)) : list Z := map (fun p => qb_slot (snd p)) l.
Definition qchunks (l : list (abatch * qbatchc)) : list achunk := flat_map (fun p => b_chunks (fst p)) l.
Definition qents (l : list (abatch * qbatchc)) : list (achunk * Z) := flat_map (fun p => combine (b_chunks (fst p)) (qb_ks (snd p))) l.
Definition qok (p : abatch * qbatchc) : Prop :=
  length (qb_ks (snd p)) = length (b_chunks (fst p)) /\ Q_BATCH_BYTES <= b_size (fst p) /\ 0 <= b_count (fst p) <= Q_BATCH
  /\ b_count (fst p) = Z.of_nat (length (b_chunks (fst p))).

Lemma combine_app_eq : forall {A B} (a1 a2 : list A) (b1 b2 : list B), length a1 = length b1 ->
  combine (a1 ++ a2) (b1 ++ b2) = combine a1 b1 ++ combine a2 b2.
Proof.
  intros A B a1. induction a1 as [|x a1 IH]; intros a2 [|y b1] b2 E; cbn in *; try discriminate; [reflexivity|].
  f_equal. apply IH. lia.
Qed.
Lemma qslots_app : forall l1 l2, qslots (l1 ++ l2) = qslots l1 ++ qslots l2.
Proof. intros. unfold qslots. apply map_app. Qed.
Lemma qchunks_app : forall l1 l2, qchunks (l1 ++ l2) = qchunks l1 ++ qchunks l2.
Proof. intros. unfold qchunks. apply flat_map_app. Qed.
Lemma qents_app : forall l1 l2, qents (l1 ++ l2) = qents l1 ++ qents l2.
Proof. intros. unfold qents. apply flat_map_app. Qed.
Lemma qslots_cons : forall p l, qslots (p :: l) = qb_slot (snd p) :: qslots l. Proof. reflexivity. Qed.
Lemma qchunks_cons : forall p l, qchunks (p :: l) = b_chunks (fst p) ++ qchunks l. Proof. reflexivity. Qed.
Lemma qents_cons : forall p l, qents (p :: l) = combine (b_chunks (fst p)) (qb_ks (snd p)) ++ qents l. Proof. reflexivity. Qed.

Lemma merge_bq_inv : forall rest cur, qok cur -> Forall qok rest ->
  let '(l, ex, exb) := merge_bq cur rest in
     batches_bytes (map fst l) + exb = b_size (fst cur) + batches_bytes (map fst rest)
  /\ exb = batches_bytes (map fst ex)
  /\ Permutation (qslots (l ++ ex)) (qslots (cur :: rest))
  /\ Permutation (qchunks (l ++ ex)) (qchunks (cur :: rest))
  /\ Permutation (qents (l ++ ex)) (qents (cur :: rest))
  /\ Forall qok (l ++ ex).
Proof.
  induction rest as [|nx rest IH]; intros cur QC QR; cbn [merge_bq].
  - cbn [map batches_bytes fold_right app]. unfold batches_bytes. cbn [map fold_right].
    split; [lia|]. split; [reflexivity|]. split; [apply Permutation_refl|]. split; [apply Permutation_refl|].
    split; [apply Permutation_refl|]. constructor; [exact QC| constructor].
  - inversion QR as [| x l QN QR']; subst.
    destruct (Z.leb_spec (b_count (fst cur) + b_count (fst nx)) Q_BATCH) as [LE|GT].
    + set (cur' := (mkABatch (b_count (fst cur) + b_count (fst nx)) (b_size (fst cur) + (b_size (fst nx) - Q_BATCH_BYTES))
                       (b_chunks (fst nx) ++ b_chunks (fst cur)),
                    mkQB (qb_slot (snd cur)) (qb_ks (snd nx) ++ qb_ks (snd cur)))).
      assert (QC' : qok cur').
      { destruct QC as (C1 & C2 & C3 & C4). destruct QN as (N1 & N2 & N3 & N4). unfold qok, cur'. cbn [fst snd b_count b_size b_chunks qb_ks].
        rewrite !length_app. split; [lia|]. split; [lia|]. split; [lia|]. lia. }
      specialize (IH cur' QC' QR'). fold cur'. destruct (merge_bq cur' rest) as [[l ex] exb].
      destruct IH as (B1 & B2 & P1 & P2 & P3 & OK).
      split; [| split; [| split; [| split; [| split]]]].
      * unfold batches_bytes in *. cbn [map fold_right] in *. unfold cur' in B1. cbn [fst b_size] in B1. lia.
      * rewrite B2. unfold batches_bytes. cbn [map fold_right fst b_size]. lia.
      * rewrite qslots_app in *. rewrite qslots_cons. cbn [fst snd qb_slot].
        eapply perm_trans; [apply Permutation_sym, Permutation_middle|].
        eapply perm_trans; [apply perm_skip; exact P1|].
        rewrite !qslots_cons. unfold cur'. cbn [fst snd qb_slot]. apply perm_swap.
      * rewrite qchunks_app in *. rewrite qchunks_cons. cbn [fst b_chunks app].
        eapply perm_trans; [exact P2|]. rewrite !qchunks_cons. unfold cur'. cbn [fst b_chunks].
        rewrite (app_assoc (b_chunks (fst cur))). apply Permutation_app_tail, Permutation_app_comm.
      * rewrite qents_app in *. rewrite qents_cons. cbn [fst snd b_chunks qb_ks combine app].
        eapply perm_trans; [exact P3|]. rewrite !qents_cons. unfold cur'. cbn [fst snd b_chunks qb_ks].
        destruct QN as (N1 & _). rewrite combine_app_eq by lia.
        rewrite (app_assoc (combine (b_chunks (fst cur)) (qb_ks (snd cur)))). apply Permutation_app_tail, Permutation_app_comm.
      * apply Forall_app in OK. destruct OK as [OKl OKe]. apply Forall_app. split; [exact OKl|].
        constructor; [| exact OKe]. unfold qok. cbn [fst snd b_count b_size b_chunks qb_ks length]. unfold Q_BATCH_BYTES, Q_BATCH.
        split; [reflexivity|]. split; [lia|]. split; lia.
    + specialize (IH nx QN QR'). destruct (merge_bq nx rest) as [[l ex] exb].
      destruct IH as (B1 & B2 & P1 & P2 & P3 & OK).
      split; [| split; [exact B2| split; [| split; [| split]]]].
      * unfold batches_bytes in *. cbn [map fold_right] in *. lia.
      * cbn [app]. rewrite !qslots_cons. apply perm_skip. exact P1.
      * cbn [app]. rewrite !qchunks_cons. apply Permutation_app_head. exact P2.
      * cbn [app]. rewrite !qents_cons. apply Permutation_app_head. exact P3.
      * cbn [app]. constructor; [exact QC| exact OK].
Qed.

(** qentries over two lists is qents over their pairing, when the lengths agree *)
Lemma qentries_qents : forall bs qs, length bs = length qs -> qentries bs qs = qents (combine bs qs).
Proof.
  induction bs as [|b bs IH]; intros [|q qs] E; cbn in *; try discriminate; [reflexivity|].
  rewrite IH by lia. reflexivity.
Qed.

End CANSEC1.
