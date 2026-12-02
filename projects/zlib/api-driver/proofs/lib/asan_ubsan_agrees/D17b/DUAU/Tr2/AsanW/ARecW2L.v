(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ARecW2L.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                              (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                           (                     , bundle W5-recw2 of                           ; api r2          ASAN,
   pin         , lps         ): D17b/DUA/Tr2/AsanW/ARecW2L.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARecW2L
   = the r2 port of         D17b/AsanW/ARecW2L.v (replay 0) by           's relabel_a1 + repath_a1 (symbol plus offset; module
   moves D17b.AsanW -> D17b.DUA.Tr2.AsanW etc.); no decimal pre-pass (declines_a1: no image address in decimal; any decimal it lists is a size, kept). Names and statements are the 11-15 ones. *)
(* reloc14 512ffd0af131c67cb213dcf4ce405d63 *)
(*            (W2, Quarantine::Recycle;          ): the move loop ([a1115] .. [a1115] on set 16). While
   min_size < the global size it pops the global cache's head batch and appends it to the tmp cache on Recycle's
   frame; tmp's count and tail live in a4 / a5 until the exit stores them ([a1115]). The model is ARecW2S.deq_q.
   This file: the memory-only reassembly lemmas (the global cache after a pop, the tmp cache after an append). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr InitMem ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg ABase AQConst ABytes AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit AKit2 AKitQ ARep ARepQ ARepFrame ARepQP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARecW2S.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.

(** a batch's address, and the batch ranges of a list *)
Definition qa (L : alayout) (p : abatch * qbatchc) : Z := abatch_addr L (qb_slot (snd p)).
Definition qrange (L : alayout) (l : list (abatch * qbatchc)) : list (Z * Z) :=
  map (fun p => (qa L p, qa L p + Q_BATCH_BYTES)) l.

Lemma qa_eq : forall L k, abatch_addr L k = aregion L K_BATCH_CLASS + k * 8192.
Proof. intros. unfold abatch_addr, aslot_addr. rewrite size_of_class_24. reflexivity. Qed.

(** two distinct slots' batches are apart *)
Lemma qa_sep : forall L k1 k2, k1 <> k2 -> abatch_addr L k1 + 8192 <= abatch_addr L k2 \/ abatch_addr L k2 + 8192 <= abatch_addr L k1.
Proof. intros L k1 k2 NE. rewrite !qa_eq. nia. Qed.

Lemma qaddrs_map : forall L (l : list (abatch * qbatchc)), qaddrs L (map snd l) = map (qa L) l.
Proof. intros. unfold qaddrs, qa. rewrite map_map. reflexivity. Qed.

(** a list's batches are apart from a range that every one of them misses *)
Lemma frame_list : forall L (W : list (Z * Z)) (l : list (abatch * qbatchc)),
  Forall (fun p => disjoint_from W (qa L p) Q_BATCH_BYTES) l ->
  forall q, In q (map snd l) -> disjoint_from W (abatch_addr L (qb_slot q)) Q_BATCH_BYTES.
Proof.
  intros L W l F q IN. apply in_map_iff in IN. destruct IN as (p & <- & INp). rewrite Forall_forall in F. exact (F p INp).
Qed.

(** ** the global cache after its head is popped: the header cells as the pop leaves them, the rest unchanged *)
Lemma aqcache_pop : forall L (W : list (Z * Z)) (m mf : amem) (p : abatch * qbatchc) (glr' : list (abatch * qbatchc)) (gb : Z),
  munch W m mf -> wmono asegs m mf ->
  abatches L m (map fst (p :: glr')) (map snd (p :: glr')) ->
  Forall (fun p' => disjoint_from W (qa L p') Q_BATCH_BYTES) glr' ->
  rw_cells asegs mf AQ_GCACHE [C8 (Z_to_bv 64 (Z.of_nat (length glr'))); C8 (Z_to_bv 64 (qfirst L (map snd glr')));
                                C8 (Z_to_bv 64 (qlast L (map snd glr'))); C8 (Z_to_bv 64 gb)] ->
  aqcache L mf AQ_GCACHE (map fst glr') (map snd glr') gb.
Proof.
  intros L W m mf p glr' gb MU WM AB D QC. split; [rewrite length_map; exact QC|].
  unfold abatches in *. cbn [map abatches_to] in AB. destruct AB as [_ AB].
  eapply abatches_to_frame; [exact MU| exact WM| exact AB| apply frame_list; exact D].
Qed.

(** ** the tmp cache after the head [p] is appended *)
(* the head's payload (its header-word array, its junk tail, its counts), as abatch_cells has them *)
Definition qpay (L : alayout) (m : amem) (p : abatch * qbatchc) : Prop :=
  let b := fst p in let q := snd p in let B := abatch_addr L (qb_slot q) in
     u64arr asegs m (B + 24) (map (Z_to_bv 64) (qhdrs L (b_chunks b) (qb_ks q)))
  /\ junk_at m (B + 24 + 8 * b_count b) (Q_BATCH_BYTES - 24 - 8 * b_count b)
  /\ b_count b = Z.of_nat (length (b_chunks b)) /\ length (qb_ks q) = length (b_chunks b)
  /\ 0 <= b_count b <= Q_BATCH.

Lemma qpay_of : forall L m p nx, abatch_cells L m (fst p) (snd p) nx -> qpay L m p.
Proof. intros L m p nx (_ & H2 & H3 & H4 & H5 & H6). exact (conj H2 (conj H3 (conj H4 (conj H5 H6)))). Qed.

Lemma qpay_frame : forall L W m mf p, munch W m mf -> wmono asegs m mf -> qpay L m p ->
  disjoint_from W (qa L p + 24) (Q_BATCH_BYTES - 24) -> qpay L mf p.
Proof.
  intros L W m mf p MU WM (H2 & H3 & H4 & H5 & H6) D. unfold qpay, qa in *. cbv zeta in *. unfold Q_BATCH_BYTES, Q_BATCH in *.
  split; [| split; [| exact (conj H4 (conj H5 H6))]].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u64arr_frame; [exact H2 | exact MU | exact WM |]. rewrite length_map, qhdrs_length by exact H5. rewrite <- H4.
    eapply disjoint_from_sub; [exact D| lia| lia| lia].
  - eapply junk_frame; [exact H3 | exact MU | exact WM |]. intros Hp. eapply disjoint_from_sub; [exact D| lia| lia| lia].
Qed.

Lemma cells_of_qpay : forall L m p nx,
  rw_cells asegs m (qa L p) [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (b_size (fst p))); C8 (Z_to_bv 64 (b_count (fst p)))] ->
  qpay L m p -> abatch_cells L m (fst p) (snd p) nx.
Proof. intros L m p nx C (H2 & H3 & H4 & H5 & H6). exact (conj C (conj H2 (conj H3 (conj H4 (conj H5 H6))))). Qed.

(** tmp was empty *)
Lemma aqcache_app0 : forall L (m : amem) (T : Z) (p : abatch * qbatchc),
  rw_cells asegs m (qa L p) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (b_size (fst p))); C8 (Z_to_bv 64 (b_count (fst p)))] ->
  qpay L m p ->
  rw_cells asegs m T [C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 (qa L p)); C8 (Z_to_bv 64 (qa L p)); C8 (Z_to_bv 64 (b_size (fst p)))] ->
  aqcache L m T (map fst [p]) (map snd [p]) (batches_bytes (map fst [p])).
Proof.
  intros L m T p HC PY TC. split.
  - unfold qfirst, qlast, qaddrs. cbn [map length hd List.last]. unfold batches_bytes. cbn [map fold_right].
    replace (b_size (fst p) + 0) with (b_size (fst p)) by lia. exact TC.
  - unfold abatches. cbn [map abatches_to]. split; [| exact I]. cbn [qaddrs map hd]. exact (cells_of_qpay L m p 0 HC PY).
Qed.

(** tmp was tl0 ++ [pl]: pl's next becomes p *)
Lemma aqcache_appN : forall L (m : amem) (T : Z) (tl0 : list (abatch * qbatchc)) (pl p : abatch * qbatchc),
  abatches_to L m (map fst tl0) (map snd tl0) (qa L pl) ->
  rw_cells asegs m (qa L pl) [C8 (Z_to_bv 64 (qa L p)); C8 (Z_to_bv 64 (b_size (fst pl))); C8 (Z_to_bv 64 (b_count (fst pl)))] ->
  qpay L m pl ->
  rw_cells asegs m (qa L p) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (b_size (fst p))); C8 (Z_to_bv 64 (b_count (fst p)))] ->
  qpay L m p ->
  rw_cells asegs m T [C8 (Z_to_bv 64 (Z.of_nat (length (tl0 ++ [pl; p])))); C8 (Z_to_bv 64 (qfirst L (map snd (tl0 ++ [pl]))));
                      C8 (Z_to_bv 64 (qa L p)); C8 (Z_to_bv 64 (batches_bytes (map fst (tl0 ++ [pl])) + b_size (fst p)))] ->
  aqcache L m T (map fst (tl0 ++ [pl; p])) (map snd (tl0 ++ [pl; p])) (batches_bytes (map fst (tl0 ++ [pl; p]))).
Proof.
  intros L m T tl0 pl p AB0 LC PL HC PY TC.
  assert (EA : tl0 ++ [pl; p] = (tl0 ++ [pl]) ++ [p]) by (rewrite <- app_assoc; reflexivity).
  assert (E1 : qlast L (map snd (tl0 ++ [pl; p])) = qa L p).
  { rewrite EA, map_app. cbn [map]. apply qlast_app1. }
  assert (E2 : qfirst L (map snd (tl0 ++ [pl; p])) = qfirst L (map snd (tl0 ++ [pl]))).
  { rewrite EA, map_app. apply qfirst_app. rewrite map_app. destruct tl0; discriminate. }
  assert (E3 : batches_bytes (map fst (tl0 ++ [pl; p])) = batches_bytes (map fst (tl0 ++ [pl])) + b_size (fst p)).
  { rewrite EA, map_app, batches_bytes_app. cbn [map]. rewrite batches_bytes_cons, batches_bytes_nil. lia. }
  split.
  - rewrite length_map, E1, E2, E3. exact TC.
  - unfold abatches. rewrite !map_app. apply abatches_to_app; [rewrite !length_map; reflexivity|]. split.
    + cbn [map qaddrs hd]. fold (qa L pl). exact AB0.
    + cbn [map abatches_to qaddrs hd]. split; [exact (cells_of_qpay L m pl (qa L p) LC PL)|].
      split; [exact (cells_of_qpay L m p 0 HC PY)| exact I].
Qed.

End CANSEC1.
