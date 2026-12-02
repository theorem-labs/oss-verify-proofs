(*                      (                        , owner; split                                ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/AFreeStoreRec.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                                    (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(* reloc14 bd3200be9dcc607b9ab735803a591c85 *)
(* mmap-port (Q, store_rec): __asan_free on Drain's recycle branch, the 4 store paths (primary / secondary, fast /
   after the batch refill). From F_afreeC_iface.free_torec_post (the walk to Recycle's entry): the heap representation
   at the state after Drain's transfer, with AREP's quarantine hole off and AQUARr_at beside it (ARecycleS.rec_stmtA's
   precondition), ablocks, AFK, arng, aheap_pres so far, and Put's / __asan_free's frames for the epilogues after
   Recycle returns. Each is the laid store theorem's generalisation (store_*_gen) at mutex byte 1 and bound qnumR. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASecFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABytes. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AQConst. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ADepot_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepQ. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepQP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ALayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AHeapP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepStore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import AFreeModel. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AFreeRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AFreeGeo. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AFreeRead. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_afree_tail. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_afree_icpt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_afree_arep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AFreeStoreK. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AQDrainKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AQDrainKit2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARecycleS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AFreeStore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_afree_arepR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AFreeStoreR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASF_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASF_read. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASF_fast. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASF_store. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASF_refill. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASF_storeR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_afreeC_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

(** F_afreeC_iface.dk_postC is dk_post_mb at mutex byte 1 on the drain branch *)
Lemma dk_postC_mb1 : forall g nb' fst' lst' qb' m', g_drain g = true ->
  F_afreeC_iface.dk_postC g nb' fst' lst' qb' m' -> dk_post_mb 1 g nb' fst' lst' qb' m'.
Proof.
  intros g nb' fst' lst' qb' m' GD (MX & GC & GLN). unfold dk_post_mb. rewrite GD. split; [exact MX| split; [exact GC| exact GLN]].
Qed.

(** AFreeRep.qnum_free on the drain branch without the no-recycle premise: after the transfer the global cache meets
    ARecycleS.qnumR (one enqueue adds at most a chunk of at most Q_MAX and one fresh batch to a local cache of at most
    Q_CACHE) *)
Lemma qnumR_enq : forall st1 ch,
  qnum st1 -> 0 <= chunk_size ch <= Q_MAX ->
  Q_CACHE < a_qloc_bytes (st_enq st1 ch) ->
  qnumR (st_after (st_enq st1 ch)).
Proof.
  intros st1 ch (N1 & N2 & N3 & N4 & N5) NN DR. set (st2 := st_enq st1 ch) in *.
  assert (S2 : a_qloc_bytes st2 = batches_bytes (a_qloc st2) /\ a_qglob_bytes st2 = a_qglob_bytes st1 /\ a_qglob st2 = a_qglob st1
               /\ Forall (fun b => Q_BATCH_BYTES <= b_size b) (a_qloc st2 ++ a_qglob st2)
               /\ a_qloc_bytes st2 <= a_qloc_bytes st1 + chunk_size ch + Q_BATCH_BYTES).
  { subst st2. unfold st_enq. destruct (enq_app st1 ch) as [s|] eqn:E.
    - destruct (enq_app_Some st1 ch s E) as (l & bl & QL & NF & ->). cbn -[batches_bytes Z.add].
      rewrite QL in N1, N3.
      rewrite batches_bytes_app, batches_bytes_cons, batches_bytes_nil in N1 |- *. cbn [b_size].
      split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [| unfold Q_BATCH_BYTES; lia].
      rewrite <- app_assoc in N3 |- *. apply Forall_app in N3. destruct N3 as [F1 F2]. inversion F2; subst.
      apply Forall_app. split; [exact F1|]. constructor; [cbn; lia| assumption].
    - pose proof (enq_new_core ch st1) as (_ & G1 & G2 & _ & L1 & L2 & _). rewrite G1, G2, L1, L2. cbn -[batches_bytes Z.add].
      rewrite batches_bytes_app, batches_bytes_cons, batches_bytes_nil. cbn [b_size].
      split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [| lia].
      rewrite <- app_assoc. apply Forall_app in N3. destruct N3 as [F1 F2].
      apply Forall_app. split; [exact F1|]. constructor; [cbn; unfold Q_BATCH_BYTES; lia| exact F2]. }
  destruct S2 as (B1 & B2 & B3 & B4 & B5).
  unfold st_after, qnumR. destruct (Z.ltb_spec Q_CACHE (a_qloc_bytes st2)) as [LT|GE]; [| exfalso; lia].
  cbn -[batches_bytes Z.add]. rewrite B2, B3 in *. rewrite ?batches_bytes_app, ?batches_bytes_nil, ?app_nil_r, ?Z.add_0_r.
  split; [reflexivity|]. split; [lia|]. split.
  - apply Forall_app in B4. destruct B4 as [F1 F2]. apply Forall_app. split; [exact F2| exact F1].
  - unfold Q_CACHE, Q_MAX, Q_BATCH_BYTES in *. lia.
Qed.

(** free_torec_post split into its machine state, Put's / __asan_free's frames, and the memory effect (free_mem_post
    at mutex byte 1, where the drain branch's thread cache is the zeroed one) *)
Lemma free_torec_mem : forall (DI : ADepotIface) (L : alayout) (ek : enq_kind) (g : gqd)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t hm n nb fst0 lst qb b1 actx lo : Z) (m : amem) (ms' : machine_state),
  g_drain g = true ->
  F_afreeC_iface.free_torec_post DI L ek g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t hm n nb fst0 lst qb b1 actx lo m ms' ->
  exists (t0 t1 t2 xs0 xs1 xs2 xs3 xs4 xs5 xs6 ps0 ps1 ps2 ps3 ps4 ps5 spv a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) m'
         (csA csT : list cell) (junk2 : list byte),
    let spP := bv_unsigned sp - 2128 in
    ms' = MS (mkR (Z_to_bv 64 (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m + 0xdc)) (Z_to_bv 64 (spP - 80)) gp tp t0 t1 t2 xs0 xs1
                  (Z_to_bv 64 AQUAR_Q) (Z_to_bv 64 Q_MIN) (Z_to_bv 64 (t + 208)) a3 a4 a5 a6 a7 xs2 xs3 xs4 xs5 xs6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_) fc None m' (seg_rom asegs)
    /\ stk asegs m' lo (spP - 80)
    /\ rw_cells asegs m' (spP - 80) (F_afreeC_iface.put_frame (Z_to_bv 64 (t + 208)) a3 s6 ps5 ps4 ps3 ps2 ps1 ps0 (Z_to_bv 64 (AddrAU.f____interceptor_free + 0x1a8)))
    /\ rw_cells asegs m' spP csA /\ cells_size csA = 16%nat
    /\ rw_cells asegs m' (spP + 16) csT /\ cells_size csT = 2040%nat
    /\ rw_cells asegs m' (bv_unsigned sp - 72) [C8 spv; CB 8 junk2; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ free_mem_post 1 DI L ek g sp t hm n nb fst0 lst qb b1 actx m m'.
Proof.
  intros until ms'. intros GD PM. unfold F_afreeC_iface.free_torec_post in PM.
  destruct PM as (id & t0 & t1 & t2 & xs0 & xs1 & xs2 & xs3 & xs4 & xs5 & xs6 & ps0 & ps1 & ps2 & ps3 & ps4 & ps5 & spv
                  & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & sj' & csA & csT & junk2 & PM).
  cbv zeta in PM.
  destruct PM as (E & MU & WM & MI' & STK & IDR & PFR & CSA & CSAs & CST & CSTs & FRS & HD & FC & SH & QC & EKP & DKP
                  & STATS & LSJ & UW & FL & IAS & IAM & DEP).
  exists t0, t1, t2, xs0, xs1, xs2, xs3, xs4, xs5, xs6, ps0, ps1, ps2, ps3, ps4, ps5, spv, a3, a4, a5, a6, a7, t3, t4, t5, t6, m', csA, csT, junk2.
  cbv zeta.
  split; [exact E|]. split; [exact STK|]. split; [exact PFR|]. split; [exact CSA|]. split; [exact CSAs|].
  split; [exact CST|]. split; [exact CSTs|]. split; [exact FRS|].
  exists id, sj'. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact IDR|].
  split; [exact HD|]. split; [exact FC|]. split; [exact SH|]. split; [unfold tcache_post; rewrite GD; exact QC|].
  split; [exact EKP|]. split; [apply dk_postC_mb1; [exact GD| exact DKP]|].
  split; [exact STATS|]. split; [exact LSJ|]. split; [exact UW|]. split; [exact FL|]. split; [exact IAS|]. split; [exact IAM| exact DEP].
Qed.

(** the state at Recycle's entry after __asan_free's walk on Drain's recycle branch (free_torec_post's machine state,
    its frames and stack), with the heap representation at the state [r] after the transfer and the blocks [LB'] *)
Definition rec_entry (H : aholes) (CI : list (Z * Z)) (L : alayout) (RNG : footprint)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (t : Z) (LB' : list ablock)
    (lo : Z) (m : amem) (r : astate) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 xs0 xs1 xs2 xs3 xs4 xs5 xs6 ps0 ps1 ps2 ps3 ps4 ps5 spv a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) m'
                    (csA csT : list cell) (junk2 : list byte),
    let spP := bv_unsigned sp - 2128 in
    ms' = MS (mkR (Z_to_bv 64 (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m + 0xdc)) (Z_to_bv 64 (spP - 80)) gp tp t0 t1 t2 xs0 xs1
                  (Z_to_bv 64 AQUAR_Q) (Z_to_bv 64 Q_MIN) (Z_to_bv 64 (t + 208)) a3 a4 a5 a6 a7 xs2 xs3 xs4 xs5 xs6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_) fc None m' (seg_rom asegs)
    /\ mem_inv asegs m' /\ stk asegs m' lo (spP - 80)
    /\ rw_cells asegs m' (spP - 80) (F_afreeC_iface.put_frame (Z_to_bv 64 (t + 208)) a3 s6 ps5 ps4 ps3 ps2 ps1 ps0 (Z_to_bv 64 (AddrAU.f____interceptor_free + 0x1a8)))
    /\ rw_cells asegs m' spP csA /\ cells_size csA = 16%nat
    /\ rw_cells asegs m' (spP + 16) csT /\ cells_size csT = 2040%nat
    /\ rw_cells asegs m' (bv_unsigned sp - 72) [C8 spv; CB 8 junk2; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ aheap_pres CI LB' (bv_unsigned sp) m m'
    /\ AHEAP_mb 1 qnumR H L RNG r LB' m'.

(** closes a rec_entry goal from free_torec_mem's pieces and a store_*_gen conclusion *)
Local Ltac rec_close E STK PFR CSA CSAs CST CSTs FRS PMm APR AH :=
  let MI := fresh "MI" in
  pose proof PMm as MI; destruct MI as (_ & _ & _ & _ & MI & _);
  unfold rec_entry; do 26 eexists; eexists; do 3 eexists; cbv zeta;
  split; [exact E|]; split; [exact MI|]; split; [exact STK|]; split; [exact PFR|];
  split; [exact CSA|]; split; [exact CSAs|]; split; [exact CST|]; split; [exact CSTs|]; split; [exact FRS|];
  split; [exact APR| exact AH].

Section S.
Variable DI : ADepotIface.
Variables (ASEC : alayout -> astate -> aconc -> amem -> Prop) (AFK : alayout -> list ablock -> amem -> Prop).
Hypothesis HL : ahole_laws (AHQ DI ASEC AFK).
Variable CI : list (Z * Z).
Hypothesis CI_OK : Forall (fun iv => AddrAU.img_lo <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI
  /\ (snd iv <= AINSTANCE + 728 \/ AINSTANCE + 920 <= fst iv)
  /\ (snd iv <= AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE \/ AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + (AddrAU.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16) <= fst iv)
  /\ (snd iv <= AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE \/ AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE + 4 <= fst iv)) CI.

(** store_rec: AFreeStore.store_free on Drain's recycle branch, ending at Recycle's entry *)
Theorem store_rec : forall (L : alayout) (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
         (F : bvmap 5 word) (fc : bv 32)
         (m : amem) (st : astate) (LB : list ablock) (X : aconc) (Q : qconc) (p : aptr) (c k n b1 ctx A lo k24 : Z)
         (l1 l2 : list xbusy) (stj : word) (chunks : list word),
  let ch := CPrim c n in
  let st1 := set_live (delete p (a_live st)) st in
  let st2 := st_enq st1 ch in
  let ek := ek_of L st X Q n k24 stj chunks in
  let g := g_of L st Q (ek_delta ek n) in
  alayout_ok L -> arng L RNG st -> AREP (AHQ DI ASEC AFK) L st X m -> AQUAR_at L st X Q m -> ablocks L st X LB -> AFK L LB m ->
  x_busy X = l1 ++ bfreed p c k n b1 ctx :: l2 -> In (HB p A n) LB -> 1 <= n <= Q_MAX ->
  (enq_is_app st = false ->
        nth_error (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (c_count (get_cls st K_BATCH_CLASS) - 1)) = Some k24
     /\ busy_of X K_BATCH_CLASS k24 = None /\ 0 <= k24 < ndist st K_BATCH_CLASS
     /\ ~ In k24 (map qb_slot (q_loc Q ++ q_glob Q))
     /\ junk_at m (abatch_addr L k24) 8192 /\ fill_at m (shad (abatch_addr L k24)) (shlen 8192) 0xfa
     /\ a_cinit st = true /\ 0 < c_count (get_cls st K_BATCH_CLASS)) ->
  g_drain g = true -> Q_CACHE < a_qloc_bytes st2 ->
  ek_pre ek RNG (al_t L) (Z.of_nat (length (a_qloc st))) (qlast L (q_loc Q)) n (fhm L c k n) m ->
  ATOP <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
  forall ms',
    F_afreeC_iface.free_torec_post DI L ek g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (al_t L) (fhm L c k n) n
                   (Z.of_nat (length (a_qloc st))) (qfirst L (q_loc Q)) (qlast L (q_loc Q)) (a_qloc_bytes st) b1 ctx lo m ms' ->
    rec_entry (AHQ DI ASEC AFK) CI L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (al_t L) (lb_remove p LB) lo m (st_after st2) ms'.
Proof.
  intros L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st LB X Q p c k n b1 ctx A lo k24 l1 l2 stj chunks.
  cbv zeta. intros ALO ARNG AR AQ BL HFK XB HIN N1 NEWF GD DR EK CEIL LO ms' PM.
  destruct (free_torec_mem DI L _ _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc _ _ _ _ _ _ _ _ _ lo m ms' GD PM)
    as (t0 & t1 & t2 & xs0 & xs1 & xs2 & xs3 & xs4 & xs5 & xs6 & ps0 & ps1 & ps2 & ps3 & ps4 & ps5 & spv & a3 & a4 & a5 & a6 & a7
        & t3 & t4 & t5 & t6 & m' & csA & csT & junk2 & E & STK & PFR & CSA & CSAs & CST & CSTs & FRS & PMm).
  pose proof AQ as AQ0. destruct AQ0 as (_ & _ & _ & _ & _ & NUM).
  pose proof (qnumR_enq (set_live (delete p (a_live st)) st) (CPrim c n) NUM ltac:(cbn [chunk_size]; clear -N1; lia) DR) as NUMR.
  destruct (store_free_gen DI ASEC AFK HL CI CI_OK 1 qnumR L RNG sp m st LB X Q p c k n b1 ctx A lo k24 l1 l2 stj chunks
              ALO ARNG AR AQ BL HFK XB HIN ltac:(clear -N1; lia) NEWF NUMR EK CEIL LO m' PMm) as (APR & AH).
  rec_close E STK PFR CSA CSAs CST CSTs FRS PMm APR AH.
Qed.

(** store_recR: AFreeStoreR.store_freeR (after the batch refill) on Drain's recycle branch *)
Theorem store_recR : forall (L : alayout) (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
         (F : bvmap 5 word) (fc : bv 32)
         (m : amem) (s : astate) (LB : list ablock) (X : aconc) (Q : qconc) (c k n b1 ctx lo k24 : Z)
         (l1 l2 : list xbusy) (stj : word) (chunks : list word),
  let ch := CPrim c n in
  let sq := st_enq s ch in
  let ek := ek_of L s X Q n k24 stj chunks in
  let g := g_of L s Q (ek_delta ek n) in
  alayout_ok L -> arng L RNG s -> AREP (AHQm DI ASEC AFK Q) L s X m -> ablocks L s X LB -> AFK L LB m ->
  x_busy X = l1 ++ bquar c k n b1 ctx :: l2 -> 1 <= n <= Q_MAX ->
  (exists pend, q_pend Q = (c, k) :: pend) ->
  enq_is_app s = false ->
  nth_error (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (c_count (get_cls s K_BATCH_CLASS) - 1)) = Some k24 ->
  busy_of X K_BATCH_CLASS k24 = None -> 0 <= k24 < ndist s K_BATCH_CLASS ->
  ~ In k24 (map qb_slot (q_loc Q ++ q_glob Q)) ->
  junk_at m (abatch_addr L k24) 8192 -> fill_at m (shad (abatch_addr L k24)) (shlen 8192) 0xfa ->
  a_cinit s = true -> 0 < c_count (get_cls s K_BATCH_CLASS) ->
  g_drain g = true -> Q_CACHE < a_qloc_bytes sq ->
  ek_pre ek RNG (al_t L) (Z.of_nat (length (a_qloc s))) (qlast L (q_loc Q)) n (fhm L c k n) m ->
  ATOP <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
  forall ms',
    F_afreeC_iface.free_torec_post DI L ek g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (al_t L) (fhm L c k n) n
                   (Z.of_nat (length (a_qloc s))) (qfirst L (q_loc Q)) (qlast L (q_loc Q)) (a_qloc_bytes s) b1 ctx lo m ms' ->
    rec_entry (AHQ DI ASEC AFK) CI L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (al_t L) LB lo m (st_after sq) ms'.
Proof.
  intros L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m s LB X Q c k n b1 ctx lo k24 l1 l2 stj chunks.
  cbv zeta. intros ALO ARNG AR BL HFK XB N1 PEND EA NK0 NB0 KK0 NIB0 JK0 FSH0 CIN0 POS0 GD DR EK CEIL LO ms' PM.
  destruct (free_torec_mem DI L _ _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc _ _ _ _ _ _ _ _ _ lo m ms' GD PM)
    as (t0 & t1 & t2 & xs0 & xs1 & xs2 & xs3 & xs4 & xs5 & xs6 & ps0 & ps1 & ps2 & ps3 & ps4 & ps5 & spv & a3 & a4 & a5 & a6 & a7
        & t3 & t4 & t5 & t6 & m' & csA & csT & junk2 & E & STK & PFR & CSA & CSAs & CST & CSTs & FRS & PMm).
  pose proof AR as AR0. destruct AR0 as (_ & _ & _ & _ & _ & HQ & _). cbn [ah_quar AHQm] in HQ. destruct HQ as (_ & _ & _ & _ & _ & NUM).
  pose proof (qnumR_enq s (CPrim c n) NUM ltac:(cbn [chunk_size]; clear -N1; lia) DR) as NUMR.
  destruct (store_freeR_gen DI ASEC AFK HL CI CI_OK 1 qnumR L RNG sp m s LB X Q c k n b1 ctx lo k24 l1 l2 stj chunks
              ALO ARNG AR BL HFK XB ltac:(clear -N1; lia) PEND EA NK0 NB0 KK0 NIB0 JK0 FSH0 CIN0 POS0 NUMR EK CEIL LO m' PMm) as (APR & AH).
  rec_close E STK PFR CSA CSAs CST CSTs FRS PMm APR AH.
Qed.
End S.

Section SS.
Variable DI : ADepotIface.
Variable AFK : alayout -> list ablock -> amem -> Prop.
Hypothesis HL : ahole_laws (AHQ DI ASEC_of AFK).
Variable CI : list (Z * Z).
Hypothesis CI_OK : Forall (fun iv => AddrAU.img_lo <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI
  /\ (snd iv <= AINSTANCE + 728 \/ AINSTANCE + 920 <= fst iv)
  /\ (snd iv <= AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE \/ AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + (AddrAU.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16) <= fst iv)
  /\ (snd iv <= AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE \/ AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE + 4 <= fst iv)) CI.

(** store_recS: ASF_store.store_freeS (a secondary chunk) on Drain's recycle branch *)
Theorem store_recS : forall (L : alayout) (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
         (F : bvmap 5 word) (fc : bv 32)
         (m : amem) (st : astate) (LB : list ablock) (X : aconc) (Q : qconc) (p : aptr) (mb ms n b1 ctx A lo k24 : Z)
         (stj : word) (chunks : list word),
  let ch := CSec mb ms n in
  let hm := mb + 6128 in
  let st1 := set_live (delete p (a_live st)) st in
  let st2 := st_enq st1 ch in
  let ek := ek_of L st X Q n k24 stj chunks in
  let g := g_of L st Q (ek_delta ek n) in
  alayout_ok L -> arng L RNG st -> AREP (AHQ DI ASEC_of AFK) L st X m -> AQUAR_at L st X Q m -> ablocks L st X LB -> AFK L LB m ->
  (a_live st) !! p = Some ch -> In (HB p A n) LB -> n <= Q_MAX ->
  rw_cells asegs m hm [C1 (Z_to_bv 8 2); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 ctx)] ->
  0 <= b1 < 256 -> Z.land b1 3 = 1 -> 0 <= ctx < 2^31 ->
  (enq_is_app st = false ->
        nth_error (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (c_count (get_cls st K_BATCH_CLASS) - 1)) = Some k24
     /\ busy_of X K_BATCH_CLASS k24 = None /\ 0 <= k24 < ndist st K_BATCH_CLASS
     /\ ~ In k24 (map qb_slot (q_loc Q ++ q_glob Q))
     /\ junk_at m (abatch_addr L k24) 8192 /\ fill_at m (shad (abatch_addr L k24)) (shlen 8192) 0xfa
     /\ a_cinit st = true /\ 0 < c_count (get_cls st K_BATCH_CLASS)) ->
  g_drain g = true -> Q_CACHE < a_qloc_bytes st2 ->
  ek_pre ek RNG (al_t L) (Z.of_nat (length (a_qloc st))) (qlast L (q_loc Q)) n hm m ->
  ATOP <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
  forall ms',
    F_afreeC_iface.free_torec_post DI L ek g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (al_t L) hm n
                   (Z.of_nat (length (a_qloc st))) (qfirst L (q_loc Q)) (qlast L (q_loc Q)) (a_qloc_bytes st) b1 ctx lo m ms' ->
    rec_entry (AHQ DI ASEC_of AFK) CI L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (al_t L) (lb_remove p LB) lo m (st_after st2) ms'.
Proof.
  intros L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks.
  cbv zeta. intros ALO ARNG AR AQ BL HFK LIVE HIN NQM HDR B1 B13 CTX NEWF GD DR EK CEIL LO ms' PM.
  destruct (free_torec_mem DI L _ _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc _ _ _ _ _ _ _ _ _ lo m ms' GD PM)
    as (t0 & t1 & t2 & xs0 & xs1 & xs2 & xs3 & xs4 & xs5 & xs6 & ps0 & ps1 & ps2 & ps3 & ps4 & ps5 & spv & a3 & a4 & a5 & a6 & a7
        & t3 & t4 & t5 & t6 & m' & csA & csT & junk2 & E & STK & PFR & CSA & CSAs & CST & CSTs & FRS & PMm).
  pose proof AQ as AQ0. destruct AQ0 as (_ & _ & _ & _ & _ & NUM).
  pose proof AR as AR0. destruct AR0 as (WF & _).
  destruct (freed_block_sec L st X LB p mb ms n A n WF BL HIN LIVE) as (_ & _ & WFch).
  destruct (sec_wf1_facts' L mb ms n WFch) as (_ & _ & _ & _ & NB & _).
  pose proof (qnumR_enq (set_live (delete p (a_live st)) st) (CSec mb ms n) NUM ltac:(cbn [chunk_size]; clear -NB NQM; lia) DR) as NUMR.
  destruct (store_freeS_gen DI AFK HL CI CI_OK 1 qnumR L RNG sp m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks
              ALO ARNG AR AQ BL HFK LIVE HIN NQM HDR B1 B13 CTX NEWF NUMR EK CEIL LO m' PMm) as (APR & AH).
  rec_close E STK PFR CSA CSAs CST CSTs FRS PMm APR AH.
Qed.

(** store_recRS: ASF_storeR.store_freeRS (a secondary chunk, after the batch refill) on Drain's recycle branch *)
Theorem store_recRS : forall (L : alayout) (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
         (F : bvmap 5 word) (fc : bv 32)
         (m : amem) (s : astate) (LB : list ablock) (X : aconc) (Q : qconc) (cs : list achunk) (mb ms n b1 ctx lo k24 : Z)
         (stj : word) (chunks : list word),
  let ch := CSec mb ms n in
  let hm := mb + 6128 in
  let sq := st_enq s ch in
  let ek := ek_of L s X Q n k24 stj chunks in
  let g := g_of L s Q (ek_delta ek n) in
  alayout_ok L -> arng L RNG s -> AREP (AHSm DI AFK cs Q) L s X m -> ablocks L s X LB -> AFK L LB m ->
  Permutation cs (ch :: sec_chunks_of s) -> RSEC cs RNG -> ~ sec_live s ch -> n <= Q_MAX ->
  0 <= b1 < 256 -> Z.land b1 3 = 1 -> 0 <= ctx < 2^31 ->
  enq_is_app s = false ->
  nth_error (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (c_count (get_cls s K_BATCH_CLASS) - 1)) = Some k24 ->
  busy_of X K_BATCH_CLASS k24 = None -> 0 <= k24 < ndist s K_BATCH_CLASS ->
  ~ In k24 (map qb_slot (q_loc Q ++ q_glob Q)) ->
  junk_at m (abatch_addr L k24) 8192 -> fill_at m (shad (abatch_addr L k24)) (shlen 8192) 0xfa ->
  a_cinit s = true -> 0 < c_count (get_cls s K_BATCH_CLASS) ->
  g_drain g = true -> Q_CACHE < a_qloc_bytes sq ->
  ek_pre ek RNG (al_t L) (Z.of_nat (length (a_qloc s))) (qlast L (q_loc Q)) n hm m ->
  ATOP <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
  forall ms',
    F_afreeC_iface.free_torec_post DI L ek g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (al_t L) hm n
                   (Z.of_nat (length (a_qloc s))) (qfirst L (q_loc Q)) (qlast L (q_loc Q)) (a_qloc_bytes s) b1 ctx lo m ms' ->
    rec_entry (AHQ DI ASEC_of AFK) CI L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (al_t L) LB lo m (st_after sq) ms'.
Proof.
  intros L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m s LB X Q cs mb ms n b1 ctx lo k24 stj chunks.
  cbv zeta. intros ALO ARNG AR BL HFK PCS RSCS NOTL NQM B1 B13 CTX EAF NK0 NB0 KK0 NIB0 JK0 FSH0 CIN0 POS0 GD DR EK CEIL LO ms' PM.
  destruct (free_torec_mem DI L _ _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc _ _ _ _ _ _ _ _ _ lo m ms' GD PM)
    as (t0 & t1 & t2 & xs0 & xs1 & xs2 & xs3 & xs4 & xs5 & xs6 & ps0 & ps1 & ps2 & ps3 & ps4 & ps5 & spv & a3 & a4 & a5 & a6 & a7
        & t3 & t4 & t5 & t6 & m' & csA & csT & junk2 & E & STK & PFR & CSA & CSAs & CST & CSTs & FRS & PMm).
  pose proof AR as AR0. destruct AR0 as (_ & _ & _ & _ & _ & HQ & HS & _). cbn [ah_quar ah_sec AHSm] in HQ, HS.
  destruct HQ as (_ & _ & _ & _ & _ & NUM).
  destruct HS as (WFS & _). pose proof WFS as (_ & _ & _ & _ & _ & WF1 & _).
  assert (INcs : In (CSec mb ms n) cs) by (eapply Permutation_in; [apply Permutation_sym; exact PCS| left; reflexivity]).
  destruct (sec_wf1_facts' L mb ms n (proj1 (Forall_forall _ _) WF1 _ INcs)) as (_ & _ & _ & _ & NB & _).
  pose proof (qnumR_enq s (CSec mb ms n) NUM ltac:(cbn [chunk_size]; clear -NB NQM; lia) DR) as NUMR.
  destruct (store_freeRS_gen DI AFK HL CI CI_OK 1 qnumR L RNG sp m s LB X Q cs mb ms n b1 ctx lo k24 stj chunks
              ALO ARNG AR BL HFK PCS RSCS NOTL NQM B1 B13 CTX EAF NK0 NB0 KK0 NIB0 JK0 FSH0 CIN0 POS0 NUMR EK CEIL LO m' PMm) as (APR & AH).
  rec_close E STK PFR CSA CSAs CST CSTs FRS PMm APR AH.
Qed.
End SS.
End CANSEC1.
