(*                      (                  helper, owner          ;                   , the AInstanceF chain): D17b/DUAU/Tr2/AsanW/AFreeStoreR.v =
   relabel_au r14 (                 , TOOLS         ) of the PLACED DUA r2 text                                  md5
                                     paths D17b.DUA.Tr2 -> D17b.DUAU.Tr2, AddrA -> AddrAU by name. REVIEW decisions: REVIEW-ASANADDR:         = the ASan img_hi: fixed (fix 2); REVIEW-DEC: values, kept: 1048576 (the node region's length), 65536 (a 64 KiB length; its image-low uses are AddrAU.img_lo, fix 3), 262144 / 262143 (the 2^18 mapping granularity and its mask); REVIEW-HEX: values, kept: the ASan runtime layout constants 0x10007fff8000 / 0x10007fef8000 / 0x2008fff7000 / 0x7fff8000 (high memory / shadow bounds, the same runtime on AU),         (the offset of the internal allocator placeholder's end; the same symbol size on AU, AU AQConst row),         (a 64 KiB object-size floor), 0xCC6E96B9CC6E96B9 (a magic value); REVIEW-SIZE: AddrAU.img_hi * k (k = 0 or 1) is an ADDRESS (the image bound chosen by k), not a size, kept.
   Hand fixes: (1) FrameShA (not ported to AU) re-pointed to the placed AU                , AU's     home of the same shad_div: 1 Require, 0 qualified uses; (2) the ASan img_hi decimal         (AIMG_HI unfolded; AU's img_hi differs) -> AddrAU.img_hi, 9 places (statement premises included: a VALUE fix, the image bound on AU); (3) the image-low literal in `<= 65536 + X * 2^64` -> AddrAU.img_lo, 2 places (the same literal        : the term is unchanged).
   The walks are kernel-checked against the AU image by the cold build. The DUA text's own header follows. *)
(* reloc14 75238a419334913e93cb4ef2ef778daf *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASecFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABytes. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AQConst. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ADepot_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepQ. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepQP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ALayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AHeapP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepStore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import AFreeModel. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AFreeRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AFreeGeo. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AFreeRead. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_afree_tail. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_afree_icpt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_afree_arep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AFreeStoreK. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AFreeStore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_afree_arepR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AQDrainKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AQDrainKit2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepFrame.   (* r2 (   ): shad_div, as ARepFrame          *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
(* r2 (ARepFrame 602e4543 names its rt3 cells): evaluate a closed Z.shiftr (the RELRO shadow block) and KLOW for lia *)
Local Ltac rt3_shr := repeat match goal with |- context [Z.shiftr ?a ?b] =>
    let v := eval vm_compute in (Z.shiftr a b) in
    lazymatch v with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end; change (Z.shiftr a b) with v end;
  try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Notation Wf sp t UB gq nodes store lst eb gl :=
  ([(sp - 4096, sp); ((AddrAU.d__ZN6__asanL8instanceE + 0x370), (AddrAU.d__ZN6__asanL8instanceE + 0x398)); (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE, (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x81030)); (AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE, (AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE + 0x4)); (ADEPOT_LO, ADEPOT_HI);
    (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792); (t + 2800, t + 3169);
    (UB - 16, UB + 8); (shad UB, shad UB + gq);
    (nodes, nodes + 1048576); (store, store + 8388608);
    (lst, lst + qsz lst); (eb, eb + 8192); (gl, gl + 8)]%Z) (only parsing).      (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
(* [comment removed for export] *)
Local Lemma aobj_int : forall a n, aobj a n -> 0x10000 <= n ->
  AddrAU.img_hi <= a /\ a + n <= ATOP /\ exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof.
  intros a n H Hn. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in H. pose proof atop_range. destruct H as (H1 & H2 & H3 & H4 & H5).
  split; [lia|]. split; [lia|]. destruct H4; [exists 0 | exists 1]; lia.
Qed.
Local Lemma aobj4_int : forall a, aobj a 4096 ->
  4096 <= a /\ a + 4096 <= ATOP
  /\ (exists k, 0 <= k <= 1 /\ a + 4096 <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a)
  /\ (exists j, 0 <= j <= 1 /\ a + 4096 <= AddrAU.img_lo + j * 18446744073709551616 /\ AddrAU.img_hi * j <= a).
Proof.
  intros a H. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in H. pose proof atop_range. destruct H as (H1 & H2 & H3 & H4 & H5).
  split; [lia|]. split; [lia|]. split; [destruct H4; [exists 0 | exists 1]; lia | destruct H5 as [_ [H5|H5]]; [exists 0 | exists 1]; lia].
Qed.

(* [comment removed for export] *)
Lemma ek_pre_b_hi : forall ek RNG t nb lst n hm m, ek_pre ek RNG t nb lst n hm m -> (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= ek_b ek lst.
Proof.
  intros ek RNG t nb lst n hm m EK.
  destruct ek as [nx bsz cnt hs cnt24' maxc' csz' stj' | full nx bsz cnt24 maxc csz stj idxw chunks spacebeg b hs0]; cbn [ek_pre ek_b] in *.
  - destruct EK as (NB1 & LB & CNT & BSZ & BSZN & NX & LA & LEN & LJ & L0 & L1 & DTL & DHL & CR' & STS' & RL). exact L0.
  - destruct EK as (FULL & SB & CR & CH & LCH & CNT & NTH & IXS & STS & HB & BJ & SBP & B0 & BL1 & DTB & DTL & DBL & DHB & DHL & RB). exact B0.
Qed.

Lemma xbatch_free : forall X k24 c', xc_free (x_cls (xbatch X k24) c') = xc_free (x_cls X c').
Proof. intros. unfold xbatch. cbn. destruct (Z.eqb_spec c' K_BATCH_CLASS) as [->|]; reflexivity. Qed.
Lemma xbatch_cache : forall X k24 c',
  xc_cache (x_cls (xbatch X k24) c') = if c' =? K_BATCH_CLASS then removelast (xc_cache (x_cls X K_BATCH_CLASS)) else xc_cache (x_cls X c').
Proof. intros. unfold xbatch. cbn. destruct (Z.eqb_spec c' K_BATCH_CLASS) as [->|]; reflexivity. Qed.

Lemma ablocks_xbatchR : forall L st st' X LB k24, a_live st' = a_live st -> ablocks L st X LB -> ablocks L st' (xbatch X k24) LB.
Proof.
  intros L st st' X LB k24 EL B. eapply ablocks_mono; [exact B| | intros; rewrite EL; assumption].
  intros b p Hb _. unfold xbatch. cbn. right. exact Hb.
Qed.

(* [comment removed for export] *)
Lemma sec_same_core : forall st s, same_core st s -> Permutation (sec_chunks_of s) (sec_chunks_of st) -> sec_same st s.
Proof.
  intros st s (E1 & E2 & E3 & E4 & E5 & E6 & E7 & _) P. unfold sec_same. rewrite E7, E6, E5, E1.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros; tauto| exact P].
Qed.

Lemma qnum_freeR : forall st ch,
  qnum st -> 0 <= chunk_size ch ->
  let st2 := st_enq st ch in
  (Q_CACHE < a_qloc_bytes st2 -> a_qglob_bytes st2 + a_qloc_bytes st2 <= Q_MAX) ->
  qnum (st_after st2)
  /\ a_qloc_bytes st2 = batches_bytes (a_qloc st2) /\ a_qglob_bytes st2 = a_qglob_bytes st /\ a_qglob st2 = a_qglob st
  /\ Forall (fun b => Q_BATCH_BYTES <= b_size b) (a_qloc st2 ++ a_qglob st2).
Proof.
  intros st ch (N1 & N2 & N3 & N4 & N5) NN st2 NOREC.
  assert (S2 : a_qloc_bytes st2 = batches_bytes (a_qloc st2) /\ a_qglob_bytes st2 = a_qglob_bytes st /\ a_qglob st2 = a_qglob st
               /\ Forall (fun b => Q_BATCH_BYTES <= b_size b) (a_qloc st2 ++ a_qglob st2)).
  { subst st2. unfold st_enq. destruct (enq_app st ch) as [s|] eqn:E.
    - destruct (enq_app_Some st ch s E) as (l & bl & QL & NF & ->). cbn -[batches_bytes Z.add].
      cbn -[batches_bytes Z.add] in QL |- *. rewrite QL in N1, N3.
      rewrite batches_bytes_app, batches_bytes_cons, batches_bytes_nil in N1 |- *. cbn [b_size].
      split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
      rewrite <- app_assoc in N3 |- *. apply Forall_app in N3. destruct N3 as [F1 F2]. inversion F2; subst.
      apply Forall_app. split; [exact F1|]. constructor; [cbn; lia| assumption].
    - pose proof (enq_new_core ch st) as (_ & G1 & G2 & _ & L1 & L2 & _). rewrite G1, G2, L1, L2. cbn -[batches_bytes Z.add].
      rewrite batches_bytes_app, batches_bytes_cons, batches_bytes_nil. cbn [b_size].
      split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
      rewrite <- app_assoc. apply Forall_app in N3. destruct N3 as [F1 F2].
      apply Forall_app. split; [exact F1|]. constructor; [cbn; unfold Q_BATCH_BYTES; lia| exact F2]. }
  split; [| exact S2]. destruct S2 as (B1 & B2 & B3 & B4).
  unfold st_after, qnum. destruct (Z.ltb_spec Q_CACHE (a_qloc_bytes st2)) as [LT|GE]; cbn -[batches_bytes Z.add].
  - specialize (NOREC LT). rewrite B2, B3 in *. rewrite ?batches_bytes_app, ?batches_bytes_nil, ?app_nil_r, ?Z.add_0_r.
    split; [reflexivity|]. split; [lia|]. split; [| unfold Q_CACHE; lia].
    apply Forall_app in B4. destruct B4 as [F1 F2]. apply Forall_app. split; [exact F2| exact F1].
  - rewrite B2, B3 in *. repeat split; try assumption; lia.
Qed.

(* [comment removed for export] *)
Section ChunkQ.
Variables (L : alayout) (st : astate) (X : aconc) (m : amem) (c k n b1 ctx : Z) (l1 l2 : list xbusy).
Hypothesis ALO : alayout_ok L.
Hypothesis WF : awf L st X.
Hypothesis XB : x_busy X = l1 ++ bany BQuar c k n b1 ctx :: l2.
Hypothesis CLS : aslots L st X m c /\ aslot_shadow L st X m c.
Let S := size_of_class c.
Let AB := aslot_addr L c k.
Let UB := AB + rz_size n.

Lemma read_chunk_q :
     junk_at m (UB + 8) (S - rz_size n - 8)
  /\ (16 < rz_size n -> rw_cells asegs m AB [C8 (Z_to_bv 64 AMAGIC); C8 (Z_to_bv 64 (UB - 16))] /\ junk_at m (AB + 16) (rz_size n - 32))
  /\ rw_cells asegs m (shad AB) [CB (Z.to_nat (shlen (rz_size n))) (repeat (Z_to_bv 8 0xfa) (Z.to_nat (shlen (rz_size n))))]
  /\ rw_cells asegs m (shad UB + shlen (rup n 8)) [CB (Z.to_nat (shlen S - shlen (rz_size n) - shlen (rup n 8)))
                                                      (repeat (Z_to_bv 8 0xfa) (Z.to_nat (shlen S - shlen (rz_size n) - shlen (rup n 8))))].
Proof.
  destruct (any_range L st X BQuar c k n b1 ctx l1 l2 XB WF) as [HC KR]. destruct CLS as [[SL _] [SH _]].
  pose proof (any_facts L st X BQuar c k n b1 ctx l1 l2 XB WF ltac:(discriminate)) as (N0 & FIT0 & B10 & AT0 & CTX0).
  specialize (SL k KR). specialize (SH k KR). rewrite (busy_of_X_self_g L st X BQuar c k n b1 ctx l1 l2 XB WF) in SL, SH.
  unfold aslot_busy in SL. cbn [xb_st xb_class xb_n xb_b1 xb_ctx bany bstate_byte xb_alloc xb_slot] in SL.
  destruct SL as (LH & [stb [E HDR]] & UJ). injection E as <-.
  pose proof (chunk_geo L st X c k n ALO WF HC KR (proj1 N0) FIT0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S8).
  destruct (junk_split m _ 8 (S - rz_size n - 8) ltac:(replace (8 + (S - rz_size n - 8)) with (S - rz_size n) by lia; exact UJ) ltac:(lia) ltac:(subst S; lia)) as [U8 UR].
  subst S AB UB. replace (aslot_addr L c k + rz_size n - 16) with (aslot_addr L c k + rz_size n + -16) by lia.
  split; [exact UR|]. split; [exact LH|].
  pose proof (chunk_shadow_geo L st X c k n ALO WF HC KR (proj1 N0) FIT0) as (SE & G2 & GE & G0 & GF & _).
  cbn [slot_shadow_bytes xb_n xb_st bany] in SH.
  pose proof (rz_size_facts n (proj1 N0)) as [RZ1 _].
  pose proof (shlen_nonneg (rz_size n) ltac:(lia)) as SRZ. pose proof (shlen_nonneg (n + 7) ltac:(lia)) as SG7.
  assert (LB : length (repeat (Z_to_bv 8 253) (Z.to_nat (granules n))) = Z.to_nat (granules n)) by (apply repeat_length).
  replace (Z.to_nat (shlen (size_of_class c))) with
    (Z.to_nat (shlen (rz_size n)) + Z.to_nat (granules n) + Z.to_nat (shlen (size_of_class c) - shlen (rz_size n) - granules n))%nat in SH
    by (generalize SRZ SG7 GF; clear; unfold granules; intros; lia).
  destruct (cb_split3_gen m _ _ _ _ _ _ _ ltac:(apply repeat_length) LB ltac:(apply repeat_length) SH) as (SHA & SHU & SHR).
  rewrite Z2Nat.id in SHU by lia. rewrite Z2Nat.id in SHR by lia. rewrite Z2Nat.id in SHR by (generalize SG7; clear; unfold granules; intros; lia).
  rewrite <- SE in SHU, SHR. rewrite <- GE in SHU, SHR.
  split; [exact SHA| exact SHR].
Qed.
End ChunkQ.

(* [comment removed for export] *)
Lemma qcoupled_new_pend : forall L st X Q c k n b1 ctx l1 l2 s' k24 cnt sz ia pend,
  x_busy X = l1 ++ bany BQuar c k n b1 ctx :: l2 -> awf L st X -> qcoupled L st X Q ->
  q_pend Q = (c, k) :: pend ->
  c_count (get_cls st K_BATCH_CLASS) = cnt -> 0 < cnt ->
  nth_error (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (cnt - 1)) = Some k24 ->
  0 <= k24 < ndist st K_BATCH_CLASS -> ~ In k24 (map qb_slot (q_loc Q ++ q_glob Q)) ->
  a_qloc s' = a_qloc st ++ [mkABatch 1 sz [CPrim c n]] -> a_qglob s' = a_qglob st ->
  qcoupled L s' (xbatch X k24) (mkQConc (q_loc Q ++ [mkQB k24 [k]]) (q_glob Q) ia pend).
Proof.
  intros L st X Q c k n b1 ctx l1 l2 s' k24 cnt sz ia pend XB WF CP PEND CNT POS NK KK NIB QL' QG'.
  pose proof CP as CP0. destruct CP0 as (LN1 & LN2 & OK & ND1 & ND2 & BS & PS & NN).
  unfold qcoupled. cbn [q_loc q_glob q_pend]. rewrite QL', QG'.
  rewrite PEND in ND1, PS.
  set (es := qentries (a_qloc st) (q_loc Q) ++ qentries (a_qglob st) (q_glob Q)) in *.
  assert (ESE : qentries (a_qloc st ++ [mkABatch 1 sz [CPrim c n]]) (q_loc Q ++ [mkQB k24 [k]]) ++ qentries (a_qglob st) (q_glob Q)
                = (qentries (a_qloc st) (q_loc Q) ++ [(CPrim c n, k)]) ++ qentries (a_qglob st) (q_glob Q)).
  { rewrite qentries_app by exact LN1. cbn [qentries combine b_chunks qb_ks app]. rewrite ?app_nil_r. reflexivity. }
  rewrite ESE.
  assert (PE : Permutation ((qentries (a_qloc st) (q_loc Q) ++ [(CPrim c n, k)]) ++ qentries (a_qglob st) (q_glob Q)) ((CPrim c n, k) :: es)).
  { subst es. rewrite <- app_assoc. cbn [app]. apply Permutation_sym. apply Permutation_middle. }
  assert (PI : Permutation (qprim_ids ((qentries (a_qloc st) (q_loc Q) ++ [(CPrim c n, k)]) ++ qentries (a_qglob st) (q_glob Q)) ++ pend)
                           (qprim_ids es ++ (c, k) :: pend)).
  { eapply Permutation_trans; [apply Permutation_app_tail; apply qprim_ids_perm; exact PE|]. cbn [qprim_ids flat_map fst snd app]. apply Permutation_middle. }
  assert (PB : Permutation (map qb_slot ((q_loc Q ++ [mkQB k24 [k]]) ++ q_glob Q)) (k24 :: map qb_slot (q_loc Q ++ q_glob Q))).
  { rewrite !map_app. cbn [map qb_slot]. rewrite <- app_assoc. cbn [app]. apply Permutation_sym. apply Permutation_middle. }
  split; [rewrite !length_app; cbn; lia|]. split; [exact LN2|]. split.
  { eapply Permutation_Forall; [apply Permutation_sym; exact PE|]. constructor.
    - unfold qentry_ok. cbn [fst snd]. exists b1, ctx. unfold xbatch. cbn [x_busy]. right. rewrite XB. apply in_or_app. right. left. reflexivity.
    - eapply Forall_impl; [| exact OK]. intros [ch k'] HOK. unfold qentry_ok in *. cbn [fst snd] in *.
      destruct ch as [c' n'| mb ms n']; [| exact I]. destruct HOK as (b1' & ctx' & Hin). exists b1', ctx'. unfold xbatch. cbn [x_busy]. right. exact Hin. }
  split; [eapply Permutation_NoDup'; [apply Permutation_sym; exact PI| exact ND1]|].
  split.
  { eapply Permutation_NoDup'; [apply Permutation_sym; exact PB|]. constructor; [exact NIB| exact ND2]. }
  split.
  { intros k0. split.
    - intros H. apply (Permutation_in _ PB) in H. destruct H as [<-|H].
      + exists (bbatch k24). unfold xbatch, bbatch. cbn. split; [left; reflexivity|]. auto.
      + apply (BS k0) in H. destruct H as (y & Hy & Sy & Cy & Ky). exists y. unfold xbatch. cbn [x_busy In]. split; [right; exact Hy|]. auto.
    - intros (y & Hy & Sy & Cy & Ky). eapply Permutation_in; [apply Permutation_sym; exact PB|].
      unfold xbatch in Hy. cbn [x_busy In] in Hy. destruct Hy as [<-|Hy].
      + left. cbn in Ky. exact Ky.
      + right. apply (BS k0). exists y. auto. }
  split.
  { intros c0 k0. rewrite (Permutation_in' eq_refl PI). rewrite (PS c0 k0). unfold xbatch. cbn [x_busy In].
    split; intros (y & Hy & Sy & Cy & Ky); exists y.
    - split; [right; exact Hy|]. auto.
    - destruct Hy as [<-|Hy]; [cbn in Sy; discriminate|]. auto. }
  eapply Permutation_Forall; [apply Permutation_sym; exact PB|]. constructor; [lia| exact NN].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section S.
Variable DI : ADepotIface.
Variables (ASEC : alayout -> astate -> aconc -> amem -> Prop) (AFK : alayout -> list ablock -> amem -> Prop).
Hypothesis HL : ahole_laws (AHQ DI ASEC AFK).
Variable CI : list (Z * Z).
Hypothesis CI_OK : Forall (fun iv => AddrAU.img_lo <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI
                                  /\ (snd iv <= (AddrAU.d__ZN6__asanL8instanceE + 0x2d8) \/ (AddrAU.d__ZN6__asanL8instanceE + 0x398) <= fst iv)
                                  /\ (snd iv <= AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE \/ (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x81030) <= fst iv)
                                  /\ (snd iv <= AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE \/ (AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE + 0x4) <= fst iv)) CI.

(* mmap-port (store_rec): store_freeR generalised over the recycle mutex byte [qmb] and the bound [B] on the state after
   the drain, from the walk's memory effect alone (AQDrainKit2.free_mem_post). store_freeR (below) is it at (0, qnum);
   AFreeStoreRec.store_recR is it at (1, qnumR) *)
(*              (4) Qed split of store_freeR_gen at its line 1056: the statement is the proof state there (printed by a      
   Show), the proof is the original tactics from that line on. *)
Lemma store_freeR_gen_t2 :
    forall (qmb : Z),
    forall (B : astate → Prop),
    forall (L : alayout),
    forall (RNG : footprint),
    forall (sp : word),
    forall (m : amem),
    forall (st : astate),
    forall (LB : list ablock),
    forall (X : aconc),
    forall (Q : qconc),
    forall (c k n b1 ctx lo k24 : Z),
    forall (l1 l2 : list xbusy),
    forall (stj : word),
    forall (chunks : list word),
    forall (ALO : alayout_ok L),
    forall (ARNG : arng L RNG st),
    forall (AR : AREP (AHQm DI ASEC AFK Q) L st X m),
    forall (BL : ablocks L st X LB),
    forall (HFK : AFK L LB m),
    forall (XB : x_busy X = l1 ++ bquar c k n b1 ctx :: l2),
    forall (N1 : 1 <= n),
    forall (pend : list (Z * Z)),
    forall (PEND : q_pend Q = (c, k) :: pend),
    forall (EA : enq_is_app st = false),
    let st2 : astate := st_enq st (CPrim c n) in
    let st' : astate := st_after st2 in
    forall (NUMB : B st'),
    let ek : enq_kind := ek_of L st X Q n k24 stj chunks in
    forall (lst : Z),
    forall (EK : ek_pre ek RNG (al_t L) (Z.of_nat (length (a_qloc st))) lst n (fhm L c k n) m),
    forall (CEIL : ATOP <= lo),
    forall (LO : lo <= bv_unsigned sp - 8192),
    forall (m' : amem),
    let g : gqd := g_of L st Q (ek_delta ek n) in
    let AB : Z := aslot_addr L c k in
    let UB : Z := AB + rz_size n in
    forall (id : Z),
    forall (sj' : list word),
    forall (eb gl gq : Z),
    forall (WM : wmono asegs m m'),
    forall (MI' : mem_inv asegs m'),
    forall (IDR : 0 < id < 2 ^ 31),
    forall (HDR' : rw_cells asegs m' (UB - 16) [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 ctx)]),
    forall (FC' : rw_cells asegs m' UB [C8 (Z_to_bv 64 id)]),
    forall (SH' : rw_cells asegs m' (shad UB) [CB (Z.to_nat gq) (repeat (Z_to_bv 8 253) (Z.to_nat gq))]),
    forall (QC' : rw_cells asegs m' (al_t L + 80) (tcache_post g (ek_nb ek (Z.of_nat (length (a_qloc st)))) (ek_fst ek (qfirst L (q_loc Q))) (ek_lst ek lst) (a_qloc_bytes st + ek_delta ek n))),
    forall (EKP : ek_post ek (al_t L) lst (UB - 16) n m'),
    forall (MX' : rw_cells asegs m' (AddrAU.d__ZN6__asanL8instanceE + 880) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 qmb); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]),
    forall (DKP' : if g_drain g then rw_cells asegs m' (AddrAU.d__ZN6__asanL8instanceE + 888) [C8 (Z_to_bv 64 (g_nb g + ek_nb ek (Z.of_nat (length (a_qloc st))))); C8 (Z_to_bv 64 (if g_full g then g_fst g else ek_fst ek (qfirst L (q_loc Q)))); C8 (Z_to_bv 64 (ek_lst ek lst)); C8 (Z_to_bv 64 (g_qb g + (a_qloc_bytes st + ek_delta ek n)))] ∧ (if g_full g then rw_cells asegs m' (g_lst g) [C8 (Z_to_bv 64 (ek_fst ek (qfirst L (q_loc Q))))] else True) else rw_cells asegs m' (AddrAU.d__ZN6__asanL8instanceE + 888) [C8 (Z_to_bv 64 (g_nb g)); C8 (Z_to_bv 64 (g_fst g)); C8 (Z_to_bv 64 (g_lst g)); C8 (Z_to_bv 64 (g_qb g))]),
    forall (STATS' : u64arr asegs m' (al_t L + 2800) sj'),
    forall (LSJ' : length sj' = 46%nat),
    forall (UW' : rw_cells asegs m' (al_t L + 3168) [C1 (Z_to_bv 8 0)]),
    forall (FL' : rw_cells asegs m' AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]),
    forall (IAS' : stk asegs m' AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + (addr! AIA_SIZE))),
    forall (IAM' : ∀ j : Z, 0 <= j < 32768 → bytes_at asegs m' (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + 8 + 8 * j) (le8 (Z_to_bv 64 0))),
    forall (DEP' : ADEPOT DI L m'),
    forall (NEWF : enq_is_app st = false → nth_error (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (c_count (get_cls st K_BATCH_CLASS) - 1)) = Some k24 ∧ busy_of X K_BATCH_CLASS k24 = None ∧ 0 <= k24 < ndist st K_BATCH_CLASS ∧ ¬ In k24 (map qb_slot (q_loc Q ++ q_glob Q)) ∧ junk_at m (abatch_addr L k24) 8192 ∧ fill_at m (shad (abatch_addr L k24)) (shlen 8192) 250 ∧ a_cinit st = true ∧ 0 < c_count (get_cls st K_BATCH_CLASS)),
    forall (WF : awf L st X),
    forall (RT : arep_rt L m),
    forall (INST : ainstance L st m),
    forall (T0 : rw_cells asegs m (al_t L) [C8 (Z_to_bv 64 (al_ctx L)); C8 (Z_to_bv 64 (al_top L)); C8 (Z_to_bv 64 (al_bot L))]),
    forall (T40 : rw_cells asegs m (al_t L + 40) [C1 (Z_to_bv 8 0)]),
    forall (CACHES : ∀ c : Z, 1 <= c < K_NUM_CLASSES → acache_cells L st X m c),
    forall (CSTATS : junk_at m (al_t L + 2768) 32),
    forall (STATS0 : ∃ sj : list word, u64arr asegs m (al_t L + 2800) sj ∧ length sj = ASTATS_WORDS),
    forall (UNW : rw_cells asegs m (al_t L + 3168) [C1 (Z_to_bv 8 0)]),
    forall (TFS : ∃ fs : Z, rw_cells asegs m (al_t L + 72) [C8 (Z_to_bv 64 fs)] ∧ (fs = 0 ∨ fs = al_fake L)),
    forall (TSH : wr_at asegs m (shad ATOP) (shlen (al_top L - ATOP))),
    forall (CLS : ∀ c : Z, 1 <= c < K_NUM_CLASSES → aregion_cells L st m c ∧ afreearray L st X m c ∧ aslots L st X m c ∧ aslot_shadow L st X m c),
    forall (AQ : AQUAR_at L st X Q m),
    forall (HS : ASEC L st X m),
    forall (HD : ADEPOT DI L m),
    forall (HRO : arelro m),
    forall (HRT2 : arep_rt2 m),
    forall (AVL : ∀ c : Z, 1 <= c < K_NUM_CLASSES → ashadow_avail L st m c),
    forall (RT3 : arep_rt3 m),
    forall (HC : 1 <= c < K_NUM_CLASSES),
    forall (KR : 0 <= k < ndist st c),
    forall (N0 : 0 <= n <= AREQMAX),
    let S : Z := size_of_class c in
    forall (FIT0 : rounded_size n + rz_size n <= S),
    forall (B10 : 0 <= b1 < 256),
    forall (AT0 : Z.land b1 3 = 1),
    forall (CTX0 : 0 <= ctx < 2 ^ 31),
    forall (HM16 : (UB - 16) mod 16 = 0),
    forall (UB16 : UB mod 16 = 0),
    forall (ABUB : AB + 16 <= UB),
    forall (ABHM : AB <= UB - 16),
    forall (HLO : 17594333495296 <= UB - 16),
    forall (UBS : UB + rup n 8 <= AB + S),
    forall (ABCE : AB + S <= ATOP),
    forall (HHI : UB - 16 + 16 + rup n 8 <= ATOP),
    forall (N65 : n <= 65536),
    forall (NQM : n <= Q_MAX),
    forall (ABLO : 17594333495296 <= AB),
    forall (RUP : n <= rup n 8 <= n + 7),
    forall (RUP8 : rup n 8 mod 8 = 0),
    forall (S8 : 8 <= S - rz_size n),
    forall (S16 : 16 <= S <= 65536),
    forall (SM16 : S mod 16 = 0),
    forall (AL16 : AB mod 16 = 0),
    forall (G1 : aregion L c <= AB),
    forall (G2 : AB + S <= aregion L c + c_allocated_user (get_cls st c)),
    forall (G3 : c_allocated_user (get_cls st c) <= c_mapped_user (get_cls st c)),
    forall (G4 : c_mapped_user (get_cls st c) <= K_FREEARR_OFF),
    forall (G5 : al_space_beg L <= AB),
    forall (G6 : AB + S <= al_space_beg L + K_SPACE_SIZE),
    forall (G7 : 17594333495296 <= AB),
    forall (G8 : AB + S <= ATOP),
    forall (R8 : aregion L c mod 8 = 0),
    forall (M8 : c_mapped_user (get_cls st c) mod 8 = 0),
    forall (DT : boxed (al_t L + 4096 <= AB ∨ AB + S <= al_t L)),
    forall (DC : boxed (al_ctx L + 65536 <= AB ∨ AB + S <= al_ctx L)),
    forall (DN : boxed (al_nodes L + 1048576 <= AB ∨ AB + S <= al_nodes L)),
    forall (DSO : boxed (al_store L + 8388608 <= AB ∨ AB + S <= al_store L)),
    forall (DF : boxed (al_fake L + 11571200 <= AB ∨ AB + S <= al_fake L)),
    forall (SE : shad UB = shad AB + shlen (rz_size n)),
    forall (GR3 : 2 <= shlen (rz_size n)),
    forall (GE : gq = granules n),
    forall (G0 : 0 <= gq),
    forall (GFS : shlen (rz_size n) + granules n <= shlen S),
    forall (SHLO : 2201439137792 <= shad AB),
    forall (SHHI : shad AB + shlen S <= 17594333495296),
    forall (SHM1 : shad (aregion L c) <= shad AB),
    forall (SHM2 : shad AB + shlen S <= shad (aregion L c) + shlen (c_mapped_user (get_cls st c))),
    forall (RZ1 : 16 <= rz_size n <= 2048),
    forall (RZ2 : rz_size n mod 16 = 0),
    forall (TL1 : sclr (al_t L) 4096),
    forall (TL2 : al_t L + 4096 <= ATOP),
    forall (TL3 : al_t L mod 4096 = 0),
    forall (TL4 : iclr (al_t L) 4096),
    forall (CL1 : sclr (al_ctx L) 65536),
    forall (CL2 : al_ctx L + 65536 <= ATOP),
    forall (CL3 : AIMG_HI <= al_ctx L),
    forall (CL4 : 0 < al_ctx L),
    forall (CL5 : boxed (al_ctx L + 4096 <= al_t L ∨ al_t L + 4096 <= al_ctx L)),
    forall (DL1 : sclr (al_nodes L) 1048576),
    forall (DL2 : al_nodes L + 1048576 <= ATOP),
    forall (DL3 : AIMG_HI <= al_nodes L),
    forall (DL4 : sclr (al_store L) 8388608),
    forall (DL5 : al_store L + 8388608 <= ATOP),
    forall (DL6 : AIMG_HI <= al_store L),
    forall (DL7 : boxed (al_t L + 4096 <= al_nodes L ∨ al_nodes L + 1048576 <= al_t L)),
    forall (DL8 : boxed (al_t L + 4096 <= al_store L ∨ al_store L + 8388608 <= al_t L)),
    forall (DL9 : boxed (al_ctx L + 4096 <= al_nodes L ∨ al_nodes L + 1048576 <= al_ctx L)),
    forall (DL10 : boxed (al_ctx L + 4096 <= al_store L ∨ al_store L + 8388608 <= al_ctx L)),
    forall (STK1 : al_bot L + 8388608 = al_top L),
    forall (STK2 : al_top L <= 2 ^ 47),
    forall (STK3 : ATOP - 160 <= al_bot L <= ATOP + 3936),
    forall (SP1 : 17594333495296 <= al_space_beg L),
    forall (SP2 : al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP),
    forall (SP3 : al_space_beg L mod K_ALIGN = 0),
    forall (SP4 : 0 <= al_space_beg L < 2 ^ 47),
    forall (RES : al_res L mod 4096 = 0 ∧ 4096 <= al_res L ∧ al_res L + 137439023104 <= ATOP ∧ sclr (al_res L) 137439023104 ∧ iclr (al_res L) 137439023104),
    forall (OT : al_t L mod 4096 = 0 ∧ 4096 <= al_t L ∧ al_t L + 4096 <= ATOP ∧ sclr (al_t L) 4096 ∧ iclr (al_t L) 4096),
    forall (OC : al_ctx L mod 4096 = 0 ∧ 4096 <= al_ctx L ∧ al_ctx L + 65536 <= ATOP ∧ sclr (al_ctx L) 65536 ∧ iclr (al_ctx L) 65536),
    forall (ON : al_nodes L mod 4096 = 0 ∧ 4096 <= al_nodes L ∧ al_nodes L + 1048576 <= ATOP ∧ sclr (al_nodes L) 1048576 ∧ iclr (al_nodes L) 1048576),
    forall (OS : al_store L mod 4096 = 0 ∧ 4096 <= al_store L ∧ al_store L + 8388608 <= ATOP ∧ sclr (al_store L) 8388608 ∧ iclr (al_store L) 8388608),
    forall (kT : Z),
    forall (TBND : 0 <= kT <= 1 ∧ al_t L + 4096 <= 2147446784 + kT * 18446744073709551616 ∧ 17594333495296 * kT <= al_t L),
    forall (jT : Z),
    forall (TIMG : 0 <= jT <= 1 ∧ al_t L + 4096 <= AddrAU.img_lo + jT * 18446744073709551616 ∧ AddrAU.img_hi * jT <= al_t L),
    forall (Ci : AddrAU.img_hi <= al_ctx L),
    forall (kC : Z),
    forall (CBND : 0 <= kC <= 1 ∧ al_ctx L + 65536 <= 2147446784 + kC * 18446744073709551616 ∧ 17594333495296 * kC <= al_ctx L),
    forall (Ni : AddrAU.img_hi <= al_nodes L),
    forall (kN : Z),
    forall (NBND : 0 <= kN <= 1 ∧ al_nodes L + 1048576 <= 2147446784 + kN * 18446744073709551616 ∧ 17594333495296 * kN <= al_nodes L),
    forall (Si : AddrAU.img_hi <= al_store L),
    forall (kS : Z),
    forall (SBND : 0 <= kS <= 1 ∧ al_store L + 8388608 <= 2147446784 + kS * 18446744073709551616 ∧ 17594333495296 * kS <= al_store L),
    forall (RHI : 17594333495296 <= al_res L),
    forall (RSP : al_res L + 4096 <= al_space_beg L <= al_res L + 65536),
    forall (D_t_res : boxed (al_t L + 4096 <= al_res L ∨ al_res L + 137439023104 <= al_t L)),
    forall (D_n_res : boxed (al_nodes L + 1048576 <= al_res L ∨ al_res L + 137439023104 <= al_nodes L)),
    forall (D_s_res : boxed (al_store L + 8388608 <= al_res L ∨ al_res L + 137439023104 <= al_store L)),
    forall (D_c_res : boxed (al_ctx L + 65536 <= al_res L ∨ al_res L + 137439023104 <= al_ctx L)),
    forall (D_c_n : boxed (al_ctx L + 65536 <= al_nodes L ∨ al_nodes L + 1048576 <= al_ctx L)),
    forall (D_c_s : boxed (al_ctx L + 65536 <= al_store L ∨ al_store L + 8388608 <= al_ctx L)),
    forall (D_c_t : boxed (al_ctx L + 65536 <= al_t L ∨ al_t L + 4096 <= al_ctx L)),
    forall (SPR : 0 <= bv_unsigned sp < 2 ^ 64),
    forall (EAB : AB = aslot_addr L c k),
    forall (EUB : UB = AB + rz_size n),
    forall (ES : S = size_of_class c),
    forall (EHM : fhm L c k n = UB - 16),
    forall (UB16' : UB mod 8 = 0),
    forall (UJR : junk_at m (UB + 8) (S - rz_size n - 8)),
    forall (LH : 16 < rz_size n → rw_cells asegs m AB [C8 (Z_to_bv 64 AMAGIC); C8 (Z_to_bv 64 (UB - 16))] ∧ junk_at m (AB + 16) (rz_size n - 32)),
    forall (SHA : rw_cells asegs m (shad AB) [CB (Z.to_nat (shlen (rz_size n))) (repeat (Z_to_bv 8 250) (Z.to_nat (shlen (rz_size n))))]),
    forall (SHR : rw_cells asegs m (shad UB + gq) [CB (Z.to_nat (shlen S - shlen (rz_size n) - gq)) (repeat (Z_to_bv 8 250) (Z.to_nat (shlen S - shlen (rz_size n) - gq)))]),
    forall (QK : rw_cells asegs m AQ_MAX [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64 Q_CACHE)]),
    forall (MX : rw_cells asegs m AQ_MUTEX [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]),
    forall (QC : rw_cells asegs m (aq_tcache L) [C8 (Z_to_bv 64 (Z.of_nat (length (a_qloc st)))); C8 (Z_to_bv 64 (qfirst L (q_loc Q))); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 (a_qloc_bytes st))]),
    forall (ABL : abatches L m (a_qloc st) (q_loc Q)),
    forall (GCQ : rw_cells asegs m AQ_GCACHE [C8 (Z_to_bv 64 (Z.of_nat (length (a_qglob st)))); C8 (Z_to_bv 64 (qfirst L (q_glob Q))); C8 (Z_to_bv 64 (qlast L (q_glob Q))); C8 (Z_to_bv 64 (a_qglob_bytes st))]),
    forall (ABG : abatches L m (a_qglob st) (q_glob Q)),
    forall (FL : rw_cells asegs m AIA_FLAG [C1 (Z_to_bv 8 (if q_ia Q then 1 else 0)); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]),
    forall (IAS : stk asegs m AIA_BASE (AIA_BASE + AIA_SIZE)),
    forall (IAM : q_ia Q = true → ∀ j : Z, 0 <= j < AIA_MAP1_LEN / 8 → bytes_at asegs m (AIA_MAP1 + 8 * j) (le8 (Z_to_bv 64 0))),
    forall (CP : qcoupled L st X Q),
    forall (NUM : qnum st),
    forall (NB1 : a_qloc_bytes st = batches_bytes (a_qloc st)),
    forall (NB2 : a_qglob_bytes st = batches_bytes (a_qglob st)),
    forall (NF : Forall (fun (b : abatch) => Q_BATCH_BYTES <= b_size b) (a_qloc st ++ a_qglob st)),
    forall (NC : a_qloc_bytes st <= Q_CACHE),
    forall (NM : a_qglob_bytes st <= Q_MAX),
    forall (LN1 : length (q_loc Q) = length (a_qloc st)),
    forall (LN2 : length (q_glob Q) = length (a_qglob st)),
    forall (ND2 : List.NoDup (map qb_slot (q_loc Q ++ q_glob Q))),
    forall (BSI : ∀ k : Z, In k (map qb_slot (q_loc Q ++ q_glob Q)) ↔ ∃ b : xbusy, In b (x_busy X) ∧ xb_st b = BBatch ∧ xb_class b = K_BATCH_CLASS ∧ xb_slot b = k),
    forall (CNT : enq_app st (CPrim c n) = None → 0 < c_count (get_cls st K_BATCH_CLASS)),
    forall (EAPP0 : enq_app st (CPrim c n) = None),
    forall (SB1 : a_qloc_bytes st2 = a_qloc_bytes st + ek_delta ek n),
    forall (SB2 : a_qglob_bytes st2 = a_qglob_bytes st),
    forall (SB3 : a_qglob st2 = a_qglob st),
    forall (ED0 : 0 <= ek_delta ek n <= n + 8192),
    forall (EBK : eb = lst ∨ enq_is_app st = false ∧ eb = abatch_addr L k24),
    forall (EBB : eb = lst ∨ ∃ kk : Z, eb = abatch_addr L kk ∧ 0 <= kk < ndist st K_BATCH_CLASS ∧ ¬ In kk (map qb_slot (q_loc Q ++ q_glob Q))),
    forall (GL : g_lst g = qlast L (q_glob Q)),
    forall (GLST : gl = (if Q_CACHE <? a_qloc_bytes st + ek_delta ek n then qlast L (q_glob Q) else lst)),
    forall (BGEO : ∀ q : qbatchc, In q (q_loc Q ++ q_glob Q) → aregion L K_BATCH_CLASS <= abatch_addr L (qb_slot q) ∧ abatch_addr L (qb_slot q) + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS) ∧ al_res L + 4096 <= abatch_addr L (qb_slot q) ∧ abatch_addr L (qb_slot q) + 8192 <= al_res L + 137439023104),
    forall (A24 : c_allocated_user (get_cls st K_BATCH_CLASS) <= K_FREEARR_OFF),
    forall (LSTF : lst = 0 ∨ (∃ q : qbatchc, In q (q_loc Q) ∧ lst = abatch_addr L (qb_slot q)) ∧ aregion L K_BATCH_CLASS <= lst ∧ lst + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS) ∧ al_res L + 4096 <= lst ∧ lst + 8192 <= al_res L + 137439023104),
    forall (GDR : g_drain g = (Q_CACHE <? a_qloc_bytes st + ek_delta ek n)),
    forall (GLF : g_drain g = false ∧ gl = lst ∨ g_drain g = true ∧ gl = qlast L (q_glob Q) ∧ (gl = 0 ∨ (∃ q : qbatchc, In q (q_glob Q) ∧ gl = abatch_addr L (qb_slot q)) ∧ aregion L K_BATCH_CLASS <= gl ∧ gl + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS) ∧ al_res L + 4096 <= gl ∧ gl + 8192 <= al_res L + 137439023104)),
    forall (EBF : eb = 0 ∨ aregion L K_BATCH_CLASS <= eb ∧ eb + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS) ∧ al_res L + 4096 <= eb ∧ eb + 8192 <= al_res L + 137439023104),
    forall (ELST : lst = qlast L (q_loc Q)),
    forall (EEB : eb = ek_b ek lst),
    forall (EGL : gl = dk_glst g lst),
    forall (EGQ : gq = shlen (rup n 8)),
    forall (MUn : munch [(bv_unsigned sp - 4096, bv_unsigned sp); (AddrAU.d__ZN6__asanL8instanceE + 880, AddrAU.d__ZN6__asanL8instanceE + 920); (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE, AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + (addr! AIA_SIZE)); (AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE, AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE + 4); (AddrAU.d__ZN11__sanitizerL10stackStoreE, AddrAU.d__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE18stacktrace_printer); (al_t L + 80, al_t L + 112); (al_t L + 2128, al_t L + 2132); (al_t L + 2784, al_t L + 2792); (al_t L + 2800, al_t L + 3169); (UB - 16, UB + 8); (shad UB, shad UB + gq); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608); (lst, lst + qsz lst); (eb, eb + 8192); (gl, gl + 8)] m m'),
    forall (EBNZ : 17594333495296 <= eb),
    forall (KF : kfactsF (bv_unsigned sp) (al_t L) AB S UB gq (al_nodes L) (al_store L) (al_res L) (al_ctx L) lo (shlen (rz_size n)) (shlen S) lst eb gl),
    forall (SC : same_core st st'),
    forall (ECIN : a_cinit st' = a_cinit st),
    forall (ELIVE : a_live st' = a_live st),
    forall (ENEXT : a_next st' = a_next st),
    forall (ESB : a_space_beg st' = a_space_beg st),
    forall (EPA : a_ptr_array st' = a_ptr_array st),
    forall (CLa : enq_is_app st = true → a_cls st' = a_cls st),
    forall (CLb : enq_is_app st = false → a_cls st' = <[K_BATCH_CLASS:=cls_set_count (c_count (get_cls st K_BATCH_CLASS) - 1) (get_cls st K_BATCH_CLASS)]> (a_cls st)),
    forall (ENRES : a_nres st' = a_nres st),
    forall (ENSEC : a_nsec st' = a_nsec st),
    forall (GCo : ∀ c : Z, c ≠ K_BATCH_CLASS → get_cls st' c = get_cls st c),
    forall (M24a : c_mapped_user (get_cls st' K_BATCH_CLASS) = c_mapped_user (get_cls st K_BATCH_CLASS)),
    forall (M24b : c_allocated_user (get_cls st' K_BATCH_CLASS) = c_allocated_user (get_cls st K_BATCH_CLASS)),
    forall (M24c : c_num_freed (get_cls st' K_BATCH_CLASS) = c_num_freed (get_cls st K_BATCH_CLASS)),
    forall (M24d : c_mapped_free_array (get_cls st' K_BATCH_CLASS) = c_mapped_free_array (get_cls st K_BATCH_CLASS)),
    let X' : aconc := xbatch X k24 in
    forall (GC24 : get_cls st' K_BATCH_CLASS = (if enq_is_app st then get_cls st K_BATCH_CLASS else cls_set_count (c_count (get_cls st K_BATCH_CLASS) - 1) (get_cls st K_BATCH_CLASS))),
    forall (GCo' : ∀ c' : Z, c' ≠ K_BATCH_CLASS → get_cls st' c' = get_cls st c'),
    forall (NDS : ∀ c' : Z, ndist st' c' = ndist st c'),
    forall (MC' : ∀ c' : Z, max_count st' c' = max_count st c'),
    forall (WF' : awf L st' X'),
    forall (RT' : arep_rt L m'),
    forall (INST' : ainstance L st' m'),
    forall (HRO' : arelro m'),
    forall (HRT2' : arep_rt2 m'),
    forall (RT3' : arep_rt3 m'),
    forall (THR' : athread L st' X' m'),
    forall (SEPQ : ∀ q : qbatchc, In q (q_loc Q ++ q_glob Q) → AB + S <= abatch_addr L (qb_slot q) ∨ abatch_addr L (qb_slot q) + 8192 <= AB),
    forall (SEPK : enq_is_app st = false → AB + S <= abatch_addr L k24 ∨ abatch_addr L k24 + 8192 <= AB),
    forall (SEPL : lst = 0 ∨ AB + S <= lst ∨ lst + 8192 <= AB),
    forall (SEPE : eb = 0 ∨ AB + S <= eb ∨ eb + 8192 <= AB),
    forall (SEPG : gl = 0 ∨ AB + S <= gl ∨ gl + 8192 <= AB),
    forall (BDIS : ∀ q1 q2 : qbatchc, In q1 (q_loc Q ++ q_glob Q) → In q2 (q_loc Q ++ q_glob Q) → abatch_addr L (qb_slot q1) = abatch_addr L (qb_slot q2) ∨ abatch_addr L (qb_slot q1) + 8192 <= abatch_addr L (qb_slot q2) ∨ abatch_addr L (qb_slot q2) + 8192 <= abatch_addr L (qb_slot q1)),
    forall (KDIS : ∀ q : qbatchc, In q (q_loc Q ++ q_glob Q) → enq_is_app st = false → abatch_addr L k24 + 8192 <= abatch_addr L (qb_slot q) ∨ abatch_addr L (qb_slot q) + 8192 <= abatch_addr L k24),
    forall (RC : ∀ c1 c2 : Z, c1 < c2 → aregion L c1 + K_REGION <= aregion L c2),
    forall (CLS' : ∀ c'' : Z, 1 <= c'' < K_NUM_CLASSES → aregion_cells L st' m' c'' ∧ afreearray L st' X' m' c'' ∧ aslots L st' X' m' c'' ∧ aslot_shadow L st' X' m' c''),
    forall (AVL' : ∀ c'' : Z, 1 <= c'' < K_NUM_CLASSES → ashadow_avail L st' m' c''),
    forall (HS' : ASEC L st' X' m'),
    forall (BL' : ablocks L st' X' LB),
    forall (FKD : ∀ cls FA sz : Z, In {| ab_kind := ABFake cls; ab_addr := FA; ab_size := sz |} LB → al_fake L <= FA ∧ 0 <= sz ∧ FA + sz <= al_fake L + 11571200),
    forall (FKO : al_fake L mod 4096 = 0 ∧ 4096 <= al_fake L ∧ al_fake L + 11571200 <= ATOP ∧ sclr (al_fake L) 11571200 ∧ iclr (al_fake L) 11571200),
    forall (FKi : AddrAU.img_hi <= al_fake L),
    forall (FKa : al_fake L + 11571200 <= ATOP),
    forall (kF : Z),
    forall (FBND : 0 <= kF <= 1 ∧ al_fake L + 11571200 <= 2147446784 + kF * 18446744073709551616 ∧ 17594333495296 * kF <= al_fake L),
    forall (D_t_f : boxed (al_t L + 4096 <= al_fake L ∨ al_fake L + 11571200 <= al_t L)),
    forall (D_f_res : boxed (al_fake L + 11571200 <= al_res L ∨ al_res L + 137439023104 <= al_fake L)),
    forall (D_n_f : boxed (al_nodes L + 1048576 <= al_fake L ∨ al_fake L + 11571200 <= al_nodes L)),
    forall (D_s_f : boxed (al_store L + 8388608 <= al_fake L ∨ al_fake L + 11571200 <= al_store L)),
    forall (HFK' : AFK L LB m'),
    forall (GNB : g_nb g = Z.of_nat (length (a_qglob st))),
    forall (GFST : g_fst g = qfirst L (q_glob Q)),
    forall (GQB : g_qb g = a_qglob_bytes st),
    forall (GFU : g_full g = match a_qglob st with | [] => false | _ :: _ => true end),
    forall (NUM' : B st'),
    forall (DRN : Q_CACHE < a_qloc_bytes st2 → a_qloc st' = [] ∧ a_qloc_bytes st' = 0 ∧ a_qglob st' = a_qglob st2 ++ a_qloc st2 ∧ a_qglob_bytes st' = a_qglob_bytes st2 + a_qloc_bytes st2),
    forall (NDR : a_qloc_bytes st2 <= Q_CACHE → st' = st2),
    forall (QK' : aquar_glob_const_mb qmb m'),
    forall (IA' : aintal true m'),
    forall (BLST : ∀ q : qbatchc, In q (q_loc Q ++ q_glob Q) → abatch_addr L (qb_slot q) ≠ lst → abatch_addr L (qb_slot q) + 8192 <= lst ∨ lst + 8192 <= abatch_addr L (qb_slot q) ∨ lst = 0),
    forall (BFR : ∀ q : qbatchc, In q (q_loc Q ++ q_glob Q) → abatch_addr L (qb_slot q) ≠ lst → abatch_addr L (qb_slot q) ≠ gl → disjoint_from [(bv_unsigned sp - 4096, bv_unsigned sp); (AddrAU.d__ZN6__asanL8instanceE + 880, AddrAU.d__ZN6__asanL8instanceE + 920); (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE, AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + (addr! AIA_SIZE)); (AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE, AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE + 4); (AddrAU.d__ZN11__sanitizerL10stackStoreE, AddrAU.d__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE18stacktrace_printer); (al_t L + 80, al_t L + 112); (al_t L + 2128, al_t L + 2132); (al_t L + 2784, al_t L + 2792); (al_t L + 2800, al_t L + 3169); (UB - 16, UB + 8); (shad UB, shad UB + gq); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608); (lst, lst + qsz lst); (eb, eb + 8192); (gl, gl + 8)] (abatch_addr L (qb_slot q)) 8192),
    aheap_pres CI LB (bv_unsigned sp) m m' ∧ AHEAP_mb qmb B (AHQ DI ASEC AFK) L RNG st' LB m'.
Proof.
  intros qmb B L RNG sp m st LB X Q c k n b1 ctx lo k24 l1 l2 stj chunks ALO ARNG AR BL HFK XB N1 pend PEND EA st2 st' NUMB ek lst EK CEIL LO m' g AB UB id sj' eb gl gq WM MI' IDR HDR' FC' SH' QC' EKP MX' DKP' STATS' LSJ' UW' FL' IAS' IAM' DEP' NEWF WF RT INST T0 T40 CACHES CSTATS STATS0 UNW TFS TSH CLS AQ HS HD HRO HRT2 AVL RT3 HC KR N0 S FIT0 B10 AT0 CTX0 HM16 UB16 ABUB ABHM HLO UBS ABCE HHI N65 NQM ABLO RUP RUP8 S8 S16 SM16 AL16 G1 G2 G3 G4 G5 G6 G7 G8 R8 M8 DT DC DN DSO DF SE GR3 GE G0 GFS SHLO SHHI SHM1 SHM2 RZ1 RZ2 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RES OT OC ON OS kT TBND jT TIMG Ci kC CBND Ni kN NBND Si kS SBND RHI RSP D_t_res D_n_res D_s_res D_c_res D_c_n D_c_s D_c_t SPR EAB EUB ES EHM UB16' UJR LH SHA SHR QK MX QC ABL GCQ ABG FL IAS IAM CP NUM NB1 NB2 NF NC NM LN1 LN2 ND2 BSI CNT EAPP0 SB1 SB2 SB3 ED0 EBK EBB GL GLST BGEO A24 LSTF GDR GLF EBF ELST EEB EGL EGQ MUn EBNZ KF SC ECIN ELIVE ENEXT ESB EPA CLa CLb ENRES ENSEC GCo M24a M24b M24c M24d X' GC24 GCo' NDS MC' WF' RT' INST' HRO' HRT2' RT3' THR' SEPQ SEPK SEPL SEPE SEPG BDIS KDIS RC CLS' AVL' HS' BL' FKD FKO FKi FKa kF FBND D_t_f D_f_res D_n_f D_s_f HFK' GNB GFST GQB GFU NUM' DRN NDR QK' IA' BLST BFR.
  pose proof (KF_img _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kimg.
  pose proof (KF_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Klow.
  pose proof (KF_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Khi.
  pose proof (KF_shad _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kshad.
  pose proof (KF_ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_c_t) (unbxF D_c_res) (unbxF D_c_n) (unbxF D_c_s)) as Kctx.
  pose proof (KF_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF DL7) (unbxF DL8)) as Kt.
  pose proof (KF_res _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF D_n_res) (unbxF D_s_res)) as Kres.
  pose proof (KF_obj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kobj.
  assert (HQ' : exists Q', AQUAR_mb qmb B L st' X' Q' m').
  { subst ek. unfold ek_of in EKP, EK, QC', DKP', EEB, SB1, GDR, GL, GLST.
    rewrite EA in EKP, EK, QC', DKP', EEB, SB1, GDR, GLST; cbn [ek_nb ek_fst ek_lst ek_delta ek_b ek_post ek_pre] in EKP, EK, QC', DKP', EEB, SB1, GDR, GL, GLST.
    - (* [comment removed for export] *)
      destruct (NEWF EA) as (NK24 & NB24 & KK24 & NIB & JK & FK & CIN & POS).
      destruct EKP as (C24' & [stj' SJ'] & NBc & NAc & [bs NJc] & OLDc).
      pose proof EAPP0 as EAPP.
      set (nbt := mkABatch 1 (n + 8192) [CPrim c n]) in *.
      set (qn := mkQB k24 [k]) in *.
      assert (Q2 : a_qloc st2 = a_qloc st ++ [nbt] /\ a_qloc_bytes st2 = a_qloc_bytes st + (n + 8192) /\ a_qglob st2 = a_qglob st /\ a_qglob_bytes st2 = a_qglob_bytes st).
      { subst st2. unfold st_enq. rewrite EAPP. pose proof (enq_new_core (CPrim c n) st) as (_ & E1 & E2 & _ & E3 & E4 & _).
        rewrite E1, E2, E3, E4. subst nbt. cbn [chunk_size]. unfold Q_BATCH_BYTES.
        split; [reflexivity|]. split; [clear; lia|]. split; reflexivity. }
      destruct Q2 as (QL2 & QB2 & QG2 & QGB2).
      assert (FSTE : (if match a_qloc st with [] => false | _ :: _ => true end then qfirst L (q_loc Q) else abatch_addr L k24) = qfirst L (q_loc Q ++ [qn])).
      { rewrite qfirst_app_r. subst qn; cbn [qb_slot]. generalize LN1. clear. generalize (a_qloc st) (q_loc Q).
        intros [|x1 r1] [|x2 r2] LL; cbn in LL; first [reflexivity | discriminate]. }
      rewrite FSTE in QC'. rewrite FSTE in DKP'.
      assert (QLST' : qlast L (q_loc Q ++ [qn]) = abatch_addr L k24) by (subst qn; apply qlast_app1).
      (* [comment removed for export] *)
      assert (GNL : forall q, In q (q_glob Q) -> abatch_addr L (qb_slot q) <> lst).
      { intros q Hq E. assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; exact Hq).
        destruct LSTF as [Z0|((q' & Hq' & Eq') & _)].
        - destruct (BGEO q INq) as (_ & _ & F3 & _). clear -F3 RES RHI E Z0. lia.
        - apply in_split in Hq. destruct Hq as (gs1 & gs2 & EQg). apply in_split in Hq'. destruct Hq' as (qs1 & qs2 & EQl).
          apply (bslots_nodup_split L st X Q CP qs1 q' (qs2 ++ gs1) q gs2); [rewrite EQl, EQg; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity|].
          pose proof (bslot_range L st X Q WF CP q INq). pose proof (bslot_range L st X Q WF CP q' ltac:(apply in_or_app; left; rewrite EQl; apply in_or_app; right; left; reflexivity)).
          rewrite Eq' in E. unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. clear -E. lia. }
      (* [comment removed for export] *)
      assert (ABO' : abatches_to L m' (a_qloc st) (q_loc Q) (abatch_addr L k24)).
      { destruct (a_qloc st) as [|b0 l0] eqn:QL0.
        - replace (q_loc Q) with (@nil qbatchc) by (destruct (q_loc Q); [reflexivity| cbn in LN1; discriminate]). exact I.
        - cbv iota beta in OLDc. destruct OLDc as [OLD1 OLD2]. rewrite <- QL0 in *.
          assert (LNE : a_qloc st <> []) by (rewrite QL0; discriminate).
          assert (QL : a_qloc st = removelast (a_qloc st) ++ [List.last (a_qloc st) dummy_batch]) by (apply app_removelast_last; exact LNE).
          assert (LQ : (0 < length (q_loc Q))%nat) by (rewrite LN1, QL0; cbn; clear; lia).
          assert (QQ : q_loc Q = removelast (q_loc Q) ++ [List.last (q_loc Q) dummy_qb]) by (apply app_removelast_last; destruct (q_loc Q); [cbn in LQ; clear -LQ; lia| discriminate]).
          set (l := removelast (a_qloc st)) in *. set (bl := List.last (a_qloc st) dummy_batch) in *.
          set (ql := removelast (q_loc Q)) in *. set (qz := List.last (q_loc Q) dummy_qb) in *.
          assert (LNl : length ql = length l) by (rewrite QQ, QL, !length_app in LN1; cbn in LN1; clear -LN1; lia).
          assert (QLST : lst = abatch_addr L (qb_slot qz)) by (rewrite ELST, QQ; apply qlast_app1).
          assert (FULL : b_count bl = Q_BATCH).
          { pose proof EA as EA0. unfold enq_is_app in EA0. rewrite QL, rev_unit in EA0. cbv iota beta in EA0.
            revert EA0. destruct (Z.eqb_spec (b_count bl) Q_BATCH) as [E|NE]; intros EA0; [exact E| discriminate]. }
          unfold abatches in ABL. rewrite QL, QQ in ABL. apply abatches_to_app in ABL; [| exact LNl]. destruct ABL as [ABl ABz].
          cbn [abatches_to qaddrs map hd] in ABz. destruct ABz as [(Z1 & Z2 & Z3 & Z4 & Z5 & Z6) _].
          rewrite QL, QQ. apply abatches_to_app; [exact LNl|]. split.
          + cbn [qaddrs map hd]. eapply abatches_to_frame; [exact MUn | exact WM | exact ABl |].
            intros q Hq. assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; left; rewrite QQ; apply in_or_app; left; exact Hq).
            assert (NEq : abatch_addr L (qb_slot q) <> lst).
            { rewrite QLST. intros E. apply in_split in Hq. destruct Hq as (qs1 & qs2 & EQl).
              apply (bslots_nodup_split L st X Q CP qs1 q qs2 qz (q_glob Q)); [rewrite QQ, EQl; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity|].
              pose proof (bslot_range L st X Q WF CP q INq). pose proof (bslot_range L st X Q WF CP qz ltac:(apply in_or_app; left; rewrite QQ; apply in_or_app; right; left; reflexivity)).
              unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. clear -E. lia. }
            apply BFR; [exact INq | exact NEq |].
            destruct GLF as [[_ E]|(GD & GQL & [Z0|((qg & Hqg & Eqg) & _)])]; [rewrite E; exact NEq| rewrite Z0; destruct (BGEO q INq) as (_ & _ & F3 & _); clear -F3 RES RHI; lia|].
            rewrite Eqg. intros E. apply in_split in Hq. destruct Hq as (qs1 & qs2 & EQl). apply in_split in Hqg. destruct Hqg as (gs1 & gs2 & EQg).
            apply (bslots_nodup_split L st X Q CP qs1 q (qs2 ++ [qz] ++ gs1) qg gs2); [rewrite QQ, EQl, EQg; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity|].
            pose proof (bslot_range L st X Q WF CP q INq). pose proof (bslot_range L st X Q WF CP qg ltac:(apply in_or_app; right; rewrite EQg; apply in_or_app; right; left; reflexivity)).
            unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. clear -E. lia.
          + cbn [abatches_to]. split; [| exact I].
            unfold abatch_cells. cbv zeta. change (hd (abatch_addr L k24) (qaddrs L [])) with (abatch_addr L k24). rewrite <- QLST.
            split; [rewrite FULL; exact OLD1|]. split; [exact OLD2|]. split; [| split; [exact Z4| split; [exact Z5| exact Z6]]].
            rewrite FULL. replace (Q_BATCH_BYTES - 24 - 8 * Q_BATCH) with 0 by reflexivity. unfold Q_BATCH. apply junk_nil; (destruct LSTF as [Z0|(_ & _ & _ & F3 & F4)]; [clear -Z0; lia | atop_facts; clear -F3 F4 RES RHI; lia]). }
      (* [comment removed for export] *)
      assert (ABN' : abatch_cells L m' nbt qn 0).
      { unfold abatch_cells. cbv zeta. subst nbt qn. cbn [qb_slot qb_ks b_size b_count b_chunks]. rewrite qhdrs_cons. cbn [qhdrs app map qhdr]. rewrite <- EAB, <- EUB.
        split; [exact NBc|]. split; [exact NAc|]. split; [exists bs; unfold Q_BATCH_BYTES; exact NJc|]. split; [reflexivity|]. split; [reflexivity| unfold Q_BATCH; clear; lia]. }
      assert (ABL' : abatches_to L m' (a_qloc st ++ [nbt]) (q_loc Q ++ [qn]) 0).
      { apply abatches_to_app; [exact LN1|]. split; [cbn [qaddrs map hd]; subst qn; cbn [qb_slot]; exact ABO'|]. cbn [abatches_to]. split; [exact ABN'| exact I]. }
      assert (CP2 : qcoupled L st2 X' (mkQConc (q_loc Q ++ [qn]) (q_glob Q) true pend)).
      { subst X' qn nbt.
        apply (qcoupled_new_pend L st X Q c k n b1 ctx l1 l2 st2 k24 (c_count (get_cls st K_BATCH_CLASS)) (n + 8192) true pend XB WF CP PEND eq_refl POS NK24 KK24 NIB QL2 QG2). }
      destruct (Z.lt_ge_cases Q_CACHE (a_qloc_bytes st2)) as [DR|NDRN].
      + (* [comment removed for export] *)
        destruct (DRN DR) as (QL3 & QB3 & QG3 & QGB3).
        assert (GD : g_drain g = true) by (rewrite GDR; apply Z.ltb_lt; rewrite <- QB2; exact DR).
        unfold tcache_post in QC'. rewrite GD in DKP', QC'.
        destruct DKP' as [GC' GLN].
        (* mmap-port (AQDrainKit): the quarantine after the transfer, from the cells *)
        exists (mkQConc [] (q_glob Q ++ (q_loc Q ++ [qn])) true pend).
        apply (aquar_drain qmb B L st2 st' X' (mkQConc (q_loc Q ++ [qn]) (q_glob Q) true pend) m'); cbn [q_loc q_glob q_ia q_pend].
        * exact QL3.
        * exact QB3.
        * exact QG3.
        * exact QGB3.
        * rewrite QG2. exact LN2.
        * exact QK'.
        * exact QC'.
        * rewrite QG2, QL2, QGB2, QB2.
          rewrite length_app, Nat2Z.inj_add, <- GNB. rewrite length_app. cbn [length]. rewrite Nat2Z.inj_add. change (Z.of_nat 1) with 1.
          rewrite qlast_app by (intros Enil; apply app_eq_nil in Enil; destruct Enil as [_ Enil]; discriminate). rewrite QLST'.
          assert (FE : qfirst L (q_glob Q ++ q_loc Q ++ [qn]) = (if g_full g then g_fst g else qfirst L (q_loc Q ++ [qn]))).
          { rewrite GFU, GFST. destruct (a_qglob st) eqn:QG0.
            - replace (q_glob Q) with (@nil qbatchc) by (destruct (q_glob Q); [reflexivity| cbn in LN2; discriminate]). reflexivity.
            - apply qfirst_app. destruct (q_glob Q); [cbn in LN2; discriminate| discriminate]. }
          rewrite FE, <- GQB. exact GC'.
        * (* the old global batches, relinked to the old local list *)
          rewrite QG2. rewrite hd_qaddrs by (intros Enil; apply app_eq_nil in Enil; destruct Enil as [_ Enil]; discriminate).
          apply (abatches_relink L _ m m' (a_qglob st) (q_glob Q) (qfirst L (q_loc Q ++ [qn])) MUn WM LN2 ABG).
          -- exact (qaddrs_nodup_r L (q_loc Q) (q_glob Q) ND2).
          -- intros q Hq NE. assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; exact Hq).
             apply BFR; [exact INq | exact (GNL q Hq) | rewrite EGL; unfold dk_glst; rewrite GD, GL; exact NE].
          -- intros GNE A8 kk HA HK KK0.
             assert (QQg : q_glob Q = removelast (q_glob Q) ++ [List.last (q_glob Q) dummy_qb]) by (apply app_removelast_last; exact GNE).
             set (qg := removelast (q_glob Q)) in *. set (qgz := List.last (q_glob Q) dummy_qb) in *.
             assert (QGLST : qlast L (q_glob Q) = abatch_addr L (qb_slot qgz)) by (rewrite QQg; apply qlast_app1).
             rewrite QGLST in HA, HK. unfold Q_BATCH_BYTES in HK.
             assert (GLS : gl = abatch_addr L (qb_slot qgz)) by (rewrite EGL; unfold dk_glst; rewrite GD, GL, QGLST; reflexivity).
             assert (INgzg : In qgz (q_glob Q)) by (rewrite QQg; apply in_or_app; right; left; reflexivity).
             assert (INgz : In qgz (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; exact INgzg).
             pose proof (GNL qgz INgzg) as NGL.
             destruct (BGEO qgz INgz) as (_ & _ & F3 & F4). pose proof (SEPQ qgz INgz) as SQ. pose proof (BLST qgz INgz NGL) as DL.
             pose proof (KDIS qgz INgz EA) as DE.
             apply Kres; clear -F3 F4 RES RHI SQ DL DE EEB GLS ABUB S8 EUB HA HK KK0; lia.
          -- intros GNE. rewrite GFU in GLN.
             destruct (a_qglob st) as [|bg0 lg0] eqn:QG0; [exfalso; destruct (q_glob Q); [apply GNE; reflexivity| cbn in LN2; discriminate]|].
             cbv iota beta in GLN. rewrite GL in GLN. exact GLN.
        * rewrite QL2. exact ABL'.
        * exact IA'.
        * exact CP2.
        * exact NUM'.
      + (* [comment removed for export] *)
        pose proof (NDR NDRN) as EST.
        assert (GD : g_drain g = false) by (rewrite GDR; apply Z.ltb_ge; rewrite <- QB2; exact NDRN).
        unfold tcache_post in QC'. rewrite GD in DKP', QC'.
        exists (mkQConc (q_loc Q ++ [qn]) (q_glob Q) true pend). unfold AQUAR_mb. cbn [q_loc q_glob q_ia].
        rewrite EST, QL2, QG2, QB2, QGB2.
        split; [exact QK'|]. split; [| split; [| split; [exact IA'| split]]].
        * split; [| exact ABL'].
          rewrite length_app. cbn [length]. rewrite Nat2Z.inj_add. change (Z.of_nat 1) with 1. rewrite QLST'. exact QC'.
        * split; [rewrite <- GNB, <- GFST, <- GL, <- GQB; exact DKP'|].
          unfold abatches. eapply abatches_to_frame; [exact MUn | exact WM | exact ABG |].
          intros q Hq. assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; exact Hq).
          apply BFR; [exact INq | exact (GNL q Hq) | rewrite EGL; unfold dk_glst; rewrite GD; exact (GNL q Hq)].
        * first [rewrite EST | idtac]. exact CP2.
        * first [rewrite <- EST | idtac]. exact NUM'. }
  idtac "CHECKPOINT-E".
  (* [comment removed for export] *)
  assert (HBK : forall blk, In blk LB -> disjoint_from (Wf (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) (ab_addr blk) (ab_size blk)).
  { intros [[q|cls] A' n'] Hin; cbn [ab_addr ab_size].
    - destruct (proj1 BL q A' n' Hin) as [(b & Hb & Sb & Ub & Nb)|(mb & msz & Lp & EUA & Gs)].
      + assert (NEq : xb_st b <> BQuar) by (rewrite Sb; discriminate).
        pose proof (other_key (AHQm DI ASEC AFK Q) L st X m BQuar c k n b1 ctx l1 l2 AR XB b Hb NEq) as NE1.
        destruct (busy_slot_range L st X b WF Hb) as [HCb HKb].
        pose proof (awf_fits L st X b WF Hb) as FIT. unfold xb_fits in FIT. rewrite Sb in FIT.
        pose proof (busy_of_In_nodup L st X b WF Hb) as BOF.
        unfold xb_user, xb_alloc in Ub. subst A' n'.
        set (cb := xb_class b) in *. set (kb := xb_slot b) in *.
        pose proof (slot_geo L st X cb kb ALO WF HCb HKb) as (T16 & TM16 & TAL & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & _).
        pose proof (slots_sep_any L st X cb kb c k ALO WF HCb HC HKb KR ltac:(clear -NE1; lia)) as D9. rewrite <- EAB, <- ES in D9.
        assert (DQ : forall q', In q' (q_loc Q ++ q_glob Q) ->
            aslot_addr L cb kb + size_of_class cb <= abatch_addr L (qb_slot q') \/ abatch_addr L (qb_slot q') + 8192 <= aslot_addr L cb kb).
        { intros q' Hq'. destruct (bslot_busy L st X Q CP q' Hq') as (yq & Hyq & Syq & Cyq & Kyq).
          assert (NE : cb <> K_BATCH_CLASS \/ kb <> qb_slot q').
          { destruct (Z.eq_dec cb K_BATCH_CLASS) as [E1|NE0]; [| left; exact NE0]. right. intros E2.
            pose proof (busy_of_In_nodup L st X yq WF Hyq) as BY. rewrite Cyq, Kyq, <- E1, <- E2, BOF in BY. injection BY as EE. subst yq. rewrite Sb in Syq. discriminate. }
          pose proof (slots_sep_any L st X cb kb K_BATCH_CLASS (qb_slot q') ALO WF HCb (K24) HKb (bslot_range L st X Q WF CP q' Hq') NE) as D.
          rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
        assert (DK24 : enq_is_app st = false -> aslot_addr L cb kb + size_of_class cb <= abatch_addr L k24 \/ abatch_addr L k24 + 8192 <= aslot_addr L cb kb).
        { intros EA2. destruct (NEWF EA2) as (_ & NB & KK & _).
          assert (NE : cb <> K_BATCH_CLASS \/ kb <> k24).
          { destruct (Z.eq_dec cb K_BATCH_CLASS) as [E1|NE0]; [| left; exact NE0]. right. intros E2. rewrite <- E1, <- E2, BOF in NB. discriminate. }
          pose proof (slots_sep_any L st X cb kb K_BATCH_CLASS k24 ALO WF HCb (K24) HKb KK NE) as D.
          rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
        assert (DL : lst = 0 \/ aslot_addr L cb kb + size_of_class cb <= lst \/ lst + 8192 <= aslot_addr L cb kb).
        { destruct LSTF as [Z0|((q' & Hq' & Eq') & _)]; [left; exact Z0| right]. rewrite Eq'. apply DQ. apply in_or_app; left; exact Hq'. }
        assert (DE : eb = lst \/ aslot_addr L cb kb + size_of_class cb <= eb \/ eb + 8192 <= aslot_addr L cb kb).
        { destruct EBK as [E|[EA2 E]]; [left; exact E| right]. rewrite E. exact (DK24 EA2). }
        assert (DG : gl = lst \/ gl = 0 \/ aslot_addr L cb kb + size_of_class cb <= gl \/ gl + 8192 <= aslot_addr L cb kb).
        { destruct GLF as [[_ E]|(_ & _ & [Z0|((q' & Hq' & Eq') & _)])]; [left; exact E| right; left; exact Z0| right; right].
          rewrite Eq'. apply DQ. apply in_or_app; right; exact Hq'. }
        apply Kres; [clear -P5 RSP FIT; lia | clear -P6 RSP FIT; unfold K_SPACE_SIZE in *; lia | clear -FIT; lia
                    | clear -D9 FIT ABUB S8 EUB; lia | clear -DL FIT P5 RSP RES RHI; lia | clear -DE DL FIT P5 RSP RES RHI; lia | clear -DG DL FIT P5 RSP RES RHI; lia].
      + (* [comment removed for export] *)
        cbn [sec_wf1] in Gs. destruct Gs as (Gs1 & Gs2 & Gs3 & Gs4 & Gs5 & Gs6 & (Ct & Cc & Cr & Cp & Cn & Cs & Cf & Cd)).
        pose proof (sec_facts n' ltac:(clear -Gs5; lia) Gs6) as SF. subst A'. unfold SEC_UOFF, K_HIGH_MEM in *.
        unfold ablk, KLS, AIMG_HI in Gs2.   (* [comment removed for export] *)
        apply Kobj; clear -Gs2 Gs3 Gs4 Gs5 SF Ct Cr Cn Cs; lia.
    - destruct (FKD cls A' n' Hin) as (K1 & K2 & K3). atop_facts.
      pose proof D_t_f as DTF; unbox DTF. pose proof D_f_res as DFR; unbox DFR. pose proof D_n_f as DNF; unbox DNF. pose proof D_s_f as DSF; unbox DSF.
      apply Kobj; [clear -K1 K3 FKO FKi FBND; lia | clear -K3 FKO FKi FBND; lia | exact K2 | clear -K1 K3 DTF; lia
                  | clear -K1 K3 DFR; lia | clear -K1 K3 DNF; lia | clear -K1 K3 DSF; lia]. }
  assert (HFS : forall cls FA sz, In (mkABlock (ABFake cls) FA sz) LB -> forall a', FA <= a' < FA + sz ->
      disjoint_from (Wf (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) (shad a') 1).
  { intros cls FA sz Hin a' Ha'.
    destruct (FKD cls FA sz Hin) as (K1 & K2 & K3). atop_facts.
    apply Kshad; [rewrite shad_div; unfold ASHOFF; clear -K1 FKO FKi FBND Ha'; Z.div_mod_to_equations; lia
                 | rewrite shad_div; unfold ASHOFF; clear -K3 FKO FKi FBND Ha'; Z.div_mod_to_equations; lia | clear; lia |].
    pose proof D_f_res as DFR; unbox DFR. destruct DFR as [D|D].
    - left. rewrite (shad_div a'), (shad_div UB). clear -D Ha' K3 RSP G5 ABUB UB16'. Z.div_mod_to_equations. lia.
    - right. rewrite EGQ, shlen_div, (shad_div a'), (shad_div UB). unfold K_SPACE_SIZE in *. change (2^37) with 137438953472 in *.
      clear -D Ha' K1 RSP G6 UBS RUP8 UB16'. Z.div_mod_to_equations. lia. }
  assert (PSP : shad UB + gq <= shad ATOP).
  { rewrite EGQ, shlen_div, (shad_div UB), (shad_div ATOP). atop_facts. clear -UBS G8 ABCE CEIL LO RUP8 UB16'. Z.div_mod_to_equations. lia. }
  (* [comment removed for export] *)
  split.
  { eapply (aheap_pres_free CI); [exact KF | exact CI_OK | exact MUn | exact WM | exact HBK | exact HFS | exact PSP]. }
  split; [exact ALO|]. split; [exact (arng_core L RNG st st' SC (sec_chunks_qperm st st' ELIVE (st_after_enq_qfilt is_sec st (CPrim c n) eq_refl)) ARNG)|]. split; [| exact HFK'].
  destruct HQ' as [Q' HQ'].
  exists X', Q'. split; [| split; [exact HQ'| exact BL']].
  split; [exact WF'|]. split; [exact RT'|]. split; [exact INST'|]. split; [exact THR'|]. split; [exact CLS'|].
  split; [exact I|]. split; [exact HS'|]. split; [exact DEP'|]. split; [exact HRO'|]. split; [exact HRT2'|]. split; [exact AVL'| exact RT3'].
Qed.

(*              (4) Qed split of store_freeR_gen at its line 1015: the statement is the proof state there (printed by a      
   Show), the proof is the original tactics from that line on. *)
Lemma store_freeR_gen_t1 :
    forall (qmb : Z),
    forall (B : astate → Prop),
    forall (L : alayout),
    forall (RNG : footprint),
    forall (sp : word),
    forall (m : amem),
    forall (st : astate),
    forall (LB : list ablock),
    forall (X : aconc),
    forall (Q : qconc),
    forall (c k n b1 ctx lo k24 : Z),
    forall (l1 l2 : list xbusy),
    forall (stj : word),
    forall (chunks : list word),
    forall (ALO : alayout_ok L),
    forall (ARNG : arng L RNG st),
    forall (AR : AREP (AHQm DI ASEC AFK Q) L st X m),
    forall (BL : ablocks L st X LB),
    forall (HFK : AFK L LB m),
    forall (XB : x_busy X = l1 ++ bquar c k n b1 ctx :: l2),
    forall (N1 : 1 <= n),
    forall (pend : list (Z * Z)),
    forall (PEND : q_pend Q = (c, k) :: pend),
    forall (EA : enq_is_app st = false),
    let st2 : astate := st_enq st (CPrim c n) in
    let st' : astate := st_after st2 in
    forall (NUMB : B st'),
    let ek : enq_kind := ek_of L st X Q n k24 stj chunks in
    forall (lst : Z),
    forall (EK : ek_pre ek RNG (al_t L) (Z.of_nat (length (a_qloc st))) lst n (fhm L c k n) m),
    forall (CEIL : ATOP <= lo),
    forall (LO : lo <= bv_unsigned sp - 8192),
    forall (m' : amem),
    let g : gqd := g_of L st Q (ek_delta ek n) in
    let AB : Z := aslot_addr L c k in
    let UB : Z := AB + rz_size n in
    forall (id : Z),
    forall (sj' : list word),
    forall (eb gl gq : Z),
    forall (WM : wmono asegs m m'),
    forall (MI' : mem_inv asegs m'),
    forall (IDR : 0 < id < 2 ^ 31),
    forall (HDR' : rw_cells asegs m' (UB - 16) [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 ctx)]),
    forall (FC' : rw_cells asegs m' UB [C8 (Z_to_bv 64 id)]),
    forall (SH' : rw_cells asegs m' (shad UB) [CB (Z.to_nat gq) (repeat (Z_to_bv 8 253) (Z.to_nat gq))]),
    forall (QC' : rw_cells asegs m' (al_t L + 80) (tcache_post g (ek_nb ek (Z.of_nat (length (a_qloc st)))) (ek_fst ek (qfirst L (q_loc Q))) (ek_lst ek lst) (a_qloc_bytes st + ek_delta ek n))),
    forall (EKP : ek_post ek (al_t L) lst (UB - 16) n m'),
    forall (DKP : dk_post_mb qmb g (ek_nb ek (Z.of_nat (length (a_qloc st)))) (ek_fst ek (qfirst L (q_loc Q))) (ek_lst ek lst) (a_qloc_bytes st + ek_delta ek n) m'),
    forall (STATS' : u64arr asegs m' (al_t L + 2800) sj'),
    forall (LSJ' : length sj' = 46%nat),
    forall (UW' : rw_cells asegs m' (al_t L + 3168) [C1 (Z_to_bv 8 0)]),
    forall (FL' : rw_cells asegs m' AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]),
    forall (IAS' : stk asegs m' AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + (addr! AIA_SIZE))),
    forall (IAM' : ∀ j : Z, 0 <= j < 32768 → bytes_at asegs m' (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + 8 + 8 * j) (le8 (Z_to_bv 64 0))),
    forall (DEP' : ADEPOT DI L m'),
    forall (NEWF : enq_is_app st = false → nth_error (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (c_count (get_cls st K_BATCH_CLASS) - 1)) = Some k24 ∧ busy_of X K_BATCH_CLASS k24 = None ∧ 0 <= k24 < ndist st K_BATCH_CLASS ∧ ¬ In k24 (map qb_slot (q_loc Q ++ q_glob Q)) ∧ junk_at m (abatch_addr L k24) 8192 ∧ fill_at m (shad (abatch_addr L k24)) (shlen 8192) 250 ∧ a_cinit st = true ∧ 0 < c_count (get_cls st K_BATCH_CLASS)),
    forall (WF : awf L st X),
    forall (RT : arep_rt L m),
    forall (INST : ainstance L st m),
    forall (T0 : rw_cells asegs m (al_t L) [C8 (Z_to_bv 64 (al_ctx L)); C8 (Z_to_bv 64 (al_top L)); C8 (Z_to_bv 64 (al_bot L))]),
    forall (T40 : rw_cells asegs m (al_t L + 40) [C1 (Z_to_bv 8 0)]),
    forall (CACHES : ∀ c : Z, 1 <= c < K_NUM_CLASSES → acache_cells L st X m c),
    forall (CSTATS : junk_at m (al_t L + 2768) 32),
    forall (STATS0 : ∃ sj : list word, u64arr asegs m (al_t L + 2800) sj ∧ length sj = ASTATS_WORDS),
    forall (UNW : rw_cells asegs m (al_t L + 3168) [C1 (Z_to_bv 8 0)]),
    forall (TFS : ∃ fs : Z, rw_cells asegs m (al_t L + 72) [C8 (Z_to_bv 64 fs)] ∧ (fs = 0 ∨ fs = al_fake L)),
    forall (TSH : wr_at asegs m (shad ATOP) (shlen (al_top L - ATOP))),
    forall (CLS : ∀ c : Z, 1 <= c < K_NUM_CLASSES → aregion_cells L st m c ∧ afreearray L st X m c ∧ aslots L st X m c ∧ aslot_shadow L st X m c),
    forall (AQ : AQUAR_at L st X Q m),
    forall (HS : ASEC L st X m),
    forall (HD : ADEPOT DI L m),
    forall (HRO : arelro m),
    forall (HRT2 : arep_rt2 m),
    forall (AVL : ∀ c : Z, 1 <= c < K_NUM_CLASSES → ashadow_avail L st m c),
    forall (RT3 : arep_rt3 m),
    forall (HC : 1 <= c < K_NUM_CLASSES),
    forall (KR : 0 <= k < ndist st c),
    forall (N0 : 0 <= n <= AREQMAX),
    let S : Z := size_of_class c in
    forall (FIT0 : rounded_size n + rz_size n <= S),
    forall (B10 : 0 <= b1 < 256),
    forall (AT0 : Z.land b1 3 = 1),
    forall (CTX0 : 0 <= ctx < 2 ^ 31),
    forall (HM16 : (UB - 16) mod 16 = 0),
    forall (UB16 : UB mod 16 = 0),
    forall (ABUB : AB + 16 <= UB),
    forall (ABHM : AB <= UB - 16),
    forall (HLO : 17594333495296 <= UB - 16),
    forall (UBS : UB + rup n 8 <= AB + S),
    forall (ABCE : AB + S <= ATOP),
    forall (HHI : UB - 16 + 16 + rup n 8 <= ATOP),
    forall (N65 : n <= 65536),
    forall (NQM : n <= Q_MAX),
    forall (ABLO : 17594333495296 <= AB),
    forall (RUP : n <= rup n 8 <= n + 7),
    forall (RUP8 : rup n 8 mod 8 = 0),
    forall (S8 : 8 <= S - rz_size n),
    forall (S16 : 16 <= S <= 65536),
    forall (SM16 : S mod 16 = 0),
    forall (AL16 : AB mod 16 = 0),
    forall (G1 : aregion L c <= AB),
    forall (G2 : AB + S <= aregion L c + c_allocated_user (get_cls st c)),
    forall (G3 : c_allocated_user (get_cls st c) <= c_mapped_user (get_cls st c)),
    forall (G4 : c_mapped_user (get_cls st c) <= K_FREEARR_OFF),
    forall (G5 : al_space_beg L <= AB),
    forall (G6 : AB + S <= al_space_beg L + K_SPACE_SIZE),
    forall (G7 : 17594333495296 <= AB),
    forall (G8 : AB + S <= ATOP),
    forall (R8 : aregion L c mod 8 = 0),
    forall (M8 : c_mapped_user (get_cls st c) mod 8 = 0),
    forall (DT : boxed (al_t L + 4096 <= AB ∨ AB + S <= al_t L)),
    forall (DC : boxed (al_ctx L + 65536 <= AB ∨ AB + S <= al_ctx L)),
    forall (DN : boxed (al_nodes L + 1048576 <= AB ∨ AB + S <= al_nodes L)),
    forall (DSO : boxed (al_store L + 8388608 <= AB ∨ AB + S <= al_store L)),
    forall (DF : boxed (al_fake L + 11571200 <= AB ∨ AB + S <= al_fake L)),
    forall (SE : shad UB = shad AB + shlen (rz_size n)),
    forall (GR3 : 2 <= shlen (rz_size n)),
    forall (GE : gq = granules n),
    forall (G0 : 0 <= gq),
    forall (GFS : shlen (rz_size n) + granules n <= shlen S),
    forall (SHLO : 2201439137792 <= shad AB),
    forall (SHHI : shad AB + shlen S <= 17594333495296),
    forall (SHM1 : shad (aregion L c) <= shad AB),
    forall (SHM2 : shad AB + shlen S <= shad (aregion L c) + shlen (c_mapped_user (get_cls st c))),
    forall (RZ1 : 16 <= rz_size n <= 2048),
    forall (RZ2 : rz_size n mod 16 = 0),
    forall (TL1 : sclr (al_t L) 4096),
    forall (TL2 : al_t L + 4096 <= ATOP),
    forall (TL3 : al_t L mod 4096 = 0),
    forall (TL4 : iclr (al_t L) 4096),
    forall (CL1 : sclr (al_ctx L) 65536),
    forall (CL2 : al_ctx L + 65536 <= ATOP),
    forall (CL3 : AIMG_HI <= al_ctx L),
    forall (CL4 : 0 < al_ctx L),
    forall (CL5 : boxed (al_ctx L + 4096 <= al_t L ∨ al_t L + 4096 <= al_ctx L)),
    forall (DL1 : sclr (al_nodes L) 1048576),
    forall (DL2 : al_nodes L + 1048576 <= ATOP),
    forall (DL3 : AIMG_HI <= al_nodes L),
    forall (DL4 : sclr (al_store L) 8388608),
    forall (DL5 : al_store L + 8388608 <= ATOP),
    forall (DL6 : AIMG_HI <= al_store L),
    forall (DL7 : boxed (al_t L + 4096 <= al_nodes L ∨ al_nodes L + 1048576 <= al_t L)),
    forall (DL8 : boxed (al_t L + 4096 <= al_store L ∨ al_store L + 8388608 <= al_t L)),
    forall (DL9 : boxed (al_ctx L + 4096 <= al_nodes L ∨ al_nodes L + 1048576 <= al_ctx L)),
    forall (DL10 : boxed (al_ctx L + 4096 <= al_store L ∨ al_store L + 8388608 <= al_ctx L)),
    forall (STK1 : al_bot L + 8388608 = al_top L),
    forall (STK2 : al_top L <= 2 ^ 47),
    forall (STK3 : ATOP - 160 <= al_bot L <= ATOP + 3936),
    forall (SP1 : 17594333495296 <= al_space_beg L),
    forall (SP2 : al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP),
    forall (SP3 : al_space_beg L mod K_ALIGN = 0),
    forall (SP4 : 0 <= al_space_beg L < 2 ^ 47),
    forall (RES : al_res L mod 4096 = 0 ∧ 4096 <= al_res L ∧ al_res L + 137439023104 <= ATOP ∧ sclr (al_res L) 137439023104 ∧ iclr (al_res L) 137439023104),
    forall (OT : al_t L mod 4096 = 0 ∧ 4096 <= al_t L ∧ al_t L + 4096 <= ATOP ∧ sclr (al_t L) 4096 ∧ iclr (al_t L) 4096),
    forall (OC : al_ctx L mod 4096 = 0 ∧ 4096 <= al_ctx L ∧ al_ctx L + 65536 <= ATOP ∧ sclr (al_ctx L) 65536 ∧ iclr (al_ctx L) 65536),
    forall (ON : al_nodes L mod 4096 = 0 ∧ 4096 <= al_nodes L ∧ al_nodes L + 1048576 <= ATOP ∧ sclr (al_nodes L) 1048576 ∧ iclr (al_nodes L) 1048576),
    forall (OS : al_store L mod 4096 = 0 ∧ 4096 <= al_store L ∧ al_store L + 8388608 <= ATOP ∧ sclr (al_store L) 8388608 ∧ iclr (al_store L) 8388608),
    forall (kT : Z),
    forall (TBND : 0 <= kT <= 1 ∧ al_t L + 4096 <= 2147446784 + kT * 18446744073709551616 ∧ 17594333495296 * kT <= al_t L),
    forall (jT : Z),
    forall (TIMG : 0 <= jT <= 1 ∧ al_t L + 4096 <= AddrAU.img_lo + jT * 18446744073709551616 ∧ AddrAU.img_hi * jT <= al_t L),
    forall (Ci : AddrAU.img_hi <= al_ctx L),
    forall (kC : Z),
    forall (CBND : 0 <= kC <= 1 ∧ al_ctx L + 65536 <= 2147446784 + kC * 18446744073709551616 ∧ 17594333495296 * kC <= al_ctx L),
    forall (Ni : AddrAU.img_hi <= al_nodes L),
    forall (kN : Z),
    forall (NBND : 0 <= kN <= 1 ∧ al_nodes L + 1048576 <= 2147446784 + kN * 18446744073709551616 ∧ 17594333495296 * kN <= al_nodes L),
    forall (Si : AddrAU.img_hi <= al_store L),
    forall (kS : Z),
    forall (SBND : 0 <= kS <= 1 ∧ al_store L + 8388608 <= 2147446784 + kS * 18446744073709551616 ∧ 17594333495296 * kS <= al_store L),
    forall (RHI : 17594333495296 <= al_res L),
    forall (RSP : al_res L + 4096 <= al_space_beg L <= al_res L + 65536),
    forall (D_t_res : boxed (al_t L + 4096 <= al_res L ∨ al_res L + 137439023104 <= al_t L)),
    forall (D_n_res : boxed (al_nodes L + 1048576 <= al_res L ∨ al_res L + 137439023104 <= al_nodes L)),
    forall (D_s_res : boxed (al_store L + 8388608 <= al_res L ∨ al_res L + 137439023104 <= al_store L)),
    forall (D_c_res : boxed (al_ctx L + 65536 <= al_res L ∨ al_res L + 137439023104 <= al_ctx L)),
    forall (D_c_n : boxed (al_ctx L + 65536 <= al_nodes L ∨ al_nodes L + 1048576 <= al_ctx L)),
    forall (D_c_s : boxed (al_ctx L + 65536 <= al_store L ∨ al_store L + 8388608 <= al_ctx L)),
    forall (D_c_t : boxed (al_ctx L + 65536 <= al_t L ∨ al_t L + 4096 <= al_ctx L)),
    forall (SPR : 0 <= bv_unsigned sp < 2 ^ 64),
    forall (EAB : AB = aslot_addr L c k),
    forall (EUB : UB = AB + rz_size n),
    forall (ES : S = size_of_class c),
    forall (EHM : fhm L c k n = UB - 16),
    forall (UB16' : UB mod 8 = 0),
    forall (UJR : junk_at m (UB + 8) (S - rz_size n - 8)),
    forall (LH : 16 < rz_size n → rw_cells asegs m AB [C8 (Z_to_bv 64 AMAGIC); C8 (Z_to_bv 64 (UB - 16))] ∧ junk_at m (AB + 16) (rz_size n - 32)),
    forall (SHA : rw_cells asegs m (shad AB) [CB (Z.to_nat (shlen (rz_size n))) (repeat (Z_to_bv 8 250) (Z.to_nat (shlen (rz_size n))))]),
    forall (SHR : rw_cells asegs m (shad UB + gq) [CB (Z.to_nat (shlen S - shlen (rz_size n) - gq)) (repeat (Z_to_bv 8 250) (Z.to_nat (shlen S - shlen (rz_size n) - gq)))]),
    forall (QK : rw_cells asegs m AQ_MAX [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64 Q_CACHE)]),
    forall (MX : rw_cells asegs m AQ_MUTEX [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]),
    forall (QC : rw_cells asegs m (aq_tcache L) [C8 (Z_to_bv 64 (Z.of_nat (length (a_qloc st)))); C8 (Z_to_bv 64 (qfirst L (q_loc Q))); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 (a_qloc_bytes st))]),
    forall (ABL : abatches L m (a_qloc st) (q_loc Q)),
    forall (GCQ : rw_cells asegs m AQ_GCACHE [C8 (Z_to_bv 64 (Z.of_nat (length (a_qglob st)))); C8 (Z_to_bv 64 (qfirst L (q_glob Q))); C8 (Z_to_bv 64 (qlast L (q_glob Q))); C8 (Z_to_bv 64 (a_qglob_bytes st))]),
    forall (ABG : abatches L m (a_qglob st) (q_glob Q)),
    forall (FL : rw_cells asegs m AIA_FLAG [C1 (Z_to_bv 8 (if q_ia Q then 1 else 0)); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]),
    forall (IAS : stk asegs m AIA_BASE (AIA_BASE + AIA_SIZE)),
    forall (IAM : q_ia Q = true → ∀ j : Z, 0 <= j < AIA_MAP1_LEN / 8 → bytes_at asegs m (AIA_MAP1 + 8 * j) (le8 (Z_to_bv 64 0))),
    forall (CP : qcoupled L st X Q),
    forall (NUM : qnum st),
    forall (NB1 : a_qloc_bytes st = batches_bytes (a_qloc st)),
    forall (NB2 : a_qglob_bytes st = batches_bytes (a_qglob st)),
    forall (NF : Forall (fun (b : abatch) => Q_BATCH_BYTES <= b_size b) (a_qloc st ++ a_qglob st)),
    forall (NC : a_qloc_bytes st <= Q_CACHE),
    forall (NM : a_qglob_bytes st <= Q_MAX),
    forall (LN1 : length (q_loc Q) = length (a_qloc st)),
    forall (LN2 : length (q_glob Q) = length (a_qglob st)),
    forall (ND2 : List.NoDup (map qb_slot (q_loc Q ++ q_glob Q))),
    forall (BSI : ∀ k : Z, In k (map qb_slot (q_loc Q ++ q_glob Q)) ↔ ∃ b : xbusy, In b (x_busy X) ∧ xb_st b = BBatch ∧ xb_class b = K_BATCH_CLASS ∧ xb_slot b = k),
    forall (CNT : enq_app st (CPrim c n) = None → 0 < c_count (get_cls st K_BATCH_CLASS)),
    forall (EAPP0 : enq_app st (CPrim c n) = None),
    forall (SB1 : a_qloc_bytes st2 = a_qloc_bytes st + ek_delta ek n),
    forall (SB2 : a_qglob_bytes st2 = a_qglob_bytes st),
    forall (SB3 : a_qglob st2 = a_qglob st),
    forall (ED0 : 0 <= ek_delta ek n <= n + 8192),
    forall (EBK : eb = lst ∨ enq_is_app st = false ∧ eb = abatch_addr L k24),
    forall (EBB : eb = lst ∨ ∃ kk : Z, eb = abatch_addr L kk ∧ 0 <= kk < ndist st K_BATCH_CLASS ∧ ¬ In kk (map qb_slot (q_loc Q ++ q_glob Q))),
    forall (GL : g_lst g = qlast L (q_glob Q)),
    forall (GLST : gl = (if Q_CACHE <? a_qloc_bytes st + ek_delta ek n then qlast L (q_glob Q) else lst)),
    forall (BGEO : ∀ q : qbatchc, In q (q_loc Q ++ q_glob Q) → aregion L K_BATCH_CLASS <= abatch_addr L (qb_slot q) ∧ abatch_addr L (qb_slot q) + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS) ∧ al_res L + 4096 <= abatch_addr L (qb_slot q) ∧ abatch_addr L (qb_slot q) + 8192 <= al_res L + 137439023104),
    forall (A24 : c_allocated_user (get_cls st K_BATCH_CLASS) <= K_FREEARR_OFF),
    forall (LSTF : lst = 0 ∨ (∃ q : qbatchc, In q (q_loc Q) ∧ lst = abatch_addr L (qb_slot q)) ∧ aregion L K_BATCH_CLASS <= lst ∧ lst + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS) ∧ al_res L + 4096 <= lst ∧ lst + 8192 <= al_res L + 137439023104),
    forall (GDR : g_drain g = (Q_CACHE <? a_qloc_bytes st + ek_delta ek n)),
    forall (GLF : g_drain g = false ∧ gl = lst ∨ g_drain g = true ∧ gl = qlast L (q_glob Q) ∧ (gl = 0 ∨ (∃ q : qbatchc, In q (q_glob Q) ∧ gl = abatch_addr L (qb_slot q)) ∧ aregion L K_BATCH_CLASS <= gl ∧ gl + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS) ∧ al_res L + 4096 <= gl ∧ gl + 8192 <= al_res L + 137439023104)),
    forall (EBF : eb = 0 ∨ aregion L K_BATCH_CLASS <= eb ∧ eb + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS) ∧ al_res L + 4096 <= eb ∧ eb + 8192 <= al_res L + 137439023104),
    forall (ELST : lst = qlast L (q_loc Q)),
    forall (EEB : eb = ek_b ek lst),
    forall (EGL : gl = dk_glst g lst),
    forall (EGQ : gq = shlen (rup n 8)),
    forall (MUn : munch [(bv_unsigned sp - 4096, bv_unsigned sp); (AddrAU.d__ZN6__asanL8instanceE + 880, AddrAU.d__ZN6__asanL8instanceE + 920); (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE, AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + (addr! AIA_SIZE)); (AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE, AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE + 4); (AddrAU.d__ZN11__sanitizerL10stackStoreE, AddrAU.d__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE18stacktrace_printer); (al_t L + 80, al_t L + 112); (al_t L + 2128, al_t L + 2132); (al_t L + 2784, al_t L + 2792); (al_t L + 2800, al_t L + 3169); (UB - 16, UB + 8); (shad UB, shad UB + gq); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608); (lst, lst + qsz lst); (eb, eb + 8192); (gl, gl + 8)] m m'),
    forall (EBNZ : 17594333495296 <= eb),
    forall (KF : kfactsF (bv_unsigned sp) (al_t L) AB S UB gq (al_nodes L) (al_store L) (al_res L) (al_ctx L) lo (shlen (rz_size n)) (shlen S) lst eb gl),
    forall (SC : same_core st st'),
    forall (ECIN : a_cinit st' = a_cinit st),
    forall (ELIVE : a_live st' = a_live st),
    forall (ENEXT : a_next st' = a_next st),
    forall (ESB : a_space_beg st' = a_space_beg st),
    forall (EPA : a_ptr_array st' = a_ptr_array st),
    forall (CLa : enq_is_app st = true → a_cls st' = a_cls st),
    forall (CLb : enq_is_app st = false → a_cls st' = <[K_BATCH_CLASS:=cls_set_count (c_count (get_cls st K_BATCH_CLASS) - 1) (get_cls st K_BATCH_CLASS)]> (a_cls st)),
    forall (ENRES : a_nres st' = a_nres st),
    forall (ENSEC : a_nsec st' = a_nsec st),
    forall (GCo : ∀ c : Z, c ≠ K_BATCH_CLASS → get_cls st' c = get_cls st c),
    forall (M24a : c_mapped_user (get_cls st' K_BATCH_CLASS) = c_mapped_user (get_cls st K_BATCH_CLASS)),
    forall (M24b : c_allocated_user (get_cls st' K_BATCH_CLASS) = c_allocated_user (get_cls st K_BATCH_CLASS)),
    forall (M24c : c_num_freed (get_cls st' K_BATCH_CLASS) = c_num_freed (get_cls st K_BATCH_CLASS)),
    forall (M24d : c_mapped_free_array (get_cls st' K_BATCH_CLASS) = c_mapped_free_array (get_cls st K_BATCH_CLASS)),
    let X' : aconc := xbatch X k24 in
    forall (GC24 : get_cls st' K_BATCH_CLASS = (if enq_is_app st then get_cls st K_BATCH_CLASS else cls_set_count (c_count (get_cls st K_BATCH_CLASS) - 1) (get_cls st K_BATCH_CLASS))),
    forall (GCo' : ∀ c' : Z, c' ≠ K_BATCH_CLASS → get_cls st' c' = get_cls st c'),
    forall (NDS : ∀ c' : Z, ndist st' c' = ndist st c'),
    forall (MC' : ∀ c' : Z, max_count st' c' = max_count st c'),
    forall (WF' : awf L st' X'),
    forall (RT' : arep_rt L m'),
    forall (INST' : ainstance L st' m'),
    forall (HRO' : arelro m'),
    forall (HRT2' : arep_rt2 m'),
    forall (RT3' : arep_rt3 m'),
    forall (THR' : athread L st' X' m'),
    forall (SEPQ : ∀ q : qbatchc, In q (q_loc Q ++ q_glob Q) → AB + S <= abatch_addr L (qb_slot q) ∨ abatch_addr L (qb_slot q) + 8192 <= AB),
    forall (SEPK : enq_is_app st = false → AB + S <= abatch_addr L k24 ∨ abatch_addr L k24 + 8192 <= AB),
    forall (SEPL : lst = 0 ∨ AB + S <= lst ∨ lst + 8192 <= AB),
    forall (SEPE : eb = 0 ∨ AB + S <= eb ∨ eb + 8192 <= AB),
    forall (SEPG : gl = 0 ∨ AB + S <= gl ∨ gl + 8192 <= AB),
    forall (BDIS : ∀ q1 q2 : qbatchc, In q1 (q_loc Q ++ q_glob Q) → In q2 (q_loc Q ++ q_glob Q) → abatch_addr L (qb_slot q1) = abatch_addr L (qb_slot q2) ∨ abatch_addr L (qb_slot q1) + 8192 <= abatch_addr L (qb_slot q2) ∨ abatch_addr L (qb_slot q2) + 8192 <= abatch_addr L (qb_slot q1)),
    forall (KDIS : ∀ q : qbatchc, In q (q_loc Q ++ q_glob Q) → enq_is_app st = false → abatch_addr L k24 + 8192 <= abatch_addr L (qb_slot q) ∨ abatch_addr L (qb_slot q) + 8192 <= abatch_addr L k24),
    forall (RC : ∀ c1 c2 : Z, c1 < c2 → aregion L c1 + K_REGION <= aregion L c2),
    aheap_pres CI LB (bv_unsigned sp) m m' ∧ AHEAP_mb qmb B (AHQ DI ASEC AFK) L RNG st' LB m'.
Proof.
  intros qmb B L RNG sp m st LB X Q c k n b1 ctx lo k24 l1 l2 stj chunks ALO ARNG AR BL HFK XB N1 pend PEND EA st2 st' NUMB ek lst EK CEIL LO m' g AB UB id sj' eb gl gq WM MI' IDR HDR' FC' SH' QC' EKP DKP STATS' LSJ' UW' FL' IAS' IAM' DEP' NEWF WF RT INST T0 T40 CACHES CSTATS STATS0 UNW TFS TSH CLS AQ HS HD HRO HRT2 AVL RT3 HC KR N0 S FIT0 B10 AT0 CTX0 HM16 UB16 ABUB ABHM HLO UBS ABCE HHI N65 NQM ABLO RUP RUP8 S8 S16 SM16 AL16 G1 G2 G3 G4 G5 G6 G7 G8 R8 M8 DT DC DN DSO DF SE GR3 GE G0 GFS SHLO SHHI SHM1 SHM2 RZ1 RZ2 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RES OT OC ON OS kT TBND jT TIMG Ci kC CBND Ni kN NBND Si kS SBND RHI RSP D_t_res D_n_res D_s_res D_c_res D_c_n D_c_s D_c_t SPR EAB EUB ES EHM UB16' UJR LH SHA SHR QK MX QC ABL GCQ ABG FL IAS IAM CP NUM NB1 NB2 NF NC NM LN1 LN2 ND2 BSI CNT EAPP0 SB1 SB2 SB3 ED0 EBK EBB GL GLST BGEO A24 LSTF GDR GLF EBF ELST EEB EGL EGQ MUn EBNZ KF SC ECIN ELIVE ENEXT ESB EPA CLa CLb ENRES ENSEC GCo M24a M24b M24c M24d X' GC24 GCo' NDS MC' WF' RT' INST' HRO' HRT2' RT3' THR' SEPQ SEPK SEPL SEPE SEPG BDIS KDIS RC.
  pose proof (KF_img _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kimg.
  pose proof (KF_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Klow.
  pose proof (KF_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Khi.
  pose proof (KF_shad _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kshad.
  pose proof (KF_ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_c_t) (unbxF D_c_res) (unbxF D_c_n) (unbxF D_c_s)) as Kctx.
  pose proof (KF_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF DL7) (unbxF DL8)) as Kt.
  pose proof (KF_res _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF D_n_res) (unbxF D_s_res)) as Kres.
  pose proof (KF_obj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kobj.
  assert (CLS' : forall c'', 1 <= c'' < K_NUM_CLASSES ->
      aregion_cells L st' m' c'' /\ afreearray L st' X' m' c'' /\ aslots L st' X' m' c'' /\ aslot_shadow L st' X' m' c'').
  { intros c'' Hc''. destruct (CLS c'' Hc'') as (REG & FARR & SLOTS & SHADOW).
    pose proof WF as WF0. destruct WF0 as (_ & _ & SAL & _ & _ & PERC & _).
    destruct (PERC c'' Hc'') as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & QLENF & QLENC & QCNTB & QND & QRANGE).
    pose proof (size_of_class_facts c'' Hc'') as [QS QS16].
    pose proof (aregion_mod L c'' SAL) as RM''.
    assert (EC1 : c_num_freed (get_cls st' c'') = c_num_freed (get_cls st c'')) by (destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NE]; [exact M24c| rewrite (GCo' c'' NE); reflexivity]).
    assert (EC2 : c_mapped_free_array (get_cls st' c'') = c_mapped_free_array (get_cls st c'')) by (destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NE]; [exact M24d| rewrite (GCo' c'' NE); reflexivity]).
    assert (EC3 : c_allocated_user (get_cls st' c'') = c_allocated_user (get_cls st c'')) by (destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NE]; [exact M24b| rewrite (GCo' c'' NE); reflexivity]).
    assert (EC4 : c_mapped_user (get_cls st' c'') = c_mapped_user (get_cls st c'')) by (destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NE]; [exact M24a| rewrite (GCo' c'' NE); reflexivity]).
    unfold K_NUM_CLASSES in Hc''.
    assert (RI : al_res L <= aregion L c'' /\ aregion L c'' + K_REGION <= al_space_beg L + K_SPACE_SIZE
                 /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104 /\ al_res L + 4096 <= aregion L c'').
    { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc'' RSP. lia. }
    destruct RI as (RI1 & RI2 & RI3 & RI4).
    (* [comment removed for export] *)
    assert (PC0 : aregion L c <= AB /\ AB + S <= aregion L c + K_FREEARR_OFF /\ AB + S <= aregion L c + c_allocated_user (get_cls st c)) by (clear -G1 G2 G3 G4; lia).
    split; [| split; [| split]].
    - eapply aregion_cells_frame; [exact MUn | exact WM | exact REG | exact EC1 | exact EC2 | exact EC3 | exact EC4 |].
      unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE in *. change (2^37) with 137438953472 in *.
      apply Kres; try (clear -Hc'' RSP G6 S8 EUB; lia).
      + destruct LSTF as [Z0|(_ & F1 & F2 & F3 & F4)]; [rewrite Z0; right; clear -RSP RES RHI Hc''; lia| right].
        clear -F2 A24 Hc''. unfold aregion, K_REGION, K_BATCH_CLASS, K_FREEARR_OFF in *. change (2^32) with 4294967296 in *. lia.
      + destruct EBF as [Z0|(F1 & F2 & F3 & F4)]; [rewrite Z0; right; clear -RSP RES RHI Hc''; lia| right].
        clear -F2 A24 Hc''. unfold aregion, K_REGION, K_BATCH_CLASS, K_FREEARR_OFF in *. change (2^32) with 4294967296 in *. lia.
      + assert (GLR : gl = 0 \/ gl + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS)).
        { destruct GLF as [[_ ->]|(_ & _ & [Z0|(_ & F1 & F2 & _)])]; [| left; exact Z0| right; exact F2].
          destruct LSTF as [Z0|(_ & F1 & F2 & _)]; [left; exact Z0| right; exact F2]. }
        destruct GLR as [Z0|F2]; [rewrite Z0; right; clear -RSP RES RHI Hc''; lia| right].
        clear -F2 A24 Hc''. unfold aregion, K_REGION, K_BATCH_CLASS, K_FREEARR_OFF in *. change (2^32) with 4294967296 in *. lia.
    - eapply afreearray_frame; [exact MUn | exact WM | exact FARR | exact EC1 | exact EC2 | | exact QLENF | exact Q5 | | clear -Q6; lia |].
      + subst X'. apply xbatch_free.
      + assert (FA1 : aregion L c'' + K_FREEARR_OFF <= afreearr L c'' /\ afreearr L c'' + c_mapped_free_array (get_cls st c'') <= aregion L c'' + K_REGION).
        { unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *. clear -Q6. lia. }
        destruct FA1 as [FA1 FA2].
        apply Kres; [clear -RI1 FA1; unfold K_FREEARR_OFF in *; lia | clear -RI2 RI3 FA2; lia | clear -Q5 Q6; lia | | | |].
        * pose proof (farr_vs_user L c'' c _ _ AB S (proj1 PC0) (proj1 (proj2 PC0)) FA1 FA2) as D. clear -D ABUB S8 EUB. lia.
        * destruct LSTF as [Z0|(_ & F1 & F2 & _)]; [rewrite Z0; right; clear -RI4 FA1 RES RHI; unfold K_FREEARR_OFF in *; lia|].
          exact (farr_vs_user L c'' K_BATCH_CLASS _ _ lst 8192 F1 ltac:(clear -F2 A24; lia) FA1 FA2).
        * destruct EBF as [Z0|(F1 & F2 & _)]; [rewrite Z0; right; clear -RI4 FA1 RES RHI; unfold K_FREEARR_OFF in *; lia|].
          exact (farr_vs_user L c'' K_BATCH_CLASS _ _ eb 8192 F1 ltac:(clear -F2 A24; lia) FA1 FA2).
        * assert (GLR : gl = 0 \/ (aregion L K_BATCH_CLASS <= gl /\ gl + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS))).
          { destruct GLF as [[_ ->]|(_ & _ & [Z0|(_ & F1 & F2 & _)])]; [| left; exact Z0| right; split; [exact F1| exact F2]].
            destruct LSTF as [Z0|(_ & F1 & F2 & _)]; [left; exact Z0| right; split; [exact F1| exact F2]]. }
          destruct GLR as [Z0|[F1 F2]]; [rewrite Z0; right; clear -RI4 FA1 RES RHI; unfold K_FREEARR_OFF in *; lia|].
          pose proof (farr_vs_user L c'' K_BATCH_CLASS _ _ gl 8192 F1 ltac:(clear -F2 A24; lia) FA1 FA2) as D. clear -D. lia.
      + assert (FA1 : aregion L c'' + K_FREEARR_OFF <= afreearr L c'' /\ afreearr L c'' + c_mapped_free_array (get_cls st c'') <= aregion L c'' + K_REGION).
        { unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *. clear -Q6. lia. }
        destruct FA1 as [FA1 FA2].
        apply Kshad.
        * rewrite shad_div. unfold ASHOFF, K_FREEARR_OFF in *. clear -RI1 FA1 RES RHI. Z.div_mod_to_equations. lia.
        * rewrite shad_div, shlen_div. unfold ASHOFF, K_SPACE_SIZE in *. clear -RI2 RI3 FA2 RES RHI. Z.div_mod_to_equations. lia.
        * apply shlen_nonneg. clear -Q5 Q6. lia.
        * pose proof (farr_vs_user L c'' c _ _ UB (rup n 8) ltac:(clear -PC0 ABUB; lia) ltac:(clear -PC0 UBS; lia) FA1 FA2) as D.
          assert (AM : afreearr L c'' mod 8 = 0) by (unfold afreearr, K_FREEARR_OFF; clear -RM''; Z.div_mod_to_equations; lia).
          rewrite EGQ. destruct D as [D|D]; [left; apply shad_sep; [exact D| exact AM] | right; apply shad_sep; [exact D| clear -UB16; Z.div_mod_to_equations; lia]].
    - (* [comment removed for export] *)
      eapply (aslots_update_gen L _ m m' MUn WM st st' X X' c''); [exact SLOTS | apply NDS | exact EC3 | exact EC4 | |].
      + intros k'' Hk''.
        pose proof (slot_geo L st X c'' k'' ALO WF ltac:(unfold K_NUM_CLASSES; clear -Hc''; lia) Hk'') as (T16 & TM16 & TAL & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & _).
        assert (D1 : (c'' = c /\ k'' = k) \/ (c'' <> c \/ k'' <> k)) by (clear; lia). destruct D1 as [[Ec Ek]|NE1].
        * (* [comment removed for export] *)
          subst c'' k''. right.
          subst X'. rewrite (busy_of_xbatch' X k24 c k).
          assert (NOK : ((K_BATCH_CLASS =? c) && (k24 =? k)) = false).
          { destruct (Z.eqb_spec K_BATCH_CLASS c) as [E1'|]; [| reflexivity]. destruct (Z.eqb_spec k24 k) as [E2'|]; [| reflexivity]. exfalso.
            destruct (NEWF EA) as (_ & NB & _). pose proof (busy_of_X_self_g L st X BQuar c k n b1 ctx l1 l2 XB WF) as E'. rewrite <- E1', <- E2', NB in E'. discriminate. }
          rewrite NOK, (busy_of_X_self_g L st X BQuar c k n b1 ctx l1 l2 XB WF).
          unfold aslot_busy, bany. cbn [xb_st xb_class xb_n xb_b1 xb_ctx xb_slot bstate_byte]. unfold xb_user, xb_hdr, xb_alloc. cbn [xb_class xb_slot xb_n].
          rewrite <- EAB. fold S. rewrite <- EUB.
          split; [| split].
          -- intros R16. pose proof (rz_gt16 n (proj1 N0) R16) as R32. destruct (LH R16) as [LC LJ]. split.
             ++ eapply cells_frame; [exact LC | exact MUn | exact WM |]. cbn [cells_size csize Nat.add].
                apply Kres; clear -G5 G6 RSP RES RHI S16 EUB R32 S8 SEPL SEPE SEPG; unfold K_SPACE_SIZE in *; lia.
             ++ eapply junk_frame; [exact LJ | exact MUn | exact WM |]. intros Hp.
                apply Kres; clear -G5 G6 RSP RES RHI S16 EUB R32 S8 SEPL SEPE SEPG Hp; unfold K_SPACE_SIZE in *; lia.
          -- exists 3. split; [reflexivity|]. exact HDR'.
          -- replace (S - rz_size n) with (8 + (S - rz_size n - 8)) by (clear; lia).
             apply (junk_merge m' UB 8 (S - rz_size n - 8)); [| | clear; lia | clear -S8; lia].
             ++ pose proof (junk_of_cells m' _ _ FC') as J. cbn in J. exact J.
             ++ eapply junk_frame; [exact UJR | exact MUn | exact WM |]. intros Hp.
                apply Kres; clear -G5 G6 RSP RES RHI S16 EUB ABUB S8 SEPL SEPE SEPG Hp; unfold K_SPACE_SIZE in *; lia.
        * (* [comment removed for export] *)
          assert (T2 : (c =? c'') && (k =? k'') = false).
          { destruct (Z.eqb_spec c c'') as [E|]; [| reflexivity]. destruct (Z.eqb_spec k k'') as [E'|]; [| reflexivity]. exfalso. clear -NE1 E E'. lia. }
          assert (D2 : (enq_is_app st = false /\ c'' = K_BATCH_CLASS /\ k'' = k24) \/ (enq_is_app st = true \/ c'' <> K_BATCH_CLASS \/ k'' <> k24))
            by (rewrite EA; clear; lia).
          destruct D2 as [(EA2 & E24 & EK24)|NE2].
          -- (* [comment removed for export] *)
             subst c'' k''. right.
             subst X'. rewrite (busy_of_xbatch' X k24 K_BATCH_CLASS k24). rewrite !Z.eqb_refl. cbn [andb].
             unfold aslot_busy, bbatch. cbn [xb_st xb_class xb_slot]. unfold xb_alloc. cbn [xb_class xb_slot]. rewrite size_of_class_24.
             subst ek. unfold ek_of in EKP. rewrite EA in EKP. cbn [ek_post] in EKP. destruct EKP as (_ & _ & BC & BA & [bsb BJ] & _).
             fold (abatch_addr L k24) in BC, BA, BJ |- *. change (aslot_addr L K_BATCH_CLASS k24) with (abatch_addr L k24).
             replace 8192 with (24 + (8 * Z.of_nat (length [Z_to_bv 64 (UB - 16)]) + (8192 - 24 - 8 * 1))) by (cbn; lia).
             apply junk_merge; [| | clear; lia| cbn; clear; lia].
             ++ pose proof (junk_of_cells m' _ _ BC) as J. cbn in J. exact J.
             ++ apply junk_merge; [apply junk_of_u64arr; exact BA | | cbn; clear; lia | clear; lia].
                cbn [length Z.of_nat Pos.of_succ_nat]. eexists. exact BJ.
          -- assert (T1 : (K_BATCH_CLASS =? c'') && (k24 =? k'') = false).
             { destruct (Z.eqb_spec K_BATCH_CLASS c'') as [E|]; [| reflexivity]. destruct (Z.eqb_spec k24 k'') as [E'|]; [| reflexivity]. exfalso.
               destruct NE2 as [NE|[NE|NE]]; [congruence| apply NE; symmetry; exact E| apply NE; symmetry; exact E']. }
             assert (BX : busy_of X' c'' k'' = busy_of X c'' k'').
             { subst X'. rewrite (busy_of_xbatch' X k24 c'' k''), T1. reflexivity. }
             (* [comment removed for export] *)
             assert (BQ : forall q, In q (q_loc Q ++ q_glob Q) -> c'' = K_BATCH_CLASS -> aslot_addr L c'' k'' = abatch_addr L (qb_slot q) ->
                 exists yq, busy_of X c'' k'' = Some yq /\ xb_st yq = BBatch /\ xb_class yq = K_BATCH_CLASS /\ xb_slot yq = k''
                            /\ junk_at m (abatch_addr L (qb_slot q)) 8192 /\ k'' = qb_slot q).
             { intros q Hq -> EQA. destruct (bslot_busy L st X Q CP q Hq) as (yq & Hyq & Syq & Cyq & Kyq).
               assert (EK' : k'' = qb_slot q) by (unfold abatch_addr, aslot_addr in EQA; rewrite size_of_class_24 in EQA; clear -EQA; lia). subst k''.
               exists yq. pose proof (busy_of_In_nodup L st X yq WF Hyq) as BY. rewrite Cyq, Kyq in BY.
               split; [exact BY|]. split; [exact Syq|]. split; [exact Cyq|]. split; [exact Kyq|]. split; [| reflexivity].
               destruct SLOTS as [SLK _]. specialize (SLK (qb_slot q) Hk''). rewrite BY in SLK. unfold aslot_busy in SLK. rewrite Syq in SLK.
               unfold xb_alloc in SLK. rewrite Cyq, Kyq, size_of_class_24 in SLK. exact SLK. }
             assert (D3 : (c'' = K_BATCH_CLASS /\ lst <> 0 /\ aslot_addr L c'' k'' = lst) \/ (c'' <> K_BATCH_CLASS \/ lst = 0 \/ aslot_addr L c'' k'' <> lst)) by (clear; lia).
             destruct D3 as [(E24 & LNZ & EL)|NE3].
             ++ (* [comment removed for export] *)
                right. rewrite BX. destruct LSTF as [Z0|((q & Hq & Eq) & F1 & F2 & F3 & F4)]; [exfalso; exact (LNZ Z0)|].
                destruct (BQ q ltac:(apply in_or_app; left; exact Hq) E24 ltac:(rewrite EL; exact Eq)) as (yq & BY & Syq & Cyq & Kyq & JQ & EKQ).
                rewrite BY. unfold aslot_busy. rewrite Syq. unfold xb_alloc. rewrite Cyq, Kyq, size_of_class_24, <- E24, EL.
                assert (QNE : a_qloc st <> []) by (intros QL0; apply LNZ; rewrite ELST; replace (q_loc Q) with (@nil qbatchc) by (destruct (q_loc Q); [reflexivity| rewrite QL0 in LN1; cbn in LN1; discriminate]); reflexivity).
                subst ek. unfold ek_of in EKP, EK. rewrite EA in EKP, EK; cbn [ek_post ek_pre] in EKP, EK.
                ** destruct (a_qloc st) as [|b0 bs0] eqn:QL0; [exfalso; exact (QNE eq_refl)|]. rewrite <- QL0 in *.
                   destruct EKP as (_ & _ & _ & _ & _ & [LB' LA']). destruct EK as ((_ & _ & _ & _ & _ & _ & _ & LEN0 & _) & _).
                   rewrite ELST in LB', LA' |- *.
                   replace 8192 with (24 + 8 * Z.of_nat (length (map (Z_to_bv 64) (qhdrs L (b_chunks (List.last (a_qloc st) dummy_batch)) (qb_ks (List.last (q_loc Q) dummy_qb))))))
                     by (rewrite LEN0; clear; lia).
                   apply junk_merge; [| apply junk_of_u64arr; exact LA' | clear; lia| rewrite LEN0; clear; lia].
                   pose proof (junk_of_cells m' _ _ LB') as J. cbn in J. exact J.
             ++ assert (D4 : (g_drain g = true /\ c'' = K_BATCH_CLASS /\ gl <> 0 /\ aslot_addr L c'' k'' = gl /\ gl <> lst)
                           \/ (g_drain g = false \/ c'' <> K_BATCH_CLASS \/ gl = 0 \/ aslot_addr L c'' k'' <> gl \/ gl = lst)) by (destruct (g_drain g); clear; lia).
                destruct D4 as [(GD & E24 & GNZ & EG & GNL)|NE4].
                ** (* [comment removed for export] *)
                   right. rewrite BX. destruct GLF as [[GD' _]|(_ & GQL & [Z0|((q & Hq & Eq) & F1 & F2 & F3 & F4)])]; [congruence| exfalso; exact (GNZ Z0)|].
                   destruct (BQ q ltac:(apply in_or_app; right; exact Hq) E24 ltac:(rewrite EG; exact Eq)) as (yq & BY & Syq & Cyq & Kyq & JQ & EKQ).
                   rewrite BY. unfold aslot_busy. rewrite Syq. unfold xb_alloc. rewrite Cyq, Kyq, size_of_class_24, <- E24, EG.
                   (* [comment removed for export] *)
                   assert (GNE : a_qglob st <> []) by (intros QG0; destruct (q_glob Q) eqn:QQ0; [destruct Hq| rewrite QG0 in LN2; cbn in LN2; discriminate]).
                   unfold dk_post_mb in DKP. rewrite GD in DKP. destruct DKP as (_ & _ & GLN).
                   assert (GF : g_full g = true) by (subst g; unfold g_of; cbn [g_full]; destruct (a_qglob st); [exfalso; exact (GNE eq_refl)| reflexivity]).
                   rewrite GF, GL, <- GQL in GLN.
                   replace 8192 with (8 + 8184) by (clear; lia). apply junk_merge; [| | clear; lia | clear; lia].
                   +++ pose proof (junk_of_cells m' _ _ GLN) as J. cbn in J. exact J.
                   +++ rewrite <- Eq in JQ. destruct (junk_split m gl 8 8184 JQ ltac:(clear; lia) ltac:(clear; lia)) as [_ J2].
                       eapply junk_frame; [exact J2 | exact MUn | exact WM |]. intros _.
                       assert (DL : lst = 0 \/ lst + 8192 <= gl \/ gl + 8192 <= lst).
                       { destruct LSTF as [Z0|((ql & Hql & Eql) & _)]; [left; exact Z0| right]. rewrite Eql, Eq.
                         destruct (BDIS ql q ltac:(apply in_or_app; left; exact Hql) ltac:(apply in_or_app; right; exact Hq)) as [E|E]; [| exact E].
                         exfalso. apply GNL. rewrite Eq, Eql. symmetry. exact E. }
                       assert (DE : eb = lst \/ eb + 8192 <= gl \/ gl + 8192 <= eb).
                       { destruct EBK as [E|[EA2 E]]; [left; exact E| right]. rewrite E, Eq. exact (KDIS q ltac:(apply in_or_app; right; exact Hq) EA2). }
                       apply Kres; clear -F3 F4 RES RHI SEPG GNZ DL DE ABUB S8 EUB; lia.
                ** (* [comment removed for export] *)
                   left. split; [exact BX|]. split.
                   +++ assert (DW9 : aslot_addr L c'' k'' + size_of_class c'' <= AB \/ AB + S <= aslot_addr L c'' k'').
                       { pose proof (slots_sep_any L st X c'' k'' c k ALO WF ltac:(unfold K_NUM_CLASSES; clear -Hc''; lia) HC Hk'' KR NE1) as D.
                         rewrite <- EAB, <- ES in D. exact D. }
                       assert (DQ : forall q, In q (q_loc Q ++ q_glob Q) -> (c'' <> K_BATCH_CLASS \/ aslot_addr L c'' k'' <> abatch_addr L (qb_slot q)) ->
                           aslot_addr L c'' k'' + size_of_class c'' <= abatch_addr L (qb_slot q) \/ abatch_addr L (qb_slot q) + 8192 <= aslot_addr L c'' k'').
                       { intros q Hq NE. pose proof (slots_sep_any L st X c'' k'' K_BATCH_CLASS (qb_slot q) ALO WF ltac:(unfold K_NUM_CLASSES; clear -Hc''; lia) (K24) Hk''
                                       (bslot_range L st X Q WF CP q Hq) ltac:(destruct NE as [NE|NE]; [left; exact NE| destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NC']; [right| left; exact NC']];
                                                                                    intros EKK; apply NE; rewrite EKK; reflexivity)) as D.
                         rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
                       assert (DW13 : lst = 0 \/ aslot_addr L c'' k'' + size_of_class c'' <= lst \/ lst + 8192 <= aslot_addr L c'' k'').
                       { destruct LSTF as [Z0|((ql & Hql & Eql) & _)]; [left; exact Z0| right]. rewrite Eql. apply DQ; [apply in_or_app; left; exact Hql|].
                         destruct NE3 as [NE|[Z0|NE]]; [left; exact NE| exfalso| right; rewrite <- Eql; exact NE].
                         rewrite Eql in Z0. destruct (BGEO ql ltac:(apply in_or_app; left; exact Hql)) as (_ & _ & B3 & _). clear -Z0 B3 RES RHI. lia. }
                       assert (DW14 : eb = lst \/ aslot_addr L c'' k'' + size_of_class c'' <= eb \/ eb + 8192 <= aslot_addr L c'' k'').
                       { destruct EBK as [E|[EA2 E]]; [left; exact E| right]. rewrite E. destruct (NEWF EA2) as (_ & _ & KK & _).
                         pose proof (slots_sep_any L st X c'' k'' K_BATCH_CLASS k24 ALO WF ltac:(unfold K_NUM_CLASSES; clear -Hc''; lia) (K24) Hk'' KK
                                       ltac:(destruct NE2 as [NE|[NE|NE]]; [rewrite EA in NE; discriminate| left; exact NE| right; exact NE])) as D.
                         rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
                       assert (DW15 : gl = lst \/ gl = 0 \/ aslot_addr L c'' k'' + size_of_class c'' <= gl \/ gl + 8192 <= aslot_addr L c'' k'').
                       { destruct GLF as [[_ E]|(GD & GQL & [Z0|((q & Hq & Eq) & _)])]; [left; exact E| right; left; exact Z0| right; right].
                         rewrite Eq. apply DQ; [apply in_or_app; right; exact Hq|].
                         destruct NE4 as [NE|[NE|[NE|[NE|NE]]]]; [congruence| left; exact NE| | right; rewrite <- Eq; exact NE| ].
                         - exfalso. rewrite Eq in NE. destruct (BGEO q ltac:(apply in_or_app; right; exact Hq)) as (_ & _ & B3 & _). clear -NE B3 RES RHI. lia.
                         - rewrite NE in *. destruct NE3 as [NE'|[Z0|NE']]; [left; exact NE'| exfalso| right; rewrite <- Eq; exact NE'].
                           rewrite Eq in Z0. destruct (BGEO q ltac:(apply in_or_app; right; exact Hq)) as (_ & _ & B3 & _). clear -Z0 B3 RES RHI. lia. }
                       apply Kres; [clear -P5 RSP; lia | clear -P6 RSP; unfold K_SPACE_SIZE in *; lia | clear -T16; lia | clear -DW9 ABUB S8 EUB; lia
                                   | clear -DW13 P5 RSP RES RHI; lia | clear -DW14 DW13 P5 RSP RES RHI; lia | clear -DW15 DW13 P5 RSP RES RHI; lia].
                   +++ intros b Hb. destruct (busy_of_Some_facts X c'' k'' b Hb) as (IB & CB' & KB'). split; [exact CB'|]. split; [exact KB'|]. exact (awf_fits L st X b WF IB).
      + intros POS''.
        set (AU := aregion L c'' + c_allocated_user (get_cls st c'')) in *.
        assert (U0 : aregion L c'' <= AU /\ AU + (c_mapped_user (get_cls st c'') - c_allocated_user (get_cls st c'')) <= aregion L c'' + K_FREEARR_OFF) by (subst AU; clear -Q1 Q2; lia).
        destruct U0 as [U0 U0'].
        assert (U1 : c'' = c -> aregion L c + c_allocated_user (get_cls st c) <= AU) by (intros E; subst AU; rewrite <- E; clear; lia).
        assert (U2 : c'' = K_BATCH_CLASS -> aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS) <= AU) by (intros E; subst AU; rewrite <- E; clear; lia).
        idtac "UND1".
        apply Kres; [clear -RI4 Q1 U0; lia | subst AU; clear -Q1 Q2 RI2 RI3; unfold K_FREEARR_OFF, K_REGION, K_SPACE_SIZE in *; lia | clear -POS''; lia | | | |].
        * pose proof (undist_vs_user L c'' c _ _ AB S (c_allocated_user (get_cls st c)) (proj1 PC0) (proj2 (proj2 PC0)) ltac:(clear -G3 G4; lia) U1 U0 U0') as D.
          clear -D ABUB S8 EUB. lia.
        * destruct LSTF as [Z0|(_ & F1 & F2 & _)]; [rewrite Z0; right; clear -RI4 RES RHI Q1 U0; lia|].
          exact (undist_vs_user L c'' K_BATCH_CLASS _ _ lst 8192 _ F1 F2 A24 U2 U0 U0').
        * destruct EBF as [Z0|(F1 & F2 & _)]; [rewrite Z0; right; clear -RI4 RES RHI Q1 U0; lia|].
          exact (undist_vs_user L c'' K_BATCH_CLASS _ _ eb 8192 _ F1 F2 A24 U2 U0 U0').
        * assert (GLR : gl = 0 \/ (aregion L K_BATCH_CLASS <= gl /\ gl + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS))).
          { destruct GLF as [[_ ->]|(_ & _ & [Z0|(_ & F1 & F2 & _)])]; [| left; exact Z0| right; split; [exact F1| exact F2]].
            destruct LSTF as [Z0|(_ & F1 & F2 & _)]; [left; exact Z0| right; split; [exact F1| exact F2]]. }
          destruct GLR as [Z0|[F1 F2]]; [rewrite Z0; right; clear -RI4 RES RHI Q1 U0; lia|].
          pose proof (undist_vs_user L c'' K_BATCH_CLASS _ _ gl 8192 _ F1 F2 A24 U2 U0 U0') as D. clear -D. lia.
    - (* [comment removed for export] *)
      eapply (aslot_shadow_update_gen L _ m m' MUn WM st st' X X' c''); [exact SHADOW | apply NDS | exact EC3 | exact EC4 | | | apply shlen_nonneg; clear -QS; lia].
      + intros k'' Hk''.
        pose proof (slot_geo L st X c'' k'' ALO WF ltac:(unfold K_NUM_CLASSES; clear -Hc''; lia) Hk'') as (T16 & TM16 & TAL & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & _).
        assert (D1 : (c'' = c /\ k'' = k) \/ (c'' <> c \/ k'' <> k)) by (clear; lia). destruct D1 as [[Ec Ek]|NE1].
        * (* [comment removed for export] *)
          subst c'' k''. right.
          subst X'. rewrite (busy_of_xbatch' X k24 c k).
          assert (NOK : ((K_BATCH_CLASS =? c) && (k24 =? k)) = false).
          { destruct (Z.eqb_spec K_BATCH_CLASS c) as [E1'|]; [| reflexivity]. destruct (Z.eqb_spec k24 k) as [E2'|]; [| reflexivity]. exfalso.
            destruct (NEWF EA) as (_ & NB & _). pose proof (busy_of_X_self_g L st X BQuar c k n b1 ctx l1 l2 XB WF) as E'. rewrite <- E1', <- E2', NB in E'. discriminate. }
          rewrite NOK, (busy_of_X_self_g L st X BQuar c k n b1 ctx l1 l2 XB WF).
          unfold slot_shadow_bytes, bany. cbn [xb_n xb_st]. rewrite <- EAB. fold S.
          (* [comment removed for export] *)
          eapply cells_frame in SHA; [| exact MUn | exact WM | cbn [cells_size csize Nat.add]; rewrite Nat.add_0_r, Z2Nat.id by (clear -GR3; lia);
                                       apply Kshad; [clear -SHLO; lia| clear -SHHI GR3 GFS SE G0 GE; lia| clear -GR3; lia| left; clear -SE; lia]].
          eapply cells_frame in SHR; [| exact MUn | exact WM | cbn [cells_size csize Nat.add]; rewrite Nat.add_0_r, Z2Nat.id by (clear -GFS GE GR3; unfold granules in *; lia);
                                       apply Kshad; [clear -SHLO SE GR3 G0 EGQ; lia| clear -SHHI GR3 GFS SE G0 GE EGQ; lia| clear -GFS GE GR3; unfold granules in *; lia| right; clear -EGQ; lia]].
          rewrite EGQ in SH'.
          replace (shad UB) with (shad AB + Z.of_nat (Z.to_nat (shlen (rz_size n)))) in SH' by (clear -SE GR3; lia).
          rewrite EGQ in SHR, G0.
          replace (shad UB + shlen (rup n 8)) with (shad AB + Z.of_nat (Z.to_nat (shlen (rz_size n))) + Z.of_nat (Z.to_nat (shlen (rup n 8)))) in SHR by (clear -SE GR3 G0; lia).
          pose proof (cb_app m' _ _ _ _ _ SHA (cb_app m' _ _ _ _ _ SH' SHR)) as FIN.
          assert (GE' : shlen (rup n 8) = granules n) by (rewrite <- EGQ; exact GE). rewrite <- GE'.
          replace (Z.to_nat (shlen (rz_size n)) + (Z.to_nat (shlen (rup n 8)) + Z.to_nat (shlen S - shlen (rz_size n) - shlen (rup n 8))))%nat with (Z.to_nat (shlen S)) in FIN
            by (clear -GR3 G0 GE' GFS; unfold granules in *; lia).
          rewrite <- ?app_assoc in FIN. rewrite <- ?app_assoc. exact FIN.
        * left.
          assert (T2 : (c =? c'') && (k =? k'') = false).
          { destruct (Z.eqb_spec c c'') as [E|]; [| reflexivity]. destruct (Z.eqb_spec k k'') as [E'|]; [| reflexivity]. exfalso. clear -NE1 E E'. lia. }
          split.
          -- subst X'. rewrite (busy_of_xbatch' X k24 c'' k'').
             destruct ((K_BATCH_CLASS =? c'') && (k24 =? k'')) eqn:T1; [| reflexivity].
             destruct (Z.eqb_spec K_BATCH_CLASS c'') as [<-|]; [| discriminate]. destruct (Z.eqb_spec k24 k'') as [<-|]; [| discriminate].
             destruct (NEWF EA) as (_ & NB & _). rewrite NB. rewrite size_of_class_24. rewrite slot_shadow_bbatch by (clear; change (shlen 8192) with 1024; lia).
             reflexivity.
          -- assert (DW : aslot_addr L c'' k'' + size_of_class c'' <= AB \/ AB + S <= aslot_addr L c'' k'').
             { pose proof (slots_sep_any L st X c'' k'' c k ALO WF ltac:(unfold K_NUM_CLASSES; clear -Hc''; lia) HC Hk'' KR NE1) as D.
               rewrite <- EAB, <- ES in D. exact D. }
             pose proof (slot_aligned L c'' k'' SAL ltac:(unfold K_NUM_CLASSES; clear -Hc''; lia)) as AL''.
             apply Kshad.
             ++ rewrite shad_div. unfold ASHOFF. clear -P7 RES RHI. Z.div_mod_to_equations. lia.
             ++ rewrite shad_div, shlen_div. unfold ASHOFF in *. clear -P8 T16. Z.div_mod_to_equations. lia.
             ++ apply shlen_nonneg. clear -T16; lia.
             ++ rewrite EGQ. destruct DW as [D|D].
                ** left. eapply Z.le_trans; [apply shad_sep; [exact D| clear -AL''; Z.div_mod_to_equations; lia]|]. clear -SE GR3; lia.
                ** right. apply shad_sep; [clear -D UBS; lia| exact UB16'].
      + intros POS''.
        set (AU := aregion L c'' + c_allocated_user (get_cls st c'')) in *.
        assert (U0 : aregion L c'' <= AU /\ AU + (c_mapped_user (get_cls st c'') - c_allocated_user (get_cls st c'')) <= aregion L c'' + K_FREEARR_OFF) by (subst AU; clear -Q1 Q2; lia).
        destruct U0 as [U0 U0'].
        assert (U1 : c'' = c -> aregion L c + c_allocated_user (get_cls st c) <= AU) by (intros E; subst AU; rewrite <- E; clear; lia).
        pose proof (undist_vs_user L c'' c _ _ UB (rup n 8) (c_allocated_user (get_cls st c)) ltac:(clear -PC0 ABUB; lia) ltac:(clear -PC0 UBS; lia) ltac:(clear -G3 G4; lia) U1 U0 U0') as D.
        assert (AM : AU mod 8 = 0) by (subst AU; pose proof (mod16_of_class _ _ Q3 QS16 ltac:(clear -QS; lia)) as AM; clear -AM RM''; Z.div_mod_to_equations; lia).
        apply Kshad.
        * rewrite shad_div. unfold ASHOFF. clear -U0 RI4 RES RHI. Z.div_mod_to_equations. lia.
        * rewrite shad_div, shlen_div. unfold ASHOFF, K_FREEARR_OFF, K_REGION, K_SPACE_SIZE in *. clear -U0' RI2 RI3 RES RHI. Z.div_mod_to_equations. lia.
        * clear -POS''; lia.
        * rewrite EGQ. destruct D as [D|D]; [left; apply shad_sep; [exact D| exact AM] | right; apply shad_sep; [exact D| exact UB16']].
  }
  (* [comment removed for export] *)
  assert (AVL' : forall c'', 1 <= c'' < K_NUM_CLASSES -> ashadow_avail L st' m' c'').
  { intros c'' Hc''. pose proof WF as WF0. destruct WF0 as (_ & _ & SAL & _ & _ & PERC & _).
    destruct (PERC c'' Hc'') as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & _).
    pose proof (size_of_class_facts c'' Hc'') as [QS QS16]. pose proof (aregion_mod L c'' SAL) as RM''.
    assert (EC2 : c_mapped_free_array (get_cls st' c'') = c_mapped_free_array (get_cls st c'')) by (destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NE]; [exact M24d| rewrite (GCo' c'' NE); reflexivity]).
    assert (EC4 : c_mapped_user (get_cls st' c'') = c_mapped_user (get_cls st c'')) by (destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NE]; [exact M24a| rewrite (GCo' c'' NE); reflexivity]).
    unfold K_NUM_CLASSES in Hc''.
    assert (RI : al_res L + 4096 <= aregion L c'' /\ aregion L c'' + K_REGION <= al_space_beg L + K_SPACE_SIZE /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104).
    { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc'' RSP. lia. }
    destruct RI as (RI1 & RI2 & RI3).
    assert (PC0 : aregion L c <= AB /\ AB + S <= aregion L c + K_FREEARR_OFF /\ AB + S <= aregion L c + c_allocated_user (get_cls st c)) by (clear -G1 G2 G3 G4; lia).
    eapply ashadow_avail_frame; [exact MUn | exact WM | exact (AVL c'' ltac:(unfold K_NUM_CLASSES; exact Hc'')) | exact EC4 | exact EC2 | |].
    - intros POS''. set (AU := aregion L c'' + c_mapped_user (get_cls st c'')) in *.
      assert (U0 : aregion L c'' <= AU /\ AU + (K_FREEARR_OFF - c_mapped_user (get_cls st c'')) <= aregion L c'' + K_FREEARR_OFF) by (subst AU; clear -Q1 Q2; lia).
      destruct U0 as [U0 U0'].
      assert (U1 : c'' = c -> aregion L c + c_mapped_user (get_cls st c) <= AU) by (intros E; subst AU; rewrite <- E; clear; lia).
      pose proof (undist_vs_user L c'' c _ _ UB (rup n 8) (c_mapped_user (get_cls st c)) ltac:(clear -PC0 ABUB; lia) ltac:(clear -PC0 UBS G3; lia) G4 U1 U0 U0') as D.
      assert (AM : AU mod 8 = 0) by (subst AU; generalize Q4 RM''; clear; unfold K_USER_MAP; intros; Z.div_mod_to_equations; lia).
      apply Kshad.
      + rewrite shad_div. unfold ASHOFF. clear -U0 RI1 RES RHI. Z.div_mod_to_equations. lia.
      + rewrite shad_div, shlen_div. unfold ASHOFF, K_FREEARR_OFF, K_REGION, K_SPACE_SIZE in *. clear -U0' RI2 RI3 RES RHI. Z.div_mod_to_equations. lia.
      + clear -POS''; lia.
      + rewrite EGQ. destruct D as [D|D]; [left; apply shad_sep; [exact D| exact AM] | right; apply shad_sep; [exact D| exact UB16']].
    - intros POS''. set (AU := afreearr L c'' + c_mapped_free_array (get_cls st c'')) in *.
      assert (FA : aregion L c'' + K_FREEARR_OFF <= AU /\ AU + (K_FREEARR_MAX - c_mapped_free_array (get_cls st c'')) <= aregion L c'' + K_REGION).
      { subst AU. unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *. clear -Q5 Q6. lia. }
      destruct FA as [FA1 FA2].
      pose proof (farr_vs_user L c'' c _ _ UB (rup n 8) ltac:(clear -PC0 ABUB; lia) ltac:(clear -PC0 UBS; lia) FA1 FA2) as D.
      assert (AM : AU mod 8 = 0) by (subst AU; generalize Q7 RM''; clear; unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAP; intros; Z.div_mod_to_equations; lia).
      apply Kshad.
      + rewrite shad_div. unfold ASHOFF, K_FREEARR_OFF in *. clear -FA1 RI1 RES RHI. Z.div_mod_to_equations. lia.
      + rewrite shad_div, shlen_div. unfold ASHOFF, K_SPACE_SIZE in *. clear -FA2 RI2 RI3 RES RHI. Z.div_mod_to_equations. lia.
      + clear -POS''; lia.
      + rewrite EGQ. destruct D as [D|D]; [left; apply shad_sep; [exact D| exact AM] | right; apply shad_sep; [exact D| exact UB16']]. }
  (* [comment removed for export] *)
  assert (HS' : ASEC L st' X' m').
  { eapply (hs_frame _ HL L st st' X X' m m'); [exact HS | exact MUn | exact WM | |].
    - unfold sec_untouched, aknown. unfold AINSTANCE, K_SPACE_SIZE in *. change (2^37) with 137438953472 in *.
      assert (SHB : 2201439137792 <= shad UB /\ shad UB + gq <= 17594333495296) by (clear -SHLO SHHI SE GR3 GFS GE EGQ G0; lia).
      (* [comment removed for export] *)
      assert (SHB1 : shad (al_space_beg L) + 536870912 <= shad (aregion L c)).
      { rewrite !shad_div. unfold aregion, K_REGION, K_NUM_CLASSES in *. change (2^32) with 4294967296 in *. clear -HC. Z.div_mod_to_equations. lia. }
      assert (SHB2 : shad (aregion L c) + shlen (c_mapped_user (get_cls st c)) <= shad (al_space_beg L) + 17179869184).
      { pose proof (alayout_space L ALO) as (_ & _ & SPal & _). rewrite !shad_div, shlen_div. unfold aregion, K_REGION, K_ALIGN, K_FREEARR_OFF, K_NUM_CLASSES in *. change (2^32) with 4294967296 in *.
        clear -HC G4 SPal. Z.div_mod_to_equations. lia. }
      (* [comment removed for export] *)
      apply Forall_cons; [cbn [fst snd]; intros a Ha; do 4 right; left; clear -Ha CEIL LO; lia |].
      do 4 (apply Forall_cons; [cbn [fst snd]; intros a Ha; left; left; clear -Ha; unfold AIMG_HI, AINSTANCE; lia |]).   (* [comment removed for export] *)
      do 4 (apply Forall_cons; [cbn [fst snd]; intros a Ha; do 5 right; left; clear -Ha OT TBND TIMG; lia |]).
      apply Forall_cons; [cbn [fst snd]; intros a Ha; do 7 right; left; clear -Ha G5 G6 ABUB S8 EUB RSP; lia |].
      apply Forall_cons; [cbn [fst snd]; intros a Ha; right; left; clear -Ha SE GR3 GFS GE EGQ G0 SHM1 SHM2 SHB1 SHB2; lia |].
      apply Forall_cons; [cbn [fst snd]; intros a Ha; do 8 right; left; clear -Ha; lia |].
      apply Forall_cons; [cbn [fst snd]; intros a Ha; do 9 right; left; clear -Ha; lia |].
      apply Forall_cons; [cbn [fst snd]; intros a Ha; clear -Ha RES RHI RSP LSTF; destruct LSTF as [Z0|(_ & _ & _ & F3 & F4)]; [rewrite Z0, qsz_0 in Ha; left; left; unfold AIMG_HI, AINSTANCE; lia| pose proof (qsz_bound lst); do 7 right; left; lia] |].   (* [comment removed for export] *)
      apply Forall_cons; [cbn [fst snd]; intros a Ha; clear -Ha RES RHI RSP EBF EBNZ; destruct EBF as [Z1|(_ & _ & E3 & E4)]; [exfalso; lia| do 7 right; left; lia] |].
      apply Forall_cons; [cbn [fst snd]; intros a Ha; clear -Ha RES RHI RSP LSTF GLF; destruct GLF as [[_ Z2]|(_ & _ & [Z2|(_ & _ & _ & H3 & H4)])];
        [ subst gl; destruct LSTF as [Z0|(_ & _ & _ & F3 & F4)]; [left; left; unfold AIMG_HI, AINSTANCE; lia| do 7 right; left; lia] | left; left; unfold AIMG_HI, AINSTANCE; lia | do 7 right; left; lia] |].
      apply Forall_nil.
    - exact (sec_same_core st st' SC (sec_chunks_qperm st st' ELIVE (st_after_enq_qfilt is_sec st (CPrim c n) eq_refl))). }
  assert (BL' : ablocks L st' X' LB) by (subst X'; exact (ablocks_xbatchR L st st' X LB k24 ELIVE BL)).
  assert (FKD : forall cls FA sz, In (mkABlock (ABFake cls) FA sz) LB -> al_fake L <= FA /\ 0 <= sz /\ FA + sz <= al_fake L + 11571200)
    by (intros cls FA sz Hin; exact (proj1 (proj2 BL) cls FA sz Hin)).
  pose proof (ao_fake L ALO) as FKO. pose proof (aobj_int _ _ FKO ltac:(clear; lia)) as (FKi & FKa & [kF FBND]). unfold aobj in FKO.   (* [comment removed for export] *)
  pose proof (ad_t_fake L ALO) as D_t_f. pose proof (ad_fake_res L ALO) as D_f_res. pose proof (ad_nodes_fake L ALO) as D_n_f. pose proof (ad_store_fake L ALO) as D_s_f.
  unfold adisj in D_t_f, D_f_res, D_n_f, D_s_f. box D_t_f. box D_f_res. box D_n_f. box D_s_f.
  assert (HFK' : AFK L LB m').
  { eapply (hf_frame _ HL L LB m m'); [exact HFK | exact MUn | exact WM |].
    - pose proof (ao_dtls L ALO) as DTO. pose proof (aobj4_int _ DTO) as (_ & _ & [kD DBND] & [jD DIMG]). unfold aobj in DTO.   (* [comment removed for export] *)
      pose proof (ad_t_dtls L ALO) as D1. pose proof (ad_dtls_res L ALO) as D2. pose proof (ad_nodes_dtls L ALO) as D3. pose proof (ad_store_dtls L ALO) as D4.
      unfold adisj in D1, D2, D3, D4.
      unfold fake_untouched. unfold K_SPACE_SIZE in *. change (2^37) with 137438953472 in *.
      assert (SHF : (shad (al_fake L) + shlen 11571200 <= shad UB \/ shad UB + gq <= shad (al_fake L))
                    /\ (addr! (shad AddrAU.img_hi)) <= shad (al_fake L) /\ shad (al_fake L) + shlen 11571200 <= 17594333495296).   (* [comment removed for export] *)
      { split; [| rewrite shad_div, shlen_div; unfold ASHOFF; pose proof atop_range as AR8; clear -FKO FKi FBND AR8; Z.div_mod_to_equations; lia].
        pose proof D_f_res as DFR. unbox DFR. rewrite EGQ. destruct DFR as [D|D].
        - left. apply shad_sep; [| clear -FKO FKi FBND; Z.div_mod_to_equations; lia]. clear -D RSP G5 ABUB. lia.
        - right. apply shad_sep; [| exact UB16']. clear -D RSP G6 UBS. lia. }
      destruct SHF as (SHF1 & SHF2 & SHF3).
      assert (SHB : 2201439137792 <= shad UB /\ shad UB + gq <= 17594333495296) by (clear -SHLO SHHI SE GR3 GFS GE EGQ G0; lia).
      pose proof D_t_f as DTF; unbox DTF. pose proof D_f_res as DFR; unbox DFR. pose proof D_n_f as DNF; unbox DNF. pose proof D_s_f as DSF; unbox DSF.
      assert (LSTR : (lst = 0 /\ qsz lst = 8) \/ (al_res L + 4096 <= lst /\ lst + 8192 <= al_res L + 137439023104 /\ qsz lst = 8192))   (* [comment removed for export] *)
        by (destruct LSTF as [Z0|(_ & _ & _ & F3 & F4)]; [left; split; [exact Z0| apply qsz_eq0; exact Z0]| right; split; [exact F3| split; [exact F4| apply qsz_pos; clear -F3 RES RHI; lia]]]).
      assert (EBR : al_res L + 4096 <= eb /\ eb + 8192 <= al_res L + 137439023104) by (destruct EBF as [Z0|(_ & _ & F3 & F4)]; [exfalso; clear -Z0 EBNZ; lia| split; assumption]).   (* [comment removed for export] *)
      assert (GLRR : gl = lst \/ gl = 0 \/ (al_res L + 4096 <= gl /\ gl + 8192 <= al_res L + 137439023104))
        by (destruct GLF as [[_ Z2]|(_ & _ & [Z2|(_ & _ & _ & H3 & H4)])]; [left; exact Z2| right; left; exact Z2| right; right; split; assumption]).
      (* [comment removed for export] *)
      let a1 := solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a2 := solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a3 := solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a4 := solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia] in
      let a5 := solve [clear -RES RHI RSP G5 G6 ABUB S8 EUB DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a6 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia] in
      let a7 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia] in
      let a8 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia] in
      let lad := first [ a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | match goal with |- ?G => idtac "FAKELEFT" G end ] in
      let el t := (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *; first [ t | lad ] |]) in
      el a1.
      let a1 := solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a2 := solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a3 := solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a4 := solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia] in
      let a5 := solve [clear -RES RHI RSP G5 G6 ABUB S8 EUB DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a6 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia] in
      let a7 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia] in
      let a8 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia] in
      let lad := first [ a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | match goal with |- ?G => idtac "FAKELEFT" G end ] in
      let el t := (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *; first [ t | lad ] |]) in
      el a1.
      let a1 := solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a2 := solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a3 := solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a4 := solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia] in
      let a5 := solve [clear -RES RHI RSP G5 G6 ABUB S8 EUB DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a6 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia] in
      let a7 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia] in
      let a8 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia] in
      let lad := first [ a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | match goal with |- ?G => idtac "FAKELEFT" G end ] in
      let el t := (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *; first [ t | lad ] |]) in
      el a1.
      let a1 := solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a2 := solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a3 := solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a4 := solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia] in
      let a5 := solve [clear -RES RHI RSP G5 G6 ABUB S8 EUB DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a6 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia] in
      let a7 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia] in
      let a8 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia] in
      let lad := first [ a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | match goal with |- ?G => idtac "FAKELEFT" G end ] in
      let el t := (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *; first [ t | lad ] |]) in
      el a1.
      let a1 := solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a2 := solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a3 := solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a4 := solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia] in
      let a5 := solve [clear -RES RHI RSP G5 G6 ABUB S8 EUB DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a6 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia] in
      let a7 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia] in
      let a8 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia] in
      let lad := first [ a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | match goal with |- ?G => idtac "FAKELEFT" G end ] in
      let el t := (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *; first [ t | lad ] |]) in
      el a1.
      let a1 := solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a2 := solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a3 := solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a4 := solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia] in
      let a5 := solve [clear -RES RHI RSP G5 G6 ABUB S8 EUB DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a6 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia] in
      let a7 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia] in
      let a8 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia] in
      let lad := first [ a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | match goal with |- ?G => idtac "FAKELEFT" G end ] in
      let el t := (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *; first [ t | lad ] |]) in
      el a2.
      let a1 := solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a2 := solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a3 := solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a4 := solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia] in
      let a5 := solve [clear -RES RHI RSP G5 G6 ABUB S8 EUB DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a6 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia] in
      let a7 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia] in
      let a8 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia] in
      let lad := first [ a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | match goal with |- ?G => idtac "FAKELEFT" G end ] in
      let el t := (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *; first [ t | lad ] |]) in
      el a2.
      let a1 := solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a2 := solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a3 := solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a4 := solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia] in
      let a5 := solve [clear -RES RHI RSP G5 G6 ABUB S8 EUB DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a6 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia] in
      let a7 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia] in
      let a8 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia] in
      let lad := first [ a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | match goal with |- ?G => idtac "FAKELEFT" G end ] in
      let el t := (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *; first [ t | lad ] |]) in
      el a2.
      let a1 := solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a2 := solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a3 := solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a4 := solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia] in
      let a5 := solve [clear -RES RHI RSP G5 G6 ABUB S8 EUB DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a6 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia] in
      let a7 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia] in
      let a8 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia] in
      let lad := first [ a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | match goal with |- ?G => idtac "FAKELEFT" G end ] in
      let el t := (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *; first [ t | lad ] |]) in
      el a2.
      let a1 := solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a2 := solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a3 := solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a4 := solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia] in
      let a5 := solve [clear -RES RHI RSP G5 G6 ABUB S8 EUB DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a6 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia] in
      let a7 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia] in
      let a8 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia] in
      let lad := first [ a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | match goal with |- ?G => idtac "FAKELEFT" G end ] in
      let el t := (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *; first [ t | lad ] |]) in
      el a5.
      let a1 := solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a2 := solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a3 := solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a4 := solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia] in
      let a5 := solve [clear -RES RHI RSP G5 G6 ABUB S8 EUB DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a6 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia] in
      let a7 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia] in
      let a8 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia] in
      let lad := first [ a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | match goal with |- ?G => idtac "FAKELEFT" G end ] in
      let el t := (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *; first [ t | lad ] |]) in
      el a4.
      let a1 := solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a2 := solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a3 := solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a4 := solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia] in
      let a5 := solve [clear -RES RHI RSP G5 G6 ABUB S8 EUB DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a6 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia] in
      let a7 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia] in
      let a8 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia] in
      let lad := first [ a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | match goal with |- ?G => idtac "FAKELEFT" G end ] in
      let el t := (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *; first [ t | lad ] |]) in
      el a3.
      let a1 := solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a2 := solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a3 := solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a4 := solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia] in
      let a5 := solve [clear -RES RHI RSP G5 G6 ABUB S8 EUB DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a6 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia] in
      let a7 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia] in
      let a8 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia] in
      let lad := first [ a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | match goal with |- ?G => idtac "FAKELEFT" G end ] in
      let el t := (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *; first [ t | lad ] |]) in
      el a3.
      let a1 := solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a2 := solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a3 := solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a4 := solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia] in
      let a5 := solve [clear -RES RHI RSP G5 G6 ABUB S8 EUB DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a6 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia] in
      let a7 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia] in
      let a8 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia] in
      let lad := first [ a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | match goal with |- ?G => idtac "FAKELEFT" G end ] in
      let el t := (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *; first [ t | lad ] |]) in
      el a6.
      let a1 := solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a2 := solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a3 := solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a4 := solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia] in
      let a5 := solve [clear -RES RHI RSP G5 G6 ABUB S8 EUB DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a6 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia] in
      let a7 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia] in
      let a8 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia] in
      let lad := first [ a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | match goal with |- ?G => idtac "FAKELEFT" G end ] in
      let el t := (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *; first [ t | lad ] |]) in
      el a7.
      let a1 := solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a2 := solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a3 := solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a4 := solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia] in
      let a5 := solve [clear -RES RHI RSP G5 G6 ABUB S8 EUB DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia] in
      let a6 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia] in
      let a7 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia] in
      let a8 := solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia] in
      let lad := first [ a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | match goal with |- ?G => idtac "FAKELEFT" G end ] in
      let el t := (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *; first [ t | lad ] |]) in
      el a8.
      apply Forall_nil. }
  (* [comment removed for export] *)
  assert (GNB : g_nb g = Z.of_nat (length (a_qglob st))) by reflexivity.
  assert (GFST : g_fst g = qfirst L (q_glob Q)) by reflexivity.
  assert (GQB : g_qb g = a_qglob_bytes st) by reflexivity.
  assert (GFU : g_full g = match a_qglob st with [] => false | _ :: _ => true end) by reflexivity.
  destruct DKP as [MX' DKP'].
  pose proof NUMB as NUM'.
  pose proof (st_after_q st2) as [DRN NDR]. fold st' in DRN, NDR.
  assert (QK' : aquar_glob_const_mb qmb m').
  { split; [| exact MX']. eapply cells_frame; [exact QK | exact MUn | exact WM |]. cbn [cells_size csize Nat.add]. apply Kimg; clear; unfold AQ_MAX, AIMG_HI; lia. }
  assert (IA' : aintal true m').
  { split; [exact FL'|]. split; [exact IAS'|]. intros _ j Hj. apply IAM'. revert Hj. clear. unfold AIA_MAP1_LEN. cbn. lia. }
  (* [comment removed for export] *)
  assert (BLST : forall q, In q (q_loc Q ++ q_glob Q) -> abatch_addr L (qb_slot q) <> lst ->
      abatch_addr L (qb_slot q) + 8192 <= lst \/ lst + 8192 <= abatch_addr L (qb_slot q) \/ lst = 0).
  { intros q Hq NE. destruct LSTF as [Z0|((ql & Hql & Eql) & _)]; [right; right; exact Z0|].
    destruct (BDIS q ql Hq ltac:(apply in_or_app; left; exact Hql)) as [E|E]; [exfalso; apply NE; rewrite Eql; exact E| rewrite Eql].
    destruct E as [E|E]; [left; exact E| right; left; exact E]. }
  assert (BFR : forall q, In q (q_loc Q ++ q_glob Q) -> abatch_addr L (qb_slot q) <> lst -> abatch_addr L (qb_slot q) <> gl ->
      disjoint_from (Wf (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) (abatch_addr L (qb_slot q)) 8192).
  { intros q Hq NL NG. destruct (BGEO q Hq) as (_ & _ & F3 & F4). pose proof (SEPQ q Hq) as SQ. pose proof (BLST q Hq NL) as DL.
    assert (DE : eb = lst \/ abatch_addr L (qb_slot q) + 8192 <= eb \/ eb + 8192 <= abatch_addr L (qb_slot q)).
    { destruct EBK as [E|[EA2 E]]; [left; exact E| right]. rewrite E.
      destruct (KDIS q Hq EA2) as [D|D]; [right; exact D| left; exact D]. }
    assert (DG : gl = lst \/ gl = 0 \/ abatch_addr L (qb_slot q) + 8192 <= gl \/ gl + 8192 <= abatch_addr L (qb_slot q)).
    { destruct GLF as [[_ E]|(_ & _ & [Z0|((qg & Hqg & Eqg) & _)])]; [left; exact E| right; left; exact Z0| right; right].
      destruct (BDIS q qg Hq ltac:(apply in_or_app; right; exact Hqg)) as [E|E]; [exfalso; apply NG; rewrite Eqg; exact E| rewrite Eqg; exact E]. }
    apply Kres; clear -F3 F4 RES RHI SQ DL DE DG ABUB S8 EUB; lia. }
  exact (store_freeR_gen_t2 qmb B L RNG sp m st LB X Q c k n b1 ctx lo k24 l1 l2 stj chunks ALO ARNG AR BL HFK XB N1 pend PEND EA NUMB lst EK CEIL LO m' id sj' eb gl gq WM MI' IDR HDR' FC' SH' QC' EKP MX' DKP' STATS' LSJ' UW' FL' IAS' IAM' DEP' NEWF WF RT INST T0 T40 CACHES CSTATS STATS0 UNW TFS TSH CLS AQ HS HD HRO HRT2 AVL RT3 HC KR N0 FIT0 B10 AT0 CTX0 HM16 UB16 ABUB ABHM HLO UBS ABCE HHI N65 NQM ABLO RUP RUP8 S8 S16 SM16 AL16 G1 G2 G3 G4 G5 G6 G7 G8 R8 M8 DT DC DN DSO DF SE GR3 GE G0 GFS SHLO SHHI SHM1 SHM2 RZ1 RZ2 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RES OT OC ON OS kT TBND jT TIMG Ci kC CBND Ni kN NBND Si kS SBND RHI RSP D_t_res D_n_res D_s_res D_c_res D_c_n D_c_s D_c_t SPR EAB EUB ES EHM UB16' UJR LH SHA SHR QK MX QC ABL GCQ ABG FL IAS IAM CP NUM NB1 NB2 NF NC NM LN1 LN2 ND2 BSI CNT EAPP0 SB1 SB2 SB3 ED0 EBK EBB GL GLST BGEO A24 LSTF GDR GLF EBF ELST EEB EGL EGQ MUn EBNZ KF SC ECIN ELIVE ENEXT ESB EPA CLa CLb ENRES ENSEC GCo M24a M24b M24c M24d GC24 GCo' NDS MC' WF' RT' INST' HRO' HRT2' RT3' THR' SEPQ SEPK SEPL SEPE SEPG BDIS KDIS RC CLS' AVL' HS' BL' FKD FKO FKi FKa kF FBND D_t_f D_f_res D_n_f D_s_f HFK' GNB GFST GQB GFU NUM' DRN NDR QK' IA' BLST BFR).
Qed.

Theorem store_freeR_gen : forall (qmb : Z) (B : astate -> Prop)
         (L : alayout) (RNG : footprint) (sp : word)
         (m : amem) (s : astate) (LB : list ablock) (X : aconc) (Q : qconc) (c k n b1 ctx lo k24 : Z)
         (l1 l2 : list xbusy) (stj : word) (chunks : list word),
  let ch := CPrim c n in
  let sq := st_enq s ch in
  let ek := ek_of L s X Q n k24 stj chunks in
  let g := g_of L s Q (ek_delta ek n) in
  alayout_ok L -> arng L RNG s -> AREP (AHQm DI ASEC AFK Q) L s X m -> ablocks L s X LB -> AFK L LB m ->
  x_busy X = l1 ++ bquar c k n b1 ctx :: l2 -> 1 <= n ->
  (exists pend, q_pend Q = (c, k) :: pend) ->
  enq_is_app s = false ->
  nth_error (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (c_count (get_cls s K_BATCH_CLASS) - 1)) = Some k24 ->
  busy_of X K_BATCH_CLASS k24 = None -> 0 <= k24 < ndist s K_BATCH_CLASS ->
  ~ In k24 (map qb_slot (q_loc Q ++ q_glob Q)) ->
  junk_at m (abatch_addr L k24) 8192 -> fill_at m (shad (abatch_addr L k24)) (shlen 8192) 0xfa ->
  a_cinit s = true -> 0 < c_count (get_cls s K_BATCH_CLASS) ->
  B (st_after sq) ->
  ek_pre ek RNG (al_t L) (Z.of_nat (length (a_qloc s))) (qlast L (q_loc Q)) n (fhm L c k n) m ->
  ATOP <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
  forall m',
    free_mem_post qmb DI L ek g sp (al_t L) (fhm L c k n) n
                  (Z.of_nat (length (a_qloc s))) (qfirst L (q_loc Q)) (qlast L (q_loc Q)) (a_qloc_bytes s) b1 ctx m m' ->
    aheap_pres CI LB (bv_unsigned sp) m m'
    /\ AHEAP_mb qmb B (AHQ DI ASEC AFK) L RNG (st_after sq) LB m'.
Proof.
  intros qmb B L RNG sp m st LB X Q c k n b1 ctx lo k24 l1 l2 stj chunks.
  cbv zeta. intros ALO ARNG AR BL HFK XB N1 [pend PEND] EA NK0 NB0 KK0 NIB0 JK0 FSH0 CIN0 POS0 NUMB EK CEIL LO m' PM. unfold AFREE_STACK in LO.
  assert (NEWF : enq_is_app st = false ->
        nth_error (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (c_count (get_cls st K_BATCH_CLASS) - 1)) = Some k24
     /\ busy_of X K_BATCH_CLASS k24 = None /\ 0 <= k24 < ndist st K_BATCH_CLASS
     /\ ~ In k24 (map qb_slot (q_loc Q ++ q_glob Q))
     /\ junk_at m (abatch_addr L k24) 8192 /\ fill_at m (shad (abatch_addr L k24)) (shlen 8192) 0xfa
     /\ a_cinit st = true /\ 0 < c_count (get_cls st K_BATCH_CLASS)) by (intros _; repeat (split; [assumption|]); exact POS0).
  clear NK0 NB0 KK0 NIB0 JK0 FSH0 CIN0 POS0.
  set (st2 := st_enq st (CPrim c n)) in *.
  set (ek := ek_of L st X Q n k24 stj chunks) in *.
  set (g := g_of L st Q (ek_delta ek n)) in *.
  (* [comment removed for export] *)
  pose proof AR as AR0. destruct AR0 as (WF & RT & INST & THR & CLS & HQ & HS & HD & HRO & HRT2 & AVL & RT3).
  cbn [ah_quar ah_sec ah_depot AHQm] in HQ, HS, HD. rename HQ into AQ.
  destruct THR as (T0 & T40 & CACHES & CSTATS & STATS0 & UNW & TFS & TSH).
  destruct (any_range L st X BQuar c k n b1 ctx l1 l2 XB WF) as [HC KR].
  pose proof (any_facts L st X BQuar c k n b1 ctx l1 l2 XB WF ltac:(discriminate)) as (N0 & FIT0 & B10 & AT0 & CTX0).
  pose proof (chunk_geo L st X c k n ALO WF HC KR (proj1 N0) FIT0) as (HM16 & UB16 & ABUB & ABHM & HLO & UBS & ABCE & HHI & N65 & NQM & ABLO & RUP & RUP8 & S8).
  pose proof (slot_geo L st X c k ALO WF HC KR) as (S16 & SM16 & AL16 & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & R8 & M8).
  pose proof (slot_sep_objects L st X c k ALO WF HC KR) as (DT & DC & DN & DSO & DF).
  pose proof (chunk_shadow_geo L st X c k n ALO WF HC KR (proj1 N0) FIT0) as (SE & GR3 & GE & G0 & GFS & SHLO & SHHI & SHM1 & SHM2).
  pose proof (rz_size_facts n (proj1 N0)) as [RZ1 RZ2].
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4).
  pose proof (alayout_ctx L ALO) as (CL1 & CL2 & CL3 & CL4 & CL5).
  pose proof (alayout_depot L ALO) as (DL1 & DL2 & DL3 & DL4 & DL5 & DL6 & DL7 & DL8 & DL9 & DL10).
  pose proof (alayout_stack L ALO) as (STK1 & STK2 & STK3).
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (ao_res L ALO) as RES. pose proof (ao_t L ALO) as OT. pose proof (ao_ctx L ALO) as OC. pose proof (ao_nodes L ALO) as ON. pose proof (ao_store L ALO) as OS.
  pose proof (aobj4_int _ OT) as (_ & _ & [kT TBND] & [jT TIMG]).   (* [comment removed for export] *)
  pose proof (aobj_int _ _ OC ltac:(clear; lia)) as (Ci & _ & [kC CBND]). pose proof (aobj_int _ _ ON ltac:(clear; lia)) as (Ni & _ & [kN NBND]).
  pose proof (aobj_int _ _ OS ltac:(clear; lia)) as (Si & _ & [kS SBND]). pose proof (ao_res_hi L ALO) as RHI.
  unfold aobj in RES, OT, OC, ON, OS. pose proof (ao_space L ALO) as RSP.
  pose proof (ad_t_res L ALO) as D_t_res. pose proof (ad_nodes_res L ALO) as D_n_res. pose proof (ad_store_res L ALO) as D_s_res.
  pose proof (ad_ctx_res L ALO) as D_c_res. pose proof (ad_ctx_nodes L ALO) as D_c_n. pose proof (ad_ctx_store L ALO) as D_c_s.
  unfold adisj in D_t_res, D_n_res, D_s_res, D_c_res, D_c_n, D_c_s.
  assert (D_c_t : al_ctx L + 65536 <= al_t L \/ al_t L + 4096 <= al_ctx L) by (pose proof (ad_t_ctx L ALO) as X1; unfold adisj in X1; clear -X1; lia).
  box DL7. box DL8. box DL9. box DL10. box D_t_res. box D_n_res. box D_s_res. box D_c_res. box D_c_n. box D_c_s. box D_c_t. box CL5.
  box DT. box DC. box DN. box DSO. box DF.
  word_range sp SPR.
  set (S := size_of_class c) in *. set (AB := aslot_addr L c k) in *. set (UB := AB + rz_size n) in *.
  assert (EAB : AB = aslot_addr L c k) by reflexivity. assert (EUB : UB = AB + rz_size n) by reflexivity. assert (ES : S = size_of_class c) by reflexivity.
  assert (EHM : fhm L c k n = UB - 16) by (unfold fhm; subst AB UB; clear; lia).
  assert (UB16' : UB mod 8 = 0) by (clear -UB16; Z.div_mod_to_equations; lia).
  rewrite EHM in PM.
  (* [comment removed for export] *)
  destruct (read_chunk_q L st X m c k n b1 ctx l1 l2 ALO WF XB (conj (proj1 (proj2 (proj2 (CLS c HC)))) (proj2 (proj2 (proj2 (CLS c HC))))))
    as (UJR & LH & SHA & SHR).
  fold AB in UJR, LH, SHA, SHR. fold UB in UJR, LH, SHR. fold S in UJR, SHR.
  (* [comment removed for export] *)
  pose proof AQ as AQ0. destruct AQ0 as ([QK MX] & [QC ABL] & [GCQ ABG] & (FL & IAS & IAM) & CP & NUM).
  pose proof NUM as NUM0. destruct NUM0 as (NB1 & NB2 & NF & NC & NM).
  pose proof CP as CP0. destruct CP0 as (LN1 & LN2 & _ & _ & ND2 & BSI & _).
  (* [comment removed for export] *)
  assert (CNT : enq_app st (CPrim c n) = None -> 0 < c_count (get_cls st K_BATCH_CLASS)) by (intros _; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (NEWF EA))))))))).
  assert (EAPP0 : enq_app st (CPrim c n) = None).
  { destruct (enq_app st (CPrim c n)) as [sx|] eqn:EAPP; [exfalso| reflexivity].
    assert (EA1 : enq_is_app st = true) by (apply (proj2 (enq_is_app_spec st (CPrim c n))); eexists; exact EAPP). congruence. }
  assert (SB : a_qloc_bytes st2 = a_qloc_bytes st + ek_delta ek n /\ a_qglob_bytes st2 = a_qglob_bytes st /\ a_qglob st2 = a_qglob st).
  { subst st2 ek. unfold st_enq, ek_of. rewrite EAPP0, EA. cbn [ek_delta]. pose proof (enq_new_core (CPrim c n) st) as (_ & G1' & G2' & _ & _ & L2' & _).
    rewrite G1', G2', L2'. cbn [chunk_size]. unfold Q_BATCH_BYTES. repeat split; try reflexivity. clear; lia. }
  destruct SB as (SB1 & SB2 & SB3).
  assert (ED0 : 0 <= ek_delta ek n /\ ek_delta ek n <= n + 8192) by (subst ek; unfold ek_of; rewrite EA; cbn [ek_delta]; lia).
  assert (EBK : ek_b ek (qlast L (q_loc Q)) = qlast L (q_loc Q) \/ (enq_is_app st = false /\ ek_b ek (qlast L (q_loc Q)) = abatch_addr L k24)).
  { subst ek. unfold ek_of. rewrite EA; cbn [ek_b]. right; split; reflexivity. }
  assert (EBB : ek_b ek (qlast L (q_loc Q)) = qlast L (q_loc Q)
      \/ exists kk, ek_b ek (qlast L (q_loc Q)) = abatch_addr L kk /\ 0 <= kk < ndist st K_BATCH_CLASS /\ ~ In kk (map qb_slot (q_loc Q ++ q_glob Q))).
  { destruct EBK as [E|[EA2 E]]; [left; exact E| right; exists k24]. destruct (NEWF EA2) as (NK & NB & KK & NIB & _). split; [exact E|]. split; [exact KK| exact NIB]. }
  (* g's fields by g_of (read_dk's last two facts, which do not need the no-recycle premise) *)
  assert (GL : g_lst g = qlast L (q_glob Q)) by reflexivity.
  assert (GLST : dk_glst g (qlast L (q_loc Q)) = (if Q_CACHE <? a_qloc_bytes st + ek_delta ek n then qlast L (q_glob Q) else qlast L (q_loc Q)))
    by reflexivity.
  set (lst := qlast L (q_loc Q)) in *. set (eb := ek_b ek lst) in *. set (gl := dk_glst g lst) in *. set (gq := shlen (rup n 8)) in *.
  (* [comment removed for export] *)
  assert (BGEO : forall q, In q (q_loc Q ++ q_glob Q) ->
      aregion L K_BATCH_CLASS <= abatch_addr L (qb_slot q) /\ abatch_addr L (qb_slot q) + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS)
      /\ al_res L + 4096 <= abatch_addr L (qb_slot q) /\ abatch_addr L (qb_slot q) + 8192 <= al_res L + 137439023104).
  { intros q Hq. pose proof (slot_geo L st X K_BATCH_CLASS (qb_slot q) ALO WF (K24) (bslot_range L st X Q WF CP q Hq)) as (_ & _ & _ & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & _).
    rewrite size_of_class_24 in Q2, Q6. unfold abatch_addr. unfold K_SPACE_SIZE in Q6. change (2^37) with 137438953472 in Q6.
    generalize Q1 Q2 Q5 Q6 RSP; clear; intros. lia. }
  assert (A24 : c_allocated_user (get_cls st K_BATCH_CLASS) <= K_FREEARR_OFF).
  { destruct WF as (_ & _ & _ & _ & _ & PERC & _). destruct (PERC K_BATCH_CLASS (K24)) as (Q1 & Q2 & _). lia. }
  assert (LSTF : lst = 0 \/ ((exists q, In q (q_loc Q) /\ lst = abatch_addr L (qb_slot q))
                            /\ aregion L K_BATCH_CLASS <= lst /\ lst + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS)
                            /\ al_res L + 4096 <= lst /\ lst + 8192 <= al_res L + 137439023104)).
  { subst lst. destruct (qlast_cases L (q_loc Q)) as [E0|(q & Hq & Eq)]; [left; exact E0| right].
    assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; left; exact Hq).
    rewrite Eq. split; [exists q; split; [exact Hq| reflexivity]|]. exact (BGEO q INq). }
  assert (GDR : g_drain g = (Q_CACHE <? a_qloc_bytes st + ek_delta ek n)) by reflexivity.
  assert (GLF : (g_drain g = false /\ gl = lst)
             \/ (g_drain g = true /\ gl = qlast L (q_glob Q)
                 /\ (gl = 0 \/ ((exists q, In q (q_glob Q) /\ gl = abatch_addr L (qb_slot q))
                            /\ aregion L K_BATCH_CLASS <= gl /\ gl + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS)
                            /\ al_res L + 4096 <= gl /\ gl + 8192 <= al_res L + 137439023104)))).
  { subst gl. rewrite GLST, GDR. destruct (Q_CACHE <? a_qloc_bytes st + ek_delta ek n); [right| left; split; reflexivity].
    split; [reflexivity|]. split; [reflexivity|].
    destruct (qlast_cases L (q_glob Q)) as [E0|(q & Hq & Eq)]; [left; exact E0| right].
    assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; exact Hq).
    rewrite Eq. split; [exists q; split; [exact Hq| reflexivity]|]. exact (BGEO q INq). }
  assert (EBF : eb = 0 \/ (aregion L K_BATCH_CLASS <= eb /\ eb + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS)
                            /\ al_res L + 4096 <= eb /\ eb + 8192 <= al_res L + 137439023104)).
  { subst eb. destruct EBK as [E|[EA2 E]].
    - rewrite E. destruct LSTF as [Z0|(_ & FF)]; [left; exact Z0| right; exact FF].
    - right. rewrite E. destruct (NEWF EA2) as (_ & _ & KK & _). pose proof (slot_geo L st X K_BATCH_CLASS k24 ALO WF (K24) KK) as (_ & _ & _ & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & _).
      rewrite size_of_class_24 in Q2, Q6. unfold abatch_addr. unfold K_SPACE_SIZE in Q6. change (2^37) with 137438953472 in Q6.
      generalize Q1 Q2 Q5 Q6 RSP; clear; intros. lia. }
  (* [comment removed for export] *)
  destruct PM as (id & sj' & MU & WM & MI' & IDR & HDR' & FC' & SH' & QC' & EKP & DKP & STATS' & LSJ' & UW' & FL' & IAS' & IAM' & DEP').
  fold lst in MU, QC', EKP, DKP, EBK. fold eb in MU, EBK. fold gl in MU. fold gq in MU, SH'.
  replace (UB - 16 + 16) with UB in MU, FC', SH' by (clear; lia).
  assert (ELST : lst = qlast L (q_loc Q)) by reflexivity. assert (EEB : eb = ek_b ek lst) by reflexivity.
  assert (EGL : gl = dk_glst g lst) by reflexivity. assert (EGQ : gq = shlen (rup n 8)) by reflexivity.
  clearbody lst eb gl gq.
  (* [comment removed for export] *)
  assert (MUn : munch (Wf (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) m m').
  { eapply munch_weaken; [| exact MU]. solve_sub_fp sp. }
  clear MU.
  assert (EBNZ : (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= eb) by (rewrite EEB; exact (ek_pre_b_hi _ _ _ _ _ _ _ _ EK)).   (* [comment removed for export] *)
  assert (KF : kfactsF (bv_unsigned sp) (al_t L) AB S UB gq (al_nodes L) (al_store L) (al_res L) (al_ctx L) lo (shlen (rz_size n)) (shlen S) lst eb gl).
  { unfold kfactsF. unfold K_SPACE_SIZE in *. change (2^37) with 137438953472 in *.
    assert (GQ1 : 1 <= gq) by (rewrite EGQ, shlen_div; generalize RUP RUP8 N1; clear; intros; Z.div_mod_to_equations; lia).
    generalize CEIL LO OT OC ON OS RES RHI RSP G5 G6 ABUB UBS S8 RUP EUB SHLO SE GR3 GQ1 GFS GE SHHI LSTF EBF GLF EBNZ. clear. intros.
    unfold iclr, AIMG_LO, AIMG_HI in *.   (* [comment removed for export] *)
    (destruct LSTF as [Z0|(_ & FF)]; [rewrite (qsz_eq0 lst Z0) | rewrite (qsz_pos lst) by (atop_facts; lia)]);
    (destruct EBF as [Z1|FF1]; [exfalso; atop_facts; lia|]); destruct GLF as [[_ Z2]|(_ & _ & [Z2|(_ & FF2)])];
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    1: repeat split; first [assumption | lia].
    1: repeat split; first [assumption | lia].
    1: repeat split; first [assumption | lia].
    1: repeat split; first [assumption | lia].
    1: repeat split; first [assumption | lia].
    1: repeat split; first [assumption | lia].
  }
  pose proof (KF_img _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kimg.
  pose proof (KF_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Klow.
  pose proof (KF_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Khi.
  pose proof (KF_shad _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kshad.
  pose proof (KF_ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_c_t) (unbxF D_c_res) (unbxF D_c_n) (unbxF D_c_s)) as Kctx.
  pose proof (KF_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF DL7) (unbxF DL8)) as Kt.
  pose proof (KF_res _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF D_n_res) (unbxF D_s_res)) as Kres.
  pose proof (KF_obj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kobj.
  (* [comment removed for export] *)
  assert (SC : same_core st (st_after st2) /\ a_cinit (st_after st2) = a_cinit st /\ a_live (st_after st2) = a_live st /\ a_next (st_after st2) = a_next st
               /\ a_space_beg (st_after st2) = a_space_beg st /\ a_ptr_array (st_after st2) = a_ptr_array st
               /\ (enq_is_app st = true -> a_cls (st_after st2) = a_cls st)
               /\ (enq_is_app st = false -> a_cls (st_after st2) = <[ K_BATCH_CLASS := cls_set_count (c_count (get_cls st K_BATCH_CLASS) - 1) (get_cls st K_BATCH_CLASS) ]> (a_cls st))).
  { pose proof (st_after_core st2) as [SC2 CL2'].
    assert (SC1 : same_core st st2 /\ (enq_is_app st = true -> a_cls st2 = a_cls st) /\ (enq_is_app st = false -> a_cls st2 = <[ K_BATCH_CLASS := cls_set_count (c_count (get_cls st K_BATCH_CLASS) - 1) (get_cls st K_BATCH_CLASS) ]> (a_cls st))).
    { subst st2. unfold st_enq. rewrite EAPP0.
      pose proof (enq_new_core (CPrim c n) st) as (C1 & _ & _ & _ & _ & _ & C7). split; [exact C1|].
      split; [| intros _; exact C7]. intros EA'. exfalso. congruence. }
    destruct SC1 as (SC1 & CLa & CLb). pose proof (same_core_trans _ _ _ SC1 SC2) as SC3.
    pose proof SC3 as SC0. destruct SC0 as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & _).
    split; [exact SC3|]. split; [exact F3|]. split; [exact F1|]. split; [exact F2|]. split; [exact F4|]. split; [exact F5|].
    split; [intros EA2; rewrite CL2'; exact (CLa EA2)| intros EA2; rewrite CL2'; exact (CLb EA2)]. }
  destruct SC as (SC & ECIN & ELIVE & ENEXT & ESB & EPA & CLa & CLb).
  pose proof SC as SC0. destruct SC0 as (_ & _ & _ & _ & _ & ENRES & ENSEC & GCo & M24a & M24b & M24c & M24d).
  set (st' := st_after st2) in *.
  set (X' := xbatch X k24).
  assert (GC24 : get_cls st' K_BATCH_CLASS = (if enq_is_app st then get_cls st K_BATCH_CLASS else cls_set_count (c_count (get_cls st K_BATCH_CLASS) - 1) (get_cls st K_BATCH_CLASS))).
  { unfold get_cls at 1. rewrite EA. rewrite (CLb EA), lookup_insert_eq; reflexivity. }
  assert (GCo' : forall c', c' <> K_BATCH_CLASS -> get_cls st' c' = get_cls st c') by (intros c' NE; rewrite (GCo c' NE); reflexivity).
  assert (NDS : forall c', ndist st' c' = ndist st c').
  { intros c'. unfold ndist. destruct (Z.eq_dec c' K_BATCH_CLASS) as [->|NE]; [rewrite M24b; reflexivity| rewrite (GCo' c' NE); reflexivity]. }
  assert (MC' : forall c', max_count st' c' = max_count st c') by (intros c'; unfold max_count; rewrite ECIN; reflexivity).
  (* [comment removed for export] *)
  assert (WF' : awf L st' X').
  { subst X'. destruct (NEWF EA) as (NK & NB & KK & NIB & JK & FSH & CIN & POS).
    apply (awf_xbatch L st X k24 (c_count (get_cls st K_BATCH_CLASS)) WF eq_refl POS NK).
    + exact ESB. + exact EPA. + exact ECIN. + exact ELIVE. + exact ENEXT.
    + intros c' NE. rewrite (GCo' c' NE). reflexivity.
    + rewrite GC24, EA. reflexivity. }
  (* [comment removed for export] *)
  assert (RT' : arep_rt L m').
  { eapply arep_rt_frame; [exact MUn | exact WM | exact RT |]. unfold rt_hulls, ATP88, ATSD, ATP, GOT_PGSZ, GOT_CFLAGS.
    repeat (apply Forall_cons; [cbn [fst snd]; first [apply Kimg; clear; unfold AIMG_HI; lia | apply Kctx; clear; lia] |]). apply Forall_nil. }
  assert (INST' : ainstance L st' m').
  { eapply ainstance_frame; [exact MUn | exact WM | exact INST | exact ENRES | exact ENSEC | | |]; apply Kimg; clear; unfold AINSTANCE, AIMG_HI; lia. }
  assert (HRO' : arelro m') by (eapply arelro_frame; [exact MUn | exact HRO | apply Kimg; clear; unfold ARELRO_LO, ARELRO_HI, AIMG_HI; lia]).
  assert (HRT2' : arep_rt2 m') by (eapply arep_rt2_frame; [exact MUn | exact WM | exact HRT2 | | |]; apply Kimg; clear; unfold AIMG_HI; lia).
  assert (RT3' : arep_rt3 m') by (eapply arep_rt3_frame; [exact MUn | exact WM | exact RT3 |]; unfold rt3_hulls, GOT_PGSZ; rt3_shr; repeat (apply Forall_cons; [cbn [fst snd]; first [apply Kimg; clear; unfold AIMG_HI; lia | apply Klow; clear; lia]|]); apply Forall_nil).
  (* [comment removed for export] *)
  assert (THR' : athread L st' X' m').
  { unfold athread. split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
    - eapply cells_frame; [exact T0 | exact MUn | exact WM |]. cbn [cells_size csize Nat.add]. apply Kt; clear; lia.
    - eapply cells_frame; [exact T40 | exact MUn | exact WM |]. cbn [cells_size csize Nat.add]. apply Kt; clear; lia.
    - intros c' Hc'. destruct (Z.eq_dec c' K_BATCH_CLASS) as [->|NE].
      + destruct (CACHES K_BATCH_CLASS Hc') as [tail (CR & CH & LCH)]. unfold acache_cells. cbv zeta.
        rewrite GC24, MC', ECIN, EA. subst X'. rewrite xbatch_cache, Z.eqb_refl.
        replace (acache_addr L K_BATCH_CLASS) with (al_t L + 2128) in CR, CH |- * by (unfold acache_addr, K_BATCH_CLASS; clear; lia).
        subst ek. unfold ek_of in EKP. rewrite EA in EKP; cbn [ek_post negb] in EKP |- *.
        * destruct EKP as (CR' & _). destruct (NEWF EA) as (NK & NB & KK & NIB & JK & FSH & CIN & POS).
          cbn [c_count cls_set_count]. exists (Z_to_bv 64 (acompact K_BATCH_CLASS k24) :: tail).
          pose proof (cache24_split L st X k24 (c_count (get_cls st K_BATCH_CLASS)) WF eq_refl POS NK) as [CACHE LRL].
          split; [exact CR'|]. split.
          -- eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u32arr_frame; [| exact MUn | exact WM |].
             ++ rewrite CACHE, map_app in CH. cbn [map] in CH. rewrite <- app_assoc in CH. cbn [app] in CH. exact CH.
             ++ rewrite length_app, length_map. cbn [length].
                replace (length (removelast (xc_cache (x_cls X K_BATCH_CLASS))) + Datatypes.S (length tail))%nat with 16%nat
                  by (rewrite CACHE, length_app in LCH; cbn [length] in LCH; clear -LCH; lia).
                apply Kt; clear; lia.
          -- cbn [length]. rewrite CACHE, length_app in LCH. cbn [length] in LCH. clear -LCH. lia.
      + eapply acache_cells_frame; [exact MUn | exact WM | exact (CACHES c' Hc') | rewrite (GCo' c' NE); reflexivity | exact ECIN | |].
        * subst X'. rewrite xbatch_cache. destruct (Z.eqb_spec c' K_BATCH_CLASS) as [E|_]; [exfalso; exact (NE E)|]. reflexivity.
        * unfold acache_addr. unfold K_NUM_CLASSES, K_BATCH_CLASS in *. apply Kt; clear -Hc' NE; lia.
    - apply (junk_merge m' (al_t L + 2768) 16 16); [| | clear; lia | clear; lia].
      + eapply junk_frame; [exact (proj1 (junk_split m (al_t L + 2768) 16 16 CSTATS ltac:(clear; lia) ltac:(clear; lia))) | exact MUn | exact WM | intros _; apply Kt; clear; lia].
      + apply (junk_merge m' (al_t L + 2768 + 16) 8 8); [| | clear; lia | clear; lia].
        * replace (al_t L + 2768 + 16) with (al_t L + 2784) by (clear; lia).
          assert (STJ' : exists w : word, rw_cells asegs m' (al_t L + 2784) [C8 w]).
          { subst ek. unfold ek_of in EKP. rewrite EA in EKP; cbn [ek_post] in EKP. destruct EKP as (_ & STS' & _). exact STS'. }
          destruct STJ' as [w STS']. pose proof (junk_of_cells m' _ _ STS') as J. cbn in J. exact J.
        * replace (al_t L + 2768 + 16 + 8) with (al_t L + 2792) by (clear; lia).
          eapply junk_frame; [| exact MUn | exact WM | intros _; apply Kt; clear; lia].
          pose proof (junk_split m (al_t L + 2768) 16 16 CSTATS ltac:(clear; lia) ltac:(clear; lia)) as [_ CSb].
          pose proof (junk_split m (al_t L + 2768 + 16) 8 8 CSb ltac:(clear; lia) ltac:(clear; lia)) as [_ CSc].
          replace (al_t L + 2768 + 16 + 8) with (al_t L + 2792) in CSc by (clear; lia). exact CSc.
    - exists sj'. split; [exact STATS' | exact LSJ'].
    - exact UW'.
    - destruct TFS as (fs & TF1 & TF2). exists fs. split; [| exact TF2]. eapply cells_frame; [exact TF1 | exact MUn | exact WM |]. cbn [cells_size csize Nat.add]. apply Kt; clear; lia.
    - eapply wr_at_transport; [exact TSH | exact WM]. }
  (* [comment removed for export] *)
  assert (SEPQ : forall q, In q (q_loc Q ++ q_glob Q) -> AB + S <= abatch_addr L (qb_slot q) \/ abatch_addr L (qb_slot q) + 8192 <= AB).
  { intros q Hq. destruct (bslot_busy L st X Q CP q Hq) as (yq & Hyq & Syq & Cyq & Kyq).
    pose proof (slots_sep_any L st X c k K_BATCH_CLASS (qb_slot q) ALO WF HC (K24) KR (bslot_range L st X Q WF CP q Hq)
                  ltac:(rewrite <- Cyq, <- Kyq; apply (other_key (AHQm DI ASEC AFK Q) L st X m BQuar c k n b1 ctx l1 l2 AR XB); [exact Hyq| rewrite Syq; discriminate])) as D.
    rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
  assert (SEPK : enq_is_app st = false -> AB + S <= abatch_addr L k24 \/ abatch_addr L k24 + 8192 <= AB).
  { intros EA2. destruct (NEWF EA2) as (NK & NB & KK & _).
    pose proof (slots_sep_any L st X c k K_BATCH_CLASS k24 ALO WF HC (K24) KR KK
                  ltac:(destruct (Z.eq_dec c K_BATCH_CLASS) as [->|NE]; [right| left; exact NE]; intros ->;
                        pose proof (busy_of_X_self_g L st X BQuar K_BATCH_CLASS k24 n b1 ctx l1 l2 XB WF) as E'; rewrite NB in E'; discriminate)) as D.
    rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
  assert (SEPL : lst = 0 \/ (AB + S <= lst \/ lst + 8192 <= AB)).
  { destruct LSTF as [Z0|((q & Hq & Eq) & _)]; [left; exact Z0| right; rewrite Eq; apply SEPQ; apply in_or_app; left; exact Hq]. }
  assert (SEPE : eb = 0 \/ (AB + S <= eb \/ eb + 8192 <= AB)).
  { subst eb. destruct EBK as [E|[EA2 E]]; rewrite E; [exact SEPL| right; exact (SEPK EA2)]. }
  assert (SEPG : gl = 0 \/ (AB + S <= gl \/ gl + 8192 <= AB)).
  { destruct GLF as [[_ ->]|(_ & _ & [Z0|((q & Hq & Eq) & _)])]; [exact SEPL| left; exact Z0| right; rewrite Eq; apply SEPQ; apply in_or_app; right; exact Hq]. }
  (* [comment removed for export] *)
  assert (BDIS : forall q1 q2, In q1 (q_loc Q ++ q_glob Q) -> In q2 (q_loc Q ++ q_glob Q) ->
      abatch_addr L (qb_slot q1) = abatch_addr L (qb_slot q2) \/ abatch_addr L (qb_slot q1) + 8192 <= abatch_addr L (qb_slot q2) \/ abatch_addr L (qb_slot q2) + 8192 <= abatch_addr L (qb_slot q1)).
  { intros q1 q2 H1 H2. destruct (Z.eq_dec (qb_slot q1) (qb_slot q2)) as [E|NE]; [left; rewrite E; reflexivity| right].
    pose proof (slots_disjoint L K_BATCH_CLASS (qb_slot q1) (qb_slot q2) ltac:(pose proof (bslot_range L st X Q WF CP q1 H1); lia)
                  ltac:(pose proof (bslot_range L st X Q WF CP q2 H2); lia) NE ltac:(rewrite size_of_class_24; lia)) as D.
    rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
  assert (KDIS : forall q, In q (q_loc Q ++ q_glob Q) -> enq_is_app st = false ->
      abatch_addr L k24 + 8192 <= abatch_addr L (qb_slot q) \/ abatch_addr L (qb_slot q) + 8192 <= abatch_addr L k24).
  { intros q Hq EA2. destruct (NEWF EA2) as (NK & NB & KK & NIB & _).
    assert (NE : k24 <> qb_slot q) by (intros ->; apply NIB; apply in_map; exact Hq).
    pose proof (slots_disjoint L K_BATCH_CLASS k24 (qb_slot q) ltac:(lia) ltac:(pose proof (bslot_range L st X Q WF CP q Hq); lia) NE ltac:(rewrite size_of_class_24; lia)) as D.
    rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
  (* [comment removed for export] *)
  assert (RC : forall c1 c2, c1 < c2 -> aregion L c1 + K_REGION <= aregion L c2) by (intros; apply regions_sep; assumption).
  exact (store_freeR_gen_t1 qmb B L RNG sp m st LB X Q c k n b1 ctx lo k24 l1 l2 stj chunks ALO ARNG AR BL HFK XB N1 pend PEND EA NUMB lst EK CEIL LO m' id sj' eb gl gq WM MI' IDR HDR' FC' SH' QC' EKP DKP STATS' LSJ' UW' FL' IAS' IAM' DEP' NEWF WF RT INST T0 T40 CACHES CSTATS STATS0 UNW TFS TSH CLS AQ HS HD HRO HRT2 AVL RT3 HC KR N0 FIT0 B10 AT0 CTX0 HM16 UB16 ABUB ABHM HLO UBS ABCE HHI N65 NQM ABLO RUP RUP8 S8 S16 SM16 AL16 G1 G2 G3 G4 G5 G6 G7 G8 R8 M8 DT DC DN DSO DF SE GR3 GE G0 GFS SHLO SHHI SHM1 SHM2 RZ1 RZ2 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RES OT OC ON OS kT TBND jT TIMG Ci kC CBND Ni kN NBND Si kS SBND RHI RSP D_t_res D_n_res D_s_res D_c_res D_c_n D_c_s D_c_t SPR EAB EUB ES EHM UB16' UJR LH SHA SHR QK MX QC ABL GCQ ABG FL IAS IAM CP NUM NB1 NB2 NF NC NM LN1 LN2 ND2 BSI CNT EAPP0 SB1 SB2 SB3 ED0 EBK EBB GL GLST BGEO A24 LSTF GDR GLF EBF ELST EEB EGL EGQ MUn EBNZ KF SC ECIN ELIVE ENEXT ESB EPA CLa CLb ENRES ENSEC GCo M24a M24b M24c M24d GC24 GCo' NDS MC' WF' RT' INST' HRO' HRT2' RT3' THR' SEPQ SEPK SEPL SEPE SEPG BDIS KDIS RC).
Qed.

(* mmap-port (store_rec): the laid store_freeR, now store_freeR_gen at (0, qnum): qnum_freeR gives the bound from the
   no-recycle premise, and the quarantine goes back into AREP's hole *)
Theorem store_freeR : store_freeR_stmt DI ASEC AFK CI.
Proof.
  unfold store_freeR_stmt. intros L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st LB X Q c k n b1 ctx lo k24 l1 l2 stj chunks.
  cbv zeta. intros ALO ARNG AR BL HFK XB N1 PEND EA NK0 NB0 KK0 NIB0 JK0 FSH0 CIN0 POS0 NOREC EK DK CEIL LO ms' PM.
  destruct (free_fast_mem DI L _ _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc _ _ _ _ _ _ _ _ _ lo m ms' PM)
    as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & ST' & PMm).
  pose proof PMm as PMm0. destruct PMm0 as (_ & _ & _ & _ & MI' & _).
  pose proof AR as AR0. destruct AR0 as (_ & _ & _ & _ & _ & HQ & _). cbn [ah_quar AHQm] in HQ. destruct HQ as (_ & _ & _ & _ & _ & NUM).
  pose proof (qnum_freeR st (CPrim c n) NUM ltac:(cbn [chunk_size]; clear -N1; lia) NOREC) as (NUM' & _).
  destruct (store_freeR_gen 0 qnum L RNG sp m st LB X Q c k n b1 ctx lo k24 l1 l2 stj chunks
              ALO ARNG AR BL HFK XB N1 PEND EA NK0 NB0 KK0 NIB0 JK0 FSH0 CIN0 POS0 NUM' EK CEIL LO m' PMm) as (APR & AH).
  exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [reflexivity|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact APR|].
  apply (AHEAP_mb_P (AHQ DI ASEC AFK)); [intros L0 st0 X0 m0 HQ0; exact HQ0| exact AH].
Qed.

End S.
End CANSEC1.
