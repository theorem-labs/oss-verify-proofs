(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/F_amerge.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                               (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(* reloc14 5375bf333de0c7517f4ab4435f74b775 *)
(* mmap-port (the reuse walks,          ): W3, QuarantineCache::MergeBatches, against ARecycleS.merge_stmtA with the
   separation premises of note w3-sep (                  accepted; ARecycleS's one revision takes them).
   MergeBatches walks the list: while the current batch and its successor fit in one (counts at most Q_BATCH), it
   copies the successor's chunk pointers behind the current's, unlinks the successor and appends it, emptied, to the
   caller's tmp cache T; else it moves on. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*           r2: (addr! AQ_GCACHE) = aqg_lit's numeral *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg ABase AQConst ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit AKit2 AKitQ ARep ARepQ ARepFrame ARepQP ARepKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARecycleS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(*           r2:      's AQConst.AQ_GCACHE is (instance + 0x378), one literal on 11-15; the walk's steps need its cells
   at ONE numeral, so every former `unfold AQ_GCACHE` closes it by vm_compute (no address written here) *)
Local Ltac aqg_lit := let v := eval vm_compute in AQ_GCACHE in change AQ_GCACHE with v in *.
(*           SPEED: AKit2.carry for a junk fact [CB (Z.to_nat len) bs] with a symbolic len (carry's cbn of Z.of_nat
   would unfold Z.of_nat (Z.to_nat len) into a match lia cannot read): sizes by simpl_sizes, as the stepper does *)
Local Ltac carryJ H MUx WMx :=
  unbox H;
  lazymatch type of MUx with munch ?W ?m0 ?m =>
  lazymatch type of H with
  | rw_cells _ m0 ?A ?cs =>
      apply (rw_cells_transport asegs W m0 m A cs) in H;
      [ | exact MUx | exact WMx | cbn [disjoint_from fst snd]; simpl_sizes;
          (* the batch-disjointness disjunctions, split here only: each lia then sees linear facts *)
          repeat match goal with Hd : _ \/ _ |- _ => destruct Hd end; lia ]
  end end.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** arrays of words                                                                                                *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Lemma u64arr_app : forall m A l1 l2,
  u64arr asegs m A (l1 ++ l2) <-> u64arr asegs m A l1 /\ u64arr asegs m (A + 8 * Z.of_nat (length l1)) l2.
Proof.
  intros m A l1 l2. unfold u64arr. rewrite u64s_app, bytes_at_app, u64s_length, length_app.
  replace (A + Z.of_nat (8 * length l1)) with (A + 8 * Z.of_nat (length l1)) by lia.
  split.
  - intros ((B1 & B2) & (W0 & W1 & W)). split; split; try assumption.
    + split; [lia|]. split; [lia|]. intros i Hi. apply W. lia.
    + split; [destruct B2 as (B20 & _); lia|]. split; [lia|]. intros i Hi.
      replace (A + 8 * Z.of_nat (length l1) + i) with (A + (8 * Z.of_nat (length l1) + i)) by lia. apply W. lia.
  - intros ((B1 & W1) & (B2 & W2)). split; [split; [exact B1| exact B2]|].
    destruct W1 as (P0 & P1 & P). destruct W2 as (Q0 & Q1 & Q). split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_le_dec i (8 * Z.of_nat (length l1))); [apply P; lia|].
    replace (A + i) with (A + 8 * Z.of_nat (length l1) + (i - 8 * Z.of_nat (length l1))) by lia. apply Q. lia.
Qed.

Lemma rw_of_u64arr1 : forall m A w, u64arr asegs m A [w] -> rw_cells asegs m A [C8 w].
Proof.
  intros m A w [HB HW]. split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. cbn [u64s] in HB. rewrite app_nil_r in HB. exact HB.
  - cbn [cells_size csize Nat.add]. cbn [length Z.of_nat] in HW. exact HW.
Qed.

Lemma nth_split_at : forall {X} (l : list X) k d, (k < length l)%nat -> l = firstn k l ++ nth k l d :: skipn (S k) l.
Proof. induction l as [|x l IH]; intros [|k] d H; cbn in *; try lia; [reflexivity|]. f_equal. apply IH. lia. Qed.

Lemma u64arr_nth : forall m A ws k, (k < length ws)%nat -> u64arr asegs m A ws ->
  rw_cells asegs m (A + 8 * Z.of_nat k) [C8 (nth k ws (Z_to_bv 64 0))].
Proof.
  intros m A ws k Hk H. rewrite (nth_split_at ws k (Z_to_bv 64 0) Hk) in H.
  apply u64arr_app in H as [_ H]. change (nth k ws (Z_to_bv 64 0) :: skipn (S k) ws) with ([nth k ws (Z_to_bv 64 0)] ++ skipn (S k) ws) in H.
  apply u64arr_app in H as [H _]. rewrite length_firstn, Nat.min_l in H by lia. apply rw_of_u64arr1. exact H.
Qed.

Lemma zbv_sub : forall x y, Z_to_bv 64 (bv_unsigned (Z_to_bv 64 x) - bv_unsigned (Z_to_bv 64 y)) = Z_to_bv 64 (x - y).
Proof. intros x y. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. symmetry. apply Zminus_mod. Qed.

Lemma zbv_sub0 : forall x, Z_to_bv 64 (bv_unsigned (Z_to_bv 64 x) - 0) = Z_to_bv 64 (x - 0).
Proof. intros x. rewrite !Z.sub_0_r. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. apply Zmod_mod. Qed.

Lemma zbv_add : forall x y, Z_to_bv 64 (bv_unsigned (Z_to_bv 64 x) + y) = Z_to_bv 64 (x + y).
Proof. intros x y. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. rewrite Zplus_mod_idemp_l. reflexivity. Qed.

Lemma firstn_S_nthw : forall (l : list word) k, (k < length l)%nat -> firstn (S k) l = firstn k l ++ [nth k l (Z_to_bv 64 0)].
Proof. induction l as [|x l IH]; intros [|k] H; cbn in *; try lia; [reflexivity|]. rewrite IH by lia. reflexivity. Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** the copy loop: the successor's chunk pointers behind the current's ([a1115] .. [a1115])                        *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Section CANSEC1. Context {rc : runConstT}.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** the model, one round at a time                                                                                 *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Definition app3 (d r : list (abatch * qbatchc) * list (abatch * qbatchc) * Z)
    : list (abatch * qbatchc) * list (abatch * qbatchc) * Z :=
  let '(a, b, c) := d in let '(x, y, z) := r in (a ++ x, b ++ y, c + z).

(** the merged batch and the emptied successor, as merge_bq builds them *)
Definition mrg (cur nx : abatch * qbatchc) : abatch * qbatchc :=
  (mkABatch (b_count (fst cur) + b_count (fst nx)) (b_size (fst cur) + (b_size (fst nx) - Q_BATCH_BYTES))
            (b_chunks (fst nx) ++ b_chunks (fst cur)),
   mkQB (qb_slot (snd cur)) (qb_ks (snd nx) ++ qb_ks (snd cur))).
Definition emp (nx : abatch * qbatchc) : abatch * qbatchc := (mkABatch 0 Q_BATCH_BYTES [], mkQB (qb_slot (snd nx)) []).

Lemma app3_merge : forall done xl e cur nx rest, b_count (fst cur) + b_count (fst nx) <= Q_BATCH ->
  app3 (done, xl, e) (ARecycleS.merge_bq cur (nx :: rest))
  = app3 (done, xl ++ [emp nx], e + Q_BATCH_BYTES) (ARecycleS.merge_bq (mrg cur nx) rest).
Proof.
  intros done xl e cur nx rest H. cbn [ARecycleS.merge_bq]. rewrite (proj2 (Z.leb_le _ _) H). fold (mrg cur nx).
  destruct (ARecycleS.merge_bq (mrg cur nx) rest) as [[l ex] eb]. cbn. rewrite <- app_assoc. f_equal. lia.
Qed.

Lemma app3_adv : forall done xl e cur nx rest, Q_BATCH < b_count (fst cur) + b_count (fst nx) ->
  app3 (done, xl, e) (ARecycleS.merge_bq cur (nx :: rest)) = app3 (done ++ [cur], xl, e) (ARecycleS.merge_bq nx rest).
Proof.
  intros done xl e cur nx rest H. cbn [ARecycleS.merge_bq]. rewrite (proj2 (Z.leb_gt _ _) H).
  destruct (ARecycleS.merge_bq nx rest) as [[l ex] eb]. cbn. rewrite <- app_assoc. reflexivity.
Qed.

Lemma app3_end : forall done xl e cur, app3 (done, xl, e) (ARecycleS.merge_bq cur []) = (done ++ [cur], xl, e).
Proof. intros. cbn. rewrite app_nil_r, Z.add_0_r. reflexivity. Qed.

Lemma qhdrs_app_swap : forall L chs1 ks1 chs2 ks2, length ks1 = length chs1 ->
  qhdrs L (chs1 ++ chs2) (ks1 ++ ks2) = qhdrs L chs2 ks2 ++ qhdrs L chs1 ks1.
Proof.
  intros L. induction chs1 as [|c chs1 IH]; intros [|k ks1] chs2 ks2 H; cbn in H; try lia.
  - cbn [app qhdrs]. rewrite app_nil_r. reflexivity.
  - cbn [app qhdrs]. rewrite IH by lia. rewrite app_assoc. reflexivity.
Qed.

Lemma junk_of_u64arr : forall m A ws, u64arr asegs m A ws -> junk_at m A (8 * Z.of_nat (length ws)).
Proof.
  intros m A ws [HB HW]. exists (u64s ws). split; [split|].
  - cbn. split; [rewrite u64s_length; lia| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact HB.
  - cbn [cells_size csize]. replace (Z.of_nat (Z.to_nat (8 * Z.of_nat (length ws)) + 0)) with (8 * Z.of_nat (length ws)) by lia.
    exact HW.
Qed.

Lemma qlast_cons2 : forall L q q' qs, qlast L (q :: q' :: qs) = qlast L (q' :: qs).
Proof. intros. change (q :: q' :: qs) with ([q] ++ q' :: qs). apply qlast_app. discriminate. Qed.

Section Copy.
  Variables (RNG : footprint) (F : bvmap 5 word) (fc : bv 32).

  (** the copy loop from its j-th round: the destination gets the source's words, nothing else changes *)
  Lemma copy_loop : forall (Q : machine_state -> Prop) (d : nat) (Sa Da n j : Z) (ws pre : list word) (mj : amem)
      (ra sp gp tp t0 t1 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 : word),
    d = Z.to_nat (n - j) -> 0 <= j < n -> Z.of_nat (length ws) = n -> pre = firstn (Z.to_nat j) ws ->
    0 <= Sa -> Sa + 8 * n < 2^64 -> 0 <= Da -> Da + 8 * n < 2^64 -> (Sa + 8 * n <= Da \/ Da + 8 * n <= Sa) ->
    u64arr asegs mj Sa ws -> u64arr asegs mj Da pre -> junk_at mj (Da + 8 * j) (8 * (n - j)) ->
    mem_inv asegs mj -> rng RNG Sa (8 * n) -> rng RNG Da (8 * n) ->
    (forall m' (t5' : word), u64arr asegs m' Sa ws -> u64arr asegs m' Da ws -> munch [(Da, Da + 8 * n)] mj m' ->
       wmono asegs mj m' -> mem_inv asegs m' ->
       evtF asegs RNG Q
         (MS (mkR ra sp gp tp t0 t1 (Z_to_bv 64 (Sa + 8 * n)) s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                  s10 s11 (Z_to_bv 64 (Da + 8 * n)) (Z_to_bv 64 (Sa + 8 * n)) t5' t6)
             F (Z_to_bv 64 (AddrAU.f__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE12MergeBatchesEPS3_ + 0x84)) fc None m' (seg_rom asegs))) ->
    evtF asegs RNG Q
      (MS (mkR ra sp gp tp t0 t1 (Z_to_bv 64 (Sa + 8 * j)) s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               (Z_to_bv 64 (Da + 8 * j)) (Z_to_bv 64 (Sa + 8 * n)) t5 t6)
          F (Z_to_bv 64 (AddrAU.f__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE12MergeBatchesEPS3_ + 0x70)) fc None mj (seg_rom asegs)).
  Proof.
    intros Q d. induction d as [|d IH]; intros until t6; intros HD HJ HN HP S0 S1 D0 D1 SD US UD JD MI RS RD K; [lia|].
    pose proof (u64arr_nth mj Sa ws (Z.to_nat j) ltac:(lia) US) as SRC. rewrite Z2Nat.id in SRC by lia.
    assert (LP : Z.of_nat (length pre) = j) by (subst pre; rewrite length_firstn; lia).
    replace (8 * (n - j)) with (8 + 8 * (n - j - 1)) in JD by lia.
    apply junk_split in JD as [J1 J2]; [|lia|lia]. apply c8_of_junk in J1 as [w0 J1]. destruct J2 as [jb J2].
    pose proof (munch_refl [(Da, Da + 8 * n)] mj) as MU. pose proof (wmono_refl asegs mj) as WM.
    set (w := nth (Z.to_nat j) ws (Z_to_bv 64 0)) in SRC.
    assert (EW : pre ++ [w] = firstn (Z.to_nat (j + 1)) ws).
    { subst pre w. replace (Z.to_nat (j + 1)) with (Datatypes.S (Z.to_nat j)) by lia. symmetry. apply firstn_S_nthw. lia. }
    remember (Sa + 8 * j) as sj eqn:Esj. remember (Da + 8 * j) as dj eqn:Edj.
    do 5 step.
    assert (UD' : u64arr asegs m Da (pre ++ [w])) by (apply u64arr_snoc; [exact UD| rewrite LP, <- Edj; exact J1]).
    if_cases K0; zify_cond K0.
    - replace (sj + 8) with (Sa + 8 * (j + 1)) by lia. replace (dj + 8) with (Da + 8 * (j + 1)) by lia.
      eapply (IH Sa Da n (j + 1) ws (pre ++ [w]) m); [lia|lia|exact HN|exact EW|lia|lia|lia|lia|exact SD|exact US|exact UD'| |exact MI|exact RS|exact RD|].
      + exists jb. replace (Da + 8 * (j + 1)) with (dj + 8) by lia. replace (8 * (n - (j + 1))) with (8 * (n - j - 1)) by lia. exact J2.
      + intros m' t5' US' UD'' MU' WM' MI'. apply K; try assumption; [eapply munch_trans; eassumption| eapply wmono_trans; eassumption].
    - assert (JN : j + 1 = n) by lia.
      replace (sj + 8) with (Sa + 8 * n) by lia. replace (dj + 8) with (Da + 8 * n) by lia.
      apply K; [exact US| |exact MU|exact WM|exact MI].
      rewrite EW, JN, <- HN, Nat2Z.id, firstn_all in UD'. exact UD'.
  Qed.
End Copy.

Section Merge.
  Variables (L : alayout) (RNG : footprint) (bs : list abatch) (qs : list qbatchc) (bytes T lo : Z) (m : amem)
            (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32).
  Hypothesis ATL : ATOP <= lo.
  Hypothesis RQ : Forall (fun q => AIMG_HI <= abatch_addr L (qb_slot q) /\ abatch_addr L (qb_slot q) + Q_BATCH_BYTES <= ATOP) qs.
  Hypothesis BB : batches_bytes bs < 2^63.
  Hypothesis AQ : aqcache L m AQ_GCACHE bs qs bytes.
  Hypothesis BS : Forall (fun b => Q_BATCH_BYTES <= b_size b) bs.
  Hypothesis ND : List.NoDup (map qb_slot qs).
  Hypothesis SL0 : Forall (fun q => 0 <= qb_slot q) qs.
  Hypothesis TC : rw_cells asegs m T [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)].
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis LO : lo <= bv_unsigned sp - ARecycleS.MERGE_STK.
  (* T, the caller's tmp cache, lies in the caller's frame, at or above MergeBatches' sp (replaces merge_stmtA's three
     disjunctive T premises: every separation of T follows, without a case split) *)
  Hypothesis TS : bv_unsigned sp <= T.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RG : rng RNG AQ_GCACHE 32.
  Hypothesis RT : rng RNG T 32.
  Hypothesis RB : Forall (fun q => rng RNG (abatch_addr L (qb_slot q)) Q_BATCH_BYTES) qs.

  Notation POST := (ARecycleS.merge_post L T bs qs bytes ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m).

  Notation AE e := (abatch_addr L (qb_slot (snd e))).
  Definition cslot (e : abatch * qbatchc) : Z := qb_slot (snd e).
  Definition SF (k : Z) : Prop :=
    AIMG_HI <= abatch_addr L k /\ abatch_addr L k + Q_BATCH_BYTES <= ATOP
    /\ rng RNG (abatch_addr L k) Q_BATCH_BYTES /\ In k (map qb_slot qs).
  Definition hide (P : Prop) : Prop := P.
  Definition W0 : list (Z * Z) :=
    (bv_unsigned sp - 16, bv_unsigned sp) :: (AQ_GCACHE, AQ_GCACHE + 32) :: (T, T + 32)
    :: map (fun q => (abatch_addr L (qb_slot q), abatch_addr L (qb_slot q) + Q_BATCH_BYTES)) qs.
  Definition RES : list (abatch * qbatchc) * list (abatch * qbatchc) * Z :=
    match combine bs qs with [] => ([], [], 0) | c :: rest => ARecycleS.merge_bq c rest end.

  (** a batch apart from a footprint all below AIMG_HI or at or above ATOP *)
  Lemma SF_apart : forall k (W : list (Z * Z)), SF k -> Forall (fun iv => snd iv <= AIMG_HI \/ ATOP <= fst iv) W ->
    disjoint_from W (abatch_addr L k) Q_BATCH_BYTES.
  Proof.
    intros k W (S1 & S2 & _) HW. apply disjoint_from_Forall. eapply Forall_impl; [|exact HW].
    intros [lo' hi'] H. cbn [fst snd] in *. lia.
  Qed.

  Lemma abatches_to_frame_SF : forall W m1 m2 l nxt, munch W m1 m2 -> wmono asegs m1 m2 ->
    Forall (fun iv => snd iv <= AIMG_HI \/ ATOP <= fst iv) W -> Forall (fun e => SF (cslot e)) l ->
    abatches_to L m1 (map fst l) (map snd l) nxt -> abatches_to L m2 (map fst l) (map snd l) nxt.
  Proof.
    intros W m1 m2 l nxt MU WM HW HS H. eapply abatches_to_frame; [exact MU| exact WM| exact H|].
    intros q Hq. apply in_map_iff in Hq as (e & <- & He). rewrite Forall_forall in HS.
    apply SF_apart; [exact (HS e He)| exact HW].
  Qed.

  Lemma merge_exit : forall done cur xl exb m1 j8 (t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    combine bs qs <> [] -> RES = (done ++ [cur], xl, exb) ->
    rw_cells asegs m1 AQ_GCACHE [C8 (Z_to_bv 64 (Z.of_nat (length done) + 1)); C8 (Z_to_bv 64 (qfirst L qs));
                                 C8 (Z_to_bv 64 (AE cur)); C8 (Z_to_bv 64 bytes)] ->
    qfirst L qs = qfirst L (map snd (done ++ [cur])) ->
    abatches_to L m1 (map fst done) (map snd done) (AE cur) -> abatch_cells L m1 (fst cur) (snd cur) 0 ->
    rw_cells asegs m1 T [C8 (Z_to_bv 64 (Z.of_nat (length xl))); C8 (Z_to_bv 64 (qfirst L (map snd xl)));
                         C8 (Z_to_bv 64 (qlast L (map snd xl))); C8 (Z_to_bv 64 exb)] ->
    abatches_to L m1 (map fst xl) (map snd xl) 0 ->
    Forall (fun e => SF (cslot e)) (done ++ cur :: xl) ->
    rw_cells asegs m1 (bv_unsigned sp + -16) [CB 8 j8; C8 ra] -> stk asegs m1 lo (bv_unsigned sp + -16) ->
    hide (munch W0 m m1) -> wmono asegs m m1 -> mem_inv asegs m1 ->
    evtF asegs RNG POST
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 AQ_GCACHE) (Z_to_bv 64 T)
               (Z_to_bv 64 exb) a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
          F (Z_to_bv 64 (AddrAU.f__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE12MergeBatchesEPS3_ + 0x11c)) fc None m1 (seg_rom asegs)).
  Proof.
    intros until t6'. intros NE HR HC HF HD HCU HT HX HS FR ST1 MU WM MI1. unfold hide, W0 in MU.
    unfold ARecycleS.MERGE_STK in *. pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI.
    assert (HSc : SF (cslot cur)) by (rewrite Forall_forall in HS; apply HS; apply in_or_app; right; left; reflexivity).
    pose proof HSc as (SC1 & SC2 & _).
    pose proof (munch_refl [(AQ_GCACHE, AQ_GCACHE + 32)] m1) as MUH. pose proof (wmono_refl asegs m1) as WMH.
    assert (HW : Forall (fun iv => snd iv <= AIMG_HI \/ ATOP <= fst iv) [(AQ_GCACHE, AQ_GCACHE + 32)])
      by (repeat constructor; aqg_lit; unfold AIMG_HI; cbn; lia).
    assert (HSd : Forall (fun e => SF (cslot e)) (done ++ [cur])).
    { apply Forall_app in HS as [H1 H2]. inversion H2. apply Forall_app. split; [exact H1| constructor; [assumption| constructor]]. }
    assert (HSx : Forall (fun e => SF (cslot e)) xl) by (apply Forall_app in HS as [_ H2]; inversion H2; assumption).
    assert (HL : abatches_to L m1 (map fst (done ++ [cur])) (map snd (done ++ [cur])) 0).
    { rewrite !map_app. apply abatches_to_app; [rewrite !length_map; reflexivity|]. cbn [map qaddrs hd abatches_to].
      split; [exact HD| split; [exact HCU| exact I]]. }
    clear HD HCU.
    aqg_lit; unfold AIMG_HI, Q_BATCH_BYTES in *.
    word_range sp SPR.
    do 6 step.
    release_frame FR ST1 (bv_unsigned sp).
    apply (abatches_to_frame_SF _ _ _ _ _ MUH WMH HW HSd) in HL.
    apply (abatches_to_frame_SF _ _ _ _ _ MUH WMH HW HSx) in HX.
    finish.
    - unfold RES in HR. destruct (combine bs qs) as [|c rest] eqn:EC; [congruence| exact HR].
    - split; [|exact HL]. rewrite zbv_sub in HC. rewrite length_map, length_app, Nat2Z.inj_add, <- HF, map_app.
      change (map snd [cur]) with [snd cur]. rewrite qlast_app1. exact HC.
    - split; [rewrite length_map; exact HT| exact HX].
  Qed.

  Lemma abatch_apart : forall k1 k2, k1 <> k2 ->
    abatch_addr L k1 + Q_BATCH_BYTES <= abatch_addr L k2 \/ abatch_addr L k2 + Q_BATCH_BYTES <= abatch_addr L k1.
  Proof. intros k1 k2 H. unfold abatch_addr, aslot_addr. rewrite size_of_class_24. unfold Q_BATCH_BYTES. lia. Qed.

  (** the merged batch's cells, from the ones the walk leaves *)
  Lemma mrg_cells : forall m3 (cur nx : abatch * qbatchc) nxt ja,
    rw_cells asegs m3 (AE cur) [C8 (Z_to_bv 64 nxt); C8 (Z_to_bv 64 (b_size (fst cur) + b_size (fst nx) + -8192));
                                C8 (Z_to_bv 64 (b_count (fst nx) + b_count (fst cur)))] ->
    u64arr asegs m3 (AE cur + 24) (map (Z_to_bv 64) (qhdrs L (b_chunks (fst cur)) (qb_ks (snd cur)))
                                  ++ map (Z_to_bv 64) (qhdrs L (b_chunks (fst nx)) (qb_ks (snd nx)))) ->
    rw_cells asegs m3 (AE cur + 24 + 8 * (b_count (fst cur) + b_count (fst nx)))
      [CB (Z.to_nat (8192 - 24 - 8 * (b_count (fst cur) + b_count (fst nx)))) ja] ->
    b_count (fst cur) = Z.of_nat (length (b_chunks (fst cur))) -> length (qb_ks (snd cur)) = length (b_chunks (fst cur)) ->
    b_count (fst nx) = Z.of_nat (length (b_chunks (fst nx))) -> length (qb_ks (snd nx)) = length (b_chunks (fst nx)) ->
    b_count (fst cur) + b_count (fst nx) <= Q_BATCH ->
    abatch_cells L m3 (fst (mrg cur nx)) (snd (mrg cur nx)) nxt.
  Proof.
    intros m3 cur nx nxt ja H1 H2 H3 D1 E1 D2 E2 HQ. unfold abatch_cells, mrg. cbn [fst snd b_count b_size b_chunks qb_slot qb_ks].
    split; [|split; [|split; [|split; [|split]]]].
    - replace (b_size (fst cur) + (b_size (fst nx) - Q_BATCH_BYTES)) with (b_size (fst cur) + b_size (fst nx) + -8192)
        by (unfold Q_BATCH_BYTES; lia).
      replace (b_count (fst cur) + b_count (fst nx)) with (b_count (fst nx) + b_count (fst cur)) by lia. exact H1.
    - rewrite qhdrs_app_swap by exact E2. rewrite map_app. exact H2.
    - exists ja. unfold Q_BATCH_BYTES. exact H3.
    - rewrite length_app. lia.
    - rewrite !length_app. lia.
    - unfold Q_BATCH in *. lia.
  Qed.

  (** the emptied successor's cells *)
  Lemma emp_cells : forall m3 (nx : abatch * qbatchc) nxt (hn' : list word) jn',
    rw_cells asegs m3 (AE nx) [C8 (Z_to_bv 64 nxt); C8 (Z_to_bv 64 8192); C8 (Z_to_bv 64 0)] ->
    u64arr asegs m3 (AE nx + 24) hn' -> Z.of_nat (length hn') = b_count (fst nx) -> 0 <= b_count (fst nx) <= Q_BATCH ->
    rw_cells asegs m3 (AE nx + 24 + 8 * b_count (fst nx)) [CB (Z.to_nat (8192 - 24 - 8 * b_count (fst nx))) jn'] ->
    abatch_cells L m3 (fst (emp nx)) (snd (emp nx)) nxt.
  Proof.
    intros m3 nx nxt hn' jn' H1 H2 HL HQ H3. pose proof (u64arr_bound asegs m3 _ _ H2) as UB.
    unfold abatch_cells, emp. cbn [fst snd b_count b_size b_chunks qb_slot qb_ks qhdrs map length].
    split; [exact H1|]. split; [apply u64arr_nil; lia|]. split; [|split; [reflexivity| split; [reflexivity| unfold Q_BATCH; lia]]].
    unfold Q_BATCH_BYTES, Q_BATCH in *. apply junk_of_u64arr in H2. rewrite HL in H2.
    replace (AE nx + 24 + 8 * 0) with (AE nx + 24) by lia. replace (8192 - 24 - 8 * 0) with (8 * b_count (fst nx) + (8192 - 24 - 8 * b_count (fst nx))) by lia.
    apply junk_merge; [exact H2| exists jn'; exact H3| lia| lia].
  Qed.

  Lemma frame_list : forall W m1 m2 (l : list (abatch * qbatchc)) nxt, munch W m1 m2 -> wmono asegs m1 m2 ->
    (forall e, In e l -> disjoint_from W (AE e) Q_BATCH_BYTES) ->
    abatches_to L m1 (map fst l) (map snd l) nxt -> abatches_to L m2 (map fst l) (map snd l) nxt.
  Proof.
    intros W m1 m2 l nxt MU WM D H. eapply abatches_to_frame; [exact MU| exact WM| exact H|].
    intros q Hq. apply in_map_iff in Hq as (e & <- & He). exact (D e He).
  Qed.

  (** a batch apart from the iteration's write set (the current and next batches, optionally one more, the two
      cache headers) *)
  Lemma apart_Wit : forall k ks, SF k -> ~ In k ks ->
    disjoint_from (map (fun k' => (abatch_addr L k', abatch_addr L k' + 8192)) ks ++ [(AQ_GCACHE, AQ_GCACHE + 32); (T, T + 32)])
      (abatch_addr L k) Q_BATCH_BYTES.
  Proof.
    intros k ks HS HN. pose proof HS as (S1 & S2 & _). pose proof ATOP_lo.
    aqg_lit; unfold ARecycleS.MERGE_STK, AIMG_HI, Q_BATCH_BYTES in *.
    induction ks as [|k' ks IH]; cbn [map app disjoint_from].
    - split; [lia|]. split; [lia| exact I].
    - split; [| apply IH; intros Hi; apply HN; right; exact Hi].
      destruct (abatch_apart k k') as [D|D]; [intros E; apply HN; left; symmetry; exact E| |]; unfold Q_BATCH_BYTES in D; lia.
  Qed.

  Lemma nodup_split_ne : forall (l1 l2 : list Z) x y, List.NoDup (l1 ++ l2) -> In x l1 -> In y l2 -> x <> y.
  Proof. intros l1 l2 x y H H1 H2 E. subst y. exact (NoDup_app_disjoint l1 l2 x H H1 H2). Qed.

  Lemma nd_notin1 : forall (l1 l2 ks : list (abatch * qbatchc)) e, List.NoDup (map cslot (l1 ++ l2)) -> In e l1 ->
    incl ks l2 -> ~ In (cslot e) (map cslot ks).
  Proof.
    intros l1 l2 ks e H He Hk Hi. apply in_map_iff in Hi as (x & Ex & Hx). rewrite map_app in H.
    apply (NoDup_app_disjoint _ _ (cslot e) H); [apply in_map; exact He| rewrite <- Ex; apply in_map; apply Hk; exact Hx].
  Qed.

  Lemma nd_notin2 : forall (l1 l2 ks : list (abatch * qbatchc)) e, List.NoDup (map cslot (l1 ++ l2)) -> In e l2 ->
    incl ks l1 -> ~ In (cslot e) (map cslot ks).
  Proof.
    intros l1 l2 ks e H He Hk Hi. apply in_map_iff in Hi as (x & Ex & Hx). rewrite map_app in H.
    apply (NoDup_app_disjoint _ _ (cslot e) H); [rewrite <- Ex; apply in_map; apply Hk; exact Hx| apply in_map; exact He].
  Qed.

  Lemma abatch_addr_inj : forall k1 k2, abatch_addr L k1 = abatch_addr L k2 -> k1 = k2.
  Proof. intros k1 k2 H. unfold abatch_addr, aslot_addr in H. rewrite size_of_class_24 in H. lia. Qed.

  Lemma qlast_in : forall (l : list (abatch * qbatchc)), l <> [] -> exists e, In e l /\ qlast L (map snd l) = AE e.
  Proof.
    induction l as [|x l IH]; intros NE; [congruence|]. destruct l as [|y l].
    - exists x. split; [left; reflexivity| reflexivity].
    - destruct IH as (e & He & Ee); [discriminate|]. exists e. split; [right; exact He|].
      cbn [map] in Ee |- *. rewrite qlast_cons2. exact Ee.
  Qed.

  (** the next state's slot list is the old one with the successor moved to the end *)
  Lemma perm_move : forall (d l x : list (abatch * qbatchc)) c c' n n', cslot c' = cslot c -> cslot n' = cslot n ->
    Permutation.Permutation (map cslot (d ++ c :: n :: l ++ x)) (map cslot (d ++ c' :: l ++ x ++ [n'])).
  Proof.
    intros d l x c c' n n' E1 E2. rewrite !map_app. cbn [map]. rewrite !map_app. cbn [map]. rewrite E1, E2.
    apply Permutation.Permutation_app_head. apply Permutation.perm_skip. rewrite app_assoc.
    apply Permutation.Permutation_cons_append.
  Qed.

  Lemma outside_In_m : forall (W : list ivl) x lo' hi', outside W x -> In (lo', hi') W -> ~ (lo' <= x < hi').
  Proof.
    induction W as [|[a b] W IH]; cbn; intros x lo' hi' H HI; [tauto|].
    destruct HI as [E|HI]; [injection E; intros; subst; tauto| apply (IH x); tauto].
  Qed.

  (** the iteration's write set lies inside the post's footprint *)
  Lemma Wit_sub_W0 : forall ks, Forall (fun k => In k (map qb_slot qs)) ks ->
    sub_fp (map (fun k' => (abatch_addr L k', abatch_addr L k' + 8192)) ks ++ [(AQ_GCACHE, AQ_GCACHE + 32); (T, T + 32)]) W0.
  Proof.
    intros ks HK x HO. induction HK as [|k ks Hk HK IH]; cbn [map app outside].
    - unfold W0 in HO. cbn [outside] in HO. destruct HO as (_ & H2 & H3 & _). split; [exact H2| split; [exact H3| exact I]].
    - split; [| exact IH]. apply in_map_iff in Hk as (q & <- & Hq).
      apply (outside_In_m W0 x (abatch_addr L (qb_slot q)) (abatch_addr L (qb_slot q) + Q_BATCH_BYTES) HO).
      unfold W0. right. right. right. apply in_map_iff. exists q. split; [reflexivity| exact Hq].
  Qed.

  (** the loop head [a1115]: [done] behind the current batch [cur], its successor [nx] and [rest] ahead, the extracted
      batches [xl] in T; the model's result is done / xl / exb followed by merge_bq's from here *)
  Definition LOOP_AT (k : nat) : Prop :=
    forall (done : list (abatch * qbatchc)) (cur nx : abatch * qbatchc) (rest xl : list (abatch * qbatchc)) (exb : Z)
      (m1 : amem) (j8 : list byte) (t1' t2' a3' t3' t4' t5' t6' : word),
    length rest = k -> combine bs qs <> [] ->
    RES = app3 (done, xl, exb) (ARecycleS.merge_bq cur (nx :: rest)) ->
    rw_cells asegs m1 AQ_GCACHE [C8 (Z_to_bv 64 (Z.of_nat (length done + length rest) + 2)); C8 (Z_to_bv 64 (qfirst L qs));
                                 C8 (Z_to_bv 64 (qlast L (map snd (nx :: rest)))); C8 (Z_to_bv 64 bytes)] ->
    qfirst L qs = qfirst L (map snd (done ++ [cur])) ->
    abatches_to L m1 (map fst done) (map snd done) (AE cur) ->
    abatch_cells L m1 (fst cur) (snd cur) (AE nx) ->
    abatches_to L m1 (map fst (nx :: rest)) (map snd (nx :: rest)) 0 ->
    rw_cells asegs m1 T [C8 (Z_to_bv 64 (Z.of_nat (length xl))); C8 (Z_to_bv 64 (qfirst L (map snd xl)));
                         C8 (Z_to_bv 64 (qlast L (map snd xl))); C8 (Z_to_bv 64 exb)] ->
    abatches_to L m1 (map fst xl) (map snd xl) 0 ->
    List.NoDup (map cslot (done ++ cur :: nx :: rest ++ xl)) ->
    Forall (fun e => SF (cslot e)) (done ++ cur :: nx :: rest ++ xl) ->
    Forall (fun e => Q_BATCH_BYTES <= b_size (fst e)) (cur :: nx :: rest) ->
    batches_bytes (map fst (cur :: nx :: rest)) <= batches_bytes bs ->
    Z.of_nat (length done + length rest + length xl) + 2 <= Z.of_nat (length bs) ->
    rw_cells asegs m1 (bv_unsigned sp + -16) [CB 8 j8; C8 ra] -> stk asegs m1 lo (bv_unsigned sp + -16) ->
    hide (munch W0 m m1) -> wmono asegs m m1 -> mem_inv asegs m1 ->
    evtF asegs RNG POST
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp (Z_to_bv 64 (AE nx)) t1' t2' s0 s1 (Z_to_bv 64 AQ_GCACHE)
               (Z_to_bv 64 T) (Z_to_bv 64 exb) a3' (Z_to_bv 64 (AE cur)) (Z_to_bv 64 1021) (Z_to_bv 64 (-8192))
               (Z_to_bv 64 8192) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
          F (Z_to_bv 64 (AddrAU.f__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE12MergeBatchesEPS3_ + 0x38)) fc None m1 (seg_rom asegs)).

  Lemma merge_iter : forall k, (forall k', (k' < k)%nat -> LOOP_AT k') -> LOOP_AT k.
  Proof.
    intros k IHk done cur nx rest xl exb m1 j8 t1' t2' a3' t3' t4' t5' t6'
      Hk NE HR HC HF HD HCU HN HT HX ND1 SF1 BSZ BSUM HLEN FR ST1 MU0 WM0 MI1.
    unfold ARecycleS.MERGE_STK in *. pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI.
    assert (SFc : SF (cslot cur)) by (rewrite Forall_forall in SF1; apply SF1; apply in_or_app; right; left; reflexivity).
    assert (SFn : SF (cslot nx)) by (rewrite Forall_forall in SF1; apply SF1; apply in_or_app; right; right; left; reflexivity).
    pose proof SFc as (SC1 & SC2 & SC4 & SC5). pose proof SFn as (SN1 & SN2 & SN4 & SN5).
    assert (BSZc : Q_BATCH_BYTES <= b_size (fst cur)) by (inversion BSZ; assumption).
    assert (BSZn : Q_BATCH_BYTES <= b_size (fst nx)) by (inversion BSZ as [|? ? _ BSZ']; inversion BSZ'; assumption).
    pose proof HCU as (CUa & CUb & CUc & CUd & CUe & CUf).
    pose proof HN as HN0. cbn [map abatches_to] in HN0. destruct HN0 as (HNX & HRS).
    pose proof HNX as (NXa & NXb & NXc & NXd & NXe & NXf).
    unfold cslot in *.
    remember (abatch_addr L (qb_slot (snd cur))) as C eqn:EC. remember (abatch_addr L (qb_slot (snd nx))) as N eqn:EN.
    aqg_lit; unfold AIMG_HI, Q_BATCH_BYTES, Q_BATCH in *.
    do 3 step.
    step. if_cases K1; zify_cond K1.
    - (* ADVANCE: the two do not fit in one *)
      do 2 step.
      destruct rest as [|r rest'].
      + cbn [qaddrs map hd] in NXa |- *. step. if_cases K2; zify_cond K2; [|exfalso; lia].
        subst C N. eapply (merge_exit (done ++ [cur]) nx xl exb m1 j8).
        * exact NE.
        * rewrite HR, app3_adv by (unfold Q_BATCH; lia). apply app3_end.
        * cbn [map qlast qaddrs last] in HC. rewrite length_app. cbn [length].
          replace (Z.of_nat (length done + 1) + 1) with (Z.of_nat (length done + 0) + 2) by lia. exact HC.
        * rewrite map_app, qfirst_app; [exact HF| rewrite map_app; destruct done; discriminate].
        * rewrite !map_app. apply abatches_to_app; [rewrite !length_map; reflexivity|]. cbn [map qaddrs hd abatches_to].
          split; [exact HD| split; [exact HCU| exact I]].
        * exact HNX.
        * exact HT.
        * exact HX.
        * rewrite <- app_assoc. exact SF1.
        * exact FR.
        * exact ST1.
        * exact MU0.
        * exact WM0.
        * exact MI1.
      + cbn [qaddrs map hd] in NXa |- *. step. if_cases K2; zify_cond K2.
        { exfalso. assert (SFr : SF (qb_slot (snd r))).
          { rewrite Forall_forall in SF1. apply (SF1 r). apply in_or_app. right. right. right. left. reflexivity. }
          destruct SFr as (SR1 & SR2 & _). unfold AIMG_HI, Q_BATCH_BYTES in SR1, SR2.
          rewrite Z.mod_small in K2 by lia. lia. }
        subst C N.
        apply (IHk (length rest') ltac:(cbn [length] in Hk; lia) (done ++ [cur]) nx r rest' xl exb m1 j8).
        * reflexivity.
        * exact NE.
        * rewrite HR, app3_adv by (unfold Q_BATCH; lia). reflexivity.
        * rewrite length_app. cbn [length map] in HC |- *. rewrite qlast_cons2 in HC.
          replace (Z.of_nat (length done + 1 + length rest') + 2) with (Z.of_nat (length done + S (length rest')) + 2) by lia.
          exact HC.
        * rewrite map_app, qfirst_app; [exact HF| rewrite map_app; destruct done; discriminate].
        * rewrite !map_app. apply abatches_to_app; [rewrite !length_map; reflexivity|]. cbn [map qaddrs hd abatches_to].
          split; [exact HD| split; [exact HCU| exact I]].
        * exact HNX.
        * exact HRS.
        * exact HT.
        * exact HX.
        * rewrite <- app_assoc. exact ND1.
        * rewrite <- app_assoc. exact SF1.
        * inversion BSZ. assumption.
        * cbn [map] in BSUM |- *. rewrite batches_bytes_cons in BSUM. unfold Q_BATCH_BYTES in BSZc. lia.
        * rewrite length_app. cbn [length] in HLEN |- *. lia.
        * exact FR.
        * exact ST1.
        * exact MU0.
        * exact WM0.
        * exact MI1.
    - (* MERGE *)
      assert (SCB : 8192 <= b_size (fst cur) < 2^63).
      { split; [exact BSZc|]. cbn [map] in BSUM. rewrite !batches_bytes_cons in BSUM.
        assert (BR : Forall (fun b => Q_BATCH_BYTES <= b_size b) (map fst rest)).
        { inversion BSZ as [|? ? _ B1]. inversion B1 as [|? ? _ B2]. apply Forall_map. exact B2. }
        pose proof (batches_bytes_lb _ BR). unfold Q_BATCH_BYTES in *. lia. }
      do 3 step. if_cases K2; zify_cond K2.
      { exfalso. rewrite Z.shiftr_div_pow2 in K2 by lia. change (2 ^ 13) with 8192 in K2.
        pose proof (Z.div_le_mono 8192 (b_size (fst cur)) 8192 ltac:(lia) ltac:(lia)) as DV. rewrite Z.div_same in DV by lia. lia. }
      set (hc := map (Z_to_bv 64) (qhdrs L (b_chunks (fst cur)) (qb_ks (snd cur)))) in *.
      set (hn := map (Z_to_bv 64) (qhdrs L (b_chunks (fst nx)) (qb_ks (snd nx)))) in *.
      assert (LHC : Z.of_nat (length hc) = b_count (fst cur)) by (subst hc; rewrite length_map, qhdrs_length by exact CUe; lia).
      assert (LHN : Z.of_nat (length hn) = b_count (fst nx)) by (subst hn; rewrite length_map, qhdrs_length by exact NXe; lia).
      assert (DCN : C + 8192 <= N \/ N + 8192 <= C).
      { subst C N. pose proof (abatch_apart (qb_slot (snd cur)) (qb_slot (snd nx))) as AP. unfold Q_BATCH_BYTES in AP.
        apply AP. intros E. pose proof ND1 as ND2. rewrite map_app in ND2. apply NoDup_app_remove_l in ND2. cbn [map] in ND2.
        inversion ND2 as [|? ? NI _]. apply NI. left. symmetry. exact E. }
      assert (LBS : Z.of_nat (length bs) < 2^50) by (pose proof (batches_bytes_lb bs BS); unfold Q_BATCH_BYTES in *; lia).
      assert (TAIL : forall (m2 : amem) (t2'' t3'' t4'' t5'' : word),
        u64arr asegs m2 (C + 24) (hc ++ hn) ->
        junk_at m2 (C + 24 + 8 * (b_count (fst cur) + b_count (fst nx))) (8192 - 24 - 8 * (b_count (fst cur) + b_count (fst nx))) ->
        munch [(C + 24, C + 8192)] m1 m2 -> wmono asegs m1 m2 -> mem_inv asegs m2 ->
        evtF asegs RNG POST
          (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp (Z_to_bv 64 N) (Z_to_bv 64 (b_count (fst nx) + b_count (fst cur)))
                   t2'' s0 s1 (Z_to_bv 64 (addr! AQ_GCACHE)) (Z_to_bv 64 T) (Z_to_bv 64 exb) (Z_to_bv 64 (b_size (fst cur)))
                   (Z_to_bv 64 C) (Z_to_bv 64 1021) (Z_to_bv 64 (-8192)) (Z_to_bv 64 8192) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                   t3'' t4'' t5'' t6')
              F (Z_to_bv 64 (AddrAU.f__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE12MergeBatchesEPS3_ + 0x84)) fc None m2 (seg_rom asegs))).
      { intros m2 t2x t3x t4x t5x UA JA MUc WMc MI2.
        destruct JA as [ja JA]. pose proof NXc as NXc'. destruct NXc' as [jn NXj].
        transport_after_call asegs m1 m2 MUc WMc.
        remember (Z.of_nat (length done + length rest) + 2) as cnt eqn:Ecnt.
        assert (CNT : 2 <= cnt < 2^62) by (subst cnt; lia).
        assert (SFd : Forall (fun e => SF (cslot e)) done) by (apply Forall_app in SF1 as [S _]; exact S).
        assert (NId : forall e, In e done -> ~ In (cslot e) [qb_slot (snd cur); qb_slot (snd nx)]).
        { intros e He Hi. rewrite map_app in ND1. cbn [map] in ND1.
          destruct Hi as [Hi|[Hi|[]]]; eapply (nodup_split_ne _ _ (cslot e) (cslot e) ND1); try reflexivity;
            try (apply in_map; exact He); [left; exact Hi| right; left; exact Hi]. }
        destruct rest as [|r rest'].
        - cbn [map qlast qaddrs last hd] in HC, NXa.
          destruct xl as [|xa xr].
          + apply (munch_weaken _ [(C, C + 8192); (N, N + 8192); ((addr! AQ_GCACHE), (addr! AQ_GCACHE) + 32); (T, T + 32)]) in MUc;
              [| intros x HO; cbn [outside] in HO |- *; destruct HO as (H1 & _); split; [lia| exact I]].
            (*           SPEED: as in the xl <> [] branches: box the untouched chunk / junk facts, carry them once *)
            box UA. box JA. box NXb. box NXj.
            snapshot [(C, C + 24); (N, N + 24); ((addr! AQ_GCACHE), (addr! AQ_GCACHE) + 32); (T, T + 32)]%Z MUs WMs.
            do 8 step.
            step. if_cases K4; zify_cond K4.
            { exfalso. try rewrite Z.mod_small in K4 by lia. lia. }
            do 3 step.
            step. if_cases K5; zify_cond K5.
            2:{ exfalso. exact (K5 (eq_sym EN)). }
            do 5 step.
            step. if_cases K6; zify_cond K6.
            { exfalso. apply K6. reflexivity. }
            do 2 step.
            do 6 step.
            step.
            step. if_cases K7; zify_cond K7.
            { exfalso. apply K7. reflexivity. }
            carry UA MUs WMs ltac:(rewrite ?length_app; lia). carryJ JA MUs WMs. carry NXb MUs WMs ltac:(rewrite ?length_app; lia).
            carryJ NXj MUs WMs. clear MUs WMs.
            try clear m2. lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => first [ constr_eq mm m2 | rename mm into m2 ] end.
            subst C N.
            eapply (merge_exit done (mrg cur nx) [emp nx] (exb + 8192) m2).
            * exact NE.
            * rewrite HR, app3_merge by (unfold Q_BATCH in *; lia). rewrite app3_end. reflexivity.
            * match type of HC with rw_cells _ _ _ (C8 (Z_to_bv 64 ?x) :: _) =>
                replace x with (Z.of_nat (length done) + 1) in HC by (subst cnt; cbn [length]; lia) end.
              exact HC.
            * rewrite HF. destruct done; reflexivity.
            * eapply frame_list; [exact MUc| exact WMc| | exact HD]. intros e He.
              pose proof (apart_Wit (cslot e) [qb_slot (snd cur); qb_slot (snd nx)]) as AP.
              cbn [map app] in AP. apply AP; [rewrite Forall_forall in SFd; exact (SFd e He)| exact (NId e He)].
            * apply (mrg_cells m2 cur nx 0 ja); [exact CUa| exact UA| exact JA| exact CUd| exact CUe| exact NXd| exact NXe| unfold Q_BATCH; lia].
            * exact HT.
            * cbn [map abatches_to]. split; [|exact I].
              apply (emp_cells m2 nx 0 hn jn); [exact NXa| exact NXb| exact LHN| unfold Q_BATCH; lia| exact NXj].
            * apply Forall_app in SF1 as [S1 S2]. inversion S2 as [|? ? Sa S3]. inversion S3 as [|? ? Sb _].
              apply Forall_app. split; [exact S1| constructor; [exact Sa| constructor; [exact Sb| constructor]]].
            * exact FR.
            * exact ST1.
            * unfold hide in MU0 |- *. eapply munch_trans; [exact MU0| eapply munch_weaken; [| exact MUc]].
              pose proof (Wit_sub_W0 [qb_slot (snd cur); qb_slot (snd nx)]) as WS. cbn [map app] in WS.
              apply WS. constructor; [exact SC5| constructor; [exact SN5| constructor]].
            * exact WM0.
            * exact MI2.
          + destruct (exists_last (l := xa :: xr) ltac:(discriminate)) as (xl0 & xlast & EXL). rewrite EXL in *. clear EXL.
            rewrite !map_app in HX. apply abatches_to_app in HX as [HX0 HXL]; [|rewrite !length_map; reflexivity].
            cbn [map abatches_to qaddrs hd] in HX0, HXL. destruct HXL as ((XLa & XLb & XLc & XLd & XLe & XLf) & _).
            destruct XLc as [jx XLc]. unfold Q_BATCH, Q_BATCH_BYTES in XLc, XLf.
            rewrite map_app in HT. change (map snd [xlast]) with [snd xlast] in HT. rewrite qlast_app1 in HT.
            assert (SFx : SF (cslot xlast)).
            { rewrite Forall_forall in SF1. apply SF1. apply in_or_app. right. right. right.
              apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
            pose proof SFx as (SX1 & SX2 & SX4 & SX5). unfold cslot, AIMG_HI, Q_BATCH_BYTES in SX1, SX2, SX4, SX5.
            assert (NCX : cslot cur <> cslot xlast /\ cslot nx <> cslot xlast).
            { assert (ND2 : List.NoDup (map cslot (done ++ [cur; nx] ++ xl0) ++ map cslot [xlast])).
              { rewrite <- map_app. rewrite <- !app_assoc. exact ND1. }
              split; eapply (nodup_split_ne _ _ _ _ ND2); try (left; reflexivity);
                apply in_map; apply in_or_app; right; [left| right; left]; reflexivity. }
            unfold cslot in NCX.
            remember (abatch_addr L (qb_slot (snd xlast))) as X1 eqn:EX1.
            assert (DCX : C + 8192 <= X1 \/ X1 + 8192 <= C).
            { subst C X1. pose proof (abatch_apart _ _ (proj1 NCX)) as AP. unfold Q_BATCH_BYTES in AP. lia. }
            assert (DNX : N + 8192 <= X1 \/ X1 + 8192 <= N).
            { subst N X1. pose proof (abatch_apart _ _ (proj2 NCX)) as AP. unfold Q_BATCH_BYTES in AP. lia. }
            assert (LXL : Z.of_nat (length (map (Z_to_bv 64) (qhdrs L (b_chunks (fst xlast)) (qb_ks (snd xlast))))) = b_count (fst xlast))
              by (rewrite length_map, qhdrs_length by exact XLe; lia).
            eapply cells_frame in XLa; [| exact MUc| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; split; [lia| exact I]].
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u64arr_frame in XLb; [| exact MUc| exact WMc| cbn [disjoint_from]; split; [lia| exact I]].
            eapply cells_frame in XLc; [| exact MUc| exact WMc| cbn [disjoint_from cells_size csize]; split; [lia| exact I]].
            remember (Z.of_nat (length (xl0 ++ [xlast]))) as tc eqn:Etc.
            assert (TCB : 1 <= tc < 2^62) by (subst tc; rewrite length_app in HLEN |- *; cbn [length] in HLEN |- *; lia).
            remember (qfirst L (map snd xl0 ++ [snd xlast])) as tf eqn:Etf.
            apply (munch_weaken _ [(C, C + 8192); (N, N + 8192); (X1, X1 + 8192); ((addr! AQ_GCACHE), (addr! AQ_GCACHE) + 32); (T, T + 32)]) in MUc;
              [| intros x HO; cbn [outside] in HO |- *; destruct HO as (H1 & _); split; [lia| exact I]].
            (*           SPEED: the header-only stores below never touch the three batches' chunk arrays and junk; box them
               (no per-store transport) and carry them once from a          of the written headers *)
            box UA. box JA. box NXb. box NXj. box XLb. box XLc.
            snapshot [(C, C + 24); (N, N + 24); (X1, X1 + 24); ((addr! AQ_GCACHE), (addr! AQ_GCACHE) + 32); (T, T + 32)]%Z MUs WMs.
            do 8 step.
            step. if_cases K4; zify_cond K4.
            { exfalso. try rewrite Z.mod_small in K4 by lia. lia. }
            do 3 step.
            step. if_cases K5; zify_cond K5.
            2:{ exfalso. exact (K5 (eq_sym EN)). }
            do 5 step.
            step. if_cases K6; zify_cond K6.
            2:{ exfalso. try rewrite Z.mod_small in K6 by lia. lia. }
            do 4 step.
            do 6 step.
            step.
            step. if_cases K7; zify_cond K7.
            { exfalso. apply K7. reflexivity. }
            carry UA MUs WMs ltac:(rewrite ?length_app; lia). carryJ JA MUs WMs. carry NXb MUs WMs ltac:(rewrite ?length_app; lia).
            carryJ NXj MUs WMs. carry XLb MUs WMs ltac:(rewrite ?length_app; lia). carryJ XLc MUs WMs. clear MUs WMs.
            (* the walk below names the final memory m2 (as the unboxed steps' fresh names did) *)
            try clear m2. lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => first [ constr_eq mm m2 | rename mm into m2 ] end.
            assert (NDa : List.NoDup (map cslot ((done ++ [cur; nx]) ++ (xl0 ++ [xlast])))) by (rewrite <- app_assoc; exact ND1).
            assert (NDb : List.NoDup (map cslot ((done ++ cur :: nx :: xl0) ++ [xlast]))) by (rewrite <- app_assoc; exact ND1).
            subst C N X1.
            eapply (merge_exit done (mrg cur nx) ((xl0 ++ [xlast]) ++ [emp nx]) (exb + 8192) m2).
            * exact NE.
            * rewrite HR, app3_merge by (unfold Q_BATCH in *; lia). rewrite app3_end. reflexivity.
            * replace (cnt + -1) with (Z.of_nat (length done) + 1) in HC by (subst cnt; cbn [length]; lia). exact HC.
            * rewrite HF. destruct done; reflexivity.
            * eapply frame_list; [exact MUc| exact WMc| | exact HD]. intros e He.
              pose proof (apart_Wit (cslot e) (map cslot [cur; nx; xlast])) as AP. cbn [map app] in AP. apply AP.
              { rewrite Forall_forall in SFd; exact (SFd e He). }
              change (~ In (cslot e) (map cslot [cur; nx; xlast])).
              eapply (nd_notin1 done (cur :: nx :: [] ++ xl0 ++ [xlast])); [exact ND1| exact He|].
              intros x Hx. cbn in Hx |- *. rewrite in_app_iff. cbn. clear - Hx. tauto.
            * apply (mrg_cells m2 cur nx 0 ja); [exact CUa| exact UA| exact JA| exact CUd| exact CUe| exact NXd| exact NXe| unfold Q_BATCH; lia].
            * rewrite !map_app, length_app. change (map snd [xlast]) with [snd xlast]. change (map snd [emp nx]) with [snd (emp nx)].
              rewrite qlast_app1, qfirst_app by (destruct xl0; discriminate). rewrite <- Etf. cbn [length].
              replace (Z.of_nat (length (xl0 ++ [xlast]) + 1)) with (tc + 1) by (subst tc; lia). exact HT.
            * rewrite !map_app. apply abatches_to_app; [rewrite !length_app, !length_map; reflexivity|]. split.
              -- apply abatches_to_app; [rewrite !length_map; reflexivity|]. split.
                 ++ eapply frame_list; [exact MUc| exact WMc| | exact HX0]. intros e He.
                    pose proof (apart_Wit (cslot e) (map cslot [cur; nx] ++ map cslot [xlast])) as AP. cbn [map app] in AP. apply AP.
                    { rewrite Forall_forall in SF1. apply SF1. apply in_or_app. right. right. right. apply in_or_app. right.
                      apply in_or_app. left. exact He. }
                    change (~ In (cslot e) (map cslot [cur; nx] ++ map cslot [xlast])).
                    intros Hi. apply in_app_or in Hi as [Hi|Hi].
                    ** revert Hi. eapply (nd_notin2 (done ++ [cur; nx]) (xl0 ++ [xlast])); [exact NDa| apply in_or_app; left; exact He|].
                       intros x Hx. apply in_or_app. right. exact Hx.
                    ** revert Hi. eapply (nd_notin1 (done ++ cur :: nx :: xl0) [xlast]); [exact NDb| | apply incl_refl].
                       apply in_or_app. right. right. right. exact He.
                 ++ cbn [map abatches_to qaddrs hd]. split; [|exact I].
                    split; [exact XLa|]. split; [exact XLb|]. split; [exists jx; exact XLc|].
                    split; [exact XLd|]. split; [exact XLe| unfold Q_BATCH; lia].
              -- cbn [map abatches_to]. split; [|exact I].
                 apply (emp_cells m2 nx 0 hn jn); [exact NXa| exact NXb| exact LHN| unfold Q_BATCH; lia| exact NXj].
            * apply Forall_app in SF1 as [S1 S2]. inversion S2 as [|? ? Sa S3]. inversion S3 as [|? ? Sb Sx].
              apply Forall_app. split; [exact S1|]. constructor; [exact Sa|]. apply Forall_app. split; [exact Sx|].
              constructor; [exact Sb| constructor].
            * exact FR.
            * exact ST1.
            * unfold hide in MU0 |- *. eapply munch_trans; [exact MU0| eapply munch_weaken; [| exact MUc]].
              pose proof (Wit_sub_W0 [qb_slot (snd cur); qb_slot (snd nx); qb_slot (snd xlast)]) as WS. cbn [map app] in WS.
              apply WS. constructor; [exact SC5| constructor; [exact SN5| constructor; [exact SX5| constructor]]].
            * exact WM0.
            * exact MI2.
        - (* the successor was not the last: the loop goes on with the merged batch and r *)
          cbn [map qaddrs hd] in NXa.
          assert (SFr : SF (cslot r)).
          { rewrite Forall_forall in SF1. apply SF1. apply in_or_app. right. right. right. left. reflexivity. }
          pose proof SFr as (SR1 & SR2 & SR4 & SR5). unfold cslot, AIMG_HI, Q_BATCH_BYTES in SR1, SR2, SR4, SR5.
          assert (ND3 : List.NoDup (map cslot (done ++ [cur; nx]) ++ map cslot ((r :: rest') ++ xl))).
          { rewrite <- map_app. rewrite <- app_assoc. exact ND1. }
          assert (LNE : qlast L (map snd (r :: rest')) <> N).
          { destruct (qlast_in (r :: rest') ltac:(discriminate)) as (e & He & Eq). rewrite Eq. subst N. intros E.
            apply abatch_addr_inj in E.
            apply (nodup_split_ne _ _ (cslot nx) (cslot e) ND3); [| | exact (eq_sym E)].
            - apply in_map. apply in_or_app. right. right. left. reflexivity.
            - apply in_map. apply in_or_app. left. exact He. }
          assert (QB : 0 <= qlast L (map snd (r :: rest')) < 2^64).
          { destruct (qlast_in (r :: rest') ltac:(discriminate)) as (e & He & Eq). rewrite Eq.
            assert (SFe : SF (cslot e)).
            { rewrite Forall_forall in SF1. apply SF1. apply in_or_app. right. right. right.
              apply in_or_app. left. exact He. }
            destruct SFe as (E1 & E2 & _). unfold cslot, AIMG_HI, Q_BATCH_BYTES in E1, E2. lia. }
          cbn [map] in HC, LNE, QB. rewrite qlast_cons2 in HC.
          remember (qlast L (snd r :: map snd rest')) as ql eqn:Eql.
          assert (NIr : forall e, In e (r :: rest') -> ~ In (cslot e) (map cslot [cur; nx])).
          { intros e He. eapply (nd_notin2 (done ++ [cur; nx]) ((r :: rest') ++ xl)); [rewrite <- app_assoc; exact ND1| |].
            - apply in_or_app. left. exact He.
            - intros x Hx. apply in_or_app. right. exact Hx. }
          destruct xl as [|xa xr].
          + apply (munch_weaken _ [(C, C + 8192); (N, N + 8192); ((addr! AQ_GCACHE), (addr! AQ_GCACHE) + 32); (T, T + 32)]) in MUc;
              [| intros x HO; cbn [outside] in HO |- *; destruct HO as (H1 & _); split; [lia| exact I]].
            (*           SPEED: as in the xl <> [] branches: box the untouched chunk / junk facts, carry them once *)
            box UA. box JA. box NXb. box NXj.
            snapshot [(C, C + 24); (N, N + 24); ((addr! AQ_GCACHE), (addr! AQ_GCACHE) + 32); (T, T + 32)]%Z MUs WMs.
            do 8 step.
            step. if_cases K4; zify_cond K4.
            { exfalso. try rewrite Z.mod_small in K4 by lia. lia. }
            do 3 step.
            step. if_cases K5; zify_cond K5.
            { exfalso. try rewrite !Z.mod_small in K5 by lia. exact (LNE K5). }
            do 4 step.
            step. if_cases K6; zify_cond K6.
            2:{ exfalso. apply K6. reflexivity. }
            do 2 step.
            do 6 step.
            step.
            step. if_cases K7; zify_cond K7.
            2:{ exfalso. try rewrite Z.mod_small in K7 by lia. lia. }
            carry UA MUs WMs ltac:(rewrite ?length_app; lia). carryJ JA MUs WMs. carry NXb MUs WMs ltac:(rewrite ?length_app; lia).
            carryJ NXj MUs WMs. clear MUs WMs.
            try clear m2. lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => first [ constr_eq mm m2 | rename mm into m2 ] end.
            subst C N.
            eapply (IHk (length rest') ltac:(cbn [length] in Hk; lia) done (mrg cur nx) r rest' [emp nx] (exb + 8192)).
            * reflexivity.
            * exact NE.
            * rewrite HR, app3_merge by (unfold Q_BATCH in *; lia). reflexivity.
            * replace (cnt + -1) with (Z.of_nat (length done + length rest') + 2) in HC by (subst cnt; cbn [length]; lia).
              rewrite Eql in HC. exact HC.
            * rewrite HF. destruct done; reflexivity.
            * eapply frame_list; [exact MUc| exact WMc| | exact HD]. intros e He.
              pose proof (apart_Wit (cslot e) [qb_slot (snd cur); qb_slot (snd nx)]) as AP.
              cbn [map app] in AP. apply AP; [rewrite Forall_forall in SFd; exact (SFd e He)| exact (NId e He)].
            * apply (mrg_cells _ cur nx _ ja); [exact CUa| exact UA| exact JA| exact CUd| exact CUe| exact NXd| exact NXe| unfold Q_BATCH; lia].
            * eapply frame_list; [exact MUc| exact WMc| | exact HRS]. intros e He.
              pose proof (apart_Wit (cslot e) (map cslot [cur; nx])) as AP. cbn [map app] in AP. apply AP.
              { rewrite Forall_forall in SF1. apply SF1. apply in_or_app. right. right. right. apply in_or_app. left. exact He. }
              change (~ In (cslot e) (map cslot [cur; nx])). exact (NIr e He).
            * exact HT.
            * cbn [map abatches_to]. split; [|exact I].
              apply (emp_cells _ nx 0 hn jn); [exact NXa| exact NXb| exact LHN| unfold Q_BATCH; lia| exact NXj].
            * eapply Permutation_NoDup; [apply (perm_move done (r :: rest') [] cur (mrg cur nx) nx (emp nx)); reflexivity| exact ND1].
            * apply Forall_map. eapply Permutation_Forall; [apply (perm_move done (r :: rest') [] cur (mrg cur nx) nx (emp nx)); reflexivity|].
              apply Forall_map. exact SF1.
            * constructor; [cbn [fst mrg b_size]; unfold Q_BATCH_BYTES; lia|]. inversion BSZ as [|? ? _ B1]. inversion B1 as [|? ? _ B2]. exact B2.
            * cbn [map] in BSUM |- *. rewrite !batches_bytes_cons in BSUM. rewrite !batches_bytes_cons. cbn [fst mrg b_size].
              unfold Q_BATCH_BYTES. lia.
            * cbn [length] in HLEN |- *. lia.
            * exact FR.
            * exact ST1.
            * unfold hide in MU0 |- *. eapply munch_trans; [exact MU0| eapply munch_weaken; [| exact MUc]].
              pose proof (Wit_sub_W0 [qb_slot (snd cur); qb_slot (snd nx)]) as WS. cbn [map app] in WS.
              apply WS. constructor; [exact SC5| constructor; [exact SN5| constructor]].
            * exact WM0.
            * exact MI2.
          + destruct (exists_last (l := xa :: xr) ltac:(discriminate)) as (xl0 & xlast & EXL). rewrite EXL in *. clear EXL.
            rewrite !map_app in HX. apply abatches_to_app in HX as [HX0 HXL]; [|rewrite !length_map; reflexivity].
            cbn [map abatches_to qaddrs hd] in HX0, HXL. destruct HXL as ((XLa & XLb & XLc & XLd & XLe & XLf) & _).
            destruct XLc as [jx XLc]. unfold Q_BATCH, Q_BATCH_BYTES in XLc, XLf.
            rewrite map_app in HT. change (map snd [xlast]) with [snd xlast] in HT. rewrite qlast_app1 in HT.
            assert (SFx : SF (cslot xlast)).
            { rewrite Forall_forall in SF1. apply SF1. apply in_or_app. right. right. right.
              apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
            pose proof SFx as (SX1 & SX2 & SX4 & SX5). unfold cslot, AIMG_HI, Q_BATCH_BYTES in SX1, SX2, SX4, SX5.
            assert (NDx : List.NoDup (map cslot ((done ++ cur :: nx :: (r :: rest') ++ xl0) ++ [xlast]))).
            { replace ((done ++ cur :: nx :: (r :: rest') ++ xl0) ++ [xlast]) with (done ++ cur :: nx :: (r :: rest') ++ xl0 ++ [xlast]);
                [exact ND1| rewrite <- !app_assoc; cbn [app]; rewrite <- !app_assoc; reflexivity]. }
            assert (NCX : cslot cur <> cslot xlast /\ cslot nx <> cslot xlast).
            { pose proof NDx as NDx'. rewrite map_app in NDx'.
              split; eapply (nodup_split_ne _ _ _ _ NDx'); try (left; reflexivity);
                apply in_map; apply in_or_app; right; [left| right; left]; reflexivity. }
            unfold cslot in NCX.
            remember (abatch_addr L (qb_slot (snd xlast))) as X1 eqn:EX1.
            assert (DCX : C + 8192 <= X1 \/ X1 + 8192 <= C).
            { subst C X1. pose proof (abatch_apart _ _ (proj1 NCX)) as AP. unfold Q_BATCH_BYTES in AP. lia. }
            assert (DNX : N + 8192 <= X1 \/ X1 + 8192 <= N).
            { subst N X1. pose proof (abatch_apart _ _ (proj2 NCX)) as AP. unfold Q_BATCH_BYTES in AP. lia. }
            assert (LXL : Z.of_nat (length (map (Z_to_bv 64) (qhdrs L (b_chunks (fst xlast)) (qb_ks (snd xlast))))) = b_count (fst xlast))
              by (rewrite length_map, qhdrs_length by exact XLe; lia).
            eapply cells_frame in XLa; [| exact MUc| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; split; [lia| exact I]].
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u64arr_frame in XLb; [| exact MUc| exact WMc| cbn [disjoint_from]; split; [lia| exact I]].
            eapply cells_frame in XLc; [| exact MUc| exact WMc| cbn [disjoint_from cells_size csize]; split; [lia| exact I]].
            remember (Z.of_nat (length (xl0 ++ [xlast]))) as tc eqn:Etc.
            assert (TCB : 1 <= tc < 2^62) by (subst tc; rewrite length_app in HLEN |- *; cbn [length] in HLEN |- *; lia).
            remember (qfirst L (map snd xl0 ++ [snd xlast])) as tf eqn:Etf.
            apply (munch_weaken _ [(C, C + 8192); (N, N + 8192); (X1, X1 + 8192); ((addr! AQ_GCACHE), (addr! AQ_GCACHE) + 32); (T, T + 32)]) in MUc;
              [| intros x HO; cbn [outside] in HO |- *; destruct HO as (H1 & _); split; [lia| exact I]].
            (*           SPEED: the header-only stores below never touch the three batches' chunk arrays and junk; box them
               (no per-store transport) and carry them once from a          of the written headers *)
            box UA. box JA. box NXb. box NXj. box XLb. box XLc.
            snapshot [(C, C + 24); (N, N + 24); (X1, X1 + 24); ((addr! AQ_GCACHE), (addr! AQ_GCACHE) + 32); (T, T + 32)]%Z MUs WMs.
            do 8 step.
            step. if_cases K4; zify_cond K4.
            { exfalso. try rewrite Z.mod_small in K4 by lia. lia. }
            do 3 step.
            step. if_cases K5; zify_cond K5.
            { exfalso. try rewrite !Z.mod_small in K5 by lia. exact (LNE K5). }
            do 4 step.
            step. if_cases K6; zify_cond K6.
            { exfalso. try rewrite Z.mod_small in K6 by lia. lia. }
            do 4 step.
            do 6 step.
            step.
            step. if_cases K7; zify_cond K7.
            2:{ exfalso. try rewrite Z.mod_small in K7 by lia. lia. }
            carry UA MUs WMs ltac:(rewrite ?length_app; lia). carryJ JA MUs WMs. carry NXb MUs WMs ltac:(rewrite ?length_app; lia).
            carryJ NXj MUs WMs. carry XLb MUs WMs ltac:(rewrite ?length_app; lia). carryJ XLc MUs WMs. clear MUs WMs.
            (* the walk below names the final memory m2 (as the unboxed steps' fresh names did) *)
            try clear m2. lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => first [ constr_eq mm m2 | rename mm into m2 ] end.
            assert (NDa : List.NoDup (map cslot ((done ++ [cur; nx]) ++ ((r :: rest') ++ xl0 ++ [xlast])))) by (rewrite <- app_assoc; exact ND1).
            subst C N X1.
            eapply (IHk (length rest') ltac:(cbn [length] in Hk; lia) done (mrg cur nx) r rest' ((xl0 ++ [xlast]) ++ [emp nx]) (exb + 8192)).
            * reflexivity.
            * exact NE.
            * rewrite HR, app3_merge by (unfold Q_BATCH in *; lia). reflexivity.
            * replace (cnt + -1) with (Z.of_nat (length done + length rest') + 2) in HC by (subst cnt; cbn [length]; lia).
              rewrite Eql in HC. exact HC.
            * rewrite HF. destruct done; reflexivity.
            * eapply frame_list; [exact MUc| exact WMc| | exact HD]. intros e He.
              pose proof (apart_Wit (cslot e) (map cslot [cur; nx; xlast])) as AP. cbn [map app] in AP. apply AP.
              { rewrite Forall_forall in SFd; exact (SFd e He). }
              change (~ In (cslot e) (map cslot [cur; nx; xlast])).
              eapply (nd_notin1 done (cur :: nx :: (r :: rest') ++ xl0 ++ [xlast])); [exact ND1| exact He|].
              intros x Hx. cbn in Hx |- *. rewrite !in_app_iff. cbn. clear - Hx. tauto.
            * apply (mrg_cells _ cur nx _ ja); [exact CUa| exact UA| exact JA| exact CUd| exact CUe| exact NXd| exact NXe| unfold Q_BATCH; lia].
            * eapply frame_list; [exact MUc| exact WMc| | exact HRS]. intros e He.
              pose proof (apart_Wit (cslot e) (map cslot [cur; nx] ++ map cslot [xlast])) as AP. cbn [map app] in AP. apply AP.
              { rewrite Forall_forall in SF1. apply SF1. apply in_or_app. right. right. right. apply in_or_app. left. exact He. }
              change (~ In (cslot e) (map cslot [cur; nx] ++ map cslot [xlast])).
              intros Hi. apply in_app_or in Hi as [Hi|Hi]; [exact (NIr e He Hi)|]. revert Hi.
              eapply (nd_notin1 (done ++ cur :: nx :: (r :: rest') ++ xl0) [xlast]); [exact NDx| | apply incl_refl].
              apply in_or_app. right. right. right. apply in_or_app. left. exact He.
            * rewrite !map_app, length_app. change (map snd [xlast]) with [snd xlast]. change (map snd [emp nx]) with [snd (emp nx)].
              rewrite qlast_app1, qfirst_app by (destruct xl0; discriminate). rewrite <- Etf. cbn [length].
              replace (Z.of_nat (length (xl0 ++ [xlast]) + 1)) with (tc + 1) by (subst tc; lia). exact HT.
            * rewrite !map_app. apply abatches_to_app; [rewrite !length_app, !length_map; reflexivity|]. split.
              -- apply abatches_to_app; [rewrite !length_map; reflexivity|]. split.
                 ++ eapply frame_list; [exact MUc| exact WMc| | exact HX0]. intros e He.
                    pose proof (apart_Wit (cslot e) (map cslot [cur; nx] ++ map cslot [xlast])) as AP. cbn [map app] in AP. apply AP.
                    { rewrite Forall_forall in SF1. apply SF1. apply in_or_app. right. right. right. apply in_or_app. right.
                      apply in_or_app. left. exact He. }
                    change (~ In (cslot e) (map cslot [cur; nx] ++ map cslot [xlast])).
                    intros Hi. apply in_app_or in Hi as [Hi|Hi].
                    ** revert Hi. eapply (nd_notin2 (done ++ [cur; nx]) ((r :: rest') ++ xl0 ++ [xlast])); [exact NDa| |].
                       { apply in_or_app. right. apply in_or_app. left. exact He. }
                       intros x Hx. apply in_or_app. right. exact Hx.
                    ** revert Hi. eapply (nd_notin1 (done ++ cur :: nx :: (r :: rest') ++ xl0) [xlast]); [exact NDx| | apply incl_refl].
                       apply in_or_app. right. right. right. apply in_or_app. right. exact He.
                 ++ cbn [map abatches_to qaddrs hd]. split; [|exact I].
                    split; [exact XLa|]. split; [exact XLb|]. split; [exists jx; exact XLc|].
                    split; [exact XLd|]. split; [exact XLe| unfold Q_BATCH; lia].
              -- cbn [map abatches_to]. split; [|exact I].
                 apply (emp_cells _ nx 0 hn jn); [exact NXa| exact NXb| exact LHN| unfold Q_BATCH; lia| exact NXj].
            * eapply Permutation_NoDup; [apply (perm_move done (r :: rest') (xl0 ++ [xlast]) cur (mrg cur nx) nx (emp nx)); reflexivity| exact ND1].
            * apply Forall_map. eapply Permutation_Forall; [apply (perm_move done (r :: rest') (xl0 ++ [xlast]) cur (mrg cur nx) nx (emp nx)); reflexivity|].
              apply Forall_map. exact SF1.
            * constructor; [cbn [fst mrg b_size]; unfold Q_BATCH_BYTES; lia|]. inversion BSZ as [|? ? _ B1]. inversion B1 as [|? ? _ B2]. exact B2.
            * cbn [map] in BSUM |- *. rewrite !batches_bytes_cons in BSUM. rewrite !batches_bytes_cons. cbn [fst mrg b_size].
              unfold Q_BATCH_BYTES. lia.
            * rewrite !length_app in HLEN. rewrite !length_app. cbn [length] in HLEN |- *. lia.
            * exact FR.
            * exact ST1.
            * unfold hide in MU0 |- *. eapply munch_trans; [exact MU0| eapply munch_weaken; [| exact MUc]].
              pose proof (Wit_sub_W0 [qb_slot (snd cur); qb_slot (snd nx); qb_slot (snd xlast)]) as WS. cbn [map app] in WS.
              apply WS. constructor; [exact SC5| constructor; [exact SN5| constructor; [exact SX5| constructor]]].
            * exact WM0.
            * exact MI2. }
      step. if_cases K3; zify_cond K3.
      + (* the successor is empty: no copy *)
        assert (HN0 : hn = []) by (destruct hn; [reflexivity| cbn [length] in LHN; lia]).
        apply (TAIL m1).
        * rewrite HN0, app_nil_r. exact CUb.
        * replace (b_count (fst cur) + b_count (fst nx)) with (b_count (fst cur)) by lia. exact CUc.
        * apply munch_refl.
        * apply wmono_refl.
        * exact MI1.
      + do 6 step.
        pose proof (CUc) as CUc'. replace (8192 - 24 - 8 * b_count (fst cur))
          with (8 * b_count (fst nx) + (8192 - 24 - 8 * (b_count (fst cur) + b_count (fst nx)))) in CUc' by lia.
        apply junk_split in CUc' as [JC1 JC2]; [|lia|lia].
        destruct JC2 as [jr JC2].
        replace (Z_to_bv 64 (N + 24)) with (Z_to_bv 64 (N + 24 + 8 * 0)) by (f_equal; lia).
        replace (Z_to_bv 64 (C + bv_unsigned (Z_to_bv 64 (b_count (fst cur))) ≪ 3 + 24))
          with (Z_to_bv 64 (C + 24 + 8 * b_count (fst cur) + 8 * 0))
          by (f_equal; rewrite unsigned_lit by lia; rewrite Z.shiftl_mul_pow2 by lia; lia).
        replace (Z_to_bv 64 (N + 24 + bv_unsigned (Z_to_bv 64 (b_count (fst nx))) ≪ 3))
          with (Z_to_bv 64 (N + 24 + 8 * b_count (fst nx)))
          by (f_equal; rewrite unsigned_lit by lia; rewrite Z.shiftl_mul_pow2 by lia; lia).
        eapply (copy_loop RNG F fc POST _ (N + 24) (C + 24 + 8 * b_count (fst cur)) (b_count (fst nx)) 0 hn []).
        * reflexivity.
        * lia.
        * exact LHN.
        * reflexivity.
        * lia.
        * lia.
        * lia.
        * lia.
        * lia.
        * exact NXb.
        * apply u64arr_nil; lia.
        * replace (C + 24 + 8 * b_count (fst cur) + 8 * 0) with (C + 24 + 8 * b_count (fst cur)) by lia.
          replace (8 * (b_count (fst nx) - 0)) with (8 * b_count (fst nx)) by lia. exact JC1.
        * exact MI1.
        * eapply rng_sub; [exact SN4| lia| lia].
        * eapply rng_sub; [exact SC4| lia| lia].
        * intros m' t5x US' UD' MUc WMc MIc.
          apply (TAIL m').
          -- apply u64arr_app. split.
             ++ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u64arr_frame; [exact CUb| exact MUc| exact WMc|]. cbn [disjoint_from]. split; [lia| exact I].
             ++ rewrite LHC. exact UD'.
          -- exists jr. eapply cells_frame; [| exact MUc| exact WMc|].
             ++ replace (C + 24 + 8 * (b_count (fst cur) + b_count (fst nx))) with (C + 24 + 8 * b_count (fst cur) + 8 * b_count (fst nx)) by lia.
                exact JC2.
             ++ cbn [disjoint_from cells_size csize]. split; [lia| exact I].
          -- eapply munch_weaken; [| exact MUc]. intros x HO. cbn [outside] in HO |- *. split; [lia| exact I].
          -- exact WMc.
          -- exact MIc.
  Qed.

  Lemma merge_loop : forall k, LOOP_AT k.
  Proof.
    assert (H : forall n k, (k <= n)%nat -> LOOP_AT k).
    { induction n as [|n IH]; intros k Hk; apply merge_iter; intros k' Hk'; [lia| apply IH; lia]. }
    intros k. apply (H k k). lia.
  Qed.

  Lemma abatches_to_len : forall m1 bs1 qs1 nxt, abatches_to L m1 bs1 qs1 nxt -> length bs1 = length qs1.
  Proof.
    intros m1. induction bs1 as [|b bs1 IH]; intros [|q qs1] nxt H; cbn in H; try contradiction; cbn; [reflexivity|].
    destruct H as [_ H]. f_equal. exact (IH qs1 nxt H).
  Qed.

  Lemma map_fst_combine : forall {X Y} (l1 : list X) (l2 : list Y), length l1 = length l2 -> map fst (combine l1 l2) = l1.
  Proof. intros X Y. induction l1 as [|x l1 IH]; intros [|y l2] H; cbn in *; try lia; [reflexivity|]. rewrite IH by lia. reflexivity. Qed.

  Lemma map_snd_combine : forall {X Y} (l1 : list X) (l2 : list Y), length l1 = length l2 -> map snd (combine l1 l2) = l2.
  Proof. intros X Y. induction l1 as [|x l1 IH]; intros [|y l2] H; cbn in *; try lia; [reflexivity|]. rewrite IH by lia. reflexivity. Qed.

  (** W3 from MergeBatches' entry *)
  Lemma merge_entry :
    evtF asegs RNG POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 AQ_GCACHE) (Z_to_bv 64 T) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE12MergeBatchesEPS3_) fc None m (seg_rom asegs)).
  Proof.
    unfold ARecycleS.MERGE_STK in *. pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI.
    pose proof AQ as [HC AB]. unfold abatches in AB.
    pose proof (abatches_to_len _ _ _ _ AB) as LEN.
    assert (SFall : Forall (fun e => SF (cslot e)) (combine bs qs)).
    { rewrite Forall_forall. intros [b q] He. pose proof (in_combine_r _ _ _ _ He) as Hq.
      rewrite Forall_forall in RQ, RB. unfold SF, cslot. cbn [snd]. destruct (RQ q Hq) as [R1 R2].
      split; [exact R1|]. split; [exact R2|]. split; [exact (RB q Hq)| apply in_map; exact Hq]. }
    assert (BSZall : Forall (fun e => Q_BATCH_BYTES <= b_size (fst e)) (combine bs qs)).
    { rewrite Forall_forall in BS |- *. intros [b q] He. cbn [fst]. exact (BS b (in_combine_l _ _ _ _ He)). }
    assert (NDall : List.NoDup (map cslot (combine bs qs))).
    { unfold cslot. rewrite <- (map_map snd qb_slot), map_snd_combine by exact LEN. exact ND. }
    assert (ABc : abatches_to L m (map fst (combine bs qs)) (map snd (combine bs qs)) 0)
      by (rewrite map_fst_combine, map_snd_combine by exact LEN; exact AB).
    assert (BLEN : Z.of_nat (length bs) < 2^50) by (pose proof (batches_bytes_lb bs BS); unfold Q_BATCH_BYTES in *; lia).
    pose proof (munch_refl W0 m) as MU0. unfold W0 in MU0. pose proof (wmono_refl asegs m) as WM0.
    pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (AQ_GCACHE, AQ_GCACHE + 32)] m) as MUH.
    pose proof (wmono_refl asegs m) as WMH.
    assert (HW : Forall (fun iv => snd iv <= AIMG_HI \/ ATOP <= fst iv) [(bv_unsigned sp - 16, bv_unsigned sp); (AQ_GCACHE, AQ_GCACHE + 32)])
      by (repeat constructor; aqg_lit; unfold AIMG_HI; cbn; lia).
    clear AB.
    word_range sp SPR.
    (* the section's bs / qs stay (merge_loop depends on them); the case split is on equations *)
    remember qs as qs0 eqn:EQ in HC, ABc, SFall, BSZall, NDall, LEN, BLEN.
    remember bs as bs0 eqn:EB in HC, ABc, SFall, BSZall, NDall, LEN, BLEN.
    symmetry in EQ, EB.
    destruct qs0 as [|q0 [|q1 qs']]; destruct bs0 as [|b0 [|b1 bs']]; cbn [length] in LEN; try lia.
    - (* empty *)
      cbn [qfirst qaddrs map hd] in HC.
      aqg_lit; unfold AIMG_HI, Q_BATCH_BYTES in *.
      carve_frame 16%nat ST.
      do 3 step.
      step. if_cases K0; zify_cond K0; [|exfalso; apply K0; reflexivity].
      do 6 step.
      release_frame FR ST (bv_unsigned sp).
      finish.
      + rewrite EQ, EB. cbn [combine]. split; [reflexivity| split; reflexivity].
      + split; [rewrite zbv_sub0 in HC; exact HC| exact I].
      + split; [exact TC| exact I].
    - (* one batch: its next is 0 *)
      cbn [qfirst qaddrs map hd] in HC.
      pose proof ABc as ABc'. cbn [combine map abatches_to] in ABc'. destruct ABc' as ((C0a & _) & _).
      cbn [qaddrs map hd fst snd] in C0a.
      assert (SF0 : SF (cslot (b0, q0))) by (inversion SFall; assumption).
      destruct SF0 as (S1 & S2 & S3 & S4). unfold cslot in S1, S2, S3, S4. cbn [snd] in S1, S2, S3, S4.
      remember (abatch_addr L (qb_slot q0)) as A0 eqn:EA0.
      aqg_lit; unfold AIMG_HI, Q_BATCH_BYTES in *.
      carve_frame 16%nat ST.
      do 3 step.
      step. if_cases K0; zify_cond K0.
      { exfalso. try rewrite Z.mod_small in K0 by lia. lia. }
      step.
      step. if_cases K1; zify_cond K1; [|exfalso; apply K1; reflexivity].
      do 6 step.
      release_frame FR ST (bv_unsigned sp).
      pose proof (abatches_to_frame_SF _ _ _ _ _ MUH WMH HW SFall ABc) as ABf.
      subst A0.
      finish.
      + rewrite EQ, EB. cbn [combine ARecycleS.merge_bq]. reflexivity.
      + split; [rewrite zbv_sub0 in HC; exact HC| exact ABf].
      + split; [exact TC| exact I].
    - (* at least two: the loop *)
      cbn [qfirst qaddrs map hd] in HC.
      pose proof ABc as ABc'. cbn [combine map abatches_to] in ABc'. destruct ABc' as ((C0a & _) & _).
      cbn [qaddrs map hd fst snd] in C0a.
      assert (SF0 : SF (cslot (b0, q0))) by (inversion SFall; assumption).
      assert (SF1 : SF (cslot (b1, q1))) by (inversion SFall as [|? ? _ S']; inversion S'; assumption).
      destruct SF0 as (S1 & S2 & S3 & S4). unfold cslot in S1, S2, S3, S4. cbn [snd] in S1, S2, S3, S4.
      destruct SF1 as (S1' & S2' & S3' & S4'). unfold cslot in S1', S2', S3', S4'. cbn [snd] in S1', S2', S3', S4'.
      remember (abatch_addr L (qb_slot q0)) as A0 eqn:EA0. remember (abatch_addr L (qb_slot q1)) as A1 eqn:EA1.
      aqg_lit; unfold AIMG_HI, Q_BATCH_BYTES in *.
      carve_frame 16%nat ST.
      do 3 step.
      step. if_cases K0; zify_cond K0.
      { exfalso. try rewrite Z.mod_small in K0 by lia. lia. }
      step.
      step. if_cases K1; zify_cond K1.
      { exfalso. try rewrite Z.mod_small in K1 by lia. lia. }
      do 5 step.
      subst A0 A1.
      apply (abatches_to_frame_SF _ _ _ _ _ MUH WMH HW SFall) in ABc. cbn [combine map abatches_to] in ABc.
      destruct ABc as (C0' & ABr).
      eapply (merge_loop (length (combine bs' qs')) [] (b0, q0) (b1, q1) (combine bs' qs') [] 0).
      + reflexivity.
      + rewrite EQ, EB. discriminate.
      + unfold RES. rewrite EQ, EB. cbn [combine]. destruct (ARecycleS.merge_bq (b0, q0) ((b1, q1) :: combine bs' qs')) as [[l e] z].
        reflexivity.
      + rewrite EQ. rewrite qlast_cons2 in HC. cbn [map]. rewrite map_snd_combine by lia. rewrite length_combine.
        replace (Z.of_nat (length [] + Nat.min (length bs') (length qs')) + 2) with (Z.of_nat (length (b0 :: b1 :: bs'))) by (cbn [length]; lia).
        exact HC.
      + rewrite EQ. reflexivity.
      + cbn. exact I.
      + exact C0'.
      + exact ABr.
      + exact TC.
      + cbn. exact I.
      + rewrite app_nil_r. exact NDall.
      + rewrite app_nil_r. exact SFall.
      + exact BSZall.
      + rewrite EB. change (batches_bytes (map fst (combine (b0 :: b1 :: bs') (q0 :: q1 :: qs'))) <= batches_bytes (b0 :: b1 :: bs')).
        rewrite map_fst_combine by (cbn [length]; lia). lia.
      + rewrite EB. cbn [length]. rewrite length_combine. cbn [length] in BLEN. lia.
      + exact FR.
      + exact ST.
      + unfold hide, W0. exact MU0.
      + exact WM0.
      + exact MI.
  Qed.
End Merge.

(** W3 against ARecycleS r5's merge_stmtA (r5 took the premises of mmap-port's FINAL list: `ATOP <= lo`, the batches
    between AIMG_HI and ATOP, `batches_bytes bs < 2^63`, and T in the caller's frame) *)
Theorem merge_spec : ARecycleS.merge_stmtA.
Proof. unfold ARecycleS.merge_stmtA. intros. subst a0 a1. eapply merge_entry; eassumption. Qed.
End CANSEC1.
