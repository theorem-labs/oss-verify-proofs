(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ARecW2N.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                              (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                           (                     , bundle W5-recw2 of                           ; api r2          ASAN,
   pin         , lps         ): D17b/DUA/Tr2/AsanW/ARecW2N.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARecW2N
   = the r2 port of         D17b/AsanW/ARecW2N.v (replay 0) by           's relabel_a1 + repath_a1 (symbol plus offset; module
   moves D17b.AsanW -> D17b.DUA.Tr2.AsanW etc.); no decimal pre-pass (declines_a1: no image address in decimal; any decimal it lists is a size, kept). Names and statements are the 11-15 ones.
   r2 edits after the base: the relabel sums (AddrAU.X + 0xNN) wrapped as (addr! (..)) for the walk steps (+ Require Import AddrEval;                     ). *)
(* reloc14 4af83f06399e31c347daea2439ceeb87 *)
(*            (W2, Quarantine::Recycle;          ): the whole move loop ([a1115] to [a1115]), by induction on the
   global batches left, from ARecW2M's two turns and ARecW2L's reassembly. The global cache ends as deq_q's rest, the
   tmp cache as its previous contents then deq_q's taken batches. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr InitMem ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg ABase AQConst ABytes AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit AKit2 AKitQ ARep ARepQ ARepFrame ARepQP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARecW2S ARecW2L ARecW2M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.

(** ** helpers *)
Lemma deq_q_stop : forall l b min_size, ~ (min_size < b) -> deq_q l b min_size = ([], l, b).
Proof. intros [|p l] b min_size H; cbn [deq_q]; [reflexivity|]. destruct (Z.ltb_spec min_size b); [lia| reflexivity]. Qed.

Lemma deq_q_cons : forall p l b min_size, min_size < b ->
  deq_q (p :: l) b min_size = let '(t, r, b2) := deq_q l (b - b_size (fst p)) min_size in (p :: t, r, b2).
Proof. intros p l b min_size H. cbn [deq_q]. destruct (Z.ltb_spec min_size b); [reflexivity| lia]. Qed.

Lemma bb_nonneg : forall l, Forall qok l -> 0 <= batches_bytes (map fst l).
Proof.
  induction l as [|p l IH]; intros F; [cbn; lia|]. inversion F as [|? ? (_ & S & _) F']; subst.
  cbn [map]. rewrite batches_bytes_cons. specialize (IH F'). unfold Q_BATCH_BYTES in S. lia.
Qed.

Lemma qslot_ne : forall (l1 l2 : list (abatch * qbatchc)) p p', List.NoDup (qslots (l1 ++ p :: l2)) -> In p' (l1 ++ l2) ->
  qb_slot (snd p') <> qb_slot (snd p).
Proof.
  intros l1 l2 p p' ND IN E. rewrite qslots_app, qslots_cons in ND. apply NoDup_remove_2 in ND. apply ND.
  rewrite <- qslots_app. unfold qslots. apply in_map_iff. exists p'. split; [exact E| exact IN].
Qed.

Lemma outside_In : forall W x lo hi, outside W x -> In (lo, hi) W -> ~ (lo <= x < hi).
Proof.
  induction W as [|[a b] W IH]; intros x lo hi O IN; [destruct IN|]. cbn [outside] in O. destruct O as [O1 O2].
  destruct IN as [E|IN]; [injection E as -> ->; exact O1| eapply IH; eassumption].
Qed.
Lemma outside_of : forall W x, (forall lo hi, In (lo, hi) W -> ~ (lo <= x < hi)) -> outside W x.
Proof.
  induction W as [|[a b] W IH]; intros x H; cbn [outside]; [exact I|]. split; [apply H; left; reflexivity|].
  apply IH. intros lo hi IN. apply H. right. exact IN.
Qed.

(** the loop's footprint *)
Definition loop_W (T : Z) (L : alayout) (l : list (abatch * qbatchc)) : list (Z * Z) :=
  (T, T + 32) :: (AQ_GCACHE, AQ_GCACHE + 32) :: qrange L l.

Lemma in_qrange : forall L l p, In p l -> In (qa L p, qa L p + Q_BATCH_BYTES) (qrange L l).
Proof. intros L l p IN. unfold qrange. apply in_map_iff. exists p. split; [reflexivity| exact IN]. Qed.

(** a turn's footprint lies in the loop's *)
Lemma turn_sub : forall T L l p pl, In p l -> In pl l ->
  sub_fp [(T, T + 32); (AQ_GCACHE, AQ_GCACHE + 32); (qa L p, qa L p + 24); (qa L pl, qa L pl + 24)] (loop_W T L l).
Proof.
  intros T L l p pl INp INl x O. unfold loop_W in O. pose proof (in_qrange L l p INp) as Rp. pose proof (in_qrange L l pl INl) as Rl.
  apply outside_of. intros lo hi IN. cbn [In] in IN.
  destruct IN as [E|[E|[E|[E|[]]]]]; injection E as <- <-.
  - exact (outside_In _ _ _ _ O ltac:(left; reflexivity)).
  - exact (outside_In _ _ _ _ O ltac:(right; left; reflexivity)).
  - intros Hx. apply (outside_In _ _ _ _ O ltac:(right; right; exact Rp)). unfold Q_BATCH_BYTES. lia.
  - intros Hx. apply (outside_In _ _ _ _ O ltac:(right; right; exact Rl)). unfold Q_BATCH_BYTES. lia.
Qed.
Lemma turn0_sub : forall T L l p, In p l ->
  sub_fp [(T, T + 32); (AQ_GCACHE, AQ_GCACHE + 32); (qa L p, qa L p + 24)] (loop_W T L l).
Proof.
  intros T L l p INp x O. unfold loop_W in O. pose proof (in_qrange L l p INp) as Rp.
  apply outside_of. intros lo hi IN. cbn [In] in IN.
  destruct IN as [E|[E|[E|[]]]]; injection E as <- <-.
  - exact (outside_In _ _ _ _ O ltac:(left; reflexivity)).
  - exact (outside_In _ _ _ _ O ltac:(right; left; reflexivity)).
  - intros Hx. apply (outside_In _ _ _ _ O ltac:(right; right; exact Rp)). unfold Q_BATCH_BYTES. lia.
Qed.

(** a batch apart from a turn's footprint *)
Definition qbok (L : alayout) (RNG : footprint) (p : abatch * qbatchc) : Prop :=
  AIMG_HI <= qa L p /\ qa L p + Q_BATCH_BYTES <= ATOP /\ rng RNG (qa L p) Q_BATCH_BYTES.

Lemma qa_apart : forall L p p', qb_slot (snd p') <> qb_slot (snd p) ->
  qa L p + Q_BATCH_BYTES <= qa L p' \/ qa L p' + Q_BATCH_BYTES <= qa L p.
Proof. intros L p p' NE. unfold qa, Q_BATCH_BYTES. pose proof (qa_sep L _ _ NE). lia. Qed.

Lemma turn_apart : forall L RNG T p pl p', qbok L RNG p' -> ATOP <= T ->
  qb_slot (snd p') <> qb_slot (snd p) -> qb_slot (snd p') <> qb_slot (snd pl) ->
  disjoint_from [(T, T + 32); (AQ_GCACHE, AQ_GCACHE + 32); (qa L p, qa L p + 24); (qa L pl, qa L pl + 24)] (qa L p') Q_BATCH_BYTES.
Proof.
  intros L RNG T p pl p' (A1 & A2 & _) TA N1 N2. pose proof (qa_apart L p p' N1) as S1. pose proof (qa_apart L pl p' N2) as S2.
  unfold AIMG_HI, AQ_GCACHE, Q_BATCH_BYTES in *. cbn [disjoint_from]. lia.
Qed.
Lemma turn0_apart : forall L RNG T p p', qbok L RNG p' -> ATOP <= T -> qb_slot (snd p') <> qb_slot (snd p) ->
  disjoint_from [(T, T + 32); (AQ_GCACHE, AQ_GCACHE + 32); (qa L p, qa L p + 24)] (qa L p') Q_BATCH_BYTES.
Proof.
  intros L RNG T p p' (A1 & A2 & _) TA N1. pose proof (qa_apart L p p' N1) as S1.
  unfold AIMG_HI, AQ_GCACHE, Q_BATCH_BYTES in *. cbn [disjoint_from]. lia.
Qed.

(** the head and tail words of a list, as the cells hold them *)
Lemma qlast_cons2 : forall L q q' qs, qlast L (q :: q' :: qs) = qlast L (q' :: qs).
Proof. intros. unfold qlast, qaddrs. cbn [map]. reflexivity. Qed.
Lemma qfirst_bnd : forall L RNG l, Forall (qbok L RNG) l ->
  qfirst L (map snd l) = 0 \/ AIMG_HI <= qfirst L (map snd l) < 2^64.
Proof.
  intros L RNG [|p l] F; [left; reflexivity|]. right. inversion F as [|? ? (A1 & A2 & _) _]; subst.
  pose proof atop_range as ATR. unfold qfirst, qaddrs, qa, Q_BATCH_BYTES in *. cbn [map hd]. lia.
Qed.
Lemma qlast_bnd : forall L RNG l, Forall (qbok L RNG) l -> 0 <= qlast L (map snd l) < 2^64.
Proof.
  intros L RNG l F. induction l as [|p l IH]; [cbn; lia|]. inversion F as [|? ? (A1 & A2 & _) F']; subst.
  pose proof atop_range as ATR. unfold AIMG_HI in A1. destruct l as [|p' l'].
  - unfold qlast, qaddrs, qa, Q_BATCH_BYTES in *. cbn [map List.last]. lia.
  - cbn [map] in *. rewrite qlast_cons2. apply IH. exact F'.
Qed.
Lemma qlast_pop : forall L RNG p l, Forall (qbok L RNG) l ->
  (if qfirst L (map snd l) =? 0 then 0 else qlast L (map snd (p :: l))) = qlast L (map snd l).
Proof.
  intros L RNG p [|p' l] F; [reflexivity|]. inversion F as [|? ? (A1 & A2 & _) _]; subst.
  unfold AIMG_HI, qa in A1. unfold qfirst, qaddrs. cbn [map hd].
  destruct (Z.eqb_spec (abatch_addr L (qb_slot (snd p'))) 0); [lia|]. cbn [map]. apply qlast_cons2.
Qed.

(** the tmp list after p is appended after pl *)
Lemma abatches_appN : forall L (m : amem) (tl0 : list (abatch * qbatchc)) (pl p : abatch * qbatchc),
  abatches_to L m (map fst tl0) (map snd tl0) (qa L pl) ->
  rw_cells asegs m (qa L pl) [C8 (Z_to_bv 64 (qa L p)); C8 (Z_to_bv 64 (b_size (fst pl))); C8 (Z_to_bv 64 (b_count (fst pl)))] ->
  qpay L m pl ->
  rw_cells asegs m (qa L p) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (b_size (fst p))); C8 (Z_to_bv 64 (b_count (fst p)))] ->
  qpay L m p ->
  abatches L m (map fst ((tl0 ++ [pl]) ++ [p])) (map snd ((tl0 ++ [pl]) ++ [p])).
Proof.
  intros L m tl0 pl p AB0 LC PL HC PY. rewrite <- app_assoc. cbn [app].
  unfold abatches. rewrite !map_app. apply abatches_to_app; [rewrite !length_map; reflexivity|]. split.
  - cbn [map qaddrs hd]. fold (qa L pl). exact AB0.
  - cbn [map abatches_to qaddrs hd]. split; [exact (cells_of_qpay L m pl (qa L p) LC PL)|].
    split; [exact (cells_of_qpay L m p 0 HC PY)| exact I].
Qed.

(** ** the move loop *)
Theorem move_loop : forall (glr tl : list (abatch * qbatchc)) (L : alayout) RNG (P : machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (c0 l0 lo b2 : Z) (tk rest : list (abatch * qbatchc)),
  a0 = Z_to_bv 64 AQUAR_Q -> a1 = Z_to_bv 64 Q_MIN -> a4 = Z_to_bv 64 (Z.of_nat (length tl)) ->
  (tl <> [] -> a5 = Z_to_bv 64 (qlast L (map snd tl))) ->
  a6 = Z_to_bv 64 (Z.of_nat (length glr)) -> t0 = Z_to_bv 64 (qfirst L (map snd glr)) ->
  deq_q glr (batches_bytes (map fst glr)) Q_MIN = (tk, rest, b2) -> b2 <= Q_MIN -> Q_MIN < batches_bytes (map fst glr) ->
  aqcache L m AQ_GCACHE (map fst glr) (map snd glr) (batches_bytes (map fst glr)) ->
  rw_cells asegs m (bv_unsigned sp) [C8 (Z_to_bv 64 c0); C8 (Z_to_bv 64 (qfirst L (map snd tl))); C8 (Z_to_bv 64 l0);
                                     C8 (Z_to_bv 64 (batches_bytes (map fst tl)))] ->
  abatches L m (map fst tl) (map snd tl) ->
  Forall qok (tl ++ glr) -> List.NoDup (qslots (tl ++ glr)) -> Forall (qbok L RNG) (tl ++ glr) ->
  batches_bytes (map fst (tl ++ glr)) < 2^62 -> Z.of_nat (length (tl ++ glr)) < 2^32 ->
  0 <= c0 < 2^64 -> 0 <= l0 < 2^64 ->
  ATOP <= bv_unsigned sp -> bv_unsigned sp + 32 <= 2^64 -> rng RNG (bv_unsigned sp) 32 -> rng RNG AQ_GCACHE 32 ->
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> ATOP <= lo ->
  (forall m' t0' t1' t2' a4' a5' a6' a7',
     munch (loop_W (bv_unsigned sp) L (tl ++ glr)) m m' -> wmono asegs m m' -> mem_inv asegs m' ->
     stk asegs m' lo (bv_unsigned sp) ->
     aqcache L m' AQ_GCACHE (map fst rest) (map snd rest) b2 ->
     aqcache L m' (bv_unsigned sp) (map fst (tl ++ tk)) (map snd (tl ++ tk)) (batches_bytes (map fst (tl ++ tk))) ->
     evtF asegs RNG P (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0 a1 a2 a3 a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6)
                         F (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0x158))) fc None m' (seg_rom asegs))) ->
  evtF asegs RNG P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0xfc))) fc None m (seg_rom asegs)).
Proof.
  induction glr as [|p glr' IH]; intros tl L RNG P ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
    s8 s9 s10 s11 t3 t4 t5 t6 F fc m c0 l0 lo b2 tk rest
    EA0 EA1 EA4 EA5 EA6 ET0 DQ B2 QM AQ TC ABT OK ND QB BB LN C00 L00 SP1 SP2 RT RG MI ST LO K.
  { cbn in QM. unfold Q_MIN in QM. lia. }
  rewrite deq_q_cons in DQ by exact QM.
  assert (EGB : batches_bytes (map fst (p :: glr')) - b_size (fst p) = batches_bytes (map fst glr'))
    by (cbn [map]; rewrite batches_bytes_cons; lia).
  rewrite EGB in DQ.
  destruct (deq_q glr' (batches_bytes (map fst glr')) Q_MIN) as [[tk' rest'] b2'] eqn:DQ'.
  injection DQ as <- <- <-.
  pose proof atop_range as ATR.
  (* the facts about p and the rest of the global list *)
  pose proof OK as OK'. apply Forall_app in OK'. destruct OK' as (OKt & OKg).
  pose proof OKg as OKg0. apply Forall_cons_iff in OKg0. destruct OKg0 as (OKp & OKg').
  pose proof QB as QB'. apply Forall_app in QB'. destruct QB' as (QBt & QBg).
  pose proof QBg as QBg0. apply Forall_cons_iff in QBg0. destruct QBg0 as (QBp & QBg').
  pose proof OKp as (OKp1 & OKp2 & OKp3 & OKp4). pose proof QBp as (QBp1 & QBp2 & QBp3).
  assert (BBp : 0 <= batches_bytes (map fst glr')) by (apply bb_nonneg; exact OKg').
  assert (BBt : 0 <= batches_bytes (map fst tl)) by (apply bb_nonneg; exact OKt).
  assert (BBall : batches_bytes (map fst (tl ++ p :: glr')) = batches_bytes (map fst tl) + b_size (fst p) + batches_bytes (map fst glr'))
    by (rewrite map_app, batches_bytes_app; cbn [map]; rewrite batches_bytes_cons; lia).
  assert (LNall : length (tl ++ p :: glr') = (length tl + S (length glr'))%nat) by (rewrite length_app; reflexivity).
  pose proof AQ as (QC & ABG). unfold abatches in ABG. cbn [map abatches_to] in ABG. destruct ABG as (HPC & ABG').
  pose proof HPC as (HC & _). pose proof (qpay_of L m p _ HPC) as PYp.
  rewrite length_map in QC. replace (Z.of_nat (length (p :: glr'))) with (Z.of_nat (length glr') + 1) in QC
    by (cbn [length]; lia).
  pose proof (qlast_bnd L RNG glr' QBg') as QLg. pose proof (qlast_bnd L RNG (p :: glr') QBg) as QLpg.
  pose proof (qfirst_bnd L RNG glr' QBg') as QFg.
  assert (RB24 : rng RNG (qa L p) 24) by (eapply rng_sub; [exact QBp3| lia| unfold Q_BATCH_BYTES; lia]).
  (* the rest of the global list is apart from p *)
  assert (NEg : forall p', In p' glr' -> qb_slot (snd p') <> qb_slot (snd p))
    by (intros p' IN; apply (qslot_ne tl glr' p p' ND); apply in_or_app; right; exact IN).
  destruct tl as [|x tl1] eqn:ETL.
  - (* tmp empty *)
    cbn [app length map] in *.
    eapply (move_one_0 (qa L p) (qfirst L (map snd glr')) (qlast L (map snd (p :: glr'))) (Z.of_nat (length glr'))
              (batches_bytes (map fst (p :: glr'))) (b_size (fst p)) (b_count (fst p)) 0 0 c0 l0 0 lo RNG P).
    + exact EA0.
    + exact EA1.
    + exact EA4.
    + rewrite EA6. f_equal. cbn [length]. lia.
    + exact ET0.
    + reflexivity.
    + reflexivity.
    + cbn [length] in LN. lia.
    + unfold Q_BATCH_BYTES in OKp2. lia.
    + cbn [map] in *. rewrite batches_bytes_cons in *. lia.
    + exact QM.
    + unfold Q_BATCH in OKp3. lia.
    + exact C00.
    + exact L00.
    + lia.
    + exact QLpg.
    + destruct QFg as [E|E]; [left; exact E| right; exact E].
    + exact QBp1.
    + exact QBp2.
    + exact SP1.
    + exact SP2.
    + exact RT.
    + exact RG.
    + exact RB24.
    + exact MI.
    + exact ST.
    + exact LO.
    + exact QC.
    + exact HC.
    + exact TC.
    + (* out after one move *)
      intros KC mf t0' t1' t2' a4' a5' a6' a7' TE. destruct TE as (MUf & WMf & MIf & STf & QCf & HCf & TCf).
      rewrite (qlast_pop L RNG p glr' QBg') in QCf.
      cbn [map] in KC, QCf. rewrite EGB in KC, QCf.
      rewrite deq_q_stop in DQ' by (clear -KC; lia). injection DQ' as <- <- <-.
      apply K; [ eapply munch_weaken; [apply turn0_sub; left; reflexivity| exact MUf] | exact WMf | exact MIf | exact STf | |].
      * eapply (aqcache_pop L _ m mf p glr'); [exact MUf| exact WMf| exact (proj2 AQ)| |].
        -- rewrite Forall_forall. intros p' IN. rewrite Forall_forall in QBg'.
           exact (turn0_apart L RNG (bv_unsigned sp) p p' (QBg' p' IN) SP1 (NEg p' IN)).
        -- exact QCf.
      * replace (0 + 1) with 1 in TCf by lia. replace (0 + b_size (fst p)) with (b_size (fst p)) in TCf by lia.
        apply aqcache_app0; [exact HCf| | exact TCf].
        eapply qpay_frame; [exact MUf| exact WMf| exact PYp|]. unfold Q_BATCH_BYTES, AQ_GCACHE, AIMG_HI in *. cbn [disjoint_from]. lia.
    + (* around *)
      intros KC mf t1' t2' a7' TE. destruct TE as (MUf & WMf & MIf & STf & QCf & HCf & TCf).
      rewrite (qlast_pop L RNG p glr' QBg') in QCf. cbn [map] in KC, QCf. rewrite EGB in QCf, KC.
      assert (PYf : qpay L mf p).
      { eapply qpay_frame; [exact MUf| exact WMf| exact PYp|]. unfold Q_BATCH_BYTES, AQ_GCACHE, AIMG_HI in *. cbn [disjoint_from]. lia. }
      assert (AGf : aqcache L mf AQ_GCACHE (map fst glr') (map snd glr') (batches_bytes (map fst glr'))).
      { eapply (aqcache_pop L _ m mf p glr'); [exact MUf| exact WMf| exact (proj2 AQ)| |].
        - rewrite Forall_forall. intros p' IN. rewrite Forall_forall in QBg'.
          exact (turn0_apart L RNG (bv_unsigned sp) p p' (QBg' p' IN) SP1 (NEg p' IN)).
        - exact QCf. }
      eapply (IH [p] L RNG P).
      * exact EA0.
      * exact EA1.
      * reflexivity.
      * intros _. reflexivity.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * exact B2.
      * exact KC.
      * exact AGf.
      * replace (0 + b_size (fst p)) with (batches_bytes (map fst [p])) in TCf by (cbn; unfold batches_bytes; cbn; lia).
        exact TCf.
      * unfold abatches. cbn [map abatches_to]. split; [exact (cells_of_qpay L mf p 0 HCf PYf)| exact I].
      * cbn [app]. exact OK.
      * cbn [app]. exact ND.
      * cbn [app]. exact QB.
      * cbn [app]. exact BB.
      * cbn [app]. exact LN.
      * exact C00.
      * exact L00.
      * exact SP1.
      * exact SP2.
      * exact RT.
      * exact RG.
      * exact MIf.
      * exact STf.
      * exact LO.
      * intros m2 u0 u1 u2 v4 v5 v6 v7 MU2 WM2 MI2 ST2 AG2 AT2. cbn [app] in MU2, AT2.
        apply K; [| eapply wmono_trans; [exact WMf| exact WM2] | exact MI2 | exact ST2 | exact AG2 | exact AT2].
        eapply munch_trans; [eapply munch_weaken; [apply turn0_sub; left; reflexivity| exact MUf]| exact MU2].
  - (* tmp non-empty: tl = tl0 ++ [pl] *)
    destruct (exists_last (l := x :: tl1) ltac:(discriminate)) as (tl0 & pl & EL). rewrite EL in *. clear EL x tl1 ETL.
    unfold abatches in ABT. rewrite !map_app in ABT. apply abatches_to_app in ABT; [| rewrite !length_map; reflexivity].
    destruct ABT as (ABT0 & ABTl). cbn [map abatches_to qaddrs hd] in ABT0, ABTl. destruct ABTl as (LPC & _).
    fold (qa L pl) in ABT0. pose proof LPC as (LC & _). pose proof (qpay_of L m pl _ LPC) as PYl.
    apply Forall_app in OKt. destruct OKt as (OKt0 & OKl). apply Forall_cons_iff in OKl. destruct OKl as (OKpl & _).
    apply Forall_app in QBt. destruct QBt as (QBt0 & QBl).
    pose proof QBl as QBl0. apply Forall_cons_iff in QBl0. destruct QBl0 as (QBpl & _).
    pose proof OKpl as (OKl1 & OKl2 & OKl3 & OKl4). pose proof QBpl as (QBl1 & QBl2 & QBl3).
    assert (RL24 : rng RNG (qa L pl) 24) by (eapply rng_sub; [exact QBl3| lia| unfold Q_BATCH_BYTES; lia]).
    assert (NEpl : qb_slot (snd pl) <> qb_slot (snd p)).
    { apply (qslot_ne (tl0 ++ [pl]) glr' p pl ND). apply in_or_app. left. apply in_or_app. right. left. reflexivity. }
    assert (NEgl : forall p', In p' glr' -> qb_slot (snd p') <> qb_slot (snd pl)).
    { intros p' IN E. rewrite <- app_assoc in ND. cbn [app] in ND.
      apply (qslot_ne tl0 (p :: glr') pl p' ND); [apply in_or_app; right; right; exact IN| exact E]. }
    assert (NEt0 : forall p', In p' tl0 -> qb_slot (snd p') <> qb_slot (snd p) /\ qb_slot (snd p') <> qb_slot (snd pl)).
    { intros p' IN. split.
      - apply (qslot_ne (tl0 ++ [pl]) glr' p p' ND). apply in_or_app. left. apply in_or_app. left. exact IN.
      - rewrite <- app_assoc in ND. cbn [app] in ND. apply (qslot_ne tl0 (p :: glr') pl p' ND). apply in_or_app. left. exact IN. }
    assert (SEP : qa L p + Q_BATCH_BYTES <= qa L pl \/ qa L pl + Q_BATCH_BYTES <= qa L p)
      by (pose proof (qa_apart L p pl NEpl) as S; lia).
    assert (LT : 0 < Z.of_nat (length (tl0 ++ [pl])) < 2^32) by (rewrite LNall in LN; rewrite length_app in *; cbn [length] in *; lia).
    pose proof (qfirst_bnd L RNG (tl0 ++ [pl]) (Forall_app_2 _ _ _ QBt0 QBl)) as QFt.
    eapply (move_one_N (qa L p) (qa L pl) (qfirst L (map snd glr')) (qlast L (map snd (p :: glr'))) (Z.of_nat (length glr'))
              (batches_bytes (map fst (p :: glr'))) (b_size (fst p)) (b_count (fst p)) (b_size (fst pl)) (b_count (fst pl))
              (Z.of_nat (length (tl0 ++ [pl]))) (qfirst L (map snd (tl0 ++ [pl]))) c0 l0
              (batches_bytes (map fst (tl0 ++ [pl]))) lo RNG P).
    + exact EA0.
    + exact EA1.
    + exact EA4.
    + rewrite (EA5 ltac:(destruct tl0; discriminate)). rewrite map_app. cbn [map]. f_equal. apply qlast_app1.
    + rewrite EA6. f_equal. cbn [length]. lia.
    + exact ET0.
    + exact LT.
    + rewrite LNall in LN. lia.
    + unfold Q_BATCH_BYTES in OKp2. lia.
    + rewrite BBall in BB. cbn [map] in *. rewrite batches_bytes_cons in *. lia.
    + rewrite BBall in BB. unfold Q_BATCH_BYTES in OKp2. lia.
    + exact QM.
    + unfold Q_BATCH in OKp3. lia.
    + unfold Q_BATCH_BYTES in OKl2, OKp2. rewrite BBall in BB. rewrite map_app, batches_bytes_app in BB. cbn [map] in BB.
      rewrite batches_bytes_cons, batches_bytes_nil in BB. pose proof (bb_nonneg _ OKg'). pose proof (bb_nonneg _ OKt0). lia.
    + unfold Q_BATCH in OKl3. lia.
    + destruct QFt as [E|E]; unfold AIMG_HI in E; lia.
    + exact C00.
    + exact L00.
    + exact QLpg.
    + destruct QFg as [E|E]; [left; exact E| right; exact E].
    + exact QBp1.
    + exact QBp2.
    + exact QBl1.
    + exact QBl2.
    + exact SEP.
    + exact SP1.
    + exact SP2.
    + exact RT.
    + exact RG.
    + exact RB24.
    + exact RL24.
    + exact MI.
    + exact ST.
    + exact LO.
    + exact QC.
    + exact HC.
    + exact LC.
    + exact TC.
    + (* out *)
      intros KC mf t0' t1' t2' a4' a5' a6' a7' TE. destruct TE as (MUf & WMf & MIf & STf & QCf & HCf & LCf & TCf).
      rewrite deq_q_stop in DQ' by (rewrite <- EGB; clear -KC; lia). injection DQ' as <- <- <-.
      rewrite (qlast_pop L RNG p glr' QBg') in QCf. rewrite EGB in QCf.
      apply K; [ eapply munch_weaken; [apply turn_sub; apply in_or_app; [right; left; reflexivity| left; apply in_or_app; right; left; reflexivity] | exact MUf]
               | exact WMf | exact MIf | exact STf | |].
      * eapply (aqcache_pop L _ m mf p glr'); [exact MUf| exact WMf| exact (proj2 AQ)| |].
        -- rewrite Forall_forall. intros p' IN. rewrite Forall_forall in QBg'.
           exact (turn_apart L RNG (bv_unsigned sp) p pl p' (QBg' p' IN) SP1 (NEg p' IN) (NEgl p' IN)).
        -- exact QCf.
      * rewrite <- app_assoc. cbn [app].
        apply aqcache_appN; [| exact LCf | | exact HCf | |].
        -- eapply abatches_to_frame; [exact MUf| exact WMf| exact ABT0|]. apply frame_list.
           rewrite Forall_forall. intros p' IN. rewrite Forall_forall in QBt0.
           destruct (NEt0 p' IN) as (N1 & N2). exact (turn_apart L RNG (bv_unsigned sp) p pl p' (QBt0 p' IN) SP1 N1 N2).
        -- eapply qpay_frame; [exact MUf| exact WMf| exact PYl|]. unfold Q_BATCH_BYTES, AQ_GCACHE, AIMG_HI in *.
           cbn [disjoint_from]. lia.
        -- eapply qpay_frame; [exact MUf| exact WMf| exact PYp|]. unfold Q_BATCH_BYTES, AQ_GCACHE, AIMG_HI in *.
           cbn [disjoint_from]. lia.
        -- replace (Z.of_nat (length (tl0 ++ [pl; p]))) with (Z.of_nat (length (tl0 ++ [pl])) + 1)
             by (rewrite !length_app; cbn [length]; lia). exact TCf.
    + (* around *)
      intros KC mf t1' t2' a7' TE. destruct TE as (MUf & WMf & MIf & STf & QCf & HCf & LCf & TCf).
      rewrite (qlast_pop L RNG p glr' QBg') in QCf. rewrite EGB in QCf, KC.
      assert (PYf : qpay L mf p).
      { eapply qpay_frame; [exact MUf| exact WMf| exact PYp|]. unfold Q_BATCH_BYTES, AQ_GCACHE, AIMG_HI in *. cbn [disjoint_from]. lia. }
      assert (PLf : qpay L mf pl).
      { eapply qpay_frame; [exact MUf| exact WMf| exact PYl|]. unfold Q_BATCH_BYTES, AQ_GCACHE, AIMG_HI in *. cbn [disjoint_from]. lia. }
      assert (AGf : aqcache L mf AQ_GCACHE (map fst glr') (map snd glr') (batches_bytes (map fst glr'))).
      { eapply (aqcache_pop L _ m mf p glr'); [exact MUf| exact WMf| exact (proj2 AQ)| |].
        - rewrite Forall_forall. intros p' IN. rewrite Forall_forall in QBg'.
          exact (turn_apart L RNG (bv_unsigned sp) p pl p' (QBg' p' IN) SP1 (NEg p' IN) (NEgl p' IN)).
        - exact QCf. }
      assert (ABf : abatches L mf (map fst ((tl0 ++ [pl]) ++ [p])) (map snd ((tl0 ++ [pl]) ++ [p]))).
      { apply abatches_appN; [| exact LCf| exact PLf| exact HCf| exact PYf].
        eapply abatches_to_frame; [exact MUf| exact WMf| exact ABT0|]. apply frame_list.
        rewrite Forall_forall. intros p' IN. rewrite Forall_forall in QBt0.
        destruct (NEt0 p' IN) as (N1 & N2). exact (turn_apart L RNG (bv_unsigned sp) p pl p' (QBt0 p' IN) SP1 N1 N2). }
      assert (ELT : (tl0 ++ [pl]) ++ [p] ++ glr' = (tl0 ++ [pl]) ++ p :: glr') by reflexivity.
      eapply (IH ((tl0 ++ [pl]) ++ [p]) L RNG P).
      * exact EA0.
      * exact EA1.
      * f_equal. rewrite (length_app (tl0 ++ [pl]) [p]). cbn [length]. lia.
      * intros _. f_equal. rewrite map_app. cbn [map]. symmetry. apply qlast_app1.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * exact B2.
      * exact KC.
      * exact AGf.
      * rewrite (map_app snd (tl0 ++ [pl]) [p]), (qfirst_app L (map snd (tl0 ++ [pl]))) by (rewrite map_app; destruct tl0; discriminate).
        rewrite (map_app fst (tl0 ++ [pl]) [p]), batches_bytes_app. cbn [map]. rewrite batches_bytes_cons, batches_bytes_nil, Z.add_0_r.
        exact TCf.
      * exact ABf.
      * rewrite <- app_assoc. exact OK.
      * rewrite <- app_assoc. exact ND.
      * rewrite <- app_assoc. exact QB.
      * rewrite <- app_assoc. exact BB.
      * rewrite <- app_assoc. exact LN.
      * exact C00.
      * exact L00.
      * exact SP1.
      * exact SP2.
      * exact RT.
      * exact RG.
      * exact MIf.
      * exact STf.
      * exact LO.
      * intros m2 u0 u1 u2 v4 v5 v6 v7 MU2 WM2 MI2 ST2 AG2 AT2. rewrite <- app_assoc in MU2, AT2. cbn [app] in MU2, AT2.
        apply K; [| eapply wmono_trans; [exact WMf| exact WM2] | exact MI2 | exact ST2 | exact AG2 | exact AT2].
        eapply munch_trans; [eapply munch_weaken; [| exact MUf]| exact MU2].
        apply turn_sub; apply in_or_app; [right; left; reflexivity| left; apply in_or_app; right; left; reflexivity].
Qed.

End CANSEC1.
