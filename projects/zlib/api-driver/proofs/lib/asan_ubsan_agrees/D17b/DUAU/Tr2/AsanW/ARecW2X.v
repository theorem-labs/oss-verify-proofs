(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ARecW2X.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                              (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                           (                     , bundle W5-recw2 of                           ; api r2          ASAN,
   pin         , lps         ): D17b/DUA/Tr2/AsanW/ARecW2X.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARecW2X
   = the r2 port of         D17b/AsanW/ARecW2X.v (replay 0) by           's relabel_a1 + repath_a1 (symbol plus offset; module
   moves D17b.AsanW -> D17b.DUA.Tr2.AsanW etc.); decimal pre-pass                    first (11-15 image addresses written in decimal -> hex, powers of two kept as sizes), so relabel_a1 names them: __asan::instance + 0x2d8 / 0x370 / 0x378, Quarantine::Recycle + 0xa8 / 0xbc / 0x170, DoRecycle; declines_a1 after: none. Names and statements are the 11-15 ones.
   r2 edits after the base: the relabel sums (AddrAU.X + 0xNN) wrapped as (addr! (..)) for the walk steps (+ Require Import AddrEval;                     ); r2 AQConst names AQUAR_Q / AQ_MUTEX / AQ_GCACHE by symbol sums, so a Local Ltac aqlit_w5 puts each back as its addr! literal after the unfolds (                 ); speed (   ): do 11 step split into do 6 / do 5. *)
(* reloc14 f17b20f791f0e395dd221c9ca953f22d *)
(*            (W2, Quarantine::Recycle;          ): Recycle's machine part ([a1115] on set 16) to DoRecycle's entry,
   with W3 (ARecycleS.merge_stmtA) as a Section hypothesis: the frame, tmp zeroed, the cache mutex taken, the CHECK,
   the overhead rule, MergeBatches (merge path), then ARecW2U.rec_mid. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr InitMem ITree Nodes MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg ABase AQConst ABytes AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit AKit2 AKitQ ARep ARepQ ARepFrame ARepQP ARecycleS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARecW2S ARecW2L ARecW2M ARecW2N ARecW2U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*                (r2): AQConst's quarantine words are symbol sums (AQUAR_Q = __asan::instance + 0x2d8, AQ_MUTEX = + 0x370,
   AQ_GCACHE = + 0x378); a walk step needs the literal, so after unfolding them each sum is put back as its addr! literal *)
Local Ltac aqlit_w5 :=
  try change (AddrAU.d__ZN6__asanL8instanceE + 0x2d8) with (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2d8)) in *;
  try change (AddrAU.d__ZN6__asanL8instanceE + 0x370) with (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)) in *;
  try change (AddrAU.d__ZN6__asanL8instanceE + 0x378) with (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)) in *.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.

Lemma map_fst_combineX : forall {A B} (l1 : list A) (l2 : list B), length l1 = length l2 -> map fst (combine l1 l2) = l1.
Proof. intros A B l1. induction l1 as [|x l1 IH]; intros [|y l2] E; cbn in *; try discriminate; [reflexivity|]. f_equal. apply IH. lia. Qed.
Lemma map_snd_combineX : forall {A B} (l1 : list A) (l2 : list B), length l1 = length l2 -> map snd (combine l1 l2) = l2.
Proof. intros A B l1. induction l1 as [|x l1 IH]; intros [|y l2] E; cbn in *; try discriminate; [reflexivity|]. f_equal. apply IH. lia. Qed.

(** qbok reads only the slot *)
Lemma qbok_slots : forall L RNG (l1 l2 : list (abatch * qbatchc)), Forall (qbok L RNG) l1 -> Permutation (qslots l2) (qslots l1) ->
  Forall (qbok L RNG) l2.
Proof.
  intros L RNG l1 l2 F P. rewrite Forall_forall in F |- *. intros p IN.
  assert (INs : In (qb_slot (snd p)) (qslots l1)).
  { eapply Permutation_in; [exact P|]. unfold qslots. apply in_map_iff. exists p. split; [reflexivity| exact IN]. }
  unfold qslots in INs. apply in_map_iff in INs. destruct INs as (p' & E & IN'). specialize (F p' IN').
  unfold qbok, qa in *. rewrite <- E. exact F.
Qed.

(** a footprint whose every nonempty range lies inside one of another's *)
Lemma sub_fp_cover : forall (W1 W2 : list (Z * Z)),
  (forall lo hi, In (lo, hi) W1 -> lo < hi -> exists lo' hi', In (lo', hi') W2 /\ lo' <= lo /\ hi <= hi') -> sub_fp W1 W2.
Proof.
  intros W1 W2 H x O. apply outside_of. intros lo hi IN Hx.
  destruct (H lo hi IN ltac:(lia)) as (lo' & hi' & IN' & L1 & L2).
  apply (outside_In _ _ _ _ O IN'). lia.
Qed.

(** a batch range of a list whose slots are a permutation of another's *)
Lemma qrange_perm_in : forall L (l1 l2 : list (abatch * qbatchc)) lo hi, Permutation (qslots l1) (qslots l2) ->
  In (lo, hi) (qrange L l1) -> In (lo, hi) (qrange L l2).
Proof.
  intros L l1 l2 lo hi P IN. unfold qrange in *. apply in_map_iff in IN. destruct IN as (p & E & INp).
  assert (INs : In (qb_slot (snd p)) (qslots l2)).
  { eapply Permutation_in; [exact P|]. unfold qslots. apply in_map_iff. exists p. split; [reflexivity| exact INp]. }
  unfold qslots in INs. apply in_map_iff in INs. destruct INs as (p' & E' & INp').
  apply in_map_iff. exists p'. split; [| exact INp']. rewrite <- E. unfold qa. rewrite E'. reflexivity.
Qed.

(** a list's batch facts, read slot by slot *)
Lemma qbok_qs : forall L RNG (bs : list abatch) (qs : list qbatchc) (R : qbatchc -> Prop),
  length bs = length qs -> Forall (qbok L RNG) (combine bs qs) ->
  (forall q, AIMG_HI <= abatch_addr L (qb_slot q) -> abatch_addr L (qb_slot q) + Q_BATCH_BYTES <= ATOP ->
             rng RNG (abatch_addr L (qb_slot q)) Q_BATCH_BYTES -> R q) ->
  Forall R qs.
Proof.
  intros L RNG bs qs R LEN QB HR. rewrite <- (map_snd_combineX bs qs LEN). apply Forall_map.
  eapply Forall_impl; [| exact QB]. intros p (A1 & A2 & A3). apply HR; assumption.
Qed.

(** MergeBatches' batch ranges are the list's *)
Lemma qrange_combine : forall L (bs : list abatch) (qs : list qbatchc), length bs = length qs ->
  qrange L (combine bs qs) = map (fun q => (abatch_addr L (qb_slot q), abatch_addr L (qb_slot q) + Q_BATCH_BYTES)) qs.
Proof.
  intros L bs qs LEN. rewrite <- (map_snd_combineX bs qs LEN) at 2. unfold qrange. rewrite map_map. reflexivity.
Qed.

Section W2M.
Hypothesis MERGE : merge_stmtA.

Theorem rec_machine : forall (bs : list abatch) (qs : list qbatchc) (L : alayout) RNG (P : machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo exb b2 : Z) (gl ex tk rest : list (abatch * qbatchc)),
  a0 = Z_to_bv 64 AQUAR_Q -> a1 = Z_to_bv 64 Q_MIN ->
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - REC_STK -> mem_inv asegs m ->
  rw_cells asegs m AQ_MUTEX [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  aqcache L m AQ_GCACHE bs qs (batches_bytes bs) -> length bs = length qs ->
  Forall qok (combine bs qs) -> List.NoDup (qslots (combine bs qs)) -> Forall (qbok L RNG) (combine bs qs) ->
  Forall (fun q => 0 <= qb_slot q) qs ->
  batches_bytes bs <= 2 * Q_MAX + Q_CACHE + Q_BATCH_BYTES -> Z.of_nat (length bs) < 2^32 ->
  Q_BATCH_BYTES * Z.of_nat (length bs) <= batches_bytes bs ->
  (gl, ex, exb) = (if (Q_BATCH_BYTES * Z.of_nat (length bs) <? batches_bytes bs)
                       && (batches_bytes bs * 100 <? Q_BATCH_BYTES * Z.of_nat (length bs) * 200)
                   then match combine bs qs with [] => ([], [], 0) | c :: r => merge_bq c r end
                   else (combine bs qs, [], 0)) ->
  deq_q gl (batches_bytes (map fst gl)) Q_MIN = (tk, rest, b2) -> b2 <= Q_MIN ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG AQUAR_Q 0xc0 ->
  (forall mm t0' t1' t2' s0' s1' s2' s3' s4' a4' a5' a6' a7' t3' t4' t5' t6',
     munch ((bv_unsigned sp - REC_STK, bv_unsigned sp) :: (AQ_MUTEX, AQ_MUTEX + 4) :: (AQ_GCACHE, AQ_GCACHE + 32)
            :: qrange L (combine bs qs)) m mm ->
     wmono asegs m mm -> mem_inv asegs mm -> stk asegs mm lo (bv_unsigned sp + -80) ->
     rw_cells asegs mm (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     rw_cells asegs mm AQ_MUTEX [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
     aqcache L mm AQ_GCACHE (map fst rest) (map snd rest) b2 ->
     aqcache L mm (bv_unsigned sp + -80) (map fst (ex ++ tk)) (map snd (ex ++ tk)) (batches_bytes (map fst (ex ++ tk))) ->
     evtF asegs RNG P (MS (mkR (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0x170))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' s0' s1'
                              (Z_to_bv 64 AQUAR_Q) (Z_to_bv 64 (bv_unsigned sp + -80)) a2 a3 a4' a5' a6' a7' s2' s3' s4'
                              s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                         F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_) fc None mm (seg_rom asegs))) ->
  evtF asegs RNG P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 A_RECYCLE) fc None m (seg_rom asegs)).
Proof.
  intros until rest. intros EA0 EA1 ST CEIL LO MI MX AG LEN OK ND QB QS0 BBM LN CHK MDL DQ B2 RSTK RQ K.
  subst a0 a1. unfold Q_MAX, Q_CACHE, Q_BATCH_BYTES in BBM.
  assert (BB : batches_bytes bs < 2^62) by lia.
  pose proof atop_range as ATR. word_range sp SPR.
  assert (ELN : length (combine bs qs) = length bs) by (rewrite length_combine, LEN, Nat.min_id; reflexivity).
  assert (EF : map fst (combine bs qs) = bs) by (apply map_fst_combineX; exact LEN).
  assert (ES : map snd (combine bs qs) = qs) by (apply map_snd_combineX; exact LEN).
  pose proof (bb_nonneg _ OK) as BB0. rewrite EF in BB0.
  pose proof (qfirst_bnd L RNG _ QB) as QF0. pose proof (qlast_bnd L RNG _ QB) as QL0. rewrite ES in QF0, QL0.
  pose proof AG as (QC & ABG). rewrite LEN in QC.
  unfold REC_STK, DORC_STK in LO.
  (* the batches are apart from the frame and the quarantine object *)
  assert (DB : forall (W : list (Z * Z)), Forall (fun iv => snd iv <= AIMG_HI \/ ATOP <= fst iv) W ->
            forall q, In q qs -> disjoint_from W (abatch_addr L (qb_slot q)) Q_BATCH_BYTES).
  { intros W HW q IN. rewrite <- ES in IN. apply in_map_iff in IN. destruct IN as (p & <- & INp).
    rewrite Forall_forall in QB. destruct (QB p INp) as (A1 & A2 & _). unfold qa in A1, A2.
    apply ARepQP.disjoint_from_Forall. eapply Forall_impl; [| exact HW]. intros iv Hiv. cbn beta in Hiv |- *. lia. }
  unfold AQUAR_Q, AQ_MUTEX, AQ_GCACHE, Q_MIN in *. aqlit_w5.
  pose proof (munch_refl [(bv_unsigned sp - 4336, bv_unsigned sp); ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)) + 4); ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)) + 32)] m) as MUw.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)) + 4)] m) as MUn.
  pose proof (wmono_refl asegs m) as WM.
  box AG. box ABG. box K. box DB. box MDL. box DQ. box OK. box ND. box QB. box QS0.
  carve_frame 80%nat ST.
  do 6 step. do 5 step.                   (* the frame, the saved registers, tmp := 0 (r2: two sentences,    ) *)
  step. step. step. step.                 (* a4 := a0+152; a5 := 255; a6 := a4 & -4; a7 := 1 *)
  apply (rw_C1x4_to_C4 _ _ 0 1 ltac:(lia) ltac:(lia)) in MX.
  amo_step. lits.                         (* lr.w.aq t0,(a6) *)
  do 4 zstep.                             (* t1 := ((t0 ^ 1) & 255) ^ t0 *)
  amo_step.                               (* sc.w t1,t1,(a6) *)
  step. if_lit.                           (* bnez t1 *)
  zstep. step. if_lit.                    (* zext.b a5,t0; bnez a5 *)
  step. step. step.                       (* ld a5,184(a0); ld a6,160(a0); sll a4,a6,13 *)
  step. if_cases K0; zify_cond K0.        (* bltu a5,a4: CHECK *)
  { exfalso. rewrite Z.shiftl_mul_pow2 in K0 by lia. rewrite <- LEN in K0. rewrite land_ones_r in K0 by lia.
    unfold Q_BATCH_BYTES in CHK. lia. }
  (* the frame as tmp and the saved words *)
  match goal with FR : rw_cells _ ?mm (bv_unsigned sp + -80) _ |- _ =>
    change [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
      with ([C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ++ [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) in FR;
    apply Stdio_pure.rw_cells_app in FR; destruct FR as (TZ & SV) end.
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SV.
  replace (bv_unsigned sp + -80 + Z.of_nat 32) with (bv_unsigned sp + -48) in SV by lia.
  (* facts at the decision point, for both ways *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m0 _) =>
    assert (AG0 : aqcache L m0 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)) bs qs (batches_bytes bs))
      by (unbox AG; unbox DB; eapply aqcache_frame; [exact MUn| exact WM| exact AG| cbn [disjoint_from]; lia|];
          apply DB; apply Forall_cons; [cbn [fst snd]; lia|]; apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI; lia|];
          apply Forall_nil) end.
  unbox OK. unbox ND. unbox QB. unbox QS0. unbox DQ.
  assert (RT0 : rng RNG (bv_unsigned sp + -80) 32) by (eapply rng_sub; [exact RSTK| lia| lia]).
  assert (RG0 : rng RNG (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)) 32) by (eapply rng_sub; [exact RQ| lia| lia]).
  assert (RM0 : rng RNG (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)) 4) by (eapply rng_sub; [exact RQ| lia| lia]).
  (* the batch ranges are apart from the frame's saved words *)
  assert (SVB : forall (l : list (abatch * qbatchc)), Forall (qbok L RNG) l ->
            Forall (fun iv => bv_unsigned sp + -48 + 48 <= fst iv \/ snd iv <= bv_unsigned sp + -48) (qrange L l)).
  { intros l Fl. apply Forall_forall. intros iv IN. unfold qrange in IN. apply in_map_iff in IN. destruct IN as (p & <- & INp).
    rewrite Forall_forall in Fl. destruct (Fl p INp) as (A1 & A2 & _). cbn [fst snd]. lia. }
  (* the no-merge way: [a1115] with gl = the global list, ex = [] *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m0 _) =>
  assert (KN : forall v0 v1 v2 v4 v5 v7,
      (Q_BATCH_BYTES * Z.of_nat (length bs) <? batches_bytes bs)
        && (batches_bytes bs * 100 <? Q_BATCH_BYTES * Z.of_nat (length bs) * 200) = false ->
      evtF asegs RNG P (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp v0 v1 v2 s0 s1 (Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2d8)))
                               (Z_to_bv 64 241591905) a2 a3 v4 v5 (Z_to_bv 64 (Z.of_nat (length qs))) v7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0xbc))) fc None m0 (seg_rom asegs)))
  end.
  { intros v0 v1 v2 v4 v5 v7 DEC. unbox MDL. rewrite DEC in MDL. injection MDL as -> -> ->.
    name_sp sp (-80).
    eapply (rec_mid (combine bs qs) [] L RNG P).
    - reflexivity.
    - reflexivity.
    - rewrite ELN, LEN. reflexivity.
    - exact DQ.
    - exact B2.
    - rewrite EF, ES. exact AG0.
    - rewrite Hsp. split; [exact TZ| exact I].
    - exact MX.
    - exact OK.
    - exact ND.
    - exact QB.
    - cbn [app]. rewrite EF. exact BB.
    - cbn [app]. rewrite ELN. exact LN.
    - rewrite Hsp. lia.
    - rewrite Hsp. lia.
    - rewrite Hsp. exact RT0.
    - exact RG0.
    - exact RM0.
    - assumption.
    - rewrite Hsp. exact ST.
    - exact CEIL.
    - intros mm u0 u1 u2 u4 u5 u6 u7 MUm WMm MIm STm MXm AGm ATm. unbox K.
      rewrite Hsp in MUm, STm, ATm. cbn [app] in MUm, ATm.
      match goal with E : ?v = Z_to_bv 64 (bv_unsigned sp + -80) |- _ => subst v end.
      eapply evtF_eq; [| eapply K].
      + cbv delta [mkR]; reflexivity.
      + eapply munch_trans; [eapply munch_weaken; [| exact MUw]| eapply munch_weaken; [| exact MUm]].
        * apply sub_fp_cover. intros lo1 hi1 IN NE. cbn [In] in IN. unfold REC_STK, DORC_STK.
          destruct IN as [E|[E|[E|[]]]]; injection E as <- <-.
          -- exists (bv_unsigned sp - (128 + (112 + 4096))), (bv_unsigned sp). split; [left; reflexivity| lia].
          -- exists (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)), ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)) + 4). split; [right; left; reflexivity| lia].
          -- exists (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)), ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)) + 32). split; [right; right; left; reflexivity| lia].
        * apply sub_fp_cover. intros lo1 hi1 IN NE. unfold loop_W in IN. cbn [In] in IN. unfold REC_STK, DORC_STK.
          unfold AQ_MUTEX, AQ_GCACHE in IN.
          destruct IN as [E|[E|[E|IN]]]; try (injection E as <- <-).
          -- exists (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)), ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)) + 4). split; [right; left; reflexivity| lia].
          -- exists (bv_unsigned sp - (128 + (112 + 4096))), (bv_unsigned sp). split; [left; reflexivity| lia].
          -- exists (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)), ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)) + 32). split; [right; right; left; reflexivity| lia].
          -- exists lo1, hi1. split; [right; right; right; exact IN| lia].
      + eapply wmono_trans; [exact WM| exact WMm].
      + exact MIm.
      + exact STm.
      + eapply cells_frame; [exact SV| exact MUm| exact WMm|]. unfold loop_W, AQ_MUTEX, AQ_GCACHE.
        apply ARepQP.disjoint_from_Forall. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
        apply Forall_cons; [cbn [fst snd]; lia|]. apply Forall_cons; [cbn [fst snd]; lia|].
        apply Forall_cons; [cbn [fst snd]; lia|].
        eapply Forall_impl; [| exact (SVB _ QB)]. intros iv Hiv. cbv beta in Hiv |- *. lia.
      + exact MXm.
      + exact AGm.
      + exact ATm. }
  step. if_cases K1; zify_cond K1.        (* bgeu a4,a5: overhead >= size, no merge *)
  { eapply evtF_eq; [| eapply KN]; [cbv delta [mkR]; reflexivity|].
    apply andb_false_intro1. apply Z.ltb_ge. rewrite Z.shiftl_mul_pow2 in K1 by lia. rewrite land_ones_r in K1 by lia.
    rewrite <- LEN in K1. unfold Q_BATCH_BYTES. lia. }
  step. step. step. step.                 (* lui a4,0x190; li a7,100; mul a4,a6,a4; mul a5,a5,a7 *)
  step. if_cases K2; zify_cond K2.        (* bgeu a5,a4: size * 100 >= overhead * 200, no merge *)
  { eapply evtF_eq; [| eapply KN]; [cbv delta [mkR]; reflexivity|].
    apply andb_false_intro2. apply Z.ltb_ge. rewrite !land_ones_r in K2 by lia.
    rewrite <- LEN in K2. unfold Q_BATCH_BYTES. lia. }
  (* the merge way: MergeBatches(&cache_, &tmp) *)
  assert (DEC : (Q_BATCH_BYTES * Z.of_nat (length bs) <? batches_bytes bs)
                && (batches_bytes bs * 100 <? Q_BATCH_BYTES * Z.of_nat (length bs) * 200) = true).
  { apply andb_true_intro. split; apply Z.ltb_lt.
    - rewrite Z.shiftl_mul_pow2 in K1 by lia. rewrite land_ones_r in K1 by lia. rewrite <- LEN in K1.
      unfold Q_BATCH_BYTES. lia.
    - rewrite !land_ones_r in K2 by lia. rewrite <- LEN in K2. unfold Q_BATCH_BYTES. lia. }
  clear KN.
  do 7 step.                              (* s0 := a0+160; s1 := a1; a1 := sp; s2 := a0; a0 := s0; s3 := a3; s4 := a2 *)
  step.                                   (* jal MergeBatches *)
  name_sp sp (-80).
  eapply evtF_cut.
  { eapply (MERGE L RNG bs qs (batches_bytes bs) (bv_unsigned sp0) lo m0).
    - exact CEIL.
    - eapply qbok_qs; [exact LEN| exact QB|]. intros q A1 A2 _. cbv beta. split; assumption.
    - lia.
    - exact AG0.
    - rewrite <- EF. apply Forall_map. eapply Forall_impl; [| exact OK]. intros p Hp. unfold qok in Hp. cbv beta. tauto.
    - rewrite <- ES. rewrite map_map. exact ND.
    - exact QS0.
    - rewrite Hsp. exact TZ.
    - lia.
    - exact MI.
    - rewrite Hsp. exact ST.
    - unfold MERGE_STK. lia.
    - reflexivity.
    - rewrite Hsp. exact Esp.
    - eapply rng_sub; [exact RSTK| lia| lia].
    - exact RG0.
    - rewrite Hsp. exact RT0.
    - eapply qbok_qs; [exact LEN| exact QB|]. intros q _ _ A3. exact A3. }
  intros ms' PO. unfold merge_post in PO.
  destruct PO as (t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m1 & gl' & ex' & exb'
                  & -> & MB & MU1 & WM1 & MI1 & ST1 & AGg & AGt).
  replace (ret_pc (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0xa8)))) with (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0xa8))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
  rewrite Hsp in MU1.
  (* MergeBatches' lists are the model's *)
  assert (EG : gl' = gl /\ ex' = ex /\ exb' = exb).
  { unbox MDL. rewrite DEC in MDL. revert MB MDL. destruct (combine bs qs) as [|c r]; intros MB MDL.
    - destruct MB as (-> & -> & ->). injection MDL as -> -> ->. auto.
    - rewrite MB in MDL. injection MDL as -> -> ->. auto. }
  destruct EG as (-> & -> & ->).
  assert (INV : batches_bytes (map fst gl) + exb = batches_bytes (map fst (combine bs qs))
                /\ exb = batches_bytes (map fst ex)
                /\ Permutation (qslots (gl ++ ex)) (qslots (combine bs qs)) /\ Forall qok (gl ++ ex)).
  { unbox MDL. rewrite DEC in MDL. revert MDL OK. destruct (combine bs qs) as [|c r]; intros MDL OKc.
    - injection MDL as -> -> ->. split; [lia|]. split; [reflexivity|]. split; [apply Permutation_refl| apply Forall_nil].
    - apply Forall_cons_iff in OKc. destruct OKc as (OKc & OKr).
      pose proof (merge_bq_inv r c OKc OKr) as MV. rewrite <- MDL in MV.
      destruct MV as (E1 & E2 & E3 & _ & _ & E6).
      split; [rewrite E1; reflexivity|]. split; [exact E2|]. split; [exact E3| exact E6]. }
  rewrite EF in INV. destruct INV as (INV1 & INV2 & INV3 & INV4).
  assert (PEX : Permutation (qslots (ex ++ gl)) (qslots (combine bs qs))).
  { rewrite qslots_app. eapply Permutation_trans; [apply Permutation_app_comm|]. rewrite <- qslots_app. exact INV3. }
  assert (QBx : Forall (qbok L RNG) (ex ++ gl)) by (eapply qbok_slots; [exact QB| exact PEX]).
  (* the saved words and the mutex across MergeBatches *)
  assert (SV1 : rw_cells asegs m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { eapply cells_frame; [exact SV| exact MU1| exact WM1|]. apply ARepQP.disjoint_from_Forall.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. unfold MERGE_STK, AQ_GCACHE.
    apply Forall_cons; [cbn [fst snd]; lia|]. apply Forall_cons; [cbn [fst snd]; lia|].
    apply Forall_cons; [cbn [fst snd]; lia|].
    apply Forall_map. eapply qbok_qs; [exact LEN| exact QB|]. intros q A1 A2 _. cbv beta. cbn [fst snd].
    unfold Q_BATCH_BYTES in *. lia. }
  assert (MX1 : rw_cells asegs m1 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)) [C4 (Z_to_bv 64 257)]).
  { eapply cells_frame; [exact MX| exact MU1| exact WM1|]. apply ARepQP.disjoint_from_Forall.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. unfold MERGE_STK, AQ_GCACHE.
    apply Forall_cons; [cbn [fst snd]; lia|]. apply Forall_cons; [cbn [fst snd]; lia|].
    apply Forall_cons; [cbn [fst snd]; lia|].
    apply Forall_map. eapply qbok_qs; [exact LEN| exact QB|]. intros q A1 A2 _. cbv beta. cbn [fst snd].
    unfold AIMG_HI in A1. lia. }
  pose proof AGg as (QCg & ABGg). unfold AQ_GCACHE in QCg. aqlit_w5. clear QC.
  do 4 step.                              (* a1 := s1; a0 := s2; a2 := s4; a3 := s3 *)
  step.                                   (* ld a6,0(s0) *)
  eapply (rec_mid gl ex L RNG P).
  - reflexivity.
  - reflexivity.
  - rewrite length_map. reflexivity.
  - exact DQ.
  - exact B2.
  - replace (batches_bytes (map fst gl)) with (batches_bytes bs - exb) by lia. exact AGg.
  - rewrite <- INV2. exact AGt.
  - exact MX1.
  - apply Forall_app in INV4. apply Forall_app. tauto.
  - eapply Permutation_NoDup; [apply Permutation_sym; exact PEX| exact ND].
  - exact QBx.
  - rewrite map_app, ARepQP.batches_bytes_app. lia.
  - pose proof (Permutation_length PEX) as PL. unfold qslots in PL. rewrite !length_map in PL. rewrite PL, ELN. exact LN.
  - lia.
  - lia.
  - rewrite Hsp. exact RT0.
  - exact RG0.
  - exact RM0.
  - exact MI1.
  - exact ST1.
  - exact CEIL.
  - intros mm u0 u1 u2 u4 u5 u6 u7 MUm WMm MIm STm MXm AGm ATm. unbox K.
    rewrite Hsp in MUm, STm, ATm.
    match goal with E : ?v = Z_to_bv 64 (bv_unsigned sp + -80) |- _ => subst v end.
    eapply evtF_eq; [| eapply K].
    + cbv delta [mkR]; reflexivity.
    + eapply munch_trans; [eapply munch_weaken; [| exact MUw]|
        eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MUm]]].
      * apply sub_fp_cover. intros lo1 hi1 IN NE. cbn [In] in IN. unfold REC_STK, DORC_STK.
        destruct IN as [E|[E|[E|[]]]]; injection E as <- <-.
        -- exists (bv_unsigned sp - (128 + (112 + 4096))), (bv_unsigned sp). split; [left; reflexivity| lia].
        -- exists (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)), ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)) + 4). split; [right; left; reflexivity| lia].
        -- exists (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)), ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)) + 32). split; [right; right; left; reflexivity| lia].
      * apply sub_fp_cover. intros lo1 hi1 IN NE. cbn [In] in IN. unfold REC_STK, DORC_STK.
        unfold MERGE_STK, AQ_GCACHE in IN.
        destruct IN as [E|[E|[E|IN]]]; try (injection E as <- <-).
        -- exists (bv_unsigned sp - (128 + (112 + 4096))), (bv_unsigned sp). split; [left; reflexivity| lia].
        -- exists (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)), ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)) + 32). split; [right; right; left; reflexivity| lia].
        -- exists (bv_unsigned sp - (128 + (112 + 4096))), (bv_unsigned sp). split; [left; reflexivity| lia].
        -- exists lo1, hi1. split; [right; right; right; rewrite qrange_combine by exact LEN; exact IN| lia].
      * apply sub_fp_cover. intros lo1 hi1 IN NE. unfold loop_W in IN. cbn [In] in IN. unfold REC_STK, DORC_STK.
        unfold AQ_MUTEX, AQ_GCACHE in IN.
        destruct IN as [E|[E|[E|IN]]]; try (injection E as <- <-).
        -- exists (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)), ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)) + 4). split; [right; left; reflexivity| lia].
        -- exists (bv_unsigned sp - (128 + (112 + 4096))), (bv_unsigned sp). split; [left; reflexivity| lia].
        -- exists (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)), ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)) + 32). split; [right; right; left; reflexivity| lia].
        -- exists lo1, hi1. split; [right; right; right; eapply qrange_perm_in; [exact PEX| exact IN]| lia].
    + eapply wmono_trans; [exact WM| eapply wmono_trans; [exact WM1| exact WMm]].
    + exact MIm.
    + exact STm.
    + eapply cells_frame; [exact SV1| exact MUm| exact WMm|]. unfold loop_W, AQ_MUTEX, AQ_GCACHE.
      apply ARepQP.disjoint_from_Forall. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
      apply Forall_cons; [cbn [fst snd]; lia|]. apply Forall_cons; [cbn [fst snd]; lia|].
      apply Forall_cons; [cbn [fst snd]; lia|].
      eapply Forall_impl; [| exact (SVB _ QBx)]. intros iv Hiv. cbv beta in Hiv |- *. lia.
    + exact MXm.
    + exact AGm.
    + exact ATm.
Qed.

End W2M.
End CANSEC1.
