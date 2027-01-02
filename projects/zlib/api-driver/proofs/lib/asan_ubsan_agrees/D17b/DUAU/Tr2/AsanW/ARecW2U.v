(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ARecW2U.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                              (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                           (                     , bundle W5-recw2 of                           ; api r2          ASAN,
   pin         , lps         ): D17b/DUA/Tr2/AsanW/ARecW2U.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARecW2U
   = the r2 port of         D17b/AsanW/ARecW2U.v (replay 0) by           's relabel_a1 + repath_a1 (symbol plus offset; module
   moves D17b.AsanW -> D17b.DUA.Tr2.AsanW etc.); no decimal pre-pass (declines_a1: no image address in decimal; any decimal it lists is a size, kept). Names and statements are the 11-15 ones.
   r2 edits after the base: the relabel sums (AddrAU.X + 0xNN) wrapped as (addr! (..)) for the walk steps (+ Require Import AddrEval;                     ); r2 AQConst names AQUAR_Q / AQ_MUTEX / AQ_GCACHE by symbol sums, so a Local Ltac aqlit_w5 puts each back as its addr! literal after the unfold (                 ). *)
(* reloc14 93402583507ca01451a18de0d5fbd3d1 *)
(*            (W2, Quarantine::Recycle;          ): the middle of Recycle ([a1115] on set 16, after the merge or
   without it) to DoRecycle's entry: tmp's count / tail and the global size loaded, the move loop (ARecW2N.move_loop)
   unless min_size >= the size already, then both mutexes released (sb zero,152(a0); sb zero,153(a0)) and
   `jal DoRecycle` with a1 = sp (tmp). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARecW2S ARecW2L ARecW2M ARecW2N.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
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

(** a sub-list's batches keep their separation facts *)
Lemma qbok_in : forall L RNG (l sub : list (abatch * qbatchc)), Forall (qbok L RNG) l -> incl sub l ->
  forall q, In q (map snd sub) -> exists p, In p l /\ snd p = q /\ qbok L RNG p.
Proof.
  intros L RNG l sub F INC q IN. apply in_map_iff in IN. destruct IN as (p & E & INp).
  exists p. split; [apply INC; exact INp|]. split; [exact E|]. rewrite Forall_forall in F. apply F. apply INC. exact INp.
Qed.

Lemma rec_mid : forall (gl ex : list (abatch * qbatchc)) (L : alayout) RNG (P : machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo b2 : Z) (tk rest : list (abatch * qbatchc)),
  a0 = Z_to_bv 64 AQUAR_Q -> a1 = Z_to_bv 64 Q_MIN -> a6 = Z_to_bv 64 (Z.of_nat (length gl)) ->
  deq_q gl (batches_bytes (map fst gl)) Q_MIN = (tk, rest, b2) -> b2 <= Q_MIN ->
  aqcache L m AQ_GCACHE (map fst gl) (map snd gl) (batches_bytes (map fst gl)) ->
  aqcache L m (bv_unsigned sp) (map fst ex) (map snd ex) (batches_bytes (map fst ex)) ->
  rw_cells asegs m AQ_MUTEX [C4 (Z_to_bv 64 257)] ->
  Forall qok (ex ++ gl) -> List.NoDup (qslots (ex ++ gl)) -> Forall (qbok L RNG) (ex ++ gl) ->
  batches_bytes (map fst (ex ++ gl)) < 2^62 -> Z.of_nat (length (ex ++ gl)) < 2^32 ->
  ATOP <= bv_unsigned sp -> bv_unsigned sp + 32 <= 2^64 -> rng RNG (bv_unsigned sp) 32 -> rng RNG AQ_GCACHE 32 ->
  rng RNG AQ_MUTEX 4 ->
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> ATOP <= lo ->
  (forall mm t0' t1' t2' a4' a5' a6' a7',
     munch ((AQ_MUTEX, AQ_MUTEX + 4) :: loop_W (bv_unsigned sp) L (ex ++ gl)) m mm -> wmono asegs m mm ->
     mem_inv asegs mm -> stk asegs mm lo (bv_unsigned sp) ->
     rw_cells asegs mm AQ_MUTEX [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
     aqcache L mm AQ_GCACHE (map fst rest) (map snd rest) b2 ->
     aqcache L mm (bv_unsigned sp) (map fst (ex ++ tk)) (map snd (ex ++ tk)) (batches_bytes (map fst (ex ++ tk))) ->
     evtF asegs RNG P (MS (mkR (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0x170))) sp gp tp t0' t1' t2' s0 s1 a0 sp a2 a3 a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
                              s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_) fc None mm (seg_rom asegs))) ->
  evtF asegs RNG P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0xbc))) fc None m (seg_rom asegs)).
Proof.
  intros until tk. intros rest EA0 EA1 EA6 DQ B2 AG AT MX OK ND QB BB LN SP1 SP2 RT RG RMX MI ST LO K.
  subst a0 a1 a6.
  pose proof atop_range as ATR.
  pose proof (deq_q_split gl (batches_bytes (map fst gl)) Q_MIN) as SPL. rewrite DQ in SPL. destruct SPL as (SPL & EB2).
  pose proof OK as OK'. apply Forall_app in OK'. destruct OK' as (OKe & OKg).
  pose proof QB as QB'. apply Forall_app in QB'. destruct QB' as (QBe & QBg).
  pose proof (bb_nonneg _ OKe) as BBe. pose proof (bb_nonneg _ OKg) as BBg.
  pose proof (qlast_bnd L RNG ex QBe) as QLe.
  (* every batch the end lists name is one of ex ++ gl, so apart from the mutex *)
  assert (DQB : forall q, In q (map snd rest ++ map snd (ex ++ tk)) ->
            disjoint_from [(AQ_MUTEX, AQ_MUTEX + 4)] (abatch_addr L (qb_slot q)) Q_BATCH_BYTES).
  { intros q IN. rewrite <- map_app in IN.
    destruct (qbok_in L RNG (ex ++ gl) (rest ++ ex ++ tk) QB ltac:(intros x Hx; rewrite <- SPL in *;
               apply in_app_iff in Hx; apply in_app_iff; destruct Hx as [Hx|Hx];
               [right; apply in_app_iff; right; exact Hx| apply in_app_iff in Hx; destruct Hx as [Hx|Hx];
                [left; exact Hx| right; apply in_app_iff; left; exact Hx]]) q IN)
      as (p & _ & <- & (A1 & A2 & _)).
    unfold qa, AQ_MUTEX, AIMG_HI in *. cbn [disjoint_from]. lia. }
  (* the unlock and the call, from [a1115], for both ways *)
  assert (KU : forall mm v0 v1 v2 v4 v5 v6 v7,
      munch (loop_W (bv_unsigned sp) L (ex ++ gl)) m mm -> wmono asegs m mm -> mem_inv asegs mm ->
      stk asegs mm lo (bv_unsigned sp) -> rw_cells asegs mm AQ_MUTEX [C4 (Z_to_bv 64 257)] ->
      aqcache L mm AQ_GCACHE (map fst rest) (map snd rest) b2 ->
      aqcache L mm (bv_unsigned sp) (map fst (ex ++ tk)) (map snd (ex ++ tk)) (batches_bytes (map fst (ex ++ tk))) ->
      evtF asegs RNG P (MS (mkR ra sp gp tp v0 v1 v2 s0 s1 (Z_to_bv 64 AQUAR_Q) (Z_to_bv 64 Q_MIN) a2 a3 v4 v5 v6 v7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0x158))) fc None mm (seg_rom asegs))).
  { intros mm v0 v1 v2 v4 v5 v6 v7 MU1 WM1 MI1 ST1 MX1 AG1 AT1.
    unfold AQUAR_Q, AQ_MUTEX in *. aqlit_w5.
    apply (rw_C4_to_C1x4 _ _ 1 1 ltac:(lia) ltac:(lia)) in MX1.
    pose proof (munch_refl [((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)) + 4)] mm) as MU2. pose proof (wmono_refl asegs mm) as WM2.
    box AG1. box AT1. box MU1. box WM1.
    step.                                 (* fence rw,w *)
    step.                                 (* sb zero,152(a0) *)
    step.                                 (* fence rw,w *)
    step.                                 (* sb zero,153(a0) *)
    step.                                 (* mv a1,sp *)
    step.                                 (* jal DoRecycle *)
    unbox AG1. unbox AT1. unbox MU1. unbox WM1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
      assert (MUf : munch (((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)) + 4) :: loop_W (bv_unsigned sp) L (ex ++ gl)) m mf)
        by (eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
            intros x O; cbn [outside] in O |- *; tauto) end.
    eapply evtF_eq; [| eapply K; [exact MUf| eapply wmono_trans; [exact WM1| exact WM2]| eassumption| eassumption| eassumption| |]].
    - cbv delta [mkR]; reflexivity.
    - eapply aqcache_frame; [exact MU2| exact WM2| exact AG1| unfold AQ_GCACHE; cbn [disjoint_from]; lia|].
      intros q IN. apply DQB. apply in_app_iff. left. exact IN.
    - eapply aqcache_frame; [exact MU2| exact WM2| exact AT1| cbn [disjoint_from]; lia|].
      intros q IN. apply DQB. apply in_app_iff. right. exact IN. }
  pose proof AG as (QC & ABG). pose proof AT as (TC & ABT).
  rewrite length_map in QC, TC.
  pose proof (qfirst_bnd L RNG gl QBg) as QFg.
  unfold AQUAR_Q, AQ_GCACHE, Q_MIN in QC, KU, DQ, B2, RG |- *. aqlit_w5.
  pose proof (munch_refl (loop_W (bv_unsigned sp) L (ex ++ gl)) m) as MU0. pose proof (wmono_refl asegs m) as WM0.
  box AG. box AT. box ABG. box ABT. box MU0. box WM0. box K. box KU. box DQB.
  step.                                   (* ld a4,0(sp): tmp's count *)
  step.                                   (* ld a5,16(sp): tmp's tail *)
  step.                                   (* ld a7,184(a0): the global size *)
  step. if_cases K1; zify_cond K1.        (* bgeu a1,a7 *)
  - (* min_size >= the size: no move *)
    unbox AG. unbox AT. unbox MU0. unbox WM0. unbox KU.
    assert (KS : ~ (241591905 < batches_bytes (map fst gl)))
      by (clear -K1 BBg BBe BB; rewrite map_app, batches_bytes_app in BB; rewrite Z.mod_small in K1 by lia; lia).
    rewrite deq_q_stop in DQ by exact KS. injection DQ as <- <- <-.
    rewrite app_nil_r in KU.
    eapply evtF_eq; [| eapply KU; [exact MU0| exact WM0| exact MI| exact ST| exact MX| exact AG| exact AT]].
    cbv delta [mkR]; reflexivity.
  - (* around the move loop *)
    step.                                 (* ld t0,168(a0): the global head *)
    step.                                 (* j [a1115] *)
    unbox AG. unbox AT. unbox ABT. unbox KU. unbox DQB.
    assert (KL : 241591905 < batches_bytes (map fst gl))
      by (clear -K1 BBg BBe BB; rewrite map_app, batches_bytes_app in BB; rewrite Z.mod_small in K1 by lia; lia).
    eapply evtF_eq; [| eapply (move_loop gl ex L RNG P); [reflexivity| reflexivity| reflexivity| | reflexivity| reflexivity
                                                           | exact DQ| exact B2| exact KL| exact AG| exact TC| exact ABT
                                                           | exact OK| exact ND| exact QB| exact BB| exact LN
                                                           | rewrite length_app in LN; lia| exact QLe| exact SP1| exact SP2| exact RT| exact RG
                                                           | exact MI| exact ST| exact LO| ]].
    + cbv delta [mkR]; reflexivity.
    + intros _. reflexivity.
    + intros m' u0 u1 u2 v4 v5 v6 v7 MUl WMl MIl STl AGl ATl.
      apply (KU m' u0 u1 u2 v4 v5 v6 v7 MUl WMl MIl STl); [| exact AGl| exact ATl].
      eapply cells_frame; [exact MX| exact MUl| exact WMl|]. unfold loop_W, AQ_MUTEX, AQ_GCACHE in *.
      cbn [disjoint_from cells_size csize Nat.add]. split; [lia|]. split; [lia|].
      apply ARepQP.disjoint_from_Forall. apply Forall_forall. intros iv IN. unfold qrange in IN. apply in_map_iff in IN.
      destruct IN as (p & <- & INp). rewrite Forall_forall in QB. destruct (QB p INp) as (A1 & A2 & _).
      unfold AIMG_HI in A1. cbn [fst snd]. lia.
Qed.

End CANSEC1.
