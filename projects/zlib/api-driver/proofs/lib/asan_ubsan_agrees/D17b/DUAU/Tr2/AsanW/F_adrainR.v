(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/F_adrainR.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                                (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                        (                   ,                C3; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/AsanW/F_adrainR.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/AsanW/F_adrainR.v (0 replay
   lines), then                               every relabelled symbol + offset (here __asan::instance + 0x370 / + 0x378, the
   quarantine fields) is written addr! (AddrAU.x + off), so it elaborates to one literal as the 11-15 text had. One proof
   change: after unfolding AQConst's cell names (sums), a local norm_lit_sums evaluates the literal + literal sums in the
   hypotheses before the walk. Same names. *)
(* reloc14 9aae6a4cc02c62c26631ab57fb79451c *)
(* mmap-port (Q, the torec walks;           item 2): Quarantine::Drain ([a1115]) on its RECYCLE branch, the overflow
   twin of F_adrain.drain_norecycle_spec. The same lock / transfer / unlock, then the global size is past Q_MAX
   (bgeu not taken), the recycle mutex's TryLock (lr.w.aq / sc.w on its byte, 153(a0)) finds it free and takes it,
   and Drain tail-calls Recycle ([a1115]) with a1 = min_size (72(a0) = Q_MIN) and its caller's ra. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg ABase AQConst ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit AKit2 AKitQ.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* r2 (           ): AQConst's cell names are symbol + offset sums; after unfolding them, evaluate every literal + literal sum in
   the hypotheses so the walk's loads match the cell hypotheses (the 11-15 names were single literals). *)
Local Ltac poslit p := lazymatch p with xH => idtac | xO ?q => poslit q | xI ?q => poslit q end.
Local Ltac zlit x := lazymatch x with Z0 => idtac | Zpos ?p => poslit p | Zneg ?p => poslit p end.
Local Ltac norm_lit_sums :=
  repeat match goal with
  | H : context [Z.add ?x ?y] |- _ => zlit x; zlit y; let v := eval vm_compute in (Z.add x y) in change (Z.add x y) with v in H
  end.
Local Ltac band_lin :=
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.

Section CANSEC1. Context {rc : runConstT}.

(** Drain's recycle branch ends at Recycle's entry: ra and the callee-saved registers as the caller left them,
    a0 = the quarantine, a1 = Q_MIN, a2 / a3 the callback as passed; the caches transferred as on the no-recycle
    branch, the cache mutex released and the recycle mutex held *)
Definition drain_torec_post (gfull : bool) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a2 a3 : word)
    (F : bvmap 5 word) (fc : bv 32) (t nb fst lst qb gnb gfst glst gqb lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 AQUAR_Q) (Z_to_bv 64 Q_MIN) a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (t + 80, t + 112); ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)) + 4); ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)) + 32); (glst, glst + 8)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (t + 80) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
    /\ rw_cells asegs m' (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
    /\ rw_cells asegs m' (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)) [C8 (Z_to_bv 64 (gnb + nb)); C8 (Z_to_bv 64 (if gfull then gfst else fst)); C8 (Z_to_bv 64 lst);
                                   C8 (Z_to_bv 64 (gqb + qb))]
    /\ (if gfull then rw_cells asegs m' glst [C8 (Z_to_bv 64 fst)] else True).

Lemma drain_torec_spec : forall (gfull : bool) (t glst : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst lst qb gnb gfst gqb gnx lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 AQUAR_Q -> a1 = Z_to_bv 64 (t + 80) ->
  rw_cells asegs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 < nb < 2^63 -> 0 <= qb -> 0 <= fst < 2^64 -> 0 <= lst < 2^64 ->
  rw_cells asegs m AQ_MUTEX [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m AQ_GCACHE [C8 (Z_to_bv 64 gnb); C8 (Z_to_bv 64 gfst); C8 (Z_to_bv 64 glst); C8 (Z_to_bv 64 gqb)] ->
  0 <= gnb < 2^62 -> 0 <= gqb -> Q_MAX < gqb + qb -> gqb + qb < 2^63 -> 0 <= gfst < 2^64 -> 0 <= glst < 2^64 ->
  rw_cells asegs m AQ_MAX [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN)] ->
  (if gfull then 0 < gnb /\ rw_cells asegs m glst [C8 (Z_to_bv 64 gnx)] /\ AIMG_HI <= glst /\ glst + Q_BATCH_BYTES <= ATOP
                 /\ (t + 4096 <= glst \/ glst + Q_BATCH_BYTES <= t)
   else gnb = 0) ->
  iclr t 4096 -> t + 4096 <= ATOP ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 -> (if gfull then rng RNG glst Q_BATCH_BYTES else True) ->
  evtF asegs RNG (drain_torec_post gfull ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a2 a3 F fc t nb fst lst qb gnb gfst glst gqb lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros ST CEIL LO MI -> -> QC NB QB FST LST MX GC GNB GQB GQ GQ2 GFST GLST QM GFULL T0 T1 RIMG RSTK RT RGL. band_lin.
  unfold AIMG_HI, Q_BATCH_BYTES, Q_MAX, Q_MIN, AQUAR_Q, AQ_MUTEX, AQ_GCACHE, AQ_MAX, AINSTANCE in *.
  norm_lit_sums.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (t + 80, t + 112); ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)) + 4);
                          ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x378)) + 32); (glst, glst + 8)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  word_range sp SPR.
  carve_frame 48%nat ST.
  destruct gfull.
  - destruct GFULL as (GNB1 & GLB & GL0 & GL1 & DTG).
    do 6 step.
    zstep. step. zstep. step.
    apply (rw_C1x4_to_C4 _ _ 0 0 ltac:(lia) ltac:(lia)) in MX. change (0 + 256 * 0) with 0 in MX.
    amo_step. lits.
    do 4 zstep.
    amo_step.
    step. if_lit.
    zstep. step. if_lit.
    zstep. step. if_cases K0; zify_cond K0; [exfalso; lia|].
    step. step. if_cases K1; zify_cond K1; [exfalso; lia|].
    step. step. if_cases K2; zify_cond K2; [exfalso; lia|].
    step. step. step. zstep.
    step. step. step. step.
    step. step. step.
    step. step. zstep. step. step.
    step.
    apply (rw_C4_to_C1x4 _ _ 1 0 ltac:(lia) ltac:(lia)) in MX.
    step.
    step. step. step. if_cases K3; zify_cond K3; [exfalso; lia|].
    do 8 zstep.
    apply (rw_C1x4_to_C4 _ _ 0 0 ltac:(lia) ltac:(lia)) in MX. change (0 + 256 * 0) with 0 in MX.
    amo_step. lits.
    do 4 zstep.
    amo_step.
    step. if_lit.
    zstep. zstep. step. if_lit.
    do 8 step.
    change (Z_to_bv 64 256) with (Z_to_bv 64 (0 + 256 * 1)) in MX. apply (rw_C4_to_C1x4 _ _ 0 1 ltac:(lia) ltac:(lia)) in MX.
    release_frame FR ST (bv_unsigned sp).
    unfold drain_torec_post. finish.
  - pose proof GFULL as GNB0. clear GFULL.
    do 6 step.
    zstep. step. zstep. step.
    apply (rw_C1x4_to_C4 _ _ 0 0 ltac:(lia) ltac:(lia)) in MX. change (0 + 256 * 0) with 0 in MX.
    amo_step. lits.
    do 4 zstep.
    amo_step.
    step. if_lit.
    zstep. step. if_lit.
    zstep. step. if_cases K0; zify_cond K0; [exfalso; lia|].
    step. step. if_cases K1; zify_cond K1; [exfalso; lia|].
    step. step. if_cases K2; zify_cond K2; [|exfalso; lia].
    step. step. step. step. step. step.
    step. step. step.
    step. step. zstep. step. step.
    step.
    apply (rw_C4_to_C1x4 _ _ 1 0 ltac:(lia) ltac:(lia)) in MX.
    step.
    step. step. step. if_cases K3; zify_cond K3; [exfalso; lia|].
    do 8 zstep.
    apply (rw_C1x4_to_C4 _ _ 0 0 ltac:(lia) ltac:(lia)) in MX. change (0 + 256 * 0) with 0 in MX.
    amo_step. lits.
    do 4 zstep.
    amo_step.
    step. if_lit.
    zstep. zstep. step. if_lit.
    do 8 step.
    change (Z_to_bv 64 256) with (Z_to_bv 64 (0 + 256 * 1)) in MX. apply (rw_C4_to_C1x4 _ _ 0 1 ltac:(lia) ltac:(lia)) in MX.
    release_frame FR ST (bv_unsigned sp).
    unfold drain_torec_post. finish.
    subst gnb. exact GC.
Qed.

End CANSEC1.
