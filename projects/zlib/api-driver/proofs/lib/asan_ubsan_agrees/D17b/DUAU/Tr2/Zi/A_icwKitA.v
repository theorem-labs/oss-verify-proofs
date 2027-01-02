(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET +      (         ,                              helper, item ICOPY;            row 29;           ):
                     (                  ): port_r4 +            , then retarget_r5 +            , one file per call:
   NO image literal (every address goes through AddrA names, which the port maps to AddrAU); no 6-8 digit decimal
   that is an image value (only 2^23 and listing line numbers in comments);                                       
   inflateCopy api-driver.asan-ubsan vs                EQUAL (338/338), so the 17b Both code offsets hold on AU.
   The data the walks read (the .got shadow-base cell, image bytes) come from the placed AU image facts (DAUImg,
   RtCellsA), so the AU build checks them; no image-data literal stands in the text.
   NO STATEMENT CHANGED.     , proof text only: the MUJ assert's tauto runs under `clear - Hxx` (167 s u -> under 0.1 s). *)
(*                           (Both/ layer, G3 of       's gifts,                                       ): the BOTH
   image's edition of                   , over the laid both contracts                      (aicA_zaC, aicA_ms).
   Against the template (row G3-K1 to             ): aicA_zamsA's entry, K0 and KW register files are the both
   code's (dest kept in s1, S + 88 in s3, pv + 64 in s4, the shadows of pv + 64 / pv + 80 in s10 / s11); the frame's
   slot is any 8 bytes at entry and holds the shadow address of S + 88 after the both aicA_ms, whose one store (the
   slot) joins the store set of K0 / KW. *)
(* pc-inflate (ASan inflate API ring:        's ICOPY): the kit of inflateCopy's whole call (layer 1, A_icwA):
   - [zliftD_extA]: zliftD of two pointwise equal models;
   - [blk_asanA]: a range inside a heap block's shadow-writable window (AMalloc_iface.AI_block's last fact) passes
     __asan_memcpy's region check: Callee6a.asan_win and CalleeF6a.win_shad_rng (A_i2wA's recipe, as a lemma). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).

Section KitA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).

  (** zliftD of two pointwise equal models *)
  Lemma zliftD_extA : forall {A} (req garb : Z -> Z -> Z) (m1 m2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zhooks OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zghost -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.SM OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zghost A) RNG (d : DS) s Q ms,
    (forall hk, m1 hk = m2 hk) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD req garb m2 d) s Q ms ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD req garb m1 d) s Q ms.
  Proof. intros A req garb m1 m2 RNG d s Q ms E H. unfold ZHooksD.zliftD in *. rewrite (E (hooksD req garb)). exact H. Qed.
End KitA.

(** a range [P, P + k) inside a block's shadow-writable window [RLO, RHI) (64 bytes of slack each side): the region
    check of __asan_memcpy passes there *)
Lemma blk_asanA : forall RNG (m : word -> option byte) RLO RHI P k,
  RLO mod 4096 = 0 -> RHI mod 4096 = 0 -> RLO + 64 <= P -> P + k + 64 <= RHI -> 0 < k <= 2 ^ 40 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P (k + 8) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad RLO)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (RHI - RLO)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad RLO)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (RHI - RLO)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P k
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P k.
Proof.
  intros RNG m RLO RHI P k RL0 RH0 RLA RHA K0 AM RRNG RWR.
  assert (P0 : 0 <= P /\ P + k <= 2 ^ 47) by (clear - AM; unfold amem_rng, HIGHMEM_LO, SHB in AM; lia).
  split.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win.
    split; [exact AM|]. split; [lia|].
    exists (64 * (P / 64)), (64 * ((P + k + 63) / 64)).
    split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
    split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
    destruct RWR as (W0 & W1 & W).
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by (Z.div_mod_to_equations; lia).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in W0, W1, W.
    rewrite !Z.shiftr_div_pow2 in W0, W1, W by lia.
    unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia.
    split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
    intros i Hi.
    match goal with |- context [Mem.wa (?x + i)] =>
      replace (x + i) with (2147450880 + Z.shiftr RLO 3 + (x - (2147450880 + Z.shiftr RLO 3) + i)) by ring end.
    apply W. rewrite !Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng.
    eapply rng_sub; [exact RRNG| |];
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
      rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia.
Qed.

(** a store range of length zero (the tail's new window when there is none) writes nothing *)
Lemma munch_last_emptyA : forall W x (m m' : word -> option byte), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (W ++ [(x, x)]) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m'.
Proof.
  intros W x m m' MU a O. apply MU. clear MU. induction W as [|[l h] W IH]; cbn [outside app] in *.
  - split; [lia| exact I].
  - destruct O as [O1 O2]. split; [exact O1| exact (IH O2)].
Qed.

Section WinA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** a heap block [A, A + n): its placement (ABase.ablk) and its shadow-writable window (AMalloc_iface.AI_block's
      last fact) at a memory *)
  Definition blk_winA (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : word -> option byte) (A n : Z) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A (A + n)
    /\ exists RLO RHI, RLO mod 4096 = 0 /\ RHI mod 4096 = 0 /\ RLO + 64 <= A /\ A + n + 64 <= RHI
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad RLO)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (RHI - RLO))
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad RLO)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (RHI - RLO)).

  Lemma blk_win_wmA : forall RNG (m m' : word -> option byte) A n,
    blk_winA RNG m A n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> blk_winA RNG m' A n.
  Proof.
    intros RNG m m' A n (B & RLO & RHI & R1 & R2 & R3 & R4 & R5 & R6) WM.
    split; [exact B|]. exists RLO, RHI. do 5 (split; [assumption|]). eapply wr_at_transport; [exact R6| exact WM].
  Qed.

  Lemma blk_win_fpA : forall RNG RNG' (m : word -> option byte) A n,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' -> blk_winA RNG m A n -> blk_winA RNG' m A n.
  Proof.
    intros RNG RNG' m A n HL (B & RLO & RHI & R1 & R2 & R3 & R4 & R5 & R6).
    split; [exact B|]. exists RLO, RHI. do 4 (split; [assumption|]).
    split; [eapply ITreeAU2.rng_fp_le; eassumption| exact R6].
  Qed.

  (** a range inside the block passes __asan_memcpy's region check *)
  Lemma blk_win_asanA : forall RNG (m : word -> option byte) A n P k,
    blk_winA RNG m A n -> A <= P -> P + k <= A + n -> 0 < k <= 2 ^ 40 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P k
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P k.
  Proof.
    intros RNG m A n P k (B & RLO & RHI & R1 & R2 & R3 & R4 & R5 & R6) PA PB K0.
    pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in B.
    apply (blk_asanA RNG m RLO RHI P k); try assumption; try lia.
    unfold amem_rng, HIGHMEM_LO, SHB. lia.
  Qed.
End WinA.

(* ===================================================================================================================
   ZLIB 1.4 (            ,           ): inflateCopy's NEW call __asan_memset(copy, 0, 7176) (l.123035-       of the
   1.4 listing), between the state zalloc's return (A_icF.aicA_zaC_ok stops at memset's entry) and the walk after it
   (A_icF.aicA_ms_ok starts at memset's return):
   - [aic_mswA]: what the call may change: the copy, memset's stack window below the frame, that window's shadow;
   - [mset_cellsA] / [mset_shz0A]: a cell run / a zero shadow range apart from them is kept;
   - [msetA]: one __asan_memset(D, 0, n) call in the footprint form (D6A/AsanCalleeF6a.asan_memset_run6aF_ok), its
     post at the caller's registers (the twin of A_icTailA.mcpyA0);
   - [aicA_zamsA]: aicA_zaC, the call and aicA_ms as ONE piece: from the state zalloc's return with the copy C to
     memcpy(dest, source, 112)'s entry (no window) or the window zalloc's entry, the copy all zero.
   =================================================================================================================== *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_keepWA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_rkKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icTailA.

Local Notation wz z := (Z_to_bv 64 z).
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

(** what __asan_memset(C, 0, 7176), called at sp - 112, may change *)
Definition aic_mswA (sp C : Z) : list (Z * Z) :=
  [(C, C + 7176); (sp - 112 - 4096, sp - 112); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 112 - 4096), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 112 - 4096) + 512)].

(** a cell run of application memory apart from the copy and from memset's stack window survives the call *)
Lemma mset_cellsA : forall (m m' : word -> option byte) sp C X cs n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m X cs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (aic_mswA sp C) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) = n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng X n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - 112 - 4096 -> sp <= 2 ^ 47 ->
  (X + n <= C \/ C + 7176 <= X) -> (X + n <= sp - 112 - 4096 \/ sp - 112 <= X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' X cs.
Proof.
  intros m m' sp C X cs n H MU WM N AM SL SH D1 D2.
  eapply rw_cells_transport; [exact H| exact MU| exact WM|].
  unfold aic_mswA. cbn [disjoint_from fst snd]. rewrite N.
  split; [exact D1|]. split; [exact D2|]. split; [| exact I].
  unfold amem_rng, HIGHMEM_LO, SHB in AM, SL. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 3) with 8. change (2 ^ 47) with 140737488355328 in *. clear - AM SL SH. Z.div_mod_to_equations. lia.
Qed.

(** ... and the zero shadow of an 8-aligned range of application memory apart from memset's stack window *)
Lemma mset_shz0A : forall (m m' : word -> option byte) sp C P len, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (aic_mswA sp C) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng C 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - 112 - 4096 -> sp <= 2 ^ 47 -> sp mod 16 = 0 ->
  0 <= P -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P len ->
  (P + len <= sp - 112 - 4096 \/ sp - 112 <= P) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P len.
Proof.
  intros m m' sp C P len H MU CM SL SH S16 P0 P8 L8 L0 PM D.
  eapply A_icTailA.shz0_munchI; [exact H| exact MU| exact P0| exact P8| exact L8| exact L0|].
  unfold aic_mswA. cbn [disjoint_from fst snd].
  unfold amem_rng, HIGHMEM_LO, SHB in CM, PM, SL. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 3) with 8. change (2 ^ 47) with 140737488355328 in *.
  clear - CM PM SL SH S16 P0 P8 L8 L0 D.
  repeat split; try exact I; Z.div_mod_to_equations; lia.
Qed.

Section MsetA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** one __asan_memset(D, 0, n) call at the caller's sp, n > 0: the contract, its post at the caller's registers *)
  Lemma msetA : forall RNG F fc (sp lo D n : Z) Q (m : word -> option byte)
      ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6,
    0 <= D -> 0 < n -> D + n < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m D n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m D n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m D n ->
    rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo -> lo <= sp - AM_STK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - AM_STK -> sp <= 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m sp AM_STK ->
    (D + n <= sp - AM_STK \/ sp <= D) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - AM_STK) AM_STK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG D n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG D n ->
    (forall (m' : word -> option byte) t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6',
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.filled m' D (D + n) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out ((D, n) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out sp AM_STK) m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' sp AM_STK -> (forall x, m x <> None -> m' x <> None) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (wz sp) gp tp t0' t1' t2' s0 s1 (wz D) a1 a2 a3' a4' a5' a6' a7'
                                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                            F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz D) (wz 0) (wz n) a3 a4 a5 a6 a7
                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.A_MEMSET) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros RNG F fc sp lo D n Q m ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      D0 N0 DN MAPD SHD AWD RT MI ST LI LS HL SPH SZ0 DSK RIMG RSTK RD WD K.
    assert (MAPS : MemRel.mapped m (sp - AM_STK) AM_STK).
    { destruct (stk_split _ _ _ (sp - AM_STK) _ ST ltac:(unfold AM_STK in *; lia)) as [_ ST2].
      pose proof (A_keepWA.stk_mappedK m _ _ ST2 ltac:(unfold AM_STK in *; lia)) as MP.
      replace (sp - (sp - AM_STK)) with AM_STK in MP by lia. exact MP. }
    assert (SPU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; unfold HIGHMEM_LO, AM_STK in *; lia).
    eapply evtF_cut.
    { eapply (AsanCalleeF6a.asan_memset_run6aF_ok RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m
                D 0 n); rewrite ?SPU;
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
      all: first [ assumption | reflexivity | lia | exact RIMG
                 | (intros _; exact (conj SHD AWD)) | (intros _; exact WD) ]. }
    intros ms' POST.
    destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS3 & FL3 & AO3 & SZ3
                      & GR3 & MI3).
    subst ms'.
    change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in MI3, SZ3.
    rewrite SPU in AO3, SZ3.
    apply K; [exact FL3| exact AO3| exact SZ3| exact GR3| exact MI3| exact (A_keepWA.stk_growK m m3 _ _ ST GR3)].
  Qed.

  (** zlib 1.4, BOTH image (              , row G3-K1): from the state zalloc's return with the copy C (s1 = dest,
      s2 = S, s3 = 7176, s4 = pv + 64, s6 = pv + 80, s7 = SHB, s8 = pv, s10 / s11 the shadow of pv + 64 / pv + 80; s0,
      s5, s9 the caller's; the frame's slot not yet written) through __asan_memset(C, 0, 7176) and the both aicA_ms
      (which stores the shadow address of S + 88 into the slot) to memcpy(dest, source, 112)'s entry (K0: no window)
      or the window zalloc's entry (KW): the copy is all zero; what changed is aic_mswA and the slot *)
  Lemma aicA_zamsA : forall RNG F fc (sp lo pv pd S C W wbits zah opq : Z) Q (m : word -> option byte)
      (body jk : list byte) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y21 y25 y28 y29 y30 y31,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_geo sp lo pv pd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_fp RNG sp pv pd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_blk RNG lo pv pd S ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_blk RNG lo pv pd C -> (S + 7176 <= C \/ C + 7176 <= S) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 112) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 112) AM_STK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 jk) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 64) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz zah)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz opq)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz W)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 7176 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m C [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 7176 body] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m C 7176 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m C 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG C 7176 ->
    0 <= W < 2 ^ 64 -> 0 < zah < 2 ^ 64 -> zah mod 2 = 0 -> 0 <= opq < 2 ^ 64 ->
    (W <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 68) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz wbits)] /\ 0 <= wbits <= 23) ->
    (* K0: no window *)
    (W = 0 ->
     forall (m' : word -> option byte) t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (aic_mswA sp C ++ [(sp - 112, sp - 104)]) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> rt_cellsA m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 112) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (sp - 112) AM_STK ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_frame sp m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 88)))) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' C [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 7176 (repeat (Z_to_bv 8 0) 7176)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.A_IC_RA_M1) (wz (sp - 112)) y3 y4 t0 t1 t2 (wz C) (wz pd) (wz pd) (wz pv) (wz 112)
                  a3 a4 a5 a6 a7 (wz S) (wz (S + 88)) (wz 0) y21 (wz (pv + 80)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz pv)
                  y25 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) t3 t4 t5 t6)
             F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.A_MEMCPY) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    (* KW: a window *)
    (W <> 0 ->
     forall (m' : word -> option byte) t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6,
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (aic_mswA sp C ++ [(sp - 112, sp - 104)]) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> rt_cellsA m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 112) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (sp - 112) AM_STK ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_frame sp m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 88)))) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' C [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 7176 (repeat (Z_to_bv 8 0) 7176)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.A_IC_RA_ZW) (wz (sp - 112)) y3 y4 t0 t1 t2 (wz C) (wz pd) (wz opq) (wz (2 ^ wbits))
                  (wz 1) (wz zah) a4 a5 a6 a7 (wz S) (wz (S + 88)) (wz (pv + 64)) y21 (wz (pv + 80)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                  (wz pv) y25 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) t3 t4 t5 t6)
             F (wz zah) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp - 112)) y3 y4 y5 y6 y7 y8 (wz pd) (wz C) y11 y12 y13 y14 y15 y16 y17
               (wz S) (wz 7176) (wz (pv + 64)) y21 (wz (pv + 80)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz pv)
               y25 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64))) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) y28 y29 y30 y31)
          F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.A_IC_RA_ZA) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros RNG F fc sp lo pv pd S C W wbits zah opq Q m body jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y21 y25 y28 y29 y30 y31
      GEO FP BS BC SC ST MI RT SZ0 FR Z64 Z80 SZP Q88 SZS CBD SZC AWC WSC WR ZR Z2 OR WB K0 KW.
    pose proof GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PDV & LI).
    pose proof FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS).
    pose proof BS as (S0 & S8 & SM & SI & SLO & SPV & SPD & RS & RSS).
    pose proof BC as (CC0 & CC8 & CM & CI & CLO & CPV & CPD & RC & RCS).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
    assert (CR : 0 < C /\ C + 7176 <= 2 ^ 47) by (clear - CC0 CM; unfold amem_rng, HIGHMEM_LO, SHB in CM; lia).
    (* back from zalloc: s0 := C, at memset's entry (the both aicA_zaC) *)
    apply (A_icF.aicA_zaC_ok RNG F fc sp C Q m y1 y3 y4 y5 y6 y7 y8 (wz pd) y11 y12 y13 y14 y15 y16 y17 (wz S)
             (wz (pv + 64)) y21 (wz (pv + 80)) (wz SHB) (wz pv) y25 (wz (shadow_of (pv + 64)))
             (wz (shadow_of (pv + 80))) y28 y29 y30 y31); [clear - CR; lia|].
    (* memset(C, 0, 7176) *)
    eapply (msetA RNG F fc (sp - 112) lo C 7176 Q m);
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK;
      [ clear - CR; lia | lia | clear - CR; lia | exact (A_zallocA.cells_mapped m C _ CBD CI)
      | apply shz0_shz; [clear - CR; lia| lia| exact SZC] | exact AWC | exact RT | exact MI | exact ST | exact LI
      | clear - LO; lia | exact SPL | clear - SPH; lia | exact SZ0 | clear - CLO LO; lia | exact RIMG
      | eapply rng_sub; [exact RSTK| lia| lia] | exact RC | exact WSC | ].
    intros m1 u0 u1 u2 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 FL1 AO1 SZ1 GR1 MI1 ST1.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in AO1, SZ1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k)
        by (symmetry; apply ret_pc_even; [unfold A_icStmt.A_IC_RA_MS; lia| reflexivity]) end.
    (* what the call changed, as a store set *)
    destruct (A_rkKitA.shStkF 112 sp ltac:(lia) ltac:(reflexivity) SP16 ltac:(clear - SPL; unfold HIGHMEM_LO in SPL; lia)
                SPH) as (NSTK & ESTK & SKB1 & SKB2).
    pose proof (A_zallocA.agree_out_munch _ _ _ AO1) as MU1.
    unfold stk_out in MU1. cbn [A_zallocA.fr_ivs] in MU1. rewrite NSTK in MU1.
    replace (sp - 112 - 4096 + 4096) with (sp - 112) in MU1 by lia.
    change (munch (aic_mswA sp C) m m1) in MU1.
    pose proof (ShadowKitA.wmono_grow psegs m m1 GR1) as WM1.
    assert (RT1 : rt_cellsA m1).
    { apply (A_updwinF.rt_cellsA_eq_on m m1 RT). intros x Hx. apply MU1. unfold aic_mswA. cbn [outside].
      clear - Hx CI LI LO SKB1. repeat split; try exact I; lia. }
    (* the copy, all zero *)
    assert (ZC1 : rw_cells psegs m1 C [CB 7176 (repeat (Z_to_bv 8 0) 7176)]).
    { assert (WRC : wr_at psegs m C 7176) by (destruct CBD as [_ X]; exact X).
      change (rw_cells psegs m1 C [CB (Z.to_nat 7176) (repeat (Z_to_bv 8 0) (Z.to_nat 7176))]).
      apply (A_zallocA.filled_cells m1 C 7176 FL1);
        [exact (wr_at_transport psegs m m1 C 7176 WRC WM1)| clear - CR; lia| lia| clear - CR; lia]. }
    (* what the walk after the call reads, kept *)
    assert (FR1 : A_icStmt.aicA_frame sp m1 (CB 8 jk) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
    { unfold A_icStmt.aicA_frame in FR |- *.
      eapply (mset_cellsA m m1 sp C _ _ 112); [exact FR| exact MU1| exact WM1| reflexivity| | exact SPL| exact SPH| |].
      - clear - SPL SPH. unfold amem_rng, HIGHMEM_LO in *. lia.
      - clear - CLO LO. lia.
      - right. apply Z.le_refl. }
    assert (Z64' : rw_cells psegs m1 (pv + 64) [C8 (wz zah)]).
    { eapply (mset_cellsA m m1 sp C _ _ 8); [exact Z64| exact MU1| exact WM1| reflexivity| | exact SPL| exact SPH| |].
      - clear - PVM. unfold amem_rng in *. lia.
      - clear - CPV. lia.
      - clear - PVA LO. lia. }
    assert (Z80' : rw_cells psegs m1 (pv + 80) [C8 (wz opq)]).
    { eapply (mset_cellsA m m1 sp C _ _ 8); [exact Z80| exact MU1| exact WM1| reflexivity| | exact SPL| exact SPH| |].
      - clear - PVM. unfold amem_rng in *. lia.
      - clear - CPV. lia.
      - clear - PVA LO. lia. }
    assert (Q88' : rw_cells psegs m1 (S + 88) [C8 (wz W)]).
    { eapply (mset_cellsA m m1 sp C _ _ 8); [exact Q88| exact MU1| exact WM1| reflexivity| | exact SPL| exact SPH| |].
      - clear - SM. unfold amem_rng in *. lia.
      - clear - SC. lia.
      - clear - SLO LO. lia. }
    assert (SZP1 : shz0 psegs m1 pv 112).
    { eapply (mset_shz0A m m1 sp C pv 112 SZP MU1 CM SPL SPH SP16); [lia| exact PV8| reflexivity| lia| exact PVM|].
      clear - PVA LO. lia. }
    assert (SZS1 : shz0 psegs m1 S 7176).
    { eapply (mset_shz0A m m1 sp C S 7176 SZS MU1 CM SPL SPH SP16); [lia| exact S8| reflexivity| lia| exact SM|].
      clear - SLO LO. lia. }
    (* the slot's store (the both aicA_ms): what it leaves of the memory after memset, and the two store sets joined *)
    assert (MUJ : forall m2, munch [(sp - 112, sp - 104)] m1 m2 ->
                   munch (aic_mswA sp C ++ [(sp - 112, sp - 104)]) m m2)
      by (intros m2 MU2; eapply munch_trans;
          [ eapply munch_weaken; [| exact MU1] | eapply munch_weaken; [| exact MU2] ];
          intros xx Hxx; clear - Hxx; unfold aic_mswA in *; cbn [outside app] in Hxx |- *; tauto).
    assert (RTJ : forall m2, munch [(sp - 112, sp - 104)] m1 m2 -> rt_cellsA m2)
      by (intros m2 MU2; apply (A_updwinF.rt_cellsA_eq_on m1 m2 RT1); intros x Hx; apply MU2; cbn [outside];
          split; [| exact I]; clear - Hx LI LO; lia).
    assert (SZJ : forall m2, munch [(sp - 112, sp - 104)] m1 m2 -> stk_shz0 psegs m2 (sp - 112) 4096)
      by (intros m2 MU2; unfold stk_shz0 in SZ1 |- *;
          eapply A_icTailA.shz0_munchI; [exact SZ1| exact MU2| clear - SPL; unfold HIGHMEM_LO in SPL; lia
                                        | clear - SP16; lia| reflexivity| lia|];
          cbn [disjoint_from fst snd]; split; [| exact I]; change (4096 / 8) with 512;
          unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by (unfold HIGHMEM_LO in SPL; lia);
          change (2 ^ 3) with 8; clear - SPL SPH; unfold HIGHMEM_LO in SPL; Z.div_mod_to_equations; lia).
    assert (ZCJ : forall m2, munch [(sp - 112, sp - 104)] m1 m2 -> wmono psegs m1 m2 ->
                   rw_cells psegs m2 C [CB 7176 (repeat (Z_to_bv 8 0) 7176)])
      by (intros m2 MU2 WM2; eapply rw_cells_transport; [exact ZC1| exact MU2| exact WM2|];
          cbn [disjoint_from fst snd cells_size csize Nat.add]; simpl Z.of_nat; split; [| exact I];
          clear - CLO LO; lia).
    (* back from memset: the window test; the both aicA_ms stores the slot *)
    eapply (A_icF.aicA_ms_ok RNG F fc sp lo pv pd S W wbits zah opq Q m1 jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25
              x26 x27);
      [ exact GEO | exact FP | exact BS | exact ST1 | exact MI1 | exact FR1 | exact Z64' | exact Z80' | exact SZP1
      | exact Q88' | exact SZS1 | exact WR | exact ZR | exact Z2 | exact OR | | | ].
    - intros HW. destruct (WB HW) as [Q68 WBR]. split; [| exact WBR].
      eapply (mset_cellsA m m1 sp C _ _ 4); [exact Q68| exact MU1| exact WM1| reflexivity| | exact SPL| exact SPH| |].
      + clear - SM. unfold amem_rng in *. lia.
      + clear - SC. lia.
      + clear - SLO LO. lia.
    - intros HW m2 a3 MU2 WM2 MI2 ST2 FR2.
      apply (K0 HW m2 u0 u1 u2 a3 v4 v5 v6 v7 u3 u4 u5 u6);
        [ exact (MUJ m2 MU2) | exact (wmono_trans psegs _ _ _ WM1 WM2) | exact MI2 | exact (RTJ m2 MU2) | exact ST2
        | exact (SZJ m2 MU2) | exact FR2 | exact (ZCJ m2 MU2 WM2) ].
    - intros HW m2 MU2 WM2 MI2 ST2 FR2.
      apply (KW HW m2 u0 u1 u2 v4 v5 v6 v7 u3 u4 u5 u6);
        [ exact (MUJ m2 MU2) | exact (wmono_trans psegs _ _ _ WM1 WM2) | exact MI2 | exact (RTJ m2 MU2) | exact ST2
        | exact (SZJ m2 MU2) | exact FR2 | exact (ZCJ m2 MU2 WM2) ].
  Qed.
End MsetA.
