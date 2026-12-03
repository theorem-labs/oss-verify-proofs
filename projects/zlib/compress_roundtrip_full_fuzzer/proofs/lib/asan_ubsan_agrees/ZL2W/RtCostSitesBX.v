(*          (          , v6; the B twin of JK2's RtCostSitesAX         ): FSITE_of at (2 * fuel + 25) * wC with the
   file pass's fstat / getcwd / errno / memcmp costs each at one call site budget (Variables + HFS / HGC / HER). *)
(** * ZL2W.RtCostSitesBX — the B route's cost side, section 1: the generic site lemmas at the B table (g-residue,
                       ;           s2,       's MemBX draft names NL_MSITE / NL_MNRI / NL_CT0).  NEW.
    The B twin of                    r4 (        ) section 1, WORD FOR WORD: [MSITE_of] / [FSITE_of] / [WSITE_of] /
    [WS0_of] / [PCOST_of] restate the K walks' site premises at the table's costs, each over its callees' site bounds
    as Section hypotheses (the walks' premises are generated from the A texts, so the B K forms state them with the
    same words).  The table is RtCostTabBX (W5B's mcost / FUZZ_COST).  Section 2 (the B instance's costs: run_init /
    run_end / compress2 / uncompress2 / zc_bound at the B AX bridges) is r2, when those bridges exist.
    r2a (g-residue                  ,           s2): section 2a, the B instance's bounds that do not read the run
    pair: HMA_BX, cbound_le_BX / HZB_BX, U2_le_BX / HU2_BX (RtCostSitesAX r4's section 2, B names; HU2_BX at the
    cost body RtU2JSB.ZHC_U2_COSTn, which RtU2BXJK's u2_costAX unfolds to).  r2b adds HC2_BX (RtC2JSB) and
    ri_bB / HRI_BX / HRIB_BX / HRE_BX over             's RtRunInitKB / RtRunEndKB.
    How the B AX texts use it (      's RtM2MemBX names): mscostB := mscost_tab ri_b, hneedB := hneed_tab,
    ctcallB := CT_CALL; NL_MSITE := MSITE_of (at ri_b := the B run_init budget); NL_CT0 := CT_nn's first conjunct.
    Section 1's own notes are RtCostSitesAX r4's header. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtLoop RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM2DefsB RtCostTabBX.
(* section 2a: the B instance's costs that do not read the run pair *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtU2JSB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require RtMSpecA D5Compress2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation mem := (word -> option byte).

(** ** 0. Budget arithmetic *)
Lemma CT_MB_mono : forall m m', m <= m' -> CT_MB m <= CT_MB m'.
Proof. intros m m' H. unfold CT_MB. lia. Qed.

Lemma CT_MB_piece : CT_MB RT_PIECE_MAX <= CT_CALL.
Proof. unfold CT_MB, CT_CALL, RT_PIECE_MAX. lia. Qed.

Lemma CT_nn : 0 <= CT_CALL /\ 0 <= CT_BIG /\ forall m, 0 <= m -> 0 <= CT_MB m.
Proof. unfold CT_CALL, CT_BIG, CT_MB. split; [lia| split; [lia| intros; lia]]. Qed.

(** ** 1. The site premises at the table's costs *)
Section Sites.
Context {St ptr Cl : Type}.
Variable z : rt_zc (@M St) ptr.
(** run_init's budget at a plan (       's [ri_b]) *)
Variable ri_b : rt_plan -> Z.

(** the walks' callee costs (each walk's Variables, the instance's) *)
Variable cost_rta_malloc_spec : (list (ptr * Z)) -> Z -> Z.
Variable cost_rta_free_spec : (list (ptr * Z)) -> (list (ptr * Z)) -> ptr -> Z -> Z.
Variable cost_rta_memchr_cspec : (list (ptr * Z)) -> Z -> Z -> (list Z) -> Z.
Variable cost_rta_memcpy_cspec : (list (ptr * Z)) -> (list (ptr * Z)) -> ptr -> Z -> Z -> Z -> (list Z) -> Z.
Variable cost_rta_open_spec : (list (ptr * Z)) -> ptr -> Z -> (list Z) -> Z.
Variable cost_rta_read_spec : (list (ptr * Z)) -> (list (ptr * Z)) -> ptr -> Z -> Z -> Z -> Z.
Variable cost_rta_close_spec : (list (ptr * Z)) -> Z -> Z.
Variable cost_rta_run_init_spec : (list (ptr * Z)) -> rt_plan -> Z -> Z -> Z.
Variable cost_rta_stream_done_spec : (list (ptr * Z)) -> (mrun z) -> Z -> Z -> Z -> Z.
Variable cost_rta_run_end_spec : (list (ptr * Z)) -> (mrun z) -> Z -> Z -> bool -> Z.
Variable cost_rta_fsfree_spec : Cl -> (list (ptr * Z)) -> Z -> Z.
Variable cost_rta_shclr_spec : (list (ptr * Z)) -> Z -> Z.
Variable cost_rta_bound_spec : (list (ptr * Z)) -> Z -> Z.
Variable cost_rta_compress2_spec : (list (ptr * Z)) -> (list (ptr * Z)) -> ptr -> Z -> Z -> Z -> Z -> (list Z) -> Z.
Variable cost_rta_uncompress2_spec : (list (ptr * Z)) -> (list (ptr * Z)) -> (list (ptr * Z)) -> ptr -> ptr -> Z -> Z -> Z -> Z -> Z -> (list Z) -> Z.
Variable cost_rta_memcmp_spec : (list (ptr * Z)) -> Z -> Z -> (list Z) -> (list Z) -> Z.
(*          (v6): the file pass's fstat / getcwd / errno costs (RtM2FileJKB's Variables) *)
Variable cost_rta_fstat_spec : (list (ptr * Z)) -> Z -> Z -> Z.
Variable cost_rta_getcwd_spec : (list (ptr * Z)) -> Z -> Z.
Variable cost_rta_errno_spec : (list (ptr * Z)) -> word -> Z.
Variable cost_rta_fsm_spec : Cl -> list (ptr * Z) -> Z -> Z -> Z -> mem -> Z.
(** deflate_step's rates and reserves (RtM2MemDefsJK / RtM2DStepFileDefsJK F4 r1's; 0 / one window at the fix) *)
Variable rpb rps nmd rpmax : Z.

(** the site bounds the AX assembly discharges *)
Hypothesis HRB0 : rpb = 0.
Hypothesis HRS0 : rps = 0.
Hypothesis HRPM : rpmax <= CT_CALL.
Hypothesis HNMD : nmd <= CT_CALL.
Hypothesis HMA : forall O n, 0 <= n -> cost_rta_malloc_spec O n <= CT_MB n.
Hypothesis HFR : forall O1 O2 p n, cost_rta_free_spec O1 O2 p n <= CT_CALL.
Hypothesis HMCH : forall O A c0 xs, cost_rta_memchr_cspec O A c0 xs <= CT_CALL.
Hypothesis HMCP : forall O1 O2 p k off S xs, cost_rta_memcpy_cspec O1 O2 p k off S xs <= CT_CALL.
Hypothesis HOP : forall O p k xs, cost_rta_open_spec O p k xs <= CT_CALL.
Hypothesis HRD : forall O1 O2 b k fd want, cost_rta_read_spec O1 O2 b k fd want <= 0.
Hypothesis HCL : forall O fd, cost_rta_close_spec O fd <= CT_CALL.
Hypothesis HRI : forall O pl R PL, cost_rta_run_init_spec O pl R PL <= ri_b pl.
Hypothesis HSD : forall O r R PL total, cost_rta_stream_done_spec O r R PL total <= CT_CALL.
Hypothesis HRE : forall O r R PL fin, cost_rta_run_end_spec O r R PL fin <= CT_CALL.
Hypothesis HFF : forall c0 O FF, cost_rta_fsfree_spec c0 O FF <= CT_CALL.
Hypothesis HSC : forall O A, cost_rta_shclr_spec O A <= CT_CALL.
Hypothesis HBD : forall O n, cost_rta_bound_spec O n <= CT_CALL.
Hypothesis HZB : forall n, 0 <= n <= RT_INPUT_CAP -> 0 <= zc_bound z n <= RT_INPUT_CAP + 2 ^ 17.
(** compress2 at the one-shot site (its AX cost:        's RtC2AXJK re-cut; pre-F4 ZC2J_COST is about 7.38e8) *)
Hypothesis HC2 : forall (pl : rt_plan) (data : list Z) p L Src, rlen data <= RT_INPUT_CAP ->
  cost_rta_compress2_spec [] [] p (zc_bound z (Z.of_nat (length data))) L Src (s_level (p_set pl)) data <= CT_CALL.
(** uncompress2 at the one-shot site, at a source within compressBound (U8 r3's guard) *)
Hypothesis HU2 : forall (data : list Z) q p L1 L2 cb, rlen data <= RT_INPUT_CAP ->
  Z.of_nat (length cb) <= zc_bound z (Z.of_nat (length data)) ->
  cost_rta_uncompress2_spec [] [] [] q p (if Z.of_nat (length data) =? 0 then 1 else Z.of_nat (length data))
    (zc_bound z (Z.of_nat (length data))) (Z.of_nat (length data)) L1 L2 cb <= CT_BIG.
Hypothesis HMC : forall O A B xs ys, cost_rta_memcmp_spec O A B xs ys <= CT_CALL.
(*          (v6): each at one call site budget *)
Hypothesis HFS : forall O fd ST, cost_rta_fstat_spec O fd ST <= CT_CALL.
Hypothesis HGC : forall O B, cost_rta_getcwd_spec O B <= CT_CALL.
Hypothesis HER : forall O x, cost_rta_errno_spec O x <= CT_CALL.
Hypothesis HFM : forall c0 O A n FF0 m0, cost_rta_fsm_spec c0 O A n FF0 m0 <= CT_CALL.

(** U6 RtM2MemJK's MSITE at mscost_tab *)
Lemma MSITE_of : forall (pl : rt_plan) (fuel : nat) (data : list Z),
  exists wI wSD wE wRel : Z,
    0 <= wI /\ 0 <= wSD /\ 0 <= wE /\ 0 <= wRel
    /\ wI + (rpmax + (rpb + rps) * rlen data + rps + nmd) + wSD + wE + wRel <= mscost_tab ri_b pl fuel data
    /\ (forall R PL, cost_rta_run_init_spec [] pl R PL <= wI)
    /\ (forall r R PL total, cost_rta_stream_done_spec [] r R PL total <= wSD)
    /\ (forall r R PL fin, cost_rta_run_end_spec [] r R PL fin <= wE)
    /\ (forall c0 FF, cost_rta_fsfree_spec c0 [] FF <= wRel)
    /\ (forall A, cost_rta_shclr_spec [] A <= wRel).
Proof.
  intros pl fuel data. exists (CT_RI ri_b pl), CT_CALL, CT_CALL, CT_CALL.
  pose proof CT_nn as (C0 & _ & _). pose proof (CT_RI_ge ri_b pl) as (RG1 & RG2).
  pose proof (ms_sites ri_b pl fuel data) as MS. rewrite HRB0, HRS0.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [lia|].
  split; [intros R PL; pose proof (HRI [] pl R PL); lia|].
  split; [intros; apply HSD|]. split; [intros; apply HRE|].
  split; [intros; apply HFF| intros; apply HSC].
Qed.

(** U7 r3 RtM2FileJK's FSITE at fscost_tab *)
Lemma FSITE_of : forall (pl : rt_plan) (fuel : nat) (data : list Z),
  exists wC wL wP : Z, (0 <= wL <= wC) /\ 0 <= wP
    /\ wP + rpmax + nmd + 2 * Z.of_nat fuel * wL + 25 * wC <= fscost_tab ri_b pl fuel data
    /\ (forall O, cost_rta_malloc_spec O RT_PIECE_MAX <= wC)
    /\ (forall O, cost_rta_malloc_spec O (rlen data + 1) <= wP)
    /\ (forall O1 O2 p n, cost_rta_free_spec O1 O2 p n <= wC)
    /\ (forall O A c0, cost_rta_memchr_cspec O A c0 data <= wC)
    /\ (forall O1 O2 p k off S, cost_rta_memcpy_cspec O1 O2 p k off S data <= wC)
    /\ (forall O p k, cost_rta_open_spec O p k data <= wC)
    /\ (forall O1 O2 b k fd want, 0 <= want <= RT_PIECE_MAX -> cost_rta_read_spec O1 O2 b k fd want <= wL)
    /\ (forall O fd, cost_rta_close_spec O fd <= wC)
    /\ (forall O R PL, cost_rta_run_init_spec O pl R PL <= wC)
    /\ (forall O r R PL total, cost_rta_stream_done_spec O r R PL total <= wC)
    /\ (forall O r R PL fin, cost_rta_run_end_spec O r R PL fin <= wC)
    /\ rpb * RT_PIECE_MAX + rps <= wL
    /\ (forall c0 O FF, cost_rta_fsfree_spec c0 O FF <= wC)
    /\ (forall O A, cost_rta_shclr_spec O A <= wC)
    (*          (v6): fstat, getcwd, errno, memcmp (RtM2FileJKB's FSITE) *)
    /\ (forall O fd ST, cost_rta_fstat_spec O fd ST <= wC)
    /\ (forall O B, cost_rta_getcwd_spec O B <= wC)
    /\ (forall O x, cost_rta_errno_spec O x <= wC)
    /\ (forall O A B xs ys, cost_rta_memcmp_spec O A B xs ys <= wC).
Proof.
  intros pl fuel data. exists (CT_RI ri_b pl), 0, (CT_MB (rlen data + 1)).
  assert (R0 : 0 <= rlen data) by (unfold rlen; lia).
  pose proof CT_nn as (C0 & _ & CM). pose proof CT_MB_piece as CP.
  pose proof (CT_RI_ge ri_b pl) as (RG1 & RG2).
  pose proof (fs_sites ri_b pl fuel data) as FS.
  split; [lia|]. split; [apply CM; lia|].
  split; [lia|].
  split; [intros O; pose proof (HMA O RT_PIECE_MAX ltac:(unfold RT_PIECE_MAX; lia)); lia|].
  split; [intros O; apply HMA; lia|].
  split; [intros; pose proof (HFR O1 O2 p n); lia|].
  split; [intros; pose proof (HMCH O A c0 data); lia|].
  split; [intros; pose proof (HMCP O1 O2 p k off S data); lia|].
  split; [intros; pose proof (HOP O p k data); lia|].
  split; [intros; apply HRD|].
  split; [intros; pose proof (HCL O fd); lia|].
  split; [intros; pose proof (HRI O pl R PL); lia|].
  split; [intros; pose proof (HSD O r R PL total); lia|].
  split; [intros; pose proof (HRE O r R PL fin); lia|].
  split; [rewrite HRB0, HRS0; lia|].
  split; [intros; pose proof (HFF c0 O FF); lia|].
  split; [intros; pose proof (HSC O A); lia|].
  split; [intros; pose proof (HFS O fd ST); lia|]. split; [intros; pose proof (HGC O B); lia|].
  split; [intros; pose proof (HER O x); lia| intros; pose proof (HMC O A B xs ys); lia].
Qed.

(** U8 r3 RtM2WholeJK's WSITE at wcost_tab *)
Lemma WSITE_of : forall (pl : rt_plan) (data : list Z), rlen data <= RT_INPUT_CAP ->
  exists wB wM1 wC wM2 wU wMC wF1 wF2 : Z,
    0 <= wB /\ 0 <= wM1 /\ 0 <= wC /\ 0 <= wM2 /\ 0 <= wU /\ 0 <= wMC /\ 0 <= wF1 /\ 0 <= wF2
    /\ wB + wM1 + wC + wM2 + wU + wMC + wF1 + wF2 <= wcost_tab pl data
    /\ cost_rta_bound_spec [] (Z.of_nat (length data)) <= wB
    /\ cost_rta_malloc_spec [] (zc_bound z (Z.of_nat (length data))) <= wM1
    /\ (forall p L Src, cost_rta_compress2_spec [] [] p (zc_bound z (Z.of_nat (length data))) L Src
                          (s_level (p_set pl)) data <= wC)
    /\ (forall p, cost_rta_malloc_spec [(p, zc_bound z (Z.of_nat (length data)))]
                    (if Z.of_nat (length data) =? 0 then 1 else Z.of_nat (length data)) <= wM2)
    /\ (forall q p L1 L2 cb, Z.of_nat (length cb) <= zc_bound z (Z.of_nat (length data)) ->
                          cost_rta_uncompress2_spec [] [] [] q p
                               (if Z.of_nat (length data) =? 0 then 1 else Z.of_nat (length data))
                               (zc_bound z (Z.of_nat (length data))) (Z.of_nat (length data)) L1 L2 cb <= wU)
    /\ (forall q p Aq Bp xs, cost_rta_memcmp_spec
                               [(q, if Z.of_nat (length data) =? 0 then 1 else Z.of_nat (length data));
                                (p, zc_bound z (Z.of_nat (length data)))] Aq Bp xs data <= wMC)
    /\ (forall q p, cost_rta_free_spec [] [(p, zc_bound z (Z.of_nat (length data)))] q
                      (if Z.of_nat (length data) =? 0 then 1 else Z.of_nat (length data)) <= wF1)
    /\ (forall p, cost_rta_free_spec [] [] p (zc_bound z (Z.of_nat (length data))) <= wF2).
Proof.
  intros pl data HL.
  exists CT_CALL, (CT_MB (RT_INPUT_CAP + 2 ^ 17)), CT_CALL, (CT_MB RT_INPUT_CAP), CT_BIG, CT_CALL, CT_CALL, CT_CALL.
  pose proof CT_nn as (C0 & B0 & CM).
  assert (L0 : 0 <= Z.of_nat (length data) <= RT_INPUT_CAP) by (unfold rlen in HL; lia).
  pose proof (HZB _ L0) as ZB.
  pose proof (ws_sites pl data HL) as WS.
  split; [lia|]. split; [apply CM; unfold RT_INPUT_CAP; lia|]. split; [lia|]. split; [apply CM; unfold RT_INPUT_CAP; lia|].
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [lia|].
  split; [apply HBD|].
  split; [eapply Z.le_trans; [apply HMA; lia| apply CT_MB_mono; lia]|].
  split; [intros; apply HC2; exact HL|].
  split; [intros p; eapply Z.le_trans; [apply HMA; destruct (Z.of_nat (length data) =? 0); lia|];
          apply CT_MB_mono; destruct (Z.of_nat (length data) =? 0); unfold RT_INPUT_CAP in *; lia|].
  split; [intros; apply HU2; assumption|].
  split; [intros; apply HMC|].
  split; [intros; apply HFR| intros; apply HFR].
Qed.

(** U8 r3 RtM2WholeJK's WS0 *)
Lemma WS0_of : forall (pl : rt_plan) (data : list Z), 0 <= wcost_tab pl data.
Proof. exact HW0_tab. Qed.

(** UA_rt_plan_chainJK's PCOST at pcost_tab *)
Lemma PCOST_of : forall c0 O A n FF0 m0, cost_rta_fsm_spec c0 O A n FF0 m0 <= pcost_tab.
Proof. intros. pose proof pc_site. pose proof (HFM c0 O A n FF0 m0). lia. Qed.

End Sites.

(** ** 2a. The B instance's costs that do not read the run pair (RtCostSitesAX r4's section 2, B names) *)
Module RTB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.

(** HMA at B malloc's least cost (the B malloc bridge's COSTM: W5B's mcost n) *)
Lemma HMA_BX : forall n, 0 <= n -> RTB.mcost n <= CT_MB n.
Proof. intros n H. apply mcost_le_MB; lia. Qed.

(** HZB at the model: zc_bound is rt_cbound, at most 268,517,400 below the cap (A's cbound_le_AX, word for word) *)
Lemma cbound_le_BX : forall n, 0 <= n <= RT_INPUT_CAP ->
  0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.D5Compress2.rt_cbound n <= RT_INPUT_CAP + 2 ^ 17.
Proof.
  intros n Hn. unfold RT_INPUT_CAP in *.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.D5Compress2.rt_cbound,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro.zr_deflate_bound.
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro.zr_wraplen 15) with 6.
  rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 12) with 4096. change (2 ^ 14) with 16384. change (2 ^ 25) with 33554432.
  assert (A1 : 0 <= n / 4096 <= 65536) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  assert (A2 : 0 <= n / 16384 <= 16384) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  assert (A3 : 0 <= n / 33554432 <= 8) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  lia.
Qed.

Lemma HZB_BX : forall CE AR cu u2win n, 0 <= n <= RT_INPUT_CAP ->
  0 <= zc_bound (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.rzc_specA CE AR cu u2win) n <= RT_INPUT_CAP + 2 ^ 17.
Proof.
  intros CE AR cu u2win n H.
  change (zc_bound (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.rzc_specA CE AR cu u2win) n)
    with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.D5Compress2.rt_cbound n).
  apply cbound_le_BX; exact H.
Qed.

(** uncompress2's B AX cost (RtU2BXJK.u2_costAX = RtU2JSB.ZHC_U2_COSTn k (length cb)) within the bound *)
Lemma U2_le_BX : forall k cbl, 0 <= k <= RT_INPUT_CAP -> 0 <= cbl <= RT_INPUT_CAP + 2 ^ 17 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2JSB.ZHC_U2_COSTn k cbl <= CT_BIG.
Proof.
  intros k cbl Hk Hc.
  assert (M : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2JSB.ZHC_U2_COSTn k cbl
              <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2JSB.ZHC_U2_COSTn RT_INPUT_CAP (RT_INPUT_CAP + 2 ^ 17))
    by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2JSB.ZHC_U2_COSTn,
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2JSB.ZA_INFL_COSTn; lia).
  assert (C : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2JSB.ZHC_U2_COSTn RT_INPUT_CAP (RT_INPUT_CAP + 2 ^ 17)
              <= CT_BIG) by (unfold CT_BIG; vm_compute; discriminate).
  lia.
Qed.

(** HU2 at B uncompress2's AX cost body (RtU2BXJK.u2_costAX .. cb := RtU2JSB.ZHC_U2_COSTn k (length cb)), under
    U8's guard, at the model's zc_bound *)
Lemma HU2_BX : forall CE AR cu u2win (data : list Z) (cb : list Z),
  rlen data <= RT_INPUT_CAP ->
  Z.of_nat (length cb)
    <= zc_bound (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.rzc_specA CE AR cu u2win) (Z.of_nat (length data)) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2JSB.ZHC_U2_COSTn
    (if Z.of_nat (length data) =? 0 then 1 else Z.of_nat (length data)) (Z.of_nat (length cb)) <= CT_BIG.
Proof.
  intros CE AR cu u2win data cb HL Hcb.
  assert (L0 : 0 <= Z.of_nat (length data) <= RT_INPUT_CAP) by (unfold rlen in HL; lia).
  pose proof (HZB_BX CE AR cu u2win _ L0) as ZB.
  apply U2_le_BX.
  - destruct (Z.of_nat (length data) =? 0); unfold RT_INPUT_CAP in *; lia.
  - lia.
Qed.
