(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtCostSitesAX — the AX assembly's cost side (g-residue,           ;           s2   ).  NEW.
    The four walks' site premises at        's costs (ZL2W/RtCostTabAX r3), each stated word for word as its walk's
    Hypothesis with the walk's mode cost replaced by the table's:
    - [MSITE_of]:        's U6 RtM2MemJK MSITE (         ), at mscost_tab, rpb = rps = 0, wI = CT_RI pl;
    - [FSITE_of]: unit-d's U7 r3 RtM2FileJK FSITE (deliver-u7-r2), at fscost_tab, wL = 0, wP = CT_MB (|data| + 1),
      wC = CT_RI pl;
    - [WSITE_of] / [WS0_of]: unit-d's U8 r3 RtM2WholeJK WSITE / WS0 (the uncompress2 clause guarded by
      [length cb <= zc_bound ..]), at wcost_tab;
    - [PCOST_of]: UA_rt_plan_chainJK's PCOST (        ), at pcost_tab.
    Each takes its callees' site bounds as hypotheses: the per-call budget CT_CALL; run_init at the plan's [ri_b];
    a malloc of n bytes at CT_MB n; uncompress2 at CT_BIG; read at 0; zc_bound below the cap at RT_INPUT_CAP + 2^17.
    At the AX instance each holds at the least cost each bridge allows (KFIX stage: 0; malloc mcost n; run_init
    RtRunInitKA.cost_riAX; zc_bound = rt_cbound <= 268,517,400 by live RtPairADrvNR.cbound_le; uncompress2
    RtU2AXJK.u2_costAX = ZHC_U2_COSTn k (length cb) at a source within the bound: [HU2_AX]).
    r4 (g-residue                  ,           s2): [HU2] and [WSITE_of] carry U8 r3's guard
    [length cb <= zc_bound ..] on the uncompress2 clause (r3 stated it at every cb, false at AX); [HU2_AX] new. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.RtM2DefsA
  AsanOnly.ZL2W.RtCostTabAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_iface.
(* section 2: the AX instance's costs (KFIX world) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtRunInitKA
  AsanOnly.ZL2W.RtRunEndKA AsanOnly.ZL2W.RtU2J AsanOnly.ZL2W.RtC2JS AsanOnly.ZL2W.RtDinitAXJK
  AsanOnly.ZL2W.RtIinitAXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtDendAXJK
  AsanOnly.ZL2W.RtIendAXJK AsanOnly.ZL2W.RtU2AXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA Core.ZL2.D5Compress2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AR.A.Zr_dinit_ifaceAR
  Asan.W5AR.P.ZAr_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_infl_defs_tac.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Z_infl_defs_tac.slia_W5N_P_Z_infl_defs. (* slia
  pin (        applier): winner W5N/P/Z_infl_defs.v *)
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
(*            (v6): the file pass's fstat / getcwd / errno costs (RtM2FileJK's Variables) *)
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
(*            (v6): each at one call site budget *)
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
Proof using St ptr Cl z ri_b cost_rta_run_init_spec cost_rta_stream_done_spec cost_rta_run_end_spec cost_rta_fsfree_spec cost_rta_shclr_spec rpb rps nmd rpmax HRB0 HRS0 HRPM HNMD HRI HSD HRE HFF HSC.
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
      (*            (v6): fstat, getcwd, errno, memcmp (RtM2FileJK's FSITE) *)
      /\ (forall O fd ST, cost_rta_fstat_spec O fd ST <= wC)
      /\ (forall O B, cost_rta_getcwd_spec O B <= wC)
      /\ (forall O x, cost_rta_errno_spec O x <= wC)
      /\ (forall O A B xs ys, cost_rta_memcmp_spec O A B xs ys <= wC).
Proof using St ptr Cl z ri_b cost_rta_malloc_spec cost_rta_free_spec cost_rta_memchr_cspec cost_rta_memcpy_cspec cost_rta_open_spec cost_rta_read_spec cost_rta_close_spec cost_rta_run_init_spec cost_rta_stream_done_spec cost_rta_run_end_spec cost_rta_fsfree_spec cost_rta_shclr_spec cost_rta_memcmp_spec cost_rta_fstat_spec cost_rta_getcwd_spec cost_rta_errno_spec rpb rps nmd rpmax HRB0 HRS0 HRPM HNMD HMA HFR HMCH HMCP HOP HRD HCL HRI HSD HRE HFF HSC HMC HFS HGC HER.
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

(** ** 2. The AX instance's costs: each site bound above, at the least cost each bridge allows (KFIX world) *)
 Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.map_cbv_get ::= let g := lazymatch goal
   with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tget
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Frame.mkR] in g in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.set_concl g'. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.map_cbv_set ::= let g := lazymatch goal
   with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tset
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Frame.mkR] in g in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.set_concl g'. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.solve_load ::= first [
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.solve_load_base |
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.solve_load_image ]. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store ::= lazymatch goal with
   | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Exec.evt ?segs ?Q
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.MState.MS ?R ?F ?pc ?fc ?rv
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat
   ?kn)) ?bs) ?ro) => let c' :=
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cell_of_bytes bs in let n := eval cbv
   in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize c') in lazymatch goal with |
   H : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A ?cs0 |- _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_gc;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.split_for_access H segs m A cs0 kn n;
   let cs := lazymatch type of H with
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells _ _ _ ?cs => cs end in let c
   := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.eval_cell_at cs kn in lazymatch c
   with Corelib.Init.Datatypes.Some ?c0 => let HB := fresh "HB" in let kz := eval cbv in (Stdlib.ZArith.BinInt.Z.of_nat
   kn) in first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_worthy cs;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_get
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_szC A cs H ltac:(fun L S s =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_bound
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_bound segs m
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells A cs L H ltac:(fun B sn =>
   pose proof (B : (0 <= A /\ A + Stdlib.ZArith.BinInt.Z.of_nat sn <= 2 ^ 64)%Z) as HB; change
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A L) in H; try
   lazymatch goal with | HI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.mem_inv segs
   m |- _ => apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_inv_store_cbytes
   segs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_store_ok segs m A L kn c0 _
   H); [ exact (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell) (Corelib.Init.Datatypes.Some
   c0)) | reflexivity ] ] end; change bs with
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'); let H' := fresh "CH" in
   pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_write segs m A L
   kn c0 c' H (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell) (Corelib.Init.Datatypes.Some
   c0)) (@Corelib.Init.Logic.eq_refl Corelib.Init.Datatypes.nat n) Corelib.Init.Logic.I) as H'; clear H; let cs' := eval
   cbv beta iota zeta delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb
   Stdlib.Arith.PeanoNat.Nat.sub] in
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd cs kn c') in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_succ A L
   constr:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd L kn c') s H'
   ltac:(fun L' S' => change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells
   segs (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) A cs') in H'; let T
   := fresh "zhT" in pose proof (Corelib.Init.Logic.I :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.ztgt A s kz) as T;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.store_ctx_pose
   Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c') ltac:(fun _ _ _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'))
   ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')); clear T; let m' := fresh
   "m" in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.gen_mem
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) m'; clear HB; try
   clear m; try rename H' into H))) | pose proof
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_bound segs m A cs H) as HB;
   cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cells_size
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.add]
   in HB; try lazymatch goal with | HI :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.mem_inv segs m |- _ => apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_inv_store_cbytes segs m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_store_ok segs m A cs kn c0 _
   H); [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cells_cbv; reflexivity |
   reflexivity] ] end; change bs with
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'); let H' := fresh "CH" in
   pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_write segs m A cs
   kn c0 c' H ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cells_cbv;
   reflexivity) ltac:(reflexivity) Corelib.Init.Logic.I) as H'; clear H; cbv beta iota zeta delta
   [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb
   Stdlib.Arith.PeanoNat.Nat.sub] in H';
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.store_ctx_pose
   Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c') ltac:(fun _ _ _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'))
   ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')); let m' := fresh "m" in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.gen_mem
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) m'; clear HB; try
   clear m; try rename H' into H ] end end end. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store_opt ::= lazymatch goal
   with | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Exec.evt ?segs _
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.MState.MS _ _ _ _ _
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat
   _)) _) _) => match goal with | H :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A _ |- _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store | _ => idtac end | _ =>
   idtac end.
 Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.map_cbv_get ::= let g := lazymatch goal
   with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tget
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Frame.mkR] in g in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.set_concl g'. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.map_cbv_set ::= let g := lazymatch goal
   with |- ?g => g end in let g' := eval cbv beta iota delta [LinuxProcessSemantics.Riscv.Prelude.tset
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Frame.mkR] in g in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.set_concl g'. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.solve_load ::= first [
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.solve_load_base |
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.solve_load_image ]. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store ::= lazymatch goal with
   | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Exec.evt ?segs ?Q
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.MState.MS ?R ?F ?pc ?fc ?rv
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat
   ?kn)) ?bs) ?ro) => let c' :=
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cell_of_bytes bs in let n := eval cbv
   in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize c') in lazymatch goal with |
   H : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A ?cs0 |- _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_gc;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.split_for_access H segs m A cs0 kn n;
   let cs := lazymatch type of H with
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells _ _ _ ?cs => cs end in let c
   := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.eval_cell_at cs kn in lazymatch c
   with Corelib.Init.Datatypes.Some ?c0 => let HB := fresh "HB" in let kz := eval cbv in (Stdlib.ZArith.BinInt.Z.of_nat
   kn) in first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_worthy cs;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_get
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_szC A cs H ltac:(fun L S s =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_bound
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_bound segs m
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells A cs L H ltac:(fun B sn =>
   pose proof (B : (0 <= A /\ A + Stdlib.ZArith.BinInt.Z.of_nat sn <= 2 ^ 64)%Z) as HB; change
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A L) in H; try
   lazymatch goal with | HI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.mem_inv segs
   m |- _ => apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_inv_store_cbytes
   segs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_store_ok segs m A L kn c0 _
   H); [ exact (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell) (Corelib.Init.Datatypes.Some
   c0)) | reflexivity ] ] end; change bs with
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'); let H' := fresh "CH" in
   pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_write segs m A L
   kn c0 c' H (@Corelib.Init.Logic.eq_refl (Corelib.Init.Datatypes.option
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell) (Corelib.Init.Datatypes.Some
   c0)) (@Corelib.Init.Logic.eq_refl Corelib.Init.Datatypes.nat n) Corelib.Init.Logic.I) as H'; clear H; let cs' := eval
   cbv beta iota zeta delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb
   Stdlib.Arith.PeanoNat.Nat.sub] in
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd cs kn c') in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.zh_succ A L
   constr:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd L kn c') s H'
   ltac:(fun L' S' => change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells
   segs (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) A cs') in H'; let T
   := fresh "zhT" in pose proof (Corelib.Init.Logic.I :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.ztgt A s kz) as T;
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.store_ctx_pose
   Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c') ltac:(fun _ _ _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'))
   ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')); clear T; let m' := fresh
   "m" in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.gen_mem
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) m'; clear HB; try
   clear m; try rename H' into H))) | pose proof
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_bound segs m A cs H) as HB;
   cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cells_size
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.add]
   in HB; try lazymatch goal with | HI :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.mem_inv segs m |- _ => apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_inv_store_cbytes segs m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) c') in HI; [ | exact Corelib.Init.Logic.I | apply
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_store_ok segs m A cs kn c0 _
   H); [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cells_cbv; reflexivity |
   reflexivity] ] end; change bs with
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'); let H' := fresh "CH" in
   pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells_write segs m A cs
   kn c0 c' H ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.cells_cbv;
   reflexivity) ltac:(reflexivity) Corelib.Init.Logic.I) as H'; clear H; cbv beta iota zeta delta
   [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cell_upd
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.csize Stdlib.Arith.PeanoNat.Nat.eqb
   Stdlib.Arith.PeanoNat.Nat.sub] in H';
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.store_ctx_pose
   Corelib.Init.Datatypes.true (A + Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c') ltac:(fun _ _ _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c'))
   ltac:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.transport_chunks segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c');
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.footprint_after_store segs m (A +
   Stdlib.ZArith.BinInt.Z.of_nat kn)%Z
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')); let m' := fresh "m" in
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.gen_mem
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (A + Stdlib.ZArith.BinInt.Z.of_nat
   kn)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Cells.cbytes c')) m'; clear HB; try
   clear m; try rename H' into H ] end end end. Ltac
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store_opt ::= lazymatch goal
   with | |- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Exec.evt ?segs _
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.MState.MS _ _ _ _ _
   (LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.write_to_mem ?m
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Mem.wa (?A + Stdlib.ZArith.BinInt.Z.of_nat
   _)) _) _) => match goal with | H :
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.rw_cells segs m A _ |- _ =>
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.mem_after_store | _ => idtac end | _ =>
   idtac end.

(** HMA at malloc's least cost (RtMallocKAX COSTM: mcost n) *)
Lemma HMA_AX : forall n, 0 <= n ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.mcost n <= CT_MB n.
Proof. intros n H. apply mcost_le_MB; lia. Qed.

Lemma mcost_le_2p27 : forall n, n <= 131072 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.mcost n <= 2 ^ 27.
Proof. intros n H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.mcost.
  destruct (Z.leb_spec n 64512); lia. Qed.

(** deflateInit2_'s AX cost is at most five 2^27 blocks at any window 9..15 and memLevel 1..9 *)
Lemma dinit_le : forall wb ml, 9 <= wb <= 15 -> 1 <= ml <= 9 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.Zr_dinit_ifaceAR.ZA_DINITAR_COST wb ml <= 5 *
  2 ^ 27 + 16.
Proof.
  intros wb ml HW HM. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.Zr_dinit_ifaceAR.ZA_DINITAR_COST,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.Zr_dinit_ifaceAR.wsAR,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.Zr_dinit_ifaceAR.hsAR,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.Zr_dinit_ifaceAR.lbAR.
  rewrite !Z.shiftl_1_l.
  assert (W1 : 0 < 2 ^ wb <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg; lia| apply Z.pow_le_mono_r; lia]).
  assert (H1 : 0 < 2 ^ (ml + 7) <= 2 ^ 16) by (split; [apply Z.pow_pos_nonneg; lia| apply Z.pow_le_mono_r; lia]).
  assert (L1 : 0 < 2 ^ (ml + 6) <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg; lia| apply Z.pow_le_mono_r; lia]).
  pose proof (mcost_le_2p27 5968 ltac:(lia)).
  pose proof (mcost_le_2p27 (2 * 2 ^ wb) ltac:(lia)).
  pose proof (mcost_le_2p27 (2 * 2 ^ (ml + 7)) ltac:(lia)).
  pose proof (mcost_le_2p27 (4 * 2 ^ (ml + 6)) ltac:(lia)).
  lia.
Qed.

(** a decoded plan's settings: memLevel 1..9, deflate window bits (as deflateInit2_'s arm reads them) 9..15 *)
Lemma settings_bounds : forall c,
  1 <= s_mem (fst (settings_decode c)) <= 9
  /\ 9 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.P.ZAr_dinit_model.arm_wbits (s_wbits (fst
    (settings_decode c))) <= 15.
Proof.
  intros c. unfold settings_decode.
  destruct (rd8 c) as [b0 c0]. destruct (rd8 c0) as [b1 c1]. destruct (rd8 c1) as [b2 c2].
  destruct (rd8 c2) as [b3 c3]. destruct (rd8 c3) as [b4 c4]. destruct (rd8 c4) as [b5 c5].
  cbn [fst s_mem s_wbits].
  pose proof (Z.mod_pos_bound b4 9 ltac:(lia)). pose proof (Z.mod_pos_bound b2 3 ltac:(lia)).
  pose proof (Z.mod_pos_bound b3 8 ltac:(lia)). pose proof (Z.mod_pos_bound b3 7 ltac:(lia)).
  split; [lia|].
  assert (F : b2 mod 3 = 0 \/ b2 mod 3 = 1 \/ b2 mod 3 = 2) by lia.
  unfold wbits_of, window_of.
  destruct F as [F|[F|F]]; rewrite F; cbv [Z.eqb Pos.eqb];
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.P.ZAr_dinit_model.arm_wbits,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.P.ZAr_dinit_model.arm_w;
    repeat (match goal with
            | |- context [if (?a <? ?b) then _ else _] => destruct (Z.ltb_spec a b)
            | |- context [if (?a =? ?b) then _ else _] => destruct (Z.eqb_spec a b)
            end; cbv beta iota); lia.
Qed.

Lemma pset_decode : forall d, p_set (fst (plan_decode d)) = fst (settings_decode d).
Proof.
  intros d. unfold plan_decode.
  destruct (settings_decode d) as [s c1]. destruct (rd8 c1) as [m c2]. destruct (rd8 c2) as [bd c3].
  destruct (steps_of RT_STEPS dflush_of c3) as [ds c4]. destruct (rd8 c4) as [bi c5].
  destruct (steps_of RT_STEPS iflush_of c5) as [is c6]. reflexivity.
Qed.

(** run_init's budget: RtRunInitKA.cost_riAX reads only the plan (not the owned list or the run's addresses) *)
Definition ri_bAX (pl : rt_plan) : Z :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.cost_riAX [] pl 0 0.

Lemma HRI_AX : forall O pl R PL,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.cost_riAX O pl R PL <= ri_bAX pl.
Proof.
  intros O pl R PL. unfold ri_bAX,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.cost_riAX,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.cost_msAX,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.cost_maAX,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.dinit_costAX,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIinitAXJK.iinit_costAX.
  lia.
Qed.

(**        's HRIB at the AX instance: at a decoded plan run_init costs at most 975,175,696 <= 2^30 *)
Lemma HRIB_AX : forall d, ri_bAX (fst (plan_decode d)) <= 2 ^ 30.
Proof.
  intros d. unfold ri_bAX, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.cost_riAX,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.cost_msAX,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.cost_maAX,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.dinit_costAX,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIinitAXJK.iinit_costAX.
  rewrite pset_decode. destruct (settings_bounds d) as (BM & BW).
  pose proof (dinit_le _ _ BW BM) as DL.
  assert (E1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.mcost 7176 = 134217728)
    by reflexivity.
  assert (E2 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.mcost RT_PIECE_MAX =
    84934656) by reflexivity.
  rewrite E1, E2. lia.
Qed.

(** HRE at run_end's AX cost (RtRunEndKA.cost_reAX: deflateEnd's 16 + inflateEnd's 0 + a free's 0) *)
Lemma HRE_AX : forall CE AR cu u2win isown Ob r R PL fin,
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunEndKA.cost_reAX CE AR cu u2win isown Ob r
    R PL fin <= CT_CALL.
Proof.
  intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunEndKA.cost_reAX,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunEndKA.cost_frAX,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDendAXJK.dend_costAX,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIendAXJK.iend_costAX.
  unfold CT_CALL. cbv. discriminate.
Qed.

(** HC2 at compress2's AX cost (       's RtC2AXJK r2b: RtC2JS.ZC2J_COST) *)
Lemma HC2_AX : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtC2JS.ZC2J_COST <= CT_CALL.
Proof. unfold CT_CALL. cbv. discriminate. Qed.

(** HZB at the AX model: zc_bound is rt_cbound (as RtBoundKAX l.91), at most 268,517,400 below the cap
    (live RtPairADrvNR.cbound_le's proof) *)
Lemma cbound_le_AX : forall n, 0 <= n <= RT_INPUT_CAP ->
  0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D5Compress2.rt_cbound n <= RT_INPUT_CAP + 2 ^
    17.
Proof.
  intros n Hn. unfold RT_INPUT_CAP in *.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D5Compress2.rt_cbound,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZRepro.zr_deflate_bound.
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZRepro.zr_wraplen 15) with 6.
  rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 12) with 4096. change (2 ^ 14) with 16384. change (2 ^ 25) with 33554432.
  assert (A1 : 0 <= n / 4096 <= 65536) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  assert (A2 : 0 <= n / 16384 <= 16384) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  assert (A3 : 0 <= n / 33554432 <= 8) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  lia.
Qed.

Lemma HZB_AX : forall CE AR cu u2win n, 0 <= n <= RT_INPUT_CAP ->
  0 <= zc_bound (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA CE AR cu u2win) n
    <= RT_INPUT_CAP + 2 ^ 17.
Proof.
  intros CE AR cu u2win n H.
  change (zc_bound (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA CE AR cu
    u2win) n)
    with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D5Compress2.rt_cbound n).
  apply cbound_le_AX; exact H.
Qed.

(** uncompress2's AX cost (RtU2AXJK.u2_costAX = ZHC_U2_COSTn k (length cb)) at a source no longer than the bound:
    the form HU2 needs once U8's WSITE guards cb by [length cb <= zc_bound ..] *)
Lemma U2_le_AX : forall k cbl, 0 <= k <= RT_INPUT_CAP -> 0 <= cbl <= RT_INPUT_CAP + 2 ^ 17 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2J.ZHC_U2_COSTn k cbl <= CT_BIG.
Proof.
  intros k cbl Hk Hc.
  assert (M : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2J.ZHC_U2_COSTn k cbl
              <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2J.ZHC_U2_COSTn RT_INPUT_CAP
                (RT_INPUT_CAP + 2 ^ 17))
    by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2J.ZHC_U2_COSTn,
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2J.ZA_INFL_COSTn; lia).
  assert (C : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2J.ZHC_U2_COSTn RT_INPUT_CAP
    (RT_INPUT_CAP + 2 ^ 17) <= CT_BIG)
    by (unfold CT_BIG; cbv; discriminate).
  lia.
Qed.

(** r4: HU2 at uncompress2's AX cost (RtU2AXJK.u2_costAX), under U8 r3's guard, at the AX model's zc_bound *)
Lemma HU2_AX : forall CE AR cu u2win (data : list Z) {ptr : Type} (q p : ptr) L1 L2 cb,
  rlen data <= RT_INPUT_CAP ->
  Z.of_nat (length cb)
    <= zc_bound (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA CE AR cu u2win)
      (Z.of_nat (length data)) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2AXJK.u2_costAX [] [] [] q p
    (if Z.of_nat (length data) =? 0 then 1 else Z.of_nat (length data))
    (zc_bound (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA CE AR cu u2win)
      (Z.of_nat (length data)))
    (Z.of_nat (length data)) L1 L2 cb <= CT_BIG.
Proof.
  intros CE AR cu u2win data ptr q p L1 L2 cb HL Hcb.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2AXJK.u2_costAX.
  assert (L0 : 0 <= Z.of_nat (length data) <= RT_INPUT_CAP) by (unfold rlen in HL; lia).
  pose proof (HZB_AX CE AR cu u2win _ L0) as ZB.
  apply U2_le_AX.
  - destruct (Z.of_nat (length data) =? 0); unfold RT_INPUT_CAP in *; lia.
  - lia.
Qed.
