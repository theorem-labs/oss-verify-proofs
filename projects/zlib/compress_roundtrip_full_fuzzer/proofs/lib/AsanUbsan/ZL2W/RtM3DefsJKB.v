(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM3DefsJKB — NEW, STATEMENTS ONLY (      ,           ; the B route's K forms,           s2 /           
             s4): RtM3DefsJK's budget-indexed M3 / M2 statements on the both image (RtImageB), over RtM3DefsB d1e.
    Premise for premise RtM3DefsJK's (the floor [kcr], the room base [rrm], the cost bound [<= kcr], [rrm + hneed <=
    LIVE_MAX] where the stretch allocates, [envGJ (glk kcr rrm)] at the pre and [envGJ (glk (kcr - cost) rrm)] at the
    post or to the continuation, [cin], KFIX F1's entry facts), with every PLAIN premise RtM3DefsB's word for word:
    - the B layout bounds (lo + 4384 <= sp; callee stacks below sp - 1696, the whole-file callees with the 16 bytes
      of rt_xmalloc's frame; fsstk below sp - 1696, d1d);
    - the B posts / pres (m3_postB, mm_postB, ri_preB, plan_postB), the entry rtb_entry_entry;
    - the B saved-register form [lfb_saved] and           's RtHarnCfB (harn_ent_ok at the driver's return        ,
      harn_sv_ok over lfb_saved);
    - JM is W5E.ImplJA's, envGJ is GzCallJB's, RT_iface is W5B's (as in        's RtM3DefsPKB).
    The plan part's K forms are NOT restated (              ,           s3): plan_postKB and plan_chain_stmtJKB are
           's ZL2W/RtM3DefsPKB, which this file Requires and uses.
    d2 (         ,         G10,           ): RtM3DefsB d2's v6 bounds, word for word: every callee stack bound is
    [sp - 1856] (was [sp - 1696]): the v6 real-arm frame is 1568 bytes. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtM2DefsB AsanUbsan.ZL2W.RtM2MemDefsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.UB_rt_entry_plan
  AsanUbsan.ZL2W.UB_rt_entry_mem AsanUbsan.ZL2W.RtM3DefsPB AsanUbsan.ZL2W.RtM3DefsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtM3DefsPKB.
(* RT_iface is Required, not Imported: its entry constants would shadow RtMProg's effects (as in RtM3DefsJK) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.GzCallJB.
(* KFIX F1 at B: the harness's entry facts (          's carry) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtHarnCfB.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section M3JKB.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : RT_iface.rt_sig.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cstk : rt_callee -> Z.
Variable hstk : rt_hcallee -> Z.
Variable fcstk : Z.
Variable fsstk : Z.
Variable ffr : Cl -> St -> Z -> Prop.
Variable ffresh : Cl -> St -> mem -> Z -> Prop.
Variable ffrel : St -> mem -> Prop.
Variable ffcells : Cl -> Z -> list (Z * Z).
Variable ffheld : Cl -> St -> mem -> Z -> Prop.
(** the budget-indexed link family (credit floor, room base), at the env's arguments *)
Variable glk : Z -> Z -> RT_iface.rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
(** the cost bounds and the harness's peak own-block count *)
Variable hcost : nat -> list Z -> Z.
Variable pcost : Z.
Variable wcost : rt_plan -> list Z -> Z.
Variable mscost : rt_plan -> nat -> list Z -> Z.
Variable fscost : rt_plan -> nat -> list Z -> Z.
Variable hneed : Z.
(** the data's chunk, stack- and state-free; declared last *)
Variable cin : Cl -> Z -> Z -> Prop.

Local Notation m3_post := (m3_postB env frame ffr ffrel ffcells).
Local Notation plan_post := (plan_postB env frame client ffr ffrel ffcells ffheld).
Local Notation plan_postK := (plan_postKB env frame client ffr ffrel ffcells ffheld cin).
Local Notation mm_post := (mm_postB env frame ffr ffrel ffcells).
Local Notation ri_pre := (ri_preB env frame client ffr ffrel ffcells ffheld).
Local Notation JMs := (JM step nexit silent MR RT).

(** the walks' ghost invariant at a floor and a room base (GzCallJB's envGJ, link := glk k R) *)
Local Notation envGk k R := (GzCallJB.envGJ RT (glk k R)).

(** m3_postB, and the ghost invariant at the return, at floor [k] *)
Definition m3_postJKB (k R : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) : Z -> St -> RT_iface.rts RT -> machine_state -> Prop :=
  fun r s' Σ' ms' => m3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo r s' ms'
                     /\ envGk k R Σ' c s' (ms_mem ms') [] sp tp lo.

(** the harness's return after an evt stretch: mm_postB and the ghost invariant at its end, at floor [k] *)
Definition mm_postJKB {Rt : Type} (k R : Z) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z)
    (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
    : Rt -> St -> RT_iface.rts RT -> machine_state -> Prop :=
  fun _ s' Σ' ms' =>
    evt psegs (fun ms2 => mm_post c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s' ms2
                          /\ envGk k R Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms'.

(** ** M3 at J on the both image, budget-indexed: the run spends at most [hcost fuel input] *)
Definition m3B_stmtJK : Prop :=
  forall (kcr rrm : Z) (fuel : nat)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo D SZ : Z) (bs : list byte)
    (Σ : RT_iface.rts RT),
  hcost fuel (map (fun b => bv_unsigned b) bs) <= kcr -> rrm + hneed <= RT_iface.LIVE_MAX ->
  env c s m [] sp tp lo -> envGk kcr rrm Σ c s m [] sp tp lo ->
  frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 ->
  0 <= lo -> lo + 4384 <= bv_unsigned sp ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned sp - 1856) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp - 1856) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp - 1856 ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp - 1856 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> client c s sp D SZ -> cin c D SZ -> acc psegs m D SZ ->
  zfree m lo (bv_unsigned sp) ->
  (exists FF0, ffresh c s m FF0 /\ (D + SZ <= FF0 \/ FF0 + rta_ff_size <= D)
               /\ (D + SZ <= shad FF0 \/ shad FF0 + rta_ff_sh <= D)) ->
  SZ <= 2 ^ 29 ->
  (* KFIX F1 at B: entered from the driver's call (return        ), its s0 a stop *)
  RtHarnCfB.harn_ent_ok ra s0 sp ->
  JMs (rt_fuzz_one e z fuel (map (fun b => bv_unsigned b) bs)) s
    (m3_postJKB (kcr - hcost fuel (map (fun b => bv_unsigned b) bs)) rrm ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       c s m lo)
    Σ (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtb_entry_entry) fc None m (seg_rom psegs)).

(** the plan chain at K is        's [plan_chain_stmtJKB] (RtM3DefsPKB), not restated here *)

(** ** whole-file mode's one-shot round trip, budget-indexed, in continuation form *)
Definition m2_whole_stmtJKB : Prop :=
  forall (kcr rrm : Z) {Bt : Type} (K : @M St Bt) (Q : Bt -> St -> RT_iface.rts RT -> machine_state -> Prop)
    (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (bs : list byte) (pl : rt_plan) (rest : list byte)
    (sv : list cell) (s : St) (ms : machine_state) (Σ : RT_iface.rts RT),
  wcost pl (map (fun b => bv_unsigned b) rest) <= kcr -> rrm + hneed <= RT_iface.LIVE_MAX ->
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  0 <= lo -> lo + 4384 <= bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned sp0 - 1856) ->
  plan_postK c s00 m00 sp0 gp tp lo bs sv pl rest s ms -> envGk kcr rrm Σ c s (ms_mem ms) [] sp0 tp lo ->
  plan_ok pl -> p_file pl = false ->
  (* KFIX F1 at B: the saved entry ra / s0 are the driver call's *)
  RtHarnCfB.harn_sv_ok sv sp0 ->
  (forall s' Σ' ms' P N, ri_pre c s00 m00 sp0 gp tp lo pl P N rest sv s' ms' -> cin c P N ->
     envGk (kcr - wcost pl (map (fun b => bv_unsigned b) rest)) rrm Σ' c s' (ms_mem ms') [] sp0 tp lo ->
     JMs K s' Q Σ' ms') ->
  JMs (e_bind e (moneshot e z pl (map (fun b => bv_unsigned b) rest)) (fun _ => K)) s Q Σ ms.

(** ** the in-memory stream, budget-indexed, from run_init's call to the harness's return *)
Definition m2_mem_stmtJKB : Prop :=
  forall (kcr rrm : Z) (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (s : St) (ms : machine_state)
    (Σ : RT_iface.rts RT),
  mscost pl fuel (map (fun b => bv_unsigned b) rest) <= kcr -> rrm + hneed <= RT_iface.LIVE_MAX ->
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  zfree m00 lo (bv_unsigned sp0) ->
  0 <= lo -> lo + 4384 <= bv_unsigned sp0 ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp0 - 1856) ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp0 - 1856 ->
  ri_pre c s00 m00 sp0 gp tp lo pl P N rest (lfb_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) s ms ->
  cin c P N ->
  envGk kcr rrm Σ c s (ms_mem ms) [] sp0 tp lo ->
  plan_ok pl -> iflush_ok pl ->
  (* KFIX F1 at B: the saved entry ra / s0 are the driver call's *)
  RtHarnCfB.harn_ent_ok rax s0x sp0 ->
  JMs (mstream_mem e z pl fuel (map (fun b => bv_unsigned b) rest)) s
    (mm_postJKB (kcr - mscost pl fuel (map (fun b => bv_unsigned b) rest)) rrm c s00 m00 sp0 gp tp lo
       rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
    Σ ms.

(** ** streaming-file mode, budget-indexed, from the dispatch to the return *)
Definition m2_file_stmtJKB : Prop :=
  forall (kcr rrm : Z) (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (bs : list byte)
    (pl : rt_plan) (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (s : St)
    (ms : machine_state) (Σ : RT_iface.rts RT),
  fscost pl fuel (map (fun b => bv_unsigned b) rest) <= kcr -> rrm + hneed <= RT_iface.LIVE_MAX ->
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  zfree m00 lo (bv_unsigned sp0) ->
  0 <= lo -> lo + 4384 <= bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp0 - 1856) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp0 - 1856) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp0 - 1856 ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp0 - 1856 ->
  plan_post c s00 m00 sp0 gp tp lo bs (lfb_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) pl rest s ms ->
  envGk kcr rrm Σ c s (ms_mem ms) [] sp0 tp lo ->
  plan_ok pl -> iflush_ok pl -> p_file pl = true ->
  Z.of_nat (length rest) <= 2 ^ 29 ->
  (* KFIX F1 at B: the saved entry ra / s0 are the driver call's *)
  RtHarnCfB.harn_ent_ok rax s0x sp0 ->
  JMs (mstream_file e z pl fuel (map (fun b => bv_unsigned b) rest)) s
    (mm_postJKB (kcr - fscost pl fuel (map (fun b => bv_unsigned b) rest)) rrm c s00 m00 sp0 gp tp lo
       rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
    Σ ms.

End M3JKB.
