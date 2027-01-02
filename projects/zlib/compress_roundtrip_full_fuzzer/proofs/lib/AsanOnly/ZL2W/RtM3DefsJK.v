(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM3DefsJK — RtM3DefsJ's M3 / M2 statements BUDGET-INDEXED (g-residue,           ;           s4, the credit
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      GO; my statement layer).  NEW.  STATEMENTS ONLY.
    RtM3DefsJ's five statements, premise for premise, with the ghost invariant read at the budget-indexed link family
    [glk] (RtEnvAXLawsJK.glk at AX: a credit floor and an O-relative room base) in place of [gl]:
    - each statement takes a credit floor [kcr] and a room base [rrm], asks its cost bound [<= kcr] (and, where the
      stretch allocates, [rrm + hneed <= LIVE_MAX], the harness's owned list being empty at these points), carries
      [envGJ (glk kcr rrm)] at its pre and gives [envGJ (glk (kcr - cost) rrm)] at its post (or to its continuation);
    - the cost bounds are Section variables, the instance's: [hcost] (the whole harness run, M3's: the TL's
      "M3 takes glk FUZZ_COST and gives back FUZZ_COST - harness_cost", bounded by               's NR-b at
      cost := mcost), [pcost] (the plan chain), [wcost] / [mscost] / [fscost] (whole, memory-stream and file-stream
      mode); [hneed] the harness's peak count of its own live blocks.
    The walks that prove these (my M2 / M3 renames) add the hypotheses that relate the bounds to their callees' costs. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.RtM2DefsA AsanOnly.ZL2W.RtM2MemDefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.RtM3DefsA.
(* RT_iface is Required, not Imported: its entry constants (e_malloc : Z, ...) would shadow RtMProg's effects *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.GzCallJ.
(* KFIX F1: the harness's entry facts *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtHarnCf.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section M3JK.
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
(** cin (g-residue           , route (a),             's K patch): the data's chunk, stack- and state-free
    (RtDeflInpAX.cinpAX at AX); declared last *)
Variable cin : Cl -> Z -> Z -> Prop.

Local Notation m3_post := (m3_postA env frame ffr ffrel ffcells).
Local Notation plan_post := (plan_postA env frame client ffr ffrel ffcells ffheld).
Local Notation mm_post := (mm_postA env frame ffr ffrel ffcells).
Local Notation ri_pre := (ri_preA env frame client ffr ffrel ffcells ffheld).
Local Notation JMs := (JM step nexit silent MR RT).

(** the walks' ghost invariant at a floor and a room base (GzCallJ r2's envGJ, link := glk k R) *)
Local Notation envGk k R := (GzCallJ.envGJ RT (glk k R)).

(** cin (g-residue           , route (a),             's K patch): RtM3DefsA's [plan_postA] word for word, with
    the cursor's input range [P, P + N) in [cin] (the data's chunk at AX) appended; [plan_postK_A] drops it.  The
    plan chain gives it (the cursor is a sub-range of the input: L_cin_sub), the whole-file pass passes it on. *)
Definition plan_postK (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (bs : list byte) (sv : list cell)
    (pl : rt_plan) (rest : list byte) (s : St) (ms : machine_state) : Prop :=
  exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s7 s8 s9 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
         (m : mem) (S1 FR FK P N : Z) (jA jg jf jt : list byte),
    let SP := if FK =? 0 then FR else S1 in
    (ms = MS (mkR ra (wz SP) gp tp t0 t1 t2 sp0 (wz S1) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz FK)
                 (wz SHB) (wz (FR + 32)) s7 s8 s9 (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
            Fr (wz m3a_dispatch) fc None m (seg_rom psegs)
    /\ frm0 fc
    /\ plan_decode (map (fun b => bv_unsigned b) bs) = (pl, map (fun b => bv_unsigned b) rest)
    /\ S1 = Z.land (bv_unsigned sp0 - 192) (-32) /\ lo <= S1 - 4096 /\ m3a_geo S1 FR
    (* r11 (G2): the real arm carries the decline's release (every state) to the exit *)
    /\ ((FK = 0 /\ FR = S1 - 1568 /\ (forall s1 m1, ffrel s1 m1))
        \/ (FK = FR /\ 0 < FR /\ ffr c s FR
            (* d3 (g-residue       ): on the fake arm the cursor's bytes lie apart from the frame and its shadow
               (r6's (a) and (d) at the input; the stream writes the run in the frame, the exits poison its shadow) *)
            /\ (P + N <= FR \/ FR + 1568 <= P) /\ (P + N <= shad FR \/ shad FR + 196 <= P)
            (* d5 (             , g-residue       ): fsm's (c), so the stack's shadow misses the whole fake frame *)
            /\ (FR + 1568 <= shad 0 \/ shad UTOP <= FR)))
    /\ rw_cells psegs m S1 (m3a_top_end (bv_unsigned sp0 - 192 - S1) jA (wz (FR + 688)) (wz (FR + 512))
                              (wz (FR + 528)) (wz (FR + 416)) (wz (FR + 480)) (wz (FR + 1072 + 48))
                              (wz (FR + 1072)) (wz FR) (wz P) (wz N) jg sv)
    /\ rw_cells psegs m FR ([C8 (wz 0x41b58ab3); C8 (wz m3a_desc); C8 (wz m3a_entry_pc)] ++ [CB 1048 jf])
    /\ plan_cellsA m (FR + 1072) pl
    /\ rw_cells psegs m (FR + 1504) [CB 56 jt]
    /\ rw_cells psegs m (shad FR) m3a_sh_cells
    (* d6 (g-residue       ): 0 < P, as the plan chain has it (dpostA's D <= P, 0 < D), for M2-file's memchr pre *)
    /\ ro_cells psegs m P (map C1 rest) /\ length rest = Z.to_nat N /\ 0 < P /\ 0 <= N /\ P + N + 8 <= lo
    /\ acc psegs m P N /\ client c s sp0 P N
    /\ env c s m [] sp0 tp lo
    (* r12: the footprint names the slot's runtime cells on the fake arm (FSM wrote them) *)
    /\ frame c s00 s m00 m sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsA ffcells c FK FR)
    /\ zfree m lo SP
    /\ stk psegs m lo SP
    /\ mem_inv psegs m
    (* r12 (appended): on the fake arm the slot is held (FSM's hand-out, carried by LF8) *)
    /\ (FK = 0 \/ ffheld c s m FR))
    (* cin (route (a)): the cursor's input range in the data's chunk *)
    /\ cin c P N.

Lemma plan_postK_A : forall c s00 m00 sp0 gp tp lo bs sv pl rest s ms,
  plan_postK c s00 m00 sp0 gp tp lo bs sv pl rest s ms -> plan_post c s00 m00 sp0 gp tp lo bs sv pl rest s ms.
Proof.
  intros c s00 m00 sp0 gp tp lo bs sv pl rest s ms
    (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s7 & s8 & s9 & t3 & t4 & t5 & t6 & Fr & fc & m
     & S1 & FR & FK & P & N & jA & jg & jf & jt & H).
  exists ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s2, s7, s8, s9, t3, t4, t5, t6, Fr, fc, m, S1, FR, FK, P, N,
    jA, jg, jf, jt.
  cbv zeta in H |- *. exact (proj1 H).
Qed.

(** m3_postA, and the ghost invariant at the return, at floor [k] *)
Definition m3_postJK (k R : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) : Z -> St -> RT_iface.rts RT -> machine_state -> Prop :=
  fun r s' Σ' ms' => m3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo r s' ms'
                     /\ envGk k R Σ' c s' (ms_mem ms') [] sp tp lo.

(** the harness's return after an evt stretch: mm_postA and the ghost invariant at its end, at floor [k] *)
Definition mm_postJK {Rt : Type} (k R : Z) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z)
    (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
    : Rt -> St -> RT_iface.rts RT -> machine_state -> Prop :=
  fun _ s' Σ' ms' =>
    evt psegs (fun ms2 => mm_post c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s' ms2
                          /\ envGk k R Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms'.

(** ** M3 at J, budget-indexed: the run spends at most [hcost fuel input] *)
Definition m3A_stmtJK : Prop :=
  forall (kcr rrm : Z) (fuel : nat)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo D SZ : Z) (bs : list byte)
    (Σ : RT_iface.rts RT),
  hcost fuel (map (fun b => bv_unsigned b) bs) <= kcr -> rrm + hneed <= RT_iface.LIVE_MAX ->
  env c s m [] sp tp lo -> envGk kcr rrm Σ c s m [] sp tp lo ->
  frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 ->
  0 <= lo -> lo + 4320 <= bv_unsigned sp ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp - 1792) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp - 1792) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp - 1792 ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp - 1792 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> client c s sp D SZ -> cin c D SZ -> acc psegs m D SZ ->
  zfree m lo (bv_unsigned sp) ->
  (exists FF0, ffresh c s m FF0 /\ (D + SZ <= FF0 \/ FF0 + rta_ff_size <= D)
               /\ (D + SZ <= shad FF0 \/ shad FF0 + rta_ff_sh <= D)) ->
  SZ <= 2 ^ 29 ->
  (* KFIX F1 (g-residue census       ,             ): entered from the driver's call, its s0 a stop *)
  RtHarnCf.harn_ent_ok ra s0 sp ->
  JMs (rt_fuzz_one e z fuel (map (fun b => bv_unsigned b) bs)) s
    (m3_postJK (kcr - hcost fuel (map (fun b => bv_unsigned b) bs)) rrm ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       c s m lo)
    Σ (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rta_entry_entry) fc None m (seg_rom psegs)).

(** ** the plan chain, budget-indexed: the continuation holds from the dispatch at [kcr - pcost] *)
Definition plan_chain_stmtJK : Prop :=
  forall (kcr rrm : Z) {A : Type} (k : rt_plan -> list Z -> @M St A) (Q : A -> St -> RT_iface.rts RT -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo D SZ : Z) (bs : list byte)
    (Σ : RT_iface.rts RT),
  pcost <= kcr ->
  env c s m [] sp tp lo -> envGk kcr rrm Σ c s m [] sp tp lo ->
  frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 ->
  0 <= lo -> lo + 4320 <= bv_unsigned sp ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp - 1632 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> client c s sp D SZ -> cin c D SZ -> acc psegs m D SZ ->
  zfree m lo (bv_unsigned sp) ->
  (exists FF0, ffresh c s m FF0 /\ (D + SZ <= FF0 \/ FF0 + rta_ff_size <= D)
               /\ (D + SZ <= shad FF0 \/ shad FF0 + rta_ff_sh <= D)) ->
  (forall s' Σ' ms' pl rest, plan_decode (map (fun b => bv_unsigned b) bs) = (pl, map (fun b => bv_unsigned b) rest) ->
     plan_postK c s m sp gp tp lo bs (m3a_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) pl rest s' ms' ->
     envGk (kcr - pcost) rrm Σ' c s' (ms_mem ms') [] sp tp lo ->
     JMs (k pl (map (fun b => bv_unsigned b) rest)) s' Q Σ' ms') ->
  JMs (let '(pl, rest) := plan_decode (map (fun b => bv_unsigned b) bs) in k pl rest) s Q
    Σ (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Fr (wz rta_entry_entry) fc None m (seg_rom psegs)).

(** ** whole-file mode's one-shot round trip, budget-indexed, in continuation form *)
Definition m2_whole_stmtJK : Prop :=
  forall (kcr rrm : Z) {Bt : Type} (K : @M St Bt) (Q : Bt -> St -> RT_iface.rts RT -> machine_state -> Prop)
    (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (bs : list byte) (pl : rt_plan) (rest : list byte)
    (sv : list cell) (s : St) (ms : machine_state) (Σ : RT_iface.rts RT),
  wcost pl (map (fun b => bv_unsigned b) rest) <= kcr -> rrm + hneed <= RT_iface.LIVE_MAX ->
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  0 <= lo -> lo + 4320 <= bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp0 - 1792) ->
  plan_postK c s00 m00 sp0 gp tp lo bs sv pl rest s ms -> envGk kcr rrm Σ c s (ms_mem ms) [] sp0 tp lo ->
  plan_ok pl -> p_file pl = false ->
  (* KFIX F1: the saved entry ra / s0 are the driver call's *)
  RtHarnCf.harn_sv_ok sv sp0 ->
  (forall s' Σ' ms' P N, ri_pre c s00 m00 sp0 gp tp lo pl P N rest sv s' ms' -> cin c P N ->
     envGk (kcr - wcost pl (map (fun b => bv_unsigned b) rest)) rrm Σ' c s' (ms_mem ms') [] sp0 tp lo ->
     JMs K s' Q Σ' ms') ->
  JMs (e_bind e (moneshot e z pl (map (fun b => bv_unsigned b) rest)) (fun _ => K)) s Q Σ ms.

(** ** the in-memory stream, budget-indexed, from run_init's call to the harness's return *)
Definition m2_mem_stmtJK : Prop :=
  forall (kcr rrm : Z) (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (s : St) (ms : machine_state)
    (Σ : RT_iface.rts RT),
  mscost pl fuel (map (fun b => bv_unsigned b) rest) <= kcr -> rrm + hneed <= RT_iface.LIVE_MAX ->
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  zfree m00 lo (bv_unsigned sp0) ->
  0 <= lo -> lo + 4320 <= bv_unsigned sp0 ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp0 - 1792) ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp0 - 1792 ->
  ri_pre c s00 m00 sp0 gp tp lo pl P N rest (m3a_saves rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) s ms ->
  cin c P N ->
  envGk kcr rrm Σ c s (ms_mem ms) [] sp0 tp lo ->
  plan_ok pl -> iflush_ok pl ->
  (* KFIX F1: the saved entry ra / s0 are the driver call's *)
  RtHarnCf.harn_ent_ok rax s0x sp0 ->
  JMs (mstream_mem e z pl fuel (map (fun b => bv_unsigned b) rest)) s
    (mm_postJK (kcr - mscost pl fuel (map (fun b => bv_unsigned b) rest)) rrm c s00 m00 sp0 gp tp lo
       rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
    Σ ms.

(** ** streaming-file mode, budget-indexed, from the dispatch to the return *)
Definition m2_file_stmtJK : Prop :=
  forall (kcr rrm : Z) (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (bs : list byte)
    (pl : rt_plan) (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (s : St)
    (ms : machine_state) (Σ : RT_iface.rts RT),
  fscost pl fuel (map (fun b => bv_unsigned b) rest) <= kcr -> rrm + hneed <= RT_iface.LIVE_MAX ->
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 < 2 ^ 62 ->
  zfree m00 lo (bv_unsigned sp0) ->
  0 <= lo -> lo + 4320 <= bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp0 - 1792) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp0 - 1792) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp0 - 1792 ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp0 - 1792 ->
  plan_post c s00 m00 sp0 gp tp lo bs (m3a_saves rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) pl rest s ms ->
  envGk kcr rrm Σ c s (ms_mem ms) [] sp0 tp lo ->
  plan_ok pl -> iflush_ok pl -> p_file pl = true ->
  Z.of_nat (length rest) <= 2 ^ 29 ->
  (* KFIX F1: the saved entry ra / s0 are the driver call's *)
  RtHarnCf.harn_ent_ok rax s0x sp0 ->
  JMs (mstream_file e z pl fuel (map (fun b => bv_unsigned b) rest)) s
    (mm_postJK (kcr - fscost pl fuel (map (fun b => bv_unsigned b) rest)) rrm c s00 m00 sp0 gp tp lo
       rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x)
    Σ ms.

End M3JK.
