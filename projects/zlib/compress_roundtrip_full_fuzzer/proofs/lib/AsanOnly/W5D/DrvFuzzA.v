(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.DrvFuzzA — DRAFT r4 (      ,           ; the ASan driver walk (b), form (ii)).  NEW, in             
    r6 (                 , kfix-f1-r2: g-residue's MODEL FINDING F3,             ): [rfuzz_one_stmtJ] is g-residue's
    ZL2W/RtFuzzJAX.rfuzz_one_stmtJ2 (fzj), token for token (a COPY: RtFuzzJAX Requires this text): the pre has envAX's
    body AT the call's ghost Σ ([envXS Σ], was envX) and TLOOP's three facts at Σ ([rt_vsh Σ = []],
    [FUZZ_COST <= rt_credit Σ], [length (rt_live Σ) <= 10]); the post adds the harness's credit / live post
    ([rt_credit Σ - FUZZ_COST <= rt_credit Σ'], [length (rt_live Σ') <= length (rt_live Σ)]).  [fuzz_call_drvJ] takes
    the two new facts as its last premises and gives the post; [envXS_drv] is DrvEnvA.envX_drv's proof at the witness Σ.
    r5 (                 , KFIX's F1,           s2 /        s3): [rfuzz_one_stmtJ] and [fuzz_call_drvJ] gain TWO pre
    conjuncts, the harness's entry return address and frame pointer, which its malloc / free / uncompress2 call sites'
    SITE_TRACES rows [ra;        ] need (g-residue's census F1): [bv_unsigned ra = e_fuzz_ret] (       ,
    W5A/A/D_libiface) and [fp_stop (bv_unsigned sp) (bv_unsigned s0)] (W5A/A/R_unwind_chain: the unwinder stops at the
    driver's frame).  FUZZ is an internal premise; the driver's one call discharges both (W5D/DrvTRunA4 r3).  The
    implM forms (rfuzz_one_stmtA / fuzz_call_drv) are unchanged.
    r4 (        , envAX r14 over DrvEnvA r4): the config's stack bound is the harness's ENTRY sp (drv_rc's new last
    argument [bv_unsigned sp], where r3 had UTOP); fuzz_call_drv / fuzz_call_drvJ take envAX r14's two new facts as
    premises after the tp one: [LIB_A m] and [sp + 16 <= rt_sp0 Σ].
    r3 (asan r12, condition 9): over DrvCallA r8 / DrvEnvA r3: the runtime's flag bytes [rt_flag5], the post's slot
    cells ffcellsAX, ART_slot_place (L2) in G7's apart form; the premise list is unchanged.
    r2: over DrvCallA r7 (asan r11 LOCKED, R8): the post is m3_postA at ffrAX / ffrelAX (G2's release, G5's harness
    frame placement); envAX's conjunct 28 (tp = TP_AX) is a premise, passed to DrvEnvA r2's envX_drv.
    r1: over DrvCallA r6 (asan r10's SZ <= 2^29, passed through; G1's rt_cstatic and the config's static ranges, with
    envAX's conjunct 27 as a premise).

    The harness call as target_run's walk makes it: DrvCallA's [rfuzz_one_stmtA] (m3A_stmt at RtEnvAX) applied at the
    driver's own state.  The runtime is the carried W5A RT (its fields), with the class-5 fields and their laws as in
    DrvEnvA; the config is DrvEnvA's [drv_rc] (the driver's live blocks, r4: the entry sp, the next class-5 slot,
    the floor).
    The callee stack budgets and the harness frame's fit are premises (numbers the walk proves from TPRE's window).
    Pre side only: the post is m3_postA as locked (G1 / G2 / r10 re-fit this file when they land).
    UNBUILT until          's KH close note (my views mount live). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.Tac ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.RtM2DefsA AsanOnly.ZL2W.RtM2MemDefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.RtM3DefsA
  AsanOnly.ZL2W.RtEnvA0 AsanOnly.ZL2W.RtEnvA5 AsanOnly.ZL2W.RtEnvAX AsanOnly.ZL2W.DrvCallA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvEnvA.
(* r5 (F1): the entry ra and the unwinder's stop *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.R_unwind_chain.
(* r4 (R1 option 2): the judgment at J *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.
Local Notation wz := (Z_to_bv 64).

Lemma ro_cells_C1A : forall (m : mem) A bs, bytes_at psegs m A bs -> ro_cells psegs m A (map C1 bs).
Proof.
  intros m A bs H. split.
  - clear H. induction bs as [|b bs IH]; cbn; [exact I| split; [exact I| exact IH]].
  - replace (cells_bytes (map C1 bs)) with bs; [exact H|].
    clear H. induction bs as [|b bs IH]; cbn; [reflexivity| rewrite <- IH; reflexivity].
Qed.

Section FuzzA.
Context {St ptr : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable RT : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sig.
Hypothesis AF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.art_facts RT.
Variable rt_ff5 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT -> Z.
Variable rt_slot5 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT -> Z ->
  Prop.
Variable rt_cstatic : Z -> Prop.
(** r3 (asan r12): the class-5 flag byte of a slot *)
Variable rt_flag5 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT -> Z -> Z.
(** r4 (asan r13, condition 3): envAX's conjunct 30's runtime parameter (DrvEnvA r4) *)
Variable rt_allowB : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT -> Prop.
Hypothesis ART_sha : forall Σ m, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT
  Σ m -> sha_consts m.
Hypothesis ART_live_place : forall Σ m p n,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m -> In (p, n)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ) ->
  RTA_SEGTOP <= p /\ p + n <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT
    Σ - STACK_WIN_X /\ apart_shA (p, p + n).
Hypothesis ART_ff5_slot : forall Σ m,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ = [] -> rt_slot5 Σ
  (rt_ff5 Σ).
(* r3 (G7): DrvEnvA r3's L2, envAX's conjuncts 19 / 21 as they read *)
Hypothesis ART_slot_place : forall Σ m f,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m -> rt_slot5 Σ f ->
  ((RTA_SEGTOP <= f /\ f + rta_ff_cls <= shad 0) \/ SHTOP <= f) /\ f + rta_ff_cls <=
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ - STACK_WIN_X
  /\ (shad f + rta_ff_sh <= f \/ f + rta_ff_cls <= shad f).
(* r4 (asan r13): conjunct 30 at the driver's state (DrvEnvA r4's ART_allowB) *)
Hypothesis ART_allowB : forall Σ m, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART
  RT Σ m -> rt_allowB Σ.
Variable cstk : rt_callee -> Z.
Variable hstk : rt_hcallee -> Z.
Variable fcstk : Z.
Variable fsstk : Z.

Notation envX := (envAX (St := St) addr
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT)
                        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil RT)
                          rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Notation FUZZ := (@rfuzz_one_stmtA St ptr e z addr
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT)
                    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT)
                      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil RT)
                      rt_ff5 rt_slot5 rt_cstatic rt_flag5 rt_allowB cstk hstk fcstk fsstk).

(** the call at the driver's state: the payload a live block of the config (the copy) or the empty static *)
Lemma fuzz_call_drv : FUZZ ->
  forall (fuel : nat) (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (s : St) (Σ :
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT) (live : list (Z * Z)) (lo
      D SZ : Z)
    (bs : list byte) (st : list (Z * Z)),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m -> mem_inv psegs m -> stk
    psegs m lo (bv_unsigned sp) -> bv_unsigned sp <= UTOP ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ - STACK_WIN_X <= lo -> lo
    mod 8 = 0 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_vsh RT Σ = [] ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ = [] ->
  incl live (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ) ->
    List.NoDup live ->
  (* r1 (G1): the driver's static ranges, envAX's conjunct 27 *)
  Forall (fun pn => 0x10000 <= fst pn /\ fst pn + snd pn <= RTA_SEGTOP
                    /\ forall a, fst pn <= a < fst pn + snd pn -> rt_cstatic a) st ->
  (* r2 (asan r11): envAX's conjunct 28 *)
  tp = Z_to_bv 64 TP_AX ->
  (* r3 (envAX r14, DrvEnvA r4): conjuncts 31 / 32 at the harness's entry sp *)
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.L_libA.LIB_A m -> bv_unsigned sp + 16 <=
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ ->
  frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 -> 0 <= lo -> lo + 4320 <= bv_unsigned sp ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp - 1792) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp - 1792) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp - 1792 ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp - 1792 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  bytes_at psegs m D bs -> length bs = Z.to_nat SZ ->
  (In (D, SZ) live \/ (SZ = 0 /\ 0x10000 <= D < RTA_SEGTOP)) ->
  (* asan r10 (DrvCallA r5): the input cap; target_run's walk gives it from TPRE's [plen < 2^29] *)
  SZ <= 2 ^ 29 ->
  implM psegs (rt_fuzz_one e z fuel (map (fun b => bv_unsigned b) bs)) s
    (m3_postA envX frameAX ffrAX (@ffrelAX St
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT)
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT)
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT)) ffcellsAX
       ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (drv_rc RT rt_ff5 rt_flag5 Σ live lo st (bv_unsigned sp)) s m lo)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz rta_entry_entry) fc None m (seg_rom psegs)).
Proof using AF ART_sha ART_live_place ART_ff5_slot ART_slot_place ART_allowB.
  intros FZ fuel ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s Σ live
    lo D SZ bs st ART0 MI ST SPU W0 L8 VS FR IN ND ST27 TPA LIBm SP16 FC A16 SP62 L0 L4 CST HST FST SST D0 S0 DL BY LEN PA CAP29.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil_nil RT Σ VS) as
    CE.
  assert (LOSP : lo <= bv_unsigned sp) by lia.
  apply (FZ fuel ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
           (drv_rc RT rt_ff5 rt_flag5 Σ live lo st (bv_unsigned sp)) s lo D SZ bs).
  - exact (envX_drv addr RT AF rt_ff5 rt_slot5 rt_cstatic rt_flag5 rt_allowB ART_sha ART_live_place ART_ff5_slot ART_slot_place ART_allowB
             s Σ m live sp tp lo st ART0 MI ST LOSP SPU W0 L8 VS FR IN ND ST27 TPA LIBm SP16).
  - exact FC.
  - exact A16.
  - exact SP62.
  - exact L0.
  - exact L4.
  - exact CST.
  - exact HST.
  - exact FST.
  - exact SST.
  - exact D0.
  - exact S0.
  - exact DL.
  - exact (ro_cells_C1A m D bs BY).
  - exact LEN.
  - unfold payload_at, drv_rc. cbn [rcX_live]. exact PA.
  - exists Σ. split; [exact ART0|]. split; [exact W0|].
    split; [rewrite CE; unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP; unfold UTOP in SPU;
      lia|].
    split; [exact FR| unfold drv_rc; reflexivity].
  - exact CAP29.
Qed.

(** ** r4 (R1 option 2,             ): the harness call at J.
    [rfuzz_one_stmtJ] is DrvCallA's rfuzz_one_stmtA at the walk-level judgment JM (W5D/ImplJA): the call's own runtime
    state (rfuzz_one_stmtA's existential) IS the ghost [Σ], and the post adds what the driver reads of the ghost [Σ']
    at the return: its ART at the return memory, the config's blocks still live, no class-5 frame out, the stack
    window's floor.  The harness twin at J (g-residue's m3A at J) gives it. *)
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.

Local Notation envXJ := envX.
(* r6 (F3): envAX's body at a given runtime state (RtEnvAX's envAXS; RtFuzzJAX's envXS) *)
Local Notation envXS := (envAXS (St := St) addr
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT)
                           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT)
                             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil
                             RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).

(** the ghost at the harness's return: what the driver reads of it *)
Definition fz_ghostJ (c : rcX) (lo : Z) (Σ' :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT) (ms' : machine_state) : Prop
  :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ' (ms_mem ms') /\ incl
    (rcX_live c) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ') /\
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ' = []
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ' - STACK_WIN_X <= lo
    /\ lo <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil RT Σ'.

Definition rfuzz_one_stmtJ : Prop :=
  forall (fuel : nat)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : rcX) (s : St) (lo D SZ : Z) (bs : list byte) (Σ :
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT),
  (* F3: envAX's body at the call's own ghost Σ (was envX, whose witness is not Σ) *)
  envXS Σ c s m [] sp tp lo -> frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 ->
  0 <= lo -> lo + 4320 <= bv_unsigned sp ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp - 1792) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp - 1792) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp - 1792 ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp - 1792 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> payload_at c D SZ ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ - STACK_WIN_X <= lo ->
    bv_unsigned sp <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil RT Σ ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ = [] -> rt_ff5 Σ =
    rcX_ff c ->
  (* F3: the ceiling, the harness's credit and its live room (the driver's TLOOP, W5D/A/D_trdefs l.208-209) *)
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_vsh RT Σ = [] ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_libiface.FUZZ_COST <=
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_credit RT Σ ->
  Z.of_nat (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ)) <=
    10 ->
  SZ <= 2 ^ 29 ->
  bv_unsigned ra = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_libiface.e_fuzz_ret ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.R_unwind_chain.fp_stop (bv_unsigned sp)
    (bv_unsigned s0) ->
  JM step nexit silent MR RT (rt_fuzz_one e z fuel (map (fun b => bv_unsigned b) bs)) s
    (fun r s' Σ' ms' =>
       m3_postA envX frameAX ffrAX (@ffrelAX St
         (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT)
         (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT)
         (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT)) ffcellsAX
         ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo r s' ms'
       /\ fz_ghostJ c lo Σ' ms'
       (*        (          s2): the harness spends at most FUZZ_COST and leaves no more live blocks *)
       /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_credit RT Σ -
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_libiface.FUZZ_COST <=
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_credit RT Σ'
       /\ (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ') <=
         length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ))%nat)
    Σ (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz rta_entry_entry) fc None m (seg_rom psegs)).

(** r6 (F3): DrvEnvA.envX_drv's proof, at the witness Σ itself (envAXS) *)
Lemma envXS_drv : forall (s : St) (Σ :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT) (m : mem) (live : list (Z *
  Z)) (sp tp : word) (lo : Z)
    (st : list (Z * Z)),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m -> mem_inv psegs m -> stk
    psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp -> bv_unsigned sp <= UTOP ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ - STACK_WIN_X <= lo -> lo
    mod 8 = 0 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_vsh RT Σ = [] ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ = [] ->
  incl live (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ) ->
    List.NoDup live ->
  Forall (fun pn => 0x10000 <= fst pn /\ fst pn + snd pn <= RTA_SEGTOP
                    /\ forall a, fst pn <= a < fst pn + snd pn -> rt_cstatic a) st ->
  tp = Z_to_bv 64 TP_AX ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.L_libA.LIB_A m -> bv_unsigned sp + 16 <=
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ ->
  envXS Σ (drv_rc RT rt_ff5 rt_flag5 Σ live lo st (bv_unsigned sp)) s m [] sp tp lo.
Proof using AF ART_sha ART_live_place ART_ff5_slot ART_slot_place ART_allowB.
  intros s Σ m live sp tp lo st ART0 MI ST LOSP SPU W0 L8 VS FR IN ND ST27 TPA LIBm SP16.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.af_sp0_win RT AF Σ m
    ART0) as SPW.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil_nil RT Σ VS) as
    CE.
  pose proof (ART_ff5_slot Σ m ART0 FR) as SL.
  pose proof (ART_slot_place Σ m _ ART0 SL) as (SP1 & SP2 & SP3).
  assert (LIVE : forall p n, In (p, n) live -> RTA_SEGTOP <= p /\ p + n <= lo /\ apart_shA (p, p + n)).
  { intros p n H. destruct (ART_live_place Σ m p n ART0 (IN _ H)) as (A1 & A2 & A3). split; [exact A1| split; [lia| exact A3]]. }
  unfold drv_rc, envAXS, rta_ff_cls, rta_ff_size in *. cbn [rcX_live rcX_b rcX_ff rcX_lo rcX_st rcX_flag fp_of map app].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP, STACK_WIN_X,
    RTA_SEGTOP, SHTOP, UTOP, shad, SHB, rta_shadow_dyn in *.
  split; [exact ART0|]. split; [exact MI|]. split; [exact ST|]. split; [exact LOSP|]. split; [lia|].
  split; [lia|]. split; [rewrite CE; lia|]. split; [rewrite CE; lia|]. split; [lia|].
  split; [exact IN|]. split; [rewrite FR; intros x Hx; destruct Hx|].
  split; [exact (ART_sha Σ m ART0)|]. split; [lia|]. split; [lia|]. split; [exact L8|].
  split; [constructor|].
  split; [apply Forall_forall; intros [p n] H; cbn [chunkA fst snd]; exact (proj2 (proj2 (LIVE p n H)))|].
  split; [apply Forall_forall; intros [p n] H; cbn [fst snd]; pose proof (LIVE p n H) as (L1 & L2 & _); lia|].
  split; [exact SP1|]. split; [lia|]. split; [exact SP3|].
  split; [exact SL|]. split; [lia|]. split; [exact ND|]. split; [reflexivity|]. split; [lia|].
  split; [exact ST27|]. split; [exact TPA|]. split; [reflexivity|].
  split; [exact (ART_allowB Σ m ART0)|].
  split; [exact LIBm|]. exact SP16.
Qed.

(** fuzz_call_drv at J: the call at the driver's own state, its runtime state the ghost *)
Lemma fuzz_call_drvJ : rfuzz_one_stmtJ ->
  forall (fuel : nat) (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (s : St) (Σ :
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT) (live : list (Z * Z)) (lo
      D SZ : Z)
    (bs : list byte) (st : list (Z * Z)),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m -> mem_inv psegs m -> stk
    psegs m lo (bv_unsigned sp) -> bv_unsigned sp <= UTOP ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ - STACK_WIN_X <= lo -> lo
    mod 8 = 0 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_vsh RT Σ = [] ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ = [] ->
  incl live (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ) ->
    List.NoDup live ->
  Forall (fun pn => 0x10000 <= fst pn /\ fst pn + snd pn <= RTA_SEGTOP
                    /\ forall a, fst pn <= a < fst pn + snd pn -> rt_cstatic a) st ->
  tp = Z_to_bv 64 TP_AX ->
  (* r3 (envAX r14, DrvEnvA r4): conjuncts 31 / 32 at the harness's entry sp *)
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.L_libA.LIB_A m -> bv_unsigned sp + 16 <=
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ ->
  frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 -> 0 <= lo -> lo + 4320 <= bv_unsigned sp ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp - 1792) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp - 1792) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp - 1792 ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp - 1792 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  bytes_at psegs m D bs -> length bs = Z.to_nat SZ ->
  (In (D, SZ) live \/ (SZ = 0 /\ 0x10000 <= D < RTA_SEGTOP)) ->
  SZ <= 2 ^ 29 ->
  (* r5 (F1): passed through *)
  bv_unsigned ra = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_libiface.e_fuzz_ret ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.R_unwind_chain.fp_stop (bv_unsigned sp)
    (bv_unsigned s0) ->
  (* r6 (F3): TLOOP's credit and live room at the call *)
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_libiface.FUZZ_COST <=
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_credit RT Σ ->
  Z.of_nat (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ)) <=
    10 ->
  JM step nexit silent MR RT (rt_fuzz_one e z fuel (map (fun b => bv_unsigned b) bs)) s
    (fun r s' Σ' ms' =>
       m3_postA envXJ frameAX ffrAX (@ffrelAX St
         (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT)
         (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT)
         (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT)) ffcellsAX
         ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (drv_rc RT rt_ff5 rt_flag5 Σ live lo st (bv_unsigned sp)) s m lo r s' ms'
       /\ fz_ghostJ (drv_rc RT rt_ff5 rt_flag5 Σ live lo st (bv_unsigned sp)) lo Σ' ms'
       /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_credit RT Σ -
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_libiface.FUZZ_COST <=
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_credit RT Σ'
       /\ (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ') <=
         length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ))%nat)
    Σ (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz rta_entry_entry) fc None m (seg_rom psegs)).
Proof using AF ART_sha ART_live_place ART_ff5_slot ART_slot_place ART_allowB.
  intros FZ fuel ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s Σ live
    lo D SZ bs st ART0 MI ST SPU W0 L8 VS FR IN ND ST27 TPA LIBm SP16 FC A16 SP62 L0 L4 CST HST FST SST D0 S0 DL BY LEN PA CAP29
    RA0 FPS CR0 LV0.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil_nil RT Σ VS) as
    CE.
  assert (LOSP : lo <= bv_unsigned sp) by lia.
  apply (FZ fuel ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
           (drv_rc RT rt_ff5 rt_flag5 Σ live lo st (bv_unsigned sp)) s lo D SZ bs Σ); [.. | exact RA0 | exact FPS].
  - exact (envXS_drv s Σ m live sp tp lo st ART0 MI ST LOSP SPU W0 L8 VS FR IN ND ST27 TPA LIBm SP16).
  - exact FC.
  - exact A16.
  - exact SP62.
  - exact L0.
  - exact L4.
  - exact CST.
  - exact HST.
  - exact FST.
  - exact SST.
  - exact D0.
  - exact S0.
  - exact DL.
  - exact (ro_cells_C1A m D bs BY).
  - exact LEN.
  - unfold payload_at, drv_rc. cbn [rcX_live]. exact PA.
  - exact ART0.
  - exact W0.
  - rewrite CE. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP;
    unfold UTOP in SPU; lia.
  - exact FR.
  - unfold drv_rc. reflexivity.
  - exact VS.
  - exact CR0.
  - exact LV0.
  - exact CAP29.
Qed.

End FuzzA.
