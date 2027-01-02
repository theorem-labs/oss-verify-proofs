(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.DrvEnvA — DRAFT r4 (      ,           ; the ASan driver walk (b), form (ii)).  NEW, in             
    r4 (envAX r14, g-residue       ;               s1,           s2): drv_rc's stack bound rcX_b is the harness's
    ENTRY sp (a new last argument [b], callers pass [bv_unsigned sp]), not UTOP: the harness owns no stack byte at or
    above its entry sp.  envX_drv proves envAX r14: two new LAST premises, [LIB_A m] (conjunct 31) and
    [sp + 16 <= rt_sp0 Σ] (conjunct 32, with rcX_b := sp).
    r3 (asan r12, g-residue        condition 9; RtEnvAX         ): the runtime parameter [rt_flag5] (envAX's new
    last parameter); drv_rc's 6th field rcX_flag := rt_flag5 Σ (rt_ff5 Σ), so envAX's conjunct 29 is reflexivity;
    [ART_slot_place] (L2) in G7's APART form, envAX's conjuncts 19 / 21 as they read (the low arm: above the image
    and wholly below the low shadow; the slot's shadow below the slot or above its class frame).
    r2 (asan r11 LOCKED, R8; RtEnvAX 1d41f0b2): envAX's conjunct 28 [tp = Z_to_bv 64 TP_AX] is envX_drv's LAST
    premise (the driver's tp at target_run, TPRE's TP_A).
    r1 (G1, g-residue's g1a): the config's static ranges [st] and envAX's conjunct 27 (premise of envX_drv), the
    runtime parameter rt_cstatic.  r0 built (e1) over r9b; r1 builds after KH's close, over r10 + G1.

    The ASan env (RtEnvAX r9b's [envAX]) at the driver's own state: from the carried W5A runtime RT (its ART, live
    blocks, frames, sp0, ceiling) with no fake frame handed out, the config of the driver's live blocks, the stack
    bound UTOP, the class-5 slot the fake stack hands out next ([rt_ff5]), and a floor [lo] in the stack window.
    It is the env premise of the driver's callees (RtM2DefsA's call contracts) and of the harness call
    (DrvCallA.rfuzz_one_stmtA).

    The carried RT_iface has no class-5 fields yet ([rt_ff5], [rt_slot5]: the R2 bridge list).  They are Section
    variables here, and the runtime facts they need are NAMED hypotheses, with RtEnvAXFs' names where it has them:
    - [ART_sha]: the ASan constants (RtM2ShA's sha_consts) hold in every runtime state;
    - [ART_live_place] (RtEnvAXFs' own form): live blocks lie above the image, below the stack window, apart from
      the shadow;
    - [ART_ff5_slot]: with no frame handed out, the next slot is a class-5 slot;
    - [ART_slot_place] (r3, G7's apart form): a class-5 slot's whole class frame lies above the image and wholly
      below the low shadow, or above the shadow; below the stack window; and apart from its own shadow. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.RtEnvA0 AsanOnly.ZL2W.RtEnvA5 AsanOnly.ZL2W.RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.L_libA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

Section EnvA.
Context {St ptr : Type}.
Variable addr : ptr -> Z.
Variable RT : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sig.
Hypothesis AF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.art_facts RT.
(** the class-5 fields the carried RT does not have yet (R2) *)
Variable rt_ff5 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT -> Z.
Variable rt_slot5 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT -> Z ->
  Prop.
(** r1 (G1, g-residue's g1a RtEnvAX 4ebbc0c5): the runtime's client statics (at the carried RT: RT_iface's
    client_static, apart from LIB_FP / IO_FP) *)
Variable rt_cstatic : Z -> Prop.
(** r3 (asan r12): the class-5 flag byte of a slot (RtEnvAX's rt_flag5; RT_B: fl_base FSB 5 + the slot's index) *)
Variable rt_flag5 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT -> Z -> Z.
(** r4 (asan r13, condition 3): the runtime state's half of the ASan accounting (RtEnvAX's rt_allowB, conjunct 30;
    RT_B:             's allowB, A_wf of the allowance and the allocator's budget), from the driver's own state's ART
    (the named fact [ART_allowB] below; at RT_B from RT_state's rt_wf / aw_credit0) *)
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
(* r3 (G7): envAX's conjuncts 19 / 21 as they read *)
Hypothesis ART_slot_place : forall Σ m f,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m -> rt_slot5 Σ f ->
  ((RTA_SEGTOP <= f /\ f + rta_ff_cls <= shad 0) \/ SHTOP <= f) /\ f + rta_ff_cls <=
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ - STACK_WIN_X
  /\ (shad f + rta_ff_sh <= f \/ f + rta_ff_cls <= shad f).
(* r4 (asan r13): envAX's conjunct 30 at the driver's own state *)
Hypothesis ART_allowB : forall Σ m, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART
  RT Σ m -> rt_allowB Σ.

Notation envX := (envAX (St := St) addr
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT)
                        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil RT)
                          rt_slot5 rt_cstatic rt_flag5 rt_allowB).

(** the driver's config: its live blocks, the stack bound UTOP, the next slot, the floor, (r1, G1) its static
    ranges [st] (stdout's FILE and buffer, XENV_FP, the atexit table), kept by frameAX, and (r3) the next slot's flag
    byte *)
Definition drv_rc (Σ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT) (live :
  list (Z * Z)) (lo : Z) (st : list (Z * Z)) (b : Z) : rcX :=
  mkRcX live b (rt_ff5 Σ) lo st (rt_flag5 Σ (rt_ff5 Σ)).

Lemma envX_drv : forall (s : St) (Σ :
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
  (* r2 (asan r11): envAX's conjunct 28 *)
  tp = Z_to_bv 64 TP_AX ->
  (* r4 (envAX r14): conjuncts 31 and 32, with rcX_b := the entry sp *)
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.L_libA.LIB_A m -> bv_unsigned sp + 16 <=
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ ->
  envX (drv_rc Σ live lo st (bv_unsigned sp)) s m [] sp tp lo.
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
  unfold drv_rc, envAX, rta_ff_cls, rta_ff_size in *. cbn [rcX_live rcX_b rcX_ff rcX_lo rcX_st rcX_flag fp_of map app].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP, STACK_WIN_X,
    RTA_SEGTOP, SHTOP, UTOP, shad, SHB, rta_shadow_dyn in *.
  exists Σ.
  split; [exact ART0|]. split; [exact MI|]. split; [exact ST|]. split; [exact LOSP|]. split; [lia|].
  split; [lia|]. split; [rewrite CE; lia|]. split; [rewrite CE; lia|]. split; [lia|].
  split; [exact IN|]. split; [rewrite FR; intros x Hx; destruct Hx|].
  split; [exact (ART_sha Σ m ART0)|]. split; [lia|]. split; [lia|]. split; [exact L8|].
  split; [constructor|].
  split; [apply Forall_forall; intros [p n] H; cbn [chunkA fst snd]; exact (proj2 (proj2 (LIVE p n H)))|].
  split; [apply Forall_forall; intros [p n] H; cbn [fst snd]; pose proof (LIVE p n H) as (L1 & L2 & _); lia|].
  (* r3 (G7): conjuncts 19 / 21 are L2's apart forms as they stand *)
  split; [exact SP1|]. split; [lia|]. split; [exact SP3|].
  split; [exact SL|]. split; [lia|]. split; [exact ND|]. split; [reflexivity|]. split; [lia|].
  (* r3: conjunct 29, the config's flag byte is the runtime's for its slot *)
  split; [exact ST27|]. split; [exact TPA|]. split; [reflexivity|].
  (* r4 (asan r13): conjunct 30, the accounting's runtime half at the driver's state *)
  split; [exact (ART_allowB Σ m ART0)|].
  (* r4 (envAX r14): conjuncts 31 and 32 *)
  split; [exact LIBm|]. exact SP16.
Qed.

End EnvA.
