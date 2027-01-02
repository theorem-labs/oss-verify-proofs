(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/DrvCallB.v from ZL2W/DrvCallA.v, stage md5                                  *)
(** * ZL2W.DrvCallB — DRAFT r8 (      ,           ;           s2 /        s1: the ASan driver walk (b), form (ii)).
      NEW.  r8 (asan r12, g-residue        condition 9; RtM3DefsB         , RtEnvBX         ): envX gains the
      runtime's flag bytes [rt_flag5] (envAX's new last parameter); m3A_stmt / m3_postA take the slot's cells, at AX
      ffcellsAX, so rfuzz_one_stmtA's post names them (the FC existential); ff_sep_of_envAX reads conjunct 19 in G7's
      apart form (two cases).  Every premise list is unchanged.
      r7 (asan r11 LOCKED,                   R8; RtM3DefsB         , RtEnvBX         ): m3A_stmt / m3_postA take
      the fake-frame relation ffr (before ffresh) and the release relation ffrel (G2, after ffresh); at AX they are
      ffrAX and ffrelAX.  rfuzz_one_stmtA's post is m3_postA at them, so it now ends with ffrelAX at the return and
      G5's placement of the harness frame F0.  Every premise list is unchanged; envAX's conjunct 28 (tp) is the
      caller's (DrvEnvA.envX_drv), absorbed by the positional destructs' tails here.
      r6 (G1,           form (b); g-residue's g1a RtEnvBX         ): envX gains the runtime's client statics
      [rt_cstatic] (envAX's new parameter); the config's new field rcX_st and conjunct 27 sit at the ends, so the
      positional destructs here are unchanged.
      r5 (asan r10,           condition 4; RtM3DefsB         ): m3A_stmt's new LAST premise [SZ <= 2 ^ 29] (the
      round trip's own input cap) is rfuzz_one_stmtA's last premise too, passed through by fuzzA_of_m3A; the driver
      discharges it (DrvFuzzA, from TPRE's [plen < 2^29], the binary's srl a0,s3,0x1d at        ).
      r4: over the LOCKED asan r9 (              , r9b: RtEnvBX         , RtM3DefsB         ) in             
      the runtime field rt_slot5 (envAX conjunct 22 is rt_slot5 Σ (rcX_ff c)); m3A_stmt's new ffresh premise
      (the slot is fresh, and apart from the input and its shadow), discharged here from the call's runtime state
      (A's TCTX: no class-5 frame handed out, the slot = rt_ff5) and the named runtime fact ART_live_ff_apart.
      R6 (          ): rcX_lo and envAX conjuncts 25 / 26 are part of the envAX premise, produced by target_run's walk.
      Earlier: r2 the EMPTY payload (clientAX's image case); r3 zfree from the call's runtime state.

    The ASan driver's side of target_run's call of the harness (rtb_entry_entry):
    - [rfuzz_one_stmtA]: the harness-call statement the ASan target_run walk consumes (the twin of plain Target_rt's
      [rfuzz_one_g_stmt], at RtEnvBX); [fuzzA_of_m3A]: [m3A_stmt ... ffreshAX -> rfuzz_one_stmtA].
    The runtime is abstract, as in RtEnvBX; the runtime facts the call reads of ART are NAMED hypotheses, with
    RtEnvBXLaws' names, to be discharged at the carried W5A RT. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtM2DefsB AsanUbsan.ZL2W.RtM2MemDefsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtM3DefsB
  AsanUbsan.ZL2W.RtEnvB0 AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation wz := (Z_to_bv 64).

(** an 8-aligned granule whose 8 bytes are addressable has a zero shadow byte *)
Lemma acc8_zshR : forall segs (m : mem) a, a mod 8 = 0 -> acc segs m a 8 -> zshR segs m a 1.
Proof.
  intros segs m a Ha H. destruct (H 7 ltac:(lia)) as (b & Hb & Hok).
  assert (B0 : bv_unsigned b = 0).
  { destruct Hok as [H0|(H1 & H2)]; [exact H0|]. exfalso.
    assert (E7 : (a + 7) mod 8 = 7) by (Z.div_mod_to_equations; lia). lia. }
  assert (Eb : b = z8) by (apply bv_eq; unfold z8; rewrite Z_to_bv_unsigned, B0; reflexivity).
  assert (Es : shad (a + 7) = shad a) by (unfold shad; f_equal; Z.div_mod_to_equations; lia).
  unfold zshR. cbn [repeat]. rewrite <- Es, <- Eb. exact Hb.
Qed.

Lemma acc_zero : forall segs (m : mem) D, acc segs m D 0.
Proof. intros segs m D i Hi. lia. Qed.

(** the slot's shadow end stays below the shadow top when the slot stays in user space *)
Lemma shad_slot_end : forall FF, 0 <= FF -> FF + rta_ff_size <= UTOP -> shad FF + rta_ff_sh <= SHTOP.
Proof.
  intros FF H0 H1. unfold SHTOP, shad, rta_ff_sh, rta_ff_size in *.
  (*          literal-free in the frame size (the v6 frame is        's RtM2FsB: its shadow * 8) *)
  assert (E : (FF + 196 * 8) / 8 = FF / 8 + 196) by (apply Z.div_add; lia).
  pose proof (Z.div_le_mono (FF + 196 * 8) UTOP 8 ltac:(lia) ltac:(lia)) as M. lia.
Qed.

Section CallFacts.
Context {St ptr : Type}.
(** the harness model (RtM3DefsB's e / z) *)
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
(** the runtime, abstractly (as RtEnvBX r9b: the carried W5B.A.RT_iface RT's fields) *)
Variable rts : Type.
Variable ART : rts -> mem -> Prop.
Variable rt_live : rts -> list (Z * Z).
Variable rt_frames : rts -> list (Z * nat).
Variable rt_sp0 : rts -> Z.
Variable rt_ceil : rts -> Z.
Variable rt_ff5 : rts -> Z.
Variable rt_slot5 : rts -> Z -> Prop.
(** r6 (G1, g-residue's g1a RtEnvBX 4ebbc0c5): the runtime's client statics, envAX's new parameter (conjunct 27) *)
Variable rt_cstatic : Z -> Prop.
(** r8 (asan r12): the class-5 flag byte of a slot, envAX's new parameter (conjunct 29) *)
Variable rt_flag5 : rts -> Z -> Z.
(** r9 (asan r13, condition 3): the runtime state's half of the ASan accounting, envAX's new parameter (conjunct 30;
    RT_B:             's allowB).  The destructs below end in `& _`, which absorbs the appended conjunct. *)
Variable rt_allowB : rts -> Prop.
(** the stack budgets (RtM3DefsB's; RtStkInstB's hstk_instA at the instance) *)
Variable cstk : rt_callee -> Z.
Variable hstk : rt_hcallee -> Z.
Variable fcstk : Z.
Variable fsstk : Z.

(** the runtime facts the call reads of ART (RtEnvBXLaws' names; at the carried RT: af_acc_live, af_acc_stack with
    acc8_zshR, and the slot's apartness from live blocks) *)
Hypothesis ART_acc_live : forall Σ m p n, ART Σ m -> In (p, n) (rt_live Σ) -> acc psegs m p n.
Hypothesis ART_zsh_stack : forall Σ m a, ART Σ m -> rt_sp0 Σ - STACK_WIN_X <= a -> a + 8 <= rt_ceil Σ ->
  a mod 8 = 0 -> zshR psegs m a 1.
Hypothesis ART_live_ff_apart : forall Σ m p n f, ART Σ m -> In (p, n) (rt_live Σ) ->
  rt_slot5 Σ f -> p + n <= f \/ f + rta_ff_cls <= p.

Notation envX := (envAX addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB).

(** m3A_stmt's [zfree m lo sp] at the call, from the call's own runtime state (r3) *)
Lemma zfree_of_rt : forall Σ m lo (sp : word), ART Σ m -> rt_sp0 Σ - STACK_WIN_X <= lo -> bv_unsigned sp <= rt_ceil Σ ->
  zfree m lo (bv_unsigned sp).
Proof.
  intros Σ m lo sp AR L0 SC. intros a H1 H2 H3.
  apply (ART_zsh_stack Σ m a AR); lia.
Qed.

(** m3A_stmt's [acc psegs m D SZ] for a caller block of the config (the payload copy) *)
Lemma acc_of_envAX : forall c (s : St) m O sp tp lo D SZ, envX c s m O sp tp lo -> In (D, SZ) (rcX_live c) ->
  acc psegs m D SZ.
Proof.
  intros c s m O sp tp lo D SZ (Σ & AR & _ & _ & _ & _ & _ & _ & _ & _ & INC & _) HIn.
  apply (ART_acc_live Σ m D SZ AR). apply INC. apply in_or_app. right. exact HIn.
Qed.

(** m3A_stmt's [client c s sp D SZ] for a caller block of the config below lo *)
Lemma client_of_envAX : forall c (s : St) m O sp tp lo D SZ, envX c s m O sp tp lo -> In (D, SZ) (rcX_live c) ->
  0 <= D -> 0 <= SZ -> D + SZ <= lo -> clientAX c s sp D SZ.
Proof.
  intros c s m O sp tp lo D SZ (Σ & _ & _ & _ & LS & _ & _ & SC & CB & CBU & _) HIn H0 H1 H2.
  split; [right; left; exists D, SZ; split; [exact HIn| lia]| split; lia].
Qed.

(** r2: the EMPTY payload's static (clientAX r1's image case) *)
Lemma client_empty : forall c (s : St) m O sp tp lo D, envX c s m O sp tp lo -> 0x10000 <= D < RTA_SEGTOP -> D <= lo ->
  clientAX c s sp D 0.
Proof.
  intros c s m O sp tp lo D (Σ & _ & _ & _ & LS & _ & _ & SC & CB & CBU & _) HD HL.
  split; [right; right; right; split; [reflexivity| exact HD]| split; lia].
Qed.

(** the payload at the call: the driver's copy (a caller block of the config), or the empty payload's static *)
Definition payload_at (c : rcX) (D SZ : Z) : Prop :=
  In (D, SZ) (rcX_live c) \/ (SZ = 0 /\ 0x10000 <= D < RTA_SEGTOP).

(** r4: the payload lies apart from the config's slot and from the slot's shadow (m3A_stmt's r9 premise) *)
Lemma ff_sep_of_envAX : forall c (s : St) m O sp tp lo D SZ, envX c s m O sp tp lo -> payload_at c D SZ ->
  0 <= SZ ->
  (D + SZ <= rcX_ff c \/ rcX_ff c + rta_ff_size <= D)
  /\ (D + SZ <= shad (rcX_ff c) \/ shad (rcX_ff c) + rta_ff_sh <= D).
Proof.
  intros c s m O sp tp lo D SZ
    (Σ & AR & _ & _ & LS & SEG & _ & LC & CU & _ & INC & _ & _ & _ & _ & _ & _ & APL & LIVL & TOPF & FFL & _ & SL5 & _) PA HSZ.
  assert (UP : 0 <= UTOP) by (unfold RTA_SEGTOP in SEG; lia).
  assert (UD : 0 <= UTOP / 8) by (apply Z.div_pos; lia).
  (* r8 (G7): conjunct 19's two arms (below the low shadow, or above the shadow) both put the slot above the image *)
  assert (FFS : RTA_SEGTOP <= rcX_ff c).
  { destruct TOPF as [(T1 & _)|T1]; [exact T1|]. unfold SHTOP, shad, SHB in T1. unfold RTA_SEGTOP. lia. }
  assert (FFP : 0 <= rcX_ff c) by (unfold RTA_SEGTOP in FFS; lia).
  assert (FD : 0 <= rcX_ff c / 8) by (apply Z.div_pos; lia).
  assert (SE : shad (rcX_ff c) + rta_ff_sh <= SHTOP) by (apply shad_slot_end; [exact FFP| unfold rta_ff_size in *; lia]).
  assert (S0 : shad 0 = SHB) by reflexivity.
  destruct PA as [IN|(E & HD)].
  - assert (LV : In (D, SZ) (rt_live Σ)) by (apply INC; apply in_or_app; right; exact IN).
    pose proof (proj1 (Forall_forall _ _) APL (D, SZ) IN) as AP. unfold apart_shA, chunkA in AP. cbn [fst snd] in AP.
    rewrite S0 in AP.
    split.
    + destruct (ART_live_ff_apart Σ m D SZ (rcX_ff c) AR LV SL5) as [A1|A1]; unfold rta_ff_cls, rta_ff_size in *; lia.
    + destruct AP as [B|B]; [left; unfold shad; lia| right; lia].
  - subst SZ. unfold RTA_SEGTOP in HD, FFS. split.
    + left. lia.
    + left. unfold shad, SHB. lia.
Qed.

(** the harness-call statement the ASan target_run walk consumes (plain Target_rt.rfuzz_one_g_stmt's twin) *)
Definition rfuzz_one_stmtA : Prop :=
  forall (fuel : nat)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : rcX) (s : St) (lo D SZ : Z) (bs : list byte),
  envX c s m [] sp tp lo -> frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 ->
  (* B (          ): RtM3DefsB d1e m3B_stmt budgets (the B harness frame: lo + 4384; callee stacks at sp - 1696,
     rt_xmalloc 16 bytes over cstk) *)
  0 <= lo -> lo + 4384 <= bv_unsigned sp ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned sp - 1856) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp - 1856) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp - 1856 ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp - 1856 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> payload_at c D SZ ->
  (* the call's own runtime state (A's TCTX at the call): the stack window below lo, sp below the ceiling, no
     class-5 frame handed out, and the config's slot the one the fake stack hands out next *)
  (exists Σ, ART Σ m /\ rt_sp0 Σ - STACK_WIN_X <= lo /\ bv_unsigned sp <= rt_ceil Σ
             /\ rt_frames Σ = [] /\ rt_ff5 Σ = rcX_ff c) ->
  (* r5 (asan r10): the round trip's input cap, m3A_stmt's last premise *)
  SZ <= 2 ^ 29 ->
  implM psegs (rt_fuzz_one e z fuel (map (fun b => bv_unsigned b) bs)) s
    (m3_postB envX frameAX ffrAX (@ffrelAX St rts ART rt_frames) ffcellsAX
       ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz rtb_entry_entry) fc None m (seg_rom psegs)).

Lemma fuzzA_of_m3A :
  m3B_stmt e z envX frameAX clientAX cstk hstk fcstk fsstk ffrAX (@ffreshAX St rts ART rt_frames rt_ff5)
    (@ffrelAX St rts ART rt_frames) ffcellsAX ->
  rfuzz_one_stmtA.
Proof.
  intros M3 fuel ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo D SZ bs
    EN FC AL SPB L0 L4 CST HST FST SST D0 S0 DL RO LEN IN (Σc & ARc & L0c & SCc & FRc & F5c) CAP29.
  apply (M3 fuel ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo D SZ bs
           EN FC AL SPB L0 L4 CST HST FST SST D0 S0 DL RO LEN).
  - destruct IN as [IN|(E & HD)].
    + exact (client_of_envAX c s m [] sp tp lo D SZ EN IN ltac:(lia) S0 ltac:(lia)).
    + subst SZ. exact (client_empty c s m [] sp tp lo D EN HD ltac:(lia)).
  - destruct IN as [IN|(E & HD)].
    + exact (acc_of_envAX c s m [] sp tp lo D SZ EN IN).
    + subst SZ. apply acc_zero.
  - exact (zfree_of_rt Σc m lo sp ARc L0c SCc).
  - exists (rcX_ff c). split.
    + split; [reflexivity| exists Σc; split; [exact ARc| split; [exact FRc| exact F5c]]].
    + exact (ff_sep_of_envAX c s m [] sp tp lo D SZ EN IN S0).
  - exact CAP29.
Qed.
End CallFacts.
