(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5bb-carry (          , class-5 contract pkg-both-p3-r3): W5BB/RT_vshB.v, RT-both, from              W5AB/RT_vshB.v md5                                  by                      (counted rules; comments below may name RT-ASan addresses) *)
(* g-residue (          ,           s3: the first read of       's L3 / L4 at the RT instance).  NEW.
         's L3 (ART_vsh_reset, DrvTRunA4): with the stack's shadow zero from the ceiling up, the virtual shadow resets.
   At the carried A runtime only ART_A's shadow_rep reads l_vsh (and l_ceil, a function of it): every other ART_A
   component, rt_wf among them, reads other layout fields.  So the reset state is the same runtime with l_vsh := [],
   and the zero shadow above the ceiling turns shadow_rep's  zrun (ceil - ACEIL) ++ vsh  into  zrun (2^47 - ACEIL).
   The same holds at             's product runtime (ART_B: ART_A of the first part plus class-5 cells read through
   FSB, which the reset does not touch).        's L4 at the product is RT_B.ART_fs_det_B's first conjunct. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.SysStep ubsan_halts.Lib.Frame
  ubsan_halts.Lib.Exec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the layout and the runtime with the virtual shadow cleared *)
Definition vsh0_lay (L : layoutA) : layoutA :=
  mkLayoutA (l_sp0 L) (l_top L) (l_PRB L) (l_SB L) (l_PAB L) (l_T L) (l_TCX L) (l_DTV L) (l_FSB L) (l_DNB L)
    (l_SSB L) (l_f0 L) (l_tid L) (l_maps0 L) (l_al0 L) [] (l_thp L).

Definition vsh0 (S : rtsA) : rtsA :=
  mkRtsA (vsh0_lay (lay S)) (pr S) (ca S) (ca_init S) (sec S) (sec_nres S) (aw S) (ql S) (qg S) (dep S)
    (fs0 S) (fs2 S) (fs4 S) (ia_init S) (credit S) (live S) (frames S).

Lemma nth_rep : forall {X} (x : X) n i, (i < n)%nat -> nth_error (repeat x n) i = Some x.
Proof.
  intros X x n. induction n as [|n IH]; intros i Hi; [lia|]. destruct i as [|i]; [reflexivity|].
  cbn [repeat nth_error]. apply IH. lia.
Qed.

(** the zero run grows over a zero tail *)
Lemma bytes_zrun_ext : forall (m : mem) (S0 A C : Z) (V : list byte),
  A mod 8 = 0 -> A <= C -> C = 2 ^ 47 - 8 * Z.of_nat (length V) ->
  bytes_at asegs m S0 (zrun ((C - A) / 8) ++ V) ->
  (forall j, (j < length V)%nat -> mrd asegs m (wa (S0 + (C - A) / 8 + Z.of_nat j)) = Some z8) ->
  bytes_at asegs m S0 (zrun ((2 ^ 47 - A) / 8)).
Proof.
  intros m S0 A C V A8 AC EC (B0 & B1 & B2) HV.
  assert (KD : C - A = 8 * ((C - A) / 8)) by (subst C; clear - A8; Z.div_mod_to_equations; lia).
  assert (K0 : 0 <= (C - A) / 8) by (apply Z.div_pos; lia).
  assert (KE : (2 ^ 47 - A) / 8 = (C - A) / 8 + Z.of_nat (length V)) by (subst C; clear - A8; Z.div_mod_to_equations; lia).
  unfold zrun in *. rewrite length_app, repeat_length in B1. rewrite KE.
  rewrite Z2Nat.inj_add by lia. rewrite Nat2Z.id.
  unfold bytes_at. split; [exact B0|]. split.
  { rewrite repeat_length. rewrite Nat2Z.inj_add. lia. }
  intros i Hi. rewrite repeat_length in Hi. rewrite (nth_rep z8 _ i Hi).
  destruct (Nat.lt_ge_cases i (Z.to_nat ((C - A) / 8))) as [Hk|Hk].
  - rewrite (B2 i ltac:(rewrite length_app, repeat_length; lia)).
    rewrite nth_error_app1 by (rewrite repeat_length; lia). apply nth_rep. exact Hk.
  - pose proof (HV (i - Z.to_nat ((C - A) / 8))%nat ltac:(lia)) as H.
    replace (S0 + (C - A) / 8 + Z.of_nat (i - Z.to_nat ((C - A) / 8))) with (S0 + Z.of_nat i) in H by lia.
    exact H.
Qed.

(** L3 at the carried A runtime *)
Lemma ART_A_vsh0 : forall (S : rtsA) (m : mem), ART_A S m ->
  (forall a, l_ceil (lay S) <= a -> a + 8 <= 2 ^ 47 -> a mod 8 = 0 -> bytes_at asegs m (shad a) [z8]) ->
  ART_A (vsh0 S) m.
Proof.
  intros S m (WF & CR & PR & CA & CH & SE & QU & DE & FS & IA & SH & VI) HZ.
  assert (A8 : l_ACEIL (lay S) mod 8 = 0).
  { pose proof WF as (LO & _). destruct LO as (_ & SP16 & _). unfold l_ACEIL, STACK_WIN.
    clear - SP16. Z.div_mod_to_equations. lia. }
  assert (SH' : shadow_rep (vsh0_lay (lay S)) m).
  { destruct SH as ((AC & BA) & ST1 & ST2 & SACC).
    unfold shadow_rep. split; [| split; [exact ST1| split; [exact ST2| exact SACC]]].
    change (l_ACEIL (vsh0_lay (lay S))) with (l_ACEIL (lay S)).
    change (l_vsh (vsh0_lay (lay S))) with (@nil byte).
    change (l_ceil (vsh0_lay (lay S))) with (2 ^ 47 - 8 * Z.of_nat (length (@nil byte))).
    cbn [length]. change (Z.of_nat 0) with 0. rewrite app_nil_r.
    replace (2 ^ 47 - 8 * 0 - l_ACEIL (lay S)) with (2 ^ 47 - l_ACEIL (lay S)) by lia.
    assert (EC : l_ceil (lay S) = 2 ^ 47 - 8 * Z.of_nat (length (l_vsh (lay S)))) by reflexivity.
    split; [lia|].
    apply (bytes_zrun_ext m _ _ (l_ceil (lay S)) (l_vsh (lay S)) A8 AC EC BA).
    intros j Hj.
    assert (HA : shad (l_ceil (lay S) + 8 * Z.of_nat j)
                 = shad (l_ACEIL (lay S)) + (l_ceil (lay S) - l_ACEIL (lay S)) / 8 + Z.of_nat j).
    { rewrite EC. unfold shad. clear - A8. Z.div_mod_to_equations. lia. }
    pose proof (HZ (l_ceil (lay S) + 8 * Z.of_nat j) ltac:(lia) ltac:(rewrite EC; lia)
                  ltac:(rewrite EC; clear; Z.div_mod_to_equations; lia)) as (_ & _ & HB).
    pose proof (HB 0%nat ltac:(cbn; lia)) as H0. cbn [nth_error] in H0.
    rewrite HA in H0. replace (shad (l_ACEIL (lay S)) + (l_ceil (lay S) - l_ACEIL (lay S)) / 8 + Z.of_nat j
                               + Z.of_nat 0) with
      (shad (l_ACEIL (lay S)) + (l_ceil (lay S) - l_ACEIL (lay S)) / 8 + Z.of_nat j) in H0 by lia.
    exact H0. }
  exact (conj WF (conj CR (conj PR (conj CA (conj CH (conj SE (conj QU (conj DE (conj FS (conj IA (conj SH' VI))))))))))).
Qed.

(**       's L3 at RTA (rt_ceil RTA S is l_ceil (lay S); zshR asegs m a 1 is bytes_at asegs m (shad a) [z8]) *)
Theorem ART_vsh_reset_A : forall (S : rtsA) (m : mem), ART RTA S m ->
  (forall a, rt_ceil RTA S <= a -> a + 8 <= USTACK_TOP -> a mod 8 = 0 -> bytes_at asegs m (shad a) [z8]) ->
  exists S', ART RTA S' m /\ rt_vsh RTA S' = [] /\ rt_live RTA S' = rt_live RTA S
             /\ rt_frames RTA S' = rt_frames RTA S /\ rt_sp0 RTA S' = rt_sp0 RTA S.
Proof.
  intros S m AR HZ. exists (vsh0 S).
  split; [exact (ART_A_vsh0 S m AR HZ)|]. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
Qed.

(** L3 at the bridge's product runtime *)
Theorem ART_vsh_reset_B : forall (B : rtsB) (m : mem), ART_B B m ->
  (forall a, l_ceil (lay (fst B)) <= a -> a + 8 <= 2 ^ 47 -> a mod 8 = 0 -> bytes_at asegs m (shad a) [z8]) ->
  exists B', ART_B B' m /\ l_vsh (lay (fst B')) = [] /\ live_B B' = live_B B /\ frames_B B' = frames_B B
             /\ sp0_B B' = sp0_B B.
Proof.
  intros [S g] m (HA & HR) HZ. exists (vsh0 S, g).
  split; [split; [exact (ART_A_vsh0 S m HA HZ)| exact HR]|].
  split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
Qed.

(**       's L4 at the product runtime: RT_B.ART_fs_det_B's first conjunct *)
Theorem ART_fs_det_frames_B : forall (B1 B2 : rtsB) (m : mem), ART_B B1 m -> ART_B B2 m -> frames_B B1 = frames_B B2.
Proof. intros B1 B2 m H1 H2. exact (proj1 (ART_fs_det_B B1 B2 m H1 H2)). Qed.
