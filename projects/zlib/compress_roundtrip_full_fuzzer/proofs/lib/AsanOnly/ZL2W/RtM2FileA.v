(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2FileA — v6 (         , group A8 of               ,           ; over g-residue's N-11-08 text         ):
      streaming-file mode on the round-trip ASan image (RtImageA) of the v6 build, RtM3DefsA's [m2_file_stmtA]: from
      the mode dispatch in streaming-file mode, RtMProg's [mstream_file] under implM, to the harness's return
      ([mm_postA]).

    The v6 file pass (UA_rt_entry_file,           ): the name checks (two memchr), the names "sys" / "proc" behind
    getcwd(buf, 2) and errno, the path copy (malloc, memcpy, the NUL), open / fstat / open / free / fstat, run_init,
    the read buffer and ebuf, the loop, the tail, run_end, the two frees, the two closes; every exit poisons what the
    pass unpoisoned, retires the frame's header word and releases the frame (__asan_stack_free_5 on the fake arm,
    __asan_set_shadow_00 on the real arm: RtM2FsA's FSFREE / SHCLR), then returns (lffa_ext_fx1 / lffa_ext_fx2).
    Shape: the plain v6 RtM2File (        ) for the control flow; the kit of the N-11-08 text (      's RtM2MemA
    section 1, each m-name an f-name) on the v6 frame: 1568 bytes, 196 shadow bytes, the run r at FR + 688, getcwd's buffer
    at FR + 512, the struct stat at FR + 528, the plan at FR + 1072, d[] at FR + 1120. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.StrFun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.RtM2KitA
  AsanOnly.ZL2W.RtM2KitA2 AsanOnly.ZL2W.RtM2KitA3 AsanOnly.ZL2W.UA_rt_entry_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_entry_plan Asan.ZL2W.UA_run_end Asan.ZL2W.UA_rt_piece
  AsanOnly.ZL2W.UA_rt_settings_decode AsanOnly.ZL2W.UA_rt_entry_plan Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2DefsA AsanOnly.ZL2W.RtM2MemDefsA AsanOnly.ZL2W.RtM2FsA
  AsanOnly.ZL2W.RtM3DefsA AsanOnly.ZL2W.RtM2FileHA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2FileDefs
  AsanOnly.ZL2W.RtM2FileDefsA AsanOnly.ZL2W.RtM2DStepFileDefsA AsanOnly.ZL2W.UA_rt_entry_file.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_plan_chain Core.ZL2W.U_cells_conv
  Core.ZL2W.U_rt_entry_file.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ** 0. Image-level helpers *)

(** the release entries the walk calls are RtM2FsA's (vm_compute over the symbols) *)
Lemma fpc_shclr : rta_shclr_pc = lffa_real_free. Proof. vm_compute. reflexivity. Qed.
Lemma fpc_fsfree : rta_fsfree_pc = lffa_fake_free. Proof. vm_compute. reflexivity. Qed.
(** ... and so are the callees' (RtM2DefsA, RtM2MemDefsA, RtM2FileDefsA) *)
Lemma fpc_malloc : rta_callee_pc RCMalloc = lffa_malloc. Proof. vm_compute. reflexivity. Qed.
Lemma fpc_free : rta_callee_pc RCFree = lffa_free. Proof. vm_compute. reflexivity. Qed.
Lemma fpc_bcmp : rta_callee_pc RCMemcmp = lffa_bcmp. Proof. vm_compute. reflexivity. Qed.
Lemma fpc_open : rta_fcallee_pc RFOpen = lffa_open. Proof. vm_compute. reflexivity. Qed.
Lemma fpc_read : rta_fcallee_pc RFRead = lffa_read. Proof. vm_compute. reflexivity. Qed.
Lemma fpc_close : rta_fcallee_pc RFClose = lffa_close. Proof. vm_compute. reflexivity. Qed.
Lemma fpc_fstat : rta_fcallee_pc RFFstat = lffa_fstat. Proof. vm_compute. reflexivity. Qed.
Lemma fpc_getcwd : rta_fcallee_pc RFGetcwd = lffa_getcwd. Proof. vm_compute. reflexivity. Qed.
Lemma fpc_errno : rta_fcallee_pc RFErrno = lffa_errno. Proof. vm_compute. reflexivity. Qed.
Lemma fpc_memchr : RTA_MEMCHR = lffa_memchr. Proof. vm_compute. reflexivity. Qed.
Lemma fpc_memcpy : RTA_MEMCPY = lffa_memcpy. Proof. vm_compute. reflexivity. Qed.
Lemma fpc_runinit : rta_hcallee_pc HRunInit = lffa_run_init. Proof. vm_compute. reflexivity. Qed.
Lemma fpc_dstep : rta_hcallee_pc HDeflateStep = lffa_deflate_step. Proof. vm_compute. reflexivity. Qed.
Lemma fpc_sdone : rta_hcallee_pc HStreamDone = lffa_stream_done. Proof. vm_compute. reflexivity. Qed.
Lemma fpc_runend : rta_hcallee_pc HRunEnd = lffa_run_end. Proof. vm_compute. reflexivity. Qed.


Lemma frep1 : forall {T} (x : T) (n k : nat), (k < n)%nat -> firstn 1 (skipn k (repeat x n)) = [x].
Proof.
  intros T x n. induction n as [|n IH]; intros k Hk; [lia|].
  destruct k as [|k]; cbn [repeat skipn]; [destruct n; reflexivity|]. apply IH. lia.
Qed.
Lemma fslot_out : forall (m : mem) A (a b : word) (c : word), ro_cells psegs m A [C8 a; C8 b; C4 c] ->
  ro_cells psegs m (A + 8) [C8 b].
Proof.
  intros m A a b c H. change [C8 a; C8 b; C4 c] with ([C8 a] ++ [C8 b] ++ [C4 c]) in H.
  apply roc_app in H. destruct H as [_ H]. apply roc_app in H. destruct H as [H _].
  eapply roc_eq; [exact H| cbn [cells_size csize]; lia].
Qed.

(** a plan's step slot at the model's index (plain RtM2Mem's dstep_slot, on plan_cellsA) *)
Lemma fdstep_slot : forall (m : mem) F pl (k : nat), plan_cellsA m F pl -> plan_ok pl ->
  let st := nth (Nat.modulo k (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH) in
  ro_cells psegs m (F + 48 + 24 * (Z.of_nat k mod Z.of_nat (p_nd pl)))
    [C8 (wz (st_in st)); C8 (wz (st_out st)); C4 (wz (st_flush st))]
  /\ step_ok st /\ st_flush st <= 5 /\ (1 <= p_nd pl <= 8)%nat.
Proof.
  intros m F pl k (_ & _ & _ & PD & _) (ND & _ & DOK & _ & DF5 & _) st.
  assert (KM : (Nat.modulo k (p_nd pl) < 8)%nat) by (pose proof (Nat.mod_upper_bound k (p_nd pl) ltac:(lia)); lia).
  pose proof (PD _ (conj (Nat.le_0_l _) KM)) as H.
  unfold U_rt_plan_chain.step_cells, U_rt_plan_chain.dflt_step in H. rewrite Nat2Z.inj_mod in H.
  split; [exact (proj1 H)|]. split; [apply DOK; exact KM|]. split; [apply DF5; exact KM| exact ND].
Qed.

(** the plan's flag cells at F + 32 / F + 36 *)
Lemma fplan_flags : forall (m : mem) F pl, plan_cellsA m F pl ->
  ro_cells psegs m (F + 32) [C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]
  /\ ro_cells psegs m (F + 36) [C4 (wz (Z.of_nat (p_nd pl)))].
Proof.
  intros m F pl (_ & PFM & _).
  change [C4 (wz (Z.b2z (p_file pl))); C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]
    with ([C4 (wz (Z.b2z (p_file pl)))] ++ [C4 (wz (Z.b2z (p_finlast pl)))] ++ [C4 (wz (Z.of_nat (p_nd pl)))]) in PFM.
  pose proof PFM as PF2. apply rwc_app in PFM. destruct PFM as [_ PFM1].
  split; [eapply roc_eq; [exact (proj1 PFM1)| cbn [cells_size csize]; lia]|].
  apply rwc_app in PF2. destruct PF2 as [_ PF2]. apply rwc_app in PF2. destruct PF2 as [_ PF3].
  eapply roc_eq; [exact (proj1 PF3)| cbn [cells_size csize]; lia].
Qed.

(** an owned byte is not its own shadow byte (an instance obligation of RtM2FileA, like RtM2ShA's LA7: at RtEnvA5 /
    RtEnvA6 every owned block lies apart from the shadow region).  UA_rt_entry_file's F4 stores the path's NUL behind
    ASan's check and asks the stored byte apart from its shadow byte. *)
Definition law_own_unsha {St ptr Cl : Type} (addr : ptr -> Z)
    (env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop) : Prop :=
  forall c s m O sp tp lo p k x, env c s m O sp tp lo -> In (p, k) O -> addr p <= x < addr p + k -> x <> shad x.



(** ** 1. The kit (      's RtM2MemA section 1, every m-name renamed to an f-name) *)

Section FileA.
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
Variable ffrel : St -> mem -> Prop.
(** r12: the slot's runtime cells and the slot held (RtM2FsA); LF8 / LF9 carry and place them *)
Variable ffcells : Cl -> Z -> list (Z * Z).
Variable ffheld : Cl -> St -> mem -> Z -> Prop.
Hypothesis LF8 : law_ffheld_frame env frame ffcells ffheld.
Hypothesis LF9 : law_ffcells_apart env client ffr ffcells.
Variable rcore : mrun z -> St -> mem -> Z -> Z -> Prop.
Variable rown : mrun z -> list (ptr * Z).
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis MON : rt_eff_spec_monad e.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis L_cown : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  env c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> client c s fp A n.
Hypothesis LSP : law_sha_place env client.
Hypothesis LSA : law_sha_apart env client.
Hypothesis LSOWN : law_sha_own env frame ffr.
Hypothesis LFP : law_ff_place env ffr.
Hypothesis LFC : law_ff_client client ffr.
Hypothesis LSF : law_sha_frame frame client.
Hypothesis LSFREE : law_sha_free env frame.
Hypothesis LFF : law_ff_frame frame ffr.
Hypothesis LSO : law_sha_owned addr env.
Hypothesis RCX : rcore_xportA z addr rcore rown.
Hypothesis RCE : rcore_es z rcore.
Hypothesis ROE : rown_es z rown.
(** the run core survives a call that is not a harness function (the mallocs, the reads), as plain RtM2File's RCC
    (instance-proved at rcore_cA with the M3 twin) *)
Hypothesis RCC : forall c r s s' m m' sp X R PL,
  rcore r s m R PL -> frame c s s' m m' sp X -> client c s sp R RT_ES ->
  disjoint_from X R RT_ES -> keeps psegs (fp_of addr (rown r)) m m' ->
  rcore r s' m' R PL.
Hypothesis MALLOC : rta_malloc_spec e addr env frame cstk.
Hypothesis FREE : rta_free_spec e addr env frame cstk.
Hypothesis MEMCHR : rta_memchr_cspec addr env frame fcstk.
Hypothesis MEMCPY : rta_memcpy_cspec addr env frame fcstk.
Hypothesis OPEN : rta_open_spec e addr env frame (fun _ => fcstk).
Hypothesis READ : rta_read_spec e addr env frame (fun _ => fcstk).
Hypothesis CLOSE : rta_close_spec e addr env frame (fun _ => fcstk).
Hypothesis RUNINIT : rta_run_init_spec e z addr env frame client hstk rcore rown.
Hypothesis SDONE : rta_stream_done_spec e z addr env frame client hstk rcore rown.
Hypothesis RUNEND : rta_run_end_spec e z env frame client hstk rcore rown.
Hypothesis DSTEPF : forall (fd : Z) (eb : ptr),
  rta_deflate_step_file_spec e z addr env frame client hstk rcore rown (fcmpA z addr fd eb) [(eb, RT_PIECE_MAX)].
Hypothesis FSFREE : rta_fsfree_spec env frame ffr fsstk ffrel ffcells ffheld.
Hypothesis SHCLR : rta_shclr_spec env frame client fsstk.
(** an owned byte is not its own shadow byte (F4's NUL store; an instance obligation) *)
Hypothesis LOU : law_own_unsha addr env.
Hypothesis LA7 : law_sha_own_apart addr env client.
(** v6 (         ): the file pass's new callees (RtM2FileDefsA's FCalleesA6 and RtM2DefsA's memcmp, the plain v6
    RtM2File's FSTAT / MEMCMP / EA / GETCWD / ERRNO in their ASan forms) *)
Hypothesis FSTAT : rta_fstat_spec e addr env frame client (fun _ => fcstk).
Hypothesis MEMCMP : rta_memcmp_spec addr env frame cstk.
Variable EA : Z.
Hypothesis GETCWD : rta_getcwd_spec e addr env frame client (fun _ => fcstk) EA.
Hypothesis ERRNO : rta_errno_spec addr env frame (fun _ => fcstk) EA.
(** the errno cell: a nonzero, 4-aligned int (the UBSan twin's EA_OK, with its range) *)
Hypothesis EA_OK : 0 < EA /\ EA mod 4 = 0 /\ EA + 4 <= 2 ^ 64.
(** an instance obligation (         , v6): the two .rodata literals bcmp compares the name with are addressable at
    every state env describes (ASan's global redzones lie after them; bcmp's interceptor checks both ranges) *)
Hypothesis LLIT : forall c s m O sp tp lo, env c s m O sp tp lo -> acc psegs m lffa_sys 3 /\ acc psegs m lffa_proc 4.


Section SmallF.
Variables (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo S1 FR FK P N : Z) (pl : rt_plan)
  (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (jA jg : list byte)
  (x64 : word).
Hypothesis HE0 : env c s00 m00 [] sp0 tp lo.
Hypothesis HSPB : bv_unsigned sp0 < 2 ^ 62.
Hypothesis HLO0 : 0 <= lo.
Hypothesis HLOSP : lo + 4320 <= bv_unsigned sp0.
Hypothesis HCS : forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp0 - 1792.
Hypothesis HHS : forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp0 - 1792.
Hypothesis HFC : 0 <= fcstk /\ lo + fcstk <= bv_unsigned sp0 - 1792.
Hypothesis HFS : 0 <= fsstk /\ lo + fsstk <= bv_unsigned sp0 - 1792.
Hypothesis HS1 : S1 = Z.land (bv_unsigned sp0 - 192) (-32).
Hypothesis HLOS : lo <= S1 - 4096.
Hypothesis HGEO : m3a_geo S1 FR.
(* r12 (G7): the fake frame and its shadow apart, either order *)
Hypothesis HFK : (FK = 0 /\ FR = S1 - 1568)
  \/ (FK = FR /\ 0 < FR /\ FR + 1568 <= lo /\ (shad FR + 196 <= FR \/ FR + 1568 <= shad FR)).
Hypothesis HSHF : shad FR + 196 <= lo.
Hypothesis HSHL : forall x, 0 <= x < bv_unsigned sp0 -> shad x < lo.
Hypothesis HP : 0 <= P.
Hypothesis HN : 0 <= N.
Hypothesis HPN : P + N + 8 <= lo.
Hypothesis HLEN : length rest = Z.to_nat N.
Hypothesis HDIN : P + N <= FR \/ FR + 1568 <= P.
(** r10 (malloc-form-0145): the file name lies within the round trip's 2^29 input cap (its malloc's bound) *)
Hypothesis HN29 : N <= 2 ^ 29.
Hypothesis HPOK : plan_ok pl /\ iflush_ok pl.
(** r11: the real arm's release (plan_postA's real arm) *)
Hypothesis HREL : FK = 0 -> forall s1 m1, ffrel s1 m1.

(** the callees' sp: the frame on the real arm, the realigned sp on the fake arm *)
Definition fsp : Z := if FK =? 0 then FR else S1.

Lemma fgeo : 0 <= bv_unsigned sp0 < 2 ^ 62 /\ bv_unsigned sp0 - 223 <= S1 <= bv_unsigned sp0 - 192
  /\ S1 mod 32 = 0 /\ FR mod 32 = 0 /\ 0 <= FR /\ FR + 1568 <= S1 /\ lo <= fsp /\ fsp <= S1 /\ fsp mod 16 = 0
  /\ ((FK = 0 /\ fsp = FR /\ lo <= FR)
      \/ (FK <> 0 /\ fsp = S1 /\ FR + 1568 <= lo /\ 0 < FR /\ (shad FR + 196 <= FR \/ FR + 1568 <= shad FR)))
  /\ bv_unsigned (wz fsp) = fsp.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN.
  clear HDIN.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  pose proof (pca_land32 (bv_unsigned sp0 - 192)) as L32. rewrite <- HS1 in L32.
  assert (S32 : S1 mod 32 = 0) by (rewrite L32; Z.div_mod_to_equations; lia).
  assert (SB : bv_unsigned sp0 - 223 <= S1 <= bv_unsigned sp0 - 192) by (rewrite L32; Z.div_mod_to_equations; lia).
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  assert (S16 : S1 mod 16 = 0) by (Z.div_mod_to_equations; lia).
  assert (F16 : FR mod 16 = 0) by (Z.div_mod_to_equations; lia).
  unfold fsp. destruct (Z.eqb_spec FK 0) as [K0|K0].
  - destruct HFK as [(_ & EFR)|(EFK & FR0 & _)]; [| lia].
    assert (U : bv_unsigned (wz FR) = FR) by (apply unsigned_lit; lia).
    split; [lia|]. split; [lia|]. split; [exact S32|]. split; [exact G5|]. split; [lia|]. split; [lia|].
    split; [lia|]. split; [lia|]. split; [exact F16|]. split; [left; lia| exact U].
  - destruct HFK as [(K1 & _)|(EFK & FR0 & FL & FS)]; [lia|].
    assert (U : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
    split; [lia|]. split; [lia|]. split; [exact S32|]. split; [exact G5|]. split; [lia|]. split; [lia|].
    split; [lia|]. split; [lia|]. split; [exact S16|].
    split; [right; split; [lia|]; split; [lia|]; split; [lia|]; split; [lia| exact FS]| exact U].
Qed.

(** the bytes every call and write keeps (RtM2WholeA's wkept) *)
Definition fkept (x : Z) : Prop :=
  fsp <= x \/ (FR <= x < FR + 1560) \/ (shad FR <= x < shad FR + 195) \/ (FK = 0 /\ x = shad FR + 195)
  \/ (P <= x < P + N).

Definition f_arm (s : St) : Prop :=
  (FK = 0 /\ FR = S1 - 1568)
  \/ (FK = FR /\ 0 < FR /\ ffr c s FR /\ (P + N <= FR \/ FR + 1568 <= P) /\ (P + N <= shad FR \/ shad FR + 196 <= P)
      /\ (FR + 1568 <= shad 0 \/ shad UTOP <= FR)).

(* r12: the frame's footprint names the slot's cells on the fake arm; the slot held (appended) *)
Definition fhb (O : list (ptr * Z)) (s : St) (m : mem) : Prop :=
  env c s m O sp0 tp lo /\ frame c s00 s m00 m sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsA ffcells c FK FR)
  /\ zfree m lo fsp /\ client c s sp0 P N /\ acc psegs m P N /\ f_arm s /\ (FK = 0 \/ ffheld c s m FR).

(** r12: a frame step inside the harness frame and its shadow lifts to fhb's footprint *)
Lemma ff_up : forall s s' (m m' : mem), frame c s s' m m' sp0 [sha_of FR 1568; (FR, FR + 1568)] ->
  frame c s s' m m' sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsA ffcells c FK FR).
Proof using St ptr Cl addr env frame client ffcells LAWS EA c sp0 FR FK N rest HLEN.
  intros s s' m m' F. pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_fmono & _).
  eapply L_fmono; [exact F| lia|]. intros x Hx. exact (proj1 (outside_app_fs_inv _ _ _ Hx)).
Qed.

(** r12: the slot stays held across a step inside the harness frame and its shadow (LF8, LF9) *)
Lemma ff_held : forall O O' s s' m m' (sp sp' : word) X, env c s m O sp0 tp lo -> env c s' m' O' sp' tp lo ->
  f_arm s -> (FK = 0 \/ ffheld c s m FR) -> frame c s s' m m' sp X ->
  (forall x, outside [(FR, FR + 1568); (shad FR, shad FR + 196)] x -> outside X x) ->
  FK = 0 \/ ffheld c s' m' FR.
Proof using St ptr Cl env frame client ffr ffcells ffheld LF8 LF9 c sp0 tp lo S1 FR FK P N.
  intros O O' s s' m m' sp sp' X E E' ARM HLD F SUB.
  destruct ARM as [(K0 & _)|(EFK & FR0 & FFR & _)]; [left; exact K0|].
  destruct HLD as [K0|H]; [left; exact K0| right].
  eapply (ffheld_carry env frame client ffr ffcells ffheld LF8 LF9); [exact E| exact E'| exact FFR| exact H| exact F|].
  intros x Hx. apply SUB. unfold rta_ff_size, rta_ff_sh in Hx. exact Hx.
Qed.

Lemma fesp : forall O s m, fhb O s m -> env c s m O (wz fsp) tp lo.
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LAWS EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN.
  intros O s m (E & _). pose proof fgeo as (SPR & SB & _ & _ & _ & _ & GL & GU & _ & _ & USP).
  eapply call_env; [exact LAWS| exact E| rewrite USP; lia].
Qed.

(** the frame's bytes below its last 8 are client memory of a call at the callees' sp *)
Lemma fcl_at : forall O s m, fhb O s m -> forall A n, FR <= A -> A + n <= FR + 1560 -> 0 <= n ->
  client c s (wz fsp) A n.
Proof using St ptr Cl env frame client ffr ffcells ffheld L_cown LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN.
  intros O s m (E & _ & _ & _ & _ & ARM & _) A n H1 H2 H3.
  pose proof fgeo as (SPR & SB & _ & _ & G0 & GS & GL & GU & _ & ARMG & USP).
  destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & _)].
  - destruct ARMG as [(_ & ESP & _)|(K1 & _)]; [| lia].
    eapply L_cown; [exact E| rewrite USP; lia| lia].
  - exact (LFC c s (wz fsp) FR A n FFR H1 ltac:(unfold rta_ff_size; lia) H3).
Qed.

(** a free-stack granule's shadow byte misses the frame's first 1560 bytes (RtM2WholeA's ws_free_win, on the whole
    client part of the frame) *)
Lemma ffree_fr : forall O s m, fhb O s m -> forall a, lo <= a -> a + 8 <= fsp ->
  shad a < FR \/ FR + 1560 <= shad a.
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cown LSA LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN.
  intros O s m HB a Ha1 Ha2. pose proof HB as (E & _ & _ & _ & _ & ARM & _).
  pose proof fgeo as (SPR & SB & _ & _ & G0 & GS & GL & GU & _ & ARMG & USP).
  destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & FR0 & _)].
  - left. pose proof (HSHL a ltac:(lia)). lia.
  - destruct ARM as [(K0 & _)|(EFK & FR0' & FFR & _)]; [lia|].
    assert (UL : bv_unsigned (wz lo) = lo) by (apply unsigned_lit; lia).
    assert (EL : env c s m O (wz lo) tp lo) by (eapply call_env; [exact LAWS| exact E| rewrite UL; lia]).
    assert (CA : client c s (wz lo) a 8) by (eapply L_cown; [exact E| rewrite UL; lia| lia]).
    pose proof (LFC c s (wz lo) FR FR 1560 FFR ltac:(lia) ltac:(unfold rta_ff_size; lia) ltac:(lia)) as CW.
    destruct (Z_lt_le_dec (shad a) FR) as [H|H]; [left; exact H|].
    destruct (Z_lt_le_dec (shad a) (FR + 1560)) as [H'|H']; [| right; exact H'].
    exfalso. exact (LSA c s m O (wz lo) tp lo a 8 FR 1560 a EL CA CW ltac:(lia) ltac:(lia)).
Qed.

(** an input byte's shadow byte misses the frame's first 1560 bytes (LA5) *)
Lemma fin_fr : forall O s m, fhb O s m -> forall x, P <= x < P + N -> shad x < FR \/ FR + 1560 <= shad x.
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cmono L_cown LSA LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN.
  intros O s m HB x Hx. pose proof HB as (_ & _ & _ & CL & _).
  pose proof fgeo as (SPR & SB & _ & _ & G0 & GS & GL & GU & _ & ARMG & USP).
  pose proof (fesp O s m HB) as ES.
  assert (CI : client c s (wz fsp) P N) by (eapply L_cmono; [exact CL| rewrite USP; lia]).
  pose proof (fcl_at O s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia)) as CW.
  destruct (Z_lt_le_dec (shad x) FR) as [H|H]; [left; exact H|].
  destruct (Z_lt_le_dec (shad x) (FR + 1560)) as [H'|H']; [| right; exact H'].
  exfalso. exact (LSA c s m O (wz fsp) tp lo P N FR 1560 x ES CI CW Hx ltac:(lia)).
Qed.

(** A callee call at the callees' sp, for any footprint X inside the frame and its shadow that misses the free
    stack's and the input's shadow (RtM2WholeA's ws_call, whose X lay in [FR + 416, FR + 488)). *)
Lemma fcall : forall O O' s s' m m' X,
  fhb O s m -> frame c s s' m m' (wz fsp) X -> env c s' m' O' (wz fsp) tp lo ->
  (forall x, outside [sha_of FR 1568; (FR, FR + 1568)] x -> outside X x) ->
  (forall a, lo <= a -> a + 8 <= fsp -> outside X (shad a)) ->
  (forall x, P <= x < P + N -> outside X (shad x)) ->
  (forall a, fsp <= a < bv_unsigned sp0 -> ~ outside X a ->
     wview psegs m' (wa a) <> None /\ exists b, mrd psegs m' (wa a) = Some b) ->
  fhb O' s' m' /\ agree_outK X fkept m m'.
Proof using CLAWS EA_OK HDIN HE0 HFK HGEO HLEN HLOS HLOSP HN HP HPN HS1 HSHF HSPB LAWS LF8 LF9 LFC LFF LSF LSFREE
  L_cmono L_cown.
  intros O O' s s' m m' X HB F E' XIN XFR XIN2 XRW.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof CLAWS as (L_cfr & L_ckeep & L_cstk).
  pose proof (fesp O s m HB) as ES.
  pose proof (fcl_at O s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia)) as CW.
  assert (CI : client c s (wz fsp) P N) by (eapply L_cmono; [exact CL| rewrite USP; lia]).
  assert (FX : frame c s s' m m' sp0 [sha_of FR 1568; (FR, FR + 1568)]).
  { eapply L_fmono; [exact F| rewrite USP; lia|]. exact XIN. }
  split.
  - split; [|split; [|split; [|split; [|split]]]].
    + eapply ret_env; [exact LAWS| exact E'| exact HE0| rewrite USP; lia|].
      eapply stk_call; [exact LAWS| | exact F| rewrite USP; exact XRW].
      rewrite USP. pose proof (L_stk _ _ _ _ _ _ _ E) as ST.
      exact (proj2 (stk_split psegs m lo fsp (bv_unsigned sp0) ST ltac:(lia))).
    + eapply L_ftr; [exact FRA| exact (ff_up _ _ _ _ FX)].
    + intros a Ha1 Ha2 Ha3.
      eapply LSFREE; [exact ES| exact F| exact Ha1| rewrite USP; exact Ha2| exact Ha3| exact (XFR a Ha1 Ha2)|
                      exact (ZF a Ha1 Ha2 Ha3)].
    + eapply L_cfr; [exact FX| exact CL].
    + apply (acc_keep m m' P N); [| exact AC]. intros x Hx.
      eapply LSF; [exact F| exact CI| exact Hx| exact (XIN2 x Hx)].
    + split.
      * destruct ARM as [R|(EFK & FR0 & FFR & D1 & D2 & D3)]; [left; exact R|].
        right. split; [exact EFK|]. split; [exact FR0|].
        split; [exact (LFF c s s' m m' (wz fsp) X FR F FFR)|]. split; [exact D1| split; [exact D2| exact D3]].
      * (* r12: the slot stays held (the call's footprint lies in the frame and its shadow) *)
        eapply (ff_held O O' s s' m m' (wz fsp) (wz fsp) X E E' ARM HLD F).
        assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
        assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196))
          by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
        intros x Hx. apply XIN. rewrite SOF. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & _).
        split; [exact H2| split; [exact H1| exact I]].
  - intros x HK HO. unfold fkept in HK.
    assert (XE : wa (bv_unsigned x) = x) by (unfold wa; apply Z_to_bv_bv_unsigned).
    destruct HK as [H|[H|[H|[H|H]]]].
    + eapply L_above; [exact F| rewrite USP; exact H| exact HO].
    + eapply L_ckeep; [exact F| exact CW| lia| exact HO].
    + set (y := FR + 8 * (bv_unsigned x - shad FR)).
      assert (SY : shad y = bv_unsigned x) by (unfold y; rewrite pca_shad_add8; lia).
      pose proof (LSF c s s' m m' (wz fsp) X FR 1560 y F CW ltac:(unfold y; lia) ltac:(rewrite SY; exact HO)) as R.
      rewrite SY, XE in R. exact R.
    + destruct H as [K0 Hx].
      destruct ARMG as [(_ & ESP & LF)|(K1 & _)]; [| lia].
      assert (CF : client c s (wz fsp) FR 1568) by (eapply L_cown; [exact E| rewrite USP; lia| lia]).
      assert (SY : shad (FR + 1560) = bv_unsigned x)
        by (replace (FR + 1560) with (FR + 8 * 195) by lia; rewrite pca_shad_add8; lia).
      pose proof (LSF c s s' m m' (wz fsp) X FR 1568 (FR + 1560) F CF ltac:(lia) ltac:(rewrite SY; exact HO)) as R.
      rewrite SY, XE in R. exact R.
    + eapply L_ckeep; [exact F| exact CI| lia| exact HO].
Qed.

(** the first instance: a footprint inside the frame's first 1560 bytes *)
Lemma fcall_fr : forall O O' s s' m m' X,
  fhb O s m -> frame c s s' m m' (wz fsp) X -> env c s' m' O' (wz fsp) tp lo ->
  Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1560) X ->
  (forall a, fsp <= a < bv_unsigned sp0 -> ~ outside X a ->
     wview psegs m' (wa a) <> None /\ exists b, mrd psegs m' (wa a) = Some b) ->
  fhb O' s' m' /\ agree_outK X fkept m m'.
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN.
  intros O O' s s' m m' X HB F E' HX XRW.
  eapply fcall; [exact HB| exact F| exact E'| | | | exact XRW].
  - intros x Hx. cbn [outside sha_of] in Hx. apply (ws_out_iv X FR (FR + 1560)); [exact HX| lia].
  - intros a Ha1 Ha2. apply (ws_out_iv X FR (FR + 1560)); [exact HX| exact (ffree_fr O s m HB a Ha1 Ha2)].
  - intros x Hx. apply (ws_out_iv X FR (FR + 1560)); [exact HX| exact (fin_fr O s m HB x Hx)].
Qed.

(** the second instance: a footprint inside the frame's 196 shadow bytes (the releases) *)
Lemma fcall_sh : forall O O' s s' m m' X,
  fhb O s m -> frame c s s' m m' (wz fsp) X -> env c s' m' O' (wz fsp) tp lo ->
  Forall (fun iv => shad FR <= fst iv /\ snd iv <= shad FR + 196) X ->
  fhb O' s' m' /\ agree_outK X fkept m m'.
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HE0 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros O O' s s' m m' X HB F E' HX.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196)) by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
  eapply fcall; [exact HB| exact F| exact E'| | | |].
  - intros x Hx. rewrite SOF in Hx. cbn [outside] in Hx. apply (ws_out_iv X (shad FR) (shad FR + 196)); [exact HX| lia].
  - intros a Ha1 Ha2. apply (ws_out_iv X (shad FR) (shad FR + 196)); [exact HX|].
    destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & FR0 & _)];
      [pose proof (wa_sh_out FR a F8 ltac:(lia))| pose proof (wa_sh_out FR a F8 ltac:(lia))]; lia.
  - intros x Hx. apply (ws_out_iv X (shad FR) (shad FR + 196)); [exact HX|].
    pose proof (wa_sh_out FR x F8 ltac:(lia)). lia.
  - intros a Ha HO. exfalso. apply HO. apply (ws_out_iv X (shad FR) (shad FR + 196)); [exact HX| lia].
Qed.

(** A harness write: shadow bytes of its frame (LA6), then bytes of the frame's first 1560 (own write on the real
    arm, client write on the fake arm) -- RtM2WholeA's ws_write on the whole client part of the frame. *)
Lemma fwrite : forall O s m m' Wsh Wc,
  fhb O s m -> munch (Wsh ++ Wc) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => shad FR <= fst iv /\ snd iv <= shad FR + 195) Wsh ->
  Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1560) Wc ->
  fhb O s m' /\ agree_outK (Wsh ++ Wc) fkept m m'.
Proof.
  intros O s m m' Wsh Wc HB MU WM MI' HS HC.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof (L_mi _ _ _ _ _ _ _ E) as MI.
  destruct (pca_munch_split Wsh Wc m m' MU WM MI MI') as (m1 & MU1 & MU2 & WM1 & WM2 & MI1).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196)) by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
  assert (OWN : (lo <= FR /\ FR + 1568 <= bv_unsigned sp0) \/ (ffr c s FR /\ 1568 = rta_ff_size)).
  { destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & _)]; [left; lia| right; split; [exact FFR| reflexivity]]. }
  assert (SUB1 : sub_fp Wsh [sha_of FR 1568]).
  { rewrite SOF. intros x Hx. cbn [outside] in Hx. apply (ws_out_iv Wsh (shad FR) (shad FR + 195)); [exact HS| lia]. }
  destruct (LSOWN c s m m1 O sp0 tp lo FR 1568 Wsh E ltac:(lia) OWN MU1 SUB1 WM1 MI1) as [E1 F1].
  assert (F1' : frame c s s m m1 sp0 [sha_of FR 1568; (FR, FR + 1568)]).
  { eapply L_fmono; [exact F1| lia|]. intros x Hx. rewrite SOF in Hx. cbn [outside] in Hx.
    apply (ws_out_iv Wsh (shad FR) (shad FR + 195)); [exact HS| lia]. }
  assert (EF2 : env c s m' O sp0 tp lo /\ frame c s s m1 m' sp0 [sha_of FR 1568; (FR, FR + 1568)]).
  { destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & FR0 & _)].
    - assert (MU2' : munch ((lo, bv_unsigned sp0) :: fp_of addr O) m1 m').
      { eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx.
        apply (ws_out_iv Wc FR (FR + 1560)); [exact HC| lia]. }
      destruct (L_own c s m1 m' O sp0 tp lo E1 MU2' WM2 MI') as [E2 F2].
      split; [exact E2|]. eapply L_fmono; [exact F2| lia| intros x _; exact I].
    - destruct ARM as [(K0 & _)|(EFK & FR0' & FFR & _)]; [lia|].
      pose proof (LFC c s sp0 FR FR 1560 FFR ltac:(lia) ltac:(unfold rta_ff_size; lia) ltac:(lia)) as CW.
      assert (MU2' : munch [(FR, FR + 1560)] m1 m').
      { eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx.
        apply (ws_out_iv Wc FR (FR + 1560)); [exact HC| lia]. }
      destruct (L_cwr c s m1 m' O sp0 tp lo FR 1560 E1 CW MU2' WM2 MI') as [E2 F2].
      split; [exact E2|]. eapply L_fmono; [exact F2| lia|]. intros x Hx. cbn [outside sha_of] in Hx |- *. lia. }
  destruct EF2 as [E2 F2].
  assert (F12 : frame c s s m m' sp0 [sha_of FR 1568; (FR, FR + 1568)]) by (eapply L_ftr; [exact F1'| exact F2]).
  (* r12: the slot stays held (the writes lie in the frame and its shadow) *)
  assert (HLD' : FK = 0 \/ ffheld c s m' FR).
  { eapply (ff_held O O s s m m' sp0 sp0 _ E E2 ARM HLD F12).
    intros x Hx. rewrite SOF. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & _).
    split; [exact H2| split; [exact H1| exact I]]. }
  split.
  - split; [exact E2|]. split; [eapply L_ftr; [exact FRA| exact (ff_up _ _ _ _ F12)]|].
    split; [|split; [exact CL|split; [|split; [exact ARM| exact HLD']]]].
    + intros a Ha1 Ha2 Ha3. eapply zshR_munch; [exact (ZF a Ha1 Ha2 Ha3)| exact MU|]. change (Z.of_nat 1) with 1.
      apply ws_dj_app.
      * apply (ws_dj Wsh (shad FR) (shad FR + 195)); [exact HS|].
        destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & _)];
          [pose proof (wa_sh_out FR a F8 ltac:(lia))| pose proof (wa_sh_out FR a F8 ltac:(lia))]; lia.
      * apply (ws_dj Wc FR (FR + 1560)); [exact HC|].
        pose proof (ffree_fr O s m HB a Ha1 Ha2). lia.
    + eapply acc_munch; [exact MU| | exact AC]. intros i Hi. apply ws_dj_app.
      * apply (ws_dj Wsh (shad FR) (shad FR + 195)); [exact HS|].
        pose proof (wa_sh_out FR (P + i) F8 ltac:(lia)). lia.
      * apply (ws_dj Wc FR (FR + 1560)); [exact HC|].
        pose proof (fin_fr O s m HB (P + i) ltac:(lia)). lia.
  - apply ao_munchK. exact MU.
Qed.

Lemma fao_tr : forall W (m1 m2 m3 : mem), agree_outK W fkept m1 m2 -> agree_outK W fkept m2 m3 ->
  agree_outK W fkept m1 m3.
Proof. intros W m1 m2 m3 H1 H2 x HK HO. rewrite (H2 x HK HO). exact (H1 x HK HO). Qed.

Lemma fao_sub : forall W W' (m m' : mem), agree_outK W fkept m m' -> (forall x, outside W' x -> outside W x) ->
  agree_outK W' fkept m m'.
Proof. intros W W' m m' H S x HK HO. exact (H x HK (S _ HO)). Qed.

Definition fsv : list cell := m3a_saves rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x.

(** v6: the locals at S1 (UA_rt_entry_plan's lfa_top_end: S1 + 8 the run r, + 16 getcwd's buffer, + 24 the struct stat,
    + 32 / + 40 the two length cells, + 48 d[], + 56 the plan, + 64 [x64], + 72 P, + 80 N) and the saves *)
Definition ftop (m : mem) : Prop :=
  rw_cells psegs m S1 (lfa_top_end (bv_unsigned sp0 - 192 - S1) jA (wz (FR + 688)) (wz (FR + 512)) (wz (FR + 528))
                         (wz (FR + 416)) (wz (FR + 480)) (wz (FR + 1120)) (wz (FR + 1072)) x64 (wz P) (wz N) jg fsv).

Lemma ftop_size : Z.of_nat (cells_size (lfa_top_end (bv_unsigned sp0 - 192 - S1) jA (wz (FR + 688)) (wz (FR + 512))
                         (wz (FR + 528)) (wz (FR + 416)) (wz (FR + 480)) (wz (FR + 1120)) (wz (FR + 1072)) x64 (wz P)
                         (wz N) jg fsv))
  = bv_unsigned sp0 - S1.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN.
  pose proof fgeo as (SPR & SB & _). unfold lfa_top_end, fsv, m3a_saves. cbn [cells_size csize]. lia.
Qed.

(** the words the file walk reads at S1 + 8 .. S1 + 56 *)
Lemma ftop_rd : forall m, ftop m ->
  ro_cells psegs m (S1 + 8) [C8 (wz (FR + 688))] /\ ro_cells psegs m (S1 + 16) [C8 (wz (FR + 512))]
  /\ ro_cells psegs m (S1 + 24) [C8 (wz (FR + 528))] /\ ro_cells psegs m (S1 + 48) [C8 (wz (FR + 1120))]
  /\ ro_cells psegs m (S1 + 56) [C8 (wz (FR + 1072))].
Proof using EA sp0 S1 FR P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 HLEN.
  intros m H. unfold ftop, lfa_top_end in H.
  change (CB 8 jA :: C8 (wz (FR + 688)) :: C8 (wz (FR + 512)) :: C8 (wz (FR + 528)) :: C8 (wz (FR + 416))
            :: C8 (wz (FR + 480)) :: C8 (wz (FR + 1120)) :: C8 (wz (FR + 1072)) :: C8 x64 :: C8 (wz P) :: C8 (wz N)
            :: CB (Z.to_nat (bv_unsigned sp0 - 192 - S1)) jg :: fsv)
    with ([CB 8 jA] ++ [C8 (wz (FR + 688))] ++ [C8 (wz (FR + 512))] ++ [C8 (wz (FR + 528))]
            ++ [C8 (wz (FR + 416)); C8 (wz (FR + 480))] ++ [C8 (wz (FR + 1120))] ++ [C8 (wz (FR + 1072))]
            ++ (C8 x64 :: C8 (wz P) :: C8 (wz N) :: CB (Z.to_nat (bv_unsigned sp0 - 192 - S1)) jg :: fsv)) in H.
  apply rwc_app in H. destruct H as [_ H]. apply rwc_app in H. destruct H as [H8 H].
  apply rwc_app in H. destruct H as [H16 H]. apply rwc_app in H. destruct H as [H24 H].
  apply rwc_app in H. destruct H as [_ H]. apply rwc_app in H. destruct H as [H48 H].
  apply rwc_app in H. destruct H as [H56 _].
  cbn [cells_size csize] in H8, H16, H24, H48, H56.
  split; [eapply roc_eq; [exact (proj1 H8)| lia]|]. split; [eapply roc_eq; [exact (proj1 H16)| lia]|].
  split; [eapply roc_eq; [exact (proj1 H24)| lia]|]. split; [eapply roc_eq; [exact (proj1 H48)| lia]|].
  eapply roc_eq; [exact (proj1 H56)| lia].
Qed.

(** the plan's cells across an agreement that misses them (RtM2WholeA's ws_plan_ao over fkept), v6 plan place *)
Lemma ws_plan_ao' : forall W (m m' : mem), agree_outK W fkept m m' -> disjoint_from W (FR + 1072) 432 ->
  plan_cellsA m (FR + 1072) pl -> plan_cellsA m' (FR + 1072) pl.
Proof using EA EA_OK lo S1 FR FK P N pl rest HLOS HN HPN HLEN.
  intros W m m' AO D (P1 & P2 & P3 & P4 & P5).
  assert (K : forall x, FR + 1072 <= x < FR + 1072 + 432 -> fkept x) by (intros x Hx; unfold fkept; lia).
  split; [|split; [|split; [|split]]].
  - eapply ao_carryK; [exact AO| exact P1| |];
      unfold U_rt_settings_decode.settings_cells; cbn [cells_size csize].
    + intros x Hx. apply K. lia.
    + eapply ws_dj_sub; [exact D| lia| lia| lia].
  - eapply ao_carryK; [exact AO| exact P2| |]; cbn [cells_size csize].
    + intros x Hx. apply K. lia.
    + eapply ws_dj_sub; [exact D| lia| lia| lia].
  - eapply ao_carryK; [exact AO| exact P3| |]; cbn [cells_size csize].
    + intros x Hx. apply K. lia.
    + eapply ws_dj_sub; [exact D| lia| lia| lia].
  - intros k Hk. eapply ao_carryK; [exact AO| exact (P4 k Hk)| |];
      unfold U_rt_plan_chain.step_cells; cbn [cells_size csize].
    + intros x Hx. apply K. lia.
    + eapply ws_dj_sub; [exact D| lia| lia| lia].
  - intros k Hk. eapply ao_carryK; [exact AO| exact (P5 k Hk)| |];
      unfold U_rt_plan_chain.step_cells; cbn [cells_size csize].
    + intros x Hx. apply K. lia.
    + eapply ws_dj_sub; [exact D| lia| lia| lia].
Qed.


Lemma febind : forall {A B} (m : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs m s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (e_bind e m f) s Q ms.
Proof.
  intros A B m f s Q ms H. destruct MON as (EB & _). rewrite (EB _ _ m f).
  eapply implM_bind; [exact H| intros a s' ms' H'; exact H'].
Qed.

Lemma feret : forall {A} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (e_ret e a) s Q ms.
Proof. intros A a s Q ms H. destruct MON as (_ & ER & _). rewrite ER. apply implM_ret. exact H. Qed.

Lemma feabort : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM psegs (e_abort e) s Q ms.
Proof. intros A s Q ms. destruct MON as (_ & _ & _ & EAB). rewrite EAB. apply implM_unr. Qed.

Lemma feunr : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM psegs (e_unr e) s Q ms.
Proof. intros A s Q ms. destruct MON as (_ & _ & EU & _). rewrite EU. apply implM_unr. Qed.
Hypothesis HZ0 : zfree m00 lo (bv_unsigned sp0).

(** a call refining [mret tt] (the two releases) is a step of the machine at the same model state *)
Lemma fret_evt : forall (Q : unit -> St -> machine_state -> Prop) s ms, implM psegs (mret tt) s Q ms -> evt psegs (Q tt s) ms.
Proof. intros Q s ms H. exact H. Qed.

Lemma fsp0_utop : forall m, stk psegs m lo (bv_unsigned sp0) -> mem_inv psegs m -> bv_unsigned sp0 <= UTOP.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN.
  intros m (_ & _ & H) MI. pose proof fgeo as (SPR & _).
  destruct (H (bv_unsigned sp0 - 1) ltac:(lia)) as [HW _].
  pose proof (wview_below psegs m (wa (bv_unsigned sp0 - 1)) MI HW) as HB.
  rewrite wa_unsigned in HB by lia. lia.
Qed.

(** the free stack's shadow below sp0 at the return: below the callees' sp from fhb; the real frame from the shadow
    clear; the save frame [S1, sp0) from M3's entry zfree by LA1b at sp0 over the harness's frame (d5; on the fake
    arm (c) keeps the stack's shadow off the fake frame) *)
(* r12: stated over fhb's pieces it reads (env, the frame, the zero shadow, the arm), not fhb: after
   __asan_stack_free the slot is released, so fhb's held conjunct no longer holds *)
Lemma fzfree_end : forall s m, env c s m [] sp0 tp lo ->
  frame c s00 s m00 m sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsA ffcells c FK FR) -> zfree m lo fsp -> f_arm s ->
  (FK = 0 -> rw_cells psegs m (shad FR) [CB 196 (repeat z8 196)]) ->
  zfree m lo (bv_unsigned sp0).
Proof using St ptr Cl addr env frame client ffr ffcells LF9 LAWS LSFREE EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HE0 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN HZ0.
  intros s m E FRA ZF ARM CLR a Ha1 Ha2 Ha3.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & _).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  destruct (Z_le_gt_dec (a + 8) fsp) as [IN|OUT]; [exact (ZF a Ha1 IN Ha3)|].
  assert (AM : fsp <= a) by (Z.div_mod_to_equations; lia).
  destruct (Z_lt_le_dec a S1) as [AF|AS].
  - (* the real frame: its shadow cleared *)
    destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & _)]; [| lia].
    specialize (CLR K0).
    set (k := Z.to_nat ((a - FR) / 8)).
    assert (EAk : a = FR + 8 * Z.of_nat k) by (unfold k; Z.div_mod_to_equations; lia).
    assert (KB : (k < 196)%nat) by (unfold k; Z.div_mod_to_equations; lia).
    pose proof (rwc_cut m (shad FR) 196 (repeat z8 196) k 1 CLR ltac:(lia)) as C1.
    rewrite (frep1 z8 196 k KB) in C1.
    rewrite EAk. apply ws_zsh1. rewrite pca_shad_add8. exact C1.
  - (* the save frame: LA1b at sp0 *)
    pose proof (L_stk _ _ _ _ _ _ _ E) as STK. pose proof (L_mi _ _ _ _ _ _ _ E) as MI.
    pose proof (fsp0_utop m STK MI) as UT.
    eapply LSFREE; [exact HE0| exact FRA| exact Ha1| exact Ha2| exact Ha3| | exact (HZ0 a Ha1 Ha2 Ha3)].
    assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196)) by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
    assert (H1 : shad FR + 196 <= shad a).
    { pose proof (wa_sh_out FR a F8 ltac:(lia)) as H. pose proof (pca_shad_mono FR a ltac:(lia)). lia. }
    assert (H2 : shad a < FR \/ FR + 1568 <= shad a).
    { destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & D1 & D2 & D3)].
      - left. pose proof (HSHL a ltac:(lia)). destruct ARMG as [(_ & _ & LF)|(K1 & _)]; lia.
      - pose proof (pca_shad_mono 0 a ltac:(lia)) as M0. pose proof (pca_shad_lt a UTOP ltac:(lia)) as MU. lia. }
    apply outside_app_fs.
    + rewrite SOF. cbn [outside]. split; [lia| split; [lia| exact I]].
    + (* r12: the fake arm's cells: no shadow byte of user space (LF9) *)
      unfold fcellsA. destruct (Z.eqb_spec FK 0) as [K0|K0]; [exact I|].
      destruct ARM as [(K1 & _)|(EFK & FR0 & FFR & _)]; [exfalso; lia|].
      eapply (ffcells_out env client ffr ffcells LF9); [exact E| exact FFR|].
      right. right. right. right. exists a. split; [lia| reflexivity].
Qed.

(** r12: __asan_stack_free's step on the fake arm (RtM2MemA's mrel): its footprint is the frame's 196 shadow bytes
    and the slot's runtime cells; after it the slot is released, so the walk keeps fhb's other pieces *)
Lemma frel_step : forall O O' s s' m m',
  fhb O s m -> frame c s s' m m' (wz fsp) ([(shad FR, shad FR + 196)] ++ ffcells c FR) ->
  env c s' m' O' (wz fsp) tp lo -> FK <> 0 ->
  env c s' m' O' sp0 tp lo
  /\ frame c s00 s' m00 m' sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsA ffcells c FK FR)
  /\ zfree m' lo fsp /\ agree_outK ([(shad FR, shad FR + 196)] ++ ffcells c FR) fkept m m'.
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LF9 LAWS CLAWS L_cmono L_cown LFC LSF LSFREE EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HE0 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros O O' s s' m m' HB F E' K0.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof CLAWS as (L_cfr & L_ckeep & L_cstk).
  pose proof (fesp O s m HB) as ES.
  pose proof (fcl_at O s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia)) as CW.
  assert (CI : client c s (wz fsp) P N) by (eapply L_cmono; [exact CL| rewrite USP; lia]).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196)) by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
  pose proof ARM as ARM'.
  destruct ARM' as [(K1 & _)|(EFK & FR0 & FFR & _)]; [exfalso; lia|].
  pose proof (fsp0_utop m (L_stk _ _ _ _ _ _ _ E) (L_mi _ _ _ _ _ _ _ E)) as UT.
  assert (OC : forall a, (lo <= a \/ (exists x, 0 <= x < UTOP /\ a = shad x)) -> outside (ffcells c FR) a).
  { intros a Ha. eapply (ffcells_out env client ffr ffcells LF9); [exact E| exact FFR|].
    destruct Ha as [H|H]; [right; right; left; exact H| right; right; right; right; exact H]. }
  assert (FCK : fcellsA ffcells c FK FR = ffcells c FR)
    by (unfold fcellsA; destruct (Z.eqb_spec FK 0); [lia| reflexivity]).
  assert (FX : frame c s s' m m' sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsA ffcells c FK FR)).
  { eapply L_fmono; [exact F| rewrite USP; lia|]. intros x Hx. rewrite FCK, SOF in Hx.
    destruct (outside_app_fs_inv _ _ _ Hx) as [Hx1 Hx2]. apply outside_app_fs; [| exact Hx2].
    cbn [outside] in Hx1 |- *. split; [exact (proj1 Hx1)| exact I]. }
  split; [|split; [|split]].
  - eapply ret_env; [exact LAWS| exact E'| exact HE0| rewrite USP; lia|].
    eapply stk_call; [exact LAWS| | exact F| rewrite USP].
    + rewrite USP. pose proof (L_stk _ _ _ _ _ _ _ E) as ST.
      exact (proj2 (stk_split psegs m lo fsp (bv_unsigned sp0) ST ltac:(lia))).
    + intros a Ha HO. exfalso. apply HO. apply outside_app_fs; [cbn [outside]; split; [lia| exact I]|].
      apply OC. left. lia.
  - eapply L_ftr; [exact FRA| exact FX].
  - intros a Ha1 Ha2 Ha3.
    eapply LSFREE; [exact ES| exact F| exact Ha1| rewrite USP; exact Ha2| exact Ha3| | exact (ZF a Ha1 Ha2 Ha3)].
    apply outside_app_fs.
    + cbn [outside]. split; [| exact I]. pose proof (wa_sh_out FR a F8 ltac:(lia)). lia.
    + apply OC. right. exists a. split; [lia| reflexivity].
  - intros x HK HO. unfold fkept in HK.
    assert (XE : wa (bv_unsigned x) = x) by (unfold wa; apply Z_to_bv_bv_unsigned).
    destruct HK as [H|[H|[H|[H|H]]]].
    + eapply L_above; [exact F| rewrite USP; exact H| exact HO].
    + eapply L_ckeep; [exact F| exact CW| lia| exact HO].
    + set (y := FR + 8 * (bv_unsigned x - shad FR)).
      assert (SY : shad y = bv_unsigned x) by (unfold y; rewrite pca_shad_add8; lia).
      pose proof (LSF c s s' m m' (wz fsp) _ FR 1560 y F CW ltac:(unfold y; lia) ltac:(rewrite SY; exact HO)) as R.
      rewrite SY, XE in R. exact R.
    + destruct H as [K2 Hx]. exfalso. lia.
    + eapply L_ckeep; [exact F| exact CI| lia| exact HO].
Qed.

(** v6: the save area as lffa_ext_fx1 / fx2 read it: 88 bytes from sp0 - 192, then the 13 saves *)
Lemma fw14_cells : forall m, ftop m ->
  exists jk : list byte, rw_cells psegs m (bv_unsigned sp0 - 192) ([CB 88 jk] ++ fsv).
Proof using EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN.
  intros m TOP. unfold ftop, lfa_top_end in TOP.
  pose proof fgeo as (SPR & SB & _).
  set (pad := bv_unsigned sp0 - 192 - S1) in *.
  change (CB 8 jA :: C8 (wz (FR + 688)) :: C8 (wz (FR + 512)) :: C8 (wz (FR + 528)) :: C8 (wz (FR + 416))
            :: C8 (wz (FR + 480)) :: C8 (wz (FR + 1120)) :: C8 (wz (FR + 1072)) :: C8 x64 :: C8 (wz P) :: C8 (wz N)
            :: CB (Z.to_nat pad) jg :: fsv)
    with ([CB 8 jA; C8 (wz (FR + 688)); C8 (wz (FR + 512)); C8 (wz (FR + 528)); C8 (wz (FR + 416));
           C8 (wz (FR + 480)); C8 (wz (FR + 1120)); C8 (wz (FR + 1072)); C8 x64; C8 (wz P); C8 (wz N);
           CB (Z.to_nat pad) jg] ++ fsv) in TOP.
  apply rwc_app in TOP. destruct TOP as [PRE SV].
  destruct (rw_cells_forget psegs m S1 _ PRE) as [junk J].
  cbn [cells_size csize] in J, SV.
  pose proof (rwc_cut m S1 _ junk (Z.to_nat pad) 88 J ltac:(lia)) as J88.
  exists (firstn 88 (skipn (Z.to_nat pad) junk)).
  assert (EP : Z.of_nat (Z.to_nat pad) = pad) by (unfold pad; lia).
  apply (rwc_join m (bv_unsigned sp0 - 192) (bv_unsigned sp0 - 192 + 88)).
  - eapply rwc_eq; [exact J88| unfold pad in *; lia].
  - eapply rwc_eq; [exact SV| unfold pad in *; lia].
  - cbn [cells_size csize]. lia.
Qed.

(** v6: the release and the return, from the release call every exit segment ends at (UA_rt_entry_file's exits: a0 /
    a1 / pc by the arm, s3 = shad FR, s4 = FK, s11 = FR): __asan_set_shadow_00(shad FR, 196) then lffa_ext_fx2 on the
    real arm, __asan_stack_free_5(FR, 1568) then lffa_ext_fx1 on the fake arm *)
Lemma frel : forall (s : St) (m1 : mem) (t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32),
  fhb [] s m1 -> ftop m1 -> frm0 fc -> (FK = 0 -> exists j, rw_cells psegs m1 (shad FR) [CB 196 j]) ->
  evt psegs (mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s)
    (MS (mkR (wz (if FK =? 0 then lffa_ret_rel2 else lffa_ret_rel1)) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1)
             (if FK =? 0 then wz (shad FR) else wz FK) (wz (if FK =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
             s2 (wz (shad FR)) (wz FK) s5 s6 s7 s8 s9 s10 (wz FR) t3 t4 t5 t6)
        Fr (wz (if FK =? 0 then lffa_real_free else lffa_fake_free)) fc None m1 (seg_rom psegs)).
Proof.
  intros s m1 t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc HB1 TOP1 FRM SH196.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof HB1 as (E1 & FRA1 & ZF1 & CL1 & AC1 & ARM & HLD1).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  destruct (Z.eqb_spec FK 0) as [K0|K0].
  - (* the real arm: __asan_set_shadow_00 zeroes the frame's 196 shadow bytes *)
    destruct (SH196 K0) as [j196 J196].
    replace (FK =? 0) with true by (symmetry; apply Z.eqb_eq; exact K0). cbv iota.
    rewrite <- fpc_shclr.
    eapply evt_cut.
    { eapply (fret_evt _ s).
      apply (SHCLR [] (shad FR) (wz lffa_ret_rel2) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (shad FR)) (wz 196)
               a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz FK) s5 s6 s7 s8 s9 s10 (wz FR) t3 t4 t5 t6 Fr fc m1 c s lo).
      - exact (fesp [] s m1 HB1).
      - split; [reflexivity|]. split; [reflexivity|]. unfold rta_ff_sh.
        split; [pose proof (pca_shad_mono 0 FR ltac:(lia)); unfold shad, SHB in *; lia|].
        split; [lia|]. split; [apply pca_shad_mono; lia|].
        assert (FEQ : fsp = FR) by (destruct ARMG as [(_ & ESP & _)|(K1 & _)]; [exact ESP| lia]).
        rewrite USP. split; [rewrite FEQ; reflexivity|]. split; [clear - G16; Z.div_mod_to_equations; lia|].
        split; [| exists j196; exact J196].
        eapply L_cown; [exact E1| rewrite USP; lia| unfold rta_ff_size; lia].
      - rewrite USP. lia.
      - rewrite USP. exact G16.
      - exact FRM. }
    intros ms2 POST.
    destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                      & m2 & -> & FRM2 & E2 & FR2 & KP2 & CLR).
    cbv beta in E2, CLR.
    destruct (fcall_sh [] [] s s m1 m2 [(shad FR, shad FR + rta_ff_sh)] HB1 FR2 E2) as [HB2 AO2].
    { constructor; [cbn [fst snd]; unfold rta_ff_sh; lia| constructor]. }
    assert (TOP2 : ftop m2).
    { unfold ftop in *. eapply ao_carryK; [exact AO2| exact TOP1| |]; rewrite ftop_size.
      - intros x Hx. unfold fkept. left. lia.
      - cbn [disjoint_from]. unfold rta_ff_sh. lia. }
    rewrite ret_pc_even by (unfold lffa_ret_rel2; first [lia| reflexivity]).
    destruct (fw14_cells m2 TOP2) as (jk & W14C).
    pose proof HB2 as (E3 & FRA3 & ZF3 & _ & _ & ARM3 & _).
    pose proof (L_stk _ _ _ _ _ _ _ E3) as STK3.
    pose proof lffa_ext_fx2_proof as FX2. unfold lffa_ext_fx2_stmt in FX2.
    specialize (FX2 (wz lffa_ret_rel2) (wz fsp) gp tp t0b t1b t2b (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b s2
                    (wz (shad FR)) (wz FK) s5 s6 s7 s8 s9 s10 (wz FR) t3b t4b t5b t6b
                    rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jk Fb fcb m2 lo (bv_unsigned sp0 - 192)).
    rewrite (Z.sub_add 192 (bv_unsigned sp0)), Z_to_bv_bv_unsigned in FX2.
    eapply evt_cut.
    { apply FX2.
      - exact (proj1 (stk_split psegs m2 lo (bv_unsigned sp0 - 192) (bv_unsigned sp0) STK3 ltac:(lia))).
      - lia.
      - lia.
      - exact W14C.
      - exact (L_mi _ _ _ _ _ _ _ E3). }
    intros ms3 (-> & _).
    apply evt_done. unfold mm_postA.
    exists t0b, t1b, t2b, a1b, a2b, a3b, a4b, a5b, a6b, a7b, t3b, t4b, t5b, t6b, Fb, fcb, m2, FR, (@nil (Z * Z)).
    split; [reflexivity|]. split; [exact FRM2|]. split; [exact E3|].
    split; [replace (fcellsA ffcells c FK FR) with (@nil (Z * Z)) in FRA3 by (unfold fcellsA; rewrite K0; reflexivity);
            exact FRA3|].
    split; [apply (fzfree_end s m2 E3 FRA3 ZF3 ARM3); intros _; unfold rta_ff_sh in CLR; exact CLR|].
    split; [exact (HREL K0 s m2)|].
    split; [right; destruct ARMG as [(_ & _ & LF)|(K1 & _)]; [split; [lia| split; [lia| reflexivity]]| lia]| lia].
  - (* the fake arm: __asan_stack_free_5(FR, 1568) *)
    assert (EFK : FK = FR) by (destruct HFK as [(K1 & _)|(K1 & _)]; [lia| exact K1]).
    assert (FFR : ffr c s FR) by (destruct ARM as [(K1 & _)|(_ & _ & FFR & _)]; [lia| exact FFR]).
    assert (HLD1' : ffheld c s m1 FR) by (destruct HLD1 as [K1|H1]; [exfalso; lia| exact H1]).
    replace (FK =? 0) with false by (symmetry; apply Z.eqb_neq; exact K0). cbv iota.
    rewrite <- fpc_fsfree.
    rewrite EFK.
    eapply evt_cut.
    { eapply (fret_evt _ s).
      apply (FSFREE c [] FR (wz lffa_ret_rel1) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz FR) (wz 1568)
               a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz FR) s5 s6 s7 s8 s9 s10 (wz FR) t3 t4 t5 t6 Fr fc m1 c s lo).
      - exact (fesp [] s m1 HB1).
      - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact FFR| exact HLD1'].
      - rewrite USP. lia.
      - rewrite USP. exact G16.
      - exact FRM. }
    intros ms2 POST.
    destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                      & m2 & -> & FRM2 & E2 & FR2 & KP2 & REL).
    cbv beta in E2.
    destruct (frel_step [] [] s s m1 m2 HB1 FR2 E2 K0) as (E3 & FRA3 & ZF3 & AO2).
    assert (TOP2 : ftop m2).
    { unfold ftop in *. eapply ao_carryK; [exact AO2| exact TOP1| |]; rewrite ftop_size.
      - intros x Hx. unfold fkept. left. lia.
      - apply ws_dj_app; [cbn [disjoint_from]; lia|].
        eapply (ffcells_dj env client ffr ffcells LF9); [exact E1| exact FFR| lia]. }
    rewrite ret_pc_even by (unfold lffa_ret_rel1; first [lia| reflexivity]).
    destruct (fw14_cells m2 TOP2) as (jk & W14C).
    pose proof (L_stk _ _ _ _ _ _ _ E3) as STK3.
    pose proof lffa_ext_fx1_proof as FX1. unfold lffa_ext_fx1_stmt in FX1.
    specialize (FX1 (wz lffa_ret_rel1) (wz fsp) gp tp t0b t1b t2b (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b s2
                    (wz (shad FR)) (wz FR) s5 s6 s7 s8 s9 s10 (wz FR) t3b t4b t5b t6b
                    rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jk Fb fcb m2 lo (bv_unsigned sp0 - 192)).
    rewrite (Z.sub_add 192 (bv_unsigned sp0)), Z_to_bv_bv_unsigned in FX1.
    eapply evt_cut.
    { apply FX1.
      - exact (proj1 (stk_split psegs m2 lo (bv_unsigned sp0 - 192) (bv_unsigned sp0) STK3 ltac:(lia))).
      - lia.
      - lia.
      - exact W14C.
      - exact (L_mi _ _ _ _ _ _ _ E3). }
    intros ms3 (-> & _).
    apply evt_done. unfold mm_postA.
    exists t0b, t1b, t2b, a1b, a2b, a3b, a4b, a5b, a6b, a7b, t3b, t4b, t5b, t6b, Fb, fcb, m2, FR, (ffcells c FR).
    assert (FCK : fcellsA ffcells c FK FR = ffcells c FR)
      by (unfold fcellsA; destruct (Z.eqb_spec FK 0); [lia| reflexivity]).
    split; [reflexivity|]. split; [exact FRM2|]. split; [exact E3|].
    split; [rewrite FCK in FRA3; exact FRA3|].
    split; [apply (fzfree_end s m2 E3 FRA3 ZF3 ARM); intros K1; lia|].
    split; [exact REL|].
    split; [left; split; [exact FFR| reflexivity]| lia].
Qed.


(** ** 2. The file mode's cells between the harness's calls (v6) *)

(** a writable block stays a writable block across a write-monotone step *)
Lemma fblk_wmono : forall (m m' : mem) A (n : nat) (j : list byte), rw_cells psegs m A [CB n j] -> wmono psegs m m' ->
  exists j', rw_cells psegs m' A [CB n j'].
Proof using EA N rest HLEN.
  intros m m' A n j H WM.
  pose proof (pca_stk_of m A [CB n j] (A + Z.of_nat n) H ltac:(cbn [cells_size csize]; lia)) as ST.
  pose proof (pca_stk_wmono m m' A (A + Z.of_nat n) ST WM) as ST'.
  pose proof (rw_cells_bound _ _ _ _ H) as HB. cbn [cells_size csize] in HB.
  destruct (stk_carve psegs m' A (A + Z.of_nat n) n ST' ltac:(lia)) as [_ [j' J']].
  exists j'. eapply rwc_eq; [exact J'| lia].
Qed.

(** the cells no call touches outside its footprint: the locals and saves at S1, the frame's first word, the plan,
    the frame's shadow (its first 195 bytes; all 196 on the real arm), the plan's 54 zero shadow bytes, the run's 40
    shadow bytes [jr], the data *)
Definition fcells (m : mem) (jr : list byte) : Prop :=
  ftop m /\ (exists x0 : word, rw_cells psegs m FR [C8 x0]) /\ plan_cellsA m (FR + 1072) pl
  /\ (exists j : list byte, rw_cells psegs m (shad FR) [CB 195 j])
  /\ (FK = 0 -> exists j : list byte, rw_cells psegs m (shad FR) [CB 196 j])
  /\ rw_cells psegs m (shad FR + 134) [CB 54 (repeat z8 54)]
  /\ rw_cells psegs m (shad FR + 86) [CB 40 jr]
  /\ ro_cells psegs m P (map C1 rest).

Lemma fshad_add : forall k, shad (FR + 8 * k) = shad FR + k.
Proof. intros k. apply pca_shad_add8. Qed.

Lemma fsh_zplan : forall m jr, fcells m jr -> zshR psegs m (FR + 1072) 54.
Proof.
  intros m jr (_ & _ & _ & _ & _ & H54 & _). unfold zshR.
  replace (shad (FR + 1072)) with (shad FR + 134) by (replace (FR + 1072) with (FR + 8 * 134) by lia; rewrite fshad_add; lia).
  destruct H54 as [[_ Hb] _]. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. exact Hb.
Qed.

Lemma fsh_zrun : forall m, fcells m (repeat z8 40) -> zshR psegs m (FR + 688) 40.
Proof.
  intros m (_ & _ & _ & _ & _ & _ & H40 & _). unfold zshR.
  replace (shad (FR + 688)) with (shad FR + 86) by (replace (FR + 688) with (FR + 8 * 86) by lia; rewrite fshad_add; lia).
  destruct H40 as [[_ Hb] _]. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. exact Hb.
Qed.

Lemma frsha : forall m, fcells m (repeat z8 40) -> rsha m (FR + 688) (FR + 1072).
Proof using EA EA_OK sp0 lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN.
  intros m MC.
  pose proof fgeo as (_ & _ & _ & F32 & _).
  pose proof (fsh_zrun m MC) as Z1. pose proof (fsh_zplan m _ MC) as Z2.
  split; (split; [Z.div_mod_to_equations; lia| assumption]).
Qed.

(** a piece of the frame's first 195 shadow bytes *)
Lemma fsh_piece : forall m jr k n, fcells m jr -> (k + n <= 195)%nat ->
  exists j, rw_cells psegs m (shad FR + Z.of_nat k) [CB n j].
Proof.
  intros m jr k n (_ & _ & _ & (j & J) & _) H.
  exists (firstn n (skipn k j)). exact (rwc_cut m (shad FR) 195 j k n J H).
Qed.

(** a footprint in the frame's bytes [FR + 8, FR + 1072) misses every carried cell *)
Lemma fcells_ao : forall W (m m' : mem) jr, agree_outK W fkept m m' -> fcells m jr ->
  Forall (fun iv => FR + 8 <= fst iv /\ snd iv <= FR + 1072) W -> fcells m' jr.
Proof using EA EA_OK sp0 lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros W m m' jr AO (TOP & (x0 & HD) & PLC & (j195 & SA) & SB & SC & SD & DAT) HW.
  pose proof fgeo as (SPR & SBd & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  assert (DJ : forall A n, (A + n <= FR + 8 \/ FR + 1072 <= A) -> disjoint_from W A n).
  { intros A n H. apply (ws_dj W (FR + 8) (FR + 1072)); [exact HW| lia]. }
  assert (SHA : shad FR + 196 <= FR \/ FR + 1568 <= shad FR)
    by (destruct ARMG as [(_ & _ & LF)|(_ & _ & LF & _ & H)]; [left; lia| exact H]).
  split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
  - unfold ftop in *. eapply ao_carryK; [exact AO| exact TOP| |]; rewrite ftop_size.
    + intros x Hx. unfold fkept. left. lia.
    + apply DJ. lia.
  - exists x0. eapply ao_carryK; [exact AO| exact HD| |]; cbn [cells_size csize].
    + intros x Hx. unfold fkept. right; left. lia.
    + apply DJ. lia.
  - eapply ws_plan_ao'; [exact AO| | exact PLC]. apply DJ. lia.
  - exists j195. eapply ao_carryK; [exact AO| exact SA| |]; cbn [cells_size csize].
    + intros x Hx. unfold fkept. right; right; left. lia.
    + apply DJ. lia.
  - intros K0. destruct (SB K0) as [j196 J196]. exists j196.
    eapply ao_carryK; [exact AO| exact J196| |]; cbn [cells_size csize].
    + intros x Hx. unfold fkept.
      destruct (Z_lt_le_dec x (shad FR + 195)) as [L|L]; [right; right; left; lia|].
      right; right; right; left. split; [exact K0| lia].
    + apply DJ. lia.
  - eapply ao_carryK; [exact AO| exact SC| |]; cbn [cells_size csize].
    + intros x Hx. unfold fkept. right; right; left. lia.
    + apply DJ. lia.
  - eapply ao_carryK; [exact AO| exact SD| |]; cbn [cells_size csize].
    + intros x Hx. unfold fkept. right; right; left. lia.
    + apply DJ. lia.
  - eapply ws_ao_ro; [exact AO| exact DAT| |]; rewrite lfa_c1_size; replace (Z.of_nat (length rest)) with N by lia.
    + intros x Hx. unfold fkept. right; right; right; right. lia.
    + apply DJ. lia.
Qed.

(** a call whose footprint lies in the run [FR + 688, FR + 1008) (run_init, deflate_step, run_end) keeps fhb and the
    cells, given the run's 320 bytes writable after it *)
Lemma frun_call : forall O O' s s' m m' X (j : list byte) jr,
  fhb O s m -> fcells m jr -> frame c s s' m m' (wz fsp) X -> env c s' m' O' (wz fsp) tp lo ->
  Forall (fun iv => FR + 688 <= fst iv /\ snd iv <= FR + 1008) X ->
  rw_cells psegs m' (FR + 688) [CB 320 j] ->
  fhb O' s' m' /\ fcells m' jr /\ agree_outK X fkept m m'.
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN.
  intros O O' s s' m m' X j jr HB MC F E' HX J.
  assert (HX1 : Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1560) X).
  { eapply Forall_impl; [| exact HX]. intros [l h]; cbn [fst snd]; lia. }
  assert (HX2 : Forall (fun iv => FR + 8 <= fst iv /\ snd iv <= FR + 1072) X).
  { eapply Forall_impl; [| exact HX]. intros [l h]; cbn [fst snd]; lia. }
  destruct (fcall_fr O O' s s' m m' X HB F E' HX1) as [HB' AO].
  - intros a Ha HO. apply (ws_rwc_rw m' (FR + 688) [CB 320 j] J). cbn [cells_size csize].
    destruct (Z_lt_le_dec a (FR + 688)) as [L|L];
      [exfalso; apply HO; apply (ws_out_iv X (FR + 688) (FR + 1008)); [exact HX| lia]|].
    destruct (Z_lt_le_dec a (FR + 1008)) as [L'|L']; [lia|].
    exfalso; apply HO; apply (ws_out_iv X (FR + 688) (FR + 1008)); [exact HX| lia].
  - split; [exact HB'|]. split; [exact (fcells_ao X m m' jr AO MC HX2)| exact AO].
Qed.

(** a call with an empty footprint (memchr, bcmp, open, read, close, malloc, free, errno, stream_done) keeps fhb and
    the cells *)
Lemma fleaf_call : forall O O' s s' m m' jr,
  fhb O s m -> fcells m jr -> frame c s s' m m' (wz fsp) [] -> env c s' m' O' (wz fsp) tp lo ->
  fhb O' s' m' /\ fcells m' jr /\ agree_outK [] fkept m m'.
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN.
  intros O O' s s' m m' jr HB MC F E'.
  destruct (fcall_fr O O' s s' m m' [] HB F E') as [HB' AO].
  - constructor.
  - intros a Ha HO. exfalso. apply HO. exact I.
  - split; [exact HB'|]. split; [exact (fcells_ao [] m m' jr AO MC (Forall_nil _))| exact AO].
Qed.

(** an exit segment's writes (shadow bytes of the frame, its header word) and the release and return after it *)
Lemma fexit_w : forall (s : St) (m m' : mem) jr (Wsh : list (Z * Z))
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32),
  fhb [] s m -> fcells m jr -> frm0 fc ->
  munch (Wsh ++ [(FR, FR + 8)]) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => shad FR <= fst iv /\ snd iv <= shad FR + 195) Wsh ->
  evt psegs (mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s)
    (MS (mkR (wz (if FK =? 0 then lffa_ret_rel2 else lffa_ret_rel1)) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1)
             (if FK =? 0 then wz (shad FR) else wz FK) (wz (if FK =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
             s2 (wz (shad FR)) (wz FK) s5 s6 s7 s8 s9 s10 (wz FR) t3 t4 t5 t6)
        Fr (wz (if FK =? 0 then lffa_real_free else lffa_fake_free)) fc None m' (seg_rom psegs)).
Proof.
  intros s m m' jr Wsh t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 Fr fc HB MC FRM MU WM MI' HS.
  pose proof fgeo as (SPR & SBd & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  destruct (fwrite [] s m m' Wsh [(FR, FR + 8)] HB MU WM MI' HS) as [HB' AO].
  { constructor; [cbn [fst snd]; lia| constructor]. }
  pose proof MC as (TOP & _ & _ & _ & SB & _).
  apply frel; [exact HB'| | exact FRM|].
  - unfold ftop in *. eapply ao_carryK; [exact AO| exact TOP| |]; rewrite ftop_size.
    + intros x Hx. unfold fkept. left. lia.
    + apply ws_dj_app.
      * apply (ws_dj Wsh (shad FR) (shad FR + 195)); [exact HS|].
        assert (SHA : shad FR + 196 <= lo) by exact HSHF. lia.
      * cbn [disjoint_from]. split; [lia| exact I].
  - intros K0. destruct (SB K0) as [j J]. exact (fblk_wmono m m' (shad FR) 196 j J WM).
Qed.


(** the walk's frame premise at the callees' state *)
Lemma fgeom : lffa_geom (bv_unsigned (wz S1)) FR.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  assert (SHA : shad FR + 196 <= FR \/ FR + 1568 <= shad FR)
    by (destruct ARMG as [(_ & _ & LF)|(_ & _ & LF & _ & H)]; [left; lia| exact H]).
  unfold lffa_geom. rewrite US1.
  split; [lia|]. split; [exact F32|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [left; lia|]. split; [left; lia| exact SHA].
Qed.

Lemma fFKu : bv_unsigned (wz FK) = FK.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  apply unsigned_lit. destruct ARMG as [(K0 & _)|(K1 & _ & _ & _ & _)]; [lia|].
  destruct HFK as [(K0 & _)|(EFK & FR0 & FL & _)]; [lia| lia].
Qed.

(** ** 3. The cleanup, from run_end's call ([fin]): run_end, free(BUF), free(EBUF), close(FD0), close(FD1) (F22 ..
    F25), then the exit F25r (the struct stat's, the run's and the plan's shadow poisoned), the release, the return *)
Lemma mf_end : forall (fd1 fd2 : Z) (rb eb : ptr) (r : mrun z) (fin : bool)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
    (s : St) (m : mem),
  fhb ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) s m -> fcells m (repeat z8 40) ->
  rcore r s m (FR + 688) (FR + 1072) -> (exists j : list byte, rw_cells psegs m (FR + 688) [CB 320 j]) ->
  rw_cells psegs m (FR + 688 + 296) [C8 (wz (addr eb))] -> 0 < addr eb < 2 ^ 63 ->
  3 <= fd1 < 2 ^ 31 -> 3 <= fd2 < 2 ^ 31 -> frm0 fc ->
  implM psegs (e_bind e (mrun_end e z r fin) (fun _ => e_bind e (e_free e rb) (fun _ =>
               e_bind e (e_free e eb) (fun _ => e_bind e (e_close e fd1) (fun _ => e_close e fd2))))) s
    (fun _ s' ms' =>
       evt psegs (mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    (MS (mkR (wz lffa_ret_re) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 688)) (wz (Z.b2z fin)) a2 a3 a4 a5 a6 a7
             (wz (FR + 688)) (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) s8 (wz (addr rb)) s10 (wz FR)
             t3 t4 t5 t6)
        Fr (wz lffa_run_end) fc None m (seg_rom psegs)).
Proof.
  intros fd1 fd2 rb eb r fin t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s10 t3 t4 t5 t6 Fr fc s m
    HB MC RC [j0 J0] EBC EBR HF1 HF2 FRM.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  pose proof fgeom as GM.
  (* run_end(&r, fin): the client footprint is the run's first RT_ES bytes *)
  rewrite <- fpc_runend.
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (RUNEND [(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] r (FR + 688) (FR + 1072) fin).
    - exact (fesp _ s m HB).
    - split; [reflexivity|]. split; [reflexivity|]. split; [exact RC|]. unfold RT_RUN.
      split; [lia|]. split; [lia|]. split; [exists j0; exact J0|].
      split; [split; [exact (fcl_at _ s m HB (FR + 688) 320 ltac:(lia) ltac:(lia) ltac:(lia))| Z.div_mod_to_equations; lia]|].
      exact (proj1 (frsha m MC)).
    - rewrite USP. pose proof (HHS HRunEnd). lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & [j1 J1]).
  cbv beta in ENV1.
  destruct (frun_call _ _ s s1 m m1 [(FR + 688, FR + 688 + RT_ES)] j1 (repeat z8 40) HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  { constructor; [cbn [fst snd]; unfold RT_ES; lia| constructor]. }
  { exact J1. }
  assert (EBC1 : rw_cells psegs m1 (FR + 688 + 296) [C8 (wz (addr eb))]).
  { eapply ao_carryK; [exact AO1| exact EBC| |]; cbn [cells_size csize].
    - intros x Hx. unfold fkept. right; left. lia.
    - cbn [disjoint_from]. unfold RT_ES. lia. }
  rewrite ret_pc_even by (unfold lffa_ret_re; first [lia| reflexivity]).
  (* F22: on to free(BUF) *)
  pose proof lffa_f22_proof as F22. unfold lffa_f22_stmt in F22.
  eapply implM_evt.
  { apply (F22 (wz lffa_ret_re) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
             (wz (FR + 688)) (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) s8 s10 (wz FR) t3b t4b t5b t6b
             Fb fcb m1 (addr rb)). }
  intros ms2 ->.
  rewrite <- fpc_free.
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (FREE [(eb, RT_PIECE_MAX)] [] rb RT_PIECE_MAX).
    - exact (fesp _ s1 m1 HB1).
    - reflexivity.
    - rewrite USP. pose proof (HCS RCFree). lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [] s2' ms3 POST.
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & _).
  cbv beta in ENV2.
  destruct (fleaf_call _ [(eb, RT_PIECE_MAX)] s1 s2' m1 m2 (repeat z8 40) HB1 MC1 FRAME2 ENV2) as (HB2 & MC2 & AO2).
  assert (EBC2 : rw_cells psegs m2 (FR + 688 + 296) [C8 (wz (addr eb))]).
  { eapply ao_carryK; [exact AO2| exact EBC1| |]; cbn [cells_size csize].
    - intros x Hx. unfold fkept. right; left. lia.
    - exact I. }
  rewrite ret_pc_even by (unfold lffa_ret_fb; first [lia| reflexivity]).
  (* F23: on to free(EBUF) *)
  pose proof lffa_f23_proof as F23. unfold lffa_f23_stmt in F23.
  eapply implM_evt.
  { apply (F23 (wz lffa_ret_fb) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a0c a1c a2c a3c a4c a5c a6c a7c
             (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) s8 (wz (addr rb)) s10 (wz FR) t3c t4c t5c t6c
             Fc fcc m2 FR (addr eb)); [exact GM| eapply roc_eq; [exact (proj1 EBC2)| lia]| lia]. }
  intros ms4 ->.
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (FREE [] [] eb RT_PIECE_MAX).
    - exact (fesp _ s2' m2 HB2).
    - reflexivity.
    - rewrite USP. pose proof (HCS RCFree). lia.
    - rewrite USP. exact G16.
    - exact FRM2. }
  intros [] s3' ms5 POST.
  destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                    & m3 & -> & FRM3 & ENV3 & FRAME3 & KEEP3 & _).
  cbv beta in ENV3.
  destruct (fleaf_call _ [] s2' s3' m2 m3 (repeat z8 40) HB2 MC2 FRAME3 ENV3) as (HB3 & MC3 & AO3).
  rewrite ret_pc_even by (unfold lffa_ret_fe; first [lia| reflexivity]).
  (* F24: on to close(FD0) *)
  pose proof lffa_f24_proof as F24. unfold lffa_f24_stmt in F24.
  eapply implM_evt.
  { apply (F24 (wz lffa_ret_fe) (wz fsp) gp tp t0d t1d t2d sp0 (wz S1) a0d a1d a2d a3d a4d a5d a6d a7d
             (wz (FR + 688)) (wz (shad FR)) (wz FK) (wz SHB) (wz fd2) s8 (wz (addr rb)) s10 (wz FR) t3d t4d t5d t6d
             Fd fcd m3 fd1). }
  intros ms6 ->.
  rewrite <- fpc_close.
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (CLOSE [] fd1).
    - exact (fesp _ s3' m3 HB3).
    - split; [reflexivity| lia].
    - rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM3. }
  intros [] s4' ms7 POST.
  destruct POST as (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e & Fe & fce
                    & m4 & -> & FRM4 & ENV4 & FRAME4 & KEEP4 & _).
  cbv beta in ENV4.
  destruct (fleaf_call _ [] s3' s4' m3 m4 (repeat z8 40) HB3 MC3 FRAME4 ENV4) as (HB4 & MC4 & AO4).
  rewrite ret_pc_even by (unfold lffa_ret_c0; first [lia| reflexivity]).
  (* F25: on to close(FD1) *)
  pose proof lffa_f25_proof as F25. unfold lffa_f25_stmt in F25.
  eapply implM_evt.
  { apply (F25 (wz lffa_ret_c0) (wz fsp) gp tp t0e t1e t2e sp0 (wz S1) a0e a1e a2e a3e a4e a5e a6e a7e
             (wz (FR + 688)) (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) s8 (wz (addr rb)) s10 (wz FR) t3e t4e t5e t6e
             Fe fce m4 fd2). }
  intros ms8 ->.
  rewrite <- fpc_close.
  eapply implM_mono.
  { apply (CLOSE [] fd2).
    - exact (fesp _ s4' m4 HB4).
    - split; [reflexivity| lia].
    - rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM4. }
  intros [] s5' ms9 POST.
  destruct POST as (t0f & t1f & t2f & a0f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f & Ff & fcf
                    & m5 & -> & FRM5 & ENV5 & FRAME5 & KEEP5 & _).
  cbv beta in ENV5.
  destruct (fleaf_call _ [] s4' s5' m4 m5 (repeat z8 40) HB4 MC4 FRAME5 ENV5) as (HB5 & MC5 & AO5).
  rewrite ret_pc_even by (unfold lffa_ret_c1; first [lia| reflexivity]).
  (* F25r: the exit *)
  destruct (fsh_piece m5 _ 66 16 MC5 ltac:(lia)) as [jk3 J66].
  pose proof MC5 as (_ & (x0 & HD5) & _ & _ & _ & J134 & J86 & _).
  pose proof LAWS as (L_mi & _).
  pose proof HB5 as (E5 & _).
  pose proof lffa_ext_f25r_proof as F25R. unfold lffa_ext_f25r_stmt in F25R.
  eapply evt_cut.
  { apply (F25R (wz lffa_ret_c1) (wz fsp) gp tp t0f t1f t2f sp0 (wz S1) a0f a1f a2f a3f a4f a5f a6f a7f
             (wz (FR + 688)) (wz SHB) (wz fd1) (wz fd2) s8 (wz (addr rb)) s10 (wz FK) t3f t4f t5f t6f x0
             (repeat z8 54) jk3 (repeat z8 40) Ff fcf m5 FR);
      [exact GM| exact J66| exact J86| exact J134| exact HD5| exact (L_mi _ _ _ _ _ _ _ E5)]. }
  intros ms' (m' & -> & _ & _ & _ & _ & MU & WM & MI').
  rewrite fFKu.
  eapply (fexit_w s5' m5 m' (repeat z8 40)
            [(shad FR + 66, shad FR + 82); (shad FR + 86, shad FR + 126); (shad FR + 134, shad FR + 188)]);
    [exact HB5| exact MC5| exact FRM5| exact MU| exact WM| exact MI'|].
  repeat constructor; cbn [fst snd]; lia.
Qed.


(** ** 4. The tail: stream_done, ebuf used up, read(FD1, EBUF, N) at EOF (F20, F21), then the cleanup *)

(** the run's state between the harness's calls, the run at FR + 688 (the N-11-08 hfA on the v6 frame) *)
Definition hfA (fd1 fd2 : Z) (rb eb : ptr) (r : mrun z) (s : St) (m : mem) : Prop :=
  fhb ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) s m
  /\ fcells m (repeat z8 40)
  /\ rcore r s m (FR + 688) (FR + 1072)
  /\ (exists j : list byte, rw_cells psegs m (FR + 688) [CB 320 j])
  /\ es_relA addr (m_es z r) 0 m (FR + 688)
  /\ fcmpA z addr fd2 eb r s m (FR + 688)
  /\ m_iin z r = []
  /\ 0 < addr rb /\ addr rb + RT_PIECE_MAX < 2 ^ 63 /\ wr_at psegs m (addr rb) RT_PIECE_MAX
  /\ 3 <= fd1 < 2 ^ 31 /\ 3 <= fd2 < 2 ^ 31.

(** a frame cell in [FR, FR + 1560) across a call with an empty footprint *)
Lemma fcarry0 : forall (m m' : mem) A cs, agree_outK [] fkept m m' -> rw_cells psegs m A cs ->
  FR <= A -> A + Z.of_nat (cells_size cs) <= FR + 1560 -> rw_cells psegs m' A cs.
Proof using EA EA_OK lo S1 FR FK P N rest HLOS HN HPN HLEN.
  intros m m' A cs AO H H1 H2. eapply ao_carryK; [exact AO| exact H| | exact I].
  intros x Hx. unfold fkept. right; left. lia.
Qed.

Lemma mf_tail : forall (fd1 fd2 : Z) (rb eb : ptr) (r : mrun z) (total : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  hfA fd1 fd2 rb eb r s m -> 0 <= total < 2 ^ 64 -> frm0 fc ->
  implM psegs (e_bind e (mfile_tail e z r total) (fun y => let (finished, r2) := y in
                 e_bind e (mrun_end e z r2 finished) (fun _ => e_bind e (e_free e rb) (fun _ =>
                 e_bind e (e_free e eb) (fun _ => e_bind e (e_close e fd1) (fun _ => e_close e fd2)))))) s
    (fun _ s' ms' =>
       evt psegs (mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    (MS (mkR (wz lffa_ret_sd) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 688)) (wz total) a2 a3 a4 a5 a6 a7
             (wz (FR + 688)) (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) (wz total) (wz (addr rb)) s10 (wz FR)
             t3 t4 t5 t6)
        Fr (wz lffa_stream_done) fc None m (seg_rom psegs)).
Proof.
  intros fd1 fd2 rb eb r total t0 t1 t2 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 Fr fc s m HF TOT FRM.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeom as GM.
  destruct HF as (HB & MC & RC & [j0 J0] & ES & ((buf & EES) & EBP & EBH & EBW) & II & RBP & RBH & RBW & HF1 & HF2).
  (* stream_done(&r, total): reads the core *)
  rewrite <- fpc_sdone.
  apply (implM_ebind e MON). unfold mfile_tail. apply (implM_ebind e MON). eapply implM_mono.
  { apply (SDONE [(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] r (FR + 688) (FR + 1072) total).
    - exact (fesp _ s m HB).
    - split; [reflexivity|]. split; [reflexivity|]. split; [exact RC|]. unfold RT_RUN.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [exact (proj1 (frsha m MC))|].
      exact (fcl_at _ s m HB (FR + 688) 320 ltac:(lia) ltac:(lia) ltac:(lia)).
    - rewrite USP. pose proof (HHS HStreamDone). lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & RC1).
  cbv beta in ENV1, RC1.
  destruct (fleaf_call _ _ s s1 m m1 (repeat z8 40) HB MC FRAME1 ENV1) as (HB1 & MC1 & AO1).
  assert (EBW1 : wr_at psegs m1 (addr eb) RT_PIECE_MAX).
  { apply (wr_at_keeps_rA _ m m1 (addr eb) RT_PIECE_MAX (addr eb) (addr eb + RT_PIECE_MAX) KEEP1); [| lia| lia| exact EBW].
    cbn [fp_of map fst snd]. left. reflexivity. }
  assert (J1 : rw_cells psegs m1 (FR + 688) [CB 320 j0])
    by (apply (fcarry0 m m1 _ _ AO1 J0); cbn [cells_size csize]; lia).
  rewrite ret_pc_even by (unfold lffa_ret_sd; first [lia| reflexivity]).
  cbv beta. rewrite EES.
  destruct buf as [|b0 buf'].
  2:{ (* ebuf not used up: the model aborts (the C's abort()) *)
      cbn [is_nil negb]. apply feabort. }
  cbn [is_nil negb].
  (* ebuf used up: its cells, from es_relA *)
  rewrite EES in ES. cbn [es_relA] in ES. destruct ES as (H & EC1 & EC2 & _ & EHR & _).
  change (rlen (@nil Z)) with 0 in EC2, EHR. rewrite Z.sub_0_r in EC2.
  assert (EC2' : rw_cells psegs m1 (FR + 688 + 296) [C8 (wz (addr eb)); C8 (wz H); C8 (wz H)])
    by (apply (fcarry0 m m1 _ _ AO1 EC2); cbn [cells_size csize]; lia).
  (* F20: on to read(FD1, EBUF, N) *)
  pose proof lffa_f20_proof as F20. unfold lffa_f20_stmt in F20.
  eapply implM_evt.
  { apply (F20 (wz lffa_ret_sd) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
             (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz total) (wz (addr rb)) s10 (wz FR) t3b t4b t5b t6b
             Fb fcb m1 FR fd2 (addr eb) H);
      [exact GM| eapply roc_eq; [exact (proj1 EC2')| lia]| lia| unfold RT_PIECE_MAX in EHR; lia]. }
  intros ms2 ->.
  rewrite <- fpc_read.
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (READ [] ((rb, RT_PIECE_MAX) :: rown r) eb RT_PIECE_MAX fd2 RT_PIECE_MAX ltac:(unfold RT_PIECE_MAX; lia)).
    - exact (fesp _ s1 m1 HB1).
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [unfold RT_PIECE_MAX; reflexivity|].
      split; [split; [lia| unfold RT_PIECE_MAX; lia]|]. split; [lia|]. split; [lia|]. split; [exact EBW1|].
      eapply (acc_in_owned addr env _ _ _ _ _ _ _ eb RT_PIECE_MAX); [exact LSO| exact (fesp _ s1 m1 HB1)| | lia| lia].
      left. reflexivity.
    - cbv beta. rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros got s2' ms3 POST.
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (_ & RG)).
  cbv beta in ENV2.
  destruct (fleaf_call _ ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) s1 s2' m1 m2 (repeat z8 40) HB1 MC1 FRAME2
              ENV2) as (HB2 & MC2 & AO2).
  assert (RC2 : rcore r s2' m2 (FR + 688) (FR + 1072)).
  { eapply RCC; [exact RC1| exact FRAME2| | exact I|].
    - exact (fcl_at _ s1 m1 HB1 (FR + 688) RT_ES ltac:(lia) ltac:(unfold RT_ES; lia) ltac:(unfold RT_ES; lia)).
    - eapply keeps_incl; [exact KEEP2|]. cbn [app fp_of map]. apply incl_tl. apply incl_refl. }
  assert (J2 : rw_cells psegs m2 (FR + 688) [CB 320 j0])
    by (apply (fcarry0 m1 m2 _ _ AO2 J1); cbn [cells_size csize]; lia).
  assert (EBC2 : rw_cells psegs m2 (FR + 688 + 296) [C8 (wz (addr eb))]).
  { change [C8 (wz (addr eb)); C8 (wz H); C8 (wz H)] with ([C8 (wz (addr eb))] ++ [C8 (wz H); C8 (wz H)]) in EC2'.
    apply rwc_app in EC2'. destruct EC2' as [EBC1 _].
    apply (fcarry0 m1 m2 _ _ AO2 EBC1); cbn [cells_size csize]; lia. }
  rewrite ret_pc_even by (unfold lffa_ret_rd2; first [lia| reflexivity]).
  (* the EOF check: no byte left over (NR <= 0), else the model aborts; F21, on to run_end(&r, 1) *)
  lazymatch goal with
  | |- implM _ _ ?sx ?Q1 (MS (mkR ?ra' ?sp' ?gp' ?tp' ?t0' ?t1' ?t2' ?s0' ?s1' _ ?a1' ?a2' ?a3' ?a4' ?a5' ?a6' ?a7'
                                ?s2' ?s3' ?s4' ?s5' ?s6' ?s7' ?s8' ?s9' ?s10' ?s11' ?t3' ?t4' ?t5' ?t6')
                           ?F' ?pc' ?fc' ?o' ?m' ?rom') =>
      assert (GO : forall NR, - 2 ^ 63 <= NR <= 0 ->
                implM psegs (e_ret e (true, r)) sx Q1
                  (MS (mkR ra' sp' gp' tp' t0' t1' t2' s0' s1' (wz NR) a1' a2' a3' a4' a5' a6' a7'
                           s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6') F' pc' fc' o' m' rom'))
  end.
  { intros NR HNR.
    pose proof lffa_f21_proof as F21. unfold lffa_f21_stmt in F21.
    eapply implM_evt.
    { apply (F21 (wz lffa_ret_rd2) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
               (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) (wz total) (wz (addr rb)) s10 (wz FR) t3c t4c t5c t6c
               Fc fcc m2 FR NR); lia. }
    intros ms4 ->.
    apply feret. apply evt_done. cbv beta iota.
    apply (mf_end fd1 fd2 rb eb r true t0c t1c t2c a2c a3c a4c a5c a6c a7c (wz total) s10 t3c t4c t5c t6c
             Fc fcc s2' m2); [exact HB2| exact MC2| exact RC2| exists j0; exact J2| exact EBC2| lia| exact HF1| exact HF2|
                              exact FRM2]. }
  destruct got as [bs|].
  - destruct RG as (A0 & RL & _ & _). subst a0c.
    destruct (Z.ltb_spec 0 (rlen bs)) as [GT|LE].
    + (* a byte left over: the file is longer than the run's output, the model aborts *)
      apply feabort.
    + apply (GO (rlen bs)). unfold rlen in *. lia.
  - subst a0c. apply (GO (-1)). lia.
Qed.


(** ** 5. The loop (v6): read(FD0, BUF, d[k].in); F17e (error) / F17z (EOF: the closing deflate_step, F19s / F19e) /
    F17p (a piece: deflate_step, F18l the next read / F18e); the N-11-08 mf_loopA on the v6 frame *)

Lemma fslot_in : forall (m : mem) A (a b : word) (cw : word), ro_cells psegs m A [C8 a; C8 b; C4 cw] ->
  ro_cells psegs m A [C8 a].
Proof.
  intros m A a b cw H. change [C8 a; C8 b; C4 cw] with ([C8 a] ++ [C8 b; C4 cw]) in H.
  apply roc_app in H. exact (proj1 H).
Qed.

(** the streaming-file comparison source across a call with an empty footprint that keeps ebuf *)
Lemma fes_carry : forall (m m' : mem) K fd eb buf, agree_outK [] fkept m m' -> keeps psegs K m m' ->
  In (addr eb, addr eb + RT_PIECE_MAX) K ->
  es_relA addr (MFile fd eb buf) 0 m (FR + 688) -> es_relA addr (MFile fd eb buf) 0 m' (FR + 688).
Proof using ptr addr EA EA_OK lo S1 FR FK P N rest HLOS HN HPN HLEN.
  intros m m' K fd eb buf AO HK HIN (H & C1 & C2 & BA & HR & FDR).
  exists H. split; [| split; [| split; [| split; [exact HR| exact FDR]]]].
  - apply (fcarry0 m m' _ _ AO C1); cbn [cells_size csize]; lia.
  - apply (fcarry0 m m' _ _ AO C2); cbn [cells_size csize]; lia.
  - eapply bytes_at_agree; [exact BA|]. unfold zbytes. rewrite length_map.
    eapply keeps_agree_iv; [exact HK| exact HIN| unfold rlen in *; lia| unfold rlen in *; lia].
Qed.

(** the zero shadow of the plan's bytes from FR + 1072 + 8 k, k + n <= 54 granules *)
Lemma fplan_zsh : forall (m : mem) jr (k n : Z), fcells m jr -> 0 <= k -> 0 <= n -> k + n <= 54 ->
  zshR psegs m (FR + 1072 + 8 * k) (Z.to_nat n).
Proof.
  intros m jr k n MC Hk Hn Hkn.
  pose proof fgeo as (_ & _ & _ & F32 & G0 & _).
  pose proof (fsh_zplan m jr MC) as Z54.
  pose proof (zshR_sub m (FR + 1072) 54 (Z.to_nat k) (Z.to_nat n) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) Z54
                ltac:(lia)) as H.
  replace (FR + 1072 + 8 * Z.of_nat (Z.to_nat k)) with (FR + 1072 + 8 * k) in H by lia. exact H.
Qed.

(** the step slot j's shadow, 3 granules from FR + 1120 + 24 j *)
Lemma fslot_zsh : forall (m : mem) jr (jj i n : Z), fcells m jr -> 0 <= jj < 8 -> 0 <= i -> 0 <= n -> i + n <= 3 ->
  zshR psegs m (FR + 1120 + 24 * jj + 8 * i) (Z.to_nat n).
Proof using EA EA_OK sp0 lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jA jg x64 HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN.
  intros m jr jj i n MC Hj Hi Hn Hin.
  pose proof (fplan_zsh m jr (6 + 3 * jj + i) n MC ltac:(lia) Hn ltac:(lia)) as H.
  replace (FR + 1072 + 8 * (6 + 3 * jj + i)) with (FR + 1120 + 24 * jj + 8 * i) in H by lia. exact H.
Qed.

(** the loop, from read(FD0)'s call at step [dk] with [total] bytes read (v6 registers: s2 = d[k], s3 = the frame's
    shadow, s4 = FK, s5 = SHB, s6 = FD0, s7 = FD1, s8 = total, s9 = BUF, s10 = k, s11 = FR).  [dk <= total]: every round
    that goes on read at least one byte, and the model stops at total >= 2^63, so the walk's F18l gets k < 2^63. *)
Lemma mf_loop : forall (fuel : nat) (fd1 fd2 : Z) (rb eb : ptr) (r : mrun z) (total : Z) (dk : nat) (Qs : Z)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  Qs = FR + 1120 + 24 * ((Z.of_nat dk mod 2 ^ 64) mod Z.of_nat (p_nd pl)) ->
  hfA fd1 fd2 rb eb r s m ->
  0 <= zc_itout z (m_is z r) < 2 ^ 64 ->
  0 <= total < 2 ^ 64 -> Z.of_nat dk <= total -> 0 <= zc_dtin z (m_ds z r) <= total -> frm0 fc ->
  implM psegs (mfile_loop e z pl fuel r fd1 rb total dk) s
    (fun x s' ms' => implM psegs (let (p, total) := x in let (go, r1) := p in
       e_bind e (if go then mfile_tail e z r1 total else e_ret e (false, r1)) (fun y => let (finished, r2) := y in
       e_bind e (mrun_end e z r2 finished) (fun _ => e_bind e (e_free e rb) (fun _ =>
       e_bind e (e_free e eb) (fun _ => e_bind e (e_close e fd1) (fun _ => e_close e fd2)))))) s'
      (fun _ s'' ms'' =>
         evt psegs (mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s'')
           ms'') ms')
    (MS (mkR (wz lffa_ret_rd) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz fd1) (wz (addr rb))
             (wz (st_in (dstep pl (Z.to_nat (Z.of_nat dk mod 2 ^ 64))))) a3 a4 a5 a6 a7 (wz Qs) (wz (shad FR)) (wz FK)
             (wz SHB) (wz fd1) (wz fd2) (wz total) (wz (addr rb)) (wz (Z.of_nat dk mod 2 ^ 64)) (wz FR)
             t3 t4 t5 t6)
        Fr (wz lffa_read) fc None m (seg_rom psegs)).
Proof.
  induction fuel as [|f IH].
  { intros. cbn [mfile_loop]. apply feunr. }
  intros fd1 fd2 rb eb r total dk Qs t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc s m EQs HF ITO TOTR DKT DTT FRM.
  cbn [mfile_loop].
  set (km := Z.of_nat dk mod 2 ^ 64) in *.
  assert (KMR : 0 <= km < 2 ^ 64) by (unfold km; apply Z.mod_pos_bound; lia).
  assert (KMD : km = Z.of_nat dk) by (unfold km; apply Z.mod_small; lia).
  assert (KM1 : (km + 1) mod 2 ^ 64 = Z.of_nat (S dk) mod 2 ^ 64)
    by (unfold km; rewrite Nat2Z.inj_succ, <- Z.add_1_r, Zplus_mod_idemp_l; reflexivity).
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeom as FRMG.
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  destruct HPOK as [POK IFL].
  destruct HF as (HB & MC & RC & [j0 J0] & ES & ((buf & EES) & EBP & EBH & EBW) & II & RBP & RBH & RBW & HF1 & HF2).
  pose proof MC as (TOP & HDR & PLC & _).
  pose proof RBH as RBH'. pose proof EBH as EBH'. unfold RT_PIECE_MAX in RBH', EBH'.
  destruct (fdstep_slot m (FR + 1072) pl (Z.to_nat km) PLC POK) as (SLOT & (SIN & SOUT & SFL) & SF5 & NDR).
  fold (dstep pl (Z.to_nat km)) in SLOT, SIN, SOUT, SFL, SF5.
  rewrite Z2Nat.id in SLOT by lia.
  set (jj := km mod Z.of_nat (p_nd pl)) in *.
  replace (FR + 1072 + 48 + 24 * jj) with Qs in SLOT by lia.
  assert (JJ : 0 <= jj < 8) by (unfold jj; pose proof (Z.mod_pos_bound km (Z.of_nat (p_nd pl)) ltac:(lia)); lia).
  (* read(fd1, rbuf, d[k].in) *)
  rewrite <- fpc_read.
  apply febind. eapply implM_mono.
  { apply (READ [(eb, RT_PIECE_MAX)] (rown r) rb RT_PIECE_MAX fd1 (st_in (dstep pl (Z.to_nat km)))
             ltac:(unfold RT_PIECE_MAX; lia)).
    - exact (fesp _ s m HB).
    - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [split; [lia| unfold RT_PIECE_MAX in *; lia]|]. split; [lia|]. split; [lia|]. split; [exact RBW|].
      eapply (acc_in_owned addr env _ _ _ _ _ _ _ rb RT_PIECE_MAX); [exact LSO| exact (fesp _ s m HB)| | lia| lia].
      right. left. reflexivity.
    - cbv beta. rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros got s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (RBW1 & RG)).
  cbv beta in ENV1.
  destruct (fleaf_call _ ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r) s s1 m m1 (repeat z8 40) HB MC FRAME1 ENV1)
    as (HB1 & MC1 & AO1).
  assert (RC1 : rcore r s1 m1 (FR + 688) (FR + 1072)).
  { eapply RCC; [exact RC| exact FRAME1| | exact I|].
    - exact (fcl_at _ s m HB (FR + 688) RT_ES ltac:(lia) ltac:(unfold RT_ES; lia) ltac:(unfold RT_ES; lia)).
    - eapply keeps_incl; [exact KEEP1|]. cbn [app fp_of map]. apply incl_tl. apply incl_refl. }
  assert (ES1 : es_relA addr (m_es z r) 0 m1 (FR + 688)).
  { rewrite EES in ES |- *. eapply fes_carry; [exact AO1| exact KEEP1| | exact ES].
    cbn [app fp_of map fst snd]. left; reflexivity. }
  assert (EBW1 : wr_at psegs m1 (addr eb) RT_PIECE_MAX).
  { apply (wr_at_keeps_rA _ m m1 (addr eb) RT_PIECE_MAX (addr eb) (addr eb + RT_PIECE_MAX) KEEP1); [| lia| lia| exact EBW].
    cbn [app fp_of map fst snd]. left; reflexivity. }
  assert (J1 : rw_cells psegs m1 (FR + 688) [CB 320 j0])
    by (apply (fcarry0 m m1 _ _ AO1 J0); cbn [cells_size csize]; lia).
  pose proof MC1 as (TOP1 & _ & PLC1 & _).
  pose proof (ftop_rd m1 TOP1) as (R8a & _ & _ & _ & _).
  destruct (fdstep_slot m1 (FR + 1072) pl (Z.to_nat km) PLC1 POK) as (SLOT1 & _).
  fold (dstep pl (Z.to_nat km)) in SLOT1. rewrite Z2Nat.id in SLOT1 by lia. fold jj in SLOT1.
  replace (FR + 1072 + 48 + 24 * jj) with Qs in SLOT1 by lia.
  assert (EBC1 : rw_cells psegs m1 (FR + 688 + 296) [C8 (wz (addr eb))]).
  { pose proof ES1 as ES1c. rewrite EES in ES1c. cbn [es_relA] in ES1c. destruct ES1c as (H1 & _ & EC & _).
    change [C8 (wz (addr eb)); C8 (wz H1); C8 (wz (H1 - rlen buf))]
      with ([C8 (wz (addr eb))] ++ [C8 (wz H1); C8 (wz (H1 - rlen buf))]) in EC.
    apply rwc_app in EC. destruct EC as [EC _]. exact EC. }
  rewrite ret_pc_even by (unfold lffa_ret_rd; first [lia| reflexivity]).
  (* the cleanup at fin = 0 from run_end's call, for any run r' the harness holds *)
  assert (TO_END : forall r' s' m' (t0' t1' t2' a2' a3' a4' a5' a6' a7' s8' s10' t3' t4' t5' t6' : word)
                     (F' : bvmap 5 word) (fc' : bv 32),
             fhb ([(eb, RT_PIECE_MAX); (rb, RT_PIECE_MAX)] ++ rown r') s' m' -> fcells m' (repeat z8 40) ->
             rcore r' s' m' (FR + 688) (FR + 1072) -> (exists j : list byte, rw_cells psegs m' (FR + 688) [CB 320 j]) ->
             rw_cells psegs m' (FR + 688 + 296) [C8 (wz (addr eb))] -> frm0 fc' ->
             implM psegs (e_bind e (e_ret e (false, r')) (fun y => let (finished, r2) := y in
               e_bind e (mrun_end e z r2 finished) (fun _ => e_bind e (e_free e rb) (fun _ =>
               e_bind e (e_free e eb) (fun _ => e_bind e (e_close e fd1) (fun _ => e_close e fd2)))))) s'
               (fun _ s'' ms'' =>
                  evt psegs (mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x
                               s11x s'') ms'')
               (MS (mkR (wz lffa_ret_re) (wz fsp) gp tp t0' t1' t2' sp0 (wz S1) (wz (FR + 688)) (wz 0)
                        a2' a3' a4' a5' a6' a7' (wz (FR + 688)) (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) s8'
                        (wz (addr rb)) s10' (wz FR) t3' t4' t5' t6')
                   F' (wz lffa_run_end) fc' None m' (seg_rom psegs))).
  { intros r' s' m' t0' t1' t2' a2' a3' a4' a5' a6' a7' s8' s10' t3' t4' t5' t6' F' fc'
      HB' MC' RC' J' EBC' FRM'.
    apply febind. apply feret. apply evt_done. cbv beta iota.
    exact (mf_end fd1 fd2 rb eb r' false t0' t1' t2' a2' a3' a4' a5' a6' a7' s8' s10' t3' t4' t5' t6'
             F' fc' s' m' HB' MC' RC' J' EBC' ltac:(unfold RT_PIECE_MAX in *; lia) HF1 HF2 FRM'). }
  destruct got as [bs|].
  2:{ (* the read failed: F17e, then run_end(&r, 0) *)
      subst a0b.
      pose proof lffa_f17e_proof as F17E. unfold lffa_f17e_stmt in F17E.
      eapply implM_evt.
      { apply (F17E (wz lffa_ret_rd) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
                 (wz Qs) (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) (wz total) (wz (addr rb)) (wz km) (wz FR)
                 t3b t4b t5b t6b Fb fcb m1 FR (-1)); [exact FRMG| rewrite US1; exact R8a| lia]. }
      intros ms2 ->.
      apply feret. apply evt_done. cbv beta iota.
      apply TO_END; [exact HB1| exact MC1| exact RC1| exists j0; exact J1| exact EBC1| exact FRM1]. }
  destruct RG as (A0 & RL & BB & BR). subst a0b.
  pose proof BB as BBB. apply bytes_at_bound in BBB. unfold zbytes in BBB. rewrite length_map in BBB.
  assert (RLB : 0 <= rlen bs <= RT_PIECE_MAX) by (unfold rlen in *; unfold RT_PIECE_MAX in *; lia).
  pose proof RLB as RLB'. unfold RT_PIECE_MAX in RLB'.
  (* deflate_step's pre, shared by both calls *)
  assert (ZM112 : zshR psegs m1 (bv_unsigned (wz fsp) - 112) 1).
  { rewrite USP. pose proof HB1 as (_ & _ & ZF1 & _). apply ZF1; [lia| lia| Z.div_mod_to_equations; lia]. }
  assert (RSH1 : rsha m1 (FR + 688) (FR + 1072)) by exact (frsha m1 MC1).
  assert (CR1 : client c s1 (wz fsp) (FR + 688) RT_RUN)
    by exact (fcl_at _ s1 m1 HB1 (FR + 688) 320 ltac:(lia) ltac:(lia) ltac:(lia)).
  assert (CP1 : client c s1 (wz fsp) (FR + 1072) 432)
    by exact (fcl_at _ s1 m1 HB1 (FR + 1072) 432 ltac:(lia) ltac:(lia) ltac:(lia)).
  assert (FCM1 : fcmpA z addr fd2 eb r s1 m1 (FR + 688)).
  { split; [exists buf; exact EES|]. split; [lia|]. split; [lia| exact EBW1]. }
  assert (QZ3 : zshR psegs m1 Qs 3).
  { pose proof (fslot_zsh m1 _ jj 0 3 MC1 JJ ltac:(lia) ltac:(lia) ltac:(lia)) as Z3.
    replace (FR + 1120 + 24 * jj + 8 * 0) with Qs in Z3 by lia. exact Z3. }
  assert (Q8 : Qs mod 8 = 0) by (rewrite EQs; Z.div_mod_to_equations; lia).
  destruct (Z.eqb_spec (rlen bs) 0) as [Z0|NZ].
  - (* EOF: the closing step, F17z, deflate_step(&r, rbuf, 0, Z_FINISH, d[k].out) *)
    rewrite Z0. cbn [Z.eqb].
    assert (BS0 : bs = []) by (destruct bs; [reflexivity| unfold rlen in Z0; cbn [length] in Z0; lia]).
    subst bs.
    pose proof lffa_f17z_proof as F17Z. unfold lffa_f17z_stmt in F17Z.
    eapply implM_evt.
    { apply (F17Z (wz lffa_ret_rd) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (shad FR)) (wz FK) (wz fd1) (wz fd2) (wz total) (wz km) (wz FR) t3b t4b t5b t6b Fb fcb m1
               FR (addr rb) Qs (st_in (dstep pl (Z.to_nat km))) (st_out (dstep pl (Z.to_nat km)))
               (st_flush (dstep pl (Z.to_nat km)))).
      - exact FRMG.
      - rewrite US1. exact R8a.
      - lia.
      - exact Q8.
      - lia.
      - exact QZ3.
      - exact SLOT1.
      - lia. }
    intros ms2 ->.
    rewrite <- fpc_dstep.
    apply febind. eapply implM_mono.
    { apply (DSTEPF fd2 eb [(rb, RT_PIECE_MAX)] pl f r (FR + 688) (FR + 1072) (addr rb) []
               RZ_FINISH (st_out (dstep pl (Z.to_nat km))) rb RT_PIECE_MAX).
      - exact (fesp _ s1 m1 HB1).
      - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [reflexivity|].
        split; [exact RC1|]. split; [exact ES1|]. split; [exists fd2, eb, buf; exact EES|].
        split; [exact FCM1|]. split; [exact PLC1|]. split; [exact POK|].
        split; [apply bytes_at_nil; lia|]. split; [constructor|].
        split; [left; reflexivity|]. split; [lia|]. split; [unfold rlen, RT_PIECE_MAX; cbn [length]; lia|].
        split; [lia|]. split; [lia|]. split; [unfold RT_RUN; lia|]. split; [lia|].
        split; [left; unfold RT_RUN; lia|]. split; [lia|]. split; [unfold rlen; cbn [length]; lia|].
        split; [unfold RZ_FINISH; lia|]. split; [unfold RT_PIECE_MAX; lia|].
        split; [unfold rlen, RT_PIECE_MAX; cbn [length]; lia|]. split; [exact II|].
        split; [exists j0; exact J1|]. split; [exact CR1|]. split; [lia|].
        split; [split; [Z.div_mod_to_equations; lia| exact IFL]|].
        split; [exact ITO|]. split; [exact RSH1|]. split; [exact CP1|]. split; [exact ZM112|].
        unfold rlen; cbn [length]; lia.
      - rewrite USP. pose proof (HHS HDeflateStep). lia.
      - rewrite USP. exact G16.
      - exact FRM1. }
    intros [go r2] s2 ms3 POST.
    destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (A0' & RC2 & ES2 & FC2 & DT2 & II2 & [j2 J2] & IT2 & DTS2)).
    cbn [snd fst] in *.
    destruct (frun_call _ _ s1 s2 m1 m2 [(FR + 688, FR + 688 + RT_RUN)] j2 (repeat z8 40) HB1 MC1 FRAME2 ENV2)
      as (HB2 & MC2 & AO2).
    { constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor]. }
    { exact J2. }
    assert (EBC2 : rw_cells psegs m2 (FR + 688 + 296) [C8 (wz (addr eb))]).
    { destruct FC2 as ((buf2 & EES2) & _). pose proof ES2 as ES2c. rewrite EES2 in ES2c. cbn [es_relA] in ES2c.
      destruct ES2c as (H2 & _ & EC & _).
      change [C8 (wz (addr eb)); C8 (wz H2); C8 (wz (H2 - rlen buf2))]
        with ([C8 (wz (addr eb))] ++ [C8 (wz H2); C8 (wz (H2 - rlen buf2))]) in EC.
      apply rwc_app in EC. destruct EC as [EC _]. exact EC. }
    rewrite ret_pc_even by (unfold lffa_ret_dsf; first [lia| reflexivity]).
    cbv beta iota.
    destruct go; cbn [negb] in A0'; subst a0c.
    + (* returned 0: F19s, then the tail at stream_done's call *)
      pose proof lffa_f19s_proof as F19S. unfold lffa_f19s_stmt in F19S.
      eapply implM_evt.
      { apply (F19S (wz lffa_ret_dsf) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) (wz (addr rb)) (wz km) (wz FR)
                 t3c t4c t5c t6c Fc fcc m2 FR total). }
      intros ms4 ->.
      apply feret. apply evt_done. cbv beta iota.
      apply (mf_tail fd1 fd2 rb eb r2 total t0c t1c t2c a2c a3c a4c a5c a6c a7c (wz km)
               t3c t4c t5c t6c Fc fcc s2 m2); [| lia| exact FRM2].
      split; [exact HB2|]. split; [exact MC2|]. split; [exact RC2|]. split; [exists j2; exact J2|].
      split; [exact ES2|]. split; [exact FC2|]. split; [exact (II2 eq_refl)|].
      split; [lia|]. split; [lia|].
      split; [apply (wr_at_keeps_rA _ m1 m2 (addr rb) RT_PIECE_MAX (addr rb) (addr rb + RT_PIECE_MAX) KEEP2);
                [left; reflexivity| lia| lia| exact RBW1]|].
      split; lia.
    + (* returned non-zero: F19e, then run_end(&r, 0) *)
      pose proof lffa_f19e_proof as F19E. unfold lffa_f19e_stmt in F19E.
      eapply implM_evt.
      { apply (F19E (wz lffa_ret_dsf) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) (wz total) (wz (addr rb)) (wz km) (wz FR)
                 t3c t4c t5c t6c Fc fcc m2 FR 1); [lia| lia]. }
      intros ms4 ->.
      apply feret. apply evt_done. cbv beta iota.
      apply TO_END; [exact HB2| exact MC2| exact RC2| exists j2; exact J2| exact EBC2| exact FRM2].
  - (* a piece of NR > 0 bytes: F17p, deflate_step(&r, rbuf, NR, d[k].flush, d[k].out) *)
    replace (rlen bs =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). cbv iota.
    destruct (Z.ltb_spec (2 ^ 63 - 1) (total + rlen bs)) as [GOV|GOK]; cbv iota; [apply feabort|].
    pose proof lffa_f17p_proof as F17P. unfold lffa_f17p_stmt in F17P.
    eapply implM_evt.
    { apply (F17P (wz lffa_ret_rd) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a1b a2b a3b a4b a5b a6b a7b
               (wz (shad FR)) (wz FK) (wz fd1) (wz fd2) (wz km) (wz FR) t3b t4b t5b t6b Fb fcb m1
               FR (addr rb) total (rlen bs) Qs (st_in (dstep pl (Z.to_nat km))) (st_out (dstep pl (Z.to_nat km)))
               (st_flush (dstep pl (Z.to_nat km)))).
      - exact FRMG.
      - rewrite US1. exact R8a.
      - lia.
      - exact Q8.
      - lia.
      - exact QZ3.
      - exact SLOT1.
      - lia.
      - lia.
      - lia.
      - lia.
      - lia. }
    intros ms2 ->.
    rewrite <- fpc_dstep.
    apply febind. eapply implM_mono.
    { apply (DSTEPF fd2 eb [(rb, RT_PIECE_MAX)] pl f r (FR + 688) (FR + 1072) (addr rb) bs
               (st_flush (dstep pl (Z.to_nat km))) (st_out (dstep pl (Z.to_nat km))) rb RT_PIECE_MAX).
      - exact (fesp _ s1 m1 HB1).
      - cbv beta. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [reflexivity|].
        split; [exact RC1|]. split; [exact ES1|]. split; [exists fd2, eb, buf; exact EES|].
        split; [exact FCM1|]. split; [exact PLC1|]. split; [exact POK|].
        split; [exact BB|]. split; [exact BR|].
        split; [left; reflexivity|]. split; [lia|]. split; [unfold RT_PIECE_MAX; lia|].
        split; [lia|]. split; [lia|]. split; [unfold RT_RUN; lia|]. split; [lia|].
        split; [left; unfold RT_RUN; lia|]. split; [lia|]. split; [lia|].
        split; [lia|]. split; [unfold RT_PIECE_MAX; lia|].
        split; [unfold RT_PIECE_MAX; lia|]. split; [exact II|].
        split; [exists j0; exact J1|]. split; [exact CR1|]. split; [lia|].
        split; [split; [Z.div_mod_to_equations; lia| exact IFL]|].
        split; [exact ITO|]. split; [exact RSH1|]. split; [exact CP1|]. split; [exact ZM112|].
        lia.
      - rewrite USP. pose proof (HHS HDeflateStep). lia.
      - rewrite USP. exact G16.
      - exact FRM1. }
    intros [go r2] s2 ms3 POST.
    destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (A0' & RC2 & ES2 & FC2 & DT2 & II2 & [j2 J2] & IT2 & DTS2)).
    cbn [snd fst] in *.
    destruct (frun_call _ _ s1 s2 m1 m2 [(FR + 688, FR + 688 + RT_RUN)] j2 (repeat z8 40) HB1 MC1 FRAME2 ENV2)
      as (HB2 & MC2 & AO2).
    { constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor]. }
    { exact J2. }
    assert (EBC2 : rw_cells psegs m2 (FR + 688 + 296) [C8 (wz (addr eb))]).
    { destruct FC2 as ((buf2 & EES2) & _). pose proof ES2 as ES2c. rewrite EES2 in ES2c. cbn [es_relA] in ES2c.
      destruct ES2c as (H2 & _ & EC & _).
      change [C8 (wz (addr eb)); C8 (wz H2); C8 (wz (H2 - rlen buf2))]
        with ([C8 (wz (addr eb))] ++ [C8 (wz H2); C8 (wz (H2 - rlen buf2))]) in EC.
      apply rwc_app in EC. destruct EC as [EC _]. exact EC. }
    rewrite ret_pc_even by (unfold lffa_ret_ds; first [lia| reflexivity]).
    cbv beta iota.
    destruct go; cbn [negb] in A0'; subst a0c.
    + (* returned 0: F18l, the next read *)
      pose proof MC2 as (TOP2 & _ & PLC2 & _).
      pose proof (ftop_rd m2 TOP2) as (_ & _ & _ & R48 & R56).
      destruct (fplan_flags m2 (FR + 1072) pl PLC2) as [_ FL36].
      replace (FR + 1072 + 36) with (FR + 1108) in FL36 by lia.
      set (km' := (km + 1) mod 2 ^ 64) in *.
      assert (KMR' : 0 <= km' < 2 ^ 64) by (unfold km'; apply Z.mod_pos_bound; lia).
      assert (KM1' : km' = km + 1) by (unfold km'; apply Z.mod_small; lia).
      destruct (fdstep_slot m2 (FR + 1072) pl (Z.to_nat km') PLC2 POK) as (SLOT2 & (SIN2 & _ & _) & _).
      fold (dstep pl (Z.to_nat km')) in SLOT2, SIN2.
      rewrite Z2Nat.id in SLOT2 by lia.
      set (jj' := km' mod Z.of_nat (p_nd pl)) in *.
      replace (FR + 1072 + 48 + 24 * jj') with (FR + 1120 + 24 * jj') in SLOT2 by lia.
      assert (JJ' : 0 <= jj' < 8) by (unfold jj'; pose proof (Z.mod_pos_bound km' (Z.of_nat (p_nd pl)) ltac:(lia)); lia).
      pose proof lffa_f18l_proof as F18L. unfold lffa_f18l_stmt in F18L.
      eapply implM_evt.
      { apply (F18L (wz lffa_ret_ds) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (FR + 688)) (wz (shad FR)) (wz FK) (wz fd2) (wz (rlen bs + total)) (wz FR)
                 t3c t4c t5c t6c Fc fcc m2 FR fd1 (addr rb) km (Z.of_nat (p_nd pl))
                 (FR + 1120 + 24 * jj') (st_in (dstep pl (Z.to_nat km')))).
        - exact FRMG.
        - rewrite US1. exact R48.
        - rewrite US1. exact R56.
        - exact FL36.
        - lia.
        - lia.
        - unfold jj'. rewrite KM1'. reflexivity.
        - pose proof (fslot_zsh m2 _ jj' 0 3 MC2 JJ' ltac:(lia) ltac:(lia) ltac:(lia)) as Z3.
          replace (FR + 1120 + 24 * jj' + 8 * 0) with (FR + 1120 + 24 * jj') in Z3 by lia. exact Z3.
        - exact (fslot_in _ _ _ _ _ SLOT2).
        - lia. }
      intros ms4 ->.
      (* the registers as the next round's: k + 1 and the total, mod 2^64, as the model keeps them *)
      rewrite <- (U_rt_entry_file.lff_wz_mod (km + 1)), <- (U_rt_entry_file.lff_wz_mod (rlen bs + total)).
      replace (rlen bs + total) with (total + rlen bs) by lia.
      unfold jj' in *. unfold km' in *. rewrite KM1 in *.
      assert (TS : (total + rlen bs) mod 2 ^ 64 = total + rlen bs) by (apply Z.mod_small; lia).
      assert (TR' : 0 <= (total + rlen bs) mod 2 ^ 64 < 2 ^ 64) by (rewrite TS; lia).
      assert (DK' : Z.of_nat (S dk) <= (total + rlen bs) mod 2 ^ 64) by (rewrite TS; clear - DKT NZ RLB; lia).
      assert (DT' : 0 <= zc_dtin z (m_ds z r2) <= (total + rlen bs) mod 2 ^ 64)
        by (rewrite TS; clear - DT2 DTS2 DTT RLB; lia).
      pose proof (IH fd1 fd2 rb eb r2 ((total + rlen bs) mod 2 ^ 64) (S dk) (FR + 1120 + 24 * ((Z.of_nat (S dk) mod 2 ^ 64)
               mod Z.of_nat (p_nd pl))) t0c t1c t2c a3c a4c a5c a6c a7c t3c t4c t5c t6c Fc fcc s2 m2 eq_refl) as IH2.
      apply IH2; [| exact IT2| exact TR'| exact DK'| exact DT'| exact FRM2].
      clear IH2 TS TR' DK' DT' KM1' KMD.
      split; [exact HB2|]. split; [exact MC2|]. split; [exact RC2|]. split; [exists j2; exact J2|].
      split; [exact ES2|]. split; [exact FC2|]. split; [exact (II2 eq_refl)|].
      split; [lia|]. split; [lia|].
      split; [apply (wr_at_keeps_rA _ m1 m2 (addr rb) RT_PIECE_MAX (addr rb) (addr rb + RT_PIECE_MAX) KEEP2);
                [left; reflexivity| lia| lia| exact RBW1]|].
      split; lia.
    + (* returned non-zero: F18e, then run_end(&r, 0) *)
      pose proof lffa_f18e_proof as F18E. unfold lffa_f18e_stmt in F18E.
      eapply implM_evt.
      { apply (F18E (wz lffa_ret_ds) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
                 (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) (wz (rlen bs + total)) (wz (addr rb)) (wz FR)
                 t3c t4c t5c t6c Fc fcc m2 FR km 1); [lia| lia]. }
      intros ms4 ->.
      apply feret. apply evt_done. cbv beta iota.
      apply TO_END; [exact HB2| exact MC2| exact RC2| exists j2; exact J2| exact EBC2| exact FRM2].
Qed.


(** ** 6. From run_init's call: run_init, the read buffer and ebuf (F14 .. F16), the comparison source, the loop *)

Lemma fbind' : forall {A B} (mm : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs mm s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (mbind mm f) s Q ms.
Proof. intros A B mm f s Q ms H. eapply implM_bind; [exact H| intros a s' ms' H'; exact H']. Qed.

Lemma ftt : forall {B} (cc : @M St B) s Q ms,
  implM psegs (mbind (mret tt) (fun _ => cc)) s Q ms -> implM psegs cc s Q ms.
Proof. intros B cc s Q ms H. exact H. Qed.

Lemma fxmalloc : forall {B} n (k : ptr -> @M St B) s Q ms,
  implM psegs (e_malloc e (if n =? 0 then 1 else n)) s
    (fun r s' ms' => match r with Some q => implM psegs (k q) s' Q ms' | None => True end) ms ->
  implM psegs (e_bind e (xmalloc e n) k) s Q ms.
Proof.
  intros B n k s Q ms H. apply febind. unfold xmalloc. apply febind.
  eapply implM_mono; [exact H|]. intros [q|] s' ms' H'.
  - apply feret. apply evt_done. exact H'.
  - apply feabort.
Qed.

(** [mstream_file] from run_init on (both descriptors open, the path freed), word for word (plain RtM2File's
    mfile_run) *)
Definition mfile_runA (fuel : nat) (fd1 fd2 : Z) : @M St unit :=
  e_bind e (mrun_init e z pl) (fun r0 =>
  e_bind e (xmalloc e RT_PIECE_MAX) (fun rbuf =>
  e_bind e (xmalloc e RT_PIECE_MAX) (fun eb =>
  e_bind e (mfile_loop e z pl fuel (mset_es z r0 (MFile fd2 eb [])) fd1 rbuf 0 0%nat) (fun x =>
    match x with (go, r1, total) =>
  e_bind e (if go then mfile_tail e z r1 total else e_ret e (false, r1)) (fun y =>
    match y with (finished, r2) =>
  e_bind e (mrun_end e z r2 finished) (fun _ =>
  e_bind e (e_free e rbuf) (fun _ =>
  e_bind e (e_free e eb) (fun _ =>
  e_bind e (e_close e fd1) (fun _ =>
  e_close e fd2)))) end) end)))).

(** owned blocks lie apart from the frame's client part (law_client_sep at the callees' sp) *)
Lemma fown_apart : forall O s m, fhb O s m ->
  Forall (fun iv => FR + 1560 <= fst iv \/ snd iv <= FR) (fp_of addr O).
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cown LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN.
  intros O s m HB.
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_csep & _).
  pose proof (L_csep _ _ _ _ _ _ _ _ _ (fesp O s m HB) (fcl_at O s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia))) as H.
  eapply Forall_impl; [| exact H]. intros [l h]; cbn [fst snd]; lia.
Qed.

(** v6 run start (after F13r): run_init(&r, &plan) with r at FR + 688, the plan at FR + 1072; s2 = FR + 688,
    s3 = the frame's shadow, s4 = FK, s5 = SHB, s6 = FD0, s7 = FD1, s11 = FR *)
Lemma mf_run : forall (fuel : nat) (fd1 fd2 : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
    (s : St) (m : mem),
  fhb [] s m -> fcells m (repeat z8 40) -> (exists j : list byte, rw_cells psegs m (FR + 688) [CB 320 j]) ->
  frm0 fc -> 3 <= fd1 < 2 ^ 31 -> 3 <= fd2 < 2 ^ 31 ->
  implM psegs (mfile_runA fuel fd1 fd2) s
    (fun _ s' ms' =>
       evt psegs (mm_postA env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s') ms')
    (MS (mkR (wz lffa_ret_ri) (wz fsp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 688)) (wz (FR + 1072)) a2 a3 a4 a5 a6 a7
             (wz (FR + 688)) (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) s8 s9 s10 (wz FR) t3 t4 t5 t6)
        Fr (wz lffa_run_init) fc None m (seg_rom psegs)).
Proof.
  intros fuel fd1 fd2 t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 Fr fc s m HB0 MC0 [jr0 JR0] FRM HF1 HF2.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof fgeom as FRMG.
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  pose proof HPOK as [POK IFL].
  pose proof LAWS as (L_mi & _).
  pose proof MC0 as (TOP0 & _ & PLC0 & _).
  unfold mfile_runA.
  (* run_init(&r, &plan) *)
  rewrite <- fpc_runinit.
  apply febind. eapply implM_mono.
  { apply (RUNINIT [] pl (FR + 688) (FR + 1072)).
    - exact (fesp _ s m HB0).
    - split; [reflexivity|]. split; [reflexivity|]. split; [exists jr0; exact JR0|].
      split; [exact PLC0|]. split; [exact POK|]. unfold RT_RUN. split; [lia|]. split; [lia|]. split; [lia|].
      split; [lia|]. split; [left; lia|].
      split; [exact (fcl_at _ s m HB0 (FR + 688) 320 ltac:(lia) ltac:(lia) ltac:(lia))|].
      split; [Z.div_mod_to_equations; lia|]. split; [exact (frsha m MC0)|].
      exact (fcl_at _ s m HB0 (FR + 1072) 432 ltac:(lia) ltac:(lia) ltac:(lia)).
    - rewrite USP. pose proof (HHS HRunInit). lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros r0 s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (RC0 & ES0 & EES0 & IO0 & DT0 & II0 & [j1 J1])).
  cbn [app] in ENV1.
  destruct (frun_call [] (rown r0) s s1 m m1 [(FR + 688, FR + 688 + RT_RUN)] j1 (repeat z8 40) HB0 MC0 FRAME1 ENV1)
    as (HB1 & MC1 & _).
  { constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor]. }
  { exact J1. }
  rewrite ret_pc_even by (unfold lffa_ret_ri; first [lia| reflexivity]).
  (* the run's comparison source as run_init leaves it: exp = NULL, exp_n = 0, exp_off = 0, efd = -1 *)
  rewrite EES0 in ES0. cbn [es_relA] in ES0. destruct ES0 as (C1 & C2 & _ & _ & _).
  change [C8 (wz 0); C8 (wz (rlen (@nil Z))); C8 (wz 0); C4 (wz (-1))]
    with ([C8 (wz 0); C8 (wz (rlen (@nil Z))); C8 (wz 0)] ++ [C4 (wz (-1))]) in C1.
  apply rwc_app in C1. destruct C1 as [C1a C1b]. cbn [cells_size csize] in C1b.
  change [C8 (wz 0); C8 (wz 0); C8 (wz 0)] with ([C8 (wz 0)] ++ [C8 (wz 0); C8 (wz 0)]) in C2.
  apply rwc_app in C2. destruct C2 as [C2a C2b0].
  assert (C2b : rw_cells psegs m1 (FR + 688 + 304) [C8 (wz 0); C8 (wz 0)])
    by (eapply rwc_eq; [exact C2b0| cbn [cells_size csize]; lia]).
  assert (C1b' : rw_cells psegs m1 (FR + 688 + 288) [C4 (wz (-1))])
    by (eapply rwc_eq; [exact C1b| cbn [cells_size csize]; lia]).
  clear C2b0 C1b. rename C1b' into C1b.
  (* the run's bytes outside the comparison source's cells *)
  pose proof (rwc_cut m1 (FR + 688) 320 j1 0 264 J1 ltac:(lia)) as JA1. replace (FR + 688 + Z.of_nat 0) with (FR + 688) in JA1 by lia.
  pose proof (rwc_cut m1 (FR + 688) 320 j1 292 4 J1 ltac:(lia)) as JB1.
  replace (FR + 688 + Z.of_nat 292) with (FR + 688 + 292) in JB1 by lia.
  set (ja := firstn 264 (skipn 0 j1)) in *. set (jb := firstn 4 (skipn 292 j1)) in *.
  (* F14: on to malloc for the read buffer *)
  pose proof lffa_f14_proof as F14. unfold lffa_f14_stmt in F14.
  eapply implM_evt.
  { apply (F14 (wz lffa_ret_ri) (wz fsp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
             (wz (FR + 688)) (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) (wz fd2) s8 s9 s10 (wz FR) t3b t4b t5b t6b Fb fcb m1). }
  intros ms2 ->.
  rewrite <- fpc_malloc.
  apply fxmalloc. replace (RT_PIECE_MAX =? 0) with false by reflexivity.
  eapply implM_mono.
  { apply (MALLOC (rown r0) RT_PIECE_MAX ltac:(unfold RT_PIECE_MAX, RT_MALLOC_MAX; lia)).
    - exact (fesp _ s1 m1 HB1).
    - reflexivity.
    - rewrite USP. pose proof (HCS RCMalloc). lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [rb|] s2' ms3 POST; [| exact I].
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (RA0 & RAP & RAB & RWR & RBS & RDJ)).
  subst a0c. pose proof RAB as RAB'. unfold RT_PIECE_MAX in RAB'.
  destruct (fleaf_call _ ((rb, RT_PIECE_MAX) :: rown r0) s1 s2' m1 m2 (repeat z8 40) HB1 MC1 FRAME2 ENV2)
    as (HB2 & MC2 & AO2).
  assert (RC2 : rcore r0 s2' m2 (FR + 688) (FR + 1072)).
  { eapply RCC; [exact RC0| exact FRAME2| | exact I| exact KEEP2].
    exact (fcl_at _ s1 m1 HB1 (FR + 688) RT_ES ltac:(lia) ltac:(unfold RT_ES; lia) ltac:(unfold RT_ES; lia)). }
  assert (XC2 : forall A cs, rw_cells psegs m1 A cs -> FR <= A -> A + Z.of_nat (cells_size cs) <= FR + 1560 ->
                  rw_cells psegs m2 A cs) by (intros A cs H H1 H2; exact (fcarry0 m1 m2 A cs AO2 H H1 H2)).
  pose proof (XC2 _ _ C1a ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C1a2.
  pose proof (XC2 _ _ C1b ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C1b2.
  pose proof (XC2 _ _ C2a ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C2a2.
  pose proof (XC2 _ _ C2b ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C2b2.
  pose proof (XC2 _ _ JA1 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as JA2.
  pose proof (XC2 _ _ JB1 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as JB2.
  rewrite ret_pc_even by (unfold lffa_ret_mb; first [lia| reflexivity]).
  (* F15: r.efd = fd2; on to malloc for ebuf *)
  pose proof lffa_f15_proof as F15. unfold lffa_f15_stmt in F15.
  eapply implM_evt.
  { apply (F15 (wz lffa_ret_mb) (wz fsp) gp tp t0c t1c t2c sp0 (wz S1) a1c a2c a3c a4c a5c a6c a7c
             (wz (shad FR)) (wz FK) (wz SHB) (wz fd1) s8 s9 s10 (wz FR) t3c t4c t5c t6c (wz (-1)) Fc fcc m2
             FR fd2 (addr rb)).
    - exact FRMG.
    - replace (FR + 976) with (FR + 688 + 288) by lia. exact C1b2.
    - lia.
    - lia.
    - exact (L_mi _ _ _ _ _ _ _ (proj1 HB2)). }
  intros ms4 (m3 & -> & EFD3 & MU3 & WM3 & MI3).
  replace (FR + 976) with (FR + 688 + 288) in EFD3, MU3 by lia.
  replace (FR + 980) with (FR + 688 + 292) in MU3 by lia.
  destruct (fwrite _ s2' m2 m3 [] [(FR + 688 + 288, FR + 688 + 292)] HB2 MU3 WM3 MI3) as [HB3 AO3].
  { constructor. }
  { constructor; [cbn [fst snd]; lia| constructor]. }
  assert (MC3 : fcells m3 (repeat z8 40)).
  { apply (fcells_ao ([] ++ [(FR + 688 + 288, FR + 688 + 292)]) m2 m3 _ AO3 MC2).
    constructor; [cbn [fst snd]; lia| constructor]. }
  pose proof (fown_apart _ s2' m2 HB2) as OWA2.
  assert (RC3 : rcore r0 s2' m3 (FR + 688) (FR + 1072)).
  { eapply RCX; [exact RC2| exact MU3| exact WM3| exact MI3|].
    unfold apart_iv. constructor; [| constructor].
    constructor; [cbn [fst snd]; unfold RT_ES; lia|].
    pose proof (Forall_inv_tail OWA2) as OWR. eapply Forall_impl; [| exact OWR]. intros [l h]; cbn [fst snd]; lia. }
  assert (XW3 : forall A cs, rw_cells psegs m2 A cs -> A + Z.of_nat (cells_size cs) <= FR + 688 + 288
                  \/ FR + 688 + 292 <= A -> rw_cells psegs m3 A cs).
  { intros A cs H HA. eapply rw_cells_transport; [exact H| exact MU3| exact WM3|]. cbn [disjoint_from]. lia. }
  pose proof (XW3 _ _ C1a2 ltac:(cbn [cells_size csize]; lia)) as C1a3.
  pose proof (XW3 _ _ C2a2 ltac:(cbn [cells_size csize]; lia)) as C2a3.
  pose proof (XW3 _ _ C2b2 ltac:(cbn [cells_size csize]; lia)) as C2b3.
  pose proof (XW3 _ _ JA2 ltac:(cbn [cells_size csize]; lia)) as JA3.
  pose proof (XW3 _ _ JB2 ltac:(cbn [cells_size csize]; lia)) as JB3.
  (* malloc: ebuf *)
  rewrite <- fpc_malloc.
  apply fxmalloc. replace (RT_PIECE_MAX =? 0) with false by reflexivity.
  eapply implM_mono.
  { apply (MALLOC ((rb, RT_PIECE_MAX) :: rown r0) RT_PIECE_MAX ltac:(unfold RT_PIECE_MAX, RT_MALLOC_MAX; lia)).
    - exact (fesp _ s2' m3 HB3).
    - reflexivity.
    - rewrite USP. pose proof (HCS RCMalloc). lia.
    - rewrite USP. exact G16.
    - exact FRM2. }
  intros [eb|] s3' ms5 POST; [| exact I].
  destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                    & m4 & -> & FRM4 & ENV4 & FRAME4 & KEEP4 & (EA0 & EAP & EAB & EWR & EBS & EDJ)).
  subst a0d. pose proof EAB as EAB'. unfold RT_PIECE_MAX in EAB'.
  destruct (fleaf_call _ ((eb, RT_PIECE_MAX) :: (rb, RT_PIECE_MAX) :: rown r0) s2' s3' m3 m4 (repeat z8 40) HB3 MC3
              FRAME4 ENV4) as (HB4 & MC4 & AO4).
  assert (RC4 : rcore r0 s3' m4 (FR + 688) (FR + 1072)).
  { eapply RCC; [exact RC3| exact FRAME4| | exact I|].
    - exact (fcl_at _ s2' m3 HB3 (FR + 688) RT_ES ltac:(lia) ltac:(unfold RT_ES; lia) ltac:(unfold RT_ES; lia)).
    - eapply keeps_incl; [exact KEEP4|]. cbn [fp_of map]. apply incl_tl. apply incl_refl. }
  assert (XC4 : forall A cs, rw_cells psegs m3 A cs -> FR <= A -> A + Z.of_nat (cells_size cs) <= FR + 1560 ->
                  rw_cells psegs m4 A cs) by (intros A cs H H1 H2; exact (fcarry0 m3 m4 A cs AO4 H H1 H2)).
  pose proof (XC4 _ _ C1a3 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C1a4.
  pose proof (XC4 _ _ EFD3 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as EFD4.
  pose proof (XC4 _ _ C2a3 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C2a4.
  pose proof (XC4 _ _ C2b3 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as C2b4.
  pose proof (XC4 _ _ JA3 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as JA4.
  pose proof (XC4 _ _ JB3 ltac:(lia) ltac:(cbn [cells_size csize]; lia)) as JB4.
  rewrite ret_pc_even by (unfold lffa_ret_me; first [lia| reflexivity]).
  (* F16: r.ebuf = ebuf, k = 0, total = 0; on to the loop's first read(fd1, rbuf, d[0].in) *)
  pose proof MC4 as (TOP4 & _ & PLC4 & _).
  pose proof (ftop_rd m4 TOP4) as (_ & _ & _ & R48 & R56).
  destruct (fplan_flags m4 (FR + 1072) pl PLC4) as [_ FL36].
  replace (FR + 1072 + 36) with (FR + 1108) in FL36 by lia.
  destruct (fdstep_slot m4 (FR + 1072) pl 0 PLC4 POK) as (SLOT0 & (SIN0 & SOUT0 & SFL0) & _ & NDR).
  change (Z.of_nat 0) with 0 in SLOT0. rewrite Z.mod_0_l in SLOT0 by lia. rewrite Z.mul_0_r, Z.add_0_r in SLOT0.
  replace (FR + 1072 + 48) with (FR + 1120) in SLOT0 by lia.
  pose proof (fslot_in _ _ _ _ _ SLOT0) as DIN0.
  pose proof lffa_f16_proof as F16. unfold lffa_f16_stmt in F16.
  eapply implM_evt.
  { apply (F16 (wz lffa_ret_me) (wz fsp) gp tp t0d t1d t2d sp0 (wz S1) a1d a2d a3d a4d a5d a6d a7d
             (wz (shad FR)) (wz FK) (wz fd2) s8 s10 (wz FR) t3d t4d t5d t6d (wz 0) Fd fcd m4 FR fd1 (addr rb) (addr eb)
             (Z.of_nat (p_nd pl)) (FR + 1120) (st_in (nth (Nat.modulo 0 (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH)))).
    - exact FRMG.
    - replace (FR + 984) with (FR + 688 + 296) by lia. exact C2a4.
    - rewrite US1. exact R48.
    - rewrite US1. exact R56.
    - exact FL36.
    - reflexivity.
    - exact DIN0.
    - pose proof (fslot_zsh m4 _ 0 0 3 MC4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Z3.
      replace (FR + 1120 + 24 * 0 + 8 * 0) with (FR + 1120) in Z3 by lia. exact Z3.
    - lia.
    - lia.
    - lia.
    - exact (L_mi _ _ _ _ _ _ _ (proj1 HB4)). }
  intros ms6 (m5 & -> & EB5 & MU5 & WM5 & MI5).
  replace (FR + 984) with (FR + 688 + 296) in EB5, MU5 by lia.
  replace (FR + 992) with (FR + 688 + 304) in MU5 by lia.
  destruct (fwrite _ s3' m4 m5 [] [(FR + 688 + 296, FR + 688 + 304)] HB4 MU5 WM5 MI5) as [HB5 AO5].
  { constructor. }
  { constructor; [cbn [fst snd]; lia| constructor]. }
  assert (MC5 : fcells m5 (repeat z8 40)).
  { apply (fcells_ao ([] ++ [(FR + 688 + 296, FR + 688 + 304)]) m4 m5 _ AO5 MC4).
    constructor; [cbn [fst snd]; lia| constructor]. }
  pose proof (fown_apart _ s3' m4 HB4) as OWA4.
  assert (RC5 : rcore r0 s3' m5 (FR + 688) (FR + 1072)).
  { eapply RCX; [exact RC4| exact MU5| exact WM5| exact MI5|].
    unfold apart_iv. constructor; [| constructor].
    constructor; [cbn [fst snd]; unfold RT_ES; lia|].
    pose proof (Forall_inv_tail (Forall_inv_tail OWA4)) as OWR. eapply Forall_impl; [| exact OWR].
    intros [l h]; cbn [fst snd]; lia. }
  assert (XW5 : forall A cs, rw_cells psegs m4 A cs -> A + Z.of_nat (cells_size cs) <= FR + 688 + 296
                  \/ FR + 688 + 304 <= A -> rw_cells psegs m5 A cs).
  { intros A cs H HA. eapply rw_cells_transport; [exact H| exact MU5| exact WM5|]. cbn [disjoint_from]. lia. }
  pose proof (XW5 _ _ C1a4 ltac:(cbn [cells_size csize]; lia)) as C1a5.
  pose proof (XW5 _ _ EFD4 ltac:(cbn [cells_size csize]; lia)) as EFD5.
  pose proof (XW5 _ _ C2b4 ltac:(cbn [cells_size csize]; lia)) as C2b5.
  pose proof (XW5 _ _ JA4 ltac:(cbn [cells_size csize]; lia)) as JA5.
  pose proof (XW5 _ _ JB4 ltac:(cbn [cells_size csize]; lia)) as JB5.
  (* both buffers' writability from their malloc posts (rbuf kept across ebuf's malloc), then the writes *)
  pose proof (wr_at_transport psegs m4 m5 _ _ EWR WM5) as EW5.
  pose proof (wr_at_transport psegs m4 m5 _ _
                (wr_at_keeps_rA _ m3 m4 (addr rb) RT_PIECE_MAX (addr rb) (addr rb + RT_PIECE_MAX) KEEP4
                   ltac:(left; reflexivity) ltac:(lia) ltac:(lia) (wr_at_transport psegs m2 m3 _ _ RWR WM3)) WM5)
    as RW5.
  (* the run's 320 bytes at m5, from their pieces *)
  assert (J5 : exists j : list byte, rw_cells psegs m5 (FR + 688) [CB 320 j]).
  { assert (A5 : rw_cells psegs m5 (FR + 688)
                   ([CB 264 ja] ++ [C8 (wz 0); C8 (wz (rlen (@nil Z))); C8 (wz 0)] ++ [C4 (wz fd2)] ++ [CB 4 jb]
                    ++ [C8 (wz (addr eb))] ++ [C8 (wz 0); C8 (wz 0)])).
    { apply (rwc_join m5 (FR + 688) (FR + 688 + 264)); [exact JA5| | cbn [cells_size csize]; lia].
      apply (rwc_join m5 (FR + 688 + 264) (FR + 688 + 288)); [exact C1a5| | cbn [cells_size csize]; lia].
      apply (rwc_join m5 (FR + 688 + 288) (FR + 688 + 292)); [exact EFD5| | cbn [cells_size csize]; lia].
      apply (rwc_join m5 (FR + 688 + 292) (FR + 688 + 296)); [exact JB5| | cbn [cells_size csize]; lia].
      apply (rwc_join m5 (FR + 688 + 296) (FR + 688 + 304)); [exact EB5| | cbn [cells_size csize]; lia].
      exact C2b5. }
    destruct (rw_cells_forget psegs m5 (FR + 688) _ A5) as [j5 J5]. cbn [cells_size csize app] in J5.
    exists j5. exact J5. }
  (* the loop *)
  apply febind.
  apply (mf_loop fuel fd1 fd2 rb eb (mset_es z r0 (MFile fd2 eb [])) 0 0%nat (FR + 1120)
           t0d t1d t2d a3d a4d a5d a6d a7d t3d t4d t5d t6d Fd fcd s3' m5).
  - change (Z.of_nat 0) with 0. rewrite !Z.mod_0_l by lia. lia.
  - unfold hfA. rewrite ROE.
    change (m_es z (mset_es z r0 (MFile fd2 eb []))) with (@MFile ptr fd2 eb []).
    change (m_iin z (mset_es z r0 (MFile fd2 eb []))) with (m_iin z r0).
    split; [exact HB5|]. split; [exact MC5|]. split; [apply RCE; exact RC5|]. split; [exact J5|].
    split.
    { cbn [es_relA]. exists 0. split; [| split; [| split; [| split]]].
      - eapply (rwc_join m5 _ (FR + 688 + 288) [C8 (wz 0); C8 (wz (rlen (@nil Z))); C8 (wz 0)]
                  [C4 (wz fd2)]); [exact C1a5| exact EFD5| cbn [cells_size csize]; lia].
      - eapply (rwc_join m5 _ (FR + 688 + 304) [C8 (wz (addr eb))] [C8 (wz 0); C8 (wz 0)]);
          [exact EB5| exact C2b5| cbn [cells_size csize]; lia].
      - apply bytes_at_nil. unfold rlen; cbn [length]. lia.
      - unfold rlen, RT_PIECE_MAX; cbn [length]. lia.
      - lia. }
    split; [split; [exists []; reflexivity| split; [lia| split; [lia| exact EW5]]]|].
    split; [exact II0|].
    split; [lia|]. split; [lia|]. split; [exact RW5|]. split; [exact HF1| exact HF2].
  - change (m_is z (mset_es z r0 (MFile fd2 eb []))) with (m_is z r0). rewrite IO0. lia.
  - lia.
  - lia.
  - change (m_ds z (mset_es z r0 (MFile fd2 eb []))) with (m_ds z r0). rewrite DT0. lia.
  - exact FRM4.
Qed.

End SmallF.
End FileA.
