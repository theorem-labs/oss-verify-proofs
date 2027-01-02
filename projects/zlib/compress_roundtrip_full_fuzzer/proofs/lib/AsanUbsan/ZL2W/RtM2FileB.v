(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ZL2W/RtM2FileB.v: the streaming-file mode at RT-both (RtImageB), RtM3DefsB's [m2_file_stmtB], the B port of
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
   ZL2W/RtM2FileA (       ,           ;           s2).  UB_rt_entry_file's segments, the B kit (fhb / fcells over
   B's top [S1, sp0) and frame), rt_xmalloc composed inline (fxm), F12l at a counter below 2 ^ 63 (fb_f12l). *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtM2KitB
  AsanUbsan.ZL2W.RtM2KitB2 AsanUbsan.ZL2W.RtM2KitB3 AsanUbsan.ZL2W.UB_rt_entry_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_entry_plan AsanUbsan.ZL2W.UB_run_end AsanUbsan.ZL2W.UB_rt_piece
  AsanUbsan.ZL2W.UB_rt_settings_decode AsanUbsan.ZL2W.UB_rt_entry_plan Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2DefsB AsanUbsan.ZL2W.RtM2MemDefsB AsanUbsan.ZL2W.RtM2FsB
  AsanUbsan.ZL2W.RtM3DefsPB AsanUbsan.ZL2W.RtM3DefsB AsanUbsan.ZL2W.RtM2FileHB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2FileDefs
  AsanUbsan.ZL2W.RtM2FileDefsB AsanUbsan.ZL2W.RtM2DStepFileDefsB AsanUbsan.ZL2W.UB_rt_entry_file.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_plan_chain Core.ZL2W.U_cells_conv
  Core.ZL2W.U_rt_entry_file.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.UB_rt_alloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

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

(** an owned byte is not its own shadow byte (an instance obligation of RtM2FileB, like RtM2ShB's LA7: at RtEnvB5 /
    RtEnvA6 every owned block lies apart from the shadow region).  UB_rt_entry_file's F4 stores the path's NUL behind
    ASan's check and asks the stored byte apart from its shadow byte. *)
Definition law_own_unsha {St ptr Cl : Type} (addr : ptr -> Z)
    (env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop) : Prop :=
  forall c s m O sp tp lo p k x, env c s m O sp tp lo -> In (p, k) O -> addr p <= x < addr p + k -> x <> shad x.



(** UB_rt_entry_file's segment F18l (the old walk's F12l;        , v6) with the step counter below 2 ^ 63, the bound
    the loop can give (the counter is at most the bytes read, and the model aborts past 2 ^ 63 - 1 of them); the
    frozen statement asks 2 ^ 62.  Same code, same proof (every use of the bound is a lia on K + 1 < 2 ^ 64). *)
Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzL psegs | solve_load_base | solve_load_image ].

Definition fb_f18l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD0 BUF K ND Q DIN : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (bv_unsigned s1 + 88) [C8 (wz (F0 + 1072))] ->
    ro_cells psegs m (bv_unsigned s1 + 64) [C8 (wz (2 ^ 64 - 1 - (F0 + 1120))); C8 (wz (F0 + 1120))] ->
    ro_cells psegs m (F0 + 1108) [C4 (wz ND)] ->
    1 <= ND <= 8 ->
    0 <= K < 2 ^ 63 ->
    Q = F0 + 1120 + 24 * ((K + 1) mod ND) ->
    zshR psegs m Q 3 ->
    ro_cells psegs m Q [C8 (wz DIN)] ->
    0 <= DIN < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_rd) sp gp tp t0 t1 t2 s0 s1 (wz FD0) (wz BUF) (wz DIN) a3 a4 a5 a6 a7
                               (wz Q) s3 (wz (K + 1)) (wz 9) (wz BUF) (wz SHB) s8 (wz FD0) s10 s11 t3 t4 t5 t6)
                          F (wz lffb_read) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz K) (wz 9) (wz BUF) (wz SHB) s8 (wz FD0)
               s10 s11 t3 t4 t5 t6)
          F (wz lffb_ret_ds) fc None m (seg_rom psegs)).

Theorem fb_f18l_proof : fb_f18l_stmt.
Proof.
  unfold fb_f18l_stmt, lffb_ret_ds, lffb_ret_rd, lffb_read. intros until DIN.
  intros G RO1 RO2 RO3 RND RK EQ ZS RDI RD.
  unfold lffb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (Z.mod_pos_bound (K + 1) ND ltac:(lia)) as RJ.
  zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 2 zstep. zstep. if_cases KB; zify_cond KB; [exfalso; rewrite (U_inflate_call.ic_zx32_small ND) in KB by lia; rewrite (unsigned_lit ND) in KB by lia; lia|].
  zstep. zstep.
  assert (E0 : mul_div M_REMU (wz (K + 1)) (zx32 (wz ND)) = wz ((K + 1) mod ND)).
  { apply bv_eq. pose proof (U_inflate_call.ic_remu_zx32 (K + 1) ND ltac:(lia) ltac:(lia)) as H0.
    rewrite H0. rewrite (unsigned_lit ((K + 1) mod ND)) by lia. reflexivity. }
  rewrite E0.
  if_cases KC; zify_cond KC; [exfalso; lia|].
  do 3 zstep. rewrite (U_inflate_call.ic_times24 ((K + 1) mod ND)) by lia.
  zstep. zstep.
  if_cases KD; zify_cond KD; [exfalso; lia|].
  zstep. zstep. rewrite ?Z.add_0_r. rewrite <- EQ.
  do 3 zstep. zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** ** 1. The kit (      's RtM2MemB section 1, every m-name renamed to an f-name) *)

Section FileB.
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
(** r12: the slot's runtime cells and the slot held (RtM2FsB); LF8 / LF9 carry and place them *)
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
(**         (v6): the file pass's new callees (RtM2FileDefsB v6: fstat, getcwd, __errno_location) and bcmp (the
    "sys" / "proc" name test, RtM2DefsB's rta_memcmp_spec at __wrap_bcmp), as the plain twin RtM2File v6's FSTAT /
    MEMCMP / EA / GETCWD / ERRNO; EA_OK as the UBSan twin RtM2UFile's (the sanitizers' checks of the errno cell that
    __errno_location answers, F5r / F5m). *)
Hypothesis FSTAT : rta_fstat_spec e addr env frame (fun _ => fcstk) client.
Hypothesis MEMCMP : rta_memcmp_spec addr env frame cstk.
Variable EA : Z.
Hypothesis GETCWD : rta_getcwd_spec e addr env frame (fun _ => fcstk) client EA.
Hypothesis ERRNO : rta_errno_spec addr env frame (fun _ => fcstk) EA.
Hypothesis EA_OK : 0 < EA /\ EA mod 4 = 0 /\ EA + 4 <= 2 ^ 64.
(**          (v6 front): the read-only literals bcmp compares the name with, and the errno cell, addressable (ASan's
    bcmp interceptor checks both ranges; F5r / F5m check the errno cell's shadow byte); the A twin's LLIT *)
Hypothesis LLIT : forall c s m O sp tp lo, env c s m O sp tp lo -> acc psegs m lffb_sys 3 /\ acc psegs m lffb_proc 4.
Hypothesis LEA : forall c s m O sp tp lo, env c s m O sp tp lo -> acc psegs m EA 4.
(** an owned byte is not its own shadow byte (F4's NUL store; an instance obligation) *)
Hypothesis LOU : law_own_unsha addr env.
Hypothesis LA7 : law_sha_own_apart addr env client.
(** the frame's geometry at B: the frame 32-aligned, apart from the locals S1 .. S1 + 152 (either order), its shadow
    apart from both (RtM3DefsA's m3a_geo with B's locals strip) *)
Definition fb_geo (S1 FR : Z) : Prop :=
  0 <= S1 /\ S1 + 152 <= 2 ^ 64 /\ 0 <= FR /\ FR + 1568 <= 2 ^ 64 /\ FR mod 32 = 0 /\
  (FR + 1568 <= S1 \/ S1 + 152 <= FR) /\
  (shad FR + 196 <= FR \/ FR + 1568 <= shad FR) /\ (shad FR + 196 <= S1 \/ S1 + 152 <= shad FR).

Section SmallF.
Variables (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo S1 FR FK P N : Z) (pl : rt_plan)
  (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (j24 j96 jA jg : list byte).
Hypothesis HE0 : env c s00 m00 [] sp0 tp lo.
Hypothesis HSPB : bv_unsigned sp0 < 2 ^ 62.
Hypothesis HLO0 : 0 <= lo.
Hypothesis HLOSP : lo + 4384 <= bv_unsigned sp0.
Hypothesis HCS : forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp0 - 1856.
Hypothesis HHS : forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp0 - 1856.
Hypothesis HFC : 0 <= fcstk /\ lo + fcstk <= bv_unsigned sp0 - 1856.
Hypothesis HFS : 0 <= fsstk /\ lo + fsstk <= bv_unsigned sp0 - 1856.
Hypothesis HS1 : S1 = Z.land (bv_unsigned sp0 - 256) (-32).
Hypothesis HLOS : lo <= S1 - 4096.
Hypothesis HGEO : fb_geo S1 FR.
(* B: on the fake arm the slot lies below lo or at / above sp0 (UB_rt_entry_plan's lfb_ctx) *)
Hypothesis HFK : (FK = 0 /\ FR = Z.land (S1 - 1568) (-32))
  \/ (FK = FR /\ 0 < FR /\ (FR + 1568 <= lo \/ bv_unsigned sp0 <= FR) /\ (shad FR + 196 <= FR \/ FR + 1568 <= shad FR)).
Hypothesis HSHF : shad FR + 196 <= lo.
Hypothesis HSHL : forall x, 0 <= x < bv_unsigned sp0 -> shad x < lo.
Hypothesis HP : 0 <= P.
Hypothesis HN : 0 <= N.
Hypothesis HPN : P + N + 8 <= lo.
Hypothesis HLEN : length rest = Z.to_nat N.
Hypothesis HDIN : P + N <= FR \/ FR + 1568 <= P.
Hypothesis HN29 : N <= 2 ^ 29.
Hypothesis HPOK : plan_ok pl /\ iflush_ok pl.
Hypothesis HREL : FK = 0 -> forall s1 m1, ffrel s1 m1.

(** the callees' sp: the frame on the real arm, S1 on the fake arm (UB_rt_entry_plan's lfb_sp) *)
Definition fsp : Z := if FK =? 0 then FR else S1.

Lemma fgeo : 0 <= bv_unsigned sp0 < 2 ^ 62 /\ bv_unsigned sp0 - 287 <= S1 <= bv_unsigned sp0 - 256
  /\ S1 mod 32 = 0 /\ FR mod 32 = 0 /\ 0 <= FR /\ (FR + 1568 <= S1 \/ bv_unsigned sp0 <= FR) /\ lo <= fsp /\ fsp <= S1
  /\ fsp mod 16 = 0
  /\ ((FK = 0 /\ fsp = FR /\ lo <= FR /\ FR = S1 - 1568 /\ FR + 1568 <= S1)
      \/ (FK <> 0 /\ fsp = S1 /\ (FR + 1568 <= lo \/ bv_unsigned sp0 <= FR) /\ 0 < FR
          /\ (shad FR + 196 <= FR \/ FR + 1568 <= shad FR)))
  /\ bv_unsigned (wz fsp) = fsp.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  pose proof (pca_land32 (bv_unsigned sp0 - 256)) as L32. rewrite <- HS1 in L32.
  assert (S32 : S1 mod 32 = 0) by (rewrite L32; Z.div_mod_to_equations; lia).
  assert (SB : bv_unsigned sp0 - 287 <= S1 <= bv_unsigned sp0 - 256) by (rewrite L32; Z.div_mod_to_equations; lia).
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  assert (S16 : S1 mod 16 = 0) by (Z.div_mod_to_equations; lia).
  assert (F16 : FR mod 16 = 0) by (Z.div_mod_to_equations; lia).
  unfold fsp. destruct (Z.eqb_spec FK 0) as [K0|K0].
  - destruct HFK as [(_ & EFR)|(EFK & FR0 & _)]; [| lia].
    pose proof (pca_land32 (S1 - 1568)) as LF. rewrite <- EFR in LF.
    assert (FB1 : FR = S1 - 1568) by (rewrite LF; Z.div_mod_to_equations; lia).
    assert (U : bv_unsigned (wz FR) = FR) by (apply unsigned_lit; lia).
    split; [lia|]. split; [lia|]. split; [exact S32|]. split; [exact G5|]. split; [lia|]. split; [left; lia|].
    split; [lia|]. split; [lia|]. split; [exact F16|]. split; [left; lia| exact U].
  - destruct HFK as [(K1 & _)|(EFK & FR0 & FL & FS)]; [lia|].
    assert (U : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
    split; [lia|]. split; [lia|]. split; [exact S32|]. split; [exact G5|]. split; [lia|].
    split; [destruct FL; [left| right]; lia|].
    split; [lia|]. split; [lia|]. split; [exact S16|].
    split; [right; split; [lia|]; split; [lia|]; split; [exact FL|]; split; [lia| exact FS]| exact U].
Qed.
(** the bytes every call and write keeps (RtM2WholeB's wkept) *)
Definition fkept (x : Z) : Prop :=
  fsp <= x \/ (FR <= x < FR + 1560) \/ (shad FR <= x < shad FR + 195) \/ (FK = 0 /\ x = shad FR + 195)
  \/ (P <= x < P + N).

Definition f_arm (s : St) : Prop :=
  (FK = 0 /\ FR = S1 - 1568)
  \/ (FK = FR /\ 0 < FR /\ ffr c s FR /\ (P + N <= FR \/ FR + 1568 <= P) /\ (P + N <= shad FR \/ shad FR + 196 <= P)
      /\ (FR + 1568 <= shad 0 \/ shad UTOP <= FR)).

(* r12: the frame's footprint names the slot's cells on the fake arm; the slot held (appended) *)
Definition fhb (O : list (ptr * Z)) (s : St) (m : mem) : Prop :=
  env c s m O sp0 tp lo /\ frame c s00 s m00 m sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsB ffcells c FK FR)
  /\ zfree m lo fsp /\ client c s sp0 P N /\ acc psegs m P N /\ f_arm s /\ (FK = 0 \/ ffheld c s m FR).

(** r12: a frame step inside the harness frame and its shadow lifts to fhb's footprint *)
Lemma ff_up : forall s s' (m m' : mem), frame c s s' m m' sp0 [sha_of FR 1568; (FR, FR + 1568)] ->
  frame c s s' m m' sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsB ffcells c FK FR).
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
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LAWS EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros O s m (E & _). pose proof fgeo as (SPR & SB & _ & _ & _ & _ & GL & GU & _ & _ & USP).
  eapply call_env; [exact LAWS| exact E| rewrite USP; lia].
Qed.

(** the frame's bytes below its last 8 are client memory of a call at the callees' sp *)
Lemma fcl_at : forall O s m, fhb O s m -> forall A n, FR <= A -> A + n <= FR + 1560 -> 0 <= n ->
  client c s (wz fsp) A n.
Proof using St ptr Cl env frame client ffr ffcells ffheld L_cown LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros O s m (E & _ & _ & _ & _ & ARM & _) A n H1 H2 H3.
  pose proof fgeo as (SPR & SB & _ & _ & G0 & GS & GL & GU & _ & ARMG & USP).
  destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & _)].
  - destruct ARMG as [(_ & ESP & _)|(K1 & _)]; [| lia].
    eapply L_cown; [exact E| rewrite USP; lia| lia].
  - exact (LFC c s (wz fsp) FR A n FFR H1 ltac:(unfold rta_ff_size; lia) H3).
Qed.

(** a free-stack granule's shadow byte misses the frame's first 1560 bytes (RtM2WholeB's ws_free_win, on the whole
    client part of the frame) *)
Lemma ffree_fr : forall O s m, fhb O s m -> forall a, lo <= a -> a + 8 <= fsp ->
  shad a < FR \/ FR + 1560 <= shad a.
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cown LSA LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN.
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
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LAWS L_cmono L_cown LSA LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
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
    stack's and the input's shadow (RtM2WholeB's ws_call, whose X lay in [FR + 416, FR + 488)). *)
Lemma fcall : forall O O' s s' m m' X,
  fhb O s m -> frame c s s' m m' (wz fsp) X -> env c s' m' O' (wz fsp) tp lo ->
  (forall x, outside [sha_of FR 1568; (FR, FR + 1568)] x -> outside X x) ->
  (forall a, lo <= a -> a + 8 <= fsp -> outside X (shad a)) ->
  (forall x, P <= x < P + N -> outside X (shad x)) ->
  (forall a, fsp <= a < bv_unsigned sp0 -> ~ outside X a ->
     wview psegs m' (wa a) <> None /\ exists b, mrd psegs m' (wa a) = Some b) ->
  fhb O' s' m' /\ agree_outK X fkept m m'.
Proof.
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
    arm, client write on the fake arm) -- RtM2WholeB's ws_write on the whole client part of the frame. *)
Lemma fwrite : forall O s m m' Wsh Wc,
  fhb O s m -> munch (Wsh ++ Wc) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => shad FR <= fst iv /\ snd iv <= shad FR + 195) Wsh ->
  Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1560) Wc ->
  fhb O s m' /\ agree_outK (Wsh ++ Wc) fkept m m'.
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS L_cmono L_cown LSA LSOWN LFC EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N rest HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN.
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
(** the saves at sp0 - 104 (UB_rt_entry_plan's lfb_saved: RtM3DefsA's m3a_saves order) *)
Definition fsv : list cell := lfb_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x.

(** the spill slots at S1 + 24 .. S1 + 152 (       , v6: UB_rt_entry_plan's lfb_loc as the plan part leaves it at
    the dispatch: the file run r at slot 24, struct stat at 32, FK at 56, ~d / d at 64 / 72, the plan at 88, the
    frame at 120, the take-out slot at 128 holding P, the cursor (P + N, 0) at 136) with the slot at S1 + 80 free:
    the file path stores FD1 there (UB_rt_entry_file F15) and reloads it *)
Definition fb_loc_pre : list cell :=
  [C8 (wz (FR + 688)); C8 (wz (FR + 528)); C8 (wz (FR + 480)); C8 (wz (FR + 416)); C8 (wz FK);
   C8 (wz (2 ^ 64 - 1 - (FR + 1120))); C8 (wz (FR + 1120))].
Definition fb_loc_suf : list cell :=
  [C8 (wz (FR + 1072)); CB 24 j96; C8 (wz FR); C8 (wz P); C8 (wz (P + N)); C8 (wz 0)].
Definition fb_loc (x80 : word) : list cell := fb_loc_pre ++ C8 x80 :: fb_loc_suf.

(** B's save frame [S1, sp0): 24 bytes, the spill slots, the pad up to sp0 - 104, the saves (RtM3DefsA's m3a_top_end
    at B) *)
Definition fb_top_end (pad : Z) (x80 : word) (jA jg : list byte) (sv : list cell) : list cell :=
  CB 24 jA :: fb_loc x80 ++ CB (Z.to_nat pad) jg :: sv.

(** the locals and the saves at S1, the slot at S1 + 80 holding [x80] *)
Definition ftop80 (x80 : word) (m : mem) : Prop :=
  rw_cells psegs m S1 (fb_top_end (bv_unsigned sp0 - 256 - S1) x80 jA jg fsv).
Definition ftop (m : mem) : Prop := exists x80 : word, ftop80 x80 m.

Lemma ftop_size : forall x80, Z.of_nat (cells_size (fb_top_end (bv_unsigned sp0 - 256 - S1) x80 jA jg fsv))
  = bv_unsigned sp0 - S1.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros x80. pose proof fgeo as (SPR & SB & _).
  unfold fb_top_end, fb_loc, fb_loc_pre, fb_loc_suf, fsv, lfb_saved.
  cbn [cells_size csize app]. lia.
Qed.

(** the top across an agreement / a write that misses it *)
Lemma ftop80_ao : forall W x80 m m', agree_outK W fkept m m' -> disjoint_from W S1 (bv_unsigned sp0 - S1) ->
  ftop80 x80 m -> ftop80 x80 m'.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros W x80 m m' AO D T. unfold ftop80 in *. eapply ao_carryK; [exact AO| exact T| |]; rewrite ftop_size.
  - intros x Hx. unfold fkept. left. pose proof fgeo as (_ & _ & _ & _ & _ & _ & _ & GU & _). lia.
  - exact D.
Qed.

Lemma ftop_ao : forall W m m', agree_outK W fkept m m' -> disjoint_from W S1 (bv_unsigned sp0 - S1) ->
  ftop m -> ftop m'.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN. intros W m m' AO D [x80 T]. exists x80. exact (ftop80_ao W x80 m m' AO D T). Qed.

Lemma ftop80_tr : forall W x80 m m', munch W m m' -> wmono psegs m m' -> disjoint_from W S1 (bv_unsigned sp0 - S1) ->
  ftop80 x80 m -> ftop80 x80 m'.
Proof.
  intros W x80 m m' MU WM D T. unfold ftop80 in *. eapply rw_cells_transport; [exact T| exact MU| exact WM|].
  rewrite ftop_size. exact D.
Qed.

Lemma ftop_tr : forall W m m', munch W m m' -> wmono psegs m m' -> disjoint_from W S1 (bv_unsigned sp0 - S1) ->
  ftop m -> ftop m'.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN. intros W m m' MU WM D [x80 T]. exists x80. exact (ftop80_tr W x80 m m' MU WM D T). Qed.

(** the slot at S1 + 80 inside the top *)
Lemma ftop80_split : forall x80, fb_top_end (bv_unsigned sp0 - 256 - S1) x80 jA jg fsv
  = (CB 24 jA :: fb_loc_pre) ++ [C8 x80] ++ (fb_loc_suf ++ CB (Z.to_nat (bv_unsigned sp0 - 256 - S1)) jg :: fsv).
Proof. intros x80. unfold fb_top_end, fb_loc. rewrite <- !app_assoc. reflexivity. Qed.

Lemma ftop80_pre_size : Z.of_nat (cells_size (CB 24 jA :: fb_loc_pre)) = 80.
Proof using EA FR FK N rest jA HLEN. unfold fb_loc_pre. cbn [cells_size csize]. lia. Qed.

Lemma ftop80_slot : forall x80 m, ftop80 x80 m -> rw_cells psegs m (S1 + 80) [C8 x80].
Proof using EA sp0 S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HLEN.
  intros x80 m T. unfold ftop80 in T. rewrite ftop80_split in T.
  apply rwc_app in T. destruct T as [_ T]. apply rwc_app in T. destruct T as [T _].
  eapply rwc_eq; [exact T| rewrite ftop80_pre_size; lia].
Qed.

(** the slot at S1 + 80 rewritten: the top with the new word *)
Lemma ftop80_set : forall x80 v m m', ftop80 x80 m -> munch [(S1 + 80, S1 + 88)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (S1 + 80) [C8 v] -> ftop80 v m'.
Proof.
  intros x80 v m m' T MU WM NEW. pose proof fgeo as (SPR & SB & _).
  unfold ftop80 in *. rewrite ftop80_split in T |- *.
  apply rwc_app in T. destruct T as [TP T]. apply rwc_app in T. destruct T as [_ TS].
  pose proof ftop80_pre_size as ZP.
  apply rwc_app. split.
  - eapply rw_cells_transport; [exact TP| exact MU| exact WM|]. rewrite ZP. cbn [disjoint_from]. lia.
  - apply rwc_app. split.
    + eapply rwc_eq; [exact NEW| rewrite ZP; lia].
    + eapply rw_cells_transport; [exact TS| exact MU| exact WM|]. rewrite ZP. cbn [disjoint_from cells_size csize]. lia.
Qed.
Lemma ws_plan_ao' : forall W (m m' : mem), agree_outK W fkept m m' -> disjoint_from W (FR + 1072) 432 ->
  plan_cellsA m (FR + 1072) pl -> plan_cellsA m' (FR + 1072) pl.
Proof using EA EA_OK sp0 lo S1 FR FK P N pl rest HLOSP HSHF HN HPN HLEN.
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
Proof using St ptr e MON.
  intros A B m f s Q ms H. destruct MON as (EB & _). rewrite (EB _ _ m f).
  eapply implM_bind; [exact H| intros a s' ms' H'; exact H'].
Qed.

Lemma feret : forall {A} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (e_ret e a) s Q ms.
Proof using St ptr e MON. intros A a s Q ms H. destruct MON as (_ & ER & _). rewrite ER. apply implM_ret. exact H. Qed.

Lemma feabort : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM psegs (e_abort e) s Q ms.
Proof using St ptr e MON. intros A s Q ms. destruct MON as (_ & _ & _ & EUN). rewrite EUN. apply implM_unr. Qed.

Lemma feunr : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM psegs (e_unr e) s Q ms.
Proof using St ptr e MON. intros A s Q ms. destruct MON as (_ & _ & EU & _). rewrite EU. apply implM_unr. Qed.
Hypothesis HZ0 : zfree m00 lo (bv_unsigned sp0).

(** a call refining [mret tt] (the two releases) is a step of the machine at the same model state *)
Lemma fret_evt : forall (Q : unit -> St -> machine_state -> Prop) s ms, implM psegs (mret tt) s Q ms -> evt psegs (Q tt s) ms.
Proof. intros Q s ms H. exact H. Qed.

Lemma fsp0_utop : forall m, stk psegs m lo (bv_unsigned sp0) -> mem_inv psegs m -> bv_unsigned sp0 <= UTOP.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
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
  frame c s00 s m00 m sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsB ffcells c FK FR) -> zfree m lo fsp -> f_arm s ->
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
    (* B: on the fake arm the slot may lie at / above sp0, so a's shadow byte is below the slot's *)
    assert (H1 : shad FR + 196 <= shad a \/ shad a < shad FR).
    { destruct GS as [GS|GS].
      - left. pose proof (wa_sh_out FR a F8 ltac:(lia)) as H. pose proof (pca_shad_mono FR a ltac:(lia)). lia.
      - right. unfold shad. Z.div_mod_to_equations. lia. }
    assert (H2 : shad a < FR \/ FR + 1568 <= shad a).
    { destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & D1 & D2 & D3)].
      - left. pose proof (HSHL a ltac:(lia)). destruct ARMG as [(_ & _ & LF)|(K1 & _)]; lia.
      - pose proof (pca_shad_mono 0 a ltac:(lia)) as M0. pose proof (pca_shad_lt a UTOP ltac:(lia)) as MU.
        clear - M0 MU D3. lia. }
    apply outside_app_fs.
    + rewrite SOF. cbn [outside]. split; [lia| split; [lia| exact I]].
    + (* r12: the fake arm's cells: no shadow byte of user space (LF9) *)
      unfold fcellsB. destruct (Z.eqb_spec FK 0) as [K0|K0]; [exact I|].
      destruct ARM as [(K1 & _)|(EFK & FR0 & FFR & _)]; [exfalso; lia|].
      eapply (ffcells_out env client ffr ffcells LF9); [exact E| exact FFR|].
      right. right. right. right. exists a. split; [lia| reflexivity].
Qed.

(** r12: __asan_stack_free's step on the fake arm (RtM2MemB's mrel): its footprint is the frame's 196 shadow bytes
    and the slot's runtime cells; after it the slot is released, so the walk keeps fhb's other pieces *)
Lemma frel_step : forall O O' s s' m m',
  fhb O s m -> frame c s s' m m' (wz fsp) ([(shad FR, shad FR + 196)] ++ ffcells c FR) ->
  env c s' m' O' (wz fsp) tp lo -> FK <> 0 ->
  env c s' m' O' sp0 tp lo
  /\ frame c s00 s' m00 m' sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsB ffcells c FK FR)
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
  assert (FCK : fcellsB ffcells c FK FR = ffcells c FR)
    by (unfold fcellsB; destruct (Z.eqb_spec FK 0); [lia| reflexivity]).
  assert (FX : frame c s s' m m' sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsB ffcells c FK FR)).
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

(** the save frame as the exit's release reads it (UB_rt_entry_file's ext_fx1 / ext_fx2 at sp0 - 256): 152 bytes,
    then the 13 saves *)
Lemma fw14_cells : forall m, ftop m ->
  exists jk : list byte, rw_cells psegs m (bv_unsigned sp0 - 256) ([CB 152 jk] ++ fsv).
Proof using EA EA_OK sp0 lo S1 FR FK P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros m [x80 TOP]. unfold ftop80, fb_top_end in TOP.
  pose proof fgeo as (SPR & SB & _).
  set (pad := bv_unsigned sp0 - 256 - S1) in *.
  change (CB 24 jA :: fb_loc x80 ++ CB (Z.to_nat pad) jg :: fsv)
    with (([CB 24 jA] ++ fb_loc x80 ++ [CB (Z.to_nat pad) jg]) ++ fsv) in TOP.
  apply rwc_app in TOP. destruct TOP as [PRE SV].
  destruct (rw_cells_forget psegs m S1 _ PRE) as [junk J].
  unfold fb_loc, fb_loc_pre, fb_loc_suf in J, SV. cbn [cells_size csize app] in J, SV.
  pose proof (rwc_cut m S1 _ junk (Z.to_nat pad) 152 J ltac:(lia)) as J152.
  exists (firstn 152 (skipn (Z.to_nat pad) junk)).
  eapply rwc_join; [eapply rwc_eq; [exact J152| lia]| | cbn [cells_size csize]; reflexivity].
  eapply rwc_eq; [exact SV| lia].
Qed.
(** ** 2. The file mode's cells between the harness's calls (       , v6 frame: 196 shadow bytes) *)

(** the frame's 196 shadow bytes, cut at getcwd's buffer byte 64 ([gb]: -8 from the entry, 2 around getcwd, F3g /
    F4r), struct stat's 16 ([js]: lfb_sh_in's until F8c, then zero), the file run's 40 ([jr]: lfb_sh_in's until
    F13r, then zero) and the plan's 54 (zero from the entry); byte 195 only on the real arm (ri_preA d4's reason) *)
Definition fsh (m : mem) (gb : byte) (js jr : list byte) : Prop :=
  rw_cells psegs m (shad FR) (map C1 (firstn 64 fb_sh_in))
  /\ rw_cells psegs m (shad FR + 64) [C1 gb]
  /\ rw_cells psegs m (shad FR + 65) (map C1 (firstn 1 (skipn 65 fb_sh_in)))
  /\ rw_cells psegs m (shad FR + 66) [CB 16 js]
  /\ rw_cells psegs m (shad FR + 82) (map C1 (firstn 4 (skipn 82 fb_sh_in)))
  /\ rw_cells psegs m (shad FR + 86) [CB 40 jr]
  /\ rw_cells psegs m (shad FR + 126) (map C1 (firstn 8 (skipn 126 fb_sh_in)))
  /\ rw_cells psegs m (shad FR + 134) [CB 54 (repeat z8 54)]
  /\ rw_cells psegs m (shad FR + 188) (map C1 (firstn 7 (skipn 188 fb_sh_in)))
  /\ (FK = 0 -> rw_cells psegs m (shad FR + 195) (map C1 (skipn 195 fb_sh_in))).

(** the cells no call touches outside its footprint: the locals and saves at S1, the frame's first word, the plan,
    the frame's shadow, the data *)
Definition fcells (m : mem) (gb : byte) (js jr : list byte) : Prop :=
  ftop m /\ (exists x0 : word, rw_cells psegs m FR [C8 x0]) /\ plan_cellsA m (FR + 1072) pl /\ fsh m gb js jr
  /\ ro_cells psegs m P (map C1 rest).

(** the entry's byte 64 *)
Lemma fsh_b64 : map C1 (firstn 1 (skipn 64 fb_sh_in)) = [C1 (Z_to_bv 8 (-8))].
Proof.
  transitivity [C1 (nth 64 fb_sh_in z8)]; [vm_compute; reflexivity|].
  f_equal. f_equal. apply bv_eq. vm_compute. reflexivity.
Qed.

(** the frame's shadow as the entry leaves it, as fsh *)
Lemma fsh_of_in : forall m, rw_cells psegs m (shad FR) fb_sh_cells ->
  fsh m (Z_to_bv 8 (-8)) (firstn 16 (skipn 66 fb_sh_in)) (firstn 40 (skipn 86 fb_sh_in)).
Proof using EA FR FK N rest HLEN.
  intros m H.
  assert (CB' : forall k n, (k + n <= 196)%nat ->
            rw_cells psegs m (shad FR + Z.of_nat k) [CB n (firstn n (skipn k fb_sh_in))])
    by (intros k n Hkn; exact (ws_sh_cut m (shad FR) k n H Hkn)).
  assert (C : forall k n, (k + n <= 196)%nat ->
            rw_cells psegs m (shad FR + Z.of_nat k) (map C1 (firstn n (skipn k fb_sh_in))))
    by (intros k n Hkn; exact (ws_cb_c1 m _ n _ (CB' k n Hkn))).
  assert (E54 : firstn 54 (skipn 134 fb_sh_in) = repeat z8 54) by (vm_compute; reflexivity).
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]].
  - pose proof (C 0%nat 64%nat ltac:(lia)) as X. cbn [Z.of_nat skipn] in X. rewrite Z.add_0_r in X. exact X.
  - pose proof (C 64%nat 1%nat ltac:(lia)) as X. rewrite fsh_b64 in X. exact X.
  - exact (C 65%nat 1%nat ltac:(lia)).
  - exact (CB' 66%nat 16%nat ltac:(lia)).
  - exact (C 82%nat 4%nat ltac:(lia)).
  - exact (CB' 86%nat 40%nat ltac:(lia)).
  - exact (C 126%nat 8%nat ltac:(lia)).
  - pose proof (CB' 134%nat 54%nat ltac:(lia)) as X. rewrite E54 in X. exact X.
  - exact (C 188%nat 7%nat ltac:(lia)).
  - intros _. pose proof (C 195%nat 1%nat ltac:(lia)) as X.
    assert (E1 : firstn 1 (skipn 195 fb_sh_in) = skipn 195 fb_sh_in) by (vm_compute; reflexivity).
    rewrite E1 in X. exact X.
Qed.

Lemma fsh_zplan : forall m gb js jr, fsh m gb js jr -> FR mod 8 = 0 -> zshR psegs m (FR + 1072) 54.
Proof.
  intros m gb js jr (_ & _ & _ & _ & _ & _ & _ & H54 & _) F8. unfold zshR.
  replace (shad (FR + 1072)) with (shad FR + 134)
    by (replace (FR + 1072) with (FR + 8 * 134) by lia; rewrite pca_shad_add8; lia).
  destruct H54 as [[_ Hb] _]. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. exact Hb.
Qed.

Lemma fsh_zrun : forall m gb js, fsh m gb js (repeat z8 40) -> FR mod 8 = 0 -> zshR psegs m (FR + 688) 40.
Proof.
  intros m gb js (_ & _ & _ & _ & _ & H40 & _) F8. unfold zshR.
  replace (shad (FR + 688)) with (shad FR + 86)
    by (replace (FR + 688) with (FR + 8 * 86) by lia; rewrite pca_shad_add8; lia).
  destruct H40 as [[_ Hb] _]. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. exact Hb.
Qed.

Lemma fsh_zstat : forall m gb jr, fsh m gb (repeat z8 16) jr -> FR mod 8 = 0 -> zshR psegs m (FR + 528) 16.
Proof using EA FR FK N rest HLEN.
  intros m gb jr (_ & _ & _ & H16 & _) F8. unfold zshR.
  replace (shad (FR + 528)) with (shad FR + 66)
    by (replace (FR + 528) with (FR + 8 * 66) by lia; rewrite pca_shad_add8; lia).
  destruct H16 as [[_ Hb] _]. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. exact Hb.
Qed.

Lemma frsha : forall m gb js, fsh m gb js (repeat z8 40) -> rsha m (FR + 688) (FR + 1072).
Proof using EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros m gb js SH.
  pose proof fgeo as (_ & _ & _ & F32 & _).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  pose proof (fsh_zrun m gb js SH F8) as Z1. pose proof (fsh_zplan m gb js _ SH F8) as Z2.
  split; (split; [Z.div_mod_to_equations; lia| assumption]).
Qed.

(** the zero shadow of the plan's bytes from FR + 1072 + 8 k, k + n <= 54 granules *)
Lemma fplan_zsh : forall (m : mem) gb js jr (k n : Z), fsh m gb js jr -> 0 <= k -> 0 <= n -> k + n <= 54 ->
  zshR psegs m (FR + 1072 + 8 * k) (Z.to_nat n).
Proof using EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros m gb js jr k n SH Hk Hn Hkn.
  pose proof fgeo as (_ & _ & _ & F32 & G0 & _).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  pose proof (fsh_zplan m gb js jr SH F8) as Z54.
  pose proof (zshR_sub m (FR + 1072) 54 (Z.to_nat k) (Z.to_nat n) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) Z54
                ltac:(lia)) as H.
  replace (FR + 1072 + 8 * Z.of_nat (Z.to_nat k)) with (FR + 1072 + 8 * k) in H by lia. exact H.
Qed.

(** a footprint in the frame's cells [FR + 16, FR + 1072) misses every carried cell *)
Lemma fcells_ao : forall W (m m' : mem) gb js jr, agree_outK W fkept m m' -> fcells m gb js jr ->
  Forall (fun iv => FR + 16 <= fst iv /\ snd iv <= FR + 1072) W -> fcells m' gb js jr.
Proof using EA EA_OK sp0 lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros W m m' gb js jr AO (TOP & (x0 & HD) & PLC & (SA & SG & S65 & SS & S82 & SB & SC & SD & SE & SF) & DAT) HW.
  pose proof fgeo as (SPR & SBd & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  assert (DJ : forall A n, (A + n <= FR + 16 \/ FR + 1072 <= A) -> disjoint_from W A n).
  { intros A n H. apply (ws_dj W (FR + 16) (FR + 1072)); [exact HW| lia]. }
  assert (SHA : shad FR + 196 <= FR \/ FR + 1568 <= shad FR)
    by (destruct ARMG as [(_ & _ & LF)|(_ & _ & LF & _ & H)]; [left; lia| exact H]).
  assert (KS : forall x, shad FR <= x < shad FR + 195 -> fkept x) by (intros x Hx; unfold fkept; right; right; left; lia).
  split; [|split; [|split; [|split]]].
  - eapply ftop_ao; [exact AO| | exact TOP]. apply DJ. lia.
  - exists x0. eapply ao_carryK; [exact AO| exact HD| |]; cbn [cells_size csize].
    + intros x Hx. unfold fkept. right; left. lia.
    + apply DJ. lia.
  - eapply ws_plan_ao'; [exact AO| | exact PLC]. apply DJ. lia.
  - split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]].
    + eapply ao_carryK; [exact AO| exact SA| |]; rewrite fb_c1_size;
        (assert (E : Z.of_nat (length (firstn 64 fb_sh_in)) = 64) by (vm_compute; reflexivity)); rewrite E.
      * intros x Hx. apply KS. lia.
      * apply DJ. lia.
    + eapply ao_carryK; [exact AO| exact SG| |]; cbn [cells_size csize].
      * intros x Hx. apply KS. lia.
      * apply DJ. lia.
    + eapply ao_carryK; [exact AO| exact S65| |]; rewrite fb_c1_size;
        (assert (E : Z.of_nat (length (firstn 1 (skipn 65 fb_sh_in))) = 1) by (vm_compute; reflexivity)); rewrite E.
      * intros x Hx. apply KS. lia.
      * apply DJ. lia.
    + eapply ao_carryK; [exact AO| exact SS| |]; cbn [cells_size csize].
      * intros x Hx. apply KS. lia.
      * apply DJ. lia.
    + eapply ao_carryK; [exact AO| exact S82| |]; rewrite fb_c1_size;
        (assert (E : Z.of_nat (length (firstn 4 (skipn 82 fb_sh_in))) = 4) by (vm_compute; reflexivity)); rewrite E.
      * intros x Hx. apply KS. lia.
      * apply DJ. lia.
    + eapply ao_carryK; [exact AO| exact SB| |]; cbn [cells_size csize].
      * intros x Hx. apply KS. lia.
      * apply DJ. lia.
    + eapply ao_carryK; [exact AO| exact SC| |]; rewrite fb_c1_size;
        (assert (E : Z.of_nat (length (firstn 8 (skipn 126 fb_sh_in))) = 8) by (vm_compute; reflexivity)); rewrite E.
      * intros x Hx. apply KS. lia.
      * apply DJ. lia.
    + eapply ao_carryK; [exact AO| exact SD| |]; cbn [cells_size csize].
      * intros x Hx. apply KS. lia.
      * apply DJ. lia.
    + eapply ao_carryK; [exact AO| exact SE| |]; rewrite fb_c1_size;
        (assert (E : Z.of_nat (length (firstn 7 (skipn 188 fb_sh_in))) = 7) by (vm_compute; reflexivity)); rewrite E.
      * intros x Hx. apply KS. lia.
      * apply DJ. lia.
    + intros K0. specialize (SF K0). eapply ao_carryK; [exact AO| exact SF| |]; rewrite fb_c1_size;
        (assert (E : Z.of_nat (length (skipn 195 fb_sh_in)) = 1) by (vm_compute; reflexivity)); rewrite E.
      * intros x Hx. unfold fkept. right; right; right; left. split; [exact K0| lia].
      * apply DJ. lia.
  - eapply ws_ao_ro; [exact AO| exact DAT| |]; rewrite fb_c1_size; replace (Z.of_nat (length rest)) with N by lia.
    + intros x Hx. unfold fkept. right; right; right; right. lia.
    + apply DJ. lia.
Qed.

(** a call whose footprint lies in the file run [FR + 688, FR + 1008) (run_init, deflate_step, run_end) keeps fhb
    and the cells, given the run's 320 bytes writable after it *)
Lemma frun_call : forall O O' s s' m m' X (j : list byte) gb js jr,
  fhb O s m -> fcells m gb js jr -> frame c s s' m m' (wz fsp) X -> env c s' m' O' (wz fsp) tp lo ->
  Forall (fun iv => FR + 688 <= fst iv /\ snd iv <= FR + 1008) X ->
  rw_cells psegs m' (FR + 688) [CB 320 j] ->
  fhb O' s' m' /\ fcells m' gb js jr /\ agree_outK X fkept m m'.
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN.
  intros O O' s s' m m' X j gb js jr HB MC F E' HX J.
  assert (HX1 : Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1560) X).
  { eapply Forall_impl; [| exact HX]. intros [l h]; cbn [fst snd]; lia. }
  assert (HX2 : Forall (fun iv => FR + 16 <= fst iv /\ snd iv <= FR + 1072) X).
  { eapply Forall_impl; [| exact HX]. intros [l h]; cbn [fst snd]; lia. }
  destruct (fcall_fr O O' s s' m m' X HB F E' HX1) as [HB' AO].
  - intros a Ha HO. apply (ws_rwc_rw m' (FR + 688) [CB 320 j] J). cbn [cells_size csize].
    destruct (Z_lt_le_dec a (FR + 688)) as [L|L];
      [exfalso; apply HO; apply (ws_out_iv X (FR + 688) (FR + 1008)); [exact HX| lia]|].
    destruct (Z_lt_le_dec a (FR + 1008)) as [L'|L']; [lia|].
    exfalso; apply HO; apply (ws_out_iv X (FR + 688) (FR + 1008)); [exact HX| lia].
  - split; [exact HB'|]. split; [exact (fcells_ao X m m' gb js jr AO MC HX2)| exact AO].
Qed.

(** a call with an empty footprint (memchr, bcmp, open, read, close, malloc, free, stream_done, errno) keeps fhb and
    the cells *)
Lemma fleaf_call : forall O O' s s' m m' gb js jr,
  fhb O s m -> fcells m gb js jr -> frame c s s' m m' (wz fsp) [] -> env c s' m' O' (wz fsp) tp lo ->
  fhb O' s' m' /\ fcells m' gb js jr /\ agree_outK [] fkept m m'.
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LF8 LF9 LAWS CLAWS L_cmono L_cown LSA LFC LSF LSFREE LFF EA EA_OK c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg HE0 HSPB HLO0 HLOSP HS1 HLOS HGEO HFK HSHF HSHL HP HN HPN HLEN HDIN.
  intros O O' s s' m m' gb js jr HB MC F E'.
  destruct (fcall_fr O O' s s' m m' [] HB F E') as [HB' AO].
  - constructor.
  - intros a Ha HO. exfalso. apply HO. exact I.
  - split; [exact HB'|]. split; [exact (fcells_ao [] m m' gb js jr AO MC (Forall_nil _))| exact AO].
Qed.

(** ** 3. The shared exit (v6: UB_rt_entry_file's failing segments carry the exit path up to the release call; the
    release returns through ext_fx1 / ext_fx2).  B keeps FK / FR / the frame's shadow address in s10 / s11 / s3. *)

Lemma fb_sa : Z.shiftr FR 3 + SHB = shad FR.
Proof.
  pose proof fgeo as (_ & _ & _ & _ & G0 & _). unfold shad. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

(** the walk's frame premise *)
Lemma fexit_geo : lffb_geom S1 FR.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  unfold lffb_geom. lia.
Qed.

(** the exit segments' memory premise, from the cells *)
Lemma fexit_pre : forall O s m gb js jr, fhb O s m -> fcells m gb js jr ->
  (exists xf : word, rw_cells psegs m FR [C8 xf]) /\ rw_cells psegs m (shad FR + 134) [CB 54 (repeat z8 54)]
  /\ mem_inv psegs m.
Proof using St ptr Cl addr env frame client ffr ffcells ffheld LAWS c s00 m00 sp0 tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x j96 jA jg.
  intros O s m gb js jr HB (TOP & HD & _ & (_ & _ & _ & _ & _ & _ & _ & SD & _) & _).
  pose proof HB as (E & _). pose proof LAWS as (L_mi & _).
  split; [exact HD|]. split; [exact SD| exact (L_mi _ _ _ _ _ _ _ E)].
Qed.

(** the machine state at the release call (v6 exit: ra the release's return, a0 / a1 its arguments, s3 / s10 / s11
    the frame's shadow, FK and FR) *)
Definition fb_exit_st (sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 : word) (t3 t4 t5 t6 : word)
  (F : bvmap 5 word) (fc : bv 32) (m' : mem) : machine_state :=
  MS (mkR (wz (if bv_unsigned (wz FK) =? 0 then lffb_ret_rel2 else lffb_ret_rel1)) sp gp tp t0 t1 t2 s0 s1
          (if bv_unsigned (wz FK) =? 0 then wz (shad FR) else wz FK)
          (wz (if bv_unsigned (wz FK) =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
          s2 (wz (shad FR)) s4 s5 s6 s7 s8 s9 (wz FK) (wz FR) t3 t4 t5 t6)
     F (wz (if bv_unsigned (wz FK) =? 0 then lffb_real_free else lffb_fake_free)) fc None m' (seg_rom psegs).

(** the shared exit's memory effect; [b64] / [b16] / [b40]: the exit also poisons getcwd's shadow byte (F4r / F5r /
    F5m), struct stat's 16 shadow bytes (F10r / F26 / ext_F25r) and the run's 40 (ext_F25r) *)
Definition fb_exit_W (b64 b16 b40 : bool) : list (Z * Z) :=
  (if b64 then [(shad FR + 64, shad FR + 65)] else [])
  ++ (if b16 then [(shad FR + 66, shad FR + 82)] else [])
  ++ (if b40 then [(shad FR + 86, shad FR + 126)] else [])
  ++ [(shad FR + 134, shad FR + 188); (FR, FR + 8)].

Definition fb_exit_post (b64 b16 b40 : bool) (m m' : mem) : Prop :=
  rw_cells psegs m' (shad FR + 134) [CB 54 (repeat (Z_to_bv 8 (-8)) 54)] /\
  rw_cells psegs m' FR [C8 (wz 1172321806)] /\
  (b64 = true -> rw_cells psegs m' (shad FR + 64) [C1 (Z_to_bv 8 (-8))]) /\
  (b16 = true -> rw_cells psegs m' (shad FR + 66) [CB 16 (repeat (Z_to_bv 8 (-8)) 16)]) /\
  (b40 = true -> rw_cells psegs m' (shad FR + 86) [CB 40 (repeat (Z_to_bv 8 (-8)) 40)]) /\
  munch (fb_exit_W b64 b16 b40) m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

(** the frame's shadow with any bytes at getcwd's byte, struct stat's 16, the run's 40 and the plan's 54 *)
Definition fsh_any (m : mem) : Prop :=
  rw_cells psegs m (shad FR) (map C1 (firstn 64 fb_sh_in))
  /\ (exists g, rw_cells psegs m (shad FR + 64) [C1 g])
  /\ rw_cells psegs m (shad FR + 65) (map C1 (firstn 1 (skipn 65 fb_sh_in)))
  /\ (exists j0, rw_cells psegs m (shad FR + 66) [CB 16 j0])
  /\ rw_cells psegs m (shad FR + 82) (map C1 (firstn 4 (skipn 82 fb_sh_in)))
  /\ (exists j1, rw_cells psegs m (shad FR + 86) [CB 40 j1])
  /\ rw_cells psegs m (shad FR + 126) (map C1 (firstn 8 (skipn 126 fb_sh_in)))
  /\ (exists j2, rw_cells psegs m (shad FR + 134) [CB 54 j2])
  /\ rw_cells psegs m (shad FR + 188) (map C1 (firstn 7 (skipn 188 fb_sh_in)))
  /\ (FK = 0 -> rw_cells psegs m (shad FR + 195) (map C1 (skipn 195 fb_sh_in))).

Lemma fsh_any_196 : forall m, fsh_any m -> FK = 0 -> exists j, rw_cells psegs m (shad FR) [CB 196 j].
Proof using EA FR FK N rest HLEN.
  intros m (SA & (g & SG) & S65 & (j0 & SS) & S82 & (j1 & SB) & SC & (j2 & SD) & SE & SF) K0. specialize (SF K0).
  assert (A10 : rw_cells psegs m (shad FR)
                  (map C1 (firstn 64 fb_sh_in) ++ [C1 g] ++ map C1 (firstn 1 (skipn 65 fb_sh_in)) ++ [CB 16 j0]
                   ++ map C1 (firstn 4 (skipn 82 fb_sh_in)) ++ [CB 40 j1] ++ map C1 (firstn 8 (skipn 126 fb_sh_in))
                   ++ [CB 54 j2] ++ map C1 (firstn 7 (skipn 188 fb_sh_in)) ++ map C1 (skipn 195 fb_sh_in))).
  { apply (rwc_join m (shad FR) (shad FR + 64)); [exact SA| | vm_compute (cells_size _); lia].
    apply (rwc_join m (shad FR + 64) (shad FR + 65)); [exact SG| | cbn [cells_size csize]; lia].
    apply (rwc_join m (shad FR + 65) (shad FR + 66)); [exact S65| | vm_compute (cells_size _); lia].
    apply (rwc_join m (shad FR + 66) (shad FR + 82)); [exact SS| | cbn [cells_size csize]; lia].
    apply (rwc_join m (shad FR + 82) (shad FR + 86)); [exact S82| | vm_compute (cells_size _); lia].
    apply (rwc_join m (shad FR + 86) (shad FR + 126)); [exact SB| | cbn [cells_size csize]; lia].
    apply (rwc_join m (shad FR + 126) (shad FR + 134)); [exact SC| | vm_compute (cells_size _); lia].
    apply (rwc_join m (shad FR + 134) (shad FR + 188)); [exact SD| | cbn [cells_size csize]; lia].
    apply (rwc_join m (shad FR + 188) (shad FR + 195)); [exact SE| exact SF| vm_compute (cells_size _); lia]. }
  destruct (rw_cells_forget psegs m (shad FR) _ A10) as [j196 J196].
  assert (Z196 : cells_size (map C1 (firstn 64 fb_sh_in) ++ [C1 g] ++ map C1 (firstn 1 (skipn 65 fb_sh_in))
                   ++ [CB 16 j0] ++ map C1 (firstn 4 (skipn 82 fb_sh_in)) ++ [CB 40 j1]
                   ++ map C1 (firstn 8 (skipn 126 fb_sh_in)) ++ [CB 54 j2] ++ map C1 (firstn 7 (skipn 188 fb_sh_in))
                   ++ map C1 (skipn 195 fb_sh_in)) = 196%nat).
  { rewrite !cells_size_app. cbn [cells_size csize]. rewrite !fb_c1_size. vm_compute (length _). lia. }
  rewrite Z196 in J196. exists j196. exact J196.
Qed.

(** the exit's poison keeps the shadow's other pieces *)
Lemma fsh_any_exit : forall m m1 b64 b16 b40 gb js jr, fsh m gb js jr -> fb_exit_post b64 b16 b40 m m1 -> fsh_any m1.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  intros m m1 b64 b16 b40 gb js jr (SA & SG & S65 & SS & S82 & SB & SC & SD & SE & SF)
    (N54 & NHD & N64 & N16 & N40 & MU & WM & MI1).
  pose proof fgeo as (SPR & SBd & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & SHA & G8).
  assert (DJ : forall A n, (A + n <= shad FR + 64 \/ shad FR + 65 <= A) ->
                 (A + n <= shad FR + 66 \/ shad FR + 82 <= A) -> (A + n <= shad FR + 86 \/ shad FR + 126 <= A) ->
                 (A + n <= shad FR + 134 \/ shad FR + 188 <= A) -> (A + n <= FR \/ FR + 8 <= A) ->
                 disjoint_from (fb_exit_W b64 b16 b40) A n).
  { intros A n H1 H2 H3 H4 H5. unfold fb_exit_W. destruct b64, b16, b40; cbn [app disjoint_from]; lia. }
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]].
  - eapply rw_cells_transport; [exact SA| exact MU| exact WM|]. rewrite fb_c1_size.
    vm_compute (length _). apply DJ; lia.
  - destruct b64.
    + exists (Z_to_bv 8 (-8)). exact (N64 eq_refl).
    + exists gb. eapply rw_cells_transport; [exact SG| exact MU| exact WM|]. cbn [cells_size csize].
      unfold fb_exit_W. destruct b16, b40; cbn [app disjoint_from]; lia.
  - eapply rw_cells_transport; [exact S65| exact MU| exact WM|]. rewrite fb_c1_size.
    vm_compute (length _). apply DJ; lia.
  - destruct b16.
    + exists (repeat (Z_to_bv 8 (-8)) 16). exact (N16 eq_refl).
    + exists js. eapply rw_cells_transport; [exact SS| exact MU| exact WM|]. cbn [cells_size csize].
      unfold fb_exit_W. destruct b64, b40; cbn [app disjoint_from]; lia.
  - eapply rw_cells_transport; [exact S82| exact MU| exact WM|]. rewrite fb_c1_size.
    vm_compute (length _). apply DJ; lia.
  - destruct b40.
    + exists (repeat (Z_to_bv 8 (-8)) 40). exact (N40 eq_refl).
    + exists jr. eapply rw_cells_transport; [exact SB| exact MU| exact WM|]. cbn [cells_size csize].
      unfold fb_exit_W. destruct b64, b16; cbn [app disjoint_from]; lia.
  - eapply rw_cells_transport; [exact SC| exact MU| exact WM|]. rewrite fb_c1_size.
    vm_compute (length _). apply DJ; lia.
  - exists (repeat (Z_to_bv 8 (-8)) 54). exact N54.
  - eapply rw_cells_transport; [exact SE| exact MU| exact WM|]. rewrite fb_c1_size.
    vm_compute (length _). apply DJ; lia.
  - intros K0. eapply rw_cells_transport; [exact (SF K0)| exact MU| exact WM|]. rewrite fb_c1_size.
    vm_compute (length _). apply DJ; lia.
Qed.
Lemma fuFK : bv_unsigned (wz FK) = FK.
Proof using EA EA_OK sp0 lo S1 FR FK P N rest HSPB HLOSP HS1 HLOS HGEO HFK HSHF HP HN HPN HLEN HDIN.
  pose proof fgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HGEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  apply unsigned_lit. destruct HFK as [(K0 & _)|(K1 & _)]; lia.
Qed.
(* the rest of SmallF: RtM2FileB2, RtM2FileB3, RtM2FileB4, RtM2FileB5, RtM2FileB6, RtM2FileB7 (         split under the per-file build cap; statements unchanged) *)
End SmallF.
End FileB.
